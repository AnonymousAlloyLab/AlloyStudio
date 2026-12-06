"""Versioned exercise difficulty; each browser contributes one decisive check per version."""
from contextlib import closing
import hashlib
import json
import math
import os
from pathlib import Path
import re
import sqlite3
import tempfile

import exercise_sql as sql
import exercise_store as store
from difficulty_seeds import load_seeds

DATABASE = 'exercises/difficulty.local.sqlite3'
MIN_RATING, MAX_RATING, INITIAL, K = 600, 2400, 1500, 32
_BUCKET_KIND = 'difficultyItems'
_BUCKET_COUNT = 64  # fits the registered select_auxiliary_kind limit of 101
_DEFAULT = {'rating': INITIAL, 'source': 'default', 'attempts': 0}
_STORAGE_ERRORS = (OSError, sqlite3.Error, ValueError, KeyError, TypeError, OverflowError, RecursionError)


class DifficultyUnavailable(RuntimeError):
    """An optional rating write could not be recorded."""


def _key(value):
    return hashlib.sha256(value.encode('ascii')).hexdigest()


def _level(rating):
    for upper, label in ((1300, 'Introductory'), (1500, 'Developing'), (1700, 'Intermediate'),
                         (1900, 'Advanced')):
        if rating < upper:
            return label
    return 'Expert'


def _clip(rating):
    return max(MIN_RATING, min(MAX_RATING, rating))


def _projection(version, state, available=True):
    strength, attempts, source, historical = state
    if (type(strength) not in (int, float) or not math.isfinite(strength)
            or not MIN_RATING <= strength <= MAX_RATING
            or type(attempts) is not int or attempts < 0
            or source not in ('alloy4fun', 'ai', 'default')
            or type(historical) is not int or historical < 0):
        raise ValueError('Invalid rating state.')
    rating = round(strength)
    return {'rating': rating, 'level': _level(rating), 'ratedAttempts': attempts, 'source': source,
            'historicalAttempts': historical, 'contentVersion': version, 'liveAvailable': available}


def _starting(seeds, identifier, version):
    seed = seeds.get((identifier, version), _DEFAULT)
    return (seed['rating'], 0, seed['source'], seed['attempts'])


def _row(connection, kind, ordinal=0):
    result = sql.execute(connection, 'select_auxiliary_item', (kind, ordinal)).fetchone()
    return json.loads(result['payload']) if result is not None else None


def _insert_row(connection, kind, ordinal, value):
    store._insert(connection, 'auxiliary', {
        'kind': kind, 'ordinal': ordinal, 'payload': store.encoded(value), 'original_source': ''})


def _update_row(connection, kind, ordinal, value):
    sql.execute(connection, 'update_auxiliary_item', (store.encoded(value), '', kind, ordinal))


def _create(path):
    # Publish a fully initialized private DB once, without replacing a racing
    # first writer's ledger. The temporary file is on the destination volume.
    if path.exists():
        return
    descriptor, filename = tempfile.mkstemp(prefix='.difficulty-init-', dir=path.parent)
    os.close(descriptor)
    temporary = Path(filename)
    try:
        with closing(sqlite3.connect(temporary)) as connection:
            sql.create_schema(connection)
        try:
            store._publish(temporary, path)
        except FileExistsError:
            pass
    finally:
        temporary.unlink(missing_ok=True)


class DifficultyStore:
    def __init__(self, root):
        self.root = Path(root)
        self.path = self.root / DATABASE

    def get_many(self, records):
        """One fixed aggregate query for the catalogue; a fresh site needs no writable storage."""
        versions = {record['id']: store.content_version(record) for record in records}
        seeds = load_seeds(self.root)
        initial = {key: _starting(seeds, key, version) for key, version in versions.items()}
        available = True
        current = {}
        desired = {}
        for version in versions.values():
            desired.setdefault(int(version[:2], 16) % _BUCKET_COUNT, []).append(version)
        try:
            path = store.safe_path(self.path)
            if path.exists():
                with closing(store.connect(path)) as connection:
                    connection.execute('PRAGMA busy_timeout = 100')
                    connection.execute('BEGIN')
                    sql.validate_schema(connection)
                    for row in store._auxiliary_kind(connection, _BUCKET_KIND):
                        partition = row['ordinal']
                        if not 0 <= partition < _BUCKET_COUNT:
                            raise ValueError('Invalid exercise ratings.')
                        if partition in desired:
                            bucket = json.loads(row['payload'])
                            if type(bucket) is not dict:
                                raise ValueError('Invalid exercise ratings.')
                            for version in desired[partition]:
                                if version in bucket:
                                    current[version] = bucket[version]
                return {key: _projection(version, current.get(version, initial[key]))
                        for key, version in versions.items()}
        except _STORAGE_ERRORS:
            available = False
        return {key: _projection(version, initial[key], available) for key, version in versions.items()}

    def record(self, record, learner_id, solved):
        if type(learner_id) is not str or not re.fullmatch('[a-f0-9]{32}', learner_id) or type(solved) is not bool:
            raise ValueError('Invalid rated attempt.')
        version = store.content_version(record)
        starting = _starting(load_seeds(self.root), record['id'], version)
        learner_key = 'learner-' + _key(learner_id)
        encounter_key = 'encounter-' + _key(learner_id + ':' + version)
        partition = int(version[:2], 16) % _BUCKET_COUNT
        try:
            path = store.safe_path(self.path)
            _create(path)
            with closing(store.connect(path, writable=True)) as connection:
                connection.execute('PRAGMA busy_timeout = 100')
                connection.execute('BEGIN IMMEDIATE')
                sql.validate_schema(connection)
                bucket = _row(connection, _BUCKET_KIND, partition)
                new_bucket = bucket is None
                if new_bucket:
                    bucket = {}
                if type(bucket) is not dict:
                    raise ValueError('Invalid exercise ratings.')
                state = bucket.get(version, starting)
                current = _projection(version, state)
                if _row(connection, encounter_key) is not None:
                    return current

                prior = _row(connection, learner_key)
                skill = INITIAL if prior is None else prior
                if type(skill) not in (int, float) or not MIN_RATING <= skill <= MAX_RATING:
                    raise ValueError('Invalid learner rating.')
                strength, attempts, source, historical = state
                expected = 1 / (1 + 10 ** ((strength - skill) / 400))
                change = K * (int(solved) - expected)
                updated = (_clip(strength - change), attempts + 1, source, historical)
                bucket[version] = updated
                if new_bucket:
                    _insert_row(connection, _BUCKET_KIND, partition, bucket)
                else:
                    _update_row(connection, _BUCKET_KIND, partition, bucket)
                if prior is None:
                    _insert_row(connection, learner_key, 0, _clip(skill + change))
                else:
                    _update_row(connection, learner_key, 0, _clip(skill + change))
                _insert_row(connection, encounter_key, 0, 1)
                store._size_guard(connection)
                connection.commit()
                return _projection(version, updated)
        except _STORAGE_ERRORS:
            raise DifficultyUnavailable('Rating storage is unavailable.') from None
