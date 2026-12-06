"""Real SQLite tests for seeded, versioned, one-shot learner/exercise ratings."""
from concurrent.futures import ProcessPoolExecutor
import multiprocessing
import sqlite3
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import difficulty_store as ratings
from exercise_store import content_version

QUESTION = {'id': 'graph-inv', 'title': 'Connectivity', 'description': 'Check connectivity.',
            'group': 'graph', 'predicate': 'inv', 'predicateHeader': 'pred inv ',
            'environmentBefore': 'sig Node {}\n', 'environmentAfter': '', 'starter': 'none = none'}
ALICE = '12ab' * 8
BOB = '3456' * 8


def _process_attempt(root):
    return ratings.DifficultyStore(root).record(QUESTION, ALICE, False)


class DifficultyStoreTests(unittest.TestCase):
    def setUp(self):
        scratch = Path(__file__).resolve().parents[1] / 'build/difficulty-tests'
        scratch.mkdir(parents=True, exist_ok=True)
        self.tmp = tempfile.TemporaryDirectory(prefix='ledger-', dir=scratch)
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        (self.root / 'exercises').mkdir()
        self.store = ratings.DifficultyStore(self.root)

    def test_read_only_seed_projection_and_no_side_effects(self):
        version = content_version(QUESTION)
        seeds = {(QUESTION['id'], version): {'source': 'alloy4fun', 'rating': 1241, 'attempts': 91}}
        with patch.object(ratings, 'load_seeds', return_value=seeds):
            value = self.store.get_many([QUESTION])[QUESTION['id']]
            self.assertEqual(value, {'rating': 1241, 'level': 'Introductory', 'source': 'alloy4fun',
                                     'contentVersion': version, 'ratedAttempts': 0, 'historicalAttempts': 91,
                                     'liveAvailable': True})
        self.assertEqual(list(self.store.path.parent.iterdir()), [])

    def test_neutral_update_direction_skill_and_durable_deduplication(self):
        self.assertEqual(self.store.record(QUESTION, ALICE, True)['rating'], 1484)
        later = ratings.DifficultyStore(self.root)
        repeat = later.record(QUESTION, ALICE, False)
        self.assertEqual((repeat['rating'], repeat['ratedAttempts']), (1484, 1))
        # Alice's skill rose from 1500 to 1516, so another solve against an
        # unseen neutral item contributes slightly less than her first one.
        other = dict(QUESTION, id='fresh')
        self.assertEqual(later.record(other, ALICE, True)['rating'], 1485)
        second = later.record(QUESTION, BOB, False)
        self.assertEqual((second['rating'], second['ratedAttempts']), (1501, 2))
        self.assertEqual(self.store.get_many([QUESTION])[QUESTION['id']], second)
        self.assertEqual(self.store.record(QUESTION, ALICE, True), second)
        disk = self.store.path.read_bytes()
        for secret in [ALICE, BOB, QUESTION['starter'], QUESTION['description']]:
            self.assertNotIn(secret.encode(), disk)

    def test_continues_observed_seed_after_operator_changes_prior(self):
        version = content_version(QUESTION)
        seeds = {(QUESTION['id'], version): {'source': 'ai', 'rating': 2100, 'attempts': 0}}
        with patch.object(ratings, 'load_seeds', return_value=seeds):
            first = self.store.record(QUESTION, ALICE, True)
        self.assertEqual(first['source'], 'ai')
        self.assertEqual(first['rating'], 2069)
        self.assertEqual(self.store.get_many([QUESTION])[QUESTION['id']], first)

    def test_content_change_has_a_fresh_rating_and_distinct_receipt(self):
        self.store.record(QUESTION, ALICE, False)
        revised = dict(QUESTION, description='Revised question.')
        self.assertEqual(self.store.get_many([revised])[QUESTION['id']]['ratedAttempts'], 0)
        self.assertEqual(self.store.record(revised, ALICE, True)['ratedAttempts'], 1)
        self.assertEqual(self.store.record(QUESTION, ALICE, True)['rating'], 1516)

    def test_first_write_race_across_processes_counts_one_encounter(self):
        with ProcessPoolExecutor(2, mp_context=multiprocessing.get_context('spawn')) as executor:
            values = list(executor.map(_process_attempt, [self.root, self.root]))
        self.assertEqual(values[0], values[1])
        self.assertEqual(values[0]['ratedAttempts'], 1)
        self.assertEqual(values[0]['rating'], 1516)

    def test_rollback_preserves_ratings_and_allows_retry(self):
        self.store.record(QUESTION, ALICE, False)
        with patch.object(ratings.store, '_size_guard', side_effect=ratings.store.StoreError('forced')):
            with self.assertRaises(ratings.DifficultyUnavailable):
                self.store.record(QUESTION, BOB, False)
        before = self.store.get_many([QUESTION])[QUESTION['id']]
        self.assertEqual((before['ratedAttempts'], before['rating']), (1, 1516))
        self.assertEqual(self.store.record(QUESTION, BOB, False)['ratedAttempts'], 2)

    def test_corrupt_sidecar_falls_back_without_overwriting_it(self):
        self.store.path.write_bytes(b'invalid rating database')
        fallback = self.store.get_many([QUESTION])[QUESTION['id']]
        self.assertEqual((fallback['rating'], fallback['source'], fallback['liveAvailable']),
                         (1500, 'default', False))
        with self.assertRaises(ratings.DifficultyUnavailable):
            self.store.record(QUESTION, ALICE, True)
        self.assertEqual(self.store.path.read_bytes(), b'invalid rating database')

    def test_database_size_limit_rolls_back_only_the_new_contribution(self):
        previous = self.store.record(QUESTION, ALICE, True)
        size = self.store.path.stat().st_size
        with patch.object(ratings.store, 'MAX_DATABASE', size):
            for i in range(256):
                newcomer = f'{i:032x}'
                try:
                    previous = self.store.record(QUESTION, newcomer, False)
                except ratings.DifficultyUnavailable:
                    break
            else:
                self.fail('The test did not reach the SQLite page limit.')
            self.assertEqual(self.store.get_many([QUESTION])[QUESTION['id']], previous)
            self.assertEqual(self.store.record(QUESTION, ALICE, False), previous)
            self.assertEqual(self.store.path.stat().st_size, size)
        recovered = self.store.record(QUESTION, newcomer, False)
        self.assertEqual(recovered['ratedAttempts'], previous['ratedAttempts'] + 1)

    def test_busy_read_marks_only_the_seed_available_and_recovers(self):
        first = self.store.record(QUESTION, ALICE, True)
        connection = sqlite3.connect(self.store.path)
        try:
            connection.execute('BEGIN EXCLUSIVE')
            fallback = self.store.get_many([QUESTION])[QUESTION['id']]
            self.assertFalse(fallback['liveAvailable'])
            self.assertEqual((fallback['rating'], fallback['ratedAttempts']), (1500, 0))
            with self.assertRaises(ratings.DifficultyUnavailable):
                self.store.record(QUESTION, BOB, True)
        finally:
            connection.close()
        self.assertEqual(self.store.get_many([QUESTION])[QUESTION['id']], first)

    def test_bulk_read_covers_more_than_one_hundred_exercises(self):
        exercises = [dict(QUESTION, id='inv' + str(i)) for i in range(181)]
        for record in exercises:
            self.store.record(record, ALICE, True)
        values = self.store.get_many(exercises)
        self.assertEqual(len(values), 181)
        self.assertTrue(all(value['ratedAttempts'] == 1 and value['liveAvailable'] for value in values.values()))

    def test_invalid_learner_or_outcome_does_not_create_storage(self):
        for identifier, outcome in [(ALICE, 1), ('x', True), ('0' * 128, False)]:
            with self.assertRaises(ValueError):
                self.store.record(QUESTION, identifier, outcome)
        self.assertFalse(self.store.path.exists())
