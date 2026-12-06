"""Read version-bound exercise difficulty priors without opening any AI connection."""
from functools import lru_cache
import math
from pathlib import Path
import re

from exercise_store import parse_json, read_bounded

HISTORY_FILE = 'difficulty-seeds.json'
AI_DIRECTORY = 'difficulty-ai.local'
NEUTRAL = 1500
MIN_RATING = 600
MAX_RATING = 2400
VERSION = re.compile(r'[0-9a-f]{64}\Z')


def historical_rating(correct, attempts):
    if type(correct) is not int or type(attempts) is not int or not 0 <= correct <= attempts:
        raise ValueError('Invalid historical outcome counts.')
    # Five virtual successes and failures keep small or uniform samples finite.
    odds_against = (attempts - correct + 5) / (correct + 5)
    return max(MIN_RATING, min(MAX_RATING, round(NEUTRAL + 400 * math.log10(odds_against))))


def read_seed_row(row, source):
    fields = {'id', 'contentVersion', 'rating', 'attempts', 'correct'}
    if type(row) is not dict or set(row) != fields:
        raise ValueError('Malformed difficulty seed.')
    identifier, version, rating = row['id'], row['contentVersion'], row['rating']
    if (not isinstance(identifier, str) or not 0 < len(identifier) <= 256
            or not isinstance(version, str) or not VERSION.fullmatch(version)
            or type(rating) is not int or not MIN_RATING <= rating <= MAX_RATING):
        raise ValueError('Invalid difficulty seed identity or range.')
    total, correct = row['attempts'], row['correct']
    expected = historical_rating(correct, total)
    if source == 'alloy4fun' and (total < 1 or rating != expected):
        raise ValueError('Historical rating and counts disagree.')
    if source == 'ai' and total != 0:
        raise ValueError('An AI estimate cannot supply historical observations.')
    return (identifier, version), dict(rating=rating, source=source, attempts=total, correct=correct)


def _stamp(path):
    try:
        stat = path.stat()
        return stat.st_mtime_ns, stat.st_ctime_ns, stat.st_size, stat.st_ino
    except OSError:
        return None


@lru_cache(maxsize=8)
def _loaded_seeds(directory, historical_stamp, ai_stamp):
    history, overrides = directory / HISTORY_FILE, directory / AI_DIRECTORY
    seeds = {}
    if historical_stamp is not None and history.is_file() and not history.is_symlink():
        try:
            doc = parse_json(read_bounded(history, 2 * 1024 * 1024))
            if type(doc) is not dict or doc.get('schemaVersion') != 1 or type(doc.get('exercises')) is not list:
                raise ValueError('Malformed historical difficulty catalogue.')
            for row in doc['exercises']:
                key, seed = read_seed_row(row, 'alloy4fun')
                if key in seeds:
                    raise ValueError('Duplicate historical difficulty seed.')
                seeds[key] = seed
        except (OSError, ValueError, OverflowError):
            seeds.clear()
    if ai_stamp is not None and overrides.is_dir() and not overrides.is_symlink():
        for path in overrides.glob('*.json'):
            if not VERSION.fullmatch(path.stem) or not path.is_file() or path.is_symlink():
                continue
            try:
                key, seed = read_seed_row(parse_json(read_bounded(path, 8192)), 'ai')
            except (OSError, ValueError, OverflowError):
                continue
            if key[1] == path.stem:
                seeds.setdefault(key, seed)
    return seeds


def load_seeds(root):
    """Cached priors keyed by (exercise ID, version). Read-only for callers.

    The operator command only creates immutable, atomically published AI seed
    files. Adding one changes the directory stamp even on a running server.
    """
    directory = Path(root) / 'exercises'
    return _loaded_seeds(directory, _stamp(directory / HISTORY_FILE), _stamp(directory / AI_DIRECTORY))
