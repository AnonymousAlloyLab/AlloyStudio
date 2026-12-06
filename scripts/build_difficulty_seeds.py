#!/usr/bin/env python3
"""Reproduce the bundled exercise difficulty priors from classified Alloy4Fun submissions."""
import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from benchmarks.alloy4fun.prepare import (STATUS, apply_label_correction, canonical, digest,
                                          load_label_corrections, validate_label_corrections)
from difficulty_seeds import HISTORY_FILE, historical_rating
from exercise_store import content_version

# Same path/source/AST-identity inventory as the five-arm experiment, before
# its evaluation-only exclusion of teacher-identical submissions.
INVENTORY_SHA256 = '9a881c9d6a00879b7c283728e5e34b4446ce0dc1f1ba9c0f0e289c425f37313a'
CATALOGUE_SHA256 = 'd01226faae2c3a31e38f242cd5525ce96a97e896e0a74fa4be46f3d5be56a363'


def build_history(corpus, identity_csv):
    catalogue = (ROOT / 'exercises' / 'catalogue.json').read_bytes()
    if digest(catalogue) != CATALOGUE_SHA256:
        raise ValueError('The historical exercise catalogue does not match the pinned revision.')
    records = json.loads(catalogue)['exercises']
    keys = {(r['group'], r['predicate']): r for r in records}
    paths = sorted(p.relative_to(corpus).as_posix() for p in corpus.glob('*/*/*.als'))
    with identity_csv.open(encoding='utf-8', newline='') as stream:
        identical = {r['relativePath'] for r in csv.DictReader(stream)}
    corrections, corrections_hash = load_label_corrections()
    validate_label_corrections(corpus, paths, identical, corrections)
    file_hash = hashlib.sha256()
    counts = defaultdict(Counter)
    labels = Counter()
    for case_id in paths:
        group, category, filename = case_id.split('/')
        key = (group, Path(filename).stem.rsplit('_', 1)[-1])
        if key not in keys or category not in STATUS:
            raise ValueError('Unknown exercise or classification in the submitted corpus.')
        checksum = digest((corpus / case_id).read_bytes())
        file_hash.update(canonical([case_id, checksum, case_id not in identical]).encode())
        source = STATUS[category]
        row = dict(case_id=case_id, source_sha256=checksum, source_cohort_status=source, cohort_status=source)
        apply_label_correction(row, corrections.get(case_id))
        counts[key][row['cohort_status']] += 1
        labels[row['cohort_status']] += 1
    if file_hash.hexdigest() != INVENTORY_SHA256 or set(counts) != set(keys):
        raise ValueError('Historical input inventory differs from the pinned corpus.')
    rows = []
    for record in sorted(records, key=lambda r: r['id']):
        outcomes = counts[(record['group'], record['predicate'])]
        attempts, correct = sum(outcomes.values()), outcomes['CORRECT']
        rows.append(dict(id=record['id'], contentVersion=content_version(record),
                         attempts=attempts, correct=correct, rating=historical_rating(correct, attempts)))
    return dict(schemaVersion=1, cohort=dict(
        submittedFiles=len(paths), correctedLabels=len(corrections), labels=dict(sorted(labels.items())),
        includedTeacherIdentical=len(identical), inventorySha256=file_hash.hexdigest(),
        labelCorrectionsSha256=corrections_hash, catalogueSha256=digest(catalogue),
    ), exercises=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True, help='ACGN classified-data directory')
    parser.add_argument('--identities', type=Path, help='ACGN raw-AST identity audit CSV')
    parser.add_argument('--check', action='store_true', help='Compare with the committed file without writing.')
    args = parser.parse_args()
    try:
        identities = args.identities or args.corpus.parent / 'alloy4fun-augmented/ast_identical_predicate_pairs.csv'
        result = build_history(args.corpus, identities)
        raw = (json.dumps(result, indent=2, ensure_ascii=True) + '\n').encode()
        path = ROOT / 'exercises' / HISTORY_FILE
        if args.check:
            if path.read_bytes() != raw:
                raise ValueError('Generated historical ratings differ from the committed file.')
        else:
            descriptor, filename = tempfile.mkstemp(dir=path.parent)
            temporary = Path(filename)
            try:
                with os.fdopen(descriptor, 'wb') as stream:
                    stream.write(raw)
                temporary.chmod(0o644)
                os.replace(temporary, path)
            finally:
                temporary.unlink(missing_ok=True)
        print(f"Verified {len(result['exercises'])} exercise priors from {result['cohort']['submittedFiles']} submissions.")
        return 0
    except (OSError, KeyError, TypeError, ValueError):
        print('Historical preparation failed. Check the pinned corpus, identity CSV and catalogue.', file=sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
