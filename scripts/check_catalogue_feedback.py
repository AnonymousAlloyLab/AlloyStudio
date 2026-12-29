#!/usr/bin/env python3
"""Check both feedback modes against every full correct pool in the release catalogue."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from engine_workers import EnginePool
from runtime_dependencies import open_engine_admission
from scripts.calibrate_work_budget import catalogue, request


# Independent v3.8.3 (0c0347d5) baseline for the 181 quality-selection drafts.
# Prepare each endpoint with Canonical.prepareIndependent, select the first
# minimum over the complete pool and replay it with Canonical.evaluateWithTrace.
# Hash UTF-8 TSV rows sorted by exercise ID, with LF endings and no header.
V383_DRAFT_SHA256 = '0c80e81d4b8ed4cc1a280b718457f5bdb007c909a7c257c5e7309a42aaf3c705'


def main():
    selection = json.loads((ROOT / 'benchmarks/alloy4fun/protocol/quality-selection-181.json').read_text())
    drafts = {case['exercise_id']: case['learner_body'] for case in selection['cases']}
    exercises = list(catalogue())
    if len(exercises) != 181 or set(drafts) != {row[0] for row, _, _ in exercises}:
        raise ValueError('Run this release check against the bundled 181-exercise catalogue.')

    cases = [(kind, metric, row, references, body)
             for row, references, oracle in exercises
             for kind, body in [('oracle', oracle), ('draft', drafts[row[0]])]
             for metric in ('canonical', 'ast')]
    open_engine_admission(ROOT)
    pool = EnginePool(ROOT, shutil.which('java'), feedback_workers=2)

    def check(case):
        kind, metric, row, references, body = case
        size = len(references)
        comparison = {'complete': True, 'poolSize': size, 'evaluatedCandidates': size,
                      'strategy': 'nearest-known-correct'}
        replay = 'astReplayVerified' if metric == 'ast' else 'matrixReplayVerified'
        passed = False
        score = None
        try:
            result = pool.evaluate('feedback', request(row, references, body, metric), 8)
            if result.get('status') == 'ok':
                trace = result['trace']
                distance = result['distance']
                operations = result['operations']
                passed = (result['comparison'] == comparison and trace[replay] is True
                          and trace['matchesDistance'] is True and trace['cost'] == distance
                          and sum(op['cost'] for op in operations) == distance
                          and (kind != 'oracle' or (distance == 0 and operations == [])))
                if passed and kind == 'draft' and metric == 'canonical':
                    parts = result['breakdown']
                    score = (row[0], size, distance, parts['temporal'], parts['quantifier'], parts['matrix'])
        except Exception:
            # A failed request counts against its cohort. Keep model text and
            # private worker diagnostics out of the public release summary.
            passed = False
        return (row[0], kind, metric, passed, score)

    try:
        with ThreadPoolExecutor(max_workers=2) as executor:
            rows = list(executor.map(check, cases))
        failed = [{'exercise': exercise, 'input': kind, 'metric': metric}
                  for exercise, kind, metric, ok, _ in rows if not ok]
        scores = sorted(score for *_, score in rows if score is not None)
        records = ''.join('\t'.join(map(str, score)) + '\n' for score in scores)
        digest = hashlib.sha256(records.encode('utf-8')).hexdigest()
        matches = len(scores) == len(exercises) and digest == V383_DRAFT_SHA256
        passed = not failed and matches
        print(json.dumps({'status': 'PASS' if passed else 'FAIL', 'exercises': len(exercises),
                          'referenceBodies': sum(len(refs) for _, refs, _ in exercises),
                          'passed': Counter(kind + '-' + metric for _, kind, metric, ok, _ in rows if ok),
                          'canonicalDrafts': {'count': len(scores), 'sha256': digest, 'matchesV383': matches},
                          'failed': failed, 'jvmLaunches': pool.stats()['launches']}, indent=2))
        return int(not passed)
    finally:
        pool.close()


if __name__ == '__main__':
    sys.exit(main())
