#!/usr/bin/env python3
"""Run the frozen charged-work verifier in its own build directory."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.source_freshness import observed_path

HISTORY = 'closure/work-budget/evidence/verify-20261005T103541Z-0cba9231'
REPORT_SHA256 = '40261d6b260ada28da7963cbed46f839ee37250eb8abebdd4be74ca1036550aa'


def stage_snapshot(root):
    # The frozen verifier derives both its input and output roots from __file__.
    # Copy only the reviewed inputs, excluding any earlier in-place replay output.
    report = observed_path(root, HISTORY + '/report.json').read_bytes()
    if hashlib.sha256(report).hexdigest() != REPORT_SHA256:
        raise ValueError('Historical work-budget report changed')
    (root / 'build').mkdir(exist_ok=True)
    build = observed_path(root, 'build', directory=True)
    staged = Path(tempfile.mkdtemp(prefix='work-budget-replay-', dir=build))
    for relative, expected in json.loads(report)['inputs'].items():
        data = observed_path(root, f'{HISTORY}/snapshot/{relative}').read_bytes()
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError('Historical work-budget input changed')
        target = staged / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    return staged


def replay(root=ROOT):
    staged = stage_snapshot(root)
    return subprocess.run([sys.executable, '-E', '-s', '-B', 'scripts/verify_work_budget.py', '--replay'],
                          cwd=staged, check=False).returncode


if __name__ == '__main__':
    raise SystemExit(replay())
