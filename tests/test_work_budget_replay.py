"""Check replay isolation against Git's real tracked and untracked file state."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from scripts import ci_dashboard, replay_work_budget as replay


class WorkBudgetReplayTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        history = self.root / replay.HISTORY
        history.mkdir(parents=True)
        self.snapshot = history / 'snapshot'
        original = replay.ROOT / replay.HISTORY
        shutil.copyfile(original / 'report.json', history / 'report.json')
        shutil.copytree(original / 'snapshot', self.snapshot,
                        ignore=shutil.ignore_patterns('evidence', '__pycache__'))

    def test_replay_outputs_leave_git_clean_but_real_edits_mark_checks_stale(self):
        for file in ('.gitignore', 'scripts/replay_work_budget.py', 'scripts/source_freshness.py'):
            target = self.root / file
            target.parent.mkdir(exist_ok=True)
            shutil.copyfile(replay.ROOT / file, target)
        env = dict(os.environ, GIT_CONFIG_NOSYSTEM='1', GIT_CONFIG_GLOBAL=os.devnull,
                   ELAN_HOME=str(self.root / 'missing-toolchain'))
        for args in (['init', '--quiet', '--template='], ['add', '.'],
                     ['-c', 'user.name=Test', '-c', 'user.email=test@example.invalid',
                      '-c', 'commit.gpgSign=false', 'commit', '--quiet', '-m', 'Fixture']):
            subprocess.run(['git', *args], cwd=self.root, env=env, check=True, timeout=15)
        sha = ci_dashboard.revision(self.root)['sha']
        self.assertIsNotNone(sha)
        reports = self.root / 'build/ci'
        reports.mkdir(parents=True)
        for name in ci_dashboard.CHECKS:
            (reports / (name + '.json')).write_text(json.dumps(
                dict(check=name, revision=sha, dirty=False, status='PASS')))

        # A missing toolchain exercises the actual report writer without running
        # Lean in the Python suite. The CI proof step covers successful replay.
        result = subprocess.run([sys.executable, 'scripts/replay_work_budget.py'],
                                cwd=self.root, env=env, capture_output=True, timeout=15)
        self.assertEqual(result.returncode, 2)
        info = json.loads(result.stdout)
        self.assertEqual(info['status'], 'INFRASTRUCTURE_FAILURE')
        report = Path(info['report'])
        self.assertTrue(report.is_file())
        self.assertTrue(report.resolve().is_relative_to(self.root.resolve() / 'build'))
        self.assertFalse((self.snapshot / 'closure/work-budget/evidence').exists())
        snapshot = ci_dashboard.build_snapshot(self.root)
        self.assertEqual(snapshot['revision'], {'sha': sha, 'dirty': False})
        self.assertTrue(all(c['current'] for c in snapshot['checks']))
        self.assertFalse(snapshot['closure']['current'])

        for file in (self.snapshot / 'closure/work-budget/evidence/notes.txt',
                     self.root / 'scripts/source_freshness.py'):
            with self.subTest(file=file.name):
                file.parent.mkdir(parents=True, exist_ok=True)
                original = file.read_bytes() if file.exists() else None
                file.write_text('local change\n')
                snapshot = ci_dashboard.build_snapshot(self.root)
                self.assertTrue(snapshot['revision']['dirty'])
                self.assertFalse(any(c['current'] for c in snapshot['checks']))
                if original is None:
                    file.unlink()
                else:
                    file.write_bytes(original)
                self.assertFalse(ci_dashboard.revision(self.root)['dirty'])

    def test_stage_copies_only_frozen_inputs_to_a_fresh_directory(self):
        old = self.snapshot / 'closure/work-budget/evidence/replay-old/report.json'
        old.parent.mkdir(parents=True)
        old.write_text('{}')
        first = replay.stage_snapshot(self.root)
        second = replay.stage_snapshot(self.root)
        self.assertNotEqual(first, second)
        self.assertTrue((first / 'scripts/verify_work_budget.py').is_file())
        self.assertFalse((first / old.relative_to(self.snapshot)).exists())
        self.assertTrue(old.exists())

    def test_changed_verifier_and_changed_input_manifest_are_rejected(self):
        (self.snapshot / 'scripts/verify_work_budget.py').write_text('raise SystemExit(0)')
        with self.assertRaisesRegex(ValueError, 'input changed'):
            replay.stage_snapshot(self.root)
        (self.snapshot.parent / 'report.json').write_text('{"inputs":{}}')
        with self.assertRaisesRegex(ValueError, 'report changed'):
            replay.stage_snapshot(self.root)
