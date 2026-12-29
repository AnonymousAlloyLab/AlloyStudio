"""Finite delivery provenance and credential-pattern checks."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

from scripts.prepare_private_data import validate_pair

ROOT = Path(__file__).resolve().parents[1]


class RepositoryTests(unittest.TestCase):
    def test_bundled_catalogue_and_all_candidate_source_witnesses_validate(self):
        catalogue, pools = validate_pair(
            (ROOT / 'exercises/catalogue.json').read_bytes(),
            (ROOT / 'exercises/correct-pools.json').read_bytes())
        self.assertEqual(len(catalogue['exercises']), 181)
        self.assertEqual(len(pools['pools']), 181)
        self.assertEqual(sum(len(pool['candidates']) for pool in pools['pools']), 7731)

    def test_vendored_framework_matches_snapshot(self):
        vendor = ROOT / 'vendor/acgn'
        snapshot = json.loads((vendor / 'snapshot.json').read_text())
        expected = {entry['path']: entry['sha256'] for entry in snapshot['files']}
        self.assertEqual(len(expected), len(snapshot['files']))
        actual = {p.relative_to(vendor).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                  for p in vendor.rglob('*') if p.is_file() and p.name != 'snapshot.json'}
        self.assertEqual(actual.keys(), expected.keys())
        self.assertEqual([path for path in expected if actual[path] != expected[path]], [])
        self.assertEqual(snapshot['upstreamTag'], 'v3.8.3')
        self.assertEqual(snapshot['commit'], '0c0347d5884d7441ea826b8cc4c85345d6b01478')
        self.assertEqual(snapshot['previousUpstreamCommit'], '37b8cb94cae5ab5f1c2acfd945713a7780bcb7ab')

        patches = snapshot['localPatches']
        patch_paths = {
            'parser-source-origins': {
                'src/is/fivefivefive/ACGN/asg/AugmentedNode.java',
                'src/is/fivefivefive/ACGN/visitor/MASGVisitor.java',
                'src/is/fivefivefive/CanDis/core/EGraphNode.java',
                'src/is/fivefivefive/CanDis/core/NormalForm.java',
                'src/is/fivefivefive/CanDis/core/QuantiVar.java',
                'src/is/fivefivefive/CanDis/ir/IRAgent.java',
            },
            'canonical-residual-quantifier-rendering': {
                'src/is/fivefivefive/CanDis/core/CanonicalDistance.java',
            },
            'request-work-budget': {
                'src/is/fivefivefive/ACGN/asg/AugmentedNode.java',
                'src/is/fivefivefive/CanDis/WorkBudget.java',
                'src/is/fivefivefive/CanDis/augmentation/rules/PredicateNormalizer.java',
                'src/is/fivefivefive/CanDis/augmentation/rules/RankedRules.java',
                'src/is/fivefivefive/CanDis/core/CanonicalDistance.java',
                'src/is/fivefivefive/CanDis/core/CoScopedDeclarationSelection.java',
                'src/is/fivefivefive/CanDis/core/EGraphNode.java',
                'src/is/fivefivefive/CanDis/core/FastBinderOrbit.java',
                'src/is/fivefivefive/CanDis/core/FastGroupedDeclarationOrbit.java',
                'src/is/fivefivefive/CanDis/core/FastPaidDeclarationAlignment.java',
                'src/is/fivefivefive/CanDis/core/FastPrefixSource.java',
                'src/is/fivefivefive/CanDis/core/FastSetDedup.java',
                'src/is/fivefivefive/CanDis/core/JoinSegmentation.java',
                'src/is/fivefivefive/CanDis/core/LocalBinderTransport.java',
                'src/is/fivefivefive/CanDis/core/LocalQuantifierRules.java',
                'src/is/fivefivefive/CanDis/core/OrderedTreeEditDistance.java',
                'src/is/fivefivefive/CanDis/core/SlotPermutationGroup.java',
                'src/is/fivefivefive/CanDis/core/SourceDependencyScope.java',
                'src/is/fivefivefive/CanDis/core/UnusedBindingEvidenceTest.java',
                'src/is/fivefivefive/CanDis/core/V3WorkBudgetTest.java',
                'src/is/fivefivefive/CanDis/ir/IRAgent.java',
                'src/is/fivefivefive/CanDis/metric/MatrixReplay.java',
                'src/is/fivefivefive/CanDis/metric/TraceResources.java',
            },
            'bundled-library-call-signatures': {
                'src/is/fivefivefive/ACGN/alloy/AlloyLibraryCallableLedger.java',
                'src/is/fivefivefive/ACGN/visitor/CompiledImports.java',
                'src/is/fivefivefive/ACGN/visitor/MASGVisitor.java',
                'src/is/fivefivefive/CanDis/CallAuthorityTransitionsRegressionTest.java',
            },
        }
        self.assertEqual([patch['id'] for patch in patches], list(patch_paths))
        added_paths = {
            'src/is/fivefivefive/CanDis/WorkBudget.java',
            'src/is/fivefivefive/CanDis/core/V3WorkBudgetTest.java',
        }
        upstream_bases = {}
        for patch in patches:
            paths = {entry['path'] for entry in patch['files']}
            self.assertEqual(len(paths), len(patch['files']))
            self.assertEqual(paths, patch_paths[patch['id']])
            for entry in patch['files']:
                path = entry['path']
                self.assertIn(path, expected)
                if path in added_paths:
                    self.assertEqual(entry, {'path': path, 'added': True})
                    continue
                self.assertEqual(set(entry), {'path', 'baseSha256'})
                upstream_hash = entry['baseSha256']
                self.assertRegex(upstream_hash, r'^[0-9a-f]{64}$')
                self.assertNotEqual(upstream_hash, expected[path])
                self.assertEqual(upstream_bases.setdefault(path, upstream_hash), upstream_hash)

        # Digest of the sorted path<TAB>SHA256<LF> records taken directly from
        # the tagged Git blobs under src/, lib/, LICENSE and the three vendored
        # upstream documents. Reconstruct it offline even on a deployed clone.
        upstream_paths = sorted(expected.keys() - added_paths)
        self.assertEqual(len(upstream_paths), 712)
        records = ''.join(f'{path}\t{upstream_bases.get(path, expected[path])}\n'
                          for path in upstream_paths)
        self.assertEqual(hashlib.sha256(records.encode('utf-8')).hexdigest(),
                         'e10ccaaf8184817d76491a8200d3eb8d93bd5eba04ac78536518519421c0a7b7')

    def test_no_credential_files_or_token_patterns_in_delivery_source(self):
        token = re.compile(rb'sk-(?:proj-)?[A-Za-z0-9_-]{40,}')
        excluded = {'.git', 'node_modules', 'build', '__pycache__', 'runs', 'secrets'}
        for path in ROOT.rglob('*'):
            relative = path.relative_to(ROOT)
            if set(relative.parts) & excluded or not path.is_file(): continue
            # Local credentials are outside delivery source. Never open them;
            # the separate Git witness checks their exclusion from a commit.
            if (path.name in ('openai.local.json', 'ai.local.json', 'admin.local.json', '.env')
                    or path.name.startswith('.admin-config-') and path.name.endswith('.tmp')
                    or path.name.startswith('.env.') and path.name != '.env.example'):
                continue
            self.assertNotIn(path.suffix, ('.key', '.pem'), 'Credential file in source tree')
            self.assertIsNone(token.search(path.read_bytes()), 'Token-shaped credential in ' + str(relative))

    def test_windows_checkout_preserves_shell_and_vendored_snapshot_bytes(self):
        # Build a repository from ordinary source files: closure snapshots have
        # no .git and must not depend on developer checkout configuration.
        with tempfile.TemporaryDirectory(prefix='alloy-checkout-bytes-') as directory:
            base = Path(directory)
            source, checkout = base / 'source', base / 'Windows clone with spaces'
            source.mkdir()
            shutil.copy2(ROOT / '.gitattributes', source / '.gitattributes')
            shutil.copytree(ROOT / 'vendor/acgn', source / 'vendor/acgn')
            shell_paths = sorted({path.relative_to(ROOT) for folder in ('scripts', 'engine')
                                  for path in (ROOT / folder).rglob('*.sh')})
            tracked_inputs = [*shell_paths, Path('exercises/catalogue.json'),
                              Path('exercises/correct-pools.json'), Path('exercises/exercises.sqlite3'),
                              Path('sql/schema.json'), Path('sql/queries.json'),
                              Path('sql/compiled-queries.json'), Path('vendor/sqlean/provenance.json')]
            for relative in tracked_inputs:
                target = source / relative
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(ROOT / relative, target)
            environment = {'GIT_CONFIG_NOSYSTEM': '1', 'GIT_CONFIG_GLOBAL': os.devnull}
            executable = shutil.which('git')
            self.assertIsNotNone(executable, 'The checkout byte-preservation witness requires Git.')

            def git(*arguments, cwd=source):
                completed = subprocess.run([executable, *arguments], cwd=cwd, env=environment,
                                           capture_output=True, timeout=30, check=False)
                self.assertEqual(completed.returncode, 0, 'Git byte-preservation fixture failed')

            git('init', '--quiet', '--template=')
            git('-c', 'core.autocrlf=true', 'add', '--', '.')
            git('-c', 'user.name=Checkout byte witness', '-c', 'user.email=checkout@example.invalid',
                '-c', 'commit.gpgSign=false', 'commit', '--quiet', '-m', 'Byte preservation fixture')
            git('-c', 'core.autocrlf=true', 'clone', '--quiet', '--no-hardlinks', str(source), str(checkout), cwd=base)
            for relative in tracked_inputs:
                self.assertEqual((checkout / relative).read_bytes(), (ROOT / relative).read_bytes(),
                                 'Git changed a tracked deployment input')
            for relative in shell_paths:
                self.assertNotIn(b'\r\n', (checkout / relative).read_bytes(), 'Bash entrypoint gained CRLF bytes')
            snapshot = json.loads((ROOT / 'vendor/acgn/snapshot.json').read_text())
            for entry in snapshot['files']:
                actual = hashlib.sha256((checkout / 'vendor/acgn' / entry['path']).read_bytes()).hexdigest()
                self.assertEqual(actual, entry['sha256'], 'Git changed a hash-bound vendor input')

    def test_git_admits_bundled_data_and_excludes_local_credentials(self):
        # A closure snapshot has no .git. Exercise the actual ignore rules in a
        # new repository without reading this checkout's Git config or history.
        with tempfile.TemporaryDirectory(prefix='alloy-ignore-') as directory:
            root = Path(directory)
            shutil.copy2(ROOT / '.gitignore', root / '.gitignore')
            environment = {'HOME': directory, 'USERPROFILE': directory,
                           'GIT_CONFIG_NOSYSTEM': '1', 'GIT_CONFIG_GLOBAL': os.devnull}
            git = shutil.which('git')
            self.assertIsNotNone(git, 'The source-distribution witness requires Git.')
            subprocess.run([git, 'init', '--quiet', '--template=', directory],
                           env=environment, capture_output=True, check=True, timeout=10)
            admitted = {'exercises/catalogue.json', 'exercises/correct-pools.json',
                        'exercises/exercises.sqlite3', 'sql/schema.json', 'sql/queries.json',
                        'sql/compiled-queries.json', 'vendor/sqlean/provenance.json', '.env.example'}
            excluded = {'.env', '.env.local', 'openai.local.json', 'ai.local.json', 'admin.local.json',
                        'nested/admin.local.json', '.admin-config-fixture.tmp', 'secrets/openai.key',
                        'nested/token.key', 'nested/certificate.pem', 'closure/runs/result.json',
                        'exercises/exercises.sqlite3-wal', 'exercises/exercises.sqlite3-shm',
                        'exercises/exercises.sqlite3-journal', 'exercises/.exercise-migration-fixture',
                        'exercises/.exercise-restore-fixture/backup.sqlite3'}
            result = subprocess.run([git, 'check-ignore', '--no-index', '--stdin'],
                                    cwd=root, env=environment, input='\n'.join(sorted(admitted | excluded)) + '\n',
                                    text=True, capture_output=True, check=False, timeout=10)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(set(result.stdout.splitlines()), excluded)


if __name__ == '__main__': unittest.main()
