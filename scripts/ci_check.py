#!/usr/bin/env python3
"""Run a named CI check, publishing safe summaries, never captured model data."""
from __future__ import annotations
import argparse
import json
import os
import shutil
import signal
from pathlib import Path
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.ci_dashboard import CHECKS, count, read_json, revision
from scripts.package_iis import build_package
from scripts.verify_closure import OS_ERROR_CODES, discover_test_sources


def python_outcome_summary(raw, registered, sources=None):
    """Project only source-registered identifiers, never runtime test descriptions."""
    if type(raw) is not dict or type(raw.get('outcomes')) is not dict:
        raise ValueError('Invalid Python outcome report.')
    outcomes = raw['outcomes']
    failed = sorted(identifier for identifier in registered
                    if type(outcomes.get(identifier)) is str
                    and outcomes[identifier] in {'BLOCK', 'UNRESOLVED'})
    details = []
    supplied = raw.get('failureDetails')
    if type(supplied) is dict and sources is not None:
        for identifier in failed:
            detail = supplied.get(identifier)
            if (type(detail) is not dict or type(detail.get('kind')) is not str
                    or detail['kind'] not in {'assertion', 'timeout', 'error'}
                    or identifier not in sources):
                continue
            line = detail.get('line')
            if line is not None and (type(line) is not int or not 1 <= line <= sources[identifier][1]):
                continue
            projected = {'test': identifier, 'line': line, 'kind': detail['kind']}
            phase = detail.get('phase')
            if type(phase) is str and phase in {'setUpClass', 'tearDownClass', 'setUpModule', 'tearDownModule'}:
                projected['phase'] = phase
            code = detail.get('osError')
            if type(code) is str and code in OS_ERROR_CODES:
                projected['osError'] = code
            details.append(projected)
    return {'count': count(raw.get('tests_run')), 'failedRegisteredTests': failed,
            'failureDetails': details}


def build_failure_code(stdout, stderr):
    """Classify known build failures without copying any subprocess text."""
    lines = (stdout + '\n' + stderr).splitlines()
    if any(line.startswith('Package refused: Exercise database validation or consistent backup failed;')
           for line in lines):
        return 'BUILD_DATABASE_BACKUP_FAILED'
    if any(line.startswith('Package refused:') for line in lines):
        return 'BUILD_PACKAGE_REFUSED'
    if any(line.startswith('Private data preparation failed [') for line in lines):
        return 'BUILD_PRIVATE_DATA_FAILED'
    return 'BUILD_FAILED'


def build_command(environment, *, platform_name=None):
    """Use Git for Windows' Bash, never the unrelated System32 WSL launcher."""
    if (os.name if platform_name is None else platform_name) != 'nt':
        return ['bash', './scripts/build.sh']
    git = shutil.which('git', path=environment.get('PATH'))
    if git is None:
        raise OSError('Git for Windows is required for the Bash build entrypoint.')
    directory = Path(git).resolve().parent
    # Standard installers expose cmd/git.exe or bin/git.exe; portable/MSYS
    # layouts can expose mingw64/bin/git.exe or mingw32/bin/git.exe instead.
    roots = [directory.parent]
    if directory.name.lower() == 'bin' and directory.parent.name.lower() in {'mingw64', 'mingw32', 'usr'}:
        roots.insert(0, directory.parent.parent)
    for install in roots:
        for relative in ('bin/bash.exe', 'usr/bin/bash.exe'):
            candidate = install / relative
            if candidate.is_file():
                return [str(candidate), './scripts/build.sh']
    raise OSError('The selected Git installation does not include Git Bash.')


def python_progress(path, registered):
    """Only export a source-registered test ID and a bounded counter."""
    if not path.is_file():
        return {}
    raw = read_json(path)
    if type(raw) is dict:
        identifier, started = raw.get('lastStarted'), raw.get('started')
        if (type(identifier) is str and identifier in registered
                and type(started) is int and 1 <= started <= len(registered)):
            return {'lastStarted': identifier, 'started': started}
    return {}


def run_python(command, *, cwd, env, registered, timeout):
    # The final private report is authoritative. Do not buffer unbounded
    # unittest output or wait for inherited stdout/stderr pipes on timeout.
    with tempfile.TemporaryDirectory(dir=env['TMPDIR']) as directory:
        progress = Path(directory) / 'progress.json'
        process = subprocess.Popen([*command, '--unittest-progress', str(progress)],
                                   cwd=cwd, env=env, start_new_session=(os.name == 'posix'),
                                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        deadline = time.monotonic() + timeout
        try:
            while True:
                remaining = max(0, deadline - time.monotonic())
                try:
                    code = process.wait(timeout=min(60, remaining))
                    return subprocess.CompletedProcess(command, code)
                except subprocess.TimeoutExpired:
                    print(json.dumps({'pythonProgress': python_progress(progress, registered)}),
                          file=sys.stderr, flush=True)
                    if time.monotonic() >= deadline:
                        raise subprocess.TimeoutExpired(command, timeout) from None
        finally:
            if process.poll() is None:
                # The suite starts Java, Node and Python children. Terminate
                # the whole isolated Linux group if the suite stops responding.
                try:
                    if os.name == 'posix':
                        os.killpg(process.pid, signal.SIGKILL)
                    else:
                        process.kill()
                except ProcessLookupError:
                    pass
                process.wait(timeout=5)


def execute(name, root=ROOT):
    root = Path(root)
    output = root / 'build/ci'
    output.mkdir(parents=True, exist_ok=True)
    before = revision(root)
    report = {'check': name, 'status': 'FAIL', 'count': None,
              'revision': before['sha'], 'dirty': before['dirty']}
    private_report = output / 'unittest-private.json'
    if name == 'python':
        report['failedRegisteredTests'] = []
        report['failureDetails'] = []
    # Browser profiles/shared-memory fallback and child runtimes must not fill
    # the host's shared temporary directory. Keep diagnostic leftovers owned by
    # this checkout too; a full /tmp directory index can fail despite free disk.
    scratch = (output / 'tmp').resolve()
    scratch.mkdir(parents=True, exist_ok=True)
    environment = dict(os.environ, OPENAI_DISABLED='1', TMPDIR=str(scratch),
                       TMP=str(scratch), TEMP=str(scratch))
    commands = {
        'build': None,
        'runtime': [sys.executable, 'runtime_dependencies.py', '--java', 'java'],
        'python': [sys.executable, 'scripts/verify_closure.py', '--unittest-report', 'build/ci/unittest-private.json'],
        'browser': ['node', 'tests/browser-suite.mjs'],
        'dashboard': ['node', 'tests/dashboard.mjs'],
    }
    try:
        if name == 'python':
            # A failed child must never inherit a successful previous report.
            private_report.unlink(missing_ok=True)
            sources = discover_test_sources(root)
            registered = frozenset(sources)
        if name == 'build':
            commands[name] = build_command(environment)
        elif name == 'browser':
            # The frozen browser fixture uses a stable filename. Deployment
            # builds use timestamped names; assemble this private test input
            # explicitly from the classes prepared by the preceding build.
            build_package(root, root / 'build/iis/alloy-studio-iis.zip')
        if name == 'python':
            result = run_python(commands[name], cwd=root, env=environment,
                                registered=registered, timeout=45 * 60)
        else:
            result = subprocess.run(commands[name], cwd=root, env=environment, capture_output=True,
                                    text=True, encoding='utf-8', errors='replace', timeout=30 * 60, check=False)
        if name == 'python':
            if private_report.is_symlink() or not private_report.is_file():
                raise ValueError('Python outcome report must be a regular file.')
            raw = json.loads(private_report.read_text(encoding='utf-8'))
            report.update(python_outcome_summary(raw, registered, sources))
            if (result.returncode == 0 and raw.get('successful') is True
                    and report['count'] is not None
                    and all(value == 'PASS' for value in raw['outcomes'].values())):
                report['status'] = 'PASS'
        elif result.returncode == 0:
            report['status'] = 'PASS'
            if name in {'runtime', 'browser', 'dashboard'}:
                raw = json.loads(result.stdout.strip().splitlines()[-1])
                if raw.get('status') != 'PASS':
                    report['status'] = 'FAIL'
                report['count'] = count(raw.get('engine', {}).get('checks') if name == 'runtime' else raw.get('checks'))
        elif name == 'build':
            report['failure_code'] = build_failure_code(result.stdout, result.stderr)
        # Captured stdout/stderr are intentionally not logged or uploaded: assertion
        # failures can contain private models. Python names are projected from
        # the frozen source registry; all other diagnostic codes are fixed.
    except subprocess.TimeoutExpired:
        report['status'] = 'UNAVAILABLE'
        report['failure_code'] = 'CI_CHECK_TIMEOUT'
    except (OSError, ValueError, KeyError, AttributeError, TypeError, SyntaxError, subprocess.SubprocessError):
        report['status'] = 'UNAVAILABLE'
    finally:
        try:
            private_report.unlink(missing_ok=True)
        except OSError:
            report['status'] = 'UNAVAILABLE'
            report['failure_code'] = 'PRIVATE_REPORT_CLEANUP_FAILED'
    if revision(root) != before:
        report['dirty'] = True
    (output / (name + '.json')).write_text(json.dumps(report, sort_keys=True) + '\n', encoding='utf-8')
    print(json.dumps(report, sort_keys=True))
    return 0 if report['status'] == 'PASS' else 1


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('check', choices=CHECKS)
    raise SystemExit(execute(parser.parse_args().check))
