#!/usr/bin/env python3
"""Compile the six public statement files with every project proof unavailable.

Requires the pinned Lean toolchain and the Mathlib package cache. Run from any
working directory with `python scripts/check_statement_isolation.py`.
Only dependency-package/core olean paths and a fresh temporary directory are
placed on LEAN_PATH; the original project build directory is excluded.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from check_dependencies import ALLOWED, ROOT, STATEMENT, audit


def run(lake):
    source, graph, _, _, _ = audit()
    probe = 'import json,os,shutil; print(json.dumps({"lean":shutil.which("lean"), "path":os.environ.get("LEAN_PATH","")}))'
    configuration = json.loads(subprocess.run(
        [lake, 'env', sys.executable, '-c', probe], cwd=ROOT,
        check=True, capture_output=True, text=True, encoding='utf-8').stdout)
    lean = configuration['lean']
    if not lean:
        raise ValueError('Lake did not provide a Lean executable')
    core = Path(subprocess.run(
        [lean, '--print-prefix'], check=True, capture_output=True,
        text=True, encoding='utf-8').stdout.strip()).resolve() / 'lib/lean'
    packages = (ROOT / '.lake/packages').resolve()
    project_build = (ROOT / '.lake/build/lib/lean').resolve()
    dependencies = []
    for value in configuration['path'].split(os.pathsep):
        if not value:
            continue
        path = (ROOT / value).resolve()
        if path == project_build:
            continue
        if path != core and packages not in path.parents:
            raise ValueError(f'Unexpected external search path: {path}')
        # A dependency package must not secretly provide project proof artifacts.
        if (path / 'MixedLoewner').exists() or (path / 'MixedLoewner.olean').exists():
            raise ValueError(f'Dependency search path contains MixedLoewner artifacts: {path}')
        dependencies.append(path)

    order, visited = [], set()

    def visit(name):
        if name in visited:
            return
        visited.add(name)
        for dep in graph[name]:
            if dep in ALLOWED:
                visit(dep)
        order.append(name)

    visit(STATEMENT)
    if set(order) != ALLOWED:
        raise ValueError('The public statement closure differs from the six allowed modules')
    with tempfile.TemporaryDirectory(prefix='mixed-loewner-statements-') as directory:
        isolated = Path(directory)
        for name in order:
            target = isolated.joinpath(*name.split('.')).with_suffix('.lean')
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source[name], target)
        shutil.copyfile(ROOT / 'VerifyMainDefinitions.lean', isolated / 'VerifyMainDefinitions.lean')
        environment = os.environ.copy()
        environment['LEAN_PATH'] = os.pathsep.join(map(str, [isolated, *dependencies]))
        environment.pop('LEAN_SRC_PATH', None)
        print('Compiling only the six statement modules in a fresh directory.', flush=True)
        print('Original project proof sources and olean paths are absent.', flush=True)
        for name in order:
            relative = Path(*name.split('.'))
            print(f'CHECK {name}', flush=True)
            subprocess.run(
                [lean, '-o', str(relative.with_suffix('.olean')), str(relative.with_suffix('.lean'))],
                cwd=isolated, env=environment, check=True)
        subprocess.run([lean, 'VerifyMainDefinitions.lean'], cwd=isolated, env=environment, check=True)
        print('PASS: isolated public statements compiled; definition-boundary check passed.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default=shutil.which('lake') or 'lake', help='path to Lake, if not on PATH')
    args = parser.parse_args()
    try:
        run(args.lake)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        raise SystemExit(f'FAIL: {error}') from error


if __name__ == '__main__':
    main()
