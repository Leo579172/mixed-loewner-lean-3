#!/usr/bin/env python3
"""Statically audit the public statement boundary and project import graph.

This source audit is not a substitute for Lean elaboration and axiom checking.
--write regenerates inventories; --require-resolved rejects unavailable external
source dependencies instead of recording a partial inventory.
"""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
STATEMENT = 'MixedLoewner.MainStatements'
ALLOWED = {f'MixedLoewner.{name}' for name in (
    'MainStatements', 'MainPrerequisites', 'MainDefinitions',
    'MainBranchDefinitions', 'MainCoordinateDefinitions', 'MainSheetDefinitions',
)}


def read_text(path):
    # Lean sources are UTF-8, with an optional BOM; never use the Windows locale.
    return path.read_text(encoding='utf-8-sig')


def clean_lean(text):
    """Remove nested comments and string contents, preserving line boundaries."""
    out = []
    i = depth = 0
    quoted = False
    while i < len(text):
        pair = text[i:i + 2]
        if depth:
            if pair == '/-':
                depth += 1
                i += 2
            elif pair == '-/':
                depth -= 1
                i += 2
            else:
                if text[i] == '\n':
                    out.append('\n')
                i += 1
        elif quoted:
            if text[i] == '\\':
                i += 2
            elif text[i] == '"':
                quoted = False
                out.append(' ')
                i += 1
            else:
                if text[i] == '\n':
                    out.append('\n')
                i += 1
        elif pair == '/-':
            depth = 1
            out.append(' ')
            i += 2
        elif pair == '--':
            j = text.find('\n', i)
            i = len(text) if j < 0 else j
        elif text[i] == '"':
            quoted = True
            out.append(' ')
            i += 1
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)


def imports(text):
    # One import command may name several modules on the same line.
    result = []
    for line in clean_lean(text).splitlines():
        match = re.match(r'^\s*(?:(?:public|private)\s+)?import\s+(.+)$', line)
        if match:
            result.extend(re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*", match.group(1)))
    return result


def closure(start, graph):
    seen, todo = set(), list(start)
    while todo:
        node = todo.pop()
        if node not in seen:
            seen.add(node)
            todo.extend(graph.get(node, []))
    return seen


def check_cycles(graph):
    done, active, trail = set(), set(), []

    def visit(node):
        if node in active:
            cycle = trail[trail.index(node):] + [node]
            raise ValueError('Project import cycle: ' + ' -> '.join(cycle))
        if node in done:
            return
        active.add(node)
        trail.append(node)
        for dep in graph[node]:
            if dep in graph:
                visit(dep)
        trail.pop()
        active.remove(node)
        done.add(node)

    for node in sorted(graph):
        visit(node)


def project_module(name):
    return name == 'MixedLoewner' or name.startswith('MixedLoewner.')


def audit(root=ROOT):
    source = {
        'MixedLoewner.' + '.'.join(p.relative_to(root / 'MixedLoewner').with_suffix('').parts): p
        for p in sorted((root / 'MixedLoewner').rglob('*.lean'))
    }
    if not source:
        raise ValueError('No MixedLoewner source modules found')
    texts = {name: read_text(path) for name, path in source.items()}
    graph = {name: imports(text) for name, text in texts.items()}
    entry_imports = imports(read_text(root / 'MixedLoewner.lean'))
    graph_with_entry = {'MixedLoewner': entry_imports, **graph}
    for name, deps in graph_with_entry.items():
        for dep in deps:
            if project_module(dep) and dep not in graph_with_entry:
                raise ValueError(f'Missing project import: {name} -> {dep}')
    check_cycles(graph_with_entry)

    public = closure([STATEMENT], graph)
    project = {name for name in public if project_module(name)}
    if project != ALLOWED:
        raise ValueError('Unexpected project definition closure: '
                         f'added={sorted(project - ALLOWED)}; missing={sorted(ALLOWED - project)}')
    # This larger optional reading boundary must also contain definitions only.
    readable = {name for name, path in source.items()
                if path.stem.startswith('Main') or path.stem == 'AnalyticBranchDefinitions'}
    readable_closure = {name for name in closure(readable, graph) if project_module(name)}
    if not readable_closure <= readable:
        raise ValueError('Main*/AnalyticBranchDefinitions imports outside the definition boundary: '
                         + repr(sorted(readable_closure - readable)))
    declaration = re.compile(
        r'^\s*(?:@\[[^\]]*\]\s*)*'
        r'(?:(?:private|protected|public|noncomputable|unsafe|partial)\s+)*'
        r'(?:theorem|lemma|axiom|opaque)\s', re.M)
    for name in sorted(readable):
        if declaration.search(clean_lean(texts[name])):
            raise ValueError(f'Unexpected proof/opaque declaration in definition layer: {name}')
    unused = set(graph) - closure(entry_imports, graph)
    if unused:
        raise ValueError(f'Unneeded project source modules: {sorted(unused)}')
    external = sorted(name for name in public if not project_module(name))
    return source, graph, project, readable, external


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=True) + '\n', encoding='utf-8')


def transitive_inventory(root, source):
    paths = dict(source)
    packages = root / '.lake/packages'
    if packages.exists():
        for package in sorted(packages.iterdir()):
            for path in package.rglob('*.lean'):
                rel = path.relative_to(package)
                if '.lake' not in rel.parts and '.git' not in rel.parts:
                    paths.setdefault('.'.join(rel.with_suffix('').parts), path)
    lean = shutil.which('lean')
    if lean:
        prefix = Path(subprocess.run(
            [lean, '--print-prefix'], check=True, capture_output=True,
            text=True, encoding='utf-8', cwd=root).stdout.strip())
        core = prefix / 'src/lean'
        for path in core.rglob('*.lean'):
            paths.setdefault('.'.join(path.relative_to(core).with_suffix('').parts), path)
    fullgraph, seen, unresolved = {}, set(), set()
    todo = [STATEMENT]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        if name not in paths:
            unresolved.add(name)
            continue
        text = read_text(paths[name])
        deps = imports(text)
        if not re.search(r'^\s*prelude\s*$', clean_lean(text), re.M):
            deps = ['Init'] + deps
        fullgraph[name] = deps
        todo.extend(deps)
    return {
        'scope': 'Source imports recursively resolved from project, pinned package and available toolchain sources, including implicit Init for non-prelude modules. This is not a kernel build.',
        'complete': not unresolved,
        'modules': sorted(seen),
        'toolchain_or_unresolved_modules': sorted(unresolved),
        'edges': {name: fullgraph[name] for name in sorted(fullgraph)},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate dependency inventories')
    parser.add_argument('--require-resolved', action='store_true', help='fail if transitive external import sources are unavailable')
    args = parser.parse_args()
    try:
        source, graph, project, readable, external = audit()
        print(f'PASS (source audit): {len(project) - 1} required definition modules; '
              f'{len(readable)} modules in Main*/AnalyticBranchDefinitions; '
              f'{len(external)} direct external imports; {len(graph)} retained project modules; '
              'no project cycles, missing imports, or unused source modules.')
        if args.write or args.require_resolved:
            report = transitive_inventory(ROOT, source)
            if args.write:
                dest = ROOT / 'verification'
                dest.mkdir(exist_ok=True)
                write_json(dest / 'MAIN_DEFINITION_DEPENDENCIES.json', {
                    'statement_module': STATEMENT,
                    'project_definition_modules': sorted(project - {STATEMENT}),
                    'readable_definition_boundary': sorted(readable),
                    'direct_external_modules': external,
                    'imports': {name: graph[name] for name in sorted(project)},
                })
                write_json(dest / 'PROJECT_IMPORTS.json', graph)
                write_json(dest / 'MAIN_TRANSITIVE_IMPORTS.json', report)
            unresolved = report['toolchain_or_unresolved_modules']
            if unresolved:
                print(f'INCOMPLETE external source inventory: {len(unresolved)} unresolved modules; '
                      'see MAIN_TRANSITIVE_IMPORTS.json when using --write.')
                if args.require_resolved:
                    raise ValueError('External transitive import sources unavailable: ' + ', '.join(unresolved))
            else:
                print(f"PASS: resolved all {len(report['modules'])} transitive import sources.")
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        raise SystemExit(f'FAIL: {error}') from error


if __name__ == '__main__':
    main()
