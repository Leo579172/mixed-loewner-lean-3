#!/usr/bin/env python3
"""Refresh the package checksum manifest without altering proof-audit records."""
from hashlib import sha256
from pathlib import Path
import os

ROOT = Path(__file__).resolve().parents[1]
SKIP_DIRS = {'.git', '.lake', '__pycache__', '.venv', 'venv', '.pytest_cache'}
TEX_TEMP = {'.aux', '.log', '.out', '.toc', '.fls', '.fdb_latexmk', '.bbl', '.blg', '.synctex.gz'}


def packaged_files():
    for directory, directories, names in os.walk(ROOT):
        directories[:] = [name for name in directories
                           if name not in SKIP_DIRS and not (Path(directory) / name).is_symlink()]
        for name in names:
            path = Path(directory) / name
            relative = path.relative_to(ROOT)
            if path.is_symlink() or relative.as_posix() == 'SHA256SUMS':
                continue
            if name in {'.DS_Store', '.Rhistory'} or path.suffix in {'.pyc', '.olean', '.ilean'}:
                continue
            if relative.parts[0] == 'manuscript' and any(name.endswith(suffix) for suffix in TEX_TEMP):
                continue
            yield path


def main():
    files = sorted(packaged_files(), key=lambda path: path.relative_to(ROOT).as_posix())
    manifest = ''.join(
        sha256(path.read_bytes()).hexdigest() + '  ' + path.relative_to(ROOT).as_posix() + '\n'
        for path in files)
    (ROOT / 'SHA256SUMS').write_text(manifest, encoding='utf-8', newline='\n')
    print(f'Updated SHA256SUMS for {len(files)} files. Proof-audit records were not changed.')


if __name__ == '__main__':
    main()
