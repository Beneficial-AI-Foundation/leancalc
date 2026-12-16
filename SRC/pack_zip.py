#!/usr/bin/env python3
"""Pack a directory into a ZIP that is byte for byte the same on every run.

    python3 SRC/pack_zip.py dist/LeanCalc.app out/LeanCalc-macos-arm64.zip

The directory is stored under its own name (like ditto --keepParent). Entries are
sorted by name; every entry gets the time SOURCE_DATE_EPOCH (UTC, required); modes
are normalized to 755 (directories and executables) or 644; symlinks are stored as
links. No extended attributes, resource forks (__MACOSX/._*) or extra fields are
written, and owners are not recorded.
"""
import argparse
import os
from pathlib import Path
import stat
import sys
import time
import zipfile

ZIP_EPOCH_MIN = 315532800  # 1980-01-01, the earliest time a ZIP entry can hold


def entries(root):
    """(archive name, path) for root and everything below it, sorted by name."""
    found = [(root.name + '/', root)]
    for directory, subdirectories, files in os.walk(root):
        directory = Path(directory)
        for name in subdirectories + files:
            path = directory / name
            arcname = path.relative_to(root.parent).as_posix()
            if path.is_dir() and not path.is_symlink():
                arcname += '/'
            found.append((arcname, path))
    return sorted(found, key=lambda item: item[0].encode())


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('source', type=Path)
    parser.add_argument('archive', type=Path)
    options = parser.parse_args()
    epoch = os.environ.get('SOURCE_DATE_EPOCH')
    if not epoch:
        parser.error('SOURCE_DATE_EPOCH must be set.')
    date_time = time.gmtime(max(int(epoch), ZIP_EPOCH_MIN))[:6]
    root = options.source.resolve()
    if not root.is_dir():
        parser.error(f'{root} is not a directory.')
    temporary = options.archive.with_name(options.archive.name + '.partial')
    with zipfile.ZipFile(temporary, 'w') as archive:
        for arcname, path in entries(root):
            info = zipfile.ZipInfo(arcname, date_time)
            info.create_system = 3  # Unix: external_attr carries the mode
            mode = os.lstat(path).st_mode
            if stat.S_ISLNK(mode):
                info.external_attr = (stat.S_IFLNK | 0o755) << 16
                archive.writestr(info, os.readlink(path), zipfile.ZIP_STORED)
            elif stat.S_ISDIR(mode):
                info.external_attr = ((stat.S_IFDIR | 0o755) << 16) | 0x10  # MS-DOS directory bit
                archive.writestr(info, b'', zipfile.ZIP_STORED)
            elif stat.S_ISREG(mode):
                permissions = 0o755 if mode & 0o111 else 0o644
                info.external_attr = (stat.S_IFREG | permissions) << 16
                archive.writestr(info, path.read_bytes(), zipfile.ZIP_DEFLATED, 9)
            else:
                sys.exit(f'Unsupported file type: {path}')
    temporary.replace(options.archive)
    print('Packed:', options.archive)


if __name__ == '__main__':
    main()
