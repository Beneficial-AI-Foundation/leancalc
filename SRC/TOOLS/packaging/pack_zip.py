#!/usr/bin/env python3
"""Deterministic ZIP, adapted from the VeriApps submission sample."""
import os
from pathlib import Path
import stat
import sys
import time
import zipfile

def entries(root):
    found = [(root.name + '/', root)]
    for d, subdirs, files in os.walk(root):
        for n in subdirs + files:
            p = Path(d) / n
            a = p.relative_to(root.parent).as_posix()
            if p.is_dir() and not p.is_symlink():
                a += '/'
            found.append((a, p))
    return sorted(found, key=lambda e: e[0].encode())

def main():
    src, out = Path(sys.argv[1]).resolve(), Path(sys.argv[2])
    epoch = os.environ.get('SOURCE_DATE_EPOCH') or sys.exit('SOURCE_DATE_EPOCH must be set')
    dt = time.gmtime(max(int(epoch), 315532800))[:6]
    tmp = out.with_name(out.name + '.partial')
    out.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(tmp, 'w') as z:
        for a, p in entries(src):
            info = zipfile.ZipInfo(a, dt)
            info.create_system = 3
            m = os.lstat(p).st_mode
            if stat.S_ISLNK(m):
                info.external_attr = (stat.S_IFLNK | 0o755) << 16
                z.writestr(info, os.readlink(p), zipfile.ZIP_STORED)
            elif stat.S_ISDIR(m):
                info.external_attr = ((stat.S_IFDIR | 0o755) << 16) | 0x10
                z.writestr(info, b'', zipfile.ZIP_STORED)
            else:
                info.external_attr = (stat.S_IFREG | (0o755 if m & 0o111 else 0o644)) << 16
                z.writestr(info, p.read_bytes(), zipfile.ZIP_DEFLATED, 9)
    tmp.replace(out)
    print('Packed:', out)

if __name__ == '__main__':
    main()
