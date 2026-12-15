#!/usr/bin/env python3
"""Fail when a Mach-O file in an app bundle has no LC_UUID; macOS 27 refuses to start it."""
from pathlib import Path
import struct
import sys

LC_UUID = 0x1b
THIN = {b'\xcf\xfa\xed\xfe': ('<', 32), b'\xce\xfa\xed\xfe': ('<', 28),
        b'\xfe\xed\xfa\xcf': ('>', 32), b'\xfe\xed\xfa\xce': ('>', 28)}
FAT = {b'\xca\xfe\xba\xbe': '>IIIII', b'\xca\xfe\xba\xbf': '>IIQQII'}


def slices(data):
    """Offsets of the Mach-O images in a file; none when it is another kind of file."""
    if data[:4] in THIN:
        return [0]
    if data[:4] in FAT:
        entry = FAT[data[:4]]
        count = struct.unpack_from('>I', data, 4)[0]
        return [struct.unpack_from(entry, data, 8+i*struct.calcsize(entry))[2] for i in range(count)]
    return []


def has_uuid(data, start):
    order, position = THIN[data[start:start+4]]
    count = struct.unpack_from(order+'I', data, start+16)[0]
    position += start
    for _ in range(count):
        command, size = struct.unpack_from(order+'II', data, position)
        if command == LC_UUID:
            return any(data[position+8:position+24])
        position += size
    return False


def main():
    bundle = Path(sys.argv[1])
    checked, missing = 0, []
    for path in sorted(bundle.rglob('*')):
        if path.is_symlink() or not path.is_file():
            continue
        data = path.read_bytes()
        starts = slices(data)
        checked += bool(starts)
        if not all(has_uuid(data, start) for start in starts):
            missing.append(str(path.relative_to(bundle)))
    if missing:
        sys.exit('no LC_UUID in: '+', '.join(missing))
    if not checked:
        sys.exit('no Mach-O file found in '+str(bundle))
    print(f'LC_UUID present in all {checked} Mach-O files')


if __name__ == '__main__': main()
