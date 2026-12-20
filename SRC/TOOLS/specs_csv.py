#!/usr/bin/env python3
"""Regenerate specs.csv from the primary Lean specifications.

Every value comes from the repository:
  Folder                     category directory under SPECS_FOR_HUMANS
  Filename                   Lean file name without its extension
  Specification description  the text of the /--PRIMARY SPEC docstring
  Lean name                  the name of the definition that follows it

The specifications are looked for in the one directory named SPECS_FOR_HUMANS
(or SPECS_FOR_HUMAN) below SRC/LEAN/SPECS (or SRC/LEAN/SPEC, the older name).

Usage:
  specs_csv.py                 print the generated CSV
  specs_csv.py --output FILE   write the generated CSV to FILE
  specs_csv.py --check [FILE]  compare with FILE (default: specs.csv in the
                               project root); exit 1 and list differences
  specs_csv.py --root DIR ...  use DIR as the project root instead of the
                               repository this script is in

Adapted from the LeanWrite tool of the same name. The changes are that the
specification directory is found instead of fixed, that the project root can be
given, that categories beyond the three required ones are allowed, and that the
topic files of a category can be given an order (TOPIC_ORDER below).
"""
import argparse
import csv
import io
import re
import sys
from pathlib import Path

DEFAULT_ROOT = Path(__file__).resolve().parents[2]
SPEC_DIR_NAMES = ('SPECS_FOR_HUMANS', 'SPECS_FOR_HUMAN')
# Every app has these three, shown in this order. Any others follow, by name.
REQUIRED = ['Privacy & Security', 'Stability', 'Correctness']
# The topic files of a category are listed by name, except where TOPIC_ORDER says otherwise:
# topics under 'first' come first and topics under 'last' come last, each in the order given,
# and every other topic of the category sits between them, by name.
TOPIC_ORDER = {
    'Privacy & Security': {'first': ['CameraAndMicrophone'], 'last': ['Calculations']},
}
HEADER = ['Folder', 'Filename', 'Specification description', 'Lean name']
SPEC = re.compile(r'/--PRIMARY SPEC\s*\n(.*?)\n\s*-/\s*\ndef\s+([A-Za-z_][A-Za-z0-9_\']*)', re.S)


def spec_dir(root):
    base = root / 'SRC/LEAN/SPECS'
    if not base.is_dir():
        base = root / 'SRC/LEAN/SPEC'  # the name used before the rename to SPECS
    if not base.is_dir():
        raise SystemExit(f'No directory {root}/SRC/LEAN/SPECS')
    found = sorted(p for p in base.rglob('*') if p.is_dir() and p.name in SPEC_DIR_NAMES)
    if len(found) != 1:
        raise SystemExit(f'Expected exactly one SPECS_FOR_HUMANS directory below {base}, found {len(found)}')
    return found[0]


def topic_files(specs, category):
    """The .lean files of a category in reading order (see TOPIC_ORDER)."""
    paths = sorted((specs / category).glob('*.lean'))
    order = TOPIC_ORDER.get(category, {})
    first, last = order.get('first', []), order.get('last', [])
    unknown = [name for name in first + last if name not in {p.stem for p in paths}]
    if unknown:
        raise SystemExit(f'TOPIC_ORDER names topics with no file in {category}: ' + ', '.join(unknown))
    def position(path):
        if path.stem in first:
            return (0, first.index(path.stem))
        if path.stem in last:
            return (2, last.index(path.stem))
        return (1, 0)
    return sorted(paths, key=position)  # stable: other topics stay in name order


def rows(root):
    specs = spec_dir(root)
    present = sorted(p.name for p in specs.iterdir() if p.is_dir())
    missing = [c for c in REQUIRED if c not in present]
    if missing:
        raise SystemExit('Missing required category folder(s): ' + ', '.join(missing))
    categories = REQUIRED + [c for c in present if c not in REQUIRED]
    result = [HEADER]
    for category in categories:
        result.append([category, '', '', ''])
        for path in topic_files(specs, category):
            source = path.read_text(encoding='utf-8')
            found = SPEC.findall(source)
            if len(found) != source.count('/--PRIMARY SPEC'):
                raise SystemExit(f'Could not parse every primary specification in {path}')
            result.append(['', path.stem, '', ''])
            for text, name in found:
                result.append(['', '', ' '.join(text.split()), name])
    return result


def render(table):
    buffer = io.StringIO(newline='')
    csv.writer(buffer, lineterminator='\r\n').writerows(table)
    return buffer.getvalue()


def compare(generated, path):
    current_text = path.read_bytes().decode('utf-8')
    if current_text == generated:
        print(f'PASS: {path.name} is exactly what the repository generates.')
        return 0
    current = list(csv.reader(io.StringIO(current_text, newline='')))
    wanted = list(csv.reader(io.StringIO(generated, newline='')))
    print(f'FAIL: {path.name} differs from what the repository generates.')
    print(f'  rows: {len(current)} current, {len(wanted)} generated')
    if len(current) == len(wanted):
        labels = ['Folder', 'Filename/Topic', 'Description', 'Lean name']
        counts = [0, 0, 0, 0]
        for number, (old, new) in enumerate(zip(current, wanted), 1):
            old, new = (old + [''] * 4)[:4], (new + [''] * 4)[:4]
            for column in range(4):
                if old[column] != new[column]:
                    counts[column] += 1
                    print(f'  row {number}, {labels[column]}:')
                    print(f'    current:   {old[column]}')
                    print(f'    generated: {new[column]}')
        print('  differing cells: ' + ', '.join(f'{labels[i]} {counts[i]}' for i in range(4)))
    elif current == wanted:
        print('  cells are identical; only quoting or line endings differ')
    return 1


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--root', type=Path, default=DEFAULT_ROOT)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--check', nargs='?', type=Path, const=None, default=False)
    args = parser.parse_args()
    root = args.root.resolve()
    generated = render(rows(root))
    if args.check is not False:
        return compare(generated, args.check or root / 'specs.csv')
    if args.output:
        args.output.write_bytes(generated.encode('utf-8'))
    else:
        sys.stdout.write(generated)
    return 0


if __name__ == '__main__':
    sys.exit(main())
