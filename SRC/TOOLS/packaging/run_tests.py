#!/usr/bin/env python3
"""Run the existing 718 automated app checks before packaging, plus the ODS corpus."""
from pathlib import Path
import subprocess
import sys
import zipfile

PYTHON = [sys.executable, '-X', 'utf8']

SUITES = [('--self-test',61),('--interaction-self-test',17),('--performance-self-test',12),
 ('--phase2-self-test',99),('--phase2-interaction-test',23),('--formula-picking-test',31),
 ('--save-tabs-test',23),('--grid-layout-test',22),('--math-test',83),('--stage3-test',53),
 ('--ods-test',31),('--stage3-interaction-test',21),('--features-test',87),
 ('--features-interaction-test',14),('--document-open-test',18),('--persistence-test',15),
 ('--range-shortcuts-test',34),('--screenshot-roundtrip-test',5)]

def main():
    binary, root, tools = map(lambda p: Path(p).resolve(), sys.argv[1:])
    total = 0
    def check(args, expected):
        result = subprocess.run(list(map(str,args)),cwd=root,text=True,capture_output=True)
        print(result.stdout,end='');print(result.stderr,end='',file=sys.stderr)
        count = sum(line.startswith('PASS: ') for line in result.stdout.splitlines())
        if result.returncode or count != expected:
            sys.exit(f'{args}: expected {expected} checks, found {count}, exit {result.returncode}')
        return count
    for flag, expected in SUITES: total += check([binary,flag],expected)
    tclsh = next(tools.glob('tclsh*'))
    total += check([tclsh,root/'SRC/TEST/check_grid_layout.tcl'],17)
    total += check([*PYTHON,root/'SRC/TEST/check_file_formats.py',binary],52)
    with zipfile.ZipFile(root/'SRC/examples/Interoperability.ods') as z:
        first = z.infolist()[0]
        if first.filename != 'mimetype' or first.compress_type or first.extra:
            sys.exit('nonconforming ODS mimetype entry')
        xml = root/'tmp/content.xml'; xml.write_bytes(z.read('content.xml'))
    subprocess.run([str(tools/'xmllint'),'--noout','--relaxng',str(root/'SRC/vendor/odf1.3/schema.rng'),str(xml)],check=True)
    subprocess.run([*PYTHON,str(root/'SRC/TEST/check_ods_corpus.py'),str(binary)],cwd=root,check=True)
    if total != 718: sys.exit(f'expected 718 checks, got {total}')
    print(f'{total} app checks passed; ODS schema and corpus passed')

if __name__ == '__main__': main()
