#!/usr/bin/env python3
"""Audit every specs.csv entry with Lean's kernel environment and #print axioms.

Column 4 of specs.csv is the name of a specification (LeanCalcSpec.<name>).
Its proof must be the theorem LeanCalcProofs.<name>, whose type is that
specification. Run from the repository root:
  python3 SRC/TOOLS/packaging/check_axioms.py specs.csv PROOFS.LeanCalcProofs
"""
import csv
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
SPEC_NAMESPACE, PROOF_NAMESPACE = 'LeanCalcSpec', 'LeanCalcProofs'

def audit(csv_path, modules):
    with open(csv_path, encoding='utf-8', newline='') as f:
        rows = list(csv.reader(f))
    if not rows or len(rows[0]) != 4:
        raise ValueError('specs.csv must have a four-column header')
    names, folder, topic = [], None, None
    for row in rows[1:]:
        if len(row) != 4:
            raise ValueError('every CSV row must have four columns')
        a, b, c, d = row
        if a and not (b or c or d):
            folder, topic = a, None
        elif b and not (a or c or d) and folder:
            topic = b
        elif c and d and not (a or b) and folder and topic:
            names.append(d)
        else:
            raise ValueError('invalid folder, topic or specification row')
    if not names or len(names) != len(set(names)):
        raise ValueError('expected unique, nonempty theorem names')
    if any(not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_\'.]*(?:\.[A-Za-z_][A-Za-z0-9_\']*)*', n) for n in names + modules):
        raise ValueError('invalid Lean identifier')
    src = 'import Lean\n' + ''.join(f'import {m}\n' for m in modules)
    # #print axioms also accepts definitions; explicitly require theorem constants.
    theorems = [f'{PROOF_NAMESPACE}.{n}' for n in names]
    for n, t in zip(names, theorems):
        src += f'''run_elab do
  match (← Lean.getEnv).find? ``{t} with
  | some (.thmInfo _) => pure ()
  | _ => throwError "CSV entry has no proved theorem: {t}"
example : {SPEC_NAMESPACE}.{n} := {t}
#print axioms {t}
'''
    # Keep the generated audit inside the certified Lake project.
    with tempfile.TemporaryDirectory(prefix='axiom-audit-', dir='.lake') as tmp:
        path = Path(tmp) / 'Audit.lean'
        path.write_text(src, encoding='utf-8')
        r = subprocess.run(['lake', 'env', 'lean', str(path)], capture_output=True, text=True)
    out = r.stdout + r.stderr
    if r.returncode:
        raise ValueError('Lean audit failed:\n' + out)
    found = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
    if [n for n, _ in found] != theorems:
        raise ValueError('missing, duplicate or unexpected axiom results:\n' + out)
    for n, axioms in found:
        bad = {a.strip() for a in axioms.split(',') if a.strip()} - ALLOWED
        if bad:
            raise ValueError(f'{n}: nonstandard axioms {sorted(bad)}')
    print(f'axioms ok: {len(names)} proved specifications')

if __name__ == '__main__':
    if len(sys.argv) < 3:
        sys.exit('usage: check_axioms.py specs.csv RootModule [Module ...]')
    try:
        audit(sys.argv[1], sys.argv[2:])
    except (ValueError, OSError) as e:
        sys.exit(str(e))
