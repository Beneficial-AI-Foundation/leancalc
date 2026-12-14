#!/usr/bin/env python3
"""Freshly compile production modules and kernel-check/audit LeanCalc proofs.

No generated application .olean is reused. Native/OS components are not proved.
Run from any directory; output evidence is written only after all checks pass.
"""
from pathlib import Path
import csv
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from source_layout import LEAN_SOURCE, CODE_MODULES, SPEC_MODULES, PROOF_MODULES, SPEC_CATEGORIES, module_path, check_layers

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'SRC'
BUILD = ROOT / '.lean-calc-build/proofs'
LEAN = Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean'
PERMITTED = {'propext', 'Classical.choice', 'Quot.sound'}


def audit_dependencies(output, names):
    found = {}
    for name, dependencies, empty in re.findall(
        r"'LeanCalcProofs\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))", output):
        if name in found:
            raise RuntimeError(f'Duplicate axiom audit: {name}')
        found[name] = [] if empty else sorted(a.strip() for a in dependencies.split(',') if a.strip())
        unexpected = set(found[name]) - PERMITTED
        if unexpected:
            raise RuntimeError(f'Unapproved axioms for {name}: {sorted(unexpected)}')
    if set(found) != set(names):
        raise RuntimeError(f'Incomplete axiom audit: missing={set(names)-set(found)}, extra={set(found)-set(names)}')
    return found


def main():
    BUILD.mkdir(parents=True, exist_ok=True)
    graph = check_layers()
    source_text = (LEAN_SOURCE / 'PROOFS/LeanCalcProofs.lean').read_text()
    names = re.findall(r'^theorem (\w+)', source_text, re.M)
    if not names or len(set(names)) != len(names):
        raise RuntimeError('Expected uniquely named public proof theorems')
    contracts = {}
    descriptions = {}
    kinds = {}
    for module in SPEC_MODULES:
        text = (LEAN_SOURCE / module_path(module)).read_text()
        documented = {name: (kind.lower(), ' '.join(description.split()))
                      for kind, description, name in re.findall(
            r'/--(PRIMARY|SECONDARY) SPEC\s+((?:(?!-/).)*)-/\s*def (\w+) : Prop :=', text, re.S)}
        for name in re.findall(r'^def (\w+) : Prop :=', text, re.M):
            if name in contracts:
                raise RuntimeError(f'Duplicate specification: {name}')
            if name not in documented or not documented[name][1]:
                raise RuntimeError(f'Missing classified English description: {name}')
            contracts[name] = module
            kinds[name], descriptions[name] = documented[name]
            folder = 'SPECS_FOR_HUMANS' if kinds[name] == 'primary' else 'SECONDARY_SPECS'
            if not module.startswith(f'SPECS.{folder}.'):
                raise RuntimeError(f'Specification classification/path mismatch: {name}')
    if set(contracts) != set(names):
        raise RuntimeError(f'Spec/proof coverage mismatch: {set(contracts) ^ set(names)}')
    categories = {name: module.split('.')[2] for name, module in contracts.items()
                  if kinds[name] == 'primary'}
    if set(categories.values()) != set(SPEC_CATEGORIES):
        raise RuntimeError('Primary specs must use exactly the three user-facing categories')
    catalogue = json.loads((SOURCE / 'specifications.json').read_text())
    if len(catalogue) != len(contracts) or {item['name']: item['module'] for item in catalogue} != contracts:
        raise RuntimeError('Specification reading catalogue differs from Lean declarations')
    if any(item.get('kind') != kinds[item['name']] for item in catalogue):
        raise RuntimeError('Specification catalogue classification differs from Lean markers')
    if any(' '.join(item['description'].split()) != descriptions[item['name']] for item in catalogue):
        raise RuntimeError('Specification catalogue descriptions differ from Lean documentation')
    if any(item.get('group') != categories[item['name']]
           for item in catalogue if item['kind'] == 'primary'):
        raise RuntimeError('Primary specification category differs from its folder')
    # specs.csv is generated from the Lean docstrings; fail if it is stale.
    subprocess.run([sys.executable, str(SOURCE / 'TOOLS/specs_csv.py'), '--check'], cwd=ROOT, check=True)
    # The human reading order and wording must agree in Lean and the spreadsheet.
    with (ROOT / 'specs.csv').open(newline='') as csv_file:
        rows = list(csv.reader(csv_file))
    if not rows or rows[0] != ['Folder', 'Filename', 'Specification description', 'Lean name']:
        raise RuntimeError('Unexpected specification spreadsheet header')
    seen_categories, csv_names, block_names = [], [], []
    category = None
    heading = None
    def check_block():
        if not block_names:
            raise RuntimeError('Empty specification spreadsheet group')
        module = contracts[block_names[0]]
        expected = [name for name in contracts if contracts[name] == module]
        if block_names != expected:
            raise RuntimeError(f'Spreadsheet/Lean reading order differs for {module}')
    for row in rows[1:]:
        if len(row) != 4:
            raise RuntimeError('Specification spreadsheet must have four columns')
        folder, label, description, name = row
        if folder or label:
            if description or name or (folder and label):
                raise RuntimeError('Invalid spreadsheet heading row')
            if heading is not None:
                check_block()
            block_names = []
            heading = label or None
            if folder:
                category = folder
                seen_categories.append(folder)
        else:
            # Column 4 is the specification's own name; LeanCalcProofs.<name> proves it.
            if name not in names:
                raise RuntimeError(f"Spreadsheet names a specification without a proof: {name}")
            if (heading is None or name not in categories or
                category != categories[name] or description != descriptions[name]):
                raise RuntimeError(f'Spreadsheet description/category differs from Lean: {name}')
            csv_names.append(name)
            block_names.append(name)
    if heading is not None:
        check_block()
    if (seen_categories != list(SPEC_CATEGORIES) or len(csv_names) != len(set(csv_names)) or
        set(csv_names) != set(categories)):
        raise RuntimeError('Spreadsheet primary-spec coverage/category order mismatch')
    # Fail-closed negative controls for the audit parser.
    for bad in ('', "'LeanCalcProofs.bad' depends on axioms: [sorryAx]",
                "'LeanCalcProofs.bad' depends on axioms: [arbitraryAssumption]"):
        try:
            audit_dependencies(bad, ['bad'])
        except RuntimeError:
            pass
        else:
            raise RuntimeError('Axiom audit negative control failed')
    log = []
    with tempfile.TemporaryDirectory(prefix='fresh-', dir=BUILD) as directory:
        fresh = Path(directory)
        env = dict(os.environ, LEAN_PATH=str(fresh))
        def run(*args):
            command = [str(LEAN), *map(str, args)]
            result = subprocess.run(command, cwd=ROOT, env=env, text=True, capture_output=True)
            log.append('$ ' + ' '.join(map(str, args)) + '\n' + result.stdout + result.stderr)
            if result.returncode:
                raise RuntimeError(result.stdout + result.stderr)
            return result.stdout + result.stderr
        version = run('--version').strip()
        for module in CODE_MODULES + SPEC_MODULES + PROOF_MODULES:
            print('Checking:', module, flush=True)
            output_path = fresh / module_path(module, '.olean')
            output_path.parent.mkdir(parents=True, exist_ok=True)
            run('-DwarningAsError=true', '-R', LEAN_SOURCE, '-o', output_path,
                LEAN_SOURCE / module_path(module))
        audit = fresh / 'Audit.lean'
        audit.write_text('import PROOFS.LeanCalcProofs\n' + ''.join(
            f'example : LeanCalcSpec.{name} := LeanCalcProofs.{name}\n'
            f'#print axioms LeanCalcProofs.{name}\n' for name in names))
        output = run('-DwarningAsError=true', audit)
        axioms = audit_dependencies(output, names)
    tracked = [LEAN_SOURCE / module_path(m) for m in CODE_MODULES + SPEC_MODULES + PROOF_MODULES]
    tracked += [Path(__file__).resolve(), SOURCE / 'TOOLS/specs_csv.py', SOURCE / 'TOOLS/source_layout.py', SOURCE / 'specifications.json', ROOT / 'specs.csv',
                SOURCE / 'TOOLS/build.py', SOURCE / 'TOOLS/verify_device_policy.py',
                ROOT / 'lakefile.toml', ROOT / 'lean-toolchain']
    evidence = {
        'toolchain': version,
        'theorem_count': len(names),
        'theorems': names,
        'theorem_axioms': axioms,
        'permitted_axioms': sorted(PERMITTED),
        'specification_count': len(contracts),
        'primary_specification_count': list(kinds.values()).count('primary'),
        'secondary_specification_count': list(kinds.values()).count('secondary'),
        'specification_kinds': kinds,
        'primary_specification_categories': categories,
        'primary_category_counts': {category: list(categories.values()).count(category) for category in SPEC_CATEGORIES},
        'specification_modules': contracts,
        'dependency_graph': graph,
        'fresh_production_imports': list(CODE_MODULES),
        'sha256': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in tracked},
        'scope': 'Lean definitions and specified IO continuations only; native code, compiler correctness, runtime, OS, full privacy, all formulas and whole-app crash freedom are not certified.'
    }
    (SOURCE / 'verification.json').write_text(json.dumps(evidence, indent=2) + '\n')
    (SOURCE / 'verification.log').write_text('\n'.join(log) + f'\nPASS: {len(names)} public universal theorems; standard-axiom audit passed.\n')
    print(f'PASS: {len(names)} public universal theorems; fresh production imports; standard-axiom audit passed.')


if __name__ == '__main__':
    main()
