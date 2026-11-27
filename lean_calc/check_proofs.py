#!/usr/bin/env python3
"""Freshly compile production modules and kernel-check/audit LeanCalc proofs.

No generated application .olean is reused. Native/OS components are not proved.
Run from any directory; output evidence is written only after all checks pass.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / 'lean_calc'
BUILD = ROOT / '.lean-calc-build/proofs'
LEAN = Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean'
MODULES = ('SparseGrid', 'LeanCalcCore', 'MathFunctions', 'Phase2', 'Phase2Tests',
           'AdvancedTests', 'Incremental', 'Features', 'Presentation', 'Stage3Tests',
           'OpenDocument', 'Excel', 'NativePersistence', 'FileFormats', 'InterchangeTests', 'FeatureTests', 'LeanCalc')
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
    source_text = (SOURCE / 'LeanCalcProofs.lean').read_text()
    names = re.findall(r'^theorem (\w+)', source_text, re.M)
    if not names or len(set(names)) != len(names):
        raise RuntimeError('Expected uniquely named public proof theorems')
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
        for module in MODULES:
            print('Checking production import:', module, flush=True)
            run('-R', SOURCE, '-o', fresh / f'{module}.olean', SOURCE / f'{module}.lean')
        run('-DwarningAsError=true', '-R', SOURCE, '-o', fresh / 'LeanCalcProofs.olean',
            SOURCE / 'LeanCalcProofs.lean')
        audit = fresh / 'Audit.lean'
        audit.write_text('import LeanCalcProofs\n' + ''.join(
            f'#check LeanCalcProofs.{name}\n#print axioms LeanCalcProofs.{name}\n' for name in names))
        output = run('-DwarningAsError=true', audit)
        axioms = audit_dependencies(output, names)
    tracked = [SOURCE / f'{module}.lean' for module in MODULES]
    tracked += [SOURCE / 'LeanCalcProofs.lean', Path(__file__).resolve()]
    evidence = {
        'toolchain': version,
        'theorem_count': len(names),
        'theorems': names,
        'theorem_axioms': axioms,
        'permitted_axioms': sorted(PERMITTED),
        'fresh_production_imports': list(MODULES),
        'sha256': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in tracked},
        'scope': 'Lean definitions and specified IO continuations only; native code, compiler correctness, runtime, OS, full privacy, all formulas and whole-app crash freedom are not certified.'
    }
    (SOURCE / 'verification.json').write_text(json.dumps(evidence, indent=2) + '\n')
    (SOURCE / 'verification.log').write_text('\n'.join(log) + f'\nPASS: {len(names)} public universal theorems; standard-axiom audit passed.\n')
    print(f'PASS: {len(names)} public universal theorems; fresh production imports; standard-axiom audit passed.')


if __name__ == '__main__':
    main()
