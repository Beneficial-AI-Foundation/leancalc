#!/usr/bin/env python3
"""Fresh offline Lake build and proof audit; never reuse supplied .olean files."""
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
PYTHON = [sys.executable, '-X', 'utf8']  # the sources are UTF-8 on every system
PROJECT = ROOT  # the Lake project is the repository root
TOOLCHAIN = 'leanprover/lean4:v4.35.0-rc3'

def main():
    if (PROJECT/'lean-toolchain').read_text().strip() != TOOLCHAIN:
        sys.exit('toolchain differs from release recipe')
    version = subprocess.check_output(['lean', '--version'], text=True)
    if 'version 4.35.0-rc3,' not in version:
        sys.exit('Lean 4.35.0-rc3 required')
    subprocess.run([*PYTHON, str(ROOT/'SRC/TOOLS/check_engine.py')], check=True)
    shutil.rmtree(PROJECT/'.lake/build', ignore_errors=True)
    # There are no Lake dependencies and hence no package overrides.
    result = subprocess.run(['lake','build'], cwd=PROJECT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end='')
    if result.returncode or "declaration uses 'sorry'" in result.stdout:
        sys.exit('Lake build failed or contains sorry/admit')
    subprocess.run([*PYTHON, str(ROOT/'SRC/TOOLS/packaging/check_axioms.py'), str(ROOT/'specs.csv'), 'PROOFS.LeanCalcProofs'], cwd=PROJECT, check=True)

if __name__ == '__main__':
    main()
