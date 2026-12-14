#!/usr/bin/env python3
"""Back-door check for the engine (VeriApps Guide, Section 2.2).

The engine is the Lean code that decides what the app does. It must have no
way to reach the outside world except through the tools it is handed. This
script fails the build if an engine module
  * mentions Lean's real input/output (IO, IO.FS, IO.Process, ...),
  * declares foreign or unchecked code (@[extern], @[implemented_by], unsafe,
    initialize, partial), apart from the entries listed in ALLOWED,
  * uses an open-ended loop (while, repeat), which Lean does not check for
    termination, or
  * imports a module that is not itself an engine module.
It also checks that the real tools are plugged in only in the shell.
"""
import pathlib, re, sys

CODE = pathlib.Path(__file__).resolve().parents[1] / 'LEAN' / 'CODE'
ENGINE = ['State', 'SparseGrid', 'LeanCalcCore', 'MathFunctions', 'Phase2', 'Incremental',
          'Features', 'Presentation', 'NativePersistence', 'Engine', 'FileFormats', 'View',
          'Command', 'Loop']
# The complete list of foreign declarations allowed inside the engine.
ALLOWED = {('MathFunctions', '@[extern "calc_float_text"] opaque floatText (x : Float) : String')}
FORBIDDEN = re.compile(r'\bIO\b|@\[\s*extern|@\[\s*implemented_by|\bunsafe\b|^\s*initialize\b|\bpartial\b|\bwhile\b|\brepeat\b|\bunsafeCast\b|\bptrAddrUnsafe\b|\bdbgTrace')
SHELL_ONLY = re.compile(r'\brealTools\b|\btkCall\b|\batomicWriteFile\b')


def code_lines(text):
    """Lines with comments and string contents removed."""
    text = re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), text, flags=re.S)
    out = []
    for line in text.split('\n'):
        line = re.sub(r'"(?:\\.|[^"\\])*"', '""', line)
        out.append(line.split('--')[0])
    return out


def main():
    problems = []
    for name in ENGINE:
        path = CODE / f'{name}.lean'
        raw = path.read_text().split('\n')
        for number, (line, original) in enumerate(zip(code_lines(path.read_text()), raw), 1):
            if (name, original.strip()) in ALLOWED:
                continue
            if original.startswith('import '):
                target = original.split()[1]
                if not (target.startswith('Std') or target.startswith('Lean') or target.startswith('Init')
                        or (target.startswith('CODE.') and target[5:] in ENGINE)):
                    problems.append(f'{name}.lean:{number}: imports {target}, which is not an engine module')
                continue
            if FORBIDDEN.search(line) or SHELL_ONLY.search(line):
                problems.append(f'{name}.lean:{number}: {original.strip()[:100]}')
    for path in sorted(CODE.glob('*.lean')):
        if path.stem == 'LeanCalc':
            continue
        for number, line in enumerate(code_lines(path.read_text()), 1):
            if SHELL_ONLY.search(line):
                problems.append(f'{path.name}:{number}: uses the real tools outside the shell')
    if problems:
        print('FAIL: the engine has a back door:')
        print('\n'.join('  ' + p for p in problems))
        return 1
    print(f'PASS: {len(ENGINE)} engine modules use no input/output, foreign or unchecked code '
          f'({len(ALLOWED)} listed exception); real tools appear only in the shell.')
    return 0


if __name__ == '__main__':
    sys.exit(main())
