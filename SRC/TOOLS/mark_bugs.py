#!/usr/bin/env python3
"""Colour the rows of the first-wave bug fix plan in the notes: fixed bugs
dark green, the one being worked on red.

    python3 SRC/TOOLS/mark_bugs.py --fixed 1 2 --working 3
"""
import argparse, pathlib, re
TEX = pathlib.Path(__file__).resolve().parents[2] / 'SRC/DOC/LeanCalc.tex'

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--fixed', nargs='*', default=[])
    ap.add_argument('--working', nargs='*', default=[])
    args = ap.parse_args()
    text = TEX.read_text()
    start = text.index(r'\subsection{Bug fix plan}')
    end = text.index(r'\bottomrule', start)
    body = text[start:end]
    body = re.sub(r'^\\spec(?:proved|working)\{(\d+(?: \(part\))?) & ([^&]*)\} &', r'\1 & \2 &', body, flags=re.M)
    def colour(m):
        n = m.group(1).split()[0]
        macro = 'specproved' if n in args.fixed else 'specworking' if n in args.working else None
        return m.group(0) if macro is None else f'\\{macro}{{{m.group(1)}}} & \\{macro}{{{m.group(2)}}} &'
    body = re.sub(r'^\\spec(?:proved|working)\{(\d+(?: \(part\))?)\} & \\spec(?:proved|working)\{([^&]*)\} &', r'\1 & \2 &', body, flags=re.M)
    body = re.sub(r'^(\d+(?: \(part\))?) & ([^&]*) &', colour, body, flags=re.M)
    TEX.write_text(text[:start] + body + text[end:])

if __name__ == '__main__':
    main()
