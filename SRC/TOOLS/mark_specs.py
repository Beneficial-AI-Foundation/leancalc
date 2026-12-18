#!/usr/bin/env python3
"""Colour the desired specs in the notes: proven ones dark green, the one
being worked on red.  Usage: mark_specs.py --proved P5 S7 ... --working C11"""
import argparse, pathlib, re
TEX = pathlib.Path(__file__).resolve().parents[1] / 'DOC' / 'LeanCalc.tex'

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--proved', nargs='*', default=[])
    ap.add_argument('--working', nargs='*', default=[])
    args = ap.parse_args()
    text = TEX.read_text()
    start = text.index(r'\section{High-level specifications}')
    end = text.index(r'\section{', start + 1)
    body = text[start:end]
    body = re.sub(r'\\spec(?:proved|working)\{(\\textbf\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\})\}', r'\1', body)
    out, letter, number = [], None, 0
    for line in body.split('\n'):
        m = re.match(r'\\begin\{enumerate\}\[label=\\textbf\{([PSC])\\arabic\*\.\}', line)
        if m:
            letter, number = m.group(1), 0
        elif line.startswith(r'\end{enumerate}'):
            letter = None
        elif letter and line.startswith(r'\item \textbf{'):
            number += 1
            tag = f'{letter}{number}'
            macro = 'specworking' if tag in args.working else 'specproved' if tag in args.proved else None
            if macro:
                depth, i = 0, len(r'\item ')
                for j in range(i, len(line)):
                    depth += line[j] == '{'
                    depth -= line[j] == '}'
                    if depth == 0 and j > i + 8:
                        line = line[:i] + '\\' + macro + '{' + line[i:j+1] + '}' + line[j+1:]
                        break
        out.append(line)
    TEX.write_text(text[:start] + '\n'.join(out) + text[end:])

if __name__ == '__main__':
    main()
