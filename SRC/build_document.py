#!/usr/bin/env python3
"""Check native tests and compile the LeanCalc manual and conversation record."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import zipfile
from source_layout import LEAN_SOURCE, CODE_MODULES, module_path

ROOT = Path(__file__).resolve().parent.parent

def escape(text):
    mapping = {'λ': r'$\lambda$', '\\': r'\textbackslash{}', '&': r'\&', '%': r'\%', '$': r'\$', '#': r'\#',
               '_': r'\_', '{': r'\{', '}': r'\}', '~': r'\textasciitilde{}', '^': r'\textasciicircum{}'}
    return ''.join(mapping.get(c, c) for c in text)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--skip-manual', action='store_true',
                        help='Run every check but do not compile LeanCalc.pdf (no LaTeX needed).')
    options = parser.parse_args()
    subprocess.run([sys.executable, str(ROOT/'SRC/verify_device_policy.py')], check=True)
    subprocess.run([sys.executable, str(ROOT/'SRC/check_proofs.py')], check=True)
    binary = ROOT/'dist/LeanCalc.app/Contents/MacOS/LeanCalc'
    runtime_sources = [LEAN_SOURCE / module_path(m) for m in CODE_MODULES]
    runtime_sources += [ROOT/'SRC'/name for name in ('objects.tcl', 'mac_documents.tcl',
        'bridge.c', 'interchange.c', 'pdf_bridge.m', 'formatting.tcl', 'shortcuts.tcl', 'grid_layout.tcl', 'convert_numbers.applescript')]
    if any(p.stat().st_mtime > binary.stat().st_mtime for p in runtime_sources):
        raise RuntimeError('Application source changed; run python3 SRC/build.py first.')
    result = subprocess.run([str(binary), '--self-test'], check=True, capture_output=True, text=True)
    interactions = subprocess.run([str(binary), '--interaction-self-test'], check=True, capture_output=True, text=True)
    (ROOT/'SRC/interaction-test-results.log').write_text(interactions.stdout)
    if '17 interaction checks passed' not in interactions.stdout:
        raise RuntimeError('Expected 17 interaction checks.')
    performance = subprocess.run([str(binary), '--performance-self-test'], check=True, capture_output=True, text=True)
    (ROOT/'SRC/performance-test-results.log').write_text(performance.stdout)
    if '12 performance regression checks passed' not in performance.stdout:
        raise RuntimeError('Expected 12 performance regression checks.')
    phase2 = subprocess.run([str(binary), '--phase2-self-test'], check=True, capture_output=True, text=True)
    phase2_ui = subprocess.run([str(binary), '--phase2-interaction-test'], check=True, capture_output=True, text=True)
    (ROOT/'SRC/phase2-test-results.log').write_text(phase2.stdout)
    (ROOT/'SRC/phase2-interaction-test-results.log').write_text(phase2_ui.stdout)
    if '87 Phase 2 checks passed' not in phase2.stdout or '23 Phase 2 interaction checks passed' not in phase2_ui.stdout:
        raise RuntimeError('Expected 87 Phase 2 core checks and 23 interaction checks.')
    picking = subprocess.run([str(binary), '--formula-picking-test'], check=True, capture_output=True, text=True)
    (ROOT/'SRC/formula-picking-test-results.log').write_text(picking.stdout)
    if '25 formula-picking checks passed' not in picking.stdout:
        raise RuntimeError('Expected 25 formula-picking checks.')
    save_tabs = subprocess.run([str(binary), '--save-tabs-test'], check=True, capture_output=True, text=True)
    (ROOT/'SRC/save-tabs-test-results.log').write_text(save_tabs.stdout)
    if '19 save-and-tabs checks passed' not in save_tabs.stdout:
        raise RuntimeError('Expected 19 save-and-tabs checks.')
    extra_names = []
    for option, log, expected in [('--grid-layout-test', 'grid-layout-test-results.log', 22), ('--math-test', 'math-test-results.log', 82), ('--stage3-test', 'stage3-test-results.log', 30), ('--ods-test', 'ods-test-results.log', 15), ('--stage3-interaction-test', 'stage3-interaction-test-results.log', 8), ('--features-test', 'features-test-results.log', 87), ('--features-interaction-test', 'features-interaction-test-results.log', 13), ('--document-open-test', 'document-open-test-results.log', 17), ('--persistence-test', 'persistence-test-results.log', 15), ('--range-shortcuts-test', 'range-shortcuts-test-results.log', 34), ('--screenshot-roundtrip-test', 'screenshot-roundtrip-test-results.log', 5)]:
        extra = subprocess.run([str(binary), option], cwd=ROOT, check=True, capture_output=True, text=True)
        (ROOT/'SRC'/log).write_text(extra.stdout)
        passed = [line.removeprefix('PASS: ') for line in extra.stdout.splitlines() if line.startswith('PASS: ')]
        if len(passed) != expected:
            raise RuntimeError(f'{option}: expected {expected} checks, got {len(passed)}')
        extra_names.extend(passed)
    layout = subprocess.run(['/usr/bin/tclsh', str(ROOT/'SRC/check_grid_layout.tcl')], cwd=ROOT, check=True, capture_output=True, text=True)
    (ROOT/'SRC/text-rendering-test-results.log').write_text(layout.stdout)
    layout_names = [line.removeprefix('PASS: ') for line in layout.stdout.splitlines() if line.startswith('PASS: ')]
    if len(layout_names) != 8:
        raise RuntimeError(f'Expected 8 text-rendering adapter checks, got {len(layout_names)}')
    extra_names.extend(layout_names)
    formats = subprocess.run([sys.executable, str(ROOT/'SRC/check_file_formats.py')], cwd=ROOT, check=True, capture_output=True, text=True)
    (ROOT/'SRC/file-format-test-results.log').write_text(formats.stdout)
    format_names = [line.removeprefix('PASS: ') for line in formats.stdout.splitlines() if line.startswith('PASS: ')]
    if len(format_names) != 49:
        raise RuntimeError(f'Expected 49 file-format/formatting checks, got {len(format_names)}')
    extra_names.extend(format_names)
    with zipfile.ZipFile(ROOT/'SRC/examples/Interoperability.ods') as archive:
        first = archive.infolist()[0]
        if first.filename != 'mimetype' or first.compress_type != 0 or first.extra:
            raise RuntimeError('ODS mimetype must be first, stored and have no extra field.')
        xml = ROOT/'tmp/ods-export-validation.xml'
        xml.parent.mkdir(exist_ok=True)
        xml.write_bytes(archive.read('content.xml'))
    schema_check = subprocess.run(['/usr/bin/xmllint', '--noout', '--relaxng',
                                  str(ROOT/'SRC/vendor/odf1.3/schema.rng'), str(xml)],
                                 check=True, capture_output=True, text=True)
    (ROOT/'SRC/ods-schema-validation.log').write_text(schema_check.stdout + schema_check.stderr)
    subprocess.run([sys.executable, str(ROOT/'SRC/check_ods_corpus.py')], check=True)
    tests = json.loads((ROOT/'SRC/tests.json').read_text())
    names = [line.removeprefix('PASS: ') for line in result.stdout.splitlines() if line.startswith('PASS: ')]
    if len(names) != 61 or names != [t['description'] for t in tests]:
        raise RuntimeError('Native results and 61-test documentation catalogue differ.')
    (ROOT/'SRC/native-test-results.log').write_text(result.stdout)
    catalogue = ''.join(f"{t['id']:02d} & {escape(t['description'])}.\\\\\n" for t in tests)
    tex = ROOT/'SRC/LeanCalc.tex'
    source = tex.read_text()
    start, rest = source.split('% BEGIN TEST CATALOGUE\n', 1)
    _, end = rest.split('% END TEST CATALOGUE', 1)
    source = start + '% BEGIN TEST CATALOGUE\n' + catalogue + '% END TEST CATALOGUE' + end
    phase2_names = [line.removeprefix('PASS: ') for line in (phase2.stdout + phase2_ui.stdout).splitlines() if line.startswith('PASS: ')]
    if '% BEGIN PHASE2 CATALOGUE\n' in source:
        start, rest = source.split('% BEGIN PHASE2 CATALOGUE\n', 1)
        _, end = rest.split('% END PHASE2 CATALOGUE', 1)
        catalogue = ''.join(f"{i:02d} & {escape(name)}.\\\\\n" for i, name in enumerate(phase2_names, 1))
        source = start + '% BEGIN PHASE2 CATALOGUE\n' + catalogue + '% END PHASE2 CATALOGUE' + end
    if '% BEGIN PICKING CATALOGUE\n' in source:
        start, rest = source.split('% BEGIN PICKING CATALOGUE\n', 1)
        _, end = rest.split('% END PICKING CATALOGUE', 1)
        names = [line.removeprefix('PASS: ') for line in picking.stdout.splitlines() if line.startswith('PASS: ')]
        catalogue = ''.join(f"{i:02d} & {escape(name)}.\\\\\n" for i, name in enumerate(names, 1))
        source = start + '% BEGIN PICKING CATALOGUE\n' + catalogue + '% END PICKING CATALOGUE' + end
    if '% BEGIN SAVE TABS CATALOGUE\n' in source:
        start, rest = source.split('% BEGIN SAVE TABS CATALOGUE\n', 1)
        _, end = rest.split('% END SAVE TABS CATALOGUE', 1)
        names = [line.removeprefix('PASS: ') for line in save_tabs.stdout.splitlines() if line.startswith('PASS: ')]
        catalogue = ''.join(f"{i:02d} & {escape(name)}.\\\\\n" for i, name in enumerate(names, 1))
        source = start + '% BEGIN SAVE TABS CATALOGUE\n' + catalogue + '% END SAVE TABS CATALOGUE' + end
    if '% BEGIN ADVANCED CATALOGUE\n' in source:
        start, rest = source.split('% BEGIN ADVANCED CATALOGUE\n', 1)
        _, end = rest.split('% END ADVANCED CATALOGUE', 1)
        catalogue = ''.join(f"{i:02d} & {escape(name)}.\\\\\n" for i, name in enumerate(extra_names, 1))
        source = start + '% BEGIN ADVANCED CATALOGUE\n' + catalogue + '% END ADVANCED CATALOGUE' + end
    tex.write_text(source)
    if options.skip_manual:
        print('Skipped the PDF manual (--skip-manual); LeanCalc.pdf is unchanged.')
        return
    latexmk = shutil.which('latexmk') or '/Library/TeX/texbin/latexmk'
    if not Path(latexmk).exists():
        raise SystemExit('latexmk not found: install LaTeX as described in README.txt, '
                         'or rerun with --skip-manual to keep the existing LeanCalc.pdf.')
    out = ROOT/'tmp/pdfs/leancalc-latex'
    out.mkdir(parents=True, exist_ok=True)
    subprocess.run([latexmk, '-pdf',
                    '-interaction=nonstopmode', '-halt-on-error', '-file-line-error',
                    '-outdir='+str(out), str(tex)], cwd=ROOT, check=True)
    shutil.copy2(out/'LeanCalc.pdf', ROOT/'LeanCalc.pdf')
    print('Compiled:', ROOT/'LeanCalc.pdf')
    if (ROOT/'answers.tex').is_file():
        subprocess.run([sys.executable, str(ROOT/'SRC/build_answers.py')], cwd=ROOT, check=True)

if __name__ == '__main__':
    main()
