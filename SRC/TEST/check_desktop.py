#!/usr/bin/env python3
"""Drive the real window of an unpacked Linux or Windows LeanCalc (needs a desktop or Xvfb).

  check_desktop.py LEANCALC_FOLDER

Works on a copy of the folder, in a directory with a space and non-ASCII letters. Only the
copy's startup script is extended, so that check_desktop.tcl runs once the window is ready."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
EXPECTED = 24 if sys.platform == 'win32' else 25
HOOK = '''
rename calcDocumentsReady calcDocumentsReadyShipped
proc calcDocumentsReady {} {
    calcDocumentsReadyShipped
    after 1000 {source -encoding utf-8 $::env(LEANCALC_CHECK_SCRIPT)}
}
'''


def main():
    shipped = Path(sys.argv[1]).resolve()
    windows = sys.platform == 'win32'
    with tempfile.TemporaryDirectory(prefix='leancalc check č ', ignore_cleanup_errors=windows) as temp:
        app, folder = Path(temp).resolve()/'LeanCalc', Path(temp).resolve()/'Moji dokumenti'
        shutil.copytree(shipped, app)
        folder.mkdir()
        startup = app/('lib' if windows else 'share/leancalc')/'native-startup.tcl'
        with startup.open('a', encoding='utf-8') as stream:
            stream.write(HOOK)
        (folder/'tablica š.csv').write_text('1,2,\n3,4,žaba\n5,6,\n7,8,žaba\n', encoding='utf-8')
        (folder/'fake.numbers').write_bytes(b'PK')
        results = Path(temp)/'results.txt'
        env = dict(os.environ, LEANCALC_CHECK_SCRIPT=str(HERE/'check_desktop.tcl'), LEANCALC_CHECK_RESULTS=str(results),
                   LEANCALC_CHECK_FOLDER=str(folder), LEANCALC_CHECK_NAME='tablica š.csv')
        for name in ('HOME', 'XDG_CONFIG_HOME', 'APPDATA'):
            env[name] = str(Path(temp)/'settings')
        binary = app/('LeanCalc.exe' if windows else 'bin/LeanCalc')
        process = subprocess.run([str(binary), str(folder/'tablica š.csv')], env=env, timeout=180)
        if os.environ.get('LEANCALC_CHECK_KEEP'):
            shutil.copytree(folder, os.environ['LEANCALC_CHECK_KEEP'], dirs_exist_ok=True)
        lines = results.read_text(encoding='utf-8').splitlines()
        print('\n'.join(lines))
        passed = sum(line.startswith('PASS: ') for line in lines)
        if lines[-1:] != ['DONE'] or any(line.startswith('FAIL') for line in lines):
            sys.exit('the desktop check failed')
        if process.returncode:
            sys.exit(f'LeanCalc ended with status {process.returncode}')
        print('PASS: Closing the window ends the program with status 0'); passed += 1
        for name, part in (('book.xlsx', 'xl/workbook.xml'), ('book.ods', 'content.xml')):
            with zipfile.ZipFile(folder/name) as archive:
                assert archive.testzip() is None and part in archive.namelist()
        print('PASS: The saved XLSX and ODS are sound ZIP packages'); passed += 1
        pdf = (folder/'sheet.pdf').read_bytes()
        assert pdf.startswith(b'%PDF-') and pdf.rstrip().endswith(b'%%EOF')
        if shutil.which('pdftotext'):
            text = subprocess.run(['pdftotext', '-layout', str(folder/'sheet.pdf'), '-'], capture_output=True, check=True).stdout.decode()
            # pdftotext's layout mode may leave out a space between mathematical signs.
            found = ''.join(text.split())
            assert all(''.join(part.split()) in found for part in ('Šćepan Łódź €5 (a\\b)', 'žaba', 'λ ≤ ∞')), text
            print('PASS: pdftotext reads the text back from the exported PDF')
    print(f'{passed} desktop checks passed')
    if passed != EXPECTED + 2:
        sys.exit(f'expected {EXPECTED + 2}')


if __name__ == '__main__':
    main()
