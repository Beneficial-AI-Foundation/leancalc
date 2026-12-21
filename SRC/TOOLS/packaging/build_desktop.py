#!/usr/bin/env python3
"""Check the proofs, then build and test LeanCalc for Linux or Windows.

  build_desktop.py linux|windows LEAN_PREFIX DEPS_DIR WORK_DIR [MINGW_SYSROOT]

Called by linux/build-release.sh and windows/release.ps1, which first build Tcl/Tk into
WORK_DIR/tcltk and zlib, libxml2 and libarchive into WORK_DIR/c-libraries. The result is the
folder WORK_DIR/dist/LeanCalc. The macOS app has its own recipe, macos/build.py."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
SOURCE = ROOT/'SRC'
PACKAGING = SOURCE/'TOOLS/packaging'
sys.path.insert(0, str(SOURCE/'TOOLS'))
from source_layout import CODE_MODULES

PYTHON = [sys.executable, '-X', 'utf8']
NATIVE = ('bridge.c', 'interchange.c', 'pdf_portable.c')
TEST_DATA = ('odf-schema', 'ods-sampledata', 'ods-subtotalssamplefile')
# System libraries an ordinary X11 desktop has; everything else must be in the package.
LINUX_SYSTEM = {'libc.so.6', 'libm.so.6', 'libdl.so.2', 'libpthread.so.0', 'libgcc_s.so.1', 'ld-linux-x86-64.so.2',
                'libX11.so.6', 'libXft.so.2', 'libfontconfig.so.1', 'libz.so.1'}  # libXft needs zlib itself
# Part of Windows 10 1903 and later and of Windows Server 2022 (icu.dll: used by Lean's runtime).
WINDOWS_SYSTEM = {'kernel32.dll', 'user32.dll', 'gdi32.dll', 'advapi32.dll', 'shell32.dll', 'ole32.dll',
                  'oleaut32.dll', 'comdlg32.dll', 'comctl32.dll', 'imm32.dll', 'winspool.drv', 'netapi32.dll',
                  'userenv.dll', 'ws2_32.dll', 'psapi.dll', 'iphlpapi.dll', 'dbghelp.dll', 'crypt32.dll',
                  'bcrypt.dll', 'ucrtbase.dll', 'icu.dll'}
DESKTOP_ENTRY = """[Desktop Entry]
Type=Application
Name=LeanCalc
Comment=Spreadsheet written in Lean
Exec=LeanCalc %f
TryExec=LeanCalc
Icon=leancalc
Terminal=false
Categories=Office;Spreadsheet;
MimeType=text/csv;text/tab-separated-values;application/vnd.oasis.opendocument.spreadsheet;application/vnd.openxmlformats-officedocument.spreadsheetml.sheet;
StartupNotify=false
"""


def run(*args, **options):
    print('+', ' '.join(map(str, args)), flush=True)
    subprocess.run(list(map(str, args)), check=True, **options)


def test_inputs(deps):
    """The three pinned test data files, checked against sources.json."""
    found = {}
    for item in json.loads((PACKAGING/'sources.json').read_text(encoding='utf-8')):
        if item['name'] in TEST_DATA:
            path = deps/item['name']/item['file']
            if not path.exists():
                path = deps/item['file']
            if hashlib.sha256(path.read_bytes()).hexdigest() != item['sha256']:
                sys.exit('sha256 mismatch: ' + str(path))
            found[item['name']] = path
    return found


def copy_scripts(tcltk, resources):
    for name in ('tcl9.0', 'tk9.0', 'tcl9'):
        shutil.copytree(tcltk/'lib'/name, resources/name)
    startup = b''.join((SOURCE/'NATIVE'/name).read_bytes() for name in ('mac_documents.tcl', 'desktop_startup.tcl'))
    (resources/'native-startup.tcl').write_bytes(startup)


def copy_licenses(folder, lean, work):
    folder.mkdir(parents=True)
    shutil.copyfile(ROOT/'LICENSE', folder/'LeanCalc-LICENSE')
    for name in ('LICENSE', 'LICENSES'):
        shutil.copyfile(lean/name, folder/('Lean-' + name))
    for name in ('tcl', 'tk'):
        shutil.copyfile(work/name/'license.terms', folder/(name + '-license.terms'))
    for path in sorted((work/'c-libraries/licenses').iterdir()):
        shutil.copyfile(path, folder/path.name)


def prefix_maps(lean, work):
    """Build directories must not appear in the program (assert messages, lean.h)."""
    maps = [(work, 'build'), (ROOT, 'leancalc'), (lean, 'lean')]
    names = []
    for path, name in maps:
        text = str(path)
        # Windows: leanc also spells its own directory with a small drive letter.
        for variant in dict.fromkeys((text, text[:1].lower() + text[1:], text.replace('\\', '/'))):
            names.append(f'-ffile-prefix-map={variant}={name}')
    return names


def build_linux(lean, work, generated):
    tree = work/'dist/LeanCalc'
    binaries, libraries, share = tree/'bin', tree/'lib', tree/'share'
    resources = share/'leancalc'
    for folder in (binaries, libraries, resources):
        folder.mkdir(parents=True)
    tcltk, c = work/'tcltk', work/'c-libraries'
    for name in ('libtcl9.0.so', 'libtcl9tk9.0.so'):
        shutil.copyfile(tcltk/'lib'/name, libraries/name)
        (libraries/name).chmod(0o755)
    copy_scripts(tcltk, resources)
    binary = binaries/'LeanCalc'
    # Lean's own clang has no C library headers on Linux, so leanc drives the system compiler.
    run(lean/'bin/leanc', '-O2', '-g0', *prefix_maps(lean, work),
        '-I', tcltk/'include', '-I', c/'include', '-I', c/'include/libxml2', '-o', binary, *generated,
        *(SOURCE/'NATIVE'/name for name in NATIVE),
        c/'lib/libxml2.a', c/'lib/libarchive.a', c/'lib/libz.a', '-lm',
        '-L', lean/'lib', '-L', libraries, '-ltcl9.0', '-ltcl9tk9.0', '-Wl,-rpath,$ORIGIN/../lib',
        env=dict(os.environ, LEAN_CC='/usr/bin/cc'))
    run('/usr/bin/strip', '--strip-debug', binary, *libraries.iterdir())
    (share/'applications').mkdir()
    (share/'applications/leancalc.desktop').write_text(DESKTOP_ENTRY)
    (share/'pixmaps').mkdir()
    shutil.copyfile(SOURCE/'assets/LeanCalc.png', share/'pixmaps/leancalc.png')
    copy_licenses(share/'licenses/leancalc', lean, work)
    shutil.copyfile(SOURCE/'DOC/README-app.md', tree/'README.md')
    shipped = {p.name for p in libraries.iterdir()}
    for path in (binary, *libraries.iterdir()):
        dynamic = subprocess.check_output(['/usr/bin/readelf', '-d', str(path)], text=True).splitlines()
        needed = {line.split('[')[1].rstrip(']') for line in dynamic if '(NEEDED)' in line}
        if needed - shipped - LINUX_SYSTEM:
            sys.exit(f'{path.name} needs libraries that are not shipped: {needed - shipped - LINUX_SYSTEM}')
        print(path.name, 'needs', ', '.join(sorted(needed)))
    return tree, binary


def pe_imports(path):
    """Names of the DLLs a Windows program or DLL imports."""
    data = path.read_bytes()
    pe = struct.unpack_from('<I', data, 0x3C)[0]
    count = struct.unpack_from('<H', data, pe + 6)[0]
    size = struct.unpack_from('<H', data, pe + 20)[0]
    sections = [struct.unpack_from('<IIII', data, pe + 24 + size + 40*i + 8) for i in range(count)]
    def offset(address):
        for virtual_size, virtual, raw_size, raw in sections:
            if virtual <= address < virtual + max(virtual_size, raw_size):
                return raw + address - virtual
        raise ValueError(f'{path}: address {address:#x} is outside every section')
    names, entry = [], offset(struct.unpack_from('<I', data, pe + 24 + 112 + 8)[0])
    while any(fields := struct.unpack_from('<IIIII', data, entry)):
        start = offset(fields[3])
        names.append(data[start:data.index(b'\0', start)].decode('ascii').lower())
        entry += 20
    return names


def build_windows(lean, work, generated, sysroot):
    tree = work/'dist/LeanCalc'
    resources = tree/'lib'
    resources.mkdir(parents=True)
    tcltk, c = work/'tcltk', work/'c-libraries'
    dlls = ('tcl90.dll', 'tcl9tk90.dll')
    for name in dlls:
        shutil.copyfile(tcltk/'bin'/name, tree/name)
    copy_scripts(tcltk, resources)
    # desktop_startup.tcl sets it as the icon of every window
    shutil.copyfile(SOURCE/'assets/LeanCalc-256.png', resources/'icon.png')
    # Lean's Windows toolchain has no C library headers. The C files are compiled with Lean's
    # clang and the MinGW-w64 headers of the toolchain that built Tcl/Tk; leanc then compiles
    # the generated C and links everything.
    clang_headers = sorted((sysroot/'lib/clang').glob('*/include'))[-1]
    maps = prefix_maps(lean, work)
    objects = []
    for name in NATIVE:
        target = work/(name + '.o')
        run(lean/'bin/clang.exe', '--target=x86_64-w64-windows-gnu', '-O2', '-g0', *maps,
            '-nostdinc', '-isystem', clang_headers, '-isystem', sysroot/'include',
            '-DLIBXML_STATIC', '-DLIBARCHIVE_STATIC', '-I', lean/'include', '-I', tcltk/'include',
            '-I', c/'include', '-I', c/'include/libxml2', '-c', SOURCE/'NATIVE'/name, '-o', target)
        objects.append(target)
    # The program's icon (resource 1), which Explorer, the Start menu and Tk's windows use.
    icon = work/'windows_icon.o'
    run(sysroot/'bin/windres.exe', '-i', 'windows_icon.rc', '-O', 'coff', '-o', icon, cwd=SOURCE/'NATIVE')
    objects.append(icon)
    binary = tree/'LeanCalc.exe'
    run(lean/'bin/leanc.exe', '-O2', '-g0', *maps, '-o', binary, *generated, *objects,
        c/'lib/libxml2.a', c/'lib/libarchive.a', c/'lib/libz.a',
        '-L', tcltk/'lib', '-ltcl90', '-ltcl9tk90', '-lbcrypt',
        '-Wl,--subsystem,windows', '-Wl,--no-insert-timestamp', '-Wl,--build-id=none')
    for name in ('LeanCalc.exe', *dlls):
        imports = pe_imports(tree/name)
        print(name, 'imports', ', '.join(imports))
        missing = [n for n in imports if n not in WINDOWS_SYSTEM and n not in dlls and not n.startswith('api-ms-win-crt-')]
        if missing:
            sys.exit(f'{name} needs DLLs that are not shipped: {missing}')
    licenses = tree/'licenses'
    copy_licenses(licenses, lean, work)
    for path in sorted((sysroot/'share/licenses/crt').iterdir()):
        if path.is_file():   # start-up code linked into the Tcl/Tk DLLs
            shutil.copyfile(path, licenses/('mingw-w64-' + path.name))
    shutil.copyfile(SOURCE/'DOC/README-app.md', tree/'README.md')
    return tree, binary


def run_tests(binary, work, inputs):
    """The existing checks, against the staged program in a separate copy of the test files."""
    tests = work/'tests'
    shutil.copytree(SOURCE, tests/'SRC', ignore=shutil.ignore_patterns('LEAN', 'vendor', '__pycache__', '*.log'))
    (tests/'tmp').mkdir()
    (tests/'SRC/vendor/odf1.3').mkdir(parents=True)
    shutil.copyfile(inputs['odf-schema'], tests/'SRC/vendor/odf1.3/schema.rng')
    for name in ('ods-sampledata', 'ods-subtotalssamplefile'):
        shutil.copyfile(inputs[name], tests/'SRC/fixtures/ods'/inputs[name].name)
    tools = work/'test-tools'
    tools.mkdir()
    for folder, pattern in ((work/'tcltk/bin', 'tclsh*'), (work/'tcltk/bin', 'tcl90.dll'), (work/'c-libraries/bin', 'xmllint*')):
        for path in folder.glob(pattern):
            shutil.copy2(path, tools/path.name)
    run(*PYTHON, PACKAGING/'run_tests.py', binary, tests, tools, env=dict(os.environ, TCL_LIBRARY=str(work/'tcltk/lib/tcl9.0')))


def main():
    system = sys.argv[1]
    lean, deps, work = (Path(p).resolve() for p in sys.argv[2:5])
    inputs = test_inputs(deps)
    run(*PYTHON, PACKAGING/'check_build.py')
    # Lake's C output, whose package-qualified names agree with its .olean files.
    generated = [ROOT/'.lake/build/ir/CODE'/(m.split('.')[-1] + '.c') for m in CODE_MODULES]
    if system == 'linux':
        tree, binary = build_linux(lean, work, generated)
    else:
        tree, binary = build_windows(lean, work, generated, Path(sys.argv[5]).resolve())
    run_tests(binary, work, inputs)
    print('Built and tested:', tree)


if __name__ == '__main__':
    main()
