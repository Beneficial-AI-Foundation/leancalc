#!/usr/bin/env python3
"""Compile Lean -> C -> native macOS app, Linux or Windows install tree; Python is only a build tool.

macOS (development): python3 SRC/build.py
    Homebrew GMP/libuv, the bundled SRC/vendor/tcltk-9.0.4 runtime, LaTeX for the manual.
macOS (release):     python3 SRC/build.py --tcltk-prefix PREFIX --compat-libs DIR --release
    Tcl/Tk 9.0.4 (Aqua) and static GMP/libuv built from pinned sources by
    SRC/release_macos.sh; no Homebrew, no vendored runtime, no LaTeX.
Linux:               python3 SRC/build.py --toolchain /opt/lean --tk-bundle PREFIX --interchange-prefix PREFIX2
Windows:             python SRC/build.py --toolchain C:/lean --tk-bundle C:/tcltk --interchange-prefix C:/ilibs
                     --mingw-sysroot C:/msys64/clang64

--tk-bundle on Linux/Windows is a Tcl/Tk 9.0.4 install prefix (Linux: lib/libtcl9.0.so,
lib/libtcl9tk9.0.so; Windows: bin/tcl90.dll, bin/tcl9tk90.dll, lib/libtcl90.dll.a, ...;
both: lib/tcl9.0, lib/tk9.0). --interchange-prefix is the prefix SRC/build_interchange.sh
installs static zlib, libxml2 and libarchive into (lib/*.a, include/, licenses/); macOS uses
the system libxml2 and libarchive instead.

--release (all platforms): no LaTeX manual rebuild (the committed LeanCalc.pdf is shipped),
the Tcl/AppleScript literals in the Lean sources and SRC/release-sources.json must already
match their sources (nothing in the tree is rewritten), SRC/verification.json must record
exactly these Lean sources (the release steps regenerate it with SRC/check_proofs.py first),
and the headless native test suite runs instead of build_document.py's.

Every build ships SRC/verification.json, the proof record, next to LeanCalc.pdf.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import plistlib
import shutil
import subprocess
import sys
# The embedded Python of the Windows release build does not put the script's folder on sys.path.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from source_layout import LEAN_SOURCE, CODE_MODULES, SPEC_MODULES, PROOF_MODULES, module_path, check_layers

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / 'SRC'
BUILD = ROOT / '.lean-calc-build'
APP = ROOT / 'dist/LeanCalc.app'
TREE = ROOT / 'dist/LeanCalc'
VERSION = 'leanprover--lean4---v4.35.0-rc3'
RELEASE, BUILD_NUMBER = '0.6.2', 14
MINIMUM_MACOS = '14.0'
NATIVE_SOURCES = ('bridge.c', 'interchange.c', 'pdf_bridge.m', 'pdf_portable.c')
SCRIPTS = ('objects.tcl', 'grid_layout.tcl', 'shortcuts.tcl', 'formatting.tcl', 'mac_documents.tcl',
           'convert_numbers.applescript')
# Headless native checks (Tcl without a display): option and number of PASS lines.
# The timing-based --performance-self-test and the display-bound GUI tests are not here.
NATIVE_TESTS = [('--self-test', 61), ('--interaction-self-test', 17), ('--phase2-self-test', 87),
                ('--phase2-interaction-test', 23), ('--formula-picking-test', 25), ('--save-tabs-test', 19),
                ('--math-test', 82), ('--stage3-test', 30), ('--ods-test', 15), ('--stage3-interaction-test', 8),
                ('--features-test', 87), ('--features-interaction-test', 13), ('--document-open-test', 17),
                ('--persistence-test', 15), ('--range-shortcuts-test', 34), ('--screenshot-roundtrip-test', 5),
                ('--grid-layout-test', 22)]


def remove_tree(path):
    """shutil.rmtree that also removes read-only files (Tcl installs its message catalogs
    read-only, which Windows refuses to delete)."""
    import stat
    def retry(function, name, _):
        os.chmod(name, stat.S_IWRITE)
        function(name)
    shutil.rmtree(path, onerror=retry)


def run(*args):
    print('+', ' '.join(map(str, args)), flush=True)
    subprocess.run(list(map(str, args)), cwd=ROOT, check=True)


def version_key(text):
    return tuple(int(part) for part in text.split('.'))


def minimum_macos(library):
    """Newest macOS version any object in a static library was built for."""
    listing = subprocess.check_output(['/usr/bin/otool', '-l', str(library)], text=True)
    found = [line.split()[1] for line in listing.splitlines() if line.strip().startswith('minos ')]
    return max(found, key=version_key) if found else MINIMUM_MACOS


def sync_literals(release):
    """Keep the Tcl/AppleScript sources and their compiled Lean string literals synchronized.
    In a release build the committed Lean sources must already be synchronized."""
    for file, definition, script in [('LeanCalc.lean', 'objectUIScript', 'objects.tcl'),
                                     ('LeanCalc.lean', 'gridLayoutScript', 'grid_layout.tcl'),
                                     ('LeanCalc.lean', 'shortcutsScript', 'shortcuts.tcl'),
                                     ('LeanCalc.lean', 'formattingScript', 'formatting.tcl'),
                                     ('FileFormats.lean', 'numbersScript', 'convert_numbers.applescript')]:
        path = LEAN_SOURCE / 'CODE' / file
        text = path.read_text(encoding='utf-8')
        prefix = 'def ' + definition + ' : String := '
        literal = prefix + json.dumps((SOURCE / script).read_text(encoding='utf-8'), ensure_ascii=False)
        updated = '\n'.join(literal if line.startswith(prefix) else line for line in text.splitlines()) + '\n'
        if updated != text:
            if release:
                raise SystemExit(f'{path.relative_to(ROOT).as_posix()}: {definition} differs from SRC/{script}; '
                                 'run python3 SRC/build.py and commit the result.')
            path.write_text(updated, encoding='utf-8')


def source_manifest(release):
    """SRC/release-sources.json: hashes of every source compiled or bundled into the app."""
    runtime_sources = [LEAN_SOURCE / module_path(module) for module in CODE_MODULES]
    runtime_sources += [SOURCE / name for name in NATIVE_SOURCES + SCRIPTS]
    manifest = {'release': RELEASE, 'build': BUILD_NUMBER, 'lean_modules': list(CODE_MODULES),
                'sources': {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                            for p in runtime_sources}}
    text = json.dumps(manifest, indent=2) + '\n'
    target = SOURCE / 'release-sources.json'
    if release:
        if target.read_text(encoding='utf-8') != text:
            raise SystemExit('SRC/release-sources.json does not match the sources; '
                             'run python3 SRC/build.py and commit the result.')
    else:
        target.write_text(text, encoding='utf-8')


def proof_record(release):
    """SRC/verification.json, shipped in the app. In a release build it must be the record
    of exactly these sources: every file it lists has the recorded sha256, and it lists every
    Lean module. Only SRC/check_proofs.py (Lean) can write it; this check needs no Lean."""
    path = SOURCE / 'verification.json'
    if release:
        record = json.loads(path.read_text(encoding='utf-8'))
        hashes = record.get('sha256', {})
        stale = sorted(name for name, digest in hashes.items()
                       if not (ROOT / name).is_file() or
                       hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest)
        modules = CODE_MODULES + SPEC_MODULES + PROOF_MODULES
        missing = sorted(m for m in modules if (LEAN_SOURCE / module_path(m)).relative_to(ROOT).as_posix() not in hashes)
        if stale or missing:
            raise SystemExit('SRC/verification.json is not the proof record of these sources '
                             f'(changed: {", ".join(stale) or "none"}; unrecorded: {", ".join(missing) or "none"}); '
                             'run python3 SRC/check_proofs.py first.')
    return path


def compile_lean(lean):
    """Lean -> C for every CODE module, in dependency order; returns the generated C files."""
    check_layers()
    generated = BUILD / 'generated/CODE'
    generated.mkdir(parents=True, exist_ok=True)
    compiled = BUILD / 'code-modules'
    (compiled / 'CODE').mkdir(parents=True, exist_ok=True)
    os.environ['LEAN_PATH'] = str(compiled)
    for module in CODE_MODULES:
        run(lean, '-R', LEAN_SOURCE, '-o', compiled / module_path(module, '.olean'),
            '-c', generated / (module.split('.')[-1] + '.c'), LEAN_SOURCE / module_path(module))
    return [generated / (module.split('.')[-1] + '.c') for module in CODE_MODULES]


def native_tests(executable, gui):
    """Run the headless native test suite (and the GUI self-test on request) from ROOT."""
    for option, expected in NATIVE_TESTS + ([('--gui-self-test', None)] if gui else []):
        print('+', executable, option, flush=True)
        result = subprocess.run([str(executable), option], cwd=ROOT, stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = result.stdout.decode('utf-8', 'replace')
        sys.stdout.write(output)
        sys.stdout.flush()
        if result.returncode:
            raise SystemExit(f'{executable.name} {option} failed with exit status {result.returncode}')
        passed = sum(1 for line in output.splitlines() if line.startswith('PASS: '))
        if expected is not None and passed != expected:
            raise SystemExit(f'{executable.name} {option}: expected {expected} checks, got {passed}')
    print(f'Native tests passed: {sum(n for _, n in NATIVE_TESTS)} checks in {len(NATIVE_TESTS)} suites.', flush=True)


def copy_licenses(licenses, toolchain, interchange=None):
    shutil.copy2(toolchain / 'LICENSE', licenses / 'Lean-LICENSE')
    # Lean's LICENSES also covers the GMP and libuv code linked from its toolchain.
    shutil.copy2(toolchain / 'LICENSES', licenses / 'Lean-dependencies.txt')
    for name in ('Tcl-license.terms', 'Tk-license.terms'):
        shutil.copy2(SOURCE / 'vendor' / name, licenses / name)
    if interchange is not None:
        for text in sorted((interchange / 'licenses').glob('*')):
            shutil.copy2(text, licenses / text.name)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--toolchain', type=Path, default=Path.home() / '.elan/toolchains' / VERSION)
    default_tk = SOURCE / 'vendor/tcltk-9.0.4' if sys.platform == 'darwin' else BUILD / 'tcltk-9.0.4'
    parser.add_argument('--tk-bundle', type=Path, default=default_tk,
                        help='macOS: bundled Tcl/Tk runtime; Linux/Windows: Tcl/Tk 9.0.4 install prefix')
    parser.add_argument('--tcltk-prefix', type=Path,
                        help='macOS: Tcl/Tk 9.0.4 Aqua install prefix whose dylibs have @rpath install names')
    parser.add_argument('--compat-libs', type=Path,
                        help='macOS: directory with static libgmp.a, libuv.a and licenses/ (default: Homebrew)')
    parser.add_argument('--interchange-prefix', type=Path,
                        help='Linux/Windows: static zlib, libxml2 and libarchive (SRC/build_interchange.sh)')
    parser.add_argument('--mingw-sysroot', type=Path,
                        help='Windows: MinGW-w64 (MSYS2 CLANG64) root whose include/ has the C headers')
    parser.add_argument('--release', action='store_true',
                        help='release build: no LaTeX, no source rewriting, headless native test suite')
    parser.add_argument('--gui-test', action='store_true')
    parser.add_argument('--skip-manual', action='store_true',
                        help='macOS: do not rebuild LeanCalc.pdf (no LaTeX needed); bundle the existing one')
    options = parser.parse_args()
    toolchain = options.toolchain.resolve()
    BUILD.mkdir(exist_ok=True)
    sync_literals(options.release)
    source_manifest(options.release)
    proof_record(options.release)
    if sys.platform == 'win32':
        return build_windows(parser, options, toolchain)
    if not (toolchain / 'bin/lean').exists():
        parser.error('Install Lean 4.35.0-rc3 or supply --toolchain.')
    if sys.platform.startswith('linux'):
        return build_linux(parser, options, toolchain)
    if sys.platform != 'darwin':
        parser.error('Unsupported platform: ' + sys.platform)
    return build_macos(parser, options, toolchain)


def build_macos(parser, options, toolchain):
    from build_icon import build_icon
    if options.tcltk_prefix:
        runtime = options.tcltk_prefix.resolve()
        tk_libraries = runtime / 'lib'
        tk_data = (('tcl9.0', 'tcl9.0'), ('tk9.0', 'tk9.0'), ('tcl9', 'tcl9'))
        for name in ('libtcl9.0.dylib', 'libtcl9tk9.0.dylib', 'tcl9.0/init.tcl', 'tk9.0/tk.tcl'):
            if not (tk_libraries / name).exists():
                parser.error(f'--tcltk-prefix must be a Tcl/Tk 9.0.4 prefix containing lib/{name}.')
    else:
        runtime = options.tk_bundle.resolve()
        tk_libraries = runtime
        tk_data = (('_tcl_data', 'tcl9.0'), ('_tk_data', 'tk9.0'), ('tcl9', 'tcl9'))
        if not (runtime / 'libtcl9.0.dylib').exists():
            parser.error('Supply --tk-bundle with Tcl/Tk 9.0.4 libraries and _tcl_data/_tk_data, '
                         'or --tcltk-prefix with a Tcl/Tk 9.0.4 install prefix.')
    generated = compile_lean(toolchain / 'bin/lean')
    # Only replace our own build artifact after successful Lean compilation.
    if APP.exists():
        remove_tree(APP)
    contents = APP / 'Contents'
    binaries = contents / 'MacOS'
    libraries = contents / 'Frameworks'
    resources = contents / 'Resources'
    for folder in (binaries, libraries, resources):
        folder.mkdir(parents=True, exist_ok=True)
    for name in ('libtcl9.0.dylib', 'libtcl9tk9.0.dylib'):
        shutil.copy2(tk_libraries / name, libraries / name)
    for src, dst in tk_data:
        shutil.copytree(tk_libraries / src, resources / dst, symlinks=False)
    shutil.copy2(SOURCE / 'mac_documents.tcl', resources / 'native-startup.tcl')
    os.environ['LEAN_CC'] = '/usr/bin/clang'
    # Static GMP/libuv set the oldest macOS the app can run on (the toolchain copies target
    # macOS 15). Prefer --compat-libs, then libraries built for macOS 14 by
    # build_compat_libs.py; Homebrew's target its own macOS.
    compat = BUILD / 'compat-libs'
    compat.mkdir(exist_ok=True)
    compat_source = options.compat_libs.resolve() if options.compat_libs else BUILD / 'compat-libs-14'
    if not options.compat_libs and not all((compat_source / name).exists() for name in ('libgmp.a', 'libuv.a')):
        compat_source = Path('/opt/homebrew/lib')
    for name in ('libgmp.a', 'libuv.a'):
        dependency = compat_source / name
        if not dependency.exists():
            parser.error(f'--compat-libs lacks {name}.' if options.compat_libs else
                         'Install Homebrew gmp and libuv (static libraries required), or supply --compat-libs.')
        if (compat / name).exists():
            (compat / name).unlink()
        shutil.copy2(dependency, compat / name)
    minimum = max([MINIMUM_MACOS] + [minimum_macos(compat / name) for name in ('libgmp.a', 'libuv.a')], key=version_key)
    if minimum != MINIMUM_MACOS:
        print(f'WARNING: {compat_source} libraries need macOS {minimum}, so the app will require macOS {minimum}.\n'
              f'         For macOS {MINIMUM_MACOS} support, first run: python3 SRC/build_compat_libs.py', flush=True)
    os.environ['MACOSX_DEPLOYMENT_TARGET'] = minimum
    sdk = subprocess.check_output(['/usr/bin/xcrun', '--show-sdk-path'], text=True).strip()
    # Reproducibility: no build-directory paths in the binary (-ffile-prefix-map) and no
    # debug map naming temporary object files (-Wl,-S).
    run(toolchain / 'bin/leanc', '-O2', '-isysroot', sdk, '-ffile-prefix-map=' + str(ROOT) + '=.',
        '-ffile-prefix-map=' + str(toolchain) + '=/lean',
        '-I', SOURCE / 'vendor/tcl9.0.4', '-o', binaries / 'LeanCalc', *generated,
        SOURCE / 'bridge.c', SOURCE / 'interchange.c', SOURCE / 'pdf_bridge.m',
        '-framework', 'AppKit', '-framework', 'CoreGraphics', '-I', Path(sdk) / 'usr/include/libxml2',
        '-I', SOURCE / 'vendor/libarchive', '-lxml2', '-larchive.2', '-lz', '-L', compat, '-L', toolchain / 'lib',
        '-L', libraries, '-ltcl9.0', '-ltcl9tk9.0', '-Wl,-rpath,@executable_path/../Frameworks', '-Wl,-S')
    build_icon(resources / 'LeanCalc.icns')
    info = {
        'CFBundleExecutable': 'LeanCalc', 'CFBundleName': 'LeanCalc',
        'CFBundleDisplayName': 'LeanCalc', 'CFBundleIdentifier': 'org.baif.leancalc',
        'CFBundleInfoDictionaryVersion': '6.0',
        'CFBundlePackageType': 'APPL', 'CFBundleShortVersionString': RELEASE, 'CFBundleVersion': str(BUILD_NUMBER),
        'CFBundleIconFile': 'LeanCalc.icns', 'LSMinimumSystemVersion': minimum,
        'NSHighResolutionCapable': True,
        'NSAppleEventsUsageDescription': 'LeanCalc uses Numbers to open Numbers and legacy Excel files and to save Numbers files.',
        'CFBundleDocumentTypes': [
            {'CFBundleTypeName': 'Spreadsheet', 'CFBundleTypeRole': 'Editor', 'LSHandlerRank': 'Alternate', 'CFBundleTypeExtensions': ['xlsx','numbers','tsv','txt'], 'LSItemContentTypes': ['org.openxmlformats.spreadsheetml.sheet','com.apple.iwork.numbers.sffnumbers','public.tab-separated-values-text']},
            {'CFBundleTypeName': 'Legacy Excel', 'CFBundleTypeRole': 'Viewer', 'LSHandlerRank': 'Alternate', 'CFBundleTypeExtensions': ['xls'], 'LSItemContentTypes': ['com.microsoft.excel.xls']},
            {'CFBundleTypeName': 'LeanCalc workbook', 'CFBundleTypeRole': 'Editor',
             'LSHandlerRank': 'Owner', 'LSItemContentTypes': ['org.baif.leancalc.workbook'],
             'CFBundleTypeExtensions': ['lcalc'], 'CFBundleTypeIconFile': 'LeanCalc.icns'},
            {'CFBundleTypeName': 'CSV spreadsheet', 'CFBundleTypeRole': 'Editor',
             'LSHandlerRank': 'Alternate', 'LSItemContentTypes': ['public.comma-separated-values'],
             'CFBundleTypeExtensions': ['csv']},
            {'CFBundleTypeName': 'OpenDocument spreadsheet', 'CFBundleTypeRole': 'Editor',
             'LSHandlerRank': 'Alternate', 'LSItemContentTypes': ['org.oasis-open.opendocument.spreadsheet'],
             'CFBundleTypeExtensions': ['ods']},
        ],
        'UTExportedTypeDeclarations': [{
            'UTTypeIdentifier': 'org.baif.leancalc.workbook',
            'UTTypeDescription': 'LeanCalc workbook',
            'UTTypeConformsTo': ['public.json'],
            'UTTypeTagSpecification': {'public.filename-extension': ['lcalc']},
        }],
        'UTImportedTypeDeclarations': [{
            'UTTypeIdentifier': 'org.oasis-open.opendocument.spreadsheet',
            'UTTypeDescription': 'OpenDocument spreadsheet',
            'UTTypeConformsTo': ['public.data'],
            'UTTypeTagSpecification': {'public.filename-extension': ['ods'],
                                       'public.mime-type': 'application/vnd.oasis.opendocument.spreadsheet'},
        }],

    }
    with (contents / 'Info.plist').open('wb') as stream:
        plistlib.dump(info, stream)
    licenses = resources / 'Licenses'
    licenses.mkdir()
    copy_licenses(licenses, toolchain)
    if options.compat_libs:
        texts = sorted((compat_source / 'licenses').glob('*'))
        if not any(text.name.startswith('gmp-') for text in texts) or \
                not any(text.name.startswith('libuv-') for text in texts):
            parser.error('--compat-libs lacks licenses/gmp-* and licenses/libuv-*.')
        for text in texts:
            shutil.copy2(text, licenses / text.name)
    else:
        for package, names in [('gmp', ['COPYING', 'COPYING.LESSERv3']), ('libuv', ['LICENSE', 'LICENSE-extra'])]:
            package_root = (Path('/opt/homebrew/opt') / package).resolve()
            for name in names:
                shutil.copy2(package_root / name, licenses / (package + '-' + name))
    shutil.copy2(SOURCE / 'vendor/Libarchive-COPYING', licenses / 'Libarchive-COPYING')
    # Sign before tests: exercise the same restrictions that the packaged app uses. The Lean
    # production policy (DevicePolicy, --device-policy) gives the hardened runtime and the
    # entitlements; VeriLib's Developer ID signature keeps them.
    policy = json.loads(subprocess.check_output([str(binaries / 'LeanCalc'), '--device-policy'], text=True))
    from verify_device_policy import validate, CS_RUNTIME
    entitlements = {key: True for key in policy['entitlements']}
    validate(policy, entitlements, CS_RUNTIME, info)
    entitlement_path = BUILD / 'device-entitlements.plist'
    entitlement_path.write_bytes(plistlib.dumps(entitlements))
    for library in sorted(libraries.glob('*.dylib')):
        run('/usr/bin/codesign', '--force', '--sign', '-', library)
    def sign_app():
        run('/usr/bin/codesign', '--force', '--sign', '-', '--options', 'runtime',
            '--entitlements', entitlement_path, APP)
    sign_app()
    run(sys.executable, SOURCE / 'verify_device_policy.py')
    run(sys.executable, SOURCE / 'verify_bundle.py')
    if options.release:
        native_tests(binaries / 'LeanCalc', options.gui_test)
    else:
        run(binaries / 'LeanCalc', '--self-test')
        if options.gui_test:
            run(binaries / 'LeanCalc', '--gui-self-test')
        run(sys.executable, SOURCE / 'build_document.py', *(['--skip-manual'] if options.skip_manual else []))
    shutil.copy2(ROOT / 'LeanCalc.pdf', resources / 'LeanCalc.pdf')
    shutil.copy2(proof_record(options.release), resources / 'verification.json')
    sign_app()
    run('/usr/bin/codesign', '--verify', '--deep', '--strict', APP)
    run(sys.executable, SOURCE / 'verify_device_policy.py')
    if options.release:
        print('Built:', APP)
        return
    zip_path = ROOT / 'dist/LeanCalc-AppleSilicon.zip'
    if zip_path.exists():
        zip_path.unlink()
    run('/usr/bin/ditto', '-c', '-k', '--sequesterRsrc', '--keepParent', APP, zip_path)
    diagnostic = ROOT / 'dist/Diagnose LeanCalc.command'
    shutil.copy2(SOURCE / 'Diagnose LeanCalc.command', diagnostic)
    diagnostic.chmod(0o755)
    print('Diagnostic launcher:', diagnostic)
    print('Built:', APP)
    print('Generated C:', BUILD / 'generated/CODE/LeanCalc.c')


def interchange_prefix(parser, options, names):
    if options.interchange_prefix is None:
        parser.error('Supply --interchange-prefix with static zlib, libxml2 and libarchive '
                     '(SRC/build_interchange.sh).')
    prefix = options.interchange_prefix.resolve()
    for name in names + ('include/libxml2/libxml/parser.h', 'include/archive.h', 'include/zlib.h'):
        if not (prefix / name).exists():
            parser.error(f'--interchange-prefix lacks {name}.')
    if not any((prefix / 'licenses').glob('*')):
        parser.error('--interchange-prefix lacks licenses/.')
    return prefix


LINUX_LIBS = ('libtcl9.0.so', 'libtcl9tk9.0.so')
INTERCHANGE_LIBS = ('lib/libarchive.a', 'lib/libxml2.a', 'lib/libz.a')


def build_linux(parser, options, toolchain):
    """Linux layout: dist/LeanCalc/{bin,lib,share/leancalc,share/licenses/leancalc,share/applications}."""
    prefix = options.tk_bundle.resolve()
    for name in LINUX_LIBS:
        if not (prefix / 'lib' / name).exists():
            parser.error(f'--tk-bundle must be a Tcl/Tk 9.0.4 prefix containing lib/{name} '
                         '(build Tcl/Tk 9.0.4 from source with --prefix=<dir>).')
    for name in ('tcl9.0', 'tk9.0'):
        if not (prefix / 'lib' / name / ('init.tcl' if name == 'tcl9.0' else 'tk.tcl')).exists():
            parser.error(f'Tcl/Tk prefix lacks lib/{name} script library.')
    interchange = interchange_prefix(parser, options, INTERCHANGE_LIBS)
    generated = compile_lean(toolchain / 'bin/lean')
    tree = TREE
    if tree.exists():
        remove_tree(tree)
    binaries, libraries = tree / 'bin', tree / 'lib'
    resources, licenses = tree / 'share/leancalc', tree / 'share/licenses/leancalc'
    for folder in (binaries, libraries, resources, licenses):
        folder.mkdir(parents=True, exist_ok=True)
    for name in LINUX_LIBS:
        shutil.copy2(prefix / 'lib' / name, libraries / name)
    for name in ('tcl9.0', 'tk9.0', 'tcl9'):
        if (prefix / 'lib' / name).exists():
            shutil.copytree(prefix / 'lib' / name, resources / name, symlinks=False)
    shutil.copy2(SOURCE / 'mac_documents.tcl', resources / 'native-startup.tcl')
    # The toolchain's clang has no libc headers on Linux (the bridge needs them), so leanc
    # drives the system compiler; gmp/libuv still link statically from the toolchain.
    os.environ.setdefault('LEAN_CC', shutil.which('cc') or shutil.which('gcc') or 'cc')
    run(toolchain / 'bin/leanc', '-O2', '-ffile-prefix-map=' + str(ROOT) + '=.',
        '-ffile-prefix-map=' + str(toolchain) + '=/lean',
        '-I', SOURCE / 'vendor/tcl9.0.4', '-I', interchange / 'include', '-I', interchange / 'include/libxml2',
        '-o', binaries / 'LeanCalc', *generated,
        SOURCE / 'bridge.c', SOURCE / 'interchange.c', SOURCE / 'pdf_portable.c',
        *(interchange / name for name in INTERCHANGE_LIBS), '-lm',
        '-L', toolchain / 'lib', '-L', libraries, '-ltcl9.0', '-ltcl9tk9.0', '-Wl,-rpath,$ORIGIN/../lib')
    (tree / 'share/applications').mkdir(parents=True)
    (tree / 'share/applications/leancalc.desktop').write_text(
        '[Desktop Entry]\nType=Application\nName=LeanCalc\n'
        'Comment=Spreadsheet written in Lean\n'
        'Exec=LeanCalc %f\nTryExec=LeanCalc\nIcon=leancalc\nTerminal=false\n'
        'Categories=Office;Spreadsheet;\n'
        'MimeType=text/csv;text/tab-separated-values;application/vnd.oasis.opendocument.spreadsheet;'
        'application/vnd.openxmlformats-officedocument.spreadsheetml.sheet;\nStartupNotify=false\n')
    icons = tree / 'share/icons/hicolor/512x512/apps'
    icons.mkdir(parents=True)
    shutil.copy2(SOURCE / 'assets/LeanCalc.png', icons / 'leancalc.png')
    copy_licenses(licenses, toolchain, interchange)
    shutil.copy2(SOURCE / 'README.txt', resources / 'README.txt')
    shutil.copy2(ROOT / 'LeanCalc.pdf', resources / 'LeanCalc.pdf')
    shutil.copy2(proof_record(options.release), resources / 'verification.json')
    native_tests(binaries / 'LeanCalc', options.gui_test)
    diagnostic = tree / 'diagnose-leancalc.sh'
    shutil.copy2(SOURCE / 'diagnose-leancalc.sh', diagnostic)
    diagnostic.chmod(0o755)
    print('Diagnostic launcher:', diagnostic)
    print('Built:', tree)
    print('Generated C:', BUILD / 'generated/CODE/LeanCalc.c')


WINDOWS_ZIP = ROOT / 'dist/LeanCalc-windows-x86_64.zip'
WINDOWS_DLLS = ('tcl90.dll', 'tcl9tk90.dll')
# DLLs Windows 10 1903+ / Server 2022 itself provides (icu.dll is the system ICU
# Lean links against); anything else LeanCalc.exe or the Tcl/Tk DLLs import
# must ship in the tree (and so must be listed in WINDOWS_DLLS).
WINDOWS_SYSTEM_DLLS = {'kernel32.dll', 'user32.dll', 'gdi32.dll', 'advapi32.dll', 'shell32.dll',
                       'ole32.dll', 'oleaut32.dll', 'comdlg32.dll', 'comctl32.dll', 'imm32.dll',
                       'winspool.drv', 'netapi32.dll', 'userenv.dll', 'ws2_32.dll', 'psapi.dll',
                       'iphlpapi.dll', 'dbghelp.dll', 'crypt32.dll', 'bcrypt.dll', 'ucrtbase.dll',
                       'icu.dll'}


def pe_imports(path):
    """Names of the DLLs a PE image imports (import directory only)."""
    import struct
    data = Path(path).read_bytes()
    pe = struct.unpack_from('<I', data, 0x3C)[0]
    sections = struct.unpack_from('<H', data, pe + 6)[0]
    optional = pe + 24
    size = struct.unpack_from('<H', data, pe + 20)[0]
    magic = struct.unpack_from('<H', data, optional)[0]
    directories = optional + (112 if magic == 0x20B else 96)
    rva = struct.unpack_from('<I', data, directories + 8)[0]
    table = [struct.unpack_from('<IIII', data, pe + 24 + size + 40 * i + 8) for i in range(sections)]

    def offset(address):
        for virtual_size, virtual, raw_size, raw in table:
            if virtual <= address < virtual + max(virtual_size, raw_size):
                return raw + address - virtual
        raise ValueError(f'{path}: RVA {address:#x} outside sections')
    names, entry = [], offset(rva)
    while True:
        fields = struct.unpack_from('<IIIII', data, entry)
        if not any(fields):
            return names
        start = offset(fields[3])
        names.append(data[start:data.index(b'\0', start)].decode('ascii'))
        entry += 20


def deterministic_zip(tree, archive, epoch):
    """Zip `tree` as `<tree name>/...` with sorted entries, one fixed timestamp
    (SOURCE_DATE_EPOCH, UTC, clamped to the zip epoch 1980) and fixed attributes,
    so the same files always give the same bytes."""
    import time
    import zipfile
    stamp = time.gmtime(max(epoch, 315532800))[:6]
    entries = sorted(tree.rglob('*'), key=lambda p: p.relative_to(tree).as_posix())
    if archive.exists():
        archive.unlink()
    with zipfile.ZipFile(archive, 'w') as stream:
        for path in [tree] + entries:
            name = tree.name + '/' + path.relative_to(tree).as_posix() if path != tree else tree.name
            if path.is_dir():
                info = zipfile.ZipInfo(name + '/', stamp)
                info.external_attr = (0o40755 << 16) | 0x10
                info.create_system = 3
                stream.writestr(info, b'')
            else:
                info = zipfile.ZipInfo(name, stamp)
                info.external_attr = (0o100644 << 16) | 0x20
                info.create_system = 3
                info.compress_type = zipfile.ZIP_DEFLATED
                stream.writestr(info, path.read_bytes(), compresslevel=9)


def build_windows(parser, options, toolchain):
    """Windows layout: dist/LeanCalc/{LeanCalc.exe, Tcl/Tk DLLs, lib/, licenses/}.

    Lean's Windows toolchain (clang targeting x86_64-w64-windows-gnu, UCRT)
    compiles and links everything; it ships import libraries but no C library
    headers, so the C sources take the MinGW-w64 headers from --mingw-sysroot (the
    MSYS2 CLANG64 environment that also built Tcl/Tk and the interchange libraries).
    The executable uses the GUI subsystem; Lean's own manifest (UTF-8 active code
    page) is linked in."""
    if not (toolchain / 'bin/lean.exe').exists():
        parser.error('Supply --toolchain with the Lean 4.35.0-rc3 Windows release (bin/lean.exe).')
    sysroot = options.mingw_sysroot
    if sysroot is None or not (sysroot / 'include/windows.h').exists():
        parser.error('Supply --mingw-sysroot with a MinGW-w64 root containing include/windows.h '
                     '(e.g. C:/msys64/clang64).')
    sysroot = sysroot.resolve()
    prefix = options.tk_bundle.resolve()
    for name in WINDOWS_DLLS:
        if not (prefix / 'bin' / name).exists():
            parser.error(f'--tk-bundle must be a Tcl/Tk 9.0.4 MinGW prefix containing bin/{name}.')
    for name in ('libtcl90.dll.a', 'libtcl9tk90.dll.a'):
        if not (prefix / 'lib' / name).exists():
            parser.error(f'Tcl/Tk prefix lacks the import library lib/{name}.')
    for name in ('tcl9.0', 'tk9.0'):
        if not (prefix / 'lib' / name / ('init.tcl' if name == 'tcl9.0' else 'tk.tcl')).exists():
            parser.error(f'Tcl/Tk prefix lacks lib/{name} script library.')
    interchange = interchange_prefix(parser, options, INTERCHANGE_LIBS)
    generated = compile_lean(toolchain / 'bin/lean.exe')
    tree = TREE
    if tree.exists():
        remove_tree(tree)
    resources, licenses = tree / 'lib', tree / 'licenses'
    for folder in (resources, licenses):
        folder.mkdir(parents=True, exist_ok=True)
    for name in WINDOWS_DLLS:
        shutil.copy2(prefix / 'bin' / name, tree / name)
    # Script libraries and the Tcl 9 module path (tcl9/9.0/*.tm); the bridge
    # points TCL_LIBRARY/TK_LIBRARY at lib\tcl9.0 and lib\tk9.0.
    for name in ('tcl9.0', 'tk9.0', 'tcl9'):
        if (prefix / 'lib' / name).exists():
            shutil.copytree(prefix / 'lib' / name, resources / name, symlinks=False)
    shutil.copy2(SOURCE / 'mac_documents.tcl', resources / 'native-startup.tcl')
    # The C sources need the full C library and Win32 headers. leanc's include path
    # holds only a reduced set of compiler headers, so compile them with the same Lean
    # clang but the sysroot's compiler and MinGW-w64 headers, then let leanc compile the
    # generated C and link everything with its usual flags.
    clang_headers = sorted((sysroot / 'lib/clang').glob('*/include'))
    if not clang_headers:
        parser.error('--mingw-sysroot lacks lib/clang/<version>/include (install its clang).')
    # Source and Lean header paths (lean.h's __FILE__) must not depend on where
    # the tree or the toolchain lives; leanc spells its include dir with a
    # lower-case drive letter.
    lean_dir = str(toolchain)
    prefix_map = ['-ffile-prefix-map=' + str(ROOT) + '=.',
                  '-ffile-prefix-map=' + lean_dir + '=lean',
                  '-ffile-prefix-map=' + lean_dir[:1].lower() + lean_dir[1:] + '=lean']
    objects = []
    for name in ('bridge.c', 'interchange.c', 'pdf_portable.c'):
        target = BUILD / (Path(name).stem + '-windows.o')
        run(toolchain / 'bin/clang.exe', '--target=x86_64-w64-windows-gnu', '-O2', *prefix_map,
            '-nostdinc', '-isystem', clang_headers[-1], '-isystem', sysroot / 'include',
            '-DLIBXML_STATIC', '-DLIBARCHIVE_STATIC',
            '-I', toolchain / 'include', '-I', SOURCE / 'vendor/tcl9.0.4',
            '-I', interchange / 'include', '-I', interchange / 'include/libxml2',
            '-c', SOURCE / name, '-o', target)
        objects.append(target)
    # No timestamps or build paths in the image: the same inputs give the same bytes.
    run(toolchain / 'bin/leanc.exe', '-O2', *prefix_map,
        '-o', tree / 'LeanCalc.exe', *generated, *objects,
        *(interchange / name for name in INTERCHANGE_LIBS),
        '-L', prefix / 'lib', '-ltcl90', '-ltcl9tk90', '-lbcrypt',
        '-Wl,--subsystem,windows', '-Wl,--no-insert-timestamp', '-Wl,--build-id=none')
    imports = {tree / name: pe_imports(tree / name) for name in ('LeanCalc.exe',) + WINDOWS_DLLS}
    for image, names in imports.items():
        foreign = [n for n in names if n.lower() not in WINDOWS_SYSTEM_DLLS | set(WINDOWS_DLLS)
                   and not n.lower().startswith('api-ms-win-crt-')]
        print(image.name, 'imports', ', '.join(names))
        if foreign:
            parser.error(f'{image.name} needs DLLs that are not shipped: {", ".join(foreign)}')
    copy_licenses(licenses, toolchain, interchange)
    # The Tcl/Tk DLLs contain MinGW-w64 CRT startup code from the sysroot.
    crt = sysroot / 'share/licenses/crt'
    if crt.is_dir():
        for item in sorted(crt.iterdir()):
            if item.is_file():
                shutil.copy2(item, licenses / ('mingw-w64-' + item.name))
    shutil.copy2(SOURCE / 'README.txt', tree / 'README.txt')
    shutil.copy2(ROOT / 'LeanCalc.pdf', tree / 'LeanCalc.pdf')
    shutil.copy2(proof_record(options.release), tree / 'verification.json')
    native_tests(tree / 'LeanCalc.exe', options.gui_test)
    epoch = int(os.environ.get('SOURCE_DATE_EPOCH', '315532800'))
    deterministic_zip(tree, WINDOWS_ZIP, epoch)
    print('Built:', tree)
    print('Archive:', WINDOWS_ZIP)
    print('Generated C:', BUILD / 'generated/CODE/LeanCalc.c')


if __name__ == '__main__':
    main()
