#!/usr/bin/env python3
"""Compile Lean -> C -> native macOS app; Python is only a build tool."""
import argparse
import json
import os
from pathlib import Path
import plistlib
import shutil
import subprocess
import sys
from build_icon import build_icon
from source_layout import LEAN_SOURCE, CODE_MODULES, module_path, check_layers
import hashlib

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'SRC'
BUILD = ROOT / '.lean-calc-build'
APP = ROOT / 'dist/LeanCalc.app'
VERSION = 'leanprover--lean4---v4.35.0-rc3'


def run(*args):
    print('+', ' '.join(map(str, args)), flush=True)
    subprocess.run(list(map(str, args)), cwd=ROOT, check=True)


def main():
    # The engine must have no way round its tools; refuse to build otherwise.
    subprocess.run([sys.executable, str(Path(__file__).with_name('check_engine.py'))], check=True)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--toolchain', type=Path, default=Path.home() / '.elan/toolchains' / VERSION)
    parser.add_argument('--tk-bundle', type=Path, default=SOURCE / 'vendor/tcltk-9.0.4')
    parser.add_argument('--gui-test', action='store_true')
    options = parser.parse_args()
    toolchain = options.toolchain.resolve()
    runtime = options.tk_bundle.resolve()
    if not (toolchain / 'bin/lean').exists():
        parser.error('Install Lean 4.35.0-rc3 or supply --toolchain.')
    if not (runtime / 'libtcl9.0.dylib').exists():
        parser.error('Supply --tk-bundle with Tcl/Tk 9.0.4 libraries and _tcl_data/_tk_data.')
    BUILD.mkdir(exist_ok=True)
    check_layers()
    generated = BUILD / 'generated/CODE'
    generated.mkdir(parents=True, exist_ok=True)
    compiled = BUILD / 'code-modules'
    (compiled / 'CODE').mkdir(parents=True, exist_ok=True)
    os.environ['LEAN_PATH'] = str(compiled)
    # Keep the Tcl source and its compiled Lean literal synchronized.
    ui_source = LEAN_SOURCE / 'CODE/View.lean'
    ui_text = ui_source.read_text()
    lines = ui_text.splitlines()
    literal = 'def objectUIScript : String := ' + json.dumps((SOURCE / 'NATIVE/objects.tcl').read_text(), ensure_ascii=False)
    lines = [literal if line.startswith('def objectUIScript : String := ') else line for line in lines]
    updated_ui = '\n'.join(lines) + '\n'
    if updated_ui != ui_text:
        ui_source.write_text(updated_ui)
    for file, definition, script in [('View.lean','gridLayoutScript','grid_layout.tcl'), ('View.lean','shortcutsScript','shortcuts.tcl'), ('View.lean','formattingScript','formatting.tcl'), ('Converters.lean','numbersScript','convert_numbers.applescript')]:
        path = LEAN_SOURCE / 'CODE' / file
        text = path.read_text()
        literal = 'def ' + definition + ' : String := ' + json.dumps((SOURCE / 'NATIVE' / script).read_text(), ensure_ascii=False)
        updated = '\n'.join(literal if line.startswith('def ' + definition + ' : String := ') else line for line in text.splitlines()) + '\n'
        if updated != text: path.write_text(updated)
    for module in CODE_MODULES:
        run(toolchain / 'bin/lean', '-R', LEAN_SOURCE, '-o', compiled / module_path(module, '.olean'),
            '-c', generated / (module.split('.')[-1] + '.c'), LEAN_SOURCE / module_path(module))
    # Only replace our own build artifact after successful Lean compilation.
    if APP.exists():
        shutil.rmtree(APP)
    contents = APP / 'Contents'
    binaries = contents / 'MacOS'
    libraries = contents / 'Frameworks'
    resources = contents / 'Resources'
    for folder in (binaries, libraries, resources):
        folder.mkdir(parents=True, exist_ok=True)
    for name in ('libtcl9.0.dylib', 'libtcl9tk9.0.dylib'):
        shutil.copy2(runtime / name, libraries / name)
    for src, dst in (('_tcl_data', 'tcl9.0'), ('_tk_data', 'tk9.0'), ('tcl9', 'tcl9')):
        shutil.copytree(runtime / src, resources / dst, symlinks=False)
    shutil.copy2(SOURCE / 'NATIVE/mac_documents.tcl', resources / 'native-startup.tcl')
    os.environ['LEAN_CC'] = '/usr/bin/clang'
    os.environ['MACOSX_DEPLOYMENT_TARGET'] = '14.0'
    # Use macOS 14-compatible static GMP/libuv; the toolchain copies target macOS 15.
    compat = BUILD / 'compat-libs'
    compat.mkdir(exist_ok=True)
    for name in ('libgmp.a', 'libuv.a'):
        dependency = Path('/opt/homebrew/lib') / name
        if not dependency.exists():
            parser.error('Install Homebrew gmp and libuv (static libraries required).')
        if (compat / name).exists():
            (compat / name).unlink()
        shutil.copy2(dependency, compat / name)
    sdk = subprocess.check_output(['/usr/bin/xcrun', '--show-sdk-path'], text=True).strip()
    run(toolchain / 'bin/leanc', '-O2', '-isysroot', sdk, '-I', SOURCE / 'vendor/tcl9.0.4', '-o', binaries / 'LeanCalc',
        *(generated / (module.split('.')[-1] + '.c') for module in CODE_MODULES), SOURCE / 'NATIVE/bridge.c', SOURCE / 'NATIVE/interchange.c', SOURCE / 'NATIVE/pdf_bridge.m', '-framework', 'AppKit', '-framework', 'CoreGraphics', '-I', Path(sdk) / 'usr/include/libxml2', '-I', SOURCE / 'vendor/libarchive', '-lxml2', '-larchive.2', '-lz', '-L', compat, '-L', toolchain / 'lib', '-L', libraries, '-ltcl9.0', '-ltcl9tk9.0',
        '-Wl,-rpath,@executable_path/../Frameworks')
    runtime_sources = [LEAN_SOURCE / module_path(module) for module in CODE_MODULES]
    runtime_sources += [SOURCE / 'NATIVE' / name for name in ('bridge.c', 'interchange.c', 'pdf_bridge.m',
        'objects.tcl', 'shortcuts.tcl', 'formatting.tcl', 'mac_documents.tcl', 'convert_numbers.applescript')]
    manifest = {'release': '0.6.2', 'build': 14, 'lean_modules': list(CODE_MODULES),
                'sources': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                            for p in runtime_sources}}
    (SOURCE / 'release-sources.json').write_text(json.dumps(manifest, indent=2) + '\n')
    build_icon(resources / 'LeanCalc.icns')
    info = {
        'CFBundleExecutable': 'LeanCalc', 'CFBundleName': 'LeanCalc',
        'CFBundleDisplayName': 'LeanCalc', 'CFBundleIdentifier': 'org.baif.leancalc',
        'CFBundleInfoDictionaryVersion': '6.0',
        'CFBundlePackageType': 'APPL', 'CFBundleShortVersionString': '0.6.2', 'CFBundleVersion': '14',
        'CFBundleIconFile': 'LeanCalc.icns', 'LSMinimumSystemVersion': '14.0',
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
    shutil.copy2(toolchain / 'LICENSE', licenses / 'Lean-LICENSE')
    shutil.copy2(toolchain / 'LICENSES', licenses / 'Lean-dependencies.txt')
    for package, names in [('gmp', ['COPYING', 'COPYING.LESSERv3']), ('libuv', ['LICENSE', 'LICENSE-extra'])]:
        package_root = (Path('/opt/homebrew/opt') / package).resolve()
        for name in names:
            shutil.copy2(package_root / name, licenses / (package + '-' + name))
    for name in ('Tcl-license.terms', 'Tk-license.terms', 'Libarchive-COPYING'):
        shutil.copy2(SOURCE / 'vendor' / name, licenses / name)
    # Sign before tests: exercise the same restrictions that the packaged app uses.
    policy = json.loads(subprocess.check_output([str(binaries / 'LeanCalc'), '--device-policy'], text=True))
    from verify_device_policy import validate, CS_RUNTIME
    entitlements = {key: True for key in policy['entitlements']}
    validate(policy, entitlements, CS_RUNTIME, info)
    entitlement_path = BUILD / 'device-entitlements.plist'
    entitlement_path.write_bytes(plistlib.dumps(entitlements))
    for library in libraries.glob('*.dylib'):
        run('/usr/bin/codesign', '--force', '--sign', '-', library)
    def sign_app():
        run('/usr/bin/codesign', '--force', '--sign', '-', '--options', 'runtime',
            '--entitlements', entitlement_path, APP)
    sign_app()
    run(sys.executable, SOURCE / 'TOOLS/verify_device_policy.py')
    run(sys.executable, SOURCE / 'TOOLS/verify_bundle.py')
    run(binaries / 'LeanCalc', '--self-test')
    if options.gui_test:
        run(binaries / 'LeanCalc', '--gui-self-test')
    run(sys.executable, SOURCE / 'TOOLS/build_document.py')
    # The app carries the user guide only; the development notes stay in the repository.
    (resources / 'LeanCalc.pdf').unlink(missing_ok=True)
    shutil.copy2(ROOT / 'tmp/pdfs/leancalc-guide/LeanCalcGuide.pdf', resources / 'LeanCalc-UserGuide.pdf')
    sign_app()
    run(sys.executable, SOURCE / 'TOOLS/verify_device_policy.py')
    zip_path = ROOT / 'dist/LeanCalc-AppleSilicon.zip'
    if zip_path.exists():
        zip_path.unlink()
    run('/usr/bin/ditto', '-c', '-k', '--sequesterRsrc', '--keepParent', APP, zip_path)
    diagnostic = ROOT / 'dist/Diagnose LeanCalc.command'
    shutil.copy2(SOURCE / 'NATIVE/Diagnose LeanCalc.command', diagnostic)
    diagnostic.chmod(0o755)
    print('Diagnostic launcher:', diagnostic)
    print('Built:', APP)
    print('Generated C:', generated / 'LeanCalc.c')

if __name__ == '__main__':
    main()
