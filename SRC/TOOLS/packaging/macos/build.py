#!/usr/bin/env python3
"""Build the complete existing macOS native app from the declared offline inputs."""
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import plistlib
import re
import shutil
import subprocess
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[4]
SOURCE = ROOT/'SRC'
sys.path.insert(0, str(SOURCE/'TOOLS'))
from source_layout import CODE_MODULES
from verify_device_policy import verify


def run(args, cwd=None, env=None):
    print('+', ' '.join(map(str,args)), flush=True)
    subprocess.run(list(map(str,args)), cwd=cwd, env=env, check=True)


def main():
    toolchain, deps, work = map(lambda p: Path(p).resolve(), sys.argv[1:])
    prefix = work/'build'
    env = dict(os.environ)
    env.update(CC='/usr/bin/clang', CXX='/usr/bin/clang++',
        CFLAGS=f'-O2 -g0 -ffile-prefix-map={ROOT}=/src -ffile-prefix-map={work}=/build',
        CXXFLAGS=f'-O2 -g0 -ffile-prefix-map={ROOT}=/src -ffile-prefix-map={work}=/build',
        LDFLAGS='', AR='/usr/bin/ar', RANLIB='/usr/bin/ranlib')
    sources = json.loads((ROOT/'SRC/TOOLS/packaging/sources.json').read_text())
    unpacked, supplied = {}, {}
    for item in sources:
        if 'macos-arm64' not in item['platforms']:
            continue
        path = deps/item['name']/item['file']
        if not path.exists():  # VeriLib's builder puts each file directly in DEPS_DIR
            path = deps/item['file']
        if hashlib.sha256(path.read_bytes()).hexdigest() != item['sha256']:
            raise RuntimeError('sha256 mismatch: '+str(path))
        supplied[item['name']] = path
        if item['name'] in ('odf-schema','ods-sampledata','ods-subtotalssamplefile'):
            continue
        dest = work/'sources'/item['name']; dest.mkdir(parents=True)
        # Only verified upstream source archives, never archives from the network.
        with tarfile.open(path) as archive:
            for member in archive.getmembers():
                resolved = (dest/member.name).resolve()
                if dest not in resolved.parents:
                    raise RuntimeError('archive path escapes extraction directory')
                if member.issym() or member.islnk():
                    link = (resolved.parent/member.linkname).resolve() if member.issym() else (dest/member.linkname).resolve()
                    if dest not in link.parents:
                        raise RuntimeError('archive link escapes extraction directory')
            archive.extractall(dest)
        directories = list(dest.iterdir())
        if len(directories) != 1 or not directories[0].is_dir():
            raise RuntimeError('expected one source root: '+item['name'])
        unpacked[item['name']] = directories[0]
    def build(name, options=(), subdir=None, extra=None):
        src = unpacked[name] / subdir if subdir else unpacked[name]
        e = dict(env, **(extra or {}))
        run([src/'configure', '--prefix=/build', *options], cwd=src, env=e)
        if name == 'tcl':
            # LeanCalc uses the Tcl core and its script library, not the bundled
            # SQL/database/thread extension packages. Build/install the core.
            run(['/usr/bin/make','-j2','binaries','libraries'], cwd=src, env=e)
            run(['/usr/bin/make','install-binaries','install-libraries','install-headers',
                 'install-msgs','install-tzdata','DESTDIR='+str(work)], cwd=src, env=e)
            return
        run(['/usr/bin/make','-j2'], cwd=src, env=e)
        run(['/usr/bin/make','install','DESTDIR='+str(work)], cwd=src, env=e)
    build('pkgconf', ['--disable-shared','--enable-static','--with-pkg-config-dir=/build/lib/pkgconfig'])
    build('gmp', ['--disable-shared','--enable-static','--disable-assembly'])
    build('libuv', ['--disable-shared','--enable-static'])
    build('zlib', ['--static'])
    common = {'CPPFLAGS':'-I'+str(prefix/'include'), 'LDFLAGS':'-L'+str(prefix/'lib'),
              'PKG_CONFIG':str(prefix/'bin/pkgconf'), 'PKG_CONFIG_LIBDIR':str(prefix/'lib/pkgconfig'), 'PKG_CONFIG_SYSROOT_DIR':str(work)}
    build('libxml2', ['--disable-shared','--enable-static','--without-python','--with-iconv','--without-icu','--without-lzma','--without-zlib'], extra=common)
    build('libarchive', ['--disable-shared','--enable-static','--disable-bsdtar','--disable-bsdcpio','--disable-bsdcat','--disable-bsdunzip',
        '--without-bz2lib','--without-lzma','--without-zstd','--without-lz4','--without-lzo2','--without-openssl','--without-nettle',
        '--without-mbedtls','--without-expat','--without-xml2','--with-iconv','--without-libb2'], extra=common)
    build('tcl', ['--enable-shared','--disable-framework','--disable-zipfs'], subdir='unix', extra=common)
    build('tk', ['--enable-shared','--disable-framework','--disable-zipfs','--enable-aqua','--with-tcl='+str(unpacked['tcl']/'unix')], subdir='unix', extra=common)
    run([sys.executable, ROOT/'SRC/TOOLS/packaging/check_build.py'])
    project = ROOT  # the Lake project is the repository root
    # Use Lake's C output, whose package-qualified symbols agree with its oleans.
    generated = project/'.lake/build/ir/CODE'
    app = work/'dist/LeanCalc.app'
    contents = app/'Contents'
    binaries, libraries, resources = (contents/n for n in ('MacOS','Frameworks','Resources'))
    for folder in (binaries,libraries,resources): folder.mkdir(parents=True)
    for name in ('libtcl9.0.dylib','libtcl9tk9.0.dylib'):
        shutil.copyfile(prefix/'lib'/name, libraries/name)
        run(['/usr/bin/install_name_tool','-id','@rpath/'+name,libraries/name])
    run(['/usr/bin/install_name_tool','-change','/build/lib/libtcl9.0.dylib','@rpath/libtcl9.0.dylib',libraries/'libtcl9tk9.0.dylib'])
    for name in ('tcl9.0','tk9.0','tcl9'):
        if (prefix/'lib'/name).exists(): shutil.copytree(prefix/'lib'/name, resources/name)
    shutil.copyfile(SOURCE/'NATIVE/mac_documents.tcl', resources/'native-startup.tcl')
    binary = binaries/'LeanCalc'
    native_env = dict(env, LEAN_CC='/usr/bin/clang')
    sdk = subprocess.check_output(['/usr/bin/xcrun','--show-sdk-path'],text=True).strip()
    run([toolchain/'bin/leanc','-O2','-g0',f'-ffile-prefix-map={ROOT}=/src',f'-ffile-prefix-map={work}=/build',
         '-isysroot',sdk,'-I',prefix/'include','-I',prefix/'include/libxml2','-o',binary,
         *[generated/(m.split('.')[-1]+'.c') for m in CODE_MODULES],
         SOURCE/'NATIVE/bridge.c', SOURCE/'NATIVE/interchange.c', SOURCE/'NATIVE/pdf_bridge.m',
         '-framework','AppKit','-framework','CoreGraphics','-framework','Security',
         '-L',prefix/'lib','-L',toolchain/'lib','-lxml2','-larchive','-lz','-liconv',
         '-L',libraries,'-ltcl9.0','-ltcl9tk9.0','-Wl,-rpath,@executable_path/../Frameworks'], env=native_env)
    for name in ('libtcl9.0.dylib','libtcl9tk9.0.dylib'):
        run(['/usr/bin/install_name_tool','-change','/build/lib/'+name,'@rpath/'+name,binary])
    # Reuse source-controlled bundle metadata, not a developer's built app.
    tree = ast.parse((SOURCE/'TOOLS/build.py').read_text())
    info_node = next(n.value for n in ast.walk(tree) if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='info' for t in n.targets))
    info = ast.literal_eval(info_node)
    # The icon is the committed SRC/assets/LeanCalc.icns (python3 SRC/TOOLS/build_icon.py makes it
    # from SRC/assets/LeanCalc.png, the Linux icon), so no icon tool runs here.
    shutil.copyfile(SOURCE/'assets/LeanCalc.icns', resources/'LeanCalc.icns')
    (contents/'Info.plist').write_bytes(plistlib.dumps(info,sort_keys=True))
    shutil.copyfile(ROOT/'LICENSE', resources/'LICENSE')
    shutil.copyfile(SOURCE/'DOC/README-app.md', resources/'README.md')
    licenses = resources/'Licenses'; licenses.mkdir()
    for name in ('LICENSE','LICENSES'): shutil.copyfile(toolchain/name,licenses/('Lean-'+name))
    for name, src in unpacked.items():
        for path in sorted(src.iterdir()):
            if path.is_file() and (path.name.startswith(('COPYING','LICENSE')) or path.name=='license.terms'):
                shutil.copyfile(path,licenses/(name+'-'+path.name))
    # Remove symbol/debug paths before signing; the signatures are deterministic ad hoc.
    run(['/usr/bin/strip','-S',binary])
    for path in libraries.glob('*.dylib'):
        run(['/usr/bin/strip','-S',path])
        run(['/usr/bin/codesign','--force','--sign','-','--timestamp=none',path])
    policy = json.loads(subprocess.check_output([binary,'--device-policy'],text=True))
    entitlements = work/'entitlements.plist'
    entitlements.write_bytes(plistlib.dumps({k:True for k in policy['entitlements']}))
    run(['/usr/bin/codesign','--force','--deep','--sign','-','--timestamp=none','--options','runtime','--entitlements',entitlements,app])
    for path in [binary,*libraries.glob('*.dylib')]:
        linked = subprocess.check_output(['/usr/bin/otool','-L',path],text=True)
        for line in linked.splitlines()[1:]:
            dep = line.strip().split(' (')[0]
            if not dep.startswith(('@rpath/','/usr/lib/','/System/Library/')):
                raise RuntimeError('nonportable library dependency: '+dep)
        commands = subprocess.check_output(['/usr/bin/otool','-l',path],text=True)
        if not re.search(r'cmd LC_BUILD_VERSION\s.*?minos 14\.0\s',commands,re.S):
            raise RuntimeError('binary does not target macOS 14.0: '+str(path))
        data = path.read_bytes()
        if str(work).encode() in data or str(ROOT).encode() in data or work.name.encode() in data:
            raise RuntimeError('absolute build path in binary: '+str(path))
    verify(app)
    # Run existing checks against this staged executable in an isolated test tree.
    tests = work/'tests'; tests.mkdir()
    shutil.copytree(SOURCE, tests/'SRC', ignore=shutil.ignore_patterns('LEAN','vendor','__pycache__','*.log'))
    (tests/'dist').mkdir(); (tests/'dist/LeanCalc.app').symlink_to(app, target_is_directory=True)
    (tests/'tmp').mkdir()
    (tests/'SRC/vendor/odf1.3').mkdir(parents=True)
    shutil.copyfile(supplied['odf-schema'],tests/'SRC/vendor/odf1.3/schema.rng')
    for n in ('ods-sampledata','ods-subtotalssamplefile'):
        shutil.copyfile(supplied[n],tests/'SRC/fixtures/ods'/supplied[n].name)
    tclsh = next((prefix/'bin').glob('tclsh*'))
    run(['/usr/bin/install_name_tool','-change','/build/lib/libtcl9.0.dylib',
         '@executable_path/../lib/libtcl9.0.dylib',tclsh])
    run(['/usr/bin/codesign','--force','--sign','-',tclsh])
    run([sys.executable,ROOT/'SRC/TOOLS/packaging/run_tests.py',binary,tests,prefix/'bin'])
    print('macOS build, proof audit, signing restrictions and app tests passed')

if __name__ == '__main__': main()
