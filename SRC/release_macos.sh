#!/bin/bash
# LeanCalc release build for macOS on Apple silicon (arm64), from pinned sources.
#
#   bash SRC/release_macos.sh <deps_dir> <out_dir>
#
# Writes <out_dir>/LeanCalc-macos-arm64.zip. Run from any directory; the app sources
# are the tree this script is in. The build is offline and byte for byte reproducible:
# the same commit, sources, Lean toolchain and Xcode Command Line Tools give the same ZIP.
#
# Inputs, and nothing else:
#   - <deps_dir>: the [[source]] archives of veriapps-build.toml, either as
#     <deps_dir>/<name>/<file> (VeriLib layout) or <deps_dir>/<file>. Each sha256 is checked.
#   - The Lean toolchain leanprover/lean4:v4.35.0-rc3: $LEAN_TOOLCHAIN, default
#     ~/.elan/toolchains/leanprover--lean4---v4.35.0-rc3.
#   - Xcode Command Line Tools (clang, ld, make, codesign, python3) in /usr/bin.
#   - SOURCE_DATE_EPOCH: the commit time; taken from git when unset and in a checkout.
#
# Steps: build Tcl/Tk 9.0.4 (Aqua, plain dylibs) and static GMP and libuv for macOS 14,
# check the proofs (regenerating the proof record SRC/verification.json, which the app
# ships in Contents/Resources), build
# dist/LeanCalc.app with build.py --release (native test suite, ad-hoc signature), pack
# the ZIP deterministically and check that the packed app still verifies. libxml2,
# libarchive and zlib are the system libraries of macOS (SDK of the Command Line Tools);
# the prebuilt SRC/vendor/tcltk-9.0.4 runtime and Homebrew are not used.
set -euo pipefail

if [ $# -ne 2 ]; then
    echo "usage: bash SRC/release_macos.sh <deps_dir> <out_dir>" >&2
    exit 2
fi

ROOT=$(cd "$(dirname "$0")/.." && pwd -P)
DEPS=$(cd "$1" && pwd -P)
mkdir -p "$2"
OUT=$(cd "$2" && pwd -P)
TOOLCHAIN=${LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0-rc3}
OUTPUT=LeanCalc-macos-arm64.zip

# Pinned sources: name, file, sha256 (the same entries as veriapps-build.toml).
SOURCES="
tcl   tcl9.0.4-src.tar.gz        d0aed49230bc02a65c1e0229e65f34590a4b037ec40d546f32573b467f7551ea
tk    tk9.0.4-src.tar.gz         d7a146d2917eb8b5cc95276dbf0e3d03c7464d2b19c1675357857c989301dbb4
gmp   gmp-6.3.0.tar.xz           a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898
libuv libuv-v1.53.0-dist.tar.gz  21425fa398be98b51181a1885df31428092d5435c4373a396351e427322e5f1b
"

fail() { echo "release_macos.sh: $*" >&2; exit 1; }
step() { echo; echo "=== $*"; }

[ "$(uname -s)" = Darwin ] || fail "macOS required"
[ "$(uname -m)" = arm64 ] || fail "Apple silicon (arm64) required"
for tool in /usr/bin/clang /usr/bin/make /usr/bin/python3 /usr/bin/codesign /usr/bin/xcrun /usr/bin/install_name_tool /usr/bin/strip /usr/bin/sips /usr/bin/zip /usr/bin/ditto; do
    [ -x "$tool" ] || fail "missing $tool (install the Xcode Command Line Tools)"
done
[ -x "$TOOLCHAIN/bin/lean" ] || fail "Lean toolchain not found at $TOOLCHAIN (set LEAN_TOOLCHAIN)"
"$TOOLCHAIN/bin/lean" --version | grep -q 'version 4.35.0-rc3,' || fail "$TOOLCHAIN is not Lean 4.35.0-rc3"

if [ -z "${SOURCE_DATE_EPOCH:-}" ]; then
    SOURCE_DATE_EPOCH=$(git -C "$ROOT" log -1 --format=%ct 2>/dev/null) ||
        fail "SOURCE_DATE_EPOCH is unset and $ROOT is not a git checkout"
fi
export SOURCE_DATE_EPOCH

# A fixed environment: no locale, timezone or user settings leak into the build.
export TZ=UTC LC_ALL=C LANG=C PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1
export PATH=/usr/bin:/bin:/usr/sbin:/sbin
export MACOSX_DEPLOYMENT_TARGET=14.0
export ZERO_AR_DATE=1  # ar/libtool/ld: no timestamps in archives or debug maps
unset CFLAGS CPPFLAGS LDFLAGS CC CXX TCL_LIBRARY TK_LIBRARY TK_CONSOLE
JOBS=$(sysctl -n hw.ncpu)

WORK=$(mktemp -d "${TMPDIR:-/tmp}/leancalc-release.XXXXXX")
WORK=$(cd "$WORK" && pwd -P)
trap 'rm -rf "$WORK"' EXIT
# Paths that differ between runs never reach the binaries: the build directory is
# mapped to a constant, Tcl/Tk are configured for a constant prefix and installed with
# DESTDIR, and nothing is compiled with debug information.
PREFIX=/opt/leancalc-tcltk
STAGE=$WORK/stage
COMPAT=$WORK/compat
# Tcl/Tk keep their own optimization flags; GMP and libuv get -O2 (CFLAGS replaces theirs).
MAP="-g0 -ffile-prefix-map=$WORK=/build"
mkdir -p "$WORK/src" "$STAGE" "$COMPAT/licenses"

step "Checking pinned sources in $DEPS"
archive_path() {
    if [ -f "$DEPS/$1/$2" ]; then echo "$DEPS/$1/$2"
    elif [ -f "$DEPS/$2" ]; then echo "$DEPS/$2"
    else fail "missing source archive $2 (expected $DEPS/$1/$2)"
    fi
}
echo "$SOURCES" | while read -r name file sha; do
    [ -n "$name" ] || continue
    path=$(archive_path "$name" "$file")
    actual=$(shasum -a 256 "$path" | cut -d' ' -f1)
    [ "$actual" = "$sha" ] || fail "sha256 mismatch for $file: $actual, expected $sha"
    echo "ok  $sha  $file"
    mkdir -p "$WORK/src/$name"
    tar -xf "$path" -C "$WORK/src/$name" --strip-components=1
done

step "Tcl 9.0.4"
rm -rf "$WORK/src/tcl/pkgs/"*   # bundled extensions (sqlite, itcl, thread, ...) are not used
(cd "$WORK/src/tcl/unix" &&
    ./configure --prefix=$PREFIX --enable-shared --disable-zipfs --without-system-libtommath \
        CFLAGS="$MAP" LDFLAGS="-Wl,-S" &&
    make -j"$JOBS" && make install DESTDIR="$STAGE")

step "Tk 9.0.4 (Aqua)"
(cd "$WORK/src/tk/unix" &&
    ./configure --prefix=$PREFIX --enable-shared --disable-zipfs --enable-aqua \
        --with-tcl="$WORK/src/tcl/unix" CFLAGS="$MAP" LDFLAGS="-Wl,-S" &&
    make -j"$JOBS" && make install DESTDIR="$STAGE")

TCLTK=$STAGE$PREFIX
for lib in libtcl9.0.dylib libtcl9tk9.0.dylib; do
    # The app loads both from Contents/Frameworks through its @executable_path rpath.
    install_name_tool -id "@rpath/$lib" "$TCLTK/lib/$lib"
    strip -S "$TCLTK/lib/$lib"
    codesign --force --sign - "$TCLTK/lib/$lib"
done
if otool -L "$TCLTK/lib/libtcl9tk9.0.dylib" | tail -n +2 | grep -q "$PREFIX"; then
    fail "libtcl9tk9.0.dylib still refers to $PREFIX"
fi
rm -rf "$TCLTK/lib/tk9.0/demos"   # widget demos are not shipped in the app

step "GMP 6.3.0 (static)"
(cd "$WORK/src/gmp" &&
    ./configure --build=aarch64-apple-darwin --host=aarch64-apple-darwin \
        --prefix="$WORK/gmp" --enable-static --disable-shared CFLAGS="-O2 $MAP" &&
    make -j"$JOBS" && make install)
cp "$WORK/gmp/lib/libgmp.a" "$COMPAT/"
for name in COPYING COPYING.LESSERv3 COPYINGv2; do cp "$WORK/src/gmp/$name" "$COMPAT/licenses/gmp-$name"; done

step "libuv 1.53.0 (static)"
(cd "$WORK/src/libuv" &&
    ./configure --prefix="$WORK/libuv" --enable-static --disable-shared CFLAGS="-O2 $MAP" &&
    make -j"$JOBS" && make install)
cp "$WORK/libuv/lib/libuv.a" "$COMPAT/"
for name in LICENSE LICENSE-extra; do cp "$WORK/src/libuv/$name" "$COMPAT/licenses/libuv-$name"; done

cd "$ROOT"

step "Proof check (regenerates SRC/verification.json, shipped in the app)"
# The proofs must check. The record they produce is the one shipped; a committed record
# that differs (e.g. made on another machine or before a merge) is reported, not fatal.
cp SRC/verification.json "$WORK/recorded.json"
LEANCALC_LEAN="$TOOLCHAIN/bin/lean" python3 SRC/check_proofs.py
cmp -s "$WORK/recorded.json" SRC/verification.json ||
    echo "note: the regenerated SRC/verification.json differs from the committed one; shipping the regenerated record"

step "LeanCalc.app (native test suite, ad-hoc signature)"
python3 SRC/build.py --toolchain "$TOOLCHAIN" --tcltk-prefix "$TCLTK" --compat-libs "$COMPAT" --release

APP=dist/LeanCalc.app
BINARY=$APP/Contents/MacOS/LeanCalc
if otool -L "$BINARY" | tail -n +2 | grep -v -e '@rpath/libtcl9' -e '^\s*/usr/lib/' -e '^\s*/System/Library/'; then
    fail "LeanCalc links libraries outside the bundle and the OS"
fi
otool -l "$BINARY" | grep -A3 LC_BUILD_VERSION | grep -q 'minos 14.0' || fail "LeanCalc does not target macOS 14.0"

step "Packing $OUTPUT"
python3 SRC/pack_zip.py "$APP" "$OUT/$OUTPUT"
# The packed app must be exactly the built app, still validly signed.
mkdir "$WORK/unpacked"
/usr/bin/ditto -x -k "$OUT/$OUTPUT" "$WORK/unpacked"
diff -r "$APP" "$WORK/unpacked/LeanCalc.app"
codesign --verify --deep --strict "$WORK/unpacked/LeanCalc.app"
if xattr -r "$WORK/unpacked/LeanCalc.app" | grep -q .; then fail "extended attributes in $OUTPUT"; fi
echo
echo "Built: $OUT/$OUTPUT"
shasum -a 256 "$OUT/$OUTPUT"
