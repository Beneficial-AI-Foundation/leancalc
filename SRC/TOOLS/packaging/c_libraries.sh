#!/bin/sh
# Static zlib, libxml2 and libarchive for LeanCalc's XLSX/ODS reader and writer on Linux and
# Windows (macos/build.py builds its own copies).
#
#   sh SRC/TOOLS/packaging/c_libraries.sh <deps_dir> <work_dir> <prefix>
#
# <deps_dir> holds the pinned source archives of veriapps-build.toml, as <deps_dir>/<name>/<file>
# (VeriLib layout) or <deps_dir>/<file>; each sha256 is checked. Everything is unpacked and built
# in <work_dir>; <prefix> receives lib/libz.a, lib/libxml2.a, lib/libarchive.a, include/ and
# licenses/ (the license texts the app ships), and bin/xmllint for the test suite. Offline; CC/CFLAGS from the environment are used
# (Windows: clang from MSYS2 CLANG64). Only what LeanCalc needs is enabled: ZIP with deflate,
# and a non-validating XML parser without network, catalogs, iconv or threads.
set -eu

if [ $# -ne 3 ]; then
    echo "usage: sh SRC/TOOLS/packaging/c_libraries.sh <deps_dir> <work_dir> <prefix>" >&2
    exit 2
fi
DEPS=$1
WORK=$2
PREFIX=$3

SOURCES="
zlib       zlib-1.4.tar.gz            02dd159783677a749c04adbdd02b55b8a2bcc7e054f51b76b549199a916ad584
libxml2    libxml2-2.15.4.tar.xz      98087fd181d9070724f3fbc65c7377db03038eb92bd882374daff44940138821
libarchive libarchive-3.8.11.tar.xz   a3dc0872b1b39da34dc18ef1b944f0f11ffd37425d70ae04be679279f1cf43d2
"

fail() { echo "c_libraries.sh: $*" >&2; exit 1; }
sha256() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1
    else shasum -a 256 "$1" | cut -d' ' -f1
    fi
}
JOBS=${JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)}
: "${CC:=cc}"
# No debug information; build paths never reach the objects (assert messages use __FILE__).
CFLAGS="${CFLAGS:-} -O2 -g0 -ffile-prefix-map=$WORK=/interchange"
export CC CFLAGS
mkdir -p "$WORK" "$PREFIX/licenses"
# libxml2's configure insists on a pkg-config, but with every optional package disabled
# (python, readline, zlib, icu, ...) it never asks it for one. This stub answers the version
# probe only, so no pkg-config of the build machine can add a dependency.
cat > "$WORK/pkg-config-stub" <<'STUB'
#!/bin/sh
case "$1" in --atleast-pkgconfig-version) exit 0 ;; --version) echo 0.29.2; exit 0 ;; esac
exit 1
STUB
chmod +x "$WORK/pkg-config-stub"
PKG_CONFIG="$WORK/pkg-config-stub"
export PKG_CONFIG

echo "$SOURCES" | while read -r name file sha; do
    [ -n "$name" ] || continue
    if [ -f "$DEPS/$name/$file" ]; then path="$DEPS/$name/$file"
    elif [ -f "$DEPS/$file" ]; then path="$DEPS/$file"
    else fail "missing source archive $file (expected $DEPS/$name/$file)"
    fi
    actual=$(sha256 "$path")
    [ "$actual" = "$sha" ] || fail "sha256 mismatch for $file: $actual, expected $sha"
    echo "ok  $sha  $file"
    rm -rf "$WORK/$name"
    mkdir -p "$WORK/$name"
    case "$file" in
        *.xz) xz -dc "$path" | tar -xf - -C "$WORK/$name" ;;
        *) gzip -dc "$path" | tar -xf - -C "$WORK/$name" ;;
    esac
    # one top-level directory per archive
    inner=$(ls "$WORK/$name")
    mv "$WORK/$name/$inner" "$WORK/$name.src"
    rmdir "$WORK/$name"
    mv "$WORK/$name.src" "$WORK/$name"
done

echo "=== zlib 1.4 (static)"
(cd "$WORK/zlib" && ./configure --static --prefix="$PREFIX" && make -j"$JOBS" libz.a)
mkdir -p "$PREFIX/lib" "$PREFIX/include"
cp "$WORK/zlib/libz.a" "$PREFIX/lib/"
cp "$WORK/zlib/zlib.h" "$WORK/zlib/zconf.h" "$PREFIX/include/"
[ -f "$PREFIX/lib/libz.a" ] && [ -f "$PREFIX/include/zlib.h" ] || fail "zlib did not install"
cp "$WORK/zlib/LICENSE" "$PREFIX/licenses/zlib-LICENSE"

echo "=== libxml2 2.15.4 (static)"
(cd "$WORK/libxml2" &&
    ./configure --prefix="$PREFIX" --disable-shared --enable-static --disable-dependency-tracking \
        --without-python --without-iconv --without-icu --without-zlib --without-http --without-modules \
        --without-threads --without-catalog --without-debug --without-readline --without-history \
        --without-docs --without-xinclude --without-schematron &&
    make -j"$JOBS" && make install)
[ -f "$PREFIX/lib/libxml2.a" ] && [ -f "$PREFIX/include/libxml2/libxml/parser.h" ] || fail "libxml2 did not install"
cp "$WORK/libxml2/Copyright" "$PREFIX/licenses/libxml2-Copyright"

echo "=== libarchive 3.8.11 (static, ZIP with zlib only)"
(cd "$WORK/libarchive" &&
    ./configure --prefix="$PREFIX" --disable-shared --enable-static --disable-dependency-tracking \
        --disable-bsdtar --disable-bsdcat --disable-bsdcpio --disable-bsdunzip --disable-acl --disable-xattr \
        --without-bz2lib --without-libb2 --without-iconv --without-lz4 --without-zstd --without-lzma \
        --without-cng --without-openssl --without-xml2 --without-expat --without-mbedtls --without-nettle \
        --with-zlib CPPFLAGS="-I$PREFIX/include" LDFLAGS="-L$PREFIX/lib" &&
    make -j"$JOBS" && make install)
[ -f "$PREFIX/lib/libarchive.a" ] && [ -f "$PREFIX/include/archive.h" ] || fail "libarchive did not install"
cp "$WORK/libarchive/COPYING" "$PREFIX/licenses/libarchive-COPYING"
echo "Installed static zlib, libxml2 and libarchive in $PREFIX"
