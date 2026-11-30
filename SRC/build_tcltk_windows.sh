#!/usr/bin/env bash
# Build Tcl 9.0.4 and Tk 9.0.4 for Windows x86_64 from the official source
# archives, with the MSYS2 CLANG64 toolchain (clang + lld, UCRT, target
# x86_64-w64-windows-gnu -- the same target and C runtime as Lean's leanc).
# Called by release_windows.ps1; runs offline.
#
#   build_tcltk_windows.sh <tcl9.0.4-src.tar.gz> <tk9.0.4-src.tar.gz> <work dir>
#
# Installs into <work dir>/tcltk (bin/tcl90.dll, bin/tcl9tk90.dll,
# lib/libtcl90.dll.a, lib/libtcl9tk90.dll.a, lib/tcl9.0, lib/tk9.0, lib/tcl9).
# The work directory is part of the build environment: Tcl records its install
# prefix in tcl90.dll (::tcl::pkgconfig), so keep it fixed for identical output.
set -euo pipefail
tcl_archive=$1
tk_archive=$2
work=$3
jobs=${JOBS:-4}

rm -rf "$work/tcl" "$work/tk" "$work/tcltk"
mkdir -p "$work/tcl" "$work/tk"
tar -xzf "$tcl_archive" -C "$work/tcl" --strip-components=1
tar -xzf "$tk_archive" -C "$work/tk" --strip-components=1
# Bundled extensions (sqlite, itcl, thread, ...) are not used; as on Linux.
rm -rf "$work"/tcl/pkgs/*

# No build paths in __FILE__ strings, no link time in the PE headers.
native_work=$(cygpath -m "$work")
export CC="clang -ffile-prefix-map=$native_work=/build"
export RC=windres
link_flags='-Wl,--no-insert-timestamp -Wl,--build-id=none'

cd "$work/tcl/win"
./configure --prefix="$work/tcltk" --enable-64bit --enable-shared --disable-zipfs
# A shared Windows build would copy the prebuilt zlib1.dll and libtommath.dll
# that the source archive carries. Compile zlib and libtommath from their
# sources into tcl90.dll instead (what Tcl's own static build does).
sed -i \
    -e 's/-DTCL_WITH_EXTERNAL_TOMMATH=1/-DTCL_WITH_INTERNAL_ZLIB=1/' \
    -e 's/ \${ZLIB_DLL_FILE} \${TOMMATH_DLL_FILE}//' \
    -e "s/ \$(shell \$(CYGPATH) '\${ZLIB_DIR_NATIVE}\/win64\/libz.dll.a') \$(shell \$(CYGPATH) '\${TOMMATH_DIR_NATIVE}\/win64\/libtommath.dll.a')//" \
    -e 's/^TCL_OBJS = \${GENERIC_OBJS} \${WIN_OBJS} *$/TCL_OBJS = ${GENERIC_OBJS} ${WIN_OBJS} ${ZLIB_OBJS} ${TOMMATH_OBJS}/' \
    Makefile
grep -q 'TCL_WITH_INTERNAL_ZLIB' Makefile
grep -q '^TCL_OBJS = .*ZLIB_OBJS.*TOMMATH_OBJS' Makefile
make -j"$jobs" LDFLAGS_OPTIMIZE="$link_flags"
make install LDFLAGS_OPTIMIZE="$link_flags"

cd "$work/tk/win"
./configure --prefix="$work/tcltk" --enable-64bit --enable-shared --disable-zipfs --with-tcl="$work/tcl/win"
make -j"$jobs" LDFLAGS_OPTIMIZE="$link_flags"
make install LDFLAGS_OPTIMIZE="$link_flags"

for dll in "$work/tcltk/bin/tcl90.dll" "$work/tcltk/bin/tcl9tk90.dll"; do
    if objdump -p "$dll" | grep -qi 'DLL Name: .*\(zlib1\|libtommath\)'; then
        echo "$dll still imports a prebuilt zlib/libtommath DLL" >&2; exit 1
    fi
done
echo "Tcl/Tk 9.0.4 installed in $work/tcltk"
