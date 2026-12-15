#!/bin/sh
# Offline Linux x86_64 release from the pinned inputs in veriapps-build.toml.
#
#   sh build-release.sh LEAN_PREFIX DEPS_DIR OUT_ARCHIVE
#
# Needs Debian 12 with gcc, make, python3, libx11-dev, libxft-dev and xz-utils. Builds
# Tcl/Tk 9.0.4 and static zlib, libxml2 and libarchive, checks the proofs, compiles the app,
# runs its tests and packs LeanCalc/ as a tar.gz. Everything is built in LEANCALC_WORK
# (default /build/leancalc, which is wiped). Tcl records its install directory, so use the
# same work directory to reproduce an archive byte for byte.
set -eu
[ "$#" -eq 3 ] || { echo "usage: $0 LEAN_PREFIX DEPS_DIR OUT_ARCHIVE" >&2; exit 2; }
[ "$(uname -s)/$(uname -m)" = Linux/x86_64 ] || { echo 'Linux x86_64 required' >&2; exit 1; }
: "${SOURCE_DATE_EPOCH:?SOURCE_DATE_EPOCH must be set}"
lean=$(cd "$1" && pwd -P) deps=$(cd "$2" && pwd -P)
mkdir -p "$(dirname "$3")"
out=$(cd "$(dirname "$3")" && pwd -P)/$(basename "$3")
root=$(cd "$(dirname "$0")/../../../.." && pwd -P)
packaging=$root/SRC/TOOLS/packaging
work=${LEANCALC_WORK:-/build/leancalc}
[ "$(basename "$work")" = leancalc ] || { echo 'LEANCALC_WORK must end in /leancalc: it is wiped' >&2; exit 2; }
jobs=${JOBS:-$(getconf _NPROCESSORS_ONLN)}
export PATH="$lean/bin:/usr/bin:/bin" TZ=UTC LC_ALL=C.UTF-8 PYTHONDONTWRITEBYTECODE=1
unset LEAN_PATH LEAN_CC CC CFLAGS CPPFLAGS LDFLAGS LD_LIBRARY_PATH LIBRARY_PATH CPATH C_INCLUDE_PATH TCL_LIBRARY TK_LIBRARY
umask 022
rm -rf "$work"; mkdir -p "$work/tcl" "$work/tk"

source_file() { # name file sha256 -> path, after checking the hash
    path=$deps/$1/$2; [ -f "$path" ] || path=$deps/$2
    [ -f "$path" ] || { echo "missing source archive $2" >&2; exit 1; }
    echo "$3  $path" | sha256sum -c --quiet - >&2 || exit 1
    echo "$path"
}
tcl=$(source_file tcl tcl9.0.4-src.tar.gz d0aed49230bc02a65c1e0229e65f34590a4b037ec40d546f32573b467f7551ea)
tk=$(source_file tk tk9.0.4-src.tar.gz d7a146d2917eb8b5cc95276dbf0e3d03c7464d2b19c1675357857c989301dbb4)
tar -xzf "$tcl" -C "$work/tcl" --strip-components=1
tar -xzf "$tk" -C "$work/tk" --strip-components=1
rm -rf "$work"/tcl/pkgs/*    # bundled database and thread extensions, not used
# LD_SEARCH_FLAGS: the shipped libraries must not look for others in this build directory.
(cd "$work/tcl/unix" && ./configure --prefix="$work/tcltk" --disable-zipfs --without-system-libtommath && make -j"$jobs" LD_SEARCH_FLAGS= && make install LD_SEARCH_FLAGS=)
(cd "$work/tk/unix" && ./configure --prefix="$work/tcltk" --with-tcl="$work/tcltk/lib" --disable-zipfs --enable-xft && make -j"$jobs" LD_SEARCH_FLAGS= && make install LD_SEARCH_FLAGS=)
JOBS=$jobs sh "$packaging/c_libraries.sh" "$deps" "$work/c-sources" "$work/c-libraries"

python3 "$packaging/build_desktop.py" linux "$lean" "$deps" "$work"

# The same bytes on every run: sorted names, the commit's time, owner 0, no gzip timestamp.
tar -C "$work/dist" --sort=name --mtime="@$SOURCE_DATE_EPOCH" --owner=0 --group=0 --numeric-owner \
    --mode=a+rX,u+w,go-w --format=gnu -cf "$work/LeanCalc.tar" LeanCalc
gzip -n -9 < "$work/LeanCalc.tar" > "$out"
sha256sum "$out"
