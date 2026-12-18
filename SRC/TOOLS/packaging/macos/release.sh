#!/bin/bash
# Offline macOS release. Requires the pinned inputs in veriapps-build.toml.
set -euo pipefail
[ "$#" -eq 2 ] || { echo "usage: $0 DEPS_DIR OUT_DIR" >&2; exit 2; }
ROOT=$(cd "$(dirname "$0")/../../../.." && pwd -P)
DEPS=$(cd "$1" && pwd -P)
mkdir -p "$2"; OUT=$(cd "$2" && pwd -P)
TOOLCHAIN=${LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0-rc3}
[ "$(uname -s)/$(uname -m)" = Darwin/arm64 ] || { echo 'macOS arm64 required' >&2; exit 1; }
: "${SOURCE_DATE_EPOCH:?SOURCE_DATE_EPOCH must be set}"
export TZ=UTC LC_ALL=C LANG=C PYTHONDONTWRITEBYTECODE=1
export PATH="$TOOLCHAIN/bin:/usr/bin:/bin:/usr/sbin:/sbin"
export MACOSX_DEPLOYMENT_TARGET=14.0 ZERO_AR_DATE=1
unset CFLAGS CPPFLAGS LDFLAGS CC CXX LEAN_PATH LEAN_CC CPATH C_INCLUDE_PATH CPLUS_INCLUDE_PATH LIBRARY_PATH
unset DYLD_LIBRARY_PATH DYLD_FALLBACK_LIBRARY_PATH SDKROOT DEVELOPER_DIR ARCHFLAGS MAKEFLAGS MFLAGS
unset PKG_CONFIG_PATH PKG_CONFIG_LIBDIR PKG_CONFIG_SYSROOT_DIR
WORK=$(mktemp -d "${TMPDIR:-/tmp}/leancalc.XXXXXX"); WORK=$(cd "$WORK" && pwd -P)
trap 'status=$?; if [ "$status" -eq 0 ]; then rm -rf "$WORK"; else echo "Failed work directory: $WORK" >&2; fi' EXIT
export LEANCALC_RELEASE_WORK="$WORK"
python3 "$ROOT/SRC/TOOLS/packaging/macos/build.py" "$TOOLCHAIN" "$DEPS" "$WORK"
python3 "$ROOT/SRC/TOOLS/packaging/macos/check_uuid.py" "$WORK/dist/LeanCalc.app"
python3 "$ROOT/SRC/TOOLS/packaging/pack_zip.py" "$WORK/dist/LeanCalc.app" "$OUT/LeanCalc-macos-arm64.zip"
shasum -a 256 "$OUT/LeanCalc-macos-arm64.zip"
