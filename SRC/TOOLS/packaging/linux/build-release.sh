#!/bin/sh
# The proof build is portable; the native application is not yet portable.
set -eu
[ "$#" -eq 3 ] || { echo "usage: $0 LEAN_PREFIX DEPS_DIR OUT_ARCHIVE" >&2; exit 2; }
lean=$1 deps=$2 out=$3
: "${SOURCE_DATE_EPOCH:?SOURCE_DATE_EPOCH must be set}"
export PATH="$lean/bin:/usr/bin:/bin" TZ=UTC LC_ALL=C.UTF-8 PYTHONDONTWRITEBYTECODE=1
unset LEAN_PATH LEAN_CC
root=$(cd "$(dirname "$0")/../../../.." && pwd)
python3 "$root/SRC/TOOLS/packaging/check_build.py"
echo 'BLOCKED: SRC/NATIVE/bridge.c requires mach-o/dyld.h and pthread_main_np; SRC/NATIVE/pdf_bridge.m requires AppKit/CoreGraphics. A Linux native port and its tests must pass before an app can be packed.' >&2
exit 1
