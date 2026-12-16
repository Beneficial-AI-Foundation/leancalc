LeanCalc
========

A standalone Apple-silicon macOS spreadsheet, with application and calculation
logic written in Lean, compiled to C, and linked to Tcl/Tk. Current application:
0.6.2, build 14. macOS 14 or later. The orange column-chart logo is the selected
project icon.

Download the Mac app
--------------------
The standalone app ZIP and checksum are in the RELEASES/ folder in GitHub's Code tab:
https://github.com/metegmark/leancalc/tree/main/RELEASES

Open LeanCalc-AppleSilicon.zip, click "Download raw file", unzip it, and move
LeanCalc.app into Applications. Apple silicon; macOS 14 or later.

Features
--------
- Up to 32 named sheets, each with 100-1,000 rows and columns A-Z.
- Sparse working storage, dependency tracking and cached display results.
- Exact rational arithmetic and 81 supported function names, including math,
  conditional aggregates, exact-match lookups, text and date functions.
- Formula range picking, mixed/absolute/cross-sheet references, rectangular
  copy/cut/paste/fill, structural edits, and workbook-wide undo/redo.
- CSV import/export, native .lcalc persistence (versions 1-4), and a declared,
  limited ODS/OpenFormula subset with explicit unsupported-feature diagnostics.
- Fonts, emphasis/color toolbar and Cmd-B/I/U; direct PDF export, find/sort/filter, named ranges, validation,
  conditional formatting, charts, embedded PNGs, pivot tables and declarative
  custom-function packs.
- Unified Open/Save and Finder/Dock routing for .lcalc/.xlsx/.numbers/.ods/.csv/
  .tsv/.txt/.xls. CSV detects and remembers comma/semicolon. Save overwrites the
  opened path, with conflict checks and a warning for foreign XLSX/Numbers files.
- XLSX multi-sheet values/formulas/styles reader/writer; TSV export; Numbers
  read/write and legacy XLS input through installed /Applications/Numbers.app.
  Numbers requires Automation access. Its live conversion is not validated here:
  LaunchServices -10822 prevents launching Numbers in this restricted session.
  Old directory-package Numbers files require conversion in Numbers first.

Releases for macOS, Linux and Windows (VeriLib)
-----------------------------------------------
Release downloads are built, certified and signed by VeriLib from a tagged
commit (.github/workflows/verilib-release.yml), following veriapps-build.toml:

  macOS arm64    LeanCalc-macos-arm64.zip       SRC/release_macos.sh
  Linux x86_64   LeanCalc-linux-x86_64.tar.gz   Debian 12 recipe in veriapps-build.toml (X11/XWayland)
  Windows x86_64 LeanCalc-windows-x86_64.zip    SRC/release_windows.ps1 (MSYS2 CLANG64, offline)

Every input is a pinned source archive (Tcl/Tk 9.0.4; GMP 6.3.0 and libuv 1.53.0
on macOS; zlib 1.4, libxml2 2.15.4 and libarchive 3.8.11 on Linux and Windows);
the release builds use neither Homebrew nor SRC/vendor/tcltk-9.0.4. Each build
re-checks the proofs, regenerates the proof record SRC/verification.json and
ships it inside the app (next to LeanCalc.pdf), runs the headless native test
suite (560 checks), and is run twice: both outputs must be identical. The certificate covers the Lake project in SRC/LEAN.
On Linux and Windows, Numbers/legacy XLS conversion is unavailable (it needs
Apple Numbers) and PDF export uses the standard PDF fonts (Latin-1 text).
Linux needs X11 or XWayland with libX11, libXft and fontconfig.

Build from this checkout
------------------------
Prerequisites: Apple Command Line Tools, Lean 4.35.0-rc3, Python 3.9 or later,
Homebrew GMP and libuv (static libraries), and LaTeX/latexmk. Tcl/Tk 9.0.4 runtime
libraries and resources are included under SRC/vendor/tcltk-9.0.4. The build expects
Apple-silicon Homebrew libraries under /opt/homebrew/lib.

Install GMP, libuv and LaTeX (BasicTeX plus the packages the manual uses), then
open a new terminal so latexmk is on the PATH:

  brew install gmp libuv
  brew install --cask basictex
  sudo tlmgr update --self
  sudo tlmgr install latexmk lastpage enumitem fancyhdr booktabs microtype \
    psnfss mathpazo fpl palatino

Homebrew's static GMP and libuv only run on the macOS version they were built for
(currently 15 and 26). To keep macOS 14 support, build both for macOS 14 once
(needs cmake; the build then uses them automatically):

  python3 SRC/build_compat_libs.py

Without them, the build warns and marks the app with the newer minimum macOS.

Then build:

  python3 SRC/build.py

LaTeX is only needed for the PDF manual. Without it, run every test and keep the
existing LeanCalc.pdf:

  python3 SRC/build.py --skip-manual

The default Lean toolchain location is:
  ~/.elan/toolchains/leanprover--lean4---v4.35.0-rc3

Override dependencies when needed:
  python3 SRC/build.py --toolchain /path/to/toolchain --tk-bundle /path/to/runtime

Build outputs:
  dist/LeanCalc.app
  dist/LeanCalc-AppleSilicon.zip
  dist/Diagnose LeanCalc.command

Save work and quit a running copy before rebuilding its app bundle. The supplied
app needs none of the development tools to run. The builder runs automated tests,
compiles the manual, signs the app locally, verifies it, and packages the ZIP.
Generated apps and build files are intentionally excluded from Git.

Tests and documentation
-----------------------
The current local build passes 629 named automated checks, including 17
file-opening checks and 49 file-format/formatting checks and 15 checked-persistence checks. For a standalone recheck and PDF build:

  python3 SRC/build_document.py

Desktop checks (require an interactive macOS session):
  dist/LeanCalc.app/Contents/MacOS/LeanCalc --gui-self-test
  dist/LeanCalc.app/Contents/MacOS/LeanCalc --gui-render-benchmark

Read LeanCalc.pdf for the complete feature scope, formula semantics, test
catalogue, and five-phase roadmap. SRC/phase-completion.txt records the
remaining acceptance gates. Real desktop appearance/gestures and live Apache
OpenOffice comparison have not been verified in the restricted development
session. Headless tests do not establish those acceptance gates.

Section 3 records 56 kernel-checked public theorems about production Lean code,
with explicit scope and remaining verification work. Reproduce the fresh-source
proof build and axiom audit with: python3 SRC/check_proofs.py
The documentation build also reruns it. See SRC/verification.json and
verification.log. Whole-app crash freedom, full local-only privacy, and correctness
of every supported formula are not certified.
Executable macros, encrypted workbooks and full-fidelity Excel/Numbers metadata
are not supported. Save native .lcalc to retain exact arithmetic and objects.
Independent XLSX fixtures: python3 SRC/check_file_formats.py
Optional live Numbers round trip: LeanCalc --file-formats-test --with-numbers

Useful examples are in SRC/examples/, including Features-gallery.lcalc,
Pivot-gallery.lcalc, Phase2-workbook.lcalc and Interoperability.ods.

Repository layout
-----------------
SRC/                         All maintained implementation and build sources
SRC/LEAN/CODE/               Lean implementation and executable regression tests
SRC/LEAN/SPEC/SPECS_FOR_HUMANS/  47 primary promises in Security, Privacy, Stability, Correctness
SRC/LEAN/SPEC/SECONDARY_SPECS/   9 supporting specification statements
SRC/LEAN/PROOF/              Proofs and proof-only helper lemmas
SRC/LEAN/lakefile.toml       Separate LeanCalcCode, LeanCalcSpec, LeanCalcProof libraries
SRC/LEAN/README.txt          Dependency rules and specification reading guide
SRC/*.c, SRC/*.m, SRC/*.tcl  Native bridges and GUI scripts
SRC/*.py                    Build, test, proof-audit and document builders
SRC/assets/                 Selected application artwork
SRC/vendor/                 Headers, schema, licenses and bundled Tcl/Tk runtime
SRC/LeanCalc.tex             Manual source; compiled guide is ../LeanCalc.pdf
SRC/examples/, fixtures/    Example workbooks and interoperability test corpus
RELEASES/                   Mac app ZIP, checksum and installation instructions
AGENTS.md                   Workspace communication preferences
answers.tex                 Optional local conversation record (explicit root output)
.lean-calc-build/            Ignored generated C, Lean objects and Lake build products

Private notes, credentials, conversation logs, drafts and temporary files are
excluded by .gitignore. A local answers.tex, when present, is compiled alongside
the manual; it is not required to build a clean checkout.

Checked native persistence (0.6.1)
----------------------------------
Native Save/Save As decodes its own intended bytes and compares every persisted
field before writing. A mismatch is an error and cannot reach the writer.
Twelve new checked theorems establish lossless recovery for accepted output,
including the actual native byte-producer and reader paths. Physical storage
assumes that loading reads the bytes written; session history is not persisted.
This is not a claim of lossless CSV/XLSX/Numbers export, universal crash freedom,
or whole-app privacy. Universal Clipboard can share copied data without Save.
Run: dist/LeanCalc.app/Contents/MacOS/LeanCalc --persistence-test

Range paste and keyboard update (0.6.2)
---------------------------------------
Copy a formula, select a rectangle, and Paste: all cells receive adjusted
formulas and copied formatting, with one undo step. Larger copied blocks tile
exact multiples of their dimensions; incompatible selections are rejected.
Cmd-O opens; Cmd-W closes with a save prompt; Cmd-N restores a closed window.
Cmd-Y redoes; Ctrl-G/F5 goes to a cell/range; Cmd-1 opens Format Cells.
Cmd-arrow jumps to data edges; Shift extends selection. Cmd-A selects all;
Shift-Space selects rows; Ctrl-Space selects columns. Ctrl-Page Up/Down or
Option-Left/Right switches sheets; Shift-F11 adds a sheet. Ctrl-U edits.
This covers common Excel-for-Mac operations supported here, not every Excel
feature or shortcut. See the manual's shortcut table for the exact mapping.

The table reconstructed from BUGS screenshots passes two XLSX Save/Open cycles,
including formulas, calculated values, bold total and column widths. The
reported corruption is not yet reproduced; the original workbook or a precise
before/after description is needed to diagnose that particular failure.

Separated implementation, specifications and proofs
---------------------------------------------------
The app build consumes only the CODE library. CODE imports neither SPEC nor
PROOF; SPEC imports CODE and other specifications; PROOF may import both.
The source graph and one-proof-per-specification coverage are checked by:
  python3 SRC/check_proofs.py
This recompiles all layers from scratch and audits every proof's axioms.

For editor support or library-only checks (no macOS native linking):
  cd SRC/LEAN
  lake build LeanCalcCode
  lake build LeanCalcSpec
  lake build LeanCalcProof
A plain `lake build` builds all three libraries (they are the default targets,
which is also what VeriLib certifies). Build products are stored in SRC/LEAN/.lake.
No external Lean package is needed.
See SRC/LEAN/README.txt for the ordered reading guide and exact proof scope.

Primary versus secondary specifications
--------------------------------------
Start at SRC/LEAN/SPEC/SPECS_FOR_HUMANS/LeanCalcSpec.lean. Its four folders are
Security, Privacy, Stability and Correctness. Each Requirements.txt distinguishes
requested whole-app policies from the existing, narrower proofs. Primary descriptions
start with /--PRIMARY SPEC and retain the stated conditions and limitations.
Supporting statements in SECONDARY_SPECS start with /--SECONDARY SPEC; the
primary catalogue does not import them. All 56 combined or supporting statements are proved; all original clauses are retained.
