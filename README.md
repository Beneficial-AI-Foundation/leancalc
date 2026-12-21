LeanCalc
========

A standalone spreadsheet for macOS, Linux and Windows, with application and
calculation logic written in Lean, compiled to C, and linked to Tcl/Tk. Current
application: 0.7.2, build 18. It runs on Apple silicon with macOS 14 or later, and
on x86_64 Linux and Windows (see "Linux and Windows" for what differs there). The
orange column-chart logo is the selected project icon.

Getting the Mac app
-------------------
This repository holds what is needed to build and verify LeanCalc; it does not
hold a built app. Build one with the release recipe named in
veriapps-build.toml (SRC/TOOLS/packaging/macos/release.sh), then unzip the
result and move LeanCalc.app into Applications. Apple silicon; macOS 14 or later.

Linux and Windows
-----------------
Build LeanCalc-linux-x86_64.tar.gz with SRC/TOOLS/packaging/linux/build-release.sh,
or LeanCalc-windows-x86_64.zip with SRC/TOOLS/packaging/windows/release.ps1.
Nothing is installed: unpack the archive and start LeanCalc/bin/LeanCalc on Linux
(it needs an X11 or XWayland desktop with libX11, libXft and fontconfig, and glibc
2.35 or later) or LeanCalc\LeanCalc.exe on Windows (Windows 10 1903 or later; made
and tested on Windows Server 2022). VeriLib signs the release files, but
LeanCalc.exe has no Microsoft code signature, so Windows may warn before it starts.

The Lean code is the same on all three systems. These parts differ from the Mac app:
- Keys: Ctrl takes the place of Cmd. Ctrl-U underlines (F2 edits a cell), Ctrl-G
  goes to a cell and Shift-F4 finds the next match. Option-Left/Right is
  Alt-Left/Right.
- Close leaves an empty workbook in the window, and the window's close button quits.
  Both first ask about unsaved changes.
- PDF export uses the standard PDF fonts (Helvetica, Times and Courier), not the
  cell's exact font, and cuts long text at the cell edge without an ellipsis. It can
  write Latin text, including Central European letters, Greek letters without
  accents, and common mathematical signs. A sheet with other characters, such as
  Cyrillic, Chinese or emoji, is refused with a message that names the cell; use
  Export HTML and print that from a browser.
- Numbers (.numbers) and old Excel (.xls) files cannot be opened or saved, because
  that conversion uses Apple Numbers on a Mac. XLSX and ODS work without it.
- The camera and microphone promise in specs.csv is about macOS's own app
  protection. Linux and Windows have no such setting, so it says nothing there.

Features
--------
- Up to 32 named sheets with columns A-Z. A new sheet has 1,000 rows; Sheet >
  Add 1,000 more rows adds more, up to 20,000 rows a sheet.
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

Build from this checkout
------------------------
Prerequisites: Apple Command Line Tools, Lean 4.35.0-rc3, Python 3.9 or later,
Homebrew GMP and libuv (static libraries), and LaTeX/latexmk. Tcl/Tk 9.0.4 runtime
libraries and resources are included under SRC/vendor/tcltk-9.0.4. The build expects
Apple-silicon Homebrew libraries under /opt/homebrew/lib.

```
python3 SRC/TOOLS/build.py
```

The default Lean toolchain location is:

```
~/.elan/toolchains/leanprover--lean4---v4.35.0-rc3
```

Override dependencies when needed:

```
python3 SRC/TOOLS/build.py --toolchain /path/to/toolchain --tk-bundle /path/to/runtime
```

Build outputs:

```
dist/LeanCalc.app
dist/LeanCalc-AppleSilicon.zip
dist/Diagnose LeanCalc.command
```

Save work and quit a running copy before rebuilding its app bundle. The supplied
app needs none of the development tools to run. The builder runs automated tests,
compiles the manual, signs the app locally, verifies it, and packages the ZIP.
Generated apps and build files are intentionally excluded from Git.

Tests and documentation
-----------------------
The current local build passes 718 named automated checks, including 18
file-opening checks and 51 file-format/formatting checks and 15 checked-persistence checks. For a standalone recheck and PDF build:

```
python3 SRC/TOOLS/build_document.py
```

Desktop checks (require an interactive macOS session):

```
dist/LeanCalc.app/Contents/MacOS/LeanCalc --gui-self-test
dist/LeanCalc.app/Contents/MacOS/LeanCalc --gui-render-benchmark
```

Read LeanCalc.pdf for the complete feature scope, formula semantics, test
catalogue, feature requests, desired specs and outstanding acceptance checks. Real desktop appearance/gestures and live Apache
OpenOffice comparison have not been verified in the restricted development
session. Headless tests do not establish those acceptance gates.

Section 3 (High-level specifications) records 78 kernel-checked public theorems about production Lean code,
with explicit scope and remaining verification work. Reproduce the fresh-source
proof build and axiom audit with: python3 SRC/TOOLS/check_proofs.py
The documentation build also reruns it. See SRC/verification.json and
verification.log. Whole-app crash freedom, full local-only privacy, and correctness
of every supported formula are not certified.
Executable macros, encrypted workbooks and full-fidelity Excel/Numbers metadata
are not supported. Save native .lcalc to retain exact arithmetic and objects.
Independent XLSX fixtures: python3 SRC/TEST/check_file_formats.py
Optional live Numbers round trip: LeanCalc --file-formats-test --with-numbers

Useful examples are in SRC/examples/, including Features-gallery.lcalc,
Pivot-gallery.lcalc, Phase2-workbook.lcalc and Interoperability.ods.

Repository layout
-----------------
The layout follows the VeriApps Guide.

```
lakefile.toml, lean-toolchain   The three Lean libraries; exact Lean version
specs.csv                       Generated by SRC/TOOLS/specs_csv.py; do not edit
veriapps-build.toml             How each release is built
LICENSE, README.md
SRC/LEAN/CODE/                  The program: Lean implementation and regression tests
SRC/LEAN/SPECS/SPECS_FOR_HUMANS/  62 primary promises, in the folders
                                Privacy & Security, Stability and Correctness
SRC/LEAN/SPECS/SECONDARY_SPECS/ 16 supporting specification statements
SRC/LEAN/PROOFS/                Proofs and proof-only helper lemmas
SRC/LEAN/README.txt             Dependency rules and specification reading guide
SRC/NATIVE/                     Code that is not Lean: C and Objective-C bridges, Tcl/Tk GUI scripts
SRC/TEST/                       Test scripts, the test catalogue and recorded results
SRC/TOOLS/                      Build, proof-audit and document builders; specs_csv.py
SRC/TOOLS/packaging/            VeriApps release recipes and their notes
SRC/DOC/                        LeanCalc.tex (the manual; compiled to LeanCalc.pdf) and notes
SRC/assets/, SRC/vendor/        Application artwork; headers, schema, licences, bundled Tcl/Tk
SRC/examples/, SRC/fixtures/    Example workbooks and interoperability test corpus
.lean-calc-build/, .lake/       Ignored build products
```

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

The table reconstructed from two bug-report screenshots passes two XLSX Save/Open cycles,
including formulas, calculated values, bold total and column widths. The
reported corruption is not yet reproduced; the original workbook or a precise
before/after description is needed to diagnose that particular failure.

Separated implementation, specifications and proofs
---------------------------------------------------
The app build consumes only the CODE library. CODE imports neither SPECS nor
PROOFS; SPECS imports CODE and other specifications; PROOFS may import both.
The source graph and one-proof-per-specification coverage are checked by:

```
python3 SRC/TOOLS/check_proofs.py
```

This recompiles all layers from scratch and audits every proof's axioms.

For editor support or library-only checks (no macOS native linking):

```
lake build LeanCalcCode
lake build LeanCalcSpec
lake build LeanCalcProof
```

The default lake build checks implementation, specifications and proofs. Build products
are stored in .lake/build. Run lake from the repository root. No external Lean package is needed.
See SRC/LEAN/README.txt for the ordered reading guide and exact proof scope.

What is and is not verified
---------------------------
The proofs cover statements about the Lean code in SRC/LEAN/CODE. The window
toolkit (Tcl/Tk), the C and Objective-C bridges in SRC/NATIVE (including the
Linux and Windows PDF and ZIP writers), the file converters and the operating
system are not covered by any proof.

The Lean code follows the structure the VeriApps Guide recommends: one State
type and one Command type (SRC/LEAN/CODE/State.lean), one function `step` that
computes the next state and a list of actions as data (Command.lean), and a
loop that can reach the outside world only through twelve tools (Loop.lean). The
real tools are plugged in only in the shell at the top of LeanCalc.lean.
SRC/TOOLS/check_engine.py fails the build if the engine gains a back door.
The `window` tool passes any command to Tcl/Tk, so it is broad, and there is
no theorem yet about `step` as a whole. The promises in specs.csv are therefore
still worded as statements about particular steps, not about the whole app.

Primary versus secondary specifications
--------------------------------------
Start at SRC/LEAN/SPECS/SPECS_FOR_HUMANS/LeanCalcSpec.lean. Its three folders are
Privacy & Security, Stability and Correctness. Each Requirements.txt distinguishes
requested whole-app policies from the existing, narrower proofs. Primary descriptions
start with /--PRIMARY SPEC and retain the stated conditions and limitations.
Supporting statements in SECONDARY_SPECS start with /--SECONDARY SPEC; the
primary catalogue does not import them. All 78 combined or supporting statements are proved; all original clauses are retained.

VeriApps release preparation
----------------------------
See veriapps-build.toml and SRC/TOOLS/packaging/READINESS.txt for the offline recipes,
and validation results. The same 718 automated checks run in all three recipes.
A further check drives the real window of an unpacked Linux or Windows build:

```
python3 SRC/TEST/check_desktop.py path/to/LeanCalc
```
