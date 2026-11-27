LeanCalc
========

A standalone Apple-silicon macOS spreadsheet, with application and calculation
logic written in Lean, compiled to C, and linked to Tcl/Tk. Current application:
0.6.2, build 14. macOS 14 or later. The orange column-chart logo is the selected
project icon.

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

Build from this checkout
------------------------
Prerequisites: Apple Command Line Tools, Lean 4.35.0-rc3, Python 3.9 or later,
Homebrew GMP and libuv (static libraries), and LaTeX/latexmk. Tcl/Tk 9.0.4 runtime
libraries and resources are included under vendor/tcltk-9.0.4. The build expects
Apple-silicon Homebrew libraries under /opt/homebrew/lib.

  python3 lean_calc/build.py

The default Lean toolchain location is:
  ~/.elan/toolchains/leanprover--lean4---v4.35.0-rc3

Override dependencies when needed:
  python3 lean_calc/build.py --toolchain /path/to/toolchain --tk-bundle /path/to/runtime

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
The current release passes 593 named automated checks, including 17
file-opening checks and 48 file-format/formatting checks and 15 checked-persistence checks. For a standalone recheck and PDF build:

  python3 lean_calc/build_document.py

Desktop checks (require an interactive macOS session):
  dist/LeanCalc.app/Contents/MacOS/LeanCalc --gui-self-test
  dist/LeanCalc.app/Contents/MacOS/LeanCalc --gui-render-benchmark

Read LeanCalc.pdf for the complete feature scope, formula semantics, test
catalogue, and five-phase roadmap. lean_calc/phase-completion.txt records the
remaining acceptance gates. Real desktop appearance/gestures and live Apache
OpenOffice comparison have not been verified in the restricted development
session. Headless tests do not establish those acceptance gates.

Section 3 records 78 kernel-checked public theorems about production Lean code,
with explicit scope and remaining verification work. Reproduce the fresh-source
proof build and axiom audit with: python3 lean_calc/check_proofs.py
The documentation build also reruns it. See lean_calc/verification.json and
verification.log. Whole-app crash freedom, full local-only privacy, and correctness
of every supported formula are not certified.
Executable macros, encrypted workbooks and full-fidelity Excel/Numbers metadata
are not supported. Save native .lcalc to retain exact arithmetic and objects.
Independent XLSX fixtures: python3 lean_calc/check_file_formats.py
Optional live Numbers round trip: LeanCalc --file-formats-test --with-numbers

Useful examples are in lean_calc/examples/, including Features-gallery.lcalc,
Pivot-gallery.lcalc, Phase2-workbook.lcalc and Interoperability.ods.

Repository layout
-----------------
lean_calc/              Lean/C sources, tests, builders, fixtures and examples
lean_calc/assets/       Selected application artwork
lean_calc/vendor/       C headers, ODF schema and third-party notices
vendor/tcltk-9.0.4/     Runtime dependencies for reproducible app packaging
LeanCalc.tex/pdf         Manual source and compiled guide
AGENTS.md               Workspace communication preferences
build_answers.py        Optional local conversation-log PDF builder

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
