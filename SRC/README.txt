LeanCalc source directory
=========================

All maintained application, native bridge, GUI, test and build sources live here.
Lean code is split into LEAN/CODE, LEAN/SPEC and LEAN/PROOF; see LEAN/README.txt.
The current project overview is ../README.txt. The manual source is LeanCalc.tex,
and the compiled manual is ../LeanCalc.pdf.

Run from the repository root:
  python3 SRC/build.py           Build, run 593 checks, prove 78 specs, sign and package
  python3 SRC/check_proofs.py    Fresh Lean verification and standard-axiom audit
  python3 SRC/build_document.py  Rerun checks and compile both user-facing PDFs
  python3 SRC/build_answers.py   Compile the current-turn conversation record only

Release builds (VeriLib; see ../veriapps-build.toml):
  bash SRC/release_macos.sh <deps> <out>          macOS arm64 from pinned sources
  powershell -File SRC\release_windows.ps1 ...    Windows x86_64 (MSYS2 CLANG64)
  python3 SRC/build.py --release ...              also the Linux recipe's build step

The build needs Lean 4.35.0-rc3, Apple Command Line Tools, Python 3, Homebrew
GMP/libuv static libraries and LaTeX/latexmk. It bundles vendor/tcltk-9.0.4.
The resulting dist/LeanCalc.app is standalone. Build artifacts live outside SRC
in ../.lean-calc-build; dist and temporary diagnostics are ignored by Git.

XLSX, native .lcalc, CSV/TSV and the documented ODS subset are supported.
Numbers read/write and legacy XLS input use an installed Numbers application.
See phase-completion.txt for desktop and external-app acceptance still pending.
