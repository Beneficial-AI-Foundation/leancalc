LeanCalc
========

LeanCalc is a spreadsheet whose application and calculation logic is written in
Lean 4, compiled to C, and shown with the Tcl/Tk window toolkit. This file comes
with the app. The source, the build recipes and the developers' notes are in the
repository: https://github.com/Beneficial-AI-Foundation/leancalc

Using LeanCalc
--------------
- Click a cell and type; Enter or Tab stores the entry, Escape cancels it. A
  formula starts with =, for example =A1+B1 or =SUM(A1:A10).
- Help > User guide and shortcuts lists the keys and the supported functions.
- To insert or delete a row or column, right-click a cell or a row or column
  header (Control-click on a Mac), or use the Edit or Sheet menu. Each command
  changes one row or column, at the top or left edge of the selection.
- Ordinary arithmetic (+, -, multiplication and division) is exact: 0.1 + 0.2 is
  0.3. A value with no finite decimal, such as 1/3, is kept exactly; the General
  format shows it rounded to ten significant digits (0.3333333333), and the
  Fraction number format shows 1/3.
  Roots, logarithms, exponentials, trigonometry and non-integer powers are
  calculated in binary floating point and rounded to 15 significant digits.
- A workbook has up to 32 sheets. A sheet has 100 rows, which Sheet > Expand to
  1,000 rows extends to 1,000, and columns A to Z. A cell holds at most 4,096
  characters.
- LeanCalc's own files (.lcalc) keep exact values and everything in the workbook.
  LeanCalc also opens and saves .xlsx, .csv, .tsv and .txt files and a declared
  subset of .ods. On a Mac with Apple Numbers it can also open and save .numbers
  files and open old .xls files.
- CSV and TSV export writes the values shown on the active sheet, not formulas.

What is proved
--------------
The repository's specs.csv lists 62 promises about LeanCalc's Lean code, each
proved in Lean and checked for the VeriLib certificate of the release. Each
promise is about the step of the program it names, with the conditions it
states. The window toolkit, the C and Objective-C code, the file converters
and the operating system are not covered by any proof, and neither is the
correctness of every formula.

On Linux and Windows
--------------------
- Ctrl takes the place of Cmd. F2 edits a cell, Ctrl-U underlines, Ctrl-G goes to
  a cell and Shift-F4 finds the next match. Alt-Left/Right switches sheets.
- Close leaves an empty workbook in the window, and the window's close button
  quits. Both first ask about unsaved changes.
- PDF export uses the standard PDF fonts and writes Latin text, Greek letters
  without accents and common mathematical signs. A sheet with other characters
  is refused with a message that names the cell; use Export HTML and print that
  from a browser.
- .numbers and .xls files cannot be opened or saved; they need Apple Numbers.
- The camera and microphone promise is about macOS's own app protection and
  says nothing on Linux and Windows.

Known limits
------------
- Macros, encrypted workbooks and the full detail of Excel and Numbers files are
  not supported.
- A custom function that calls itself inside IFERROR can make one recalculation
  take a very long time. Save your work before you define one.

Licence: MIT (the file LICENSE in the Mac app; LeanCalc-LICENSE in the licenses folder
on Linux and Windows). Problems can be reported in the repository's issues.
