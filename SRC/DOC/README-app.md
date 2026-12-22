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
- A workbook has up to 32 sheets. A new sheet has 1,000 rows and columns A to Z.
  Sheet > Add 1,000 more rows adds rows to the active sheet, up to 20,000; each
  use is one Undo step. A sheet saved as .lcalc opens again with the rows it had;
  .lcalc files from LeanCalc 0.7.2 and earlier often have 100 until you add more.
  A sheet saved by LeanCalc as .xlsx or .ods opens again with its rows too, and with
  at least 1,000. A .csv file, or a file from another program, opens with at least
  1,000 rows, and more when the file has more. A cell holds at most 4,096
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
- Sheet size. The limit of 20,000 rows was measured: on a sheet of 20,000 rows with
  every column filled, opening the .lcalc file, recalculating a column of formulas,
  saving and storing an edit each took under 2 seconds of calculation on a Linux PC. The
  time the window takes to draw the rows was not measured and comes on top.
- A file with more than 1,000 rows on a sheet cannot be opened by LeanCalc 0.7.2
  or earlier.
- The file reader for .xlsx and .ods files has a size limit. A sheet saved by
  LeanCalc with every column filled with short numbers opens at 1,880 rows and is
  refused at 1,890; long text reaches the limit sooner (1,000 rows of 400-character
  text is refused). A file over the limit is refused with a message and nothing is
  opened; open it as CSV instead.
- Saving .xlsx or .ods has a size limit of its own on Linux and Windows: it is
  refused when one part of the file passes 16 MB. In .xlsx each sheet is a part; in
  .ods the whole workbook is one. With every column filled with short numbers, that
  is between 16,000 and 18,000 rows for .xlsx and between 5,500 and 6,000 rows for
  .ods. The Mac app has no such limit when saving.
- So LeanCalc can save an .xlsx or .ods file that it cannot open again, as
  LeanCalc 0.7.2 already could with long text. When it does, it says so after saving:
  "Saved, but this file is larger than LeanCalc can open again. Keep a .lcalc copy of
  this workbook." It works this out from the reader's limits, not by opening the file;
  it does not check .numbers files, which Numbers writes. Keep a .lcalc copy of a
  large sheet.
- SUM, or another function over a range, shows #LIMIT! when the range holds 19,999
  or more numbers or formulas. Empty cells and text in the range do not count: SUM
  over an empty column of 20,000 rows is 0.
- Export PDF is refused ("Invalid PDF rows.") when the sheet has data below
  row 1,000. For a longer sheet use Export HTML and print it from a browser.

Licence: MIT (the file LICENSE in the Mac app; LeanCalc-LICENSE in the licenses folder
on Linux and Windows). Problems can be reported in the repository's issues.
