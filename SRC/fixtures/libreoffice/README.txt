Three files written by LibreOffice Calc 26.8 on 14 December 2026 from one small
test workbook (Income, Costs, Annual total). They hold made-up figures only.

saved-by-libreoffice.ods    LeanCalc's own ODS, edited and saved by LibreOffice.
                            Has the empty <table:named-expressions/> element that
                            LibreOffice writes into every ODS (bug 20). Must open.
converted-from-xlsx.ods     The XLSX below converted to ODS by LibreOffice. Its
                            styles fix the alignment of every cell, which is
                            outside the supported subset. Must be refused, and
                            for that reason only.
saved-by-libreoffice.xlsx   General number format written as a custom format
                            (bug 19). General cells must stay General.
