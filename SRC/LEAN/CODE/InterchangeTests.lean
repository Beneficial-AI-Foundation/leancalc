import CODE.OpenDocument
import CODE.Excel
import CODE.FileFormats
import CODE.Stage3Tests
namespace InterchangeTests
@[extern "calc_peak_rss"] opaque peakRSS : IO Nat
open Lean Phase2
open AdvancedTests (check)
def parseXML (xml : String) : IO OpenDocument.Node := do
  let tree ← OpenDocument.xmlTree xml
  IO.ofExcept (fromJson? (← IO.ofExcept (Json.parse tree)))
def fails (action : IO α) : IO Bool := do
  try discard <| action; return false catch _ => return true

def run : IO Unit := do
  AdvancedTests.count.set 0
  let cells := put (put (put (put emptySheet 0 "2") 1 "=SIN(PI()/2)+A1") 26 "λ  & <text>\tend") 27 "'001"
  let m : Model := {book:=(singleBook cells).push {name:="Annual total",cells:=put emptySheet 0 "=SUM(Sheet1!A1:B1)"}}
  let m := Presentation.formatCells m (rectangle 0 0) "currency"
  let m := Presentation.formatCells m (rectangle 0 0) "bold"
  let m := Presentation.columnStyle m 0 180 "e"
  let xml ← IO.ofExcept (OpenDocument.content m.book)
  let root ← parseXML xml
  let book ← IO.ofExcept (OpenDocument.decode root)
  let withObjects : Book := #[{name:="Data",cells:=put emptySheet 0 "1",objects:=#[{kind:="name",title:="Amounts"},{kind:="chart",title:="Sales",options:=#["bar"]}]}]
  check "ODS refusal names the objects it cannot keep" (match OpenDocument.content withObjects with
    | .error message => message == "ODS export cannot keep named range Amounts, chart Sales. Save as .lcalc to keep them."
    | .ok _ => false)
  check "ODS values and formula results round-trip across sheets" (cellDisplay book 0 0 == "2" && cellDisplay book 0 1 == "3" && cellDisplay book 1 0 == "5")
  check "ODS text preserves Unicode XML punctuation and literal leading zeroes" (cellDisplay book 0 26 == "λ  & <text>\tend" && cellDisplay book 0 27 == "001")
  check "ODS basic number formats and bold style round-trip" ((Presentation.styleAt book[0]! 0).numberFormat == "currency" && (Presentation.styleAt book[0]! 0).bold)
  check "ODS column widths and alignment round-trip" (book[0]!.columns == m.book[0]!.columns)
  check "OpenFormula conversion preserves string delimiters" ((OpenDocument.formulaIn "of:=IF([.A1]>0;\"a;b\";\"x\")").toOption == some "=IF(A1>0,\"a;b\",\"x\")")
  check "OpenFormula conversion preserves anchored quoted references" ((OpenDocument.formulaIn "of:=['Annual total'.$A$1]+[.$B2]").toOption == some "='Annual total'!$A$1+$B2")
  check "ODS XML parsing resolves namespace URIs rather than literal prefixes" ((← parseXML (xml.replace "<office:" "<o:" |>.replace "</office:" "</o:" |>.replace " office:" " o:" |>.replace "xmlns:office=" "xmlns:o=")).tag == "office:document-content")
  check "ODS rejects DTD and external entities" (← fails (parseXML "<!DOCTYPE a [<!ENTITY x SYSTEM 'file:///etc/passwd'>]><a>&x;</a>"))
  check "ODS rejects malformed XML" (← fails (parseXML "<office:document-content>"))
  let merged := xml.replace "<table:table-cell table:style-name=" "<table:table-cell table:number-columns-spanned=\"2\" table:style-name="
  check "ODS rejects merged cells without modifying a workbook" (← fails (do let root ← parseXML merged; IO.ofExcept (OpenDocument.decode root)))
  -- Bugs 20 and 22 of 14 December 2026. LibreOffice writes empty list elements into every file.
  let refusal (extra : String) : IO String := do
    let root ← parseXML (xml.replace "</office:spreadsheet>" (extra ++ "</office:spreadsheet>"))
    match OpenDocument.decode root with
    | .ok book => pure ("opened " ++ cellDisplay book 1 0)
    | .error message => pure message
  check "ODS with empty named-range, validation and database-range lists opens"
    ((← refusal "<table:named-expressions/><table:content-validations/><table:database-ranges/>") == "opened 5")
  check "ODS with a real named range is refused, in plain words"
    ((← refusal "<table:named-expressions><table:named-range table:name=\"Rate\"/></table:named-expressions>") ==
      "This ODS file uses named ranges, which LeanCalc does not support. The original file is unchanged.")
  check "ODS refusals name the feature in plain words, never an XML tag"
    ((← refusal "<table:covered-table-cell/>") == "This ODS file uses merged cells, which LeanCalc does not support. The original file is unchanged." &&
     OpenDocument.unsupportedFeatures.all (fun (tag,name) => tag.contains ':' && !name.contains ':' && !name.contains '<'))
  let saved ← try pure (some (← OpenDocument.read "SRC/fixtures/libreoffice/saved-by-libreoffice.ods")) catch _ => pure none
  check "A LeanCalc ODS edited and saved by LibreOffice opens with its four sheets"
    ((saved.map (fun b => b.size == 4 && b[0]!.name == "Income" && cellDisplay b 3 1 == "4000")) == some true)
  let converted ← try discard <| OpenDocument.read "SRC/fixtures/libreoffice/converted-from-xlsx.ods"; pure "opened" catch e => pure e.toString
  check "An ODS that LibreOffice converted from XLSX is refused for its fixed cell alignment, not for switched-off text properties"
    (converted == "Per-cell paragraph alignment is outside the supported ODS subset.")
  let unsupported := xml.replace "of:=SIN" "of:=BOGUS"
  check "ODS rejects unsupported formulas rather than importing wrong results" (← fails (do let root ← parseXML unsupported; IO.ofExcept (OpenDocument.decode root)))
  IO.FS.withTempDir fun dir => do
    let file := dir / "roundtrip.ods"
    IO.FS.writeBinFile file (← OpenDocument.bytes m.book)
    check "ODS package has the spreadsheet MIME type" ((← OpenDocument.zipText file.toString "mimetype") == "application/vnd.oasis.opendocument.spreadsheet")
    let imported ← OpenDocument.read file.toString
    check "Packaged ODS opens through the actual ZIP and XML reader" (cellDisplay imported 1 0 == "5" && imported.size == 2)
  for (name,diagnostic) in [("sampledata.ods","data validation rules"),("SubtotalsSampleFile.ods","Unsupported text style property")] do
    let result ← try discard <| OpenDocument.read ("SRC/fixtures/ods/"++name); pure "accepted" catch e => pure e.toString
    check ("Apache OpenOffice corpus rejects unsupported content explicitly: "++name) ((result.splitOn diagnostic).length > 1)
  IO.FS.writeBinFile "SRC/examples/Interoperability.ods" (← OpenDocument.bytes m.book)
  IO.FS.writeFile "SRC/examples/Advanced-workbook.lcalc" (encodeBook m.book 0)
  -- Files with more than 1,000 rows open with all their rows.
  let tall : Book := #[{name:="Tall",cells:=(List.range 1500).foldl (fun s k => put s (k*26) (toString (k+1))) (Sheet.blank (1500*26))}]
  IO.FS.withTempDir fun dir => do
    let ods := dir / "tall.ods"
    IO.FS.writeBinFile ods (← OpenDocument.bytes tall)
    let fromOds ← OpenDocument.read ods.toString
    check "An ODS file with more than 1,000 rows opens with all its rows" (fromOds[0]!.cells.size == 1500*26 && fromOds[0]!.cells[1499*26]! == "1500")
    let xlsx := dir / "tall.xlsx"
    IO.FS.writeBinFile xlsx (← Excel.bytes tall 0)
    let (fromXlsx, _) ← Excel.read xlsx.toString
    check "An XLSX file with more than 1,000 rows opens with all its rows" (fromXlsx[0]!.cells.size == 1500*26 && fromXlsx[0]!.cells[1499*26]! == "1500")
  let semicolons := String.intercalate "\n" ((List.range 1500).map fun k => toString k ++ ";" ++ toString (k+1))
  check "A semicolon CSV with more than 1,000 rows is read with semicolons" ((FileFormats.csvInput semicolons).2 == ';')
  -- Rows review, bug 1: a sheet longer than 1,000 rows opens again from .xlsx and .ods with
  -- all its rows, so that a formula reaching below the last used row still works.
  let summed : Book := #[{name:="Long",cells:=put (put (Sheet.blank (3000*26)) 0 "=SUM(B1:B3000)") (1499*26+1) "5"}]
  let longest : Book := #[{name:="Longest",cells:=put (Sheet.blank maxCells) 1 "x"}]
  IO.FS.withTempDir fun dir => do
    let ods := dir / "rows.ods"
    let xlsx := dir / "rows.xlsx"
    let mut sizes := #[]
    let mut sums := #[]
    for book in [summed, longest] do
      IO.FS.writeBinFile ods (← OpenDocument.bytes book)
      IO.FS.writeBinFile xlsx (← Excel.bytes book 0)
      let fromOds ← OpenDocument.read ods.toString
      let (fromXlsx,_) ← Excel.read xlsx.toString
      sizes := sizes.push (fromOds[0]!.cells.size, fromXlsx[0]!.cells.size)
      sums := sums.push (cellDisplay fromOds 0 0, cellDisplay fromXlsx 0 0)
    check "A sheet saved as .xlsx or .ods opens again with all its rows, up to 20,000, and its formulas still reach them"
      (sizes == #[(3000*26,3000*26),(maxCells,maxCells)] && sums[0]! == ("5","5"))
  -- Other programs' files keep their behaviour: an .xlsx dimension is read only in a file
  -- LeanCalc wrote, and rows padded past `maxRows` never make a sheet longer.
  let worksheet := "<worksheet xmlns=\"http://schemas.openxmlformats.org/spreadsheetml/2006/main\"><dimension ref=\"A1:B3000\"/><sheetData><row r=\"1\"><c r=\"A1\"><v>1</v></c></row></sheetData></worksheet>"
  let foreign ← IO.ofExcept (Excel.decodeSheet (← parseXML worksheet) default #[] "S" false)
  let own ← IO.ofExcept (Excel.decodeSheet (← parseXML worksheet) default #[] "S" false true)
  let padded ← IO.ofExcept (Excel.decodeSheet (← parseXML (worksheet.replace "A1:B3000" "A1:B1048576")) default #[] "S" false true)
  check "An .xlsx dimension gives the rows only in a file LeanCalc wrote, and is not read past row 20,000"
    (foreign.cells.size == rowCount*26 && own.cells.size == 3000*26 && padded.cells.size == rowCount*26)
  -- Rows review, bugs 2 and 3: an .ods keeps the formatting of empty cells wherever they come
  -- in the file, as an .xlsx does. Each sheet here is padded to 1,048,576 rows, as other
  -- programs pad their own sheets.
  let odsSheet (rows : String) (used : Nat) : IO NamedSheet := do
    let root ← parseXML ("<office:document-content xmlns:office=\"urn:oasis:names:tc:opendocument:xmlns:office:1.0\" xmlns:table=\"urn:oasis:names:tc:opendocument:xmlns:table:1.0\" xmlns:text=\"urn:oasis:names:tc:opendocument:xmlns:text:1.0\" xmlns:style=\"urn:oasis:names:tc:opendocument:xmlns:style:1.0\" xmlns:fo=\"urn:oasis:names:tc:opendocument:xmlns:xsl-fo-compatible:1.0\"><office:automatic-styles><style:style style:name=\"b\" style:family=\"table-cell\"><style:text-properties fo:font-weight=\"bold\"/></style:style></office:automatic-styles><office:body><office:spreadsheet><table:table table:name=\"S\">" ++
      rows ++ s!"<table:table-row table:number-rows-repeated=\"{1048576-used}\"><table:table-cell/></table:table-row></table:table></office:spreadsheet></office:body></office:document-content>")
    pure (← IO.ofExcept (OpenDocument.decode root))[0]!
  let empty (n : Nat) := s!"<table:table-row table:number-rows-repeated=\"{n}\"><table:table-cell/></table:table-row>"
  let row (cells : String) := "<table:table-row>" ++ cells ++ "</table:table-row>"
  let bold := "<table:table-cell table:style-name=\"b\"/>"
  let text (t : String) := "<table:table-cell office:value-type=\"string\"><text:p>" ++ t ++ "</text:p></table:table-cell>"
  let boldAt (s : NamedSheet) (i : Nat) := (Presentation.styleAt s i).bold
  let leftOfText ← odsSheet (empty 1199 ++ row (bold ++ text "x")) 1200
  let rightOfText ← odsSheet (empty 1199 ++ row (text "x" ++ bold)) 1200
  let aboveText ← odsSheet (empty 1199 ++ row bold ++ empty 99 ++ row (text "y")) 1300
  let early ← odsSheet (empty 499 ++ row (bold ++ text "x")) 500
  check "An .ods keeps a formatted empty cell below row 1,000 wherever it comes in the file"
    (boldAt leftOfText (1199*26) && boldAt rightOfText (1199*26+1) && boldAt aboveText (1199*26) && aboveText.cells.size == 1300*26 && boldAt early (499*26))
  let below ← odsSheet (empty 1999 ++ row (text "x") ++ empty 499 ++ row bold) 2500
  let belowBook : Book := #[{name:="S",cells:=put (Sheet.blank (2500*26)) (1999*26) "x",styles:=#[{cell:=2499*26,bold:=true}]}]
  let fromXlsx ← IO.FS.withTempDir fun dir => do
    let xlsx := dir / "below.xlsx"
    IO.FS.writeBinFile xlsx (← Excel.bytes belowBook 0)
    pure (← Excel.read xlsx.toString).1[0]!
  check "Formatting below the last text gives the sheet its row in an .ods as in an .xlsx"
    (below.cells.size == 2500*26 && boldAt below (2499*26) && fromXlsx.cells.size == 2500*26 && boldAt fromXlsx (2499*26))
  let toTheEnd ← odsSheet (row (text "x") ++ "<table:table-row table:number-rows-repeated=\"1048570\"><table:table-cell table:style-name=\"b\" table:number-columns-repeated=\"1024\"/></table:table-row>") 1048571
  let paddedOds ← odsSheet (row (text "x")) 1
  check "Formatting or empty rows an .ods repeats to the end of a longer sheet do not make the sheet longer"
    (toTheEnd.cells.size == rowCount*26 && boldAt toTheEnd (rowCount*26-1) && paddedOds.cells.size == rowCount*26)
  -- Rows check, item 3: LeanCalc warns after saving an .xlsx or .ods file that its own reader
  -- (interchange.c) would refuse. The estimate counts what the reader counts.
  let measure (xml : String) : IO FileFormats.XMLLoad := do
    let tree ← OpenDocument.xmlTree xml
    pure {bytes:=xml.utf8ByteSize, elements:=(tree.splitOn "{\"tag\":").length-1, json:=tree.utf8ByteSize}
  let atLeast (estimate real : FileFormats.XMLLoad) := estimate.bytes ≥ real.bytes && estimate.json ≥ real.json
  let varied : Book := (m.book.push {name:="More",cells:=put (put (put (put (put emptySheet 0 "=\"a b\"&\"c\"") 1 "=1/0") 2 "say \"hi\" & <go>\\") 3 "=SUM(Sheet1!A1:B1)") 30 "two\nlines\tand tab"}).push
    {name:="Tall",cells:=put (put (Sheet.blank (3000*26)) 0 "top") (40*26+2) "7"}
  let values := Incremental.forValues varied
  let styles := Excel.styleList varied
  let mut counted := FileFormats.distinctStyles varied == styles && atLeast (FileFormats.xlsxStylesLoad styles) (← measure (Excel.stylesXML styles))
  for si in [:varied.size] do
    let real ← measure (← IO.ofExcept (Excel.sheetXML varied si styles))
    let estimate := FileFormats.xlsxSheetLoad varied values styles si
    counted := counted && estimate.elements == real.elements && atLeast estimate real
  let real ← measure (← IO.ofExcept (OpenDocument.content varied))
  let estimate := FileFormats.odsLoad varied values
  check "The size estimate counts the elements LeanCalc's reader counts, and never fewer bytes"
    (counted && estimate.elements == real.elements && atLeast estimate real)
  let filled (rows : Nat) : Book := #[{name:="Data",cells:=(List.range (rows*26)).foldl (fun s i => put s i (toString i)) (Sheet.blank ((max rowCount rows)*26))}]
  let mut agree := true
  for (rows,opens) in [(1880,true),(1890,false)] do
    for ext in ["xlsx","ods"] do
      let book := filled rows
      let reopened ← IO.FS.withTempDir fun dir => do
        let file := dir / ("filled."++ext)
        IO.FS.writeBinFile file (← if ext == "xlsx" then Excel.bytes book 0 else OpenDocument.bytes book)
        try
          let b ← if ext == "xlsx" then (do pure (← Excel.read file.toString).1) else OpenDocument.read file.toString
          pure (b[0]!.cells.size == rows*26)
        catch _ => pure false
      agree := agree && FileFormats.opensAgain book ("filled."++ext) == opens && reopened == opens
  check "LeanCalc says a saved .xlsx or .ods is too large to open again just when its reader refuses it"
    agree
  IO.println s!"{← AdvancedTests.count.get} OpenDocument checks passed."

def benchmark : IO Unit := do
  let mut cells := Sheet.blank 26000
  cells := put cells 0 "1"
  for i in [1:501] do cells := put cells i ("=A1*"++toString i)
  let book : Book := #[{cells:=cells}]
  let start ← IO.monoNanosNow
  let mut cache := Incremental.synchronize {} book
  for i in [:26000] do cache := (Incremental.display cache 0 i).2
  let warm ← IO.monoNanosNow
  let changed := book.set! 0 {book[0]! with cells:=put cells 0 "2"}
  cache := Incremental.synchronize cache changed
  for i in [:26000] do cache := (Incremental.display cache 0 i).2
  let finish ← IO.monoNanosNow
  if cache.calculations != 501 || cache.values[500]! != some "1000" then throw <| IO.userError "Incremental benchmark failed."
  IO.println s!"Peak resident memory: {(← peakRSS)/1024/1024} MiB."
  IO.println s!"1,000 rows x 26 columns, 500 dependent formulas: warm {(warm-start)/1000000} ms; input edit {(finish-warm)/1000000} ms; {cache.calculations} recalculated cells / 26000; output oracle=1000."
end InterchangeTests
