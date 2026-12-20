import CODE.NativePersistence
import CODE.Presentation
import CODE.Engine
/-!
# Reading and writing spreadsheet files, as seen by the engine

LeanCalc's own `.lcalc` format and the text formats are decoded and encoded
here by ordinary calculation. Other programs' formats are handed to a
converter through the `decodeForeign` and `encodeForeign` effects.
-/
namespace FileFormats
open Lean Phase2 Engine
def extension (path : String) := ((path.toLower.splitOn ".").getLastD "")
def readable (path : String) := ["lcalc","csv","tsv","txt","ods","xlsx","numbers","xls"].contains (extension path)
def writable (path : String) := ["lcalc","csv","tsv","txt","ods","xlsx","numbers"].contains (extension path)
def textFormat (path : String) := ["csv","tsv","txt"].contains (extension path)
def fileTypes := "{{Spreadsheets} {.lcalc .xlsx .numbers .ods .csv .tsv .txt .xls}} {{All files} {*}}"
/-- The path the user meant when the Save window has added its default extension after
an extension the user typed: `W6.xlsx.lcalc` means `W6.xlsx`. Nothing changes when the
name was the one the window proposed, or when what precedes the added extension is not a
format LeanCalc can save. -/
def typedSavePath (chosen proposedName defaultExtension : String) : String :=
  let suffix := "." ++ defaultExtension
  let stem := (chosen.dropEnd suffix.length).toString
  if chosen.toLower.endsWith suffix.toLower && writable stem &&
      (System.FilePath.mk chosen).fileName != some proposedName then stem else chosen

def saveTypes := "{{Spreadsheets} {.lcalc .xlsx .numbers .ods .csv .tsv .txt}} {{All files} {*}}"

def cleanCSV (text : String) : String := if text.startsWith "\uFEFF" then text.drop 1 |>.toString else text

def delimiterScore (text : String) (d : Char) (strict : Bool := false) : Nat :=
  match parseDelimited text d maxRows strict with
  | .error _ => 0
  | .ok rows =>
    let rows := rows.filter (fun r => r.any (· != ""))
    let width := rows[0]?.map Array.size |>.getD 0
    if width <= 1 then 0 else
      (if rows.all (fun r => r.size == width) then 1000000 else 0) + rows.size*100 + min width 99

def csvInput (text : String) : String × Char :=
  let text := cleanCSV text
  if text.startsWith "sep=;\r\n" then (text.drop 7 |>.toString,';')
  else if text.startsWith "sep=,\r\n" then (text.drop 7 |>.toString,',')
  else if text.startsWith "sep=;\n" then (text.drop 6 |>.toString,';')
  else if text.startsWith "sep=,\n" then (text.drop 6 |>.toString,',')
  else
    -- Score with the strict rule first, so that a quotation mark inside a field cannot make
    -- the wrong delimiter read; the lenient rule decides only when neither reads strictly.
    let semi := delimiterScore text ';' true
    let comma := delimiterScore text ',' true
    if semi == 0 && comma == 0 then (text,if delimiterScore text ';' > delimiterScore text ',' then ';' else ',')
    else (text,if semi > comma then ';' else ',')

structure Opened where
  book : Book
  active : Nat := 0
  delimiter : Char := ','

/-- The workbook in a file's contents. -/
def read (path : String) (bytes : ByteArray) : Engine Opened := do
  if !readable path then fail "Unsupported spreadsheet filename extension."
  let ext := extension path
  if ext == "lcalc" then
    let (book,active) ← unwrap (NativePersistence.decodeBytes bytes)
    return {book,active}
  if textFormat path then
    let some text := String.fromUTF8? bytes | fail "Text spreadsheets must be UTF-8."
    let (text,delimiter) := if ext == "csv" then csvInput text else (cleanCSV text,'\t')
    -- The sheet gets as many rows as the file needs, and at least `rowCount`.
    let m : Model := {book:=singleBook emptySheet}
    let m ← unwrap (importCSV m text delimiter)
    return {book:=m.book,delimiter}
  match ← ask (.decodeForeign ext bytes) with
  | .workbook book active => return {book,active}
  | .failed message => fail message
  | _ => fail "Unexpected answer from the file converter."

/-- Whether an existing file was written by LeanCalc. Only asked for formats
where another program could have written it. -/
def isOurs (path : String) : Engine Bool := do
  if !["xlsx","numbers"].contains (extension path) then return true
  match ← ask (.createdHere path) with
  | .text "1" => pure true
  | _ => pure false

def needsForeignWarning (path : String) (present ours : Bool) :=
  present && !ours && ["xlsx","numbers"].contains (extension path)

def lossy (m : Model) (path : String) : Bool :=
  if textFormat path then m.book.size > 1 ||
    m.book.any (fun s => !s.styles.isEmpty || !s.columns.isEmpty || !s.objects.isEmpty || s.cells.any (fun v => (trim v).startsWith "="))
  else (["xlsx","numbers"].contains (extension path) && m.book.any (fun s => !s.objects.isEmpty)) ||
    (extension path != "lcalc" && m.book.any (fun s => s.styles.any (·.textLayout != "clip")))

/-- The file contents for a workbook. -/
def bytes (m : Model) (path : String) (delimiter : Char) (created : Bool) : Engine ByteArray := do
  match extension path with
  | "lcalc" => unwrap (NativePersistence.encodeChecked m.book m.active)
  | "csv" => pure (exportCSV m delimiter (some (Incremental.forValues m.book))).toUTF8
  | "tsv" | "txt" => pure (exportCSV m '\t' (some (Incremental.forValues m.book))).toUTF8
  | "ods" | "xlsx" | "numbers" =>
    match ← ask (.encodeForeign (extension path) m.book m.active created) with
    | .bytes value => pure value
    | .failed message => fail message
    | _ => fail "Unexpected answer from the file converter."
  | _ => fail "Save as .lcalc, .xlsx, .numbers, .ods, .csv, .tsv or .txt. Legacy .xls is input only."

/-! ## Will LeanCalc open a saved .xlsx or .ods file again?

LeanCalc reads .xlsx and .ods files with `calc_zip_text` and `calc_xml_tree` in
SRC/NATIVE/interchange.c. That reader refuses an XML part of the file when the part has
`readerPartBytes` bytes or more (`LIMIT`, lines 9, 18-20 and 71), when it has more than
`readerElements` elements (line 62), or when the JSON copy the reader makes of it passes
`readerJSONBytes` bytes (`LIMIT*4`, line 28). In that copy every element repeats the text
of all the elements inside it (lines 63-67), so a long text counts once for each element
around it. The functions below count the same things for the parts that `Excel.sheetXML`,
`Excel.stylesXML` and `OpenDocument.content` write, never fewer than the reader finds. -/

/-- An XML part this long or longer is refused (`LIMIT` in interchange.c). -/
def readerPartBytes : Nat := 16*1024*1024
/-- An XML part with more elements than this is refused (interchange.c line 62). -/
def readerElements : Nat := 100000
/-- An XML part whose JSON copy is longer than this is refused (interchange.c line 28). -/
def readerJSONBytes : Nat := 4*readerPartBytes

/-- What LeanCalc's reader counts in one XML part. -/
structure XMLLoad where
  bytes : Nat := 0
  elements : Nat := 0
  json : Nat := 0
  deriving Inhabited, Repr

instance : Add XMLLoad := ⟨fun a b => {bytes:=a.bytes+b.bytes, elements:=a.elements+b.elements, json:=a.json+b.json}⟩

/-- Whether the reader takes a part with this load. -/
def XMLLoad.fits (l : XMLLoad) : Bool :=
  l.bytes < readerPartBytes && l.elements ≤ readerElements && l.json ≤ readerJSONBytes

/-- A text's bytes in XML, escaped as `Presentation.htmlEscape` escapes it, and in the
reader's JSON (`quote`, interchange.c line 29), and how many spaces and tabs it holds. -/
def textBytes (s : String) : Nat × Nat × Nat × Nat :=
  s.foldl (fun (x,j,spaces,tabs) c =>
    (x + (if c == '&' then 5 else if c == '<' || c == '>' then 4 else if c == '"' then 6 else c.utf8Size),
     j + (if c == '"' || c == '\\' then 2 else if c.toNat < 32 then 6 else c.utf8Size),
     spaces + (if c == ' ' then 1 else 0), tabs + (if c == '\t' then 1 else 0))) (0,0,0,0)

/-- One element with these attributes, without its text and the elements inside it: in
XML at most `<tag a="v">` and `</tag>`, in JSON `{"tag":"…","attrs":[["a","v"]],"text":"",
"children":[]}` and a comma. The reader names an element or attribute written without a
prefix `x:tag` or `:a`, and `xml:space` `other:space`: `unprefixed` allows two characters
more for each name. -/
def element (tag : String) (attrs : List (String × String) := []) (unprefixed : Bool := false) : XMLLoad :=
  let extra := if unprefixed then 2 else 0
  { bytes := 2*tag.utf8ByteSize + 5 + attrs.foldl (fun n (k,v) => n + k.utf8ByteSize + 4 + (textBytes v).1) 0,
    elements := 1,
    json := 46 + tag.utf8ByteSize + extra + attrs.foldl (fun n (k,v) => n + 8 + k.utf8ByteSize + extra + (textBytes v).2.1) 0 }

/-- A text inside `depth` elements, counting the outermost one: each of them repeats it. -/
def textLoad (s : String) (depth : Nat) : XMLLoad :=
  let (x,j,_,_) := textBytes s
  {bytes:=x, json:=depth*j}

/-- The workbook's styles without their cells, each once, as `Excel.styleList` lists them. -/
def distinctStyles (book : Book) : Array CellStyle := Id.run do
  let mut styles := #[{cell:=0 : CellStyle}]
  for s in book do
    for st in s.styles do
      let st := {st with cell:=0}
      if !styles.contains st then styles := styles.push st
  return styles

/-- The cells a sheet's file part covers: the used cells and the formatted ones. -/
def partRect (s : NamedSheet) : Rect :=
  s.styles.foldl (fun r st => {r with bottom:=max r.bottom (st.cell/26),right:=max r.right (st.cell%26)}) (Presentation.usedRect s.cells)

/-- The .xlsx part `Excel.sheetXML` writes for sheet `si`. `values` is
`Incremental.forValues book` and `styles` is `distinctStyles book`. A formula is counted
as typed, which `Excel.mapFormula` never makes longer. -/
def xlsxSheetLoad (book values : Book) (styles : Array CellStyle) (si : Nat) : XMLLoad := Id.run do
  let s := book[si]!
  let rect := partRect s
  -- The XML declaration and the outermost element's namespace take 104 bytes.
  let mut load : XMLLoad := {bytes:=104}
  load := load + element "worksheet" [] true + element "dimension" [("ref","A1:Z20000")] true + element "sheetData" [] true
  if !s.columns.isEmpty then load := load + element "cols" [] true
  for c in s.columns do
    load := load + element "col" [("min",toString (c.column+1)),("max",toString (c.column+1)),
      ("width",MathFunctions.floatText (MathFunctions.asFloat (mkRat (Int.ofNat (c.width-5)) 7))),("customWidth","1"),("style",toString (styles.size*3+2))] true
  for row in [:rect.bottom+1] do
    load := load + element "row" [("r",toString (row+1))] true
    for col in [:rect.right+1] do
      let i := row*26+col
      let raw := s.cells[i]!
      if raw == "" && !s.styles.any (·.cell == i) then continue
      let st := Presentation.styleAt s i
      let align := (s.columns.find? (·.column == col)).map (·.alignment) |>.getD "w"
      let head := [("r",address i),("s",toString ((styles.toList.idxOf {st with cell:=0})*3 + (if align == "center" then 1 else if align == "e" then 2 else 0)))]
      if raw == "" then
        load := load + element "c" head true
        continue
      -- Worksheet, sheet data, row, cell and value: five elements around a value.
      let formula := (trim raw).startsWith "="
      let f := if formula then element "f" [] true + textLoad ((trim raw).drop 1).toString 5 else {}
      load := load + (match cellValue values si i with
        | .ok (.number q) =>
          let q := if st.numberFormat == "date" && q < 61 then q-1 else q
          element "c" head true + f + element "v" [] true + textLoad (MathFunctions.floatText (MathFunctions.asFloat q)) 5
        | .ok (.text text) =>
          if formula then element "c" (head ++ [("t","str")]) true + f + element "v" [] true + textLoad text 5
          else element "c" (head ++ [("t","inlineStr")]) true + element "is" [] true + element "t" [("xml:space","preserve")] true + textLoad text 6
        -- Error names have at most seven characters.
        | .error _ => element "c" (head ++ [("t","e")]) true + f + element "v" [] true + textLoad "#VALUE!" 5)
  return load

/-- The .xlsx part `Excel.stylesXML` writes: at most 18 elements for each style. -/
def xlsxStylesLoad (styles : Array CellStyle) : XMLLoad :=
  styles.foldl (fun load st =>
    let (x,j,_,_) := textBytes (Presentation.fontName st.fontFamily)
    load + {bytes:=1200+x, elements:=18, json:=3000+j}) {bytes:=3000, elements:=30, json:=6000}

/-- At least as long as `OpenDocument.formulaOut raw`, in XML and in JSON: `of:=`, the
formula's words, and for each cell reference at most four characters more (`[`, `]`, a
`.`, and quotation marks around a sheet name). -/
def odsFormula (raw : String) : String :=
  match tokens (trim raw |>.drop 1).toString with
  | .ok words => "of:=" ++ String.join (words.map fun w => if (parseRef w).isSome then "['" ++ w ++ "']" else w)
  | .error _ => "of:=" ++ raw

/-- The .ods part `OpenDocument.content` writes, which holds every sheet. `values` is
`Incremental.forValues book`. -/
def odsLoad (book values : Book) : XMLLoad := Id.run do
  -- The XML declaration, the outermost element with its namespaces, the four number
  -- styles, and the elements around the sheets: 14 elements.
  let mut load : XMLLoad := {bytes:=3000, elements:=14, json:=6000}
  for si in [:book.size] do
    for st in book[si]!.styles do
      load := load + element "style:style" [("style:name","s"++toString si++"c"++toString st.cell),("style:family","table-cell"),("style:data-style-name","n"++st.numberFormat)] +
        element "style:table-cell-properties" [("fo:background-color",st.background)] +
        element "style:text-properties" [("fo:font-weight","normal"),("fo:font-family",Presentation.fontName st.fontFamily),("fo:font-size",toString st.fontSize++"pt"),
          ("fo:font-style","italic"),("fo:color",st.foreground),("style:text-underline-style","solid"),("style:text-line-through-style","solid")]
    for col in book[si]!.columns do
      let name := "col"++toString si++"c"++toString col.column
      load := load + element "style:style" [("style:name",name),("style:family","table-column")] +
        element "style:table-column-properties" [("style:column-width",MathFunctions.display (mkRat (Int.ofNat (col.width*3)) 4)++"pt")] +
        element "style:style" [("style:name","a"++name),("style:family","table-cell")] + element "style:paragraph-properties" [("fo:text-align","center")]
  for si in [:book.size] do
    let sheet := book[si]!
    let rect := partRect sheet
    let rect := sheet.columns.foldl (fun r col => {r with right:=max r.right col.column}) rect
    let column := "col"++toString si++"c"++toString rect.right
    load := load + element "table:table" [("table:name",sheet.name)]
    for _ in [:rect.right+1] do
      load := load + element "table:table-column" [("table:style-name",column),("table:default-cell-style-name","a"++column)]
    for row in [:rect.bottom+1] do
      load := load + element "table:table-row"
      for col in [:rect.right+1] do
        let i := row*26+col
        let raw := sheet.cells[i]!
        let style := if sheet.styles.any (·.cell == i) then [("table:style-name","s"++toString si++"c"++toString i)] else []
        if raw == "" then
          load := load + element "table:table-cell" style
          continue
        let formula := if (trim raw).startsWith "=" then [("table:formula",odsFormula raw)] else []
        let value := match cellValue values si i with
          | .ok (.number q) => [("office:value-type","float"),("office:value",MathFunctions.floatText (MathFunctions.asFloat q))]
          | _ => [("office:value-type","string")]
        load := load + element "table:table-cell" (style ++ formula ++ value)
        -- A paragraph for each line, inside seven elements. A space is written as an
        -- element of its own, and so is a tab, but the reader puts them back in the text.
        for line in (cellGeneral values si i).splitOn "\n" do
          let (x,j,spaces,tabs) := textBytes line
          load := load + element "text:p" + {bytes:=x+16*spaces+20*tabs, elements:=spaces+tabs, json:=7*j+52*spaces+54*tabs}
    -- The empty rows that end a sheet of more than `rowCount` rows.
    let rows := sheet.cells.size/26
    if rows > rowCount && rows > rect.bottom+1 then
      load := load + element "table:table-row" [("table:number-rows-repeated",toString rows)] + element "table:table-cell" [("table:number-columns-repeated","26")]
  return load

/-- The cells of a sheet that hold something. -/
def filledCells (s : NamedSheet) : Nat := s.cells.entries.foldl (fun n _ v => if v != "" then n+1 else n) 0

/-- No more elements than `xlsxSheetLoad` counts, found without calculating any formula:
a row for each row, and a cell and its value for each filled cell. -/
def xlsxElementsAtLeast (s : NamedSheet) : Nat := (partRect s).bottom + 1 + 2*filledCells s

/-- No more elements than `odsLoad` counts, found without calculating any formula: a row
and its cells for each row, and a paragraph for each filled cell. -/
def odsElementsAtLeast (book : Book) : Nat := book.foldl (fun n s =>
  let rect := s.columns.foldl (fun r col => {r with right:=max r.right col.column}) (partRect s)
  n + (rect.bottom+1)*(rect.right+2) + filledCells s) 0

/-- Whether LeanCalc's own reader takes every XML part of the .xlsx or .ods file that
`bytes` writes for this workbook (see `readerElements`). Formulas are calculated only
when a count that needs no calculation leaves the question open. Other formats have no
such limit; a .numbers file is written by Numbers, so its parts are not known here. -/
def opensAgain (book : Book) (path : String) : Bool :=
  match extension path with
  | "xlsx" =>
    book.all (xlsxElementsAtLeast · ≤ readerElements) &&
      let values := Incremental.forValues book
      let styles := distinctStyles book
      (xlsxStylesLoad styles).fits && (List.range book.size).all fun si => (xlsxSheetLoad book values styles si).fits
  | "ods" => odsElementsAtLeast book ≤ readerElements && (odsLoad book (Incremental.forValues book)).fits
  | _ => true

/-- Shown after saving an .xlsx or .ods file that LeanCalc cannot open again. -/
def tooLargeToReopen : String :=
  "Saved, but this file is larger than LeanCalc can open again. Keep a .lcalc copy of this workbook."

-- PDF contains the active sheet's displayed values and cell formatting.
def pdfDescription (m : Model) : Json := Id.run do
  let s := m.book[m.active]!
  let values := Incremental.forValues m.book
  let rect := Presentation.usedRect s.cells
  let mut rows := #[]
  for row in [:rect.bottom+1] do
    let mut cells := #[]
    for col in [:rect.right+1] do
      let i := row*26+col
      let style := Presentation.styleAt s i
      cells := cells.push (Json.mkObj [("text",toJson (Presentation.shown values m.active i)),
        ("style",toJson {style with fontFamily:=Presentation.fontName style.fontFamily})])
    rows := rows.push (toJson cells)
  return Json.mkObj [("title",toJson s.name),("rows",toJson rows),("columns",toJson s.columns)]

def pdf (m : Model) : Engine ByteArray := do
  match ← ask (.pdf (pdfDescription m).compress) with
  | .bytes value => pure value
  | .failed message => fail message
  | _ => fail "Unexpected answer from the PDF writer."
end FileFormats
