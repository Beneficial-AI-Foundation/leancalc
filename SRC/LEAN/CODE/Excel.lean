import CODE.OpenDocument
namespace Excel
open Lean Phase2 OpenDocument
@[extern "calc_zip_has"] opaque zipHas (path entry : @& String) : IO Bool

def xml (path part : String) : IO Node := do
  IO.ofExcept (fromJson? (← IO.ofExcept (Json.parse (← xmlTree (← zipText path part)))))
def localAttr (n : Node) (key : String) (fallback : String := "") := attr n (":"++key) fallback

def partPath (base target : String) : Except String String := do
  if target.contains '\\' || target.contains ':' || target.contains '\u0000' then throw "Invalid external workbook relationship."
  let start := if target.startsWith "/" then [] else (base.splitOn "/").dropLast
  let mut parts := start
  for p in target.splitOn "/" do
    if p == ".." then
      if parts.isEmpty then throw "Workbook relationship escapes its package."
      parts := parts.dropLast
    else if p != "" && p != "." then parts := parts ++ [p]
  return String.intercalate "/" parts

def relPart (part : String) : String :=
  let parts := part.splitOn "/"
  String.intercalate "/" (parts.dropLast ++ ["_rels",parts.getLast!++".rels"])
def relationship (rels : Node) (kind : String) : Option Node :=
  (descendants rels "rel:Relationship").find? (fun r => (localAttr r "Type").endsWith ("/"++kind))
def target (base : String) (rel : Node) : Except String String := do
  if localAttr rel "TargetMode" == "External" then throw "External workbook parts are not supported."
  partPath base (localAttr rel "Target")
def optionalXML (path part : String) : IO Node := do
  if ← zipHas path part then xml path part else pure default

def textContent (n : Node) : String := String.join (n.children.toList.map fun c =>
  if c.tag == "x:t" then c.text else if c.tag == "x:r" then String.join ((descendants c "x:t").map (·.text)) else "")
def literalText (s : String) : String :=
  if s.startsWith "'" || (trim s).startsWith "=" || (MathFunctions.literal (trim s)).isSome then "'"++s else s

def color (n : Node) (fallback : String) : String :=
  let rgb := localAttr n "rgb"
  let value := "#" ++ (if rgb.length == 8 then rgb.drop 2 |>.toString else rgb)
  if validColor value then value else fallback

def xfs (root : Node) : Array Node := ((descendants root "x:cellXfs").headD default).children

-- Only calendar dates need epoch conversion. Use the same mapping in both
-- directions so times keep their precision and elapsed hours survive a save.
def builtInTimes : List (Nat × String) :=
  [(18, "h:mm am/pm"), (19, "h:mm:ss am/pm"), (20, "h:mm"), (21, "h:mm:ss"),
   (45, "mm:ss"), (46, "[h]:mm:ss"), (47, "mmss.0")]

def numFormat (root : Node) (id : Nat) : String := Id.run do
  if id == 0 then return "general"
  if [14,15,16,17,22].contains id then return "date"
  if let some (_, fmt) := builtInTimes.find? (·.1 == id) then return fmt
  if [9,10].contains id then return "percent"
  if [5,6,7,8,44].contains id then return "currency"
  if [12,13].contains id then return "fraction"
  if id == 11 then return "scientific"
  let fmt := ((descendants root "x:numFmt").find? (fun n => localAttr n "numFmtId" == toString id)).getD default
  let code := (localAttr fmt "formatCode").toLower
  -- LibreOffice and Numbers write General (and plain Text) as a custom format.
  if code == "general" || code == "@" then return "general"
  if isTimeFormat code then return code
  if code.contains 'y' || code.contains 'd' then return "date"
  if code.contains '%' then return "percent"
  if code.contains '$' then return "currency"
  return "number"

def readStyle (root : Node) (index cell : Nat) : Except String CellStyle := do
  let styles := xfs root
  if styles.isEmpty && index == 0 then return {cell:=cell}
  let some xf := styles[index]? | throw "Invalid Excel cell style index."
  let fonts := ((descendants root "x:fonts").headD default).children
  let f := fonts[(localAttr xf "fontId" "0").toNat?.getD 0]?.getD default
  let one := fun tag => (descendants f ("x:"++tag)).headD default
  let on := fun tag => !(descendants f ("x:"++tag)).isEmpty && !["0","false","none"].contains (localAttr (one tag) "val" "1")
  let name := localAttr (one "name") "val" "Helvetica"
  let size := (MathFunctions.literal (localAttr (one "sz") "val" "13")).getD 13
  let fills := ((descendants root "x:fills").headD default).children
  let fill := fills[(localAttr xf "fillId" "0").toNat?.getD 0]?.getD default
  let fg := color (one "color") "#202124"
  let bg := color ((descendants fill "x:fgColor").headD default) "#ffffff"
  return {cell:=cell,bold:=on "b",italic:=on "i",underline:=on "u",strike:=on "strike",foreground:=fg,background:=bg,fontFamily:=name,fontSize:=max 6 (min 96 size.floor.toNat),numberFormat:=numFormat root ((localAttr xf "numFmtId" "0").toNat?.getD 0)}

-- Rewrite function tokens only, preserving quoted text and sheet names.
def mapFormula (formula : String) (importing : Bool) : String :=
  match Phase2.tokens formula with
  | .error _ => formula
  | .ok words =>
    let mapped := words.toArray.mapIdx fun i word =>
      if words[i+1]? != some "(" then word
      else if importing && word.startsWith "_xlfn." then
        let name := (word.drop 6).toString
        if name.startsWith "_xlws." then (name.drop 6).toString else name
      else if !importing && word.toUpper == "SAVERAGE" then "AVERAGE" else word
    if mapped.toList == words then formula else String.join mapped.toList

/-- A sheet of an .xlsx file. `ownFile` says that LeanCalc wrote the file, so that the
dimension at its top gives the sheet's rows (`sheetXML`). -/
def decodeSheet (root styles : Node) (strings : Array String) (name : String) (date1904 : Bool) (ownFile : Bool := false) : Except String NamedSheet := do
  if root.tag != "x:worksheet" then throw "Unsupported Excel sheet type."
  let mut cells := Sheet.blank maxCells
  let mut seen := Std.HashSet.emptyWithCapacity
  let mut formats := #[]
  let mut shared : List (String × Nat × String) := []
  -- Shared formula anchors need not precede dependent cells in XML order.
  for c in descendants root "x:c" do
    let f := (descendants c "x:f").headD default
    if localAttr f "t" == "shared" && f.text != "" then
      if let some r := parseRef (localAttr c "r") then shared := (localAttr f "si",r.row*26+r.col,"="++mapFormula f.text true)::shared
  for c in descendants root "x:c" do
    let v := ((descendants c "x:v").headD default).text
    let f := (descendants c "x:f").headD default
    let inlineText := textContent ((descendants c "x:is").headD default)
    let meaningful := v != "" || inlineText != "" || !(descendants c "x:f").isEmpty
    let ref := parseRef (localAttr c "r")
    if ref.isNone && meaningful then throw s!"This workbook contains data beyond column Z or row {countText maxRows}."
    if let some r := ref then
      let i := r.row*26+r.col
      if seen.contains i then throw "Duplicate Excel cell address."
      seen := seen.insert i
      let st ← readStyle styles ((localAttr c "s" "0").toNat?.getD 0) i
      let raw ← if !(descendants c "x:f").isEmpty then do
        if f.text != "" then pure ("="++mapFormula f.text true)
        else if localAttr f "t" == "shared" then
          let some (_,anchor,formula) := shared.find? (fun p => p.1 == localAttr f "si") | throw "Missing shared-formula anchor."
          pure (shiftFormula formula (Int.ofNat r.row-Int.ofNat (anchor/26)) (Int.ofNat r.col-Int.ofNat (anchor%26)))
        else throw "Unsupported empty Excel formula."
      else match localAttr c "t" with
        | "s" =>
          let some n := v.toNat? | throw "Invalid shared string index."
          let some text := strings[n]? | throw "Shared string index is outside the string table."
          pure (literalText text)
        | "inlineStr" => pure (literalText inlineText)
        | "str" => pure (literalText v)
        | "b" => if v == "1" then pure "=TRUE" else pure "=FALSE"
        | "e" => pure ("="++v)
        | "d" => throw "ISO-date cells require conversion to numeric Excel dates."
        | _ =>
          if st.numberFormat == "date" && v != "" then
            let some q := MathFunctions.literal v | throw "Invalid Excel date."
            if !date1904 && q >= 60 && q < 61 then throw "Excel's fictitious 1900-02-29 cannot be represented."
            pure (MathFunctions.display (if date1904 then q+1462 else if q < 60 then q+1 else q))
          else pure v
      if !validCell raw then throw "An Excel cell exceeds LeanCalc's text limit."
      cells := put cells i raw
      if localAttr c "s" != "" then formats := formats.push st
  let mut columns := #[]
  for c in descendants root "x:col" do
    let first := (localAttr c "min" "1").toNat?.getD 1
    let last := (localAttr c "max" "1").toNat?.getD 1
    let width := ((MathFunctions.literal (localAttr c "width" "14.3")).getD 14*7+5+mkRat 1 2).floor.toNat
    let xf := (xfs styles)[(localAttr c "style" "0").toNat?.getD 0]?.getD default
    let alignment := localAttr ((descendants xf "x:alignment").headD default) "horizontal"
    for col in [first-1:min last 26] do
      columns := columns.push {column:=col,width:=max 35 (min 600 width),alignment:=if alignment == "center" then "center" else if alignment == "right" then "e" else "w"}
  -- The sheet has the rows its cells and formats need, and at least `rowCount`. In a file
  -- LeanCalc wrote, it also has the rows the dimension gives; a dimension past row `maxRows`
  -- is not read. Other programs' dimensions are not read either.
  let dimension := localAttr ((root.children.find? (·.tag == "x:dimension")).getD default) "ref"
  let saved := if ownFile then (((dimension.splitOn ":").getLast?.bind parseRef).map (·.row+1)).getD 0 else 0
  let used := formats.foldl (fun n st => max n (st.cell/26+1)) (cells.entries.foldl (fun n i _ => max n (i/26+1)) saved)
  return {name:=name,cells:=cells.extract 0 ((max rowCount used)*26),styles:=formats,columns:=columns}

/-- The part that marks a file LeanCalc wrote: "LeanCalc-1" when the workbook began in
LeanCalc, "Foreign-original" when it was opened from another program's file. -/
def marker := "LeanCalc/creator.txt"

def read (path : String) : IO (Book × Nat) := do
  let package ← xml path "_rels/.rels"
  let some main := relationship package "officeDocument" | throw <| IO.userError "Missing Excel workbook relationship."
  let part ← IO.ofExcept (target "" main)
  let root ← xml path part
  if root.tag != "x:workbook" then throw <| IO.userError "Not an Excel workbook."
  let rels ← xml path (relPart part)
  let styles ← match relationship rels "styles" with
    | some r => xml path (← IO.ofExcept (target part r))
    | none => pure default
  let strings ← match relationship rels "sharedStrings" with
    | some r => do
      let tree ← xml path (← IO.ofExcept (target part r))
      pure (((descendants tree "x:si").map textContent).toArray)
    | none => pure #[]
  let date1904 := ["1","true"].contains (localAttr ((descendants root "x:workbookPr").headD default) "date1904")
  let own ← try zipHas path marker catch _ => pure false
  let mut book := #[]
  for s in descendants root "x:sheet" do
    let some rel := (descendants rels "rel:Relationship").find? (fun r => localAttr r "Id" == attr s "r:id") | throw <| IO.userError "Missing worksheet relationship."
    let sheet ← xml path (← IO.ofExcept (target part rel))
    book := book.push (← IO.ofExcept (decodeSheet sheet styles strings (localAttr s "name") date1904 own))
  discard <| IO.ofExcept (validateBook book)
  let active := (localAttr ((descendants root "x:workbookView").headD default) "activeTab" "0").toNat?.getD 0
  return (book,min active (book.size-1))

def styleList (book : Book) : Array CellStyle := Id.run do
  let mut styles := #[{cell:=0 : CellStyle}]
  for s in book do
    for st in s.styles do
      let st := {st with cell:=0}
      if !styles.contains st then styles := styles.push st
  return styles

def formatId (format : String) : Nat := match format with
  | "number" => 4 | "percent" => 10 | "currency" => 164 | "date" => 165
  | "fraction" => 12 | "scientific" => 11
  | "hh:mm" => 166 | "hh:mm:ss" => 167
  | _ => ((builtInTimes.find? (·.2 == format)).map Prod.fst).getD 0

def stylesXML (styles : Array CellStyle) : String := Id.run do
  let mut out := "<?xml version=\"1.0\" encoding=\"UTF-8\"?><styleSheet xmlns=\"http://schemas.openxmlformats.org/spreadsheetml/2006/main\"><numFmts count=\"4\"><numFmt numFmtId=\"164\" formatCode=\"$#,##0.00\"/><numFmt numFmtId=\"165\" formatCode=\"yyyy-mm-dd\"/><numFmt numFmtId=\"166\" formatCode=\"hh:mm\"/><numFmt numFmtId=\"167\" formatCode=\"hh:mm:ss\"/></numFmts><fonts count=\""++toString styles.size++"\">"
  for st in styles do
    out := out ++ "<font><name val=\""++escape (Presentation.fontName st.fontFamily)++"\"/><sz val=\""++toString st.fontSize++"\"/><color rgb=\"FF"++(st.foreground.drop 1).toString++"\"/>"++(if st.bold then "<b/>" else "")++(if st.italic then "<i/>" else "")++(if st.underline then "<u/>" else "")++(if st.strike then "<strike/>" else "")++"</font>"
  out := out ++ "</fonts><fills count=\""++toString (styles.size+2)++"\"><fill><patternFill patternType=\"none\"/></fill><fill><patternFill patternType=\"gray125\"/></fill>"
  -- A white background is written as no fill, so that other programs still draw their grid lines.
  for st in styles do out := out ++ (if st.background.toLower == "#ffffff" then "<fill><patternFill patternType=\"none\"/></fill>" else "<fill><patternFill patternType=\"solid\"><fgColor rgb=\"FF"++(st.background.drop 1).toString++"\"/><bgColor indexed=\"64\"/></patternFill></fill>")
  out := out ++ "</fills><borders count=\"1\"><border><left/><right/><top/><bottom/><diagonal/></border></borders><cellStyleXfs count=\"1\"><xf numFmtId=\"0\" fontId=\"0\" fillId=\"0\" borderId=\"0\"/></cellStyleXfs><cellXfs count=\""++toString (styles.size*3+3)++"\">"
  for i in [:styles.size] do
    for align in ["left","center","right"] do
      out := out ++ "<xf numFmtId=\""++toString (formatId styles[i]!.numberFormat)++"\" fontId=\""++toString i++"\" fillId=\""++toString (if styles[i]!.background.toLower == "#ffffff" then 0 else i+2)++"\" borderId=\"0\" xfId=\"0\" applyFont=\"1\" applyFill=\""++(if styles[i]!.background.toLower == "#ffffff" then "0" else "1")++"\" applyNumberFormat=\"1\" applyAlignment=\"1\"><alignment horizontal=\""++align++"\"/></xf>"
  for a in ["left","center","right"] do out := out ++ "<xf numFmtId=\"0\" fontId=\"0\" fillId=\"0\" borderId=\"0\" xfId=\"0\" applyAlignment=\"1\"><alignment horizontal=\""++a++"\"/></xf>"
  return out ++ "</cellXfs><cellStyles count=\"1\"><cellStyle name=\"Normal\" xfId=\"0\" builtinId=\"0\"/></cellStyles></styleSheet>"

def sheetXML (book : Book) (si : Nat) (styles : Array CellStyle) : Except String String := do
  let s := book[si]!
  let values := Incremental.forValues book
  let rect := s.styles.foldl (fun r st => {r with bottom:=max r.bottom (st.cell/26),right:=max r.right (st.cell%26)}) (Presentation.usedRect s.cells)
  -- A sheet of more than `rowCount` rows records all its rows in the dimension, so that
  -- LeanCalc opens the file again with them (`decodeSheet`).
  let rows := s.cells.size/26
  let last := if rows > rowCount then max rect.bottom (rows-1) else rect.bottom
  let mut out := "<?xml version=\"1.0\" encoding=\"UTF-8\"?><worksheet xmlns=\"http://schemas.openxmlformats.org/spreadsheetml/2006/main\"><dimension ref=\"A1:"++address (last*26+rect.right)++"\"/>"
  if !s.columns.isEmpty then out := out ++ "<cols>"
  for c in s.columns do
    out := out ++ "<col min=\""++toString (c.column+1)++"\" max=\""++toString (c.column+1)++"\" width=\""++MathFunctions.floatText (MathFunctions.asFloat (mkRat (Int.ofNat (c.width-5)) 7))++"\" customWidth=\"1\" style=\""++toString (styles.size*3+(if c.alignment == "center" then 1 else if c.alignment == "e" then 2 else 0))++"\"/>"
  out := out ++ (if s.columns.isEmpty then "" else "</cols>") ++ "<sheetData>"
  for row in [:rect.bottom+1] do
    out := out ++ "<row r=\""++toString (row+1)++"\">"
    for col in [:rect.right+1] do
      let i := row*26+col
      let raw := s.cells[i]!
      let st := Presentation.styleAt s i
      let align := (s.columns.find? (·.column == col)).map (·.alignment) |>.getD "w"
      let style := (styles.toList.idxOf {st with cell:=0})*3 + (if align == "center" then 1 else if align == "e" then 2 else 0)
      if raw != "" || s.styles.any (·.cell == i) then
        let head := "<c r=\""++address i++"\" s=\""++toString style++"\""
        let formula := (trim raw).startsWith "="
        let f := if formula then "<f>"++escape (mapFormula ((trim raw).drop 1 |>.toString) false)++"</f>" else ""
        if raw == "" then out := out ++ head ++ "/>"
        else match cellValue values si i with
          | .ok (.number q) =>
            let q := if st.numberFormat == "date" && q < 61 then q-1 else q
            let n := MathFunctions.floatText (MathFunctions.asFloat q)
            if (MathFunctions.literal n).isNone then throw "A value is outside Excel's numeric range."
            out := out ++ head++">"++f++"<v>"++n++"</v></c>"
          | .ok (.text text) =>
            out := out ++ head ++ (if formula then " t=\"str\">"++f++"<v>"++escape text++"</v></c>" else " t=\"inlineStr\"><is><t xml:space=\"preserve\">"++escape text++"</t></is></c>")
          | .error error =>
            let error := if ["#REF!","#DIV/0!","#VALUE!","#NAME?","#NUM!","#N/A","#NULL!"].contains error then error else "#VALUE!"
            out := out ++ head ++ " t=\"e\">"++f++"<v>"++escape error++"</v></c>"
    out := out ++ "</row>"
  return out ++ "</sheetData></worksheet>"

def createdHere (path : String) : IO Bool := do
  if ← zipHas path marker then return (← zipText path marker) == "LeanCalc-1"
  return false

def bytes (book : Book) (active : Nat) (created : Bool := true) : IO ByteArray := IO.FS.withTempDir fun dir => do
  discard <| IO.ofExcept (validateBook book)
  for folder in ["_rels","xl/_rels","xl/worksheets","docProps","LeanCalc"] do IO.FS.createDirAll (dir / folder)
  let mut types := "<?xml version=\"1.0\"?><Types xmlns=\"http://schemas.openxmlformats.org/package/2006/content-types\"><Default Extension=\"rels\" ContentType=\"application/vnd.openxmlformats-package.relationships+xml\"/><Default Extension=\"xml\" ContentType=\"application/xml\"/><Default Extension=\"txt\" ContentType=\"text/plain\"/><Override PartName=\"/xl/workbook.xml\" ContentType=\"application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml\"/><Override PartName=\"/xl/styles.xml\" ContentType=\"application/vnd.openxmlformats-officedocument.spreadsheetml.styles+xml\"/></Types>"
  let mut wb := "<?xml version=\"1.0\"?><workbook xmlns=\"http://schemas.openxmlformats.org/spreadsheetml/2006/main\" xmlns:r=\"http://schemas.openxmlformats.org/officeDocument/2006/relationships\"><bookViews><workbookView activeTab=\""++toString active++"\"/></bookViews><sheets>"
  let mut rels := "<?xml version=\"1.0\"?><Relationships xmlns=\"http://schemas.openxmlformats.org/package/2006/relationships\"><Relationship Id=\"styles\" Type=\"http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles\" Target=\"styles.xml\"/>"
  let styles := styleList book
  for i in [:book.size] do
    let n := toString (i+1)
    types := types.replace "</Types>" ("<Override PartName=\"/xl/worksheets/sheet"++n++".xml\" ContentType=\"application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml\"/></Types>")
    wb := wb++"<sheet name=\""++escape book[i]!.name++"\" sheetId=\""++n++"\" r:id=\"sheet"++n++"\"/>"
    rels := rels++"<Relationship Id=\"sheet"++n++"\" Type=\"http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet\" Target=\"worksheets/sheet"++n++".xml\"/>"
    IO.FS.writeFile (dir / ("xl/worksheets/sheet"++n++".xml")) (← IO.ofExcept (sheetXML book i styles))
  IO.FS.writeFile (dir / "[Content_Types].xml") types
  IO.FS.writeFile (dir / "_rels/.rels") "<?xml version=\"1.0\"?><Relationships xmlns=\"http://schemas.openxmlformats.org/package/2006/relationships\"><Relationship Id=\"workbook\" Type=\"http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument\" Target=\"xl/workbook.xml\"/></Relationships>"
  IO.FS.writeFile (dir / "xl/workbook.xml") (wb++"</sheets><calcPr calcId=\"0\" fullCalcOnLoad=\"1\"/></workbook>")
  IO.FS.writeFile (dir / "xl/_rels/workbook.xml.rels") (rels++"</Relationships>")
  IO.FS.writeFile (dir / "xl/styles.xml") (stylesXML styles)
  IO.FS.writeFile (dir / marker) (if created then "LeanCalc-1" else "Foreign-original")
  if System.Platform.isOSX then
    let result ← IO.Process.output {cmd:="/usr/bin/zip",args:=#["-X","-q","-r","book.xlsx","[Content_Types].xml","_rels","xl","LeanCalc"],cwd:=some dir}
    if result.exitCode != 0 then throw <| IO.userError ("Excel packaging failed: "++result.stderr)
  else
    zipWrite dir.toString "book.xlsx" #[] #["[Content_Types].xml","_rels","xl","LeanCalc"]
  IO.FS.readBinFile (dir / "book.xlsx")
end Excel
