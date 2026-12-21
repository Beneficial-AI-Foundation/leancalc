import CODE.Features
namespace Presentation
open Lean Phase2

def styleAt (s : NamedSheet) (i : Nat) : CellStyle :=
  (s.styles.find? (·.cell == i)).getD {cell:=i}
def fontName (name : String) : String :=
  if name == "serif" then "Times" else if name == "mono" then "Menlo" else if name == "default" then "Helvetica" else name

def fixed (q : Rat) (digits : Nat := 2) : String := Id.run do
  let scaled := ((MathFunctions.absQ q)*Rat.ofInt (Int.ofNat (10^digits))+mkRat 1 2).floor.toNat
  let text := toString scaled
  let padded := String.ofList (List.replicate (digits+1-text.length) '0') ++ text
  let cs := padded.toList
  return (if q < 0 && scaled != 0 then "-" else "") ++ String.ofList (cs.take (cs.length-digits)) ++
    (if digits == 0 then "" else "." ++ String.ofList (cs.drop (cs.length-digits)))
/-- The digits of a whole number with a comma between each group of three. -/
def groupThousands (digits : String) : String :=
  let cs := digits.toList
  String.ofList ((List.range cs.length).foldr (fun k acc =>
    (if k != 0 && (cs.length-k)%3 == 0 then [',', cs[k]!] else [cs[k]!]) ++ acc) [])
/-- A fixed-point number with its whole part grouped in thousands, as in 1,234.50. -/
def fixedGrouped (q : Rat) (digits : Nat := 2) : String :=
  let text := fixed (MathFunctions.absQ q) digits
  let whole := (text.splitOn ".").head!
  (if (fixed q digits).startsWith "-" then "-" else "") ++ groupThousands whole ++ (text.drop whole.length).toString
/-- Round only the display, at the precision of the format. Clock hours wrap
at midnight, whereas bracketed hours count the full elapsed duration. -/
def formattedTime (fmt : String) (q : Rat) : String := Id.run do
  let pad := fun (n : Nat) => (if n < 10 then "0" else "") ++ toString n
  let tenths := fmt == "mmss.0"
  let seconds := fmt.contains "ss"
  let perMinute : Nat := if tenths then 600 else if seconds then 60 else 1
  let ticks := (MathFunctions.absQ q * Rat.ofInt (1440 * Int.ofNat perMinute) + mkRat 1 2).floor.toNat
  let sign := if q < 0 && ticks != 0 then "-" else ""
  let minutes := ticks / perMinute
  let mm := pad (minutes % 60)
  if tenths then return sign ++ mm ++ pad (ticks / 10 % 60) ++ "." ++ toString (ticks % 10)
  let ss := if seconds then ":" ++ pad (ticks % 60) else ""
  if fmt == "mm:ss" then return sign ++ mm ++ ss
  let hours := minutes / 60
  let clock := hours % 24
  let ampm := fmt.endsWith "am/pm"
  let hh := if fmt == "[h]:mm:ss" then toString hours
    else if ampm then toString ((clock + 11) % 12 + 1)
    else if fmt.startsWith "hh" then pad clock else toString clock
  let suffix := if !ampm then "" else if clock < 12 then " AM" else " PM"
  return sign ++ hh ++ ":" ++ mm ++ ss ++ suffix

def formatted (s : NamedSheet) (i : Nat) (value : String) : String := Id.run do
  let fmt := (styleAt s i).numberFormat
  if fmt == "general" || s.cells[i]!.startsWith "'" then return value
  let parsed := match value.splitOn "/" with
    | [a,b] => do
      let x ← MathFunctions.literal a
      let y ← MathFunctions.literal b
      if y == 0 then none else some (x/y)
    | _ => MathFunctions.literal value
  let some q := parsed | return value
  if isTimeFormat fmt then return formattedTime fmt q
  return match fmt with
    | "date" =>
      -- A time of day is a fraction of a day; the date is the whole part.
      let day := q.floor + calendarOffset s.date1904
      if day < 2 || day > dateSerial 9999 12 31 then "#NUM!" else
      let (y,m,d) := serialDate day.toNat
      let pad := fun n => (if n < 10 then "0" else "") ++ toString n
      toString y ++ "-" ++ pad m ++ "-" ++ pad d
    | "number" => fixed q
    | "currency" => (if (fixed q).startsWith "-" then "-$" else "$") ++ fixedGrouped (MathFunctions.absQ q)
    | "percent" => fixed (q*100) ++ "%"
    | "fraction" => toString q
    | "scientific" => MathFunctions.floatText (MathFunctions.asFloat q)
    | _ => value

/-- What a cell shows on screen and in printed output, given its calculated
text. Number formats are applied to the exact value. In the General format a
calculated number that is not a finite decimal is rounded for display. -/
def shownFrom (b : Book) (si i : Nat) (plain : String) : String :=
  let s := b[si]!
  if (styleAt s i).numberFormat == "general" && plain.contains '/' && (trim s.cells[i]!).startsWith "=" then
    cellGeneral b si i
  else formatted s i plain
/-- What a cell shows on screen and in printed output. -/
def shown (b : Book) (si i : Nat) : String := shownFrom b si i (cellDisplay b si i)

def formatCells (m : Model) (rect : Rect) (format : String) : Model := Id.run do
  let s := m.book[m.active]!
  let mut styles := s.styles
  let anchor := styleAt s (rect.top*26+rect.left)
  for i in rect.indices do
    let previous := styleAt s i
    let next := if format == "bold" then {previous with bold:=!anchor.bold}
      else if format == "italic" then {previous with italic:=!anchor.italic}
      else if format == "underline" then {previous with underline:=!anchor.underline}
      else if format == "strike" then {previous with strike:=!anchor.strike}
      else if format.startsWith "textcolor:" then {previous with foreground:=format.drop 10 |>.toString}
      else if format.startsWith "fillcolor:" then {previous with background:=format.drop 10 |>.toString}
      else if ["wrap","clip","overflow"].contains format then {previous with textLayout:=format}
      else if format == "clearformat" then {cell:=i}
      else if format.startsWith "font:" then {previous with fontFamily:=format.drop 5 |>.toString}
      else if format.startsWith "size:" then {previous with fontSize:=(format.drop 5 |>.toString.toNat?).getD 13}
      else {previous with numberFormat:=format}
    styles := (styles.filter (·.cell != i)).push next
  return updateBook m (m.book.set! m.active {s with styles:=styles}) m.active

def columnStyle (m : Model) (column : Nat) (width : Nat) (alignment : String) : Model :=
  let s := m.book[m.active]!
  let columns := (s.columns.filter (·.column != column)).push {column:=column,width:=width,alignment:=alignment}
  updateBook m (m.book.set! m.active {s with columns:=columns}) m.active

def usedRect (s : Sheet) : Rect := Id.run do
  let mut bottom := 0
  let mut right := 0
  for (i,_) in s.entries.toList do
    if s[i]! != "" then bottom := max bottom (i/26); right := max right (i%26)
  return {top:=0,left:=0,bottom:=bottom,right:=right}

/-- Does this cell match the search text? Either what is stored in it or what
it shows contains the text, ignoring upper and lower case. -/
def matchesQuery (m : Model) (query : String) (i : Nat) : Bool :=
  (m.sheet[i]!.toLower.splitOn query.toLower).length > 1 ||
  ((cellDisplay m.book m.active i).toLower.splitOn query.toLower).length > 1

/-- The order in which Find looks at the cells: every cell of the sheet once,
starting just after `afterCell` and wrapping round at the end. -/
def findOrder (size afterCell : Nat) : List Nat :=
  (List.range size).map fun k => (afterCell+k+1) % size

/-- The first matching cell after `afterCell`, if any cell matches. -/
def findCell (m : Model) (query : String) (afterCell : Nat) : Option Nat :=
  if query == "" then none else (findOrder m.sheet.size afterCell).find? (matchesQuery m query)

def compareValue (a b : Except String Value) : Ordering :=
  match a,b with
  | .ok (.number x),.ok (.number y) => if x < y then .lt else if x > y then .gt else .eq
  | .ok (.number _),_ => .lt
  | _,.ok (.number _) => .gt
  | _,_ =>
    let text := fun v => match v with | .ok (.text s) => s.toLower | .error e => e | _ => ""
    compare (text a) (text b)

def sortRows (m : Model) (rect : Rect) (column : Nat) (descending : Bool) : Except String Model := do
  if rect.bottom <= rect.top then throw "Select at least two rows to sort."
  if column < rect.left || column > rect.right then throw "Sort column is outside the selection."
  let rows := (List.range (rect.bottom-rect.top+1)).map (·+rect.top)
  let values := Incremental.forValues m.book
  let keyed := rows.map fun r => (r, trim m.sheet[r*26+column]! == "", cellValue values m.active (r*26+column))
  let ordered := keyed.mergeSort fun a b =>
    if a.2.1 != b.2.1 then !a.2.1
    else let c := compareValue a.2.2 b.2.2
         if descending then c != .lt else c != .gt
  let originalStyles := m.book[m.active]!.styles
  let mut styles := originalStyles.filter (fun st => !rect.contains st.cell)
  let mut next := m.sheet
  for (target,source) in rows.zip ordered do
    for col in [rect.left:rect.right+1] do
      if let some st := originalStyles.find? (·.cell == source.1*26+col) then
        styles := styles.push {st with cell:=target*26+col}
      next := put next (target*26+col) (shiftFormula m.sheet[source.1*26+col]! (Int.ofNat target-Int.ofNat source.1) 0)
  let b := m.book.set! m.active {m.book[m.active]! with cells:=next,styles:=styles}
  validateBook b
  return updateBook m b m.active

def transferStyles (next : Model) (source : Book) (sourceSheet : Nat) (rect : Rect) (dest : Nat) (cut : Bool) (before : Option Model := none) : Model := Id.run do
  let target := next.active
  let targetRect := {top:=dest/26,left:=dest%26,bottom:=dest/26+rect.bottom-rect.top,right:=dest%26+rect.right-rect.left : Rect}
  let mut b := next.book
  if cut then
    b := b.set! sourceSheet {b[sourceSheet]! with styles:=b[sourceSheet]!.styles.filter (fun st => !rect.contains st.cell)}
  let mut styles := b[target]!.styles.filter (fun st => !targetRect.contains st.cell)
  for st in source[sourceSheet]!.styles do
    if rect.contains st.cell then
      let i := (dest/26+st.cell/26-rect.top)*26+dest%26+st.cell%26-rect.left
      styles := styles.push {st with cell:=i}
  b := b.set! target {b[target]! with styles:=styles}
  return match before with | some m => updateBook m b next.active | none => {next with book:=b}

-- Repeat cell styles with the same tiling as pasteSelection, reading from
-- the immutable clipboard snapshot even when source and destination overlap.
def transferRepeatedStyles (next before : Model) (source : Book) (sourceSheet : Nat) (sourceRect targetRect : Rect) : Model := Id.run do
  let original := source[sourceSheet]!.styles.filter (fun st => sourceRect.contains st.cell)
  let mut styles := next.book[next.active]!.styles.filter (fun st => !targetRect.contains st.cell)
  let height := sourceRect.bottom-sourceRect.top+1
  let width := sourceRect.right-sourceRect.left+1
  for row in [0:(targetRect.bottom-targetRect.top+1)/height] do
    for col in [0:(targetRect.right-targetRect.left+1)/width] do
      for st in original do
        let cell := (targetRect.top+row*height+st.cell/26-sourceRect.top)*26 + targetRect.left+col*width+st.cell%26-sourceRect.left
        styles := styles.push {st with cell:=cell}
  return updateBook before (next.book.set! next.active {next.book[next.active]! with styles:=styles}) next.active

def filterRows (m : Model) (column : Nat) (query : String) : List Nat :=
  let values := Incremental.forValues m.book
  (List.range (m.sheet.size/26)).filter fun row => query == "" ||
    (((cellDisplay values m.active (row*26+column)).toLower).splitOn query.toLower).length > 1

def htmlEscape (s : String) : String :=
  s.replace "&" "&amp;" |>.replace "<" "&lt;" |>.replace ">" "&gt;" |>.replace "\"" "&quot;"

def cssFont (name : String) : String :=
  "&quot;" ++ htmlEscape ((fontName name).replace "\\" "\\\\" |>.replace "\"" "\\\"") ++ "&quot;"

def printHTML (m : Model) : String := Id.run do
  let values := Incremental.forValues m.book
  let rect := usedRect m.sheet
  let mut html := "<!doctype html><html lang=\"en\"><meta charset=\"utf-8\"><title>" ++ htmlEscape m.book[m.active]!.name ++ "</title><style>body{font:12px -apple-system,sans-serif;color:#222}table{border-collapse:collapse}td,th{border:1px solid #ccc;padding:4px 8px;white-space:pre-wrap}th{background:#eee}@page{size:landscape;margin:12mm}@media print{thead{display:table-header-group}tr{break-inside:avoid}}</style><h1>" ++ htmlEscape m.book[m.active]!.name ++ "</h1><table><thead><tr><th></th>"
  for col in [:rect.right+1] do html := html ++ "<th>" ++ String.singleton (Char.ofNat (65+col)) ++ "</th>"
  html := html ++ "</tr></thead><tbody>"
  for row in [:rect.bottom+1] do
    html := html ++ "<tr><th>" ++ toString (row+1) ++ "</th>"
    for col in [:rect.right+1] do
      let st := styleAt m.book[m.active]! (row*26+col)
      let family := cssFont st.fontFamily
      html := html ++ "<td style=\"background:" ++ (let c := Features.colorAt values m.active (row*26+col); if c == "" then st.background else c) ++ ";color:" ++ st.foreground ++ ";font-family:" ++ family ++ ";font-size:" ++ toString st.fontSize ++ "px;font-weight:" ++ (if st.bold then "bold" else "normal") ++ ";font-style:" ++ (if st.italic then "italic" else "normal") ++ ";text-decoration:" ++ (if st.underline && st.strike then "underline line-through" else if st.underline then "underline" else if st.strike then "line-through" else "none") ++ "\">" ++ htmlEscape (shown values m.active (row*26+col)) ++ "</td>"
    html := html ++ "</tr>"
  return html ++ "</tbody></table>" ++ Features.objectsHTML m
end Presentation
