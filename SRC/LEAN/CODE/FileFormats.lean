import CODE.Excel
import CODE.NativePersistence
namespace FileFormats
open Lean Phase2
@[extern "calc_pdf_bytes"] opaque pdfBytes (description : @& String) : IO ByteArray
-- Kept in sync with the checked-in script by the builder.
def numbersScript : String := "-- Inputs are argv data, never interpolated into AppleScript source.\n-- The caller passes a private temporary copy, never the user's open document.\non run argv\n    set sourceFile to POSIX file (item 1 of argv)\n    set outputFile to POSIX file (item 2 of argv)\n    set outputKind to item 3 of argv\n    with timeout of 120 seconds\n        tell application \"/Applications/Numbers.app\"\n            set convertedDocument to open sourceFile\n            try\n                if outputKind is \"numbers\" then\n                    save convertedDocument in outputFile\n                else\n                    export convertedDocument to outputFile as Microsoft Excel\n                end if\n                close convertedDocument saving no\n            on error errorMessage number errorNumber\n                try\n                    close convertedDocument saving no\n                end try\n                error errorMessage number errorNumber\n            end try\n        end tell\n    end timeout\nend run\n"
def extension (path : String) := ((path.toLower.splitOn ".").getLastD "")
def readable (path : String) := ["lcalc","csv","tsv","txt","ods","xlsx","numbers","xls"].contains (extension path)
def writable (path : String) := ["lcalc","csv","tsv","txt","ods","xlsx","numbers"].contains (extension path)
def textFormat (path : String) := ["csv","tsv","txt"].contains (extension path)
def fileTypes := "{{Spreadsheets} {.lcalc .xlsx .numbers .ods .csv .tsv .txt .xls}} {{All files} {*}}"
def saveTypes := "{{Spreadsheets} {.lcalc .xlsx .numbers .ods .csv .tsv .txt}} {{All files} {*}}"

def cleanCSV (text : String) : String := if text.startsWith "\uFEFF" then text.drop 1 |>.toString else text

def delimiterScore (text : String) (d : Char) : Nat :=
  match parseDelimited text d 1000 with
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
  else (text,if delimiterScore text ';' > delimiterScore text ',' then ';' else ',')

def convertNumbers (source destination kind : String) : IO Unit := do
  if !(← (System.FilePath.mk "/Applications/Numbers.app").pathExists) then
    throw <| IO.userError "Opening Numbers/legacy XLS files and saving Numbers files requires Apple Numbers in Applications. XLSX works without Numbers."
  let result ← IO.Process.output {cmd:="/usr/bin/osascript",args:=#["-e",numbersScript,source,destination,kind]}
  if result.exitCode != 0 then throw <| IO.userError ("Numbers conversion failed. Check that Numbers can launch on this Mac. Allow LeanCalc to control Numbers in System Settings > Privacy & Security > Automation if requested. "++result.stderr)

structure Opened where
  book : Book
  active : Nat := 0
  delimiter : Char := ','

def read (path : String) (bytes : ByteArray) : IO Opened := do
  if !readable path then throw <| IO.userError "Unsupported spreadsheet filename extension."
  let ext := extension path
  if ext == "lcalc" then
    let (book,active) ← IO.ofExcept (NativePersistence.decodeBytes bytes)
    return {book,active}
  if textFormat path then
    let some text := String.fromUTF8? bytes | throw <| IO.userError "Text spreadsheets must be UTF-8."
    let (text,delimiter) := if ext == "csv" then csvInput text else (cleanCSV text,'\t')
    let m : Model := {book:=singleBook (Sheet.blank 26000)}
    let m ← IO.ofExcept (importCSV m text delimiter)
    return {book:=m.book,delimiter}
  IO.FS.withTempDir fun dir => do
    let input := dir / ("input."++ext)
    IO.FS.writeBinFile input bytes
    if ext == "ods" then return {book:=← OpenDocument.read input.toString}
    if ext == "xlsx" then
      let (book,active) ← Excel.read input.toString
      return {book,active}
    if ext == "numbers" || ext == "xls" then
      let converted := dir / "converted.xlsx"
      convertNumbers input.toString converted.toString "xlsx"
      let (book,active) ← Excel.read converted.toString
      return {book,active}
    throw <| IO.userError "Unsupported spreadsheet filename extension."

def isOurs (path : String) : IO Bool := do
  if !["xlsx","numbers"].contains (extension path) then return true
  try Excel.createdHere path catch _ => pure false

def needsForeignWarning (path : String) (present ours : Bool) :=
  present && !ours && ["xlsx","numbers"].contains (extension path)

def lossy (m : Model) (path : String) : Bool :=
  if textFormat path then m.book.size > 1 ||
    m.book.any (fun s => !s.styles.isEmpty || !s.columns.isEmpty || !s.objects.isEmpty || s.cells.any (fun v => (trim v).startsWith "="))
  else (["xlsx","numbers"].contains (extension path) && m.book.any (fun s => !s.objects.isEmpty)) ||
    (extension path != "lcalc" && m.book.any (fun s => s.styles.any (·.textLayout != "clip")))

def bytes (m : Model) (path : String) (delimiter : Char) (created : Bool) : IO ByteArray := do
  match extension path with
  | "lcalc" => IO.ofExcept (NativePersistence.encodeChecked m.book m.active)
  | "csv" => pure (exportCSV m delimiter).toUTF8
  | "tsv" | "txt" => pure (exportCSV m '\t').toUTF8
  | "ods" => OpenDocument.bytes m.book
  | "xlsx" => Excel.bytes m.book m.active created
  | "numbers" => IO.FS.withTempDir fun dir => do
    let input := dir / "input.xlsx"
    let output := dir / "output.numbers"
    IO.FS.writeBinFile input (← Excel.bytes m.book m.active created)
    convertNumbers input.toString output.toString "numbers"
    IO.FS.createDirAll (dir / "LeanCalc")
    IO.FS.writeFile (dir / Excel.marker) (if created then "LeanCalc-1" else "Foreign-original")
    let result ← IO.Process.output {cmd:="/usr/bin/zip",args:=#["-X","-q","output.numbers",Excel.marker],cwd:=some dir}
    if result.exitCode != 0 then throw <| IO.userError "Numbers did not produce a single-file spreadsheet. Choose XLSX instead."
    IO.FS.readBinFile output
  | _ => throw <| IO.userError "Save as .lcalc, .xlsx, .numbers, .ods, .csv, .tsv or .txt. Legacy .xls is input only."

-- PDF contains the active sheet's displayed values and cell formatting.
def pdfDescription (m : Model) : Json := Id.run do
  let s := m.book[m.active]!
  let rect := Presentation.usedRect s.cells
  let mut rows := #[]
  for row in [:rect.bottom+1] do
    let mut cells := #[]
    for col in [:rect.right+1] do
      let i := row*26+col
      let style := Presentation.styleAt s i
      cells := cells.push (Json.mkObj [("text",toJson (Presentation.formatted s i (cellDisplay m.book m.active i))),
        ("style",toJson {style with fontFamily:=Presentation.fontName style.fontFamily})])
    rows := rows.push (toJson cells)
  return Json.mkObj [("title",toJson s.name),("rows",toJson rows),("columns",toJson s.columns)]

def pdf (m : Model) : IO ByteArray := pdfBytes (pdfDescription m).compress
end FileFormats
