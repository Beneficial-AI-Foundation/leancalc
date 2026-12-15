import CODE.Excel
/-!
# Converters for other programs' file formats

These functions are not part of the engine. They use temporary files, the
`zip` program, an XML reader and, for Numbers and legacy XLS files, Apple
Numbers. The engine reaches them only through the `decodeForeign`,
`encodeForeign`, `createdHere` and `pdf` tools that `main` hands to the loop.
-/
namespace Converters
open Lean Phase2
@[extern "calc_pdf_bytes"] opaque pdfBytes (description : @& String) : IO ByteArray
-- Kept in sync with the checked-in script by the builder.
def numbersScript : String := "-- Inputs are argv data, never interpolated into AppleScript source.\n-- The caller passes a private temporary copy, never the user's open document.\non run argv\n    set sourceFile to POSIX file (item 1 of argv)\n    set outputFile to POSIX file (item 2 of argv)\n    set outputKind to item 3 of argv\n    -- Bug 13 of 12 December 2026: a Numbers that is waiting on a window of its own answers\n    -- nothing. Ask it one small question first, so that this is reported in seconds and\n    -- by name instead of as a two-minute timeout in the middle of the conversion.\n    try\n        with timeout of 15 seconds\n            tell application \"/Applications/Numbers.app\" to count documents\n        end timeout\n    on error errorMessage number errorNumber\n        if errorNumber is -1712 then\n            error \"Numbers is not responding. It may be waiting on a window of its own. Switch to Numbers, deal with it, and try again.\" number errorNumber\n        end if\n        error errorMessage number errorNumber\n    end try\n    with timeout of 120 seconds\n        tell application \"/Applications/Numbers.app\"\n            set convertedDocument to open sourceFile\n            try\n                if outputKind is \"numbers\" then\n                    save convertedDocument in outputFile\n                else\n                    -- Leave out Numbers' own \"Export Summary\" index sheet: it is not part of the document.\n                    try\n                        export convertedDocument to outputFile as Microsoft Excel with properties {exclude summary worksheet:true}\n                    on error\n                        export convertedDocument to outputFile as Microsoft Excel\n                    end try\n                end if\n                close convertedDocument saving no\n            on error errorMessage number errorNumber\n                try\n                    close convertedDocument saving no\n                end try\n                error errorMessage number errorNumber\n            end try\n        end tell\n    end timeout\nend run\n"

def convertNumbers (source destination kind : String) : IO Unit := do
  if !(← (System.FilePath.mk "/Applications/Numbers.app").pathExists) then
    throw <| IO.userError "Opening Numbers/legacy XLS files and saving Numbers files requires Apple Numbers in Applications. XLSX works without Numbers."
  let result ← IO.Process.output {cmd:="/usr/bin/osascript",args:=#["-e",numbersScript,source,destination,kind]}
  if result.exitCode != 0 then throw <| IO.userError ("Numbers conversion failed. Check that Numbers can launch on this Mac. Allow LeanCalc to control Numbers in System Settings > Privacy & Security > Automation if requested. "++result.stderr)

/-- The workbook in an ODS, XLSX, Numbers or XLS file's contents. -/
def decode (ext : String) (bytes : ByteArray) : IO (Book × Nat) :=
  IO.FS.withTempDir fun dir => do
    let input := dir / ("input."++ext)
    IO.FS.writeBinFile input bytes
    if ext == "ods" then return (← OpenDocument.read input.toString, 0)
    if ext == "xlsx" then return ← Excel.read input.toString
    if ext == "numbers" || ext == "xls" then
      let converted := dir / "converted.xlsx"
      convertNumbers input.toString converted.toString "xlsx"
      return ← Excel.read converted.toString
    throw <| IO.userError "Unsupported spreadsheet filename extension."

/-- The contents of an ODS, XLSX or Numbers file for a workbook. -/
def encode (ext : String) (book : Book) (active : Nat) (created : Bool) : IO ByteArray := do
  match ext with
  | "ods" => OpenDocument.bytes book
  | "xlsx" => Excel.bytes book active created
  | "numbers" => IO.FS.withTempDir fun dir => do
    let input := dir / "input.xlsx"
    let output := dir / "output.numbers"
    IO.FS.writeBinFile input (← Excel.bytes book active created)
    convertNumbers input.toString output.toString "numbers"
    IO.FS.createDirAll (dir / "LeanCalc")
    IO.FS.writeFile (dir / Excel.marker) (if created then "LeanCalc-1" else "Foreign-original")
    let result ← IO.Process.output {cmd:="/usr/bin/zip",args:=#["-X","-q","output.numbers",Excel.marker],cwd:=some dir}
    if result.exitCode != 0 then throw <| IO.userError "Numbers did not produce a single-file spreadsheet. Choose XLSX instead."
    IO.FS.readBinFile output
  | _ => throw <| IO.userError "Save as .lcalc, .xlsx, .numbers, .ods, .csv, .tsv or .txt. Legacy .xls is input only."

/-- Whether an XLSX or Numbers file carries LeanCalc's own marker. -/
def createdHere (path : String) : IO Bool := do
  try Excel.createdHere path catch _ => pure false
end Converters
