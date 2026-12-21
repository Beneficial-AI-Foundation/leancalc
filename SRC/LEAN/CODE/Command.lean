import CODE.View
open Lean Engine

def saveChecked (path : String) (expected : Option ByteArray) (sheet : Sheet) : Engine ByteArray := do
  if (← readOptional path) != expected then fail <| "File changed on disk. Use Save As to keep both versions."
  let bytes := (encode sheet).toUTF8
  atomicWrite path bytes
  return bytes

def commit : Engine Unit := do
  returnHome
  let v ← tk #["set", "::calcDraft"]
  if v.length > 4096 || v.contains '\u0000' then fail <| "Cells allow at most 4096 characters and no NUL."
  let i ← selected.get
  let m ← model.get
  let next := edit m i v
  if next.book != m.book then discard <| unwrap (Phase2.validateBook next.book)
  model.set next

/-- Show another sheet. If a formula is being typed and it ends where a cell
reference may go, as in `=SUM(`, the formula stays open so that cells on the
other sheet can be picked into it; Enter then stores it in the cell it was
started in. Otherwise what was being typed is stored first. -/
def goToSheet (index : Nat) : Engine Unit := do
  let draft ← tk #["set", "::calcDraft"]
  let editing ← tk #["set", "::calcEditing"]
  let away ← editHome.get
  if (editing == "1" || away.isSome) && (formulaPickSlot draft draft.length none).isSome then
    let m ← model.get
    if index >= m.book.size then fail <| "Unknown sheet."
    let home := away.getD (m.active, ← selected.get)
    model.modify (fun m => {m with active:=index})
    selected.set (if index == home.1 then home.2 else 0); selectionAnchor.set none
    refresh
    editHome.set (if index == home.1 then none else some home)
    cmd #["set", "::calcDraft", draft]
    cmd #["set", "::calcEditing", "1"]
    -- On another sheet there is no cell to draw the editing box over.
    cmd #["set", "::calcAway", if index == home.1 then "0" else "1"]
    -- The cell-name box keeps naming the cell the formula belongs to.
    cmd #[".addr", "configure", "-text", address home.2]
    cmd #["calcPlaceEditor"]
    cmd #[".grid.editor", "configure", "-state", "normal", "-textvariable", "::calcDraft"]
    cmd #["focus", ".formula"]
    cmd #[".formula", "icursor", "end"]
    cmd #[".status","configure","-text","Click a cell to add it to the formula  |  Enter applies; Escape cancels"]
  else
    commit
    if index >= (← model.get).book.size then fail <| "Unknown sheet."
    model.modify (fun m => {m with active:=index})
    selected.set 0; selectionAnchor.set none; refresh
    cmd #["focus",".grid"]

def chooseSavePath (old : String) : Engine String := do
  let ext := if old == "" then "lcalc" else if FileFormats.extension old == "xls" then "xlsx" else FileFormats.extension old
  let name := if old == "" then "Untitled."++ext else
    let name := (System.FilePath.mk old).fileName.getD ("Untitled."++ext)
    if FileFormats.extension old == "xls" then (name.dropEnd 3).toString++"xlsx" else name
  -- Open the window in the document's own folder, not wherever a file window was last used.
  let folder := if old == "" then #[] else #["-initialdir", ((System.FilePath.mk old).parent.getD ".").toString]
  let chosen ← tk (#["tk_getSaveFile","-title","Save spreadsheet","-defaultextension","."++ext,"-initialfile",name,"-filetypes",FileFormats.saveTypes] ++ folder)
  let path := FileFormats.typedSavePath chosen name ext
  if path == chosen then return chosen
  -- The Save window asked about replacing the name it built, not the one the user typed.
  if (← fileKind path) == "missing" then return path
  let answer ← tk #["tk_messageBox","-type","yesno","-default","no","-icon","warning","-message",
    "“" ++ ((System.FilePath.mk path).fileName.getD path) ++ "” already exists. Do you want to replace it?"]
  return if answer == "yes" then path else ""

-- The final conflict check is after conversion, immediately before replacement.
def finishSave (path : String) (expected observed : Option ByteArray) (bytes : ByteArray) : Engine Bool := do
  if observed != expected then fail <| "File changed on disk. Use Save As to keep both versions."
  atomicWrite path bytes
  filePath.set path
  original.set (some bytes)
  saved.set (← model.get).book
  refresh
  return true

-- Encoding (including native round-trip verification) finishes before the
-- final disk check and write. Failed encoding cannot invoke either operation.
def encodeThenSave (m : Phase2.Model) (path : String) (expected : Option ByteArray)
    (delimiter : Char) (ours : Bool) : Engine Bool := do
  let bytes ← FileFormats.bytes m path delimiter ours
  finishSave path expected (← readOptional path) bytes

def saveToPath (old path : String) : Engine Bool := do
  if path == "" then return false
  if !FileFormats.writable path then fail <| "Use .lcalc, .xlsx, .numbers, .ods, .csv, .tsv or .txt. Legacy .xls is input only."
  let canonical ← realPath ((System.FilePath.mk path).parent.getD ".").toString
  let path := ((System.FilePath.mk canonical) / (System.FilePath.mk path).fileName.getD "Untitled.lcalc").toString
  let path ← if (← fileKind path) != "missing" then realPath path else pure path
  let observed ← readOptional path
  let expected ← if path == old then original.get else pure observed
  if observed != expected then fail <| "File changed on disk. Use Save As to keep both versions."
  let ours ← if observed.isSome then FileFormats.isOurs path else pure true
  if FileFormats.needsForeignWarning path observed.isSome ours then
    let answer ← tk #["tk_messageBox","-type","yesno","-default","no","-icon","warning","-title","Keep the original?","-message","This file was not created by LeanCalc. If it was edited in Excel or Numbers, some information may be lost when LeanCalc overwrites it. It is safer to choose a new filename with Save As. Overwrite anyway?"]
    if answer != "yes" then return false
  let m ← model.get
  if FileFormats.lossy m path then
    let message := if FileFormats.textFormat path then "This text format saves only the active sheet's displayed values. Formulas, other sheets and formatting will not be kept. Save anyway? Use .lcalc to retain everything." else "This format may not preserve text-layout settings or workbook objects (charts, images, pivots, named ranges and custom functions). Save anyway? Use .lcalc to retain everything."
    let answer ← tk #["tk_messageBox","-type","yesno","-default","no","-icon","warning","-message",message]
    if answer != "yes" then return false
  let saved ← encodeThenSave m path expected (← csvDelimiter.get) ours
  if !FileFormats.opensAgain m.book path then
    cmd #["tk_messageBox","-icon","warning","-title","LeanCalc","-message",FileFormats.tooLargeToReopen]
  return saved

def saveFile (saveAs : Bool) : Engine Bool := do
  commit
  let old ← filePath.get
  let path ← if saveAs || old == "" || !FileFormats.writable old then chooseSavePath old else pure old
  saveToPath old path

def mayDiscard : Engine Bool := do
  commit
  if (← model.get).book == (← saved.get) then return true
  let answer ← tk #["tk_messageBox","-type","yesnocancel","-icon","question","-message","Save changes to this workbook?"]
  if answer == "yes" then saveFile false else pure (answer == "no")

structure OpenedDocument where
  book : Phase2.Book
  active : Nat := 0
  path : String := ""
  bytes : Option ByteArray := none
  delimiter : Char := ','

def readDocument (path : String) : Engine OpenedDocument := do
  let path ← realPath path
  if (← fileKind path) == "directory" then
    fail <| "Folder-style Numbers documents must first be saved as a modern single-file document in Numbers."
  let bytes ← readBinFile path
  let d ← FileFormats.read path bytes
  return {book:=d.book,active:=d.active,path:=path,bytes:=some bytes,delimiter:=d.delimiter}

def installDocument (d : OpenedDocument) : Engine Unit := do
  filterText.set ""
  model.set {book:=d.book,active:=d.active}
  saved.set (if d.path == "" then #[] else d.book)
  selected.set 0
  selectionAnchor.set none
  cellClipboard.set none
  formulaPick.set none
  editHome.set none
  tabRun.set none
  filePath.set d.path
  original.set d.bytes
  csvDelimiter.set d.delimiter

def loadFile (path : String) : Engine Unit := do
  installDocument (← readDocument path)

def openDocuments (paths : Array String) : Engine Unit := do
  if paths.size != 1 then fail <| "Please open one file at a time. No files were opened."
  let path := paths[0]!
  if !FileFormats.readable path then
    fail <| "Open .lcalc, .xlsx, .numbers, .ods, .csv, .tsv, .txt or .xls."
  -- Fully validate before changing the current workbook or offering to discard it.
  let document ← readDocument path
  if !(← mayDiscard) then return
  installDocument document
  refresh
  cmd #["wm","deiconify","."]
  cmd #["raise","."]
  cmd #["focus",".grid"]
  if document.path == "" then
    cmd #[".status","configure","-text","Imported as a new workbook. Save as .lcalc; the original file is unchanged."]

def jumpCell (sheet : Sheet) (start : Nat) (direction : String) : Nat := Id.run do
  let next := moveCell start direction sheet.size
  let contiguous := sheet[start]! != "" && sheet[next]! != ""
  let mut current := start
  for _ in [:sheet.size] do
    let next := moveCell current direction sheet.size
    if next == current then return current
    if contiguous && sheet[next]! == "" then return current
    current := next
    if !contiguous && sheet[current]! != "" then return current
  return current

/-- The text of a file, which must be UTF-8. -/
def readText (path : String) : Engine String := do
  let some text := String.fromUTF8? (← readBinFile path) | fail "The file is not UTF-8 text."
  pure text

def selectWhole (kind : String) : Engine Unit := do
  commit
  let rect ← currentRect
  let rows := (← model.get).sheet.size/26
  let first := if kind == "selectrow" then rect.top*26 else if kind == "selectcolumn" then rect.left else 0
  let last := if kind == "selectrow" then rect.bottom*26+25 else if kind == "selectcolumn" then (rows-1)*26+rect.right else rows*26-1
  selectionAnchor.set (some first); selected.set last; refresh
  cmd #["focus",".grid"]

def switchSheet (next : Bool) : Engine Unit := do
  let m ← model.get
  goToSheet (if next then min (m.book.size-1) (m.active+1) else m.active-1)

def columnWidth (auto : Bool) (column : Option Nat) (requested : Nat) : Engine Unit := do
  commit
  let m ← model.get
  let some col := column | return
  if col >= 26 then return
  let old := (m.book[m.active]!.columns.find? (·.column == col)).getD {column:=col}
  let width ← if auto then
    let values ← refreshValues
    let mut pairs : Array String := #[]
    for row in [:m.sheet.size/26] do
      let i := row*26+col
      let font := cellFont (Presentation.styleAt m.book[m.active]! i) (← defaultFamily.get) (← defaultSize.get)
      for line in values[i]!.splitOn "\n" do
        pairs := pairs ++ #[font,line]
    -- One question for the window: the widest of all these lines.
    let measured := (← tk #["apply","{pairs} {set w 0; foreach {f t} $pairs {set m [font measure $f $t]; if {$m > $w} {set w $m}}; return $w}",tclList pairs]).toNat?.getD 0
    pure (max 35 (measured+12))
    else pure requested
  let next := Presentation.columnStyle m col (max 35 (min 1000000 width)) old.alignment
  discard <| unwrap (Phase2.validateBook next.book)
  model.set next
  refresh

def alignOrWidth (kind requested : String) : Engine Unit := do
  commit
  let m ← model.get
  let col := (← selected.get)%26
  let old := (m.book[m.active]!.columns.find? (·.column == col)).getD {column:=col}
  let width ← if kind == "width" then
    let value ← tk #["calcPrompt","Column width (35-600 pixels)",toString old.width]
    if value == "" then return
    let some width := value.toNat? | fail <| "Enter a width from 35 to 600."
    if width < 35 || width > 600 then fail <| "Enter a width from 35 to 600."
    pure width
    else pure old.width
  let alignment := if kind == "align" then requested else old.alignment
  let rect ← currentRect
  let next := (List.range (rect.right-rect.left+1)).foldl (fun m offset =>
    let col := rect.left+offset
    let st := (m.book[m.active]!.columns.find? (·.column == col)).getD {column:=col}
    Presentation.columnStyle m col (if kind == "width" then width else st.width) (if kind == "align" then alignment else st.alignment)) m
  -- Refuse an alignment or width the workbook check does not accept.
  discard <| unwrap (Phase2.validateBook next.book)
  model.set (Phase2.updateBook m next.book m.active)
  refresh

def findCommand (kind : String) (supplied : Option String) : Engine Unit := do
  commit
  let query ← if kind == "find" then
    match supplied with
    | some q => pure q
    | none => tk #["calcPrompt","Find in this sheet",← findText.get]
    else findText.get
  if query != "" then
    findText.set query
    let m ← model.get
    match Presentation.findCell {m with book := Incremental.forValues m.book} query (← selected.get) with
    | some i => filterText.set ""; selected.set i; selectionAnchor.set none; refresh
    | none => cmd #[".status","configure","-text","No match for: "++query]

/-- Bytes in base64, the form in which a workbook keeps a picture. -/
def base64 (bytes : ByteArray) : String := Id.run do
  let digit := fun (n : Nat) => Char.ofNat (if n < 26 then 65+n else if n < 52 then 71+n else if n < 62 then n-4 else if n == 62 then 43 else 47)
  let byte := fun (i : Nat) => (bytes[i]?.getD 0).toNat
  let mut out := ""
  for k in [:(bytes.size+2)/3] do
    let i := 3*k
    let n := byte i*65536 + byte (i+1)*256 + byte (i+2)
    out := out.push (digit (n/262144)) |>.push (digit (n/4096%64))
      |>.push (if i+1 < bytes.size then digit (n/64%64) else '=') |>.push (if i+2 < bytes.size then digit (n%64) else '=')
  return out

def newOrClose (close : Bool) : Engine Unit := do
  if ← mayDiscard then
    filterText.set ""
    model.set {}; saved.set (Phase2.singleBook emptySheet); selected.set 0; selectionAnchor.set none; cellClipboard.set none; filePath.set ""; original.set none; csvDelimiter.set ','; refresh
    if close then rememberWindowSize; cmd #["wm","withdraw","."]
    else cmd #["wm","deiconify","."]

def sheetName (rename : Bool) (supplied : Option String) : Engine Unit := do
  commit
  let m ← model.get
  let initial := if rename then m.book[m.active]!.name else "Sheet" ++ toString (m.book.size+1)
  let name ← if let some n := supplied then pure n else tk #["calcSheetName",initial]
  if name != "" then
    model.set (← unwrap (if rename then Phase2.renameSheet m name else Phase2.addSheet m name))
    selected.set 0; selectionAnchor.set none; refresh
    cmd #["focus",".grid"]

def copyOrCut (cut : Bool) : Engine Unit := do
  commit
  let m ← model.get
  let rect ← currentRect
  let table := Phase2.extract m.sheet rect
  let text := Phase2.encodeDelimited table '\t'
  cmd #["clipboard","clear"]
  cmd #["clipboard","append","--",text]
  cellClipboard.set (some {book:=m.book,sourceSheet:=m.active,rect:=rect,table:=table,text:=text,cut:=cut})
  refresh
  if cut then cmd #[".status","configure","-text","Cut ready: select a destination and Paste. The move is one undo step."]
/-- Carry out one command. This is the only function that changes the state:
`step` below runs it, and nothing else does. -/
def applyCommand (command : _root_.Command) : Engine Unit := do
  match command with
  | .start path =>
    -- A file named at launch is opened first; if that fails the window still opens.
    let problem ← if let some path := path then (try loadFile path; pure none catch message => pure (some message)) else pure none
    setupUI
    cmd #["calcDocumentsReady"]
    if let some message := problem then cmd #["tk_messageBox","-icon","error","-title","LeanCalc","-message",message]
  | .openDocuments paths => openDocuments paths
  | .pickStart row col widget caret selection => startFormulaPick row col widget caret selection
  | .pickMove row col => extendFormulaPick row col
  | .pickEnd => finishFormulaPick
  | .select r c extend =>
    commit
    if extend then
      if (← selectionAnchor.get).isNone then selectionAnchor.set (some (← selected.get))
    else selectionAnchor.set none
    selected.set (min ((← model.get).sheet.size-1) (r*26 + c-1))
    refresh
    cmd #["focus",".grid"]
  | .goto supplied =>
    commit
    let text ← promptArg supplied "Go to cell or range (for example B12 or A2:C8)"
    if text != "" then
      let parts := (text.splitOn ":").map trim
      if parts.length > 2 then fail <| "Enter a cell address or a rectangular range."
      let some first := Phase2.parseRef (parts.headD "") | fail <| "Invalid cell address."
      let some last := Phase2.parseRef (parts.getLast!) | fail <| "Invalid cell address."
      let size := (← model.get).sheet.size
      if first.sheet.isSome || last.sheet.isSome || first.row*26+first.col >= size || last.row*26+last.col >= size then
        fail <| "Choose cells on the current sheet, within its row and column limits."
      selectionAnchor.set (if parts.length == 2 then some (first.row*26+first.col) else none)
      selected.set (last.row*26+last.col)
      refresh
      cmd #["focus",".grid"]
  | .selectAll => selectWhole "selectall"
  | .selectRow => selectWhole "selectrow"
  | .selectColumn => selectWhole "selectcolumn"
  | .jump target extend =>
    commit
    let m ← model.get
    let i ← selected.get
    let page ← if target == "pageup" || target == "pagedown" then (do pure ((← tk #["calcPageRows"]).toNat?.getD 20)) else pure 20
    let next := match target with
      | "home" => 0
      | "end" => let r := Presentation.usedRect m.sheet; r.bottom*26+r.right
      | "rowhome" => i/26*26
      | "rowend" => i/26*26+25
      | "pageup" => (i/26-page)*26+i%26
      | "pagedown" => (min (m.sheet.size/26-1) (i/26+page))*26+i%26
      | d => jumpCell m.sheet i d
    if extend then
      if (← selectionAnchor.get).isNone then selectionAnchor.set (some i)
    else selectionAnchor.set none
    selected.set next; refresh; cmd #["focus",".grid"]
  | .nextSheet => switchSheet true
  | .previousSheet => switchSheet false
  | .quickSheet =>
    commit
    let m ← model.get
    let name := ((List.range (m.book.size+2)).map (fun i => "Sheet"++toString (i+1))).find? (fun n => !(m.book.any (fun sheet => sheet.name.toLower == n.toLower)))
    model.set (← unwrap (Phase2.addSheet m (name.getD "Sheet")))
    selected.set 0; selectionAnchor.set none; refresh; cmd #["focus",".grid"]
  | .fillEntry =>
    returnHome
    let rect ← currentRect
    let m ← model.get
    let raw ← tk #["set","::calcDraft"]
    let i ← selected.get
    let next ← unwrap (Phase2.pasteSelection m rect #[#[raw]] (some (i/26,i%26)))
    model.set next; refresh; cmd #["focus",".grid"]
  | .recalculate => commit; refresh
  | .formatCellsDialog => commit; cmd #["calcFormatDialog"]
  | .beginEdit => beginCellEdit
  | .type text => beginCellEdit (some text)
  | .applyEdit => commit; refresh
  | .move direction =>
    commit
    selectionAnchor.set none
    let m ← model.get
    let (next, run) := moveWithRun (← selected.get) direction m.sheet.size m.active (← tabRun.get)
    selected.set next
    tabRun.set run
    refresh
    cmd #["focus", ".grid"]
  | .cancelEdit => returnHome; refresh; cmd #["focus", ".grid"]
  | .save => discard <| saveFile false
  | .saveAs => discard <| saveFile true
  | .showObjects => commit; showObjects
  | .removeObject supplied =>
    commit
    let m ← model.get
    let labels := String.intercalate "\n" (m.book[m.active]!.objects.toList.zipIdx.map fun (o,i) => toString (i+1)++": "++o.kind++" "++o.title)
    let answer ← promptArg supplied ("Remove object number\n"++labels)
    if answer != "" then
      let some n := answer.toNat? | fail <| "Enter an object number."
      if n == 0 then fail <| "Object numbers start at 1."
      model.set (← unwrap (Features.removeObject m (n-1)))
      refresh
  | .addObject kind suppliedTitle suppliedRule =>
    commit
    let r ← currentRect
    let first := r.top*26+r.left
    let last := r.bottom*26+r.right
    let title ← promptArg suppliedTitle (objectPrompt kind) (if kind == "name" then "" else "Selected cells")
    if title == "" then return
    let mut options := #[]
    if kind == "chart" then
      let style ← promptArg suppliedRule "Chart type: bar or line" "bar"
      if style == "" then return
      options := #[style]
    if kind == "validation" then
      let rule ← promptArg suppliedRule "Rule: number,min,max | whole,min,max | list,choice,choice" "number,0,100"
      if rule == "" then return
      options := (rule.splitOn "," |>.map trim).toArray
    if kind == "condition" then
      let rule ← promptArg suppliedRule "Comparison,threshold,color (red/green/yellow/blue)" ">,0,green"
      if rule == "" then return
      options := (rule.splitOn "," |>.map trim).toArray
      if options.size == 3 then
        let color := match options[2]! with | "red" => "#fee2e2" | "green" => "#dcfce7" | "yellow" => "#fef3c7" | "blue" => "#dbeafe" | s => s
        options := options.set! 2 color
    let o : Phase2.SheetObject := {kind:=kind,title:=title,first:=first,last:=last,options:=options}
    if kind == "chart" then discard <| unwrap (Features.series (Incremental.forValues (← model.get).book) (← model.get).active o)
    model.set (← unwrap (Features.addObject (← model.get) o))
    refresh
    if kind == "chart" then showObjects
  | .insertImage supplied =>
    commit
    let path ← match supplied with | some p => pure p | none => tk #["tk_getOpenFile","-title","Insert PNG image","-filetypes","{{PNG images} {.png}}"]
    if path != "" then
      let size ← fileSize path
      if size > 1400000 then fail "Choose a PNG image smaller than 1.4 MB."
      let data ← tk #["calcCheckPicture",base64 (← readBinFile path)]
      let o : Phase2.SheetObject := {kind:="image",title:=System.FilePath.fileName path |>.getD "Image",first:=← selected.get,last:=← selected.get,data:=data}
      model.set (← unwrap (Features.addObject (← model.get) o))
      refresh
      showObjects
  | .pivot suppliedName suppliedSpec =>
    commit
    let name ← promptArg suppliedName "Name for new pivot sheet" "Pivot"
    if name == "" then return
    let spec ← promptArg suppliedSpec "Group column, value column, aggregate (selection includes headers)" "A,B,SUM"
    if spec == "" then return
    let parts := (spec.toUpper.splitOn ",").map trim
    if parts.length != 3 then fail <| "Example: A,B,SUM"
    let some group := Phase2.parseRef (parts[0]!++"1") | fail <| "Invalid group column."
    let some value := Phase2.parseRef (parts[1]!++"1") | fail <| "Invalid value column."
    model.set (← unwrap (Features.createPivot (← model.get) name (← currentRect) group.col value.col parts[2]!))
    selected.set 0; selectionAnchor.set none; refresh
  | .refreshPivot =>
    commit
    model.set (← unwrap (Features.refreshPivot (← model.get)))
    refresh
  | .defineFunction supplied =>
    commit
    let declaration ← promptArg supplied "Define a pure function, e.g. DOUBLE(X)=X*2"
    if declaration == "" then return
    let pieces := declaration.splitOn "="
    if pieces.length < 2 then fail <| "Use NAME(PARAMETER)=expression."
    let head := pieces[0]!.toUpper
    let signature := head.splitOn "("
    if signature.length != 2 || !signature[1]!.endsWith ")" then fail <| "Use NAME(PARAMETER)=expression."
    let params := String.ofList (signature[1]!.toList.take (signature[1]!.length-1))
    let o : Phase2.SheetObject := {kind:="function",title:=trim signature[0]!,options:=(params.splitOn "," |>.map trim).toArray,data:=String.intercalate "=" (pieces.drop 1)}
    model.set (← unwrap (Features.addObject (← model.get) o))
    refresh
  | .importFunctions supplied =>
    commit
    let path ← match supplied with | some p => pure p | none => tk #["tk_getOpenFile","-filetypes","{{Function packs} {.json}}"]
    if path != "" then
      if (← fileSize path) > 1000000 then fail <| "Function packs must be under 1 MB."
      model.set (← unwrap (Features.importFunctions (← model.get) (← readText path)))
      refresh
  | .exportFunctions supplied =>
    commit
    let path ← match supplied with | some p => pure p | none => tk #["tk_getSaveFile","-defaultextension",".json","-filetypes","{{Function packs} {.json}}"]
    if path != "" then atomicWrite path (Features.exportFunctions (← model.get)).toUTF8
  -- Sheet > Add 1,000 more rows. Refused, changing nothing, once the sheet has `maxRows` rows.
  | .expand =>
    commit
    model.set (← unwrap (Phase2.addRows (← model.get)))
    refresh
  | .format name =>
    commit
    let next := Presentation.formatCells (← model.get) (← currentRect) name
    discard <| unwrap (Phase2.validateBook next.book)
    model.set next
    refresh
  | .autofit column => columnWidth true column 35
  | .setColumnWidth column width => columnWidth false column width
  | .headerSelect axis index extend =>
    commit
    let rows := (← model.get).sheet.size/26
    let anchor := (← selectionAnchor.get).getD (← selected.get)
    if axis == "column" then
      let col := min 25 index
      selectionAnchor.set (some ((rows-1)*26 + if extend then anchor%26 else col))
      selected.set col
    else if axis == "row" then
      let row := min (rows-1) index
      selectionAnchor.set (some ((if extend then anchor/26 else row)*26+25))
      selected.set (row*26)
    else
      selectionAnchor.set (some (rows*26-1)); selected.set 0
    -- Selecting a header should not jump to the opposite edge of the sheet.
    script "set ::calcKeepX [lindex [.grid xview] 0]; set ::calcKeepY [lindex [.grid yview] 0]"
    refresh
    script ".grid xview moveto $::calcKeepX; .grid yview moveto $::calcKeepY"
    cmd #["focus",".grid"]
  | .align alignment => alignOrWidth "align" alignment
  | .width => alignOrWidth "width" "w"
  | .find query => findCommand "find" query
  | .findNext => findCommand "findnext" none
  | .sort descending =>
    commit
    let rect ← currentRect
    model.set (← unwrap (Presentation.sortRows (← model.get) rect ((← selected.get)%26) descending))
    refresh
  | .filter supplied =>
    commit
    let text ← match supplied with
      | some q => pure q
      | none => tk #["calcPrompt","Show rows containing (active column)",""]
    filterText.set text
    filterColumn.set ((← selected.get)%26)
    filteredSheet.set (← model.get).active
    if text == "" then
      for r in [:(← model.get).sheet.size/26] do cmd #[".grid","move",toString r,"","end"]
    refresh
  | .clearFilter =>
    filterText.set ""
    for r in [:(← model.get).sheet.size/26] do cmd #[".grid","move",toString r,"","end"]
    refresh
  | .exportHTML =>
    commit
    let path ← tk #["tk_getSaveFile","-title","Export printable sheet","-defaultextension",".html","-filetypes","{{Printable HTML} {.html}}"]
    if path != "" then
      atomicWrite path (Presentation.printHTML (← model.get)).toUTF8
      cmd #[".status","configure","-text","Printable sheet saved. Open the HTML in a browser and choose Print or Save as PDF."]
  | .print =>
    commit
    let path ← tk #["tk_getSaveFile","-title","Export active sheet as PDF","-defaultextension",".pdf","-filetypes","{{PDF document} {.pdf}}"]
    if path != "" then
      atomicWrite path (← FileFormats.pdf (← model.get))
      cmd #[".status","configure","-text","PDF saved: "++path]
  | .newWorkbook => newOrClose false
  | .close => newOrClose true
  | .openDialog =>
    let path ← tk #["tk_getOpenFile","-filetypes",FileFormats.fileTypes]
    if path != "" then openDocuments #[path]
  | .quit => if ← mayDiscard then rememberWindowSize; cmd #["destroy","."]
  | .undo => commit; model.modify undoEdit; selectionAnchor.set none; refresh
  | .redo => commit; model.modify redoEdit; selectionAnchor.set none; refresh
  | .extendMove direction =>
    commit
    if (← selectionAnchor.get).isNone then selectionAnchor.set (some (← selected.get))
    let size := (← model.get).sheet.size
    selected.modify (fun i => moveCell i direction size)
    refresh
    cmd #["focus",".grid"]
  | .sheet index => goToSheet index
  | .addSheet name => sheetName false name
  | .renameSheet name => sheetName true name
  | .deleteSheet =>
    commit
    let answer ← tk #["tk_messageBox","-type","yesno","-icon","question","-message","Delete the active sheet? This can be undone."]
    if answer == "yes" then
      model.set (← unwrap (Phase2.deleteSheet (← model.get)))
      selected.set 0; selectionAnchor.set none; refresh
  | .structureEdit rows insert =>
    commit
    let rect ← currentRect
    model.set (← unwrap (Phase2.structureEdit (← model.get) rows insert (if rows then rect.top else rect.left)))
    selectionAnchor.set none; refresh
  | .fill down =>
    commit
    model.set (← unwrap (Phase2.fillRect (← model.get) (← currentRect) down))
    refresh
  | .clear =>
    let rect ← currentRect
    let next := Phase2.clearRect (← model.get) rect
    discard <| unwrap (Phase2.validateBook next.book)
    model.set next
    refresh
  | .copy => copyOrCut false
  | .cut => copyOrCut true
  | .paste =>
    commit
    let text ← tk #["clipboard","get"]
    let rect ← currentRect
    let dest := rect.top*26+rect.left
    let m ← model.get
    let clip ← cellClipboard.get
    let next ← if let some clip := clip.filter (fun c => c.text == text) then
      if clip.cut then
        if clip.book != m.book then fail <| "Workbook changed after Cut. Cut the cells again."
        unwrap (Phase2.moveRect m clip.sourceSheet clip.rect dest)
      else unwrap (Phase2.pasteSelection m rect clip.table (some (clip.rect.top,clip.rect.left)))
    else unwrap (Phase2.pasteSelection m rect (← unwrap (Phase2.parsePasted text (m.sheet.size/26))))
    let next ← match clip.filter (fun c => c.text == text) with
      | some c => do
        if c.cut then pure (Presentation.transferStyles next c.book c.sourceSheet c.rect dest true (some m))
        else
          let target ← unwrap (Phase2.pasteRectangle rect c.table)
          pure (Presentation.transferRepeatedStyles next m c.book c.sourceSheet c.rect target)
      | none => pure next
    model.set next
    if clip.any (fun c => c.cut && c.text == text) then cellClipboard.set none
    refresh
  | .importODS =>
    if ← mayDiscard then
      let path ← tk #["tk_getOpenFile","-filetypes","{{OpenDocument spreadsheet} {.ods}}"]
      if path != "" then
        let book ← match ← ask (.decodeForeign "ods" (← readBinFile path)) with
          | .workbook book _ => pure book
          | .failed message => fail message
          | _ => fail "Unexpected answer from the file converter."
        filterText.set ""
        model.set {book:=book}
        filePath.set ""; original.set none; saved.set #[]; selected.set 0; selectionAnchor.set none
        refresh
        cmd #[".status","configure","-text","ODS imported as a new workbook; the original is unchanged. Save as .lcalc to retain native precision."]
  | .exportODS =>
    commit
    let path ← tk #["tk_getSaveFile","-defaultextension",".ods","-filetypes","{{OpenDocument spreadsheet} {.ods}}"]
    if path != "" then
      let m ← model.get
      atomicWrite path (← FileFormats.bytes m "export.ods" ',' true)
      cmd #[".status","configure","-text","ODS exported: values, formulas and supported styles; numeric values use 15 significant digits."]
      if !FileFormats.opensAgain m.book "export.ods" then
        cmd #["tk_messageBox","-icon","warning","-title","LeanCalc","-message",FileFormats.tooLargeToReopen]
  | .importCSV delimiter =>
    commit
    let path ← tk #["tk_getOpenFile","-filetypes","{{CSV text} {.csv .txt}} {{All files} {*}}"]
    if path != "" then
      let bytes ← readBinFile path
      let some text := String.fromUTF8? bytes | fail <| "CSV must be UTF-8."
      let next ← unwrap (Phase2.importCSV (← model.get) text delimiter)
      let answer ← tk #["tk_messageBox","-type","yesno","-icon","question","-message","Replace the active sheet with this CSV? This can be undone."]
      if answer == "yes" then model.set next; selected.set 0; selectionAnchor.set none; refresh
  | .exportCSV delimiter =>
    commit
    let path ← tk #["tk_getSaveFile","-defaultextension",".csv","-filetypes","{{CSV text} {.csv}}"]
    if path != "" then
      atomicWrite path ((Phase2.exportCSV (← model.get) delimiter (some (Incremental.forValues (← model.get).book))).toUTF8)
    refresh
  | .help => cmd #["tk_messageBox","-title","LeanCalc help","-message","Click and type; F2 or Ctrl+U edits. Enter/Tab commit; Escape cancels.\nCmd+O opens; Cmd+W closes with a save prompt; Cmd+S saves; Cmd+N creates a new workbook. Cmd+Y redoes. Ctrl+G/F5 goes to a cell or range; Cmd+1 opens Format Cells.\nCmd+arrows jump to data edges; add Shift to extend. Cmd+A selects all; Shift+Space selects rows; Ctrl+Space selects columns. Ctrl+Page Up/Down switches sheets; Shift+F11 adds one. Cmd+Return fills the selection with the current entry.\nShift-click, Shift-arrows or drag select a rectangle. Cmd+C/X/V copy, cut and paste cells; Cmd+D/R fill down/right.\nChoose sheets below the grid. Sheet menu adds, renames, deletes sheets. Insert or delete a row or column from the Sheet or Edit menu, or right-click (Ctrl+click on a Mac) a cell or a row or column header.\nReferences: A1, $A$1, A$1, $A1, Sheet2!A1, 'Annual total'!B2.\nFunctions: SUM, AVERAGE, MIN/MAX, COUNT, IF/IFERROR; SIN/COS/TAN, ABS, SQRT, POWER, LOG, ROUND, MEDIAN, STDEV and more.\nInsert menu: names, charts, images, pivots, pure custom functions. Data menu: validation, conditional formats, function packs, find, sort and filter. Toolbar: font, size, bold, italic, underline, colors and number formats. Cmd+B/I/U toggles emphasis. Format menu: additional formatting and columns. A new sheet has " ++ countText rowCount ++ " rows; Sheet > Add " ++ countText addedRows ++ " more rows adds more, up to " ++ countText maxRows ++ ".\nFile menu: Open and Save native, CSV, TSV, ODS, XLSX or Numbers files. Export PDF saves the active sheet. Save .lcalc for native precision. Comparisons: = <> < <= > >=.\nCSV Open detects comma or semicolon and remembers it for Save. XLS/Numbers conversion requires Apple Numbers.\nNative files save all sheets. Cmd+Z / Shift+Cmd+Z undo/redo across sheets.\nREADME.md inside the app (LeanCalc.app/Contents/Resources) says what is proved and lists known limits."]

/-- The decoder: turn the words sent by the window into a command. It is not
given the state, so it cannot depend on it. Unknown words are no command. -/
def decodeCommand (args : Array String) : Option _root_.Command :=
  let arg (i : Nat) (fallback : String) : String := args[i]?.getD fallback
  let nat (i : Nat) (missing : String) (fallback : Nat) : Nat := (arg i missing).toNat?.getD fallback
  match arg 0 "" with
  | "opendocuments" => some (.openDocuments (args.extract 1 args.size))
  | "pickstart" => some (.pickStart (nat 1 "0" 0) (nat 2 "1" 1) (arg 3 "") (nat 4 "0" 0) (do
      let first ← (arg 5 "-1").toNat?
      let last ← (arg 6 "-1").toNat?
      if last > first then some (first,last) else none))
  | "pickmove" => some (.pickMove (nat 1 "0" 0) (nat 2 "1" 1))
  | "pickend" => some .pickEnd
  | "select" => some (.select (nat 1 "0" 0) (nat 2 "1" 1) false)
  | "extend" => some (.select (nat 1 "0" 0) (nat 2 "1" 1) true)
  | "goto" => some (.goto args[1]?)
  | "selectall" => some .selectAll
  | "selectrow" => some .selectRow
  | "selectcolumn" => some .selectColumn
  | "jump" => some (.jump (arg 1 "home") (arg 2 "" == "extend"))
  | "nextsheet" => some .nextSheet
  | "prevsheet" => some .previousSheet
  | "quicksheet" => some .quickSheet
  | "fillentry" => some .fillEntry
  | "recalculate" => some .recalculate
  | "formatcells" => some .formatCellsDialog
  | "begin" => some .beginEdit
  | "type" => some (.type (arg 1 ""))
  | "apply" => some .applyEdit
  | "down" | "up" | "left" | "right" | "next" | "previous" | "enter" => some (.move (arg 0 ""))
  | "cancel" => some .cancelEdit
  | "save" => some .save
  | "saveas" => some .saveAs
  | "objects" => some .showObjects
  | "removeobject" => some (.removeObject args[1]?)
  | "name" | "chart" | "validation" | "condition" => some (.addObject (arg 0 "") args[1]? args[2]?)
  | "image" => some (.insertImage args[1]?)
  | "pivot" => some (.pivot args[1]? args[2]?)
  | "refreshpivot" => some .refreshPivot
  | "function" => some (.defineFunction args[1]?)
  | "importfunctions" => some (.importFunctions args[1]?)
  | "exportfunctions" => some (.exportFunctions args[1]?)
  | "expand" => some .expand
  | "format" => some (.format (arg 1 "general"))
  | "autofit" => some (.autofit (arg 1 "").toNat?)
  | "setcolumnwidth" => some (.setColumnWidth (arg 1 "").toNat? (nat 2 "35" 35))
  | "headerselect" => some (.headerSelect (arg 1 "column") (nat 2 "0" 0) (arg 3 "0" == "1"))
  | "align" => some (.align (arg 1 "w"))
  | "width" => some .width
  | "find" => some (.find args[1]?)
  | "findnext" => some .findNext
  | "sortup" => some (.sort false)
  | "sortdown" => some (.sort true)
  | "filter" => some (.filter args[1]?)
  | "clearfilter" => some .clearFilter
  | "exporthtml" => some .exportHTML
  | "print" => some .print
  | "new" => some .newWorkbook
  | "close" => some .close
  | "open" => some .openDialog
  | "quit" => some .quit
  | "undo" => some .undo
  | "redo" => some .redo
  | "extendmove" => some (.extendMove (arg 1 "right"))
  | "sheet" => some (.sheet (nat 1 "0" 0))
  | "addsheet" => some (.addSheet args[1]?)
  | "renamesheet" => some (.renameSheet args[1]?)
  | "deletesheet" => some .deleteSheet
  | "insertrow" => some (.structureEdit true true)
  | "deleterow" => some (.structureEdit true false)
  | "insertcolumn" => some (.structureEdit false true)
  | "deletecolumn" => some (.structureEdit false false)
  | "filldown" => some (.fill true)
  | "fillright" => some (.fill false)
  | "clear" => some .clear
  | "copy" => some .copy
  | "cut" => some .cut
  | "paste" => some .paste
  | "importods" => some .importODS
  | "exportods" => some .exportODS
  | "importcsv" => some (.importCSV ',')
  | "importsemicolon" => some (.importCSV ';')
  | "exportcsv" => some (.exportCSV ',')
  | "exportsemicolon" => some (.exportCSV ';')
  | "help" => some .help
  | _ => none

/-- The message shown when a command is refused. -/
def reportError (message : String) : Action :=
  .tell (.window #["tk_messageBox","-icon","error","-title","LeanCalc","-message",message])

/-- Run a command from a state, given the answers received so far.
* If it finishes, the result is the new state and the effects to carry out.
* If it is refused, the state is unchanged and the only effect is the message.
* If it needs an answer, the state is unchanged except that it remembers the
  command and the answers so far, and the last action is the question. -/
def advance (state : State) (command : _root_.Command) (answers : Array Answer) : State × Array Action :=
  match (applyCommand command).run {state := {state with pending := none}, answers := answers} with
  | .ok (_, turn) => (turn.state, turn.told.map .tell)
  | .error (.error message) => ({state with pending := none}, #[reportError message])
  | .error (.need told question) =>
    ({state with pending := some {command, answers}}, told.map .tell |>.push (.ask question))

/-- One step of the engine: the current state and a request give the next
state and the actions the outside world should carry out. This is an ordinary
calculation. It reads no file and draws nothing; it only says what should be
done. -/
def step (state : State) (request : Request) : State × Array Action :=
  match request, state.pending with
  | .command command, none => advance state command #[]
  -- A command sent while another is waiting for its answer is not carried out.
  | .command _, some _ => (state, #[])
  | .answer answer, some waiting => advance state waiting.command (waiting.answers.push answer)
  | .answer _, none => (state, #[])
  -- The window could not carry out an instruction: abandon any waiting
  -- command, forget what the window was told about the cells so that the next
  -- view sends them again, and report the problem.
  | .failed message, _ =>
    ({state with pending := none, screen := {state.screen with rendered := ({book := #[]}, {size := 0})}}, #[reportError message])
