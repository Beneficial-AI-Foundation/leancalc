import CODE.FileFormats
open Lean Engine

/-- The release this program belongs to, as named on its download page. --version
and the window title show it. Change it for every release, together with the build
number in SRC/TOOLS/build.py. -/
def releaseName : String := "0.7.2"

abbrev Model := Phase2.Model
def singleModel (s : Sheet) : Model := {book:=Phase2.singleBook s}
def edit := Phase2.editCell
def undoEdit := Phase2.undoModel
def redoEdit := Phase2.redoModel

def currentRect : Engine Phase2.Rect := do
  let i ← selected.get
  return Phase2.rectangle ((← selectionAnchor.get).getD i) i

def paintSelection : Engine Unit := do
  let r ← currentRect
  let cells := if r.top == r.bottom && r.left == r.right then [] else r.indices
  let previous ← paintedSelection.get
  if cells == previous then return
  for (action,items) in [("remove",previous),("add",cells)] do
    if !items.isEmpty then
      let mut pairs : Array String := #[]
      for i in items do
        pairs := pairs.push (tclList #[toString (i/26),String.singleton (Char.ofNat (65+i%26))])
      cmd #[".grid","tag","cell",action,"range",tclList pairs]
  paintedSelection.set cells

def FormulaPick.reference (p : FormulaPick) : String :=
  let r := Phase2.rectangle p.anchor p.endpoint
  let first := address (r.top*26+r.left)
  p.sheetPrefix ++ (if p.anchor == p.endpoint then first else first ++ ":" ++ address (r.bottom*26+r.right))
def FormulaPick.draft (p : FormulaPick) := p.beforeText ++ p.reference ++ p.afterText

def insideFormulaQuotes (text : String) (position : Nat) : Bool := Id.run do
  let chars := text.toList.toArray
  let mut quote : Option Char := none
  let mut i := 0
  -- `i` grows on every turn, so it reaches the limit within that many turns.
  for _ in [:min position chars.size] do
    if !(i < min position chars.size) then break
    let c := chars[i]!
    if let some q := quote then
      if c == q then
        if chars[i+1]? == some q then i := i+1 else quote := none
    else if c == '"' || c == '\'' then quote := some c
    i := i+1
  return quote.isSome

-- Insert at an operand position, or replace explicitly selected text. Refuse
-- clicks inside quoted strings/sheet names so ordinary editing still works.
def formulaPickSlot (text : String) (caret : Nat) (selection : Option (Nat × Nat)) : Option (String × String) := do
  if !(trim text).startsWith "=" || caret > text.length then none else do
    let (first,last) := selection.getD (caret,caret)
    if first > last || last > text.length || first == 0 then none else do
      let beforeText := String.ofList (text.toList.take first)
      let afterText := String.ofList (text.toList.drop last)
      if !(trim beforeText).startsWith "=" || insideFormulaQuotes text first then none else do
        let preceding := (trim beforeText).toList.getLast?
        if first == last && !(preceding.any (fun c => "=(,+-*/^<>".contains c)) then none
        else some (beforeText,afterText)

def paintFormulaRange (cells : List Nat) : Engine Unit := do
  let previous ← paintedFormulaRange.get
  if previous == cells then return
  for (action,items) in [("remove",previous),("add",cells)] do
    if !items.isEmpty then
      let mut pairs : Array String := #[]
      for i in items do
        pairs := pairs.push (tclList #[toString (i/26),String.singleton (Char.ofNat (65+i%26))])
      cmd #[".grid","tag","cell",action,"formulaRange",tclList pairs]
  paintedFormulaRange.set cells

/-- If a formula is being built while another sheet is on show, go back to the
sheet and cell the formula belongs to. -/
def returnHome : Engine Unit := do
  if let some (sheet, cell) ← editHome.get then
    editHome.set none
    model.modify fun m => {m with active := sheet}
    selected.set cell
    selectionAnchor.set none

def clearFormulaPick : Engine Unit := do
  formulaPick.set none
  paintFormulaRange []
  cmd #["set","::calcPicking","0"]
  cmd #["set","::calcDragMode","none"]

def updateFormulaPick (p : FormulaPick) : Engine Unit := do
  if !Phase2.validCell p.draft then fail <| "The formula draft exceeds the cell limit."
  cmd #["set","::calcDraft",p.draft]
  cmd #[p.widget,"selection","clear"]
  cmd #[p.widget,"icursor",toString (p.beforeText.length+p.reference.length)]
  cmd #[p.widget,"xview","insert"]
  formulaPick.set (some p)
  paintFormulaRange (Phase2.rectangle p.anchor p.endpoint).indices
  cmd #[".status","configure","-text",p.reference ++ "  |  Continue typing; Enter applies; Escape cancels"]

def startFormulaPick (row col : Nat) (widget : String) (caret : Nat) (selection : Option (Nat × Nat)) : Engine Unit := do
  cmd #["set","::calcPicking","0"]
  if widget != ".grid.editor" && widget != ".formula" then return
  let text ← tk #["set","::calcDraft"]
  let owner ← selected.get
  let sheet := (← model.get).active
  let prior ← formulaPick.get
  let slot := match prior with
    | some p =>
      if p.owner == owner && p.sheet == sheet && p.widget == widget && p.draft == text &&
          caret == p.beforeText.length+p.reference.length && selection.isNone then some (p.beforeText,p.afterText)
      else formulaPickSlot text caret selection
    | none => formulaPickSlot text caret selection
  let some (beforeText,afterText) := slot | return
  -- Mark the gesture handled before validation: a failed insertion must not
  -- fall through to ordinary selection and accidentally commit the draft.
  cmd #["set","::calcPicking","1"]
  let cell := min ((← model.get).sheet.size-1) (row*26+col-1)
  cmd #["set","::calcEditing","1"]
  cmd #[".grid.editor","configure","-state","normal","-textvariable","::calcDraft"]
  let m ← model.get
  let sheetPrefix := match ← editHome.get with
    | some (home, _) => if home == sheet then "" else Phase2.quoteName m.book[sheet]!.name ++ "!"
    | none => ""
  updateFormulaPick {owner:=owner,sheet:=sheet,widget:=widget,beforeText:=beforeText,afterText:=afterText,anchor:=cell,endpoint:=cell,sheetPrefix:=sheetPrefix}

def extendFormulaPick (row col : Nat) : Engine Unit := do
  let some p ← formulaPick.get | return
  if p.owner != (← selected.get) || p.sheet != (← model.get).active then clearFormulaPick; return
  let cell := min ((← model.get).sheet.size-1) (row*26+col-1)
  if cell != p.endpoint then updateFormulaPick {p with endpoint:=cell}

def finishFormulaPick : Engine Unit := do
  cmd #["set","::calcPicking","0"]
  if let some p ← formulaPick.get then
    cmd #["focus",p.widget]


def refreshValues : Engine Sheet := do
  let m ← model.get
  let (previous, values) ← renderedSheet.get
  if previous == m.toSnapshot then return values
  let mut cache := Incremental.synchronize (← calculationCache.get) m.book
  let mut next := #[]
  -- Every cell is read from the cache's copy of the workbook, in which each formula has
  -- been calculated once, in dependency order (see `Incremental.settle`).
  for r in [0:m.sheet.size/26] do
    let mut row := #[]
    let mut changed := false
    for c in [0:26] do
      let i := r*26+c
      let (direct,updated) := Incremental.display cache m.active i
      -- Replace the cache before reading from it again, so that no second copy of it
      -- is alive while `display` adds a result (that would copy every stored result).
      cache := updated
      let text := Presentation.shownFrom cache.book m.active i direct
      row := row.push text
      next := next.push text
      if values[i]? != some text then changed := true
    if changed then
      let list := tclList row
      cmd #[".grid", "item", toString r, "-values", list]
  cmdIfDefined (#["calcSetOccupied"] ++ m.sheet.entries.toList.toArray.map (fun (i,_) => toString i))
  calculationCache.set cache
  renderedSheet.set (m.toSnapshot, next)
  return next

/-- The toolkit size for a cell size. Cell size 13 is the default and maps to the
toolkit's own default size; other sizes are scaled in proportion, never below 1. -/
def toolkitSize (cellSize : Nat) (defaultSize : Int := 13) : Int :=
  let scaled : Int := max 1 ((cellSize * defaultSize.natAbs + 6) / 13)
  if defaultSize < 0 then -scaled else scaled

def cellFont (st : Phase2.CellStyle) (defaultFamily : String := "Helvetica") (defaultSize : Int := 13) : String :=
  tclList (#[if st.fontFamily == "default" then defaultFamily else Presentation.fontName st.fontFamily,toString (toolkitSize st.fontSize defaultSize),if st.bold then "bold" else "normal",if st.italic then "italic" else "roman"] ++ (if st.underline then #["underline"] else #[]) ++ (if st.strike then #["overstrike"] else #[]))

def refreshStyles : Engine Unit := do
  let m ← model.get
  let s := m.book[m.active]!
  let next := (s.styles,s.columns)
  if (← paintedStyles.get) == some next then return
  let old := (← paintedStyles.get).getD (#[],#[])
  for st in old.1 do
    cmd #[".grid","tag","delete","style"++toString st.cell]
  for st in s.styles do
    let font := cellFont st (← defaultFamily.get) (← defaultSize.get)
    let tag := "style"++toString st.cell
    cmd #[".grid","tag","configure",tag,"-font",font,"-foreground",st.foreground,"-background",st.background]
    cmd #[".grid","tag","cell","add",tag,tclList #[tclList #[toString (st.cell/26),String.singleton (Char.ofNat (65+st.cell%26))]]]
  for c in [:26] do
    let style := (s.columns.find? (·.column == c)).getD {column:=c}
    cmd #[".grid","column",String.singleton (Char.ofNat (65+c)),"-width",toString style.width,"-anchor",style.alignment]
  cmdIfDefined (#["calcSetTextLayouts"] ++ s.styles.flatMap (fun st => #[toString st.cell,st.textLayout]))
  paintedStyles.set (some next)

def objectUIScript : String := "# All data enters these procedures as Tcl arguments, never evaluated as script.\nproc calcObjectsStart {sheet} {\n    catch {destroy .objects}\n    foreach name [image names] {if {[string match calcObjectPhoto* $name]} {image delete $name}}\n    toplevel .objects\n    wm title .objects \"Sheet objects — $sheet\"\n    ttk::notebook .objects.tabs\n    pack .objects.tabs -fill both -expand 1 -padx 12 -pady 12\n    wm geometry .objects 700x440\n}\nproc calcObjectPage {index title} {\n    set frame .objects.tabs.p$index\n    ttk::frame $frame\n    .objects.tabs add $frame -text $title\n    return $frame\n}\nproc calcCheckPNG {bytes} {\n    if {[string length $bytes] < 24 || [string length $bytes] > 1400000 || [string range $bytes 0 7] ne \"\\x89PNG\\r\\n\\x1a\\n\"} {error \"Choose a PNG image smaller than 1.4 MB.\"}\n    binary scan [string range $bytes 16 23] II width height\n    if {$width < 1 || $height < 1 || $width > 4096 || $height > 4096 || $width*$height > 4000000} {error \"PNG dimensions must be at most 4096 per side and 4 million pixels.\"}\n}\nproc calcCheckPicture {data} {\n    # LeanCalc has read the chosen file and passes its contents; no file is opened here.\n    set bytes [binary decode base64 -strict $data]\n    calcCheckPNG $bytes\n    # Decode once to reject malformed PNGs before storing them.\n    set picture [image create photo -data $bytes -format png]\n    image delete $picture\n    return $data\n}\nproc calcObjectImage {frame data} {\n    set bytes [binary decode base64 -strict $data]\n    calcCheckPNG $bytes\n    set original [image create photo -data $bytes -format png]\n    set scale [expr {max(1,int(ceil([image width $original]/640.0)),int(ceil([image height $original]/340.0)))}]\n    set photo [image create photo calcObjectPhoto[string map {. _} $frame]]\n    $photo copy $original -subsample $scale $scale\n    image delete $original\n    ttk::label $frame.image -image $photo\n    pack $frame.image -expand 1 -padx 12 -pady 12\n}\n"

/-- The question asked for the name of a new sheet object of the given kind. -/
def objectPrompt (kind : String) : String :=
  match kind with
  | "name" => "Name for selected range (letters and underscores)"
  | "validation" => "Name for this validation rule"
  | "condition" => "Name for this conditional format"
  | "chart" => "Chart title"
  | "pivot" => "Pivot table title"
  | _ => "Title"
def promptArg (supplied : Option String) (title : String) (initial : String := "") : Engine String :=
  match supplied with | some s => pure s | none => tk #["calcPrompt",title,initial]

def refreshConditions : Engine Unit := do
  let m ← model.get
  let mut next := []
  if m.book[m.active]!.objects.any (·.kind == "condition") then
    let values := Incremental.valuesFrom (← calculationCache.get) m.book
    for (i,_) in m.sheet.entries.toList do
      let color := Features.colorAt values m.active i
      if color != "" then next := (i,color)::next
  let old ← paintedConditions.get
  if old == next then return
  for (i,_) in old do cmd #[".grid","tag","delete","condition"++toString i]
  for (i,color) in next do
    let tag := "condition"++toString i
    cmd #[".grid","tag","configure",tag,"-background",color]
    cmd #[".grid","tag","cell","add",tag,tclList #[tclList #[toString (i/26),String.singleton (Char.ofNat (65+i%26))]]]
  paintedConditions.set next

def showObjects : Engine Unit := do
  let m ← model.get
  let s := m.book[m.active]!
  cmd #["calcObjectsStart",s.name]
  for index in [:s.objects.size] do
    let o := s.objects[index]!
    cmd #["calcObjectPage",toString index,o.title]
    let frame := ".objects.tabs.p" ++ toString index
    if o.kind == "chart" then
      let values ← unwrap (Features.series (Incremental.valuesFrom (← calculationCache.get) m.book) m.active o)
      let lo := values.foldl (fun n p => min n p.2) 0
      let hi := values.foldl (fun n p => max n p.2) 0
      let span := if hi == lo then 1 else hi-lo
      let y := fun n => 30+((hi-n)*260/span).floor.toNat
      let base := y 0
      let step := 600 / max 1 values.size
      let canvas := frame++".chart"
      cmd #["canvas",canvas,"-width","660","-height","360","-background","white","-highlightthickness","0"]
      cmd #["pack",canvas,"-fill","both","-expand","1"]
      cmd #[canvas,"create","text","25","15","-anchor","w","-text",o.title]
      cmd #[canvas,"create","line","25",toString base,"635",toString base,"-fill","#888888"]
      let mut points := #[canvas,"create","line"]
      for k in [:values.size] do
        let (label,value) := values[k]!
        let x := 25+k*step
        let yy := y value
        if o.options[0]! == "line" then
          points := points ++ #[toString (x+step/2),toString yy]
          cmd #[canvas,"create","oval",toString (x+step/2-3),toString (yy-3),toString (x+step/2+3),toString (yy+3),"-fill","#16856b","-outline",""]
        else cmd #[canvas,"create","rectangle",toString x,toString (min yy base),toString (x+max 1 (step-2)),toString (max yy base),"-fill","#16856b","-outline",""]
        if values.size <= 12 then
          cmd #[canvas,"create","text",toString (x+step/2),"315","-text",String.ofList (label.toList.take 12),"-width",toString (max 30 step)]
          cmd #[canvas,"create","text",toString (x+step/2),toString (if value < 0 then yy+10 else yy-10),"-text",MathFunctions.general value]
      if o.options[0]! == "line" && values.size >= 2 then cmd (points ++ #["-fill","#16856b","-width","2"])
    else if o.kind == "image" then cmd #["calcObjectImage",frame,o.data]
    else
      let info := o.kind ++ ": " ++ o.title ++ "\nRange: " ++ address o.first ++ ":" ++ address o.last ++ "\n" ++ String.intercalate ", " o.options.toList ++ "\n" ++ o.data
      cmd #["ttk::label",frame++".info","-text",info,"-wraplength","620","-padding","20"]
      cmd #["pack",frame++".info","-anchor","nw"]
  if s.objects.isEmpty then
    cmd #["ttk::label",".objects.empty","-text","No objects in this sheet. Use the Insert and Data menus to add them.","-padding","20"]
    cmd #["pack",".objects.empty"]

def refreshFilter : Engine Unit := do
  let m ← model.get
  let text ← filterText.get
  if text == "" then
    if ← filterPainted.get then
      for r in [:m.sheet.size/26] do cmd #[".grid","move",toString r,"","end"]
      filterPainted.set false
    return
  filterPainted.set true
  if m.active != (← filteredSheet.get) then
    filterText.set ""
    for r in [:(← model.get).sheet.size/26] do cmd #[".grid","move",toString r,"","end"]
    return
  let rows := Presentation.filterRows m (← filterColumn.get) text
  for r in [:(← model.get).sheet.size/26] do
    if rows.contains r then cmd #[".grid","move",toString r,"","end"]
    else cmd #[".grid","detach",toString r]

def refresh : Engine Unit := do
  clearFormulaPick
  cmd #["set", "::calcAway", "0"]
  cmd #["if","[focus] eq {.grid.editor}","focus .grid"]
  cmd #["set", "::calcEditing", "0"]
  cmd #[".grid.editor", "configure", "-state", "readonly", "-textvariable", "::calcDisplay"]
  cmd #[".grid.editor", "selection", "clear"]
  cmd #[".grid.editor", "xview", "moveto", "0"]
  let m ← model.get
  let s := m.sheet
  let rows := s.size/26
  let previousRows ← gridRows.get
  if rows > previousRows then
    for r in [previousRows:rows] do cmd #[".grid","insert","","end","-id",toString r,"-text",toString (r+1)]
  else if rows < previousRows then
    for r in [rows:previousRows] do cmd #[".grid","delete",toString r]
  gridRows.set rows
  selected.modify (min (s.size-1))
  let values ← refreshValues
  let names := tclList (m.book.map (·.name))
  cmd #["calcSyncSheets",names,toString m.active]
  paintSelection
  refreshStyles
  refreshConditions
  refreshFilter
  cmdIfDefined #["calcLayoutRows"]
  let i ← selected.get
  let st := Presentation.styleAt m.book[m.active]! i
  cmd #[".grid.editor","configure","-font",cellFont st (← defaultFamily.get) (← defaultSize.get),"-foreground",st.foreground,"-background",st.background,"-readonlybackground",st.background]
  cmdIfDefined #["calcSyncFormat",Presentation.fontName st.fontFamily,toString st.fontSize,if st.bold then "1" else "0",if st.italic then "1" else "0",if st.underline then "1" else "0",if st.strike then "1" else "0",st.foreground,st.background,st.numberFormat,st.textLayout]
  let rect ← currentRect
  let label := if rect.top == rect.bottom && rect.left == rect.right then address i else address (rect.top*26+rect.left) ++ ":" ++ address (rect.bottom*26+rect.right)
  cmd #[".addr","configure","-text",label]
  cmd #["set", "::calcDraft", s[i]!]
  cmd #["set", "::calcDisplay", values[i]!]
  cmd #["set", "::calcRow", toString (i/26)]
  cmd #["set", "::calcColumn", String.singleton (Char.ofNat (65+i%26))]
  cmd #[".grid","selection","set", ""]
  cmd #[".grid","focus",toString (i/26)]
  cmd #["calcRevealCell"]
  let path ← filePath.get
  cmd #["wm","title",".",(if (← model.get).book != (← saved.get) then "* " else "") ++ "LeanCalc " ++ releaseName ++ " - " ++ (if path == "" then "Untitled" else path)]
  cmd #[".status","configure","-text",address i ++ "  |  " ++ values[i]! ++ ""]

def beginCellEdit (replacement : Option String := none) : Engine Unit := do
  clearFormulaPick
  paintSelection
  if let some text := replacement then cmd #["set", "::calcDraft", text]
  cmd #["set", "::calcEditing", "1"]
  cmd #[".grid.editor", "configure", "-state", "normal", "-textvariable", "::calcDraft"]
  cmd #["calcRevealCell"]
  cmd #["calcPlaceEditor"]
  cmd #[".grid.editor", "selection", "clear"]
  cmd #[".grid.editor", "icursor", "end"]
  cmd #[".grid.editor", "xview", "end"]
  cmd #["focus", ".grid.editor"]

def moveCell (i : Nat) (direction : String) (size : Nat := 2600) : Nat :=
  match direction with
  | "down" => if i+26 < size then i+26 else i
  | "up" => if i >= 26 then i-26 else i
  | "left" => if i%26 > 0 then i-1 else i
  | "right" => if i%26 < 25 then i+1 else i
  | "next" => min (size-1) (i+1)
  | "previous" => i-1
  | _ => i

/-- Where Enter, Tab and the arrow keys take the selection, and the Tab run
afterwards. Tab and Shift-Tab start or continue a run. Enter after a run goes
to the next row in the column where the run began, as in Excel; with no run it
goes straight down. Any other direction ends the run. -/
def moveWithRun (i : Nat) (direction : String) (size sheet : Nat) (run : Option TabRun) : Nat × Option TabRun :=
  let live := run.filter fun r => r.cell == i && r.sheet == sheet
  match direction with
  | "next" | "previous" =>
    let j := moveCell i direction size
    (j, some {column := (live.map (·.column)).getD (i%26), cell := j, sheet := sheet})
  | "enter" =>
    match live with
    | some r => let j := (i/26+1)*26+r.column; (if j < size then j else i, none)
    | none => (moveCell i "down" size, none)
  | _ => (moveCell i direction size, none)

-- Draw separators inside the widget's layouts so they follow scrolling,
-- column resizing and selection without overlay widgets intercepting clicks.
-- Tk tiles image elements; it does not scale them. A 1x1 image performs one
-- native image draw per pixel of every line, even on a navigation-only repaint.
-- Long strips preserve one-pixel thickness with only a few image draws per line.
def setupGridStyle : Engine Unit := do
  script "image create photo calcGridHorizontal -width 4096 -height 1; calcGridHorizontal put #d9d9d9 -to 0 0 4096 1"
  script "image create photo calcGridVertical -width 1 -height 4096; calcGridVertical put #d9d9d9 -to 0 0 1 4096"
  script "ttk::style element create LeanCalc.gridHorizontal image calcGridHorizontal -sticky ew -width 1 -height 1"
  script "ttk::style element create LeanCalc.gridVertical image calcGridVertical -sticky ns -width 1 -height 1"
  script "ttk::style layout LeanCalc.Treeview.Row {Treeitem.row -sticky nswe -children {LeanCalc.gridHorizontal -side bottom -sticky ew}}"
  script "ttk::style layout LeanCalc.Treeview.Separator {LeanCalc.gridVertical -sticky nswe}"
  script "ttk::style configure LeanCalc.Treeview -background white -fieldbackground white -foreground #202020 -columnseparatorwidth 1 -rowheight [expr {[font metrics TkDefaultFont -linespace] + 6}]"
  script "ttk::style map LeanCalc.Treeview -background {selected #e2f0d9} -foreground {selected #202020}"

def cellUIScript : String :=
  "set ::calcDraft {}\n" ++
  "set ::calcDisplay {}\n" ++
  "set ::calcEditing 0\n" ++
  "set ::calcRow 0\n" ++
  "set ::calcColumn A\n" ++
  "set ::calcPlacePending {}\n" ++
  "set ::calcPicking 0\n" ++
  "set ::calcDragMode none\n" ++
  "proc calcQueuePlace {} {\n" ++
  "    if {$::calcPlacePending eq {}} {\n" ++
  "        set ::calcPlacePending [after idle calcPlaceEditor]\n" ++
  "    }\n" ++
  "}\n" ++
  "proc calcPlaceEditor {} {\n" ++
  "    set ::calcPlacePending {}\n" ++
  "    if {[info commands calcPaintText] ne {}} {calcPaintText}\n" ++
  "    if {![winfo exists .grid.editor]} {return}\n" ++
  "    # A formula is being built while another sheet is on show: the cell it belongs to\n" ++
  "    # is not on this sheet, so no editing box is drawn here. The formula bar shows it.\n" ++
  "    if {[info exists ::calcAway] && $::calcAway} {place forget .grid.editor; return}\n" ++
  "    if {!$::calcEditing && [info commands calcActiveTextOverlay] ne {} && [calcActiveTextOverlay]} {place forget .grid.editor; return}\n" ++
  "    set box [.grid bbox $::calcRow $::calcColumn]\n" ++
  "    if {$box eq {}} {place forget .grid.editor; return}\n" ++
  "    lassign $box x y width height\n" ++
  "    # While a cell is being edited its editor stays on screen, cut to the part of the\n" ++
  "    # cell that is in view, so that it keeps the keyboard.\n" ++
  "    if {$::calcEditing && $y+$height <= [winfo height .grid]} {\n" ++
  "        set right [expr {min($x+$width,[winfo width .grid])}]\n" ++
  "        set x [expr {max($x,0)}]\n" ++
  "        if {$right-$x >= 12} {\n" ++
  "            place .grid.editor -x $x -y $y -width [expr {$right-$x}] -height $height\n" ++
  "            raise .grid.editor\n" ++
  "            return\n" ++
  "        }\n" ++
  "    }\n" ++
  "    # A cell that ends exactly at the grid's edge, as the last column and row do when\n" ++
  "    # scrolled fully, is wholly in view.\n" ++
  "    if {$x < 0 || $x+$width > [winfo width .grid] || $y+$height > [winfo height .grid]} {\n" ++
  "        place forget .grid.editor\n" ++
  "        return\n" ++
  "    }\n" ++
  "    place .grid.editor -x $x -y $y -width $width -height $height\n" ++
  "    raise .grid.editor\n" ++
  "}\n" ++
  "proc calcScrolled {axis first last} {\n" ++
  "    .${axis}s set $first $last\n" ++
  "    calcQueuePlace\n" ++
  "}\n" ++
  "proc calcRevealCell {} {\n" ++
  "    .grid see $::calcRow\n" ++
  "    set box [.grid bbox $::calcRow $::calcColumn]\n" ++
  "    if {$box ne {} && [winfo width .grid] > 1} {\n" ++
  "        lassign $box x y width height\n" ++
  "        set available [winfo width .grid]\n" ++
  "        set shift 0\n" ++
  "        if {$x < 1} {set shift [expr {$x-1}]}\n" ++
  "        if {$x+$width > $available} {set shift [expr {$x+$width-$available}]}\n" ++
  "        if {$shift != 0} {\n" ++
  "            set total [.grid column #0 -width]\n" ++
  "            foreach c [.grid cget -columns] {incr total [.grid column $c -width]}\n" ++
  "            .grid xview moveto [expr {[lindex [.grid xview] 0]+double($shift)/$total}]\n" ++
  "        }\n" ++
  "    }\n" ++
  "    calcQueuePlace\n" ++
  "}\n" ++
  "proc calcCellAt {x y} {\n    if {[.grid identify region $x $y] ne {cell}} {return {}}\n    set row [.grid identify row $x $y]\n    set column [.grid identify column $x $y]\n    if {$row eq {} || $column eq {} || $column eq {#0}} {return {}}\n    return [list $row [string range $column 1 end]]\n}\nproc calcTryPick {row column} {\n    set widget [focus]\n    if {$widget ne {.formula} && ($widget ne {.grid.editor} || !$::calcEditing)} {return 0}\n    set first -1\n    set last -1\n    if {[$widget selection present]} {\n        set first [$widget index sel.first]\n        set last [$widget index sel.last]\n    }\n    calc pickstart $row $column $widget [$widget index insert] $first $last\n    return $::calcPicking\n}\nproc calcClick {x y {extend 0}} {\n    set ::calcDragMode none\n    set cell [calcCellAt $x $y]\n    if {$cell eq {}} {return 0}\n    lassign $cell row column\n    if {[calcTryPick $row $column]} {\n        set ::calcDragMode pick\n        return 1\n    }\n    if {$extend} {calc extend $row $column} else {calc select $row $column}\n    set ::calcDragMode select\n    return 1\n}\nproc calcDrag {x y} {\n    if {$::calcDragMode eq {none}} {return 0}\n    set cell [calcCellAt $x $y]\n    if {$cell ne {}} {\n        lassign $cell row column\n        if {$::calcDragMode eq {pick}} {\n            calc pickmove $row $column\n        } else {\n            calc extend $row $column\n            set ::calcDragMode select\n        }\n    }\n    return 1\n}\nproc calcRelease {x y} {\n    set mode $::calcDragMode\n    if {$mode eq {pick}} {\n        calcDrag $x $y\n        calc pickend\n    }\n    set ::calcDragMode none\n    return [expr {$mode ne {none}}]\n}\n" ++
  "proc calcTyped {character state} {\n" ++
  "    # Keys held with Control, or with Command (Mac) or Alt (X11), are shortcuts, not text.\n" ++
  "    # Tk on Windows reports Alt as 131072 and Num Lock as 8, so 8 must not count there.\n" ++
  "    set shortcut [expr {[info commands ::tk] ne {} && [tk windowingsystem] eq {win32} ? 131076 : 12}]\n" ++
  "    if {$character ne {} && ($state & $shortcut) == 0 && [string is print -strict $character]} {\n" ++
  "        # A key that reaches the grid while a cell is being edited belongs to that edit:\n" ++
  "        # the editor could not take the keyboard, for example because it is out of view.\n" ++
  "        if {$::calcEditing} {append ::calcDraft $character; return}\n" ++
  "        calc type $character\n" ++
  "    }\n" ++
  "}\n"

def sheetTabsScript : String :=
  "set ::calcSheetNames {}\nset ::calcSheetActive -1\nproc calcRevealSheet {} {\n    set tab .sheetbar.tabs.items.t$::calcSheetActive\n    if {![winfo exists $tab]} {return}\n    update idletasks\n    set total [winfo reqwidth .sheetbar.tabs.items]\n    set width [winfo width .sheetbar.tabs]\n    .sheetbar.tabs configure -scrollregion [list 0 0 $total 38]\n    if {$total <= $width} {.sheetbar.tabs xview moveto 0; return}\n    set left [winfo x $tab]\n    set right [expr {$left+[winfo width $tab]}]\n    set offset [expr {[lindex [.sheetbar.tabs xview] 0]*$total}]\n    if {$left < $offset} {\n        .sheetbar.tabs xview moveto [expr {double($left)/$total}]\n    } elseif {$right > $offset+$width} {\n        .sheetbar.tabs xview moveto [expr {double($right-$width)/$total}]\n    }\n}\nproc calcSyncSheets {names active} {\n    if {$names eq $::calcSheetNames && $active == $::calcSheetActive} {return}\n    if {$names ne $::calcSheetNames} {\n        foreach child [winfo children .sheetbar.tabs.items] {destroy $child}\n        set i 0\n        foreach name $names {\n            set tab .sheetbar.tabs.items.t$i\n            frame $tab -background #f3f5f4 -borderwidth 0\n            button $tab.label -text $name -command [list calc sheet $i] -relief flat -borderwidth 0 -highlightthickness 0 -padx 16 -pady 7 -background #f3f5f4 -foreground #4b5550 -activebackground #e5eee8 -activeforeground #176b42 -font TkDefaultFont -takefocus 1\n            frame $tab.line -height 3 -background #f3f5f4\n            pack $tab.label -side top -fill both -expand 1\n            pack $tab.line -side bottom -fill x\n            pack $tab -side left -fill y\n            bind $tab.label <Double-Button-1> [list calcRenameTab $i]\n            incr i\n        }\n        set ::calcSheetNames $names\n    }\n    for {set i 0} {$i < [llength $names]} {incr i} {\n        set tab .sheetbar.tabs.items.t$i\n        set bg [expr {$i == $active ? {white} : {#f3f5f4}}]\n        set fg [expr {$i == $active ? {#176b42} : {#4b5550}}]\n        set line [expr {$i == $active ? {#217346} : {#f3f5f4}}]\n        $tab configure -background $bg\n        $tab.label configure -background $bg -foreground $fg\n        $tab.line configure -background $line\n    }\n    set ::calcSheetActive $active\n    calcRevealSheet\n}\nproc calcRenameTab {index} {\n    calc sheet $index\n    calc renamesheet\n}\n"

def formattingScript : String := "# Formatting commands send data as Tcl arguments; workbook strings are not scripts.\nproc calcSyncFormat {family size bold italic underline strike foreground background numberFormat {textLayout clip}} {\n    set ::calcFont $family\n    set ::calcFontSize $size\n    set ::calcBold $bold\n    set ::calcItalic $italic\n    set ::calcUnderline $underline\n    set ::calcStrike $strike\n    set ::calcTextColor $foreground\n    set ::calcFillColor $background\n    set ::calcTextLayout $textLayout\n    set ::calcNumberFormat [string totitle $numberFormat]\n    if {[winfo exists .toolbar.text]} {.toolbar.text configure -foreground $foreground}\n    if {[winfo exists .toolbar.fill]} {.toolbar.fill configure -background $background}\n}\nproc calcChooseColor {kind} {\n    set initial [expr {$kind eq \"textcolor\" ? $::calcTextColor : $::calcFillColor}]\n    set color [tk_chooseColor -initialcolor $initial -title [expr {$kind eq \"textcolor\" ? \"Text color\" : \"Cell fill color\"}]]\n    if {$color ne {}} {calc format \"$kind:$color\"}\n}\nproc calcToolTip {widget text} {\n    bind $widget <Enter> [list calcToolTipSchedule $widget $text]\n    bind $widget <Leave> {catch {after cancel $::calcTipTimer}; catch {destroy .tooltip}}\n    bind $widget <ButtonPress> {+catch {after cancel $::calcTipTimer}; catch {destroy .tooltip}}\n}\nproc calcToolTipSchedule {widget text} {\n    catch {after cancel $::calcTipTimer}\n    set ::calcTipTimer [after 600 [list calcToolTipShow $widget $text]]\n}\nproc calcToolTipShow {widget text} {\n    catch {destroy .tooltip}\n    toplevel .tooltip -background #303134\n    wm overrideredirect .tooltip 1\n    label .tooltip.label -text $text -background #303134 -foreground white -padx 7 -pady 4\n    pack .tooltip.label\n    wm geometry .tooltip +[winfo rootx $widget]+[expr {[winfo rooty $widget]+[winfo height $widget]+5}]\n}\nproc calcSetupToolbar {} {\n    ttk::style configure Format.Toolbutton -padding {7 4}\n    ttk::frame .toolbar -padding {8 5}\n    foreach {id label action tip} {open Open open {Open spreadsheet (⌘O)} save Save save {Save (⌘S)} undo ↶ undo {Undo (⌘Z)} redo ↷ redo {Redo (⇧⌘Z)}} {\n        ttk::button .toolbar.$id -text $label -style Format.Toolbutton -command [list calc $action] -takefocus 0\n        pack .toolbar.$id -side left -padx 1\n        calcToolTip .toolbar.$id $tip\n    }\n    ttk::separator .toolbar.sep -orient vertical\n    pack .toolbar.sep -side left -fill y -padx 7\n    ttk::combobox .toolbar.font -textvariable ::calcFont -values [lsort -dictionary -unique [font families]] -width 18 -state readonly\n    ttk::combobox .toolbar.size -textvariable ::calcFontSize -values {6 8 9 10 11 12 13 14 16 18 20 24 28 32 36 48 72 96} -width 3\n    pack .toolbar.font .toolbar.size -side left -padx 3\n    bind .toolbar.font <<ComboboxSelected>> {calc format \"font:$::calcFont\"}\n    bind .toolbar.size <<ComboboxSelected>> {calc format \"size:$::calcFontSize\"}\n    bind .toolbar.size <Return> {calc format \"size:$::calcFontSize\"; focus .grid; break}\n    calcToolTip .toolbar.font {Font family}\n    calcToolTip .toolbar.size {Font size (6–96)}\n    foreach {id text variable shortcut} {bold B calcBold ⌘B italic I calcItalic ⌘I underline U calcUnderline ⌘U strike S̶ calcStrike {Strikethrough}} {\n        ttk::checkbutton .toolbar.$id -text $text -style Format.Toolbutton -variable ::$variable -command [list calc format $id] -takefocus 0\n        pack .toolbar.$id -side left -padx 1\n        calcToolTip .toolbar.$id \"[string totitle $id] ($shortcut)\"\n    }\n    button .toolbar.text -text A -relief flat -borderwidth 0 -command {calcChooseColor textcolor} -padx 7 -takefocus 0\n    button .toolbar.fill -text ▧ -relief flat -borderwidth 0 -command {calcChooseColor fillcolor} -padx 7 -takefocus 0\n    pack .toolbar.text .toolbar.fill -side left -padx 2\n    calcToolTip .toolbar.text {Text color}\n    calcToolTip .toolbar.fill {Cell fill color}\n    ttk::separator .toolbar.sep2 -orient vertical\n    pack .toolbar.sep2 -side left -fill y -padx 7\n    ttk::combobox .toolbar.number -textvariable ::calcNumberFormat -values {General Number Currency Percent Date Fraction Scientific} -state readonly -width 10\n    pack .toolbar.number -side left -padx 3\n    bind .toolbar.number <<ComboboxSelected>> {calc format [string tolower $::calcNumberFormat]}\n    calcToolTip .toolbar.number {Number format}\n    foreach {id label align} {left ⏴ w center ☰ center right ⏵ e} {\n        ttk::button .toolbar.$id -text $label -style Format.Toolbutton -command [list calc align $align] -takefocus 0\n        pack .toolbar.$id -side left\n        calcToolTip .toolbar.$id \"Align selected columns $id\"\n    }\n    grid .toolbar -row 0 -column 0 -columnspan 5 -sticky ew\n    foreach w {.addr .fx .formula .apply} {grid configure $w -row 1}\n    grid configure .grid -row 2\n    grid configure .ys -row 2\n    grid configure .xs -row 3\n    grid configure .sheetbar -row 4\n    grid configure .status -row 5\n    grid rowconfigure . 1 -weight 0\n    grid rowconfigure . 2 -weight 1\n}\n"

def gridLayoutScript : String := "# Header gestures and text layout share the model's normal selection/undo paths.\nset ::calcTextLayouts {}\nset ::calcOccupied {}\nset ::calcTallRows {}\nset ::calcLayoutDirty 1\nset ::calcTextCanvases {}\nproc calcSetOccupied {args} {\n    set ::calcOccupied {}\n    foreach i $args {dict set ::calcOccupied $i 1}\n    set ::calcLayoutDirty 1\n}\nproc calcSetTextLayouts {args} {\n    set ::calcTextLayouts $args\n    set ::calcLayoutDirty 1\n}\nproc calcTextMode {i} {\n    if {[dict exists $::calcTextLayouts $i]} {return [dict get $::calcTextLayouts $i]}\n    return clip\n}\nproc calcTextStyle {row column} {\n    set i [expr {$row*26+$column-1}]\n    set font TkDefaultFont\n    set fg #202124\n    set bg #ffffff\n    if {[dict exists $::calcTextLayouts $i]} {\n        set font [.grid tag configure style$i -font]\n        set fg [.grid tag configure style$i -foreground]\n        set bg [.grid tag configure style$i -background]\n    }\n    # Mirror the grid's tag priority, including conditional and range colors.\n    foreach tag [.grid tag names] {\n        if {[.grid tag cell has $tag [list $row #$column]]} {\n            set color [.grid tag configure $tag -background]\n            if {$color ne {}} {set bg $color; break}\n        }\n    }\n    return [list $font $fg $bg]\n}\nproc calcLayoutRows {} {\n    if {!$::calcLayoutDirty} {return}\n    set ::calcLayoutDirty 0\n    if {![winfo exists .grid.measure]} {canvas .grid.measure -highlightthickness 0}\n    set heights {}\n    set unit [ttk::style lookup LeanCalc.Treeview -rowheight]\n    dict for {i mode} $::calcTextLayouts {\n        set row [expr {$i/26}]\n        set col [expr {$i%26+1}]\n        if {![.grid exists $row]} {continue}\n        set text [.grid set $row #$col]\n        if {$text eq {}} {continue}\n        lassign [calcTextStyle $row $col] font fg bg\n        if {$mode ne {wrap}} {\n            # One line of text still needs a row as tall as its font.\n            set height [expr {max(1,int(ceil(double([font metrics $font -linespace]+6)/$unit)))}]\n            if {$height > 1 && (![dict exists $heights $row] || $height > [dict get $heights $row])} {dict set heights $row $height}\n            continue\n        }\n        .grid.measure delete all\n        set item [.grid.measure create text 0 0 -anchor nw -text $text -font $font -width [expr {max(1,[.grid column #$col -width]-10)}]]\n        lassign [.grid.measure bbox $item] x y right bottom\n        set height [expr {max(1,int(ceil(double($bottom-$y+8)/$unit)))}]\n        if {![dict exists $heights $row] || $height > [dict get $heights $row]} {dict set heights $row $height}\n    }\n    foreach row [lsort -unique [concat [dict keys $::calcTallRows] [dict keys $heights]]] {\n        if {![.grid exists $row]} {continue}\n        set height [expr {[dict exists $heights $row] ? [dict get $heights $row] : 1}]\n        if {[.grid item $row -height] != $height} {.grid item $row -height $height}\n    }\n    set ::calcTallRows $heights\n    calcQueuePlace\n}\nproc calcActiveTextOverlay {} {\n    scan $::calcColumn %c code\n    return [expr {[calcTextMode [expr {$::calcRow*26+$code-65}]] ne {clip}}]\n}\nproc calcForwardText {widget sequence x y state} {\n    event generate .grid $sequence -x [expr {$x+[winfo x $widget]}] -y [expr {$y+[winfo y $widget]}] -state $state\n}\nproc calcPaintText {} {\n    set used {}\n    dict for {i mode} $::calcTextLayouts {\n        if {$mode eq {clip}} {continue}\n        set row [expr {$i/26}]\n        set col [expr {$i%26+1}]\n        if {![.grid exists $row]} {continue}\n        set box [.grid bbox $row #$col]\n        if {$box eq {}} {continue}\n        lassign $box x y width height\n        if {$y < 1 || $y >= [winfo height .grid]} {continue}\n        set text [.grid set $row #$col]\n        lassign [calcTextStyle $row $col] font fg bg\n        set left $x\n        set right [expr {$x+$width}]\n        set align [.grid column #$col -anchor]\n        if {$mode eq {overflow} && $text ne {}} {\n            set need [expr {[font measure $font -displayof .grid [lindex [split $text \\n] 0]]+10}]\n            if {$align in {w center}} {\n                for {set c [expr {$col+1}]} {$c <= 26 && $right-$x < $need} {incr c} {\n                    if {[dict exists $::calcOccupied [expr {$row*26+$c-1}]]} {break}\n                    incr right [.grid column #$c -width]\n                }\n            }\n            if {$align in {e center}} {\n                for {set c [expr {$col-1}]} {$c >= 1 && $x+$width-$left < $need} {incr c -1} {\n                    if {[dict exists $::calcOccupied [expr {$row*26+$c-1}]]} {break}\n                    incr left -[.grid column #$c -width]\n                }\n            }\n        }\n        set visibleLeft [expr {max(1,$left)}]\n        set visibleRight [expr {min([winfo width .grid]-1,$right)}]\n        if {$visibleRight <= $visibleLeft} {continue}\n        set w .grid.text$i\n        if {![winfo exists $w]} {\n            canvas $w -highlightthickness 0 -borderwidth 0\n            foreach sequence {<Button-1> <Shift-Button-1> <B1-Motion> <ButtonRelease-1>} {\n                bind $w $sequence [format {calcForwardText %%W %s %%x %%y %%s; break} $sequence]\n            }\n            bind $w <Double-Button-1> {calcForwardText %W <Button-1> %x %y %s; if {!$::calcPicking} {calc begin}; break}\n            bind $w <MouseWheel> {event generate .grid <MouseWheel> -delta %D -state %s; break}\n            foreach sequence [calcContextButtons] {bind $w $sequence {calcContextFrom %W %x %y; break}}\n        }\n        dict set used $w 1\n        $w configure -background $bg\n        $w delete all\n        set tx [expr {$x-$visibleLeft+5}]\n        set anchor nw\n        set justify left\n        if {$align eq {e}} {set tx [expr {$x+$width-$visibleLeft-5}]; set anchor ne; set justify right}\n        if {$align eq {center}} {set tx [expr {$x+$width/2-$visibleLeft}]; set anchor n; set justify center}\n        set wrap [expr {$mode eq {wrap} ? max(1,$width-10) : 0}]\n        if {$mode eq {overflow}} {set text [lindex [split $text \\n] 0]}\n        $w create text $tx 4 -anchor $anchor -justify $justify -text $text -font $font -fill $fg -width $wrap -tags text\n        if {$row == $::calcRow && \"[format %c [expr {64+$col}]]\" eq $::calcColumn} {\n            $w create rectangle [expr {$x-$visibleLeft+1}] 1 [expr {$x+$width-$visibleLeft-2}] [expr {$height-2}] -outline #217346 -width 2\n        }\n        place $w -x $visibleLeft -y $y -width [expr {$visibleRight-$visibleLeft-1}] -height [expr {min($height-1,[winfo height .grid]-$y-1)}]\n        raise $w\n    }\n    dict for {w unused} $::calcTextCanvases {if {![dict exists $used $w]} {destroy $w}}\n    set ::calcTextCanvases $used\n    if {$::calcEditing} {raise .grid.editor}\n}\nrename calcClick calcBodyClick\nproc calcClick {x y {extend 0}} {\n    set region [.grid identify region $x $y]\n    set column [.grid identify column $x $y]\n    if {$region eq {separator} && $column ne {#0}} {\n        set ::calcResizeColumn [expr {[string range $column 1 end]-1}]\n        set ::calcResizeX $x\n        set ::calcResizeWidth [.grid column $column -width]\n        set ::calcResizeMoved 0\n        set ::calcDragMode resize\n        return 1\n    }\n    if {$region eq {heading}} {\n        if {$column eq {#0}} {calc headerselect all 0} else {calc headerselect column [expr {[string range $column 1 end]-1}] $extend}\n        set ::calcDragMode headercolumn\n        return 1\n    }\n    if {$column eq {#0}} {\n        set row [.grid identify row $x $y]\n        if {$row ne {}} {calc headerselect row $row $extend; set ::calcDragMode headerrow; return 1}\n    }\n    return [calcBodyClick $x $y $extend]\n}\nrename calcDrag calcBodyDrag\nproc calcDrag {x y} {\n    set mode $::calcDragMode\n    if {$mode eq {resize}} {\n        if {abs($x-$::calcResizeX) >= 3} {set ::calcResizeMoved 1}\n        if {$::calcResizeMoved} {\n            .grid column #[expr {$::calcResizeColumn+1}] -width [expr {max(35,$::calcResizeWidth+$x-$::calcResizeX)}]\n            set ::calcLayoutDirty 1\n            calcLayoutRows\n        }\n        return 1\n    }\n    if {$mode in {headercolumn headerrow}} {\n        if {$mode eq {headercolumn}} {\n            set col [.grid identify column $x $y]\n            if {$col ni {{} #0}} {calc headerselect column [expr {[string range $col 1 end]-1}] 1}\n        } else {\n            set row [.grid identify row $x $y]\n            if {$row ne {}} {calc headerselect row $row 1}\n        }\n        set ::calcDragMode $mode\n        return 1\n    }\n    return [calcBodyDrag $x $y]\n}\nrename calcRelease calcBodyRelease\nproc calcRelease {x y} {\n    if {$::calcDragMode eq {resize}} {\n        calcDrag $x $y\n        if {$::calcResizeMoved} {calc setcolumnwidth $::calcResizeColumn [.grid column #[expr {$::calcResizeColumn+1}] -width]} else {calc autofit $::calcResizeColumn}\n        set ::calcDragMode none\n        return 1\n    }\n    return [calcBodyRelease $x $y]\n}\n\n# The right-click menu (.gridMenu, filled by setupUI with the row and column commands).\n# A right-click on a cell or on a row or column header first selects what was clicked,\n# with the command a left click there sends, so that the menu acts on it. A click inside\n# the selection keeps the selection. On a Mac, Control-click is a right-click too.\nproc calcContextButtons {} {\n    if {[info commands ::tk] ne {} && [tk windowingsystem] eq {aqua}} {return {<Button-3> <Control-Button-1>}}\n    return {<Button-3>}\n}\n# Whether a cell is selected: it is the active cell, or it has the range tag, which marks\n# the selection when it has more than one cell. Columns count from 1.\nproc calcIsSelected {row column} {\n    if {$row eq $::calcRow && [format %c [expr {64+$column}]] eq $::calcColumn} {return 1}\n    return [.grid tag cell has range [list $row #$column]]\n}\nproc calcRowCount {} {\n    set rows [llength [.grid children {}]]\n    # A filter detaches the rows it hides; they are still rows of the sheet.\n    if {![catch {.grid detached} hidden]} {incr rows [llength $hidden]}\n    return $rows\n}\n# The selection command a right-click at x y sends first, as a list of words: {} when\n# what was clicked is already selected, and none where there is no cell or header\n# (the corner, a column divider, below the last row).\nproc calcContextSelection {x y} {\n    set region [.grid identify region $x $y]\n    set column [.grid identify column $x $y]\n    if {$region eq {separator}} {return none}\n    if {$region eq {heading}} {\n        if {$column in {{} #0}} {return none}\n        set c [string range $column 1 end]\n        if {[calcIsSelected 0 $c] && [calcIsSelected [expr {[calcRowCount]-1}] $c]} {return {}}\n        return [list headerselect column [expr {$c-1}] 0]\n    }\n    set row [.grid identify row $x $y]\n    if {$row eq {}} {return none}\n    if {$column eq {#0}} {\n        if {[calcIsSelected $row 1] && [calcIsSelected $row 26]} {return {}}\n        return [list headerselect row $row 0]\n    }\n    if {$region ne {cell} || $column eq {}} {return none}\n    set c [string range $column 1 end]\n    if {[calcIsSelected $row $c]} {return {}}\n    return [list select $row $c]\n}\nproc calcContextMenu {x y} {\n    # While a formula is being built on another sheet, a cell clicked there is added to\n    # the formula; selecting it would store the formula and go back to its own sheet.\n    if {[info exists ::calcAway] && $::calcAway} {return}\n    set selection [calcContextSelection $x $y]\n    if {$selection eq {none}} {return}\n    set ::calcDragMode none\n    if {$selection ne {}} {calc {*}$selection}\n    tk_popup .gridMenu [expr {[winfo rootx .grid]+$x}] [expr {[winfo rooty .grid]+$y}]\n}\n# A right-click on the cell editor or on painted text, which lie over the grid.\nproc calcContextFrom {widget x y} {\n    calcContextMenu [expr {$x+[winfo x $widget]}] [expr {$y+[winfo y $widget]}]\n}\nproc calcSetupContextMenu {} {\n    foreach sequence [calcContextButtons] {\n        bind .grid $sequence {calcContextMenu %x %y; break}\n        bind .grid.editor $sequence {calcContextFrom %W %x %y; break}\n    }\n}\n\n# Size and place the main window at start-up. The size is the one remembered\n# from last time, or a standard size that grows with the screen; it is never\n# larger than the main display, and the window is centred there so that it\n# does not open small in a corner or on another display.\nproc calcWindowPlacement {size screenWidth screenHeight} {\n    if {![regexp {^([0-9]+)x([0-9]+)$} $size -> width height]} {\n        set width [expr {max(1080, min(1600, int($screenWidth*0.75)))}]\n        set height [expr {max(680, min(1000, int($screenHeight*0.78)))}]\n    }\n    set width [expr {max(640, min($width, $screenWidth-40))}]\n    set height [expr {max(360, min($height, $screenHeight-120))}]\n    set x [expr {max(0, ($screenWidth-$width)/2)}]\n    set y [expr {max(30, ($screenHeight-$height)/3)}]\n    return ${width}x${height}+$x+$y\n}\nproc calcPlaceWindow {size} {\n    wm geometry . [calcWindowPlacement $size [winfo screenwidth .] [winfo screenheight .]]\n}\n"

def shortcutsScript : String := "# Spreadsheet bindings are installed before the grid's catch-all KeyPress.\n# Text editing keeps the entry widget's clipboard and selection semantics.\nproc calcShortcut {widget args} {\n    if {[winfo toplevel $widget] ne {.}} {return 0}\n    set action [lindex $args 0]\n    set textEditing [expr {$widget eq {.formula} || ($widget eq {.grid.editor} && $::calcEditing) || [winfo class $widget] in {TCombobox TSpinbox}}]\n    if {$textEditing && $action eq {paste} && [calcPasteLines $widget]} {return 1}\n    if {$textEditing && $action in {copy cut paste selectall}} {\n        if {$action eq {selectall}} {$widget selection range 0 end} else {\n            event generate $widget <<[string totitle $action]>>\n        }\n        return 1\n    }\n    calc {*}$args\n    return 1\n}\n# Pasting text of several lines while a cell is being typed in. A cell holds\n# one line, so the lines go into the cells below, one line each (tabs go\n# across), exactly as Paste does when no cell is being edited. If the cell\n# being edited already has text, ask first. Returns 1 when it handled the paste.\nproc calcClipboardLines {text} {\n    set body [string trimright [string map [list \"\\r\\n\" \"\\n\" \"\\r\" \"\\n\"] $text] \"\\n\"]\n    if {[string first \"\\n\" $body] < 0} {return 0}\n    return [llength [split $body \"\\n\"]]\n}\nproc calcPasteLines {widget} {\n    if {$widget ni {.grid.editor .formula}} {return 0}\n    if {[catch {clipboard get} text]} {return 0}\n    set lines [calcClipboardLines $text]\n    if {$lines < 2} {return 0}\n    if {[$widget get] ne {}} {\n        set answer [tk_messageBox -type yesnocancel -default yes -icon question -title LeanCalc \\\n            -message \"Paste $lines lines into $lines cells going down?\" \\\n            -detail \"Yes replaces this cell and the cells below it. No keeps all the text in this one cell.\"]\n        if {$answer eq {cancel}} {return 1}\n        if {$answer ne {yes}} {return 0}\n    }\n    calc cancel\n    calc paste\n    return 1\n}\n# When Save is refused because another program changed the file, offer the\n# ways out in the same window instead of a bare OK. Nothing has been written\n# when this is shown. Each button sends an ordinary command, the same one as\n# the menu: Save As, or Open on this workbook's own file, which asks about\n# unsaved changes before it replaces anything.\nset ::calcConflictMessage {File changed on disk. Use Save As to keep both versions.}\nproc calcDocumentPath {} {\n    if {[regexp {^(?:\\* )?LeanCalc [^ ]+ - (/.*)$} [wm title .] -> path]} {return $path}\n    return {}\n}\nproc calcConflictChoice {choice path} {\n    if {$choice == 0} {return [list calc saveas]}\n    if {$choice == 1 && $path ne {}} {return [list calc opendocuments $path]}\n    return {}\n}\n# A small window with a message and named buttons, for the places where the\n# standard message box cannot name its buttons. The buttons are shown left to\n# right in the order given. Returns the index of the button pressed; Return\n# presses the default one, and Escape or closing the window gives the cancel one.\nproc calcChoose {message detail default cancel args} {\n    set w .choice\n    catch {destroy $w}\n    toplevel $w\n    wm title $w LeanCalc\n    wm resizable $w 0 0\n    catch {wm transient $w .}\n    ttk::frame $w.f -padding {22 18 22 16}\n    pack $w.f -fill both -expand 1\n    if {[lsearch -exact [image names] ::tk::icons::warning] >= 0} {\n        ttk::label $w.f.icon -image ::tk::icons::warning\n        grid $w.f.icon -row 0 -column 0 -rowspan 2 -sticky n -padx {0 16}\n    }\n    ttk::label $w.f.message -text $message -wraplength 400 -justify left -font TkCaptionFont\n    grid $w.f.message -row 0 -column 1 -sticky w\n    if {$detail ne {}} {\n        ttk::label $w.f.detail -text $detail -wraplength 400 -justify left\n        grid $w.f.detail -row 1 -column 1 -sticky w -pady {8 0}\n    }\n    ttk::frame $w.f.buttons\n    grid $w.f.buttons -row 2 -column 0 -columnspan 2 -sticky e -pady {18 0}\n    set index 0\n    foreach label $args {\n        ttk::button $w.f.buttons.b$index -text $label -command [list set ::calcChosen $index]\n        if {$index == $default} {$w.f.buttons.b$index configure -default active}\n        pack $w.f.buttons.b$index -side left -padx {8 0}\n        incr index\n    }\n    bind $w <Return> [list set ::calcChosen $default]\n    bind $w <Escape> [list set ::calcChosen $cancel]\n    wm protocol $w WM_DELETE_WINDOW [list set ::calcChosen $cancel]\n    catch {::tk::PlaceWindow $w widget .}\n    catch {grab $w}\n    focus $w\n    vwait ::calcChosen\n    catch {grab release $w}\n    destroy $w\n    return $::calcChosen\n}\nproc calcSaveConflict {} {\n    set path [calcDocumentPath]\n    set message \"Another program changed this file after LeanCalc last read it.\"\n    set detail \"Nothing has been written. Save As keeps both versions.\"\n    if {$path eq {}} {\n        set choice [lindex {2 0} [calcChoose $message $detail 1 0 Cancel \"Save As...\"]]\n    } else {\n        append detail \" Reload opens the version on disk in place of this workbook; LeanCalc first asks whether to save your changes.\"\n        set choice [lindex {1 2 0} [calcChoose $message $detail 2 1 Reload Cancel \"Save As...\"]]\n    }\n    set next [calcConflictChoice $choice $path]\n    if {$next ne {}} {after idle $next}\n    return ok\n}\n# Close, Quit, New and Open ask about unsaved changes with the usual Mac choices.\nproc calcSavePrompt {} {\n    set answer [lindex {no cancel yes} [calcChoose \"Do you want to save the changes to this workbook?\" \\\n        \"Your changes will be lost if you don't save them.\" 2 1 \"Don't Save\" Cancel Save]]\n    # Anything unexpected counts as Cancel: never save or discard without a clear answer.\n    return [expr {$answer in {yes no} ? $answer : \"cancel\"}]\n}\nif {[info commands calcPlainMessageBox] eq {} && [info commands tk_messageBox] ne {}} {\n    rename tk_messageBox calcPlainMessageBox\n    proc tk_messageBox {args} {\n        if {[llength $args] % 2 == 0 && [dict exists $args -message] && [dict get $args -message] eq $::calcConflictMessage} {\n            return [calcSaveConflict]\n        }\n        if {[llength $args] % 2 == 0 && [dict exists $args -message] && [dict get $args -message] eq {Save changes to this workbook?}} {\n            return [calcSavePrompt]\n        }\n        return [calcPlainMessageBox {*}$args]\n    }\n}\nproc calcBindShortcut {sequence args} {\n    foreach widget {. .grid .formula .grid.editor} {\n        bind $widget $sequence \"if {\\[calcShortcut %W $args\\]} {break}\"\n    }\n}\nproc calcGridShortcut {widget args} {\n    if {$widget eq {.grid.editor} && $::calcEditing} {return 0}\n    calc {*}$args\n    return 1\n}\nproc calcBindGridShortcut {sequence args} {\n    foreach widget {.grid .grid.editor} {\n        bind $widget $sequence \"if {\\[calcGridShortcut %W $args\\]} {break}\"\n    }\n}\nproc calcSetupShortcuts {} {\n    foreach {key action} {\n        n new o open w close s save Shift-S saveas q quit\n        z undo y redo Shift-Z redo c copy x cut v paste a selectall\n        b {format bold} i {format italic} u {format underline} Shift-X {format strike}\n        d filldown r fillright f find p print Key-1 formatcells\n        equal recalculate Return fillentry Shift-Return up slash help\n    } {\n        foreach modifier {Command Control} {calcBindShortcut <$modifier-$key> {*}$action}\n    }\n    # Excel for Mac uses Control-U for editing and Control-G for Go To.\n    calcBindShortcut <Control-u> begin\n    calcBindShortcut <Control-g> goto\n    calcBindShortcut <Command-g> findnext\n    calcBindShortcut <Control-Key-5> format strike\n    foreach {key action} {F1 help F5 goto F9 recalculate F12 saveas Shift-F5 find Shift-F11 quicksheet} {\n        calcBindShortcut <$key> {*}$action\n    }\n    foreach {key format} {asciitilde general exclam number dollar currency percent percent asciicircum scientific numbersign date} {\n        calcBindShortcut <Control-Shift-$key> format $format\n    }\n    foreach direction {Up Down Left Right} {\n        foreach modifier {Command Control} {\n            calcBindGridShortcut <$modifier-$direction> jump [string tolower $direction]\n            calcBindGridShortcut <$modifier-Shift-$direction> jump [string tolower $direction] extend\n        }\n    }\n    foreach {key target} {Home rowhome End rowend Control-Home home Control-End end Prior pageup Next pagedown} {\n        calcBindGridShortcut <$key> jump $target\n        calcBindGridShortcut <Shift-$key> jump $target extend\n    }\n    foreach {key action} {\n        Control-space selectcolumn Shift-space selectrow\n        Control-Shift-space selectall Command-Shift-space selectall\n        Control-Next nextsheet Control-Prior prevsheet\n        Option-Right nextsheet Option-Left prevsheet\n        Control-u begin\n    } {calcBindGridShortcut <$key> $action}\n    # Display discoverable equivalents in the native menus.\n    foreach {menu label shortcut} {\n        file New Command-N file Open... Command-O file Close Command-W file Save Command-S file {Save As...} Shift-Command-S file Quit Command-Q\n        edit Undo Command-Z edit Redo Command-Y edit {Cut cells} Command-X edit {Copy cells} Command-C edit {Paste cells} Command-V\n        edit {Select all} Command-A edit {Fill Down} Command-D edit {Fill Right} Command-R\n        format {Format Cells...} Command-1 format Bold Command-B format Italic Command-I format Underline Command-U format Strikethrough Shift-Command-X\n        data Find... Command-F data {Go To...} Control-G\n    } {.menu.$menu entryconfigure $label -accelerator $shortcut}\n}\nproc calcFormatDialog {} {\n    if {[winfo exists .cellformat]} {raise .cellformat; return}\n    toplevel .cellformat\n    wm title .cellformat {Format Cells}\n    wm transient .cellformat .\n    ttk::frame .cellformat.body -padding 16\n    pack .cellformat.body -fill both -expand 1\n    set f .cellformat.body\n    ttk::label $f.fl -text Font\n    ttk::combobox $f.font -textvariable ::calcFont -values [lsort -dictionary -unique [font families]] -state readonly -width 24\n    ttk::label $f.sl -text Size\n    ttk::combobox $f.size -textvariable ::calcFontSize -values {6 8 9 10 11 12 13 14 16 18 20 24 28 32 36 48 72 96} -width 5 -state readonly\n    grid $f.fl $f.font $f.sl $f.size -padx 4 -pady 5\n    bind $f.font <<ComboboxSelected>> {calc format \"font:$::calcFont\"}\n    bind $f.size <<ComboboxSelected>> {calc format \"size:$::calcFontSize\"}\n    foreach {id label variable} {bold Bold calcBold italic Italic calcItalic underline Underline calcUnderline strike Strikethrough calcStrike} {\n        ttk::checkbutton $f.$id -text $label -variable ::$variable -command [list calc format $id]\n    }\n    grid $f.bold $f.italic $f.underline $f.strike -padx 4 -pady 8\n    ttk::label $f.nl -text {Number format}\n    ttk::combobox $f.number -textvariable ::calcNumberFormat -values {General Number Currency Percent Date Fraction Scientific} -state readonly\n    bind $f.number <<ComboboxSelected>> {calc format [string tolower $::calcNumberFormat]}\n    grid $f.nl $f.number -padx 4 -pady 5\n    ttk::label $f.tl -text {Text layout}\n    foreach {id label} {wrap Wrap clip Clip overflow Overflow} {\n        ttk::radiobutton $f.$id -text $label -variable ::calcTextLayout -value $id -command [list calc format $id]\n    }\n    grid $f.tl $f.wrap $f.clip $f.overflow -padx 4 -pady 8\n    ttk::button $f.text -text {Text color…} -command {calcChooseColor textcolor}\n    ttk::button $f.fill -text {Fill color…} -command {calcChooseColor fillcolor}\n    # Bug 17 of 12 December 2026: once the dialog that held the keyboard is destroyed, a\n    # plain \"focus\" does not make the main window the key window again on macOS, and no\n    # key reaches the grid. \"focus -force\" does (Tk: TkSetFocusWin, TkpChangeFocus).\n    ttk::button $f.done -text Done -command {destroy .cellformat; focus -force .grid}\n    grid $f.text $f.fill $f.done -padx 4 -pady 10\n    bind .cellformat <Escape> {destroy .cellformat; focus -force .grid; break}\n    bind .cellformat <Return> {destroy .cellformat; focus -force .grid; break}\n    focus $f.font\n}\nproc calcPageRows {} {\n    set rowheight [ttk::style lookup LeanCalc.Treeview -rowheight]\n    if {![string is integer -strict $rowheight] || $rowheight < 1} {set rowheight 28}\n    return [expr {max(1, ([winfo height .grid]-$rowheight)/$rowheight)}]\n}\n# Clicking the Dock icon after Close shows a fresh workbook.\nproc ::tk::mac::ReopenApplication {} {wm deiconify .; raise .; focus .grid}\nproc ::tk::mac::Quit {} {calc quit}\n"

/-- A window size such as `1080x680`, if the text is one and it is a usable size: at
least the smallest window LeanCalc allows and at most 20,000 points each way. A position
such as `+40+60` after the size is dropped. -/
def windowSize (text : String) : Option String :=
  match (((text.splitOn "+").headD "").splitOn "-").headD "" |>.splitOn "x" with
  | [w, h] =>
    match w.toNat?, h.toNat? with
    | some width, some height =>
      if 640 ≤ width && width ≤ 20000 && 360 ≤ height && height ≤ 20000 then some (toString width ++ "x" ++ toString height) else none
    | _, _ => none
  | _ => none

/-- Give the window the size remembered from last time, or the standard size, and
centre it on the main display. The window script chooses the standard size and keeps
either within the screen. -/
def restoreWindowSize : Engine Unit := do
  let remembered := match ← ask .recallWindowSize with
    | .text size => windowSize size
    | _ => none
  cmd #["calcPlaceWindow",remembered.getD ""]

/-- Remember the window's present size for next time. -/
def rememberWindowSize : Engine Unit := do
  if let some size := windowSize (← tk #["wm","geometry","."]) then tell (.rememberWindowSize size)

/-- The row and column commands. They are in the Sheet menu, and again at the end of the
Edit menu and in the menu that a right-click on a cell or a row or column header shows. -/
def rowColumnEntries : List (String × String) :=
  [("Insert row", "insertrow"), ("Delete row", "deleterow"), ("Insert column", "insertcolumn"), ("Delete column", "deletecolumn")]

def setupUI : Engine Unit := do
  setupGridStyle
  -- Plain cells are drawn in the toolkit's default font; formatted cells must match it.
  let family ← tk #["font","actual","TkDefaultFont","-family"]
  if family != "" then defaultFamily.set family
  match (← tk #["font","actual","TkDefaultFont","-size"]).toInt? with
  | some size => if size != 0 then defaultSize.set size
  | none => pure ()
  script cellUIScript
  script sheetTabsScript
  script gridLayoutScript
  script "proc calcSheetName {initial {title {Sheet name}}} {\n    if {[winfo exists .sheetName]} {destroy .sheetName}\n    set ::sheetNameDraft $initial\n    set ::sheetNameResult {}\n    toplevel .sheetName\n    wm title .sheetName $title\n    wm transient .sheetName .\n    ttk::label .sheetName.label -text $title\n    ttk::entry .sheetName.name -textvariable ::sheetNameDraft -width 32\n    ttk::button .sheetName.ok -text OK -command {set ::sheetNameResult $::sheetNameDraft; destroy .sheetName}\n    ttk::button .sheetName.cancel -text Cancel -command {destroy .sheetName}\n    grid .sheetName.label -row 0 -column 0 -columnspan 2 -padx 12 -pady 8\n    grid .sheetName.name -row 1 -column 0 -columnspan 2 -padx 12 -pady 8\n    grid .sheetName.ok .sheetName.cancel -padx 12 -pady 8\n    bind .sheetName.name <Return> {.sheetName.ok invoke; break}\n    bind .sheetName <Escape> {destroy .sheetName; break}\n    wm protocol .sheetName WM_DELETE_WINDOW {destroy .sheetName}\n    tkwait visibility .sheetName\n    grab .sheetName\n    focus .sheetName.name\n    .sheetName.name selection range 0 end\n    tkwait window .sheetName\n    return $::sheetNameResult\n}\n"
  restoreWindowSize
  script "wm minsize . 640 360; wm protocol . WM_DELETE_WINDOW {calc close}; menu .menu; . configure -menu .menu"
  for (name, title, entries) in [
    ("file", "File", [("New", "new"), ("Open...", "open"), ("Close", "close"), ("Save", "save"), ("Save As...", "saveas"), ("Export PDF...", "print"), ("Export HTML...", "exporthtml"), ("Quit", "quit")]),
    ("edit", "Edit", [("Undo", "undo"), ("Redo", "redo"), ("Cut cells", "cut"), ("Copy cells", "copy"), ("Paste cells", "paste"), ("Select all", "selectall"), ("Clear cells", "clear"), ("Fill Down", "filldown"), ("Fill Right", "fillright")]),
    ("format", "Format", [("Format Cells...", "formatcells"),("General", "format general"),("Number (2 decimals)", "format number"),("Currency ($)", "format currency"),("Date (YYYY-MM-DD)", "format date"),("Percent", "format percent"),("Fraction", "format fraction"),("Bold", "format bold"),("Italic", "format italic"),("Underline", "format underline"),("Strikethrough", "format strike"),("Clear formatting", "format clearformat"),("Font: sans serif", "format font:default"),("Font: serif", "format font:serif"),("Font: monospace", "format font:mono"),("Font size: 10", "format size:10"),("Font size: 13", "format size:13"),("Font size: 16", "format size:16"),("Column: align left", "align w"),("Column: align center", "align center"),("Column: align right", "align e"),("Column width...", "width")]),
    ("insert", "Insert", [("Named range...", "name"),("Chart...", "chart"),("PNG image...", "image"),("Pivot table...", "pivot"),("Custom function...", "function"),("Sheet objects...", "objects"),("Remove object...", "removeobject")]),
    ("data", "Data", [("Validation...", "validation"),("Conditional format...", "condition"),("Refresh pivot table", "refreshpivot"),("Import function pack...", "importfunctions"),("Export function pack...", "exportfunctions"),("Find...", "find"),("Go To...", "goto"),("Find next", "findnext"),("Sort by active column: ascending", "sortup"),("Sort by active column: descending", "sortdown"),("Filter active column...", "filter"),("Clear filter", "clearfilter")]),
    ("sheet", "Sheet", [("Add " ++ countText addedRows ++ " more rows", "expand"),("Add sheet...", "addsheet"), ("Rename sheet...", "renamesheet"), ("Delete sheet", "deletesheet")] ++ rowColumnEntries),
    ("help", "Help", [("User guide and shortcuts", "help")])] do
    cmd #["menu",".menu."++name,"-tearoff","0"]
    cmd #[".menu","add","cascade","-label",title,"-menu",".menu."++name]
    for (label, action) in entries do
      cmd #[".menu."++name,"add","command","-label",label,"-command","calc "++action]
  -- Users of other spreadsheets look for these in the Edit menu and on a right-click.
  cmd #[".menu.edit","add","separator"]
  cmd #["menu",".gridMenu","-tearoff","0"]
  for (label, action) in rowColumnEntries do
    cmd #[".menu.edit","add","command","-label",label,"-command","calc "++action]
    cmd #[".gridMenu","add","command","-label",label,"-command","calc "++action]
  script objectUIScript
  script "proc calcPrompt {title initial} {set answer [calcSheetName $initial $title]; return $answer}"
  let cols := (List.range 26).map (fun c => String.singleton (Char.ofNat (65+c)))
  cmd #["ttk::label",".addr","-width","10","-anchor","center"]
  cmd #["ttk::label",".fx","-text","fx","-foreground","#6b756f","-padding","6"]
  cmd #["ttk::entry",".formula", "-textvariable", "::calcDraft"]
  cmd #["ttk::button",".apply","-text","Apply","-command","calc apply"]
  cmd #["ttk::treeview",".grid","-style","LeanCalc.Treeview","-columns",String.intercalate " " cols,"-show","tree headings","-selectmode","none","-xscrollcommand","calcScrolled x","-yscrollcommand","calcScrolled y"]
  script "font create LeanCalcBold -family [font actual TkDefaultFont -family] -size [font actual TkDefaultFont -size] -weight bold"
  cmd #[".grid","tag","configure","bold","-font","LeanCalcBold"]
  cmd #[".grid","tag","configure","range","-background","#e2f0d9"]
  cmd #[".grid","tag","configure","formulaRange","-background","#dcecff"]
  cmd #["entry", ".grid.editor", "-textvariable", "::calcDisplay", "-state", "readonly",
    "-font", "TkDefaultFont", "-borderwidth", "0", "-highlightthickness", "2",
    "-highlightbackground", "#217346", "-highlightcolor", "#217346", "-background", "white",
    "-readonlybackground", "white", "-foreground", "#202020", "-insertbackground", "#202020",
    "-insertwidth", "2", "-insertontime", "600", "-insertofftime", "300", "-exportselection", "0"]
  cmd #[".grid","heading","#0","-text",""]
  cmd #[".grid","column","#0","-width","55","-stretch","0","-separator","1"]
  for c in cols do
    cmd #[".grid","heading",c,"-text",c]
    cmd #[".grid","column",c,"-width","105","-stretch","0","-separator","1"]
  for r in [0:100] do cmd #[".grid","insert","","end","-id",toString r,"-text",toString (r+1)]
  script "ttk::scrollbar .ys -orient vertical -command {.grid yview}\nttk::scrollbar .xs -orient horizontal -command {.grid xview}\nttk::label .status -padding {8 3} -foreground #68736c\ngrid .addr -row 0 -column 0 -sticky ew -padx 6 -pady 8\ngrid .fx -row 0 -column 1 -sticky ew\ngrid .formula -row 0 -column 2 -sticky ew -pady 8\ngrid .apply -row 0 -column 3 -sticky ew -padx 6 -pady 8\ngrid .grid -row 1 -column 0 -columnspan 4 -sticky nsew\ngrid .ys -row 1 -column 4 -sticky ns\ngrid .xs -row 2 -column 0 -columnspan 4 -sticky ew\nframe .sheetbar -background #f3f5f4 -height 38\nbutton .sheetbar.prev -text {\u2039} -command {.sheetbar.tabs xview scroll -5 units} -relief flat -borderwidth 0 -highlightthickness 0 -background #f3f5f4 -foreground #68736c -width 2\nbutton .sheetbar.next -text {\u203a} -command {.sheetbar.tabs xview scroll 5 units} -relief flat -borderwidth 0 -highlightthickness 0 -background #f3f5f4 -foreground #68736c -width 2\nbutton .sheetbar.add -text {+} -command {calc addsheet} -relief flat -borderwidth 0 -highlightthickness 0 -background #f3f5f4 -foreground #176b42 -width 3 -font TkDefaultFont\ncanvas .sheetbar.tabs -height 38 -width 1 -borderwidth 0 -highlightthickness 0 -background #f3f5f4 -xscrollincrement 20\nframe .sheetbar.tabs.items -background #f3f5f4\n.sheetbar.tabs create window 0 0 -anchor nw -window .sheetbar.tabs.items -tags tabs\npack .sheetbar.prev .sheetbar.next .sheetbar.add -side left -fill y\npack .sheetbar.tabs -side left -fill both -expand 1\nbind .sheetbar.tabs <Configure> {after idle calcRevealSheet}\nbind .sheetbar.tabs <MouseWheel> {.sheetbar.tabs xview scroll [expr {%D > 0 ? -3 : 3}] units}\ngrid .sheetbar -row 3 -column 0 -columnspan 5 -sticky ew\ngrid .status -row 4 -column 0 -columnspan 5 -sticky ew\ngrid columnconfigure . 2 -weight 1\ngrid rowconfigure . 1 -weight 1"
  script "bind .grid <Button-1> {if {[calcClick %x %y]} {break}}; bind .grid <Double-Button-1> {if {[calcClick %x %y]} {if {!$::calcPicking && [calcCellAt %x %y] ne {}} {calc begin}; break}}; bind .grid <KeyPress> {calcTyped %A %s; break}"
  script "bind .grid <Shift-Button-1> {calcClick %x %y 1; break}; bind .grid <B1-Motion> {if {[calcDrag %x %y]} {break}}; bind .grid <ButtonRelease-1> {if {[calcRelease %x %y]} {break}}"
  script "bind .grid.editor <Button-1> {if {!$::calcEditing} {calc begin}}; bind .grid.editor <Double-Button-1> {if {!$::calcEditing} {calc begin; break}}"
  script "bind .grid <Configure> {calcQueuePlace}; bind .grid <B1-Motion> {+calcQueuePlace}; bind .grid.editor <MouseWheel> {event generate .grid <MouseWheel> -delta %D -state %s; break}"
  cmd #["calcSetupContextMenu"]
  for widget in [".grid", ".grid.editor", ".formula"] do
    for (key, action) in [("Return","enter"),("Shift-Return","up"),("Tab","next"),("Shift-Tab","previous"),("ISO_Left_Tab","previous"),("Escape","cancel")] do
      cmd #["bind", widget, "<"++key++">", "calc "++action++"; break"]
  for (key, action) in [("Up","up"),("Down","down"),("Left","left"),("Right","right"),("Delete","clear"),("BackSpace","clear"),("F2","begin")] do
    cmd #["bind", ".grid", "<"++key++">", "calc "++action++"; break"]
  for (key, action) in [("Up","up"),("Down","down"),("Left","left"),("Right","right")] do
    cmd #["bind", ".grid", "<Shift-"++key++">", "calc extendmove "++action++"; break"]
  script formattingScript
  cmd #["calcSetupToolbar"]
  script shortcutsScript
  cmd #["calcSetupShortcuts"]
  cmd #[".menu.format","entryconfigure","Bold","-accelerator","Command-B"]
  cmd #[".menu.format","entryconfigure","Italic","-accelerator","Command-I"]
  cmd #[".menu.format","entryconfigure","Underline","-accelerator","Command-U"]
  refresh
  cmd #["focus",".grid"]
