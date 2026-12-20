import CODE.Presentation
import CODE.AdvancedTests
namespace Stage3Tests
open Lean Phase2
open AdvancedTests (check)
def must {α : Type} (v : Except String α) : IO α := match v with | .ok a => pure a | .error e => throw <| IO.userError e

def filled (cache : Incremental.Cache) (si : Nat := 0) : Incremental.Cache := Id.run do
  let mut cache := cache
  for i in [:2600] do cache := (Incremental.display cache si i).2
  return cache

/-- A loan table: month, opening balance, interest, principal and closing balance. Each
closing balance uses the opening balance twice, once directly and once through the interest. -/
def loanTable (months : Nat) (rate : String := "0.06") : Sheet := Id.run do
  let mut s := Sheet.blank 26000
  for k in [:months] do
    let r := toString (k+1)
    s := put s (k*26) r
    s := put s (k*26+1) (if k == 0 then "10000" else "=E" ++ toString k)
    s := put s (k*26+2) ("=B" ++ r ++ "*" ++ rate ++ "/12")
    s := put s (k*26+3) ("=110-C" ++ r)
    s := put s (k*26+4) ("=B" ++ r ++ "-D" ++ r)
  return s

/-- The closing balance worked out directly, without the spreadsheet. -/
def loanBalance (months : Nat) (rate : Rat := mkRat 6 100) : Rat :=
  (List.range months).foldl (fun balance _ => balance - (110 - balance*rate/12)) 10000

/-- A running balance that keeps the last good balance when an entry is not a number. -/
def runningBalance (rows : Nat) (entry : String) : Sheet := Id.run do
  let mut s := put (put (Sheet.blank 26000) 0 entry) 1 "=A1"
  for k in [1:rows] do
    s := put s (k*26) (toString k)
    s := put s (k*26+1) ("=IFERROR(B" ++ toString k ++ "+A" ++ toString (k+1) ++ ",B" ++ toString k ++ ")")
  return s

/-- Run a calculation that must not take long. The program stops if it does: the
calculation cannot be interrupted. -/
def within (seconds : Nat) (name : String) (work : IO α) : IO α := do
  let task ← IO.asTask work .dedicated
  for _ in [:seconds*50] do
    if ← IO.hasFinished task then return ← IO.ofExcept task.get
    IO.sleep 20
  IO.eprintln s!"FAIL: {name}: not finished after {seconds} seconds"
  IO.Process.exit 1

/-- Each formula is calculated once per recalculation. -/
def calculatedOnce : IO Unit := do
  for months in [24,120] do
    let name := toString months
    let book := singleBook (loanTable months)
    let last := (months-1)*26+4
    let loaded := filled (Incremental.synchronize {} (singleBook (put book[0]!.cells 5 ("=IFERROR(E" ++ name ++ ",0)"))))
    check s!"A {name}-month loan table calculates every month exactly" (
      let values := Incremental.settle book
      (List.range months).all fun k => cellValue values 0 (k*26+4) == .ok (.number (loanBalance (k+1))))
    check s!"IFERROR on the last balance of a {name}-month loan shows the balance in the grid and in files" (
      let written := singleBook (put book[0]!.cells 5 ("=IFERROR(E" ++ name ++ ",0)"))
      let shown := MathFunctions.display (loanBalance months)
      (Incremental.display loaded 0 5).1 == shown && (Incremental.display loaded 0 last).1 == shown &&
      (exportCSV {book:=written} ',' (some (Incremental.forValues written))).startsWith ("1,10000,50,60,9940," ++ MathFunctions.general (loanBalance months) ++ "\r\n"))
  let long := singleBook (loanTable 360)
  check "The numbers of a 360-month loan stay readable" (
    let values := Incremental.settle long
    cellGeneral values 0 (359*26+4) == "-50270.9025471586" && ((exportCSV {book:=long} ',' (some values)).splitOn "nan").length == 1)
  let loan := singleBook (loanTable 120)
  let loanCache := filled (Incremental.synchronize {} loan)
  let cheaper := singleBook (put loan[0]!.cells 2 "=B1*0.12/12")
  check "An edit at the top of a loan table reaches the last month" (
    let next := filled (Incremental.synchronize loanCache cheaper)
    (Incremental.display next 0 (119*26+4)).1 == (MathFunctions.display ((List.range 119).foldl (fun b _ => b - (110 - b*mkRat 6 1200)) 9990)))
  let balance := loanBalance 120
  let decorated ← must (do
    let m ← Features.addObject {book:=loan} {kind:="chart",title:="Balance",first:=0,last:=119*26+1,options:=#["line"]}
    let m ← Features.addObject m {kind:="condition",title:="Owing",first:=4,last:=119*26+4,options:=#["<","0","#fee2e2"]}
    Features.addObject m {kind:="validation",title:="Limit",first:=4,last:=119*26+4,options:=#["number","-20000","20000"]})
  let page := Presentation.printHTML decorated
  check "Charts, conditional colours, validation and print read a long loan table" (
    (Features.series (Incremental.forValues decorated.book) 0 decorated.book[0]!.objects[0]!).toOption.map (fun points => (points.size, points[119]!.2)) == some (120, loanBalance 119) &&
    Features.colorAt (Incremental.forValues decorated.book) 0 (119*26+4) == (if balance < 0 then "#fee2e2" else "") &&
    (page.splitOn "#LIMIT!").length == 1 && (page.splitOn (MathFunctions.general balance)).length > 1 && (page.splitOn "<svg").length == 2)
  -- The entry depends on the clock so that the work cannot be done before the clock starts.
  let now ← IO.monoMsNow
  let entry := if now == 0 then "" else "paid"
  let (grid, found) ← within 20 "A text entry in a running balance" do
    let m : Model := {book:=singleBook (runningBalance 1000 entry)}
    let before := filled (Incremental.synchronize {} (singleBook (runningBalance 1000 "5")))
    let cache := Incremental.synchronize before m.book
    let shown := (List.range 1000).toArray.map fun k => (Incremental.display cache 0 (k*26+1)).1
    let sorted ← must (Presentation.sortRows {book:=singleBook (runningBalance 60 entry)} (rectangle 1 (59*26+1)) 1 true)
    let rows := Presentation.filterRows m 1 "paid"
    let csv := exportCSV m ',' (some (Incremental.forValues m.book))
    return (shown, sorted.undo.isEmpty && rows.length == 1000 && (csv.splitOn "#LIMIT!").length == 1)
  check "A text entry in a running balance of 1,000 rows calculates at once" (
    grid[0]! == "paid" && grid[1]! == "paid" && grid[999]! == "paid" && found)
  let circle ← within 20 "A circle of IFERROR cells" do
    let first := "=IFERROR(A60+A60," ++ (if now == 0 then "1" else "A60") ++ ")"
    let s := (List.range 59).foldl (fun s k => put s ((k+1)*26) ("=IFERROR(A" ++ toString (k+1) ++ "+A" ++ toString (k+1) ++ ",A" ++ toString (k+1) ++ ")")) (put emptySheet 0 first)
    return (List.range 60).all fun k => cellDisplay (Incremental.settle (singleBook s)) 0 (k*26) == "#CYCLE!"
  check "A circle of sixty IFERROR cells ends with #CYCLE!" circle
  let lazy := singleBook (put (put (put (put emptySheet 0 "=IF(D1=0,5,B1)") 1 "=A1+1") 2 "=IFERROR(B1,A1)") 26 "=SUM(A1:C1)")
  check "A circle through an IF branch that is not used still calculates" (
    let values := Incremental.settle lazy
    cellDisplay values 0 0 == "5" && cellDisplay values 0 1 == "6" && cellDisplay values 0 2 == "6" && cellDisplay values 0 26 == "17")
  check "Results kept for reading are not part of the workbook" (
    let values := Incremental.settle loan
    values == loan && encodeBook values 0 == encodeBook loan 0 && (put values[0]!.cells 0 "2").known.isEmpty)

def run : IO Unit := do
  AdvancedTests.count.set 0
  let b := singleBook (put (put (put (put emptySheet 0 "1") 1 "=A1*2") 2 "=B1+1") 3 "=SUM(10,20)")
  let first := filled (Incremental.synchronize {} b)
  check "Initial incremental display agrees with full evaluation" ((List.range 2600).all fun i => (Incremental.display first 0 i).1 == cellDisplay b 0 i)
  let unchanged := filled (Incremental.synchronize {first with calculations:=0} b)
  check "Unchanged workbook reuses every displayed result" (unchanged.calculations == 0)
  let changed := b.set! 0 {b[0]! with cells:=put b[0]!.cells 0 "2"}
  let next := filled (Incremental.synchronize first changed)
  check "An edit recalculates only its transitive dependents" (next.calculations == 3 && next.values[2]! == some "5" && next.values[3]! == some "30")
  let removed := changed.set! 0 {changed[0]! with cells:=put changed[0]!.cells 1 "10"}
  let next := filled (Incremental.synchronize next removed)
  let removed := removed.set! 0 {removed[0]! with cells:=put removed[0]!.cells 0 "8"}
  let next := filled (Incremental.synchronize next removed)
  check "Replacing a formula removes obsolete dependencies" (next.calculations == 1 && next.values[2]! == some "11")
  let cycle := b.set! 0 {b[0]! with cells:=put b[0]!.cells 0 "=C1"}
  let cycled := filled (Incremental.synchronize first cycle)
  check "Dependency cycles terminate and display cycle errors" (cycled.values[0]! == some "#CYCLE!" && cycled.values[2]! == some "#CYCLE!")
  let restored := filled (Incremental.synchronize cycled b)
  check "Undoing a cycle invalidates all affected cached errors" (restored.values[0]! == some "1" && restored.values[2]! == some "3")
  let cross := b.push {name:="Other",cells:=put emptySheet 0 "=Sheet1!C1"}
  let c1 := filled (filled (Incremental.synchronize {} cross)) 1
  let cross2 := cross.set! 0 {cross[0]! with cells:=put cross[0]!.cells 0 "7"}
  let c2 := filled (Incremental.synchronize c1 cross2) 1
  check "Cross-sheet edits invalidate cached dependents on another sheet" (c2.values[maxCells]! == some "15")
  let conditional := singleBook (put (put (put emptySheet 0 "0") 1 "10") 2 "=IF(A1,B1,3)")
  let c1 := filled (Incremental.synchronize {} conditional)
  let c2book := conditional.set! 0 {conditional[0]! with cells:=put (put conditional[0]!.cells 0 "1") 1 "12"}
  let c2 := filled (Incremental.synchronize c1 c2book)
  check "IF branch dependencies remain safe when the condition changes" (c2.values[2]! == some "12")
  let mut cache := first
  let mut book := b
  let mut agrees := true
  for n in [:40] do
    book := book.set! 0 {book[0]! with cells:=put book[0]!.cells (n%2) (if n%2 == 0 then toString n else "=A1*"++toString (n+1))}
    cache := filled (Incremental.synchronize cache book)
    agrees := agrees && (List.range 2600).all (fun i => (Incremental.display cache 0 i).1 == cellDisplay book 0 i)
  check "Forty edit sequences match the full-calculation oracle" agrees
  let rows := put (put (put (put (put (put emptySheet 0 "2") 1 "first") 26 "1") 27 "second") 52 "2") 53 "third"
  let m : Model := {book:=singleBook rows}
  let rect := rectangle 0 53
  let sorted ← must (Presentation.sortRows m rect 0 false)
  check "Sorting is numeric and stable for equal keys" (sorted.sheet[1]! == "second" && sorted.sheet[27]! == "first" && sorted.sheet[53]! == "third")
  check "Sorting remains a single undoable edit" ((undoModel sorted).book == m.book && sorted.undo.length == 1)
  let down ← must (Presentation.sortRows m rect 0 true)
  check "Descending sort preserves equal-key row order" (down.sheet[1]! == "first" && down.sheet[27]! == "third" && down.sheet[53]! == "second")
  check "Search wraps and is case insensitive" (Presentation.findCell m "SECOND" 30 == some 27 && Presentation.findCell m "first" 2 == some 1)
  check "Filtering matches display text without changing the workbook" (Presentation.filterRows m 1 "ir" == [0,2])
  let styled := Presentation.formatCells m (rectangle 0 0) "currency"
  check "Currency display does not change the stored value" (Presentation.formatted styled.book[0]! 0 "2" == "$2.00" && styled.sheet[0]! == "2")
  let styled := Presentation.formatCells styled (rectangle 0 0) "percent"
  check "Percent display multiplies only the displayed value" (Presentation.formatted styled.book[0]! 0 "2" == "200.00%" && styled.sheet[0]! == "2")
  check "Fixed formatting rounds negative ties away from zero" (Presentation.fixed (mkRat (-125) 100) 1 == "-1.3")
  let styled := Presentation.columnStyle styled 0 180 "e"
  let (decoded,_) ← must (decodeBook (encodeBook styled.book 0))
  check "Cell formats and column widths survive native save and reopen" (decoded == styled.book)
  check "Formatting is undoable without altering cell contents" ((undoModel styled).book != styled.book && (undoModel styled).sheet == styled.sheet)
  let escapedModel :=  {m with book:=singleBook (put emptySheet 0 "<script>alert(1)</script>")}
  let html := Presentation.printHTML escapedModel
  check "Printable HTML escapes workbook text and includes print layout" ((html.splitOn "&lt;script&gt;").length > 1 && (html.splitOn "<script>").length == 1 && (html.splitOn "@page").length > 1)
  let large : Model := {book:=#[{cells:=put (put (Array.replicate 26000 "") 25974 "123") 25999 "=A1000+1"}]}
  check "Expanded sheets calculate references in row 1000" (cellDisplay large.book 0 25999 == "124")
  let encoded := encodeBook large.book 0
  let (restored,_) ← must (decodeBook encoded)
  check "Expanded sparse native files round-trip without empty-cell bloat" (restored == large.book && encoded.length < 1000)
  let largeCache := Incremental.synchronize {} large.book
  let (shown,largeCache) := Incremental.display largeCache 0 25999
  let changed := large.book.set! 0 {large.book[0]! with cells:=put large.sheet 25974 "456"}
  let largeCache := Incremental.synchronize largeCache changed
  check "Incremental invalidation reaches expanded-sheet references" (shown == "124" && (Incremental.display largeCache 0 25999).1 == "457")
  check "CSV export includes populated rows beyond row 100" (((exportCSV large ',').splitOn "123").length > 1)
  let rowStyle := Presentation.formatCells m (rectangle 0 1) "currency"
  let sorted ← must (Presentation.sortRows rowStyle rect 0 false)
  check "Sort carries formatting with the moved row" ((Presentation.styleAt sorted.book[0]! 26).numberFormat == "currency" && (Presentation.styleAt sorted.book[0]! 0).numberFormat == "general")
  let inserted ← must (structureEdit rowStyle true true 0)
  check "Row insertion shifts cell formatting with contents" ((Presentation.styleAt inserted.book[0]! 26).numberFormat == "currency")
  let pasted ← must (pasteTable rowStyle 52 (extract rowStyle.sheet (rectangle 0 1)))
  let pasted := Presentation.transferStyles pasted rowStyle.book 0 (rectangle 0 1) 52 false
  check "Copying a rectangle carries cell formatting in one undo step" ((Presentation.styleAt pasted.book[0]! 52).numberFormat == "currency" && pasted.undo.length == rowStyle.undo.length+1)
  let fonted := Presentation.formatCells rowStyle (rectangle 0 0) "font:mono"
  let fonted := Presentation.formatCells fonted (rectangle 0 0) "size:16"
  check "Font choices survive native serialization" ((← must (decodeBook (encodeBook fonted.book 0))).1 == fonted.book)
  let filled ← must (fillRect rowStyle (rectangle 0 52) true)
  check "Fill copies formats with values in one undo step" ((Presentation.styleAt filled.book[0]! 52).numberFormat == "currency" && filled.undo.length == rowStyle.undo.length+1)
  let legacy ← IO.FS.readFile "SRC/examples/Phase2-workbook.lcalc"
  let (legacyBook,_) ← must (decodeBook legacy)
  check "Existing Phase 2 example opens without new style fields" (legacyBook.size == 2)
  -- Bug fixes of 13 December 2026.
  let cell := fun (text format : String) =>
    Presentation.shown (Presentation.formatCells {book:=singleBook (put emptySheet 0 text)} (rectangle 0 0) format).book 0 0
  check "Currency groups thousands and puts the minus sign first" (cell "1234.5" "currency" == "$1,234.50" &&
    cell "-1234.5" "currency" == "-$1,234.50" && cell "1234567.891" "currency" == "$1,234,567.89" && cell "999" "currency" == "$999.00")
  check "Date format shows the day of a number with a time of day" (cell "1234.5" "date" == "1903-05-18" &&
    cell "1234" "date" == "1903-05-18" && cell "1.5" "date" == "#NUM!" && cell "2958466.5" "date" == "#NUM!")
  let third : Book := singleBook (put (put (put emptySheet 0 "=3475/3") 1 "=CONCATENATE(\"12\",\"/\",\"7\")") 2 "3/4")
  check "General format shows a repeating fraction to ten significant digits" (Presentation.shown third 0 0 == "1158.333333" &&
    cellGeneral third 0 0 == "1158.333333" && MathFunctions.general (mkRat (-2) 3) == "-0.6666666667" && MathFunctions.general (mkRat 5 2) == "2.5")
  check "General format leaves text that looks like a fraction alone" (Presentation.shown third 0 1 == "12/7" && Presentation.shown third 0 2 == "3/4")
  check "The stored value of a repeating fraction stays exact" (cellDisplay third 0 0 == "3475/3" &&
    cell "=1000000000000/3" "currency" == "$333,333,333,333.33" && cell "=3475/3" "fraction" == "3475/3")
  check "CSV export writes decimals and never fractions" (exportCSV {book:=third} ',' == "1158.333333,12/7,3/4\r\n")
  let chain := (List.range 999).foldl (fun s k => put s ((k+1)*26) ("=A" ++ toString (k+1) ++ "+1")) (put (Sheet.blank 26000) 0 "1")
  check "A chain of 1,000 formulas calculates to the last row" (cellDisplay (singleBook chain) 0 (999*26) == "1000" && cellDisplay (singleBook chain) 0 (43*26) == "44")
  let zigzag := (List.range 2999).foldl (fun s k => put s (k+1) ("=" ++ address k ++ "+1")) (put (Sheet.blank 26000) 0 "1")
  check "A chain beyond the depth limit reports #LIMIT! instead of failing" (cellDisplay (singleBook zigzag) 0 1300 == "1301" && cellDisplay (singleBook zigzag) 0 2999 == "#LIMIT!")
  -- Bug 14, the rest: values read in dependency order have no chain limit.
  let settledZigzag := Incremental.settle (singleBook zigzag)
  check "Dependency-order calculation carries a chain past the depth limit" (cellDisplay settledZigzag 0 2999 == "3000" &&
    (List.range 1300).all (fun k => cellDisplay settledZigzag 0 k == cellDisplay (singleBook zigzag) 0 k) &&
    cellGeneral (Incremental.forValues (singleBook zigzag)) 0 2999 == "3000" && Incremental.forValues third == third)
  let whole := (List.range 25999).foldl (fun s k => put s (k+1) ("=" ++ address k ++ "+1/3")) (put (Sheet.blank 26000) 0 "-1")
  check "A chain through all 26,000 cells keeps exact fractions and negative values" (
    let settledWhole := Incremental.settle (singleBook whole)
    cellDisplay settledWhole 0 25999 == "25996/3" && cellDisplay settledWhole 0 1 == "-2/3" && cellDisplay settledWhole 0 3 == "0")
  let awkward := singleBook (put (put (put (put (put (Sheet.blank 2600) 0 "=B1") 1 "=A1") 2 "=1/0") 3 "=C1+1") 4 "=SUM(A1:D1)")
  check "Dependency-order calculation leaves cycles and errors as they were" (
    (List.range 6).all (fun k => cellDisplay (Incremental.settle awkward) 0 k == cellDisplay awkward 0 k) && cellDisplay awkward 0 0 == "#CYCLE!")
  calculatedOnce
  -- A cell's stored result is filed under sheet * maxCells + cell: a cell below row 1,000
  -- must not share its place with a cell on the next sheet.
  let tall : Book := #[{name:="Tall",cells:=put (Sheet.blank (2000*26)) 26000 "=3+4"},{name:="Next",cells:=put emptySheet 0 "=2+3"}]
  let (below, stored) := Incremental.display (Incremental.synchronize {} tall) 0 26000
  let (next, _) := Incremental.display stored 1 0
  check "A cell below row 1,000 and the first cell of the next sheet keep separate results" (below == "7" && next == "5")
  IO.println s!"{← AdvancedTests.count.get} Phase 3 checks passed."
end Stage3Tests
