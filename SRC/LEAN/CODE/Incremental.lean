import CODE.Phase2
open Lean Phase2
namespace Incremental
-- Formula dependencies include unchosen IF branches, making invalidation safe
-- when the branch condition changes. Evaluation still remains lazy.
-- The whole formula is always walked, however deeply it nests: a+b+c+... nests one
-- level per term, and a list that stopped early left long sums showing old results.
-- `fuel` only limits how many named expressions are followed inside one another.
def referencesWithFuel (fuel : Nat) (b : Book) (si : Nat) (e : Phase2.Expr) : List Key :=
  match e with
  | .named n =>
    match fuel with
    | 0 => []
    | fuel+1 => match namedExpr b n with | .ok e => referencesWithFuel fuel b si e | _ => []
  | .call _ args => args.attach.flatMap fun ⟨a, _⟩ => referencesWithFuel fuel b si a
  | .ref r => match resolve b si r with | .ok (s,i) => [s*26000+i] | _ => []
  | .range a c =>
    match resolve b si a, resolve b si c with
    | .ok (sa,ia),.ok (sc,ic) => if sa == sc then (rangeCells ia ic).map (sa*26000+·) else []
    | _,_ => []
  | .neg e => referencesWithFuel fuel b si e
  | .bin _ a c => referencesWithFuel fuel b si a ++ referencesWithFuel fuel b si c
  | _ => []
termination_by (fuel, e)
def references (b : Book) (si : Nat) (e : Phase2.Expr) : List Key := referencesWithFuel 32 b si e
def dependencies (b : Book) (si i : Nat) : List Key :=
  let raw := trim b[si]!.cells[i]!
  if raw.startsWith "=" then
    match parse (String.ofList raw.toList.tail) with | .ok e => references b si e | _ => []
  else []

def graph (b : Book) : Std.HashMap Key (List Key) := Id.run do
  let mut reverse := {}
  for si in [:b.size] do
    for (i,_) in b[si]!.cells.entries.toList do
      for dep in dependencies b si i do
        reverse := reverse.insert dep ((si*26000+i)::(reverse[dep]?.getD []))
  return reverse

def synchronize (old : Cache) (b : Book) : Cache := Id.run do
  if old.book == b then return old
  if b.any (fun s => s.objects.any (·.kind == "function")) then
    return {book:=b,values:={},reverse:=graph b}
  if old.book.map (fun s => (s.name,s.cells.size,s.objects)) != b.map (fun s => (s.name,s.cells.size,s.objects)) then
    return {book:=b,values:={},reverse:=graph b}
  let mut dirty := Std.HashSet.emptyWithCapacity
  let mut queue : Array Key := #[]
  for si in [:b.size] do
    for (i,_) in old.book[si]!.cells.entries.toList ++ b[si]!.cells.entries.toList do
      if old.book[si]!.cells[i]! != b[si]!.cells[i]! && !dirty.contains (si*26000+i) then
        let k := si*26000+i
        dirty := dirty.insert k
        queue := queue.push k
  let mut position := 0
  -- Each turn handles one queued cell. A cell joins the queue at most once, and
  -- every later arrival comes from one entry of a dependency list, so the queue
  -- can never grow beyond its present size plus the number of those entries.
  let limit := queue.size + old.reverse.fold (fun n _ dependents => n + dependents.length) 0
  for _ in [:limit] do
    if !(position < queue.size) then break
    let k := queue[position]!
    position := position+1
    for dependent in old.reverse[k]?.getD [] do
      if !dirty.contains dependent then
        dirty := dirty.insert dependent
        queue := queue.push dependent
  let mut values := old.values
  for k in queue do values := values.erase k
  return {old with book:=b,values:=values,reverse:=if queue.isEmpty then old.reverse else graph b,calculations:=0}

def display (cache : Cache) (si i : Nat) : String × Cache :=
  let key := si*26000+i
  if cache.book[si]!.cells[i]! == "" then ("",cache) else
  match (cache.values[key]?.getD none) with
  | some value => (value,cache)
  | none =>
    let value := cellDisplay cache.book si i
    (value,{cache with values:=cache.values.insert key (some value), calculations:=cache.calculations+1})
/-- Cell text that evaluates to exactly the given value: a whole number or a
fraction as a formula, a text as a quoted entry. -/
def literalFor : Phase2.Value → String
  | .number n => if n.den == 1 then "=" ++ toString n.num else "=" ++ toString n.num ++ "/" ++ toString n.den
  | .text s => "'" ++ s

def isFormula (b : Book) (key : Key) : Bool :=
  (trim b[key/26000]!.cells[key%26000]!).startsWith "="

/-- A copy of the workbook for reading values from long chains of formulas (bug 14
of 12 December 2026). Formula cells are taken in dependency order, and each one
whose value can be calculated is replaced by a plain entry with that value, so a
later cell reads it in one step instead of recalculating the chain above it. A
cell's value in the copy is its value in the workbook wherever the workbook's own
calculation succeeds. Cells on a dependency cycle, and cells that report an
error, are left as they are. The copy is for reading values only: it must never
be saved or shown as cell contents. -/
def settle (b : Book) : Book := Id.run do
  let reverse := graph b
  let mut waiting : Std.HashMap Key Nat := {}
  let mut ready : Array Key := #[]
  let mut formulas := 0
  for si in [:b.size] do
    for (i,raw) in b[si]!.cells.entries.toList do
      if (trim raw).startsWith "=" then
        formulas := formulas+1
        let pending := ((dependencies b si i).filter (isFormula b)).length
        if pending == 0 then ready := ready.push (si*26000+i)
        else waiting := waiting.insert (si*26000+i) pending
  let mut work := b
  let mut position := 0
  -- Each turn settles one formula cell, and a cell becomes ready at most once.
  for _ in [:formulas] do
    if !(position < ready.size) then break
    let key := ready[position]!
    position := position+1
    let si := key/26000
    let i := key%26000
    if let .ok value := cellValue work si i then
      work := work.modify si fun sheet => {sheet with cells := sheet.cells.setIfInBounds i (literalFor value)}
    for dependent in reverse[key]?.getD [] do
      if let some n := waiting[dependent]? then
        if n ≤ 1 then
          waiting := waiting.erase dependent
          ready := ready.push dependent
        else waiting := waiting.insert dependent (n-1)
  return work

/-- The workbook to read values from when writing a file: the settled copy when
the workbook has enough formulas for a chain to pass the calculation's depth
limit, otherwise the workbook itself. -/
def forValues (b : Book) : Book :=
  let formulas := b.foldl (fun n sheet => n + (sheet.cells.entries.toList.filter (fun (_,raw) => (trim raw).startsWith "=")).length) 0
  if formulas < 1000 then b else settle b
end Incremental
