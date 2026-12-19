import CODE.Phase2
open Lean Phase2
namespace Incremental
/-- Bring the stored results up to date with an edited workbook. The cache keeps a
copy of the workbook in which every formula's result is known (see `settle`): after an
edit, the results of changed cells and of everything that depends on them are dropped
and calculated again, each once. -/
def synchronize (old : Cache) (b : Book) : Cache := Id.run do
  if old.book == b then return old
  let fresh := fun (_ : Unit) =>
    let reverse := graph b
    ({book:=settleFrom b reverse,values:={},reverse:=reverse} : Cache)
  if b.any (fun s => s.objects.any (·.kind == "function")) then return fresh ()
  if uses1904 old.book != uses1904 b ||
      old.book.map (fun s => (s.name,s.cells.size,s.objects)) != b.map (fun s => (s.name,s.cells.size,s.objects)) then
    return fresh ()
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
  let mut book := b.mapIdx fun si s => {s with cells := {s.cells with known := old.book[si]!.cells.known}}
  for k in queue do
    values := values.erase k
    book := setKnown book k none
  let reverse := if queue.isEmpty then old.reverse else graph b
  return {old with book:=settleFrom book reverse,values:=values,reverse:=reverse,calculations:=0}

/-- The cache's copy of this workbook, with every result known; made afresh if the
cache is for another workbook. -/
def valuesFrom (cache : Cache) (b : Book) : Book := if cache.book == b then cache.book else settle b

def display (cache : Cache) (si i : Nat) : String × Cache :=
  let key := si*26000+i
  if cache.book[si]!.cells[i]! == "" then ("",cache) else
  match (cache.values[key]?.getD none) with
  | some value => (value,cache)
  | none =>
    let value := cellDisplay cache.book si i
    (value,{cache with values:=cache.values.insert key (some value), calculations:=cache.calculations+1})
end Incremental
