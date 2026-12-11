import spike.heap.heap_model
open Go2Lean

/-! The Lean side of the differential test of the heap spike (issue #89).

`lake env lean --run spike/heap/heap_diff.lean OPS` runs the operations in
the file `OPS`, one on each line, on the translated model
(`heap_translated.lean`, through `heap_model.lean`), and prints one line for each. `diff_test.go` runs the
same operations on the Go code and compares the lines.

* `N cap`: `NewLRU(cap)`, the cache of the next operations.
* `P k v`, `G k`, `L`, `K`: `Put`, `Get`, `Len`, and the keys of the list of
  the cache.
* `NL`, `F k`, `R i`, `LK`: a list: `NewList`, `PushFront` of a new node
  with the key `k`, `Remove` of the `i`th node made by `F`, and `Keys`.

* `#`: the end of a run; the next run starts with an empty heap.

A panic prints `panic: ` and its message, and ends the run, as in Go. -/

namespace spike.heap.diff

structure St where
  h : Mem := {}
  c : Option (Ref LRU) := none
  l : Option (Ref List) := none
  ns : Array (Option (Ref Node)) := #[]

def run {α : Type} (s : St) (x : HeapM Mem α) : Except String (α × Mem) :=
  match x.run s.h with
  | .ok r => .ok r
  | .error (.panic m) => .error m
  | .error _ => .error "exit"

def keys (ks : Slice Int64) : String :=
  " ".intercalate (ks.data.toList.map fun k => toString k.toInt)

def int (w : String) : Int64 := Int64.ofInt w.toInt!

def step (s : St) (op : _root_.List String) : Except String (St × String) := do
  match op with
  | ["N", cap] =>
    let (c, h) ← run s (NewLRU (int cap))
    return ({ s with h, c }, "ok")
  | ["P", k, v] =>
    let (_, h) ← run s (LRU.Put s.c (int k) (int v))
    return ({ s with h }, "ok")
  | ["G", k] =>
    let ((v, ok), h) ← run s (LRU.Get s.c (int k))
    return ({ s with h }, s!"{v.toInt} {ok}")
  | ["L"] =>
    let (n, h) ← run s (LRU.Len s.c)
    return ({ s with h }, toString n.toInt)
  | ["K"] =>
    let (ks, h) ← run s (do List.Keys (← Heap.load s.c).order)
    return ({ s with h }, keys ks)
  | ["NL"] =>
    let (l, h) ← run s NewList
    return ({ s with h, l }, "ok")
  | ["F", k] =>
    let (n, h) ← run s (do
      let n ← Heap.new ({ Key := int k } : Node)
      List.PushFront s.l n
      return n)
    return ({ s with h, ns := s.ns.push n }, "ok")
  | ["R", i] =>
    let (_, h) ← run s (List.Remove s.l (s.ns.getD i.toNat! none))
    return ({ s with h }, "ok")
  | ["LK"] =>
    let (ks, h) ← run s (List.Keys s.l)
    return ({ s with h }, keys ks)
  | _ => throw s!"bad operation {op}"

end spike.heap.diff

open spike.heap.diff in
def main (args : _root_.List String) : IO Unit := do
  let ops ← IO.FS.lines args[0]!
  let mut s : St := {}
  let mut stopped := false
  for line in ops do
    let op := (line.splitOn " ").filter (· ≠ "")
    if op == ["#"] then
      IO.println "#"
      s := {}
      stopped := false
      continue
    if op.isEmpty || stopped then continue
    match step s op with
    | .ok (s', out) =>
      s := s'
      IO.println out
    | .error m =>
      IO.println s!"panic: {m}"
      stopped := true
