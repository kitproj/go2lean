/-
The contract terms of the package `spike/heap` (issue #89), by hand, over the
model that go2lean makes (issue #90): `heap_translated.lean` is the output of
the translator for `list.go` and `lru.go` (`TestTranslated` checks it), and
the proofs in `heap_verify.lean` are about its functions.

The contracts of the spike read the heap (`List.ok`, `LRU.ok`, the nodes of a
list). The translator cannot make such a contract yet (#90, the next step:
`old(…)`, `nodes`, `dlist` and the definitions that a contract calls), so the
terms are here, and the contracts are theorems in `heap_verify.lean`. The
names are not `_gen` and `_proofs`, so that the axiom check of generated
files does not take them for files of go2lean; CI checks them by name.

What the translator makes for a package with marked types:

- a structure for each marked type, with `Option (Ref T)` for a field `*T`
  of a marked type `T`;
- `Mem`, the heap of the package: the world of the inputs, one `Store` for
  each marked type, and the instances `HasWorld Mem` and `HasStore Mem T`
  with their `simp` lemmas;
- each function that reads or writes a marked type, or calls one, in
  `HeapM Mem`: `p.f` is `(← Heap.load p).f`, `p.f = v` is
  `Heap.modify p (fun s0 => pure { s0 with f := v })`, `&T{…}` is
  `Heap.new {…}`, and `p != nil` is `p.isSome`.
-/
import spike.heap.heap_translated
open Go2Lean Std.WP

set_option linter.unusedVariables false

namespace spike.heap

/-! Contract terms. `nodes(p, next)` is `Store.reach`, and
`dlist(l.head, l.tail, next, prev)` is `List.ok` without the length. -/

/-- The nodes of the list `l`, from the front: `nodes(l.head, next)`. -/
def List.nodes (h : Mem) (l : Option (Ref List)) : _root_.List (Ref Node) :=
  h.heapNode.reach Node.next (Heap.at! h l).head

/-- `l` is a doubly linked list of nodes in use, each one time, with its tail
and its length: `dlist(l.head, l.tail, next, prev) && l.n == len(nodes(l.head, next))`. -/
def List.ok (h : Mem) (l : Option (Ref List)) : Prop :=
  h.heapNode.dlist Node.next Node.prev (Heap.at! h l).head none ∧
    (Heap.at! h l).tail = (List.nodes h l).getLast? ∧
    (Heap.at! h l).n.toInt = (List.nodes h l).length

/-- `l` is a list (`List.ok`) and its nodes are `ns`: `dlist(l.head, l.tail,
next, prev) && nodes(l.head, next) == ns` in a postcondition. -/
def List.has (h : Mem) (l : Option (Ref List)) (ns : _root_.List (Ref Node)) : Prop :=
  List.ok h l ∧ List.nodes h l = ns

/-- `func (l *List) Keys() []int` (list.go:65), with the loop invariant
that a proof needs. The translator makes `List.Keys` with the same code: its
loop has no invariant, because a contract cannot read the heap yet (#90, the
next step). This copy is by hand until then. -/
def List.KeysInv (l : Option (Ref List)) : HeapM Mem (Slice Int64) := do
  let old_h ← get
  let mut out : Slice Int64 := default
  let mut p := (← Heap.load l).head
  while p.isSome
    invariant done h =>
      h = old_h ∧
      out.size + h.heapNode.length Node.next p = (List.nodes h l).length ∧
      h.heapNode.reach Node.next p = (List.nodes h l).drop out.size ∧
      (∀ i : Nat, i < out.size → out.at! i = (h.heapNode.read (List.nodes h l)[i]!).Key) ∧
      (done → p = none)
    decreasing h => h.heapNode.length Node.next p
  do
    out ← out.push ((← Heap.load p).Key)
    p := (← Heap.load p).next
  return out

/-- The entries of the cache, from the most recently used: the key and the
value of each node of its list. -/
def LRU.entries (h : Mem) (c : Option (Ref LRU)) : _root_.List (Int64 × Int64) :=
  (List.nodes h (Heap.at! h c).order).map fun r => ((h.heapNode.read r).Key, (h.heapNode.read r).Val)

/-- The value of the key `k` in a list of entries. -/
def LRU.lookup (es : _root_.List (Int64 × Int64)) (k : Int64) : Option Int64 :=
  ((es.filter (·.1 = k)).head?).map (·.2)

/-- The invariant of a cache: its list is a list, the map has a node of the
list for each of its keys and each node of the list is in the map at its key,
and the list is not longer than the capacity. -/
def LRU.ok (h : Mem) (c : Option (Ref LRU)) : Prop :=
  (∃ r, c = some r ∧ h.heapLRU.valid r) ∧
  (∃ r, (Heap.at! h c).order = some r ∧ h.heapList.valid r) ∧
  List.ok h (Heap.at! h c).order ∧
  (Heap.at! h c).items.live = true ∧
  (Heap.at! h c).items.size = (List.nodes h (Heap.at! h c).order).length ∧
  (∀ k r, (Heap.at! h c).items.get? k = some (some r) →
    r ∈ List.nodes h (Heap.at! h c).order ∧ (h.heapNode.read r).Key = k) ∧
  (∀ k, (Heap.at! h c).items.get? k ≠ some none) ∧
  (∀ r ∈ List.nodes h (Heap.at! h c).order,
    (Heap.at! h c).items.get? (h.heapNode.read r).Key = some (some r)) ∧
  0 < (Heap.at! h c).cap.toInt ∧
  ((List.nodes h (Heap.at! h c).order).length : Int) ≤ (Heap.at! h c).cap.toInt

end spike.heap
