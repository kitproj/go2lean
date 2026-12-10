/-
The Lean model of the package `spike/heap`, written by hand in the form
that the translator would make for types marked `//lean:heap` (issue #89).
The translator does not make it yet (#90): this file is in place of
`heap_gen.lean`, and the proofs are in `heap_verify.lean`, in place of
`heap_proofs.lean`. Other names, so that `go2lean gen` and the axiom check
of generated files do not take them for files of go2lean; CI checks them
by name.

What the translator would emit for a package with marked types:

- a structure for each marked type, with `Option (Ref T)` for a field `*T`
  of a marked type `T`;
- `Mem`, the heap of the package: one `Store` for each marked type, and an
  instance `HasStore Mem T` with two `simp` lemmas for each type;
- each function that reads or writes a marked type in `HeapM Mem`: `p.f` is
  `(← Heap.load p).f`, `p.f = v` is `Heap.modify p (fun s0 => pure { s0 with f := v })`,
  `&T{…}` is `Heap.new {…}`, and `p != nil` is `p.isSome`;
- `let old_h ← get` at the start of a function with a loop, so that a loop
  invariant can name the heap at the call (`old(…)`);
- the contract of each function as a triple over the heap, where the heap at
  the call is `h0` (`old(…)` in a contract).
-/
import Go2Lean
open Go2Lean Std.WP

set_option linter.unusedVariables false

namespace spike.heap

/-- `type Node struct` (`//lean:heap`) -/
structure Node where
  Key : Int64 := 0
  Val : Int64 := 0
  prev : Option (Ref Node) := none
  next : Option (Ref Node) := none
  deriving Repr, Inhabited

/-- `type List struct` (`//lean:heap`) -/
structure List where
  head : Option (Ref Node) := none
  tail : Option (Ref Node) := none
  n : Int64 := 0
  deriving Repr, Inhabited

/-- `type LRU struct` (`//lean:heap`). The map is a value of the value model
in the node of the cache. -/
structure LRU where
  cap : Int64 := 0
  items : GoMap Int64 (Option (Ref Node)) := default
  order : Option (Ref List) := none
  deriving Inhabited

/-- The heap of the package: one store for each marked type. -/
structure Mem where
  heapNode : Store Node := default
  heapList : Store List := default
  heapLRU : Store LRU := default
  deriving Inhabited

instance : HasStore Mem Node := ⟨Mem.heapNode, fun h s => { h with heapNode := s }, fun _ _ => rfl⟩
instance : HasStore Mem List := ⟨Mem.heapList, fun h s => { h with heapList := s }, fun _ _ => rfl⟩
instance : HasStore Mem LRU := ⟨Mem.heapLRU, fun h s => { h with heapLRU := s }, fun _ _ => rfl⟩

@[simp, go_simp] theorem Mem.store_Node (h : Mem) : HasStore.store (α := Node) h = h.heapNode := rfl
@[simp, go_simp] theorem Mem.setStore_Node (h : Mem) (s : Store Node) :
    HasStore.setStore h s = { h with heapNode := s } := rfl
@[simp, go_simp] theorem Mem.store_List (h : Mem) : HasStore.store (α := List) h = h.heapList := rfl
@[simp, go_simp] theorem Mem.setStore_List (h : Mem) (s : Store List) :
    HasStore.setStore h s = { h with heapList := s } := rfl
@[simp, go_simp] theorem Mem.store_LRU (h : Mem) : HasStore.store (α := LRU) h = h.heapLRU := rfl
@[simp, go_simp] theorem Mem.setStore_LRU (h : Mem) (s : Store LRU) :
    HasStore.setStore h s = { h with heapLRU := s } := rfl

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

/-- `func NewList() *List` (list.go:30) -/
def NewList : HeapM Mem (Option (Ref List)) := do
  return (← Heap.new ({} : List))

/-- `func (l *List) PushFront(n *Node)` (list.go:35) -/
def List.PushFront (l : Option (Ref List)) (n : Option (Ref Node)) : HeapM Mem Unit := do
  Heap.modify n (fun s0 => pure { s0 with prev := none })
  let v_1 := (← Heap.load l).head
  Heap.modify n (fun s0 => pure { s0 with next := v_1 })
  if ((← Heap.load l).head).isSome then
    let v_2 := (← Heap.load l).head
    Heap.modify v_2 (fun s0 => pure { s0 with prev := n })
  else
    Heap.modify l (fun s0 => pure { s0 with tail := n })
  Heap.modify l (fun s0 => pure { s0 with head := n })
  let v_3 := ((← Heap.load l).n) + 1
  Heap.modify l (fun s0 => pure { s0 with n := v_3 })

/-- `func (l *List) Remove(n *Node)` (list.go:48) -/
def List.Remove (l : Option (Ref List)) (n : Option (Ref Node)) : HeapM Mem Unit := do
  if ((← Heap.load n).prev).isSome then
    let v_1 := (← Heap.load n).prev
    let v_2 := (← Heap.load n).next
    Heap.modify v_1 (fun s0 => pure { s0 with next := v_2 })
  else
    let v_3 := (← Heap.load n).next
    Heap.modify l (fun s0 => pure { s0 with head := v_3 })
  if ((← Heap.load n).next).isSome then
    let v_4 := (← Heap.load n).next
    let v_5 := (← Heap.load n).prev
    Heap.modify v_4 (fun s0 => pure { s0 with prev := v_5 })
  else
    let v_6 := (← Heap.load n).prev
    Heap.modify l (fun s0 => pure { s0 with tail := v_6 })
  Heap.modify n (fun s0 => pure { s0 with prev := none })
  Heap.modify n (fun s0 => pure { s0 with next := none })
  let v_7 := ((← Heap.load l).n) - 1
  Heap.modify l (fun s0 => pure { s0 with n := v_7 })

/-- `func (l *List) Keys() []int` (list.go:65) -/
def List.Keys (l : Option (Ref List)) : HeapM Mem (Slice Int64) := do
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

/-- `func NewLRU(capacity int) *LRU` (lru.go:14) -/
def NewLRU (capacity : Int64) : HeapM Mem (Option (Ref LRU)) := do
  let v_1 ← NewList
  return (← Heap.new ({ cap := capacity, items := GoMap.make, order := v_1 } : LRU))

/-- `func (c *LRU) Get(k int) (int, bool)` (lru.go:19) -/
def LRU.Get (c : Option (Ref LRU)) (k : Int64) : HeapM Mem (Int64 × Bool) := do
  let n := ((← Heap.load c).items).find k
  let ok := ((← Heap.load c).items).has k
  if !ok then
    return (0, false)
  List.Remove ((← Heap.load c).order) n
  List.PushFront ((← Heap.load c).order) n
  return ((← Heap.load n).Val, true)

/-- `func (c *LRU) Put(k, v int)` (lru.go:32) -/
def LRU.Put (c : Option (Ref LRU)) (k v : Int64) : HeapM Mem Unit := do
  let n := ((← Heap.load c).items).find k
  let ok := ((← Heap.load c).items).has k
  if ok then
    Heap.modify n (fun s0 => pure { s0 with Val := v })
    List.Remove ((← Heap.load c).order) n
    List.PushFront ((← Heap.load c).order) n
    return
  if ((← Heap.load ((← Heap.load c).order)).n) = ((← Heap.load c).cap) then
    let t := (← Heap.load ((← Heap.load c).order)).tail
    List.Remove ((← Heap.load c).order) t
    let v_1 := (← Heap.load t).Key
    Heap.modify c (fun s0 => pure { s0 with items := s0.items.erase v_1 })
  let n_1 ← Heap.new ({ Key := k, Val := v } : Node)
  Heap.modify c (fun s0 => (do return { s0 with items := (← s0.items.insert k n_1) }))
  List.PushFront ((← Heap.load c).order) n_1

/-- `func (c *LRU) Len() int` (lru.go:50) -/
def LRU.Len (c : Option (Ref LRU)) : HeapM Mem Int64 := do
  return (← Heap.load ((← Heap.load c).order)).n

end spike.heap
