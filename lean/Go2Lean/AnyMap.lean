/-
A map with an `any` key, `map[any]V` (issue #340).

Go compares two keys by their dynamic types and values, and panics for a key that
cannot be hashed (a slice, a map or a function in it). `GoAny` does not have all that Go
compares: a `list` does not say if it is an array or a slice, an `err` and a `ptr` have no
address, and a NaN is not equal to itself.

So a key of the model is an `AnyKey`: a `GoAny` that is *plain*, for which equality in the
model is that of Go. A map is an `AnyMap V`: a `GoMap AnyKey V`, or `other`, a map of Go that
has a key that is not plain, such as one that a caller gives. An operation with such a key, and
each operation on `other`, stops with `GoError.otherKey`. No contract permits that, also not
one with `//lean:may_panic`. So a proof shows that each key is plain and that the map is not
`other`, and it says nothing of another run. The model never makes an `other` itself.
-/
import Go2Lean.Any
import Go2Lean.Map
import Go2Lean.Slices

open Std.WP

namespace Go2Lean

/-- The values with an equality that is that of Go: nil, a bool, an integer, a string, and
a value of a named type with only such fields. -/
@[simp, go_simp] def GoAny.plain : GoAny → Bool
  | .nil | .bool _ | .int _ | .int8 _ | .int16 _ | .int32 _ | .int64 _
  | .uint _ | .uint8 _ | .uint16 _ | .uint32 _ | .uint64 _ | .uintptr _ | .string _ => true
  | .named _ fs => plains fs
  | .float64 _ | .float32 _ | .err _ | .list _ | .ptr _ => false
where
  /-- Each value of a list is plain. -/
  @[simp, go_simp] plains : List GoAny → Bool
    | [] => true
    | v :: vs => v.plain && plains vs

/-- If two plain values are equal. It is false for each other value. -/
def GoAny.same : GoAny → GoAny → Bool
  | .nil, .nil => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .int8 a, .int8 b => a == b
  | .int16 a, .int16 b => a == b
  | .int32 a, .int32 b => a == b
  | .int64 a, .int64 b => a == b
  | .uint a, .uint b => a == b
  | .uint8 a, .uint8 b => a == b
  | .uint16 a, .uint16 b => a == b
  | .uint32 a, .uint32 b => a == b
  | .uint64 a, .uint64 b => a == b
  | .uintptr a, .uintptr b => a == b
  | .string a, .string b => a == b
  | .named n fs, .named m gs => n == m && sames fs gs
  | _, _ => false
where
  /-- Two lists are equal, value by value. -/
  sames : List GoAny → List GoAny → Bool
    | [], [] => true
    | a :: as, b :: bs => a.same b && sames as bs
    | _, _ => false

mutual
theorem GoAny.eq_of_same : ∀ a b : GoAny, a.same b = true → a = b
  | a, b, h => by
    cases a <;> cases b <;> simp_all [GoAny.same]
    exact GoAny.eq_of_sames _ _ h.2
theorem GoAny.eq_of_sames : ∀ as bs : List GoAny, GoAny.same.sames as bs = true → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [GoAny.same.sames] at h
  | _ :: _, [], h => by simp [GoAny.same.sames] at h
  | a :: as, b :: bs, h => by
    simp only [GoAny.same.sames, Bool.and_eq_true] at h
    rw [GoAny.eq_of_same a b h.1, GoAny.eq_of_sames as bs h.2]
end

mutual
theorem GoAny.same_self : ∀ a : GoAny, a.plain = true → a.same a = true
  | a, h => by
    cases a <;> simp_all [GoAny.same]
    exact GoAny.sames_self _ h
theorem GoAny.sames_self : ∀ as : List GoAny, GoAny.plain.plains as = true → GoAny.same.sames as as = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [GoAny.plain.plains, Bool.and_eq_true] at h
    simp [GoAny.same.sames, GoAny.same_self a h.1, GoAny.sames_self as h.2]
end

/-- A key of a `map[any]V`. -/
structure AnyKey where
  val : GoAny
  plain : val.plain = true

namespace AnyKey

@[ext] theorem ext {a b : AnyKey} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

instance : DecidableEq AnyKey := fun a b =>
  if h : a.val.same b.val = true then .isTrue (ext (GoAny.eq_of_same _ _ h))
  else .isFalse fun e => h (e ▸ GoAny.same_self _ a.plain)

instance : Inhabited AnyKey := ⟨⟨.nil, rfl⟩⟩

instance : Repr AnyKey := ⟨fun k n => reprPrec k.val n⟩

@[simp, go_simp] theorem mk_eq_iff (a b : GoAny) (ha : a.plain = true) (hb : b.plain = true) :
    ((⟨a, ha⟩ : AnyKey) = ⟨b, hb⟩) = (a = b) := by simp

end AnyKey

/-- The key of a map for the value `x`. For a value that is not plain the model does not know
what Go does (a panic, or a key with an address), so it stops, and no contract permits it. -/
def GoAny.key (x : GoAny) : GoM AnyKey :=
  if h : x.plain = true then pure ⟨x, h⟩ else throw .otherKey

@[spec] theorem GoAny.key_spec (x : GoAny) :
    ⦃ x.plain = true ⦄ x.key ⦃ fun k => k.val = x ⦄ := by
  vcgen [GoAny.key]
  case vc1 h hn => exact hn h

/-! The trust in `AnyMap` needs these facts: a change that breaks one must not build. -/

/-- No `//lean:may_panic` permits the stop. -/
theorem GoError.not_mayPanic_otherKey : ¬ GoError.mayPanic .otherKey := id

/-- An error is not plain: Go compares the addresses of two values of `errors.New`. -/
theorem GoAny.not_plain_err (e : Err) : (GoAny.err e).plain = false := rfl

/-- A slice in a field is not plain, also a nil one: Go panics for the key `S{}` of
`type S struct{ s []int }`. -/
theorem GoAny.not_plain_list (type : String) (vs : List GoAny) :
    (GoAny.named type [.list vs]).plain = false := rfl

/-- Two types with the same underlying value give two keys. -/
theorem GoAny.same_types (a b : String) (h : a ≠ b) (fs gs : List GoAny) :
    (GoAny.named a fs).same (.named b gs) = false := by simp [GoAny.same, h]

/-- A Go map `map[any]V`. -/
inductive AnyMap (V : Type) where
  | known (m : GoMap AnyKey V)
  /-- The map has a key that is not plain. Nothing more is known of it. -/
  | other

namespace AnyMap

variable {V : Type}

/-- The Go zero value is a nil map. -/
instance : Inhabited (AnyMap V) := ⟨.known default⟩

instance [Repr V] : Repr (AnyMap V) where
  reprPrec
    | .known m, n => reprPrec m n
    | .other, _ => "other"

/-- The entries of the map, if it has only plain keys. Each operation starts with it. -/
def get (m : AnyMap V) : GoM (GoMap AnyKey V) :=
  match m with
  | .known m => pure m
  | .other => throw .otherKey

@[spec] theorem get_spec (m : AnyMap V) :
    ⦃ m ≠ .other ⦄ m.get ⦃ fun r => m = .known r ⦄ := by
  cases m with
  | known m => vcgen [get]
  | other => vcgen [get]; exact absurd rfl ‹_›

/-- Go `make(map[any]V)`. -/
def make : AnyMap V := .known GoMap.make

/-- Go `m == nil`. -/
def isNil (m : AnyMap V) : GoM Bool := return !(← m.get).live

/-- Go `len(m)`. -/
def len (m : AnyMap V) : GoM GoInt := return (← m.get).len

/-- Go `m[k]`. -/
def find [Inhabited V] (m : AnyMap V) (k : GoAny) : GoM V := do
  let k ← k.key
  return (← m.get).find k

/-- Go `v, ok := m[k]`. -/
def find? [Inhabited V] (m : AnyMap V) (k : GoAny) : GoM (V × Bool) := do
  let k ← k.key
  let m ← m.get
  return (m.find k, m.has k)

/-- Go `m[k] = v`. -/
def insert (m : AnyMap V) (k : GoAny) (v : V) : GoM (AnyMap V) := do
  let k ← k.key
  return .known (← (← m.get).insert k v)

/-- Go `delete(m, k)`. -/
def erase (m : AnyMap V) (k : GoAny) : GoM (AnyMap V) := do
  let k ← k.key
  return .known ((← m.get).erase k)

/-- A literal `map[any]V{k1: v1, …}`. -/
def ofList (l : List (GoAny × V)) : GoM (AnyMap V) := l.foldlM (fun m (k, v) => m.insert k v) make

/-- The start of a `range` loop: see `GoMap.rangeSlice`. -/
def rangeSlice (m : AnyMap V) : GoIO (Slice (GoAny × V)) := do
  let m ← m.get
  let s ← m.rangeSlice
  return ⟨s.data.map fun (k, v) => (k.val, v), by simpa using s.size_lt⟩

/-! The specifications: each needs a map that is not `other`, and a plain key. -/

@[spec] theorem isNil_spec (m : AnyMap V) :
    ⦃ m ≠ .other ⦄ m.isNil ⦃ fun r => ∃ g, m = .known g ∧ r = !g.live ⦄ := by
  vcgen [isNil]
  all_goals first | assumption | exact ⟨_, rfl, rfl⟩

@[spec] theorem len_spec (m : AnyMap V) :
    ⦃ m ≠ .other ⦄ m.len ⦃ fun r => ∃ g, m = .known g ∧ r = g.len ⦄ := by
  vcgen [len]
  all_goals first | assumption | exact ⟨_, rfl, rfl⟩

@[spec] theorem find_spec [Inhabited V] (m : AnyMap V) (k : GoAny) :
    ⦃ m ≠ .other ∧ k.plain = true ⦄ m.find k
    ⦃ fun r => ∃ g j, m = .known g ∧ j.val = k ∧ r = g.find j ⦄ := by
  vcgen [find]
  all_goals first | exact ‹_ ∧ _›.1 | exact ‹_ ∧ _›.2 | exact ⟨_, _, rfl, ‹_›, rfl⟩

@[spec] theorem find?_spec [Inhabited V] (m : AnyMap V) (k : GoAny) :
    ⦃ m ≠ .other ∧ k.plain = true ⦄ m.find? k
    ⦃ fun r => ∃ g j, m = .known g ∧ j.val = k ∧ r = (g.find j, g.has j) ⦄ := by
  vcgen [find?]
  all_goals first | exact ‹_ ∧ _›.1 | exact ‹_ ∧ _›.2 | exact ⟨_, _, rfl, ‹_›, rfl⟩

/-- `m[k] = v` needs a map that is not nil too. -/
@[spec] theorem insert_spec (m : AnyMap V) (k : GoAny) (v : V) :
    ⦃ k.plain = true ∧ ∃ g, m = .known g ∧ g.live = true ∧ g.size + 1 < 2 ^ 63 ⦄ m.insert k v
    ⦃ fun r => ∃ g j g', m = .known g ∧ j.val = k ∧ r = .known g' ∧ g'.live = true ∧
        (∀ i, g'.get? i = if i = j then some v else g.get? i) ∧
        g'.size = if g.has j = true then g.size else g.size + 1 ⦄ := by
  apply Triple.intro
  rintro ⟨hk, g, rfl, hl, hs⟩
  have hr : (AnyMap.known g).insert k v = pure (.known (g.put ⟨k, hk⟩ v)) := by
    simp [insert, GoAny.key, hk, get, GoMap.insert, hl, hs]
  have hc : g.canPut ⟨k, hk⟩ := ⟨hl, .inr hs⟩
  rw [hr]
  exact (Std.triple_pure ⟨g, ⟨k, hk⟩, _, rfl, rfl, rfl, GoMap.live_put _ _ _ hc,
    fun i => GoMap.get?_put _ _ _ _ hc, GoMap.size_put _ _ _ hc⟩).le_wp trivial

@[spec] theorem erase_spec (m : AnyMap V) (k : GoAny) :
    ⦃ m ≠ .other ∧ k.plain = true ⦄ m.erase k
    ⦃ fun r => ∃ g j, m = .known g ∧ j.val = k ∧ r = .known (g.erase j) ⦄ := by
  vcgen [erase]
  all_goals first | exact ‹_ ∧ _›.1 | exact ‹_ ∧ _›.2 | exact ⟨_, _, rfl, ‹_›, rfl⟩

/-- The entries of a `range` loop: each entry of the map once, in an order that is not known. -/
@[spec] theorem rangeSlice_spec (m : AnyMap V) :
    ⦃ fun _ => m ≠ .other ⦄ m.rangeSlice
    ⦃ fun r _ => ∃ g, m = .known g ∧ r.size = g.size ∧
        r.data.toList.Perm (g.entries.map fun (k, v) => (k.val, v)) ⦄ := by
  vcgen [rangeSlice]
  case vc1 h =>
    refine ⟨_, rfl, by simpa using h.1, ?_⟩
    simpa using h.2.map fun x => (x.1.val, x.2)

/-- The map of a literal, if each key is plain: `known` of the same literal with `AnyKey`. -/
@[spec] theorem ofList_spec (l : List (GoAny × V)) :
    ⦃ (l.all fun e => e.1.plain) = true ∧ l.length < 2 ^ 63 ⦄ ofList l
    ⦃ fun r => ∃ l', l'.map (fun (k, v) => (k.val, v)) = l ∧ r = .known (GoMap.ofList l') ⦄ := by
  apply Std.triple_of
  rintro ⟨hp, hs⟩
  replace hp : ∀ e ∈ l, e.1.plain = true := List.all_eq_true.mp hp
  suffices h : ∀ (l : List (GoAny × V)) (g : GoMap AnyKey V), g.live = true →
      g.size + l.length < 2 ^ 63 → (∀ e ∈ l, e.1.plain = true) →
      ∃ l' : List (AnyKey × V), l'.map (fun (k, v) => (k.val, v)) = l ∧
        l.foldlM (fun m (k, v) => m.insert k v) (.known g) =
          (pure (.known (l'.foldl (fun m (k, v) => m.put k v) g)) : GoM (AnyMap V)) by
    obtain ⟨l', h1, h2⟩ := h l GoMap.make rfl (by simpa using hs) hp
    exact ⟨_, h2, l', h1, rfl⟩
  intro l
  induction l with
  | nil => intro g _ _ _; exact ⟨[], rfl, rfl⟩
  | cons e l ih =>
    intro g hl hs hp
    obtain ⟨k, v⟩ := e
    have hk : k.plain = true := hp (k, v) (by simp)
    simp only [List.length_cons] at hs
    have hc : g.canPut ⟨k, hk⟩ := ⟨hl, .inr (by omega)⟩
    have hi : (AnyMap.known g).insert k v = pure (.known (g.put ⟨k, hk⟩ v)) := by
      have : g.size + 1 < 2 ^ 63 := by omega
      simp [insert, GoAny.key, hk, get, GoMap.insert, hl, this]
    obtain ⟨l', h1, h2⟩ := ih (g.put ⟨k, hk⟩ v) (GoMap.live_put _ _ _ hc)
      (by rw [GoMap.size_put _ _ _ hc]; split <;> omega) (fun e he => hp e (by simp [he]))
    exact ⟨(⟨k, hk⟩, v) :: l', by simp [h1], by simp only [List.foldlM_cons, hi, pure_bind, h2, List.foldl_cons]⟩

end AnyMap

end Go2Lean
