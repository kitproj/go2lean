import simplelru.loops
open Go2Lean Std.WP
namespace simplelru
variable {K V : Type} [Inhabited K] [DecidableEq K] [Inhabited V]

/-- A call of a method of the cache. The size of `resize` is positive and below 2^62. -/
inductive Call (K V : Type) where
  | add (k : K) (v : V)
  | get (k : K)
  | contains (k : K)
  | peek (k : K)
  | remove (k : K)
  | removeOldest
  | getOldest
  | keys
  | values
  | len
  | resize (size : Int64) (h0 : 0 < size.toInt) (h1 : size.toInt < 2 ^ 62)

/-- What a call returns. -/
inductive Ret (K V : Type) where
  | bool (b : Bool)
  | value (v : V) (ok : Bool)
  | pair (k : K) (v : V) (ok : Bool)
  | keys (ks : List K)
  | values (vs : List V)
  | int (n : Int)

/-- The call in the model of the Go code. -/
def Call.run (c : Option (LRU K V)) : Call K V → HeapM (MemOf K V) (Ret K V × Option (LRU K V))
  | .add k v => do let r ← LRU.Add c k v; pure (.bool r.1, r.2)
  | .get k => do let r ← LRU.Get c k; pure (.value r.1 r.2, c)
  | .contains k => do let r ← (LRU.Contains c k : GoM Bool); pure (.bool r, c)
  | .peek k => do let r ← LRU.Peek c k; pure (.value r.1 r.2, c)
  | .remove k => do let r ← LRU.Remove c k; pure (.bool r.1, r.2)
  | .removeOldest => do let r ← LRU.RemoveOldest c; pure (.pair r.1 r.2.1 r.2.2.1, r.2.2.2)
  | .getOldest => do let r ← LRU.GetOldest c; pure (.pair r.1 r.2.1 r.2.2, c)
  | .keys => do let r ← LRU.Keys c; pure (.keys r.data.toList, c)
  | .values => do let r ← LRU.Values c; pure (.values r.data.toList, c)
  | .len => do let r ← LRU.Len c; pure (.int r.toInt, c)
  | .resize n _ _ => do let r ← LRU.Resize c n; pure (.int r.1.toInt, r.2)

/-- An LRU cache: its size and its pairs, the newest first. -/
structure Cache (K V : Type) where
  size : Nat
  pairs : List (K × V)

/-- The call on an LRU cache. -/
def Call.spec (c : Cache K V) : Call K V → Ret K V × Cache K V
  | .add k v => match c.pairs.find? (·.1 = k) with
    | some _ => (.bool false, { c with pairs := (k, v) :: c.pairs.filter (·.1 ≠ k) })
    | none => (.bool (c.size < c.pairs.length + 1), { c with pairs := ((k, v) :: c.pairs).take c.size })
  | .get k => match c.pairs.find? (·.1 = k) with
    | some p => (.value p.2 true, { c with pairs := p :: c.pairs.filter (·.1 ≠ k) })
    | none => (.value default false, c)
  | .contains k => (.bool (c.pairs.find? (·.1 = k)).isSome, c)
  | .peek k => match c.pairs.find? (·.1 = k) with
    | some p => (.value p.2 true, c)
    | none => (.value default false, c)
  | .remove k => (.bool (c.pairs.find? (·.1 = k)).isSome, { c with pairs := c.pairs.filter (·.1 ≠ k) })
  | .removeOldest => (.pair (oldest c.pairs).1 (oldest c.pairs).2.1 (oldest c.pairs).2.2, { c with pairs := c.pairs.dropLast })
  | .getOldest => (.pair (oldest c.pairs).1 (oldest c.pairs).2.1 (oldest c.pairs).2.2, c)
  | .keys => (.keys (c.pairs.reverse.map (·.1)), c)
  | .values => (.values (c.pairs.reverse.map (·.2)), c)
  | .len => (.int c.pairs.length, c)
  | .resize n _ _ => (.int (c.pairs.length - n.toInt.toNat : Nat), { size := n.toInt.toNat, pairs := c.pairs.take n.toInt.toNat })

/-- The calls, one after the other, with what each returns. -/
def runAll (c : Option (LRU K V)) : List (Call K V) → HeapM (MemOf K V) (List (Ret K V) × Option (LRU K V))
  | [] => pure ([], c)
  | o :: os => do let r ← o.run c; let s ← runAll r.2 os; pure (r.1 :: s.1, s.2)

def specAll (c : Cache K V) : List (Call K V) → List (Ret K V) × Cache K V
  | [] => ([], c)
  | o :: os => let r := o.spec c; let s := specAll r.2 os; (r.1 :: s.1, s.2)

/-- The cache of a state. -/
def cacheOf (h : MemOf K V) (c : LRU K V) (ns : List (ERef K V)) : Cache K V := ⟨c.size.toInt.toNat, view h ns⟩

theorem call_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) (o : Call K V) :
    ∃ h' c' ns', o.run (some c) h = Except.ok (((o.spec (cacheOf h c ns)).1, some c'), h') ∧
      Inv h' c' l r ns' ∧ cacheOf h' c' ns' = (o.spec (cacheOf h c ns)).2 := by
  have hp := I.pos
  have hbd := I.bound
  have hv : (view h ns).length = ns.length := by simp [view]
  cases o with
  | add k v =>
    obtain ⟨h1, c1, n1, a1, a2, a3, a4⟩ := Add_ok I k v
    cases hf : (view h ns).find? (·.1 = k) with
    | some p =>
      simp only [specAdd, hf] at a1 a4
      exact ⟨h1, c1, n1, by simp only [Call.run, Call.spec, cacheOf, hf, bind_ap, a1, pure_ap], a2,
        by simp only [Call.spec, cacheOf, hf, a3, a4]⟩
    | none =>
      simp only [specAdd, hf] at a1 a4
      by_cases hb : c.size.toInt < (view h ns).length + 1
      · simp only [hb, ite_true] at a1 a4
        have hb' : c.size.toInt.toNat < (view h ns).length + 1 := by omega
        refine ⟨h1, c1, n1, by simp only [Call.run, Call.spec, cacheOf, hf, bind_ap, a1, pure_ap, hb', decide_true], a2, ?_⟩
        simp only [Call.spec, cacheOf, hf, a3, a4, List.dropLast_eq_take, List.length_cons]
        congr 2; omega
      · simp only [hb, ite_false] at a1 a4
        have hb' : ¬ c.size.toInt.toNat < (view h ns).length + 1 := by omega
        refine ⟨h1, c1, n1, by simp only [Call.run, Call.spec, cacheOf, hf, bind_ap, a1, pure_ap, hb', decide_false], a2, ?_⟩
        simp only [Call.spec, cacheOf, hf, a3, a4]
        rw [List.take_of_length_le (by simp only [List.length_cons]; omega)]
  | get k =>
    obtain ⟨h1, n1, a1, a2, a3⟩ := Get_ok I k
    cases hf : (view h ns).find? (·.1 = k) <;> simp only [specGet, hf] at a1 a3 <;>
      exact ⟨h1, c, n1, by simp only [Call.run, Call.spec, cacheOf, hf, bind_ap, a1, pure_ap], a2,
        by simp only [Call.spec, cacheOf, hf, a3]⟩
  | contains k => exact ⟨h, c, ns, by simp [Call.run, Call.spec, cacheOf, Contains_ok I], I, rfl⟩
  | peek k =>
    refine ⟨h, c, ns, ?_, I, ?_⟩ <;> cases hf : (view h ns).find? (·.1 = k) <;>
      simp [Call.run, Call.spec, cacheOf, Peek_ok I, specGet, hf]
  | remove k =>
    obtain ⟨h1, c1, n1, a1, a2, a3, a4⟩ := Remove_ok I k
    exact ⟨h1, c1, n1, by simp [Call.run, Call.spec, cacheOf, a1], a2, by simp only [Call.spec, cacheOf, a3, a4]⟩
  | removeOldest =>
    obtain ⟨h1, c1, n1, a1, a2, a3, a4⟩ := RemoveOldest_ok I
    exact ⟨h1, c1, n1, by simp [Call.run, Call.spec, cacheOf, a1], a2, by simp only [Call.spec, cacheOf, a3, a4]⟩
  | getOldest => exact ⟨h, c, ns, by simp [Call.run, Call.spec, cacheOf, GetOldest_ok I], I, rfl⟩
  | keys =>
    obtain ⟨a, a1, a2⟩ := Keys_ok I
    exact ⟨h, c, ns, by simp [Call.run, Call.spec, cacheOf, a1, a2], I, rfl⟩
  | values =>
    obtain ⟨a, a1, a2⟩ := Values_ok I
    exact ⟨h, c, ns, by simp [Call.run, Call.spec, cacheOf, a1, a2], I, rfl⟩
  | len =>
    obtain ⟨n, a1, a2, a3⟩ := Len_ok I
    exact ⟨h, c, ns, by simp [Call.run, Call.spec, cacheOf, a1, a2], I, rfl⟩
  | resize n h0 h1 =>
    obtain ⟨h2, c1, n1, d, a1, a2, a3, a4, a5⟩ := Resize_ok I n n.toInt.toNat (by omega) (by omega) (by omega)
    exact ⟨h2, c1, n1, by simp only [Call.run, Call.spec, cacheOf, bind_ap, a1, a2, pure_ap], a3, by simp only [Call.spec, cacheOf, a4, a5]⟩

theorem runAll_ok (os : List (Call K V)) : ∀ {h : MemOf K V} {c : LRU K V} {l r ns}, Inv h c l r ns →
    ∃ h' c' ns', runAll (some c) os h = Except.ok (((specAll (cacheOf h c ns) os).1, some c'), h') ∧
      Inv h' c' l r ns' ∧ cacheOf h' c' ns' = (specAll (cacheOf h c ns) os).2 := by
  induction os with
  | nil => intro h c l r ns I; exact ⟨h, c, ns, rfl, I, rfl⟩
  | cons o os ih =>
    intro h c l r ns I
    obtain ⟨h1, c1, n1, a1, a2, a3⟩ := call_ok I o
    obtain ⟨h2, c2, n2, b1, b2, b3⟩ := ih a2
    rw [a3] at b1 b3
    exact ⟨h2, c2, n2, by simp [runAll, a1, b1, specAll], b2, b3⟩

/-- **`simplelru` is an LRU cache.** From `NewLRU(size, nil)` with `0 < size < 2^62`, each sequence
of calls ends with no panic, and each call returns what it returns on an LRU cache of that size.
The cache never has more pairs than its size. -/
theorem simplelru_ok (h : MemOf K V) (size : Int64) (h0 : 0 < size.toInt) (h1 : size.toInt < 2 ^ 62)
    (os : List (Call K V)) :
    ∃ h' c', (do let c ← NewLRU size none; runAll c.1 os) h =
        Except.ok (((specAll ⟨size.toInt.toNat, []⟩ os).1, some c'), h') ∧
      (specAll ⟨size.toInt.toNat, []⟩ os).2.pairs.length ≤ (specAll ⟨size.toInt.toNat, []⟩ os).2.size := by
  obtain ⟨h1, c, l, r, a1, a2, a3⟩ := NewLRU_ok h size h0 h1
  obtain ⟨h2, c2, n2, b1, b2, b3⟩ := runAll_ok os a2
  have e : cacheOf h1 c [] = ⟨size.toInt.toNat, []⟩ := by simp only [cacheOf, a3]; rfl
  rw [e] at b1 b3
  refine ⟨h2, c2, by simp only [bind_ap, a1, b1], ?_⟩
  rw [← b3]; have := b2.bound; have hp := b2.pos; simp only [cacheOf, view, List.length_map]; omega
#print axioms simplelru_ok
end simplelru
