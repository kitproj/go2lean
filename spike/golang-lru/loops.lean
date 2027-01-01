import simplelru.more
open Go2Lean Std.WP
namespace simplelru
variable {K V : Type} [Inhabited K] [DecidableEq K] [Inhabited V]

/-- One pass of a loop. -/
theorem loop_eq {σ β : Type} (l : Lean.Loop) (s : β) (f : Unit → β → HeapM σ (ForInStep β)) :
    forIn l s f = (do match ← f () s with | .done b => pure b | .yield b => forIn l b f) :=
  Lean.Loop.forIn_eq_of_monadTail

/-- The loop of `Resize` removes the oldest pair `n` times. -/
theorem resize_loop (diff : Int64) (n : Nat) : ∀ {h : MemOf K V} {c : LRU K V} {l r ns} (i : Int64),
    Inv h c l r ns → i.toInt + n = diff.toInt →
    ∃ h' c' ns', (forIn (Lean.Loop.mk) (some c, i) (fun (_ : Unit) (s : Option (LRU K V) × Int64) =>
        (if s.2 < diff then do
          let r ← LRU.removeOldest s.1
          pure (ForInStep.yield (r, s.2 + 1))
        else pure (ForInStep.done (s.1, s.2)) : HeapM (MemOf K V) _)) : HeapM (MemOf K V) _) h =
          Except.ok ((some c', diff), h') ∧
      Inv h' c' l r ns' ∧ c'.size = c.size ∧ view h' ns' = (view h ns).take ((view h ns).length - n) := by
  induction n with
  | zero =>
    intro h c l r ns i I hi
    have : i = diff := Int64.toInt_inj.mp (by simpa using hi)
    subst this
    refine ⟨h, c, ns, ?_, I, rfl, by simp⟩
    rw [loop_eq]; simp
  | succ n ih =>
    intro h c l r ns i I hi
    obtain ⟨h1, c1, n1, a1, a2, a3, a4⟩ := removeOldest_ok I
    have hd := diff.toInt_lt
    have hl := i.le_toInt
    have hi1 : (i + 1).toInt = i.toInt + 1 := by
      rw [Int64.toInt_add, Int64.toInt_one, Int.bmod_eq_of_le] <;> omega
    obtain ⟨h2, c2, n2, b1, b2, b3, b4⟩ := ih (i + 1) a2 (by rw [hi1]; omega)
    refine ⟨h2, c2, n2, ?_, b2, by rw [b3, a3], ?_⟩
    · rw [loop_eq]
      have : i < diff := by rw [Int64.lt_iff_toInt_lt]; omega
      simpa [this, a1] using b1
    · rw [b4, a4, List.dropLast_eq_take, List.take_take, List.length_take]; congr 1; omega

/-- The cache after `c.size = size`. -/
theorem Inv.resized {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) {size : Int64}
    (h0 : 0 < size.toInt) (h1 : size.toInt < 2 ^ 62) (hb : (ns.length : Int) ≤ size.toInt) :
    Inv h { c with size := size } l r ns :=
  { list := I.list, root := I.root, len := I.len, ring := I.ring, nodup := I.nodup, valid := I.valid, own := I.own, keys := I.keys, items := I.items, live := I.live, count := I.count, pos := h0, small := h1, bound := hb, cb := I.cb }

/-- `Resize` keeps the `m` newest pairs for a size `m`, and gives the number of those that went. -/
theorem Resize_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) (size : Int64) (m : Nat)
    (hm : size.toInt = m) (h0 : 0 < m) (h1 : m < 2 ^ 62) :
    ∃ h' c' ns' d, LRU.Resize (some c) size h = Except.ok ((d, some c'), h') ∧
      d.toInt = ((view h ns).length - m : Nat) ∧
      Inv h' c' l r ns' ∧ c'.size = size ∧ view h' ns' = (view h ns).take m := by
  obtain ⟨n, a1, a2, a3⟩ := Len_ok I
  have hs := I.small
  have hsub : (n - size).toInt = n.toInt - size.toInt := by
    rw [Int64.toInt_sub, Int.bmod_eq_of_le] <;> omega
  have hlt : (n - size < 0) ↔ (view h ns).length < m := by
    rw [Int64.lt_iff_toInt_lt, hsub, Int64.toInt_zero]; omega
  have hv : ∀ (h : MemOf K V) ns, (view h ns).length = ns.length := fun h ns => by simp [view]
  obtain ⟨d, hd, hds⟩ : ∃ d : Int64, (if n - size < 0 then 0 else n - size) = d ∧
      d.toInt = ((view h ns).length - m : Nat) := by
    refine ⟨_, rfl, ?_⟩
    split
    · rename_i hh; have := hlt.mp hh; rw [Int64.toInt_zero]; omega
    · rename_i hh; have := mt hlt.mpr hh; rw [hsub]; omega
  obtain ⟨h2, c2, n2, b1, b2, b3, b4⟩ := resize_loop d ((view h ns).length - m) 0 I
    (by rw [hds, Int64.toInt_zero]; omega)
  have hview : view h2 n2 = (view h ns).take m := by
    rw [b4]; by_cases hh : (view h ns).length ≤ m
    · rw [List.take_of_length_le (by omega), List.take_of_length_le hh]
    · congr 1; omega
  have hlen : n2.length ≤ m := by rw [← hv h2, hview, List.length_take]; omega
  refine ⟨h2, { c2 with size := size }, n2, d, ?_, hds, b2.resized (by omega) (by omega) (by omega), rfl, hview⟩
  unfold LRU.Resize
  simp at b1
  by_cases hh : n - size < 0
  · simp only [hh, ite_true] at hd; subst hd
    simp [a1, hh, Gadget.forInLoopWithInvariantAndVariant, b1, Ptr.modify, Ptr.get]
  · simp only [hh, ite_false] at hd; subst hd
    simp [a1, hh, Gadget.forInLoopWithInvariantAndVariant, b1, Ptr.modify, Ptr.get]

theorem Ring.prev_of {s : EStore K V} {r e : ERef K V} {xs ys : List (ERef K V)}
    (h : Ring s r (xs ++ e :: ys)) : (s.read e).prev = some (xs.getLastD r) := by
  have hpre : r :: xs = (r :: xs).dropLast ++ [xs.getLastD r] := by
    rcases List.eq_nil_or_concat xs with rfl | ⟨zs, z, rfl⟩
    · simp
    · rw [List.concat_eq_append, ← List.cons_append, List.dropLast_concat]; simp
  obtain ⟨b', post, hpost⟩ : ∃ b' post, ys ++ [r] = b' :: post := by
    cases ys with
    | nil => exact ⟨r, [], rfl⟩
    | cons y ys => exact ⟨y, ys ++ [r], rfl⟩
  have e1 : r :: (xs ++ e :: ys ++ [r]) = (r :: xs).dropLast ++ xs.getLastD r :: e :: b' :: post := by
    have : r :: (xs ++ e :: ys ++ [r]) = (r :: xs) ++ e :: (ys ++ [r]) := by simp
    rw [this, hpost]; conv => lhs; rw [hpre]
    simp
  unfold Ring at h
  rw [e1, chain_mid] at h
  simp only [chain_cc] at h
  exact h.2.1.2

/-- `PrevEntry` gives the node before e, and nil for the first one. -/
theorem PrevEntry_ok {h : MemOf K V} {c : LRU K V} {l r} {e : ERef K V} {xs ys} (I : Inv h c l r (xs ++ e :: ys)) :
    internal_Entry.PrevEntry (some e) h = Except.ok (xs.getLast?, h) := by
  have hp := I.ring.prev_of
  have ho := I.own e (by simp)
  unfold internal_Entry.PrevEntry
  rcases List.eq_nil_or_concat xs with rfl | ⟨zs, z, rfl⟩
  · simp at hp; simp [hp, ho, I.root]
  · have hz : z ≠ r := by rintro rfl; have := I.nodup; simp at this
    simp at hp; simp [hp, ho, I.root, hz]

/-- A slice with the elements xs. -/
def Has {α : Type} (a : Slice α) (xs : List α) : Prop := a.data.toList = xs

theorem set_has {α : Type} [Inhabited α] {a : Slice α} {xs : List α} {x y : α} {ys : List α} (i : Int64) (ha : Has a (xs ++ x :: ys))
    (hi : i.toInt = xs.length) : ∃ b, Slice.set a i y = Except.ok b ∧ Has b (xs ++ y :: ys) := by
  have hs : a.size = xs.length + ys.length + 1 := by
    have := congrArg List.length ha; simp at this; simp [Slice.size]; omega
  refine ⟨_, by unfold Slice.set; rw [ite_eq_left (by omega)]; rfl, ?_⟩
  simp only [Has] at ha ⊢
  rw [Array.toList_setIfInBounds, ha, hi]; simp

/-- The loop of `Keys` and `Values`, where f is the field. -/
theorem walk_loop {α : Type} [Inhabited α] (f : internal_Entry K V → α) {h : MemOf K V} {c : LRU K V} {l r ns}
    (I : Inv h c l r ns) : ∀ (xs ys : List (ERef K V)) (a : Slice α) (i : Int64), ns = xs ++ ys →
      Has a ((ys.reverse.map fun x => f (h.heapinternal_Entry.read x)) ++ List.replicate xs.length default) →
      i.toInt = ys.length →
    ∃ b j, (forIn (Lean.Loop.mk) (a, i, xs.getLast?) (fun (_ : Unit) (s : Slice α × Int64 × Option (ERef K V)) =>
        (if s.2.2.isSome then do
          let e ← Heap.load s.2.2
          let b ← (Slice.set s.1 s.2.1 (f e) : GoM (Slice α))
          let p ← internal_Entry.PrevEntry s.2.2
          pure (ForInStep.yield (b, s.2.1 + 1, p))
        else pure (ForInStep.done (s.1, s.2.1, s.2.2)) : HeapM (MemOf K V) _)) : HeapM (MemOf K V) _) h =
          Except.ok ((b, j, none), h) ∧
      Has b (ns.reverse.map fun x => f (h.heapinternal_Entry.read x)) := by
  intro xs
  induction hn : xs.length generalizing xs with
  | zero =>
    intro ys a i e1 ha hi
    have : xs = [] := List.eq_nil_of_length_eq_zero hn
    subst this
    refine ⟨a, i, ?_, by simpa [e1] using ha⟩
    rw [loop_eq]; simp
  | succ n ih =>
    intro ys a i e1 ha hi
    rcases List.eq_nil_or_concat xs with rfl | ⟨zs, z, rfl⟩
    · simp at hn
    · simp at hn
      subst e1
      obtain ⟨b, b1, b2⟩ := set_has (y := f (h.heapinternal_Entry.read z)) i (by simpa [List.replicate_succ] using ha) (by simpa using hi)
      have hp := PrevEntry_ok (xs := zs) (e := z) (ys := ys) (by simpa using I)
      have hb := I.bound
      have hs := I.small
      have hi1 : (i + 1).toInt = i.toInt + 1 := by
        simp at hb
        rw [Int64.toInt_add, Int64.toInt_one, Int.bmod_eq_of_le] <;> omega
      obtain ⟨b', j, c1, c2⟩ := ih zs hn (z :: ys) b (i + 1) (by simp) (by simpa [hn] using b2) (by rw [hi1]; simp; omega)
      refine ⟨b', j, ?_, c2⟩
      rw [loop_eq]
      simpa [b1, hp] using c1

@[simp] theorem get_ap {σ : Type} (h : σ) : (get : HeapM σ σ) h = Except.ok (h, h) := rfl

theorem back_any {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) :
    internal_LruList.Back (some l) h = Except.ok (ns.getLast?, h) := by
  by_cases hn : ns = []
  · subst hn; simpa using back_nil I
  · rw [back_ok I.weak hn, List.getLast?_eq_some_getLast hn]

theorem make_has {α : Type} [Inhabited α] (n : Int64) (m : Nat) (hn : n.toInt = m) :
    ∃ a, (Slice.make n : GoM (Slice α)) = Except.ok a ∧ Has a (List.replicate m default) := by
  refine ⟨_, by unfold Slice.make; rw [dite_eq_left (by omega)]; rfl, ?_⟩
  simp [Has, hn]

/-- `Keys` gives the keys, the oldest first, and changes nothing. -/
theorem Keys_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) :
    ∃ a, LRU.Keys (some c) h = Except.ok (a, h) ∧ a.data.toList = (view h ns).reverse.map (·.1) := by
  obtain ⟨a, a1, a2⟩ := make_has (α := K) (h.heapinternal_LruList.read l).len ns.length I.len
  obtain ⟨b, j, b1, b2⟩ := walk_loop (·.Key) I ns [] a 0 (by simp) (by simpa using a2) (by simp)
  refine ⟨b, ?_, by rw [b2]; simp [view]⟩
  unfold LRU.Keys internal_LruList.Length
  simp at b1
  simp [Ptr.get, I.list, a1, back_any I, Gadget.forInLoopWithInvariantAndVariant, b1]

/-- `Values` gives the values, the oldest first, and changes nothing. -/
theorem Values_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) :
    ∃ a, LRU.Values (some c) h = Except.ok (a, h) ∧ a.data.toList = (view h ns).reverse.map (·.2) := by
  obtain ⟨a, a1, a2⟩ := make_has (α := V) c.items.len ns.length (by rw [GoMap.toInt_len, I.count])
  obtain ⟨b, j, b1, b2⟩ := walk_loop (·.Value) I ns [] a 0 (by simp) (by simpa using a2) (by simp)
  refine ⟨b, ?_, by rw [b2]; simp [view]⟩
  unfold LRU.Values
  simp at b1
  simp [Ptr.get, I.list, a1, back_any I, Gadget.forInLoopWithInvariantAndVariant, b1]
#print axioms Resize_ok
#print axioms walk_loop
#print axioms Keys_ok
#print axioms Values_ok
end simplelru
