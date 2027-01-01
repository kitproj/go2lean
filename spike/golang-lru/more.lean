import simplelru.ring
open Go2Lean Std.WP
namespace simplelru
variable {K V : Type} [Inhabited K] [DecidableEq K] [Inhabited V]

theorem Inv.weak {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) : Inv' h c l r ns :=
  { list := I.list, root := I.root, len := I.len, ring := I.ring, nodup := I.nodup, valid := I.valid, own := I.own, keys := I.keys, items := I.items, live := I.live, count := I.count, pos := I.pos, small := I.small, bound := by have := I.bound; omega, cb := I.cb }

theorem back_nil {h : MemOf K V} {c : LRU K V} {l r} (I : Inv h c l r []) :
    internal_LruList.Back (some l) h = Except.ok (none, h) := by
  have h3 : (h.heapinternal_LruList.read l).len = 0 := by
    have := I.len; simp at this; exact Int64.toInt_inj.mp (by simpa using this)
  unfold internal_LruList.Back
  simp [h3]

/-- A key that is not in the map is in no pair. -/
theorem Inv.not_found {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) {k : K}
    (hk : c.items.get? k = none) : (view h ns).find? (·.1 = k) = none := by
  rw [List.find?_eq_none]
  intro p hp; simp only [view, List.mem_map] at hp; obtain ⟨x, hx, rfl⟩ := hp
  simp only [decide_eq_true_eq]
  intro hh
  have := (I.items k (some x)).mpr ⟨x, hx, hh, rfl⟩
  rw [hk] at this; exact absurd this (by simp)

/-- `Contains` tells if a pair has the key, and changes nothing. -/
theorem Contains_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) (k : K) :
    LRU.Contains (some c) k = Except.ok ((view h ns).find? (·.1 = k)).isSome := by
  unfold LRU.Contains
  cases hk : c.items.get? k with
  | none => rw [I.not_found hk]; simp [Ptr.get, GoMap.has, hk]; rfl
  | some x =>
    obtain ⟨e, xs, ys, rfl, rfl, rfl⟩ := I.find hk
    rw [find_view I.keys]; simp [Ptr.get, GoMap.has, hk]; rfl

/-- `Peek` gives the value, and changes nothing. -/
theorem Peek_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) (k : K) :
    LRU.Peek (some c) k h = Except.ok ((specGet k (view h ns)).1, h) := by
  unfold LRU.Peek
  cases hk : c.items.get? k with
  | none => simp [specGet, I.not_found hk, Ptr.get, GoMap.has, hk]
  | some x =>
    obtain ⟨e, xs, ys, rfl, rfl, rfl⟩ := I.find hk
    simp [specGet, find_view I.keys, Ptr.get, GoMap.has, GoMap.find, hk]

/-- `Remove` takes the pair of the key away, and tells if there was one. -/
theorem Remove_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) (k : K) :
    ∃ h' c' ns', LRU.Remove (some c) k h =
        Except.ok ((((view h ns).find? (·.1 = k)).isSome, some c'), h') ∧
      Inv h' c' l r ns' ∧ c'.size = c.size ∧ view h' ns' = (view h ns).filter (·.1 ≠ k) := by
  unfold LRU.Remove
  cases hk : c.items.get? k with
  | none =>
    refine ⟨h, c, ns, ?_, I, rfl, ?_⟩
    · rw [I.not_found hk]; simp [Ptr.get, GoMap.has, hk]
    · have := I.not_found hk
      rw [List.find?_eq_none] at this
      exact (List.filter_eq_self.mpr fun p hp => by simpa using this p hp).symm
  | some x =>
    obtain ⟨e, xs, ys, rfl, rfl, rfl⟩ := I.find hk
    obtain ⟨h', c', b1, b2, b3, b4⟩ := removeElement_ok I.weak
    refine ⟨h', c', _, ?_, b2, b3, ?_⟩
    · rw [find_view I.keys]; simp [Ptr.get, GoMap.has, GoMap.find, hk, b1]
    · rw [← view_others I.keys]; simp only [view, (b4 _).1, (b4 _).2]

/-- The oldest pair, and if there is one. -/
def oldest (ps : List (K × V)) : K × V × Bool :=
  match ps.getLast? with
  | some p => (p.1, p.2, true)
  | none => (default, default, false)

/-- `GetOldest` gives the last pair, and changes nothing. -/
theorem GetOldest_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) :
    LRU.GetOldest (some c) h = Except.ok (oldest (view h ns), h) := by
  unfold LRU.GetOldest
  rcases List.eq_nil_or_concat ns with rfl | ⟨xs, e, rfl⟩
  · simp [Ptr.get, I.list, back_nil I, oldest, view]
  · have := back_ok I.weak (by simp)
    simp at this
    simp [Ptr.get, I.list, this, oldest, view]

theorem removeOldest_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) :
    ∃ h' c' ns', LRU.removeOldest (some c) h = Except.ok (some c', h') ∧
      Inv h' c' l r ns' ∧ c'.size = c.size ∧ view h' ns' = (view h ns).dropLast := by
  unfold LRU.removeOldest
  rcases List.eq_nil_or_concat ns with rfl | ⟨xs, e, rfl⟩
  · exact ⟨h, c, [], by simp [Ptr.get, I.list, back_nil I], I, rfl, by simp [view]⟩
  · have hb := back_ok I.weak (by simp)
    obtain ⟨h', c', b1, b2, b3, b4⟩ := removeElement_ok (by simpa using I.weak : Inv' h c l r (xs ++ e :: []))
    simp at hb
    have hl := I.list
    refine ⟨h', c', xs, ?_, by simpa using b2, b3, ?_⟩
    · simp [Ptr.get, hl, hb, b1]
    · simp [view, (b4 _).1, (b4 _).2]

/-- `RemoveOldest` takes the last pair away, and gives it. -/
theorem RemoveOldest_ok {h : MemOf K V} {c : LRU K V} {l r ns} (I : Inv h c l r ns) :
    ∃ h' c' ns', LRU.RemoveOldest (some c) h =
        Except.ok (((oldest (view h ns)).1, (oldest (view h ns)).2.1, (oldest (view h ns)).2.2, some c'), h') ∧
      Inv h' c' l r ns' ∧ c'.size = c.size ∧ view h' ns' = (view h ns).dropLast := by
  unfold LRU.RemoveOldest
  rcases List.eq_nil_or_concat ns with rfl | ⟨xs, e, rfl⟩
  · exact ⟨h, c, [], by simp [Ptr.get, I.list, back_nil I, oldest, view], I, rfl, by simp [view]⟩
  · have hb := back_ok I.weak (by simp)
    obtain ⟨h', c', b1, b2, b3, b4⟩ := removeElement_ok (by simpa using I.weak : Inv' h c l r (xs ++ e :: []))
    simp at hb
    have hl := I.list
    refine ⟨h', c', xs, ?_, by simpa using b2, b3, ?_⟩
    · simp [Ptr.get, hl, hb, b1, oldest, view, (b4 _).1, (b4 _).2]
    · simp [view, (b4 _).1, (b4 _).2]

end simplelru
