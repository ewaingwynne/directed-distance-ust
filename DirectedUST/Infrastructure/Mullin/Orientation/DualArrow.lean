module

public import DirectedUST.Infrastructure.Mullin.Orientation.TimePairs
public import DirectedUST.Infrastructure.Mated.LevelSet

/-!
# Oriented darts and dual arrows (packet P71a, `tpair_iff_dualArrow`)

The arrows of the discrete mated map `t*_{0,n}` are the segments `a* → (a+1)*`, the arcs of `L`
(red) and the arcs of `R` (blue) (equations (7.4)-(7.6)).  This file relates them to the oriented
darts of the Mullin map through the time-pair dictionary `tpairSet_eq`:

* `exists_black_dart_iff`, `blackPairs_iff_blueArc`: a black dart with time pair `(a, b)` exists iff
  `(a, b)` is an arc of `R` (a blue dual arrow `a* → b*`);
* `exists_red_dart_iff`: a red/yellow dart with time pair `(c, d)` exists iff `d = c + 1 ≤ |xs|` and
  the step `d` is `e1` or `n1` (so, for `c ≥ 1`, its time pair is the green dual arrow `c* → d*`);
* `tpair_iff_dualArrow`: for `1 ≤ a`, `b ≤ |xs|`, a dart with time pair `(a, b)` exists iff
  `a* → b*` is a green arrow whose step `b` is `e1`/`n1`, or a blue arrow;
* `exists_red_dart_of_redArc`: an arc `(a, b)` of `L` carries the red dart with time pair
  `(b-1, b)`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST DirectedUST.Mated

theorem listWalkAt_succ_of_getElem? (xs : List Step) {i : ℕ} {y : Step} (h : xs[i]? = some y) :
    listWalkAt xs (i + 1) =
      ((listWalkAt xs i).1 + y.vec.1, (listWalkAt xs i).2 + y.vec.2) := by
  rw [listWalkAt_eq_foldl', listWalkAt_eq_foldl', List.take_add_one]
  simp [h]

theorem coordR_natCast (xs : List Step) (t : ℕ) : coordR xs (t : ℤ) = Rw xs t := by
  simp [coordR, Rw]

theorem coordL_natCast' (xs : List Step) (t : ℕ) : coordL xs (t : ℤ) = (listWalkAt xs t).1 := by
  simp [coordL]

/-- `R` jumps up at an `e2` step only. -/
theorem step_eq_e2_of_up {y : Step} (h : y.vec.2 = 1) : y = Step.e2 := by
  cases y <;> simp [Step.vec] at h ⊢

theorem step_eq_n2_of_down {y : Step} (h : y.vec.2 = -1) : y = Step.n2 := by
  cases y <;> simp [Step.vec] at h ⊢

theorem step_eq_n1_of_down {y : Step} (h : y.vec.1 = -1) : y = Step.n1 := by
  cases y <;> simp [Step.vec] at h ⊢

/-- The black pairs of the dictionary are the arcs of `R` (equation (7.6), blue). -/
theorem blackPairs_iff_blueArc (xs : List Step) {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ xs.length) :
    (a, b) ∈ blackPairs xs ↔ IsMeandricArc (coordR xs) a b := by
  have ea : ((a : ℤ) - 1) = ((a - 1 : ℕ) : ℤ) := by omega
  unfold IsMeandricArc
  constructor
  · rintro ⟨-, hlt, -, -, -, hR, hmin⟩
    refine ⟨by exact_mod_cast hlt, ?_, ?_⟩
    · rw [ea, coordR_natCast, coordR_natCast]; exact hR
    · intro k hk1 hk2
      have hk : k = ((k.toNat : ℕ) : ℤ) := by omega
      rw [hk, coordR_natCast, coordR_natCast]
      exact hmin k.toNat (by omega) (by omega)
  · rintro ⟨hlt, hR, hmin⟩
    have hlt' : a < b := by exact_mod_cast hlt
    rw [ea, coordR_natCast, coordR_natCast] at hR
    have hmin' : ∀ j, a ≤ j → j < b → Rw xs b < Rw xs j := fun j h1 h2 => by
      have := hmin j (by exact_mod_cast h1) (by omega)
      rwa [coordR_natCast, coordR_natCast] at this
    have hxa : xs[a - 1]? = some Step.e2 := by
      have hi : a - 1 < xs.length := by omega
      have h : xs[a - 1]? = some xs[a - 1] := List.getElem?_eq_getElem hi
      have hs := Rw_succ xs h
      have e : a - 1 + 1 = a := by omega
      rw [e] at hs
      have h2 := hmin' a le_rfl hlt'
      rw [h]
      congr 1
      apply step_eq_e2_of_up
      have := Rw_step_abs xs hi
      rw [e] at this
      cases hy : xs[a - 1] <;> simp [Step.vec, hy] at hs this ⊢ <;> omega
    have hxb : xs[b - 1]? = some Step.n2 := by
      have hi : b - 1 < xs.length := by omega
      have h : xs[b - 1]? = some xs[b - 1] := List.getElem?_eq_getElem hi
      have hs := Rw_succ xs h
      have e : b - 1 + 1 = b := by omega
      rw [e] at hs
      have h2 := hmin' (b - 1) (by omega) (by omega)
      rw [h]
      congr 1
      apply step_eq_n2_of_down
      have := Rw_step_abs xs hi
      rw [e] at this
      cases hy : xs[b - 1] <;> simp [Step.vec, hy] at hs this ⊢ <;> omega
    exact ⟨ha, hlt', hb, hxa, hxb, hR, hmin'⟩

theorem exists_black_dart_iff (xs : List Step) (a b : ℕ) :
    (∃ x ∈ orientation xs, isBlack x = true ∧ tpair xs x = (a, b)) ↔ (a, b) ∈ blackPairs xs := by
  constructor
  · rintro ⟨x, hx, hb, ht⟩
    have h := mem_dictSet_of_orientation hx
    rw [hb, ht] at h
    simp only [dictSet, Set.mem_union, Set.mem_ofPred_eq] at h
    rcases h with ⟨j, -, hj⟩ | ⟨p, hp, hq⟩
    · simp at hj
    · simp only [Prod.mk.injEq, true_and] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact hp
  · intro h
    have : (true, a, b) ∈ dictSet xs := by
      simp only [dictSet, Set.mem_union, Set.mem_ofPred_eq]
      exact Or.inr ⟨(a, b), h, rfl⟩
    rw [← tpairSet_eq] at this
    obtain ⟨x, hx, hq⟩ := this
    simp only [Prod.mk.injEq] at hq
    exact ⟨x, hx, hq.1.symm, hq.2.symm ▸ rfl⟩

theorem exists_red_dart_iff (xs : List Step) (c d : ℕ) :
    (∃ x ∈ orientation xs, isBlack x = false ∧ tpair xs x = (c, d)) ↔
      d = c + 1 ∧ d ≤ xs.length ∧ (xs[d - 1]? = some Step.e1 ∨ xs[d - 1]? = some Step.n1) := by
  constructor
  · rintro ⟨x, hx, hb, ht⟩
    have h := mem_dictSet_of_orientation hx
    rw [hb, ht] at h
    simp only [dictSet, Set.mem_union, Set.mem_ofPred_eq] at h
    rcases h with ⟨j, ⟨h1, h2, h3⟩, hj⟩ | ⟨p, -, hq⟩
    · simp only [Prod.mk.injEq, true_and] at hj
      obtain ⟨rfl, rfl⟩ := hj
      exact ⟨by omega, h2, h3⟩
    · simp at hq
  · rintro ⟨rfl, h2, h3⟩
    have : (false, c, c + 1) ∈ dictSet xs := by
      simp only [dictSet, Set.mem_union, Set.mem_ofPred_eq]
      exact Or.inl ⟨c + 1, ⟨by omega, h2, h3⟩, by simp⟩
    rw [← tpairSet_eq] at this
    obtain ⟨x, hx, hq⟩ := this
    simp only [Prod.mk.injEq] at hq
    exact ⟨x, hx, hq.1.symm, hq.2.symm ▸ rfl⟩

/-- **`tpair_iff_dualArrow`.**  For `1 ≤ a` and `b ≤ |xs|`, an oriented dart of `m_{|xs|}` with
time pair `(a, b)` exists iff the dual arrow `a* → b*` is a green arrow `b = a + 1` whose step `b`
is an `E`/`W` step (so that the dart is the red/yellow dart of the step `b`) or a blue arc of `R`
(the black dart of the matched `N`/`S` pair).  (For `a = 0` the red dart of step `1` has time pair
`(0, 1)`: `exists_red_dart_iff`.) -/
theorem tpair_iff_dualArrow (xs : List Step) {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ xs.length) :
    (∃ x ∈ orientation xs, tpair xs x = (a, b)) ↔
      (b = a + 1 ∧ (xs[b - 1]? = some Step.e1 ∨ xs[b - 1]? = some Step.n1)) ∨
        IsMeandricArc (coordR xs) a b := by
  constructor
  · rintro ⟨x, hx, ht⟩
    cases hbk : isBlack x
    · left
      obtain ⟨h1, -, h3⟩ := (exists_red_dart_iff xs a b).1 ⟨x, hx, hbk, ht⟩
      exact ⟨h1, h3⟩
    · right
      exact (blackPairs_iff_blueArc xs ha hb).1 ((exists_black_dart_iff xs a b).1 ⟨x, hx, hbk, ht⟩)
  · rintro (⟨h1, h3⟩ | h)
    · obtain ⟨x, hx, -, ht⟩ := (exists_red_dart_iff xs a b).2 ⟨h1, hb, h3⟩
      exact ⟨x, hx, ht⟩
    · obtain ⟨x, hx, -, ht⟩ :=
        (exists_black_dart_iff xs a b).2 ((blackPairs_iff_blueArc xs ha hb).2 h)
      exact ⟨x, hx, ht⟩

/-- An arc `(a, b)` of `L` (a red dual arrow) carries the red dart of the step `b`, an `n1` step:
its time pair is `(b - 1, b)`. -/
theorem exists_red_dart_of_redArc (xs : List Step) {a b : ℕ} (hb : b ≤ xs.length)
    (h : IsMeandricArc (coordL xs) a b) (ha : 1 ≤ a) :
    ∃ x ∈ orientation xs, isBlack x = false ∧ tpair xs x = (b - 1, b) := by
  obtain ⟨hlt, -, hmin⟩ := h
  have hlt' : a < b := by exact_mod_cast hlt
  have hi : b - 1 < xs.length := by omega
  have e : b - 1 + 1 = b := by omega
  have hx : xs[b - 1]? = some xs[b - 1] := List.getElem?_eq_getElem hi
  have hs := listWalkAt_succ_of_getElem? xs hx
  rw [e] at hs
  have h1 := hmin (b - 1 : ℕ) (by omega) (by omega)
  have hd : xs[b - 1] = Step.n1 := by
    apply step_eq_n1_of_down
    rw [coordL_natCast', coordL_natCast'] at h1
    rw [hs] at h1
    generalize xs[b - 1] = y at h1 ⊢
    cases y <;> simp [Step.vec] at h1 ⊢
  refine (exists_red_dart_iff xs (b - 1) b).2 ⟨e.symm, hb, Or.inr ?_⟩
  rw [hx, hd]

end DirectedUST.Mullin
