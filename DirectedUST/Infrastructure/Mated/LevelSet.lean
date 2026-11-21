module

public import DirectedUST.Infrastructure.Mated.Stretch
public import DirectedUST.Frozen.MatedMeandric.IsMeandricArc
public import DirectedUST.Frozen.MatedMeandric.MatedCond
public import DirectedUST.Frozen.Walk.ListWalkAt
public import DirectedUST.Frozen.Probability.SignWalk

/-!
# Level-set lemmas (packet MT2)

Steps (1)-(3) of the proof of Proposition 7.2 are instances of one *integer level-set lemma*
(`SEC7-design.md` §2.2): if `S : ℤ → ℤ` has increments of absolute value at most `1` (also lazy
steps), then two vertices `a ≤ b` of `IMS` with `min (S (a-1), S a) ≤ m` and `min (S (b-1), S b) ≤ m`
are joined by a directed path (segments and arcs of `S`) with one arrow for each consecutive pair in
`V = {k ∈ [a,b] : min (S (k-1), S k) ≤ m}`: `sdpE a b ≤ |V| - 1` (`sdpE_open_le_levelSet`,
`sdpE_open_le_levelSet'` for the second walk).  Its Brownian twin (`sdpE_crt_le_levelSet`, step (4))
uses the cell infima `cellInf B k = inf_{[k-1,k]} B`.

* `coordL`, `coordR`: the two (lazy) coordinate walks of a list of steps, on `ℤ`.
* `coordL_step`, `coordR_step`, `signWalk_step`: the increments are at most `1` in absolute value.
-/

@[expose] public section

namespace DirectedUST.Mated

open Quiver DirectedDistances
open scoped ENNReal

/-! ### The coordinate walks and their increments -/

/-- The first coordinate walk of the list of steps `xs`, as a function on `ℤ` (`0` for `k ≤ 0`,
constant for `k ≥ |xs|`; the steps `e2, n2` are lazy for it). -/
def coordL (xs : List Step) (k : ℤ) : ℤ := (listWalkAt xs k.toNat).1

/-- The second coordinate walk of the list of steps `xs`, as a function on `ℤ`. -/
def coordR (xs : List Step) (k : ℤ) : ℤ := (listWalkAt xs k.toNat).2

theorem listWalkAt_eq_foldl' (xs : List Step) (j : ℕ) :
    listWalkAt xs j = (xs.take j).foldl (fun p x => (p.1 + x.vec.1, p.2 + x.vec.2)) (0, 0) := by
  unfold listWalkAt walkPos
  simp [List.getLastD_eq_getLast?, List.getLast?_scanl]

theorem listWalkAt_succ_cases (xs : List Step) (j : ℕ) :
    listWalkAt xs (j + 1) = listWalkAt xs j ∨ ∃ x : Step,
      listWalkAt xs (j + 1) = ((listWalkAt xs j).1 + x.vec.1, (listWalkAt xs j).2 + x.vec.2) := by
  rw [listWalkAt_eq_foldl', listWalkAt_eq_foldl', List.take_add_one]
  cases hx : xs[j]? with
  | none => left; simp
  | some x => right; exact ⟨x, by simp⟩

theorem coordL_step (xs : List Step) (k : ℤ) : |coordL xs (k + 1) - coordL xs k| ≤ 1 := by
  unfold coordL
  by_cases hk : 0 ≤ k
  · have h1 : (k + 1).toNat = k.toNat + 1 := by omega
    rw [h1]
    rcases listWalkAt_succ_cases xs k.toNat with h | ⟨x, h⟩
    · rw [h]; simp
    · rw [h]
      cases x <;> simp [Step.vec]
  · have h1 : (k + 1).toNat = k.toNat := by omega
    rw [h1]; simp

theorem coordR_step (xs : List Step) (k : ℤ) : |coordR xs (k + 1) - coordR xs k| ≤ 1 := by
  unfold coordR
  by_cases hk : 0 ≤ k
  · have h1 : (k + 1).toNat = k.toNat + 1 := by omega
    rw [h1]
    rcases listWalkAt_succ_cases xs k.toNat with h | ⟨x, h⟩
    · rw [h]; simp
    · rw [h]
      cases x <;> simp [Step.vec]
  · have h1 : (k + 1).toNat = k.toNat := by omega
    rw [h1]; simp

theorem signWalk_step {n : ℕ} (ε : Fin n → Bool) (k : ℤ) :
    |signWalk ε (k + 1) - signWalk ε k| ≤ 1 := by
  unfold signWalk
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  by_cases h : ∃ j : Fin n, (j.val : ℤ) = k
  · obtain ⟨j0, hj0⟩ := h
    rw [Finset.sum_eq_single j0]
    · have e1 : ((j0.val : ℤ) < k + 1) := by omega
      have e2 : ¬ ((j0.val : ℤ) < k) := by omega
      simp only [e1, e2, ite_true, ite_false]
      split_ifs <;> simp
    · intro j _ hj
      have : (j.val : ℤ) ≠ k := fun hh => hj (Fin.ext (by omega))
      by_cases c1 : (j.val : ℤ) < k
      · simp [c1, show (j.val : ℤ) < k + 1 by omega]
      · have : ¬ ((j.val : ℤ) < k + 1) := by omega
        simp [c1, this]
    · simp
  · push Not at h
    rw [Finset.sum_eq_zero]
    · simp
    · intro j _
      have := h j
      by_cases c1 : (j.val : ℤ) < k
      · simp [c1, show (j.val : ℤ) < k + 1 by omega]
      · have : ¬ ((j.val : ℤ) < k + 1) := by omega
        simp [c1, this]


/-! ### The generic chain bound -/

/-- Chain bound: if `mk : ℤ → V` and `P` are such that consecutive points `k₁ < k₂` of `P` in
`[a₀, b]` (with no point of `P` strictly between) are joined by an arrow, then `sdpE (mk a) (mk b)`
is at most the number of points of `P` in `[a, b]` minus one, for `a₀ ≤ a ≤ b`, `P a`, `P b`. -/
theorem sdpE_le_card_of_consec {V : Type*} [Quiver V] (mk : ℤ → V) (P : ℤ → Prop)
    [DecidablePred P] (a₀ b : ℤ) (hPb : P b)
    (hadj : ∀ k₁ k₂ : ℤ, a₀ ≤ k₁ → k₁ < k₂ → k₂ ≤ b → P k₁ → P k₂ →
      (∀ k, k₁ < k → k < k₂ → ¬ P k) → Nonempty (mk k₁ ⟶ mk k₂)) :
    ∀ a : ℤ, a₀ ≤ a → a ≤ b → P a →
      sdpE (mk a) (mk b) ≤ ((((Finset.Icc a b).filter P).card - 1 : ℕ) : ℝ≥0∞) := by
  have key : ∀ d : ℕ, ∀ a : ℤ, (b - a).toNat = d → a₀ ≤ a → a ≤ b → P a →
      sdpE (mk a) (mk b) ≤ ((((Finset.Icc a b).filter P).card - 1 : ℕ) : ℝ≥0∞) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a hd ha0 hab hPa
      rcases hab.eq_or_lt with rfl | hlt
      · simp [sdpE_self]
      · set S' : Finset ℤ := (Finset.Ioc a b).filter P with hS'
        have hne : S'.Nonempty := ⟨b, by simp [hS', hlt, hPb]⟩
        set k₂ := S'.min' hne with hk₂
        have hmem : k₂ ∈ S' := Finset.min'_mem _ _
        have hmem' : a < k₂ ∧ k₂ ≤ b ∧ P k₂ := by
          simp only [hS', Finset.mem_filter, Finset.mem_Ioc] at hmem
          exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩
        have hbtw : ∀ k, a < k → k < k₂ → ¬ P k := by
          intro k h1 h2 hk
          have : k ∈ S' := by
            simp only [hS', Finset.mem_filter, Finset.mem_Ioc]
            exact ⟨⟨h1, by omega⟩, hk⟩
          have := Finset.min'_le S' k this
          omega
        have h1 : sdpE (mk a) (mk k₂) ≤ 1 := by
          obtain ⟨e⟩ := hadj a k₂ ha0 hmem'.1 hmem'.2.1 hPa hmem'.2.2 hbtw
          exact sdpE_le_one_of_hom e
        have h2 := ih (b - k₂).toNat (by omega) k₂ rfl (by omega) hmem'.2.1 hmem'.2.2
        have hcard : ((Finset.Icc a b).filter P) = insert a ((Finset.Icc k₂ b).filter P) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
          constructor
          · rintro ⟨⟨h3, h4⟩, h5⟩
            by_cases hka : k = a
            · exact Or.inl hka
            · right
              have hk : k ∈ S' := by
                simp only [hS', Finset.mem_filter, Finset.mem_Ioc]
                exact ⟨⟨by omega, h4⟩, h5⟩
              exact ⟨⟨Finset.min'_le S' k hk, h4⟩, h5⟩
          · rintro (rfl | ⟨⟨h3, h4⟩, h5⟩)
            · exact ⟨⟨le_rfl, hab⟩, hPa⟩
            · exact ⟨⟨by omega, h4⟩, h5⟩
        have hnot : a ∉ (Finset.Icc k₂ b).filter P := by
          simp only [Finset.mem_filter, Finset.mem_Icc]
          omega
        have hpos : 1 ≤ ((Finset.Icc k₂ b).filter P).card :=
          Finset.card_pos.mpr ⟨k₂, by simp [hmem'.2.1, hmem'.2.2]⟩
        rw [hcard, Finset.card_insert_of_notMem hnot]
        calc sdpE (mk a) (mk b) ≤ sdpE (mk a) (mk k₂) + sdpE (mk k₂) (mk b) :=
              sdpE_triangle _ _ _
          _ ≤ 1 + ((((Finset.Icc k₂ b).filter P).card - 1 : ℕ) : ℝ≥0∞) := add_le_add h1 h2
          _ = ((((Finset.Icc k₂ b).filter P).card + 1 - 1 : ℕ) : ℝ≥0∞) := by
            rw [← Nat.cast_one, ← Nat.cast_add]
            congr 1
            omega
  intro a ha0 hab hPa
  exact key _ a rfl ha0 hab hPa

theorem sdpE_le_card_sub_one_of_consec {V : Type*} [Quiver V] (mk : ℤ → V) (P : ℤ → Prop)
    [DecidablePred P] (a b : ℤ) (hab : a ≤ b) (hPa : P a) (hPb : P b)
    (hadj : ∀ k₁ k₂ : ℤ, a ≤ k₁ → k₁ < k₂ → k₂ ≤ b → P k₁ → P k₂ →
      (∀ k, k₁ < k → k < k₂ → ¬ P k) → Nonempty (mk k₁ ⟶ mk k₂)) :
    sdpE (mk a) (mk b) ≤ (((Finset.Icc a b).filter P).card : ℝ≥0∞) - 1 := by
  have h := sdpE_le_card_of_consec mk P a b hPb hadj a le_rfl hab hPa
  have hpos : 1 ≤ ((Finset.Icc a b).filter P).card :=
    Finset.card_pos.mpr ⟨a, by simp [hab, hPa]⟩
  rwa [ENNReal.natCast_sub, Nat.cast_one] at h


/-! ### The integer level-set lemma -/

theorem open_hom_seg {SL SR : ℤ → ℤ} {lo hi : ℤ} (x y : OpenMeandricVertex SL SR lo hi)
    (h : y.val = x.val + 1) : Nonempty (x ⟶ y) :=
  ⟨⟨0, by omega, fun _ => h, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩

theorem open_hom_arc1 {SL SR : ℤ → ℤ} {lo hi : ℤ} (x y : OpenMeandricVertex SL SR lo hi)
    (h : IsMeandricArc SL x.val y.val) : Nonempty (x ⟶ y) :=
  ⟨⟨1, h.1, fun h => absurd h (by decide), fun _ => h, fun h => absurd h (by decide)⟩⟩

theorem open_hom_arc2 {SL SR : ℤ → ℤ} {lo hi : ℤ} (x y : OpenMeandricVertex SL SR lo hi)
    (h : IsMeandricArc SR x.val y.val) : Nonempty (x ⟶ y) :=
  ⟨⟨2, h.1, fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h⟩⟩

/-- Consecutive points `k₁ < k₂` of the level set `{k : min (S (k-1), S k) ≤ m}` are either adjacent
(a segment) or the endpoints of an arc of `S` (the "lattice remark": valid for lazy steps). -/
theorem isMeandricArc_of_levelSet (S : ℤ → ℤ) (hstep : ∀ k, |S (k + 1) - S k| ≤ 1) (m : ℤ)
    {k₁ k₂ : ℤ} (hlt : k₁ + 1 < k₂) (h1 : min (S (k₁ - 1)) (S k₁) ≤ m)
    (h2 : min (S (k₂ - 1)) (S k₂) ≤ m) (hbtw : ∀ k, k₁ < k → k < k₂ → ¬ min (S (k - 1)) (S k) ≤ m) :
    IsMeandricArc S k₁ k₂ := by
  have hgt : ∀ j, k₁ ≤ j → j ≤ k₂ - 1 → m < S j := by
    intro j hj1 hj2
    by_cases hj : j = k₁
    · subst hj
      have := hbtw (j + 1) (by omega) (by omega)
      have e : j + 1 - 1 = j := by omega
      rw [e] at this
      simp only [not_le, lt_min_iff] at this
      exact this.1
    · have := hbtw j (by omega) (by omega)
      simp only [not_le, lt_min_iff] at this
      exact this.2
  have a1 := hgt k₁ le_rfl (by omega)
  have a2 := hgt (k₂ - 1) (by omega) le_rfl
  have s1 := abs_le.mp (hstep (k₁ - 1))
  have s2 := abs_le.mp (hstep (k₂ - 1))
  have e1 : k₁ - 1 + 1 = k₁ := by omega
  have e2 : k₂ - 1 + 1 = k₂ := by omega
  rw [e1] at s1
  rw [e2] at s2
  have b1 : S (k₁ - 1) ≤ m := by
    rcases min_le_iff.mp h1 with h | h
    · exact h
    · omega
  have b2 : S k₂ ≤ m := by
    rcases min_le_iff.mp h2 with h | h
    · omega
    · exact h
  refine ⟨by omega, by omega, fun k hk1 hk2 => ?_⟩
  have := hgt k hk1 hk2
  omega

/-- Integer level-set lemma (steps (1), (2), (3) of Proposition 7.2): the distance in `IMS` between
`a ≤ b` is at most the number of `k ∈ [a, b]` with `min (S (k-1), S k) ≤ m` minus one, whenever `a`
and `b` themselves satisfy this.  The arcs used are the arcs of `S` (given by `harc`). -/
theorem sdpE_open_le_levelSet_of_arc {SL SR : ℤ → ℤ} {lo hi : ℤ} (S : ℤ → ℤ)
    (hstep : ∀ k, |S (k + 1) - S k| ≤ 1)
    (harc : ∀ x y : OpenMeandricVertex SL SR lo hi, IsMeandricArc S x.val y.val → Nonempty (x ⟶ y))
    (a b : OpenMeandricVertex SL SR lo hi) (hab : a.val ≤ b.val) (m : ℤ)
    (ha : min (S (a.val - 1)) (S a.val) ≤ m) (hb : min (S (b.val - 1)) (S b.val) ≤ m) :
    sdpE a b ≤ (((Finset.Icc a.val b.val).filter fun k => min (S (k - 1)) (S k) ≤ m).card : ℝ≥0∞) - 1 := by
  classical
  let mk : ℤ → OpenMeandricVertex SL SR lo hi := fun k =>
    if h : lo < k ∧ k ≤ hi then ⟨k, h.1, h.2⟩ else a
  have hmk : ∀ k, a.val ≤ k → k ≤ b.val → (mk k).val = k := by
    intro k h1 h2
    have : lo < k ∧ k ≤ hi := ⟨lt_of_lt_of_le a.lo_lt h1, h2.trans b.le_hi⟩
    simp [mk, this]
  have hma : mk a.val = a := by
    have : lo < a.val ∧ a.val ≤ hi := ⟨a.lo_lt, a.le_hi⟩
    simp [mk, this]
  have hmb : mk b.val = b := by
    have : lo < b.val ∧ b.val ≤ hi := ⟨lt_of_lt_of_le a.lo_lt hab, b.le_hi⟩
    simp [mk, this]
  have := sdpE_le_card_sub_one_of_consec mk (fun k => min (S (k - 1)) (S k) ≤ m) a.val b.val hab
    ha hb (fun k₁ k₂ h1 h2 h3 p1 p2 hbtw => by
      have v1 := hmk k₁ h1 (by omega)
      have v2 := hmk k₂ (by omega) h3
      by_cases hs : k₂ = k₁ + 1
      · exact open_hom_seg _ _ (by rw [v1, v2, hs])
      · apply harc
        rw [v1, v2]
        exact isMeandricArc_of_levelSet S hstep m (by omega) p1 p2 hbtw)
  rwa [hma, hmb] at this

/-- Integer level-set lemma for the arcs of the first walk `SL`. -/
theorem sdpE_open_le_levelSet {SL SR : ℤ → ℤ} {lo hi : ℤ}
    (hstep : ∀ k, |SL (k + 1) - SL k| ≤ 1)
    (a b : OpenMeandricVertex SL SR lo hi) (hab : a.val ≤ b.val) (m : ℤ)
    (ha : min (SL (a.val - 1)) (SL a.val) ≤ m) (hb : min (SL (b.val - 1)) (SL b.val) ≤ m) :
    sdpE a b ≤
      (((Finset.Icc a.val b.val).filter fun k => min (SL (k - 1)) (SL k) ≤ m).card : ℝ≥0∞) - 1 :=
  sdpE_open_le_levelSet_of_arc SL hstep (fun x y h => open_hom_arc1 x y h) a b hab m ha hb

/-- Integer level-set lemma for the arcs of the second walk `SR` (primed copy). -/
theorem sdpE_open_le_levelSet' {SL SR : ℤ → ℤ} {lo hi : ℤ}
    (hstep : ∀ k, |SR (k + 1) - SR k| ≤ 1)
    (a b : OpenMeandricVertex SL SR lo hi) (hab : a.val ≤ b.val) (m : ℤ)
    (ha : min (SR (a.val - 1)) (SR a.val) ≤ m) (hb : min (SR (b.val - 1)) (SR b.val) ≤ m) :
    sdpE a b ≤
      (((Finset.Icc a.val b.val).filter fun k => min (SR (k - 1)) (SR k) ≤ m).card : ℝ≥0∞) - 1 :=
  sdpE_open_le_levelSet_of_arc SR hstep (fun x y h => open_hom_arc2 x y h) a b hab m ha hb


/-! ### The Brownian twin -/

/-- The infimum of `B` over the unit cell `[k-1, k]`. -/
noncomputable def cellInf (B : ℝ → ℝ) (k : ℤ) : ℝ := sInf (B '' Set.Icc ((k : ℝ) - 1) k)

theorem cellInf_le {B : ℝ → ℝ} (hB : ∀ k : ℤ, BddBelow (B '' Set.Icc ((k : ℝ) - 1) k)) {k : ℤ}
    {t : ℝ} (h1 : (k : ℝ) - 1 ≤ t) (h2 : t ≤ k) : cellInf B k ≤ B t :=
  csInf_le (hB k) ⟨t, ⟨h1, h2⟩, rfl⟩

/-- Consecutive points of the level set `{k : cellInf B k ≤ h}` satisfy the edge condition (1.11). -/
theorem matedCond_of_levelSet {B : ℝ → ℝ} (hB : ∀ k : ℤ, BddBelow (B '' Set.Icc ((k : ℝ) - 1) k))
    (h : ℝ) {k₁ k₂ : ℤ} (hlt : k₁ < k₂) (h1 : cellInf B k₁ ≤ h) (h2 : cellInf B k₂ ≤ h)
    (hbtw : ∀ k, k₁ < k → k < k₂ → h < cellInf B k) : matedCond B k₁ k₂ := by
  unfold matedCond
  change max (cellInf B k₁) (cellInf B k₂) ≤ sInf (B '' Set.Icc (k₁ : ℝ) ((k₂ : ℝ) - 1))
  apply le_csInf
  · exact ⟨B k₁, k₁, ⟨le_rfl, by have : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast hlt
                                 linarith⟩, rfl⟩
  · rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    by_cases hk : k₂ = k₁ + 1
    · subst hk
      have : t = k₁ := by
        push_cast at ht2
        linarith
      subst this
      refine max_le (cellInf_le hB (by linarith) le_rfl) (cellInf_le hB ?_ ?_)
      · push_cast; linarith
      · push_cast; linarith
    · set k : ℤ := max (⌈t⌉) (k₁ + 1) with hkdef
      have hk1 : k₁ < k := by omega
      have hk2 : k < k₂ := by
        have h3 : ⌈t⌉ ≤ k₂ - 1 := by
          apply Int.ceil_le.mpr
          push_cast; exact ht2
        omega
      have hc : cellInf B k ≤ B t := by
        apply cellInf_le hB
        · rcases le_total ⌈t⌉ (k₁ + 1) with h4 | h4
          · have : k = k₁ + 1 := max_eq_right h4
            rw [this]; push_cast; linarith
          · have : k = ⌈t⌉ := max_eq_left h4
            rw [this]
            have := Int.ceil_lt_add_one t
            linarith
        · have : (⌈t⌉ : ℝ) ≤ k := by exact_mod_cast le_max_left _ _
          linarith [Int.le_ceil t]
      have := hbtw k hk1 hk2
      exact max_le (by linarith) (by linarith)

theorem crt_hom_cond {L R : ℝ → ℝ} {lo hi : ℤ} (x y : MatedCRTVertex L R lo hi)
    (hlt : x.val < y.val) (h : matedCond L x.val y.val) : Nonempty (x ⟶ y) :=
  ⟨⟨0, hlt, fun _ => h, fun h => absurd h (by decide)⟩⟩

theorem crt_hom_cond' {L R : ℝ → ℝ} {lo hi : ℤ} (x y : MatedCRTVertex L R lo hi)
    (hlt : x.val < y.val) (h : matedCond R x.val y.val) : Nonempty (x ⟶ y) :=
  ⟨⟨1, hlt, fun h => absurd h (by decide), fun _ => h⟩⟩

/-- Brownian twin of the level-set lemma (step (4) of Proposition 7.2). -/
theorem sdpE_crt_le_levelSet_of_cond {L R : ℝ → ℝ} {lo hi : ℤ} (B : ℝ → ℝ)
    (hB : ∀ k : ℤ, BddBelow (B '' Set.Icc ((k : ℝ) - 1) k))
    (hcond : ∀ x y : MatedCRTVertex L R lo hi, x.val < y.val → matedCond B x.val y.val →
      Nonempty (x ⟶ y))
    (a b : MatedCRTVertex L R lo hi) (hab : a.val ≤ b.val) (h : ℝ)
    (ha : cellInf B a.val ≤ h) (hb : cellInf B b.val ≤ h) :
    sdpE a b ≤ (((Finset.Icc a.val b.val).filter fun k => cellInf B k ≤ h).card : ℝ≥0∞) - 1 := by
  classical
  let mk : ℤ → MatedCRTVertex L R lo hi := fun k =>
    if h : lo < k ∧ k ≤ hi then ⟨k, h.1, h.2⟩ else a
  have hmk : ∀ k, a.val ≤ k → k ≤ b.val → (mk k).val = k := by
    intro k h1 h2
    have : lo < k ∧ k ≤ hi := ⟨lt_of_lt_of_le a.lo_lt h1, h2.trans b.le_hi⟩
    simp [mk, this]
  have hma : mk a.val = a := by
    have : lo < a.val ∧ a.val ≤ hi := ⟨a.lo_lt, a.le_hi⟩
    simp [mk, this]
  have hmb : mk b.val = b := by
    have : lo < b.val ∧ b.val ≤ hi := ⟨lt_of_lt_of_le a.lo_lt hab, b.le_hi⟩
    simp [mk, this]
  have := sdpE_le_card_sub_one_of_consec mk (fun k => cellInf B k ≤ h) a.val b.val hab
    ha hb (fun k₁ k₂ h1 h2 h3 p1 p2 hbtw => by
      have v1 := hmk k₁ h1 (by omega)
      have v2 := hmk k₂ (by omega) h3
      apply hcond
      · rw [v1, v2]; exact h2
      · rw [v1, v2]
        exact matedCond_of_levelSet hB h h2 p1 p2 (fun k hk1 hk2 => not_le.mp (hbtw k hk1 hk2)))
  rwa [hma, hmb] at this

/-- Brownian twin of the level-set lemma for the first coordinate `L`. -/
theorem sdpE_crt_le_levelSet {L R : ℝ → ℝ} {lo hi : ℤ}
    (hL : ∀ k : ℤ, BddBelow (L '' Set.Icc ((k : ℝ) - 1) k))
    (a b : MatedCRTVertex L R lo hi) (hab : a.val ≤ b.val) (h : ℝ)
    (ha : cellInf L a.val ≤ h) (hb : cellInf L b.val ≤ h) :
    sdpE a b ≤ (((Finset.Icc a.val b.val).filter fun k => cellInf L k ≤ h).card : ℝ≥0∞) - 1 :=
  sdpE_crt_le_levelSet_of_cond L hL (fun x y hlt hc => crt_hom_cond x y hlt hc) a b hab h ha hb

/-- Brownian twin of the level-set lemma for the second coordinate `R` (primed copy). -/
theorem sdpE_crt_le_levelSet' {L R : ℝ → ℝ} {lo hi : ℤ}
    (hR : ∀ k : ℤ, BddBelow (R '' Set.Icc ((k : ℝ) - 1) k))
    (a b : MatedCRTVertex L R lo hi) (hab : a.val ≤ b.val) (h : ℝ)
    (ha : cellInf R a.val ≤ h) (hb : cellInf R b.val ≤ h) :
    sdpE a b ≤ (((Finset.Icc a.val b.val).filter fun k => cellInf R k ≤ h).card : ℝ≥0∞) - 1 :=
  sdpE_crt_le_levelSet_of_cond R hR (fun x y hlt hc => crt_hom_cond' x y hlt hc) a b hab h ha hb

end DirectedUST.Mated
