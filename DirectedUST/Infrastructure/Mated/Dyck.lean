module

public import DirectedUST.Frozen.MatedMeandric.ArcDiagram
public import DirectedUST.Frozen.MatedMeandric.IsMeandricArc
public import DirectedUST.Frozen.MatedMeandric.MeandricSystem
public import DirectedUST.Infrastructure.Walk.DyckSign

/-!
# Dyck sign vectors and arc diagrams (MT4)
-/

@[expose] public section

namespace DirectedUST.Mated

open DirectedUST Finset

variable {n : ℕ}

/-- The walk of `ε` at a natural time. -/
def Wk (ε : Fin (2 * n) → Bool) (a : ℕ) : ℤ := signWalk ε (a : ℤ)

/-- The arc relation (7.7) on natural indices: `i < j` are joined (0-indexed; the paper's `(i+1, j+1)`). -/
def ArcRel (ε : Fin (2 * n) → Bool) (i j : ℕ) : Prop :=
  i < j ∧ Wk ε i = Wk ε (j + 1) ∧ ∀ k, i + 1 ≤ k → k ≤ j → Wk ε (j + 1) < Wk ε k

theorem isMeandricArc_iff (ε : Fin (2 * n) → Bool) (i j : ℕ) :
    IsMeandricArc (signWalk ε) ((i : ℤ) + 1) ((j : ℤ) + 1) ↔ ArcRel ε i j := by
  unfold IsMeandricArc ArcRel Wk
  simp only [add_sub_cancel_right]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, h2, fun k hk1 hk2 => ?_⟩
    have := h3 k (by omega) (by omega)
    simpa using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, by exact_mod_cast h2, fun k hk1 hk2 => ?_⟩
    obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k)
    exact h3 k' (by omega) (by omega)

theorem Wk_zero (ε : Fin (2 * n) → Bool) : Wk ε 0 = 0 := by
  simp [Wk, signWalk_nonpos]

theorem Wk_succ (ε : Fin (2 * n) → Bool) (a : ℕ) : Wk ε (a + 1) = Wk ε a + signStep ε a := by
  unfold Wk
  have := signWalk_succ ε a
  push_cast
  exact this

theorem signStep_eq (ε : Fin (2 * n) → Bool) {a : ℕ} (h : a < 2 * n) :
    signStep ε a = if ε ⟨a, h⟩ then 1 else -1 := by
  simp [signStep, h]

theorem signStep_cases (ε : Fin (2 * n) → Bool) (a : ℕ) :
    signStep ε a = 1 ∨ signStep ε a = -1 ∨ signStep ε a = 0 := by
  by_cases h : a < 2 * n
  · rw [signStep_eq ε h]
    cases ε ⟨a, h⟩ <;> simp
  · right; right; exact signStep_of_ge ε (not_lt.mp h)

theorem lt_of_signStep_ne_zero (ε : Fin (2 * n) → Bool) {a : ℕ} (h : signStep ε a ≠ 0) :
    a < 2 * n := by
  by_contra h'
  exact h (signStep_of_ge ε (not_lt.mp h'))

theorem arcRel_signStep {ε : Fin (2 * n) → Bool} {i j : ℕ} (h : ArcRel ε i j) :
    signStep ε i = 1 ∧ signStep ε j = -1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := h3 (i + 1) le_rfl (by omega)
  have e2 := h3 j (by omega) le_rfl
  have s1 := Wk_succ ε i
  have s2 := Wk_succ ε j
  rcases signStep_cases ε i with a | a | a <;> rcases signStep_cases ε j with b | b | b <;>
    first | exact ⟨a, b⟩ | (exfalso; omega)

theorem arcRel_right_unique {ε : Fin (2 * n) → Bool} {i j j' : ℕ} (h : ArcRel ε i j)
    (h' : ArcRel ε i j') : j = j' := by
  by_contra hne
  have := h.1
  have := h'.1
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := h'.2.2 (j + 1) (by omega) (by omega)
    have h1 := h.2.1
    have h2 := h'.2.1
    omega
  · have := h.2.2 (j' + 1) (by omega) (by omega)
    have h1 := h.2.1
    have h2 := h'.2.1
    omega

theorem arcRel_left_unique {ε : Fin (2 * n) → Bool} {i i' j : ℕ} (h : ArcRel ε i j)
    (h' : ArcRel ε i' j) : i = i' := by
  by_contra hne
  have := h.1
  have := h'.1
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := h.2.2 i' (by omega) (by have := h'.1; omega)
    have h2 := h'.2.1
    omega
  · have := h'.2.2 i (by omega) (by have := h.1; omega)
    have h2 := h.2.1
    omega

section Dyck

variable {ε : Fin (2 * n) → Bool}

theorem Wk_nonneg (hD : IsDyckSign ε) (a : ℕ) : 0 ≤ Wk ε a := hD.1 a

theorem Wk_of_ge (hD : IsDyckSign ε) {a : ℕ} (ha : 2 * n ≤ a) : Wk ε a = 0 := by
  induction a, ha using Nat.le_induction with
  | base => have := hD.2; unfold Wk; exact_mod_cast this
  | succ a ha ih => rw [Wk_succ, ih, signStep_of_ge ε ha]; rfl

/-- An up-step has a matching down-step. -/
theorem exists_arcRel_of_up (hD : IsDyckSign ε) {i : ℕ} (hi : signStep ε i = 1) :
    ∃ j, ArcRel ε i j := by
  have hi2 : i < 2 * n := lt_of_signStep_ne_zero ε (by omega)
  have hP : ∃ m, i + 1 ≤ m ∧ Wk ε m ≤ Wk ε i := ⟨2 * n, by omega, by rw [Wk_of_ge hD le_rfl]; exact Wk_nonneg hD i⟩
  classical
  let m := Nat.find hP
  have hm : i + 1 ≤ m ∧ Wk ε m ≤ Wk ε i := Nat.find_spec hP
  have hmin : ∀ k, k < m → ¬ (i + 1 ≤ k ∧ Wk ε k ≤ Wk ε i) := fun k hk => Nat.find_min hP hk
  have hs1 := Wk_succ ε i
  have hm2 : i + 2 ≤ m := by
    by_contra hc
    have : m = i + 1 := by omega
    rw [this] at hm
    omega
  have hmm : m - 1 + 1 = m := by omega
  have hgt : ∀ k, i + 1 ≤ k → k < m → Wk ε i < Wk ε k := by
    intro k hk1 hk2
    by_contra hc
    exact hmin k hk2 ⟨hk1, not_lt.mp hc⟩
  have e3 := hgt (m - 1) (by omega) (by omega)
  have e4 := Wk_succ ε (m - 1)
  have e5 := signStep_cases ε (m - 1)
  rw [hmm] at e4
  refine ⟨m - 1, by omega, ?_, ?_⟩
  · rw [hmm]; omega
  · intro k hk1 hk2
    rw [hmm]
    have := hgt k hk1 (by omega)
    omega

/-- A down-step has a matching up-step. -/
theorem exists_arcRel_of_down (hD : IsDyckSign ε) {j : ℕ} (hj : signStep ε j = -1) :
    ∃ i, ArcRel ε i j := by
  have hj2 : j < 2 * n := lt_of_signStep_ne_zero ε (by omega)
  have hs := Wk_succ ε j
  have hnn := Wk_nonneg hD (j + 1)
  classical
  let T : Finset ℕ := (range (j + 1)).filter fun m => Wk ε m ≤ Wk ε (j + 1)
  have hT : T.Nonempty := ⟨0, by simp [T, Wk_zero]; exact hnn⟩
  let t := T.max' hT
  have ht : t ∈ T := T.max'_mem hT
  have ht' : t < j + 1 ∧ Wk ε t ≤ Wk ε (j + 1) := by simpa [T] using ht
  have hmax : ∀ k, t < k → k ≤ j → Wk ε (j + 1) < Wk ε k := by
    intro k hk1 hk2
    by_contra hc
    have : k ∈ T := by simp [T]; omega
    have := T.le_max' k this
    omega
  have htj : t < j := by
    by_contra hc
    have : t = j := by omega
    rw [this] at ht'
    omega
  refine ⟨t, htj, ?_, fun k hk1 hk2 => hmax k (by omega) hk2⟩
  have e1 := hmax (t + 1) (by omega) (by omega)
  have e2 := Wk_succ ε t
  have e3 := signStep_cases ε t
  omega

theorem exists_unique_partner (hD : IsDyckSign ε) (x : Fin (2 * n)) :
    ∃! y : Fin (2 * n), ArcRel ε x y ∨ ArcRel ε y x := by
  rcases signStep_cases ε x with h | h | h
  · obtain ⟨j, hj⟩ := exists_arcRel_of_up hD h
    have hjlt : j < 2 * n := lt_of_signStep_ne_zero ε (by have := (arcRel_signStep hj).2; omega)
    refine ⟨⟨j, hjlt⟩, Or.inl hj, fun y hy => ?_⟩
    rcases hy with hy | hy
    · exact Fin.ext (arcRel_right_unique hy hj)
    · have := (arcRel_signStep hy).2; omega
  · obtain ⟨i, hi⟩ := exists_arcRel_of_down hD h
    have hilt : i < 2 * n := lt_of_signStep_ne_zero ε (by have := (arcRel_signStep hi).1; omega)
    refine ⟨⟨i, hilt⟩, Or.inr hi, fun y hy => ?_⟩
    rcases hy with hy | hy
    · have := (arcRel_signStep hy).1; omega
    · exact Fin.ext (arcRel_left_unique hy hi)
  · rw [signStep_eq ε x.2] at h
    split_ifs at h
    all_goals omega

/-- The partner of a point of a Dyck sign vector (the other end of its arc). -/
noncomputable def partner (hD : IsDyckSign ε) (x : Fin (2 * n)) : Fin (2 * n) :=
  (exists_unique_partner hD x).choose

theorem partner_spec (hD : IsDyckSign ε) (x : Fin (2 * n)) :
    ArcRel ε x (partner hD x) ∨ ArcRel ε (partner hD x) x :=
  (exists_unique_partner hD x).choose_spec.1

theorem partner_eq_iff (hD : IsDyckSign ε) (x y : Fin (2 * n)) :
    (partner hD x = y ∧ x < y) ↔ ArcRel ε x y := by
  constructor
  · rintro ⟨rfl, hxy⟩
    rcases partner_spec hD x with h | h
    · exact h
    · have := h.1; rw [Fin.lt_def] at hxy; omega
  · intro h
    exact ⟨((exists_unique_partner hD x).choose_spec.2 y (Or.inl h)).symm, Fin.lt_def.mpr h.1⟩

theorem partner_partner (hD : IsDyckSign ε) (x : Fin (2 * n)) : partner hD (partner hD x) = x :=
  ((exists_unique_partner hD _).choose_spec.2 x (partner_spec hD x).symm).symm

theorem partner_ne (hD : IsDyckSign ε) (x : Fin (2 * n)) : partner hD x ≠ x := by
  intro h
  have := partner_spec hD x
  rw [h] at this
  rcases this with h | h <;> exact lt_irrefl _ h.1

theorem partner_noncross (hD : IsDyckSign ε) (a b : Fin (2 * n)) (h1 : a < b)
    (h2 : b < partner hD a) (h3 : partner hD a < partner hD b) : False := by
  have ra := (partner_eq_iff hD a (partner hD a)).mp ⟨rfl, h1.trans h2⟩
  have rb := (partner_eq_iff hD b (partner hD b)).mp ⟨rfl, h2.trans h3⟩
  rw [Fin.lt_def] at h1 h2 h3
  have e1 := ra.2.2 b (by omega) (by omega)
  have e2 := rb.2.2 (partner hD a + 1) (by omega) (by omega)
  have e3 := ra.2.1
  have e4 := rb.2.1
  omega

/-- The arc diagram of a Dyck sign vector, from its first-return (stack) matching. -/
noncomputable def arcOfSign (hD : IsDyckSign ε) : ArcDiagram n :=
  ⟨partner hD, partner_partner hD, partner_ne hD, partner_noncross hD⟩

theorem arcOfSign_iff (hD : IsDyckSign ε) (i j : Fin (2 * n)) :
    ((arcOfSign hD).1 i = j ∧ i < j) ↔ IsMeandricArc (signWalk ε) ((i : ℕ) + 1 : ℤ) ((j : ℕ) + 1 : ℤ) := by
  rw [isMeandricArc_iff]
  exact partner_eq_iff hD i j

end Dyck

/-- An arc diagram is determined by its arcs `i < j` in terms of `ArcRel`. -/
theorem arcDiagram_eq_of_iff (ε : Fin (2 * n) → Bool) (U V : ArcDiagram n)
    (hU : ∀ i j : Fin (2 * n), (U.1 i = j ∧ i < j) ↔ ArcRel ε i j)
    (hV : ∀ i j : Fin (2 * n), (V.1 i = j ∧ i < j) ↔ ArcRel ε i j) : U = V := by
  apply Subtype.ext
  funext x
  rcases lt_or_gt_of_ne (U.2.2.1 x) with h | h
  · -- U x < x
    have h1 := (hU (U.1 x) x).mp ⟨U.2.1 x, h⟩
    have h2 := (hV (U.1 x) x).mpr h1
    calc U.1 x = V.1 (V.1 (U.1 x)) := (V.2.1 _).symm
      _ = V.1 x := by rw [h2.1]
  · have h1 := (hU x (U.1 x)).mp ⟨rfl, h⟩
    exact ((hV x (U.1 x)).mpr h1).1.symm


/-! ### Surjectivity: reading the signs off an arc diagram -/

section Surj

variable (V : ArcDiagram n)

/-- The sign vector of an arc diagram: `true` at openers. -/
def signOfArc : Fin (2 * n) → Bool := fun x => decide (x < V.1 x)

/-- The arcs open at time `a`. -/
def openSet (a : ℕ) : Finset (Fin (2 * n)) :=
  univ.filter fun i => i.val < a ∧ i < V.1 i ∧ a ≤ (V.1 i).val

theorem mem_openSet {a : ℕ} {i : Fin (2 * n)} :
    i ∈ openSet V a ↔ i.val < a ∧ i < V.1 i ∧ a ≤ (V.1 i).val := by
  simp [openSet]

theorem V_inv (i : Fin (2 * n)) : V.1 (V.1 i) = i := V.2.1 i

theorem V_ne (i : Fin (2 * n)) : V.1 i ≠ i := V.2.2.1 i

theorem V_ne_val (i : Fin (2 * n)) : (V.1 i).val ≠ i.val := fun h => V_ne V i (Fin.ext h)

theorem openSet_eq_empty {a : ℕ} (ha : 2 * n ≤ a) : openSet V a = ∅ := by
  ext i
  simp only [mem_openSet, Finset.notMem_empty, iff_false]
  intro h
  have := (V.1 i).2
  omega

theorem card_openSet_succ (a : ℕ) (ha : a < 2 * n) :
    ((openSet V (a + 1)).card : ℤ) =
      (openSet V a).card + (if V.1 ⟨a, ha⟩ > ⟨a, ha⟩ then 1 else -1) := by
  set x : Fin (2 * n) := ⟨a, ha⟩ with hx
  have hxv : x.val = a := rfl
  have hne := V_ne V x
  by_cases hlt : x < V.1 x
  · have key : ∀ i : Fin (2 * n), (V.1 i).val = a → i.val < a → False := by
      intro i hi hia
      have h1 : V.1 i = x := Fin.ext hi
      have h2 : V.1 x = i := by rw [← h1, V_inv]
      rw [h2] at hlt
      rw [Fin.lt_def] at hlt
      omega
    have hset : openSet V (a + 1) = insert x (openSet V a) := by
      ext i
      simp only [mem_openSet, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases hia : i.val = a
        · left; exact Fin.ext hia
        · right
          exact ⟨by omega, h2, by omega⟩
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · refine ⟨by omega, hlt, ?_⟩
          rw [Fin.lt_def] at hlt; omega
        · have := key i
          have h4 : (V.1 i).val ≠ a := fun h => this h h1
          exact ⟨by omega, h2, by omega⟩
    have hnm : x ∉ openSet V a := by
      rw [mem_openSet]; omega
    rw [hset, Finset.card_insert_of_notMem hnm]
    simp [hlt]
  · have hgt : V.1 x < x := lt_of_le_of_ne (not_lt.mp hlt) hne
    have hy : V.1 x ∈ openSet V a := by
      rw [mem_openSet]
      rw [Fin.lt_def] at hgt
      refine ⟨hgt, ?_, ?_⟩
      · rw [V_inv, Fin.lt_def]; omega
      · rw [V_inv]
    have hset : openSet V (a + 1) = (openSet V a).erase (V.1 x) := by
      ext i
      simp only [mem_openSet, Finset.mem_erase]
      rw [Fin.lt_def] at hgt
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hix : i ≠ V.1 x := by
          rintro rfl
          rw [V_inv] at h3
          omega
        have hia : i.val ≠ a := fun h => by
          have : i = x := Fin.ext h
          subst this
          rw [Fin.lt_def] at h2; omega
        exact ⟨hix, by omega, h2, by omega⟩
      · rintro ⟨hix, h1, h2, h3⟩
        have h4 : (V.1 i).val ≠ a := fun h => by
          have h1' : V.1 i = x := Fin.ext h
          exact hix (by rw [← h1', V_inv])
        exact ⟨by omega, h2, by omega⟩
    rw [hset, Finset.card_erase_of_mem hy]
    have hc : 1 ≤ (openSet V a).card := Finset.card_pos.mpr ⟨_, hy⟩
    simp only [gt_iff_lt, hlt, ite_false]
    omega

theorem Wk_signOfArc (a : ℕ) : Wk (signOfArc V) a = (openSet V a).card := by
  induction a with
  | zero => rw [Wk_zero]; simp [openSet]
  | succ a ih =>
    by_cases ha : a < 2 * n
    · rw [Wk_succ, ih, signStep_eq _ ha, card_openSet_succ V a ha]
      simp [signOfArc]
    · rw [Wk_succ, ih, signStep_of_ge _ (not_lt.mp ha), openSet_eq_empty V (not_lt.mp ha),
        openSet_eq_empty V (by omega)]
      simp

theorem isDyckSign_signOfArc : IsDyckSign (signOfArc V) := by
  refine ⟨fun k => ?_, ?_⟩
  · rcases le_or_gt k 0 with hk | hk
    · rw [signWalk_nonpos _ hk]
    · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
      have := Wk_signOfArc V a
      unfold Wk at this
      rw [this]; positivity
  · have := Wk_signOfArc V (2 * n)
    unfold Wk at this
    push_cast at this
    rw [this, openSet_eq_empty V le_rfl]; simp

theorem V_gt_of_open (a x : Fin (2 * n)) (hax : a < x) (hxV : x < V.1 x) (h : x ≤ V.1 a) :
    V.1 x < V.1 a := by
  have hne : V.1 a ≠ x := by
    intro h'
    have : V.1 x = a := by rw [← h', V_inv]
    rw [this] at hxV
    exact absurd (hax.trans hxV) (lt_irrefl _)
  have hxa : x < V.1 a := lt_of_le_of_ne h (Ne.symm hne)
  by_contra hc
  have hle : V.1 a < V.1 x :=
    lt_of_le_of_ne (not_lt.mp hc) (fun h => ne_of_lt hax (by rw [← V_inv V a, h, V_inv]))
  exact V.2.2.2 a x hax hxa hle

theorem arcRel_signOfArc {x y : Fin (2 * n)} (hxy : V.1 x = y) (hlt : x < y) :
    ArcRel (signOfArc V) x y := by
  subst hxy
  set y := V.1 x with hy
  have hVy : V.1 y = x := V_inv V x
  have hxy : x.val < y.val := hlt
  -- arcs open at `x` are still open throughout `[x, y + 1]`
  have hsub : ∀ k, x.val ≤ k → k ≤ y.val + 1 → openSet V x.val ⊆ openSet V k := by
    intro k hk1 hk2 a ha
    rw [mem_openSet] at ha ⊢
    obtain ⟨h1, h2, h3⟩ := ha
    have h4 : x ≤ V.1 a := Fin.le_def.mpr h3
    have h5 := V_gt_of_open V a x (Fin.lt_def.mpr h1) hlt h4
    rw [Fin.lt_def] at h5
    exact ⟨by omega, h2, by omega⟩
  have heq : openSet V (y.val + 1) = openSet V x.val := by
    apply Finset.Subset.antisymm
    · intro a ha
      rw [mem_openSet] at ha
      obtain ⟨h1, h2, h3⟩ := ha
      rw [mem_openSet]
      have hax : a.val ≠ x.val := fun h => by
        have : a = x := Fin.ext h
        subst this
        omega
      have hay : a.val ≠ y.val := fun h => by
        have : a = y := Fin.ext h
        rw [this, hVy] at h3
        omega
      have hxa : a.val < x.val := by
        by_contra hc
        have hxa : x < a := Fin.lt_def.mpr (by omega)
        have hay' : a < y := Fin.lt_def.mpr (by omega)
        have hya : y < V.1 a := Fin.lt_def.mpr (by omega)
        exact V.2.2.2 x a hxa (by rw [← hy]; exact hay') (by rw [← hy]; exact hya)
      exact ⟨hxa, h2, by omega⟩
    · exact hsub _ (by omega) (by omega)
  refine ⟨hxy, ?_, ?_⟩
  · rw [Wk_signOfArc, Wk_signOfArc, heq]
  · intro k hk1 hk2
    rw [Wk_signOfArc, Wk_signOfArc, heq]
    have hlt' : openSet V x.val ⊂ openSet V k := ?_
    · exact_mod_cast Finset.card_lt_card hlt'
    refine ⟨hsub k (by omega) (by omega), fun hh => ?_⟩
    have hxk : x ∈ openSet V k := by
      rw [mem_openSet]
      exact ⟨by omega, hlt, by omega⟩
    have := hh hxk
    rw [mem_openSet] at this
    omega

end Surj


/-- Existence and uniqueness of the arc diagram (7.7) of a Dyck sign vector. -/
theorem exists_arc_of_dyck (ε : DyckSign n) :
    ∃! U : ArcDiagram n, ∀ i j : Fin (2 * n),
      (U.1 i = j ∧ i < j) ↔ IsMeandricArc (signWalk ε.1) ((i : ℕ) + 1 : ℤ) ((j : ℕ) + 1 : ℤ) := by
  refine ⟨arcOfSign ε.2, arcOfSign_iff ε.2, fun V hV => ?_⟩
  exact arcDiagram_eq_of_iff ε.1 V (arcOfSign ε.2) (fun i j => (hV i j).trans (isMeandricArc_iff ε.1 i j))
    (fun i j => (arcOfSign_iff ε.2 i j).trans (isMeandricArc_iff ε.1 i j))

/-- The arc diagram of a Dyck sign vector (equation (7.7)). -/
noncomputable def arcOfDyck {n : ℕ} (ε : DyckSign n) : ArcDiagram n :=
  (exists_arc_of_dyck ε).choose

theorem arcOfDyck_spec (ε : DyckSign n) (i j : Fin (2 * n)) :
    ((arcOfDyck ε).1 i = j ∧ i < j) ↔
      IsMeandricArc (signWalk ε.1) ((i : ℕ) + 1 : ℤ) ((j : ℕ) + 1 : ℤ) :=
  (exists_arc_of_dyck ε).choose_spec.1 i j

theorem arcOfDyck_eq_arcOfSign (ε : DyckSign n) : arcOfDyck ε = arcOfSign ε.2 :=
  (exists_arc_of_dyck ε).unique (exists_arc_of_dyck ε).choose_spec.1 (arcOfSign_iff ε.2)

/-- A Dyck sign vector is recovered from its arcs: `ε i = true` iff `i` is an opener. -/
theorem sign_eq_decide (ε : DyckSign n) (x : Fin (2 * n)) :
    ε.1 x = decide (x < (arcOfDyck ε).1 x) := by
  rw [arcOfDyck_eq_arcOfSign]
  have hD := ε.2
  have hs := signStep_eq ε.1 x.2
  rcases signStep_cases ε.1 x with h | h | h
  · obtain ⟨j, hj⟩ := exists_arcRel_of_up hD h
    have hjlt : j < 2 * n := lt_of_signStep_ne_zero ε.1 (by have := (arcRel_signStep hj).2; omega)
    have := (partner_eq_iff hD x ⟨j, hjlt⟩).mpr hj
    have hx : ε.1 ⟨x, x.2⟩ = true := by
      by_contra hc
      simp only [Bool.not_eq_true] at hc
      simp [hc] at hs; omega
    show _ = decide (x < partner hD x)
    rw [this.1]; simp [this.2]; exact hx
  · obtain ⟨i, hi⟩ := exists_arcRel_of_down hD h
    have hilt : i < 2 * n := lt_of_signStep_ne_zero ε.1 (by have := (arcRel_signStep hi).1; omega)
    have h1 := (partner_eq_iff hD ⟨i, hilt⟩ x).mpr hi
    have hx : ε.1 ⟨x, x.2⟩ = false := by
      by_contra hc
      simp only [Bool.not_eq_false] at hc
      simp [hc] at hs; omega
    have h2 : partner hD x = ⟨i, hilt⟩ := by
      rw [← h1.1, partner_partner]
    show _ = decide (x < partner hD x)
    rw [h2]
    have : ¬ x < (⟨i, hilt⟩ : Fin (2 * n)) := by
      have := h1.2; rw [Fin.lt_def] at this ⊢; omega
    simp [this]; exact hx
  · rw [h] at hs
    split_ifs at hs
    all_goals omega

theorem arcOfDyck_injective : Function.Injective (arcOfDyck (n := n)) := by
  intro ε ε' h
  apply Subtype.ext
  funext x
  rw [sign_eq_decide ε, sign_eq_decide ε', h]

theorem arcOfDyck_surjective : Function.Surjective (arcOfDyck (n := n)) := by
  intro V
  refine ⟨⟨signOfArc V, isDyckSign_signOfArc V⟩, ?_⟩
  rw [arcOfDyck_eq_arcOfSign]
  refine arcDiagram_eq_of_iff (signOfArc V) _ V (fun i j => ?_) (fun i j => ?_)
  · exact (arcOfSign_iff _ i j).trans (isMeandricArc_iff _ i j)
  · constructor
    · rintro ⟨rfl, h⟩
      exact arcRel_signOfArc V rfl h
    · intro h
      have h1 := (arcRel_signStep h).1
      have h2 : V.1 i > i := by
        have := signStep_eq (signOfArc V) i.2
        rw [h1] at this
        by_contra hc
        simp [signOfArc, hc] at this
      have h3 := arcRel_signOfArc V (x := i) rfl h2
      have := arcRel_right_unique h3 h
      exact ⟨Fin.ext this, Fin.lt_def.mpr h.1⟩

/-- MT4: the arc diagram map from Dyck sign vectors is a bijection onto `ArcDiagram n`. -/
theorem arcOfDyck_bijective (n : ℕ) : Function.Bijective (arcOfDyck (n := n)) :=
  ⟨arcOfDyck_injective, arcOfDyck_surjective⟩

/-- `|ArcDiagram n| = C_n`. -/
theorem card_arcDiagram (n : ℕ) : Nat.card (ArcDiagram n) = catalan n := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (arcOfDyck_bijective n)), card_dyckSign]

end DirectedUST.Mated
