module

public import DirectedUST.Internal.Prop72.Steps13
public import DirectedUST.Infrastructure.Mated.Adequacy

/-!
# Proposition 7.2, step (4): `DM` to the mated-CRT map (packet P72b)

With `K = c³ (log n)³` and `h : GoodEvent n c z s bl br` (`n ≥ 3`, `c ≥ 1`): an arrow of the discrete
mated map `t*_{0,n}` is joined in the mated-CRT map `G_{0,n}` of `(bl, br)` by a path of length `≤ K`
(`step4_dm_to_crt`).  The proof is the Brownian level-set lemma at the real level
`bl(i₁) + 3 c log n`; condition (2) of `GoodEvent` makes the cells with labels in `[1, n]` bounded
below, so only these cells enter (the level-set lemma of `Mated.LevelSet` is re-proved here with
that restricted hypothesis).
-/

@[expose] public section

namespace DirectedUST.Internal

open Quiver DirectedUST DirectedUST.Mated
open scoped ENNReal NNReal

/-- Restricted form of `matedCond_of_levelSet`: only the cells with labels in `[k₁, k₂]` are
assumed bounded below. -/
theorem matedCond_of_levelSet_on {B : ℝ → ℝ} (h : ℝ) {k₁ k₂ : ℤ}
    (hB : ∀ k : ℤ, k₁ ≤ k → k ≤ k₂ → BddBelow (B '' Set.Icc ((k : ℝ) - 1) k))
    (hlt : k₁ < k₂) (h1 : cellInf B k₁ ≤ h) (h2 : cellInf B k₂ ≤ h)
    (hbtw : ∀ k, k₁ < k → k < k₂ → h < cellInf B k) : matedCond B k₁ k₂ := by
  have cI : ∀ k : ℤ, k₁ ≤ k → k ≤ k₂ → ∀ t : ℝ, (k : ℝ) - 1 ≤ t → t ≤ k → cellInf B k ≤ B t :=
    fun k hk1 hk2 t ht1 ht2 => csInf_le (hB k hk1 hk2) ⟨t, ⟨ht1, ht2⟩, rfl⟩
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
      refine max_le (cI k₁ le_rfl hlt.le _ (by linarith) le_rfl) (cI (k₁ + 1) hlt.le le_rfl _ ?_ ?_)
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
        apply cI k hk1.le hk2.le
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

/-- Restricted form of `sdpE_crt_le_levelSet_of_cond`. -/
theorem sdpE_crt_le_levelSet_on {L R : ℝ → ℝ} {lo hi : ℤ} (B : ℝ → ℝ)
    (hcond : ∀ x y : MatedCRTVertex L R lo hi, x.val < y.val → matedCond B x.val y.val →
      Nonempty (x ⟶ y))
    (a b : MatedCRTVertex L R lo hi) (hab : a.val ≤ b.val)
    (hB : ∀ k : ℤ, a.val ≤ k → k ≤ b.val → BddBelow (B '' Set.Icc ((k : ℝ) - 1) k)) (h : ℝ)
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
        exact matedCond_of_levelSet_on h (fun k hk1 hk2 => hB k (by omega) (by omega)) h2 p1 p2
          (fun k hk1 hk2 => not_le.mp (hbtw k hk1 hk2)))
  rwa [hma, hmb] at this

/-- Under condition (2), the cells with labels in `[1, n]` of `t ↦ bl t.toNNReal` are bounded below. -/
theorem cell_bddBelow {n : ℕ} {bl : ℝ≥0 → ℝ}
    (hosc : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ u v : ℝ≥0, (i : ℝ) - 1 ≤ u → (u : ℝ) ≤ i →
      (i : ℝ) - 1 ≤ v → (v : ℝ) ≤ i → |bl u - bl v| ≤ Real.log n)
    {k : ℤ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    BddBelow ((fun t : ℝ => bl t.toNNReal) '' Set.Icc ((k : ℝ) - 1) k) := by
  obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
  have hk1' : 1 ≤ k' := by omega
  have hkn' : k' ≤ n := by omega
  refine ⟨bl k' - Real.log n, ?_⟩
  rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
  have hk1r : (1 : ℝ) ≤ k' := by exact_mod_cast hk1'
  have ht0 : 0 ≤ t := by push_cast at ht1; linarith
  have hco : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0
  have := abs_le.mp (hosc k' hk1' hkn' t.toNNReal k' (by rw [hco]; simpa using ht1)
    (by rw [hco]; simpa using ht2) (by simp) (by simp))
  simp only
  linarith

theorem cellInf_le_val {n : ℕ} {bl : ℝ≥0 → ℝ}
    (hosc : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ u v : ℝ≥0, (i : ℝ) - 1 ≤ u → (u : ℝ) ≤ i →
      (i : ℝ) - 1 ≤ v → (v : ℝ) ≤ i → |bl u - bl v| ≤ Real.log n)
    {k : ℤ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (t : ℝ) (ht1 : (k : ℝ) - 1 ≤ t) (ht2 : t ≤ k) :
    cellInf (fun t : ℝ => bl t.toNNReal) k ≤ bl t.toNNReal :=
  csInf_le (cell_bddBelow hosc hk1 hkn) ⟨t, ⟨ht1, ht2⟩, rfl⟩

/-- Brownian level-set bound for an arc of a walk `a` close to `bl`: the level `bl i₁ + 3 c log n`
contains `i₁`, `i₂` and the level set has at most `c³ (log n)³` points. -/
theorem crt_arc_levelSet {n : ℕ} {c : ℝ} (hc : 1 ≤ c) (hL : 1 ≤ Real.log n) {bl : ℝ≥0 → ℝ}
    (a : ℤ → ℤ) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ ≤ 2)
    (hstepA : ∀ k, |a (k + 1) - a k| ≤ 1)
    (hA : ∀ j : ℕ, j ≤ n → |τ * (a j : ℝ) - bl j| ≤ c / 10 * Real.log n)
    (hosc : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ u v : ℝ≥0, (i : ℝ) - 1 ≤ u → (u : ℝ) ≤ i →
      (i : ℝ) - 1 ≤ v → (v : ℝ) ≤ i → |bl u - bl v| ≤ Real.log n)
    (hC : Cond3 n c bl) {i₁ i₂ : ℕ} (h1 : 1 ≤ i₁) (h12 : i₁ < i₂) (h2 : i₂ ≤ n)
    (harc : IsMeandricArc a i₁ i₂) :
    cellInf (fun t : ℝ => bl t.toNNReal) i₁ ≤ bl i₁ + 3 * c * Real.log n ∧
    cellInf (fun t : ℝ => bl t.toNNReal) i₂ ≤ bl i₁ + 3 * c * Real.log n ∧
    (((Finset.Icc (i₁ : ℤ) i₂).filter fun k =>
        cellInf (fun t : ℝ => bl t.toNNReal) k ≤ bl i₁ + 3 * c * Real.log n).card : ℝ) ≤
      c ^ 3 * Real.log n ^ 3 := by
  set l := Real.log n with hl
  have hcl : 1 ≤ c * l := by nlinarith
  obtain ⟨_, hae, hmin⟩ := harc
  have hlt1 : a i₂ < a i₁ := hmin i₁ le_rfl (by omega)
  have hst := abs_le.mp (hstepA ((i₁ : ℤ) - 1))
  have e1 : (i₁ : ℤ) - 1 + 1 = i₁ := by omega
  rw [e1] at hst
  have hge : a i₁ - 1 ≤ a i₂ := by omega
  have hmono : ∀ k : ℤ, (i₁ : ℤ) ≤ k → k ≤ i₂ → a i₂ ≤ a k := by
    intro k hk1 hk2
    rcases hk2.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hmin k hk1 (by omega)).le
  have hA1 := abs_le.mp (hA i₁ (by omega))
  have hA2 := abs_le.mp (hA i₂ h2)
  have hlt1' : (a i₂ : ℝ) ≤ a i₁ := by exact_mod_cast hlt1.le
  have hge' : (a i₁ : ℝ) - 1 ≤ a i₂ := by exact_mod_cast hge
  have hlow : ∀ t : ℝ≥0, (i₁ : ℝ) ≤ t → (t : ℝ) ≤ i₂ → bl i₁ - 4 * c * l ≤ bl t := by
    intro t ht1 ht2
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := p72_exists_cell t ht1 ht2
    have hkn : k ≤ n := by omega
    have hk1' : 1 ≤ k := by omega
    have hosck := abs_le.mp (hosc k hk1' hkn t k hk3 hk4
      (by rw [NNReal.coe_natCast]; linarith) (by rw [NNReal.coe_natCast]))
    have hAk := abs_le.mp (hA k hkn)
    have hmk : (a i₂ : ℝ) ≤ a k := by
      exact_mod_cast hmono k (by exact_mod_cast hk1) (by exact_mod_cast hk2)
    have : τ * (a i₂ : ℝ) ≤ τ * a k := mul_le_mul_of_nonneg_left hmk hτ.le
    have : τ * ((a i₁ : ℝ) - 1) ≤ τ * a i₂ := mul_le_mul_of_nonneg_left hge' hτ.le
    nlinarith
  have hup : bl i₂ ≤ bl i₁ + 2 * c * l := by
    have : τ * (a i₂ : ℝ) ≤ τ * a i₁ := mul_le_mul_of_nonneg_left hlt1' hτ.le
    nlinarith
  have hcond := hC i₁ i₂ h12 h2
    (fun t ht1 ht2 => by have := hlow t ht1 ht2; linarith)
    (by
      have := hlow (i₂ : ℝ≥0) (by exact_mod_cast h12.le) (by simp)
      rw [abs_le]; constructor <;> linarith)
  have hBi : ∀ i : ℕ, ((i : ℝ)).toNNReal = (i : ℝ≥0) := fun i => by simp
  have hc1 : cellInf (fun t : ℝ => bl t.toNNReal) i₁ ≤ bl i₁ := by
    have := cellInf_le_val hosc (k := (i₁ : ℤ)) (by exact_mod_cast h1) (by exact_mod_cast (by omega : i₁ ≤ n))
      (i₁ : ℝ) (by push_cast; linarith) (by push_cast; exact le_rfl)
    simpa [hBi] using this
  have hc2 : cellInf (fun t : ℝ => bl t.toNNReal) i₂ ≤ bl i₁ + 2 * c * l := by
    have := cellInf_le_val hosc (k := (i₂ : ℤ)) (by exact_mod_cast (by omega : 1 ≤ i₂))
      (by exact_mod_cast h2) (i₂ : ℝ) (by push_cast; linarith) (by push_cast; exact le_rfl)
    simp only [hBi] at this
    linarith
  refine ⟨by linarith, by linarith, ?_⟩
  have hsub : ((Finset.Icc (i₁ : ℤ) i₂).filter fun k =>
        cellInf (fun t : ℝ => bl t.toNNReal) k ≤ bl i₁ + 3 * c * l).card ≤
      ((Finset.Icc i₁ i₂).filter (fun j : ℕ => 1 ≤ j ∧
        sInf ((fun t : ℝ≥0 => bl t - bl i₁) '' {t | (j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j}) ≤
          7 * c * l)).card := by
    apply Finset.card_le_card_of_injOn Int.toNat
    · intro k hk
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hk
      obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      have hkr : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        have : ((k.toNat : ℕ) : ℤ) = k := by omega
        exact_mod_cast this
      have hk1n : 1 ≤ k.toNat := by omega
      have hknn : k.toNat ≤ n := by omega
      have hbdd : BddBelow ((fun t : ℝ≥0 => bl t - bl i₁) ''
          {t | ((k.toNat : ℕ) : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ (k.toNat : ℕ)}) := by
        refine ⟨bl k.toNat - l - bl i₁, ?_⟩
        rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
        have := abs_le.mp (hosc k.toNat hk1n hknn t k.toNat ht1 ht2
          (by rw [NNReal.coe_natCast]; linarith) (by rw [NNReal.coe_natCast]))
        simp only
        linarith
      obtain ⟨x, ⟨t, ⟨ht1, ht2⟩, rfl⟩, hx⟩ := exists_lt_of_csInf_lt
        (s := (fun t : ℝ => bl t.toNNReal) '' Set.Icc ((k : ℝ) - 1) k)
        ⟨_, k, ⟨by linarith, le_rfl⟩, rfl⟩ (lt_of_le_of_lt hk3 (by linarith : bl i₁ + 3 * c * l <
          bl i₁ + 3 * c * l + c * l))
      have ht0 : 0 ≤ t := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        linarith
      have hco : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0
      have := csInf_le hbdd ⟨t.toNNReal, ⟨by rw [hco, hkr]; exact ht1, by rw [hco, hkr]; exact ht2⟩, rfl⟩
      simp only at this hx
      linarith
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hk1 hk2
      omega
  calc _ ≤ (((Finset.Icc i₁ i₂).filter (fun j : ℕ => 1 ≤ j ∧
        sInf ((fun t : ℝ≥0 => bl t - bl i₁) '' {t | (j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j}) ≤
          7 * c * l)).card : ℝ) := by exact_mod_cast hsub
    _ ≤ c ^ 3 * l ^ 3 := hcond

section Step4

/-- Common end of step (4): a level `h` with a small level set gives a short path in `G_{0,n}`. -/
theorem finish_crt {n : ℕ} {L R : ℝ → ℝ} {bl : ℝ≥0 → ℝ}
    (hcond : ∀ x y : MatedCRTVertex L R 0 n, x.val < y.val →
      matedCond (fun t : ℝ => bl t.toNNReal) x.val y.val → Nonempty (x ⟶ y))
    (hosc : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ u v : ℝ≥0, (i : ℝ) - 1 ≤ u → (u : ℝ) ≤ i →
      (i : ℝ) - 1 ≤ v → (v : ℝ) ≤ i → |bl u - bl v| ≤ Real.log n)
    (x y : MatedCRTVertex L R 0 n) (hxy : x.val ≤ y.val) {lev Kr : ℝ}
    (hx : cellInf (fun t : ℝ => bl t.toNNReal) x.val ≤ lev)
    (hy : cellInf (fun t : ℝ => bl t.toNNReal) y.val ≤ lev)
    (hcard : (((Finset.Icc x.val y.val).filter fun k =>
        cellInf (fun t : ℝ => bl t.toNNReal) k ≤ lev).card : ℝ) ≤ Kr) :
    sdpE x y ≤ ENNReal.ofReal Kr := by
  have := sdpE_crt_le_levelSet_on (fun t : ℝ => bl t.toNNReal) hcond x y hxy
    (fun k hk1 hk2 => cell_bddBelow hosc (by have := x.lo_lt; omega)
      (by have := y.le_hi; omega)) lev hx hy
  refine this.trans ?_
  calc _ ≤ ((((Finset.Icc x.val y.val).filter fun k =>
          cellInf (fun t : ℝ => bl t.toNNReal) k ≤ lev).card : ℕ) : ℝ≥0∞) := tsub_le_self
    _ = ENNReal.ofReal ((((Finset.Icc x.val y.val).filter fun k =>
          cellInf (fun t : ℝ => bl t.toNNReal) k ≤ lev).card : ℕ) : ℝ) :=
        (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal Kr := ENNReal.ofReal_le_ofReal hcard

/-- Step (4), segment case: consecutive labels are always joined in `G_{0,n}`. -/
theorem step4_seg {n : ℕ} {L R : ℝ → ℝ} {bl : ℝ≥0 → ℝ}
    (hcond : ∀ x y : MatedCRTVertex L R 0 n, x.val < y.val →
      matedCond (fun t : ℝ => bl t.toNNReal) x.val y.val → Nonempty (x ⟶ y))
    (hosc : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ u v : ℝ≥0, (i : ℝ) - 1 ≤ u → (u : ℝ) ≤ i →
      (i : ℝ) - 1 ≤ v → (v : ℝ) ≤ i → |bl u - bl v| ≤ Real.log n)
    (x y : MatedCRTVertex L R 0 n) (hxy : y.val = x.val + 1) {Kr : ℝ} (hK : 1 ≤ Kr) :
    sdpE x y ≤ ENNReal.ofReal Kr := by
  have hlt : x.val < y.val := by omega
  have h1 := x.lo_lt
  have h2 := y.le_hi
  obtain ⟨e⟩ := hcond x y hlt (matedCond_of_levelSet_on
    (max (cellInf (fun t : ℝ => bl t.toNNReal) x.val) (cellInf (fun t : ℝ => bl t.toNNReal) y.val))
    (fun k hk1 hk2 => cell_bddBelow hosc (by omega) (by omega)) hlt (le_max_left _ _)
    (le_max_right _ _) (fun k hk1 hk2 => by omega))
  exact (sdpE_le_one_of_hom e).trans (ENNReal.one_le_ofReal.mpr hK)

/-- Step (4), arc case. -/
theorem step4_arc {n : ℕ} {c : ℝ} (hc : 1 ≤ c) (hL : 1 ≤ Real.log n) {L R : ℝ → ℝ} {bl : ℝ≥0 → ℝ}
    (hcond : ∀ x y : MatedCRTVertex L R 0 n, x.val < y.val →
      matedCond (fun t : ℝ => bl t.toNNReal) x.val y.val → Nonempty (x ⟶ y))
    (a : ℤ → ℤ) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ ≤ 2) (hstepA : ∀ k, |a (k + 1) - a k| ≤ 1)
    (hA : ∀ j : ℕ, j ≤ n → |τ * (a j : ℝ) - bl j| ≤ c / 10 * Real.log n)
    (hosc : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ u v : ℝ≥0, (i : ℝ) - 1 ≤ u → (u : ℝ) ≤ i →
      (i : ℝ) - 1 ≤ v → (v : ℝ) ≤ i → |bl u - bl v| ≤ Real.log n)
    (hC : Cond3 n c bl) (x y : MatedCRTVertex L R 0 n) (hlt : x.val < y.val)
    (harc : IsMeandricArc a x.val y.val) :
    sdpE x y ≤ ENNReal.ofReal (c ^ 3 * Real.log n ^ 3) := by
  obtain ⟨i₁, hi₁⟩ := Int.eq_ofNat_of_zero_le x.lo_lt.le
  obtain ⟨i₂, hi₂⟩ := Int.eq_ofNat_of_zero_le y.lo_lt.le
  have h1 : 1 ≤ i₁ := by have := x.lo_lt; omega
  have h12 : i₁ < i₂ := by omega
  have h2 : i₂ ≤ n := by have := y.le_hi; omega
  rw [hi₁, hi₂] at harc
  obtain ⟨c1, c2, c3⟩ := crt_arc_levelSet hc hL a hτ hτ2 hstepA hA hosc hC h1 h12 h2 harc
  exact finish_crt hcond hosc x y hlt.le (lev := bl i₁ + 3 * c * Real.log n) (by rw [hi₁]; exact c1) (by rw [hi₂]; exact c2)
    (by rw [hi₁, hi₂]; exact c3)

variable {n : ℕ} {c : ℝ} {z : Fin n → Step} {s : Fin n → Bool × Bool} {bl br : ℝ≥0 → ℝ}

/-- Step (4): an arrow of the discrete mated map `t*_{0,n}` is joined in the mated-CRT map `G_{0,n}`
of `(bl, br)` by a path of length `≤ c³ (log n)³`. -/
theorem step4_dm_to_crt (hn : 3 ≤ n) (hc : 1 ≤ c) (h : GoodEvent n c z s bl br)
    (a b : MatedVertex (List.ofFn z) 0 n) (hab : Nonempty (a ⟶ b)) :
    sdpE (a.toMatedCRT (fun t : ℝ => bl t.toNNReal) (fun t : ℝ => br t.toNNReal))
      (b.toMatedCRT (fun t : ℝ => bl t.toNNReal) (fun t : ℝ => br t.toNNReal)) ≤
      ENNReal.ofReal (c ^ 3 * Real.log n ^ 3) := by
  have hL := log_ge_one_of_three_le hn
  have hK := one_le_K hc hL
  obtain ⟨hosc, hosc'⟩ := goodEvent_osc h
  have hCL := h.2.2.1
  have hCR := h.2.2.2
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [matedVertex_nonempty_hom_iff (List.ofFn z) (by simp) a b] at hab
  obtain ⟨hlt, hseg | harc | harc⟩ := hab
  · exact step4_seg (L := fun t : ℝ => bl t.toNNReal) (R := fun t : ℝ => br t.toNNReal) (bl := bl)
      (fun x y hlt hc => crt_hom_cond x y hlt hc) hosc _ _ (by simp [MatedVertex.toMatedCRT]; omega) hK
  · exact step4_arc hc hL (L := fun t : ℝ => bl t.toNNReal) (R := fun t : ℝ => br t.toNNReal)
      (fun x y hlt hc => crt_hom_cond x y hlt hc) (coordL (List.ofFn z)) hs2 sqrt_two_le_two
      (coordL_step _) (fun j hj => (goodEvent_walk h j hj).1) hosc hCL _ _
      (by simpa [MatedVertex.toMatedCRT] using (by exact_mod_cast hlt : (a.val : ℤ) < b.val))
      (by simpa [MatedVertex.toMatedCRT] using harc)
  · exact step4_arc hc hL (L := fun t : ℝ => bl t.toNNReal) (R := fun t : ℝ => br t.toNNReal)
      (bl := br) (fun x y hlt hc => crt_hom_cond' x y hlt hc) (coordR (List.ofFn z)) hs2
      sqrt_two_le_two (coordR_step _) (fun j hj => (goodEvent_walk h j hj).2.1) hosc' hCR _ _
      (by simpa [MatedVertex.toMatedCRT] using (by exact_mod_cast hlt : (a.val : ℤ) < b.val))
      (by simpa [MatedVertex.toMatedCRT] using harc)

end Step4

end DirectedUST.Internal
