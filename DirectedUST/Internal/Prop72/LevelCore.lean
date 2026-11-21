module

public import DirectedUST.Infrastructure.Mated.LevelSet
public import DirectedUST.Frozen.Probability.GoodEvent
public import DirectedUST.Frozen.Brownian.Cond3
public import DirectedUST.Frozen.Probability.Eucl

/-!
# Steps (1)-(3) of the proof of Proposition 7.2: the level-set core

The coordinate-wise part of steps (1)-(3), for one coordinate `b` of the Brownian paths: a deterministic
statement which, from the closeness of the integer walk `g` (scaled by `σ`) to `b`, the oscillation bound
(2), `Cond3` (3) and a lower/upper bound for `b` on `[i₁, i₂]`, produces an integer level `m` whose
level set `{k ∈ [i₁, i₂] : min (g (k-1), g k) ≤ m}` contains `i₁`, `i₂` and has at most `c³ (log n)³`
points.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mated
open scoped ENNReal NNReal

theorem levelSet_core {n : ℕ} {c : ℝ} (hc : 1 ≤ c) (hL : 1 ≤ Real.log n) {bl : ℝ≥0 → ℝ}
    (g : ℤ → ℤ) {σ : ℝ} (hσ : 0 < σ)
    (hG : ∀ j : ℕ, j ≤ n → |σ * (g j : ℝ) - bl j| ≤ c / 10 * Real.log n)
    (hosc : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ u v : ℝ≥0, (i : ℝ) - 1 ≤ u → (u : ℝ) ≤ i →
      (i : ℝ) - 1 ≤ v → (v : ℝ) ≤ i → |bl u - bl v| ≤ Real.log n)
    (hC : Cond3 n c bl) {i₁ i₂ : ℕ} (h1 : 1 ≤ i₁) (h12 : i₁ < i₂) (h2 : i₂ ≤ n)
    (hlow : ∀ t : ℝ≥0, (i₁ : ℝ) ≤ t → (t : ℝ) ≤ i₂ → bl i₁ - 4 * c * Real.log n ≤ bl t)
    (hup : bl i₂ ≤ bl i₁ + 2 * c * Real.log n) :
    ∃ m : ℤ, g i₁ ≤ m ∧ g i₂ ≤ m ∧
      (((Finset.Icc (i₁ : ℤ) i₂).filter fun k => min (g (k - 1)) (g k) ≤ m).card : ℝ) ≤
        c ^ 3 * Real.log n ^ 3 := by
  set l := Real.log n with hl
  have hcl : 0 ≤ c * l := by positivity
  set m : ℤ := ⌊(g i₁ : ℝ) + 3 * c * l / σ⌋ with hmdef
  have hm : ∀ x : ℤ, σ * x ≤ σ * g i₁ + 3 * c * l → x ≤ m := by
    intro x hx
    apply Int.le_floor.mpr
    rw [← sub_le_iff_le_add', le_div_iff₀ hσ]
    nlinarith
  have hmup : σ * m ≤ σ * g i₁ + 3 * c * l := by
    have h3 : (m : ℝ) ≤ (g i₁ : ℝ) + 3 * c * l / σ := Int.floor_le _
    have h4 := mul_le_mul_of_nonneg_left h3 hσ.le
    have h5 : σ * ((g i₁ : ℝ) + 3 * c * l / σ) = σ * g i₁ + 3 * c * l := by
      field_simp
    linarith
  have hG1 := abs_le.mp (hG i₁ (by omega))
  have hG2 := abs_le.mp (hG i₂ h2)
  have hi1 : g i₁ ≤ m := hm _ (by nlinarith)
  have hi2 : g i₂ ≤ m := hm _ (by nlinarith)
  refine ⟨m, hi1, hi2, ?_⟩
  have hsub : ((Finset.Icc (i₁ : ℤ) i₂).filter fun k => min (g (k - 1)) (g k) ≤ m).card ≤
      ((Finset.Icc i₁ i₂).filter (fun j : ℕ => 1 ≤ j ∧
        sInf ((fun t : ℝ≥0 => bl t - bl i₁) '' {t | (j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j}) ≤
          7 * c * l)).card := by
    apply Finset.card_le_card_of_injOn Int.toNat
    · intro k hk
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hk
      obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      obtain ⟨j', hj1, hj2, hj3⟩ : ∃ j' : ℕ, ((k.toNat : ℝ) - 1 ≤ j') ∧ ((j' : ℝ) ≤ k.toNat) ∧
          g j' ≤ m := by
        rcases min_le_iff.mp hk3 with h | h
        · refine ⟨(k - 1).toNat, ?_, ?_, ?_⟩
          · have h' : ((k.toNat : ℤ) : ℝ) - 1 ≤ (((k - 1).toNat : ℤ) : ℝ) := by
              exact_mod_cast (by omega : (k.toNat : ℤ) - 1 ≤ ((k - 1).toNat : ℤ))
            push_cast at h'
            exact h'
          · have : ((k - 1).toNat : ℤ) ≤ k.toNat := by omega
            exact_mod_cast this
          · have : ((k - 1).toNat : ℤ) = k - 1 := by omega
            rw [this]; exact h
        · refine ⟨k.toNat, by linarith, le_rfl, ?_⟩
          have : (k.toNat : ℤ) = k := by omega
          rw [this]; exact h
      have hjn : j' ≤ n := by
        have : (j' : ℝ) ≤ (k.toNat : ℝ) := hj2
        have h5 : j' ≤ k.toNat := by exact_mod_cast this
        omega
      have hGj := abs_le.mp (hG j' hjn)
      have hgj : σ * (g j' : ℝ) ≤ σ * m := mul_le_mul_of_nonneg_left (by exact_mod_cast hj3) hσ.le
      have hbj : bl j' ≤ bl i₁ + 3 * c * l + 2 * (c / 10 * l) := by linarith
      have hkn1 : 1 ≤ k.toNat := by omega
      have hknn : k.toNat ≤ n := by omega
      have hbdd : BddBelow ((fun t : ℝ≥0 => bl t - bl i₁) ''
          {t | ((k.toNat : ℕ) : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ (k.toNat : ℕ)}) := by
        refine ⟨bl j' - l - bl i₁, ?_⟩
        rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
        have := abs_le.mp (hosc k.toNat hkn1 hknn t j' ht1 ht2 hj1 (by exact_mod_cast hj2))
        simp only
        linarith
      have := csInf_le hbdd ⟨(j' : ℝ≥0), ⟨by simpa using hj1, by simpa using hj2⟩, rfl⟩
      simp only at this
      linarith
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hk1 hk2
      omega
  have hcond := hC i₁ i₂ h12 h2
    (fun t ht1 ht2 => by have := hlow t ht1 ht2; linarith)
    (by
      have := hlow (i₂ : ℝ≥0) (by exact_mod_cast h12.le) (by simp)
      rw [abs_le]; constructor <;> linarith)
  calc (((Finset.Icc (i₁ : ℤ) i₂).filter fun k => min (g (k - 1)) (g k) ≤ m).card : ℝ)
      ≤ (((Finset.Icc i₁ i₂).filter (fun j : ℕ => 1 ≤ j ∧
        sInf ((fun t : ℝ≥0 => bl t - bl i₁) '' {t | (j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j}) ≤
          7 * c * l)).card : ℝ) := by exact_mod_cast hsub
    _ ≤ c ^ 3 * l ^ 3 := hcond


/-- Every real `t ∈ [i₁, i₂]` lies in a unit cell `[k-1, k]` with `i₁ ≤ k ≤ i₂`. -/
theorem p72_exists_cell {i₁ i₂ : ℕ} (t : ℝ≥0) (ht1 : (i₁ : ℝ) ≤ t) (ht2 : (t : ℝ) ≤ i₂) :
    ∃ k : ℕ, i₁ ≤ k ∧ k ≤ i₂ ∧ (k : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ k := by
  refine ⟨⌈(t : ℝ)⌉₊, ?_, ?_, ?_, Nat.le_ceil _⟩
  · exact_mod_cast ht1.trans (Nat.le_ceil _)
  · exact Nat.ceil_le.mpr ht2
  · have := Nat.ceil_lt_add_one (t.coe_nonneg)
    linarith

/-- Steps (1) and (2): the arc case.  The level walk is `g` (scale `σ`), the arc walk is `a`
(scale `τ ≤ 2`, increments at most `1`), both within `(c/10) log n` of the Brownian coordinate `bl`. -/
theorem arc_levelSet {n : ℕ} {c : ℝ} (hc : 1 ≤ c) (hL : 1 ≤ Real.log n) {bl : ℝ≥0 → ℝ}
    (g : ℤ → ℤ) {σ : ℝ} (hσ : 0 < σ) (a : ℤ → ℤ) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ ≤ 2)
    (hstepA : ∀ k, |a (k + 1) - a k| ≤ 1)
    (hG : ∀ j : ℕ, j ≤ n → |σ * (g j : ℝ) - bl j| ≤ c / 10 * Real.log n)
    (hA : ∀ j : ℕ, j ≤ n → |τ * (a j : ℝ) - bl j| ≤ c / 10 * Real.log n)
    (hosc : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ u v : ℝ≥0, (i : ℝ) - 1 ≤ u → (u : ℝ) ≤ i →
      (i : ℝ) - 1 ≤ v → (v : ℝ) ≤ i → |bl u - bl v| ≤ Real.log n)
    (hC : Cond3 n c bl) {i₁ i₂ : ℕ} (h1 : 1 ≤ i₁) (h12 : i₁ < i₂) (h2 : i₂ ≤ n)
    (harc : IsMeandricArc a i₁ i₂) :
    ∃ m : ℤ, g i₁ ≤ m ∧ g i₂ ≤ m ∧
      (((Finset.Icc (i₁ : ℤ) i₂).filter fun k => min (g (k - 1)) (g k) ≤ m).card : ℝ) ≤
        c ^ 3 * Real.log n ^ 3 := by
  set l := Real.log n with hl
  have hcl : 0 ≤ c * l := by positivity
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
  refine levelSet_core hc hL g hσ hG hosc hC h1 h12 h2 ?_ ?_
  · intro t ht1 ht2
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := p72_exists_cell t ht1 ht2
    have hkn : k ≤ n := by omega
    have hk1' : 1 ≤ k := by omega
    have hosck := abs_le.mp (hosc k hk1' hkn t k hk3 hk4 (by rw [NNReal.coe_natCast]; linarith) (by rw [NNReal.coe_natCast]))
    have hAk := abs_le.mp (hA k hkn)
    have hmk : (a i₂ : ℝ) ≤ a k := by
      exact_mod_cast hmono k (by exact_mod_cast hk1) (by exact_mod_cast hk2)
    have : τ * (a i₂ : ℝ) ≤ τ * a k := mul_le_mul_of_nonneg_left hmk hτ.le
    have : τ * ((a i₁ : ℝ) - 1) ≤ τ * a i₂ := mul_le_mul_of_nonneg_left hge' hτ.le
    nlinarith
  · have : τ * (a i₂ : ℝ) ≤ τ * a i₁ := mul_le_mul_of_nonneg_left hlt1' hτ.le
    nlinarith

/-- A uniform lower bound for `bl` at the integers `0..n`. -/
theorem p72_exists_lower_nat (n : ℕ) (bl : ℝ≥0 → ℝ) : ∃ M : ℝ, ∀ k : ℕ, k ≤ n → M ≤ bl k := by
  refine ⟨-(∑ k ∈ Finset.range (n + 1), |bl k|), fun k hk => ?_⟩
  have h1 : |bl k| ≤ ∑ k ∈ Finset.range (n + 1), |bl k| :=
    Finset.single_le_sum (f := fun k : ℕ => |bl k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have := neg_abs_le (bl k)
  linarith

/-- Step (3): the mated-CRT edge condition `matedCond` for the coordinate `bl`. -/
theorem mated_levelSet {n : ℕ} {c : ℝ} (hc : 1 ≤ c) (hL : 1 ≤ Real.log n) {bl : ℝ≥0 → ℝ}
    (g : ℤ → ℤ) {σ : ℝ} (hσ : 0 < σ)
    (hG : ∀ j : ℕ, j ≤ n → |σ * (g j : ℝ) - bl j| ≤ c / 10 * Real.log n)
    (hosc : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ u v : ℝ≥0, (i : ℝ) - 1 ≤ u → (u : ℝ) ≤ i →
      (i : ℝ) - 1 ≤ v → (v : ℝ) ≤ i → |bl u - bl v| ≤ Real.log n)
    (hC : Cond3 n c bl) {i₁ i₂ : ℕ} (h1 : 1 ≤ i₁) (h12 : i₁ < i₂) (h2 : i₂ ≤ n)
    (hmat : matedCond (fun t : ℝ => bl t.toNNReal) i₁ i₂) :
    ∃ m : ℤ, g i₁ ≤ m ∧ g i₂ ≤ m ∧
      (((Finset.Icc (i₁ : ℤ) i₂).filter fun k => min (g (k - 1)) (g k) ≤ m).card : ℝ) ≤
        c ^ 3 * Real.log n ^ 3 := by
  set l := Real.log n with hl
  have hcl : 0 ≤ c * l := by positivity
  set B : ℝ → ℝ := fun t => bl t.toNNReal with hB
  have hBt : ∀ t : ℝ≥0, B t = bl t := fun t => by simp [hB]
  -- oscillation for `B`
  have hosc' : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ t : ℝ, (i : ℝ) - 1 ≤ t → t ≤ i → |B t - bl i| ≤ l := by
    intro i hi1 hin t ht1 ht2
    have ht0 : 0 ≤ t := by
      have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      linarith
    have := hosc i hi1 hin t.toNNReal i (by simpa [Real.coe_toNNReal t ht0] using ht1)
      (by simpa [Real.coe_toNNReal t ht0] using ht2) (by simp) (by simp)
    exact this
  obtain ⟨M, hM⟩ := p72_exists_lower_nat n bl
  have hi1r : (1 : ℝ) ≤ i₁ := by exact_mod_cast h1
  have hbdd : BddBelow (B '' Set.Icc (i₁ : ℝ) ((i₂ : ℝ) - 1)) := by
    refine ⟨M - l, ?_⟩
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have ht0 : 0 ≤ t := by linarith
    have hco : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := p72_exists_cell (i₁ := i₁) (i₂ := i₂) t.toNNReal
      (by rw [hco]; exact ht1) (by rw [hco]; linarith)
    rw [hco] at hk3 hk4
    have := abs_le.mp (hosc' k (by omega) (by omega) t hk3 hk4)
    have := hM k (by omega)
    linarith
  have hcell : ∀ i : ℕ, 1 ≤ i → i ≤ n → bl i - l ≤ sInf (B '' Set.Icc ((i : ℝ) - 1) i) := by
    intro i hi1 hin
    apply le_csInf
    · exact ⟨B i, i, ⟨by linarith, le_rfl⟩, rfl⟩
    · rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have := abs_le.mp (hosc' i hi1 hin t ht1 ht2)
      linarith
  have hmat' : max (sInf (B '' Set.Icc ((i₁ : ℝ) - 1) i₁)) (sInf (B '' Set.Icc ((i₂ : ℝ) - 1) i₂)) ≤
      sInf (B '' Set.Icc (i₁ : ℝ) ((i₂ : ℝ) - 1)) := by
    simpa [matedCond] using hmat
  have hmem : ∀ t : ℝ, (i₁ : ℝ) ≤ t → t ≤ (i₂ : ℝ) - 1 → sInf (B '' Set.Icc (i₁ : ℝ) ((i₂ : ℝ) - 1)) ≤ B t :=
    fun t ht1 ht2 => csInf_le hbdd ⟨t, ⟨ht1, ht2⟩, rfl⟩
  have hc1 := hcell i₁ h1 (by omega)
  have hc2 := hcell i₂ (by omega) h2
  have hBi1 : B i₁ = bl i₁ := by simpa using hBt i₁
  have hmax1 := le_trans (le_max_left _ _) hmat'
  have hmax2 := le_trans (le_max_right _ _) hmat'
  have hup : bl i₂ ≤ bl i₁ + 2 * c * l := by
    have : bl i₂ - l ≤ bl i₁ := by
      have hh : (i₁ : ℝ) + 1 ≤ i₂ := by exact_mod_cast h12
      have := hmem i₁ le_rfl (by linarith)
      rw [hBi1] at this
      linarith
    nlinarith
  have hlow1 : ∀ t : ℝ≥0, (i₁ : ℝ) ≤ t → (t : ℝ) ≤ (i₂ : ℝ) - 1 → bl i₁ - l ≤ bl t := by
    intro t ht1 ht2
    have := hmem t ht1 ht2
    rw [hBt] at this
    linarith
  refine levelSet_core hc hL g hσ hG hosc hC h1 h12 h2 ?_ hup
  intro t ht1 ht2
  by_cases hts : (t : ℝ) ≤ (i₂ : ℝ) - 1
  · have := hlow1 t ht1 hts
    nlinarith
  · push Not at hts
    have hi21 : i₁ ≤ i₂ - 1 := by omega
    have hcast : (((i₂ - 1 : ℕ) : ℝ≥0) : ℝ) = (i₂ : ℝ) - 1 := by
      have : 1 ≤ i₂ := by omega
      rw [NNReal.coe_natCast, Nat.cast_sub this]
      simp
    have hh : (i₁ : ℝ) + 1 ≤ i₂ := by exact_mod_cast h12
    have hb := hlow1 ((i₂ - 1 : ℕ) : ℝ≥0) (by rw [hcast]; linarith) (by rw [hcast])
    have := abs_le.mp (hosc i₂ (by omega) h2 t ((i₂ - 1 : ℕ) : ℝ≥0) (by linarith) ht2
      (by rw [hcast]) (by rw [hcast]; linarith))
    nlinarith

end DirectedUST.Internal
