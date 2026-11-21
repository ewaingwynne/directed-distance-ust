module

public import DirectedUST.Infrastructure.Brownian.BadCell
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Condition (3) of Lemma 7.3 for one Brownian coordinate

`Cond3 n c b` is condition (7.13) of the event `E^n` for one coordinate `b` ([GHS20, Lemma 2.2]):
whenever `b - b(i₁)` stays above `-6 c log n` on `[i₁, i₂]`, the number of cells `j ∈ [i₁, i₂]`,
`j ≥ 1`, whose unit interval reaches height `7 c log n` above `b(i₁)` is at most `c³ (log n)³`
(AUTO-10: the literal count including the cell `j = i₁`).

`cond3_prob` is the Brownian half of Lemma 7.3: for every `p > 0` there is `c₀` such that for every
`c ≥ c₀` there is `C` with `P[¬ Cond3 n c B] ≤ C n^{-p}` for all `n ≥ 2`.  The proof applies
`bm_bad_cell` (with `c' = 14/13`, `r' = (13/2) c log n`, so that `c' r' = 7 c log n` and the
non-strict hypothesis `inf ≥ -6 c log n` gives `T_{r'} > i₂ - i₁` deterministically, see
`card_filter_le_badCells`) to the shifted motion `t ↦ B(i₁ + t) - B(i₁)` with a one-cell slack for
the cell `j = i₁`.  The bad event depends only on `i₁`, so the union bound runs over the `n`
values `i₁ < n` (a fortiori over the fewer than `n²` pairs `(i₁, i₂)`).

## Main statements

* `Cond3`, `cond3_prob`.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Topology Set
open scoped NNReal ENNReal

namespace DirectedUST.Infrastructure.Brownian

@[expose] public section

/-- Condition (3) of `E^n` for one coordinate. -/
def Cond3 (n : ℕ) (c : ℝ) (b : ℝ≥0 → ℝ) : Prop :=
  ∀ i₁ i₂ : ℕ, i₁ < i₂ → i₂ ≤ n →
    (∀ t : ℝ≥0, (i₁ : ℝ) ≤ t → (t : ℝ) ≤ i₂ → -(6 * c * Real.log n) ≤ b t - b i₁) →
    |b i₂ - b i₁| ≤ 6 * c * Real.log n →
    (((Finset.Icc i₁ i₂).filter (fun j : ℕ => 1 ≤ j ∧
        sInf ((fun t : ℝ≥0 => b t - b i₁) '' {t | (j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j}) ≤
          7 * c * Real.log n)).card : ℝ)
      ≤ c ^ 3 * (Real.log n) ^ 3

section Det

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

/-- The cells counted in `Cond3` are at most one more than the bad cells of the shifted path. -/
lemma card_filter_le_badCells {ω : Ω} (hcont : Continuous (B · ω)) (i₁ i₂ : ℕ) (hlt : i₁ < i₂)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (h1 : ∀ t : ℝ≥0, (i₁ : ℝ) ≤ t → (t : ℝ) ≤ i₂ → -(6 * c * L) ≤ B t ω - B i₁ ω) :
    ((((Finset.Icc i₁ i₂).filter (fun j : ℕ => 1 ≤ j ∧
        sInf ((fun t : ℝ≥0 => B t ω - B i₁ ω) '' {t | (j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j}) ≤
          7 * c * L)).card : ℕ) : ℕ∞) ≤
      (badCells (fun t ω => B (i₁ + t) ω - B i₁ ω) (14 / 13) (13 / 2 * c * L) ω).encard + 1 := by
  set W : ℝ≥0 → Ω → ℝ := fun t ω => B (i₁ + t) ω - B i₁ ω with hW
  set G := badCells W (14 / 13) (13 / 2 * c * L) ω with hG
  have hWc : Continuous (W · ω) := (hcont.comp (continuous_const.add continuous_id)).sub continuous_const
  have hcL : 0 < c * L := mul_pos hc hL
  -- the hitting time of `-r'` is beyond `i₂ - i₁`
  have hT : ((((i₂ - i₁ : ℕ) : ℝ≥0) : WithTop ℝ≥0)) < hitLE W (-(13 / 2 * c * L)) 0 ω := by
    by_contra hnot
    rw [not_lt, hitLE_le_coe_iff hWc] at hnot
    obtain ⟨u, -, hu, huW⟩ := hnot
    have hu' : (u : ℝ) ≤ ((i₂ - i₁ : ℕ) : ℝ) := by exact_mod_cast hu
    have := h1 (i₁ + u) (by push_cast; simp) (by
      push_cast
      rw [Nat.cast_sub hlt.le] at hu'
      linarith)
    have hWu : W u ω = B (i₁ + u) ω - B i₁ ω := rfl
    nlinarith
  have hsub : ((Finset.Icc i₁ i₂).filter (fun j : ℕ => 1 ≤ j ∧
        sInf ((fun t : ℝ≥0 => B t ω - B i₁ ω) '' {t | (j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j}) ≤
          7 * c * L) : Set ℕ) ⊆ insert i₁ ((fun j' => j' + i₁) '' G) := by
    intro j hj
    simp only [Finset.coe_filter, mem_ofPred_eq, Finset.mem_Icc] at hj
    obtain ⟨⟨hj1, hj2⟩, hj3, hj4⟩ := hj
    by_cases hji : j = i₁
    · exact Or.inl hji
    · right
      have hj5 : i₁ + 1 ≤ j := by omega
      refine ⟨j - i₁, ?_, by show j - i₁ + i₁ = j; omega⟩
      refine ⟨by omega, ?_, ?_⟩
      · refine le_trans ?_ hT.le
        have : ((j - i₁ : ℕ) : ℝ≥0) ≤ ((i₂ - i₁ : ℕ) : ℝ≥0) := by
          exact_mod_cast Nat.sub_le_sub_right hj2 i₁
        exact_mod_cast this
      · set K : Set ℝ≥0 := {t | (j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j} with hK
        have hKc : IsCompact K := by
          have hj1' : (1 : ℝ≥0) ≤ (j : ℝ≥0) := by exact_mod_cast hj3
          have hcoe : (((j : ℝ≥0) - 1 : ℝ≥0) : ℝ) = (j : ℝ) - 1 := by
            rw [NNReal.coe_sub hj1']; simp
          have : K = Set.Icc ((j : ℝ≥0) - 1) (j : ℝ≥0) := by
            ext t
            simp only [hK, mem_ofPred_eq, mem_Icc]
            constructor
            · rintro ⟨h1', h2'⟩
              exact ⟨by rw [← NNReal.coe_le_coe, hcoe]; exact h1', by exact_mod_cast h2'⟩
            · rintro ⟨h1', h2'⟩
              refine ⟨?_, by exact_mod_cast h2'⟩
              have := NNReal.coe_le_coe.2 h1'
              rwa [hcoe] at this
          rw [this]; exact isCompact_Icc
        have hKne : K.Nonempty := ⟨(j : ℝ≥0), by simp [hK]⟩
        have hfc : Continuous fun t : ℝ≥0 => B t ω - B i₁ ω := hcont.sub continuous_const
        obtain ⟨t₀, ht₀, ht₀eq⟩ := (hKc.image hfc).sInf_mem (hKne.image _)
        have hij : (i₁ : ℝ) ≤ t₀ := by
          have : (j : ℝ) - 1 ≥ i₁ := by
            have : (i₁ : ℝ) + 1 ≤ j := by exact_mod_cast hj5
            linarith
          linarith [ht₀.1]
        have hij' : (i₁ : ℝ≥0) ≤ t₀ := by exact_mod_cast hij
        refine ⟨t₀ - i₁, ⟨?_, ?_⟩, ?_⟩
        · rw [NNReal.coe_sub hij']
          have : ((j - i₁ : ℕ) : ℝ) = (j : ℝ) - i₁ := by
            rw [Nat.cast_sub (by omega)]
          rw [this]; simp only [NNReal.coe_natCast]; linarith [ht₀.1]
        · rw [NNReal.coe_sub hij']
          have : ((j - i₁ : ℕ) : ℝ) = (j : ℝ) - i₁ := by
            rw [Nat.cast_sub (by omega)]
          rw [this]; simp only [NNReal.coe_natCast]; linarith [ht₀.2]
        · have : W (t₀ - i₁) ω = B t₀ ω - B i₁ ω := by
            simp only [hW, add_tsub_cancel_of_le hij']
          rw [this]
          have h7 : B t₀ ω - B i₁ ω ≤ 7 * c * L := by
            exact le_trans (le_of_eq ht₀eq) hj4
          linarith
  calc (((Finset.Icc i₁ i₂).filter _).card : ℕ∞) = ((↑((Finset.Icc i₁ i₂).filter _) : Set ℕ)).encard := 
        (Set.encard_coe_eq_coe_finsetCard _).symm
    _ ≤ (insert i₁ ((fun j' => j' + i₁) '' G)).encard := Set.encard_le_encard hsub
    _ ≤ ((fun j' => j' + i₁) '' G).encard + 1 := Set.encard_insert_le _ _
    _ ≤ G.encard + 1 := add_le_add (Set.encard_image_le _ _) le_rfl

end Det

/-- **Brownian half of Lemma 7.3 (condition (3)) for one coordinate**: for every `p > 0` there is
`c₀` such that for every `c ≥ c₀` there is `C` with `P[¬ Cond3 n c B] ≤ C n^{-p}` for all `n ≥ 2`. -/
theorem cond3_prob (p : ℝ) (hp : 0 < p) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∃ C : ℝ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ n : ℕ, 2 ≤ n →
          P.real {ω | ¬ Cond3 n c (B · ω)} ≤ C * (n : ℝ) ^ (-p) := by
  obtain ⟨a₀, a₁, ha₀, ha₁, hbad⟩ := bm_bad_cell (14 / 13) (by norm_num)
  set κ : ℝ := 4 * a₁ / 169 with hκdef
  have hκ : 0 < κ := by positivity
  refine ⟨max 3 ((p + 2) / κ), lt_max_of_lt_left (by norm_num), fun c hc => ⟨a₀ * Real.exp κ, ?_⟩⟩
  have hc3 : 3 ≤ c := le_trans (le_max_left _ _) hc
  have hc0 : 0 < c := by linarith
  have hκc : p + 2 ≤ κ * c := by
    have := le_trans (le_max_right _ _) hc
    rwa [div_le_iff₀ hκ, mul_comm] at this
  intro Ω _ P _ B hB n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set L : ℝ := Real.log n with hLdef
  have hL : 0.69 < L := by
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
    linarith
  have hL0 : 0 < L := by linarith
  set y : ℝ := c * L with hy
  have hy2 : 2 < y := by nlinarith
  set r' : ℝ := 13 / 2 * c * L with hr'def
  have hr'y : r' = 13 / 2 * y := by rw [hr'def, hy]; ring
  have hr'1 : 1 ≤ r' := by rw [hr'y]; linarith
  set A : ℝ := c ^ 3 * L ^ 3 with hA
  have hAy : A = y ^ 3 := by rw [hA, hy]; ring
  have hy3 : 8 < y ^ 3 := by
    have := pow_lt_pow_left₀ hy2 (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)
    norm_num at this; exact this
  have hA2 : 2 ≤ A := by rw [hAy]; linarith
  set s : ℝ := (A - 2) / r' ^ 2 with hs
  have hr'2 : 0 < r' ^ 2 := by positivity
  have hsr : s * r' ^ 2 = A - 2 := by rw [hs]; field_simp
  have hs_pos : 0 < s := by
    rw [hs]; apply div_pos _ hr'2
    rw [hAy]; linarith
  have hs_lb : 4 / 169 * (y - 1) ≤ s := by
    rw [hs, le_div_iff₀ hr'2, hr'y, hAy]
    nlinarith
  set D : ℝ := a₀ * Real.exp κ * (n : ℝ) ^ (-(κ * c)) with hD
  have hDpos : 0 ≤ D := by positivity
  set E : ℕ → Set Ω := fun i₁ => {ω | ((⌈s * r' ^ 2⌉₊ : ℕ) : ℕ∞) <
    (badCells (fun t ω => B ((i₁ : ℝ≥0) + t) ω - B (i₁ : ℝ≥0) ω) (14 / 13) r' ω).encard} with hE
  have hEb : ∀ i₁ : ℕ, P (E i₁) ≤ ENNReal.ofReal D := by
    intro i₁
    refine (hbad P _ (hB.shift (i₁ : ℝ≥0)) r' s hr'1 hs_pos).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : -(a₁ * s) ≤ κ - κ * c * L := by
      have : a₁ * (4 / 169 * (y - 1)) ≤ a₁ * s := mul_le_mul_of_nonneg_left hs_lb ha₁.le
      have h2 : a₁ * (4 / 169 * (y - 1)) = κ * (y - 1) := by rw [hκdef]; ring
      rw [h2, hy] at this
      nlinarith
    have h3 : (n : ℝ) ^ (-(κ * c)) = Real.exp (-(κ * c * L)) := by
      rw [Real.rpow_def_of_pos hnpos]; congr 1; rw [← hLdef]; ring
    rw [hD, h3, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ha₀.le
    linarith
  have hcov : {ω | ¬ Cond3 n c (B · ω)} ≤ᵐ[P] ⋃ i₁ ∈ Finset.range n, E i₁ := by
    filter_upwards [hB.cont] with ω hcont hω
    simp only [Cond3] at hω
    push Not at hω
    obtain ⟨i₁, i₂, hlt, hi₂, h1, -, hcard⟩ := hω
    simp only [mem_iUnion, Finset.mem_range, exists_prop]
    refine ⟨i₁, by omega, ?_⟩
    have hle := card_filter_le_badCells hcont i₁ i₂ hlt hc0 hL0 h1
    simp only [hE, mem_ofPred_eq]
    by_contra hnot
    rw [not_lt] at hnot
    have h4 : ((((Finset.Icc i₁ i₂).filter (fun j : ℕ => 1 ≤ j ∧
        sInf ((fun t : ℝ≥0 => B t ω - B i₁ ω) '' {t | (j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j}) ≤
          7 * c * L)).card : ℕ) : ℕ∞) ≤ ((⌈s * r' ^ 2⌉₊ + 1 : ℕ) : ℕ∞) := by
      refine hle.trans ?_
      push_cast
      exact add_le_add hnot le_rfl
    have h5 := Nat.cast_le.1 h4
    have h6 : (((Finset.Icc i₁ i₂).filter (fun j : ℕ => 1 ≤ j ∧
        sInf ((fun t : ℝ≥0 => B t ω - B i₁ ω) '' {t | (j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j}) ≤
          7 * c * L)).card : ℝ) ≤ (⌈s * r' ^ 2⌉₊ : ℝ) + 1 := by exact_mod_cast h5
    have h7 := Nat.ceil_lt_add_one (show 0 ≤ s * r' ^ 2 by rw [hsr]; linarith)
    linarith
  have hP : P {ω | ¬ Cond3 n c (B · ω)} ≤ ENNReal.ofReal ((n : ℝ) * D) := by
    calc P {ω | ¬ Cond3 n c (B · ω)} ≤ P (⋃ i₁ ∈ Finset.range n, E i₁) := measure_mono_ae hcov
      _ ≤ ∑ i₁ ∈ Finset.range n, P (E i₁) := measure_biUnion_finset_le _ _
      _ ≤ (Finset.range n).card • ENNReal.ofReal D := Finset.sum_le_card_nsmul _ _ _ (fun i _ => hEb i)
      _ = ENNReal.ofReal ((n : ℝ) * D) := by
        rw [Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg n),
          ENNReal.ofReal_natCast]
  have hfinal : (n : ℝ) * D ≤ a₀ * Real.exp κ * (n : ℝ) ^ (-p) := by
    have h1 : (n : ℝ) * (n : ℝ) ^ (-(κ * c)) ≤ (n : ℝ) ^ (-p) := by
      have : (n : ℝ) * (n : ℝ) ^ (-(κ * c)) = (n : ℝ) ^ (1 + -(κ * c)) := by
        rw [Real.rpow_add hnpos, Real.rpow_one]
      rw [this]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : 0 ≤ a₀ * Real.exp κ := by positivity
    calc (n : ℝ) * D = a₀ * Real.exp κ * ((n : ℝ) * (n : ℝ) ^ (-(κ * c))) := by rw [hD]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hP.trans (ENNReal.ofReal_le_ofReal hfinal))

end

end DirectedUST.Infrastructure.Brownian
