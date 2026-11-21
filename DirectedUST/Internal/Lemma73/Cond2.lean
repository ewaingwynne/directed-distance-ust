/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Lemma73.Cond1
public import DirectedUST.Infrastructure.Brownian.Oscillation

/-!
# Condition (7.11) of `E^n(c)` by a union over unit cells (Lemma 7.3)

`osc_coord_prob`: the oscillation of one Brownian coordinate (given only on `[0, n]`) over some unit
cell inside `[0, n]` exceeds `x` with probability at most `4 n e^{-x²/8}` (via the extension
`extB` and `bm_oscillation_tail`).  `cond2_prob`: the Euclidean oscillation exceeds `log n` with
probability `O(n^{-p})`, since `eucl ≤ |Δ L| + |Δ R|` and `(log n / 2)² / 8 = (log n)² / 32`.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

open DirectedUST.Infrastructure.Brownian

@[expose] public section

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {n : ℕ}

/-- One coordinate: the cells inside `[0,n]` carry oscillation `> x` with probability at most
`4 n e^{-x²/8}`. -/
lemma osc_coord_prob (hB : IsBrownianRealOn (n : ℝ≥0) B P) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ ∃ u v : ℝ≥0, (i : ℝ) - 1 ≤ u ∧ (u : ℝ) ≤ i ∧
        (i : ℝ) - 1 ≤ v ∧ (v : ℝ) ≤ i ∧ x < |B u ω - B v ω|} ≤
      n * (4 * Real.exp (-(x ^ 2 / 8))) := by
  have hext := isBrownianReal_extB hB
  set F : ℕ → Set (Ω × WSpace) := fun i => {ω | ∃ s t : ℝ≥0, (i : ℝ≥0) ≤ s ∧ s ≤ (i : ℝ≥0) + 1 ∧
      (i : ℝ≥0) ≤ t ∧ t ≤ (i : ℝ≥0) + 1 ∧ x < |extB n B s ω - extB n B t ω|} with hF
  have hsub : Prod.fst ⁻¹' {ω | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ ∃ u v : ℝ≥0, (i : ℝ) - 1 ≤ u ∧ (u : ℝ) ≤ i ∧
        (i : ℝ) - 1 ≤ v ∧ (v : ℝ) ≤ i ∧ x < |B u ω - B v ω|} ⊆ ⋃ i ∈ Finset.range n, F i := by
    rintro ω ⟨i, hi1, hin, u, v, hu1, hu2, hv1, hv2, h⟩
    simp only [Set.mem_iUnion, Finset.mem_range, hF, Set.mem_ofPred_eq]
    refine ⟨i - 1, by omega, u, v, ?_, ?_, ?_, ?_, ?_⟩
    · have : (((i - 1 : ℕ) : ℝ≥0) : ℝ) = (i : ℝ) - 1 := by
        rw [NNReal.coe_natCast, Nat.cast_sub hi1]; simp
      exact_mod_cast this ▸ hu1
    · have : (((i - 1 : ℕ) : ℝ≥0) + 1 : ℝ≥0) = (i : ℝ≥0) := by
        have h' : (i - 1) + 1 = i := by omega
        exact_mod_cast h'
      rw [this]; exact_mod_cast hu2
    · have : (((i - 1 : ℕ) : ℝ≥0) : ℝ) = (i : ℝ) - 1 := by
        rw [NNReal.coe_natCast, Nat.cast_sub hi1]; simp
      exact_mod_cast this ▸ hv1
    · have : (((i - 1 : ℕ) : ℝ≥0) + 1 : ℝ≥0) = (i : ℝ≥0) := by
        have h' : (i - 1) + 1 = i := by omega
        exact_mod_cast h'
      rw [this]; exact_mod_cast hv2
    · have hun : u ≤ (n : ℝ≥0) := by
        have : (u : ℝ) ≤ n := hu2.trans (by exact_mod_cast hin)
        exact_mod_cast this
      have hvn : v ≤ (n : ℝ≥0) := by
        have : (v : ℝ) ≤ n := hv2.trans (by exact_mod_cast hin)
        exact_mod_cast this
      rwa [extB_of_le hun, extB_of_le hvn]
  have hP : P {ω | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ ∃ u v : ℝ≥0, (i : ℝ) - 1 ≤ u ∧ (u : ℝ) ≤ i ∧
        (i : ℝ) - 1 ≤ v ∧ (v : ℝ) ≤ i ∧ x < |B u ω - B v ω|} ≤
      ENNReal.ofReal (n * (4 * Real.exp (-(x ^ 2 / 8)))) := by
    calc _ ≤ (P.prod wMeasure) (Prod.fst ⁻¹' _) := measure_le_prod_preimage_fst wMeasure P _
      _ ≤ (P.prod wMeasure) (⋃ i ∈ Finset.range n, F i) := measure_mono hsub
      _ ≤ ∑ i ∈ Finset.range n, (P.prod wMeasure) (F i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (4 * Real.exp (-(x ^ 2 / 8))) :=
          Finset.sum_le_sum fun i _ => bm_oscillation_tail _ _ hext (i : ℝ≥0) x hx
      _ = ENNReal.ofReal (n * (4 * Real.exp (-(x ^ 2 / 8)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hP

end


lemma eucl_le_abs_add (a b : ℝ × ℝ) : eucl a b ≤ |a.1 - b.1| + |a.2 - b.2| := by
  unfold eucl
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs (a.1 - b.1), sq_abs (a.2 - b.2), abs_nonneg (a.1 - b.1), abs_nonneg (a.2 - b.2)]

/-- Condition (2) (7.11) of `GoodEvent` fails with probability `O(n^{-p})`. -/
theorem cond2_prob (p : ℝ) :
    ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (L R : ℝ≥0 → Ω → ℝ) (n : ℕ), 2 ≤ n → IsBrownianRealOn (n : ℝ≥0) L P →
        IsBrownianRealOn (n : ℝ≥0) R P → P.real {ω | ¬ Cond2 n (L · ω) (R · ω)} ≤ C * (n : ℝ) ^ (-p) := by
  refine ⟨8 * Real.exp (8 * (1 + p) ^ 2), ?_⟩
  intro Ω _ P _ L R n hn hL hR
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set Lg : ℝ := Real.log n with hLg
  have hLg0 : 0 ≤ Lg := Real.log_nonneg (by linarith)
  set x : ℝ := Lg / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hsub : {ω | ¬ Cond2 n (L · ω) (R · ω)} ⊆
      {ω | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ ∃ u v : ℝ≥0, (i : ℝ) - 1 ≤ u ∧ (u : ℝ) ≤ i ∧
        (i : ℝ) - 1 ≤ v ∧ (v : ℝ) ≤ i ∧ x < |L u ω - L v ω|} ∪
      {ω | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ ∃ u v : ℝ≥0, (i : ℝ) - 1 ≤ u ∧ (u : ℝ) ≤ i ∧
        (i : ℝ) - 1 ≤ v ∧ (v : ℝ) ≤ i ∧ x < |R u ω - R v ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Cond2, not_forall, not_le] at hω
    obtain ⟨i, hi1, hin, u, v, hu1, hu2, hv1, hv2, h⟩ := hω
    have := eucl_le_abs_add (L u ω, R u ω) (L v ω, R v ω)
    simp only at this
    by_cases hl : x < |L u ω - L v ω|
    · exact Or.inl ⟨i, hi1, hin, u, v, hu1, hu2, hv1, hv2, hl⟩
    · refine Or.inr ⟨i, hi1, hin, u, v, hu1, hu2, hv1, hv2, ?_⟩
      push Not at hl
      linarith
  have h1 := osc_coord_prob hL hx0
  have h2 := osc_coord_prob hR hx0
  have hexp : (n : ℝ) * (4 * Real.exp (-(x ^ 2 / 8))) ≤
      4 * Real.exp (8 * (1 + p) ^ 2) * (n : ℝ) ^ (-p) := by
    have e1 : (n : ℝ) = Real.exp Lg := (Real.exp_log hnpos).symm
    have e2 : (n : ℝ) ^ (-p) = Real.exp (-p * Lg) := by
      rw [Real.rpow_def_of_pos hnpos, hLg]; ring_nf
    rw [e2]
    calc (n : ℝ) * (4 * Real.exp (-(x ^ 2 / 8))) = 4 * Real.exp (Lg + -(x ^ 2 / 8)) := by
          rw [Real.exp_add, ← e1]; ring
      _ ≤ 4 * Real.exp (8 * (1 + p) ^ 2 + -p * Lg) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
          rw [hx]; nlinarith [sq_nonneg (Lg - 16 * (1 + p))]
      _ = _ := by rw [Real.exp_add]; ring
  calc _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ ≤ (4 * Real.exp (8 * (1 + p) ^ 2) * (n : ℝ) ^ (-p)) + (4 * Real.exp (8 * (1 + p) ^ 2) * (n : ℝ) ^ (-p)) :=
        add_le_add hexp hexp
    _ = _ := by ring

end

end DirectedUST.Internal
