/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import DirectedUST.Frozen.Probability.GoodEvent
public import DirectedUST.Frozen.Probability.IsCouplingSeq
public import DirectedUST.Frozen.Probability.KMTMoment
public import DirectedUST.Internal.Lemma73.Cond1
public import DirectedUST.Internal.Lemma73.Cond2
public import DirectedUST.Internal.Lemma73.Cond3

/-!
# Provider for `DirectedUST.lemma_7_3`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Lemma_7_3.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The good event is the conjunction of `Cond1` (`Lemma73/Cond1.lean`, exponential Chebyshev from
`KMTMoment`, needs `c ≥ 10 (b₁ + p) / b₀`), `Cond2` (`Lemma73/Cond2.lean`, union over unit cells of
the Gaussian oscillation tail) and `Cond3` for both coordinates (`Lemma73/Cond3.lean`, from
`cond3_prob` through the extension of a Brownian motion on `[0, n]`).  The constant is
`c₀ = max (c₃, 1, 10 (b₁ + p) / b₀)`; small `n` is absorbed in the `O`-constant.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

theorem lemma_7_3 (b₀ b₁ : ℝ) (hb₀ : 0 < b₀) (p : ℝ) (hp : 0 < p) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool) (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      IsCouplingSeq P Z S L R → KMTMoment P Z S L R b₀ b₁ →
      ∀ c : ℝ, c₀ ≤ c →
        (fun n : ℕ => (P n).real {ω | ¬ GoodEvent n c (Z n ω) (S n ω) (L n · ω) (R n · ω)})
          =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := by
  obtain ⟨c₃, hc₃, h3⟩ := cond3_prob_on p hp
  obtain ⟨C₂, h2⟩ := cond2_prob p
  refine ⟨max c₃ (max 1 (10 * (b₁ + p) / b₀)), lt_max_of_lt_left hc₃, ?_⟩
  intro Ω _ P Z S L R hC hK c hc
  have hc₃c : c₃ ≤ c := le_trans (le_max_left _ _) hc
  have hc₁c : 10 * (b₁ + p) / b₀ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨C₃, h3'⟩ := h3 c hc₃c
  obtain ⟨C₁, h1⟩ := cond1_prob b₀ b₁ hb₀ p hC hK c hc₁c
  have : ∀ n, IsProbabilityMeasure (P n) := hC.prob
  refine IsBigO.of_bound (C₁ + C₂ + C₃ + C₃) ?_
  filter_upwards [h1, eventually_ge_atTop 2] with n hn1 hn2
  have hsub : {ω | ¬ GoodEvent n c (Z n ω) (S n ω) (L n · ω) (R n · ω)} ⊆
      ({ω | ¬ Cond1 n c (Z n ω) (S n ω) (L n · ω) (R n · ω)} ∪ {ω | ¬ Cond2 n (L n · ω) (R n · ω)}) ∪
      ({ω | ¬ Cond3 n c (L n · ω)} ∪ {ω | ¬ Cond3 n c (R n · ω)}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, goodEvent_iff, not_and_or] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ (-p) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hb2 := h2 (P n) (L n) (R n) n hn2 (hC.hL n) (hC.hR n)
  have hb3L := h3' (P n) (L n) n hn2 (hC.hL n)
  have hb3R := h3' (P n) (R n) n hn2 (hC.hR n)
  rw [Real.norm_of_nonneg (measureReal_nonneg), Real.norm_of_nonneg hn0]
  calc _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
    _ ≤ (C₁ * (n : ℝ) ^ (-p) + C₂ * (n : ℝ) ^ (-p)) + (C₃ * (n : ℝ) ^ (-p) + C₃ * (n : ℝ) ^ (-p)) :=
        add_le_add (add_le_add hn1 hb2) (add_le_add hb3L hb3R)
    _ = _ := by ring

end DirectedUST.Internal

end

end
