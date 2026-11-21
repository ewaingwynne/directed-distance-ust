/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Lemma73.Extension
public import DirectedUST.Infrastructure.Brownian.Cond3

/-!
# Condition (3) of `E^n(c)` for a Brownian motion given on `[0, n]` only (Lemma 7.3)

`cond3_prob_on` transfers `cond3_prob` (stated for `IsBrownianReal`) to a coordinate that is
Brownian only on `[0, n]`, through the extension `extB` of `Extension.lean`.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

open DirectedUST.Infrastructure.Brownian

@[expose] public section

theorem cond3_prob_on (p : ℝ) (hp : 0 < p) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∃ C : ℝ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ≥0 → Ω → ℝ) (n : ℕ), 2 ≤ n → IsBrownianRealOn (n : ℝ≥0) B P →
          P.real {ω | ¬ Cond3 n c (B · ω)} ≤ C * (n : ℝ) ^ (-p) := by
  obtain ⟨c₀, hc₀, h⟩ := cond3_prob p hp
  refine ⟨c₀, hc₀, fun c hc => ?_⟩
  obtain ⟨C, hC⟩ := h c hc
  refine ⟨C, fun {Ω} _ P _ B n hn hB => ?_⟩
  have hext := hC (P.prod wMeasure) (extB n B) (isBrownianReal_extB hB) n hn
  have hsub : Prod.fst ⁻¹' {ω | ¬ Cond3 n c (B · ω)} ⊆
      {ω | ¬ Cond3 n c (extB n B · ω)} := by
    intro ω hω h3
    refine hω (cond3_congr (fun t ht => ?_) h3)
    exact extB_of_le (by exact_mod_cast ht) ω
  refine le_trans ?_ hext
  rw [Measure.real, Measure.real]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    ((measure_le_prod_preimage_fst wMeasure P _).trans (measure_mono hsub))

end

end DirectedUST.Internal
