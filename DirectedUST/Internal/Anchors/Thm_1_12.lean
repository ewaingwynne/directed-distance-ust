/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Thm112.Assembly
public import DirectedUST.Frozen.Anchors.Thm_6_1
public import DirectedUST.Frozen.Anchors.Thm_6_4

/-!
# Provider for `DirectedUST.thm_1_12`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Thm_1_12.lean`.

Theorem 1.12: `thm_1_12_of_scales` (`Internal/Thm112/Assembly.lean`: countable-time events, the law
transfer to an arbitrary two-sided planar Brownian motion, one-window bounds from the coupling, the union
bound over windows and the Markov blocks), with the hypotheses discharged by the sealed `thm_6_1`, `thm_6_4`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

theorem thm_1_12 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L R : ℝ → Ω → ℝ) (hB : IsTwoSidedPlanarBM L R P) (p : ℝ) (hp : 0 < p) :
    (fun n : ℕ => P.real {ω | ¬ (
        (∃ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val ∧
          ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤ sdpE a b) ∧
        (∀ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val →
          sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) :=
  Thm112.thm_1_12_of_scales DirectedUST.thm_6_1 DirectedUST.thm_6_4 P L R hB p hp

end DirectedUST.Internal

end

end
