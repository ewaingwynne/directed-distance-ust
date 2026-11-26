/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Thm110.Assembly
public import DirectedUST.Frozen.Anchors.Thm_6_1
public import DirectedUST.Frozen.Anchors.Thm_6_4

/-!
# Provider for `DirectedUST.thm_1_10`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Thm_1_10.lean`.

Theorem 1.10: `thm_1_10_of_scales` (`Internal/Thm110/Assembly.lean`: the uniform meandric system as the sign
law conditioned on a Dyck pair, one-window bounds from the KMT coupling of Prop 7.2 and Prop 7.1, the union
bound over windows and the Markov blocks), with the hypotheses discharged by the sealed `thm_6_1`, `thm_6_4`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

theorem thm_1_10 (p : ℝ) (hp : 0 < p) :
    (fun n : ℕ => (uniformMeandricSystem n).real {M | ¬ (
        (∃ a b : MeandricPoint M, a.pt ≤ b.pt ∧
          ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤ sdpE a b) ∧
        (∀ a b : MeandricPoint M, a.pt ≤ b.pt →
          sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) :=
  Thm110.thm_1_10_of_scales DirectedUST.thm_6_1 DirectedUST.thm_6_4 p hp

end DirectedUST.Internal

end

end
