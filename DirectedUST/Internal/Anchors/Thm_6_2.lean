/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import DirectedUST.Frozen.Walk.Step
public import DirectedUST.Frozen.MullinMap.MullinVertex
public import DirectedUST.Frozen.MullinMap.InstQuiverMullinVertex
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Frozen.Probability.UstWalkLaw
public import DirectedUST.Frozen.Probability.SdpE
public import DirectedUST.Internal.Section6.UstTail
public import DirectedUST.Infrastructure.LimitTheory.Absorb

/-!
# Provider for `DirectedUST.thm_6_2`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Thm_6_2.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Proof (`paper.txt:L3809-3820`): `ust_tail_poly` (conditioning on `E_n` costs `n^5` by the Dyck-shuffle
count `ust_count_lower`; reduction to pairs `u_i, u_j`, `i ≤ j`, through `u_0 = u_{2n}` and
surjectivity of `t ↦ u_t`; `sec6_tail_prefix` at length `2n`), then `absorb_poly`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

theorem thm_6_2 : ∃ c₅ c₆ : ℝ, 0 < c₅ ∧ 0 < c₆ ∧ ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C →
    (ustWalkLaw n).real {w | ∃ x y : MullinVertex (List.ofFn w),
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) ≤ sdpE x y} ≤
      c₅ * Real.exp (-(c₆ * C ^ (3 / 4 : ℝ))) := by
  obtain ⟨c, c', hc, hc', htail⟩ := ust_tail_poly
  obtain ⟨c₅, c₆, h5, h6, habs⟩ :=
    DirectedUST.Infrastructure.LimitTheory.absorb_poly c c' hc hc' 10
  refine ⟨c₅, c₆, h5, h6, ?_⟩
  let P : ℕ → ℝ → ℝ := fun n C =>
    (ustWalkLaw n).real {w | ∃ x y : MullinVertex (List.ofFn w),
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) ≤ sdpE x y}
  have hP1 : ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C → P n C ≤ 1 := by
    intro n hn C _
    have := ustWalkLaw_isProb (show 1 ≤ n by omega)
    exact measureReal_le_one
  exact habs P hP1 (fun n hn C hC => htail n hn C hC)

end DirectedUST.Internal
