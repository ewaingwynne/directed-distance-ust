/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import DirectedUST.Frozen.Walk.Step
public import DirectedUST.Frozen.Walk.PrefixList
public import DirectedUST.Frozen.MullinMap.MullinVertex
public import DirectedUST.Frozen.MullinMap.InstQuiverMullinVertex
public import DirectedUST.Frozen.MullinMap.MullinVertex_u
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Frozen.Probability.WalkLaw
public import DirectedUST.Frozen.Probability.SdpE
public import DirectedUST.Internal.Section6.TailPrefix
public import DirectedUST.Infrastructure.LimitTheory.Absorb

/-!
# Provider for `DirectedUST.thm_6_1`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Thm_6_1.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Proof (B6, `paper.txt:L3797-3810`): apply `sec6_tail_prefix` at `C̃ = C (log n)²`, so that
`C̃^{3/4} = C^{3/4} (log n)^{3/2}` and `C̃ n^{1/3} = C n^{1/3} (log n)²`, and absorb the
polynomial prefactor `n⁵` with `absorb_poly`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

theorem thm_6_1 : ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧ ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C →
    walkLaw.real {ω | ∃ i j : Fin ((prefixList ω n).length + 1), i ≤ j ∧
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) ≤
          sdpE (MullinVertex.u (prefixList ω n) i) (MullinVertex.u (prefixList ω n) j)} ≤
      c₃ * Real.exp (-(c₄ * C ^ (3 / 4 : ℝ))) := by
  obtain ⟨c, c', hc, hc', htail⟩ := sec6_tail_prefix
  obtain ⟨c₃, c₄, h3, h4, habs⟩ :=
    DirectedUST.Infrastructure.LimitTheory.absorb_poly c c' hc hc' 5
  refine ⟨c₃, c₄, h3, h4, ?_⟩
  have hprob : IsProbabilityMeasure walkLaw := by unfold walkLaw; infer_instance
  let P : ℕ → ℝ → ℝ := fun n C =>
    walkLaw.real {ω | ∃ i j : Fin ((prefixList ω n).length + 1), i ≤ j ∧
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) ≤
          sdpE (MullinVertex.u (prefixList ω n) i) (MullinVertex.u (prefixList ω n) j)}
  have hP1 : ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C → P n C ≤ 1 := fun n _ C _ => measureReal_le_one
  refine habs P hP1 ?_
  intro n hn C hC
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have h := htail n (by omega) (C * (Real.log n) ^ 2) (by positivity)
  have hpow : (C * (Real.log n) ^ 2) ^ (3 / 4 : ℝ) =
      C ^ (3 / 4 : ℝ) * (Real.log n) ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num
  have hset : {ω : ℕ → Step | ∃ i j : Fin ((prefixList ω n).length + 1), i ≤ j ∧
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) ≤
          sdpE (MullinVertex.u (prefixList ω n) i) (MullinVertex.u (prefixList ω n) j)} =
      {ω | ∃ i j : Fin ((prefixList ω n).length + 1), i ≤ j ∧
        ENNReal.ofReal (C * (Real.log n) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ)) ≤
          sdpE (MullinVertex.u (prefixList ω n) i) (MullinVertex.u (prefixList ω n) j)} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [show C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2
      = C * (Real.log n) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) by ring]
  change walkLaw.real {ω : ℕ → Step | ∃ i j : Fin ((prefixList ω n).length + 1), i ≤ j ∧
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) ≤
          sdpE (MullinVertex.u (prefixList ω n) i) (MullinVertex.u (prefixList ω n) j)} ≤ _
  rw [hset]
  rw [hpow] at h
  calc _ ≤ _ := h
    _ = _ := by congr 2; ring

end DirectedUST.Internal

end
