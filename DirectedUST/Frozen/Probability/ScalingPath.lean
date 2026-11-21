/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.Sort
public import Mathlib.Data.ENat.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import DirectedDistances.DirectedPath.Extremal
public import DirectedDistances.Probability.WholeLineGlueLaw
public import DirectedDistances.Probability.SkorokhodFloorStep
public import DirectedUST.Frozen.Probability.KMTMoment

/-!
# The rescaled floor path `t ↦ k^{-2/3} X(⌊k t⌋)` of a function `X : ℤ → ℤ` as a cadlag path on `ℝ`, with `k` re
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The rescaled floor path `t ↦ k^{-2/3} X(⌊k t⌋)` of a function `X : ℤ → ℤ` as a cadlag path on `ℝ`, with `k`
replaced by `k + 1` so that the scale is positive (Theorem 1.6, `paper.txt:L454-462`). -/
def scalingPath (X : ℤ → ℤ) (k : ℕ) : DirectedDistances.Probability.WholeLineCadlag :=
  ⟨fun t => (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * (X ⌊((k + 1 : ℕ) : ℝ) * t⌋ : ℝ),
    DirectedDistances.Probability.floorStep_isCadlag (fun j => (X j : ℝ)) _ ((k + 1 : ℕ) : ℝ) (by positivity)⟩

end DirectedUST

end

end
