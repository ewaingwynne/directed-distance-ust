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

/-!
# The two points `i < j` of `ℤ` are joined by an arc of the infinite arc diagram of the walk `S : ℤ → ℤ` (equati
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The two points `i < j` of `ℤ` are joined by an arc of the infinite arc diagram of the walk
`S : ℤ → ℤ` (equation (7.7), `Universality.tex` Section 7.1, `paper.txt:L4455-4485`):
`S(i-1) = S(j) < min_{i ≤ k ≤ j-1} S(k)`. -/
def IsMeandricArc (S : ℤ → ℤ) (i j : ℤ) : Prop :=
  i < j ∧ S (i - 1) = S j ∧ ∀ k, i ≤ k → k ≤ j - 1 → S j < S k

end DirectedUST

end

end
