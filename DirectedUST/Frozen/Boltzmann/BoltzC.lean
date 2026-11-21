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
public import DirectedUST.Frozen.Walk.Step
public import DirectedUST.Frozen.Boltzmann.BoltzWeight

/-!
# The normalizing constant `C_{ℓ,r} = ∑_{w ∈ A_{ℓ,r}} 4^{-|w|}` of Definition 2.17 (the sum of the Boltzmann wei
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

open ENNReal in
/-- The normalizing constant `C_{ℓ,r} = ∑_{w ∈ A_{ℓ,r}} 4^{-|w|}` of Definition 2.17
(the sum of the Boltzmann weights over all encoding walks; never through the stopping time `τ`,
D1A-1: Lemma 2.18 is false for `ℓ ≥ 1`). Source: `paper.txt:L1579-1600`. -/
def boltzC (ℓ r : ℕ) : ℝ≥0∞ :=
  ∑' w : List Step, boltzWeight ℓ r w

end DirectedUST

end

end
