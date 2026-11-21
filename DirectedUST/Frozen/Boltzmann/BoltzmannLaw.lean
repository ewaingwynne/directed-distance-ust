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
public import DirectedUST.Frozen.Boltzmann.InstMeasurableSpaceListStep
public import DirectedUST.Frozen.Boltzmann.BoltzWeight
public import DirectedUST.Frozen.Boltzmann.BoltzC

/-!
# The Boltzmann law of parameter `(ℓ,r)` on the encoding walks of Mullin maps (Definition 2.17, `paper.txt:L1579
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

open ENNReal in
/-- The Boltzmann law of parameter `(ℓ,r)` on the encoding walks of Mullin maps (Definition 2.17,
`paper.txt:L1579-1600`): the probability of `w` is `4^{-|w|} 1{w ∈ A_{ℓ,r}} / C_{ℓ,r}`. -/
def boltzmannLaw (ℓ r : ℕ) : MeasureTheory.Measure (List Step) :=
  (boltzC ℓ r)⁻¹ • MeasureTheory.Measure.sum fun w => boltzWeight ℓ r w • MeasureTheory.Measure.dirac w

end DirectedUST

end

end
