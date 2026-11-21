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
public import DirectedUST.Frozen.Boltzmann.BoltzmannLaw
public import DirectedUST.Frozen.Boltzmann.FirstPassageWeight

/-!
# The Boltzmann law restricted to first-passage walks (the conditional law of Lemma 2.18 given `E_{ℓ,r}`, `paper
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The Boltzmann law restricted to first-passage walks (the conditional law of Lemma 2.18 given `E_{ℓ,r}`,
`paper.txt:L1603-1640`; it equals `boltzmannLaw ℓ r` for `ℓ = 0` only). -/
def boltzmannLawFirst (ℓ r : ℕ) : Measure (List Step) :=
  (∑' w : List Step, firstPassageWeight ℓ r w)⁻¹ •
    Measure.sum fun w => firstPassageWeight ℓ r w • Measure.dirac w

end DirectedUST

end

end
