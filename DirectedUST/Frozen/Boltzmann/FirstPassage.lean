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
public import DirectedUST.Frozen.Walk.PrefixList
public import DirectedUST.Frozen.Boltzmann.TauOf
public import DirectedUST.Frozen.Boltzmann.EEvent

/-!
# The walks `w` of length `n` that are the prefix `Z|[0,τ-1]` of some walk with `τ = n + 1` on `E_{ℓ,r}` (first-
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

open Classical in
/-- The walks `w` of length `n` that are the prefix `Z|[0,τ-1]` of some walk with `τ = n + 1` on `E_{ℓ,r}`
(first-passage walks, Lemma 2.18, `paper.txt:L1603-1640`). -/
def FirstPassage (ℓ r : ℕ) : Set (List Step) :=
  {w | ∃ ω ∈ EEvent ℓ r, tauOf ω = ((w.length + 1 : ℕ) : ℕ∞) ∧ prefixList ω w.length = w}

end DirectedUST

end

end
