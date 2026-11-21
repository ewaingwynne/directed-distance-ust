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
public import DirectedUST.Frozen.Walk.WalkAt
public import DirectedUST.Frozen.Boltzmann.TauOf

/-!
# The event `E_{ℓ,r} = {τ < ∞, L(τ-1) = -ℓ, R(τ) = -r}` of equation (2.21) (`paper.txt:L1603-1640`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The event `E_{ℓ,r} = {τ < ∞, L(τ-1) = -ℓ, R(τ) = -r}` of equation (2.21) (`paper.txt:L1603-1640`). -/
def EEvent (ℓ r : ℕ) : Set (ℕ → Step) :=
  {ω | ∃ n : ℕ, tauOf ω = n ∧ (walkAt ω (n - 1)).1 = -(ℓ : ℤ) ∧ (walkAt ω n).2 = -(r : ℤ)}

end DirectedUST

end

end
