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
public import DirectedUST.Frozen.Walk.WalkPos

/-!
# The weight support `A_{ℓ,r}`: walks ending at the simultaneous running minimum `(-ℓ,-r)`, i.e. the encoding wa
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The weight support `A_{ℓ,r}`: walks ending at the simultaneous running minimum `(-ℓ,-r)`, i.e.
the encoding walks of the Mullin maps of Definition 2.17 (`paper.txt:L1579-1600`, proof of
Lemma 4.5): `w(len) = (-ℓ,-r)` with both coordinates never below their final value. -/
def IsA (ℓ r : ℕ) (w : List Step) : Prop :=
  (walkPos w).getLastD (0, 0) = (-(ℓ : ℤ), -(r : ℤ)) ∧
    ∀ p ∈ walkPos w, -(ℓ : ℤ) ≤ p.1 ∧ -(r : ℤ) ≤ p.2

end DirectedUST

end

end
