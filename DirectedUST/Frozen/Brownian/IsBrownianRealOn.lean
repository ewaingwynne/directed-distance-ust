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
# Brownian motion on [0,T] (premise of Prop 7.2's couplings)
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- `IsBrownianReal` restricted to the time interval `[0,T]`: the finite-dimensional laws at times `t ≤ T` are those of
Brownian motion and the paths are a.s. continuous on `[0,T]` (the marginal premise of the couplings of Proposition 7.2,
`paper.txt:L4506-4530`, which only see `B|[0,n]`). -/
structure IsBrownianRealOn {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) : Prop where
  hasLaw : ∀ I : Finset ℝ≥0, (∀ t ∈ I, t ≤ T) →
    HasLaw (fun ω => I.restrict (B · ω)) (BrownianReal.projectiveFamily I) P
  cont : ∀ᵐ ω ∂P, ContinuousOn (B · ω) {t | t ≤ T}

end DirectedUST

end

end
