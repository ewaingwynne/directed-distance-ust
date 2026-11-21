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
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Frozen.Probability.UniformWalk
public import DirectedUST.Frozen.Probability.UniformSignPair
public import DirectedUST.Frozen.Brownian.IsBrownianRealOn

/-!
# A sequence of couplings of `Z|[0,n]` (a simple random walk on `ℤ²`), `Z̃|[0,n]` (a pair of independent simple 
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- A sequence of couplings of `Z|[0,n]` (a simple random walk on `ℤ²`), `Z̃|[0,n]` (a pair of independent simple
random walks on `ℤ`) and `B|[0,n]` (a planar Brownian motion `(L, R)`), labelled by `n ∈ ℤ₊`
(Proposition 7.2, `paper.txt:L4506-4530`): the `n`-th coupling lives on a probability space `(Ω n, P n)` carrying the
steps `Z n` and `S n` (laws `uniformWalk n` and the product of `uniformSignPair`) and two coordinates
`L n`, `R n` which are Brownian on `[0,n]` and independent as paths on `[0,n]` (the source couples only `B|[0,n]`).  The coupling is not required to be an independent product. -/
structure IsCouplingSeq {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool)
    (L R : ∀ n, ℝ≥0 → Ω n → ℝ) : Prop where
  prob : ∀ n, IsProbabilityMeasure (P n)
  hZ : ∀ n, HasLaw (Z n) (uniformWalk n) (P n)
  hS : ∀ n, HasLaw (S n) (Measure.pi fun _ : Fin n => uniformSignPair) (P n)
  hL : ∀ n : ℕ, IsBrownianRealOn (n : ℝ≥0) (L n) (P n)
  hR : ∀ n : ℕ, IsBrownianRealOn (n : ℝ≥0) (R n) (P n)
  hLR : ∀ n : ℕ, IndepFun (fun ω (t : Set.Icc (0 : ℝ≥0) (n : ℝ≥0)) => L n t ω)
    (fun ω (t : Set.Icc (0 : ℝ≥0) (n : ℝ≥0)) => R n t ω) (P n)

end DirectedUST

end

end
