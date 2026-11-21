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
public import DirectedUST.Frozen.Probability.EvalAt

/-!
# `μ` is the law, on cadlag paths `[0,∞) → ℝ` started at `0`, of a strictly `α`-stable mean zero Lévy process wi
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- `μ` is the law, on cadlag paths `[0,∞) → ℝ` started at `0`, of a strictly `α`-stable mean zero Lévy process
with only upward jumps (Theorem 1.6, `paper.txt:L454-462`): independent increments over every finite partition,
stationary increments, strict stability `X_t =d t^{1/α} X_1`, non-degeneracy, integrable with zero mean, and almost
surely no negative jump (`leftLim ≤ value`). -/
structure IsStrictStableUpwardLevyLaw (α : ℝ) (μ : Measure DirectedDistances.Probability.CadlagLocalZero) : Prop where
  isProb : IsProbabilityMeasure μ
  indepIncr : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t →
    iIndepFun (fun (j : Fin n) (x : DirectedDistances.Probability.CadlagLocalZero) =>
      evalAt (t j.succ) x - evalAt (t j.castSucc) x) μ
  stationaryIncr : ∀ s h : ℝ, 0 ≤ s → 0 ≤ h →
    μ.map (fun x => evalAt (s + h) x - evalAt s x) = μ.map (evalAt h)
  strictlyStable : ∀ t : ℝ, 0 < t → μ.map (evalAt t) = μ.map (fun x => t ^ (1 / α) * evalAt 1 x)
  nondegenerate : μ {x | evalAt 1 x ≠ 0} ≠ 0
  meanZero : Integrable (evalAt 1) μ ∧ ∫ x, evalAt 1 x ∂μ = 0
  upwardJumps : ∀ᵐ x ∂μ, ∀ t : Set.Ici (0 : ℝ), Function.leftLim x.1.1 t ≤ x.1.1 t

end DirectedUST

end

end
