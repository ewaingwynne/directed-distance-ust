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
# Two-sided planar Brownian motion (Def 1.11)
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- **Two-sided planar Brownian motion** (Def 1.11, `paper.txt:L598-604`: `Z = (L, R)` with `L`, `R` independent
bi-infinite Brownian motions, `L(0) = R(0) = 0`): the four one-sided paths `t ↦ L(t)`, `t ↦ L(-t)`, `t ↦ R(t)`,
`t ↦ R(-t)` on `ℝ≥0` are Brownian motions, and they are independent as elements of `ℝ≥0 → ℝ`.  The index
`(c, s) : Bool × Bool` selects `L` (`c = true`) or `R`, and forward time (`s = true`) or backward time. -/
structure IsTwoSidedPlanarBM {Ω : Type*} [MeasurableSpace Ω] (L R : ℝ → Ω → ℝ)
    (P : Measure Ω) : Prop where
  brownian : ∀ (c s : Bool), IsBrownianReal
    (fun (t : ℝ≥0) ω => (if c then L else R) (if s then (t : ℝ) else -(t : ℝ)) ω) P
  indep : iIndepFun (fun (i : Bool × Bool) ω (t : ℝ≥0) =>
    (if i.1 then L else R) (if i.2 then (t : ℝ) else -(t : ℝ)) ω) P

end DirectedUST

end

end
