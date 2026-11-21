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
public import DirectedUST.Frozen.Walk.ListWalkAt
public import DirectedUST.Frozen.Probability.SignWalk
public import DirectedUST.Frozen.Probability.Eucl
public import DirectedUST.Frozen.Brownian.Cond3
public import DirectedUST.Frozen.Probability.KMTMoment

/-!
# The good event `E^n(c)` of Lemma 7.3, conditions (7.9)-(7.13) (`paper.txt:L4579-4660`; [GHS20, Lemma 2.2]): (1
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The good event `E^n(c)` of Lemma 7.3, conditions (7.9)-(7.13) (`paper.txt:L4579-4660`; [GHS20, Lemma 2.2]):
(1) for every integer `j ≤ n`, `|√2 Z(j) - B(j)|` and `|Z̃(j) - B(j)|` are at most `(c/10) log n` (Euclidean norm);
(2) for `i ∈ [1,n]` and `u, v ∈ [i-1,i]`, `|B(u) - B(v)| ≤ log n`; (3) `Cond3` for each of the two coordinates
(the count over the cells inside `[0,n]`, ruling AUTO-10). -/
def GoodEvent (n : ℕ) (c : ℝ) (z : Fin n → Step) (s : Fin n → Bool × Bool) (bl br : ℝ≥0 → ℝ) : Prop :=
  (∀ j : ℕ, j ≤ n →
      eucl (Real.sqrt 2 * ((listWalkAt (List.ofFn z) j).1 : ℝ), Real.sqrt 2 * ((listWalkAt (List.ofFn z) j).2 : ℝ))
          (bl j, br j) ≤ c / 10 * Real.log n ∧
      eucl ((signWalk (fun i => (s i).1) j : ℝ), (signWalk (fun i => (s i).2) j : ℝ)) (bl j, br j) ≤
        c / 10 * Real.log n) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ u v : ℝ≥0, (i : ℝ) - 1 ≤ u → (u : ℝ) ≤ i → (i : ℝ) - 1 ≤ v → (v : ℝ) ≤ i →
      eucl (bl u, br u) (bl v, br v) ≤ Real.log n) ∧
  Cond3 n c bl ∧ Cond3 n c br

end DirectedUST

end

end
