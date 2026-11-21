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
# Condition (3) of E^n (Lemma 7.3, (7.12)-(7.13))
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- Condition (3) of the event `E^n` of Proposition 7.2 / Lemma 7.3 for one coordinate `b`
(`paper.txt:L4560-4575`, (7.12)-(7.13)): for all `0 ≤ i₁ < i₂ ≤ n` with `inf_{[i₁,i₂]} (b - b(i₁)) ≥ -6c log n` and
`|b(i₂) - b(i₁)| ≤ 6c log n`, the number of unit cells `[j-1, j] ⊆ [0, n]` with `j ∈ [i₁, i₂]` on which
`inf (b - b(i₁)) ≤ 7c log n` is at most `c³ (log n)³` (cells inside `[0,n]`: ERRATA AUTO-10). -/
def Cond3 (n : ℕ) (c : ℝ) (b : ℝ≥0 → ℝ) : Prop :=
  ∀ i₁ i₂ : ℕ, i₁ < i₂ → i₂ ≤ n →
    (∀ t : ℝ≥0, (i₁ : ℝ) ≤ t → (t : ℝ) ≤ i₂ → -(6 * c * Real.log n) ≤ b t - b i₁) →
    |b i₂ - b i₁| ≤ 6 * c * Real.log n →
    (((Finset.Icc i₁ i₂).filter (fun j : ℕ => 1 ≤ j ∧
        sInf ((fun t : ℝ≥0 => b t - b i₁) '' {t | (j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j}) ≤
          7 * c * Real.log n)).card : ℝ)
      ≤ c ^ 3 * (Real.log n) ^ 3

end DirectedUST

end

end
