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

/-!
# The exponential-moment property (7.8) of a sequence of couplings (`paper.txt:L4579-4600`): for the two walks `
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The exponential-moment property (7.8) of a sequence of couplings (`paper.txt:L4579-4600`): for the two
walks `√2 Z` and `Z̃`, `E[exp(b₀ max_{j ≤ n} |· (j) - B(j)|)] ≤ C n^{b₁}` for all large `n`
(Lebesgue integral in `ℝ≥0∞`, so that a non-integrable moment does not satisfy it). -/
def KMTMoment {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool)
    (L R : ∀ n, ℝ≥0 → Ω n → ℝ) (b₀ b₁ : ℝ) : Prop :=
  (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
      eucl (Real.sqrt 2 * ((listWalkAt (List.ofFn (Z n ω)) j).1 : ℝ),
          Real.sqrt 2 * ((listWalkAt (List.ofFn (Z n ω)) j).2 : ℝ))
        (L n ((j : ℕ) : ℝ≥0) ω, R n ((j : ℕ) : ℝ≥0) ω))) ∂(P n) ≤ ENNReal.ofReal (C * (n : ℝ) ^ b₁)) ∧
  (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
      eucl ((signWalk (fun i => (S n ω i).1) j : ℝ), (signWalk (fun i => (S n ω i).2) j : ℝ))
        (L n ((j : ℕ) : ℝ≥0) ω, R n ((j : ℕ) : ℝ≥0) ω))) ∂(P n) ≤ ENNReal.ofReal (C * (n : ℝ) ^ b₁))

end DirectedUST

end

end
