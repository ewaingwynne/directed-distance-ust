/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import DirectedUST.Frozen.Probability.IsCouplingSeq
public import DirectedUST.Frozen.Probability.KMTMoment
public import DirectedUST.Frozen.Probability.GoodEvent
import DirectedUST.Internal.Anchors.Lemma_7_3

/-!
# Lemma 7.3 (`paper.txt:L4579-4660`; [GHS20, Lemma 2.2]): for `b₀ > 0`, `b₁` and `p > 0` there is `c₀ > 0`, depe
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- Lemma 7.3 (`paper.txt:L4579-4660`; [GHS20, Lemma 2.2]): for `b₀ > 0`, `b₁` and `p > 0` there is `c₀ > 0`, depending only on
`(p, b₀, b₁)`, such that for every sequence of couplings with the exponential moment (7.8) and every `c ≥ c₀`,
`P_n[E^n(c)] = 1 - O_n(n^{-p})` (condition (3) counted inside `[0,n]`, ruling AUTO-10). -/
theorem lemma_7_3 (b₀ b₁ : ℝ) (hb₀ : 0 < b₀) (p : ℝ) (hp : 0 < p) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool) (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      IsCouplingSeq P Z S L R → KMTMoment P Z S L R b₀ b₁ →
      ∀ c : ℝ, c₀ ≤ c →
        (fun n : ℕ => (P n).real {ω | ¬ GoodEvent n c (Z n ω) (S n ω) (L n · ω) (R n · ω)})
          =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact DirectedUST.Internal.lemma_7_3 b₀ b₁ hb₀ p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end DirectedUST

end

end
-- FROZEN_ANCHOR_SUFFIX_END
