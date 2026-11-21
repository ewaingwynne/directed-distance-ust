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
public import DirectedUST.Frozen.Walk.PrefixList
public import DirectedUST.Frozen.Boltzmann.InstMeasurableSpaceListStep
public import DirectedUST.Frozen.Boltzmann.BoltzC
public import DirectedUST.Frozen.Boltzmann.BoltzmannLaw
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Frozen.Probability.WalkLaw
public import DirectedUST.Frozen.Boltzmann.TauOf
public import DirectedUST.Frozen.Boltzmann.EEvent
import DirectedUST.Internal.Anchors.Lemma_2_18

/-!
# Lemma 2.18 (`paper.txt:L1603-1640`), corrected (erratum E1, candidates (A) and (C)): the normalising constants
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- Lemma 2.18 (`paper.txt:L1603-1640`), corrected (erratum E1, candidates (A) and (C)): the normalising constants
`C_{ℓ,r}` of Definition 2.17 are positive and finite for all `ℓ, r`, and for `ℓ = 0` the printed statement holds:
`E_{0,r}` has positive probability, `C_{0,r} = 4 P[E_{0,r}]`, and the conditional law of the walk `Z|[0,τ-1]` (which
encodes the map `m`) given `E_{0,r}` is the Boltzmann law.  The printed statement is false for `ℓ ≥ 1`. -/
theorem lemma_2_18 :
    (∀ ℓ r : ℕ, 0 < boltzC ℓ r ∧ boltzC ℓ r < ⊤) ∧
    (∀ r : ℕ, walkLaw (EEvent 0 r) ≠ 0 ∧ boltzC 0 r = 4 * walkLaw (EEvent 0 r) ∧
      (walkLaw[| EEvent 0 r]).map (fun ω => prefixList ω ((tauOf ω).toNat - 1)) = boltzmannLaw 0 r) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact DirectedUST.Internal.lemma_2_18
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end DirectedUST

end

end
-- FROZEN_ANCHOR_SUFFIX_END
