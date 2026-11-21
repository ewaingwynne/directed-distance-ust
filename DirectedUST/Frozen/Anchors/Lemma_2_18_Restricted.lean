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
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Frozen.Probability.WalkLaw
public import DirectedUST.Frozen.Boltzmann.TauOf
public import DirectedUST.Frozen.Boltzmann.EEvent
public import DirectedUST.Frozen.Boltzmann.FirstPassageWeight
public import DirectedUST.Frozen.Boltzmann.BoltzmannLawFirst
import DirectedUST.Internal.Anchors.Lemma_2_18_Restricted

/-!
# Lemma 2.18 (`paper.txt:L1603-1640`), candidate (B) (erratum E1): the true τ-statement for all `ℓ, r`: `E_{ℓ,r}
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- Lemma 2.18 (`paper.txt:L1603-1640`), candidate (B) (erratum E1): the true τ-statement for all `ℓ, r`: `E_{ℓ,r}` has
positive probability, the conditional law of `Z|[0,τ-1]` given `E_{ℓ,r}` is the Boltzmann law restricted to first-passage
walks, and `4 P[E_{ℓ,r}]` is the total mass of the restricted weights. -/
theorem lemma_2_18_restricted (ℓ r : ℕ) :
    walkLaw (EEvent ℓ r) ≠ 0 ∧
    (walkLaw[| EEvent ℓ r]).map (fun ω => prefixList ω ((tauOf ω).toNat - 1)) = boltzmannLawFirst ℓ r ∧
    4 * walkLaw (EEvent ℓ r) = ∑' w : List Step, firstPassageWeight ℓ r w :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact DirectedUST.Internal.lemma_2_18_restricted ℓ r
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end DirectedUST

end

end
-- FROZEN_ANCHOR_SUFFIX_END
