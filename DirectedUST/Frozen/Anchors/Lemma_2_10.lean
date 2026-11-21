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
public import DirectedUST.Frozen.Triangulation.MDart
public import DirectedUST.Frozen.MullinMap.MData
public import DirectedUST.Frozen.MullinMap.MMap
public import DirectedUST.Frozen.MullinMap.MData_IsUnmarkedIso
public import DirectedUST.Frozen.MullinMap.MMap_UnmarkedIso
public import DirectedUST.Frozen.MullinMap.MMap_vIdx
public import DirectedUST.Frozen.MullinMap.MMap_eIdx
public import DirectedUST.Frozen.MullinMap.MMap_arcLen
public import DirectedUST.Frozen.MullinMap.MMap_halfCount
public import DirectedUST.Frozen.MullinMap.MullinMap
public import DirectedUST.Frozen.MullinMap.MData_orient
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Frozen.Probability.UniformWalk
import DirectedUST.Internal.Anchors.Lemma_2_10

/-!
# Lemma 2.10 (`paper.txt:L1204-1220`): for the uniform Mullin map `m_n` of size `n` (the Mullin map of the unifo
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- Lemma 2.10 (`paper.txt:L1204-1220`): for the uniform Mullin map `m_n` of size `n` (the Mullin map of the uniform walk
`uniformWalk n`), (1) the orientation `E_m` depends only on the unmarked data `(M̄, T, C¹, C²)`: an isomorphism of
unmarked data maps oriented darts to oriented darts; (2) conditionally on the isomorphism class of the unmarked data of
a walk `w₀`, the pair of indices of `(v̄, ē)` is uniform on `{0..|ba|} × {0..H}` (`|ba| + 1` vertices of the arc and `H`
half edges plus the empty mark), which is uniformity of each and independence of the two. -/
theorem lemma_2_10 (n : ℕ) :
    (∀ (w w' : Fin n → Step) (m m' : MData MDart), mullinMap (List.ofFn w) = .proper m →
      mullinMap (List.ofFn w') = .proper m' → ∀ f : MDart → MDart, MData.IsUnmarkedIso f m m' →
        ∀ d ∈ m.dom, (d ∈ m.orient ↔ f d ∈ m'.orient)) ∧
    (∀ (w₀ : Fin n → Step) (i j : ℕ), i ≤ (mullinMap (List.ofFn w₀)).arcLen →
      j ≤ (mullinMap (List.ofFn w₀)).halfCount →
        (uniformWalk n)[| {w | (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀))}]
            {w | (mullinMap (List.ofFn w)).vIdx = i ∧ (mullinMap (List.ofFn w)).eIdx = j} =
          ((((mullinMap (List.ofFn w₀)).arcLen + 1) * ((mullinMap (List.ofFn w₀)).halfCount + 1) : ℕ) : ℝ≥0∞)⁻¹) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact DirectedUST.Internal.lemma_2_10 n
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end DirectedUST

end

end
-- FROZEN_ANCHOR_SUFFIX_END
