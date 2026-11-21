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
public import DirectedUST.Frozen.MullinMap.MMap
public import DirectedUST.Frozen.MullinMap.MMap_size
public import DirectedUST.Frozen.MullinMap.MMap_encodingWalk
public import DirectedUST.Frozen.MullinMap.MMap_IsMullin
public import DirectedUST.Frozen.MullinMap.MMap_Iso
public import DirectedUST.Frozen.MullinMap.MullinMap
import DirectedUST.Internal.Anchors.Prop_2_7

/-!
# Proposition 2.7 (`paper.txt:L1112-1134`; ruling AUTO-1, with the simple-path repair AUTO-3): `f₂ ∘ f₁` maps ev
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- Proposition 2.7 (`paper.txt:L1112-1134`; ruling AUTO-1, with the simple-path repair AUTO-3): `f₂ ∘ f₁` maps every
walk to an intrinsic Mullin map of the same size with `f₃ ∘ f₂ ∘ f₁ = id`, and every intrinsic Mullin map (over any
dart type) has an encoding walk of length its size and is isomorphic to `f₂ (f₁ (f₃ m))`; so `f₁`, `f₂`, `f₃` are
bijections between walks of length `n`, Mullin triangulations of size `n` and isomorphism classes of Mullin maps of
size `n`; the encoding walk is invariant under isomorphism (the third conjunct: `f₃` is well defined on
isomorphism classes, so `f₂ ∘ f₁` is injective up to isomorphism). -/
theorem prop_2_7 :
    (∀ xs : List Step, (mullinMap xs).IsMullin ∧ (mullinMap xs).size = xs.length ∧
      (mullinMap xs).encodingWalk = xs) ∧
    (∀ (D : Type) [DecidableEq D] (m : MMap D), m.IsMullin →
      m.encodingWalk.length = m.size ∧ MMap.Iso m (mullinMap m.encodingWalk)) ∧
    (∀ (D D' : Type) [DecidableEq D] [DecidableEq D'] (m : MMap D) (m' : MMap D'),
      m.IsMullin → m'.IsMullin → MMap.Iso m m' → m.encodingWalk = m'.encodingWalk) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact DirectedUST.Internal.prop_2_7
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end DirectedUST

end

end
-- FROZEN_ANCHOR_SUFFIX_END
