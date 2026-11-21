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
public import DirectedUST.Frozen.MullinMap.MData

/-!
# `f` is an isomorphism of the unmarked data `(M̄, T, C¹, C²)` of two Mullin data: a bijection of the dart sets 
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- `f` is an isomorphism of the unmarked data `(M̄, T, C¹, C²)` of two Mullin data: a bijection of the
dart sets commuting with the rotation, the edge involution and the tree, preserving the two corners
(the marks `v̄`, `ē` are ignored; Lemma 2.10, `paper.txt:L1204`). -/
def MData.IsUnmarkedIso {D D' : Type} (f : D → D') (m₁ : MData D) (m₂ : MData D') : Prop :=
  Set.BijOn f {d | d ∈ m₁.dom} {d | d ∈ m₂.dom} ∧
  (∀ d ∈ m₁.dom, f (m₁.alp d) = m₂.alp (f d) ∧ f (m₁.sig d) = m₂.sig (f d) ∧
    m₂.tree (f d) = m₁.tree d) ∧
  f m₁.c1 = m₂.c1 ∧ f m₁.c2 = m₂.c2

end DirectedUST

end

end
