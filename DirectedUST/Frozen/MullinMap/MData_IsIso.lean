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
public import DirectedUST.Frozen.MullinMap.MData_IsUnmarkedIso

/-!
# `f` is an isomorphism of Mullin data `m₁ → m₂`: an isomorphism of the unmarked data (`MData.IsUnmarkedIso`) pr
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- `f` is an isomorphism of Mullin data `m₁ → m₂`: an isomorphism of the unmarked data
(`MData.IsUnmarkedIso`) preserving also the marked index and the marked half edge (the isomorphism
notion of Proposition 2.7). Source: `paper.txt:L1112-1134`. -/
def MData.IsIso {D D' : Type} (f : D → D') (m₁ : MData D) (m₂ : MData D') : Prop :=
  MData.IsUnmarkedIso f m₁ m₂ ∧ m₁.vidx = m₂.vidx ∧ m₁.ebar.map f = m₂.ebar

end DirectedUST

end

end
