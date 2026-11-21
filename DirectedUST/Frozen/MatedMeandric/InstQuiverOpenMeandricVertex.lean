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
public import DirectedUST.Frozen.MatedMeandric.InstQuiverMeandricPoint
public import DirectedUST.Frozen.MatedMeandric.IsMeandricArc
public import DirectedUST.Frozen.MatedMeandric.OpenMeandricVertex

/-!
# The directed induced open meandric system `(IMS_{lo,hi}, E_{IMS_{lo,hi}})` of a pair `(SL, SR)` of two-sided w
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The directed induced open meandric system `(IMS_{lo,hi}, E_{IMS_{lo,hi}})` of a pair
`(SL, SR)` of two-sided walks (equation (7.7), `paper.txt:L4455-4485`): the subgraph of the infinite
meandric system induced by `{lo+1, …, hi}`, with an arrow `a → b` (`a < b`) for each of the three
kinds of edges joining them: the segment `[a, a+1]` (kind `0`), an upper arc (`SL`, kind `1`), a lower
arc (`SR`, kind `2`). -/
instance instQuiverOpenMeandricVertex (SL SR : ℤ → ℤ) (lo hi : ℤ) :
    Quiver (OpenMeandricVertex SL SR lo hi) where
  Hom a b := {e : Fin 3 // a.val < b.val ∧ (e = 0 → b.val = a.val + 1) ∧
    (e = 1 → IsMeandricArc SL a.val b.val) ∧ (e = 2 → IsMeandricArc SR a.val b.val)}

end DirectedUST

end

end
