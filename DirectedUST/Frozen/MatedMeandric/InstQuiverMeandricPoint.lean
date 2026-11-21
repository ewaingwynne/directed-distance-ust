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
public import DirectedUST.Frozen.MatedMeandric.ArcDiagram
public import DirectedUST.Frozen.MatedMeandric.MeandricSystem
public import DirectedUST.Frozen.MatedMeandric.MeandricPoint

/-!
# The directed meandric system `(MS_n, E_{MS_n})` (Definition 1.9, `paper.txt:L556-575`) as a quiver on the poin
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The directed meandric system `(MS_n, E_{MS_n})` (Definition 1.9, `paper.txt:L556-575`) as a
quiver on the points `{1, …, 2n}`: an arrow `a → b` with `a < b` for each of the three kinds of
edges joining them: the segment `[a, a+1]` (kind `0`), an arc of the upper diagram (kind `1`), an arc
of the lower diagram (kind `2`); parallel edges give parallel arrows. -/
instance instQuiverMeandricPoint {n : ℕ} (M : MeandricSystem n) : Quiver (MeandricPoint M) where
  Hom a b := {e : Fin 3 // a.pt < b.pt ∧ (e = 0 → b.pt.val = a.pt.val + 1) ∧
    (e = 1 → M.1.1 a.pt = b.pt) ∧ (e = 2 → M.2.1 a.pt = b.pt)}

end DirectedUST

end

end
