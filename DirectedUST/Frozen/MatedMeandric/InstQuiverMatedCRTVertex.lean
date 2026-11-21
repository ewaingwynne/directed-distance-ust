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
public import DirectedUST.Frozen.MatedMeandric.MatedCond
public import DirectedUST.Frozen.MatedMeandric.MatedCRTVertex

/-!
# The directed induced `√2`-mated-CRT map `(G_{lo,hi}, E_{G_{lo,hi}})` of a pair `(L, R)` of paths (Definition 1
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The directed induced `√2`-mated-CRT map `(G_{lo,hi}, E_{G_{lo,hi}})` of a pair `(L, R)` of paths
(Definition 1.11, `paper.txt:L598-640`) as a quiver: an arrow `a → b` (`a < b`) for each of the two
conditions of (1.11) that holds (`e = 0`: the condition for `L`; `e = 1`: for `R`); the orientation
goes from the smaller to the larger point and parallel edges give parallel arrows. -/
instance instQuiverMatedCRTVertex (L R : ℝ → ℝ) (lo hi : ℤ) : Quiver (MatedCRTVertex L R lo hi) where
  Hom a b := {e : Fin 2 // a.val < b.val ∧ (e = 0 → matedCond L a.val b.val) ∧
    (e = 1 → matedCond R a.val b.val)}

end DirectedUST

end

end
