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
public import DirectedUST.Frozen.MullinMap.MData_contour
public import DirectedUST.Frozen.MullinMap.MData_baSeg

/-!
# The orientation `E_m` of a Mullin map (Definition 2.9, `paper.txt:L1157-1204`), as the list of oriented darts:
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The orientation `E_m` of a Mullin map (Definition 2.9, `paper.txt:L1157-1204`), as the list of
oriented darts: both darts of a tree edge outside `ba`; the dart of `ba` along the clockwise boundary
for edges of `ba`; for a non-tree edge the dart crossed first by the contour exploration.  Half edges
are not oriented. -/
def MData.orient {D : Type} [DecidableEq D] (m : MData D) : List D :=
  let c := m.contour
  let ba := m.baSeg
  m.dom.filter fun x =>
    if m.tree x then (ba.contains x || !ba.contains (m.alp x))
    else m.alp x ≠ x && decide (c.idxOf x < c.idxOf (m.alp x))

end DirectedUST

end

end
