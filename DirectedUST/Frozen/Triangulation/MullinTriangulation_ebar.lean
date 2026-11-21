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
public import DirectedUST.Frozen.Triangulation.TTri
public import DirectedUST.Frozen.Triangulation.MullinTriangulation
public import DirectedUST.Frozen.Triangulation.DartRev
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_upperRight
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_triOf
public import DirectedUST.Frozen.Triangulation.MDart

/-!
# The marked half edge `ē`: the half edge of the last blue triangle incident to `∂t` when going clockwise from t
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The marked half edge `ē`: the half edge of the last blue triangle incident to `∂t` when going
clockwise from the active edge, i.e. of the blue-arc triangle nearest `λ_0`; `none` if there is no
blue triangle on the boundary (Definition 2.4, `paper.txt:L985-1013`). -/
def MullinTriangulation.ebar (s : MullinTriangulation) : Option MDart :=
  (s.upperRight.getLast?).bind fun q => (s.triOf (dartRev q)).map fun t => Sum.inr t.birth

end DirectedUST

end

end
