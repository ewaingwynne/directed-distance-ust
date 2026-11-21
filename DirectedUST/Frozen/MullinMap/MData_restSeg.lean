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
public import DirectedUST.Frozen.Triangulation.IterList
public import DirectedUST.Frozen.MullinMap.MData
public import DirectedUST.Frozen.MullinMap.MData_phi

/-!
# The boundary segment of the external face clockwise from `C²` to `C¹` (the whole boundary cycle if `C¹ = C²`):
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The boundary segment of the external face clockwise from `C²` to `C¹` (the whole boundary cycle
if `C¹ = C²`): the part of `∂M̄` that carries all the half edges (`paper.txt:L1066-1077`). -/
def MData.restSeg {D : Type} [DecidableEq D] (m : MData D) : List D :=
  let st := iterList m.phi (m.dom.length + 1) m.c2
  let n := (((st.drop 1).take m.dom.length).takeWhile fun x => x ≠ m.c1).length
  st.take (n + 1)

end DirectedUST

end

end
