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
public import DirectedUST.Frozen.Triangulation.MullinTriangulation
public import DirectedUST.Frozen.Triangulation.MDart
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_sig
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_alp
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_inT
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_mdarts
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_sigInv
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_startM
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_endM
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_vidx
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_ebar
public import DirectedUST.Frozen.MullinMap.MData

/-!
# The literal Mullin map of a nonempty Mullin triangulation as intrinsic data (Definition 2.4, `paper.txt:L985-1
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The literal Mullin map of a nonempty Mullin triangulation as intrinsic data
(Definition 2.4, `paper.txt:L985-1013`): the darts `MullinTriangulation.mdarts`, `α̂`, `σ̂`, `σ̂⁻¹`,
`T`, the corners `C¹`, `C²` and the canonical marks `v̄`, `ē`. -/
def MullinTriangulation.toData (s : MullinTriangulation) : MData MDart where
  dom := s.mdarts
  alp := s.alp
  sig := s.sig
  sigInv := s.sigInv
  tree := s.inT
  c1 := s.startM
  c2 := s.endM
  vidx := s.vidx
  ebar := s.ebar

end DirectedUST

end

end
