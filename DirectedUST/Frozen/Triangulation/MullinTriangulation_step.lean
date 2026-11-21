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
public import DirectedUST.Frozen.Walk.Step
public import DirectedUST.Frozen.Walk.Step_vec
public import DirectedUST.Frozen.Triangulation.EdgeColor
public import DirectedUST.Frozen.Triangulation.MullinTriangulation
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_dcol
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_pushL
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_popL
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_pushR
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_popR

/-!
# One step `j` of the Mullin procedure (Definition 2.1, `paper.txt:L792-860`): the colour of the top of the rele
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- One step `j` of the Mullin procedure (Definition 2.1, `paper.txt:L792-860`): the colour of the
top of the relevant stack decides between pushing a new triangle and popping.  The top of an empty
stack stands for `λ_0`, which is green, hence not red/blue (the `j = 1` convention). -/
def MullinTriangulation.step (s : MullinTriangulation) (j : ℕ) : Step → MullinTriangulation
  | .e1 => s.pushL j .red
  | .e2 => s.pushR j .blue
  | .n1 =>
    match s.lst with
    | p :: rest => if s.dcol p = .red then s.popL j p rest else s.pushL j .yellow
    | [] => s.pushL j .yellow
  | .n2 =>
    match s.rst with
    | q :: rest => if s.dcol q = .blue then s.popR j q rest else s.pushR j .purple
    | [] => s.pushR j .purple

end DirectedUST

end

end
