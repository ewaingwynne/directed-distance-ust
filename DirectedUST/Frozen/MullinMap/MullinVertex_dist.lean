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
public import DirectedUST.Frozen.Triangulation.MullinTriangulation
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_ofWalk
public import DirectedUST.Frozen.MullinMap.MullinVertex
public import DirectedUST.Frozen.MullinMap.InstQuiverMullinVertex

/-!
# The directed distance `sdp` between two vertex ids of the directed Mullin map of `xs`, as a natural number, `n
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The directed distance `sdp` between two vertex ids of the directed Mullin map of `xs`, as a
natural number, `none` if it is infinite (no directed path) or an id is not a vertex: the distance
function used to define geodesic arrows (`DirectedDistances.sdp` of `MullinVertex`). Source: `paper.txt:L239-260`. -/
def MullinVertex.dist (xs : List Step) (a b : ℕ) : Option ℕ :=
  if ha : a = 0 ∨ (MullinTriangulation.ofWalk xs).vred[a]? = some true then
    if hb : b = 0 ∨ (MullinTriangulation.ofWalk xs).vred[b]? = some true then
      (if DirectedDistances.sdp (⟨a, ha⟩ : MullinVertex xs) ⟨b, hb⟩ = ⊤ then none
       else some (DirectedDistances.sdp (⟨a, ha⟩ : MullinVertex xs) ⟨b, hb⟩).toNat)
    else none
  else none

end DirectedUST

end

end
