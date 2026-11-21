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
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_u
public import DirectedUST.Frozen.Triangulation.MDart
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_sig
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_alp
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_mdarts
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_startM
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_endM
public import DirectedUST.Frozen.Triangulation.IterList
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_firstIn
public import DirectedUST.Frozen.Geodesic.GeodesicArrows

/-!
# The leftmost directed geodesic from `x¹ = u_0` to `x² = u_n` of the directed Mullin map of `xs`, for the dista
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The leftmost directed geodesic from `x¹ = u_0` to `x² = u_n` of the directed Mullin map of `xs`,
for the distance function `dist`, in the literal form of Definition 2.14 (`paper.txt:L1450-1470`): the
clockwise boundary arc, from the corner `C¹` to the corner `C²`, of the union of all directed
geodesics from `u_0` to `u_n` (restricting the rotation `σ̂` to the geodesic arrows and their reverses
and following the face permutation), as its list of arrows; the empty list when `u_0 = u_n` (the union
is a single vertex).  `none` if there is no directed path from `u_0` to `u_n`.  No greedy rule is
involved: "greedy = boundary arc" is a lemma, not part of the definition. -/
def leftmostBoundaryArcWith (dist : ℕ → ℕ → Option ℕ) (xs : List Step) : Option (List MDart) :=
  let s := MullinTriangulation.ofWalk xs
  match dist 0 s.u with
  | none => none
  | some len =>
    if len = 0 then some [] else
    let G := geodesicArrows dist xs 0 s.u
    let D := G ++ G.map s.alp
    let sigU := fun z => (s.firstIn D (s.sig z)).getD z
    let phiU := fun z => sigU (s.alp z)
    match s.firstIn D s.startM, s.firstIn D s.endM with
    | some st, some en =>
      let o := iterList phiU (s.mdarts.length + 2) st
      some (o.take (o.takeWhile fun x => x ≠ en).length)
    | _, _ => none

end DirectedUST

end

end
