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
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_alp
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_mdarts
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_faceId
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_edgeId

/-!
# The faces of `M̄` reachable from the face `start` by dual steps across full edges whose identifier is not in `
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The faces of `M̄` reachable from the face `start` by dual steps across full edges whose
identifier is not in `blocked` (flood fill over the dual map; the dual steps are symmetric). Source: `paper.txt:L1470-1530`. -/
def MullinTriangulation.floodFaces (s : MullinTriangulation) (blocked : List ℕ) (start : ℕ) : List ℕ :=
  let adj := (s.mdarts.filter fun y => s.alp y != y && !blocked.contains (s.edgeId y)).map
    fun y => (s.faceId y, s.faceId (s.alp y))
  (fun seen : List ℕ => (seen ++ adj.flatMap fun p =>
    (if seen.contains p.1 then [p.2] else []) ++ (if seen.contains p.2 then [p.1] else [])).eraseDups)^[
      s.mdarts.length + 2] [start]

end DirectedUST

end

end
