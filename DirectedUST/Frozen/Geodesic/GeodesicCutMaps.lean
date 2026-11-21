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
public import DirectedUST.Frozen.Triangulation.MDart
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_alp
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_inT
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_mdarts
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_endM
public import DirectedUST.Frozen.MullinMap.MData
public import DirectedUST.Frozen.MullinMap.MMap
public import DirectedUST.Frozen.MullinMap.MullinMap
public import DirectedUST.Frozen.Geodesic.GeodesicArrows
public import DirectedUST.Frozen.Geodesic.LeftmostGeodesic
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_faceId
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_edgeId
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_floodFaces
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_sigOn
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_sigInvOn

/-!
# The left and right geodesic maps `(m^L, m^R)` of the Mullin map of `xs` cut by its leftmost directed geodesic 
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The left and right geodesic maps `(m^L, m^R)` of the Mullin map of `xs` cut by its leftmost directed
geodesic `P = leftmostGeodesic xs` from `x¹` to `x²` (Definitions 2.14 and 2.15, `paper.txt:L1470-1530`) with
the corrections D1A-2: let `I = ba ∪ P`; the left set is `I` together with the faces not reachable
from the external face across edges not in `I`, the right set is `P` together with the faces
reachable from the external face (so `ba ∖ P` is not in the right set); `m^L` is the restriction of
`M̄`, `T` to the left set (corners: the first dart of `ba`, and the corner after its last dart;
marked vertex `x²` = index `|ba|`, no marked half edge), `m^R` is the restriction to the right set
with `T^R = P ∪ (T ∩ right set)` (corners from `P` likewise, marked vertex index `|P|`).  When
`x¹ = x²` (`P` empty) the left map is the point map and the right map is `m`.  The case
`leftmostGeodesic xs = none` is degenerate (the pair `(point, m)`) and never occurs for any walk: by
Definition 2.9 (`paper.txt:L1157-1170`) every edge of the clockwise boundary arc `ba = ∂M(C¹, C²)` is oriented
clockwise, so `ba` is a directed path from `x¹` to `x²` and a directed geodesic exists (as noted in Lemma 2.16,
`paper.txt:L1537-1545`). -/
def geodesicCutMaps (xs : List Step) : MMap MDart × MMap MDart :=
  match leftmostGeodesic xs with
  | none => (.point, mullinMap xs)
  | some P =>
    let t := MullinTriangulation.ofWalk xs
    let baD : List MDart := t.lst.reverse.map Sum.inl
    match baD.head?, baD.getLast?, P.head?, P.getLast? with
    | some b1, some bl, some p1, some pl =>
      let IE := (baD ++ P).map t.edgeId
      let PE := P.map t.edgeId
      let R := t.floodFaces IE (t.faceId t.endM)
      let inR := fun y => R.contains (t.faceId y)
      let DL := t.mdarts.filter fun y => IE.contains (t.edgeId y) || !(inR y)
      let DR := t.mdarts.filter fun y => PE.contains (t.edgeId y) || (!(IE.contains (t.edgeId y)) && inR y)
      (.proper
        { dom := DL, alp := t.alp, sig := t.sigOn DL, sigInv := t.sigInvOn DL, tree := t.inT,
          c1 := b1, c2 := t.sigOn DL (t.alp bl), vidx := baD.length, ebar := none },
       .proper
        { dom := DR, alp := t.alp, sig := t.sigOn DR, sigInv := t.sigInvOn DR,
          tree := fun y => t.inT y || PE.contains (t.edgeId y),
          c1 := p1, c2 := t.sigOn DR (t.alp pl), vidx := P.length, ebar := none })
    | _, _, _, _ => (.point, mullinMap xs)

end DirectedUST

end

end
