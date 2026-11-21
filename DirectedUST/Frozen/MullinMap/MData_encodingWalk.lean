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
public import DirectedUST.Frozen.MullinMap.MData
public import DirectedUST.Frozen.MullinMap.MData_contour
public import DirectedUST.Frozen.MullinMap.MData_baSeg
public import DirectedUST.Frozen.MullinMap.MData_halves

/-!
# The encoding walk `f₃(m)` (Definition 2.6, `paper.txt:L1083-1100`; Proposition 2.7): the `j`-th step is read o
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The encoding walk `f₃(m)` (Definition 2.6, `paper.txt:L1083-1100`; Proposition 2.7): the
`j`-th step is read off the `j`-th visit or crossing of the contour exploration.  A tree edge of
`ba` before `v̄` (in `∂_L`) gives `(-1,0)`, after `v̄` (in `∂^L`) gives `(1,0)`; a tree edge outside
`ba` gives `(1,0)` the first time and `(-1,0)` the second time; a half edge up to and including `ē`
(in `∂^R`) gives `(0,1)`, after `ē` (in `∂_R`) gives `(0,-1)` (all half edges are `(0,-1)` if `ē` is
empty); a non-tree edge gives `(0,1)` the first time and `(0,-1)` the second time. -/
def MData.encodingWalk {D : Type} [DecidableEq D] (m : MData D) : List Step :=
  let c := m.contour
  let ba := m.baSeg
  let hs := m.halves
  c.mapIdx fun i x =>
    if ba.contains x then (if ba.idxOf x < m.vidx then Step.n1 else Step.e1)
    else if m.tree x then (if (c.take i).contains (m.alp x) then Step.n1 else Step.e1)
    else if m.alp x = x then
      (match m.ebar with
       | some e => if hs.idxOf x ≤ hs.idxOf e then Step.e2 else Step.n2
       | none => Step.n2)
    else (if (c.take i).contains (m.alp x) then Step.n2 else Step.e2)

end DirectedUST

end

end
