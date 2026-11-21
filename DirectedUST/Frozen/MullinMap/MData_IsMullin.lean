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
public import DirectedUST.Frozen.MullinMap.MData_phi
public import DirectedUST.Frozen.MullinMap.MData_baSeg
public import DirectedUST.Frozen.MullinMap.MData_restSeg
public import DirectedUST.Frozen.MullinMap.MData_encodingWalk
public import DirectedUST.Frozen.MullinMap.MData_orbit
public import DirectedUST.Frozen.MullinMap.MData_orbKey
public import DirectedUST.Frozen.MullinMap.MData_orbCount
public import DirectedUST.Frozen.MullinMap.MData_treeReach

/-!
# The intrinsic definition of a Mullin map (Definition 2.5, `paper.txt:L1014-1020`, with the repair AUTO-3: `ba`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The intrinsic definition of a Mullin map (Definition 2.5, `paper.txt:L1014-1020`, with the
repair AUTO-3: `ba` is a simple path): `dom` has no repeated dart and is closed under `α̂`, `σ̂`,
`σ̂⁻¹`, which satisfy the laws of a rotation system; the map is connected and planar
(`V - E + F = 2`, half edges not counted as edges); `T` is a set of full edges forming a spanning
tree; `C¹`, `C²` are corners of one face, the external face; the clockwise arc `ba` from `C¹` to `C²`
consists of `T`-edges and has no repeated vertex; `v̄` lies on `ba`; every half edge lies in the
external face (on the boundary from `C²` to `C¹`), and `ē` is empty or a half edge. -/
def MData.IsMullin {D : Type} [DecidableEq D] (m : MData D) : Prop :=
  m.dom.Nodup ∧
  (∀ d ∈ m.dom, m.alp d ∈ m.dom ∧ m.sig d ∈ m.dom ∧ m.sigInv d ∈ m.dom ∧
    m.alp (m.alp d) = d ∧ m.sig (m.sigInv d) = d ∧ m.sigInv (m.sig d) = d) ∧
  ((m.orbCount m.sig : ℤ) - ((m.dom.filter fun d => m.alp d ≠ d).length / 2 : ℕ) +
    m.orbCount m.phi = 2) ∧
  (∀ d ∈ m.dom, m.tree d = true → m.tree (m.alp d) = true ∧ m.alp d ≠ d) ∧
  ((m.dom.filter fun d => m.tree d).length / 2 + 1 = m.orbCount m.sig) ∧
  (∀ d ∈ m.dom, d ∈ m.treeReach) ∧
  m.c1 ∈ m.dom ∧ m.c2 ∈ m.dom ∧ m.c2 ∈ m.orbit m.phi m.c1 ∧
  (∀ d ∈ m.baSeg, m.tree d = true) ∧
  ((m.baSeg.map (m.orbKey m.sig)) ++
    (match m.baSeg.getLast? with
     | some d => [m.orbKey m.sig (m.alp d)]
     | none => [])).Nodup ∧
  m.vidx ≤ m.baSeg.length ∧
  (∀ d ∈ m.dom, m.alp d = d → d ∈ m.restSeg) ∧
  (m.ebar = none ∨ ∃ e ∈ m.dom, m.ebar = some e ∧ m.alp e = e)

end DirectedUST

end

end
