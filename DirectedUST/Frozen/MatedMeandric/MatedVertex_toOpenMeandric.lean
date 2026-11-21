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
public import DirectedUST.Frozen.MatedMeandric.MatedVertex
public import DirectedUST.Frozen.MatedMeandric.OpenMeandricVertex
public import DirectedUST.Frozen.MatedMeandric.MatedVertex_toMatedCRT

/-!
# The vertex `i` of `IMS_{0,n}` corresponding to the vertex `i*` of the discrete mated map `t*_{0,n}` (the same 
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The vertex `i` of `IMS_{0,n}` corresponding to the vertex `i*` of the discrete mated map `t*_{0,n}`
(the same integer; Section 7.1, `paper.txt:L4455-4485`). -/
def MatedVertex.toOpenMeandric {xs : List Step} {n : ℕ} (a : MatedVertex xs 0 n) (SL SR : ℤ → ℤ) :
    OpenMeandricVertex SL SR 0 n :=
  ⟨a.val, by exact_mod_cast a.lo_lt, by exact_mod_cast a.le_hi⟩

end DirectedUST

end

end
