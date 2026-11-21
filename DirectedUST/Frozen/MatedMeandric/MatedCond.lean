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

/-!
# The edge condition (1.11) of the infinite `√2`-mated-CRT map for one Brownian coordinate `B` and two integer p
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The edge condition (1.11) of the infinite `√2`-mated-CRT map for one Brownian coordinate `B` and two
integer points `i, j` (`paper.txt:L598-615`): `inf_{[i-1,i]} B ∨ inf_{[j-1,j]} B ≤ inf_{[i,j-1]} B`, with `sInf` of
the image of the compact interval (a minimum for a continuous `B`). -/
def matedCond (B : ℝ → ℝ) (i j : ℤ) : Prop :=
  max (sInf (B '' Set.Icc ((i : ℝ) - 1) i)) (sInf (B '' Set.Icc ((j : ℝ) - 1) j)) ≤
    sInf (B '' Set.Icc (i : ℝ) ((j : ℝ) - 1))

end DirectedUST

end

end
