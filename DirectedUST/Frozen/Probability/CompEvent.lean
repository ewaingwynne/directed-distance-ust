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
public import DirectedUST.Frozen.MatedMeandric.InstQuiverMatedVertex
public import DirectedUST.Frozen.MatedMeandric.OpenMeandricVertex
public import DirectedUST.Frozen.MatedMeandric.InstQuiverOpenMeandricVertex
public import DirectedUST.Frozen.Probability.SdpE
public import DirectedUST.Frozen.MatedMeandric.MatedCRTVertex
public import DirectedUST.Frozen.MatedMeandric.InstQuiverMatedCRTVertex
public import DirectedUST.Frozen.MatedMeandric.MatedVertex_toMatedCRT
public import DirectedUST.Frozen.MatedMeandric.MatedVertex_toOpenMeandric
public import DirectedUST.Frozen.Probability.SignWalk

/-!
# The event of Proposition 7.2 at level `n` and constant `c` (`paper.txt:L4506-4530`): for all `1 ≤ i < j ≤ n`, 
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The event of Proposition 7.2 at level `n` and constant `c` (`paper.txt:L4506-4530`): for all `1 ≤ i < j ≤ n`,
`c⁻¹ (log n)⁻³ sdp_{DM_{0,n}}(i*, j*) ≤ sdp_{IMS_{0,n}}(i, j) ≤ c (log n)³ sdp_{DM_{0,n}}(i*, j*)`, and the same
with `G_{0,n}` (the induced mated-CRT map of the Brownian paths `bl`, `br`) in place of `IMS_{0,n}`.  The
discrete mated map is that of the walk `z`, the open meandric system that of the two `±1` walks of `s`
(equation (7.7)); vertices `i*`, `i` are matched by the integer `i`. -/
def CompEvent (n : ℕ) (c : ℝ) (z : Fin n → Step) (s : Fin n → Bool × Bool) (bl br : ℝ≥0 → ℝ) : Prop :=
  ∀ a b : MatedVertex (List.ofFn z) 0 n, a.val < b.val →
    ((ENNReal.ofReal (c⁻¹ * ((Real.log n) ^ 3)⁻¹) * sdpE a b ≤
        sdpE (a.toOpenMeandric (signWalk (fun i => (s i).1)) (signWalk (fun i => (s i).2)))
          (b.toOpenMeandric (signWalk (fun i => (s i).1)) (signWalk (fun i => (s i).2))) ∧
      sdpE (a.toOpenMeandric (signWalk (fun i => (s i).1)) (signWalk (fun i => (s i).2)))
          (b.toOpenMeandric (signWalk (fun i => (s i).1)) (signWalk (fun i => (s i).2))) ≤
        ENNReal.ofReal (c * (Real.log n) ^ 3) * sdpE a b) ∧
     (ENNReal.ofReal (c⁻¹ * ((Real.log n) ^ 3)⁻¹) * sdpE a b ≤
        sdpE (a.toMatedCRT (fun t => bl t.toNNReal) (fun t => br t.toNNReal))
          (b.toMatedCRT (fun t => bl t.toNNReal) (fun t => br t.toNNReal)) ∧
      sdpE (a.toMatedCRT (fun t => bl t.toNNReal) (fun t => br t.toNNReal))
          (b.toMatedCRT (fun t => bl t.toNNReal) (fun t => br t.toNNReal)) ≤
        ENNReal.ofReal (c * (Real.log n) ^ 3) * sdpE a b))

end DirectedUST

end

end
