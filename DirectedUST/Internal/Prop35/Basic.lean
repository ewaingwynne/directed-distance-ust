/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Frozen.Walk.Step
public import DirectedUST.Frozen.Walk.Step_vec
public import DirectedUST.Frozen.Walk.WalkPos
public import DirectedUST.Frozen.Walk.PrefixList
public import DirectedUST.Frozen.Walk.WalkAt
public import DirectedUST.Frozen.Walk.IsSimultaneousRunningMin
public import DirectedUST.Frozen.Walk.SimultaneousRunningMinTimes
public import DirectedUST.Frozen.Walk.InstFintypeStep
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Frozen.Walk.InstMeasurableSingletonClassStep
public import DirectedUST.Infrastructure.Walk.IIDShift
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Basic facts on the walk positions and simultaneous running minimum times

`walkAt Z n` is the vector of coordinate sums of the first `n` increments, and
`IsSimultaneousRunningMin Z n` is equivalent to: `n ≥ 1` and every suffix sum
`∑_{i ∈ [j, n)} Z i` is `≤ 0` in both coordinates (`SufLE n 0 0`).
-/

@[expose] public section

open DirectedUST DirectedUST.Infrastructure.Walk Finset

namespace DirectedUST.Internal.Prop35

theorem getLastD_scanl_vec (xs : List Step) (a : ℤ × ℤ) (d : ℤ × ℤ) :
    (xs.scanl (fun p x => (p.1 + x.vec.1, p.2 + x.vec.2)) a).getLastD d =
      (a.1 + (xs.map fun x => x.vec.1).sum, a.2 + (xs.map fun x => x.vec.2).sum) := by
  induction xs generalizing a d with
  | nil => simp
  | cons x xs ih =>
    rw [List.scanl_cons, List.getLastD_cons]
    rw [ih]
    · simp [add_assoc]

theorem walkAt_eq_sum (Z : ℕ → Step) (n : ℕ) :
    walkAt Z n = (∑ i ∈ Finset.range n, (Z i).vec.1, ∑ i ∈ Finset.range n, (Z i).vec.2) := by
  unfold walkAt walkPos prefixList
  rw [getLastD_scanl_vec]
  have key : ∀ f : ℕ → ℤ, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro f
    induction n with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
  simp only [List.map_map, Prod.mk.injEq, zero_add]
  exact ⟨key (fun i => (Z i).vec.1), key (fun i => (Z i).vec.2)⟩

/-- Every suffix sum of the first `n` increments is at most `(a, b)` (coordinatewise). -/
def SufLE (n : ℕ) (a b : ℤ) : Set (ℕ → Step) :=
  {Z | ∀ j ≤ n, ∑ i ∈ Ico j n, (Z i).vec.1 ≤ a ∧ ∑ i ∈ Ico j n, (Z i).vec.2 ≤ b}

theorem depsBelow_sufLE (n : ℕ) (a b : ℤ) : DepsBelow n (SufLE n a b) := by
  unfold DepsBelow
  intro Z Z' h
  have e : ∀ j, ∑ i ∈ Ico j n, (Z i).vec.1 = ∑ i ∈ Ico j n, (Z' i).vec.1 ∧
      ∑ i ∈ Ico j n, (Z i).vec.2 = ∑ i ∈ Ico j n, (Z' i).vec.2 := by
    intro j
    constructor <;> refine Finset.sum_congr rfl fun i hi => ?_ <;> rw [h i (Finset.mem_Ico.1 hi).2]
  simp only [SufLE, Set.mem_ofPred_eq]
  refine forall₂_congr fun j _ => ?_
  rw [(e j).1, (e j).2]

theorem measurableSet_of_depsBelow {m : ℕ} {A : Set (ℕ → Step)} (h : DepsBelow m A) :
    MeasurableSet A :=
  h.measurableSet_of_finite Step.e1

theorem isSRM_iff (Z : ℕ → Step) (n : ℕ) :
    IsSimultaneousRunningMin Z n ↔ 1 ≤ n ∧ Z ∈ SufLE n 0 0 := by
  unfold IsSimultaneousRunningMin SufLE
  simp only [walkAt_eq_sum, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => forall₂_congr fun j hj => ?_
  rw [Finset.sum_Ico_eq_sub _ hj, Finset.sum_Ico_eq_sub _ hj]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end DirectedUST.Internal.Prop35
