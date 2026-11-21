/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Prop35.Basic
public import DirectedUST.Internal.Prop35.Ballot
public import DirectedUST.Frozen.Probability.UniformStep
public import DirectedUST.Frozen.Probability.InstIsProbabilityMeasureUniformStep
public import DirectedUST.Frozen.Probability.WalkLaw
public import DirectedUST.Frozen.Probability.InstIsProbabilityMeasureWalkLaw

/-!
# The ballot bound `P[n ∈ S] ≥ 1/(n+2)`

The event `SufLE n a b` (all suffix sums of the first `n` increments are `≤ (a, b)`) has
probability `Q n a b / 4 ^ n` under `walkLaw`, by peeling off the last increment.
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Infrastructure.Walk Finset
open scoped ENNReal

namespace DirectedUST.Internal.Prop35

theorem uniformStep_singleton (s : Step) : uniformStep {s} = 4⁻¹ := by
  unfold uniformStep
  rw [ProbabilityTheory.uniformOn_univ]
  have : Fintype.card Step = 4 := rfl
  simp [this, div_eq_mul_inv]

theorem walkLaw_eval_zero (s : Step) : walkLaw {Z | Z 0 = s} = 4⁻¹ := by
  have := (measurePreserving_eval_infinitePi (fun _ : ℕ => uniformStep) 0).measure_preimage
    (s := {s}) (MeasurableSet.singleton s).nullMeasurableSet
  rw [uniformStep_singleton] at this
  exact this

theorem walkLaw_inter_shift {m : ℕ} {A B : Set (ℕ → Step)} (hA : DepsBelow m A)
    (hB : MeasurableSet B) : walkLaw (A ∩ shiftN m ⁻¹' B) = walkLaw A * walkLaw B :=
  prob_inter_shiftN uniformStep hA (measurableSet_of_depsBelow hA) Step.e1 hB

theorem Q_zero_eq (a b : ℤ) : Q 0 a b = if 0 ≤ a ∧ 0 ≤ b then 1 else 0 := by
  simp only [Q, zero_add, range_one, sum_singleton, Nat.choose_self, Nat.sub_zero, Gz, G_zero]
  split_ifs <;> simp_all

theorem Q_neg_left (n : ℕ) {a : ℤ} (b : ℤ) (ha : a < 0) : Q n a b = 0 := by
  unfold Q
  exact sum_eq_zero fun k _ => by simp [Gz, not_le.2 ha]

theorem Q_neg_right (n : ℕ) (a : ℤ) {b : ℤ} (hb : b < 0) : Q n a b = 0 := by
  unfold Q
  exact sum_eq_zero fun k _ => by simp [Gz, not_le.2 hb]

theorem sufLE_zero (a b : ℤ) : SufLE 0 a b = if 0 ≤ a ∧ 0 ≤ b then Set.univ else ∅ := by
  ext Z
  by_cases h : 0 ≤ a ∧ 0 ≤ b
  · simp [SufLE, h.1, h.2]
  · simp only [h, ↓reduceIte, Set.mem_empty_iff_false, iff_false, SufLE, Set.mem_ofPred_eq]
    intro hh
    have := hh 0 le_rfl
    simp at this
    exact h this

theorem sufLE_succ_empty (n : ℕ) {a b : ℤ} (h : ¬ (0 ≤ a ∧ 0 ≤ b)) : SufLE (n + 1) a b = ∅ := by
  ext Z
  simp only [SufLE, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hh
  have := hh (n + 1) le_rfl
  simp at this
  exact h this

theorem sufLE_succ (n : ℕ) {a b : ℤ} (h : 0 ≤ a ∧ 0 ≤ b) :
    SufLE (n + 1) a b =
      ⋃ s : Step, (SufLE n (a - s.vec.1) (b - s.vec.2) ∩ shiftN n ⁻¹' {Z | Z 0 = s}) := by
  ext Z
  simp only [SufLE, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, shiftN,
    add_zero]
  constructor
  · intro hZ
    refine ⟨Z n, fun j hj => ?_, rfl⟩
    have := hZ j (by omega)
    rw [Finset.sum_Ico_succ_top hj, Finset.sum_Ico_succ_top hj] at this
    constructor <;> linarith [this.1, this.2]
  · rintro ⟨s, hs, hZn⟩ j hj
    rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
    · have hj'' : j ≤ n := by omega
      have := hs j hj''
      rw [Finset.sum_Ico_succ_top hj'', Finset.sum_Ico_succ_top hj'', hZn]
      constructor <;> linarith [this.1, this.2]
    · have : j = n + 1 := by omega
      subst this
      simp [h.1, h.2]

theorem sufLE_succ_measure (n : ℕ) {a b : ℤ} (h : 0 ≤ a ∧ 0 ≤ b) :
    walkLaw (SufLE (n + 1) a b) =
      ∑ s : Step, walkLaw (SufLE n (a - s.vec.1) (b - s.vec.2)) * 4⁻¹ := by
  rw [sufLE_succ n h, measure_iUnion]
  · rw [tsum_fintype]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [walkLaw_inter_shift (depsBelow_sufLE n _ _)
      (measurableSet_of_depsBelow (m := 1) (A := {Z | Z 0 = s}) (by
        intro Z Z' hZ; simp [hZ 0 (by omega)])), walkLaw_eval_zero]
  · intro s t hst
    refine Set.disjoint_left.2 fun Z hZs hZt => hst ?_
    simp only [Set.mem_inter_iff, Set.mem_preimage, shiftN, add_zero, Set.mem_ofPred_eq] at hZs hZt
    rw [← hZs.2, ← hZt.2]
  · intro s
    exact (measurableSet_of_depsBelow (depsBelow_sufLE n _ _)).inter
      ((measurable_shiftN n) (measurableSet_of_depsBelow (m := 1) (A := {Z | Z 0 = s}) (by
        intro Z Z' hZ; simp [hZ 0 (by omega)])))

theorem walkLaw_sufLE (n : ℕ) (a b : ℤ) :
    walkLaw (SufLE n a b) = (Q n a b : ℝ≥0∞) * ((4 : ℝ≥0∞) ^ n)⁻¹ := by
  induction n generalizing a b with
  | zero =>
    rw [sufLE_zero, Q_zero_eq]
    split_ifs <;> simp
  | succ n ih =>
    by_cases h : 0 ≤ a ∧ 0 ≤ b
    · rw [sufLE_succ_measure n h, Q_succ n h.1 h.2]
      have e : (Finset.univ : Finset Step) = {.e1, .e2, .n1, .n2} := rfl
      rw [e]
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, ih, Step.vec, sub_zero, sub_neg_eq_add]
      push_cast
      rw [pow_succ, ENNReal.mul_inv (Or.inl (by simp)) (Or.inr (by simp))]
      ring
    · rw [sufLE_succ_empty n h]
      simp only [measure_empty]
      have : Q (n + 1) a b = 0 := by
        by_cases ha : 0 ≤ a
        · exact Q_neg_right _ _ (by omega)
        · exact Q_neg_left _ _ (by omega)
      simp [this]

theorem one_le_walkLaw_sufLE (n : ℕ) : 1 ≤ walkLaw (SufLE n 0 0) * ((n : ℝ≥0∞) + 2) := by
  rw [walkLaw_sufLE]
  have h := Q_zero_lower n
  have h' : ((4 : ℝ≥0∞) ^ n) ≤ (Q n 0 0 : ℝ≥0∞) * ((n : ℝ≥0∞) + 2) := by
    exact_mod_cast h
  calc (1 : ℝ≥0∞) = (4 : ℝ≥0∞) ^ n * ((4 : ℝ≥0∞) ^ n)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (by simp) (by simp)]
    _ ≤ (Q n 0 0 : ℝ≥0∞) * ((n : ℝ≥0∞) + 2) * ((4 : ℝ≥0∞) ^ n)⁻¹ := by gcongr
    _ = _ := by ring

end DirectedUST.Internal.Prop35
