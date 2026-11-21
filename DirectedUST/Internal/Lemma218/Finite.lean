module

public import DirectedUST.Internal.Lemma218.Core

/-!
# Lemma 2.18: the constants `C_{ℓ,r}`

`0 < C_{ℓ,r} < ∞`: positivity from the first-passage walk of `Core.lean`
(first-passage walks are in `A_{ℓ,r}`), finiteness (`C_{ℓ,r} ≤ 4^{ℓ+1}`) from a Kraft-type
inequality: the cylinders of `w ++ n1^{ℓ+1}`, `w ∈ A_{ℓ,r}`, are pairwise disjoint because after
`w` the walk leaves the quadrant `{≥ (-ℓ,-r)}`.  For `ℓ = 0`, `A_{0,r}` equals the set of
first-passage walks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Infrastructure.Walk
open scoped ENNReal

namespace DirectedUST.Internal.Lemma218

theorem boltzC_pos (ℓ r : ℕ) : 0 < boltzC ℓ r := by
  obtain ⟨w, hw⟩ := firstPassage_nonempty ℓ r
  have hA := isA_of_mem_firstPassage hw
  refine lt_of_lt_of_le ?_ (le_tsum _ w)
  have : boltzWeight ℓ r w = 4⁻¹ ^ w.length := by
    classical
    simp only [boltzWeight, hA, ite_true]
  rw [this]
  exact ENNReal.pow_pos (ENNReal.inv_pos.2 (by norm_num)) _

theorem cyl_append_subset (w u : List Step) : Cyl (w ++ u) ⊆ Cyl w := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u s ih =>
    rw [← List.append_assoc, cyl_append_singleton]
    exact Set.inter_subset_left.trans ih

theorem cyl_append_cons_subset (w t : List Step) (s : Step) {ω : ℕ → Step}
    (h : ω ∈ Cyl (w ++ s :: t)) : ω ∈ Cyl w ∧ ω w.length = s := by
  have h1 : Cyl (w ++ s :: t) ⊆ Cyl (w ++ [s]) := by
    have : w ++ s :: t = (w ++ [s]) ++ t := by simp
    rw [this]
    exact cyl_append_subset _ _
  have h2 := h1 h
  rw [cyl_append_singleton] at h2
  exact ⟨h2.1, h2.2⟩

theorem disjoint_aux {ℓ r : ℕ} {w w' : List Step} (hw : IsA ℓ r w) (hw' : IsA ℓ r w')
    (hlt : w.length < w'.length) {ω : ℕ → Step}
    (h1 : ω ∈ Cyl (w ++ List.replicate (ℓ + 1) Step.n1))
    (h2 : ω ∈ Cyl (w' ++ List.replicate (ℓ + 1) Step.n1)) : False := by
  obtain ⟨hc1, hs⟩ := cyl_append_cons_subset w (List.replicate ℓ Step.n1) Step.n1
    (by simpa [List.replicate_succ] using h1)
  have hc2 := cyl_append_subset w' (List.replicate (ℓ + 1) Step.n1) h2
  rw [mem_cyl] at hc1 hc2
  rw [← hc1, isA_prefixList_iff] at hw
  rw [← hc2, isA_prefixList_iff] at hw'
  have hL := walkAt_succ_fst ω w.length
  rw [hs] at hL
  have := (hw'.2 (w.length + 1) (by omega)).1
  have h3 := congrArg Prod.fst hw.1
  simp only [Step.vec] at hL
  omega

/-- A Kraft-type inequality: `C_{ℓ,r} 4^{-(ℓ+1)} ≤ 1`. -/
theorem boltzC_mul_le (ℓ r : ℕ) : boltzC ℓ r * 4⁻¹ ^ (ℓ + 1) ≤ 1 := by
  classical
  let D : List Step → Set (ℕ → Step) := fun w =>
    if IsA ℓ r w then Cyl (w ++ List.replicate (ℓ + 1) Step.n1) else ∅
  have hD : ∀ w, MeasurableSet (D w) := fun w => by
    by_cases h : IsA ℓ r w
    · simp only [D, h, ite_true]; exact measurableSet_cyl _
    · simp only [D, h, ite_false]; exact MeasurableSet.empty
  have hdisj : Pairwise (Function.onFun Disjoint D) := by
    intro w w' hne
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    by_cases hw : IsA ℓ r w
    · by_cases hw' : IsA ℓ r w'
      · simp only [D, hw, hw', ite_true] at h1 h2
        rcases lt_trichotomy w.length w'.length with hlt | heq | hgt
        · exact disjoint_aux hw hw' hlt h1 h2
        · apply hne
          have e1 := cyl_append_subset _ _ h1
          have e2 := cyl_append_subset _ _ h2
          rw [mem_cyl] at e1 e2
          rw [← e1, ← e2, heq]
        · exact disjoint_aux hw' hw hgt h2 h1
      · simp [D, hw'] at h2
    · simp [D, hw] at h1
  have hmeas : ∀ w, walkLaw (D w) = boltzWeight ℓ r w * 4⁻¹ ^ (ℓ + 1) := by
    intro w
    by_cases h : IsA ℓ r w
    · simp only [D, h, ite_true, boltzWeight, walkLaw_cyl, List.length_append,
        List.length_replicate, pow_add]
    · simp [D, h, boltzWeight]
  calc boltzC ℓ r * 4⁻¹ ^ (ℓ + 1)
      = ∑' w, walkLaw (D w) := by
        rw [boltzC, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun w => (hmeas w).symm
    _ = walkLaw (⋃ w, D w) := (measure_iUnion hdisj hD).symm
    _ ≤ 1 := prob_le_one

theorem boltzC_lt_top (ℓ r : ℕ) : boltzC ℓ r < ⊤ := by
  by_contra h
  rw [not_lt, top_le_iff] at h
  have := boltzC_mul_le ℓ r
  rw [h, ENNReal.top_mul (ne_of_gt (ENNReal.pow_pos (ENNReal.inv_pos.2 (by norm_num)) _))] at this
  exact absurd this (by simp)

/-! ### The case `ℓ = 0` -/

theorem boltzWeight_zero_eq (r : ℕ) : boltzWeight 0 r = firstPassageWeight 0 r := by
  classical
  funext w
  have hiff : IsA 0 r w ↔ w ∈ FirstPassage 0 r :=
    ⟨mem_firstPassage_of_isA_zero, isA_of_mem_firstPassage⟩
  by_cases h : IsA 0 r w
  · simp only [boltzWeight, firstPassageWeight, h, hiff.1 h, ite_true]
  · have h' : w ∉ FirstPassage 0 r := fun h'' => h (hiff.2 h'')
    simp only [boltzWeight, firstPassageWeight, h, h', ite_false]

theorem boltzC_zero_eq (r : ℕ) : boltzC 0 r = ∑' w : List Step, firstPassageWeight 0 r w := by
  rw [boltzC, boltzWeight_zero_eq]

theorem boltzmannLaw_zero_eq (r : ℕ) : boltzmannLaw 0 r = boltzmannLawFirst 0 r := by
  rw [boltzmannLaw, boltzmannLawFirst, boltzC_zero_eq, boltzWeight_zero_eq]

/-- The corrected Lemma 2.18 (candidates (A) and (C)). -/
theorem lemma_2_18_core :
    (∀ ℓ r : ℕ, 0 < boltzC ℓ r ∧ boltzC ℓ r < ⊤) ∧
    (∀ r : ℕ, walkLaw (EEvent 0 r) ≠ 0 ∧ boltzC 0 r = 4 * walkLaw (EEvent 0 r) ∧
      ((cond walkLaw (EEvent 0 r)).map (fun ω => prefixList ω ((tauOf ω).toNat - 1)) =
        boltzmannLaw 0 r)) := by
  refine ⟨fun ℓ r => ⟨boltzC_pos ℓ r, boltzC_lt_top ℓ r⟩, fun r => ?_⟩
  obtain ⟨h1, h2, h3⟩ := restricted_core 0 r
  exact ⟨h1, by rw [boltzC_zero_eq, h3], by rw [boltzmannLaw_zero_eq]; exact h2⟩

end DirectedUST.Internal.Lemma218
