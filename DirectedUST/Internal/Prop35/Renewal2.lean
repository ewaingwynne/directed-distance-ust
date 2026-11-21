/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Prop35.Renewal1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.PSeries

/-!
# `T₁ < ∞` almost surely, via the renewal inequality and the ballot bound
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Infrastructure.Walk Finset Filter
open scoped ENNReal

namespace DirectedUST.Internal.Prop35

theorem measurableSet_srm (n : ℕ) : MeasurableSet {Z : ℕ → Step | IsSimultaneousRunningMin Z n} :=
  measurableSet_of_depsBelow (depsBelow_srm le_rfl)

/-- Probability that `n` is a simultaneous running minimum time. -/
noncomputable def pS (n : ℕ) : ℝ := (walkLaw {Z | IsSimultaneousRunningMin Z n}).toReal

/-- Probability of `T₁ = m`. -/
noncomputable def pT (m : ℕ) : ℝ := (walkLaw (firstSRM m)).toReal

/-- Probability of `k = 0 ∨ k ∈ S`. -/
noncomputable def pB (k : ℕ) : ℝ := (walkLaw (zeroOrSRM k)).toReal

theorem pB_zero : pB 0 = 1 := by
  have : zeroOrSRM 0 = Set.univ := by ext Z; simp [zeroOrSRM]
  simp [pB, this]

theorem pB_succ (k : ℕ) : pB (k + 1) = pS (k + 1) := by
  have : zeroOrSRM (k + 1) = {Z | IsSimultaneousRunningMin Z (k + 1)} := by
    ext Z; simp [zeroOrSRM]
  simp [pB, pS, this]

theorem pS_nonneg (n : ℕ) : 0 ≤ pS n := ENNReal.toReal_nonneg

theorem pT_nonneg (n : ℕ) : 0 ≤ pT n := ENNReal.toReal_nonneg

theorem pS_lower (k : ℕ) : 1 / ((k : ℝ) + 3) ≤ pS (k + 1) := by
  have hset : {Z : ℕ → Step | IsSimultaneousRunningMin Z (k + 1)} = SufLE (k + 1) 0 0 := by
    ext Z; simp [isSRM_iff]
  have h := one_le_walkLaw_sufLE (k + 1)
  rw [← hset] at h
  have e : (((k + 1 : ℕ) : ℝ≥0∞) + 2) = ((k + 3 : ℕ) : ℝ≥0∞) := by push_cast; ring
  rw [e] at h
  have hne : walkLaw {Z : ℕ → Step | IsSimultaneousRunningMin Z (k + 1)} ≠ ∞ := measure_ne_top _ _
  have h2 : (1 : ℝ) ≤ pS (k + 1) * ((k : ℝ) + 3) := by
    have := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top, hne]) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
    simpa [pS] using this
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem pS_renewal (n : ℕ) :
    pS (n + 1) = ∑ i ∈ range (n + 1), pT (i + 1) * pB (n - i) := by
  have hdis : (↑(Finset.Icc 1 (n + 1)) : Set ℕ).PairwiseDisjoint
      fun m => firstSRM m ∩ shiftN m ⁻¹' zeroOrSRM (n + 1 - m) := by
    intro m _ m' _ hmm
    exact (firstSRM_pairwise hmm).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas : ∀ m, MeasurableSet (firstSRM m ∩ shiftN m ⁻¹' zeroOrSRM (n + 1 - m)) := fun m =>
    (measurableSet_of_depsBelow (depsBelow_firstSRM m)).inter
      ((measurable_shiftN m) (measurableSet_of_depsBelow (depsBelow_zeroOrSRM _)))
  have h1 : walkLaw {Z | IsSimultaneousRunningMin Z (n + 1)} =
      ∑ m ∈ Finset.Icc 1 (n + 1), walkLaw (firstSRM m) * walkLaw (zeroOrSRM (n + 1 - m)) := by
    rw [srm_eq_iUnion, measure_biUnion_finset hdis (fun m _ => hmeas m)]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact walkLaw_inter_shift (depsBelow_firstSRM m) (measurableSet_of_depsBelow (depsBelow_zeroOrSRM _))
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_sum (fun m _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at h2
  simp only [ENNReal.toReal_mul] at h2
  change pS (n + 1) = _ at h2
  rw [h2]
  -- reindex `Icc 1 (n+1)` as `range (n+1)`
  have : Finset.Icc 1 (n + 1) = (Finset.range (n + 1)).image (· + 1) := by
    ext m; simp only [mem_Icc, mem_image, mem_range]; constructor
    · intro h; exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [this, Finset.sum_image (by intro a _ b _ h; simpa using h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : n + 1 - (i + 1) = n - i := by omega
  rw [this]
  rfl


/-- Partial sums of `P[n ∈ S]`. -/
noncomputable def UN (N : ℕ) : ℝ := ∑ k ∈ range N, pS (k + 1)

theorem UN_nonneg (N : ℕ) : 0 ≤ UN N := sum_nonneg fun k _ => pS_nonneg _

theorem inner_bound {N i : ℕ} (hi : i < N) : ∑ n ∈ Ico i N, pB (n - i) ≤ 1 + UN N := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  obtain ⟨r, hr⟩ : ∃ r, N - i = r + 1 := ⟨N - i - 1, by omega⟩
  rw [hr, Finset.sum_range_succ', pB_zero]
  have : ∑ k ∈ range r, pB (k + 1) ≤ UN N := by
    simp only [pB_succ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun k _ _ => pS_nonneg _)
  linarith

theorem UN_le (N : ℕ) : UN N ≤ (∑ i ∈ range N, pT (i + 1)) * (1 + UN N) := by
  have h1 : UN N = ∑ n ∈ range N, ∑ i ∈ range (n + 1), pT (i + 1) * pB (n - i) :=
    Finset.sum_congr rfl fun n _ => pS_renewal n
  have h2 : ∑ n ∈ range N, ∑ i ∈ range (n + 1), pT (i + 1) * pB (n - i) =
      ∑ i ∈ range N, ∑ n ∈ Ico i N, pT (i + 1) * pB (n - i) := by
    refine Finset.sum_comm' ?_
    intro n i
    simp only [mem_range, mem_Ico]
    omega
  calc UN N = ∑ i ∈ range N, ∑ n ∈ Ico i N, pT (i + 1) * pB (n - i) := h1.trans h2
    _ ≤ ∑ i ∈ range N, pT (i + 1) * (1 + UN N) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (inner_bound (mem_range.1 hi)) (pT_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm


theorem UN_lower (N : ℕ) : (1 / 3) * ∑ k ∈ range N, 1 / ((k : ℝ) + 1) ≤ UN N := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  refine le_trans ?_ (pS_lower k)
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e : (1 / 3 : ℝ) * (1 / ((k : ℝ) + 1)) = 1 / (3 * ((k : ℝ) + 1)) := by
    rw [one_div_mul_one_div]
  rw [e]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem measurableSet_firstSRM (m : ℕ) : MeasurableSet (firstSRM m) :=
  measurableSet_of_depsBelow (depsBelow_firstSRM m)

theorem ae_exists_srm : ∀ᵐ Z ∂walkLaw, ∃ n, IsSimultaneousRunningMin Z n := by
  set T : Set (ℕ → Step) := ⋃ m, firstSRM m with hT
  have hTm : MeasurableSet T := MeasurableSet.iUnion measurableSet_firstSRM
  have hFN : ∀ N, ∑ i ∈ range N, pT (i + 1) ≤ (walkLaw T).toReal := by
    intro N
    have h1 : ∑ i ∈ range N, walkLaw (firstSRM (i + 1)) ≤ walkLaw T := by
      rw [← measure_biUnion_finset (s := range N) (f := fun i => firstSRM (i + 1))
        (fun i _ j _ hij => firstSRM_pairwise (by simpa using hij))
        (fun i _ => measurableSet_firstSRM _)]
      exact measure_mono (Set.iUnion₂_subset fun i _ => Set.subset_iUnion (fun m => firstSRM m) (i + 1))
    have := ENNReal.toReal_mono (measure_ne_top _ _) h1
    rwa [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)] at this
  have hF1 : (walkLaw T).toReal ≤ 1 := by
    have := prob_le_one (μ := walkLaw) (s := T)
    simpa using ENNReal.toReal_mono (by simp) this
  have hF : (walkLaw T).toReal = 1 := by
    by_contra hne
    have hlt : (walkLaw T).toReal < 1 := lt_of_le_of_ne hF1 hne
    set F := (walkLaw T).toReal with hFdef
    have hF0 : 0 ≤ F := ENNReal.toReal_nonneg
    have hbound : ∀ N, UN N * (1 - F) ≤ F := by
      intro N
      have h1 := UN_le N
      have h2 : (∑ i ∈ range N, pT (i + 1)) * (1 + UN N) ≤ F * (1 + UN N) :=
        mul_le_mul_of_nonneg_right (hFN N) (by linarith [UN_nonneg N])
      nlinarith
    have hH := Real.tendsto_sum_range_one_div_nat_succ_atTop
    obtain ⟨N, hN⟩ := (hH.eventually_ge_atTop (3 * (F / (1 - F)) + 1)).exists
    have h3 := UN_lower N
    have h4 := hbound N
    have h5 : UN N ≤ F / (1 - F) := by
      rw [le_div_iff₀ (by linarith)]; exact h4
    linarith
  have h1 : walkLaw T = 1 := by
    have := (ENNReal.toReal_eq_one_iff _).1 hF
    exact this
  have h2 : walkLaw Tᶜ = 0 := (prob_compl_eq_zero_iff hTm).2 h1
  rw [ae_iff]
  refine measure_mono_null ?_ h2
  intro Z hZ hZT
  apply hZ
  simp only [hT, Set.mem_iUnion] at hZT
  obtain ⟨m, hm⟩ := hZT
  exact ⟨m, hm.1⟩

end DirectedUST.Internal.Prop35
