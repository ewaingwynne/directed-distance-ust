module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Finite first moments from a one-sided law of large numbers (packet FM, probabilistic core)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Function
open scoped Topology

namespace DirectedUST.Internal

theorem hasSum_measureReal_singleton (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    HasSum (fun x : ℤ => ν.real {x}) 1 := by
  have hd : Pairwise (Function.onFun Disjoint fun x : ℤ => ({x} : Set ℤ)) := by
    intro a b hab; simpa using hab
  have h1 := measure_iUnion (μ := ν) hd (fun x => MeasurableSet.singleton x)
  have hU : (⋃ x : ℤ, ({x} : Set ℤ)) = Set.univ := by ext; simp
  rw [hU, measure_univ] at h1
  have hfin : ∀ x : ℤ, ν {x} ≠ ⊤ := fun x => measure_ne_top _ _
  have hs : ∑' x : ℤ, ν {x} ≠ ⊤ := by rw [← h1]; simp
  have h2 := (ENNReal.summable_toReal hs).hasSum
  have h3 : ∑' b : ℤ, (ν {b}).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq hfin, ← h1]; simp
  rw [h3] at h2
  simpa [measureReal_def] using h2

theorem integrable_of_summable_pmf (ν : Measure ℤ) [IsProbabilityMeasure ν] (f : ℤ → ℝ)
    (hf : Summable (fun x : ℤ => ν.real {x} * |f x|)) : Integrable f ν := by
  have := (integrable_sum_dirac_iff (f := f) (c := fun x : ℤ => ν {x}) (x := fun x : ℤ => x)
    (fun x => measure_ne_top _ _)).2 (by simpa [measureReal_def] using hf)
  simpa [Measure.sum_smul_dirac] using this


theorem exists_partial_sum_gt (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n)
    (hns : ¬ Summable (fun n : ℕ => (n : ℝ) * q n)) (C : ℝ) :
    ∃ K : ℕ, C < ∑ n ∈ range K, (n : ℝ) * q n := by
  by_contra h
  push Not at h
  exact hns (summable_of_sum_range_le (fun n => mul_nonneg (Nat.cast_nonneg n) (hq n)) h)

/-- **Finite mean from a one-sided law of large numbers.**  If `X_j` are pairwise independent,
identically distributed integer variables whose negative part is integrable (in the form
`Σ n P[X_0 = -n] < ∞`) and whose partial sums are nonpositive infinitely often, then
`E|X_0| < ∞`. -/
theorem summable_abs_mul_of_partial_sums_nonpos
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℤ) (hX : ∀ j, Measurable (X j))
    (hind : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hneg : Summable (fun n : ℕ => (n : ℝ) * μ.real {ω | X 0 ω = -(n : ℤ)}))
    (hfreq : ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ m ≥ N, ∑ j ∈ range m, X j ω ≤ 0) :
    Summable (fun x : ℤ => |(x : ℝ)| * μ.real {ω | X 0 ω = x}) := by
  by_contra hns
  set q : ℤ → ℝ := fun x => μ.real {ω | X 0 ω = x} with hqdef
  have hq0 : ∀ x, 0 ≤ q x := fun x => measureReal_nonneg
  have hnat : ¬ Summable (fun n : ℕ => (n : ℝ) * q n) := by
    intro h
    apply hns
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · simpa using h
    · simpa using hneg
  obtain ⟨K, hK⟩ := exists_partial_sum_gt (fun n : ℕ => q n) (fun n => hq0 n) hnat
    ((∑' n : ℕ, (n : ℝ) * q (-(n : ℤ))) + 2)
  -- the law of `X 0`
  set ν : Measure ℤ := μ.map (X 0) with hν
  have : IsProbabilityMeasure ν := ⟨by rw [hν, Measure.map_apply (hX 0) MeasurableSet.univ]; simp⟩
  have hνq : ∀ x : ℤ, ν.real {x} = q x := by
    intro x
    simp only [hqdef, hν, measureReal_def]
    rw [Measure.map_apply (hX 0) (MeasurableSet.singleton x)]
    rfl
  let f : ℤ → ℝ := fun x => min (x : ℝ) (K : ℝ)
  have hfm : Measurable f := measurable_of_countable f
  have hqsum : Summable q := by
    have := (hasSum_measureReal_singleton ν).summable
    simpa [hνq] using this
  have hsumm : Summable (fun x : ℤ => q x * |f x|) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hq0 _) (abs_nonneg _)) (fun n => ?_)
        ((hqsum.comp_injective Nat.cast_injective).mul_right (K : ℝ))
      have h1 : 0 ≤ f n := le_min (by positivity) (by positivity)
      have h2 : f n ≤ K := min_le_right _ _
      simp only [Function.comp]
      rw [abs_of_nonneg h1]
      exact mul_le_mul_of_nonneg_left h2 (hq0 _)
    · refine hneg.congr (fun n => ?_)
      have h1 : f (-(n : ℤ)) = -(n : ℝ) := by
        have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have h0' : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        simp only [f, Int.cast_neg, Int.cast_natCast]
        exact min_eq_left (by linarith)
      simp only [h1, abs_neg, Nat.abs_cast, hqdef]
      ring
  have hint : Integrable f ν := integrable_of_summable_pmf ν f (by simpa [hνq] using hsumm)
  have hE : ∫ x, f x ∂ν = ∑' x : ℤ, q x * f x := by
    rw [integral_countable hint]
    simp [hνq]
  -- lower bound for the mean
  have hTs : Summable (fun x : ℤ => q x * f x) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun x => norm_nonneg _) (fun x => ?_) hsumm)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hq0 x)]
  have hE2 : 2 < ∑' x : ℤ, q x * f x := by
    have hs1 : Summable (fun n : ℕ => q n * f n) := hTs.comp_injective Nat.cast_injective
    have hs2 : Summable (fun n : ℕ => q (-((n : ℤ) + 1)) * f (-((n : ℤ) + 1))) :=
      hTs.comp_injective (i := fun n : ℕ => -((n : ℤ) + 1)) (fun a b h => by simpa using h)
    rw [tsum_of_nat_of_neg_add_one hs1 hs2]
    have hfn : ∀ n : ℕ, 0 ≤ f n := fun n => le_min (by positivity) (by positivity)
    have hp1 : ∑ n ∈ range K, (n : ℝ) * q n ≤ ∑' n : ℕ, q n * f n := by
      have := hs1.sum_le_tsum (range K) (fun n _ => mul_nonneg (hq0 n) (hfn n))
      refine le_trans (le_of_eq ?_) this
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn' : (n : ℝ) ≤ K := by exact_mod_cast (Finset.mem_range.1 hn).le
      have : f n = n := by simp only [f, Int.cast_natCast]; exact min_eq_left hn'
      rw [this]; ring
    have hneg2 : ∀ n : ℕ, q (-((n : ℤ) + 1)) * f (-((n : ℤ) + 1)) =
        -(((n : ℝ) + 1) * q (-((n : ℤ) + 1))) := by
      intro n
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h0' : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      have : f (-((n : ℤ) + 1)) = -((n : ℝ) + 1) := by
        simp only [f, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
        exact min_eq_left (by linarith)
      rw [this]; ring
    have hW : ∑' n : ℕ, (n : ℝ) * q (-(n : ℤ)) = ∑' n : ℕ, ((n : ℝ) + 1) * q (-((n : ℤ) + 1)) := by
      have hneg' : Summable (fun n : ℕ => (n : ℝ) * q (-(n : ℤ))) := hneg
      rw [hneg'.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      refine tsum_congr (fun n => ?_)
      simp only [Nat.cast_succ]
    simp_rw [hneg2]
    rw [tsum_neg, ← hW]
    linarith
  -- the strong law of large numbers
  let Z : ℕ → Ω → ℝ := fun j ω => f (X j ω)
  have hZint : Integrable (Z 0) μ := by
    have := (integrable_map_measure (g := f) (f := X 0) hfm.aestronglyMeasurable
      (hX 0).aemeasurable).1 hint
    exact this
  have hZind : Pairwise ((· ⟂ᵢ[μ] ·) on Z) := fun i j hij =>
    (hind hij).comp hfm hfm
  have hZid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ := fun i => (hid i).comp hfm
  have hZmean : μ[Z 0] = ∑' x : ℤ, q x * f x := by
    rw [← hE]
    exact (integral_map (hX 0).aemeasurable hfm.aestronglyMeasurable).symm
  have hlln := strong_law_ae Z hZint hZind hZid
  have hmean_gt : (1 : ℝ) < μ[Z 0] := by
    rw [hZmean]
    linarith
  obtain ⟨ω, h1, h2⟩ := (hlln.and hfreq).exists
  have hev := (h1.eventually (lt_mem_nhds hmean_gt))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.and (eventually_gt_atTop 0))
  obtain ⟨m, hm, hsum⟩ := h2 N
  obtain ⟨hgt, hm0⟩ := hN m hm
  have hle : ∑ j ∈ range m, Z j ω ≤ ∑ j ∈ range m, (X j ω : ℝ) :=
    Finset.sum_le_sum (fun j _ => min_le_left _ _)
  have hcast : ∑ j ∈ range m, (X j ω : ℝ) ≤ 0 := by exact_mod_cast hsum
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  rw [smul_eq_mul] at hgt
  have : (m : ℝ) < ∑ j ∈ range m, Z j ω := by
    have := mul_lt_mul_of_pos_left hgt hmpos
    rwa [← mul_assoc, mul_inv_cancel₀ hmpos.ne', one_mul, mul_one] at this
  linarith


/-- **Finite mean, upper-bounded version.**  Pairwise independent identically distributed integer
variables, a.s. at most `1`, whose partial sums are nonnegative infinitely often, have a finite
first absolute moment. -/
theorem summable_abs_mul_of_partial_sums_nonneg
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℤ) (hX : ∀ j, Measurable (X j))
    (hind : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hle : ∀ᵐ ω ∂μ, X 0 ω ≤ 1)
    (hfreq : ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ m ≥ N, 0 ≤ ∑ j ∈ range m, X j ω) :
    Summable (fun x : ℤ => |(x : ℝ)| * μ.real {ω | X 0 ω = x}) := by
  have hneg' : Measurable (fun x : ℤ => -x) := measurable_of_countable _
  have hB := summable_abs_mul_of_partial_sums_nonpos μ (fun j ω => -X j ω)
    (fun j => (hX j).neg)
    (fun i j hij => (hind hij).comp hneg' hneg')
    (fun j => (hid j).comp hneg')
    (by
      refine summable_of_ne_finset_zero (s := range 2) (fun n hn => ?_)
      have h2 : 2 ≤ n := by have := Finset.mem_range.not.1 hn; omega
      have hz : μ.real {ω | -X 0 ω = -(n : ℤ)} = 0 := by
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
        left
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hle] with ω h hω
        have : X 0 ω = n := by simpa using hω
        omega
      change (n : ℝ) * μ.real {ω | -X 0 ω = -(n : ℤ)} = 0
      rw [hz, mul_zero])
    (by
      filter_upwards [hfreq] with ω h N
      obtain ⟨m, hm, hs⟩ := h N
      exact ⟨m, hm, by simp [Finset.sum_neg_distrib, hs]⟩)
  refine ((Equiv.neg ℤ).summable_iff (f := fun x : ℤ => |(x : ℝ)| * μ.real {ω | X 0 ω = x})).1 ?_
  refine hB.congr (fun x => ?_)
  simp only [Function.comp, Equiv.neg_apply, Int.cast_neg, abs_neg]
  congr 3
  ext ω
  simp [neg_eq_iff_eq_neg]

end DirectedUST.Internal
