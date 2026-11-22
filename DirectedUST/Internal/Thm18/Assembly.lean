module

public import DirectedUST.Internal.Thm18.Transfer
public import DirectedUST.Internal.Section5.Recursion
public import DirectedUST.Internal.Section5.Deep
public import DirectedUST.Internal.Section5.FiniteMean
public import DirectedUST.Internal.Section5.FiniteMeanProb
public import DirectedUST.Internal.Section4.StageCI
public import DirectedUST.Internal.Section4.ShiftLeft
public import DirectedUST.Internal.Thm15.Measurable
public import DirectedUST.Frozen.Anchors.Thm_1_7_3
public import DirectedUST.Frozen.Probability.InstIsProbabilityMeasureWalkLaw

/-!
# Theorem 1.8: assembly from the analytic core (packet T18)

* `tails_of_pmf` : the real-`x` tail probabilities of the increments of `busemannFn` as `tsum`s of the
  pmfs `gpm`, `fpm` (no `Lemma219CI`);
* `analyticData_of_CI` : non-vacuity of `AnalyticData` for the real pmfs `(fpm, gpm)`;
* `thm_1_8_busemannFn_of_CI` : the canonical version of Theorem 1.8;
* `thm_1_8_of_CI` : the frozen statement of `thm_1_8`, verbatim, for every measurable almost sure Busemann
  function, with the extra hypothesis `Lemma219CI`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Asymptotics DirectedUST DirectedUST.Infrastructure.Walk
open scoped Topology

namespace DirectedUST.Internal

/-- splitting the probability of `φ ∈ s` along the values of an integer variable `φ` -/
theorem real_preimage_eq_tsum {φ : (ℕ → Step) → ℤ} (hφ : Measurable φ) (s : Set ℤ) :
    walkLaw.real (φ ⁻¹' s) =
      ∑' z : ℤ, @ite ℝ (z ∈ s) (Classical.propDecidable _) (walkLaw.real (φ ⁻¹' {z})) 0 := by
  have h := hasSum_real_split hφ (W := φ ⁻¹' s) (hφ (DiscreteMeasurableSpace.forall_measurableSet s))
  rw [← h.tsum_eq]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ s
  · rw [if_pos hz]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hz, h⟩
  · rw [if_neg hz]
    have : φ ⁻¹' s ∩ φ ⁻¹' {z} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h1 h2; exact hz (h2 ▸ h1)
    rw [this]; simp

theorem measurable_incr10 : Measurable fun ω : ℕ → Step => busemannFn ω 1 - busemannFn ω 0 :=
  (measurable_busemannFn_apply 1).sub (measurable_busemannFn_apply 0)

theorem measurable_incr0m1 : Measurable fun ω : ℕ → Step => busemannFn ω 0 - busemannFn ω (-1) :=
  (measurable_busemannFn_apply 0).sub (measurable_busemannFn_apply (-1))

/-- transfer of the real-`x` tails of the frozen statement to the pmfs -/
theorem tails_of_pmf (x : ℝ) :
    walkLaw.real {ω | x ≤ ((busemannFn ω 1 - busemannFn ω 0 : ℤ) : ℝ)} =
        (∑' y : ℤ, if x ≤ (y : ℝ) then gpm y else 0) ∧
      walkLaw.real {ω | ((busemannFn ω 0 - busemannFn ω (-1) : ℤ) : ℝ) ≤ -x} =
        (∑' z : ℤ, if (z : ℝ) ≤ -x then fpm z else 0) := by
  constructor
  · have h := real_preimage_eq_tsum measurable_incr10 {y : ℤ | x ≤ (y : ℝ)}
    refine h.trans (tsum_congr fun y => ?_)
    by_cases hy : x ≤ (y : ℝ)
    · simp [hy]; rfl
    · simp [hy]
  · have h := real_preimage_eq_tsum measurable_incr0m1 {y : ℤ | (y : ℝ) ≤ -x}
    refine h.trans (tsum_congr fun y => ?_)
    by_cases hy : (y : ℝ) ≤ -x
    · simp [hy]; rfl
    · simp [hy]

/-- Non-vacuity of the `AnalyticData` package for the real pmfs, conditional on `Lemma219CI`. -/
theorem analyticData_of_CI (CI : Lemma219CI) : AnalyticData fpm gpm where
  f_nonneg := fpm_nonneg
  g_nonneg := gpm_nonneg
  f_sum := hasSum_fpm
  g_sum := hasSum_gpm
  f_supp := fun _ hx => fpm_eq_zero_of_one_lt hx
  g_low := by
    obtain ⟨c, hc, h⟩ := DirectedUST.thm_1_7_3 busemannFn measurable_busemannFn
      ae_isBusemann_busemannFn
    refine ⟨c, hc, fun n => ?_⟩
    have h1 := real_preimage_eq_tsum measurable_incr10 {y : ℤ | y ≤ -(n : ℤ)}
    have h2 : (fun ω : ℕ → Step => busemannFn ω 1 - busemannFn ω 0) ⁻¹' {y : ℤ | y ≤ -(n : ℤ)} =
        {ω | ((busemannFn ω 1 - busemannFn ω 0 : ℤ) : ℝ) ≤ -(n : ℝ)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_setOf_eq]
      constructor
      · intro hh; exact_mod_cast hh
      · intro hh; exact_mod_cast hh
    have h3 : ∑' y : ℤ, (if y ≤ -(n : ℤ) then gpm y else 0) =
        walkLaw.real {ω | ((busemannFn ω 1 - busemannFn ω 0 : ℤ) : ℝ) ≤ -(n : ℝ)} := by
      rw [← h2, h1]
      refine tsum_congr fun y => ?_
      by_cases hy : y ≤ -(n : ℤ)
      · simp [hy]; rfl
      · simp [hy]
    rw [h3]
    exact h n (Nat.cast_nonneg n)
  recursion := lemma_5_2_of_CI CI
  f_mean := (fpm_gpm_mean_of_CI CI).1
  g_mean := (fpm_gpm_mean_of_CI CI).2
  g_deep := gpm_deep

/-- for an integer variable with pmf `p`: integrability and the integral as a `tsum` -/
theorem integrable_integral_of_pmf {φ : (ℕ → Step) → ℤ} (hφ : Measurable φ) (p : ℤ → ℝ)
    (hp : ∀ z, walkLaw.real (φ ⁻¹' {z}) = p z) (hs : Summable fun z : ℤ => |(z : ℝ)| * p z) :
    Integrable (fun ω => ((φ ω : ℤ) : ℝ)) walkLaw ∧
      ∫ ω, ((φ ω : ℤ) : ℝ) ∂walkLaw = ∑' z : ℤ, (z : ℝ) * p z := by
  have hint : Integrable (fun ω => ((φ ω : ℤ) : ℝ)) walkLaw := by
    have h1 : Integrable (fun z : ℤ => (z : ℝ)) (walkLaw.map φ) := by
      refine integrable_of_summable_pmf (walkLaw.map φ) (fun z : ℤ => (z : ℝ)) ?_
      refine hs.congr fun z => ?_
      have : (walkLaw.map φ).real {z} = p z := by
        rw [← hp z, measureReal_def, measureReal_def, Measure.map_apply hφ (MeasurableSet.singleton z)]
      rw [this, mul_comm]
    exact (integrable_map_measure (by exact measurable_from_top.aestronglyMeasurable)
      hφ.aemeasurable).1 h1
  refine ⟨hint, ?_⟩
  have hm : ∀ z : ℤ, MeasurableSet (φ ⁻¹' {z}) := fun z => hφ (MeasurableSet.singleton z)
  have hd : Pairwise (Function.onFun Disjoint fun z : ℤ => φ ⁻¹' {z}) := by
    intro a b hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
    exact (show φ ω = a from h1).symm.trans (show φ ω = b from h2)
  have hU : (⋃ z : ℤ, φ ⁻¹' {z}) = Set.univ := by ext ω; simp
  have h := hasSum_integral_iUnion hm hd (f := fun ω => ((φ ω : ℤ) : ℝ)) (μ := walkLaw)
    (by rw [hU]; exact hint.integrableOn)
  rw [hU, Measure.restrict_univ] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun z => ?_
  have : ∫ ω in φ ⁻¹' {z}, ((φ ω : ℤ) : ℝ) ∂walkLaw = ∫ ω in φ ⁻¹' {z}, (z : ℝ) ∂walkLaw :=
    setIntegral_congr_fun (hm z) fun ω hω => by
      have : φ ω = z := hω
      simp [this]
  rw [this, setIntegral_const, smul_eq_mul, hp z, mul_comm]

/-- Theorem 1.8 for the canonical Busemann function, conditional on `Lemma219CI`. -/
theorem thm_1_8_busemannFn_of_CI (CI : Lemma219CI) :
    (Integrable (fun ω => ((busemannFn ω 1 - busemannFn ω 0 : ℤ) : ℝ)) walkLaw ∧
      ∫ ω, ((busemannFn ω 1 - busemannFn ω 0 : ℤ) : ℝ) ∂walkLaw = 0) ∧
    (Integrable (fun ω => ((busemannFn ω 0 - busemannFn ω (-1) : ℤ) : ℝ)) walkLaw ∧
      ∫ ω, ((busemannFn ω 0 - busemannFn ω (-1) : ℤ) : ℝ) ∂walkLaw = 0) ∧
    ∃ c : ℝ, 0 < c ∧
      ((fun x : ℝ => walkLaw.real {ω | x ≤ ((busemannFn ω 1 - busemannFn ω 0 : ℤ) : ℝ)} -
          c * x ^ (-(3 / 2 : ℝ))) =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) ∧
      ((fun x : ℝ => walkLaw.real {ω | ((busemannFn ω 0 - busemannFn ω (-1) : ℤ) : ℝ) ≤ -x} -
          c * x ^ (-(3 / 2 : ℝ))) =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) := by
  have hA := analyticData_of_CI CI
  obtain ⟨⟨hmf, hmg⟩, c, hc, hg, hf⟩ := analytic_core hA
  have hG := integrable_integral_of_pmf measurable_incr10 gpm (fun z => rfl) hA.g_mean
  have hF := integrable_integral_of_pmf measurable_incr0m1 fpm (fun z => rfl) hA.f_mean
  refine ⟨⟨hG.1, hG.2.trans hmg⟩, ⟨hF.1, hF.2.trans hmf⟩, c, hc, ?_, ?_⟩
  · exact hg.congr_left fun x => by rw [(tails_of_pmf x).1]
  · exact hf.congr_left fun x => by rw [(tails_of_pmf x).2]

/-- Theorem 1.8: the frozen `thm_1_8` statement, conditional on `Lemma219CI`. -/
theorem thm_1_8_of_CI (CI : Lemma219CI) (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    (Integrable (fun ω => ((X ω 1 - X ω 0 : ℤ) : ℝ)) walkLaw ∧ ∫ ω, ((X ω 1 - X ω 0 : ℤ) : ℝ) ∂walkLaw = 0) ∧
    (Integrable (fun ω => ((X ω 0 - X ω (-1) : ℤ) : ℝ)) walkLaw ∧
      ∫ ω, ((X ω 0 - X ω (-1) : ℤ) : ℝ) ∂walkLaw = 0) ∧
    ∃ c : ℝ, 0 < c ∧
      ((fun x : ℝ => walkLaw.real {ω | x ≤ ((X ω 1 - X ω 0 : ℤ) : ℝ)} - c * x ^ (-(3 / 2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) ∧
      ((fun x : ℝ => walkLaw.real {ω | ((X ω 0 - X ω (-1) : ℤ) : ℝ) ≤ -x} - c * x ^ (-(3 / 2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) := by
  have hae := ae_eq_busemannFn X hB
  have e1 : (fun ω => ((X ω 1 - X ω 0 : ℤ) : ℝ)) =ᵐ[walkLaw]
      fun ω => ((busemannFn ω 1 - busemannFn ω 0 : ℤ) : ℝ) :=
    hae.mono fun ω h => by simp [h]
  have e0 : (fun ω => ((X ω 0 - X ω (-1) : ℤ) : ℝ)) =ᵐ[walkLaw]
      fun ω => ((busemannFn ω 0 - busemannFn ω (-1) : ℤ) : ℝ) :=
    hae.mono fun ω h => by simp [h]
  obtain ⟨⟨hi1, hm1⟩, ⟨hi0, hm0⟩, c, hc, ht1, ht0⟩ := thm_1_8_busemannFn_of_CI CI
  refine ⟨⟨hi1.congr e1.symm, ?_⟩, ⟨hi0.congr e0.symm, ?_⟩, c, hc, ?_, ?_⟩
  · rw [integral_congr_ae e1, hm1]
  · rw [integral_congr_ae e0, hm0]
  · refine ht1.congr_left fun x => ?_
    have hs : ({ω | x ≤ ((X ω 1 - X ω 0 : ℤ) : ℝ)} : Set (ℕ → Step)) =ᵐ[walkLaw]
        {ω | x ≤ ((busemannFn ω 1 - busemannFn ω 0 : ℤ) : ℝ)} :=
      hae.mono fun ω h => by
        change (x ≤ ((X ω 1 - X ω 0 : ℤ) : ℝ)) = _
        rw [h]; rfl
    rw [measureReal_congr hs]
  · refine ht0.congr_left fun x => ?_
    have hs : ({ω | ((X ω 0 - X ω (-1) : ℤ) : ℝ) ≤ -x} : Set (ℕ → Step)) =ᵐ[walkLaw]
        {ω | ((busemannFn ω 0 - busemannFn ω (-1) : ℤ) : ℝ) ≤ -x} :=
      hae.mono fun ω h => by
        change (((X ω 0 - X ω (-1) : ℤ) : ℝ) ≤ -x) = _
        rw [h]; rfl
    rw [measureReal_congr hs]

end DirectedUST.Internal
