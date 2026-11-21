module

public import DirectedUST.Infrastructure.KMT.SteinCouplingDensity
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian smoothing in the proof of Thm 1.2 (KM2c, part 2)

Source: S. Chatterjee, *A new approach to strong embeddings*, arXiv:0711.0501v3, proof of Thm 1.2,
the reduction to a positive continuous density: `W_ε = W + ε Y`, `Y ~ N(0,1)` independent.

* `smoothDensity ν ε x = ∫ gaussianPDFReal w ε² x dν(w)`: the density of `W + ε Y` for `W ~ ν`;
  `continuous_smoothDensity`, `smoothDensity_pos`, `prod_map_add_mul_eq` (the law of `W + ε Y`) and
  `isSteinDensity_smoothDensity` (positive continuous density, mean zero, finite second moment).
* `integral_gaussian_mul_lipschitz`: Gaussian integration by parts for Lipschitz functions.
* `isSteinCoeff_smooth`: if `T` is a Stein coefficient for `W` then `T + ε²` is one for `W + ε Y`
  (the note of the source that the Stein identity is required for every derivative a.e.).
* `exists_coupling_smooth`: the coupling of the smoothed variable with `N(0, σ² + ε²)`, from
  `exists_coupling_of_steinDensity`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

/-- The density of `W + ε Y` for `W ~ ν`, `Y ~ N(0,1)` independent. -/
noncomputable def smoothDensity (ν : Measure ℝ) (ε : ℝ) (x : ℝ) : ℝ :=
  ∫ w, gaussianPDFReal w (ε ^ 2).toNNReal x ∂ν

section Smooth

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε)

include hε in
theorem toNNReal_sq_ne_zero : (ε ^ 2).toNNReal ≠ 0 := by
  simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity

theorem gaussianPDFReal_le (hε : 0 < ε) (w x : ℝ) :
    gaussianPDFReal w (ε ^ 2).toNNReal x ≤ (Real.sqrt (2 * Real.pi * ((ε ^ 2).toNNReal : ℝ)))⁻¹ := by
  rw [gaussianPDFReal_def]
  have h1 : Real.exp (-(x - w) ^ 2 / (2 * ((ε ^ 2).toNNReal : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 < ((ε ^ 2).toNNReal : ℝ) := by rw [Real.coe_toNNReal _ (sq_nonneg ε)]; positivity
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - w)]) (by positivity)
  have h2 : 0 ≤ (Real.sqrt (2 * Real.pi * ((ε ^ 2).toNNReal : ℝ)))⁻¹ := by positivity
  calc _ ≤ (Real.sqrt (2 * Real.pi * ((ε ^ 2).toNNReal : ℝ)))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = _ := mul_one _

theorem continuous_gaussianPDFReal_uncurry (v : ℝ≥0) :
    Continuous fun p : ℝ × ℝ => gaussianPDFReal p.1 v p.2 := by
  simp only [gaussianPDFReal_def]; fun_prop

include hε in
theorem continuous_smoothDensity : Continuous (smoothDensity ν ε) := by
  unfold smoothDensity
  refine continuous_of_dominated (bound := fun _ => (Real.sqrt (2 * Real.pi * ((ε ^ 2).toNNReal : ℝ)))⁻¹)
    (fun x => ?_) (fun x => Filter.Eventually.of_forall fun w => ?_) (integrable_const _)
    (Filter.Eventually.of_forall fun w => ?_)
  · exact ((continuous_gaussianPDFReal_uncurry _).comp (Continuous.prodMk continuous_id continuous_const)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact gaussianPDFReal_le hε w x
  · exact (continuous_gaussianPDFReal_uncurry _).comp (Continuous.prodMk continuous_const continuous_id)

include hε in
theorem smoothDensity_pos (x : ℝ) : 0 < smoothDensity ν ε x := by
  unfold smoothDensity
  have hv := toNNReal_sq_ne_zero hε
  have hint : Integrable (fun w => gaussianPDFReal w (ε ^ 2).toNNReal x) ν :=
    Integrable.of_bound (C := (Real.sqrt (2 * Real.pi * ((ε ^ 2).toNNReal : ℝ)))⁻¹)
      ((continuous_gaussianPDFReal_uncurry _).comp
        (Continuous.prodMk continuous_id continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
        exact gaussianPDFReal_le hε w x)
  rw [integral_pos_iff_support_of_nonneg (fun w => gaussianPDFReal_nonneg _ _ _) hint]
  have : Function.support (fun w => gaussianPDFReal w (ε ^ 2).toNNReal x) = univ := by
    ext w; simp [(gaussianPDFReal_pos w (ε ^ 2).toNNReal x hv).ne']
  rw [this]; simp

end Smooth

section Law

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε)

include hε in
omit hε in
theorem hasLaw_add_mul_gaussian (w : ℝ) :
    HasLaw (fun y : ℝ => w + ε * y) (gaussianReal w (ε ^ 2).toNNReal) (gaussianReal 0 1) := by
  have h0 : HasLaw (fun y : ℝ => y) (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  have h1 := gaussianReal_const_mul h0 ε
  have h2 := gaussianReal_const_add h1 w
  have e : gaussianReal (ε * 0 + w) (.mk (ε ^ 2) (sq_nonneg _) * 1) =
      gaussianReal w (ε ^ 2).toNNReal := by
    congr 1
    · simp
    · rw [mul_one]; ext; simp [Real.coe_toNNReal _ (sq_nonneg ε)]
  rw [e] at h2
  exact h2

include hε in
/-- The law of `W + ε Y` has the density `smoothDensity ν ε`. -/
theorem prod_map_add_mul_eq :
    ((ν.prod (gaussianReal 0 1)).map fun p : ℝ × ℝ => p.1 + ε * p.2)
      = volume.withDensity fun x => ENNReal.ofReal (smoothDensity ν ε x) := by
  have hv := toNNReal_sq_ne_zero hε
  have hmeas : Measurable fun p : ℝ × ℝ => p.1 + ε * p.2 := by fun_prop
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hmeas hA, Measure.prod_apply (hmeas hA), withDensity_apply _ hA]
  have h1 : ∀ w, (gaussianReal 0 1) (Prod.mk w ⁻¹' ((fun p : ℝ × ℝ => p.1 + ε * p.2) ⁻¹' A))
      = ∫⁻ x in A, gaussianPDF w (ε ^ 2).toNNReal x := by
    intro w
    rw [← gaussianReal_apply w hv A, ← (hasLaw_add_mul_gaussian (ε := ε) w).map_eq,
      Measure.map_apply (by fun_prop) hA]
    rfl
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x => ?_
    have hint : Integrable (fun w => gaussianPDFReal w (ε ^ 2).toNNReal x) ν :=
      Integrable.of_bound (C := (Real.sqrt (2 * Real.pi * ((ε ^ 2).toNNReal : ℝ)))⁻¹)
        ((continuous_gaussianPDFReal_uncurry _).comp
          (Continuous.prodMk continuous_id continuous_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
          exact gaussianPDFReal_le hε w x)
    unfold smoothDensity
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun w => gaussianPDFReal_nonneg _ _ _)]
    rfl
  · have : Continuous (Function.uncurry fun (w : ℝ) (x : ℝ) => gaussianPDF w (ε ^ 2).toNNReal x) := by
      simp only [gaussianPDF_def]
      exact ENNReal.continuous_ofReal.comp (continuous_gaussianPDFReal_uncurry _)
    exact this.measurable.aemeasurable

end Law

section Density

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε)

theorem memLp_add_mul (hν2 : MemLp id 2 ν) :
    MemLp (fun p : ℝ × ℝ => p.1 + ε * p.2) 2 (ν.prod (gaussianReal 0 1)) := by
  have h1 : MemLp (fun p : ℝ × ℝ => p.1) 2 (ν.prod (gaussianReal 0 1)) := hν2.comp_fst _
  have h2 : MemLp (fun p : ℝ × ℝ => p.2) 2 (ν.prod (gaussianReal 0 1)) :=
    (memLp_id_gaussianReal 2).comp_snd ν
  exact h1.add (h2.const_mul ε)

include hε in
theorem isSteinDensity_smoothDensity (hν2 : MemLp id 2 ν) (hν0 : ∫ w, w ∂ν = 0) :
    IsSteinDensity (smoothDensity ν ε) := by
  set ρ := smoothDensity ν ε with hρ
  have hcont : Continuous ρ := continuous_smoothDensity hε
  have hpos : ∀ x, 0 < ρ x := smoothDensity_pos hε
  have hlaw := prod_map_add_mul_eq (ν := ν) hε
  have hmeas : Measurable fun p : ℝ × ℝ => p.1 + ε * p.2 := by fun_prop
  have hprob : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (ρ x)) := by
    rw [← hlaw]; infer_instance
  have hlint : ∫⁻ x, ENNReal.ofReal (ρ x) = 1 := by
    have := hprob.measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hint : Integrable ρ := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.enorm_eq_ofReal_abs, abs_of_pos (hpos _)]
    rw [hlint]; exact ENNReal.one_lt_top
  have hint1 : ∫ x, ρ x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => (hpos x).le)
      hcont.aestronglyMeasurable, hlint]; simp
  have hm : Measurable fun x => ENNReal.ofReal (ρ x) :=
    ENNReal.measurable_ofReal.comp hcont.measurable
  have hdens : ∀ f : ℝ → ℝ, Integrable f (volume.withDensity fun x => ENNReal.ofReal (ρ x)) ↔
      Integrable (fun x => ρ x * f x) := fun f => by
    rw [integrable_withDensity_iff_integrable_smul' hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integrable_congr (Filter.Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hpos x).le]
  have hML : MemLp id 2 (volume.withDensity fun x => ENNReal.ofReal (ρ x)) := by
    rw [← hlaw, memLp_map_measure_iff aestronglyMeasurable_id hmeas.aemeasurable]
    exact memLp_add_mul hν2
  refine ⟨hcont, hpos, hint, hint1, ?_, ?_⟩
  · have := (hdens _).1 hML.integrable_sq
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [id]; ring
  · have h1 : ∫ x, x * ρ x = ∫ x, x ∂(volume.withDensity fun x => ENNReal.ofReal (ρ x)) := by
      rw [integral_withDensity_eq_integral_toReal_smul hm
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [ENNReal.toReal_ofReal (hpos x).le, mul_comm]
    rw [h1, ← hlaw, integral_map (f := fun x : ℝ => x) hmeas.aemeasurable
      measurable_id.aestronglyMeasurable]
    have hi1 : Integrable (fun p : ℝ × ℝ => p.1) (ν.prod (gaussianReal 0 1)) :=
      (hν2.comp_fst (gaussianReal 0 1)).integrable one_le_two
    have hi2 : Integrable (fun p : ℝ × ℝ => ε * p.2) (ν.prod (gaussianReal 0 1)) :=
      (((memLp_id_gaussianReal 2).comp_snd ν).const_mul ε).integrable one_le_two
    rw [integral_add hi1 hi2, integral_const_mul, integral_prod _ hi1]
    have h2 : ∫ p : ℝ × ℝ, p.2 ∂(ν.prod (gaussianReal 0 1)) = 0 := by
      have hi3 : Integrable (fun p : ℝ × ℝ => p.2) (ν.prod (gaussianReal 0 1)) :=
        ((memLp_id_gaussianReal 2).comp_snd ν).integrable one_le_two
      rw [integral_prod _ hi3]
      simp [integral_id_gaussianReal]
    rw [h2]
    simp [hν0]

end Density

section Stein

theorem deriv_comp_add_mul (φ : ℝ → ℝ) (w ε y : ℝ) :
    deriv (fun y => φ (w + ε * y)) y = ε * deriv φ (w + ε * y) := by
  have h1 : (fun y => φ (w + ε * y)) = fun y => (fun z => φ (z + w)) (ε * y) := by
    funext y; simp only [add_comm]
  rw [h1, deriv_comp_mul_left ε (fun z => φ (z + w)) y, smul_eq_mul, deriv_comp_add_const,
    add_comm w]

/-- Gaussian integration by parts for Lipschitz test functions. -/
theorem integral_gaussian_mul_lipschitz {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) (w ε : ℝ) :
    ∫ y, y * φ (w + ε * y) ∂(gaussianReal 0 1) = ε * ∫ y, deriv φ (w + ε * y) ∂(gaussianReal 0 1) := by
  have hρg := isSteinDensity_gaussianPDFReal
  have hψ : LipschitzWith (K * ‖ε‖₊) (fun y => φ (w + ε * y)) := by
    have h1 : LipschitzWith ‖ε‖₊ (fun y : ℝ => w + ε * y) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, Real.dist_eq, show w + ε * x - (w + ε * y) = ε * (x - y) by ring,
        abs_mul]
      simp
    exact hφ.comp h1
  have := (hρg.integral_mul_steinLaw hψ).2.2
  rw [steinLaw_gaussianPDFReal] at this
  simp only [steinKernel_gaussianPDFReal, one_mul, deriv_comp_add_mul] at this
  rw [this, integral_const_mul]

end Stein

section SteinSmooth

theorem memLp_comp_lipschitz {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun a => φ (f a)) 2 μ := by
  have h1 : LipschitzWith K (fun x => φ x - φ 0) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [Real.dist_eq] using hφ.dist_le_mul x y
  have h2 := h1.comp_memLp (by simp) hf
  have h3 : MemLp (fun _ : α => φ 0) 2 μ := memLp_const _
  have := h2.add h3
  convert this using 1
  funext a
  simp

theorem lipschitzWith_add_const {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) (c : ℝ) :
    LipschitzWith K (fun z => φ (z + c)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa [dist_add_right] using hφ.dist_le_mul (x + c) (y + c)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W T : Ω → ℝ}

/-- `T + ε²` is a Stein coefficient for `W + ε Y` (Chatterjee, proof of Thm 1.2). -/
theorem isSteinCoeff_smooth (hW : Measurable W) (hT : Measurable T) (hW2 : MemLp W 2 P) {M : ℝ}
    (hTM : ∀ ω, |T ω| ≤ M) (hS : IsSteinCoeff P W T) (ε : ℝ) :
    IsSteinCoeff (P.prod (gaussianReal 0 1)) (fun q => W q.1 + ε * q.2)
      (fun q => T q.1 + ε ^ 2) := by
  intro φ K hφ
  set γ := gaussianReal 0 1 with hγ
  have hD : ∀ x, |deriv φ x| ≤ K := fun x => by simpa using norm_deriv_le_of_lipschitz (x₀ := x) hφ
  have hDm : Measurable (deriv φ) := measurable_deriv φ
  have hφc := hφ.continuous
  have hWf : MemLp (fun q : Ω × ℝ => W q.1) 2 (P.prod γ) := hW2.comp_fst γ
  have hYs : MemLp (fun q : Ω × ℝ => q.2) 2 (P.prod γ) :=
    (memLp_id_gaussianReal 2).comp_snd P
  have hWe : MemLp (fun q : Ω × ℝ => W q.1 + ε * q.2) 2 (P.prod γ) :=
    hWf.add (hYs.const_mul ε)
  have hφW : MemLp (fun q : Ω × ℝ => φ (W q.1 + ε * q.2)) 2 (P.prod γ) :=
    memLp_comp_lipschitz hφ hWe
  have iA : Integrable (fun q : Ω × ℝ => W q.1 * φ (W q.1 + ε * q.2)) (P.prod γ) :=
    hWf.integrable_mul hφW
  have iB : Integrable (fun q : Ω × ℝ => q.2 * φ (W q.1 + ε * q.2)) (P.prod γ) :=
    hYs.integrable_mul hφW
  have hDmeas : Measurable fun q : Ω × ℝ => deriv φ (W q.1 + ε * q.2) := by fun_prop
  have iD : Integrable (fun q : Ω × ℝ => deriv φ (W q.1 + ε * q.2)) (P.prod γ) :=
    Integrable.of_bound (C := K) hDmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hD _)
  have iTD : Integrable (fun q : Ω × ℝ => T q.1 * deriv φ (W q.1 + ε * q.2)) (P.prod γ) := by
    refine Integrable.of_bound (C := M * K) ((hT.comp measurable_fst).mul hDmeas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hTM _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hTM q.1))
  -- the `∫ A` term
  have hA : ∫ q : Ω × ℝ, W q.1 * φ (W q.1 + ε * q.2) ∂(P.prod γ)
      = ∫ q : Ω × ℝ, T q.1 * deriv φ (W q.1 + ε * q.2) ∂(P.prod γ) := by
    rw [integral_prod_symm _ iA, integral_prod_symm _ iTD]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have := hS (fun z => φ (z + ε * y)) K (lipschitzWith_add_const hφ _)
    simp only [deriv_comp_add_const] at this
    simpa [add_comm] using this
  -- the `∫ B` term
  have hB : ∫ q : Ω × ℝ, q.2 * φ (W q.1 + ε * q.2) ∂(P.prod γ)
      = ε * ∫ q : Ω × ℝ, deriv φ (W q.1 + ε * q.2) ∂(P.prod γ) := by
    rw [integral_prod _ iB, integral_prod _ iD, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    exact integral_gaussian_mul_lipschitz hφ (W ω) ε
  have e1 : (fun q : Ω × ℝ => (W q.1 + ε * q.2) * φ (W q.1 + ε * q.2))
      = fun q => W q.1 * φ (W q.1 + ε * q.2) + ε * (q.2 * φ (W q.1 + ε * q.2)) := by
    funext q; ring
  have e2 : (fun q : Ω × ℝ => (T q.1 + ε ^ 2) * deriv φ (W q.1 + ε * q.2))
      = fun q => T q.1 * deriv φ (W q.1 + ε * q.2) + ε ^ 2 * deriv φ (W q.1 + ε * q.2) := by
    funext q; ring
  simp only [e1, e2]
  rw [integral_add iA (iB.const_mul ε), integral_const_mul, integral_add iTD (iD.const_mul _),
    integral_const_mul, hA, hB]
  ring

end SteinSmooth

section Coupling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W T : Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem hasLaw_pair_prod (hW : Measurable W) :
    HasLaw (fun q : Ω × ℝ => (W q.1, q.2)) ((P.map W).prod (gaussianReal 0 1))
      (P.prod (gaussianReal 0 1)) := by
  refine ⟨by fun_prop, ?_⟩
  have := Measure.map_prod_map P (gaussianReal 0 1) hW measurable_id
  rw [Measure.map_id] at this
  rw [this]
  rfl

/-- The smoothed coupling at level `ε > 0`. -/
theorem exists_coupling_smooth (hW : Measurable W) (hT : Measurable T) (hW2 : MemLp W 2 P)
    (hW0 : ∫ ω, W ω ∂P = 0) {M : ℝ} (hTM : ∀ ω, |T ω| ≤ M) (hS : IsSteinCoeff P W T) {σ : ℝ}
    (hσ : 0 < σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
      π.map Prod.fst = (P.prod (gaussianReal 0 1)).map (fun q => W q.1 + ε * q.2) ∧
      π.map Prod.snd = gaussianReal 0 (σ ^ 2 + ε ^ 2).toNNReal ∧
      ∀ θ : ℝ, ∫⁻ p, ENNReal.ofReal (Real.exp (θ * |p.1 - p.2|)) ∂π
        ≤ 2 * ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * θ ^ 2 * (T ω - σ ^ 2) ^ 2 / σ ^ 2)) ∂P := by
  set γ := gaussianReal 0 1 with hγ
  set ν : Measure ℝ := P.map W with hν
  have hν2 : MemLp id 2 ν := (memLp_map_measure_iff aestronglyMeasurable_id hW.aemeasurable).2 hW2
  have hν0 : ∫ w, w ∂ν = 0 := by
    rw [hν, integral_map (f := fun x : ℝ => x) hW.aemeasurable measurable_id.aestronglyMeasurable]
    exact hW0
  have hρ := isSteinDensity_smoothDensity (ν := ν) hε hν2 hν0
  have hlawQ : HasLaw (fun q : Ω × ℝ => W q.1 + ε * q.2) (steinLaw (smoothDensity ν ε))
      (P.prod γ) := by
    have h2 : HasLaw (fun p : ℝ × ℝ => p.1 + ε * p.2) (steinLaw (smoothDensity ν ε)) (ν.prod γ) :=
      ⟨by fun_prop, prod_map_add_mul_eq hε⟩
    exact h2.comp (hasLaw_pair_prod hW)
  have hSε := isSteinCoeff_smooth hW hT hW2 hTM hS ε
  have hσε : 0 < Real.sqrt (σ ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨π, hπ, h1, h2, h3⟩ := exists_coupling_of_steinDensity hρ hlawQ
    (T := fun q : Ω × ℝ => T q.1 + ε ^ 2) ((hT.comp measurable_fst).add measurable_const)
    (M := M + ε ^ 2) (fun q => (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg ε)]; linarith [hTM q.1])) hSε hσε
  have hsq : Real.sqrt (σ ^ 2 + ε ^ 2) ^ 2 = σ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨π, hπ, by rw [h1, hlawQ.map_eq], by rw [h2, hsq], fun θ => (h3 θ).trans ?_⟩
  gcongr
  rw [← (measurePreserving_fst (μ := P) (ν := γ)).lintegral_comp
    (f := fun ω => ENNReal.ofReal (Real.exp (2 * θ ^ 2 * (T ω - σ ^ 2) ^ 2 / σ ^ 2)))
    (by fun_prop)]
  refine lintegral_mono fun q => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [hsq]
  have : T q.1 + ε ^ 2 - (σ ^ 2 + ε ^ 2) = T q.1 - σ ^ 2 := by ring
  rw [this]
  have h0 : 0 ≤ 2 * θ ^ 2 * (T q.1 - σ ^ 2) ^ 2 := by positivity
  exact div_le_div_of_nonneg_left h0 (by positivity) (by linarith [sq_nonneg ε])

end Coupling

end

end DirectedUST.Infrastructure.KMT
