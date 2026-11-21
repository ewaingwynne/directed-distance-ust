module

public import DirectedUST.Infrastructure.KMT.FellerChain
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Moments, Gaussian integrals and uniform integrability for Lemma 2.1 (KM2b)

* fourth-moment and second-moment integrability from `SubGaussianBound`;
* Gaussian moment integrals (`∫ g = 0`, `∫ g² = 1`, `gaussFourth`), the chain kernel as a map of a
  product measure (`gaussStep_comp_eq_map`) and the integrated invariance identity
  (`integral_invariant_step`);
* `tendsto_integral_linear_growth`: weak convergence with a uniform sub-Gaussian bound gives
  convergence of integrals of continuous functions of linear growth.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

theorem pow_four_le_exp_add_exp (y : ℝ) : y ^ 4 ≤ 24 * (Real.exp y + Real.exp (-y)) := by
  have h : ∀ t : ℝ, 0 ≤ t → t ^ 4 ≤ 24 * Real.exp t := fun t ht => by
    have := Real.pow_div_factorial_le_exp t ht 4
    have h24 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h24, div_le_iff₀ (by norm_num)] at this
    linarith
  rcases le_total 0 y with hy | hy
  · have := h y hy
    have := Real.exp_pos (-y)
    linarith
  · have := h (-y) (neg_nonneg.2 hy)
    have := Real.exp_pos y
    have e4 : (-y) ^ 4 = y ^ 4 := by ring
    linarith

theorem lintegral_inner_pow_four_le {b : ℝ} {ν : Measure E} (hν : SubGaussianBound b ν) {u : E}
    (hu : ‖u‖ = 1) :
    ∫⁻ x, ENNReal.ofReal (⟪u, x⟫ ^ 4) ∂ν ≤ ENNReal.ofReal (48 * Real.exp b) := by
  have h1 := hν u
  have h2 := hν (-u)
  simp only [hu, norm_neg, inner_neg_left, one_pow, mul_one] at h1 h2
  calc ∫⁻ x, ENNReal.ofReal (⟪u, x⟫ ^ 4) ∂ν
      ≤ ∫⁻ x, (24 * (ENNReal.ofReal (Real.exp ⟪u, x⟫) + ENNReal.ofReal (Real.exp (-⟪u, x⟫)))) ∂ν :=
        lintegral_mono fun x => by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
            ← ENNReal.ofReal_ofNat 24, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (pow_four_le_exp_add_exp _)
    _ = 24 * (∫⁻ x, ENNReal.ofReal (Real.exp ⟪u, x⟫) ∂ν
          + ∫⁻ x, ENNReal.ofReal (Real.exp (-⟪u, x⟫)) ∂ν) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
    _ ≤ 24 * (ENNReal.ofReal (Real.exp b) + ENNReal.ofReal (Real.exp b)) := by gcongr
    _ = ENNReal.ofReal (48 * Real.exp b) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_ofNat 24, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

theorem lintegral_norm_pow_four_le {b : ℝ} {ν : Measure E} (hν : SubGaussianBound b ν) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4) ∂ν
      ≤ ENNReal.ofReal (48 * Real.exp b * (Module.finrank ℝ E) ^ 2) := by
  let bs := stdOrthonormalBasis ℝ E
  set n := Module.finrank ℝ E with hn
  have hx : ∀ x : E, ‖x‖ ^ 4 ≤ n * ∑ i, ⟪bs i, x⟫ ^ 4 := fun x => by
    have h1 : ‖x‖ ^ 2 = ∑ i, ⟪bs i, x⟫ ^ 2 := by
      rw [← bs.sum_sq_norm_inner_right x]; simp [Real.norm_eq_abs, sq_abs]
    have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => ⟪bs i, x⟫ ^ 2)
    simp only [Finset.card_univ, Fintype.card_fin, ← pow_mul] at h2
    calc ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
      _ = (∑ i, ⟪bs i, x⟫ ^ 2) ^ 2 := by rw [h1]
      _ ≤ _ := h2
  have hnn : ∀ x : E, 0 ≤ ∑ i, ⟪bs i, x⟫ ^ 4 := fun x =>
    Finset.sum_nonneg fun i _ => by positivity
  calc ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4) ∂ν
      ≤ ∫⁻ x, ENNReal.ofReal (n * ∑ i, ⟪bs i, x⟫ ^ 4) ∂ν :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hx x)
    _ = ∫⁻ x, (n : ℝ≥0∞) * ∑ i, ENNReal.ofReal (⟪bs i, x⟫ ^ 4) ∂ν := by
        refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    _ = (n : ℝ≥0∞) * ∑ i, ∫⁻ x, ENNReal.ofReal (⟪bs i, x⟫ ^ 4) ∂ν := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ (fun i _ => by fun_prop)]
    _ ≤ (n : ℝ≥0∞) * ∑ _i : Fin n, ENNReal.ofReal (48 * Real.exp b) := by
        gcongr with i
        exact lintegral_inner_pow_four_le hν (bs.orthonormal.1 i)
    _ = ENNReal.ofReal (48 * Real.exp b * (n : ℝ) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

theorem integrable_integral_le_of_lintegral {ν : Measure E} {F : E → ℝ} (hF : Measurable F)
    (h0 : ∀ x, 0 ≤ F x) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∫⁻ x, ENNReal.ofReal (F x) ∂ν ≤ ENNReal.ofReal C) :
    Integrable F ν ∧ ∫ x, F x ∂ν ≤ C := by
  refine ⟨⟨hF.aestronglyMeasurable, ?_⟩, ?_⟩
  · exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2 (lt_of_le_of_lt hC ENNReal.ofReal_lt_top)
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hF.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hC0 hC


theorem SubGaussianBound.integrable_norm_sq {b : ℝ} {ν : Measure E} (hν : SubGaussianBound b ν) :
    Integrable (fun x => ‖x‖ ^ 2) ν ∧
      ∫ x, ‖x‖ ^ 2 ∂ν ≤ 4 * Real.exp b * (Module.finrank ℝ E : ℝ) := by
  refine integrable_integral_le_of_lintegral (by fun_prop) (fun x => by positivity)
    (by positivity) ?_
  refine (lintegral_norm_sq_le hν).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]

theorem SubGaussianBound.integrable_norm_pow_four {b : ℝ} {ν : Measure E}
    (hν : SubGaussianBound b ν) :
    Integrable (fun x => ‖x‖ ^ 4) ν ∧
      ∫ x, ‖x‖ ^ 4 ∂ν ≤ 48 * Real.exp b * (Module.finrank ℝ E : ℝ) ^ 2 :=
  integrable_integral_le_of_lintegral (by fun_prop) (fun x => by positivity)
    (by positivity) (lintegral_norm_pow_four_le hν)

theorem SubGaussianBound.integrable_norm {b : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]
    (hν : SubGaussianBound b ν) : Integrable (fun x => ‖x‖) ν := by
  have h2 := hν.integrable_norm_sq.1
  refine ((integrable_const (1 : ℝ)).add h2).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  simp only [norm_norm]
  show ‖x‖ ≤ 1 + ‖x‖ ^ 2
  nlinarith [sq_nonneg (‖x‖ - 1)]

end

section

section Gauss

theorem integrable_gaussianReal_pow (k : ℕ) :
    Integrable (fun g : ℝ => g ^ k) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0))
  have h' : MemLp id (k : ℝ≥0∞) (gaussianReal 0 1) := by simpa using h
  have := h'.integrable_norm_pow'
  refine this.mono' ((measurable_id.pow_const k).aestronglyMeasurable) (Eventually.of_forall fun g => ?_)
  simp [norm_pow]

theorem integral_gaussianReal_id : ∫ g, g ∂gaussianReal 0 1 = 0 := by
  simpa using integral_id_gaussianReal (μ := 0) (v := 1)

theorem integral_gaussianReal_sq : ∫ g : ℝ, g ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa [integral_gaussianReal_id] using h

theorem integral_quad_gaussianReal (a c₁ c₂ : ℝ) :
    ∫ g : ℝ, (a + c₁ * g + c₂ * g ^ 2) ∂gaussianReal 0 1 = a + c₂ := by
  have h1 : Integrable (fun g : ℝ => g) (gaussianReal 0 1) := by
    simpa using integrable_gaussianReal_pow 1
  have h2 := integrable_gaussianReal_pow 2
  have hi : Integrable (fun g : ℝ => a + c₁ * g) (gaussianReal 0 1) :=
    (integrable_const a).add (h1.const_mul c₁)
  rw [integral_add hi (h2.const_mul c₂),
    integral_add (integrable_const a) (h1.const_mul c₁), integral_const_mul, integral_const_mul,
    integral_gaussianReal_id, integral_gaussianReal_sq]
  simp

/-- The fourth moment of the standard Gaussian (a harmless constant). -/
noncomputable def gaussFourth : ℝ := ∫ g : ℝ, g ^ 4 ∂gaussianReal 0 1

theorem integral_even_gaussianReal (α β κ : ℝ) :
    ∫ g : ℝ, (α + β * g ^ 2 + κ * g ^ 4) ∂gaussianReal 0 1 = α + β + κ * gaussFourth := by
  have h2 := integrable_gaussianReal_pow 2
  have h4 := integrable_gaussianReal_pow 4
  have hi : Integrable (fun g : ℝ => α + β * g ^ 2) (gaussianReal 0 1) :=
    (integrable_const α).add (h2.const_mul β)
  rw [integral_add hi (h4.const_mul κ), integral_add (integrable_const α) (h2.const_mul β),
    integral_const_mul, integral_const_mul, integral_gaussianReal_sq]
  simp [gaussFourth]

theorem gaussFourth_nonneg : 0 ≤ gaussFourth :=
  integral_nonneg fun g => by positivity

end Gauss

section Chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

theorem gaussStep_comp_eq_map (e : ℝ) {s : E → E} (hs : Continuous s) (μ : Measure E)
    [IsProbabilityMeasure μ] :
    gaussStep e hs ∘ₘ μ = (μ.prod (gaussianReal 0 1)).map (gaussStepMap e s) := by
  have hΦ := (continuous_gaussStepMap e hs).measurable
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hΦ hA, Measure.prod_apply (hΦ hA),
    Measure.bind_apply hA (Kernel.aemeasurable _)]
  refine lintegral_congr fun x => ?_
  change (((gaussianReal 0 1).map (Prod.mk x)).map (gaussStepMap e s)) A = _
  rw [Measure.map_apply hΦ hA, Measure.map_apply measurable_prodMk_left (hΦ hA)]

/-- **Invariance, integral form.** -/
theorem integral_invariant_step (e : ℝ) {s : E → E} (hs : Continuous s) {μ : Measure E}
    [IsProbabilityMeasure μ] (hinv : gaussStep e hs ∘ₘ μ = μ) {f : E → ℝ} (hf : Continuous f)
    (hint : Integrable f μ) :
    Integrable (fun x => ∫ g, (f ((1 - e) • x + g • s x) - f x) ∂gaussianReal 0 1) μ ∧
    ∫ x, (∫ g, (f ((1 - e) • x + g • s x) - f x) ∂gaussianReal 0 1) ∂μ = 0 := by
  set γ := gaussianReal 0 1 with hγ
  have hΦ := (continuous_gaussStepMap e hs).measurable
  have hmap : (μ.prod γ).map (gaussStepMap e s) = μ := by
    rw [← gaussStep_comp_eq_map e hs μ]; exact hinv
  have hint1 : Integrable (f ∘ gaussStepMap e s) (μ.prod γ) := by
    rw [← integrable_map_measure (by rw [hmap]; exact hf.aestronglyMeasurable) hΦ.aemeasurable,
      hmap]
    exact hint
  have hint2 : Integrable (fun p : E × ℝ => f p.1) (μ.prod γ) := hint.comp_fst γ
  have hF : Integrable (fun p : E × ℝ => f (gaussStepMap e s p) - f p.1) (μ.prod γ) :=
    hint1.sub hint2
  refine ⟨hF.integral_prod_left, ?_⟩
  have := integral_prod _ hF
  simp only at this
  have e1 : ∫ p, f (gaussStepMap e s p) ∂(μ.prod γ) = ∫ x, f x ∂μ := by
    rw [← integral_map hΦ.aemeasurable (by rw [hmap]; exact hf.aestronglyMeasurable), hmap]
  have e2 : ∫ p : E × ℝ, f p.1 ∂(μ.prod γ) = ∫ x, f x ∂μ := by
    rw [integral_prod _ hint2]; simp
  have h3 : ∫ p : E × ℝ, (f (gaussStepMap e s p) - f p.1) ∂(μ.prod γ)
      = ∫ p : E × ℝ, f (gaussStepMap e s p) ∂(μ.prod γ) - ∫ p : E × ℝ, f p.1 ∂(μ.prod γ) :=
    integral_sub hint1 hint2
  rw [h3, e1, e2, sub_self] at this
  exact this.symm

end Chain

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- A continuous radial cutoff: `1` on the ball of radius `K`, `0` outside the ball of radius `2K`. -/
noncomputable def radialCutoff (K : ℝ) (x : E) : ℝ := max 0 (min 1 (2 - ‖x‖ / K))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem continuous_radialCutoff (K : ℝ) : Continuous (radialCutoff (E := E) K) := by
  unfold radialCutoff; fun_prop

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem radialCutoff_nonneg (K : ℝ) (x : E) : 0 ≤ radialCutoff K x := le_max_left _ _

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem radialCutoff_le_one (K : ℝ) (x : E) : radialCutoff K x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem radialCutoff_eq_one {K : ℝ} (hK : 0 < K) {x : E} (hx : ‖x‖ ≤ K) : radialCutoff K x = 1 := by
  unfold radialCutoff
  have : 1 ≤ 2 - ‖x‖ / K := by
    have : ‖x‖ / K ≤ 1 := (div_le_one hK).2 hx
    linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem radialCutoff_eq_zero {K : ℝ} (hK : 0 < K) {x : E} (hx : 2 * K ≤ ‖x‖) :
    radialCutoff K x = 0 := by
  unfold radialCutoff
  have : 2 - ‖x‖ / K ≤ 0 := by
    have : 2 ≤ ‖x‖ / K := by rw [le_div_iff₀ hK]; linarith
    linarith
  rw [max_eq_left]
  exact (min_le_right _ _).trans this

/-- Truncating a continuous function of linear growth costs `O(1/K)` in `L¹` of any measure with
bounded second moment. -/
theorem abs_integral_sub_cutoff_le {ν : Measure E} [IsProbabilityMeasure ν] {C : ℝ}
    (hi2 : Integrable (fun x => ‖x‖ ^ 2) ν) (hn : Integrable (fun x => ‖x‖) ν)
    (hC : ∫ x, ‖x‖ ^ 2 ∂ν ≤ C) {h : E → ℝ} (hc : Continuous h) {A : ℝ}
    (hA : ∀ x, |h x| ≤ A * (1 + ‖x‖)) {K : ℝ} (hK : 1 ≤ K) :
    |∫ x, h x ∂ν - ∫ x, h x * radialCutoff K x ∂ν| ≤ 2 * A * C / K := by
  have hK0 : 0 < K := by linarith
  have hA0 : 0 ≤ A := by
    have := hA 0; simp at this; exact (abs_nonneg _).trans this
  have hint : Integrable h ν := by
    refine ((integrable_const A).add (hn.const_mul A)).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    show |h x| ≤ A + A * ‖x‖
    have := hA x; linarith
  have hintK : Integrable (fun x => h x * radialCutoff K x) ν := by
    refine hint.norm.mono' (hc.mul (continuous_radialCutoff K)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs (radialCutoff K x), abs_of_nonneg (radialCutoff_nonneg K x)]
    calc ‖h x‖ * radialCutoff K x ≤ ‖h x‖ * 1 := by
          gcongr; exact radialCutoff_le_one K x
      _ = ‖h x‖ := mul_one _
  rw [← integral_sub hint hintK]
  have hb : Integrable (fun x : E => (2 * A / K) * ‖x‖ ^ 2) ν := hi2.const_mul _
  have hpt : ∀ x : E, ‖h x - h x * radialCutoff K x‖ ≤ 2 * A / K * ‖x‖ ^ 2 := by
    intro x
    rw [Real.norm_eq_abs]
    have e1 : h x - h x * radialCutoff K x = h x * (1 - radialCutoff K x) := by ring
    rw [e1, abs_mul]
    by_cases hx : ‖x‖ ≤ K
    · rw [radialCutoff_eq_one hK0 hx]; simp; positivity
    · push Not at hx
      have h1 : |1 - radialCutoff K x| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [radialCutoff_le_one K x])]
        linarith [radialCutoff_nonneg K x]
      have h2 : |h x| ≤ 2 * A * ‖x‖ := by
        have := hA x
        have : 1 ≤ ‖x‖ := by linarith
        nlinarith
      calc |h x| * |1 - radialCutoff K x| ≤ |h x| * 1 := by gcongr
        _ ≤ 2 * A * ‖x‖ := by linarith
        _ ≤ 2 * A * (‖x‖ * (‖x‖ / K)) := by
            gcongr
            have : 1 ≤ ‖x‖ / K := by rw [le_div_iff₀ hK0]; linarith
            nlinarith [norm_nonneg x]
        _ = _ := by ring
  have := norm_integral_le_of_norm_le hb (Eventually.of_forall hpt)
  rw [integral_const_mul, Real.norm_eq_abs] at this
  refine this.trans ?_
  calc 2 * A / K * ∫ x, ‖x‖ ^ 2 ∂ν ≤ 2 * A / K * C := by gcongr
    _ = 2 * A * C / K := by ring


/-- Weak convergence plus a uniform sub-Gaussian bound gives convergence of integrals of
continuous functions of linear growth (uniform integrability). -/
theorem tendsto_integral_linear_growth {ι : Type*} {F : Filter ι} [F.NeBot]
    {νs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E} (hlim : Tendsto νs F (𝓝 μ))
    {b : ℝ} (hν : ∀ᶠ i in F, SubGaussianBound b (νs i : Measure E))
    {h : E → ℝ} (hc : Continuous h) {A : ℝ} (hA : ∀ x, |h x| ≤ A * (1 + ‖x‖)) :
    Tendsto (fun i => ∫ x, h x ∂(νs i : Measure E)) F (𝓝 (∫ x, h x ∂(μ : Measure E))) := by
  have hμ : SubGaussianBound b (μ : Measure E) := SubGaussianBound.of_tendsto hlim hν
  set C : ℝ := 4 * Real.exp b * (Module.finrank ℝ E : ℝ) with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hA0 : 0 ≤ A := by
    have := hA 0; simp at this; exact (abs_nonneg _).trans this
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K : ℝ := 6 * A * C / ε + 1 with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 6 * A * C / ε := by positivity
    linarith
  have hK0 : 0 < K := by linarith
  have hKε : 2 * A * C / K < ε / 3 := by
    rw [div_lt_iff₀ hK0]
    have : 6 * A * C = (6 * A * C / ε) * ε := by field_simp
    have h6 : 6 * A * C < ε * K := by
      have : ε * K = 6 * A * C + ε := by rw [hKdef]; field_simp
      linarith
    linarith
  have hbdK : ∀ x : E, ‖h x * radialCutoff K x‖ ≤ A * (1 + 2 * K) := fun x => by
    rw [norm_mul, Real.norm_eq_abs (radialCutoff K x), abs_of_nonneg (radialCutoff_nonneg K x),
      Real.norm_eq_abs]
    by_cases hx : ‖x‖ < 2 * K
    · calc |h x| * radialCutoff K x ≤ |h x| * 1 := by gcongr; exact radialCutoff_le_one K x
        _ ≤ A * (1 + ‖x‖) := by rw [mul_one]; exact hA x
        _ ≤ A * (1 + 2 * K) := by gcongr
    · rw [radialCutoff_eq_zero hK0 (not_lt.1 hx)]; simp; positivity
  let gK : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => h x * radialCutoff K x) (hc.mul (continuous_radialCutoff K)) (A * (1 + 2 * K)) hbdK
  have hgK : Tendsto (fun i => ∫ x, gK x ∂(νs i : Measure E)) F (𝓝 (∫ x, gK x ∂(μ : Measure E))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim gK
  have hgK' := (Metric.tendsto_nhds.1 hgK) (ε / 3) (by positivity)
  filter_upwards [hgK', hν] with i hi hsg
  have hdiff : ∀ (ν : Measure E) [IsProbabilityMeasure ν], SubGaussianBound b ν →
      |∫ x, h x ∂ν - ∫ x, gK x ∂ν| ≤ 2 * A * C / K := fun ν _ hs =>
    abs_integral_sub_cutoff_le hs.integrable_norm_sq.1 hs.integrable_norm
      hs.integrable_norm_sq.2 hc hA hK1
  have h1 := hdiff (νs i : Measure E) hsg
  have h2 := hdiff (μ : Measure E) hμ
  rw [Real.dist_eq] at hi ⊢
  have := abs_sub_le (∫ x, h x ∂(νs i : Measure E)) (∫ x, gK x ∂(νs i : Measure E))
    (∫ x, h x ∂(μ : Measure E))
  have h3 := abs_sub_le (∫ x, gK x ∂(νs i : Measure E)) (∫ x, gK x ∂(μ : Measure E))
    (∫ x, h x ∂(μ : Measure E))
  rw [abs_sub_comm (∫ x, gK x ∂(μ : Measure E))] at h3
  linarith

end

end

end DirectedUST.Infrastructure.KMT
