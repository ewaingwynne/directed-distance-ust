module

public import DirectedUST.Infrastructure.KMT.StationaryTaylor
public import DirectedUST.Infrastructure.KMT.StationaryMoments

/-!
# One step of the Feller chain against a `C²` test function (KM2b)

For the chain `X' = (1 - e) X + √(2e) g v(X)` (rank-one case `A = v vᵀ`) and a test function `f`
(`IsTestFn`: `C²`, `∇f` and `Hess f` bounded, `Hess f` uniformly continuous), an invariant law `μ` of
the chain satisfies
`|E⟨X, ∇f(X)⟩ - E Hess f(X)(v, v)| ≤ O(e)` (`main_bound`), with the explicit constants of
Chatterjee's Taylor argument.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

section

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The displacement `Y = -e x + (g √(2e)) v(x)` of the chain. -/
noncomputable def stepDisp (e : ℝ) (v : E → E) (x : E) (g : ℝ) : E :=
  (-e) • x + (g * Real.sqrt (2 * e)) • v x

theorem step_eq (e : ℝ) (v : E → E) (x : E) (g : ℝ) :
    (1 - e) • x + g • (Real.sqrt (2 * e) • v x) = x + stepDisp e v x g := by
  unfold stepDisp
  rw [smul_smul, mul_comm g, sub_smul, one_smul, neg_smul]
  abel

theorem norm_stepDisp_sq_le {e b : ℝ} (he : 0 ≤ e) {v : E → E}
    (hvb : ∀ x, ‖v x‖ ^ 2 ≤ b) (x : E) (g : ℝ) :
    ‖stepDisp e v x g‖ ^ 2 ≤ 2 * e ^ 2 * ‖x‖ ^ 2 + 4 * e * b * g ^ 2 := by
  unfold stepDisp
  have h1 : ‖(-e) • x‖ = e * ‖x‖ := by rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg he]
  have h2 : ‖(g * Real.sqrt (2 * e)) • v x‖ ^ 2 = g ^ 2 * (2 * e) * ‖v x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by linarith)]
  have h3 : ‖(-e) • x + (g * Real.sqrt (2 * e)) • v x‖
      ≤ e * ‖x‖ + ‖(g * Real.sqrt (2 * e)) • v x‖ := by
    rw [← h1]; exact norm_add_le _ _
  have h4 := hvb x
  have h5 : 0 ≤ ‖(g * Real.sqrt (2 * e)) • v x‖ := norm_nonneg _
  calc ‖(-e) • x + (g * Real.sqrt (2 * e)) • v x‖ ^ 2
      ≤ (e * ‖x‖ + ‖(g * Real.sqrt (2 * e)) • v x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ ≤ 2 * (e * ‖x‖) ^ 2 + 2 * ‖(g * Real.sqrt (2 * e)) • v x‖ ^ 2 := by
        nlinarith [sq_nonneg (e * ‖x‖ - ‖(g * Real.sqrt (2 * e)) • v x‖)]
    _ ≤ _ := by
        rw [h2]
        have : g ^ 2 * (2 * e) * ‖v x‖ ^ 2 ≤ g ^ 2 * (2 * e) * b :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        nlinarith [this]

theorem norm_stepDisp_pow_four_le {e b : ℝ} (he : 0 ≤ e) {v : E → E}
    (hvb : ∀ x, ‖v x‖ ^ 2 ≤ b) (x : E) (g : ℝ) :
    ‖stepDisp e v x g‖ ^ 4 ≤ 8 * e ^ 4 * ‖x‖ ^ 4 + 32 * e ^ 2 * b ^ 2 * g ^ 4 := by
  have h := norm_stepDisp_sq_le he hvb x g
  have h0 : 0 ≤ ‖stepDisp e v x g‖ ^ 2 := by positivity
  calc ‖stepDisp e v x g‖ ^ 4 = (‖stepDisp e v x g‖ ^ 2) ^ 2 := by ring
    _ ≤ (2 * e ^ 2 * ‖x‖ ^ 2 + 4 * e * b * g ^ 2) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ ≤ _ := by nlinarith [sq_nonneg (2 * e ^ 2 * ‖x‖ ^ 2 - 4 * e * b * g ^ 2)]

theorem taylor_poly_expand (Df : E →L[ℝ] ℝ) (H : E →L[ℝ] E →L[ℝ] ℝ) (x w : E) (e s g : ℝ) :
    Df ((-e) • x + (g * s) • w) + 1 / 2 * H ((-e) • x + (g * s) • w) ((-e) • x + (g * s) • w)
      = (-e * Df x + 1 / 2 * e ^ 2 * H x x)
        + (s * Df w - 1 / 2 * e * s * (H x w + H w x)) * g
        + (1 / 2 * s ^ 2 * H w w) * g ^ 2 := by
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  ring

end Pointwise


section Remainder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The test-function class of the Lemma 2.1 core: `f ∈ C²`, `∇f` and `Hess f` bounded and
`Hess f` uniformly continuous (the hypothesis "`∇f` uniformly continuous" of the source is not
needed). -/
structure IsTestFn (f : E → ℝ) (M₁ M₂ : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 f
  grad_le : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁
  hess_le : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂
  hess_uc : UniformContinuous (fderiv ℝ (fderiv ℝ f))

/-- Non-vacuity: continuous linear functionals are test functions. -/
theorem isTestFn_clm (a : E →L[ℝ] ℝ) : IsTestFn (fun x => a x) ‖a‖ 0 where
  contDiff := a.contDiff
  grad_le x := by rw [a.fderiv]
  hess_le x := by
    have : fderiv ℝ (fderiv ℝ (fun x => a x)) = fun _ => 0 := by
      funext x; rw [show fderiv ℝ (fun x => a x) = fun _ => a from funext fun x => a.fderiv]; simp
    simp only [this]
    exact (norm_zero (E := E →L[ℝ] E →L[ℝ] ℝ)).le
  hess_uc := by
    have : fderiv ℝ (fderiv ℝ (fun x => a x)) = fun _ => 0 := by
      funext x; rw [show fderiv ℝ (fun x => a x) = fun _ => a from funext fun x => a.fderiv]; simp
    rw [this]; exact uniformContinuous_const

theorem IsTestFn.nonneg_M₂ {f : E → ℝ} {M₁ M₂ : ℝ} (h : IsTestFn f M₁ M₂) (x : E) : 0 ≤ M₂ :=
  (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)).trans (h.hess_le x)

/-- The second-order Taylor remainder. -/
noncomputable def taylorRem (f : E → ℝ) (x y : E) : ℝ :=
  f (x + y) - f x - fderiv ℝ f x y - 1 / 2 * fderiv ℝ (fderiv ℝ f) x y y

theorem abs_taylorRem_le_two {f : E → ℝ} {M₁ M₂ : ℝ} (h : IsTestFn f M₁ M₂) (x y : E) :
    |taylorRem f x y| ≤ 2 * M₂ * ‖y‖ ^ 2 := by
  refine (taylor_remainder_le h.contDiff x y (c := 2 * M₂) fun t _ => ?_).trans_eq rfl
  calc ‖fderiv ℝ (fderiv ℝ f) (x + t • y) - fderiv ℝ (fderiv ℝ f) x‖
      ≤ ‖fderiv ℝ (fderiv ℝ f) (x + t • y)‖ + ‖fderiv ℝ (fderiv ℝ f) x‖ :=
        norm_sub_le (fderiv ℝ (fderiv ℝ f) (x + t • y)) (fderiv ℝ (fderiv ℝ f) x)
    _ ≤ M₂ + M₂ := add_le_add (h.hess_le _) (h.hess_le _)
    _ = 2 * M₂ := by ring

theorem abs_taylorRem_le_small {f : E → ℝ} {M₁ M₂ : ℝ} (h : IsTestFn f M₁ M₂) {η δ : ℝ}
    (hη : ∀ a a' : E, dist a a' < δ →
      ‖fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) a'‖ ≤ η)
    (x y : E) (hy : ‖y‖ < δ) : |taylorRem f x y| ≤ η * ‖y‖ ^ 2 := by
  refine taylor_remainder_le h.contDiff x y (c := η) fun t ht => ?_
  refine hη _ _ ?_
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc t * ‖y‖ ≤ 1 * ‖y‖ := by gcongr; exact ht.2
    _ < δ := by rwa [one_mul]

theorem abs_taylorRem_le_mix {f : E → ℝ} {M₁ M₂ : ℝ} (h : IsTestFn f M₁ M₂) {η δ : ℝ} (hη0 : 0 ≤ η)
    (hδ : 0 < δ)
    (hη : ∀ a a' : E, dist a a' < δ →
      ‖fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) a'‖ ≤ η)
    (x y : E) :
    |taylorRem f x y| ≤ η * ‖y‖ ^ 2 + (2 * M₂ / δ ^ 2) * ‖y‖ ^ 4 := by
  have hM := h.nonneg_M₂ x
  have h4 : 0 ≤ (2 * M₂ / δ ^ 2) * ‖y‖ ^ 4 := by positivity
  have h2 : 0 ≤ η * ‖y‖ ^ 2 := by positivity
  by_cases hy : ‖y‖ < δ
  · exact (abs_taylorRem_le_small h hη x y hy).trans (by linarith)
  · replace hy := not_lt.1 hy
    refine (abs_taylorRem_le_two h x y).trans ?_
    have : 2 * M₂ * ‖y‖ ^ 2 ≤ (2 * M₂ / δ ^ 2) * ‖y‖ ^ 4 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : δ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hδ.le hy 2
      have h5 : 0 ≤ 2 * M₂ * ‖y‖ ^ 2 := by positivity
      calc 2 * M₂ * ‖y‖ ^ 2 * δ ^ 2 ≤ 2 * M₂ * ‖y‖ ^ 2 * ‖y‖ ^ 2 := by gcongr
        _ = 2 * M₂ * ‖y‖ ^ 4 := by ring
    linarith

end Remainder


section InnerIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_taylorRem_stepDisp {f : E → ℝ} {M₁ M₂ : ℝ} (h : IsTestFn f M₁ M₂) (e : ℝ)
    (v : E → E) (x : E) : Continuous (fun g : ℝ => taylorRem f x (stepDisp e v x g)) := by
  have hf := h.contDiff.continuous
  unfold taylorRem stepDisp
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
theorem integrable_taylorRem_stepDisp {f : E → ℝ} {M₁ M₂ : ℝ} (h : IsTestFn f M₁ M₂) {e b : ℝ}
    (he : 0 ≤ e) {v : E → E} (hvb : ∀ x, ‖v x‖ ^ 2 ≤ b) (x : E) :
    Integrable (fun g : ℝ => taylorRem f x (stepDisp e v x g)) (gaussianReal 0 1) := by
  have hb : Integrable (fun g : ℝ => 2 * M₂ * (2 * e ^ 2 * ‖x‖ ^ 2) + (2 * M₂ * (4 * e * b)) * g ^ 2)
      (gaussianReal 0 1) :=
    (integrable_const _).add ((integrable_gaussianReal_pow 2).const_mul _)
  refine hb.mono' (continuous_taylorRem_stepDisp h e v x).aestronglyMeasurable
    (Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs]
  have hM := h.nonneg_M₂ x
  calc |taylorRem f x (stepDisp e v x g)| ≤ 2 * M₂ * ‖stepDisp e v x g‖ ^ 2 :=
        abs_taylorRem_le_two h _ _
    _ ≤ 2 * M₂ * (2 * e ^ 2 * ‖x‖ ^ 2 + 4 * e * b * g ^ 2) := by
        gcongr; exact norm_stepDisp_sq_le he hvb x g
    _ = _ := by ring

/-- The inner (Gaussian) integral of one step of the chain, with the Taylor remainder isolated. -/
theorem integral_step_eq {f : E → ℝ} {M₁ M₂ : ℝ} (h : IsTestFn f M₁ M₂) {e b : ℝ} (he : 0 ≤ e)
    {v : E → E} (hvb : ∀ x, ‖v x‖ ^ 2 ≤ b) (x : E) :
    ∫ g, (f ((1 - e) • x + g • (Real.sqrt (2 * e) • v x)) - f x) ∂gaussianReal 0 1
      = (-e * fderiv ℝ f x x + 1 / 2 * e ^ 2 * fderiv ℝ (fderiv ℝ f) x x x)
        + e * fderiv ℝ (fderiv ℝ f) x (v x) (v x)
        + ∫ g, taylorRem f x (stepDisp e v x g) ∂gaussianReal 0 1 := by
  set s := Real.sqrt (2 * e) with hs
  have hs2 : s ^ 2 = 2 * e := Real.sq_sqrt (by linarith)
  set a : ℝ := -e * fderiv ℝ f x x + 1 / 2 * e ^ 2 * fderiv ℝ (fderiv ℝ f) x x x
  set c₁ : ℝ := s * fderiv ℝ f x (v x) - 1 / 2 * e * s *
    (fderiv ℝ (fderiv ℝ f) x x (v x) + fderiv ℝ (fderiv ℝ f) x (v x) x)
  set c₂ : ℝ := 1 / 2 * s ^ 2 * fderiv ℝ (fderiv ℝ f) x (v x) (v x)
  have hpt : ∀ g : ℝ, f ((1 - e) • x + g • (s • v x)) - f x
      = (a + c₁ * g + c₂ * g ^ 2) + taylorRem f x (stepDisp e v x g) := by
    intro g
    have := taylor_poly_expand (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x) x (v x) e s g
    have hY : stepDisp e v x g = (-e) • x + (g * s) • v x := rfl
    rw [step_eq]
    unfold taylorRem
    rw [hY]
    rw [hY] at *
    simp only [a, c₁, c₂]
    linarith
  simp_rw [hpt]
  have hpoly : Integrable (fun g : ℝ => a + c₁ * g + c₂ * g ^ 2) (gaussianReal 0 1) := by
    have h1 : Integrable (fun g : ℝ => g) (gaussianReal 0 1) := by
      simpa using integrable_gaussianReal_pow 1
    exact ((integrable_const a).add (h1.const_mul c₁)).add
      ((integrable_gaussianReal_pow 2).const_mul c₂)
  rw [integral_add hpoly (integrable_taylorRem_stepDisp h he hvb x), integral_quad_gaussianReal]
  have : c₂ = e * fderiv ℝ (fderiv ℝ f) x (v x) (v x) := by
    simp only [c₂, hs2]; ring
  rw [this]

end InnerIntegral

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem abs_rho_le {f : E → ℝ} {M₁ M₂ : ℝ} (h : IsTestFn f M₁ M₂) {η δ : ℝ} (hη0 : 0 ≤ η)
    (hδ : 0 < δ)
    (hη : ∀ a a' : E, dist a a' < δ →
      ‖fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) a'‖ ≤ η)
    {e b : ℝ} (he : 0 ≤ e) {v : E → E} (hvb : ∀ x, ‖v x‖ ^ 2 ≤ b) (x : E) :
    |∫ g, taylorRem f x (stepDisp e v x g) ∂gaussianReal 0 1|
      ≤ (2 * η * e ^ 2) * ‖x‖ ^ 2 + (8 * (2 * M₂ / δ ^ 2) * e ^ 4) * ‖x‖ ^ 4
        + (4 * η * e * b + 32 * (2 * M₂ / δ ^ 2) * e ^ 2 * b ^ 2 * gaussFourth) := by
  set K := 2 * M₂ / δ ^ 2 with hK
  have hM := h.nonneg_M₂ x
  have hK0 : 0 ≤ K := by positivity
  have hb0 : 0 ≤ b := (sq_nonneg _).trans (hvb x) |>.trans' le_rfl
  have hbd : Integrable (fun g : ℝ => (η * (2 * e ^ 2 * ‖x‖ ^ 2) + K * (8 * e ^ 4 * ‖x‖ ^ 4))
      + (η * (4 * e * b)) * g ^ 2 + (K * (32 * e ^ 2 * b ^ 2)) * g ^ 4) (gaussianReal 0 1) :=
    (((integrable_const _).add ((integrable_gaussianReal_pow 2).const_mul _))).add
      ((integrable_gaussianReal_pow 4).const_mul _)
  have hle : ‖∫ g, taylorRem f x (stepDisp e v x g) ∂gaussianReal 0 1‖
      ≤ ∫ g : ℝ, ((η * (2 * e ^ 2 * ‖x‖ ^ 2) + K * (8 * e ^ 4 * ‖x‖ ^ 4))
      + (η * (4 * e * b)) * g ^ 2 + (K * (32 * e ^ 2 * b ^ 2)) * g ^ 4) ∂gaussianReal 0 1 := by
    refine norm_integral_le_of_norm_le hbd (Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_taylorRem_le_mix h hη0 hδ hη x _).trans ?_
    have h2 := norm_stepDisp_sq_le he hvb x g
    have h4 := norm_stepDisp_pow_four_le he hvb x g
    nlinarith [mul_le_mul_of_nonneg_left h2 hη0, mul_le_mul_of_nonneg_left h4 hK0]
  rw [integral_even_gaussianReal, Real.norm_eq_abs] at hle
  refine hle.trans (le_of_eq ?_)
  ring


omit [MeasurableSpace E] [BorelSpace E] in
theorem IsTestFn.abs_sub_le {f : E → ℝ} {M₁ M₂ : ℝ} (h : IsTestFn f M₁ M₂) (x y : E) :
    |f x - f y| ≤ M₁ * ‖x - y‖ := by
  have hd : ∀ z ∈ (Set.univ : Set E), DifferentiableAt ℝ f z := fun z _ =>
    (h.contDiff.differentiable (by norm_num)) z
  have := Convex.norm_image_sub_le_of_norm_fderiv_le hd (fun z _ => h.grad_le z) convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  rwa [Real.norm_eq_abs] at this

omit [MeasurableSpace E] [BorelSpace E] in
theorem IsTestFn.continuous_grad_apply {f : E → ℝ} {M₁ M₂ : ℝ} (h : IsTestFn f M₁ M₂) :
    Continuous fun x => fderiv ℝ f x x :=
  (h.contDiff.continuous_fderiv (by norm_num)).clm_apply continuous_id

omit [MeasurableSpace E] [BorelSpace E] in
theorem IsTestFn.continuous_hess {f : E → ℝ} {M₁ M₂ : ℝ} (h : IsTestFn f M₁ M₂) :
    Continuous (fderiv ℝ (fderiv ℝ f)) :=
  h.hess_uc.continuous


section Main

variable [SecondCountableTopology E]

/-- **One-step bound.**  An invariant law `μ` of the chain with step size `e` satisfies the
integration-by-parts identity up to an explicit error that is `O(e)` after the choice of `δ`. -/
theorem main_bound {f : E → ℝ} {M₁ M₂ : ℝ} (h : IsTestFn f M₁ M₂) {η δ : ℝ} (hη0 : 0 ≤ η)
    (hδ : 0 < δ)
    (hη : ∀ a a' : E, dist a a' < δ →
      ‖fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) a'‖ ≤ η)
    {e b : ℝ} (he0 : 0 < e) {v : E → E} (hv : Continuous v) (hvb : ∀ x, ‖v x‖ ^ 2 ≤ b)
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hinv : gaussStep e (hv.const_smul (Real.sqrt (2 * e))) ∘ₘ μ = μ)
    (hn : Integrable (fun x => ‖x‖) μ) {C₂ C₄ : ℝ}
    (hi2 : Integrable (fun x => ‖x‖ ^ 2) μ) (hi4 : Integrable (fun x => ‖x‖ ^ 4) μ)
    (hC2 : ∫ x, ‖x‖ ^ 2 ∂μ ≤ C₂) (hC4 : ∫ x, ‖x‖ ^ 4 ∂μ ≤ C₄) :
    |∫ x, fderiv ℝ f x x ∂μ - ∫ x, fderiv ℝ (fderiv ℝ f) x (v x) (v x) ∂μ|
      ≤ e / 2 * M₂ * C₂ +
        ((2 * η * e ^ 2) * C₂ + (8 * (2 * M₂ / δ ^ 2) * e ^ 4) * C₄
          + (4 * η * e * b + 32 * (2 * M₂ / δ ^ 2) * e ^ 2 * b ^ 2 * gaussFourth)) / e := by
  have he : 0 ≤ e := he0.le
  have hM : 0 ≤ M₂ := h.nonneg_M₂ 0
  have hb0 : 0 ≤ b := (sq_nonneg _).trans (hvb 0)
  have hfc := h.contDiff.continuous
  have hfi : Integrable f μ := by
    refine ((integrable_const |f 0|).add (hn.const_mul M₁)).mono' hfc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have := h.abs_sub_le x 0
    rw [sub_zero] at this
    rw [Real.norm_eq_abs]
    show |f x| ≤ |f 0| + M₁ * ‖x‖
    calc |f x| = |(f x - f 0) + f 0| := by ring_nf
      _ ≤ |f x - f 0| + |f 0| := abs_add_le _ _
      _ ≤ _ := by linarith
  obtain ⟨hAint, hA0⟩ := integral_invariant_step e (hv.const_smul (Real.sqrt (2 * e))) hinv hfc hfi
  set T1 : E → ℝ := fun x => fderiv ℝ f x x with hT1
  set T2 : E → ℝ := fun x => fderiv ℝ (fderiv ℝ f) x x x with hT2
  set T3 : E → ℝ := fun x => fderiv ℝ (fderiv ℝ f) x (v x) (v x) with hT3
  set ρ : E → ℝ := fun x => ∫ g, taylorRem f x (stepDisp e v x g) ∂gaussianReal 0 1 with hρ
  have hA : ∀ x, ∫ g, (f ((1 - e) • x + g • (Real.sqrt (2 * e) • v x)) - f x) ∂gaussianReal 0 1
      = (-e * T1 x + 1 / 2 * e ^ 2 * T2 x) + e * T3 x + ρ x := fun x =>
    integral_step_eq h he hvb x
  have hT1c : Continuous T1 := h.continuous_grad_apply
  have hT2c : Continuous T2 :=
    ((h.continuous_hess.clm_apply continuous_id).clm_apply continuous_id)
  have hT3c : Continuous T3 :=
    ((h.continuous_hess.clm_apply hv).clm_apply hv)
  have hT1b : ∀ x, |T1 x| ≤ M₁ * ‖x‖ := fun x => by
    calc |T1 x| = ‖fderiv ℝ f x x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ f x‖ * ‖x‖ := (fderiv ℝ f x).le_opNorm x
      _ ≤ M₁ * ‖x‖ := by gcongr; exact h.grad_le x
  have hT2b : ∀ x, |T2 x| ≤ M₂ * ‖x‖ ^ 2 := fun x => by
    calc |T2 x| = ‖fderiv ℝ (fderiv ℝ f) x x x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) x x‖ * ‖x‖ := (fderiv ℝ (fderiv ℝ f) x x).le_opNorm x
      _ ≤ (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖x‖) * ‖x‖ := by
          gcongr; exact (fderiv ℝ (fderiv ℝ f) x).le_opNorm x
      _ ≤ (M₂ * ‖x‖) * ‖x‖ := by gcongr; exact h.hess_le x
      _ = M₂ * ‖x‖ ^ 2 := by ring
  have hT3b : ∀ x, |T3 x| ≤ M₂ * b := fun x => by
    calc |T3 x| = ‖fderiv ℝ (fderiv ℝ f) x (v x) (v x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) x (v x)‖ * ‖v x‖ := (fderiv ℝ (fderiv ℝ f) x (v x)).le_opNorm _
      _ ≤ (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v x‖) * ‖v x‖ := by
          gcongr; exact (fderiv ℝ (fderiv ℝ f) x).le_opNorm _
      _ ≤ (M₂ * ‖v x‖) * ‖v x‖ := by gcongr; exact h.hess_le x
      _ = M₂ * ‖v x‖ ^ 2 := by ring
      _ ≤ M₂ * b := by gcongr; exact hvb x
  have hI1 : Integrable T1 μ :=
    (hn.const_mul M₁).mono' hT1c.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hT1b x)
  have hI2 : Integrable T2 μ :=
    (hi2.const_mul M₂).mono' hT2c.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hT2b x)
  have hI3 : Integrable T3 μ :=
    (integrable_const (M₂ * b)).mono' hT3c.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hT3b x)
  have hρint : Integrable ρ μ := by
    have : ρ = fun x => (∫ g, (f ((1 - e) • x + g • (Real.sqrt (2 * e) • v x)) - f x)
        ∂gaussianReal 0 1) - ((-e * T1 x + 1 / 2 * e ^ 2 * T2 x) + e * T3 x) := by
      funext x; rw [hA x]; ring
    rw [this]
    exact hAint.sub (((hI1.const_mul (-e)).add (hI2.const_mul (1 / 2 * e ^ 2))).add
      (hI3.const_mul e))
  have hsum : -e * ∫ x, T1 x ∂μ + 1 / 2 * e ^ 2 * ∫ x, T2 x ∂μ + e * ∫ x, T3 x ∂μ
      + ∫ x, ρ x ∂μ = 0 := by
    have h0 : ∫ x, ((-e * T1 x + 1 / 2 * e ^ 2 * T2 x) + e * T3 x + ρ x) ∂μ = 0 := by
      rw [← hA0]; exact integral_congr_ae (Eventually.of_forall fun x => (hA x).symm)
    have hS1 : Integrable (fun x => -e * T1 x + 1 / 2 * e ^ 2 * T2 x) μ :=
      (hI1.const_mul (-e)).add (hI2.const_mul (1 / 2 * e ^ 2))
    have hS2 : Integrable (fun x => -e * T1 x + 1 / 2 * e ^ 2 * T2 x + e * T3 x) μ :=
      hS1.add (hI3.const_mul e)
    rw [integral_add hS2 hρint, integral_add hS1 (hI3.const_mul e),
      integral_add (hI1.const_mul (-e)) (hI2.const_mul (1 / 2 * e ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul] at h0
    exact h0
  -- bounds
  have hI2le : |∫ x, T2 x ∂μ| ≤ M₂ * C₂ := by
    have := norm_integral_le_of_norm_le (hi2.const_mul M₂) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hT2b x)
    rw [integral_const_mul, Real.norm_eq_abs] at this
    exact this.trans (by gcongr)
  set α₁ := 2 * η * e ^ 2
  set α₂ := 8 * (2 * M₂ / δ ^ 2) * e ^ 4
  set α₃ := 4 * η * e * b + 32 * (2 * M₂ / δ ^ 2) * e ^ 2 * b ^ 2 * gaussFourth
  have hα₁ : 0 ≤ α₁ := by positivity
  have hα₂ : 0 ≤ α₂ := by positivity
  have hα₃ : 0 ≤ α₃ := by have := gaussFourth_nonneg; positivity
  have hρle : |∫ x, ρ x ∂μ| ≤ α₁ * C₂ + α₂ * C₄ + α₃ := by
    have hbd : Integrable (fun x : E => α₁ * ‖x‖ ^ 2 + α₂ * ‖x‖ ^ 4 + α₃) μ :=
      ((hi2.const_mul α₁).add (hi4.const_mul α₂)).add (integrable_const α₃)
    have := norm_integral_le_of_norm_le hbd (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_rho_le h hη0 hδ hη he hvb x)
    have hb1 : Integrable (fun x : E => α₁ * ‖x‖ ^ 2 + α₂ * ‖x‖ ^ 4) μ :=
      (hi2.const_mul α₁).add (hi4.const_mul α₂)
    rw [integral_add hb1 (integrable_const α₃),
      integral_add (hi2.const_mul α₁) (hi4.const_mul α₂), integral_const_mul, integral_const_mul,
      integral_const, Real.norm_eq_abs] at this
    simp only [probReal_univ, smul_eq_mul, one_mul] at this
    refine this.trans ?_
    gcongr
  -- conclude
  have key : ∫ x, T1 x ∂μ - ∫ x, T3 x ∂μ
      = e / 2 * ∫ x, T2 x ∂μ + (∫ x, ρ x ∂μ) / e := by
    field_simp
    linarith
  show |∫ x, T1 x ∂μ - ∫ x, T3 x ∂μ| ≤ _
  rw [key]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by positivity : 0 < e / 2)]
    calc e / 2 * |∫ x, T2 x ∂μ| ≤ e / 2 * (M₂ * C₂) := by gcongr
      _ = _ := by ring
  · rw [abs_div, abs_of_pos he0]
    gcongr

end Main

end

end

end DirectedUST.Infrastructure.KMT
