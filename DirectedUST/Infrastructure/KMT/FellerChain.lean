module

public import DirectedUST.Infrastructure.KMT.SubGaussian
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Gaussian Feller chain (KM2b)

For `e` and a continuous noise field `s : E → E`, `gaussStep e hs` is the Markov kernel
`x ↦ law of ((1 - e) x + g s(x))`, `g` a standard real Gaussian.  With `s = √(2e) v` this is
`X' ~ N((1 - e) X, 2 e v vᵀ)`, the rank-one case `A = v vᵀ` of Chatterjee's chain.  It is Feller,
preserves the sub-Gaussian bound with constant `b` when `‖s x‖² ≤ 2 e b`, and (Krylov-Bogolyubov)
has an invariant probability measure obeying the same bound.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- The map `(x, t) ↦ (1 - e) x + t s(x)`. -/
def gaussStepMap (e : ℝ) (s : E → E) (p : E × ℝ) : E := (1 - e) • p.1 + p.2 • s p.1

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem continuous_gaussStepMap (e : ℝ) {s : E → E} (hs : Continuous s) :
    Continuous (gaussStepMap e s) := by
  unfold gaussStepMap; fun_prop

/-- The Markov kernel `x ↦ law of ((1 - e) x + s(x) g)` with `g` standard Gaussian on `ℝ`. -/
noncomputable def gaussStep (e : ℝ) {s : E → E} (hs : Continuous s) : Kernel E E where
  toFun x := ((gaussianReal 0 1).map (Prod.mk x)).map (gaussStepMap e s)
  measurable' :=
    (Measure.measurable_map _ (continuous_gaussStepMap e hs).measurable).comp
      Measurable.map_prodMk_left

omit [SecondCountableTopology E] in
theorem gaussStep_apply (e : ℝ) {s : E → E} (hs : Continuous s) (x : E) :
    gaussStep e hs x = (gaussianReal 0 1).map (fun t : ℝ => (1 - e) • x + t • s x) := by
  change ((gaussianReal 0 1).map (Prod.mk x)).map (gaussStepMap e s) = _
  rw [Measure.map_map (continuous_gaussStepMap e hs).measurable measurable_prodMk_left]
  rfl

instance (e : ℝ) {s : E → E} (hs : Continuous s) : IsMarkovKernel (gaussStep e hs) :=
  ⟨fun x => by
    rw [gaussStep_apply]; infer_instance⟩

omit [SecondCountableTopology E] in
theorem lintegral_gaussStep (e : ℝ) {s : E → E} (hs : Continuous s) (x : E) {f : E → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y, f y ∂gaussStep e hs x = ∫⁻ t, f ((1 - e) • x + t • s x) ∂gaussianReal 0 1 := by
  rw [gaussStep_apply, lintegral_map hf (by fun_prop)]

omit [SecondCountableTopology E] in
/-- The chain `gaussStep` is Feller (for continuous `s`). -/
theorem isFeller_gaussStep (e : ℝ) {s : E → E} (hs : Continuous s) :
    IsFeller (gaussStep e hs) := by
  unfold IsFeller
  refine ProbabilityMeasure.continuous_iff_forall_continuous_integral.2 fun h => ?_
  have : ∀ x, ∫ y, h y ∂(kernelPM (gaussStep e hs) x : Measure E)
      = ∫ t, h ((1 - e) • x + t • s x) ∂gaussianReal 0 1 := fun x => by
    change ∫ y, h y ∂(gaussStep e hs x) = _
    rw [gaussStep_apply, integral_map (by fun_prop) h.continuous.aestronglyMeasurable]
  simp_rw [this]
  refine continuous_of_dominated (bound := fun _ => ‖h‖) (fun x => ?_) (fun x => ?_)
    (integrable_const _) (Eventually.of_forall fun t => ?_)
  · exact (h.continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => h.norm_coe_le_norm _
  · exact h.continuous.comp (by fun_prop)

/-- The Gaussian Laplace transform in `lintegral` form. -/
theorem lintegral_exp_mul_gaussianReal (c : ℝ) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (c * t)) ∂gaussianReal 0 1
      = ENNReal.ofReal (Real.exp (c ^ 2 / 2)) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) c
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal c)
    (Eventually.of_forall fun t => (Real.exp_pos _).le)]
  simp only [mgf] at h
  rw [h]; simp

omit [SecondCountableTopology E] in
/-- One step of the chain preserves the sub-Gaussian bound, provided `‖s x‖² ≤ 2 e b`. -/
theorem SubGaussianBound.bind_gaussStep {b e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hb : 0 ≤ b)
    {s : E → E} (hs : Continuous s) (hsb : ∀ x, ‖s x‖ ^ 2 ≤ 2 * e * b) {ν : Measure E}
    (hν : SubGaussianBound b ν) : SubGaussianBound b (gaussStep e hs ∘ₘ ν) := by
  intro θ
  have hmeas : Measurable fun y : E => ENNReal.ofReal (Real.exp ⟪θ, y⟫) := by fun_prop
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hmeas.aemeasurable]
  -- the one-step bound
  have hstep : ∀ x, ∫⁻ y, ENNReal.ofReal (Real.exp ⟪θ, y⟫) ∂gaussStep e hs x
      ≤ ENNReal.ofReal (Real.exp ⟪(1 - e) • θ, x⟫)
        * ENNReal.ofReal (Real.exp (e * b * ‖θ‖ ^ 2)) := by
    intro x
    rw [lintegral_gaussStep e hs x hmeas]
    have hrw : ∀ t : ℝ, ENNReal.ofReal (Real.exp ⟪θ, (1 - e) • x + t • s x⟫)
        = ENNReal.ofReal (Real.exp ⟪(1 - e) • θ, x⟫)
          * ENNReal.ofReal (Real.exp (⟪θ, s x⟫ * t)) := fun t => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left]
      ring
    simp_rw [hrw]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_mul_gaussianReal]
    gcongr
    have h1 : ⟪θ, s x⟫ ^ 2 ≤ ‖θ‖ ^ 2 * ‖s x‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2 |>.trans'
        (by rw [sq_abs])
    nlinarith [sq_nonneg ‖θ‖, hsb x, mul_le_mul_of_nonneg_left (hsb x) (sq_nonneg ‖θ‖)]
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp ⟪θ, y⟫) ∂gaussStep e hs x ∂ν
      ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ⟪(1 - e) • θ, x⟫)
          * ENNReal.ofReal (Real.exp (e * b * ‖θ‖ ^ 2)) ∂ν := lintegral_mono hstep
    _ = (∫⁻ x, ENNReal.ofReal (Real.exp ⟪(1 - e) • θ, x⟫) ∂ν)
          * ENNReal.ofReal (Real.exp (e * b * ‖θ‖ ^ 2)) :=
        lintegral_mul_const _ (by fun_prop)
    _ ≤ ENNReal.ofReal (Real.exp (b * ‖(1 - e) • θ‖ ^ 2))
          * ENNReal.ofReal (Real.exp (e * b * ‖θ‖ ^ 2)) := by gcongr; exact hν _
    _ = ENNReal.ofReal (Real.exp (b * ((1 - e) ^ 2 * ‖θ‖ ^ 2) + e * b * ‖θ‖ ^ 2)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_pow]
    _ ≤ ENNReal.ofReal (Real.exp (b * ‖θ‖ ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        nlinarith [mul_nonneg hb (sq_nonneg ‖θ‖), mul_nonneg (mul_nonneg hb (sq_nonneg ‖θ‖)) he0,
          mul_nonneg (mul_nonneg (mul_nonneg hb (sq_nonneg ‖θ‖)) he0) (sub_nonneg.2 he1)]

section Stationary

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] in
/-- All iterates from `0` satisfy the sub-Gaussian bound. -/
theorem subGaussianBound_kerPow_gaussStep {b e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hb : 0 ≤ b)
    {s : E → E} (hs : Continuous s) (hsb : ∀ x, ‖s x‖ ^ 2 ≤ 2 * e * b) (n : ℕ) :
    SubGaussianBound b (kerPow (gaussStep e hs) n 0) := by
  induction n with
  | zero => rw [kerPow_zero_apply]; exact SubGaussianBound.dirac_zero hb
  | succ n ih =>
    rw [kerPow_succ_apply]; exact SubGaussianBound.bind_gaussStep he0 he1 hb hs hsb ih

omit [SecondCountableTopology E] in
/-- **Stationary measure of the Gaussian chain.**  For `0 ≤ e ≤ 1`, a continuous noise field `s`
with `‖s x‖² ≤ 2 e b`, the chain `x ↦ law of ((1 - e) x + s x · g)` has an invariant probability
measure, which is a weak limit point of the Cesàro averages from `0`, and which satisfies the
sub-Gaussian bound `∫ exp ⟪θ, x⟫ dμ ≤ exp (b ‖θ‖²)`. -/
theorem exists_invariant_subGaussianBound_gaussStep {b e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hb : 0 ≤ b) {s : E → E} (hs : Continuous s) (hsb : ∀ x, ‖s x‖ ^ 2 ≤ 2 * e * b) :
    ∃ μ : ProbabilityMeasure E,
      MapClusterPt μ atTop (cesaroPM (gaussStep e hs) (0 : E)) ∧
      gaussStep e hs ∘ₘ (μ : Measure E) = (μ : Measure E) ∧
      SubGaussianBound b (μ : Measure E) := by
  have hces : ∀ N, SubGaussianBound b (cesaro (gaussStep e hs) (0 : E) N) := fun N =>
    SubGaussianBound.cesaro _ _ (subGaussianBound_kerPow_gaussStep he0 he1 hb hs hsb) N
  have htight : IsTightMeasureSet (Set.range fun N => cesaro (gaussStep e hs) (0 : E) N) :=
    isTightMeasureSet_of_subGaussianBound (by rintro _ ⟨N, rfl⟩; exact hces N)
      (by rintro _ ⟨N, rfl⟩; infer_instance)
  obtain ⟨μ, hμ, hinv⟩ :=
    exists_isInvariant_of_isTight_cesaro (gaussStep e hs) (isFeller_gaussStep e hs) 0 htight
  refine ⟨μ, hμ, hinv, ?_⟩
  obtain ⟨U, -, hU⟩ := mapClusterPt_iff_ultrafilter.1 hμ
  exact SubGaussianBound.of_tendsto hU (Eventually.of_forall hces)

omit [SecondCountableTopology E] in
/-- **KM2b, rank-one form.**  For a continuous vector field `v` with `‖v x‖² ≤ b` (so
`A = v vᵀ ≤ b I`), and `0 < e < 1`, the chain `X' = (1 - e) X + √(2 e) ⟨noise⟩ v(X) g`, i.e.
`X' ~ N((1 - e) X, 2 e A(X))`, has an invariant probability measure `μ` with
`∫ exp ⟪θ, x⟫ dμ ≤ exp (b ‖θ‖²)`. -/
theorem exists_invariant_subGaussianBound_rankOne {b e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hb : 0 ≤ b) {v : E → E} (hv : Continuous v) (hvb : ∀ x, ‖v x‖ ^ 2 ≤ b) :
    ∃ (μ : ProbabilityMeasure E),
      gaussStep e (hv.const_smul (Real.sqrt (2 * e))) ∘ₘ (μ : Measure E) = (μ : Measure E) ∧
      SubGaussianBound b (μ : Measure E) := by
  obtain ⟨μ, -, h1, h2⟩ := exists_invariant_subGaussianBound_gaussStep he0 he1 hb
    (hv.const_smul (Real.sqrt (2 * e))) (fun x => by
      rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith)]
      exact mul_le_mul_of_nonneg_left (hvb x) (by linarith))
  exact ⟨μ, h1, h2⟩

/-- The planar case `E = ℝ²` used by Chatterjee's Lemma 2.1 (rank-one covariance `A = v vᵀ`). -/
theorem exists_invariant_subGaussianBound_rankOne_plane {b e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hb : 0 ≤ b) {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hv : Continuous v)
    (hvb : ∀ x, ‖v x‖ ^ 2 ≤ b) :
    ∃ (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))),
      gaussStep e (hv.const_smul (Real.sqrt (2 * e))) ∘ₘ (μ : Measure (EuclideanSpace ℝ (Fin 2)))
        = (μ : Measure (EuclideanSpace ℝ (Fin 2))) ∧
      SubGaussianBound b (μ : Measure (EuclideanSpace ℝ (Fin 2))) :=
  exists_invariant_subGaussianBound_rankOne he0 he1 hb hv hvb

end Stationary

end

end DirectedUST.Infrastructure.KMT
