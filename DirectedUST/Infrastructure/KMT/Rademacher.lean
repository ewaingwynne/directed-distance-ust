module

public import DirectedUST.Infrastructure.KMT.SteinCoupling
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Rademacher integration by parts and Stein couplings for smoothed finite sums (KM1, part 1)

Source: S. Chatterjee, *A new approach to strong embeddings*, arXiv:0711.0501v3, Section 3
(`\label{tusnady}`): Lemma 3.3 (`\label{intparts}`) and the Stein-coefficient construction common to the
proofs of Thms 3.1 and 3.2.

* `uniformBool`, `sgn`, `walkSum`, `uniformSymm`: the uniform `±1` step, its sign, the walk
  `S_k = ∑_{j < k} ε_j`, and the uniform law on `[-1, 1]`.
* `rademacher_intparts_fst`, `rademacher_intparts_snd`: Lemma 3.3,
  `E[X φ(X + Y)] = E[(1 - X Y) φ'(X + Y)]` and `E[Y φ(X + Y)] = (1/2) E[(1 - Y²) φ'(X + Y)]`
  for Lipschitz `φ`, `X` Rademacher and `Y` uniform on `[-1, 1]` independent.
* `sum_pair`: the exchangeable-pair step on a finite set with an involution.
* `isSteinCoeff_of_pairs`: the Stein coefficient `T = ∑ cᵢ Dᵢ² - V Y + (1 - Y²)/2` of `V + Y`.
  (`Y` is clamped to `[-1, 1]` so that all variables are everywhere bounded; this is a.e. the same.)
* `exists_coupling_of_pairs`: `stein_coupling` for `V + Y`, then the walk is glued back
  (`exists_glue`, a conditional-kernel argument).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

/-- The uniform law on `{-1, 1}`, as a measure on `Bool`. -/
noncomputable def uniformBool : Measure Bool := uniformOn (Set.univ : Set Bool)

instance : IsProbabilityMeasure uniformBool :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- The sign `±1` of a Boolean. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- `S_k` of the walk with steps `ε`. -/
def walkSum {n : ℕ} (ε : Fin n → Bool) (k : ℕ) : ℤ := ∑ j : Fin n with j.val < k, sgn (ε j)

/-- The uniform law on `[-1, 1]`. -/
noncomputable def uniformSymm : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • volume.restrict (Set.Icc (-1 : ℝ) 1)

section Real

instance : IsProbabilityMeasure uniformSymm := by
  refine ⟨?_⟩
  simp only [uniformSymm, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem integral_uniformSymm (f : ℝ → ℝ) :
    ∫ y, f y ∂uniformSymm = (1 / 2) * ∫ y in (-1 : ℝ)..1, f y := by
  simp only [uniformSymm, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),
    smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]

theorem ae_mem_Icc_uniformSymm : ∀ᵐ y ∂uniformSymm, y ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [uniformSymm]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

theorem integrable_uniformSymm_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ y ∈ Set.Icc (-1:ℝ) 1, |f y| ≤ B) : Integrable f uniformSymm :=
  Integrable.of_bound hf.aestronglyMeasurable B (by
    filter_upwards [ae_mem_Icc_uniformSymm] with y hy
    simpa using hB y hy)

theorem integrable_uniformSymm_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f uniformSymm := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact integrable_uniformSymm_of_bdd hf.measurable (fun y hy => by simpa using hB y hy)

end Real

section Lemma33

variable {K : ℝ≥0} {φ : ℝ → ℝ}

theorem lipschitzWith_const_add (hφ : LipschitzWith K φ) (u : ℝ) :
    LipschitzWith K (fun y => φ (u + y)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa [dist_add_left] using hφ.dist_le_mul (u + x) (u + y)

theorem deriv_comp_const_add' (u y : ℝ) :
    deriv (fun y => φ (u + y)) y = deriv φ (u + y) := deriv_comp_const_add φ u y

/-- Integration by parts on `[-1, 1]` for a Lipschitz function against an affine weight. -/
theorem ibp_aff (hφ : LipschitzWith K φ) (p q u : ℝ) :
    ∫ y in (-1 : ℝ)..1, (p + q * y) * deriv φ (u + y) =
      (p + q) * φ (u + 1) - (p - q) * φ (u + -1) - q * ∫ y in (-1 : ℝ)..1, φ (u + y) := by
  have hf : AbsolutelyContinuousOnInterval (fun y : ℝ => p + q * y) (-1) 1 := by
    have : ContDiff ℝ 1 (fun y : ℝ => p + q * y) := by fun_prop
    exact this.contDiffOn.absolutelyContinuousOnInterval
  have hg := (lipschitzWith_const_add hφ u).lipschitzOnWith.absolutelyContinuousOnInterval
    (a := -1) (b := 1)
  have h := hf.integral_mul_deriv_eq_deriv_mul hg
  simp only [deriv_comp_const_add'] at h
  rw [h]
  have hd : ∀ x : ℝ, deriv (fun y : ℝ => p + q * y) x = q := fun x => by simp
  simp only [hd]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Integration by parts on `[-1, 1]` for the weight `(y² - 1)/2`. -/
theorem ibp_quad (hφ : LipschitzWith K φ) (u : ℝ) :
    ∫ y in (-1 : ℝ)..1, ((y ^ 2 - 1) / 2) * deriv φ (u + y) =
      - ∫ y in (-1 : ℝ)..1, y * φ (u + y) := by
  have hf : AbsolutelyContinuousOnInterval (fun y : ℝ => (y ^ 2 - 1) / 2) (-1) 1 := by
    have : ContDiff ℝ 1 (fun y : ℝ => (y ^ 2 - 1) / 2) := by fun_prop
    exact this.contDiffOn.absolutelyContinuousOnInterval
  have hg := (lipschitzWith_const_add hφ u).lipschitzOnWith.absolutelyContinuousOnInterval
    (a := -1) (b := 1)
  have h := hf.integral_mul_deriv_eq_deriv_mul hg
  simp only [deriv_comp_const_add'] at h
  rw [h]
  have hd : ∀ x : ℝ, deriv (fun y : ℝ => (y ^ 2 - 1) / 2) x = x := fun x => by
    have : HasDerivAt (fun y : ℝ => (y ^ 2 - 1) / 2) x x := by
      have := ((hasDerivAt_pow 2 x).sub_const 1).div_const 2
      convert this using 1; simp
    exact this.deriv
  simp only [hd]
  norm_num

end Lemma33

section Lemma33b

variable {K : ℝ≥0} {φ : ℝ → ℝ}

/-- The smoothing `G w = E φ(w + Y)`. -/
noncomputable def smoothAvg (φ : ℝ → ℝ) (w : ℝ) : ℝ := ∫ y, φ (w + y) ∂uniformSymm

theorem integral_signed_deriv (hφ : LipschitzWith K φ) {x : ℝ} (hx : x = 1 ∨ x = -1) (u : ℝ) :
    ∫ y, (x ^ 2 - x * y) * deriv φ (u + y) ∂uniformSymm =
      x * (smoothAvg φ u - φ (u - x)) := by
  rw [integral_uniformSymm]
  rcases hx with rfl | rfl
  · have h := ibp_aff hφ 1 (-1) u
    have e : ∀ y : ℝ, (1 + -1 * y) = (1 ^ 2 - 1 * y) := fun y => by ring
    simp only [e] at h
    rw [h, smoothAvg, integral_uniformSymm]
    ring_nf
  · have h := ibp_aff hφ 1 1 u
    have e : ∀ y : ℝ, (1 + 1 * y) = ((-1) ^ 2 - (-1) * y) := fun y => by ring
    simp only [e] at h
    rw [h, smoothAvg, integral_uniformSymm]
    ring_nf

theorem lemma33_pair (hφ : LipschitzWith K φ) {x : ℝ} (hx : x = 1 ∨ x = -1) (w : ℝ) :
    x * smoothAvg φ (w + x) + (-x) * smoothAvg φ (w + -x) =
      ∫ y, (x ^ 2 - x * y) * deriv φ (w + x + y) ∂uniformSymm +
      ∫ y, ((-x) ^ 2 - (-x) * y) * deriv φ (w + -x + y) ∂uniformSymm := by
  have hx' : -x = 1 ∨ -x = -1 := by rcases hx with rfl | rfl <;> simp
  rw [integral_signed_deriv hφ hx, integral_signed_deriv hφ hx' ]
  have e1 : w + x - x = w := by ring
  have e2 : w + -x - -x = w := by ring
  rw [e1, e2]
  ring

theorem integral_mul_eq_deriv (hφ : LipschitzWith K φ) (w : ℝ) :
    ∫ y, y * φ (w + y) ∂uniformSymm =
      ∫ y, ((1 - y ^ 2) / 2) * deriv φ (w + y) ∂uniformSymm := by
  rw [integral_uniformSymm, integral_uniformSymm]
  have h := ibp_quad hφ w
  have e : ∀ y : ℝ, (1 - y ^ 2) / 2 = -((y ^ 2 - 1) / 2) := fun y => by ring
  simp only [e, neg_mul, intervalIntegral.integral_neg, h, neg_neg]

end Lemma33b

section ProdFinite

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem measurable_prod_finite {β : Type*} [MeasurableSpace β] {F : A × ℝ → β}
    (hF : ∀ a, Measurable fun y => F (a, y)) : Measurable F :=
  measurable_from_prod_countable_right hF

theorem integral_prod_uniformSymm (μ : Measure A) [IsProbabilityMeasure μ] (F : A × ℝ → ℝ)
    (hm : ∀ a, Measurable fun y => F (a, y)) (hi : ∀ a, Integrable (fun y => F (a, y)) uniformSymm) :
    ∫ p, F p ∂(μ.prod uniformSymm) = ∑ a, μ.real {a} * ∫ y, F (a, y) ∂uniformSymm := by
  have hF : Measurable F := measurable_prod_finite hm
  have hint : Integrable F (μ.prod uniformSymm) := by
    rw [integrable_prod_iff hF.aestronglyMeasurable]
    exact ⟨Filter.Eventually.of_forall hi, Integrable.of_finite⟩
  rw [integral_prod F hint, integral_fintype (Integrable.of_finite)]
  simp [smul_eq_mul]

end ProdFinite

section Lemma33c

variable {K : ℝ≥0} {φ : ℝ → ℝ}

theorem uniformOn_univ_real_singleton {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω] (a : Ω) :
    (uniformOn (Set.univ : Set Ω)).real {a} = (Fintype.card Ω : ℝ)⁻¹ := by
  rw [Measure.real, uniformOn_univ]
  simp [div_eq_mul_inv]

theorem uniformBool_real_singleton (b : Bool) : uniformBool.real {b} = 1 / 2 := by
  rw [uniformBool, uniformOn_univ_real_singleton]
  simp

@[simp] theorem sgn_true : sgn true = 1 := rfl
@[simp] theorem sgn_false : sgn false = -1 := rfl

theorem integrable_comp_add (hφ : LipschitzWith K φ) (w : ℝ) :
    Integrable (fun y => φ (w + y)) uniformSymm :=
  integrable_uniformSymm_of_continuous (hφ.continuous.comp (by fun_prop))

theorem integrable_mul_deriv (hφ : LipschitzWith K φ) {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g y| ≤ B) (u : ℝ) :
    Integrable (fun y => g y * deriv φ (u + y)) uniformSymm := by
  have hd : Measurable fun y => deriv φ (u + y) :=
    (measurable_deriv φ).comp (measurable_const.add measurable_id)
  refine integrable_uniformSymm_of_bdd (hg.mul hd) (B := B * K) fun y hy => ?_
  rw [abs_mul]
  have h1 := hB y hy
  have h2 : |deriv φ (u + y)| ≤ K := by
    simpa using norm_deriv_le_of_lipschitz hφ (x₀ := u + y)
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem measurable_deriv_comp_add (u : ℝ) : Measurable fun y : ℝ => deriv φ (u + y) :=
  (measurable_deriv φ).comp (measurable_const.add measurable_id)

/-- **Chatterjee, Lemma 3.3 (first identity)**: for `X` Rademacher and `Y` uniform on `[-1, 1]`,
independent, `E[X φ(X + Y)] = E[(1 - X Y) φ'(X + Y)]` for Lipschitz `φ`. -/
theorem rademacher_intparts_fst (hφ : LipschitzWith K φ) :
    ∫ p, ((sgn p.1 : ℤ) : ℝ) * φ (((sgn p.1 : ℤ) : ℝ) + p.2) ∂(uniformBool.prod uniformSymm) =
      ∫ p, (1 - ((sgn p.1 : ℤ) : ℝ) * p.2) * deriv φ (((sgn p.1 : ℤ) : ℝ) + p.2)
        ∂(uniformBool.prod uniformSymm) := by
  have hcont : ∀ b : Bool, Measurable fun y : ℝ => φ (((sgn b : ℤ) : ℝ) + y) := fun b =>
    hφ.continuous.measurable.comp (measurable_const.add measurable_id)
  have hbd : ∀ b : Bool, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |1 - ((sgn b : ℤ) : ℝ) * y| ≤ 2 := by
    intro b y hy
    rw [abs_le] at *
    cases b <;> simp <;> constructor <;> linarith [hy.1, hy.2]
  have m1 : ∀ b : Bool, Measurable fun y : ℝ => ((sgn (b, y).1 : ℤ) : ℝ) * φ (((sgn (b, y).1 : ℤ) : ℝ) + (b, y).2) :=
    fun b => (hcont b).const_mul ((sgn b : ℤ) : ℝ)
  have i1 : ∀ b : Bool, Integrable (fun y : ℝ => ((sgn (b, y).1 : ℤ) : ℝ) * φ (((sgn (b, y).1 : ℤ) : ℝ) + (b, y).2)) uniformSymm :=
    fun b => (integrable_comp_add hφ ((sgn b : ℤ) : ℝ)).const_mul ((sgn b : ℤ) : ℝ)
  have m2 : ∀ b : Bool, Measurable fun y : ℝ => (1 - ((sgn (b, y).1 : ℤ) : ℝ) * (b, y).2) * deriv φ (((sgn (b, y).1 : ℤ) : ℝ) + (b, y).2) :=
    fun b => Measurable.fun_mul (by fun_prop) (measurable_deriv_comp_add (φ := φ) ((sgn b : ℤ) : ℝ))
  have i2 : ∀ b : Bool, Integrable (fun y : ℝ => (1 - ((sgn (b, y).1 : ℤ) : ℝ) * (b, y).2) * deriv φ (((sgn (b, y).1 : ℤ) : ℝ) + (b, y).2)) uniformSymm :=
    fun b => integrable_mul_deriv hφ (g := fun y => 1 - ((sgn b : ℤ) : ℝ) * y)
        (measurable_const.sub (measurable_const.mul measurable_id)) (hbd b) ((sgn b : ℤ) : ℝ)
  rw [integral_prod_uniformSymm _ _ m1 i1, integral_prod_uniformSymm _ _ m2 i2]
  simp only [Fintype.sum_bool, uniformBool_real_singleton, sgn_true, sgn_false]
  have h := lemma33_pair hφ (x := 1) (Or.inl rfl) 0
  simp only [integral_const_mul, Int.cast_one, Int.cast_neg, zero_add, smoothAvg, one_pow,
    neg_one_sq] at h ⊢
  linarith


/-- **Chatterjee, Lemma 3.3 (second identity)**: `E[Y φ(X + Y)] = (1/2) E[(1 - Y²) φ'(X + Y)]`. -/
theorem rademacher_intparts_snd (hφ : LipschitzWith K φ) :
    ∫ p, p.2 * φ (((sgn p.1 : ℤ) : ℝ) + p.2) ∂(uniformBool.prod uniformSymm) =
      (1 / 2) * ∫ p, (1 - p.2 ^ 2) * deriv φ (((sgn p.1 : ℤ) : ℝ) + p.2)
        ∂(uniformBool.prod uniformSymm) := by
  have hcont : ∀ b : Bool, Measurable fun y : ℝ => φ (((sgn b : ℤ) : ℝ) + y) := fun b =>
    hφ.continuous.measurable.comp (measurable_const.add measurable_id)
  have hbd : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |y| ≤ 1 := fun y hy => abs_le.2 hy
  have hbd2 : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |1 - y ^ 2| ≤ 1 := by
    intro y hy
    rw [abs_le]; constructor <;> nlinarith [hy.1, hy.2]
  have m1 : ∀ b : Bool, Measurable fun y : ℝ => (b, y).2 * φ (((sgn (b, y).1 : ℤ) : ℝ) + (b, y).2) :=
    fun b => Measurable.fun_mul measurable_id (hcont b)
  have i1 : ∀ b : Bool, Integrable (fun y : ℝ => (b, y).2 * φ (((sgn (b, y).1 : ℤ) : ℝ) + (b, y).2)) uniformSymm :=
    fun b => by
      have := integrable_uniformSymm_of_continuous
        (f := fun y : ℝ => y * φ (((sgn b : ℤ) : ℝ) + y)) (by have := hφ.continuous; fun_prop)
      exact this
  have m2 : ∀ b : Bool, Measurable fun y : ℝ => (1 - (b, y).2 ^ 2) * deriv φ (((sgn (b, y).1 : ℤ) : ℝ) + (b, y).2) :=
    fun b => Measurable.fun_mul (by fun_prop) (measurable_deriv_comp_add (φ := φ) ((sgn b : ℤ) : ℝ))
  have i2 : ∀ b : Bool, Integrable (fun y : ℝ => (1 - (b, y).2 ^ 2) * deriv φ (((sgn (b, y).1 : ℤ) : ℝ) + (b, y).2)) uniformSymm :=
    fun b => integrable_mul_deriv hφ (g := fun y => 1 - y ^ 2) (by fun_prop) hbd2 ((sgn b : ℤ) : ℝ)
  rw [integral_prod_uniformSymm _ _ m1 i1, integral_prod_uniformSymm _ _ m2 i2]
  simp only [Fintype.sum_bool, uniformBool_real_singleton, sgn_true, sgn_false]
  have h1 := integral_mul_eq_deriv hφ 1
  have h2 := integral_mul_eq_deriv hφ (-1)
  have e : ∀ y : ℝ, (1 - y ^ 2) / 2 = (1 / 2) * (1 - y ^ 2) := fun y => by ring
  simp only [Int.cast_one, Int.cast_neg, e, mul_assoc, integral_const_mul] at h1 h2 ⊢
  rw [h1, h2]
  ring

end Lemma33c

section Pair

variable {K : ℝ≥0} {φ : ℝ → ℝ}

/-- The pairing identity behind Chatterjee's exchangeable-pair steps (proof of Thms 3.1, 3.2):
an involution `ι` of a finite set that flips the sign of `D` and moves `V` by `-2 D`. -/
theorem sum_pair {A : Type*} [Fintype A] (hφ : LipschitzWith K φ) (ι : A → A)
    (hι : Function.Involutive ι) (D V : A → ℝ) (hD : ∀ a, D a = 0 ∨ D a = 1 ∨ D a = -1)
    (hDι : ∀ a, D (ι a) = -D a) (hVι : ∀ a, V (ι a) = V a - 2 * D a) :
    ∑ a, D a * smoothAvg φ (V a) =
      ∑ a, ∫ y, (D a ^ 2 - D a * y) * deriv φ (V a + y) ∂uniformSymm := by
  set L : A → ℝ := fun a => D a * smoothAvg φ (V a) with hL
  set R : A → ℝ := fun a => ∫ y, (D a ^ 2 - D a * y) * deriv φ (V a + y) ∂uniformSymm with hR
  have hsum : ∀ f : A → ℝ, ∑ a, f a = ∑ a, f (ι a) := fun f =>
    (Equiv.sum_comp (Function.Involutive.toPerm ι hι) f).symm
  have key : ∀ a, L a + L (ι a) = R a + R (ι a) := by
    intro a
    rcases hD a with h | h | h
    · have h' : D (ι a) = 0 := by rw [hDι, h]; simp
      simp [hL, hR, h, h']
    · have hx : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
      have := lemma33_pair hφ hx (V a - 1)
      have e2 : V a - 1 + -1 = V (ι a) := by rw [hVι, h]; ring
      rw [sub_add_cancel, e2] at this
      simp only [hL, hR, h, hDι a] at this ⊢
      linarith
    · have hx : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
      have := lemma33_pair hφ hx (V a + 1)
      have e3 : V a + 1 + -1 = V a := by ring
      have e4 : V a + 1 + - -1 = V (ι a) := by rw [hVι, h]; ring
      rw [e3, e4] at this
      simp only [hL, hR, h, hDι a, neg_neg]
      simp only [neg_neg] at this
      linarith
  have h2 : 2 * ∑ a, L a = 2 * ∑ a, R a := by
    calc 2 * ∑ a, L a = ∑ a, L a + ∑ a, L (ι a) := by rw [← hsum L]; ring
      _ = ∑ a, (L a + L (ι a)) := by rw [Finset.sum_add_distrib]
      _ = ∑ a, (R a + R (ι a)) := Finset.sum_congr rfl fun a _ => key a
      _ = ∑ a, R a + ∑ a, R (ι a) := by rw [Finset.sum_add_distrib]
      _ = 2 * ∑ a, R a := by rw [← hsum R]; ring
  linarith

end Pair

section Clamp

variable {K : ℝ≥0} {φ : ℝ → ℝ}

/-- Clamp to `[-1, 1]`; it agrees with the identity `uniformSymm`-almost everywhere. -/
def clampY (y : ℝ) : ℝ := max (-1) (min 1 y)

theorem continuous_clampY : Continuous clampY := by unfold clampY; fun_prop

theorem clampY_of_mem {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) : clampY y = y := by
  unfold clampY; rw [min_eq_right hy.2, max_eq_right hy.1]

theorem abs_clampY_le (y : ℝ) : |clampY y| ≤ 1 := by
  unfold clampY
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clampY_mem (y : ℝ) : clampY y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 (abs_clampY_le y)

theorem ae_clampY : ∀ᵐ y ∂uniformSymm, clampY y = y := by
  filter_upwards [ae_mem_Icc_uniformSymm] with y hy using clampY_of_mem hy

theorem integral_clampY (F : ℝ → ℝ) : ∫ y, F (clampY y) ∂uniformSymm = ∫ y, F y ∂uniformSymm := by
  refine integral_congr_ae ?_
  filter_upwards [ae_clampY] with y hy
  simp only [hy]

theorem integrable_cont_mul_deriv (hφ : LipschitzWith K φ) {g : ℝ → ℝ} (hg : Continuous g)
    (u : ℝ) : Integrable (fun y => g y * deriv φ (u + y)) uniformSymm := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  exact integrable_mul_deriv hφ hg.measurable (fun y hy => by simpa using hB y hy) u

theorem integral_lhs_slice (hφ : LipschitzWith K φ) (v : ℝ) :
    ∫ y, (v + clampY y) * φ (v + clampY y) ∂uniformSymm =
      v * smoothAvg φ v + ∫ y, y * φ (v + y) ∂uniformSymm := by
  rw [integral_clampY (fun z => (v + z) * φ (v + z))]
  have h1 : Integrable (fun y => φ (v + y)) uniformSymm := integrable_comp_add hφ v
  have h2 : Integrable (fun y => y * φ (v + y)) uniformSymm :=
    integrable_uniformSymm_of_continuous (by have := hφ.continuous; fun_prop)
  have : ∀ y : ℝ, (v + y) * φ (v + y) = v * φ (v + y) + y * φ (v + y) := fun y => by ring
  simp only [this]
  rw [integral_add (h1.const_mul v) h2, integral_const_mul, smoothAvg]

end Clamp

section SteinStructure

variable {K : ℝ≥0} {φ : ℝ → ℝ}

theorem integral_rhs_slice (hφ : LipschitzWith K φ) {ι : Type*} [Fintype ι] (c e : ι → ℝ)
    (v : ℝ) (hv : v = ∑ i, c i * e i) :
    ∫ y, (∑ i, c i * e i ^ 2 - v * clampY y + (1 - clampY y ^ 2) / 2) *
        deriv φ (v + clampY y) ∂uniformSymm =
      ∑ i, c i * ∫ y, (e i ^ 2 - e i * y) * deriv φ (v + y) ∂uniformSymm +
        ∫ y, ((1 - y ^ 2) / 2) * deriv φ (v + y) ∂uniformSymm := by
  rw [integral_clampY (fun z => (∑ i, c i * e i ^ 2 - v * z + (1 - z ^ 2) / 2) *
    deriv φ (v + z))]
  have e1 : ∀ y : ℝ, ∑ i, c i * e i ^ 2 - v * y + (1 - y ^ 2) / 2 =
      ∑ i, c i * (e i ^ 2 - e i * y) + (1 - y ^ 2) / 2 := by
    intro y
    have : ∑ i, c i * (e i * y) = v * y := by
      rw [hv, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [mul_sub, Finset.sum_sub_distrib, this]
  simp only [e1, add_mul, Finset.sum_mul]
  have hi : ∀ i, Integrable (fun y => (c i * (e i ^ 2 - e i * y)) * deriv φ (v + y)) uniformSymm :=
    fun i => integrable_cont_mul_deriv hφ (by fun_prop) v
  have hi2 : Integrable (fun y => ((1 - y ^ 2) / 2) * deriv φ (v + y)) uniformSymm :=
    integrable_cont_mul_deriv hφ (by fun_prop) v
  rw [integral_add (integrable_finsetSum _ fun i _ => hi i) hi2]
  congr 1
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [mul_assoc]

end SteinStructure

section SteinMain

/-- The Stein identity for a smoothed finite exchangeable structure (Chatterjee, proofs of
Thms 3.1 and 3.2): `V = ∑ cᵢ Dᵢ` on a finite uniform space with involutions `flipᵢ` flipping the
sign of `Dᵢ` and moving `V` by `-2 Dᵢ`.  Then `T = ∑ cᵢ Dᵢ² - V Y + (1 - Y²)/2` is a Stein
coefficient for `V + Y` (`Y` uniform on `[-1, 1]`, clamped to be everywhere bounded). -/
theorem isSteinCoeff_of_pairs {A ι : Type*} [Fintype A] [Fintype ι] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ]
    (hμ : ∀ a, μ.real {a} = (Fintype.card A : ℝ)⁻¹)
    (c : ι → ℝ) (D : ι → A → ℝ) (flip : ι → A → A) (V : A → ℝ)
    (hV : ∀ a, V a = ∑ i, c i * D i a)
    (hinv : ∀ i, Function.Involutive (flip i)) (hD : ∀ i a, D i a = 0 ∨ D i a = 1 ∨ D i a = -1)
    (hDflip : ∀ i a, D i (flip i a) = -D i a) (hVflip : ∀ i a, V (flip i a) = V a - 2 * D i a) :
    IsSteinCoeff (μ.prod uniformSymm) (fun p => V p.1 + clampY p.2)
      (fun p => ∑ i, c i * D i p.1 ^ 2 - V p.1 * clampY p.2 + (1 - clampY p.2 ^ 2) / 2) := by
  intro φ K hφ
  have hd : ∀ u : ℝ, Measurable fun y : ℝ => deriv φ (u + clampY y) := fun u =>
    (measurable_deriv φ).comp (measurable_const.add continuous_clampY.measurable)
  have m1 : ∀ a : A, Measurable fun y : ℝ =>
      (V (a, y).1 + clampY (a, y).2) * φ (V (a, y).1 + clampY (a, y).2) := fun a =>
    (Continuous.measurable (by have := hφ.continuous; have := continuous_clampY; fun_prop))
  have i1 : ∀ a : A, Integrable (fun y : ℝ =>
      (V (a, y).1 + clampY (a, y).2) * φ (V (a, y).1 + clampY (a, y).2)) uniformSymm := fun a =>
    integrable_uniformSymm_of_continuous
      (by have := hφ.continuous; have := continuous_clampY; fun_prop)
  have m2 : ∀ a : A, Measurable fun y : ℝ =>
      (∑ i, c i * D i (a, y).1 ^ 2 - V (a, y).1 * clampY (a, y).2 + (1 - clampY (a, y).2 ^ 2) / 2) *
        deriv φ (V (a, y).1 + clampY (a, y).2) := fun a =>
    Measurable.fun_mul (Continuous.measurable (by have := continuous_clampY; fun_prop)) (hd (V a))
  have i2 : ∀ a : A, Integrable (fun y : ℝ =>
      (∑ i, c i * D i (a, y).1 ^ 2 - V (a, y).1 * clampY (a, y).2 + (1 - clampY (a, y).2 ^ 2) / 2) *
        deriv φ (V (a, y).1 + clampY (a, y).2)) uniformSymm := fun a => by
    show Integrable (fun y : ℝ => (∑ i, c i * D i a ^ 2 - V a * clampY y + (1 - clampY y ^ 2) / 2) *
        deriv φ (V a + clampY y)) uniformSymm
    have h := integrable_cont_mul_deriv hφ (g := fun z => ∑ i, c i * D i a ^ 2 - V a * z +
      (1 - z ^ 2) / 2) (by fun_prop) (V a)
    refine h.congr ?_
    filter_upwards [ae_clampY] with y hy
    simp only [hy]
  show ∫ p, (V p.1 + clampY p.2) * φ (V p.1 + clampY p.2) ∂(μ.prod uniformSymm) =
    ∫ p, (∑ i, c i * D i p.1 ^ 2 - V p.1 * clampY p.2 + (1 - clampY p.2 ^ 2) / 2) *
      deriv φ (V p.1 + clampY p.2) ∂(μ.prod uniformSymm)
  rw [integral_prod_uniformSymm _ _ m1 i1, integral_prod_uniformSymm _ _ m2 i2]
  dsimp only
  have key : ∑ a, V a * smoothAvg φ (V a) =
      ∑ a, ∑ i, c i * ∫ y, (D i a ^ 2 - D i a * y) * deriv φ (V a + y) ∂uniformSymm := by
    have h1 : ∀ a, V a * smoothAvg φ (V a) = ∑ i, c i * (D i a * smoothAvg φ (V a)) := fun a => by
      rw [hV a, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [h1]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun a i => c i * ∫ y, (D i a ^ 2 - D i a * y) *
      deriv φ (V a + y) ∂uniformSymm)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    exact sum_pair hφ (flip i) (hinv i) (D i) V (hD i) (hDflip i) (hVflip i)
  have e1 : ∀ a, ∫ y, (V a + clampY y) * φ (V a + clampY y) ∂uniformSymm =
      V a * smoothAvg φ (V a) + ∫ y, ((1 - y ^ 2) / 2) * deriv φ (V a + y) ∂uniformSymm := fun a => by
    rw [integral_lhs_slice hφ, integral_mul_eq_deriv hφ]
  have e2 : ∀ a, ∫ y, (∑ i, c i * D i a ^ 2 - V a * clampY y + (1 - clampY y ^ 2) / 2) *
        deriv φ (V a + clampY y) ∂uniformSymm =
      ∑ i, c i * ∫ y, (D i a ^ 2 - D i a * y) * deriv φ (V a + y) ∂uniformSymm +
        ∫ y, ((1 - y ^ 2) / 2) * deriv φ (V a + y) ∂uniformSymm := fun a =>
    integral_rhs_slice hφ c (fun i => D i a) (V a) (hV a)
  simp only [e1, e2, hμ, ← Finset.mul_sum, Finset.sum_add_distrib, key]

end SteinMain

section Glue

/-- Gluing: a coupling `(W', Z)` of the law of `X` with a Gaussian can be extended by the
conditional law of `B` given `X` (finite or standard Borel `E`).  This is the step "since the value
of `S` is determined by `S̃`, construct a version of `S`" in Chatterjee's proofs of Thms 3.1, 3.2. -/
theorem exists_glue {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {E : Type} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (X : Ω₀ → ℝ) (B : Ω₀ → E) (hX : Measurable X) (hB : Measurable B)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (W' : Ω' → ℝ)
    (hlaw : HasLaw W' (P₀.map X) P') :
    ∃ P'' : Measure (Ω' × E), IsProbabilityMeasure P'' ∧ HasLaw Prod.fst P' P'' ∧
      HasLaw (fun q => (W' q.1, q.2)) (P₀.map fun ω => (X ω, B ω)) P'' := by
  have hXB : Measurable fun ω => (X ω, B ω) := hX.prodMk hB
  set μ : Measure (ℝ × E) := P₀.map fun ω => (X ω, B ω) with hμ
  have : IsProbabilityMeasure μ := inferInstance
  have hfst : μ.fst = P₀.map X := by
    rw [hμ, Measure.fst, Measure.map_map measurable_fst hXB]; rfl
  set Wm : Ω' → ℝ := hlaw.aemeasurable.mk W' with hWm
  have hWmm : Measurable Wm := hlaw.aemeasurable.measurable_mk
  have hae : W' =ᵐ[P'] Wm := hlaw.aemeasurable.ae_eq_mk
  set κ' : Kernel Ω' E := (μ.condKernel).comap Wm hWmm with hκ'
  have : IsMarkovKernel κ' := by rw [hκ']; infer_instance
  refine ⟨P' ⊗ₘ κ', inferInstance, ⟨measurable_fst.aemeasurable, Measure.fst_compProd _ _⟩, ?_⟩
  have hWmlaw : P'.map Wm = μ.fst := by
    rw [hfst, ← hlaw.map_eq]; exact (Measure.map_congr hae.symm)
  have hjoint : (P' ⊗ₘ κ').map (fun q => (Wm q.1, q.2)) = μ := by
    ext s hs
    have hm : Measurable fun q : Ω' × E => (Wm q.1, q.2) :=
      (hWmm.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs)]
    have h2 := congrArg (fun m => m s) (Measure.disintegrate μ μ.condKernel)
    rw [← h2, Measure.compProd_apply hs, ← hWmlaw, lintegral_map _ hWmm]
    · rfl
    · exact (Kernel.measurable_kernel_prodMk_left hs)
  have hm : Measurable fun q : Ω' × E => (Wm q.1, q.2) :=
    (hWmm.comp measurable_fst).prodMk measurable_snd
  have hlawm : HasLaw (fun q : Ω' × E => (Wm q.1, q.2)) μ (P' ⊗ₘ κ') := ⟨hm.aemeasurable, hjoint⟩
  refine hlawm.congr ?_
  have hfstmap : (P' ⊗ₘ κ').map Prod.fst = P' := Measure.fst_compProd _ _
  have : ∀ᵐ x ∂((P' ⊗ₘ κ').map Prod.fst), Wm x = W' x := by
    rw [hfstmap]; exact hae.symm
  have := ae_of_ae_map measurable_fst.aemeasurable this
  filter_upwards [this] with q hq
  simp [hq]

end Glue

section Assembly

theorem measurable_finite_domain {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {β : Type*} [MeasurableSpace β] (f : A → β) : Measurable f :=
  measurable_of_finite f

theorem integral_clampY_self : ∫ y, clampY y ∂uniformSymm = 0 := by
  have := integral_clampY (fun z => z)
  rw [this, integral_uniformSymm]
  simp

/-- Everything of Thm 3.1 / 3.2 that is independent of the particular walk: coupling the smoothed
variable `V + Y` with a Gaussian by `stein_coupling`, and gluing back the walk. -/
theorem exists_coupling_of_pairs {A ι : Type} [Fintype A] [Fintype ι] [MeasurableSpace A]
    [MeasurableSingletonClass A] [StandardBorelSpace A] [Nonempty A] (μ : Measure A)
    [IsProbabilityMeasure μ] (hμ : ∀ a, μ.real {a} = (Fintype.card A : ℝ)⁻¹)
    (c : ι → ℝ) (D : ι → A → ℝ) (flip : ι → A → A) (V : A → ℝ)
    (hV : ∀ a, V a = ∑ i, c i * D i a)
    (hinv : ∀ i, Function.Involutive (flip i)) (hD : ∀ i a, D i a = 0 ∨ D i a = 1 ∨ D i a = -1)
    (hDflip : ∀ i a, D i (flip i a) = -D i a) (hVflip : ∀ i a, V (flip i a) = V a - 2 * D i a)
    (σ : ℝ) (hσ : 0 < σ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (a : Ω → A) (Z : Ω → ℝ),
      IsProbabilityMeasure P ∧ HasLaw a μ P ∧ HasLaw Z (gaussianReal 0 (σ ^ 2).toNNReal) P ∧
      ∀ θ : ℝ, 0 ≤ θ → ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |V (a ω) - Z ω|)) ∂P ≤
        ENNReal.ofReal (Real.exp θ) * (2 * ∫⁻ p, ENNReal.ofReal (Real.exp (2 * θ ^ 2 *
          ((∑ i, c i * D i p.1 ^ 2 - V p.1 * clampY p.2 + (1 - clampY p.2 ^ 2) / 2) - σ ^ 2) ^ 2 /
            σ ^ 2)) ∂(μ.prod uniformSymm)) := by
  set P₀ : Measure (A × ℝ) := μ.prod uniformSymm with hP₀
  set Wt : A × ℝ → ℝ := fun p => V p.1 + clampY p.2 with hWt
  set T : A × ℝ → ℝ := fun p => ∑ i, c i * D i p.1 ^ 2 - V p.1 * clampY p.2 +
    (1 - clampY p.2 ^ 2) / 2 with hT
  have hVm : Measurable V := measurable_finite_domain V
  have hWtm : Measurable Wt := (hVm.comp measurable_fst).add
    (continuous_clampY.measurable.comp measurable_snd)
  have hTm : Measurable T := by
    have h1 : Measurable fun a : A => ∑ i, c i * D i a ^ 2 := measurable_finite_domain _
    exact (((h1.comp measurable_fst).sub ((hVm.comp measurable_fst).mul
      (continuous_clampY.measurable.comp measurable_snd))).add
      ((measurable_const.sub ((continuous_clampY.measurable.comp measurable_snd).pow_const 2)).div_const 2))
  have hWb : ∃ M : ℝ, ∀ p, |Wt p| ≤ M := by
    refine ⟨∑ a, |V a| + 1, fun p => ?_⟩
    have h1 : |V p.1| ≤ ∑ a, |V a| :=
      Finset.single_le_sum (f := fun a => |V a|) (fun a _ => abs_nonneg _) (Finset.mem_univ p.1)
    have h2 := abs_clampY_le p.2
    calc |Wt p| ≤ |V p.1| + |clampY p.2| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hTb : ∃ M : ℝ, ∀ p, |T p| ≤ M := by
    refine ⟨∑ a, |∑ i, c i * D i a ^ 2| + ∑ a, |V a| + 1, fun p => ?_⟩
    have h0 : |∑ i, c i * D i p.1 ^ 2| ≤ ∑ a, |∑ i, c i * D i a ^ 2| :=
      Finset.single_le_sum (f := fun a => |∑ i, c i * D i a ^ 2|) (fun a _ => abs_nonneg _)
        (Finset.mem_univ p.1)
    have h1 : |V p.1| ≤ ∑ a, |V a| :=
      Finset.single_le_sum (f := fun a => |V a|) (fun a _ => abs_nonneg _) (Finset.mem_univ p.1)
    have h2 := abs_clampY_le p.2
    have h3 : |V p.1 * clampY p.2| ≤ |V p.1| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2
    have h4 : |(1 - clampY p.2 ^ 2) / 2| ≤ 1 := by
      rw [abs_le] at h2 ⊢; constructor <;> nlinarith [h2.1, h2.2]
    calc |T p| ≤ |∑ i, c i * D i p.1 ^ 2 - V p.1 * clampY p.2| + |(1 - clampY p.2 ^ 2) / 2| :=
          abs_add_le _ _
      _ ≤ |∑ i, c i * D i p.1 ^ 2| + |V p.1 * clampY p.2| + |(1 - clampY p.2 ^ 2) / 2| := by
          gcongr; exact abs_sub _ _
      _ ≤ _ := by linarith
  have hW2 : MemLp Wt 2 P₀ := by
    obtain ⟨M, hM⟩ := hWb
    exact MemLp.of_bound hWtm.aestronglyMeasurable M (Filter.Eventually.of_forall fun p => by
      simpa using hM p)
  have hW0 : ∫ p, Wt p ∂P₀ = 0 := by
    have hD0 : ∀ i, ∑ a, D i a = 0 := by
      intro i
      have h1 : ∑ a, D i a = ∑ a, D i (flip i a) :=
        (Equiv.sum_comp (Function.Involutive.toPerm (flip i) (hinv i)) (D i)).symm
      simp only [hDflip, Finset.sum_neg_distrib] at h1
      linarith
    have hV0 : ∑ a, V a = 0 := by
      simp only [hV]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum, hD0, mul_zero]
    have hint : ∀ a : A, Integrable (fun y : ℝ => V a + clampY y) uniformSymm := fun a =>
      (integrable_const _).add (integrable_uniformSymm_of_continuous continuous_clampY)
    have := integral_prod_uniformSymm μ (fun p : A × ℝ => V p.1 + clampY p.2)
      (fun a => Continuous.measurable (by have := continuous_clampY; fun_prop)) hint
    simp only [hWt]
    rw [this]
    have h2 : ∀ a : A, ∫ y, V a + clampY y ∂uniformSymm = V a := fun a => by
      rw [integral_add (integrable_const _) (integrable_uniformSymm_of_continuous continuous_clampY),
        integral_clampY_self]
      simp
    simp only [h2, hμ, ← Finset.mul_sum, hV0, mul_zero]
  have hS : IsSteinCoeff P₀ Wt T :=
    isSteinCoeff_of_pairs μ hμ c D flip V hV hinv hD hDflip hVflip
  obtain ⟨Ω', mΩ', P', W', Z, hP', hW', hZ, hbd⟩ :=
    stein_coupling P₀ Wt T hWtm hTm hW2 hW0 hTb hS σ hσ
  obtain ⟨P'', hP'', hfst, hjoint⟩ := exists_glue P₀ Wt Prod.fst hWtm measurable_fst P' W' hW'
  have hsnd : HasLaw (Prod.snd : ℝ × A → A) μ (P₀.map fun ω => (Wt ω, ω.1)) :=
    ⟨measurable_snd.aemeasurable, by
      rw [Measure.map_map measurable_snd (hWtm.prodMk measurable_fst)]
      have : (Prod.snd : ℝ × A → A) ∘ (fun ω : A × ℝ => (Wt ω, ω.1)) = Prod.fst := rfl
      rw [this, hP₀, Measure.map_fst_prod]; simp⟩
  refine ⟨Ω' × A, inferInstance, P'', Prod.snd, fun q => Z q.1, hP'', hsnd.comp hjoint,
    hZ.comp hfst, fun θ hθ => ?_⟩
  -- the walk is within 1 of the smoothed variable
  have hUm : MeasurableSet {w : ℝ × A | |V w.2 - w.1| ≤ 1} := measurableSet_le
    (continuous_abs.measurable.comp ((hVm.comp measurable_snd).sub measurable_fst)) measurable_const
  have hae1 : ∀ᵐ w ∂(P₀.map fun ω => (Wt ω, ω.1)), |V w.2 - w.1| ≤ 1 := by
    rw [ae_map_iff (hWtm.prodMk measurable_fst).aemeasurable hUm]
    refine Filter.Eventually.of_forall fun p => ?_
    simp only [hWt]
    rw [show V p.1 - (V p.1 + clampY p.2) = -clampY p.2 by ring, abs_neg]
    exact abs_clampY_le _
  have hae2 : ∀ᵐ q ∂P'', |V q.2 - W' q.1| ≤ 1 := by
    rw [← hjoint.map_eq] at hae1
    exact ae_of_ae_map hjoint.aemeasurable hae1
  have hfm : AEMeasurable (fun ω' => ENNReal.ofReal (Real.exp (θ * |W' ω' - Z ω'|))) P' :=
    (ENNReal.measurable_ofReal.comp Real.measurable_exp).comp_aemeasurable
      ((measurable_const.mul measurable_id).comp_aemeasurable
        (continuous_abs.measurable.comp_aemeasurable (hW'.aemeasurable.sub hZ.aemeasurable)))
  calc ∫⁻ q, ENNReal.ofReal (Real.exp (θ * |V q.2 - Z q.1|)) ∂P''
      ≤ ∫⁻ q, ENNReal.ofReal (Real.exp θ) *
          ENNReal.ofReal (Real.exp (θ * |W' q.1 - Z q.1|)) ∂P'' := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae2] with q hq
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have : |V q.2 - Z q.1| ≤ 1 + |W' q.1 - Z q.1| := by
          calc |V q.2 - Z q.1| = |(V q.2 - W' q.1) + (W' q.1 - Z q.1)| := by ring_nf
            _ ≤ |V q.2 - W' q.1| + |W' q.1 - Z q.1| := abs_add_le _ _
            _ ≤ _ := by linarith
        nlinarith
    _ = ENNReal.ofReal (Real.exp θ) * ∫⁻ ω', ENNReal.ofReal (Real.exp (θ * |W' ω' - Z ω'|)) ∂P' := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [← hfst.map_eq, lintegral_map' (by rw [hfst.map_eq]; exact hfm) hfst.aemeasurable]
    _ ≤ ENNReal.ofReal (Real.exp θ) * (2 * ∫⁻ p, ENNReal.ofReal (Real.exp (2 * θ ^ 2 *
          (T p - σ ^ 2) ^ 2 / σ ^ 2)) ∂P₀) := by
        gcongr
        exact hbd θ

end Assembly

end

end DirectedUST.Infrastructure.KMT
