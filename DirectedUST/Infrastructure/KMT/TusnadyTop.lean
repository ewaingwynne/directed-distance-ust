module

public import DirectedUST.Infrastructure.KMT.Rademacher
public import DirectedUST.Infrastructure.KMT.GaussianTrick

/-!
# Chatterjee's Theorem 3.1 (`tusnady_top`) (KM1, part 3)

Source: S. Chatterjee, *A new approach to strong embeddings*, arXiv:0711.0501v3, Thm 3.1
(`\label{coupling3}`).

The sum `S_n` of `n` independent uniform signs and `Y` uniform on `[-1, 1]` satisfy
`E[(S + Y) φ(S + Y)] = E[T φ'(S + Y)]` with `T = n - S Y + (1 - Y²)/2`
(`isSteinCoeff_of_pairs` with the single-coordinate flips), `(T - n)² ≤ 2 S² + 1/2`, and
`E exp(4 θ² S²/n) ≤ (1 - 8 θ²)^{-1/2}` by the Gaussian trick (`gaussian_trick`) and
`cosh x ≤ exp(x²/2)` (slightly sharper than the source's `cosh x ≤ exp(x²)`). Then
`stein_coupling` with `σ² = n` gives the coupling, and `|S - Z| ≤ |S + Y - Z| + 1`.

* `tusnady_top`: the statement of `KMT-design.md` §2.3.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

section PiBool

variable {n : ℕ}

theorem pi_uniformBool_real_singleton (a : Fin n → Bool) :
    (Measure.pi fun _ : Fin n => uniformBool).real {a} =
      (Fintype.card (Fin n → Bool) : ℝ)⁻¹ := by
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  have : ∀ i : Fin n, (uniformBool {a i}).toReal = 1 / 2 := fun i => uniformBool_real_singleton (a i)
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool]
  push_cast
  rw [one_div, inv_pow]

theorem walkSum_univ (a : Fin n → Bool) : walkSum a n = ∑ j, sgn (a j) := by
  unfold walkSum
  congr 1
  ext j
  simp

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

theorem sgn_cases (b : Bool) : ((sgn b : ℤ) : ℝ) = 1 ∨ ((sgn b : ℤ) : ℝ) = -1 := by
  cases b <;> simp

theorem sgn_sq (b : Bool) : ((sgn b : ℤ) : ℝ) ^ 2 = 1 := by cases b <;> simp

/-- Flip the `i`-th step. -/
def flipAt (i : Fin n) (a : Fin n → Bool) : Fin n → Bool := Function.update a i (!a i)

theorem flipAt_involutive (i : Fin n) : Function.Involutive (flipAt i) := by
  intro a
  simp [flipAt]

theorem sgn_flipAt (i : Fin n) (a : Fin n → Bool) :
    ((sgn (flipAt i a i) : ℤ) : ℝ) = -((sgn (a i) : ℤ) : ℝ) := by
  simp [flipAt, sgn_not]

theorem sum_sgn_flipAt (i : Fin n) (a : Fin n → Bool) :
    ∑ j, ((sgn (flipAt i a j) : ℤ) : ℝ) = ∑ j, ((sgn (a j) : ℤ) : ℝ) - 2 * ((sgn (a i) : ℤ) : ℝ) := by
  have h : ∀ j, ((sgn (flipAt i a j) : ℤ) : ℝ) =
      ((sgn (a j) : ℤ) : ℝ) + if j = i then -2 * ((sgn (a i) : ℤ) : ℝ) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp [sgn_flipAt]; ring
    · simp [flipAt, hj]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end PiBool

section Top

variable {n : ℕ}

/-- The law of the signs. -/
noncomputable abbrev signLaw (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n => uniformBool

theorem integral_exp_sgn (t : ℝ) :
    ∫ b, Real.exp (t * ((sgn b : ℤ) : ℝ)) ∂uniformBool = Real.cosh t := by
  rw [integral_fintype (Integrable.of_finite)]
  simp only [Fintype.sum_bool, uniformBool_real_singleton, sgn_true, sgn_false, smul_eq_mul]
  rw [Real.cosh_eq]
  simp only [Int.cast_one, Int.cast_neg]
  ring_nf

theorem integral_exp_walk (t : ℝ) :
    ∫ a, Real.exp (t * ∑ j, ((sgn (a j) : ℤ) : ℝ)) ∂(signLaw n) = Real.cosh t ^ n := by
  have h : ∀ a : Fin n → Bool, Real.exp (t * ∑ j, ((sgn (a j) : ℤ) : ℝ)) =
      ∏ j, Real.exp (t * ((sgn (a j) : ℤ) : ℝ)) := fun a => by
    rw [Finset.mul_sum, Real.exp_sum]
  simp only [h]
  rw [signLaw, integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ b => Real.exp (t * ((sgn b : ℤ) : ℝ)))]
  simp [integral_exp_sgn]

theorem sum_mgf_walk_le (t : ℝ) :
    ∑ a : Fin n → Bool, (signLaw n).real {a} * Real.exp (t * ∑ j, ((sgn (a j) : ℤ) : ℝ)) ≤
      Real.exp (n * t ^ 2 / 2) := by
  have h := integral_exp_walk (n := n) t
  rw [integral_fintype (Integrable.of_finite)] at h
  simp only [smul_eq_mul] at h
  rw [h]
  calc Real.cosh t ^ n ≤ (Real.exp (t ^ 2 / 2)) ^ n :=
        pow_le_pow_left₀ (Real.cosh_pos t).le (Real.cosh_le_exp_half_sq t) n
    _ = Real.exp (n * t ^ 2 / 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

theorem lintegral_exp_sq_walk_le {c : ℝ} (hc : 0 ≤ c) (hnc : n * c < 1 / 2) :
    ∫⁻ a, ENNReal.ofReal (Real.exp (c * (∑ j, ((sgn (a j) : ℤ) : ℝ)) ^ 2)) ∂(signLaw n) ≤
      ENNReal.ofReal (√(1 - 2 * (n * c)))⁻¹ := by
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (Filter.Eventually.of_forall fun a => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  exact gaussian_trick (fun a => (signLaw n).real {a})
    (fun a : Fin n → Bool => ∑ j, ((sgn (a j) : ℤ) : ℝ)) hc hnc sum_mgf_walk_le

end Top

section Main

theorem sq_bound_T {V s : ℝ} (hs : |s| ≤ 1) :
    (-(V * s) + (1 - s ^ 2) / 2) ^ 2 ≤ 2 * V ^ 2 + 1 / 2 := by
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [abs_le.1 hs]
  have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
  have h1 : (V * s) ^ 2 ≤ V ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg V) hs2
  have h2 : ((1 - s ^ 2) / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [sq_nonneg (V * s + (1 - s ^ 2) / 2)]

/-- **Chatterjee, Thm 3.1.**  The sum of `n` independent uniform signs can be coupled with a
`N(0, n)` variable so that `E exp(θ₀ |S_n - Z_n|) ≤ κ`, with universal constants. -/
theorem tusnady_top : ∃ κ θ₀ : ℝ, 0 < θ₀ ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → Fin n → Bool) (Z : Ω → ℝ),
      IsProbabilityMeasure P ∧ HasLaw ε (Measure.pi fun _ : Fin n => uniformBool) P ∧
      HasLaw Z (gaussianReal 0 (n : ℝ≥0)) P ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ₀ * |(walkSum (ε ω) n : ℝ) - Z ω|)) ∂P ≤
        ENNReal.ofReal κ := by
  refine ⟨Real.exp (1 / 8) * (2 * (Real.exp (1 / 64) * (√(7 / 8))⁻¹)), 1 / 8, by norm_num,
    fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set σ : ℝ := √n with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 hn0
  have hσ2 : σ ^ 2 = n := Real.sq_sqrt hn0.le
  obtain ⟨Ω, mΩ, P, a, Z, hP, ha, hZ, hbd⟩ := exists_coupling_of_pairs (A := Fin n → Bool)
    (ι := Fin n) (signLaw n) (fun a => pi_uniformBool_real_singleton a) (fun _ => 1)
    (fun i a => ((sgn (a i) : ℤ) : ℝ)) flipAt (fun a => ∑ j, ((sgn (a j) : ℤ) : ℝ))
    (fun a => by simp) flipAt_involutive (fun i a => Or.inr (sgn_cases _))
    (fun i a => sgn_flipAt i a) (fun i a => sum_sgn_flipAt i a) σ hσ
  refine ⟨Ω, mΩ, P, a, Z, hP, ha, ?_, ?_⟩
  · have : (σ ^ 2).toNNReal = (n : ℝ≥0) := by rw [hσ2]; exact Real.toNNReal_natCast n
    rwa [this] at hZ
  have hwalk : ∀ b : Fin n → Bool, ((walkSum b n : ℤ) : ℝ) = ∑ j, ((sgn (b j) : ℤ) : ℝ) := fun b => by
    rw [walkSum_univ]; push_cast; rfl
  simp only [hwalk]
  refine (hbd (1 / 8) (by norm_num)).trans ?_
  set c : ℝ := 4 * (1 / 8) ^ 2 / n with hc
  have hnc : (n : ℝ) * c = 1 / 16 := by rw [hc]; field_simp; norm_num
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ p : (Fin n → Bool) × ℝ,
      ENNReal.ofReal (Real.exp (2 * (1 / 8) ^ 2 * ((∑ i : Fin n, (fun _ => (1 : ℝ)) i *
          ((sgn (p.1 i) : ℤ) : ℝ) ^ 2 - (∑ j, ((sgn (p.1 j) : ℤ) : ℝ)) * clampY p.2 +
          (1 - clampY p.2 ^ 2) / 2) - σ ^ 2) ^ 2 / σ ^ 2)) ≤
        ENNReal.ofReal (Real.exp (c * (∑ j, ((sgn (p.1 j) : ℤ) : ℝ)) ^ 2)) *
          ENNReal.ofReal (Real.exp ((1 / 8) ^ 2 / n)) := by
    intro p
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : ∑ i : Fin n, (fun _ => (1 : ℝ)) i * ((sgn (p.1 i) : ℤ) : ℝ) ^ 2 = n := by
      simp [sgn_sq]
    rw [h1, hσ2]
    set V : ℝ := ∑ j, ((sgn (p.1 j) : ℤ) : ℝ) with hV
    have h2 := sq_bound_T (V := V) (abs_clampY_le p.2)
    have hx : (n : ℝ) - V * clampY p.2 + (1 - clampY p.2 ^ 2) / 2 - n =
        -(V * clampY p.2) + (1 - clampY p.2 ^ 2) / 2 := by ring
    rw [hx]
    calc 2 * (1 / 8) ^ 2 * (-(V * clampY p.2) + (1 - clampY p.2 ^ 2) / 2) ^ 2 / n
        ≤ 2 * (1 / 8) ^ 2 * (2 * V ^ 2 + 1 / 2) / n := by gcongr
      _ = c * V ^ 2 + (1 / 8) ^ 2 / n := by rw [hc]; field_simp; ring
  set F : (Fin n → Bool) → ENNReal := fun a =>
    ENNReal.ofReal (Real.exp (c * (∑ j, ((sgn (a j) : ℤ) : ℝ)) ^ 2)) with hF
  have hFm : Measurable fun p : (Fin n → Bool) × ℝ => F p.1 :=
    (measurable_finite_domain F).comp measurable_fst
  have hk : ENNReal.ofReal (Real.exp ((1 / 8) ^ 2 / n)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hint : ∫⁻ p, ENNReal.ofReal (Real.exp (2 * (1 / 8) ^ 2 * ((∑ i : Fin n,
        (fun _ => (1 : ℝ)) i * ((sgn (p.1 i) : ℤ) : ℝ) ^ 2 - (∑ j, ((sgn (p.1 j) : ℤ) : ℝ)) *
          clampY p.2 + (1 - clampY p.2 ^ 2) / 2) - σ ^ 2) ^ 2 / σ ^ 2))
        ∂((signLaw n).prod uniformSymm) ≤
      (∫⁻ a, F a ∂(signLaw n)) * ENNReal.ofReal (Real.exp ((1 / 8) ^ 2 / n)) := by
    calc _ ≤ ∫⁻ p, F p.1 * ENNReal.ofReal (Real.exp ((1 / 8) ^ 2 / n)) ∂((signLaw n).prod uniformSymm) :=
          lintegral_mono hpt
      _ = (∫⁻ p, F p.1 ∂((signLaw n).prod uniformSymm)) *
            ENNReal.ofReal (Real.exp ((1 / 8) ^ 2 / n)) := lintegral_mul_const' _ _ hk
      _ = _ := by
          congr 1
          rw [lintegral_prod _ hFm.aemeasurable]
          simp
  have hE := lintegral_exp_sq_walk_le (n := n) hc0 (by rw [hnc]; norm_num)
  have h78 : 1 - 2 * ((n : ℝ) * c) = 7 / 8 := by rw [hnc]; norm_num
  rw [h78] at hE
  have hexp : Real.exp ((1 / 8) ^ 2 / n) ≤ Real.exp (1 / 64) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_iff₀ hn0]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  calc ENNReal.ofReal (Real.exp (1 / 8)) * (2 * ∫⁻ p, _ ∂((signLaw n).prod uniformSymm))
      ≤ ENNReal.ofReal (Real.exp (1 / 8)) * (2 * ((∫⁻ a, F a ∂(signLaw n)) *
          ENNReal.ofReal (Real.exp ((1 / 8) ^ 2 / n)))) := by gcongr
    _ ≤ ENNReal.ofReal (Real.exp (1 / 8)) * (2 * (ENNReal.ofReal (√(7 / 8))⁻¹ *
          ENNReal.ofReal (Real.exp (1 / 64)))) := by
        gcongr
    _ = ENNReal.ofReal (Real.exp (1 / 8) * (2 * (Real.exp (1 / 64) * (√(7 / 8))⁻¹))) := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        simp [mul_comm]

end Main

end

end DirectedUST.Infrastructure.KMT
