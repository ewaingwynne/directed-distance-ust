module

public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Concentration of the maximal partial sum of i.i.d. one-sided heavy-tailed increments

Source-independent probability lemma for Theorem 6.1 (graph nodes `thm:6.1#mgf-bound`,
`thm:6.1#concentration-lemma`; in-project repair S5-P1 of `[GM21a, Lemma 5.4]`).

Let `D` be real, `E D = 0`, `D ≤ 1` a.s., and `P[D ≤ -x] ≤ K x^{-3/2}` for `x ≥ 1`.

* `mgf_bound`: for `θ ∈ (0,1]`, `D` is integrable (`integrable_of_tail`), `e^{θD}` is integrable and
  `E e^{θ D} ≤ exp (mgfConst K * θ^{3/2})` with `mgfConst K = 2 + 6 K`.
* `concentration_max_partialSum`: for i.i.d. `D i` of this kind, every `m ≥ 1` and every `lam`,
  `P[∃ j ≤ m, lam * m^{2/3} ≤ ∑_{i<j} D i] ≤ exp (mgfConst K) * exp (-lam)`.
  The proof is Doob's maximal inequality for the submartingale `exp (θ S_j)` with the choice
  `θ = m^{-2/3}` (the choice `θ = m^{-1/3}` suggested in the brief gives the unbounded exponent
  `K' m^{1/2}`; with `θ = m^{-2/3}` one gets `θ * lam * m^{2/3} = lam` and `m θ^{3/2} = 1`).
* `concentration_max_partialSum_exists`: the same with constants `c_a, c_b > 0` quantified before the
  probability space, `m` and `λ`.
-/

open MeasureTheory ProbabilityTheory Set Real

universe u

namespace DirectedUST.Infrastructure.LimitTheory

@[expose] public section

variable {Ω : Type u} [MeasurableSpace Ω]

theorem layer_bound (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (h0 : ∀ ω, 0 ≤ f ω) {g : ℝ → ℝ} (hg0 : ∀ t, 0 ≤ g t) (hgi : IntegrableOn g (Ioi 0))
    (hP : ∀ t, 0 < t → μ.real {ω | t < f ω} ≤ g t) :
    Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ ∫ t in Ioi 0, g t := by
  have hl : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ∫⁻ t in Ioi (0:ℝ), μ {ω | t < f ω} :=
    lintegral_eq_lintegral_meas_lt μ (ae_of_all _ h0) hf.aemeasurable
  have hle : ∫⁻ t in Ioi (0:ℝ), μ {ω | t < f ω} ≤ ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (g t) := by
    refine setLIntegral_mono' measurableSet_Ioi (fun t ht => ?_)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | t < f ω})]
    exact ENNReal.ofReal_le_ofReal (hP t ht)
  have hg : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (g t) = ENNReal.ofReal (∫ t in Ioi 0, g t) :=
    (ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)).symm
  have hfin : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal (∫ t in Ioi 0, g t) := by
    rw [hl, ← hg]; exact hle
  refine ⟨⟨hf.aestronglyMeasurable, ?_⟩, ?_⟩
  · have : ∫⁻ ω, ‖f ω‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ :=
      lintegral_congr (fun ω => Real.enorm_eq_ofReal (h0 ω))
    unfold HasFiniteIntegral
    rw [this]; exact lt_of_le_of_lt hfin ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hf.aestronglyMeasurable]
    calc _ ≤ (ENNReal.ofReal (∫ t in Ioi 0, g t)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
      _ = _ := ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi (fun t _ => hg0 t))


theorem exp_le_of_nonneg {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : exp y ≤ 1 + y + y ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_of_nonneg h0]; exact h1)
  have h2 := (abs_le.1 this).2
  linarith

theorem exp_le_of_neg {y : ℝ} (hy : y < 0) : exp y ≤ 1 + y + min (y ^ 2) (-y) := by
  have e1 : exp y ≤ 1 := Real.exp_le_one_iff.2 hy.le
  have e2 : exp y ≤ 1 + y + y ^ 2 := by
    by_cases hc : -1 ≤ y
    · have := Real.abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_of_neg hy]; linarith)
      have h2 := (abs_le.1 this).2
      linarith
    · replace hc := not_le.1 hc
      nlinarith
  rcases le_total (y ^ 2) (-y) with h | h
  · rw [min_eq_left h]; exact e2
  · rw [min_eq_right h]; linarith

/-- The constant of the exponential-moment bound. -/
def mgfConst (K : ℝ) : ℝ := 2 + 6 * K

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem integrable_of_tail {D : Ω → ℝ} (hD : Measurable D) (hle : ∀ᵐ ω ∂μ, D ω ≤ 1) {K : ℝ}
    (htail : ∀ x : ℝ, 1 ≤ x → μ.real {ω | D ω ≤ -x} ≤ K * x ^ (-(3 / 2 : ℝ))) :
    Integrable D μ := by
  set g : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) +
    (Ioi (1:ℝ)).indicator (fun t => K * t ^ (-(3 / 2 : ℝ))) with hg
  have hK : 0 ≤ K := by
    have := htail 1 le_rfl
    simp at this
    exact le_trans measureReal_nonneg this
  have hg0 : ∀ t, 0 ≤ g t := by
    intro t
    simp only [hg, Pi.add_apply]
    refine add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) ?_
    refine Set.indicator_nonneg (fun s hs => ?_) _
    have : (0:ℝ) < s := lt_trans zero_lt_one hs
    positivity
  have hgi : Integrable g := by
    refine Integrable.add ?_ ?_
    · exact (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
    · exact (integrable_indicator_iff measurableSet_Ioi).2
        ((integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul K)
  have key := layer_bound μ (f := fun ω => max (-D ω) 0) (hD.neg.max measurable_const)
    (fun ω => le_max_right _ _) hg0 hgi.integrableOn (g := g) (by
      intro t ht
      by_cases h1 : t ≤ 1
      · have : g t = 1 := by simp [hg, Set.indicator, ht, h1, not_lt.2 h1]
        rw [this]; exact measureReal_le_one
      · replace h1 := not_le.1 h1
        have : g t = K * t ^ (-(3 / 2 : ℝ)) := by
          simp [hg, Set.indicator, h1, not_le.2 h1]
        rw [this]
        refine le_trans (measureReal_mono ?_) (htail t h1.le)
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have : -D ω > t := by
          by_contra hc
          replace hc := not_lt.1 hc
          exact absurd hω (not_lt.2 (max_le hc ht.le))
        linarith)
  have hint : Integrable (fun ω => max (-D ω) 0) μ := key.1
  refine Integrable.mono' (g := fun ω => 1 + max (-D ω) 0) ((integrable_const (1:ℝ)).add hint)
    hD.aestronglyMeasurable ?_
  filter_upwards [hle] with ω hω
  rw [Real.norm_eq_abs, abs_le]
  have := le_max_left (-D ω) 0
  constructor <;> linarith [le_max_right (-D ω) 0]

theorem div_rpow_neg {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ) :
    (a / θ) ^ (-(3 / 2 : ℝ)) = θ ^ (3 / 2 : ℝ) * a ^ (-(3 / 2 : ℝ)) := by
  rw [Real.div_rpow ha hθ.le, Real.rpow_neg hθ.le, div_eq_mul_inv, inv_inv, mul_comm]

/-- The tail-majorant of the truncated second moment. -/
noncomputable def gF (θ c : ℝ) (t : ℝ) : ℝ :=
  (Ioc (0:ℝ) (θ ^ 2)).indicator (fun _ => (1:ℝ)) t +
    (Ioc (0:ℝ) 1).indicator (fun t => c * t ^ (-(3 / 4 : ℝ))) t +
    (Ioi (1:ℝ)).indicator (fun t => c * t ^ (-(3 / 2 : ℝ))) t

theorem gF_nonneg {θ c : ℝ} (hc : 0 ≤ c) (t : ℝ) : 0 ≤ gF θ c t := by
  unfold gF
  refine add_nonneg (add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) ?_) ?_
  · refine Set.indicator_nonneg (fun s hs => ?_) _
    have : (0:ℝ) < s := hs.1
    positivity
  · refine Set.indicator_nonneg (fun s hs => ?_) _
    have : (0:ℝ) < s := lt_trans zero_lt_one hs
    positivity

theorem gF_integral {θ c : ℝ} :
    IntegrableOn (gF θ c) (Ioi 0) ∧ ∫ t in Ioi (0:ℝ), gF θ c t = θ ^ 2 + 6 * c := by
  have h1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc (0:ℝ) (θ ^ 2)) := integrableOn_const (by simp)
  have h2 : IntegrableOn (fun t : ℝ => c * t ^ (-(3 / 4 : ℝ))) (Ioc (0:ℝ) 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := -(3 / 4 : ℝ)) (by norm_num))).const_mul c
  have h3 : IntegrableOn (fun t : ℝ => c * t ^ (-(3 / 2 : ℝ))) (Ioi (1:ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul c
  have i1 : Integrable ((Ioc (0:ℝ) (θ ^ 2)).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).2 h1
  have i2 : Integrable ((Ioc (0:ℝ) 1).indicator (fun t => c * t ^ (-(3 / 4 : ℝ)))) :=
    (integrable_indicator_iff measurableSet_Ioc).2 h2
  have i3 : Integrable ((Ioi (1:ℝ)).indicator (fun t => c * t ^ (-(3 / 2 : ℝ)))) :=
    (integrable_indicator_iff measurableSet_Ioi).2 h3
  have hint : Integrable (gF θ c) := by unfold gF; exact (i1.add i2).add i3
  refine ⟨hint.integrableOn, ?_⟩
  unfold gF
  rw [integral_add (f := fun t => (Ioc (0:ℝ) (θ ^ 2)).indicator (fun _ => (1:ℝ)) t +
      (Ioc (0:ℝ) 1).indicator (fun t => c * t ^ (-(3 / 4 : ℝ))) t)
      (g := fun t => (Ioi (1:ℝ)).indicator (fun t => c * t ^ (-(3 / 2 : ℝ))) t)
      (i1.add i2).integrableOn i3.integrableOn,
    integral_add i1.integrableOn i2.integrableOn,
    setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc,
    setIntegral_indicator measurableSet_Ioi]
  have e1 : Ioi (0:ℝ) ∩ Ioc 0 (θ ^ 2) = Ioc 0 (θ ^ 2) := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; tauto
  have e2 : Ioi (0:ℝ) ∩ Ioc 0 1 = Ioc 0 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; tauto
  have e3 : Ioi (0:ℝ) ∩ Ioi 1 = Ioi 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioi]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨lt_trans zero_lt_one h, h⟩
  rw [e1, e2, e3, setIntegral_const, integral_const_mul, integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by norm_num)),
    integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  simp only [Measure.real, Real.volume_Ioc, smul_eq_mul, mul_one]
  rw [ENNReal.toReal_ofReal (by have := sq_nonneg θ; linarith)]
  norm_num [Real.zero_rpow, Real.one_rpow]
  ring

omit [IsProbabilityMeasure μ] in
theorem tail_nonneg {D : Ω → ℝ} {K : ℝ}
    (htail : ∀ x : ℝ, 1 ≤ x → μ.real {ω | D ω ≤ -x} ≤ K * x ^ (-(3 / 2 : ℝ))) : 0 ≤ K := by
  have := htail 1 le_rfl
  simp only [Real.one_rpow, mul_one] at this
  exact le_trans measureReal_nonneg this

/-- Pointwise exponential bound. -/
theorem exp_mul_le {θ d : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hd : d ≤ 1) :
    exp (θ * d) ≤ 1 + θ * d + θ ^ 2 + min (θ ^ 2 * (max (-d) 0) ^ 2) (θ * max (-d) 0) := by
  rcases le_or_gt 0 d with h | h
  · have hm : max (-d) 0 = 0 := max_eq_right (by linarith)
    rw [hm]
    have := exp_le_of_nonneg (y := θ * d) (by positivity) (by nlinarith)
    have h2 : (θ * d) ^ 2 ≤ θ ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, min_self]
    linarith
  · have hm : max (-d) 0 = -d := max_eq_left (by linarith)
    rw [hm]
    have := exp_le_of_neg (y := θ * d) (by nlinarith)
    have e : min (θ ^ 2 * (-d) ^ 2) (θ * -d) = min ((θ * d) ^ 2) (-(θ * d)) := by
      congr 1 <;> ring
    rw [e]
    nlinarith [sq_nonneg θ]

/-- **Exponential-moment bound** (`thm:6.1#mgf-bound`): a centred real random variable
bounded above by `1` with `P[D ≤ -x] ≤ K x^{-3/2}` for `x ≥ 1` satisfies
`E e^{θ D} ≤ exp (K' θ^{3/2})` for `θ ∈ (0,1]`, `K' = 2 + 6K`. -/
theorem mgf_bound {D : Ω → ℝ} (hD : Measurable D) (hmean : ∫ ω, D ω ∂μ = 0)
    (hle : ∀ᵐ ω ∂μ, D ω ≤ 1) {K : ℝ}
    (htail : ∀ x : ℝ, 1 ≤ x → μ.real {ω | D ω ≤ -x} ≤ K * x ^ (-(3 / 2 : ℝ)))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Integrable (fun ω => exp (θ * D ω)) μ ∧
      mgf D μ θ ≤ exp (mgfConst K * θ ^ (3 / 2 : ℝ)) := by
  have hK := tail_nonneg μ htail
  have hDi := integrable_of_tail μ hD hle htail
  set c := K * θ ^ (3 / 2 : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  set F : Ω → ℝ := fun ω => min (θ ^ 2 * (max (-D ω) 0) ^ 2) (θ * max (-D ω) 0) with hF
  have hWm : Measurable fun ω => max (-D ω) 0 := hD.neg.max measurable_const
  have hFm : Measurable F := by
    refine Measurable.min ?_ ?_
    · exact (hWm.pow_const 2).const_mul _
    · exact hWm.const_mul _
  have hF0 : ∀ ω, 0 ≤ F ω := by
    intro ω
    have := le_max_right (-D ω) 0
    exact le_min (by positivity) (by positivity)
  have hP : ∀ t, 0 < t → μ.real {ω | t < F ω} ≤ gF θ c t := by
    intro t ht
    have g0 := gF_nonneg (θ := θ) hc0
    by_cases h1 : t ≤ θ ^ 2
    · have : gF θ c t ≥ 1 := by
        unfold gF
        have a1 : (Ioc (0:ℝ) (θ ^ 2)).indicator (fun _ => (1:ℝ)) t = 1 :=
          Set.indicator_of_mem (show t ∈ Ioc (0:ℝ) (θ ^ 2) from ⟨ht, h1⟩) _
        have a2 : 0 ≤ (Ioc (0:ℝ) 1).indicator (fun t => c * t ^ (-(3 / 4 : ℝ))) t := by
          refine Set.indicator_nonneg (fun s hs => ?_) _
          have : (0:ℝ) < s := hs.1
          positivity
        have a3 : 0 ≤ (Ioi (1:ℝ)).indicator (fun t => c * t ^ (-(3 / 2 : ℝ))) t := by
          refine Set.indicator_nonneg (fun s hs => ?_) _
          have : (0:ℝ) < s := lt_trans zero_lt_one hs
          positivity
        linarith
      exact le_trans measureReal_le_one this
    · replace h1 := not_le.1 h1
      by_cases h2 : t ≤ 1
      · -- middle range
        have hx : Real.sqrt t / θ ≥ 1 := by
          rw [ge_iff_le, le_div_iff₀ hθ0, one_mul]
          calc θ = Real.sqrt (θ ^ 2) := (Real.sqrt_sq hθ0.le).symm
            _ ≤ Real.sqrt t := Real.sqrt_le_sqrt h1.le
        have hsub : {ω | t < F ω} ⊆ {ω | D ω ≤ -(Real.sqrt t / θ)} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          have h3 : t < θ ^ 2 * (max (-D ω) 0) ^ 2 := lt_of_lt_of_le hω (min_le_left _ _)
          have h4 : Real.sqrt t < θ * max (-D ω) 0 := by
            have : Real.sqrt t < Real.sqrt ((θ * max (-D ω) 0) ^ 2) :=
              Real.sqrt_lt_sqrt ht.le (by rw [mul_pow]; exact h3)
            rwa [Real.sqrt_sq (by have := le_max_right (-D ω) 0; positivity)] at this
          have h5 : Real.sqrt t / θ < max (-D ω) 0 := by
            rw [div_lt_iff₀ hθ0]; linarith
          have h6 : 0 < Real.sqrt t / θ := by linarith
          have h7 : Real.sqrt t / θ < -D ω := by
            by_contra hcon
            have := max_le (not_lt.1 hcon) h6.le
            exact absurd h5 (not_lt.2 this)
          linarith
        have := htail _ hx
        have e : (Real.sqrt t / θ) ^ (-(3 / 2 : ℝ)) = θ ^ (3 / 2 : ℝ) * t ^ (-(3 / 4 : ℝ)) := by
          rw [div_rpow_neg (Real.sqrt_nonneg t) hθ0, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
          norm_num
        have hg : gF θ c t = c * t ^ (-(3 / 4 : ℝ)) := by
          unfold gF
          simp [Set.indicator, not_le.2 h1, ht, h2, not_lt.2 h2]
        rw [hg, hc]
        calc _ ≤ _ := measureReal_mono hsub
          _ ≤ _ := this
          _ = _ := by rw [e]; ring
      · replace h2 := not_le.1 h2
        have hx : t / θ ≥ 1 := by
          rw [ge_iff_le, le_div_iff₀ hθ0]; nlinarith
        have hsub : {ω | t < F ω} ⊆ {ω | D ω ≤ -(t / θ)} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          have h3 : t < θ * max (-D ω) 0 := lt_of_lt_of_le hω (min_le_right _ _)
          have h5 : t / θ < max (-D ω) 0 := by
            rw [div_lt_iff₀ hθ0]; linarith
          have h6 : 0 < t / θ := by positivity
          have h7 : t / θ < -D ω := by
            by_contra hcon
            have := max_le (not_lt.1 hcon) h6.le
            exact absurd h5 (not_lt.2 this)
          linarith
        have := htail _ hx
        have e : (t / θ) ^ (-(3 / 2 : ℝ)) = θ ^ (3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) :=
          div_rpow_neg ht.le hθ0
        have hg : gF θ c t = c * t ^ (-(3 / 2 : ℝ)) := by
          unfold gF
          have : ¬ t ≤ θ ^ 2 := by nlinarith
          simp [Set.indicator, this, ht, h2, not_le.2 h2]
        rw [hg, hc]
        calc _ ≤ _ := measureReal_mono hsub
          _ ≤ _ := this
          _ = _ := by rw [e]; ring
  have hLay := layer_bound μ hFm hF0 (gF_nonneg hc0) (gF_integral (θ := θ) (c := c)).1 hP
  have hFi : Integrable F μ := hLay.1
  have hFint : ∫ ω, F ω ∂μ ≤ θ ^ 2 + 6 * c := by
    have := hLay.2; rwa [(gF_integral (θ := θ) (c := c)).2] at this
  have hRi : Integrable (fun ω => 1 + θ * D ω + θ ^ 2 + F ω) μ :=
    ((((integrable_const (1:ℝ)).add (hDi.const_mul θ)).add (integrable_const (θ ^ 2))).add hFi)
  have hbd : ∀ᵐ ω ∂μ, exp (θ * D ω) ≤ 1 + θ * D ω + θ ^ 2 + F ω := by
    filter_upwards [hle] with ω hω using exp_mul_le hθ0 hθ1 hω
  have hEi : Integrable (fun ω => exp (θ * D ω)) μ := by
    refine Integrable.mono' hRi (hD.const_mul θ).exp.aestronglyMeasurable ?_
    filter_upwards [hbd] with ω hω
    rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine ⟨hEi, ?_⟩
  have hint_eq : ∫ ω, (1 + θ * D ω + θ ^ 2 + F ω) ∂μ = 1 + θ * ∫ ω, D ω ∂μ + θ ^ 2 + ∫ ω, F ω ∂μ := by
    have i2 : Integrable (fun ω => 1 + θ * D ω) μ := (integrable_const (1:ℝ)).add (hDi.const_mul θ)
    have i3 : Integrable (fun ω => 1 + θ * D ω + θ ^ 2) μ := i2.add (integrable_const (θ ^ 2))
    rw [integral_add i3 hFi, integral_add i2 (integrable_const (θ ^ 2)),
      integral_add (integrable_const (1:ℝ)) (hDi.const_mul θ), integral_const_mul]
    simp
  have hmono := integral_mono_ae hEi hRi hbd
  have hθ32 : θ ^ 2 ≤ θ ^ (3 / 2 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1 (show (3 / 2 : ℝ) ≤ 2 by norm_num)
    simpa using this
  have hexp := Real.add_one_le_exp (mgfConst K * θ ^ (3 / 2 : ℝ))
  unfold mgf mgfConst at *
  rw [hint_eq, hmean] at hmono
  nlinarith [hmono, hFint, hθ32, hexp, hK, Real.rpow_nonneg hθ0.le (3 / 2 : ℝ)]

theorem one_le_mgf {D : Ω → ℝ} (hDi : Integrable D μ) (hmean : ∫ ω, D ω ∂μ = 0) {θ : ℝ}
    (hEi : Integrable (fun ω => exp (θ * D ω)) μ) : 1 ≤ mgf D μ θ := by
  have hi : Integrable (fun ω => 1 + θ * D ω) μ := (integrable_const (1:ℝ)).add (hDi.const_mul θ)
  have := integral_mono hi hEi (fun ω => by
    have := Real.add_one_le_exp (θ * D ω); simp only; linarith)
  rw [integral_add (integrable_const (1:ℝ)) (hDi.const_mul θ), integral_const_mul, hmean] at this
  unfold mgf
  simpa using this

/-- The filtration generated by the first `j` variables. -/
def partialFiltration (D : ℕ → Ω → ℝ) (hD : ∀ i, Measurable (D i)) :
    Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq j := ⨆ i ∈ Finset.range j, MeasurableSpace.comap (D i) (inferInstance : MeasurableSpace ℝ)
  mono' := fun a b hab => biSup_mono (fun i hi => by
    simp only [Finset.mem_range] at hi ⊢; omega)
  le' := fun j => iSup₂_le (fun i _ => (hD i).comap_le)

theorem submartingale_exp_partialSum {D : ℕ → Ω → ℝ} (hD : ∀ i, Measurable (D i))
    (hind : iIndepFun D μ) {θ : ℝ} (hint : ∀ i, Integrable (fun ω => exp (θ * D i ω)) μ)
    (hM : ∀ i, 1 ≤ mgf (D i) μ θ) :
    Submartingale (fun j ω => exp (θ * ∑ i ∈ Finset.range j, D i ω))
      (partialFiltration D hD) μ := by
  have hIntS : ∀ j, Integrable (fun ω => exp (θ * ∑ i ∈ Finset.range j, D i ω)) μ := by
    intro j
    have := hind.integrable_exp_mul_sum hD (s := Finset.range j) (t := θ) (fun i _ => hint i)
    simpa [Finset.sum_apply] using this
  have hmeasS : ∀ j, StronglyMeasurable[partialFiltration D hD j]
      (fun ω => exp (θ * ∑ i ∈ Finset.range j, D i ω)) := by
    intro j
    have : Measurable[partialFiltration D hD j] (fun ω => ∑ i ∈ Finset.range j, D i ω) := by
      refine Finset.measurable_sum _ (fun i hi => ?_)
      exact (comap_measurable (D i)).mono (le_iSup₂ (f := fun i (_ : i ∈ Finset.range j) =>
        MeasurableSpace.comap (D i) (inferInstance : MeasurableSpace ℝ)) i hi) le_rfl
    exact (Real.measurable_exp.comp (this.const_mul θ)).stronglyMeasurable
  refine submartingale_nat (fun j => hmeasS j) hIntS (fun j => ?_)
  -- one step
  set 𝒢 := partialFiltration D hD
  have hsplit : (fun ω => exp (θ * ∑ i ∈ Finset.range (j + 1), D i ω)) =
      fun ω => exp (θ * ∑ i ∈ Finset.range j, D i ω) * exp (θ * D j ω) := by
    funext ω; rw [Finset.sum_range_succ, mul_add, Real.exp_add]
  have hindep : Indep (MeasurableSpace.comap (D j) (inferInstance : MeasurableSpace ℝ)) (𝒢 j) μ := by
    have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (D i)
      (inferInstance : MeasurableSpace ℝ)) (fun i => (hD i).comap_le)
      ((iIndepFun_iff_iIndep _ D μ).1 hind) (S := {j}) (T := ((Finset.range j : Finset ℕ) : Set ℕ))
      (by
        rw [Set.disjoint_singleton_left]; simp)
    show Indep (MeasurableSpace.comap (D j) (inferInstance : MeasurableSpace ℝ))
      (⨆ i ∈ Finset.range j, MeasurableSpace.comap (D i) (inferInstance : MeasurableSpace ℝ)) μ
    simpa [Finset.mem_coe] using h
  have hmeas1 : StronglyMeasurable[MeasurableSpace.comap (D j) (inferInstance : MeasurableSpace ℝ)]
      (fun ω => exp (θ * D j ω)) :=
    (Real.measurable_exp.comp ((comap_measurable (D j)).const_mul θ)).stronglyMeasurable
  have hcond : μ[fun ω => exp (θ * D j ω) | 𝒢 j] =ᵐ[μ] fun _ => μ[fun ω => exp (θ * D j ω)] :=
    condExp_indep_eq (hD j).comap_le (𝒢.le j) hmeas1 hindep
  have hprod : Integrable (fun ω => exp (θ * ∑ i ∈ Finset.range j, D i ω) * exp (θ * D j ω)) μ := by
    rw [← hsplit]; exact hIntS (j + 1)
  have hpull : μ[fun ω => exp (θ * ∑ i ∈ Finset.range j, D i ω) * exp (θ * D j ω) | 𝒢 j] =ᵐ[μ]
      fun ω => exp (θ * ∑ i ∈ Finset.range j, D i ω) * μ[fun ω => exp (θ * D j ω) | 𝒢 j] ω :=
    condExp_mul_of_stronglyMeasurable_left (m := 𝒢 j) (hmeasS j) hprod (hint j)
  show _ ≤ᵐ[μ] μ[fun ω => exp (θ * ∑ i ∈ Finset.range (j + 1), D i ω) | 𝒢 j]
  rw [hsplit]
  filter_upwards [hpull, hcond] with ω h1 h2
  rw [h1, h2]
  have hMj : μ[fun ω => exp (θ * D j ω)] = mgf (D j) μ θ := rfl
  rw [hMj]
  have := hM j
  have hp := (exp_pos (θ * ∑ i ∈ Finset.range j, D i ω)).le
  nlinarith

/-- **Doob step**: for a submartingale-type exponential, the maximal tail is bounded by
`exp (-θ a) * mgf^m`. -/
theorem max_exp_partialSum_le {D : ℕ → Ω → ℝ} (hD : ∀ i, Measurable (D i))
    (hind : iIndepFun D μ) {θ : ℝ} (hint : ∀ i, Integrable (fun ω => exp (θ * D i ω)) μ)
    (hM : ∀ i, 1 ≤ mgf (D i) μ θ) (hθ : 0 ≤ θ) (m : ℕ) (a : ℝ) :
    μ.real {ω | ∃ j ≤ m, a ≤ ∑ i ∈ Finset.range j, D i ω} * exp (θ * a) ≤
      ∏ i ∈ Finset.range m, mgf (D i) μ θ := by
  have hsub := submartingale_exp_partialSum μ hD hind hint hM
  have hnn : 0 ≤ (fun (j : ℕ) (ω : Ω) => exp (θ * ∑ i ∈ Finset.range j, D i ω)) :=
    fun j ω => (exp_pos _).le
  have hεe : ((Real.toNNReal (exp (θ * a)) : NNReal) : ℝ) = exp (θ * a) :=
    Real.coe_toNNReal _ (exp_pos _).le
  have key := maximal_ineq hsub hnn (ε := Real.toNNReal (exp (θ * a))) m
  set A := {ω | ((Real.toNNReal (exp (θ * a)) : NNReal) : ℝ) ≤
    (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
      fun k => exp (θ * ∑ i ∈ Finset.range k, D i ω)} with hA
  have hEA : {ω | ∃ j ≤ m, a ≤ ∑ i ∈ Finset.range j, D i ω} ⊆ A := by
    rintro ω ⟨j, hj, hja⟩
    simp only [hA, Set.mem_ofPred_eq]
    rw [hεe]
    refine le_trans ?_ (Finset.le_sup' (fun k => exp (θ * ∑ i ∈ Finset.range k, D i ω))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hja hθ)
  have hmgf : ∫ ω, exp (θ * ∑ i ∈ Finset.range m, D i ω) ∂μ =
      ∏ i ∈ Finset.range m, mgf (D i) μ θ := by
    have := hind.mgf_sum hD (t := θ) (Finset.range m)
    simpa [mgf, Finset.sum_apply] using this
  have hprod0 : 0 ≤ ∏ i ∈ Finset.range m, mgf (D i) μ θ :=
    Finset.prod_nonneg (fun i _ => mgf_nonneg)
  have hIntS : Integrable (fun ω => exp (θ * ∑ i ∈ Finset.range m, D i ω)) μ := by
    have := hind.integrable_exp_mul_sum hD (s := Finset.range m) (t := θ) (fun i _ => hint i)
    simpa [Finset.sum_apply] using this
  have h1 : ∫ ω in A, exp (θ * ∑ i ∈ Finset.range m, D i ω) ∂μ ≤
      ∏ i ∈ Finset.range m, mgf (D i) μ θ := by
    rw [← hmgf]
    exact setIntegral_le_integral hIntS (ae_of_all _ fun ω => (exp_pos _).le)
  have key2 := key.trans (ENNReal.ofReal_le_ofReal h1)
  have key3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top key2
  rw [ENNReal.toReal_ofReal hprod0, ENNReal.toReal_mul, ENNReal.coe_toReal, hεe] at key3
  calc _ ≤ μ.real A * exp (θ * a) := mul_le_mul_of_nonneg_right (measureReal_mono hEA) (exp_pos _).le
    _ = _ := by rw [mul_comm]; rfl
    _ ≤ _ := key3

/-- **Concentration of the maximal partial sum** (`thm:6.1#concentration-lemma`): for i.i.d.
`D i` with mean `0`, `D 0 ≤ 1` a.s. and `P[D 0 ≤ -x] ≤ K x^{-3/2}` (`x ≥ 1`), for every `m ≥ 1`
and `lam`,
`P[∃ j ≤ m, lam * m^{2/3} ≤ ∑_{i<j} D i] ≤ exp (K') * exp (-lam)`, `K' = mgfConst K = 2 + 6K`. -/
theorem concentration_max_partialSum {D : ℕ → Ω → ℝ} (hD : ∀ i, Measurable (D i))
    (hind : iIndepFun D μ) (hid : ∀ i, IdentDistrib (D i) (D 0) μ μ)
    (hmean : ∫ ω, D 0 ω ∂μ = 0) (hle : ∀ᵐ ω ∂μ, D 0 ω ≤ 1) {K : ℝ}
    (htail : ∀ x : ℝ, 1 ≤ x → μ.real {ω | D 0 ω ≤ -x} ≤ K * x ^ (-(3 / 2 : ℝ)))
    {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) :
    μ.real {ω | ∃ j ≤ m, lam * (m : ℝ) ^ (2 / 3 : ℝ) ≤ ∑ i ∈ Finset.range j, D i ω} ≤
      exp (mgfConst K) * exp (-lam) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set θ : ℝ := (m : ℝ) ^ (-(2 / 3 : ℝ)) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hm0 _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm1 (by norm_num)
  obtain ⟨hint0, hmgf0⟩ := mgf_bound μ (hD 0) hmean hle htail hθ0 hθ1
  have hDi := integrable_of_tail μ (hD 0) hle htail
  have hM0 := one_le_mgf μ hDi hmean hint0
  have hmgfi : ∀ i, mgf (D i) μ θ = mgf (D 0) μ θ := fun i => by
    rw [mgf_congr_identDistrib (hid i)]
  have hinti : ∀ i, Integrable (fun ω => exp (θ * D i ω)) μ := fun i =>
    ((hid i).comp (u := fun x => exp (θ * x)) (Real.measurable_exp.comp
      (measurable_const.mul measurable_id))).integrable_iff.2 hint0
  have hdoob := max_exp_partialSum_le μ hD hind hinti (fun i => by rw [hmgfi]; exact hM0)
    hθ0.le m (lam * (m : ℝ) ^ (2 / 3 : ℝ))
  have hθa : θ * (lam * (m : ℝ) ^ (2 / 3 : ℝ)) = lam := by
    rw [hθ, ← mul_assoc, mul_comm _ lam, mul_assoc, ← Real.rpow_add hm0]
    norm_num
  have hθ32 : θ ^ (3 / 2 : ℝ) = (m : ℝ)⁻¹ := by
    rw [hθ, ← Real.rpow_mul hm0.le]
    norm_num
    exact Real.rpow_neg_one _
  have hprod : ∏ i ∈ Finset.range m, mgf (D i) μ θ ≤ exp (mgfConst K) := by
    simp only [hmgfi, Finset.prod_const, Finset.card_range]
    calc mgf (D 0) μ θ ^ m ≤ (exp (mgfConst K * θ ^ (3 / 2 : ℝ))) ^ m :=
          pow_le_pow_left₀ mgf_nonneg hmgf0 m
      _ = exp (mgfConst K) := by
          rw [← Real.exp_nat_mul, hθ32]
          congr 1
          field_simp
  rw [hθa] at hdoob
  have hpos := exp_pos lam
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos]
  exact hdoob.trans hprod

/-- Existential form of `concentration_max_partialSum`: the constants `c_a, c_b > 0` depend only on
`K` (they are quantified before the probability space, `m` and `lam`). -/
theorem concentration_max_partialSum_exists (K : ℝ) :
    ∃ c_a c_b : ℝ, 0 < c_a ∧ 0 < c_b ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (D : ℕ → Ω → ℝ), (∀ i, Measurable (D i)) → iIndepFun D μ →
        (∀ i, IdentDistrib (D i) (D 0) μ μ) → ∫ ω, D 0 ω ∂μ = 0 → (∀ᵐ ω ∂μ, D 0 ω ≤ 1) →
        (∀ x : ℝ, 1 ≤ x → μ.real {ω | D 0 ω ≤ -x} ≤ K * x ^ (-(3 / 2 : ℝ))) →
        ∀ m : ℕ, 1 ≤ m → ∀ lam : ℝ, 0 < lam →
          μ.real {ω | ∃ j ≤ m, lam * (m : ℝ) ^ (2 / 3 : ℝ) ≤ ∑ i ∈ Finset.range j, D i ω} ≤
            c_a * exp (-(c_b * lam)) := by
  refine ⟨exp (mgfConst K), 1, exp_pos _, one_pos, ?_⟩
  intro Ω _ μ _ D hD hind hid hmean hle htail m hm lam _
  have := concentration_max_partialSum μ hD hind hid hmean hle htail hm lam
  simpa using this

end
end DirectedUST.Infrastructure.LimitTheory
