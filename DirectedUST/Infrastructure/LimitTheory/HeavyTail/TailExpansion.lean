module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.ImproperIntegral
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.TailBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Heavy-tailed FCLT: tail-to-characteristic-function expansion (packet F2, part 3)

The layer-cake (Fubini) formula for `E[1_{Z>0}(e^{isZ} - 1 - isZ)]`, the splitting of `φ(t) - 1` into
positive and negative parts, the `O(t²)` bound of the negative part, the quantitative positive-part
expansion, and `charFun_expansion_of_tails`.
-/

open MeasureTheory Filter Asymptotics Set
open scoped Topology

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The layer-cake kernel `x ↦ i s (e^{i s x} - 1)`. -/
def layerKernel (s x : ℝ) : ℂ := Complex.I * (s : ℂ) * (Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)) - 1)

theorem continuous_layerKernel (s : ℝ) : Continuous (layerKernel s) := by
  unfold layerKernel; fun_prop

/-- The second-order remainder `g_s(z) = e^{isz} - 1 - isz`. -/
def expRem (s z : ℝ) : ℂ := Complex.exp (Complex.I * ((s * z : ℝ) : ℂ)) - 1 - Complex.I * ((s * z : ℝ) : ℂ)

theorem integral_layerKernel_Ioc (s : ℝ) {z : ℝ} (hz : 0 < z) :
    ∫ x in Ioc 0 z, layerKernel s x = expRem s z := by
  rw [← intervalIntegral.integral_of_le hz.le]
  have hd : ∀ x ∈ uIcc (0 : ℝ) z, HasDerivAt
      (fun x : ℝ => Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)) - 1 - Complex.I * ((s * x : ℝ) : ℂ))
      (layerKernel s x) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => ((s * x : ℝ) : ℂ)) (s : ℂ) x := by
      have := ((hasDerivAt_id x).const_mul s).ofReal_comp
      simpa using this
    have h2 := (h1.const_mul Complex.I).cexp
    have h3 := ((h2.sub_const 1).sub (h1.const_mul Complex.I))
    convert h3 using 1
    unfold layerKernel
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_layerKernel s).intervalIntegrable _ _)]
  simp [expRem]

theorem norm_cexp_sub_one_le_abs (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ ≤ min |u| 2 := by
  refine le_min ?_ ?_
  · simpa using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u))
  · calc ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (u : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_I_mul_ofReal]; norm_num

theorem norm_layerKernel_le (s : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖layerKernel s x‖ ≤ |s| * min (|s| * x) 2 := by
  unfold layerKernel
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
  have := norm_cexp_sub_one_le_abs (s * x)
  rwa [abs_mul, abs_of_pos hx] at this

theorem antitone_tailProb (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) :
    Antitone (fun x : ℝ => P.real {ω | x ≤ Z ω}) := fun a b hab =>
  measureReal_mono (fun ω (h : b ≤ Z ω) => (show a ≤ Z ω from hab.trans h))

/-- Layer-cake (Fubini) formula:
`E[1_{Z>0} (e^{isZ} - 1 - isZ)] = ∫₀^∞ i s (e^{isx} - 1) P[Z ≥ x] dx`. -/
theorem integral_expRem_eq (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : Measurable Z)
    (s : ℝ) (hs : s ≠ 0) (K : ℝ) (hK : ∀ x : ℝ, 0 < x → P.real {ω | x ≤ Z ω} ≤ K * x ^ (-(3 / 2 : ℝ))) :
    Integrable (fun ω => if 0 < Z ω then expRem s (Z ω) else 0) P ∧
    ∫ ω, (if 0 < Z ω then expRem s (Z ω) else 0) ∂P =
      ∫ x in Ioi (0 : ℝ), layerKernel s x * ((P.real {ω | x ≤ Z ω} : ℝ) : ℂ) := by
  set ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ)) with hν
  let F : Ω × ℝ → ℂ := {p : Ω × ℝ | p.2 ≤ Z p.1}.indicator (fun p => layerKernel s p.2)
  have hset : MeasurableSet {p : Ω × ℝ | p.2 ≤ Z p.1} :=
    measurableSet_le measurable_snd (hZ.comp measurable_fst)
  have hFm : Measurable F :=
    ((continuous_layerKernel s).measurable.comp measurable_snd).indicator hset
  have hinner : ∀ ω, ∫ x, F (ω, x) ∂ν = if 0 < Z ω then expRem s (Z ω) else 0 := by
    intro ω
    have : (fun x => F (ω, x)) = (Iic (Z ω)).indicator (layerKernel s) := by
      ext x; simp [F, Set.indicator, mem_Iic]
    rw [this, hν, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
    split_ifs with h
    · exact integral_layerKernel_Ioc s h
    · rw [Ioc_eq_empty (by simpa using h)]; simp
  have houter : ∀ x, ∫ ω, F (ω, x) ∂P = layerKernel s x * ((P.real {ω | x ≤ Z ω} : ℝ) : ℂ) := by
    intro x
    have : (fun ω => F (ω, x)) = {ω | x ≤ Z ω}.indicator (fun _ => layerKernel s x) := by
      ext ω; simp [F, Set.indicator]
    rw [this, integral_indicator_const _ (measurableSet_le measurable_const hZ), Complex.real_smul]
    ring
  have hnorm : ∀ x, ∫ ω, ‖F (ω, x)‖ ∂P = ‖layerKernel s x‖ * P.real {ω | x ≤ Z ω} := by
    intro x
    have : (fun ω => ‖F (ω, x)‖) =
        {ω | x ≤ Z ω}.indicator (fun _ => ‖layerKernel s x‖) := by
      ext ω; by_cases h : x ≤ Z ω <;> simp [F, Set.indicator, h]
    rw [this, integral_indicator_const _ (measurableSet_le measurable_const hZ), smul_eq_mul]
    ring
  have hs' : 0 < |s| := abs_pos.mpr hs
  have hmeasG : Measurable (fun x : ℝ => P.real {ω | x ≤ Z ω}) :=
    (antitone_tailProb P Z).measurable
  have hFint : Integrable F (P.prod ν) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
    · have : (fun ω => F (ω, x)) = {ω | x ≤ Z ω}.indicator (fun _ => layerKernel s x) := by
        ext ω; simp [F, Set.indicator]
      rw [this]
      exact (integrable_const _).indicator (measurableSet_le measurable_const hZ)
    · simp_rw [hnorm]
      have hm : Measurable (fun x : ℝ => ‖layerKernel s x‖ * P.real {ω | x ≤ Z ω}) :=
        ((continuous_layerKernel s).measurable.norm).mul hmeasG
      refine ((integrableOn_scaled_majorant hs').const_mul (|s| * K)).mono'
        hm.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
      have hx0 : 0 < x := hx
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) measureReal_nonneg)]
      have h1 := norm_layerKernel_le s hx0
      have h2 := hK x hx0
      calc ‖layerKernel s x‖ * P.real {ω | x ≤ Z ω}
          ≤ (|s| * min (|s| * x) 2) * (K * x ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul h1 h2 measureReal_nonneg (by positivity)
        _ = _ := by ring
  have hswap := integral_integral_swap (f := fun ω x => F (ω, x)) hFint
  refine ⟨?_, ?_⟩
  · have := hFint.integral_prod_left
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    exact hinner ω
  · simp_rw [hinner, houter] at hswap
    exact hswap

theorem expRem_neg (t z : ℝ) : expRem (-t) (-z) = expRem t z := by
  unfold expRem; congr 3 <;> simp

theorem expRem_zero (s : ℝ) : expRem s 0 = 0 := by simp [expRem]

/-- `φ(t) - 1` splits into the two layer-cake integrals (positive and negative parts). -/
theorem charFun_sub_one_eq (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : Measurable Y)
    (hint : Integrable Y P) (hmean : ∫ ω, Y ω ∂P = 0) {t : ℝ} (ht : t ≠ 0)
    (K₁ K₂ : ℝ) (hK₁ : ∀ x : ℝ, 0 < x → P.real {ω | x ≤ Y ω} ≤ K₁ * x ^ (-(3 / 2 : ℝ)))
    (hK₂ : ∀ x : ℝ, 0 < x → P.real {ω | x ≤ -Y ω} ≤ K₂ * x ^ (-(3 / 2 : ℝ))) :
    charFun (P.map Y) t - 1 =
      (∫ x in Ioi (0 : ℝ), layerKernel t x * ((P.real {ω | x ≤ Y ω} : ℝ) : ℂ)) +
      ∫ x in Ioi (0 : ℝ), layerKernel (-t) x * ((P.real {ω | x ≤ -Y ω} : ℝ) : ℂ) := by
  obtain ⟨hi1, he1⟩ := integral_expRem_eq P Y hY t ht K₁ hK₁
  obtain ⟨hi2, he2⟩ := integral_expRem_eq P (fun ω => -Y ω) hY.neg (-t) (neg_ne_zero.mpr ht) K₂ hK₂
  rw [← he1, ← he2]
  have hexp : Integrable (fun ω => Complex.exp (Complex.I * ((t * Y ω : ℝ) : ℂ))) P := by
    refine Integrable.of_bound (C := 1) ?_ ?_
    · exact (by fun_prop : Measurable fun ω => Complex.exp (Complex.I * ((t * Y ω : ℝ) : ℂ)))
        |>.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ω => by rw [Complex.norm_exp_I_mul_ofReal]
  have hY' : Integrable (fun ω => Complex.I * ((t * Y ω : ℝ) : ℂ)) P := by
    have := (hint.ofReal (𝕜 := ℂ)).const_mul (Complex.I * (t : ℂ))
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp [mul_assoc]
  have hsum : ∀ ω, (if 0 < Y ω then expRem t (Y ω) else 0) +
      (if 0 < -Y ω then expRem (-t) (-Y ω) else 0) =
      Complex.exp (Complex.I * ((t * Y ω : ℝ) : ℂ)) - 1 - Complex.I * ((t * Y ω : ℝ) : ℂ) := by
    intro ω
    rw [expRem_neg]
    rcases lt_trichotomy (Y ω) 0 with h | h | h
    · simp [not_lt.mpr h.le, show 0 < -Y ω from neg_pos.mpr h, expRem]
    · simp [h]
    · simp [h, not_lt.mpr h.le, expRem]
  rw [← integral_add hi1 hi2]
  simp_rw [hsum]
  have hexp1 : Integrable (fun ω => Complex.exp (Complex.I * ((t * Y ω : ℝ) : ℂ)) - 1) P :=
    hexp.sub (integrable_const _)
  rw [integral_sub hexp1 hY', integral_sub hexp (integrable_const _)]
  have hc : charFun (P.map Y) t = ∫ ω, Complex.exp (Complex.I * ((t * Y ω : ℝ) : ℂ)) ∂P := by
    rw [charFun_apply_real, integral_map hY.aemeasurable
      (by fun_prop : Measurable fun x : ℝ => Complex.exp (t * x * Complex.I)).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only; push_cast; ring_nf
  have hz : ∫ ω, Complex.I * ((t * Y ω : ℝ) : ℂ) ∂P = 0 := by
    have : ∫ ω, Complex.I * ((t * Y ω : ℝ) : ℂ) ∂P = Complex.I * (t : ℂ) * ∫ ω, ((Y ω : ℝ) : ℂ) ∂P := by
      rw [← integral_const_mul]; congr 1; ext ω; push_cast; ring
    rw [this, integral_complex_ofReal, hmean]; simp
  rw [hz, hc]
  simp

theorem integrableOn_mul_exp_neg {c₁ : ℝ} (hc₁ : 0 < c₁) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-(c₁ * x))) (Ioi 0) := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-(c₁ / 2) * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine (h1.const_mul (2 / c₁)).mono'
    (by fun_prop : Measurable fun x : ℝ => x * Real.exp (-(c₁ * x))).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 < x := hx
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 : c₁ * x / 2 ≤ Real.exp (c₁ * x / 2) := by linarith [Real.add_one_le_exp (c₁ * x / 2)]
  have h3 : Real.exp (-(c₁ * x)) = Real.exp (-(c₁ * x / 2)) * Real.exp (-(c₁ / 2) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h3, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc x = 2 / c₁ * (c₁ * x / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The negative-part contribution is `O(t²)`. -/
theorem neg_part_bound (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (hlow : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P.real {ω | Y ω ≤ -x} ≤ C * Real.exp (-(c₁ * x))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 < t →
      ‖∫ x in Ioi (0 : ℝ), layerKernel (-t) x * ((P.real {ω | x ≤ -Y ω} : ℝ) : ℂ)‖ ≤ D * t ^ 2 := by
  obtain ⟨C, c₁, hC, hc₁, h⟩ := hlow
  refine ⟨C * ∫ x in Ioi (0 : ℝ), x * Real.exp (-(c₁ * x)), ?_, fun t ht => ?_⟩
  · exact mul_nonneg hC.le (setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (le_of_lt hx) (Real.exp_pos _).le)
  have hg : IntegrableOn (fun x : ℝ => t ^ 2 * C * (x * Real.exp (-(c₁ * x)))) (Ioi 0) :=
    (integrableOn_mul_exp_neg hc₁).const_mul _
  have key := norm_integral_le_of_norm_le hg (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun x : ℝ => layerKernel (-t) x * ((P.real {ω | x ≤ -Y ω} : ℝ) : ℂ))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_))
  · rw [integral_const_mul] at key
    calc _ ≤ _ := key
      _ = _ := by ring
  · have hx0 : 0 < x := hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
    have h1 := norm_layerKernel_le (-t) hx0
    rw [abs_neg, abs_of_pos ht] at h1
    have h2 : P.real {ω | x ≤ -Y ω} ≤ C * Real.exp (-(c₁ * x)) := by
      have : {ω | x ≤ -Y ω} = {ω | Y ω ≤ -x} := by ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
      rw [this]; exact h x hx0.le
    have h3 : t * min (t * x) 2 ≤ t * (t * x) := mul_le_mul_of_nonneg_left (min_le_left _ _) ht.le
    calc ‖layerKernel (-t) x‖ * P.real {ω | x ≤ -Y ω}
        ≤ (t * (t * x)) * (C * Real.exp (-(c₁ * x))) :=
          mul_le_mul (h1.trans h3) h2 measureReal_nonneg (by positivity)
      _ = _ := by ring

theorem rpow_neg_half_eq {x : ℝ} (hx : 0 < x) : x ^ (-(1 / 2 : ℝ)) = x * x ^ (-(3 / 2 : ℝ)) := by
  rw [← Real.rpow_one_add' hx.le (by norm_num)]; norm_num

theorem tailA_nonneg : 0 ≤ tailA :=
  setIntegral_nonneg measurableSet_Ioi fun u hu => tailMajorant_nonneg (le_of_lt hu)

/-- Positive-part expansion: `∫ layerKernel t x G(x) dx = -κ t^{3/2} + o(t^{3/2})` quantitatively. -/
theorem pos_part_expansion (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (c : ℝ)
    (hup : (fun x : ℝ => P.real {ω | x ≤ Y ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ t : ℝ, 0 < t →
      ‖(∫ x in Ioi (0 : ℝ), layerKernel t x * ((P.real {ω | x ≤ Y ω} : ℝ) : ℂ)) +
        tailKappa c * ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ)‖ ≤ ε * t ^ (3 / 2 : ℝ) + Q * t ^ 2 := by
  obtain ⟨K, hK, hKb⟩ := upperTail_le_all P Y c hup
  set Kr : ℝ := K + |c| with hKr
  have hKr0 : 0 ≤ Kr := by positivity
  set G : ℝ → ℝ := fun x => P.real {ω | x ≤ Y ω} with hG
  set r : ℝ → ℝ := fun x => G x - c * x ^ (-(3 / 2 : ℝ)) with hr
  have hGm : Measurable G := (antitone_tailProb P Y).measurable
  have hrm : Measurable r := hGm.sub (measurable_const.mul (measurable_id.pow_const _))
  have hrb : ∀ x : ℝ, 0 < x → |r x| ≤ Kr * x ^ (-(3 / 2 : ℝ)) := by
    intro x hx
    have hxp : 0 < x ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hx _
    have h1 := hKb x hx
    have h2 : 0 ≤ G x := measureReal_nonneg
    have h3 : |c * x ^ (-(3 / 2 : ℝ))| = |c| * x ^ (-(3 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_pos hxp]
    have h4 := abs_sub (G x) (c * x ^ (-(3 / 2 : ℝ)))
    rw [abs_of_nonneg h2, h3] at h4
    simp only [hr]
    calc |G x - c * x ^ (-(3 / 2 : ℝ))| ≤ G x + |c| * x ^ (-(3 / 2 : ℝ)) := h4
      _ ≤ K * x ^ (-(3 / 2 : ℝ)) + |c| * x ^ (-(3 / 2 : ℝ)) := by linarith
      _ = _ := by rw [hKr]; ring
  set ε' : ℝ := ε / (tailA + 1) with hε'
  have hε'pos : 0 < ε' := by have := tailA_nonneg; positivity
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hup.def hε'pos)
  set M : ℝ := max M₀ 1 with hM
  have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hrM : ∀ x : ℝ, M ≤ x → |r x| ≤ ε' * x ^ (-(3 / 2 : ℝ)) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hMpos hx
    have := hM₀ x (le_trans (le_max_left _ _) hx)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _)] at this
  set B : ℝ := ∫ x in Ioi (0 : ℝ), (Ioc 0 M).indicator (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) x with hB
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    Set.indicator_nonneg (fun y (hy : y ∈ Ioc (0 : ℝ) M) => Real.rpow_nonneg (le_of_lt hy.1) _) x
  refine ⟨Kr * B, mul_nonneg hKr0 hB0, fun t ht => ?_⟩
  have hmaj := integrableOn_scaled_majorant ht
  have hLm : Measurable (layerKernel t) := (continuous_layerKernel t).measurable
  have hx32 : Measurable (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) := measurable_id.pow_const _
  -- the two pieces
  set f1 : ℝ → ℂ := fun x => layerKernel t x * ((c * x ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) with hf1
  set f2 : ℝ → ℂ := fun x => layerKernel t x * ((r x : ℝ) : ℂ) with hf2
  have hsplit : ∀ x : ℝ, layerKernel t x * ((P.real {ω | x ≤ Y ω} : ℝ) : ℂ) = f1 x + f2 x := by
    intro x
    simp only [hf1, hf2, hr, hG]
    push_cast; ring
  have hint1 : IntegrableOn f1 (Ioi 0) := by
    refine (hmaj.const_mul (t * |c|)).mono' (by fun_prop : Measurable f1).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := hx
    have h1 := norm_layerKernel_le t hx0
    rw [abs_of_pos ht] at h1
    simp only [hf1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    calc ‖layerKernel t x‖ * (|c| * x ^ (-(3 / 2 : ℝ))) ≤
        (t * min (t * x) 2) * (|c| * x ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hint2 : IntegrableOn f2 (Ioi 0) := by
    refine (hmaj.const_mul (t * Kr)).mono' (by fun_prop : Measurable f2).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := hx
    have h1 := norm_layerKernel_le t hx0
    rw [abs_of_pos ht] at h1
    simp only [hf2]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖layerKernel t x‖ * |r x| ≤ (t * min (t * x) 2) * (Kr * x ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul h1 (hrb x hx0) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hmain : ∫ x in Ioi (0 : ℝ), f1 x = -(tailKappa c * ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ)) := by
    have h1 : ∀ x ∈ Ioi (0 : ℝ), f1 x = (Complex.I * (t : ℂ) * (c : ℂ)) *
        ((Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) - 1) * ((x ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) := by
      intro x _
      simp only [hf1, layerKernel]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
      integral_scaled_tailIntegrand ht, tailKappa_eq]
    have : (t ^ (3 / 2 : ℝ) : ℝ) = t * t ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' ht.le (by norm_num)]; norm_num
    rw [this]; push_cast; ring
  have hbound : ‖∫ x in Ioi (0 : ℝ), f2 x‖ ≤ ε * t ^ (3 / 2 : ℝ) + Kr * B * t ^ 2 := by
    have hind : Integrable ((Ioc 0 M).indicator (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))) volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hMpos.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have hg : IntegrableOn (fun x : ℝ => t * ε' * (min (t * x) 2 * x ^ (-(3 / 2 : ℝ))) +
        t ^ 2 * Kr * (Ioc 0 M).indicator (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) x) (Ioi 0) :=
      (hmaj.const_mul _).add (hind.integrableOn.const_mul _)
    have key := norm_integral_le_of_norm_le hg (μ := volume.restrict (Ioi (0 : ℝ))) (f := f2)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_))
    · rw [integral_add (hmaj.const_mul _) (hind.integrableOn.const_mul _), integral_const_mul,
        integral_const_mul, integral_scaled_majorant ht] at key
      refine key.trans ?_
      have h1 : t * ε' * (t ^ (1 / 2 : ℝ) * tailA) = ε' * tailA * t ^ (3 / 2 : ℝ) := by
        have : (t ^ (3 / 2 : ℝ) : ℝ) = t * t ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_one_add' ht.le (by norm_num)]; norm_num
        rw [this]; ring
      have h2 : ε' * tailA ≤ ε := by
        rw [hε', div_mul_eq_mul_div, div_le_iff₀ (by have := tailA_nonneg; positivity)]
        nlinarith [tailA_nonneg]
      have h3 : 0 ≤ t ^ (3 / 2 : ℝ) := Real.rpow_nonneg ht.le _
      have h4 : ε' * tailA * t ^ (3 / 2 : ℝ) ≤ ε * t ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right h2 h3
      have h5 : t ^ 2 * Kr * B = Kr * B * t ^ 2 := by ring
      rw [h1, h5]
      linarith
    · have hx0 : 0 < x := hx
      have h1 := norm_layerKernel_le t hx0
      rw [abs_of_pos ht] at h1
      simp only [hf2]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hxp : 0 < x ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
      have hmin0 : 0 ≤ min (t * x) 2 := le_min (by positivity) (by norm_num)
      have hind0 : 0 ≤ t ^ 2 * Kr * (Ioc 0 M).indicator (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) x :=
        mul_nonneg (by positivity) (Set.indicator_nonneg
          (fun y (hy : y ∈ Ioc (0 : ℝ) M) => Real.rpow_nonneg (le_of_lt hy.1) _) x)
      by_cases hxM : M ≤ x
      · have := hrM x hxM
        calc ‖layerKernel t x‖ * |r x| ≤ (t * min (t * x) 2) * (ε' * x ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul h1 this (abs_nonneg _) (by positivity)
          _ = t * ε' * (min (t * x) 2 * x ^ (-(3 / 2 : ℝ))) := by ring
          _ ≤ _ := le_add_of_nonneg_right hind0
      · push Not at hxM
        have hxm : x ∈ Ioc 0 M := ⟨hx0, hxM.le⟩
        rw [Set.indicator_of_mem hxm]
        have h3 : t * min (t * x) 2 ≤ t * (t * x) := mul_le_mul_of_nonneg_left (min_le_left _ _) ht.le
        have h6 : 0 ≤ t * ε' * (min (t * x) 2 * x ^ (-(3 / 2 : ℝ))) := by positivity
        calc ‖layerKernel t x‖ * |r x| ≤ (t * (t * x)) * (Kr * x ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul (h1.trans h3) (hrb x hx0) (abs_nonneg _) (by positivity)
          _ = t ^ 2 * Kr * x ^ (-(1 / 2 : ℝ)) := by rw [rpow_neg_half_eq hx0]; ring
          _ ≤ _ := le_add_of_nonneg_left h6
  have hrewrite : (∫ x in Ioi (0 : ℝ), layerKernel t x * ((P.real {ω | x ≤ Y ω} : ℝ) : ℂ)) +
      tailKappa c * ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) = ∫ x in Ioi (0 : ℝ), f2 x := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => hsplit x), integral_add hint1 hint2,
      hmain]
    ring
  rw [hrewrite]; exact hbound

/-- Quantitative expansion for `t > 0`. -/
theorem charFun_expansion_pos (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (hY : Measurable Y) (hint : Integrable Y P) (hmean : ∫ ω, Y ω ∂P = 0) (c : ℝ)
    (hup : (fun x : ℝ => P.real {ω | x ≤ Y ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P.real {ω | Y ω ≤ -x} ≤ C * Real.exp (-(c₁ * x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ t : ℝ, 0 < t →
      ‖charFun (P.map Y) t - (1 - tailKappa c * ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ))‖ ≤
        ε * t ^ (3 / 2 : ℝ) + Q * t ^ 2 := by
  obtain ⟨K₁, hK₁, hK₁b⟩ := upperTail_le_all P Y c hup
  obtain ⟨K₂, hK₂, hK₂b⟩ := lowerTail_le_all P Y hlow
  have hset : ∀ x : ℝ, {ω | x ≤ -Y ω} = {ω | Y ω ≤ -x} := by
    intro x; ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hK₂b' : ∀ x : ℝ, 0 < x → P.real {ω | x ≤ -Y ω} ≤ K₂ * x ^ (-(3 / 2 : ℝ)) := by
    intro x hx; rw [hset]; exact hK₂b x hx
  obtain ⟨D, hD, hDb⟩ := neg_part_bound P Y hlow
  obtain ⟨Q, hQ, hQb⟩ := pos_part_expansion P Y c hup hε
  refine ⟨Q + D, add_nonneg hQ hD, fun t ht => ?_⟩
  have h := charFun_sub_one_eq P Y hY hint hmean ht.ne' K₁ K₂ hK₁b hK₂b'
  have heq : charFun (P.map Y) t - (1 - tailKappa c * ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ)) =
      ((∫ x in Ioi (0 : ℝ), layerKernel t x * ((P.real {ω | x ≤ Y ω} : ℝ) : ℂ)) +
        tailKappa c * ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ)) +
      ∫ x in Ioi (0 : ℝ), layerKernel (-t) x * ((P.real {ω | x ≤ -Y ω} : ℝ) : ℂ) := by
    linear_combination h
  rw [heq]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (ε * t ^ (3 / 2 : ℝ) + Q * t ^ 2) + D * t ^ 2 := add_le_add (hQb t ht) (hDb t ht)
    _ = _ := by ring

theorem charFun_expansion_key (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (hY : Measurable Y) (hint : Integrable Y P) (hmean : ∫ ω, Y ω ∂P = 0) (c : ℝ)
    (hup : (fun x : ℝ => P.real {ω | x ≤ Y ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P.real {ω | Y ω ≤ -x} ≤ C * Real.exp (-(c₁ * x)))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ‖charFun (P.map Y) t - (1 - tailKappa c * ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ))‖ ≤
        ε₀ * t ^ (3 / 2 : ℝ) := by
  obtain ⟨Q, hQ, hQb⟩ := charFun_expansion_pos P Y hY hint hmean c hup hlow (half_pos hε₀)
  set η : ℝ := ε₀ / (2 * (Q + 1)) with hη
  have hηpos : 0 < η := by positivity
  refine ⟨η ^ 2, by positivity, fun t ht htδ => ?_⟩
  refine (hQb t ht).trans ?_
  have h1 : t ^ (1 / 2 : ℝ) ≤ η := by
    have : t ^ (1 / 2 : ℝ) ≤ (η ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow ht.le htδ.le (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hηpos.le, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
      Real.rpow_one] at this
  have h2 : t ^ (3 / 2 : ℝ) = t * t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_one_add' ht.le (by norm_num)]; norm_num
  have h3 : Q * t ^ 2 ≤ ε₀ / 2 * t ^ (3 / 2 : ℝ) := by
    have : Q * t ^ 2 = (t ^ (3 / 2 : ℝ)) * (Q * t ^ (1 / 2 : ℝ)) := by
      have hs : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
        rw [← Real.rpow_add ht]; norm_num
      rw [h2]
      have e : t * t ^ (1 / 2 : ℝ) * (Q * t ^ (1 / 2 : ℝ)) =
          Q * t * (t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) := by ring
      rw [e, hs]; ring
    have h4 : Q * t ^ (1 / 2 : ℝ) ≤ ε₀ / 2 :=
      calc Q * t ^ (1 / 2 : ℝ) ≤ Q * η := mul_le_mul_of_nonneg_left h1 hQ
        _ ≤ (Q + 1) * η := by nlinarith
        _ = ε₀ / 2 := by rw [hη]; field_simp
    rw [this, mul_comm (ε₀ / 2)]
    exact mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg ht.le _)
  linarith

/-- **Tail-to-characteristic-function lemma** (Abelian direction): a centred `Y` with upper tail
`P[Y ≥ x] = c x^{-3/2} + o(x^{-3/2})` and an exponential lower tail has
`E e^{itY} = 1 - κ_± |t|^{3/2} + o(|t|^{3/2})` with `κ_+ = tailKappa c`, `κ_- = conj κ_+`. -/
theorem charFun_expansion_of_tails (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (hY : Measurable Y) (hint : Integrable Y P) (hmean : ∫ ω, Y ω ∂P = 0) (c : ℝ) (hc : 0 < c)
    (hup : (fun x : ℝ => P.real {ω | x ≤ Y ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P.real {ω | Y ω ≤ -x} ≤ C * Real.exp (-(c₁ * x))) :
    (fun t : ℝ => charFun (P.map Y) t -
        (1 - (if 0 ≤ t then tailKappa c else star (tailKappa c)) * ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)))
      =o[𝓝 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ) := by
  have _ := hc
  rw [isLittleO_iff]
  intro ε₀ hε₀
  obtain ⟨δ, hδ, hb⟩ := charFun_expansion_key P Y hY hint hmean c hup hlow hε₀
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun t htd => ?_⟩
  rw [Real.dist_eq, sub_zero] at htd
  rcases lt_trichotomy t 0 with h | h | h
  · -- negative `t`: conjugate
    have hs : 0 < -t := neg_pos.mpr h
    have := hb (-t) hs (by rw [abs_of_neg h] at htd; exact htd)
    have e : charFun (P.map Y) t - (1 - (if 0 ≤ t then tailKappa c else star (tailKappa c)) *
        ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)) =
        star (charFun (P.map Y) (-t) - (1 - tailKappa c * (((-t) ^ (3 / 2 : ℝ) : ℝ) : ℂ))) := by
      have h1 : charFun (P.map Y) t = star (charFun (P.map Y) (-t)) := by
        rw [show t = -(-t) by ring, charFun_neg]; simp
      rw [if_neg (not_le.mpr h), abs_of_neg h, h1]
      simp [star_sub, star_mul', Complex.star_def]
    rw [e, norm_star, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _), abs_of_neg h]
    exact this
  · subst h
    simp
  · have := hb t h (by rwa [abs_of_pos h] at htd)
    rw [if_pos h.le, abs_of_pos h, Real.norm_of_nonneg (Real.rpow_nonneg h.le _)]
    exact this

end

end

end DirectedUST.Infrastructure.HeavyTail
