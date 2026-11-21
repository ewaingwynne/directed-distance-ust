module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.Basic
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.LocalEval
public import DirectedUST.Frozen.Probability.IsStrictStableUpwardLevyLaw
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Heavy-tailed FCLT: Lévy fields from the partition characteristic function (packet F6b)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F6b; AUTO-14).  From `StablePartitionChar κ μ` and `0 < κ.im`:

* `integral_exp_single_increment`: the characteristic function of one increment;
* `charFun_map_incr`: the increment `x(s+h) - x(s)` has characteristic function `exp(-h ψ_κ)`;
* `levy_of_stablePartitionChar`: independence of the increments over every monotone partition,
  stationarity, strict `3/2`-stability, and non-degeneracy, i.e. the fields `indepIncr`,
  `stationaryIncr`, `strictlyStable`, `nondegenerate` of the frozen `IsStrictStableUpwardLevyLaw`.
-/

open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

/-- `ψ_κ(0) = 0`. -/
theorem psiKappa_zero (κ : ℂ) : psiKappa κ 0 = 0 := by
  simp [psiKappa]

/-- Homogeneity of the Lévy exponent: `ψ_κ(l u) = l^{3/2} ψ_κ(u)` for `l > 0`. -/
theorem psiKappa_const_mul (κ : ℂ) {l : ℝ} (hl : 0 < l) (u : ℝ) :
    psiKappa κ (l * u) = ((l ^ (3 / 2 : ℝ) : ℝ) : ℂ) * psiKappa κ u := by
  unfold psiKappa
  have hsign : (0 ≤ l * u) ↔ (0 ≤ u) := by
    constructor
    · intro h; exact nonneg_of_mul_nonneg_right h hl
    · intro h; exact mul_nonneg hl.le h
  rw [abs_mul, abs_of_pos hl, Real.mul_rpow hl.le (abs_nonneg u)]
  simp only [hsign]
  push_cast
  ring

/-- The value at time `0` of a zero-at-zero path. -/
theorem evalAt_zero_eq (x : CadlagLocalZero) : DirectedUST.evalAt 0 x = 0 := by
  simpa [DirectedUST.evalAt] using x.2

variable (κ : ℂ) (μ : Measure CadlagLocalZero)

/-- The characteristic function of a single increment of the partition. -/
theorem integral_exp_single_increment (h : StablePartitionChar κ μ) {n : ℕ}
    (t : Fin (n + 1) → ℝ) (ht0 : 0 ≤ t 0) (hmono : Monotone t) (j : Fin n) (a : ℝ) :
    ∫ x, Complex.exp (Complex.I * ((a * (DirectedUST.evalAt (t j.succ) x -
        DirectedUST.evalAt (t j.castSucc) x) : ℝ) : ℂ)) ∂μ =
      Complex.exp (-(((t j.succ - t j.castSucc : ℝ) : ℂ) * psiKappa κ a)) := by
  have h1 := h n t ht0 hmono (Pi.single j a)
  have hsum : ∀ x : CadlagLocalZero, (∑ i : Fin n, (Pi.single j a : Fin n → ℝ) i *
      (DirectedUST.evalAt (t i.succ) x - DirectedUST.evalAt (t i.castSucc) x)) =
      a * (DirectedUST.evalAt (t j.succ) x - DirectedUST.evalAt (t j.castSucc) x) := by
    intro x
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · simp
  simp only [hsum] at h1
  rw [h1, Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij, psiKappa_zero]
  · simp

/-- The characteristic function of the increment `x(s+h) - x(s)` is `exp(-h ψ_κ)`. -/
theorem charFun_map_incr (h : StablePartitionChar κ μ) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (a : ℝ) :
    charFun (μ.map (fun x => DirectedUST.evalAt (s + r) x - DirectedUST.evalAt s x)) a =
      Complex.exp (-((r : ℂ) * psiKappa κ a)) := by
  have hm : Measurable (fun x : CadlagLocalZero =>
      DirectedUST.evalAt (s + r) x - DirectedUST.evalAt s x) :=
    (measurable_evalAt _).sub (measurable_evalAt _)
  have hmono : Monotone (![s, s + r] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith
  have h1 := integral_exp_single_increment κ μ h (n := 1) ![s, s + r] hs hmono 0 a
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1
  rw [show s + r - s = r by ring] at h1
  rw [← h1]
  congr 1
  funext x
  congr 1
  push_cast
  ring

/-- The characteristic function of the value at a time `t ≥ 0`. -/
theorem charFun_map_evalAt (h : StablePartitionChar κ μ) {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    charFun (μ.map (DirectedUST.evalAt t)) a = Complex.exp (-((t : ℂ) * psiKappa κ a)) := by
  have := charFun_map_incr κ μ h (le_refl (0 : ℝ)) ht a
  simp only [zero_add] at this
  rw [← this]
  congr 2
  funext x
  rw [evalAt_zero_eq, sub_zero]

/-- Scaling inside the characteristic function. -/
theorem charFun_map_const_mul (f : CadlagLocalZero → ℝ) (hf : Measurable f) (c a : ℝ) :
    charFun (μ.map (fun x => c * f x)) a = charFun (μ.map f) (c * a) := by
  rw [charFun_apply_real, charFun_apply_real,
    integral_map (hf.const_mul c).aemeasurable (by fun_prop),
    integral_map hf.aemeasurable (by fun_prop)]
  congr 1
  funext x
  congr 1
  push_cast
  ring

/-- Lévy properties from the partition characteristic function.  The conclusion is exactly the
fields `indepIncr`, `stationaryIncr`, `strictlyStable`, `nondegenerate` of
`DirectedUST.IsStrictStableUpwardLevyLaw (3 / 2) μ` (the fields `isProb`, `meanZero`, `upwardJumps`
are left to later packets). -/
theorem levy_of_stablePartitionChar [IsProbabilityMeasure μ] (hκ : 0 < κ.im) (h : StablePartitionChar κ μ) :
    (∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t →
      iIndepFun (fun (j : Fin n) (x : CadlagLocalZero) =>
        DirectedUST.evalAt (t j.succ) x - DirectedUST.evalAt (t j.castSucc) x) μ) ∧
    (∀ s r : ℝ, 0 ≤ s → 0 ≤ r →
      μ.map (fun x => DirectedUST.evalAt (s + r) x - DirectedUST.evalAt s x) =
        μ.map (DirectedUST.evalAt r)) ∧
    (∀ t : ℝ, 0 < t →
      μ.map (DirectedUST.evalAt t) =
        μ.map (fun x => t ^ (1 / (3 / 2 : ℝ)) * DirectedUST.evalAt 1 x)) ∧
    μ {x | DirectedUST.evalAt 1 x ≠ 0} ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n t ht0 hmono
    have hmeas : ∀ j : Fin n, Measurable (fun x : CadlagLocalZero =>
        DirectedUST.evalAt (t j.succ) x - DirectedUST.evalAt (t j.castSucc) x) :=
      fun j => (measurable_evalAt _).sub (measurable_evalAt _)
    rw [iIndepFun_iff_charFunDual_pi (fun j => (hmeas j).aemeasurable)]
    intro L
    set c : Fin n → ℝ := fun j => L (Pi.single j 1) with hc
    have hL : ∀ y : Fin n → ℝ, L y = ∑ j, y j * c j := by
      intro y
      have := (L : (Fin n → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ y
      simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
      rw [this]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      funext k
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    have hL1 : ∀ (j : Fin n) (r : ℝ),
        (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) j)) r = r * c j := by
      intro j r
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
      rw [hL]
      rw [Finset.sum_eq_single j]
      · simp [hc]
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · simp
    have hmap : Measurable (fun (x : CadlagLocalZero) (j : Fin n) =>
        DirectedUST.evalAt (t j.succ) x - DirectedUST.evalAt (t j.castSucc) x) :=
      measurable_pi_iff.mpr hmeas
    rw [charFunDual_apply, integral_map hmap.aemeasurable (by fun_prop)]
    simp_rw [hL]
    have hrhs : ∀ j : Fin n, charFunDual (μ.map (fun x =>
        DirectedUST.evalAt (t j.succ) x - DirectedUST.evalAt (t j.castSucc) x))
        (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) j)) =
        Complex.exp (-(((t j.succ - t j.castSucc : ℝ) : ℂ) * psiKappa κ (c j))) := by
      intro j
      rw [charFunDual_apply, integral_map (hmeas j).aemeasurable (by fun_prop)]
      simp_rw [hL1]
      rw [← integral_exp_single_increment κ μ h t ht0 hmono j (c j)]
      congr 1
      funext x
      congr 1
      push_cast
      ring
    simp_rw [hrhs]
    rw [← h n t ht0 hmono c]
    congr 1
    funext x
    congr 1
    push_cast
    simp only [mul_comm]
  · intro s r hs hr
    have hm1 : Measurable (fun x : CadlagLocalZero =>
        DirectedUST.evalAt (s + r) x - DirectedUST.evalAt s x) :=
      (measurable_evalAt _).sub (measurable_evalAt _)
    apply Measure.ext_of_charFun
    funext a
    rw [charFun_map_incr κ μ h hs hr, charFun_map_evalAt κ μ h hr]
  · intro t ht
    have hm1 : Measurable (fun x : CadlagLocalZero => t ^ (1 / (3 / 2 : ℝ)) *
        DirectedUST.evalAt 1 x) := (measurable_evalAt 1).const_mul _
    apply Measure.ext_of_charFun
    funext a
    rw [charFun_map_const_mul μ _ (measurable_evalAt 1), charFun_map_evalAt κ μ h ht.le,
      charFun_map_evalAt κ μ h zero_le_one]
    have hpos : 0 < t ^ (1 / (3 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
    rw [psiKappa_const_mul κ hpos]
    have : (t ^ (1 / (3 / 2 : ℝ))) ^ (3 / 2 : ℝ) = t := by
      rw [← Real.rpow_mul ht.le]; norm_num
    rw [this]
    simp
  · intro hzero
    set a : ℝ := (Real.pi / κ.im) ^ (2 / 3 : ℝ) with ha
    have hpi : 0 < Real.pi / κ.im := div_pos Real.pi_pos hκ
    have ha0 : 0 < a := Real.rpow_pos_of_pos hpi _
    have ha32 : a ^ (3 / 2 : ℝ) = Real.pi / κ.im := by
      rw [ha, ← Real.rpow_mul hpi.le]; norm_num
    have hae : ∀ᵐ x ∂μ, DirectedUST.evalAt 1 x = 0 := by
      have := (ae_iff.mpr hzero)
      filter_upwards [this] with x hx
      exact hx
    have h1 := charFun_map_evalAt κ μ h zero_le_one a
    rw [charFun_apply_real, integral_map (measurable_evalAt 1).aemeasurable (by fun_prop)] at h1
    have h2 : ∫ x, Complex.exp (↑a * ↑(DirectedUST.evalAt 1 x) * Complex.I) ∂μ = 1 := by
      rw [integral_congr_ae (g := fun _ => (1 : ℂ))]
      · simp
      · filter_upwards [hae] with x hx
        simp [hx]
    rw [h2] at h1
    have hpsi : psiKappa κ a = κ * ((Real.pi / κ.im : ℝ) : ℂ) := by
      simp only [psiKappa, ha0.le, ite_true, abs_of_pos ha0, ha32]
    rw [hpsi] at h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1.symm
    have him := congrArg Complex.im hk
    simp at him
    have hne : κ.im ≠ 0 := hκ.ne'
    field_simp at him
    have : (2 * (k : ℝ) + 1) = 0 := by nlinarith [Real.pi_pos]
    have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast this
    omega

end

end

end DirectedUST.Infrastructure.HeavyTail
