module

public import DirectedUST.Internal.Thm18.Expansion

/-!
# Thm 1.8, analytic core, part 3: Lemma 5.4, `r₃ > 0`, branch selection

From the quadratic equations `F² + (R - 2) F + 1 = 0`, `G² - (R + 2) G + 1 = 0` (`GenFun`) and the
Taylor expansion of `R` (`Expansion`) we prove, for `AnalyticData f g`:

* Lemma 5.4 (`lemma_5_4`): `r₁ = r₂ = 0` and both means vanish;
* `six_r₃`, `r₃_pos`: `6 r₃ = Σ_{y ≤ -1} g(y) (y - y³)` (the S4 corollary) and `r₃ > 0` from `g_deep`;
* branch selection (S4-P2, `branch_expansion`): `|F| ≤ 1` forces `Re F ≤ 1` and hence the root with
  `Re w_F < 0`; `F_expansion`, `G_expansion` give `F = 1 + w^± |t|^{3/2} + o(|t|^{3/2})` and
  `G = 1 + (conj w)^± |t|^{3/2} + o(|t|^{3/2})` with `w_F² = -i r₃` (`wF_sq`) and `w_G = conj w_F`;
* the expansion of the negative part `G⁻` to order `O(s²)` (`negGen_expansion`), its negative first
  moment (`mom_low_one_neg`), `high_mean` (the first moment of the positive part), and
  `genFun_neg` (`p̂(-t) = conj p̂(t)`), for the Tauberian step AN2.
-/

@[expose] public section

open scoped ComplexConjugate Topology
open Filter Asymptotics

namespace DirectedUST.Internal

variable {f g : ℤ → ℝ}

theorem tendsto_ofReal_nhdsNE : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
  have : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 ((0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.tendsto 0
  simpa using this.mono_left nhdsWithin_le_nhds

theorem eventually_ne_zero_nhdsNE : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin

/-- a remainder bounded by `C |t|^(n+1)` is `o(t^n)`, in quotient form. -/
theorem tendsto_div_of_bound (e : ℝ → ℂ) (C : ℝ) (n : ℕ)
    (hb : ∀ t : ℝ, ‖e t‖ ≤ C * |t| ^ (n + 1)) :
    Tendsto (fun t : ℝ => e t / (t : ℂ) ^ n) (𝓝[≠] 0) (𝓝 0) := by
  have ha : Tendsto (fun t : ℝ => C * |t|) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun t : ℝ => C * |t| := by fun_prop
    simpa using this.tendsto 0
  refine squeeze_zero_norm' ?_ ha
  filter_upwards [eventually_ne_zero_nhdsNE] with t ht
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by positivity)]
  calc ‖e t‖ ≤ C * |t| ^ (n + 1) := hb t
    _ = C * |t| * |t| ^ n := by ring

/-- first-order data of a pmf with finite mean: `(p̂(t) - 1)/t → i m`, `p̂(t) → 1`. -/
theorem genFun_div_tendsto {p : ℤ → ℝ} (hp : HasSum p 1)
    (hm : Summable fun y : ℤ => |(y : ℝ)| * |p y|) :
    Tendsto (fun t : ℝ => (genFun p t - 1) / (t : ℂ)) (𝓝[≠] 0)
      (𝓝 (Complex.I * (mom p 1 : ℂ))) := by
  have h := genFun_first_order hp hm
  have h2 : Tendsto (fun t : ℝ => (genFun p t - 1 - (mom p 1 : ℂ) * ((t : ℂ) * Complex.I)) / (t : ℂ)
      + Complex.I * (mom p 1 : ℂ)) (𝓝[≠] 0) (𝓝 (0 + Complex.I * (mom p 1 : ℂ))) := h.add_const _
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_zero_nhdsNE] with t ht
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp
  ring

theorem genFun_tendsto_one {p : ℤ → ℝ} (hp : HasSum p 1)
    (hm : Summable fun y : ℤ => |(y : ℝ)| * |p y|) :
    Tendsto (fun t : ℝ => genFun p t) (𝓝[≠] 0) (𝓝 1) := by
  have h := (genFun_div_tendsto hp hm).mul tendsto_ofReal_nhdsNE
  rw [mul_zero] at h
  have h2 := h.add_const (1 : ℂ)
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_zero_nhdsNE] with t ht
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp; ring


/-! ### Lemma 5.4 -/

theorem F_sq (h : AnalyticData f g) (t : ℝ) :
    (genFun f t - 1) ^ 2 = -(Rgen f g t) * genFun f t := by
  linear_combination F_eq h t

theorem G_sq (h : AnalyticData f g) (t : ℝ) :
    (genFun g t - 1) ^ 2 = Rgen f g t * genFun g t := by
  linear_combination G_eq h t

/-- the remainder of the Taylor expansion of `R` -/
noncomputable def Rrem (f g : ℤ → ℝ) (t : ℝ) : ℂ :=
  Rgen f g t - (Complex.I * (r₁ f g : ℂ) * t + (r₂ f g : ℂ) * t ^ 2 + Complex.I * (r₃ f g : ℂ) * t ^ 3)

theorem Rrem_tendsto (h : AnalyticData f g) :
    Tendsto (fun t : ℝ => Rrem f g t / (t : ℂ) ^ 3) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := Rgen_taylor h
  exact tendsto_div_of_bound _ C 3 hC

theorem R_div_tendsto (h : AnalyticData f g) :
    Tendsto (fun t : ℝ => Rgen f g t / (t : ℂ)) (𝓝[≠] 0) (𝓝 (Complex.I * (r₁ f g : ℂ))) := by
  have h1 : Tendsto (fun t : ℝ => Complex.I * (r₁ f g : ℂ) + (r₂ f g : ℂ) * t
      + Complex.I * (r₃ f g : ℂ) * (t : ℂ) ^ 2 + Rrem f g t / (t : ℂ) ^ 3 * (t : ℂ) ^ 2) (𝓝[≠] 0)
      (𝓝 (Complex.I * (r₁ f g : ℂ) + (r₂ f g : ℂ) * 0 + Complex.I * (r₃ f g : ℂ) * 0 ^ 2
        + 0 * 0 ^ 2)) := by
    have ht := tendsto_ofReal_nhdsNE
    exact (((tendsto_const_nhds.add (tendsto_const_nhds.mul ht)).add
      (tendsto_const_nhds.mul (ht.pow 2))).add ((Rrem_tendsto h).mul (ht.pow 2)))
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ne_zero_nhdsNE] with t ht
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  unfold Rrem
  field_simp
  ring

theorem R_div_sq_tendsto (h : AnalyticData f g) (h1 : r₁ f g = 0) :
    Tendsto (fun t : ℝ => Rgen f g t / (t : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 (r₂ f g : ℂ)) := by
  have hh : Tendsto (fun t : ℝ => (r₂ f g : ℂ) + Complex.I * (r₃ f g : ℂ) * (t : ℂ)
      + Rrem f g t / (t : ℂ) ^ 3 * (t : ℂ)) (𝓝[≠] 0)
      (𝓝 ((r₂ f g : ℂ) + Complex.I * (r₃ f g : ℂ) * 0 + 0 * 0)) := by
    have ht := tendsto_ofReal_nhdsNE
    exact ((tendsto_const_nhds.add (tendsto_const_nhds.mul ht)).add ((Rrem_tendsto h).mul ht))
  simp only [mul_zero, add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ne_zero_nhdsNE] with t ht
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  unfold Rrem
  rw [h1]
  field_simp
  push_cast
  ring


theorem f_mean_abs (h : AnalyticData f g) : Summable fun y : ℤ => |(y : ℝ)| * |f y| := by
  refine h.f_mean.congr fun y => ?_
  rw [abs_of_nonneg (h.f_nonneg y)]

theorem g_mean_abs (h : AnalyticData f g) : Summable fun y : ℤ => |(y : ℝ)| * |g y| := by
  refine h.g_mean.congr fun y => ?_
  rw [abs_of_nonneg (h.g_nonneg y)]

theorem r₁_eq_zero (h : AnalyticData f g) : r₁ f g = 0 := by
  have hq := R_div_tendsto h
  have hF1 := genFun_tendsto_one h.f_sum (f_mean_abs h)
  have hFd := genFun_div_tendsto h.f_sum (f_mean_abs h)
  have lim1 := hq.mul hF1
  have lim2 := (hFd.neg).mul (hF1.sub_const 1)
  have heq : ∀ᶠ t : ℝ in 𝓝[≠] 0, Rgen f g t / (t : ℂ) * genFun f t
      = -((genFun f t - 1) / (t : ℂ)) * (genFun f t - 1) := by
    filter_upwards [eventually_ne_zero_nhdsNE] with t ht
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have := F_sq h t
    field_simp
    linear_combination this
  have := tendsto_nhds_unique (lim1.congr' heq) lim2
  simp at this
  exact_mod_cast this

theorem mom_f_sq_eq (h : AnalyticData f g) (h1 : r₁ f g = 0) :
    r₂ f g = (mom f 1) ^ 2 := by
  have hq := R_div_sq_tendsto h h1
  have hF1 := genFun_tendsto_one h.f_sum (f_mean_abs h)
  have hFd := genFun_div_tendsto h.f_sum (f_mean_abs h)
  have lim1 := hq.mul hF1
  have lim2 := (hFd.pow 2).neg
  have heq : ∀ᶠ t : ℝ in 𝓝[≠] 0, Rgen f g t / (t : ℂ) ^ 2 * genFun f t
      = -(((genFun f t - 1) / (t : ℂ)) ^ 2) := by
    filter_upwards [eventually_ne_zero_nhdsNE] with t ht
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have := F_sq h t
    field_simp
    linear_combination this
  have := tendsto_nhds_unique (lim1.congr' heq) lim2
  have e : (r₂ f g : ℂ) = ((mom f 1 ^ 2 : ℝ) : ℂ) := by
    simp only [mul_one] at this
    rw [this]; push_cast; rw [mul_pow, Complex.I_sq]; ring
  exact_mod_cast e

theorem mom_g_sq_eq (h : AnalyticData f g) (h1 : r₁ f g = 0) :
    r₂ f g = -(mom g 1) ^ 2 := by
  have hq := R_div_sq_tendsto h h1
  have hG1 := genFun_tendsto_one h.g_sum (g_mean_abs h)
  have hGd := genFun_div_tendsto h.g_sum (g_mean_abs h)
  have lim1 := hq.mul hG1
  have lim2 := hGd.pow 2
  have heq : ∀ᶠ t : ℝ in 𝓝[≠] 0, Rgen f g t / (t : ℂ) ^ 2 * genFun g t
      = ((genFun g t - 1) / (t : ℂ)) ^ 2 := by
    filter_upwards [eventually_ne_zero_nhdsNE] with t ht
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have := G_sq h t
    field_simp
    linear_combination -this
  have := tendsto_nhds_unique (lim1.congr' heq) lim2
  have e : (r₂ f g : ℂ) = ((-(mom g 1) ^ 2 : ℝ) : ℂ) := by
    simp only [mul_one] at this
    rw [this]; push_cast; rw [mul_pow, Complex.I_sq]; ring
  exact_mod_cast e

/-- Lemma 5.4: `r₁ = r₂ = 0` and both means vanish. -/
theorem lemma_5_4 (h : AnalyticData f g) :
    r₁ f g = 0 ∧ r₂ f g = 0 ∧ ∑' x : ℤ, (x : ℝ) * f x = 0 ∧ ∑' y : ℤ, (y : ℝ) * g y = 0 := by
  have h1 := r₁_eq_zero h
  have hF := mom_f_sq_eq h h1
  have hG := mom_g_sq_eq h h1
  have hf0 : mom f 1 = 0 := by nlinarith [sq_nonneg (mom f 1), sq_nonneg (mom g 1)]
  have hg0 : mom g 1 = 0 := by nlinarith [sq_nonneg (mom f 1), sq_nonneg (mom g 1)]
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [hF, hf0]; ring
  · simpa [mom] using hf0
  · simpa [mom] using hg0


/-! ### `r₃ > 0` -/

theorem six_r₃ (h : AnalyticData f g) :
    6 * r₃ f g = ∑' y : ℤ, ((y : ℝ) - (y : ℝ) ^ 3) * lowPart g y := by
  have h1 := r₁_eq_zero h
  have hs := summable_lowPart h.g_sum.summable
  have hm1 := summable_mom hs (summable_low_moment h 3) (k := 1) (by norm_num)
  have hm3 := summable_mom hs (summable_low_moment h 3) (k := 3) (le_refl 3)
  have : ∑' y : ℤ, ((y : ℝ) - (y : ℝ) ^ 3) * lowPart g y = mom (lowPart g) 1 - mom (lowPart g) 3 := by
    unfold mom
    rw [← hm1.tsum_sub hm3]
    exact tsum_congr fun y => by ring
  rw [this]
  unfold r₁ at h1
  unfold r₃
  linarith

theorem r₃_pos (h : AnalyticData f g) : 0 < r₃ f g := by
  have hs := summable_lowPart h.g_sum.summable
  have hm1 := summable_mom hs (summable_low_moment h 3) (k := 1) (by norm_num)
  have hm3 := summable_mom hs (summable_low_moment h 3) (k := 3) (le_refl 3)
  have hsum : Summable fun y : ℤ => ((y : ℝ) - (y : ℝ) ^ 3) * lowPart g y := by
    refine (hm1.sub hm3).congr fun y => ?_
    simp only [pow_one]; ring
  have hnn : ∀ y : ℤ, 0 ≤ ((y : ℝ) - (y : ℝ) ^ 3) * lowPart g y := by
    intro y
    unfold lowPart
    split_ifs with hy
    · have hy' : (y : ℝ) ≤ -1 := by exact_mod_cast hy
      have : 0 ≤ (y : ℝ) - (y : ℝ) ^ 3 := by nlinarith [sq_nonneg (y : ℝ)]
      exact mul_nonneg this (h.g_nonneg y)
    · simp
  obtain ⟨y₀, hy₀, hg₀⟩ := h.g_deep
  have hpos : 0 < ((y₀ : ℝ) - (y₀ : ℝ) ^ 3) * lowPart g y₀ := by
    have hy' : (y₀ : ℝ) ≤ -2 := by exact_mod_cast hy₀
    have h1 : 0 < (y₀ : ℝ) - (y₀ : ℝ) ^ 3 := by nlinarith [sq_nonneg (y₀ : ℝ)]
    have h2 : lowPart g y₀ = g y₀ := by
      have : y₀ ≤ -1 := by omega
      simp [lowPart, this]
    rw [h2]; exact mul_pos h1 hg₀
  have := hsum.tsum_pos hnn y₀ hpos
  have h6 := six_r₃ h
  linarith


/-! ### Branch selection -/

/-- the two roots of `q² = v²` with `Re v = -κ < 0` are separated by `Re q ≤ 0`. -/
theorem branch_lemma {l : Filter ℝ} (q v : ℝ → ℂ) (κ : ℝ) (hκ : 0 < κ)
    (hv : ∀ t, (v t).re = -κ) (hq : ∀ t, (q t).re ≤ 0)
    (hlim : Tendsto (fun t => q t ^ 2 - v t ^ 2) l (𝓝 0)) :
    Tendsto (fun t => q t - v t) l (𝓝 0) := by
  have h1 : Tendsto (fun t => ‖q t ^ 2 - v t ^ 2‖ / κ) l (𝓝 0) := by
    simpa using hlim.norm.div_const κ
  refine squeeze_zero_norm' (Filter.Eventually.of_forall fun t => ?_) h1
  have hre : κ ≤ ‖q t + v t‖ := by
    have : -(q t + v t).re ≤ ‖q t + v t‖ := by
      have := Complex.abs_re_le_norm (q t + v t)
      exact (neg_le_abs _).trans this
    rw [Complex.add_re, hv t] at this
    linarith [hq t]
  rw [le_div_iff₀ hκ]
  calc ‖q t - v t‖ * κ ≤ ‖q t - v t‖ * ‖q t + v t‖ :=
        mul_le_mul_of_nonneg_left hre (norm_nonneg _)
    _ = ‖q t ^ 2 - v t ^ 2‖ := by rw [← norm_mul]; congr 1; ring

theorem uu_sq (t : ℝ) : (|t| ^ (3 / 2 : ℝ)) ^ 2 = |t| ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
  norm_num

theorem uu_pos {t : ℝ} (ht : t ≠ 0) : 0 < |t| ^ (3 / 2 : ℝ) :=
  Real.rpow_pos_of_pos (abs_pos.2 ht) _

/-- abstract branch selection: if `a² = ε R (1 + a)`, `R = i r t³ + e`, `e = o(t³)`, `a → 0`,
`Re a ≤ 0` and `v² |t|³ = ε i r t³` with `Re v = -κ < 0`, then `a = v |t|^{3/2} + o(|t|^{3/2})`. -/
theorem branch_expansion (a R e v : ℝ → ℂ) (ε : ℂ) (r κ : ℝ) (hκ : 0 < κ) (hε : ‖ε‖ = 1)
    (hv : ∀ t, (v t).re = -κ)
    (hvv : ∀ t : ℝ, t ≠ 0 → v t ^ 2 * (|t| ^ 3 : ℝ) = ε * Complex.I * r * (t : ℂ) ^ 3)
    (ha : Tendsto a (𝓝[≠] 0) (𝓝 0)) (hre : ∀ t, (a t).re ≤ 0)
    (heq : ∀ t, a t ^ 2 = ε * R t * (1 + a t))
    (hR : ∀ t : ℝ, R t = Complex.I * r * (t : ℂ) ^ 3 + e t)
    (he : Tendsto (fun t : ℝ => e t / (t : ℂ) ^ 3) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ => (a t - v t * ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)) / ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 0) := by
  set u : ℝ → ℝ := fun t => |t| ^ (3 / 2 : ℝ) with hu
  have hq : ∀ t, ((a t) / (u t : ℂ)).re ≤ 0 := by
    intro t
    by_cases ht : u t = 0
    · simp [ht]
    · have : 0 < u t := lt_of_le_of_ne (Real.rpow_nonneg (abs_nonneg t) _) (Ne.symm ht)
      rw [Complex.div_ofReal_re]
      exact div_nonpos_of_nonpos_of_nonneg (hre t) this.le
  have hlim : Tendsto (fun t : ℝ => (a t / (u t : ℂ)) ^ 2 - v t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hB : Tendsto (fun t : ℝ => ‖e t / (t : ℂ) ^ 3‖ * ‖1 + a t‖ + |r| * ‖a t‖) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => ‖e t / (t : ℂ) ^ 3‖) (𝓝[≠] 0) (𝓝 0) := by
        simpa using he.norm
      have h2 : Tendsto (fun t : ℝ => ‖1 + a t‖) (𝓝[≠] 0) (𝓝 1) := by
        simpa using (ha.const_add 1).norm
      have h3 : Tendsto (fun t : ℝ => ‖a t‖) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ha.norm
      simpa using (h1.mul h2).add (h3.const_mul |r|)
    refine squeeze_zero_norm' ?_ hB
    filter_upwards [eventually_ne_zero_nhdsNE] with t ht
    have hu0 : 0 < u t := uu_pos ht
    have hus : (u t) ^ 2 = |t| ^ 3 := uu_sq t
    have ht3 : (t : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ (by exact_mod_cast ht)
    have hu' : (u t : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    have hU : ((u t : ℝ) : ℂ) ^ 2 = ((|t| ^ 3 : ℝ) : ℂ) := by exact_mod_cast hus
    have hne : ((|t| ^ 3 : ℝ) : ℂ) ≠ 0 := by
      have : (|t| ^ 3 : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    have h1 := hvv t ht
    have h2 := heq t
    rw [hR t] at h2
    have key : (a t / (u t : ℂ)) ^ 2 - v t ^ 2 =
        (ε * e t * (1 + a t) + ε * Complex.I * r * (t : ℂ) ^ 3 * a t) / ((|t| ^ 3 : ℝ) : ℂ) := by
      calc (a t / (u t : ℂ)) ^ 2 - v t ^ 2
          = (a t ^ 2 - v t ^ 2 * ((u t : ℝ) : ℂ) ^ 2) / ((u t : ℝ) : ℂ) ^ 2 := by field_simp
        _ = (a t ^ 2 - v t ^ 2 * ((|t| ^ 3 : ℝ) : ℂ)) / ((|t| ^ 3 : ℝ) : ℂ) := by rw [hU]
        _ = _ := by congr 1; linear_combination h2 - h1
    rw [key, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hn : ‖ε * e t * (1 + a t) + ε * Complex.I * r * (t : ℂ) ^ 3 * a t‖
        ≤ ‖e t / (t : ℂ) ^ 3‖ * ‖1 + a t‖ * |t| ^ 3 + |r| * ‖a t‖ * |t| ^ 3 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, hε, one_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          div_mul_eq_mul_div, div_mul_cancel₀ _ (by positivity)]
      · rw [norm_mul, norm_mul, norm_mul, norm_mul, hε, one_mul, Complex.norm_I, one_mul,
          norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact le_of_eq (by ring)
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hn
      _ = _ := by ring
  have := branch_lemma (l := 𝓝[≠] 0) (fun t => a t / (u t : ℂ)) v κ hκ hv hq hlim
  refine this.congr' ?_
  filter_upwards [eventually_ne_zero_nhdsNE] with t ht
  have hu' : (u t : ℂ) ≠ 0 := by exact_mod_cast (uu_pos ht).ne'
  change a t / (u t : ℂ) - v t = (a t - v t * (u t : ℂ)) / (u t : ℂ)
  field_simp


/-- the constant `w_F`, `w_F² = -i r₃`, `Re w_F = -√(r₃/2) < 0`. -/
noncomputable def wF (f g : ℤ → ℝ) : ℂ :=
  ((-Real.sqrt (r₃ f g / 2) : ℝ) : ℂ) * (1 - Complex.I)

theorem norm_genFun_le_one {p : ℤ → ℝ} (hp : HasSum p 1) (hnn : ∀ y, 0 ≤ p y) (θ : ℝ) :
    ‖genFun p θ‖ ≤ 1 := by
  unfold genFun
  refine (norm_tsum_le_tsum_norm (summable_norm_genFun p hp.summable θ)).trans ?_
  have : ∀ x : ℤ, ‖(p x : ℂ) * expI θ x‖ = p x := fun x => by
    rw [norm_mul, norm_expI, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn x)]
  simp_rw [this]
  exact hp.tsum_eq.le

theorem re_genFun_sub_one_le {p : ℤ → ℝ} (hp : HasSum p 1) (hnn : ∀ y, 0 ≤ p y) (θ : ℝ) :
    (genFun p θ - 1).re ≤ 0 := by
  have := (Complex.re_le_norm (genFun p θ)).trans (norm_genFun_le_one hp hnn θ)
  simp only [Complex.sub_re, Complex.one_re]
  linarith

theorem wF_sq (h : AnalyticData f g) : wF f g ^ 2 = -(Complex.I * (r₃ f g : ℂ)) := by
  have hk : Real.sqrt (r₃ f g / 2) ^ 2 = r₃ f g / 2 :=
    Real.sq_sqrt (by have := r₃_pos h; positivity)
  have h1 : (1 - Complex.I) ^ 2 = -2 * Complex.I := by
    ring_nf; rw [Complex.I_sq]; ring
  unfold wF
  rw [mul_pow, h1]
  have : (((-Real.sqrt (r₃ f g / 2) : ℝ) : ℂ)) ^ 2 = ((r₃ f g / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow]; congr 1; rw [neg_sq, hk]
  rw [this]; push_cast; ring

theorem wF_re (f g : ℤ → ℝ) : (wF f g).re = -Real.sqrt (r₃ f g / 2) := by
  unfold wF; simp

theorem conj_wF (f g : ℤ → ℝ) :
    conj (wF f g) = ((-Real.sqrt (r₃ f g / 2) : ℝ) : ℂ) * (1 + Complex.I) := by
  unfold wF; simp [map_mul, Complex.conj_ofReal, sub_eq_add_neg]

theorem conj_wF_sq (h : AnalyticData f g) : conj (wF f g) ^ 2 = Complex.I * (r₃ f g : ℂ) := by
  rw [← map_pow, wF_sq h]; simp

theorem conj_wF_re (f g : ℤ → ℝ) : (conj (wF f g)).re = -Real.sqrt (r₃ f g / 2) := by
  rw [Complex.conj_re, wF_re]

theorem kappa_pos (h : AnalyticData f g) : 0 < Real.sqrt (r₃ f g / 2) :=
  Real.sqrt_pos.2 (by have := r₃_pos h; positivity)

theorem R_eq_cubic (h : AnalyticData f g) (t : ℝ) :
    Rgen f g t = Complex.I * (r₃ f g : ℂ) * (t : ℂ) ^ 3 + Rrem f g t := by
  have h1 := (lemma_5_4 h).1
  have h2 := (lemma_5_4 h).2.1
  unfold Rrem
  rw [h1, h2]; simp

/-- the expansion of `F` in the form needed for the Tauberian theorem (quotient form). -/
theorem F_expansion_tendsto (h : AnalyticData f g) :
    Tendsto (fun t : ℝ => (genFun f t - 1 - (if 0 < t then wF f g else conj (wF f g)) *
        ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)) / ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
  refine branch_expansion (fun t => genFun f t - 1) (Rgen f g) (Rrem f g)
    (fun t => if 0 < t then wF f g else conj (wF f g)) (-1) (r₃ f g) (Real.sqrt (r₃ f g / 2))
    (kappa_pos h) (by simp) (fun t => ?_) (fun t ht => ?_) ?_ (fun t => re_genFun_sub_one_le h.f_sum h.f_nonneg t)
    (fun t => ?_) (fun t => R_eq_cubic h t) (Rrem_tendsto h)
  · split_ifs
    · exact wF_re f g
    · exact conj_wF_re f g
  · rcases lt_or_gt_of_ne ht with hlt | hgt
    · have h1 : ¬ (0 < t) := not_lt.2 hlt.le
      simp only [h1, ↓reduceIte]
      rw [conj_wF_sq h, abs_of_neg hlt]
      push_cast; ring
    · simp only [hgt, ↓reduceIte]
      rw [wF_sq h, abs_of_pos hgt]
      push_cast; ring
  · simpa using (genFun_tendsto_one h.f_sum (f_mean_abs h)).sub_const 1
  · have := F_sq h t
    change (genFun f t - 1) ^ 2 = -1 * Rgen f g t * (1 + (genFun f t - 1))
    rw [this]; ring

theorem G_expansion_tendsto (h : AnalyticData f g) :
    Tendsto (fun t : ℝ => (genFun g t - 1 - (if 0 < t then conj (wF f g) else wF f g) *
        ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)) / ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
  refine branch_expansion (fun t => genFun g t - 1) (Rgen f g) (Rrem f g)
    (fun t => if 0 < t then conj (wF f g) else wF f g) 1 (r₃ f g) (Real.sqrt (r₃ f g / 2))
    (kappa_pos h) (by simp) (fun t => ?_) (fun t ht => ?_) ?_ (fun t => re_genFun_sub_one_le h.g_sum h.g_nonneg t)
    (fun t => ?_) (fun t => R_eq_cubic h t) (Rrem_tendsto h)
  · split_ifs
    · exact conj_wF_re f g
    · exact wF_re f g
  · rcases lt_or_gt_of_ne ht with hlt | hgt
    · have h1 : ¬ (0 < t) := not_lt.2 hlt.le
      simp only [h1, ↓reduceIte]
      rw [wF_sq h, abs_of_neg hlt]
      push_cast; ring
    · simp only [hgt, ↓reduceIte]
      rw [conj_wF_sq h, abs_of_pos hgt]
      push_cast; ring
  · simpa using (genFun_tendsto_one h.g_sum (g_mean_abs h)).sub_const 1
  · have := G_sq h t
    change (genFun g t - 1) ^ 2 = 1 * Rgen f g t * (1 + (genFun g t - 1))
    rw [this]; ring


/-! ### The expansions, in the form consumed by the Tauberian step -/

theorem isLittleO_of_tendsto_div (e : ℝ → ℂ) (u : ℝ → ℝ) (hu : ∀ᶠ t in 𝓝[≠] (0 : ℝ), u t ≠ 0)
    (h : Tendsto (fun t => e t / (u t : ℂ)) (𝓝[≠] 0) (𝓝 0)) : e =o[𝓝[≠] 0] u := by
  rw [isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖e t / (u t : ℂ)‖ < c :=
    h.norm.eventually (Iio_mem_nhds (by simpa using hc))
  filter_upwards [h1, hu] with t ht hut
  have hu' : (u t : ℂ) ≠ 0 := by exact_mod_cast hut
  have : ‖e t‖ = ‖e t / (u t : ℂ)‖ * ‖u t‖ := by
    rw [norm_div, Complex.norm_real, div_mul_cancel₀ _ (by simpa using hut)]
  rw [this]
  exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)

theorem rpow_ne_zero_nhdsNE : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| ^ (3 / 2 : ℝ) ≠ 0 := by
  filter_upwards [eventually_ne_zero_nhdsNE] with t ht
  exact (uu_pos ht).ne'

/-- `F(t) = 1 + w_F^{±} |t|^{3/2} + o(|t|^{3/2})`, where `w_F^+ = w_F` for `t > 0` and
`w_F^- = conj w_F` for `t < 0`. -/
theorem F_expansion (h : AnalyticData f g) :
    (fun t : ℝ => genFun f t - 1 - (if 0 < t then wF f g else conj (wF f g)) *
        ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)) =o[𝓝[≠] 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ) :=
  isLittleO_of_tendsto_div _ _ rpow_ne_zero_nhdsNE (F_expansion_tendsto h)

/-- `G(s) = 1 + conj(w_F)^{±} |s|^{3/2} + o(|s|^{3/2})` (so `w_G = conj w_F`). -/
theorem G_expansion (h : AnalyticData f g) :
    (fun t : ℝ => genFun g t - 1 - (if 0 < t then conj (wF f g) else wF f g) *
        ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)) =o[𝓝[≠] 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ) :=
  isLittleO_of_tendsto_div _ _ rpow_ne_zero_nhdsNE (G_expansion_tendsto h)

theorem mom_low_one_neg (h : AnalyticData f g) : mom (lowPart g) 1 < 0 := by
  have hs := summable_lowPart h.g_sum.summable
  have hm1 := summable_mom hs (summable_low_moment h 3) (k := 1) (by norm_num)
  have hneg : Summable fun y : ℤ => -((y : ℝ) ^ 1 * lowPart g y) := hm1.neg
  obtain ⟨y₀, hy₀, hg₀⟩ := h.g_deep
  have hnn : ∀ y : ℤ, 0 ≤ -((y : ℝ) ^ 1 * lowPart g y) := by
    intro y
    unfold lowPart
    split_ifs with hy
    · have : (y : ℝ) ≤ -1 := by exact_mod_cast hy
      have := h.g_nonneg y
      nlinarith
    · simp
  have hpos : 0 < -((y₀ : ℝ) ^ 1 * lowPart g y₀) := by
    have : y₀ ≤ -1 := by omega
    have hy : (y₀ : ℝ) ≤ -2 := by exact_mod_cast hy₀
    simp only [lowPart, this, ite_true, pow_one]
    nlinarith
  have := hneg.tsum_pos hnn y₀ hpos
  rw [tsum_neg] at this
  unfold mom
  linarith

theorem high_mean (h : AnalyticData f g) :
    ∑' y : ℤ, (y : ℝ) * highPart g y = -mom (lowPart g) 1 := by
  have hs := summable_lowPart h.g_sum.summable
  have hm1 := summable_mom hs (summable_low_moment h 3) (k := 1) (by norm_num)
  have h0 := (lemma_5_4 h).2.2.2
  have hsum : Summable fun y : ℤ => (y : ℝ) * g y := by
    refine Summable.of_norm_bounded h.g_mean (fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.g_nonneg y)]
  have hsplit : ∀ y : ℤ, (y : ℝ) * g y = (y : ℝ) ^ 1 * lowPart g y + (y : ℝ) * highPart g y := by
    intro y
    have := lowPart_add_highPart g y
    simp only [pow_one]
    rw [← this]; ring
  have hhi : Summable fun y : ℤ => (y : ℝ) * highPart g y := by
    refine (hsum.sub hm1).congr fun y => ?_
    rw [hsplit y]; simp only [pow_one]; ring
  have := hm1.tsum_add hhi
  rw [← tsum_congr hsplit, h0] at this
  unfold mom
  linarith

theorem negGen_expansion (h : AnalyticData f g) :
    (fun s : ℝ => negGen g s - negGen g 0 - Complex.I * (mom (lowPart g) 1 : ℂ) * (s : ℂ))
      =o[𝓝[≠] 0] fun s : ℝ => |s| ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := genFun_taylor_bound (summable_lowPart h.g_sum.summable) (n := 1)
    (summable_low_moment h 2)
  have h0 : negGen g 0 = ((mom (lowPart g) 0 : ℝ) : ℂ) := by
    unfold negGen mom; rw [genFun_zero]; simp
  have h0' : genFun (lowPart g) 0 = ((mom (lowPart g) 0 : ℝ) : ℂ) := by
    rw [genFun_zero]; unfold mom; simp
  have hb : ∀ s : ℝ, ‖negGen g s - negGen g 0 - Complex.I * (mom (lowPart g) 1 : ℂ) * (s : ℂ)‖
      ≤ C * |s| ^ 2 := by
    intro s
    have h1 := hC s
    have h2 : negGen g s - negGen g 0 - Complex.I * (mom (lowPart g) 1 : ℂ) * (s : ℂ)
        = genFun (lowPart g) s - ∑ k ∈ Finset.range (1 + 1), ((s : ℂ) * Complex.I) ^ k /
          (k.factorial : ℂ) * (mom (lowPart g) k : ℂ) := by
      unfold negGen
      rw [h0']
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      simp
      ring
    rw [h2]
    simpa using h1
  have hcont : Continuous fun s : ℝ => C * |s| ^ (1 / 2 : ℝ) :=
    continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).comp continuous_abs)
  have ha : Tendsto (fun s : ℝ => C * |s| ^ (1 / 2 : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have := hcont.tendsto 0
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using this
  refine isLittleO_of_tendsto_div _ _ rpow_ne_zero_nhdsNE ?_
  refine squeeze_zero_norm' ?_ ha
  filter_upwards [eventually_ne_zero_nhdsNE] with s hs
  have hu := uu_pos hs
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, div_le_iff₀ hu]
  have h3 : |s| ^ 2 = |s| ^ (1 / 2 : ℝ) * |s| ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add (abs_pos.2 hs)]
    rw [show (1 / 2 : ℝ) + 3 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc _ ≤ C * |s| ^ 2 := hb s
    _ = _ := by rw [h3]; ring

theorem genFun_neg (p : ℤ → ℝ) (t : ℝ) : genFun p (-t) = conj (genFun p t) := by
  unfold genFun
  rw [Complex.conj_tsum]
  refine tsum_congr fun x => ?_
  unfold expI
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp

end DirectedUST.Internal
