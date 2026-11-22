module

public import DirectedUST.Internal.Thm18.GenFun

/-!
# Thm 1.8, analytic core, part 2: Taylor expansions of the generating functions

Finite-moment Taylor expansions of `genFun p t = Σ p(y) e^{ity}` (Durrett's direction: finite `n`-th
moment gives the order `n` expansion with an `o(tⁿ)` remainder, by dominated convergence, and with an
`O(tⁿ⁺¹)` remainder when the `(n+1)`-th moment is finite), the exponential tail moments of `g`, and the
Taylor expansion `R(t) = i r₁ t + r₂ t² + i r₃ t³ + O(t⁴)` of the function `R` of (5.19) with explicit
real coefficients `r₁, r₂, r₃` (`Rgen_taylor`).
-/

@[expose] public section

open scoped ComplexConjugate Topology
open Filter Asymptotics

namespace DirectedUST.Internal

variable {f g : ℤ → ℝ}

/-- remainder of the Taylor polynomial of `u ↦ e^{iu}` of degree `n`. -/
noncomputable def taylorRem (n : ℕ) (u : ℝ) : ℂ :=
  Complex.exp ((u : ℂ) * Complex.I) -
    ∑ k ∈ Finset.range (n + 1), ((u : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)

theorem norm_real_mul_I (u : ℝ) : ‖(u : ℂ) * Complex.I‖ = |u| := by
  simp

theorem taylorRem_bound (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ,
    ‖taylorRem n u‖ ≤ K * |u| ^ n ∧ ‖taylorRem n u‖ ≤ K * |u| ^ (n + 1) := by
  set K₁ : ℝ := ((n + 1).succ : ℝ) * (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹ with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨max K₁ (n + 2), le_trans hK₁0 (le_max_left _ _), fun u => ?_⟩
  have hu0 : 0 ≤ |u| := abs_nonneg u
  by_cases hu : |u| ≤ 1
  · have hx : ‖(u : ℂ) * Complex.I‖ ≤ 1 := by rw [norm_real_mul_I]; exact hu
    have h := Complex.exp_bound hx (n := n + 1) (by omega)
    rw [norm_real_mul_I] at h
    have h' : ‖taylorRem n u‖ ≤ K₁ * |u| ^ (n + 1) := by
      unfold taylorRem; refine h.trans (le_of_eq ?_); rw [hK₁]; ring
    have h1 : |u| ^ (n + 1) ≤ |u| ^ n := pow_le_pow_of_le_one hu0 hu (by omega)
    have hK : K₁ ≤ max K₁ (n + 2) := le_max_left _ _
    have h2 : K₁ * |u| ^ (n + 1) ≤ max K₁ (n + 2) * |u| ^ (n + 1) :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    have h3 : max K₁ (n + 2) * |u| ^ (n + 1) ≤ max K₁ (n + 2) * |u| ^ n :=
      mul_le_mul_of_nonneg_left h1 (le_trans hK₁0 (le_max_left _ _))
    exact ⟨by linarith, by linarith⟩
  · replace hu := not_le.1 hu
    have hpow : ∀ k ≤ n, |u| ^ k ≤ |u| ^ n := fun k hk => pow_le_pow_right₀ hu.le hk
    have hsum : ‖∑ k ∈ Finset.range (n + 1), ((u : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)‖
        ≤ (n + 1) * |u| ^ n := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ k ∈ Finset.range (n + 1),
          ‖((u : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)‖ ≤ |u| ^ n := by
        intro k hk
        have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
        rw [norm_div, norm_pow, norm_real_mul_I]
        have hf : (1 : ℝ) ≤ ‖(k.factorial : ℂ)‖ := by
          simp only [Complex.norm_natCast]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
        calc |u| ^ k / ‖(k.factorial : ℂ)‖ ≤ |u| ^ k := div_le_self (by positivity) hf
          _ ≤ |u| ^ n := hpow k hk'
      refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
      simp
    have h1 : (1 : ℝ) ≤ |u| ^ n := one_le_pow₀ hu.le
    have hnorm : ‖taylorRem n u‖ ≤ (n + 2) * |u| ^ n := by
      unfold taylorRem
      refine (norm_sub_le _ _).trans ?_
      have : ‖Complex.exp ((u : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I u
      rw [this]; nlinarith
    have hK : (n + 2 : ℝ) ≤ max K₁ (n + 2) := le_max_right _ _
    have h2 : (n + 2) * |u| ^ n ≤ max K₁ (n + 2) * |u| ^ n :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    have h3 : |u| ^ n ≤ |u| ^ (n + 1) := pow_le_pow_right₀ hu.le (by omega)
    have h4 : max K₁ (n + 2) * |u| ^ n ≤ max K₁ (n + 2) * |u| ^ (n + 1) :=
      mul_le_mul_of_nonneg_left h3 (le_trans hK₁0 (le_max_left _ _))
    exact ⟨by linarith, by linarith⟩


/-- the `k`-th moment `Σ y^k p(y)`. -/
noncomputable def mom (p : ℤ → ℝ) (k : ℕ) : ℝ := ∑' y : ℤ, (y : ℝ) ^ k * p y

theorem abs_pow_le_add_one (a : ℝ) (k n : ℕ) (hk : k ≤ n) (ha : 0 ≤ a) : a ^ k ≤ a ^ n + 1 := by
  by_cases h : a ≤ 1
  · have : a ^ k ≤ 1 := pow_le_one₀ ha h
    have : 0 ≤ a ^ n := by positivity
    linarith
  · have h' : 1 ≤ a := (not_le.1 h).le
    have := pow_le_pow_right₀ h' hk
    have : 0 ≤ (1 : ℝ) := by norm_num
    linarith

theorem summable_abs_pow_mul {p : ℤ → ℝ} (hp : Summable p) {n : ℕ}
    (hn : Summable fun y : ℤ => |(y : ℝ)| ^ n * |p y|) {k : ℕ} (hk : k ≤ n) :
    Summable fun y : ℤ => |(y : ℝ)| ^ k * |p y| := by
  refine Summable.of_nonneg_of_le (fun y => by positivity) (fun y => ?_) (hn.add hp.abs)
  have := abs_pow_le_add_one |(y : ℝ)| k n hk (abs_nonneg _)
  nlinarith [abs_nonneg (p y)]

theorem summable_mom {p : ℤ → ℝ} (hp : Summable p) {n : ℕ}
    (hn : Summable fun y : ℤ => |(y : ℝ)| ^ n * |p y|) {k : ℕ} (hk : k ≤ n) :
    Summable fun y : ℤ => (y : ℝ) ^ k * p y := by
  refine Summable.of_norm_bounded (summable_abs_pow_mul hp hn hk) (fun y => ?_)
  simp

theorem genFun_sub_taylor {p : ℤ → ℝ} (hp : Summable p) {n : ℕ}
    (hn : Summable fun y : ℤ => |(y : ℝ)| ^ n * |p y|) (t : ℝ) :
    genFun p t - ∑ k ∈ Finset.range (n + 1), ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) * (mom p k : ℂ)
      = ∑' y : ℤ, (p y : ℂ) * taylorRem n (t * y) := by
  have hterm : ∀ y : ℤ, (p y : ℂ) * taylorRem n (t * y) = (p y : ℂ) * expI t y -
      ∑ k ∈ Finset.range (n + 1), ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
        (((y : ℝ) ^ k * p y : ℝ) : ℂ) := by
    intro y
    unfold taylorRem expI
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  have hsk : ∀ k ∈ Finset.range (n + 1), Summable fun y : ℤ => ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
        (((y : ℝ) ^ k * p y : ℝ) : ℂ) := by
    intro k hk
    have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    exact ((Complex.summable_ofReal.2 (summable_mom hp hn hk')).mul_left _)
  rw [tsum_congr hterm, (summable_genFun p hp t).tsum_sub (summable_sum hsk),
    Summable.tsum_finsetSum hsk]
  unfold genFun
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  rw [tsum_mul_left, ← Complex.ofReal_tsum]; rfl

theorem genFun_taylor_bound {p : ℤ → ℝ} (hp : Summable p) {n : ℕ}
    (hn1 : Summable fun y : ℤ => |(y : ℝ)| ^ (n + 1) * |p y|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖genFun p t - ∑ k ∈ Finset.range (n + 1), ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
        (mom p k : ℂ)‖ ≤ C * |t| ^ (n + 1) := by
  obtain ⟨K, hK0, hK⟩ := taylorRem_bound n
  have hn : Summable fun y : ℤ => |(y : ℝ)| ^ n * |p y| := summable_abs_pow_mul hp hn1 (Nat.le_succ n)
  refine ⟨K * ∑' y : ℤ, |(y : ℝ)| ^ (n + 1) * |p y|, mul_nonneg hK0 (tsum_nonneg fun y => by positivity), fun t => ?_⟩
  rw [genFun_sub_taylor hp hn t]
  have hg : HasSum (fun y : ℤ => K * |t| ^ (n + 1) * (|(y : ℝ)| ^ (n + 1) * |p y|))
      (K * |t| ^ (n + 1) * ∑' y : ℤ, |(y : ℝ)| ^ (n + 1) * |p y|) := hn1.hasSum.mul_left _
  have := tsum_of_norm_bounded (f := fun y : ℤ => (p y : ℂ) * taylorRem n (t * y)) hg (fun y => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := (hK (t * y)).2
    rw [abs_mul, mul_pow] at h1
    calc |p y| * ‖taylorRem n (t * y)‖ ≤ |p y| * (K * (|t| ^ (n + 1) * |(y : ℝ)| ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = K * |t| ^ (n + 1) * (|(y : ℝ)| ^ (n + 1) * |p y|) := by ring)
  calc _ ≤ _ := this
    _ = _ := by ring


theorem genFun_taylor_tendsto {p : ℤ → ℝ} (hp : Summable p) {n : ℕ}
    (hn : Summable fun y : ℤ => |(y : ℝ)| ^ n * |p y|) :
    Tendsto (fun t : ℝ => (genFun p t - ∑ k ∈ Finset.range (n + 1),
      ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) * (mom p k : ℂ)) / (t : ℂ) ^ n)
      (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := taylorRem_bound n
  have hrep : ∀ t : ℝ, (genFun p t - ∑ k ∈ Finset.range (n + 1),
      ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) * (mom p k : ℂ)) / (t : ℂ) ^ n
      = ∑' y : ℤ, (p y : ℂ) * taylorRem n (t * y) / (t : ℂ) ^ n := by
    intro t
    rw [genFun_sub_taylor hp hn t, tsum_div_const]
  simp_rw [hrep]
  have hzero : (0 : ℂ) = ∑' y : ℤ, (0 : ℂ) := by simp
  rw [hzero]
  refine tendsto_tsum_of_dominated_convergence (bound := fun y : ℤ => K * (|(y : ℝ)| ^ n * |p y|))
    (hn.mul_left K) (fun y => ?_) ?_
  · have ha : Tendsto (fun t : ℝ => K * |p y| * |(y : ℝ)| ^ (n + 1) * |t|) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have : Continuous fun t : ℝ => K * |p y| * |(y : ℝ)| ^ (n + 1) * |t| := by fun_prop
      simpa using this.tendsto 0
    refine squeeze_zero_norm' ?_ ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    have h1 := (hK (t * y)).2
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, div_le_iff₀ (by positivity)]
    rw [abs_mul, mul_pow] at h1
    calc |p y| * ‖taylorRem n (t * y)‖ ≤ |p y| * (K * (|t| ^ (n + 1) * |(y : ℝ)| ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = K * |p y| * |(y : ℝ)| ^ (n + 1) * |t| * |t| ^ n := by ring
  · filter_upwards [self_mem_nhdsWithin] with t ht y
    have ht' : t ≠ 0 := ht
    have h1 := (hK (t * y)).1
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, div_le_iff₀ (by positivity)]
    rw [abs_mul, mul_pow] at h1
    calc |p y| * ‖taylorRem n (t * y)‖ ≤ |p y| * (K * (|t| ^ n * |(y : ℝ)| ^ n)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = K * (|(y : ℝ)| ^ n * |p y|) * |t| ^ n := by ring


/-! ### The expansion of `R` -/

/-- Taylor coefficient `r₁` of `R`: `R(t) = i r₁ t + r₂ t² + i r₃ t³ + O(t⁴)`. -/
noncomputable def r₁ (f g : ℤ → ℝ) : ℝ :=
  -(f 0 + f 1 - mom (lowPart g) 0 - 2) - f 1 + mom (lowPart g) 1
noncomputable def r₂ (f g : ℤ → ℝ) : ℝ :=
  -((f 0 + f 1 - mom (lowPart g) 0 - 2) - f 1 + mom (lowPart g) 2) / 2
noncomputable def r₃ (f g : ℤ → ℝ) : ℝ :=
  -(-(f 0 + f 1 - mom (lowPart g) 0 - 2) - f 1 + mom (lowPart g) 3) / 6

theorem poly_id (t f0 f1 : ℝ) (m : ℕ → ℝ) :
    ((f0 + f1 - m 0 - 2 : ℝ) : ℂ) * (∑ k ∈ Finset.range (3 + 1), (((-t : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))
      - f0 - f1 * (∑ k ∈ Finset.range (3 + 1), ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))
      + (∑ k ∈ Finset.range (3 + 1), ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) * ((m k : ℝ) : ℂ)) + 2
    = Complex.I * ((-(f0 + f1 - m 0 - 2) - f1 + m 1 : ℝ) : ℂ) * t
      + ((-((f0 + f1 - m 0 - 2) - f1 + m 2) / 2 : ℝ) : ℂ) * t ^ 2
      + Complex.I * ((-(-(f0 + f1 - m 0 - 2) - f1 + m 3) / 6 : ℝ) : ℂ) * t ^ 3 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
  ring_nf
  rw [h2, h3]
  ring

theorem Rgen_eq (f g : ℤ → ℝ) (t : ℝ) :
    Rgen f g t = expI t (-1) * ((f 0 + f 1 - mom (lowPart g) 0 - 2 : ℝ) : ℂ) - f 0
      - f 1 * expI t 1 + negGen g t + 2 := by
  have h0 : negGen g 0 = ((mom (lowPart g) 0 : ℝ) : ℂ) := by
    unfold negGen mom; rw [genFun_zero]; simp
  unfold Rgen
  rw [cFun_zero, h0]
  unfold cFun
  push_cast
  ring

theorem expI_one_eq (t : ℝ) :
    expI t 1 = (∑ k ∈ Finset.range (3 + 1), ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))
      + taylorRem 3 t := by
  unfold taylorRem expI; simp

theorem expI_neg_one_eq (t : ℝ) :
    expI t (-1) = (∑ k ∈ Finset.range (3 + 1), (((-t : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))
      + taylorRem 3 (-t) := by
  unfold taylorRem expI; simp

theorem g_le_exp (h : AnalyticData f g) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, g (-(n : ℤ)) ≤ Real.exp (-(c * n)) := by
  obtain ⟨c, hc, hn⟩ := h.g_low
  refine ⟨c, hc, fun n => ?_⟩
  set φ : ℤ → ℝ := fun y => if y ≤ -(n : ℤ) then g y else 0 with hφ
  have hφs : Summable φ := Summable.of_nonneg_of_le
    (fun y => by simp only [hφ]; split_ifs <;> simp [h.g_nonneg]) (fun y => by
      simp only [hφ]; split_ifs <;> simp [h.g_nonneg]) h.g_sum.summable
  have h1 : φ (-(n : ℤ)) ≤ ∑' y, φ y :=
    hφs.le_tsum _ (fun j _ => by simp only [hφ]; split_ifs <;> simp [h.g_nonneg])
  have h2 : φ (-(n : ℤ)) = g (-(n : ℤ)) := by simp [hφ]
  rw [← h2]; exact h1.trans (hn n)

theorem summable_low_moment (h : AnalyticData f g) (k : ℕ) :
    Summable fun y : ℤ => |(y : ℝ)| ^ k * |lowPart g y| := by
  obtain ⟨c, hc, hle⟩ := g_le_exp h
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine (summable_zero (α := ℝ)).congr fun n => ?_
    have : ¬ ((n : ℤ) ≤ -1) := by omega
    simp [lowPart, this]
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_pow_mul_exp_neg_nat_mul k hc)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [lowPart]
    · have h1 : lowPart g (-(n : ℤ)) = g (-(n : ℤ)) := by
        have : (-(n : ℤ)) ≤ -1 := by omega
        simp [lowPart, this]
      rw [h1, abs_of_nonneg (h.g_nonneg _)]
      simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
      have := hle n
      calc (n : ℝ) ^ k * g (-(n : ℤ)) ≤ (n : ℝ) ^ k * Real.exp (-(c * n)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = (n : ℝ) ^ k * Real.exp (-c * n) := by rw [neg_mul]


theorem Rgen_taylor (h : AnalyticData f g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
    ‖Rgen f g t - (Complex.I * (r₁ f g : ℂ) * t + (r₂ f g : ℂ) * t ^ 2
      + Complex.I * (r₃ f g : ℂ) * t ^ 3)‖ ≤ C * |t| ^ 4 := by
  obtain ⟨K, hK0, hK⟩ := taylorRem_bound 3
  obtain ⟨CG, hCG0, hCG⟩ := genFun_taylor_bound (summable_lowPart h.g_sum.summable) (n := 3)
    (summable_low_moment h 4)
  refine ⟨|f 0 + f 1 - mom (lowPart g) 0 - 2| * K + |f 1| * K + CG, by positivity, fun t => ?_⟩
  set A : ℝ := f 0 + f 1 - mom (lowPart g) 0 - 2 with hA
  have hdec : Rgen f g t - (Complex.I * (r₁ f g : ℂ) * t + (r₂ f g : ℂ) * t ^ 2
      + Complex.I * (r₃ f g : ℂ) * t ^ 3) = (A : ℂ) * taylorRem 3 (-t) - (f 1 : ℂ) * taylorRem 3 t
        + (negGen g t - ∑ k ∈ Finset.range (3 + 1), ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
          (mom (lowPart g) k : ℂ)) := by
    have hp := poly_id t (f 0) (f 1) (mom (lowPart g))
    rw [Rgen_eq, expI_one_eq, expI_neg_one_eq]
    unfold r₁ r₂ r₃
    linear_combination hp
  rw [hdec]
  have e1 := (hK (-t)).2
  have e2 := (hK t).2
  have e3 := hCG t
  rw [abs_neg] at e1
  have hn : ‖(A : ℂ) * taylorRem 3 (-t) - (f 1 : ℂ) * taylorRem 3 t + (negGen g t - ∑ k ∈ Finset.range (3 + 1),
      ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) * (mom (lowPart g) k : ℂ))‖
      ≤ |A| * (K * |t| ^ 4) + |f 1| * (K * |t| ^ 4) + CG * |t| ^ 4 := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) e3)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
  refine hn.trans (le_of_eq ?_)
  have : |f 1| = f 1 := abs_of_nonneg (h.f_nonneg 1)
  ring


theorem genFun_first_order {p : ℤ → ℝ} (hp : HasSum p 1)
    (hm : Summable fun y : ℤ => |(y : ℝ)| * |p y|) :
    Tendsto (fun t : ℝ => (genFun p t - 1 - (mom p 1 : ℂ) * ((t : ℂ) * Complex.I)) / (t : ℂ))
      (𝓝[≠] 0) (𝓝 0) := by
  have h := genFun_taylor_tendsto hp.summable (n := 1) (by simpa using hm)
  have h0 : mom p 0 = 1 := by simpa [mom] using hp.tsum_eq
  refine (h.congr fun t => ?_)
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, h0]
  simp
  ring

end DirectedUST.Internal
