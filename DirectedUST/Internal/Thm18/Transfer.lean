module

public import DirectedUST.Internal.Thm18.Tauberian

/-!
# Thm 1.8, analytic core, part 5: real-`x` transfer and `analytic_core`

`tail_transfer` turns an asymptotic `T(R) = a R^s + o(R^s)` along `R = σ(x)`, `|σ(x) - x| ≤ 1`, into
the same statement in `x`.  With `σ = ⌈x⌉ - 1` (upper tail of `g`) and `σ = ⌈x⌉` (lower tail of
`f`) this converts the integer-tail conclusions of `Y_tauberian`, `X_tauberian` to the real-`x` tails
of the frozen statement `thm_1_8`, and `analytic_core` assembles them with `lemma_5_4`.
-/

@[expose] public section

open scoped ComplexConjugate Topology
open Filter Asymptotics MeasureTheory

namespace DirectedUST.Internal

variable {f g : ℤ → ℝ}

theorem tail_transfer (T S σ : ℝ → ℝ) (a s : ℝ)
    (hσ : ∀ᶠ x in atTop, x - 1 ≤ σ x ∧ σ x ≤ x + 1)
    (hT : (fun R : ℝ => T R - a * R ^ s) =o[atTop] fun R : ℝ => R ^ s)
    (hS : ∀ᶠ x in atTop, S x = T (σ x)) :
    (fun x : ℝ => S x - a * x ^ s) =o[atTop] fun x : ℝ => x ^ s := by
  have hσtop : Tendsto σ atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    filter_upwards [hσ] with x hx
    simpa [sub_eq_add_neg] using hx.1
  have hlo : Tendsto (fun x : ℝ => 1 - x⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
  have hhi : Tendsto (fun x : ℝ => 1 + x⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
  have hratio : Tendsto (fun x : ℝ => σ x / x) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hσ, eventually_gt_atTop 0] with x hx hx0
      rw [le_div_iff₀ hx0]
      have : (1 - x⁻¹) * x = x - 1 := by field_simp
      linarith [hx.1]
    · filter_upwards [hσ, eventually_gt_atTop 0] with x hx hx0
      rw [div_le_iff₀ hx0]
      have : (1 + x⁻¹) * x = x + 1 := by field_simp
      linarith [hx.2]
  have hequiv : (fun x : ℝ => σ x ^ s) ~[atTop] fun x : ℝ => x ^ s := by
    refine isEquivalent_of_tendsto_one ?_
    have h1 := hratio.rpow_const (p := s) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at h1
    refine h1.congr' ?_
    filter_upwards [hσ, eventually_gt_atTop 1] with x hx hx1
    have hx0 : 0 < x := by linarith
    have hσ0 : 0 ≤ σ x := by linarith [hx.1]
    simp only [Pi.div_apply]
    rw [Real.div_rpow hσ0 hx0.le]
  have h1 : (fun x : ℝ => T (σ x) - a * σ x ^ s) =o[atTop] fun x : ℝ => x ^ s :=
    (hT.comp_tendsto hσtop).trans_isBigO hequiv.isBigO
  have h2 : (fun x : ℝ => a * σ x ^ s - a * x ^ s) =o[atTop] fun x : ℝ => x ^ s := by
    have := hequiv.isLittleO.const_mul_left a
    refine this.congr_left (fun x => ?_)
    simp only [Pi.sub_apply]; ring
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hS] with x hx
  rw [hx]; ring


/-- the common Tauberian constant `a(c₂)` for `c₂ = conj w_F`, `ν = 1/2` -/
noncomputable def tauConst (f g : ℤ → ℝ) : ℝ :=
  -((1 / 2 : ℝ) / Real.Gamma (1 - 1 / 2)) / Real.cos (Real.pi * (1 / 2) / 2) * (conj (wF f g)).im

theorem Y_tail (h : AnalyticData f g) :
    0 < tauConst f g ∧ (fun x : ℝ => (∑' y : ℤ, if x ≤ (y : ℝ) then g y else 0) - tauConst f g * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨-, ha, hT⟩ := Y_tauberian h
  have e : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
  rw [e] at hT
  refine ⟨ha, tail_transfer _ _ (fun x => (⌈x⌉ : ℝ) - 1) (tauConst f g) _ ?_ hT ?_⟩
  · refine Filter.Eventually.of_forall fun x => ⟨?_, ?_⟩
    · linarith [Int.le_ceil x]
    · linarith [Int.ceil_lt_add_one x]
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [law_tail]
    refine tsum_congr fun y => ?_
    have hc : 1 ≤ ⌈x⌉ := Int.ceil_pos.2 hx
    have : x ≤ (y : ℝ) ↔ (⌈x⌉ : ℝ) - 1 < ((y.toNat : ℕ) : ℝ) := by
      rw [← Int.ceil_le]
      have : ((⌈x⌉ : ℝ) - 1 < ((y.toNat : ℕ) : ℝ)) ↔ ⌈x⌉ - 1 < (y.toNat : ℤ) := by
        exact_mod_cast Iff.rfl
      rw [this]; omega
    simp only [this]

theorem X_tail (h : AnalyticData f g) :
    0 < tauConst f g ∧ (fun x : ℝ => (∑' z : ℤ, if (z : ℝ) ≤ -x then f z else 0) - tauConst f g * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨-, ha, -⟩ := Y_tauberian h
  have hT := X_tauberian h
  have e : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
  rw [e] at hT
  refine ⟨ha, tail_transfer _ _ (fun x => (⌈x⌉ : ℝ)) (tauConst f g) _ ?_ hT ?_⟩
  · refine Filter.Eventually.of_forall fun x => ⟨?_, ?_⟩
    · linarith [Int.le_ceil x]
    · linarith [Int.ceil_lt_add_one x]
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [law_tail]
    refine tsum_congr fun z => ?_
    by_cases hz : f z = 0
    · simp [hz]
    · have hz1 : z ≤ 1 := by
        by_contra hc; exact hz (h.f_supp z (by omega))
      have : (z : ℝ) ≤ -x ↔ (⌈x⌉ : ℝ) < (((1 - z).toNat : ℕ) : ℝ) := by
        have h1 : (z : ℝ) ≤ -x ↔ x ≤ ((-z : ℤ) : ℝ) := by push_cast; constructor <;> intro hh <;> linarith
        rw [h1, ← Int.ceil_le]
        have : ((⌈x⌉ : ℝ) < (((1 - z).toNat : ℕ) : ℝ)) ↔ ⌈x⌉ < ((1 - z).toNat : ℤ) := by
          exact_mod_cast Iff.rfl
        rw [this]; omega
      simp only [this]


/-- The analytic core of Theorem 1.8 (Appendix D): both means vanish, and the upper tail of `g` and the
lower tail of `f` are `c x^{-3/2} + o(x^{-3/2})` with one common constant `c > 0`. -/
theorem analytic_core {f g : ℤ → ℝ} (h : AnalyticData f g) :
    (∑' x : ℤ, (x : ℝ) * f x = 0 ∧ ∑' y : ℤ, (y : ℝ) * g y = 0) ∧
    ∃ c : ℝ, 0 < c ∧
      ((fun x : ℝ => (∑' y : ℤ, if x ≤ (y : ℝ) then g y else 0) - c * x ^ (-(3 / 2 : ℝ)))
        =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) ∧
      ((fun x : ℝ => (∑' z : ℤ, if (z : ℝ) ≤ -x then f z else 0) - c * x ^ (-(3 / 2 : ℝ)))
        =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) :=
  ⟨⟨(lemma_5_4 h).2.2.1, (lemma_5_4 h).2.2.2⟩, tauConst f g, (Y_tail h).1, (Y_tail h).2, (X_tail h).2⟩

end DirectedUST.Internal
