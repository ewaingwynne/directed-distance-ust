module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Absorbing a polynomial prefactor into the stretched exponential (packet S6-C, step B6)

Generic estimate behind the last step of Theorem 6.1 (`paper.txt:L3797-3810`): from
`P(n, C) ≤ c n^p exp(-c' C^{3/4} (log n)^{3/2})` and `P(n, C) ≤ 1` for all `n ≥ 2`, `C > 0`, deduce
`P(n, C) ≤ c₃ exp(-c₄ C^{3/4})` with constants independent of `n` and `C`.
-/

@[expose] public section

open Real

namespace DirectedUST.Infrastructure.LimitTheory

/-- **`absorb_poly`.** The constants `c₃, c₄ > 0` depend only on `c, c', p`. -/
theorem absorb_poly (c c' : ℝ) (hc : 0 < c) (hc' : 0 < c') (p : ℕ) :
    ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧
      ∀ P : ℕ → ℝ → ℝ, (∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C → P n C ≤ 1) →
        (∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C →
          P n C ≤ c * (n : ℝ) ^ p * exp (-(c' * C ^ (3 / 4 : ℝ) * (Real.log n) ^ (3 / 2 : ℝ)))) →
        ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C → P n C ≤ c₃ * exp (-(c₄ * C ^ (3 / 4 : ℝ))) := by
  set l0 : ℝ := Real.log 2 with hl0
  have hl0pos : 0 < l0 := Real.log_pos (by norm_num)
  set c₄ : ℝ := c' / 2 * l0 ^ (3 / 2 : ℝ) with hc₄
  have hc₄pos : 0 < c₄ := by positivity
  set Y0 : ℝ := 2 * p / (c' * l0 ^ (1 / 2 : ℝ)) with hY0
  refine ⟨max c (exp (c₄ * Y0)), c₄, lt_max_of_lt_left hc, hc₄pos, ?_⟩
  intro P hP1 hP n hn C hC
  have hy : 0 ≤ C ^ (3 / 4 : ℝ) := by positivity
  set y := C ^ (3 / 4 : ℝ) with hydef
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : l0 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hLpos : 0 < Real.log n := lt_of_lt_of_le hl0pos hL
  set L := Real.log n with hLdef
  have hnL : (n : ℝ) ^ p = exp (p * L) := by
    rw [hLdef, mul_comm, Real.exp_mul, Real.exp_log (show (0 : ℝ) < n by positivity)]
    simp
  have hL32 : L ^ (3 / 2 : ℝ) = L * L ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hLpos, Real.rpow_one]
  have hL12 : l0 ^ (1 / 2 : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hl0pos.le hL (by norm_num)
  have hl12pos : 0 < l0 ^ (1 / 2 : ℝ) := by positivity
  have hmain := hP n hn C hC
  rw [hnL, mul_assoc, ← Real.exp_add] at hmain
  by_cases hcase : Y0 ≤ y
  · -- large `y`: the exponential beats the polynomial
    have hp : (p : ℝ) * L ≤ c' / 2 * y * L ^ (3 / 2 : ℝ) := by
      have h1 : 2 * (p : ℝ) ≤ c' * y * l0 ^ (1 / 2 : ℝ) := by
        have h0 : Y0 ≤ y := hcase
        rw [hY0, div_le_iff₀ (by positivity : 0 < c' * l0 ^ (1 / 2 : ℝ))] at h0
        linarith
      have h2 : 2 * (p : ℝ) ≤ c' * y * L ^ (1 / 2 : ℝ) :=
        h1.trans (by gcongr)
      rw [hL32]
      nlinarith [h2, hLpos]
    have hexp : c * exp (p * L + -(c' * y * L ^ (3 / 2 : ℝ))) ≤
        max c (exp (c₄ * Y0)) * exp (-(c₄ * y)) := by
      calc c * exp (p * L + -(c' * y * L ^ (3 / 2 : ℝ)))
          ≤ c * exp (-(c₄ * y)) := by
            gcongr
            have h3 : c₄ * y ≤ c' / 2 * y * L ^ (3 / 2 : ℝ) := by
              have : l0 ^ (3 / 2 : ℝ) ≤ L ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow hl0pos.le hL (by norm_num)
              rw [hc₄]
              nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ c' / 2 * y)]
            linarith
        _ ≤ _ := by gcongr; exact le_max_left _ _
    exact hmain.trans hexp
  · have hcase := not_le.1 hcase
    have h1 := hP1 n hn C hC
    have : exp (c₄ * Y0) * exp (-(c₄ * y)) ≥ 1 := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    calc P n C ≤ 1 := h1
      _ ≤ exp (c₄ * Y0) * exp (-(c₄ * y)) := this
      _ ≤ _ := by gcongr; exact le_max_right _ _

end DirectedUST.Infrastructure.LimitTheory
