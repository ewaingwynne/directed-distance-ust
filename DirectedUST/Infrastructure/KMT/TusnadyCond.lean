module

public import DirectedUST.Infrastructure.KMT.PermMoment
public import DirectedUST.Infrastructure.KMT.GaussianTrick

/-!
# Chatterjee's Lemma 3.5 and Theorem 3.2 (`tusnady_cond`) (KM1, part 5)

Source: S. Chatterjee, *A new approach to strong embeddings*, arXiv:0711.0501v3, Lemma 3.5
(`\label{moment2}`) and Thm 3.2 (`\label{coupling2}`).

* `integral_exp_sq_walk_perm_le` (Lemma 3.5, with `α₀ = 1/36`):
  `E exp(α S_k²/k) ≤ exp(1 + 3 α S_n²/(4n))` for `k ≤ 2n/3`, by the Gaussian trick with a shift
  (`gaussian_trick_shift`) and Lemma 3.4 (`integral_exp_permW_le`).
* `tusnady_cond` (Thm 3.2): the statement of `KMT-design.md` §2.3.  Stein coefficient
  `T = (1/n) ∑_{i<k≤j} a_ij + (1 - Y²)/2` for `W_k + Y` (`isSteinCoeff_of_pairs` with the
  transposition moves `π ∘ (i j)`), `(T - σ²)²/σ² ≤ 60 (S_k²/k + S_n²/n + 1)` (`T_bound_real`),
  `stein_coupling` with `σ² = k(n-k)/n`, Lemma 3.5, and the Jensen step
  `E exp(θ|X|) ≤ (E exp(2θ|X|))^{1/2}` (`sq_lintegral_le`) to bring the constant down to `exp 1`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

section Lemma35

variable {n : ℕ}

instance instProbPermFin (n : ℕ) :
    IsProbabilityMeasure (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

theorem walkSum_zero {m : ℕ} (b : Fin m → Bool) : walkSum b 0 = 0 := by
  simp [walkSum]

/-- **Chatterjee, Lemma 3.5** (with `α₀ = 1/36`): `E exp(α S_k²/k) ≤ exp(1 + 3 α S_n² / (4 n))`
for `k ≤ 2n/3` and `0 ≤ α ≤ α₀`. -/
theorem integral_exp_sq_walk_perm_le (e : Fin n → Bool) {k : ℕ} (hk : 3 * k ≤ 2 * n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ 1 / 36) :
    ∫ π, Real.exp (α * (walkSum (fun j => e (π j)) k : ℝ) ^ 2 / k)
        ∂(uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) ≤
      Real.exp (1 + 3 * α * (walkSum e n : ℝ) ^ 2 / (4 * n)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [walkSum_zero, Int.cast_zero, Nat.cast_zero, div_zero, Real.exp_zero]
    simp only [integral_const, probReal_univ, one_smul]
    exact Real.one_le_exp (by positivity)
  have hn : 0 < n := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : k ≤ n := by omega
  have hk32 : 3 * (k : ℝ) ≤ 2 * n := by exact_mod_cast hk
  set κ : ℝ := k * (walkSum e n : ℝ) / n with hκ
  have hSW : ∀ π : Equiv.Perm (Fin n), (walkSum (fun j => e (π j)) k : ℝ) = permW e k π + κ := by
    intro π; simp only [permW, hκ]; ring
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  have hmgf : ∀ t : ℝ, ∑ π : Equiv.Perm (Fin n), (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).real {π} *
      Real.exp (t * (walkSum (fun j => e (π j)) k : ℝ)) ≤
      Real.exp ((2 * k) * t ^ 2 / 2 + t * κ) := by
    intro t
    have h34 := integral_exp_permW_le e hk1 hkn (t * √k)
    rw [integral_fintype Integrable.of_finite] at h34
    simp only [smul_eq_mul] at h34
    have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
    have e1 : ∀ π : Equiv.Perm (Fin n), t * √(k : ℝ) * permW e k π / √k = t * permW e k π := by
      intro π; field_simp
    simp only [e1] at h34
    have e2 : (t * √(k : ℝ)) ^ 2 = t ^ 2 * k := by rw [mul_pow, Real.sq_sqrt hk0.le]
    rw [e2] at h34
    have e3 : ∀ π : Equiv.Perm (Fin n), Real.exp (t * (walkSum (fun j => e (π j)) k : ℝ)) =
        Real.exp (t * permW e k π) * Real.exp (t * κ) := by
      intro π; rw [← Real.exp_add, hSW π]; congr 1; ring
    calc ∑ π : Equiv.Perm (Fin n), (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).real {π} *
          Real.exp (t * (walkSum (fun j => e (π j)) k : ℝ))
        = (∑ π : Equiv.Perm (Fin n), (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).real {π} *
            Real.exp (t * permW e k π)) * Real.exp (t * κ) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun π _ => by rw [e3 π]; ring
      _ ≤ Real.exp (t ^ 2 * k) * Real.exp (t * κ) :=
          mul_le_mul_of_nonneg_right h34 (Real.exp_pos _).le
      _ = Real.exp ((2 * k) * t ^ 2 / 2 + t * κ) := by
          rw [← Real.exp_add]; congr 1; ring
  have hc : 0 ≤ α / k := by positivity
  have hqc : (2 * (k : ℝ)) * (α / k) < 1 / 2 := by
    have : (2 * (k : ℝ)) * (α / k) = 2 * α := by field_simp
    rw [this]; linarith
  have hGT := gaussian_trick_shift (fun π : Equiv.Perm (Fin n) =>
    (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).real {π})
    (fun π => (walkSum (fun j => e (π j)) k : ℝ)) hc hqc hmgf
  have hL : ∀ π : Equiv.Perm (Fin n), Real.exp (α * (walkSum (fun j => e (π j)) k : ℝ) ^ 2 / k) =
      Real.exp (α / k * (walkSum (fun j => e (π j)) k : ℝ) ^ 2) := fun π => by
    congr 1; ring
  simp only [hL]
  refine hGT.trans ?_
  have hqc2 : (2 * (k : ℝ)) * (α / k) = 2 * α := by field_simp
  rw [hqc2]
  have ha8 : 8 / 9 ≤ 1 - 2 * (2 * α) := by linarith
  have ha0 : 0 < 1 - 2 * (2 * α) := by linarith
  have h1 : (√(1 - 2 * (2 * α)))⁻¹ ≤ Real.exp 1 := by
    have hs : 1 / 2 ≤ √(1 - 2 * (2 * α)) := by
      rw [show (1 / 2 : ℝ) = √((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have : (√(1 - 2 * (2 * α)))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (Real.sqrt_pos.2 ha0) (by norm_num)]
      linarith
    have h2 := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h2 : α / k * κ ^ 2 / (1 - 2 * (2 * α)) ≤ 3 * α * (walkSum e n : ℝ) ^ 2 / (4 * n) := by
    have e1 : α / k * κ ^ 2 / (1 - 2 * (2 * α)) =
        α * (walkSum e n : ℝ) ^ 2 * k / (n ^ 2 * (1 - 2 * (2 * α))) := by
      rw [hκ]; field_simp
    rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    have hQ : 0 ≤ α * (walkSum e n : ℝ) ^ 2 := by positivity
    have hb : 4 * (k : ℝ) * n ≤ 3 * n ^ 2 * (1 - 2 * (2 * α)) := by nlinarith
    nlinarith [mul_nonneg hQ (sub_nonneg.2 hb)]
  calc (√(1 - 2 * (2 * α)))⁻¹ * Real.exp (α / k * κ ^ 2 / (1 - 2 * (2 * α)))
      ≤ Real.exp 1 * Real.exp (3 * α * (walkSum e n : ℝ) ^ 2 / (4 * n)) :=
        mul_le_mul h1 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]

end Lemma35

section Combinatorics

variable {n : ℕ}

theorem sum_pairD_sq (e : Fin n → Bool) {k : ℕ} (hk : k ≤ n) (hn : 0 < n)
    (π : Equiv.Perm (Fin n)) :
    ∑ p : ↥(pairs n k), (2 / (n : ℝ)) * pairD e p.1 π ^ 2 =
      ((k : ℝ) * ((n : ℝ) - k) - (walkSum (fun j => e (π j)) k : ℝ) *
        ((walkSum e n : ℝ) - (walkSum (fun j => e (π j)) k : ℝ))) / n := by
  rw [sum_pairs (fun p => (2 / (n : ℝ)) * pairD e p π ^ 2)]
  have h1 : ∀ i j : Fin n, (2 / (n : ℝ)) * pairD e (i, j) π ^ 2 =
      (1 / n) * (1 - ((sgn (e (π i)) : ℤ) : ℝ) * ((sgn (e (π j)) : ℤ) : ℝ)) := by
    intro i j
    simp only [pairD]
    have hi := sgn_sq (e (π i))
    have hj := sgn_sq (e (π j))
    field_simp
    nlinarith [hi, hj]
  simp only [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    card_hi hk, card_lo hk, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsum := sum_lo_add_sum_hi k (fun j => ((sgn (e (π j)) : ℤ) : ℝ))
  rw [sum_sgn_perm] at hsum
  rw [walkSum_cast (fun j => e (π j)) k]
  have : ∑ j ∈ hi n k, ((sgn (e (π j)) : ℤ) : ℝ) =
      (walkSum e n : ℝ) - ∑ j ∈ lo n k, ((sgn (e (π j)) : ℤ) : ℝ) := by linarith
  rw [this, Nat.cast_sub hk]
  ring

theorem abs_sub_walkSum_le (e : Fin n → Bool) {k : ℕ} (hk : k ≤ n) (π : Equiv.Perm (Fin n)) :
    |(walkSum e n : ℝ) - (walkSum (fun j => e (π j)) k : ℝ)| ≤ (n : ℝ) - k := by
  have hsum := sum_lo_add_sum_hi k (fun j => ((sgn (e (π j)) : ℤ) : ℝ))
  rw [sum_sgn_perm] at hsum
  rw [walkSum_cast (fun j => e (π j)) k]
  have : (walkSum e n : ℝ) - ∑ j ∈ lo n k, ((sgn (e (π j)) : ℤ) : ℝ) =
      ∑ j ∈ hi n k, ((sgn (e (π j)) : ℤ) : ℝ) := by linarith
  rw [this]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ j ∈ hi n k, |((sgn (e (π j)) : ℤ) : ℝ)| ≤ 1 := fun j _ => by
    rcases sgn_cases (e (π j)) with h | h <;> simp [h]
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, card_hi hk, nsmul_eq_mul, Nat.cast_sub hk]
  simp

end Combinatorics

/-! Auxiliary real and ENNReal inequalities. -/

section Aux

theorem sq_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) :
    (∫⁻ ω, f ω ∂P) ^ 2 ≤ ∫⁻ ω, f ω ^ 2 ∂P := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P (p := 2) (q := 2) (by
    exact Real.HolderConjugate.two_two) hf (g := fun _ => 1) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ, mul_one,
    one_div] at h
  have h2 : (∫⁻ ω, f ω ^ (2 : ℝ) ∂P) = ∫⁻ ω, f ω ^ 2 ∂P := by
    refine lintegral_congr fun ω => ?_
    exact_mod_cast ENNReal.rpow_natCast (f ω) 2
  rw [h2] at h
  calc (∫⁻ ω, f ω ∂P) ^ 2 ≤ ((∫⁻ ω, f ω ^ 2 ∂P) ^ (2⁻¹ : ℝ)) ^ 2 := by gcongr
    _ = ∫⁻ ω, f ω ^ 2 ∂P := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num


theorem T_bound_real {n k Sk Sn s : ℝ} (hn : 3 ≤ n) (hk1 : n ≤ 3 * k) (hk2 : 3 * k ≤ 2 * n)
    (hD : |Sn - Sk| ≤ n - k) (hs : |s| ≤ 1) :
    (-(Sk * (Sn - Sk)) / n - (Sk - k * Sn / n) * s + (1 - s ^ 2) / 2) ^ 2 /
        (k * (n - k) / n) ≤ 60 * (Sk ^ 2 / k + Sn ^ 2 / n + 1) := by
  have hn0 : 0 < n := by linarith
  have hk0 : 0 < k := by linarith
  have hkn : k ≤ n := by linarith
  have hkn0 : 0 < n - k := by linarith
  set x : ℝ := -(Sk * (Sn - Sk)) / n - (Sk - k * Sn / n) * s + (1 - s ^ 2) / 2 with hx
  have hSk0 := abs_nonneg Sk
  have hSn0 := abs_nonneg Sn
  have hx1 : |Sk * (Sn - Sk) / n| ≤ |Sk| := by
    rw [abs_div, abs_mul, abs_of_pos hn0, div_le_iff₀ hn0]
    calc |Sk| * |Sn - Sk| ≤ |Sk| * (n - k) := mul_le_mul_of_nonneg_left hD hSk0
      _ ≤ |Sk| * n := by gcongr; linarith
  have hV : |Sk - k * Sn / n| ≤ |Sk| + (2 / 3) * |Sn| := by
    refine (abs_sub _ _).trans ?_
    have : |k * Sn / n| ≤ (2 / 3) * |Sn| := by
      rw [abs_div, abs_mul, abs_of_pos hk0, abs_of_pos hn0, div_le_iff₀ hn0]
      nlinarith
    linarith
  have hx2 : |(Sk - k * Sn / n) * s| ≤ |Sk| + (2 / 3) * |Sn| := by
    rw [abs_mul]
    calc |Sk - k * Sn / n| * |s| ≤ |Sk - k * Sn / n| * 1 :=
          mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      _ ≤ _ := by linarith
  have hx3 : |(1 - s ^ 2) / 2| ≤ 1 / 2 := by
    have : s ^ 2 ≤ 1 := by nlinarith [abs_le.1 hs]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
  have hxB : |x| ≤ 2 * |Sk| + (2 / 3) * |Sn| + 1 / 2 := by
    have e : x = -(Sk * (Sn - Sk) / n) - (Sk - k * Sn / n) * s + (1 - s ^ 2) / 2 := by
      rw [hx]; ring
    rw [e]
    calc _ ≤ |-(Sk * (Sn - Sk) / n) - (Sk - k * Sn / n) * s| + |(1 - s ^ 2) / 2| := abs_add_le _ _
      _ ≤ (|Sk * (Sn - Sk) / n| + |(Sk - k * Sn / n) * s|) + |(1 - s ^ 2) / 2| := by
          gcongr
          refine (abs_sub _ _).trans ?_
          rw [abs_neg]
      _ ≤ _ := by linarith
  have hx2' : x ^ 2 ≤ 3 * (4 * Sk ^ 2 + (4 / 9) * Sn ^ 2 + 1 / 4) := by
    have h1 : x ^ 2 ≤ (2 * |Sk| + (2 / 3) * |Sn| + 1 / 2) ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) hxB 2
    have h2 : (2 * |Sk| + (2 / 3) * |Sn| + 1 / 2) ^ 2 ≤
        3 * ((2 * |Sk|) ^ 2 + ((2 / 3) * |Sn|) ^ 2 + (1 / 2) ^ 2) := by
      nlinarith [sq_nonneg (2 * |Sk| - (2 / 3) * |Sn|), sq_nonneg (2 * |Sk| - 1 / 2),
        sq_nonneg ((2 / 3) * |Sn| - 1 / 2)]
    have h3 : (2 * |Sk|) ^ 2 = 4 * Sk ^ 2 := by rw [mul_pow, sq_abs]; ring
    have h4 : ((2 / 3) * |Sn|) ^ 2 = (4 / 9) * Sn ^ 2 := by rw [mul_pow, sq_abs]; ring
    nlinarith
  have hσ : 2 * n / 9 ≤ k * (n - k) / n := by
    rw [le_div_iff₀ hn0]
    nlinarith [mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 hk2)]
  have hσ0 : 0 < 2 * n / 9 := by positivity
  calc x ^ 2 / (k * (n - k) / n) ≤ x ^ 2 / (2 * n / 9) :=
        div_le_div_of_nonneg_left (sq_nonneg x) hσ0 hσ
    _ ≤ (3 * (4 * Sk ^ 2 + (4 / 9) * Sn ^ 2 + 1 / 4)) / (2 * n / 9) :=
        div_le_div_of_nonneg_right hx2' hσ0.le
    _ = 54 * (Sk ^ 2 / n) + 6 * (Sn ^ 2 / n) + 27 / (8 * n) := by field_simp; ring
    _ ≤ 60 * (Sk ^ 2 / k + Sn ^ 2 / n + 1) := by
        have h1 : Sk ^ 2 / n ≤ Sk ^ 2 / k := div_le_div_of_nonneg_left (sq_nonneg _) hk0 hkn
        have h2 : 27 / (8 * n) ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        have h3 : 0 ≤ Sn ^ 2 / n := by positivity
        have h4 : 0 ≤ Sk ^ 2 / k := by positivity
        nlinarith

end Aux

section Main

variable {n : ℕ}

theorem exponent_bound (e : Fin n → Bool) {k : ℕ} (hn : 3 ≤ n) (hk1 : n ≤ 3 * k)
    (hk2 : 3 * k ≤ 2 * n) (θ' : ℝ) (π : Equiv.Perm (Fin n)) (y : ℝ) :
    2 * θ' ^ 2 * ((∑ p : ↥(pairs n k), (2 / (n : ℝ)) * pairD e p.1 π ^ 2 -
        permW e k π * clampY y + (1 - clampY y ^ 2) / 2) - (k : ℝ) * ((n : ℝ) - k) / n) ^ 2 /
      ((k : ℝ) * ((n : ℝ) - k) / n) ≤
    120 * θ' ^ 2 * ((walkSum (fun j => e (π j)) k : ℝ) ^ 2 / k + (walkSum e n : ℝ) ^ 2 / n + 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkn : k ≤ n := by omega
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1' : (n : ℝ) ≤ 3 * k := by exact_mod_cast hk1
  have hk2' : 3 * (k : ℝ) ≤ 2 * n := by exact_mod_cast hk2
  rw [sum_pairD_sq e hkn (by omega) π]
  have hb := T_bound_real (n := (n : ℝ)) (k := (k : ℝ)) (Sk := (walkSum (fun j => e (π j)) k : ℝ))
    (Sn := (walkSum e n : ℝ)) (s := clampY y) hn3 hk1' hk2'
    (abs_sub_walkSum_le e hkn π) (abs_clampY_le y)
  have e1 : ((k : ℝ) * ((n : ℝ) - k) - (walkSum (fun j => e (π j)) k : ℝ) *
        ((walkSum e n : ℝ) - (walkSum (fun j => e (π j)) k : ℝ))) / n -
      permW e k π * clampY y + (1 - clampY y ^ 2) / 2 - (k : ℝ) * ((n : ℝ) - k) / n =
      -((walkSum (fun j => e (π j)) k : ℝ) * ((walkSum e n : ℝ) -
        (walkSum (fun j => e (π j)) k : ℝ))) / n -
      ((walkSum (fun j => e (π j)) k : ℝ) - k * (walkSum e n : ℝ) / n) * clampY y +
        (1 - clampY y ^ 2) / 2 := by
    unfold permW; field_simp; ring
  rw [e1, mul_div_assoc]
  calc 2 * θ' ^ 2 * (_ ^ 2 / ((k : ℝ) * ((n : ℝ) - k) / n)) ≤ 2 * θ' ^ 2 * (60 *
        ((walkSum (fun j => e (π j)) k : ℝ) ^ 2 / k + (walkSum e n : ℝ) ^ 2 / n + 1)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

end Main

section Cond

/-- **Chatterjee, Thm 3.2.** The (centered) partial sum `W_k = S_k - k S_n / n` of a uniformly
permuted fixed `±1` sequence can be coupled with `Z ~ N(0, k(n-k)/n)` so that
`E exp(θ |W_k - Z|) ≤ exp(1 + c θ² S_n² / n)` for `0 < θ ≤ θ₀`, universal `c > 1`, `θ₀ > 0`, and
`n/3 ≤ k ≤ 2n/3`. -/
theorem tusnady_cond : ∃ c θ₀ : ℝ, 1 < c ∧ 0 < θ₀ ∧ ∀ (n : ℕ) (e : Fin n → Bool) (k : ℕ),
    3 ≤ n → n ≤ 3 * k → 3 * k ≤ 2 * n →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (π : Ω → Equiv.Perm (Fin n))
      (Z : Ω → ℝ),
      IsProbabilityMeasure P ∧
      HasLaw π (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) P ∧
      HasLaw Z (gaussianReal 0 (((k : ℝ) * (n - k) / n).toNNReal)) P ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |(walkSum (fun j => e (π ω j)) k : ℝ) -
            (k : ℝ) * (walkSum e n) / n - Z ω|)) ∂P ≤
          ENNReal.ofReal (Real.exp (1 + c * θ ^ 2 * (walkSum e n : ℝ) ^ 2 / n)) := by
  refine ⟨420, 1 / 1000, by norm_num, by norm_num, fun n e k hn hk1 hk2 => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkn : k < n := by omega
  have hkn0 : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    linarith
  set σ2 : ℝ := (k : ℝ) * ((n : ℝ) - k) / n with hσ2
  have hσ20 : 0 < σ2 := by positivity
  set σ : ℝ := √σ2 with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hσ20
  have hσσ : σ ^ 2 = σ2 := Real.sq_sqrt hσ20.le
  obtain ⟨Ω, mΩ, P, a, Z, hP, ha, hZ, hbd⟩ := exists_coupling_of_pairs
    (A := Equiv.Perm (Fin n)) (ι := ↥(pairs n k)) (uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))
    (fun π => uniformOn_univ_real_singleton π) (fun _ => 2 / (n : ℝ))
    (fun p π => pairD e p.1 π) (fun p => pairFlip p.1) (permW e k)
    (fun π => permW_eq_sum_pairs e (by omega) (by omega) π)
    (fun p => pairFlip_involutive p.1) (fun p π => pairD_cases e p.1 π)
    (fun p π => by
      refine pairD_flip e ?_ π
      have a : p.1.1.val < k := by simpa [lo] using (Finset.mem_product.1 p.2).1
      have b : k ≤ p.1.2.val := by simpa [hi] using (Finset.mem_product.1 p.2).2
      intro h; rw [h] at a; omega)
    (fun p π => permW_flip e p.2 π) σ hσ0
  refine ⟨Ω, mΩ, P, a, Z, hP, ha, ?_, ?_⟩
  · rw [hσσ] at hZ; exact hZ
  intro θ hθ hθ0
  set Sn : ℝ := (walkSum e n : ℝ) with hSn
  set I : ℝ → ℝ≥0∞ := fun t => ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |permW e k (a ω) - Z ω|)) ∂P
    with hI
  have hgoal : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |(walkSum (fun j => e (a ω j)) k : ℝ) -
      (k : ℝ) * (walkSum e n) / n - Z ω|)) ∂P = I θ := rfl
  rw [hgoal]
  -- measurability
  have hWm : AEMeasurable (fun ω => permW e k (a ω)) P :=
    (measurable_finite_domain (permW e k)).comp_aemeasurable ha.aemeasurable
  have hfm : ∀ t : ℝ, AEMeasurable
      (fun ω => ENNReal.ofReal (Real.exp (t * |permW e k (a ω) - Z ω|))) P := fun t =>
    (ENNReal.measurable_ofReal.comp Real.measurable_exp).comp_aemeasurable
      ((measurable_const.mul measurable_id).comp_aemeasurable
        (continuous_abs.measurable.comp_aemeasurable (hWm.sub hZ.aemeasurable)))
  -- Jensen
  have hJ : I θ ^ 2 ≤ I (2 * θ) := by
    refine (sq_lintegral_le P (hfm θ)).trans (le_of_eq ?_)
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    push_cast; ring
  have hb := hbd (2 * θ) (by positivity)
  set α : ℝ := 480 * θ ^ 2 with hα
  have hα1 : α ≤ 1 / 36 := by rw [hα]; nlinarith
  have hα0 : 0 ≤ α := by positivity
  have hpt : ∀ p : Equiv.Perm (Fin n) × ℝ, ENNReal.ofReal (Real.exp (2 * (2 * θ) ^ 2 *
      (∑ i : ↥(pairs n k), 2 / (n : ℝ) * pairD e (↑i) p.1 ^ 2 - permW e k p.1 * clampY p.2 +
        (1 - clampY p.2 ^ 2) / 2 - σ ^ 2) ^ 2 / σ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (α * (walkSum (fun j => e (p.1 j)) k : ℝ) ^ 2 / k)) *
        ENNReal.ofReal (Real.exp (α * Sn ^ 2 / n + α)) := by
    intro p
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [hσσ]
    have := exponent_bound e hn hk1 hk2 (2 * θ) p.1 p.2
    refine this.trans (le_of_eq ?_)
    rw [hα, hSn]; ring
  set G : Equiv.Perm (Fin n) → ℝ≥0∞ := fun π =>
    ENNReal.ofReal (Real.exp (α * (walkSum (fun j => e (π j)) k : ℝ) ^ 2 / k)) with hG
  have hGm : Measurable fun p : Equiv.Perm (Fin n) × ℝ => G p.1 :=
    (measurable_finite_domain G).comp measurable_fst
  have hJ1 : ∫⁻ p : Equiv.Perm (Fin n) × ℝ, ENNReal.ofReal (Real.exp (2 * (2 * θ) ^ 2 *
      (∑ i : ↥(pairs n k), 2 / (n : ℝ) * pairD e (↑i) p.1 ^ 2 - permW e k p.1 * clampY p.2 +
        (1 - clampY p.2 ^ 2) / 2 - σ ^ 2) ^ 2 / σ ^ 2))
      ∂((uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).prod uniformSymm) ≤
      (∫⁻ π, G π ∂(uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))) *
        ENNReal.ofReal (Real.exp (α * Sn ^ 2 / n + α)) := by
    calc _ ≤ ∫⁻ p : Equiv.Perm (Fin n) × ℝ, G p.1 * ENNReal.ofReal (Real.exp (α * Sn ^ 2 / n + α))
          ∂((uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).prod uniformSymm) :=
          lintegral_mono hpt
      _ = (∫⁻ p : Equiv.Perm (Fin n) × ℝ, G p.1
            ∂((uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).prod uniformSymm)) *
          ENNReal.ofReal (Real.exp (α * Sn ^ 2 / n + α)) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = _ := by
          congr 1
          rw [lintegral_prod _ hGm.aemeasurable]
          simp
  have hG35 : ∫⁻ π, G π ∂(uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) ≤
      ENNReal.ofReal (Real.exp (1 + 3 * α * Sn ^ 2 / (4 * n))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (Filter.Eventually.of_forall fun π => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (integral_exp_sq_walk_perm_le e hk2 hα0 hα1)
  have hJbd : ∫⁻ p : Equiv.Perm (Fin n) × ℝ, ENNReal.ofReal (Real.exp (2 * (2 * θ) ^ 2 *
      (∑ i : ↥(pairs n k), 2 / (n : ℝ) * pairD e (↑i) p.1 ^ 2 - permW e k p.1 * clampY p.2 +
        (1 - clampY p.2 ^ 2) / 2 - σ ^ 2) ^ 2 / σ ^ 2))
      ∂((uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).prod uniformSymm) ≤
      ENNReal.ofReal (Real.exp (1 + 480 * θ ^ 2 + 840 * θ ^ 2 * Sn ^ 2 / n)) := by
    refine hJ1.trans ?_
    calc (∫⁻ π, G π ∂(uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))) *
          ENNReal.ofReal (Real.exp (α * Sn ^ 2 / n + α)) ≤
        ENNReal.ofReal (Real.exp (1 + 3 * α * Sn ^ 2 / (4 * n))) *
          ENNReal.ofReal (Real.exp (α * Sn ^ 2 / n + α)) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2
          rw [hα]; field_simp; ring
  have hX : 0 ≤ 840 * θ ^ 2 * Sn ^ 2 / n := by positivity
  set X : ℝ := 840 * θ ^ 2 * Sn ^ 2 / n with hXdef
  have ht : 2 * θ + 480 * θ ^ 2 ≤ 1 / 10 := by nlinarith
  have hexp : 2 * Real.exp (2 * θ + 480 * θ ^ 2) ≤ Real.exp 1 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (x := 1 - (2 * θ + 480 * θ ^ 2)) (by linarith)
    have h2 : Real.exp 1 = Real.exp (2 * θ + 480 * θ ^ 2) * Real.exp (1 - (2 * θ + 480 * θ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    have h3 : 2 ≤ Real.exp (1 - (2 * θ + 480 * θ ^ 2)) := by
      refine le_trans ?_ h1
      nlinarith
    nlinarith [Real.exp_pos (2 * θ + 480 * θ ^ 2)]
  have hkey : Real.exp (2 * θ) * (2 * Real.exp (1 + 480 * θ ^ 2 + X)) ≤ Real.exp (2 + X) := by
    have e1 : Real.exp (2 * θ) * (2 * Real.exp (1 + 480 * θ ^ 2 + X)) =
        (2 * Real.exp (2 * θ + 480 * θ ^ 2)) * Real.exp (1 + X) := by
      rw [show 1 + 480 * θ ^ 2 + X = (480 * θ ^ 2) + (1 + X) by ring, Real.exp_add (480 * θ ^ 2),
        Real.exp_add (2 * θ)]
      ring
    have e2 : Real.exp (2 + X) = Real.exp 1 * Real.exp (1 + X) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  have hsq : I θ ^ 2 ≤ ENNReal.ofReal (Real.exp (1 + 420 * θ ^ 2 * Sn ^ 2 / n)) ^ 2 := by
    calc I θ ^ 2 ≤ I (2 * θ) := hJ
      _ ≤ ENNReal.ofReal (Real.exp (2 * θ)) * (2 * ∫⁻ p : Equiv.Perm (Fin n) × ℝ,
          ENNReal.ofReal (Real.exp (2 * (2 * θ) ^ 2 *
            (∑ i : ↥(pairs n k), 2 / (n : ℝ) * pairD e (↑i) p.1 ^ 2 - permW e k p.1 * clampY p.2 +
              (1 - clampY p.2 ^ 2) / 2 - σ ^ 2) ^ 2 / σ ^ 2))
            ∂((uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).prod uniformSymm)) := hb
      _ ≤ ENNReal.ofReal (Real.exp (2 * θ)) *
          (2 * ENNReal.ofReal (Real.exp (1 + 480 * θ ^ 2 + X))) := by
          gcongr
      _ = ENNReal.ofReal (Real.exp (2 * θ) * (2 * Real.exp (1 + 480 * θ ^ 2 + X))) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (by norm_num)]
          simp
      _ ≤ ENNReal.ofReal (Real.exp (2 + X)) := ENNReal.ofReal_le_ofReal hkey
      _ = _ := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
          congr 2
          rw [hXdef]; push_cast; ring
  exact (ENNReal.pow_le_pow_left_iff (by norm_num)).1 hsq

end Cond

end

end DirectedUST.Infrastructure.KMT
