module

public import DirectedUST.Infrastructure.KMT.Glue
public import DirectedUST.Infrastructure.KMT.BridgeGaussian
public import DirectedUST.Infrastructure.KMT.PinnedWalk

/-!
# Analytic ingredients for the bridge coupling (KM3)

Source: S. Chatterjee, arXiv:0711.0501v3, §4, proof of Thm 4.1, step 3.

* `walkDev n a p = max_{i ≤ n} |s_i - i a / n - z_i|`.
* `walkDev_glue_le`: the max-decomposition inequality `\eqref{maxineq}`,
  `max_i |W_i - Y_i| ≤ max{T_L, T_R} + T`, for the glued walk and glued bridge.
* `lintegral_exp_add_le`: the Cauchy–Schwarz step for exponential moments.
* `lintegral_exp_sq_walk_perm_le`, `lintegral_exp_sq_walk_perm_tail_le`: Lemma 3.5 for `S_k` and,
  "by the symmetry of the situation", for the tail `S_n - S_k` (reversed permutation).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

/-- The deviation `max_{i ≤ n} |s_i - i a / n - z_i|` of a walk from the bridge. -/
noncomputable def walkDev (n : ℕ) (a : ℤ) (p : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) =>
    |(p.1 i : ℝ) - (i.val : ℝ) * (a : ℝ) / n - p.2 i|

theorem abs_le_walkDev {n : ℕ} {a : ℤ} (p : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) (i : Fin (n + 1)) :
    |(p.1 i : ℝ) - (i.val : ℝ) * (a : ℝ) / n - p.2 i| ≤ walkDev n a p :=
  Finset.le_sup' (fun i : Fin (n + 1) => |(p.1 i : ℝ) - (i.val : ℝ) * (a : ℝ) / n - p.2 i|)
    (Finset.mem_univ i)

theorem walkDev_nonneg {n : ℕ} {a : ℤ} (p : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) :
    0 ≤ walkDev n a p := (abs_nonneg _).trans (abs_le_walkDev p 0)

theorem walkDev_le_iff {n : ℕ} {a : ℤ} (p : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) {M : ℝ} :
    walkDev n a p ≤ M ↔ ∀ i : Fin (n + 1), |(p.1 i : ℝ) - (i.val : ℝ) * (a : ℝ) / n - p.2 i| ≤ M := by
  unfold walkDev
  rw [Finset.sup'_le_iff]
  simp

theorem measurable_walkDev (n : ℕ) (a : ℤ) : Measurable (walkDev n a) := by
  have e : walkDev n a = Finset.univ.sup' Finset.univ_nonempty
      (fun (i : Fin (n + 1)) (p : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ)) =>
        |(p.1 i : ℝ) - (i.val : ℝ) * (a : ℝ) / n - p.2 i|) := by
    funext p; simp [walkDev, Finset.sup'_apply]
  rw [e]
  refine Finset.measurable_sup' _ fun i _ => ?_
  have h1 : Measurable fun p : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ) => ((p.1 i : ℤ) : ℝ) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp ((measurable_pi_apply i).comp measurable_fst)
  have h2 : Measurable fun p : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℝ) => p.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  exact continuous_abs.measurable.comp ((h1.sub measurable_const).sub h2)

/-- The max-decomposition inequality `max_i |W_i - Y_i| ≤ max{T_L, T_R} + T`. -/
theorem walkDev_glue_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (a s : ℤ) (z : ℝ)
    (w : Fin (k + 1) → ℤ) (v : Fin (k + 1) → ℝ) (w' : Fin (n - k + 1) → ℤ)
    (v' : Fin (n - k + 1) → ℝ) :
    walkDev n a (concatWalk hkn.le w s w', glueVec n k (z, (v, v'))) ≤
      max (walkDev k s (w, v)) (walkDev (n - k) (a - s) (w', v')) +
        |(s : ℝ) - (k : ℝ) * a / n - z| := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hkn.le
  have hnk0 : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    linarith
  rw [walkDev_le_iff]
  intro i
  set T := |(s : ℝ) - (k : ℝ) * a / n - z| with hT
  have hT0 : 0 ≤ T := abs_nonneg _
  by_cases hi : i.val ≤ k
  · have hL := abs_le_walkDev (a := s) (w, v) ⟨i.val, by omega⟩
    simp only [concatWalk, glueVec, glueLeft, glueRight, glueCoeff, hi, ↓reduceDIte, ↓reduceIte]
    simp only [Fin.val_mk] at hL
    set x : ℝ := (w ⟨i.val, by omega⟩ : ℝ) - (i.val : ℝ) * (s : ℝ) / k - v ⟨i.val, by omega⟩ with hx
    have hE : (w ⟨i.val, by omega⟩ : ℝ) - (i.val : ℝ) * (a : ℝ) / n -
        ((i.val : ℝ) / k * z + (v ⟨i.val, by omega⟩ + 0)) =
        x + (i.val : ℝ) / k * ((s : ℝ) - (k : ℝ) * a / n - z) := by
      rw [hx]; field_simp; ring
    rw [hE]
    have hik : (i.val : ℝ) / k ≤ 1 := by
      rw [div_le_one hk0]; exact_mod_cast hi
    have hik0 : 0 ≤ (i.val : ℝ) / k := by positivity
    calc |x + (i.val : ℝ) / k * ((s : ℝ) - (k : ℝ) * a / n - z)|
        ≤ |x| + |(i.val : ℝ) / k * ((s : ℝ) - (k : ℝ) * a / n - z)| := abs_add_le _ _
      _ = |x| + (i.val : ℝ) / k * T := by rw [abs_mul, abs_of_nonneg hik0]
      _ ≤ walkDev k s (w, v) + 1 * T := by
          gcongr
      _ ≤ _ := by
          rw [one_mul]
          gcongr
          exact le_max_left _ _
  · have hL := abs_le_walkDev (a := a - s) (w', v') ⟨i.val - k, by omega⟩
    simp only [concatWalk, glueVec, glueLeft, glueRight, glueCoeff, hi, ↓reduceDIte, ↓reduceIte]
    simp only [Fin.val_mk, hnk] at hL
    set x : ℝ := (w' ⟨i.val - k, by omega⟩ : ℝ) - ((i.val - k : ℕ) : ℝ) * ((a - s : ℤ) : ℝ) /
      ((n : ℝ) - k) - v' ⟨i.val - k, by omega⟩ with hx
    have hik : k ≤ i.val := by omega
    have hE : ((s + w' ⟨i.val - k, by omega⟩ : ℤ) : ℝ) - (i.val : ℝ) * (a : ℝ) / n -
        (((n : ℝ) - i.val) / ((n : ℝ) - k) * z + (0 + v' ⟨i.val - k, by omega⟩)) =
        x + ((n : ℝ) - i.val) / ((n : ℝ) - k) * ((s : ℝ) - (k : ℝ) * a / n - z) := by
      rw [hx, Nat.cast_sub hik]; push_cast; field_simp; ring
    rw [hE]
    have hi1 : i.val ≤ n := by omega
    have hc1 : ((n : ℝ) - i.val) / ((n : ℝ) - k) ≤ 1 := by
      rw [div_le_one hnk0]
      have : (k : ℝ) ≤ i.val := by exact_mod_cast hik
      linarith
    have hc0 : 0 ≤ ((n : ℝ) - i.val) / ((n : ℝ) - k) := by
      have : (i.val : ℝ) ≤ n := by exact_mod_cast hi1
      apply div_nonneg <;> linarith
    calc |x + ((n : ℝ) - i.val) / ((n : ℝ) - k) * ((s : ℝ) - (k : ℝ) * a / n - z)|
        ≤ |x| + |((n : ℝ) - i.val) / ((n : ℝ) - k) * ((s : ℝ) - (k : ℝ) * a / n - z)| :=
          abs_add_le _ _
      _ = |x| + ((n : ℝ) - i.val) / ((n : ℝ) - k) * T := by rw [abs_mul, abs_of_nonneg hc0]
      _ ≤ walkDev (n - k) (a - s) (w', v') + 1 * T := by gcongr
      _ ≤ _ := by
          rw [one_mul]
          gcongr
          exact le_max_right _ _

section CauchySchwarz

theorem ofReal_exp_rpow_two (f : ℝ) :
    ENNReal.ofReal (Real.exp f) ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (2 * f)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos f).le (by norm_num), Real.rpow_two,
    ← Real.exp_nat_mul]
  norm_num

theorem ofReal_exp_rpow_half (A : ℝ) :
    ENNReal.ofReal (Real.exp A) ^ (1 / (2 : ℝ)) = ENNReal.ofReal (Real.exp (A / 2)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos A).le (by norm_num), ← Real.exp_mul]
  congr 2; ring

/-- Cauchy–Schwarz for exponential moments. -/
theorem lintegral_exp_add_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) {A B : ℝ}
    (hA : ∫⁻ x, ENNReal.ofReal (Real.exp (2 * f x)) ∂μ ≤ ENNReal.ofReal (Real.exp A))
    (hB : ∫⁻ x, ENNReal.ofReal (Real.exp (2 * g x)) ∂μ ≤ ENNReal.ofReal (Real.exp B)) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (f x + g x)) ∂μ ≤ ENNReal.ofReal (Real.exp ((A + B) / 2)) := by
  have h1 : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (f x))) μ :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hf)).aemeasurable
  have h2 : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (g x))) μ :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hg)).aemeasurable
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.two_two) h1 h2
  have e1 : ∀ x, ENNReal.ofReal (Real.exp (f x + g x)) =
      ENNReal.ofReal (Real.exp (f x)) * ENNReal.ofReal (Real.exp (g x)) := fun x => by
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp only [e1]
  refine hH.trans ?_
  simp only [ofReal_exp_rpow_two]
  calc _ ≤ ENNReal.ofReal (Real.exp A) ^ (1 / (2 : ℝ)) * ENNReal.ofReal (Real.exp B) ^ (1 / (2 : ℝ)) := by
        gcongr
    _ = _ := by
        rw [ofReal_exp_rpow_half, ofReal_exp_rpow_half, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add]
        congr 2; ring

end CauchySchwarz

section Lemma35Forms

variable {n : ℕ}

theorem lintegral_perm_eq_integral {F : Equiv.Perm (Fin n) → ℝ} (hF : ∀ π, 0 ≤ F π) :
    ∫⁻ π, ENNReal.ofReal (F π) ∂(uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) =
      ENNReal.ofReal (∫ π, F π ∂(uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))) := by
  rw [ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (Filter.Eventually.of_forall hF)]

/-- Lemma 3.5 in `lintegral` form. -/
theorem lintegral_exp_sq_walk_perm_le (e : Fin n → Bool) {k : ℕ} (hk : 3 * k ≤ 2 * n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ 1 / 36) :
    ∫⁻ π, ENNReal.ofReal (Real.exp (α * (walkSum (fun j => e (π j)) k : ℝ) ^ 2 / k))
        ∂(uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) ≤
      ENNReal.ofReal (Real.exp (1 + 3 * α * (walkSum e n : ℝ) ^ 2 / (4 * n))) := by
  rw [lintegral_perm_eq_integral (fun π => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (integral_exp_sq_walk_perm_le e hk hα0 hα)

theorem walkSum_rev (e : Fin n → Bool) (π : Equiv.Perm (Fin n)) (k : ℕ) :
    walkSum (fun j => e (π (Fin.revPerm j))) (n - k) =
      walkSum e n - walkSum (fun j => e (π j)) k := by
  classical
  have h1 : walkSum (fun j => e (π (Fin.revPerm j))) (n - k) =
      ∑ i : Fin n with k ≤ i.val, sgn (e (π i)) := by
    unfold walkSum
    refine Finset.sum_equiv Fin.revPerm (fun j => ?_) (fun j _ => rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.val_rev]
    have := j.isLt
    omega
  have h2 : walkSum e n = walkSum (fun j => e (π j)) n := (walkSum_perm e π).symm
  rw [h1, h2]
  have h3 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun i : Fin n => k ≤ i.val) (fun i => sgn (e (π i)))
  have h4 : walkSum (fun j => e (π j)) n = ∑ i : Fin n, sgn (e (π i)) := walkSum_univ _
  have h5 : walkSum (fun j => e (π j)) k = ∑ i : Fin n with ¬ k ≤ i.val, sgn (e (π i)) := by
    unfold walkSum
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i; simp
  rw [h4, h5, ← h3]; ring

/-- Lemma 3.5 for the tail `S_n - S_k` (apply Lemma 3.5 to the reversed permuted sequence). -/
theorem lintegral_exp_sq_walk_perm_tail_le (e : Fin n → Bool) {k : ℕ} (hk : n ≤ 3 * k) (hkn : k ≤ n)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 36) :
    ∫⁻ π, ENNReal.ofReal (Real.exp (α * ((walkSum e n : ℝ) -
        (walkSum (fun j => e (π j)) k : ℝ)) ^ 2 / ((n - k : ℕ) : ℝ)))
        ∂(uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) ≤
      ENNReal.ofReal (Real.exp (1 + 3 * α * (walkSum e n : ℝ) ^ 2 / (4 * n))) := by
  have h := lintegral_exp_sq_walk_perm_le e (k := n - k) (by omega) hα0 hα
  refine le_trans (le_of_eq ?_) h
  rw [← Finset.coe_univ, lintegral_uniformOn_finset, lintegral_uniformOn_finset]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin n)))]
  refine Finset.sum_congr rfl fun π _ => ?_
  have h := walkSum_rev e (π * (Fin.revPerm : Equiv.Perm (Fin n))) k
  have h2 : (fun j => e ((π * (Fin.revPerm : Equiv.Perm (Fin n))) (Fin.revPerm j))) =
      fun j => e (π j) := by
    funext j; simp [Equiv.Perm.mul_apply]
  rw [h2] at h
  simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp_apply] at *
  rw [h]
  push_cast
  ring_nf

end Lemma35Forms

end

end DirectedUST.Infrastructure.KMT
