module

public import DirectedUST.Internal.Section5.RecursionLaws
public import DirectedUST.Internal.Section5.FiniteMeanProb
public import DirectedUST.Internal.Section5.FiniteMeanGeo
public import DirectedUST.Frozen.Anchors.Thm_1_7_3

/-!
# Lemma 5.3: the increments `X(0) - X(-1)` and `X(1) - X(0)` have finite mean (packet FM)

The increments `D_{-j} = incr (busemannFn ω) (-j)`, `j ≥ 0`, are (under `Lemma219CI`) i.i.d. with
law `fpm`, and `D_{j+1}`, `j ≥ 0`, are i.i.d. with law `gpm`.  At the special cut vertices of
`FiniteMeanGeo` one has `B(-m) ≤ 0` and `B(m) ≤ 0` for infinitely many `m`; together with the
truncated strong law of large numbers of `FiniteMeanProb` this forces
`Σ |x| fpm x < ∞` and `Σ |y| gpm y < ∞`.  The left half uses `Thm 1.7 (4)` (`D ≤ 1`), the right half
`Thm 1.7 (3)` (exponential lower tail).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Function DirectedUST
  DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

theorem sum_incr_neg (B : ℤ → ℤ) (m : ℕ) :
    ∑ j ∈ range m, incr B (-(j : ℤ)) = B 0 - B (-(m : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [incr, Nat.cast_succ]
    have : -(m : ℤ) - 1 = -((m : ℤ) + 1) := by ring
    rw [this]; ring

theorem sum_incr_pos (B : ℤ → ℤ) (m : ℕ) :
    ∑ j ∈ range m, incr B ((j : ℤ) + 1) = B (m : ℤ) - B 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [incr, Nat.cast_succ]
    have : (m : ℤ) + 1 - 1 = m := by ring
    rw [this]; ring

theorem pairwise_indep_incr_left (CI : Lemma219CI) :
    Pairwise ((· ⟂ᵢ[walkLaw] ·) on
      fun (j : ℕ) (ω : ℕ → Step) => incr (busemannFn ω) (-(j : ℤ))) := by
  have h := (iIndepFun_incr_busemannFn_of_CI CI).precomp
    (g := fun j : ℕ => -(j : ℤ)) (fun a b hab => by simpa using hab)
  exact fun i j hij => h.indepFun hij

theorem pairwise_indep_incr_right (CI : Lemma219CI) :
    Pairwise ((· ⟂ᵢ[walkLaw] ·) on
      fun (j : ℕ) (ω : ℕ → Step) => incr (busemannFn ω) ((j : ℤ) + 1)) := by
  have h := (iIndepFun_incr_busemannFn_of_CI CI).precomp
    (g := fun j : ℕ => (j : ℤ) + 1) (fun a b hab => by simpa using hab)
  exact fun i j hij => h.indepFun hij

/-- `E|X(0) - X(-1)| < ∞` (first half of Lemma 5.3), conditional on `Lemma219CI`. -/
theorem summable_abs_mul_fpm_of_CI (CI : Lemma219CI) :
    Summable (fun x : ℤ => |(x : ℝ)| * fpm x) := by
  have h := summable_abs_mul_of_partial_sums_nonneg walkLaw
    (fun (j : ℕ) (ω : ℕ → Step) => incr (busemannFn ω) (-(j : ℤ)))
    (fun j => measurable_incr_busemannFn' _)
    (pairwise_indep_incr_left CI)
    (fun j => identDistrib_incr_busemannFn_left j)
    (by
      filter_upwards [ae_incr_busemannFn_le_one] with ω h
      exact h (-((0 : ℕ) : ℤ)) (by simp))
    (by
      filter_upwards [ae_frequently_busemannFn_left_nonpos, ae_busemannFn_zero] with ω h hz N
      obtain ⟨m, hm, hb⟩ := h N
      refine ⟨m, hm, ?_⟩
      rw [sum_incr_neg, hz]
      omega)
  refine h.congr (fun x => ?_)
  have := measureReal_incr_left 0 le_rfl x
  simp only [Nat.cast_zero, neg_zero]
  rw [this]

/-- `E|X(1) - X(0)| < ∞` (second half of Lemma 5.3), conditional on `Lemma219CI`. -/
theorem summable_abs_mul_gpm_of_CI (CI : Lemma219CI) :
    Summable (fun y : ℤ => |(y : ℝ)| * gpm y) := by
  obtain ⟨c, hc, hexp⟩ := DirectedUST.thm_1_7_3 busemannFn measurable_busemannFn
    ae_isBusemann_busemannFn
  have h := summable_abs_mul_of_partial_sums_nonpos walkLaw
    (fun (j : ℕ) (ω : ℕ → Step) => incr (busemannFn ω) ((j : ℤ) + 1))
    (fun j => measurable_incr_busemannFn' _)
    (pairwise_indep_incr_right CI)
    (fun j => by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact IdentDistrib.refl (measurable_incr_busemannFn' _).aemeasurable
      · exact identDistrib_incr_busemannFn_right j hj)
    (by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg)
        (fun n => ?_) ((Real.summable_pow_mul_exp_neg_nat_mul 1 hc))
      have hsub : {ω : ℕ → Step | incr (busemannFn ω) (((0 : ℕ) : ℤ) + 1) = -(n : ℤ)} ⊆
          {ω | ((busemannFn ω 1 - busemannFn ω 0 : ℤ) : ℝ) ≤ -(n : ℝ)} := by
        intro ω hω
        have : incr (busemannFn ω) (((0 : ℕ) : ℤ) + 1) = -(n : ℤ) := hω
        simp only [incr, Nat.cast_zero, zero_add, sub_self] at this
        simp only [Set.mem_ofPred_eq]
        have h2 : busemannFn ω 1 - busemannFn ω 0 = -(n : ℤ) := by simpa using this
        rw [h2]; simp
      have := hexp (n : ℝ) (Nat.cast_nonneg n)
      calc (n : ℝ) * walkLaw.real {ω | incr (busemannFn ω) (((0 : ℕ) : ℤ) + 1) = -(n : ℤ)}
          ≤ (n : ℝ) * Real.exp (-(c * n)) :=
            mul_le_mul_of_nonneg_left ((measureReal_mono hsub).trans this) (Nat.cast_nonneg n)
        _ = (n : ℝ) ^ 1 * Real.exp (-c * n) := by rw [pow_one]; congr 2; ring)
    (by
      filter_upwards [ae_frequently_busemannFn_right_nonpos, ae_busemannFn_zero] with ω h hz N
      obtain ⟨m, hm, -, hb⟩ := h N
      refine ⟨m, hm, ?_⟩
      rw [sum_incr_pos, hz]
      omega)
  refine h.congr (fun y => ?_)
  have := measureReal_incr_right 1 le_rfl y
  simp only [Nat.cast_zero, zero_add]
  rw [this]

/-- **Lemma 5.3** (packet FM): both increments have finite mean, conditional on the second
conjunct `Lemma219CI` of `lemma_2_19`. -/
theorem fpm_gpm_mean_of_CI (CI : Lemma219CI) :
    Summable (fun x : ℤ => |(x : ℝ)| * fpm x) ∧ Summable (fun y : ℤ => |(y : ℝ)| * gpm y) :=
  ⟨summable_abs_mul_fpm_of_CI CI, summable_abs_mul_gpm_of_CI CI⟩

end DirectedUST.Internal
