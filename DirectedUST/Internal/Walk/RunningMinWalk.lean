module

public import DirectedUST.Infrastructure.Walk.RunningMin
public import DirectedUST.Internal.Prop71.Tail
public import DirectedUST.Infrastructure.Mullin.Orientation.TimePairs
public import DirectedUST.Infrastructure.Mullin.Infinite.CutVertex
public import DirectedUST.Infrastructure.Mullin.Infinite.Prefix
public import DirectedUST.Infrastructure.Mullin.Procedure.Stacks

/-!
# Arc lengths of the prefix walk under `walkLaw` (packet S6-H)

For `ω` distributed as `walkLaw` and `xs = prefixList ω n`, the four arc lengths of `m_{0,n}` are
`σ_0 = -walkMinL xs`, `σ^R_0 = -walkMinR xs`, `σ_n = Lpos xs n - walkMinL xs`,
`σ^R_n = Rw xs n - walkMinR xs`.

* Gap (6.30): `walkLaw_neg_walkMinL_gt_le` (and `R`, and the `σ_n` versions) bound each upper tail by
  a Gaussian; `exists_arcs_le` combines them: for every `δ > 0` there is `a = a(δ)` such that for all
  `n ≥ 1` all four arcs are `≤ a √n` with probability `≥ 1 - δ`.
* Gap (6.42): `walkLaw_neg_walkMinL_lt_le` : `P[σ_0 < a √n] ≤ 10 a^{2/3}` for `0 < a ≤ 1`,
  `n ≥ a^{-4}`; `exists_neg_walkMinL_ge` is the `ε`-form.

The generic random-walk statements are in `DirectedUST.Infrastructure.Walk.RunningMin`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin DirectedUST.Internal

namespace DirectedUST.Infrastructure.Walk.RunningMin

/-- The first coordinate of the step, as a real number. -/
noncomputable def stepL (x : Step) : ℝ := ((x.vec.1 : ℤ) : ℝ)

/-- The second coordinate of the step, as a real number. -/
noncomputable def stepR (x : Step) : ℝ := ((x.vec.2 : ℤ) : ℝ)

theorem univ_step : (Finset.univ : Finset Step) = {Step.e1, Step.e2, Step.n1, Step.n2} := by decide

theorem stepL_abs (x : Step) : |stepL x| ≤ 1 := by cases x <;> simp [stepL, Step.vec]
theorem stepR_abs (x : Step) : |stepR x| ≤ 1 := by cases x <;> simp [stepR, Step.vec]
theorem stepL_neg_abs (x : Step) : |-stepL x| ≤ 1 := by simpa using stepL_abs x
theorem stepR_neg_abs (x : Step) : |-stepR x| ≤ 1 := by simpa using stepR_abs x

theorem stepL_sum : ∑ x : Step, stepL x = 0 := by
  rw [univ_step]; simp [stepL, Step.vec]
theorem stepR_sum : ∑ x : Step, stepR x = 0 := by
  rw [univ_step]; simp [stepR, Step.vec]
theorem stepL_neg_sum : ∑ x : Step, -stepL x = 0 := by simp [Finset.sum_neg_distrib, stepL_sum]
theorem stepR_neg_sum : ∑ x : Step, -stepR x = 0 := by simp [Finset.sum_neg_distrib, stepR_sum]

theorem stepL_sq : ∑ x : Step, stepL x ^ 2 = 2 := by
  rw [univ_step]; simp [stepL, Step.vec]; norm_num
theorem stepR_sq : ∑ x : Step, stepR x ^ 2 = 2 := by
  rw [univ_step]; simp [stepR, Step.vec]; norm_num
theorem stepL_neg_sq : ∑ x : Step, (-stepL x) ^ 2 = 2 := by simpa using stepL_sq
theorem stepR_neg_sq : ∑ x : Step, (-stepR x) ^ 2 = 2 := by simpa using stepR_sq

theorem coordSum_stepL (ω : ℕ → Step) (j : ℕ) :
    coordSum stepL ω j = (((walkAt ω j).1 : ℤ) : ℝ) := by
  rw [Prop35.walkAt_eq_sum]; simp [coordSum, stepL]
theorem coordSum_stepR (ω : ℕ → Step) (j : ℕ) :
    coordSum stepR ω j = (((walkAt ω j).2 : ℤ) : ℝ) := by
  rw [Prop35.walkAt_eq_sum]; simp [coordSum, stepR]
theorem coordSum_neg_stepL (ω : ℕ → Step) (j : ℕ) :
    coordSum (fun x => -stepL x) ω j = -(((walkAt ω j).1 : ℤ) : ℝ) := by
  rw [← coordSum_stepL]; simp [coordSum, Finset.sum_neg_distrib]
theorem coordSum_neg_stepR (ω : ℕ → Step) (j : ℕ) :
    coordSum (fun x => -stepR x) ω j = -(((walkAt ω j).2 : ℤ) : ℝ) := by
  rw [← coordSum_stepR]; simp [coordSum, Finset.sum_neg_distrib]

/-! ### The running minima of a prefix -/

theorem walkMinL_attained (ω : ℕ → Step) (n : ℕ) :
    ∃ j ≤ n, walkMinL (prefixList ω n) = (walkAt ω j).1 := by
  unfold walkMinL
  obtain ⟨j, hj, hjv⟩ := Finset.exists_mem_eq_inf' (s := Finset.range ((prefixList ω n).length + 1))
    ⟨0, by simp⟩ (fun j => (listWalkAt (prefixList ω n) j).1)
  rw [prefixList_length] at hj
  have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  refine ⟨j, hj', ?_⟩
  rw [hjv, listWalkAt_prefixList ω hj']

theorem walkMinL_le (ω : ℕ → Step) (n : ℕ) {j : ℕ} (hj : j ≤ n) :
    walkMinL (prefixList ω n) ≤ (walkAt ω j).1 := by
  unfold walkMinL
  rw [← listWalkAt_prefixList ω hj]
  exact Finset.inf'_le _ (by simp [prefixList_length]; omega)

theorem walkMinR_attained (ω : ℕ → Step) (n : ℕ) :
    ∃ j ≤ n, walkMinR (prefixList ω n) = (walkAt ω j).2 := by
  unfold walkMinR
  obtain ⟨j, hj, hjv⟩ := Finset.exists_mem_eq_inf' (s := Finset.range ((prefixList ω n).length + 1))
    ⟨0, by simp⟩ (fun j => (listWalkAt (prefixList ω n) j).2)
  rw [prefixList_length] at hj
  have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  refine ⟨j, hj', ?_⟩
  rw [hjv, listWalkAt_prefixList ω hj']

theorem walkMinR_le (ω : ℕ → Step) (n : ℕ) {j : ℕ} (hj : j ≤ n) :
    walkMinR (prefixList ω n) ≤ (walkAt ω j).2 := by
  unfold walkMinR
  rw [← listWalkAt_prefixList ω hj]
  exact Finset.inf'_le _ (by simp [prefixList_length]; omega)

theorem Lpos_prefixList_self (ω : ℕ → Step) (n : ℕ) :
    Lpos (prefixList ω n) n = (walkAt ω n).1 := Lpos_prefixList ω le_rfl

theorem Rw_prefixList_self (ω : ℕ → Step) (n : ℕ) :
    Rw (prefixList ω n) n = (walkAt ω n).2 := by
  unfold Rw; rw [listWalkAt_prefixList ω le_rfl]

/-! ### Upper tails of the four arc lengths -/

theorem sqrt_sq_div (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    -((a * Real.sqrt n) ^ 2) / (2 * n) = -(a ^ 2) / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_pow, Real.sq_sqrt hn'.le]; field_simp

/-- `σ_0 = -min_{k ≤ n} L(k)` exceeds `a √n` with probability at most `exp (-a²/2)`. -/
theorem walkLaw_neg_walkMinL_gt_le {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    walkLaw.real {ω | a * Real.sqrt n < (((-walkMinL (prefixList ω n) : ℤ)) : ℝ)} ≤
      Real.exp (-(a ^ 2) / 2) := by
  have h := walkLaw_exists_coordSum_ge (fun x => -stepL x) stepL_neg_abs stepL_neg_sum n
    (a := a * Real.sqrt n) (by positivity)
  rw [sqrt_sq_div a hn] at h
  refine le_trans (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)) h
  obtain ⟨j, hj, hjv⟩ := walkMinL_attained ω n
  refine ⟨j, hj, ?_⟩
  rw [coordSum_neg_stepL]
  have : (((-walkMinL (prefixList ω n) : ℤ)) : ℝ) = -(((walkAt ω j).1 : ℤ) : ℝ) := by
    rw [hjv]; push_cast; ring
  simp only [Set.mem_ofPred_eq] at hω
  linarith

/-- `σ^R_0 = -min_{k ≤ n} R(k)` exceeds `a √n` with probability at most `exp (-a²/2)`. -/
theorem walkLaw_neg_walkMinR_gt_le {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    walkLaw.real {ω | a * Real.sqrt n < (((-walkMinR (prefixList ω n) : ℤ)) : ℝ)} ≤
      Real.exp (-(a ^ 2) / 2) := by
  have h := walkLaw_exists_coordSum_ge (fun x => -stepR x) stepR_neg_abs stepR_neg_sum n
    (a := a * Real.sqrt n) (by positivity)
  rw [sqrt_sq_div a hn] at h
  refine le_trans (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)) h
  obtain ⟨j, hj, hjv⟩ := walkMinR_attained ω n
  refine ⟨j, hj, ?_⟩
  rw [coordSum_neg_stepR]
  have : (((-walkMinR (prefixList ω n) : ℤ)) : ℝ) = -(((walkAt ω j).2 : ℤ) : ℝ) := by
    rw [hjv]; push_cast; ring
  simp only [Set.mem_ofPred_eq] at hω
  linarith

/-- `L(n) ≥ a √n` with probability at most `exp (-a²/2)`. -/
theorem walkLaw_walkAt_fst_ge_le {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    walkLaw.real {ω | a * Real.sqrt n ≤ (((walkAt ω n).1 : ℤ) : ℝ)} ≤ Real.exp (-(a ^ 2) / 2) := by
  have h := walkLaw_exists_coordSum_ge stepL stepL_abs stepL_sum n
    (a := a * Real.sqrt n) (by positivity)
  rw [sqrt_sq_div a hn] at h
  refine le_trans (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)) h
  exact ⟨n, le_rfl, by rw [coordSum_stepL]; exact hω⟩

/-- `R(n) ≥ a √n` with probability at most `exp (-a²/2)`. -/
theorem walkLaw_walkAt_snd_ge_le {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    walkLaw.real {ω | a * Real.sqrt n ≤ (((walkAt ω n).2 : ℤ) : ℝ)} ≤ Real.exp (-(a ^ 2) / 2) := by
  have h := walkLaw_exists_coordSum_ge stepR stepR_abs stepR_sum n
    (a := a * Real.sqrt n) (by positivity)
  rw [sqrt_sq_div a hn] at h
  refine le_trans (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)) h
  exact ⟨n, le_rfl, by rw [coordSum_stepR]; exact hω⟩

/-- `σ_n = L(n) - min_{k ≤ n} L(k)` exceeds `a √n` with probability at most `2 exp (-a²/8)`. -/
theorem walkLaw_Lpos_sub_walkMinL_gt_le {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    walkLaw.real {ω | a * Real.sqrt n <
      (((Lpos (prefixList ω n) n - walkMinL (prefixList ω n) : ℤ)) : ℝ)} ≤
      2 * Real.exp (-(a ^ 2) / 8) := by
  have h1 := walkLaw_neg_walkMinL_gt_le hn (a := a / 2) (by positivity)
  have h2 := walkLaw_walkAt_fst_ge_le hn (a := a / 2) (by positivity)
  have e : -((a / 2) ^ 2) / 2 = -(a ^ 2) / 8 := by ring
  rw [e] at h1 h2
  have hsub : {ω : ℕ → Step | a * Real.sqrt n <
      (((Lpos (prefixList ω n) n - walkMinL (prefixList ω n) : ℤ)) : ℝ)} ⊆
      {ω | a / 2 * Real.sqrt n < (((-walkMinL (prefixList ω n) : ℤ)) : ℝ)} ∪
      {ω | a / 2 * Real.sqrt n ≤ (((walkAt ω n).1 : ℤ) : ℝ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rw [Lpos_prefixList_self] at hω
    push_cast at hω ⊢
    by_contra hcon
    rw [not_or, not_lt, not_le] at hcon
    nlinarith [hcon.1, hcon.2, Real.sqrt_nonneg (n : ℝ)]
  refine le_trans ((measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_union_le (μ := walkLaw) _ _)) ?_
  linarith

/-- `σ^R_n = R(n) - min_{k ≤ n} R(k)` exceeds `a √n` with probability at most
`2 exp (-a²/8)`. -/
theorem walkLaw_Rw_sub_walkMinR_gt_le {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    walkLaw.real {ω | a * Real.sqrt n <
      (((Rw (prefixList ω n) n - walkMinR (prefixList ω n) : ℤ)) : ℝ)} ≤
      2 * Real.exp (-(a ^ 2) / 8) := by
  have h1 := walkLaw_neg_walkMinR_gt_le hn (a := a / 2) (by positivity)
  have h2 := walkLaw_walkAt_snd_ge_le hn (a := a / 2) (by positivity)
  have e : -((a / 2) ^ 2) / 2 = -(a ^ 2) / 8 := by ring
  rw [e] at h1 h2
  have hsub : {ω : ℕ → Step | a * Real.sqrt n <
      (((Rw (prefixList ω n) n - walkMinR (prefixList ω n) : ℤ)) : ℝ)} ⊆
      {ω | a / 2 * Real.sqrt n < (((-walkMinR (prefixList ω n) : ℤ)) : ℝ)} ∪
      {ω | a / 2 * Real.sqrt n ≤ (((walkAt ω n).2 : ℤ) : ℝ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rw [Rw_prefixList_self] at hω
    push_cast at hω ⊢
    by_contra hcon
    rw [not_or, not_lt, not_le] at hcon
    nlinarith [hcon.1, hcon.2, Real.sqrt_nonneg (n : ℝ)]
  refine le_trans ((measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_union_le (μ := walkLaw) _ _)) ?_
  linarith

/-- **Gap (6.30)**: with probability at least `1 - δ`, all four arc lengths of the prefix walk are at
most `a √n`, with `a = a(δ)` independent of `n ≥ 1`. -/
theorem exists_arcs_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ ≤ walkLaw.real {ω |
        (((-walkMinL (prefixList ω n) : ℤ)) : ℝ) ≤ a * Real.sqrt n ∧
        (((-walkMinR (prefixList ω n) : ℤ)) : ℝ) ≤ a * Real.sqrt n ∧
        (((Lpos (prefixList ω n) n - walkMinL (prefixList ω n) : ℤ)) : ℝ) ≤ a * Real.sqrt n ∧
        (((Rw (prefixList ω n) n - walkMinR (prefixList ω n) : ℤ)) : ℝ) ≤ a * Real.sqrt n} := by
  set a : ℝ := Real.sqrt (8 * max (Real.log (6 / δ)) 0) + 1 with ha
  have ha0 : 0 < a := by positivity
  have ha2 : 8 * Real.log (6 / δ) ≤ a ^ 2 := by
    have h1 : 8 * max (Real.log (6 / δ)) 0 ≤ (Real.sqrt (8 * max (Real.log (6 / δ)) 0)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
    nlinarith [Real.sqrt_nonneg (8 * max (Real.log (6 / δ)) 0), le_max_left (Real.log (6 / δ)) 0]
  have hexp : Real.exp (-(a ^ 2) / 8) ≤ δ / 6 := by
    have : -(a ^ 2) / 8 ≤ -Real.log (6 / δ) := by linarith
    calc Real.exp (-(a ^ 2) / 8) ≤ Real.exp (-Real.log (6 / δ)) := Real.exp_le_exp.2 this
      _ = δ / 6 := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  have hexp2 : Real.exp (-(a ^ 2) / 2) ≤ Real.exp (-(a ^ 2) / 8) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg a])
  refine ⟨a, ha0, fun n hn => ?_⟩
  have b1 := walkLaw_neg_walkMinL_gt_le hn ha0.le
  have b2 := walkLaw_neg_walkMinR_gt_le hn ha0.le
  have b3 := walkLaw_Lpos_sub_walkMinL_gt_le hn ha0.le
  have b4 := walkLaw_Rw_sub_walkMinR_gt_le hn ha0.le
  set A1 := {ω : ℕ → Step | a * Real.sqrt n < (((-walkMinL (prefixList ω n) : ℤ)) : ℝ)}
  set A2 := {ω : ℕ → Step | a * Real.sqrt n < (((-walkMinR (prefixList ω n) : ℤ)) : ℝ)}
  set A3 := {ω : ℕ → Step | a * Real.sqrt n <
      (((Lpos (prefixList ω n) n - walkMinL (prefixList ω n) : ℤ)) : ℝ)}
  set A4 := {ω : ℕ → Step | a * Real.sqrt n <
      (((Rw (prefixList ω n) n - walkMinR (prefixList ω n) : ℤ)) : ℝ)}
  set G := {ω : ℕ → Step |
        (((-walkMinL (prefixList ω n) : ℤ)) : ℝ) ≤ a * Real.sqrt n ∧
        (((-walkMinR (prefixList ω n) : ℤ)) : ℝ) ≤ a * Real.sqrt n ∧
        (((Lpos (prefixList ω n) n - walkMinL (prefixList ω n) : ℤ)) : ℝ) ≤ a * Real.sqrt n ∧
        (((Rw (prefixList ω n) n - walkMinR (prefixList ω n) : ℤ)) : ℝ) ≤ a * Real.sqrt n}
  have hcov : (Set.univ : Set (ℕ → Step)) ⊆ G ∪ (A1 ∪ A2 ∪ A3 ∪ A4) := by
    intro ω _
    by_cases h1 : ω ∈ A1
    · exact Or.inr (Or.inl (Or.inl (Or.inl h1)))
    by_cases h2 : ω ∈ A2
    · exact Or.inr (Or.inl (Or.inl (Or.inr h2)))
    by_cases h3 : ω ∈ A3
    · exact Or.inr (Or.inl (Or.inr h3))
    by_cases h4 : ω ∈ A4
    · exact Or.inr (Or.inr h4)
    exact Or.inl ⟨not_lt.1 h1, not_lt.1 h2, not_lt.1 h3, not_lt.1 h4⟩
  have hU : (1 : ℝ) ≤ walkLaw.real (G ∪ (A1 ∪ A2 ∪ A3 ∪ A4)) := by
    have := measureReal_mono (μ := walkLaw) hcov (measure_ne_top _ _)
    simpa using this
  have u0 := measureReal_union_le (μ := walkLaw) G (A1 ∪ A2 ∪ A3 ∪ A4)
  have u1 := measureReal_union_le (μ := walkLaw) (A1 ∪ A2 ∪ A3) A4
  have u2 := measureReal_union_le (μ := walkLaw) (A1 ∪ A2) A3
  have u3 := measureReal_union_le (μ := walkLaw) A1 A2
  linarith

/-! ### Lower bound for `σ_0` (gap (6.42)) -/

/-- **Gap (6.42), parametrised form**: for `0 < u ≤ 1` and `n ≥ u^{-12}`,
`P[σ_0 < u³ √n] ≤ 10 u²`, where `σ_0 = -min_{k ≤ n} L(k)`. -/
theorem walkLaw_neg_walkMinL_lt_le_pow {u : ℝ} {n : ℕ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hn : 1 ≤ u ^ 12 * n) :
    walkLaw.real {ω | (((-walkMinL (prefixList ω n) : ℤ)) : ℝ) < u ^ 3 * Real.sqrt n} ≤
      10 * u ^ 2 := by
  have hu12 : u ^ 12 ≤ 1 := pow_le_one₀ hu0.le hu1
  have hn1 : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    subst this; norm_num at hn
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set r : ℝ := Real.sqrt n with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = n := Real.sq_sqrt (by linarith)
  have h6 : 1 ≤ u ^ 6 * r := by
    by_contra h
    push Not at h
    have h0 : 0 ≤ u ^ 6 * r := by positivity
    nlinarith [mul_pow (u ^ 6) r 2, hr2, show (u ^ 6) ^ 2 = u ^ 12 by ring]
  have h6' : u ^ 6 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h3' : u ^ 3 ≤ u := pow_le_of_le_one hu0.le hu1 (by norm_num)
  have h3 : 1 ≤ u ^ 3 * r := le_trans h6 (mul_le_mul_of_nonneg_right h6' hr0.le)
  have h1 : 1 ≤ u * r := le_trans h3 (mul_le_mul_of_nonneg_right h3' hr0.le)
  have hs : 0 < u * r := by positivity
  have ht : 0 < u ^ 3 * r := by positivity
  have hts : u ^ 3 * r ≤ u * r := mul_le_mul_of_nonneg_right h3' hr0.le
  have hgen := walkLaw_forall_coordSum_lt_le (c := fun x => -stepL x) (s := u * r) (t := u ^ 3 * r)
    stepL_neg_abs stepL_neg_sum (by rw [stepL_neg_sq]; norm_num) hs ht hts hn1
  rw [stepL_neg_sq] at hgen
  refine le_trans (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)) (hgen.trans ?_)
  · intro j hj
    rw [coordSum_neg_stepL]
    have h1 := walkMinL_le ω n hj
    have h2 : (walkMinL (prefixList ω n) : ℝ) ≤ (((walkAt ω j).1 : ℤ) : ℝ) := by exact_mod_cast h1
    simp only [Set.mem_ofPred_eq] at hω
    push_cast at hω
    linarith
  · have e1 : (u ^ 3 * r + 1) / (u * r + u ^ 3 * r + 1) ≤ 2 * u ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hs hs, sq_nonneg u, mul_nonneg (sq_nonneg u) hs.le,
        show u ^ 2 * (u * r) = u ^ 3 * r by ring]
    have e2 : 4 * (u * r + 1) ^ 2 / (2 * n) ≤ 8 * u ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      rw [← hr2]
      nlinarith [sq_nonneg (u * r), mul_nonneg (sq_nonneg (u * r)) (sq_nonneg 1), h1]
    linarith

/-- **Gap (6.42)**: for `0 < a ≤ 1` and `n ≥ a^{-4}`,
`P[σ_0 < a √n] ≤ 10 a^{2/3}`, where `σ_0 = -min_{k ≤ n} L(k)`; `ε(a) = 10 a^{2/3} → 0`
as `a → 0`. -/
theorem walkLaw_neg_walkMinL_lt_le {a : ℝ} {n : ℕ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hn : 1 ≤ a ^ 4 * n) :
    walkLaw.real {ω | (((-walkMinL (prefixList ω n) : ℤ)) : ℝ) < a * Real.sqrt n} ≤
      10 * a ^ ((2 : ℝ) / 3) := by
  set u : ℝ := a ^ ((1 : ℝ) / 3) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos ha0 _
  have hu1 : u ≤ 1 := Real.rpow_le_one ha0.le ha1 (by norm_num)
  have hu3 : u ^ 3 = a := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
  have hu2 : u ^ 2 = a ^ ((2 : ℝ) / 3) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
  have hu12 : u ^ 12 = a ^ 4 := by
    rw [show u ^ 12 = (u ^ 3) ^ 4 by ring, hu3]
  have := walkLaw_neg_walkMinL_lt_le_pow (n := n) hu0 hu1 (by rw [hu12]; exact hn)
  rw [hu3, hu2] at this
  exact this

/-- The `ε`-form of gap (6.42): for every `ε > 0` there is `a ∈ (0, 1]` such that for all
`n ≥ a^{-4}`, `P[σ_0 < a √n] ≤ ε`. -/
theorem exists_neg_walkMinL_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ n : ℕ, 1 ≤ a ^ 4 * n →
      walkLaw.real {ω | (((-walkMinL (prefixList ω n) : ℤ)) : ℝ) < a * Real.sqrt n} ≤ ε := by
  set a : ℝ := min 1 ((ε / 10) ^ ((3 : ℝ) / 2)) with ha
  have hpos : 0 < (ε / 10) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have ha0 : 0 < a := lt_min one_pos hpos
  have ha1 : a ≤ 1 := min_le_left _ _
  refine ⟨a, ha0, ha1, fun n hn => ?_⟩
  refine (walkLaw_neg_walkMinL_lt_le ha0 ha1 hn).trans ?_
  have : a ^ ((2 : ℝ) / 3) ≤ ε / 10 := by
    calc a ^ ((2 : ℝ) / 3) ≤ ((ε / 10) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow ha0.le (min_le_right _ _) (by norm_num)
      _ = ε / 10 := by
        rw [← Real.rpow_mul (by positivity)]; norm_num
  linarith

end DirectedUST.Infrastructure.Walk.RunningMin
