module

public import DirectedUST.Internal.Section6.TailIncr
public import DirectedUST.Frozen.Anchors.Thm_1_7_3
public import DirectedUST.Infrastructure.LimitTheory.HeavyMax
public import DirectedUST.Infrastructure.Walk.IIDShift
public import DirectedUST.Frozen.Probability.InstIsProbabilityMeasureWalkLaw

/-!
# Tightness of the Busemann function at scale `m^{2/3}` (packet S6-I1)

For `X = busemannFn`, every `η > 0` has `M` with
`P[∃ j, |j| ≤ m ∧ M m^{2/3} < |X j|] ≤ η` for all `m ≥ 1` (`busemann_tight`), and the same for
`X (θ_n ω)` (`busemann_tight_shift`), by the generic heavy-tail maximal inequality applied to the
left increments `D_i = X(-i) - X(-i-1)` (S6-C) and the right increments `X(i+1) - X(i)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter DirectedUST DirectedUST.Mullin
open scoped ENNReal Topology

namespace DirectedUST.Internal

theorem real_mono_ae_tight {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {s t : Set α} (h : s ≤ᵐ[μ] t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-! ### Left increments -/

theorem tail_abs_busD : ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x →
    walkLaw.real {ω | x < |busD 0 ω|} ≤ K * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨K, hK⟩ := exists_tail_busD
  refine ⟨K, fun x hx => ?_⟩
  refine le_trans (real_mono_ae_tight walkLaw ?_) (hK x hx)
  filter_upwards [ae_busD_zero_le] with ω hω h
  rcases abs_cases (busD 0 ω) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at h; linarith
  · rw [h1] at h; linarith

theorem integrable_busD_zero : Integrable (busD 0) walkLaw := by
  have := (DirectedUST.thm_1_8 busemannFn measurable_busemannFn sec6_ae_isBusemann).2.1.1
  convert this using 1
  ext ω; simp [busD]

theorem left_max_tight {η : ℝ} (hη : 0 < η) : ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ m : ℕ, 1 ≤ m →
    walkLaw.real {ω | ∃ j ≤ m, lam0 * (m : ℝ) ^ (2 / 3 : ℝ) <
      |∑ i ∈ Finset.range j, busD i ω|} ≤ η := by
  obtain ⟨K, hK⟩ := tail_abs_busD
  obtain ⟨lam0, hl0, h⟩ := DirectedUST.Infrastructure.LimitTheory.heavy_max_exists.{0} K hη
  exact ⟨lam0, hl0, fun m hm => h walkLaw busD measurable_busD iIndepFun_busD identDistrib_busD
    integrable_busD_zero integral_busD_zero hK m hm⟩

/-! ### Right increments -/

/-- The right increments `X(i+1) - X(i)`, `i ∈ ℕ`. -/
noncomputable def busR (i : ℕ) (ω : ℕ → Step) : ℝ :=
  ((busemannFn ω ((i : ℤ) + 1) - busemannFn ω (i : ℤ) : ℤ) : ℝ)

theorem measurable_busR (i : ℕ) : Measurable (busR i) := by
  unfold busR
  have h1 := measurable_busemannFn_apply ((i : ℤ) + 1)
  have h2 := measurable_busemannFn_apply (i : ℤ)
  exact (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp (h1.sub h2)

theorem iIndepFun_busR : iIndepFun busR walkLaw := by
  have h := DirectedUST.thm_1_7_1 busemannFn measurable_busemannFn sec6_ae_isBusemann
  have h2 := h.precomp (g := fun i : ℕ => (i : ℤ) + 1) (fun a b hab => by simpa using hab)
  have h3 := h2.comp (fun _ (z : ℤ) => (z : ℝ)) (fun _ => measurable_from_top)
  convert h3 using 1
  ext i ω
  simp [busR]

theorem identDistrib_busR (i : ℕ) : IdentDistrib (busR i) (busR 0) walkLaw walkLaw := by
  have h := (DirectedUST.thm_1_7_2 busemannFn measurable_busemannFn sec6_ae_isBusemann).1
  have := (h ((i : ℤ) + 1) (by omega)).comp (u := fun z : ℤ => (z : ℝ)) measurable_from_top
  convert this using 1
  · ext ω; simp [busR]
  · ext ω; simp [busR]

theorem integrable_busR_zero : Integrable (busR 0) walkLaw := by
  have := (DirectedUST.thm_1_8 busemannFn measurable_busemannFn sec6_ae_isBusemann).1.1
  convert this using 1
  ext ω; simp [busR]

theorem integral_busR_zero : ∫ ω, busR 0 ω ∂walkLaw = 0 := by
  have := (DirectedUST.thm_1_8 busemannFn measurable_busemannFn sec6_ae_isBusemann).1.2
  simpa [busR] using this

theorem upper_tail_busR : ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x →
    walkLaw.real {ω | x ≤ busR 0 ω} ≤ K * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨c, hc, ho, -⟩ := (DirectedUST.thm_1_8 busemannFn measurable_busemannFn
    sec6_ae_isBusemann).2.2
  have h1 := ho.bound (c := 1) one_pos
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 h1
  refine ⟨max (c + 1) ((max x0 1) ^ (3 / 2 : ℝ)), fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith
  have hxr : 0 < x ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hxpos _
  have hset : {ω : ℕ → Step | x ≤ busR 0 ω} =
      {ω | x ≤ (((busemannFn ω 1 - busemannFn ω 0 : ℤ) : ℝ))} := by
    ext ω; simp [busR]
  rw [hset]
  by_cases hbig : x0 ≤ x
  · have := hx0 x hbig
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hxr, one_mul] at this
    have h2 := (abs_le.1 this).2
    have : walkLaw.real {ω | x ≤ (((busemannFn ω 1 - busemannFn ω 0 : ℤ) : ℝ))} ≤
        (c + 1) * x ^ (-(3 / 2 : ℝ)) := by linarith
    refine this.trans ?_
    gcongr
    exact le_max_left _ _
  · have hlt : x < max x0 1 := lt_of_lt_of_le (not_le.1 hbig) (le_max_left _ _)
    have hP : walkLaw.real {ω | x ≤ (((busemannFn ω 1 - busemannFn ω 0 : ℤ) : ℝ))} ≤ 1 :=
      measureReal_le_one
    have hxx : (1 : ℝ) = x ^ (3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hxpos]; simp
    calc _ ≤ 1 := hP
      _ = x ^ (3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) := hxx
      _ ≤ (max x0 1) ^ (3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by
          gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem lower_tail_busR : ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x →
    walkLaw.real {ω | busR 0 ω ≤ -x} ≤ K * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨c, hc, h⟩ := DirectedUST.thm_1_7_3 busemannFn measurable_busemannFn sec6_ae_isBusemann
  refine ⟨2 / c ^ 2, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hset : {ω : ℕ → Step | busR 0 ω ≤ -x} =
      {ω | (((busemannFn ω 1 - busemannFn ω 0 : ℤ) : ℝ)) ≤ -x} := by
    ext ω; simp [busR]
  rw [hset]
  refine (h x hx0.le).trans ?_
  have hq := Real.quadratic_le_exp_of_nonneg (x := c * x) (by positivity)
  have hcx : 0 < c * x := by positivity
  have h1 : Real.exp (-(c * x)) ≤ 2 / (c * x) ^ 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith [sq_nonneg (c * x)]
  have h2 : x ^ (3 / 2 : ℝ) ≤ x ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (x := x) hx (show (3 / 2 : ℝ) ≤ 2 by norm_num)
    simpa using this
  have h3 : 2 / (c * x) ^ 2 ≤ 2 / c ^ 2 * x ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg hx0.le, mul_pow]
    calc 2 / (c ^ 2 * x ^ 2) = 2 / c ^ 2 * (x ^ 2)⁻¹ := by field_simp
      _ ≤ 2 / c ^ 2 * (x ^ (3 / 2 : ℝ))⁻¹ := by
        gcongr
  exact h1.trans h3

theorem tail_abs_busR : ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x →
    walkLaw.real {ω | x < |busR 0 ω|} ≤ K * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨K1, h1⟩ := upper_tail_busR
  obtain ⟨K2, h2⟩ := lower_tail_busR
  refine ⟨K1 + K2, fun x hx => ?_⟩
  have hsub : {ω | x < |busR 0 ω|} ⊆ {ω | x ≤ busR 0 ω} ∪ {ω | busR 0 ω ≤ -x} := by
    intro ω hω
    have : x < |busR 0 ω| := hω
    rcases abs_cases (busR 0 ω) with ⟨e, _⟩ | ⟨e, _⟩
    · left; rw [e] at this; exact this.le
    · right; rw [e] at this; show busR 0 ω ≤ -x; linarith
  calc _ ≤ walkLaw.real ({ω | x ≤ busR 0 ω} ∪ {ω | busR 0 ω ≤ -x}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ K1 * x ^ (-(3 / 2 : ℝ)) + K2 * x ^ (-(3 / 2 : ℝ)) := add_le_add (h1 x hx) (h2 x hx)
    _ = _ := by ring

theorem right_max_tight {η : ℝ} (hη : 0 < η) : ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ m : ℕ, 1 ≤ m →
    walkLaw.real {ω | ∃ j ≤ m, lam0 * (m : ℝ) ^ (2 / 3 : ℝ) <
      |∑ i ∈ Finset.range j, busR i ω|} ≤ η := by
  obtain ⟨K, hK⟩ := tail_abs_busR
  obtain ⟨lam0, hl0, h⟩ := DirectedUST.Infrastructure.LimitTheory.heavy_max_exists.{0} K hη
  exact ⟨lam0, hl0, fun m hm => h walkLaw busR measurable_busR iIndepFun_busR identDistrib_busR
    integrable_busR_zero integral_busR_zero hK m hm⟩

theorem ae_busemann_eq_sum : ∀ᵐ ω ∂walkLaw, ∀ n : ℕ,
    ((busemannFn ω (n : ℤ) : ℤ) : ℝ) = ∑ i ∈ Finset.range n, busR i ω := by
  filter_upwards [sec6_ae_isBusemann] with ω hB n
  induction n with
  | zero => simp [hB.1]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold busR
    push_cast
    ring

/-! ### Assembly -/

/-- The tightness event: some `|j| ≤ m` has `|X j| > M m^{2/3}`. -/
def TightEvent (M : ℝ) (m : ℕ) : Set (ℕ → Step) :=
  {ω | ∃ j : ℤ, |j| ≤ (m : ℤ) ∧ M * (m : ℝ) ^ (2 / 3 : ℝ) < |((busemannFn ω j : ℤ) : ℝ)|}

theorem measurableSet_tightEvent (M : ℝ) (m : ℕ) : MeasurableSet (TightEvent M m) := by
  have : TightEvent M m = ⋃ j : ℤ, ⋃ (_ : |j| ≤ (m : ℤ)),
      {ω | M * (m : ℝ) ^ (2 / 3 : ℝ) < |((busemannFn ω j : ℤ) : ℝ)|} := by
    ext ω; simp [TightEvent]
  rw [this]
  refine MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ => ?_))
  have hm : Measurable (fun ω : ℕ → Step => |((busemannFn ω j : ℤ) : ℝ)|) :=
    continuous_abs.measurable.comp
      ((measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp (measurable_busemannFn_apply j))
  exact measurableSet_lt measurable_const hm

/-- **Tightness of the Busemann function at scale `m^{2/3}`**: for every `η > 0` there is `M > 0`
with `P[∃ j, |j| ≤ m ∧ M m^{2/3} < |X j|] ≤ η` for every `m ≥ 1`. -/
theorem busemann_tight {η : ℝ} (hη : 0 < η) : ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ, 1 ≤ m →
    walkLaw.real {ω | ∃ j : ℤ, |j| ≤ (m : ℤ) ∧
      M * (m : ℝ) ^ (2 / 3 : ℝ) < |((busemannFn ω j : ℤ) : ℝ)|} ≤ η := by
  obtain ⟨lL, hlL, hL⟩ := left_max_tight (half_pos hη)
  obtain ⟨lR, hlR, hR⟩ := right_max_tight (half_pos hη)
  refine ⟨max lL lR, lt_max_of_lt_left hlL, fun m hm => ?_⟩
  have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hsub : TightEvent (max lL lR) m ≤ᵐ[walkLaw]
      ({ω | ∃ j ≤ m, lL * (m : ℝ) ^ (2 / 3 : ℝ) < |∑ i ∈ Finset.range j, busD i ω|} ∪
       {ω | ∃ j ≤ m, lR * (m : ℝ) ^ (2 / 3 : ℝ) < |∑ i ∈ Finset.range j, busR i ω|}) := by
    filter_upwards [ae_neg_busemann_eq_sum, ae_busemann_eq_sum] with ω hLs hRs hω
    obtain ⟨j, hj, hjω⟩ := hω
    rw [abs_le] at hj
    rcases le_or_gt 0 j with h0 | h0
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      right
      refine ⟨n, by omega, ?_⟩
      rw [← hRs n]
      refine lt_of_le_of_lt ?_ hjω
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hm0
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨j.natAbs, by omega⟩
      subst hn
      left
      refine ⟨n, by omega, ?_⟩
      rw [← hLs n, abs_neg]
      refine lt_of_le_of_lt ?_ hjω
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hm0
  calc walkLaw.real (TightEvent (max lL lR) m) ≤ _ := real_mono_ae_tight walkLaw hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add (hL m hm) (hR m hm)
    _ = η := by ring

/-- The same for the shifted Busemann function `X(θ_n ω)`: by shift invariance of `walkLaw`. -/
theorem busemann_tight_shift {η : ℝ} (hη : 0 < η) : ∃ M : ℝ, 0 < M ∧ ∀ n m : ℕ, 1 ≤ m →
    walkLaw.real {ω | ∃ j : ℤ, |j| ≤ (m : ℤ) ∧
      M * (m : ℝ) ^ (2 / 3 : ℝ) <
        |((busemannFn (DirectedUST.Infrastructure.Walk.shiftN n ω) j : ℤ) : ℝ)|} ≤ η := by
  obtain ⟨M, hM, h⟩ := busemann_tight hη
  refine ⟨M, hM, fun n m hm => ?_⟩
  have hmp := DirectedUST.Infrastructure.Walk.measurePreserving_shiftN uniformStep n
  have hpre : {ω | ∃ j : ℤ, |j| ≤ (m : ℤ) ∧
      M * (m : ℝ) ^ (2 / 3 : ℝ) <
        |((busemannFn (DirectedUST.Infrastructure.Walk.shiftN n ω) j : ℤ) : ℝ)|} =
      DirectedUST.Infrastructure.Walk.shiftN n ⁻¹' TightEvent M m := rfl
  rw [hpre]
  have hmp' : MeasurePreserving (DirectedUST.Infrastructure.Walk.shiftN (α := Step) n)
      walkLaw walkLaw := hmp
  have := hmp'.measure_preimage (measurableSet_tightEvent M m).nullMeasurableSet
  simp only [Measure.real]
  rw [this]
  exact h m hm

end DirectedUST.Internal
