module

public import DirectedUST.Internal.Section6.Busemann69
public import DirectedUST.Frozen.Anchors.Thm_1_7_1
public import DirectedUST.Frozen.Anchors.Thm_1_7_2
public import DirectedUST.Frozen.Anchors.Thm_1_7_4
public import DirectedUST.Frozen.Anchors.Thm_1_8
public import DirectedUST.Infrastructure.LimitTheory.Concentration

/-!
# The i.i.d. increments `D_i = X(-i) - X(-i-1)` and the maximal partial-sum bound (packet S6-C)

For `X = busemannFn` and `D_i = X(-i) - X(-i-1)`, `i ∈ ℕ`: the sealed anchors `thm_1_7_1`,
`thm_1_7_2`, `thm_1_7_4`, `thm_1_8` give independence, identical law, `D ≤ 1`, mean `0` and the
tail `≤ K x^{-3/2}` needed by `concentration_max_partialSum_exists` (equation (6.12)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter DirectedUST DirectedUST.Mullin
open scoped ENNReal Topology

namespace DirectedUST.Internal

/-- The increments `D_i = X(-i) - X(-i-1)` of the Busemann function, as real random variables. -/
noncomputable def busD (i : ℕ) (ω : ℕ → Step) : ℝ :=
  ((busemannFn ω (-(i : ℤ)) - busemannFn ω (-(i : ℤ) - 1) : ℤ) : ℝ)

theorem sec6_ae_isBusemann : ∀ᵐ ω ∂walkLaw, IsBusemann ω (busemannFn ω) := by
  filter_upwards [DirectedUST.prop_3_5, ae_xVertex_isSome] with ω hS hx
  exact isBusemann_busemannFn ω hS hx

theorem measurable_busD (i : ℕ) : Measurable (busD i) := by
  unfold busD
  have h1 := measurable_busemannFn_apply (-(i : ℤ))
  have h2 := measurable_busemannFn_apply (-(i : ℤ) - 1)
  exact (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp (h1.sub h2)

theorem iIndepFun_busD : iIndepFun busD walkLaw := by
  have h := DirectedUST.thm_1_7_1 busemannFn measurable_busemannFn sec6_ae_isBusemann
  have h2 := h.precomp (g := fun i : ℕ => -(i : ℤ)) (fun a b hab => by simpa using hab)
  exact h2.comp (fun _ (z : ℤ) => (z : ℝ)) (fun _ => measurable_from_top)

theorem identDistrib_busD (i : ℕ) : IdentDistrib (busD i) (busD 0) walkLaw walkLaw := by
  have h := (DirectedUST.thm_1_7_2 busemannFn measurable_busemannFn sec6_ae_isBusemann).2
  have := (h (-(i : ℤ)) (by omega)).comp (u := fun z : ℤ => (z : ℝ)) measurable_from_top
  convert this using 1
  · ext ω; simp [busD]
  · ext ω; simp [busD]

theorem integral_busD_zero : ∫ ω, busD 0 ω ∂walkLaw = 0 := by
  have := (DirectedUST.thm_1_8 busemannFn measurable_busemannFn sec6_ae_isBusemann).2.1.2
  simpa [busD] using this

theorem ae_busD_zero_le : ∀ᵐ ω ∂walkLaw, busD 0 ω ≤ 1 := by
  filter_upwards [DirectedUST.thm_1_7_4 busemannFn measurable_busemannFn sec6_ae_isBusemann]
    with ω h
  have := h 0 le_rfl
  unfold busD
  simp only [Nat.cast_zero, neg_zero, zero_sub]
  exact_mod_cast (by simpa using this : busemannFn ω 0 - busemannFn ω (-1) ≤ 1)

/-- The tail bound `P[D_0 ≤ -x] ≤ K x^{-3/2}` for `x ≥ 1`, from the precise asymptotics of
Theorem 1.8. -/
theorem exists_tail_busD : ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x →
    walkLaw.real {ω | busD 0 ω ≤ -x} ≤ K * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨c, hc, -, ho⟩ := (DirectedUST.thm_1_8 busemannFn measurable_busemannFn
    sec6_ae_isBusemann).2.2
  have h1 := ho.bound (c := 1) one_pos
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 h1
  refine ⟨max (c + 1) ((max x0 1) ^ (3 / 2 : ℝ)), fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith
  have hxr : 0 < x ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hxpos _
  have hset : {ω : ℕ → Step | busD 0 ω ≤ -x} =
      {ω | (((busemannFn ω 0 - busemannFn ω (-1) : ℤ) : ℝ)) ≤ -x} := by
    ext ω; simp [busD]
  rw [hset]
  by_cases hbig : x0 ≤ x
  · have := hx0 x hbig
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hxr, one_mul] at this
    have h2 := (abs_le.1 this).2
    have : walkLaw.real {ω | (((busemannFn ω 0 - busemannFn ω (-1) : ℤ) : ℝ)) ≤ -x} ≤
        (c + 1) * x ^ (-(3 / 2 : ℝ)) := by linarith
    refine this.trans ?_
    gcongr
    exact le_max_left _ _
  · have hlt : x < max x0 1 := lt_of_lt_of_le (not_le.1 hbig) (le_max_left _ _)
    have hP : walkLaw.real {ω | (((busemannFn ω 0 - busemannFn ω (-1) : ℤ) : ℝ)) ≤ -x} ≤ 1 :=
      measureReal_le_one
    have hxx : (1 : ℝ) = x ^ (3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hxpos]; simp
    calc _ ≤ 1 := hP
      _ = x ^ (3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) := hxx
      _ ≤ (max x0 1) ^ (3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by
          gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **Equation (6.12) input**: maximal partial sums of the increments `D_i`, with constants
independent of `m` and `lam`. -/
theorem sec6_max_partial_sum : ∃ c_a c_b : ℝ, 0 < c_a ∧ 0 < c_b ∧
    ∀ m : ℕ, 1 ≤ m → ∀ lam : ℝ, 0 < lam →
      walkLaw.real {ω | ∃ j ≤ m, lam * (m : ℝ) ^ (2 / 3 : ℝ) ≤
        ∑ i ∈ Finset.range j, busD i ω} ≤ c_a * Real.exp (-(c_b * lam)) := by
  have : IsProbabilityMeasure walkLaw := by unfold walkLaw; infer_instance
  obtain ⟨K, hK⟩ := exists_tail_busD
  obtain ⟨c_a, c_b, ha, hb, h⟩ :=
    DirectedUST.Infrastructure.LimitTheory.concentration_max_partialSum_exists K
  exact ⟨c_a, c_b, ha, hb, fun m hm lam hl => h walkLaw busD measurable_busD iIndepFun_busD
    identDistrib_busD integral_busD_zero ae_busD_zero_le hK m hm lam hl⟩

/-- `-X(-n) = ∑_{i<n} D_i`. -/
theorem ae_neg_busemann_eq_sum : ∀ᵐ ω ∂walkLaw, ∀ n : ℕ,
    -((busemannFn ω (-(n : ℤ)) : ℤ) : ℝ) = ∑ i ∈ Finset.range n, busD i ω := by
  filter_upwards [sec6_ae_isBusemann] with ω hB n
  induction n with
  | zero => simp [hB.1]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold busD
    push_cast
    have : -((n : ℤ) + 1) = -(n : ℤ) - 1 := by ring
    rw [this]
    ring

end DirectedUST.Internal
