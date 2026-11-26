module

public import DirectedUST.Infrastructure.LimitTheory.HeavyMaxL2
public import DirectedUST.Infrastructure.LimitTheory.HeavyMaxTrunc

/-!
# Generic heavy-tail maximal inequality (packet S6-I1)

Source-independent.  For i.i.d. real `D i` with `E D 0 = 0` and `P[|D 0| > x] ≤ K x^{-3/2}`
(`x ≥ 1`), the maximal partial sum is of order `m^{2/3}` uniformly in `m`:
`heavy_max_bound` is the quantitative form `P[∃ j ≤ m, s² m^{2/3} < |∑_{i<j} D i|] ≤ 17K/s³ + 4/s⁴`
(`s ≥ 1`, `6K ≤ s³`) and `heavy_max_exists` the form `∀ η > 0, ∃ lam₀, ∀ m ≥ 1, P[...] ≤ η`.

Route: truncate at `y = s² m^{2/3}`; the union bound handles the large values, the truncated mean
is `≤ 3K y^{-1/2}` and `m` times it is `≤ y/2`, and Kolmogorov's inequality (`kolmogorov_max`)
bounds the centred truncated sums.
-/

open MeasureTheory ProbabilityTheory Set Real

universe u

namespace DirectedUST.Infrastructure.LimitTheory

@[expose] public section

/-- Truncation of a real number at level `y`. -/
noncomputable def truncAt (y x : ℝ) : ℝ := if |x| ≤ y then x else 0

theorem measurable_truncAt (y : ℝ) : Measurable (truncAt y) := by
  unfold truncAt
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const

theorem abs_truncAt_le (y x : ℝ) (hy : 0 ≤ y) : |truncAt y x| ≤ y := by
  unfold truncAt
  split_ifs with h
  · exact h
  · simpa using hy

theorem truncAt_of_le {y x : ℝ} (h : |x| ≤ y) : truncAt y x = x := by simp [truncAt, h]

variable {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The truncated mean is small. -/
theorem abs_integral_truncAt_le {D : Ω → ℝ} (hD : Measurable D) (hint : Integrable D μ)
    (hmean : ∫ ω, D ω ∂μ = 0) {K : ℝ}
    (htail : ∀ x : ℝ, 1 ≤ x → μ.real {ω | x < |D ω|} ≤ K * x ^ (-(3 / 2 : ℝ)))
    {y : ℝ} (hy : 1 ≤ y) :
    |∫ ω, truncAt y (D ω) ∂μ| ≤ 3 * K * y ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hi, hb⟩ := first_moment_tail μ hD htail hy
  have habs : Measurable (fun ω => |D ω|) := continuous_abs.measurable.comp hD
  have hS : MeasurableSet {ω | y < |D ω|} := measurableSet_lt measurable_const habs
  have e : ∀ ω, truncAt y (D ω) = D ω - {ω | y < |D ω|}.indicator D ω := by
    intro ω
    by_cases h : |D ω| ≤ y
    · rw [truncAt_of_le h, Set.indicator_of_notMem (by simpa using h)]; ring
    · have h' : y < |D ω| := not_le.1 h
      rw [Set.indicator_of_mem (by simpa using h')]
      simp [truncAt, h]
  have hiD : Integrable ({ω | y < |D ω|}.indicator D) μ := hint.indicator hS
  have : ∫ ω, truncAt y (D ω) ∂μ = - ∫ ω, {ω | y < |D ω|}.indicator D ω ∂μ := by
    simp only [e]
    rw [integral_sub hint hiD, hmean]; ring
  rw [this, abs_neg]
  refine le_trans ?_ hb
  have h1 := norm_integral_le_integral_norm (μ := μ) ({ω | y < |D ω|}.indicator D)
  rw [Real.norm_eq_abs] at h1
  refine le_trans h1 (le_of_eq ?_)
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [norm_indicator_eq_indicator_norm, Real.norm_eq_abs]

theorem integral_truncAt_sq_le {D : Ω → ℝ} (hD : Measurable D) {K : ℝ}
    (htail : ∀ x : ℝ, 1 ≤ x → μ.real {ω | x < |D ω|} ≤ K * x ^ (-(3 / 2 : ℝ)))
    {y : ℝ} (hy : 1 ≤ y) :
    ∫ ω, (truncAt y (D ω)) ^ 2 ∂μ ≤ 1 + 4 * K * y ^ (1 / 2 : ℝ) := by
  refine le_trans (le_of_eq ?_) (second_moment_trunc μ hD htail hy).2
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  change truncAt y (D ω) ^ 2 = _
  by_cases h : |D ω| ≤ y
  · rw [truncAt_of_le h, Set.indicator_of_mem (by simpa using h)]
  · rw [Set.indicator_of_notMem (by simpa using h)]; simp [truncAt, h]

theorem rpow_two_aux {w : ℝ} (hw : 0 < w) :
    (w ^ 2) ^ (1 / 2 : ℝ) = w ∧ (w ^ 2) ^ (-(1 / 2 : ℝ)) = w⁻¹ ∧
      (w ^ 2) ^ (-(3 / 2 : ℝ)) = (w ^ 3)⁻¹ := by
  have h1 : (w ^ 2) ^ (1 / 2 : ℝ) = w := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_sq hw.le
  refine ⟨h1, ?_, ?_⟩
  · rw [Real.rpow_neg (by positivity), h1]
  · rw [Real.rpow_neg (by positivity)]
    congr 1
    have : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [this, Real.rpow_add (by positivity), Real.rpow_one, h1]; ring

/-- **Quantitative generic heavy-tail maximal inequality.** -/
theorem heavy_max_bound {D : ℕ → Ω → ℝ} (hD : ∀ i, Measurable (D i)) (hind : iIndepFun D μ)
    (hid : ∀ i, IdentDistrib (D i) (D 0) μ μ) (hint : Integrable (D 0) μ)
    (hmean : ∫ ω, D 0 ω ∂μ = 0) {K : ℝ}
    (htail : ∀ x : ℝ, 1 ≤ x → μ.real {ω | x < |D 0 ω|} ≤ K * x ^ (-(3 / 2 : ℝ)))
    {s : ℝ} (hs : 1 ≤ s) (hKs : 6 * K ≤ s ^ 3) {m : ℕ} (hm : 1 ≤ m) :
    μ.real {ω | ∃ j ≤ m, s ^ 2 * (m : ℝ) ^ (2 / 3 : ℝ) < |∑ i ∈ Finset.range j, D i ω|} ≤
      17 * K / s ^ 3 + 4 / s ^ 4 := by
  have hK := tail_const_nonneg μ htail
  have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set M : ℝ := (m : ℝ) with hMdef
  set q : ℝ := M ^ (1 / 3 : ℝ) with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow hM1 (by norm_num)
  have hq0 : 0 < q := by linarith
  have hq3 : q ^ 3 = M := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hq2 : M ^ (2 / 3 : ℝ) = q ^ 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hs0 : 0 < s := by linarith
  set w : ℝ := s * q with hw
  have hw0 : 0 < w := by positivity
  have hw1 : 1 ≤ w := by nlinarith
  set y : ℝ := w ^ 2 with hy
  have hy1 : 1 ≤ y := by nlinarith
  have hy0 : 0 ≤ y := by linarith
  obtain ⟨e12, e12', e32⟩ := rpow_two_aux hw0
  rw [← hy] at e12 e12' e32
  have hevent : s ^ 2 * M ^ (2 / 3 : ℝ) = y := by rw [hq2, hy, hw]; ring
  rw [hevent]
  -- the centred truncated variables
  set c : ℝ := ∫ ω, truncAt y (D 0 ω) ∂μ with hc
  have hcb : |c| ≤ 3 * K * w⁻¹ := by
    have := abs_integral_truncAt_le μ (hD 0) hint hmean htail hy1
    rwa [e12'] at this
  have hmc : M * |c| ≤ y / 2 := by
    have h1 : M * |c| ≤ M * (3 * K * w⁻¹) := mul_le_mul_of_nonneg_left hcb (by linarith)
    refine h1.trans ?_
    have : M * (3 * K * w⁻¹) = 3 * K * q ^ 3 / (s * q) := by rw [← hq3, hw]; field_simp
    rw [this, div_le_iff₀ (by positivity), hy, hw]
    have : 6 * K * q ^ 3 ≤ s ^ 3 * q ^ 3 := mul_le_mul_of_nonneg_right hKs (by positivity)
    nlinarith [this]
  set Y : ℕ → Ω → ℝ := fun i ω => truncAt y (D i ω) - c with hYdef
  have hYm : ∀ i, Measurable (Y i) := fun i =>
    ((measurable_truncAt y).comp (hD i)).sub_const c
  have hYind : iIndepFun Y μ :=
    hind.comp (fun _ x => truncAt y x - c) (fun _ => (measurable_truncAt y).sub_const c)
  have hcnn : 0 ≤ |c| := abs_nonneg _
  have hYb : ∀ i ω, |Y i ω| ≤ y + |c| := by
    intro i ω
    calc |Y i ω| = |truncAt y (D i ω) - c| := rfl
      _ ≤ |truncAt y (D i ω)| + |c| := abs_sub _ _
      _ ≤ y + |c| := by gcongr; exact abs_truncAt_le y _ hy0
  have hbd : ∀ (f : Ω → ℝ) (C : ℝ), Measurable f → (∀ ω, |f ω| ≤ C) → Integrable f μ := by
    intro f C hf hC
    exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => by
      simpa [Real.norm_eq_abs] using hC ω)
  have hTi : ∀ i, Integrable (fun ω => truncAt y (D i ω)) μ := fun i =>
    hbd _ y ((measurable_truncAt y).comp (hD i)) (fun ω => abs_truncAt_le y _ hy0)
  have hTmean : ∀ i, ∫ ω, truncAt y (D i ω) ∂μ = c := by
    intro i
    have := ((hid i).comp (measurable_truncAt y)).integral_eq
    simpa [Function.comp_def, hc] using this
  have hYmean : ∀ i, ∫ ω, Y i ω ∂μ = 0 := by
    intro i
    simp only [hYdef]
    rw [integral_sub (hTi i) (integrable_const c), hTmean i]; simp
  have hT2i : ∀ i, Integrable (fun ω => (truncAt y (D i ω)) ^ 2) μ := fun i =>
    hbd _ (y ^ 2) (((measurable_truncAt y).comp (hD i)).pow_const 2) (fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncAt_le y _ hy0) 2)
  have hY2 : ∀ i, ∫ ω, (Y i ω) ^ 2 ∂μ ≤ 1 + 4 * K * w := by
    intro i
    have h2 := integral_truncAt_sq_le μ (hD 0) htail hy1
    rw [e12] at h2
    have hid2 : ∫ ω, (truncAt y (D i ω)) ^ 2 ∂μ = ∫ ω, (truncAt y (D 0 ω)) ^ 2 ∂μ := by
      have := ((hid i).comp (((measurable_truncAt y)).pow_const 2)).integral_eq
      simpa [Function.comp_def] using this
    have hexp : ∫ ω, (Y i ω) ^ 2 ∂μ =
        ∫ ω, (truncAt y (D i ω)) ^ 2 ∂μ - c ^ 2 := by
      have : (fun ω => (Y i ω) ^ 2) = fun ω =>
          ((truncAt y (D i ω)) ^ 2 - (2 * c) * truncAt y (D i ω)) + c ^ 2 := by
        funext ω; simp only [hYdef]; ring
      have hI : Integrable (fun ω => (truncAt y (D i ω)) ^ 2 - (2 * c) * truncAt y (D i ω)) μ :=
        (hT2i i).sub ((hTi i).const_mul (2 * c))
      rw [this, integral_add hI (integrable_const _)]
      have h3 := integral_sub (hT2i i) ((hTi i).const_mul (2 * c))
      rw [h3, integral_const_mul, hTmean i]
      simp; ring
    rw [hexp]
    nlinarith [sq_nonneg c]
  have hkol := kolmogorov_max μ hYm hYind hYb hYmean m (ε := y / 2) (by linarith)
  have hsumY : ∑ i ∈ Finset.range m, ∫ ω, (Y i ω) ^ 2 ∂μ ≤ M * (1 + 4 * K * w) := by
    calc _ ≤ ∑ i ∈ Finset.range m, (1 + 4 * K * w) := Finset.sum_le_sum (fun i _ => hY2 i)
      _ = M * (1 + 4 * K * w) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- the union event
  set A : Set Ω := ⋃ i ∈ Finset.range m, {ω | y < |D i ω|} with hA
  set B : Set Ω := {ω | ∃ j ≤ m, y / 2 ≤ |∑ i ∈ Finset.range j, Y i ω|} with hB
  have hsub : {ω | ∃ j ≤ m, y < |∑ i ∈ Finset.range j, D i ω|} ⊆ A ∪ B := by
    rintro ω ⟨j, hj, hjω⟩
    by_cases hωA : ω ∈ A
    · exact Or.inl hωA
    · right
      have hsm : ∀ i ∈ Finset.range m, |D i ω| ≤ y := by
        intro i hi
        by_contra hc'
        exact hωA (Set.mem_biUnion hi (by simpa using not_le.1 hc'))
      have hS : ∑ i ∈ Finset.range j, D i ω =
          ∑ i ∈ Finset.range j, Y i ω + j * c := by
        have : ∀ i ∈ Finset.range j, D i ω = Y i ω + c := by
          intro i hi
          have hi' : i ∈ Finset.range m :=
            Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hi) hj)
          simp only [hYdef, truncAt_of_le (hsm i hi')]; ring
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]; simp
      refine ⟨j, hj, ?_⟩
      rw [hS] at hjω
      have h1 : |(j : ℝ) * c| ≤ M * |c| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
        exact mul_le_mul_of_nonneg_right (by rw [hMdef]; exact_mod_cast hj) hcnn
      have h2 := abs_add_le (∑ i ∈ Finset.range j, Y i ω) ((j : ℝ) * c)
      change y / 2 ≤ |∑ i ∈ Finset.range j, Y i ω|
      linarith
  have hPA : μ.real A ≤ M * (K * (w ^ 3)⁻¹) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range m, K * y ^ (-(3 / 2 : ℝ)) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have : μ.real {ω | y < |D i ω|} = μ.real {ω | y < |D 0 ω|} := by
            have hmeas : MeasurableSet {x : ℝ | y < |x|} :=
              measurableSet_lt measurable_const continuous_abs.measurable
            have := (hid i).measure_mem_eq hmeas
            simp only [Measure.real]
            congr 1
          rw [this]; exact htail y hy1
      _ = M * (K * (w ^ 3)⁻¹) := by rw [e32]; simp [hMdef]
  have hPB : μ.real B ≤ 4 * (M * (1 + 4 * K * w)) / w ^ 4 := by
    have h4 : (y / 2) ^ 2 = w ^ 4 / 4 := by rw [hy]; ring
    rw [h4] at hkol
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hkol, hsumY]
  calc _ ≤ μ.real (A ∪ B) := measureReal_mono hsub
    _ ≤ μ.real A + μ.real B := measureReal_union_le _ _
    _ ≤ M * (K * (w ^ 3)⁻¹) + 4 * (M * (1 + 4 * K * w)) / w ^ 4 := add_le_add hPA hPB
    _ ≤ 17 * K / s ^ 3 + 4 / s ^ 4 := by
        have e : M * (K * (w ^ 3)⁻¹) + 4 * (M * (1 + 4 * K * w)) / w ^ 4 =
            17 * K / s ^ 3 + 4 / (s ^ 4 * q) := by
          rw [← hq3, hw]; field_simp; ring
        rw [e]
        have : 4 / (s ^ 4 * q) ≤ 4 / s ^ 4 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          nlinarith [pow_pos hs0 4]
        linarith

/-- **Generic heavy-tail maximal inequality**: for every `η > 0` there is `lam₀`, depending only on
`K` and `η`, with `P[max_{j ≤ m} |∑_{i<j} D i| > lam₀ m^{2/3}] ≤ η` for all `m ≥ 1`, all
probability spaces and all i.i.d. sequences with mean `0` and tail `P[|D 0| > x] ≤ K x^{-3/2}`. -/
theorem heavy_max_exists (K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ lam0 : ℝ, 0 < lam0 ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (D : ℕ → Ω → ℝ), (∀ i, Measurable (D i)) → iIndepFun D μ →
        (∀ i, IdentDistrib (D i) (D 0) μ μ) → Integrable (D 0) μ → ∫ ω, D 0 ω ∂μ = 0 →
        (∀ x : ℝ, 1 ≤ x → μ.real {ω | x < |D 0 ω|} ≤ K * x ^ (-(3 / 2 : ℝ))) →
        ∀ m : ℕ, 1 ≤ m →
          μ.real {ω | ∃ j ≤ m, lam0 * (m : ℝ) ^ (2 / 3 : ℝ) < |∑ i ∈ Finset.range j, D i ω|} ≤ η := by
  set s : ℝ := 1 + 6 * |K| + 34 * |K| / η + 8 / η with hsdef
  have hKa : 0 ≤ |K| := abs_nonneg K
  have hs1 : 1 ≤ s := by
    have : 0 ≤ 34 * |K| / η := by positivity
    have : 0 ≤ 8 / η := by positivity
    linarith
  have hs0 : 0 < s := by linarith
  have hs3 : s ≤ s ^ 3 := by nlinarith [sq_nonneg s]
  have hKs : 6 * K ≤ s ^ 3 := by
    have : 0 ≤ 34 * |K| / η := by positivity
    have : 0 ≤ 8 / η := by positivity
    have := le_abs_self K
    linarith
  have h34 : 34 * |K| / η ≤ s := by
    have : 0 ≤ 8 / η := by positivity
    linarith
  have h8 : 8 / η ≤ s := by
    have : 0 ≤ 34 * |K| / η := by positivity
    linarith
  have hb1 : 17 * K / s ^ 3 ≤ η / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hη] at h34
    have := le_abs_self K
    nlinarith
  have hb2 : 4 / s ^ 4 ≤ η / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hη] at h8
    have : s ≤ s ^ 4 := by nlinarith [pow_pos hs0 2, pow_pos hs0 3]
    nlinarith
  refine ⟨s ^ 2, by positivity, ?_⟩
  intro Ω _ μ _ D hD hind hid hint hmean htail m hm
  exact (heavy_max_bound μ hD hind hid hint hmean htail hs1 hKs hm).trans (by linarith)

end
end DirectedUST.Infrastructure.LimitTheory
