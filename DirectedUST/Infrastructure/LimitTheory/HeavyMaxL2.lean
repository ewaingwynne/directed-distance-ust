module

public import DirectedUST.Infrastructure.LimitTheory.Concentration

/-!
# Kolmogorov's maximal inequality for bounded independent centred increments (packet S6-I1)

Source-independent.  For independent, uniformly bounded, mean-zero `Y i`, the squared partial sums
form a submartingale for `partialFiltration`, with `E S_{j+1}² = E S_j² + E Y_j²`; Doob's maximal
inequality (`maximal_ineq`) then gives `ε² P[max_{j ≤ m} |S_j| ≥ ε] ≤ ∑_{i<m} E Y_i²`.
-/

open MeasureTheory ProbabilityTheory Set Real

universe u

namespace DirectedUST.Infrastructure.LimitTheory

@[expose] public section

variable {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem sq_partialSum_condExp {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) {B : ℝ} (hB : ∀ i ω, |Y i ω| ≤ B)
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ = 0) (j : ℕ) :
    μ[fun ω => (∑ i ∈ Finset.range (j + 1), Y i ω) ^ 2 | partialFiltration Y hY j]
      =ᵐ[μ] fun ω => (∑ i ∈ Finset.range j, Y i ω) ^ 2 + ∫ ω, (Y j ω) ^ 2 ∂μ := by
  set 𝒢 := partialFiltration Y hY
  set S : Ω → ℝ := fun ω => ∑ i ∈ Finset.range j, Y i ω with hS
  have hSm : Measurable[𝒢 j] S := by
    refine Finset.measurable_sum _ (fun i hi => ?_)
    exact (comap_measurable (Y i)).mono (le_iSup₂ (f := fun i (_ : i ∈ Finset.range j) =>
      MeasurableSpace.comap (Y i) (inferInstance : MeasurableSpace ℝ)) i hi) le_rfl
  have hSm' : Measurable S := Finset.measurable_sum _ (fun i _ => hY i)
  have hSb : ∀ ω, |S ω| ≤ j * B := by
    intro ω
    calc |S ω| ≤ ∑ i ∈ Finset.range j, |Y i ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range j, B := Finset.sum_le_sum (fun i _ => hB i ω)
      _ = j * B := by simp
  have hbd : ∀ (f : Ω → ℝ) (C : ℝ), Measurable f → (∀ ω, |f ω| ≤ C) → Integrable f μ := by
    intro f C hf hC
    exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => by
      simpa [Real.norm_eq_abs] using hC ω)
  have hYi : Integrable (Y j) μ := hbd _ B (hY j) (hB j)
  have hSi : Integrable S μ := hbd _ _ hSm' hSb
  have hY2i : Integrable (fun ω => (Y j ω) ^ 2) μ :=
    hbd _ (B ^ 2) ((hY j).pow_const 2) (fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB j ω) 2)
  have hS2i : Integrable (fun ω => (S ω) ^ 2) μ :=
    hbd _ ((j * B) ^ 2) (hSm'.pow_const 2) (fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hSb ω) 2)
  have hSYi : Integrable (fun ω => (2 * S ω) * Y j ω) μ :=
    hbd _ ((2 * (j * B)) * B) ((hSm'.const_mul 2).mul (hY j)) (fun ω => by
      rw [abs_mul, abs_mul]
      have h2 : |(2:ℝ)| = 2 := by norm_num
      rw [h2]
      exact mul_le_mul (by linarith [hSb ω]) (hB j ω) (abs_nonneg _)
        (by have := abs_nonneg (S ω); have := hSb ω; nlinarith [abs_nonneg (S ω)]))
  have hsplit : (fun ω => (∑ i ∈ Finset.range (j + 1), Y i ω) ^ 2) =
      ((fun ω => (S ω) ^ 2) + fun ω => (Y j ω) ^ 2) + fun ω => (2 * S ω) * Y j ω := by
    funext ω
    simp only [hS, Finset.sum_range_succ, Pi.add_apply]; ring
  have hindep : Indep (MeasurableSpace.comap (Y j) (inferInstance : MeasurableSpace ℝ)) (𝒢 j) μ := by
    have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (Y i)
      (inferInstance : MeasurableSpace ℝ)) (fun i => (hY i).comap_le)
      ((iIndepFun_iff_iIndep _ Y μ).1 hind) (S := {j}) (T := ((Finset.range j : Finset ℕ) : Set ℕ))
      (by
        rw [Set.disjoint_singleton_left]; simp)
    show Indep (MeasurableSpace.comap (Y j) (inferInstance : MeasurableSpace ℝ))
      (⨆ i ∈ Finset.range j, MeasurableSpace.comap (Y i) (inferInstance : MeasurableSpace ℝ)) μ
    simpa [Finset.mem_coe] using h
  have hc1 : μ[Y j | 𝒢 j] =ᵐ[μ] fun _ => μ[Y j] :=
    condExp_indep_eq (hY j).comap_le (𝒢.le j)
      (comap_measurable (Y j)).stronglyMeasurable hindep
  have hc2 : μ[fun ω => (Y j ω) ^ 2 | 𝒢 j] =ᵐ[μ] fun _ => μ[fun ω => (Y j ω) ^ 2] :=
    condExp_indep_eq (hY j).comap_le (𝒢.le j)
      (((comap_measurable (Y j)).pow_const 2)).stronglyMeasurable hindep
  have hc3 : μ[fun ω => (2 * S ω) * Y j ω | 𝒢 j] =ᵐ[μ] fun ω => (2 * S ω) * μ[Y j | 𝒢 j] ω :=
    condExp_mul_of_stronglyMeasurable_left (m := 𝒢 j) (hSm.const_mul 2).stronglyMeasurable hSYi hYi
  have hc4 : μ[fun ω => (S ω) ^ 2 | 𝒢 j] = fun ω => (S ω) ^ 2 :=
    condExp_of_stronglyMeasurable (𝒢.le j) (hSm.pow_const 2).stronglyMeasurable hS2i
  have hadd := condExp_add (hS2i.add hY2i) hSYi (𝒢 j)
  have hadd2 := condExp_add hS2i hY2i (𝒢 j)
  rw [hsplit]
  filter_upwards [hadd, hadd2, hc1, hc2, hc3] with ω a1 a2 a3 a4 a5
  have a6 : μ[(fun ω => S ω ^ 2) | 𝒢 j] ω = S ω ^ 2 := by rw [hc4]
  simp only [Pi.add_apply] at a1 a2 a6 ⊢
  rw [a1, a2, a6, a4, a5, a3, hmean j]
  simp [hS]

theorem integral_sq_partialSum {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) {B : ℝ} (hB : ∀ i ω, |Y i ω| ≤ B)
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ = 0) (m : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range m, Y i ω) ^ 2 ∂μ = ∑ i ∈ Finset.range m, ∫ ω, (Y i ω) ^ 2 ∂μ := by
  induction m with
  | zero => simp
  | succ j ih =>
    have h1 := integral_condExp (μ := μ) ((partialFiltration Y hY).le j)
      (f := fun ω => (∑ i ∈ Finset.range (j + 1), Y i ω) ^ 2)
    have h2 := integral_congr_ae (sq_partialSum_condExp μ hY hind hB hmean j)
    rw [← h1, h2, Finset.sum_range_succ, ← ih]
    have hbd : ∀ (f : Ω → ℝ) (C : ℝ), Measurable f → (∀ ω, |f ω| ≤ C) → Integrable f μ := by
      intro f C hf hC
      exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => by
        simpa [Real.norm_eq_abs] using hC ω)
    have hSb : ∀ ω, |∑ i ∈ Finset.range j, Y i ω| ≤ j * B := by
      intro ω
      calc _ ≤ ∑ i ∈ Finset.range j, |Y i ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range j, B := Finset.sum_le_sum (fun i _ => hB i ω)
        _ = j * B := by simp
    have hS2i : Integrable (fun ω => (∑ i ∈ Finset.range j, Y i ω) ^ 2) μ :=
      hbd _ ((j * B) ^ 2) ((Finset.measurable_sum _ (fun i _ => hY i)).pow_const 2) (fun ω => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hSb ω) 2)
    rw [integral_add hS2i (integrable_const _)]
    simp

theorem submartingale_sq_partialSum {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) {B : ℝ} (hB : ∀ i ω, |Y i ω| ≤ B)
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ = 0) :
    Submartingale (fun j ω => (∑ i ∈ Finset.range j, Y i ω) ^ 2) (partialFiltration Y hY) μ := by
  have hbd : ∀ (f : Ω → ℝ) (C : ℝ), Measurable f → (∀ ω, |f ω| ≤ C) → Integrable f μ := by
    intro f C hf hC
    exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => by
      simpa [Real.norm_eq_abs] using hC ω)
  have hSb : ∀ j ω, |∑ i ∈ Finset.range j, Y i ω| ≤ j * B := by
    intro j ω
    calc _ ≤ ∑ i ∈ Finset.range j, |Y i ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range j, B := Finset.sum_le_sum (fun i _ => hB i ω)
      _ = j * B := by simp
  have hint : ∀ j, Integrable (fun ω => (∑ i ∈ Finset.range j, Y i ω) ^ 2) μ := fun j =>
    hbd _ ((j * B) ^ 2) ((Finset.measurable_sum _ (fun i _ => hY i)).pow_const 2) (fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hSb j ω) 2)
  have hmeas : ∀ j, StronglyMeasurable[partialFiltration Y hY j]
      (fun ω => (∑ i ∈ Finset.range j, Y i ω) ^ 2) := by
    intro j
    have : Measurable[partialFiltration Y hY j] (fun ω => ∑ i ∈ Finset.range j, Y i ω) := by
      refine Finset.measurable_sum _ (fun i hi => ?_)
      exact (comap_measurable (Y i)).mono (le_iSup₂ (f := fun i (_ : i ∈ Finset.range j) =>
        MeasurableSpace.comap (Y i) (inferInstance : MeasurableSpace ℝ)) i hi) le_rfl
    exact (this.pow_const 2).stronglyMeasurable
  refine submartingale_nat hmeas hint (fun j => ?_)
  have h := sq_partialSum_condExp μ hY hind hB hmean j
  have hnn : 0 ≤ ∫ ω, (Y j ω) ^ 2 ∂μ := integral_nonneg (fun ω => sq_nonneg _)
  filter_upwards [h] with ω hω
  rw [hω]
  linarith

/-- **Kolmogorov's maximal inequality** for bounded independent centred increments. -/
theorem kolmogorov_max {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) {B : ℝ} (hB : ∀ i ω, |Y i ω| ≤ B)
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ = 0) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ε ^ 2 * μ.real {ω | ∃ j ≤ m, ε ≤ |∑ i ∈ Finset.range j, Y i ω|} ≤
      ∑ i ∈ Finset.range m, ∫ ω, (Y i ω) ^ 2 ∂μ := by
  have hsub := submartingale_sq_partialSum μ hY hind hB hmean
  have hnn : 0 ≤ (fun (j : ℕ) (ω : Ω) => (∑ i ∈ Finset.range j, Y i ω) ^ 2) :=
    fun j ω => sq_nonneg _
  have hεe : ((Real.toNNReal (ε ^ 2) : NNReal) : ℝ) = ε ^ 2 :=
    Real.coe_toNNReal _ (sq_nonneg _)
  have key := maximal_ineq hsub hnn (ε := Real.toNNReal (ε ^ 2)) m
  set A := {ω | ((Real.toNNReal (ε ^ 2) : NNReal) : ℝ) ≤
    (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
      fun k => (∑ i ∈ Finset.range k, Y i ω) ^ 2} with hA
  have hEA : {ω | ∃ j ≤ m, ε ≤ |∑ i ∈ Finset.range j, Y i ω|} ⊆ A := by
    rintro ω ⟨j, hj, hja⟩
    simp only [hA, Set.mem_ofPred_eq]
    rw [hεe]
    refine le_trans ?_ (Finset.le_sup' (fun k => (∑ i ∈ Finset.range k, Y i ω) ^ 2)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
    rw [← sq_abs (∑ i ∈ Finset.range j, Y i ω)]
    exact pow_le_pow_left₀ hε.le hja 2
  have hbd : ∀ (f : Ω → ℝ) (C : ℝ), Measurable f → (∀ ω, |f ω| ≤ C) → Integrable f μ := by
    intro f C hf hC
    exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => by
      simpa [Real.norm_eq_abs] using hC ω)
  have hSb : ∀ j ω, |∑ i ∈ Finset.range j, Y i ω| ≤ j * B := by
    intro j ω
    calc _ ≤ ∑ i ∈ Finset.range j, |Y i ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range j, B := Finset.sum_le_sum (fun i _ => hB i ω)
      _ = j * B := by simp
  have hIntS : Integrable (fun ω => (∑ i ∈ Finset.range m, Y i ω) ^ 2) μ :=
    hbd _ ((m * B) ^ 2) ((Finset.measurable_sum _ (fun i _ => hY i)).pow_const 2) (fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hSb m ω) 2)
  have hprod0 : 0 ≤ ∑ i ∈ Finset.range m, ∫ ω, (Y i ω) ^ 2 ∂μ :=
    Finset.sum_nonneg (fun i _ => integral_nonneg (fun ω => sq_nonneg _))
  have h1 : ∫ ω in A, (∑ i ∈ Finset.range m, Y i ω) ^ 2 ∂μ ≤
      ∑ i ∈ Finset.range m, ∫ ω, (Y i ω) ^ 2 ∂μ := by
    rw [← integral_sq_partialSum μ hY hind hB hmean m]
    exact setIntegral_le_integral hIntS (ae_of_all _ fun ω => sq_nonneg _)
  have key2 := key.trans (ENNReal.ofReal_le_ofReal h1)
  have key3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top key2
  rw [ENNReal.toReal_ofReal hprod0, ENNReal.toReal_mul, ENNReal.coe_toReal, hεe] at key3
  calc _ ≤ ε ^ 2 * μ.real A := mul_le_mul_of_nonneg_left (measureReal_mono hEA) (sq_nonneg _)
    _ ≤ _ := key3

end
end DirectedUST.Infrastructure.LimitTheory
