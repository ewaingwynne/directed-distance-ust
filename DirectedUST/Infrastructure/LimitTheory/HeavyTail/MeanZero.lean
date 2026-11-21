module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.PartitionJumps
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.LocalEval
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.TailBounds
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.UnifIntegrable
public import DirectedDistances.Probability.SkorokhodJ1WindowDEval
public import DirectedDistances.Probability.HeavyTailMaximal
public import DirectedDistances.Probability.SkorokhodJ1WindowConvergence

/-!
# Mean zero of the half-line limit (packet F6c) and the pair theorem

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F6c and the pair theorem; AUTO-14).

* `continuousAt_cadlagLocal_eval`: evaluation at a continuity time of the path is continuous on
  the local carrier;
* `integrable_meanZero_of_halfPath`: the time-one marginal of a weak limit of half paths is
  integrable with mean zero (uniform integrability from `heavyTail_maximal`);
* `halfLine_fclt_pair`: the pair theorem with the full frozen predicate
  `IsStrictStableUpwardLevyLaw (3 / 2)`.
-/
open MeasureTheory ProbabilityTheory Filter Asymptotics Set Topology
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

/-- Evaluation at a time of continuity of the path is continuous at that path in the local carrier. -/
theorem continuousAt_cadlagLocal_eval (x : CadlagLocal) (t : Set.Ici (0 : ℝ))
    (h : ContinuousAt x.1 t) : ContinuousAt (fun y : CadlagLocal => y.1 t) x := by
  obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
  have htN : (t : ℝ) < (N : ℝ) + 1 := by linarith
  let w : J1Window ((N : ℝ) + 1) := ⟨t, t.2, htN.le⟩
  have hwin : ContinuousAt (fun s : J1Window ((N : ℝ) + 1) =>
      (finiteCutoffWindows N x ⟨N, by omega⟩).path.1 s) w := by
    change ContinuousAt (fun s : J1Window ((N : ℝ) + 1) =>
      x.1 (localWindowTime s) * localCutoff N (localWindowTime s)) w
    have h1 : ContinuousAt (fun s : J1Window ((N : ℝ) + 1) => x.1 (localWindowTime s)) w :=
      ContinuousAt.comp (g := x.1) (f := localWindowTime) h localWindowTime_continuous.continuousAt
    exact h1.mul ((localCutoff_continuous N).continuousAt.comp
      localWindowTime_continuous.continuousAt)
  have h2 := j1WindowD_eval_continuousAt (T := (N : ℝ) + 1) (by positivity)
    (finiteCutoffWindows N x ⟨N, by omega⟩) w hwin
  have hc : ContinuousAt (fun y : CadlagLocal => finiteCutoffWindows N y ⟨N, by omega⟩) x :=
    ((continuous_apply _).comp (finiteCutoffWindows_continuous N)).continuousAt
  have h3 := ContinuousAt.comp (g := fun z : J1WindowD ((N : ℝ) + 1) (by positivity) => z.path.1 w)
    (f := fun y : CadlagLocal => finiteCutoffWindows N y ⟨N, by omega⟩) h2 hc
  have heq : (fun y : CadlagLocal => y.1 t) = (fun z : J1WindowD ((N : ℝ) + 1) (by positivity) =>
      z.path.1 w) ∘ (fun y : CadlagLocal => finiteCutoffWindows N y ⟨N, by omega⟩) := by
    funext y
    exact (finiteCutoffWindows_apply_of_le N y t t.2 hN).symm
  rw [heq]
  exact h3

section MeanZero

/-- The time-one value of the rescaled half-line path: `(k+1)^{-2/3} ∑_{j < k+1} ζ j`. -/
theorem halfPathZero_evalAt_one {Ω : Type*} (ζ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    DirectedUST.evalAt 1 (halfPathZero ζ k ω) =
      (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * ∑ j ∈ Finset.range (k + 1), ζ j ω := by
  simp [DirectedUST.evalAt, halfPathZero, halfPath, partialSumZ]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Uniform integrability of the time-one marginals of the half paths, from the maximal
inequality. -/
theorem unifInt_halfPath_one (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ)
    (hm : ∀ j, Measurable (ζ j)) (hi : iIndepFun ζ P)
    (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    (hint : Integrable (ζ 0) P) (hmean : ∫ ω, ζ 0 ω ∂P = 0) (c : ℝ)
    (hup : (fun x : ℝ => P.real {ω | x ≤ ζ 0 ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P.real {ω | ζ 0 ω ≤ -x} ≤ C * Real.exp (-(c₁ * x))) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ k : ℕ,
      ∫ y in {y : ℝ | M < |y|}, |y| ∂(P.map (fun ω =>
        (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * ∑ j ∈ Finset.range (k + 1), ζ j ω)) ≤ ε := by
  obtain ⟨C, hC, hCt⟩ := powerTailBound_of_tails P (ζ 0) (hm 0) c hup hlow
  obtain ⟨C', hC', hmax⟩ := DirectedDistances.Probability.heavyTail_maximal hm hi hd (3 / 2) C
    (by norm_num) (by norm_num) hC (fun x hx => by simpa using hCt x hx) (Or.inr ⟨by norm_num, hint, hmean⟩)
  intro ε hε
  refine ⟨max 1 ((3 * C' / ε) ^ 2), fun k => ?_⟩
  set Y : Ω → ℝ := fun ω =>
    (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * ∑ j ∈ Finset.range (k + 1), ζ j ω with hY
  have hYm : Measurable Y :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ => hm j)
  have hN : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have htailY : ∀ x : ℝ, 1 ≤ x → P.real {ω | x < |Y ω|} ≤ C' * x ^ (-(3 / 2 : ℝ)) := by
    intro x hx
    have hsub : {ω | x < |Y ω|} ⊆ {ω | ∃ j ≤ k + 1,
        x * ((k + 1 : ℕ) : ℝ) ^ (1 / (3 / 2 : ℝ)) < |∑ i ∈ Finset.range j, ζ i ω|} := by
      intro ω hω
      refine ⟨k + 1, le_rfl, ?_⟩
      have hω' : x < |Y ω| := hω
      rw [hY, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hN _)] at hω'
      have h23 : (1 / (3 / 2 : ℝ)) = 2 / 3 := by norm_num
      rw [h23]
      have := mul_lt_mul_of_pos_left hω' (Real.rpow_pos_of_pos hN (2 / 3 : ℝ))
      have e : ((k + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) *
          |∑ j ∈ Finset.range (k + 1), ζ j ω|) = |∑ j ∈ Finset.range (k + 1), ζ j ω| := by
        rw [← mul_assoc, ← Real.rpow_add hN, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [e, mul_comm] at this
      exact this
    exact (measureReal_mono hsub).trans (hmax (k + 1) (by omega) x hx)
  have hM1 : (1 : ℝ) ≤ max 1 ((3 * C' / ε) ^ 2) := le_max_left _ _
  have hb := integral_indicator_abs_le P Y hYm C' hC'.le htailY _ hM1
  have hset : MeasurableSet {y : ℝ | max 1 ((3 * C' / ε) ^ 2) < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [← integral_indicator hset, integral_map hYm.aemeasurable
    ((continuous_abs.measurable.indicator hset).aestronglyMeasurable)]
  refine hb.trans ?_
  set M := max 1 ((3 * C' / ε) ^ 2) with hM
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  have hsq : 3 * C' / ε ≤ M ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc 3 * C' / ε = Real.sqrt ((3 * C' / ε) ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt M := Real.sqrt_le_sqrt (le_max_right _ _)
  have hpos : 0 < M ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hM0 _
  rw [Real.rpow_neg hM0.le, mul_assoc]
  have h3 : 3 * C' * (M ^ (1 / 2 : ℝ))⁻¹ ≤ ε := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    have := (div_le_iff₀ hε).mp hsq
    linarith
  simpa [mul_assoc] using h3


/-- Evaluation at time `1` is continuous at every zero-at-zero path that is continuous at `1`. -/
theorem continuousAt_evalAt_one (x : CadlagLocalZero)
    (h : ContinuousAt x.1.1 (⟨1, zero_le_one⟩ : Set.Ici (0 : ℝ))) :
    ContinuousAt (DirectedUST.evalAt 1) x := by
  have h1 := continuousAt_cadlagLocal_eval x.1 ⟨1, zero_le_one⟩ h
  have h2 : ContinuousAt (fun y : CadlagLocalZero => y.1.1 ⟨1, zero_le_one⟩) x :=
    ContinuousAt.comp (g := fun y : CadlagLocal => y.1 ⟨1, zero_le_one⟩) (f := Subtype.val)
      h1 continuous_subtype_val.continuousAt
  have heq : DirectedUST.evalAt 1 = fun y : CadlagLocalZero => y.1.1 ⟨1, zero_le_one⟩ := by
    funext y
    simp [DirectedUST.evalAt]
  rw [heq]
  exact h2

/-- **F6c, abstract form.**  If the half paths converge in distribution to `μ` and `evalAt 1` is
`μ`-almost surely continuous, then the time-one marginal of `μ` is integrable with mean zero. -/
theorem integrable_meanZero_of_halfPath (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ)
    (hm : ∀ j, Measurable (ζ j)) (hi : iIndepFun ζ P)
    (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    (hint : Integrable (ζ 0) P) (hmean : ∫ ω, ζ 0 ω ∂P = 0) (c : ℝ)
    (hup : (fun x : ℝ => P.real {ω | x ≤ ζ 0 ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P.real {ω | ζ 0 ω ≤ -x} ≤ C * Real.exp (-(c₁ * x)))
    (μ : ProbabilityMeasure CadlagLocalZero)
    (hconv : TendstoInDistribution (fun (k : ℕ) (ω : Ω) => halfPathZero ζ k ω) atTop
      (id : CadlagLocalZero → CadlagLocalZero) (fun _ => P) (μ : Measure CadlagLocalZero))
    (hcont : ∀ᵐ x ∂(μ : Measure CadlagLocalZero), ContinuousAt (DirectedUST.evalAt 1) x) :
    Integrable (DirectedUST.evalAt 1) (μ : Measure CadlagLocalZero) ∧
      ∫ x, DirectedUST.evalAt 1 x ∂(μ : Measure CadlagLocalZero) = 0 := by
  set Y : ℕ → Ω → ℝ := fun k ω =>
    (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * ∑ j ∈ Finset.range (k + 1), ζ j ω with hY
  have hYm : ∀ k, Measurable (Y k) := fun k =>
    measurable_const.mul (Finset.measurable_sum _ fun j _ => hm j)
  have hevm : Measurable (DirectedUST.evalAt 1) := measurable_evalAt 1
  have hYeq : ∀ k, Y k = DirectedUST.evalAt 1 ∘ halfPathZero ζ k := fun k => by
    funext ω
    exact (halfPathZero_evalAt_one ζ k ω).symm
  let μn : ℕ → ProbabilityMeasure ℝ := fun k =>
    ⟨P.map (Y k), inferInstance⟩
  have hT : Tendsto μn atTop (𝓝 (μ.map (DirectedUST.evalAt 1))) := by
    have h0 := hconv.tendsto
    have hid : (⟨(μ : Measure CadlagLocalZero).map id, inferInstance⟩ :
        ProbabilityMeasure CadlagLocalZero) = μ := Subtype.ext Measure.map_id
    rw [hid] at h0
    have h1 := tendsto_map_of_ae_continuousAt _ μ h0 (DirectedUST.evalAt 1) hevm hcont
    refine h1.congr fun k => ?_
    apply Subtype.ext
    refine (ProbabilityMeasure.toMeasure_map _).trans ?_
    change Measure.map (DirectedUST.evalAt 1) (P.map (halfPathZero ζ k)) = P.map (Y k)
    have hmz : Measurable (halfPathZero ζ k) := (measurable_halfPath ζ hm k).subtype_mk
    rw [Measure.map_map hevm hmz, ← hYeq]
  have hintn : ∀ k, Integrable id (μn k : Measure ℝ) := fun k => by
    change Integrable id (P.map (Y k))
    rw [integrable_map_measure aestronglyMeasurable_id (hYm k).aemeasurable]
    have hj : ∀ j, Integrable (ζ j) P := fun j => (hd j).integrable_iff.mpr hint
    exact (integrable_finsetSum _ fun j _ => hj j).const_mul _
  have hmeann : ∀ k, ∫ y, y ∂(μn k : Measure ℝ) = 0 := fun k => by
    change ∫ y, y ∂(P.map (Y k)) = 0
    rw [integral_map (f := fun y : ℝ => y) (hYm k).aemeasurable aestronglyMeasurable_id]
    simp only [hY]
    rw [integral_const_mul]
    have hj : ∀ j, Integrable (ζ j) P := fun j => (hd j).integrable_iff.mpr hint
    rw [integral_finsetSum _ fun j _ => hj j]
    have : ∀ j, ∫ ω, ζ j ω ∂P = 0 := fun j => by rw [(hd j).integral_eq, hmean]
    simp [this]
  have hUI := unifInt_halfPath_one P ζ hm hi hd hint hmean c hup hlow
  obtain ⟨hI, hM⟩ := integrable_meanZero_of_tendsto_unifInt μn _ hT hintn hmeann hUI
  rw [ProbabilityMeasure.toMeasure_map] at hI hM
  refine ⟨?_, ?_⟩
  · exact (integrable_map_measure aestronglyMeasurable_id hevm.aemeasurable).mp hI
  · have := integral_map (f := fun y : ℝ => y) hevm.aemeasurable aestronglyMeasurable_id
      (μ := (μ : Measure CadlagLocalZero))
    rw [this] at hM
    exact hM

end MeanZero

section Pair

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- The pair theorem with Lévy fields, additionally recording that the limit has no fixed
discontinuity at time `1` (the input of the mean-zero transfer). -/
theorem halfLine_fclt_pair_cont
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (ζ₁ : ℕ → Ω₁ → ℝ) (ζ₂ : ℕ → Ω₂ → ℝ) (c : ℝ) (hc : 0 < c)
    (hm₁ : ∀ j, Measurable (ζ₁ j)) (hi₁ : iIndepFun ζ₁ P₁)
    (hd₁ : ∀ j, IdentDistrib (ζ₁ j) (ζ₁ 0) P₁ P₁)
    (hint₁ : Integrable (ζ₁ 0) P₁) (hmean₁ : ∫ ω, ζ₁ 0 ω ∂P₁ = 0)
    (hup₁ : (fun x : ℝ => P₁.real {ω | x ≤ ζ₁ 0 ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow₁ : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P₁.real {ω | ζ₁ 0 ω ≤ -x} ≤ C * Real.exp (-(c₁ * x)))
    (hm₂ : ∀ j, Measurable (ζ₂ j)) (hi₂ : iIndepFun ζ₂ P₂)
    (hd₂ : ∀ j, IdentDistrib (ζ₂ j) (ζ₂ 0) P₂ P₂)
    (hint₂ : Integrable (ζ₂ 0) P₂) (hmean₂ : ∫ ω, ζ₂ 0 ω ∂P₂ = 0)
    (hup₂ : (fun x : ℝ => P₂.real {ω | x ≤ ζ₂ 0 ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow₂ : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P₂.real {ω | ζ₂ 0 ω ≤ -x} ≤ C * Real.exp (-(c₁ * x))) :
    ∃ μ : ProbabilityMeasure CadlagLocalZero,
      TendstoInDistribution (fun (k : ℕ) (ω : Ω₁) => halfPathZero ζ₁ k ω) atTop
        (id : CadlagLocalZero → CadlagLocalZero) (fun _ => P₁) (μ : Measure CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : Ω₂) => halfPathZero ζ₂ k ω) atTop
        (id : CadlagLocalZero → CadlagLocalZero) (fun _ => P₂) (μ : Measure CadlagLocalZero) ∧
      LevyFieldsNoMean (μ : Measure CadlagLocalZero) ∧
      ∀ᵐ x ∂(μ : Measure CadlagLocalZero), ContinuousAt (DirectedUST.evalAt 1) x := by
  obtain ⟨ν, h₁, h₂, h0, hcont, hpart⟩ := halfLine_local_pair_of_tails P₁ P₂ ζ₁ ζ₂ c hc hm₁ hi₁
    hd₁ hint₁ hmean₁ hup₁ hlow₁ hm₂ hi₂ hd₂ hint₂ hmean₂ hup₂ hlow₂
  obtain ⟨μ, hmap, hμ₁⟩ := tendstoInDistribution_zero_of_local P₁ (halfPathZero ζ₁) ν h0 h₁
  obtain ⟨μ', hmap', hμ₂⟩ := tendstoInDistribution_zero_of_local P₂ (halfPathZero ζ₂) ν h0 h₂
  have hemb : MeasurableEmbedding (Subtype.val : CadlagLocalZero → CadlagLocal) :=
    MeasurableEmbedding.subtype_coe isClosed_cadlagLocal_zero.measurableSet
  have hμμ' : μ' = μ := by
    apply Subtype.ext
    calc (μ' : Measure CadlagLocalZero)
        = Measure.comap Subtype.val (Measure.map Subtype.val (μ' : Measure CadlagLocalZero)) :=
          (hemb.comap_map _).symm
      _ = Measure.comap Subtype.val (Measure.map Subtype.val (μ : Measure CadlagLocalZero)) := by
          rw [hmap', hmap]
      _ = μ := hemb.comap_map _
  subst hμμ'
  refine ⟨μ', hμ₁, hμ₂, ?_, ?_⟩
  · have hchar : StablePartitionChar (tailKappa c) (μ' : Measure CadlagLocalZero) :=
      stablePartitionChar_of_local (tailKappa c) _ (ν : Measure CadlagLocal) hmap hpart
    obtain ⟨hind, hstat, hstab, hnd⟩ :=
      levy_of_stablePartitionChar (tailKappa c) (μ' : Measure CadlagLocalZero)
        (tailKappa_im_pos c hc) hchar
    refine ⟨inferInstance, hind, hstat, hstab, hnd, ?_⟩
    have hae := ae_upwardJumps_of_tendsto P₁ ζ₁ hd₁ hlow₁ ν h₁
    rw [← hmap] at hae
    exact ae_of_ae_map measurable_subtype_coe.aemeasurable hae
  · have hae := hcont ⟨1, zero_le_one⟩
    rw [← hmap] at hae
    have hae' := ae_of_ae_map measurable_subtype_coe.aemeasurable hae
    filter_upwards [hae'] with x hx
    exact continuousAt_evalAt_one x hx

/-- **The pair theorem** (design §3.2): two i.i.d. mean-zero sequences with the same upper tail
constant `c` and exponential lower tails have half-line paths converging to one law `μ` on the
zero-at-zero carrier, and `μ` is a strict `3/2`-stable upward Lévy law. -/
theorem halfLine_fclt_pair
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (ζ₁ : ℕ → Ω₁ → ℝ) (ζ₂ : ℕ → Ω₂ → ℝ) (c : ℝ) (hc : 0 < c)
    (hm₁ : ∀ j, Measurable (ζ₁ j)) (hi₁ : iIndepFun ζ₁ P₁)
    (hd₁ : ∀ j, IdentDistrib (ζ₁ j) (ζ₁ 0) P₁ P₁)
    (hint₁ : Integrable (ζ₁ 0) P₁) (hmean₁ : ∫ ω, ζ₁ 0 ω ∂P₁ = 0)
    (hup₁ : (fun x : ℝ => P₁.real {ω | x ≤ ζ₁ 0 ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow₁ : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P₁.real {ω | ζ₁ 0 ω ≤ -x} ≤ C * Real.exp (-(c₁ * x)))
    (hm₂ : ∀ j, Measurable (ζ₂ j)) (hi₂ : iIndepFun ζ₂ P₂)
    (hd₂ : ∀ j, IdentDistrib (ζ₂ j) (ζ₂ 0) P₂ P₂)
    (hint₂ : Integrable (ζ₂ 0) P₂) (hmean₂ : ∫ ω, ζ₂ 0 ω ∂P₂ = 0)
    (hup₂ : (fun x : ℝ => P₂.real {ω | x ≤ ζ₂ 0 ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow₂ : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P₂.real {ω | ζ₂ 0 ω ≤ -x} ≤ C * Real.exp (-(c₁ * x))) :
    ∃ μ : ProbabilityMeasure CadlagLocalZero,
      DirectedUST.IsStrictStableUpwardLevyLaw (3 / 2) (μ : Measure CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : Ω₁) => halfPathZero ζ₁ k ω) atTop
        (id : CadlagLocalZero → CadlagLocalZero) (fun _ => P₁) (μ : Measure CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : Ω₂) => halfPathZero ζ₂ k ω) atTop
        (id : CadlagLocalZero → CadlagLocalZero) (fun _ => P₂) (μ : Measure CadlagLocalZero) := by
  obtain ⟨μ, h₁, h₂, hL, hcont⟩ := halfLine_fclt_pair_cont P₁ P₂ ζ₁ ζ₂ c hc hm₁ hi₁ hd₁ hint₁
    hmean₁ hup₁ hlow₁ hm₂ hi₂ hd₂ hint₂ hmean₂ hup₂ hlow₂
  exact ⟨μ, hL.toLaw (integrable_meanZero_of_halfPath P₁ ζ₁ hm₁ hi₁ hd₁ hint₁ hmean₁ c hup₁
    hlow₁ μ h₁ hcont), h₁, h₂⟩

end Pair


end

end

end DirectedUST.Infrastructure.HeavyTail
