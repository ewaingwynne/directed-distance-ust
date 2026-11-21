module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.CutoffGlue
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.HalfPathWindow

/-!
# Half-line realization on the local carrier (packet F5)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F5; AUTO-14).

* `cutoff_marginals_projective`: the cutoff marginals `L N` are projective (uniqueness of weak
  limits);
* `cutoff_marginal_step`: `L (n+1)` is carried by the `stepWindow`-consistent tuples (a closed set,
  by `continuous_stepWindow`, hit by every tuple of a genuine path);
* `halfLine_local_fclt` (F5): there is a law `ν` on `CadlagLocal` with `ν.map (finiteCutoffWindows N)
  = L N` for all `N`, and `halfPath ζ k` converges in distribution to `ν`.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The law of the cutoff tuple of `halfPath ζ k`. -/
def halfPathLaw (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ)
    (k : ℕ) : ProbabilityMeasure CadlagLocal :=
  ⟨P.map (halfPath ζ k), inferInstance⟩

theorem halfPathLaw_map (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ)
    (hm : ∀ j, Measurable (ζ j)) (k N : ℕ) :
    ((halfPathLaw P ζ k).map (finiteCutoffWindows N) : Measure (LocalCutoffTuple N)) =
      P.map (fun ω => finiteCutoffWindows N (halfPath ζ k ω)) := by
  change (P.map (halfPath ζ k)).map (finiteCutoffWindows N) = _
  rw [Measure.map_map (finiteCutoffWindows_measurable N) (measurable_halfPath ζ hm k)]
  rfl

theorem tendsto_halfPathLaw_map (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ)
    (hm : ∀ j, Measurable (ζ j)) (N : ℕ) (L : ProbabilityMeasure (LocalCutoffTuple N))
    (hL : TendstoInDistribution (fun (k : ℕ) (ω : Ω) => finiteCutoffWindows N (halfPath ζ k ω))
      atTop (id : LocalCutoffTuple N → LocalCutoffTuple N) (fun _ => P)
      (L : Measure (LocalCutoffTuple N))) :
    Tendsto (fun k => (halfPathLaw P ζ k).map (finiteCutoffWindows N)) atTop (𝓝 L) := by
  have h := hL.tendsto
  have hid : (⟨(L : Measure (LocalCutoffTuple N)).map id, inferInstance⟩ :
      ProbabilityMeasure (LocalCutoffTuple N)) = L := Subtype.ext Measure.map_id
  rw [hid] at h
  refine h.congr fun k => ?_
  exact Subtype.ext (halfPathLaw_map P ζ hm k N).symm

/-- Uniqueness of weak limits makes the cutoff marginals projective. -/
theorem cutoff_marginals_projective (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ)
    (hm : ∀ j, Measurable (ζ j)) (L : (N : ℕ) → ProbabilityMeasure (LocalCutoffTuple N))
    (hL : ∀ N, TendstoInDistribution (fun (k : ℕ) (ω : Ω) => finiteCutoffWindows N (halfPath ζ k ω))
      atTop (id : LocalCutoffTuple N → LocalCutoffTuple N) (fun _ => P)
      (L N : Measure (LocalCutoffTuple N))) (N : ℕ) :
    (L (N + 1)).map (tupleRestrict N) = L N := by
  have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_halfPathLaw_map P ζ hm (N + 1) (L (N + 1)) (hL (N + 1))) (continuous_tupleRestrict N)
  have h2 := tendsto_halfPathLaw_map P ζ hm N (L N) (hL N)
  have heq : ∀ k, ((halfPathLaw P ζ k).map (finiteCutoffWindows (N + 1))).map (tupleRestrict N) =
      (halfPathLaw P ζ k).map (finiteCutoffWindows N) := by
    intro k
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map (continuous_tupleRestrict N).measurable
      (finiteCutoffWindows_measurable (N + 1))
  exact tendsto_nhds_unique (h1.congr heq) h2

/-- The cutoff marginals are carried by the `stepWindow`-consistent tuples. -/
theorem cutoff_marginal_step (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ)
    (hm : ∀ j, Measurable (ζ j)) (n : ℕ) (L : ProbabilityMeasure (LocalCutoffTuple (n + 1)))
    (hL : TendstoInDistribution
      (fun (k : ℕ) (ω : Ω) => finiteCutoffWindows (n + 1) (halfPath ζ k ω))
      atTop (id : LocalCutoffTuple (n + 1) → LocalCutoffTuple (n + 1)) (fun _ => P)
      (L : Measure (LocalCutoffTuple (n + 1)))) :
    (L : Measure (LocalCutoffTuple (n + 1)))
      {τ | τ ⟨n, by omega⟩ = stepWindow n (τ ⟨n + 1, by omega⟩)} = 1 := by
  set C : Set (LocalCutoffTuple (n + 1)) :=
    {τ | τ ⟨n, by omega⟩ = stepWindow n (τ ⟨n + 1, by omega⟩)} with hC
  have hCc : IsClosed C :=
    isClosed_eq (continuous_apply _)
      ((continuous_stepWindow n).comp (continuous_apply _))
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (tendsto_halfPathLaw_map P ζ hm (n + 1) L hL) hCc
  have hone : ∀ k, ((halfPathLaw P ζ k).map (finiteCutoffWindows (n + 1)) :
      Measure (LocalCutoffTuple (n + 1))) C = 1 := by
    intro k
    have hae : AEMeasurable (fun ω => finiteCutoffWindows (n + 1) (halfPath ζ k ω)) P :=
      ((finiteCutoffWindows_measurable (n + 1)).comp (measurable_halfPath ζ hm k)).aemeasurable
    rw [halfPathLaw_map P ζ hm k (n + 1), Measure.map_apply_of_aemeasurable hae hCc.measurableSet]
    have : (fun ω => finiteCutoffWindows (n + 1) (halfPath ζ k ω)) ⁻¹' C = univ := by
      refine Set.eq_univ_of_forall fun ω => ?_
      exact (finiteCutoffWindows_step (halfPath ζ k ω) n).symm
    rw [this]
    exact measure_univ
  simp only [hone] at h1
  rw [limsup_const] at h1
  exact le_antisymm prob_le_one h1

/-- Convergence of every cutoff marginal gives convergence in law of `halfPath ζ k` to any law
with those cutoff marginals. -/
theorem tendstoInDistribution_halfPath_of_marginals (P : Measure Ω) [IsProbabilityMeasure P]
    (ζ : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (ζ j))
    (L : (N : ℕ) → ProbabilityMeasure (LocalCutoffTuple N))
    (hL : ∀ N, TendstoInDistribution (fun (k : ℕ) (ω : Ω) => finiteCutoffWindows N (halfPath ζ k ω))
      atTop (id : LocalCutoffTuple N → LocalCutoffTuple N) (fun _ => P)
      (L N : Measure (LocalCutoffTuple N)))
    (ν : ProbabilityMeasure CadlagLocal) (hν : ∀ N, ν.map (finiteCutoffWindows N) = L N) :
    TendstoInDistribution (fun (k : ℕ) (ω : Ω) => halfPath ζ k ω) atTop
      (id : CadlagLocal → CadlagLocal) (fun _ => P) (ν : Measure CadlagLocal) := by
  refine ⟨fun k => (measurable_halfPath ζ hm k).aemeasurable, measurable_id.aemeasurable, ?_⟩
  have hid : (⟨(ν : Measure CadlagLocal).map id, inferInstance⟩ : ProbabilityMeasure CadlagLocal) =
      ν := Subtype.ext Measure.map_id
  rw [hid]
  exact tendsto_of_tendsto_finiteCutoffWindows (halfPathLaw P ζ) _ fun N => by
    rw [hν N]
    exact tendsto_halfPathLaw_map P ζ hm N (L N) (hL N)

/-- Consistency of consecutive windows, as a measurable subset of compatible sequences. -/
theorem measurableSet_step_trajectory (n : ℕ) :
    MeasurableSet {y : CutoffTrajectory | lastWindow y n = stepWindow n (lastWindow y (n + 1))} := by
  have hC : IsClosed {τ : LocalCutoffTuple (n + 1) |
      τ ⟨n, by omega⟩ = stepWindow n (τ ⟨n + 1, by omega⟩)} :=
    isClosed_eq (continuous_apply _) ((continuous_stepWindow n).comp (continuous_apply _))
  have hcoord : Measurable (fun y : CutoffTrajectory => y.1 (n + 1)) :=
    (measurable_pi_apply (n + 1)).comp measurable_subtype_coe
  have : {y : CutoffTrajectory | lastWindow y n = stepWindow n (lastWindow y (n + 1))} =
      (fun y : CutoffTrajectory => y.1 (n + 1)) ⁻¹'
        {τ : LocalCutoffTuple (n + 1) | τ ⟨n, by omega⟩ = stepWindow n (τ ⟨n + 1, by omega⟩)} := by
    ext y
    have h1 : lastWindow y n = y.1 (n + 1) ⟨n, by omega⟩ :=
      (coord_eq_last y n (n + 1) (by omega)).symm
    simp only [mem_ofPred_eq, mem_preimage, h1]
    rfl
  rw [this]
  exact hcoord hC.measurableSet

theorem measurableSet_goodTrajectory : MeasurableSet GoodTrajectory := by
  have : GoodTrajectory = ⋂ n : ℕ,
      {y : CutoffTrajectory | lastWindow y n = stepWindow n (lastWindow y (n + 1))} := by
    ext y; simp [GoodTrajectory]
  rw [this]
  exact MeasurableSet.iInter measurableSet_step_trajectory

theorem measurable_glueTrajectory : Measurable glueTrajectory := by
  classical
  apply measurable_of_measurable_finiteCutoffWindows
  intro N
  have hc : Measurable (fun y : CutoffTrajectory => y.1 N) :=
    (measurable_pi_apply N).comp measurable_subtype_coe
  have : (fun y : CutoffTrajectory => finiteCutoffWindows N (glueTrajectory y)) =
      fun y => if y ∈ GoodTrajectory then y.1 N else
        finiteCutoffWindows N ⟨fun _ => 0, IsCadlag.const⟩ := by
    funext y
    by_cases hy : y ∈ GoodTrajectory
    · simp only [hy, ite_true]
      exact finiteCutoffWindows_glueTrajectory hy N
    · simp only [hy, ite_false, glueTrajectory, dite_false]
  rw [this]
  exact Measurable.ite measurableSet_goodTrajectory hc measurable_const

/-- **F5.** Half-line realization on the local carrier, with the cutoff marginals pinned. -/
theorem halfLine_local_fclt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (ζ j))
    (L : (N : ℕ) → ProbabilityMeasure (LocalCutoffTuple N))
    (hL : ∀ N, TendstoInDistribution (fun (k : ℕ) (ω : Ω) => finiteCutoffWindows N (halfPath ζ k ω))
      atTop (id : LocalCutoffTuple N → LocalCutoffTuple N) (fun _ => P)
      (L N : Measure (LocalCutoffTuple N))) :
    ∃ ν : ProbabilityMeasure CadlagLocal, (∀ N, ν.map (finiteCutoffWindows N) = L N) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : Ω) => halfPath ζ k ω) atTop
        (id : CadlagLocal → CadlagLocal) (fun _ => P) (ν : Measure CadlagLocal) := by
  have hproj := cutoff_marginals_projective P ζ hm L hL
  obtain ⟨PY, hPY⟩ := projectiveProbabilityOnInverseLimit (X := LocalCutoffTuple) tupleRestrict
    (fun N => (continuous_tupleRestrict N).measurable) L
    (fun N => congrArg ProbabilityMeasure.toMeasure (hproj N))
  -- the realization is a.s. consistent
  have hSae : ∀ n, ∀ᵐ y ∂(PY : Measure CutoffTrajectory),
      lastWindow y n = stepWindow n (lastWindow y (n + 1)) := by
    intro n
    have hone := cutoff_marginal_step P ζ hm n (L (n + 1)) (hL (n + 1))
    have hcoord : Measurable (fun y : CutoffTrajectory => y.1 (n + 1)) :=
      (measurable_pi_apply (n + 1)).comp measurable_subtype_coe
    have hC : IsClosed {τ : LocalCutoffTuple (n + 1) |
        τ ⟨n, by omega⟩ = stepWindow n (τ ⟨n + 1, by omega⟩)} :=
      isClosed_eq (continuous_apply _) ((continuous_stepWindow n).comp (continuous_apply _))
    have hset := measurableSet_step_trajectory n
    rw [ae_iff]
    have : (PY : Measure CutoffTrajectory)
        {y | lastWindow y n = stepWindow n (lastWindow y (n + 1))} = 1 := by
      have e : {y : CutoffTrajectory | lastWindow y n = stepWindow n (lastWindow y (n + 1))} =
          (fun y : CutoffTrajectory => y.1 (n + 1)) ⁻¹'
            {τ : LocalCutoffTuple (n + 1) |
              τ ⟨n, by omega⟩ = stepWindow n (τ ⟨n + 1, by omega⟩)} := by
        ext y
        have h1 : lastWindow y n = y.1 (n + 1) ⟨n, by omega⟩ :=
          (coord_eq_last y n (n + 1) (by omega)).symm
        simp only [mem_ofPred_eq, mem_preimage, h1]
        rfl
      rw [e, ← Measure.map_apply hcoord hC.measurableSet, hPY (n + 1)]
      exact hone
    exact (prob_compl_eq_zero_iff hset).mpr this
  have hgood : ∀ᵐ y ∂(PY : Measure CutoffTrajectory), y ∈ GoodTrajectory := by
    filter_upwards [ae_all_iff.2 hSae] with y hy using hy
  have hfin : ∀ N, (PY.map glueTrajectory).map (finiteCutoffWindows N) = L N := by
    intro N
    apply ProbabilityMeasure.toMeasure_injective
    change ((PY : Measure CutoffTrajectory).map glueTrajectory).map (finiteCutoffWindows N) = _
    rw [Measure.map_map (finiteCutoffWindows_measurable N) measurable_glueTrajectory]
    have : (finiteCutoffWindows N ∘ glueTrajectory) =ᵐ[(PY : Measure CutoffTrajectory)]
        (fun y : CutoffTrajectory => y.1 N) := by
      filter_upwards [hgood] with y hy
      exact finiteCutoffWindows_glueTrajectory hy N
    rw [Measure.map_congr this]
    exact hPY N
  exact ⟨PY.map glueTrajectory, hfin,
    tendstoInDistribution_halfPath_of_marginals P ζ hm L hL _ hfin⟩

end

end

end DirectedUST.Infrastructure.HeavyTail
