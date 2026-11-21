module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.Cutoff
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.LocalEval
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.Basic

/-!
# Transfer from the local carrier to the zero-at-zero carrier (packet F6e)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F6e; AUTO-14).

* `continuous_cadlagLocal_eval_zero`, `isClosed_cadlagLocal_zero`: `{x | x 0 = 0}` is closed in
  `CadlagLocal`;
* `tendstoInDistribution_zero_of_local` (F6e): a sequence of random paths in `CadlagLocalZero`
  that converges in distribution in `CadlagLocal` to a law carried by `{x | x 0 = 0}` converges
  in distribution in `CadlagLocalZero` to the corresponding law.
-/

open MeasureTheory Filter
open DirectedDistances.Probability
open scoped Topology

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

/-- Evaluation at time `0` is continuous on the local carrier. -/
theorem continuous_cadlagLocal_eval_zero :
    Continuous (fun x : CadlagLocal => x.1 ⟨0, le_rfl⟩) := by
  have hc : Continuous (fun x : CadlagLocal => finiteCutoffWindows 0 x ⟨0, by omega⟩) :=
    (continuous_apply _).comp (finiteCutoffWindows_continuous 0)
  have := (continuous_j1WindowD_eval_zero (T := (((0 : ℕ) : ℝ) + 1)) (by positivity)).comp hc
  convert this using 1
  funext x
  exact (finiteCutoffWindows_apply_of_le 0 x 0 le_rfl (by simp)).symm

/-- The paths vanishing at `0` form a closed subset of the local carrier. -/
theorem isClosed_cadlagLocal_zero : IsClosed {x : CadlagLocal | x.1 ⟨0, le_rfl⟩ = 0} :=
  isClosed_eq continuous_cadlagLocal_eval_zero continuous_const

/-- F6e: transfer from the local carrier to the zero-at-zero subtype. -/
theorem tendstoInDistribution_zero_of_local {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (p : ℕ → Ω → CadlagLocalZero)
    (ν : ProbabilityMeasure CadlagLocal)
    (hν : (ν : Measure CadlagLocal) {x | x.1 ⟨0, le_rfl⟩ = 0} = 1)
    (h : TendstoInDistribution (fun k ω => (p k ω).1) atTop (id : CadlagLocal → CadlagLocal)
      (fun _ => P) (ν : Measure CadlagLocal)) :
    ∃ μ : ProbabilityMeasure CadlagLocalZero,
      (μ : Measure CadlagLocalZero).map Subtype.val = (ν : Measure CadlagLocal) ∧
      TendstoInDistribution p atTop (id : CadlagLocalZero → CadlagLocalZero) (fun _ => P)
        (μ : Measure CadlagLocalZero) := by
  set Z : Set CadlagLocal := {x | x.1 ⟨0, le_rfl⟩ = 0} with hZ
  have hZc : IsClosed Z := isClosed_cadlagLocal_zero
  have hZm : MeasurableSet Z := hZc.measurableSet
  have hemb : MeasurableEmbedding (Subtype.val : CadlagLocalZero → CadlagLocal) :=
    MeasurableEmbedding.subtype_coe hZm
  have hae : Z ∈ ae (ν : Measure CadlagLocal) := by
    rw [mem_ae_iff]
    exact (prob_compl_eq_zero_iff hZm).mpr hν
  have hrange : Set.range (Subtype.val : CadlagLocalZero → CadlagLocal) = Z :=
    by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hmu : IsProbabilityMeasure ((ν : Measure CadlagLocal).comap
      (Subtype.val : CadlagLocalZero → CadlagLocal)) := by
    constructor
    rw [hemb.comap_apply, Set.image_univ, hrange]
    exact hν
  let μ : ProbabilityMeasure CadlagLocalZero :=
    ⟨(ν : Measure CadlagLocal).comap Subtype.val, hmu⟩
  have hmap : (μ : Measure CadlagLocalZero).map Subtype.val = (ν : Measure CadlagLocal) := by
    change ((ν : Measure CadlagLocal).comap (Subtype.val : CadlagLocalZero → CadlagLocal)).map
      Subtype.val = _
    rw [hemb.map_comap, hrange]
    exact Measure.restrict_eq_self_of_ae_mem hae
  refine ⟨μ, hmap, ?_⟩
  have hmeas : ∀ k, AEMeasurable (p k) P := fun k =>
    hemb.aemeasurable_comp_iff.1 (h.forall_aemeasurable k)
  refine ⟨hmeas, measurable_id.aemeasurable, ?_⟩
  have hid : (⟨(μ : Measure CadlagLocalZero).map id, inferInstance⟩ :
      ProbabilityMeasure CadlagLocalZero) = μ := Subtype.ext Measure.map_id
  rw [hid]
  have hT := h.tendsto
  have hid' : (⟨(ν : Measure CadlagLocal).map id, inferInstance⟩ :
      ProbabilityMeasure CadlagLocal) = ν := Subtype.ext Measure.map_id
  rw [hid'] at hT
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  have hF' : IsClosed (Subtype.val '' F) := hZc.isClosedEmbedding_subtypeVal.isClosedMap F hF
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hT hF'
  have hpre : ∀ k, (P.map (p k)) F = (P.map (fun ω => (p k ω).1)) (Subtype.val '' F) := by
    intro k
    rw [Measure.map_apply_of_aemeasurable (hmeas k) hF.measurableSet,
      Measure.map_apply_of_aemeasurable (h.forall_aemeasurable k) hF'.measurableSet]
    congr 1
    ext ω
    simp [Subtype.val_injective.mem_set_image]
  have hlim : (μ : Measure CadlagLocalZero) F = (ν : Measure CadlagLocal) (Subtype.val '' F) := by
    change ((ν : Measure CadlagLocal).comap (Subtype.val : CadlagLocalZero → CadlagLocal)) F = _
    exact hemb.comap_apply _ _
  rw [hlim]
  refine le_trans (le_of_eq ?_) h1
  congr 1
  funext k
  exact hpre k

end

end

end DirectedUST.Infrastructure.HeavyTail
