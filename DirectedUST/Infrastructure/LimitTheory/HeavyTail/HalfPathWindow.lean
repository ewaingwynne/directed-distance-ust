module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.WindowLimit
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.Cutoff

/-!
# Relating the half-line path to the window path (packet F5, part 1)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F5; AUTO-14).

* `localWindow_halfPath`: restricting `halfPath ζ k ω` to `[0, T]` is exactly DLQG1's
  `scaledPartialSumWindow ζ (3/2) k hT ω` (the normalizations agree: `1/(3/2) = 2/3`, and both
  sample at `⌊(k+1) t⌋`);
* `finiteCutoffWindows_halfPath`: the cutoff tuple of `halfPath ζ k ω` is the cutoff factor of the
  window path;
* `measurable_halfPath`: measurability of `halfPath ζ k` into `CadlagLocal`;
* `tendstoInDistribution_cutoff_halfPath`: window convergence to a limit without fixed
  discontinuities gives convergence of the cutoff tuples.
-/

open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.Probability
open scoped Topology

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- The window of `halfPath ζ k ω` on `[0, T]` is the DLQG1 scaled partial-sum window. -/
theorem localWindow_halfPath (ζ : ℕ → Ω → ℝ) (k : ℕ) {T : ℝ} (hT : 0 < T) (ω : Ω) :
    localWindow T hT (halfPath ζ k ω) = scaledPartialSumWindow ζ (3 / 2) k hT ω := by
  have h : (1 : ℝ) / (3 / 2) = 2 / 3 := by norm_num
  apply congrArg J1WindowD.mk
  apply Subtype.ext
  funext t
  have h2 := scaledPartialSumWindow_apply ζ (3 / 2) k hT ω t
  rw [h] at h2
  exact h2.symm

omit [MeasurableSpace Ω] in
/-- The cutoff tuple of a half-line path is the cutoff factor of its window path. -/
theorem finiteCutoffWindows_halfPath (ζ : ℕ → Ω → ℝ) (k N : ℕ) {T : ℝ} (hT : (N : ℝ) + 1 < T)
    (ω : Ω) :
    finiteCutoffWindows N (halfPath ζ k ω) =
      cutoffFactor N hT (scaledPartialSumWindow ζ (3 / 2) k (pos_of_cutoff_lt hT) ω) := by
  rw [← localWindow_halfPath ζ k (pos_of_cutoff_lt hT) ω, cutoffFactor_localWindow]

theorem nat_add_two_gt (N : ℕ) : (N : ℝ) + 1 < ((N : ℝ) + 2) := by linarith

/-- `halfPath ζ k` is Borel measurable into the local carrier. -/
theorem measurable_halfPath (ζ : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (ζ j)) (k : ℕ) :
    Measurable (halfPath ζ k) := by
  apply measurable_of_measurable_finiteCutoffWindows
  intro N
  have hT := nat_add_two_gt N
  have : (fun ω => finiteCutoffWindows N (halfPath ζ k ω)) =
      cutoffFactor N hT ∘ (fun ω => scaledPartialSumWindow ζ (3 / 2) k (pos_of_cutoff_lt hT) ω) :=
    funext fun ω => finiteCutoffWindows_halfPath ζ k N hT ω
  rw [this]
  exact (measurable_cutoffFactor N hT).comp
    (measurable_scaledPartialSumWindow ζ hm (3 / 2) k (pos_of_cutoff_lt hT))

/-- Window convergence to a limit with no fixed discontinuity before `T` gives convergence of the
cutoff tuples of `halfPath ζ k` (for `N + 1 < T`) to the cutoff factor of the limit. -/
theorem tendstoInDistribution_cutoff_halfPath (P : Measure Ω) [IsProbabilityMeasure P]
    (ζ : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (ζ j)) (N : ℕ) {T : ℝ} (hT : (N : ℝ) + 1 < T)
    (ν : ProbabilityMeasure (J1WindowD T (pos_of_cutoff_lt hT)))
    (hW : TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) => scaledPartialSumWindow ζ (3 / 2) n (pos_of_cutoff_lt hT) ω) atTop
      (id : J1WindowD T (pos_of_cutoff_lt hT) → J1WindowD T (pos_of_cutoff_lt hT)) (fun _ => P)
      (ν : Measure (J1WindowD T (pos_of_cutoff_lt hT))))
    (hcont : ∀ t : J1Window T, (t : ℝ) < T →
      (ν : Measure (J1WindowD T (pos_of_cutoff_lt hT))) {x | ¬ ContinuousAt x.path.1 t} = 0) :
    TendstoInDistribution (fun (k : ℕ) (ω : Ω) => finiteCutoffWindows N (halfPath ζ k ω)) atTop
      (id : LocalCutoffTuple N → LocalCutoffTuple N) (fun _ => P)
      ((ν.map (cutoffFactor N hT) : ProbabilityMeasure (LocalCutoffTuple N)) :
        Measure (LocalCutoffTuple N)) where
  forall_aemeasurable k :=
    ((finiteCutoffWindows_measurable N).comp (measurable_halfPath ζ hm k)).aemeasurable
  aemeasurable_limit := measurable_id.aemeasurable
  tendsto := by
    have hid : (⟨((ν.map (cutoffFactor N hT) : ProbabilityMeasure (LocalCutoffTuple N)) :
        Measure (LocalCutoffTuple N)).map id, inferInstance⟩ :
        ProbabilityMeasure (LocalCutoffTuple N)) = ν.map (cutoffFactor N hT) :=
      Subtype.ext Measure.map_id
    rw [hid]
    have hid' : (⟨(ν : Measure (J1WindowD T (pos_of_cutoff_lt hT))).map id, inferInstance⟩ :
        ProbabilityMeasure (J1WindowD T (pos_of_cutoff_lt hT))) = ν :=
      Subtype.ext Measure.map_id
    have hT' := hW.tendsto
    rw [hid'] at hT'
    have hae : ∀ᵐ x ∂(ν : Measure (J1WindowD T (pos_of_cutoff_lt hT))),
        ContinuousAt (cutoffFactor N hT) x := by
      have hc : ∀ i : Fin (N + 1), ∀ᵐ x ∂(ν : Measure (J1WindowD T (pos_of_cutoff_lt hT))),
          ContinuousAt x.path.1
            (⟨(i.val : ℝ) + 1, by positivity, (cutoff_index_lt hT i).le⟩ : J1Window T) := by
        intro i
        rw [ae_iff]
        exact hcont _ (cutoff_index_lt hT i)
      filter_upwards [ae_all_iff.2 hc] with x hx
      exact continuousAt_cutoffFactor N hT x hx
    have h := tendsto_map_of_ae_continuousAt _ ν hT' (cutoffFactor N hT)
      (measurable_cutoffFactor N hT) hae
    refine h.congr fun k => ?_
    apply Subtype.ext
    change (P.map (scaledPartialSumWindow ζ (3 / 2) k (pos_of_cutoff_lt hT))).map
      (cutoffFactor N hT) = P.map (fun ω => finiteCutoffWindows N (halfPath ζ k ω))
    rw [Measure.map_map (measurable_cutoffFactor N hT)
      (measurable_scaledPartialSumWindow ζ hm (3 / 2) k (pos_of_cutoff_lt hT))]
    congr 1
    funext ω
    exact (finiteCutoffWindows_halfPath ζ k N hT ω).symm

end

end

end DirectedUST.Infrastructure.HeavyTail
