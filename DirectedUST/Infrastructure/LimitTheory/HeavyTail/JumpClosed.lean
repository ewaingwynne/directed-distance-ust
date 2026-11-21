module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.LocalEval

/-!
# Closedness of the jump lower-bound sets in the local J1 topology (packet F6d, item 2a)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F6d; AUTO-14).  In-project re-proof of the generic
statement that "all jumps before time `T` are at least `-ε`" is a closed condition for the local
J1 topology.

* `leftLim_cutoffWindow_eq`: left limits of the `N`-th cutoff window agree with those of the
  path before time `N`;
* `isClosed_jumpLowerBound`: the set `{x | ∀ t < T, -ε ≤ x t - x (t-)}` is closed.

Deviation from the design: the design states the set with `t ≤ T`; this is false (the paths
`-1_{[T + 1/m, ∞)}` lie in it and converge locally in J1 to `-1_{[T, ∞)}`, which does not).
The correct statement uses the strict inequality `t < T`, which is what the application needs.
-/

open Filter Set Topology MeasureTheory
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

/-- The left limit of the `N`-th cutoff window of `x` at a time `u < N` is the left limit of `x`. -/
theorem leftLim_cutoffWindow_eq (N : ℕ) (x : CadlagLocal) (u : ℝ) (hu0 : 0 < u) (huN : u < N) :
    Function.leftLim (finiteCutoffWindows N x ⟨N, by omega⟩).path.1
        (⟨u, hu0.le, by linarith⟩ : J1Window ((N : ℝ) + 1)) =
      Function.leftLim x.1 (⟨u, hu0.le⟩ : Set.Ici (0 : ℝ)) := by
  set s : J1Window ((N : ℝ) + 1) := ⟨u, hu0.le, by linarith⟩ with hs
  have hne : NeBot (𝓝[<] s) :=
    nhdsLT_neBot_of_exists_lt ⟨⟨0, le_rfl, by positivity⟩, hu0⟩
  apply leftLim_eq_of_tendsto
  have h1 := x.2.tendsto_nhdsLT_leftLim (⟨u, hu0.le⟩ : Set.Ici (0 : ℝ))
  have hmap : Tendsto (localWindowTime (T := (N : ℝ) + 1)) (𝓝[<] s)
      (𝓝[<] (⟨u, hu0.le⟩ : Set.Ici (0 : ℝ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(localWindowTime_continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
    apply eventually_nhdsWithin_of_forall
    intro t ht
    exact ht
  refine (h1.comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htu : (t : ℝ) < u := ht
  have := finiteCutoffWindows_apply_of_le N x (t : ℝ) t.2.1 (by linarith)
  exact this.symm

/-- On the time `0` (the bottom of `[0, ∞)`) the left limit is the value. -/
theorem leftLim_zero_eq (x : CadlagLocal) (t : Set.Ici (0 : ℝ)) (ht : (t : ℝ) = 0) :
    Function.leftLim x.1 t = x.1 t := by
  apply leftLim_eq_of_isBot
  intro s
  change (t : ℝ) ≤ s
  rw [ht]; exact s.2

private theorem exists_timeChange_of_dist_lt' {T : ℝ} (hT : 0 < T)
    (x y : J1WindowD T hT) {δ : ℝ} (hδ : dist y x < δ) :
    ∃ φ : J1TimeChange T,
      (∀ s, |(φ s : ℝ) - (s : ℝ)| < δ) ∧
      (∀ s, |y.path.1 (φ s) - x.path.1 s| < δ) := by
  change (⨅ φ : J1TimeChange T,
    max (⨆ s : J1Window T, |((φ s : ℝ) - (s : ℝ))|)
      (⨆ s : J1Window T, |y.path.1 (φ s) - x.path.1 s|)) < δ at hδ
  obtain ⟨φ, hcost⟩ := exists_lt_of_ciInf_lt hδ
  refine ⟨φ, ?_, ?_⟩
  · intro s
    exact ((le_ciSup_of_le (j1WindowTimeChangeDistortion_bddAbove φ) s le_rfl).trans
      (le_max_left _ _)).trans_lt hcost
  · intro s
    exact ((le_ciSup_of_le (j1WindowValueError_bddAbove y.path x.path φ) s le_rfl).trans
      (le_max_right _ _)).trans_lt hcost

private theorem leftLim_error_of_timeChange {T : ℝ} (hT : 0 < T)
    (f g : J1WindowD T hT) (φ : J1TimeChange T) {δ : ℝ}
    (hδ : ∀ t, |f.path.1 (φ t) - g.path.1 t| < δ)
    (t : J1Window T) (ht : 0 < (t : ℝ)) :
    |f.path.1.leftLim (φ t) - g.path.1.leftLim t| ≤ δ := by
  have : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_exists_lt ⟨⟨0, le_rfl, hT.le⟩, ht⟩
  have hφ : Tendsto φ (𝓝[<] t) (𝓝[<] (φ t)) := by
    apply ContinuousWithinAt.tendsto_nhdsWithin
    · exact φ.continuous.continuousWithinAt
    · intro s hs
      exact φ.strictMono hs
  apply le_of_tendsto
    ((((f.path.2.tendsto_nhdsLT_leftLim (φ t)).comp hφ).sub
      (g.path.2.tendsto_nhdsLT_leftLim t)).abs)
  exact Eventually.of_forall fun s => (hδ s).le

/-- **F6d (a)**: the jump lower-bound sets are closed in the local J1 topology.  (All jumps at
times `t < T` are `≥ -ε`; at time `0` the jump is `0` by convention.) -/
theorem isClosed_jumpLowerBound (ε T : ℝ) :
    IsClosed {x : CadlagLocal | ∀ t : Set.Ici (0 : ℝ), (t : ℝ) < T →
      -ε ≤ x.1 t - Function.leftLim x.1 t} := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf hg t htT
  by_cases ht0 : (t : ℝ) = 0
  · rw [leftLim_zero_eq g t ht0, sub_self]
    have := hf 0 t htT
    rwa [leftLim_zero_eq (f 0) t ht0, sub_self] at this
  have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2 (Ne.symm ht0)
  obtain ⟨N, hN⟩ := exists_nat_ge (max T 0 + 1)
  have hTN : T + 1 ≤ N := by linarith [le_max_left T 0]
  have htN : (t : ℝ) < N := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hWc : Tendsto (fun m => finiteCutoffWindows N (f m) ⟨N, by omega⟩) atTop
      (𝓝 (finiteCutoffWindows N g ⟨N, by omega⟩)) :=
    ((continuous_apply _).comp (finiteCutoffWindows_continuous N)).continuousAt.tendsto.comp hg
  apply le_of_forall_pos_le_add
  intro δ hδ
  set δ' : ℝ := min (δ / 3) (min (T - t) (t : ℝ)) with hδ'
  have hδ'pos : 0 < δ' := lt_min (by positivity) (lt_min (by linarith) htpos)
  have hδ'1 : δ' ≤ δ / 3 := min_le_left _ _
  have hδ'2 : δ' ≤ T - t := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'3 : δ' ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hWc) δ' hδ'pos
  have hm' := hm m le_rfl
  obtain ⟨φ, htime, hval⟩ := exists_timeChange_of_dist_lt' hNpos
    (finiteCutoffWindows N g ⟨N, by omega⟩) (finiteCutoffWindows N (f m) ⟨N, by omega⟩) hm'
  set s : J1Window ((N : ℝ) + 1) := ⟨(t : ℝ), t.2, by linarith⟩ with hs
  have hspos : 0 < (s : ℝ) := htpos
  have hφ := abs_lt.mp (htime s)
  have hu0 : 0 < ((φ s : J1Window ((N : ℝ) + 1)) : ℝ) := by
    have : (s : ℝ) = t := rfl
    linarith
  have huT : ((φ s : J1Window ((N : ℝ) + 1)) : ℝ) < T := by
    have : (s : ℝ) = t := rfl
    linarith
  have huN : ((φ s : J1Window ((N : ℝ) + 1)) : ℝ) < N := by linarith
  have hbound := hf m ⟨_, hu0.le⟩ huT
  have hleft := leftLim_error_of_timeChange hNpos
    (finiteCutoffWindows N (f m) ⟨N, by omega⟩) (finiteCutoffWindows N g ⟨N, by omega⟩) φ hval s
    hspos
  have hll1 := leftLim_cutoffWindow_eq N (f m) _ hu0 huN
  have hll2 := leftLim_cutoffWindow_eq N g (t : ℝ) htpos (by linarith)
  have hv1 := finiteCutoffWindows_apply_of_le N (f m) _ hu0.le huN.le
  have hv2 := finiteCutoffWindows_apply_of_le N g (t : ℝ) t.2 htN.le
  have hvs := abs_lt.mp (hval s)
  have hleft' := abs_le.mp hleft
  have e1 : (φ s : J1Window ((N : ℝ) + 1)) = ⟨_, hu0.le, (φ s).2.2⟩ := rfl
  have hv1' : (finiteCutoffWindows N (f m) ⟨N, by omega⟩).path.1 (φ s) = (f m).1 ⟨_, hu0.le⟩ :=
    hv1
  have hv2' : (finiteCutoffWindows N g ⟨N, by omega⟩).path.1 s = g.1 t := hv2
  have hll1' : Function.leftLim (finiteCutoffWindows N (f m) ⟨N, by omega⟩).path.1 (φ s) =
      Function.leftLim (f m).1 ⟨_, hu0.le⟩ := hll1
  have hll2' : Function.leftLim (finiteCutoffWindows N g ⟨N, by omega⟩).path.1 s =
      Function.leftLim g.1 t := hll2
  rw [hv1', hv2'] at hvs
  rw [hll1', hll2'] at hleft'
  linarith [hvs.1, hvs.2, hleft'.1, hleft'.2]

end

end

end DirectedUST.Infrastructure.HeavyTail
