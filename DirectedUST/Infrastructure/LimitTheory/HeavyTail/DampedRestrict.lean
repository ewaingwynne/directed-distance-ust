module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.Cutoff

/-!
# Damped restriction is globally continuous (packet F5, part 2)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F5; AUTO-14).  The restriction of a finite-window path to
`[0, n + 1]` is only continuous at paths continuous at `n + 1` (`continuousAt_restrictWindow`);
after multiplication by the Billingsley cutoff `localCutoff n`, which vanishes at `n + 1`, it is
continuous everywhere.  Consequently the cutoff factor `cutoffFactor N hT` is continuous.
-/

open Filter Set Topology MeasureTheory
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

theorem localCutoff_nonneg (n : ℕ) (t : Set.Ici (0 : ℝ)) : 0 ≤ localCutoff n t :=
  le_max_left _ _

theorem localCutoff_le_sub (n : ℕ) (t : Set.Ici (0 : ℝ)) (ht : (t : ℝ) ≤ (n : ℝ) + 1) :
    localCutoff n t ≤ ((n : ℝ) + 1) - t := by
  unfold localCutoff
  exact max_le (by linarith) (min_le_right _ _)

/-- The damped restriction `x ↦ localCutoff n · x|[0, n+1]` is continuous on the whole window
space `J1WindowD T`, `n + 1 < T`. -/
theorem continuous_cutoffWindowD_restrictWindow (n : ℕ) {T : ℝ} (hT : (n : ℝ) + 1 < T) :
    Continuous (fun x : J1WindowD T (pos_of_cutoff_lt hT) =>
      cutoffWindowD n (by positivity) (restrictWindow (by positivity) hT x)) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro x
  have hS : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hT0 : 0 < T := pos_of_cutoff_lt hT
  set S : ℝ := (n : ℝ) + 1 with hSdef
  have hne : Nonempty (J1Window T) := ⟨⟨0, le_rfl, hT0.le⟩⟩
  have hcpt : CompactSpace (J1Window T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨B, hB, hbound⟩ :=
    (isBounded_image_of_isCadlag_of_isCompact x.path.2 isCompact_univ).exists_pos_norm_le
  have hBx (t : J1Window T) : |x.path.1 t| ≤ B := by
    simpa using hbound _ ⟨t, Set.mem_univ _, rfl⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  set K : ℝ := B + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hK0 : 0 < K := by linarith
  set η : ℝ := min (S / 2) (ε / (6 * K)) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by positivity)
  have hηS : η < S := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηε : η ≤ ε / (6 * K) := min_le_right _ _
  set δ : ℝ := min (min (η / 2) 1) (ε / (2 * K)) with hδdef
  have hδ0 : 0 < δ := lt_min (lt_min (by linarith) one_pos) (by positivity)
  have hδη : δ ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδε : δ ≤ ε / (2 * K) := min_le_right _ _
  have hKδ : K * δ ≤ ε / 2 := by
    calc K * δ ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left hδε hK0.le
      _ = ε / 2 := by field_simp
  have hKη : 3 * K * η ≤ ε / 2 := by
    calc 3 * K * η ≤ 3 * K * (ε / (6 * K)) := mul_le_mul_of_nonneg_left hηε (by positivity)
      _ = ε / 2 := by field_simp; ring
  refine ⟨δ, hδ0, ?_⟩
  intro y hy
  have hy' : (⨅ φ : J1TimeChange T,
      max (⨆ t : J1Window T, |((φ t : ℝ) - (t : ℝ))|)
        (⨆ t : J1Window T, |y.path.1 (φ t) - x.path.1 t|)) < δ := hy
  obtain ⟨φ, hφ⟩ := exists_lt_of_ciInf_lt hy'
  have h1 := (max_lt_iff.mp hφ).1
  have h2 := (max_lt_iff.mp hφ).2
  have hδφ : ∀ s : J1Window T, |(φ s : ℝ) - s| ≤ δ := fun s =>
    (le_ciSup (j1WindowTimeChangeDistortion_bddAbove φ) s).trans h1.le
  have hval : ∀ s : J1Window T, |y.path.1 (φ s) - x.path.1 s| ≤ δ := fun s =>
    (le_ciSup (j1WindowValueError_bddAbove y.path x.path φ) s).trans h2.le
  obtain ⟨μ, hμl, hμb, hμs⟩ :=
    exists_repairedTimeChange hT φ η δ hη0 hηS (by linarith) hδφ
  have hyB : ∀ s : J1Window T, |y.path.1 s| ≤ K := by
    intro s
    have := hval (φ.symm s)
    rw [φ.apply_symm_apply] at this
    have h3 := hBx (φ.symm s)
    have := abs_sub_abs_le_abs_sub (y.path.1 s) (x.path.1 (φ.symm s))
    linarith
  have key : ∀ t : J1Window S,
      |(cutoffWindowD n (by positivity) (restrictWindow hS hT y)).path.1 (μ t) -
        (cutoffWindowD n (by positivity) (restrictWindow hS hT x)).path.1 t| ≤ ε / 2 := by
    intro t
    simp only [cutoffWindowD_apply, restrictWindow_apply]
    set a := y.path.1 (inclWindow hT.le (μ t))
    set b := x.path.1 (inclWindow hT.le t)
    set ca := localCutoff n (localWindowTime (μ t))
    set cb := localCutoff n (localWindowTime t)
    have hca0 := localCutoff_nonneg n (localWindowTime (μ t))
    have hcb0 := localCutoff_nonneg n (localWindowTime t)
    have hca1 := localCutoff_abs_le_one n (localWindowTime (μ t))
    have haK : |a| ≤ K := hyB _
    have hbB : |b| ≤ B := hBx _
    by_cases ht : (t : ℝ) ≤ S - η
    · have hφt : inclWindow hT.le (μ t) = φ (inclWindow hT.le t) := Subtype.ext (hμl t ht)
      have hv : |a - b| ≤ δ := by
        have := hval (inclWindow hT.le t)
        rw [← hφt] at this
        exact this
      have hc : |ca - cb| ≤ δ :=
        (localCutoff_abs_sub_le n (localWindowTime (μ t)) (localWindowTime t)).trans (hμs t)
      calc |a * ca - b * cb| = |(a - b) * ca + b * (ca - cb)| := by congr 1; ring
        _ ≤ |a - b| * |ca| + |b| * |ca - cb| := by
          simpa only [abs_mul] using abs_add_le ((a - b) * ca) (b * (ca - cb))
        _ ≤ δ * 1 + B * δ := by
          apply add_le_add
          · exact mul_le_mul hv hca1 (abs_nonneg _) hδ0.le
          · exact mul_le_mul hbB hc (abs_nonneg _) hB.le
        _ = K * δ := by rw [hK]; ring
        _ ≤ ε / 2 := hKδ
    · have ht' : S - η < (t : ℝ) := lt_of_not_ge ht
      have htS : (t : ℝ) ≤ S := t.2.2
      have h3 := hμb t ht'
      have hμS : ((μ t : J1Window S) : ℝ) ≤ S := (μ t).2.2
      have hca : ca ≤ η + δ := by
        have := localCutoff_le_sub n (localWindowTime (μ t)) hμS
        have e : ((localWindowTime (μ t) : Set.Ici (0 : ℝ)) : ℝ) = ((μ t : J1Window S) : ℝ) := rfl
        rw [e] at this
        linarith
      have hcb : cb ≤ η := by
        have := localCutoff_le_sub n (localWindowTime t) htS
        have e : ((localWindowTime t : Set.Ici (0 : ℝ)) : ℝ) = (t : ℝ) := rfl
        rw [e] at this
        linarith
      have h4 : |a * ca| ≤ K * (2 * η) := by
        rw [abs_mul, abs_of_nonneg hca0]
        exact mul_le_mul haK (by linarith) hca0 hK0.le
      have h5 : |b * cb| ≤ B * η := by
        rw [abs_mul, abs_of_nonneg hcb0]
        exact mul_le_mul hbB hcb hcb0 hB.le
      calc |a * ca - b * cb| ≤ |a * ca| + |b * cb| := abs_sub _ _
        _ ≤ K * (2 * η) + B * η := add_le_add h4 h5
        _ ≤ 3 * K * η := by rw [hK]; nlinarith
        _ ≤ ε / 2 := hKη
  have hbdd : BddBelow (Set.range fun ψ : J1TimeChange S =>
      max (⨆ t : J1Window S, |((ψ t : ℝ) - (t : ℝ))|)
        (⨆ t : J1Window S, |(cutoffWindowD n (by positivity) (restrictWindow hS hT y)).path.1 (ψ t) -
          (cutoffWindowD n (by positivity) (restrictWindow hS hT x)).path.1 t|)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    exact le_max_of_le_left (Real.iSup_nonneg fun _ => abs_nonneg _)
  have hneS : Nonempty (J1Window S) := ⟨⟨0, le_rfl, hS.le⟩⟩
  change (⨅ ψ : J1TimeChange S,
      max (⨆ t : J1Window S, |((ψ t : ℝ) - (t : ℝ))|)
        (⨆ t : J1Window S, |(cutoffWindowD n (by positivity) (restrictWindow hS hT y)).path.1 (ψ t) -
          (cutoffWindowD n (by positivity) (restrictWindow hS hT x)).path.1 t|)) < ε
  refine lt_of_le_of_lt (ciInf_le hbdd μ) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (ciSup_le fun t => hμs t) ?_
    have : δ ≤ ε / 2 := by
      refine hδε.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  · exact lt_of_le_of_lt (ciSup_le fun t => key t) (by linarith)

/-- The cutoff factor is continuous on the whole window space. -/
theorem continuous_cutoffFactor (N : ℕ) {T : ℝ} (hT : (N : ℝ) + 1 < T) :
    Continuous (cutoffFactor N hT) := by
  apply continuous_pi
  intro i
  exact continuous_cutoffWindowD_restrictWindow i.val (cutoff_index_lt hT i)

end

end

end DirectedUST.Infrastructure.HeavyTail
