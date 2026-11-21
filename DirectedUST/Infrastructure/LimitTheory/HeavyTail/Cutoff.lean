module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.WindowRestrict

/-!
# Billingsley cutoff calculus on finite windows and the local carrier (packet F4)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F4; AUTO-14).  In-project re-proofs of the generic
statements that DLQG1 keeps inside its heavy `Recursive` modules:

* `cutoffWindowD n`: multiplication of a window path by the Billingsley cutoff `localCutoff n`;
  `continuous_cutoffWindowD`;
* `cutoffFactor N`: the first `N + 1` cutoff windows of a path on a window `[0, T]`,
  `N + 1 < T`, as an element of `LocalCutoffTuple N`; its measurability
  (`measurable_cutoffFactor`) and continuity at paths that are continuous at the integer times
  `1, …, N + 1` (`continuousAt_cutoffFactor`);
* `localWindow`, `cutoffFactor_localWindow`: restricting a local path to `[0, T]` and then taking
  the cutoff factor is `finiteCutoffWindows N`;
* `measurable_of_measurable_finiteCutoffWindows`: measurability into `CadlagLocal` from
  measurability of every cutoff tuple.
-/

open Filter Set Topology MeasureTheory
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

theorem localCutoff_abs_le_one (n : ℕ) (t : Set.Ici (0 : ℝ)) : |localCutoff n t| ≤ 1 := by
  rw [localCutoff, abs_of_nonneg (le_max_left _ _)]
  exact max_le (by norm_num) (min_le_left _ _)

theorem localCutoff_abs_sub_le (n : ℕ) (s t : Set.Ici (0 : ℝ)) :
    |localCutoff n s - localCutoff n t| ≤ |(s : ℝ) - (t : ℝ)| := by
  have h₁ := abs_max_sub_max_le_max (0 : ℝ) (min 1 ((n : ℝ) + 1 - s)) 0
    (min 1 ((n : ℝ) + 1 - t))
  have h₂ := abs_min_sub_min_le_max (1 : ℝ) ((n : ℝ) + 1 - s) 1 ((n : ℝ) + 1 - t)
  simp only [sub_self, abs_zero] at h₁ h₂
  rw [show (n : ℝ) + 1 - s - ((n : ℝ) + 1 - t) = -((s : ℝ) - t) by ring, abs_neg] at h₂
  exact h₁.trans (max_le (abs_nonneg _) (h₂.trans (max_le (abs_nonneg _) le_rfl)))

/-- Multiplication of a finite-window path by the Billingsley cutoff `localCutoff n`. -/
def cutoffWindowD (n : ℕ) {T : ℝ} (hT : 0 < T) (x : J1WindowD T hT) : J1WindowD T hT :=
  ⟨⟨fun t => x.path.1 t * localCutoff n (localWindowTime t),
    x.path.2.mul ((localCutoff_continuous n).comp localWindowTime_continuous).isCadlag⟩⟩

@[simp] theorem cutoffWindowD_apply (n : ℕ) {T : ℝ} (hT : 0 < T) (x : J1WindowD T hT)
    (t : J1Window T) :
    (cutoffWindowD n hT x).path.1 t = x.path.1 t * localCutoff n (localWindowTime t) := rfl

/-- Multiplication by the fixed continuous cutoff is continuous for the finite-window J1 metric. -/
theorem continuous_cutoffWindowD (n : ℕ) {T : ℝ} (hT : 0 < T) :
    Continuous (cutoffWindowD n hT) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hne : Nonempty (J1Window T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  have hcpt : CompactSpace (J1Window T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨B, hB, hbound⟩ :=
    (isBounded_image_of_isCadlag_of_isCompact x.path.2 isCompact_univ).exists_pos_norm_le
  have hBx (t : J1Window T) : |x.path.1 t| ≤ B := by
    simpa using hbound _ ⟨t, Set.mem_univ _, rfl⟩
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  set δ : ℝ := ε / (2 * (B + 1)) with hδdef
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  have hy' : (⨅ φ : J1TimeChange T,
      max (⨆ t : J1Window T, |(φ t : ℝ) - t|)
        (⨆ t : J1Window T, |y.path.1 (φ t) - x.path.1 t|)) < δ := hy
  obtain ⟨φ, hφ⟩ := exists_lt_of_ciInf_lt hy'
  have htime (t : J1Window T) : |(φ t : ℝ) - t| ≤ δ :=
    (le_ciSup (j1WindowTimeChangeDistortion_bddAbove φ) t).trans (max_lt_iff.mp hφ).1.le
  have hvalue (t : J1Window T) : |y.path.1 (φ t) - x.path.1 t| ≤ δ :=
    (le_ciSup (j1WindowValueError_bddAbove y.path x.path φ) t).trans (max_lt_iff.mp hφ).2.le
  have hpoint (t : J1Window T) :
      |(cutoffWindowD n hT y).path.1 (φ t) - (cutoffWindowD n hT x).path.1 t| ≤ (B + 1) * δ := by
    set a := localCutoff n (localWindowTime (φ t))
    set b := localCutoff n (localWindowTime t)
    change |y.path.1 (φ t) * a - x.path.1 t * b| ≤ _
    calc
      _ = |(y.path.1 (φ t) - x.path.1 t) * a + x.path.1 t * (a - b)| := by congr 1; ring
      _ ≤ |y.path.1 (φ t) - x.path.1 t| * |a| + |x.path.1 t| * |a - b| := by
        simpa only [abs_mul] using abs_add_le ((y.path.1 (φ t) - x.path.1 t) * a)
          (x.path.1 t * (a - b))
      _ ≤ δ * 1 + B * δ := by
        apply add_le_add
        · exact mul_le_mul (hvalue t) (localCutoff_abs_le_one n _) (abs_nonneg _) hδ.le
        · exact mul_le_mul (hBx t) ((localCutoff_abs_sub_le n _ _).trans (htime t))
            (abs_nonneg _) hB.le
      _ = (B + 1) * δ := by ring
  have hcost : max (⨆ t : J1Window T, |(φ t : ℝ) - t|)
      (⨆ t : J1Window T, |(cutoffWindowD n hT y).path.1 (φ t) -
        (cutoffWindowD n hT x).path.1 t|) ≤ (B + 1) * δ := by
    apply max_le
    · exact ((max_lt_iff.mp hφ).1.le).trans (by nlinarith [hδ.le])
    · exact ciSup_le hpoint
  have hbelow : BddBelow (Set.range fun ψ : J1TimeChange T =>
      max (⨆ t : J1Window T, |(ψ t : ℝ) - t|)
        (⨆ t : J1Window T, |(cutoffWindowD n hT y).path.1 (ψ t) -
          (cutoffWindowD n hT x).path.1 t|)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    exact le_max_of_le_left (Real.iSup_nonneg fun _ => abs_nonneg _)
  have hdist : dist (cutoffWindowD n hT y) (cutoffWindowD n hT x) ≤ (B + 1) * δ :=
    (ciInf_le hbelow φ).trans hcost
  apply hdist.trans_lt
  calc
    (B + 1) * δ = ε / 2 := by rw [hδdef]; field_simp
    _ < ε := by linarith

/-- Positivity of the window length `T` from `N + 1 < T`. -/
theorem pos_of_cutoff_lt {N : ℕ} {T : ℝ} (hT : (N : ℝ) + 1 < T) : 0 < T :=
  lt_trans (by positivity) hT

theorem cutoff_index_lt {N : ℕ} {T : ℝ} (hT : (N : ℝ) + 1 < T) (i : Fin (N + 1)) :
    (i.val : ℝ) + 1 < T := by
  have : (i.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  linarith

/-- The first `N + 1` cutoff windows of a path on the window `[0, T]`, `N + 1 < T`:
the `i`-th component is the restriction to `[0, i + 1]` multiplied by `localCutoff i`. -/
def cutoffFactor (N : ℕ) {T : ℝ} (hT : (N : ℝ) + 1 < T) :
    J1WindowD T (pos_of_cutoff_lt hT) → LocalCutoffTuple N :=
  fun x i => cutoffWindowD i.val (by positivity)
    (restrictWindow (by positivity) (cutoff_index_lt hT i) x)

/-- The cutoff factor is Borel measurable. -/
theorem measurable_cutoffFactor (N : ℕ) {T : ℝ} (hT : (N : ℝ) + 1 < T) :
    Measurable (cutoffFactor N hT) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (continuous_cutoffWindowD i.val (by positivity)).measurable.comp
    (measurable_restrictWindow (by positivity) (cutoff_index_lt hT i))

/-- The cutoff factor is continuous at every path that is continuous at the times `i + 1`,
`i = 0, …, N`. -/
theorem continuousAt_cutoffFactor (N : ℕ) {T : ℝ} (hT : (N : ℝ) + 1 < T)
    (x : J1WindowD T (pos_of_cutoff_lt hT))
    (hx : ∀ i : Fin (N + 1), ContinuousAt x.path.1
      (⟨(i.val : ℝ) + 1, by positivity, (cutoff_index_lt hT i).le⟩ : J1Window T)) :
    ContinuousAt (cutoffFactor N hT) x := by
  apply continuousAt_pi.mpr
  intro i
  exact (continuous_cutoffWindowD i.val (by positivity)).continuousAt.comp
    (continuousAt_restrictWindow (by positivity) (cutoff_index_lt hT i) x (hx i))

/-- Restriction of a path of the local carrier to the window `[0, T]`. -/
def localWindow (T : ℝ) (hT : 0 < T) (x : CadlagLocal) : J1WindowD T hT :=
  ⟨⟨fun t => x.1 (localWindowTime t), localWindowRestriction_isCadlag x.2⟩⟩

/-- Pathwise identification: the cutoff factor of the restriction of a local path to a window
containing the first `N + 1` integer windows is the tuple `finiteCutoffWindows N`. -/
theorem cutoffFactor_localWindow (N : ℕ) {T : ℝ} (hT : (N : ℝ) + 1 < T) (x : CadlagLocal) :
    cutoffFactor N hT (localWindow T (pos_of_cutoff_lt hT) x) = finiteCutoffWindows N x := rfl

/-- Measurability into the local carrier can be checked on every finite cutoff tuple. -/
theorem measurable_of_measurable_finiteCutoffWindows {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → CadlagLocal)
    (hf : ∀ N, Measurable (fun ω => finiteCutoffWindows N (f ω))) : Measurable f := by
  apply measurable_of_isClosed'
  intro F hF hFne _
  set q : CadlagLocal → ℝ := fun x => min (Metric.infDist x F) 1 with hqdef
  have hqB (x : CadlagLocal) : |q x| ≤ 1 := by
    rw [abs_of_nonneg (le_min Metric.infDist_nonneg zero_le_one)]
    exact min_le_right _ _
  have hqL : LipschitzWith 1 q := (Metric.lipschitz_infDist_pt F).min_const 1
  choose g hgL hgB hgA using fun N =>
    exists_bounded_lipschitz_finiteCutoffWindows_approximation q 1 1 hqB hqL N
  have hq : Measurable (fun ω => q (f ω)) := by
    apply measurable_of_tendsto_metrizable
      (fun N => (hgL N).continuous.measurable.comp (hf N))
    apply tendsto_pi_nhds.mpr
    intro ω
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_localJ1TailBound
    intro N
    simpa only [Real.dist_eq, abs_sub_comm, NNReal.coe_one, one_mul, Function.comp_def]
      using hgA N (f ω)
  have heq : f ⁻¹' F = (fun ω => q (f ω)) ⁻¹' {0} := by
    ext ω
    change f ω ∈ F ↔ q (f ω) = 0
    rw [hF.mem_iff_infDist_zero hFne]
    constructor
    · intro h
      simp only [q, h, min_eq_left zero_le_one]
    · intro h
      by_contra hn
      have hp : 0 < Metric.infDist (f ω) F :=
        lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hn)
      have hpos : 0 < q (f ω) := lt_min hp zero_lt_one
      rw [h] at hpos
      exact (lt_irrefl 0) hpos
  rw [heq]
  exact hq (measurableSet_singleton 0)

end

end

end DirectedUST.Infrastructure.HeavyTail
