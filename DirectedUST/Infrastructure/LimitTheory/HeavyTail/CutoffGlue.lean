module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.DampedRestrict
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.LocalEval
public import DirectedDistances.Probability.SkorokhodJ1LocalProjectiveLimit

/-!
# Gluing a compatible sequence of cutoff tuples into a local path (packet F5, part 3)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F5; AUTO-14).  An in-project construction (not copied
from DLQG1, which keeps its gluing inside a huge `Recursive` module) of the passage from
projective laws of cutoff tuples to a law on `CadlagLocal`:

* `Wn n`, `stepWindow n`: the `n`-th cutoff window carrier and the consistency map between
  consecutive windows (restrict, multiply by `localCutoff n`); continuous by
  `continuous_cutoffWindowD_restrictWindow`;
* `finiteCutoffWindows_step`: the cutoff windows of one path are `stepWindow`-consistent;
* `CutoffTrajectory`: compatible sequences of cutoff tuples; `GoodTrajectory`: those whose windows
  are `stepWindow`-consistent;
* `isCadlag_of_local_windows`, `glueTrajectory`: the glued càdlàg path, with
  `finiteCutoffWindows_glueTrajectory`.
-/

open MeasureTheory Filter Set Topology
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

/-- The `n`-th cutoff window carrier `J1WindowD [0, n+1]`. -/
abbrev Wn (n : ℕ) := J1WindowD ((n : ℝ) + 1) (Nat.cast_add_one_pos n)

theorem lt_succ_succ_cast (n : ℕ) : (n : ℝ) + 1 < ((n + 1 : ℕ) : ℝ) + 1 := by
  push_cast; linarith

/-- The consistency map between consecutive cutoff windows: restrict to `[0, n+1]` and multiply by
the cutoff `localCutoff n`. -/
def stepWindow (n : ℕ) : Wn (n + 1) → Wn n :=
  fun w => cutoffWindowD n (Nat.cast_add_one_pos n)
    (restrictWindow (Nat.cast_add_one_pos n) (lt_succ_succ_cast n) w)

theorem continuous_stepWindow (n : ℕ) : Continuous (stepWindow n) :=
  continuous_cutoffWindowD_restrictWindow n (lt_succ_succ_cast n)

theorem stepWindow_apply (n : ℕ) (w : Wn (n + 1)) (t : J1Window ((n : ℝ) + 1)) :
    (stepWindow n w).path.1 t =
      w.path.1 ⟨t, t.2.1, by have := t.2.2; push_cast; linarith⟩ *
        localCutoff n (localWindowTime t) := rfl

theorem localCutoff_eq_one_of_le (n : ℕ) (t : Set.Ici (0 : ℝ)) (ht : (t : ℝ) ≤ n) :
    localCutoff n t = 1 := by
  unfold localCutoff
  have : (1 : ℝ) ≤ (n : ℝ) + 1 - t := by linarith
  simp [min_eq_left this]

/-- The cutoff windows of one path are consistent for `stepWindow`. -/
theorem finiteCutoffWindows_step (x : CadlagLocal) (n : ℕ) :
    stepWindow n (finiteCutoffWindows (n + 1) x ⟨n + 1, by omega⟩) =
      finiteCutoffWindows (n + 1) x ⟨n, by omega⟩ := by
  apply congrArg J1WindowD.mk
  apply Subtype.ext
  funext t
  have h1 : localCutoff (n + 1)
      (localWindowTime ⟨t.1, t.2.1, by have := t.2.2; linarith⟩) = 1 := by
    apply localCutoff_eq_one_of_le
    have := t.2.2
    change (t : ℝ) ≤ ((n + 1 : ℕ) : ℝ)
    push_cast
    exact this
  refine (stepWindow_apply n (finiteCutoffWindows (n + 1) x ⟨n + 1, by omega⟩) t).trans ?_
  change (x.1 (localWindowTime ⟨t.1, t.2.1, by have := t.2.2; push_cast; linarith⟩) *
      localCutoff (n + 1) (localWindowTime ⟨t.1, t.2.1, by have := t.2.2; push_cast; linarith⟩)) *
    localCutoff n (localWindowTime t) = x.1 (localWindowTime t) * localCutoff n (localWindowTime t)
  erw [h1, mul_one]
  rfl

/-- Forget the last coordinate of a cutoff tuple. -/
def tupleRestrict (N : ℕ) (x : LocalCutoffTuple (N + 1)) : LocalCutoffTuple N :=
  fun i => x ⟨i.val, by omega⟩

theorem continuous_tupleRestrict (N : ℕ) : Continuous (tupleRestrict N) :=
  continuous_pi fun _ => continuous_apply _

/-- `finiteCutoffWindows N` is the restriction of `finiteCutoffWindows (N + 1)`. -/
theorem tupleRestrict_finiteCutoffWindows (N : ℕ) (x : CadlagLocal) :
    tupleRestrict N (finiteCutoffWindows (N + 1) x) = finiteCutoffWindows N x := rfl

/-- Compatible sequences of cutoff tuples (the inverse limit of the tuple spaces). -/
abbrev CutoffTrajectory :=
  {y : (N : ℕ) → LocalCutoffTuple N // ∀ N, tupleRestrict N (y (N + 1)) = y N}

/-- The `n`-th window of a compatible sequence of tuples (its last coordinate at level `n`). -/
def lastWindow (y : CutoffTrajectory) (n : ℕ) : Wn n := y.1 n ⟨n, Nat.lt_succ_self n⟩

theorem coord_eq_last (y : CutoffTrajectory) (i : ℕ) :
    ∀ N (hi : i ≤ N), y.1 N ⟨i, by omega⟩ = lastWindow y i := by
  intro N hi
  induction N, hi using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    have := congrFun (y.2 N) ⟨i, by omega⟩
    exact this.trans ih

/-- The compatible sequences whose consecutive windows are related by `stepWindow`. -/
def GoodTrajectory : Set CutoffTrajectory :=
  {y | ∀ n, lastWindow y n = stepWindow n (lastWindow y (n + 1))}

theorem lastWindow_eval_le {y : CutoffTrajectory} (hy : y ∈ GoodTrajectory) (n : ℕ) :
    ∀ (m : ℕ), n ≤ m → ∀ (t : J1Window ((n : ℝ) + 1)) (t' : J1Window ((m : ℝ) + 1)),
      (t : ℝ) = t' → (t : ℝ) ≤ n →
        (lastWindow y n).path.1 t = (lastWindow y m).path.1 t' := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro t t' h _
    exact congrArg _ (Subtype.ext h)
  | succ m hnm ih =>
    intro t t' h htn
    have hnm' : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
    have htm : (t : ℝ) ≤ m := htn.trans hnm'
    have h1 := ih t ⟨t, t.2.1, by linarith⟩ rfl htn
    rw [h1, hy m, stepWindow_apply]
    have hc : localCutoff m (localWindowTime (⟨t, t.2.1, by linarith⟩ : J1Window ((m : ℝ) + 1))) = 1 :=
      localCutoff_eq_one_of_le m _ htm
    rw [hc, mul_one]
    exact congrArg _ (Subtype.ext h)

/-- Clamping a time to the window `[0, m + 1]`. -/
def clampWindow (m : ℕ) (t : Set.Ici (0 : ℝ)) : J1Window ((m : ℝ) + 1) :=
  ⟨min (t : ℝ) ((m : ℝ) + 1), le_min t.2 (by positivity), min_le_right _ _⟩

theorem continuous_clampWindow (m : ℕ) : Continuous (clampWindow m) :=
  continuous_induced_rng.mpr (continuous_subtype_val.min continuous_const)

theorem clampWindow_of_le (m : ℕ) (t : Set.Ici (0 : ℝ)) (ht : (t : ℝ) ≤ (m : ℝ) + 1) :
    clampWindow m t = ⟨t, t.2, ht⟩ :=
  Subtype.ext (min_eq_left ht)

/-- A function on `[0, ∞)` that agrees with a càdlàg window path on `[0, m)`, for every `m`, is
càdlàg. -/
theorem isCadlag_of_local_windows (g : Set.Ici (0 : ℝ) → ℝ) (w : ∀ m : ℕ, Wn m)
    (h : ∀ (m : ℕ) (t : Set.Ici (0 : ℝ)), (t : ℝ) < m →
      g t = (w m).path.1 (clampWindow m t)) : IsCadlag g := by
  have hnear (a : Set.Ici (0 : ℝ)) : ∃ m : ℕ, (a : ℝ) < m :=
    ⟨⌊(a : ℝ)⌋₊ + 1, by have := Nat.lt_floor_add_one (a : ℝ); push_cast; linarith⟩
  constructor
  · intro a
    obtain ⟨m, ha⟩ := hnear a
    have hev : ∀ᶠ s : Set.Ici (0 : ℝ) in 𝓝 a, (s : ℝ) < m :=
      (continuous_subtype_val.continuousAt.tendsto).eventually (Iio_mem_nhds ha)
    have hmap : Tendsto (clampWindow m) (𝓝[Set.Ioi a] a) (𝓝[Set.Ioi (clampWindow m a)]
        (clampWindow m a)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(continuous_clampWindow m).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds]
        with s hs hsm
      change (clampWindow m a : ℝ) < clampWindow m s
      have : (a : ℝ) < m + 1 := by linarith
      have hsm' : (s : ℝ) ≤ (m : ℝ) + 1 := by linarith
      simp only [clampWindow, min_eq_left this.le, min_eq_left hsm']
      exact hs
    have hp := ((w m).path.2.isRightContinuous (clampWindow m a)).tendsto.comp hmap
    change Tendsto g _ _
    rw [h m a ha]
    apply hp.congr'
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with s hs
    exact (h m s hs).symm
  · intro a
    obtain ⟨m, ha⟩ := hnear a
    have hev : ∀ᶠ s : Set.Ici (0 : ℝ) in 𝓝 a, (s : ℝ) < m :=
      (continuous_subtype_val.continuousAt.tendsto).eventually (Iio_mem_nhds ha)
    have hmap : Tendsto (clampWindow m) (𝓝[Set.Iio a] a) (𝓝[Set.Iio (clampWindow m a)]
        (clampWindow m a)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(continuous_clampWindow m).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds]
        with s hs hsm
      change (clampWindow m s : ℝ) < clampWindow m a
      have : (a : ℝ) < m + 1 := by linarith
      have hsm' : (s : ℝ) ≤ (m : ℝ) + 1 := by linarith
      simp only [clampWindow, min_eq_left this.le, min_eq_left hsm']
      exact hs
    obtain ⟨l, hl⟩ := (w m).path.2.tendsto_nhdsLT (clampWindow m a)
    refine ⟨l, (hl.comp hmap).congr' ?_⟩
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with s hs
    exact (h m s hs).symm

/-- The glued function of a compatible sequence: evaluate at `t` the window `⌊t⌋ + 1`. -/
def glueFun (y : CutoffTrajectory) (t : Set.Ici (0 : ℝ)) : ℝ :=
  (lastWindow y (⌊(t : ℝ)⌋₊ + 1)).path.1 (clampWindow (⌊(t : ℝ)⌋₊ + 1) t)

theorem glueFun_eq {y : CutoffTrajectory} (hy : y ∈ GoodTrajectory) (m : ℕ)
    (t : Set.Ici (0 : ℝ)) (ht : (t : ℝ) < m) :
    glueFun y t = (lastWindow y m).path.1 (clampWindow m t) := by
  have h1 : ⌊(t : ℝ)⌋₊ + 1 ≤ m := (Nat.floor_lt t.2 |>.mpr ht)
  have h2 := Nat.lt_floor_add_one (t : ℝ)
  have h3 : (t : ℝ) ≤ ((⌊(t : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
  set n := ⌊(t : ℝ)⌋₊ + 1 with hn
  have hn1 : (t : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hm1 : (t : ℝ) ≤ (m : ℝ) + 1 := by
    have : (n : ℝ) ≤ m := Nat.cast_le.mpr h1
    linarith
  have e1 : ((clampWindow n t : J1Window ((n : ℝ) + 1)) : ℝ) = t := min_eq_left hn1
  have e2 : ((clampWindow m t : J1Window ((m : ℝ) + 1)) : ℝ) = t := min_eq_left hm1
  exact lastWindow_eval_le hy n m h1 _ _ (e1.trans e2.symm) (e1.le.trans h3)

theorem lastWindow_eq_glueFun {y : CutoffTrajectory} (hy : y ∈ GoodTrajectory) (j : ℕ)
    (t : J1Window ((j : ℝ) + 1)) :
    (lastWindow y j).path.1 t =
      glueFun y (localWindowTime t) * localCutoff j (localWindowTime t) := by
  have htj : (t : ℝ) ≤ (j : ℝ) + 1 := t.2.2
  have hlt : ((localWindowTime t : Set.Ici (0 : ℝ)) : ℝ) < ((j + 2 : ℕ) : ℝ) := by
    change (t : ℝ) < ((j + 2 : ℕ) : ℝ)
    push_cast; linarith
  rw [glueFun_eq hy (j + 2) _ hlt, hy j, stepWindow_apply, hy (j + 1), stepWindow_apply]
  have hc : localCutoff (j + 1) (localWindowTime
      (⟨t, t.2.1, by push_cast; linarith⟩ : J1Window (((j + 1 : ℕ) : ℝ) + 1))) = 1 := by
    apply localCutoff_eq_one_of_le
    change (t : ℝ) ≤ ((j + 1 : ℕ) : ℝ)
    push_cast; exact htj
  erw [hc, mul_one]
  rw [clampWindow_of_le (j + 2) _ (by exact hlt.le.trans (by push_cast; linarith))]
  rfl

open scoped Classical in
/-- The glued path of a compatible sequence (a constant path off the good set). -/
def glueTrajectory (y : CutoffTrajectory) : CadlagLocal :=
  if hy : y ∈ GoodTrajectory then
    ⟨glueFun y, isCadlag_of_local_windows _ (lastWindow y) (fun m t ht => glueFun_eq hy m t ht)⟩
  else ⟨fun _ => 0, IsCadlag.const⟩

theorem finiteCutoffWindows_glueTrajectory {y : CutoffTrajectory} (hy : y ∈ GoodTrajectory)
    (N : ℕ) : finiteCutoffWindows N (glueTrajectory y) = y.1 N := by
  funext i
  have hi : y.1 N i = lastWindow y i.val := coord_eq_last y i.val N (by omega)
  rw [hi]
  apply congrArg J1WindowD.mk
  apply Subtype.ext
  funext t
  refine Eq.trans ?_ (lastWindow_eq_glueFun hy i.val t).symm
  simp only [glueTrajectory, hy, dite_true]
  rfl

end

end

end DirectedUST.Infrastructure.HeavyTail
