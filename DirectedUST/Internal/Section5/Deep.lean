module

public import DirectedUST.Internal.Section5.StepRelations

/-!
# Lemma 5.5, probabilistic input: `gpm_deep` (packet L55)

`gpm_deep : ∃ y ≤ -2, 0 < gpm y`.  Iterating the case `n1` of `lemma_5_1` (`busemannFn_iter_n1`):
on the event `E_k` that the first `k` steps are `n1`, `B(1) = B^k(1) - k` where
`B^k = busemannFn (shiftN k ·)`.  By `prob_inter_shiftN` (deterministic time `k`),
`P[E_k ∩ {B^k(1) ≤ k - 2}] = 4^{-k} P[B(1) ≤ k - 2]`, which is positive for some `k`; that event is
almost surely inside `{B(1) - B(0) ≤ -2}`, a countable union of the level sets of `gpm`.
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Infrastructure.Walk
open scoped ENNReal

namespace DirectedUST.Internal

theorem uniformStep_n1_eq : uniformStep {Step.n1} = 4⁻¹ := by
  unfold uniformStep
  rw [ProbabilityTheory.uniformOn_univ]
  have : (Fintype.card Step : ℝ≥0∞) = 4 := by
    have h : Fintype.card Step = 4 := by decide
    rw [h]; norm_num
  simp [this]

theorem shiftN_zero_step (ω : ℕ → Step) : shiftN 0 ω = ω := by
  funext i; simp [shiftN]

theorem shiftN_shiftN' (j k : ℕ) (ω : ℕ → Step) : shiftN k (shiftN j ω) = shiftN (j + k) ω := by
  funext i; simp only [shiftN]; congr 1; omega

/-- iterating case `n1` of Lemma 5.1: after `k` steps `n1`, `B(1) = B^k(1) - k` -/
theorem busemannFn_iter_n1 : ∀ᵐ ω ∂walkLaw, ∀ k : ℕ, (∀ j < k, ω j = Step.n1) →
    busemannFn ω 1 = busemannFn (shiftN k ω) 1 - k := by
  have h : ∀ j : ℕ, ∀ᵐ ω ∂walkLaw, ω j = Step.n1 →
      busemannFn (shiftN j ω) 1 = busemannFn (shiftN (j + 1) ω) 1 - 1 := by
    intro j
    have := (measurePreserving_shiftN uniformStep j).quasiMeasurePreserving.ae
      (busemannFn_step_n1)
    filter_upwards [this] with ω hω h0
    have h1 := (hω (by simpa [shiftN] using h0)).2
    rw [shiftN_shiftN'] at h1
    exact h1
  filter_upwards [ae_all_iff.2 h] with ω hω k
  induction k with
  | zero => intro _; simp [shiftN_zero_step]
  | succ k ih =>
    intro hk
    have h1 := ih (fun j hj => hk j (by omega))
    have h2 := hω k (hk k (by omega))
    rw [h1, h2]; push_cast; ring


/-- the event that the first `k` steps are `n1` -/
def firstN1 (k : ℕ) : Set (ℕ → Step) := {ω | ∀ j < k, ω j = Step.n1}

theorem depsBelow_firstN1 (k : ℕ) : DepsBelow k (firstN1 k) := by
  intro ω ω' h
  simp only [firstN1, Set.mem_ofPred_eq]
  constructor
  · intro H j hj; rw [← h j hj]; exact H j hj
  · intro H j hj; rw [h j hj]; exact H j hj

theorem measurableSet_firstN1 (k : ℕ) : MeasurableSet (firstN1 k) :=
  (depsBelow_firstN1 k).measurableSet_of_finite Step.n1

theorem walkLaw_firstN1_ne_zero (k : ℕ) : walkLaw (firstN1 k) ≠ 0 := by
  have : firstN1 k = Set.pi (↑(Finset.range k)) (fun _ => ({Step.n1} : Set Step)) := by
    ext ω; simp [firstN1]
  unfold walkLaw
  rw [this, Measure.infinitePi_pi _ (fun i _ => MeasurableSet.singleton _)]
  simp [uniformStep_n1_eq]


theorem ae_busemannFn_zero : ∀ᵐ ω ∂walkLaw, busemannFn ω 0 = 0 := by
  filter_upwards [DirectedUST.prop_3_5, ae_xVertex_isSome] with ω h1 h2
  exact busemannFn_zero_of_good ⟨h1, h2⟩

/-- **Lemma 5.5, probabilistic input**: `P[B(1) - B(0) ≤ -2] > 0`, i.e. some `y ≤ -2` has
`g(y) > 0`.  From case `n1` of Lemma 5.1 iterated `k` times and
`P[first k steps = n1, B^k(1) ≤ k - 2] = 4^{-k} P[B(1) ≤ k - 2]` (`prob_inter_shiftN`). -/
theorem gpm_deep : ∃ y : ℤ, y ≤ -2 ∧ 0 < gpm y := by
  have hmeas : ∀ k : ℕ, MeasurableSet {ω : ℕ → Step | busemannFn ω 1 ≤ (k : ℤ) - 2} :=
    fun k => measurableSet_le (measurable_busemannFn_apply 1) measurable_const
  -- some level set has positive measure
  obtain ⟨k, hk⟩ : ∃ k : ℕ, walkLaw {ω : ℕ → Step | busemannFn ω 1 ≤ (k : ℤ) - 2} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hU : (⋃ k : ℕ, {ω : ℕ → Step | busemannFn ω 1 ≤ (k : ℤ) - 2}) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨(busemannFn ω 1).toNat + 2, by push_cast; omega⟩
    have := measure_iUnion_null hcon
    rw [hU] at this
    simp at this
  -- the product event
  have hprod := prob_inter_shiftN uniformStep (depsBelow_firstN1 k) (measurableSet_firstN1 k)
    Step.n1 (hmeas k)
  have hpos : 0 < walkLaw (firstN1 k ∩ shiftN k ⁻¹' {ω : ℕ → Step | busemannFn ω 1 ≤ (k : ℤ) - 2}) := by
    have : walkLaw (firstN1 k ∩ shiftN k ⁻¹' {ω : ℕ → Step | busemannFn ω 1 ≤ (k : ℤ) - 2}) =
        walkLaw (firstN1 k) * walkLaw {ω : ℕ → Step | busemannFn ω 1 ≤ (k : ℤ) - 2} := hprod
    rw [this]
    exact pos_iff_ne_zero.2 (mul_ne_zero (walkLaw_firstN1_ne_zero k) hk)
  -- it is almost surely contained in `B(1) ≤ -2`
  by_contra hcon
  push Not at hcon
  have hzero : ∀ y : {y : ℤ // y ≤ -2},
      walkLaw {ω : ℕ → Step | busemannFn ω 1 - busemannFn ω 0 = y.1} = 0 := by
    intro y
    have h1 : gpm y.1 ≤ 0 := hcon y.1 y.2
    have h2 : 0 ≤ gpm y.1 := ENNReal.toReal_nonneg
    have h3 : gpm y.1 = 0 := le_antisymm h1 h2
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h3
  have hU := measure_iUnion_null hzero
  have hsub : ∀ᵐ ω ∂walkLaw, ω ∈ firstN1 k ∩ shiftN k ⁻¹' {ω : ℕ → Step | busemannFn ω 1 ≤ (k : ℤ) - 2} →
      ω ∈ ⋃ y : {y : ℤ // y ≤ -2}, {ω : ℕ → Step | busemannFn ω 1 - busemannFn ω 0 = y.1} := by
    filter_upwards [busemannFn_iter_n1, ae_busemannFn_zero] with ω h1 h0 ⟨hE, hB⟩
    have := h1 k hE
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hB
    refine Set.mem_iUnion.2 ⟨⟨busemannFn ω 1, by omega⟩, ?_⟩
    simp [h0]
  have := measure_mono_ae hsub
  rw [hU] at this
  exact absurd hpos (not_lt.2 this)

end DirectedUST.Internal
