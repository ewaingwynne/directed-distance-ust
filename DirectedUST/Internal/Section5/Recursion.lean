module

public import DirectedUST.Internal.Section5.RecursionLaws
public import DirectedUST.Internal.Thm18.GenFun

/-!
# Lemma 5.2: the recursion (5.13) (packet L52)

`lemma_5_2_of_CI : Lemma219CI → Rec513 fpm gpm`.  Condition on the first step `ω 0` (probability
`1/4` each, independent of `shiftN 1 ω`); by `lemma_5_1` the pair `(-B(-1), B(1))` is, on each of the
four cases, a function of the increments of `B¹ = busemannFn (shiftN 1 ω)`, which has the law of
`busemannFn` (`measurePreserving_shiftN`).  The probability of the corresponding event `W_s` of
`busemannFn` is computed from the independence (`thm_1_7_1_of_CI`) and the stationarity of its
increments: the four cases give the six terms of (5.13).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

/-- the events of `busemannFn` of the four cases of (5.13) -/
def recW1 (x y : ℤ) : Set (ℕ → Step) := {ω | (1 : ℤ) = x ∧ busemannFn ω 1 - 1 = y}
def recW2 (x y : ℤ) : Set (ℕ → Step) := {ω | -busemannFn ω (-1) = x ∧ (0 : ℤ) = y}
def recW3 (x y : ℤ) : Set (ℕ → Step) :=
  {ω | -(busemannFn ω (-2) - min (busemannFn ω (-1)) 1) = x ∧
    busemannFn ω 1 - min (busemannFn ω (-1)) 1 = y}
def recW4 (x y : ℤ) : Set (ℕ → Step) :=
  {ω | -(busemannFn ω (-1) - min (busemannFn ω 1 + 1) 0) = x ∧
    busemannFn ω 2 - min (busemannFn ω 1 + 1) 0 = y}

theorem measurableSet_recW3 (x y : ℤ) : MeasurableSet (recW3 x y) := by
  have h1 := measurable_busemannFn_apply (-1)
  have h2 := measurable_busemannFn_apply (-2)
  have h3 := measurable_busemannFn_apply 1
  refine (measurableSet_eq_fun (h2.sub (h1.min measurable_const)).neg measurable_const).inter
    (measurableSet_eq_fun (h3.sub (h1.min measurable_const)) measurable_const)

theorem measurableSet_recW4 (x y : ℤ) : MeasurableSet (recW4 x y) := by
  have h1 := measurable_busemannFn_apply (-1)
  have h2 := measurable_busemannFn_apply 2
  have h3 := measurable_busemannFn_apply 1
  refine (measurableSet_eq_fun (h1.sub ((h3.add_const 1).min measurable_const)).neg
    measurable_const).inter
    (measurableSet_eq_fun (h2.sub ((h3.add_const 1).min measurable_const)) measurable_const)

theorem measurableSet_recW1 (x y : ℤ) : MeasurableSet (recW1 x y) :=
  (MeasurableSet.const (1 = x)).inter
    (measurableSet_eq_fun ((measurable_busemannFn_apply 1).sub_const 1) measurable_const)

theorem measurableSet_recW2 (x y : ℤ) : MeasurableSet (recW2 x y) :=
  (measurableSet_eq_fun (measurable_busemannFn_apply (-1)).neg measurable_const).inter
    (MeasurableSet.const (0 = y))

theorem measureReal_recW1 (x y : ℤ) :
    walkLaw.real (recW1 x y) = if x = 1 then gpm (y + 1) else 0 := by
  by_cases hx : x = 1
  · subst hx
    simp only [ite_true]
    rw [← measureReal_incr_right 1 le_rfl (y + 1)]
    refine measureReal_congr ?_
    filter_upwards [ae_busemannFn_zero] with ω h0
    apply propext
    simp [recW1, incr, h0]
    omega
  · have : recW1 x y = ∅ := by
      ext ω; simp only [recW1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    simp [this, hx]

theorem measureReal_recW2 (x y : ℤ) :
    walkLaw.real (recW2 x y) = if y = 0 then fpm x else 0 := by
  by_cases hy : y = 0
  · subst hy
    simp only [ite_true]
    rw [← measureReal_incr_left 0 le_rfl x]
    refine measureReal_congr ?_
    filter_upwards [ae_busemannFn_zero] with ω h0
    apply propext
    simp [recW2, incr, h0]
  · have : recW2 x y = ∅ := by
      ext ω; simp only [recW2, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    simp [this, hy]

theorem summable_ite_le (p : ℤ → ℝ) (hp : HasSum p 1) (hp0 : ∀ z, 0 ≤ p z) (c : ℤ → ℝ)
    (c0 : ∀ z, 0 ≤ c z) (c1 : ∀ z, c z ≤ 1) (P : ℤ → Prop) [DecidablePred P] :
    Summable fun z : ℤ => if P z then p z * c z else 0 := by
  refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_) hp.summable
  · split_ifs
    · exact mul_nonneg (hp0 z) (c0 z)
    · exact le_rfl
  · split_ifs
    · calc p z * c z ≤ p z * 1 := mul_le_mul_of_nonneg_left (c1 z) (hp0 z)
        _ = p z := mul_one _
    · exact hp0 z

theorem measureReal_recW3 (CI : Lemma219CI) (x y : ℤ) :
    walkLaw.real (recW3 x y) =
      fpm 0 * fpm x * gpm y + fpm 1 * fpm x * gpm (y - 1) +
        gpm (y + 1) * ∑' z : ℤ, (if z ≤ -1 then fpm z * fpm (x - z - 1) else 0) := by
  have hsum := hasSum_real_split (φ := fun ω => incr (busemannFn ω) 0)
    (measurable_incr_busemannFn' 0) (measurableSet_recW3 x y)
  -- the terms for `D_0 = z ≤ 1`
  have hle : ∀ z : ℤ, z ≤ 1 →
      walkLaw.real (recW3 x y ∩ (fun ω => incr (busemannFn ω) 0) ⁻¹' {z}) =
        fpm (x - z - min (-z) 1) * fpm z * gpm (y + min (-z) 1) := by
    intro z hz
    have e : walkLaw.real (recW3 x y ∩ (fun ω => incr (busemannFn ω) 0) ⁻¹' {z}) =
        walkLaw.real {ω | incr (busemannFn ω) (-1) = x - z - min (-z) 1 ∧
          incr (busemannFn ω) 0 = z ∧ incr (busemannFn ω) 1 = y + min (-z) 1} := by
      refine measureReal_congr ?_
      filter_upwards [ae_busemannFn_zero] with ω h0
      apply propext
      simp only [recW3, incr, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff, h0]
      norm_num
      omega
    rw [e, measureReal_incr_three CI (by norm_num) (by norm_num) (by norm_num),
      measureReal_incr_left (-1) (by norm_num), measureReal_incr_left 0 le_rfl,
      measureReal_incr_right 1 le_rfl]
  have hterm : ∀ z : ℤ,
      walkLaw.real (recW3 x y ∩ (fun ω => incr (busemannFn ω) 0) ⁻¹' {z}) =
        ((if z = 0 then fpm 0 * fpm x * gpm y else 0) +
          (if z = 1 then fpm 1 * fpm x * gpm (y - 1) else 0)) +
        gpm (y + 1) * (if z ≤ -1 then fpm z * fpm (x - z - 1) else 0) := by
    intro z
    rcases lt_or_ge 1 z with hz | hz
    · have h0 : fpm z = 0 := fpm_eq_zero_of_one_lt hz
      have hz1 : ¬ z = 0 := by omega
      have hz2 : ¬ z = 1 := by omega
      have hz3 : ¬ z ≤ -1 := by omega
      simp only [hz1, hz2, hz3, ite_false, add_zero, mul_zero]
      refine le_antisymm ?_ measureReal_nonneg
      calc _ ≤ walkLaw.real ((fun ω => incr (busemannFn ω) 0) ⁻¹' {z}) :=
            measureReal_mono Set.inter_subset_right
        _ = 0 := by rw [← h0]; exact measureReal_incr_left 0 le_rfl z
    · rw [hle z hz]
      rcases lt_trichotomy z 0 with h | h | h
      · have hz1 : ¬ z = 0 := by omega
        have hz2 : ¬ z = 1 := by omega
        have hz3 : z ≤ -1 := by omega
        have m1 : min (-z) 1 = 1 := min_eq_right (by omega)
        simp only [hz1, hz2, hz3, ite_false, ite_true, zero_add, m1]
        have : x - z - 1 = x - z - 1 := rfl
        ring
      · subst h
        have a : x - 0 - min (-0 : ℤ) 1 = x := by omega
        have b : y + min (-0 : ℤ) 1 = y := by omega
        simp only [a, b, ↓reduceIte, show (0:ℤ) ≠ 1 by norm_num, show ¬ (0:ℤ) ≤ -1 by norm_num]
        ring
      · have hz' : z = 1 := by omega
        subst hz'
        have a : x - 1 - min (-1 : ℤ) 1 = x := by omega
        have b : y + min (-1 : ℤ) 1 = y - 1 := by omega
        simp only [a, b, ↓reduceIte, show (1:ℤ) ≠ 0 by norm_num, show ¬ (1:ℤ) ≤ -1 by norm_num]
        ring
  have hT : HasSum (fun z : ℤ =>
      ((if z = 0 then fpm 0 * fpm x * gpm y else 0) +
          (if z = 1 then fpm 1 * fpm x * gpm (y - 1) else 0)) +
        gpm (y + 1) * (if z ≤ -1 then fpm z * fpm (x - z - 1) else 0))
      (fpm 0 * fpm x * gpm y + fpm 1 * fpm x * gpm (y - 1) +
        gpm (y + 1) * ∑' z : ℤ, (if z ≤ -1 then fpm z * fpm (x - z - 1) else 0)) := by
    refine ((hasSum_ite_eq (0 : ℤ) _).add (hasSum_ite_eq (1 : ℤ) _)).add ?_
    exact (summable_ite_le fpm hasSum_fpm fpm_nonneg (fun z => fpm (x - z - 1))
      (fun z => fpm_nonneg _) (fun z => fpm_le_one _) (fun z => z ≤ -1)).hasSum.mul_left _
  simp only [hterm] at hsum
  exact hsum.unique hT

theorem measureReal_recW4 (CI : Lemma219CI) (x y : ℤ) :
    walkLaw.real (recW4 x y) =
      fpm x * ∑' z : ℤ, (if 0 ≤ z then gpm z * gpm (y - z) else 0) +
        gpm (y + 1) * ∑' z : ℤ, (if z ≤ -1 then gpm z * fpm (x - z - 1) else 0) := by
  have hsum := hasSum_real_split (φ := fun ω => incr (busemannFn ω) 1)
    (measurable_incr_busemannFn' 1) (measurableSet_recW4 x y)
  have hterm : ∀ z : ℤ,
      walkLaw.real (recW4 x y ∩ (fun ω => incr (busemannFn ω) 1) ⁻¹' {z}) =
        fpm x * (if 0 ≤ z then gpm z * gpm (y - z) else 0) +
          gpm (y + 1) * (if z ≤ -1 then gpm z * fpm (x - z - 1) else 0) := by
    intro z
    have e : walkLaw.real (recW4 x y ∩ (fun ω => incr (busemannFn ω) 1) ⁻¹' {z}) =
        walkLaw.real {ω | incr (busemannFn ω) 0 = x - min (z + 1) 0 ∧
          incr (busemannFn ω) 1 = z ∧ incr (busemannFn ω) 2 = y + min (z + 1) 0 - z} := by
      refine measureReal_congr ?_
      filter_upwards [ae_busemannFn_zero] with ω h0
      apply propext
      simp only [recW4, incr, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff, h0]
      norm_num
      omega
    rw [e, measureReal_incr_three CI (by norm_num) (by norm_num) (by norm_num),
      measureReal_incr_left 0 le_rfl, measureReal_incr_right 1 le_rfl,
      measureReal_incr_right 2 (by norm_num)]
    rcases lt_or_ge z 0 with h | h
    · have m1 : min (z + 1) 0 = z + 1 := min_eq_left (by omega)
      have hz1 : ¬ 0 ≤ z := by omega
      have hz2 : z ≤ -1 := by omega
      simp only [hz1, hz2, m1, ite_false, ite_true, mul_zero, zero_add]
      have e1 : x - (z + 1) = x - z - 1 := by ring
      have e2 : y + (z + 1) - z = y + 1 := by ring
      rw [e1, e2]; ring
    · have m1 : min (z + 1) 0 = 0 := min_eq_right (by omega)
      have hz2 : ¬ z ≤ -1 := by omega
      simp only [h, hz2, m1, ite_false, ite_true, mul_zero, add_zero]
      ring_nf
  have hT : HasSum (fun z : ℤ => fpm x * (if 0 ≤ z then gpm z * gpm (y - z) else 0) +
          gpm (y + 1) * (if z ≤ -1 then gpm z * fpm (x - z - 1) else 0))
      (fpm x * ∑' z : ℤ, (if 0 ≤ z then gpm z * gpm (y - z) else 0) +
        gpm (y + 1) * ∑' z : ℤ, (if z ≤ -1 then gpm z * fpm (x - z - 1) else 0)) := by
    refine HasSum.add ?_ ?_
    · exact (summable_ite_le gpm hasSum_gpm gpm_nonneg (fun z => gpm (y - z))
        (fun z => gpm_nonneg _) (fun z => gpm_le_one _) (fun z => 0 ≤ z)).hasSum.mul_left _
    · exact (summable_ite_le gpm hasSum_gpm gpm_nonneg (fun z => fpm (x - z - 1))
        (fun z => fpm_nonneg _) (fun z => fpm_le_one _) (fun z => z ≤ -1)).hasSum.mul_left _
  simp only [hterm] at hsum
  exact hsum.unique hT


theorem uniformStep_singleton_rec (s : Step) : uniformStep {s} = 4⁻¹ := by
  unfold uniformStep
  rw [ProbabilityTheory.uniformOn_univ]
  have : (Fintype.card Step : ENNReal) = 4 := by
    have h : Fintype.card Step = 4 := by decide
    rw [h]; norm_num
  simp [this]

/-- the event that the first step is `s` -/
def firstStep (s : Step) : Set (ℕ → Step) := {ω | ω 0 = s}

theorem measurableSet_firstStep (s : Step) : MeasurableSet (firstStep s) :=
  measurableSet_eq_fun (measurable_pi_apply 0) measurable_const

theorem walkLaw_firstStep (s : Step) : walkLaw (firstStep s) = 4⁻¹ := by
  have : firstStep s = Set.pi (↑(Finset.range 1)) (fun _ => ({s} : Set Step)) := by
    ext ω; simp [firstStep]
  unfold walkLaw
  rw [this, Measure.infinitePi_pi _ (fun i _ => MeasurableSet.singleton _)]
  simp [uniformStep_singleton_rec]

/-- the first step is independent of the shifted walk -/
theorem measureReal_firstStep_inter (s : Step) {V : Set (ℕ → Step)} (hV : MeasurableSet V) :
    walkLaw.real (firstStep s ∩ shiftN 1 ⁻¹' V) = 4⁻¹ * walkLaw.real V := by
  have hdep : DepsBelow 1 (firstStep s) := by
    intro ω ω' h
    simp only [firstStep, Set.mem_ofPred_eq]
    rw [h 0 (by norm_num)]
  have h := prob_inter_shiftN uniformStep hdep (measurableSet_firstStep s) s hV
  have h' : walkLaw (firstStep s ∩ shiftN 1 ⁻¹' V) = walkLaw (firstStep s) * walkLaw V := h
  rw [walkLaw_firstStep] at h'
  rw [measureReal_def, h', measureReal_def, ENNReal.toReal_mul]
  norm_num


/-- the event `(-B(-1), B(1)) = (x, y)` -/
def recWm (x y : ℤ) : Set (ℕ → Step) := {ω | -busemannFn ω (-1) = x ∧ busemannFn ω 1 = y}

theorem measurableSet_recWm (x y : ℤ) : MeasurableSet (recWm x y) :=
  (measurableSet_eq_fun (measurable_busemannFn_apply (-1)).neg measurable_const).inter
    (measurableSet_eq_fun (measurable_busemannFn_apply 1) measurable_const)

theorem measureReal_recWm (CI : Lemma219CI) (x y : ℤ) : walkLaw.real (recWm x y) = fpm x * gpm y := by
  have h := measureReal_incr_two CI (a := 0) (b := 1) (by norm_num) x y
  rw [measureReal_incr_left 0 le_rfl, measureReal_incr_right 1 le_rfl] at h
  rw [← h]
  refine measureReal_congr ?_
  filter_upwards [ae_busemannFn_zero] with ω h0
  apply propext
  simp [recWm, incr, h0]

/-- **Lemma 5.2** (the recursion (5.13) for the pmfs of the two increments), conditional on
`Lemma219CI` (the independence of the increments, Theorem 1.7 (1)). -/
theorem lemma_5_2_of_CI (CI : Lemma219CI) : Rec513 fpm gpm := by
  intro x y
  have hm := measurableSet_recWm x y
  -- partition along the first step
  have hpart : walkLaw.real (recWm x y) =
      walkLaw.real (recWm x y ∩ firstStep Step.n1) + walkLaw.real (recWm x y ∩ firstStep Step.n2) +
      walkLaw.real (recWm x y ∩ firstStep Step.e1) + walkLaw.real (recWm x y ∩ firstStep Step.e2) := by
    have h := measureReal_iUnion_fintype (μ := walkLaw)
      (f := fun s : Step => recWm x y ∩ firstStep s)
      (fun a b hab => Set.disjoint_left.2 fun ω h1 h2 => hab (h1.2.symm.trans h2.2))
      (fun s => hm.inter (measurableSet_firstStep s))
    have hU : (⋃ s : Step, recWm x y ∩ firstStep s) = recWm x y := by
      ext ω; simp [firstStep]
    rw [hU] at h
    have hu : (Finset.univ : Finset Step) = {Step.n1, Step.n2, Step.e1, Step.e2} := by decide
    rw [h, hu]
    simp [Finset.sum_insert]
    ring
  have c1 : walkLaw.real (recWm x y ∩ firstStep Step.n1) =
      4⁻¹ * (if x = 1 then gpm (y + 1) else 0) := by
    rw [← measureReal_recW1, ← measureReal_firstStep_inter Step.n1 (measurableSet_recW1 x y)]
    refine measureReal_congr ?_
    filter_upwards [lemma_5_1] with ω h
    apply propext
    simp only [recWm, recW1, firstStep, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      obtain ⟨e1, e2⟩ := h.1 c
      exact ⟨c, by omega⟩
    · rintro ⟨c, a, b⟩
      obtain ⟨e1, e2⟩ := h.1 c
      exact ⟨⟨by omega, by omega⟩, c⟩
  have c2 : walkLaw.real (recWm x y ∩ firstStep Step.n2) =
      4⁻¹ * (if y = 0 then fpm x else 0) := by
    rw [← measureReal_recW2, ← measureReal_firstStep_inter Step.n2 (measurableSet_recW2 x y)]
    refine measureReal_congr ?_
    filter_upwards [lemma_5_1] with ω h
    apply propext
    simp only [recWm, recW2, firstStep, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      obtain ⟨e1, e2⟩ := h.2.1 c
      exact ⟨c, by omega⟩
    · rintro ⟨c, a, b⟩
      obtain ⟨e1, e2⟩ := h.2.1 c
      exact ⟨⟨by omega, by omega⟩, c⟩
  have c3 : walkLaw.real (recWm x y ∩ firstStep Step.e1) = 4⁻¹ * walkLaw.real (recW3 x y) := by
    rw [← measureReal_firstStep_inter Step.e1 (measurableSet_recW3 x y)]
    refine measureReal_congr ?_
    filter_upwards [lemma_5_1] with ω h
    apply propext
    simp only [recWm, recW3, firstStep, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      obtain ⟨e1, e2⟩ := h.2.2.1 c
      exact ⟨c, by omega⟩
    · rintro ⟨c, a, b⟩
      obtain ⟨e1, e2⟩ := h.2.2.1 c
      exact ⟨⟨by omega, by omega⟩, c⟩
  have c4 : walkLaw.real (recWm x y ∩ firstStep Step.e2) = 4⁻¹ * walkLaw.real (recW4 x y) := by
    rw [← measureReal_firstStep_inter Step.e2 (measurableSet_recW4 x y)]
    refine measureReal_congr ?_
    filter_upwards [lemma_5_1] with ω h
    apply propext
    simp only [recWm, recW4, firstStep, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      obtain ⟨e1, e2⟩ := h.2.2.2 c
      exact ⟨c, by omega⟩
    · rintro ⟨c, a, b⟩
      obtain ⟨e1, e2⟩ := h.2.2.2 c
      exact ⟨⟨by omega, by omega⟩, c⟩
  have key := hpart
  rw [measureReal_recWm CI, c1, c2, c3, c4, measureReal_recW3 CI, measureReal_recW4 CI] at key
  linarith

end DirectedUST.Internal
