module

public import DirectedUST.Internal.Lemma210.Marks
public import DirectedUST.Frozen.Probability.UniformWalk
public import DirectedUST.Frozen.Probability.InstIsProbabilityMeasureUniformStep
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Frozen.Walk.InstFintypeStep
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.ConditionalProbability

/-!
# The measure-theoretic part of Lemma 2.10 (packet L2)

`uniformWalk n` is uniform on the finite type `Fin n → Step`; the unmarked-isomorphism class of the
Mullin map of a walk is in bijection with the `(|ba| + 1)(#halves + 1)` cells of marks; hence
conditionally on the class, the pair of marks is uniform (`lemma210_part2`), and orientation
invariance (`lemma210_part1`).
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem uniformStep_singleton (x : Step) : uniformStep {x} = 4⁻¹ := by
  unfold uniformStep
  rw [uniformOn_univ]
  have : (Fintype.card Step : ℝ≥0∞) = 4 := by
    have h : Fintype.card Step = 4 := by decide
    rw [h]; norm_num
  simp [this]

theorem uniformWalk_singleton (n : ℕ) (x : Fin n → Step) :
    uniformWalk n {x} = (4⁻¹ : ℝ≥0∞) ^ n := by
  unfold uniformWalk
  rw [Measure.pi_singleton]
  simp [uniformStep_singleton]

theorem uniformWalk_apply (n : ℕ) (A : Set (Fin n → Step)) :
    uniformWalk n A = (A.ncard : ℝ≥0∞) * (4⁻¹ : ℝ≥0∞) ^ n := by
  have hf : A.Finite := A.toFinite
  rw [← hf.coe_toFinset, ← sum_measure_singleton]
  simp only [uniformWalk_singleton, Finset.sum_const, nsmul_eq_mul]
  rw [Set.ncard_coe_finset]

/-- `uniformWalk n` is uniform on the finite type `Fin n → Step`: conditioning on a nonempty set `A`
gives the counting ratio. -/
theorem uniformWalk_cond (n : ℕ) (A B : Set (Fin n → Step)) (hA : A.Nonempty) :
    (uniformWalk n)[| A] B = ((A ∩ B).ncard : ℝ≥0∞) / (A.ncard : ℝ≥0∞) := by
  rw [cond_apply A.toFinite.measurableSet, uniformWalk_apply, uniformWalk_apply]
  have hc0 : (4⁻¹ : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (by simp)
  have hct : (4⁻¹ : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  have hA0 : (A.ncard : ℝ≥0∞) ≠ 0 := by
    simpa using (Set.ncard_pos A.toFinite).mpr hA |>.ne'
  have hAt : (A.ncard : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inl hA0) (Or.inl hAt), ENNReal.div_eq_inv_mul]
  calc (A.ncard : ℝ≥0∞)⁻¹ * ((4⁻¹ : ℝ≥0∞) ^ n)⁻¹ * (((A ∩ B).ncard : ℝ≥0∞) * (4⁻¹ : ℝ≥0∞) ^ n)
      = (A.ncard : ℝ≥0∞)⁻¹ * ((A ∩ B).ncard : ℝ≥0∞) *
          (((4⁻¹ : ℝ≥0∞) ^ n)⁻¹ * (4⁻¹ : ℝ≥0∞) ^ n) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hc0 hct, mul_one]

/-- The unmarked-isomorphism class of the Mullin map of `w₀` is in bijection with the
`(|ba| + 1)(#halves + 1)` cells of marks. -/
theorem class_ncard (n : ℕ) (w₀ : Fin n → Step) :
    {w : Fin n → Step | (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀))}.ncard =
      ((mullinMap (List.ofFn w₀)).arcLen + 1) * ((mullinMap (List.ofFn w₀)).halfCount + 1) := by
  set C := {w : Fin n → Step | (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀))}
    with hC
  let φ : (Fin n → Step) → ℕ × ℕ := fun w =>
    ((mullinMap (List.ofFn w)).vIdx, (mullinMap (List.ofFn w)).eIdx)
  have hM0 := (DirectedUST.prop_2_7.1 (List.ofFn w₀)).1
  have hinj : Set.InjOn φ C := by
    intro w hw w' hw' hφ
    have hr := marks_in_range n w
    have hal := mmap_arcLen_halfCount_unmarkedIso (DirectedUST.prop_2_7.1 (List.ofFn w)).1 hM0 hw
    obtain ⟨w₁, -, hu⟩ := exists_unique_walk_with_marks n w₀ (φ w).1 (φ w).2
      (hal.1 ▸ hr.1) (hal.2 ▸ hr.2)
    have e1 := hu w ⟨hw, rfl, rfl⟩
    have e2 := hu w' ⟨hw', (congrArg Prod.fst hφ).symm, (congrArg Prod.snd hφ).symm⟩
    exact e1.trans e2.symm
  have himg : φ '' C = ↑(Finset.range ((mullinMap (List.ofFn w₀)).arcLen + 1) ×ˢ
      Finset.range ((mullinMap (List.ofFn w₀)).halfCount + 1)) := by
    ext ⟨i, j⟩
    simp only [Set.mem_image, Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio,
      Nat.lt_succ_iff]
    constructor
    · rintro ⟨w, hw, hφ⟩
      have hr := marks_in_range n w
      have hal := mmap_arcLen_halfCount_unmarkedIso (DirectedUST.prop_2_7.1 (List.ofFn w)).1 hM0 hw
      have h1 : (mullinMap (List.ofFn w)).vIdx = i := congrArg Prod.fst hφ
      have h2 : (mullinMap (List.ofFn w)).eIdx = j := congrArg Prod.snd hφ
      exact ⟨h1 ▸ hal.1 ▸ hr.1, h2 ▸ hal.2 ▸ hr.2⟩
    · rintro ⟨hi, hj⟩
      obtain ⟨w, hw, -⟩ := exists_unique_walk_with_marks n w₀ i j hi hj
      exact ⟨w, hw.1, Prod.ext hw.2.1 hw.2.2⟩
  rw [← hinj.ncard_image, himg, Set.ncard_coe_finset, Finset.card_product,
    Finset.card_range, Finset.card_range]

/-- Lemma 2.10 (1) for the Mullin maps of walks. -/
theorem lemma210_part1 (n : ℕ) :
    (∀ (w w' : Fin n → Step) (m m' : MData MDart), mullinMap (List.ofFn w) = .proper m →
      mullinMap (List.ofFn w') = .proper m' → ∀ f : MDart → MDart, MData.IsUnmarkedIso f m m' →
        ∀ d ∈ m.dom, (d ∈ m.orient ↔ f d ∈ m'.orient)) := by
  intro w w' m m' hm hm' f hf
  have h1 := (DirectedUST.prop_2_7.1 (List.ofFn w)).1
  have h2 := (DirectedUST.prop_2_7.1 (List.ofFn w')).1
  rw [hm] at h1; rw [hm'] at h2
  exact orient_iso_invariant h1 h2 hf

/-- Lemma 2.10 (2): conditionally on the unmarked class, the marks are uniform on the cells. -/
theorem lemma210_part2 (n : ℕ) (w₀ : Fin n → Step) (i j : ℕ)
    (hi : i ≤ (mullinMap (List.ofFn w₀)).arcLen) (hj : j ≤ (mullinMap (List.ofFn w₀)).halfCount) :
    (uniformWalk n)[| {w | (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀))}]
        {w | (mullinMap (List.ofFn w)).vIdx = i ∧ (mullinMap (List.ofFn w)).eIdx = j} =
      ((((mullinMap (List.ofFn w₀)).arcLen + 1) * ((mullinMap (List.ofFn w₀)).halfCount + 1) :
        ℕ) : ℝ≥0∞)⁻¹ := by
  have hne : {w : Fin n → Step |
      (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀))}.Nonempty :=
    ⟨w₀, mmap_unmarkedIso_refl _⟩
  rw [uniformWalk_cond n _ _ hne, class_ncard]
  obtain ⟨w, hw, hu⟩ := exists_unique_walk_with_marks n w₀ i j hi hj
  have : {w : Fin n → Step | (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀))} ∩
      {w | (mullinMap (List.ofFn w)).vIdx = i ∧ (mullinMap (List.ofFn w)).eIdx = j} = {w} := by
    ext v; constructor
    · intro hv; exact hu v ⟨hv.1, hv.2.1, hv.2.2⟩
    · intro hv; rw [Set.mem_singleton_iff] at hv; subst hv; exact ⟨hw.1, hw.2.1, hw.2.2⟩
  rw [this, Set.ncard_singleton]
  simp

end DirectedUST.Internal
