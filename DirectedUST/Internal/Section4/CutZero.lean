module

public import DirectedUST.Internal.Section4.CondExp
public import DirectedUST.Internal.Section4.IncrStage
public import DirectedUST.Internal.Section4.Stationary

/-!
# The cut at `0` from the stage conditional independence (packets T17 / P44 of S4G)

* `indepFun_of_countable`, `indepFun_prod_left_of_indep` (G1): generic independence lemmas;
* `cutIndep_zero_of_stageCondIndep`: the families `(D_j)_{j ≤ 0}` and `(D_j)_{j ≥ 1}` of increments of the
  canonical Busemann function are independent, from `block_pattern_indep_of_stageCondIndep` for all
  block lengths `s` (the σ-algebras of the blocks form directed families,
  `indep_iSup_of_directed_le` twice).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

section Generic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- decomposition of the measure of `E ∩ X⁻¹ s` along the countably many values of `X` -/
theorem measure_inter_preimage_eq_tsum {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {X : Ω → α} (hX : Measurable X) (s : Set α) {E : Set Ω}
    (hE : MeasurableSet E) :
    μ (E ∩ X ⁻¹' s) = ∑' a : s, μ (E ∩ X ⁻¹' {(a : α)}) := by
  have h1 : E ∩ X ⁻¹' s = ⋃ a ∈ s, E ∩ X ⁻¹' {a} := by
    ext ω; simp
  rw [h1, measure_biUnion s.to_countable]
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
    exact (Set.mem_singleton_iff.1 h1.2).symm.trans (Set.mem_singleton_iff.1 h2.2)
  · exact fun a _ => hE.inter (hX (measurableSet_singleton a))

/-- independence of two discrete-valued random variables from the factorization on singletons -/
theorem indepFun_of_countable {α β : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ a b, μ (X ⁻¹' {a} ∩ Y ⁻¹' {b}) = μ (X ⁻¹' {a}) * μ (Y ⁻¹' {b})) :
    IndepFun X Y μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have e1 : μ (X ⁻¹' s ∩ Y ⁻¹' t) = ∑' a : s, ∑' b : t, μ (X ⁻¹' {(a : α)}) * μ (Y ⁻¹' {(b : β)}) := by
    rw [Set.inter_comm, measure_inter_preimage_eq_tsum hX s (hY (MeasurableSet.of_discrete))]
    refine tsum_congr fun a => ?_
    rw [Set.inter_comm, measure_inter_preimage_eq_tsum hY t (hX (measurableSet_singleton _))]
    exact tsum_congr fun b => h a b
  have e2 : μ (X ⁻¹' s) = ∑' a : s, μ (X ⁻¹' {(a : α)}) := by
    have := measure_inter_preimage_eq_tsum hX s (μ := μ) (E := Set.univ) MeasurableSet.univ
    simpa using this
  have e3 : μ (Y ⁻¹' t) = ∑' b : t, μ (Y ⁻¹' {(b : β)}) := by
    have := measure_inter_preimage_eq_tsum hY t (μ := μ) (E := Set.univ) MeasurableSet.univ
    simpa using this
  rw [e1, e2, e3, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]

/-- **G1**: if the discrete `X` is independent of `(Y, Z)` and `Y ⟂ Z`, then `(X, Y) ⟂ Z`. -/
theorem indepFun_prod_left_of_indep {α β γ : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace γ]
    [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z) (h1 : IndepFun X (fun ω => (Y ω, Z ω)) μ) (h2 : IndepFun Y Z μ) :
    IndepFun (fun ω => (X ω, Y ω)) Z μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro R T hR hT
  have hXY : Measurable fun ω => (X ω, Y ω) := hX.prodMk hY
  have key : ∀ a : α, μ (X ⁻¹' {a} ∩ ((fun ω => (X ω, Y ω)) ⁻¹' R ∩ Z ⁻¹' T)) =
      μ (X ⁻¹' {a}) * μ (Y ⁻¹' {b | (a, b) ∈ R} ∩ Z ⁻¹' T) := by
    intro a
    have hRa : MeasurableSet {b | (a, b) ∈ R} := measurable_prodMk_left hR
    have e : X ⁻¹' {a} ∩ ((fun ω => (X ω, Y ω)) ⁻¹' R ∩ Z ⁻¹' T) =
        X ⁻¹' {a} ∩ ((fun ω => (Y ω, Z ω)) ⁻¹' (({b | (a, b) ∈ R}) ×ˢ T)) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl, h, h'⟩; exact ⟨rfl, h, h'⟩
      · rintro ⟨h0, h, h'⟩; subst h0; exact ⟨rfl, h, h'⟩
    rw [e, h1.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton a) (hRa.prod hT)]
    congr 2
  have e1 : μ ((fun ω => (X ω, Y ω)) ⁻¹' R ∩ Z ⁻¹' T) =
      ∑' a : (Set.univ : Set α), μ (X ⁻¹' {(a : α)}) * μ (Y ⁻¹' {b | ((a : α), b) ∈ R} ∩ Z ⁻¹' T) := by
    have := measure_inter_preimage_eq_tsum hX Set.univ (μ := μ)
      (E := (fun ω => (X ω, Y ω)) ⁻¹' R ∩ Z ⁻¹' T) ((hXY hR).inter (hZ hT))
    simp only [Set.preimage_univ, Set.inter_univ] at this
    rw [this]
    refine tsum_congr fun a => ?_
    rw [Set.inter_comm]
    exact key a
  have e2 : μ ((fun ω => (X ω, Y ω)) ⁻¹' R) =
      ∑' a : (Set.univ : Set α), μ (X ⁻¹' {(a : α)}) * μ (Y ⁻¹' {b | ((a : α), b) ∈ R}) := by
    have := measure_inter_preimage_eq_tsum hX Set.univ (μ := μ)
      (E := (fun ω => (X ω, Y ω)) ⁻¹' R) (hXY hR)
    simp only [Set.preimage_univ, Set.inter_univ] at this
    rw [this]
    refine tsum_congr fun a => ?_
    have hRa : MeasurableSet {b | ((a : α), b) ∈ R} := measurable_prodMk_left hR
    have e : X ⁻¹' {(a : α)} ∩ ((fun ω => (X ω, Y ω)) ⁻¹' R) =
        X ⁻¹' {(a : α)} ∩ Y ⁻¹' {b | ((a : α), b) ∈ R} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h0, h⟩; exact ⟨h0, by rw [h0] at h; exact h⟩
      · rintro ⟨h0, h⟩; exact ⟨h0, by rw [h0]; exact h⟩
    rw [Set.inter_comm, e]
    exact (h1.comp measurable_id measurable_fst).measure_inter_preimage_eq_mul _ _
      (measurableSet_singleton (a : α)) hRa
  rw [e1, e2, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  rw [mul_assoc]
  congr 1
  have := h2.measure_inter_preimage_eq_mul _ _ (measurable_prodMk_left hR : MeasurableSet {b | ((a : α), b) ∈ R}) hT
  exact this

end Generic

/-! ### The cut at `0` -/

/-- the family of increments `(D_j)_{j ≤ k}` of the canonical Busemann function -/
def leftIncr (k : ℤ) (ω : ℕ → Step) : {j : ℤ // j ≤ k} → ℤ := fun j => incr (busemannFn ω) j

/-- the family of increments `(D_j)_{j ≥ k+1}` of the canonical Busemann function -/
def rightIncr (k : ℤ) (ω : ℕ → Step) : {j : ℤ // k + 1 ≤ j} → ℤ := fun j => incr (busemannFn ω) j

theorem measurable_leftIncr (k : ℤ) : Measurable (leftIncr k) :=
  measurable_pi_iff.2 fun j => measurable_incr_busemannFn j

theorem measurable_rightIncr (k : ℤ) : Measurable (rightIncr k) :=
  measurable_pi_iff.2 fun j => measurable_incr_busemannFn j

/-- the σ-algebra of the left block -/
@[instance_reducible] def blockLσ (s : ℕ) : MeasurableSpace (ℕ → Step) := MeasurableSpace.comap (blockL s) inferInstance

/-- the σ-algebra of the right block -/
@[instance_reducible] def blockRσ (s : ℕ) : MeasurableSpace (ℕ → Step) := MeasurableSpace.comap (blockR s) inferInstance

theorem blockLσ_mono : Monotone blockLσ := by
  intro s s' h
  unfold blockLσ
  rw [← measurable_iff_comap_le]
  have hm : Measurable[blockLσ s'] (blockL s') := comap_measurable _
  have : blockL s = (fun v : Fin s' → ℤ => fun i : Fin s => v (Fin.castLE h i)) ∘ blockL s' := rfl
  rw [this]
  exact (measurable_pi_iff.2 fun i => measurable_pi_apply _).comp hm

theorem blockRσ_mono : Monotone blockRσ := by
  intro s s' h
  unfold blockRσ
  rw [← measurable_iff_comap_le]
  have hm : Measurable[blockRσ s'] (blockR s') := comap_measurable _
  have : blockR s = (fun v : Fin s' → ℤ => fun i : Fin s => v (Fin.castLE h i)) ∘ blockR s' := rfl
  rw [this]
  exact (measurable_pi_iff.2 fun i => measurable_pi_apply _).comp hm

theorem blockLσ_le (s : ℕ) : blockLσ s ≤ (inferInstance : MeasurableSpace (ℕ → Step)) := (measurable_blockL s).comap_le
theorem blockRσ_le (s : ℕ) : blockRσ s ≤ (inferInstance : MeasurableSpace (ℕ → Step)) := (measurable_blockR s).comap_le

/-- **Cut at `0`**, conditional on the two stage hypotheses: `(D_j)_{j ≤ 0} ⟂ (D_j)_{j ≥ 1}`. -/
theorem cutIndep_zero_of_stageCondIndep (hI : IncrEqStageInc) (hC : StageCondIndep) :
    IndepFun (leftIncr 0) (rightIncr 0) walkLaw := by
  have hblk : ∀ s, Indep (blockLσ s) (blockRσ s) walkLaw := fun s => by
    have : IndepFun (blockL s) (blockR s) walkLaw :=
      indepFun_of_countable (measurable_blockL s) (measurable_blockR s) fun u v => by
        simpa [Set.preimage, Set.inter_def] using block_pattern_indep_of_stageCondIndep hI hC s u v
    exact (IndepFun_iff_Indep _ _ _).1 this
  have hst : ∀ s t, Indep (blockLσ s) (blockRσ t) walkLaw := fun s t =>
    indep_of_indep_of_le_right
      (indep_of_indep_of_le_left (hblk (max s t)) (blockLσ_mono (le_max_left s t)))
      (blockRσ_mono (le_max_right s t))
  have h1 : ∀ t, Indep (⨆ s, blockLσ s) (blockRσ t) walkLaw := fun t =>
    indep_iSup_of_directed_le (fun s => hst s t) blockLσ_le (blockRσ_le t)
      blockLσ_mono.directed_le
  have h2 : Indep (⨆ s, blockLσ s) (⨆ t, blockRσ t) walkLaw :=
    (indep_iSup_of_directed_le (fun t => (h1 t).symm) blockRσ_le
      (iSup_le blockLσ_le) blockRσ_mono.directed_le).symm
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h2 ?_) ?_
  · rw [← measurable_iff_comap_le]
    refine (@measurable_pi_iff _ _ _ (⨆ s, blockLσ s) _ _).2 fun j => ?_
    obtain ⟨j, hj⟩ := j
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = -(i : ℤ) := ⟨(-j).toNat, by omega⟩
    have hm : Measurable[blockLσ (i + 1)] (blockL (i + 1)) := comap_measurable _
    have : (fun ω => leftIncr 0 ω ⟨-(i : ℤ), hj⟩) =
        (fun v : Fin (i + 1) → ℤ => v ⟨i, Nat.lt_succ_self i⟩) ∘ blockL (i + 1) := rfl
    rw [this]
    exact ((measurable_pi_apply _).comp hm).mono (le_iSup blockLσ (i + 1)) le_rfl
  · rw [← measurable_iff_comap_le]
    refine (@measurable_pi_iff _ _ _ (⨆ t, blockRσ t) _ _).2 fun j => ?_
    obtain ⟨j, hj⟩ := j
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = (i : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
    have hm : Measurable[blockRσ (i + 1)] (blockR (i + 1)) := comap_measurable _
    have : (fun ω => rightIncr 0 ω ⟨(i : ℤ) + 1, hj⟩) =
        (fun v : Fin (i + 1) → ℤ => v ⟨i, Nat.lt_succ_self i⟩) ∘ blockR (i + 1) := rfl
    rw [this]
    exact ((measurable_pi_apply _).comp hm).mono (le_iSup blockRσ (i + 1)) le_rfl

end DirectedUST.Internal
