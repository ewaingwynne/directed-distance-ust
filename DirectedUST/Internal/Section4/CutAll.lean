module

public import DirectedUST.Internal.Section4.CutZero
public import DirectedUST.Internal.Section4.PrefixRight
public import DirectedUST.Internal.Section4.PrefixLeft
public import DirectedUST.Internal.Section4.ShiftRight
public import DirectedUST.Internal.Section4.Stages
public import DirectedUST.Infrastructure.Walk.StoppedMeasurable
public import Mathlib.Probability.Independence.Basic
public import DirectedDistances.Probability.CutIndependence

/-!
# All integer cuts and Theorem 1.7 (1), conditional on `StageCondIndep` (packets T17 / P44 of S4G)

* `indepFun_prefix_stoppedShift`: for an a.s. finite coordinate stopping time `τ`, and `Y ⟂ Z` under
  `walkLaw`, `(prefix_τ, Y ∘ θ_τ) ⟂ Z ∘ θ_τ` (strong Markov property and the generic lemma G1);
* `cutIndep_busemannFn_of_stageCondIndep`: the cut `(D_j)_{j ≤ k} ⟂ (D_j)_{j ≥ k+1}` for every
  `k : ℤ` (shift at `η_k` / `τ_{|k|}`, SI-R + PM-R / SI-L + PM-L);
* `thm_1_7_1_of_stageCondIndep`: the mutual independence of `(X(k) - X(k-1))_{k ∈ ℤ}` (anchor
  statement of `thm_1_7_1`), conditional on `IncrEqStageInc` and `StageCondIndep`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

/-! ### Strong Markov at an a.s. finite stopping time -/

/-- the walk shifted at `τ` -/
def stoppedShift (τ : (ℕ → Step) → ℕ∞) (ω : ℕ → Step) : ℕ → Step := shiftN (τ ω).toNat ω

/-- the prefix up to `τ` -/
def stoppedPrefix (τ : (ℕ → Step) → ℕ∞) (ω : ℕ → Step) : List Step := prefixList ω (τ ω).toNat

theorem measurable_toNat_stopping {τ : (ℕ → Step) → ℕ∞} (hτ : IsCoordStoppingTime τ) :
    Measurable fun ω => (τ ω).toNat := by
  have hm : Measurable τ := by
    refine measurable_to_countable' fun x => ?_
    induction x using ENat.recTopCoe with
    | top => exact hτ.measurableSet_top
    | coe n => exact hτ.measurableSet_eq n
  exact (measurable_from_top (f := ENat.toNat)).comp hm

theorem measurable_stoppedShift {τ : (ℕ → Step) → ℕ∞} (hτ : IsCoordStoppingTime τ) :
    Measurable (stoppedShift τ) :=
  measurable_comp_nat (fun ω => (τ ω).toNat) (measurable_toNat_stopping hτ)
    (fun n ω => shiftN n ω) fun n => measurable_shiftN n

theorem measurable_stoppedPrefix {τ : (ℕ → Step) → ℕ∞} (hτ : IsCoordStoppingTime τ) :
    Measurable (stoppedPrefix τ) :=
  measurable_comp_nat (fun ω => (τ ω).toNat) (measurable_toNat_stopping hτ)
    (fun n ω => prefixList ω n) measurable_prefixList

/-- strong Markov property for events determined by the prefix at `τ` -/
theorem measure_inter_stoppedShift {τ : (ℕ → Step) → ℕ∞} (hfin : ∀ᵐ ω ∂walkLaw, τ ω ≠ ⊤)
    {A B : Set (ℕ → Step)} (hA : ∀ n : ℕ, DepsBelow n (A ∩ {ω | τ ω = n}))
    (hB : MeasurableSet B) :
    walkLaw (A ∩ stoppedShift τ ⁻¹' B) = walkLaw A * walkLaw B := by
  have hSM := strongMarkov_inter uniformStep (τ := τ) hA hB
  have e1 : A ∩ stoppedShift τ ⁻¹' B =ᵐ[walkLaw]
      (A ∩ {ω | τ ω ≠ ⊤} ∩ {ω | shiftN (τ ω).toNat ω ∈ B}) := by
    filter_upwards [hfin] with ω h
    simp [stoppedShift, h]
  have e2 : A =ᵐ[walkLaw] (A ∩ {ω | τ ω ≠ ⊤}) := by
    filter_upwards [hfin] with ω h
    simp [h]
  rw [measure_congr e1, measure_congr e2]
  exact hSM

theorem indepFun_prefix_stoppedShift {τ : (ℕ → Step) → ℕ∞} (hτ : IsCoordStoppingTime τ)
    (hfin : ∀ᵐ ω ∂walkLaw, τ ω ≠ ⊤) {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {Y : (ℕ → Step) → β} {Z : (ℕ → Step) → γ} (hY : Measurable Y) (hZ : Measurable Z)
    (h : IndepFun Y Z walkLaw) :
    IndepFun (fun ω => (stoppedPrefix τ ω, Y (stoppedShift τ ω)))
      (fun ω => Z (stoppedShift τ ω)) walkLaw := by
  have hθ := measurable_stoppedShift hτ
  have hP := measurable_stoppedPrefix hτ
  have hmap : ∀ B, MeasurableSet B → walkLaw (stoppedShift τ ⁻¹' B) = walkLaw B := by
    intro B hB
    have := measure_inter_stoppedShift hfin (A := Set.univ) (B := B)
      (fun n => by simpa using hτ n) hB
    simpa using this
  have hPθ : IndepFun (stoppedPrefix τ) (stoppedShift τ) walkLaw := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro U B _ hB
    have := measure_inter_stoppedShift hfin (A := stoppedPrefix τ ⁻¹' U) (B := B) (fun n => by
      have e : stoppedPrefix τ ⁻¹' U ∩ {ω | τ ω = n} =
          {ω | τ ω = n} ∩ {ω | prefixList ω n ∈ U} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, stoppedPrefix]
        constructor
        · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h2, by simpa using h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨by rw [h2]; simpa using h1, h2⟩
      rw [e]; exact depsBelow_stopped_cell hτ (· ∈ U) n) hB
    rw [this, hmap B hB]
  have h1 : IndepFun (stoppedPrefix τ) (fun ω => (Y (stoppedShift τ ω), Z (stoppedShift τ ω)))
      walkLaw :=
    hPθ.comp measurable_id (hY.prodMk hZ)
  have h2 : IndepFun (fun ω => Y (stoppedShift τ ω)) (fun ω => Z (stoppedShift τ ω)) walkLaw := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
    intro S T hS hT
    change walkLaw (stoppedShift τ ⁻¹' (Y ⁻¹' S ∩ Z ⁻¹' T)) =
      walkLaw (stoppedShift τ ⁻¹' (Y ⁻¹' S)) * walkLaw (stoppedShift τ ⁻¹' (Z ⁻¹' T))
    rw [hmap _ ((hY hS).inter (hZ hT)), hmap _ (hY hS), hmap _ (hZ hT)]
    exact h S T hS hT
  exact indepFun_prod_left_of_indep hP (hY.comp hθ) (hZ.comp hθ) h1 h2

/-- Assembling an independence from a stopped decomposition. -/
theorem indepFun_of_stopped_decomposition {τ : (ℕ → Step) → ℕ∞} (hτ : IsCoordStoppingTime τ)
    (hfin : ∀ᵐ ω ∂walkLaw, τ ω ≠ ⊤) {β γ L R : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace L] [MeasurableSpace R]
    {Y : (ℕ → Step) → β} {Z : (ℕ → Step) → γ} (hY : Measurable Y) (hZ : Measurable Z)
    (h : IndepFun Y Z walkLaw) {Φ : List Step × β → L} {Γ : γ → R} (hΦ : Measurable Φ)
    (hΓ : Measurable Γ) {F : (ℕ → Step) → L} {F' : (ℕ → Step) → R}
    (hF : F =ᵐ[walkLaw] fun ω => Φ (stoppedPrefix τ ω, Y (stoppedShift τ ω)))
    (hF' : F' =ᵐ[walkLaw] fun ω => Γ (Z (stoppedShift τ ω))) : IndepFun F F' walkLaw :=
  ((indepFun_prefix_stoppedShift hτ hfin hY hZ h).comp hΦ hΓ).congr hF.symm hF'.symm

/-- the left data `(D_{-i})_{i ≥ 0}` -/
def leftData (ω : ℕ → Step) : ℕ → ℤ := fun i => incr (busemannFn ω) (-(i : ℤ))

/-- the right data `(D_{i+1})_{i ≥ 0}` -/
def rightData (ω : ℕ → Step) : ℕ → ℤ := fun i => incr (busemannFn ω) ((i : ℤ) + 1)

theorem measurable_leftData : Measurable leftData :=
  measurable_pi_iff.2 fun _ => measurable_incr_busemannFn _

theorem measurable_rightData : Measurable rightData :=
  measurable_pi_iff.2 fun _ => measurable_incr_busemannFn _

theorem indepFun_leftData_rightData (hI : IncrEqStageInc) (hC : StageCondIndep) :
    IndepFun leftData rightData walkLaw := by
  have h := (cutIndep_zero_of_stageCondIndep hI hC).comp
    (φ := fun (v : {j : ℤ // j ≤ 0} → ℤ) (i : ℕ) => v ⟨-(i : ℤ), by omega⟩)
    (ψ := fun (v : {j : ℤ // 0 + 1 ≤ j} → ℤ) (i : ℕ) => v ⟨(i : ℤ) + 1, by omega⟩)
    (measurable_pi_iff.2 fun i => measurable_pi_apply _)
    (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  exact h

local instance : MeasurableSingletonClass (List Step) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- the cut at `k = η`, for `k ≥ 1`: shift at `η_k` -/
theorem cutIndep_pos (hI : IncrEqStageInc) (hC : StageCondIndep) (k : ℕ) (hk : 1 ≤ k) :
    IndepFun (leftIncr (k : ℤ)) (rightIncr (k : ℤ)) walkLaw := by
  obtain ⟨Ψ, hΨm, hΨ⟩ := busemannFn_prefix_right k hk
  have hfin := ae_stopR_ne_top k
  have hτ := isCoordStoppingTime_hitTimeR k
  refine indepFun_of_stopped_decomposition hτ hfin measurable_leftData measurable_rightData
    (indepFun_leftData_rightData hI hC)
    (Φ := fun p : List Step × (ℕ → ℤ) => fun j : {j : ℤ // j ≤ (k : ℤ)} => Ψ p.1 p.2 j.1)
    (Γ := fun s : ℕ → ℤ => fun j : {j : ℤ // (k : ℤ) + 1 ≤ j} => s (j.1 - k - 1).toNat) ?_ ?_ ?_ ?_
  · refine measurable_pi_iff.2 fun j => ?_
    exact measurable_from_prod_countable_right fun w => hΨm w j.1
  · exact measurable_pi_iff.2 fun j => measurable_pi_apply _
  · filter_upwards [hΨ, hfin] with ω h hf
    funext j
    cases hh : hitTimeR ω k with
    | none => simp [hh] at hf
    | some n =>
      have := h n hh j.1 j.2
      simp only [leftIncr, stoppedPrefix, stoppedShift, hh, Option.map_some, Option.getD_some,
        ENat.toNat_natCast]
      exact this
  · filter_upwards [busemannFn_shift_right k hk, hfin] with ω h hf
    funext j
    cases hh : hitTimeR ω k with
    | none => simp [hh] at hf
    | some n =>
      obtain ⟨j, hj⟩ := j
      have := h n hh (j - k).toNat (by omega)
      have e1 : (k : ℤ) + (((j - k).toNat : ℕ) : ℤ) = j := by omega
      have e2 : (((j - k - 1).toNat : ℕ) : ℤ) + 1 = (((j - k).toNat : ℕ) : ℤ) := by omega
      rw [e1] at this
      simp only [rightIncr, rightData, stoppedShift, hh, Option.map_some, Option.getD_some,
        ENat.toNat_natCast, this, e2]

/-- the cut at `-k`: shift at `τ_k` -/
theorem cutIndep_neg (hI : IncrEqStageInc) (hC : StageCondIndep) (k : ℕ) :
    IndepFun (leftIncr (-(k : ℤ))) (rightIncr (-(k : ℤ))) walkLaw := by
  obtain ⟨Ψ, hΨm, hΨ⟩ := busemannFn_prefix_left k
  have hfin := ae_stopL_ne_top k
  have hτ := isCoordStoppingTime_hitTimeL k
  have hmain : IndepFun (rightIncr (-(k : ℤ))) (leftIncr (-(k : ℤ))) walkLaw := by
    refine indepFun_of_stopped_decomposition hτ hfin measurable_rightData measurable_leftData
      (indepFun_leftData_rightData hI hC).symm
      (Φ := fun p : List Step × (ℕ → ℤ) =>
        fun j : {j : ℤ // -(k : ℤ) + 1 ≤ j} => Ψ p.1 p.2 j.1)
      (Γ := fun s : ℕ → ℤ => fun j : {j : ℤ // j ≤ -(k : ℤ)} => s (-(k : ℤ) - j.1).toNat)
      ?_ ?_ ?_ ?_
    · refine measurable_pi_iff.2 fun j => ?_
      exact measurable_from_prod_countable_right fun w => hΨm w j.1
    · exact measurable_pi_iff.2 fun j => measurable_pi_apply _
    · filter_upwards [hΨ, hfin] with ω h hf
      funext j
      cases hh : hitTimeL ω k with
      | none => simp [hh] at hf
      | some n =>
        have := h n hh j.1 (by have := j.2; omega)
        simp only [rightIncr, stoppedPrefix, stoppedShift, hh, Option.map_some, Option.getD_some,
          ENat.toNat_natCast]
        exact this
    · filter_upwards [busemannFn_shift_left k, hfin] with ω h hf
      funext j
      cases hh : hitTimeL ω k with
      | none => simp [hh] at hf
      | some n =>
        obtain ⟨j, hj⟩ := j
        have := h n hh (-(k : ℤ) - j).toNat
        have e1 : -(k : ℤ) - (((-(k : ℤ) - j).toNat : ℕ) : ℤ) = j := by omega
        rw [e1] at this
        simp only [leftIncr, leftData, stoppedShift, hh, Option.map_some, Option.getD_some,
          ENat.toNat_natCast, this]
  exact hmain.symm

/-- **All integer cuts**, conditional on the two stage hypotheses. -/
theorem cutIndep_busemannFn_of_stageCondIndep (hI : IncrEqStageInc) (hC : StageCondIndep)
    (k : ℤ) : IndepFun (leftIncr k) (rightIncr k) walkLaw := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
    exact cutIndep_neg hI hC m
  · subst hk
    exact cutIndep_zero_of_stageCondIndep hI hC
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
    exact cutIndep_pos hI hC m (by omega)

/-- **Theorem 1.7 (1)**, conditional on `StageCondIndep` (the hypothesis `IncrEqStageInc` is proved,
`incrEqStageInc`): the increments `X(k) - X(k-1)`, `k ∈ ℤ`, of an a.s. Busemann function are mutually
independent. -/
theorem thm_1_7_1_of_stageCondIndep (hC : StageCondIndep) (X : (ℕ → Step) → ℤ → ℤ)
    (_hX : Measurable X) (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    iIndepFun (fun (k : ℤ) (ω : ℕ → Step) => X ω k - X ω (k - 1)) walkLaw := by
  have hcut := fun k => cutIndep_busemannFn_of_stageCondIndep incrEqStageInc hC k
  have hind : iIndepFun (fun (k : ℤ) (ω : ℕ → Step) => incr (busemannFn ω) k) walkLaw :=
    DirectedDistances.Probability.iIndepFun_of_indepFun_int_cuts (β := fun _ => ℤ) hcut
  have hXe := ae_eq_busemannFn X hB
  refine iIndepFun_congr (fun k => ?_) |>.1 hind
  filter_upwards [hXe] with ω h
  simp [incr, h]

end DirectedUST.Internal
