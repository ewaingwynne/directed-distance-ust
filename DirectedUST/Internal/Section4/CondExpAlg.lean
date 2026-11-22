module

public import DirectedUST.Internal.Section4.Cylinders
public import DirectedUST.Frozen.Anchors.Lemma_2_18

/-!
# Boltzmann masses, stage classes and the lintegral formula (packet S4F)
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk
open scoped ENNReal

namespace DirectedUST.Internal

/-- the total (unnormalised) Boltzmann weight of a set of walks -/
def boltzMass (ℓ r : ℕ) (X : Set (List Step)) : ℝ≥0∞ := ∑' w, X.indicator (boltzWeight ℓ r) w

theorem boltzmannLaw_apply (ℓ r : ℕ) (X : Set (List Step)) :
    boltzmannLaw ℓ r X = (boltzC ℓ r)⁻¹ * boltzMass ℓ r X := by
  unfold boltzmannLaw boltzMass
  rw [Measure.smul_apply, Measure.sum_apply _ (measurableSet_listStep X)]
  simp only [smul_eq_mul, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_listStep X)]
  congr 1
  refine tsum_congr fun w => ?_
  by_cases h : w ∈ X <;> simp [Set.indicator, h]

theorem boltzMass_le_boltzC (ℓ r : ℕ) (X : Set (List Step)) : boltzMass ℓ r X ≤ boltzC ℓ r :=
  tsum_le_tsum fun w => Set.indicator_le_self X _ w

theorem boltzMass_mono (ℓ r : ℕ) {X Y : Set (List Step)} (h : X ⊆ Y) :
    boltzMass ℓ r X ≤ boltzMass ℓ r Y :=
  tsum_le_tsum fun w => Set.indicator_le_indicator_of_subset h (fun _ => bot_le) w

theorem boltzC_pos_lt (ℓ r : ℕ) : 0 < boltzC ℓ r ∧ boltzC ℓ r < ⊤ := (lemma_2_18).1 ℓ r

/-- conditioning the Boltzmann law on `D` and multiplying back the mass of `D` -/
theorem cond_boltz_mul (ℓ r : ℕ) (D S : Set (List Step)) :
    (boltzmannLaw ℓ r)[|D] S * boltzMass ℓ r D = boltzMass ℓ r (D ∩ S) := by
  obtain ⟨hC0, hCt⟩ := boltzC_pos_lt ℓ r
  have hD : boltzMass ℓ r D ≠ ⊤ := ne_top_of_le_ne_top hCt.ne (boltzMass_le_boltzC ℓ r D)
  rw [cond_apply (measurableSet_listStep D), boltzmannLaw_apply, boltzmannLaw_apply]
  by_cases h0 : boltzMass ℓ r D = 0
  · have : boltzMass ℓ r (D ∩ S) = 0 :=
      le_antisymm (h0 ▸ boltzMass_mono ℓ r Set.inter_subset_left) bot_le
    rw [h0, this, mul_zero]
  · have hc0 : (boltzC ℓ r)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hCt.ne
    have hct : (boltzC ℓ r)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hC0.ne'
    rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), inv_inv]
    calc boltzC ℓ r * (boltzMass ℓ r D)⁻¹ * ((boltzC ℓ r)⁻¹ * boltzMass ℓ r (D ∩ S)) * boltzMass ℓ r D
        = (boltzC ℓ r * (boltzC ℓ r)⁻¹) * ((boltzMass ℓ r D)⁻¹ * boltzMass ℓ r D) *
            boltzMass ℓ r (D ∩ S) := by ring
      _ = boltzMass ℓ r (D ∩ S) := by
        rw [ENNReal.mul_inv_cancel hC0.ne' hCt.ne, ENNReal.inv_mul_cancel h0 hD]; simp


/-! ### Grouping the stage prefixes by `(ℓ, r, SDP)` -/

/-- the class `(ℓ, r, SDP)` of a stage prefix -/
def stageKappa (w : List Step) : ℕ × ℕ × ℕ := (ellW w, rrW w, fdist w)

theorem ellW_eq_of_isA {ℓ r : ℕ} {w : List Step} (h : IsA ℓ r w) : ellW w = ℓ ∧ rrW w = r := by
  have : endPos w = (-(ℓ : ℤ), -(r : ℤ)) := h.1
  simp [ellW, rrW, this]

theorem isA_of_boltzWeight_ne_zero {ℓ r : ℕ} {w : List Step} (h : boltzWeight ℓ r w ≠ 0) :
    IsA ℓ r w := by
  unfold boltzWeight at h
  by_contra hA
  exact h (if_neg hA)

theorem stageKappa_eq_of_boltzWeight_ne_zero {ℓ r : ℕ} {w : List Step}
    (h : boltzWeight ℓ r w ≠ 0) : stageKappa w = (ℓ, r, fdist w) := by
  obtain ⟨h1, h2⟩ := ellW_eq_of_isA (isA_of_boltzWeight_ne_zero h)
  simp [stageKappa, h1, h2]

/-- the `ν`-mass attached to the class `(ℓ, r, d)` and the stage-data event `B` -/
def stageA (m : ℕ) (B : Set ((ℕ → Step) × (ℤ × ℤ) × ℕ)) (κ : ℕ × ℕ × ℕ) : ℝ≥0∞ :=
  if κ.1 < m + 1 then
    walkLaw ({q | (q, (-(κ.1 : ℤ), -(κ.2.1 : ℤ)), κ.2.2) ∈ B} ∩ Hset κ.1 (m + 1))
  else 0

theorem walkLaw_stagePref_inter_eq (m : ℕ) {B : Set ((ℕ → Step) × (ℤ × ℤ) × ℕ)}
    (hB : MeasurableSet B) (w : List Step) :
    walkLaw ({ω | stagePref (m + 1) ω = w} ∩ stageData m ⁻¹' B) =
      stageA m B (stageKappa w) * boltzWeight (ellW w) (rrW w) w := by
  rw [walkLaw_stagePref_inter m hB w]
  by_cases hA : IsA (ellW w) (rrW w) w
  · have hbw : boltzWeight (ellW w) (rrW w) w = (4⁻¹ : ℝ≥0∞) ^ w.length := if_pos hA
    have hpos : endPos w = (-(ellW w : ℤ), -(rrW w : ℤ)) := hA.1
    by_cases hl : ellW w < m + 1
    · rw [if_pos ⟨hA, hl⟩, hbw]
      simp only [stageA, stageKappa, hpos]
      simp [hl, mul_comm]
    · rw [if_neg (fun h => hl h.2)]
      simp [stageA, stageKappa, hl]
  · have : boltzWeight (ellW w) (rrW w) w = 0 := if_neg hA
    rw [if_neg (fun h => hA h.1), this, mul_zero]

theorem tsum_fiber (A : ℕ × ℕ × ℕ → ℝ≥0∞) (c : List Step → ℝ≥0∞) :
    ∑' w, c w * (A (stageKappa w) * boltzWeight (ellW w) (rrW w) w) =
      ∑' κ : ℕ × ℕ × ℕ, A κ * ∑' w, (if fdist w = κ.2.2 then c w * boltzWeight κ.1 κ.2.1 w else 0) := by
  classical
  have h1 : ∀ w, c w * (A (stageKappa w) * boltzWeight (ellW w) (rrW w) w) =
      ∑' κ : ℕ × ℕ × ℕ, (if stageKappa w = κ then c w * (A κ * boltzWeight κ.1 κ.2.1 w) else 0) := by
    intro w
    rw [tsum_eq_single (stageKappa w)]
    · simp [stageKappa]
    · intro κ hκ; exact if_neg (Ne.symm hκ)
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun κ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  by_cases hκ : stageKappa w = κ
  · have hf : fdist w = κ.2.2 := by rw [← hκ]; rfl
    have h1 : ellW w = κ.1 := by rw [← hκ]; rfl
    have h2 : rrW w = κ.2.1 := by rw [← hκ]; rfl
    rw [if_pos hκ, if_pos hf]
    ring
  · rw [if_neg hκ]
    by_cases hf : fdist w = κ.2.2
    · rw [if_pos hf]
      by_cases hb : boltzWeight κ.1 κ.2.1 w = 0
      · simp [hb]
      · exact absurd ((stageKappa_eq_of_boltzWeight_ne_zero hb).trans (by rw [hf])) hκ
    · rw [if_neg hf]; simp

/-- Lintegral over a stage-data event of a function of the stage prefix. -/
theorem lintegral_stagePref (m : ℕ) {B : Set ((ℕ → Step) × (ℤ × ℤ) × ℕ)} (hB : MeasurableSet B)
    (c : List Step → ℝ≥0∞) :
    ∫⁻ ω in stageData m ⁻¹' B, c (stagePref (m + 1) ω) ∂walkLaw =
      ∑' κ : ℕ × ℕ × ℕ, stageA m B κ *
        ∑' w, (if fdist w = κ.2.2 then c w * boltzWeight κ.1 κ.2.1 w else 0) := by
  classical
  have h1 : ∀ ω, c (stagePref (m + 1) ω) =
      ∑' w, ({ω | stagePref (m + 1) ω = w}).indicator (fun _ => c w) ω := by
    intro ω
    rw [tsum_eq_single (stagePref (m + 1) ω)]
    · simp
    · intro w hw; simp [Ne.symm hw]
  simp_rw [h1]
  rw [lintegral_tsum fun w => (measurable_const.indicator (measurableSet_stagePref_eq _ w)).aemeasurable]
  have h2 : ∀ w, ∫⁻ ω in stageData m ⁻¹' B,
      ({ω | stagePref (m + 1) ω = w}).indicator (fun _ => c w) ω ∂walkLaw =
      c w * (stageA m B (stageKappa w) * boltzWeight (ellW w) (rrW w) w) := by
    intro w
    rw [lintegral_indicator_const (measurableSet_stagePref_eq _ w),
      Measure.restrict_apply (measurableSet_stagePref_eq _ w), walkLaw_stagePref_inter_eq m hB w]
  simp_rw [h2]
  exact tsum_fiber (stageA m B) c

end DirectedUST.Internal
