module

public import DirectedUST.Internal.Section4.CondExpAlg
public import DirectedUST.Internal.Section4.Tail
public import DirectedUST.Internal.Section4.TailAnti

/-!
# Conditional law of the stage prefix given `F_m` (packet S4F, (4.17))
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk
open scoped ENNReal

namespace DirectedUST.Internal

/-- `Θ_S(ℓ, r, d)`: the Boltzmann `(ℓ, r)` probability of `S` given `SDP = d`. -/
def stageTheta (S : Set (List Step)) (ℓ r d : ℕ) : ℝ :=
  ((boltzmannLaw ℓ r)[|{v | fdist v = d}] S).toReal

/-- the conditional-law function of a stage prefix -/
def stageGamma (S : Set (List Step)) (w : List Step) : ℝ≥0∞ :=
  (boltzmannLaw (ellW w) (rrW w))[|{v | fdist v = fdist w}] S

theorem stageGamma_lintegral_eq (m : ℕ) (S : Set (List Step)) {B : Set ((ℕ → Step) × (ℤ × ℤ) × ℕ)}
    (hB : MeasurableSet B) :
    ∫⁻ ω in stageData m ⁻¹' B, stageGamma S (stagePref (m + 1) ω) ∂walkLaw =
      ∫⁻ ω in stageData m ⁻¹' B, S.indicator (fun _ => (1 : ℝ≥0∞)) (stagePref (m + 1) ω) ∂walkLaw := by
  classical
  rw [lintegral_stagePref m hB, lintegral_stagePref m hB]
  refine tsum_congr fun κ => ?_
  congr 1
  obtain ⟨ℓ, r, d⟩ := κ
  simp only
  have h1 : ∀ w, (if fdist w = d then stageGamma S w * boltzWeight ℓ r w else 0) =
      (if fdist w = d then ((boltzmannLaw ℓ r)[|{v | fdist v = d}] S) * boltzWeight ℓ r w else 0) := by
    intro w
    by_cases hf : fdist w = d
    · rw [if_pos hf, if_pos hf]
      by_cases hb : boltzWeight ℓ r w = 0
      · simp [hb]
      · have := stageKappa_eq_of_boltzWeight_ne_zero hb
        simp only [stageKappa, Prod.mk.injEq] at this
        simp only [stageGamma, this.1, this.2.1, hf]
    · simp [hf]
  simp_rw [h1]
  have h2 : ∀ w, (if fdist w = d then ((boltzmannLaw ℓ r)[|{v | fdist v = d}] S) * boltzWeight ℓ r w
      else 0) = ((boltzmannLaw ℓ r)[|{v | fdist v = d}] S) *
        ({v | fdist v = d}).indicator (boltzWeight ℓ r) w := by
    intro w; by_cases hf : fdist w = d <;> simp [hf, Set.indicator]
  simp_rw [h2]
  rw [ENNReal.tsum_mul_left]
  have h3 : ∀ w, (if fdist w = d then S.indicator (fun _ => (1 : ℝ≥0∞)) w * boltzWeight ℓ r w else 0) =
      ({v | fdist v = d} ∩ S).indicator (boltzWeight ℓ r) w := by
    intro w
    by_cases hf : fdist w = d <;> by_cases hs : w ∈ S <;> simp [hf, hs, Set.indicator]
  simp_rw [h3]
  exact cond_boltz_mul ℓ r _ S


theorem measurable_stageGamma (S : Set (List Step)) : Measurable (stageGamma S) :=
  Measurable.of_discrete

theorem lintegral_stageGamma_ne_top (m : ℕ) (S : Set (List Step)) :
    ∫⁻ ω, stageGamma S (stagePref (m + 1) ω) ∂walkLaw ≠ ⊤ := by
  have h := stageGamma_lintegral_eq m S (B := Set.univ) MeasurableSet.univ
  simp only [Set.preimage_univ, Measure.restrict_univ] at h
  rw [h]
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  calc ∫⁻ ω, S.indicator (fun _ => (1 : ℝ≥0∞)) (stagePref (m + 1) ω) ∂walkLaw
      ≤ ∫⁻ _ω, 1 ∂walkLaw := lintegral_mono fun ω => Set.indicator_le_self' (fun _ _ => zero_le_one) _
    _ = 1 := by simp

/-- **Conditional law of the stage prefix (4.17)**: the conditional probability that the stage
prefix lies in `S` given `F_m = σ(shift, Z(T), SDP)` is the Boltzmann `(ℓ_m, r_m)` probability of
`S` conditioned on `SDP = s_m`. -/
theorem condExp_stagePref_indicator (m : ℕ) (S : Set (List Step)) :
    walkLaw[(fun ω => S.indicator (fun _ => (1 : ℝ)) (stagePref (m + 1) ω)) | Fsig m] =ᵐ[walkLaw]
      fun ω => stageTheta S (ellStage m ω) (rStage m ω) (stageDist (m + 1) ω) := by
  classical
  set c₁ : List Step → ℝ≥0∞ := S.indicator (fun _ => (1 : ℝ≥0∞)) with hc₁
  have hmeasSP : Measurable (stagePref (m + 1)) := measurable_stagePref _
  have hgm : ∀ ω, stageTheta S (ellStage m ω) (rStage m ω) (stageDist (m + 1) ω) =
      (stageGamma S (stagePref (m + 1) ω)).toReal := fun ω => rfl
  have hf : ∀ ω, S.indicator (fun _ => (1 : ℝ)) (stagePref (m + 1) ω) =
      (c₁ (stagePref (m + 1) ω)).toReal := by
    intro ω; by_cases h : stagePref (m + 1) ω ∈ S <;> simp [hc₁, h, Set.indicator]
  simp_rw [hgm, hf]
  have hΓmeas : Measurable fun ω => stageGamma S (stagePref (m + 1) ω) :=
    (measurable_stageGamma S).comp hmeasSP
  have hc₁meas : Measurable fun ω => c₁ (stagePref (m + 1) ω) :=
    (Measurable.of_discrete (f := c₁)).comp hmeasSP
  have hΓint : Integrable (fun ω => (stageGamma S (stagePref (m + 1) ω)).toReal) walkLaw :=
    integrable_toReal_of_lintegral_ne_top hΓmeas.aemeasurable (lintegral_stageGamma_ne_top m S)
  have hΓlt : ∀ᵐ ω ∂walkLaw, stageGamma S (stagePref (m + 1) ω) < ⊤ :=
    ae_lt_top hΓmeas (lintegral_stageGamma_ne_top m S)
  have hc₁le : ∀ ω, c₁ (stagePref (m + 1) ω) ≤ 1 := fun ω =>
    Set.indicator_le_self' (fun _ _ => zero_le_one) _
  have hc₁int : Integrable (fun ω => (c₁ (stagePref (m + 1) ω)).toReal) walkLaw :=
    integrable_toReal_of_lintegral_ne_top hc₁meas.aemeasurable (by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc ∫⁻ ω, c₁ (stagePref (m + 1) ω) ∂walkLaw ≤ ∫⁻ _ω, 1 ∂walkLaw :=
            lintegral_mono hc₁le
        _ = 1 := by simp)
  -- measurability of `g` with respect to `Fsig m`
  have hĝ : Measurable fun x : (ℕ → Step) × (ℤ × ℤ) × ℕ =>
      stageTheta S (-(x.2.1.1)).toNat (-(x.2.1.2)).toNat x.2.2 :=
    (measurable_of_countable (fun y : (ℤ × ℤ) × ℕ =>
      stageTheta S (-(y.1.1)).toNat (-(y.1.2)).toNat y.2)).comp measurable_snd
  have hcm : Measurable[Fsig m] (stageData m) := comap_measurable (stageData m)
  have hgmeas1 : Measurable[Fsig m]
      fun ω => stageTheta S (ellStage m ω) (rStage m ω) (stageDist (m + 1) ω) := by
    have h := @Measurable.comp _ _ _ (Fsig m) _ _ _ _ hĝ hcm
    exact h
  have hgmeas : Measurable[Fsig m]
      fun ω => (stageGamma S (stagePref (m + 1) ω)).toReal := by
    have : (fun ω => (stageGamma S (stagePref (m + 1) ω)).toReal) =
        fun ω => stageTheta S (ellStage m ω) (rStage m ω) (stageDist (m + 1) ω) := funext fun ω => (hgm ω).symm
    rw [this]; exact hgmeas1
  refine (ae_eq_condExp_of_forall_setIntegral_eq (Fsig_le m) hc₁int ?_ ?_
    hgmeas.stronglyMeasurable.aestronglyMeasurable).symm
  · intro G _ _
    exact hΓint.integrableOn
  · intro G hG _
    obtain ⟨B, hB, rfl⟩ := hG
    rw [integral_toReal hΓmeas.aemeasurable.restrict (ae_restrict_of_ae hΓlt),
      integral_toReal hc₁meas.aemeasurable.restrict (ae_of_all _ fun ω =>
        lt_of_le_of_lt (hc₁le ω) ENNReal.one_lt_top)]
    exact congrArg ENNReal.toReal (stageGamma_lintegral_eq m S hB)

end DirectedUST.Internal
