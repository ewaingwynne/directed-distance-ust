module

public import DirectedUST.Internal.Thm18.Assembly
public import DirectedUST.Frozen.Anchors.Thm_1_7_2
public import DirectedUST.Frozen.Anchors.Thm_1_7_3
public import DirectedUST.Frozen.Anchors.Thm_1_7_4
public import DirectedUST.Frozen.Probability.IsStrictStableUpwardLevyLaw
public import DirectedUST.Frozen.Probability.ScalingPath
public import DirectedUST.Frozen.Probability.InstIsProbabilityMeasureWalkLaw
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.TwoSided

/-!
# Theorem 1.6 from Theorems 1.7 and 1.8 (packet F8)

`thm_1_6_of_CI` is the frozen `thm_1_6` statement, verbatim, with the extra hypothesis `Lemma219CI`.
The proof is `heavyTail_twoSided_fclt_scalingPath_of_increments` fed with `thm_1_7_1_of_CI`, the sealed
`thm_1_7_2`, `thm_1_7_3`, `thm_1_7_4`, and `thm_1_8_of_CI`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Asymptotics DirectedUST
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

/-- Theorem 1.6 (frozen statement `thm_1_6`), conditional on `Lemma219CI`. -/
theorem thm_1_6_of_CI (CI : Lemma219CI) (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    ∃ μ : ProbabilityMeasure DirectedDistances.Probability.CadlagLocalZero,
      IsStrictStableUpwardLevyLaw (3 / 2) (μ : Measure DirectedDistances.Probability.CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : ℕ → Step) => scalingPath (X ω) k) atTop
        DirectedDistances.Probability.wholeLineGlueZero (fun _ => walkLaw)
        ((μ : Measure DirectedDistances.Probability.CadlagLocalZero).prod
          (μ : Measure DirectedDistances.Probability.CadlagLocalZero)) := by
  obtain ⟨⟨hi1, hm1⟩, ⟨hi0, hm0⟩, c, hc, ht1, ht0⟩ := thm_1_8_of_CI CI X hX hB
  obtain ⟨h12, h02⟩ := DirectedUST.thm_1_7_2 X hX hB
  obtain ⟨c₁, hc₁, hlow⟩ := DirectedUST.thm_1_7_3 X hX hB
  have hup : ∀ᵐ ω ∂walkLaw, ((X ω 0 - X ω (-1) : ℤ) : ℝ) ≤ 1 := by
    filter_upwards [DirectedUST.thm_1_7_4 X hX hB] with ω h
    have := h 0 le_rfl
    have h' : X ω 0 - X ω (0 - 1) ≤ 1 := this
    simpa using (by exact_mod_cast h' : ((X ω 0 - X ω (0 - 1) : ℤ) : ℝ) ≤ 1)
  have hX0 : ∀ᵐ ω ∂walkLaw, X ω 0 = 0 := by
    filter_upwards [hB] with ω h using h.1
  have e1 : ∀ ω : ℕ → Step, X ω (1 - 1) = X ω 0 := fun ω => by simp
  have e0 : ∀ ω : ℕ → Step, X ω (0 - 1) = X ω (-1) := fun ω => by simp
  have hmeas : ∀ k : ℤ, Measurable (fun ω : ℕ → Step => ((X ω k - X ω (k - 1) : ℤ) : ℝ)) := fun k => by
    have hk : Measurable fun ω : ℕ → Step => X ω k := (measurable_pi_apply k).comp hX
    have hk1 : Measurable fun ω : ℕ → Step => X ω (k - 1) := (measurable_pi_apply (k - 1)).comp hX
    exact measurable_from_top.comp (hk.sub hk1)
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_from_top
  refine DirectedUST.Infrastructure.HeavyTail.heavyTail_twoSided_fclt_scalingPath_of_increments
    walkLaw (fun k ω => ((X ω k - X ω (k - 1) : ℤ) : ℝ)) X (fun k ω => rfl) hX0 hmeas
    ((thm_1_7_1_of_CI CI X hX hB).comp (fun _ (z : ℤ) => (z : ℝ)) (fun _ => hcast))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ c hc ?_ ?_
  · intro k hk
    have h : (fun ω : ℕ → Step => ((X ω 1 - X ω (1 - 1) : ℤ) : ℝ)) = fun ω => ((X ω 1 - X ω 0 : ℤ) : ℝ) := by
      funext ω; rw [e1]
    show IdentDistrib _ (fun ω : ℕ → Step => ((X ω 1 - X ω (1 - 1) : ℤ) : ℝ)) _ _
    rw [h]; exact (h12 k hk).comp hcast
  · intro k hk
    have h : (fun ω : ℕ → Step => ((X ω 0 - X ω (0 - 1) : ℤ) : ℝ)) = fun ω => ((X ω 0 - X ω (-1) : ℤ) : ℝ) := by
      funext ω; rw [e0]
    show IdentDistrib _ (fun ω : ℕ → Step => ((X ω 0 - X ω (0 - 1) : ℤ) : ℝ)) _ _
    rw [h]; exact (h02 k hk).comp hcast
  · simpa [e1] using hi1
  · simpa [e1] using hm1
  · simpa [e0] using hi0
  · simpa [e0] using hm0
  · refine ⟨c₁, hc₁, fun x hx => ?_⟩
    simpa [e1] using hlow x hx
  · simpa [e0] using hup
  · simpa [e1] using ht1
  · simpa [e0] using ht0

end DirectedUST.Internal
