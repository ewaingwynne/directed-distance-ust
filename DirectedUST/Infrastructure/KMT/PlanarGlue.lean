module

public import DirectedUST.Infrastructure.KMT.OneDimKernel
import Mathlib.Probability.Independence.Integration

/-!
# Planar KMT couplings, part 2: gluing kernel draws over a common base

* `map_compProd_proj`: projecting the kernel part of `μ ⊗ₘ η` along a map `π` with `(η a).map π = η' a`.
* `snd_compProd_apply`, `snd_compProd_prod_of_indep`: if two skeleton maps `s₁, s₂` are independent under
  `μ`, the two kernel draws `κ (s₁ a)`, `κ' (s₂ a)` glued with `×ₖ` have the product of the marginal laws.
* `kernel_pkg`: `kmt_1d_kernel_comap` for every `n` (for `n = 0` with a dummy kernel), packaging the law
  and the exponential-moment bound (`n ≥ 1`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

section Generic
variable {A E F : Type*} [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace F]

theorem map_compProd_proj (μ : Measure A) [SFinite μ] (η : Kernel A E) [IsSFiniteKernel η]
    (η' : Kernel A F) [IsSFiniteKernel η'] {π : E → F} (hπ : Measurable π)
    (h : ∀ a, (η a).map π = η' a) :
    (μ ⊗ₘ η).map (Prod.map id π) = μ ⊗ₘ η' := by
  ext s hs
  have hm : Measurable (Prod.map (id : A → A) π) := measurable_id.prodMap hπ
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs]
  refine lintegral_congr fun a => ?_
  have : Prod.mk a ⁻¹' (Prod.map (id : A → A) π ⁻¹' s) = π ⁻¹' (Prod.mk a ⁻¹' s) := rfl
  rw [this, ← Measure.map_apply hπ (measurable_prodMk_left hs), h]

theorem snd_compProd_apply {D : Type*} [MeasurableSpace D] (μ : Measure A) [SFinite μ]
    (η : Kernel A D) [IsSFiniteKernel η] {s : Set D} (hs : MeasurableSet s) :
    (μ ⊗ₘ η).snd s = ∫⁻ a, η a s ∂μ := by
  rw [Measure.snd_apply hs]
  have : (Prod.snd ⁻¹' s : Set (A × D)) = Set.univ ×ˢ s := by ext; simp
  rw [this, Measure.compProd_apply_prod MeasurableSet.univ hs, Measure.restrict_univ]

theorem snd_compProd_prod_of_indep {Y D D' : Type*} [MeasurableSpace Y] [MeasurableSpace D]
    [MeasurableSpace D'] (μ : Measure A) [IsProbabilityMeasure μ] (κ : Kernel Y D) [IsMarkovKernel κ]
    (κ' : Kernel Y D') [IsMarkovKernel κ']
    {s₁ s₂ : A → Y} (h1 : Measurable s₁) (h2 : Measurable s₂) (hind : IndepFun s₁ s₂ μ) :
    (μ ⊗ₘ ((κ.comap s₁ h1) ×ₖ (κ'.comap s₂ h2))).snd =
      (μ ⊗ₘ κ.comap s₁ h1).snd.prod (μ ⊗ₘ κ'.comap s₂ h2).snd := by
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [snd_compProd_apply μ _ hs, snd_compProd_apply μ _ ht, snd_compProd_apply μ _ (hs.prod ht)]
  simp only [Kernel.prod_apply, Measure.prod_prod, Kernel.comap_apply]
  have hf : Measurable fun y => κ y s := κ.measurable_coe hs
  have hg : Measurable fun y => κ' y t := κ'.measurable_coe ht
  have := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (μ := μ)
    (hf.comp h1) (hg.comp h2) (hind.comp hf hg)
  exact this

end Generic

theorem kernel_pkg : ∃ b₀ b₁ K : ℝ, 0 < b₀ ∧ 0 ≤ b₁ ∧ 0 < K ∧ ∀ n : ℕ,
    ∃ κ : Kernel (Fin (n + 1) → ℝ) (Fin n → Bool), IsMarkovKernel κ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
        IsBrownianReal B μ → ∀ hm : ∀ t, Measurable (B t),
        (μ ⊗ₘ κ.comap (bmSkeleton n B) (measurable_bmSkeleton n hm)).snd =
          Measure.pi (fun _ : Fin n => uniformBool) ∧
        (1 ≤ n → ∫⁻ q, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
            |(walkSum q.2 j : ℝ) - B ((j : ℕ) : ℝ≥0) q.1|))
            ∂(μ ⊗ₘ κ.comap (bmSkeleton n B) (measurable_bmSkeleton n hm)) ≤
          ENNReal.ofReal (K * (n : ℝ) ^ b₁)) := by
  obtain ⟨b₀, b₁, K, hb₀, hb₁, hK, h⟩ := kmt_1d_kernel_comap.{0}
  refine ⟨b₀, b₁, K, hb₀, hb₁, hK, fun n => ?_⟩
  by_cases hn : 1 ≤ n
  · obtain ⟨κ, hκ, hκB⟩ := h n hn
    exact ⟨κ, hκ, fun {Ω} _ μ B hB hm => ⟨(hκB μ B hB hm).1, fun _ => (hκB μ B hB hm).2⟩⟩
  · refine ⟨Kernel.const _ (Measure.pi fun _ : Fin n => uniformBool), inferInstance,
      fun {Ω} _ μ B hB hm => ⟨?_, fun h1 => absurd h1 hn⟩⟩
    have hP : IsProbabilityMeasure μ := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
    have : (Kernel.const (Fin (n + 1) → ℝ) (Measure.pi fun _ : Fin n => uniformBool)).comap
        (bmSkeleton n B) (measurable_bmSkeleton n hm) =
        Kernel.const Ω (Measure.pi fun _ : Fin n => uniformBool) := by
      ext; simp
    rw [this, Measure.compProd_const]
    simp

end

end DirectedUST.Infrastructure.KMT
