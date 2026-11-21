module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# A gluing lemma for couplings over a discrete middle coordinate

Source-independent (KMT-design, risk 2).  Chatterjee, arXiv:0711.0501v3, §4, the density
`γ(s,z,𝐬,𝐳,𝐬',𝐳') = ψ(s,z) ρ_s(𝐬,𝐳) ρ'_{s}(𝐬',𝐳')`.

Given a probability measure `ψ` on `S × Z` (`S` countable and discrete) and, for each `s : S`,
probability measures `κ s` on `A × B` and `κ' s` on `A' × B'`, the glued measure
`glueMeasure ψ κ κ' = ψ ⊗ₘ (fun (s,z) => κ s ⊗ κ' s)` is a probability measure on
`(S × Z) × ((A × B) × (A' × B'))` in which, conditionally on the middle coordinate `(s, z)`, the two
halves are independent with laws `κ s` and `κ' s`.

* `glueMeasure_map_fst_part`: the `(S, A, A')`-marginal is `ψ.fst` followed by the conditionally
  independent first halves.
* `glueMeasure_map_snd_part`: if the second halves of `κ s`, `κ' s` have the constant laws `ν`, `ν'`
  (for `ψ`-a.e. `s`), then `(Z, B, B')` has law `ψ.snd ⊗ ν ⊗ ν'`.
* `lintegral_glueMeasure`: iterated integral formula.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

namespace Glue

variable {S Z A B A' B' : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
  [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace A']
  [MeasurableSpace B']

/-- The kernel `(s, z) ↦ κ s ⊗ κ' s`: two independent halves, whose laws depend only on `s`. -/
noncomputable def glueKernel (κ : S → Measure (A × B)) (κ' : S → Measure (A' × B'))
    [∀ s, IsProbabilityMeasure (κ s)] [∀ s, IsProbabilityMeasure (κ' s)] :
    Kernel (S × Z) ((A × B) × (A' × B')) where
  toFun p := (κ p.1).prod (κ' p.1)
  measurable' := (measurable_of_countable (fun s => (κ s).prod (κ' s))).comp measurable_fst

instance (κ : S → Measure (A × B)) (κ' : S → Measure (A' × B'))
    [∀ s, IsProbabilityMeasure (κ s)] [∀ s, IsProbabilityMeasure (κ' s)] :
    IsMarkovKernel (glueKernel (Z := Z) κ κ') :=
  ⟨fun p => by
    show IsProbabilityMeasure ((κ p.1).prod (κ' p.1))
    infer_instance⟩

@[simp] theorem glueKernel_apply (κ : S → Measure (A × B)) (κ' : S → Measure (A' × B'))
    [∀ s, IsProbabilityMeasure (κ s)] [∀ s, IsProbabilityMeasure (κ' s)] (p : S × Z) :
    glueKernel (Z := Z) κ κ' p = (κ p.1).prod (κ' p.1) := rfl

/-- The glued measure `ψ ⊗ₘ (κ s ⊗ κ' s)` on `(S × Z) × ((A × B) × (A' × B'))`. -/
noncomputable def glueMeasure (ψ : Measure (S × Z)) (κ : S → Measure (A × B))
    (κ' : S → Measure (A' × B')) [∀ s, IsProbabilityMeasure (κ s)]
    [∀ s, IsProbabilityMeasure (κ' s)] : Measure ((S × Z) × ((A × B) × (A' × B'))) :=
  ψ ⊗ₘ glueKernel κ κ'

/-- The kernel `s ↦ (κ s).fst ⊗ (κ' s).fst`. -/
noncomputable def fstKernel (κ : S → Measure (A × B)) (κ' : S → Measure (A' × B'))
    [∀ s, IsProbabilityMeasure (κ s)] [∀ s, IsProbabilityMeasure (κ' s)] : Kernel S (A × A') :=
  Kernel.ofFunOfCountable fun s => ((κ s).map Prod.fst).prod ((κ' s).map Prod.fst)

instance (κ : S → Measure (A × B)) (κ' : S → Measure (A' × B'))
    [∀ s, IsProbabilityMeasure (κ s)] [∀ s, IsProbabilityMeasure (κ' s)] :
    IsMarkovKernel (fstKernel κ κ') :=
  ⟨fun s => by
    show IsProbabilityMeasure (((κ s).map Prod.fst).prod ((κ' s).map Prod.fst))
    infer_instance⟩

variable (ψ : Measure (S × Z)) [IsProbabilityMeasure ψ] (κ : S → Measure (A × B))
  (κ' : S → Measure (A' × B')) [∀ s, IsProbabilityMeasure (κ s)]
  [∀ s, IsProbabilityMeasure (κ' s)]

instance : IsProbabilityMeasure (glueMeasure ψ κ κ') := by
  unfold glueMeasure; infer_instance

/-- The first coordinate of the glued measure is `ψ`. -/
theorem glueMeasure_map_fst : (glueMeasure ψ κ κ').map Prod.fst = ψ := by
  unfold glueMeasure
  exact Measure.fst_compProd _ _

/-- Iterated-integral formula for the glued measure. -/
theorem lintegral_glueMeasure {f : (S × Z) × ((A × B) × (A' × B')) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(glueMeasure ψ κ κ') =
      ∫⁻ x, ∫⁻ u, ∫⁻ v, f (x, (u, v)) ∂(κ' x.1) ∂(κ x.1) ∂ψ := by
  unfold glueMeasure
  rw [Measure.lintegral_compProd hf]
  refine lintegral_congr fun x => ?_
  rw [glueKernel_apply]
  rw [lintegral_prod]
  exact (hf.comp measurable_prodMk_left).aemeasurable

/-- The `(S, A, A')` marginal of the glued measure: first `ψ.fst`, then conditionally independent
first halves. -/
theorem glueMeasure_map_fst_part :
    (glueMeasure ψ κ κ').map (fun p => (p.1.1, p.2.1.1, p.2.2.1)) =
      (ψ.map Prod.fst) ⊗ₘ fstKernel κ κ' := by
  ext T hT
  have hm : Measurable (fun p : (S × Z) × ((A × B) × (A' × B')) => (p.1.1, p.2.1.1, p.2.2.1)) := by
    fun_prop
  rw [Measure.map_apply hm hT, glueMeasure, Measure.compProd_apply (hm hT),
    Measure.compProd_apply hT, lintegral_map _ measurable_fst]
  · refine lintegral_congr fun x => ?_
    rw [glueKernel_apply]
    have h1 : (Prod.mk x ⁻¹' ((fun p : (S × Z) × ((A × B) × (A' × B')) =>
        (p.1.1, p.2.1.1, p.2.2.1)) ⁻¹' T)) =
        (Prod.map Prod.fst Prod.fst) ⁻¹' (Prod.mk x.1 ⁻¹' T) := by
      ext ⟨u, v⟩; rfl
    rw [h1, ← Measure.map_apply (by fun_prop) (measurable_prodMk_left hT),
      ← Measure.map_prod_map _ _ measurable_fst measurable_fst]
    rfl
  · exact Kernel.measurable_kernel_prodMk_left hT

/-- The `(Z, B, B')` marginal of the glued measure, when the second halves have constant laws. -/
theorem glueMeasure_map_snd_part (ν : Measure B) (ν' : Measure B') [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] (h : ∀ᵐ x ∂ψ, (κ x.1).map Prod.snd = ν ∧ (κ' x.1).map Prod.snd = ν') :
    (glueMeasure ψ κ κ').map (fun p => (p.1.2, p.2.1.2, p.2.2.2)) =
      (ψ.map Prod.snd).prod (ν.prod ν') := by
  have hm : Measurable (fun p : (S × Z) × ((A × B) × (A' × B')) => (p.1.2, p.2.1.2, p.2.2.2)) := by
    fun_prop
  have e1 : (fun p : (S × Z) × ((A × B) × (A' × B')) => (p.1.2, p.2.1.2, p.2.2.2)) =
      Prod.map Prod.snd id ∘ Prod.map id (fun y : (A × B) × (A' × B') => (y.1.2, y.2.2)) := by
    ext p <;> rfl
  rw [e1, ← Measure.map_map (by fun_prop) (by fun_prop), glueMeasure,
    ← Measure.compProd_map (by fun_prop)]
  have hk : (glueKernel (Z := Z) κ κ').map (fun y : (A × B) × (A' × B') => (y.1.2, y.2.2)) =ᵐ[ψ]
      Kernel.const (S × Z) (ν.prod ν') := by
    filter_upwards [h] with x hx
    rw [Kernel.map_apply _ (by fun_prop), glueKernel_apply, Kernel.const_apply,
      ← hx.1, ← hx.2, Measure.map_prod_map _ _ measurable_snd measurable_snd]
    rfl
  rw [Measure.compProd_congr hk, Measure.compProd_const]
  have := Measure.map_prod_map ψ (ν.prod ν') measurable_snd measurable_id
  rw [Measure.map_id] at this
  exact this.symm

end Glue

end

end DirectedUST.Infrastructure.KMT
