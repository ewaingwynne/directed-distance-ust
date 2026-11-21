module

public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.CompNotation
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Krylov-Bogolyubov for Feller Markov kernels

Source-independent infrastructure for the KMT coupling (Chatterjee's Lemma 2.1, plan item KM2b).

* `kerPow κ n`: the iterate `κ ^ n` of a kernel; `cesaro κ x₀ N`: the Cesaro average
  `(N+1)⁻¹ ∑_{n ≤ N} (κ ^ n) x₀` (the `N+1`-term form of `(1/N) ∑_{n<N}`, shifted by one).
* `IsFeller κ`: `x ↦ κ x` is continuous into `ProbabilityMeasure E` (weak topology).
* `exists_isInvariant_of_isTight_cesaro`: if the Cesaro averages from `x₀` are tight, some weak
  limit point `μ` of them satisfies `κ ∘ₘ μ = μ` (Prokhorov plus the Feller property).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

variable {E : Type*} [MeasurableSpace E]

/-- The `n`-th iterate `κ ^ n` of a kernel (`κ ^ 0 = Kernel.id`, `κ ^ (n+1) = κ ∘ₖ κ ^ n`). -/
noncomputable def kerPow (κ : Kernel E E) : ℕ → Kernel E E
  | 0 => Kernel.id
  | n + 1 => κ ∘ₖ kerPow κ n

instance (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ) : IsMarkovKernel (kerPow κ n) := by
  induction n with
  | zero => unfold kerPow; infer_instance
  | succ n ih => unfold kerPow; infer_instance

theorem kerPow_zero_apply (κ : Kernel E E) (x : E) : kerPow κ 0 x = Measure.dirac x := by
  simp [kerPow, Kernel.id_apply]

theorem kerPow_succ_apply (κ : Kernel E E) (n : ℕ) (x : E) :
    kerPow κ (n + 1) x = κ ∘ₘ kerPow κ n x := by
  simp [kerPow, Kernel.comp_apply]

/-- The Cesàro average `(N+1)⁻¹ ∑_{n ≤ N} (κ ^ n) x₀` of the laws of the chain started at `x₀`. -/
noncomputable def cesaro (κ : Kernel E E) (x₀ : E) (N : ℕ) : Measure E :=
  (((N + 1 : ℕ) : ℝ≥0∞))⁻¹ • ∑ n ∈ Finset.range (N + 1), kerPow κ n x₀

instance (κ : Kernel E E) [IsMarkovKernel κ] (x₀ : E) (N : ℕ) :
    IsProbabilityMeasure (cesaro κ x₀ N) := by
  refine ⟨?_⟩
  simp only [cesaro, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- The Cesàro averages as probability measures. -/
noncomputable def cesaroPM (κ : Kernel E E) [IsMarkovKernel κ] (x₀ : E) (N : ℕ) :
    ProbabilityMeasure E :=
  ⟨cesaro κ x₀ N, inferInstance⟩

/-- A Markov kernel as a map into probability measures. -/
noncomputable def kernelPM (κ : Kernel E E) [IsMarkovKernel κ] (x : E) : ProbabilityMeasure E :=
  ⟨κ x, inferInstance⟩

theorem lintegral_cesaro (κ : Kernel E E) (x₀ : E) (N : ℕ) (f : E → ℝ≥0∞) :
    ∫⁻ x, f x ∂cesaro κ x₀ N
      = (((N + 1 : ℕ) : ℝ≥0∞))⁻¹ * ∑ n ∈ Finset.range (N + 1), ∫⁻ x, f x ∂kerPow κ n x₀ := by
  simp only [cesaro, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]

theorem lintegral_kerPow_succ (κ : Kernel E E) (n : ℕ) (x₀ : E) {f : E → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y, f y ∂kerPow κ (n + 1) x₀ = ∫⁻ x, ∫⁻ y, f y ∂κ x ∂kerPow κ n x₀ := by
  rw [kerPow_succ_apply, Measure.lintegral_bind κ.aemeasurable hf.aemeasurable]

section Topological

variable [TopologicalSpace E] [OpensMeasurableSpace E]

omit [OpensMeasurableSpace E] in
theorem lintegral_le_nndist (μ : Measure E) [IsProbabilityMeasure μ] (g : E →ᵇ ℝ≥0) :
    ∫⁻ x, (g x : ℝ≥0∞) ∂μ ≤ nndist g 0 := by
  calc ∫⁻ x, (g x : ℝ≥0∞) ∂μ ≤ ∫⁻ _, (nndist g 0 : ℝ≥0∞) ∂μ :=
        lintegral_mono fun x =>
          ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound g x)
    _ = nndist g 0 := by simp

/-- A Markov kernel is Feller if it is continuous into `ProbabilityMeasure E` (weak topology). -/
def IsFeller (κ : Kernel E E) [IsMarkovKernel κ] : Prop :=
  Continuous (kernelPM κ)

theorem IsFeller.continuous_lintegral {κ : Kernel E E} [IsMarkovKernel κ] (hκ : IsFeller κ)
    (g : E →ᵇ ℝ≥0) : Continuous fun x => ∫⁻ y, (g y : ℝ≥0∞) ∂κ x :=
  (ProbabilityMeasure.continuous_iff_forall_continuous_lintegral.1 hκ) g

/-- The Markov operator applied to a bounded continuous function, for a Feller kernel. -/
noncomputable def fellerApply (κ : Kernel E E) [IsMarkovKernel κ] (hκ : IsFeller κ)
    (g : E →ᵇ ℝ≥0) : E →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (∫⁻ y, (g y : ℝ≥0∞) ∂κ x).toNNReal,
      ENNReal.continuousOn_toNNReal.comp_continuous (hκ.continuous_lintegral g)
        (fun x => (lt_of_le_of_lt (lintegral_le_nndist (κ x) g) ENNReal.coe_lt_top).ne)⟩
    (nndist g 0) (by
      intro x y
      have h : ∀ z, (∫⁻ y, (g y : ℝ≥0∞) ∂κ z).toNNReal ≤ nndist g 0 := fun z =>
        (ENNReal.toNNReal_mono ENNReal.coe_ne_top (lintegral_le_nndist (κ z) g)).trans_eq
          (ENNReal.toNNReal_coe _)
      have key : ∀ a b C : ℝ≥0, a ≤ C → b ≤ C → dist a b ≤ C := fun a b C ha hb => by
        rw [NNReal.dist_eq, abs_le]
        have := NNReal.coe_le_coe.2 ha
        have := NNReal.coe_le_coe.2 hb
        have := a.coe_nonneg
        have := b.coe_nonneg
        constructor <;> linarith
      exact key _ _ _ (h x) (h y))

theorem coe_fellerApply (κ : Kernel E E) [IsMarkovKernel κ] (hκ : IsFeller κ) (g : E →ᵇ ℝ≥0)
    (x : E) : (fellerApply κ hκ g x : ℝ≥0∞) = ∫⁻ y, (g y : ℝ≥0∞) ∂κ x := by
  have := lintegral_le_nndist (κ x) g
  exact ENNReal.coe_toNNReal (lt_of_le_of_lt this ENNReal.coe_lt_top).ne

theorem lintegral_fellerApply_le (κ : Kernel E E) [IsMarkovKernel κ] (hκ : IsFeller κ)
    (x₀ : E) (N : ℕ) (g : E →ᵇ ℝ≥0) :
    ∫⁻ x, (fellerApply κ hκ g x : ℝ≥0∞) ∂cesaro κ x₀ N
      ≤ ∫⁻ x, (g x : ℝ≥0∞) ∂cesaro κ x₀ N + nndist g 0 * (((N + 1 : ℕ) : ℝ≥0∞))⁻¹ ∧
    ∫⁻ x, (g x : ℝ≥0∞) ∂cesaro κ x₀ N
      ≤ ∫⁻ x, (fellerApply κ hκ g x : ℝ≥0∞) ∂cesaro κ x₀ N
        + nndist g 0 * (((N + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
  set a : ℕ → ℝ≥0∞ := fun n => ∫⁻ y, (g y : ℝ≥0∞) ∂kerPow κ n x₀ with ha
  have hP : ∀ n, ∫⁻ x, (fellerApply κ hκ g x : ℝ≥0∞) ∂kerPow κ n x₀ = a (n + 1) := fun n => by
    simp only [ha]
    rw [lintegral_kerPow_succ κ n x₀ (by fun_prop)]
    exact lintegral_congr fun x => coe_fellerApply κ hκ g x
  have hle : ∀ n, a n ≤ nndist g 0 := fun n => lintegral_le_nndist _ g
  have key : ∑ n ∈ Finset.range (N + 1), a (n + 1) + a 0
      = ∑ n ∈ Finset.range (N + 1), a n + a (N + 1) := by
    rw [← Finset.sum_range_succ' a (N + 1), Finset.sum_range_succ a (N + 1)]
  rw [lintegral_cesaro, lintegral_cesaro]
  simp only [hP]
  rw [mul_comm (nndist g 0 : ℝ≥0∞), ← mul_add, ← mul_add]
  constructor
  · gcongr
    calc ∑ n ∈ Finset.range (N + 1), a (n + 1)
        ≤ ∑ n ∈ Finset.range (N + 1), a (n + 1) + a 0 := le_self_add
      _ = _ := key
      _ ≤ _ := by gcongr; exact_mod_cast hle (N + 1)
  · gcongr
    calc ∑ n ∈ Finset.range (N + 1), a n
        ≤ ∑ n ∈ Finset.range (N + 1), a n + a (N + 1) := le_self_add
      _ = _ := key.symm
      _ ≤ _ := by gcongr; exact_mod_cast hle 0

theorem tendsto_nndist_mul_inv (C : ℝ≥0) :
    Tendsto (fun N : ℕ => (C : ℝ≥0∞) * (((N + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun n : ℕ => ((n : ℝ≥0∞))⁻¹) 1).2
      ENNReal.tendsto_inv_nat_nhds_zero
  simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.coe_ne_top)

section Main

variable [T2Space E] [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]

/-- **Krylov–Bogolyubov for Feller Markov kernels.**  If the Cesàro averages of the laws of the
chain started at `x₀` form a tight family, then some weak limit point `μ` of the Cesàro averages
is an invariant probability measure. -/
theorem exists_isInvariant_of_isTight_cesaro (κ : Kernel E E) [IsMarkovKernel κ]
    (hκ : IsFeller κ) (x₀ : E)
    (htight : IsTightMeasureSet (Set.range fun N => cesaro κ x₀ N)) :
    ∃ μ : ProbabilityMeasure E, MapClusterPt μ atTop (cesaroPM κ x₀) ∧
      κ ∘ₘ (μ : Measure E) = (μ : Measure E) := by
  have hS : {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ Set.range (cesaroPM κ x₀)}
      = Set.range fun N => cesaro κ x₀ N := by
    ext m; constructor
    · rintro ⟨_, ⟨N, rfl⟩, rfl⟩; exact ⟨N, rfl⟩
    · rintro ⟨N, rfl⟩; exact ⟨_, ⟨N, rfl⟩, rfl⟩
  have hcomp := isCompact_closure_of_isTightMeasureSet (hS ▸ htight)
  obtain ⟨μ, -, hμ⟩ := hcomp.exists_mapClusterPt (f := atTop) (u := cesaroPM κ x₀)
    (by
      rw [le_principal_iff]
      exact Filter.mem_map.2 (Filter.Eventually.of_forall fun N => subset_closure ⟨N, rfl⟩))
  refine ⟨μ, hμ, ?_⟩
  obtain ⟨U, hUle, hU⟩ := mapClusterPt_iff_ultrafilter.1 hμ
  have : IsProbabilityMeasure (κ ∘ₘ (μ : Measure E)) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
    simp
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro g
  have hL : ∫⁻ x, (g x : ℝ≥0∞) ∂(κ ∘ₘ (μ : Measure E))
      = ∫⁻ x, (fellerApply κ hκ g x : ℝ≥0∞) ∂(μ : Measure E) := by
    rw [Measure.lintegral_bind κ.aemeasurable (by fun_prop)]
    exact lintegral_congr fun x => (coe_fellerApply κ hκ g x).symm
  rw [hL]
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hU) g
  have h2 := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hU) (fellerApply κ hκ g)
  have hc : Tendsto (fun N : ℕ => (nndist g 0 : ℝ≥0∞) * (((N + 1 : ℕ) : ℝ≥0∞))⁻¹) U (𝓝 0) :=
    (tendsto_nndist_mul_inv _).mono_left hUle
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto h2 (by have := h1.add hc; rw [add_zero] at this; exact this)
      (Eventually.of_forall fun N => (lintegral_fellerApply_le κ hκ x₀ N g).1)
  · refine le_of_tendsto_of_tendsto h1 (by have := h2.add hc; rw [add_zero] at this; exact this)
      (Eventually.of_forall fun N => (lintegral_fellerApply_le κ hκ x₀ N g).2)

end Main

end Topological

end

end DirectedUST.Infrastructure.KMT
