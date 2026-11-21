module

public import DirectedUST.Infrastructure.KMT.SteinSmoothing
public import DirectedUST.Infrastructure.KMT.SubGaussian
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Chatterjee's Theorem 1.2 (`stein_coupling`) (KM2c, part 3)

Source: S. Chatterjee, *A new approach to strong embeddings*, arXiv:0711.0501v3, Thm 1.2
(`\label{coupling}`), the last paragraph of its proof: the general case from the positive density
case (`exists_coupling_smooth`, level `ε = 1/(n+1)`) by tightness of the coupled laws on `ℝ²`
(`IsTightMeasureSet.prodMk`, Prokhorov), a weak cluster point, the marginals by continuity
(`tendsto_smooth_law`, `tendsto_gaussian_scale`) and the exponential bound by lower
semicontinuity (`lintegral_ofReal_le_of_tendsto`); no Skorokhod representation is needed.

* `stein_coupling`: the statement of `KMT-design.md` §2.3, with `IsSteinCoeff` from
  `SteinCouplingDensity.lean`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

/-- A probability measure, as an element of `ProbabilityMeasure`. -/
noncomputable def toPM {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ProbabilityMeasure α := ⟨μ, inferInstance⟩

@[simp] theorem coe_toPM {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : ((toPM μ : ProbabilityMeasure α) : Measure α) = μ := rfl

/-- The Gaussian laws `N(0, s_n²)` converge weakly to `N(0, s²)` if `s_n → s`. -/
theorem tendsto_gaussian_scale {s : ℕ → ℝ} {s₀ : ℝ} (h : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun n => toPM (gaussianReal 0 (s n ^ 2).toNNReal)) atTop
      (𝓝 (toPM (gaussianReal 0 (s₀ ^ 2).toNNReal))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have key : ∀ t : ℝ, ∫ x, f x ∂(gaussianReal 0 (t ^ 2).toNNReal)
      = ∫ y, f (0 + t * y) ∂(gaussianReal 0 1) := fun t =>
    ((hasLaw_add_mul_gaussian (ε := t) 0).integral_comp f.continuous.aestronglyMeasurable).symm
  simp only [coe_toPM, key]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
    (integrable_const _) (fun n => Filter.Eventually.of_forall fun y => ?_)
    (Filter.Eventually.of_forall fun y => ?_)
  · exact (f.continuous.comp (by fun_prop)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; simpa using f.norm_coe_le_norm _
  · exact (f.continuous.tendsto _).comp (by simpa using (h.mul_const y))

section Limit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ}

/-- The laws of `W + ε_n Y` converge weakly to the law of `W` when `ε_n → 0`. -/
theorem tendsto_smooth_law (hW : Measurable W) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => toPM ((P.prod (gaussianReal 0 1)).map fun q => W q.1 + ε n * q.2)) atTop
      (𝓝 (toPM (P.map W))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [coe_toPM]
  have h1 : ∫ x, f x ∂(P.map W) = ∫ q, f (W q.1) ∂(P.prod (gaussianReal 0 1)) := by
    rw [integral_map hW.aemeasurable f.continuous.aestronglyMeasurable]
    have := integral_map (μ := P.prod (gaussianReal 0 1)) (φ := Prod.fst)
      measurable_fst.aemeasurable (f := fun ω => f (W ω))
      (f.continuous.measurable.comp hW).aestronglyMeasurable
    rw [measurePreserving_fst.map_eq] at this
    exact this
  rw [h1]
  have h2 : ∀ n, ∫ x, f x ∂((P.prod (gaussianReal 0 1)).map fun q => W q.1 + ε n * q.2)
      = ∫ q, f (W q.1 + ε n * q.2) ∂(P.prod (gaussianReal 0 1)) := fun n =>
    integral_map ((hW.comp measurable_fst).add (measurable_const.mul measurable_snd)).aemeasurable
      f.continuous.aestronglyMeasurable
  simp only [h2]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
    (integrable_const _) (fun n => Filter.Eventually.of_forall fun q => ?_)
    (Filter.Eventually.of_forall fun q => ?_)
  · exact (f.continuous.measurable.comp
      ((hW.comp measurable_fst).add (measurable_const.mul measurable_snd))).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; simpa using f.norm_coe_le_norm _
  · exact (f.continuous.tendsto _).comp (by simpa using (hε.mul_const q.2).const_add (W q.1))

end Limit

section Main

/-- **Chatterjee, Thm 1.2** (`\label{coupling}`): a mean-zero `L²` variable with a bounded Stein
coefficient `T` can be coupled with `Z ~ N(0, σ²)` so that
`E exp(θ|W - Z|) ≤ 2 E exp(2θ²(T - σ²)²/σ²)` for every `θ`. -/
theorem stein_coupling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W T : Ω → ℝ) (hW : Measurable W) (hT : Measurable T) (hW2 : MemLp W 2 P)
    (hW0 : ∫ ω, W ω ∂P = 0) (hTb : ∃ M : ℝ, ∀ ω, |T ω| ≤ M) (hS : IsSteinCoeff P W T)
    (σ : ℝ) (hσ : 0 < σ) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (W' Z : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ HasLaw W' (P.map W) P' ∧
      HasLaw Z (gaussianReal 0 (σ ^ 2).toNNReal) P' ∧
      ∀ θ : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |W' ω - Z ω|)) ∂P' ≤
        2 * ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * θ ^ 2 * (T ω - σ ^ 2) ^ 2 / σ ^ 2)) ∂P := by
  obtain ⟨M, hM⟩ := hTb
  set γ := gaussianReal 0 1 with hγ
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεdef
  have hεpos : ∀ n, 0 < ε n := fun n => by simp only [hεdef]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose π hπ h1 h2 h3 using fun n =>
    exists_coupling_smooth hW hT hW2 hW0 hM hS hσ (hεpos n)
  have : ∀ n, IsProbabilityMeasure (π n) := hπ
  set π' : ℕ → ProbabilityMeasure (ℝ × ℝ) := fun n => toPM (π n) with hπ'
  set lam : ℕ → ProbabilityMeasure ℝ := fun n =>
    toPM ((P.prod γ).map fun q => W q.1 + ε n * q.2) with hlam
  set gam : ℕ → ProbabilityMeasure ℝ := fun n =>
    toPM (gaussianReal 0 (σ ^ 2 + ε n ^ 2).toNNReal) with hgam
  have hlamlim : Tendsto lam atTop (𝓝 (toPM (P.map W))) := tendsto_smooth_law hW hεlim
  have hgamlim : Tendsto gam atTop (𝓝 (toPM (gaussianReal 0 (σ ^ 2).toNNReal))) := by
    have hs : Tendsto (fun n => Real.sqrt (σ ^ 2 + ε n ^ 2)) atTop (𝓝 σ) := by
      have := ((tendsto_const_nhds (x := σ ^ 2)).add (hεlim.pow 2)).sqrt
      simpa [Real.sqrt_sq hσ.le] using this
    have := tendsto_gaussian_scale hs
    refine this.congr fun n => ?_
    simp only [hgam]
    rw [Real.sq_sqrt (by positivity)]
  have hfst : ∀ n, (π' n).map Prod.fst = lam n := fun n => Subtype.ext (h1 n)
  have hsnd : ∀ n, (π' n).map Prod.snd = gam n := fun n => Subtype.ext (h2 n)
  -- tightness
  have hcompact : ∀ {u : ℕ → ProbabilityMeasure ℝ} {a : ProbabilityMeasure ℝ},
      Tendsto u atTop (𝓝 a) → IsCompact (closure (range u)) := fun {u a} hu => by
    have hK := hu.isCompact_insert_range
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) hK.isClosed)
  have hT1 := isTightMeasureSet_of_isCompact_closure (hcompact hlamlim)
  have hT2 := isTightMeasureSet_of_isCompact_closure (hcompact hgamlim)
  have hTπ : IsTightMeasureSet (range π) := by
    refine IsTightMeasureSet.prodMk (hT1.subset ?_) (hT2.subset ?_)
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨lam n, ⟨n, rfl⟩, (h1 n).symm⟩
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨gam n, ⟨n, rfl⟩, (h2 n).symm⟩
  have hcomp : IsCompact (closure (range π')) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    convert hTπ using 1
    ext m; constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩; exact ⟨_, ⟨n, rfl⟩, rfl⟩
  obtain ⟨π₀, -, hπ₀⟩ := hcomp.exists_mapClusterPt (f := atTop) (u := π')
    (by
      rw [le_principal_iff]
      exact Filter.mem_map.2 (Filter.Eventually.of_forall fun N => subset_closure ⟨N, rfl⟩))
  obtain ⟨U, hUle, hU⟩ := mapClusterPt_iff_ultrafilter.1 hπ₀
  -- marginals of the limit
  have hm1 : π₀.map Prod.fst = toPM (P.map W) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hU continuous_fst
    simp only [hfst] at h
    exact tendsto_nhds_unique h (hlamlim.mono_left hUle)
  have hm2 : π₀.map Prod.snd = toPM (gaussianReal 0 (σ ^ 2).toNNReal) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hU continuous_snd
    simp only [hsnd] at h
    exact tendsto_nhds_unique h (hgamlim.mono_left hUle)
  refine ⟨ℝ × ℝ, inferInstance, (π₀ : Measure (ℝ × ℝ)), Prod.fst, Prod.snd, inferInstance,
    ⟨measurable_fst.aemeasurable, congrArg (fun m : ProbabilityMeasure ℝ => (m : Measure ℝ)) hm1⟩,
    ⟨measurable_snd.aemeasurable, congrArg (fun m : ProbabilityMeasure ℝ => (m : Measure ℝ)) hm2⟩,
    fun θ => ?_⟩
  refine lintegral_ofReal_le_of_tendsto hU
    (f := fun p : ℝ × ℝ => Real.exp (θ * |p.1 - p.2|)) (by fun_prop) ?_
  exact Filter.Eventually.of_forall fun n => h3 n θ

end Main

end

end DirectedUST.Infrastructure.KMT
