module

public import DirectedUST.Infrastructure.KMT.StationaryStep
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Chatterjee's Lemma 2.1, rank-one case (KM2b)

Source: S. Chatterjee, *A new approach to strong embeddings*, arXiv:0711.0501v3, Lemma 2.1
(`\label{schauder}`, `embedding10.tex` lines 362-450), for `A(x) = v(x) v(x)ᵀ`, `v` continuous with
`‖v x‖² ≤ b`, on a finite-dimensional real inner product space `E` (in particular `ℝ²`).

* `exists_stationary_lemma21`: a probability measure `μ` with `∫ exp⟪θ, x⟫ dμ ≤ exp (b ‖θ‖²)`
  (`SubGaussianBound b μ`) and `E⟪X, ∇f(X)⟫ = E Hess f(X)(v(X), v(X)) = E tr(A(X) Hess f(X))` for every
  `f ∈ C²` with `E|f(X)|²`, `E‖∇f(X)‖²`, `E|Hess f(X)(v, v)|` finite (the class of the source).
  Derivatives are Fréchet derivatives: `⟪X, ∇f(X)⟫ = fderiv ℝ f x x`
  (`inner_gradient_self_eq_fderiv`) and `Hess f(x)(v, v) = fderiv ℝ (fderiv ℝ f) x v v`.
* `exists_stationary_core`: the same identity for the core class `IsTestFn` (`C²`, `∇f` and `Hess f`
  bounded, `Hess f` uniformly continuous), proved by the `ε → 0` limit of the invariant laws of the
  chain `X' = (1 - ε) X + √(2ε) g v(X)`; `identity_extend` removes the boundedness by the cutoff
  `f(x) ψ(x/a)` and dominated convergence.
* `exists_stationary_lemma21_plane`: the case `E = ℝ²`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Generic

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem gradBound {g : G → ℝ} (hc : HasCompactSupport g) (hcont : Continuous (fderiv ℝ g)) :
    ∃ M : ℝ, ∀ x, ‖fderiv ℝ g x‖ ≤ M := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn (f := fderiv ℝ g) hc.isCompact
    hcont.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact (hC x hx).trans (le_max_left _ _)
  · have h0 : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    have h2 : fderiv ℝ g x = fderiv ℝ (0 : G → ℝ) x := h0.fderiv_eq
    have h3 : fderiv ℝ (0 : G → ℝ) x = 0 := fderiv_const_apply 0
    rw [h2, h3]
    have : ‖(0 : G →L[ℝ] ℝ)‖ = 0 := norm_zero (E := G →L[ℝ] ℝ)
    rw [this]; exact le_max_right _ _

theorem hessBound {g : G → ℝ} (hc : HasCompactSupport g)
    (hcont2 : Continuous (fderiv ℝ (fderiv ℝ g))) :
    ∃ M : ℝ, ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ g))
    hc.isCompact hcont2.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact (hC x hx).trans (le_max_left _ _)
  · have h0 : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    have h1 : fderiv ℝ g =ᶠ[𝓝 x] fderiv ℝ (0 : G → ℝ) := h0.fderiv
    have h2 : fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ (0 : G → ℝ)) x := h1.fderiv_eq
    have h3 : fderiv ℝ (fderiv ℝ (0 : G → ℝ)) x = 0 := by
      have : fderiv ℝ (0 : G → ℝ) = 0 := by funext y; exact fderiv_const_apply 0
      rw [this]; exact fderiv_const_apply 0
    rw [h2, h3]
    have : ‖(0 : G →L[ℝ] G →L[ℝ] ℝ)‖ = 0 := norm_zero (E := G →L[ℝ] G →L[ℝ] ℝ)
    rw [this]; exact le_max_right _ _

end Generic

theorem contDiff_one_fderiv {g : E → ℝ} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (fderiv ℝ g) :=
  hg.fderiv_right (by norm_num)

theorem continuous_fderiv_fderiv {g : E → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (fderiv ℝ (fderiv ℝ g)) := by
  have := contDiff_one_fderiv hg
  exact this.continuous_fderiv (by norm_num)

theorem uc_of_compactSupport {F : Type*} [NormedAddCommGroup F] {G : E → F} (hG : Continuous G)
    (hc : HasCompactSupport G) : UniformContinuous G := hc.uniformContinuous_of_continuous hG

theorem exists_isTestFn_of_hasCompactSupport {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) : ∃ M₁ M₂ : ℝ, IsTestFn g M₁ M₂ := by
  have hc1 : HasCompactSupport (fderiv ℝ g) := hc.fderiv ℝ
  have hc2 : HasCompactSupport (fderiv ℝ (fderiv ℝ g)) := hc1.fderiv ℝ
  have hcont1 : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hcont2 := continuous_fderiv_fderiv hg
  obtain ⟨M₁, hM₁⟩ := gradBound hc hcont1
  obtain ⟨M₂, hM₂⟩ := hessBound hc hcont2
  have huc := uc_of_compactSupport (F := E →L[ℝ] E →L[ℝ] ℝ) hcont2 hc2
  exact ⟨M₁, M₂, ⟨hg, hM₁, hM₂, huc⟩⟩

theorem exists_cutoff_fn :
    ∃ ψ : E → ℝ, ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ (∀ y, 0 ≤ ψ y) ∧ (∀ y, ψ y ≤ 1) ∧
      (∀ y : E, ‖y‖ < 1 → ψ =ᶠ[𝓝 y] fun _ => 1) := by
  let f : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, fun y => f.nonneg, fun y => f.le_one, ?_⟩
  intro y hy
  have := f.eventuallyEq_one_of_mem_ball (x := y) (by simpa [f] using hy)
  exact this

theorem exists_cutoff_bounds {ψ : E → ℝ} (h2 : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ y, ‖fderiv ℝ ψ y‖ ≤ B) ∧ (∀ y, ‖fderiv ℝ (fderiv ℝ ψ) y‖ ≤ B) ∧
      ∀ y, |fderiv ℝ ψ y y| ≤ B := by
  obtain ⟨M₁, M₂, hT⟩ := exists_isTestFn_of_hasCompactSupport h2 hc
  have hc1 : HasCompactSupport (fderiv ℝ ψ) := hc.fderiv ℝ
  have hcont3 : Continuous fun y => fderiv ℝ ψ y y :=
    (h2.continuous_fderiv (by norm_num)).clm_apply continuous_id
  have hc3 : HasCompactSupport fun y => fderiv ℝ ψ y y := by
    refine HasCompactSupport.intro hc (fun y hy => ?_)
    have : fderiv ℝ ψ y = 0 :=
      Function.notMem_support.1 (fun h => hy (support_fderiv_subset ℝ h))
    simp [this]
  obtain ⟨M₃, hM₃⟩ := hcont3.bounded_above_of_compact_support hc3
  refine ⟨max (max M₁ M₂) M₃, ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · exact le_max_of_le_left (le_max_of_le_left ((norm_nonneg (fderiv ℝ ψ 0)).trans (hT.grad_le 0)))
  · exact (hT.grad_le y).trans (le_max_of_le_left (le_max_left _ _))
  · exact (hT.hess_le y).trans (le_max_of_le_left (le_max_right _ _))
  · have := hM₃ y
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_right _ _)

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Chatterjee, Lemma 2.1, core case, rank one.** -/
theorem exists_stationary_core {b : ℝ} (hb : 0 ≤ b) {v : E → E} (hv : Continuous v)
    (hvb : ∀ x, ‖v x‖ ^ 2 ≤ b) :
    ∃ μ : ProbabilityMeasure E, SubGaussianBound b (μ : Measure E) ∧
      ∀ {f : E → ℝ} {M₁ M₂ : ℝ}, IsTestFn f M₁ M₂ →
        ∫ x, fderiv ℝ f x x ∂(μ : Measure E)
          = ∫ x, fderiv ℝ (fderiv ℝ f) x (v x) (v x) ∂(μ : Measure E) := by
  set ek : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hek
  have he0 : ∀ k, 0 < ek k := fun k => by simp only [hek]; positivity
  have he1 : ∀ k, ek k ≤ 1 := fun k => by
    simp only [hek]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hekt : Tendsto ek atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose μk hinv hsg using fun k =>
    exists_invariant_subGaussianBound_rankOne (he0 k).le (he1 k) hb hv hvb
  have htight : IsTightMeasureSet (Set.range fun k => (μk k : Measure E)) :=
    isTightMeasureSet_of_subGaussianBound (by rintro _ ⟨k, rfl⟩; exact hsg k)
      (by rintro _ ⟨k, rfl⟩; infer_instance)
  have hS : {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ Set.range μk}
      = Set.range fun k => (μk k : Measure E) := by
    ext m; constructor
    · rintro ⟨_, ⟨N, rfl⟩, rfl⟩; exact ⟨N, rfl⟩
    · rintro ⟨N, rfl⟩; exact ⟨_, ⟨N, rfl⟩, rfl⟩
  have hcomp := isCompact_closure_of_isTightMeasureSet (hS ▸ htight)
  obtain ⟨μ, -, hμ⟩ := hcomp.exists_mapClusterPt (f := atTop) (u := μk)
    (by
      rw [le_principal_iff]
      exact Filter.mem_map.2 (Filter.Eventually.of_forall fun N => subset_closure ⟨N, rfl⟩))
  obtain ⟨U, hUle, hU⟩ := mapClusterPt_iff_ultrafilter.1 hμ
  have hsgU : ∀ᶠ k in (U : Filter ℕ), SubGaussianBound b (μk k : Measure E) :=
    Eventually.of_forall hsg
  refine ⟨μ, SubGaussianBound.of_tendsto hU hsgU, ?_⟩
  intro f M₁ M₂ h
  have hM₂ := h.nonneg_M₂ 0
  set D : ProbabilityMeasure E → ℝ := fun ν =>
    ∫ x, fderiv ℝ f x x ∂(ν : Measure E) - ∫ x, fderiv ℝ (fderiv ℝ f) x (v x) (v x) ∂(ν : Measure E)
    with hD
  -- the limit of `D (μk k)` along `U`
  have hT1 : Tendsto (fun k => ∫ x, fderiv ℝ f x x ∂(μk k : Measure E)) U
      (𝓝 (∫ x, fderiv ℝ f x x ∂(μ : Measure E))) := by
    refine tendsto_integral_linear_growth hU hsgU h.continuous_grad_apply (A := M₁) fun x => ?_
    calc |fderiv ℝ f x x| = ‖fderiv ℝ f x x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ f x‖ * ‖x‖ := (fderiv ℝ f x).le_opNorm x
      _ ≤ M₁ * ‖x‖ := by gcongr; exact h.grad_le x
      _ ≤ M₁ * (1 + ‖x‖) := by
          have : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ f x)).trans (h.grad_le x)
          gcongr; linarith
  have hT3 : Tendsto (fun k => ∫ x, fderiv ℝ (fderiv ℝ f) x (v x) (v x) ∂(μk k : Measure E)) U
      (𝓝 (∫ x, fderiv ℝ (fderiv ℝ f) x (v x) (v x) ∂(μ : Measure E))) := by
    refine tendsto_integral_linear_growth hU hsgU
      ((h.continuous_hess.clm_apply hv).clm_apply hv) (A := M₂ * b) fun x => ?_
    calc |fderiv ℝ (fderiv ℝ f) x (v x) (v x)|
        = ‖fderiv ℝ (fderiv ℝ f) x (v x) (v x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) x (v x)‖ * ‖v x‖ := (fderiv ℝ (fderiv ℝ f) x (v x)).le_opNorm _
      _ ≤ (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v x‖) * ‖v x‖ := by
          gcongr; exact (fderiv ℝ (fderiv ℝ f) x).le_opNorm _
      _ ≤ (M₂ * ‖v x‖) * ‖v x‖ := by gcongr; exact h.hess_le x
      _ = M₂ * ‖v x‖ ^ 2 := by ring
      _ ≤ M₂ * b := by gcongr; exact hvb x
      _ ≤ M₂ * b * (1 + ‖x‖) := by
          have : 0 ≤ M₂ * b := by positivity
          nlinarith [norm_nonneg x]
  have hDlim : Tendsto (fun k => |D (μk k)|) U (𝓝 |D μ|) :=
    ((hT1.sub hT3).abs)
  -- the explicit bound
  set C₂ : ℝ := 4 * Real.exp b * (Module.finrank ℝ E : ℝ)
  set C₄ : ℝ := 48 * Real.exp b * (Module.finrank ℝ E : ℝ) ^ 2
  have key : ∀ η : ℝ, 0 < η → |D μ| ≤ 4 * b * η := by
    intro η hη
    obtain ⟨δ, hδ, hδ'⟩ := (Metric.uniformContinuous_iff (α := E) (β := E →L[ℝ] E →L[ℝ] ℝ)
      (f := fderiv ℝ (fderiv ℝ f))).1 h.hess_uc η hη
    have hη' : ∀ a a' : E, dist a a' < δ →
        ‖fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) a'‖ ≤ η := fun a a' ha => by
      have := hδ' ha
      rw [dist_eq_norm (fderiv ℝ (fderiv ℝ f) a) (fderiv ℝ (fderiv ℝ f) a')] at this
      exact this.le
    set K : ℝ := 2 * M₂ / δ ^ 2 with hK
    have hK0 : 0 ≤ K := by positivity
    set Bd : ℝ → ℝ := fun e => e / 2 * M₂ * C₂ + (2 * η * e * C₂ + 8 * K * e ^ 3 * C₄
      + 4 * η * b + 32 * K * e * b ^ 2 * gaussFourth) with hBd
    have hBdc : Continuous Bd := by simp only [hBd]; fun_prop
    have hBdt : Tendsto (fun k => Bd (ek k)) atTop (𝓝 (Bd 0)) :=
      (hBdc.tendsto 0).comp hekt
    have hBd0 : Bd 0 = 4 * b * η := by simp only [hBd]; ring
    have hbound : ∀ k, |D (μk k)| ≤ Bd (ek k) := fun k => by
      have hsgk := hsg k
      have hm := main_bound h (η := η) (δ := δ) hη.le hδ hη' (e := ek k) (b := b) (he0 k) hv hvb
        (μ := (μk k : Measure E)) (hinv k) hsgk.integrable_norm hsgk.integrable_norm_sq.1
        hsgk.integrable_norm_pow_four.1 hsgk.integrable_norm_sq.2 hsgk.integrable_norm_pow_four.2
      refine hm.trans (le_of_eq ?_)
      have hne : ek k ≠ 0 := (he0 k).ne'
      simp only [hBd, hK]
      field_simp
      ring
    rw [← hBd0]
    exact le_of_tendsto_of_tendsto hDlim (hBdt.mono_left hUle) (Eventually.of_forall hbound)
  have hD0 : D μ = 0 := by
    by_contra hne
    have hpos : 0 < |D μ| := abs_pos.2 hne
    have := key (|D μ| / (4 * b + 1)) (by positivity)
    have h4 : 4 * b * (|D μ| / (4 * b + 1)) < |D μ| := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  exact sub_eq_zero.1 hD0

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem cutoff_local {ψ : E → ℝ} (h : ∀ y : E, ‖y‖ < 1 → ψ =ᶠ[𝓝 y] fun _ => 1) (y : E)
    (hy : ‖y‖ < 1) :
    ψ y = 1 ∧ fderiv ℝ ψ y = 0 ∧ fderiv ℝ (fderiv ℝ ψ) y = 0 := by
  have h0 := h y hy
  refine ⟨h0.self_of_nhds, ?_, ?_⟩
  · rw [h0.fderiv_eq]; exact fderiv_const_apply 1
  · rw [h0.fderiv.fderiv_eq]
    have : fderiv ℝ (fun _ : E => (1 : ℝ)) = 0 := by funext z; exact fderiv_const_apply 1
    rw [this]; exact fderiv_const_apply 0

theorem continuous_fderiv_self {g : E → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous fun x => fderiv ℝ g x x :=
  (hg.continuous_fderiv (by norm_num)).clm_apply continuous_id

theorem continuous_hess_vv {g : E → ℝ} (hg : ContDiff ℝ 2 g) {v : E → E} (hv : Continuous v) :
    Continuous fun x => fderiv ℝ (fderiv ℝ g) x (v x) (v x) :=
  ((continuous_fderiv_fderiv hg).clm_apply hv).clm_apply hv

/-- Extension of the integration-by-parts identity from the core test class to every `C²`
function with `f`, `∇f` square-integrable and `Hess f (v, v)` integrable, by the cutoff argument
of the source. -/
theorem identity_extend {b : ℝ} {v : E → E} (hv : Continuous v) (hvb : ∀ x, ‖v x‖ ^ 2 ≤ b)
    {μ : Measure E} [IsProbabilityMeasure μ] (hsg : SubGaussianBound b μ)
    (hid : ∀ {f : E → ℝ} {M₁ M₂ : ℝ}, IsTestFn f M₁ M₂ →
      ∫ x, fderiv ℝ f x x ∂μ = ∫ x, fderiv ℝ (fderiv ℝ f) x (v x) (v x) ∂μ)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (h1 : Integrable (fun x => f x ^ 2) μ)
    (h2 : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ)
    (h3 : Integrable (fun x => fderiv ℝ (fderiv ℝ f) x (v x) (v x)) μ) :
    Integrable (fun x => fderiv ℝ f x x) μ ∧
      ∫ x, fderiv ℝ f x x ∂μ = ∫ x, fderiv ℝ (fderiv ℝ f) x (v x) (v x) ∂μ := by
  obtain ⟨ψ, hψ2, hψc, hψ0, hψ1, hψeq⟩ := exists_cutoff_fn (E := E)
  obtain ⟨B, hB0, hB1, hB2, hB3⟩ := exists_cutoff_bounds hψ2 hψc
  have hb0 : 0 ≤ b := (sq_nonneg _).trans (hvb 0)
  have hfc : Continuous f := hf.continuous
  have hDfc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hi2 : Integrable (fun x : E => ‖x‖ ^ 2) μ := hsg.integrable_norm_sq.1
  -- integrability of the building blocks
  have hfi : Integrable (fun x => |f x|) μ := by
    refine ((integrable_const (1 : ℝ)).add h1).const_mul (1 / 2) |>.mono'
      (hfc.abs.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    show |f x| ≤ 1 / 2 * (1 + f x ^ 2)
    nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]
  have hDi : Integrable (fun x => ‖fderiv ℝ f x‖) μ := by
    refine ((integrable_const (1 : ℝ)).add h2).const_mul (1 / 2) |>.mono'
      (hDfc.norm.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    show ‖fderiv ℝ f x‖ ≤ 1 / 2 * (1 + ‖fderiv ℝ f x‖ ^ 2)
    nlinarith [sq_nonneg (‖fderiv ℝ f x‖ - 1)]
  have hDxi : Integrable (fun x => ‖fderiv ℝ f x‖ * ‖x‖) μ := by
    refine ((h2.add hi2).const_mul (1 / 2)).mono' ((hDfc.norm.mul continuous_norm).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    show ‖fderiv ℝ f x‖ * ‖x‖ ≤ 1 / 2 * (‖fderiv ℝ f x‖ ^ 2 + ‖x‖ ^ 2)
    nlinarith [sq_nonneg (‖fderiv ℝ f x‖ - ‖x‖)]
  have hDfxx : ∀ x, |fderiv ℝ f x x| ≤ ‖fderiv ℝ f x‖ * ‖x‖ := fun x => by
    rw [← Real.norm_eq_abs]; exact (fderiv ℝ f x).le_opNorm x
  have hLi : Integrable (fun x => fderiv ℝ f x x) μ :=
    hDxi.mono' (continuous_fderiv_self hf).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hDfxx x)
  refine ⟨hLi, ?_⟩
  -- the sequence of cutoffs
  set a : ℕ → ℝ := fun n => (n : ℝ) + 1 with ha
  have ha1 : ∀ n, 1 ≤ a n := fun n => by simp only [ha]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have ha0 : ∀ n, 0 < a n := fun n => lt_of_lt_of_le one_pos (ha1 n)
  set F1 : ℕ → E → ℝ := fun n x => fderiv ℝ (fun y => dilate ψ (a n) y * f y) x x with hF1
  set F3 : ℕ → E → ℝ := fun n x =>
    fderiv ℝ (fderiv ℝ (fun y => dilate ψ (a n) y * f y)) x (v x) (v x) with hF3
  have hfn2 : ∀ n, ContDiff ℝ 2 (fun y => dilate ψ (a n) y * f y) := fun n =>
    (contDiff_dilate hψ2 (a n)).mul hf
  have hfnc : ∀ n, HasCompactSupport (fun y => dilate ψ (a n) y * f y) := fun n =>
    (hasCompactSupport_dilate hψc (ha0 n).ne').mul_right
  have hEq : ∀ n, ∫ x, F1 n x ∂μ = ∫ x, F3 n x ∂μ := fun n => by
    obtain ⟨M₁, M₂, hT⟩ := exists_isTestFn_of_hasCompactSupport (hfn2 n) (hfnc n)
    exact hid hT
  -- pointwise limits
  have hlocal : ∀ x : E, ∀ᶠ n in atTop, F1 n x = fderiv ℝ f x x ∧
      F3 n x = fderiv ℝ (fderiv ℝ f) x (v x) (v x) := fun x => by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have han : ‖x‖ < a n := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      simp only [ha]; linarith
    have hy : ‖(a n)⁻¹ • x‖ < 1 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (ha0 n), inv_mul_lt_iff₀ (ha0 n)]
      linarith
    obtain ⟨p0, p1, p2⟩ := cutoff_local hψeq _ hy
    have hφ : dilate ψ (a n) x = 1 := p0
    constructor
    · simp only [hF1]
      rw [fderiv_mul_apply (contDiff_dilate hψ2 (a n)) hf, fderiv_dilate_apply, p1, hφ]
      simp
    · simp only [hF3]
      rw [hess_mul_apply (contDiff_dilate hψ2 (a n)) hf, hess_dilate_apply hψ2, fderiv_dilate_apply,
        p1, p2, hφ]
      simp
  have hlim : ∀ (G : ℕ → E → ℝ) (L : E → ℝ), (∀ x, ∀ᶠ n in atTop, G n x = L x) →
      ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (L x)) := fun G L h x =>
    tendsto_const_nhds.congr' ((h x).mono fun n hn => hn.symm)
  -- domination
  set G1 : E → ℝ := fun x => ‖fderiv ℝ f x‖ * ‖x‖ + B * |f x| with hG1
  set G3 : E → ℝ := fun x => |fderiv ℝ (fderiv ℝ f) x (v x) (v x)| + 2 * B * b * ‖fderiv ℝ f x‖
    + B * b * |f x| with hG3
  have hG1i : Integrable G1 μ := hDxi.add (hfi.const_mul B)
  have hG3i : Integrable G3 μ := (h3.abs.add (hDi.const_mul (2 * B * b))).add (hfi.const_mul (B * b))
  have hφ01 : ∀ n x, 0 ≤ dilate ψ (a n) x ∧ dilate ψ (a n) x ≤ 1 := fun n x => ⟨hψ0 _, hψ1 _⟩
  have hDφx : ∀ n x, |fderiv ℝ (dilate ψ (a n)) x x| ≤ B := fun n x => by
    rw [fderiv_dilate_apply]
    have : (a n)⁻¹ * fderiv ℝ ψ ((a n)⁻¹ • x) x = fderiv ℝ ψ ((a n)⁻¹ • x) ((a n)⁻¹ • x) := by
      rw [map_smul, smul_eq_mul]
    rw [this]; exact hB3 _
  have hDφ : ∀ n x w, |fderiv ℝ (dilate ψ (a n)) x w| ≤ B * ‖w‖ := fun n x w => by
    rw [fderiv_dilate_apply, abs_mul]
    have h1 : |(a n)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.2 (ha0 n))]; exact inv_le_one_of_one_le₀ (ha1 n)
    have h2 : |fderiv ℝ ψ ((a n)⁻¹ • x) w| ≤ B * ‖w‖ := by
      calc _ = ‖fderiv ℝ ψ ((a n)⁻¹ • x) w‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ ψ ((a n)⁻¹ • x)‖ * ‖w‖ := (fderiv ℝ ψ _).le_opNorm w
        _ ≤ B * ‖w‖ := by gcongr; exact hB1 _
    calc |(a n)⁻¹| * |fderiv ℝ ψ ((a n)⁻¹ • x) w| ≤ 1 * (B * ‖w‖) := by gcongr
      _ = _ := one_mul _
  have hHφ : ∀ n x w, |fderiv ℝ (fderiv ℝ (dilate ψ (a n))) x w w| ≤ B * ‖w‖ ^ 2 := fun n x w => by
    rw [hess_dilate_apply hψ2, abs_mul, abs_mul]
    have h1 : |(a n)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.2 (ha0 n))]; exact inv_le_one_of_one_le₀ (ha1 n)
    have h2 : |fderiv ℝ (fderiv ℝ ψ) ((a n)⁻¹ • x) w w| ≤ B * ‖w‖ ^ 2 := by
      calc _ = ‖fderiv ℝ (fderiv ℝ ψ) ((a n)⁻¹ • x) w w‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (fderiv ℝ ψ) ((a n)⁻¹ • x) w‖ * ‖w‖ :=
            (fderiv ℝ (fderiv ℝ ψ) ((a n)⁻¹ • x) w).le_opNorm w
        _ ≤ (‖fderiv ℝ (fderiv ℝ ψ) ((a n)⁻¹ • x)‖ * ‖w‖) * ‖w‖ := by
            gcongr; exact (fderiv ℝ (fderiv ℝ ψ) ((a n)⁻¹ • x)).le_opNorm w
        _ ≤ (B * ‖w‖) * ‖w‖ := by gcongr; exact hB2 _
        _ = B * ‖w‖ ^ 2 := by ring
    calc |(a n)⁻¹| * |(a n)⁻¹| * |fderiv ℝ (fderiv ℝ ψ) ((a n)⁻¹ • x) w w|
        ≤ 1 * 1 * (B * ‖w‖ ^ 2) := by gcongr
      _ = _ := by ring
  have hb1 : ∀ n x, ‖F1 n x‖ ≤ G1 x := fun n x => by
    simp only [hF1]
    rw [fderiv_mul_apply (contDiff_dilate hψ2 (a n)) hf, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := hDfxx x
    have h0 := hφ01 n x
    have h5 := hDφx n x
    calc |dilate ψ (a n) x| * |fderiv ℝ f x x| + |f x| * |fderiv ℝ (dilate ψ (a n)) x x|
        ≤ 1 * (‖fderiv ℝ f x‖ * ‖x‖) + |f x| * B := by
          gcongr
          · rw [abs_of_nonneg h0.1]; exact h0.2
    _ = G1 x := by simp only [hG1]; ring
  have hb3 : ∀ n x, ‖F3 n x‖ ≤ G3 x := fun n x => by
    simp only [hF3]
    rw [hess_mul_apply (contDiff_dilate hψ2 (a n)) hf, Real.norm_eq_abs]
    set w := v x with hw
    have hw2 : ‖w‖ ^ 2 ≤ b := hvb x
    have hDfw : |fderiv ℝ f x w| ≤ ‖fderiv ℝ f x‖ * ‖w‖ := by
      rw [← Real.norm_eq_abs]; exact (fderiv ℝ f x).le_opNorm w
    have h0 := hφ01 n x
    have t1 : |dilate ψ (a n) x * fderiv ℝ (fderiv ℝ f) x w w|
        ≤ |fderiv ℝ (fderiv ℝ f) x w w| := by
      rw [abs_mul, abs_of_nonneg h0.1]
      exact mul_le_of_le_one_left (abs_nonneg _) h0.2
    have t2 : |2 * (fderiv ℝ (dilate ψ (a n)) x w * fderiv ℝ f x w)|
        ≤ 2 * B * b * ‖fderiv ℝ f x‖ := by
      rw [abs_mul, abs_mul, abs_two]
      have e1 := hDφ n x w
      have hn0 : 0 ≤ ‖fderiv ℝ f x‖ := norm_nonneg _
      calc 2 * (|fderiv ℝ (dilate ψ (a n)) x w| * |fderiv ℝ f x w|)
          ≤ 2 * ((B * ‖w‖) * (‖fderiv ℝ f x‖ * ‖w‖)) := by gcongr
        _ = 2 * B * ‖fderiv ℝ f x‖ * ‖w‖ ^ 2 := by ring
        _ ≤ 2 * B * ‖fderiv ℝ f x‖ * b := by gcongr
        _ = _ := by ring
    have t3 : |f x * fderiv ℝ (fderiv ℝ (dilate ψ (a n))) x w w| ≤ B * b * |f x| := by
      rw [abs_mul]
      have e2 := hHφ n x w
      calc |f x| * |fderiv ℝ (fderiv ℝ (dilate ψ (a n))) x w w| ≤ |f x| * (B * ‖w‖ ^ 2) := by gcongr
        _ ≤ |f x| * (B * b) := by gcongr
        _ = _ := by ring
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ |dilate ψ (a n) x * fderiv ℝ (fderiv ℝ f) x w w
            + 2 * (fderiv ℝ (dilate ψ (a n)) x w * fderiv ℝ f x w)|
          + |f x * fderiv ℝ (fderiv ℝ (dilate ψ (a n))) x w w| := le_rfl
      _ ≤ (|dilate ψ (a n) x * fderiv ℝ (fderiv ℝ f) x w w|
            + |2 * (fderiv ℝ (dilate ψ (a n)) x w * fderiv ℝ f x w)|)
          + |f x * fderiv ℝ (fderiv ℝ (dilate ψ (a n))) x w w| := by gcongr; exact abs_add_le _ _
      _ ≤ G3 x := by simp only [hG3]; linarith
  have hm1 : ∀ n, AEStronglyMeasurable (F1 n) μ := fun n =>
    (continuous_fderiv_self (hfn2 n)).aestronglyMeasurable
  have hm3 : ∀ n, AEStronglyMeasurable (F3 n) μ := fun n =>
    (continuous_hess_vv (hfn2 n) hv).aestronglyMeasurable
  have hT1 := tendsto_integral_of_dominated_convergence G1 hm1 hG1i
    (fun n => Eventually.of_forall (hb1 n))
    (Eventually.of_forall (hlim F1 _ (fun x => (hlocal x).mono fun n hn => hn.1)))
  have hT3 := tendsto_integral_of_dominated_convergence G3 hm3 hG3i
    (fun n => Eventually.of_forall (hb3 n))
    (Eventually.of_forall (hlim F3 _ (fun x => (hlocal x).mono fun n hn => hn.2)))
  exact tendsto_nhds_unique (hT1.congr hEq) hT3

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The pairing `⟪X, ∇f(X)⟫` of the source is `fderiv ℝ f x x`. -/
theorem inner_gradient_self_eq_fderiv (f : E → ℝ) (x : E) :
    ⟪gradient f x, x⟫ = fderiv ℝ f x x := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

/-- **Chatterjee, Lemma 2.1, rank-one case** (`A(x) = v(x) v(x)ᵀ`, `‖v x‖² ≤ b`).  There is a
probability measure `μ` on `E` with the sub-Gaussian bound `∫ exp⟪θ, x⟫ dμ ≤ exp (b ‖θ‖²)` and the
identity `E⟪X, ∇f(X)⟫ = E Hess f(X)(v(X), v(X)) = E tr(A(X) Hess f(X))` for every `f ∈ C²` with
`E |f(X)|²`, `E ‖∇f(X)‖²` and `E |Hess f(X)(v(X), v(X))|` finite. -/
theorem exists_stationary_lemma21 {b : ℝ} (hb : 0 ≤ b) {v : E → E} (hv : Continuous v)
    (hvb : ∀ x, ‖v x‖ ^ 2 ≤ b) :
    ∃ μ : ProbabilityMeasure E, SubGaussianBound b (μ : Measure E) ∧
      ∀ {f : E → ℝ}, ContDiff ℝ 2 f →
        Integrable (fun x => f x ^ 2) (μ : Measure E) →
        Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) (μ : Measure E) →
        Integrable (fun x => fderiv ℝ (fderiv ℝ f) x (v x) (v x)) (μ : Measure E) →
          Integrable (fun x => fderiv ℝ f x x) (μ : Measure E) ∧
            ∫ x, fderiv ℝ f x x ∂(μ : Measure E)
              = ∫ x, fderiv ℝ (fderiv ℝ f) x (v x) (v x) ∂(μ : Measure E) := by
  obtain ⟨μ, hsg, hcore⟩ := exists_stationary_core hb hv hvb
  exact ⟨μ, hsg, fun hf h1 h2 h3 => identity_extend hv hvb hsg (fun hT => hcore hT) hf h1 h2 h3⟩

/-- The planar case `E = ℝ²` of `exists_stationary_lemma21`. -/
theorem exists_stationary_lemma21_plane {b : ℝ} (hb : 0 ≤ b)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hv : Continuous v)
    (hvb : ∀ x, ‖v x‖ ^ 2 ≤ b) :
    ∃ μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)),
      SubGaussianBound b (μ : Measure (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ {f : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiff ℝ 2 f →
        Integrable (fun x => f x ^ 2) (μ : Measure (EuclideanSpace ℝ (Fin 2))) →
        Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) (μ : Measure (EuclideanSpace ℝ (Fin 2))) →
        Integrable (fun x => fderiv ℝ (fderiv ℝ f) x (v x) (v x))
          (μ : Measure (EuclideanSpace ℝ (Fin 2))) →
          Integrable (fun x => fderiv ℝ f x x) (μ : Measure (EuclideanSpace ℝ (Fin 2))) ∧
            ∫ x, fderiv ℝ f x x ∂(μ : Measure (EuclideanSpace ℝ (Fin 2)))
              = ∫ x, fderiv ℝ (fderiv ℝ f) x (v x) (v x)
                  ∂(μ : Measure (EuclideanSpace ℝ (Fin 2))) :=
  exists_stationary_lemma21 hb hv hvb

end

end

end DirectedUST.Infrastructure.KMT
