module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Oscillation tail of Brownian motion

`bm_oscillation_tail`: for a Brownian motion `B`, `u : ℝ≥0` and `x ≥ 0`,
`P(∃ s t ∈ [u, u+1], x < |B s - B t|) ≤ 4 exp(-x²/8)`.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Topology
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.Brownian

@[expose] public section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The natural filtration of the process `B` sampled on the grid `k * h`. -/
@[reducible] noncomputable def gridFiltration (hm : ∀ t, Measurable (B t)) (h : ℝ≥0) :
    Filtration ℕ ‹MeasurableSpace Ω› :=
  Filtration.natural (fun (k : ℕ) => B (k * h)) (fun _ => (hm _).stronglyMeasurable)

/-- The exponential of a pre-Brownian motion sampled on the grid `k * h` is a submartingale for
the natural filtration of the sampled process. -/
theorem submartingale_exp_grid (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (h : ℝ≥0) (lam : ℝ) :
    Submartingale (fun (k : ℕ) ω => Real.exp (lam * B (k * h) ω)) (gridFiltration hm h) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hint : ∀ t, Integrable (fun ω => Real.exp (lam * B t ω)) P := fun t =>
    (hB.hasLaw_eval t).integrable_fun_comp (integrable_exp_mul_gaussianReal lam)
  have hadp : StronglyAdapted (gridFiltration hm h)
      (fun (k : ℕ) ω => Real.exp (lam * B (k * h) ω)) := fun k =>
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_stronglyMeasurable
      (Filtration.stronglyAdapted_natural (m := ‹MeasurableSpace Ω›)
        (u := fun (k : ℕ) => B (k * h)) (fun k => (hm (k * h)).stronglyMeasurable) k)
  refine submartingale_nat hadp (fun k => hint _) fun k => ?_
  set D : Ω → ℝ := fun ω => B (k * h + h) ω - B (k * h) ω with hD
  have hDlaw : HasLaw D (gaussianReal 0 h) P := by
    have := (hB.shift (k * h)).hasLaw_eval h
    simpa [hD] using this
  have hg : Integrable (fun ω => Real.exp (lam * D ω)) P :=
    hDlaw.integrable_fun_comp (integrable_exp_mul_gaussianReal lam)
  have hsplit : (fun ω => Real.exp (lam * B (((k + 1 : ℕ) : ℝ≥0) * h) ω)) =
      (fun ω => Real.exp (lam * B (k * h) ω)) * (fun ω => Real.exp (lam * D ω)) := by
    funext ω
    simp only [Pi.mul_apply, hD, ← Real.exp_add]
    congr 1
    push_cast
    rw [add_mul, one_mul]
    ring
  have hindep : Indep (MeasurableSpace.comap D Real.measurableSpace) (gridFiltration hm h k) P := by
    have h1 := hB.indepFun_shift (k * h)
    rw [IndepFun_iff_Indep] at h1
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h1 ?_) ?_
    · rintro s ⟨t, ht, rfl⟩
      exact ⟨(fun p : ℝ≥0 → ℝ => p h) ⁻¹' t, measurable_pi_apply h ht, rfl⟩
    · refine iSup₂_le fun j hj => ?_
      rintro s ⟨t, ht, rfl⟩
      have hjh : (j : ℝ≥0) * h ≤ k * h := mul_le_mul_left (by exact_mod_cast hj) h
      exact ⟨(fun p : Set.Iic (k * h) → ℝ => p ⟨j * h, hjh⟩) ⁻¹' t,
        (measurable_pi_apply (⟨j * h, hjh⟩ : Set.Iic (k * h))) ht, rfl⟩
  have hDm : Measurable[MeasurableSpace.comap D Real.measurableSpace] D := comap_measurable D
  have hgm : StronglyMeasurable[MeasurableSpace.comap D Real.measurableSpace]
      (fun ω => Real.exp (lam * D ω)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_stronglyMeasurable
      hDm.stronglyMeasurable
  have hDmeas : Measurable D := (hm _).sub (hm _)
  have hDle : MeasurableSpace.comap D Real.measurableSpace ≤ ‹MeasurableSpace Ω› :=
    hDmeas.comap_le
  have hfg : Integrable ((fun ω => Real.exp (lam * B (k * h) ω)) *
      (fun ω => Real.exp (lam * D ω))) P := by
    rw [← hsplit]; exact hint _
  have hce := condExp_mul_of_stronglyMeasurable_left (m := gridFiltration hm h k)
    (hadp k) hfg hg
  have hci := condExp_indep_eq hDle ((gridFiltration hm h).le k) hgm hindep
  have hmgf : P[fun ω => Real.exp (lam * D ω)] = Real.exp (h * lam ^ 2 / 2) := by
    have := mgf_gaussianReal hDlaw lam
    simpa [mgf] using this
  have hge : (1 : ℝ) ≤ P[fun ω => Real.exp (lam * D ω)] := by
    rw [hmgf]
    exact Real.one_le_exp (by positivity)
  rw [hsplit]
  filter_upwards [hce, hci] with ω h1 h2
  rw [h1, Pi.mul_apply, h2]
  have hpos : 0 ≤ Real.exp (lam * B (k * h) ω) := (Real.exp_pos _).le
  calc Real.exp (lam * B (k * h) ω) = Real.exp (lam * B (k * h) ω) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hge hpos

/-- **Doob's inequality on a grid.**  For a measurable pre-Brownian motion, `N ≥ 1` and `a ≥ 0`,
`P(∃ k ≤ N, a ≤ B (k/N)) ≤ exp(-a²/2)`. -/
theorem grid_max_tail (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) {N : ℕ}
    (hN : N ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    P {ω | ∃ k : ℕ, k ≤ N ∧ a ≤ B (k * (N : ℝ≥0)⁻¹) ω} ≤
      ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) := by
  have hP := hB.isGaussianProcess.isProbabilityMeasure
  set h : ℝ≥0 := (N : ℝ≥0)⁻¹ with hh
  have hsub := submartingale_exp_grid hB hm h a
  have hnn : 0 ≤ (fun (k : ℕ) ω => Real.exp (a * B (k * h) ω)) := fun k ω => (Real.exp_pos _).le
  set ε : ℝ≥0 := (Real.exp (a ^ 2)).toNNReal with hε
  have hεR : (ε : ℝ) = Real.exp (a ^ 2) := Real.coe_toNNReal _ (Real.exp_pos _).le
  have hdoob := maximal_ineq hsub hnn (ε := ε) N
  set S := {ω | (ε : ℝ) ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
    fun k : ℕ => Real.exp (a * B (k * h) ω)} with hS
  have hsubset : {ω | ∃ k : ℕ, k ≤ N ∧ a ≤ B (k * h) ω} ⊆ S := by
    rintro ω ⟨k, hk, hak⟩
    simp only [hS, Set.mem_ofPred_eq, hεR]
    refine le_trans ?_ (Finset.le_sup' (fun k : ℕ => Real.exp (a * B (k * h) ω))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
    exact Real.exp_le_exp.2 (by nlinarith)
  have hint : ∫ ω in S, Real.exp (a * B (N * h) ω) ∂P ≤ Real.exp (a ^ 2 / 2) := by
    have hNh : (N : ℝ≥0) * h = 1 := mul_inv_cancel₀ (by exact_mod_cast hN)
    have hI : Integrable (fun ω => Real.exp (a * B (N * h) ω)) P :=
      (hB.hasLaw_eval _).integrable_fun_comp (integrable_exp_mul_gaussianReal a)
    refine (setIntegral_le_integral hI
      (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)).trans ?_
    rw [hNh]
    have := mgf_gaussianReal (hB.hasLaw_eval 1) a
    simp only [mgf, NNReal.coe_one] at this
    rw [this]
    simp
  have h1 : ENNReal.ofReal (Real.exp (a ^ 2)) * P S ≤ ENNReal.ofReal (Real.exp (a ^ 2 / 2)) := by
    have : ((ε : ℝ≥0∞)) = ENNReal.ofReal (Real.exp (a ^ 2)) := by
      rw [hε, ENNReal.ofReal]
    rw [← this]
    exact hdoob.trans (ENNReal.ofReal_le_ofReal hint)
  calc P {ω | ∃ k : ℕ, k ≤ N ∧ a ≤ B (k * h) ω} ≤ P S := measure_mono hsubset
    _ = ENNReal.ofReal (Real.exp (-(a ^ 2))) * (ENNReal.ofReal (Real.exp (a ^ 2)) * P S) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp
    _ ≤ ENNReal.ofReal (Real.exp (-(a ^ 2))) * ENNReal.ofReal (Real.exp (a ^ 2 / 2)) :=
        mul_le_mul_right h1 _
    _ = ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring

/-- Tail of the one-sided supremum over `[0,1]` for a Brownian motion:
`P(∃ r ≤ 1, a < W r) ≤ exp(-a²/2)`. -/
theorem brownian_sup_tail (hW : IsBrownianReal B P) {a : ℝ} (ha : 0 ≤ a) :
    P {ω | ∃ r : ℝ≥0, r ≤ 1 ∧ a < B r ω} ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) := by
  have hP := hW.isGaussianProcess.isProbabilityMeasure
  set W' : ℝ≥0 → Ω → ℝ := fun t => (hW.aemeasurable t).mk (B t) with hW'
  have hm' : ∀ t, Measurable (W' t) := fun t => (hW.aemeasurable t).measurable_mk
  have hae : ∀ t, B t =ᵐ[P] W' t := fun t => (hW.aemeasurable t).ae_eq_mk
  have hB' : IsPreBrownianReal W' P := hW.toIsPreBrownianReal.congr hae
  set E : ℕ → Set Ω := fun n => {ω | ∃ k : ℕ, k ≤ n + 1 ∧
    a ≤ W' (k * ((n + 1 : ℕ) : ℝ≥0)⁻¹) ω} with hE
  have hEb : ∀ n, P (E n) ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) := fun n =>
    grid_max_tail hB' hm' (Nat.succ_ne_zero n) ha
  set F : ℕ → Set Ω := fun M => {ω | ∀ n, M ≤ n → ω ∈ E n} with hF
  have hFmono : Monotone F := fun M M' h ω hω n hn => hω n (h.trans hn)
  have hFb : ∀ M, P (F M) ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) := fun M =>
    (measure_mono (fun ω (hω : ω ∈ F M) => hω M le_rfl : F M ⊆ E M)).trans (hEb M)
  have hall : ∀ᵐ ω ∂P, ∀ (n k : ℕ), B (k * ((n + 1 : ℕ) : ℝ≥0)⁻¹) ω =
      W' (k * ((n + 1 : ℕ) : ℝ≥0)⁻¹) ω :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun k => hae _
  have hsub : {ω | ∃ r : ℝ≥0, r ≤ 1 ∧ a < B r ω} ≤ᵐ[P] ⋃ M, F M := by
    filter_upwards [hW.cont, hall] with ω hcont hω
    rintro ⟨r, hr1, hr⟩
    set t : ℕ → ℝ≥0 := fun n => (⌊(r : ℝ) * (n + 1)⌋₊ : ℝ≥0) * ((n + 1 : ℕ) : ℝ≥0)⁻¹ with ht
    have hlim : Tendsto t atTop (𝓝 r) := by
      rw [← NNReal.tendsto_coe]
      have hcoe : ∀ n : ℕ, (t n : ℝ) = (⌊(r : ℝ) * (n + 1)⌋₊ : ℝ) / (n + 1) := fun n => by
        simp [ht]; rfl
      simp_rw [hcoe]
      have hlow : Tendsto (fun n : ℕ => (r : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
        have := (tendsto_const_nhds (x := (r : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [sub_zero] at this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun n => ?_) (fun n => ?_)
      · have hpos : (0 : ℝ) < n + 1 := by positivity
        rw [le_div_iff₀ hpos]
        have := Nat.lt_floor_add_one ((r : ℝ) * (n + 1))
        have e : ((r : ℝ) - 1 / ((n : ℝ) + 1)) * (n + 1) = (r : ℝ) * (n + 1) - 1 := by
          field_simp
        rw [e]; linarith
      · have hpos : (0 : ℝ) < n + 1 := by positivity
        rw [div_le_iff₀ hpos]
        exact Nat.floor_le (by positivity)
    have hev : ∀ᶠ n in atTop, a < B (t n) ω :=
      ((hcont.tendsto r).comp hlim).eventually (lt_mem_nhds hr)
    obtain ⟨M, hM⟩ := eventually_atTop.1 hev
    refine Set.mem_iUnion.2 ⟨M, fun n hn => ⟨⌊(r : ℝ) * (n + 1)⌋₊, ?_, ?_⟩⟩
    · have : (⌊(r : ℝ) * (n + 1)⌋₊ : ℝ) ≤ r * (n + 1) := Nat.floor_le (by positivity)
      have hr1' : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
      have : (⌊(r : ℝ) * (n + 1)⌋₊ : ℝ) ≤ n + 1 := by nlinarith [(by positivity : (0:ℝ) ≤ n + 1)]
      exact_mod_cast this
    · rw [← hω n]
      exact (hM n hn).le
  calc P {ω | ∃ r : ℝ≥0, r ≤ 1 ∧ a < B r ω} ≤ P (⋃ M, F M) := measure_mono_ae hsub
    _ = ⨆ M, P (F M) := hFmono.measure_iUnion
    _ ≤ _ := iSup_le hFb

/-- Two-sided tail of the supremum of `|W|` over `[0,1]`:
`P(∃ r ≤ 1, a < |W r|) ≤ 2 exp(-a²/2)`. -/
theorem brownian_abs_sup_tail (hW : IsBrownianReal B P) {a : ℝ} (ha : 0 ≤ a) :
    P {ω | ∃ r : ℝ≥0, r ≤ 1 ∧ a < |B r ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / 2))) := by
  have h1 := brownian_sup_tail hW ha
  have h2 := brownian_sup_tail hW.neg ha
  have hsub : {ω | ∃ r : ℝ≥0, r ≤ 1 ∧ a < |B r ω|} ⊆
      {ω | ∃ r : ℝ≥0, r ≤ 1 ∧ a < B r ω} ∪ {ω | ∃ r : ℝ≥0, r ≤ 1 ∧ a < (-B) r ω} := by
    rintro ω ⟨r, hr, h⟩
    rcases lt_abs.1 h with h | h
    · exact Or.inl ⟨r, hr, h⟩
    · exact Or.inr ⟨r, hr, by simpa using h⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) + ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) :=
        add_le_add h1 h2
    _ = _ := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1; ring

/-- **Gaussian oscillation tail** (condition (7.11)): for a Brownian motion `B`, `u : ℝ≥0` and
`x ≥ 0`, `P(∃ s t ∈ [u, u+1], x < |B s - B t|) ≤ 4 exp(-x²/8)`. -/
theorem bm_oscillation_tail :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → ∀ (u : ℝ≥0) (x : ℝ), 0 ≤ x →
        P {ω | ∃ s t : ℝ≥0, u ≤ s ∧ s ≤ u + 1 ∧ u ≤ t ∧ t ≤ u + 1 ∧ x < |B s ω - B t ω|}
          ≤ ENNReal.ofReal (4 * Real.exp (-(x ^ 2 / 8))) := by
  intro Ω _ P _ B hB u x hx
  have hW := hB.shift u
  have hx2 : 0 ≤ x / 2 := by positivity
  have hsub : {ω | ∃ s t : ℝ≥0, u ≤ s ∧ s ≤ u + 1 ∧ u ≤ t ∧ t ≤ u + 1 ∧ x < |B s ω - B t ω|} ⊆
      {ω | ∃ r : ℝ≥0, r ≤ 1 ∧ x / 2 < |B (u + r) ω - B u ω|} := by
    rintro ω ⟨s, t, hus, hsu, hut, htu, h⟩
    have hs : u + (s - u) = s := add_tsub_cancel_of_le hus
    have ht : u + (t - u) = t := add_tsub_cancel_of_le hut
    have hs1 : s - u ≤ 1 := tsub_le_iff_left.2 hsu
    have ht1 : t - u ≤ 1 := tsub_le_iff_left.2 htu
    have htri : |B s ω - B t ω| ≤ |B s ω - B u ω| + |B t ω - B u ω| := by
      calc |B s ω - B t ω| = |(B s ω - B u ω) - (B t ω - B u ω)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    by_cases hc : x / 2 < |B s ω - B u ω|
    · exact ⟨s - u, hs1, by rwa [hs]⟩
    · refine ⟨t - u, ht1, ?_⟩
      rw [ht]
      have hc' := not_lt.1 hc
      linarith
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ENNReal.ofReal (2 * Real.exp (-((x / 2) ^ 2 / 2))) :=
        brownian_abs_sup_tail (B := fun r ω => B (u + r) ω - B u ω) hW hx2
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : -((x / 2) ^ 2 / 2) = -(x ^ 2 / 8) := by ring
        rw [this]
        have := (Real.exp_pos (-(x ^ 2 / 8))).le
        linarith

end

end DirectedUST.Infrastructure.Brownian
