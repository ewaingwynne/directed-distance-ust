module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.WindowTight
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Heavy-tailed FCLT: the window limit (packet F3, part 2)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`,
§3.2 F3, §5 risk 3; AUTO-14).  Builds on `HeavyTail.WindowTight`.

* `WindowFdd c ν S`: the finite-dimensional structure of the half-line window limit at the times
  of `S` (the vector `(x(t 1), …, x(t m))` is the cumulative sum of a vector with characteristic
  function `∏ i, exp (-(t (i+1) - t i) ψ_κ(θ i))`, `κ = tailKappa c`).
* `halfWindow_limit_exists`, `halfWindow_limit`: compactness from tightness; the limit `ν` has
  `WindowFdd` at a co-countable set, then at **all** times, vanishes at `0`, and has no fixed
  discontinuity at any `t < T` (`WindowFdd.mem_continuityTimes`, stochastic continuity from the
  fdd formula and the càdlàg paths, via `ae_eq_zero_of_tendsto_charFun`).
* `WindowFdd.eq_of_windowFdd`: the fdd structure at all times determines the window law.
* `halfWindow_tendsto_pair`: two sequences with the same constant `c` converge to one `ν`, whose
  partition characteristic function is recorded explicitly; `halfWindow_tendsto_pair_of_tails`
  derives the hypotheses from the tails.
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics
open DirectedDistances.Probability
open scoped Topology

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

/-- `ν` has the finite-dimensional structure of the half-line window limit, at the times of `S`:
at every monotone time sequence `t` with `t 0 = 0` and `t 1, …, t m ∈ S`, the vector
`(x(t 1), …, x(t m))` has the law of the cumulative sum of a vector `L` whose characteristic
function is `θ ↦ ∏ i, exp (-(t (i+1) - t i) ψ_κ(θ i))`, `κ = tailKappa c`. -/
def WindowFdd (c : ℝ) {T : ℝ} {hT : 0 < T} (ν : Measure (J1WindowD T hT))
    (S : Set (J1Window T)) : Prop :=
  ∀ (m : ℕ) (t : ℕ → J1Window T), (t 0 : ℝ) = 0 → Monotone t →
    (∀ i : Fin m, t (i.val + 1) ∈ S) →
    ∃ L : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)),
      (∀ θ : EuclideanSpace ℝ (Fin m), charFun (L : Measure (EuclideanSpace ℝ (Fin m))) θ =
        ∏ i : Fin m, Complex.exp
          (-((((t (i.val + 1) : ℝ) - (t i.val : ℝ) : ℝ) : ℂ) * psiKappa (tailKappa c) (θ i)))) ∧
      ν.map (windowEvalVec (fun i : Fin m => t (i.val + 1))) =
        (((L.map (cumulativeSum (k := m))).map WithLp.ofLp : ProbabilityMeasure (Fin m → ℝ)) :
          Measure (Fin m → ℝ))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Existence of the window limit (compactness from tightness, identification of subsequential
limits by the fdd), with the fdd structure at the co-countable set `S` of continuity times. -/
theorem halfWindow_limit_exists (P : Measure Ω) [IsProbabilityMeasure P]
    (ζ : ℕ → Ω → ℝ) (c : ℝ) (hm : ∀ j, Measurable (ζ j)) (hi : iIndepFun ζ P)
    (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    (hexp : (fun t : ℝ => charFun (P.map (ζ 0)) t -
        (1 - (if 0 ≤ t then tailKappa c else star (tailKappa c)) * ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)))
      =o[𝓝 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ))
    {T : ℝ} (hT : 0 < T)
    (htight : IsTightMeasureSet
      (Set.range fun n : ℕ => P.map (scaledPartialSumWindow ζ (3 / 2) n hT))) :
    ∃ ν : ProbabilityMeasure (J1WindowD T hT),
      Tendsto (fun n : ℕ => halfWindowLaw P ζ n hT) atTop (𝓝 ν) ∧
      ∃ S : Set (J1Window T), Sᶜ.Countable ∧ (⟨T, hT.le, le_rfl⟩ : J1Window T) ∈ S ∧
        WindowFdd c (ν : Measure (J1WindowD T hT)) S := by
  classical
  let W : ℕ → ProbabilityMeasure (J1WindowD T hT) := fun n => halfWindowLaw P ζ n hT
  have htight' : IsTightMeasureSet
      {((p : ProbabilityMeasure (J1WindowD T hT)) : Measure (J1WindowD T hT)) |
        p ∈ Set.range W} := by
    convert htight using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨q, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨W n, ⟨n, rfl⟩, rfl⟩
  obtain ⟨ν, _, φ, hφ, hν⟩ :=
    (isCompact_closure_of_isTightMeasureSet htight').tendsto_subseq
      (x := W) (fun n => subset_closure ⟨n, rfl⟩)
  let endpoint : J1Window T := ⟨T, hT.le, le_rfl⟩
  let S : Set (J1Window T) := insert endpoint (continuityTimes (ν : Measure (J1WindowD T hT)))
  have hS : Sᶜ.Countable :=
    (countable_compl_continuityTimes (ν : Measure (J1WindowD T hT))).mono
      (Set.compl_subset_compl.mpr (Set.subset_insert _ _))
  have hcontS (s : J1Window T) (hs : s ∈ S) (hlt : (s : ℝ) < T) :
      s ∈ continuityTimes (ν : Measure (J1WindowD T hT)) := by
    rcases hs with he | hc
    · exact False.elim ((ne_of_lt hlt) (congrArg Subtype.val he))
    · exact hc
  have hW : Tendsto W atTop (𝓝 ν) := by
    refine tendsto_of_tight_of_fdd W ν htight S hS (Set.mem_insert _ _) ?_
    intro k t
    obtain ⟨L, hL⟩ := halfWindow_tendsto_eval P ζ c hm hi hd hexp hT (fun i => (t i).val)
    have hcont (i : Fin k) (hi : ((t i).val : ℝ) < T) :
        (t i).val ∈ continuityTimes (ν : Measure (J1WindowD T hT)) :=
      hcontS _ (t i).property hi
    have heq : ν.map (windowEvalVec (fun i => (t i).val)) = L :=
      tendsto_nhds_unique (tendsto_map_windowEvalVec (W ∘ φ) ν hν _ hcont)
        (hL.comp hφ.tendsto_atTop)
    rw [heq]
    exact hL
  refine ⟨ν, hW, S, hS, Set.mem_insert _ _, ?_⟩
  intro m t ht0 ht htS
  obtain ⟨L, hchar, hL⟩ := halfWindow_fdd P ζ c hm hi hd hexp hT (m := m) ht0 ht
  refine ⟨L, hchar, ?_⟩
  have h1 := tendsto_map_windowEvalVec W ν hW (fun i : Fin m => t (i.val + 1))
    (fun i hi => hcontS _ (htS i) hi)
  have := tendsto_nhds_unique h1 hL
  rw [← ProbabilityMeasure.toMeasure_map] 
  exact congrArg (fun p : ProbabilityMeasure (Fin m → ℝ) => (p : Measure (Fin m → ℝ))) this

theorem cumulativeSum_apply' {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (cumulativeSum (k := m) z).ofLp i = ∑ j ∈ Finset.Iic i, z.ofLp j := by
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)
  have he (y : Fin m → ℝ) (i : Fin m) : (e.symm y) i = y i := by
    change e (e.symm y) i = y i
    rw [e.apply_symm_apply]
  change (e.symm
    ((ContinuousLinearMap.pi fun r =>
      ∑ j ∈ Finset.Iic r,
        ContinuousLinearMap.proj (ι := Fin m) (φ := fun _ : Fin m => ℝ) j)
      (e z))) i = _
  rw [he]
  simp only [ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.proj_apply]
  exact Finset.sum_congr rfl fun j hj => rfl

/-- The increments of the cumulative sum recover the vector. -/
theorem cumulativeSum_increment {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (cumulativeSum (k := m) z).ofLp j -
        (if h : j.val = 0 then 0 else (cumulativeSum (k := m) z).ofLp ⟨j.val - 1, by omega⟩) =
      z.ofLp j := by
  rw [cumulativeSum_apply']
  split_ifs with h
  · have : Finset.Iic j = {j} := by
      ext a
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_iff_val_le_val]
      constructor
      · intro ha; exact Fin.ext (by omega)
      · intro ha; rw [ha]
    rw [this]; simp
  · rw [cumulativeSum_apply']
    have : Finset.Iic j = insert j (Finset.Iic (⟨j.val - 1, by omega⟩ : Fin m)) := by
      ext a
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val]
      constructor
      · intro ha
        by_cases h' : a.val = j.val
        · exact Or.inl (Fin.ext h')
        · exact Or.inr (by omega)
      · rintro (ha | ha)
        · rw [ha]
        · change a.val ≤ j.val - 1 at ha; omega
    rw [this, Finset.sum_insert (by simp [Fin.le_iff_val_le_val]; omega)]
    ring

/-- Characteristic function of the "increments" of a window path against the law of the
cumulative-sum vector. -/
theorem windowFdd_integral {T : ℝ} {hT : 0 < T} (ν : Measure (J1WindowD T hT)) {m : ℕ}
    (q : ℕ → J1Window T) (L : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)))
    (hL : ν.map (windowEvalVec (fun i : Fin m => q (i.val + 1))) =
      (((L.map (cumulativeSum (k := m))).map WithLp.ofLp : ProbabilityMeasure (Fin m → ℝ)) :
        Measure (Fin m → ℝ)))
    (u : Fin m → ℝ) :
    ∫ x, Complex.exp (((∑ j : Fin m, u j * (x.path.1 (q (j.val + 1)) -
        (if j.val = 0 then 0 else x.path.1 (q j.val))) : ℝ) : ℂ) * Complex.I) ∂ν =
      charFun (L : Measure (EuclideanSpace ℝ (Fin m))) (WithLp.toLp 2 u) := by
  let G : (Fin m → ℝ) → ℂ := fun y => Complex.exp (((∑ j : Fin m, u j * (y j -
    (if h : j.val = 0 then 0 else y ⟨j.val - 1, by omega⟩)) : ℝ) : ℂ) * Complex.I)
  have hG : Continuous G := by
    have : ∀ j : Fin m, Continuous (fun y : Fin m → ℝ => u j * (y j -
        (if h : j.val = 0 then 0 else y ⟨j.val - 1, by omega⟩))) := by
      intro j
      by_cases h : j.val = 0
      · simp only [h, dite_true]; fun_prop
      · simp only [h, dite_false]; fun_prop
    unfold G
    fun_prop
  have hF : (fun x : J1WindowD T hT => Complex.exp (((∑ j : Fin m, u j * (x.path.1 (q (j.val + 1)) -
        (if j.val = 0 then 0 else x.path.1 (q j.val))) : ℝ) : ℂ) * Complex.I)) =
      G ∘ windowEvalVec (fun i : Fin m => q (i.val + 1)) := by
    funext x
    simp only [Function.comp_apply, G, windowEvalVec]
    congr 3
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    by_cases h : j.val = 0
    · simp [h]
    · simp only [h, dite_false, ite_false]
      have : (j.val - 1) + 1 = j.val := by omega
      rw [this]
  rw [hF, Function.comp_def, ← integral_map (measurable_windowEvalVec _).aemeasurable
    hG.aestronglyMeasurable, hL]
  have hmap : (((L.map (cumulativeSum (k := m))).map WithLp.ofLp : ProbabilityMeasure (Fin m → ℝ)) :
      Measure (Fin m → ℝ)) = (L : Measure _).map ((WithLp.ofLp : EuclideanSpace ℝ (Fin m) → _) ∘
        (cumulativeSum (k := m))) := by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ)).measurable
        (cumulativeSum (k := m)).continuous.measurable]
  rw [hmap, integral_map (by fun_prop : Measurable ((WithLp.ofLp : EuclideanSpace ℝ (Fin m) → _) ∘
        (cumulativeSum (k := m)))).aemeasurable hG.aestronglyMeasurable, charFun_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, G]
  congr 2
  have : ∀ j : Fin m, u j * ((cumulativeSum (k := m) z).ofLp j -
      (if h : j.val = 0 then 0 else (cumulativeSum (k := m) z).ofLp ⟨j.val - 1, by omega⟩)) =
        u j * z.ofLp j := fun j => by rw [cumulativeSum_increment]
  rw [Finset.sum_congr rfl fun j _ => this j]
  simp [PiLp.inner_apply]

/-- A pointwise limit of random variables whose characteristic functions tend to `1` is
almost surely `0`. -/
theorem ae_eq_zero_of_tendsto_charFun {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (D : ℕ → X → ℝ) (J : X → ℝ) (hD : ∀ k, Measurable (D k))
    (hDJ : ∀ x, Tendsto (fun k => D k x) atTop (𝓝 (J x)))
    (hchar : ∀ u : ℝ, Tendsto (fun k => ∫ x, Complex.exp ((u : ℂ) * (D k x : ℂ) * Complex.I) ∂ν)
      atTop (𝓝 1)) :
    ∀ᵐ x ∂ν, J x = 0 := by
  have hJ : Measurable J := measurable_of_tendsto_metrizable hD (tendsto_pi_nhds.2 hDJ)
  have hlim : ∀ u : ℝ, charFun (ν.map J) u = 1 := by
    intro u
    rw [charFun_apply_real, integral_map hJ.aemeasurable (by fun_prop)]
    refine tendsto_nhds_unique ?_ (hchar u)
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · intro k
      exact (by fun_prop : Measurable fun x =>
        Complex.exp ((u : ℂ) * (D k x : ℂ) * Complex.I)).aestronglyMeasurable
    · exact integrable_const _
    · intro k
      refine Filter.Eventually.of_forall fun x => ?_
      have : (u : ℂ) * (D k x : ℂ) = ((u * D k x : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    · refine Filter.Eventually.of_forall fun x => ?_
      have h1 := ((hDJ x).const_mul u)
      have h2 : Continuous fun r : ℝ => Complex.exp ((u : ℂ) * (r : ℂ) * Complex.I) := by fun_prop
      exact (h2.tendsto _).comp (hDJ x)
  have hmap : ν.map J = Measure.dirac 0 := by
    apply Measure.ext_of_charFun
    funext u
    rw [hlim u]
    simp
  have h0 : (ν.map J) {y | y ≠ 0} = 0 := by rw [hmap]; simp
  have h1 : MeasurableSet {y : ℝ | y ≠ 0} := (measurableSet_singleton 0).compl
  rw [Measure.map_apply hJ h1] at h0
  rw [ae_iff]
  simpa using h0

/-- A co-countable set of window times meets every nondegenerate open interval of the window. -/
theorem exists_mem_of_compl_countable {T : ℝ} {S : Set (J1Window T)} (hS : Sᶜ.Countable)
    {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ T) :
    ∃ s : J1Window T, s ∈ S ∧ a < (s : ℝ) ∧ (s : ℝ) < b := by
  have hC : (Subtype.val '' Sᶜ : Set ℝ).Countable := hS.image _
  have hd := hC.dense_compl ℝ
  obtain ⟨r, hrC, hr⟩ := hd.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hab)
  have hr0 : 0 ≤ r := ha.trans hr.1.le
  have hrT : r ≤ T := hr.2.le.trans hb
  refine ⟨⟨r, hr0, hrT⟩, ?_, hr.1, hr.2⟩
  by_contra hns
  exact hrC ⟨_, hns, rfl⟩

/-- Time sequence `0, b, b, …`. -/
def seqOne {T : ℝ} (z b : J1Window T) : ℕ → J1Window T := fun i => if i = 0 then z else b

/-- Time sequence `0, a, b, b, …`. -/
def seqTwo {T : ℝ} (z a b : J1Window T) : ℕ → J1Window T :=
  fun i => if i = 0 then z else if i = 1 then a else b

theorem monotone_seqOne {T : ℝ} {z b : J1Window T} (h : z ≤ b) : Monotone (seqOne z b) := by
  intro i j hij
  unfold seqOne
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · simp [hi, hj]
    · simp [hi, hj, h]
  · have hj : j ≠ 0 := by omega
    simp [hi, hj]

theorem monotone_seqTwo {T : ℝ} {z a b : J1Window T} (h1 : z ≤ a) (h2 : a ≤ b) :
    Monotone (seqTwo z a b) := by
  intro i j hij
  unfold seqTwo
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;> by_cases hi1 : i = 1 <;>
    by_cases hj1 : j = 1 <;> simp [hi0, hj0, hi1, hj1, h1, h2, h1.trans h2] <;> omega

theorem psiKappa_zero (κ : ℂ) : psiKappa κ 0 = 0 := by
  simp [psiKappa]

section Marginals

variable {c : ℝ} {T : ℝ} {hT : 0 < T} {ν : Measure (J1WindowD T hT)} {S : Set (J1Window T)}

/-- The one-time marginal at a time `b ∈ S` of a window limit: `x(b)` has characteristic function
`exp (-b ψ_κ(u))`, up to the value `x(0)`, which is subtracted. -/
theorem WindowFdd.integral_one (h : WindowFdd c ν S) {b : J1Window T} (hb : b ∈ S) (u : ℝ) :
    ∫ x, Complex.exp ((u : ℂ) * (x.path.1 b : ℂ) * Complex.I) ∂ν =
      Complex.exp (-(((b : ℝ) : ℂ) * psiKappa (tailKappa c) u)) := by
  let z : J1Window T := ⟨0, le_rfl, hT.le⟩
  have hzb : z ≤ b := b.property.1
  obtain ⟨L, hchar, hL⟩ := h 1 (seqOne z b) rfl (monotone_seqOne hzb) (fun i => by
    simpa [seqOne] using hb)
  have := windowFdd_integral ν (seqOne z b) L hL (fun _ => u)
  rw [hchar] at this
  simp only [Fin.sum_univ_one, Fin.prod_univ_one, seqOne] at this
  have hz0 : ((z : J1Window T) : ℝ) = 0 := rfl
  simpa [hz0] using this

theorem WindowFdd.integral_two (h : WindowFdd c ν S) {a b : J1Window T} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≤ b) (u : ℝ) :
    ∫ x, Complex.exp ((u : ℂ) * ((x.path.1 b - x.path.1 a : ℝ) : ℂ) * Complex.I) ∂ν =
      Complex.exp (-((((b : ℝ) - (a : ℝ) : ℝ) : ℂ) * psiKappa (tailKappa c) u)) := by
  let z : J1Window T := ⟨0, le_rfl, hT.le⟩
  have hza : z ≤ a := a.property.1
  obtain ⟨L, hchar, hL⟩ := h 2 (seqTwo z a b) rfl (monotone_seqTwo hza hab) (fun i => by
    fin_cases i <;> simp [seqTwo, ha, hb])
  have := windowFdd_integral ν (seqTwo z a b) L hL (fun j => if j.val = 0 then 0 else u)
  rw [hchar] at this
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, seqTwo] at this
  simpa [psiKappa_zero] using this

end Marginals

section Continuity

variable {c : ℝ} {T : ℝ} {hT : 0 < T} {ν : Measure (J1WindowD T hT)} {S : Set (J1Window T)}

private theorem tendsto_exp_neg_mul_psi (ψ : ℂ) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun k => Complex.exp (-((e k : ℂ) * ψ))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k => -((e k : ℂ) * ψ)) atTop (𝓝 0) := by
    have := ((Complex.continuous_ofReal.tendsto 0).comp he).mul_const ψ |>.neg
    simpa using this
  have := (Complex.continuous_exp.tendsto 0).comp h1
  simpa [Function.comp_def] using this

/-- The window limit vanishes at time `0` almost surely. -/
theorem WindowFdd.ae_zero (h : WindowFdd c ν S) (hS : Sᶜ.Countable) [IsProbabilityMeasure ν] :
    ∀ᵐ x ∂ν, x.path.1 ⟨0, le_rfl, hT.le⟩ = 0 := by
  let z : J1Window T := ⟨0, le_rfl, hT.le⟩
  have hex : ∀ k : ℕ, ∃ s : J1Window T, s ∈ S ∧ 0 < (s : ℝ) ∧ (s : ℝ) < min T (1 / ((k : ℝ) + 1)) :=
    fun k => by
      obtain ⟨s, hs, h1, h2⟩ := exists_mem_of_compl_countable hS (a := 0)
        (b := min T (1 / ((k : ℝ) + 1))) (lt_min hT (by positivity)) le_rfl (min_le_left _ _)
      exact ⟨s, hs, h1, h2⟩
  choose b hbS hb0 hb1 using hex
  have hbz : Tendsto (fun k => (b k : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => (hb0 k).le) (fun k => ((hb1 k).trans_le (min_le_right _ _)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hbn : Tendsto b atTop (𝓝[>] z) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_subtype_rng.2 hbz, Filter.Eventually.of_forall fun k => ?_⟩
    exact hb0 k
  refine ae_eq_zero_of_tendsto_charFun ν (fun k x => x.path.1 (b k)) (fun x => x.path.1 z)
    (fun k => measurable_j1WindowD_eval hT (b k)) (fun x => ?_) (fun u => ?_)
  · exact (x.path.2.isRightContinuous z).tendsto.comp hbn
  · simp_rw [h.integral_one (hbS _) u]
    exact tendsto_exp_neg_mul_psi _ _ hbz

end Continuity

section Continuity2

variable {c : ℝ} {T : ℝ} {hT : 0 < T} {ν : Measure (J1WindowD T hT)} {S : Set (J1Window T)}

/-- Stochastic continuity: a window limit with the fdd structure on a co-countable set has no
fixed discontinuity at any time `t < T`. -/
theorem WindowFdd.mem_continuityTimes (h : WindowFdd c ν S) (hS : Sᶜ.Countable)
    [IsProbabilityMeasure ν] (t : J1Window T) (htT : (t : ℝ) < T) :
    t ∈ continuityTimes ν := by
  by_cases ht0 : (t : ℝ) = 0
  · have : t = ⟨0, le_rfl, hT.le⟩ := Subtype.ext ht0
    rw [this]
    exact zero_mem_continuityTimes ν
  have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
  have hexa : ∀ k : ℕ, ∃ s : J1Window T, s ∈ S ∧ max 0 ((t : ℝ) - 1 / ((k : ℝ) + 1)) < (s : ℝ) ∧
      (s : ℝ) < t := fun k => by
    obtain ⟨s, hs, h1, h2⟩ := exists_mem_of_compl_countable hS
      (a := max 0 ((t : ℝ) - 1 / ((k : ℝ) + 1))) (b := t)
      (max_lt htpos (by have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                        linarith)) (le_max_left _ _) t.property.2
    exact ⟨s, hs, h1, h2⟩
  have hexb : ∀ k : ℕ, ∃ s : J1Window T, s ∈ S ∧ (t : ℝ) < (s : ℝ) ∧
      (s : ℝ) < min T ((t : ℝ) + 1 / ((k : ℝ) + 1)) := fun k => by
    obtain ⟨s, hs, h1, h2⟩ := exists_mem_of_compl_countable hS (a := t)
      (b := min T ((t : ℝ) + 1 / ((k : ℝ) + 1))) (lt_min htT (by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith)) t.property.1 (min_le_left _ _)
    exact ⟨s, hs, h1, h2⟩
  choose a haS ha1 ha2 using hexa
  choose b hbS hb1 hb2 using hexb
  have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have haR : Tendsto (fun k => (a k : ℝ)) atTop (𝓝 (t : ℝ)) := by
    have hlow : Tendsto (fun k : ℕ => (t : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (t : ℝ))).sub hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun k => ((le_max_right _ _).trans (ha1 k).le)) (fun k => (ha2 k).le)
  have hbR : Tendsto (fun k => (b k : ℝ)) atTop (𝓝 (t : ℝ)) := by
    have hhigh : Tendsto (fun k : ℕ => (t : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (t : ℝ))).add hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhigh
      (fun k => (hb1 k).le) (fun k => ((hb2 k).le.trans (min_le_right _ _)))
  have han : Tendsto a atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.2 haR, Filter.Eventually.of_forall ha2⟩
  have hbn : Tendsto b atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.2 hbR, Filter.Eventually.of_forall hb1⟩
  have hdiff : Tendsto (fun k => (b k : ℝ) - (a k : ℝ)) atTop (𝓝 0) := by
    simpa using hbR.sub haR
  have hab : ∀ k, a k ≤ b k := fun k => ((ha2 k).trans (hb1 k)).le
  have hae : ∀ᵐ x ∂ν, x.path.1 t - x.path.1.leftLim t = 0 := by
    have := ae_eq_zero_of_tendsto_charFun ν (fun k x => x.path.1 (b k) - x.path.1 (a k))
      (fun x => x.path.1 t - x.path.1.leftLim t)
      (fun k => (measurable_j1WindowD_eval hT (b k)).sub (measurable_j1WindowD_eval hT (a k)))
      (fun x => ((x.path.2.isRightContinuous t).tendsto.comp hbn).sub
        ((x.path.2.tendsto_nhdsLT_leftLim t).comp han)) (fun u => by
        simp_rw [h.integral_two (haS _) (hbS _) (hab _) u]
        exact tendsto_exp_neg_mul_psi _ _ hdiff)
    exact this
  change ∀ᵐ x ∂ν, ContinuousAt x.path.1 t
  filter_upwards [hae] with x hx
  refine (cadlag_continuousAt_iff_j1WindowJump_eq_zero x t).mpr ?_
  simp [j1WindowJump, ht0, hx]

end Continuity2

section Assembly

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Weak convergence of the window laws is convergence in distribution of the windows. -/
theorem tendstoInDistribution_halfWindow (P : Measure Ω) [IsProbabilityMeasure P]
    (ζ : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (ζ j)) {T : ℝ} (hT : 0 < T)
    (ν : ProbabilityMeasure (J1WindowD T hT))
    (h : Tendsto (fun n : ℕ => halfWindowLaw P ζ n hT) atTop (𝓝 ν)) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => scaledPartialSumWindow ζ (3 / 2) n hT ω) atTop
      (id : J1WindowD T hT → J1WindowD T hT) (fun _ => P) (ν : Measure (J1WindowD T hT)) where
  forall_aemeasurable n := (measurable_scaledPartialSumWindow ζ hm (3 / 2) n hT).aemeasurable
  aemeasurable_limit := measurable_id.aemeasurable
  tendsto := by
    have hid : (⟨(ν : Measure (J1WindowD T hT)).map id, inferInstance⟩ :
        ProbabilityMeasure (J1WindowD T hT)) = ν := Subtype.ext Measure.map_id
    rw [hid]
    exact h

end Assembly

section Assembly2

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The half-line window limit: existence, the fdd structure at all times, `x(0) = 0` a.s.,
and stochastic continuity at every time. -/
theorem halfWindow_limit (P : Measure Ω) [IsProbabilityMeasure P]
    (ζ : ℕ → Ω → ℝ) (c : ℝ) (hm : ∀ j, Measurable (ζ j)) (hi : iIndepFun ζ P)
    (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    (hexp : (fun t : ℝ => charFun (P.map (ζ 0)) t -
        (1 - (if 0 ≤ t then tailKappa c else star (tailKappa c)) * ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)))
      =o[𝓝 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ))
    {T : ℝ} (hT : 0 < T)
    (htight : IsTightMeasureSet
      (Set.range fun n : ℕ => P.map (scaledPartialSumWindow ζ (3 / 2) n hT))) :
    ∃ ν : ProbabilityMeasure (J1WindowD T hT),
      Tendsto (fun n : ℕ => halfWindowLaw P ζ n hT) atTop (𝓝 ν) ∧
      WindowFdd c (ν : Measure (J1WindowD T hT)) Set.univ ∧
      (∀ᵐ x ∂(ν : Measure (J1WindowD T hT)), x.path.1 ⟨0, le_rfl, hT.le⟩ = 0) ∧
      ∀ t : J1Window T, (t : ℝ) < T → t ∈ continuityTimes (ν : Measure (J1WindowD T hT)) := by
  obtain ⟨ν, hW, S, hS, -, hF⟩ := halfWindow_limit_exists P ζ c hm hi hd hexp hT htight
  have hcont := fun t ht => hF.mem_continuityTimes hS t ht
  refine ⟨ν, hW, ?_, hF.ae_zero hS, hcont⟩
  intro m t ht0 ht _
  obtain ⟨L, hchar, hL⟩ := halfWindow_fdd P ζ c hm hi hd hexp hT (m := m) ht0 ht
  refine ⟨L, hchar, ?_⟩
  have h1 := tendsto_map_windowEvalVec _ ν hW (fun i : Fin m => t (i.val + 1))
    (fun i hi => hcont _ hi)
  have := tendsto_nhds_unique h1 hL
  exact congrArg (fun p : ProbabilityMeasure (Fin m → ℝ) => (p : Measure (Fin m → ℝ))) this

end Assembly2

section Uniqueness

variable {c : ℝ} {T : ℝ} {hT : 0 < T}

/-- Partition characteristic function of a window limit at arbitrary monotone times, from the fdd
structure and `x(0) = 0` almost surely. -/
theorem WindowFdd.integral_partition {ν : Measure (J1WindowD T hT)} (h : WindowFdd c ν Set.univ)
    (h0 : ∀ᵐ x ∂ν, x.path.1 ⟨0, le_rfl, hT.le⟩ = 0) (m : ℕ) (t : ℕ → J1Window T)
    (ht0 : (t 0 : ℝ) = 0) (ht : Monotone t) (u : Fin m → ℝ) :
    ∫ x, Complex.exp (Complex.I * ((∑ j : Fin m,
        u j * (x.path.1 (t (j.val + 1)) - x.path.1 (t j.val)) : ℝ) : ℂ)) ∂ν =
      ∏ j : Fin m, Complex.exp
        (-((((t (j.val + 1) : ℝ) - (t j.val : ℝ) : ℝ) : ℂ) * psiKappa (tailKappa c) (u j))) := by
  obtain ⟨L, hchar, hL⟩ := h m t ht0 ht (fun _ => Set.mem_univ _)
  have := windowFdd_integral ν t L hL u
  rw [hchar] at this
  rw [← this]
  have htz : t 0 = ⟨0, le_rfl, hT.le⟩ := Subtype.ext ht0
  refine integral_congr_ae ?_
  filter_upwards [h0] with x hx
  rw [mul_comm]
  congr 3
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val = 0
  · simp [hj, htz, hx]
  · simp [hj]

/-- Two probability measures on the window carrier with the fdd structure at all times coincide. -/
theorem WindowFdd.eq_of_windowFdd {ν₁ ν₂ : Measure (J1WindowD T hT)}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : WindowFdd c ν₁ Set.univ) (h₂ : WindowFdd c ν₂ Set.univ) : ν₁ = ν₂ := by
  classical
  have htuple : ∀ {ι : Type} [Finite ι] (t : ι → J1Window T),
      ν₁.map (windowEvalVec t) = ν₂.map (windowEvalVec t) := by
    intro ι _ t
    have := Fintype.ofFinite ι
    obtain ⟨m, q, r, hq0, hqmono, hr⟩ := exists_monotone_enum hT t
    obtain ⟨L₁, hc₁, hL₁⟩ := h₁ m q hq0 hqmono (fun _ => Set.mem_univ _)
    obtain ⟨L₂, hc₂, hL₂⟩ := h₂ m q hq0 hqmono (fun _ => Set.mem_univ _)
    have hL : L₁ = L₂ := by
      apply ProbabilityMeasure.toMeasure_injective
      apply Measure.ext_of_charFun
      funext θ
      rw [hc₁, hc₂]
    let p : (Fin m → ℝ) → ι → ℝ := fun v i => v (r i)
    have hp : Continuous p := continuous_pi fun i => continuous_apply (r i)
    have heq (ν : Measure (J1WindowD T hT)) :
        (ν.map (windowEvalVec (fun i : Fin m => q (i.val + 1)))).map p =
          ν.map (windowEvalVec t) := by
      rw [Measure.map_map hp.measurable (measurable_windowEvalVec _)]
      congr 1
      funext x i
      change x.path.1 (q ((r i).val + 1)) = x.path.1 (t i)
      rw [hr]
    rw [← heq ν₁, ← heq ν₂, hL₁, hL₂, hL]
  obtain ⟨D₀, hD₀c, hD₀d⟩ := TopologicalSpace.exists_countable_dense (J1Window T)
  let endpoint : J1Window T := ⟨T, hT.le, le_rfl⟩
  let D : Set (J1Window T) := insert endpoint D₀
  refine measure_ext_of_fdd' hT D (hD₀d.mono (Set.subset_insert _ _)) (hD₀c.insert _)
    (Set.mem_insert _ _) ν₁ ν₂ ?_
  intro I A hA
  have key : ∀ ν : Measure (J1WindowD T hT),
      ν ((fun x : J1WindowD T hT => fun t : D => x.path.1 t.val) ⁻¹' MeasureTheory.cylinder I A) =
        ν.map (windowEvalVec (fun i : I => (i : D).val)) A := by
    intro ν
    rw [Measure.map_apply (measurable_windowEvalVec _) hA]
    rfl
  rw [key ν₁, key ν₂, htuple]

end Uniqueness

section Pair

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- Window laws converge, and the limit depends only on the constant `c` (pairwise statement,
`hexp`/tightness form).  Both sequences converge to **one** `ν`; `ν` vanishes at time `0`, has no
fixed discontinuity at any time `t < T`, and has the partition characteristic function
`∏ j, exp (-(t (j+1) - t j) ψ_κ(u j))`, `κ = tailKappa c`, at **all** monotone times. -/
theorem halfWindow_tendsto_pair
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (ζ₁ : ℕ → Ω₁ → ℝ) (ζ₂ : ℕ → Ω₂ → ℝ) (c : ℝ)
    (hm₁ : ∀ j, Measurable (ζ₁ j)) (hi₁ : iIndepFun ζ₁ P₁)
    (hd₁ : ∀ j, IdentDistrib (ζ₁ j) (ζ₁ 0) P₁ P₁)
    (hexp₁ : (fun t : ℝ => charFun (P₁.map (ζ₁ 0)) t -
        (1 - (if 0 ≤ t then tailKappa c else star (tailKappa c)) * ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)))
      =o[𝓝 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ))
    (hm₂ : ∀ j, Measurable (ζ₂ j)) (hi₂ : iIndepFun ζ₂ P₂)
    (hd₂ : ∀ j, IdentDistrib (ζ₂ j) (ζ₂ 0) P₂ P₂)
    (hexp₂ : (fun t : ℝ => charFun (P₂.map (ζ₂ 0)) t -
        (1 - (if 0 ≤ t then tailKappa c else star (tailKappa c)) * ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)))
      =o[𝓝 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ))
    {T : ℝ} (hT : 0 < T)
    (htight₁ : IsTightMeasureSet (Set.range fun n : ℕ =>
      P₁.map (scaledPartialSumWindow ζ₁ (3 / 2) n hT)))
    (htight₂ : IsTightMeasureSet (Set.range fun n : ℕ =>
      P₂.map (scaledPartialSumWindow ζ₂ (3 / 2) n hT))) :
    ∃ ν : ProbabilityMeasure (J1WindowD T hT),
      TendstoInDistribution (fun (n : ℕ) (ω : Ω₁) => scaledPartialSumWindow ζ₁ (3 / 2) n hT ω)
        atTop (id : J1WindowD T hT → J1WindowD T hT) (fun _ => P₁)
        (ν : Measure (J1WindowD T hT)) ∧
      TendstoInDistribution (fun (n : ℕ) (ω : Ω₂) => scaledPartialSumWindow ζ₂ (3 / 2) n hT ω)
        atTop (id : J1WindowD T hT → J1WindowD T hT) (fun _ => P₂)
        (ν : Measure (J1WindowD T hT)) ∧
      (∀ᵐ x ∂(ν : Measure (J1WindowD T hT)), x.path.1 ⟨0, le_rfl, hT.le⟩ = 0) ∧
      (∀ t : J1Window T, (t : ℝ) < T →
        (ν : Measure (J1WindowD T hT)) {x | ¬ ContinuousAt x.path.1 t} = 0) ∧
      ∀ (m : ℕ) (t : ℕ → J1Window T), (t 0 : ℝ) = 0 → Monotone t → ∀ u : Fin m → ℝ,
        ∫ x, Complex.exp (Complex.I * ((∑ j : Fin m,
            u j * (x.path.1 (t (j.val + 1)) - x.path.1 (t j.val)) : ℝ) : ℂ))
            ∂(ν : Measure (J1WindowD T hT)) =
          ∏ j : Fin m, Complex.exp
            (-((((t (j.val + 1) : ℝ) - (t j.val : ℝ) : ℝ) : ℂ) *
              psiKappa (tailKappa c) (u j)) ) := by
  obtain ⟨ν₁, hW₁, hF₁, hz₁, hc₁⟩ := halfWindow_limit P₁ ζ₁ c hm₁ hi₁ hd₁ hexp₁ hT htight₁
  obtain ⟨ν₂, hW₂, hF₂, -, -⟩ := halfWindow_limit P₂ ζ₂ c hm₂ hi₂ hd₂ hexp₂ hT htight₂
  have hν : ν₁ = ν₂ := ProbabilityMeasure.toMeasure_injective
    (WindowFdd.eq_of_windowFdd hF₁ hF₂)
  subst hν
  refine ⟨ν₁, tendstoInDistribution_halfWindow P₁ ζ₁ hm₁ hT ν₁ hW₁,
    tendstoInDistribution_halfWindow P₂ ζ₂ hm₂ hT ν₁ hW₂, hz₁, fun t ht => hc₁ t ht,
    fun m t ht0 ht u => hF₁.integral_partition hz₁ m t ht0 ht u⟩

/-- The pair theorem from the tail hypotheses (`hexp` and tightness derived from
`charFun_expansion_of_tails` and `halfWindow_tight`). -/
theorem halfWindow_tendsto_pair_of_tails
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (ζ₁ : ℕ → Ω₁ → ℝ) (ζ₂ : ℕ → Ω₂ → ℝ) (c : ℝ) (hc : 0 < c)
    (hm₁ : ∀ j, Measurable (ζ₁ j)) (hi₁ : iIndepFun ζ₁ P₁)
    (hd₁ : ∀ j, IdentDistrib (ζ₁ j) (ζ₁ 0) P₁ P₁)
    (hint₁ : Integrable (ζ₁ 0) P₁) (hmean₁ : ∫ ω, ζ₁ 0 ω ∂P₁ = 0)
    (hup₁ : (fun x : ℝ => P₁.real {ω | x ≤ ζ₁ 0 ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow₁ : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P₁.real {ω | ζ₁ 0 ω ≤ -x} ≤ C * Real.exp (-(c₁ * x)))
    (hm₂ : ∀ j, Measurable (ζ₂ j)) (hi₂ : iIndepFun ζ₂ P₂)
    (hd₂ : ∀ j, IdentDistrib (ζ₂ j) (ζ₂ 0) P₂ P₂)
    (hint₂ : Integrable (ζ₂ 0) P₂) (hmean₂ : ∫ ω, ζ₂ 0 ω ∂P₂ = 0)
    (hup₂ : (fun x : ℝ => P₂.real {ω | x ≤ ζ₂ 0 ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow₂ : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P₂.real {ω | ζ₂ 0 ω ≤ -x} ≤ C * Real.exp (-(c₁ * x)))
    {T : ℝ} (hT : 0 < T) :
    ∃ ν : ProbabilityMeasure (J1WindowD T hT),
      TendstoInDistribution (fun (n : ℕ) (ω : Ω₁) => scaledPartialSumWindow ζ₁ (3 / 2) n hT ω)
        atTop (id : J1WindowD T hT → J1WindowD T hT) (fun _ => P₁)
        (ν : Measure (J1WindowD T hT)) ∧
      TendstoInDistribution (fun (n : ℕ) (ω : Ω₂) => scaledPartialSumWindow ζ₂ (3 / 2) n hT ω)
        atTop (id : J1WindowD T hT → J1WindowD T hT) (fun _ => P₂)
        (ν : Measure (J1WindowD T hT)) ∧
      (∀ᵐ x ∂(ν : Measure (J1WindowD T hT)), x.path.1 ⟨0, le_rfl, hT.le⟩ = 0) ∧
      (∀ t : J1Window T, (t : ℝ) < T →
        (ν : Measure (J1WindowD T hT)) {x | ¬ ContinuousAt x.path.1 t} = 0) ∧
      ∀ (m : ℕ) (t : ℕ → J1Window T), (t 0 : ℝ) = 0 → Monotone t → ∀ u : Fin m → ℝ,
        ∫ x, Complex.exp (Complex.I * ((∑ j : Fin m,
            u j * (x.path.1 (t (j.val + 1)) - x.path.1 (t j.val)) : ℝ) : ℂ))
            ∂(ν : Measure (J1WindowD T hT)) =
          ∏ j : Fin m, Complex.exp
            (-((((t (j.val + 1) : ℝ) - (t j.val : ℝ) : ℝ) : ℂ) *
              psiKappa (tailKappa c) (u j))) :=
  halfWindow_tendsto_pair P₁ P₂ ζ₁ ζ₂ c hm₁ hi₁ hd₁
    (charFun_expansion_of_tails P₁ (ζ₁ 0) (hm₁ 0) hint₁ hmean₁ c hc hup₁ hlow₁)
    hm₂ hi₂ hd₂
    (charFun_expansion_of_tails P₂ (ζ₂ 0) (hm₂ 0) hint₂ hmean₂ c hc hup₂ hlow₂) hT
    (halfWindow_tight P₁ ζ₁ c hm₁ hi₁ hd₁ hint₁ hmean₁ hup₁ hlow₁ hT)
    (halfWindow_tight P₂ ζ₂ c hm₂ hi₂ hd₂ hint₂ hmean₂ hup₂ hlow₂ hT)

end Pair

end
end
end DirectedUST.Infrastructure.HeavyTail
