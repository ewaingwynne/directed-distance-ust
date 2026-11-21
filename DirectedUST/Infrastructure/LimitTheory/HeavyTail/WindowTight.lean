module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.TailExpansion
public import DirectedDistances.Probability.ScaledWindowModulusGtOne
public import DirectedDistances.Probability.SkewedStableProcessFdd
public import DirectedDistances.Probability.SkorokhodJ1WindowConvergence
public import DirectedDistances.Probability.SkorokhodJ1WindowContinuityTimes
public import DirectedDistances.Probability.SkorokhodJ1WindowCylinder
public import DirectedDistances.Probability.SkorokhodJ1WindowBorel

/-!
# Heavy-tailed FCLT: window tightness and finite-dimensional convergence (packet F3, part 1)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`,
§3.2 F3; AUTO-14).  For i.i.d. centered `ζ j` with upper tail `c x^{-3/2}` and exponential lower
tail, the half-line scaled windows `scaledPartialSumWindow ζ (3/2) n hT` on `[0, T]`:

* `halfWindow_tight`: their laws are tight (from `powerTailBound_of_tails` and DLQG1);
* `halfWindow_fdd`: for monotone times `t 0 = 0 ≤ t 1 ≤ ⋯` the window laws evaluated at
  `t 1, …, t m` converge to the cumulative sum of a vector with characteristic function
  `θ ↦ ∏ i, exp (-(t (i+1) - t i) ψ_κ(θ i))`, `κ = tailKappa c` (explicitly in terms of
  `psiKappa`);
* `halfWindow_tendsto_eval`: the same convergence at an arbitrary finite tuple of times.
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics
open DirectedDistances.Probability
open scoped Topology

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- B1a: tightness of the half-line scaled windows from the tail hypotheses. -/
theorem halfWindow_tight (P : Measure Ω) [IsProbabilityMeasure P]
    (ζ : ℕ → Ω → ℝ) (c : ℝ) (hm : ∀ j, Measurable (ζ j)) (hi : iIndepFun ζ P)
    (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    (hint : Integrable (ζ 0) P) (hmean : ∫ ω, ζ 0 ω ∂P = 0)
    (hup : (fun x : ℝ => P.real {ω | x ≤ ζ 0 ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P.real {ω | ζ 0 ω ≤ -x} ≤ C * Real.exp (-(c₁ * x)))
    {T : ℝ} (hT : 0 < T) :
    IsTightMeasureSet (Set.range fun n : ℕ => P.map (scaledPartialSumWindow ζ (3 / 2) n hT)) := by
  obtain ⟨C, hC, htail⟩ := powerTailBound_of_tails P (ζ 0) (hm 0) c hup hlow
  exact scaledPartialSumWindow_isTight_gt_one P ζ hm hi hd (by norm_num) (by norm_num) hC htail
    hint hmean hT

/-- The law of the half-line scaled window, as a probability measure on the window carrier. -/
def halfWindowLaw (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ)
    (n : ℕ) {T : ℝ} (hT : 0 < T) :
    ProbabilityMeasure (J1WindowD T hT) :=
  ⟨P.map (scaledPartialSumWindow ζ (3 / 2) n hT),
    inferInstance⟩

theorem halfWindowLaw_coe (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ)
    (n : ℕ) {T : ℝ} (hT : 0 < T) :
    (halfWindowLaw P ζ n hT : Measure (J1WindowD T hT)) =
      P.map (scaledPartialSumWindow ζ (3 / 2) n hT) := rfl

theorem halfWindowLaw_map_eval (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ)
    (hm : ∀ j, Measurable (ζ j)) (n : ℕ) {T : ℝ} (hT : 0 < T) {ι : Type*}
    (t : ι → J1Window T) :
    ((halfWindowLaw P ζ n hT).map (windowEvalVec t) : Measure (ι → ℝ)) =
      P.map (fun ω i => ((n + 1 : ℕ) : ℝ) ^ (-(1 / (3 / 2 : ℝ))) *
        partialSumZ ζ ω ⌊((n + 1 : ℕ) : ℝ) * (t i : ℝ)⌋) := by
  rw [ProbabilityMeasure.toMeasure_map _,
    halfWindowLaw_coe, Measure.map_map (measurable_windowEvalVec t)
      (measurable_scaledPartialSumWindow ζ hm (3 / 2) n hT)]
  rfl

/-- B1b: finite-dimensional convergence of the half-line scaled windows.  For monotone times
`t 0 = 0 ≤ t 1 ≤ ⋯` in the window, the vector `(x(t 1), …, x(t m))` of the window laws converges
to the cumulative sum of a vector with characteristic function
`θ ↦ ∏ i, exp (-(t (i+1) - t i) ψ_κ (θ i))`, `κ = tailKappa c`. -/
theorem halfWindow_fdd (P : Measure Ω) [IsProbabilityMeasure P]
    (ζ : ℕ → Ω → ℝ) (c : ℝ) (hm : ∀ j, Measurable (ζ j)) (hi : iIndepFun ζ P)
    (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    (hexp : (fun t : ℝ => charFun (P.map (ζ 0)) t -
        (1 - (if 0 ≤ t then tailKappa c else star (tailKappa c)) * ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)))
      =o[𝓝 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ))
    {T : ℝ} (hT : 0 < T) {m : ℕ} {t : ℕ → J1Window T} (ht0 : (t 0 : ℝ) = 0) (ht : Monotone t) :
    ∃ L : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)),
      (∀ θ : EuclideanSpace ℝ (Fin m), charFun (L : Measure (EuclideanSpace ℝ (Fin m))) θ =
        ∏ i : Fin m, Complex.exp
          (-((((t (i.val + 1) : ℝ) - (t i.val : ℝ) : ℝ) : ℂ) * psiKappa (tailKappa c) (θ i)))) ∧
      Tendsto (fun n : ℕ => (halfWindowLaw P ζ n hT).map
          (windowEvalVec (fun i : Fin m => t (i.val + 1)))) atTop
        (𝓝 ((L.map (cumulativeSum (k := m))).map WithLp.ofLp)) := by
  obtain ⟨L, hchar, hlim⟩ := tendsto_skewStable_processVector_law (P := P) hi hd hm
    (κp := tailKappa c) (κm := star (tailKappa c)) (ν := 3 / 2) (by norm_num) hexp (k := m)
    (t := fun j => (t j : ℝ)) (by rw [ht0]) (fun i j hij => ht hij)
  refine ⟨L, fun θ => by simpa [psiKappa] using hchar θ, ?_⟩
  have hv := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
    (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ))
  have hn := hv.comp (tendsto_add_atTop_nat 1)
  have hproc : ∀ (n : ℕ) (ω : Ω) (i : Fin m),
      (skewStableProcessVector (k := m) (t := fun j => (t j : ℝ)) (ν := 3 / 2) ζ n ω).ofLp i =
        (n : ℝ) ^ (-1 / (3 / 2 : ℝ)) * ∑ j ∈ Finset.range ⌊(n : ℝ) * (t (i.val + 1) : ℝ)⌋₊,
          ζ j ω := by
    intro n ω i
    rw [show (skewStableProcessVector (k := m) (t := fun j => (t j : ℝ)) (ν := 3 / 2) ζ n ω).ofLp i
      = skewStableProcessVector (k := m) (t := fun j => (t j : ℝ)) (ν := 3 / 2) ζ n ω i from rfl,
      skewStableProcessVector_apply ζ n ω i (fun i j hij => ht hij), ht0]
    simp
  have hmeas : ∀ n : ℕ, Measurable
      (skewStableProcessVector (k := m) (t := fun j => (t j : ℝ)) (ν := 3 / 2) ζ n) := by
    intro n
    have : skewStableProcessVector (k := m) (t := fun j => (t j : ℝ)) (ν := 3 / 2) ζ n =
        fun ω => WithLp.toLp 2 (fun i : Fin m => (n : ℝ) ^ (-1 / (3 / 2 : ℝ)) *
          ∑ j ∈ Finset.range ⌊(n : ℝ) * (t (i.val + 1) : ℝ)⌋₊, ζ j ω) := by
      funext ω
      ext i
      exact hproc n ω i
    rw [this]
    exact (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ (Finset.measurable_fun_sum _ (fun j _ ↦ hm j)).const_mul _)
  have key : ∀ n : ℕ, (halfWindowLaw P ζ n hT).map
      (windowEvalVec (fun i : Fin m => t (i.val + 1))) =
      ProbabilityMeasure.map (⟨P.map (skewStableProcessVector (k := m)
        (t := fun j => (t j : ℝ)) (ν := 3 / 2) ζ (n + 1)), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin m))) WithLp.ofLp := by
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    rw [halfWindowLaw_map_eval P ζ hm n hT]
    erw [ProbabilityMeasure.toMeasure_map]
    change _ = Measure.map _ (P.map _)
    rw [Measure.map_map (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ)).measurable (hmeas _)]
    congr 1
    funext ω i
    rw [Function.comp_apply, hproc]
    rw [neg_div]
    congr 1
    have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * (t (i.val + 1) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (t (i.val + 1)).property.1
    rw [← Int.natCast_floor_eq_floor hnn]
    unfold partialSumZ
    split_ifs with h
    · simp
    · have : ⌊((n + 1 : ℕ) : ℝ) * (t (i.val + 1) : ℝ)⌋₊ = 0 := by omega
      rw [this]; simp
  simp only [Function.comp_def] at hn
  exact hn.congr (fun n => (key n).symm)

/-- Any finite tuple of window times is read off a monotone sequence starting at `0`. -/
theorem exists_monotone_enum {T : ℝ} (hT : 0 < T) {ι : Type*} [Finite ι] (t : ι → J1Window T) :
    ∃ (m : ℕ) (q : ℕ → J1Window T) (r : ι → Fin m), (q 0 : ℝ) = 0 ∧ Monotone q ∧
      ∀ i, q ((r i).val + 1) = t i := by
  classical
  have := Fintype.ofFinite ι
  let z : J1Window T := ⟨0, le_rfl, hT.le⟩
  let s : Finset (J1Window T) := insert z (Finset.univ.image t)
  have hs : 0 < s.card := Finset.card_pos.mpr ⟨z, Finset.mem_insert_self _ _⟩
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  let q : ℕ → J1Window T := fun j => if j = 0 then z else
    (e ⟨min (j - 1) (s.card - 1), by omega⟩).val
  have hq0 : (q 0 : ℝ) = 0 := by simp only [q, ↓reduceIte, z]
  have hqmono : Monotone q := by
    intro i j hij
    by_cases hi : i = 0
    · subst i
      change (q 0 : ℝ) ≤ (q j : ℝ)
      rw [hq0]
      exact (q j).property.1
    · have hj : j ≠ 0 := by omega
      simp only [q, hi, hj, ite_false]
      exact e.monotone (show (⟨min (i - 1) (s.card - 1), by omega⟩ : Fin s.card) ≤
        ⟨min (j - 1) (s.card - 1), by omega⟩ from by
          change min (i - 1) (s.card - 1) ≤ min (j - 1) (s.card - 1)
          omega)
  have hq (j : Fin s.card) : q (j.val + 1) = (e j).val := by
    have hj : j.val + 1 ≠ 0 := by omega
    simp only [q, hj, ite_false]
    congr 2
    apply Fin.ext
    have := j.isLt
    simp only [Nat.add_sub_cancel]
    omega
  let r : ι → Fin s.card := fun i => e.symm ⟨t i,
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
  refine ⟨s.card, q, r, hq0, hqmono, fun i => ?_⟩
  rw [hq]
  exact congrArg Subtype.val (e.apply_symm_apply _)

/-- Finite-dimensional convergence of the window laws at an arbitrary finite tuple of times
(not necessarily ordered). -/
theorem halfWindow_tendsto_eval (P : Measure Ω) [IsProbabilityMeasure P]
    (ζ : ℕ → Ω → ℝ) (c : ℝ) (hm : ∀ j, Measurable (ζ j)) (hi : iIndepFun ζ P)
    (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    (hexp : (fun t : ℝ => charFun (P.map (ζ 0)) t -
        (1 - (if 0 ≤ t then tailKappa c else star (tailKappa c)) * ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)))
      =o[𝓝 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ))
    {T : ℝ} (hT : 0 < T) {ι : Type*} [Finite ι] (t : ι → J1Window T) :
    ∃ L : ProbabilityMeasure (ι → ℝ),
      Tendsto (fun n : ℕ => (halfWindowLaw P ζ n hT).map (windowEvalVec t)) atTop (𝓝 L) := by
  obtain ⟨m, q, r, hq0, hqmono, hr⟩ := exists_monotone_enum hT t
  obtain ⟨L, -, hL⟩ := halfWindow_fdd P ζ c hm hi hd hexp hT (m := m) hq0 hqmono
  let p : (Fin m → ℝ) → ι → ℝ := fun v i => v (r i)
  have hp : Continuous p := continuous_pi fun i => continuous_apply (r i)
  refine ⟨((L.map (cumulativeSum (k := m))).map WithLp.ofLp).map p, ?_⟩
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hL hp
  have heq (n : ℕ) :
      ((halfWindowLaw P ζ n hT).map (windowEvalVec (fun i : Fin m => q (i.val + 1)))).map p =
      (halfWindowLaw P ζ n hT).map (windowEvalVec t) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map hp.measurable (measurable_windowEvalVec _)]
    congr 1
    funext x i
    change x.path.1 (q ((r i).val + 1)) = x.path.1 (t i)
    rw [hr]
  simpa only [heq] using hh

end
end
end DirectedUST.Infrastructure.HeavyTail
