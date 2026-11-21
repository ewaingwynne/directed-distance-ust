module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Moment transfer: weak limits of uniformly integrable mean-zero laws (packet F6c)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F6c; AUTO-14).
`integrable_meanZero_of_tendsto_unifInt`: a weak limit of uniformly integrable, integrable,
mean-zero laws on `ℝ` is integrable with mean zero.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

/-- The truncation `y ↦ max (-R) (min R y)` as a bounded continuous function. -/
def clampBCF (R : ℝ) (hR : 0 ≤ R) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y => max (-R) (min R y), by fun_prop⟩ (2 * R) (fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]
      have h1 : -R ≤ max (-R) (min R x) := le_max_left _ _
      have h2 : max (-R) (min R x) ≤ R := max_le (by linarith) (min_le_left _ _)
      have h3 : -R ≤ max (-R) (min R y) := le_max_left _ _
      have h4 : max (-R) (min R y) ≤ R := max_le (by linarith) (min_le_left _ _)
      constructor <;> linarith)

theorem clampBCF_apply (R : ℝ) (hR : 0 ≤ R) (y : ℝ) :
    clampBCF R hR y = max (-R) (min R y) := rfl

/-- The capped absolute value `y ↦ min |y| R` as a bounded continuous function. -/
def capAbsBounded (R : ℝ) (hR : 0 ≤ R) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y => min |y| R, by fun_prop⟩ R (fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 : 0 ≤ min |x| R := le_min (abs_nonneg _) hR
      have h2 : min |x| R ≤ R := min_le_right _ _
      have h3 : 0 ≤ min |y| R := le_min (abs_nonneg _) hR
      have h4 : min |y| R ≤ R := min_le_right _ _
      rw [abs_le]
      constructor <;> linarith)

theorem capAbsBounded_apply (R : ℝ) (hR : 0 ≤ R) (y : ℝ) :
    capAbsBounded R hR y = min |y| R := rfl

theorem trunc_cases (R y : ℝ) (hR : 0 ≤ R) :
    (R ≤ y ∧ max (-R) (min R y) = R) ∨ (y ≤ -R ∧ max (-R) (min R y) = -R) ∨
      (-R ≤ y ∧ y ≤ R ∧ max (-R) (min R y) = y) := by
  rcases le_total R y with h | h
  · left
    refine ⟨h, ?_⟩
    rw [min_eq_left h, max_eq_right (by linarith)]
  · rcases le_total y (-R) with h' | h'
    · right; left
      refine ⟨h', ?_⟩
      rw [min_eq_right h, max_eq_left h']
    · right; right
      refine ⟨h', h, ?_⟩
      rw [min_eq_right h, max_eq_right h']

theorem abs_trunc_le (R y : ℝ) (hR : 0 ≤ R) : |max (-R) (min R y)| ≤ |y| := by
  rcases trunc_cases R y hR with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h2, abs_of_nonneg hR, abs_of_nonneg (hR.trans h1)]; exact h1
  · rw [h2, abs_neg, abs_of_nonneg hR, abs_of_nonpos (by linarith)]; linarith
  · rw [h3]

theorem abs_trunc_sub_le (R y : ℝ) (hR : 0 ≤ R) :
    |max (-R) (min R y) - y| ≤ Set.indicator {y : ℝ | R < |y|} (fun y => |y|) y := by
  by_cases h : R < |y|
  · rw [Set.indicator_of_mem (show y ∈ {y : ℝ | R < |y|} from h)]
    rcases trunc_cases R y hR with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · rw [h2, abs_of_nonpos (by linarith), abs_of_nonneg (hR.trans h1)]; linarith
    · rw [h2, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [h3]; simp
  · rw [Set.indicator_of_notMem (show y ∉ {y : ℝ | R < |y|} from h)]
    push Not at h
    have hy := abs_le.mp h
    have : max (-R) (min R y) = y := by
      rw [min_eq_right hy.2, max_eq_right hy.1]
    rw [this]; simp

/-- **Moment transfer.**  Weak limits of uniformly integrable, integrable, mean-zero laws on `ℝ`
are integrable with mean zero. -/
theorem integrable_meanZero_of_tendsto_unifInt (μn : ℕ → ProbabilityMeasure ℝ)
    (μ : ProbabilityMeasure ℝ) (h : Tendsto μn atTop (𝓝 μ))
    (hint : ∀ n, Integrable id (μn n : Measure ℝ))
    (hmean : ∀ n, ∫ y, y ∂(μn n : Measure ℝ) = 0)
    (hUI : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ n,
      ∫ y in {y | M < |y|}, |y| ∂(μn n : Measure ℝ) ≤ ε) :
    Integrable id (μ : Measure ℝ) ∧ ∫ y, y ∂(μ : Measure ℝ) = 0 := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h
  -- indicator form of the uniform integrability
  have hUI' : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      ∫ y, Set.indicator {y : ℝ | M < |y|} (fun y => |y|) y ∂(μn n : Measure ℝ) ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := hUI ε hε
    refine ⟨max M 0, le_max_right _ _, fun n => ?_⟩
    have hms : MeasurableSet {y : ℝ | max M 0 < |y|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    rw [integral_indicator hms]
    refine le_trans ?_ (hM n)
    have hmsM : MeasurableSet {y : ℝ | M < |y|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    refine setIntegral_mono_set ((hint n).abs.integrableOn) (ae_of_all _ fun y => abs_nonneg y)
      (ae_of_all _ fun y hy => ?_)
    exact lt_of_le_of_lt (le_max_left M 0) (show max M 0 < |y| from hy)
  have hindint : ∀ (n : ℕ) (M : ℝ), Integrable
      (Set.indicator {y : ℝ | M < |y|} (fun y => |y|)) (μn n : Measure ℝ) := fun n M =>
    ((hint n).abs).indicator (measurableSet_lt measurable_const continuous_abs.measurable)
  -- uniform L1 bound
  obtain ⟨M1, hM10, hM1⟩ := hUI' 1 one_pos
  have hcap : ∀ (n : ℕ) (R : ℝ) (hR : 0 ≤ R),
      ∫ y, min |y| R ∂(μn n : Measure ℝ) ≤ M1 + 1 := by
    intro n R hR
    have hpt : ∀ y : ℝ, min |y| R ≤ M1 + Set.indicator {y : ℝ | M1 < |y|} (fun y => |y|) y := by
      intro y
      by_cases hy : M1 < |y|
      · rw [Set.indicator_of_mem (show y ∈ {y : ℝ | M1 < |y|} from hy)]
        have := min_le_left |y| R
        linarith
      · rw [Set.indicator_of_notMem (show y ∉ {y : ℝ | M1 < |y|} from hy)]
        push Not at hy
        have := min_le_left |y| R
        linarith
    have hI : Integrable (fun y : ℝ => min |y| R) (μn n : Measure ℝ) :=
      (capAbsBounded R hR).integrable _
    calc ∫ y, min |y| R ∂(μn n : Measure ℝ)
        ≤ ∫ y, (M1 + Set.indicator {y : ℝ | M1 < |y|} (fun y => |y|) y) ∂(μn n : Measure ℝ) :=
          integral_mono hI ((integrable_const M1).add (hindint n M1)) hpt
      _ = M1 + ∫ y, Set.indicator {y : ℝ | M1 < |y|} (fun y => |y|) y ∂(μn n : Measure ℝ) := by
          rw [integral_add (integrable_const M1) (hindint n M1)]
          simp
      _ ≤ M1 + 1 := by linarith [hM1 n]
  have hcapμ : ∀ (R : ℝ) (hR : 0 ≤ R), ∫ y, min |y| R ∂(μ : Measure ℝ) ≤ M1 + 1 := by
    intro R hR
    exact le_of_tendsto' (h (capAbsBounded R hR)) (fun n => hcap n R hR)
  -- integrability of the limit
  have hintμ : Integrable id (μ : Measure ℝ) := by
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    have hmono : Monotone (fun (n : ℕ) (y : ℝ) => ENNReal.ofReal (min |y| (n : ℝ))) := by
      intro a b hab y
      exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast hab))
    have hsup : ∀ y : ℝ, (⨆ n : ℕ, ENNReal.ofReal (min |y| (n : ℝ))) = ‖y‖ₑ := by
      intro y
      rw [Real.enorm_eq_ofReal_abs]
      apply le_antisymm
      · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
      · obtain ⟨n, hn⟩ := exists_nat_ge |y|
        refine le_iSup_of_le n ?_
        rw [min_eq_left hn]
    have hmeasn : ∀ n : ℕ, Measurable (fun y : ℝ => ENNReal.ofReal (min |y| (n : ℝ))) :=
      fun n => by fun_prop
    have h1 : ∫⁻ y, ‖y‖ₑ ∂(μ : Measure ℝ) =
        ⨆ n : ℕ, ∫⁻ y, ENNReal.ofReal (min |y| (n : ℝ)) ∂(μ : Measure ℝ) := by
      rw [← lintegral_iSup hmeasn hmono]
      simp_rw [hsup]
    change ∫⁻ y, ‖id y‖ₑ ∂(μ : Measure ℝ) < ⊤
    simp only [id]
    rw [h1]
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := M1 + 1))
    have hI : Integrable (fun y : ℝ => min |y| (n : ℝ)) (μ : Measure ℝ) :=
      (capAbsBounded (n : ℝ) (Nat.cast_nonneg n)).integrable _
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (ae_of_all _ fun y => le_min (abs_nonneg _) (Nat.cast_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (hcapμ n (Nat.cast_nonneg n))
  refine ⟨hintμ, ?_⟩
  -- mean zero
  have hconv : Tendsto (fun n : ℕ => ∫ y, max (-(n : ℝ)) (min (n : ℝ) y) ∂(μ : Measure ℝ)) atTop
      (𝓝 (∫ y, y ∂(μ : Measure ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun y => |y|) (fun n => ?_)
      hintμ.abs (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
    · exact (clampBCF (n : ℝ) (Nat.cast_nonneg n)).continuous.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_trunc_le n y (Nat.cast_nonneg n)
    · obtain ⟨N, hN⟩ := exists_nat_ge |y|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : |y| ≤ n := hN.trans (by exact_mod_cast hn)
      have := abs_le.mp hn'
      rw [min_eq_right this.2, max_eq_right this.1]
  have hsmall : ∀ ε : ℝ, 0 < ε → |∫ y, y ∂(μ : Measure ℝ)| ≤ ε := by
    intro ε hε
    obtain ⟨M, hM0, hM⟩ := hUI' ε hε
    have hev : ∀ᶠ n : ℕ in atTop, |∫ y, max (-(n : ℝ)) (min (n : ℝ) y) ∂(μ : Measure ℝ)| ≤ ε := by
      filter_upwards [eventually_ge_atTop ⌈M⌉₊] with n hn
      have hnM : M ≤ n := (Nat.le_ceil M).trans (by exact_mod_cast hn)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hlim : Tendsto (fun i => |∫ y, clampBCF n hn0 y ∂(μn i : Measure ℝ)|) atTop
          (𝓝 |∫ y, clampBCF n hn0 y ∂(μ : Measure ℝ)|) :=
        (h (clampBCF n hn0)).abs
      refine le_of_tendsto hlim (Eventually.of_forall fun i => ?_)
      have hT : Integrable (fun y : ℝ => max (-(n : ℝ)) (min (n : ℝ) y)) (μn i : Measure ℝ) :=
        (clampBCF n hn0).integrable _
      have e1 : ∫ y, clampBCF n hn0 y ∂(μn i : Measure ℝ) =
          ∫ y, (max (-(n : ℝ)) (min (n : ℝ) y) - y) ∂(μn i : Measure ℝ) := by
        have e := integral_sub hT (hint i)
        simp only [id] at e
        rw [e, hmean i, sub_zero]
        rfl
      rw [e1, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine le_trans (integral_mono (hT.sub (hint i)).norm (hindint i M) ?_) (hM i)
      · intro y
        simp only [Real.norm_eq_abs]
        refine (abs_trunc_sub_le n y hn0).trans ?_
        by_cases hy : (n : ℝ) < |y|
        · rw [Set.indicator_of_mem (show y ∈ {y : ℝ | (n : ℝ) < |y|} from hy),
            Set.indicator_of_mem (show y ∈ {y : ℝ | M < |y|} from lt_of_le_of_lt hnM hy)]
        · rw [Set.indicator_of_notMem (show y ∉ {y : ℝ | (n : ℝ) < |y|} from hy)]
          exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) y
    exact le_of_tendsto (hconv.abs) hev
  exact abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε => by
    have := hsmall ε hε
    linarith)

/-- Tail integral bound from a `x^{-3/2}` tail: if `P[x < |Y|] ≤ C x^{-3/2}` for `x ≥ 1`, then
`E[|Y| 1_{|Y| > M}] ≤ 3 C M^{-1/2}` for `M ≥ 1`. -/
theorem integral_indicator_abs_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (hY : Measurable Y) (C : ℝ) (hC : 0 ≤ C)
    (htail : ∀ x : ℝ, 1 ≤ x → P.real {ω | x < |Y ω|} ≤ C * x ^ (-(3 / 2 : ℝ)))
    (M : ℝ) (hM : 1 ≤ M) :
    ∫ ω, Set.indicator {y : ℝ | M < |y|} (fun y => |y|) (Y ω) ∂P ≤ 3 * C * M ^ (-(1 / 2 : ℝ)) := by
  set g : Ω → ℝ := fun ω => Set.indicator {y : ℝ | M < |y|} (fun y => |y|) (Y ω) with hg
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM
  have hgm : Measurable g := by
    have : Measurable (Set.indicator {y : ℝ | M < |y|} (fun y => |y|)) :=
      (continuous_abs.measurable).indicator (measurableSet_lt measurable_const continuous_abs.measurable)
    exact this.comp hY
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  -- the level sets
  have hlev : ∀ t : ℝ, 0 < t → {ω | t < g ω} = {ω | max t M < |Y ω|} := by
    intro t ht
    ext ω
    simp only [Set.mem_ofPred_eq, hg]
    by_cases hy : M < |Y ω|
    · rw [Set.indicator_of_mem (show Y ω ∈ {y : ℝ | M < |y|} from hy)]
      constructor
      · intro h; exact max_lt h hy
      · intro h; exact (le_max_left _ _).trans_lt h
    · rw [Set.indicator_of_notMem (show Y ω ∉ {y : ℝ | M < |y|} from hy)]
      constructor
      · intro h; linarith
      · intro h; exact absurd ((le_max_right _ _).trans_lt h) hy
  have hbound : ∀ t : ℝ, 0 < t → P {ω | t < g ω} ≤ ENNReal.ofReal (C * (max t M) ^ (-(3 / 2 : ℝ))) := by
    intro t ht
    rw [hlev t ht]
    have h1 : 1 ≤ max t M := hM.trans (le_max_right _ _)
    have := htail _ h1
    calc P {ω | max t M < |Y ω|} = ENNReal.ofReal (P.real {ω | max t M < |Y ω|}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal this
  have hl : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P = ∫⁻ t in Ioi (0 : ℝ), P {a | t < g a} :=
    lintegral_eq_lintegral_meas_lt P (ae_of_all _ hg0) hgm.aemeasurable
  have hsplit : Ioi (0 : ℝ) = Ioc 0 M ∪ Ioi M := (Ioc_union_Ioi_eq_Ioi hM0.le).symm
  have hI1 : ∫⁻ t in Ioc (0 : ℝ) M, P {a | t < g a} ≤ ENNReal.ofReal (C * M ^ (-(1 / 2 : ℝ))) := by
    calc ∫⁻ t in Ioc (0 : ℝ) M, P {a | t < g a}
        ≤ ∫⁻ t in Ioc (0 : ℝ) M, ENNReal.ofReal (C * M ^ (-(3 / 2 : ℝ))) := by
          refine setLIntegral_mono measurable_const fun t ht => ?_
          refine (hbound t ht.1).trans (ENNReal.ofReal_le_ofReal ?_)
          rw [max_eq_right ht.2]
      _ = ENNReal.ofReal (C * M ^ (-(1 / 2 : ℝ))) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have : M ^ (-(1 / 2 : ℝ)) = M * M ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_one_add' hM0.le (by norm_num)]
            norm_num
          rw [this]; ring
  have hI2 : ∫⁻ t in Ioi M, P {a | t < g a} ≤ ENNReal.ofReal (2 * C * M ^ (-(1 / 2 : ℝ))) := by
    have hint : IntegrableOn (fun t : ℝ => C * t ^ (-(3 / 2 : ℝ))) (Ioi M) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hM0).const_mul C
    calc ∫⁻ t in Ioi M, P {a | t < g a}
        ≤ ∫⁻ t in Ioi M, ENNReal.ofReal (C * t ^ (-(3 / 2 : ℝ))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          refine (hbound t (hM0.trans ht)).trans (ENNReal.ofReal_le_ofReal ?_)
          rw [max_eq_left (le_of_lt ht)]
      _ = ENNReal.ofReal (∫ t in Ioi M, C * t ^ (-(3 / 2 : ℝ))) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have : 0 < t := hM0.trans ht
          positivity
      _ = ENNReal.ofReal (2 * C * M ^ (-(1 / 2 : ℝ))) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hM0]
          congr 1
          norm_num
          ring
  have hsum : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≤ ENNReal.ofReal (3 * C * M ^ (-(1 / 2 : ℝ))) := by
    rw [hl, hsplit]
    refine (lintegral_union_le _ _ _).trans ?_
    refine (add_le_add hI1 hI2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    ring
  have hfin : Integrable g P := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    have : ∫⁻ ω, ‖g ω‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (g ω) ∂P := by
      refine lintegral_congr fun ω => ?_
      rw [Real.enorm_eq_ofReal (hg0 ω)]
    change ∫⁻ ω, ‖g ω‖ₑ ∂P < ⊤
    rw [this]
    exact lt_of_le_of_lt hsum ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hfin (ae_of_all _ hg0)] at hsum
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum

end

end

end DirectedUST.Infrastructure.HeavyTail
