module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.Glue
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.Slutsky
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.Decomposition

/-!
# The generic two-sided heavy-tailed FCLT (packet F7c)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §2.1, §3.4; AUTO-14).

* `heavyTail_twoSided_fclt` (G1): the rescaled path of the two-sided walk of an independent
  heavy-tailed family converges in the local J1 topology to the glue of two independent copies
  of a strict `3/2`-stable upward Lévy law;
* `heavyTail_twoSided_fclt_scalingPath`: the same for an integer-valued walk, in the form of the
  frozen `scalingPath`.
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics Set Topology
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

section Halves

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hypotheses of the positive half `ζ⁺ j = ξ (j + 1)`. -/
theorem posHalf_iIndepFun (P : Measure Ω) (ξ : ℤ → Ω → ℝ) (hind : iIndepFun ξ P) :
    iIndepFun (fun (j : ℕ) ω => ξ ((j : ℤ) + 1) ω) P :=
  hind.precomp (g := fun j : ℕ => (j : ℤ) + 1) (fun a b h => by simpa using h)

theorem posHalf_identDistrib (P : Measure Ω)
    (ξ : ℤ → Ω → ℝ) (hidPos : ∀ k : ℤ, 1 ≤ k → IdentDistrib (ξ k) (ξ 1) P P) (j : ℕ) :
    IdentDistrib (fun ω => ξ ((j : ℤ) + 1) ω) (fun ω => ξ (((0 : ℕ) : ℤ) + 1) ω) P P := by
  have e : ((0 : ℕ) : ℤ) + 1 = 1 := by norm_num
  rw [e]
  exact hidPos _ (by omega)

/-- Hypotheses of the negative half `ζ⁻ j = -ξ (-(j + 1))`. -/
theorem negHalf_iIndepFun (P : Measure Ω) (ξ : ℤ → Ω → ℝ) (hind : iIndepFun ξ P) :
    iIndepFun (fun (j : ℕ) ω => -ξ (-((j : ℤ) + 1)) ω) P := by
  have h := (hind.precomp (g := fun j : ℕ => -((j : ℤ) + 1)) (fun a b h => by simpa using h)).comp
    (fun _ (x : ℝ) => -x) (fun _ => measurable_neg)
  exact h

theorem negHalf_identDistrib (P : Measure Ω)
    (ξ : ℤ → Ω → ℝ) (hidNeg : ∀ k : ℤ, k ≤ 0 → IdentDistrib (ξ k) (ξ 0) P P)
    (j : ℕ) :
    IdentDistrib (fun ω => -ξ (-((j : ℤ) + 1)) ω) (fun ω => -ξ (-(((0 : ℕ) : ℤ) + 1)) ω) P P := by
  have h1 := (hidNeg (-((j : ℤ) + 1)) (by omega)).comp measurable_neg
  have h2 := (hidNeg (-(((0 : ℕ) : ℤ) + 1)) (by omega)).comp measurable_neg
  exact h1.trans h2.symm


theorem negHalf_integrable (P : Measure Ω)
    (ξ : ℤ → Ω → ℝ) (hidNeg : ∀ k : ℤ, k ≤ 0 → IdentDistrib (ξ k) (ξ 0) P P)
    (hintNeg : Integrable (ξ 0) P) :
    Integrable (fun ω => -ξ (-(((0 : ℕ) : ℤ) + 1)) ω) P :=
  (((hidNeg (-(((0 : ℕ) : ℤ) + 1)) (by omega)).integrable_iff.mpr hintNeg)).neg

theorem negHalf_mean (P : Measure Ω)
    (ξ : ℤ → Ω → ℝ) (hidNeg : ∀ k : ℤ, k ≤ 0 → IdentDistrib (ξ k) (ξ 0) P P)
    (hmeanNeg : ∫ ω, ξ 0 ω ∂P = 0) :
    ∫ ω, -ξ (-(((0 : ℕ) : ℤ) + 1)) ω ∂P = 0 := by
  rw [integral_neg, (hidNeg (-(((0 : ℕ) : ℤ) + 1)) (by omega)).integral_eq, hmeanNeg, neg_zero]

theorem negHalf_upperTail (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℤ → Ω → ℝ)
    (hidNeg : ∀ k : ℤ, k ≤ 0 → IdentDistrib (ξ k) (ξ 0) P P) (c : ℝ)
    (htailNeg : (fun x : ℝ => P.real {ω | ξ 0 ω ≤ -x} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) :
    (fun x : ℝ => P.real {ω | x ≤ -ξ (-(((0 : ℕ) : ℤ) + 1)) ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)) := by
  have hid := hidNeg (-(((0 : ℕ) : ℤ) + 1)) (by omega)
  have key : ∀ x : ℝ, P.real {ω | x ≤ -ξ (-(((0 : ℕ) : ℤ) + 1)) ω} = P.real {ω | ξ 0 ω ≤ -x} := by
    intro x
    have h1 : {ω | x ≤ -ξ (-(((0 : ℕ) : ℤ) + 1)) ω} =
        (ξ (-(((0 : ℕ) : ℤ) + 1))) ⁻¹' (Set.Iic (-x)) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    have h2 : {ω | ξ 0 ω ≤ -x} = (ξ 0) ⁻¹' (Set.Iic (-x)) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
    rw [h1, h2, measureReal_def, measureReal_def, hid.measure_mem_eq measurableSet_Iic]
  simpa only [key] using htailNeg

theorem negHalf_lowerTail (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℤ → Ω → ℝ)
    (hidNeg : ∀ k : ℤ, k ≤ 0 → IdentDistrib (ξ k) (ξ 0) P P)
    (hupNeg : ∀ᵐ ω ∂P, ξ 0 ω ≤ 1) :
    ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∀ x : ℝ, 0 ≤ x →
      P.real {ω | -ξ (-(((0 : ℕ) : ℤ) + 1)) ω ≤ -x} ≤ C * Real.exp (-(c₁ * x)) := by
  refine ⟨Real.exp 1, 1, Real.exp_pos 1, one_pos, fun x hx => ?_⟩
  have hid := hidNeg (-(((0 : ℕ) : ℤ) + 1)) (by omega)
  by_cases hx1 : x ≤ 1
  · refine measureReal_le_one.trans ?_
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  · push Not at hx1
    have h1 : {ω | -ξ (-(((0 : ℕ) : ℤ) + 1)) ω ≤ -x} =
        (ξ (-(((0 : ℕ) : ℤ) + 1))) ⁻¹' (Set.Ici x) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
      constructor <;> intro h <;> linarith
    have h2 : P.real {ω | -ξ (-(((0 : ℕ) : ℤ) + 1)) ω ≤ -x} = 0 := by
      rw [h1, measureReal_def, hid.measure_mem_eq measurableSet_Ici]
      have : P ((ξ 0) ⁻¹' (Set.Ici x)) = 0 := by
        refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hupNeg)
        simp only [Set.mem_preimage, Set.mem_Ici] at hω
        simp only [Set.mem_ofPred_eq, not_le]
        linarith
      rw [this]; rfl
    rw [h2]
    positivity

theorem posHalf_lowerTail (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℤ → Ω → ℝ)
    (hlowPos : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : ℝ, 0 ≤ x → P.real {ω | ξ 1 ω ≤ -x} ≤ Real.exp (-(c₁ * x))) :
    ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∀ x : ℝ, 0 ≤ x →
      P.real {ω | ξ (((0 : ℕ) : ℤ) + 1) ω ≤ -x} ≤ C * Real.exp (-(c₁ * x)) := by
  obtain ⟨c₁, hc₁, h⟩ := hlowPos
  refine ⟨1, c₁, one_pos, hc₁, fun x hx => ?_⟩
  have e : ((0 : ℕ) : ℤ) + 1 = 1 := by norm_num
  rw [e, one_mul]
  exact h x hx

/-- The two-sided walk is measurable at each site. -/
theorem measurable_twoSidedWalk (ξ : ℤ → Ω → ℝ) (hm : ∀ k, Measurable (ξ k)) (l : ℤ) :
    Measurable (twoSidedWalk ξ l) := by
  unfold twoSidedWalk
  split_ifs
  · exact Finset.measurable_sum _ fun j _ => hm j
  · exact (Finset.measurable_sum _ fun j _ => hm j).neg

end Halves

section TwoSided

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **G1: the generic two-sided heavy-tailed FCLT.**  An independent two-sided real family,
identically distributed on `k ≥ 1` and on `k ≤ 0`, mean zero on both sides, with upper tail
`c x^{-3/2}` and exponential lower tail on the positive side, and lower tail `c x^{-3/2}` with
`ξ 0 ≤ 1` on the negative side, has rescaled walk converging in the local J1 topology to the glue
of two independent copies of a strict `3/2`-stable upward Lévy law. -/
theorem heavyTail_twoSided_fclt (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℤ → Ω → ℝ)
    (hmeas : ∀ k, Measurable (ξ k))
    (hind : iIndepFun ξ P)
    (hidPos : ∀ k : ℤ, 1 ≤ k → IdentDistrib (ξ k) (ξ 1) P P)
    (hidNeg : ∀ k : ℤ, k ≤ 0 → IdentDistrib (ξ k) (ξ 0) P P)
    (hintPos : Integrable (ξ 1) P) (hmeanPos : ∫ ω, ξ 1 ω ∂P = 0)
    (hintNeg : Integrable (ξ 0) P) (hmeanNeg : ∫ ω, ξ 0 ω ∂P = 0)
    (hlowPos : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : ℝ, 0 ≤ x → P.real {ω | ξ 1 ω ≤ -x} ≤ Real.exp (-(c₁ * x)))
    (hupNeg : ∀ᵐ ω ∂P, ξ 0 ω ≤ 1)
    (c : ℝ) (hc : 0 < c)
    (htailPos : (fun x : ℝ => P.real {ω | x ≤ ξ 1 ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (htailNeg : (fun x : ℝ => P.real {ω | ξ 0 ω ≤ -x} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) :
    ∃ μ : ProbabilityMeasure CadlagLocalZero,
      DirectedUST.IsStrictStableUpwardLevyLaw (3 / 2) (μ : Measure CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : Ω) => scalingPathR (fun j => twoSidedWalk ξ j ω) k)
        atTop wholeLineGlueZero (fun _ => P)
        ((μ : Measure CadlagLocalZero).prod (μ : Measure CadlagLocalZero)) := by
  have e1 : ξ (((0 : ℕ) : ℤ) + 1) = ξ 1 := by simp
  obtain ⟨μ, hμ, h1, h2⟩ := halfLine_fclt_pair P P (fun (j : ℕ) ω => ξ ((j : ℤ) + 1) ω)
    (fun (j : ℕ) ω => -ξ (-((j : ℤ) + 1)) ω) c hc
    (fun j => hmeas _) (posHalf_iIndepFun P ξ hind) (posHalf_identDistrib P ξ hidPos)
    (by simpa [e1] using hintPos) (by simpa [e1] using hmeanPos)
    (by simpa [e1] using htailPos) (posHalf_lowerTail P ξ hlowPos)
    (fun j => (hmeas _).neg) (negHalf_iIndepFun P ξ hind) (negHalf_identDistrib P ξ hidNeg)
    (negHalf_integrable P ξ hidNeg hintNeg) (negHalf_mean P ξ hidNeg hmeanNeg)
    (negHalf_upperTail P ξ hidNeg c htailNeg) (negHalf_lowerTail P ξ hidNeg hupNeg)
  refine ⟨μ, hμ, ?_⟩
  have hglue := tendstoInDistribution_glue P
    (halfPathZero (fun (j : ℕ) ω => ξ ((j : ℤ) + 1) ω))
    (halfPathZero (fun (j : ℕ) ω => -ξ (-((j : ℤ) + 1)) ω)) μ μ h1 h2
    (indepFun_halfPathZero_halves P ξ hmeas hind)
  have hwalk : ∀ k, Measurable (fun ω => scalingPathR (fun j => twoSidedWalk ξ j ω) k) :=
    fun k => (measurable_scalingPathR k).comp
      (measurable_pi_iff.mpr fun j => measurable_twoSidedWalk ξ hmeas j)
  have hδm : ∀ k : ℕ, Measurable (fun ω => (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * |ξ 0 ω|) :=
    fun k => measurable_const.mul (continuous_abs.measurable.comp (hmeas 0))
  refine tendstoInDistribution_of_dist_le P _ _ _ _ hglue (fun k => (hwalk k).aemeasurable)
    (fun k ω => (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * |ξ 0 ω|) (fun k ω => ?_)
    (fun k => (hδm k).aemeasurable) ?_
  · rw [dist_comm]
    exact dist_scalingPathR_glue_le ξ ω k
  · have hK : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun (k : ℕ) ω => min 1 ((((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * |ξ 0 ω|))
      (f := fun _ => (0 : ℝ)) (fun _ => 1)
      (fun k => (measurable_const.min (hδm k)).aestronglyMeasurable) (integrable_const 1)
      (fun k => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
        exact min_le_left _ _)
      (ae_of_all _ fun ω => by
        have h0 := (hK.mul_const |ξ 0 ω|)
        rw [zero_mul] at h0
        have := (tendsto_const_nhds (x := (1 : ℝ))).min h0
        simpa using this)
    simpa using this

/-- **G1, integer-valued form (frozen `scalingPath`).**  If an integer-valued walk `X ω` agrees
almost surely with the two-sided walk of `ξ`, the frozen scaling path `scalingPath (X ω) k` has the
conclusion of `heavyTail_twoSided_fclt`. -/
theorem heavyTail_twoSided_fclt_scalingPath (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℤ → Ω → ℝ) (X : Ω → ℤ → ℤ)
    (hX : ∀ᵐ ω ∂P, ∀ j : ℤ, ((X ω j : ℤ) : ℝ) = twoSidedWalk ξ j ω)
    (hmeas : ∀ k, Measurable (ξ k))
    (hind : iIndepFun ξ P)
    (hidPos : ∀ k : ℤ, 1 ≤ k → IdentDistrib (ξ k) (ξ 1) P P)
    (hidNeg : ∀ k : ℤ, k ≤ 0 → IdentDistrib (ξ k) (ξ 0) P P)
    (hintPos : Integrable (ξ 1) P) (hmeanPos : ∫ ω, ξ 1 ω ∂P = 0)
    (hintNeg : Integrable (ξ 0) P) (hmeanNeg : ∫ ω, ξ 0 ω ∂P = 0)
    (hlowPos : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : ℝ, 0 ≤ x → P.real {ω | ξ 1 ω ≤ -x} ≤ Real.exp (-(c₁ * x)))
    (hupNeg : ∀ᵐ ω ∂P, ξ 0 ω ≤ 1)
    (c : ℝ) (hc : 0 < c)
    (htailPos : (fun x : ℝ => P.real {ω | x ≤ ξ 1 ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (htailNeg : (fun x : ℝ => P.real {ω | ξ 0 ω ≤ -x} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) :
    ∃ μ : ProbabilityMeasure CadlagLocalZero,
      DirectedUST.IsStrictStableUpwardLevyLaw (3 / 2) (μ : Measure CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : Ω) => DirectedUST.scalingPath (X ω) k)
        atTop wholeLineGlueZero (fun _ => P)
        ((μ : Measure CadlagLocalZero).prod (μ : Measure CadlagLocalZero)) := by
  obtain ⟨μ, hμ, hT⟩ := heavyTail_twoSided_fclt P ξ hmeas hind hidPos hidNeg hintPos hmeanPos
    hintNeg hmeanNeg hlowPos hupNeg c hc htailPos htailNeg
  refine ⟨μ, hμ, ?_⟩
  refine TendstoInDistribution.congr (fun k => ?_) (Filter.EventuallyEq.refl _ _) hT
  filter_upwards [hX] with ω hω
  rw [scalingPath_eq]
  congr 1
  funext j
  exact (hω j).symm

/-- **G1 for the increments of an integer-valued walk.**  The same, for `X ω` an integer-valued
walk started at `0` almost surely, whose increments `ξ k ω = X ω k - X ω (k - 1)` satisfy the
hypotheses of `heavyTail_twoSided_fclt`. -/
theorem heavyTail_twoSided_fclt_scalingPath_of_increments (P : Measure Ω)
    [IsProbabilityMeasure P] (ξ : ℤ → Ω → ℝ) (X : Ω → ℤ → ℤ)
    (hξ : ∀ k ω, ξ k ω = ((X ω k - X ω (k - 1) : ℤ) : ℝ))
    (hX0 : ∀ᵐ ω ∂P, X ω 0 = 0)
    (hmeas : ∀ k, Measurable (ξ k))
    (hind : iIndepFun ξ P)
    (hidPos : ∀ k : ℤ, 1 ≤ k → IdentDistrib (ξ k) (ξ 1) P P)
    (hidNeg : ∀ k : ℤ, k ≤ 0 → IdentDistrib (ξ k) (ξ 0) P P)
    (hintPos : Integrable (ξ 1) P) (hmeanPos : ∫ ω, ξ 1 ω ∂P = 0)
    (hintNeg : Integrable (ξ 0) P) (hmeanNeg : ∫ ω, ξ 0 ω ∂P = 0)
    (hlowPos : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : ℝ, 0 ≤ x → P.real {ω | ξ 1 ω ≤ -x} ≤ Real.exp (-(c₁ * x)))
    (hupNeg : ∀ᵐ ω ∂P, ξ 0 ω ≤ 1)
    (c : ℝ) (hc : 0 < c)
    (htailPos : (fun x : ℝ => P.real {ω | x ≤ ξ 1 ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (htailNeg : (fun x : ℝ => P.real {ω | ξ 0 ω ≤ -x} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) :
    ∃ μ : ProbabilityMeasure CadlagLocalZero,
      DirectedUST.IsStrictStableUpwardLevyLaw (3 / 2) (μ : Measure CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : Ω) => DirectedUST.scalingPath (X ω) k)
        atTop wholeLineGlueZero (fun _ => P)
        ((μ : Measure CadlagLocalZero).prod (μ : Measure CadlagLocalZero)) := by
  refine heavyTail_twoSided_fclt_scalingPath P ξ X ?_ hmeas hind hidPos hidNeg hintPos hmeanPos
    hintNeg hmeanNeg hlowPos hupNeg c hc htailPos htailNeg
  filter_upwards [hX0] with ω hω j
  have := twoSidedWalk_telescope (fun k ω => ((X ω k : ℤ) : ℝ)) ω (by simp [hω]) j
  have hfun : (fun k ω' => ((X ω' k : ℤ) : ℝ) - ((X ω' (k - 1) : ℤ) : ℝ)) = ξ := by
    funext k ω'
    rw [hξ]; push_cast; rfl
  rw [hfun] at this
  exact this.symm

end TwoSided

end

end

end DirectedUST.Infrastructure.HeavyTail
