module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.WindowLimit
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.LocalEval

/-!
# Stochastic continuity of the half-line limit (packet F5, pair)

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F5; AUTO-14).  `ae_continuousAt_of_increments`: if the
increments `x b - x a` of a law on `CadlagLocal` have characteristic function
`exp (-(b - a) ψ(u))` then almost every path is continuous at every fixed time (the left limit is
the limit of `x a_k`, `a_k ↑ t`, and `x t - x a_k → 0` in law).
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

/-- A càdlàg function on `[0, ∞)` whose left limit at `a` equals its value is continuous at `a`. -/
theorem continuousAt_of_leftLim_eq {f : Set.Ici (0 : ℝ) → ℝ} (hf : IsCadlag f)
    (a : Set.Ici (0 : ℝ)) (h : f.leftLim a = f a) : ContinuousAt f a := by
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨?_, ?_⟩
  · rw [← continuousWithinAt_Iio_iff_Iic]
    have := hf.tendsto_nhdsLT_leftLim a
    rw [h] at this
    exact this
  · rw [← continuousWithinAt_Ioi_iff_Ici]
    exact (hf.isRightContinuous a).tendsto

private theorem tendsto_exp_neg_mul_psi' (ψ : ℂ) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun k => Complex.exp (-((e k : ℂ) * ψ))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k => -((e k : ℂ) * ψ)) atTop (𝓝 0) := by
    have := ((Complex.continuous_ofReal.tendsto 0).comp he).mul_const ψ |>.neg
    simpa using this
  have := (Complex.continuous_exp.tendsto 0).comp h1
  simpa [Function.comp_def] using this

/-- Stochastic continuity: a law on `CadlagLocal` whose increments `x b - x a` have characteristic
function `exp (-(b - a) ψ(u))` has no fixed discontinuity. -/
theorem ae_continuousAt_of_increments (ν : Measure CadlagLocal) [IsProbabilityMeasure ν] (ψ : ℝ → ℂ)
    (h1 : ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (u : ℝ),
      ∫ x, Complex.exp (Complex.I * ((u * (x.1 ⟨b, ha.trans hab⟩ - x.1 ⟨a, ha⟩) : ℝ) : ℂ)) ∂ν =
        Complex.exp (-(((b - a : ℝ) : ℂ) * ψ u)))
    (t : Set.Ici (0 : ℝ)) : ∀ᵐ x ∂ν, ContinuousAt x.1 t := by
  by_cases ht0 : (t : ℝ) = 0
  · refine Eventually.of_forall fun x => ?_
    rw [continuousAt_iff_continuous_left_right]
    refine ⟨?_, ?_⟩
    · have : Set.Iic t = {t} := by
        ext s
        simp only [mem_Iic, mem_singleton_iff]
        constructor
        · intro hs
          exact le_antisymm hs (by
            change (t : ℝ) ≤ s
            rw [ht0]; exact s.2)
        · intro hs; rw [hs]
      rw [this]
      exact continuousWithinAt_singleton
    · rw [← continuousWithinAt_Ioi_iff_Ici]
      exact (x.2.isRightContinuous t).tendsto
  have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2 (Ne.symm ht0)
  let a : ℕ → Set.Ici (0 : ℝ) := fun k =>
    ⟨(t : ℝ) - (t : ℝ) / ((k : ℝ) + 2), by
      have : (t : ℝ) / ((k : ℝ) + 2) ≤ t := div_le_self htpos.le (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith)
      exact Set.mem_Ici.mpr (by linarith)⟩
  have ha_lt : ∀ k, a k < t := fun k => by
    change (t : ℝ) - (t : ℝ) / ((k : ℝ) + 2) < t
    have : 0 < (t : ℝ) / ((k : ℝ) + 2) := by positivity
    linarith
  have hinv : Tendsto (fun k : ℕ => (t : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (t : ℝ))).div_atTop
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa using this
  have haR : Tendsto (fun k => ((a k : Set.Ici (0 : ℝ)) : ℝ)) atTop (𝓝 (t : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (t : ℝ))).sub hinv
  have han : Tendsto a atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.2 haR, Eventually.of_forall ha_lt⟩
  have hae : ∀ᵐ x ∂ν, x.1 t - x.1.leftLim t = 0 := by
    refine ae_eq_zero_of_tendsto_charFun ν (fun k x => x.1 t - x.1 (a k))
      (fun x => x.1 t - x.1.leftLim t)
      (fun k => (measurable_cadlagLocal_eval t).sub (measurable_cadlagLocal_eval (a k)))
      (fun x => tendsto_const_nhds.sub ((x.2.tendsto_nhdsLT_leftLim t).comp han)) ?_
    intro u
    have hform : ∀ k, ∫ x, Complex.exp ((u : ℂ) * ((x.1 t - x.1 (a k) : ℝ) : ℂ) * Complex.I) ∂ν =
        Complex.exp (-((((t : ℝ) - (a k : ℝ) : ℝ) : ℂ) * ψ u)) := by
      intro k
      have hak : (a k : ℝ) ≤ t := (ha_lt k).le
      have := h1 (a k) t (a k).2 hak u
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      congr 1
      push_cast
      ring
    simp_rw [hform]
    refine tendsto_exp_neg_mul_psi' (ψ u) (fun k => (t : ℝ) - (a k : ℝ)) ?_
    simpa using (tendsto_const_nhds (x := (t : ℝ))).sub haR
  filter_upwards [hae] with x hx
  exact continuousAt_of_leftLim_eq x.2 t (by linarith)

end

end

end DirectedUST.Infrastructure.HeavyTail
