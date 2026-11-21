module

public import DirectedUST.Infrastructure.Brownian.Wiener

/-!
# Two-sided planar Brownian motion

`IsTwoSidedPlanarBM L R P` says that `L, R : ℝ → Ω → ℝ` are the two coordinates of a two-sided
planar Brownian motion: the four one-sided paths `t ↦ L(t)`, `t ↦ L(-t)`, `t ↦ R(t)`,
`t ↦ R(-t)` (`t ≥ 0`) are Brownian motions (`IsBrownianReal`) and are mutually independent as
path-valued random variables.

`exists_twoSidedPlanarBM` is the non-vacuity theorem: the predicate is satisfied by explicit
processes on a probability space.  We construct `L, R` from four independent copies of the glued
Lévy–Ciesielski process `wB` (`Wiener.lean`); in the construction every path of `L` and `R` is
continuous on all of `ℝ` and vanishes at `0` (`exists_twoSidedPlanarBM_continuous`).
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.Brownian

@[expose] public section

/-- **Two-sided planar Brownian motion** (Def 1.11 of the source): the four one-sided paths
`t ↦ L(t)`, `t ↦ L(-t)`, `t ↦ R(t)`, `t ↦ R(-t)` on `ℝ≥0` are Brownian motions, and they are
independent as elements of `ℝ≥0 → ℝ`.  The index `(c, s) : Bool × Bool` selects `L` (`c = true`)
or `R`, and forward time (`s = true`) or backward time. -/
structure IsTwoSidedPlanarBM {Ω : Type*} [MeasurableSpace Ω] (L R : ℝ → Ω → ℝ)
    (P : Measure Ω) : Prop where
  brownian : ∀ (c s : Bool), IsBrownianReal
    (fun (t : ℝ≥0) ω => (if c then L else R) (if s then (t : ℝ) else -(t : ℝ)) ω) P
  indep : iIndepFun (fun (i : Bool × Bool) ω (t : ℝ≥0) =>
    (if i.1 then L else R) (if i.2 then (t : ℝ) else -(t : ℝ)) ω) P

/-- The sample space: one glued Lévy–Ciesielski sample per index `(c, s) : Bool × Bool`. -/
abbrev PlanarSpace : Type := Bool × Bool → WSpace

/-- Product measure on `PlanarSpace`. -/
noncomputable def planarMeasure : Measure PlanarSpace := Measure.infinitePi fun _ => wMeasure

instance : IsProbabilityMeasure planarMeasure := by unfold planarMeasure; infer_instance

/-- One coordinate of the planar process: the forward path `t ↦ wB t` for `t ≥ 0` from the
sample at `(c, true)` and the backward path `t ↦ wB (-t)` for `t ≤ 0` from the sample at
`(c, false)` (both vanish at `0`, so the sum is continuous). -/
noncomputable def planarCoord (c : Bool) (t : ℝ) (ω : PlanarSpace) : ℝ :=
  wB t.toNNReal (ω (c, true)) + wB (-t).toNNReal (ω (c, false))

lemma planarCoord_forward (c : Bool) (t : ℝ≥0) (ω : PlanarSpace) :
    planarCoord c (t : ℝ) ω = wB t (ω (c, true)) := by
  have : (-(t : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (by simp)
  simp [planarCoord, wB_zero, this]

lemma planarCoord_backward (c : Bool) (t : ℝ≥0) (ω : PlanarSpace) :
    planarCoord c (-(t : ℝ)) ω = wB t (ω (c, false)) := by
  have : (-(t : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (by simp)
  simp [planarCoord, wB_zero, this]

lemma planarCoord_apply (c s : Bool) (t : ℝ≥0) (ω : PlanarSpace) :
    planarCoord c (if s then (t : ℝ) else -(t : ℝ)) ω = wB t (ω (c, s)) := by
  cases s
  · simpa using planarCoord_backward c t ω
  · simpa using planarCoord_forward c t ω

lemma planarCoord_zero (c : Bool) (ω : PlanarSpace) : planarCoord c 0 ω = 0 := by
  simpa using planarCoord_forward c 0 ω |>.trans (wB_zero _)

lemma continuous_planarCoord (c : Bool) (ω : PlanarSpace) :
    Continuous (fun t : ℝ => planarCoord c t ω) := by
  unfold planarCoord
  have h1 : Continuous fun t : ℝ => (t.toNNReal : ℝ≥0) := by fun_prop
  have h2 : Continuous fun t : ℝ => ((-t).toNNReal : ℝ≥0) := by fun_prop
  exact ((continuous_wB _).comp h1).add ((continuous_wB _).comp h2)

lemma ite_planarCoord (c : Bool) :
    (if c then planarCoord true else planarCoord false) = planarCoord c := by
  cases c <;> rfl

/-- Pushing a Brownian motion forward along a measure preserving map. -/
lemma isBrownianReal_of_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {B : ℝ≥0 → Ω → ℝ} {f : Ω' → Ω}
    (hB : IsBrownianReal B P) (hf : MeasurePreserving f P' P) :
    IsBrownianReal (fun t ω' => B t (f ω')) P' where
  hasLaw I := (hB.hasLaw I).comp hf.hasLaw
  cont := hf.quasiMeasurePreserving.ae hB.cont

/-- The explicit processes `planarCoord true`, `planarCoord false` form a two-sided planar
Brownian motion on `PlanarSpace`. -/
theorem isTwoSidedPlanarBM_planarCoord :
    IsTwoSidedPlanarBM (planarCoord true) (planarCoord false) planarMeasure where
  brownian c s := by
    simp_rw [ite_planarCoord, planarCoord_apply]
    exact isBrownianReal_of_measurePreserving (f := fun ω : PlanarSpace => ω (c, s))
      isBrownianReal_wB
      (measurePreserving_eval_infinitePi (fun _ : Bool × Bool => wMeasure) (c, s))
  indep := by
    have h := iIndepFun_infinitePi (P := fun _ : Bool × Bool => wMeasure)
      (X := fun _ (η : WSpace) (t : ℝ≥0) => wB t η) (fun _ => measurable_wBPath)
    convert h using 3
    · rename_i i ω
      funext t
      rw [ite_planarCoord, planarCoord_apply]
    · rfl

/-- **Existence of two-sided planar Brownian motion** (non-vacuity of `IsTwoSidedPlanarBM`). -/
theorem exists_twoSidedPlanarBM :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (L R : ℝ → Ω → ℝ), IsTwoSidedPlanarBM L R P :=
  ⟨PlanarSpace, inferInstance, planarMeasure, inferInstance, _, _, isTwoSidedPlanarBM_planarCoord⟩

/-- The planar Brownian motion of `exists_twoSidedPlanarBM` can be chosen with every path of `L`
and `R` continuous on `ℝ` and vanishing at `0`. -/
theorem exists_twoSidedPlanarBM_continuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (L R : ℝ → Ω → ℝ), IsTwoSidedPlanarBM L R P ∧
        (∀ ω, Continuous fun t => L t ω) ∧ (∀ ω, Continuous fun t => R t ω) ∧
        (∀ ω, L 0 ω = 0) ∧ (∀ ω, R 0 ω = 0) :=
  ⟨PlanarSpace, inferInstance, planarMeasure, inferInstance, _, _, isTwoSidedPlanarBM_planarCoord,
    continuous_planarCoord true, continuous_planarCoord false, planarCoord_zero true,
    planarCoord_zero false⟩

end

end DirectedUST.Infrastructure.Brownian
