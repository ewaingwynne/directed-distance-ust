module

public import DirectedUST.Infrastructure.Brownian.Wiener
public import DirectedUST.Frozen.Brownian.IsTwoSidedPlanarBM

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

/-! `IsTwoSidedPlanarBM` is the frozen anchor `DirectedUST.IsTwoSidedPlanarBM`
(`DirectedUST/Frozen/Brownian/IsTwoSidedPlanarBM.lean`, ruling R4). -/

/-- The sample space: one glued Lévy–Ciesielski sample per index `(c, s) : Bool × Bool`. -/
abbrev PlanarSpace : Type := Bool × Bool → WSpace

/-- Product measure on `PlanarSpace`. -/
noncomputable def planarMeasure : Measure PlanarSpace := Measure.infinitePi fun _ => wMeasure

instance : IsProbabilityMeasure planarMeasure := by unfold planarMeasure; infer_instance

/-- Pushing a Brownian motion forward along a measure preserving map. -/
lemma isBrownianReal_of_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {B : ℝ≥0 → Ω → ℝ} {f : Ω' → Ω}
    (hB : IsBrownianReal B P) (hf : MeasurePreserving f P' P) :
    IsBrownianReal (fun t ω' => B t (f ω')) P' where
  hasLaw I := (hB.hasLaw I).comp hf.hasLaw
  cont := hf.quasiMeasurePreserving.ae hB.cont

end

end DirectedUST.Infrastructure.Brownian
