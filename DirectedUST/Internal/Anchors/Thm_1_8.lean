/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Section4.StageCISealed
public import DirectedUST.Internal.Thm18.Assembly

/-!
# Provider for `DirectedUST.thm_1_8`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Thm_1_8.lean`.

Theorem 1.8: `thm_1_8_of_CI` (`Internal/Thm18/Assembly.lean`: `AnalyticData fpm gpm` from Lemmas
5.2, 5.3, 5.5 and Thm 1.7 (3), (4), then `analytic_core`), with `Lemma219CI` discharged by the
sealed `lemma_2_19`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

theorem thm_1_8 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    (Integrable (fun ω => ((X ω 1 - X ω 0 : ℤ) : ℝ)) walkLaw ∧ ∫ ω, ((X ω 1 - X ω 0 : ℤ) : ℝ) ∂walkLaw = 0) ∧
    (Integrable (fun ω => ((X ω 0 - X ω (-1) : ℤ) : ℝ)) walkLaw ∧
      ∫ ω, ((X ω 0 - X ω (-1) : ℤ) : ℝ) ∂walkLaw = 0) ∧
    ∃ c : ℝ, 0 < c ∧
      ((fun x : ℝ => walkLaw.real {ω | x ≤ ((X ω 1 - X ω 0 : ℤ) : ℝ)} - c * x ^ (-(3 / 2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) ∧
      ((fun x : ℝ => walkLaw.real {ω | ((X ω 0 - X ω (-1) : ℤ) : ℝ) ≤ -x} - c * x ^ (-(3 / 2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) :=
  thm_1_8_of_CI lemma219CI X hX hB

end DirectedUST.Internal

end

end
