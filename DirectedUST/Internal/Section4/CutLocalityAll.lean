module

public import DirectedUST.Internal.Section4.CutLocalityFinalRight
public import DirectedUST.Internal.Lemma219.RightHalves

/-!
# Cut locality, unconditional (packet LG11 / CM)

`hord` (`halves_rightGeodesicMap`) removes the hypothesis of `cut_locality_of_halves_order`:

* `cut_locality_right`: the right stage distances `x_j`, `0 ≤ j ≤ r`, of an `A_{ℓ,r}`-walk are those
  of the encoding walk of the right cut map;
* `cut_locality`: the statement of Appendix B of `SEC45-design.md`, both sides.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin

/-- **Right cut locality** (unconditional). -/
theorem cut_locality_right {ℓ r : ℕ} {w : List Step} (hw : IsA ℓ r w) {j : ℕ} (hj : j ≤ r) :
    dStage w (xStage w (j : ℤ)) =
      dStage (rightGeodesicMap w).encodingWalk (xStage (rightGeodesicMap w).encodingWalk (j : ℤ)) :=
  cut_locality_right_of_halves hw (halves_rightGeodesicMap hw) hj

/-- **Cut locality** (Appendix B statement): the stage distances of `w ∈ A_{ℓ,r}` are those of the
encoding walks of the left and right geodesic maps. -/
theorem cut_locality (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) :
    (∀ i : ℕ, i ≤ ℓ → dStage w (xStage w (-(i : ℤ))) =
        dStage (leftGeodesicMap w).encodingWalk (xStage (leftGeodesicMap w).encodingWalk (-(i : ℤ)))) ∧
    (∀ j : ℕ, j ≤ r → dStage w (xStage w j) =
        dStage (rightGeodesicMap w).encodingWalk (xStage (rightGeodesicMap w).encodingWalk j)) :=
  cut_locality_of_halves_order ℓ r w hw (halves_rightGeodesicMap hw)

end DirectedUST.Internal
