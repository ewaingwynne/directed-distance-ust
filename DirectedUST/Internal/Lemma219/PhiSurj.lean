/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Lemma219.PhiSurjAssembly
public import DirectedUST.Internal.Lemma219.PhiSurjGeoLM

/-!
# Surjectivity of the cut map `Φ` (Lemma 2.19, gluing)

The glued map of a pair `(a, b)` of the left and right classes is cut back along its
literal leftmost geodesic into `(a, b)` (`cut_glue`), so every such pair is the image of a
walk in `A_{ℓ,r}` with `|P| = s` (`phi_surjective`). The two conditional statements of
`PhiSurjAssembly.lean` are closed with `glue_leftmostGeodesic` (`PhiSurjGeoLM.lean`).
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens DirectedUST.Mullin.GM

/-- (GL3) the glued map is cut back along its leftmost geodesic into `(m^L, m^R)` -/
theorem cut_glue {ℓ s r : ℕ} {a b : List Step} (ha : IsLeftClass ℓ s a) (hb : IsRightClass s r b)
    {mL mR : MData MDart} (hL : mullinMap a = .proper mL) (hR : mullinMap b = .proper mR) :
    GeoLen s (glue mL mR).encodingWalk ∧
      (leftGeodesicMap (glue mL mR).encodingWalk).encodingWalk = a ∧
      (rightGeodesicMap (glue mL mR).encodingWalk).encodingWalk = b :=
  cut_glue_of_leftmost ha hb hL hR (glue_leftmostGeodesic ha hb hL hR)

/-- surjectivity of `Φ` onto the product of the left and right classes -/
theorem phi_surjective (ℓ r s : ℕ) {a b : List Step} (ha : IsLeftClass ℓ s a)
    (hb : IsRightClass s r b) :
    ∃ w, IsA ℓ r w ∧ GeoLen s w ∧ (leftGeodesicMap w).encodingWalk = a ∧
      (rightGeodesicMap w).encodingWalk = b :=
  phi_surjective_of_leftmost ℓ r s ha hb fun _ _ _ _ ha' hb' hL hR =>
    glue_leftmostGeodesic ha' hb' hL hR

end DirectedUST.Internal

end

end
