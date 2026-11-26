/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Lemma219.AssemblyBoltz
public import DirectedUST.Internal.Lemma219.PhiSurj
public import DirectedUST.Frozen.Geodesic.LeftRestrictedOrient
public import DirectedUST.Frozen.Geodesic.RightRestrictedOrient

/-!
# Provider for `DirectedUST.lemma_2_19`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Lemma_2_19.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Lemma 2.19 on the encoding walks of the cut maps (AUTO-1). Conjunct 1 (the intrinsic orientation
of each geodesic cut map is the restricted one) is `cut_orient` (`Lemma219/CutOrient.lean`).
Conjunct 2 (conditional independence given `|P| = s`): for `s = 0` the left cut map is the point
(`condIndep_trivial`); for `s ≥ 1` the cut map `Φ = (encL, encR)` is a bijection from
`{w ∈ A_{ℓ,r} : |P| = s}` onto the rectangle of the left and right classes (`phi_injective`,
`cut_mem_classes`, `phi_surjective`) with `|w| + s = |encL w| + |encR w|` (`cut_size_add`), so
the Boltzmann weights factorize (`condIndep_of_rectangle_of_surj`, `Lemma219/AssemblyBoltz.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin

/-- the case `s ≥ 1` of the conditional independence (Lemma 2.19) -/
theorem condIndep_of_rectangle (ℓ r s : ℕ) (hs : 1 ≤ s) :
    (∀ a b : List Step,
      (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
          {w | (leftGeodesicMap w).encodingWalk = a ∧ (rightGeodesicMap w).encodingWalk = b} =
        (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (leftGeodesicMap w).encodingWalk = a} *
          (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (rightGeodesicMap w).encodingWalk = b}) :=
  condIndep_of_rectangle_of_surj ℓ r s hs fun _ _ ha hb => phi_surjective ℓ r s ha hb

theorem lemma_2_19 (ℓ r s : ℕ) :
    (∀ w : List Step, IsA ℓ r w →
      (∀ d, d ∈ (leftGeodesicMap w).orient ↔ d ∈ leftRestrictedOrient w) ∧
      (∀ d, d ∈ (rightGeodesicMap w).orient ↔ d ∈ rightRestrictedOrient w)) ∧
    (∀ a b : List Step,
      (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
          {w | (leftGeodesicMap w).encodingWalk = a ∧ (rightGeodesicMap w).encodingWalk = b} =
        (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (leftGeodesicMap w).encodingWalk = a} *
          (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (rightGeodesicMap w).encodingWalk = b}) :=
  ⟨fun w hw => cut_orient ℓ r w hw, by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact condIndep_trivial ℓ r
    · exact condIndep_of_rectangle ℓ r s hs⟩

end DirectedUST.Internal

end

end
