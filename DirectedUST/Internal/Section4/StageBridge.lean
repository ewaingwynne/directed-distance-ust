module

public import DirectedUST.Internal.Section4.CutLocalityFinalRight
public import DirectedUST.Internal.Section4.Additivity
public import DirectedUST.Internal.Lemma219.CutOrient

/-!
# Bridges from `cut_locality` to the stage conditional independence (packet CM2)

* `fdist_eq_length_of_isA`, `geoLen_iff_fdist`: on `A_{ℓ,r}` the distance `fdist w` is the length of
  the leftmost geodesic, so conditioning on `fdist = d` is conditioning on `|P| = d`.
* `stageBlockL_eq_enc`, `stageBlockR_eq_enc_of_halves`: the stage blocks of `w` are the stage blocks
  of the encoding walks of the cut maps (cut locality), hence functions of `encL w`, `encR w`.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin

section Bridge

variable {ℓ r : ℕ} {w : List Step}

theorem fdist_eq_length_of_leftmostGeodesic (hw : IsA ℓ r w) {P : List MDart}
    (hP : leftmostGeodesic w = some P) : fdist w = P.length := by
  by_cases hne : w = []
  · subst hne
    rw [leftmostGeodesic_nil_eq] at hP
    obtain rfl := (Option.some.inj hP).symm
    simp [fdist, u_ofWalk_nil, dist_self _ (Or.inl rfl : IsVert _ 0)]
  · have := ((isGeo12_iff_dist' hne).1 (real_isGeo12 ℓ r w hw hne hP)).2
    simp [fdist, this]

/-- on `A_{ℓ,r}` the event `|P| = s` is the event `fdist = s` -/
theorem geoLen_iff_fdist (hw : IsA ℓ r w) (s : ℕ) :
    (leftmostGeodesic w).map List.length = some s ↔ fdist w = s := by
  obtain ⟨P, hP⟩ := leftmostGeodesic_some ℓ r w hw
  rw [hP, fdist_eq_length_of_leftmostGeodesic hw hP]
  simp

/-- the left block of stage increments is a function of the encoding walk of the left cut map -/
theorem stageBlockL_eq_enc (hw : IsA ℓ r w) {s : ℕ} (hs : s ≤ ℓ) :
    stageBlockL s w = stageBlockL s (leftGeodesicMap w).encodingWalk := by
  funext i
  unfold stageBlockL stageInc
  have h1 := cut_locality_left hw (i := (i : ℕ)) (by omega)
  have h2 := cut_locality_left hw (i := (i : ℕ) + 1) (by omega)
  have e : -((i : ℕ) : ℤ) - 1 = -(((i : ℕ) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, h1, h2]

/-- the right block of stage increments is a function of the encoding walk of the right cut map
(conditional on the order of the half edges, see `cut_locality_right_of_halves`) -/
theorem stageBlockR_eq_enc_of_halves (hw : IsA ℓ r w)
    (hord : ∀ mR : MData MDart, rightGeodesicMap w = .proper mR →
      mR.halves = (MullinTriangulation.ofWalk w).toData.halves) {s : ℕ} (hs : s ≤ r) :
    stageBlockR s w = stageBlockR s (rightGeodesicMap w).encodingWalk := by
  funext i
  unfold stageBlockR stageInc
  have h1 := cut_locality_right_of_halves hw hord (j := (i : ℕ) + 1) (by omega)
  have h2 := cut_locality_right_of_halves hw hord (j := (i : ℕ)) (by omega)
  have e : ((i : ℕ) : ℤ) + 1 - 1 = ((i : ℕ) : ℤ) := by ring
  push_cast at h1
  rw [e, h1, h2]

end Bridge

end DirectedUST.Internal
