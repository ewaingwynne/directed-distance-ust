module

public import DirectedUST.Internal.Lemma219.PhiInjGen
public import DirectedUST.Internal.Lemma219.CutMullin
public import DirectedUST.Internal.Lemma219.CutClasses
public import DirectedUST.Internal.Section4.StageBoundary
public import DirectedUST.Infrastructure.Mullin.Generic.Reconstruct

/-!
# Injectivity of Φ (packet LG17, part 2: the real instance)

* `iso_of_cut_iso` (**INJ**): two maps of `A_{ℓ,r}` with the same geodesic length whose left and
  right cut maps are isomorphic are isomorphic (as Mullin maps, marks included).
* `phi_injective`: for `w, w' ∈ A_{ℓ,r}` with `GeoLen s`, `encL w = encL w'` and `encR w = encR w'`
  imply `w = w'`.

The proof is the piecewise isomorphism `PhiInjGen.lean`: the generic data `CutIsoData` is supplied
by `real_cut_all` (the cut of the real Mullin datum, both restrictions Mullin, the tree of the right
cut map, and the corner-corrected `σ`-interleaving `sig_glue`, which is the non-vacuity of
`GlueSigEq`).  The path `P` is intrinsic in the left cut map as its counterclockwise boundary arc
(`IsCut.left_ccwArc`), and is `ba` of the right cut map (`IsCut.right_baSeg`); the marks `v̄`,
`ē` of
a map of `A_{ℓ,r}` are `vidx = ℓ`, `ebar = none` (Lemma 2.3), so they are common to `m` and `m'`.
The degenerate case `P = []` (`s = 0`) is the case where the right cut map is `m` itself.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

/-- the dart list of the left set of the cut of `ofWalk w` along `P` -/
abbrev realSL (w : List Step) (P : List MDart) : List MDart :=
  leftDarts (MullinTriangulation.ofWalk w)
    ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P

/-- the dart list of the right set of the cut of `ofWalk w` along `P` -/
abbrev realSR (w : List Step) (P : List MDart) : List MDart :=
  rightDarts (MullinTriangulation.ofWalk w)
    ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P

/-- the tree indicator of the right cut map -/
def realTrR (w : List Step) (P : List MDart) : MDart → Bool := fun y =>
  (MullinTriangulation.ofWalk w).inT y ||
    (P.map (MullinTriangulation.ofWalk w).edgeId).contains ((MullinTriangulation.ofWalk w).edgeId y)

/-- **The real data of a nondegenerate geodesic cut**, in the generic notation: the cut maps are
`injCutL`, `injCutR` of `toData`, both are Mullin, the tree of the right map is as required, and
the rotation of `m` is the corner-corrected interleaving (`sig_glue`). -/
theorem real_cut_all (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) (hne : w ≠ []) {P : List MDart}
    (hP : leftmostGeodesic w = some P) (hPne : P ≠ []) :
    ∃ _hic : IsCut (ofWalk_isMullin w hne) P (realSL w P) (realSR w P),
      leftGeodesicMap w =
        .proper (injCutL (MullinTriangulation.ofWalk w).toData (realSL w P)) ∧
      rightGeodesicMap w = .proper (injCutR (MullinTriangulation.ofWalk w).toData P (realSR w P)
        (realTrR w P)) ∧
      (injCutL (MullinTriangulation.ofWalk w).toData (realSL w P)).IsMullin ∧
      (injCutR (MullinTriangulation.ofWalk w).toData P (realSR w P) (realTrR w P)).IsMullin ∧
      (∀ d ∈ realSR w P, realTrR w P d = true ↔
        ((MullinTriangulation.ofWalk w).toData.tree d = true ∨ d ∈ P ∨
          (MullinTriangulation.ofWalk w).toData.alp d ∈ P)) ∧
      GlueSigEq (MullinTriangulation.ofWalk w).toData P (realSL w P) (realSR w P)
        (realTrR w P) := by
  obtain ⟨hic, hL, hR⟩ := real_cut_pack ℓ r w hw hne hP hPne
  obtain ⟨mL, mR, hL', hR', hmL, hmR⟩ := real_cut_isMullin ℓ r w hw hne hP hPne
  have e1 : mL = injCutL (MullinTriangulation.ofWalk w).toData (realSL w P) :=
    MMap.proper.inj (hL'.symm.trans hL)
  have e2 : mR = injCutR (MullinTriangulation.ofWalk w).toData P (realSR w P) (realTrR w P) :=
    MMap.proper.inj (hR'.symm.trans hR)
  subst e1 e2
  refine ⟨hic, hL, hR, hmL, hmR, fun x hx => ?_, fun x hx => ?_⟩
  · exact rightTree_iff (toData_geo ℓ r hw hne hP).2.2 (rightDarts_subset _ _ x hx)
  · have := sig_glue w P ℓ r hw hP hL hR hx
    refine (rfl : (MullinTriangulation.ofWalk w).toData.sig x =
      (MullinTriangulation.ofWalk w).sig x).trans (this.trans ?_)
    congr

/-- the marked vertex of a map of `A_{ℓ,r}` is at distance `ℓ` from `x¹` along `ba`
(the yellow arc of Lemma 2.3 has length `-min L = ℓ`) -/
theorem toData_vidx_of_isA {ℓ r : ℕ} {w : List Step} (hw : IsA ℓ r w) :
    (MullinTriangulation.ofWalk w).toData.vidx = ℓ := by
  have h1 := (lemma_2_3 w).1
  have h2 := (walkMin_of_isA hw).1
  have h3 : (((MullinTriangulation.ofWalk w).toData.vidx : ℕ) : ℤ) = (ℓ : ℤ) := by
    rw [toData_vidx, h1, h2]; simp
  exact_mod_cast h3

/-- a map of `A_{ℓ,r}` has no marked half edge (the blue arc has length `R(n) - min R = 0`) -/
theorem toData_ebar_of_isA {ℓ r : ℕ} {w : List Step} (hw : IsA ℓ r w) :
    (MullinTriangulation.ofWalk w).toData.ebar = none := by
  have h1 := (lemma_2_3 w).2.2.2
  have h2 := (walkMin_of_isA hw).2
  have h3 : listWalkAt w w.length = (-(ℓ : ℤ), -(r : ℤ)) := by
    unfold listWalkAt
    rw [List.take_length]
    exact hw.1
  rw [h3, h2] at h1
  have h4 : (MullinTriangulation.ofWalk w).upperRight.length = 0 := by
    have : (((MullinTriangulation.ofWalk w).upperRight.length : ℕ) : ℤ) = 0 := by
      rw [h1]; simp
    exact_mod_cast this
  exact ebar_none_of_upperRight (List.length_eq_zero_iff.1 h4)

/-- **INJ, proper case.**  For nondegenerate maps of `A_{ℓ,r}`, isomorphic cut maps give isomorphic
maps. -/
theorem iso_of_real_cut_iso {ℓ r : ℕ} {w w' : List Step} (hw : IsA ℓ r w) (hw' : IsA ℓ r w')
    (hne : w ≠ []) (hne' : w' ≠ []) {P P' : List MDart} (hP : leftmostGeodesic w = some P)
    (hP' : leftmostGeodesic w' = some P') (hPne : P ≠ []) (hPne' : P' ≠ [])
    (hL : MData.Iso (injCutL (MullinTriangulation.ofWalk w).toData (realSL w P))
      (injCutL (MullinTriangulation.ofWalk w').toData (realSL w' P')))
    (hR : MData.Iso (injCutR (MullinTriangulation.ofWalk w).toData P (realSR w P) (realTrR w P))
      (injCutR (MullinTriangulation.ofWalk w').toData P' (realSR w' P') (realTrR w' P'))) :
    MMap.Iso (mullinMap w) (mullinMap w') := by
  obtain ⟨hic, -, -, hML, hMR, htr, hgl⟩ := real_cut_all ℓ r w hw hne hP hPne
  obtain ⟨hic', -, -, hML', hMR', htr', hgl'⟩ := real_cut_all ℓ r w' hw' hne' hP' hPne'
  obtain ⟨fL, hfL, -, -⟩ := hL
  obtain ⟨fR, hfR, -, -⟩ := hR
  let X : CutIsoData (ofWalk_isMullin w hne) (ofWalk_isMullin w' hne') P (realSL w P) (realSR w P)
      P' (realSL w' P') (realSR w' P') (realTrR w P) (realTrR w' P') :=
    { hc := hic, hc' := hic', htrR := htr, htrR' := htr', hgl := hgl, hgl' := hgl'
      hML := hML, hMR := hMR, hML' := hML', hMR' := hMR', fL := fL, fR := fR
      hfL := hfL, hfR := hfR }
  have hmw : mullinMap w = .proper (MullinTriangulation.ofWalk w).toData := by
    simp [mullinMap, hne]
  have hmw' : mullinMap w' = .proper (MullinTriangulation.ofWalk w').toData := by
    simp [mullinMap, hne']
  rw [hmw, hmw']
  refine ⟨X.pwMap, X.isUnmarkedIso, ?_, ?_⟩
  · rw [toData_vidx_of_isA hw, toData_vidx_of_isA hw']
  · rw [toData_ebar_of_isA hw, toData_ebar_of_isA hw']
    rfl

/-- the leftmost geodesic of a map of `GeoLen s` is a path of length `s` -/
theorem geoLen_some {ℓ r s : ℕ} {w : List Step} (hw : IsA ℓ r w) (hs : GeoLen s w) :
    ∃ P, leftmostGeodesic w = some P ∧ P.length = s := by
  obtain ⟨P, hP⟩ := leftmostGeodesic_some ℓ r w hw
  refine ⟨P, hP, ?_⟩
  unfold GeoLen at hs
  rw [hP] at hs
  exact Option.some.inj hs

theorem ne_nil_of_geo_ne_nil {w : List Step} {P : List MDart} (hP : leftmostGeodesic w = some P)
    (hPne : P ≠ []) : w ≠ [] := by
  rintro rfl
  rw [leftmostGeodesic_nil_eq] at hP
  exact hPne (Option.some.inj hP).symm

/-- **`iso_of_cut_iso`** (INJ): two maps in `A_{ℓ,r}` with the same geodesic length whose left and
right cut maps are isomorphic are isomorphic.  The piecewise map is an isomorphism by `sig_glue`;
`P` is intrinsic in `m^L` (its counterclockwise boundary arc), so the two partial isomorphisms
agree on `P`. -/
theorem iso_of_cut_iso {w w' : List Step} {ℓ r s : ℕ} (hw : IsA ℓ r w) (hw' : IsA ℓ r w')
    (hs : GeoLen s w) (hs' : GeoLen s w')
    (hL : MMap.Iso (leftGeodesicMap w) (leftGeodesicMap w'))
    (hR : MMap.Iso (rightGeodesicMap w) (rightGeodesicMap w')) :
    MMap.Iso (mullinMap w) (mullinMap w') := by
  obtain ⟨P, hP, hPs⟩ := geoLen_some hw hs
  obtain ⟨P', hP', hPs'⟩ := geoLen_some hw' hs'
  by_cases hPne : P = []
  · have hPne' : P' = [] := by
      rw [← List.length_eq_zero_iff, hPs', ← hPs, hPne]; rfl
    subst hPne hPne'
    rw [(cutMaps_of_nil w hP).2, (cutMaps_of_nil w' hP').2] at hR
    exact hR
  · have hPne' : P' ≠ [] := by
      intro h0
      apply hPne
      rw [← List.length_eq_zero_iff, hPs, ← hPs', h0]; rfl
    have hne := ne_nil_of_geo_ne_nil hP hPne
    have hne' := ne_nil_of_geo_ne_nil hP' hPne'
    obtain ⟨-, eL, eR, -⟩ := real_cut_all ℓ r w hw hne hP hPne
    obtain ⟨-, eL', eR', -⟩ := real_cut_all ℓ r w' hw' hne' hP' hPne'
    rw [eL, eL'] at hL
    rw [eR, eR'] at hR
    exact iso_of_real_cut_iso hw hw' hne hne' hP hP' hPne hPne' hL hR

/-- **`phi_injective`**: the map `Φ` (the pair of encoding walks of the two geodesic cut maps) is
injective on `{w ∈ A_{ℓ,r} : GeoLen s w}`. -/
theorem phi_injective (ℓ r s : ℕ) {w w' : List Step} (hw : IsA ℓ r w) (hw' : IsA ℓ r w')
    (hs : GeoLen s w) (hs' : GeoLen s w')
    (hL : (leftGeodesicMap w).encodingWalk = (leftGeodesicMap w').encodingWalk)
    (hR : (rightGeodesicMap w).encodingWalk = (rightGeodesicMap w').encodingWalk) : w = w' := by
  have hp27 := DirectedUST.prop_2_7
  obtain ⟨P, hP, hPs⟩ := geoLen_some hw hs
  obtain ⟨P', hP', hPs'⟩ := geoLen_some hw' hs'
  by_cases hPne : P = []
  · have hPne' : P' = [] := by
      rw [← List.length_eq_zero_iff, hPs', ← hPs, hPne]; rfl
    subst hPne hPne'
    rw [(cutMaps_of_nil w hP).2, (cutMaps_of_nil w' hP').2] at hR
    rw [(hp27.1 w).2.2, (hp27.1 w').2.2] at hR
    exact hR
  · have hPne' : P' ≠ [] := by
      intro h0
      apply hPne
      rw [← List.length_eq_zero_iff, hPs, ← hPs', h0]; rfl
    have hne := ne_nil_of_geo_ne_nil hP hPne
    have hne' := ne_nil_of_geo_ne_nil hP' hPne'
    obtain ⟨-, eL, eR, hML, hMR, -⟩ := real_cut_all ℓ r w hw hne hP hPne
    obtain ⟨-, eL', eR', hML', hMR', -⟩ := real_cut_all ℓ r w' hw' hne' hP' hPne'
    rw [eL, eL'] at hL
    rw [eR, eR'] at hR
    have hL1 : MData.Iso (injCutL (MullinTriangulation.ofWalk w).toData (realSL w P))
        (injCutL (MullinTriangulation.ofWalk w').toData (realSL w' P')) :=
      iso_of_encodingWalk_eq hML hML' hL
    have hR1 : MData.Iso
        (injCutR (MullinTriangulation.ofWalk w).toData P (realSR w P) (realTrR w P))
        (injCutR (MullinTriangulation.ofWalk w').toData P' (realSR w' P') (realTrR w' P')) :=
      iso_of_encodingWalk_eq hMR hMR' hR
    have hI := iso_of_real_cut_iso hw hw' hne hne' hP hP' hPne hPne' hL1 hR1
    have e := (hp27.2.2 MDart MDart (mullinMap w) (mullinMap w') (hp27.1 w).1 (hp27.1 w').1 hI)
    rw [(hp27.1 w).2.2, (hp27.1 w').2.2] at e
    exact e

end DirectedUST.Internal
