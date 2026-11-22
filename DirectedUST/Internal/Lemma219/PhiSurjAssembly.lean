module

public import DirectedUST.Internal.Lemma219.PhiSurjCut2
public import DirectedUST.Internal.Lemma219.PhiSurjCut
public import DirectedUST.Infrastructure.Mullin.Geodesic.GlueCounts

/-!
# Assembly of `cut_glue` and `phi_surjective` from the leftmost-geodesic statement (packet LG18c)

The explicit hypothesis `hlm` (proved by packet LG18b as `glue_leftmostGeodesic`) says that the
glued datum is isomorphic (marks included) to the intrinsic datum of its encoding walk, by an
isomorphism carrying the glued path `glueP mL mR` onto the literal leftmost geodesic.

* `cut_glue_of_leftmost`: under it, the glue is cut back along its leftmost geodesic into `a`, `b`
  (Lemma 2.19, `#inverse-membership`): `GeoLen s w ∧ encL w = a ∧ encR w = b`,
  `w = (glue mL mR).encodingWalk`;
* `phi_surjective_of_leftmost`: the surjectivity of `Φ` (`#bijection`), assuming the same statement
  for every pair of classes.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens DirectedUST.Mullin.GM

/-- **`cut_glue`, conditional on the leftmost geodesic of the glue.** -/
theorem cut_glue_of_leftmost {ℓ s r : ℕ} {a b : List Step} (ha : IsLeftClass ℓ s a)
    (hb : IsRightClass s r b) {mL mR : MData MDart} (hL : mullinMap a = .proper mL)
    (hR : mullinMap b = .proper mR)
    (hlm : ∃ F, MData.IsIso F (glue mL mR)
      (MullinTriangulation.ofWalk (glue mL mR).encodingWalk).toData ∧
      leftmostGeodesic (glue mL mR).encodingWalk = some ((glueP mL mR).map F)) :
    GeoLen s (glue mL mR).encodingWalk ∧
      (leftGeodesicMap (glue mL mR).encodingWalk).encodingWalk = a ∧
      (rightGeodesicMap (glue mL mR).encodingWalk).encodingWalk = b := by
  have G := GlueGood.of_classes ha hb hL hR
  have hg : (glue mL mR).IsMullin := glue_isMullin ha hb hL hR
  have hp27 := DirectedUST.prop_2_7
  obtain ⟨hA, -⟩ := glue_encodingWalk ha hb hL hR
  obtain ⟨F, hF, hP⟩ := hlm
  have hc := glue_isCut G hg
  have hPne : (glueP mL mR).map F ≠ [] := by simpa using hc.ne
  have hne : (glue mL mR).encodingWalk ≠ [] := ne_nil_of_geo_ne_nil hP hPne
  have hm' := ofWalk_isMullin (glue mL mR).encodingWalk hne
  have T := Transport.of_isUnmarkedIso hg hm' hF.1
  obtain ⟨hs1, hA1, hmL, hmL1, hgeo, hlen, huniq⟩ := ha
  obtain ⟨-, hA2, hmR, hmR1, hgeoR⟩ := hb
  have e1 : mL = hmL := MMap.proper.inj (hL.symm.trans hmL1)
  have e2 : mR = hmR := MMap.proper.inj (hR.symm.trans hmR1)
  subst e1 e2
  have hlenP : (glueP mL mR).length = s := by simpa using hlen
  obtain ⟨hvL, hbaL, -⟩ := marks_of_isA hA1 hL
  obtain ⟨hvR, -, -⟩ := marks_of_isA hA2 hR
  have heL : mL.ebar = none := by
    rw [← (proper_toData hL).2]; exact toData_ebar_of_isA hA1
  have heR : mR.ebar = none := by
    rw [← (proper_toData hR).2]; exact toData_ebar_of_isA hA2
  obtain ⟨trR, htrR⟩ := exists_trR mL mR
  obtain ⟨hic', hLL, hRR, hML', hMR', htr', -⟩ := real_cut_all ℓ r _ hA hne hP hPne
  have hbaG : (glue mL mR).baSeg.length = ℓ := by rw [glue_baSeg G, List.length_map, hbaL]
  have hencL : mL.encodingWalk = a := by
    have := (hp27.1 a).2.2
    rw [hL] at this
    exact this
  have hencR : mR.encodingWalk = b := by
    have := (hp27.1 b).2.2
    rw [hR] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · unfold GeoLen
    rw [hP]
    simpa using hlen
  · rw [hLL]
    have hI1 : MData.Iso (injCutL (glue mL mR) (glueSL mL mR)) (injCutL
        (MullinTriangulation.ofWalk (glue mL mR).encodingWalk).toData
        (realSL (glue mL mR).encodingWalk ((glueP mL mR).map F))) :=
      ⟨F, injCutL_unmarkedIso T hc hic', by simp only [restrict_vidx, T.length_baSeg], rfl⟩
    have hI2 : MData.Iso (injCutL (glue mL mR) (glueSL mL mR)) mL :=
      ⟨unl mL mR, (glue_cut_left G hg).1, by simp only [restrict_vidx]; rw [hbaG, hvL], by
        rw [heL]; rfl⟩
    change (injCutL _ _).encodingWalk = a
    rw [← encodingWalk_iso_invariant (glue_cut_left G hg).2 hML' hI1,
      encodingWalk_iso_invariant (glue_cut_left G hg).2 G.hL hI2, hencL]
  · rw [hRR]
    have hI1 : MData.Iso (injCutR (glue mL mR) (glueP mL mR) (glueSR mL mR) trR) (injCutR
        (MullinTriangulation.ofWalk (glue mL mR).encodingWalk).toData ((glueP mL mR).map F)
        (realSR (glue mL mR).encodingWalk ((glueP mL mR).map F))
        (realTrR (glue mL mR).encodingWalk ((glueP mL mR).map F))) :=
      ⟨F, injCutR_unmarkedIso T hc hic' htrR htr', by simp only [restrict_vidx, List.length_map],
        rfl⟩
    have hI2 : MData.Iso (injCutR (glue mL mR) (glueP mL mR) (glueSR mL mR) trR) mR :=
      ⟨unemb mL mR, (glue_cut_right G hg htrR).1, by
        simp only [restrict_vidx]; rw [hlenP, hvR], by rw [heR]; rfl⟩
    change (injCutR _ _ _ _).encodingWalk = b
    rw [← encodingWalk_iso_invariant (glue_cut_right G hg htrR).2 hMR' hI1,
      encodingWalk_iso_invariant (glue_cut_right G hg htrR).2 G.hR hI2, hencR]

/-- **`phi_surjective`, conditional on the leftmost geodesic of every glue** (distinct name): if
the leftmost-geodesic statement `hlm` holds for the glue of every pair of classes
(`IsLeftClass ℓ s`, `IsRightClass s r`, nonempty by the classes), then `Φ` is surjective onto the
product of the classes. -/
theorem phi_surjective_of_leftmost (ℓ r s : ℕ) {a b : List Step} (ha : IsLeftClass ℓ s a)
    (hb : IsRightClass s r b)
    (H : ∀ (a' b' : List Step) (mL mR : MData MDart), IsLeftClass ℓ s a' → IsRightClass s r b' →
      mullinMap a' = .proper mL → mullinMap b' = .proper mR →
      ∃ F, MData.IsIso F (glue mL mR)
        (MullinTriangulation.ofWalk (glue mL mR).encodingWalk).toData ∧
        leftmostGeodesic (glue mL mR).encodingWalk = some ((glueP mL mR).map F)) :
    ∃ w, IsA ℓ r w ∧ GeoLen s w ∧ (leftGeodesicMap w).encodingWalk = a ∧
      (rightGeodesicMap w).encodingWalk = b := by
  obtain ⟨mL, hL, -⟩ : ∃ m, mullinMap a = .proper m ∧ True :=
    let ⟨m, hm, _⟩ := ha.2.2; ⟨m, hm, trivial⟩
  obtain ⟨mR, hR, -⟩ : ∃ m, mullinMap b = .proper m ∧ True :=
    let ⟨m, hm, _⟩ := hb.2.2; ⟨m, hm, trivial⟩
  exact ⟨(glue mL mR).encodingWalk, (glue_encodingWalk ha hb hL hR).1,
    cut_glue_of_leftmost ha hb hL hR (H a b mL mR ha hb hL hR)⟩

end DirectedUST.Internal
