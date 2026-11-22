module

public import DirectedUST.Internal.Lemma219.CutOrient
public import DirectedUST.Frozen.Geodesic.LeftGeodesicMap
public import DirectedUST.Frozen.Geodesic.RightGeodesicMap
public import DirectedUST.Frozen.MullinMap.MMap_size
public import DirectedUST.Frozen.MullinMap.MMap_encodingWalk
public import DirectedUST.Frozen.Anchors.Prop_2_7

/-!
# Size additivity of the geodesic cut (packet LG16, part 1)

`cut_size_add` (the identity (2.25) of Lemma 2.19): for `w ∈ A_{ℓ,r}` whose leftmost geodesic has
length `s`, `|w| + s = |encL w| + |encR w|`.  Generic form `IsCut.size_add`: the size
`2E + H − |ba|` is additive under a geodesic cut up to the `|P|` common edges (Euler additivity of
edge counts, no half edge on the left, all half edges on the right, `|ba(m^L)| = |ba(m)|`,
`|ba(m^R)| = |P|`), then `prop_2_7` (encoding walk length = size).

# Distance transfer along `P` (packet LG16, part 2: the `SDP = s` clause of `cut_mem_classes`)

* `IsCut.right_isGeo12`, `cut_right_isGeo12`: `P` is a directed geodesic `x¹ → x²` of `m^R`, and
  `ba(m^R) = P` has length `s` (a path of `m^R` is a path of `m`: orientation by `cut_orient`,
  vertices by the restriction correspondence).
* `IsCut.left_path_ge`, `cut_left_path_ge`: every directed path `x¹ → x²` of `m^L` has length at
  least `s`.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

theorem size_arith (nm nL nR HL HR Hm b p : ℕ) (hE : nm / 2 + p = nL / 2 + nR / 2)
    (h1 : 2 ∣ nm) (h2 : 2 ∣ nL) (h3 : 2 ∣ nR) (hbL : b ≤ nL) (hP : p ≤ nR) (hbM : b ≤ nm)
    (hHL : HL = 0) (hHR : HR = Hm) :
    (2 * (nL / 2) + HL - b) + (2 * (nR / 2) + HR - p) = (2 * (nm / 2) + Hm - b) + p := by
  omega

section SizeGen

variable {D : Type} [DecidableEq D] {m : MData D} {h : m.IsMullin} {P SL SR : List D}

namespace IsCut

variable (hc : IsCut h P SL SR)
include hc

/-- **(2.25), generic form.**  Cutting along `P` adds the sizes of the pieces up to the `|P|`
common edges. -/
theorem size_add (trL trR : D → Bool) (c1L c2L c1R c2R : D) (vL vR : ℕ)
    (hcL : RConn (restrict m SL trL c1L c2L vL)) (hcR : RConn (restrict m SR trR c1R c2R vR))
    (hbaL : (restrict m SL trL c1L c2L vL).baSeg = m.baSeg)
    (hbaR : (restrict m SR trR c1R c2R vR).baSeg = P) :
    (restrict m SL trL c1L c2L vL).size + (restrict m SR trR c1R c2R vR).size =
      m.size + P.length := by
  have hcs := hc.cutSplit trL trR c1L c2L c1R c2R vL vR hcL hcR
  obtain ⟨-, hE, -⟩ := euler_add (mL := restrict m SL trL c1L c2L vL)
    (mR := restrict m SR trR c1R c2R vR) h hcs rfl rfl
  have hev := (rotSys_of_isMullin h).two_dvd_nfcOf
  have hevL := (rotSys_restrict h hc.subL hc.ndL hc.alpL trL c1L c2L vL).two_dvd_nfcOf
  have hevR := (rotSys_restrict h hc.subR hc.ndR hc.alpR trR c1R c2R vR).two_dvd_nfcOf
  unfold nfcOf at hev hevL hevR
  simp only [restrict_dom, restrict_alp] at hE hevL hevR
  have hE' : (m.dom.filter fun x => m.alp x ≠ x).length / 2 + P.length =
      (SL.filter fun x => m.alp x ≠ x).length / 2 + (SR.filter fun x => m.alp x ≠ x).length / 2 :=
    hE
  have hev' : 2 ∣ (m.dom.filter fun x => m.alp x ≠ x).length := hev
  have hevL' : 2 ∣ (SL.filter fun x => m.alp x ≠ x).length := hevL
  have hevR' : 2 ∣ (SR.filter fun x => m.alp x ≠ x).length := hevR
  clear hE hev hevL hevR
  -- halves
  have hhL : (SL.filter fun x => m.alp x = x).length = 0 := by
    apply List.length_eq_zero_iff.2
    apply List.eq_nil_iff_forall_not_mem.2
    intro d hd
    rw [List.mem_filter] at hd
    exact hc.half_not_SL (hc.subL hd.1) (by simpa using hd.2) hd.1
  have hhR : (SR.filter fun x => m.alp x = x).length =
      (m.dom.filter fun x => m.alp x = x).length := by
    apply le_antisymm
    · apply List.Nodup.length_le_of_subset (hc.ndR.filter _)
      intro d hd
      rw [List.mem_filter] at hd ⊢
      exact ⟨hc.subR hd.1, hd.2⟩
    · apply List.Nodup.length_le_of_subset (h.nodup.filter _)
      intro d hd
      rw [List.mem_filter] at hd ⊢
      exact ⟨hc.half_mem_SR hd.1 (by simpa using hd.2), hd.2⟩
  -- the arcs
  have hbaLe : m.baSeg.length ≤ (SL.filter fun x => m.alp x ≠ x).length := by
    apply List.Nodup.length_le_of_subset h.baSeg_nodup
    intro d hd
    rw [List.mem_filter]
    refine ⟨(hc.memL d).2 ⟨h.baSeg_subset_dom hd, Or.inl (List.mem_append.2 (Or.inl hd))⟩, ?_⟩
    simpa using fun hh => h.alp_ne_of_tree (h.baSeg_subset_dom hd) (h.tree_baSeg d hd) hh
  have hPLe : P.length ≤ (SR.filter fun x => m.alp x ≠ x).length := by
    apply List.Nodup.length_le_of_subset hc.P_nodup
    intro d hd
    rw [List.mem_filter]
    refine ⟨(hc.memR d).2 ⟨hc.P_sub_dom hd, Or.inl hd⟩, ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    rw [← qd_eq_getElem m hi]
    simpa using fun hh => alp_qd_ne h hc.path hi hh
  have hbaLeM : m.baSeg.length ≤ (m.dom.filter fun x => m.alp x ≠ x).length := by
    refine le_trans hbaLe (List.Nodup.length_le_of_subset (hc.ndL.filter _) ?_)
    intro d hd
    rw [List.mem_filter] at hd ⊢
    exact ⟨hc.subL hd.1, hd.2⟩
  unfold MData.size
  simp only [restrict_dom, restrict_alp, hbaL, hbaR]
  exact size_arith _ _ _ _ _ _ _ _ hE' hev' hevL' hevR' hbaLe hPLe hbaLeM hhL hhR

end IsCut

end SizeGen


/-- the length-zero geodesic: the degenerate branch of the cut maps -/
theorem cutMaps_of_nil (w : List Step) (hP : leftmostGeodesic w = some []) :
    leftGeodesicMap w = .point ∧ rightGeodesicMap w = mullinMap w := by
  unfold leftGeodesicMap rightGeodesicMap geodesicCutMaps
  rw [hP]
  simp

/-- the frozen predicate `GeoLen` of the design: the leftmost geodesic has length `s` -/
abbrev GeoLen (s : ℕ) (w : List Step) : Prop := (leftmostGeodesic w).map List.length = some s

/-- **`cut_size_add`** (2.25): `|w| + s = |E^L-walk| + |E^R-walk|`. -/
theorem cut_size_add (ℓ r s : ℕ) (w : List Step) (hw : IsA ℓ r w) (hs : GeoLen s w) :
    w.length + s =
      (leftGeodesicMap w).encodingWalk.length + (rightGeodesicMap w).encodingWalk.length := by
  obtain ⟨P, hP⟩ := leftmostGeodesic_some ℓ r w hw
  have hsP : P.length = s := by
    unfold GeoLen at hs
    rw [hP] at hs
    exact Option.some.inj hs
  have hp27 := DirectedUST.prop_2_7
  by_cases hPne : P = []
  · subst hPne
    obtain ⟨hL, hR⟩ := cutMaps_of_nil w hP
    rw [hL, hR, ← hsP]
    have e : (mullinMap w).encodingWalk = w := (hp27.1 w).2.2
    change w.length + ([] : List MDart).length =
      ([] : List Step).length + (mullinMap w).encodingWalk.length
    rw [e]
    simp
  · have hne : w ≠ [] := by
      rintro rfl
      rw [leftmostGeodesic_nil_eq] at hP
      exact hPne (Option.some.inj hP).symm
    obtain ⟨hic, hL, hR⟩ := real_cut_pack ℓ r w hw hne hP hPne
    have hmw : mullinMap w = .proper (MullinTriangulation.ofWalk w).toData := by
      simp [mullinMap, hne]
    have hIL := cut_isMullin_left ℓ r w hw
    have hIR := cut_isMullin_right ℓ r w hw
    have e1 := (hp27.2.1 MDart (leftGeodesicMap w) hIL).1
    have e2 := (hp27.2.1 MDart (rightGeodesicMap w) hIR).1
    have e0 := (hp27.1 w).2.1
    rw [hmw] at e0
    have hTL := lemma216Concl_left ℓ r w hw hL
    have hTR := lemma216Concl_right ℓ r w hw hR
    have key := hic.size_add _ _ _ _ _ _ _ _ hTL.2.2.2 hTR.2.2.2 (hic.left_baSeg _) (hic.right_baSeg _)
    rw [hL] at e1 ⊢
    rw [hR] at e2 ⊢
    simp only [MMap.encodingWalk, MMap.size] at e1 e2 e0 ⊢
    rw [e1, e2, ← e0]
    omega


section GeoGen

variable {D : Type} [DecidableEq D] {m : MData D}

/-- vertices of a restriction: two darts of the restricted set are at one vertex of the restriction
iff they are at one vertex of `m` -/
theorem sameVtx_restrict_vt (h : m.IsMullin) {S : List D} (hS : S ⊆ m.dom) (tr : D → Bool)
    (c1 c2 : D) (v : ℕ) {x y : D} (hx : x ∈ S) (hy : y ∈ S) :
    SameVtx (restrict m S tr c1 c2 v) x y ↔ vt h x = vt h y := by
  rw [← sameVtx_iff_vt h (hS hx) (hS hy)]
  unfold SameVtx
  change y ∈ (restrict m S tr c1 c2 v).orbit (sigOn m S) x ↔ y ∈ m.orbit m.sig x
  rw [orbit_sigOn m h hS hx tr c1 c2 v]
  exact ⟨fun hh => hh.2, fun hh => ⟨hy, hh⟩⟩

/-- **Paths of a restriction are paths of the ambient map.**  A directed path of `E'` from `c1` to
`c2` in a restriction whose oriented darts are oriented in `m`, and whose corners sit at the
vertices `x¹`, `x²` of `m`, is a directed path of `m` from `x¹` to `x²`. -/
theorem isPath12_of_restrict (h : m.IsMullin) {S : List D} (hS : S ⊆ m.dom)
    (hα : ∀ x ∈ S, m.alp x ∈ S) (tr : D → Bool)
    {c1 c2 : D} (hc1S : c1 ∈ S) (hc2S : c2 ∈ S) {v : ℕ}
    (hori : ∀ x ∈ (restrict m S tr c1 c2 v).orient, x ∈ m.orient)
    (hv1 : vt h c1 = vt h m.c1) (hv2 : vt h c2 = vt h m.c2) {Q : List D}
    (hQ : IsPath12 (restrict m S tr c1 c2 v) Q) : IsPath12 m Q := by
  have hQS : ∀ x ∈ Q, x ∈ S := fun x hx => by
    have := mem_dom_of_mem_orient (hQ.1.1 x hx)
    simpa using this
  have hm1 : m.c1 ∈ m.dom := h.c1_mem
  have hm2 : m.c2 ∈ m.dom := h.c2_mem
  obtain ⟨⟨hd1, hd2⟩, hhead, hlast, hnil⟩ := hQ
  refine ⟨⟨fun x hx => hori x (hd1 x hx), fun i hi => ?_⟩, fun x hx => ?_, fun y hy => ?_,
    fun hQ0 => ?_⟩
  · have hxS : Q[i] ∈ S := hQS _ (List.getElem_mem (by omega : i < Q.length))
    have hyS : Q[i + 1] ∈ S := hQS _ (List.getElem_mem hi)
    have := (sameVtx_restrict_vt h hS tr c1 c2 v (hα _ hxS) hyS).1 (hd2 i hi)
    exact (sameVtx_iff_vt h (hS (hα _ hxS)) (hS hyS)).2 this
  · have hxS : x ∈ S := hQS x (List.mem_of_mem_head? hx)
    have := (sameVtx_restrict_vt h hS tr c1 c2 v hc1S hxS).1 (hhead x hx)
    exact (sameVtx_iff_vt h hm1 (hS hxS)).2 (hv1.symm.trans this)
  · have hyS : y ∈ S := hQS y (List.mem_of_mem_getLast? hy)
    have := (sameVtx_restrict_vt h hS tr c1 c2 v (hα _ hyS) hc2S).1 (hlast y hy)
    exact (sameVtx_iff_vt h (hS (hα _ hyS)) hm2).2 (this.trans hv2)
  · have := (sameVtx_restrict_vt h hS tr c1 c2 v hc1S hc2S).1 (hnil hQ0)
    exact (sameVtx_iff_vt h hm1 hm2).2 (hv1.symm.trans (this.trans hv2))


end GeoGen

section CutGeo

variable {D : Type} [DecidableEq D] {m : MData D} {h : m.IsMullin} {P SL SR : List D}

namespace IsCut

variable (hc : IsCut h P SL SR)
include hc

/-- the first dart of `P` is at the vertex `x¹` -/
theorem vt_qd_zero : vt h (qd m P 0) = vt h m.c1 := by
  have hn : 0 < P.length := List.length_pos_iff.2 hc.ne
  have := hc.path.2.1 (qd m P 0) (by
    rw [Option.mem_def, List.head?_eq_getElem?, List.getElem?_eq_getElem hn]
    exact congrArg some (qd_eq_getElem m hn).symm)
  exact ((sameVtx_iff_vt h h.c1_mem (qd_dom hc.path hn)).1 this).symm

/-- the head of the last dart of `P` is at the vertex `x²` -/
theorem vt_alp_last : vt h (m.alp (qd m P (P.length - 1))) = vt h m.c2 := by
  have hn : 0 < P.length := List.length_pos_iff.2 hc.ne
  have := hc.path.2.2.1 (qd m P (P.length - 1)) (by
    rw [Option.mem_def, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    exact congrArg some (qd_eq_getElem m (by omega)).symm)
  exact (sameVtx_iff_vt h (h.alp_mem (qd_dom hc.path (by omega))) h.c2_mem).1 this

/-- **`P` is a geodesic of the right cut map** (generic form): every directed path `x¹ → x²` of
`m^R` is one of `m`, and `P` is one of `m^R`. -/
theorem right_isGeo12 (hgeo : IsGeo12 m P) (trR : D → Bool)
    (htrR : ∀ d ∈ SR, trR d = true ↔ (m.tree d = true ∨ d ∈ P ∨ m.alp d ∈ P))
    (h' : (restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1))))
      P.length).IsMullin) :
    IsGeo12 (restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1))))
      P.length) P := by
  have hn : 0 < P.length := List.length_pos_iff.2 hc.ne
  have hPS : ∀ d ∈ P, d ∈ SR := fun d hd => (hc.memR _).2 ⟨hc.P_sub_dom hd, Or.inl hd⟩
  have hq0S : qd m P 0 ∈ SR := hPS _ (qd_mem m hn)
  have hlS : m.alp (qd m P (P.length - 1)) ∈ SR := hc.alpR _ (hPS _ (qd_mem m (by omega)))
  have hc2S : sigOn m SR (m.alp (qd m P (P.length - 1))) ∈ SR :=
    sigOn_mem_aux h.permOn_sig hc.subR hlS
  have hori : ∀ x ∈ (restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1))))
      P.length).orient, x ∈ m.orient := by
    intro x hx
    have hxS : x ∈ SR := by simpa using mem_dom_of_mem_orient hx
    have := (hc.orient_right trR htrR h' x hxS).1 hx
    by_cases hcnd : x ∈ P ∨ m.alp x ∈ P
    · simp only [hcnd, ↓reduceIte] at this
      exact hc.path.1.1 x this
    · simpa only [hcnd, ↓reduceIte] using this
  have hv1 : vt h (qd m P 0) = vt h m.c1 := hc.vt_qd_zero
  have hv2 : vt h (sigOn m SR (m.alp (qd m P (P.length - 1)))) = vt h m.c2 :=
    (vt_sigOn_gen h hc.subR hlS).trans hc.vt_alp_last
  refine ⟨?_, fun Q' hQ' => hgeo.2 Q' (isPath12_of_restrict h hc.subR hc.alpR trR hq0S hc2S hori
    hv1 hv2 hQ')⟩
  refine ⟨⟨fun x hx => ?_, fun i hi => ?_⟩, fun x hx => ?_, fun y hy => ?_, fun hP0 => ?_⟩
  · have hxS := hPS x hx
    refine (hc.orient_right trR htrR h' x hxS).2 ?_
    simp only [Or.inl hx, ↓reduceIte]
    exact hx
  · have hxS : P[i] ∈ SR := hPS _ (List.getElem_mem (by omega : i < P.length))
    have hyS : P[i + 1] ∈ SR := hPS _ (List.getElem_mem hi)
    refine (sameVtx_restrict_vt h hc.subR _ _ _ _ (hc.alpR _ hxS) hyS).2 ?_
    exact (sameVtx_iff_vt h (h.alp_mem (hc.subR hxS)) (hc.subR hyS)).1 (hc.path.1.2 i hi)
  · have hx' : x = qd m P 0 := head?_eq_qd hx
    subst hx'
    exact (sameVtx_restrict_vt h hc.subR _ _ _ _ hq0S hq0S).2 rfl
  · have hy' : y = qd m P (P.length - 1) := getLast?_eq_qd hy
    subst hy'
    exact (sameVtx_restrict_vt h hc.subR _ _ _ _ hlS hc2S).2 (vt_sigOn_gen h hc.subR hlS).symm
  · exact absurd hP0 hc.ne

/-- **No shorter path in the left cut map** (generic form): every directed path `x¹ → x²` of
`m^L` is a directed path of `m`, hence at least as long as the geodesic `P`. -/
theorem left_path_ge (hgeo : IsGeo12 m P)
    (h' : (restrict m SL m.tree (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
      m.baSeg.length).IsMullin) {Q : List D}
    (hQ : IsPath12 (restrict m SL m.tree (bd m 0)
      (sigOn m SL (m.alp (bd m (m.baSeg.length - 1)))) m.baSeg.length) Q) :
    P.length ≤ Q.length := by
  have hpos := baSeg_length_pos h hc.path hc.simple hc.ne
  have hb0 : bd m 0 ∈ SL := (hc.memL _).2 ⟨bd_mem_dom h 0,
    Or.inl (List.mem_append.2 (Or.inl (bd_mem_baSeg h hpos)))⟩
  have hbl : m.alp (bd m (m.baSeg.length - 1)) ∈ SL := hc.alpL _ ((hc.memL _).2
    ⟨bd_mem_dom h _, Or.inl (List.mem_append.2 (Or.inl (bd_mem_baSeg h (by omega))))⟩)
  have hc2S : sigOn m SL (m.alp (bd m (m.baSeg.length - 1))) ∈ SL :=
    sigOn_mem_aux h.permOn_sig hc.subL hbl
  have hori : ∀ x ∈ (restrict m SL m.tree (bd m 0)
      (sigOn m SL (m.alp (bd m (m.baSeg.length - 1)))) m.baSeg.length).orient,
      x ∈ m.orient := by
    intro x hx
    have hxS : x ∈ SL := by simpa using mem_dom_of_mem_orient hx
    exact (hc.orient_left h' x hxS).1 hx
  have hv1 : vt h (bd m 0) = vt h m.c1 := rfl
  have hv2 : vt h (sigOn m SL (m.alp (bd m (m.baSeg.length - 1)))) = vt h m.c2 := by
    rw [vt_sigOn_gen h hc.subL hbl, vt_alp_bd, Nat.sub_add_cancel hpos, uv_last]
  exact hgeo.2 Q (isPath12_of_restrict h hc.subL hc.alpL _ hb0 hc2S hori hv1 hv2 hQ)

end IsCut

end CutGeo

section RealGeo

open DirectedUST.Mullin

/-- the leftmost geodesic is a geodesic of the Mullin datum of the walk -/
theorem real_isGeo12 (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) (hne : w ≠ [])
    {P : List MDart} (hP : leftmostGeodesic w = some P) :
    IsGeo12 (MullinTriangulation.ofWalk w).toData P := by
  obtain ⟨m, hm, hgeo⟩ := leftmostGeodesic_isGeo ℓ r w hw hne hP
  have : mullinMap w = .proper (MullinTriangulation.ofWalk w).toData := by
    simp [mullinMap, hne]
  rw [this] at hm
  obtain rfl := MMap.proper.inj hm
  exact hgeo

/-- **`P` is a directed geodesic of the right cut map** (the right part of the `SDP = s` clause of
`cut_mem_classes`): the clockwise boundary arc of `m^R` is a geodesic `x¹ → x²` of length `|P|`. -/
theorem cut_right_isGeo12 (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) {mR : MData MDart}
    (hR : rightGeodesicMap w = .proper mR) {P : List MDart} (hP : leftmostGeodesic w = some P)
    (hPne : P ≠ []) : IsGeo12 mR mR.baSeg ∧ mR.baSeg.length = P.length := by
  have hne : w ≠ [] := by
    rintro rfl
    rw [leftmostGeodesic_nil_eq] at hP
    exact hPne (Option.some.inj hP).symm
  obtain ⟨hic, -, hR'⟩ := real_cut_pack ℓ r w hw hne hP hPne
  rw [hR] at hR'
  have hmR := MMap.proper.inj hR'
  have hI : mR.IsMullin := by
    have h0 := cut_isMullin_right ℓ r w hw
    rw [hR] at h0
    exact h0
  have htr : ∀ x ∈ rightDarts (MullinTriangulation.ofWalk w)
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P,
      ((MullinTriangulation.ofWalk w).inT x ||
        (P.map (MullinTriangulation.ofWalk w).edgeId).contains
          ((MullinTriangulation.ofWalk w).edgeId x)) = true ↔
      ((MullinTriangulation.ofWalk w).toData.tree x = true ∨ x ∈ P ∨
        (MullinTriangulation.ofWalk w).toData.alp x ∈ P) := fun x hx =>
    rightTree_iff (toData_geo ℓ r hw hne hP).2.2 (rightDarts_subset _ _ x hx)
  have hbaR := hic.right_baSeg (fun y => (MullinTriangulation.ofWalk w).inT y ||
    (P.map (MullinTriangulation.ofWalk w).edgeId).contains
      ((MullinTriangulation.ofWalk w).edgeId y))
  have hg := hic.right_isGeo12 (real_isGeo12 ℓ r w hw hne hP) _ htr (hmR ▸ hI)
  rw [hmR]
  exact ⟨by rwa [hbaR], by rw [hbaR]⟩

/-- **No shorter path in the left cut map** (the left part of the `SDP = s` clause of
`cut_mem_classes`): every directed path `x¹ → x²` of `m^L` has length at least `|P|`. -/
theorem cut_left_path_ge (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) {mL : MData MDart}
    (hL : leftGeodesicMap w = .proper mL) {P : List MDart} (hP : leftmostGeodesic w = some P)
    {Q : List MDart} (hQ : IsPath12 mL Q) : P.length ≤ Q.length := by
  obtain ⟨P', b1, bl, p1, pl, hP', -, -, hp1, -⟩ := cutMaps_proper_data w hL
  obtain rfl : P' = P := Option.some.inj (hP'.symm.trans hP)
  have hPne : P' ≠ [] := by rintro rfl; simp at hp1
  have hne := ofWalk_ne_nil_of_leftProper w hL
  obtain ⟨hic, hL', -⟩ := real_cut_pack ℓ r w hw hne hP hPne
  rw [hL] at hL'
  have hmL := MMap.proper.inj hL'
  have hI : mL.IsMullin := by
    have h0 := cut_isMullin_left ℓ r w hw
    rw [hL] at h0
    exact h0
  subst hmL
  exact hic.left_path_ge (real_isGeo12 ℓ r w hw hne hP) hI hQ

end RealGeo

end DirectedUST.Internal
