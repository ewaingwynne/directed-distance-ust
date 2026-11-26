module

public import DirectedUST.Internal.Lemma219.PhiSurjGeoFirst
public import DirectedUST.Infrastructure.Mullin.Geodesic.GlueMullin
public import DirectedUST.Infrastructure.Mullin.Generic.Reconstruct
public import DirectedUST.Infrastructure.Mullin.Procedure.EncodingWalk

/-!
# The literal leftmost arc of the glue is the image of `Pg` (packet LG18b, part 3)
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens DirectedUST.Mullin.GM

section Transfer

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {mL : MData D} {mR : MData D'}
  {w : List Step} {F : D ⊕ D' → MDart}

/-- every dart of `Pg` lies in the right block -/
theorem glueP_sub_SR (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) {q : D ⊕ D'}
    (hq : q ∈ glueP mL mR) : q ∈ glueSR mL mR := by
  have hc := glue_isCut G hg
  exact (hc.inter_iff.2 ⟨mem_dom_of_mem_orient (glue_P_orient G hg q hq), Or.inl hq⟩).2

/-- a geodesic arrow, as the image of a dart of the glue, is a dart of the right block -/
theorem geoArr_sub_SR (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin)
    (hU : ∀ Q, IsGeo12 mL Q → Q = ccwArc mL) (hw : w ≠ [])
    (T : Transport F (glue mL mR) (MullinTriangulation.ofWalk w).toData)
    {z : D ⊕ D'} (hz : z ∈ (glue mL mR).dom) (ha : F z ∈ geoArr w) : z ∈ glueSR mL mR := by
  obtain ⟨-, Q₁, Q₂, hQ, hmin⟩ := (mem_geodesicArrows_iff_geodesic w (Or.inl rfl) (isVert_u w)).1 ha
  have hd : MullinVertex.dist w 0 (MullinTriangulation.ofWalk w).u = some (Q₁ ++ F z :: Q₂).length :=
    (dist_eq_some_iff w 0 _ _).2 ⟨Or.inl rfl, isVert_u w, _, hQ, rfl, hmin⟩
  have hgeo : IsGeo12 (MullinTriangulation.ofWalk w).toData (Q₁ ++ F z :: Q₂) :=
    (isGeo12_iff_dist' hw).2 ⟨hQ, hd⟩
  obtain ⟨Qg, hQg, hmap⟩ := T.exists_preimage _ (T.path_subset_dom' hgeo.1)
  have hgeo_g : IsGeo12 (glue mL mR) Qg := (T.isGeo12_map_iff hQg).1 (hmap ▸ hgeo)
  have hmem : F z ∈ Qg.map F := by
    rw [hmap]; exact List.mem_append_right _ (List.mem_cons_self)
  obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hmem
  have hqz : q = z := (T.inj (hQg q hq) hz).1 hqe
  subst hqz
  rcases (glue_geo_mem G hg hU hgeo_g).2 q hq with h | h
  · exact glueP_sub_SR G hg h
  · exact h

theorem geoD_sub_SR (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin)
    (hU : ∀ Q, IsGeo12 mL Q → Q = ccwArc mL) (hw : w ≠ [])
    (T : Transport F (glue mL mR) (MullinTriangulation.ofWalk w).toData)
    {z : D ⊕ D'} (hz : z ∈ (glue mL mR).dom) (hD : F z ∈ geoD w) : z ∈ glueSR mL mR := by
  rcases List.mem_append.1 hD with h | h
  · exact geoArr_sub_SR G hg hU hw T hz h
  · obtain ⟨a, ha, hae⟩ := List.mem_map.1 h
    obtain ⟨z', hz', rfl⟩ := T.surj (geoArr_mem_mdarts ha)
    have e : F ((glue mL mR).alp z') = F z := by
      rw [T.alp z' hz']; exact hae
    have : (glue mL mR).alp z' = z := (T.inj (hg.alp_mem hz') hz).1 e
    subst this
    exact (glue_isCut G hg).alpR _ (geoArr_sub_SR G hg hU hw T hz' ha)


theorem F_iter_sig (hg : (glue mL mR).IsMullin)
    (T : Transport F (glue mL mR) (MullinTriangulation.ofWalk w).toData) {z : D ⊕ D'}
    (hz : z ∈ (glue mL mR).dom) (k : ℕ) :
    (MullinTriangulation.ofWalk w).toData.sig^[k] (F z) = F ((glue mL mR).sig^[k] z) :=
  (Transport.iterate (f := F) (g := (glue mL mR).sig) (g' := (MullinTriangulation.ofWalk w).toData.sig)
    (fun _ hd => hg.sig_mem hd) T.sig hz k).symm

/-- the first `S`-dart of the rotation of `M̄`, read in the glue -/
theorem firstIn_hit (hg : (glue mL mR).IsMullin) (hw : w ≠ [])
    (T : Transport F (glue mL mR) (MullinTriangulation.ofWalk w).toData) {S : List MDart}
    (hS : ∀ z, z ∈ (glue mL mR).dom → F z ∈ S → z ∈ glueSR mL mR) {z y : D ⊕ D'}
    (hz : z ∈ (glue mL mR).dom) {n : ℕ} (hn : (glue mL mR).sig^[n] z = y)
    (hmin : ∀ j < n, (glue mL mR).sig^[j] z ∉ glueSR mL mR) (hyS : F y ∈ S) :
    (MullinTriangulation.ofWalk w).firstIn S (F z) = some (F y) := by
  have hm' := ofWalk_isMullin w hw
  rw [← firstOn_toData, firstOn_eq_some_iff hm'.permOn_sig (T.mem' hz)]
  have hit : ∀ k, (MullinTriangulation.ofWalk w).toData.sig^[k] (F z) = F ((glue mL mR).sig^[k] z) :=
    fun k => F_iter_sig hg T hz k
  refine ⟨hyS, n, by rw [hit, hn], fun j hj hjS => ?_⟩
  rw [hit] at hjS
  exact hmin j hj (hS _ (hg.permOn_sig.iterate_mem hz j) hjS)

theorem firstIn_shift (hg : (glue mL mR).IsMullin) (hw : w ≠ [])
    (T : Transport F (glue mL mR) (MullinTriangulation.ofWalk w).toData) {S : List MDart}
    (hS : ∀ z, z ∈ (glue mL mR).dom → F z ∈ S → z ∈ glueSR mL mR) {z : D ⊕ D'}
    (hz : z ∈ (glue mL mR).dom) {n : ℕ}
    (hmin : ∀ j < n, (glue mL mR).sig^[j] z ∉ glueSR mL mR) {e : MDart}
    (h : (MullinTriangulation.ofWalk w).firstIn S (F ((glue mL mR).sig^[n] z)) = some e) :
    (MullinTriangulation.ofWalk w).firstIn S (F z) = some e := by
  have hm' := ofWalk_isMullin w hw
  have hit : ∀ k, (MullinTriangulation.ofWalk w).toData.sig^[k] (F z) = F ((glue mL mR).sig^[k] z) :=
    fun k => F_iter_sig hg T hz k
  have hzn : (glue mL mR).sig^[n] z ∈ (glue mL mR).dom := hg.permOn_sig.iterate_mem hz n
  rw [← firstOn_toData, firstOn_eq_some_iff hm'.permOn_sig (T.mem' hzn)] at h
  rw [← firstOn_toData, firstOn_eq_some_iff hm'.permOn_sig (T.mem' hz)]
  obtain ⟨heS, k, hk, hkmin⟩ := h
  refine ⟨heS, k + n, ?_, fun j hj hjS => ?_⟩
  · rw [Function.iterate_add_apply, hit n, hk]
  · by_cases hjn : j < n
    · rw [hit] at hjS
      exact hmin j hjn (hS _ (hg.permOn_sig.iterate_mem hz j) hjS)
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + n := ⟨j - n, by omega⟩
      apply hkmin j' (by omega)
      rw [Function.iterate_add_apply] at hjS
      rwa [hit n] at hjS


theorem Pg_mem_geoArr (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin)
    (hU : ∀ Q, IsGeo12 mL Q → Q = ccwArc mL) (hw : w ≠ [])
    (T : Transport F (glue mL mR) (MullinTriangulation.ofWalk w).toData) {i : ℕ}
    (hi : i < (ccwArc mL).length) : F (Sum.inl (ccwArc mL)[i]) ∈ geoArr w := by
  have hPdom : ∀ x ∈ glueP mL mR, x ∈ (glue mL mR).dom :=
    fun x hx => mem_dom_of_mem_orient (glue_P_orient G hg x hx)
  have hgeoP : IsGeo12 (MullinTriangulation.ofWalk w).toData ((glueP mL mR).map F) :=
    (T.isGeo12_map_iff hPdom).2 (glue_isGeo12 G hg hU)
  obtain ⟨hOW, hdist⟩ := (isGeo12_iff_dist' hw).1 hgeoP
  have hiP : i < ((glueP mL mR).map F).length := by simpa using hi
  have hmem : (Sum.inl (ccwArc mL)[i] : D ⊕ D') ∈ glueP mL mR :=
    List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩
  have hao : F (Sum.inl (ccwArc mL)[i]) ∈ orientation w :=
    (T.mem_orient_iff (hPdom _ hmem)).2 (glue_P_orient G hg _ hmem)
  have hsplit : ((glueP mL mR).map F).take i ++ F (Sum.inl (ccwArc mL)[i]) ::
      ((glueP mL mR).map F).drop (i + 1) = (glueP mL mR).map F := by
    have e : ((glueP mL mR).map F)[i] = F (Sum.inl (ccwArc mL)[i]) := by simp
    rw [← e, List.getElem_cons_drop, List.take_append_drop]
  refine (mem_geodesicArrows_iff_geodesic w (Or.inl rfl) (isVert_u w)).2
    ⟨hao, ((glueP mL mR).map F).take i, ((glueP mL mR).map F).drop (i + 1), ?_, ?_⟩
  · rw [hsplit]; exact hOW
  · rw [hsplit]
    obtain ⟨-, -, Q, -, hl, hmin⟩ := (dist_eq_some_iff w 0 _ _).1 hdist
    intro Q' hQ'
    have := hmin Q' hQ'
    omega


/-- **The literal leftmost arc of the glue** (generic form): if `F` transports the glue to the
frozen data of a nonempty walk `w`, then `leftmostGeodesic w` is the image of `Pg`. -/
theorem leftmostGeodesic_glue_of_transport (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin)
    (hU : ∀ Q, IsGeo12 mL Q → Q = ccwArc mL) (hw : w ≠ [])
    (T : Transport F (glue mL mR) (MullinTriangulation.ofWalk w).toData) :
    leftmostGeodesic w = some ((glueP mL mR).map F) := by
  have hm' := ofWalk_isMullin w hw
  have hs0 := G.hpos
  have hPdom : ∀ x ∈ glueP mL mR, x ∈ (glue mL mR).dom :=
    fun x hx => mem_dom_of_mem_orient (glue_P_orient G hg x hx)
  have hgeoP : IsGeo12 (MullinTriangulation.ofWalk w).toData ((glueP mL mR).map F) :=
    (T.isGeo12_map_iff hPdom).2 (glue_isGeo12 G hg hU)
  obtain ⟨-, hdist⟩ := (isGeo12_iff_dist' hw).1 hgeoP
  have hlen : MullinVertex.dist w 0 (MullinTriangulation.ofWalk w).u =
      some (ccwArc mL).length := by simpa using hdist
  have hpos : (ccwArc mL).length ≠ 0 := by omega
  have hS : ∀ z, z ∈ (glue mL mR).dom → F z ∈ geoD w → z ∈ glueSR mL mR :=
    fun z hz hD => geoD_sub_SR G hg hU hw T hz hD
  have hdomP : ∀ i (hi : i < (ccwArc mL).length),
      (Sum.inl (ccwArc mL)[i] : D ⊕ D') ∈ (glue mL mR).dom := fun i hi =>
    mem_glue_dom.2 (Or.inl ⟨_, G.mem_domP (List.getElem_mem hi), rfl⟩)
  have hDP : ∀ i (hi : i < (ccwArc mL).length), F (Sum.inl (ccwArc mL)[i]) ∈ geoD w :=
    fun i hi => List.mem_append_left _ (Pg_mem_geoArr G hg hU hw T hi)
  -- the first dart at the corner `C¹`
  obtain ⟨n0, hn0, hmin0⟩ := firstSR_c1 G
  have hst : (MullinTriangulation.ofWalk w).firstIn (geoD w)
      (MullinTriangulation.ofWalk w).startM = some (F (Sum.inl ((ccwArc mL)[0]'hs0))) := by
    have e : (MullinTriangulation.ofWalk w).startM = F (glue mL mR).c1 := T.c1.symm
    rw [e]
    exact firstIn_hit hg hw T hS (glue_c1_mem G) hn0 hmin0 (hDP 0 hs0)
  obtain ⟨en, hen⟩ := exists_geoD_end hw hlen hpos
  -- one step of `φ_U`
  have hphiF : ∀ x : D ⊕ D', x ∈ (glue mL mR).dom → phiU w (F x) =
      ((MullinTriangulation.ofWalk w).firstIn (geoD w)
        (F ((glue mL mR).sig ((glue mL mR).alp x)))).getD (F ((glue mL mR).alp x)) := by
    intro x hx
    have e1 : (MullinTriangulation.ofWalk w).alp (F x) = F ((glue mL mR).alp x) := (T.alp x hx).symm
    have e2 : (MullinTriangulation.ofWalk w).sig (F ((glue mL mR).alp x)) =
        F ((glue mL mR).sig ((glue mL mR).alp x)) := (T.sig _ (hg.alp_mem hx)).symm
    unfold phiU
    rw [e1, e2]
  have hphi : ∀ i (hi : i + 1 < (ccwArc mL).length),
      phiU w (F (Sum.inl (ccwArc mL)[i])) = F (Sum.inl (ccwArc mL)[i + 1]) := by
    intro i hi
    obtain ⟨n, hn, hmin⟩ := firstSR_arc G hi
    rw [hphiF _ (hdomP i (by omega))]
    have hz : (glue mL mR).sig ((glue mL mR).alp (Sum.inl (ccwArc mL)[i])) ∈ (glue mL mR).dom :=
      hg.sig_mem (hg.alp_mem (hdomP i (by omega)))
    rw [firstIn_hit hg hw T hS hz hn hmin (hDP (i + 1) hi)]
    rfl
  have hphiend : phiU w (F (Sum.inl ((ccwArc mL)[(ccwArc mL).length - 1]'(by omega)))) = en := by
    obtain ⟨n, hn, hmin⟩ := firstSR_end G
    have hxd := hdomP ((ccwArc mL).length - 1) (by omega)
    rw [hphiF _ hxd]
    have hz : (glue mL mR).sig ((glue mL mR).alp
        (Sum.inl ((ccwArc mL)[(ccwArc mL).length - 1]'(by omega)) : D ⊕ D')) ∈ (glue mL mR).dom :=
      hg.sig_mem (hg.alp_mem hxd)
    have hn' : (glue mL mR).sig^[n] ((glue mL mR).sig ((glue mL mR).alp
        (Sum.inl ((ccwArc mL)[(ccwArc mL).length - 1]'(by omega)) : D ⊕ D'))) = (glue mL mR).c2 := hn
    have hmin' : ∀ j < n, (glue mL mR).sig^[j] ((glue mL mR).sig ((glue mL mR).alp
        (Sum.inl ((ccwArc mL)[(ccwArc mL).length - 1]'(by omega)) : D ⊕ D'))) ∉ glueSR mL mR := hmin
    have := firstIn_shift hg hw T hS hz hmin' (e := en) (by rw [hn', T.c2]; exact hen)
    rw [this]
    rfl
  -- the orbit
  have horb : ∀ i (hi : i < (ccwArc mL).length),
      (phiU w)^[i] (F (Sum.inl ((ccwArc mL)[0]'hs0))) = F (Sum.inl (ccwArc mL)[i]) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), hphi i hi]
  -- `en` is not on `Pg`
  have hne : ∀ i, i < (ccwArc mL).length →
      (phiU w)^[i] (F (Sum.inl ((ccwArc mL)[0]'hs0))) ≠ en := by
    intro i hi he
    rw [horb i hi] at he
    obtain ⟨-, k, hk, -⟩ := firstIn_min hen
    have hc2 : (glue mL mR).c2 ∈ (glue mL mR).dom := hg.c2_mem
    have e : (MullinTriangulation.ofWalk w).endM = F (glue mL mR).c2 := T.c2.symm
    rw [e] at hk
    have hk' : F ((glue mL mR).sig^[k] (glue mL mR).c2) = F (Sum.inl (ccwArc mL)[i]) := by
      rw [← F_iter_sig hg T hc2 k]; exact hk.trans he.symm
    have hk'' := (T.inj (hg.permOn_sig.iterate_mem hc2 k) (hdomP i hi)).1 hk'
    have hsv : SameVtx (glue mL mR) (glue mL mR).c2 (Sum.inl (ccwArc mL)[i]) :=
      (sameVtx_iff hg.permOn_sig hc2).2 ⟨k, hk''⟩
    have h1 := (sameVtx_iff_vt hg hc2 (hdomP i hi)).1 hsv
    have h2 := (sameVtx_iff_vt hg (rep_mem G hg le_rfl).1 hc2).1 (rep_end_sameVtx G hg)
    rw [rep_vt G hg le_rfl] at h2
    have h3 : vt hg (Sum.inl (ccwArc mL)[i] : D ⊕ D') = pv hg (glueP mL mR) i := by
      have hl : i < (glueP mL mR).length := by simpa using hi
      rw [pv_lt hg hl, qd_glue_cut G hi]
    have hc := glue_isCut G hg
    have := pv_inj hg hc.ne hc.simple (by simp : (ccwArc mL).length ≤ (glueP mL mR).length)
      (by simpa using hi.le) (h2.trans (h1.trans h3))
    omega
  refine leftmostGeodesic_of_arc hlen hpos hst hen ?_ ?_ ?_ ?_ ?_ ?_
  · simp [List.head?_eq_getElem?, hs0]
  · intro i hi
    have hi' : i + 1 < (ccwArc mL).length := by simpa using hi
    simp only [List.getElem_map]
    rw [hphi i hi']
  · simp only [List.length_map]
    have h1 : (phiU w)^[(ccwArc mL).length] (F (Sum.inl ((ccwArc mL)[0]'hs0))) =
        (phiU w)^[((ccwArc mL).length - 1) + 1] (F (Sum.inl ((ccwArc mL)[0]'hs0))) := by
      rw [Nat.sub_add_cancel hs0]
    rw [h1, Function.iterate_succ_apply', horb _ (by omega)]
    exact hphiend
  · intro i hi
    exact hne i (by simpa using hi)
  · exact List.Nodup.map_on (fun x hx y hy h => (T.inj (hPdom x hx) (hPdom y hy)).1 h)
      (by simpa [glueP] using (glue_isCut G hg).P_nodup)
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact T.mem' (hPdom q hq)


end Transfer

section Final

/-- **The literal leftmost geodesic of the glue** (Lemma 2.19, `#inverse-membership`): for
`a ∈ M^L_{ℓ,s}`, `b ∈ M^R_{s,r}`, the glue of their intrinsic data is isomorphic (marks included) to
the frozen datum of its encoding walk by `F`, and the frozen literal leftmost geodesic of that walk is
the image under `F` of the glued path `Pg`. -/
theorem glue_leftmostGeodesic {ℓ s r : ℕ} {a b : List Step} (ha : IsLeftClass ℓ s a)
    (hb : IsRightClass s r b) {mL mR : MData MDart} (hL : mullinMap a = .proper mL)
    (hR : mullinMap b = .proper mR) :
    ∃ F : MDart ⊕ MDart → MDart,
      MData.IsIso F (glue mL mR) (MullinTriangulation.ofWalk (glue mL mR).encodingWalk).toData ∧
      leftmostGeodesic (glue mL mR).encodingWalk = some ((glueP mL mR).map F) := by
  have G := GlueGood.of_classes ha hb hL hR
  have hg : (glue mL mR).IsMullin := glue_isMullin ha hb hL hR
  have hU : ∀ Q, IsGeo12 mL Q → Q = ccwArc mL := by
    obtain ⟨-, -, m, hm, -, -, huniq⟩ := ha
    have e1 : mL = m := MMap.proper.inj (hL.symm.trans hm)
    subst e1
    exact huniq
  have hlen : (glue mL mR).encodingWalk.length = (glue mL mR).size := by
    rw [Recon.encodingWalk_length', IsMullin.contour_length hg]
  have hne : (glue mL mR).encodingWalk ≠ [] := by
    intro h
    have := IsMullin.size_pos hg
    rw [h] at hlen
    simp at hlen
    omega
  have hm' := ofWalk_isMullin (glue mL mR).encodingWalk hne
  obtain ⟨F, hF⟩ := iso_of_encodingWalk_eq hg hm' (ofWalk_encodingWalk _ hne).symm
  have T := Transport.of_isUnmarkedIso hg hm' hF.1
  exact ⟨F, hF, leftmostGeodesic_glue_of_transport G hg hU hne T⟩

end Final

end DirectedUST.Internal
