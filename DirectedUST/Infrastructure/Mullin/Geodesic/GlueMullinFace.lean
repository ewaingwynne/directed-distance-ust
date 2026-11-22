module

public import DirectedUST.Infrastructure.Mullin.Geodesic.GlueMullinVert

/-!
# The glue is an intrinsic Mullin map, part 3: faces (packet LG10)

The face key `fpsi` of the glued dart type (`0` on the external face of the glue, the face of `m^L`
for the darts of `m^L` that are not in `α P`, the face of `m^R` for the embedded darts of `m^R` that
are not on `ba(m^R)`), its invariance under `φ_glue` (`fpsi_phi`) and the lower bound
`F(m^L) + F(m^R) ≤ F(glue) + 1` (`glue_F_ge`).
-/

@[expose] public section

namespace DirectedUST.Mullin.GM

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

section FaceGen

theorem key_phi (h : m.IsMullin) {x : D} (hx : x ∈ m.dom) :
    m.orbKey m.phi (m.phi x) = m.orbKey m.phi x :=
  ((orbKey_eq_iff h.nodup h.permOn_phi hx (h.permOn_phi.1 x hx)).2 ⟨1, rfl⟩).symm

/-- the external face: the darts whose `φ`-orbit key is that of `c1` -/
def inExt (m : MData D) (x : D) : Prop := m.orbKey m.phi x = m.orbKey m.phi m.c1

theorem inExt_iff (h : m.IsMullin) {x : D} (hx : x ∈ m.dom) :
    inExt m x ↔ x ∈ m.baSeg ∨ x ∈ m.restSeg := by
  unfold inExt
  rw [← mem_ext_iff h, eq_comm, orbKey_eq_iff h.nodup h.permOn_phi h.c1_mem hx]

/-- the face key: `0` on the external face, else `t + 2 ·` (key of the face) -/
noncomputable def fk (m : MData D) (t : ℕ) (x : D) : ℕ :=
  open Classical in if inExt m x then 0 else t + 2 * m.orbKey m.phi x

theorem fk_phi (h : m.IsMullin) (t : ℕ) {x : D} (hx : x ∈ m.dom) : fk m t (m.phi x) = fk m t x := by
  unfold fk inExt
  rw [key_phi h hx]

theorem fk_ext (t : ℕ) {x : D} (hx : inExt m x) : fk m t x = 0 := by
  unfold fk; simp [hx]

theorem fk_inner (t : ℕ) {x : D} (hx : ¬ inExt m x) : fk m t x = t + 2 * m.orbKey m.phi x := by
  unfold fk; simp [hx]

theorem orbCount_phi_eq (h : m.IsMullin) :
    m.orbCount m.phi =
      ((m.orbKey m.phi) '' {d | d ∈ m.dom ∧ ¬ inExt m d}).ncard + 1 := by
  rw [orbCount_eq_key_ncard h.nodup h.permOn_phi]
  have hsplit : (m.orbKey m.phi) '' {d | d ∈ m.dom} =
      (m.orbKey m.phi) '' {d | d ∈ m.dom ∧ ¬ inExt m d} ∪ {m.orbKey m.phi m.c1} := by
    ext k
    constructor
    · rintro ⟨d, hd, rfl⟩
      by_cases he : inExt m d
      · right; exact he
      · left; exact ⟨d, ⟨hd, he⟩, rfl⟩
    · rintro (⟨d, ⟨hd, -⟩, rfl⟩ | rfl)
      · exact ⟨d, hd, rfl⟩
      · exact ⟨m.c1, h.c1_mem, rfl⟩
  have hfin : ((m.orbKey m.phi) '' {d | d ∈ m.dom ∧ ¬ inExt m d}).Finite :=
    ((List.finite_toSet m.dom).subset (fun d (hd : d ∈ {d | d ∈ m.dom ∧ ¬ inExt m d}) => hd.1)).image _
  have hdisj : Disjoint ((m.orbKey m.phi) '' {d | d ∈ m.dom ∧ ¬ inExt m d})
      {m.orbKey m.phi m.c1} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨d, ⟨hd, hne⟩, e⟩
    exact hne e
  rw [hsplit, Set.ncard_union_eq hdisj hfin (Set.finite_singleton _), Set.ncard_singleton]

end FaceGen


section FaceGlue

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

open Classical in
/-- the face key on the glued dart type -/
noncomputable def fpsi (mL : MData D) (mR : MData D') (z : D ⊕ D') : ℕ :=
  if h : ∃ u ∈ mR.dom, u ∉ mR.baSeg ∧ embR mL mR u = z then fk mR 2 (Classical.choose h)
  else match z with
    | .inl x => fk mL 1 x
    | .inr d => fk mR 2 d

theorem fpsi_emb (G : GlueGood mL mR) {u : D'} (hu : u ∈ mR.dom) (hub : u ∉ mR.baSeg) :
    fpsi mL mR (embR mL mR u) = fk mR 2 u := by
  have h : ∃ u' ∈ mR.dom, u' ∉ mR.baSeg ∧ embR mL mR u' = embR mL mR u := ⟨u, hu, hub, rfl⟩
  unfold fpsi
  simp only [h, dite_true]
  obtain ⟨hd, -, he⟩ := Classical.choose_spec h
  rw [embR_inj G hd hu he]

theorem fpsi_inl (G : GlueGood mL mR) {x : D} (hx : x ∉ mL.restSeg) (hxd : x ∈ mL.dom) :
    fpsi mL mR (Sum.inl x) = fk mL 1 x := by
  have h : ¬ ∃ u ∈ mR.dom, u ∉ mR.baSeg ∧ embR mL mR u = Sum.inl x := by
    rintro ⟨u, hu, hub, he⟩
    obtain ⟨i, hi⟩ := embR_eq_inl he
    rcases hi with ⟨hQ, hP⟩ | ⟨hQ, p, hP, hw⟩
    · exact hub (List.mem_of_getElem? hQ)
    · obtain ⟨r, hr, hpr⟩ := (mem_ccw_iff G.hL).1 (List.mem_of_getElem? hP)
      have hrd : r ∈ mL.dom := G.hL.closed.restSeg_subset G.hL.c2_mem hr
      rw [hpr, G.hL.alp_alp hrd] at hw
      exact hx (hw ▸ hr)
  unfold fpsi
  simp only [h, dite_false]

theorem exists_wit_of_rest (G : GlueGood mL mR) {x : D} (hx : x ∈ mL.restSeg) :
    ∃ u ∈ mR.dom, u ∉ mR.baSeg ∧ embR mL mR u = Sum.inl x := by
  have hxd : x ∈ mL.dom := G.hL.closed.restSeg_subset G.hL.c2_mem hx
  have hp : mL.alp x ∈ ccwArc mL := (mem_ccw_iff G.hL).2 ⟨x, hx, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
  have hilt := (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨q, hq⟩ : ∃ q, mR.baSeg[i]? = some q :=
    ⟨_, List.getElem?_eq_getElem (by rw [← G.hlen]; exact hilt)⟩
  have hqd : q ∈ mR.dom := G.mem_domQ (List.mem_of_getElem? hq)
  refine ⟨mR.alp q, G.hR.alp_mem hqd, G.alpQ (List.mem_of_getElem? hq), ?_⟩
  have := embR_aQ G hq hi
  rw [this, G.hL.alp_alp hxd]

theorem phi_emb_nb (G : GlueGood mL mR) {u : D'} (hu : u ∈ mR.dom) (hub : u ∉ mR.baSeg)
    (hne : mR.phi u ≠ mR.c1) : mR.phi u ∉ mR.baSeg := by
  intro hmem
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
  have hjlt := (List.getElem?_eq_some_iff.1 hj).1
  have hj' : mR.baSeg[j] = mR.phi u := Option.some.inj (by rw [← List.getElem?_eq_getElem hjlt, hj])
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    apply hne
    rw [← hj', baSeg_getElem G.hR hjlt]; rfl
  · have hj1 : j - 1 + 1 < mR.baSeg.length := by omega
    have hprev : mR.baSeg[j - 1] ∈ mR.dom := G.mem_domQ (List.getElem_mem (by omega))
    have e : mR.phi mR.baSeg[j - 1] = mR.baSeg[j] := by
      rw [baSeg_getElem G.hR (by omega), baSeg_getElem G.hR hjlt,
        show j = (j - 1) + 1 by omega, Function.iterate_succ_apply']
      rfl
    have : u = mR.baSeg[j - 1] :=
      G.hR.permOn_phi.2 u hu _ hprev (by rw [e, hj'])
    exact hub (this ▸ List.getElem_mem (by omega))

end FaceGlue


section FaceInv

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem inExt_of_phi (h : m.IsMullin) {x : D} (hx : x ∈ m.dom) (e : inExt m (m.phi x)) :
    inExt m x := by
  unfold inExt at *
  rw [key_phi h hx] at e; exact e

theorem fpsi_phi (G : GlueGood mL mR) {z : D ⊕ D'} (hz : z ∈ (glue mL mR).dom) :
    fpsi mL mR ((glue mL mR).phi z) = fpsi mL mR z := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  by_cases hw : ∃ u ∈ mR.dom, u ∉ mR.baSeg ∧ embR mL mR u = z
  · obtain ⟨u, hu, hub, rfl⟩ := hw
    rw [fpsi_emb G hu hub]
    obtain ⟨h1, h2⟩ := phi_emb G hu hub
    by_cases hc : mR.phi u = mR.c1
    · rw [h2 hc]
      have hext : inExt mR u := inExt_of_phi G.hR hu (by
        unfold inExt; rw [hc])
      rw [fk_ext 2 hext]
      have hc1 : mL.c1 ∈ mL.baSeg := c1_mem_ba G.hL (gg_ba_ne G)
      rw [glue_c1, fpsi_inl G (fun h => ba_rest_disj G.hL hc1 h) G.hL.c1_mem]
      exact fk_ext 1 (by unfold inExt; rfl)
    · rw [h1 hc, fpsi_emb G (G.hR.permOn_phi.1 u hu) (phi_emb_nb G hu hub hc), fk_phi G.hR 2 hu]
  · have hzl : ∃ x, z = Sum.inl x := by
      rcases mem_glue_dom.1 hz with ⟨x, -, rfl⟩ | ⟨d, hd, he, rfl⟩
      · exact ⟨x, rfl⟩
      · exact absurd ⟨d, hd, (embR_eq_inr G hd he).2.1, he⟩ hw
    obtain ⟨x, rfl⟩ := hzl
    rcases mem_glue_dom.1 hz with ⟨x', hx', hxx⟩ | ⟨d, hd, he, hdd⟩
    swap
    · exact absurd hdd (by simp)
    have hxx' := Sum.inl.inj hxx
    subst hxx'
    have hxr : x ∉ mL.restSeg := fun hr => hw (exists_wit_of_rest G hr)
    rw [fpsi_inl G hxr hx']
    obtain ⟨bl, hbl, -⟩ := ba_getLast G.hL (gg_ba_ne G)
    by_cases hxb : x = bl
    · subst hxb
      have : (glue mL mR).phi (Sum.inl x) = (glue mL mR).c2 := (glue_c2_eq hbl).symm
      rw [this, c2g_eq_emb G]
      have hc2d : mR.c2 ∈ mR.dom := G.hR.c2_mem
      have hc2b : mR.c2 ∉ mR.baSeg := fun hb => ba_rest_disj G.hR hb (c2_mem_rest G.hR)
      rw [fpsi_emb G hc2d hc2b]
      have e1 : inExt mR mR.c2 := (inExt_iff G.hR hc2d).2 (Or.inr (c2_mem_rest G.hR))
      have e2 : inExt mL x := (inExt_iff G.hL hx').2 (Or.inl (List.mem_of_getLast? hbl))
      rw [fk_ext 2 e1, fk_ext 1 e2]
    · have hx1 : mL.alp x ∉ ccwArc mL := by
        rw [alp_mem_ccw_iff G.hL hx']; exact hxr
      have hx2 : mL.alp x ≠ mL.sigInv (mL.alp pl) := by
        rw [gg_e0_eq G hpl hbl]
        intro e
        have := congrArg mL.alp e
        rw [G.hL.alp_alp hx', G.hL.alp_alp (G.hL.baSeg_subset_dom (List.mem_of_getLast? hbl))] at this
        exact hxb this
      have hphi : (glue mL mR).phi (Sum.inl x) = Sum.inl (mL.phi x) := by
        show glueSig mL mR (Sum.inl (mL.alp x)) = _
        rw [glueSig_off hx1 hx2 hpl hql]; rfl
      rw [hphi]
      have hpd : mL.phi x ∈ mL.dom := G.hL.permOn_phi.1 x hx'
      have hpr : mL.phi x ∉ mL.restSeg := by
        intro hr
        have hext : inExt mL x := inExt_of_phi G.hL hx' ((inExt_iff G.hL hpd).2 (Or.inr hr))
        rcases (inExt_iff G.hL hx').1 hext with hb | hb
        · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hb
          have hjlt := (List.getElem?_eq_some_iff.1 hj).1
          have hj' : mL.baSeg[j] = x := Option.some.inj (by rw [← List.getElem?_eq_getElem hjlt, hj])
          by_cases hlast : j + 1 < mL.baSeg.length
          · have e : mL.phi x = mL.baSeg[j + 1] := by
              rw [← hj']
              exact (baSeg_sig_alp G.hL hlast).symm ▸ rfl
            exact ba_rest_disj G.hL (e ▸ List.getElem_mem hlast) hr
          · apply hxb
            have : mL.baSeg.getLast? = some x := by
              rw [List.getLast?_eq_getElem?, show mL.baSeg.length - 1 = j by omega, hj]
            rw [hbl] at this; exact (Option.some.inj this).symm
        · exact hxr hb
      rw [fpsi_inl G hpr hpd, fk_phi G.hL 1 hx']

end FaceInv


section FCount

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem glue_rotSys (G : GlueGood mL mR) : RotSys (glue mL mR) :=
  ⟨glue_nodup G, fun _ hz => glue_alp_mem G hz, fun _ hz => glue_alp_alp G hz, glue_permOn_sig G⟩

theorem glue_F_ge (G : GlueGood mL mR) :
    mL.orbCount mL.phi + mR.orbCount mR.phi ≤ (glue mL mR).orbCount (glue mL mR).phi + 1 := by
  classical
  set IL : Set ℕ := (mL.orbKey mL.phi) '' {d | d ∈ mL.dom ∧ ¬ inExt mL d} with hIL
  set IR : Set ℕ := (mR.orbKey mR.phi) '' {d | d ∈ mR.dom ∧ ¬ inExt mR d} with hIR
  have hFL : mL.orbCount mL.phi = IL.ncard + 1 := orbCount_phi_eq G.hL
  have hFR : mR.orbCount mR.phi = IR.ncard + 1 := orbCount_phi_eq G.hR
  have hfL : IL.Finite := ((List.finite_toSet mL.dom).subset
    (fun d (hd : d ∈ {d | d ∈ mL.dom ∧ ¬ inExt mL d}) => hd.1)).image _
  have hfR : IR.Finite := ((List.finite_toSet mR.dom).subset
    (fun d (hd : d ∈ {d | d ∈ mR.dom ∧ ¬ inExt mR d}) => hd.1)).image _
  set T : Set ℕ := ({0} ∪ (fun k => 1 + 2 * k) '' IL) ∪ (fun k => 2 + 2 * k) '' IR with hT
  have hTsub : T ⊆ fpsi mL mR '' {d | d ∈ (glue mL mR).dom} := by
    rintro _ ((rfl | ⟨k, ⟨x, ⟨hx, hxe⟩, rfl⟩, rfl⟩) | ⟨k, ⟨u, ⟨hu, hue⟩, rfl⟩, rfl⟩)
    · have hc1 : mL.c1 ∈ mL.baSeg := c1_mem_ba G.hL (gg_ba_ne G)
      refine ⟨Sum.inl mL.c1, mem_glue_dom.2 (Or.inl ⟨_, G.hL.c1_mem, rfl⟩), ?_⟩
      show fpsi mL mR (Sum.inl mL.c1) = 0
      rw [fpsi_inl G (fun h => ba_rest_disj G.hL hc1 h) G.hL.c1_mem]
      exact fk_ext 1 (by unfold inExt; rfl)
    · have hxr : x ∉ mL.restSeg := fun h => hxe ((inExt_iff G.hL hx).2 (Or.inr h))
      refine ⟨Sum.inl x, mem_glue_dom.2 (Or.inl ⟨x, hx, rfl⟩), ?_⟩
      show fpsi mL mR (Sum.inl x) = _
      rw [fpsi_inl G hxr hx, fk_inner 1 hxe]
    · have hub : u ∉ mR.baSeg := fun h => hue ((inExt_iff G.hR hu).2 (Or.inl h))
      refine ⟨embR mL mR u, embR_mem_dom G hu, ?_⟩
      show fpsi mL mR (embR mL mR u) = _
      rw [fpsi_emb G hu hub, fk_inner 2 hue]
  have hd1 : Disjoint ({0} : Set ℕ) ((fun k => 1 + 2 * k) '' IL) := by
    rw [Set.disjoint_left]
    rintro _ rfl ⟨k, -, hk⟩
    simp only at hk
    omega
  have hd2 : Disjoint ({0} ∪ (fun k => 1 + 2 * k) '' IL) ((fun k => 2 + 2 * k) '' IR) := by
    rw [Set.disjoint_left]
    rintro _ (rfl | ⟨a, -, rfl⟩) ⟨b, -, hb⟩
    · simp only at hb; omega
    · simp only at hb; omega
  have i1 : Function.Injective (fun k : ℕ => 1 + 2 * k) := fun a b h => by
    have : 1 + 2 * a = 1 + 2 * b := h
    omega
  have i2 : Function.Injective (fun k : ℕ => 2 + 2 * k) := fun a b h => by
    have : 2 + 2 * a = 2 + 2 * b := h
    omega
  have hTcard : T.ncard = 1 + IL.ncard + IR.ncard := by
    rw [hT, Set.ncard_union_eq hd2 ((Set.finite_singleton _).union (hfL.image _)) (hfR.image _),
      Set.ncard_union_eq hd1 (Set.finite_singleton _) (hfL.image _), Set.ncard_singleton,
      Set.ncard_image_of_injective IL i1, Set.ncard_image_of_injective IR i2]
  have hfinG : (fpsi mL mR '' {d | d ∈ (glue mL mR).dom}).Finite := (List.finite_toSet _).image _
  have hge := orbCount_ge_ncard (glue_nodup G) (glue_rotSys G).permPhi (fpsi mL mR)
    (fun x hx => fpsi_phi G hx)
  have h1 := Set.ncard_le_ncard hTsub hfinG
  omega

end FCount


end DirectedUST.Mullin.GM
