module

public import DirectedUST.Infrastructure.Mullin.Geodesic.GlueMullin
public import DirectedUST.Infrastructure.Mullin.Geodesic.LensR

/-!
# Cutting the glue back: the left and right dart sets (packet LG18, part 1)

For `GlueGood mL mR` with `glue mL mR` intrinsic Mullin, and `Pg = (ccwArc mL).map Sum.inl`, the
dart sets `leftDartSet`, `rightDartSet` of `Pg` in the glue are the images of `mL.dom` (as `inl`)
and of `mR.dom` (as `embR`).  The face analysis: the faces of the glue that meet an `inr` dart are
the `embR`-images of the non-exterior faces of `mR` (`phi_emb`), and the exterior face of the glue is
that of `mR` with the arc `ba` replaced.
-/

@[expose] public section

namespace DirectedUST.Mullin.GM

open DirectedUST DirectedUST.Mullin.Lens

section Face

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {mL : MData D} {mR : MData D'}

/-- the list `ba ++ P` of the cut, in the glue -/
abbrev gcC (mL : MData D) (mR : MData D') : List (D ⊕ D') :=
  (glue mL mR).baSeg ++ (ccwArc mL).map Sum.inl

theorem mem_gcC {z : D ⊕ D'} (G : GlueGood mL mR) :
    z ∈ gcC mL mR ↔ ∃ x, z = Sum.inl x ∧ (x ∈ mL.baSeg ∨ x ∈ ccwArc mL) := by
  unfold gcC
  rw [glue_baSeg G]
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, rfl, Or.inl hx⟩
    · exact ⟨x, rfl, Or.inr hx⟩
  · rintro ⟨x, rfl, hx | hx⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩

theorem inr_not_mem_gcC (G : GlueGood mL mR) (u : D') : Sum.inr u ∉ gcC mL mR := by
  intro h
  obtain ⟨x, hx, -⟩ := (mem_gcC G).1 h
  cases hx

/-- exterior darts of the right map, by faces -/
theorem ext_iff_fc {m : MData D} (h : m.IsMullin) {u : D} (hu : u ∈ m.dom) :
    fc h u = fc h m.c1 ↔ (u ∈ m.baSeg ∨ u ∈ m.restSeg) := by
  rw [← mem_ext_iff h]
  rw [fc_eq_iff h hu h.c1_mem]
  constructor
  · rintro ⟨k, hk⟩
    -- `φ^k u = c1` : u lies on the face of c1
    have h1 : fc h u = fc h m.c1 := (fc_eq_iff h hu h.c1_mem).2 ⟨k, hk⟩
    obtain ⟨j, hj⟩ := (fc_eq_iff h h.c1_mem hu).1 h1.symm
    exact ⟨j, hj⟩
  · rintro ⟨k, hk⟩
    have h1 : fc h m.c1 = fc h u := (fc_eq_iff h h.c1_mem hu).2 ⟨k, hk⟩
    exact (fc_eq_iff h hu h.c1_mem).1 h1.symm


/-- the face permutation of the glue follows that of `mR` on non-exterior faces of `mR` -/
theorem glue_phi_iter_emb (G : GlueGood mL mR) {u : D'} (hu : u ∈ mR.dom)
    (hne : fc G.hR u ≠ fc G.hR mR.c1) (k : ℕ) :
    mR.phi^[k] u ∈ mR.dom ∧ fc G.hR (mR.phi^[k] u) ≠ fc G.hR mR.c1 ∧
      (glue mL mR).phi^[k] (embR mL mR u) = embR mL mR (mR.phi^[k] u) := by
  induction k with
  | zero => exact ⟨hu, hne, rfl⟩
  | succ k ih =>
    obtain ⟨hv, hvne, he⟩ := ih
    have hvb : mR.phi^[k] u ∉ mR.baSeg := fun hb => hvne (fc_ba G.hR hb)
    have hphi : mR.phi (mR.phi^[k] u) ∈ mR.dom := G.hR.permOn_phi.1 _ hv
    have hfc : fc G.hR (mR.phi (mR.phi^[k] u)) = fc G.hR (mR.phi^[k] u) := fc_phi G.hR hv
    have hc1 : mR.phi (mR.phi^[k] u) ≠ mR.c1 := fun e => hvne (by rw [← hfc, e])
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', he]
    refine ⟨hphi, by rw [hfc]; exact hvne, (phi_emb G hv hvb).1 hc1⟩

/-- two non-boundary darts of `mR` on one face have glued darts on one face of the glue -/
theorem fc_emb_eq (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) {u u' : D'} (hu : u ∈ mR.dom)
    (hu' : u' ∈ mR.dom) (hf : fc G.hR u = fc G.hR u') (hnb : u ∉ mR.baSeg) (hnb' : u' ∉ mR.baSeg) :
    fc hg (embR mL mR u) = fc hg (embR mL mR u') := by
  by_cases hext : fc G.hR u = fc G.hR mR.c1
  · have h1 : u ∈ mR.restSeg := ((ext_iff_fc G.hR hu).1 hext).resolve_left hnb
    have h2 : u' ∈ mR.restSeg :=
      ((ext_iff_fc G.hR hu').1 (hf ▸ hext).symm.symm |>.resolve_left hnb')
    have e1 : embR mL mR u ∈ (glue mL mR).restSeg := by
      rw [glue_restSeg G]; exact List.mem_map.2 ⟨u, h1, rfl⟩
    have e2 : embR mL mR u' ∈ (glue mL mR).restSeg := by
      rw [glue_restSeg G]; exact List.mem_map.2 ⟨u', h2, rfl⟩
    rw [fc_restSeg hg e1, fc_restSeg hg e2]
  · obtain ⟨k, hk⟩ := (fc_eq_iff G.hR hu hu').1 hf
    have := (glue_phi_iter_emb G hu hext k).2.2
    rw [hk] at this
    exact ((fc_eq_iff hg (embR_mem_dom G hu) (embR_mem_dom G hu')).2 ⟨k, this⟩)

/-- every face of the glue reached from the right is in `R̂(ba ∪ P)`: the glued darts of `mR`
off `ba` -/
theorem fc_emb_mem_rfaces (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) {u : D'}
    (hu : u ∈ mR.dom) (hnb : u ∉ mR.baSeg) :
    fc hg (embR mL mR u) ∈ RFaces hg (gcC mL mR) := by
  have key := freach_P_all G.hR G.gR.1 (pSimple_of_isGeo12 G.hR G.gR) (fc G.hR u)
  generalize hF : fc G.hR u = f at key
  induction key generalizing u with
  | seed hs =>
    have hs' : fc G.hR u = fc G.hR mR.c1 := by rw [hF]; exact Set.mem_singleton_iff.1 hs
    have h1 : u ∈ mR.restSeg := ((ext_iff_fc G.hR hu).1 hs').resolve_left hnb
    have e1 : embR mL mR u ∈ (glue mL mR).restSeg := by
      rw [glue_restSeg G]; exact List.mem_map.2 ⟨u, h1, rfl⟩
    rw [fc_restSeg hg e1]
    exact FReach.seed rfl
  | @step f x _ hx hxf hxb haxb ih =>
    have hxe : embR mL mR x = Sum.inr x := embR_rest hxb haxb
    have ihx := ih (u := x) hx hxb hxf
    rw [hxe] at ihx
    have hxd : (Sum.inr x : D ⊕ D') ∈ (glue mL mR).dom := mem_glue_dom.2 (Or.inr ⟨x, hx, hxe, rfl⟩)
    have hax : embR mL mR (mR.alp x) = Sum.inr (mR.alp x) := embR_alp_rest G hx hxe
    have hst := FReach.step (Sum.inr x) ihx hxd rfl (inr_not_mem_gcC G x)
      (by show embR mL mR (mR.alp x) ∉ _; rw [hax]; exact inr_not_mem_gcC G _)
    have hfa : fc hg ((glue mL mR).alp (Sum.inr x)) = fc hg (embR mL mR u) := by
      show fc hg (embR mL mR (mR.alp x)) = _
      refine fc_emb_eq G hg (G.hR.alp_mem hx) hu ?_ ?_ hnb
      · exact hF.symm
      · intro hb
        have := G.hR.alp_alp hx
        exact haxb hb
    rw [← hfa]
    exact hst


/-- a glued dart that is `inl x` with `x ∉ P` and `embR u = inl x` has `α x` on `P` -/
theorem embR_inl_alp (G : GlueGood mL mR) {u : D'} (_hu : u ∈ mR.dom) (hnb : u ∉ mR.baSeg) {x : D}
    (h : embR mL mR u = Sum.inl x) : mL.alp x ∈ ccwArc mL := by
  obtain ⟨i, c⟩ := embR_eq_inl h
  rcases c with ⟨hQ, -⟩ | ⟨-, p, hP, hw⟩
  · exact absurd (List.mem_of_getElem? hQ) hnb
  · rw [hw, G.hL.alp_alp (G.mem_domP (List.mem_of_getElem? hP))]
    exact List.mem_of_getElem? hP

/-- the invariant of the faces of `R̂`: every `inl` dart of the face is on `ba ∪ P` or its
reverse is -/
def GInv (hg : (glue mL mR).IsMullin) (f : Fc hg) : Prop :=
  ∀ z ∈ (glue mL mR).dom, fc hg z = f → ∀ x, z = Sum.inl x →
    (x ∈ mL.baSeg ∨ x ∈ ccwArc mL) ∨ (mL.alp x ∈ mL.baSeg ∨ mL.alp x ∈ ccwArc mL)

theorem ginv_ext (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) :
    GInv hg (fc hg (glue mL mR).c1) := by
  intro z hz hzf x hx
  subst hx
  rcases (ext_iff_fc hg hz).1 hzf with hb | hr
  · rw [glue_baSeg G] at hb
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hb
    cases hyx
    exact Or.inl (Or.inl hy)
  · rw [glue_restSeg G] at hr
    obtain ⟨u, hu, hue⟩ := List.mem_map.1 hr
    have hud : u ∈ mR.dom := G.hR.closed.restSeg_subset G.hR.c2_mem hu
    have hub : u ∉ mR.baSeg := fun hb => ba_rest_disj G.hR hb hu
    exact Or.inr (Or.inr (embR_inl_alp G hud hub hue))

theorem ginv_of_rfaces (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) {f : Fc hg}
    (hf : f ∈ RFaces hg (gcC mL mR)) : GInv hg f := by
  have hf' : FReach hg (gcC mL mR) {fc hg (glue mL mR).c1} f := hf
  clear hf
  induction hf' with
  | seed hs => rw [Set.mem_singleton_iff.1 hs]; exact ginv_ext G hg
  | @step f x _ hx hxf hxC haxC ih =>
    rcases mem_glue_dom.1 hx with ⟨x', hx', rfl⟩ | ⟨u, hu, hue, rfl⟩
    · exfalso
      have := ih (Sum.inl x') hx hxf x' rfl
      rcases this with h1 | h1
      · exact hxC ((mem_gcC G).2 ⟨x', rfl, h1⟩)
      · exact haxC ((mem_gcC G).2 ⟨mL.alp x', rfl, h1⟩)
    · obtain ⟨-, hub, haub⟩ := embR_eq_inr G hu hue
      have hae := embR_alp_rest G hu hue
      have hαd := G.hR.alp_mem hu
      rintro z hz hzf x' rfl
      by_cases hext : fc G.hR (mR.alp u) = fc G.hR mR.c1
      · have h1 : mR.alp u ∈ mR.restSeg := ((ext_iff_fc G.hR hαd).1 hext).resolve_left haub
        have e1 : embR mL mR (mR.alp u) ∈ (glue mL mR).restSeg := by
          rw [glue_restSeg G]; exact List.mem_map.2 ⟨_, h1, rfl⟩
        have hfc : fc hg ((glue mL mR).alp (Sum.inr u)) = fc hg (glue mL mR).c1 := by
          show fc hg (embR mL mR (mR.alp u)) = _
          exact fc_restSeg hg e1
        exact ginv_ext G hg _ hz (hzf.trans hfc) x' rfl
      · have hfc : fc hg (Sum.inl x') = fc hg (embR mL mR (mR.alp u)) := hzf
        obtain ⟨k, hk⟩ := (fc_eq_iff hg (embR_mem_dom G hαd) hz).1 hfc.symm
        obtain ⟨hv, hvne, he⟩ := glue_phi_iter_emb G hαd hext k
        rw [he] at hk
        have hvb : mR.phi^[k] (mR.alp u) ∉ mR.baSeg := fun hb => hvne (fc_ba G.hR hb)
        exact Or.inr (Or.inr (embR_inl_alp G hv hvb hk))

/-- darts of `mL` are in the left set -/
theorem leftDartSet_inl (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) {x : D} (hx : x ∈ mL.dom) :
    leftDartSet hg ((ccwArc mL).map Sum.inl) (Sum.inl x) := by
  by_cases hf : fc hg (Sum.inl x) ∈ RFaces hg (gcC mL mR)
  · have := ginv_of_rfaces G hg hf (Sum.inl x) ?_ rfl x rfl
    · rcases this with h1 | h1
      · exact Or.inl ((mem_gcC G).2 ⟨x, rfl, h1⟩)
      · exact Or.inr (Or.inl ((mem_gcC G).2 ⟨mL.alp x, rfl, h1⟩))
    · exact mem_glue_dom.2 (Or.inl ⟨x, hx, rfl⟩)
  · exact Or.inr (Or.inr hf)

/-- darts of `mR` off `ba` and off the reverse of `ba` are not in the left set -/
theorem not_leftDartSet_inr (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) {u : D'}
    (hu : u ∈ mR.dom) (hue : embR mL mR u = Sum.inr u) :
    ¬ leftDartSet hg ((ccwArc mL).map Sum.inl) (Sum.inr u) := by
  obtain ⟨-, hub, -⟩ := embR_eq_inr G hu hue
  have hae := embR_alp_rest G hu hue
  rintro (h | h | h)
  · exact inr_not_mem_gcC G u h
  · have h' : embR mL mR (mR.alp u) ∈ gcC mL mR := h
    rw [hae] at h'
    exact inr_not_mem_gcC G _ h'
  · refine h ?_
    have := fc_emb_mem_rfaces G hg hu hub
    rwa [hue] at this

theorem rightDartSet_iff (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) {z : D ⊕ D'}
    (hz : z ∈ (glue mL mR).dom) :
    rightDartSet hg ((ccwArc mL).map Sum.inl) z ↔ ∃ u ∈ mR.dom, embR mL mR u = z := by
  rcases mem_glue_dom.1 hz with ⟨x, hx, rfl⟩ | ⟨u, hu, hue, rfl⟩
  · constructor
    · rintro (h | h | ⟨h1, h2⟩)
      · obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h
        cases hyx
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
        obtain ⟨q, hq⟩ : ∃ q, mR.baSeg[i]? = some q :=
          ⟨_, List.getElem?_eq_getElem (by rw [← G.hlen]; exact (List.getElem?_eq_some_iff.1 hi).1)⟩
        exact ⟨q, G.mem_domQ (List.mem_of_getElem? hq), embR_Q G hq hi⟩
      · obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h
        have hyx' : mL.alp x = y := by cases hyx; rfl
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
        obtain ⟨q, hq⟩ : ∃ q, mR.baSeg[i]? = some q :=
          ⟨_, List.getElem?_eq_getElem (by rw [← G.hlen]; exact (List.getElem?_eq_some_iff.1 hi).1)⟩
        have hqd := G.mem_domQ (List.mem_of_getElem? hq)
        refine ⟨mR.alp q, G.hR.alp_mem hqd, ?_⟩
        have := embR_aQ G hq hi
        rw [this, ← hyx', G.hL.alp_alp hx]
      · exfalso
        apply h1
        have := ginv_of_rfaces G hg h2 (Sum.inl x) hz rfl x rfl
        rcases this with h1 | h1
        · exact Or.inl ((mem_gcC G).2 ⟨x, rfl, h1⟩)
        · exact Or.inr ((mem_gcC G).2 ⟨mL.alp x, rfl, h1⟩)
    · rintro ⟨u, hu, hue⟩
      obtain ⟨i, hi⟩ := embR_eq_inl hue
      rcases hi with ⟨hQ, hP⟩ | ⟨hQ, p, hP, hw⟩
      · exact Or.inl (List.mem_map.2 ⟨x, List.mem_of_getElem? hP, rfl⟩)
      · refine Or.inr (Or.inl (List.mem_map.2 ⟨p, List.mem_of_getElem? hP, ?_⟩))
        show Sum.inl p = Sum.inl (mL.alp x)
        rw [hw, G.hL.alp_alp (G.mem_domP (List.mem_of_getElem? hP))]
  · constructor
    · intro _; exact ⟨u, hu, hue⟩
    · intro _
      obtain ⟨-, hub, haub⟩ := embR_eq_inr G hu hue
      have hae := embR_alp_rest G hu hue
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rintro (h | h)
        · exact inr_not_mem_gcC G u h
        · have h' : embR mL mR (mR.alp u) ∈ gcC mL mR := h
          rw [hae] at h'
          exact inr_not_mem_gcC G _ h'
      · have := fc_emb_mem_rfaces G hg hu hub
        rwa [hue] at this

/-- the dart list of the left set of the glue cut: `inl` of the darts of `mL` -/
def glueSL (mL : MData D) (_mR : MData D') : List (D ⊕ D') := mL.dom.map Sum.inl

/-- the dart list of the right set of the glue cut: the glued darts of `mR` -/
def glueSR (mL : MData D) (mR : MData D') : List (D ⊕ D') := mR.dom.map (embR mL mR)

theorem glueSL_nodup (G : GlueGood mL mR) : (glueSL mL mR).Nodup :=
  G.hL.nodup.map Sum.inl_injective

theorem glueSR_nodup (G : GlueGood mL mR) : (glueSR mL mR).Nodup :=
  List.Nodup.map_on (fun _ hx _ hy h => embR_inj G hx hy h) G.hR.nodup

theorem mem_glueSL (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) (z : D ⊕ D') :
    z ∈ glueSL mL mR ↔ z ∈ (glue mL mR).dom ∧ leftDartSet hg ((ccwArc mL).map Sum.inl) z := by
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact ⟨mem_glue_dom.2 (Or.inl ⟨x, hx, rfl⟩), leftDartSet_inl G hg hx⟩
  · rintro ⟨hz, hl⟩
    rcases mem_glue_dom.1 hz with ⟨x, hx, rfl⟩ | ⟨u, hu, hue, rfl⟩
    · exact List.mem_map.2 ⟨x, hx, rfl⟩
    · exact absurd hl (not_leftDartSet_inr G hg hu hue)

theorem mem_glueSR (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) (z : D ⊕ D') :
    z ∈ glueSR mL mR ↔ z ∈ (glue mL mR).dom ∧ rightDartSet hg ((ccwArc mL).map Sum.inl) z := by
  constructor
  · intro hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
    exact ⟨embR_mem_dom G hu, (rightDartSet_iff G hg (embR_mem_dom G hu)).2 ⟨u, hu, rfl⟩⟩
  · rintro ⟨hz, hr⟩
    obtain ⟨u, hu, hue⟩ := (rightDartSet_iff G hg hz).1 hr
    exact List.mem_map.2 ⟨u, hu, hue⟩

theorem vt_glue_inl_inj (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) {x y : D}
    (hx : x ∈ mL.dom) (hy : y ∈ mL.dom) (h : vt hg (Sum.inl x : D ⊕ D') = vt hg (Sum.inl y)) :
    vt G.hL x = vt G.hL y := by
  have hxd : (Sum.inl x : D ⊕ D') ∈ (glue mL mR).dom := mem_glue_dom.2 (Or.inl ⟨x, hx, rfl⟩)
  have hyd : (Sum.inl y : D ⊕ D') ∈ (glue mL mR).dom := mem_glue_dom.2 (Or.inl ⟨y, hy, rfl⟩)
  have h1 := (orbKey_eq_iff hg.nodup hg.permOn_sig hxd hyd).2 ((vt_eq_iff hg hxd hyd).1 h)
  have h2 := glue_key_inl G hx hy h1
  exact (vt_eq_iff G.hL hx hy).2 ((orbKey_eq_iff G.hL.nodup G.hL.permOn_sig hx hy).1 h2)

/-- the path `Pg` has no repeated vertex in the glue -/
theorem glue_pSimple (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) :
    PSimple hg ((ccwArc mL).map Sum.inl) := by
  have hL := pSimple_of_isGeo12 G.hL G.gL
  set P := ccwArc mL with hP
  set l := P ++ (P.getLast?.map mL.alp).toList with hl
  have hlL : (l.map (vt G.hL)).Nodup := by
    have : l.map (vt G.hL) = P.map (vt G.hL) ++ (P.getLast?.map fun d => vt G.hL (mL.alp d)).toList := by
      simp [hl, List.map_append]
      cases P.getLast? <;> simp
    rw [this]; exact hL
  have hmem : ∀ x ∈ l, x ∈ mL.dom := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ccwArc_mem_dom G.hL hx
    · rw [Option.mem_toList] at hx
      obtain ⟨d, hd, hdx⟩ := Option.map_eq_some_iff.1 hx
      subst hdx
      exact G.hL.alp_mem (ccwArc_mem_dom G.hL (List.mem_of_getLast? hd))
  have hgl : PSimple hg (P.map Sum.inl) ↔ (l.map fun x => vt hg (Sum.inl x : D ⊕ D')).Nodup := by
    unfold PSimple
    have : (l.map fun x => vt hg (Sum.inl x : D ⊕ D')) =
        (P.map Sum.inl).map (vt hg) ++ ((P.map Sum.inl).getLast?.map fun d => vt hg ((glue mL mR).alp d)).toList := by
      simp only [hl, List.map_append, List.map_map, Function.comp_def, List.getLast?_map]
      congr 1
      cases P.getLast? <;> simp [glue]
    rw [this]
  rw [hgl]
  have hinj := List.inj_on_of_nodup_map hlL
  have hlnd : l.Nodup := List.Nodup.of_map _ hlL
  exact List.Nodup.map_on (fun x hx y hy hxy => hinj hx hy (vt_glue_inl_inj G hg (hmem x hx) (hmem y hy) hxy)) hlnd

end Face

end DirectedUST.Mullin.GM
