module

public import DirectedUST.Infrastructure.Mullin.Geodesic.GlueCutSig
public import DirectedUST.Infrastructure.Mullin.Generic.Transport
public import DirectedUST.Infrastructure.Mullin.Geodesic.Orient

/-!
# Mullin data are transported along unmarked isomorphisms (packet LG18, part 3)

If `T : Transport f m m'` with `m'` an intrinsic Mullin datum, then `m` satisfies the 14 conjuncts of
`MData.IsMullin` as soon as `v̄ ≤ |ba|` and `ē` is empty (the marks are not transported).  This is used
for the left restriction of the glue, which is isomorphic to `mL` (`glue_iso_left`) but whose
Mullin property is needed to run the orientation transfer (`restrict_orient_left`).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

section Gen

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {m : MData D} {m' : MData D'} {f : D → D'}

theorem Transport.alp_alp' (T : Transport f m m') (hm' : m'.IsMullin) {d : D} (hd : d ∈ m.dom) :
    m.alp (m.alp d) = d := by
  have h1 := T.closed.alp_mem hd
  refine (T.inj (T.closed.alp_mem h1) hd).1 ?_
  rw [T.alp _ h1, T.alp _ hd, hm'.alp_alp (T.mem' hd)]

theorem Transport.sig_sigInv' (T : Transport f m m') (hm' : m'.IsMullin) {d : D} (hd : d ∈ m.dom) :
    m.sig (m.sigInv d) = d := by
  have h1 := T.closed.sigInv_mem hd
  refine (T.inj (T.closed.sig_mem h1) hd).1 ?_
  rw [T.sig _ h1, T.sigInv _ hd, hm'.sig_sigInv (T.mem' hd)]

theorem Transport.sigInv_sig' (T : Transport f m m') (hm' : m'.IsMullin) {d : D} (hd : d ∈ m.dom) :
    m.sigInv (m.sig d) = d := by
  have h1 := T.closed.sig_mem hd
  refine (T.inj (T.closed.sigInv_mem h1) hd).1 ?_
  rw [T.sigInv _ h1, T.sig _ hd, hm'.sigInv_sig (T.mem' hd)]

theorem Transport.permOn_sig' (T : Transport f m m') (hm' : m'.IsMullin) : PermOn m m.sig :=
  ⟨fun d hd => T.closed.sig_mem hd, fun d hd e he h => by
    rw [← T.sigInv_sig' hm' hd, h, T.sigInv_sig' hm' he]⟩

theorem Transport.permOn_phi' (T : Transport f m m') (hm' : m'.IsMullin) : PermOn m m.phi :=
  ⟨fun d hd => T.closed.phi_mem hd, fun d hd e he h => by
    have h1 : m.sig (m.alp d) = m.sig (m.alp e) := h
    have h2 := (T.permOn_sig' hm').2 _ (T.closed.alp_mem hd) _ (T.closed.alp_mem he) h1
    rw [← T.alp_alp' hm' hd, h2, T.alp_alp' hm' he]⟩

theorem Transport.filter_length (T : Transport f m m') (p : D → Bool) (p' : D' → Bool)
    (hp : ∀ d ∈ m.dom, p' (f d) = p d) :
    (m'.dom.filter p').length = (m.dom.filter p).length := by
  rw [← (T.dom_perm.filter p').length_eq, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr (fun d hd => hp d hd)

theorem Transport.orbCount_eq (T : Transport f m m') {g : D → D} {g' : D' → D'}
    (hg : PermOn m g) (hg' : PermOn m' g') (hgg : ∀ d ∈ m.dom, f (g d) = g' (f d)) :
    m.orbCount g = m'.orbCount g' := by
  have hkey : ∀ x ∈ m.dom, ∀ y ∈ m.dom, (∃ k, g^[k] x = y) ↔
      m'.orbKey g' (f x) = m'.orbKey g' (f y) := by
    intro x hx y hy
    rw [orbKey_eq_iff T.nodup' hg' (T.mem' hx) (T.mem' hy)]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, (Transport.iterate (f := f) (fun d hd => hg.1 d hd) hgg hx k).symm⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, T.injOn (hg.iterate_mem hx k) hy ?_⟩
      rw [Transport.iterate (f := f) (fun d hd => hg.1 d hd) hgg hx k, hk]
  rw [orbCount_eq_ncard_key T.closed.nodup hg (fun x => m'.orbKey g' (f x)) hkey]
  have hset : (fun x => m'.orbKey g' (f x)) '' {d | d ∈ m.dom} = m'.orbKey g' '' {d | d ∈ m'.dom} := by
    ext n
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, T.mem' hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := T.surj hy
      exact ⟨x, hx, rfl⟩
  rw [hset]
  exact (GM.orbCount_eq_key_ncard T.nodup' hg').symm

theorem Transport.key_iff (T : Transport f m m') (hm' : m'.IsMullin) {x y : D} (hx : x ∈ m.dom)
    (hy : y ∈ m.dom) :
    m.orbKey m.sig x = m.orbKey m.sig y ↔ m'.orbKey m'.sig (f x) = m'.orbKey m'.sig (f y) := by
  have hp := T.permOn_sig' hm'
  rw [orbKey_eq_iff T.closed.nodup hp hx hy, orbKey_eq_iff T.nodup' hm'.permOn_sig (T.mem' hx)
    (T.mem' hy)]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, (Transport.iterate (f := f) (fun d hd => hp.1 d hd) (fun d hd => T.sig d hd) hx k).symm⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, T.injOn (hp.iterate_mem hx k) hy ?_⟩
    rw [Transport.iterate (f := f) (fun d hd => hp.1 d hd) (fun d hd => T.sig d hd) hx k, hk]

theorem nodup_map_iff_of {α β γ : Type} (T : List α) (f : α → β) (g : α → γ)
    (hfg : ∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ g x = g y) : (T.map f).Nodup ↔ (T.map g).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map, List.pairwise_map]
  exact List.Pairwise.iff_of_mem (fun hx hy => not_congr (hfg _ hx _ hy))

/-- **Mullin data are transported backwards along an unmarked isomorphism** onto a datum with closed
dart list (the marks `v̄ ≤ |ba|`, `ē = ∅` are supplied). -/
theorem Transport.isMullin (T : Transport f m m') (hm' : m'.IsMullin)
    (hv : m.vidx ≤ m.baSeg.length) (he : m.ebar = none) : m.IsMullin := by
  have hm'' := hm'
  obtain ⟨-, -, n3, n4, n5, n6, -, -, n9, n10, n11, -, n13, -⟩ := hm'
  have hpsig := T.permOn_sig' hm''
  have hpphi := T.permOn_phi' hm''
  have hEq1 : m.orbCount m.sig = m'.orbCount m'.sig :=
    T.orbCount_eq hpsig hm''.permOn_sig (fun d hd => T.sig d hd)
  have hEq2 : m.orbCount m.phi = m'.orbCount m'.phi :=
    T.orbCount_eq hpphi hm''.permOn_phi (fun d hd => T.phi hd)
  have hF1 : (m'.dom.filter fun d => m'.alp d ≠ d).length = (m.dom.filter fun d => m.alp d ≠ d).length :=
    T.filter_length _ _ (fun d hd => by
      simp only [decide_eq_decide, ne_eq]
      rw [← T.alp d hd, T.inj (T.closed.alp_mem hd) hd])
  have hF2 : (m'.dom.filter fun d => m'.tree d).length = (m.dom.filter fun d => m.tree d).length :=
    T.filter_length _ _ (fun d hd => T.tree d hd)
  refine ⟨T.closed.nodup, fun d hd => ⟨T.closed.alp_mem hd, T.closed.sig_mem hd,
    T.closed.sigInv_mem hd, T.alp_alp' hm'' hd, T.sig_sigInv' hm'' hd, T.sigInv_sig' hm'' hd⟩,
    ?_, ?_, ?_, ?_, T.c1_mem, T.c2_mem, ?_, ?_, ?_, hv, ?_, Or.inl he⟩
  · rw [hEq1, hEq2, ← hF1]; exact n3
  · intro d hd ht
    have h1 := n4 (f d) (T.mem' hd) (by rw [T.tree d hd]; exact ht)
    refine ⟨?_, ?_⟩
    · rw [← T.tree (m.alp d) (T.closed.alp_mem hd)]
      rw [T.alp d hd]; exact h1.1
    · intro e
      apply h1.2
      rw [← T.alp d hd, e]
  · rw [hEq1, ← hF2]; exact n5
  · intro d hd
    obtain ⟨x, hx, hxd⟩ := (T.treeReach_rel.2 (f d)).1 (n6 (f d) (T.mem' hd))
    rw [← (T.inj (T.treeReach_rel.1 x hx) hd).1 hxd]
    exact hx
  · have h := n9
    rw [← T.c1, ← T.c2] at h
    have hmap := T.map_orbit (g := m.phi) (g' := m'.phi) (fun d hd => T.closed.phi_mem hd)
      (fun d hd => T.phi hd) T.c1_mem
    rw [← hmap] at h
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
    have hxd : x ∈ m.dom := iterList_mem_dom (fun d hd => T.closed.phi_mem hd) T.c1_mem _ hx
    rw [(T.inj hxd T.c2_mem).1 hxe] at hx
    exact hx
  · intro d hd
    have : f d ∈ m'.baSeg := by rw [T.baSeg]; exact List.mem_map_of_mem hd
    rw [← T.tree d (T.baSeg_mem_dom hd)]
    exact n10 _ this
  · have hba := T.baSeg
    have hbd : ∀ y ∈ m.baSeg, y ∈ m.dom := fun _ hy => T.baSeg_mem_dom hy
    cases hl : m.baSeg.getLast? with
    | none =>
      have hl' : m'.baSeg.getLast? = none := by rw [hba, List.getLast?_map, hl]; rfl
      rw [hl'] at n11
      simp only [hl, List.append_nil]
      rw [hba, List.map_map] at n11
      exact (nodup_map_iff_of m.baSeg _ _ (fun x hx y hy => (T.key_iff hm'' (hbd x hx) (hbd y hy)))).2
        (by simpa [Function.comp_def] using n11)
    | some d =>
      have hl' : m'.baSeg.getLast? = some (f d) := by rw [hba, List.getLast?_map, hl]; rfl
      rw [hl'] at n11
      simp only [hl]
      have hdd : d ∈ m.dom := hbd d (List.mem_of_getLast? hl)
      have hsub : ∀ x ∈ m.baSeg ++ [m.alp d], x ∈ m.dom := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hbd x hx
        · rw [List.mem_singleton] at hx; subst hx; exact T.closed.alp_mem hdd
      have e1 : (m.baSeg.map (m.orbKey m.sig) ++ [m.orbKey m.sig (m.alp d)]) =
          (m.baSeg ++ [m.alp d]).map (m.orbKey m.sig) := by simp
      have e2 : (m'.baSeg.map (m'.orbKey m'.sig) ++ [m'.orbKey m'.sig (m'.alp (f d))]) =
          (m.baSeg ++ [m.alp d]).map (fun x => m'.orbKey m'.sig (f x)) := by
        rw [hba, ← T.alp d hdd]; simp [List.map_map, Function.comp_def]
      simp only at n11
      rw [e2] at n11
      rw [e1]
      exact (nodup_map_iff_of _ _ _ (fun x hx y hy => T.key_iff hm'' (hsub x hx) (hsub y hy))).2 n11
  · intro d hd hh
    have h1 : m'.alp (f d) = f d := by rw [← T.alp d hd, hh]
    have h2 := n13 (f d) (T.mem' hd) h1
    rw [T.restSeg] at h2
    obtain ⟨e, he', hef⟩ := List.mem_map.1 h2
    rw [(T.inj (T.restSeg_mem_dom he') hd).1 hef] at he'
    exact he'

end Gen

section GlueIso

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {mL : MData D} {mR : MData D'}

open GM DirectedUST.Mullin.Lens

/-- an unmarked isomorphism from a closed datum with the laws to a Mullin datum is a transport -/
theorem transport_of_unmarkedIso {m : MData D} {m' : MData D'} {f : D → D'} (hc : Closed m)
    (hl : ∀ d ∈ m.dom, m.sig (m.sigInv d) = d) (hm' : m'.IsMullin)
    (hf : MData.IsUnmarkedIso f m m') (h1 : m.c1 ∈ m.dom) (h2 : m.c2 ∈ m.dom) :
    Transport f m m' where
  closed := hc
  nodup' := hm'.nodup
  bij := hf.1
  alp d hd := (hf.2.1 d hd).1
  sig d hd := (hf.2.1 d hd).2.1
  sigInv d hd := by
    have h1 : f d = m'.sig (f (m.sigInv d)) := by
      have := (hf.2.1 (m.sigInv d) (hc.sigInv_mem hd)).2.1
      rw [hl d hd] at this; exact this
    have hm1 : f (m.sigInv d) ∈ m'.dom := hf.1.mapsTo (hc.sigInv_mem hd)
    rw [h1, hm'.sigInv_sig hm1]
  tree d hd := (hf.2.1 d hd).2.2
  c1_mem := h1
  c2_mem := h2
  c1 := hf.2.2.1
  c2 := hf.2.2.2

/-- the left cut map of the glue (`injCutL`) -/
abbrev glueCutL (mL : MData D) (mR : MData D') : MData (D ⊕ D') :=
  restrict (glue mL mR) (glueSL mL mR) (glue mL mR).tree (bd (glue mL mR) 0)
    (sigOn (glue mL mR) (glueSL mL mR)
      ((glue mL mR).alp (bd (glue mL mR) ((glue mL mR).baSeg.length - 1))))
    (glue mL mR).baSeg.length

theorem glueSL_sub (G : GlueGood mL mR) : glueSL mL mR ⊆ (glue mL mR).dom := fun z hz => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  exact mem_glue_dom.2 (Or.inl ⟨x, hx, rfl⟩)

theorem glueSL_alp (G : GlueGood mL mR) :
    ∀ x ∈ glueSL mL mR, (glue mL mR).alp x ∈ glueSL mL mR := fun z hz => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  exact inl_mem_glueSL (G.hL.alp_mem hx)

theorem glue_left_transport (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) :
    Transport (unl mL mR) (glueCutL mL mR) mL := by
  have hS := glueSL_sub G
  have hα := glueSL_alp G
  have hbl := glue_baSeg G
  have h0 : 0 < mL.baSeg.length := List.length_pos_iff.2 (gg_ba_ne G)
  have hc := restrict_closed (glue mL mR) hg hS (glueSL_nodup G) hα (glue mL mR).tree
    (bd (glue mL mR) 0)
    (sigOn (glue mL mR) (glueSL mL mR)
        ((glue mL mR).alp (bd (glue mL mR) ((glue mL mR).baSeg.length - 1))))
    (glue mL mR).baSeg.length
  have hlaw := restrict_rotLaws (glue mL mR) hg hS hα (glue mL mR).tree
    (bd (glue mL mR) 0)
    (sigOn (glue mL mR) (glueSL mL mR)
        ((glue mL mR).alp (bd (glue mL mR) ((glue mL mR).baSeg.length - 1))))
    (glue mL mR).baSeg.length
  have hc1 : (bd (glue mL mR) 0) ∈ glueSL mL mR := inl_mem_glueSL G.hL.c1_mem
  have hb : (glue mL mR).alp (bd (glue mL mR) ((glue mL mR).baSeg.length - 1)) ∈ glueSL mL mR := by
    rw [hbl, List.length_map]
    have hbd : bd (glue mL mR) (mL.baSeg.length - 1) = Sum.inl mL.baSeg[mL.baSeg.length - 1] :=
      glue_phi_iter_ba G (by omega)
    rw [hbd]
    exact inl_mem_glueSL (G.hL.alp_mem (G.hL.baSeg_subset_dom (List.getElem_mem (by omega))))
  have hc2 := sigOn_mem (glue mL mR) hg hS hb
  exact transport_of_unmarkedIso hc (fun d hd => (hlaw d hd).2.2.2.2.1) G.hL (glue_iso_left G)
    hc1 hc2

/-- the left restriction of the glue is a Mullin datum (it is isomorphic to `mL`) -/
theorem glue_left_isMullin (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) :
    (glueCutL mL mR).IsMullin := by
  have hT := glue_left_transport G hg
  have hbl := glue_baSeg G
  refine hT.isMullin G.hL ?_ rfl
  have hlen := hT.length_baSeg
  show (glue mL mR).baSeg.length ≤ _
  rw [← hlen, hbl, List.length_map]

theorem sameVtx_of_sigOn {m : MData D} {S : List D} (hp : PermOn m m.sig) {z y : D}
    (hz : z ∈ m.dom) (hzS : z ∈ S) (h : sigOn m S z = y) : SameVtx m z y := by
  obtain ⟨k, hk, -, -⟩ := sigOn_spec hp hz (meets_of_mem hp hz hzS)
  exact (sameVtx_iff hp hz).2 ⟨k + 1, hk.symm.trans h⟩

theorem glueCutL_baSeg (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) :
    (glueCutL mL mR).baSeg = (glue mL mR).baSeg := by
  have hT := glue_left_transport G hg
  have hba := hT.baSeg
  have hbl := glue_baSeg G
  rw [hbl]
  have hsub : ∀ z ∈ (glueCutL mL mR).baSeg, z ∈ glueSL mL mR := fun z hz => hT.baSeg_mem_dom hz
  have : (glueCutL mL mR).baSeg = ((glueCutL mL mR).baSeg.map (unl mL mR)).map Sum.inl := by
    rw [List.map_map]
    conv_lhs => rw [← List.map_id (glueCutL mL mR).baSeg]
    apply List.map_congr_left
    intro z hz
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 (hsub z hz)
    rfl
  rw [this, ← hba]

theorem glue_P_orient (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) :
    ∀ x ∈ glueP mL mR, x ∈ (glue mL mR).orient := by
  have hM := glue_left_isMullin G hg
  have hb : (glueCutL mL mR).baSeg = (glue mL mR).baSeg := glueCutL_baSeg G hg
  have hext : ∀ C : List (D ⊕ D'), (∀ x ∈ C, x ∈ glueSL mL mR) →
      FReach hg C {fc hg (glue mL mR).c1} (fc hg (bd (glue mL mR) 0)) := by
    intro C _
    have hbl := glue_baSeg G
    have h0 : 0 < (glue mL mR).baSeg.length := by
      rw [hbl, List.length_map]; exact List.length_pos_iff.2 (gg_ba_ne G)
    exact hext_left hg (bd_mem_baSeg hg h0) C
  have key := restrict_orient_left hg hM rfl (glueSL_sub G) hb hext
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  have hpd := G.mem_domP hp
  have hSL : (Sum.inl p : D ⊕ D') ∈ glueSL mL mR := inl_mem_glueSL hpd
  rw [← key _ hSL]
  have := orient_iso_invariant hM G.hL (glue_iso_left G) (Sum.inl p) hSL
  rw [this]
  exact G.gL.1.1.1 p hp

theorem sig_alp_ql' (G : GlueGood mL mR) {ql : D'} (hql : mR.baSeg.getLast? = some ql) :
    mR.sig (mR.alp ql) = mR.c2 := by
  have hk := baSeg_sig_alp_last G.hR (k := mR.baSeg.length - 1) (by have := lenQ_pos G; omega)
  rw [last_getElem hql (lenQ_pos G)] at hk
  exact hk

/-- **`Pg` is a directed path of the glue from `x¹` to `x²`.** -/
theorem glue_isPath12 (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) :
    IsPath12 (glue mL mR) (glueP mL mR) := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have hp := hg.permOn_sig
  refine ⟨⟨glue_P_orient G hg, ?_⟩, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i + 1 < (ccwArc mL).length := by simpa using hi
    have hid : (ccwArc mL)[i] ∈ mL.dom := G.mem_domP (List.getElem_mem (by omega))
    have hz : (Sum.inl (mL.alp (ccwArc mL)[i]) : D ⊕ D') ∈ (glue mL mR).dom :=
      mem_glue_dom.2 (Or.inl ⟨_, G.hL.alp_mem hid, rfl⟩)
    have hzS : (Sum.inl (mL.alp (ccwArc mL)[i]) : D ⊕ D') ∈ glueSR mL mR :=
      (inl_mem_glueSR G (G.hL.alp_mem hid)).2 (Or.inr (by
        rw [G.hL.alp_alp hid]; exact List.getElem_mem _))
    have := sameVtx_of_sigOn hp hz hzS (sigOn_SR_arc G hpl (k := i) hi')
    have e1 : (glueP mL mR)[i] = Sum.inl (ccwArc mL)[i] := List.getElem_map _
    have e2 : (glueP mL mR)[i + 1] = Sum.inl (ccwArc mL)[i + 1] := List.getElem_map _
    rw [e1, e2]
    exact this
  · intro x hx
    have hx' : x = Sum.inl p0 := by
      have : (glueP mL mR).head? = some (Sum.inl p0) := by
        simp only [glueP, List.head?_map, hp0]; rfl
      rw [this] at hx
      exact (Option.some.inj hx).symm
    subst hx'
    have h1 : (Sum.inl p0 : D ⊕ D') ∈ (glue mL mR).dom :=
      mem_glue_dom.2 (Or.inl ⟨_, G.mem_domP (List.mem_of_mem_head? hp0), rfl⟩)
    have h2 := sameVtx_of_sigOn hp h1 (inl_mem_glueSL (G.mem_domP (List.mem_of_mem_head? hp0)))
      (sigOn_SL_x1 G hp0 hq0)
    have h3 : (glue mL mR).c1 = Sum.inl (mL.sig p0) := by
      show Sum.inl mL.c1 = _
      rw [c1_eq_p0_sig G hp0]
    rw [h3]
    exact sameVtx_symm' hg h1 (mem_glue_dom.2 (Or.inl ⟨_, G.hL.sig_mem
      (G.mem_domP (List.mem_of_mem_head? hp0)), rfl⟩)) h2
  · intro y hy
    have hy' : y = Sum.inl pl := by
      have : (glueP mL mR).getLast? = some (Sum.inl pl) := by
        simp only [glueP, List.getLast?_map, hpl]; rfl
      rw [this] at hy
      exact (Option.some.inj hy).symm
    subst hy'
    have hpld : pl ∈ mL.dom := G.mem_domP (List.mem_of_getLast? hpl)
    have h1 : (glue mL mR).alp (Sum.inl pl) = Sum.inl (mL.alp pl) := rfl
    rw [h1]
    have hz : (Sum.inl (mL.alp pl) : D ⊕ D') ∈ (glue mL mR).dom :=
      mem_glue_dom.2 (Or.inl ⟨_, G.hL.alp_mem hpld, rfl⟩)
    have hzS : (Sum.inl (mL.alp pl) : D ⊕ D') ∈ glueSR mL mR :=
      (inl_mem_glueSR G (G.hL.alp_mem hpld)).2 (Or.inr (by
        rw [G.hL.alp_alp hpld]; exact List.mem_of_getLast? hpl))
    refine sameVtx_of_sigOn hp hz hzS ?_
    rw [sigOn_SR_end G hpl hql, c2g_eq_emb G, sig_alp_ql' G hql]
  · intro h
    exact absurd h (by simp [glueP]; exact List.ne_nil_of_length_pos (lenP_pos G))

/-- the right cut map of the glue (`injCutR`) for a tree indicator `trR` -/
abbrev glueCutR (mL : MData D) (mR : MData D') (trR : D ⊕ D' → Bool) : MData (D ⊕ D') :=
  restrict (glue mL mR) (glueSR mL mR) trR (qd (glue mL mR) (glueP mL mR) 0)
    (sigOn (glue mL mR) (glueSR mL mR) ((glue mL mR).alp
      (qd (glue mL mR) (glueP mL mR) ((glueP mL mR).length - 1)))) (glueP mL mR).length

theorem glueSR_sub (G : GlueGood mL mR) : glueSR mL mR ⊆ (glue mL mR).dom := fun z hz => by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
  exact embR_mem_dom G hu

theorem glueSR_alp (G : GlueGood mL mR) :
    ∀ x ∈ glueSR mL mR, (glue mL mR).alp x ∈ glueSR mL mR := fun z hz => by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
  rw [glue_alp_embR G hu]
  exact embR_mem_glueSR (G.hR.alp_mem hu)

theorem glue_right_transport (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin)
    {trR : D ⊕ D' → Bool}
    (htr : ∀ d ∈ glueSR mL mR, trR d = true ↔
      ((glue mL mR).tree d = true ∨ d ∈ glueP mL mR ∨ (glue mL mR).alp d ∈ glueP mL mR)) :
    Transport (unemb mL mR) (glueCutR mL mR trR) mR := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have hS := glueSR_sub G
  have hα := glueSR_alp G
  have h0 := lenP_pos G
  have hQ0 := lenQ_pos G
  have hc := restrict_closed (glue mL mR) hg hS (glueSR_nodup G) hα trR
    (qd (glue mL mR) (glueP mL mR) 0)
    (sigOn (glue mL mR) (glueSR mL mR) ((glue mL mR).alp
      (qd (glue mL mR) (glueP mL mR) ((glueP mL mR).length - 1)))) (glueP mL mR).length
  have hlaw := restrict_rotLaws (glue mL mR) hg hS hα trR
    (qd (glue mL mR) (glueP mL mR) 0)
    (sigOn (glue mL mR) (glueSR mL mR) ((glue mL mR).alp
      (qd (glue mL mR) (glueP mL mR) ((glueP mL mR).length - 1)))) (glueP mL mR).length
  have hlenP : 0 < (glueP mL mR).length := by simpa using h0
  have hc1 : qd (glue mL mR) (glueP mL mR) 0 ∈ glueSR mL mR := by
    rw [qd_glue_cut G (by simpa using hlenP)]
    exact (inl_mem_glueSR G (G.mem_domP (List.getElem_mem _))).2 (Or.inl (List.getElem_mem _))
  have hb : (glue mL mR).alp (qd (glue mL mR) (glueP mL mR) ((glueP mL mR).length - 1)) ∈
      glueSR mL mR := by
    have hl : (glueP mL mR).length - 1 < (ccwArc mL).length := by simp; omega
    rw [qd_glue_cut G hl]
    have hpd := G.mem_domP (List.getElem_mem hl)
    show Sum.inl (mL.alp _) ∈ _
    refine (inl_mem_glueSR G (G.hL.alp_mem hpd)).2 (Or.inr ?_)
    rw [G.hL.alp_alp hpd]
    exact List.getElem_mem _
  have hc2 := sigOn_mem (glue mL mR) hg hS hb
  exact transport_of_unmarkedIso hc (fun d hd => (hlaw d hd).2.2.2.2.1) G.hR
    (glue_iso_right G htr) hc1 hc2

theorem glue_right_isMullin (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin)
    {trR : D ⊕ D' → Bool}
    (htr : ∀ d ∈ glueSR mL mR, trR d = true ↔
      ((glue mL mR).tree d = true ∨ d ∈ glueP mL mR ∨ (glue mL mR).alp d ∈ glueP mL mR)) :
    (glueCutR mL mR trR).IsMullin := by
  have hT := glue_right_transport G hg htr
  refine hT.isMullin G.hR ?_ rfl
  have hlen := hT.length_baSeg
  show (glueP mL mR).length ≤ _
  rw [← hlen]
  simp [glueP, G.hlen]

end GlueIso

end DirectedUST.Mullin
