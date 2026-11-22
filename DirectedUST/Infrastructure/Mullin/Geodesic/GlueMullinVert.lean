module

public import DirectedUST.Infrastructure.Mullin.Geodesic.GlueMullinArcs
public import DirectedUST.Infrastructure.Mullin.Geodesic.EulerAdd

/-!
# The glue is an intrinsic Mullin map, part 2: vertices and edges (packet LG10)

The vertex key `vkap` of the glued dart type (the `σ`-orbit of `m^L`, resp. of `m^R` off the
vertices of `P`, encoded in the parity), its invariance under the glued rotation (`vkap_glueSig`),
the resulting lower bound `V(m^L) + V(m^R) ≤ V(glue) + s + 1` (`glue_V_ge`), the
vertex-simplicity of `ba (glue)` (conjunct 10, `glue_conj10_some`), and the count of the darts moved
by `α̂` (`glue_nfc`).
-/

@[expose] public section

namespace DirectedUST.Mullin.GM

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

section Vert

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem key_eq_of_sameVtx (h : m.IsMullin) {x y : D} (hx : x ∈ m.dom) (hy : y ∈ m.dom)
    (e : SameVtx m x y) : m.orbKey m.sig x = m.orbKey m.sig y :=
  (orbKey_eq_iff h.nodup h.permOn_sig hx hy).2 ((sameVtx_iff h.permOn_sig hx).1 e)

theorem sameVtx_of_key_eq (h : m.IsMullin) {x y : D} (hx : x ∈ m.dom) (hy : y ∈ m.dom)
    (e : m.orbKey m.sig x = m.orbKey m.sig y) : SameVtx m x y :=
  (sameVtx_iff h.permOn_sig hx).2 ((orbKey_eq_iff h.nodup h.permOn_sig hx hy).1 e)

theorem key_sig (h : m.IsMullin) {x : D} (hx : x ∈ m.dom) :
    m.orbKey m.sig (m.sig x) = m.orbKey m.sig x :=
  ((orbKey_eq_iff h.nodup h.permOn_sig hx (h.sig_mem hx)).2 ⟨1, rfl⟩).symm

open scoped Classical in
/-- the vertex key of an `R`-vertex: the `L`-key of the vertex of `P` it contains, if any (even
numbers), and its own key (odd numbers) otherwise -/
noncomputable def vkF (mL : MData D) (mR : MData D') (k : ℕ) : ℕ :=
  if h : ∃ j, j ≤ mR.baSeg.length ∧ k = mR.orbKey mR.sig (mR.baSeg.getD j mR.c2) then
    2 * mL.orbKey mL.sig ((ccwArc mL).getD (Classical.choose h) mL.c2)
  else 2 * k + 1

/-- the vertex key on the glued dart type -/
noncomputable def vkap (mL : MData D) (mR : MData D') : D ⊕ D' → ℕ
  | .inl x => 2 * mL.orbKey mL.sig x
  | .inr d => vkF mL mR (mR.orbKey mR.sig d)

theorem vkF_vd (G : GlueGood mL mR) {j : ℕ} (hj : j ≤ mR.baSeg.length) :
    vkF mL mR (mR.orbKey mR.sig (mR.baSeg.getD j mR.c2)) =
      2 * mL.orbKey mL.sig ((ccwArc mL).getD j mL.c2) := by
  classical
  unfold vkF
  have h : ∃ j', j' ≤ mR.baSeg.length ∧
      mR.orbKey mR.sig (mR.baSeg.getD j mR.c2) = mR.orbKey mR.sig (mR.baSeg.getD j' mR.c2) :=
    ⟨j, hj, rfl⟩
  simp only [h, dite_true]
  have hj' := Classical.choose_spec h
  have hs := sameVtx_of_key_eq G.hR (vd_mem_dom G.hR G.gR hj) (vd_mem_dom G.hR G.gR hj'.1) hj'.2
  have := vd_inj G.hR G.gR hj hj'.1 hs
  rw [← this]

end Vert


section Vert2

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem vkap_emb (G : GlueGood mL mR) {w : D'} (hw : w ∈ mR.dom) :
    vkap mL mR (embR mL mR w) = vkF mL mR (mR.orbKey mR.sig w) := by
  rcases h : embR mL mR w with w' | w''
  · obtain ⟨i, hi⟩ := embR_eq_inl h
    rcases hi with ⟨hQ, hP⟩ | ⟨hQ, p, hP, hw'⟩
    · have hilt := (List.getElem?_eq_some_iff.1 hQ).1
      have hl2 := (List.getElem?_eq_some_iff.1 hP).1
      have e1 : mR.baSeg.getD i mR.c2 = w := by
        rw [getD_eq_getElem hilt]; exact Option.some.inj (by rw [← List.getElem?_eq_getElem hilt, hQ])
      have e2 : (ccwArc mL).getD i mL.c2 = w' := by
        rw [getD_eq_getElem hl2]; exact Option.some.inj (by rw [← List.getElem?_eq_getElem hl2, hP])
      show 2 * mL.orbKey mL.sig w' = _
      rw [← e1, vkF_vd G hilt.le, e2]
    · have hilt := (List.getElem?_eq_some_iff.1 hQ).1
      have hl2 := (List.getElem?_eq_some_iff.1 hP).1
      have e1 : mR.baSeg[i] = mR.alp w := Option.some.inj (by rw [← List.getElem?_eq_getElem hilt, hQ])
      have e2 : (ccwArc mL)[i] = p := Option.some.inj (by rw [← List.getElem?_eq_getElem hl2, hP])
      have v1 := vd_succ G.gR hilt
      have v2 := vd_succ G.gL hl2
      rw [e1, G.hR.alp_alp hw] at v1
      rw [e2] at v2
      have hpd : p ∈ mL.dom := G.mem_domP (List.mem_of_getElem? hP)
      have k1 := key_eq_of_sameVtx G.hR hw (vd_mem_dom G.hR G.gR (by omega : i + 1 ≤ mR.baSeg.length)) v1
      have k2 := key_eq_of_sameVtx G.hL (G.hL.alp_mem hpd)
        (vd_mem_dom G.hL G.gL (by omega : i + 1 ≤ (ccwArc mL).length)) v2
      show 2 * mL.orbKey mL.sig w' = _
      rw [k1, vkF_vd G (by omega : i + 1 ≤ mR.baSeg.length), hw', k2]
  · have := embR_eq_inr_left h
    subst this
    rfl

end Vert2


section Vert3

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem vkap_glueSig (G : GlueGood mL mR) {z : D ⊕ D'} (hz : z ∈ (glue mL mR).dom) :
    vkap mL mR (glueSig mL mR z) = vkap mL mR z := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have E : Ends mL mR p0 pl q0 ql := ⟨hp0, hpl, hq0, hql⟩
  rcases glueSig_char G E hz with ⟨y, hy, he, hs⟩ | ⟨u, hu, he, hs⟩
  · rw [he]
    have hk : vkap mL mR (Sum.inl (mL.sig y)) = 2 * mL.orbKey mL.sig y := by
      show 2 * mL.orbKey mL.sig (mL.sig y) = _
      rw [key_sig G.hL hy]
    rw [hk]
    rcases hs with ⟨ez, -, -⟩ | ⟨ez, -, -⟩ | ⟨ez, -, -⟩ | ⟨d, hd, he', ez, hsd, hy0⟩
    · rw [ez]; rfl
    · rw [ez]; rfl
    · rw [ez]; rfl
    · subst ez
      rw [hy0]
      symm
      have hq0c : q0 = mR.c1 := baSeg_head G.hR hq0
      have hq0d : q0 ∈ mR.dom := G.mem_domQ (List.mem_of_mem_head? hq0)
      have hk1 : mR.orbKey mR.sig d = mR.orbKey mR.sig q0 := by
        rw [← hsd, key_sig G.hR hd]
      have hvd0 : mR.baSeg.getD 0 mR.c2 = q0 := by
        have hpos : 0 < mR.baSeg.length := G.hlen ▸ G.hpos
        rw [getD_eq_getElem hpos]
        have : mR.baSeg.head? = some mR.baSeg[0] := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
        rw [hq0] at this; exact (Option.some.inj this).symm
      have hvp0 : (ccwArc mL).getD 0 mL.c2 = p0 := by
        have hpos : 0 < (ccwArc mL).length := G.hpos
        rw [getD_eq_getElem hpos]
        have : (ccwArc mL).head? = some (ccwArc mL)[0] := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
        rw [hp0] at this; exact (Option.some.inj this).symm
      show vkF mL mR (mR.orbKey mR.sig d) = _
      rw [hk1, ← hvd0, vkF_vd G (Nat.zero_le _), hvp0]
  · rw [he]
    have hsu : mR.sig u ∈ mR.dom := G.hR.sig_mem hu
    rw [vkap_emb G hsu, key_sig G.hR hu]
    rcases hs with ⟨i, p, ez, hP, hQ, hc⟩ | ⟨ez, hu', hne⟩ | ⟨ez, he', hne⟩
    · subst ez
      symm
      have hilt := (List.getElem?_eq_some_iff.1 hQ).1
      have hl2 := (List.getElem?_eq_some_iff.1 hP).1
      have e1 : mR.baSeg.getD i mR.c2 = u := by
        rw [getD_eq_getElem hilt]; exact Option.some.inj (by rw [← List.getElem?_eq_getElem hilt, hQ])
      have e2 : (ccwArc mL).getD i mL.c2 = p := by
        rw [getD_eq_getElem hl2]; exact Option.some.inj (by rw [← List.getElem?_eq_getElem hl2, hP])
      show 2 * mL.orbKey mL.sig p = _
      rw [← e1, vkF_vd G hilt.le, e2]
    · subst ez
      symm
      have hplc : pl = mL.alp mL.c2 := by
        have := ccw_last G.hL
        rw [hpl] at this; exact Option.some.inj this
      have hpos : 0 < mR.baSeg.length := G.hlen ▸ G.hpos
      have hQ : mR.baSeg[mR.baSeg.length - 1]? = some ql := by
        rw [← List.getLast?_eq_getElem?]; exact hql
      have hQ' : mR.baSeg[mR.baSeg.length - 1] = ql :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), hQ])
      have v1 := vd_succ G.gR (k := mR.baSeg.length - 1) (by omega)
      rw [hQ', show mR.baSeg.length - 1 + 1 = mR.baSeg.length by omega] at v1
      have hqld : ql ∈ mR.dom := G.mem_domQ (List.mem_of_getLast? hql)
      have k1 := key_eq_of_sameVtx G.hR (G.hR.alp_mem hqld) (vd_mem_dom G.hR G.gR le_rfl) v1
      rw [hu', k1, vkF_vd G le_rfl]
      have hc2d : mL.c2 ∈ mL.dom := G.hL.c2_mem
      have hvl : (ccwArc mL).getD mR.baSeg.length mL.c2 = mL.c2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [G.hlen])]; rfl
      rw [hvl]
      show 2 * mL.orbKey mL.sig (mL.sigInv (mL.alp pl)) = 2 * mL.orbKey mL.sig mL.c2
      have hed : mL.sigInv (mL.alp pl) ∈ mL.dom := G.hL.sigInv_mem (G.hL.alp_mem
        (G.mem_domP (List.mem_of_getLast? hpl)))
      have := key_sig G.hL hed
      rw [G.hL.sig_sigInv (G.hL.alp_mem (G.mem_domP (List.mem_of_getLast? hpl)))] at this
      rw [← this, hplc, G.hL.alp_alp hc2d]
    · subst ez
      rfl

end Vert3


section Cnt

theorem orbCount_eq_key_ncard {m : MData D} {f : D → D} (hnd : m.dom.Nodup) (hf : PermOn m f) :
    m.orbCount f = ((m.orbKey f) '' {d | d ∈ m.dom}).ncard :=
  orbCount_eq_ncard_key hnd hf _ (fun x hx y hy => (orbKey_eq_iff hnd hf hx hy).symm)

theorem orbCount_ge_ncard {m : MData D} {f : D → D} (hnd : m.dom.Nodup) (hf : PermOn m f)
    (κ : D → ℕ) (hκ : ∀ x ∈ m.dom, κ (f x) = κ x) :
    (κ '' {d | d ∈ m.dom}).ncard ≤ m.orbCount f := by
  classical
  rw [orbCount_eq_key_ncard hnd hf]
  have hinv : ∀ x ∈ m.dom, ∀ k, κ (f^[k] x) = κ x := by
    intro x hx k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', hκ _ (hf.iterate_mem hx k), ih]
  let g : ℕ → ℕ := fun k => if h : ∃ x ∈ m.dom, m.orbKey f x = k then κ (Classical.choose h) else 0
  have hg : ∀ x ∈ m.dom, κ x = g (m.orbKey f x) := by
    intro x hx
    have h : ∃ x' ∈ m.dom, m.orbKey f x' = m.orbKey f x := ⟨x, hx, rfl⟩
    simp only [g, h, dite_true]
    obtain ⟨hx', he⟩ := Classical.choose_spec h
    obtain ⟨k, hk⟩ := (orbKey_eq_iff hnd hf hx' hx).1 he
    exact (congrArg κ hk.symm).trans (hinv _ hx' k)
  have hsub : κ '' {d | d ∈ m.dom} ⊆ g '' ((m.orbKey f) '' {d | d ∈ m.dom}) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨m.orbKey f x, ⟨x, hx, rfl⟩, (hg x hx).symm⟩
  have hfin : ((m.orbKey f) '' {d | d ∈ m.dom}).Finite := (List.finite_toSet m.dom).image _
  exact (Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)

end Cnt


section VCount

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem glue_V_ge (G : GlueGood mL mR) :
    mL.orbCount mL.sig + mR.orbCount mR.sig ≤
      (glue mL mR).orbCount (glue mL mR).sig + (mR.baSeg.length + 1) := by
  classical
  set s := mR.baSeg.length with hs
  set KL : Set ℕ := (mL.orbKey mL.sig) '' {d | d ∈ mL.dom} with hKL
  set KR : Set ℕ := (mR.orbKey mR.sig) '' {d | d ∈ mR.dom} with hKR
  have hVL : mL.orbCount mL.sig = KL.ncard := orbCount_eq_key_ncard G.hL.nodup G.hL.permOn_sig
  have hVR : mR.orbCount mR.sig = KR.ncard := orbCount_eq_key_ncard G.hR.nodup G.hR.permOn_sig
  have hfL : KL.Finite := (List.finite_toSet mL.dom).image _
  have hfR : KR.Finite := (List.finite_toSet mR.dom).image _
  let vk : ℕ → ℕ := fun j => mR.orbKey mR.sig (mR.baSeg.getD j mR.c2)
  set B : Set ℕ := vk '' {j | j ≤ s} with hB
  have hBinj : Set.InjOn vk {j | j ≤ s} := by
    intro a ha b hb hab
    exact vd_inj G.hR G.gR ha hb (sameVtx_of_key_eq G.hR (vd_mem_dom G.hR G.gR ha)
      (vd_mem_dom G.hR G.gR hb) hab)
  have hBcard : B.ncard = s + 1 := by
    rw [hB, Set.InjOn.ncard_image hBinj]
    have : {j : ℕ | j ≤ s} = ↑(Finset.range (s + 1)) := by ext; simp [Nat.lt_add_one_iff]
    rw [this, Set.ncard_coe_finset, Finset.card_range]
  have hBsub : B ⊆ KR := by
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨_, vd_mem_dom G.hR G.gR hj, rfl⟩
  have hBsub0 := hBsub
  have hBfin : B.Finite := hfR.subset hBsub0
  set A : Set ℕ := KR \ B with hA
  have hAB : B ∪ A = KR := Set.union_sdiff_cancel hBsub
  have hcardKR : KR.ncard = B.ncard + A.ncard := by
    rw [← Set.ncard_union_eq Set.disjoint_sdiff_right hBfin (hfR.subset Set.sdiff_subset), hAB]
  -- the image of `vkap`
  set S : Set ℕ := (fun k => 2 * k) '' KL ∪ (fun k => 2 * k + 1) '' A with hS
  have hSsub : S ⊆ vkap mL mR '' {d | d ∈ (glue mL mR).dom} := by
    rintro _ (⟨k, ⟨x, hx, rfl⟩, rfl⟩ | ⟨k, ⟨hkR, hkB⟩, rfl⟩)
    · exact ⟨Sum.inl x, mem_glue_dom.2 (Or.inl ⟨x, hx, rfl⟩), rfl⟩
    · obtain ⟨u, hu, rfl⟩ := hkR
      have hP : ∀ j, j ≤ s → mR.orbKey mR.sig u ≠ vk j := fun j hj e => hkB ⟨j, hj, e.symm⟩
      have hnb : u ∉ mR.baSeg := by
        intro hmem
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmem
        have hilt := (List.getElem?_eq_some_iff.1 hi).1
        have : mR.baSeg.getD i mR.c2 = u := by
          rw [getD_eq_getElem hilt]; exact Option.some.inj (by rw [← List.getElem?_eq_getElem hilt, hi])
        exact hP i hilt.le (by simp only [vk, this])
      have hnab : mR.alp u ∉ mR.baSeg := by
        intro hmem
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmem
        have hilt := (List.getElem?_eq_some_iff.1 hi).1
        have e1 : mR.baSeg[i] = mR.alp u :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hilt, hi])
        have v1 := vd_succ G.gR hilt
        rw [e1, G.hR.alp_alp hu] at v1
        exact hP (i + 1) (by omega) (key_eq_of_sameVtx G.hR hu
          (vd_mem_dom G.hR G.gR (by omega : i + 1 ≤ s)) v1)
      have he := embR_rest (mL := mL) hnb hnab
      refine ⟨Sum.inr u, mem_glue_dom.2 (Or.inr ⟨u, hu, he, rfl⟩), ?_⟩
      show vkF mL mR (mR.orbKey mR.sig u) = _
      unfold vkF
      have hn : ¬ ∃ j, j ≤ mR.baSeg.length ∧ mR.orbKey mR.sig u = mR.orbKey mR.sig (mR.baSeg.getD j mR.c2) :=
        fun ⟨j, hj, e⟩ => hP j hj e
      simp only [hn, dite_false]
  have hdisj : Disjoint ((fun k => 2 * k) '' KL) ((fun k => 2 * k + 1) '' A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, hb⟩
    simp only at hb
    omega
  have i1 : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by
    have : 2 * a = 2 * b := h
    omega
  have i2 : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by
    have : 2 * a + 1 = 2 * b + 1 := h
    omega
  have hScard : S.ncard = KL.ncard + A.ncard := by
    rw [hS, Set.ncard_union_eq hdisj (hfL.image _) ((hfR.subset Set.sdiff_subset).image _),
      Set.ncard_image_of_injective KL i1, Set.ncard_image_of_injective A i2]
  have hfinG : (vkap mL mR '' {d | d ∈ (glue mL mR).dom}).Finite :=
    (List.finite_toSet _).image _
  have hge := orbCount_ge_ncard (glue_nodup G) (glue_permOn_sig G) (vkap mL mR)
    (fun x hx => vkap_glueSig G hx)
  have h1 := Set.ncard_le_ncard hSsub hfinG
  have hBle : B.ncard ≤ KR.ncard := Set.ncard_le_ncard hBsub hfR
  rw [hVL, hVR]
  show _ ≤ (glue mL mR).orbCount (glueSig mL mR) + _
  have : (glue mL mR).orbCount (glue mL mR).sig = (glue mL mR).orbCount (glueSig mL mR) := rfl
  omega

end VCount


section Conj10

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem vkap_glue_iter (G : GlueGood mL mR) {z : D ⊕ D'} (hz : z ∈ (glue mL mR).dom) (k : ℕ) :
    vkap mL mR ((glue mL mR).sig^[k] z) = vkap mL mR z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hm := (glue_permOn_sig G).iterate_mem hz k
    rw [← ih]
    exact vkap_glueSig G hm

theorem glue_key_inl (G : GlueGood mL mR) {x y : D} (hx : x ∈ mL.dom) (hy : y ∈ mL.dom)
    (h : (glue mL mR).orbKey (glue mL mR).sig (Sum.inl x) =
      (glue mL mR).orbKey (glue mL mR).sig (Sum.inl y)) :
    mL.orbKey mL.sig x = mL.orbKey mL.sig y := by
  obtain ⟨k, hk⟩ := (orbKey_eq_iff (glue_nodup G) (glue_permOn_sig G)
    (mem_glue_dom.2 (Or.inl ⟨x, hx, rfl⟩)) (mem_glue_dom.2 (Or.inl ⟨y, hy, rfl⟩))).1 h
  have := vkap_glue_iter G (mem_glue_dom.2 (Or.inl ⟨x, hx, rfl⟩)) k
  rw [hk] at this
  have h2 : 2 * mL.orbKey mL.sig y = 2 * mL.orbKey mL.sig x := this
  omega

theorem glue_conj10_some (G : GlueGood mL mR) {bl : D} (hbl : mL.baSeg.getLast? = some bl) :
    ((glue mL mR).baSeg.map ((glue mL mR).orbKey (glue mL mR).sig) ++
      [(glue mL mR).orbKey (glue mL mR).sig ((glue mL mR).alp (Sum.inl bl))]).Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h10, -, -, -⟩ := G.hL
  have hal : (glue mL mR).alp (Sum.inl bl) = Sum.inl (mL.alp bl) := rfl
  rw [hal]
  rw [hbl] at h10
  simp only at h10
  rw [glue_baSeg G]
  set l := mL.baSeg ++ [mL.alp bl] with hl
  have hmem : ∀ x ∈ l, x ∈ mL.dom := by
    intro x hx
    simp only [hl, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact G.hL.baSeg_subset_dom hx
    · exact G.hL.alp_mem (G.hL.baSeg_subset_dom (List.mem_of_getLast? hbl))
  have hg : (l.map (mL.orbKey mL.sig)).Nodup := by
    simpa [hl, List.map_append] using h10
  have hinj : Set.InjOn (fun x => (glue mL mR).orbKey (glue mL mR).sig (Sum.inl x)) {x | x ∈ l} := by
    intro x hx y hy hxy
    have := glue_key_inl G (hmem x hx) (hmem y hy) hxy
    exact (List.inj_on_of_nodup_map hg) hx hy this
  have := (List.Nodup.map_on (f := fun x => (glue mL mR).orbKey (glue mL mR).sig (Sum.inl x))
    (fun x hx y hy hxy => hinj hx hy hxy) (List.Nodup.of_map _ hg))
  simpa [hl, List.map_append, List.map_map, Function.comp_def] using this

end Conj10


section ECount

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem emb_ne_inr_iff (G : GlueGood mL mR) {y : D'} (hy : y ∈ mR.dom) :
    embR mL mR y ≠ Sum.inr y ↔ y ∈ mR.baSeg ∨ mR.alp y ∈ mR.baSeg := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h (embR_rest hc.1 hc.2)
  · intro h he
    have := embR_eq_inr G hy he
    rcases h with h | h
    · exact this.2.1 h
    · exact this.2.2 h

theorem glue_nfc (G : GlueGood mL mR) :
    nfcOf (glue mL mR) + 2 * mR.baSeg.length = nfcOf mL + nfcOf mR := by
  classical
  unfold nfcOf
  set RR := mR.dom.filter (fun d => embR mL mR d = Sum.inr d) with hRR
  have h1 : ((glue mL mR).dom.filter fun d => (glue mL mR).alp d ≠ d).length =
      (mL.dom.filter fun d => mL.alp d ≠ d).length +
        (RR.filter fun d => mR.alp d ≠ d).length := by
    show ((mL.dom.map Sum.inl ++ RR.map Sum.inr).filter _).length = _
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map, List.length_map,
      List.length_map]
    have e1 : List.filter ((fun d => decide ((glue mL mR).alp d ≠ d)) ∘ Sum.inl) mL.dom =
        List.filter (fun d => decide (mL.alp d ≠ d)) mL.dom := by
      apply List.filter_congr
      intro x hx
      have : (glue mL mR).alp (Sum.inl x) = Sum.inl (mL.alp x) := rfl
      simp [Function.comp_apply, this]
    have e2 : List.filter ((fun d => decide ((glue mL mR).alp d ≠ d)) ∘ Sum.inr) RR =
        List.filter (fun d => decide (mR.alp d ≠ d)) RR := by
      apply List.filter_congr
      intro y hy
      have hy' := (List.mem_filter.1 hy)
      have he : embR mL mR y = Sum.inr y := by simpa using hy'.2
      have : (glue mL mR).alp (Sum.inr y) = Sum.inr (mR.alp y) := by
        show embR mL mR (mR.alp y) = _
        exact embR_alp_rest G hy'.1 he
      simp [Function.comp_apply, this]
    rw [e1, e2]
  rw [h1]
  -- split the `R` darts moved by `α̂` according to whether they are embedded
  have h2 := List.length_eq_length_filter_add (l := mR.dom.filter fun d => mR.alp d ≠ d)
    (fun d => decide (embR mL mR d = Sum.inr d))
  rw [List.filter_filter] at h2
  have h3 : ((mR.dom.filter fun d => mR.alp d ≠ d).filter fun d => !decide (embR mL mR d = Sum.inr d)).length
      = 2 * mR.baSeg.length := by
    have hnd : (mR.baSeg ++ mR.baSeg.map mR.alp).Nodup := by
      rw [List.nodup_append]
      refine ⟨G.nodupQ, ?_, ?_⟩
      · apply List.Nodup.map_on _ G.nodupQ
        intro x hx y hy hxy
        have := congrArg mR.alp hxy
        rwa [G.hR.alp_alp (G.mem_domQ hx), G.hR.alp_alp (G.mem_domQ hy)] at this
      · intro a ha b hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
        intro e
        exact G.alpQ hc (e ▸ ha)
    have hnd2 : ((mR.dom.filter fun d => mR.alp d ≠ d).filter fun d => !decide (embR mL mR d = Sum.inr d)).Nodup :=
      (G.hR.nodup.filter _).filter _
    have hperm := (List.perm_ext_iff_of_nodup hnd2 hnd).2 (by
      intro y
      simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
        List.mem_append, List.mem_map, ne_eq]
      constructor
      · rintro ⟨⟨hy, -⟩, he⟩
        rcases (emb_ne_inr_iff G hy).1 he with h | h
        · exact Or.inl h
        · exact Or.inr ⟨mR.alp y, h, G.hR.alp_alp hy⟩
      · intro h
        have hyd : y ∈ mR.dom ∧ (y ∈ mR.baSeg ∨ mR.alp y ∈ mR.baSeg) := by
          rcases h with h | ⟨c, hc, rfl⟩
          · exact ⟨G.mem_domQ h, Or.inl h⟩
          · have hcd := G.mem_domQ hc
            exact ⟨G.hR.alp_mem hcd, Or.inr (by rw [G.hR.alp_alp hcd]; exact hc)⟩
        refine ⟨⟨hyd.1, ?_⟩, (emb_ne_inr_iff G hyd.1).2 hyd.2⟩
        rcases hyd.2 with h | h
        · exact (G.hR.alp_ne_of_tree hyd.1 (G.hR.tree_baSeg _ h)).symm.symm
        · intro e
          have := G.hR.alp_ne_of_tree (G.hR.alp_mem hyd.1) (G.hR.tree_baSeg _ h)
          apply this
          rw [G.hR.alp_alp hyd.1, e])
    rw [hperm.length_eq]
    simp [two_mul]
  rw [h3] at h2
  have h4 : (mR.dom.filter fun a => decide (embR mL mR a = Sum.inr a) && decide (mR.alp a ≠ a)).length =
      (RR.filter fun d => decide (mR.alp d ≠ d)).length := by
    rw [hRR, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro d _
    exact Bool.and_comm _ _
  rw [h4] at h2
  omega

end ECount


end DirectedUST.Mullin.GM
