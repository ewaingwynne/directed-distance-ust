module

public import DirectedUST.Infrastructure.Mullin.Geodesic.Glue

/-!
# The glue is an intrinsic Mullin map, part 1: the two boundary arcs (packet LG10)

For `GlueGood mL mR` (the glue of `m^L ∈ M^L_{ℓ,s}` and `m^R ∈ M^R_{s,r}`; see `Glue.lean`) this file
computes the boundary data of `glue mL mR` from the face permutation `φ = σ ∘ α` of the glue:

* the external face of an intrinsic Mullin datum (`ext_spec`, `mem_ext_iff`, `ba_rest_disj`,
  `rest_nodup`) and the generic loops `baSeg_of_iter`, `restSeg_of_iter`;
* `glue_phi_ba_succ`, `glue_baSeg`: `ba (glue) = (ba mL).map inl`, `c2 (glue) = φ (inl last)`;
* `phi_emb`: the face permutation of the glue on the embedded darts of `m^R` that are not on
  `ba(m^R)`, `glue_restSeg`: `restSeg (glue) = (restSeg mR).map embR`;
* conjuncts 8, 9, 11, 12 of `MData.IsMullin` for the glue (`glue_conj8`, `glue_conj9`,
  `glue_conj11`, `glue_conj12`; the latter needs that `m^L` has no half edge).
-/

@[expose] public section

namespace DirectedUST.Mullin.GM

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

theorem ext_spec (h : m.IsMullin) : ∃ L R : ℕ, L = m.baSeg.length ∧ R = m.restSeg.length ∧ 0 < R ∧
    m.baSeg = iterList m.phi L m.c1 ∧ m.restSeg = iterList m.phi R m.c2 ∧ m.phi^[L] m.c1 = m.c2 ∧
    m.phi^[L + R] m.c1 = m.c1 ∧
    ∀ i j, i < L + R → j < L + R → m.phi^[i] m.c1 = m.phi^[j] m.c1 → i = j := by
  obtain ⟨L, R, P, hL, hba, hrest, hc2, hR, hLR, hP, hPpos, -, hPfix, hRlen⟩ := outer_face_spec h
  refine ⟨L, R, hL, hRlen, hR, hba, hrest, hc2.symm, by rw [hLR]; exact hPfix, ?_⟩
  intro i j hi hj hij
  rw [hLR] at hi hj
  have := Function.iterate_injOn_Iio_minimalPeriod (f := m.phi) (x := m.c1)
  rw [← hP] at this
  exact this (by simpa [hLR] using hi) (by simpa [hLR] using hj) hij

theorem mem_ext_iff (h : m.IsMullin) {d : D} :
    (∃ k, m.phi^[k] m.c1 = d) ↔ d ∈ m.baSeg ∨ d ∈ m.restSeg := by
  obtain ⟨L, R, hL, hR, hR0, hba, hrest, hc2, hper, hinj⟩ := ext_spec h
  constructor
  · rintro ⟨k, rfl⟩
    have hP : 0 < L + R := by omega
    have hk : m.phi^[k] m.c1 = m.phi^[k % (L + R)] m.c1 := by
      have : Function.IsPeriodicPt m.phi (L + R) m.c1 := hper
      exact (this.iterate_mod_apply k).symm
    rw [hk]
    have hlt : k % (L + R) < L + R := Nat.mod_lt _ hP
    by_cases hlL : k % (L + R) < L
    · left; rw [hba, mem_iterList]; exact ⟨_, hlL, rfl⟩
    · right; rw [hrest, mem_iterList]
      refine ⟨k % (L + R) - L, by omega, ?_⟩
      rw [← hc2, ← Function.iterate_add_apply, show k % (L + R) - L + L = k % (L + R) by omega]
  · rintro (hd | hd)
    · rw [hba, mem_iterList] at hd
      obtain ⟨j, -, rfl⟩ := hd
      exact ⟨j, rfl⟩
    · rw [hrest, mem_iterList] at hd
      obtain ⟨j, -, rfl⟩ := hd
      exact ⟨j + L, by rw [Function.iterate_add_apply, hc2]⟩

theorem ba_nodup' (h : m.IsMullin) : m.baSeg.Nodup := h.baSeg_nodup

theorem rest_nodup (h : m.IsMullin) : m.restSeg.Nodup := by
  obtain ⟨L, R, hL, hR, hR0, hba, hrest, hc2, hper, hinj⟩ := ext_spec h
  rw [hrest, List.nodup_iff_injective_get]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  simp only [List.get_eq_getElem, getElem_iterList] at hij
  have hi' : i < R := by simpa [length_iterList] using hi
  have hj' : j < R := by simpa [length_iterList] using hj
  rw [← hc2, ← Function.iterate_add_apply, ← Function.iterate_add_apply] at hij
  have := hinj _ _ (by omega) (by omega) hij
  exact Fin.ext (by simp only; omega)

theorem ba_rest_disj (h : m.IsMullin) {d : D} (hd : d ∈ m.baSeg) : d ∉ m.restSeg := by
  obtain ⟨L, R, hL, hR, hR0, hba, hrest, hc2, hper, hinj⟩ := ext_spec h
  intro hd2
  rw [hba, mem_iterList] at hd
  rw [hrest, mem_iterList] at hd2
  obtain ⟨i, hi, rfl⟩ := hd
  obtain ⟨j, hj, hij⟩ := hd2
  rw [← hc2, ← Function.iterate_add_apply] at hij
  have := hinj _ _ (by omega) (by omega) hij
  omega


theorem restSeg_head (h : m.IsMullin) : m.restSeg.head? = some m.c2 := by
  obtain ⟨L, R, P, -, -, hrest, -, hR, -⟩ := outer_face_spec h
  rw [hrest, List.head?_eq_getElem?, getElem?_iterList]
  simp [hR]

theorem ccw_last (h : m.IsMullin) : (ccwArc m).getLast? = some (m.alp m.c2) := by
  unfold ccwArc
  rw [List.getLast?_reverse, List.head?_map, restSeg_head h]; rfl

theorem mem_ccw_iff (h : m.IsMullin) {x : D} :
    x ∈ ccwArc m ↔ ∃ r ∈ m.restSeg, x = m.alp r := by
  unfold ccwArc
  simp only [List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩

theorem alp_mem_ccw_iff (h : m.IsMullin) {x : D} (hx : x ∈ m.dom) :
    m.alp x ∈ ccwArc m ↔ x ∈ m.restSeg := by
  rw [mem_ccw_iff h]
  constructor
  · rintro ⟨r, hr, e⟩
    have hrd : r ∈ m.dom := h.closed.restSeg_subset h.c2_mem hr
    have := congrArg m.alp e
    rw [h.alp_alp hx, h.alp_alp hrd] at this
    exact this ▸ hr
  · intro hr; exact ⟨x, hr, rfl⟩

theorem ba_getLast (h : m.IsMullin) (hne : m.baSeg ≠ []) :
    ∃ b, m.baSeg.getLast? = some b ∧ m.sig (m.alp b) = m.c2 := by
  have hpos : 0 < m.baSeg.length := List.length_pos_of_ne_nil hne
  refine ⟨m.baSeg[m.baSeg.length - 1], ?_, ?_⟩
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  · exact baSeg_sig_alp_last h (by omega)



theorem baSeg_of_iter (m : MData D) {L : ℕ} (hL : L < m.dom.length) (hc2 : m.phi^[L] m.c1 = m.c2)
    (hne : ∀ j < L, m.phi^[j] m.c1 ≠ m.c2) : m.baSeg = iterList m.phi L m.c1 := by
  set st := iterList m.phi m.dom.length m.c1 with hst
  have hdef : m.baSeg = st.take (st.takeWhile fun x => decide (x ≠ m.c2)).length := rfl
  obtain ⟨hle, hall, hstop⟩ := takeWhile_length_spec (fun x => decide (x ≠ m.c2)) st
  set n := (st.takeWhile fun x => decide (x ≠ m.c2)).length with hn
  have hlen : st.length = m.dom.length := length_iterList _ _ _
  have hnL : n = L := by
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have := hall L (by omega) hgt
      simp only [decide_eq_true_eq, hst, getElem_iterList] at this
      exact this hc2
    · by_contra hlt
      push Not at hlt
      have h1 := hstop (by omega)
      simp only [decide_eq_false_iff_not, ne_eq, not_not, hst, getElem_iterList] at h1
      exact hne n hlt h1
  rw [hdef, hnL, iterList_take _ hL.le]

section Gl

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem glue_phi_eq (z : D ⊕ D') : (glue mL mR).phi z = glueSig mL mR ((glue mL mR).alp z) := rfl

theorem gg_ccw_ne (G : GlueGood mL mR) : ccwArc mL ≠ [] := List.ne_nil_of_length_pos G.hpos

theorem gg_ba_ne (G : GlueGood mL mR) : mL.baSeg ≠ [] := by
  intro hb
  obtain ⟨L, R, hL, hR, hR0, hba, hrest, hc2, hper, hinj⟩ := ext_spec G.hL
  have hL0 : L = 0 := by rw [hL, hb]; rfl
  subst hL0
  apply geo_not_sameVtx_c12 G.hL G.gL (gg_ccw_ne G)
  rw [← hc2]
  exact SameVtx.refl G.hL.permOn_sig G.hL.c1_mem

theorem gg_e0_eq (G : GlueGood mL mR) {pl b : D} (hpl : (ccwArc mL).getLast? = some pl)
    (hb : mL.baSeg.getLast? = some b) : mL.sigInv (mL.alp pl) = mL.alp b := by
  rw [ccw_last G.hL] at hpl
  have hpl' := Option.some.inj hpl
  subst hpl'
  obtain ⟨b', hb', hs⟩ := ba_getLast G.hL (gg_ba_ne G)
  rw [hb] at hb'
  have hbb := Option.some.inj hb'
  subst hbb
  have hbd : mL.alp b ∈ mL.dom := G.hL.alp_mem (G.hL.baSeg_subset_dom (List.mem_of_getLast? hb))
  rw [G.hL.alp_alp G.hL.c2_mem, ← hs, G.hL.sigInv_sig hbd]

theorem glue_phi_ba_succ (G : GlueGood mL mR) {j : ℕ} (hj : j + 1 < mL.baSeg.length) :
    (glue mL mR).phi (Sum.inl mL.baSeg[j]) = Sum.inl mL.baSeg[j + 1] := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  obtain ⟨b, hb, -⟩ := ba_getLast G.hL (gg_ba_ne G)
  have hjd : mL.baSeg[j] ∈ mL.dom := G.hL.baSeg_subset_dom (List.getElem_mem (by omega))
  have hx : mL.alp mL.baSeg[j] ∉ ccwArc mL := by
    rw [alp_mem_ccw_iff G.hL hjd]
    exact ba_rest_disj G.hL (List.getElem_mem (by omega))
  have hne : mL.alp mL.baSeg[j] ≠ mL.sigInv (mL.alp pl) := by
    rw [gg_e0_eq G hpl hb]
    intro e
    have hbd : b ∈ mL.dom := G.hL.baSeg_subset_dom (List.mem_of_getLast? hb)
    have := congrArg mL.alp e
    rw [G.hL.alp_alp hjd, G.hL.alp_alp hbd] at this
    have hk : mL.baSeg[j]? = mL.baSeg[mL.baSeg.length - 1]? := by
      rw [List.getElem?_eq_getElem (by omega), ← List.getLast?_eq_getElem?, hb, this]
    have := (List.Nodup.getElem?_inj (by omega) (ba_nodup' G.hL)).1 hk
    omega
  show glueSig mL mR (Sum.inl (mL.alp mL.baSeg[j])) = _
  rw [glueSig_off hx hne hpl hql, ← baSeg_sig_alp G.hL hj]

theorem glue_c2_eq {b : D} (hb : mL.baSeg.getLast? = some b) :
    (glue mL mR).c2 = (glue mL mR).phi (Sum.inl b) := by
  show (mL.baSeg.getLast?).elim (Sum.inl mL.c2) (fun b => glueSig mL mR (Sum.inl (mL.alp b))) = _
  rw [hb]; rfl

theorem glue_phi_iter_ba (G : GlueGood mL mR) {j : ℕ} (hj : j < mL.baSeg.length) :
    (glue mL mR).phi^[j] (Sum.inl mL.c1) = Sum.inl mL.baSeg[j] := by
  induction j with
  | zero => rw [baSeg_getElem G.hL hj]; rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega), glue_phi_ba_succ G hj]

end Gl


section Gl2

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem c2_mem_rest (h : m.IsMullin) : m.c2 ∈ m.restSeg := List.mem_of_mem_head? (restSeg_head h)

theorem c2g_ne_ba (G : GlueGood mL mR) {b : D} (hb : b ∈ mL.baSeg) : (glue mL mR).c2 ≠ Sum.inl b := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have E : Ends mL mR p0 pl q0 ql := ⟨hp0, hpl, hq0, hql⟩
  obtain ⟨bl, hbl, -⟩ := ba_getLast G.hL (gg_ba_ne G)
  rw [glue_c2_eq hbl]
  show glueSig mL mR (Sum.inl (mL.alp bl)) ≠ _
  rw [← gg_e0_eq G hpl hbl, glueSig_e0 (G.e0_not_mem hpl) hpl hql]
  have hbr : b ∉ mL.restSeg := ba_rest_disj G.hL hb
  have hplc : pl = mL.alp mL.c2 := by
    have := ccw_last G.hL
    rw [hpl] at this; exact Option.some.inj this
  split_ifs with hc
  · intro e
    have e' := Sum.inl.inj e
    rw [hplc, G.hL.alp_alp G.hL.c2_mem, G.hL.sig_sigInv G.hL.c2_mem] at e'
    exact hbr (e' ▸ c2_mem_rest G.hL)
  · intro e
    rw [sig_alp_ql G E] at e
    obtain ⟨i, hi⟩ := embR_eq_inl e
    rcases hi with ⟨hQ, hP⟩ | ⟨hQ, p, hP, hw⟩
    · exact ba_rest_disj G.hR (List.mem_of_getElem? hQ) (c2_mem_rest G.hR)
    · have hpc := List.mem_of_getElem? hP
      obtain ⟨r, hr, hpr⟩ := (mem_ccw_iff G.hL).1 hpc
      have hrd : r ∈ mL.dom := G.hL.closed.restSeg_subset G.hL.c2_mem hr
      rw [hpr, G.hL.alp_alp hrd] at hw
      exact hbr (hw ▸ hr)

end Gl2


section Gl3

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem glue_phi_iter_len (G : GlueGood mL mR) :
    (glue mL mR).phi^[mL.baSeg.length] (Sum.inl mL.c1) = (glue mL mR).c2 := by
  obtain ⟨bl, hbl, -⟩ := ba_getLast G.hL (gg_ba_ne G)
  have hpos : 0 < mL.baSeg.length := List.length_pos_of_ne_nil (gg_ba_ne G)
  obtain ⟨k, hk⟩ : ∃ k, mL.baSeg.length = k + 1 := ⟨mL.baSeg.length - 1, by omega⟩
  rw [hk, Function.iterate_succ_apply', glue_phi_iter_ba G (by omega)]
  rw [glue_c2_eq hbl]
  congr 2
  have : mL.baSeg.getLast? = some mL.baSeg[k] := by
    rw [List.getLast?_eq_getElem?, show mL.baSeg.length - 1 = k by omega,
      List.getElem?_eq_getElem (by omega)]
  rw [hbl] at this
  exact (Option.some.inj this).symm

theorem glue_len_lt (G : GlueGood mL mR) : mL.baSeg.length < (glue mL mR).dom.length := by
  have hnd : (mL.baSeg.map Sum.inl ++ [(glue mL mR).c2]).Nodup := by
    rw [List.nodup_append]
    refine ⟨(ba_nodup' G.hL).map Sum.inl_injective, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.mem_map, List.mem_singleton] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    subst hb
    exact (c2g_ne_ba G hx).symm
  have hsub : (mL.baSeg.map Sum.inl ++ [(glue mL mR).c2]) ⊆ (glue mL mR).dom := by
    intro z hz
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hz
    rcases hz with ⟨x, hx, rfl⟩ | rfl
    · exact mem_glue_dom.2 (Or.inl ⟨x, G.hL.baSeg_subset_dom hx, rfl⟩)
    · exact glue_c2_mem G
  have := (hnd.subperm hsub).length_le
  simp at this
  omega

theorem glue_baSeg (G : GlueGood mL mR) : (glue mL mR).baSeg = mL.baSeg.map Sum.inl := by
  rw [baSeg_of_iter (glue mL mR) (glue_len_lt G) (glue_phi_iter_len G) (fun j hj => by
    have := glue_phi_iter_ba G hj
    show (glue mL mR).phi^[j] (Sum.inl mL.c1) ≠ _
    rw [this]
    exact fun e => c2g_ne_ba G (List.getElem_mem hj) e.symm)]
  apply List.ext_getElem
  · simp [length_iterList]
  · intro i h1 h2
    rw [getElem_iterList]
    have hi : i < mL.baSeg.length := by simpa [length_iterList] using h1
    show (glue mL mR).phi^[i] (Sum.inl mL.c1) = _
    rw [glue_phi_iter_ba G hi]
    simp

end Gl3


section Gl4

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem glue_c1 : (glue mL mR).c1 = Sum.inl mL.c1 := rfl

theorem c1_eq_p0_sig (G : GlueGood mL mR) {p0 : D} (hp0 : (ccwArc mL).head? = some p0) :
    mL.sig p0 = mL.c1 := ccwArc_sig_zero G.hL hp0

theorem phi_emb (G : GlueGood mL mR) {r : D'} (hr : r ∈ mR.dom) (hrb : r ∉ mR.baSeg) :
    (mR.phi r ≠ mR.c1 → (glue mL mR).phi (embR mL mR r) = embR mL mR (mR.phi r)) ∧
    (mR.phi r = mR.c1 → (glue mL mR).phi (embR mL mR r) = (glue mL mR).c1) := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have hq0c : q0 = mR.c1 := baSeg_head G.hR hq0
  have hsp0 : mL.sig p0 = mL.c1 := ccwArc_sig_zero G.hL hp0
  by_cases hab : mR.alp r ∈ mR.baSeg
  · -- case B: `α r = q_i`
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hab
    obtain ⟨p, hp⟩ := G.getElem?_P (i := i) (List.getElem?_eq_some_iff.1 hi).1
    have h1 : embR mL mR r = Sum.inl (mL.alp p) := by
      have := embR_aQ G hi hp
      rwa [G.hR.alp_alp hr] at this
    have hpd : p ∈ mL.dom := G.mem_domP (List.mem_of_getElem? hp)
    have h2 : (glue mL mR).phi (embR mL mR r) = glueSig mL mR (Sum.inl p) := by
      rw [h1, glue_phi_eq]
      show glueSig mL mR (Sum.inl (mL.alp (mL.alp p))) = _
      rw [G.hL.alp_alp hpd]
    have h3 := glueSig_arc G.nodupP hp hi
    have hphi : mR.phi r = mR.sig (mR.alp r) := rfl
    by_cases hc : i = 0 ∧ mR.sig (mR.alp r) = mR.alp r
    · simp only [hc, and_self, ↓reduceIte] at h3
      have hpp : p = p0 := by
        have : (ccwArc mL).head? = some p := by rw [List.head?_eq_getElem?, ← hc.1, hp]
        rw [hp0] at this; exact (Option.some.inj this).symm
      have hq : mR.alp r = q0 := by
        have : mR.baSeg.head? = some (mR.alp r) := by rw [List.head?_eq_getElem?, ← hc.1, hi]
        rw [hq0] at this; exact (Option.some.inj this).symm
      refine ⟨fun hne => ?_, fun _ => ?_⟩
      · exact absurd (by rw [hphi, hc.2, hq, hq0c]) hne
      · rw [h2, h3, hpp, hsp0]; rfl
    · simp only [hc, ↓reduceIte] at h3
      have hphi' : mR.phi r = mR.sig (mR.alp r) := rfl
      refine ⟨fun _ => ?_, fun hc1 => ?_⟩
      · rw [h2, h3, hphi']
      · exfalso
        rw [hphi'] at hc1
        rcases Nat.eq_zero_or_pos i with hi0 | hi0
        · subst hi0
          apply hc ⟨rfl, ?_⟩
          have : mR.baSeg.head? = some (mR.alp r) := by rw [List.head?_eq_getElem?, hi]
          rw [hq0] at this
          have e := Option.some.inj this
          rw [hc1, ← e, hq0c]
        · have hlt := (List.getElem?_eq_some_iff.1 hi).1
          have := geo_sig_ne_head G.hR G.gR hlt hi0
          apply this
          have e0 : mR.baSeg[0] = mR.c1 := by
            have := baSeg_getElem G.hR (by omega : 0 < mR.baSeg.length)
            simpa using this
          have e1 : mR.baSeg[i] = mR.alp r := by
            have := List.getElem?_eq_getElem hlt
            rw [hi] at this; exact (Option.some.inj this).symm
          rw [e0, e1, hc1]
  · -- case A
    have h1 : embR mL mR r = Sum.inr r := embR_rest hrb hab
    have h1' : embR mL mR (mR.alp r) = Sum.inr (mR.alp r) :=
      embR_rest hab (by rw [G.hR.alp_alp hr]; exact hrb)
    have h2 : (glue mL mR).phi (embR mL mR r) = glueSig mL mR (Sum.inr (mR.alp r)) := by
      rw [h1, glue_phi_eq]
      show glueSig mL mR (embR mL mR (mR.alp r)) = _
      rw [h1']
    have h3 := glueSig_inr (mL := mL) (mR.alp r) hp0 hq0
    have hphi : mR.phi r = mR.sig (mR.alp r) := rfl
    refine ⟨fun hne => ?_, fun hc1 => ?_⟩
    · have hne' : ¬ mR.sig (mR.alp r) = q0 := by rw [hq0c, ← hphi]; exact hne
      rw [h2, h3]; simp only [hne', ↓reduceIte, hphi]
    · have hc' : mR.sig (mR.alp r) = q0 := by rw [hq0c, ← hphi]; exact hc1
      rw [h2, h3]; simp only [hc', ↓reduceIte, hsp0]; rfl

end Gl4


theorem restSeg_of_iter (m : MData D) {R : ℕ} (hR0 : 0 < R) (hRN : R ≤ m.dom.length)
    (hc1 : m.phi^[R] m.c2 = m.c1) (hne : ∀ j, 1 ≤ j → j < R → m.phi^[j] m.c2 ≠ m.c1) :
    m.restSeg = iterList m.phi R m.c2 := by
  set N := m.dom.length with hN
  set st := iterList m.phi (N + 1) m.c2 with hst
  set Lst := (st.drop 1).take N with hLst
  have hLlen : Lst.length = N := by
    simp only [hLst, List.length_take, List.length_drop, hst, length_iterList]; omega
  have hLget : ∀ i (hi : i < Lst.length), Lst[i] = m.phi^[i + 1] m.c2 := by
    intro i hi
    simp only [hLst, List.getElem_take, List.getElem_drop, hst, getElem_iterList]
    rw [add_comm 1 i]
  obtain ⟨hle, hall, hstop⟩ := takeWhile_length_spec (fun x => decide (x ≠ m.c1)) Lst
  set n := (Lst.takeWhile fun x => decide (x ≠ m.c1)).length with hn
  have hdef : m.restSeg = st.take (n + 1) := rfl
  have hnR : n = R - 1 := by
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have := hall (R - 1) (by omega) hgt
      rw [hLget _ (by omega), show R - 1 + 1 = R by omega] at this
      simp only [decide_eq_true_eq] at this
      exact this hc1
    · by_contra hlt
      push Not at hlt
      have h1 := hstop (by omega)
      rw [hLget _ (by omega)] at h1
      simp only [decide_eq_false_iff_not, ne_eq, not_not] at h1
      exact hne (n + 1) (by omega) (by omega) h1
  rw [hdef, hnR, show R - 1 + 1 = R by omega, hst, iterList_take _ (by omega)]

section Gl5

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem c2g_eq_emb (G : GlueGood mL mR) : (glue mL mR).c2 = embR mL mR mR.c2 := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have E : Ends mL mR p0 pl q0 ql := ⟨hp0, hpl, hq0, hql⟩
  obtain ⟨bl, hbl, -⟩ := ba_getLast G.hL (gg_ba_ne G)
  rw [glue_c2_eq hbl]
  show glueSig mL mR (Sum.inl (mL.alp bl)) = _
  rw [← gg_e0_eq G hpl hbl, glueSig_e0 (G.e0_not_mem hpl) hpl hql]
  split_ifs with hc
  · have hs : mL.sig (mL.sigInv (mL.alp pl)) = mL.alp pl := G.hL.sig_sigInv (G.hL.alp_mem
      (G.mem_domP (List.mem_of_getLast? hpl)))
    rw [hs]
    have hc2 : mR.c2 = mR.alp ql := (sig_alp_ql G E).symm.trans hc
    rw [hc2]
    have hlen := G.hlen
    have hpos : 0 < mR.baSeg.length := hlen ▸ G.hpos
    have hQ : mR.baSeg[mR.baSeg.length - 1]? = some ql := by
      rw [← List.getLast?_eq_getElem?]; exact hql
    have hP : (ccwArc mL)[mR.baSeg.length - 1]? = some pl := by
      rw [← hlen, ← List.getLast?_eq_getElem?]; exact hpl
    rw [embR_aQ G hQ hP]
  · rw [sig_alp_ql G E]

end Gl5


section Gl6

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem c1_mem_ba (h : m.IsMullin) (hne : m.baSeg ≠ []) : m.c1 ∈ m.baSeg := by
  have hpos : 0 < m.baSeg.length := List.length_pos_of_ne_nil hne
  have := baSeg_getElem h hpos
  rw [Function.iterate_zero_apply] at this
  rw [← this]; exact List.getElem_mem hpos

theorem emb_rest_ne_c1 (G : GlueGood mL mR) {r : D'} (hr : r ∈ mR.restSeg) :
    embR mL mR r ≠ Sum.inl mL.c1 := by
  intro e
  obtain ⟨i, hi⟩ := embR_eq_inl e
  rcases hi with ⟨hQ, hP⟩ | ⟨hQ, p, hP, hw⟩
  · exact ba_rest_disj G.hR (List.mem_of_getElem? hQ) hr
  · obtain ⟨r', hr', hpr⟩ := (mem_ccw_iff G.hL).1 (List.mem_of_getElem? hP)
    have hrd : r' ∈ mL.dom := G.hL.closed.restSeg_subset G.hL.c2_mem hr'
    rw [hpr, G.hL.alp_alp hrd] at hw
    exact ba_rest_disj G.hL (c1_mem_ba G.hL (gg_ba_ne G)) (hw ▸ hr')

theorem glue_phi_iter_rest (G : GlueGood mL mR) {R : ℕ} (hRdef : R = mR.restSeg.length) {k : ℕ}
    (hk : k < R) : (glue mL mR).phi^[k] (glue mL mR).c2 = embR mL mR (mR.phi^[k] mR.c2) := by
  obtain ⟨L, R', hL, hR', hR0, hba, hrest, hc2, hper, hinj⟩ := ext_spec G.hR
  have hRR : R = R' := hRdef.trans hR'.symm
  subst hRR
  have hper' : mR.phi^[R] mR.c2 = mR.c1 := by
    rw [← hc2, ← Function.iterate_add_apply, add_comm]; exact hper
  have hmem : ∀ k < R, mR.phi^[k] mR.c2 ∈ mR.restSeg := fun k hk => by
    rw [hrest, mem_iterList]; exact ⟨k, hk, rfl⟩
  induction k with
  | zero => simpa using c2g_eq_emb G
  | succ k ih =>
    have hmk := hmem k (by omega)
    have hd : mR.phi^[k] mR.c2 ∈ mR.dom := G.hR.closed.restSeg_subset G.hR.c2_mem hmk
    have hnb : mR.phi^[k] mR.c2 ∉ mR.baSeg := fun hb => ba_rest_disj G.hR hb hmk
    have hne : mR.phi (mR.phi^[k] mR.c2) ≠ mR.c1 := by
      intro e
      rw [← Function.iterate_succ_apply' mR.phi k mR.c2, ← hc2, ← Function.iterate_add_apply] at e
      have := hinj (k + 1 + L) 0 (by omega) (by omega) (by simpa using e)
      omega
    rw [Function.iterate_succ_apply', ih (by omega), (phi_emb G hd hnb).1 hne,
      Function.iterate_succ_apply' mR.phi k mR.c2]

theorem glue_phi_iter_rest_end (G : GlueGood mL mR) {R : ℕ} (hRdef : R = mR.restSeg.length) :
    (glue mL mR).phi^[R] (glue mL mR).c2 = (glue mL mR).c1 := by
  obtain ⟨L, R', hL, hR', hR0, hba, hrest, hc2, hper, hinj⟩ := ext_spec G.hR
  have hRR : R = R' := hRdef.trans hR'.symm
  have hper' : mR.phi^[R] mR.c2 = mR.c1 := by
    rw [hRR, ← hc2, ← Function.iterate_add_apply, add_comm]; exact hper
  obtain ⟨k, hk⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
  have hmk : mR.phi^[k] mR.c2 ∈ mR.restSeg := by
    rw [hrest, mem_iterList]; exact ⟨k, by omega, rfl⟩
  have hd : mR.phi^[k] mR.c2 ∈ mR.dom := G.hR.closed.restSeg_subset G.hR.c2_mem hmk
  have hnb : mR.phi^[k] mR.c2 ∉ mR.baSeg := fun hb => ba_rest_disj G.hR hb hmk
  have h1 := glue_phi_iter_rest G hRdef (k := k) (by omega)
  rw [hk, Function.iterate_succ_apply', h1]
  apply (phi_emb G hd hnb).2
  rw [← Function.iterate_succ_apply' mR.phi k mR.c2]
  have : k.succ = R := hk.symm
  rw [this]; exact hper'

theorem glue_restSeg (G : GlueGood mL mR) :
    (glue mL mR).restSeg = mR.restSeg.map (embR mL mR) := by
  obtain ⟨L, R, hL, hR, hR0, hba, hrest, hc2, hper, hinj⟩ := ext_spec G.hR
  have hnd : (mR.restSeg.map (embR mL mR)).Nodup := by
    apply List.Nodup.map_on _ (rest_nodup G.hR)
    intro x hx y hy hxy
    exact embR_inj G (G.hR.closed.restSeg_subset G.hR.c2_mem hx)
      (G.hR.closed.restSeg_subset G.hR.c2_mem hy) hxy
  have hsub : (mR.restSeg.map (embR mL mR)) ⊆ (glue mL mR).dom := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact embR_mem_dom G (G.hR.closed.restSeg_subset G.hR.c2_mem hx)
  have hRN : R ≤ (glue mL mR).dom.length := by
    have := (hnd.subperm hsub).length_le
    simpa [hR] using this
  have hper' : mR.phi^[R] mR.c2 = mR.c1 := by
    rw [← hc2, ← Function.iterate_add_apply, add_comm]; exact hper
  rw [restSeg_of_iter (glue mL mR) hR0 hRN (glue_phi_iter_rest_end G hR)
    (fun j hj1 hjR => by
      rw [glue_phi_iter_rest G hR hjR]
      exact emb_rest_ne_c1 G (by rw [hrest, mem_iterList]; exact ⟨j, hjR, rfl⟩))]
  apply List.ext_getElem
  · simp [length_iterList, hR]
  · intro i h1 h2
    rw [getElem_iterList]
    have hi : i < R := by simpa [length_iterList] using h1
    rw [glue_phi_iter_rest G hR hi]
    simp only [List.getElem_map]
    have e2 : mR.restSeg[i]'(by omega) = mR.phi^[i] mR.c2 := by
      simp only [hrest, getElem_iterList]
    rw [e2]

end Gl6


section Gl7

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem glue_conj8 (G : GlueGood mL mR) :
    (glue mL mR).c2 ∈ (glue mL mR).orbit (glue mL mR).phi (glue mL mR).c1 := by
  unfold MData.orbit
  rw [mem_iterList]
  exact ⟨mL.baSeg.length, glue_len_lt G, glue_phi_iter_len G⟩

theorem glue_conj9 (G : GlueGood mL mR) : ∀ d ∈ (glue mL mR).baSeg, (glue mL mR).tree d = true := by
  intro d hd
  rw [glue_baSeg G] at hd
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd
  exact G.hL.tree_baSeg b hb

theorem glue_conj11 (G : GlueGood mL mR) : (glue mL mR).vidx ≤ (glue mL mR).baSeg.length := by
  rw [glue_baSeg G, List.length_map]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h11, -, -⟩ := G.hL
  exact h11

theorem glue_conj12 (G : GlueGood mL mR) (hnoL : ∀ x ∈ mL.dom, mL.alp x ≠ x) :
    ∀ d ∈ (glue mL mR).dom, (glue mL mR).alp d = d → d ∈ (glue mL mR).restSeg := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h12, -⟩ := G.hR
  intro d hd hdd
  rcases mem_glue_dom.1 hd with ⟨x, hx, rfl⟩ | ⟨y, hy, he, rfl⟩
  · exact absurd (Sum.inl.inj hdd) (hnoL x hx)
  · have h1 : (glue mL mR).alp (Sum.inr y) = Sum.inr (mR.alp y) := by
      show embR mL mR (mR.alp y) = _
      exact embR_alp_rest G hy he
    rw [h1] at hdd
    have hyy : mR.alp y = y := Sum.inr.inj hdd
    rw [glue_restSeg G]
    exact List.mem_map.2 ⟨y, h12 y hy hyy, he⟩

end Gl7


end DirectedUST.Mullin.GM
