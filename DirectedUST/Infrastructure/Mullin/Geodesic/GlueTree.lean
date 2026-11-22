module

public import DirectedUST.Infrastructure.Mullin.Geodesic.GlueMullinVert

/-!
# The glue is an intrinsic Mullin map, part 4: the spanning tree (packet LG10)

The tree `T^L ∪ (T^R ∖ P)` of the glue spans: `claim_A` (every `σ_L`-orbit lies in a vertex of the
glue) and `claim_B` (the same for `σ_R`) are proved by walking around the vertices of `P`
(`walk_to`: all darts of a vertex of `m^R` before its unique "bad" dart follow `σ_R`); then
`tconn_L`, `tconn_R`, `glue_conj6` (conjunct 6: every dart is `T`-connected to `c1`),
`glue_rconn`, and the count of the tree darts `glue_ntree`.
-/

@[expose] public section

namespace DirectedUST.Mullin.GM

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

section Walk

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

/-- a dart of `R` at which the glued rotation does not follow the rotation of `R` -/
def Bad (mR : MData D') (w : D') : Prop := mR.alp w ∈ mR.baSeg ∨ mR.sig w = mR.c1

abbrev gkey (mL : MData D) (mR : MData D') (z : D ⊕ D') : ℕ :=
  (glue mL mR).orbKey (glue mL mR).sig z

theorem gkey_sig (G : GlueGood mL mR) {z : D ⊕ D'} (hz : z ∈ (glue mL mR).dom) :
    gkey mL mR (glueSig mL mR z) = gkey mL mR z :=
  ((orbKey_eq_iff (glue_nodup G) (glue_permOn_sig G) hz ((glue_permOn_sig G).1 z hz)).2 ⟨1, rfl⟩).symm

theorem step_nb (G : GlueGood mL mR) {w : D'} (hw : w ∈ mR.dom) (hnb : ¬ Bad mR w) :
    glueSig mL mR (embR mL mR w) = embR mL mR (mR.sig w) := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have hq0c : q0 = mR.c1 := baSeg_head G.hR hq0
  unfold Bad at hnb
  push Not at hnb
  by_cases hwb : w ∈ mR.baSeg
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hwb
    obtain ⟨p, hp⟩ := G.getElem?_P (i := i) (List.getElem?_eq_some_iff.1 hi).1
    rw [embR_Q G hi hp, glueSig_arc G.nodupP hp hi]
    have : ¬ (i = 0 ∧ mR.sig w = w) := by
      rintro ⟨rfl, hfix⟩
      apply hnb.2
      have : mR.baSeg.head? = some w := by rw [List.head?_eq_getElem?, hi]
      have e := baSeg_head G.hR this
      rw [hfix, e]
    simp only [this, ↓reduceIte]
  · rw [embR_rest hwb hnb.1, glueSig_inr (mL := mL) w hp0 hq0]
    have : ¬ mR.sig w = q0 := by rw [hq0c]; exact hnb.2
    simp only [this, ↓reduceIte]

end Walk


section Walk2

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem walk_key (G : GlueGood mL mR) {u : D'} (hu : u ∈ mR.dom) (n : ℕ)
    (hn : ∀ k < n, ¬ Bad mR (mR.sig^[k] u)) :
    gkey mL mR (embR mL mR (mR.sig^[n] u)) = gkey mL mR (embR mL mR u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hw : mR.sig^[n] u ∈ mR.dom := G.hR.permOn_sig.iterate_mem hu n
    rw [Function.iterate_succ_apply', ← step_nb G hw (hn n (by omega)),
      gkey_sig G (embR_mem_dom G hw), ih (fun k hk => hn k (by omega))]

theorem walk_to (G : GlueGood mL mR) {u t : D'} (hu : u ∈ mR.dom) (ht : ∃ n, mR.sig^[n] u = t)
    (hbad : ∀ n, Bad mR (mR.sig^[n] u) → mR.sig^[n] u = t) :
    gkey mL mR (embR mL mR t) = gkey mL mR (embR mL mR u) := by
  classical
  have hn := Nat.find_spec ht
  have := walk_key G hu (Nat.find ht) (fun k hk hb => by
    have := hbad k hb
    exact Nat.find_min ht hk this)
  rw [hn] at this
  exact this

theorem keyR_ba (G : GlueGood mL mR) {i : ℕ} (hi : i < mR.baSeg.length) :
    mR.orbKey mR.sig mR.baSeg[i] = mR.orbKey mR.sig (mR.baSeg.getD i mR.c2) := by
  rw [getD_eq_getElem hi]

theorem keyR_alp_ba (G : GlueGood mL mR) {i : ℕ} (hi : i < mR.baSeg.length) :
    mR.orbKey mR.sig (mR.alp mR.baSeg[i]) = mR.orbKey mR.sig (mR.baSeg.getD (i + 1) mR.c2) := by
  have hqd : mR.baSeg[i] ∈ mR.dom := G.mem_domQ (List.getElem_mem hi)
  exact key_eq_of_sameVtx G.hR (G.hR.alp_mem hqd) (vd_mem_dom G.hR G.gR (by omega : i + 1 ≤ _))
    (vd_succ G.gR hi)

theorem keyR_vd_inj (G : GlueGood mL mR) {i j : ℕ} (hi : i ≤ mR.baSeg.length)
    (hj : j ≤ mR.baSeg.length)
    (h : mR.orbKey mR.sig (mR.baSeg.getD i mR.c2) = mR.orbKey mR.sig (mR.baSeg.getD j mR.c2)) :
    i = j :=
  vd_inj G.hR G.gR hi hj (sameVtx_of_key_eq G.hR (vd_mem_dom G.hR G.gR hi)
    (vd_mem_dom G.hR G.gR hj) h)

theorem bad_cases (G : GlueGood mL mR) {w : D'} (hw : w ∈ mR.dom) (hb : Bad mR w) :
    (∃ j, ∃ hj : j < mR.baSeg.length, w = mR.alp mR.baSeg[j]) ∨ mR.sig w = mR.c1 := by
  rcases hb with hb | hb
  · left
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hb
    have hjlt := (List.getElem?_eq_some_iff.1 hj).1
    refine ⟨j, hjlt, ?_⟩
    have e : mR.baSeg[j] = mR.alp w := Option.some.inj (by rw [← List.getElem?_eq_getElem hjlt, hj])
    rw [e, G.hR.alp_alp hw]
  · right; exact hb

theorem key_iter (G : GlueGood mL mR) {u : D'} (hu : u ∈ mR.dom) (n : ℕ) :
    mR.orbKey mR.sig (mR.sig^[n] u) = mR.orbKey mR.sig u :=
  ((orbKey_eq_iff G.hR.nodup G.hR.permOn_sig hu (G.hR.permOn_sig.iterate_mem hu n)).2 ⟨n, rfl⟩).symm

end Walk2


section ClaimA

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem A_pi (G : GlueGood mL mR) {i : ℕ} {p p' : D} {q : D'} (hi : 0 < i)
    (hP : (ccwArc mL)[i]? = some p) (hP' : (ccwArc mL)[i - 1]? = some p')
    (hQ : mR.baSeg[i]? = some q) :
    gkey mL mR (Sum.inl (mL.alp p')) = gkey mL mR (Sum.inl p) := by
  have hilt := (List.getElem?_eq_some_iff.1 hQ).1
  obtain ⟨q', hQ'⟩ : ∃ q', mR.baSeg[i - 1]? = some q' :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hq'd : q' ∈ mR.dom := G.mem_domQ (List.mem_of_getElem? hQ')
  have hqd : q ∈ mR.dom := G.mem_domQ (List.mem_of_getElem? hQ)
  have e1 : mR.baSeg[i - 1] = q' := Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), hQ'])
  have e2 : mR.baSeg[i] = q := Option.some.inj (by rw [← List.getElem?_eq_getElem hilt, hQ])
  have k1 := keyR_alp_ba G (i := i - 1) (by omega)
  rw [e1, show i - 1 + 1 = i by omega] at k1
  have hq : mR.orbKey mR.sig q = mR.orbKey mR.sig (mR.baSeg.getD i mR.c2) := by
    rw [← e2]; exact keyR_ba G hilt
  have := walk_to G (u := q) (t := mR.alp q') hqd
    ((orbKey_eq_iff G.hR.nodup G.hR.permOn_sig hqd (G.hR.alp_mem hq'd)).1 (hq.trans k1.symm))
    (by
      intro n hb
      have hwd := G.hR.permOn_sig.iterate_mem hqd n
      rcases bad_cases G hwd hb with ⟨j, hj, hwj⟩ | hw
      · have hk := key_iter G hqd n
        rw [hwj, keyR_alp_ba G hj, hq] at hk
        have := keyR_vd_inj G (by omega) (by omega) hk
        have hj' : j = i - 1 := by omega
        subst hj'
        rw [hwj, e1]
      · exfalso
        have hk := key_iter G hqd n
        have h0 : mR.orbKey mR.sig mR.c1 = mR.orbKey mR.sig (mR.baSeg.getD 0 mR.c2) := by
          have hpos : 0 < mR.baSeg.length := by omega
          rw [getD_eq_getElem hpos, ← baSeg_head G.hR (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos])]
        have hks := key_sig G.hR hwd
        rw [hw] at hks
        rw [hks, hk, hq] at h0
        have := keyR_vd_inj G (by omega) (by omega) h0
        omega)
  rw [embR_aQ G hQ' hP', embR_Q G hQ hP] at this
  exact this

end ClaimA


section ClaimA2

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem A_p0 (G : GlueGood mL mR) {p0 : D} {q0 : D'} (hp0 : (ccwArc mL).head? = some p0)
    (hq0 : mR.baSeg.head? = some q0) (hfix : mR.sig q0 ≠ q0) :
    gkey mL mR (Sum.inl (mL.sig p0)) = gkey mL mR (Sum.inl p0) := by
  have hq0c : q0 = mR.c1 := baSeg_head G.hR hq0
  have hq0d : q0 ∈ mR.dom := G.mem_domQ (List.mem_of_mem_head? hq0)
  have hpos : 0 < mR.baSeg.length := G.hlen ▸ G.hpos
  have hposL : 0 < (ccwArc mL).length := G.hpos
  have hQ0 : mR.baSeg[0]? = some q0 := by rw [← List.head?_eq_getElem?]; exact hq0
  have hP0 : (ccwArc mL)[0]? = some p0 := by rw [← List.head?_eq_getElem?]; exact hp0
  have hk0 : mR.orbKey mR.sig q0 = mR.orbKey mR.sig (mR.baSeg.getD 0 mR.c2) := by
    have e : mR.baSeg[0] = q0 := Option.some.inj (by rw [← List.getElem?_eq_getElem hpos, hQ0])
    rw [← e]; exact keyR_ba G hpos
  set t := mR.sigInv q0 with ht
  have htd : t ∈ mR.dom := G.hR.sigInv_mem hq0d
  have hst : mR.sig t = q0 := G.hR.sig_sigInv hq0d
  have hkt : mR.orbKey mR.sig t = mR.orbKey mR.sig q0 := by
    have := key_sig G.hR htd
    rw [hst] at this
    exact this.symm
  have hnb1 : t ∉ mR.baSeg := by
    intro hmem
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
    have hjlt := (List.getElem?_eq_some_iff.1 hj).1
    have e : mR.baSeg[j] = t := Option.some.inj (by rw [← List.getElem?_eq_getElem hjlt, hj])
    have h1 := keyR_ba G hjlt
    rw [e, hkt, hk0] at h1
    have := keyR_vd_inj G (by omega) hjlt.le h1
    subst this
    have e0 : mR.baSeg[0] = q0 := Option.some.inj (by rw [← List.getElem?_eq_getElem hpos, hQ0])
    have htq : t = q0 := e.symm.trans e0
    apply hfix
    rw [← htq]
    exact hst.trans htq.symm
  have hnb2 : mR.alp t ∉ mR.baSeg := by
    intro hmem
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
    have hjlt := (List.getElem?_eq_some_iff.1 hj).1
    have e : mR.baSeg[j] = mR.alp t := Option.some.inj (by rw [← List.getElem?_eq_getElem hjlt, hj])
    have h1 := keyR_alp_ba G hjlt
    rw [e, G.hR.alp_alp htd, hkt, hk0] at h1
    have := keyR_vd_inj G (by omega) (by omega) h1
    omega
  have hwalk := walk_to G (u := q0) (t := t) hq0d
    ((orbKey_eq_iff G.hR.nodup G.hR.permOn_sig hq0d htd).1 hkt.symm)
    (by
      intro n hb
      have hwd := G.hR.permOn_sig.iterate_mem hq0d n
      have hk := key_iter G hq0d n
      rcases bad_cases G hwd hb with ⟨j, hj, hwj⟩ | hw
      · exfalso
        rw [hwj, keyR_alp_ba G hj, hk0] at hk
        have := keyR_vd_inj G (by omega) (by omega) hk
        omega
      · apply G.hR.permOn_sig.2 _ hwd _ htd
        rw [hw, hst, hq0c])
  rw [embR_rest hnb1 hnb2, embR_Q G hQ0 hP0] at hwalk
  have := gkey_sig G (z := Sum.inr t) (mem_glue_dom.2 (Or.inr ⟨t, htd, embR_rest hnb1 hnb2, rfl⟩))
  rw [glueSig_inr (mL := mL) t hp0 hq0] at this
  simp only [hst, ↓reduceIte] at this
  exact this.trans hwalk

theorem A_e0 (G : GlueGood mL mR) {pl : D} {ql : D'} (hpl : (ccwArc mL).getLast? = some pl)
    (hql : mR.baSeg.getLast? = some ql) (hfix : mR.sig (mR.alp ql) ≠ mR.alp ql) :
    gkey mL mR (Sum.inl (mL.sig (e0 mL pl))) = gkey mL mR (Sum.inl (e0 mL pl)) := by
  have hqld : ql ∈ mR.dom := G.mem_domQ (List.mem_of_getLast? hql)
  have hpld : pl ∈ mL.dom := G.mem_domP (List.mem_of_getLast? hpl)
  have hpos : 0 < mR.baSeg.length := G.hlen ▸ G.hpos
  have hQ : mR.baSeg[mR.baSeg.length - 1]? = some ql := by
    rw [← List.getLast?_eq_getElem?]; exact hql
  have hP : (ccwArc mL)[mR.baSeg.length - 1]? = some pl := by
    rw [← G.hlen, ← List.getLast?_eq_getElem?]; exact hpl
  have hQ' : mR.baSeg[mR.baSeg.length - 1] = ql :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), hQ])
  have hE : glueSig mL mR (Sum.inl (e0 mL pl)) = embR mL mR (mR.sig (mR.alp ql)) := by
    have := glueSig_e0 (mR := mR) (G.e0_not_mem hpl) hpl hql
    simp only [hfix, ↓reduceIte] at this
    exact this
  have hc2 : mR.sig (mR.alp ql) = mR.c2 := by
    obtain ⟨p0, pl', q0, ql', hp0, hpl', hq0, hql'⟩ := G.exists_ends
    have E : Ends mL mR p0 pl' q0 ql' := ⟨hp0, hpl', hq0, hql'⟩
    rw [hql] at hql'
    have := sig_alp_ql G E
    rwa [← Option.some.inj hql'] at this
  have hvs : mR.baSeg.getD mR.baSeg.length mR.c2 = mR.c2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none le_rfl]; rfl
  have hkal : mR.orbKey mR.sig (mR.alp ql) = mR.orbKey mR.sig (mR.baSeg.getD mR.baSeg.length mR.c2) := by
    have := keyR_alp_ba G (i := mR.baSeg.length - 1) (by omega)
    rwa [hQ', show mR.baSeg.length - 1 + 1 = mR.baSeg.length by omega] at this
  have hkc2 : mR.orbKey mR.sig mR.c2 = mR.orbKey mR.sig (mR.baSeg.getD mR.baSeg.length mR.c2) := by
    rw [hvs]
  have hc2d : mR.c2 ∈ mR.dom := G.hR.c2_mem
  have hwalk := walk_to G (u := mR.c2) (t := mR.alp ql) hc2d
    ((orbKey_eq_iff G.hR.nodup G.hR.permOn_sig hc2d (G.hR.alp_mem hqld)).1 (hkc2.trans hkal.symm))
    (by
      intro n hb
      have hwd := G.hR.permOn_sig.iterate_mem hc2d n
      have hk := key_iter G hc2d n
      rcases bad_cases G hwd hb with ⟨j, hj, hwj⟩ | hw
      · rw [hwj, keyR_alp_ba G hj, hkc2] at hk
        have := keyR_vd_inj G (by omega) (by omega) hk
        have hj' : j = mR.baSeg.length - 1 := by omega
        subst hj'
        rw [hwj, hQ']
      · exfalso
        have hks := key_sig G.hR hwd
        rw [hw] at hks
        have h0 : mR.orbKey mR.sig mR.c1 = mR.orbKey mR.sig (mR.baSeg.getD 0 mR.c2) := by
          rw [getD_eq_getElem hpos, ← baSeg_head G.hR (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos])]
        rw [hks, hk, hkc2] at h0
        have := keyR_vd_inj G le_rfl (by omega) h0
        omega)
  rw [embR_aQ G hQ hP] at hwalk
  have h2 := gkey_sig G (z := Sum.inl (e0 mL pl)) (mem_glue_dom.2 (Or.inl ⟨_,
    G.hL.sigInv_mem (G.hL.alp_mem hpld), rfl⟩))
  rw [hE, hc2] at h2
  have hs : mL.sig (e0 mL pl) = mL.alp pl := G.hL.sig_sigInv (G.hL.alp_mem hpld)
  rw [hs, hwalk, h2]

end ClaimA2


section ClaimA3

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem claim_A (G : GlueGood mL mR) {a : D} (ha : a ∈ mL.dom) :
    gkey mL mR (Sum.inl (mL.sig a)) = gkey mL mR (Sum.inl a) := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have E : Ends mL mR p0 pl q0 ql := ⟨hp0, hpl, hq0, hql⟩
  have hz : Sum.inl a ∈ (glue mL mR).dom := mem_glue_dom.2 (Or.inl ⟨a, ha, rfl⟩)
  rcases glueSig_char G E hz with ⟨y, hy, he, hs⟩ | ⟨u, hu, he, hs⟩
  · have := gkey_sig G hz
    rw [he] at this
    rcases hs with ⟨ez, -, -⟩ | ⟨ez, -, -⟩ | ⟨ez, -, -⟩ | ⟨d, -, -, ez, -, -⟩
    · rw [← Sum.inl.inj ez] at this; exact this
    · rw [← Sum.inl.inj ez] at this; exact this
    · rw [← Sum.inl.inj ez] at this; exact this
    · exact absurd ez (by simp)
  · rcases hs with ⟨i, p, ez, hP, hQ, hc⟩ | ⟨ez, hu', hne⟩ | ⟨ez, -, -⟩
    · have hpa : p = a := (Sum.inl.inj ez).symm
      subst hpa
      rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · subst hi0
        have hp : p = p0 := by
          have : (ccwArc mL).head? = some p := by rw [List.head?_eq_getElem?, hP]
          rw [hp0] at this; exact (Option.some.inj this).symm
        have hq : u = q0 := by
          have : mR.baSeg.head? = some u := by rw [List.head?_eq_getElem?, hQ]
          rw [hq0] at this; exact (Option.some.inj this).symm
        subst hp hq
        exact A_p0 G hp0 hq0 (fun h => hc ⟨rfl, h⟩)
      · obtain ⟨p', hP'⟩ : ∃ p', (ccwArc mL)[i - 1]? = some p' :=
          ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 hP).1; omega)⟩
        have hlen := (List.getElem?_eq_some_iff.1 hP).1
        have hs := ccwArc_sig_succ G.hL (k := i - 1) (by omega)
        have e1 : (ccwArc mL)[i - 1 + 1] = p := by
          have h3 : (ccwArc mL)[i - 1 + 1]? = some p := by
            rw [show i - 1 + 1 = i by omega]; exact hP
          exact Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), h3])
        have e2 : (ccwArc mL)[i - 1] = p' :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), hP'])
        rw [e1, e2] at hs
        rw [hs]
        exact A_pi G hi0 hP hP' hQ
    · have hl : a = e0 mL pl := Sum.inl.inj ez
      subst hl
      have hne' : mR.sig (mR.alp ql) ≠ mR.alp ql := by rw [← hu']; exact hne
      exact A_e0 G hpl hql hne'
    · exact absurd ez (by simp)

end ClaimA3


section ClaimB

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem claim_B (G : GlueGood mL mR) {u : D'} (hu : u ∈ mR.dom) :
    gkey mL mR (embR mL mR (mR.sig u)) = gkey mL mR (embR mL mR u) := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have E : Ends mL mR p0 pl q0 ql := ⟨hp0, hpl, hq0, hql⟩
  have hq0c : q0 = mR.c1 := baSeg_head G.hR hq0
  have hq0d : q0 ∈ mR.dom := G.mem_domQ (List.mem_of_mem_head? hq0)
  have hEu : embR mL mR u ∈ (glue mL mR).dom := embR_mem_dom G hu
  by_cases hnb : Bad mR u
  swap
  · rw [← step_nb G hu hnb]; exact gkey_sig G hEu
  rcases bad_cases G hu hnb with ⟨j, hj, hwj⟩ | hs1
  · -- `u = α q_j`
    obtain ⟨p, hP⟩ := G.getElem?_P (i := j) hj
    have hQ : mR.baSeg[j]? = some mR.baSeg[j] := List.getElem?_eq_getElem hj
    have hpd : p ∈ mL.dom := G.mem_domP (List.mem_of_getElem? hP)
    have hqd : mR.baSeg[j] ∈ mR.dom := G.mem_domQ (List.getElem_mem hj)
    have hEu' : embR mL mR u = Sum.inl (mL.alp p) := by rw [hwj]; exact embR_aQ G hQ hP
    by_cases hlast : j + 1 < mR.baSeg.length
    · have hsu : mR.sig u = mR.baSeg[j + 1] := by rw [hwj]; exact baSeg_sig_alp G.hR hlast
      obtain ⟨p', hP'⟩ := G.getElem?_P (i := j + 1) hlast
      have hQ' : mR.baSeg[j + 1]? = some mR.baSeg[j + 1] := List.getElem?_eq_getElem hlast
      have hp'd : p' ∈ mL.dom := G.mem_domP (List.mem_of_getElem? hP')
      rw [hsu, embR_Q G hQ' hP', hEu']
      have hl1 : j + 1 < (ccwArc mL).length := by rw [G.hlen]; exact hlast
      have hs := ccwArc_sig_succ G.hL (k := j) hl1
      have e1 : (ccwArc mL)[j + 1] = p' :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hl1, hP'])
      have hjc : j < (ccwArc mL).length := by rw [G.hlen]; exact hj
      have e2 : (ccwArc mL)[j] = p :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hjc, hP])
      rw [e1, e2] at hs
      have := claim_A G hp'd
      rw [hs] at this
      exact this.symm
    · -- `j + 1 = s`: `σ u = c2_R`
      have hjs : j + 1 = mR.baSeg.length := by omega
      have hsu : mR.sig u = mR.c2 := by
        rw [hwj]; exact baSeg_sig_alp_last G.hR hjs
      have hqlj : mR.baSeg.getLast? = some mR.baSeg[j] := by
        rw [List.getLast?_eq_getElem?, show mR.baSeg.length - 1 = j by omega]
        exact List.getElem?_eq_getElem hj
      have hplj : (ccwArc mL).getLast? = some p := by
        have hl := G.hlen
        rw [List.getLast?_eq_getElem?, show (ccwArc mL).length - 1 = j by omega]; exact hP
      rw [hql] at hqlj
      rw [hpl] at hplj
      have hql' : ql = mR.baSeg[j] := Option.some.inj hqlj
      have hpl' : pl = p := Option.some.inj hplj
      have hu' : u = mR.alp ql := by rw [hwj, hql']
      by_cases hfix : mR.sig (mR.alp ql) = mR.alp ql
      · have : mR.sig u = u := by rw [hu']; exact hfix
        rw [this]
      · have hE : glueSig mL mR (Sum.inl (e0 mL pl)) = embR mL mR (mR.sig (mR.alp ql)) := by
          have := glueSig_e0 (mR := mR) (G.e0_not_mem hpl) hpl hql
          simp only [hfix, ↓reduceIte] at this
          exact this
        have hpld : pl ∈ mL.dom := G.mem_domP (List.mem_of_getLast? hpl)
        have hA := claim_A G (a := e0 mL pl) (G.hL.sigInv_mem (G.hL.alp_mem hpld))
        have hs : mL.sig (e0 mL pl) = mL.alp pl := G.hL.sig_sigInv (G.hL.alp_mem hpld)
        rw [hs] at hA
        have h2 := gkey_sig G (z := Sum.inl (e0 mL pl)) (mem_glue_dom.2 (Or.inl ⟨_,
          G.hL.sigInv_mem (G.hL.alp_mem hpld), rfl⟩))
        rw [hE, ← hu'] at h2
        rw [h2, hEu', ← hpl', hA]
  · -- `σ u = c1`
    have hsu : mR.sig u = q0 := by rw [hq0c]; exact hs1
    by_cases hub : u ∈ mR.baSeg
    · have hu0 : u = q0 := by
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hub
        have hilt := (List.getElem?_eq_some_iff.1 hi).1
        rcases Nat.eq_zero_or_pos i with hi0 | hi0
        · subst hi0
          have : mR.baSeg.head? = some u := by rw [List.head?_eq_getElem?, hi]
          rw [hq0] at this; exact (Option.some.inj this).symm
        · exfalso
          apply geo_sig_ne_head G.hR G.gR hilt hi0
          have e0 : mR.baSeg[0] = q0 := by
            have hposR : 0 < mR.baSeg.length := by omega
            have : mR.baSeg.head? = some mR.baSeg[0] := by
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hposR]
            rw [hq0] at this; exact (Option.some.inj this).symm
          have e1 : mR.baSeg[i] = u := Option.some.inj (by rw [← List.getElem?_eq_getElem hilt, hi])
          rw [e0, e1, hsu]
      rw [hsu, hu0]
    · by_cases hab : mR.alp u ∈ mR.baSeg
      · -- already treated in the first case, but `Bad` gives the second alternative here
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hab
        have hilt := (List.getElem?_eq_some_iff.1 hi).1
        have e1 : mR.baSeg[i] = mR.alp u := Option.some.inj (by rw [← List.getElem?_eq_getElem hilt, hi])
        have hu1 : u = mR.alp mR.baSeg[i] := by rw [e1, G.hR.alp_alp hu]
        by_cases hlast : i + 1 < mR.baSeg.length
        · have h3 := baSeg_sig_alp G.hR hlast
          rw [← hu1] at h3
          rw [h3] at hsu
          have : mR.baSeg[i + 1] = mR.baSeg[0] := by
            have hposR : 0 < mR.baSeg.length := by omega
            have : mR.baSeg.head? = some mR.baSeg[0] := by
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hposR]
            rw [hq0] at this
            rw [hsu]; exact (Option.some.inj this)
          have := (List.Nodup.getElem_inj_iff G.nodupQ).1 this
          omega
        · have h3 := baSeg_sig_alp_last G.hR (k := i) (by omega)
          rw [← hu1] at h3
          have hc12 : mR.c1 = mR.c2 := by rw [← hs1, h3]
          exact absurd (SameVtx.refl G.hR.permOn_sig G.hR.c1_mem |> fun h => hc12 ▸ h)
            (geo_not_sameVtx_c12 G.hR G.gR (List.ne_nil_of_length_pos (G.hlen ▸ G.hpos)))
      · have h1 : embR mL mR u = Sum.inr u := embR_rest hub hab
        have hposR : 0 < mR.baSeg.length := G.hlen ▸ G.hpos
        have hQ0 : mR.baSeg[0]? = some q0 := by rw [← List.head?_eq_getElem?]; exact hq0
        have hP0 : (ccwArc mL)[0]? = some p0 := by rw [← List.head?_eq_getElem?]; exact hp0
        have h2 := gkey_sig G hEu
        rw [h1, glueSig_inr (mL := mL) u hp0 hq0] at h2
        simp only [hsu, ↓reduceIte] at h2
        have hA := claim_A G (G.mem_domP (List.mem_of_mem_head? hp0))
        rw [hsu, embR_Q G hQ0 hP0, h1, ← h2, hA]

end ClaimB


/-- Completeness of `treeReach` under the rotation-system laws only (copy of `mem_treeReach_of_tconn`). -/
theorem mem_treeReach_of_tconn' (hnd : m.dom.Nodup) (hperm : PermOn m m.sig) (hc1 : m.c1 ∈ m.dom)
    (halp : ∀ d ∈ m.dom, m.alp d ∈ m.dom) {d : D} (hd : TConn m m.c1 d) :
    d ∈ m.treeReach := by
  set S : ℕ → List D := fun n => (reachStep m)^[n] (m.orbit m.sig m.c1) with hS
  have hSsucc : ∀ n, S (n + 1) = reachStep m (S n) := fun n => by
    simp only [hS]; rw [Function.iterate_succ_apply']
  have hmono : ∀ n, ∀ x ∈ S n, x ∈ S (n + 1) := fun n x hx => by
    rw [hSsucc]; exact mem_reachStep.2 (Or.inl hx)
  have hmono' : ∀ n x, x ∈ m.orbit m.sig m.c1 → x ∈ S n := by
    intro n
    induction n with
    | zero => intro x hx; exact hx
    | succ n ih => intro x hx; exact hmono n x (ih x hx)
  -- invariants
  have hinv : ∀ n, ∀ x ∈ S n, x ∈ m.dom ∧ m.sig x ∈ S n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      obtain ⟨k, rfl⟩ := mem_orbit_exists hx
      refine ⟨hperm.iterate_mem hc1 k, ?_⟩
      show m.sig (m.sig^[k] m.c1) ∈ m.orbit m.sig m.c1
      rw [← Function.iterate_succ_apply' m.sig k]
      exact iterate_mem_orbit hnd hperm hc1 _
    | succ n ih =>
      intro x hx
      rw [hSsucc] at hx ⊢
      rcases mem_reachStep.1 hx with hx | ⟨s, hs, hts, hx⟩
      · exact ⟨(ih x hx).1, mem_reachStep.2 (Or.inl (ih x hx).2)⟩
      · have hsd := (ih s hs).1
        have had := halp _ hsd
        obtain ⟨k, rfl⟩ := mem_orbit_exists hx
        refine ⟨hperm.iterate_mem had k, mem_reachStep.2 (Or.inr ⟨s, hs, hts, ?_⟩)⟩
        rw [← Function.iterate_succ_apply' m.sig k]
        exact iterate_mem_orbit hnd hperm had _
  have hcl : ∀ n, (∀ x, x ∈ reachStep m (S n) → x ∈ S n) ∨ n + 1 ≤ (S n).toFinset.card := by
    intro n
    induction n with
    | zero =>
      right
      have : m.c1 ∈ S 0 := iterate_mem_orbit hnd hperm hc1 0
      simpa using Finset.card_pos.2 ⟨m.c1, List.mem_toFinset.2 this⟩
    | succ n ih =>
      by_cases hc : ∀ x, x ∈ reachStep m (S n) → x ∈ S n
      · left
        have heq : ∀ x, x ∈ S (n + 1) ↔ x ∈ S n := fun x =>
          ⟨fun hx => by rw [hSsucc] at hx; exact hc x hx, hmono n x⟩
        intro x hx
        rw [heq]
        have : x ∈ reachStep m (S n) := by
          rcases mem_reachStep.1 hx with hx | ⟨s, hs, hts, hx⟩
          · exact mem_reachStep.2 (Or.inl ((heq x).1 hx))
          · exact mem_reachStep.2 (Or.inr ⟨s, (heq s).1 hs, hts, hx⟩)
        exact hc x this
      · right
        have hn : n + 1 ≤ (S n).toFinset.card := ih.resolve_left hc
        push Not at hc
        obtain ⟨x, hx1, hx2⟩ := hc
        have hsub : (S n).toFinset ⊂ (S (n + 1)).toFinset := by
          refine Finset.ssubset_iff_of_subset (fun y hy => ?_) |>.2 ⟨x, ?_, ?_⟩
          · exact List.mem_toFinset.2 (hmono n y (List.mem_toFinset.1 hy))
          · exact List.mem_toFinset.2 (by rw [hSsucc]; exact hx1)
          · exact fun hh => hx2 (List.mem_toFinset.1 hh)
        have := Finset.card_lt_card hsub
        omega
  have hclosed : ∀ x, x ∈ reachStep m (S m.dom.length) → x ∈ S m.dom.length := by
    rcases hcl m.dom.length with hc | hc
    · exact hc
    · exfalso
      have hsub : (S m.dom.length).toFinset ⊆ m.dom.toFinset := fun y hy =>
        List.mem_toFinset.2 ((hinv _ y (List.mem_toFinset.1 hy)).1)
      have := Finset.card_le_card hsub
      have := List.toFinset_card_le m.dom
      omega
  have hmain : ∀ x, TConn m m.c1 x → x ∈ S m.dom.length := by
    intro x hx
    induction hx with
    | refl => exact hmono' _ _ (iterate_mem_orbit hnd hperm hc1 0)
    | @tail b c _ hstep ih =>
      rcases hstep with rfl | ⟨htb, rfl⟩
      · exact (hinv _ b ih).2
      · apply hclosed
        refine mem_reachStep.2 (Or.inr ⟨b, ih, htb, ?_⟩)
        exact iterate_mem_orbit hnd hperm (halp _ (hinv _ b ih).1) 0
  exact hmain d hd



section TreeReach

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem tconn_of_gkey (G : GlueGood mL mR) {z z' : D ⊕ D'} (hz : z ∈ (glue mL mR).dom)
    (hz' : z' ∈ (glue mL mR).dom) (h : gkey mL mR z = gkey mL mR z') :
    TConn (glue mL mR) z z' := by
  obtain ⟨k, hk⟩ := (orbKey_eq_iff (glue_nodup G) (glue_permOn_sig G) hz hz').1 h
  rw [← hk]
  exact tconn_sig_iterate z k

theorem tconn_L (G : GlueGood mL mR) {x : D} (hx : x ∈ mL.dom) :
    TConn (glue mL mR) (Sum.inl mL.c1) (Sum.inl x) := by
  have h0 := tconn_of_mem_dom G.hL hx
  have key : ∀ y, TConn mL mL.c1 y → y ∈ mL.dom ∧ TConn (glue mL mR) (Sum.inl mL.c1) (Sum.inl y) := by
    intro y hy
    induction hy with
    | refl => exact ⟨G.hL.c1_mem, Relation.ReflTransGen.refl⟩
    | @tail b c _ hstep ih =>
      obtain ⟨hbd, hb⟩ := ih
      rcases hstep with rfl | ⟨htb, rfl⟩
      · refine ⟨G.hL.sig_mem hbd, hb.trans (tconn_of_gkey G (mem_glue_dom.2 (Or.inl ⟨_, hbd, rfl⟩))
          (mem_glue_dom.2 (Or.inl ⟨_, G.hL.sig_mem hbd, rfl⟩)) (claim_A G hbd).symm)⟩
      · refine ⟨G.hL.alp_mem hbd, hb.tail (Or.inr ⟨htb, rfl⟩)⟩
  exact (key x h0).2

theorem tconn_R (G : GlueGood mL mR) {u : D'} (hu : u ∈ mR.dom) :
    TConn (glue mL mR) (Sum.inl mL.c1) (embR mL mR u) := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have hq0c : q0 = mR.c1 := baSeg_head G.hR hq0
  have hpos : 0 < mR.baSeg.length := G.hlen ▸ G.hpos
  have hQ0 : mR.baSeg[0]? = some q0 := by rw [← List.head?_eq_getElem?]; exact hq0
  have hP0 : (ccwArc mL)[0]? = some p0 := by rw [← List.head?_eq_getElem?]; exact hp0
  have hp0d : p0 ∈ mL.dom := G.mem_domP (List.mem_of_mem_head? hp0)
  have h0 := tconn_of_mem_dom G.hR hu
  -- L-darts are all joined to `c1`
  have hembL : ∀ u' ∈ mR.dom, ∀ w, embR mL mR u' = Sum.inl w → TConn (glue mL mR) (Sum.inl mL.c1) (embR mL mR u') := by
    intro u' hu' w hw
    have hwd : w ∈ mL.dom := by
      have := embR_mem_dom G hu'
      rw [hw] at this
      rcases mem_glue_dom.1 this with ⟨x, hx, hxe⟩ | ⟨d, -, -, hd⟩
      · exact (Sum.inl.inj hxe) ▸ hx
      · exact absurd hd (by simp)
    rw [hw]; exact tconn_L G hwd
  have key : ∀ y, TConn mR mR.c1 y → y ∈ mR.dom ∧ TConn (glue mL mR) (Sum.inl mL.c1) (embR mL mR y) := by
    intro y hy
    induction hy with
    | refl =>
      refine ⟨G.hR.c1_mem, ?_⟩
      rw [← hq0c, embR_Q G hQ0 hP0]
      exact tconn_L G hp0d
    | @tail b c _ hstep ih =>
      obtain ⟨hbd, hb⟩ := ih
      rcases hstep with rfl | ⟨htb, rfl⟩
      · exact ⟨G.hR.sig_mem hbd, hb.trans (tconn_of_gkey G (embR_mem_dom G hbd)
          (embR_mem_dom G (G.hR.sig_mem hbd)) (claim_B G hbd).symm)⟩
      · refine ⟨G.hR.alp_mem hbd, ?_⟩
        by_cases hsp : b ∈ mR.baSeg ∨ mR.alp b ∈ mR.baSeg
        · -- both ends are darts of `L`
          have : ∃ w, embR mL mR (mR.alp b) = Sum.inl w := by
            rcases h : embR mL mR (mR.alp b) with w | d
            · exact ⟨w, rfl⟩
            · exfalso
              have := embR_eq_inr G (G.hR.alp_mem hbd) h
              rcases hsp with hsp | hsp
              · exact this.2.2 (by rw [G.hR.alp_alp hbd]; exact hsp)
              · exact this.2.1 hsp
          obtain ⟨w, hw⟩ := this
          exact hembL _ (G.hR.alp_mem hbd) w hw
        · push Not at hsp
          have h1 : embR mL mR b = Sum.inr b := embR_rest hsp.1 hsp.2
          have h2 : embR mL mR (mR.alp b) = Sum.inr (mR.alp b) :=
            embR_rest hsp.2 (by rw [G.hR.alp_alp hbd]; exact hsp.1)
          rw [h1] at hb
          rw [h2]
          refine hb.tail (Or.inr ⟨?_, ?_⟩)
          · show mR.tree b = true; exact htb
          · show Sum.inr (mR.alp b) = embR mL mR (mR.alp b)
            rw [h2]
  exact (key u h0).2

end TreeReach


section Final1

variable {D' : Type} [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem rest_count (G : GlueGood mL mR) (P : D' → Bool)
    (hP : ∀ y ∈ mR.dom, (y ∈ mR.baSeg ∨ mR.alp y ∈ mR.baSeg) → P y = true) :
    ((mR.dom.filter fun d => decide (embR mL mR d = Sum.inr d)).filter P).length +
      2 * mR.baSeg.length = (mR.dom.filter P).length := by
  classical
  have h2 := List.length_eq_length_filter_add (l := mR.dom.filter P)
    (fun d => decide (embR mL mR d = Sum.inr d))
  rw [List.filter_filter] at h2
  have h3 : ((mR.dom.filter P).filter fun d => !decide (embR mL mR d = Sum.inr d)).length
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
    have hnd2 : ((mR.dom.filter P).filter fun d => !decide (embR mL mR d = Sum.inr d)).Nodup :=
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
        exact ⟨⟨hyd.1, hP y hyd.1 hyd.2⟩, (emb_ne_inr_iff G hyd.1).2 hyd.2⟩)
    rw [hperm.length_eq]
    simp [two_mul]
  rw [h3] at h2
  have h4 : (mR.dom.filter fun a => decide (embR mL mR a = Sum.inr a) && P a).length =
      ((mR.dom.filter fun d => decide (embR mL mR d = Sum.inr d)).filter P).length := by
    rw [List.filter_filter]
    congr 1
    apply List.filter_congr
    intro d _
    exact Bool.and_comm _ _
  rw [← h4]
  omega

theorem glue_ntree (G : GlueGood mL mR) :
    ((glue mL mR).dom.filter fun d => (glue mL mR).tree d).length + 2 * mR.baSeg.length =
      (mL.dom.filter fun d => mL.tree d).length + (mR.dom.filter fun d => mR.tree d).length := by
  classical
  have hP : ∀ y ∈ mR.dom, (y ∈ mR.baSeg ∨ mR.alp y ∈ mR.baSeg) → mR.tree y = true := by
    intro y hy h
    rcases h with h | h
    · exact G.hR.tree_baSeg _ h
    · have := G.hR.tree_baSeg _ h
      have h2 := G.hR.tree_alp (G.hR.alp_mem hy) this
      rwa [G.hR.alp_alp hy] at h2
  have h5 := rest_count G (fun d => mR.tree d) hP
  set RR := mR.dom.filter (fun d => decide (embR mL mR d = Sum.inr d)) with hRR
  have h1 : ((glue mL mR).dom.filter fun d => (glue mL mR).tree d).length =
      (mL.dom.filter fun d => mL.tree d).length + (RR.filter fun d => mR.tree d).length := by
    show ((mL.dom.map Sum.inl ++ RR.map Sum.inr).filter _).length = _
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map, List.length_map,
      List.length_map]
    rfl
  rw [h1]
  omega

theorem glue_conj6 (G : GlueGood mL mR) : ∀ d ∈ (glue mL mR).dom, d ∈ (glue mL mR).treeReach := by
  intro d hd
  apply mem_treeReach_of_tconn' (glue_nodup G) (glue_permOn_sig G) (glue_c1_mem G)
    (fun d hd => glue_alp_mem G hd)
  rcases mem_glue_dom.1 hd with ⟨x, hx, rfl⟩ | ⟨u, hu, he, rfl⟩
  · exact tconn_L G hx
  · have := tconn_R G hu
    rw [he] at this
    exact this

theorem glue_rconn (G : GlueGood mL mR) : RConn (glue mL mR) := by
  refine ⟨(glue mL mR).c1, glue_c1_mem G, fun d hd => ?_⟩
  have h := tconn_of_mem_treeReach (glue_conj6 G d hd)
  exact Relation.ReflTransGen.mono (r := TStep (glue mL mR))
    (p := fun x y => y = (glue mL mR).sig x ∨ y = (glue mL mR).alp x)
    (fun a b hab => by
      rcases hab with hab | ⟨-, hab⟩
      · exact Or.inl hab
      · exact Or.inr hab) _ _ h

end Final1


end DirectedUST.Mullin.GM
