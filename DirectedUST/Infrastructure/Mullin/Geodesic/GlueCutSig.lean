module

public import DirectedUST.Infrastructure.Mullin.Geodesic.GlueCutFace

/-!
# Cutting the glue back: the restricted rotations (packet LG18, part 2)

First-return computations: the rotation of the glue restricted to the `inl` darts is `σ_L`, and
restricted to the glued darts of `mR` is `σ_R`.
-/

@[expose] public section

namespace DirectedUST.Mullin.GM

open DirectedUST DirectedUST.Mullin.Lens

section Generic

variable {D : Type} [DecidableEq D]

theorem sigOn_eq_of_first {m : MData D} {S : List D} (hp : PermOn m m.sig) {z y : D}
    (hz : z ∈ m.dom) {n : ℕ} (hn : 0 < n) (hy : m.sig^[n] z = y) (hyS : y ∈ S)
    (hmin : ∀ j, 0 < j → j < n → m.sig^[j] z ∉ S) : sigOn m S z = y := by
  obtain ⟨k, hk, hkS, hkmin⟩ := sigOn_spec hp hz
    ⟨n - 1, by rw [Nat.sub_add_cancel hn, hy]; exact hyS⟩
  have h1 : k + 1 = n := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmin (k + 1) (by omega) hlt hkS
    · exact hkmin (n - 1) (by omega) (by rw [Nat.sub_add_cancel hn, hy]; exact hyS)
  rw [hk, h1, hy]

theorem exists_first_hit {f : D → D} {x y : D} (hxy : x ≠ y) (h : ∃ k, f^[k] x = y) :
    ∃ n, 0 < n ∧ f^[n] x = y ∧ ∀ j, 0 < j → j < n → f^[j] x ≠ y ∧ f^[j] x ≠ x := by
  classical
  have hex : ∃ k, 0 < k ∧ f^[k] x = y := by
    obtain ⟨k, hk⟩ := h
    refine ⟨k, Nat.pos_of_ne_zero (fun e => hxy ?_), hk⟩
    subst e; exact hk
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj0 hjn => ⟨?_, ?_⟩⟩
  · intro e
    exact Nat.find_min hex hjn ⟨hj0, e⟩
  · intro e
    apply Nat.find_min hex (m := Nat.find hex - j) (by omega)
    refine ⟨by omega, ?_⟩
    have := (Nat.find_spec hex).2
    rw [← Nat.sub_add_cancel hjn.le, Function.iterate_add_apply, e] at this
    exact this

theorem exists_first_return {f : D → D} {x : D} (h : ∃ k, 0 < k ∧ f^[k] x = x) :
    ∃ n, 0 < n ∧ f^[n] x = x ∧ ∀ j, 0 < j → j < n → f^[j] x ≠ x := by
  classical
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun j hj0 hjn e => Nat.find_min h hjn ⟨hj0, e⟩⟩

end Generic

section Iter

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem glueGood_exists_ql (G : GlueGood mL mR) : ∃ ql, mR.baSeg.getLast? = some ql := by
  obtain ⟨-, -, -, ql, -, -, -, h⟩ := G.exists_ends
  exact ⟨ql, h⟩

theorem glue_sig_iter_inl (G : GlueGood mL mR) {pl : D} (hpl : (ccwArc mL).getLast? = some pl)
    {x0 : D} (hx0 : x0 ∈ mL.dom) (n : ℕ)
    (h : ∀ j < n, mL.sig^[j] x0 ∉ ccwArc mL ∧ mL.sig^[j] x0 ≠ mL.sigInv (mL.alp pl)) :
    (glue mL mR).sig^[n] (Sum.inl x0) = Sum.inl (mL.sig^[n] x0) := by
  obtain ⟨ql, hql⟩ := glueGood_exists_ql G
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun j hj => h j (by omega))]
    obtain ⟨h1, h2⟩ := h n (by omega)
    show glueSig mL mR (Sum.inl (mL.sig^[n] x0)) = _
    rw [glueSig_off h1 h2 hpl hql, Function.iterate_succ_apply']

theorem glue_sig_iter_inr (G : GlueGood mL mR) {p0 : D} {q0 : D'}
    (hp0 : (ccwArc mL).head? = some p0) (hq0 : mR.baSeg.head? = some q0) {u1 : D'}
    (hu1 : u1 ∈ mR.dom) (k : ℕ)
    (h : ∀ j < k, embR mL mR (mR.sig^[j] u1) = Sum.inr (mR.sig^[j] u1) ∧ mR.sig^[j + 1] u1 ≠ q0) :
    (glue mL mR).sig^[k] (embR mL mR u1) = embR mL mR (mR.sig^[k] u1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (fun j hj => h j (by omega))]
    obtain ⟨h1, h2⟩ := h k (by omega)
    rw [h1]
    show glueSig mL mR (Sum.inr (mR.sig^[k] u1)) = _
    have h3 : mR.sig (mR.sig^[k] u1) ≠ q0 := by
      rw [← Function.iterate_succ_apply' mR.sig k u1]; exact h2
    rw [glueSig_inr _ hp0 hq0]
    simp only [h3, ↓reduceIte]
    rw [Function.iterate_succ_apply']

/-- after a first step into the right block, the glued rotation follows `σ_R` until a dart of
`ba ∪ α ba` is met -/
theorem glue_sig_arc_iter (G : GlueGood mL mR) {p0 : D} {q0 : D'}
    (hp0 : (ccwArc mL).head? = some p0) (hq0 : mR.baSeg.head? = some q0) {z0 : D ⊕ D'} {u0 : D'}
    (hu0 : u0 ∈ mR.dom) (hz : (glue mL mR).sig z0 = embR mL mR (mR.sig u0)) {N : ℕ} (hN : 0 < N)
    (hNR : ∀ j, 0 < j → j < N → embR mL mR (mR.sig^[j] u0) = Sum.inr (mR.sig^[j] u0))
    (hq : ∀ j, 1 < j → j ≤ N → mR.sig^[j] u0 ≠ q0) :
    (glue mL mR).sig^[N] z0 = embR mL mR (mR.sig^[N] u0) ∧
      ∀ j, 0 < j → j < N → (glue mL mR).sig^[j] z0 = Sum.inr (mR.sig^[j] u0) := by
  have hu1 : mR.sig u0 ∈ mR.dom := G.hR.sig_mem hu0
  have key : ∀ k, k < N → (glue mL mR).sig^[k] (embR mL mR (mR.sig u0)) =
      embR mL mR (mR.sig^[k] (mR.sig u0)) := by
    intro k hk
    refine glue_sig_iter_inr G hp0 hq0 hu1 k (fun j hj => ⟨?_, ?_⟩)
    · rw [← Function.iterate_succ_apply]
      exact hNR (j + 1) (by omega) (by omega)
    · rw [← Function.iterate_succ_apply]
      exact hq (j + 1 + 1) (by omega) (by omega)
  have hmain : ∀ j, 0 < j → j ≤ N → (glue mL mR).sig^[j] z0 = embR mL mR (mR.sig^[j] u0) := by
    intro j hj hjN
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply, hz, key k (by omega), Function.iterate_succ_apply]
  exact ⟨hmain N hN le_rfl, fun j hj hjN => by rw [hmain j hj hjN.le, hNR j hj hjN]⟩

end Iter

section RVert

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem rT_ba (G : GlueGood mL mR) {u : D'} (hu : u ∈ mR.baSeg) {a : ℕ}
    (ha : a ≤ mR.baSeg.length) (hs : SameVtx mR u (mR.baSeg.getD a mR.c2)) :
    ∃ h : a < mR.baSeg.length, u = mR.baSeg[a] := by
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hu
  rw [← getD_eq_getElem (c := mR.c2) hb] at hs
  have := vd_inj G.hR G.gR hb.le ha hs
  subst this
  exact ⟨hb, rfl⟩

theorem rT_alp (G : GlueGood mL mR) {u : D'} (hud : u ∈ mR.dom) (hu : mR.alp u ∈ mR.baSeg) {a : ℕ}
    (ha : a ≤ mR.baSeg.length) (hs : SameVtx mR u (mR.baSeg.getD a mR.c2)) :
    ∃ b, ∃ hb : b < mR.baSeg.length, b + 1 = a ∧ u = mR.alp mR.baSeg[b] := by
  obtain ⟨b, hb, he⟩ := List.getElem_of_mem hu
  have hue : u = mR.alp mR.baSeg[b] := by rw [he, G.hR.alp_alp hud]
  have h1 := vd_succ G.gR hb
  have hbd : mR.baSeg[b] ∈ mR.dom := G.mem_domQ (List.getElem_mem hb)
  rw [← hue] at h1
  have hVb : mR.baSeg.getD (b + 1) mR.c2 ∈ mR.dom := vd_mem_dom G.hR G.gR (by omega)
  have hVa : mR.baSeg.getD a mR.c2 ∈ mR.dom := vd_mem_dom G.hR G.gR ha
  have h2 := sameVtx_trans' G.hR hVb hud hVa (sameVtx_symm' G.hR hud hVb h1) hs
  exact ⟨b, hb, vd_inj G.hR G.gR (by omega) ha h2, hue⟩

theorem ret_R_arc (G : GlueGood mL mR) {i : ℕ} (hi : i < mR.baSeg.length) (hi1 : 1 ≤ i) :
    ∃ n, 0 < n ∧ mR.sig^[n] mR.baSeg[i] = mR.alp mR.baSeg[i - 1] ∧
      ∀ j, 0 < j → j < n → embR mL mR (mR.sig^[j] mR.baSeg[i]) = Sum.inr (mR.sig^[j] mR.baSeg[i]) := by
  have hxd : mR.baSeg[i] ∈ mR.dom := G.mem_domQ (List.getElem_mem hi)
  have hyd : mR.alp mR.baSeg[i - 1] ∈ mR.dom :=
    G.hR.alp_mem (G.mem_domQ (List.getElem_mem (by omega)))
  have h1 := vd_succ G.gR (k := i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega, getD_eq_getElem hi] at h1
  have hxy : mR.baSeg[i] ≠ mR.alp mR.baSeg[i - 1] := fun e =>
    G.alpQ (List.getElem_mem (by omega : i - 1 < mR.baSeg.length)) (e ▸ List.getElem_mem hi)
  have hex : ∃ k, mR.sig^[k] mR.baSeg[i] = mR.alp mR.baSeg[i - 1] :=
    (sameVtx_iff G.hR.permOn_sig hxd).1 (sameVtx_symm' G.hR hyd hxd h1)
  obtain ⟨n, hn, hn1, hn2⟩ := exists_first_hit hxy hex
  refine ⟨n, hn, hn1, fun j hj hjn => ?_⟩
  by_contra hne
  have hjd : mR.sig^[j] mR.baSeg[i] ∈ mR.dom := G.hR.permOn_sig.iterate_mem hxd j
  have hT := (emb_ne_inr_iff G hjd).1 hne
  have hsv : SameVtx mR (mR.sig^[j] mR.baSeg[i]) (mR.baSeg.getD i mR.c2) := by
    rw [getD_eq_getElem hi]
    exact sameVtx_symm' G.hR hxd hjd ((sameVtx_iff G.hR.permOn_sig hxd).2 ⟨j, rfl⟩)
  obtain ⟨h2, h3⟩ := hn2 j hj hjn
  rcases hT with hT | hT
  · obtain ⟨_, e⟩ := rT_ba G hT hi.le hsv
    exact h3 e
  · obtain ⟨b, hb, hb1, e⟩ := rT_alp G hjd hT hi.le hsv
    have : b = i - 1 := by omega
    subst this
    exact h2 e

theorem ret_R_x1 (G : GlueGood mL mR) (h0 : 0 < mR.baSeg.length)
    (hfix : mR.sig mR.baSeg[0] ≠ mR.baSeg[0]) :
    ∃ n, 1 < n ∧ mR.sig^[n] mR.baSeg[0] = mR.baSeg[0] ∧
      ∀ j, 0 < j → j < n → embR mL mR (mR.sig^[j] mR.baSeg[0]) = Sum.inr (mR.sig^[j] mR.baSeg[0]) := by
  have hxd : mR.baSeg[0] ∈ mR.dom := G.mem_domQ (List.getElem_mem h0)
  obtain ⟨p, hp0, -, hper⟩ := G.hR.permOn_sig.exists_period hxd
  obtain ⟨n, hn, hn1, hn2⟩ := exists_first_return (f := mR.sig) ⟨p, hp0, hper⟩
  refine ⟨n, ?_, hn1, fun j hj hjn => ?_⟩
  · by_contra hle
    have : n = 1 := by omega
    subst this
    exact hfix hn1
  · by_contra hne
    have hjd : mR.sig^[j] mR.baSeg[0] ∈ mR.dom := G.hR.permOn_sig.iterate_mem hxd j
    have hT := (emb_ne_inr_iff G hjd).1 hne
    have hsv : SameVtx mR (mR.sig^[j] mR.baSeg[0]) (mR.baSeg.getD 0 mR.c2) := by
      rw [getD_eq_getElem h0]
      exact sameVtx_symm' G.hR hxd hjd ((sameVtx_iff G.hR.permOn_sig hxd).2 ⟨j, rfl⟩)
    rcases hT with hT | hT
    · obtain ⟨_, e⟩ := rT_ba G hT (Nat.zero_le _) hsv
      exact hn2 j hj hjn e
    · obtain ⟨b, -, hb1, -⟩ := rT_alp G hjd hT (Nat.zero_le _) hsv
      omega

theorem ret_R_end (G : GlueGood mL mR) (h0 : 0 < mR.baSeg.length) :
    ∃ n, 0 < n ∧ mR.sig^[n] (mR.alp mR.baSeg[mR.baSeg.length - 1]) =
        mR.alp mR.baSeg[mR.baSeg.length - 1] ∧
      ∀ j, 0 < j → j < n → embR mL mR (mR.sig^[j] (mR.alp mR.baSeg[mR.baSeg.length - 1])) =
        Sum.inr (mR.sig^[j] (mR.alp mR.baSeg[mR.baSeg.length - 1])) := by
  have hxd : mR.alp mR.baSeg[mR.baSeg.length - 1] ∈ mR.dom :=
    G.hR.alp_mem (G.mem_domQ (List.getElem_mem (by omega)))
  obtain ⟨p, hp0, -, hper⟩ := G.hR.permOn_sig.exists_period hxd
  obtain ⟨n, hn, hn1, hn2⟩ := exists_first_return (f := mR.sig) ⟨p, hp0, hper⟩
  refine ⟨n, hn, hn1, fun j hj hjn => ?_⟩
  by_contra hne
  have hjd := G.hR.permOn_sig.iterate_mem hxd j
  have hT := (emb_ne_inr_iff G hjd).1 hne
  have h1 := vd_succ G.gR (k := mR.baSeg.length - 1) (by omega)
  rw [show mR.baSeg.length - 1 + 1 = mR.baSeg.length by omega] at h1
  have hsv : SameVtx mR (mR.sig^[j] (mR.alp mR.baSeg[mR.baSeg.length - 1]))
      (mR.baSeg.getD mR.baSeg.length mR.c2) := by
    refine sameVtx_trans' G.hR hjd hxd (vd_mem_dom G.hR G.gR le_rfl)
      (sameVtx_symm' G.hR hxd hjd ((sameVtx_iff G.hR.permOn_sig hxd).2 ⟨j, rfl⟩)) h1
  rcases hT with hT | hT
  · obtain ⟨h2, -⟩ := rT_ba G hT le_rfl hsv
    omega
  · obtain ⟨b, hb, hb1, e⟩ := rT_alp G hjd hT le_rfl hsv
    have : b = mR.baSeg.length - 1 := by omega
    subst this
    exact hn2 j hj hjn e

end RVert

section SigL

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem list_head_eq {α : Type} (l : List α) (h : 0 < l.length) : l.head? = some l[0] := by
  simp [List.head?_eq_getElem?, List.getElem?_eq_getElem h]

theorem list_last_eq {α : Type} (l : List α) (h : 0 < l.length) :
    l.getLast? = some l[l.length - 1] := by
  simp [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : l.length - 1 < l.length)]

/-- lengths of the two arcs -/
theorem lenP_pos (G : GlueGood mL mR) : 0 < (ccwArc mL).length := G.hpos
theorem lenQ_pos (G : GlueGood mL mR) : 0 < mR.baSeg.length := G.hlen ▸ G.hpos

theorem emb_ba (G : GlueGood mL mR) {i : ℕ} (hi : i < mR.baSeg.length) :
    embR mL mR mR.baSeg[i] = Sum.inl ((ccwArc mL)[i]'(G.hlen ▸ hi)) :=
  embR_Q G (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (G.hlen ▸ hi))

theorem emb_alp_ba (G : GlueGood mL mR) {i : ℕ} (hi : i < mR.baSeg.length) :
    embR mL mR (mR.alp mR.baSeg[i]) = Sum.inl (mL.alp ((ccwArc mL)[i]'(G.hlen ▸ hi))) :=
  embR_aQ G (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (G.hlen ▸ hi))

/-- the left restriction at an interior vertex of `P` -/
theorem sigOn_SL_arc (G : GlueGood mL mR) {i : ℕ} (hi : i < mR.baSeg.length) (hi1 : 1 ≤ i) :
    sigOn (glue mL mR) (glueSL mL mR) (Sum.inl ((ccwArc mL)[i]'(G.hlen ▸ hi))) =
      Sum.inl (mL.alp ((ccwArc mL)[i - 1]'(by have := G.hlen; omega))) := by
  have hiP : i < (ccwArc mL).length := G.hlen ▸ hi
  have hp0 := list_head_eq (ccwArc mL) (lenP_pos G)
  have hq0 := list_head_eq mR.baSeg (lenQ_pos G)
  obtain ⟨n, hn, hn1, hn2⟩ := ret_R_arc (mL := mL) G hi hi1
  have hu0 : mR.baSeg[i] ∈ mR.dom := G.mem_domQ (List.getElem_mem hi)
  have hz : (glue mL mR).sig (Sum.inl ((ccwArc mL)[i]'hiP)) = embR mL mR (mR.sig mR.baSeg[i]) := by
    show glueSig mL mR (Sum.inl ((ccwArc mL)[i]'hiP)) = _
    rw [glueSig_arc G.nodupP (List.getElem?_eq_getElem hiP) (List.getElem?_eq_getElem hi)]
    simp [show i ≠ 0 by omega]
  have hq : ∀ j, 1 < j → j ≤ n → mR.sig^[j] mR.baSeg[i] ≠ mR.baSeg[0] := by
    intro j hj1 hjn e
    rcases Nat.lt_or_ge j n with hlt | hge
    · have := hn2 j (by omega) hlt
      rw [e, emb_ba G (lenQ_pos G)] at this
      exact absurd this (by simp)
    · have hjn' : j = n := by omega
      subst hjn'
      rw [hn1] at e
      exact G.alpQ (List.getElem_mem (by omega : i - 1 < mR.baSeg.length)) (e ▸ List.getElem_mem (lenQ_pos G))
  obtain ⟨h1, h2⟩ := glue_sig_arc_iter G hp0 hq0 hu0 hz hn hn2 hq
  refine sigOn_eq_of_first (glue_permOn_sig G) (mem_glue_dom.2 (Or.inl ⟨_, G.mem_domP (List.getElem_mem hiP), rfl⟩))
    hn ?_ ?_ ?_
  · rw [h1, hn1, emb_alp_ba G (by omega : i - 1 < mR.baSeg.length)]
  · exact List.mem_map.2 ⟨_, G.hL.alp_mem (G.mem_domP (List.getElem_mem (by omega))), rfl⟩
  · intro j hj hjn hmem
    rw [h2 j hj hjn] at hmem
    obtain ⟨x, -, hx⟩ := List.mem_map.1 hmem
    cases hx

theorem inr_not_mem_glueSL (u : D') : (Sum.inr u : D ⊕ D') ∉ glueSL mL mR := by
  intro h
  obtain ⟨x, -, hx⟩ := List.mem_map.1 h
  cases hx

theorem head_getElem {α : Type} {l : List α} {a : α} (h : l.head? = some a) (hl : 0 < l.length) :
    l[0] = a := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hl] at h
  exact Option.some.inj h

theorem sigOn_SL_x1 (G : GlueGood mL mR) {p0 : D} {q0 : D'} (hp0 : (ccwArc mL).head? = some p0)
    (hq0 : mR.baSeg.head? = some q0) :
    sigOn (glue mL mR) (glueSL mL mR) (Sum.inl p0) = Sum.inl (mL.sig p0) := by
  have hpd : p0 ∈ mL.dom := G.mem_domP (List.mem_of_mem_head? hp0)
  have hqd : q0 ∈ mR.dom := G.mem_domQ (List.mem_of_mem_head? hq0)
  have hzd : (Sum.inl p0 : D ⊕ D') ∈ (glue mL mR).dom := mem_glue_dom.2 (Or.inl ⟨_, hpd, rfl⟩)
  have hsig := glueSig_arc (mR := mR) G.nodupP (i := 0)
    (by rwa [List.head?_eq_getElem?] at hp0) (by rwa [List.head?_eq_getElem?] at hq0)
  have hmemS : (Sum.inl (mL.sig p0) : D ⊕ D') ∈ glueSL mL mR :=
    List.mem_map.2 ⟨_, G.hL.sig_mem hpd, rfl⟩
  by_cases hfix : mR.sig q0 = q0
  · have hz : (glue mL mR).sig (Sum.inl p0) = Sum.inl (mL.sig p0) := by
      show glueSig mL mR (Sum.inl p0) = _
      rw [hsig]; simp [hfix]
    rw [sigOn_eq_sig (glue_permOn_sig G) hzd (by rw [hz]; exact hmemS), hz]
  · have h0 := lenQ_pos G
    have e := head_getElem hq0 h0
    obtain ⟨n, hn, hn1, hn2⟩ := ret_R_x1 (mL := mL) G h0 (by rw [e]; exact hfix)
    rw [e] at hn1 hn2
    have hz : (glue mL mR).sig (Sum.inl p0) = embR mL mR (mR.sig q0) := by
      show glueSig mL mR (Sum.inl p0) = _
      rw [hsig]; simp [hfix]
    have hemb : embR mL mR q0 = Sum.inl p0 := by
      have := emb_ba G h0
      rw [e, head_getElem hp0 (lenP_pos G)] at this
      exact this
    have hne : ∀ j, 0 < j → j < n → mR.sig^[j] q0 ≠ q0 := by
      intro j hj hjn e'
      have := hn2 j hj hjn
      rw [e', hemb] at this
      exact absurd this (by simp)
    obtain ⟨h1, h2⟩ := glue_sig_arc_iter G hp0 hq0 hqd hz (N := n - 1) (by omega)
      (fun j hj hjn => hn2 j hj (by omega)) (fun j hj hjn => hne j (by omega) (by omega))
    have hfin : (glue mL mR).sig^[n] (Sum.inl p0) = Sum.inl (mL.sig p0) := by
      rw [show n = (n - 1) + 1 by omega, Function.iterate_succ_apply', h1]
      have hnb := hn2 (n - 1) (by omega) (by omega)
      rw [hnb]
      show glueSig mL mR (Sum.inr _) = _
      rw [glueSig_inr _ hp0 hq0]
      have : mR.sig (mR.sig^[n - 1] q0) = q0 := by
        rw [← Function.iterate_succ_apply' mR.sig (n - 1) q0, show (n - 1).succ = n by omega]
        exact hn1
      simp [this]
    refine sigOn_eq_of_first (glue_permOn_sig G) hzd (by omega) hfin hmemS ?_
    intro j hj hjn hmem
    rcases Nat.lt_or_ge j (n - 1) with hlt | hge
    · rw [h2 j hj hlt] at hmem
      exact inr_not_mem_glueSL _ hmem
    · have hj' : j = n - 1 := by omega
      subst hj'
      rw [h1, hn2 _ hj (by omega)] at hmem
      exact inr_not_mem_glueSL _ hmem

theorem last_getElem {α : Type} {l : List α} {a : α} (h : l.getLast? = some a) (hl : 0 < l.length) :
    l[l.length - 1] = a := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
  exact Option.some.inj h

theorem emb_q0 (G : GlueGood mL mR) {p0 : D} {q0 : D'} (hp0 : (ccwArc mL).head? = some p0)
    (hq0 : mR.baSeg.head? = some q0) : embR mL mR q0 = Sum.inl p0 := by
  have := emb_ba G (lenQ_pos G)
  rw [head_getElem hq0 (lenQ_pos G), head_getElem hp0 (lenP_pos G)] at this
  exact this

theorem emb_alp_ql (G : GlueGood mL mR) {pl : D} {ql : D'} (hpl : (ccwArc mL).getLast? = some pl)
    (hql : mR.baSeg.getLast? = some ql) : embR mL mR (mR.alp ql) = Sum.inl (mL.alp pl) := by
  have hQ : mR.baSeg[mR.baSeg.length - 1]? = some ql := by
    rw [← List.getLast?_eq_getElem?]; exact hql
  have hP : (ccwArc mL)[mR.baSeg.length - 1]? = some pl := by
    rw [← G.hlen, ← List.getLast?_eq_getElem?]; exact hpl
  exact embR_aQ G hQ hP

theorem sigOn_SL_e0 (G : GlueGood mL mR) {p0 : D} {q0 : D'} {pl : D} {ql : D'}
    (hp0 : (ccwArc mL).head? = some p0) (hq0 : mR.baSeg.head? = some q0)
    (hpl : (ccwArc mL).getLast? = some pl) (hql : mR.baSeg.getLast? = some ql) :
    sigOn (glue mL mR) (glueSL mL mR) (Sum.inl (mL.sigInv (mL.alp pl))) = Sum.inl (mL.alp pl) := by
  have hpld : pl ∈ mL.dom := G.mem_domP (List.mem_of_getLast? hpl)
  have hqld : ql ∈ mR.dom := G.mem_domQ (List.mem_of_getLast? hql)
  have hapl : mL.alp pl ∈ mL.dom := G.hL.alp_mem hpld
  have hed : mL.sigInv (mL.alp pl) ∈ mL.dom := G.hL.sigInv_mem hapl
  have hse : mL.sig (mL.sigInv (mL.alp pl)) = mL.alp pl := G.hL.sig_sigInv hapl
  have hzd : (Sum.inl (mL.sigInv (mL.alp pl)) : D ⊕ D') ∈ (glue mL mR).dom :=
    mem_glue_dom.2 (Or.inl ⟨_, hed, rfl⟩)
  have hmemS : (Sum.inl (mL.alp pl) : D ⊕ D') ∈ glueSL mL mR := List.mem_map.2 ⟨_, hapl, rfl⟩
  have hsig := glueSig_e0 (G.e0_not_mem hpl) hpl hql
  by_cases hfix : mR.sig (mR.alp ql) = mR.alp ql
  · have hz : (glue mL mR).sig (Sum.inl (mL.sigInv (mL.alp pl))) = Sum.inl (mL.alp pl) := by
      show glueSig mL mR (Sum.inl (mL.sigInv (mL.alp pl))) = _
      rw [hsig]; simp [hfix, hse]
    rw [sigOn_eq_sig (glue_permOn_sig G) hzd (by rw [hz]; exact hmemS), hz]
  · have h0 := lenQ_pos G
    have e1 := last_getElem hql h0
    obtain ⟨n, hn, hn1, hn2⟩ := ret_R_end (mL := mL) G h0
    rw [e1] at hn1 hn2
    have hz : (glue mL mR).sig (Sum.inl (mL.sigInv (mL.alp pl))) =
        embR mL mR (mR.sig (mR.alp ql)) := by
      show glueSig mL mR (Sum.inl (mL.sigInv (mL.alp pl))) = _
      rw [hsig]; simp [hfix]
    have hemb := emb_q0 G hp0 hq0
    have hql' := emb_alp_ql G hpl hql
    have halq : mR.alp ql ≠ q0 := fun e =>
      G.alpQ (List.mem_of_getLast? hql) (e ▸ List.mem_of_mem_head? hq0)
    have hq : ∀ j, 1 < j → j ≤ n → mR.sig^[j] (mR.alp ql) ≠ q0 := by
      intro j hj1 hjn e
      rcases Nat.lt_or_ge j n with hlt | hge
      · have := hn2 j (by omega) hlt
        rw [e, hemb] at this
        exact absurd this (by simp)
      · have hjn' : j = n := by omega
        subst hjn'
        exact halq (hn1 ▸ e)
    obtain ⟨h1, h2⟩ := glue_sig_arc_iter G hp0 hq0 (G.hR.alp_mem hqld) hz hn hn2 hq
    refine sigOn_eq_of_first (glue_permOn_sig G) hzd hn ?_ hmemS ?_
    · rw [h1, hn1, hql']
    · intro j hj hjn hmem
      rw [h2 j hj hjn] at hmem
      exact inr_not_mem_glueSL _ hmem

theorem inl_mem_glueSL {x : D} (hx : x ∈ mL.dom) : (Sum.inl x : D ⊕ D') ∈ glueSL mL mR :=
  List.mem_map.2 ⟨x, hx, rfl⟩

/-- **The left restriction of the glued rotation is `σ_L`.** -/
theorem sigOn_SL (G : GlueGood mL mR) {x : D} (hx : x ∈ mL.dom) :
    sigOn (glue mL mR) (glueSL mL mR) (Sum.inl x) = Sum.inl (mL.sig x) := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have hzd : (Sum.inl x : D ⊕ D') ∈ (glue mL mR).dom := mem_glue_dom.2 (Or.inl ⟨_, hx, rfl⟩)
  by_cases hxP : x ∈ ccwArc mL
  · obtain ⟨i, hiP, hxi⟩ := List.getElem_of_mem hxP
    subst hxi
    have hi : i < mR.baSeg.length := G.hlen ▸ hiP
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have e := head_getElem hp0 hiP
      have := sigOn_SL_x1 G hp0 hq0
      rw [e]; exact this
    · have h1 := sigOn_SL_arc G hi hi0
      rw [h1]
      have := ccwArc_sig_succ G.hL (k := i - 1) (by omega)
      simp only [Nat.sub_add_cancel hi0] at this
      rw [this]
  · by_cases hxe : x = mL.sigInv (mL.alp pl)
    · subst hxe
      rw [sigOn_SL_e0 G hp0 hq0 hpl hql, G.hL.sig_sigInv (G.hL.alp_mem
        (G.mem_domP (List.mem_of_getLast? hpl)))]
    · have hz : (glue mL mR).sig (Sum.inl x) = Sum.inl (mL.sig x) := by
        show glueSig mL mR (Sum.inl x) = _
        exact glueSig_off hxP hxe hpl hql
      rw [sigOn_eq_sig (glue_permOn_sig G) hzd (by rw [hz]; exact inl_mem_glueSL (G.hL.sig_mem hx)),
        hz]

end SigL

section LVert

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {mL : MData D} {mR : MData D'}

/-- a dart of the left block: not on `P`, not `e0`, and its reverse is not on `P` -/
def LF (mL : MData D) (pl : D) (z : D) : Prop :=
  z ∉ ccwArc mL ∧ z ≠ mL.sigInv (mL.alp pl) ∧ mL.alp z ∉ ccwArc mL

theorem lT_ba (G : GlueGood mL mR) {u : D} (hu : u ∈ ccwArc mL) {a : ℕ}
    (ha : a ≤ (ccwArc mL).length) (hs : SameVtx mL u ((ccwArc mL).getD a mL.c2)) :
    ∃ h : a < (ccwArc mL).length, u = (ccwArc mL)[a] := by
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hu
  rw [← getD_eq_getElem (c := mL.c2) hb] at hs
  have := vd_inj G.hL G.gL hb.le ha hs
  subst this
  exact ⟨hb, rfl⟩

theorem lT_alp (G : GlueGood mL mR) {u : D} (hud : u ∈ mL.dom) (hu : mL.alp u ∈ ccwArc mL) {a : ℕ}
    (ha : a ≤ (ccwArc mL).length) (hs : SameVtx mL u ((ccwArc mL).getD a mL.c2)) :
    ∃ b, ∃ hb : b < (ccwArc mL).length, b + 1 = a ∧ u = mL.alp (ccwArc mL)[b] := by
  obtain ⟨b, hb, he⟩ := List.getElem_of_mem hu
  have hue : u = mL.alp (ccwArc mL)[b] := by rw [he, G.hL.alp_alp hud]
  have h1 := vd_succ G.gL hb
  rw [← hue] at h1
  have hVb : (ccwArc mL).getD (b + 1) mL.c2 ∈ mL.dom := vd_mem_dom G.hL G.gL (by omega)
  have hVa : (ccwArc mL).getD a mL.c2 ∈ mL.dom := vd_mem_dom G.hL G.gL ha
  have h2 := sameVtx_trans' G.hL hVb hud hVa (sameVtx_symm' G.hL hud hVb h1) hs
  exact ⟨b, hb, vd_inj G.hL G.gL (by omega) ha h2, hue⟩

/-- `e0` lies at the end vertex `x²` -/
theorem e0_sameVtx_end (G : GlueGood mL mR) {pl : D} (hpl : (ccwArc mL).getLast? = some pl) :
    SameVtx mL (mL.sigInv (mL.alp pl)) ((ccwArc mL).getD (ccwArc mL).length mL.c2) := by
  have hpld : pl ∈ mL.dom := G.mem_domP (List.mem_of_getLast? hpl)
  have hapl : mL.alp pl ∈ mL.dom := G.hL.alp_mem hpld
  have hed : mL.sigInv (mL.alp pl) ∈ mL.dom := G.hL.sigInv_mem hapl
  have h0 := lenP_pos G
  have h1 := vd_succ G.gL (k := (ccwArc mL).length - 1) (by omega)
  rw [show (ccwArc mL).length - 1 + 1 = (ccwArc mL).length by omega,
    last_getElem hpl h0] at h1
  have h2 : SameVtx mL (mL.sigInv (mL.alp pl)) (mL.alp pl) :=
    (sameVtx_iff G.hL.permOn_sig hed).2 ⟨1, by simpa using G.hL.sig_sigInv hapl⟩
  exact sameVtx_trans' G.hL hed hapl (vd_mem_dom G.hL G.gL le_rfl) h2 h1

theorem inl_mem_glueSR (G : GlueGood mL mR) {x : D} (hx : x ∈ mL.dom) :
    (Sum.inl x : D ⊕ D') ∈ glueSR mL mR ↔ x ∈ ccwArc mL ∨ mL.alp x ∈ ccwArc mL := by
  constructor
  · intro h
    obtain ⟨u, hu, hue⟩ := List.mem_map.1 h
    obtain ⟨i, hi⟩ := embR_eq_inl hue
    rcases hi with ⟨-, hP⟩ | ⟨-, p, hP, hw⟩
    · exact Or.inl (List.mem_of_getElem? hP)
    · right
      rw [hw, G.hL.alp_alp (G.mem_domP (List.mem_of_getElem? hP))]
      exact List.mem_of_getElem? hP
  · rintro (h | h)
    · obtain ⟨i, hiP, rfl⟩ := List.getElem_of_mem h
      have hi : i < mR.baSeg.length := G.hlen ▸ hiP
      exact List.mem_map.2 ⟨_, G.mem_domQ (List.getElem_mem hi), emb_ba G hi⟩
    · obtain ⟨i, hiP, he⟩ := List.getElem_of_mem h
      have hi : i < mR.baSeg.length := G.hlen ▸ hiP
      have hq := G.hR.alp_mem (G.mem_domQ (List.getElem_mem hi))
      refine List.mem_map.2 ⟨_, hq, ?_⟩
      rw [emb_alp_ba G hi, he, G.hL.alp_alp hx]

theorem LF_of_vertex (G : GlueGood mL mR) {pl : D} (hpl : (ccwArc mL).getLast? = some pl) {z : D}
    (hzd : z ∈ mL.dom) {a : ℕ} (ha : a ≤ (ccwArc mL).length)
    (hs : SameVtx mL z ((ccwArc mL).getD a mL.c2))
    (h1 : ∀ h : a < (ccwArc mL).length, z ≠ (ccwArc mL)[a])
    (h2 : ∀ b, ∀ hb : b < (ccwArc mL).length, b + 1 = a → z ≠ mL.alp (ccwArc mL)[b])
    (h3 : a = (ccwArc mL).length → z ≠ mL.sigInv (mL.alp pl)) : LF mL pl z := by
  refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨h, e⟩ := lT_ba G hz ha hs
    exact h1 h e
  · have h4 := e0_sameVtx_end G hpl
    rw [← hz] at h4
    have := vd_inj G.hL G.gL ha le_rfl
      (sameVtx_trans' G.hL (vd_mem_dom G.hL G.gL ha) hzd (vd_mem_dom G.hL G.gL le_rfl)
        (sameVtx_symm' G.hL hzd (vd_mem_dom G.hL G.gL ha) hs) h4)
    exact h3 this hz
  · obtain ⟨b, hb, hb1, e⟩ := lT_alp G hzd hz ha hs
    exact h2 b hb hb1 e

theorem sigOn_SR_chain (G : GlueGood mL mR) {pl : D} (hpl : (ccwArc mL).getLast? = some pl)
    {z0 : D ⊕ D'} (hz0 : z0 ∈ (glue mL mR).dom) {x0 y : D} (hx0 : x0 ∈ mL.dom)
    (hz : (glue mL mR).sig z0 = Sum.inl x0) {m : ℕ} (hxy : mL.sig^[m] x0 = y)
    (hmid : ∀ j < m, LF mL pl (mL.sig^[j] x0)) (hy : y ∈ ccwArc mL ∨ mL.alp y ∈ ccwArc mL) :
    sigOn (glue mL mR) (glueSR mL mR) z0 = Sum.inl y := by
  have hyd : y ∈ mL.dom := by
    rw [← hxy]; exact G.hL.permOn_sig.iterate_mem hx0 m
  have hiter : ∀ k ≤ m, (glue mL mR).sig^[k] (Sum.inl x0) = Sum.inl (mL.sig^[k] x0) := fun k hk =>
    glue_sig_iter_inl G hpl hx0 k (fun j hj => ⟨(hmid j (by omega)).1, (hmid j (by omega)).2.1⟩)
  refine sigOn_eq_of_first (glue_permOn_sig G) hz0 (Nat.succ_pos m) ?_
    ((inl_mem_glueSR G hyd).2 hy) ?_
  · rw [Function.iterate_succ_apply, hz, hiter m le_rfl, hxy]
  · intro j hj hjm hmem
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply, hz, hiter k (by omega)] at hmem
    have hkd : mL.sig^[k] x0 ∈ mL.dom := G.hL.permOn_sig.iterate_mem hx0 k
    have := (inl_mem_glueSR G hkd).1 hmem
    have hl := hmid k (by omega)
    rcases this with h | h
    · exact hl.1 h
    · exact hl.2.2 h

theorem sigOn_SR_exit_x1 (G : GlueGood mL mR) {p0 pl : D} (hp0 : (ccwArc mL).head? = some p0)
    (hpl : (ccwArc mL).getLast? = some pl) {z0 : D ⊕ D'} (hz0 : z0 ∈ (glue mL mR).dom)
    (hz : (glue mL mR).sig z0 = Sum.inl (mL.sig p0)) :
    sigOn (glue mL mR) (glueSR mL mR) z0 = Sum.inl p0 := by
  have hp0m : p0 ∈ ccwArc mL := List.mem_of_mem_head? hp0
  have hpd : p0 ∈ mL.dom := G.mem_domP hp0m
  have hsd : mL.sig p0 ∈ mL.dom := G.hL.sig_mem hpd
  have h0 := lenP_pos G
  have hV0 : (ccwArc mL).getD 0 mL.c2 = p0 := by
    rw [getD_eq_getElem h0, head_getElem hp0 h0]
  by_cases hfix : mL.sig p0 = p0
  · refine sigOn_SR_chain G hpl hz0 hsd hz (m := 0) (by simpa using hfix) (fun j hj => absurd hj (by omega))
      (Or.inl (hfix ▸ hp0m))
  · obtain ⟨p, hp, -, hper⟩ := G.hL.permOn_sig.exists_period hpd
    obtain ⟨n, hn, hn1, hn2⟩ := exists_first_return (f := mL.sig) ⟨p, hp, hper⟩
    have hn2' : 1 < n := by
      by_contra hle
      have : n = 1 := by omega
      subst this
      exact hfix hn1
    refine sigOn_SR_chain G hpl hz0 hsd hz (m := n - 1) ?_ ?_ (Or.inl hp0m)
    · rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega]; exact hn1
    · intro j hj
      rw [← Function.iterate_succ_apply]
      have hzd : mL.sig^[j.succ] p0 ∈ mL.dom := G.hL.permOn_sig.iterate_mem hpd _
      refine LF_of_vertex G hpl hzd (a := 0) (Nat.zero_le _) ?_ ?_ (fun b hb h => by omega)
        (fun h => by omega)
      · rw [hV0]
        exact sameVtx_symm' G.hL hpd hzd ((sameVtx_iff G.hL.permOn_sig hpd).2 ⟨_, rfl⟩)
      · intro h e
        rw [show (ccwArc mL)[0] = p0 from head_getElem hp0 h0] at e
        exact hn2 j.succ (by omega) (by omega) e

theorem ne_e0_of_vertex (G : GlueGood mL mR) {pl : D} (hpl : (ccwArc mL).getLast? = some pl) {z : D}
    (hzd : z ∈ mL.dom) {a : ℕ} (ha : a < (ccwArc mL).length)
    (hs : SameVtx mL z ((ccwArc mL).getD a mL.c2)) : z ≠ mL.sigInv (mL.alp pl) := by
  intro hz
  have h4 := e0_sameVtx_end G hpl
  rw [← hz] at h4
  have := vd_inj G.hL G.gL ha.le le_rfl
    (sameVtx_trans' G.hL (vd_mem_dom G.hL G.gL ha.le) hzd (vd_mem_dom G.hL G.gL le_rfl)
      (sameVtx_symm' G.hL hzd (vd_mem_dom G.hL G.gL ha.le) hs) h4)
  omega

theorem sig_e0 (G : GlueGood mL mR) {pl : D} {ql : D'} (hpl : (ccwArc mL).getLast? = some pl)
    (hql : mR.baSeg.getLast? = some ql) :
    (glue mL mR).sig (Sum.inl (mL.sigInv (mL.alp pl))) = embR mL mR (mR.sig (mR.alp ql)) := by
  have hpld : pl ∈ mL.dom := G.mem_domP (List.mem_of_getLast? hpl)
  have hapl : mL.alp pl ∈ mL.dom := G.hL.alp_mem hpld
  show glueSig mL mR (Sum.inl (mL.sigInv (mL.alp pl))) = _
  rw [glueSig_e0 (G.e0_not_mem hpl) hpl hql]
  by_cases hfix : mR.sig (mR.alp ql) = mR.alp ql
  · simp only [hfix, ↓reduceIte, G.hL.sig_sigInv hapl]
    exact (emb_alp_ql G hpl hql).symm
  · simp [hfix]

theorem sigOn_SR_arc (G : GlueGood mL mR) {pl : D} (hpl : (ccwArc mL).getLast? = some pl) {k : ℕ}
    (hk : k + 1 < (ccwArc mL).length) :
    sigOn (glue mL mR) (glueSR mL mR) (Sum.inl (mL.alp ((ccwArc mL)[k]'(by omega)))) =
      Sum.inl ((ccwArc mL)[k + 1]) := by
  obtain ⟨p0, pl', q0, ql, hp0, hpl', hq0, hql⟩ := G.exists_ends
  have hk0 : k < (ccwArc mL).length := by omega
  have hPd : (ccwArc mL)[k] ∈ mL.dom := G.mem_domP (List.getElem_mem hk0)
  have hxd : mL.alp (ccwArc mL)[k] ∈ mL.dom := G.hL.alp_mem hPd
  have hyd : (ccwArc mL)[k + 1] ∈ mL.dom := G.mem_domP (List.getElem_mem hk)
  have hv := vd_succ G.gL hk0
  rw [getD_eq_getElem hk] at hv
  have hxy : mL.alp (ccwArc mL)[k] ≠ (ccwArc mL)[k + 1] := fun e =>
    G.alpP (List.getElem_mem hk0) (e ▸ List.getElem_mem hk)
  have hex : ∃ j, mL.sig^[j] (mL.alp (ccwArc mL)[k]) = (ccwArc mL)[k + 1] :=
    (sameVtx_iff G.hL.permOn_sig hxd).1 hv
  obtain ⟨n, hn, hn1, hn2⟩ := exists_first_hit hxy hex
  have hxV : SameVtx mL (mL.alp (ccwArc mL)[k]) ((ccwArc mL).getD (k + 1) mL.c2) := by
    rw [getD_eq_getElem hk]; exact hv
  have hxP : mL.alp (ccwArc mL)[k] ∉ ccwArc mL := G.alpP (List.getElem_mem hk0)
  have hxe : mL.alp (ccwArc mL)[k] ≠ mL.sigInv (mL.alp pl) :=
    ne_e0_of_vertex G hpl hxd hk hxV
  have hz : (glue mL mR).sig (Sum.inl (mL.alp (ccwArc mL)[k])) =
      Sum.inl (mL.sig (mL.alp (ccwArc mL)[k])) := by
    exact glueSig_off hxP hxe hpl hql
  have hzd : (Sum.inl (mL.alp (ccwArc mL)[k]) : D ⊕ D') ∈ (glue mL mR).dom :=
    mem_glue_dom.2 (Or.inl ⟨_, hxd, rfl⟩)
  refine sigOn_SR_chain G hpl hzd (G.hL.sig_mem hxd) hz (m := n - 1) ?_ ?_ (Or.inl (List.getElem_mem hk))
  · rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega]; exact hn1
  · intro j hj
    rw [← Function.iterate_succ_apply]
    have hzd' : mL.sig^[j.succ] (mL.alp (ccwArc mL)[k]) ∈ mL.dom :=
      G.hL.permOn_sig.iterate_mem hxd _
    refine LF_of_vertex G hpl hzd' (a := k + 1) hk.le ?_ ?_ ?_ (fun h => by omega)
    · exact sameVtx_trans' G.hL hzd' hxd (vd_mem_dom G.hL G.gL hk.le)
        (sameVtx_symm' G.hL hxd hzd' ((sameVtx_iff G.hL.permOn_sig hxd).2 ⟨_, rfl⟩)) hxV
    · intro h e; exact (hn2 j.succ (by omega) (by omega)).1 e
    · intro b hb hb1 e
      have : b = k := by omega
      subst this
      exact (hn2 j.succ (by omega) (by omega)).2 e

theorem sigOn_SR_end (G : GlueGood mL mR) {pl : D} {ql : D'} (hpl : (ccwArc mL).getLast? = some pl)
    (hql : mR.baSeg.getLast? = some ql) :
    sigOn (glue mL mR) (glueSR mL mR) (Sum.inl (mL.alp pl)) = embR mL mR (mR.sig (mR.alp ql)) := by
  have hpld : pl ∈ mL.dom := G.mem_domP (List.mem_of_getLast? hpl)
  have hqld : ql ∈ mR.dom := G.mem_domQ (List.mem_of_getLast? hql)
  have hapl : mL.alp pl ∈ mL.dom := G.hL.alp_mem hpld
  have hed : mL.sigInv (mL.alp pl) ∈ mL.dom := G.hL.sigInv_mem hapl
  have hzd : (Sum.inl (mL.alp pl) : D ⊕ D') ∈ (glue mL mR).dom :=
    mem_glue_dom.2 (Or.inl ⟨_, hapl, rfl⟩)
  have hmemS : embR mL mR (mR.sig (mR.alp ql)) ∈ glueSR mL mR :=
    List.mem_map.2 ⟨_, G.hR.sig_mem (G.hR.alp_mem hqld), rfl⟩
  have hse := sig_e0 G hpl hql
  by_cases heq : mL.alp pl = mL.sigInv (mL.alp pl)
  · have hz : (glue mL mR).sig (Sum.inl (mL.alp pl)) = embR mL mR (mR.sig (mR.alp ql)) := by
      rw [heq]; exact hse
    rw [sigOn_eq_sig (glue_permOn_sig G) hzd (by rw [hz]; exact hmemS), hz]
  · have h0 := lenP_pos G
    have hv := vd_succ G.gL (k := (ccwArc mL).length - 1) (by omega)
    rw [show (ccwArc mL).length - 1 + 1 = (ccwArc mL).length by omega,
      last_getElem hpl h0] at hv
    have hxV := hv
    have hexs := e0_sameVtx_end G hpl
    have hex : ∃ j, mL.sig^[j] (mL.alp pl) = mL.sigInv (mL.alp pl) :=
      (sameVtx_iff G.hL.permOn_sig hapl).1
        (sameVtx_trans' G.hL hapl (vd_mem_dom G.hL G.gL le_rfl) hed hv
          (sameVtx_symm' G.hL hed (vd_mem_dom G.hL G.gL le_rfl) hexs))
    obtain ⟨n, hn, hn1, hn2⟩ := exists_first_hit heq hex
    have hxP : mL.alp pl ∉ ccwArc mL := G.alpP (List.mem_of_getLast? hpl)
    have hLF : ∀ j, 0 < j → j < n → LF mL pl (mL.sig^[j] (mL.alp pl)) := by
      intro j hj hjn
      have hzd' : mL.sig^[j] (mL.alp pl) ∈ mL.dom := G.hL.permOn_sig.iterate_mem hapl j
      refine LF_of_vertex G hpl hzd' (a := (ccwArc mL).length) le_rfl ?_ ?_ ?_ ?_
      · exact sameVtx_trans' G.hL hzd' hapl (vd_mem_dom G.hL G.gL le_rfl)
          (sameVtx_symm' G.hL hapl hzd' ((sameVtx_iff G.hL.permOn_sig hapl).2 ⟨_, rfl⟩)) hv
      · intro h; omega
      · intro b hb hb1 e
        have : b = (ccwArc mL).length - 1 := by omega
        subst this
        rw [last_getElem hpl h0] at e
        exact (hn2 j hj hjn).2 e
      · intro _ e; exact (hn2 j hj hjn).1 e
    have hiter : (glue mL mR).sig^[n] (Sum.inl (mL.alp pl)) = Sum.inl (mL.sigInv (mL.alp pl)) := by
      rw [glue_sig_iter_inl G hpl hapl n (fun j hj => ?_), hn1]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact ⟨hxP, heq⟩
      · exact ⟨(hLF j hj0 hj).1, (hLF j hj0 hj).2.1⟩
    have hiter' : ∀ j, j < n → (glue mL mR).sig^[j] (Sum.inl (mL.alp pl)) =
        Sum.inl (mL.sig^[j] (mL.alp pl)) := fun j hj =>
      glue_sig_iter_inl G hpl hapl j (fun i hi => by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact ⟨hxP, heq⟩
        · exact ⟨(hLF i hi0 (by omega)).1, (hLF i hi0 (by omega)).2.1⟩)
    refine sigOn_eq_of_first (glue_permOn_sig G) hzd (Nat.succ_pos n) ?_ hmemS ?_
    · rw [Function.iterate_succ_apply', hiter, hse]
    · intro j hj hjn hmem
      rcases Nat.lt_or_ge j n with hlt | hge
      · rw [hiter' j hlt] at hmem
        have hjd : mL.sig^[j] (mL.alp pl) ∈ mL.dom := G.hL.permOn_sig.iterate_mem hapl j
        rcases (inl_mem_glueSR G hjd).1 hmem with h | h
        · exact (hLF j hj hlt).1 h
        · exact (hLF j hj hlt).2.2 h
      · have hj' : j = n := by omega
        subst hj'
        rw [hiter] at hmem
        rcases (inl_mem_glueSR G hed).1 hmem with h | h
        · exact G.e0_not_mem hpl h
        · obtain ⟨b, hb, hb1, e⟩ := lT_alp G hed h le_rfl (e0_sameVtx_end G hpl)
          have : b = (ccwArc mL).length - 1 := by omega
          subst this
          rw [last_getElem hpl h0] at e
          exact heq e.symm

end LVert

section SigR

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem embR_mem_glueSR {u : D'} (hu : u ∈ mR.dom) : embR mL mR u ∈ glueSR mL mR :=
  List.mem_map.2 ⟨u, hu, rfl⟩

/-- **The right restriction of the glued rotation is `σ_R`.** -/
theorem sigOn_SR (G : GlueGood mL mR) {u : D'} (hu : u ∈ mR.dom) :
    sigOn (glue mL mR) (glueSR mL mR) (embR mL mR u) = embR mL mR (mR.sig u) := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have hsu : embR mL mR (mR.sig u) ∈ glueSR mL mR := embR_mem_glueSR (G.hR.sig_mem hu)
  have hzd := embR_mem_dom G hu
  by_cases hub : u ∈ mR.baSeg
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hub
    have hiP : i < (ccwArc mL).length := G.hlen ▸ hi
    have hsig := glueSig_arc (mR := mR) G.nodupP (List.getElem?_eq_getElem hiP)
      (List.getElem?_eq_getElem hi)
    rw [emb_ba G hi] at hzd ⊢
    by_cases hc : i = 0 ∧ mR.sig mR.baSeg[i] = mR.baSeg[i]
    · obtain ⟨rfl, hfix⟩ := hc
      have hz : (glue mL mR).sig (Sum.inl ((ccwArc mL)[0]'hiP)) =
          Sum.inl (mL.sig ((ccwArc mL)[0]'hiP)) := by
        show glueSig mL mR (Sum.inl ((ccwArc mL)[0]'hiP)) = _
        rw [hsig]; simp [hfix]
      have e1 := head_getElem hp0 hiP
      have e2 := head_getElem hq0 hi
      have hzd0 : (Sum.inl p0 : D ⊕ D') ∈ (glue mL mR).dom := by rw [← e1]; exact hzd
      have hz0 : (glue mL mR).sig (Sum.inl p0) = Sum.inl (mL.sig p0) := by rw [← e1]; exact hz
      have := sigOn_SR_exit_x1 G hp0 hpl hzd0 hz0
      rw [e1, this, hfix, e2, emb_q0 G hp0 hq0]
    · have hz : (glue mL mR).sig (Sum.inl ((ccwArc mL)[i]'hiP)) =
          embR mL mR (mR.sig mR.baSeg[i]) := by
        show glueSig mL mR (Sum.inl ((ccwArc mL)[i]'hiP)) = _
        rw [hsig]; simp only [hc, if_false]
      rw [sigOn_eq_sig (glue_permOn_sig G) hzd (by rw [hz]; exact hsu), hz]
  · by_cases hab : mR.alp u ∈ mR.baSeg
    · obtain ⟨k, hk, he⟩ := List.getElem_of_mem hab
      have hu' : u = mR.alp mR.baSeg[k] := by rw [he, G.hR.alp_alp hu]
      subst hu'
      have hkP : k < (ccwArc mL).length := G.hlen ▸ hk
      rw [emb_alp_ba G hk] at hzd ⊢
      by_cases hlast : k + 1 < mR.baSeg.length
      · rw [baSeg_sig_alp G.hR hlast, emb_ba G hlast]
        exact sigOn_SR_arc G hpl (G.hlen ▸ hlast)
      · have hk' : k = mR.baSeg.length - 1 := by omega
        have hk'' : k = (ccwArc mL).length - 1 := by rw [G.hlen]; exact hk'
        have hQ : mR.baSeg[k]? = some ql := by rw [hk', ← List.getLast?_eq_getElem?]; exact hql
        have hP : (ccwArc mL)[k]? = some pl := by rw [hk'', ← List.getLast?_eq_getElem?]; exact hpl
        have eQ : mR.baSeg[k] = ql := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hQ)
        have eP : (ccwArc mL)[k] = pl := Option.some.inj ((List.getElem?_eq_getElem hkP).symm.trans hP)
        have := sigOn_SR_end G hpl hql
        rw [eP, eQ]
        exact this
    · have he := embR_rest hub hab (mL := mL)
      have hsig := glueSig_inr (mL := mL) (mR := mR) u hp0 hq0
      rw [he] at hzd ⊢
      by_cases hc : mR.sig u = q0
      · have hz : (glue mL mR).sig (Sum.inr u) = Sum.inl (mL.sig p0) := by
          show glueSig mL mR (Sum.inr u) = _
          rw [hsig]; simp [hc]
        rw [sigOn_SR_exit_x1 G hp0 hpl hzd hz, hc, emb_q0 G hp0 hq0]
      · have hz : (glue mL mR).sig (Sum.inr u) = embR mL mR (mR.sig u) := by
          show glueSig mL mR (Sum.inr u) = _
          rw [hsig]; simp [hc]
        rw [sigOn_eq_sig (glue_permOn_sig G) hzd (by rw [hz]; exact hsu), hz]

end SigR

section Iso

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {mL : MData D} {mR : MData D'}

/-- the partial inverse of `Sum.inl` -/
def unl (mL : MData D) (_mR : MData D') : D ⊕ D' → D := Sum.elim id (fun _ => mL.c1)

open Classical in
/-- the partial inverse of `embR` -/
noncomputable def unemb (mL : MData D) (mR : MData D') (z : D ⊕ D') : D' :=
  if h : ∃ u ∈ mR.dom, embR mL mR u = z then h.choose else mR.c1

theorem unemb_embR (G : GlueGood mL mR) {u : D'} (hu : u ∈ mR.dom) :
    unemb mL mR (embR mL mR u) = u := by
  have h : ∃ u' ∈ mR.dom, embR mL mR u' = embR mL mR u := ⟨u, hu, rfl⟩
  unfold unemb
  simp only [h, dite_true]
  obtain ⟨hd, he⟩ := h.choose_spec
  exact embR_inj G hd hu he

theorem glue_alp_embR (G : GlueGood mL mR) {u : D'} (hu : u ∈ mR.dom) :
    (glue mL mR).alp (embR mL mR u) = embR mL mR (mR.alp u) := by
  by_cases hub : u ∈ mR.baSeg
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hub
    rw [emb_ba G hi, emb_alp_ba G hi]; rfl
  · by_cases hab : mR.alp u ∈ mR.baSeg
    · obtain ⟨k, hk, he⟩ := List.getElem_of_mem hab
      have hu' : u = mR.alp mR.baSeg[k] := by rw [he, G.hR.alp_alp hu]
      subst hu'
      rw [emb_alp_ba G hk, G.hR.alp_alp (G.mem_domQ (List.getElem_mem hk)), emb_ba G hk]
      show Sum.inl (mL.alp (mL.alp _)) = _
      rw [G.hL.alp_alp (G.mem_domP (List.getElem_mem _))]
    · rw [embR_rest hub hab]; rfl

/-- **`injCutL (glue mL mR) SL ≅ mL`** (unmarked isomorphism, the partial inverse of `Sum.inl`). -/
theorem glue_iso_left (G : GlueGood mL mR) :
    MData.IsUnmarkedIso (unl mL mR)
      (restrict (glue mL mR) (glueSL mL mR) (glue mL mR).tree (bd (glue mL mR) 0)
        (sigOn (glue mL mR) (glueSL mL mR)
          ((glue mL mR).alp (bd (glue mL mR) ((glue mL mR).baSeg.length - 1))))
        (glue mL mR).baSeg.length) mL := by
  have hbl := glue_baSeg G
  have h0 : 0 < mL.baSeg.length := by
    have := lenP_pos G
    exact List.length_pos_iff.2 (gg_ba_ne G)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact hx
  · intro z hz w hw e
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
    exact congrArg Sum.inl e
  · intro x hx
    exact ⟨Sum.inl x, List.mem_map.2 ⟨x, hx, rfl⟩, rfl⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    refine ⟨rfl, ?_, rfl⟩
    exact congrArg (unl mL mR) (sigOn_SL G hx)
  · rfl
  · rw [hbl, List.length_map]
    have hbd : bd (glue mL mR) (mL.baSeg.length - 1) = Sum.inl mL.baSeg[mL.baSeg.length - 1] :=
      glue_phi_iter_ba G (by omega)
    have hb : mL.baSeg[mL.baSeg.length - 1] ∈ mL.dom :=
      G.hL.baSeg_subset_dom (List.getElem_mem (by omega))
    rw [hbd]
    show unl mL mR (sigOn (glue mL mR) (glueSL mL mR) (Sum.inl (mL.alp _))) = _
    rw [sigOn_SL G (G.hL.alp_mem hb)]
    exact baSeg_sig_alp_last G.hL (by omega)

/-- the path `P` in the glue -/
abbrev glueP (mL : MData D) (_mR : MData D') : List (D ⊕ D') := (ccwArc mL).map Sum.inl

theorem qd_glue_cut {i : ℕ} (G : GlueGood mL mR) (hi : i < (ccwArc mL).length) :
    qd (glue mL mR) (glueP mL mR) i = Sum.inl ((ccwArc mL)[i]) := by
  unfold qd
  rw [getD_eq_getElem (by simpa using hi), List.getElem_map]

theorem trR_iff (G : GlueGood mL mR) {trR : D ⊕ D' → Bool}
    (htr : ∀ d ∈ glueSR mL mR, trR d = true ↔
      ((glue mL mR).tree d = true ∨ d ∈ glueP mL mR ∨
        (glue mL mR).alp d ∈ glueP mL mR))
    {u : D'} (hu : u ∈ mR.dom) : trR (embR mL mR u) = mR.tree u := by
  have hSR := embR_mem_glueSR (mL := mL) hu
  rw [Bool.eq_iff_iff, htr _ hSR]
  by_cases hnr : embR mL mR u = Sum.inr u
  · obtain ⟨-, hub, hab⟩ := embR_eq_inr G hu hnr
    have hae := embR_alp_rest G hu hnr
    have halp : (glue mL mR).alp (Sum.inr u) = Sum.inr (mR.alp u) := by
      rw [← hnr, glue_alp_embR G hu, hae]
    rw [hnr, halp]
    constructor
    · rintro (h | h | h)
      · exact h
      · obtain ⟨x, -, hx⟩ := List.mem_map.1 h; cases hx
      · obtain ⟨x, -, hx⟩ := List.mem_map.1 h; cases hx
    · intro h; exact Or.inl h
  · have hT := (emb_ne_inr_iff G hu).1 hnr
    have htree : mR.tree u = true := by
      rcases hT with h | h
      · exact G.hR.tree_baSeg _ h
      · have := G.hR.tree_baSeg _ h
        exact (Recon.tree_alp mR G.hR hu).symm.trans this
    refine ⟨fun _ => htree, fun _ => ?_⟩
    obtain ⟨x, hx⟩ : ∃ x, embR mL mR u = Sum.inl x := by
      rcases h : embR mL mR u with x | y
      · exact ⟨x, rfl⟩
      · exact absurd (embR_eq_inr_left h ▸ h) hnr
    have hxm : (Sum.inl x : D ⊕ D') ∈ glueSR mL mR := hx ▸ hSR
    have hxd : x ∈ mL.dom := by
      have := embR_mem_dom G hu
      rw [hx] at this
      rcases mem_glue_dom.1 this with ⟨y, hy, hyx⟩ | ⟨d, -, -, hd⟩
      · cases hyx; exact hy
      · cases hd
    rcases (inl_mem_glueSR G hxd).1 hxm with h | h
    · rw [hx]; exact Or.inr (Or.inl (List.mem_map.2 ⟨x, h, rfl⟩))
    · rw [hx]
      refine Or.inr (Or.inr (List.mem_map.2 ⟨mL.alp x, h, rfl⟩))

/-- **`injCutR (glue mL mR) Pg SR trR ≅ mR`** (unmarked isomorphism, the partial inverse of `embR`). -/
theorem glue_iso_right (G : GlueGood mL mR) {trR : D ⊕ D' → Bool}
    (htr : ∀ d ∈ glueSR mL mR, trR d = true ↔
      ((glue mL mR).tree d = true ∨ d ∈ glueP mL mR ∨
        (glue mL mR).alp d ∈ glueP mL mR)) :
    MData.IsUnmarkedIso (unemb mL mR)
      (restrict (glue mL mR) (glueSR mL mR) trR
        (qd (glue mL mR) (glueP mL mR) 0)
        (sigOn (glue mL mR) (glueSR mL mR) ((glue mL mR).alp
          (qd (glue mL mR) (glueP mL mR) ((glueP mL mR).length - 1))))
        (glueP mL mR).length) mR := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have h0 := lenP_pos G
  have hQ0 := lenQ_pos G
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
    show unemb mL mR (embR mL mR u) ∈ mR.dom
    rw [unemb_embR G hu]; exact hu
  · intro z hz w hw e
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    rw [unemb_embR G hu, unemb_embR G hv] at e
    rw [e]
  · intro u hu
    exact ⟨embR mL mR u, embR_mem_glueSR hu, unemb_embR G hu⟩
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
    refine ⟨?_, ?_, ?_⟩
    · show unemb mL mR ((glue mL mR).alp (embR mL mR u)) = _
      rw [glue_alp_embR G hu, unemb_embR G (G.hR.alp_mem hu), unemb_embR G hu]
    · show unemb mL mR (sigOn (glue mL mR) (glueSR mL mR) (embR mL mR u)) = _
      rw [sigOn_SR G hu, unemb_embR G (G.hR.sig_mem hu), unemb_embR G hu]
    · show mR.tree (unemb mL mR (embR mL mR u)) = trR (embR mL mR u)
      rw [unemb_embR G hu, trR_iff G htr hu]
  · show unemb mL mR (qd (glue mL mR) (glueP mL mR) 0) = mR.c1
    rw [qd_glue_cut G h0]
    have e := head_getElem hp0 h0
    have e2 := head_getElem hq0 hQ0
    rw [e, ← emb_q0 G hp0 hq0, unemb_embR G (G.mem_domQ (List.mem_of_mem_head? hq0))]
    exact baSeg_head G.hR hq0
  · show unemb mL mR (sigOn (glue mL mR) (glueSR mL mR) ((glue mL mR).alp
      (qd (glue mL mR) (glueP mL mR) ((glueP mL mR).length - 1)))) = mR.c2
    have hl : (glueP mL mR : List (D ⊕ D')).length - 1 < (ccwArc mL).length := by
      simp; omega
    rw [qd_glue_cut G (by simp; omega)]
    simp only [List.length_map]
    rw [last_getElem hpl h0]
    show unemb mL mR (sigOn (glue mL mR) (glueSR mL mR) (Sum.inl (mL.alp pl))) = _
    rw [sigOn_SR_end G hpl hql, unemb_embR G (G.hR.sig_mem (G.hR.alp_mem
      (G.mem_domQ (List.mem_of_getLast? hql))))]
    have hk := baSeg_sig_alp_last G.hR (k := mR.baSeg.length - 1) (by omega)
    rw [last_getElem hql hQ0] at hk
    exact hk

end Iso

end DirectedUST.Mullin.GM
