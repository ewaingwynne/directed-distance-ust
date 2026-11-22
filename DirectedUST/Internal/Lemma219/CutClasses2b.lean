module

public import DirectedUST.Internal.Lemma219.CutClasses2

/-!
# Uniqueness of the geodesic of the left restriction (packet LG16b, part 3, generic form)

* `IsCut.eq_of_left_geodesic`: a path `Q` of arrows of a set `G` (no reverse of a member of `G` is in
  `G`), lying in the left set and as long as `P`, equals `P`, provided `P` is the leftmost path in
  the sector sense (`p_{i+1}` is the first `G`-arrow after `σ α̂ p_i`, `p_0` the first one at `c¹`):
  the first place where `Q` leaves `P` is a left dart before `p_i` in the orbit of `lStart i`
  (`left_orbit`), hence an earlier `G`-arrow.
* `IsCut.left_path_of_left`, `IsCut.left_isPath12`, `IsCut.left_geometry`: paths of `m^L` are paths
  of `m`; `P` is a path of `m^L`; `ccwArc m^L = P` is a directed geodesic of `m^L`, and the unique
  one.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

variable {D : Type} [DecidableEq D] {m : MData D}

namespace IsCut

variable {h : m.IsMullin} {P SL SR : List D} (hc : IsCut h P SL SR)
include hc

/-- **Uniqueness of the geodesic of the left restriction** (generic form).  If `G` is a set of
arrows containing no reverse of a member, `P` is the leftmost path in the sector sense
(`hsec`, `hsec0`: `p_{i+1}` is the first arrow of `G` after `σ α̂ p_i`, `p_0` the first one at
`c¹`), then every other path `Q` of the same length through arrows of `G` and left darts equals
`P`. -/
theorem eq_of_left_geodesic (G : List D) (hrev : ∀ a ∈ G, m.alp a ∉ G)
    (hsec : ∀ i, i + 1 < P.length →
      firstOn m G (m.sig (m.alp (qd m P i))) = some (qd m P (i + 1)))
    (hsec0 : firstOn m G (bd m 0) = some (qd m P 0)) {Q : List D} (hQ : IsPath12 m Q)
    (hQL : ∀ a ∈ Q, a ∈ SL) (hGQ : ∀ a ∈ Q, a ∈ G) (hlen : Q.length = P.length) : Q = P := by
  classical
  by_contra hne
  have hex : ∃ i, qd m Q i ≠ qd m P i := by
    by_contra hall
    push Not at hall
    refine hne (List.ext_getElem hlen fun i h1 h2 => ?_)
    rw [← qd_eq_getElem m h1, ← qd_eq_getElem m h2]
    exact hall i
  set i := Nat.find hex with hidef
  have hdiff : qd m Q i ≠ qd m P i := Nat.find_spec hex
  have hbefore : ∀ j, j < i → qd m Q j = qd m P j := fun j hj => by
    have := Nat.find_min hex hj
    push Not at this
    exact this
  have hin : i < P.length := by
    by_contra hge
    apply hdiff
    simp only [qd, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : P.length ≤ i),
      List.getElem?_eq_none (by omega : Q.length ≤ i)]
  have hiQ : i < Q.length := hlen ▸ hin
  set z := qd m Q i with hz
  have hzQ : z ∈ Q := qd_mem m hiQ
  have hzd : z ∈ m.dom := qd_dom hQ hiQ
  have hvz : vt h z = pv h P i := by
    rcases Nat.eq_zero_or_pos i with hi0 | hi1
    · rw [hi0, pv_zero h hc.path hc.ne]
      have hh : qd m Q 0 ∈ Q.head? := by
        rw [Option.mem_def, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        exact congrArg some (qd_eq_getElem m (by omega)).symm
      have := hQ.2.1 _ hh
      rw [hz, hi0]
      exact ((sameVtx_iff_vt h h.c1_mem (qd_dom hQ (by omega))).1 this).symm
    · obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hs := hQ.1.2 j (by omega)
      have e1 : qd m Q j = Q[j] := qd_eq_getElem m (by omega)
      have e2 : z = Q[j + 1] := by rw [hz, hj]; exact qd_eq_getElem m (by omega)
      rw [← e2, ← e1, hbefore j (by omega)] at hs
      rw [(sameVtx_iff_vt h (h.alp_mem (qd_dom hc.path (by omega))) hzd).1 hs |>.symm, hj,
        pv_succ h hc.path (by omega)]
  have hzL : z ∈ SL := hQL z hzQ
  have hz1 : 1 ≤ i → z ≠ m.alp (qd m P (i - 1)) := by
    intro hi1 hzeq
    rw [← hbefore (i - 1) (by omega)] at hzeq
    exact hrev _ (hGQ _ (qd_mem m (by omega))) (hzeq ▸ hGQ z hzQ)
  obtain ⟨e, he, hnot⟩ := hc.left_orbit hin hzL hvz hdiff hz1
  have hfo : firstOn m G (lStart m P i) = some (qd m P i) := by
    unfold lStart
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte] at hsec0 ⊢
      exact hsec0
    · simp only [hi0, ↓reduceIte]
      have := hsec (i - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at this
  have hζd : lStart m P i ∈ m.dom := by
    unfold lStart
    split_ifs
    · exact bd_mem_dom h 0
    · exact h.sig_mem (alp_qd_dom h hc.path (by omega))
  obtain ⟨-, k, hk, hmin⟩ := (firstOn_eq_some_iff h.permOn_sig hζd).1 hfo
  by_cases hek : e < k
  · exact hmin e hek (he ▸ hGQ z hzQ)
  · exact hnot k (by omega) hk

/-- every directed path of the left restriction is a path of `m` -/
theorem left_path_of_left
    (h' : (restrict m SL m.tree (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
      m.baSeg.length).IsMullin) {Q : List D}
    (hQ : IsPath12 (restrict m SL m.tree (bd m 0)
      (sigOn m SL (m.alp (bd m (m.baSeg.length - 1)))) m.baSeg.length) Q) : IsPath12 m Q := by
  have hpos := baSeg_length_pos h hc.path hc.simple hc.ne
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
  exact isPath12_of_restrict h hc.subL hc.alpL _ hc.bd_zero_mem_SL hc2S hori hv1 hv2 hQ

/-- `P` is a directed path of the left restriction -/
theorem left_isPath12 (hsg : m.sig (m.alp (bd m (m.baSeg.length - 1))) ∈ SR)
    (h' : (restrict m SL m.tree (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
      m.baSeg.length).IsMullin) :
    IsPath12 (restrict m SL m.tree (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
      m.baSeg.length) P := by
  have hn : 0 < P.length := List.length_pos_iff.2 hc.ne
  have hc2 := hc.sigOn_left_end hsg
  have hPS : ∀ x ∈ P, x ∈ SL := fun x hx => hc.P_mem_SL hx
  have hvt : ∀ {x y : D}, x ∈ SL → y ∈ SL → SameVtx m x y →
      SameVtx (restrict m SL m.tree (bd m 0)
        (sigOn m SL (m.alp (bd m (m.baSeg.length - 1)))) m.baSeg.length) x y := by
    intro x y hx hy hxy
    exact (sameVtx_restrict_vt h hc.subL _ _ _ _ hx hy).2
      ((sameVtx_iff_vt h (hc.subL hx) (hc.subL hy)).1 hxy)
  refine ⟨⟨fun x hx => (hc.orient_left h' x (hPS x hx)).2 (hc.path.1.1 x hx), fun i hi => ?_⟩,
    fun x hx => ?_, fun y hy => ?_, fun h0 => absurd h0 hc.ne⟩
  · exact hvt (hc.alpL _ (hPS _ (List.getElem_mem (by omega)))) (hPS _ (List.getElem_mem hi))
      (hc.path.1.2 i hi)
  · exact hvt (hc.bd_zero_mem_SL) (hPS x (List.mem_of_mem_head? hx)) (hc.path.2.1 x hx)
  · have hy' : y = qd m P (P.length - 1) := getLast?_eq_qd hy
    change SameVtx _ (m.alp y) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
    rw [hc2, hy']
    exact (sameVtx_restrict_vt h hc.subL _ _ _ _ (hc.alp_P_mem_SL (qd_mem m (by omega)))
      (hc.alp_P_mem_SL (qd_mem m (by omega)))).2 rfl

/-- **Geometry of the left restriction** (generic form): `ccwArc m^L = P`, it is a directed
geodesic of `m^L` of length `|P|`, and it is the unique one. -/
theorem left_geometry (hgeo : IsGeo12 m P) (hsg : m.sig (m.alp (bd m (m.baSeg.length - 1))) ∈ SR)
    (h' : (restrict m SL m.tree (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
      m.baSeg.length).IsMullin)
    (G : List D) (hrev : ∀ a ∈ G, m.alp a ∉ G)
    (hsec : ∀ i, i + 1 < P.length →
      firstOn m G (m.sig (m.alp (qd m P i))) = some (qd m P (i + 1)))
    (hsec0 : firstOn m G (bd m 0) = some (qd m P 0))
    (hGQ : ∀ Q, IsGeo12 m Q → ∀ a ∈ Q, a ∈ G) :
    ccwArc (restrict m SL m.tree (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
      m.baSeg.length) = P ∧
    IsGeo12 (restrict m SL m.tree (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
      m.baSeg.length) P ∧
    (∀ Q, IsGeo12 (restrict m SL m.tree (bd m 0)
      (sigOn m SL (m.alp (bd m (m.baSeg.length - 1)))) m.baSeg.length) Q → Q = P) := by
  have hpath := hc.left_isPath12 hsg h'
  refine ⟨hc.left_ccwArc hsg _, ⟨hpath, fun Q' hQ' => hc.left_path_ge hgeo h' hQ'⟩, ?_⟩
  intro Q hQ
  have hl1 : Q.length ≤ P.length := hQ.2 P hpath
  have hl2 : P.length ≤ Q.length := hc.left_path_ge hgeo h' hQ.1
  have hQm : IsPath12 m Q := hc.left_path_of_left h' hQ.1
  have hQg : IsGeo12 m Q := ⟨hQm, fun Q' hQ' => le_trans (le_of_eq (by omega)) (hgeo.2 Q' hQ')⟩
  exact hc.eq_of_left_geodesic G hrev hsec hsec0 hQm (fun a ha => by
    have := mem_dom_of_mem_orient (hQ.1.1.1 a ha)
    simpa using this) (hGQ Q hQg) (by omega)

end IsCut

end DirectedUST.Internal
