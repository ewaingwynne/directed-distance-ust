module

public import DirectedUST.Internal.Lemma219.CutMullinPack
public import DirectedUST.Internal.Lemma219.CutMullinSplit

/-!
# The conjuncts of `MData.IsMullin` for the two pieces of a generic geodesic cut (packet LG14, part 6)

`IsCut.left_isMullin`, `IsCut.right_isMullin`, `IsCut.cut_isMullin_gen`: for a Mullin datum `m`, a
directed geodesic `P` and the dart lists `SL`, `SR` of the left and right sets, the restrictions
`m^L` (marks: first dart of `ba`, `σ̂_L(α̂ b_ℓ)`, `ℓ`) and `m^R` (marks: first dart of `P`,
`σ̂_R(α̂ p_s)`, `s`) satisfy all 14 conjuncts, given the tree statements of Lemma 2.16.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

variable {D : Type} [DecidableEq D]

section Inst

variable {m : MData D} {h : m.IsMullin} {P SL SR : List D}

theorem vt_sigOn_gen (h : m.IsMullin) {S : List D} (hS : S ⊆ m.dom) {z : D} (hz : z ∈ S) :
    vt h (sigOn m S z) = vt h z := by
  obtain ⟨k, hk, -, -⟩ := sigOn_spec h.permOn_sig (hS hz) (meets_of_mem h.permOn_sig (hS hz) hz)
  rw [hk]
  exact vt_iterate_sig h (hS hz) (k + 1)

variable (hc : IsCut h P SL SR)
include hc

namespace IsCut

/-- a half edge is not in the left set, and (the face of a half edge is the external face) it is in
the right set -/
theorem half_aux {d : D} (hd : d ∈ m.dom) (hh : m.alp d = d) :
    ¬ (d ∈ m.baSeg ++ P ∨ m.alp d ∈ m.baSeg ++ P) ∧ fc h d ∈ RFaces h (m.baSeg ++ P) := by
  refine ⟨?_, ?_⟩
  · rw [hh]
    have key : d ∉ m.baSeg ++ P := by
      intro hI
      rcases List.mem_append.1 hI with hb | hp
      · exact h.alp_ne_of_tree hd (h.tree_baSeg d hb) hh
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        rw [← qd_eq_getElem m hi] at hh
        exact alp_qd_ne h hc.path hi hh
    exact fun hI => key (or_self_iff.1 hI)
  · have hrest : d ∈ m.restSeg := h.2.2.2.2.2.2.2.2.2.2.2.2.1 d hd hh
    exact FReach.seed (by rw [Set.mem_singleton_iff]; exact fc_restSeg h hrest)

theorem half_not_SL {d : D} (hd : d ∈ m.dom) (hh : m.alp d = d) : d ∉ SL := by
  intro hL
  obtain ⟨-, hl⟩ := (hc.memL _).1 hL
  obtain ⟨h1, h2⟩ := hc.half_aux hd hh
  rcases hl with h3 | h3 | h3
  · exact h1 (Or.inl h3)
  · exact h1 (Or.inr h3)
  · exact h3 h2

theorem half_mem_SR {d : D} (hd : d ∈ m.dom) (hh : m.alp d = d) : d ∈ SR := by
  obtain ⟨h1, h2⟩ := hc.half_aux hd hh
  exact (hc.memR _).2 ⟨hd, Or.inr (Or.inr ⟨h1, h2⟩)⟩

/-- **The left piece is a Mullin datum** (given the Euler relation and the tree statements). -/
theorem left_isMullin (trL : D → Bool) (htrL : ∀ d ∈ SL, trL d = m.tree d)
    (heul : ((restrict m SL trL (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
        m.baSeg.length).orbCount (restrict m SL trL (bd m 0)
          (sigOn m SL (m.alp (bd m (m.baSeg.length - 1)))) m.baSeg.length).sig : ℤ) -
      (((restrict m SL trL (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
        m.baSeg.length).dom.filter fun d =>
        (restrict m SL trL (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
          m.baSeg.length).alp d ≠ d).length / 2 : ℕ) +
      (restrict m SL trL (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
        m.baSeg.length).orbCount (restrict m SL trL (bd m 0)
          (sigOn m SL (m.alp (bd m (m.baSeg.length - 1)))) m.baSeg.length).phi = 2)
    (hT : Lemma216Concl (restrict m SL trL (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
        m.baSeg.length)) :
    (restrict m SL trL (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
        m.baSeg.length).IsMullin := by
  have hpos := baSeg_length_pos h hc.path hc.simple hc.ne
  have hbaS : ∀ j < m.baSeg.length, bd m j ∈ SL := fun j hj =>
    (hc.memL _).2 ⟨bd_mem_dom h j, Or.inl (List.mem_append.2 (Or.inl (bd_mem_baSeg h hj)))⟩
  have hbinj : ∀ i < m.baSeg.length, ∀ j < m.baSeg.length, bd m i = bd m j → i = j :=
    fun i hi j hj e => uv_inj h hi.le hj.le (congrArg (vt h) e)
  have hstep : ∀ j, j + 1 < m.baSeg.length →
      sigOn m SL (m.alp (bd m j)) = bd m (j + 1) := by
    intro j hj
    rw [bd_succ_eq]
    exact sigOn_eq_sig h.permOn_sig (h.alp_mem (bd_mem_dom h j)) (by
      rw [← bd_succ_eq]; exact hbaS _ hj)
  have hc2 : ∀ j < m.baSeg.length, bd m j ≠ sigOn m SL (m.alp (bd m (m.baSeg.length - 1))) := by
    intro j hj e
    have hl : m.baSeg.length - 1 < m.baSeg.length := by omega
    have h1 := vt_sigOn_gen h hc.subL (hc.alpL _ (hbaS _ hl))
    rw [← e, vt_alp_bd, Nat.sub_add_cancel hpos] at h1
    exact absurd (uv_inj h hj.le le_rfl h1) (by omega)
  obtain ⟨hba, horb, hlt, hlast, hnot⟩ := restrict_boundary m h hc.subL hc.alpL trL
    m.baSeg.length (bd m) (L := m.baSeg.length) hpos hbaS hbinj hstep hc2
  have hB : (List.range m.baSeg.length).map (bd m) = m.baSeg := (baSeg_eq_map h).symm
  have hdomba : ∀ d ∈ m.baSeg, d ∈ m.dom := fun d hd => h.baSeg_subset_dom hd
  have hbaSL : ∀ d ∈ m.baSeg, d ∈ SL := fun d hd =>
    (hc.memL _).2 ⟨hdomba d hd, Or.inl (List.mem_append.2 (Or.inl hd))⟩
  have hbl := baSeg_getLast? h hpos
  refine restrict_isMullin_of m h hc.subL hc.alpL hc.ndL trL (bd m 0) _ m.baSeg.length m.baSeg
    (bd m (m.baSeg.length - 1)) heul hT (hba.trans hB) hbl horb (hbaS 0 hpos)
    (sigOn_mem_aux h.permOn_sig hc.subL (hc.alpL _ (hbaS _ (by omega)))) ?_ ?_ hbaSL ?_ le_rfl ?_
  · intro d hd
    rw [htrL d (hbaSL d hd)]
    exact h.tree_baSeg d hd
  · intro d hd ht
    rw [htrL d hd] at ht
    rw [htrL _ (hc.alpL d hd)]
    exact h.tree_alp (hc.subL hd) ht
  · have hk := h.2.2.2.2.2.2.2.2.2.2.1
    rw [hbl] at hk
    have hsub : ∀ x ∈ m.baSeg ++ [m.alp (bd m (m.baSeg.length - 1))], x ∈ m.dom := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hdomba x hx
      · rw [List.mem_singleton] at hx; subst hx; exact h.alp_mem (bd_mem_dom h _)
    have e : (m.baSeg.map (m.orbKey m.sig) ++ [m.orbKey m.sig (m.alp (bd m (m.baSeg.length - 1)))]) =
        (m.baSeg ++ [m.alp (bd m (m.baSeg.length - 1))]).map (m.orbKey m.sig) := by simp
    simp only [] at hk
    rw [e, ck_nodup_map_iff _ (m.orbKey m.sig) (vt h)
      (fun x hx y hy => ck_orbKey_iff_vt h (hsub x hx) (hsub y hy))] at hk
    exact hk
  · intro d hdS hh
    exact absurd hdS (hc.half_not_SL (hc.subL hdS) hh)

/-- **The right piece is a Mullin datum** (given the Euler relation, the tree statements and the
cut package). -/
theorem right_isMullin (trR : D → Bool)
    (htrR : ∀ d ∈ SR, trR d = true ↔ (m.tree d = true ∨ d ∈ P ∨ m.alp d ∈ P))
    (hcs : CutSplit m SL SR P.length m.c1)
    (heul : ((restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1)))) P.length).orbCount (restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1)))) P.length).sig : ℤ) -
      (((restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1)))) P.length).dom.filter fun d => (restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1)))) P.length).alp d ≠ d).length / 2 : ℕ) + (restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1)))) P.length).orbCount (restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1)))) P.length).phi = 2)
    (hT : Lemma216Concl (restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1)))) P.length)) : (restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1)))) P.length).IsMullin := by
  have hn : 0 < P.length := List.length_pos_iff.2 hc.ne
  have hPS : ∀ d ∈ P, d ∈ SR := fun d hd =>
    (hc.memR _).2 ⟨hc.P_sub_dom hd, Or.inl hd⟩
  have hbaS : ∀ j < P.length, qd m P j ∈ SR := fun j hj => hPS _ (qd_mem m hj)
  have hbinj : ∀ i < P.length, ∀ j < P.length, qd m P i = qd m P j → i = j := by
    intro i hi j hj e
    have := congrArg (vt h) e
    rw [← pv_lt h hi, ← pv_lt h hj] at this
    exact pv_inj h hc.ne hc.simple hi.le hj.le this
  have hstep : ∀ j, j + 1 < P.length →
      sigOn m SR (m.alp (qd m P j)) = qd m P (j + 1) := fun j hj => sigOn_alp_qd_right hc hj
  have hc2 : ∀ j < P.length, qd m P j ≠ sigOn m SR (m.alp (qd m P (P.length - 1))) := by
    intro j hj e
    have hl : P.length - 1 < P.length := by omega
    have h1 := vt_sigOn_gen h hc.subR (hc.alpR _ (hbaS _ hl))
    rw [← e, ← pv_lt h hj, ← pv_n h hc.ne] at h1
    exact absurd (pv_inj h hc.ne hc.simple hj.le le_rfl h1) (by omega)
  obtain ⟨hba, horb, hlt, hlast, hnot⟩ := restrict_boundary m h hc.subR hc.alpR trR
    P.length (qd m P) (L := P.length) hn hbaS hbinj hstep hc2
  have hB : (List.range P.length).map (qd m P) = P := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [qd_eq_getElem m h2]
  have hbl : P.getLast? = some (qd m P (P.length - 1)) := by
    rw [List.getLast?_eq_some_getLast hc.ne]
    exact congrArg some (getLast?_eq_qd (List.getLast?_eq_some_getLast hc.ne))
  have hp := permOn_phi_restrict m h hc.subR hc.alpR trR (qd m P 0)
    (sigOn m SR (m.alp (qd m P (P.length - 1)))) P.length
  refine restrict_isMullin_of m h hc.subR hc.alpR hc.ndR trR (qd m P 0) _ P.length P
    (qd m P (P.length - 1)) heul hT (hba.trans hB) hbl horb (hbaS 0 hn)
    (sigOn_mem_aux h.permOn_sig hc.subR (hc.alpR _ (hbaS _ (by omega)))) ?_ ?_ hPS ?_ le_rfl ?_
  · intro d hd
    exact (htrR d (hPS d hd)).2 (Or.inr (Or.inl hd))
  · intro d hd ht
    rcases (htrR d hd).1 ht with h1 | h1 | h1
    · exact (htrR _ (hc.alpR d hd)).2 (Or.inl (h.tree_alp (hc.subR hd) h1))
    · exact (htrR _ (hc.alpR d hd)).2 (Or.inr (Or.inr (by rw [h.alp_alp (hc.subR hd)]; exact h1)))
    · exact (htrR _ (hc.alpR d hd)).2 (Or.inr (Or.inl h1))
  · have hs := hc.simple
    unfold PSimple at hs
    rw [hbl] at hs
    simpa using hs
  · intro d hdS hh
    have hdd := hc.subR hdS
    have hrest : d ∈ m.restSeg := h.2.2.2.2.2.2.2.2.2.2.2.2.1 d hdd hh
    have hrem : FaceRem m m.c1 SR d :=
      Or.inl ((ck_phi_iff_fc h h.c1_mem hdd).2 (fc_restSeg h hrest).symm)
    obtain ⟨r, hrS, -, hall⟩ := hcs.remR
    obtain ⟨hq0S, hq0rem⟩ := hc.remR0
    have hr0 := hall _ hq0S hq0rem
    have hrd := hall d hdS hrem
    have hreach : OrbReach (restrict m SR trR (qd m P 0)
        (sigOn m SR (m.alp (qd m P (P.length - 1)))) P.length).phi (qd m P 0) d :=
      orbReach_trans (hp.reach_symm hrS hr0) hrd
    refine mem_restSeg_of_orbit (m := restrict m SR trR (qd m P 0)
        (sigOn m SR (m.alp (qd m P (P.length - 1)))) P.length) hp hq0S hlt hlast hnot hreach ?_
    rw [hba, hB]
    intro hdP
    exact hc.alp_P_not_mem hdP (by rw [hh]; exact hdP)

/-- **Both pieces of a generic geodesic cut are Mullin data.** -/
theorem cut_isMullin_gen (trL trR : D → Bool) (htrL : ∀ d ∈ SL, trL d = m.tree d)
    (htrR : ∀ d ∈ SR, trR d = true ↔ (m.tree d = true ∨ d ∈ P ∨ m.alp d ∈ P))
    (hTL : Lemma216Concl (restrict m SL trL (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1)))) m.baSeg.length)) (hTR : Lemma216Concl (restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1)))) P.length)) : (restrict m SL trL (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1)))) m.baSeg.length).IsMullin ∧ (restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1)))) P.length).IsMullin := by
  have hcs := hc.cutSplit trL trR (bd m 0) _ (qd m P 0) _ m.baSeg.length P.length hTL.2.2.2 hTR.2.2.2
  obtain ⟨e1, e2⟩ := isMullin_euler_of_add h hcs rfl rfl hTL.2.2.2 hTR.2.2.2
  exact ⟨hc.left_isMullin trL htrL e1 hTL, hc.right_isMullin trR htrR hcs e2 hTR⟩

end IsCut

end Inst

end DirectedUST.Internal
