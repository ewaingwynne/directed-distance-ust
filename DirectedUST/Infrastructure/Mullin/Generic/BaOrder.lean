module

public import DirectedUST.Infrastructure.Mullin.Generic.TreeContour

/-!
# The darts of `ba` occur in the contour in the order of `ba` (packet C2-C, part 4)

The arc `ba = [b_0, …, b_{L-1}]` is a simple path of the tree `T` (the vertices `vt b_s`,
`s ≤ L`, are distinct); the contour crosses each edge `{b_s, α b_s}` exactly once, from the side of
`c1`, so it meets `b_0, …, b_{L-1}` in this order (`ba_pos_lt`).  `contour_filter_ba` is the
resulting list identity.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST Equiv

variable {D : Type} [DecidableEq D] {m : MData D}

/-! ### A list lemma -/

theorem idxOf_eq_of_pos {c : List D} (hc : c.Nodup) {p : ℕ} {a : D} (hp : c[p]? = some a) :
    c.idxOf a = p := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  exact hc.idxOf_getElem p hlt

theorem filter_eq_of_idx_order {c l : List D} (hc : c.Nodup) (P : D → Prop) [DecidablePred P]
    (hmem : ∀ a, a ∈ l ↔ a ∈ c ∧ P a)
    (hord : l.Pairwise fun a b => c.idxOf a < c.idxOf b) :
    c.filter (fun x => decide (P x)) = l := by
  have hc' : c.Pairwise (fun a b => c.idxOf a < c.idxOf b) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hc.idxOf_getElem i hi, hc.idxOf_getElem j hj]
    exact hij
  have hf := hc'.filter (fun x => decide (P x))
  have hnd : l.Nodup := hord.imp (fun {a b} h (e : a = b) => by subst e; exact lt_irrefl _ h)
  have hperm : (c.filter fun x => decide (P x)).Perm l := by
    rw [List.perm_ext_iff_of_nodup (hc.filter _) hnd]
    intro a
    rw [List.mem_filter, hmem a]
    simp
  exact hperm.eq_of_pairwise (fun a _ b _ h1 h2 => by omega) hf hord

/-! ### The arc `ba` as a simple path -/

theorem ba_key_inj (h : m.IsMullin) {L : ℕ} (hL : m.baSeg = iterList m.phi L m.c1)
    {s s' : ℕ} (hs : s ≤ L) (hs' : s' ≤ L)
    (hk : m.orbKey m.sig (m.phi^[s] m.c1) = m.orbKey m.sig (m.phi^[s'] m.c1)) : s = s' := by
  have hlen : m.baSeg.length = L := by rw [hL, length_iterList]
  have hnd := h.baSeg_keys_nodup
  by_cases hL0 : L = 0
  · omega
  · have hlast : m.baSeg.getLast? = some (m.phi^[L - 1] m.c1) := by
      rw [List.getLast?_eq_getElem?, hlen, hL, getElem?_iterList]
      simp only [show L - 1 < L by omega, ↓reduceIte]
    rw [hlast] at hnd
    simp only at hnd
    set l := m.baSeg.map (m.orbKey m.sig) ++ [m.orbKey m.sig (m.alp (m.phi^[L - 1] m.c1))] with hl
    have hllen : l.length = L + 1 := by simp [hl, hlen]
    have hbd : ∀ j, m.phi^[j] m.c1 ∈ m.dom := fun j => h.permOn_phi.iterate_mem h.c1_mem j
    have hLs : m.phi^[L] m.c1 = m.sig (m.alp (m.phi^[L - 1] m.c1)) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, Function.iterate_succ_apply']
      rfl
    have hent : ∀ s ≤ L, l[s]? = some (m.orbKey m.sig (m.phi^[s] m.c1)) := by
      intro s hs
      by_cases hsL : s < L
      · rw [hl, List.getElem?_append_left (by simp [hlen]; omega), List.getElem?_map, hL,
          getElem?_iterList]
        simp [hsL]
      · have hsL' : s = L := by omega
        rw [hsL', hl, List.getElem?_append_right (by simp [hlen])]
        simp only [List.length_map, hlen, Nat.sub_self, List.getElem?_cons_zero]
        congr 1
        rw [(orbKey_eq_iff h.nodup h.permOn_sig (h.alp_mem (hbd (L - 1))) (hbd L)).2]
        exact ⟨1, hLs.symm⟩
    have : s = s' := (List.Nodup.getElem?_inj (by omega : s < l.length) hnd).mp
      (by rw [hent s hs, hent s' hs', hk])
    exact this

theorem phi_dom (h : m.IsMullin) (j : ℕ) : m.phi^[j] m.c1 ∈ m.dom :=
  h.permOn_phi.iterate_mem h.c1_mem j

theorem ba_vt_inj (h : m.IsMullin) {L : ℕ} (hL : m.baSeg = iterList m.phi L m.c1)
    {s s' : ℕ} (hs : s ≤ L) (hs' : s' ≤ L)
    (hv : vt h (m.phi^[s] m.c1) = vt h (m.phi^[s'] m.c1)) : s = s' :=
  ba_key_inj h hL hs hs'
    ((orbKey_eq_iff h.nodup h.permOn_sig (phi_dom h s) (phi_dom h s')).2
      ((vt_eq_iff h (phi_dom h s) (phi_dom h s')).1 hv))

theorem vt_phi (h : m.IsMullin) {x : D} (hx : x ∈ m.dom) : vt h (m.phi x) = vt h (m.alp x) :=
  vt_sig h (h.alp_mem hx)

theorem alp_ba_ne (h : m.IsMullin) {L : ℕ} (hL : m.baSeg = iterList m.phi L m.c1) {j s : ℕ}
    (hj : j < L) (hs : s < L) : m.alp (m.phi^[j] m.c1) ≠ m.phi^[s] m.c1 := by
  intro e
  have e' : m.alp (m.phi^[s] m.c1) = m.phi^[j] m.c1 := by
    rw [← e, h.alp_alp (phi_dom h j)]
  have h1 : s = j + 1 := by
    apply ba_vt_inj h hL (by omega) (by omega)
    rw [← e, Function.iterate_succ_apply', vt_phi h (phi_dom h j)]
  have h2 : j = s + 1 := by
    apply ba_vt_inj h hL (by omega) (by omega)
    rw [← e', Function.iterate_succ_apply', vt_phi h (phi_dom h s)]
  omega

theorem ba_mem_contour (h : m.IsMullin) {L : ℕ} (hL : m.baSeg = iterList m.phi L m.c1) {j : ℕ}
    (hj : j < L) : m.phi^[j] m.c1 ∈ m.contour := by
  rw [IsMullin.mem_contour_iff h (phi_dom h j)]
  intro hmem
  obtain ⟨b, hb, e⟩ := List.mem_map.1 hmem
  rw [hL] at hb
  obtain ⟨s, hs, rfl⟩ := mem_iterList.1 hb
  exact alp_ba_ne h hL hs hj e

theorem alp_ba_not_mem_contour (h : m.IsMullin) {b : D} (hb : b ∈ m.baSeg) :
    m.alp b ∉ m.contour := by
  rw [IsMullin.mem_contour_iff h (h.alp_mem (h.baSeg_subset_dom hb))]
  exact fun hn => hn (List.mem_map.2 ⟨b, hb, rfl⟩)

theorem rch_ba_path_from (h : m.IsMullin) (e : Sym2 (Vtx h)) {L : ℕ}
    (hL : m.baSeg = iterList m.phi L m.c1) {a : ℕ}
    (hav : ∀ s, a ≤ s → s < L →
      s(vt h (m.phi^[s] m.c1), vt h (m.alp (m.phi^[s] m.c1))) ≠ e) :
    ∀ s, a ≤ s → s ≤ L →
      Rch (treeGraph h) e (vt h (m.phi^[a] m.c1)) (vt h (m.phi^[s] m.c1)) := by
  intro s has
  induction s, has using Nat.le_induction with
  | base => intro _; exact rch_refl _ _
  | succ s has ih =>
    intro hs
    have hb : m.phi^[s] m.c1 ∈ m.baSeg := by
      rw [hL]; exact mem_iterList.2 ⟨s, by omega, rfl⟩
    have hS : m.phi^[s] m.c1 ∈ trS m :=
      mem_trS.2 ⟨phi_dom h s, h.tree_baSeg _ hb⟩
    refine rch_trans (ih (by omega)) ?_
    rw [Function.iterate_succ_apply', vt_phi h (phi_dom h s)]
    exact rch_of_adj (adj_of_trS h hS) (hav s has (by omega))

theorem ba_pos_lt (h : m.IsMullin) {L : ℕ} (hL : m.baSeg = iterList m.phi L m.c1)
    {j j' p p' : ℕ} (hjj : j < j') (hj' : j' < L) (hp : p < m.contour.length)
    (_hp' : p' < m.contour.length) (ep : ctrX m p = m.phi^[j] m.c1)
    (ep' : ctrX m p' = m.phi^[j'] m.c1) : p < p' := by
  by_contra hnot
  have hpp' : p' ≤ p := by omega
  have hjL : j < L := by omega
  have hbj : m.phi^[j] m.c1 ∈ m.baSeg := by
    rw [hL]; exact mem_iterList.2 ⟨j, hjL, rfl⟩
  have ht : m.tree (ctrX m p) = true := by rw [ep]; exact h.tree_baSeg _ hbj
  have hxi := mem_trS.2 ⟨ctrX_mem h p, ht⟩
  have hadj := adj_of_trS h hxi
  rw [← wv_succ_tree h ht] at hadj
  have hother : ∀ r, r < m.contour.length → s(wv h r, wv h (r + 1)) = s(wv h p, wv h (p + 1)) →
      r = p := by
    intro r hr hE
    rcases tree_E_eq h ht hE with e | e
    · exact ctrX_inj h hr hp e
    · exfalso
      apply alp_ba_not_mem_contour h hbj
      rw [← ep, ← e]
      exact List.mem_iff_getElem?.2 ⟨r, (contour_eq_some h).2 ⟨hr, rfl⟩⟩
  obtain ⟨hA, -, hD⟩ := one_cross (tree_facts h).1.isAcyclic (w := wv h)
    (n := m.contour.length) (fun t _ => tree_step h t) hp hadj hother
  have h1 := hA p' hpp'
  have hav : ∀ s, j + 1 ≤ s → s < L →
      s(vt h (m.phi^[s] m.c1), vt h (m.alp (m.phi^[s] m.c1))) ≠ s(wv h p, wv h (p + 1)) := by
    intro s hs hsL hE
    rw [wv_E_tree h ht, ep] at hE
    have hsb : m.phi^[s] m.c1 ∈ m.baSeg := by
      rw [hL]; exact mem_iterList.2 ⟨s, hsL, rfl⟩
    have hsS := mem_trS.2 ⟨phi_dom h s, h.tree_baSeg _ hsb⟩
    rcases (tree_facts h).2.2 _ (ep ▸ hxi) _ hsS hE.symm with e | e
    · have := ba_vt_inj h hL (by omega : s ≤ L) (by omega : j ≤ L) (by rw [e])
      omega
    · exact alp_ba_ne h hL hjL hsL e.symm
  have h2 := rch_ba_path_from h _ hL hav j' (by omega) (by omega)
  have h3 : wv h (p + 1) = vt h (m.phi^[j + 1] m.c1) := by
    rw [wv_succ_tree h ht, ep, Function.iterate_succ_apply', vt_phi h (phi_dom h j)]
  have h4 : wv h p' = vt h (m.phi^[j'] m.c1) := by
    show vt h (ctrX m p') = _
    rw [ep']
  rw [h4] at h1
  rw [← h3] at h2
  exact hD (rch_trans h1 (rch_symm h2))

theorem contour_filter_ba (h : m.IsMullin) :
    m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg := by
  obtain ⟨L, hL', -, hL, -⟩ := ba_spec h
  have hlen : m.baSeg.length = L := hL'.symm
  have hbi : ∀ i (hi : i < m.baSeg.length), m.baSeg[i] = m.phi^[i] m.c1 := by
    intro i hi
    have := getElem?_iterList m.phi L m.c1 i
    rw [← hL, List.getElem?_eq_getElem hi] at this
    have hiL : i < L := by omega
    simpa [hiL] using this
  have hpos : ∀ i, i < L → ∃ p, p < m.contour.length ∧ m.contour[p]? = some (m.phi^[i] m.c1) := by
    intro i hi
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 (ba_mem_contour h hL hi)
    exact ⟨p, ((contour_eq_some h).1 hp).1, hp⟩
  refine filter_eq_of_idx_order (IsMullin.contour_nodup h) (fun x => x ∈ m.baSeg) (fun a => ?_) ?_
  · constructor
    · intro ha
      refine ⟨?_, ha⟩
      have ha' := ha
      rw [hL] at ha'
      obtain ⟨j, hj, rfl⟩ := mem_iterList.1 ha'
      exact ba_mem_contour h hL hj
    · exact fun ha => ha.2
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hbi i hi, hbi j hj]
    obtain ⟨p, hpn, hp⟩ := hpos i (by omega)
    obtain ⟨p', hpn', hp'⟩ := hpos j (by omega)
    rw [idxOf_eq_of_pos (IsMullin.contour_nodup h) hp, idxOf_eq_of_pos (IsMullin.contour_nodup h) hp']
    exact ba_pos_lt h hL hij (by omega) hpn hpn' ((contour_eq_some h).1 hp).2
      ((contour_eq_some h).1 hp').2

end DirectedUST.Mullin
