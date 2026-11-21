module

public import DirectedUST.Infrastructure.Mullin.Generic.DualTree
public import DirectedUST.Infrastructure.Mullin.Generic.TreeGraph

/-!
# The contour as a walk on the tree `T` (packet C2-C, part 3)

The contour state `x_t` sits at the vertex `vt x_t` (the `sig`-cycle of `x_t`): a tree step moves
along the tree edge `{x_t, α x_t}`, a non-tree step stays at the vertex.  By the counting lemma
`edge_inj` (`T` is a tree with `V - 1` edges) distinct tree edges are distinct edges of the graph
`treeGraph h`, so the contour is a walk on a tree crossing each edge outside `ba` exactly twice,
hence nested (`tpair_nested`), and the darts of `ba` are never met inside such a pair
(`tpair_no_ba`).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST Equiv

variable {D : Type} [DecidableEq D] {m : MData D}

/-- The vertex of a dart (a junk vertex outside `dom`). -/
noncomputable def vt (h : m.IsMullin) (x : D) : Vtx h :=
  if hx : x ∈ m.dom then vtx h ⟨x, hx⟩ else vtx h ⟨m.c1, h.c1_mem⟩

theorem vt_eq_iff (h : m.IsMullin) {x y : D} (hx : x ∈ m.dom) (hy : y ∈ m.dom) :
    vt h x = vt h y ↔ ∃ k, m.sig^[k] x = y := by
  simp only [vt, hx, hy, dite_true, vtx]
  rw [Quotient.eq]
  exact h.permOn_sig.sameCycle_toPerm_iff ⟨x, hx⟩ ⟨y, hy⟩

theorem vt_sig (h : m.IsMullin) {x : D} (hx : x ∈ m.dom) : vt h (m.sig x) = vt h x := by
  symm
  rw [vt_eq_iff h hx (h.sig_mem hx)]
  exact ⟨1, rfl⟩

theorem vt_sigInv (h : m.IsMullin) {x : D} (hx : x ∈ m.dom) : vt h (m.sigInv x) = vt h x := by
  have := vt_sig h (h.sigInv_mem hx)
  rw [h.sig_sigInv hx] at this
  exact this.symm

/-- The tree darts. -/
def trS (m : MData D) : Finset D := m.dom.toFinset.filter fun d => m.tree d = true

theorem mem_trS {d : D} : d ∈ trS m ↔ d ∈ m.dom ∧ m.tree d = true := by simp [trS]

theorem alp_mem_trS (h : m.IsMullin) {d : D} (hd : d ∈ trS m) : m.alp d ∈ trS m := by
  rw [mem_trS] at hd ⊢
  exact ⟨h.alp_mem hd.1, h.tree_alp hd.1 hd.2⟩

theorem treeAdj_iff (h : m.IsMullin) (u v : Vtx h) :
    treeAdj h u v ↔ ∃ a ∈ trS m, vt h a = u ∧ vt h (m.alp a) = v := by
  constructor
  · rintro ⟨a, ht, rfl, rfl⟩
    refine ⟨a.1, mem_trS.2 ⟨a.2, ht⟩, ?_, ?_⟩
    · simp [vt, a.2]
    · simp [vt, h.alp_mem a.2]
  · rintro ⟨a, ha, rfl, rfl⟩
    obtain ⟨hd, ht⟩ := mem_trS.1 ha
    refine ⟨⟨a, hd⟩, ht, ?_, ?_⟩
    · simp [vt, hd]
    · simp [vt, h.alp_mem hd]

theorem tree_facts (h : m.IsMullin) :
    (treeGraph h).IsTree ∧ (∀ a ∈ trS m, vt h a ≠ vt h (m.alp a)) ∧
      (∀ a ∈ trS m, ∀ b ∈ trS m, s(vt h a, vt h (m.alp a)) = s(vt h b, vt h (m.alp b)) →
        b = a ∨ b = m.alp a) := by
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_transversal h (fun d => m.tree d = true)
    (fun d hd ht => ⟨h.tree_alp hd ht, h.alp_ne_of_tree hd ht⟩)
  have hV : Nat.card (Vtx h) = m.orbCount m.sig :=
    (orbCount_eq_cycCount h.nodup h.permOn_sig).symm
  have h5 := h.card_tree
  have hlen := even_length_filter_tree h
  obtain ⟨c, hc⟩ := hlen
  refine edge_inj m.alp (vt h) (trS m) A (fun a ha => h.alp_alp (mem_trS.1 ha).1)
    ?_ (treeGraph h) (fun u v => ?_) (treeGraph_connected h) ?_
  · intro b hb
    obtain ⟨hd, ht⟩ := mem_trS.1 hb
    obtain ⟨a, ha, e⟩ := hA2 b hd ht
    exact ⟨a, ha, e⟩
  · rw [treeGraph, SimpleGraph.fromRel_adj]
    simp only [treeAdj_iff]
  · rw [hV]
    have e : (m.dom.filter fun d => decide (m.tree d = true)).length =
        (m.dom.filter fun d => m.tree d).length := rfl
    omega

theorem adj_of_trS (h : m.IsMullin) {a : D} (ha : a ∈ trS m) :
    (treeGraph h).Adj (vt h a) (vt h (m.alp a)) := by
  rw [treeGraph, SimpleGraph.fromRel_adj]
  exact ⟨(tree_facts h).2.1 a ha, Or.inl ((treeAdj_iff h _ _).2 ⟨a, ha, rfl, rfl⟩)⟩

/-! ### The walk of vertices -/

/-- The vertex of the `t`-th contour state. -/
noncomputable def wv (h : m.IsMullin) (t : ℕ) : Vtx h := vt h (ctrX m t)

theorem wv_zero (h : m.IsMullin) : wv h 0 = vt h m.c1 := by
  unfold wv; rw [ctrX_zero, vt_sigInv h h.c1_mem]

theorem wv_succ_tree (h : m.IsMullin) {t : ℕ} (ht : m.tree (ctrX m t) = true) :
    wv h (t + 1) = vt h (m.alp (ctrX m t)) := by
  unfold wv; rw [ctrX_succ_tree h ht, vt_sigInv h (h.alp_mem (ctrX_mem h t))]

theorem wv_succ_nt (h : m.IsMullin) {t : ℕ} (ht : m.tree (ctrX m t) = false) :
    wv h (t + 1) = wv h t := by
  unfold wv; rw [ctrX_succ_nt h ht, vt_sigInv h (ctrX_mem h t)]

theorem tree_step (h : m.IsMullin) (t : ℕ) :
    wv h t = wv h (t + 1) ∨ (treeGraph h).Adj (wv h t) (wv h (t + 1)) := by
  by_cases ht : m.tree (ctrX m t) = true
  · right
    rw [wv_succ_tree h ht]
    exact adj_of_trS h (mem_trS.2 ⟨ctrX_mem h t, ht⟩)
  · left
    exact (wv_succ_nt h (by simpa using ht)).symm

theorem wv_E_tree (h : m.IsMullin) {t : ℕ} (ht : m.tree (ctrX m t) = true) :
    s(wv h t, wv h (t + 1)) = s(vt h (ctrX m t), vt h (m.alp (ctrX m t))) := by
  rw [wv_succ_tree h ht]; rfl

theorem tree_E_eq (h : m.IsMullin) {i r : ℕ} (hi : m.tree (ctrX m i) = true)
    (hE : s(wv h r, wv h (r + 1)) = s(wv h i, wv h (i + 1))) :
    ctrX m r = ctrX m i ∨ ctrX m r = m.alp (ctrX m i) := by
  have hxi := mem_trS.2 ⟨ctrX_mem h i, hi⟩
  by_cases hr : m.tree (ctrX m r) = true
  · have hxr := mem_trS.2 ⟨ctrX_mem h r, hr⟩
    rw [wv_E_tree h hr, wv_E_tree h hi] at hE
    have := (tree_facts h).2.2 _ hxi _ hxr hE.symm
    rcases this with e | e
    · left; exact e
    · right; exact e
  · exfalso
    rw [← wv_succ_nt h (by simpa using hr)] at hE
    have hadj := adj_of_trS h hxi
    rw [← wv_succ_tree h hi] at hadj
    rcases Sym2.eq_iff.1 hE with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hadj.ne (h1.symm.trans h2)
    · exact hadj.ne (h2.symm.trans h1)

/-! ### Non-crossing of the tree pairs -/

theorem tpair_data (h : m.IsMullin) {i j : ℕ} (hp : TPair m i j) :
    i < j ∧ j < m.contour.length ∧ m.tree (ctrX m i) = true ∧ ctrX m j = m.alp (ctrX m i) ∧
      ctrX m i ∉ m.baSeg ∧ m.alp (ctrX m i) ∉ m.baSeg := by
  obtain ⟨hij, x, hx, hjx, ht, hxb, hab⟩ := hp
  obtain ⟨hi, rfl⟩ := (contour_eq_some h).1 hx
  obtain ⟨hj, hjx'⟩ := (contour_eq_some h).1 hjx
  exact ⟨hij, hj, ht, hjx', hxb, hab⟩

theorem tpair_E_swap (h : m.IsMullin) {i j : ℕ} (hp : TPair m i j) :
    s(wv h j, wv h (j + 1)) = s(wv h i, wv h (i + 1)) := by
  obtain ⟨-, -, ht, hj, -⟩ := tpair_data h hp
  have hx := ctrX_mem h i
  have htj : m.tree (ctrX m j) = true := by
    rw [hj]; exact h.tree_alp hx ht
  rw [wv_E_tree h htj, wv_E_tree h ht, hj, h.alp_alp hx]
  exact Sym2.eq_swap

theorem tpair_other (h : m.IsMullin) {i j : ℕ} (hp : TPair m i j) :
    ∀ r, r < m.contour.length → s(wv h r, wv h (r + 1)) = s(wv h i, wv h (i + 1)) →
      r = i ∨ r = j := by
  obtain ⟨hij, hjn, ht, hj, -⟩ := tpair_data h hp
  intro r hr hE
  rcases tree_E_eq h ht hE with e | e
  · left; exact ctrX_inj h hr (by omega) e
  · right; exact ctrX_inj h hr hjn (e.trans hj.symm)

theorem IsMullin.tpair_nested (h : m.IsMullin) {i j k l : ℕ} (hij : TPair m i j)
    (hkl : TPair m k l) (hik : i < k) (hkj : k < j) : l < j := by
  obtain ⟨hij', hjn, ht, hj, -⟩ := tpair_data h hij
  obtain ⟨hkl', hln, htk, hl, -⟩ := tpair_data h hkl
  refine nest_of_two_cross (tree_facts h).1.isAcyclic (w := wv h) (n := m.contour.length)
    (fun t _ => tree_step h t) hij' hjn (by
      have := adj_of_trS h (mem_trS.2 ⟨ctrX_mem h i, ht⟩)
      rwa [← wv_succ_tree h ht] at this)
    (tpair_E_swap h hij) (tpair_other h hij) hik hkj hln ?_
  rw [tpair_E_swap h hkl]

/-- The walk along `ba` stays in one component of `T` minus an edge not on `ba`. -/
theorem rch_ba_path (h : m.IsMullin) (e : Sym2 (Vtx h))
    (hav : ∀ b ∈ m.baSeg, s(vt h b, vt h (m.alp b)) ≠ e) {L : ℕ}
    (hL : m.baSeg = iterList m.phi L m.c1) :
    ∀ s ≤ L, Rch (treeGraph h) e (vt h m.c1) (vt h (m.phi^[s] m.c1)) := by
  intro s
  induction s with
  | zero => intro _; exact rch_refl _ _
  | succ s ih =>
    intro hs
    have hb : m.phi^[s] m.c1 ∈ m.baSeg := by
      rw [hL]; exact mem_iterList.2 ⟨s, by omega, rfl⟩
    have hbd := h.baSeg_subset_dom hb
    have hS : m.phi^[s] m.c1 ∈ trS m := mem_trS.2 ⟨hbd, h.tree_baSeg _ hb⟩
    refine rch_trans (ih (by omega)) ?_
    rw [Function.iterate_succ_apply']
    show Rch (treeGraph h) e (vt h (m.phi^[s] m.c1)) (vt h (m.sig (m.alp (m.phi^[s] m.c1))))
    rw [vt_sig h (h.alp_mem hbd)]
    exact rch_of_adj (adj_of_trS h hS) (hav _ hb)

theorem IsMullin.tpair_no_ba (h : m.IsMullin) {i j t : ℕ} (hij : TPair m i j)
    (hit : i < t) (htj : t < j) : ¬ BaAt m t := by
  rintro ⟨y, hy, hyb⟩
  obtain ⟨hij', hjn, ht, hj, hxb, hab⟩ := tpair_data h hij
  obtain ⟨htn, rfl⟩ := (contour_eq_some h).1 hy
  have hxi := mem_trS.2 ⟨ctrX_mem h i, ht⟩
  have hadj := adj_of_trS h hxi
  rw [← wv_succ_tree h ht] at hadj
  obtain ⟨-, hB, -, hD, -⟩ := two_cross (tree_facts h).1.isAcyclic (w := wv h)
    (n := m.contour.length) (fun t _ => tree_step h t) hij' hjn hadj
    (tpair_E_swap h hij) (tpair_other h hij)
  obtain ⟨L, -, -, hLba, -⟩ := ba_spec h
  have hav : ∀ b ∈ m.baSeg, s(vt h b, vt h (m.alp b)) ≠ s(wv h i, wv h (i + 1)) := by
    intro b hb hE
    rw [wv_E_tree h ht] at hE
    have hbS := mem_trS.2 ⟨h.baSeg_subset_dom hb, h.tree_baSeg _ hb⟩
    rcases (tree_facts h).2.2 _ hxi _ hbS hE.symm with e | e
    · exact hxb (e ▸ hb)
    · exact hab (e ▸ hb)
  have hyb' := hyb
  rw [hLba] at hyb'
  obtain ⟨s, hs, hsy⟩ := mem_iterList.1 hyb'
  have h1 := rch_ba_path h _ hav hLba s hs.le
  rw [hsy, ← wv_zero h] at h1
  have h2 := hB t hit htj.le
  have : wv h t = vt h (ctrX m t) := rfl
  rw [this] at h2
  exact hD (rch_trans h1 (rch_symm h2))

end DirectedUST.Mullin
