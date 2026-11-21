module

public import DirectedUST.Infrastructure.Mullin.Orientation.Cycle
public import DirectedUST.Infrastructure.Mullin.Generic.BaOrder

/-!
# The tree cut lemma (packet TP1, part 2: the planar input)

For a tree edge `y`, removing `y` from the tree `T` splits the vertices in two classes; the
contour walk `wv` is in the class of the root exactly outside a *window* of times (`two_cross`
for a tree edge visited twice, `one_cross` for an edge of `ba`, visited once).  A simple cycle
meets this vertex cut evenly (`sum_cutInd`); the tree edge `y` contributes `1` when it lies on
`C`, and a non-tree edge of `C` contributes `1` exactly when exactly one of its two contour
positions lies in the window.  Hence the number (mod 2) of non-tree edges of `C` with exactly one
crossing in the window equals the indicator that `y` lies on `C` (`tpair_wsum`, `ba_wsum`).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST SimpleGraph

variable {D : Type} [DecidableEq D] {m : MData D}

/-! ### Classes of a tree minus an edge -/

theorem rch_or {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {a b : V} (v : V) :
    Rch G s(a, b) a v ∨ Rch G s(a, b) b v := by
  have key : ∀ {u w : V} (p : G.Walk u w),
      (Rch G s(a, b) w a ∨ Rch G s(a, b) w b) → (Rch G s(a, b) u a ∨ Rch G s(a, b) u b) := by
    intro u w p
    induction p with
    | nil => exact id
    | @cons u u' w hadj p ih =>
      intro hw
      have ih' := ih hw
      by_cases hne : s(u, u') = s(a, b)
      · rcases Sym2.eq_iff.1 hne with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl (h1 ▸ rch_refl _ _)
        · exact Or.inr (h1 ▸ rch_refl _ _)
      · have := rch_of_adj hadj hne
        rcases ih' with h | h
        · exact Or.inl (rch_trans this h)
        · exact Or.inr (rch_trans this h)
  obtain ⟨p⟩ := hG.preconnected v a
  rcases key p (Or.inl (rch_refl _ _)) with h | h
  · exact Or.inl (rch_symm h)
  · exact Or.inr (rch_symm h)

/-! ### Positions of the darts in the contour -/

/-- the first position of `x` in the contour -/
def p1 (m : MData D) (x : D) : ℕ := m.contour.idxOf x

/-- the position of the reverse of `x` in the contour -/
def p2 (m : MData D) (x : D) : ℕ := m.contour.idxOf (m.alp x)

theorem mem_contour_of_ntS (h : m.IsMullin) {x : D} (hx : x ∈ ntS m) : x ∈ m.contour := by
  obtain ⟨hd, ht, -⟩ := mem_ntS.1 hx
  rw [IsMullin.mem_contour_iff h hd]
  intro hmem
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hmem
  have h1 := h.tree_baSeg b hb
  have h2 := h.tree_alp (h.baSeg_subset_dom hb) h1
  rw [ht] at h2
  exact absurd h2 (by simp)

theorem ctrX_idx (h : m.IsMullin) {x : D} (hx : x ∈ m.contour) :
    m.contour.idxOf x < m.contour.length ∧ ctrX m (m.contour.idxOf x) = x := by
  have hlt : m.contour.idxOf x < m.contour.length := List.idxOf_lt_length_iff.2 hx
  refine ⟨hlt, ?_⟩
  have := (contour_eq_some h (t := m.contour.idxOf x) (x := x)).1 (by
    rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt])
  exact this.2

theorem idx_eq_of_ctrX (h : m.IsMullin) {x : D} {t : ℕ} (ht : t < m.contour.length)
    (e : ctrX m t = x) : m.contour.idxOf x = t := by
  have hx : x ∈ m.contour := by
    rw [← e]; exact List.mem_iff_getElem?.2 ⟨t, (contour_eq_some h).2 ⟨ht, rfl⟩⟩
  obtain ⟨hlt, he⟩ := ctrX_idx h hx
  exact ctrX_inj h hlt ht (he.trans e.symm)

theorem ctrX_mem_contour (h : m.IsMullin) {t : ℕ} (ht : t < m.contour.length) :
    ctrX m t ∈ m.contour :=
  List.mem_iff_getElem?.2 ⟨t, (contour_eq_some h).2 ⟨ht, rfl⟩⟩

/-- the two crossings of a non-tree edge -/
theorem nt_pos (h : m.IsMullin) {x : D} (hx : x ∈ ntS m) :
    p1 m x < m.contour.length ∧ p2 m x < m.contour.length ∧ ctrX m (p1 m x) = x ∧
      ctrX m (p2 m x) = m.alp x ∧ p1 m x ≠ p2 m x := by
  have hxd := (mem_ntS.1 hx).1
  have hax := alp_mem_ntS h hx
  obtain ⟨a1, a2⟩ : p1 m x < m.contour.length ∧ ctrX m (p1 m x) = x :=
    ctrX_idx h (mem_contour_of_ntS h hx)
  obtain ⟨b1, b2⟩ : p2 m x < m.contour.length ∧ ctrX m (p2 m x) = m.alp x :=
    ctrX_idx h (mem_contour_of_ntS h hax)
  refine ⟨a1, b1, a2, b2, fun e => ?_⟩
  have : ctrX m (p1 m x) = ctrX m (p2 m x) := by rw [e]
  rw [a2, b2] at this
  exact (mem_ntS.1 hx).2.2 this.symm

theorem p1_alp {x : D} : p1 m (m.alp x) = p2 m x := rfl

theorem p2_alp (h : m.IsMullin) {x : D} (hx : x ∈ m.dom) : p2 m (m.alp x) = p1 m x := by
  simp [p2, p1, h.alp_alp hx]

/-! ### The crossing count in a window -/

/-- the number (mod 2) of crossings of the edge of `x` in the window `[a, b)` of times -/
noncomputable def wcross (m : MData D) (x : D) (a b : ℕ) : ZMod 2 :=
  cind (a ≤ p1 m x ∧ p1 m x < b) + cind (a ≤ p2 m x ∧ p2 m x < b)

omit [DecidableEq D] in
theorem cind_add_congr {P Q P' Q' : Prop} (e : (P ↔ Q) ↔ (P' ↔ Q')) :
    cind P + cind Q = cind P' + cind Q' := by
  by_cases hPQ : P ↔ Q
  · rw [(cind_add_eq_zero_iff).2 hPQ, (cind_add_eq_zero_iff).2 (e.1 hPQ)]
  · rw [cind_add_eq_one hPQ, cind_add_eq_one (fun h' => hPQ (e.2 h'))]

/-- the sum, over the non-tree edges of `C`, of the window crossings -/
noncomputable def wsum (m : MData D) (C : List D) (a b : ℕ) : ZMod 2 :=
  (C.map fun x => if x ∈ ntS m then wcross m x a b else 0).sum

theorem sum_cind_edge {C : List D} (hC : C.Nodup) (hne : ∀ x ∈ C, m.alp x ∉ C) {y : D}
    (hy : m.alp y ≠ y) :
    (C.map fun x => cind (x = y ∨ x = m.alp y)).sum = cind (OnC m C y) := by
  have e : ∀ x, cind (x = y ∨ x = m.alp y) = cind (x = y) + cind (x = m.alp y) := by
    intro x
    by_cases h1 : x = y
    · subst h1
      simp [cind_pos, cind_neg, hy.symm]
    · by_cases h2 : x = m.alp y
      · simp [cind_pos, cind_neg, h2, hy]
      · simp [cind_neg, h1, h2]
  simp only [e, List.sum_map_add, sum_cind_eq hC]
  by_cases h1 : y ∈ C
  · have : m.alp y ∉ C := hne y h1
    simp [OnC, cind_pos, cind_neg, h1, this]
  · by_cases h2 : m.alp y ∈ C
    · simp [OnC, cind_pos, cind_neg, h1, h2]
    · simp [OnC, cind_neg, h1, h2]

/-- **The tree cut lemma.**  If the contour walk is in the root class of the tree minus the edge
of `y` exactly when it is outside the window `[a, b)` (at non-tree times, up to a global
complement), then the window crossings of the non-tree edges of `C` add up to the indicator that
the edge of `y` lies on `C`. -/
theorem tree_cut_core (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) {y : D}
    (hy : y ∈ trS m) (a b : ℕ)
    (hwin : ∀ x ∈ C, x ∈ ntS m →
      (((a ≤ p1 m x ∧ p1 m x < b) ↔ (a ≤ p2 m x ∧ p2 m x < b)) ↔
      (Rch (treeGraph h) s(vt h y, vt h (m.alp y)) (wv h 0) (vt h x) ↔
        Rch (treeGraph h) s(vt h y, vt h (m.alp y)) (wv h 0) (vt h (m.alp x))))) :
    wsum m C a b = cind (OnC m C y) := by
  set e : Sym2 (Vtx h) := s(vt h y, vt h (m.alp y)) with he
  let R : Vtx h → Prop := fun v => Rch (treeGraph h) e (wv h 0) v
  have hyd := (mem_trS.1 hy).1
  have hyne : m.alp y ≠ y := h.alp_ne_of_tree hyd (mem_trS.1 hy).2
  have hay : m.alp y ∈ trS m := alp_mem_trS h hy
  -- the cut edge is a genuine cut
  have hcut : ¬ (R (vt h y) ↔ R (vt h (m.alp y))) := by
    intro hiff
    have hbr := not_rch_of_bridge (tree_facts h).1.isAcyclic (adj_of_trS h hy)
    have hor : R (vt h y) ∨ R (vt h (m.alp y)) := by
      rcases rch_or (treeGraph_connected h) (a := vt h y) (b := vt h (m.alp y))
        (wv h 0) with h1 | h1
      · exact Or.inl (rch_symm h1)
      · exact Or.inr (rch_symm h1)
    have hboth : R (vt h y) ∧ R (vt h (m.alp y)) := by
      rcases hor with h1 | h1
      · exact ⟨h1, hiff.1 h1⟩
      · exact ⟨hiff.2 h1, h1⟩
    exact hbr (rch_trans (rch_symm hboth.1) hboth.2)
  have hcut' : ¬ (R (vt h (m.alp y)) ↔ R (vt h (m.alp (m.alp y)))) := by
    rw [h.alp_alp hyd]; exact fun e' => hcut e'.symm
  -- pointwise decomposition of the cut indicator
  have hpt : ∀ x ∈ C, cutInd h R x =
      (if x ∈ ntS m then wcross m x a b else 0) + cind (x = y ∨ x = m.alp y) := by
    intro x hx
    obtain ⟨hxd, hxne⟩ := hC.mem_dom x hx
    by_cases hxt : m.tree x = true
    · have hxS : x ∈ trS m := mem_trS.2 ⟨hxd, hxt⟩
      have hxn : x ∉ ntS m := fun hh => by
        have := (mem_ntS.1 hh).2.1; rw [hxt] at this; exact absurd this (by simp)
      simp only [hxn, ite_false, zero_add]
      by_cases hxe : s(vt h x, vt h (m.alp x)) = e
      · have hxy : x = y ∨ x = m.alp y := by
          rcases (tree_facts h).2.2 y hy x hxS hxe.symm with h1 | h1
          · exact Or.inl h1
          · exact Or.inr h1
        rw [cind_pos hxy]
        unfold cutInd
        rcases hxy with rfl | rfl
        · exact cind_add_eq_one hcut
        · exact cind_add_eq_one hcut'
      · have hrch : Rch (treeGraph h) e (vt h x) (vt h (m.alp x)) :=
          rch_of_adj (adj_of_trS h hxS) hxe
        have hxy : ¬ (x = y ∨ x = m.alp y) := by
          rintro (rfl | rfl)
          · exact hxe he.symm
          · apply hxe
            rw [h.alp_alp hyd, he]; exact Sym2.eq_swap
        rw [cind_neg hxy]
        unfold cutInd
        rw [cind_add_eq_zero_iff]
        exact ⟨fun h1 => rch_trans h1 hrch, fun h1 => rch_trans h1 (rch_symm hrch)⟩
    · have hxn : x ∈ ntS m := mem_ntS.2 ⟨hxd, by simpa using hxt, hxne⟩
      have hxy : ¬ (x = y ∨ x = m.alp y) := by
        rintro (rfl | rfl)
        · exact hxt (mem_trS.1 hy).2
        · exact hxt (mem_trS.1 hay).2
      simp only [hxn, ite_true, cind_neg hxy, add_zero]
      unfold cutInd wcross
      exact (cind_add_congr (hwin x hx hxn)).symm
  have hsum := hC.sum_cutInd R
  rw [List.map_congr_left hpt, List.sum_map_add, sum_cind_edge hC.nodup
    (fun x hx => hC.alp_not_mem hx) hyne] at hsum
  exact zmod2_eq_of_add_eq_zero hsum

/-! ### The windows of a tree pair and of a dart of `ba` -/

theorem wv_def (h : m.IsMullin) (t : ℕ) : wv h t = vt h (ctrX m t) := rfl

/-- (tree pair) The class of the root, outside the window `(i, j]`. -/
theorem tpair_win (h : m.IsMullin) {i j : ℕ} (hp : TPair m i j) {t : ℕ}
    (ht : t < m.contour.length) (hnt : m.tree (ctrX m t) = false) :
    Rch (treeGraph h) s(vt h (ctrX m i), vt h (m.alp (ctrX m i))) (wv h 0) (vt h (ctrX m t)) ↔
      ¬ (i + 1 ≤ t ∧ t < j) := by
  obtain ⟨hij', hjn, hit, hj, hxb, hab⟩ := tpair_data h hp
  have hxi := mem_trS.2 ⟨ctrX_mem h i, hit⟩
  have hadj := adj_of_trS h hxi
  rw [← wv_succ_tree h hit] at hadj
  obtain ⟨hA, hB, hC, hD, hE1, hE2⟩ := two_cross (tree_facts h).1.isAcyclic (w := wv h)
    (n := m.contour.length) (fun t _ => tree_step h t) hij' hjn hadj
    (tpair_E_swap h hp) (tpair_other h hp)
  rw [← wv_E_tree h hit]
  have htj : t ≠ j := by
    rintro rfl
    rw [hj] at hnt
    have := h.tree_alp (ctrX_mem h i) hit
    rw [hnt] at this; exact absurd this (by simp)
  constructor
  · intro hR ⟨h1, h2⟩
    have := hB t (by omega) (by omega)
    exact hD (rch_trans hR (rch_symm this))
  · intro hn
    by_cases hti : t ≤ i
    · exact hA t hti
    · have hjt : j < t := by omega
      have := hC t hjt ht.le
      rw [hE2] at this
      exact rch_trans (hA i le_rfl) this

/-- (dart of `ba`) The class of the root is exactly the times `≤ p`. -/
theorem ba_win (h : m.IsMullin) {p : ℕ} (hp : p < m.contour.length)
    (hb : ctrX m p ∈ m.baSeg) {t : ℕ} (ht : t < m.contour.length)
    (hnt : m.tree (ctrX m t) = false) :
    Rch (treeGraph h) s(vt h (ctrX m p), vt h (m.alp (ctrX m p))) (wv h 0) (vt h (ctrX m t)) ↔
      (0 ≤ t ∧ t < p) := by
  have hpt := h.tree_baSeg _ hb
  have hxi := mem_trS.2 ⟨ctrX_mem h p, hpt⟩
  have hadj := adj_of_trS h hxi
  rw [← wv_succ_tree h hpt] at hadj
  have hother : ∀ r, r < m.contour.length →
      s(wv h r, wv h (r + 1)) = s(wv h p, wv h (p + 1)) → r = p := by
    intro r hr hE
    rcases tree_E_eq h hpt hE with e | e
    · exact ctrX_inj h hr hp e
    · exfalso
      have hmem := ctrX_mem_contour h hr
      rw [e] at hmem
      exact Recon.alp_ba_not_mem h (fun d hd => IsMullin.mem_contour_iff h hd)
        (contour_filter_ba h) hb hmem
  obtain ⟨hA, hB, hC⟩ := one_cross (tree_facts h).1.isAcyclic (w := wv h)
    (n := m.contour.length) (fun t _ => tree_step h t) hp hadj hother
  rw [← wv_E_tree h hpt]
  have htp : t ≠ p := by
    rintro rfl
    rw [hpt] at hnt; exact absurd hnt (by simp)
  constructor
  · intro hR
    refine ⟨Nat.zero_le _, ?_⟩
    by_contra hge
    have := hB t (by omega) ht.le
    exact hC (rch_trans hR (rch_symm this))
  · intro ⟨_, h2⟩
    exact hA t h2.le

/-- **Tree pairs.** -/
theorem tpair_wsum (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) {i j : ℕ}
    (hp : TPair m i j) : wsum m C (i + 1) j = cind (OnC m C (ctrX m i)) := by
  obtain ⟨hij', hjn, hit, hj, hxb, hab⟩ := tpair_data h hp
  refine tree_cut_core h hC (mem_trS.2 ⟨ctrX_mem h i, hit⟩) _ _ fun x _ hx => ?_
  obtain ⟨c1, c2, e1, e2, -⟩ := nt_pos h hx
  have hx1 : m.tree (ctrX m (p1 m x)) = false := by rw [e1]; exact (mem_ntS.1 hx).2.1
  have hx2 : m.tree (ctrX m (p2 m x)) = false := by
    rw [e2]; exact (Recon.tree_alp m h (mem_ntS.1 hx).1).trans (mem_ntS.1 hx).2.1
  have r1 := tpair_win h hp c1 hx1
  have r2 := tpair_win h hp c2 hx2
  rw [e1] at r1
  rw [e2] at r2
  rw [r1, r2]
  exact not_iff_not.symm

/-- **A dart of `ba`.** -/
theorem ba_wsum (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) {p : ℕ}
    (hp : p < m.contour.length) (hb : ctrX m p ∈ m.baSeg) :
    wsum m C 0 p = cind (OnC m C (ctrX m p)) := by
  refine tree_cut_core h hC (mem_trS.2 ⟨ctrX_mem h p, h.tree_baSeg _ hb⟩) _ _ fun x _ hx => ?_
  obtain ⟨c1, c2, e1, e2, -⟩ := nt_pos h hx
  have hx1 : m.tree (ctrX m (p1 m x)) = false := by rw [e1]; exact (mem_ntS.1 hx).2.1
  have hx2 : m.tree (ctrX m (p2 m x)) = false := by
    rw [e2]; exact (Recon.tree_alp m h (mem_ntS.1 hx).1).trans (mem_ntS.1 hx).2.1
  have r1 := ba_win h hp hb c1 hx1
  have r2 := ba_win h hp hb c2 hx2
  rw [e1] at r1
  rw [e2] at r2
  rw [r1, r2]

end DirectedUST.Mullin
