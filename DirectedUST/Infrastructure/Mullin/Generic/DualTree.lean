module

public import DirectedUST.Infrastructure.Mullin.Generic.Faces
public import DirectedUST.Infrastructure.Mullin.Generic.WalkBridge
public import DirectedUST.Infrastructure.Mullin.Generic.ReconstructPairs
public import DirectedUST.Infrastructure.Mullin.Generic.OuterFace

/-!
# The dual tree of a Mullin map and the non-crossing of the contour (packet C2-C, part 2)

The faces (`phi`-orbits) are the vertices of the simple graph `dualGraph h` with one edge for each
non-tree edge.  Its connectedness comes from the contour, whose successive states stay in a face
(tree step) or cross a non-tree edge; the face count `faces_eq` then makes it a tree with
pairwise distinct non-loop edges (`edge_inj`).  The contour is a walk on this tree crossing each
edge exactly twice, hence nested (`ntpair_nested`), and no half edge is met inside a pair.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST Equiv

variable {D : Type} [DecidableEq D] {m : MData D}

/-! ### Indexing the contour -/

/-- The `t`-th state of the contour exploration. -/
def ctrX (m : MData D) (t : ℕ) : D := m.cstep^[t] (m.sigInv m.c1)

omit [DecidableEq D] in
theorem ctrX_succ (m : MData D) (t : ℕ) : ctrX m (t + 1) = m.cstep (ctrX m t) := by
  simp [ctrX, Function.iterate_succ_apply']

omit [DecidableEq D] in
theorem ctrX_zero (m : MData D) : ctrX m 0 = m.sigInv m.c1 := rfl

theorem ctrX_mem (h : m.IsMullin) (t : ℕ) : ctrX m t ∈ m.dom :=
  h.permOn_cstep.iterate_mem (h.sigInv_mem h.c1_mem) t

theorem contour_getElem?_eq (h : m.IsMullin) (t : ℕ) :
    m.contour[t]? = if t < m.contour.length then some (ctrX m t) else none := by
  obtain ⟨k, L, -, -, -, hcont, -⟩ := contour_data h
  rw [hcont, getElem?_iterList, length_iterList]
  rfl

theorem contour_eq_some (h : m.IsMullin) {t : ℕ} {x : D} :
    m.contour[t]? = some x ↔ t < m.contour.length ∧ ctrX m t = x := by
  rw [contour_getElem?_eq h]
  split_ifs with ht <;> simp [ht]

theorem ctrX_inj (h : m.IsMullin) {s t : ℕ} (hs : s < m.contour.length)
    (ht : t < m.contour.length) (e : ctrX m s = ctrX m t) : s = t :=
  Recon.pos_inj (IsMullin.contour_nodup h) ((contour_eq_some h).2 ⟨hs, rfl⟩)
    ((contour_eq_some h).2 ⟨ht, e.symm⟩)

/-! ### Faces -/

/-- The faces: the cycles of `phi`. -/
abbrev Fc (h : m.IsMullin) : Type := Quotient (Perm.SameCycle.setoid h.permOn_phi.toPerm)

/-- The face of a dart (a junk face outside `dom`). -/
noncomputable def fc (h : m.IsMullin) (x : D) : Fc h :=
  if hx : x ∈ m.dom then Quotient.mk _ ⟨x, hx⟩ else Quotient.mk _ ⟨m.c1, h.c1_mem⟩

theorem fc_eq_iff (h : m.IsMullin) {x y : D} (hx : x ∈ m.dom) (hy : y ∈ m.dom) :
    fc h x = fc h y ↔ ∃ k, m.phi^[k] x = y := by
  simp only [fc, hx, hy, dite_true]
  rw [Quotient.eq]
  exact h.permOn_phi.sameCycle_toPerm_iff ⟨x, hx⟩ ⟨y, hy⟩

theorem fc_phi (h : m.IsMullin) {x : D} (hx : x ∈ m.dom) : fc h (m.phi x) = fc h x := by
  symm
  rw [fc_eq_iff h hx (h.permOn_phi.1 x hx)]
  exact ⟨1, rfl⟩

theorem phi_alp_sigInv (h : m.IsMullin) {y : D} (hy : y ∈ m.dom) :
    m.phi (m.alp (m.sigInv y)) = y := by
  have h1 := h.sigInv_mem hy
  show m.sig (m.alp (m.alp (m.sigInv y))) = y
  rw [h.alp_alp h1, h.sig_sigInv hy]

theorem fc_ba (h : m.IsMullin) {a : D} (ha : a ∈ m.baSeg) : fc h a = fc h m.c1 := by
  obtain ⟨L, -, -, hba, -⟩ := ba_spec h
  rw [hba] at ha
  obtain ⟨j, -, rfl⟩ := mem_iterList.1 ha
  exact ((fc_eq_iff h h.c1_mem (h.permOn_phi.iterate_mem h.c1_mem j)).2 ⟨j, rfl⟩).symm

/-! ### The face of a contour state -/

/-- The face of the `t`-th state: the `phi`-orbit of `α (x_t)`. -/
noncomputable def wf (h : m.IsMullin) (t : ℕ) : Fc h := fc h (m.alp (ctrX m t))

theorem wf_zero (h : m.IsMullin) : wf h 0 = fc h m.c1 := by
  unfold wf
  rw [ctrX_zero, ← fc_phi h (h.alp_mem (h.sigInv_mem h.c1_mem)), phi_alp_sigInv h h.c1_mem]

theorem ctrX_succ_tree (_h : m.IsMullin) {t : ℕ} (ht : m.tree (ctrX m t) = true) :
    ctrX m (t + 1) = m.sigInv (m.alp (ctrX m t)) := by
  rw [ctrX_succ]; simp [MData.cstep, ht]

theorem ctrX_succ_nt (_h : m.IsMullin) {t : ℕ} (ht : m.tree (ctrX m t) = false) :
    ctrX m (t + 1) = m.sigInv (ctrX m t) := by
  rw [ctrX_succ]; simp [MData.cstep, ht]

theorem wf_succ_tree (h : m.IsMullin) {t : ℕ} (ht : m.tree (ctrX m t) = true) :
    wf h (t + 1) = wf h t := by
  have hx := ctrX_mem h t
  have h1 := h.alp_mem hx
  unfold wf
  rw [ctrX_succ_tree h ht]
  have hz := h.alp_mem (h.sigInv_mem h1)
  rw [← fc_phi h hz, phi_alp_sigInv h h1]

theorem wf_succ_nt (h : m.IsMullin) {t : ℕ} (ht : m.tree (ctrX m t) = false) :
    wf h (t + 1) = fc h (ctrX m t) := by
  have hx := ctrX_mem h t
  unfold wf
  rw [ctrX_succ_nt h ht]
  have hz := h.alp_mem (h.sigInv_mem hx)
  rw [← fc_phi h hz, phi_alp_sigInv h hx]

/-! ### The dual graph -/

/-- The non-tree full darts. -/
def ntS (m : MData D) : Finset D := m.dom.toFinset.filter fun d => !m.tree d && m.alp d ≠ d

theorem mem_ntS {d : D} : d ∈ ntS m ↔ d ∈ m.dom ∧ m.tree d = false ∧ m.alp d ≠ d := by
  simp [ntS]

theorem alp_mem_ntS (h : m.IsMullin) {d : D} (hd : d ∈ ntS m) : m.alp d ∈ ntS m := by
  rw [mem_ntS] at hd ⊢
  obtain ⟨h1, h2, h3⟩ := hd
  refine ⟨h.alp_mem h1, (Recon.tree_alp m h h1).trans h2, ?_⟩
  rw [h.alp_alp h1]; exact fun e => h3 e.symm

/-- The dual graph: faces, with an edge for every non-tree edge. -/
noncomputable def dualGraph (h : m.IsMullin) : SimpleGraph (Fc h) :=
  SimpleGraph.fromRel fun u v => ∃ a ∈ ntS m, fc h a = u ∧ fc h (m.alp a) = v

theorem dual_step (h : m.IsMullin) {t : ℕ} (ht : m.tree (ctrX m t) = false) :
    wf h t = wf h (t + 1) ∨ (dualGraph h).Adj (wf h t) (wf h (t + 1)) := by
  rw [wf_succ_nt h ht]
  by_cases he : wf h t = fc h (ctrX m t)
  · exact Or.inl he
  · right
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨he, Or.inl ?_⟩
    by_cases hα : m.alp (ctrX m t) = ctrX m t
    · exact absurd (by unfold wf; rw [hα]) he
    · refine ⟨m.alp (ctrX m t), ?_, rfl, ?_⟩
      · rw [mem_ntS]
        have hx := ctrX_mem h t
        refine ⟨h.alp_mem hx, (Recon.tree_alp m h hx).trans ht, ?_⟩
        rw [h.alp_alp hx]; exact fun e => hα e.symm
      · rw [h.alp_alp (ctrX_mem h t)]

theorem dual_step' (h : m.IsMullin) {t : ℕ} :
    wf h t = wf h (t + 1) ∨ (dualGraph h).Adj (wf h t) (wf h (t + 1)) := by
  by_cases ht : m.tree (ctrX m t) = true
  · exact Or.inl (wf_succ_tree h ht).symm
  · exact dual_step h (by simpa using ht)

theorem dual_reach (h : m.IsMullin) (t : ℕ) : (dualGraph h).Reachable (fc h m.c1) (wf h t) := by
  induction t with
  | zero => rw [wf_zero]
  | succ t ih =>
    rcases dual_step' h (t := t) with e | e
    · rw [← e]; exact ih
    · exact ih.trans e.reachable

theorem dualGraph_connected (h : m.IsMullin) : (dualGraph h).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨fc h m.c1⟩⟩
  have hall : ∀ v : Fc h, (dualGraph h).Reachable (fc h m.c1) v := by
    intro v
    induction v using Quotient.ind with
    | _ a =>
      have hfa : (Quotient.mk _ a : Fc h) = fc h a.1 := by simp [fc, a.2]
      rw [hfa]
      by_cases hc : m.alp a.1 ∈ m.contour
      · obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hc
        obtain ⟨hlt, hx⟩ := (contour_eq_some h).1 ht
        have : wf h t = fc h a.1 := by
          unfold wf; rw [hx, h.alp_alp a.2]
        rw [← this]; exact dual_reach h t
      · have hmem := (IsMullin.mem_contour_iff h (h.alp_mem a.2)).not.1 hc
        simp only [not_not, List.mem_map] at hmem
        obtain ⟨b, hb, hba⟩ := hmem
        have hbd := h.baSeg_subset_dom hb
        have : a.1 = b := by
          have := congrArg m.alp hba
          rw [h.alp_alp hbd, h.alp_alp a.2] at this
          exact this.symm
        rw [this, fc_ba h hb]
  intro u v
  exact (hall u).symm.trans (hall v)

theorem fc_restSeg (h : m.IsMullin) {y : D} (hy : y ∈ m.restSeg) : fc h y = fc h m.c1 := by
  obtain ⟨k, hk⟩ := fc_restSeg_aux h hy
  have hyd : y ∈ m.dom := by rw [← hk]; exact h.permOn_phi.iterate_mem h.c1_mem k
  exact ((fc_eq_iff h h.c1_mem hyd).2 ⟨k, hk⟩).symm

theorem exists_transversal_nt (h : m.IsMullin) :
    ∃ A : Finset D, (∀ a ∈ A, a ∈ ntS m) ∧
      (∀ b ∈ ntS m, ∃ a ∈ A, a = b ∨ a = m.alp b) ∧ A.card = nontreeEdges m := by
  obtain ⟨A, h1, h2, h3⟩ := exists_transversal h (fun d => (!m.tree d && decide (m.alp d ≠ d)) = true)
    (fun d hd hP => by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hP ⊢
      refine ⟨⟨(Recon.tree_alp m h hd).trans hP.1, ?_⟩, hP.2⟩
      rw [h.alp_alp hd]; exact fun e => hP.2 e.symm)
  have hfil : (m.dom.filter fun d => decide ((!m.tree d && decide (m.alp d ≠ d)) = true)) =
      m.dom.filter fun d => !m.tree d && m.alp d ≠ d := by
    apply List.filter_congr; intro x _; simp
  rw [hfil] at h3
  refine ⟨A, fun a ha => ?_, fun b hb => ?_, ?_⟩
  · obtain ⟨hd, hP⟩ := h1 a ha
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hP
    exact mem_ntS.2 ⟨hd, hP.1, hP.2⟩
  · obtain ⟨hd, ht, hne⟩ := mem_ntS.1 hb
    exact h2 b hd (by simp [ht, hne])
  · have := even_length_filter_nontree h
    unfold nontreeEdges
    obtain ⟨c, hc⟩ := this
    omega

theorem dual_facts (h : m.IsMullin) :
    (dualGraph h).IsTree ∧ (∀ a ∈ ntS m, fc h a ≠ fc h (m.alp a)) ∧
      (∀ a ∈ ntS m, ∀ b ∈ ntS m, s(fc h a, fc h (m.alp a)) = s(fc h b, fc h (m.alp b)) →
        b = a ∨ b = m.alp a) := by
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_transversal_nt h
  have hV : Nat.card (Fc h) = m.orbCount m.phi :=
    (orbCount_eq_cycCount h.nodup h.permOn_phi).symm
  refine edge_inj m.alp (fc h) (ntS m) A (fun a ha => h.alp_alp (mem_ntS.1 ha).1) hA2
    (dualGraph h) (fun u v => ?_) (dualGraph_connected h) ?_
  · rw [dualGraph, SimpleGraph.fromRel_adj]
  · rw [hV, IsMullin.faces_eq h, hA3]

theorem ntS_of_nt (_h : m.IsMullin) {x : D} (hx : x ∈ m.dom) (ht : m.tree x = false)
    (hne : m.alp x ≠ x) : x ∈ ntS m := mem_ntS.2 ⟨hx, ht, hne⟩

theorem wf_E_nt (h : m.IsMullin) {t : ℕ} (ht : m.tree (ctrX m t) = false) :
    s(wf h t, wf h (t + 1)) = s(fc h (m.alp (ctrX m t)), fc h (ctrX m t)) := by
  rw [wf_succ_nt h ht]; rfl

theorem wf_E_nonnt (h : m.IsMullin) {t : ℕ} (ht : ¬ (m.tree (ctrX m t) = false ∧
    m.alp (ctrX m t) ≠ ctrX m t)) : wf h t = wf h (t + 1) := by
  by_cases ht' : m.tree (ctrX m t) = true
  · exact (wf_succ_tree h ht').symm
  · have ht2 : m.tree (ctrX m t) = false := by simpa using ht'
    have hα : m.alp (ctrX m t) = ctrX m t := by
      by_contra hne; exact ht ⟨ht2, hne⟩
    rw [wf_succ_nt h ht2]
    unfold wf; rw [hα]

theorem dual_adj (h : m.IsMullin) {t : ℕ} (ht : m.tree (ctrX m t) = false)
    (hne : m.alp (ctrX m t) ≠ ctrX m t) : (dualGraph h).Adj (wf h t) (wf h (t + 1)) := by
  have hx := ctrX_mem h t
  have hS := ntS_of_nt h (h.alp_mem hx) ((Recon.tree_alp m h hx).trans ht)
    (by rw [h.alp_alp hx]; exact fun e => hne e.symm)
  have hne' := (dual_facts h).2.1 _ hS
  rw [h.alp_alp hx] at hne'
  rw [wf_succ_nt h ht]
  refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne', Or.inl ⟨m.alp (ctrX m t), hS, rfl, ?_⟩⟩
  rw [h.alp_alp hx]

/-- Other crossings of the same dual edge. -/
theorem dual_E_eq (h : m.IsMullin) {i r : ℕ} (_hr : r < m.contour.length)
    (hi : m.tree (ctrX m i) = false) (hne : m.alp (ctrX m i) ≠ ctrX m i)
    (hE : s(wf h r, wf h (r + 1)) = s(wf h i, wf h (i + 1))) :
    ctrX m r = ctrX m i ∨ ctrX m r = m.alp (ctrX m i) := by
  have hxi := ctrX_mem h i
  have hxr := ctrX_mem h r
  have hadj := dual_adj h hi hne
  by_cases hcr : m.tree (ctrX m r) = false ∧ m.alp (ctrX m r) ≠ ctrX m r
  · have hSr := ntS_of_nt h hxr hcr.1 hcr.2
    have hSi := ntS_of_nt h hxi hi hne
    have hSai := alp_mem_ntS h hSi
    have hSar := alp_mem_ntS h hSr
    rw [wf_E_nt h hcr.1, wf_E_nt h hi] at hE
    have := (dual_facts h).2.2 _ hSai _ hSar (by
      rw [h.alp_alp hxi, h.alp_alp hxr]; exact hE.symm)
    rcases this with e | e
    · left; exact h.permOn_alp.2 _ hxr _ hxi e
    · right; exact h.permOn_alp.2 _ hxr _ (h.alp_mem hxi) e
  · exfalso
    rw [← wf_E_nonnt h hcr] at hE
    rcases Sym2.eq_iff.1 hE with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hadj.ne (h1.symm.trans h2)
    · exact hadj.ne (h2.symm.trans h1)

/-! ### Non-crossing of the non-tree pairs -/

/-- a position carrying a half edge -/
def HalfAt (m : MData D) (t : ℕ) : Prop :=
  ∃ x, m.contour[t]? = some x ∧ m.alp x = x

/-- a position carrying a dart of `ba` -/
def BaAt (m : MData D) (t : ℕ) : Prop :=
  ∃ x, m.contour[t]? = some x ∧ x ∈ m.baSeg

theorem ntpair_data (h : m.IsMullin) {i j : ℕ} (hp : NTPair m i j) :
    i < j ∧ j < m.contour.length ∧ m.tree (ctrX m i) = false ∧
      m.alp (ctrX m i) ≠ ctrX m i ∧ ctrX m j = m.alp (ctrX m i) := by
  obtain ⟨hij, x, hx, hjx, ht, hne⟩ := hp
  obtain ⟨hi, rfl⟩ := (contour_eq_some h).1 hx
  obtain ⟨hj, hjx'⟩ := (contour_eq_some h).1 hjx
  exact ⟨hij, hj, ht, hne, hjx'⟩

theorem ntpair_E_swap (h : m.IsMullin) {i j : ℕ} (hp : NTPair m i j) :
    s(wf h j, wf h (j + 1)) = s(wf h i, wf h (i + 1)) := by
  obtain ⟨-, -, ht, hne, hj⟩ := ntpair_data h hp
  have hx := ctrX_mem h i
  have htj : m.tree (ctrX m j) = false := by
    rw [hj]; exact (Recon.tree_alp m h hx).trans ht
  rw [wf_E_nt h htj, wf_E_nt h ht, hj, h.alp_alp hx]
  exact Sym2.eq_swap

theorem IsMullin.ntpair_nested (h : m.IsMullin) {i j k l : ℕ} (hij : NTPair m i j)
    (hkl : NTPair m k l) (hik : i < k) (hkj : k < j) : l < j := by
  obtain ⟨hij', hjn, ht, hne, hj⟩ := ntpair_data h hij
  obtain ⟨hkl', hln, htk, hnek, hl⟩ := ntpair_data h hkl
  refine nest_of_two_cross (dual_facts h).1.isAcyclic (w := wf h) (n := m.contour.length)
    (fun t _ => dual_step' h) hij' hjn (dual_adj h ht hne) (ntpair_E_swap h hij) ?_ hik hkj hln ?_
  · intro r hr hE
    rcases dual_E_eq h hr ht hne hE with e | e
    · left; exact ctrX_inj h hr (by omega) e
    · right; exact ctrX_inj h hr hjn (e.trans hj.symm)
  · rw [ntpair_E_swap h hkl]

theorem IsMullin.ntpair_no_half (h : m.IsMullin) {i j t : ℕ} (hij : NTPair m i j)
    (hit : i < t) (htj : t < j) : ¬ HalfAt m t := by
  rintro ⟨y, hy, hα⟩
  obtain ⟨hij', hjn, ht, hne, hj⟩ := ntpair_data h hij
  obtain ⟨htn, rfl⟩ := (contour_eq_some h).1 hy
  have hyd := ctrX_mem h t
  obtain ⟨-, hB, -, hD, -⟩ := two_cross (dual_facts h).1.isAcyclic (w := wf h)
    (n := m.contour.length) (fun t _ => dual_step' h) hij' hjn (dual_adj h ht hne)
    (ntpair_E_swap h hij) (by
      intro r hr hE
      rcases dual_E_eq h hr ht hne hE with e | e
      · left; exact ctrX_inj h hr (by omega) e
      · right; exact ctrX_inj h hr hjn (e.trans hj.symm))
  have hwt : wf h t = wf h 0 := by
    rw [wf_zero]
    unfold wf
    rw [hα]
    exact fc_restSeg h (Recon.mu_half m h _ hyd hα)
  have := hB t hit htj.le
  rw [hwt] at this
  exact hD (rch_symm this)

theorem ntpair_cross (h : m.IsMullin) {i j : ℕ} (hij : NTPair m i j) :
    (∀ t, i < t → t ≤ j → wf h t ≠ wf h 0) ∧ wf h (j + 1) = wf h i := by
  obtain ⟨hij', hjn, ht, hne, hj⟩ := ntpair_data h hij
  obtain ⟨-, hB, -, hD, hE1, hE2⟩ := two_cross (dual_facts h).1.isAcyclic (w := wf h)
    (n := m.contour.length) (fun t _ => dual_step' h) hij' hjn (dual_adj h ht hne)
    (ntpair_E_swap h hij) (by
      intro r hr hE
      rcases dual_E_eq h hr ht hne hE with e | e
      · left; exact ctrX_inj h hr (by omega) e
      · right; exact ctrX_inj h hr hjn (e.trans hj.symm))
  refine ⟨fun t hit htj he => ?_, hE2⟩
  have := hB t hit htj
  rw [he] at this
  exact hD (rch_symm this)

end DirectedUST.Mullin
