module

public import DirectedUST.Infrastructure.Mullin.Generic.Tree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The tree `T` as a simple graph on the rotation cycles (packet C2-A)

The vertices of an intrinsic Mullin datum are the cycles of `sig` (`Vtx`); the tree edges join
the vertex of `d` and of `alp d` for tree darts `d`.  `treeGraph_isTree`: this simple graph is a
tree, by `SimpleGraph.isTree_iff_connected_and_card`: it is connected because every dart is
joined to `c1` by rotations and tree edges (`tconn_of_mem_dom`), and the number of its edges is at
most `E_T = V - 1` (conjunct 5), while a connected graph has at least `V - 1` edges.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST Equiv

variable {D : Type} [DecidableEq D] {m : MData D}

/-- The vertices of the map: the cycles of the rotation `sig`. -/
abbrev Vtx (h : m.IsMullin) : Type := Quotient (Perm.SameCycle.setoid h.permOn_sig.toPerm)

/-- The vertex of a dart. -/
noncomputable def vtx (h : m.IsMullin) (a : {d // d ∈ m.dom}) : Vtx h := Quotient.mk _ a

/-- A tree edge from `u` to `v`: a tree dart at `u` whose reverse is at `v`. -/
noncomputable def treeAdj (h : m.IsMullin) (u v : Vtx h) : Prop :=
  ∃ a : {d // d ∈ m.dom}, m.tree a.1 = true ∧ vtx h a = u ∧
    vtx h ⟨m.alp a.1, h.alp_mem a.2⟩ = v

/-- The tree `T` as a simple graph on the vertices. -/
noncomputable def treeGraph (h : m.IsMullin) : SimpleGraph (Vtx h) := SimpleGraph.fromRel (treeAdj h)

theorem vtx_sig (h : m.IsMullin) (b : {d // d ∈ m.dom}) :
    vtx h ⟨m.sig b.1, h.sig_mem b.2⟩ = vtx h b := by
  apply Quotient.sound
  show h.permOn_sig.toPerm.SameCycle (h.permOn_sig.toPerm b) b
  exact (Perm.sameCycle_apply_left).2 (Perm.SameCycle.refl _ _)

theorem reachable_of_tconn (h : m.IsMullin) {d : D} (hd : TConn m m.c1 d) :
    ∃ hdm : d ∈ m.dom, (treeGraph h).Reachable (vtx h ⟨m.c1, h.c1_mem⟩) (vtx h ⟨d, hdm⟩) := by
  induction hd with
  | refl => exact ⟨h.c1_mem, SimpleGraph.Reachable.refl _⟩
  | @tail b c _ hstep ih =>
    obtain ⟨hb, hr⟩ := ih
    rcases hstep with rfl | ⟨htb, rfl⟩
    · exact ⟨h.sig_mem hb, by rw [vtx_sig h ⟨b, hb⟩]; exact hr⟩
    · refine ⟨h.alp_mem hb, ?_⟩
      by_cases hv : vtx h ⟨b, hb⟩ = vtx h ⟨m.alp b, h.alp_mem hb⟩
      · rw [← hv]; exact hr
      · refine hr.trans (SimpleGraph.Adj.reachable ?_)
        exact ⟨hv, Or.inl ⟨⟨b, hb⟩, htb, rfl, rfl⟩⟩

theorem treeGraph_connected (h : m.IsMullin) : (treeGraph h).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨vtx h ⟨m.c1, h.c1_mem⟩⟩⟩
  have hall : ∀ v : Vtx h, (treeGraph h).Reachable (vtx h ⟨m.c1, h.c1_mem⟩) v := by
    intro v
    induction v using Quotient.ind with
    | _ a =>
      obtain ⟨hd, hr⟩ := reachable_of_tconn h (tconn_of_mem_dom h a.2)
      exact hr
  intro u v
  exact (hall u).symm.trans (hall v)

/-- The number of tree edges, counted by the darts with the smaller index. -/
theorem card_tree_half (h : m.IsMullin) :
    ∃ A : Finset D, (∀ a ∈ A, a ∈ m.dom ∧ m.tree a = true) ∧
      (∀ b ∈ m.dom, m.tree b = true → ∃ a ∈ A, a = b ∨ a = m.alp b) ∧
      A.card = (m.dom.filter fun d => m.tree d).length / 2 := by
  classical
  let TD : Finset D := m.dom.toFinset.filter fun d => m.tree d = true
  have hTD : (m.dom.filter fun d => m.tree d).length = TD.card := by
    rw [← List.toFinset_card_of_nodup (h.nodup.filter _)]
    congr 1
    ext a
    simp [TD]
  let A : Finset D := TD.filter fun d => m.dom.idxOf d < m.dom.idxOf (m.alp d)
  let A' : Finset D := TD.filter fun d => ¬ m.dom.idxOf d < m.dom.idxOf (m.alp d)
  have hmemTD : ∀ a, a ∈ TD ↔ a ∈ m.dom ∧ m.tree a = true := by intro a; simp [TD]
  have hne : ∀ a ∈ TD, m.dom.idxOf a ≠ m.dom.idxOf (m.alp a) := by
    intro a ha heq
    rw [hmemTD] at ha
    exact h.alp_ne_of_tree ha.1 ha.2 ((List.idxOf_inj ha.1).1 heq).symm
  have hcardsum : A.card + A'.card = TD.card := Finset.card_filter_add_card_filter_not _
  have hcardeq : A.card = A'.card := by
    apply Finset.card_bij (fun a _ => m.alp a)
    · intro a ha
      simp only [A, A', Finset.mem_filter, hmemTD] at ha ⊢
      obtain ⟨⟨hd, ht⟩, hlt⟩ := ha
      have hne' := hne a ((hmemTD a).2 ⟨hd, ht⟩)
      refine ⟨⟨h.alp_mem hd, h.tree_alp hd ht⟩, ?_⟩
      rw [h.alp_alp hd]; omega
    · intro a ha b hb hab
      simp only [A, Finset.mem_filter, hmemTD] at ha hb
      rw [← h.alp_alp ha.1.1, hab, h.alp_alp hb.1.1]
    · intro b hb
      simp only [A, A', Finset.mem_filter, hmemTD] at hb ⊢
      obtain ⟨⟨hd, ht⟩, hlt⟩ := hb
      have hne' := hne b ((hmemTD b).2 ⟨hd, ht⟩)
      refine ⟨m.alp b, ⟨⟨h.alp_mem hd, h.tree_alp hd ht⟩, ?_⟩, h.alp_alp hd⟩
      rw [h.alp_alp hd]; omega
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a ha
    simp only [A, Finset.mem_filter, hmemTD] at ha
    exact ha.1
  · intro b hb ht
    by_cases hlt : m.dom.idxOf b < m.dom.idxOf (m.alp b)
    · exact ⟨b, by simp [A, hmemTD, hb, ht, hlt], Or.inl rfl⟩
    · refine ⟨m.alp b, ?_, Or.inr rfl⟩
      have hne' := hne b ((hmemTD b).2 ⟨hb, ht⟩)
      simp only [A, Finset.mem_filter, hmemTD]
      refine ⟨⟨h.alp_mem hb, h.tree_alp hb ht⟩, ?_⟩
      rw [h.alp_alp hb]; omega
  · rw [hTD]; omega

theorem treeGraph_isTree (h : m.IsMullin) : (treeGraph h).IsTree := by
  classical
  have hfin : Finite (Vtx h) := inferInstance
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨treeGraph_connected h, ?_⟩
  have hV : Nat.card (Vtx h) = m.orbCount m.sig :=
    (orbCount_eq_cycCount h.nodup h.permOn_sig).symm
  have hle := (treeGraph_connected h).card_vert_le_card_edgeSet_add_one
  obtain ⟨A, hA1, hA2, hA3⟩ := card_tree_half h
  have h5 := h.card_tree
  let g : D → Sym2 (Vtx h) := fun a =>
    if ha : a ∈ m.dom then s(vtx h ⟨a, ha⟩, vtx h ⟨m.alp a, h.alp_mem ha⟩)
    else s(vtx h ⟨m.c1, h.c1_mem⟩, vtx h ⟨m.c1, h.c1_mem⟩)
  have hsub : (treeGraph h).edgeSet ⊆ g '' (A : Set D) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      have key : ∀ (u v : Vtx h), treeAdj h u v → s(u, v) ∈ g '' (A : Set D) := by
        rintro u v ⟨a, ht, rfl, rfl⟩
        obtain ⟨a', ha', hor⟩ := hA2 a.1 a.2 ht
        refine ⟨a', ha', ?_⟩
        have ha'd := (hA1 a' ha').1
        rcases hor with rfl | rfl
        · simp only [g, ha'd, dite_true]
        · simp only [g, ha'd, dite_true]
          have e : vtx h ⟨m.alp (m.alp a.1), h.alp_mem ha'd⟩ = vtx h a := by
            congr 1; exact Subtype.ext (h.alp_alp a.2)
          rw [e, Sym2.eq_swap]
      rcases he.2 with h1 | h1
      · exact key u v h1
      · rw [Sym2.eq_swap]; exact key v u h1
  have hcard : Nat.card (treeGraph h).edgeSet ≤ A.card := by
    rw [Nat.card_coe_set_eq]
    calc Set.ncard (treeGraph h).edgeSet ≤ Set.ncard (g '' (A : Set D)) :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ Set.ncard (A : Set D) := Set.ncard_image_le (Finset.finite_toSet A)
      _ = A.card := Set.ncard_coe_finset A
  omega

end DirectedUST.Mullin
