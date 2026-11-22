module

public import DirectedUST.Infrastructure.Mullin.Generic.TreeGraph

/-!
# Lemma 2.16, edge count of a connected tree datum (packet LG13, part 3)

`TreeWF m`: the weak laws of a rotation system with a tree (duplicate-free dart list, `α̂` an
involution of `dom`, `σ̂` a permutation of `dom`, every tree dart has a distinct tree reverse).  For
such a datum in which every dart is joined to `c1` by rotations and tree edges, the tree graph on
the vertices is connected, so the number `E` of tree edges satisfies `V ≤ E + 1` (and the number of
tree darts is `2 E`).  This is the lower bound of `treeGraph_isTree` without the intrinsic laws of
a Mullin datum (which the cut maps have not yet been shown to satisfy).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST Equiv

variable {D : Type} [DecidableEq D] {m : MData D}

/-- the weak laws of a rotation system with a tree -/
structure TreeWF (m : MData D) : Prop where
  nodup : m.dom.Nodup
  alp_mem : ∀ d ∈ m.dom, m.alp d ∈ m.dom
  alp_alp : ∀ d ∈ m.dom, m.alp (m.alp d) = d
  permSig : PermOn m m.sig
  tree_alp : ∀ d ∈ m.dom, m.tree d = true → m.tree (m.alp d) = true ∧ m.alp d ≠ d
  c1_mem : m.c1 ∈ m.dom

/-- the vertices of a weak tree datum -/
abbrev WVtx (hw : TreeWF m) : Type := Quotient (Perm.SameCycle.setoid hw.permSig.toPerm)

/-- the vertex of a dart of `dom` -/
noncomputable def wvtx (hw : TreeWF m) (a : {d // d ∈ m.dom}) : WVtx hw := Quotient.mk _ a

/-- a tree edge from `u` to `v` -/
noncomputable def wtreeAdj (hw : TreeWF m) (u v : WVtx hw) : Prop :=
  ∃ a : {d // d ∈ m.dom}, m.tree a.1 = true ∧ wvtx hw a = u ∧
    wvtx hw ⟨m.alp a.1, hw.alp_mem _ a.2⟩ = v

/-- the tree as a simple graph on the vertices -/
noncomputable def wtreeGraph (hw : TreeWF m) : SimpleGraph (WVtx hw) :=
  SimpleGraph.fromRel (wtreeAdj hw)

omit [DecidableEq D] in
theorem wvtx_sig (hw : TreeWF m) (b : {d // d ∈ m.dom}) :
    wvtx hw ⟨m.sig b.1, hw.permSig.1 _ b.2⟩ = wvtx hw b := by
  apply Quotient.sound
  show hw.permSig.toPerm.SameCycle (hw.permSig.toPerm b) b
  exact (Perm.sameCycle_apply_left).2 (Perm.SameCycle.refl _ _)

omit [DecidableEq D] in
theorem wreachable_of_tconn (hw : TreeWF m) {d : D} (hd : TConn m m.c1 d) :
    ∃ hdm : d ∈ m.dom,
      (wtreeGraph hw).Reachable (wvtx hw ⟨m.c1, hw.c1_mem⟩) (wvtx hw ⟨d, hdm⟩) := by
  induction hd with
  | refl => exact ⟨hw.c1_mem, SimpleGraph.Reachable.refl _⟩
  | @tail b c _ hstep ih =>
    obtain ⟨hb, hr⟩ := ih
    rcases hstep with rfl | ⟨htb, rfl⟩
    · exact ⟨hw.permSig.1 _ hb, by rw [wvtx_sig hw ⟨b, hb⟩]; exact hr⟩
    · refine ⟨hw.alp_mem _ hb, ?_⟩
      by_cases hv : wvtx hw ⟨b, hb⟩ = wvtx hw ⟨m.alp b, hw.alp_mem _ hb⟩
      · rw [← hv]; exact hr
      · refine hr.trans (SimpleGraph.Adj.reachable ?_)
        exact ⟨hv, Or.inl ⟨⟨b, hb⟩, htb, rfl, rfl⟩⟩

theorem wtreeGraph_connected (hw : TreeWF m) (hc : ∀ d ∈ m.dom, TConn m m.c1 d) :
    (wtreeGraph hw).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨wvtx hw ⟨m.c1, hw.c1_mem⟩⟩⟩
  have hall : ∀ v : WVtx hw, (wtreeGraph hw).Reachable (wvtx hw ⟨m.c1, hw.c1_mem⟩) v := by
    intro v
    induction v using Quotient.ind with
    | _ a =>
      obtain ⟨hd, hr⟩ := wreachable_of_tconn hw (hc a.1 a.2)
      exact hr
  intro u v
  exact (hall u).symm.trans (hall v)

/-- the tree edges, counted by the darts with the smaller index: exactly half of the tree darts -/
theorem wcard_tree_half (hw : TreeWF m) :
    ∃ A : Finset D, (∀ a ∈ A, a ∈ m.dom ∧ m.tree a = true) ∧
      (∀ b ∈ m.dom, m.tree b = true → ∃ a ∈ A, a = b ∨ a = m.alp b) ∧
      2 * A.card = (m.dom.filter fun d => m.tree d).length := by
  classical
  let TD : Finset D := m.dom.toFinset.filter fun d => m.tree d
  have hTD : (m.dom.filter fun d => m.tree d).length = TD.card := by
    rw [← List.toFinset_card_of_nodup (hw.nodup.filter _)]
    congr 1
    ext a
    simp [TD]
  let A : Finset D := TD.filter fun d => m.dom.idxOf d < m.dom.idxOf (m.alp d)
  let A' : Finset D := TD.filter fun d => ¬ m.dom.idxOf d < m.dom.idxOf (m.alp d)
  have hmemTD : ∀ a, a ∈ TD ↔ a ∈ m.dom ∧ m.tree a = true := by intro a; simp [TD]
  have hne : ∀ a ∈ TD, m.dom.idxOf a ≠ m.dom.idxOf (m.alp a) := by
    intro a ha heq
    rw [hmemTD] at ha
    exact (hw.tree_alp a ha.1 ha.2).2 ((List.idxOf_inj ha.1).1 heq).symm
  have hcardsum : A.card + A'.card = TD.card := Finset.card_filter_add_card_filter_not _
  have hcardeq : A.card = A'.card := by
    apply Finset.card_bij (fun a _ => m.alp a)
    · intro a ha
      simp only [A, A', Finset.mem_filter, hmemTD] at ha ⊢
      obtain ⟨⟨hd, ht⟩, hlt⟩ := ha
      have hne' := hne a ((hmemTD a).2 ⟨hd, ht⟩)
      refine ⟨⟨hw.alp_mem _ hd, (hw.tree_alp a hd ht).1⟩, ?_⟩
      rw [hw.alp_alp _ hd]; omega
    · intro a ha b hb hab
      simp only [A, Finset.mem_filter, hmemTD] at ha hb
      rw [← hw.alp_alp _ ha.1.1, hab, hw.alp_alp _ hb.1.1]
    · intro b hb
      simp only [A, A', Finset.mem_filter, hmemTD] at hb ⊢
      obtain ⟨⟨hd, ht⟩, hlt⟩ := hb
      have hne' := hne b ((hmemTD b).2 ⟨hd, ht⟩)
      refine ⟨m.alp b, ⟨⟨hw.alp_mem _ hd, (hw.tree_alp b hd ht).1⟩, ?_⟩, hw.alp_alp _ hd⟩
      rw [hw.alp_alp _ hd]; omega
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
      refine ⟨⟨hw.alp_mem _ hb, (hw.tree_alp b hb ht).1⟩, ?_⟩
      rw [hw.alp_alp _ hb]; omega
  · rw [hTD]; omega

/-- **edge count**: a weak tree datum whose tree connects every dart to `c1` has `V ≤ E + 1`
(`E` the number of tree edges), and its number of tree darts is `2 E`. -/
theorem TreeWF.card_vertices_le (hw : TreeWF m) (hc : ∀ d ∈ m.dom, TConn m m.c1 d) :
    ∃ E : ℕ, (m.dom.filter fun d => m.tree d).length = 2 * E ∧ m.orbCount m.sig ≤ E + 1 := by
  classical
  obtain ⟨A, hA1, hA2, hA3⟩ := wcard_tree_half hw
  refine ⟨A.card, hA3.symm, ?_⟩
  have hfin : Finite (WVtx hw) := inferInstance
  have hV : Nat.card (WVtx hw) = m.orbCount m.sig :=
    (orbCount_eq_cycCount hw.nodup hw.permSig).symm
  have hle := (wtreeGraph_connected hw hc).card_vert_le_card_edgeSet_add_one
  let g : D → Sym2 (WVtx hw) := fun a =>
    if ha : a ∈ m.dom then s(wvtx hw ⟨a, ha⟩, wvtx hw ⟨m.alp a, hw.alp_mem _ ha⟩)
    else s(wvtx hw ⟨m.c1, hw.c1_mem⟩, wvtx hw ⟨m.c1, hw.c1_mem⟩)
  have hsub : (wtreeGraph hw).edgeSet ⊆ g '' (A : Set D) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      have key : ∀ (u v : WVtx hw), wtreeAdj hw u v → s(u, v) ∈ g '' (A : Set D) := by
        rintro u v ⟨a, ht, rfl, rfl⟩
        obtain ⟨a', ha', hor⟩ := hA2 a.1 a.2 ht
        refine ⟨a', ha', ?_⟩
        have ha'd := (hA1 a' ha').1
        rcases hor with rfl | rfl
        · simp only [g, ha'd, dite_true]
        · simp only [g, ha'd, dite_true]
          have e : wvtx hw ⟨m.alp (m.alp a.1), hw.alp_mem _ ha'd⟩ = wvtx hw a := by
            congr 1; exact Subtype.ext (hw.alp_alp _ a.2)
          rw [e, Sym2.eq_swap]
      rcases he.2 with h1 | h1
      · exact key u v h1
      · rw [Sym2.eq_swap]; exact key v u h1
  have hcard : Nat.card (wtreeGraph hw).edgeSet ≤ A.card := by
    rw [Nat.card_coe_set_eq]
    calc Set.ncard (wtreeGraph hw).edgeSet ≤ Set.ncard (g '' (A : Set D)) :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ Set.ncard (A : Set D) := Set.ncard_image_le (Finset.finite_toSet A)
      _ = A.card := Set.ncard_coe_finset A
  omega

end DirectedUST.Mullin
