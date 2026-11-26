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

end DirectedUST.Mullin
