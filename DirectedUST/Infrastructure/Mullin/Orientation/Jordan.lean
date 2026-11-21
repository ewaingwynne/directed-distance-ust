module

public import DirectedUST.Infrastructure.Mullin.Orientation.Fan

/-!
# The combinatorial Jordan lemma (packet TP1, part 5)

`jordan_disjoint`: the faces on the left and on the right of a simple cycle `C` are disjoint.
The parity potential `pot h C` takes one value on all left seeds (`pot_left`, by the fan lemma)
and the other on all right seeds (`pot_right`, because the potential jumps across the edges of
`C`), and is constant along `FReach` steps (`freach_pot`).  `jordan_cover`: every face is on the
left or on the right, since the dual graph is connected and crossing an edge of `C` lands in a
seed.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

theorem pot_left (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) {x y : D} (hx : x ∈ C)
    (hy : y ∈ C) : pot h C (fc h x) = pot h C (fc h y) := by
  have key : ∀ z ∈ C,
      pot h C (fc h z) = pot h C (fc h (C[0]'(List.length_pos_iff.2 hC.ne_nil))) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := IsSimpleCycle.exists_idx hz
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi' : i < C.length := by omega
      have := pot_fan h hC hi'
      simp only [Nat.mod_eq_of_lt hi] at this
      rw [← this]
      exact ih hi' (List.getElem_mem _)
  rw [key x hx, key y hy]

theorem pot_right (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) {x : D} (hx : x ∈ C) :
    pot h C (fc h (m.alp x)) = pot h C (fc h x) + 1 := by
  have := pot_edge h hC (hC.mem_dom x hx).1
  rw [cind_pos (show OnC m C x from Or.inl hx)] at this
  revert this; generalize pot h C (fc h x) = a; generalize pot h C (fc h (m.alp x)) = b
  revert a b; decide

theorem freach_pot (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) {S : Set (Fc h)}
    {c : ZMod 2} (hS : ∀ f ∈ S, pot h C f = c) {f : Fc h} (hf : FReach h C S f) :
    pot h C f = c := by
  induction hf with
  | seed hf => exact hS _ hf
  | step x _ hx hfc hxC haxC ih =>
    rw [← pot_not_onC h hC hx (by rintro (h1 | h1) <;> contradiction), hfc]
    exact ih

/-- (J) combinatorial Jordan lemma: the left and the right faces of a simple cycle are disjoint -/
theorem jordan_disjoint (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) :
    Disjoint (LHat h C) (RHat h C) := by
  obtain ⟨x0, hx0⟩ : ∃ x, x ∈ C := List.exists_mem_of_ne_nil _ hC.ne_nil
  rw [Set.disjoint_left]
  intro f hL hR
  have h1 := freach_pot h hC (S := {g | ∃ x ∈ C, fc h x = g}) (c := pot h C (fc h x0))
    (by rintro g ⟨x, hx, rfl⟩; exact pot_left h hC hx hx0) hL
  have h2 := freach_pot h hC (S := {g | ∃ x ∈ C, fc h (m.alp x) = g})
    (c := pot h C (fc h x0) + 1)
    (by rintro g ⟨x, hx, rfl⟩; rw [pot_right h hC hx, pot_left h hC hx hx0]) hR
  rw [h1] at h2
  revert h2; generalize pot h C (fc h x0) = a; revert a; decide

/-- both faces of an edge are on a side of `C` as soon as one of them is -/
theorem edge_mem_union (h : m.IsMullin) {C : List D} {a : D}
    (ha : a ∈ m.dom) {f : Fc h} (hf : f = fc h a ∨ f = fc h (m.alp a))
    (hU : f ∈ LHat h C ∨ f ∈ RHat h C) :
    (fc h a ∈ LHat h C ∨ fc h a ∈ RHat h C) ∧
      (fc h (m.alp a) ∈ LHat h C ∨ fc h (m.alp a) ∈ RHat h C) := by
  by_cases hon : OnC m C a
  · rcases hon with hon | hon
    · exact ⟨Or.inl (FReach.seed ⟨a, hon, rfl⟩), Or.inr (FReach.seed ⟨a, hon, rfl⟩)⟩
    · refine ⟨Or.inr (FReach.seed ⟨m.alp a, hon, ?_⟩), Or.inl (FReach.seed ⟨m.alp a, hon, rfl⟩)⟩
      rw [h.alp_alp ha]
  · have hna : a ∉ C := fun e => hon (Or.inl e)
    have hna' : m.alp a ∉ C := fun e => hon (Or.inr e)
    have hna'' : m.alp (m.alp a) ∉ C := by rw [h.alp_alp ha]; exact hna
    have had := h.alp_mem ha
    rcases hf with rfl | rfl
    · rcases hU with hU | hU
      · exact ⟨Or.inl hU, Or.inl (FReach.step a hU ha rfl hna hna')⟩
      · exact ⟨Or.inr hU, Or.inr (FReach.step a hU ha rfl hna hna')⟩
    · have e : fc h a = fc h (m.alp (m.alp a)) := by rw [h.alp_alp ha]
      rcases hU with hU | hU
      · exact ⟨Or.inl (e ▸ FReach.step (m.alp a) hU had rfl hna' hna''), Or.inl hU⟩
      · exact ⟨Or.inr (e ▸ FReach.step (m.alp a) hU had rfl hna' hna''), Or.inr hU⟩

theorem jordan_cover (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) (f : Fc h) :
    f ∈ LHat h C ∨ f ∈ RHat h C := by
  obtain ⟨x0, hx0⟩ : ∃ x, x ∈ C := List.exists_mem_of_ne_nil _ hC.ne_nil
  have hr := (dualGraph_connected h).preconnected (fc h x0) f
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact Or.inl (FReach.seed ⟨x0, hx0, rfl⟩)
  | tail _ hadj ih =>
    rename_i g g'
    obtain ⟨-, hr | hr⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
    · obtain ⟨a, ha, h1, h2⟩ := hr
      have := edge_mem_union h (mem_ntS.1 ha).1 (Or.inl h1.symm) ih
      rw [← h2]; exact this.2
    · obtain ⟨a, ha, h1, h2⟩ := hr
      have := edge_mem_union h (mem_ntS.1 ha).1 (Or.inr h2.symm) ih
      rw [← h1]; exact this.1

end DirectedUST.Mullin
