module

public import DirectedUST.Infrastructure.Mullin.Infinite.Monotone
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_upperVertices

/-!
# The interface lemma (S) (packet TP5)

A dart of `M̄(t_{s+k})` born after stage `s` whose tail is a vertex of `m_s` has its tail at `u_s`
or on the red arc `∂^L t_s` (`interface_tail`, S3), hence in the frozen `upperVertices`
(`interface_tail_upper`).

Proof: the red-path invariant `IfInv s0 s` of the stages `s ≥ s0` (all steps are append-only):
the active vertex `u_s`, the tails of the new darts of the left stack, and the tails of the darts
born later lie in `IfAllowed s0`: a vertex born after `s0`, `u_{s0}`, or the tail of a red dart of
the left stack of `s0`.  A pop moves `u` to the tail of the popped red dart, which is either an old
red dart or a new dart whose tail is allowed; a push creates a new vertex; the new darts of a step
have their tail at the active vertex or at the new vertex.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

/-- the vertices on the red arc `∂^L t_s` of the stage -/
def redArcVerts (s : MullinTriangulation) : List ℕ :=
  s.toData.upperLeft.flatMap fun x => [s.tailM x, s.headM x]

namespace StageExt

variable {s0 s s' : MullinTriangulation}

end StageExt

variable {s0 s s' : MullinTriangulation}

theorem tailM_inr_new_pushR (hs : WF s) (j : ℕ) (c : EdgeColor) (hj : j = s.tris.length + 1) :
    (s.pushR j c).tailM (Sum.inr j) = s.dtail s.act := by
  have ho := pushR_appendOnly s j c
  have hact := hs.act_lt
  have d1 : (s.pushR j c).dtail s.act = s.dtail s.act := ho.dtail_old hact
  have hu := hs.dtail_lt hact
  have d2 : (s.pushR j c).dtail (2 * s.edges.length + 1) = s.dhead s.act :=
    (new_dart0 s (s.pushR j c) ⟨c, s.vred.length, s.dhead s.act, j⟩
      [⟨.green, s.dtail s.act, s.vred.length, j⟩] rfl).2.2.2.2.1
  have d3 : (s.pushR j c).dtail (2 * (s.edges.length + 1) + 1) = s.vred.length := by
    have := (new_dart1 s (s.pushR j c) ⟨c, s.vred.length, s.dhead s.act, j⟩
      ⟨.green, s.dtail s.act, s.vred.length, j⟩ [] rfl).2.2.2.2.1
    rw [show 2 * (s.edges.length + 1) + 1 = 2 * s.edges.length + 3 by omega]; exact this
  have hvr : (s.pushR j c).vred = s.vred ++ [false] := rfl
  have hred : (s.pushR j c).vred[s.dtail s.act]! = true := by
    rw [hvr, wf_getElem!_append_left _ _ hu]; exact hs.act_tail_red
  change (s.pushR j c).redV ((s.pushR j c).tri j) = _
  rw [pushR_tri_new s hj c]
  unfold MullinTriangulation.redV
  simp only [TTri.darts, List.map_cons, List.map_nil, d1, d2, d3, List.find?_cons, hred]
  simp

/-- the tail of a red dart of the left stack is on the red arc `∂^L t_s` -/
theorem dtail_red_mem_redArcVerts (xs : List Step) {d : ℕ}
    (hd : d ∈ (MullinTriangulation.ofWalk xs).lst)
    (hr : (MullinTriangulation.ofWalk xs).dcol d = .red) :
    (MullinTriangulation.ofWalk xs).dtail d ∈ redArcVerts (MullinTriangulation.ofWalk xs) := by
  set S := MullinTriangulation.ofWalk xs with hS
  obtain ⟨c, e, hcol⟩ := (ofWalk_wf xs).lcol
  obtain ⟨l1, l2, hl, h1, h2⟩ := List.map_eq_append_iff.1 hcol
  have hy : ∀ x ∈ l2, S.dcol x = .yellow := fun x hx => by
    have : S.dcol x ∈ List.replicate e EdgeColor.yellow := by
      rw [← h2]; exact List.mem_map_of_mem hx
    exact List.eq_of_mem_replicate this
  have hrd : ∀ x ∈ l1, S.dcol x = .red := fun x hx => by
    have : S.dcol x ∈ List.replicate c EdgeColor.red := by
      rw [← h1]; exact List.mem_map_of_mem hx
    exact List.eq_of_mem_replicate this
  have hdl1 : d ∈ l1 := by
    rw [hl] at hd
    rcases List.mem_append.1 hd with h | h
    · exact h
    · have := hy d h; rw [hr] at this; exact absurd this (by decide)
  have hvidx : S.toData.vidx = l2.length := by
    change S.lowerLeft.length = _
    unfold MullinTriangulation.lowerLeft
    rw [hl, List.reverse_append, List.filter_append,
      List.filter_eq_self.2 (fun x hx => by simpa using hy x (List.mem_reverse.1 hx)),
      List.filter_eq_nil_iff.2 (fun x hx => by simp [hrd x (List.mem_reverse.1 hx)])]
    simp
  have hup : S.toData.upperLeft = l1.reverse.map Sum.inl := by
    unfold MData.upperLeft
    rw [ofWalk_baSeg xs, hvidx, hl, List.reverse_append, List.map_append]
    have : l2.length = (l2.reverse.map (Sum.inl : ℕ → MDart)).length := by simp
    rw [this, List.drop_left]
  unfold redArcVerts
  rw [hup, List.mem_flatMap]
  exact ⟨Sum.inl d, List.mem_map.2 ⟨d, List.mem_reverse.2 hdl1, rfl⟩,
    by simp [MullinTriangulation.tailM]⟩

/-- `x² = u_n`: the tail of the corner `C²` is the active vertex -/
theorem tailM_endM_ofWalk {xs : List Step} (hxs : xs ≠ []) :
    (MullinTriangulation.ofWalk xs).tailM (MullinTriangulation.ofWalk xs).endM =
      (MullinTriangulation.ofWalk xs).u := by
  have hs := ofWalk_wf xs
  have hE := ofWalk_two_le_edges hxs
  rcases hs.nextFrom_cases hE hs.act_lt hs.act_tail_red with
    ⟨d, hd, -, -, htl⟩ | ⟨t, ht, hd, -, hr⟩
  · have e : (MullinTriangulation.ofWalk xs).endM = Sum.inl d := hd
    rw [e]; exact htl
  · have e : (MullinTriangulation.ofWalk xs).endM = Sum.inr t.birth := hd
    rw [e]
    change (MullinTriangulation.ofWalk xs).redV ((MullinTriangulation.ofWalk xs).tri t.birth) = _
    rw [(hs.tri_birth_mem ht).2.2]
    exact hr

end DirectedUST.Mullin
