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

/-- `s` extends `s0` by appending edges and vertices (the cumulative form of `AppendOnly`) -/
def StageExt (s0 s : MullinTriangulation) : Prop :=
  (∃ ex, s.edges = s0.edges ++ ex) ∧ ∃ vs, s.vred = s0.vred ++ vs

namespace StageExt

variable {s0 s s' : MullinTriangulation}

theorem refl (s : MullinTriangulation) : StageExt s s := ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem step (h : StageExt s0 s) {new : List TEdge} {T : TTri} (ho : AppendOnly s s' new T) :
    StageExt s0 s' := by
  obtain ⟨⟨ex, he⟩, ⟨vs, hv⟩⟩ := h
  obtain ⟨vs', hv'⟩ := ho.vred
  exact ⟨⟨ex ++ new, by rw [ho.edges, he, List.append_assoc]⟩,
    ⟨vs ++ vs', by rw [hv', hv, List.append_assoc]⟩⟩

theorem edges_le (h : StageExt s0 s) : s0.edges.length ≤ s.edges.length := by
  obtain ⟨⟨ex, he⟩, -⟩ := h; rw [he]; simp

theorem vred_le (h : StageExt s0 s) : s0.vred.length ≤ s.vred.length := by
  obtain ⟨-, ⟨vs, hv⟩⟩ := h; rw [hv]; simp

theorem dtail_old (h : StageExt s0 s) {d : ℕ} (hd : d < 2 * s0.edges.length) :
    s.dtail d = s0.dtail d := by
  obtain ⟨⟨ex, he⟩, -⟩ := h
  exact dtail_of_edges_append s0 s ex he (by omega)

theorem dcol_old (h : StageExt s0 s) {d : ℕ} (hd : d < 2 * s0.edges.length) :
    s.dcol d = s0.dcol d := by
  obtain ⟨⟨ex, he⟩, -⟩ := h
  exact dcol_of_edges_append s0 s ex he (by omega)

end StageExt

/-- the vertices an old vertex or a dart born later may attach to: new vertices, `u_s`, and the
tails of the red darts of the left stack of `s0` -/
def IfAllowed (s0 : MullinTriangulation) (v : ℕ) : Prop :=
  s0.vred.length ≤ v ∨ v = s0.u ∨ ∃ d ∈ s0.lst, s0.dcol d = .red ∧ v = s0.dtail d

/-- the red-path invariant of the stages `s ≥ s0` -/
structure IfInv (s0 s : MullinTriangulation) : Prop where
  ext : StageExt s0 s
  u : IfAllowed s0 s.u
  lst : ∀ q ∈ s.lst, q ∈ s0.lst ∨ (2 * s0.edges.length ≤ q ∧ IfAllowed s0 (s.dtail q))
  darts : ∀ x ∈ s.mdarts, x ∉ s0.mdarts → IfAllowed s0 (s.tailM x)

theorem IfInv.refl (s : MullinTriangulation) : IfInv s s :=
  ⟨StageExt.refl s, Or.inr (Or.inl rfl), fun _ hq => Or.inl hq, fun _ hx hn => absurd hx hn⟩

variable {s0 s s' : MullinTriangulation}

/-- the tail of an old dart of the left stack, one step later -/
theorem IfInv.lst_old (hs : WF s) {new : List TEdge} {T : TTri} (ho : AppendOnly s s' new T)
    (hI : IfInv s0 s) {q : ℕ} (hq : q ∈ s.lst) :
    q ∈ s0.lst ∨ (2 * s0.edges.length ≤ q ∧ IfAllowed s0 (s'.dtail q)) := by
  rw [ho.dtail_old (hs.lst_lt q hq)]
  exact hI.lst q hq

theorem IfInv.darts_old (hs : WF s) {new : List TEdge} {T : TTri} (ho : AppendOnly s s' new T)
    (hI : IfInv s0 s) {x : MDart} (hx : x ∈ s.mdarts) (hn : x ∉ s0.mdarts) :
    IfAllowed s0 (s'.tailM x) := by
  rw [ho.tailM_old hs hx]
  exact hI.darts x hx hn

theorem IfInv.pushL (hs : WF s) (hI : IfInv s0 s) {j : ℕ} {c : EdgeColor}
    (hc : c = .red ∨ c = .yellow) : IfInv s0 (s.pushL j c) := by
  have ho := pushL_appendOnly s j c
  have hE := hI.ext.edges_le
  have hV := hI.ext.vred_le
  have n0 := new_dart0 s (s.pushL j c) ⟨c, s.dtail s.act, s.vred.length, j⟩
    [⟨.green, s.vred.length, s.dhead s.act, j⟩] rfl
  have n1 := new_dart1 s (s.pushL j c) ⟨c, s.dtail s.act, s.vred.length, j⟩
    ⟨.green, s.vred.length, s.dhead s.act, j⟩ [] rfl
  refine ⟨hI.ext.step ho, ?_, ?_, ?_⟩
  · left
    have : (s.pushL j c).u = s.vred.length := by
      change (s.pushL j c).dtail (2 * (s.edges.length + 1)) = _
      rw [show 2 * (s.edges.length + 1) = 2 * s.edges.length + 2 by omega]
      exact n1.2.1
    rw [this]; exact hV
  · intro q hq
    have hq' : q = 2 * s.edges.length ∨ q ∈ s.lst := by
      simpa [MullinTriangulation.pushL] using hq
    rcases hq' with rfl | hq'
    · right
      refine ⟨by omega, ?_⟩
      rw [n0.2.1]
      exact hI.u
    · exact hI.lst_old hs ho hq'
  · intro x hx hn
    by_cases hxs : x ∈ s.mdarts
    · exact hI.darts_old hs ho hxs hn
    · have hx' := hx
      rw [pushL_mdarts hs j hc] at hx'
      rw [mdarts_eq] at hxs
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx' hxs
      have : x = Sum.inl (2 * s.edges.length) ∨ x = Sum.inl (2 * s.edges.length + 1) := by tauto
      rcases this with rfl | rfl
      · change IfAllowed s0 ((s.pushL j c).dtail _)
        rw [n0.2.1]; exact hI.u
      · change IfAllowed s0 ((s.pushL j c).dtail _)
        rw [n0.2.2.2.2.1]
        exact Or.inl hV


theorem IfInv.popL (hs : WF s) (h0 : WF s0) (hI : IfInv s0 s) {j p : ℕ} {rest : List ℕ}
    (hl : s.lst = p :: rest) (hp : s.dcol p = .red) : IfInv s0 (s.popL j p rest) := by
  have ho := popL_appendOnly s j p rest
  have n0 := new_dart0 s (s.popL j p rest) ⟨.green, s.dtail p, s.dhead s.act, j⟩ [] rfl
  have hpmem : p ∈ s.lst := by rw [hl]; simp
  refine ⟨hI.ext.step ho, ?_, ?_, ?_⟩
  · have : (s.popL j p rest).u = s.dtail p := by
      change (s.popL j p rest).dtail (2 * s.edges.length) = _
      exact n0.2.1
    rw [this]
    rcases hI.lst p hpmem with h1 | ⟨-, h1⟩
    · right; right
      refine ⟨p, h1, ?_, ?_⟩
      · rw [← hI.ext.dcol_old (h0.lst_lt p h1)]; exact hp
      · exact hI.ext.dtail_old (h0.lst_lt p h1)
    · exact h1
  · intro q hq
    have hq' : q ∈ s.lst := by
      rw [hl]; exact List.mem_cons_of_mem _ (by simpa [MullinTriangulation.popL] using hq)
    exact hI.lst_old hs ho hq'
  · intro x hx hn
    have hxs : x ∈ s.mdarts := by
      rw [mdarts_eq]
      have : x ∈ (s.popL j p rest).mdarts := hx
      rwa [mdarts_eq, popL_inlDarts hs j p rest, popL_inrDarts hs j hl hp] at this
    exact hI.darts_old hs ho hxs hn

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

theorem tailM_inr_new_popR (hs : WF s) (j q : ℕ) (rest : List ℕ) (hrst : s.rst = q :: rest)
    (hj : j = s.tris.length + 1) :
    (s.popR j q rest).tailM (Sum.inr j) = s.dtail s.act := by
  have ho := popR_appendOnly s j q rest
  have hq_lt : q < 2 * s.edges.length := hs.rst_lt q (by rw [hrst]; simp)
  have hact := hs.act_lt
  have d1 : (s.popR j q rest).dtail s.act = s.dtail s.act := ho.dtail_old hact
  have d2 : (s.popR j q rest).dtail q = s.dtail q := ho.dtail_old hq_lt
  have d3 : (s.popR j q rest).dtail (2 * s.edges.length + 1) = s.dhead q :=
    (new_dart0 s (s.popR j q rest) ⟨.green, s.dtail s.act, s.dhead q, j⟩ [] rfl).2.2.2.2.1
  have hv : (s.popR j q rest).vred = s.vred := rfl
  have hred := hs.act_tail_red
  change (s.popR j q rest).redV ((s.popR j q rest).tri j) = _
  rw [popR_tri_new s hj q rest]
  unfold MullinTriangulation.redV
  simp only [TTri.darts, List.map_cons, List.map_nil, d1, d2, d3, hv, List.find?_cons, hred]
  simp

theorem IfInv.pushR (hs : WF s) (hI : IfInv s0 s) {j : ℕ} (hj : j = s.tris.length + 1)
    {c : EdgeColor} (hc : c = .blue ∨ c = .purple) : IfInv s0 (s.pushR j c) := by
  have ho := pushR_appendOnly s j c
  have n1 := new_dart1 s (s.pushR j c) ⟨c, s.vred.length, s.dhead s.act, j⟩
    ⟨.green, s.dtail s.act, s.vred.length, j⟩ [] rfl
  refine ⟨hI.ext.step ho, ?_, ?_, ?_⟩
  · have : (s.pushR j c).u = s.u := by
      change (s.pushR j c).dtail (2 * (s.edges.length + 1)) = _
      rw [show 2 * (s.edges.length + 1) = 2 * s.edges.length + 2 by omega]
      exact n1.2.1
    rw [this]; exact hI.u
  · intro q hq
    exact hI.lst_old hs ho (by simpa [MullinTriangulation.pushR] using hq)
  · intro x hx hn
    by_cases hxs : x ∈ s.mdarts
    · exact hI.darts_old hs ho hxs hn
    · have hx' := hx
      rw [pushR_mdarts hs j hc] at hx'
      rw [mdarts_eq] at hxs
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx' hxs
      have : x = Sum.inr j := by tauto
      subst this
      rw [tailM_inr_new_pushR hs j c hj]
      exact hI.u

theorem IfInv.popR (hs : WF s) (hI : IfInv s0 s) {j : ℕ} (hj : j = s.tris.length + 1)
    {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest) (hq : s.dcol q = .blue) :
    IfInv s0 (s.popR j q rest) := by
  have ho := popR_appendOnly s j q rest
  have n0 := new_dart0 s (s.popR j q rest) ⟨.green, s.dtail s.act, s.dhead q, j⟩ [] rfl
  refine ⟨hI.ext.step ho, ?_, ?_, ?_⟩
  · have : (s.popR j q rest).u = s.u := by
      change (s.popR j q rest).dtail (2 * s.edges.length) = _
      exact n0.2.1
    rw [this]; exact hI.u
  · intro q' hq'
    exact hI.lst_old hs ho (by simpa [MullinTriangulation.popR] using hq')
  · intro x hx hn
    by_cases hxs : x ∈ s.mdarts
    · exact hI.darts_old hs ho hxs hn
    · have hx' := hx
      rw [popR_mdarts hs hrst hq] at hx'
      rw [mdarts_eq] at hxs
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx' hxs
      have : x = Sum.inr j := by tauto
      subst this
      rw [tailM_inr_new_popR hs j q rest hrst hj]
      exact hI.u

theorem IfInv.step (hs : WF s) (h0 : WF s0) (hI : IfInv s0 s) {j : ℕ} (hj : j = s.tris.length + 1)
    (x : Step) : IfInv s0 (s.step j x) := by
  rcases step_cases s j x with ⟨rfl, hst⟩ | ⟨rfl, hst⟩ | ⟨rfl, p, rest, hl, hp, hst⟩ |
    ⟨rfl, hn, hst⟩ | ⟨rfl, q, rest, hr, hq, hst⟩ | ⟨rfl, hn, hst⟩
  · rw [hst]; exact hI.pushL hs (Or.inl rfl)
  · rw [hst]; exact hI.pushR hs hj (Or.inl rfl)
  · rw [hst]; exact hI.popL hs h0 hl hp
  · rw [hst]; exact hI.pushL hs (Or.inr rfl)
  · rw [hst]; exact hI.popR hs hj hr hq
  · rw [hst]; exact hI.pushR hs hj (Or.inr rfl)

theorem ofWalk_ifInv (xs zs : List Step) :
    IfInv (MullinTriangulation.ofWalk xs) (MullinTriangulation.ofWalk (xs ++ zs)) := by
  induction zs using List.reverseRecOn with
  | nil => simpa using IfInv.refl _
  | append_singleton zs z ih =>
    rw [← List.append_assoc, ofWalk_append_singleton]
    refine ih.step (ofWalk_wf _) (ofWalk_wf _) ?_ z
    rw [tris_length_ofWalk]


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

theorem interface_tail (xs zs : List Step) (_hxs : xs ≠ []) {x : MDart}
    (hx : x ∈ (MullinTriangulation.ofWalk (xs ++ zs)).mdarts)
    (hnew : x ∉ (MullinTriangulation.ofWalk xs).mdarts)
    (hv : IsVert xs ((MullinTriangulation.ofWalk (xs ++ zs)).tailM x)) :
    (MullinTriangulation.ofWalk (xs ++ zs)).tailM x = (MullinTriangulation.ofWalk xs).u ∨
      (MullinTriangulation.ofWalk (xs ++ zs)).tailM x ∈
        redArcVerts (MullinTriangulation.ofWalk xs) := by
  have hI := (ofWalk_ifInv xs zs).darts x hx hnew
  have hs := ofWalk_wf xs
  have hlt : ∀ v, IsVert xs v → v < (MullinTriangulation.ofWalk xs).vred.length := by
    intro v hv
    rcases hv with rfl | hv
    · exact (hs.edge_lt _ (List.mem_of_getElem? hs.edge0)).1
    · exact (List.getElem?_eq_some_iff.1 hv).1
  rcases hI with h | h | ⟨d, hd, hr, hv'⟩
  · exact absurd (hlt _ hv) (by omega)
  · exact Or.inl h
  · right
    rw [hv']
    exact dtail_red_mem_redArcVerts xs hd hr

theorem interface_tail_upper (xs zs : List Step) (hxs : xs ≠ []) {x : MDart}
    (hx : x ∈ (MullinTriangulation.ofWalk (xs ++ zs)).mdarts)
    (hnew : x ∉ (MullinTriangulation.ofWalk xs).mdarts)
    (hv : IsVert xs ((MullinTriangulation.ofWalk (xs ++ zs)).tailM x)) :
    (MullinTriangulation.ofWalk (xs ++ zs)).tailM x ∈
      (MullinTriangulation.ofWalk xs).upperVertices := by
  unfold MullinTriangulation.upperVertices
  simp only [List.mem_eraseDups, List.mem_append, List.mem_singleton]
  rcases interface_tail xs zs hxs hx hnew hv with h | h
  · left; left
    change _ = (MullinTriangulation.ofWalk xs).tailM (MullinTriangulation.ofWalk xs).endM
    rw [tailM_endM_ofWalk hxs]; exact h
  · left; right
    exact h

end DirectedUST.Mullin
