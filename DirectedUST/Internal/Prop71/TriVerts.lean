module

public import DirectedUST.Internal.Prop71.Level

/-!
# The vertices of the triangle `Δ_j` (packet P71b)

`triVerts xs j` lists the tails of the three darts of `Δ_j`; its red vertices are exactly
`u_{j-1}` and `u_j` (`triVerts_red_iff`, local from `pushL/popL/pushR/popR`).
`triDeg`, `maxTriDeg`: the number of triangles `Δ_j`, `1 ≤ j ≤ n`, at a vertex, and its maximum
over the red vertices.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mated

theorem opt_of_bang {l : List Bool} {i : ℕ} (h : i < l.length) {b : Bool} (hb : l[i]! = b) :
    l[i]? = some b := by
  simpa [List.getElem?_eq_getElem h, List.getElem!_eq_getElem?_getD] using hb

theorem red_old {s s' : MullinTriangulation} {new : List TEdge} {T : TTri}
    (ho : AppendOnly s s' new T) {y : ℕ} (hy : y < s.vred.length) :
    s'.vred[y]? = s.vred[y]? := by
  obtain ⟨vs, h⟩ := ho.vred
  rw [h, List.getElem?_append_left hy]

theorem dhead_act_blue (w : List Step) :
    (MullinTriangulation.ofWalk w).vred[(MullinTriangulation.ofWalk w).dhead
      (MullinTriangulation.ofWalk w).act]? = some false :=
  opt_of_bang ((ofWalk_wf w).dhead_lt (ofWalk_wf w).act_lt) (ofWalk_wf w).act_head_blue

section TriOps

variable (s : MullinTriangulation) (hs : WF s) (j : ℕ)

include hs

theorem tri_pushL (c : EdgeColor) :
    ∃ T : TTri, (s.pushL j c).tris = s.tris ++ [T] ∧ T.birth = j ∧
      (∀ y ∈ T.darts.map (s.pushL j c).dtail, (s.pushL j c).vred[y]? = some true →
        y = s.u ∨ y = (s.pushL j c).u) ∧
      s.u ∈ T.darts.map (s.pushL j c).dtail ∧ (s.pushL j c).u ∈ T.darts.map (s.pushL j c).dtail := by
  have ho := pushL_appendOnly s j c
  have hact := hs.act_lt
  have hdh : s.vred[s.dhead s.act]? = some false := opt_of_bang (hs.dhead_lt hact) hs.act_head_blue
  have a1 : (s.pushL j c).dtail s.act = s.u := ho.dtail_old hact
  have a2 : (s.pushL j c).dtail (2 * (s.edges.length + 1) + 1) = s.dhead s.act :=
    (new_dart1 s (s.pushL j c) ⟨c, s.dtail s.act, s.vred.length, j⟩
      ⟨.green, s.vred.length, s.dhead s.act, j⟩ [] rfl).2.2.2.2.1
  have a3 : (s.pushL j c).dtail (2 * s.edges.length + 1) = s.vred.length :=
    (new_dart0 s (s.pushL j c) ⟨c, s.dtail s.act, s.vred.length, j⟩
      [⟨.green, s.vred.length, s.dhead s.act, j⟩] rfl).2.2.2.2.1
  have hl : (⟨s.act, 2 * (s.edges.length + 1) + 1, 2 * s.edges.length + 1, j⟩ : TTri).darts.map
      (s.pushL j c).dtail = [s.u, s.dhead s.act, s.vred.length] := by
    simp [TTri.darts, a1, a2, a3]
  refine ⟨⟨s.act, 2 * (s.edges.length + 1) + 1, 2 * s.edges.length + 1, j⟩, ho.tris, rfl, ?_, ?_, ?_⟩
  · rw [hl, pushL_u]
    intro y hy hred
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact Or.inl rfl
    · rw [red_old ho (hs.dhead_lt hact), hdh] at hred
      exact absurd (Option.some.inj hred) (by decide)
    · exact Or.inr rfl
  · rw [hl]; simp
  · rw [hl, pushL_u]; simp

theorem tri_pushR (c : EdgeColor) :
    ∃ T : TTri, (s.pushR j c).tris = s.tris ++ [T] ∧ T.birth = j ∧
      (∀ y ∈ T.darts.map (s.pushR j c).dtail, (s.pushR j c).vred[y]? = some true →
        y = s.u ∨ y = (s.pushR j c).u) ∧
      s.u ∈ T.darts.map (s.pushR j c).dtail ∧ (s.pushR j c).u ∈ T.darts.map (s.pushR j c).dtail := by
  have ho := pushR_appendOnly s j c
  have hact := hs.act_lt
  have hdh : s.vred[s.dhead s.act]? = some false := opt_of_bang (hs.dhead_lt hact) hs.act_head_blue
  have a1 : (s.pushR j c).dtail s.act = s.u := ho.dtail_old hact
  have a2 : (s.pushR j c).dtail (2 * s.edges.length + 1) = s.dhead s.act :=
    (new_dart0 s (s.pushR j c) ⟨c, s.vred.length, s.dhead s.act, j⟩
      [⟨.green, s.dtail s.act, s.vred.length, j⟩] rfl).2.2.2.2.1
  have a3 : (s.pushR j c).dtail (2 * (s.edges.length + 1) + 1) = s.vred.length :=
    (new_dart1 s (s.pushR j c) ⟨c, s.vred.length, s.dhead s.act, j⟩
      ⟨.green, s.dtail s.act, s.vred.length, j⟩ [] rfl).2.2.2.2.1
  have hl : (⟨s.act, 2 * s.edges.length + 1, 2 * (s.edges.length + 1) + 1, j⟩ : TTri).darts.map
      (s.pushR j c).dtail = [s.u, s.dhead s.act, s.vred.length] := by
    simp [TTri.darts, a1, a2, a3]
  refine ⟨⟨s.act, 2 * s.edges.length + 1, 2 * (s.edges.length + 1) + 1, j⟩, ho.tris, rfl, ?_, ?_, ?_⟩
  · rw [hl, pushR_u]
    intro y hy hred
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact Or.inl rfl
    · rw [red_old ho (hs.dhead_lt hact), hdh] at hred
      exact absurd (Option.some.inj hred) (by decide)
    · exfalso
      have : (s.pushR j c).vred[s.vred.length]? = some false := by
        obtain ⟨vs, h⟩ := ho.vred
        have hvs : vs = [false] := by
          have : (s.pushR j c).vred = s.vred ++ [false] := rfl
          rw [this] at h
          exact (List.append_cancel_left h).symm
        rw [h, hvs]; simp
      rw [this] at hred
      exact absurd (Option.some.inj hred) (by decide)
  · rw [hl]; simp
  · rw [hl, pushR_u]; simp

theorem tri_popL (p : ℕ) (rest : List ℕ) (hl : s.lst = p :: rest) :
    ∃ T : TTri, (s.popL j p rest).tris = s.tris ++ [T] ∧ T.birth = j ∧
      (∀ y ∈ T.darts.map (s.popL j p rest).dtail, (s.popL j p rest).vred[y]? = some true →
        y = s.u ∨ y = (s.popL j p rest).u) ∧
      s.u ∈ T.darts.map (s.popL j p rest).dtail ∧
      (s.popL j p rest).u ∈ T.darts.map (s.popL j p rest).dtail := by
  have ho := popL_appendOnly s j p rest
  have hact := hs.act_lt
  have hplt : p < 2 * s.edges.length := hs.lst_lt p (by rw [hl]; exact List.mem_cons_self)
  have hdh : s.vred[s.dhead s.act]? = some false := opt_of_bang (hs.dhead_lt hact) hs.act_head_blue
  have a1 : (s.popL j p rest).dtail s.act = s.u := ho.dtail_old hact
  have a2 : (s.popL j p rest).dtail p = s.dtail p := ho.dtail_old hplt
  have a3 : (s.popL j p rest).dtail (2 * s.edges.length + 1) = s.dhead s.act :=
    (new_dart0 s (s.popL j p rest) ⟨.green, s.dtail p, s.dhead s.act, j⟩ [] rfl).2.2.2.2.1
  have hl' : (⟨p, s.act, 2 * s.edges.length + 1, j⟩ : TTri).darts.map (s.popL j p rest).dtail =
      [s.dtail p, s.u, s.dhead s.act] := by
    simp [TTri.darts, a1, a2, a3]
  refine ⟨⟨p, s.act, 2 * s.edges.length + 1, j⟩, ho.tris, rfl, ?_, ?_, ?_⟩
  · rw [hl', popL_u]
    intro y hy hred
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · rw [red_old ho (hs.dhead_lt hact), hdh] at hred
      exact absurd (Option.some.inj hred) (by decide)
  · rw [hl']; simp
  · rw [hl', popL_u]; simp

theorem tri_popR (q : ℕ) (rest : List ℕ) (hr : s.rst = q :: rest) (hq : s.dcol q = .blue) :
    ∃ T : TTri, (s.popR j q rest).tris = s.tris ++ [T] ∧ T.birth = j ∧
      (∀ y ∈ T.darts.map (s.popR j q rest).dtail, (s.popR j q rest).vred[y]? = some true →
        y = s.u ∨ y = (s.popR j q rest).u) ∧
      s.u ∈ T.darts.map (s.popR j q rest).dtail ∧
      (s.popR j q rest).u ∈ T.darts.map (s.popR j q rest).dtail := by
  have ho := popR_appendOnly s j q rest
  have hact := hs.act_lt
  have hqlt : q < 2 * s.edges.length := hs.rst_lt q (by rw [hr]; exact List.mem_cons_self)
  have hbp := hs.bp_dart hqlt (Or.inl hq)
  have hq1 : s.vred[s.dtail q]? = some false :=
    opt_of_bang (hs.dtail_lt hqlt) hbp.1
  have hq2 : s.vred[s.dhead q]? = some false :=
    opt_of_bang (hs.dhead_lt hqlt) hbp.2
  have a1 : (s.popR j q rest).dtail s.act = s.u := ho.dtail_old hact
  have a2 : (s.popR j q rest).dtail q = s.dtail q := ho.dtail_old hqlt
  have a3 : (s.popR j q rest).dtail (2 * s.edges.length + 1) = s.dhead q :=
    (new_dart0 s (s.popR j q rest) ⟨.green, s.dtail s.act, s.dhead q, j⟩ [] rfl).2.2.2.2.1
  have hl' : (⟨s.act, q, 2 * s.edges.length + 1, j⟩ : TTri).darts.map (s.popR j q rest).dtail =
      [s.u, s.dtail q, s.dhead q] := by
    simp [TTri.darts, a1, a2, a3]
  refine ⟨⟨s.act, q, 2 * s.edges.length + 1, j⟩, ho.tris, rfl, ?_, ?_, ?_⟩
  · rw [hl', popR_u]
    intro y hy hred
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact Or.inl rfl
    · rw [red_old ho (hs.dtail_lt hqlt), hq1] at hred
      exact absurd (Option.some.inj hred) (by decide)
    · rw [red_old ho (hs.dhead_lt hqlt), hq2] at hred
      exact absurd (Option.some.inj hred) (by decide)
  · rw [hl']; simp
  · rw [hl', popR_u]; simp

end TriOps

/-- The new triangle of one step: its red tails are `u` before and after the step. -/
theorem tri_step (w : List Step) (x : Step) :
    ∃ T : TTri, (MullinTriangulation.ofWalk (w ++ [x])).tris =
        (MullinTriangulation.ofWalk w).tris ++ [T] ∧ T.birth = w.length + 1 ∧
      (∀ y ∈ T.darts.map (MullinTriangulation.ofWalk (w ++ [x])).dtail,
        (MullinTriangulation.ofWalk (w ++ [x])).vred[y]? = some true →
          y = uV w ∨ y = uV (w ++ [x])) ∧
      uV w ∈ T.darts.map (MullinTriangulation.ofWalk (w ++ [x])).dtail ∧
      uV (w ++ [x]) ∈ T.darts.map (MullinTriangulation.ofWalk (w ++ [x])).dtail := by
  have hs := ofWalk_wf w
  have hu : uV (w ++ [x]) = ((MullinTriangulation.ofWalk w).step (w.length + 1) x).u := by
    rw [uV, ofWalk_append_singleton]
  rw [ofWalk_append_singleton, hu]
  rcases step_cases (MullinTriangulation.ofWalk w) (w.length + 1) x with ⟨rfl, hst⟩ | ⟨rfl, hst⟩ |
    ⟨rfl, p, rest, hl, -, hst⟩ | ⟨rfl, -, hst⟩ | ⟨rfl, q, rest, hr, hq, hst⟩ | ⟨rfl, -, hst⟩
  · rw [hst]; exact tri_pushL _ hs _ _
  · rw [hst]; exact tri_pushR _ hs _ _
  · rw [hst]; exact tri_popL _ hs _ p rest hl
  · rw [hst]; exact tri_pushL _ hs _ _
  · rw [hst]; exact tri_popR _ hs _ q rest hr hq
  · rw [hst]; exact tri_pushR _ hs _ _


/-! ### The vertices of `Δ_j` -/

/-- The tails of the three darts of the triangle `Δ_j` (`1 ≤ j ≤ n`) of `t_n`. -/
def triVerts (xs : List Step) (j : ℕ) : List ℕ :=
  ((MullinTriangulation.ofWalk xs).tris[j - 1]!).darts.map (MullinTriangulation.ofWalk xs).dtail

/-- The number of triangles `Δ_j`, `1 ≤ j ≤ n`, of `t_n` at the vertex `v`. -/
def triDeg (xs : List Step) (v : ℕ) : ℕ :=
  ((Finset.Icc 1 xs.length).filter fun j => v ∈ triVerts xs j).card

/-- The maximal number of triangles of `t_n` at a red vertex. -/
def maxTriDeg (xs : List Step) : ℕ :=
  ((Finset.range (MullinTriangulation.ofWalk xs).vred.length).filter
    fun v => (MullinTriangulation.ofWalk xs).vred[v]? = some true).sup (triDeg xs)

/-- The red vertices of `Δ_j` are exactly `u_{j-1}` and `u_j`. -/
theorem triVerts_red_iff (xs : List Step) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ xs.length) {v : ℕ}
    (hv : (MullinTriangulation.ofWalk xs).vred[v]? = some true) :
    v ∈ triVerts xs j ↔ v = uIdx xs (j - 1) ∨ v = uIdx xs j := by
  obtain ⟨x, hx⟩ : ∃ x, xs[j - 1]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hw : xs.take j = xs.take (j - 1) ++ [x] := by
    rw [show j = (j - 1) + 1 by omega, List.take_add_one, hx]
    simp
  have hwlen : (xs.take (j - 1)).length = j - 1 := by simp [List.length_take]; omega
  obtain ⟨T, hT1, hT2, hT3, hT4, hT5⟩ := tri_step (xs.take (j - 1)) x
  rw [← hw] at hT1 hT3 hT4 hT5
  have hs1 := ofWalk_wf (xs.take j)
  obtain ⟨⟨ve, hve⟩, ⟨ee, hee⟩, ⟨te, hte⟩⟩ := ofWalk_pref_take xs j
  have hlen0 : (MullinTriangulation.ofWalk (xs.take (j - 1))).tris.length = j - 1 := by
    rw [tris_length_ofWalk, hwlen]
  have hTt : (MullinTriangulation.ofWalk xs).tris[j - 1]? = some T := by
    rw [hte, hT1, List.append_assoc, List.getElem?_append_right (by omega), hlen0]
    simp
  have hTt' : (MullinTriangulation.ofWalk xs).tris[j - 1]! = T := by
    rw [List.getElem!_eq_getElem?_getD, hTt]; rfl
  have hdt : ∀ d ∈ T.darts, (MullinTriangulation.ofWalk xs).dtail d =
      (MullinTriangulation.ofWalk (xs.take j)).dtail d := by
    intro d hd
    have hlt : d < 2 * (MullinTriangulation.ofWalk (xs.take j)).edges.length :=
      hs1.tri_lt T (by rw [hT1]; simp) d hd
    exact dtail_of_edges_append _ _ ee hee (by omega)
  have htails : triVerts xs j = T.darts.map (MullinTriangulation.ofWalk (xs.take j)).dtail := by
    unfold triVerts
    rw [hTt']
    exact List.map_congr_left hdt
  have hu1 : uV (xs.take (j - 1)) = uIdx xs (j - 1) := rfl
  have hu2 : uV (xs.take j) = uIdx xs j := rfl
  rw [htails]
  constructor
  · intro hmem
    have hlt : v < (MullinTriangulation.ofWalk (xs.take j)).vred.length := by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hmem
      exact hs1.dtail_lt (hs1.tri_lt T (by rw [hT1]; simp) d hd)
    have hred : (MullinTriangulation.ofWalk (xs.take j)).vred[v]? = some true := by
      rw [hve, List.getElem?_append_left hlt] at hv; exact hv
    rcases hT3 v hmem hred with h | h
    · exact Or.inl (h.trans hu1)
    · exact Or.inr (h.trans hu2)
  · rintro (h | h)
    · rw [h, ← hu1]; exact hT4
    · rw [h, ← hu2]; exact hT5

end DirectedUST.Internal
