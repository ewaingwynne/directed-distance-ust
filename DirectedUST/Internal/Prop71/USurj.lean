module

public import DirectedUST.Internal.Prop71.Arrow

/-!
# Surjectivity of `t ↦ u_t` and the first Mullin step (packet T12; shared with S6-E)

`exists_u_eq`: every vertex of the Mullin map `m_n` encoded by `xs` is some `u_t`, `0 ≤ t ≤ n`
(a red vertex is created by an `e1` step, or an `n1` step on an empty red stack, and then equals `u`
at that time).  `sdpE_u_zero_one`: `sdp(u_0, u_1) ≤ 1` whenever `xs` is non-empty (the first step is
`e1`/`n1`, giving a red dart `u_0 → u_1`, or `e2`/`n2`, giving `u_1 = u_0`).
-/

@[expose] public section

namespace DirectedUST.Internal

open Quiver DirectedDistances DirectedUST DirectedUST.Mullin DirectedUST.Mated
open scoped ENNReal

theorem getElem?_append_true {l : List Bool} {v : ℕ} (h : (l ++ [true])[v]? = some true) :
    l[v]? = some true ∨ v = l.length := by
  rw [List.getElem?_append] at h
  split_ifs at h with hlt
  · exact Or.inl h
  · right
    by_contra hne
    have : v - l.length ≠ 0 := by omega
    simp [this] at h

theorem getElem?_append_false {l : List Bool} {v : ℕ} (h : (l ++ [false])[v]? = some true) :
    l[v]? = some true := by
  rw [List.getElem?_append] at h
  split_ifs at h with hlt
  · exact h
  · by_cases h0 : v - l.length = 0 <;> simp [h0] at h

/-- One step creates at most the vertex `uV (w ++ [x])`: a red vertex of `ofWalk (w ++ [x])` is a
red vertex of `ofWalk w` or the new `u`. -/
theorem vred_step_red (w : List Step) (x : Step) {v : ℕ}
    (hv : (MullinTriangulation.ofWalk (w ++ [x])).vred[v]? = some true) :
    (MullinTriangulation.ofWalk w).vred[v]? = some true ∨ v = uV (w ++ [x]) := by
  have hu : uV (w ++ [x]) = ((MullinTriangulation.ofWalk w).step (w.length + 1) x).u := by
    rw [uV, ofWalk_append_singleton]
  rw [ofWalk_append_singleton] at hv
  rcases step_cases (MullinTriangulation.ofWalk w) (w.length + 1) x with ⟨rfl, hst⟩ | ⟨rfl, hst⟩ |
    ⟨rfl, p, rest, hl, hp, hst⟩ | ⟨rfl, hn, hst⟩ | ⟨rfl, q, rest, hr, hq, hst⟩ | ⟨rfl, hn, hst⟩
  · rw [hst] at hv
    have h : ((MullinTriangulation.ofWalk w).pushL (w.length + 1) .red).vred =
        (MullinTriangulation.ofWalk w).vred ++ [true] := rfl
    rw [h] at hv
    rcases getElem?_append_true hv with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by rw [hu, hst, pushL_u]; exact h1)
  · rw [hst] at hv
    have h : ((MullinTriangulation.ofWalk w).pushR (w.length + 1) .blue).vred =
        (MullinTriangulation.ofWalk w).vred ++ [false] := rfl
    rw [h] at hv
    exact Or.inl (getElem?_append_false hv)
  · rw [hst] at hv
    exact Or.inl hv
  · rw [hst] at hv
    have h : ((MullinTriangulation.ofWalk w).pushL (w.length + 1) .yellow).vred =
        (MullinTriangulation.ofWalk w).vred ++ [true] := rfl
    rw [h] at hv
    rcases getElem?_append_true hv with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by rw [hu, hst, pushL_u]; exact h1)
  · rw [hst] at hv
    exact Or.inl hv
  · rw [hst] at hv
    have h : ((MullinTriangulation.ofWalk w).pushR (w.length + 1) .purple).vred =
        (MullinTriangulation.ofWalk w).vred ++ [false] := rfl
    rw [h] at hv
    exact Or.inl (getElem?_append_false hv)

theorem exists_uIdx_eq_aux (w : List Step) {v : ℕ}
    (hv : (MullinTriangulation.ofWalk w).vred[v]? = some true) :
    ∃ t, t ≤ w.length ∧ uIdx w t = v := by
  induction w using List.reverseRecOn generalizing v with
  | nil =>
    have h : (MullinTriangulation.ofWalk ([] : List Step)).vred = [true, false] := rfl
    rw [h] at hv
    have hv0 : v = 0 := by
      rcases v with _ | _ | v <;> simp at hv ⊢
    exact ⟨0, le_rfl, by subst hv0; rfl⟩
  | append_singleton w x ih =>
    rcases vred_step_red w x hv with h | h
    · obtain ⟨t, ht, rfl⟩ := ih h
      refine ⟨t, by simp; omega, ?_⟩
      unfold uIdx
      rw [List.take_append_of_le_length ht]
    · refine ⟨(w ++ [x]).length, le_rfl, ?_⟩
      unfold uIdx
      rw [List.take_length]; exact h.symm

/-- **Surjectivity of `t ↦ u_t`**: every vertex of the Mullin map is some `u_t`, `0 ≤ t ≤ n`. -/
theorem exists_u_eq (xs : List Step) (v : MullinVertex xs) :
    ∃ t : Fin (xs.length + 1), MullinVertex.u xs t = v := by
  rcases v.property with h0 | hr
  · refine ⟨0, mullinVertex_val_ext ?_⟩
    rw [mullinVertex_u_val, h0]
    change uV (xs.take 0) = 0
    rw [List.take_zero]; rfl
  · obtain ⟨t, ht, h⟩ := exists_uIdx_eq_aux xs hr
    exact ⟨⟨t, Nat.lt_succ_of_le ht⟩, mullinVertex_val_ext (by rw [mullinVertex_u_val]; exact h)⟩

/-- **The first Mullin step moves `u` by at most one edge**: `sdp(u_0, u_1) ≤ 1`. -/
theorem sdpE_u_zero_one (xs : List Step) (h : 1 ≤ xs.length) :
    sdpE (MullinVertex.u xs 0) (MullinVertex.u xs ⟨1, Nat.succ_lt_succ h⟩) ≤ 1 := by
  have hy : xs[0]? = some xs[0] := List.getElem?_eq_getElem h
  by_cases hc : xs[0] = Step.e1 ∨ xs[0] = Step.n1
  · obtain ⟨x, hx, -, ht⟩ := (exists_red_dart_iff xs 0 1).2 ⟨rfl, h, by
      rw [Nat.sub_self, hy]; rcases hc with h | h <;> simp [h]⟩
    refine sdpE_le_one_of_dart xs hx _ _ ?_ ?_
    · rw [mullinVertex_u_val, ht]; rfl
    · rw [mullinVertex_u_val, ht]
  · have hc' : xs[0] = Step.e2 ∨ xs[0] = Step.n2 := by
      generalize xs[0] = y at hc
      cases y <;> simp_all
    have := uIdx_succ_of_lazy xs hy hc'
    have heq : MullinVertex.u xs 0 = MullinVertex.u xs ⟨1, Nat.succ_lt_succ h⟩ := by
      apply mullinVertex_val_ext
      rw [mullinVertex_u_val, mullinVertex_u_val]
      exact this.symm
    rw [heq, sdpE_self]
    exact zero_le_one

end DirectedUST.Internal
