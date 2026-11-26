module

public import DirectedUST.Infrastructure.Mullin.Orientation.IncreasingGeneral
public import DirectedUST.Infrastructure.Mullin.Orientation.Interface
public import DirectedUST.Infrastructure.Mullin.Infinite.DartSplit

/-!
# The converse dictionary: time targets lie in `upperVertices` (packet S6-G)

`IncreasingDict.upperVertices_timeTarget` shows that every vertex of the frozen `upperVertices` of
`m_n` is a time target (`TimeTarget`).  This file proves the converse, so that

* `timeTarget_iff_mem_upperVertices`: for `xs ≠ []`, `TimeTarget xs v ↔ v ∈ upperVertices`;
* `futMin_mem_upperVertices`: `FutMin xs s → u_s ∈ upperVertices`;
* `isOpenAt_mem_upperVertices`: `IsOpenAt xs s → u_s ∈ upperVertices`;

and the two consumer forms for a longer walk `xs` cut at time `n` (the shapes in which the first
dart of a geodesic with `b > n` is analysed, Thm 6.4 (1)):

* `mem_upperVertices_take_of_visit` (case (A)): a vertex visited both at a time `b' ≤ n` and at a
  time `a ≥ n` is in `upperVertices (ofWalk (xs.take n))`;
* `mem_upperVertices_take_of_blackPair` (case (B)): the tail time `a ≤ n` of a black time arrow
  `(a, b)` with `b > n` has `u_a ∈ upperVertices (ofWalk (xs.take n))`.

The proof uses `uAt_of_level` (two future-minimum times of the same level carry the same vertex),
the colour invariants of the stacks (`ofWalk_lst_inv`, `ofWalk_rst_inv`) and the dart invariants
`ofWalk_redInv`, `ofWalk_rstInv`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST DirectedUST.Internal

/-- Two future-minimum times of the same level carry the same vertex. -/
theorem uAt_eq_of_futMin {xs : List Step} {s s' : ℕ} (h : FutMin xs s) (h' : FutMin xs s')
    (hL : Lpos xs s = Lpos xs s') : uAt xs s = uAt xs s' := by
  rcases le_total s s' with hss | hss
  · exact uAt_of_level xs hss h'.1 hL (fun r h1 h2 => h.2 r h1 (le_trans h2 h'.1))
  · exact (uAt_of_level xs hss h.1 hL.symm (fun r h1 h2 => h'.2 r h1 (le_trans h2 h.1))).symm

theorem walkMinL_le_Lpos (xs : List Step) {t : ℕ} (ht : t ≤ xs.length) :
    walkMinL xs ≤ Lpos xs t :=
  Finset.inf'_le _ (Finset.mem_range.2 (by omega))

/-- The tail of a red dart of the left stack is a vertex of the frozen `upperVertices`. -/
theorem dtail_red_mem_upperVertices (xs : List Step) {d : ℕ}
    (hd : d ∈ (MullinTriangulation.ofWalk xs).lst)
    (hr : (MullinTriangulation.ofWalk xs).dcol d = .red) :
    (MullinTriangulation.ofWalk xs).dtail d ∈ (MullinTriangulation.ofWalk xs).upperVertices := by
  have h := dtail_red_mem_redArcVerts xs hd hr
  unfold MullinTriangulation.upperVertices
  simp only [List.mem_eraseDups, List.mem_append, List.mem_singleton]
  left; right
  exact h

/-- A future-minimum time of `L` carries a vertex of the frozen `upperVertices` (the apex, or a
vertex of the red arc). -/
theorem futMin_mem_upperVertices {xs : List Step} (hxs : xs ≠ []) {s : ℕ} (hs : FutMin xs s) :
    uAt xs s ∈ (MullinTriangulation.ofWalk xs).upperVertices := by
  have hle := hs.le_end
  have hmin := walkMinL_le_Lpos xs hs.1
  rcases Nat.eq_zero_or_pos (Lpos xs xs.length - Lpos xs s).toNat with hk | hk
  · -- level of the apex
    have hL : Lpos xs s = Lpos xs xs.length := by omega
    have e : uAt xs s = (MullinTriangulation.ofWalk xs).u := by
      rw [← uAt_length]
      exact uAt_eq_of_futMin hs (FutMin.last xs) hL
    rw [e]
    unfold MullinTriangulation.upperVertices
    simp only [List.mem_eraseDups, List.mem_append, List.mem_singleton]
    left; left
    exact (tailM_endM_ofWalk hxs).symm
  · -- a red dart of the left stack
    obtain ⟨j, hj⟩ : ∃ j, (Lpos xs xs.length - Lpos xs s).toNat = j + 1 := ⟨(Lpos xs xs.length - Lpos xs s).toNat - 1, by omega⟩
    obtain ⟨c, e, hcm, hc0, -⟩ := ofWalk_lst_inv xs
    have hc : (c : ℤ) = Lpos xs xs.length - walkMinL xs := hc0
    have hjc : j < c := by omega
    have hlen : j < (MullinTriangulation.ofWalk xs).lst.length := by
      have := congrArg List.length hcm
      simp only [List.length_map, List.length_append, List.length_replicate] at this
      omega
    set d := (MullinTriangulation.ofWalk xs).lst[j] with hd
    have hdm : (MullinTriangulation.ofWalk xs).lst[j]? = some d := List.getElem?_eq_getElem hlen
    have hcol : (MullinTriangulation.ofWalk xs).dcol d = .red := by
      have h1 : ((MullinTriangulation.ofWalk xs).lst.map (MullinTriangulation.ofWalk xs).dcol)[j]? =
          some ((MullinTriangulation.ofWalk xs).dcol d) := by
        rw [List.getElem?_map, hdm]; rfl
      rw [hcm, List.getElem?_append_left (by simpa using hjc), List.getElem?_replicate] at h1
      simp only [hjc, ite_true, Option.some.injEq] at h1
      exact h1.symm
    obtain ⟨s0, s1, h0, -, e0, -, t0, -⟩ := ofWalk_redInv xs j d hdm hcol
    have h1 : uAt xs s = uAt xs s0 := by
      apply uAt_eq_of_futMin hs h0
      omega
    rw [h1, ← t0]
    exact dtail_red_mem_upperVertices xs (List.mem_of_getElem? hdm) hcol

/-- The time of an unmatched `e2` step carries a vertex of the frozen `upperVertices`. -/
theorem isOpenAt_mem_upperVertices {xs : List Step} (hxs : xs ≠ []) {s : ℕ} (hs : IsOpenAt xs s) :
    uAt xs s ∈ (MullinTriangulation.ofWalk xs).upperVertices := by
  obtain ⟨hs1, hsn, hstep, hmin⟩ := hs
  have hRs : Rw xs s = Rw xs (s - 1) + 1 := by
    have := Rw_succ xs hstep
    rw [show s - 1 + 1 = s by omega] at this
    simpa [Step.vec] using this
  have hm1 := walkMinR_le xs (show s - 1 ≤ xs.length by omega)
  have hsn' := hmin xs.length hsn le_rfl
  obtain ⟨c, e, hcm, hc0, -⟩ := ofWalk_rst_inv xs
  have hc : (c : ℤ) = Rw xs xs.length - walkMinR xs := hc0
  obtain ⟨B, P, hBP, hB, hP⟩ := rst_decomp xs
  set i := (Rw xs xs.length - Rw xs s).toNat with hi
  have hic : i < c := by omega
  have hlen : i < (MullinTriangulation.ofWalk xs).rst.length := by
    have := congrArg List.length hcm
    simp only [List.length_map, List.length_append, List.length_replicate] at this
    omega
  set q := (MullinTriangulation.ofWalk xs).rst[i] with hq
  have hqm : (MullinTriangulation.ofWalk xs).rst[i]? = some q := List.getElem?_eq_getElem hlen
  have hcol : (MullinTriangulation.ofWalk xs).dcol q = .blue := by
    have h1 : ((MullinTriangulation.ofWalk xs).rst.map (MullinTriangulation.ofWalk xs).dcol)[i]? =
        some ((MullinTriangulation.ofWalk xs).dcol q) := by
      rw [List.getElem?_map, hqm]; rfl
    rw [hcm, List.getElem?_append_left (by simpa using hic), List.getElem?_replicate] at h1
    simp only [hic, ite_true, Option.some.injEq] at h1
    exact h1.symm
  obtain ⟨t, ht, hRt, htl⟩ := ((ofWalk_rstInv xs i q hqm).1 hcol)
  have hts : t = s := by
    obtain ⟨ht1, htn, htstep, htmin⟩ := ht
    have hRt' : Rw xs t = Rw xs s := by omega
    rcases lt_trichotomy t s with h | h | h
    · have := htmin (s - 1) (by omega) (by omega)
      omega
    · exact h
    · have := hmin (t - 1) (by omega) (by omega)
      have hRt2 : Rw xs t = Rw xs (t - 1) + 1 := by
        have := Rw_succ xs htstep
        rw [show t - 1 + 1 = t by omega] at this
        simpa [Step.vec] using this
      omega
  subst hts
  have hqB : q ∈ B := by
    have hq' : q ∈ (MullinTriangulation.ofWalk xs).rst := List.mem_of_getElem? hqm
    rw [hBP] at hq'
    rcases List.mem_append.1 hq' with h | h
    · exact h
    · have := hP q h; rw [hcol] at this; exact absurd this (by decide)
  have hur := (right_arcs hxs hBP hB hP).1
  unfold MullinTriangulation.upperVertices
  simp only [List.mem_eraseDups, List.mem_append, List.mem_map]
  right
  refine ⟨hOf (MullinTriangulation.ofWalk xs) q, ?_, htl⟩
  rw [hur]
  exact List.mem_map_of_mem hqB

/-- **Converse dictionary (ii).**  For a nonempty walk, the time targets are exactly the vertices of
the frozen `upperVertices`. -/
theorem timeTarget_iff_mem_upperVertices {xs : List Step} (hxs : xs ≠ []) {v : ℕ} :
    TimeTarget xs v ↔ v ∈ (MullinTriangulation.ofWalk xs).upperVertices := by
  refine ⟨fun h => ?_, upperVertices_timeTarget hxs⟩
  rcases h with ⟨s, hs, rfl, hmin⟩ | ⟨s, hs, rfl⟩
  · exact futMin_mem_upperVertices hxs ⟨hs, hmin⟩
  · exact isOpenAt_mem_upperVertices hxs hs

theorem Rw_take_le (xs : List Step) {n j : ℕ} (hj : j ≤ n) (hn : n ≤ xs.length) :
    Rw (xs.take n) j = Rw xs j := by
  have e : xs = xs.take n ++ xs.drop n := (List.take_append_drop n xs).symm
  conv_rhs => rw [e]
  rw [Rw_append_le _ _ (by simp; omega)]

/-- **Case (A) consumer form.**  A vertex visited at a time `b' ≤ n` and at a time `a ≥ n` (`a` at
most the length of the longer walk `xs`) is a vertex of the frozen `upperVertices` of `m_n`. -/
theorem mem_upperVertices_take_of_visit {xs : List Step} {n b' a : ℕ} (hb'n : b' ≤ n)
    (hna : n ≤ a) (ha : a ≤ xs.length) (hn0 : n ≠ 0) (h : uAt xs b' = uAt xs a) :
    uAt xs a ∈ (MullinTriangulation.ofWalk (xs.take n)).upperVertices := by
  have hnl : n ≤ xs.length := le_trans hna ha
  have hxs : xs.take n ≠ [] := by
    intro hc
    have := congrArg List.length hc
    simp only [List.length_take, List.length_nil] at this
    omega
  have hlen : (xs.take n).length = n := by simp; omega
  obtain ⟨hL, hmin⟩ := uAt_level xs (le_trans hb'n hna) ha h
  have hfm : FutMin (xs.take n) b' := by
    refine ⟨by omega, fun t h1 h2 => ?_⟩
    rw [hlen] at h2
    rw [Lpos_take xs (by omega : b' ≤ n), Lpos_take xs h2]
    exact hmin t h1 (by omega)
  have := futMin_mem_upperVertices hxs hfm
  rw [← h]
  rw [← uAt_take xs hb'n]
  exact this

/-- **Case (B) consumer form.**  If `(a, b)` is a black time arrow of `xs` with `a ≤ n < b`, then the
time `a` is an unmatched `e2` time of the prefix of length `n`, and `u_a` is a vertex of the frozen
`upperVertices` of `m_n`. -/
theorem mem_upperVertices_take_of_blackPair {xs : List Step} {n a b : ℕ} (hp : (a, b) ∈ blackPairs xs)
    (han : a ≤ n) (hnb : n < b) :
    IsOpenAt (xs.take n) a ∧ uAt xs a ∈ (MullinTriangulation.ofWalk (xs.take n)).upperVertices := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp
  simp only at h1 h2 h3 h4 h5 h6 h7
  have hnl : n ≤ xs.length := by omega
  have hRa : Rw xs a = Rw xs (a - 1) + 1 := by
    have := Rw_succ xs h4
    rw [show a - 1 + 1 = a by omega] at this
    simpa [Step.vec] using this
  have hopen : IsOpenAt (xs.take n) a := by
    refine ⟨h1, by simp; omega, ?_, fun i hi hi' => ?_⟩
    · rw [List.getElem?_take_of_lt (by omega)]; exact h4
    · have hlen : (xs.take n).length = n := by simp; omega
      rw [hlen] at hi'
      rw [Rw_take_le xs han hnl, Rw_take_le xs hi' hnl]
      have := h7 i hi (by omega)
      omega
  have hxs : xs.take n ≠ [] := by
    intro hc
    have := congrArg List.length hc
    simp only [List.length_take, List.length_nil] at this
    omega
  refine ⟨hopen, ?_⟩
  have := isOpenAt_mem_upperVertices hxs hopen
  rwa [uAt_take xs han] at this

end DirectedUST.Mullin
