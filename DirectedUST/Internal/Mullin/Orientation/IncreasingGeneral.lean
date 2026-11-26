module

public import DirectedUST.Infrastructure.Mullin.Orientation.IncreasingDict
public import DirectedUST.Internal.Thm15.Hit

/-!
# Lemma 2.13 in the general form (packet TP6b)

Lemma 2.13 (`paper.txt:L1340-1437`) for a simple directed path of `(m_n, E_n)` from any vertex of
the frozen `lowerVertices` to any vertex of the frozen `upperVertices`, cases (2.16) and (2.17):

* `lowerVertices_startTime`: every vertex of `lowerVertices` is `u_β` for a start time `β` (a cut time
  for `x¹` and the yellow arc, a purple time for the lower-right half edges, dictionary (i));
* `lemma_2_13`, `lemma_2_13_apex`: the time pairs `(a_j, b_j)` of the darts of the path satisfy
  `a_j < b_j ≤ n` and `b_j ≤ a_{j+1}` (dictionary (ii) turns `upperVertices` into `TimeTarget`);
  `lemma_2_13_open` is claim (Z);
* `lemma_2_13_cut`: the cut-time form (Lemma 3.11) for every start in `lowerVertices`;
* `lemma_2_13_cut_hitTimeR`: the same for the start `x_k = u_n`, `n = hitTimeR k`, `k ≥ 1`
  (a first hit of `-k` by `R` is a strict record low of `R`, hence a purple time).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST DirectedUST.Internal

/-- Every vertex of the frozen `lowerVertices` is `u_β` for a start time `β`. -/
theorem lowerVertices_startTime {xs : List Step} (hxs : xs ≠ []) {v : ℕ}
    (hv : v ∈ (MullinTriangulation.ofWalk xs).lowerVertices) :
    ∃ β, IsStartTime xs β ∧ uAt xs β = v := by
  unfold MullinTriangulation.lowerVertices at hv
  simp only [List.mem_eraseDups, List.mem_append, List.mem_singleton, List.mem_map] at hv
  rcases hv with (hv | hv) | ⟨x, hx, rfl⟩
  · obtain ⟨β, hβ, h⟩ := yellow_start_recordLow hxs (Or.inl hv)
    exact ⟨β, Or.inl hβ.isCutTime, h⟩
  · obtain ⟨β, hβ, h⟩ := yellow_start_recordLow hxs (Or.inr hv)
    exact ⟨β, Or.inl hβ.isCutTime, h⟩
  · obtain ⟨c, hc, e⟩ := lowerRight_recordLowR hxs hx
    exact ⟨c, Or.inr hc.isPurpleTime, e.symm⟩

/-- **Lemma 2.13** (`paper.txt:L1340-1437`, cases (2.16), (2.17)), in the form of the TOPO design,
Appendix B: for a simple directed path of `(m_n, E_n)` from a vertex of the frozen `lowerVertices`
to a vertex of the frozen `upperVertices`, the time pairs `(a_j, b_j)` of its darts satisfy
`a_j < b_j ≤ n` and `b_j ≤ a_{j+1}`. -/
theorem lemma_2_13 (xs : List Step) (hxs : xs ≠ []) {a b : MullinVertex xs} (p : Quiver.Path a b)
    (hsimple : p.vertices.Nodup)
    (ha : a.val ∈ (MullinTriangulation.ofWalk xs).lowerVertices)
    (hb : b.val ∈ (MullinTriangulation.ofWalk xs).upperVertices) :
    ((pathDarts p).map (tpair xs)).IsChain (fun u v => u.2 ≤ v.1) ∧
    ∀ x ∈ pathDarts p, (tpair xs x).1 < (tpair xs x).2 ∧ (tpair xs x).2 ≤ xs.length := by
  obtain ⟨β, hβ, hβa⟩ := lowerVertices_startTime hxs ha
  exact lemma_2_13_of_startTime xs p hsimple hβ hβa (upperVertices_timeTarget hxs hb)

/-- **Lemma 2.13, start-time form of the first coordinate**: along a simple directed path from `u_β`,
`β` a start time, to a time target, every dart leaves at or after the start time: `β ≤ a_j`. -/
theorem lemma_2_13_start_le (xs : List Step) {a b : MullinVertex xs} (p : Quiver.Path a b)
    (hsimple : p.vertices.Nodup) {β : ℕ} (hβ : IsStartTime xs β) (hβa : uAt xs β = a.val)
    (hb : TimeTarget xs b.val) : ∀ x ∈ pathDarts p, β ≤ (tpair xs x).1 := by
  obtain ⟨A, B, hT, hB0, hBk, -, hD⟩ := exists_timePath hβ hβa p hsimple
  have hinc := hT.incr (by rw [hBk]; exact hb)
  intro x hx
  have hmem : tpair xs x ∈ (pathDarts p).map (tpair xs) := List.mem_map_of_mem hx
  rw [hD] at hmem
  obtain ⟨i, hi, he⟩ := List.mem_map.1 hmem
  have hi' := List.mem_range.1 hi
  have h1 := hT.b_zero_le_a le_rfl hinc (l := i + 1) (by omega) (by omega)
  have h2 : (tpair xs x).1 = A (i + 1) := by rw [← he]
  rw [h2]
  rw [hB0] at h1
  exact h1

/-- **Lemma 2.13, apex-ending form** (`b = u_n = x²`), any start in `lowerVertices`. -/
theorem lemma_2_13_apex (xs : List Step) (hxs : xs ≠ []) {a b : MullinVertex xs}
    (p : Quiver.Path a b) (hsimple : p.vertices.Nodup)
    (ha : a.val ∈ (MullinTriangulation.ofWalk xs).lowerVertices)
    (hb : b.val = (MullinTriangulation.ofWalk xs).u) :
    ((pathDarts p).map (tpair xs)).IsChain (fun u v => u.2 ≤ v.1) := by
  obtain ⟨β, hβ, hβa⟩ := lowerVertices_startTime hxs ha
  exact (lemma_2_13_of_startTime xs p hsimple hβ hβa
    (by rw [hb, ← uAt_length]; exact timeTarget_apex xs)).1

/-- **Claim (Z)**, any start in `lowerVertices`: a simple path from `lowerVertices` to the tail
`u_s` of an unmatched `e2` step `s` only uses darts with time pairs `≤ s`. -/
theorem lemma_2_13_open (xs : List Step) (hxs : xs ≠ []) {a b : MullinVertex xs}
    (p : Quiver.Path a b) (hsimple : p.vertices.Nodup)
    (ha : a.val ∈ (MullinTriangulation.ofWalk xs).lowerVertices) {s : ℕ} (hs : IsOpenAt xs s)
    (hb : b.val = uAt xs s) : ∀ x ∈ pathDarts p, (tpair xs x).2 ≤ s := by
  obtain ⟨β, hβ, hβa⟩ := lowerVertices_startTime hxs ha
  exact lemma_2_13_open_of_startTime xs p hsimple hβ hβa hs hb

/-- **Lemma 2.13 at a cut time, any start in `lowerVertices`** (the consumer form of Lemma 3.11):
a simple path of the infinite directed map from a vertex of `lowerVertices` of `m_{0,T}` to the cut
vertex `u_T` of a critical time `T ≥ 1` is a simple path of `(m_{0,T}, E_{0,T})` and its time pairs
increase. -/
theorem lemma_2_13_cut (Z : ℕ → Step) {T : ℕ} (hT : IsCriticalAt (prefixList Z T)) (hT1 : 1 ≤ T)
    {a : FutureVertex Z}
    (ha : a.val ∈ (MullinTriangulation.ofWalk (prefixList Z T)).lowerVertices)
    (p : Quiver.Path a (uVert Z T)) (hsimple : p.vertices.Nodup) :
    ∃ (a' b' : MullinVertex (prefixList Z T)) (q : Quiver.Path a' b'),
      a'.val = a.val ∧ b'.val = (uVert Z T).val ∧ q.length = p.length ∧ q.vertices.Nodup ∧
      ((pathDarts q).map (tpair (prefixList Z T))).IsChain (fun u v => u.2 ≤ v.1) := by
  have hxs : prefixList Z T ≠ [] := by
    intro h
    have := prefixList_length Z T
    rw [h] at this
    simp at this
    omega
  obtain ⟨β, hβ, hβa⟩ := lowerVertices_startTime hxs ha
  exact lemma_2_13_cut_of_startTime Z hT hβ hβa p hsimple

/-! ### Purple starts at a first hit of `R` -/

theorem Rw_prefixList_eq_walkAt (Z : ℕ → Step) {n j : ℕ} (hj : j ≤ n) :
    Rw (prefixList Z n) j = (walkAt Z j).2 := by
  unfold Rw listWalkAt walkAt
  rw [prefixList_take' Z hj]

/-- Before the first hit of `-k`, the walk `R` stays above `-k`. -/
theorem walkAt_snd_gt_before_hitTimeR {Z : ℕ → Step} {k n : ℕ}
    (h : hitTimeR Z k = some n) : ∀ j < n, -(k : ℤ) < (walkAt Z j).2 := by
  obtain ⟨-, hmin⟩ := (hitTimeR_eq_some_iff Z k n).1 h
  intro j
  induction j with
  | zero =>
    intro hj
    have := hmin 0 hj
    rw [walkAt_zero_eq] at this ⊢
    simp only at this ⊢
    omega
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hmin (j + 1) hj
    have h3 : (walkAt Z j).2 - 1 ≤ (walkAt Z (j + 1)).2 := by
      rw [walkAt_succ_eq]
      cases Z j <;> (simp [Step.vec]; try omega)
    omega

/-- The first hit time of `-k` by `R` is a strict record low of `R` in every longer prefix. -/
theorem recordLowR_of_hitTimeR (Z : ℕ → Step) {k n T : ℕ} (h : hitTimeR Z k = some n)
    (hnT : n ≤ T) : RecordLowR (prefixList Z T) n := by
  refine ⟨by rw [prefixList_length]; exact hnT, fun t ht => ?_⟩
  rw [Rw_prefixList_eq_walkAt Z hnT, Rw_prefixList_eq_walkAt Z (by omega : t ≤ T)]
  have := walkAt_snd_gt_before_hitTimeR h t ht
  have h2 := ((hitTimeR_eq_some_iff Z k n).1 h).1
  omega

theorem uAt_prefixList (Z : ℕ → Step) {n T : ℕ} (h : n ≤ T) :
    uAt (prefixList Z T) n = (MullinTriangulation.ofWalk (prefixList Z n)).u := by
  unfold uAt
  rw [prefixList_take Z h]

/-- **Lemma 2.13 at a cut time, start `x_k = u_n`, `n = η_k = hitTimeR k`** (what Lemma 3.11
and the right shift identities need): a simple path of the infinite directed map from `u_n` to the
cut vertex `u_T` of a critical time `T ≥ n` is a simple path of `(m_{0,T}, E_{0,T})` and its time
pairs increase. -/
theorem lemma_2_13_cut_hitTimeR (Z : ℕ → Step) {T : ℕ} (hT : IsCriticalAt (prefixList Z T))
    {k n : ℕ} (hn : hitTimeR Z k = some n) (hnT : n ≤ T) {a : FutureVertex Z}
    (ha : a.val = (MullinTriangulation.ofWalk (prefixList Z n)).u)
    (p : Quiver.Path a (uVert Z T)) (hsimple : p.vertices.Nodup) :
    ∃ (a' b' : MullinVertex (prefixList Z T)) (q : Quiver.Path a' b'),
      a'.val = a.val ∧ b'.val = (uVert Z T).val ∧ q.length = p.length ∧ q.vertices.Nodup ∧
      ((pathDarts q).map (tpair (prefixList Z T))).IsChain (fun u v => u.2 ≤ v.1) :=
  lemma_2_13_cut_of_startTime Z hT
    (Or.inr (recordLowR_of_hitTimeR Z hn hnT).isPurpleTime)
    (by rw [uAt_prefixList Z hnT, ha]) p hsimple

end DirectedUST.Mullin
