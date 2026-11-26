module

public import DirectedUST.Infrastructure.Mullin.Infinite.DartSplit
public import DirectedUST.Infrastructure.Mullin.Orientation.IncreasingPath
public import DirectedUST.Infrastructure.Mullin.Orientation.IncreasingCut
public import DirectedUST.Infrastructure.Mullin.Orientation.UpperConverse
public import DirectedUST.Internal.Section6.Range

/-!
# Exit-dart bookkeeping for Theorem 6.4 (1) (packet S6-F)

List-level, deterministic part of the core of Theorem 6.4 (1) (paper `paper.txt:L3915-4090`, cases A
and B, Figure 25), for a walk `xs` and a time `n ≤ |xs|`:

* `path_down_window`, `sdp_drop_le_of_window`: a directed path all of whose darts lie in the window
  `[c, |xs|]` is matched by a path of the window map `xs.drop c` (the proof of `path_down`, with the
  window hypothesis on the darts of the path instead of `NewClosed`);
* `first_exit`: a path from an old vertex `u_{t0}` (`t0 ≤ n`) either stays in the prefix map `m_n`
  or splits at its first dart with `b > n`;
* `tpair_cases`, `chain_ge`, `inWindow_of_le`: red/black classification of darts and window arithmetic;
* `exit_cases`: with Lemma 2.13 (`lemma_2_13`) and the converse dictionary of S6-G
  (`mem_upperVertices_take_of_visit`, `mem_upperVertices_take_of_blackPair`), a shortest path from a
  vertex of `lowerVertices` to the apex splits as a prefix path to a vertex of `upperVertices(m_n)`
  and a window path, case (A) (exit from a vertex visited again at a time `≥ n`) or case (B) (black
  dart `(a, b)` with `a ≤ n < b`);
* `core_list`: the same, with the window path read in the window map `xs.drop n` (levels of `L'`
  and `R'` of the window walk, hit times and the bound `i ≤ σ_n`, `i ≤ σ^R_n`).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST DirectedUST.Internal

/-- **Window transfer of a window path** (no `NewClosed`): a directed path of the map of `xs`, all of
whose darts lie in the window `[c, |xs|]`, is matched by a path of the window map `xs.drop c` of
the same length. -/
theorem path_down_window (xs : List Step) {c : ℕ} (hc : c ≤ xs.length)
    {v w : MullinVertex xs} (p : Quiver.Path v w)
    (hw : ∀ x ∈ pathDarts p, InWindow c xs.length x (tpair xs x)) :
    ∀ (s : ℕ), s ≤ (xs.drop c).length → v.val = uIdx xs (c + s) →
    ∀ y : MullinVertex (xs.drop c), y.val = uIdx (xs.drop c) s →
    ∃ t, t ≤ (xs.drop c).length ∧ w.val = uIdx xs (c + t) ∧
      ∀ z : MullinVertex (xs.drop c), z.val = uIdx (xs.drop c) t →
        ∃ q : Quiver.Path y z, q.length = p.length := by
  have hlen : (xs.drop c).length = xs.length - c := List.length_drop
  induction p with
  | nil =>
    intro s hs hv y hy
    refine ⟨s, hs, hv, fun z hz => ?_⟩
    have : y = z := mullinVertex_ext' (hy.trans hz.symm)
    subst this
    exact ⟨Quiver.Path.nil, rfl⟩
  | @cons b w q e ih =>
    intro s hs hv y hy
    have hq : ∀ x ∈ pathDarts q, InWindow c xs.length x (tpair xs x) := fun x hx =>
      hw x (by rw [pathDarts_cons, List.mem_append]; exact Or.inl hx)
    obtain ⟨t0, ht0, hb, hq⟩ := ih hq s hs hv y hy
    obtain ⟨x, hx, htl, hhd⟩ := e
    have hlt := tpair_lt hx
    have ht1 := tpair_tail hx
    have hh1 := tpair_head hx
    have hcl : uIdx xs (tpair xs x).1 = uIdx xs (c + t0) := by
      rw [← hb, ← htl, ht1]; rfl
    have hwx : InWindow c xs.length x (tpair xs x) :=
      hw x (by rw [pathDarts_cons, List.mem_append]; exact Or.inr (by simp))
    have hwle := hwx.le
    obtain ⟨x', hx', -, hxt⟩ := exists_dart_of_window xs hc hx hwx
    have e1 : uIdx (xs.drop c) ((tpair xs x).1 - c) = uIdx (xs.drop c) t0 := by
      rw [uIdx_drop_iff' xs (by omega) (by omega), show c + ((tpair xs x).1 - c) = (tpair xs x).1 by omega]
      exact hcl
    obtain ⟨q', hq'⟩ := hq (uVtx (xs.drop c) t0) rfl
    refine ⟨(tpair xs x).2 - c, by omega, ?_, fun z hz => ?_⟩
    · rw [← hhd, hh1, show c + ((tpair xs x).2 - c) = (tpair xs x).2 by omega]; rfl
    · refine ⟨q'.cons ⟨x', hx', ?_, ?_⟩, by rw [Quiver.Path.length_cons, Quiver.Path.length_cons, hq']⟩
      · rw [tpair_tail hx', hxt]; exact e1
      · rw [tpair_head hx', hxt]; exact hz.symm

/-- A window path bounds the window distance. -/
theorem sdp_drop_le_of_window (xs : List Step) {c : ℕ} (hc : c ≤ xs.length) {s t : ℕ}
    (hs : s ≤ (xs.drop c).length) (ht : t ≤ (xs.drop c).length)
    {v w : MullinVertex xs} (p : Quiver.Path v w) (hv : v.val = uIdx xs (c + s))
    (hwt : w.val = uIdx xs (c + t))
    (hw : ∀ x ∈ pathDarts p, InWindow c xs.length x (tpair xs x)) :
    DirectedDistances.sdp (uVtx (xs.drop c) s) (uVtx (xs.drop c) t) ≤ p.length := by
  have hlen : (xs.drop c).length = xs.length - c := List.length_drop
  obtain ⟨t0, ht0, hw0, hq⟩ := path_down_window xs hc p hw s hs hv (uVtx (xs.drop c) s) rfl
  have e : uIdx (xs.drop c) t = uIdx (xs.drop c) t0 :=
    (uIdx_drop_iff' xs (by omega) (by omega)).2 (hwt.symm.trans hw0)
  obtain ⟨q, hq⟩ := hq (uVtx (xs.drop c) t) e
  exact (DirectedDistances.sdp_le_length q).trans (by exact_mod_cast hq.le)

/-- **First exit dart.**  A directed path of the map of `xs` started at an old vertex `u_{t0}`,
`t0 ≤ n`, either stays in the prefix map of length `n` (all its darts have `b ≤ n`) or splits at its
first dart `x` with `b > n`: the darts before `x` form a path of the prefix map ending at a vertex
`u_{t'}`, `t' ≤ n`, of the tail class of `x`, and the darts from `x` on form a path of the whole map
from the tail of `x` (and, without `x`, from its head). -/
theorem first_exit (xs : List Step) {n : ℕ} (hn : n ≤ xs.length) {t0 : ℕ} (ht0 : t0 ≤ n)
    {z : MullinVertex xs} (p : Quiver.Path (uVtx xs t0) z) :
    (∃ t', t' ≤ n ∧ z.val = uIdx xs t' ∧
      (∃ q : Quiver.Path (uVtx (xs.take n) t0) (uVtx (xs.take n) t'), q.length = p.length) ∧
      ∀ x ∈ pathDarts p, (tpair xs x).2 ≤ n) ∨
    (∃ (x : MDart) (ds1 ds2 : List MDart) (t' : ℕ), x ∈ orientation xs ∧
      pathDarts p = ds1 ++ x :: ds2 ∧ n < (tpair xs x).2 ∧ (∀ y ∈ ds1, (tpair xs y).2 ≤ n) ∧
      t' ≤ n ∧ uIdx xs (tpair xs x).1 = uIdx xs t' ∧
      (∃ q : Quiver.Path (uVtx (xs.take n) t0) (uVtx (xs.take n) t'), q.length = ds1.length) ∧
      (∃ r : Quiver.Path (uVtx xs (tpair xs x).1) z, pathDarts r = x :: ds2) ∧
      (∃ r : Quiver.Path (uVtx xs (tpair xs x).2) z, pathDarts r = ds2)) := by
  induction p with
  | nil =>
    refine Or.inl ⟨t0, ht0, rfl, ⟨Quiver.Path.nil, rfl⟩, ?_⟩
    simp [pathDarts_nil]
  | @cons b z' q f ih =>
    rcases ih with ⟨t', ht', hb, ⟨q', hq'⟩, hle⟩ |
        ⟨x, ds1, ds2, t', hx, hds, hxb, hds1, ht', he, hq, ⟨r', hr'⟩, ⟨r, hr⟩⟩
    · obtain ⟨x, hx, htl, hhd⟩ := f
      have hlt := tpair_lt hx
      have e1 : uIdx xs (tpair xs x).1 = uIdx xs t' := by
        rw [← hb]; exact (tpair_tail hx).symm.trans htl
      have hh : z'.val = uIdx xs (tpair xs x).2 := by rw [← hhd]; exact tpair_head hx
      by_cases hb' : (tpair xs x).2 ≤ n
      · left
        refine ⟨(tpair xs x).2, hb', hh, ?_, ?_⟩
        · have hxw : x ∈ orientation (xs.take n) := (mem_orientation_take_iff hx hn).2 hb'
          have hxt := tpair_take hxw
          refine ⟨q'.cons ⟨x, hxw, ?_, ?_⟩, by rw [Quiver.Path.length_cons, Quiver.Path.length_cons, hq']⟩
          · rw [tpair_tail hxw, ← hxt, uAt_take xs (by omega)]
            change uIdx xs _ = uIdx (xs.take n) t'
            rw [e1, uIdx_take xs ht']
          · rw [tpair_head hxw, ← hxt, uAt_take xs hb']; exact (uIdx_take xs hb').symm
        · intro y hy
          rw [pathDarts_cons, List.mem_append] at hy
          rcases hy with hy | hy
          · exact hle y hy
          · rw [List.mem_singleton] at hy; rw [hy]; exact hb'
      · right
        push Not at hb'
        have hv2 : z' = uVtx xs (tpair xs x).2 := mullinVertex_ext' hh
        subst hv2
        refine ⟨x, pathDarts q, [], t', hx, ?_, hb', hle, ht', e1, ⟨q', ?_⟩, ?_, ⟨Quiver.Path.nil, ?_⟩⟩
        · rw [pathDarts_cons]
        · rw [hq', pathDarts_length]
        · refine ⟨(Quiver.Path.nil : Quiver.Path (uVtx xs (tpair xs x).1) (uVtx xs (tpair xs x).1)).cons
            ⟨x, hx, ?_, ?_⟩, ?_⟩
          · exact tpair_tail hx
          · exact tpair_head hx
          · rw [pathDarts_cons, pathDarts_nil]; rfl
        · simp [pathDarts_nil]
    · right
      refine ⟨x, ds1, ds2 ++ [f.1], t', hx, ?_, hxb, hds1, ht', he, hq, ⟨r'.cons f, ?_⟩,
        ⟨r.cons f, ?_⟩⟩
      · rw [pathDarts_cons, hds]; simp
      · rw [pathDarts_cons, hr']; simp
      · rw [pathDarts_cons, hr]


theorem tpair_cases {xs : List Step} {x : MDart} (hx : x ∈ orientation xs) :
    (isBlack x = false ∧ (tpair xs x).1 + 1 = (tpair xs x).2) ∨
    (isBlack x = true ∧ tpair xs x ∈ blackPairs xs) := by
  have hlt := tpair_lt hx
  rcases mem_dictSet_of_orientation hx with ⟨j, hj, hq⟩ | ⟨p, hp, hq⟩
  · left
    have e : tpair xs x = (j - 1, j) := (Prod.mk.inj hq).2
    refine ⟨(Prod.mk.inj hq).1, ?_⟩
    rw [e] at hlt ⊢
    simp only at hlt ⊢
    omega
  · right
    refine ⟨(Prod.mk.inj hq).1, ?_⟩
    have e : tpair xs x = p := (Prod.mk.inj hq).2
    rw [e]; exact hp

theorem chain_ge : ∀ {l : List (ℕ × ℕ)} (p0 : ℕ × ℕ),
    List.IsChain (fun u v => u.2 ≤ v.1) (p0 :: l) → (∀ q ∈ l, q.1 < q.2) →
    ∀ y ∈ l, p0.2 ≤ y.1
  | [], _, _, _, y, hy => by simp at hy
  | y0 :: l', p0, h, hlt, y, hy => by
    rw [List.isChain_cons] at h
    have h0 : p0.2 ≤ y0.1 := h.1 y0 (by simp)
    have hy0 := hlt y0 (by simp)
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact h0
    · have := chain_ge y0 h.2 (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) y hy'
      omega

theorem inWindow_of_le {x : MDart} {c d : ℕ} {p : ℕ × ℕ} (hd : p.2 ≤ d) (hc : c < p.1) :
    InWindow c d x p := by
  cases x <;> simp only [InWindow] <;> exact ⟨by omega, hd⟩


/-- **Case analysis at the first exit dart** (design §2.3, cases (A) and (B)).  Let `p` be a shortest
path of `(m_T, E_T)`, `T = |xs|`, from `u_β`, `β ≤ n`, a vertex of `lowerVertices`, to the apex `u_T`.
Then there are `t' ≤ n`, a path of the prefix map `m_n` from `u_β` to `u_{t'}` of length `j`, with
`u_{t'} ∈ upperVertices(m_n)`, and the rest of `p` is a path of the whole map, all of whose darts lie in
the window `[n, T]`, either

* (A) from `u_a`, `n ≤ a ≤ T`, `u_a = u_{t'}` (length `j + |r| = |p|`), or
* (B) from `u_b`, `n < b ≤ T`, after one black dart `(t', b)` (length `j + 1 + |r| = |p|`). -/
theorem exit_cases (xs : List Step) (hxs : xs ≠ []) {n : ℕ} (hn : n ≤ xs.length) (hn0 : n ≠ 0)
    {β : ℕ} (hβ : β ≤ n) (ha : (uVtx xs β).val ∈ (MullinTriangulation.ofWalk xs).lowerVertices)
    (p : Quiver.Path (uVtx xs β) (uVtx xs xs.length)) (hp : DirectedDistances.IsShortest p) :
    ∃ (t' j : ℕ), t' ≤ n ∧ (∃ q : Quiver.Path (uVtx (xs.take n) β) (uVtx (xs.take n) t'), q.length = j) ∧
      uIdx xs t' ∈ (MullinTriangulation.ofWalk (xs.take n)).upperVertices ∧
      ((∃ a, n ≤ a ∧ a ≤ xs.length ∧ uIdx xs a = uIdx xs t' ∧
          ∃ r : Quiver.Path (uVtx xs a) (uVtx xs xs.length),
            j + r.length = p.length ∧
            ∀ x ∈ pathDarts r, InWindow n xs.length x (tpair xs x)) ∨
       (∃ b, n < b ∧ b ≤ xs.length ∧ (t', b) ∈ blackPairs xs ∧
          ∃ r : Quiver.Path (uVtx xs b) (uVtx xs xs.length),
            j + 1 + r.length = p.length ∧
            ∀ x ∈ pathDarts r, InWindow n xs.length x (tpair xs x))) := by
  have hsimple := isShortest_vertices_nodup p hp
  have hb : (uVtx xs xs.length).val ∈ (MullinTriangulation.ofWalk xs).upperVertices :=
    (timeTarget_iff_mem_upperVertices hxs).1 (timeTarget_apex xs)
  obtain ⟨hchain, hlt⟩ := lemma_2_13 xs hxs p hsimple ha hb
  rcases first_exit xs hn hβ p with ⟨t', ht', hz, ⟨q, hq⟩, hle⟩ |
      ⟨x, ds1, ds2, t', hx, hds, hxb, hds1, ht', he, ⟨q, hq⟩, ⟨r', hr'⟩, ⟨r, hr⟩⟩
  · refine ⟨t', p.length, ht', ⟨q, hq⟩, ?_, Or.inl ⟨xs.length, hn, le_rfl, hz, Quiver.Path.nil, ?_, ?_⟩⟩
    · have h1 : uAt xs t' = uAt xs xs.length := hz.symm
      have := mem_upperVertices_take_of_visit ht' hn le_rfl hn0 h1
      rw [← h1] at this
      exact this
    · simp
    · intro x hx; simp [pathDarts_nil] at hx
  · have hlen : p.length = ds1.length + 1 + ds2.length := by
      rw [← pathDarts_length, hds]; simp; omega
    have hmap : (pathDarts p).map (tpair xs) = ds1.map (tpair xs) ++ tpair xs x :: ds2.map (tpair xs) := by
      rw [hds]; simp
    rw [hmap] at hchain
    have hch2 := hchain.right_of_append
    have hlt2 : ∀ q ∈ ds2.map (tpair xs), q.1 < q.2 := by
      intro q hq'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq'
      exact (hlt y (by rw [hds]; simp [hy])).1
    have hge := chain_ge (tpair xs x) hch2 hlt2
    have hy_ge : ∀ y ∈ ds2, (tpair xs x).2 ≤ (tpair xs y).1 := fun y hy =>
      hge _ (List.mem_map_of_mem hy)
    have hy_le : ∀ y ∈ ds2, (tpair xs y).2 ≤ xs.length := fun y hy =>
      (hlt y (by rw [hds]; simp [hy])).2
    have hx_lt := tpair_lt hx
    have hq_len : ∃ q' : Quiver.Path (uVtx (xs.take n) β) (uVtx (xs.take n) t'),
        q'.length = ds1.length := ⟨q, hq⟩
    have hwin2 : ∀ y ∈ ds2, InWindow n xs.length y (tpair xs y) := fun y hy =>
      inWindow_of_le (hy_le y hy) (by have := hy_ge y hy; omega)
    -- case (A)
    have caseA : n ≤ (tpair xs x).1 → InWindow n xs.length x (tpair xs x) →
        ∃ (t' j : ℕ), t' ≤ n ∧ (∃ q : Quiver.Path (uVtx (xs.take n) β) (uVtx (xs.take n) t'), q.length = j) ∧
      uIdx xs t' ∈ (MullinTriangulation.ofWalk (xs.take n)).upperVertices ∧
      ((∃ a, n ≤ a ∧ a ≤ xs.length ∧ uIdx xs a = uIdx xs t' ∧
          ∃ r : Quiver.Path (uVtx xs a) (uVtx xs xs.length),
            j + r.length = p.length ∧
            ∀ x ∈ pathDarts r, InWindow n xs.length x (tpair xs x)) ∨
       (∃ b, n < b ∧ b ≤ xs.length ∧ (t', b) ∈ blackPairs xs ∧
          ∃ r : Quiver.Path (uVtx xs b) (uVtx xs xs.length),
            j + 1 + r.length = p.length ∧
            ∀ x ∈ pathDarts r, InWindow n xs.length x (tpair xs x))) := by
      intro han hwx
      refine ⟨t', ds1.length, ht', hq_len, ?_, Or.inl ⟨(tpair xs x).1, han, by omega, he, r', ?_, ?_⟩⟩
      · have h1 : uAt xs t' = uAt xs (tpair xs x).1 := he.symm
        have := mem_upperVertices_take_of_visit ht' han (by omega) hn0 h1
        rw [← h1] at this
        exact this
      · rw [← pathDarts_length, hr']; simp; omega
      · intro y hy
        rw [hr'] at hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hwx
        · exact hwin2 y hy
    rcases tpair_cases hx with ⟨hbl, hab⟩ | ⟨hbl, hbp⟩
    · refine caseA (by omega) ?_
      cases x with
      | inl d => simp only [InWindow]; exact ⟨by omega, hx_lt.2⟩
      | inr d => simp [isBlack] at hbl
    · by_cases han : n < (tpair xs x).1
      · exact caseA han.le (inWindow_of_le hx_lt.2 han)
      · push Not at han
        have hvt : uVtx (xs.take n) t' = uVtx (xs.take n) (tpair xs x).1 :=
          mullinVertex_ext' (by
            show uIdx (xs.take n) t' = uIdx (xs.take n) _
            rw [uIdx_take xs ht', uIdx_take xs han, he])
        obtain ⟨q2, hq2⟩ := path_cast hvt q
        obtain ⟨hopen, hup⟩ := mem_upperVertices_take_of_blackPair hbp han hxb
        refine ⟨(tpair xs x).1, ds1.length, han, ⟨q2, by rw [hq2, hq]⟩,
          hup, Or.inr ⟨(tpair xs x).2, hxb, hx_lt.2, hbp, r, ?_, ?_⟩⟩
        · rw [← pathDarts_length, hr]; omega
        · intro y hy
          rw [hr] at hy
          exact hwin2 y hy


theorem Rw_drop (xs : List Step) (c j : ℕ) : Rw (xs.drop c) j = Rw xs (c + j) - Rw xs c := by
  unfold Rw; rw [listWalkAt_drop]

theorem walkMinR_le_Rw (ys : List Step) {t : ℕ} (ht : t ≤ ys.length) :
    walkMinR ys ≤ Rw ys t := by
  have := Finset.inf'_le (fun j => (listWalkAt ys j).2) (s := Finset.range (ys.length + 1))
    (Finset.mem_range.2 (by omega) : t ∈ Finset.range (ys.length + 1))
  exact this

theorem rw_take_le_eq (xs : List Step) {m j : ℕ} (h : j ≤ m) : Rw (xs.take m) j = Rw xs j := by
  unfold Rw listWalkAt; rw [List.take_take, Nat.min_eq_left h]

/-- **The list-level core of Theorem 6.4 (1).**  Let `p` be a shortest path of `(m_T, E_T)` from
`u_β`, `β ≤ n`, a vertex of `lowerVertices`, to the apex.  Then (cases (A), (B) of the paper) there is
a path of length `j` of the prefix map `m_n` from `u_β` to a vertex of `upperVertices(m_n)`, and the
rest of `p` has length `rl` and bounds the window distance from a vertex `u'_s` of the window map
`xs.drop n`, `u'_s` being the vertex `x^n_{-i}` (first hit of the level `-i` by `L'`, case (A),
`j + rl = |p|`) or `x^n_{i}` (first hit of `-i` by `R'`, case (B), `j + 1 + rl = |p|`). -/
theorem core_list (xs : List Step) (hxs : xs ≠ []) {n : ℕ} (hn : n ≤ xs.length) (hn0 : n ≠ 0)
    {β : ℕ} (hβ : β ≤ n) (ha : (uVtx xs β).val ∈ (MullinTriangulation.ofWalk xs).lowerVertices)
    (p : Quiver.Path (uVtx xs β) (uVtx xs xs.length)) (hp : DirectedDistances.IsShortest p) :
    ∃ (t' j : ℕ), t' ≤ n ∧
      (∃ q : Quiver.Path (uVtx (xs.take n) β) (uVtx (xs.take n) t'), q.length = j) ∧
      uIdx xs t' ∈ (MullinTriangulation.ofWalk (xs.take n)).upperVertices ∧
      ((∃ s i rl : ℕ, s ≤ (xs.drop n).length ∧ Lpos (xs.drop n) s = -(i : ℤ) ∧
          (∀ r, r ≤ s → -(i : ℤ) ≤ Lpos (xs.drop n) r) ∧ walkMinL (xs.take n) + i ≤ Lpos xs n ∧
          j + rl = p.length ∧
          DirectedDistances.sdp (uVtx (xs.drop n) s) (uVtx (xs.drop n) (xs.drop n).length) ≤ rl) ∨
       (∃ s i rl : ℕ, s ≤ (xs.drop n).length ∧ 1 ≤ i ∧ Rw (xs.drop n) s = -(i : ℤ) ∧
          (∀ r, r < s → -(i : ℤ) < Rw (xs.drop n) r) ∧ walkMinR (xs.take n) + i ≤ Rw xs n ∧
          j + 1 + rl = p.length ∧
          DirectedDistances.sdp (uVtx (xs.drop n) s) (uVtx (xs.drop n) (xs.drop n).length) ≤ rl)) := by
  have hlen : (xs.drop n).length = xs.length - n := List.length_drop
  obtain ⟨t', j, ht', hq, hup, hcase⟩ := exit_cases xs hxs hn hn0 hβ ha p hp
  refine ⟨t', j, ht', hq, hup, ?_⟩
  rcases hcase with ⟨a, hna, hal, hat, r, hjr, hwin⟩ | ⟨b, hnb, hbl, hbp, r, hjr, hwin⟩
  · left
    have hlv := uAt_level xs (by omega : t' ≤ a) hal hat.symm
    obtain ⟨hL1, hL2⟩ := hlv
    have hLn : Lpos xs t' ≤ Lpos xs n := hL2 n ht' hna
    refine ⟨a - n, (Lpos xs n - Lpos xs a).toNat, r.length, by omega, ?_, ?_, ?_, hjr, ?_⟩
    · rw [Lpos_drop, show n + (a - n) = a by omega]; omega
    · intro r' hr'
      rw [Lpos_drop]
      have := hL2 (n + r') (by omega) (by omega)
      omega
    · have h1 := walkMinL_le_Lpos (xs.take n) (t := t') (by simp; omega)
      rw [Lpos_take xs ht'] at h1
      omega
    · have := sdp_drop_le_of_window xs (c := n) hn (s := a - n) (t := (xs.drop n).length)
        (by omega) le_rfl r (v := uVtx xs a) (w := uVtx xs xs.length) ?_ ?_ hwin
      · exact this
      · change uIdx xs a = _
        rw [show n + (a - n) = a by omega]
      · change uIdx xs xs.length = _
        rw [hlen, show n + (xs.length - n) = xs.length by omega]
  · right
    obtain ⟨h1, hbl', -, -, -, hRa, hRm⟩ := hbp
    simp only at h1 hbl' hRa hRm
    have hnR := hRm n (by omega) hnb
    refine ⟨b - n, (Rw xs n - Rw xs b).toNat, r.length, by omega, by omega, ?_, ?_, ?_, hjr, ?_⟩
    · rw [Rw_drop, show n + (b - n) = b by omega]; omega
    · intro r' hr'
      rw [Rw_drop]
      have := hRm (n + r') (by omega) (by omega)
      omega
    · have h1 := walkMinR_le_Rw (xs.take n) (t := t' - 1) (by simp; omega)
      rw [rw_take_le_eq xs (by omega)] at h1
      omega
    · have := sdp_drop_le_of_window xs (c := n) hn (s := b - n) (t := (xs.drop n).length)
        (by omega) le_rfl r (v := uVtx xs b) (w := uVtx xs xs.length) ?_ ?_ hwin
      · exact this
      · change uIdx xs b = _
        rw [show n + (b - n) = b by omega]
      · change uIdx xs xs.length = _
        rw [hlen, show n + (xs.length - n) = xs.length by omega]

end DirectedUST.Mullin
