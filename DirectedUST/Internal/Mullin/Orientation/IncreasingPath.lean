module

public import DirectedUST.Infrastructure.Mullin.Orientation.Increasing
public import DirectedUST.Infrastructure.Mullin.Orientation.Interface
public import DirectedUST.Infrastructure.Mullin.Infinite.CutPaths
public import DirectedUST.Frozen.MullinMap.InstQuiverMullinVertex
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_lowerVertices
public import Mathlib.Combinatorics.Quiver.Path.Vertices

/-!
# Lemma 2.13 for paths of the directed Mullin map started on the yellow arc (packet TP6a-F)

* `yellow_start_recordLow`: a vertex of `{x¹} ∪ (yellow arc)` of `m_n` (the first two blocks of the
  frozen `lowerVertices`) is `u_β` for a strict record-low time `β` of `L`;
* `exists_timePath`: a simple directed path of the quiver `MullinVertex xs` started at such a vertex
  is a `TimePath` (this is also the non-vacuity of `TimePath` on the real objects);
* `lemma_2_13_of_startTime`: Lemma 2.13 (`paper.txt:L1340-1437`) for a simple directed path from
  `u_β`, `β` a start time (a cut time or a purple time), to a vertex of the upper boundary in time
  form (`TimeTarget`);
* `lemma_2_13_target_yellow`: the same for a start in `{x¹} ∪ (yellow arc)`;
* `lemma_2_13_apex_yellow`: the apex-ending form (end vertex `u_n = x²`);
* `lemma_2_13_open_of_startTime`, `lemma_2_13_open_yellow`: claim (Z), a path ending at the tail of
  an unmatched `e2` step `s` has all its time pairs `≤ s`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST DirectedUST.Internal

/-! ### The yellow arc: record-low times -/

theorem uAt_zero (xs : List Step) : uAt xs 0 = 0 := by
  unfold uAt
  rw [List.take_zero]
  rfl

theorem RecordLow.snoc {xs : List Step} {β : ℕ} (h : RecordLow xs β) (x : Step) :
    RecordLow (xs ++ [x]) β := by
  have h1 := h.1
  refine ⟨by simp; omega, fun t ht => ?_⟩
  rw [Lpos_snoc_le xs x h1, Lpos_snoc_le xs x (by omega)]
  exact h.2 t ht

/-- The head of a yellow dart of the left stack is `u_β` for a strict record-low time `β`. -/
theorem yellow_head_recordLow (xs : List Step) :
    ∀ q ∈ (MullinTriangulation.ofWalk xs).lst, (MullinTriangulation.ofWalk xs).dcol q = .yellow →
      ∃ β, RecordLow xs β ∧ uAt xs β = (MullinTriangulation.ofWalk xs).dhead q := by
  induction xs using List.reverseRecOn with
  | nil => intro q hq; simp [ofWalk_nil, init_lst] at hq
  | append_singleton xs x ih =>
    have hs := ofWalk_wf xs
    obtain ⟨E, hE⟩ := step_edges_ext (MullinTriangulation.ofWalk xs) (xs.length + 1) x
    have old : ∀ q ∈ (MullinTriangulation.ofWalk xs).lst,
        (MullinTriangulation.ofWalk (xs ++ [x])).dcol q = .yellow →
        ∃ β, RecordLow (xs ++ [x]) β ∧
          uAt (xs ++ [x]) β = (MullinTriangulation.ofWalk (xs ++ [x])).dhead q := by
      intro q hq hc
      have hlt := hs.lst_lt q hq
      rw [ofWalk_append_singleton] at hc ⊢
      rw [dcol_ext hE hlt] at hc
      obtain ⟨β, hβ, hu⟩ := ih q hq hc
      exact ⟨β, hβ.snoc x, by rw [uAt_snoc_le xs x hβ.1, hu, dhead_ext hE hlt]⟩
    intro q hq hc
    have hq0 := hq
    rw [ofWalk_append_singleton] at hq
    rcases step_split (MullinTriangulation.ofWalk xs) (xs.length + 1) x with
      ⟨c, -, he⟩ | ⟨c, -, he⟩ | ⟨p, rest, hl, -, he⟩ | ⟨q', rest, -, he⟩
    · rw [he] at hq
      have hq' : q = 2 * (MullinTriangulation.ofWalk xs).edges.length ∨
          q ∈ (MullinTriangulation.ofWalk xs).lst := by
        simpa [MullinTriangulation.pushL] using hq
      rcases hq' with rfl | hq'
      · have hnew := new_dart0 (MullinTriangulation.ofWalk xs)
          ((MullinTriangulation.ofWalk xs).pushL (xs.length + 1) c)
          ⟨c, (MullinTriangulation.ofWalk xs).dtail (MullinTriangulation.ofWalk xs).act,
            (MullinTriangulation.ofWalk xs).vred.length, xs.length + 1⟩
          [⟨.green, (MullinTriangulation.ofWalk xs).vred.length,
            (MullinTriangulation.ofWalk xs).dhead (MullinTriangulation.ofWalk xs).act,
            xs.length + 1⟩] rfl
        have hu : uV (xs ++ [x]) = (MullinTriangulation.ofWalk xs).vred.length := by
          change (MullinTriangulation.ofWalk (xs ++ [x])).u = _
          rw [ofWalk_append_singleton, he]
          exact DirectedUST.Internal.pushL_u _ _ _
        have hcy : c = .yellow := by
          rw [ofWalk_append_singleton, he, hnew.1] at hc
          exact hc
        refine ⟨xs.length + 1, ?_, ?_⟩
        · rcases step_summary xs x with ⟨hx, -⟩ | ⟨-, c0, -, -, -, -, -, hc6⟩ | ⟨-, -, hlazy⟩
          · rcases hx with ⟨rfl, -⟩ | ⟨rfl, h2, h3⟩
            · exfalso
              have he' : (MullinTriangulation.ofWalk xs).pushL (xs.length + 1) .red =
                  (MullinTriangulation.ofWalk xs).pushL (xs.length + 1) c := he
              rw [hcy] at he'
              have := congrArg MullinTriangulation.edges he'
              simp [MullinTriangulation.pushL] at this
            · refine ⟨by simp, fun t ht => ?_⟩
              rw [h2, Lpos_snoc_le xs _ (by omega : t ≤ xs.length)]
              have := h3 t (by omega)
              omega
          · exfalso
            have := uV_take_lt xs (c0 - 1)
            omega
          · exfalso
            have := uV_lt xs
            omega
        · have e : uAt (xs ++ [x]) (xs.length + 1) = uV (xs ++ [x]) := by
            have := uAt_length (xs ++ [x])
            simp only [List.length_append, List.length_singleton] at this
            exact this
          rw [e, hu, ofWalk_append_singleton, he]
          exact hnew.2.2.1.symm
      · exact old q hq' hc
    · rw [he] at hq
      exact old q (by simpa [MullinTriangulation.pushR] using hq) hc
    · rw [he] at hq
      have hq' : q ∈ rest := by simpa [MullinTriangulation.popL] using hq
      exact old q (by rw [hl]; exact List.mem_cons_of_mem _ hq') hc
    · rw [he] at hq
      exact old q (by simpa [MullinTriangulation.popR] using hq) hc

/-- Going up the left stack from the bottom, the tail of a dart is the head of the previous one,
and the tail of the bottom dart is `u_0 = 0`. -/
theorem lst_rev_dtail (xs : List Step) {i : ℕ}
    (hi : i < (MullinTriangulation.ofWalk xs).lst.reverse.length) :
    (MullinTriangulation.ofWalk xs).dtail ((MullinTriangulation.ofWalk xs).lst.reverse[i]) =
      (MullinTriangulation.ofWalk xs).dhead
        ((1 :: (MullinTriangulation.ofWalk xs).lst.reverse)[i]'(by simp at hi ⊢; omega)) := by
  set s := MullinTriangulation.ofWalk xs with hsdef
  have hch := (ofWalk_wf xs).lchain
  rw [← hsdef] at hch
  have hrev : (s.act :: (s.lst ++ [1])).reverse = (1 :: s.lst.reverse) ++ [s.act] := by simp
  have hch' : List.IsChain (fun a b => s.dhead a = s.dtail b)
      ((1 :: s.lst.reverse) ++ [s.act]) := by
    rw [← hrev, List.isChain_reverse]
    exact hch
  rw [List.isChain_iff_getElem] at hch'
  have hlen : i + 1 < ((1 :: s.lst.reverse) ++ [s.act]).length := by simp at hi ⊢; omega
  have h := hch' i hlen
  have e1 : ((1 :: s.lst.reverse) ++ [s.act])[i]'(by omega) =
      (1 :: s.lst.reverse)[i]'(by simp at hi ⊢; omega) :=
    List.getElem_append_left (by simp at hi ⊢; omega)
  have e2 : ((1 :: s.lst.reverse) ++ [s.act])[i + 1]'hlen = s.lst.reverse[i] := by
    rw [List.getElem_append_left (by simp at hi ⊢; omega)]
    simp
  rw [e1, e2] at h
  exact h.symm

/-- The first `#yellow` darts of the left stack, read from the bottom, are yellow. -/
theorem lst_rev_yellow (xs : List Step) {i : ℕ}
    (hi : i < (MullinTriangulation.ofWalk xs).lowerLeft.length) :
    ∃ hi' : i < (MullinTriangulation.ofWalk xs).lst.reverse.length,
      (MullinTriangulation.ofWalk xs).dcol ((MullinTriangulation.ofWalk xs).lst.reverse[i]) =
        .yellow := by
  set s := MullinTriangulation.ofWalk xs with hsdef
  obtain ⟨c, d, hcd⟩ := (ofWalk_wf xs).lcol
  rw [← hsdef] at hcd
  have hrev : s.lst.reverse.map s.dcol = List.replicate d .yellow ++ List.replicate c .red := by
    rw [List.map_reverse, hcd, List.reverse_append, List.reverse_replicate,
      List.reverse_replicate]
  have hlen : s.lowerLeft.length = d := by
    unfold MullinTriangulation.lowerLeft
    rw [length_filter_dcol, hrev]
    simp [List.count_replicate]
  have hl : (s.lst.reverse.map s.dcol).length = d + c := by rw [hrev]; simp
  have hi' : i < s.lst.reverse.length := by
    rw [List.length_map] at hl
    omega
  refine ⟨hi', ?_⟩
  have h1 : (s.lst.reverse.map s.dcol)[i]'(by rw [List.length_map]; exact hi') =
      s.dcol (s.lst.reverse[i]) := List.getElem_map _
  rw [← h1]
  have h2 : (s.lst.reverse.map s.dcol)[i]? = (List.replicate d EdgeColor.yellow ++
      List.replicate c EdgeColor.red)[i]? := by rw [hrev]
  rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hi'),
    List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at h2
  simpa [show i < d by omega] using h2

/-- The corner `C¹` is based at `x¹ = u_0 = 0`. -/
theorem tailM_c1_ofWalk {xs : List Step} (hxs : xs ≠ []) :
    (MullinTriangulation.ofWalk xs).tailM (MullinTriangulation.ofWalk xs).toData.c1 = 0 := by
  have hs := ofWalk_wf xs
  change (MullinTriangulation.ofWalk xs).tailM (MullinTriangulation.ofWalk xs).startM = 0
  cases hl : (MullinTriangulation.ofWalk xs).lst.reverse with
  | nil =>
    have hl' : (MullinTriangulation.ofWalk xs).lst = [] := by simpa using hl
    rw [hs.startM_nil hl', tailM_endM_ofWalk hxs, u_eq_topHead xs, hl']
    rfl
  | cons q qs =>
    rw [hs.startM_cons (q := q) (by rw [hl]; rfl)]
    have hi : 0 < (MullinTriangulation.ofWalk xs).lst.reverse.length := by rw [hl]; simp
    have h := lst_rev_dtail xs hi
    have e : (MullinTriangulation.ofWalk xs).lst.reverse[0] = q := by simp [hl]
    rw [e] at h
    change (MullinTriangulation.ofWalk xs).dtail q = 0
    rw [h]
    exact dhead_one_eq xs

/-- **Yellow starts are record-low times.**  A vertex of `{x¹} ∪ (yellow arc)` of `m_n` is `u_β` for
a strict record-low time `β` of `L`. -/
theorem yellow_start_recordLow {xs : List Step} (hxs : xs ≠ []) {v : ℕ}
    (hv : v = (MullinTriangulation.ofWalk xs).tailM (MullinTriangulation.ofWalk xs).toData.c1 ∨
      v ∈ (MullinTriangulation.ofWalk xs).toData.lowerLeft.flatMap fun x =>
        [(MullinTriangulation.ofWalk xs).tailM x, (MullinTriangulation.ofWalk xs).headM x]) :
    ∃ β, RecordLow xs β ∧ uAt xs β = v := by
  have hzero : ∃ β, RecordLow xs β ∧ uAt xs β = 0 := ⟨0, recordLow_zero xs, uAt_zero xs⟩
  rcases hv with rfl | hv
  · rw [tailM_c1_ofWalk hxs]; exact hzero
  · obtain ⟨x, hx, hvx⟩ := List.mem_flatMap.1 hv
    have hx' : x ∈ ((MullinTriangulation.ofWalk xs).lst.reverse.map Sum.inl).take
        (MullinTriangulation.ofWalk xs).lowerLeft.length := by
      have : (MullinTriangulation.ofWalk xs).toData.lowerLeft =
          (MullinTriangulation.ofWalk xs).toData.baSeg.take
            (MullinTriangulation.ofWalk xs).toData.vidx := rfl
      rw [this, ofWalk_baSeg, toData_vidx] at hx
      exact hx
    obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hx'
    have hiy : i < (MullinTriangulation.ofWalk xs).lowerLeft.length := by omega
    obtain ⟨hi', hcol⟩ := lst_rev_yellow xs hiy
    have hmem : (MullinTriangulation.ofWalk xs).lst.reverse[i] ∈
        (MullinTriangulation.ofWalk xs).lst := List.mem_reverse.1 (List.getElem_mem _)
    have hhead := yellow_head_recordLow xs _ hmem hcol
    rw [List.getElem_map] at hvx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvx
    rcases hvx with rfl | rfl
    · change ∃ β, RecordLow xs β ∧ uAt xs β =
        (MullinTriangulation.ofWalk xs).dtail ((MullinTriangulation.ofWalk xs).lst.reverse[i])
      rw [lst_rev_dtail xs hi']
      rcases i with _ | i
      · simp only [List.getElem_cons_zero]
        rw [dhead_one_eq]; exact hzero
      · simp only [List.getElem_cons_succ]
        obtain ⟨hi2, hcol2⟩ := lst_rev_yellow xs (by omega : i < _)
        exact yellow_head_recordLow xs _ (List.mem_reverse.1 (List.getElem_mem _)) hcol2
    · exact hhead

/-! ### Paths of the directed Mullin map as time paths -/

/-- The darts of a path of the directed Mullin map, in order. -/
def pathDarts {xs : List Step} : {a b : MullinVertex xs} → Quiver.Path a b → List MDart
  | _, _, .nil => []
  | _, _, .cons p e => pathDarts p ++ [e.1]

theorem pathDarts_nil {xs : List Step} (a : MullinVertex xs) :
    pathDarts (Quiver.Path.nil : Quiver.Path a a) = [] := by
  simp [pathDarts]

theorem pathDarts_cons {xs : List Step} {a b c : MullinVertex xs} (p : Quiver.Path a b)
    (e : b ⟶ c) : pathDarts (p.cons e) = pathDarts p ++ [e.1] := by
  simp [pathDarts]

theorem pathDarts_length {xs : List Step} {a b : MullinVertex xs} (p : Quiver.Path a b) :
    (pathDarts p).length = p.length := by
  induction p with
  | nil => simp [pathDarts_nil]
  | cons p e ih => simp [pathDarts_cons, ih]

theorem mem_orientation_of_mem_pathDarts {xs : List Step} {a b : MullinVertex xs}
    (p : Quiver.Path a b) {x : MDart} (hx : x ∈ pathDarts p) : x ∈ orientation xs := by
  induction p with
  | nil => simp [pathDarts_nil] at hx
  | cons p e ih =>
    rw [pathDarts_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih hx
    · rw [List.mem_singleton] at hx; rw [hx]; exact e.2.1

theorem MullinVertex.eq_of_val {xs : List Step} {v w : MullinVertex xs} (h : v.val = w.val) :
    v = w := by
  cases v; cases w; cases h; rfl

/-- A simple directed path of the directed Mullin map started at a start time is a time path whose
arrows are the time pairs of its darts. -/
theorem exists_timePath {xs : List Step} {a : MullinVertex xs} {β : ℕ} (hβ : IsStartTime xs β)
    (hβa : uAt xs β = a.val) : ∀ {c : MullinVertex xs} (p : Quiver.Path a c), p.vertices.Nodup →
    ∃ A B : ℕ → ℕ, TimePath xs p.length A B ∧ B 0 = β ∧ uAt xs (B p.length) = c.val ∧
      (∀ i, i ≤ p.length → ∃ v ∈ p.vertices, uAt xs (B i) = v.val) ∧
      (pathDarts p).map (tpair xs) = (List.range p.length).map fun i => (A (i + 1), B (i + 1)) := by
  intro c p
  induction p with
  | nil =>
    intro _
    refine ⟨fun _ => 0, fun _ => β, ⟨hβ, fun i h1 h2 => ?_, fun i hi => ?_, fun i j hi hj _ => ?_⟩,
      rfl, hβa, fun i _ => ⟨a, by simp, hβa⟩, by simp [pathDarts_nil]⟩
    · simp at h2; omega
    · simp at hi
    · simp at hi hj; omega
  | @cons c' c p e ih =>
    intro hnd
    rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.nodup_append] at hnd
    obtain ⟨hp, -, hdis⟩ := hnd
    have hc : c ∉ p.vertices := fun hmem => hdis c hmem c (by simp) rfl
    obtain ⟨A, B, hT, hB0, hBk, hV, hD⟩ := ih hp
    set k := p.length with hk
    have hlen : (p.cons e).length = k + 1 := rfl
    have hA : ∀ i, i ≤ k → Function.update A (k + 1) (tpair xs e.1).1 i = A i := fun i hi =>
      Function.update_of_ne (by omega) _ _
    have hB : ∀ i, i ≤ k → Function.update B (k + 1) (tpair xs e.1).2 i = B i := fun i hi =>
      Function.update_of_ne (by omega) _ _
    have hA1 : Function.update A (k + 1) (tpair xs e.1).1 (k + 1) = (tpair xs e.1).1 :=
      Function.update_self ..
    have hB1 : Function.update B (k + 1) (tpair xs e.1).2 (k + 1) = (tpair xs e.1).2 :=
      Function.update_self ..
    have htail : uAt xs (tpair xs e.1).1 = c'.val := (tpair_tail e.2.1).symm.trans e.2.2.1
    have hhead : uAt xs (tpair xs e.1).2 = c.val := (tpair_head e.2.1).symm.trans e.2.2.2
    have hoff : ∀ i, i ≤ k → uAt xs (B i) ≠ c.val := by
      intro i hi he
      obtain ⟨v, hv, hvu⟩ := hV i hi
      exact hc (MullinVertex.eq_of_val (hvu.symm.trans he) ▸ hv)
    refine ⟨Function.update A (k + 1) (tpair xs e.1).1, Function.update B (k + 1) (tpair xs e.1).2,
      ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hB 0 (by omega), hB0]; exact hβ
    · intro i h1 h2
      rw [hlen] at h2
      rcases Nat.lt_or_eq_of_le h2 with h3 | rfl
      · rw [hA i (by omega), hB i (by omega)]; exact hT.arrow i h1 (by omega)
      · rw [hA1, hB1]; exact isTimeArrow_tpair e.2.1
    · intro i hi
      rw [hlen] at hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h3 | rfl
      · rw [hB i (by omega), hA (i + 1) (by omega)]; exact hT.link i h3
      · rw [hB k le_rfl, hA1, hBk, htail]
    · intro i j hi hj he
      rw [hlen] at hi hj
      rcases Nat.lt_or_eq_of_le hi with h3 | rfl
      · rcases Nat.lt_or_eq_of_le hj with h4 | rfl
        · rw [hB i (by omega), hB j (by omega)] at he
          exact hT.simple i j (by omega) (by omega) he
        · rw [hB i (by omega), hB1, hhead] at he
          exact absurd he (hoff i (by omega))
      · rcases Nat.lt_or_eq_of_le hj with h4 | h4
        · rw [hB j (by omega), hB1, hhead] at he
          exact absurd he.symm (hoff j (by omega))
        · exact h4.symm
    · rw [hB 0 (by omega), hB0]
    · rw [hlen, hB1, hhead]
    · intro i hi
      rw [hlen] at hi
      rcases Nat.lt_or_eq_of_le hi with h3 | rfl
      · obtain ⟨v, hv, hvu⟩ := hV i (by omega)
        exact ⟨v, (Quiver.Path.mem_vertices_cons p e).2 (Or.inl hv), by rw [hB i (by omega), hvu]⟩
      · exact ⟨c, (Quiver.Path.mem_vertices_cons p e).2 (Or.inr rfl), by rw [hB1, hhead]⟩
    · rw [pathDarts_cons, List.map_append, hD, hlen, List.range_succ, List.map_append]
      congr 1
      · apply List.map_congr_left
        intro i hi
        have := List.mem_range.1 hi
        rw [hA (i + 1) (by omega), hB (i + 1) (by omega)]
      · simp

/-- **Lemma 2.13, time form of both ends.**  For a simple directed path of `(m_n, E_n)` that starts
at `u_β` for a start time `β` (`IsStartTime`: a cut time, e.g. a strict record-low time of `L`, or
a purple time, e.g. the time of an unmatched `n2` step) and ends at a vertex of the upper boundary
(`TimeTarget`), the time pairs `(a_j, b_j)` of its darts satisfy `a_j < b_j ≤ n` and
`b_j ≤ a_{j+1}`. -/
theorem lemma_2_13_of_startTime (xs : List Step) {a b : MullinVertex xs} (p : Quiver.Path a b)
    (hsimple : p.vertices.Nodup) {β : ℕ} (hβ : IsStartTime xs β) (hβa : uAt xs β = a.val)
    (hb : TimeTarget xs b.val) :
    ((pathDarts p).map (tpair xs)).IsChain (fun u v => u.2 ≤ v.1) ∧
    ∀ x ∈ pathDarts p, (tpair xs x).1 < (tpair xs x).2 ∧ (tpair xs x).2 ≤ xs.length := by
  refine ⟨?_, fun x hx => tpair_lt (mem_orientation_of_mem_pathDarts p hx)⟩
  obtain ⟨A, B, hT, -, hBk, -, hD⟩ := exists_timePath hβ hβa p hsimple
  have hinc := hT.incr (by rw [hBk]; exact hb)
  rw [hD, List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  exact hinc (i + 1) (by omega)

/-- **Claim (Z), time form of the start.**  A simple directed path from `u_β`, `β` a start time, to
the tail `u_s` of an unmatched `e2` step `s` (an open blue half edge) only uses darts with time
pairs `≤ s`. -/
theorem lemma_2_13_open_of_startTime (xs : List Step) {a b : MullinVertex xs} (p : Quiver.Path a b)
    (hsimple : p.vertices.Nodup) {β : ℕ} (hβ : IsStartTime xs β) (hβa : uAt xs β = a.val)
    {s : ℕ} (hs : IsOpenAt xs s) (hb : b.val = uAt xs s) :
    ∀ x ∈ pathDarts p, (tpair xs x).2 ≤ s := by
  obtain ⟨A, B, hT, -, hBk, -, hD⟩ := exists_timePath hβ hβa p hsimple
  have hsu : uAt xs s = uAt xs (B p.length) := by rw [hBk, hb]
  have hinc : TimePath.Incr A B p.length := hT.incr (Or.inr ⟨s, hs, hsu⟩)
  have hlast := hT.last_le_open hs hsu
  intro x hx
  have hmem : tpair xs x ∈ (pathDarts p).map (tpair xs) := List.mem_map_of_mem hx
  rw [hD] at hmem
  obtain ⟨i, hi, he⟩ := List.mem_map.1 hmem
  have hi' := List.mem_range.1 hi
  have h1 := hT.b_mono le_rfl hinc p.length (i + 1) (by omega) le_rfl
  have h2 : (tpair xs x).2 = B (i + 1) := by rw [← he]
  omega

/-- **Lemma 2.13, yellow start, any end on the upper boundary (time form of the end).** -/
theorem lemma_2_13_target_yellow (xs : List Step) (hxs : xs ≠ []) {a b : MullinVertex xs}
    (p : Quiver.Path a b) (hsimple : p.vertices.Nodup)
    (ha : a.val = (MullinTriangulation.ofWalk xs).tailM (MullinTriangulation.ofWalk xs).toData.c1 ∨
      a.val ∈ (MullinTriangulation.ofWalk xs).toData.lowerLeft.flatMap fun x =>
        [(MullinTriangulation.ofWalk xs).tailM x, (MullinTriangulation.ofWalk xs).headM x])
    (hb : TimeTarget xs b.val) :
    ((pathDarts p).map (tpair xs)).IsChain (fun u v => u.2 ≤ v.1) ∧
    ∀ x ∈ pathDarts p, (tpair xs x).1 < (tpair xs x).2 ∧ (tpair xs x).2 ≤ xs.length := by
  obtain ⟨β, hβ, hβa⟩ := yellow_start_recordLow hxs ha
  exact lemma_2_13_of_startTime xs p hsimple (Or.inl hβ.isCutTime) hβa hb

/-- **Lemma 2.13, apex-ending form, yellow start** (`paper.txt:L1340-1437`, (2.14)).  For a simple
directed path of `(m_n, E_n)` from a vertex of `{x¹} ∪ (yellow arc)` to the apex `u_n = x²`, the
time pairs `(a_j, b_j)` of its darts satisfy `a_j < b_j ≤ n` and `b_j ≤ a_{j+1}`. -/
theorem lemma_2_13_apex_yellow (xs : List Step) (hxs : xs ≠ []) {a b : MullinVertex xs}
    (p : Quiver.Path a b) (hsimple : p.vertices.Nodup)
    (ha : a.val = (MullinTriangulation.ofWalk xs).tailM (MullinTriangulation.ofWalk xs).toData.c1 ∨
      a.val ∈ (MullinTriangulation.ofWalk xs).toData.lowerLeft.flatMap fun x =>
        [(MullinTriangulation.ofWalk xs).tailM x, (MullinTriangulation.ofWalk xs).headM x])
    (hb : b.val = (MullinTriangulation.ofWalk xs).u) :
    ((pathDarts p).map (tpair xs)).IsChain (fun u v => u.2 ≤ v.1) ∧
    ∀ x ∈ pathDarts p, (tpair xs x).1 < (tpair xs x).2 ∧ (tpair xs x).2 ≤ xs.length :=
  lemma_2_13_target_yellow xs hxs p hsimple ha
    (by rw [hb, ← uAt_length]; exact timeTarget_apex xs)

/-- **Claim (Z), yellow start.**  A simple directed path from a vertex of `{x¹} ∪ (yellow arc)` to
the tail `u_s` of an unmatched `e2` step `s` (an open blue half edge) only uses darts with time
pairs `≤ s`. -/
theorem lemma_2_13_open_yellow (xs : List Step) (hxs : xs ≠ []) {a b : MullinVertex xs}
    (p : Quiver.Path a b) (hsimple : p.vertices.Nodup)
    (ha : a.val = (MullinTriangulation.ofWalk xs).tailM (MullinTriangulation.ofWalk xs).toData.c1 ∨
      a.val ∈ (MullinTriangulation.ofWalk xs).toData.lowerLeft.flatMap fun x =>
        [(MullinTriangulation.ofWalk xs).tailM x, (MullinTriangulation.ofWalk xs).headM x])
    {s : ℕ} (hs : IsOpenAt xs s) (hb : b.val = uAt xs s) :
    ∀ x ∈ pathDarts p, (tpair xs x).2 ≤ s := by
  obtain ⟨β, hβ, hβa⟩ := yellow_start_recordLow hxs ha
  exact lemma_2_13_open_of_startTime xs p hsimple (Or.inl hβ.isCutTime) hβa hs hb

end DirectedUST.Mullin
