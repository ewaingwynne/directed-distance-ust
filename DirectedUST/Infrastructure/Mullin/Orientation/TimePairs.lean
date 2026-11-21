module

public import DirectedUST.Infrastructure.Mullin.Orientation.Step

/-!
# Time pairs of the oriented darts, and the dictionary `tpairSet_eq` (packet TP4)

* `tpair xs x`: the time pair of an oriented dart (`paper.txt` §2.3, Definition 2.9);
* `redTimes`, `blackPairs`: the walk-level data of the dictionary (red darts are the `E`/`W`
  steps, black darts are the matched `N`/`S` pairs, first returns of `R`);
* `tpairSet_eq`: the set of (kind, time pair) of the oriented darts of `xs` is
  `{(false, j-1, j) | j ∈ redTimes xs} ∪ {(true, a, b) | (a, b) ∈ blackPairs xs}`;
* `tpair_lt`, `tpair_red`, `tpair_injOn`, `mem_orientation_take_iff`, `tpair_take`,
  `tpair_prefix_stable`: the consequences consumed by Theorem 1.7 and Proposition 7.1.

The matching lemma `OpenPair.rst_matching` identifies the top of the right stack at an `n2` step
with the dart pushed at the matching `e2` step (`rst_extend`: between the two steps only blue darts
are pushed on top of it).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

/-! ### Time pairs -/

/-- Time pair of an oriented dart of `m_{|xs|}`: red/yellow darts get `(b - 1, b)` where `b` is the
birth of the triangle containing the reverse dart, black darts get the births of the two paired
half edges. -/
def tpair (xs : List Step) (x : MDart) : ℕ × ℕ :=
  let t := MullinTriangulation.ofWalk xs
  match x with
  | .inl d => let b := ((t.triOf (dartRev d)).map TTri.birth).getD 0; (b - 1, b)
  | .inr j => match t.alp x with
     | .inr j' => (min j j', max j j')
     | .inl _ => (0, 0)

/-- `u_j` of the walk `xs` (stage `j`). -/
def uAt (xs : List Step) (j : ℕ) : ℕ := (MullinTriangulation.ofWalk (xs.take j)).u

/-- kind of the dart: black (`inr`) or red/yellow (`inl`). -/
def isBlack : MDart → Bool
  | .inr _ => true
  | .inl _ => false

theorem step_appendOnly (s : MullinTriangulation) (j : ℕ) (x : Step) :
    ∃ new T, AppendOnly s (s.step j x) new T := by
  cases x with
  | e1 => exact ⟨_, _, pushL_appendOnly s j .red⟩
  | e2 => exact ⟨_, _, pushR_appendOnly s j .blue⟩
  | n1 =>
    simp only [MullinTriangulation.step]
    split
    · split_ifs
      · exact ⟨_, _, popL_appendOnly s j _ _⟩
      · exact ⟨_, _, pushL_appendOnly s j .yellow⟩
    · exact ⟨_, _, pushL_appendOnly s j .yellow⟩
  | n2 =>
    simp only [MullinTriangulation.step]
    split
    · split_ifs
      · exact ⟨_, _, popR_appendOnly s j _ _⟩
      · exact ⟨_, _, pushR_appendOnly s j .purple⟩
    · exact ⟨_, _, pushR_appendOnly s j .purple⟩

/-- the triangle created at a step contains the reverse of a new red/yellow dart -/
theorem newDart_inl_triOf (xs : List Step) (x : Step) {d : ℕ}
    (h : newDart (MullinTriangulation.ofWalk xs) x = some (Sum.inl d)) :
    ∃ t, (MullinTriangulation.ofWalk (xs ++ [x])).triOf (dartRev d) = some t ∧
      t.birth = xs.length + 1 := by
  have hs := ofWalk_wf xs
  have hst0 := ofWalk_append_singleton xs x
  rw [hst0]
  set s := MullinTriangulation.ofWalk xs with hsdef
  rcases step_cases s (xs.length + 1) x with ⟨rfl, hst⟩ | ⟨rfl, hst⟩ | ⟨rfl, p, rest, hl, hp, hst⟩ |
    ⟨rfl, hn, hst⟩ | ⟨rfl, q, rest, hr, hq, hst⟩ | ⟨rfl, hn, hst⟩
  · rw [hst]
    simp only [newDart, Option.some.injEq, Sum.inl.injEq] at h
    subst h
    have ho := pushL_appendOnly s (xs.length + 1) .red
    refine ⟨⟨s.act, 2 * (s.edges.length + 1) + 1, 2 * s.edges.length + 1, xs.length + 1⟩,
      ho.triOf_new_of_mem (triOf_none_of_ge hs (by rw [dartRev_even]; omega)) ?_, rfl⟩
    simp [dartRev_even, TTri.darts]
  · simp [newDart] at h
  · rw [hst]
    simp only [newDart, hl, hp, if_true, Option.some.injEq, Sum.inl.injEq] at h
    subst h
    have ho := popL_appendOnly s (xs.length + 1) p rest
    have hpl : p < 2 * s.edges.length := hs.lst_lt p (by rw [hl]; simp)
    have hnone : s.triOf p = none :=
      (hs.triOf_eq_none_iff hpl).2 (hs.mem_lst_bdry (by rw [hl]; simp))
    refine ⟨⟨p, s.act, 2 * s.edges.length + 1, xs.length + 1⟩, ?_, rfl⟩
    rw [dartRev_dartRev]
    exact ho.triOf_new_of_mem hnone (by simp [TTri.darts])
  · rw [hst]
    have hl : ∀ p ∈ s.lst.head?, s.dcol p ≠ .red := hn
    have hd : d = 2 * s.edges.length := by
      cases hl' : s.lst with
      | nil => simp [newDart, hl'] at h; exact h.symm
      | cons p rest =>
        have : s.dcol p ≠ .red := hn p (by simp [hl'])
        simp [newDart, hl', this] at h; exact h.symm
    subst hd
    have ho := pushL_appendOnly s (xs.length + 1) .yellow
    refine ⟨⟨s.act, 2 * (s.edges.length + 1) + 1, 2 * s.edges.length + 1, xs.length + 1⟩,
      ho.triOf_new_of_mem (triOf_none_of_ge hs (by rw [dartRev_even]; omega)) ?_, rfl⟩
    simp [dartRev_even, TTri.darts]
  · simp [newDart, hr, hq] at h
  · cases hr : s.rst with
    | nil => simp [newDart, hr] at h
    | cons q rest =>
      have : s.dcol q ≠ .blue := hn q (by simp [hr])
      simp [newDart, hr, this] at h


/-- details of the new black dart of a right pop -/
theorem newDart_inr_info (xs : List Step) (x : Step) {a : ℕ}
    (h : newDart (MullinTriangulation.ofWalk xs) x = some (Sum.inr a)) :
    x = .n2 ∧ ∃ q rest t', (MullinTriangulation.ofWalk xs).rst = q :: rest ∧
      (MullinTriangulation.ofWalk xs).dcol q = .blue ∧
      (MullinTriangulation.ofWalk xs).triOf (dartRev q) = some t' ∧ t'.birth = a ∧
      a < xs.length + 1 ∧
      (MullinTriangulation.ofWalk (xs ++ [x])).alp (Sum.inr a) = Sum.inr (xs.length + 1) ∧
      (MullinTriangulation.ofWalk (xs ++ [x])).alp (Sum.inr (xs.length + 1)) = Sum.inr a := by
  cases x with
  | e1 => simp [newDart] at h
  | e2 => simp [newDart] at h
  | n1 =>
    simp only [newDart] at h
    split at h
    · split_ifs at h <;> simp at h
    · simp at h
  | n2 =>
    refine ⟨rfl, ?_⟩
    by_cases hxs : xs = []
    · subst hxs
      simp [newDart, MullinTriangulation.ofWalk, MullinTriangulation.init] at h
    obtain ⟨hs, hE, hj⟩ := ofWalk_step_hyps hxs
    set s := MullinTriangulation.ofWalk xs with hsdef
    cases hr : s.rst with
    | nil => simp [newDart, hr] at h
    | cons q rest =>
      by_cases hq : s.dcol q = .blue
      · obtain ⟨t', ht'⟩ := hs.rst_triOf (q := q) (by rw [hr]; simp)
        simp only [newDart, hr, hq, if_true, ht', Option.map_some, Option.some.injEq,
          Sum.inr.injEq] at h
        have hbirth : t'.birth < xs.length + 1 := by
          have := (hs.tri_birth_mem (triOf_mem ht').1).2.1
          omega
        obtain ⟨-, -, -, hm, -⟩ := popR_toData hs hE hj hr hq
        obtain ⟨-, hfix, halph', halpn', -⟩ := hm t' ht'
        refine ⟨q, rest, t', rfl, hq, ht', h, by omega, ?_, ?_⟩
        · rw [ofWalk_append_singleton]
          have : s.step (xs.length + 1) .n2 = s.popR (xs.length + 1) q rest := by
            simp [MullinTriangulation.step, hr, hq]
          rw [this, ← h]; exact halph'
        · rw [ofWalk_append_singleton]
          have : s.step (xs.length + 1) .n2 = s.popR (xs.length + 1) q rest := by
            simp [MullinTriangulation.step, hr, hq]
          rw [this, ← h]; exact halpn'
      · simp [newDart, hr, hq] at h


/-- the reverse of an oriented red/yellow dart lies in a triangle -/
theorem inl_triOf_some (xs : List Step) {d : ℕ} (hd : (Sum.inl d : MDart) ∈ orientation xs) :
    ∃ t, (MullinTriangulation.ofWalk xs).triOf (dartRev d) = some t := by
  induction xs using List.reverseRecOn generalizing d with
  | nil => rw [orientation_nil] at hd; simp at hd
  | append_singleton xs x ih =>
    rcases (mem_orientation_snoc xs x _).1 hd with h | h
    · obtain ⟨t, ht⟩ := ih h
      obtain ⟨new, T, ho⟩ := step_appendOnly (MullinTriangulation.ofWalk xs) (xs.length + 1) x
      rw [ofWalk_append_singleton]
      exact ⟨t, ho.triOf_old ht⟩
    · obtain ⟨t, ht, -⟩ := newDart_inl_triOf xs x h
      exact ⟨t, ht⟩

theorem tpair_snoc_stable (xs : List Step) (x : Step) {d : MDart} (hd : d ∈ orientation xs) :
    tpair (xs ++ [x]) d = tpair xs d := by
  cases d with
  | inl d0 =>
    obtain ⟨t, ht⟩ := inl_triOf_some xs hd
    obtain ⟨new, T, ho⟩ := step_appendOnly (MullinTriangulation.ofWalk xs) (xs.length + 1) x
    have : (MullinTriangulation.ofWalk (xs ++ [x])).triOf (dartRev d0) = some t := by
      rw [ofWalk_append_singleton]; exact ho.triOf_old ht
    simp only [tpair, this, ht]
  | inr j =>
    have hxs : xs ≠ [] := by
      rintro rfl; rw [orientation_nil] at hd; simp at hd
    obtain ⟨hs, hE, hj⟩ := ofWalk_step_hyps hxs
    obtain ⟨-, -, halp, -⟩ := step_facts hs hE hj x
    rw [mem_orientation_inr] at hd
    obtain ⟨hmem, hne, -⟩ := hd
    have : (MullinTriangulation.ofWalk (xs ++ [x])).alp (Sum.inr j) =
        (MullinTriangulation.ofWalk xs).alp (Sum.inr j) := by
      rw [ofWalk_append_singleton]
      exact halp _ hmem hne
    simp only [tpair, this]

/-- the time pair of the new dart of a step -/
theorem tpair_newDart (xs : List Step) (x : Step) {n : MDart}
    (h : newDart (MullinTriangulation.ofWalk xs) x = some n) :
    (isBlack n = false → tpair (xs ++ [x]) n = (xs.length, xs.length + 1)) ∧
    (∀ a, n = Sum.inr a → tpair (xs ++ [x]) n = (a, xs.length + 1) ∧ a < xs.length + 1) := by
  constructor
  · intro hb
    cases n with
    | inr a => simp [isBlack] at hb
    | inl d =>
      obtain ⟨t, ht, hb⟩ := newDart_inl_triOf xs x h
      simp [tpair, ht, hb]
  · intro a ha
    subst ha
    obtain ⟨-, q, rest, t', -, -, -, hb, hlt, hal, -⟩ := newDart_inr_info xs x h
    refine ⟨?_, hlt⟩
    simp only [tpair, hal]
    rw [min_eq_left hlt.le, max_eq_right hlt.le]


/-! ### The walk-level data -/

/-- The second coordinate `R(j)` of the walk `xs` at time `j`. -/
def Rw (xs : List Step) (j : ℕ) : ℤ := (listWalkAt xs j).2

theorem listWalkAt_append_le (xs zs : List Step) {j : ℕ} (hj : j ≤ xs.length) :
    listWalkAt (xs ++ zs) j = listWalkAt xs j := by
  rw [listWalkAt_eq_foldl, listWalkAt_eq_foldl, List.take_append_of_le_length hj]

theorem Rw_append_le (xs zs : List Step) {j : ℕ} (hj : j ≤ xs.length) :
    Rw (xs ++ zs) j = Rw xs j := by
  unfold Rw; rw [listWalkAt_append_le xs zs hj]

theorem Rw_snoc_length (xs : List Step) (x : Step) :
    Rw (xs ++ [x]) (xs.length + 1) = Rw xs xs.length + x.vec.2 := by
  unfold Rw
  rw [listWalkAt_snoc_succ]; rfl

theorem Rw_zero (xs : List Step) : Rw xs 0 = 0 := by
  simp [Rw, listWalkAt_eq_foldl]

theorem Rw_succ (xs : List Step) {i : ℕ} {y : Step} (h : xs[i]? = some y) :
    Rw xs (i + 1) = Rw xs i + y.vec.2 := by
  have hi : i < xs.length := (List.getElem?_eq_some_iff.1 h).1
  have e : xs = xs.take i ++ [y] ++ xs.drop (i + 1) := by
    rw [List.append_assoc]
    have h1 : xs.drop i = y :: xs.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hi]
      simp [List.getElem?_eq_getElem hi] at h; rw [h]
    simp only [List.singleton_append, ← h1, List.take_append_drop]
  have hl : (xs.take i).length = i := by simp; omega
  conv_lhs => rw [e]
  conv_rhs => rw [e]
  rw [List.append_assoc]
  have a1 : Rw (xs.take i ++ ([y] ++ xs.drop (i + 1))) (i + 1) = Rw (xs.take i ++ [y]) (i + 1) := by
    rw [← List.append_assoc, Rw_append_le _ _ (by simp [hl])]
  have a2 : Rw (xs.take i ++ ([y] ++ xs.drop (i + 1))) i = Rw (xs.take i) i := by
    rw [← List.append_assoc, Rw_append_le _ _ (by simp [hl]), Rw_append_le _ _ (by simp [hl])]
  rw [a1, a2]
  have := Rw_snoc_length (xs.take i) y
  rw [hl] at this
  exact this

theorem Rw_step_abs (xs : List Step) {i : ℕ} (hi : i < xs.length) :
    Rw xs i - 1 ≤ Rw xs (i + 1) ∧ Rw xs (i + 1) ≤ Rw xs i + 1 := by
  have h : xs[i]? = some xs[i] := List.getElem?_eq_getElem hi
  rw [Rw_succ xs h]
  generalize xs[i] = y
  cases y <;> simp [Step.vec] <;> omega

theorem ofWalk_ext (pre zs : List Step) :
    ∃ E Ts, (MullinTriangulation.ofWalk (pre ++ zs)).edges = (MullinTriangulation.ofWalk pre).edges ++ E ∧
      (MullinTriangulation.ofWalk (pre ++ zs)).tris = (MullinTriangulation.ofWalk pre).tris ++ Ts := by
  induction zs using List.reverseRecOn with
  | nil => exact ⟨[], [], by simp, by simp⟩
  | append_singleton zs x ih =>
    obtain ⟨E, Ts, h1, h2⟩ := ih
    obtain ⟨new, T, ho⟩ := step_appendOnly (MullinTriangulation.ofWalk (pre ++ zs))
      ((pre ++ zs).length + 1) x
    rw [← List.append_assoc, ofWalk_append_singleton]
    refine ⟨E ++ new, Ts ++ [T], ?_, ?_⟩
    · rw [ho.edges, h1, List.append_assoc]
    · rw [ho.tris, h2, List.append_assoc]

theorem triOf_of_tris_append {T T' : MullinTriangulation} {N : List TTri}
    (hN : T'.tris = T.tris ++ N) {d : ℕ} {t : TTri} (h : T.triOf d = some t) :
    T'.triOf d = some t := by
  unfold MullinTriangulation.triOf at h ⊢
  rw [hN, List.find?_append, h]; rfl

theorem ofWalk_ext_dcol (pre zs : List Step) {d : ℕ} (hd : d < 2 * (MullinTriangulation.ofWalk pre).edges.length) :
    (MullinTriangulation.ofWalk (pre ++ zs)).dcol d = (MullinTriangulation.ofWalk pre).dcol d := by
  obtain ⟨E, Ts, h1, -⟩ := ofWalk_ext pre zs
  exact dcol_ext h1 hd

theorem ofWalk_ext_triOf (pre zs : List Step) {d : ℕ} {t : TTri}
    (h : (MullinTriangulation.ofWalk pre).triOf d = some t) :
    (MullinTriangulation.ofWalk (pre ++ zs)).triOf d = some t := by
  obtain ⟨E, Ts, -, h2⟩ := ofWalk_ext pre zs
  exact triOf_of_tris_append h2 h


theorem dcol_step_old (s : MullinTriangulation) (j : ℕ) (x : Step) {q : ℕ}
    (hq : q < 2 * s.edges.length) : (s.step j x).dcol q = s.dcol q := by
  obtain ⟨new, T, ho⟩ := step_appendOnly s j x
  exact ho.dcol_old hq

/-- Extending a walk by steps that never go below the starting level of `R` only pushes blue
darts on the right stack. -/
theorem rst_extend (pre zs : List Step)
    (h : ∀ i, i ≤ zs.length → Rw (pre ++ zs) pre.length ≤ Rw (pre ++ zs) (pre.length + i)) :
    ∃ B : List ℕ, (MullinTriangulation.ofWalk (pre ++ zs)).rst =
        B ++ (MullinTriangulation.ofWalk pre).rst ∧
      (∀ q ∈ B, (MullinTriangulation.ofWalk (pre ++ zs)).dcol q = .blue) ∧
      (B.length : ℤ) = Rw (pre ++ zs) (pre ++ zs).length - Rw (pre ++ zs) pre.length := by
  induction zs using List.reverseRecOn with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | append_singleton zs x ih =>
    have h' : ∀ i, i ≤ zs.length → Rw (pre ++ zs) pre.length ≤ Rw (pre ++ zs) (pre.length + i) := by
      intro i hi
      have := h i (by simp; omega)
      rw [← List.append_assoc] at this
      have e1 : Rw (pre ++ zs ++ [x]) pre.length = Rw (pre ++ zs) pre.length :=
        Rw_append_le (pre ++ zs) [x] (by simp)
      have e2 : Rw (pre ++ zs ++ [x]) (pre.length + i) = Rw (pre ++ zs) (pre.length + i) :=
        Rw_append_le (pre ++ zs) [x] (by simp; omega)
      rw [e1, e2] at this
      exact this
    obtain ⟨B, hB1, hB2, hB3⟩ := ih h'
    have hlast := h (zs.length + 1) (by simp)
    rw [← List.append_assoc] at hlast ⊢
    set ys := pre ++ zs with hys
    have hs := ofWalk_wf ys
    have hlen : ys.length = pre.length + zs.length := by simp [hys]
    have hR1 : Rw (ys ++ [x]) pre.length = Rw ys pre.length := Rw_append_le _ _ (by omega)
    have hR2 := Rw_snoc_length ys x
    have hR3 : Rw (ys ++ [x]) (pre.length + (zs.length + 1)) = Rw ys ys.length + x.vec.2 := by
      rw [← hR2]; congr 1; omega
    rw [hR3, hR1] at hlast
    have hBrst : ∀ q ∈ B, q < 2 * (MullinTriangulation.ofWalk ys).edges.length := by
      intro q hq
      exact (ofWalk_wf ys).rst_lt q (by rw [hB1]; simp [hq])
    have hdcol : ∀ q ∈ B, (MullinTriangulation.ofWalk (ys ++ [x])).dcol q = .blue := by
      intro q hq
      rw [ofWalk_append_singleton, dcol_step_old _ _ _ (hBrst q hq)]
      exact hB2 q hq
    rw [ofWalk_append_singleton] at hdcol ⊢
    have hlen1 : (ys ++ [x]).length = ys.length + 1 := by simp
    rw [hlen1, hR2, hR1]
    rcases step_cases (MullinTriangulation.ofWalk ys) (ys.length + 1) x with ⟨rfl, hst⟩ | ⟨rfl, hst⟩ |
      ⟨rfl, p, rest, hl, hp, hst⟩ | ⟨rfl, hn, hst⟩ | ⟨rfl, q, rest, hr, hq, hst⟩ | ⟨rfl, hn, hst⟩
    · rw [hst] at hdcol ⊢
      exact ⟨B, hB1, hdcol, by simpa [Step.vec] using hB3⟩
    · rw [hst] at hdcol ⊢
      have ho := pushR_appendOnly (MullinTriangulation.ofWalk ys) (ys.length + 1) .blue
      obtain ⟨c0, -⟩ := new_dart0 (MullinTriangulation.ofWalk ys)
        ((MullinTriangulation.ofWalk ys).pushR (ys.length + 1) .blue) _ _ ho.edges
      refine ⟨2 * (MullinTriangulation.ofWalk ys).edges.length :: B, ?_, ?_, ?_⟩
      · have : ((MullinTriangulation.ofWalk ys).pushR (ys.length + 1) .blue).rst =
            2 * (MullinTriangulation.ofWalk ys).edges.length :: (MullinTriangulation.ofWalk ys).rst := rfl
        rw [this, hB1]; rfl
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · simpa using c0
        · exact hdcol q hq
      · simp only [List.length_cons, Step.vec]; push_cast; omega
    · rw [hst] at hdcol ⊢
      exact ⟨B, hB1, hdcol, by simpa [Step.vec] using hB3⟩
    · rw [hst] at hdcol ⊢
      exact ⟨B, hB1, hdcol, by simpa [Step.vec] using hB3⟩
    · rw [hst] at hdcol ⊢
      have hBlen : 1 ≤ B.length := by
        have : (1 : ℤ) ≤ B.length := by simp only [Step.vec] at hlast; omega
        exact_mod_cast this
      have hne : B ≠ [] := by rintro rfl; simp at hBlen
      obtain ⟨b, B', hBB⟩ := List.exists_cons_of_ne_nil hne
      refine ⟨B', ?_, ?_, ?_⟩
      · have : (MullinTriangulation.ofWalk ys).rst = b :: (B' ++ (MullinTriangulation.ofWalk pre).rst) := by
          rw [hB1, hBB]; rfl
        rw [hr] at this
        have hh := List.cons.inj this
        simp only [MullinTriangulation.popR]
        rw [hh.2]
      · intro q hq
        apply hdcol
        rw [hBB]; exact List.mem_cons_of_mem _ hq
      · rw [hBB] at hB3; simp only [List.length_cons, Step.vec] at hB3 ⊢; push_cast at hB3; omega
    · exfalso
      have hBlen : 1 ≤ B.length := by
        have : (1 : ℤ) ≤ B.length := by simp only [Step.vec] at hlast; omega
        exact_mod_cast this
      have hne : B ≠ [] := by rintro rfl; simp at hBlen
      obtain ⟨b, B', hBB⟩ := List.exists_cons_of_ne_nil hne
      have hbb : (MullinTriangulation.ofWalk ys).dcol b = .blue := hB2 b (by rw [hBB]; simp)
      have : (MullinTriangulation.ofWalk ys).rst.head? = some b := by rw [hB1, hBB]; rfl
      exact hn b this hbb


/-- The matching lemma: if `xs[a-1] = e2` and `R` stays `≥ R(a)` from time `a` on and ends at `R(a)`,
then the dart pushed at step `a` is the top of the right stack. -/
theorem rst_matching (xs : List Step) (a : ℕ) (ha : 1 ≤ a) (hax : a ≤ xs.length)
    (hx : xs[a - 1]? = some Step.e2)
    (hopen : ∀ i, a ≤ i → i ≤ xs.length → Rw xs a ≤ Rw xs i)
    (hlev : Rw xs xs.length = Rw xs a) :
    ∃ rest, (MullinTriangulation.ofWalk xs).rst =
        (2 * (MullinTriangulation.ofWalk (xs.take (a - 1))).edges.length) :: rest ∧
      (MullinTriangulation.ofWalk xs).dcol
        (2 * (MullinTriangulation.ofWalk (xs.take (a - 1))).edges.length) = .blue ∧
      ∃ t, (MullinTriangulation.ofWalk xs).triOf
        (dartRev (2 * (MullinTriangulation.ofWalk (xs.take (a - 1))).edges.length)) = some t ∧
        t = ⟨(MullinTriangulation.ofWalk (xs.take (a - 1))).act,
          2 * (MullinTriangulation.ofWalk (xs.take (a - 1))).edges.length + 1,
          2 * ((MullinTriangulation.ofWalk (xs.take (a - 1))).edges.length + 1) + 1, a⟩ := by
  set pre0 := xs.take (a - 1) with hpre0
  have hpre0len : pre0.length = a - 1 := by simp [hpre0]; omega
  have hpre : xs.take a = pre0 ++ [Step.e2] := by
    have : a = (a - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [List.take_succ, hx]; rfl
  set zs := xs.drop a with hzs
  have hxs : (pre0 ++ [Step.e2]) ++ zs = xs := by rw [← hpre, List.take_append_drop]
  have hprelen : (pre0 ++ [Step.e2]).length = a := by simp [hpre0len]; omega
  have hzlen : zs.length = xs.length - a := by simp [hzs]
  obtain ⟨B, hB1, hB2, hB3⟩ := rst_extend (pre0 ++ [Step.e2]) zs (by
    intro i hi
    rw [hxs, hprelen]
    exact hopen (a + i) (by omega) (by omega))
  rw [hxs, hprelen, hlev] at hB3
  have hB0 : B = [] := by
    have : B.length = 0 := by omega
    exact List.length_eq_zero_iff.1 this
  subst hB0
  rw [hxs] at hB1
  set s0 := MullinTriangulation.ofWalk pre0 with hs0
  have hs0wf : WF s0 := ofWalk_wf pre0
  have hstep : MullinTriangulation.ofWalk (pre0 ++ [Step.e2]) = s0.pushR (pre0.length + 1) .blue := by
    rw [ofWalk_append_singleton]; rfl
  have ho := pushR_appendOnly s0 (pre0.length + 1) .blue
  obtain ⟨c0, -⟩ := new_dart0 s0 (s0.pushR (pre0.length + 1) .blue) _ _ ho.edges
  have hE : (s0.pushR (pre0.length + 1) .blue).edges.length = s0.edges.length + 2 := by
    simp [ho.edges]
  have hrst : (MullinTriangulation.ofWalk (pre0 ++ [Step.e2])).rst =
      2 * s0.edges.length :: s0.rst := by rw [hstep]; rfl
  have hlt : 2 * s0.edges.length < 2 * (MullinTriangulation.ofWalk (pre0 ++ [Step.e2])).edges.length := by
    rw [hstep, hE]; omega
  refine ⟨s0.rst, ?_, ?_, ?_⟩
  · rw [hB1, hrst]; rfl
  · have := ofWalk_ext_dcol (pre0 ++ [Step.e2]) zs hlt
    rw [hxs] at this
    rw [this, hstep]
    simpa using c0
  · have hnone : s0.triOf (dartRev (2 * s0.edges.length)) = none :=
      triOf_none_of_ge hs0wf (by rw [dartRev_even]; omega)
    have h1 : (s0.pushR (pre0.length + 1) .blue).triOf (dartRev (2 * s0.edges.length)) =
        some ⟨s0.act, 2 * s0.edges.length + 1, 2 * (s0.edges.length + 1) + 1, pre0.length + 1⟩ := by
      rw [dartRev_even]
      exact ho.triOf_new_of_mem (by rw [← dartRev_even]; exact hnone) (by simp [TTri.darts])
    have h2 := ofWalk_ext_triOf (pre0 ++ [Step.e2]) zs (d := dartRev (2 * s0.edges.length))
      (t := ⟨s0.act, 2 * s0.edges.length + 1, 2 * (s0.edges.length + 1) + 1, pre0.length + 1⟩)
      (by rw [hstep]; exact h1)
    rw [hxs] at h2
    exact ⟨_, h2, by simp only [TTri.mk.injEq, and_true, true_and]; omega⟩


/-! ### The dictionary data: red times and black pairs -/

/-- The times `j` at which the step `xs[j-1]` is an `E`/`W` step (`e1`, `n1`): red/yellow darts. -/
def redTimes (xs : List Step) : Set ℕ :=
  {j | 1 ≤ j ∧ j ≤ xs.length ∧ (xs[j - 1]? = some Step.e1 ∨ xs[j - 1]? = some Step.n1)}

/-- The matched `N`/`S` pairs `(a, b)`: `xs[a-1] = e2`, `xs[b-1] = n2`, and `b` is the first return
of `R` to the level `R(a-1)` after `a`. -/
def blackPairs (xs : List Step) : Set (ℕ × ℕ) :=
  {p | 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ xs.length ∧ xs[p.1 - 1]? = some Step.e2 ∧
    xs[p.2 - 1]? = some Step.n2 ∧ Rw xs (p.1 - 1) = Rw xs p.2 ∧
    ∀ j, p.1 ≤ j → j < p.2 → Rw xs p.2 < Rw xs j}

/-- the set of (kind, time pair) of the oriented darts of a walk -/
def tpairSet (xs : List Step) : Set (Bool × ℕ × ℕ) :=
  {q | ∃ x ∈ orientation xs, q = (isBlack x, tpair xs x)}

/-- `a` is an open up-step of `xs`: `xs[a-1] = e2` and `R` stays at least at its final level after. -/
def OpenPair (xs : List Step) (a : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ xs.length ∧ xs[a - 1]? = some Step.e2 ∧ Rw xs (a - 1) + 1 = Rw xs xs.length ∧
    ∀ i, a ≤ i → i ≤ xs.length → Rw xs xs.length ≤ Rw xs i

theorem getElem?_snoc_lt (xs : List Step) (x : Step) {i : ℕ} (hi : i < xs.length) :
    (xs ++ [x])[i]? = xs[i]? := List.getElem?_append_left hi

theorem getElem?_snoc_length (xs : List Step) (x : Step) : (xs ++ [x])[xs.length]? = some x := by
  simp

theorem blackPairs_snoc_n2 (xs : List Step) (a : ℕ) :
    (a, xs.length + 1) ∈ blackPairs (xs ++ [Step.n2]) ↔ OpenPair xs a := by
  have hR : Rw (xs ++ [Step.n2]) (xs.length + 1) = Rw xs xs.length - 1 := by
    rw [Rw_snoc_length]; simp [Step.vec]; ring
  constructor
  · rintro ⟨h1, h2, h3, h4, -, h6, h7⟩
    simp only at h1 h2 h3 h4 h6 h7
    have ha : a ≤ xs.length := by omega
    have h4' : xs[a - 1]? = some Step.e2 := by
      rw [← getElem?_snoc_lt xs Step.n2 (by omega)]; exact h4
    have h6' : Rw xs (a - 1) = Rw xs xs.length - 1 := by
      rw [← hR, ← h6, Rw_append_le _ _ (by omega)]
    refine ⟨h1, ha, h4', by omega, fun i hi hi' => ?_⟩
    have := h7 i hi (by omega)
    rw [hR, Rw_append_le _ _ hi'] at this
    omega
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, by simp; omega, by simp, ?_, ?_, ?_, ?_⟩
    · simp only; rw [getElem?_snoc_lt xs _ (by omega)]; exact h3
    · simp only; simp
    · simp only; rw [hR, Rw_append_le _ _ (by omega)]; omega
    · intro j hj hj'
      simp only at hj hj'
      rw [hR, Rw_append_le _ _ (by omega)]
      have := h5 j hj (by omega)
      omega

theorem blackPairs_snoc_old (xs : List Step) (x : Step) {p : ℕ × ℕ} (hp : p.2 ≤ xs.length) :
    p ∈ blackPairs (xs ++ [x]) ↔ p ∈ blackPairs xs := by
  unfold blackPairs
  simp only [Set.mem_ofPred_eq]
  have e1 : ∀ i, i ≤ xs.length → Rw (xs ++ [x]) i = Rw xs i := fun i hi => Rw_append_le xs [x] hi
  have e2 : ∀ i, i < xs.length → (xs ++ [x])[i]? = xs[i]? := fun i hi => getElem?_snoc_lt xs x hi
  have hl : (xs ++ [x]).length = xs.length + 1 := by simp
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, h2, hp, ?_, ?_, ?_, ?_⟩
    · rwa [e2 _ (by omega)] at h4
    · rwa [e2 _ (by omega)] at h5
    · rwa [e1 _ (by omega), e1 _ hp] at h6
    · intro j hj hj'
      have := h7 j hj hj'
      rwa [e1 _ hp, e1 _ (by omega)] at this
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, h2, by omega, ?_, ?_, ?_, ?_⟩
    · rwa [e2 _ (by omega)]
    · rwa [e2 _ (by omega)]
    · rwa [e1 _ (by omega), e1 _ hp]
    · intro j hj hj'
      have := h7 j hj hj'
      rwa [e1 _ hp, e1 _ (by omega)]

theorem blackPairs_snoc_new (xs : List Step) (x : Step) {p : ℕ × ℕ} (hp : p.2 = xs.length + 1)
    (h : p ∈ blackPairs (xs ++ [x])) : x = Step.n2 ∧ OpenPair xs p.1 := by
  obtain ⟨a, b⟩ := p
  simp only at hp
  subst hp
  have h' := h
  obtain ⟨-, -, -, -, h5, -⟩ := h'
  simp only [Nat.add_sub_cancel] at h5
  rw [getElem?_snoc_length] at h5
  have hx : x = Step.n2 := Option.some.inj h5
  subst hx
  exact ⟨rfl, (blackPairs_snoc_n2 xs a).1 h⟩

theorem redTimes_snoc (xs : List Step) (x : Step) (j : ℕ) :
    j ∈ redTimes (xs ++ [x]) ↔
      j ∈ redTimes xs ∨ (j = xs.length + 1 ∧ (x = Step.e1 ∨ x = Step.n1)) := by
  unfold redTimes
  simp only [Set.mem_ofPred_eq, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hj : j ≤ xs.length
    · left
      refine ⟨h1, hj, ?_⟩
      rwa [getElem?_snoc_lt xs x (by omega)] at h3
    · right
      have : j = xs.length + 1 := by omega
      subst this
      refine ⟨rfl, ?_⟩
      simp only [Nat.add_sub_cancel, getElem?_snoc_length, Option.some.injEq] at h3
      rcases h3 with h | h
      · left; first | exact h | exact h.symm
      · right; first | exact h | exact h.symm
  · rintro (⟨h1, h2, h3⟩ | ⟨rfl, h⟩)
    · refine ⟨h1, by omega, ?_⟩
      rwa [getElem?_snoc_lt xs x (by omega)]
    · refine ⟨by omega, le_rfl, ?_⟩
      simp only [Nat.add_sub_cancel, getElem?_snoc_length, Option.some.injEq]
      rcases h with h | h
      · left; first | exact h | exact h.symm
      · right; first | exact h | exact h.symm


theorem step_vec_snd_eq_one {y : Step} (h : y.vec.2 = 1) : y = Step.e2 := by
  cases y <;> simp_all [Step.vec]

theorem exists_openPair (xs : List Step) {q : ℕ} {rest : List ℕ}
    (hr : (MullinTriangulation.ofWalk xs).rst = q :: rest)
    (hq : (MullinTriangulation.ofWalk xs).dcol q = .blue) : ∃ a, OpenPair xs a := by
  obtain ⟨c, d, hm, hc, hd⟩ := ofWalk_rst_inv xs
  have hc1 : 1 ≤ c := by
    by_contra hc0
    have : c = 0 := by omega
    subst this
    rw [hr] at hm
    simp only [List.map_cons, List.replicate_zero, List.nil_append] at hm
    cases d with
    | zero => simp at hm
    | succ d =>
      simp only [List.replicate_succ, List.cons.injEq] at hm
      rw [hq] at hm
      exact absurd hm.1 (by decide)
  set r := Rw xs xs.length with hrdef
  have hrR : (listWalkAt xs xs.length).2 = r := rfl
  rw [hrR] at hc
  -- the running minimum is attained
  obtain ⟨j0, hj0, hj0eq⟩ := Finset.exists_mem_eq_inf' (⟨0, by simp⟩ : (Finset.range (xs.length + 1)).Nonempty)
    (fun j => (listWalkAt xs j).2)
  have hmin : walkMinR xs = (listWalkAt xs j0).2 := hj0eq
  set S := (Finset.range (xs.length + 1)).filter (fun i => Rw xs i ≤ r - 1) with hS
  have hSne : S.Nonempty := ⟨j0, by
    simp only [hS, Finset.mem_filter]
    refine ⟨hj0, ?_⟩
    show (listWalkAt xs j0).2 ≤ r - 1
    omega⟩
  set i := S.max' hSne with hi
  have hiS : i ∈ S := Finset.max'_mem S hSne
  simp only [hS, Finset.mem_filter, Finset.mem_range] at hiS
  have hmax : ∀ k, k ≤ xs.length → i < k → r ≤ Rw xs k := by
    intro k hk hik
    by_contra hlt
    have : k ∈ S := by simp only [hS, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, by omega⟩
    have := Finset.le_max' S k this
    omega
  have hilt : i < xs.length := by
    by_contra hge
    have : i = xs.length := by omega
    have h2 := hiS.2
    rw [this] at h2
    omega
  have h1 := Rw_step_abs xs hilt
  have h2 := hmax (i + 1) (by omega) (by omega)
  have hxi : xs[i]? = some xs[i] := List.getElem?_eq_getElem hilt
  have h3 := Rw_succ xs hxi
  have hvec : xs[i].vec.2 = 1 := by omega
  have he2 := step_vec_snd_eq_one hvec
  refine ⟨i + 1, by omega, by omega, ?_, ?_, ?_⟩
  · simp only [Nat.add_sub_cancel]; rw [hxi, he2]
  · simp only [Nat.add_sub_cancel]; omega
  · intro k hk hk'
    exact hmax k hk' (by omega)


theorem OpenPair.rst_matching {xs : List Step} {a : ℕ} (h : OpenPair xs a) :
    ∃ rest, (MullinTriangulation.ofWalk xs).rst =
        (2 * (MullinTriangulation.ofWalk (xs.take (a - 1))).edges.length) :: rest ∧
      (MullinTriangulation.ofWalk xs).dcol
        (2 * (MullinTriangulation.ofWalk (xs.take (a - 1))).edges.length) = .blue ∧
      ∃ t, (MullinTriangulation.ofWalk xs).triOf
        (dartRev (2 * (MullinTriangulation.ofWalk (xs.take (a - 1))).edges.length)) = some t ∧
        t = ⟨(MullinTriangulation.ofWalk (xs.take (a - 1))).act,
          2 * (MullinTriangulation.ofWalk (xs.take (a - 1))).edges.length + 1,
          2 * ((MullinTriangulation.ofWalk (xs.take (a - 1))).edges.length + 1) + 1, a⟩ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hsucc : Rw xs a = Rw xs (a - 1) + 1 := by
    have := Rw_succ xs h3
    rw [show a - 1 + 1 = a by omega] at this
    rw [this]; simp [Step.vec]
  exact _root_.DirectedUST.Mullin.rst_matching xs a h1 h2 h3 (fun i hi hi' => by
    have := h5 i hi hi'; omega) (by omega)

theorem newDart_n2_iff (xs : List Step) (a : ℕ) :
    newDart (MullinTriangulation.ofWalk xs) .n2 = some (Sum.inr a) ↔ OpenPair xs a := by
  constructor
  · intro h
    obtain ⟨-, q, rest, t', hr, hq, ht', hb, -⟩ := newDart_inr_info xs .n2 h
    obtain ⟨a', ha'⟩ := exists_openPair xs hr hq
    obtain ⟨rest', hr', hq', t'', ht'', hb''⟩ := ha'.rst_matching
    rw [hr] at hr'
    have hqq := (List.cons.inj hr').1
    rw [hqq, ht''] at ht'
    have := Option.some.inj ht'
    subst this
    have : a = a' := by rw [← hb, hb'']
    subst this
    exact ha'
  · intro h
    obtain ⟨rest, hr, hq, t, ht, hb⟩ := h.rst_matching
    simp [newDart, hr, hq, ht, hb]

theorem newDart_inl_iff (xs : List Step) (x : Step) :
    (∃ d, newDart (MullinTriangulation.ofWalk xs) x = some (Sum.inl d)) ↔ (x = .e1 ∨ x = .n1) := by
  constructor
  · rintro ⟨d, h⟩
    cases x with
    | e1 => exact Or.inl rfl
    | e2 => simp [newDart] at h
    | n1 => exact Or.inr rfl
    | n2 =>
      exfalso
      simp only [newDart] at h
      split at h
      · split_ifs at h
        simp [Option.map_eq_some_iff] at h
      · simp at h
  · rintro (rfl | rfl)
    · exact ⟨_, rfl⟩
    · simp only [newDart]
      split
      · split_ifs <;> exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩

/-- The new (kind, time pair) of a step. -/
theorem tpairSet_snoc (xs : List Step) (x : Step) :
    tpairSet (xs ++ [x]) = tpairSet xs ∪
      {q | (x = .e1 ∨ x = .n1) ∧ q = (false, xs.length, xs.length + 1)} ∪
      {q | ∃ a, x = .n2 ∧ OpenPair xs a ∧ q = (true, a, xs.length + 1)} := by
  ext q
  simp only [tpairSet, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rcases (mem_orientation_snoc xs x d).1 hd with h | h
    · left; left
      exact ⟨d, h, by rw [tpair_snoc_stable xs x h]⟩
    · cases d with
      | inl d0 =>
        left; right
        have hx := (newDart_inl_iff xs x).1 ⟨d0, h⟩
        exact ⟨hx, by simp [isBlack, (tpair_newDart xs x h).1 rfl]⟩
      | inr a =>
        right
        obtain ⟨rfl, -⟩ := newDart_inr_info xs x h
        exact ⟨a, rfl, (newDart_n2_iff xs a).1 h, by simp [isBlack, (tpair_newDart xs _ h).2 a rfl |>.1]⟩
  · rintro ((⟨d, hd, rfl⟩ | ⟨hx, rfl⟩) | ⟨a, rfl, ha, rfl⟩)
    · refine ⟨d, (mem_orientation_snoc xs x d).2 (Or.inl hd), ?_⟩
      rw [tpair_snoc_stable xs x hd]
    · obtain ⟨d0, h⟩ := (newDart_inl_iff xs x).2 hx
      exact ⟨Sum.inl d0, (mem_orientation_snoc xs x _).2 (Or.inr h), by
        simp [isBlack, (tpair_newDart xs x h).1 rfl]⟩
    · have h := (newDart_n2_iff xs a).2 ha
      exact ⟨Sum.inr a, (mem_orientation_snoc xs _ _).2 (Or.inr h), by
        simp [isBlack, (tpair_newDart xs _ h).2 a rfl |>.1]⟩

/-- The dictionary data of a walk. -/
def dictSet (xs : List Step) : Set (Bool × ℕ × ℕ) :=
  {q | ∃ j ∈ redTimes xs, q = (false, j - 1, j)} ∪ {q | ∃ p ∈ blackPairs xs, q = (true, p.1, p.2)}

theorem dictSet_snoc (xs : List Step) (x : Step) :
    dictSet (xs ++ [x]) = dictSet xs ∪
      {q | (x = .e1 ∨ x = .n1) ∧ q = (false, xs.length, xs.length + 1)} ∪
      {q | ∃ a, x = .n2 ∧ OpenPair xs a ∧ q = (true, a, xs.length + 1)} := by
  ext q
  simp only [dictSet, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨p, hp, rfl⟩)
    · rcases (redTimes_snoc xs x j).1 hj with h | ⟨rfl, hx⟩
      · left; left; left; exact ⟨j, h, rfl⟩
      · left; right; exact ⟨hx, by simp⟩
    · by_cases hp2 : p.2 ≤ xs.length
      · left; left; right; exact ⟨p, (blackPairs_snoc_old xs x hp2).1 hp, rfl⟩
      · have hlen : p.2 ≤ xs.length + 1 := by
          have := hp.2.2.1; simpa using this
        have : p.2 = xs.length + 1 := by omega
        obtain ⟨rfl, hop⟩ := blackPairs_snoc_new xs x this hp
        right; exact ⟨p.1, rfl, hop, by rw [← this]⟩
  · rintro ((((⟨j, hj, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨hx, rfl⟩) | ⟨a, rfl, ha, rfl⟩))
    · left; exact ⟨j, (redTimes_snoc xs x j).2 (Or.inl hj), rfl⟩
    · right
      have hp2 : p.2 ≤ xs.length := by have := hp.2.2.1; exact this
      exact ⟨p, (blackPairs_snoc_old xs x hp2).2 hp, rfl⟩
    · left; exact ⟨xs.length + 1, (redTimes_snoc xs x _).2 (Or.inr ⟨rfl, hx⟩), by simp⟩
    · right
      exact ⟨(a, xs.length + 1), (blackPairs_snoc_n2 xs a).2 ha, rfl⟩

/-- **The dictionary** (TOPO-design §3.1): the (kind, time pair) set of the oriented darts of `xs`
consists of the red darts `(false, j-1, j)` at the `E`/`W` steps `j` and the black darts
`(true, a, b)` at the matched `N`/`S` pairs. -/
theorem tpairSet_eq (xs : List Step) : tpairSet xs = dictSet xs := by
  induction xs using List.reverseRecOn with
  | nil =>
    ext q
    simp [tpairSet, dictSet, orientation_nil, redTimes, blackPairs]
  | append_singleton xs x ih =>
    rw [tpairSet_snoc, dictSet_snoc, ih]


/-! ### Consequences of the dictionary -/

theorem mem_dictSet_of_orientation {xs : List Step} {x : MDart} (hx : x ∈ orientation xs) :
    (isBlack x, tpair xs x) ∈ dictSet xs := by
  rw [← tpairSet_eq]; exact ⟨x, hx, rfl⟩

theorem tpair_lt {xs : List Step} {x : MDart} (hx : x ∈ orientation xs) :
    (tpair xs x).1 < (tpair xs x).2 ∧ (tpair xs x).2 ≤ xs.length := by
  have h := mem_dictSet_of_orientation hx
  rcases h with ⟨j, ⟨h1, h2, -⟩, hq⟩ | ⟨p, ⟨h1, h2, h3, -⟩, hq⟩
  · have e : tpair xs x = (j - 1, j) := (Prod.mk.inj hq).2
    rw [e]; simp only; omega
  · have e : tpair xs x = (p.1, p.2) := (Prod.mk.inj hq).2
    rw [e]; simp only; omega

theorem tpair_red {xs : List Step} {x : MDart} (hx : x ∈ orientation xs)
    (hr : isBlack x = false) : (tpair xs x).1 + 1 = (tpair xs x).2 := by
  have h := mem_dictSet_of_orientation hx
  rcases h with ⟨j, ⟨h1, h2, -⟩, hq⟩ | ⟨p, hp, hq⟩
  · have e : tpair xs x = (j - 1, j) := (Prod.mk.inj hq).2
    rw [e]; simp only; omega
  · rw [(Prod.mk.inj hq).1] at hr
    exact absurd hr (by simp)

theorem orientation_append_mono (ys zs : List Step) {x : MDart} (hx : x ∈ orientation ys) :
    x ∈ orientation (ys ++ zs) ∧ tpair (ys ++ zs) x = tpair ys x := by
  induction zs using List.reverseRecOn with
  | nil => exact ⟨by simpa using hx, by simp⟩
  | append_singleton zs z ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [← List.append_assoc]
    exact ⟨(mem_orientation_snoc _ z x).2 (Or.inl h1), by rw [tpair_snoc_stable _ z h1, h2]⟩

theorem tpair_take {xs : List Step} {x : MDart} {b : ℕ} (hx : x ∈ orientation (xs.take b)) :
    tpair xs x = tpair (xs.take b) x := by
  have := (orientation_append_mono (xs.take b) (xs.drop b) hx).2
  rwa [List.take_append_drop] at this

theorem orientation_take_mono (xs : List Step) (b : ℕ) {x : MDart}
    (hx : x ∈ orientation (xs.take b)) : x ∈ orientation xs := by
  have := (orientation_append_mono (xs.take b) (xs.drop b) hx).1
  rwa [List.take_append_drop] at this

theorem tpair_prefix_stable (Z : ℕ → Step) {m n : ℕ} (h : m ≤ n) {x : MDart}
    (hx : x ∈ orientation (prefixList Z m)) :
    tpair (prefixList Z n) x = tpair (prefixList Z m) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := (orientation_prefix_stable Z (Nat.le_add_right m k) hx).1
    rw [← Nat.add_assoc, prefixList_succ, tpair_snoc_stable _ _ h1]
    exact ih (Nat.le_add_right _ _)

theorem tpair_second_of_new {xs : List Step} {x : Step} {n : MDart}
    (h : newDart (MullinTriangulation.ofWalk xs) x = some n) :
    (tpair (xs ++ [x]) n).2 = xs.length + 1 := by
  cases n with
  | inl d => rw [(tpair_newDart xs x h).1 rfl]
  | inr a => rw [((tpair_newDart xs x h).2 a rfl).1]

theorem tpair_injOn {xs : List Step} {x y : MDart} (hx : x ∈ orientation xs)
    (hy : y ∈ orientation xs) (h : tpair xs x = tpair xs y ∧ isBlack x = isBlack y) : x = y := by
  induction xs using List.reverseRecOn generalizing x y with
  | nil => rw [orientation_nil] at hx; simp at hx
  | append_singleton xs z ih =>
    have hnew : ∀ {n : MDart}, newDart (MullinTriangulation.ofWalk xs) z = some n →
        n ∉ orientation xs := by
      intro n hn hno
      have h1 := tpair_second_of_new hn
      rw [tpair_snoc_stable xs z hno] at h1
      have := (tpair_lt hno).2
      omega
    rcases (mem_orientation_snoc xs z x).1 hx with hx' | hx'
    · rcases (mem_orientation_snoc xs z y).1 hy with hy' | hy'
      · rw [tpair_snoc_stable xs z hx', tpair_snoc_stable xs z hy'] at h
        exact ih hx' hy' h
      · exfalso
        have h1 := tpair_second_of_new hy'
        have h2 := congrArg Prod.snd h.1
        rw [tpair_snoc_stable xs z hx'] at h2
        have := (tpair_lt hx').2
        omega
    · rcases (mem_orientation_snoc xs z y).1 hy with hy' | hy'
      · exfalso
        have h1 := tpair_second_of_new hx'
        have h2 := congrArg Prod.snd h.1
        rw [tpair_snoc_stable xs z hy'] at h2
        have := (tpair_lt hy').2
        omega
      · rw [hx'] at hy'
        exact Option.some.inj hy'

theorem mem_orientation_take_iff {xs : List Step} {x : MDart} (hx : x ∈ orientation xs) {b : ℕ}
    (hb : b ≤ xs.length) : x ∈ orientation (xs.take b) ↔ (tpair xs x).2 ≤ b := by
  induction xs using List.reverseRecOn generalizing b with
  | nil => rw [orientation_nil] at hx; simp at hx
  | append_singleton ys z ih =>
    by_cases hb' : b = (ys ++ [z]).length
    · subst hb'
      rw [List.take_length]
      exact ⟨fun _ => (tpair_lt hx).2, fun _ => hx⟩
    · have hbys : b ≤ ys.length := by simp at hb hb'; omega
      rw [List.take_append_of_le_length hbys]
      rcases (mem_orientation_snoc ys z x).1 hx with hx' | hx'
      · rw [tpair_snoc_stable ys z hx']
        exact ih hx' hbys
      · have h1 := tpair_second_of_new hx'
        have hno : x ∉ orientation ys := by
          intro hno
          rw [tpair_snoc_stable ys z hno] at h1
          have := (tpair_lt hno).2
          omega
        constructor
        · intro hm
          exact absurd (orientation_take_mono ys b hm) hno
        · intro hle
          omega

end DirectedUST.Mullin
