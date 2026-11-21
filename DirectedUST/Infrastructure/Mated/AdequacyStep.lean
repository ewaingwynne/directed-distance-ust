module

public import DirectedUST.Infrastructure.Mated.AdequacyInv

/-!
# One-step lemmas of the stack/time invariant (packet MT3)

For each of the four operations `pushL`, `pushR`, `popL`, `popR` applied to `ofWalk xs` (with the
invariant `AdqInv xs`): the reverses of the boundary darts and of the new active dart lie in
triangles, and `adqDset` gains exactly the green pair `(n, n+1)` (`n ≥ 1`) and, for a pop, the pair
`(i, n+1)` with `i` the time of the popped dart.
-/

@[expose] public section

namespace DirectedUST.Mated

open DirectedUST DirectedUST.Mullin

theorem pushL_step {xs : List Step} (hI : AdqInv xs) (c : EdgeColor)
    (hs' : WF ((MullinTriangulation.ofWalk xs).pushL (xs.length + 1) c)) :
    (∀ d ∈ ((MullinTriangulation.ofWalk xs).pushL (xs.length + 1) c).lst ++
        ((MullinTriangulation.ofWalk xs).pushL (xs.length + 1) c).rst,
      (((MullinTriangulation.ofWalk xs).pushL (xs.length + 1) c).triOf (dartRev d)).isSome) ∧
    ((((MullinTriangulation.ofWalk xs).pushL (xs.length + 1) c).triOf
      (dartRev ((MullinTriangulation.ofWalk xs).pushL (xs.length + 1) c).act)).map TTri.birth =
        some (xs.length + 1)) ∧
    adqDset ((MullinTriangulation.ofWalk xs).pushL (xs.length + 1) c) =
      adqDset (MullinTriangulation.ofWalk xs) ∪ {q | 1 ≤ xs.length ∧ q = (xs.length, xs.length + 1)} ∧
    ((MullinTriangulation.ofWalk xs).pushL (xs.length + 1) c).dcol
      (2 * (MullinTriangulation.ofWalk xs).edges.length) = c ∧
    adqPtime ((MullinTriangulation.ofWalk xs).pushL (xs.length + 1) c)
      (2 * (MullinTriangulation.ofWalk xs).edges.length) = xs.length + 1 := by
  have hs := ofWalk_wf xs
  have hlen := tris_length_ofWalk xs
  have hrev := hI.rev
  have hact := hI.act
  have hdom := stk_dom hI
  generalize MullinTriangulation.ofWalk xs = s at *
  set n := xs.length with hn
  have ho := pushL_appendOnly s (n + 1) c
  set E := s.edges.length with hE
  have hE1 := hs.edges_pos
  have hact_lt := hs.act_lt
  have hnew : ∀ d ∈ (⟨s.act, 2 * (E + 1) + 1, 2 * E + 1, n + 1⟩ : TTri).darts,
      2 * E ≤ d → d = 2 * E + 3 ∨ d = 2 * E + 1 := by
    intro d hd hge; simp [TTri.darts] at hd; omega
  have T1 : (s.pushL (n + 1) c).triOf (2 * E + 1) = some ⟨s.act, 2 * (E + 1) + 1, 2 * E + 1, n + 1⟩ :=
    adqTriOf_new hs ho.tris (by simp [TTri.darts]) (by omega)
  have T3 : (s.pushL (n + 1) c).triOf (2 * E + 3) = some ⟨s.act, 2 * (E + 1) + 1, 2 * E + 1, n + 1⟩ :=
    adqTriOf_new hs ho.tris (by simp [TTri.darts]; omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    simp only [MullinTriangulation.pushL, List.mem_append, List.mem_cons] at hd
    rcases hd with (rfl | hd) | hd
    · rw [dartRev_even]; rw [show 2 * E + 1 = 2 * s.edges.length + 1 from rfl, T1]; rfl
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hrev d (List.mem_append_left _ hd))
      rw [triOf_append_some ho.tris ht]; rfl
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hrev d (List.mem_append_right _ hd))
      rw [triOf_append_some ho.tris ht]; rfl
  · have : (s.pushL (n + 1) c).act = 2 * (E + 1) := rfl
    rw [this, dartRev_even, show 2 * (E + 1) + 1 = 2 * E + 3 by ring, T3]; rfl
  · rw [adqDset_step hs hs' ho ?_ ?_]
    · congr 1
      ext q
      simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨d, hd, hlt, t, ht, rfl⟩
        rcases hd with rfl | rfl | rfl
        · exact (act_pairs hact).1 ⟨t, ht, rfl⟩
        · omega
        · omega
      · intro hq
        obtain ⟨t, ht, hq'⟩ := (act_pairs (p := q) hact).2 hq
        exact ⟨s.act, Or.inl rfl, hact_lt, t, ht, hq'⟩
    · intro d hd hd'
      have h1 := dartRev_div d
      have h2 := adqDartRev_ne d
      simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false] at hd hd'
      omega
    · intro t ht
      have := births_lt hs ht
      simp only [hlen] at this
      exact this
  · exact (new_dart0 s _ _ [_] ho.edges).1
  · simp only [adqPtime, dartRev_even, T1]; rfl


theorem pushR_step {xs : List Step} (hI : AdqInv xs) (c : EdgeColor)
    (hs' : WF ((MullinTriangulation.ofWalk xs).pushR (xs.length + 1) c)) :
    (∀ d ∈ ((MullinTriangulation.ofWalk xs).pushR (xs.length + 1) c).lst ++
        ((MullinTriangulation.ofWalk xs).pushR (xs.length + 1) c).rst,
      (((MullinTriangulation.ofWalk xs).pushR (xs.length + 1) c).triOf (dartRev d)).isSome) ∧
    ((((MullinTriangulation.ofWalk xs).pushR (xs.length + 1) c).triOf
      (dartRev ((MullinTriangulation.ofWalk xs).pushR (xs.length + 1) c).act)).map TTri.birth =
        some (xs.length + 1)) ∧
    adqDset ((MullinTriangulation.ofWalk xs).pushR (xs.length + 1) c) =
      adqDset (MullinTriangulation.ofWalk xs) ∪ {q | 1 ≤ xs.length ∧ q = (xs.length, xs.length + 1)} ∧
    ((MullinTriangulation.ofWalk xs).pushR (xs.length + 1) c).dcol
      (2 * (MullinTriangulation.ofWalk xs).edges.length) = c ∧
    adqPtime ((MullinTriangulation.ofWalk xs).pushR (xs.length + 1) c)
      (2 * (MullinTriangulation.ofWalk xs).edges.length) = xs.length + 1 := by
  have hs := ofWalk_wf xs
  have hlen := tris_length_ofWalk xs
  have hrev := hI.rev
  have hact := hI.act
  have hdom := stk_dom hI
  generalize MullinTriangulation.ofWalk xs = s at *
  set n := xs.length with hn
  have ho := pushR_appendOnly s (n + 1) c
  set E := s.edges.length with hE
  have hE1 := hs.edges_pos
  have hact_lt := hs.act_lt
  have hnew : ∀ d ∈ (⟨s.act, 2 * E + 1, 2 * (E + 1) + 1, n + 1⟩ : TTri).darts,
      2 * E ≤ d → d = 2 * E + 3 ∨ d = 2 * E + 1 := by
    intro d hd hge; simp [TTri.darts] at hd; omega
  have T1 : (s.pushR (n + 1) c).triOf (2 * E + 1) = some ⟨s.act, 2 * E + 1, 2 * (E + 1) + 1, n + 1⟩ :=
    adqTriOf_new hs ho.tris (by simp [TTri.darts]) (by omega)
  have T3 : (s.pushR (n + 1) c).triOf (2 * E + 3) = some ⟨s.act, 2 * E + 1, 2 * (E + 1) + 1, n + 1⟩ :=
    adqTriOf_new hs ho.tris (by simp [TTri.darts]; omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    simp only [MullinTriangulation.pushR, List.mem_append, List.mem_cons] at hd
    rcases hd with hd | rfl | hd
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hrev d (List.mem_append_left _ hd))
      rw [triOf_append_some ho.tris ht]; rfl
    · rw [dartRev_even]; rw [show 2 * E + 1 = 2 * s.edges.length + 1 from rfl, T1]; rfl
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hrev d (List.mem_append_right _ hd))
      rw [triOf_append_some ho.tris ht]; rfl
  · have : (s.pushR (n + 1) c).act = 2 * (E + 1) := rfl
    rw [this, dartRev_even, show 2 * (E + 1) + 1 = 2 * E + 3 by ring, T3]; rfl
  · rw [adqDset_step hs hs' ho ?_ ?_]
    · congr 1
      ext q
      simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨d, hd, hlt, t, ht, rfl⟩
        rcases hd with rfl | rfl | rfl
        · exact (act_pairs hact).1 ⟨t, ht, rfl⟩
        · omega
        · omega
      · intro hq
        obtain ⟨t, ht, hq'⟩ := (act_pairs (p := q) hact).2 hq
        exact ⟨s.act, Or.inl rfl, hact_lt, t, ht, hq'⟩
    · intro d hd hd'
      have h1 := dartRev_div d
      have h2 := adqDartRev_ne d
      simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false] at hd hd'
      omega
    · intro t ht
      have := births_lt hs ht
      simp only [hlen] at this
      exact this
  · exact (new_dart0 s _ _ [_] ho.edges).1
  · simp only [adqPtime, dartRev_even, T1]; rfl

theorem popL_step {xs : List Step} (hI : AdqInv xs) {p : ℕ} {rest : List ℕ}
    (hl : (MullinTriangulation.ofWalk xs).lst = p :: rest)
    (hs' : WF ((MullinTriangulation.ofWalk xs).popL (xs.length + 1) p rest)) :
    (∀ d ∈ ((MullinTriangulation.ofWalk xs).popL (xs.length + 1) p rest).lst ++
        ((MullinTriangulation.ofWalk xs).popL (xs.length + 1) p rest).rst,
      (((MullinTriangulation.ofWalk xs).popL (xs.length + 1) p rest).triOf (dartRev d)).isSome) ∧
    ((((MullinTriangulation.ofWalk xs).popL (xs.length + 1) p rest).triOf
      (dartRev ((MullinTriangulation.ofWalk xs).popL (xs.length + 1) p rest).act)).map TTri.birth =
        some (xs.length + 1)) ∧
    adqDset ((MullinTriangulation.ofWalk xs).popL (xs.length + 1) p rest) =
      adqDset (MullinTriangulation.ofWalk xs) ∪ {q | (1 ≤ xs.length ∧ q = (xs.length, xs.length + 1)) ∨
        q = (adqPtime (MullinTriangulation.ofWalk xs) p, xs.length + 1)} := by
  have hs := ofWalk_wf xs
  have hlen := tris_length_ofWalk xs
  have hrev := hI.rev
  have hact := hI.act
  generalize MullinTriangulation.ofWalk xs = s at *
  set n := xs.length with hn
  have ho := popL_appendOnly s (n + 1) p rest
  set E := s.edges.length with hE
  have hE1 := hs.edges_pos
  have hact_lt := hs.act_lt
  have hp_mem : p ∈ s.lst := by rw [hl]; simp
  have hp_lt := hs.lst_lt p hp_mem
  have hrp := hrev p (List.mem_append_left _ hp_mem)
  have hnone : s.triOf s.act = none :=
    triOf_none_of_bdry hs (by rw [mem_bdry_iff]; tauto)
  have hpa : dartRev p ≠ s.act := by
    intro h; rw [h, hnone] at hrp; simp at hrp
  have hap : dartRev s.act ≠ p := by
    intro h; apply hpa; rw [← h, dartRev_dartRev]
  have T1 : (s.popL (n + 1) p rest).triOf (2 * E + 1) = some ⟨p, s.act, 2 * E + 1, n + 1⟩ :=
    adqTriOf_new hs ho.tris (by simp [TTri.darts]) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    simp only [MullinTriangulation.popL, List.mem_append] at hd
    have hd' : d ∈ s.lst ++ s.rst := by
      rcases hd with hd | hd
      · exact List.mem_append_left _ (by rw [hl]; exact List.mem_cons_of_mem _ hd)
      · exact List.mem_append_right _ hd
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hrev d hd')
    rw [triOf_append_some ho.tris ht]; rfl
  · have : (s.popL (n + 1) p rest).act = 2 * E := rfl
    rw [this, dartRev_even, T1]; rfl
  · rw [adqDset_step hs hs' ho ?_ ?_]
    · congr 1
      ext q
      simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨d, hd, hlt, t, ht, rfl⟩
        rcases hd with rfl | rfl | rfl
        · right
          simp [adqPtime, ht]
        · left; exact (act_pairs hact).1 ⟨t, ht, rfl⟩
        · omega
      · rintro (hq | rfl)
        · obtain ⟨t, ht, hq'⟩ := (act_pairs (p := q) hact).2 hq
          exact ⟨s.act, Or.inr (Or.inl rfl), hact_lt, t, ht, hq'⟩
        · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hrp
          exact ⟨p, Or.inl rfl, hp_lt, t, ht, by simp [adqPtime, ht]⟩
    · intro d hd hd'
      have h1 := dartRev_div d
      have h2 := adqDartRev_ne d
      simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false] at hd hd'
      rcases hd with rfl | rfl | rfl <;> omega
    · intro t ht
      have := births_lt hs ht
      simp only [hlen] at this
      exact this

theorem popR_step {xs : List Step} (hI : AdqInv xs) {q : ℕ} {rest : List ℕ}
    (hr : (MullinTriangulation.ofWalk xs).rst = q :: rest)
    (hs' : WF ((MullinTriangulation.ofWalk xs).popR (xs.length + 1) q rest)) :
    (∀ d ∈ ((MullinTriangulation.ofWalk xs).popR (xs.length + 1) q rest).lst ++
        ((MullinTriangulation.ofWalk xs).popR (xs.length + 1) q rest).rst,
      (((MullinTriangulation.ofWalk xs).popR (xs.length + 1) q rest).triOf (dartRev d)).isSome) ∧
    ((((MullinTriangulation.ofWalk xs).popR (xs.length + 1) q rest).triOf
      (dartRev ((MullinTriangulation.ofWalk xs).popR (xs.length + 1) q rest).act)).map TTri.birth =
        some (xs.length + 1)) ∧
    adqDset ((MullinTriangulation.ofWalk xs).popR (xs.length + 1) q rest) =
      adqDset (MullinTriangulation.ofWalk xs) ∪ {r | (1 ≤ xs.length ∧ r = (xs.length, xs.length + 1)) ∨
        r = (adqPtime (MullinTriangulation.ofWalk xs) q, xs.length + 1)} := by
  have hs := ofWalk_wf xs
  have hlen := tris_length_ofWalk xs
  have hrev := hI.rev
  have hact := hI.act
  generalize MullinTriangulation.ofWalk xs = s at *
  set n := xs.length with hn
  have ho := popR_appendOnly s (n + 1) q rest
  set E := s.edges.length with hE
  have hE1 := hs.edges_pos
  have hact_lt := hs.act_lt
  have hq_mem : q ∈ s.rst := by rw [hr]; simp
  have hq_lt := hs.rst_lt q hq_mem
  have hrq := hrev q (List.mem_append_right _ hq_mem)
  have hnone : s.triOf s.act = none :=
    triOf_none_of_bdry hs (by rw [mem_bdry_iff]; tauto)
  have hqa : dartRev q ≠ s.act := by
    intro h; rw [h, hnone] at hrq; simp at hrq
  have haq : dartRev s.act ≠ q := by
    intro h; apply hqa; rw [← h, dartRev_dartRev]
  have T1 : (s.popR (n + 1) q rest).triOf (2 * E + 1) = some ⟨s.act, q, 2 * E + 1, n + 1⟩ :=
    adqTriOf_new hs ho.tris (by simp [TTri.darts]) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    simp only [MullinTriangulation.popR, List.mem_append] at hd
    have hd' : d ∈ s.lst ++ s.rst := by
      rcases hd with hd | hd
      · exact List.mem_append_left _ hd
      · exact List.mem_append_right _ (by rw [hr]; exact List.mem_cons_of_mem _ hd)
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hrev d hd')
    rw [triOf_append_some ho.tris ht]; rfl
  · have : (s.popR (n + 1) q rest).act = 2 * E := rfl
    rw [this, dartRev_even, T1]; rfl
  · rw [adqDset_step hs hs' ho ?_ ?_]
    · congr 1
      ext r
      simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨d, hd, hlt, t, ht, rfl⟩
        rcases hd with rfl | rfl | rfl
        · left; exact (act_pairs hact).1 ⟨t, ht, rfl⟩
        · right
          simp [adqPtime, ht]
        · omega
      · rintro (hr' | rfl)
        · obtain ⟨t, ht, hq'⟩ := (act_pairs (p := r) hact).2 hr'
          exact ⟨s.act, Or.inl rfl, hact_lt, t, ht, hq'⟩
        · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hrq
          exact ⟨q, Or.inr (Or.inl rfl), hq_lt, t, ht, by simp [adqPtime, ht]⟩
    · intro d hd hd'
      have h1 := dartRev_div d
      have h2 := adqDartRev_ne d
      simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false] at hd hd'
      rcases hd with rfl | rfl | rfl <;> omega
    · intro t ht
      have := births_lt hs ht
      simp only [hlen] at this
      exact this

end DirectedUST.Mated
