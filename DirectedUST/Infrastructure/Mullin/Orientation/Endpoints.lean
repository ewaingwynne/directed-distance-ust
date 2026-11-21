module

public import DirectedUST.Infrastructure.Mullin.Orientation.TimePairs

/-!
# Endpoints of the new darts of a step (packet TP4)

`newDart_inl_endpoints`: the new red/yellow dart of a step goes from `u_{j-1}` to `u_j`.
`newDart_inr_endpoints`: the black dart paired at the `n2` step with the open `e2` step `a`
goes from `u_{a-1}` to `u_j` (`u` does not move at `e2` and `n2` steps: `step_e2_u`, `step_n2_u`).
These are the arrows of the right chain of Theorem 1.7 (3).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

theorem pushR_u (s : MullinTriangulation) (j : ℕ) (c : EdgeColor) : (s.pushR j c).u = s.u := by
  have ho := pushR_appendOnly s j c
  obtain ⟨-, d1⟩ := new_dart1 s (s.pushR j c) _ _ [] ho.edges
  have : (s.pushR j c).act = 2 * s.edges.length + 2 := by
    simp [MullinTriangulation.pushR]; ring
  unfold MullinTriangulation.u
  rw [this, d1.1]

theorem popR_u (s : MullinTriangulation) (j q : ℕ) (rest : List ℕ) :
    (s.popR j q rest).u = s.u := by
  have ho := popR_appendOnly s j q rest
  obtain ⟨-, d0⟩ := new_dart0 s (s.popR j q rest) _ _ ho.edges
  have : (s.popR j q rest).act = 2 * s.edges.length := rfl
  unfold MullinTriangulation.u
  rw [this, d0.1]

theorem step_e2_u (s : MullinTriangulation) (j : ℕ) : (s.step j .e2).u = s.u := pushR_u s j .blue

theorem step_n2_u (s : MullinTriangulation) (j : ℕ) : (s.step j .n2).u = s.u := by
  simp only [MullinTriangulation.step]
  split
  · split_ifs
    · exact popR_u s j _ _
    · exact pushR_u s j .purple
  · exact pushR_u s j .purple

theorem ofWalk_snoc_e2_u (xs : List Step) :
    (MullinTriangulation.ofWalk (xs ++ [.e2])).u = (MullinTriangulation.ofWalk xs).u := by
  rw [ofWalk_append_singleton]; exact step_e2_u _ _

theorem ofWalk_snoc_n2_u (xs : List Step) :
    (MullinTriangulation.ofWalk (xs ++ [.n2])).u = (MullinTriangulation.ofWalk xs).u := by
  rw [ofWalk_append_singleton]; exact step_n2_u _ _


theorem pushL_endpoints (s : MullinTriangulation) (j : ℕ) (c : EdgeColor) :
    (s.pushL j c).tailM (Sum.inl (2 * s.edges.length)) = s.u ∧
    (s.pushL j c).headM (Sum.inl (2 * s.edges.length)) = (s.pushL j c).u := by
  have ho := pushL_appendOnly s j c
  obtain ⟨-, d0, -, -, d0', -⟩ := new_dart0 s (s.pushL j c) _ _ ho.edges
  obtain ⟨-, d1, -⟩ := new_dart1 s (s.pushL j c) _ _ [] ho.edges
  have hact : (s.pushL j c).act = 2 * s.edges.length + 2 := by
    simp [MullinTriangulation.pushL]; ring
  refine ⟨d0, ?_⟩
  unfold MullinTriangulation.headM MullinTriangulation.tailM MullinTriangulation.u
  show (s.pushL j c).dtail (dartRev (2 * s.edges.length)) = _
  rw [hact, dartRev_even, d0', d1]

theorem popL_endpoints {s : MullinTriangulation} (hs : WF s) (j : ℕ) {p : ℕ} {rest : List ℕ}
    (hl : s.lst = p :: rest) :
    (s.popL j p rest).tailM (Sum.inl (dartRev p)) = s.u ∧
    (s.popL j p rest).headM (Sum.inl (dartRev p)) = (s.popL j p rest).u := by
  have ho := popL_appendOnly s j p rest
  obtain ⟨-, d0, -⟩ := new_dart0 s (s.popL j p rest) _ _ ho.edges
  have hpl : p < 2 * s.edges.length := hs.lst_lt p (by rw [hl]; simp)
  have hact : (s.popL j p rest).act = 2 * s.edges.length := rfl
  have hch := hs.lchain
  rw [hl] at hch
  have hdh : s.dhead p = s.dtail s.act := by
    have := List.isChain_cons_cons.1 hch
    exact this.1
  refine ⟨?_, ?_⟩
  · unfold MullinTriangulation.tailM MullinTriangulation.u
    show (s.popL j p rest).dtail (dartRev p) = _
    rw [ho.dtail_old (dartRev_lt hpl)]
    exact hdh
  · unfold MullinTriangulation.headM MullinTriangulation.tailM MullinTriangulation.u
    show (s.popL j p rest).dtail (dartRev (dartRev p)) = _
    rw [hact, dartRev_dartRev, ho.dtail_old hpl, d0]

theorem newDart_inl_endpoints (xs : List Step) (x : Step) {d : ℕ}
    (h : newDart (MullinTriangulation.ofWalk xs) x = some (Sum.inl d)) :
    (MullinTriangulation.ofWalk (xs ++ [x])).tailM (Sum.inl d) = (MullinTriangulation.ofWalk xs).u ∧
    (MullinTriangulation.ofWalk (xs ++ [x])).headM (Sum.inl d) =
      (MullinTriangulation.ofWalk (xs ++ [x])).u := by
  have hs := ofWalk_wf xs
  rw [ofWalk_append_singleton]
  set s := MullinTriangulation.ofWalk xs with hsdef
  rcases step_cases s (xs.length + 1) x with ⟨rfl, hst⟩ | ⟨rfl, hst⟩ | ⟨rfl, p, rest, hl, hp, hst⟩ |
    ⟨rfl, hn, hst⟩ | ⟨rfl, q, rest, hr, hq, hst⟩ | ⟨rfl, hn, hst⟩
  · rw [hst]
    simp only [newDart, Option.some.injEq, Sum.inl.injEq] at h
    subst h
    exact pushL_endpoints s _ _
  · simp [newDart] at h
  · rw [hst]
    simp only [newDart, hl, hp, if_true, Option.some.injEq, Sum.inl.injEq] at h
    subst h
    exact popL_endpoints hs _ hl
  · rw [hst]
    have hd : d = 2 * s.edges.length := by
      cases hl' : s.lst with
      | nil => simp [newDart, hl'] at h; exact h.symm
      | cons p rest =>
        have : s.dcol p ≠ .red := hn p (by simp [hl'])
        simp [newDart, hl', this] at h; exact h.symm
    subst hd
    exact pushL_endpoints s _ _
  · simp [newDart, hr, hq] at h
  · cases hr : s.rst with
    | nil => simp [newDart, hr] at h
    | cons q rest =>
      have : s.dcol q ≠ .blue := hn q (by simp [hr])
      simp [newDart, hr, this] at h


theorem ofWalk_ext_vred (pre zs : List Step) :
    ∃ V, (MullinTriangulation.ofWalk (pre ++ zs)).vred = (MullinTriangulation.ofWalk pre).vred ++ V := by
  induction zs using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton zs x ih =>
    obtain ⟨V, hV⟩ := ih
    obtain ⟨W, hW⟩ := step_vred_prefix (MullinTriangulation.ofWalk (pre ++ zs)) ((pre ++ zs).length + 1) x
    rw [← List.append_assoc, ofWalk_append_singleton]
    exact ⟨V ++ W, by rw [← hW, hV, List.append_assoc]⟩

theorem newDart_inr_endpoints (xs : List Step) (a : ℕ) (hop : OpenPair xs a) :
    (MullinTriangulation.ofWalk (xs ++ [.n2])).tailM (Sum.inr a) =
      (MullinTriangulation.ofWalk (xs.take (a - 1))).u ∧
    (MullinTriangulation.ofWalk (xs ++ [.n2])).headM (Sum.inr a) =
      (MullinTriangulation.ofWalk (xs ++ [.n2])).u := by
  have hxs : xs ≠ [] := by
    rintro rfl; have := hop.2.1; have := hop.1; simp at *; omega
  obtain ⟨hs, hE, hj⟩ := ofWalk_step_hyps hxs
  have hnd := (newDart_n2_iff xs a).2 hop
  obtain ⟨-, q, rest, t', hr, hq, ht', hb, hlt, hal, -⟩ := newDart_inr_info xs .n2 hnd
  obtain ⟨-, -, -, hsome, -⟩ := popR_toData hs hE hj hr hq
  obtain ⟨hmemb, -⟩ := hsome t' ht'
  rw [hb] at hmemb
  have hmem : (Sum.inr a : MDart) ∈ (MullinTriangulation.ofWalk xs).mdarts := hmemb
  set s := MullinTriangulation.ofWalk xs with hsdef
  have hstep : MullinTriangulation.ofWalk (xs ++ [.n2]) = s.popR (xs.length + 1) q rest := by
    rw [ofWalk_append_singleton]
    have : s.step (xs.length + 1) .n2 = s.popR (xs.length + 1) q rest := by
      simp [MullinTriangulation.step, hr, hq]
    rw [this]
  have ho := popR_appendOnly s (xs.length + 1) q rest
  refine ⟨?_, ?_⟩
  · -- tail: the triangle born at step `a`
    rw [hstep, ho.tailM_old hs hmem]
    obtain ⟨rest', hr', hq', t, ht, hbt⟩ := hop.rst_matching
    have hqq : q = 2 * (MullinTriangulation.ofWalk (xs.take (a - 1))).edges.length := by
      rw [hr] at hr'; exact (List.cons.inj hr').1
    rw [hqq] at ht'
    have htt : t' = t := by rw [ht'] at ht; exact Option.some.inj ht
    rw [htt] at hb
    have htm := triOf_mem ht
    have hsa : s.tri a = t := by
      have := (hs.tri_birth_mem htm.1).2.2
      rwa [show t.birth = a by rw [hbt]] at this
    unfold MullinTriangulation.tailM
    show s.redV (s.tri a) = _
    rw [hsa, hbt]
    set pre0 := xs.take (a - 1) with hpre0
    have hpre0len : pre0.length = a - 1 := by
      have := hop.2.1; simp only [hpre0, List.length_take]; omega
    have hs0 := ofWalk_wf pre0
    have hxs0 : pre0 ++ xs.drop (a - 1) = xs := List.take_append_drop _ _
    obtain ⟨E, Ts, hE1, hE2⟩ := ofWalk_ext pre0 (xs.drop (a - 1))
    obtain ⟨V, hV⟩ := ofWalk_ext_vred pre0 (xs.drop (a - 1))
    rw [hxs0] at hE1 hE2 hV
    have hact : (MullinTriangulation.ofWalk pre0).act < 2 * (MullinTriangulation.ofWalk pre0).edges.length :=
      hs0.act_lt
    have hd : s.dtail (MullinTriangulation.ofWalk pre0).act = (MullinTriangulation.ofWalk pre0).u := by
      exact dtail_ext hE1 hact
    have hv : s.vred[s.dtail (MullinTriangulation.ofWalk pre0).act]! = true := by
      rw [hd]
      have hlt0 : (MullinTriangulation.ofWalk pre0).u < (MullinTriangulation.ofWalk pre0).vred.length :=
        hs0.dtail_lt hact
      rw [vred_ext hV hlt0]
      exact hs0.act_tail_red
    rw [redV_of_first (T := s) (tr := ⟨(MullinTriangulation.ofWalk pre0).act,
      2 * (MullinTriangulation.ofWalk pre0).edges.length + 1,
      2 * ((MullinTriangulation.ofWalk pre0).edges.length + 1) + 1, a⟩) hv]
    exact hd
  · -- head: the new triangle born at step `|xs| + 1`
    have hal' : (MullinTriangulation.ofWalk (xs ++ [.n2])).alp (Sum.inr a) = Sum.inr (xs.length + 1) := hal
    unfold MullinTriangulation.headM
    rw [hal']
    unfold MullinTriangulation.tailM
    rw [hstep, popR_u]
    have htri : (s.popR (xs.length + 1) q rest).tri (xs.length + 1) =
        ⟨s.act, q, 2 * s.edges.length + 1, xs.length + 1⟩ := by
      unfold MullinTriangulation.tri
      have : (s.popR (xs.length + 1) q rest).tris = s.tris ++ [⟨s.act, q, 2 * s.edges.length + 1, xs.length + 1⟩] := rfl
      rw [this, Nat.add_sub_cancel]
      have hl : s.tris.length = xs.length := tris_length_ofWalk xs
      rw [← hl]
      simp
    show (s.popR (xs.length + 1) q rest).redV ((s.popR (xs.length + 1) q rest).tri (xs.length + 1)) = _
    rw [htri]
    have hv : (s.popR (xs.length + 1) q rest).vred[(s.popR (xs.length + 1) q rest).dtail s.act]! = true := by
      rw [ho.dtail_old hs.act_lt]
      show s.vred[s.dtail s.act]! = true
      exact hs.act_tail_red
    rw [redV_of_first (tr := (⟨s.act, q, 2 * s.edges.length + 1, xs.length + 1⟩ : TTri))
      (by simpa using hv)]
    simp only
    rw [ho.dtail_old hs.act_lt]
    rfl


theorem uAt_snoc_le (xs : List Step) (z : Step) {j : ℕ} (hj : j ≤ xs.length) :
    uAt (xs ++ [z]) j = uAt xs j := by
  unfold uAt; rw [List.take_append_of_le_length hj]

theorem uAt_length (xs : List Step) : uAt xs xs.length = (MullinTriangulation.ofWalk xs).u := by
  unfold uAt; rw [List.take_length]

/-- the tail of an oriented dart is `u_a`, `a` the first time of its time pair -/
theorem tpair_tail_head {xs : List Step} {x : MDart} (hx : x ∈ orientation xs) :
    (MullinTriangulation.ofWalk xs).tailM x = uAt xs (tpair xs x).1 ∧
    (MullinTriangulation.ofWalk xs).headM x = uAt xs (tpair xs x).2 := by
  induction xs using List.reverseRecOn generalizing x with
  | nil => rw [orientation_nil] at hx; simp at hx
  | append_singleton xs z ih =>
    rcases (mem_orientation_snoc xs z x).1 hx with h | h
    · obtain ⟨-, h2, h3⟩ := orientation_snoc_stable xs z h
      obtain ⟨i1, i2⟩ := ih h
      have hlt := tpair_lt h
      rw [h2, h3, tpair_snoc_stable xs z h, i1, i2, uAt_snoc_le _ _ (by omega),
        uAt_snoc_le _ _ hlt.2]
      exact ⟨rfl, rfl⟩
    · cases x with
      | inl d =>
        obtain ⟨e1, e2⟩ := newDart_inl_endpoints xs z h
        have hp := (tpair_newDart xs z h).1 rfl
        rw [hp]
        refine ⟨?_, ?_⟩
        · rw [e1]; unfold uAt; rw [List.take_left]
        · rw [e2]; unfold uAt
          rw [List.take_of_length_le (by simp)]
      | inr a =>
        obtain ⟨rfl, -⟩ := newDart_inr_info xs z h
        have hop := (newDart_n2_iff xs a).1 h
        obtain ⟨e1, e2⟩ := newDart_inr_endpoints xs a hop
        have hp := ((tpair_newDart xs _ h).2 a rfl).1
        rw [hp]
        refine ⟨?_, ?_⟩
        · rw [e1]
          unfold uAt
          rw [List.take_append_of_le_length hop.2.1]
          have hxa := hop.2.2.1
          have : xs.take a = xs.take (a - 1) ++ [Step.e2] := by
            have h' : a = (a - 1) + 1 := by have := hop.1; omega
            conv_lhs => rw [h']
            rw [List.take_succ, hxa]; rfl
          rw [this, ofWalk_snoc_e2_u]
        · rw [e2]; unfold uAt
          rw [List.take_of_length_le (by simp)]

theorem tpair_tail {xs : List Step} {x : MDart} (hx : x ∈ orientation xs) :
    (MullinTriangulation.ofWalk xs).tailM x = uAt xs (tpair xs x).1 :=
  (tpair_tail_head hx).1

theorem tpair_head {xs : List Step} {x : MDart} (hx : x ∈ orientation xs) :
    (MullinTriangulation.ofWalk xs).headM x = uAt xs (tpair xs x).2 :=
  (tpair_tail_head hx).2

end DirectedUST.Mullin
