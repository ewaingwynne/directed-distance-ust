module

public import DirectedUST.Infrastructure.Mated.Adequacy
public import DirectedUST.Frozen.MullinMap.MullinVertex_u
public import DirectedUST.Internal.Prop71.Tail

/-!
# The vertices `u_t` along the Mullin procedure (packet P71b)

`uV w` is the red endpoint `u` of the active edge of `ofWalk w`; `uIdx xs t = uV (xs.take t)` is
`u_t`.  `step_summary` describes `uV` and the first coordinate `L` after one more step: `u` is a
fresh vertex (an `e1` step, or an `n1` step on an empty red stack), or it returns to the vertex at
the time of the matching unmatched `e1` step (an `n1` pop), or it does not move (`e2`, `n2`).
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mated

/-- The red endpoint `u` of the active edge of `ofWalk w`. -/
def uV (w : List Step) : ℕ := (MullinTriangulation.ofWalk w).u

/-- `u_t`, `0 ≤ t ≤ |xs|`, as a natural number: the vertex `u` after the first `t` steps. -/
def uIdx (xs : List Step) (t : ℕ) : ℕ := uV (xs.take t)

theorem uV_eq (w : List Step) :
    uV w = (MullinTriangulation.ofWalk w).dtail (MullinTriangulation.ofWalk w).act := rfl

theorem uV_lt (w : List Step) : uV w < (MullinTriangulation.ofWalk w).vred.length := by
  have hs := ofWalk_wf w
  exact hs.dtail_lt hs.act_lt

theorem uV_red (w : List Step) : (MullinTriangulation.ofWalk w).vred[uV w]? = some true := by
  have hs := ofWalk_wf w
  have h1 : (MullinTriangulation.ofWalk w).vred[uV w]! = true := hs.act_tail_red
  have h2 := uV_lt w
  simpa [List.getElem?_eq_getElem h2, List.getElem!_eq_getElem?_getD] using h1

/-! ### Extensions of the triangulation -/

/-- `s'` extends `s` by appending vertices, edges and triangles. -/
def Pref (s s' : MullinTriangulation) : Prop :=
  (∃ ve, s'.vred = s.vred ++ ve) ∧ (∃ ee, s'.edges = s.edges ++ ee) ∧ (∃ te, s'.tris = s.tris ++ te)

theorem Pref.trans {s s' s'' : MullinTriangulation} (h : Pref s s') (h' : Pref s' s'') :
    Pref s s'' := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ := h'
  exact ⟨⟨a ++ a', by rw [ha', ha, List.append_assoc]⟩, ⟨b ++ b', by rw [hb', hb, List.append_assoc]⟩,
    ⟨c ++ c', by rw [hc', hc, List.append_assoc]⟩⟩

theorem Pref.refl (s : MullinTriangulation) : Pref s s := ⟨⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem step_pref (s : MullinTriangulation) (j : ℕ) (x : Step) : Pref s (s.step j x) := by
  rcases step_cases s j x with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, p, rest, -, -, h⟩ | ⟨-, -, h⟩ |
    ⟨-, q, rest, -, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
  · have := pushL_appendOnly s j .red
    exact ⟨this.vred, ⟨_, this.edges⟩, ⟨_, this.tris⟩⟩
  · have := pushR_appendOnly s j .blue
    exact ⟨this.vred, ⟨_, this.edges⟩, ⟨_, this.tris⟩⟩
  · have := popL_appendOnly s j p rest
    exact ⟨this.vred, ⟨_, this.edges⟩, ⟨_, this.tris⟩⟩
  · have := pushL_appendOnly s j .yellow
    exact ⟨this.vred, ⟨_, this.edges⟩, ⟨_, this.tris⟩⟩
  · have := popR_appendOnly s j q rest
    exact ⟨this.vred, ⟨_, this.edges⟩, ⟨_, this.tris⟩⟩
  · have := pushR_appendOnly s j .purple
    exact ⟨this.vred, ⟨_, this.edges⟩, ⟨_, this.tris⟩⟩

theorem ofWalk_pref (w y : List Step) :
    Pref (MullinTriangulation.ofWalk w) (MullinTriangulation.ofWalk (w ++ y)) := by
  induction y using List.reverseRecOn with
  | nil => simpa using Pref.refl _
  | append_singleton y x ih =>
    rw [← List.append_assoc, ofWalk_append_singleton]
    exact ih.trans (step_pref _ _ _)

theorem ofWalk_pref_take (xs : List Step) (a : ℕ) :
    Pref (MullinTriangulation.ofWalk (xs.take a)) (MullinTriangulation.ofWalk xs) := by
  have := ofWalk_pref (xs.take a) (xs.drop a)
  rwa [List.take_append_drop] at this

theorem uV_take_lt (xs : List Step) (a : ℕ) :
    uV (xs.take a) < (MullinTriangulation.ofWalk xs).vred.length := by
  obtain ⟨⟨ve, hve⟩, -, -⟩ := ofWalk_pref_take xs a
  have := uV_lt (xs.take a)
  rw [hve]; simp; omega

theorem uIdx_red (xs : List Step) (t : ℕ) :
    (MullinTriangulation.ofWalk xs).vred[uIdx xs t]? = some true := by
  obtain ⟨⟨ve, hve⟩, -, -⟩ := ofWalk_pref_take xs t
  have h := uV_red (xs.take t)
  have h2 := uV_lt (xs.take t)
  unfold uIdx
  rw [hve, List.getElem?_append_left h2]; exact h

/-- The vertex `u_t` of `MullinVertex.u` is `uIdx`. -/
theorem mullinVertex_u_val (xs : List Step) (t : Fin (xs.length + 1)) :
    (MullinVertex.u xs t).val = uIdx xs t.val := by
  have h : (MullinTriangulation.ofWalk xs).vred[(MullinTriangulation.ofWalk (xs.take t.val)).u]? =
      some true := uIdx_red xs t.val
  unfold MullinVertex.u
  simp only [h, ↓reduceDIte]; rfl


/-! ### `u` after one step -/

section UStep

variable (s : MullinTriangulation) (j : ℕ)

theorem pushL_u (c : EdgeColor) : (s.pushL j c).u = s.vred.length := by
  have h := (new_dart1 s (s.pushL j c) ⟨c, s.dtail s.act, s.vred.length, j⟩
    ⟨.green, s.vred.length, s.dhead s.act, j⟩ [] rfl).2.1
  exact h

theorem pushR_u (c : EdgeColor) : (s.pushR j c).u = s.u := by
  have h := (new_dart1 s (s.pushR j c) ⟨c, s.vred.length, s.dhead s.act, j⟩
    ⟨.green, s.dtail s.act, s.vred.length, j⟩ [] rfl).2.1
  exact h

theorem popL_u (p : ℕ) (rest : List ℕ) : (s.popL j p rest).u = s.dtail p := by
  have h := (new_dart0 s (s.popL j p rest) ⟨.green, s.dtail p, s.dhead s.act, j⟩ [] rfl).2.1
  exact h

theorem popR_u (q : ℕ) (rest : List ℕ) : (s.popR j q rest).u = s.u := by
  have h := (new_dart0 s (s.popR j q rest) ⟨.green, s.dtail s.act, s.dhead q, j⟩ [] rfl).2.1
  exact h

end UStep


/-! ### The dart-level invariant: the tail of a red stack dart is `u` at its birth time -/

/-- Every red dart `d` of the left stack has tail `u_{c-1}`, where `c` is the time of the triangle
owning its reverse (the time of the unmatched `e1` step that pushed it). -/
def UInv (w : List Step) : Prop :=
  ∀ d ∈ (MullinTriangulation.ofWalk w).lst, (MullinTriangulation.ofWalk w).dcol d = .red →
    (MullinTriangulation.ofWalk w).dtail d =
      uV (w.take (adqPtime (MullinTriangulation.ofWalk w) d - 1))

theorem adqPtime_le (w : List Step) {d : ℕ}
    (hd : ((MullinTriangulation.ofWalk w).triOf (dartRev d)).isSome) :
    adqPtime (MullinTriangulation.ofWalk w) d ≤ w.length := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hd
  have h1 := births_lt (ofWalk_wf w) (triOf_some_mem ht).1
  rw [tris_length_ofWalk] at h1
  simp only [adqPtime, ht, Option.map_some, Option.getD_some]
  omega

theorem uInv_old (w : List Step) (x : Step) (ih : UInv w) {s' : MullinTriangulation}
    {new : List TEdge} {T : TTri} (ho : AppendOnly (MullinTriangulation.ofWalk w) s' new T)
    {d : ℕ} (hd : d ∈ (MullinTriangulation.ofWalk w).lst)
    (hdc : (MullinTriangulation.ofWalk w).dcol d = .red) :
    s'.dcol d = .red ∧ s'.dtail d = uV ((w ++ [x]).take (adqPtime s' d - 1)) := by
  have hI := adqInv_all w
  have hs := ofWalk_wf w
  have hd1 : d < 2 * (MullinTriangulation.ofWalk w).edges.length := hs.lst_lt d hd
  have hrev := hI.rev d (List.mem_append_left _ hd)
  have hp := adqPtime_append ho.tris hrev
  have hle := adqPtime_le w hrev
  refine ⟨by rw [ho.dcol_old hd1]; exact hdc, ?_⟩
  rw [ho.dtail_old hd1, hp, List.take_append_of_le_length (by omega)]
  exact ih d hd hdc

theorem uInv_step (w : List Step) (x : Step) (ih : UInv w) : UInv (w ++ [x]) := by
  have hI := adqInv_all w
  have hs := ofWalk_wf w
  have hs'0 := ofWalk_wf (w ++ [x])
  unfold UInv
  rw [ofWalk_append_singleton] at hs'0 ⊢
  rcases step_cases (MullinTriangulation.ofWalk w) (w.length + 1) x with ⟨rfl, hst⟩ | ⟨rfl, hst⟩ |
    ⟨rfl, p, rest, hl, hp, hst⟩ | ⟨rfl, hn, hst⟩ | ⟨rfl, q, rest, hr, hq, hst⟩ | ⟨rfl, hn, hst⟩
  · rw [hst] at hs'0 ⊢
    obtain ⟨-, -, -, h4, h5⟩ := pushL_step hI .red hs'0
    have ho := pushL_appendOnly (MullinTriangulation.ofWalk w) (w.length + 1) .red
    intro d hd hdc
    have hd' : d = 2 * (MullinTriangulation.ofWalk w).edges.length ∨
        d ∈ (MullinTriangulation.ofWalk w).lst := List.mem_cons.1 hd
    rcases hd' with rfl | hd'
    · rw [h5, Nat.add_sub_cancel, List.take_left]
      exact (new_dart0 _ _ _ [_] ho.edges).2.1
    · have hdc' : (MullinTriangulation.ofWalk w).dcol d = .red := by
        rw [← ho.dcol_old (hs.lst_lt d hd')]; exact hdc
      exact (uInv_old w _ ih ho hd' hdc').2
  · rw [hst] at hs'0 ⊢
    have ho := pushR_appendOnly (MullinTriangulation.ofWalk w) (w.length + 1) .blue
    intro d hd hdc
    have hd' : d ∈ (MullinTriangulation.ofWalk w).lst := hd
    have hdc' : (MullinTriangulation.ofWalk w).dcol d = .red := by
      rw [← ho.dcol_old (hs.lst_lt d hd')]; exact hdc
    exact (uInv_old w _ ih ho hd' hdc').2
  · rw [hst] at hs'0 ⊢
    have ho := popL_appendOnly (MullinTriangulation.ofWalk w) (w.length + 1) p rest
    intro d hd hdc
    have hd' : d ∈ (MullinTriangulation.ofWalk w).lst := by
      rw [hl]; exact List.mem_cons_of_mem _ hd
    have hdc' : (MullinTriangulation.ofWalk w).dcol d = .red := by
      rw [← ho.dcol_old (hs.lst_lt d hd')]; exact hdc
    exact (uInv_old w _ ih ho hd' hdc').2
  · rw [hst] at hs'0 ⊢
    obtain ⟨-, -, -, h4, h5⟩ := pushL_step hI .yellow hs'0
    have ho := pushL_appendOnly (MullinTriangulation.ofWalk w) (w.length + 1) .yellow
    intro d hd hdc
    have hd' : d = 2 * (MullinTriangulation.ofWalk w).edges.length ∨
        d ∈ (MullinTriangulation.ofWalk w).lst := List.mem_cons.1 hd
    rcases hd' with rfl | hd'
    · rw [h4] at hdc; exact absurd hdc (by decide)
    · have hdc' : (MullinTriangulation.ofWalk w).dcol d = .red := by
        rw [← ho.dcol_old (hs.lst_lt d hd')]; exact hdc
      exact (uInv_old w _ ih ho hd' hdc').2
  · rw [hst] at hs'0 ⊢
    have ho := popR_appendOnly (MullinTriangulation.ofWalk w) (w.length + 1) q rest
    intro d hd hdc
    have hd' : d ∈ (MullinTriangulation.ofWalk w).lst := hd
    have hdc' : (MullinTriangulation.ofWalk w).dcol d = .red := by
      rw [← ho.dcol_old (hs.lst_lt d hd')]; exact hdc
    exact (uInv_old w _ ih ho hd' hdc').2
  · rw [hst] at hs'0 ⊢
    have ho := pushR_appendOnly (MullinTriangulation.ofWalk w) (w.length + 1) .purple
    intro d hd hdc
    have hd' : d ∈ (MullinTriangulation.ofWalk w).lst := hd
    have hdc' : (MullinTriangulation.ofWalk w).dcol d = .red := by
      rw [← ho.dcol_old (hs.lst_lt d hd')]; exact hdc
    exact (uInv_old w _ ih ho hd' hdc').2

theorem uInv_all (w : List Step) : UInv w := by
  induction w using List.reverseRecOn with
  | nil => intro d hd; simp [MullinTriangulation.ofWalk, MullinTriangulation.init] at hd
  | append_singleton w x ih => exact uInv_step w x ih


/-! ### The first coordinate along a step -/

theorem coordL_natCast (xs : List Step) (t : ℕ) : coordL xs (t : ℤ) = Lpos xs t := by
  simp [coordL, Lpos]

theorem Lpos_snoc_le (w : List Step) (x : Step) {t : ℕ} (ht : t ≤ w.length) :
    Lpos (w ++ [x]) t = Lpos w t := by
  unfold Lpos; rw [listWalkAt_snoc_le w x ht]

theorem Lpos_snoc_succ (w : List Step) (x : Step) :
    Lpos (w ++ [x]) (w.length + 1) = Lpos w w.length + x.vec.1 := by
  unfold Lpos; rw [listWalkAt_snoc_succ]; rfl

theorem Lpos_take (xs : List Step) {m j : ℕ} (h : j ≤ m) : Lpos (xs.take m) j = Lpos xs j := by
  unfold Lpos listWalkAt; rw [List.take_take, Nat.min_eq_left h]

/-! ### Summary of one step -/

/-- The effect of the step `x` on `u` and on `L`: a fresh vertex (an `e1` step, or an `n1` step at
the running minimum of `L`), the return to the vertex `u_{c-1}` of the matching unmatched `e1` step
`c` (an `n1` pop), or no movement (`e2`, `n2`). -/
theorem step_summary (w : List Step) (x : Step) :
    ((x = .e1 ∧ Lpos (w ++ [x]) (w.length + 1) = Lpos w w.length + 1 ∨
      x = .n1 ∧ Lpos (w ++ [x]) (w.length + 1) = Lpos w w.length - 1 ∧
        ∀ k, k ≤ w.length → Lpos w w.length ≤ Lpos w k) ∧
      uV (w ++ [x]) = (MullinTriangulation.ofWalk w).vred.length) ∨
    (x = .n1 ∧ ∃ c, 1 ≤ c ∧ c ≤ w.length ∧ Lpos w (c - 1) = Lpos w w.length - 1 ∧
      (∀ k, c ≤ k → k ≤ w.length → Lpos w w.length ≤ Lpos w k) ∧
      Lpos (w ++ [x]) (w.length + 1) = Lpos w w.length - 1 ∧
      uV (w ++ [x]) = uV (w.take (c - 1))) ∨
    ((x = .e2 ∨ x = .n2) ∧ Lpos (w ++ [x]) (w.length + 1) = Lpos w w.length ∧
      uV (w ++ [x]) = uV w) := by
  have hI := adqInv_all w
  have hLsucc := Lpos_snoc_succ w x
  obtain ⟨m, hm, hlev⟩ := adqLev_all adqCoord_L (by decide) w
  have hu : uV (w ++ [x]) = ((MullinTriangulation.ofWalk w).step (w.length + 1) x).u := by
    rw [uV, ofWalk_append_singleton]
  rcases step_cases (MullinTriangulation.ofWalk w) (w.length + 1) x with ⟨rfl, hst⟩ | ⟨rfl, hst⟩ |
    ⟨rfl, p, rest, hl, hp, hst⟩ | ⟨rfl, hn, hst⟩ | ⟨rfl, q, rest, hr, hq, hst⟩ | ⟨rfl, hn, hst⟩
  · left
    refine ⟨Or.inl ⟨rfl, by rw [hLsucc]; simp [Step.vec]⟩, ?_⟩
    rw [hu, hst, pushL_u]
  · right; right
    refine ⟨Or.inl rfl, by rw [hLsucc]; simp [Step.vec], ?_⟩
    rw [hu, hst, pushR_u]; rfl
  · right; left
    refine ⟨rfl, ?_⟩
    obtain ⟨st', hst', -⟩ := hI.L.pop hl hp
    rw [hst'] at hlev
    obtain ⟨t1, t2, t3, t4, -⟩ := hlev
    beta_reduce at t3 t4
    refine ⟨adqPtime (MullinTriangulation.ofWalk w) p, t1, t2, ?_, ?_, ?_, ?_⟩
    · simpa only [coordL_natCast] using t3
    · intro k hk1 hk2
      have := t4 k hk1 hk2
      simpa only [coordL_natCast] using this
    · rw [hLsucc]; simp [Step.vec]; omega
    · rw [hu, hst, popL_u]
      exact uInv_all w p (by rw [hl]; exact List.mem_cons_self) hp
  · left
    have hstk : adqStk .e1 .n1 w = [] := by
      cases hl : (MullinTriangulation.ofWalk w).lst with
      | nil =>
        have := hI.L
        rw [hl] at this
        exact this.nil_stack
      | cons p rest =>
        exact hI.L.pop_nil hl (hn p (by rw [hl]; rfl))
    rw [hstk] at hlev
    have hh : coordL w (w.length : ℤ) = m := hlev
    refine ⟨Or.inr ⟨rfl, by rw [hLsucc]; simp [Step.vec]; omega, fun k hk => ?_⟩, ?_⟩
    · have := hm k hk
      rw [coordL_natCast] at this hh
      have h2 : Lpos w w.length = m := by simpa [coordL_natCast] using hh
      omega
    · rw [hu, hst, pushL_u]
  · right; right
    refine ⟨Or.inr rfl, by rw [hLsucc]; simp [Step.vec], ?_⟩
    rw [hu, hst, popR_u]; rfl
  · right; right
    refine ⟨Or.inr rfl, by rw [hLsucc]; simp [Step.vec], ?_⟩
    rw [hu, hst, pushR_u]; rfl

end DirectedUST.Internal
