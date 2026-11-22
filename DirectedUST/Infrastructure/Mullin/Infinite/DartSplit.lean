module

public import DirectedUST.Infrastructure.Mullin.Infinite.TimeModel

/-!
# Dart classification at a time `c` (packet TM)

`NewClosed xs c` (see `TimeModel.lean`) holds in the two situations used by the left shift:

* `c` is a strict record low of `L` (`newClosed_of_recordLow`, the time `c = τ_k`): a vertex visited
  at a time `t ≥ c` is not visited before `c` (a visit `a < c` of `u_t` would force `L(a) ≤ L(c)`),
  and a black dart `(a, b)` cannot start at `a = c` because the step `c` is an `n1` step;
* `c = 1` after an `n2` first step (`newClosed_one_of_n2`): no dart starts at time `0`.

It also contains the old-to-new path decomposition at a strict record low `n` of `L`
(`path_decomp`: a path from an old vertex either stays in the prefix map `E_{0,n}` or splits as a
path of `E_{0,n}`, one exit dart `(a, b)` with `a < n ≤ b`, and an arbitrary path;
`sdp_take_le`: paths of the prefix map are paths of the whole map), and the out-darts of `u_0` after
an `n1` first step (`sdp_uVtx_zero_n1`: the only dart leaving `u_0` is the red dart `(0, 1)`).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST DirectedUST.Internal

/-- the two kinds of oriented darts, read off the dictionary -/
theorem dart_kind {xs : List Step} {x : MDart} (hx : x ∈ orientation xs) :
    (isBlack x = false ∧ ∃ j, 1 ≤ j ∧ j ≤ xs.length ∧
      (xs[j - 1]? = some Step.e1 ∨ xs[j - 1]? = some Step.n1) ∧ tpair xs x = (j - 1, j)) ∨
    (isBlack x = true ∧ 1 ≤ (tpair xs x).1 ∧ xs[(tpair xs x).1 - 1]? = some Step.e2) := by
  rcases mem_dictSet_of_orientation hx with ⟨j, ⟨h1, h2, h3⟩, hq⟩ | ⟨p, hp, hq⟩
  · exact Or.inl ⟨(Prod.mk.inj hq).1, j, h1, h2, h3, (Prod.mk.inj hq).2⟩
  · have e : tpair xs x = (p.1, p.2) := (Prod.mk.inj hq).2
    refine Or.inr ⟨(Prod.mk.inj hq).1, ?_, ?_⟩ <;> rw [e]
    · exact hp.1
    · exact hp.2.2.2.1

theorem newClosed_of_recordLow (xs : List Step) {c : ℕ}
    (hrec : ∀ r < c, Lpos xs c < Lpos xs r) : NewClosed xs c := by
  intro x hx ⟨t, hct, htl, hu⟩
  have hlt := tpair_lt hx
  have hac : c ≤ (tpair xs x).1 := by
    by_contra hlt'
    push Not at hlt'
    obtain ⟨-, h2⟩ := u_eq_level xs (by omega : (tpair xs x).1 ≤ t) htl hu
    have := h2 c hlt'.le hct
    have := hrec _ hlt'
    omega
  refine ⟨?_, hlt.2⟩
  cases x with
  | inl d => exact hac
  | inr a =>
    rcases dart_kind hx with ⟨h, -⟩ | ⟨-, h1, h2⟩
    · simp [isBlack] at h
    · show c < (tpair xs (Sum.inr a)).1
      by_contra hne
      have heq : (tpair xs (Sum.inr a)).1 = c := by omega
      rw [heq] at h1 h2
      have hs := Lpos_succ xs h2
      rw [show c - 1 + 1 = c by omega] at hs
      have := hrec (c - 1) (by omega)
      simp [Step.vec] at hs
      omega

theorem newClosed_one_of_n2 (xs : List Step) (h0 : xs[0]? = some Step.n2) : NewClosed xs 1 := by
  intro x hx _
  have hlt := tpair_lt hx
  refine ⟨?_, hlt.2⟩
  cases x with
  | inl d =>
    rcases dart_kind hx with ⟨-, j, h1, h2, h3, h4⟩ | ⟨h, -⟩
    · show 1 ≤ (tpair xs (Sum.inl d)).1
      rw [h4]
      show 1 ≤ j - 1
      by_contra hj
      have : j = 1 := by omega
      subst this
      rw [h0] at h3
      simp at h3
    · simp [isBlack] at h
  | inr a =>
    rcases dart_kind hx with ⟨h, -⟩ | ⟨-, h1, h2⟩
    · simp [isBlack] at h
    · show 1 < (tpair xs (Sum.inr a)).1
      by_contra hne
      have heq : (tpair xs (Sum.inr a)).1 = 1 := by omega
      rw [heq] at h2
      simp at h2
      rw [h0] at h2
      simp at h2


/-! ### The out-darts of `u_0` after an `n1` first step -/

theorem Lpos_zero (xs : List Step) : Lpos xs 0 = 0 := by
  simp [Lpos, listWalkAt_eq_foldl]

theorem Lpos_one_n1 (xs : List Step) (h0 : xs[0]? = some Step.n1) : Lpos xs 1 = -1 := by
  have := Lpos_succ xs h0
  rw [Lpos_zero] at this
  simpa [Step.vec] using this

/-- after an `n1` first step the class of time `0` is `{0}` -/
theorem eq_zero_of_uIdx_eq_zero_n1 (xs : List Step) (h0 : xs[0]? = some Step.n1) {a : ℕ}
    (ha : a ≤ xs.length) (h : uIdx xs a = uIdx xs 0) : a = 0 := by
  by_contra hne
  obtain ⟨-, h2⟩ := u_eq_level xs (Nat.zero_le a) ha h.symm
  have := h2 1 (by omega) (by omega)
  rw [Lpos_zero, Lpos_one_n1 xs h0] at this
  omega

/-- the only dart leaving `u_0` after an `n1` first step is the red dart `(0, 1)`:
`d(u_0, u_T) = 1 + d(u_1, u_T)` for `T ≥ 1` -/
theorem sdp_uVtx_zero_n1 (xs : List Step) (h0 : xs[0]? = some Step.n1) {T : ℕ} (hT : 1 ≤ T)
    (hTl : T ≤ xs.length) :
    DirectedDistances.sdp (uVtx xs 0) (uVtx xs T) =
      DirectedDistances.sdp (uVtx xs 1) (uVtx xs T) + 1 := by
  have hne : uIdx xs T ≠ uIdx xs 0 := fun h => by
    have := eq_zero_of_uIdx_eq_zero_n1 xs h0 hTl h
    omega
  have hmem : ((false, 0, 1) : Bool × ℕ × ℕ) ∈ tpairSet xs := by
    rw [tpairSet_eq]
    exact Or.inl ⟨1, ⟨le_rfl, by omega, Or.inr h0⟩, rfl⟩
  obtain ⟨x, hx, hq⟩ := hmem
  have hxt : tpair xs x = (0, 1) := (Prod.mk.inj hq).2.symm
  have harrow : DirectedDistances.sdp (uVtx xs 0) (uVtx xs 1) ≤ 1 := by
    have : Nonempty ((uVtx xs 0) ⟶ (uVtx xs 1)) :=
      ⟨⟨x, hx, by rw [tpair_tail hx, hxt]; rfl, by rw [tpair_head hx, hxt]; rfl⟩⟩
    obtain ⟨f⟩ := this
    exact (DirectedDistances.sdp_le_length f.toPath).trans (by simp [Quiver.Hom.toPath])
  apply le_antisymm
  · calc DirectedDistances.sdp (uVtx xs 0) (uVtx xs T)
        ≤ DirectedDistances.sdp (uVtx xs 0) (uVtx xs 1) +
            DirectedDistances.sdp (uVtx xs 1) (uVtx xs T) := DirectedDistances.sdp_triangle _ _ _
      _ ≤ 1 + DirectedDistances.sdp (uVtx xs 1) (uVtx xs T) := by gcongr
      _ = _ := add_comm _ _
  · refine le_iInf fun p => ?_
    obtain ⟨m, hm⟩ : ∃ m, p.length = m + 1 := by
      refine ⟨p.length - 1, ?_⟩
      have : p.length ≠ 0 := fun h0' => hne (by
        have := Quiver.Path.eq_of_length_zero p h0'
        exact (congrArg MullinVertex.val this).symm)
      omega
    obtain ⟨c, f, q, hq, rfl⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ p hm
    obtain ⟨y, hy, hyt, hyh⟩ := f
    have hlt := tpair_lt hy
    have e1 : uIdx xs (tpair xs y).1 = uIdx xs 0 := (tpair_tail hy).symm.trans hyt
    have ha := eq_zero_of_uIdx_eq_zero_n1 xs h0 (by omega) e1
    have hyt2 : tpair xs y = (0, 1) := by
      rcases dart_kind hy with ⟨-, j, h1, h2, h3, h4⟩ | ⟨-, h1, -⟩
      · rw [h4]
        rw [h4] at ha
        have : j = 1 := by simp only at ha; omega
        subst this; rfl
      · omega
    have hc : c = uVtx xs 1 := mullinVertex_ext' (by
      rw [← hyh, tpair_head hy, hyt2]; rfl)
    subst hc
    have h1 := DirectedDistances.sdp_le_length q
    rw [Quiver.Path.length_comp, Quiver.Path.length_toPath]
    calc DirectedDistances.sdp (uVtx xs 1) (uVtx xs T) + 1 ≤ (q.length : ℕ∞) + 1 := by gcongr
      _ = _ := by push_cast; rw [add_comm]


/-- an `n2` step leaves `u` unchanged: `u_1 = u_0` after an `n2` first step -/
theorem uIdx_one_of_n2 (xs : List Step) (h0 : xs[0]? = some Step.n2) : uIdx xs 1 = uIdx xs 0 := by
  unfold uIdx
  rw [List.take_add_one (i := 0), h0]
  simp only [Option.toList_some]
  unfold uV
  exact ofWalk_snoc_n2_u _

/-! ### Old to new paths at a record low -/

theorem path_cast {V : Type*} [Quiver V] {x y y' : V} (h : y = y') (q : Quiver.Path x y) :
    ∃ q' : Quiver.Path x y', q'.length = q.length := by
  subst h; exact ⟨q, rfl⟩

theorem uIdx_take (xs : List Step) {n t : ℕ} (ht : t ≤ n) : uIdx (xs.take n) t = uIdx xs t := by
  unfold uIdx; rw [List.take_take, Nat.min_eq_left ht]

theorem uAt_take (xs : List Step) {n t : ℕ} (ht : t ≤ n) : uAt (xs.take n) t = uAt xs t :=
  uIdx_take xs ht

/-- paths of the prefix map embed in the map of the whole walk -/
theorem path_up_take (xs : List Step) (n : ℕ) {v' w' : MullinVertex (xs.take n)}
    (p : Quiver.Path v' w') : ∀ (s : ℕ), s ≤ n → v'.val = uIdx (xs.take n) s →
    ∀ y : MullinVertex xs, y.val = uIdx xs s →
    ∃ t, t ≤ n ∧ w'.val = uIdx (xs.take n) t ∧
      ∀ z : MullinVertex xs, z.val = uIdx xs t → ∃ q : Quiver.Path y z, q.length = p.length := by
  induction p with
  | nil =>
    intro s hs hv y hy
    refine ⟨s, hs, hv, fun z hz => ?_⟩
    have : y = z := mullinVertex_ext' (hy.trans hz.symm)
    subst this
    exact ⟨Quiver.Path.nil, rfl⟩
  | @cons b w q e ih =>
    intro s hs hv y hy
    obtain ⟨t0, ht0, hb, hq⟩ := ih s hs hv y hy
    obtain ⟨x', hx', htl, hhd⟩ := e
    have hlt := tpair_lt hx'
    have hlen : (xs.take n).length ≤ n := by simp
    have ht1 := tpair_tail hx'
    have hh1 := tpair_head hx'
    refine ⟨(tpair (xs.take n) x').2, by omega, by rw [← hhd, hh1]; rfl, fun z hz => ?_⟩
    have e1 : uIdx (xs.take n) t0 = uIdx (xs.take n) (tpair (xs.take n) x').1 := by
      rw [← hb]; exact htl.symm.trans ht1
    rw [uIdx_take xs ht0, uIdx_take xs (by omega)] at e1
    have hxo := orientation_take_mono xs n hx'
    have hxt := tpair_take hx'
    obtain ⟨q', hq'⟩ := hq (uVtx xs t0) rfl
    refine ⟨q'.cons ⟨x', hxo, ?_, ?_⟩, by rw [Quiver.Path.length_cons, Quiver.Path.length_cons, hq']⟩
    · rw [tpair_tail hxo, hxt]; exact e1.symm
    · rw [tpair_head hxo, hxt]
      exact hz.symm

theorem sdp_take_le (xs : List Step) (n : ℕ) {s t : ℕ} (hs : s ≤ n) (ht : t ≤ n) :
    DirectedDistances.sdp (uVtx xs s) (uVtx xs t) ≤
      DirectedDistances.sdp (uVtx (xs.take n) s) (uVtx (xs.take n) t) := by
  refine le_iInf fun p => ?_
  obtain ⟨t0, ht0, hw, hq⟩ := path_up_take xs n p s hs (by simp [uIdx_take xs hs]) (uVtx xs s) rfl
  have e : uIdx xs t = uIdx xs t0 := by
    have : uIdx (xs.take n) t = uIdx (xs.take n) t0 := hw
    rwa [uIdx_take xs ht, uIdx_take xs ht0] at this
  obtain ⟨q, hq⟩ := hq (uVtx xs t) e
  exact (DirectedDistances.sdp_le_length q).trans (by exact_mod_cast hq.le)


/-- at a strict record low `n`, a visit of an old vertex happens before `n` -/
theorem lt_of_uIdx_eq_old (xs : List Step) {n : ℕ} (hrec : ∀ r < n, Lpos xs n < Lpos xs r)
    {t a : ℕ} (ht : t < n) (ha : a ≤ xs.length) (h : uIdx xs a = uIdx xs t) : a < n := by
  by_contra hna
  push Not at hna
  obtain ⟨-, h2⟩ := u_eq_level xs (by omega : t ≤ a) ha h.symm
  have := h2 n ht.le hna
  have := hrec t ht
  omega

/-- **Old to new paths**: at a strict record low `n`, a path from an old vertex either stays in the
prefix map `E_{0,n}` or splits as a path of the prefix map, one *exit dart* `(a, b)` with
`a < n ≤ b`, and an arbitrary path. -/
theorem path_decomp (xs : List Step) {n : ℕ} (hn : n ≤ xs.length)
    (hrec : ∀ r < n, Lpos xs n < Lpos xs r) {t : ℕ} (ht : t < n) {z : MullinVertex xs}
    (p : Quiver.Path (uVtx xs t) z) :
    (∃ t', t' < n ∧ z.val = uIdx xs t' ∧
      ∃ q : Quiver.Path (uVtx (xs.take n) t) (uVtx (xs.take n) t'), q.length = p.length) ∨
    (∃ (a b : ℕ) (x : MDart), x ∈ orientation xs ∧ tpair xs x = (a, b) ∧ a < n ∧ n ≤ b ∧
      ∃ q : Quiver.Path (uVtx (xs.take n) t) (uVtx (xs.take n) a),
        ∃ r : Quiver.Path (uVtx xs b) z, q.length + 1 + r.length = p.length) := by
  induction p with
  | nil => exact Or.inl ⟨t, ht, rfl, Quiver.Path.nil, rfl⟩
  | @cons b z' q f ih =>
    rcases ih with ⟨t', ht', hb, q', hq'⟩ | ⟨a, b, x, hx, hxt, hxa, hxb, q', r, hqr⟩
    · obtain ⟨x, hx, htl, hhd⟩ := f
      have hlt := tpair_lt hx
      have e1 : uIdx xs (tpair xs x).1 = uIdx xs t' := by
        rw [← hb]; exact (tpair_tail hx).symm.trans htl
      have ha := lt_of_uIdx_eq_old xs hrec ht' (by omega) e1
      have hh : z'.val = uIdx xs (tpair xs x).2 := by rw [← hhd]; exact tpair_head hx
      by_cases hb' : (tpair xs x).2 < n
      · left
        refine ⟨(tpair xs x).2, hb', hh, ?_⟩
        have hxw : x ∈ orientation (xs.take n) :=
          (mem_orientation_take_iff hx hn).2 hb'.le
        have hxt := tpair_take hxw
        refine ⟨q'.cons ⟨x, hxw, ?_, ?_⟩, by rw [Quiver.Path.length_cons, Quiver.Path.length_cons, hq']⟩
        · rw [tpair_tail hxw, ← hxt, uAt_take xs ha.le]
          show uIdx xs _ = uIdx (xs.take n) t'
          rw [e1, uIdx_take xs ht'.le]
        · rw [tpair_head hxw, ← hxt, uAt_take xs hb'.le]; exact (uIdx_take xs hb'.le).symm
      · right
        push Not at hb'
        refine ⟨(tpair xs x).1, (tpair xs x).2, x, hx, rfl, ha, hb', ?_⟩
        have hv : uVtx (xs.take n) t' = uVtx (xs.take n) (tpair xs x).1 :=
          mullinVertex_ext' (by
            show uIdx (xs.take n) t' = uIdx (xs.take n) _
            rw [uIdx_take xs ht'.le, uIdx_take xs ha.le, e1])
        obtain ⟨q'', hq''⟩ := path_cast hv q'
        have hv2 : z' = uVtx xs (tpair xs x).2 := mullinVertex_ext' hh
        obtain ⟨r, hr⟩ := path_cast hv2.symm (Quiver.Path.nil : Quiver.Path (uVtx xs (tpair xs x).2) (uVtx xs (tpair xs x).2))
        have h0 : r.length = 0 := hr
        refine ⟨q'', r, ?_⟩
        rw [Quiver.Path.length_cons]
        omega
    · right
      refine ⟨a, b, x, hx, hxt, hxa, hxb, q', r.cons f, ?_⟩
      simp only [Quiver.Path.length_cons]
      omega

end DirectedUST.Mullin
