module

public import DirectedUST.Internal.Section4.ShiftRight

/-!
# PM-R, path geometry at a first hit of `R` (packet S4C)

At `n = η_k` (a strict record low of `R`, preceded by an `n2` step) no dart of the map crosses `n`
(`no_cross_right`), so by the chain lemma (Lemma 2.13) a simple path from an old start `u_t`,
`t ≤ n`, to the apex consists of old darts (a path of the prefix map `E_{0,n}`) followed by new
darts (a path of the window map `E_{n,·}`), handed over at a vertex `u_{s'} = u_{n+a''}`
(`path_split_right`).  `sdp_drop_le` is the easy half of the window transfer.
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Mullin

open DirectedUST.Internal

/-- at a strict record low `n` of `R` no dart of the map crosses `n` -/
theorem no_cross_right (xs : List Step) {n : ℕ} (hrec : RecordLowR xs n)
    {x : MDart} (hx : x ∈ orientation xs) : (tpair xs x).2 ≤ n ∨ n ≤ (tpair xs x).1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  rcases dart_kind' hx with ⟨-, j, ⟨hj1, hj2, hj3⟩, hq⟩ | ⟨-, hbp⟩
  · rw [hq] at h1 h2
    simp only at h1 h2
    omega
  · obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := hbp
    have h7 := hp7 n (by omega) h1
    have h8 := hrec.2 ((tpair xs x).1 - 1) (by omega)
    omega

theorem sdp_drop_le (xs : List Step) {c : ℕ} (hc : c ≤ xs.length) {s t : ℕ}
    (hs : s ≤ (xs.drop c).length) (ht : t ≤ (xs.drop c).length) :
    DirectedDistances.sdp (uVtx xs (c + s)) (uVtx xs (c + t)) ≤
      DirectedDistances.sdp (uVtx (xs.drop c) s) (uVtx (xs.drop c) t) := by
  have hlen : (xs.drop c).length = xs.length - c := List.length_drop
  refine le_iInf fun p => ?_
  obtain ⟨t0, ht0, hw, hq⟩ := path_up xs hc p s hs rfl (uVtx xs (c + s)) rfl
  obtain ⟨q, hq⟩ := hq (uVtx xs (c + t))
    ((uIdx_drop_iff' xs (by omega) (by omega)).1 hw)
  exact (DirectedDistances.sdp_le_length q).trans (by exact_mod_cast hq.le)


/-- **Old darts, then new darts** (the chain lemma at a first hit `n` of `R`): along a path from `u_t`,
`t ≤ n`, whose time pairs are chained, either the whole path is a path of the prefix map `E_{0,n}`, or
it is a path of `E_{0,n}` to an old time `s'`, followed by a path of the window map from a time
`a''` with `u_{s'} = u_{n+a''}`. -/
theorem path_split_right (xs : List Step) {n : ℕ} (hn : n ≤ xs.length) (hrec : RecordLowR xs n)
    (hblack : 1 ≤ n → xs[n - 1]? ≠ some Step.e2) {t : ℕ} (ht : t ≤ n) {z : MullinVertex xs}
    (p : Quiver.Path (uVtx xs t) z)
    (hchain : ((pathDarts p).map (tpair xs)).IsChain (fun u v => u.2 ≤ v.1)) :
    (∃ t', t' ≤ n ∧ z.val = uIdx xs t' ∧
      ∃ q : Quiver.Path (uVtx (xs.take n) t) (uVtx (xs.take n) t'), q.length = p.length) ∨
    (∃ s' a'' t'', s' ≤ n ∧ a'' ≤ (xs.drop n).length ∧ t'' ≤ (xs.drop n).length ∧
      uIdx xs s' = uIdx xs (n + a'') ∧ z.val = uIdx xs (n + t'') ∧
      (∃ x, ((pathDarts p).map (tpair xs)).getLast? = some x ∧ n < x.2) ∧
      ∃ q : Quiver.Path (uVtx (xs.take n) t) (uVtx (xs.take n) s'),
        ∀ y : MullinVertex (xs.drop n), y.val = uIdx (xs.drop n) t'' →
          ∃ r : Quiver.Path (uVtx (xs.drop n) a'') y, q.length + r.length = p.length) := by
  have hlen : (xs.drop n).length = xs.length - n := List.length_drop
  induction p with
  | nil => exact Or.inl ⟨t, ht, rfl, Quiver.Path.nil, rfl⟩
  | @cons b z' q f ih =>
    rw [pathDarts_cons, List.map_append, List.map_singleton, List.isChain_append] at hchain
    obtain ⟨hchq, -, hlink⟩ := hchain
    obtain ⟨x, hx, htl, hhd⟩ := f
    have hlt := tpair_lt hx
    have hnc := no_cross_right xs hrec hx
    have hwin : n ≤ (tpair xs x).1 → InWindow n xs.length x (tpair xs x) := by
      intro hge
      refine ⟨?_, hlt.2⟩
      cases x with
      | inl d => exact hge
      | inr a =>
        rcases dart_kind hx with ⟨h, -⟩ | ⟨-, hge', he2⟩
        · simp [isBlack] at h
        · change n < (tpair xs (Sum.inr a)).1
          by_contra hne
          have heq : (tpair xs (Sum.inr a)).1 = n := by omega
          rw [heq] at he2 hge'
          exact hblack hge' he2
    have hh : z'.val = uIdx xs (tpair xs x).2 := by rw [← hhd]; exact tpair_head hx
    have hlast : ((pathDarts (q.cons ⟨x, hx, htl, hhd⟩)).map (tpair xs)).getLast? =
        some (tpair xs x) := by rw [pathDarts_cons]; simp
    -- hand over to the window at the dart `x`, whose tail class is `u_{s'}`
    have newdart : ∀ (s'' : ℕ), uIdx xs (tpair xs x).1 = uIdx xs s'' → n ≤ (tpair xs x).1 →
        ∀ y : MullinVertex (xs.drop n), y.val = uIdx (xs.drop n) ((tpair xs x).2 - n) →
        ∃ r : Quiver.Path (uVtx (xs.drop n) ((tpair xs x).1 - n)) y, r.length = 1 := by
      intro s'' _ hge y hy
      have hw := hwin hge
      have hwle := hw.le
      obtain ⟨x', hx', -, hxt⟩ := exists_dart_of_window xs (by omega) hx hw
      refine ⟨Quiver.Path.nil.cons ⟨x', hx', ?_, ?_⟩, by rw [Quiver.Path.length_cons, Quiver.Path.length_nil]⟩
      · rw [tpair_tail hx', hxt]; rfl
      · rw [tpair_head hx', hxt]; exact hy.symm
    rcases ih hchq with ⟨t', ht', hb, q', hq'⟩ | ⟨s', a'', t'', hs', ha'', ht'', hcl, hz, ⟨xl, hxl, hxl2⟩, q', hr⟩
    · -- old so far
      have e1 : uIdx xs (tpair xs x).1 = uIdx xs t' := by
        rw [← hb]; exact (tpair_tail hx).symm.trans htl
      rcases hnc with hb' | hge
      · left
        refine ⟨(tpair xs x).2, hb', hh, ?_⟩
        have hxw : x ∈ orientation (xs.take n) := (mem_orientation_take_iff hx hn).2 hb'
        have hxt := tpair_take hxw
        refine ⟨q'.cons ⟨x, hxw, ?_, ?_⟩, by rw [Quiver.Path.length_cons, Quiver.Path.length_cons, hq']⟩
        · rw [tpair_tail hxw, ← hxt, uAt_take xs (by omega)]
          show uIdx xs _ = uIdx (xs.take n) t'
          rw [e1, uIdx_take xs ht']
        · rw [tpair_head hxw, ← hxt, uAt_take xs hb']; exact (uIdx_take xs hb').symm
      · right
        have hv : uIdx xs t' = uIdx xs (n + ((tpair xs x).1 - n)) := by
          rw [show n + ((tpair xs x).1 - n) = (tpair xs x).1 by omega]; exact e1.symm
        refine ⟨t', (tpair xs x).1 - n, (tpair xs x).2 - n, ht', by omega, by omega, hv, ?_,
          ⟨tpair xs x, hlast, by omega⟩, q', fun y hy => ?_⟩
        · rw [hh, show n + ((tpair xs x).2 - n) = (tpair xs x).2 by omega]
        · obtain ⟨r, hr⟩ := newdart t' e1 hge y hy
          exact ⟨r, by rw [Quiver.Path.length_cons, hq', hr]⟩
    · -- already in the window
      right
      have hl := hlink xl (by simpa using hxl) (tpair xs x) (by simp)
      have hge : n ≤ (tpair xs x).1 := by omega
      have e1 : uIdx xs (tpair xs x).1 = uIdx xs (n + t'') := by
        rw [← hz]; exact (tpair_tail hx).symm.trans htl
      refine ⟨s', a'', (tpair xs x).2 - n, hs', ha'', by omega, hcl, ?_,
        ⟨tpair xs x, hlast, by omega⟩, q', fun y hy => ?_⟩
      · rw [hh, show n + ((tpair xs x).2 - n) = (tpair xs x).2 by omega]
      · have hw := hwin hge
        have hwle := hw.le
        obtain ⟨x', hx', -, hxt⟩ := exists_dart_of_window xs (by omega) hx hw
        obtain ⟨r0, hr0⟩ := hr (uVtx (xs.drop n) t'') rfl
        refine ⟨r0.cons ⟨x', hx', ?_, ?_⟩, by rw [Quiver.Path.length_cons, Quiver.Path.length_cons, ← hr0]; omega⟩
        · rw [tpair_tail hx', hxt]
          show uIdx (xs.drop n) _ = uIdx (xs.drop n) t''
          rw [uIdx_drop_iff' xs (by omega) (by omega),
            show n + ((tpair xs x).1 - n) = (tpair xs x).1 by omega]
          exact e1
        · rw [tpair_head hx', hxt]; exact hy.symm

end DirectedUST.Mullin
