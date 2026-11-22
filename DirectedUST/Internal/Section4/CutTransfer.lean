module

public import DirectedUST.Internal.Section4.ShiftRight

/-!
# Window transfer at a weak simultaneous running minimum (packet S4E, part 1)

`sdp_uVtx_drop_apex_srm`: if `c` is a (weak) simultaneous running minimum time of the finite walk
`xs` (both `L` and `R` at time `c` are at their running minima over `[0, c]`), then the directed
distance in the map of `xs` from `u_c` to the apex `u_{|xs|}` equals the one from `u_0` to the apex in
the map of the window walk `xs.drop c`.

`NewClosed xs c` fails at weak times (the old arc at `u_c` has old darts leaving `u_c`), so the
closure is replaced by Lemma 2.13: let `p ≤ c` be the first visit of the vertex `u_c`; it is a cut
time, a simple path from `u_p = u_c` to the apex has increasing time pairs, and the last dart of
the path that starts before `c` would end at a visit of `u_c`, which a simple path cannot revisit.
-/

@[expose] public section

open DirectedUST DirectedUST.Mullin

namespace DirectedUST.Internal

/-- A time arrow starting before a time `c` at which `R` is at its running minimum ends by `c`. -/
theorem timeArrow_end_le (xs : List Step) {c a b : ℕ} (hR : ∀ j ≤ c, Rw xs c ≤ Rw xs j)
    (hab : IsTimeArrow xs (a, b)) (hac : a < c) : b ≤ c := by
  rcases hab with ⟨h1, -⟩ | ⟨h0, h1, h2, -, -, hRe, hm⟩
  · simp only at h1; omega
  · simp only at h0 h1 h2 hRe hm
    by_contra hbc
    have h3 := hm c (by omega) (by omega)
    have h4 := hR (a - 1) (by omega)
    omega

/-- The first visit of the vertex `u_c` of a weak simultaneous running minimum time is a cut time. -/
theorem isCutTime_firstVisit (xs : List Step) {c : ℕ} (hc : c ≤ xs.length)
    (hL : ∀ j ≤ c, Lpos xs c ≤ Lpos xs j) {p : ℕ} (hpc : p ≤ c) (hpu : uAt xs p = uAt xs c)
    (hmin : ∀ t < p, uAt xs t ≠ uAt xs c) : IsCutTime xs p := by
  refine ⟨by omega, fun t' t h1 h2 h3 he => ?_⟩
  obtain ⟨e1, e2⟩ := uAt_level xs (by omega : t' ≤ t) h3 he
  obtain ⟨e3, e4⟩ := uAt_level xs hpc hc hpu
  have h5 := e2 p (by omega) h2
  have h6 := hL t' (by omega)
  have h7 : Lpos xs t' = Lpos xs c := by omega
  apply hmin t' h1
  refine uAt_of_level xs (by omega) hc h7 fun r hr1 hr2 => ?_
  by_cases hrp : r ≤ p
  · exact e2 r hr1 (by omega)
  · have := e4 r (by omega) hr2
    omega

/-- **Window transfer towards the apex from a weak simultaneous running minimum time.** -/
theorem sdp_uVtx_drop_apex_srm (xs : List Step) {c : ℕ} (hc : c ≤ xs.length)
    (hL : ∀ j ≤ c, Lpos xs c ≤ Lpos xs j) (hR : ∀ j ≤ c, Rw xs c ≤ Rw xs j) :
    DirectedDistances.sdp (uVtx xs c) (uVtx xs xs.length) =
      DirectedDistances.sdp (uVtx (xs.drop c) 0) (uVtx (xs.drop c) (xs.drop c).length) := by
  have hlen : (xs.drop c).length = xs.length - c := List.length_drop
  have hct : c + (xs.drop c).length = xs.length := by omega
  apply le_antisymm
  · refine le_iInf fun p => ?_
    obtain ⟨t0, ht0, hw, hq⟩ := path_up xs hc p 0 (Nat.zero_le _) rfl (uVtx xs c) rfl
    obtain ⟨q, hq⟩ := hq (uVtx xs xs.length) (by
      have := (uIdx_drop_iff' xs (by omega) (by omega)).1 hw
      rw [hct] at this
      exact this)
    exact (DirectedDistances.sdp_le_length q).trans (by exact_mod_cast hq.le)
  · by_cases htop : DirectedDistances.sdp (uVtx xs c) (uVtx xs xs.length) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨p, hp⟩ := DirectedDistances.exists_length_eq_sdp (reachable_of_sdp_ne_top htop)
      have hsimple := isShortest_vertices_nodup p
        ((DirectedDistances.isShortest_iff_length_eq_sdp p).2 hp)
      -- the first visit of `u_c`
      have hex : ∃ t, uAt xs t = uAt xs c := ⟨c, rfl⟩
      classical
      set p0 := Nat.find hex with hp0
      have hp0u : uAt xs p0 = uAt xs c := Nat.find_spec hex
      have hp0c : p0 ≤ c := Nat.find_min' hex rfl
      have hp0min : ∀ t < p0, uAt xs t ≠ uAt xs c := fun t ht => Nat.find_min hex ht
      have hcut : IsStartTime xs p0 :=
        Or.inl (isCutTime_firstVisit xs hc hL hp0c hp0u hp0min)
      obtain ⟨A, B, hT, hB0, hBk, -, hD⟩ :=
        exists_timePath (a := uVtx xs c) hcut hp0u p hsimple
      have hinc := hT.incr (by rw [hBk]; exact timeTarget_apex xs)
      set k := p.length with hk
      -- every arrow starts at or after `c`
      have hA : ∀ i, 1 ≤ i → i ≤ k → c ≤ A i := by
        by_contra hbad
        push Not at hbad
        obtain ⟨i0, h1, h2, h3⟩ := hbad
        set P : ℕ → Prop := fun i => 1 ≤ i ∧ i ≤ k ∧ A i < c with hP
        have hPi0 : P i0 := ⟨h1, h2, h3⟩
        set i := Nat.findGreatest P k with hi
        have hPi : P i := Nat.findGreatest_spec (P := P) h2 hPi0
        obtain ⟨hi1, hik, hAi⟩ := hPi
        have hgt : ∀ j, i < j → j ≤ k → c ≤ A j := by
          intro j hj hjk
          by_contra hlt
          exact Nat.findGreatest_is_greatest (P := P) hj hjk ⟨by omega, hjk, by omega⟩
        have hBi : B i ≤ c :=
          timeArrow_end_le xs hR (hT.arrow i hi1 hik) hAi
        -- the vertex `u_{B i}` equals `u_c`
        have hconn : ∃ e, c ≤ e ∧ e ≤ xs.length ∧ uAt xs (B i) = uAt xs e := by
          by_cases hik' : i < k
          · refine ⟨A (i + 1), hgt (i + 1) (by omega) (by omega), ?_, hT.link i hik'⟩
            have := hT.lt (i := i + 1) (by omega) (by omega)
            omega
          · have hik'' : i = k := by omega
            refine ⟨xs.length, hc, le_rfl, ?_⟩
            rw [hik'', hBk]; rfl
        obtain ⟨e, hce, hexs, hBe⟩ := hconn
        obtain ⟨l1, l2⟩ := uAt_level xs (by omega : B i ≤ e) hexs hBe
        have l3 := hL (B i) hBi
        have l4 := l2 c hBi hce
        have hLeq : Lpos xs (B i) = Lpos xs c := by omega
        have hBc : uAt xs (B i) = uAt xs c :=
          uAt_of_level xs hBi hc hLeq fun r hr1 hr2 => l2 r hr1 (by omega)
        have hB0u : uAt xs (B 0) = uAt xs c := by rw [hB0]; exact hp0u
        have := hT.simple i 0 hik (by omega) (hBc.trans hB0u.symm)
        omega
      -- hence every dart of the path lies in the window `E_{c,|xs|}`
      have hW : ∀ x ∈ pathDarts p, InWindow c xs.length x (tpair xs x) := by
        intro x hx
        have hmem : tpair xs x ∈ (pathDarts p).map (tpair xs) := List.mem_map_of_mem hx
        rw [hD] at hmem
        obtain ⟨i, hi, he⟩ := List.mem_map.1 hmem
        have hi' := List.mem_range.1 hi
        have hAi := hA (i + 1) (by omega) (by omega)
        have hlt := hT.lt (i := i + 1) (by omega) (by omega)
        have h1 : (tpair xs x).1 = A (i + 1) := by rw [← he]
        have h2 : (tpair xs x).2 = B (i + 1) := by rw [← he]
        refine ⟨?_, by rw [h2]; exact hlt.2⟩
        cases x with
        | inl d => exact h1 ▸ hAi
        | inr a =>
          change c < (tpair xs (Sum.inr a)).1
          by_contra hne
          have heq : (tpair xs (Sum.inr a)).1 = c := by omega
          rcases dart_kind (mem_orientation_of_mem_pathDarts p hx) with ⟨h, -⟩ | ⟨-, hge, he2⟩
          · simp [isBlack] at h
          · rw [heq] at hge he2
            have h5 := Rw_succ xs he2
            have h6 := hR (c - 1) (by omega)
            rw [show c - 1 + 1 = c by omega] at h5
            simp [Step.vec] at h5
            omega
      obtain ⟨t0, ht0, hw, hq⟩ :=
        path_down_win xs hc p hW 0 (Nat.zero_le _) rfl (uVtx (xs.drop c) 0) rfl
      obtain ⟨q, hq⟩ := hq (uVtx (xs.drop c) (xs.drop c).length)
        ((uIdx_drop_iff' xs (by omega) (by omega)).2 (by rw [hct]; exact hw))
      calc DirectedDistances.sdp (uVtx (xs.drop c) 0) (uVtx (xs.drop c) (xs.drop c).length)
          ≤ q.length := DirectedDistances.sdp_le_length q
        _ = p.length := by exact_mod_cast hq
        _ = _ := hp

end DirectedUST.Internal
