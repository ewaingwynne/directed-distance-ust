module

public import DirectedUST.Internal.Lemma219.CutMullinSplit

/-!
# Sector chase and boundary arcs of the cut pieces (packet LG14, part 4)

* `baSeg_of_chain`, `restrict_boundary`: if the restricted face permutation moves `b 0, …, b (L-1)`
  one after the other, then `ba` of the restriction is that list and `c2` is on the orbit of `c1`.
* `IsCut.sigOn_alp_qd_right`: the right sector at an interior vertex of `P`: the first dart of the
  right set after `α̂ p_i` is `p_{i+1}`, i.e. `φ_R p_i = p_{i+1}`.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

variable {D : Type} [DecidableEq D]

section Chain

/-- the arc `ba` of a datum whose face permutation reaches `c2` from `c1` after exactly `L` steps
(`L` smaller than the number of darts, `c2` not met earlier) is the first `L` darts of the chain,
and `c2` is on the orbit of `c1` -/
theorem baSeg_of_chain {m : MData D} {L : ℕ} (hL : L < m.dom.length) (h1 : m.phi^[L] m.c1 = m.c2)
    (h2 : ∀ j < L, m.phi^[j] m.c1 ≠ m.c2) :
    m.baSeg = iterList m.phi L m.c1 ∧ m.c2 ∈ m.orbit m.phi m.c1 := by
  set st := iterList m.phi m.dom.length m.c1 with hst
  have hlen : st.length = m.dom.length := length_iterList _ _ _
  have hget : ∀ i (hi : i < st.length), st[i] = m.phi^[i] m.c1 := fun i hi => getElem_iterList _ _ _ i hi
  obtain ⟨hle, hall, hstop⟩ := takeWhile_length_spec (fun x => decide (x ≠ m.c2)) st
  set T := (st.takeWhile fun x => decide (x ≠ m.c2)).length with hT
  have hTL : T = L := by
    apply le_antisymm
    · by_contra hlt
      rw [not_le] at hlt
      have := hall L (by omega) hlt
      rw [hget L (by omega)] at this
      simp only [decide_eq_true_eq] at this
      exact this h1
    · by_contra hlt
      rw [not_le] at hlt
      have hTlt : T < st.length := by omega
      have := hstop hTlt
      rw [hget T hTlt] at this
      simp only [decide_eq_false_iff_not, ne_eq, not_not] at this
      exact h2 T hlt this
  refine ⟨?_, ?_⟩
  · change st.take T = iterList m.phi L m.c1
    rw [hTL]
    exact iterList_take _ hL.le _
  · unfold MData.orbit
    exact mem_iterList.2 ⟨L, hL, h1⟩

end Chain

section Sector

variable {m : MData D} {h : m.IsMullin} {P SL SR : List D} (hc : IsCut h P SL SR)
include hc

/-- **The right sector of an interior vertex of `P`:** the first dart of the right set after
`α̂ p_i` at the vertex `x_{i+1}` is the next dart `p_{i+1}` of `P`, so `φ_R p_i = p_{i+1}`. -/
theorem sigOn_alp_qd_right {i : ℕ} (hi : i + 1 < P.length) :
    sigOn m SR (m.alp (qd m P i)) = qd m P (i + 1) := by
  classical
  have hn : 0 < P.length := List.length_pos_iff.2 hc.ne
  set x0 := m.alp (qd m P i) with hx0
  have hqd : qd m P i ∈ m.dom := qd_dom hc.path (by omega)
  have hx0d : x0 ∈ m.dom := h.alp_mem hqd
  have hx0P : x0 ∉ P := hc.alp_P_not_mem (qd_mem m (by omega))
  have hx0R : x0 ∈ SR := (hc.memR _).2 ⟨hx0d, Or.inr (Or.inl (by
    rw [hx0, h.alp_alp hqd]; exact qd_mem m (by omega)))⟩
  have hx0L : x0 ∈ SL := (hc.memL _).2 ⟨hx0d, Or.inr (Or.inl (by
    rw [hx0, h.alp_alp hqd]; exact List.mem_append.2 (Or.inr (qd_mem m (by omega)))))⟩
  have hvx : vt h x0 = pv h P (i + 1) := (pv_succ h hc.path (by omega)).symm
  have hq1 : qd m P (i + 1) ∈ m.dom := qd_dom hc.path hi
  have hq1R : qd m P (i + 1) ∈ SR := (hc.memR _).2 ⟨hq1, Or.inl (qd_mem m hi)⟩
  have hex : ∃ k, 1 ≤ k ∧ m.sig^[k] x0 ∈ SR := by
    obtain ⟨p, hp0, -, hfix⟩ := h.permOn_sig.exists_period hx0d
    exact ⟨p, hp0, by rw [hfix]; exact hx0R⟩
  set k0 := Nat.find hex with hk0
  obtain ⟨hk01, hk0R⟩ := Nat.find_spec hex
  have hmin : ∀ j, 1 ≤ j → j < k0 → m.sig^[j] x0 ∉ SR := fun j hj1 hjk hjR =>
    Nat.find_min hex hjk ⟨hj1, hjR⟩
  have hitd : ∀ j, m.sig^[j] x0 ∈ m.dom := fun j => h.permOn_sig.iterate_mem hx0d j
  have hitv : ∀ j, vt h (m.sig^[j] x0) = pv h P (i + 1) := fun j => (vt_iterate_sig h hx0d j).trans hvx
  have hSLall : ∀ j, j ≤ k0 → m.sig^[j] x0 ∈ SL := by
    intro j
    induction j with
    | zero => intro _; exact hx0L
    | succ j ih =>
      intro hj
      have hjL := ih (by omega)
      have hjP : m.sig^[j] x0 ∉ P := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact hx0P
        · intro hP
          exact hmin j hj0 (by omega) ((hc.memR _).2 ⟨hitd j, Or.inl hP⟩)
      rcases glue_left_step h hc.path hc.ne hc.simple (hitd j) ((hc.memL _).1 hjL).2 hjP with
        hl | ⟨t, ht, e⟩
      · rw [Function.iterate_succ_apply']
        exact (hc.memL _).2 ⟨h.sig_mem (hitd j), hl⟩
      · exfalso
        have h1 : pv h P (i + 1) = pv h P P.length := by
          rw [← hitv j, e, vt_alp_bd, pv_last h hc.path hc.ne, ht]
        have := pv_inj h hc.ne hc.simple (by omega) le_rfl h1
        omega
  have hkL := hSLall k0 le_rfl
  obtain ⟨-, hkP⟩ := hc.inter_iff.1 ⟨hkL, hk0R⟩
  have hcase := onP_cases h hc.path hc.ne hc.simple (i := i + 1) (by omega) (hitv k0) hkP (hitd k0)
  have hfirst : m.sig^[k0] x0 = qd m P (i + 1) := by
    rcases hcase with ⟨-, e⟩ | ⟨-, e⟩
    · exact e
    · exfalso
      have hqx : m.sig^[k0] x0 = x0 := by rw [e]; simp [hx0]
      obtain ⟨k1, hk1⟩ := (vt_eq_iff h hx0d hq1).1 (hvx.trans (pv_lt h hi))
      have hper : Function.IsPeriodicPt m.sig k0 x0 := hqx
      have hk1' : m.sig^[k1 % k0] x0 = qd m P (i + 1) := by rw [hper.iterate_mod_apply]; exact hk1
      have hlt : k1 % k0 < k0 := Nat.mod_lt _ (by omega)
      have hne0 : k1 % k0 ≠ 0 := by
        intro h0
        rw [h0, Function.iterate_zero, id] at hk1'
        exact alp_qd_ne_qd h hc.path hc.ne hc.simple (by omega) hi hk1'
      exact hmin _ (by omega) hlt (hk1' ▸ hq1R)
  unfold sigOn
  rw [(firstOn_eq_some_iff h.permOn_sig (h.sig_mem hx0d)).2 ⟨hq1R, k0 - 1, ?_, ?_⟩]
  · rfl
  · rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hk01]; exact hfirst
  · intro j hj hjR
    rw [← Function.iterate_succ_apply] at hjR
    exact hmin (j.succ) (by omega) (by omega) hjR

end Sector

section Boundary

/-- **The boundary arc of a restriction.**  If the restricted face permutation moves the darts
`b 0, …, b (L - 1)` one after the other and `c2` is the image of the last one, then `ba` of the
restriction is `b 0, …, b (L - 1)` and `c2` is on the orbit of `c1 = b 0`. -/
theorem restrict_boundary (m : MData D) (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom)
    (hα : ∀ x ∈ S, m.alp x ∈ S) (tr : D → Bool) (v : ℕ) (b : ℕ → D) {L : ℕ}
    (hL1 : 1 ≤ L) (hbS : ∀ j < L, b j ∈ S) (hbinj : ∀ i < L, ∀ j < L, b i = b j → i = j)
    (hstep : ∀ j, j + 1 < L → sigOn m S (m.alp (b j)) = b (j + 1))
    (hc2 : ∀ j < L, b j ≠ sigOn m S (m.alp (b (L - 1)))) :
    (restrict m S tr (b 0) (sigOn m S (m.alp (b (L - 1)))) v).baSeg = (List.range L).map b ∧
      (sigOn m S (m.alp (b (L - 1)))) ∈
        (restrict m S tr (b 0) (sigOn m S (m.alp (b (L - 1)))) v).orbit
          (restrict m S tr (b 0) (sigOn m S (m.alp (b (L - 1)))) v).phi
          (restrict m S tr (b 0) (sigOn m S (m.alp (b (L - 1)))) v).c1 ∧
      L < S.length ∧
      (restrict m S tr (b 0) (sigOn m S (m.alp (b (L - 1)))) v).phi^[L] (b 0) =
        sigOn m S (m.alp (b (L - 1))) ∧
      ∀ j < L, (restrict m S tr (b 0) (sigOn m S (m.alp (b (L - 1)))) v).phi^[j] (b 0) ≠
        sigOn m S (m.alp (b (L - 1))) := by
  classical
  set c2 := sigOn m S (m.alp (b (L - 1))) with hc2d
  set m' := restrict m S tr (b 0) c2 v with hm'
  have hch : ∀ j, j < L → m'.phi^[j] m'.c1 = b j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega), hm', restrict_phi]
      exact hstep j hj
  have hlast : m'.phi^[L] m'.c1 = c2 := by
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [Function.iterate_succ_apply', hch L' (by omega), hm', restrict_phi]
    simp [hc2d]
  have hc2S : c2 ∈ S := sigOn_mem_aux hm.permOn_sig hS (hα _ (hbS _ (by omega)))
  have hlt : L < m'.dom.length := by
    have hnd' : ((List.range L).map b ++ [c2]).Nodup := by
      rw [List.nodup_append]
      refine ⟨?_, List.nodup_singleton _, ?_⟩
      · rw [List.nodup_map_iff_inj_on (List.nodup_range)]
        intro i hi j hj hij
        exact hbinj i (List.mem_range.1 hi) j (List.mem_range.1 hj) hij
      · intro x hx y hy hxy
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        rw [List.mem_singleton] at hy
        subst hy
        exact hc2 j (List.mem_range.1 hj) hxy
    have hsub : ((List.range L).map b ++ [c2]) ⊆ S := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact hbS j (List.mem_range.1 hj)
      · rw [List.mem_singleton] at hx; subst hx; exact hc2S
    have := (hnd'.subperm hsub).length_le
    simp at this
    show L < S.length
    omega
  obtain ⟨hba, horb⟩ := baSeg_of_chain (m := m') hlt hlast (fun j hj => by rw [hch j hj]; exact hc2 j hj)
  refine ⟨?_, horb, hlt, hlast, fun j hj e => hc2 j hj ((hch j hj).symm.trans e)⟩
  rw [hba, iterList_eq_map_range]
  apply List.map_congr_left
  intro j hj
  exact hch j (List.mem_range.1 hj)

end Boundary

end DirectedUST.Internal
