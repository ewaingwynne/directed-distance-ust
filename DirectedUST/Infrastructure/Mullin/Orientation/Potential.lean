module

public import DirectedUST.Infrastructure.Mullin.Orientation.TreeCut

/-!
# The parity potential on the faces (packet TP1, part 3)

`potQ m C t` counts (mod 2) the crossings, before the contour time `t`, of the non-tree edges
of the cycle `C`.  Because the dual graph is a tree and the contour walk `wf` on it crosses each
dual edge exactly twice, `potQ` only depends on the face `wf t` (`potQ_eq_of_wf`); this defines
the potential `pot h C : Fc h → ZMod 2`.  The tree cut lemma (`tpair_wsum`, `ba_wsum`) gives the
key identity `pot_edge`: across every edge, the potential jumps exactly when the edge lies on `C`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST SimpleGraph

variable {D : Type} [DecidableEq D] {m : MData D}

/-- the parity of the crossings of non-tree edges of `C` before the time `t` -/
noncomputable def potQ (m : MData D) (C : List D) (t : ℕ) : ZMod 2 :=
  (C.map fun x => if x ∈ ntS m then cind (p1 m x < t) + cind (p2 m x < t) else 0).sum

omit [DecidableEq D] in
theorem cind_or_of_not_and {P Q : Prop} (h : ¬ (P ∧ Q)) : cind P + cind Q = cind (P ∨ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all [cind_pos, cind_neg]

omit [DecidableEq D] in
theorem cind_lt_add {p a b : ℕ} (hab : a ≤ b) :
    cind (p < b) = cind (p < a) + cind (a ≤ p ∧ p < b) := by
  by_cases h1 : p < a
  · simp [cind_pos, cind_neg, h1, show p < b by omega]
  · by_cases h2 : p < b
    · simp [cind_pos, cind_neg, h1, h2, show a ≤ p by omega]
    · simp [cind_neg, h1, h2]

theorem potQ_diff (m : MData D) (C : List D) {a b : ℕ} (hab : a ≤ b) :
    potQ m C b = potQ m C a + wsum m C a b := by
  unfold potQ wsum wcross
  rw [← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  by_cases hx : x ∈ ntS m
  · simp only [hx, ite_true]
    rw [cind_lt_add hab (p := p1 m x), cind_lt_add hab (p := p2 m x)]
    revert hab; generalize cind (p1 m x < a) = u; generalize cind (p2 m x < a) = v
    intro _
    generalize cind (a ≤ p1 m x ∧ p1 m x < b) = r1
    generalize cind (a ≤ p2 m x ∧ p2 m x < b) = r2
    revert u v r1 r2; decide
  · simp [hx]

theorem potQ_zero (m : MData D) (C : List D) : potQ m C 0 = 0 := by
  unfold potQ
  rw [List.map_congr_left (g := fun _ => 0)]
  · simp
  · intro x _
    by_cases hx : x ∈ ntS m <;> simp [hx, cind_neg]

/-- the window `[t, t+1)` contains exactly the crossing at the time `t` -/
theorem wsum_single (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) {t : ℕ}
    (ht : t < m.contour.length) :
    wsum m C t (t + 1) = if ctrX m t ∈ ntS m then cind (OnC m C (ctrX m t)) else 0 := by
  set z := ctrX m t with hz
  by_cases hzS : z ∈ ntS m
  · simp only [hzS, ite_true]
    have hzd := (mem_ntS.1 hzS).1
    have hne := (mem_ntS.1 hzS).2.2
    have hpt : ∀ x ∈ C, (if x ∈ ntS m then wcross m x t (t + 1) else 0) =
        cind (x = z ∨ x = m.alp z) := by
      intro x _
      by_cases hx : x ∈ ntS m
      · obtain ⟨c1, c2, e1, e2, -⟩ := nt_pos h hx
        have i1 : (t ≤ p1 m x ∧ p1 m x < t + 1) ↔ x = z := by
          constructor
          · intro ⟨a, b⟩
            have : p1 m x = t := by omega
            rw [← e1, this]
          · intro e
            have := ctrX_inj h c1 ht (by rw [e1, e])
            omega
        have i2 : (t ≤ p2 m x ∧ p2 m x < t + 1) ↔ x = m.alp z := by
          constructor
          · intro ⟨a, b⟩
            have : p2 m x = t := by omega
            have e3 : m.alp x = z := by rw [← e2, this]
            rw [← e3, h.alp_alp (mem_ntS.1 hx).1]
          · intro e
            have e3 : m.alp x = z := by rw [e, h.alp_alp hzd]
            have := ctrX_inj h c2 ht (by rw [e2, e3])
            omega
        simp only [hx, ite_true, wcross, i1, i2]
        exact cind_or_of_not_and (fun ⟨a, b⟩ => hne (b.symm.trans a))
      · have : ¬ (x = z ∨ x = m.alp z) := by
          rintro (rfl | rfl)
          · exact hx hzS
          · exact hx (alp_mem_ntS h hzS)
        simp [hx, cind_neg this]
    unfold wsum
    rw [List.map_congr_left hpt]
    exact sum_cind_edge hC.nodup (fun x hx => hC.alp_not_mem hx) hne
  · simp only [hzS, ite_false]
    unfold wsum
    rw [List.map_congr_left (g := fun _ => 0)]
    · simp
    · intro x _
      by_cases hx : x ∈ ntS m
      · obtain ⟨c1, c2, e1, e2, -⟩ := nt_pos h hx
        have i1 : ¬ (t ≤ p1 m x ∧ p1 m x < t + 1) := by
          rintro ⟨a, b⟩
          have : p1 m x = t := by omega
          rw [this] at e1
          exact hzS (hz ▸ e1 ▸ hx)
        have i2 : ¬ (t ≤ p2 m x ∧ p2 m x < t + 1) := by
          rintro ⟨a, b⟩
          have : p2 m x = t := by omega
          rw [this] at e2
          exact hzS (hz ▸ e2 ▸ alp_mem_ntS h hx)
        simp only [hx, ite_true, wcross, cind_neg i1, cind_neg i2, add_zero]
      · simp [hx]

theorem potQ_succ (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) {t : ℕ}
    (ht : t < m.contour.length) :
    potQ m C (t + 1) = potQ m C t + if ctrX m t ∈ ntS m then cind (OnC m C (ctrX m t)) else 0 := by
  rw [potQ_diff m C (Nat.le_succ t), wsum_single h hC ht]

/-! ### Well-definedness on faces -/

theorem exists_wf (h : m.IsMullin) (f : Fc h) : ∃ t, t < m.contour.length ∧ wf h t = f := by
  induction f using Quotient.ind with
  | _ a =>
    have hfa : (Quotient.mk _ a : Fc h) = fc h a.1 := by simp [fc, a.2]
    rw [hfa]
    by_cases hc : m.alp a.1 ∈ m.contour
    · obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hc
      obtain ⟨hlt, hx⟩ := (contour_eq_some h).1 ht
      exact ⟨t, hlt, by unfold wf; rw [hx, h.alp_alp a.2]⟩
    · have hmem := (IsMullin.mem_contour_iff h (h.alp_mem a.2)).not.1 hc
      simp only [not_not, List.mem_map] at hmem
      obtain ⟨b, hb, hba⟩ := hmem
      have hbd := h.baSeg_subset_dom hb
      have hab : a.1 = b := by
        have := congrArg m.alp hba
        rw [h.alp_alp hbd, h.alp_alp a.2] at this
        exact this.symm
      refine ⟨0, List.length_pos_iff.2 (Recon.contour_ne_nil m), ?_⟩
      rw [wf_zero, hab, fc_ba h hb]

/-- A dual closed sub-walk crosses every non-tree edge an even number of times. -/
theorem cross_win (h : m.IsMullin) {s t : ℕ} (hst : s ≤ t) (htk : t ≤ m.contour.length)
    (hw : wf h s = wf h t) {z : D} (hz : z ∈ ntS m) (h1 : s ≤ p1 m z ∧ p1 m z < t) :
    s ≤ p2 m z ∧ p2 m z < t := by
  by_contra hq
  obtain ⟨c1, c2, e1, e2, -⟩ := nt_pos h hz
  obtain ⟨hzd, hzt, hzne⟩ := mem_ntS.1 hz
  have hp1 := e1 ▸ hzt
  have hG := (dual_facts h).1.isAcyclic
  let w' : ℕ → Fc h := fun r => wf h (s + r)
  have hstep : ∀ r < t - s, w' r = w' (r + 1) ∨ (dualGraph h).Adj (w' r) (w' (r + 1)) :=
    fun r _ => dual_step' h
  have hps : p1 m z - s < t - s := by omega
  have e1' : s + (p1 m z - s) = p1 m z := by omega
  have hadj : (dualGraph h).Adj (w' (p1 m z - s)) (w' (p1 m z - s + 1)) := by
    change (dualGraph h).Adj (wf h (s + (p1 m z - s))) (wf h (s + (p1 m z - s) + 1))
    rw [e1']
    exact dual_adj h (by rw [e1]; exact hzt) (by rw [e1]; exact hzne)
  have hE : s(w' (p1 m z - s), w' (p1 m z - s + 1)) = s(wf h (p1 m z), wf h (p1 m z + 1)) := by
    change s(wf h (s + (p1 m z - s)), wf h (s + (p1 m z - s) + 1)) = _
    rw [e1']
  have hother : ∀ r, r < t - s → s(w' r, w' (r + 1)) =
      s(w' (p1 m z - s), w' (p1 m z - s + 1)) → r = p1 m z - s := by
    intro r hr hrE
    rw [hE] at hrE
    have hrk : s + r < m.contour.length := by omega
    have := dual_E_eq h hrk (by rw [e1]; exact hzt) (by rw [e1]; exact hzne) hrE
    rw [e1] at this
    rcases this with e | e
    · have := ctrX_inj h hrk c1 (e.trans e1.symm)
      omega
    · exfalso
      have := ctrX_inj h hrk c2 (e.trans e2.symm)
      apply hq
      omega
  obtain ⟨-, hB, hC⟩ := one_cross hG (w := w') (n := t - s) hstep hps hadj hother
  have := hB (t - s) (by omega) le_rfl
  have e3 : w' (t - s) = w' 0 := by
    change wf h (s + (t - s)) = wf h (s + 0)
    rw [show s + (t - s) = t by omega, Nat.add_zero, hw]
  rw [e3] at this
  have e4 : s(w' (p1 m z - s), w' (p1 m z - s + 1)) = s(w' (p1 m z - s), w' (p1 m z - s + 1)) := rfl
  exact hC (rch_symm this)

theorem wcross_eq_zero (h : m.IsMullin) {s t : ℕ} (hst : s ≤ t) (htk : t ≤ m.contour.length)
    (hw : wf h s = wf h t) {x : D} (hx : x ∈ ntS m) : wcross m x s t = 0 := by
  unfold wcross
  rw [cind_add_eq_zero_iff]
  constructor
  · exact cross_win h hst htk hw hx
  · intro h2
    have := cross_win h hst htk hw (alp_mem_ntS h hx) h2
    rwa [p2_alp h (mem_ntS.1 hx).1] at this

theorem wsum_eq_zero (h : m.IsMullin) (C : List D) {s t : ℕ} (hst : s ≤ t)
    (htk : t ≤ m.contour.length) (hw : wf h s = wf h t) : wsum m C s t = 0 := by
  unfold wsum
  rw [List.map_congr_left (g := fun _ => 0)]
  · simp
  · intro x _
    by_cases hx : x ∈ ntS m
    · simp [hx, wcross_eq_zero h hst htk hw hx]
    · simp [hx]

theorem potQ_eq_of_wf (h : m.IsMullin) (C : List D) {s t : ℕ} (hs : s ≤ m.contour.length)
    (ht : t ≤ m.contour.length) (hw : wf h s = wf h t) : potQ m C s = potQ m C t := by
  rcases le_total s t with hst | hts
  · rw [potQ_diff m C hst, wsum_eq_zero h C hst ht hw, add_zero]
  · rw [potQ_diff m C hts, wsum_eq_zero h C hts hs hw.symm, add_zero]

/-- **The potential**: `π_C f = potQ (t)` for any time `t` with `wf t = f`. -/
noncomputable def pot (h : m.IsMullin) (C : List D) (f : Fc h) : ZMod 2 :=
  potQ m C (Classical.choose (exists_wf h f))

theorem pot_wf (h : m.IsMullin) (C : List D) {t : ℕ} (ht : t ≤ m.contour.length) :
    pot h C (wf h t) = potQ m C t := by
  obtain ⟨hlt, hw⟩ := Classical.choose_spec (exists_wf h (wf h t))
  exact potQ_eq_of_wf h C hlt.le ht hw


/-! ### The potential jumps exactly across the edges of `C` -/

omit [DecidableEq D] in
theorem zmod2_cancel (a c : ZMod 2) : a + c + a = c := by revert a c; decide

theorem cind_onC_alp (h : m.IsMullin) (C : List D) {y : D} (hy : y ∈ m.dom) :
    cind (OnC m C (m.alp y)) = cind (OnC m C y) := by
  unfold OnC
  rw [h.alp_alp hy, or_comm]

/-- non-tree edges -/
theorem pot_nt (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) {x : D} (hx : x ∈ ntS m) :
    pot h C (fc h x) + pot h C (fc h (m.alp x)) = cind (OnC m C x) := by
  obtain ⟨c1, c2, e1, e2, hne⟩ := nt_pos h hx
  have ht : m.tree (ctrX m (p1 m x)) = false := by rw [e1]; exact (mem_ntS.1 hx).2.1
  have hwf1 : wf h (p1 m x + 1) = fc h x := by rw [wf_succ_nt h ht, e1]
  have hwf0 : wf h (p1 m x) = fc h (m.alp x) := by unfold wf; rw [e1]
  rw [← hwf1, ← hwf0, pot_wf h C (t := p1 m x + 1) (by omega), pot_wf h C c1.le,
    potQ_succ h hC c1, e1]
  simp only [hx, ite_true]
  exact zmod2_cancel _ _

/-- tree edges visited twice -/
theorem pot_tpair (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) {i j : ℕ}
    (hp : TPair m i j) :
    pot h C (fc h (ctrX m i)) + pot h C (fc h (m.alp (ctrX m i))) =
      cind (OnC m C (ctrX m i)) := by
  obtain ⟨hij, hjn, hit, hj, hxb, hab⟩ := tpair_data h hp
  have hw1 : wf h j = fc h (ctrX m i) := by
    unfold wf; rw [hj, h.alp_alp (ctrX_mem h i)]
  have hw2 : wf h (i + 1) = fc h (m.alp (ctrX m i)) := by
    rw [wf_succ_tree h hit]; rfl
  rw [← hw1, ← hw2, pot_wf h C hjn.le, pot_wf h C (by omega : i + 1 ≤ m.contour.length),
    potQ_diff m C (by omega : i + 1 ≤ j), tpair_wsum h hC hp]
  rw [add_comm (potQ m C (i + 1)), add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- darts of `ba`, visited once -/
theorem pot_ba (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) {p : ℕ}
    (hp : p < m.contour.length) (hb : ctrX m p ∈ m.baSeg) :
    pot h C (fc h (ctrX m p)) + pot h C (fc h (m.alp (ctrX m p))) =
      cind (OnC m C (ctrX m p)) := by
  have hw1 : wf h 0 = fc h (ctrX m p) := by rw [wf_zero, fc_ba h hb]
  have hw2 : wf h p = fc h (m.alp (ctrX m p)) := rfl
  rw [← hw1, ← hw2, pot_wf h C (Nat.zero_le _), pot_wf h C hp.le,
    potQ_diff m C (Nat.zero_le p), potQ_zero, ba_wsum h hC hp hb]
  simp

/-- **Across every edge, the potential jumps exactly when the edge lies on `C`.** -/
theorem pot_edge (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) {y : D}
    (hy : y ∈ m.dom) :
    pot h C (fc h y) + pot h C (fc h (m.alp y)) = cind (OnC m C y) := by
  by_cases hα : m.alp y = y
  · have hn : ¬ OnC m C y := by
      rintro (hh | hh)
      · exact (hC.mem_dom y hh).2 hα
      · rw [hα] at hh; exact (hC.mem_dom y hh).2 hα
    rw [cind_neg hn, hα]
    exact CharTwo.add_self_eq_zero _
  · by_cases ht : m.tree y = true
    · have hyd := hy
      -- tree edge
      have hcon : ∀ d, d ∈ m.dom → (d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp) :=
        fun d hd => IsMullin.mem_contour_iff h hd
      have hba := contour_filter_ba h
      have hnd := IsMullin.contour_nodup h
      by_cases hb : y ∈ m.baSeg
      · obtain ⟨hp, hpy⟩ := ctrX_idx h (Recon.ba_sub_contour hba y hb)
        have := pot_ba h hC hp (by rw [hpy]; exact hb)
        rwa [hpy] at this
      · by_cases hb' : m.alp y ∈ m.baSeg
        · obtain ⟨hp, hpy⟩ := ctrX_idx h (Recon.ba_sub_contour hba _ hb')
          have := pot_ba h hC hp (by rw [hpy]; exact hb')
          rw [hpy, h.alp_alp hy] at this
          rw [add_comm, ← cind_onC_alp h C hy]
          exact this
        · have hyc : y ∈ m.contour := by
            rw [hcon y hy]
            intro hmem
            obtain ⟨b, hbb, rfl⟩ := List.mem_map.1 hmem
            exact hb' (by rw [h.alp_alp (h.baSeg_subset_dom hbb)]; exact hbb)
          obtain ⟨hlt, hcx⟩ := ctrX_idx h hyc
          have hxi : m.contour[m.contour.idxOf y]? = some y := by
            rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
          obtain ⟨j, hj, -, hpair⟩ := Recon.tpair_partner h hnd hcon hba hxi hb ht
          rcases hpair with ⟨-, hp⟩ | ⟨-, hp⟩
          · have := pot_tpair h hC hp
            rwa [hcx] at this
          · have := pot_tpair h hC hp
            have hcj : ctrX m j = m.alp y := ((contour_eq_some h).1 hj).2
            rw [hcj, h.alp_alp hy] at this
            rw [add_comm, ← cind_onC_alp h C hy]
            exact this
    · have hnt : y ∈ ntS m := mem_ntS.2 ⟨hy, by simpa using ht, hα⟩
      exact pot_nt h hC hnt

end DirectedUST.Mullin
