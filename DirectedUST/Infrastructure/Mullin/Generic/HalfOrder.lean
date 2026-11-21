module

public import DirectedUST.Infrastructure.Mullin.Generic.BaOrder

/-!
# The half edges occur in the contour in the reverse order of `halves` (packet C2-C, part 5)

The states of the contour whose face is the external face `F∞ = fc c1` are met in the order
`z_0, z_1, …` (`z_t = α x_t`) with `φ z_{s+1} = z_s` (`next_F`): a tree step stays in `F∞`, a
non-tree step crosses an edge and the contour comes back to `F∞` only after the matching second
crossing (non-crossing, `ntpair_cross`).  Hence the `s`-th such state satisfies
`φ^{s+1} z_s = c1` (`chain_F`), and the half edges, which lie on `restSeg`, are met in the order
opposite to `restSeg` (`contour_filter_half`).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST Equiv

variable {D : Type} [DecidableEq D] {m : MData D}

open Classical in
/-- The number of earlier states of the contour lying in the external face. -/
noncomputable def cntF (h : m.IsMullin) (t : ℕ) : ℕ :=
  ((Finset.range t).filter fun s => wf h s = fc h m.c1).card

theorem next_F (h : m.IsMullin) {t0 t : ℕ} (ht0t : t0 < t) (htn : t < m.contour.length)
    (h0 : wf h t0 = fc h m.c1) (hT : wf h t = fc h m.c1)
    (hmid : ∀ s, t0 < s → s < t → wf h s ≠ fc h m.c1) :
    m.phi (m.alp (ctrX m t)) = m.alp (ctrX m t0) := by
  have hx := ctrX_mem h t0
  have hax := h.alp_mem hx
  by_cases hA : t = t0 + 1
  · subst hA
    by_cases htree : m.tree (ctrX m t0) = true
    · rw [ctrX_succ_tree h htree]
      exact phi_alp_sigInv h hax
    · have ht2 : m.tree (ctrX m t0) = false := by simpa using htree
      rw [ctrX_succ_nt h ht2]
      have hα : m.alp (ctrX m t0) = ctrX m t0 := by
        by_contra hne
        have hS := ntS_of_nt h hx ht2 hne
        have hS' := alp_mem_ntS h hS
        have := (dual_facts h).2.1 _ hS'
        rw [h.alp_alp hx] at this
        apply this
        rw [wf_succ_nt h ht2] at hT
        have h0' : fc h (m.alp (ctrX m t0)) = fc h m.c1 := h0
        rw [h0', hT]
      rw [phi_alp_sigInv h hx, hα]
  · -- the step leaves `F∞` through a non-tree edge
    have hmid1 := hmid (t0 + 1) (by omega) (by omega)
    have hne : m.tree (ctrX m t0) = false ∧ m.alp (ctrX m t0) ≠ ctrX m t0 := by
      by_contra hcon
      exact hmid1 (by rw [← wf_E_nonnt h hcon]; exact h0)
    obtain ⟨ht2, hne⟩ := hne
    have hS := ntS_of_nt h hx ht2 hne
    have hax' : m.alp (ctrX m t0) ∈ m.contour := by
      rw [IsMullin.mem_contour_iff h hax]
      intro hmem
      obtain ⟨b, hb, e⟩ := List.mem_map.1 hmem
      have hbd := h.baSeg_subset_dom hb
      have : b = ctrX m t0 := h.permOn_alp.2 _ hbd _ hx e
      have := h.tree_baSeg b hb
      rw [‹b = ctrX m t0›, ht2] at this
      exact absurd this (by simp)
    obtain ⟨t', ht'⟩ := List.mem_iff_getElem?.1 hax'
    obtain ⟨ht'n, hxt'⟩ := (contour_eq_some h).1 ht'
    have hta : m.tree (m.alp (ctrX m t0)) = false := (Recon.tree_alp m h hx).trans ht2
    have hne' : m.alp (m.alp (ctrX m t0)) ≠ m.alp (ctrX m t0) := by
      rw [h.alp_alp hx]; exact fun e => hne e.symm
    have ht0n : t0 < m.contour.length := by omega
    have hcx : m.contour[t0]? = some (ctrX m t0) := (contour_eq_some h).2 ⟨ht0n, rfl⟩
    have ht'0 : t' ≠ t0 := by
      rintro rfl; exact hne hxt'.symm
    rcases lt_or_gt_of_ne ht'0 with hlt | hgt
    · exfalso
      have hp : NTPair m t' t0 := ⟨hlt, m.alp (ctrX m t0), ht', by
        rw [h.alp_alp hx]; exact hcx, hta, hne'⟩
      have := (ntpair_cross h hp).1 t0 hlt le_rfl
      rw [wf_zero] at this
      exact this h0
    · have hp : NTPair m t0 t' := ⟨hgt, ctrX m t0, hcx, ht', ht2, hne⟩
      obtain ⟨hin, hret⟩ := ntpair_cross h hp
      rw [wf_zero] at hin
      have htt' : t' < t := by
        by_contra hcon
        exact hin t (by omega) (by omega) hT
      have heq : t = t' + 1 := by
        by_contra hcon
        have := hmid (t' + 1) (by omega) (by omega)
        apply this
        rw [hret]; exact h0
      subst heq
      rw [ctrX_succ_nt h (by rw [hxt']; exact hta), hxt']
      exact phi_alp_sigInv h hax

theorem cntF_succ (h : m.IsMullin) {t0 t : ℕ} (ht0t : t0 < t) (h0 : wf h t0 = fc h m.c1)
    (hmid : ∀ s, t0 < s → s < t → wf h s ≠ fc h m.c1) : cntF h t = cntF h t0 + 1 := by
  classical
  unfold cntF
  have : (Finset.range t).filter (fun s => wf h s = fc h m.c1) =
      insert t0 ((Finset.range t0).filter fun s => wf h s = fc h m.c1) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hs, hF⟩
      by_cases hst : s ≤ t0
      · rcases eq_or_lt_of_le hst with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, hF⟩
      · exact absurd hF (hmid s (by omega) hs)
    · rintro (rfl | ⟨hs, hF⟩)
      · exact ⟨ht0t, h0⟩
      · exact ⟨by omega, hF⟩
  rw [this, Finset.card_insert_of_notMem (by simp)]

theorem chain_F (h : m.IsMullin) : ∀ t, t < m.contour.length → wf h t = fc h m.c1 →
    m.phi^[cntF h t + 1] (m.alp (ctrX m t)) = m.c1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro htn hF
    by_cases ht0 : t = 0
    · subst ht0
      have : cntF h 0 = 0 := by simp [cntF]
      rw [this]
      simp only [zero_add, Function.iterate_one, ctrX_zero]
      exact phi_alp_sigInv h h.c1_mem
    · classical
      have hne : ((Finset.range t).filter fun s => wf h s = fc h m.c1).Nonempty :=
        ⟨0, by simp [Finset.mem_filter, wf_zero]; omega⟩
      set t0 := ((Finset.range t).filter fun s => wf h s = fc h m.c1).max' hne with ht0def
      have ht0mem := Finset.max'_mem _ hne
      rw [← ht0def, Finset.mem_filter, Finset.mem_range] at ht0mem
      have hmid : ∀ s, t0 < s → s < t → wf h s ≠ fc h m.c1 := by
        intro s hs1 hs2 hs3
        have : s ∈ (Finset.range t).filter fun s => wf h s = fc h m.c1 :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 hs2, hs3⟩
        have := Finset.le_max' _ s this
        omega
      have hnext := next_F h ht0mem.1 htn ht0mem.2 hF hmid
      have ih0 := ih t0 ht0mem.1 (by omega) ht0mem.2
      rw [cntF_succ h ht0mem.1 ht0mem.2 hmid, show cntF h t0 + 1 + 1 = (cntF h t0 + 1) + 1 by rfl,
        Function.iterate_succ_apply, hnext]
      exact ih0

theorem cntF_mono (h : m.IsMullin) {p q : ℕ} (hpq : p < q) (hp : wf h p = fc h m.c1) :
    cntF h p + 1 ≤ cntF h q := by
  classical
  unfold cntF
  have : insert p ((Finset.range p).filter fun s => wf h s = fc h m.c1) ⊆
      (Finset.range q).filter fun s => wf h s = fc h m.c1 := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hs ⊢
    rcases hs with rfl | ⟨hs, hF⟩
    · exact ⟨hpq, hp⟩
    · exact ⟨by omega, hF⟩
  have h2 := Finset.card_le_card this
  rwa [Finset.card_insert_of_notMem (by simp)] at h2

theorem cntF_le (h : m.IsMullin) {P : ℕ} (hP : P = Function.minimalPeriod m.phi m.c1) {q : ℕ}
    (hqn : q < m.contour.length) (hq : wf h q = fc h m.c1) : cntF h q + 1 ≤ P := by
  classical
  have hT : cntF h q + 1 =
      ((Finset.range (q + 1)).filter fun s => wf h s = fc h m.c1).card := by
    unfold cntF
    have : (Finset.range (q + 1)).filter (fun s => wf h s = fc h m.c1) =
        insert q ((Finset.range q).filter fun s => wf h s = fc h m.c1) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hs, hF⟩
        by_cases hsq : s = q
        · exact Or.inl hsq
        · exact Or.inr ⟨by omega, hF⟩
      · rintro (rfl | ⟨hs, hF⟩)
        · exact ⟨by omega, hq⟩
        · exact ⟨by omega, hF⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]
  rw [hT]
  let orb : Finset D := (Finset.range P).image fun k => m.phi^[k] m.c1
  have horb : orb.card ≤ P := by
    calc orb.card ≤ (Finset.range P).card := Finset.card_image_le
      _ = P := Finset.card_range P
  have hmaps : ∀ s ∈ (Finset.range (q + 1)).filter (fun s => wf h s = fc h m.c1),
      m.alp (ctrX m s) ∈ orb := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    have hz := h.alp_mem (ctrX_mem h s)
    have hF : fc h m.c1 = fc h (m.alp (ctrX m s)) := hs.2.symm
    obtain ⟨k, hk⟩ := (fc_eq_iff h h.c1_mem hz).1 hF
    simp only [orb, Finset.mem_image, Finset.mem_range]
    refine ⟨k % P, Nat.mod_lt _ (by
      rw [hP]; exact Function.minimalPeriod_pos_of_mem_periodicPts (by
        obtain ⟨p, hp0, -, hpfix⟩ := h.permOn_phi.exists_period h.c1_mem
        exact ⟨p, hp0, hpfix⟩)), ?_⟩
    rw [hP, Function.iterate_mod_minimalPeriod_eq]; exact hk
  have hinj : Set.InjOn (fun s => m.alp (ctrX m s))
      ↑((Finset.range (q + 1)).filter (fun s => wf h s = fc h m.c1)) := by
    intro s hs s' hs' hss
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs hs'
    have := h.permOn_alp.2 _ (ctrX_mem h s) _ (ctrX_mem h s') hss
    exact ctrX_inj h (by omega) (by omega) this
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  omega

theorem half_mem_contour (h : m.IsMullin) {y : D} (hy : y ∈ m.dom) (hα : m.alp y = y) :
    y ∈ m.contour := by
  rw [IsMullin.mem_contour_iff h hy]
  intro hmem
  obtain ⟨b, hb, e⟩ := List.mem_map.1 hmem
  have hbd := h.baSeg_subset_dom hb
  have h1 : m.alp b = b := by
    have hby : b = y := by
      calc b = m.alp (m.alp b) := (h.alp_alp hbd).symm
        _ = m.alp y := by rw [e]
        _ = y := hα
    rw [e]; exact hby.symm
  exact h.alp_ne_of_tree hbd (h.tree_baSeg b hb) h1

theorem half_pos_lt (h : m.IsMullin) {L R P : ℕ} (hc2 : m.c2 = m.phi^[L] m.c1) (hLR : L + R = P)
    (hP : P = Function.minimalPeriod m.phi m.c1) (_hPfix : m.phi^[P] m.c1 = m.c1)
    {a a' : ℕ} (haa : a < a') (ha' : a' < R)
    (hα : m.alp (m.phi^[a] m.c2) = m.phi^[a] m.c2)
    (hα' : m.alp (m.phi^[a'] m.c2) = m.phi^[a'] m.c2) {q q' : ℕ} (hq : q < m.contour.length)
    (hq' : q' < m.contour.length) (eq : ctrX m q = m.phi^[a] m.c2)
    (eq' : ctrX m q' = m.phi^[a'] m.c2) : q' < q := by
  have hmin : ∀ n, m.phi^[n] m.c1 = m.c1 ↔ P ∣ n := fun n => by
    rw [hP]; exact Function.isPeriodicPt_iff_minimalPeriod_dvd
  have key : ∀ {a q : ℕ}, a < R → m.alp (m.phi^[a] m.c2) = m.phi^[a] m.c2 →
      q < m.contour.length → ctrX m q = m.phi^[a] m.c2 → cntF h q + 1 + (a + L) = P := by
    intro a q ha hα hq eq
    have hyd : m.phi^[a] m.c2 ∈ m.dom := h.permOn_phi.iterate_mem (by
      rw [hc2]; exact h.permOn_phi.iterate_mem h.c1_mem L) a
    have hy1 : m.phi^[a] m.c2 = m.phi^[a + L] m.c1 := by
      rw [hc2, ← Function.iterate_add_apply]
    have hF : wf h q = fc h m.c1 := by
      unfold wf
      rw [eq, hα]
      exact ((fc_eq_iff h h.c1_mem hyd).2 ⟨a + L, hy1.symm⟩).symm
    have hch := chain_F h q hq hF
    rw [eq, hα] at hch
    have hle := cntF_le h hP hq hF
    have hdiv : P ∣ cntF h q + 1 + (a + L) := by
      rw [← hmin, Function.iterate_add_apply, ← hy1]; exact hch
    obtain ⟨c, hc⟩ := hdiv
    rcases c with _ | _ | c
    · omega
    · omega
    · have : P * 2 ≤ P * (c + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  have k1 := key (by omega) hα hq eq
  have k2 := key ha' hα' hq' eq'
  by_contra hcon
  have hqq : q ≤ q' := by omega
  rcases eq_or_lt_of_le hqq with e | e
  · subst e; omega
  · have hF : wf h q = fc h m.c1 := by
      have hyd : m.phi^[a] m.c2 ∈ m.dom := h.permOn_phi.iterate_mem (by
        rw [hc2]; exact h.permOn_phi.iterate_mem h.c1_mem L) a
      unfold wf
      rw [eq, hα]
      exact ((fc_eq_iff h h.c1_mem hyd).2 ⟨a + L, by
        rw [hc2, ← Function.iterate_add_apply]⟩).symm
    have := cntF_mono h e hF
    omega

theorem contour_filter_half (h : m.IsMullin) :
    m.contour.filter (fun x => decide (m.alp x = x)) = m.halves.reverse := by
  obtain ⟨L, R, P, -, -, hrest, hc2, hR0, hLR, hP, hPpos, hPN, hPfix, hRlen⟩ :=
    outer_face_spec h
  have hc2d : m.c2 ∈ m.dom := h.c2_mem
  have hrd : ∀ j, m.phi^[j] m.c2 ∈ m.dom := fun j => h.permOn_phi.iterate_mem hc2d j
  have hrestmem : ∀ a, a ∈ m.restSeg → a ∈ m.dom := by
    intro a ha
    rw [hrest] at ha
    obtain ⟨j, -, rfl⟩ := mem_iterList.1 ha
    exact hrd j
  have hri : ∀ i (hi : i < m.restSeg.length), m.restSeg[i] = m.phi^[i] m.c2 := by
    intro i hi
    have := getElem?_iterList m.phi R m.c2 i
    rw [← hrest, List.getElem?_eq_getElem hi] at this
    have hiR : i < R := by omega
    simpa [hiR] using this
  refine filter_eq_of_idx_order (IsMullin.contour_nodup h) (fun x => m.alp x = x) (fun a => ?_) ?_
  · rw [List.mem_reverse]
    unfold MData.halves
    rw [List.mem_filter]
    constructor
    · rintro ⟨ha, hα⟩
      have hα' : m.alp a = a := by simpa using hα
      exact ⟨half_mem_contour h (hrestmem a ha) hα', hα'⟩
    · rintro ⟨ha, hα⟩
      exact ⟨Recon.mu_half m h a (IsMullin.contour_subset_dom h ha) hα, by simpa using hα⟩
  · rw [List.pairwise_reverse]
    unfold MData.halves
    rw [List.pairwise_filter, List.pairwise_iff_getElem]
    intro i j hi hj hij hu hv
    have hα : m.alp m.restSeg[i] = m.restSeg[i] := by simpa using hu
    have hα' : m.alp m.restSeg[j] = m.restSeg[j] := by simpa using hv
    rw [hri i hi] at hα ⊢
    rw [hri j hj] at hα' ⊢
    have hiR : i < R := by omega
    have hjR : j < R := by omega
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 (half_mem_contour h (hrd i) hα)
    obtain ⟨q', hq'⟩ := List.mem_iff_getElem?.1 (half_mem_contour h (hrd j) hα')
    rw [idxOf_eq_of_pos (IsMullin.contour_nodup h) hq,
      idxOf_eq_of_pos (IsMullin.contour_nodup h) hq']
    exact half_pos_lt h hc2 hLR hP hPfix hij hjR hα hα' ((contour_eq_some h).1 hq).1
      ((contour_eq_some h).1 hq').1 ((contour_eq_some h).1 hq).2 ((contour_eq_some h).1 hq').2

end DirectedUST.Mullin
