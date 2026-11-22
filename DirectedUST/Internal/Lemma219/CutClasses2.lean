module

public import DirectedUST.Internal.Lemma219.CutClasses

/-!
# The left geometry of a geodesic cut (packet LG16b, part 3)

Generic facts about the left restriction `m^L` of a geodesic cut `IsCut h P SL SR`:

* `IsCut.left_sector`, `IsCut.sigOn_left_qd`: the first left dart after `p_i` at its tail vertex is
  `α̂ p_{i-1}` (`i ≥ 1`) resp. the first dart `c¹` of `ba` (`i = 0`); the darts in between are
  right-only (the scan uses `glue_right_step`).
* `IsCut.left_orbit`: every other left dart at the `i`-th vertex of `P` is met by the orbit of
  `lStart i` strictly before `p_i`.
* `IsCut.sigOn_left_end`: at `x²` the first left dart after `α̂ b_{L-1}` is `α̂ p_{n-1}` (given that
  `σ α̂ b_{L-1}` is in the right set, which is the content of `sig_glue`).
* `restSeg_eq_iterList_of_chain`, `IsCut.left_ccwArc`: the counterclockwise boundary arc of the left
  restriction is `P` itself.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

variable {D : Type} [DecidableEq D] {m : MData D}

theorem sigOn_eq_iter (h : m.IsMullin) {S : List D} {z : D} (hz : z ∈ m.dom) {k : ℕ} (hk : 1 ≤ k)
    (hkS : m.sig^[k] z ∈ S) (hmin : ∀ t, 1 ≤ t → t < k → m.sig^[t] z ∉ S) :
    sigOn m S z = m.sig^[k] z := by
  unfold sigOn
  have : firstOn m S (m.sig z) = some (m.sig^[k] z) := by
    rw [firstOn_eq_some_iff h.permOn_sig (h.sig_mem hz)]
    refine ⟨hkS, k - 1, ?_, ?_⟩
    · rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
    · intro j hj hjS
      rw [← Function.iterate_succ_apply] at hjS
      exact hmin (j.succ) (by omega) (by omega) hjS
  rw [this]
  rfl

/-- the arc `restSeg` of a datum whose face permutation returns from `c2` to `c1` after exactly
`L` steps (`c1` not met in between) is the first `L` darts of the chain -/
theorem restSeg_eq_iterList_of_chain {M : MData D} {L : ℕ} (hL1 : 1 ≤ L) (hL : L ≤ M.dom.length)
    (h1 : M.phi^[L] M.c2 = M.c1) (h2 : ∀ j, 1 ≤ j → j < L → M.phi^[j] M.c2 ≠ M.c1) :
    M.restSeg = iterList M.phi L M.c2 := by
  set st := iterList M.phi (M.dom.length + 1) M.c2 with hst
  have hlen : st.length = M.dom.length + 1 := length_iterList _ _ _
  set d := (st.drop 1).take M.dom.length with hd
  have hdlen : d.length = M.dom.length := by
    rw [hd, List.length_take, List.length_drop, hlen]; omega
  have hget : ∀ j (hj : j < d.length), d[j] = M.phi^[j + 1] M.c2 := by
    intro j hj
    simp only [hd, hst, List.getElem_take, List.getElem_drop, getElem_iterList, Nat.add_comm]
  obtain ⟨hle, hall, hstop⟩ := takeWhile_length_spec (fun x => decide (x ≠ M.c1)) d
  set T := (d.takeWhile fun x => decide (x ≠ M.c1)).length with hT
  have hTL : T = L - 1 := by
    apply le_antisymm
    · by_contra hlt
      rw [not_le] at hlt
      have := hall (L - 1) (by omega) hlt
      rw [hget (L - 1) (by omega), Nat.sub_add_cancel hL1] at this
      simp only [decide_eq_true_eq] at this
      exact this h1
    · by_contra hlt
      rw [not_le] at hlt
      have hTlt : T < d.length := by omega
      have := hstop hTlt
      rw [hget T hTlt] at this
      simp only [decide_eq_false_iff_not, ne_eq, not_not] at this
      exact h2 (T + 1) (by omega) (by omega) this
  unfold MData.restSeg
  change st.take (T + 1) = _
  rw [hTL, Nat.sub_add_cancel hL1]
  exact iterList_take _ (by omega) _

namespace IsCut

variable {h : m.IsMullin} {P SL SR : List D} (hc : IsCut h P SL SR)
include hc

theorem bd_zero_mem_SL : bd m 0 ∈ SL := by
  have hpos := baSeg_length_pos h hc.path hc.simple hc.ne
  exact (hc.memL _).2 ⟨bd_mem_dom h 0, Or.inl (List.mem_append.2 (Or.inl (bd_mem_baSeg h hpos)))⟩

/-- after a dart of `P` (or a right-only dart), the darts of the orbit up to the next left dart
are right-only -/
theorem rOnly {x0 : D} (hbase : x0 ∈ P ∨ (x0 ∈ SR ∧ x0 ∉ SL)) {k : ℕ}
    (hmin : ∀ t, 1 ≤ t → t < k → m.sig^[t] x0 ∉ SL) :
    ∀ j, 1 ≤ j → j < k → m.sig^[j] x0 ∈ SR := by
  have hx0d : x0 ∈ m.dom := by
    rcases hbase with hx | hx
    · exact hc.P_sub_dom hx
    · exact hc.subR hx.1
  intro j
  induction j with
  | zero => intro h1; omega
  | succ j ih =>
    intro _ hjk
    have hd : m.sig^[j] x0 ∈ m.dom := h.permOn_sig.iterate_mem hx0d j
    have hstep : rightDartSet h P (m.sig (m.sig^[j] x0)) ∨
        (m.sig (m.sig^[j] x0) = bd m 0 ∧ bd m 0 ∉ P) := by
      refine glue_right_step h hc.path hc.ne hc.simple hd ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rcases hbase with hx | ⟨hxR, hxL⟩
        · exact Or.inl hx
        · refine Or.inr ⟨((hc.memR _).1 hxR).2, fun hl => hxL ((hc.memL _).2 ⟨hd, hl⟩)⟩
      · refine Or.inr ⟨((hc.memR _).1 (ih hj (by omega))).2, fun hl => hmin j hj (by omega) ?_⟩
        exact (hc.memL _).2 ⟨hd, hl⟩
    rw [show m.sig (m.sig^[j] x0) = m.sig^[j + 1] x0 from (Function.iterate_succ_apply' _ _ _).symm] at hstep
    have hd' : m.sig^[j + 1] x0 ∈ m.dom := h.permOn_sig.iterate_mem hx0d (j + 1)
    rcases hstep with hr | ⟨he, -⟩
    · exact (hc.memR _).2 ⟨hd', hr⟩
    · exfalso
      exact hmin (j + 1) (by omega) hjk (he ▸ hc.bd_zero_mem_SL)

/-- the last step before the first left dart -/
theorem rEnd {x0 : D} (hbase : x0 ∈ P ∨ (x0 ∈ SR ∧ x0 ∉ SL)) {k : ℕ} (hk : 1 ≤ k)
    (hmin : ∀ t, 1 ≤ t → t < k → m.sig^[t] x0 ∉ SL) :
    rightDartSet h P (m.sig^[k] x0) ∨ (m.sig^[k] x0 = bd m 0 ∧ bd m 0 ∉ P) := by
  have hx0d : x0 ∈ m.dom := by
    rcases hbase with hx | hx
    · exact hc.P_sub_dom hx
    · exact hc.subR hx.1
  have hd : m.sig^[k - 1] x0 ∈ m.dom := h.permOn_sig.iterate_mem hx0d _
  have hstep : rightDartSet h P (m.sig (m.sig^[k - 1] x0)) ∨
      (m.sig (m.sig^[k - 1] x0) = bd m 0 ∧ bd m 0 ∉ P) := by
    refine glue_right_step h hc.path hc.ne hc.simple hd ?_
    rcases Nat.eq_zero_or_pos (k - 1) with he | hj
    · rw [he]
      rcases hbase with hx | ⟨hxR, hxL⟩
      · exact Or.inl hx
      · exact Or.inr ⟨((hc.memR _).1 hxR).2, fun hl => hxL ((hc.memL _).2 ⟨hx0d, hl⟩)⟩
    · refine Or.inr ⟨((hc.memR _).1 (hc.rOnly hbase hmin (k - 1) hj (by omega))).2, fun hl => ?_⟩
      exact hmin (k - 1) hj (by omega) ((hc.memL _).2 ⟨hd, hl⟩)
  rwa [show m.sig (m.sig^[k - 1] x0) = m.sig^[k] x0 by
    rw [← Function.iterate_succ_apply' m.sig, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]] at hstep

theorem P_mem_SL {x : D} (hx : x ∈ P) : x ∈ SL :=
  (hc.memL _).2 ⟨hc.P_sub_dom hx, Or.inl (List.mem_append.2 (Or.inr hx))⟩

theorem alp_P_mem_SL {x : D} (hx : x ∈ P) : m.alp x ∈ SL :=
  (hc.memL _).2 ⟨h.alp_mem (hc.P_sub_dom hx), Or.inr (Or.inl (by
    rw [h.alp_alp (hc.P_sub_dom hx)]; exact List.mem_append.2 (Or.inr hx)))⟩

/-- the target of `σ_L` at the `i`-th dart of `P` -/
def lTgt (m : MData D) (P : List D) (i : ℕ) : D :=
  if i = 0 then bd m 0 else m.alp (qd m P (i - 1))

/-- **The left sector of the `i`-th dart of `P`.**  The first dart of the left set strictly after
`p_i` at its tail vertex is `α̂ p_{i-1}` (for `i ≥ 1`) resp. the first dart `c¹` of `ba` (`i = 0`);
all darts in between are right-only. -/
theorem left_sector {i : ℕ} (hi : i < P.length) :
    ∃ k0, 1 ≤ k0 ∧ (∀ t, 1 ≤ t → t < k0 → m.sig^[t] (qd m P i) ∉ SL) ∧
      m.sig^[k0] (qd m P i) = lTgt m P i := by
  classical
  have hqP : qd m P i ∈ P := qd_mem m hi
  have hx0d : qd m P i ∈ m.dom := qd_dom hc.path hi
  set x0 := qd m P i with hx0
  have hx0L : x0 ∈ SL := hc.P_mem_SL hqP
  have hex : ∃ k, 1 ≤ k ∧ m.sig^[k] x0 ∈ SL := by
    obtain ⟨p, hp0, -, hfix⟩ := h.permOn_sig.exists_period hx0d
    exact ⟨p, hp0, by rw [hfix]; exact hx0L⟩
  set k0 := Nat.find hex with hk0
  obtain ⟨hk01, hk0L⟩ := Nat.find_spec hex
  have hmin : ∀ t, 1 ≤ t → t < k0 → m.sig^[t] x0 ∉ SL := fun t ht1 htk htL =>
    Nat.find_min hex htk ⟨ht1, htL⟩
  refine ⟨k0, hk01, hmin, ?_⟩
  have hzd : m.sig^[k0] x0 ∈ m.dom := h.permOn_sig.iterate_mem hx0d k0
  have hvz : vt h (m.sig^[k0] x0) = pv h P i := (vt_iterate_sig h hx0d k0).trans (pv_lt h hi).symm
  have hstep : rightDartSet h P (m.sig (m.sig^[k0 - 1] x0)) ∨
      (m.sig (m.sig^[k0 - 1] x0) = bd m 0 ∧ bd m 0 ∉ P) := by
    have hd : m.sig^[k0 - 1] x0 ∈ m.dom := h.permOn_sig.iterate_mem hx0d _
    refine glue_right_step h hc.path hc.ne hc.simple hd ?_
    rcases Nat.eq_zero_or_pos (k0 - 1) with he | hj
    · rw [he]; exact Or.inl hqP
    · refine Or.inr ⟨((hc.memR _).1 (hc.rOnly (Or.inl hqP) hmin (k0 - 1) hj (by omega))).2, fun hl => ?_⟩
      exact hmin (k0 - 1) hj (by omega) ((hc.memL _).2 ⟨hd, hl⟩)
  rw [show m.sig (m.sig^[k0 - 1] x0) = m.sig^[k0] x0 by
    rw [← Function.iterate_succ_apply' m.sig, Nat.succ_eq_add_one, Nat.sub_add_cancel hk01]] at hstep
  have hbd0v : vt h (bd m 0) = pv h P 0 := by
    rw [pv_zero h hc.path hc.ne]; rfl
  unfold lTgt
  rcases hstep with hr | ⟨he, -⟩
  · -- the first left dart is also right: a dart of `P` or reverse of one
    have hzR : m.sig^[k0] x0 ∈ SR := (hc.memR _).2 ⟨hzd, hr⟩
    obtain ⟨-, hzP⟩ := hc.inter_iff.1 ⟨hk0L, hzR⟩
    rcases onP_cases h hc.path hc.ne hc.simple hi.le hvz hzP hzd with ⟨-, hzq⟩ | ⟨hi1, hzq⟩
    · -- `σ^{k0} x0 = x0`: the orbit is exhausted
      have hper : Function.IsPeriodicPt m.sig k0 x0 := hzq
      have hk0pos : 0 < k0 := hk01
      rcases Nat.eq_zero_or_pos i with hi0 | hi1
      · subst hi0
        simp only [↓reduceIte]
        have hbdL := hc.bd_zero_mem_SL
        have hv : vt h x0 = vt h (bd m 0) := by
          rw [hbd0v, ← pv_lt h hi]
        obtain ⟨j, hj⟩ := (vt_eq_iff h hx0d (bd_mem_dom h 0)).1 hv
        have hj' : m.sig^[j % k0] x0 = bd m 0 := by rw [hper.iterate_mod_apply]; exact hj
        have hlt : j % k0 < k0 := Nat.mod_lt _ hk0pos
        by_cases hz : j % k0 = 0
        · rw [hz, Function.iterate_zero, id] at hj'
          exact hzq.trans hj'
        · exact absurd (hj' ▸ hbdL) (hmin _ (by omega) hlt)
      · exfalso
        have hy : m.alp (qd m P (i - 1)) ∈ SL := hc.alp_P_mem_SL (qd_mem m (by omega))
        have hyd : m.alp (qd m P (i - 1)) ∈ m.dom := alp_qd_dom h hc.path (by omega)
        have hv : vt h x0 = vt h (m.alp (qd m P (i - 1))) := by
          rw [← pv_succ h hc.path (by omega : i - 1 < P.length), Nat.sub_add_cancel hi1,
            pv_lt h hi]
        obtain ⟨j, hj⟩ := (vt_eq_iff h hx0d hyd).1 hv
        have hj' : m.sig^[j % k0] x0 = m.alp (qd m P (i - 1)) := by
          rw [hper.iterate_mod_apply]; exact hj
        have hlt : j % k0 < k0 := Nat.mod_lt _ hk0pos
        by_cases hz : j % k0 = 0
        · rw [hz, Function.iterate_zero, id] at hj'
          exact alp_qd_ne_qd h hc.path hc.ne hc.simple (by omega : i - 1 < P.length) hi hj'.symm
        · exact hmin _ (by omega) hlt (hj' ▸ hy)
    · have : i ≠ 0 := by omega
      simp only [this, ↓reduceIte]
      exact hzq
  · -- the first left dart is the first dart of `ba`
    have hi0 : i = 0 := by
      have e1 : vt h (bd m 0) = pv h P i := he ▸ hvz
      exact (pv_inj h hc.ne hc.simple (Nat.zero_le _) hi.le (hbd0v.symm.trans e1)).symm
    subst hi0
    simpa using he

theorem lTgt_mem_SL {i : ℕ} (hi : i < P.length) : lTgt m P i ∈ SL := by
  unfold lTgt
  split_ifs with h0
  · exact hc.bd_zero_mem_SL
  · exact hc.alp_P_mem_SL (qd_mem m (by omega))

/-- **`σ_L p_i`**: the successor of `p_i` in the left restriction is `lTgt i`. -/
theorem sigOn_left_qd {i : ℕ} (hi : i < P.length) : sigOn m SL (qd m P i) = lTgt m P i := by
  obtain ⟨k0, hk01, hmin, he⟩ := hc.left_sector hi
  rw [sigOn_eq_iter h (qd_dom hc.path hi) hk01 (he ▸ hc.lTgt_mem_SL hi) hmin, he]

/-- the first dart whose forward orbit is scanned in the sector argument -/
def lStart (m : MData D) (P : List D) (i : ℕ) : D :=
  if i = 0 then bd m 0 else m.sig (m.alp (qd m P (i - 1)))

/-- **Left darts at a vertex of `P`.**  Every left dart `z` at the `i`-th vertex of `P` other than
`p_i` and `α̂ p_{i-1}` is met by the orbit of `lStart i` strictly before `p_i`. -/
theorem left_orbit {i : ℕ} (hi : i < P.length) {z : D} (hzL : z ∈ SL) (hvz : vt h z = pv h P i)
    (hz0 : z ≠ qd m P i) (hz1 : 1 ≤ i → z ≠ m.alp (qd m P (i - 1))) :
    ∃ e, m.sig^[e] (lStart m P i) = z ∧ ∀ e', e' ≤ e → m.sig^[e'] (lStart m P i) ≠ qd m P i := by
  classical
  have hx0d : qd m P i ∈ m.dom := qd_dom hc.path hi
  have hzd : z ∈ m.dom := hc.subL hzL
  obtain ⟨k0, hk01, hmin, hk0e⟩ := hc.left_sector hi
  obtain ⟨j0, hj0⟩ := (vt_eq_iff h hx0d hzd).1 (hvz.trans (pv_lt h hi) |>.symm)
  have hper0 : m.sig^[Function.minimalPeriod m.sig (qd m P i)] (qd m P i) = qd m P i :=
    Function.iterate_minimalPeriod
  obtain ⟨p, hp0, -, hfix⟩ := h.permOn_sig.exists_period hx0d
  have hpper : (qd m P i) ∈ Function.periodicPts m.sig := ⟨p, hp0, hfix⟩
  have hmp0 : 0 < Function.minimalPeriod m.sig (qd m P i) :=
    Function.minimalPeriod_pos_of_mem_periodicPts hpper
  have hj : m.sig^[j0 % Function.minimalPeriod m.sig (qd m P i)] (qd m P i) = z := by
    rw [Function.iterate_mod_minimalPeriod_eq]; exact hj0
  have hjq : j0 % Function.minimalPeriod m.sig (qd m P i) < Function.minimalPeriod m.sig (qd m P i) :=
    Nat.mod_lt _ hmp0
  have hnot : ∀ t, 0 < t → t < Function.minimalPeriod m.sig (qd m P i) →
      m.sig^[t] (qd m P i) ≠ qd m P i := by
    intro t ht htq heq
    have := Function.IsPeriodicPt.minimalPeriod_le ht heq
    omega
  generalize j0 % Function.minimalPeriod m.sig (qd m P i) = j at hj hjq
  generalize Function.minimalPeriod m.sig (qd m P i) = q at hjq hnot
  have hj_ne0 : j ≠ 0 := by
    intro h0
    rw [h0, Function.iterate_zero, id] at hj
    exact hz0 hj.symm
  have hge : k0 ≤ j := by
    by_contra hlt
    exact hmin j (by omega) (by omega) (hj ▸ hzL)
  unfold lStart lTgt at *
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte] at hk0e ⊢
    refine ⟨j - k0, ?_, fun e' he' => ?_⟩
    · rw [← hk0e, ← Function.iterate_add_apply, Nat.sub_add_cancel hge]; exact hj
    · rw [← hk0e, ← Function.iterate_add_apply]
      exact hnot _ (by omega) (by omega)
  · simp only [hi0, ↓reduceIte] at hk0e ⊢
    have hgt : k0 < j := by
      rcases Nat.lt_or_ge k0 j with h1 | h1
      · exact h1
      · exfalso
        have : j = k0 := by omega
        rw [this, hk0e] at hj
        exact hz1 (by omega) hj.symm
    refine ⟨j - k0 - 1, ?_, fun e' he' => ?_⟩
    · rw [show m.sig (m.alp (qd m P (i - 1))) = m.sig^[1] (m.alp (qd m P (i - 1))) from rfl,
        ← hk0e, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show j - k0 - 1 + 1 + k0 = j by omega]
      exact hj
    · rw [show m.sig (m.alp (qd m P (i - 1))) = m.sig^[1] (m.alp (qd m P (i - 1))) from rfl,
        ← hk0e, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
      exact hnot _ (by omega) (by omega)

/-- **The left sector at `x²`** (conditional on the corner `σ α̂ b_{L-1}` lying in the right set):
the first left dart after `α̂ b_{L-1}` is `α̂ p_{n-1}`, so `c2` of the left restriction is the
reverse of the last dart of `P`.  The hypothesis is the content of `sig_glue` (`σ α̂ b_{L-1} = c2^R`). -/
theorem sigOn_left_end (hsg : m.sig (m.alp (bd m (m.baSeg.length - 1))) ∈ SR) :
    sigOn m SL (m.alp (bd m (m.baSeg.length - 1))) = m.alp (qd m P (P.length - 1)) := by
  classical
  have hpos := baSeg_length_pos h hc.path hc.simple hc.ne
  have hn : 0 < P.length := List.length_pos_iff.2 hc.ne
  set a := m.alp (bd m (m.baSeg.length - 1)) with ha
  set y := m.alp (qd m P (P.length - 1)) with hy
  have had : a ∈ m.dom := h.alp_mem (bd_mem_dom h _)
  have hyd : y ∈ m.dom := alp_qd_dom h hc.path (by omega)
  have hyL : y ∈ SL := hc.alp_P_mem_SL (qd_mem m (by omega))
  have hva : vt h a = pv h P P.length := by
    rw [ha, vt_alp_bd, Nat.sub_add_cancel hpos, pv_last h hc.path hc.ne]
  have hvy : vt h y = pv h P P.length := by
    rw [hy, ← pv_succ h hc.path (by omega : P.length - 1 < P.length), Nat.sub_add_cancel hn]
  have hqd : m.sig a ∈ m.dom := h.sig_mem had
  have hex : ∃ s, m.sig^[s] (m.sig a) ∈ SL := by
    obtain ⟨j, hj⟩ := (vt_eq_iff h hqd hyd).1 ((vt_sig h had).trans (hva.trans hvy.symm))
    exact ⟨j, hj ▸ hyL⟩
  set s0 := Nat.find hex with hs0
  have hs0L : m.sig^[s0] (m.sig a) ∈ SL := Nat.find_spec hex
  have hmin : ∀ s, s < s0 → m.sig^[s] (m.sig a) ∉ SL := fun s hs hL => Nat.find_min hex hs hL
  have hzd : m.sig^[s0] (m.sig a) ∈ m.dom := h.permOn_sig.iterate_mem hqd s0
  have hvz : vt h (m.sig^[s0] (m.sig a)) = pv h P P.length :=
    (vt_iterate_sig h hqd s0).trans ((vt_sig h had).trans hva)
  have hzR : m.sig^[s0] (m.sig a) ∈ SR := by
    rcases Nat.eq_zero_or_pos s0 with h0 | h0
    · rw [h0]; exact hsg
    · have hbase : m.sig a ∈ P ∨ (m.sig a ∈ SR ∧ m.sig a ∉ SL) :=
        Or.inr ⟨hsg, hmin 0 h0⟩
      rcases hc.rEnd hbase h0 (fun t ht1 htk => hmin t htk) with hr | ⟨he, -⟩
      · exact (hc.memR _).2 ⟨hzd, hr⟩
      · exfalso
        have e1 : uv h 0 = uv h m.baSeg.length := by
          have := hvz
          rw [he, pv_last h hc.path hc.ne] at this
          exact this
        have := uv_inj h (Nat.zero_le _) le_rfl e1
        omega
  obtain ⟨-, hzP⟩ := hc.inter_iff.1 ⟨hs0L, hzR⟩
  have hzy : m.sig^[s0] (m.sig a) = y := by
    rcases onP_cases h hc.path hc.ne hc.simple le_rfl hvz hzP hzd with ⟨hlt, -⟩ | ⟨-, hz⟩
    · omega
    · exact hz
  rw [sigOn_eq_iter h had (k := s0 + 1) (by omega)
    (by rw [Function.iterate_succ_apply]; exact hzy ▸ hyL) (fun t ht1 htk => ?_)]
  · rw [Function.iterate_succ_apply]; exact hzy
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    exact hmin t' (by omega)

/-- **The counterclockwise boundary arc of the left restriction is `P`.** -/
theorem left_ccwArc (hsg : m.sig (m.alp (bd m (m.baSeg.length - 1))) ∈ SR) (trL : D → Bool) :
    ccwArc (restrict m SL trL (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
      m.baSeg.length) = P := by
  classical
  have hn : 0 < P.length := List.length_pos_iff.2 hc.ne
  have hpos := baSeg_length_pos h hc.path hc.simple hc.ne
  set M := restrict m SL trL (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
    m.baSeg.length with hM
  have hphi : ∀ x, M.phi x = sigOn m SL (m.alp x) := fun x => rfl
  have hc2 : M.c2 = m.alp (qd m P (P.length - 1)) := hc.sigOn_left_end hsg
  have hc1 : M.c1 = bd m 0 := rfl
  have hchain : ∀ j, j + 1 ≤ P.length → M.phi^[j] M.c2 = m.alp (qd m P (P.length - 1 - j)) := by
    intro j
    induction j with
    | zero => intro _; simpa using hc2
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega), hphi,
        h.alp_alp (qd_dom hc.path (by omega)), hc.sigOn_left_qd (by omega)]
      unfold lTgt
      have hne0 : ¬ (P.length - 1 - j = 0) := by omega
      simp only [hne0, ↓reduceIte]
      congr 2
  have hend : M.phi^[P.length] M.c2 = M.c1 := by
    obtain ⟨n', hn'⟩ : ∃ n', P.length = n' + 1 := ⟨P.length - 1, by omega⟩
    rw [hn', Function.iterate_succ_apply', hchain n' (by omega), hphi,
      h.alp_alp (qd_dom hc.path (by omega)), hc.sigOn_left_qd (by omega), hc1]
    unfold lTgt
    have h0 : n' + 1 - 1 - n' = 0 := by omega
    simp only [hn', h0, ↓reduceIte]
  have hlen : P.length ≤ M.dom.length :=
    List.Nodup.length_le_of_subset hc.P_nodup (fun x hx => hc.P_mem_SL hx)
  have hrest : M.restSeg = iterList M.phi P.length M.c2 := by
    refine restSeg_eq_iterList_of_chain hn hlen hend (fun j hj1 hjn => ?_)
    rw [hchain j (by omega), hc1]
    exact alp_qd_ne_bd h hc.path (by omega) hpos
  unfold ccwArc
  rw [hrest, iterList_eq_map_range, List.reverse_eq_iff]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < P.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse]
    rw [hchain _ (by omega)]
    have : M.alp = m.alp := rfl
    rw [this, h.alp_alp (qd_dom hc.path (by omega)), qd_eq_getElem m (by omega)]

end IsCut

end DirectedUST.Internal
