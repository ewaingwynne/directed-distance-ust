module

public import DirectedUST.Infrastructure.Mullin.Generic.ContourCycle

/-!
# The boundary of the external face (packet C2-C, helper)

The boundary cycle of the external face is the `phi`-cycle of `c1`, of minimal period `P`.  It is the
concatenation of the arc `ba = [c1, …, φ^{L-1} c1]` and `restSeg = [c2, …, φ^{R-1} c2]`, `L + R = P`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

/-- The structure of the two arcs of the external face boundary. -/
theorem outer_face_spec (h : m.IsMullin) :
    ∃ L R P : ℕ, L = m.baSeg.length ∧ m.baSeg = iterList m.phi L m.c1 ∧
      m.restSeg = iterList m.phi R m.c2 ∧ m.c2 = m.phi^[L] m.c1 ∧ 0 < R ∧ L + R = P ∧
      P = Function.minimalPeriod m.phi m.c1 ∧ 0 < P ∧ P ≤ m.dom.length ∧
      m.phi^[P] m.c1 = m.c1 ∧ R = m.restSeg.length := by
  obtain ⟨L, hL, hLN, hba, hphiL, hLlt⟩ := ba_spec h
  have hc1 := h.c1_mem
  obtain ⟨p, hp0, hpN, hpfix⟩ := h.permOn_phi.exists_period hc1
  have hper : m.c1 ∈ Function.periodicPts m.phi := ⟨p, hp0, hpfix⟩
  set P := Function.minimalPeriod m.phi m.c1 with hP
  have hPpos : 0 < P := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hPle : P ≤ p := Function.IsPeriodicPt.minimalPeriod_le hp0 hpfix
  have hPfix : m.phi^[P] m.c1 = m.c1 := Function.iterate_minimalPeriod
  have hLP : L < P := by
    by_contra hge
    push Not at hge
    apply hLlt (L - P) (by omega)
    have : m.phi^[L - P] m.c1 = m.phi^[L] m.c1 := by
      conv_rhs => rw [show L = (L - P) + P by omega, Function.iterate_add_apply, hPfix]
    rw [this]; exact hphiL
  set N := m.dom.length with hN
  have hmin : ∀ n, m.phi^[n] m.c1 = m.c1 ↔ P ∣ n := fun n => by
    rw [hP]; exact Function.isPeriodicPt_iff_minimalPeriod_dvd
  -- the first return to `c1` from `c2`
  have hc2P : m.phi^[P - L] m.c2 = m.c1 := by
    rw [← hphiL, ← Function.iterate_add_apply, show P - L + L = P by omega, hPfix]
  set st := iterList m.phi (N + 1) m.c2 with hst
  set Lst := (st.drop 1).take N with hLst
  have hLlen : Lst.length = N := by
    simp only [hLst, List.length_take, List.length_drop, hst, length_iterList]; omega
  have hLget : ∀ i (hi : i < Lst.length), Lst[i] = m.phi^[i + 1] m.c2 := by
    intro i hi
    simp only [hLst, List.getElem_take, List.getElem_drop, hst, getElem_iterList]
    rw [add_comm 1 i]
  obtain ⟨hle, hall, hstop⟩ := takeWhile_length_spec (fun x => decide (x ≠ m.c1)) Lst
  set n := (Lst.takeWhile fun x => decide (x ≠ m.c1)).length with hn
  have hnlt : n < N := by
    by_contra hge
    have hPN : P - L - 1 < Lst.length := by omega
    have h1 := hall (P - L - 1) hPN (by omega)
    simp only [decide_eq_true_eq] at h1
    rw [hLget _ hPN, show P - L - 1 + 1 = P - L by omega] at h1
    exact h1 hc2P
  have hstop' := hstop (by omega)
  simp only [decide_eq_false_iff_not, ne_eq, not_not] at hstop'
  rw [hLget _ (by omega)] at hstop'
  have hrest : m.restSeg = iterList m.phi (n + 1) m.c2 := by
    show st.take (n + 1) = _
    rw [hst, iterList_take _ (by omega)]
  have hR : ∀ i, 1 ≤ i → i < n + 1 → m.phi^[i] m.c2 ≠ m.c1 := by
    intro i hi1 hi2
    have h1 := hall (i - 1) (by omega) (by omega)
    simp only [decide_eq_true_eq] at h1
    rw [hLget _ (by omega), show i - 1 + 1 = i by omega] at h1
    exact h1
  -- `n + 1 = P - L`
  have hle1 : n + 1 ≤ P - L := by
    by_contra hgt
    push Not at hgt
    exact hR (P - L) (by omega) hgt hc2P
  have hge1 : P - L ≤ n + 1 := by
    have h1 : m.phi^[n + 1 + L] m.c1 = m.c1 := by
      rw [Function.iterate_add_apply, hphiL]; exact hstop'
    have h2 := (hmin _).1 h1
    obtain ⟨c, hc⟩ := h2
    rcases c with _ | c
    · omega
    · have : P ≤ P * (c + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have hRP : n + 1 = P - L := by omega
  refine ⟨L, n + 1, P, hL, hba, hrest, hphiL.symm, by omega, by omega, hP, hPpos, by omega, hPfix, ?_⟩
  rw [hrest, length_iterList]

theorem fc_restSeg_aux (h : m.IsMullin) {y : D} (hy : y ∈ m.restSeg) :
    ∃ k, m.phi^[k] m.c1 = y := by
  obtain ⟨L, R, P, -, -, hrest, hc2, -⟩ := outer_face_spec h
  rw [hrest] at hy
  obtain ⟨j, -, rfl⟩ := mem_iterList.1 hy
  exact ⟨j + L, by rw [Function.iterate_add_apply, ← hc2]⟩

end DirectedUST.Mullin
