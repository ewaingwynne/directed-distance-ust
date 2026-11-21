module

public import DirectedUST.Infrastructure.Mullin.Orientation.Potential

/-!
# The fan lemma (packet TP1, part 4)

At the head `v` of a dart `x_i` of the simple cycle `C`, the faces `fc x_i` and `fc x_{i+1}` are
joined by dual steps across the darts strictly between `α x_i` and `x_{i+1}` in the rotation at
`v`, none of which lies on `C` (`fan_onC`): hence the potential takes the same value on the left
faces of consecutive darts (`pot_fan`), on all left faces (`pot_left`), and the opposite value on
the right faces (`pot_right`).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

theorem fc_sig (h : m.IsMullin) {w : D} (hw : w ∈ m.dom) : fc h (m.sig w) = fc h (m.alp w) := by
  have h1 := h.alp_mem hw
  have : m.phi (m.alp w) = m.sig w := by
    change m.sig (m.alp (m.alp w)) = m.sig w
    rw [h.alp_alp hw]
  rw [← this, fc_phi h h1]

theorem iterate_sig_mem (h : m.IsMullin) {a : D} (ha : a ∈ m.dom) (k : ℕ) :
    m.sig^[k] a ∈ m.dom := h.permOn_sig.iterate_mem ha k

theorem vt_iterate_sig (h : m.IsMullin) {a : D} (ha : a ∈ m.dom) (j : ℕ) :
    vt h (m.sig^[j] a) = vt h a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', vt_sig h (iterate_sig_mem h ha j), ih]

theorem pot_not_onC (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) {y : D}
    (hy : y ∈ m.dom) (hn : ¬ OnC m C y) : pot h C (fc h y) = pot h C (fc h (m.alp y)) := by
  have := pot_edge h hC hy
  rw [cind_neg hn] at this
  exact zmod2_eq_of_add_eq_zero this

/-- **Fan lemma.** The potential has the same value on the left faces of consecutive darts. -/
theorem pot_fan (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) {i : ℕ}
    (hi : i < C.length) :
    pot h C (fc h C[i]) =
      pot h C (fc h (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) := by
  classical
  have hN : 0 < C.length := by omega
  set xi := C[i] with hxi
  set x' := C[(i + 1) % C.length]'(Nat.mod_lt _ hN) with hx'
  have hxiC : xi ∈ C := List.getElem_mem hi
  have hx'C : x' ∈ C := List.getElem_mem _
  have hxid := (hC.mem_dom xi hxiC).1
  have hx'd := (hC.mem_dom x' hx'C).1
  set a := m.alp xi with ha
  have had : a ∈ m.dom := h.alp_mem hxid
  have hvt : vt h x' = vt h a := (hC.chain i hi).symm
  obtain ⟨k0, hk0⟩ := (vt_eq_iff h had hx'd).1 hvt.symm
  have hex : ∃ k, m.sig^[k] a = x' := ⟨k0, hk0⟩
  obtain ⟨k, hk, hmin⟩ : ∃ k, m.sig^[k] a = x' ∧ ∀ j < k, m.sig^[j] a ≠ x' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hk1 : 1 ≤ k := by
    by_contra hk0'
    have : k = 0 := by omega
    subst this
    have : a = x' := hk
    have haC : a ∈ C := by rw [this]; exact hx'C
    exact hC.alp_not_mem hxiC haC
  -- the dart `sig^j a`, `0 < j < k` is not on `C`
  have hnon : ∀ j, 1 ≤ j → j < k → ¬ OnC m C (m.sig^[j] a) := by
    intro j hj1 hjk hon
    have hjd := iterate_sig_mem h had j
    have hv : vt h (m.sig^[j] a) = vt h (m.alp C[i]) := by
      rw [← hxi, ← ha]
      exact vt_iterate_sig h had j
    rcases hC.fan_onC hi hjd hv hon with e | e
    · apply hmin (k - j) (by omega)
      have : m.sig^[k - j] a = m.sig^[k - j] (m.sig^[j] a) := by rw [← ha] at e; rw [e]
      rw [this, ← Function.iterate_add_apply, Nat.sub_add_cancel hjk.le]
      exact hk
    · exact hmin j hjk e
  have hchain : ∀ j, 1 ≤ j → j ≤ k →
      pot h C (fc h (m.sig^[j] a)) = pot h C (fc h (m.sig a)) := by
    intro j hj1 hjk
    induction j, hj1 using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [← ih (by omega)]
      have hjd := iterate_sig_mem h had j
      rw [Function.iterate_succ_apply', fc_sig h hjd]
      exact (pot_not_onC h hC hjd (hnon j hj (by omega))).symm
  have e1 : fc h xi = fc h (m.sig a) := by
    rw [← fc_phi h hxid]; rfl
  rw [e1, ← hchain k hk1 le_rfl, hk]

end DirectedUST.Mullin
