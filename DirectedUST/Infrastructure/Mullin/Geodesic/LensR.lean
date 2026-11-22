module

public import DirectedUST.Infrastructure.Mullin.Geodesic.Lens

/-!
# Jordan for the non-simple curve `I = ba ∪ P` (packet LG4, part 2): the right side and (H1)

* `right_of_P_in_R`: the face on the right of every dart of `P` is in `R̂(ba ∪ P)`.  Proof by
  induction along `P`.  At `x¹` the right face of the first dart is joined to the external face
  across the darts of the sector between `q₀` and `c1` (`right_zero`).  At an interior vertex the
  right faces of consecutive darts are joined across the darts of the right sector (`right_step`);
  the sector contains no edge of `ba ∪ P` unless `ba` passes through it, and then the lens cycle
  after the vertex has the right face of the previous dart on its right (parity potential
  `pot_sig_iter`), whereas the induction hypothesis puts that face in `R̂(ba ∪ P)`, which lies on
  the left of the lens (`no_bad_sector`).
* `leftDartSet`, `rightDartSet`: the dart sets `DL`, `DR` of the two cut maps, generically.
* (H1), the external-face hypotheses of the transfer lemma: `hext_left` (the left cut map has the
  external face of the ambient map), `hext_right` (the external face of the right cut map, the
  face on the left of `p₁`, is reachable from that of the ambient map avoiding every dart list
  inside `DR`), and `freach_P_all` (every face is reachable from the external face avoiding the
  edges of `P`; in particular every face of the left set).
* `pSimple_of_isGeo12`: a directed geodesic satisfies `PSimple` (non-vacuity of the hypothesis).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

namespace Lens

/-! ### Iterates of `σ` -/

omit [DecidableEq D] in
theorem iter_ne_of_min {y0 z : D} {k : ℕ} (_hk0 : 0 < k) (hz : m.sig^[k] y0 = z)
    (hmin : ∀ t, 0 < t → t < k → m.sig^[t] y0 ≠ z) {t t' : ℕ} (htt : t < t') (ht' : t' < k) :
    m.sig^[t] y0 ≠ m.sig^[t'] y0 := by
  intro e
  apply hmin (k - t' + t) (by omega) (by omega)
  rw [← hz, Function.iterate_add_apply, e, ← Function.iterate_add_apply]
  congr 1
  omega

theorem exists_pos_iter (h : m.IsMullin) {x y : D} (hx : x ∈ m.dom) (hxy : vt h x = vt h y)
    (hy : y ∈ m.dom) : ∃ k, 0 < k ∧ m.sig^[k] x = y := by
  obtain ⟨k, hk⟩ := (vt_eq_iff h hx hy).1 hxy
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · obtain ⟨p, hp0, -, hfix⟩ := h.permOn_sig.exists_period hx
    refine ⟨p, hp0, ?_⟩
    have : m.sig^[p] x = x := hfix
    rw [this]
    exact hk
  · exact ⟨k, hk0, hk⟩

/-! ### The parity potential along a vertex -/

theorem pot_sig_iter (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) {x : D} (hx : x ∈ C)
    {t : ℕ} (ht : 1 ≤ t) (hnon : ∀ u, 1 ≤ u → u < t → ¬ OnC m C (m.sig^[u] x)) :
    pot h C (fc h (m.sig^[t] x)) = pot h C (fc h x) + 1 := by
  induction t, ht using Nat.le_induction with
  | base => rw [Function.iterate_one, fc_sig h (hC.mem_dom x hx).1, pot_right h hC hx]
  | succ t ht ih =>
    have := ih (fun u h1 h2 => hnon u h1 (by omega))
    have hd := iterate_sig_mem h (hC.mem_dom x hx).1 t
    rw [Function.iterate_succ_apply', fc_sig h hd, ← pot_not_onC h hC hd (hnon t ht (by omega))]
    exact this


/-! ### The edges of `ba ∪ P` at a vertex of `P` -/

section Right

variable {h : m.IsMullin} {P : List D}

/-- the darts at the `i`-th vertex of `P` whose edge is on `ba ∪ P` -/
theorem onI_cases (h : m.IsMullin) (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) {i : ℕ}
    (hi : i ≤ P.length) {x : D} (hv : vt h x = pv h P i)
    (hx : x ∈ m.baSeg ++ P ∨ m.alp x ∈ m.baSeg ++ P) (hxd : x ∈ m.dom) :
    (i < P.length ∧ x = qd m P i) ∨ (1 ≤ i ∧ x = m.alp (qd m P (i - 1))) ∨
    (∃ a, a < m.baSeg.length ∧ uv h a = pv h P i ∧ x = bd m a) ∨
    (∃ a, 1 ≤ a ∧ a ≤ m.baSeg.length ∧ uv h a = pv h P i ∧ x = m.alp (bd m (a - 1))) := by
  rcases hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, rfl⟩ := (mem_baSeg_iff h).1 hx
      exact Or.inr (Or.inr (Or.inl ⟨t, ht, hv, rfl⟩))
    · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hx
      rw [← qd_eq_getElem m hl, ← pv_lt h hl] at hv
      have := pv_inj h hne hs (by omega) hi hv
      subst this
      exact Or.inl ⟨hl, (qd_eq_getElem m hl).symm⟩
  · have hxx : x = m.alp (m.alp x) := (h.alp_alp hxd).symm
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, he⟩ := (mem_baSeg_iff h).1 hx
      rw [← he] at hxx
      rw [hxx, vt_alp_bd] at hv
      exact Or.inr (Or.inr (Or.inr ⟨t + 1, by omega, by omega, hv, by rw [hxx]; rfl⟩))
    · obtain ⟨l, hl, he⟩ := List.getElem_of_mem hx
      rw [← qd_eq_getElem m hl] at he
      rw [← he] at hxx
      rw [hxx, ← pv_succ h hP hl] at hv
      have := pv_inj h hne hs (by omega) hi hv
      refine Or.inr (Or.inl ⟨by omega, ?_⟩)
      rw [hxx]
      congr 2
      omega


/-- the last and the first dart of a lens cycle -/
theorem lens_last_head (_hP : IsPath12 m P) {i k j a b : ℕ} (hseg : IsSeg h P i k j a b)
    (hab : a < b) :
    (baArc m a b ++ pRev m P k j).getLast? = some (m.alp (qd m P k)) ∧
      (baArc m a b ++ pRev m P k j).head? = some (bd m a) := by
  have hij := hseg.2.1
  have hki := hseg.1
  constructor
  · rw [List.getLast?_append, pRev, range_map_getLast? _ (by omega)]
    simp only [Option.some_or]
    congr 3
    omega
  · rw [List.head?_append, baArc, range_map_head? _ (by omega)]
    simp

/-- **the key step** (case analysis excluded): the lens through the vertex `v = pv i` cannot have
`ba` inside the right sector of `P` at `v` when the right face of the previous dart is in
`R̂(ba ∪ P)`. -/
theorem no_bad_sector (h : m.IsMullin) (hP : IsPath12 m P) (hs : PSimple h P) {i : ℕ}
    (_hi1 : 1 ≤ i) (hi : i < P.length)
    (IH : fc h (m.alp (qd m P (i - 1))) ∈ RFaces h (m.baSeg ++ P))
    {k : ℕ} (hk0 : 0 < k) (hz : m.sig^[k] (qd m P i) = m.alp (qd m P (i - 1)))
    (hmin : ∀ t, 0 < t → t < k → m.sig^[t] (qd m P i) ≠ m.alp (qd m P (i - 1)))
    {a s : ℕ} (hva : uv h a = pv h P i) (haL : a < m.baSeg.length) (hs0 : 0 < s) (hs1 : s + 1 < k)
    (hya : m.sig^[s + 1] (qd m P i) = bd m a) : False := by
  have hne : P ≠ [] := by rintro rfl; simp at hi
  set y0 := qd m P i with hy0
  -- the `i`-th dart is not on `ba`
  have hpb : qd m P i ∉ m.baSeg := by
    intro hmem
    obtain ⟨t, ht, he⟩ := (mem_baSeg_iff h).1 hmem
    have e1 : uv h t = pv h P i := by rw [pv_lt h hi, ← he]; rfl
    have := uv_inj h (by omega) (by omega) (e1.trans hva.symm)
    subst this
    exact iter_ne_of_min hk0 hz hmin (show 0 < s + 1 by omega) hs1
      (by rw [Function.iterate_zero, id, hya, he])
  obtain ⟨k', j', a', b', hseg⟩ := exists_seg h hP hi hpb
  have hOn : OnBa h (pv h P i) := ⟨a, by omega, hva⟩
  have hk'i : k' = i := by
    by_contra hne'
    exact hseg.2.2.2.2.2.2.2.1 i (by have := hseg.1; omega) hseg.2.1 hOn
  have ha' : a' = a := by
    rw [hk'i] at hseg
    exact uv_inj h hseg.2.2.2.1 (by omega) (hseg.2.2.2.2.2.1.symm.trans hva.symm)
  rw [hk'i, ha'] at hseg
  have hab := seg_order h hP hs hseg
  have hC := lens_isSimpleCycle h hP hs hseg hab
  have hcw := lens_isCW h hP hs hseg
  obtain ⟨hlast, hhead⟩ := lens_last_head hP hseg hab
  set C := baArc m a b' ++ pRev m P i j' with hCdef
  have hlen : 0 < C.length := List.length_pos_iff.2 hC.ne_nil
  have hidx : C.length - 1 < C.length := by omega
  have hCidx : C[C.length - 1] = m.alp (qd m P i) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hidx] at hlast
    exact Option.some.inj hlast
  have hCnext : C[(C.length - 1 + 1) % C.length]'(Nat.mod_lt _ hlen) = bd m a := by
    have e0 : (C.length - 1 + 1) % C.length = 0 := by
      rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
    simp only [e0]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at hhead
    exact Option.some.inj hhead
  have hbaC : bd m a ∈ C := List.mem_of_mem_head? hhead
  have hLeft : ∀ f ∈ LHat h C, pot h C f = pot h C (fc h (bd m a)) := fun f hf =>
    freach_pot h hC (S := {g | ∃ x ∈ C, fc h x = g}) (c := pot h C (fc h (bd m a)))
      (by rintro g ⟨x, hx, rfl⟩; exact pot_left h hC hx hbaC) hf
  have hBL : fc h (m.alp (qd m P (i - 1))) ∈ LHat h C := rFaces_subset_lhat h hP hs hseg IH
  have hB1 := hLeft _ hBL
  have ht : 1 ≤ k - (s + 1) := by omega
  have hiter : m.sig^[k - (s + 1)] (bd m a) = m.alp (qd m P (i - 1)) := by
    rw [← hya, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact hz
  have hnon : ∀ u, 1 ≤ u → u < k - (s + 1) → ¬ OnC m C (m.sig^[u] (bd m a)) := by
    intro u hu1 hu2 hon
    have hbd := bd_mem_dom h a
    have hwd := iterate_sig_mem h hbd u
    have hv : vt h (m.sig^[u] (bd m a)) = vt h (m.alp C[C.length - 1]) := by
      rw [hCidx, h.alp_alp (qd_dom hP hi), vt_iterate_sig h hbd, ← pv_lt h hi, ← hva]
      rfl
    rcases hC.fan_onC hidx hwd hv hon with e | e
    · rw [hCidx, h.alp_alp (qd_dom hP hi)] at e
      have e2 : m.sig^[u + (s + 1)] y0 = y0 := by rw [Function.iterate_add_apply, hya]; exact e
      exact iter_ne_of_min hk0 hz hmin (show 0 < u + (s + 1) by omega) (by omega)
        (by rw [Function.iterate_zero, id]; exact e2.symm)
    · rw [hCnext] at e
      have e2 : m.sig^[u + (s + 1)] y0 = m.sig^[s + 1] y0 := by
        rw [Function.iterate_add_apply, hya]; exact e
      exact iter_ne_of_min hk0 hz hmin (show s + 1 < u + (s + 1) by omega) (by omega) e2.symm
  have hpot := pot_sig_iter h hC hbaC ht hnon
  rw [hiter] at hpot
  have key : ∀ x : ZMod 2, x = x + 1 → False := by decide
  exact key _ (hB1.symm.trans hpot)


omit [DecidableEq D] in
theorem bd_succ_eq (a : ℕ) : bd m (a + 1) = m.sig (m.alp (bd m a)) := by
  rw [bd_succ]; rfl

/-- the right sector at `x¹` is free of `ba ∪ P` edges: the right face of the first dart is in
`R̂(ba ∪ P)` -/
theorem right_zero (h : m.IsMullin) (hP : IsPath12 m P) (hs : PSimple h P) (hne : P ≠ []) :
    fc h (m.alp (qd m P 0)) ∈ RFaces h (m.baSeg ++ P) := by
  classical
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  set y0 := qd m P 0 with hy0
  have hy0d : y0 ∈ m.dom := qd_dom hP hn
  have hpv0 : pv h P 0 = uv h 0 := pv_zero h hP hne
  have hvt : vt h y0 = vt h (bd m 0) := by rw [← pv_lt h hn, hpv0]; rfl
  have hex : ∃ k, 0 < k ∧ m.sig^[k] y0 = bd m 0 := exists_pos_iter h hy0d hvt (bd_mem_dom h 0)
  obtain ⟨hk0, hz⟩ := Nat.find_spec hex
  set k := Nat.find hex with hkdef
  have hmin : ∀ t, 0 < t → t < k → m.sig^[t] y0 ≠ bd m 0 := fun t ht0 htk e =>
    Nat.find_min hex htk ⟨ht0, e⟩
  have hcross : ∀ t, 0 < t → t < k →
      m.sig^[t] y0 ∉ m.baSeg ++ P ∧ m.alp (m.sig^[t] y0) ∉ m.baSeg ++ P := by
    intro t ht0 htk
    by_contra hnot
    have hon : m.sig^[t] y0 ∈ m.baSeg ++ P ∨ m.alp (m.sig^[t] y0) ∈ m.baSeg ++ P := by
      by_contra hh
      push Not at hh
      exact hnot hh
    have hwd := iterate_sig_mem h hy0d t
    have hvw : vt h (m.sig^[t] y0) = pv h P 0 := by rw [vt_iterate_sig h hy0d, pv_lt h hn]
    rcases onI_cases h hP hne hs (Nat.zero_le _) hvw hon hwd with ⟨-, e⟩ | ⟨h1, -⟩ |
        ⟨a, haL, hva, e⟩ | ⟨a, ha1, haL, hva, -⟩
    · exact iter_ne_of_min hk0 hz hmin ht0 htk (by rw [Function.iterate_zero, id]; exact e.symm)
    · omega
    · have : a = 0 := uv_inj h (by omega) (Nat.zero_le _) (hva.trans hpv0)
      subst this
      exact hmin t ht0 htk e
    · have : a = 0 := uv_inj h haL (Nat.zero_le _) (hva.trans hpv0)
      omega
  have h1 := fan_freach h hy0d hk0 hcross
  rw [hz] at h1
  have h2 := FReach.symm h1
  have : fc h (bd m 0) = fc h m.c1 := rfl
  rw [this] at h2
  exact h2


/-- the right faces of consecutive darts of `P` are joined avoiding `ba ∪ P` -/
theorem right_step (h : m.IsMullin) (hP : IsPath12 m P) (hs : PSimple h P) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i < P.length) (IH : fc h (m.alp (qd m P (i - 1))) ∈ RFaces h (m.baSeg ++ P)) :
    fc h (m.alp (qd m P i)) ∈ RFaces h (m.baSeg ++ P) := by
  classical
  have hne : P ≠ [] := by rintro rfl; simp at hi
  set y0 := qd m P i with hy0
  have hy0d : y0 ∈ m.dom := qd_dom hP hi
  have hi' : i - 1 < P.length := by omega
  have hvB : vt h y0 = vt h (m.alp (qd m P (i - 1))) := by
    rw [← pv_lt h hi, ← pv_succ h hP hi', Nat.sub_add_cancel hi1]
  have hex : ∃ k, 0 < k ∧ m.sig^[k] y0 = m.alp (qd m P (i - 1)) :=
    exists_pos_iter h hy0d hvB (alp_qd_dom h hP hi')
  obtain ⟨hk0, hz⟩ := Nat.find_spec hex
  set k := Nat.find hex with hkdef
  have hmin : ∀ t, 0 < t → t < k → m.sig^[t] y0 ≠ m.alp (qd m P (i - 1)) := fun t ht0 htk e =>
    Nat.find_min hex htk ⟨ht0, e⟩
  have hcross : ∀ t, 0 < t → t < k →
      m.sig^[t] y0 ∉ m.baSeg ++ P ∧ m.alp (m.sig^[t] y0) ∉ m.baSeg ++ P := by
    intro t ht0 htk
    by_contra hnot
    have hon : m.sig^[t] y0 ∈ m.baSeg ++ P ∨ m.alp (m.sig^[t] y0) ∈ m.baSeg ++ P := by
      by_contra hh
      push Not at hh
      exact hnot hh
    have hwd := iterate_sig_mem h hy0d t
    have hvw : vt h (m.sig^[t] y0) = pv h P i := by rw [vt_iterate_sig h hy0d, pv_lt h hi]
    have hpvL : pv h P i ≠ uv h m.baSeg.length := fun e =>
      absurd (pv_inj h hne hs (by omega) le_rfl (e.trans (pv_last h hP hne).symm)) (by omega)
    have hpv0 : pv h P i ≠ uv h 0 := fun e =>
      absurd (pv_inj h hne hs (by omega) (by omega) (e.trans (pv_zero h hP hne).symm)) (by omega)
    rcases onI_cases h hP hne hs hi.le hvw hon hwd with ⟨-, e⟩ | ⟨-, e⟩ | ⟨a, haL, hva, e⟩ |
        ⟨a, ha1, haL, hva, e⟩
    · exact iter_ne_of_min hk0 hz hmin ht0 htk (by rw [Function.iterate_zero, id]; exact e.symm)
    · exact hmin t ht0 htk e
    · -- the dart `σ^t y0 = b_a`; the previous dart is `α b_{a-1}`
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact hpv0 hva.symm
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have hprev : m.sig^[t - 1] y0 = m.alp (bd m a') := by
        have hd1 := iterate_sig_mem h hy0d (t - 1)
        have hd2 := h.alp_mem (bd_mem_dom h a')
        apply h.permOn_sig.2 _ hd1 _ hd2
        rw [← Function.iterate_succ_apply' m.sig (t - 1) y0, show (t - 1).succ = t by omega, e,
          bd_succ_eq]
      by_cases ht1 : t = 1
      · subst ht1
        rw [Nat.sub_self, Function.iterate_zero, id] at hprev
        exact alp_bd_ne_qd h hP hi (show a' < m.baSeg.length by omega) hprev.symm
      · refine no_bad_sector h hP hs hi1 hi IH hk0 hz hmin hva (by omega) (s := t - 1) (by omega)
          (by omega) ?_
        rw [show t - 1 + 1 = t by omega, e]
    · -- the dart `σ^t y0 = α b_{a-1}`; the next dart is `b_a`
      have haL' : a < m.baSeg.length := by
        rcases Nat.lt_or_ge a m.baSeg.length with h1 | h1
        · exact h1
        · exact absurd (by rw [← hva, show a = m.baSeg.length by omega]) hpvL
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have hnext : m.sig^[t + 1] y0 = bd m (a' + 1) := by
        rw [Function.iterate_succ_apply', e, Nat.add_sub_cancel, bd_succ_eq]
      by_cases ht1 : t + 1 < k
      · exact no_bad_sector h hP hs hi1 hi IH hk0 hz hmin hva haL' ht0 ht1 hnext
      · have : t + 1 = k := by omega
        rw [this] at hnext
        rw [hz] at hnext
        exact alp_qd_ne_bd h hP hi' haL' hnext
  have h1 := fan_freach h hy0d hk0 hcross
  rw [hz] at h1
  have h2 := FReach.symm h1
  exact FReach.trans (fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact IH) h2

theorem right_all (h : m.IsMullin) (hP : IsPath12 m P) (hs : PSimple h P) {i : ℕ}
    (hi : i < P.length) : fc h (m.alp (qd m P i)) ∈ RFaces h (m.baSeg ++ P) := by
  have hne : P ≠ [] := by rintro rfl; simp at hi
  induction i with
  | zero => exact right_zero h hP hs hne
  | succ i ih =>
    exact right_step h hP hs (by omega) hi (by simpa using ih (by omega))

end Right

end Lens

/-- **`right_of_P_in_R`** (J-I, right half): the face on the right of a dart of `P` is in
`R̂(ba ∪ P)`.  (For every dart of `P`, in particular without the hypothesis that it is off `ba`.) -/
theorem right_of_P_in_R_all (h : m.IsMullin) {P : List D} (hP : IsPath12 m P)
    (hsimple : PSimple h P) {p : D} (hp : p ∈ P) : fc h (m.alp p) ∈ RFaces h (m.baSeg ++ P) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  rw [← Lens.qd_eq_getElem m hi]
  exact Lens.right_all h hP hsimple hi

/-- `right_of_P_in_R`, in the shape of the design (Appendix A; the hypothesis `hpb` is not
needed). -/
theorem right_of_P_in_R (h : m.IsMullin) {P : List D} (hP : IsPath12 m P) (hsimple : PSimple h P)
    {p : D} (hp : p ∈ P) (_hpb : p ∉ m.baSeg ∧ m.alp p ∉ m.baSeg) :
    fc h (m.alp p) ∈ RFaces h (m.baSeg ++ P) :=
  right_of_P_in_R_all h hP hsimple hp

/-! ### (H1): the external-face hypotheses of the transfer lemma -/

/-- the dart set `DL` of the left cut map: the darts on an edge of `ba ∪ P`, and the darts whose
face is not in `R̂(ba ∪ P)` -/
def leftDartSet (h : m.IsMullin) (P : List D) (x : D) : Prop :=
  x ∈ m.baSeg ++ P ∨ m.alp x ∈ m.baSeg ++ P ∨ fc h x ∉ RFaces h (m.baSeg ++ P)

/-- the dart set `DR` of the right cut map: the darts on an edge of `P`, and the darts off the
edges of `ba ∪ P` whose face is in `R̂(ba ∪ P)` -/
def rightDartSet (h : m.IsMullin) (P : List D) (x : D) : Prop :=
  x ∈ P ∨ m.alp x ∈ P ∨
    (¬ (x ∈ m.baSeg ++ P ∨ m.alp x ∈ m.baSeg ++ P) ∧ fc h x ∈ RFaces h (m.baSeg ++ P))

/-- (H1, left cut map) the external face of the left cut map is that of the ambient map -/
theorem hext_left (h : m.IsMullin) {c : D} (hc : c ∈ m.baSeg) (C : List D) :
    FReach h C {fc h m.c1} (fc h c) := by
  rw [fc_ba h hc]
  exact FReach.seed rfl

namespace Lens

section First

variable {h : m.IsMullin} {P : List D}

theorem fc_not_rFaces_of_freach {I : List D} {f g : Fc h} (hfg : FReach h I {f} g)
    (hg : g ∉ RFaces h I) : f ∉ RFaces h I := fun hf =>
  hg (FReach.trans (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hf) hfg)

theorem baSeg_length_pos (h : m.IsMullin) (hP : IsPath12 m P) (hs : PSimple h P) (hne : P ≠ []) :
    0 < m.baSeg.length := by
  by_contra hL0
  have hL0' : m.baSeg.length = 0 := by omega
  have := pv_inj h hne hs (Nat.zero_le _) le_rfl
    ((pv_zero h hP hne).trans (by rw [← hL0']; exact (pv_last h hP hne).symm))
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  omega

theorem bd_zero_not_mem (h : m.IsMullin) (hP : IsPath12 m P) (hs : PSimple h P) (hne : P ≠ [])
    (hba : qd m P 0 ∉ m.baSeg) : bd m 0 ∉ P := by
  intro hx
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  obtain ⟨l, hl, he⟩ := List.getElem_of_mem hx
  rw [← qd_eq_getElem m hl] at he
  have e1 : pv h P l = pv h P 0 := by rw [pv_lt h hl, he, pv_zero h hP hne]; rfl
  have := pv_inj h hne hs (by omega) (Nat.zero_le _) e1
  subst this
  exact hba (he ▸ bd_mem_baSeg h (baSeg_length_pos h hP hs hne))

theorem alp_bd_zero_not_mem (h : m.IsMullin) (hP : IsPath12 m P) (hs : PSimple h P)
    (hne : P ≠ []) : m.alp (bd m 0) ∉ P := by
  intro hx
  obtain ⟨l, hl, he⟩ := List.getElem_of_mem hx
  rw [← qd_eq_getElem m hl] at he
  exact alp_bd_ne_qd h hP hl (baSeg_length_pos h hP hs hne) he.symm

/-- the face on the left of the first dart `q₀` (not on `ba`) is reached from the external face by
crossing `c1` and the darts of the sector between `c1` and `q₀`; `C` is any dart list avoiding
`c1`, `α c1` and these darts -/
theorem reach_first (h : m.IsMullin) (hP : IsPath12 m P) (_hs : PSimple h P) (hne : P ≠ [])
    {C : List D} (hc1 : bd m 0 ∉ C ∧ m.alp (bd m 0) ∉ C)
    (hcr : ∀ k, 0 < k → m.sig^[k] (bd m 0) = qd m P 0 →
      (∀ t, 0 < t → t < k → m.sig^[t] (bd m 0) ≠ qd m P 0) →
      ∀ t, 0 < t → t < k → m.sig^[t] (bd m 0) ∉ C ∧ m.alp (m.sig^[t] (bd m 0)) ∉ C) :
    FReach h C {fc h m.c1} (fc h (qd m P 0)) := by
  classical
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  have hpv0 : pv h P 0 = uv h 0 := pv_zero h hP hne
  have hq0d : qd m P 0 ∈ m.dom := qd_dom hP hn
  have hvt : vt h (bd m 0) = vt h (qd m P 0) := by rw [← pv_lt h hn, hpv0]; rfl
  have hex : ∃ k, 0 < k ∧ m.sig^[k] (bd m 0) = qd m P 0 :=
    exists_pos_iter h (bd_mem_dom h 0) hvt hq0d
  obtain ⟨hk0, hz⟩ := Nat.find_spec hex
  set k := Nat.find hex with hkdef
  have hmin : ∀ t, 0 < t → t < k → m.sig^[t] (bd m 0) ≠ qd m P 0 := fun t ht0 htk e =>
    Nat.find_min hex htk ⟨ht0, e⟩
  have hy0d := bd_mem_dom h 0
  have hfan := fan_freach h hy0d hk0 (hcr k hk0 hz hmin)
  rw [hz] at hfan
  have hstep : FReach h C {fc h m.c1} (fc h (m.alp (bd m 0))) :=
    FReach.step (bd m 0) (FReach.seed rfl) hy0d rfl hc1.1 hc1.2
  exact FReach.trans (fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact hstep) hfan

/-- the darts of the sector at `x¹` strictly between `c1` and `q₀` are not on `ba ∪ P` -/
theorem sector_first_not_I (h : m.IsMullin) (hP : IsPath12 m P) (hs : PSimple h P) (hne : P ≠ [])
    {k : ℕ} (hk0 : 0 < k) (hz : m.sig^[k] (bd m 0) = qd m P 0)
    (hmin : ∀ t, 0 < t → t < k → m.sig^[t] (bd m 0) ≠ qd m P 0) {t : ℕ} (ht0 : 0 < t)
    (htk : t < k) :
    m.sig^[t] (bd m 0) ∉ m.baSeg ++ P ∧ m.alp (m.sig^[t] (bd m 0)) ∉ m.baSeg ++ P := by
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  have hpv0 : pv h P 0 = uv h 0 := pv_zero h hP hne
  have hy0d := bd_mem_dom h 0
  by_contra hnot
  have hon : m.sig^[t] (bd m 0) ∈ m.baSeg ++ P ∨ m.alp (m.sig^[t] (bd m 0)) ∈ m.baSeg ++ P := by
    by_contra hh
    push Not at hh
    exact hnot hh
  have hwd := iterate_sig_mem h hy0d t
  have hvw : vt h (m.sig^[t] (bd m 0)) = pv h P 0 := by
    rw [vt_iterate_sig h hy0d, hpv0]; rfl
  rcases onI_cases h hP hne hs (Nat.zero_le _) hvw hon hwd with ⟨-, e⟩ | ⟨h1, -⟩ |
      ⟨a, haL, hva, e⟩ | ⟨a, ha1, haL, hva, -⟩
  · exact hmin t ht0 htk e
  · omega
  · have : a = 0 := uv_inj h (by omega) (Nat.zero_le _) (hva.trans hpv0)
    subst this
    exact iter_ne_of_min hk0 hz hmin ht0 htk (by rw [Function.iterate_zero, id]; exact e.symm)
  · have : a = 0 := uv_inj h haL (Nat.zero_le _) (hva.trans hpv0)
    omega

end First

end Lens

open Lens in
/-- (H1, right cut map) the external face of the right cut map, the face on the left of the first
dart of `P`, is dual-reachable from the external face of the ambient map avoiding every dart list
contained in the dart set `DR` -/
theorem hext_right (h : m.IsMullin) {P : List D} (hP : IsPath12 m P) (hsimple : PSimple h P)
    {C : List D} (hC : ∀ x ∈ C, rightDartSet h P x) {p1 : D} (hp1 : P.head? = some p1) :
    FReach h C {fc h m.c1} (fc h p1) := by
  have hne : P ≠ [] := by rintro rfl; simp at hp1
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  have hp1' : p1 = qd m P 0 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hn] at hp1
    rw [← Option.some.inj hp1]
    exact (qd_eq_getElem m hn).symm
  subst hp1'
  have hpv0 : pv h P 0 = uv h 0 := pv_zero h hP hne
  by_cases hba : qd m P 0 ∈ m.baSeg
  · obtain ⟨t, ht, he⟩ := (mem_baSeg_iff h).1 hba
    have e1 : uv h t = uv h 0 := by
      rw [← hpv0, pv_lt h hn, ← he]; rfl
    have := uv_inj h (by omega) (Nat.zero_le _) e1
    subst this
    rw [← he]
    exact hext_left h (bd_mem_baSeg h ht) C
  · have hL := baSeg_length_pos h hP hsimple hne
    have hbdP := bd_zero_not_mem h hP hsimple hne hba
    have habdP := alp_bd_zero_not_mem h hP hsimple hne
    have hy0d := bd_mem_dom h 0
    have hbdI : bd m 0 ∈ m.baSeg ++ P := List.mem_append.2 (Or.inl (bd_mem_baSeg h hL))
    have hc1 : bd m 0 ∉ C ∧ m.alp (bd m 0) ∉ C := by
      constructor
      · intro hx
        rcases hC _ hx with h1 | h1 | ⟨h1, -⟩
        · exact hbdP h1
        · exact habdP h1
        · exact h1 (Or.inl hbdI)
      · intro hx
        rcases hC _ hx with h1 | h1 | ⟨h1, -⟩
        · exact habdP h1
        · rw [h.alp_alp hy0d] at h1
          exact hbdP h1
        · exact h1 (Or.inr (by rw [h.alp_alp hy0d]; exact hbdI))
    refine reach_first h hP hsimple hne hc1 ?_
    intro k hk0 hz hmin t ht0 htk
    obtain ⟨hI1, hI2⟩ := sector_first_not_I h hP hsimple hne hk0 hz hmin ht0 htk
    have hq0R : fc h (qd m P 0) ∉ RFaces h (m.baSeg ++ P) := by
      refine left_of_P_not_R h hP hsimple (qd_mem m hn) ⟨hba, fun hab => ?_⟩
      obtain ⟨t, ht, he⟩ := (mem_baSeg_iff h).1 hab
      exact alp_qd_ne_bd h hP hn ht he.symm
    have hgR : ∀ t, 1 ≤ t → t ≤ k → fc h (m.sig^[t] (bd m 0)) ∉ RFaces h (m.baSeg ++ P) := by
      intro t ht1 htk
      have hyd := iterate_sig_mem h hy0d (t - 1)
      have hfan := fan_freach h hyd (k := k - t + 1) (by omega) (fun u hu0 huk => by
        rw [← Function.iterate_add_apply]
        exact sector_first_not_I h hP hsimple hne hk0 hz hmin (by omega) (by omega))
      rw [← Function.iterate_add_apply, show k - t + 1 + (t - 1) = k by omega, hz] at hfan
      have e : fc h (m.sig^[t] (bd m 0)) = fc h (m.alp (m.sig^[t - 1] (bd m 0))) := by
        have : m.sig^[t] (bd m 0) = m.sig (m.sig^[t - 1] (bd m 0)) := by
          rw [← Function.iterate_succ_apply' m.sig (t - 1) (bd m 0)]
          congr 1
          omega
        rw [this, fc_sig h hyd]
      rw [e]
      exact fc_not_rFaces_of_freach hfan hq0R
    have hwd := iterate_sig_mem h hy0d t
    constructor
    · intro hx
      rcases hC _ hx with h1 | h1 | ⟨-, h1⟩
      · exact hI1 (List.mem_append.2 (Or.inr h1))
      · exact hI2 (List.mem_append.2 (Or.inr h1))
      · exact hgR t (by omega) htk.le h1
    · intro hx
      rcases hC _ hx with h1 | h1 | ⟨-, h1⟩
      · exact hI2 (List.mem_append.2 (Or.inr h1))
      · rw [h.alp_alp hwd] at h1
        exact hI1 (List.mem_append.2 (Or.inr h1))
      · have e : fc h (m.alp (m.sig^[t] (bd m 0))) = fc h (m.sig^[t + 1] (bd m 0)) := by
          rw [Function.iterate_succ_apply', fc_sig h hwd]
        rw [e] at h1
        exact hgR (t + 1) (by omega) (by omega) h1


/-! ### (H1): every face is reachable from the external face avoiding `P` -/

namespace Lens

section All

variable {h : m.IsMullin} {P : List D}

/-- the darts at the `i`-th vertex of `P` whose edge is on `P` -/
theorem onP_cases (h : m.IsMullin) (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) {i : ℕ}
    (hi : i ≤ P.length) {x : D} (hv : vt h x = pv h P i) (hx : x ∈ P ∨ m.alp x ∈ P)
    (hxd : x ∈ m.dom) :
    (i < P.length ∧ x = qd m P i) ∨ (1 ≤ i ∧ x = m.alp (qd m P (i - 1))) := by
  rcases hx with hx | hx
  · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hx
    rw [← qd_eq_getElem m hl, ← pv_lt h hl] at hv
    have := pv_inj h hne hs (by omega) hi hv
    subst this
    exact Or.inl ⟨hl, (qd_eq_getElem m hl).symm⟩
  · have hxx : x = m.alp (m.alp x) := (h.alp_alp hxd).symm
    obtain ⟨l, hl, he⟩ := List.getElem_of_mem hx
    rw [← qd_eq_getElem m hl] at he
    rw [← he] at hxx
    rw [hxx, ← pv_succ h hP hl] at hv
    have := pv_inj h hne hs (by omega) hi hv
    refine Or.inr ⟨by omega, ?_⟩
    rw [hxx]
    congr 2
    omega

/-- the left faces of the darts of `P` are reachable from the external face avoiding `P` -/
theorem left_all (h : m.IsMullin) (hP : IsPath12 m P) (hs : PSimple h P) {i : ℕ}
    (hi : i < P.length) : FReach h P {fc h m.c1} (fc h (qd m P i)) := by
  classical
  have hne : P ≠ [] := by rintro rfl; simp at hi
  induction i with
  | zero =>
    have hn : 0 < P.length := hi
    by_cases hba : qd m P 0 ∈ m.baSeg
    · obtain ⟨t, ht, he⟩ := (mem_baSeg_iff h).1 hba
      have e1 : uv h t = uv h 0 := by
        rw [← pv_zero h hP hne, pv_lt h hn, ← he]; rfl
      have := uv_inj h (by omega) (Nat.zero_le _) e1
      subst this
      rw [← he]
      exact hext_left h (bd_mem_baSeg h ht) P
    · refine reach_first h hP hs hne ⟨bd_zero_not_mem h hP hs hne hba,
        alp_bd_zero_not_mem h hP hs hne⟩ ?_
      intro k hk0 hz hmin t ht0 htk
      have := sector_first_not_I h hP hs hne hk0 hz hmin ht0 htk
      exact ⟨fun hx => this.1 (List.mem_append.2 (Or.inr hx)),
        fun hx => this.2 (List.mem_append.2 (Or.inr hx))⟩
  | succ i ih =>
    have IH := ih (by omega)
    have hi' : i < P.length := by omega
    set B := m.alp (qd m P i) with hB
    have hBd : B ∈ m.dom := alp_qd_dom h hP hi'
    have hqd : qd m P (i + 1) ∈ m.dom := qd_dom hP hi
    have hvt : vt h B = vt h (qd m P (i + 1)) := by
      rw [← pv_lt h hi, ← pv_succ h hP hi']
    have hex : ∃ k, 0 < k ∧ m.sig^[k] B = qd m P (i + 1) := exists_pos_iter h hBd hvt hqd
    obtain ⟨hk0, hz⟩ := Nat.find_spec hex
    set k := Nat.find hex with hkdef
    have hmin : ∀ t, 0 < t → t < k → m.sig^[t] B ≠ qd m P (i + 1) := fun t ht0 htk e =>
      Nat.find_min hex htk ⟨ht0, e⟩
    have hcross : ∀ t, 0 < t → t < k → m.sig^[t] B ∉ P ∧ m.alp (m.sig^[t] B) ∉ P := by
      intro t ht0 htk
      by_contra hnot
      have hon : m.sig^[t] B ∈ P ∨ m.alp (m.sig^[t] B) ∈ P := by
        by_contra hh
        push Not at hh
        exact hnot hh
      have hwd := iterate_sig_mem h hBd t
      have hvw : vt h (m.sig^[t] B) = pv h P (i + 1) := by
        rw [vt_iterate_sig h hBd, hvt, pv_lt h hi]
      rcases onP_cases h hP hne hs hi.le hvw hon hwd with ⟨-, e⟩ | ⟨-, e⟩
      · exact hmin t ht0 htk e
      · rw [Nat.add_sub_cancel] at e
        exact iter_ne_of_min hk0 hz hmin ht0 htk (by rw [Function.iterate_zero, id]; exact e.symm)
    have hfan := fan_freach h hBd hk0 hcross
    rw [hz, hB, h.alp_alp (qd_dom hP hi')] at hfan
    exact FReach.trans (fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact IH) hfan

/-- **(H1)** every face is dual-reachable from the external face by a path avoiding the edges
of `P`.  (So the faces of the left set are; the right set `DR` contains `P`, but the faces of
`DR` are not all reachable avoiding `DR` -- see `hext_right`.) -/
theorem freach_P_all (h : m.IsMullin) (hP : IsPath12 m P) (hs : PSimple h P) (f : Fc h) :
    FReach h P {fc h m.c1} f := by
  classical
  have hRsub : ∀ {i}, i < P.length → FReach h P {fc h m.c1} (fc h (m.alp (qd m P i))) := by
    intro i hi
    exact FReach.mono_forbid (fun x hx => List.mem_append.2 (Or.inr hx)) (right_all h hP hs hi)
  -- crossing an edge keeps us inside the reachable set
  have cross : ∀ a ∈ m.dom, (FReach h P {fc h m.c1} (fc h a) ∨
      FReach h P {fc h m.c1} (fc h (m.alp a))) →
      FReach h P {fc h m.c1} (fc h a) ∧ FReach h P {fc h m.c1} (fc h (m.alp a)) := by
    intro a ha hW
    by_cases hP' : a ∈ P ∨ m.alp a ∈ P
    · rcases hP' with hx | hx
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rw [← qd_eq_getElem m hi]
        exact ⟨left_all h hP hs hi, hRsub hi⟩
      · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hx
        rw [← qd_eq_getElem m hi] at he
        have haa : a = m.alp (qd m P i) := by rw [he, h.alp_alp ha]
        refine ⟨?_, ?_⟩
        · rw [haa]; exact hRsub hi
        · rw [← he]; exact left_all h hP hs hi
    · push Not at hP'
      rcases hW with hW | hW
      · exact ⟨hW, FReach.step a hW ha rfl hP'.1 hP'.2⟩
      · refine ⟨?_, hW⟩
        have := FReach.step (h := h) (m.alp a) hW (h.alp_mem ha) rfl hP'.2
          (by rw [h.alp_alp ha]; exact hP'.1)
        rwa [h.alp_alp ha] at this
  have hr := (dualGraph_connected h).preconnected (fc h m.c1) f
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact FReach.seed rfl
  | tail _ hadj ih =>
    rename_i g g'
    obtain ⟨-, hr | hr⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
    · obtain ⟨a, ha, h1, h2⟩ := hr
      have := cross a (mem_ntS.1 ha).1 (Or.inl (by rw [h1]; exact ih))
      rw [← h2]; exact this.2
    · obtain ⟨a, ha, h1, h2⟩ := hr
      have := cross a (mem_ntS.1 ha).1 (Or.inr (by rw [h2]; exact ih))
      rw [← h1]; exact this.1

end All

end Lens


/-! ### Directed geodesics are `PSimple` -/

namespace Lens

section Geo

variable {h : m.IsMullin} {Q : List D}

/-- cutting a loop out of a directed path gives a directed path from `x¹` to `x²` -/
theorem isPath12_shortcut (h : m.IsMullin) (hQ : IsPath12 m Q) (hne : Q ≠ []) {i j : ℕ}
    (hij : i < j) (hj : j ≤ Q.length) (e : pv h Q i = pv h Q j) :
    IsPath12 m (Q.take i ++ Q.drop j) := by
  have hn : 0 < Q.length := List.length_pos_iff.2 hne
  have hch := (dirPath_iff m Q).1 hQ.1
  have hpv0 := pv_zero h hQ hne
  have hpvn := pv_last h hQ hne
  -- the joint relation: `SameVtx (α q_{i-1}) q_j`
  have hlink : ∀ x ∈ (Q.take i).getLast?, ∀ y ∈ (Q.drop j).head?,
      SameVtx m (m.alp x) y := by
    intro x hx y hy
    rw [List.getLast?_take] at hx
    rw [List.head?_drop] at hy
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hx
    simp only [hi0, ↓reduceIte] at hx
    have hi1 : i - 1 < Q.length := by omega
    have hjn : j < Q.length := by
      by_contra hjn
      rw [List.getElem?_eq_none (by omega)] at hy
      simp at hy
    rw [List.getElem?_eq_getElem hi1, Option.some_or, Option.mem_def, Option.some.injEq] at hx
    rw [List.getElem?_eq_getElem hjn, Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    rw [← qd_eq_getElem m hi1, ← qd_eq_getElem m hjn,
      sameVtx_iff_vt h (alp_qd_dom h hQ hi1) (qd_dom hQ hjn), ← pv_succ h hQ hi1, ← pv_lt h hjn,
      Nat.sub_add_cancel (by omega : 1 ≤ i)]
    exact e
  have hDir : DirPath m (Q.take i ++ Q.drop j) := by
    refine (dirPath_iff m _).2 ⟨fun x hx => hQ.1.1 x ?_, ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_of_mem_take hx
      · exact List.mem_of_mem_drop hx
    · rw [List.isChain_append]
      exact ⟨hch.2.take i, hch.2.drop j, hlink⟩
  refine ⟨hDir, ?_, ?_, ?_⟩
  · intro x hx
    rw [List.head?_append, List.head?_take, List.head?_drop] at hx
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, Option.none_or] at hx
      have hjn : j < Q.length := by
        by_contra hjn
        rw [List.getElem?_eq_none (by omega)] at hx
        simp at hx
      rw [List.getElem?_eq_getElem hjn, Option.mem_def, Option.some.injEq] at hx
      subst hx
      rw [← qd_eq_getElem m hjn, sameVtx_iff_vt h h.c1_mem (qd_dom hQ hjn), ← pv_lt h hjn, ← e,
        hpv0]
      rfl
    · have hhd : Q.head? = some Q[0] := by simp [List.head?_eq_getElem?, hn]
      simp only [hi0, ↓reduceIte, hhd, Option.some_or, Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact hQ.2.1 _ hhd
  · intro y hy
    rw [List.getLast?_append, List.getLast?_drop, List.getLast?_take] at hy
    by_cases hjn : j < Q.length
    · have : ¬ Q.length ≤ j := by omega
      simp only [this, ↓reduceIte] at hy
      rw [Option.or_of_isSome] at hy
      · exact hQ.2.2.1 y hy
      · obtain ⟨z, hz⟩ : ∃ z, Q.getLast? = some z := by
          refine ⟨Q[Q.length - 1], ?_⟩
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        rw [hz]; rfl
    · have hjn' : j = Q.length := by omega
      subst hjn'
      by_cases hi0 : i = 0
      · subst hi0
        simp at hy
      · have hi1 : i - 1 < Q.length := by omega
        simp only [le_refl, ↓reduceIte, hi0, Option.none_or, List.getElem?_eq_getElem hi1,
          Option.some_or, Option.mem_def, Option.some.injEq] at hy
        subst hy
        rw [← qd_eq_getElem m hi1, sameVtx_iff_vt h (alp_qd_dom h hQ hi1) h.c2_mem,
          ← pv_succ h hQ hi1, Nat.sub_add_cancel (by omega : 1 ≤ i), e, hpvn, uv_last h]
  · intro hnil
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 hnil
    have hi0 : i = 0 := by
      rcases List.take_eq_nil_iff.1 h1 with h3 | h3
      · exact h3
      · exact absurd h3 hne
    have hjn : j = Q.length := by
      have := List.drop_eq_nil_iff.1 h2
      omega
    subst hi0 hjn
    rw [sameVtx_iff_vt h h.c1_mem h.c2_mem]
    rw [hpv0, hpvn] at e
    rw [uv_last h] at e
    exact e


end Geo

end Lens

/-- a directed geodesic from `x¹` to `x²` has a duplicate-free vertex sequence (non-vacuity of
`PSimple`: a loop could be cut out, giving a shorter path) -/
theorem pSimple_of_isGeo12 (h : m.IsMullin) {Q : List D} (hQ : IsGeo12 m Q) : PSimple h Q := by
  by_cases hne : Q = []
  · subst hne
    exact pSimple_nil h
  unfold PSimple
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hj e
  have hlen := Lens.pvl_length h hne
  have hjn : j ≤ Q.length := by omega
  have hpv : Lens.pv h Q i = Lens.pv h Q j := by
    unfold Lens.pv
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, e]
  have hshort := Lens.isPath12_shortcut h hQ.1 hne hij hjn hpv
  have := hQ.2 _ hshort
  simp only [List.length_append, List.length_take, List.length_drop] at this
  omega


/-- (H1) in the form consumed by `restrict_orient_right`: for any dart list `S ⊆ DR` -/
theorem hext_right_of_subset (h : m.IsMullin) {P : List D} (hP : IsPath12 m P)
    (hsimple : PSimple h P) {S : List D} (hS : ∀ x ∈ S, rightDartSet h P x) {p1 : D}
    (hp1 : P.head? = some p1) :
    ∀ C : List D, (∀ x ∈ C, x ∈ S) → FReach h C {fc h m.c1} (fc h p1) :=
  fun _ hC => hext_right h hP hsimple (fun x hx => hS x (hC x hx)) hp1

/-- (H1) in the form consumed by `restrict_orient_left`: `c ∈ ba` is the first corner of the left
cut map, so its external face is that of `m` whatever the dart list -/
theorem hext_left_of_mem (h : m.IsMullin) {c : D} (hc : c ∈ m.baSeg) :
    ∀ C : List D, FReach h C {fc h m.c1} (fc h c) :=
  fun C => hext_left h hc C

end DirectedUST.Mullin
