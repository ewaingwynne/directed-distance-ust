module

public import DirectedUST.Infrastructure.Mullin.Geodesic.LensR
public import DirectedUST.Infrastructure.Mullin.Geodesic.Lens
public import DirectedUST.Infrastructure.Mullin.Geodesic.Restrict

/-!
# The sector structure of the geodesic cut: `BA` and SEP-LR (packet LG12, generic part)

Generic statements on a Mullin data `m` with a directed geodesic `P` (`IsPath12`, `PSimple`), where
`I = ba ∪ P`, `R̂(I)` is the region of the right cut and `leftDartSet` is the dart set `DL`.

* `arc_arith`: position arithmetic on one cycle of an iterated map.
* `onI_cases_ba`, `onI_vertex`: the darts whose edge is on `ba ∪ P` at a vertex of `ba` off `P`,
  and at an arbitrary vertex.
* `ba_right_not_R` (**BA**): the face on the right of a dart of `ba` that is not on `P` is not in
  `R̂(ba ∪ P)`.  Proof by induction along `ba`: at `x¹` and at inner vertices of `P` through the
  sector at the vertex (`sector_first_not_I`, `no_bad_sector`: the dart lies in the left block),
  at the other vertices of `ba` by the fan lemma across the vertex.
* `rf_cross`, `rf_vertex_const`: membership in `R̂(I)` is constant across darts off `I`.
* `nonI_not_R_ba_vertex`, `sep_lr_gen` (**SEP-LR**): a vertex that carries a dart of `DL` and a dart
  off `DL` lies on `P`.
* `glue_left_step`, `glue_right_step` (**σ-glue**): `σ x` stays in `DL` after a dart of `DL ∖ P`
  and in `DR` after a dart of `P` or of `DR ∖ DL`, except at the two corners of the cut: after
  `α̂ b_ℓ` (the corner `C²`) and before `c¹ = b₀` (the corner `C¹`).
* `zero_sector`, `firstOn_bd_zero`, `sigInv_bd_zero_right`, `firstOn_alp_last`: the two corners.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

section Arith

/-- position arithmetic on one cycle of an iterated map -/
theorem arc_arith {α : Type*} (f : α → α) (y0 z b : α) (hper : y0 ∈ Function.periodicPts f)
    (hby : b ≠ y0) {k e k2 : ℕ} (hz : f^[k] y0 = z) (hb : f^[e] y0 = b)
    (hemin : ∀ s, 0 < s → s < e → f^[s] y0 ≠ b)
    (hk2min : ∀ s, 0 < s → s < k2 → f^[s] b ≠ y0) (hke : k < e) :
    ∀ t, 0 < t → t < k2 → f^[t] b ≠ z := by
  have hN : 0 < Function.minimalPeriod f y0 := Function.minimalPeriod_pos_of_mem_periodicPts hper
  set N := Function.minimalPeriod f y0 with hNdef
  have hfN : f^[N] y0 = y0 := Function.iterate_minimalPeriod
  have heN : e < N := by
    by_contra hge
    push Not at hge
    have h1 : f^[e - N] y0 = b := by
      have h3 : f^[e] y0 = f^[e - N] (f^[N] y0) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      rw [hfN] at h3
      rw [← hb]; exact h3.symm
    rcases Nat.eq_zero_or_pos (e - N) with h0 | h0
    · rw [h0] at h1; exact hby h1.symm
    · exact hemin _ h0 (by omega) h1
  have hkN : k < N := by omega
  have hk2 : k2 ≤ N - e := by
    by_contra hlt
    push Not at hlt
    apply hk2min (N - e) (by omega) hlt
    rw [← hb, ← Function.iterate_add_apply, show N - e + e = N by omega, hfN]
  intro t ht0 htk h
  have h1 : f^[t + e] y0 = f^[k] y0 := by
    rw [Function.iterate_add_apply, hb, h, hz]
  have h2 := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := y0)
    (show t + e ∈ Set.Iio N from by simp; omega) (show k ∈ Set.Iio N from by simpa using hkN) h1
  omega

end Arith

section BA

variable {D : Type} [DecidableEq D] {m : MData D} (h : m.IsMullin) {P : List D}

/-- the darts at a vertex `u_a` of `ba` off `P` whose edge is on `ba ∪ P` -/
theorem onI_cases_ba (hP : IsPath12 m P) {a : ℕ}
    (ha : a ≤ m.baSeg.length) (hvP : ∀ i, i ≤ P.length → pv h P i ≠ uv h a) {x : D}
    (hv : vt h x = uv h a) (hx : x ∈ m.baSeg ++ P ∨ m.alp x ∈ m.baSeg ++ P) (hxd : x ∈ m.dom) :
    (a < m.baSeg.length ∧ x = bd m a) ∨ (1 ≤ a ∧ x = m.alp (bd m (a - 1))) := by
  rcases hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, rfl⟩ := (mem_baSeg_iff h).1 hx
      have := uv_inj h (by omega) ha hv
      subst this
      exact Or.inl ⟨ht, rfl⟩
    · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hx
      rw [← qd_eq_getElem m hl, ← pv_lt h hl] at hv
      exact absurd hv (hvP l hl.le)
  · have hxx : x = m.alp (m.alp x) := (h.alp_alp hxd).symm
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, he⟩ := (mem_baSeg_iff h).1 hx
      rw [← he] at hxx
      rw [hxx, vt_alp_bd] at hv
      have := uv_inj h (by omega) ha hv
      refine Or.inr ⟨by omega, ?_⟩
      rw [hxx]
      congr 2
      omega
    · obtain ⟨l, hl, he⟩ := List.getElem_of_mem hx
      rw [← qd_eq_getElem m hl] at he
      rw [← he] at hxx
      rw [hxx, ← pv_succ h hP hl] at hv
      exact absurd hv (hvP (l + 1) (by omega))

/-- `BA`, at `x¹`: the face on the right of the first dart of `ba` is not in `R̂(ba ∪ P)` -/
theorem ba_right_not_R_zero (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P)
    (hbP : bd m 0 ∉ P) : fc h (m.alp (bd m 0)) ∉ RFaces h (m.baSeg ++ P) := by
  classical
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  have hpv0 : pv h P 0 = uv h 0 := pv_zero h hP hne
  have hq0d : qd m P 0 ∈ m.dom := qd_dom hP hn
  have hy0d := bd_mem_dom h 0
  have hvt : vt h (bd m 0) = vt h (qd m P 0) := by rw [← pv_lt h hn, hpv0]; rfl
  have hex : ∃ k, 0 < k ∧ m.sig^[k] (bd m 0) = qd m P 0 := exists_pos_iter h hy0d hvt hq0d
  obtain ⟨hk0, hz⟩ := Nat.find_spec hex
  set k := Nat.find hex with hkdef
  have hmin : ∀ t, 0 < t → t < k → m.sig^[t] (bd m 0) ≠ qd m P 0 := fun t ht0 htk e =>
    Nat.find_min hex htk ⟨ht0, e⟩
  have hba : qd m P 0 ∉ m.baSeg := by
    intro hmem
    obtain ⟨t, ht, he⟩ := (mem_baSeg_iff h).1 hmem
    have e1 : uv h t = uv h 0 := by rw [← hpv0, pv_lt h hn, ← he]; rfl
    have := uv_inj h (by omega) (Nat.zero_le _) e1
    subst this
    exact hbP (by rw [he]; exact qd_mem m hn)
  have hq0R : fc h (qd m P 0) ∉ RFaces h (m.baSeg ++ P) := by
    refine left_of_P_not_R h hP hs (qd_mem m hn) ⟨hba, fun hab => ?_⟩
    obtain ⟨t, ht, he⟩ := (mem_baSeg_iff h).1 hab
    exact alp_qd_ne_bd h hP hn ht he.symm
  have hfan := fan_freach h hy0d hk0 (fun t ht0 htk =>
    sector_first_not_I h hP hs hne hk0 hz hmin ht0 htk)
  rw [hz] at hfan
  exact fc_not_rFaces_of_freach hfan hq0R


/-- `BA`, at an inner vertex of `P`: the right face of a dart of `ba` off `P` leaving `v_i` is
not in `R̂(ba ∪ P)` (the dart lies in the left block of the vertex). -/
theorem ba_right_not_R_arc (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) {i j : ℕ}
    (hi0 : 0 < i) (hi : i < P.length) (hj : j < m.baSeg.length) (hij : pv h P i = uv h j)
    (hbP : bd m j ∉ P) : fc h (m.alp (bd m j)) ∉ RFaces h (m.baSeg ++ P) := by
  classical
  set y0 := qd m P i with hy0
  have hy0d : y0 ∈ m.dom := qd_dom hP hi
  have hi' : i - 1 < P.length := by omega
  have hvB : vt h y0 = vt h (m.alp (qd m P (i - 1))) := by
    rw [← pv_lt h hi, ← pv_succ h hP hi', Nat.sub_add_cancel hi0]
  have hex : ∃ k, 0 < k ∧ m.sig^[k] y0 = m.alp (qd m P (i - 1)) :=
    exists_pos_iter h hy0d hvB (alp_qd_dom h hP hi')
  obtain ⟨hk0, hz⟩ := Nat.find_spec hex
  set k := Nat.find hex with hkdef
  have hmin : ∀ t, 0 < t → t < k → m.sig^[t] y0 ≠ m.alp (qd m P (i - 1)) := fun t ht0 htk e =>
    Nat.find_min hex htk ⟨ht0, e⟩
  have IH := Lens.right_all h hP hs hi'
  have hj0 : j ≠ 0 := by
    rintro rfl
    have := pv_inj h hne hs hi.le (Nat.zero_le _) (hij.trans (pv_zero h hP hne).symm)
    omega
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hj' : j' < m.baSeg.length := by omega
  set b := bd m (j' + 1) with hb
  have hbd : b ∈ m.dom := bd_mem_dom h _
  have hvt2 : vt h y0 = vt h b := by rw [← pv_lt h hi, hij]; rfl
  have hex2 : ∃ e, 0 < e ∧ m.sig^[e] y0 = b := exists_pos_iter h hy0d hvt2 hbd
  obtain ⟨he0, he⟩ := Nat.find_spec hex2
  set e := Nat.find hex2 with hedef
  have hemin : ∀ t, 0 < t → t < e → m.sig^[t] y0 ≠ b := fun t ht0 hte e' =>
    Nat.find_min hex2 hte ⟨ht0, e'⟩
  have hby : b ≠ y0 := by
    intro hh
    exact hbP (by rw [hh]; exact qd_mem m hi)
  have hek : k < e := by
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · have hprev : m.sig^[e - 1] y0 = m.alp (bd m j') := by
        have hd1 := iterate_sig_mem h hy0d (e - 1)
        have hd2 := h.alp_mem (bd_mem_dom h j')
        apply h.permOn_sig.2 _ hd1 _ hd2
        rw [← Function.iterate_succ_apply' m.sig (e - 1) y0, show (e - 1).succ = e by omega, he, hb,
          bd_succ_eq]
      by_cases he1 : e = 1
      · rw [he1, Nat.sub_self, Function.iterate_zero, id] at hprev
        exact alp_bd_ne_qd h hP hi hj' hprev.symm
      · refine no_bad_sector h hP hs hi0 hi IH hk0 hz hmin (a := j' + 1) hij.symm hj (s := e - 1)
          (by omega) (by omega) ?_
        rw [show e - 1 + 1 = e by omega, he]
    · apply alp_qd_ne_bd h hP hi' hj
      rw [← hz, ← heq, he]
  have hvt3 : vt h b = vt h y0 := hvt2.symm
  have hex3 : ∃ k2, 0 < k2 ∧ m.sig^[k2] b = y0 := exists_pos_iter h hbd hvt3 hy0d
  obtain ⟨hk20, hz2⟩ := Nat.find_spec hex3
  set k2 := Nat.find hex3 with hk2def
  have hk2min : ∀ t, 0 < t → t < k2 → m.sig^[t] b ≠ y0 := fun t ht0 htk e' =>
    Nat.find_min hex3 htk ⟨ht0, e'⟩
  have hper : y0 ∈ Function.periodicPts m.sig := by
    obtain ⟨p, hp0, -, hfix⟩ := h.permOn_sig.exists_period hy0d
    exact ⟨p, hp0, hfix⟩
  have harith := arc_arith m.sig y0 (m.alp (qd m P (i - 1))) b hper hby hz he hemin hk2min hek
  have hcross : ∀ t, 0 < t → t < k2 → m.sig^[t] b ∉ m.baSeg ++ P ∧
      m.alp (m.sig^[t] b) ∉ m.baSeg ++ P := by
    intro t ht0 htk
    by_contra hnot
    have hon : m.sig^[t] b ∈ m.baSeg ++ P ∨ m.alp (m.sig^[t] b) ∈ m.baSeg ++ P := by
      by_contra hh
      push Not at hh
      exact hnot hh
    have hwd := iterate_sig_mem h hbd t
    have hvw : vt h (m.sig^[t] b) = pv h P i := by
      rw [vt_iterate_sig h hbd, hij]; rfl
    rcases onI_cases h hP hne hs hi.le hvw hon hwd with ⟨-, e1⟩ | ⟨-, e1⟩ | ⟨a, haL, hva, e1⟩ |
        ⟨a, ha1, haL, hva, e1⟩
    · exact hk2min t ht0 htk e1
    · exact harith t ht0 htk e1
    · have : a = j' + 1 := uv_inj h (by omega) (by omega) (hva.trans hij)
      subst this
      apply hk2min (k2 - t) (by omega) (by omega)
      have h3 : m.sig^[k2] b = m.sig^[k2 - t] (m.sig^[t] b) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      rw [← hz2, h3, e1]
    · have : a = j' + 1 := uv_inj h (by omega) (by omega) (hva.trans hij)
      subst this
      have h4 : m.sig^[t + 1] b = b := by
        rw [Function.iterate_succ_apply', e1, Nat.add_sub_cancel, hb, bd_succ_eq]
      by_cases ht1 : t + 1 = k2
      · rw [ht1] at h4
        exact hby (by rw [← h4, hz2])
      · apply hk2min (k2 - (t + 1)) (by omega) (by omega)
        have h3 : m.sig^[k2] b = m.sig^[k2 - (t + 1)] (m.sig^[t + 1] b) := by
          rw [← Function.iterate_add_apply]; congr 1; omega
        rw [← hz2, h3, h4]
  have hfan := fan_freach h hbd hk20 hcross
  rw [hz2] at hfan
  have hqb : qd m P i ∉ m.baSeg := by
    intro hmem
    obtain ⟨t, ht, he'⟩ := (mem_baSeg_iff h).1 hmem
    have e1 : uv h t = uv h (j' + 1) := by rw [← hij, pv_lt h hi, ← he']; rfl
    have := uv_inj h (by omega) (by omega) e1
    subst this
    exact hbP (by rw [hb, he']; exact qd_mem m hi)
  have hq : fc h (qd m P i) ∉ RFaces h (m.baSeg ++ P) :=
    left_of_P_not_R h hP hs (qd_mem m hi) ⟨hqb, fun hab => by
      obtain ⟨t, ht, he'⟩ := (mem_baSeg_iff h).1 hab
      exact alp_qd_ne_bd h hP hi ht he'.symm⟩
  exact fc_not_rFaces_of_freach hfan hq


/-- **`BA`.**  The face on the right of a dart of `ba` that is not on `P` is not in `R̂(ba ∪ P)`:
the right faces of the darts of `ba ∖ P` are on the left of the cut. -/
theorem ba_right_not_R (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) :
    ∀ j, j < m.baSeg.length → bd m j ∉ P →
      fc h (m.alp (bd m j)) ∉ RFaces h (m.baSeg ++ P) := by
  classical
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj hbP
  by_cases hcom : ∃ i, i ≤ P.length ∧ pv h P i = uv h j
  · obtain ⟨i, hi, hij⟩ := hcom
    have hiL : i ≠ P.length := by
      intro e
      rw [e, pv_last h hP hne] at hij
      have := uv_inj h le_rfl hj.le hij
      omega
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      rw [pv_zero h hP hne] at hij
      have := uv_inj h (Nat.zero_le _) hj.le hij
      subst this
      exact ba_right_not_R_zero h hP hne hs hbP
    · exact ba_right_not_R_arc h hP hne hs hi0 (by omega) hj hij hbP
  · push Not at hcom
    have hj0 : j ≠ 0 := by
      rintro rfl
      exact hcom 0 (Nat.zero_le _) (pv_zero h hP hne)
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hj' : j' < m.baSeg.length := by omega
    have hbP' : bd m j' ∉ P := by
      intro hmem
      obtain ⟨l, hl, he⟩ := List.getElem_of_mem hmem
      rw [← qd_eq_getElem m hl] at he
      apply hcom (l + 1) (by omega)
      rw [pv_succ h hP hl, he, vt_alp_bd]
    have IH := ih j' (by omega) hj' hbP'
    set b := bd m (j' + 1) with hb
    have hbd : b ∈ m.dom := bd_mem_dom h _
    have hab : m.alp (bd m j') ∈ m.dom := h.alp_mem (bd_mem_dom h _)
    have hvt : vt h b = vt h (m.alp (bd m j')) := by rw [vt_alp_bd]; rfl
    have hex : ∃ k, 0 < k ∧ m.sig^[k] b = m.alp (bd m j') := exists_pos_iter h hbd hvt hab
    obtain ⟨hk0, hz⟩ := Nat.find_spec hex
    set k := Nat.find hex with hkdef
    have hmin : ∀ t, 0 < t → t < k → m.sig^[t] b ≠ m.alp (bd m j') := fun t ht0 htk e' =>
      Nat.find_min hex htk ⟨ht0, e'⟩
    have hcross : ∀ t, 0 < t → t < k → m.sig^[t] b ∉ m.baSeg ++ P ∧
        m.alp (m.sig^[t] b) ∉ m.baSeg ++ P := by
      intro t ht0 htk
      by_contra hnot
      have hon : m.sig^[t] b ∈ m.baSeg ++ P ∨ m.alp (m.sig^[t] b) ∈ m.baSeg ++ P := by
        by_contra hh
        push Not at hh
        exact hnot hh
      have hwd := iterate_sig_mem h hbd t
      have hvw : vt h (m.sig^[t] b) = uv h (j' + 1) := by
        rw [vt_iterate_sig h hbd]; rfl
      rcases onI_cases_ba h hP hj.le hcom hvw hon hwd with ⟨-, e1⟩ | ⟨-, e1⟩
      · apply hmin (k - t) (by omega) (by omega)
        have h3 : m.sig^[k] b = m.sig^[k - t] (m.sig^[t] b) := by
          rw [← Function.iterate_add_apply]; congr 1; omega
        rw [← hz, h3, e1]
      · exact hmin t ht0 htk (by rw [e1]; rfl)
    have hfan := fan_freach h hbd hk0 hcross
    rw [hz] at hfan
    exact fc_not_rFaces_of_freach hfan IH


end BA

section Sep

variable {D : Type} [DecidableEq D] {m : MData D} (h : m.IsMullin) {P : List D}

/-- crossing an edge off `I` does not change membership in `R̂(I)` -/
theorem rf_cross {I : List D} {z : D} (hz : z ∈ m.dom) (h1 : z ∉ I) (h2 : m.alp z ∉ I) :
    fc h (m.alp z) ∈ RFaces h I ↔ fc h z ∈ RFaces h I := by
  constructor
  · intro hR
    have := FReach.step (h := h) (m.alp z) hR (h.alp_mem hz) rfl h2
      (by rw [h.alp_alp hz]; exact h1)
    rwa [h.alp_alp hz] at this
  · intro hR
    exact FReach.step (h := h) z hR hz rfl h1 h2

/-- if every dart at the vertex of `y` is off `I`, membership in `R̂(I)` of the face of a dart is
constant on the vertex -/
theorem rf_vertex_const {I : List D} {x y : D} (hyd : y ∈ m.dom) (hxd : x ∈ m.dom)
    (hv : vt h y = vt h x)
    (hall : ∀ z, z ∈ m.dom → vt h z = vt h y → z ∉ I ∧ m.alp z ∉ I) :
    fc h x ∈ RFaces h I ↔ fc h y ∈ RFaces h I := by
  obtain ⟨k, rfl⟩ := (vt_eq_iff h hyd hxd).1 hv
  clear hxd hv
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    have hz := iterate_sig_mem h hyd k
    have hzv : vt h (m.sig^[k] y) = vt h y := vt_iterate_sig h hyd k
    rw [Function.iterate_succ_apply', fc_sig h hz,
      rf_cross h hz (hall _ hz hzv).1 (hall _ hz hzv).2]
    exact ih


/-- a dart whose edge is on `ba ∪ P` sits at a vertex of `ba` or of `P` -/
theorem onI_vertex (hP : IsPath12 m P) {x : D} (hxd : x ∈ m.dom)
    (hx : x ∈ m.baSeg ++ P ∨ m.alp x ∈ m.baSeg ++ P) :
    (∃ a, a ≤ m.baSeg.length ∧ uv h a = vt h x) ∨ (∃ i, i ≤ P.length ∧ pv h P i = vt h x) := by
  rcases hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, rfl⟩ := (mem_baSeg_iff h).1 hx
      exact Or.inl ⟨t, ht.le, rfl⟩
    · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hx
      rw [← qd_eq_getElem m hl]
      exact Or.inr ⟨l, hl.le, (pv_lt h hl)⟩
  · have hxx : x = m.alp (m.alp x) := (h.alp_alp hxd).symm
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, he⟩ := (mem_baSeg_iff h).1 hx
      rw [← he] at hxx
      refine Or.inl ⟨t + 1, ht, ?_⟩
      rw [hxx, vt_alp_bd]
    · obtain ⟨l, hl, he⟩ := List.getElem_of_mem hx
      rw [← qd_eq_getElem m hl] at he
      rw [← he] at hxx
      refine Or.inr ⟨l + 1, hl, ?_⟩
      rw [hxx, pv_succ h hP hl]

/-- at a vertex of `ba` off `P`, the face on the left of a dart off `ba ∪ P` is not in
`R̂(ba ∪ P)` -/
theorem nonI_not_R_ba_vertex (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) {a : ℕ}
    (haL : a < m.baSeg.length) (hvP : ∀ i, i ≤ P.length → pv h P i ≠ uv h a) {y : D}
    (hyd : y ∈ m.dom) (hv : vt h y = uv h a) (hy1 : y ∉ m.baSeg ++ P)
    (_hy2 : m.alp y ∉ m.baSeg ++ P) : fc h y ∉ RFaces h (m.baSeg ++ P) := by
  classical
  set d := bd m a with hd
  have hdd : d ∈ m.dom := bd_mem_dom h a
  have hbP : d ∉ P := by
    intro hmem
    obtain ⟨l, hl, he⟩ := List.getElem_of_mem hmem
    rw [← qd_eq_getElem m hl] at he
    apply hvP l hl.le
    rw [pv_lt h hl, he]; rfl
  have hBA := ba_right_not_R h hP hne hs a haL hbP
  have hyd' : y ≠ d := fun e => hy1 (List.mem_append.2 (Or.inl (e ▸ bd_mem_baSeg h haL)))
  have hvt : vt h d = vt h y := by rw [hv]; rfl
  have hex : ∃ k, 0 < k ∧ m.sig^[k] d = y := exists_pos_iter h hdd hvt hyd
  obtain ⟨hk0, hz⟩ := Nat.find_spec hex
  set k := Nat.find hex with hkdef
  have hmin : ∀ t, 0 < t → t < k → m.sig^[t] d ≠ y := fun t ht0 htk e' =>
    Nat.find_min hex htk ⟨ht0, e'⟩
  have hcross : ∀ t, 0 < t → t < k → m.sig^[t] d ∉ m.baSeg ++ P ∧
      m.alp (m.sig^[t] d) ∉ m.baSeg ++ P := by
    intro t ht0 htk
    by_contra hnot
    have hon : m.sig^[t] d ∈ m.baSeg ++ P ∨ m.alp (m.sig^[t] d) ∈ m.baSeg ++ P := by
      by_contra hh
      push Not at hh
      exact hnot hh
    have hwd := iterate_sig_mem h hdd t
    have hvw : vt h (m.sig^[t] d) = uv h a := by rw [vt_iterate_sig h hdd]; rfl
    rcases onI_cases_ba h hP haL.le hvP hvw hon hwd with ⟨-, e1⟩ | ⟨ha1, e1⟩
    · apply hmin (k - t) (by omega) (by omega)
      have h3 : m.sig^[k] d = m.sig^[k - t] (m.sig^[t] d) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      rw [← hz, h3, e1]
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have h4 : m.sig^[t + 1] d = d := by
        rw [Function.iterate_succ_apply', e1, Nat.add_sub_cancel, hd, bd_succ_eq]
      by_cases ht1 : t + 1 = k
      · rw [ht1] at h4
        exact hyd' (by rw [← hz, h4])
      · apply hmin (k - (t + 1)) (by omega) (by omega)
        have h3 : m.sig^[k] d = m.sig^[k - (t + 1)] (m.sig^[t + 1] d) := by
          rw [← Function.iterate_add_apply]; congr 1; omega
        rw [← hz, h3, h4]
  have hfan := fan_freach h hdd hk0 hcross
  rw [hz] at hfan
  exact fc_not_rFaces_of_freach (FReach.symm hfan) hBA

/-- **SEP-LR (generic).**  A vertex that carries a dart of the left set and a dart off the left set
lies on `P`. -/
theorem sep_lr_gen (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) {x y : D}
    (hxd : x ∈ m.dom) (hyd : y ∈ m.dom) (hxL : leftDartSet h P x) (hyL : ¬ leftDartSet h P y)
    (hv : vt h x = vt h y) : ∃ i, i ≤ P.length ∧ pv h P i = vt h x := by
  classical
  by_contra hno
  push Not at hno
  unfold leftDartSet at hxL hyL
  push Not at hyL
  obtain ⟨hy1, hy2, hyR⟩ := hyL
  by_cases hba : ∃ a, a ≤ m.baSeg.length ∧ uv h a = vt h x
  · obtain ⟨a, ha, hax⟩ := hba
    have haL : a < m.baSeg.length := by
      rcases ha.lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        rw [h1] at hax
        exact hno _ le_rfl ((pv_last h hP hne).trans hax)
    exact (nonI_not_R_ba_vertex h hP hne hs haL (fun i hi e => hno i hi (e.trans hax))
      hyd (hv.symm.trans hax.symm) hy1 hy2) hyR
  · push Not at hba
    have hall : ∀ z, z ∈ m.dom → vt h z = vt h x → z ∉ m.baSeg ++ P ∧ m.alp z ∉ m.baSeg ++ P := by
      intro z hzd hzv
      have hcase : ¬ (z ∈ m.baSeg ++ P ∨ m.alp z ∈ m.baSeg ++ P) := by
        intro hz
        rcases onI_vertex h hP hzd hz with ⟨a, ha, e⟩ | ⟨i, hi, e⟩
        · exact hba a ha (e.trans hzv)
        · exact hno i hi (e.trans hzv)
      push Not at hcase
      exact hcase
    have e1 := rf_vertex_const h (I := m.baSeg ++ P) hxd hyd hv hall
    rcases hxL with hx | hx | hx
    · exact (hall x hxd rfl).1 hx
    · exact (hall x hxd rfl).2 hx
    · exact hx (e1.1 hyR)

end Sep

section Glue

variable {D : Type} [DecidableEq D] {m : MData D} (h : m.IsMullin) {P : List D}

/-- `σ x` is again in the left set after a left-set dart off `P`, except after the last reversed
dart of `ba` (the corner `C²`). -/
theorem glue_left_step (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) {x : D}
    (hxd : x ∈ m.dom) (hxL : leftDartSet h P x) (hxP : x ∉ P) :
    leftDartSet h P (m.sig x) ∨ ∃ t, t + 1 = m.baSeg.length ∧ x = m.alp (bd m t) := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨hnL, hnE⟩ := hno
  unfold leftDartSet at hnL
  push Not at hnL
  obtain ⟨hy1, hy2, hyR⟩ := hnL
  have hκ : fc h (m.alp x) ∈ RFaces h (m.baSeg ++ P) := by
    rw [← fc_sig h hxd]; exact hyR
  -- the dart `x = α bd t` case
  have hcase_alp : ∀ t, t < m.baSeg.length → x = m.alp (bd m t) → False := by
    intro t ht hx
    have hs1 : m.sig x = bd m (t + 1) := by rw [hx, bd_succ_eq]
    by_cases ht1 : t + 1 < m.baSeg.length
    · exact hy1 (List.mem_append.2 (Or.inl (by rw [hs1]; exact bd_mem_baSeg h ht1)))
    · exact hnE t (by omega) hx
  by_cases hEI : x ∈ m.baSeg ++ P ∨ m.alp x ∈ m.baSeg ++ P
  · rcases hEI with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨t, ht, rfl⟩ := (mem_baSeg_iff h).1 hx
        exact ba_right_not_R h hP hne hs t ht hxP hκ
      · exact hxP hx
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨t, ht, he⟩ := (mem_baSeg_iff h).1 hx
        exact hcase_alp t ht (by rw [he, h.alp_alp hxd])
      · obtain ⟨l, hl, he⟩ := List.getElem_of_mem hx
        rw [← qd_eq_getElem m hl] at he
        by_cases hqb : qd m P l ∈ m.baSeg
        · obtain ⟨t, ht, he'⟩ := (mem_baSeg_iff h).1 hqb
          exact hcase_alp t ht (by rw [he', he, h.alp_alp hxd])
        · have hq := left_of_P_not_R h hP hs (qd_mem m hl)
            ⟨hqb, fun hab => by
              obtain ⟨t, ht, he''⟩ := (mem_baSeg_iff h).1 hab
              exact alp_qd_ne_bd h hP hl ht he''.symm⟩
          apply hq
          rw [he]
          exact hκ
  · push Not at hEI
    have hxR : fc h x ∉ RFaces h (m.baSeg ++ P) := by
      rcases hxL with h1 | h1 | h1
      · exact absurd h1 hEI.1
      · exact absurd h1 hEI.2
      · exact h1
    exact hxR ((rf_cross h hxd hEI.1 hEI.2).1 hκ)

/-- `σ x` is again in the right set after a dart of `P` or a right-only dart, except when `σ x` is
the first dart `c¹` of `ba`, which is not on `P`. -/
theorem glue_right_step (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) {x : D}
    (hxd : x ∈ m.dom) (hx : x ∈ P ∨ (rightDartSet h P x ∧ ¬ leftDartSet h P x)) :
    rightDartSet h P (m.sig x) ∨ (m.sig x = bd m 0 ∧ bd m 0 ∉ P) := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨hnR, hnE⟩ := hno
  unfold rightDartSet at hnR
  push Not at hnR
  obtain ⟨hy1, hy2, hy3⟩ := hnR
  have hκ : fc h (m.alp x) ∈ RFaces h (m.baSeg ++ P) := by
    rcases hx with hx | ⟨hxR, hxL⟩
    · exact right_of_P_in_R_all h hP hs hx
    · unfold leftDartSet at hxL
      push Not at hxL
      obtain ⟨h1, h2, h3⟩ := hxL
      exact (rf_cross h hxd h1 h2).2 h3
  have hRy : fc h (m.sig x) ∈ RFaces h (m.baSeg ++ P) := by rw [fc_sig h hxd]; exact hκ
  have hEIy : m.sig x ∈ m.baSeg ++ P ∨ m.alp (m.sig x) ∈ m.baSeg ++ P := by
    by_contra hh
    push Not at hh
    exact hy3 ⟨hh.1, hh.2⟩ hRy
  have hxs := h.sig_mem hxd
  rcases hEIy with hy | hy
  · rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨t, ht, he⟩ := (mem_baSeg_iff h).1 hy
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · exact hy1 (he ▸ hnE he.symm)
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have hxe : x = m.alp (bd m t') := by
          apply h.permOn_sig.2 _ hxd _ (h.alp_mem (bd_mem_dom h t'))
          rw [← bd_succ_eq, he]
        have hbt' : t' < m.baSeg.length := by omega
        have hx' := hx
        rcases hx' with hxP | ⟨-, hxL⟩
        · exact alp_bd_not_orient h hbt' (hxe ▸ hP.1.1 x hxP)
        · apply hxL
          right; left
          rw [hxe, h.alp_alp (bd_mem_dom h _)]
          exact List.mem_append.2 (Or.inl (bd_mem_baSeg h hbt'))
    · exact hy1 hy
  · rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨t, ht, he⟩ := (mem_baSeg_iff h).1 hy
      have hbP : bd m t ∉ P := fun hmem => hy2 (he ▸ hmem)
      have hyy : m.sig x = m.alp (bd m t) := by rw [he, h.alp_alp hxs]
      exact ba_right_not_R h hP hne hs t ht hbP (hyy ▸ hRy)
    · exact hy2 hy


/-- the sector at `x¹` between `c¹ = b₀` and the first dart `q₀` of `P` (when `b₀ ∉ P`): it holds no
dart on `ba ∪ P`, and every face on its corners is off `R̂(ba ∪ P)` -/
theorem zero_sector (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) (hbP : bd m 0 ∉ P) :
    ∃ k, 0 < k ∧ m.sig^[k] (bd m 0) = qd m P 0 ∧
      (∀ t, 0 < t → t < k → m.sig^[t] (bd m 0) ≠ qd m P 0) ∧
      (∀ t, 0 < t → t < k → m.sig^[t] (bd m 0) ∉ m.baSeg ++ P ∧
        m.alp (m.sig^[t] (bd m 0)) ∉ m.baSeg ++ P) ∧
      (∀ t, 1 ≤ t → t ≤ k → fc h (m.sig^[t] (bd m 0)) ∉ RFaces h (m.baSeg ++ P)) := by
  classical
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  have hpv0 : pv h P 0 = uv h 0 := pv_zero h hP hne
  have hq0d : qd m P 0 ∈ m.dom := qd_dom hP hn
  have hy0d := bd_mem_dom h 0
  have hvt : vt h (bd m 0) = vt h (qd m P 0) := by rw [← pv_lt h hn, hpv0]; rfl
  have hex : ∃ k, 0 < k ∧ m.sig^[k] (bd m 0) = qd m P 0 := exists_pos_iter h hy0d hvt hq0d
  obtain ⟨hk0, hz⟩ := Nat.find_spec hex
  set k := Nat.find hex with hkdef
  have hmin : ∀ t, 0 < t → t < k → m.sig^[t] (bd m 0) ≠ qd m P 0 := fun t ht0 htk e =>
    Nat.find_min hex htk ⟨ht0, e⟩
  have hba : qd m P 0 ∉ m.baSeg := by
    intro hmem
    obtain ⟨t, ht, he⟩ := (mem_baSeg_iff h).1 hmem
    have e1 : uv h t = uv h 0 := by rw [← hpv0, pv_lt h hn, ← he]; rfl
    have := uv_inj h (by omega) (Nat.zero_le _) e1
    subst this
    exact hbP (by rw [he]; exact qd_mem m hn)
  have hq0R : fc h (qd m P 0) ∉ RFaces h (m.baSeg ++ P) := by
    refine left_of_P_not_R h hP hs (qd_mem m hn) ⟨hba, fun hab => ?_⟩
    obtain ⟨t, ht, he⟩ := (mem_baSeg_iff h).1 hab
    exact alp_qd_ne_bd h hP hn ht he.symm
  refine ⟨k, hk0, hz, hmin, fun t ht0 htk => sector_first_not_I h hP hs hne hk0 hz hmin ht0 htk, ?_⟩
  intro t ht1 htk
  have hyd := iterate_sig_mem h hy0d (t - 1)
  have hfan := fan_freach h hyd (k := k - t + 1) (by omega) (fun u hu0 huk => by
    rw [← Function.iterate_add_apply]
    exact sector_first_not_I h hP hs hne hk0 hz hmin (by omega) (by omega))
  rw [← Function.iterate_add_apply, show k - t + 1 + (t - 1) = k by omega, hz] at hfan
  have e : fc h (m.sig^[t] (bd m 0)) = fc h (m.alp (m.sig^[t - 1] (bd m 0))) := by
    have : m.sig^[t] (bd m 0) = m.sig (m.sig^[t - 1] (bd m 0)) := by
      rw [← Function.iterate_succ_apply' m.sig (t - 1) (bd m 0)]
      congr 1
      omega
    rw [this, fc_sig h hyd]
  rw [e]
  exact fc_not_rFaces_of_freach hfan hq0R

/-- the first dart of `DR` met from `c¹ = b₀` is the first dart `q₀` of `P` -/
theorem firstOn_bd_zero (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) {S : List D}
    (hS : ∀ z, z ∈ S ↔ z ∈ m.dom ∧ rightDartSet h P z) :
    firstOn m S (bd m 0) = some (qd m P 0) := by
  classical
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  have hq0S : qd m P 0 ∈ S := (hS _).2 ⟨qd_dom hP hn, Or.inl (qd_mem m hn)⟩
  rw [firstOn_eq_some_iff h.permOn_sig (bd_mem_dom h 0)]
  by_cases hb : bd m 0 ∈ P
  · obtain ⟨l, hl, he⟩ := List.getElem_of_mem hb
    rw [← qd_eq_getElem m hl] at he
    have e1 : pv h P l = pv h P 0 := by rw [pv_lt h hl, he, pv_zero h hP hne]; rfl
    have := pv_inj h hne hs hl.le (Nat.zero_le _) e1
    subst this
    exact ⟨hq0S, 0, by simpa using he.symm, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · obtain ⟨k, hk0, hz, hmin, hcr, hR⟩ := zero_sector h hP hne hs hb
    refine ⟨hq0S, k, hz, fun j hj hjS => ?_⟩
    obtain ⟨hjd, hjR⟩ := (hS _).1 hjS
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [Function.iterate_zero, id] at hjR
      rcases hjR with h1 | h1 | ⟨h1, -⟩
      · exact hb h1
      · exact alp_bd_zero_not_mem h hP hs hne h1
      · exact h1 (Or.inl (List.mem_append.2
          (Or.inl (bd_mem_baSeg h (baSeg_length_pos h hP hs hne)))))
    · rcases hjR with h1 | h1 | ⟨-, h1⟩
      · exact (hcr j hj0 hj).1 (List.mem_append.2 (Or.inr h1))
      · exact (hcr j hj0 hj).2 (List.mem_append.2 (Or.inr h1))
      · exact hR j hj0 hj.le h1


/-- the predecessor of `c¹` in the rotation at `x¹` lies in the right set -/
theorem sigInv_bd_zero_right (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) :
    rightDartSet h P (m.sigInv (bd m 0)) := by
  classical
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  have hbd := bd_mem_dom h 0
  set w := m.sigInv (bd m 0) with hw
  have hwd : w ∈ m.dom := h.sigInv_mem hbd
  have hsw : m.sig w = bd m 0 := h.sig_sigInv hbd
  have hκ : fc h (m.alp w) ∈ RFaces h (m.baSeg ++ P) := by
    have : fc h (m.alp w) = fc h m.c1 := by rw [← fc_sig h hwd, hsw]; rfl
    rw [this]
    exact FReach.seed rfl
  by_cases hEI : w ∈ m.baSeg ++ P ∨ m.alp w ∈ m.baSeg ++ P
  · have hv : vt h w = pv h P 0 := by
      rw [hw, vt_sigInv h hbd, pv_zero h hP hne]; rfl
    rcases onI_cases h hP hne hs (Nat.zero_le _) hv hEI hwd with ⟨-, e⟩ | ⟨h1, -⟩ |
        ⟨a, haL, hva, e⟩ | ⟨a, ha1, haL, hva, -⟩
    · exact Or.inl (e ▸ qd_mem m hn)
    · omega
    · have : a = 0 := uv_inj h (by omega) (Nat.zero_le _) (hva.trans (pv_zero h hP hne))
      subst this
      left
      have hfix : m.sig (bd m 0) = bd m 0 := by
        have h3 := hsw
        rw [e] at h3
        exact h3
      obtain ⟨k, hk⟩ := (vt_eq_iff h hbd (qd_dom hP hn)).1
        (by rw [← pv_lt h hn, pv_zero h hP hne]; rfl)
      rw [Function.iterate_fixed hfix] at hk
      rw [e, hk]
      exact qd_mem m hn
    · have : a = 0 := uv_inj h haL (Nat.zero_le _) (hva.trans (pv_zero h hP hne))
      omega
  · push Not at hEI
    refine Or.inr (Or.inr ⟨fun hh => ?_, (rf_cross h hwd hEI.1 hEI.2).1 hκ⟩)
    rcases hh with hh | hh
    · exact hEI.1 hh
    · exact hEI.2 hh


/-- the corner `C²`: the first dart of `DR` met after the reversed last dart of `P` is
`σ (α b_ℓ)` -/
theorem firstOn_alp_last (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) {S : List D}
    (hS : ∀ z, z ∈ S ↔ z ∈ m.dom ∧ rightDartSet h P z) :
    firstOn m S (m.sig (m.alp (qd m P (P.length - 1)))) =
      some (m.sig (m.alp (bd m (m.baSeg.length - 1)))) := by
  classical
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  have hL := baSeg_length_pos h hP hs hne
  set pl := qd m P (P.length - 1) with hpl
  set bl := bd m (m.baSeg.length - 1) with hbl
  have hpld : pl ∈ m.dom := qd_dom hP (by omega)
  have hbld : bl ∈ m.dom := bd_mem_dom h _
  have hplm : pl ∈ P := qd_mem m (by omega)
  have hvx : vt h (m.alp pl) = pv h P P.length := by rw [pv_n h hne]
  have hvb : vt h (m.alp bl) = pv h P P.length := by
    rw [pv_last h hP hne, hbl, vt_alp_bd, Nat.sub_add_cancel hL]
  have hapd : m.alp pl ∈ m.dom := h.alp_mem hpld
  have habd : m.alp bl ∈ m.dom := h.alp_mem hbld
  have hcd : m.sig (m.alp bl) ∈ m.dom := h.sig_mem habd
  have hblL : bl ∈ m.baSeg := bd_mem_baSeg h (by omega)
  -- the corner dart `c₂` lies in the right set
  have hC : rightDartSet h P (m.sig (m.alp bl)) := by
    have hfc : fc h (m.sig (m.alp bl)) = fc h m.c1 := by
      rw [fc_sig h habd, h.alp_alp hbld]
      exact fc_bd h (by omega)
    by_cases hEI : m.sig (m.alp bl) ∈ m.baSeg ++ P ∨ m.alp (m.sig (m.alp bl)) ∈ m.baSeg ++ P
    · have hv : vt h (m.sig (m.alp bl)) = pv h P P.length := by
        rw [vt_sig h habd, hvb]
      rcases onI_cases h hP hne hs le_rfl hv hEI hcd with ⟨h1, -⟩ | ⟨-, e⟩ | ⟨a, haL, hva, -⟩ |
          ⟨a, ha1, haL, hva, e⟩
      · omega
      · right; left
        rw [e, h.alp_alp (qd_dom hP (by omega))]
        exact qd_mem m (by omega)
      · have := uv_inj h haL.le le_rfl (hva.trans (pv_last h hP hne))
        omega
      · have haL' := uv_inj h haL le_rfl (hva.trans (pv_last h hP hne))
        subst haL'
        right; left
        have hcc : m.sig (m.alp bl) = m.alp bl := by rw [e]
        -- `α b_ℓ` is the only dart at `x²`, so `α pl = α bl`
        obtain ⟨k, hk⟩ := (vt_eq_iff h habd hapd).1 (hvb.trans hvx.symm)
        rw [Function.iterate_fixed hcc] at hk
        have hpb : pl = bl := by
          have := congrArg m.alp hk
          rwa [h.alp_alp hpld, h.alp_alp hbld, eq_comm] at this
        rw [e, h.alp_alp hbld, ← hpb]
        exact hplm
    · push Not at hEI
      refine Or.inr (Or.inr ⟨fun hh => ?_, ?_⟩)
      · rcases hh with hh | hh
        · exact hEI.1 hh
        · exact hEI.2 hh
      · rw [hfc]; exact FReach.seed rfl
  by_cases hhug : m.alp pl = m.alp bl
  · rw [hhug, firstOn_eq_some_iff h.permOn_sig hcd]
    exact ⟨(hS _).2 ⟨hcd, hC⟩, 0, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · have hex : ∃ k, 0 < k ∧ m.sig^[k] (m.alp pl) = m.alp bl :=
      exists_pos_iter h hapd (hvx.trans hvb.symm) habd
    obtain ⟨hk0, hz⟩ := Nat.find_spec hex
    set k := Nat.find hex with hkdef
    have hmin : ∀ t, 0 < t → t < k → m.sig^[t] (m.alp pl) ≠ m.alp bl := fun t ht0 htk e =>
      Nat.find_min hex htk ⟨ht0, e⟩
    -- the only dart of `P ∪ αP` at `x²` is `α pl`
    have hP2 : ∀ t, 0 < t → t < k →
        m.sig^[t] (m.alp pl) ∉ P ∧ m.alp (m.sig^[t] (m.alp pl)) ∉ P := by
      intro t ht0 htk
      have hwd := iterate_sig_mem h hapd t
      have hvw : vt h (m.sig^[t] (m.alp pl)) = pv h P P.length := by
        rw [vt_iterate_sig h hapd, hvx]
      have hne' : m.sig^[t] (m.alp pl) ≠ m.alp pl := by
        intro e
        apply hmin (k - t) (by omega) (by omega)
        have h3 : m.sig^[k] (m.alp pl) = m.sig^[k - t] (m.sig^[t] (m.alp pl)) := by
          rw [← Function.iterate_add_apply]; congr 1; omega
        rw [← hz, h3, e]
      constructor
      · intro hmem
        rcases onP_cases h hP hne hs le_rfl hvw (Or.inl hmem) hwd with ⟨h1, -⟩ | ⟨-, e⟩
        · omega
        · exact hne' (by rw [e])
      · intro hmem
        rcases onP_cases h hP hne hs le_rfl hvw (Or.inr hmem) hwd with ⟨h1, -⟩ | ⟨-, e⟩
        · omega
        · exact hne' (by rw [e])
    have hD : ∀ t, t < k → leftDartSet h P (m.sig^[t] (m.alp pl)) := by
      intro t
      induction t with
      | zero =>
        intro _
        right; left
        rw [Function.iterate_zero, id, h.alp_alp hpld]
        exact List.mem_append.2 (Or.inr hplm)
      | succ t ih =>
        intro htk
        have hwd := iterate_sig_mem h hapd t
        have hnP : m.sig^[t] (m.alp pl) ∉ P := by
          rcases Nat.eq_zero_or_pos t with rfl | ht0
          · intro hmem
            obtain ⟨l, hl, he⟩ := List.getElem_of_mem hmem
            rw [← qd_eq_getElem m hl] at he
            exact alp_qd_ne_qd h hP hne hs (show P.length - 1 < P.length by omega) hl (by
              rw [Function.iterate_zero, id] at he; exact he.symm)
          · exact (hP2 t ht0 (by omega)).1
        rcases glue_left_step h hP hne hs hwd (ih (by omega)) hnP with hL' | ⟨t', ht', e⟩
        · rw [Function.iterate_succ_apply']; exact hL'
        · exfalso
          have : t' = m.baSeg.length - 1 := by omega
          subst this
          rcases Nat.eq_zero_or_pos t with rfl | ht0
          · exact hhug (by rw [Function.iterate_zero, id] at e; exact e)
          · exact hmin t ht0 (by omega) e
    rw [firstOn_eq_some_iff h.permOn_sig (h.sig_mem hapd)]
    refine ⟨(hS _).2 ⟨hcd, hC⟩, k, ?_, fun j hj hjS => ?_⟩
    · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hz]
    · obtain ⟨-, hjR⟩ := (hS _).1 hjS
      rw [← Function.iterate_succ_apply] at hjR
      change rightDartSet h P (m.sig^[j + 1] (m.alp pl)) at hjR
      by_cases hjk : j + 1 < k
      · have hP2' := hP2 (j + 1) (by omega) hjk
        have hL2 := hD (j + 1) hjk
        rcases hjR with h1 | h1 | ⟨h1, h2⟩
        · exact hP2'.1 h1
        · exact hP2'.2 h1
        · unfold leftDartSet at hL2
          rcases hL2 with h3 | h3 | h3
          · exact h1 (Or.inl h3)
          · exact h1 (Or.inr h3)
          · exact h3 h2
      · have hjk' : j + 1 = k := by omega
        rw [hjk', hz] at hjR
        rcases hjR with h1 | h1 | ⟨h1, -⟩
        · exact alp_bd_not_orient h (by omega) (hP.1.1 _ h1)
        · rw [h.alp_alp hbld] at h1
          obtain ⟨l, hl, he⟩ := List.getElem_of_mem h1
          rw [← qd_eq_getElem m hl] at he
          have e1 : pv h P (l + 1) = pv h P P.length := by
            rw [pv_succ h hP hl, he, ← hvb]
          have := pv_inj h hne hs (by omega) le_rfl e1
          have hl' : l = P.length - 1 := by omega
          subst hl'
          apply hhug
          rw [hpl, he]
        · exact h1 (Or.inr (by rw [h.alp_alp hbld]; exact List.mem_append.2 (Or.inl hblL)))

/-- `ba` as the list of the darts `b₀, …, b_{ℓ-1}` -/
theorem baSeg_eq_map (h : m.IsMullin) :
    m.baSeg = (List.range m.baSeg.length).map (fun j => bd m j) := by
  obtain ⟨L, hL, -, hba, -⟩ := ba_spec h
  have key : m.baSeg = (List.range L).map (fun j => bd m j) := by
    rw [hba, iterList_eq_map_range]; rfl
  rw [← hL]
  exact key

theorem baSeg_head? (h : m.IsMullin) (hL : 0 < m.baSeg.length) : m.baSeg.head? = some (bd m 0) := by
  rw [baSeg_eq_map h, range_map_head? _ hL]

theorem baSeg_getLast? (h : m.IsMullin) (hL : 0 < m.baSeg.length) :
    m.baSeg.getLast? = some (bd m (m.baSeg.length - 1)) := by
  conv_lhs => rw [baSeg_eq_map h]
  rw [range_map_getLast? _ hL]

omit [DecidableEq D] in
theorem head?_eq_qd {p1 : D} (hp1 : P.head? = some p1) : p1 = qd m P 0 := by
  have hne : P ≠ [] := by rintro rfl; simp at hp1
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hn] at hp1
  rw [← Option.some.inj hp1]
  exact (qd_eq_getElem m hn).symm

omit [DecidableEq D] in
theorem getLast?_eq_qd {pl : D} (hpl : P.getLast? = some pl) : pl = qd m P (P.length - 1) := by
  have hne : P ≠ [] := by rintro rfl; simp at hpl
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hpl
  rw [← Option.some.inj hpl]
  exact (qd_eq_getElem m (show P.length - 1 < P.length by omega)).symm

end Glue

end DirectedUST.Internal
