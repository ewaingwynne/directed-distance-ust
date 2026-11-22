module

public import DirectedUST.Infrastructure.Mullin.Geodesic.Classes
public import DirectedUST.Infrastructure.Mullin.Generic.Laws
public import DirectedUST.Infrastructure.Mullin.Generic.BaOrder
public import DirectedUST.Infrastructure.Mullin.Generic.OuterFace
public import DirectedUST.Infrastructure.Mullin.Generic.ContourCycle

/-!
# Structure of the two boundary arcs of an intrinsic Mullin data (packet LG9, part 1)

For `m.IsMullin`:

* `ccwArc_sig_zero`, `ccwArc_sig_succ`: the counterclockwise arc `P = [p₀, …, p_{s-1}]` satisfies
  `σ p₀ = c1` and `σ p_{k+1} = α p_k` (the external corner at each vertex of the arc);
* `baSeg_getElem`, `baSeg_sig_alp`, `baSeg_sig_alp_last`: the clockwise arc `Q = [q₀, …, q_{s-1}]`
  is `φ`-iterates of `c1`, so `σ (α q_k) = q_{k+1}` and `σ (α q_{s-1}) = c2`, `q₀ = c1`;
* `geo_nodup`, `geo_alp_not_mem`, `geo_sig_ne_head`, `geo_sig_ne_end`, `geo_not_sameVtx_c12`: a
  directed geodesic is a simple path (`isPath12_splice` cuts out a loop): its darts are distinct,
  no dart of it is the reverse of a dart of it, `σ q_i ≠ q₀` for `i ≥ 1`, and `σ q_i ≠ α q_{s-1}`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

/-! ### The counterclockwise arc -/

theorem ccwArc_spec (h : m.IsMullin) :
    ∃ R, R = (ccwArc m).length ∧ 0 < R ∧ m.phi^[R] m.c2 = m.c1 ∧
      ∀ k, k < R → ∃ hk' : k < (ccwArc m).length,
        (ccwArc m)[k] = m.alp (m.phi^[R - 1 - k] m.c2) := by
  obtain ⟨L, R, P, -, -, hrest, hc2, hR, hLR, hP, -, -, hPfix, hRlen⟩ := outer_face_spec h
  have hlen : (ccwArc m).length = R := by
    simp only [ccwArc, List.length_reverse, List.length_map]; exact hRlen.symm
  refine ⟨R, hlen.symm, hR, ?_, fun k hk => ⟨by rw [hlen]; exact hk, ?_⟩⟩
  · rw [hc2, ← Function.iterate_add_apply, show R + L = P by omega]; exact hPfix
  · simp only [ccwArc, List.getElem_reverse, List.getElem_map, hrest, getElem_iterList]
    congr 3
    simp only [List.length_map, length_iterList]

theorem ccwArc_mem_dom (h : m.IsMullin) {x : D} (hx : x ∈ ccwArc m) : x ∈ m.dom := by
  simp only [ccwArc, List.mem_reverse, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact h.alp_mem (h.closed.restSeg_subset h.c2_mem hy)

theorem ccwArc_sig_zero (h : m.IsMullin) {p : D} (hp : (ccwArc m).head? = some p) :
    m.sig p = m.c1 := by
  obtain ⟨R, hR, hR0, hfix, hget⟩ := ccwArc_spec h
  obtain ⟨hk', hk⟩ := hget 0 hR0
  have hp0 : p = (ccwArc m)[0] := by
    rw [List.head?_eq_getElem? , List.getElem?_eq_getElem hk'] at hp
    exact (Option.some.inj hp).symm
  rw [hp0, hk]
  have hd : m.phi^[R - 1] m.c2 ∈ m.dom := h.permOn_phi.iterate_mem h.c2_mem _
  have : m.sig (m.alp (m.phi^[R - 1 - 0] m.c2)) = m.phi^[R] m.c2 := by
    rw [Nat.sub_zero]
    conv_rhs => rw [← Nat.sub_add_cancel hR0, Function.iterate_succ_apply']
    rfl
  rw [this, hfix]

theorem ccwArc_sig_succ (h : m.IsMullin) {k : ℕ} (hk : k + 1 < (ccwArc m).length) :
    m.sig (ccwArc m)[k + 1] = m.alp (ccwArc m)[k] := by
  obtain ⟨R, hR, hR0, hfix, hget⟩ := ccwArc_spec h
  obtain ⟨hk1, e1⟩ := hget (k + 1) (by omega)
  obtain ⟨hk0, e0⟩ := hget k (by omega)
  rw [e1, e0]
  have hd : ∀ j, m.phi^[j] m.c2 ∈ m.dom := fun j => h.permOn_phi.iterate_mem h.c2_mem j
  rw [h.alp_alp (hd _)]
  have : R - 1 - k = (R - 1 - (k + 1)) + 1 := by omega
  rw [this, Function.iterate_succ_apply']
  rfl

/-! ### The clockwise arc -/

theorem baSeg_getElem (h : m.IsMullin) {j : ℕ} (hj : j < m.baSeg.length) :
    m.baSeg[j] = m.phi^[j] m.c1 := by
  obtain ⟨L, hL, -, hba, -, -⟩ := ba_spec h
  simp only [hba, getElem_iterList]

theorem baSeg_head (h : m.IsMullin) {q : D} (hq : m.baSeg.head? = some q) : q = m.c1 := by
  have hne : 0 < m.baSeg.length := by
    cases hb : m.baSeg with
    | nil => rw [hb] at hq; simp at hq
    | cons a t => simp
  rw [List.head?_eq_getElem? , List.getElem?_eq_getElem hne] at hq
  rw [← Option.some.inj hq, baSeg_getElem h hne]; rfl

theorem baSeg_sig_alp (h : m.IsMullin) {k : ℕ} (hk : k + 1 < m.baSeg.length) :
    m.sig (m.alp m.baSeg[k]) = m.baSeg[k + 1] := by
  rw [baSeg_getElem h (by omega), baSeg_getElem h hk, Function.iterate_succ_apply']
  rfl

theorem baSeg_sig_alp_last (h : m.IsMullin) {k : ℕ} (hk : k + 1 = m.baSeg.length) :
    m.sig (m.alp (m.baSeg[k]'(by omega))) = m.c2 := by
  obtain ⟨L, hL, -, hba, hc2, -⟩ := ba_spec h
  rw [baSeg_getElem h (by omega)]
  have : m.sig (m.alp (m.phi^[k] m.c1)) = m.phi^[k + 1] m.c1 := by
    rw [Function.iterate_succ_apply']; rfl
  rw [this, hk, ← hL, hc2]

/-! ### A geodesic is a simple path (vertices distinct) -/

section Simple

variable (h : m.IsMullin)
include h

theorem sameVtx_symm' {x y : D} (hx : x ∈ m.dom) (hy : y ∈ m.dom) (e : SameVtx m x y) :
    SameVtx m y x := by
  rw [sameVtx_iff_vt h hx hy] at e
  rw [sameVtx_iff_vt h hy hx]; exact e.symm

theorem sameVtx_trans' {x y z : D} (hx : x ∈ m.dom) (hy : y ∈ m.dom) (hz : z ∈ m.dom)
    (e : SameVtx m x y) (e' : SameVtx m y z) : SameVtx m x z := by
  rw [sameVtx_iff_vt h hx hy] at e
  rw [sameVtx_iff_vt h hy hz] at e'
  rw [sameVtx_iff_vt h hx hz]; exact e.trans e'

/-- Cutting out a loop of a directed path gives a directed path. -/
theorem isPath12_splice {Q : List D} (hQ : IsPath12 m Q) {i j : ℕ} (hij : i < j)
    (hj : j ≤ Q.length)
    (hv1 : ∀ hj' : j < Q.length, SameVtx m (Q[i]'(by omega)) (Q[j]'hj'))
    (hv2 : j = Q.length → SameVtx m (Q[i]'(by omega)) m.c2) :
    IsPath12 m (Q.take i ++ Q.drop j) := by
  obtain ⟨hd, hhead, hlast, hnil⟩ := hQ
  have hdo := hd.1
  have hch := (dirPath_iff m Q).1 hd |>.2
  have hQdom : ∀ x ∈ Q, x ∈ m.dom := fun x hx => mem_dom_of_mem_orient (hdo x hx)
  have hch' := List.isChain_iff_getElem.1 hch
  have hiQ : i < Q.length := by omega
  have hc1 := h.c1_mem
  have hc2 := h.c2_mem
  have hQi : Q[i] ∈ m.dom := hQdom _ (List.getElem_mem _)
  have hQ0 : ∀ hz : 0 < Q.length, SameVtx m m.c1 (Q[0]'hz) := fun hz =>
    hhead _ (by simp [List.head?_eq_getElem?, List.getElem?_eq_getElem hz])
  have hjunc : ∀ k (hk : k + 1 < Q.length), SameVtx m (m.alp Q[k]) Q[k + 1] := fun k hk => hch' k hk
  have hdomQ : ∀ k (hk : k < Q.length), Q[k] ∈ m.dom := fun k hk => hQdom _ (List.getElem_mem hk)
  have hdomA : ∀ k (hk : k < Q.length), m.alp Q[k] ∈ m.dom := fun k hk => h.alp_mem (hdomQ k hk)
  -- from `α Q[i-1]` to the vertex of `Q[i]` and then of `Q[j]` (resp. `c2`)
  have hprev : ∀ hi0 : 0 < i, SameVtx m (m.alp (Q[i - 1]'(by omega))) (Q[i]) := by
    intro hi0
    have := hjunc (i - 1) (by omega)
    simpa [Nat.sub_add_cancel hi0] using this
  have htake : i ≠ 0 → Q.take i ≠ [] := by
    intro hi0 e
    rw [List.take_eq_nil_iff] at e
    rcases e with e | e
    · exact hi0 e
    · simp [e] at hiQ
  refine ⟨(dirPath_iff m _).2 ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hdo x (List.mem_of_mem_take hx)
    · exact hdo x (List.mem_of_mem_drop hx)
  · refine List.isChain_append.2 ⟨hch.take i, hch.drop j, ?_⟩
    intro x hx y hy
    rw [List.getLast?_take] at hx
    rw [List.head?_drop] at hy
    have hi0 : i ≠ 0 := by
      intro e; simp [e] at hx
    have hjl : j < Q.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hy
      simp at hy
    rw [List.getElem?_eq_getElem hjl] at hy
    simp only [Option.mem_def, Option.some.injEq] at hy
    subst hy
    have hq : Q[i - 1]? = some Q[i - 1] := List.getElem?_eq_getElem (by omega)
    simp only [hi0, ↓reduceIte, hq] at hx
    simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact sameVtx_trans' h (hdomA _ (by omega)) (hdomQ i hiQ) (hdomQ j hjl) (hprev (by omega))
      (hv1 hjl)
  · intro x hx
    by_cases hi0 : i = 0
    · subst hi0
      simp only [List.take_zero, List.nil_append, List.head?_drop] at hx
      have hjl : j < Q.length := by
        by_contra hn
        rw [List.getElem?_eq_none (by omega)] at hx
        simp at hx
      rw [List.getElem?_eq_getElem hjl] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact sameVtx_trans' h hc1 (hdomQ 0 hiQ) (hdomQ j hjl) (hQ0 hiQ) (hv1 hjl)
    · have hne : (Q.take i) ≠ [] := htake hi0
      rw [List.head?_append_of_ne_nil _ hne, List.head?_take] at hx
      simp only [hi0, ↓reduceIte] at hx
      exact hhead x hx
  · intro y hy
    by_cases hjl : j < Q.length
    · have hB : (Q.drop j).getLast? = Q.getLast? := by
        rw [List.getLast?_drop]; simp only [show ¬ Q.length ≤ j by omega, ↓reduceIte]
      rw [List.getLast?_append, hB] at hy
      have hne : Q.getLast? ≠ none := by
        intro e; rw [List.getLast?_eq_none_iff] at e; subst e; simp at hiQ
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hne
      rw [hz] at hy
      simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact hlast z hz
    · have hjeq : j = Q.length := by omega
      have hB : (Q.drop j).getLast? = none := by
        rw [List.getLast?_drop]; simp only [show Q.length ≤ j by omega, ↓reduceIte]
      rw [List.getLast?_append, hB, Option.none_or, List.getLast?_take] at hy
      have hi0 : i ≠ 0 := by
        intro e; simp [e] at hy
      have hq : Q[i - 1]? = some Q[i - 1] := List.getElem?_eq_getElem (by omega)
      simp only [hi0, ↓reduceIte, hq] at hy
      simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact sameVtx_trans' h (hdomA _ (by omega)) (hdomQ i hiQ) hc2 (hprev (by omega))
        (hv2 hjeq)
  · intro hnil'
    have hi0 : i = 0 := by
      by_contra hne
      have : (Q.take i) ≠ [] := htake hne
      exact this (List.append_eq_nil_iff.1 hnil').1
    subst hi0
    have hjeq : j = Q.length := by
      by_contra hne
      have : (Q.drop j) ≠ [] := by
        intro e; rw [List.drop_eq_nil_iff] at e; omega
      exact this (List.append_eq_nil_iff.1 hnil').2
    exact sameVtx_trans' h hc1 (hdomQ 0 hiQ) hc2 (hQ0 hiQ) (hv2 hjeq)


variable {Q : List D}

omit h [DecidableEq D] in
theorem getD_eq_getElem {Q : List D} {c : D} {i : ℕ} (hi : i < Q.length) : Q.getD i c = Q[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem geo_tail_inj (hQ : IsGeo12 m Q) {i j : ℕ} (hij : i < j) (hj : j < Q.length) :
    ¬ SameVtx m Q[i] Q[j] := by
  intro hs
  have hp := isPath12_splice h hQ.1 hij hj.le (fun _ => hs) (fun e => by omega)
  have := hQ.2 _ hp
  simp only [List.length_append, List.length_take, List.length_drop] at this
  omega

theorem geo_tail_ne_end (hQ : IsGeo12 m Q) {i : ℕ} (hi : i < Q.length) :
    ¬ SameVtx m Q[i] m.c2 := by
  intro hs
  have hp := isPath12_splice h hQ.1 hi le_rfl (fun hj => absurd hj (lt_irrefl _)) (fun _ => hs)
  have := hQ.2 _ hp
  simp only [List.length_append, List.length_take, List.length_drop] at this
  omega

theorem vd_mem_dom (hQ : IsGeo12 m Q) {a : ℕ} (ha : a ≤ Q.length) : Q.getD a m.c2 ∈ m.dom := by
  by_cases hl : a < Q.length
  · rw [getD_eq_getElem hl]
    exact mem_dom_of_mem_orient (hQ.1.1.1 _ (List.getElem_mem hl))
  · have : a = Q.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact h.c2_mem

theorem vd_not_sameVtx (hQ : IsGeo12 m Q) {a b : ℕ} (hab : a < b) (hb : b ≤ Q.length) :
    ¬ SameVtx m (Q.getD a m.c2) (Q.getD b m.c2) := by
  by_cases hl : b < Q.length
  · rw [getD_eq_getElem (by omega), getD_eq_getElem hl]
    exact geo_tail_inj h hQ hab hl
  · have hb' : b = Q.length := by omega
    rw [getD_eq_getElem (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)]
    exact geo_tail_ne_end h hQ (by omega)

theorem vd_inj (hQ : IsGeo12 m Q) {a b : ℕ} (ha : a ≤ Q.length) (hb : b ≤ Q.length)
    (hs : SameVtx m (Q.getD a m.c2) (Q.getD b m.c2)) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd hs (vd_not_sameVtx h hQ hab hb)
  · exact hab
  · exact absurd (sameVtx_symm' h (vd_mem_dom h hQ ha) (vd_mem_dom h hQ hb) hs)
      (vd_not_sameVtx h hQ hab ha)

omit h in
theorem vd_succ (hQ : IsGeo12 m Q) {k : ℕ} (hk : k < Q.length) :
    SameVtx m (m.alp Q[k]) (Q.getD (k + 1) m.c2) := by
  by_cases hl : k + 1 < Q.length
  · rw [getD_eq_getElem hl]
    exact List.isChain_iff_getElem.1 ((dirPath_iff m Q).1 hQ.1.1).2 k hl
  · have hk' : k + 1 = Q.length := by omega
    rw [hk', List.getD_eq_getElem?_getD, List.getElem?_eq_none le_rfl]
    have hlast : Q.getLast? = some Q[k] := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr; omega
    exact hQ.1.2.2.1 _ hlast

/-- the darts of a geodesic are pairwise distinct -/
theorem geo_nodup (hQ : IsGeo12 m Q) : Q.Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hj
  rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)]
  intro e
  have e' := Option.some.inj e
  apply geo_tail_inj h hQ hij hj
  rw [e']
  exact SameVtx.refl h.permOn_sig (mem_dom_of_mem_orient (hQ.1.1.1 _ (List.getElem_mem hj)))

/-- no dart of a geodesic is the reverse of a dart of the geodesic -/
theorem geo_alp_not_mem (hQ : IsGeo12 m Q) {x : D} (hx : x ∈ Q) : m.alp x ∉ Q := by
  intro hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hy
  have h1 := vd_succ hQ hi
  have hjd : Q[j] ∈ m.dom := mem_dom_of_mem_orient (hQ.1.1.1 _ (List.getElem_mem hj))
  have h2 : SameVtx m (Q.getD j m.c2) (Q.getD (i + 1) m.c2) := by
    rw [getD_eq_getElem hj, e]; exact h1
  have e1 := vd_inj h hQ (by omega) (by omega) h2
  -- the reverse relation: `α Q[j] = Q[i]`
  have hid : Q[i] ∈ m.dom := mem_dom_of_mem_orient (hQ.1.1.1 _ (List.getElem_mem hi))
  have h3 := vd_succ hQ hj
  have e' : m.alp Q[j] = Q[i] := by rw [e, h.alp_alp hid]
  have h4 : SameVtx m (Q.getD i m.c2) (Q.getD (j + 1) m.c2) := by
    rw [getD_eq_getElem hi, ← e']; exact h3
  have e2 := vd_inj h hQ (by omega) (by omega) h4
  omega

/-- no dart of a geodesic other than the first leaves the vertex `x¹` (the rotation never maps
a later dart of the geodesic to the first one) -/
theorem geo_sig_ne_head (hQ : IsGeo12 m Q) {i : ℕ} (hi : i < Q.length) (hi0 : 0 < i) :
    m.sig Q[i] ≠ Q[0] := by
  intro e
  have hid : Q[i] ∈ m.dom := mem_dom_of_mem_orient (hQ.1.1.1 _ (List.getElem_mem hi))
  have hd0 : Q[0] ∈ m.dom := mem_dom_of_mem_orient (hQ.1.1.1 _ (List.getElem_mem (by omega)))
  have hs : SameVtx m Q[i] Q[0] := (sameVtx_iff h.permOn_sig hid).2 ⟨1, by simpa using e⟩
  exact geo_tail_inj h hQ hi0 hi (sameVtx_symm' h hid hd0 hs)

theorem geo_not_sameVtx_c12 (hQ : IsGeo12 m Q) (hne : Q ≠ []) :
    ¬ SameVtx m m.c1 m.c2 := by
  intro hs
  have h0 : 0 < Q.length := List.length_pos_of_ne_nil hne
  have hq0 : SameVtx m m.c1 Q[0] := hQ.1.2.1 _ (by simp [List.head?_eq_getElem?, List.getElem?_eq_getElem h0])
  have hd0 : Q[0] ∈ m.dom := mem_dom_of_mem_orient (hQ.1.1.1 _ (List.getElem_mem h0))
  have := sameVtx_trans' h hd0 h.c1_mem h.c2_mem (sameVtx_symm' h h.c1_mem hd0 hq0) hs
  exact geo_tail_ne_end h hQ h0 this


/-- the rotation never maps a dart of a geodesic to the dart at the end vertex `α (last)`'s
predecessor: `σ⁻¹ (α last)` is not on the geodesic -/
theorem geo_sig_ne_end (hQ : IsGeo12 m Q) {i : ℕ} (hi : i < Q.length) {pl : D}
    (hpl : Q.getLast? = some pl) : m.sig Q[i] ≠ m.alp pl := by
  intro e
  have hid : Q[i] ∈ m.dom := mem_dom_of_mem_orient (hQ.1.1.1 _ (List.getElem_mem hi))
  have hs : SameVtx m Q[i] (m.alp pl) := (sameVtx_iff h.permOn_sig hid).2 ⟨1, by simpa using e⟩
  have hl := hQ.1.2.2.1 _ hpl
  have hpld : m.alp pl ∈ m.dom :=
    h.alp_mem (mem_dom_of_mem_orient (hQ.1.1.1 _ (List.mem_of_getLast? hpl)))
  exact geo_tail_ne_end h hQ hi (sameVtx_trans' h hid hpld h.c2_mem hs hl)

end Simple

end DirectedUST.Mullin
