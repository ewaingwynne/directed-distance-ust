module

public import DirectedUST.Internal.Lemma219.Sep
public import DirectedUST.Infrastructure.Mullin.Orientation.NoCwCycle

/-!
# Lemma 2.16, geometry of the cut: sectors and the excursion cycle (packet LG13, part 1)

Generic statements on a Mullin data `m` with a directed geodesic `P` (`IsPath12`, `PSimple`) and
the left/right dart sets `leftDartSet`, `rightDartSet`.

* `leftDartSet_alp`, `rightDartSet_alp`: both sets are closed under `α̂`.
* `fan_left`: the left faces of `q_i` and `q_{i+1}` are joined by dual steps across darts of the
  left set off `P` (so avoiding any dart list made of darts of `P` and darts off the left set).
* `isCW_of_P_mem`: a cycle made of darts of `P` and darts off the left set, containing a dart of
  `P`, is clockwise (`hext_right` + `fan_left`).  This is the "(H1) + transfer" step of the proof
  of Lemma 2.16, done directly in the ambient map.
* `cycle_of_seg`, `no_excursion` (Lemma 2.11 applied to `P[k,j)` followed by a tree path `T` of
  darts off the left set).
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

section Gen

variable {D : Type} [DecidableEq D] {m : MData D} (h : m.IsMullin) {P : List D}

/-- `DL` is closed under `α̂` (generic form) -/
theorem leftDartSet_alp {x : D} (hx : x ∈ m.dom) (hL : leftDartSet h P x) :
    leftDartSet h P (m.alp x) := by
  unfold leftDartSet at hL ⊢
  by_cases h1 : x ∈ m.baSeg ++ P
  · exact Or.inr (Or.inl (by rw [h.alp_alp hx]; exact h1))
  by_cases h2 : m.alp x ∈ m.baSeg ++ P
  · exact Or.inl h2
  right; right
  have h3 : fc h x ∉ RFaces h (m.baSeg ++ P) := by
    rcases hL with h1' | h1' | h1'
    · exact absurd h1' h1
    · exact absurd h1' h2
    · exact h1'
  intro hc
  exact h3 ((rf_cross h hx h1 h2).1 hc)

/-- `DR` is closed under `α̂` (generic form) -/
theorem rightDartSet_alp {x : D} (hx : x ∈ m.dom) (hR : rightDartSet h P x) :
    rightDartSet h P (m.alp x) := by
  unfold rightDartSet at hR ⊢
  rcases hR with h1 | h1 | ⟨h1, h2⟩
  · exact Or.inr (Or.inl (by rw [h.alp_alp hx]; exact h1))
  · exact Or.inl h1
  · right; right
    refine ⟨?_, ?_⟩
    · rintro (h3 | h3)
      · exact h1 (Or.inr h3)
      · exact h1 (Or.inl (by rwa [h.alp_alp hx] at h3))
    · push Not at h1
      exact (rf_cross h hx h1.1 h1.2).2 h2

/-- darts of `P` are in the left set -/
theorem leftDartSet_of_mem {x : D} (hx : x ∈ P) : leftDartSet h P x :=
  Or.inl (List.mem_append.2 (Or.inr hx))

/-- darts of `P` are in the right set -/
theorem rightDartSet_of_mem {x : D} (hx : x ∈ P) : rightDartSet h P x := Or.inl hx

/-- a dart outside the left set lies in the right set -/
theorem rightDartSet_of_not_left {x : D} (hx : ¬ leftDartSet h P x) : rightDartSet h P x := by
  unfold leftDartSet at hx
  push Not at hx
  obtain ⟨h1, h2, h3⟩ := hx
  exact Or.inr (Or.inr ⟨by rintro (h4 | h4) <;> contradiction, h3⟩)

/-- both darts of a tree edge outside `ba` are oriented -/
theorem mem_orient_of_tree {x : D} (hx : x ∈ m.dom) (ht : m.tree x = true)
    (hb : m.alp x ∉ m.baSeg) : x ∈ m.orient := by
  unfold MData.orient
  rw [List.mem_filter]
  refine ⟨hx, ?_⟩
  simp [ht, hb]

/-- the fan at the vertex `pv (i+1)` of `P`: the left face of `q_i` is joined to the left face of
`q_{i+1}` by dual steps across darts of `DL` off `P`, hence avoiding every dart list `C` made of
darts of `P` and darts outside the left set -/
theorem fan_left (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) {i : ℕ}
    (hi : i + 1 < P.length) {C : List D} (hC : ∀ x ∈ C, x ∈ P ∨ ¬ leftDartSet h P x) :
    FReach h C {fc h (qd m P i)} (fc h (qd m P (i + 1))) := by
  classical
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
    rcases onP_cases h hP hne hs (show i + 1 ≤ P.length by omega) hvw hon hwd with
      ⟨-, e⟩ | ⟨-, e⟩
    · exact hmin t ht0 htk e
    · rw [Nat.add_sub_cancel] at e
      exact iter_ne_of_min hk0 hz hmin ht0 htk (by rw [Function.iterate_zero, id]; exact e.symm)
  have hBP : B ∉ P := by
    intro hmem
    obtain ⟨l, hl, he⟩ := List.getElem_of_mem hmem
    rw [← qd_eq_getElem m hl] at he
    exact alp_qd_ne_qd h hP hne hs hi' hl he.symm
  -- every dart `σ^t B`, `t ≤ k`, is in the left set
  have hDL : ∀ t, t ≤ k → leftDartSet h P (m.sig^[t] B) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine Or.inr (Or.inl ?_)
      rw [Function.iterate_zero, id, hB, h.alp_alp (qd_dom hP hi')]
      exact List.mem_append.2 (Or.inr (qd_mem m hi'))
    | succ t ih =>
      intro htk
      have hwd := iterate_sig_mem h hBd t
      have hxP : m.sig^[t] B ∉ P := by
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · exact hBP
        · exact (hcross t ht0 (by omega)).1
      rcases glue_left_step h hP hne hs hwd (ih (by omega)) hxP with h1 | ⟨t', ht', e⟩
      · rw [Function.iterate_succ_apply']; exact h1
      · exfalso
        have hv1 : vt h (m.sig^[t] B) = pv h P (i + 1) := by
          rw [vt_iterate_sig h hBd, hvt, pv_lt h hi]
        have hv2 : vt h (m.sig^[t] B) = uv h m.baSeg.length := by
          rw [e, vt_alp_bd, ht']
        have := pv_inj h hne hs (show i + 1 ≤ P.length by omega) le_rfl
          (hv1.symm.trans (hv2.trans (pv_last h hP hne).symm))
        omega
  have hcross' : ∀ t, 0 < t → t < k → m.sig^[t] B ∉ C ∧ m.alp (m.sig^[t] B) ∉ C := by
    intro t ht0 htk
    have hwd := iterate_sig_mem h hBd t
    have hL1 := hDL t htk.le
    have hL2 := leftDartSet_alp h hwd hL1
    obtain ⟨hp1, hp2⟩ := hcross t ht0 htk
    constructor
    · intro hx
      rcases hC _ hx with h1 | h1
      · exact hp1 h1
      · exact h1 hL1
    · intro hx
      rcases hC _ hx with h1 | h1
      · exact hp2 h1
      · exact h1 hL2
  have hfan := fan_freach h hBd hk0 hcross'
  rwa [hz, hB, h.alp_alp (qd_dom hP hi')] at hfan

/-- a dart outside the left set has its reverse off `ba` -/
theorem alp_not_ba_of_not_left {x : D} (hx : x ∈ m.dom) (hn : ¬ leftDartSet h P x) :
    m.alp x ∉ m.baSeg := by
  intro hb
  apply hn
  have : leftDartSet h P (m.alp x) := Or.inl (List.mem_append.2 (Or.inl hb))
  have := leftDartSet_alp h (h.alp_mem hx) this
  rwa [h.alp_alp hx] at this

/-- a simple cycle made of darts of `P` and darts outside the left set, containing a dart of `P`,
is clockwise: the external face is joined to the left face of the first dart of `P`
(`hext_right`) and from there along `P` by the fans (`fan_left`) -/
theorem isCW_of_P_mem (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) {C : List D}
    (hC : ∀ x ∈ C, x ∈ P ∨ ¬ leftDartSet h P x) {j : ℕ} (hj : j < P.length)
    (hjC : qd m P j ∈ C) : IsCW h C := by
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  have hC' : ∀ x ∈ C, rightDartSet h P x := fun x hx => by
    rcases hC x hx with h1 | h1
    · exact rightDartSet_of_mem h h1
    · exact rightDartSet_of_not_left h h1
  have hp1 : P.head? = some (qd m P 0) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hn, qd_eq_getElem m hn]
  have h0 := hext_right h hP hs hC' hp1
  have hall : ∀ i, i < P.length → FReach h C {fc h m.c1} (fc h (qd m P i)) := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi
      exact FReach.trans (fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact ih (by omega))
        (fan_left h hP hne hs hi hC)
  have h1 := FReach.symm (hall j hj)
  exact FReach.trans (fun g hg => by
    rw [Set.mem_singleton_iff.1 hg]; exact FReach.seed ⟨qd m P j, hjC, rfl⟩) h1

/-- the cycle closed up from a segment `P[k,j)` of `P` and a dart path `T` back from `pv j` to
`pv k` outside the left set: it is a simple cycle, all of whose darts are oriented, and clockwise -/
theorem cycle_of_seg (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) {k j : ℕ} (hkj : k < j)
    (hj : j ≤ P.length) {T : List D} (hTne : T ≠ [])
    (hTdom : ∀ x ∈ T, x ∈ m.dom ∧ m.alp x ≠ x) (hTtree : ∀ x ∈ T, m.tree x = true)
    (hTnL : ∀ x ∈ T, ¬ leftDartSet h P x)
    (hTchain : List.IsChain (fun x y => vt h (m.alp x) = vt h y) T)
    (hj1 : ∀ x ∈ T.head?, vt h x = pv h P j)
    (hj2 : ∀ x ∈ T.getLast?, vt h (m.alp x) = pv h P k)
    (hTv : (T.map (vt h)).Nodup)
    (hTP : ∀ x ∈ T, ∀ i, k ≤ i → i < j → vt h x ≠ pv h P i)
    (hTal : ∀ x ∈ T, m.alp x ∉ T) :
    IsSimpleCycle h (pArc m P k j ++ T) ∧ IsCW h (pArc m P k j ++ T) ∧
      ∀ x ∈ pArc m P k j ++ T, x ∈ m.orient := by
  have hpl : ∀ t, t < j - k → k + t < P.length := fun t ht => by omega
  have hpne : pArc m P k j ≠ [] := by
    intro e
    have := congrArg List.length e
    simp [pArc] at this
    omega
  have hC : ∀ x ∈ pArc m P k j ++ T, x ∈ P ∨ ¬ leftDartSet h P x := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, rfl⟩ := mem_pArc.1 hx
      exact Or.inl (qd_mem m (hpl t ht))
    · exact Or.inr (hTnL x hx)
  have hcyc : IsSimpleCycle h (pArc m P k j ++ T) := by
    apply isSimpleCycle_of_chain h
    · intro e
      exact hpne (List.append_eq_nil_iff.1 e).1
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨t, ht, rfl⟩ := mem_pArc.1 hx
        exact ⟨qd_dom hP (hpl t ht), alp_qd_ne h hP (hpl t ht)⟩
      · exact hTdom x hx
    · rw [List.isChain_append]
      refine ⟨pArc_chain h hP hj, hTchain, ?_⟩
      intro x hx y hy
      rw [pArc, range_map_getLast? _ (by omega), Option.mem_def, Option.some.injEq] at hx
      subst hx
      rw [← pv_succ h hP (show k + (j - k - 1) < P.length by omega),
        show k + (j - k - 1) + 1 = j by omega]
      exact (hj1 y hy).symm
    · intro x hx y hy
      have hl : (pArc m P k j ++ T).getLast? = T.getLast? := by
        rw [List.getLast?_append]
        obtain ⟨z, hz⟩ : ∃ z, T.getLast? = some z := by
          rcases hl : T.getLast? with _ | z
          · exact absurd (List.getLast?_eq_none_iff.1 hl) hTne
          · exact ⟨z, rfl⟩
        rw [hz]; rfl
      have hh : (pArc m P k j ++ T).head? = (pArc m P k j).head? := by
        rw [List.head?_append]
        rw [pArc, range_map_head? _ (by omega)]
        rfl
      rw [hl] at hx
      rw [hh, pArc, range_map_head? _ (by omega), Option.mem_def, Option.some.injEq] at hy
      subst hy
      rw [hj2 x hx, Nat.add_zero, pv_lt h (show k < P.length by omega)]
    · rw [List.map_append, pArc_vt h hj, List.nodup_append]
      refine ⟨?_, hTv, ?_⟩
      · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
        have hx' := List.mem_range.1 hx
        have hy' := List.mem_range.1 hy
        have := pv_inj h hne hs (show k + x ≤ P.length by omega) (show k + y ≤ P.length by omega) hxy
        omega
      · intro u hu v hv
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
        have hx' := List.mem_range.1 hx
        exact fun e => hTP y hy (k + x) (by omega) (by omega) e.symm
    · intro x hx hax
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨t, ht, rfl⟩ := mem_pArc.1 hx
        rcases List.mem_append.1 hax with hax | hax
        · obtain ⟨t', ht', e⟩ := mem_pArc.1 hax
          exact alp_qd_ne_qd h hP hne hs (hpl t ht) (hpl t' ht') e.symm
        · apply hTnL _ hax
          exact leftDartSet_alp h (qd_dom hP (hpl t ht)) (leftDartSet_of_mem h (qd_mem m (hpl t ht)))
      · rcases List.mem_append.1 hax with hax | hax
        · obtain ⟨t', ht', e⟩ := mem_pArc.1 hax
          apply hTnL x hx
          have h1 : leftDartSet h P (m.alp x) := by
            rw [← e]; exact leftDartSet_of_mem h (qd_mem m (hpl t' ht'))
          have := leftDartSet_alp h (h.alp_mem (hTdom x hx).1) h1
          rwa [h.alp_alp (hTdom x hx).1] at this
        · exact hTal x hx hax
  refine ⟨hcyc, isCW_of_P_mem h hP hne hs hC (j := k) (by omega) ?_, ?_⟩
  · exact List.mem_append.2 (Or.inl (mem_pArc.2 ⟨0, by omega, rfl⟩))
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, rfl⟩ := mem_pArc.1 hx
      exact qd_orient hP (hpl t ht)
    · exact mem_orient_of_tree (hTdom x hx).1 (hTtree x hx)
        (alp_not_ba_of_not_left h (hTdom x hx).1 (hTnL x hx))

/-- **the excursion lemma**: there is no dart path `T` of tree darts outside the left set, from the
vertex `pv j` back to the vertex `pv k` of `P`, whose vertices are distinct and off `P[k,j)`
(Lemma 2.11 applied to the clockwise cycle `P[k,j) ++ T`) -/
theorem no_excursion (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) {k j : ℕ} (hkj : k < j)
    (hj : j ≤ P.length) {T : List D} (hTne : T ≠ [])
    (hTdom : ∀ x ∈ T, x ∈ m.dom ∧ m.alp x ≠ x) (hTtree : ∀ x ∈ T, m.tree x = true)
    (hTnL : ∀ x ∈ T, ¬ leftDartSet h P x)
    (hTchain : List.IsChain (fun x y => vt h (m.alp x) = vt h y) T)
    (hj1 : ∀ x ∈ T.head?, vt h x = pv h P j)
    (hj2 : ∀ x ∈ T.getLast?, vt h (m.alp x) = pv h P k)
    (hTv : (T.map (vt h)).Nodup)
    (hTP : ∀ x ∈ T, ∀ i, k ≤ i → i < j → vt h x ≠ pv h P i)
    (hTal : ∀ x ∈ T, m.alp x ∉ T) : False := by
  obtain ⟨hcyc, hcw, hE⟩ := cycle_of_seg h hP hne hs hkj hj hTne hTdom hTtree hTnL hTchain hj1 hj2
    hTv hTP hTal
  exact no_cw_cycle h hcyc hE hcw

end Gen

end DirectedUST.Internal
