module

public import DirectedUST.Infrastructure.Mullin.Infinite.CutInv
public import DirectedUST.Frozen.Walk.IsSimultaneousRunningMin

/-!
# Critical times and Lemma 3.2 (packet INF-A2)

* `IsCriticalAt xs` (Definition 3.1 in stack form): the left stack of `t_{|xs|}` is all yellow
  and the right stack all purple.  `isCriticalAt_iff` identifies it with the frozen
  `IsSimultaneousRunningMin` (equation (3.1): `L(n) = min L`, `R(n) = min R`), by `lemma_2_3`.
* `lemma_3_2_arrow` (Lemma 3.2, `paper.txt` §3): at a critical stage `n`, every arrow of the
  directed map of any later stage `N ≥ n` between a vertex of `m_{0,n}` other than `u_n` and any
  vertex stays inside `m_{0,n}`; equivalently, every arrow leaving `V(m_{0,n}) \ {u_n}` ends in
  `V(m_{0,n})`.  It is derived from `CutInv`.
-/

@[expose] public section

open DirectedUST

namespace DirectedUST.Mullin

/-! ### Critical times, Lemma 2.20 / (3.1) -/

/-- `λ_n` is critical (Definition 3.1) in stack form: the left stack is all yellow, the right stack
all purple. -/
def IsCriticalAt (xs : List Step) : Prop :=
  (∀ d ∈ (MullinTriangulation.ofWalk xs).lst, (MullinTriangulation.ofWalk xs).dcol d = .yellow) ∧
  (∀ d ∈ (MullinTriangulation.ofWalk xs).rst, (MullinTriangulation.ofWalk xs).dcol d = .purple)

theorem prefixList_take (Z : ℕ → Step) {n j : ℕ} (hj : j ≤ n) :
    (prefixList Z n).take j = prefixList Z j := by
  unfold prefixList
  rw [← List.map_take, List.take_range, Nat.min_eq_left hj]

theorem listWalkAt_prefixList (Z : ℕ → Step) {n j : ℕ} (hj : j ≤ n) :
    listWalkAt (prefixList Z n) j = walkAt Z j := by
  unfold listWalkAt walkAt
  rw [prefixList_take Z hj]

/-- A two-block stack `a^c b^d` has no `a` iff `c = 0`. -/
theorem all_eq_iff_of_replicate {a b : EdgeColor} (hab : a ≠ b) {l : List ℕ} {col : ℕ → EdgeColor}
    {c d : ℕ} (h : l.map col = List.replicate c a ++ List.replicate d b) :
    (∀ x ∈ l, col x = b) ↔ c = 0 := by
  constructor
  · intro hall
    by_contra hc
    have : a ∈ l.map col := by
      rw [h]; simp [List.mem_append, List.mem_replicate]; exact Or.inl hc
    obtain ⟨x, hx, hxa⟩ := List.mem_map.1 this
    exact hab (hxa.symm.trans (hall x hx))
  · intro hc x hx
    have : col x ∈ l.map col := List.mem_map_of_mem hx
    rw [h, hc, List.mem_append] at this
    rcases this with h' | h'
    · simp at h'
    · exact (List.mem_replicate.1 h').2

theorem lst_all_yellow_iff (xs : List Step) :
    (∀ d ∈ (MullinTriangulation.ofWalk xs).lst, (MullinTriangulation.ofWalk xs).dcol d = .yellow) ↔
      (listWalkAt xs xs.length).1 = walkMinL xs := by
  obtain ⟨c, d, h, h1, h2⟩ := ofWalk_lst_inv xs
  rw [all_eq_iff_of_replicate (by decide) h]
  omega

theorem rst_all_purple_iff (xs : List Step) :
    (∀ d ∈ (MullinTriangulation.ofWalk xs).rst, (MullinTriangulation.ofWalk xs).dcol d = .purple) ↔
      (listWalkAt xs xs.length).2 = walkMinR xs := by
  obtain ⟨c, d, h, h1, h2⟩ := ofWalk_rst_inv xs
  rw [all_eq_iff_of_replicate (by decide) h]
  omega

theorem eq_walkMinL_iff (xs : List Step) :
    (listWalkAt xs xs.length).1 = walkMinL xs ↔
      ∀ j ≤ xs.length, (listWalkAt xs xs.length).1 ≤ (listWalkAt xs j).1 := by
  unfold walkMinL
  constructor
  · intro h j hj
    rw [h]
    exact Finset.inf'_le (fun j => (listWalkAt xs j).1) (by simp; omega)
  · intro h
    refine le_antisymm (Finset.le_inf' _ _ fun j hj => h j (by simp at hj; omega)) ?_
    exact Finset.inf'_le (fun j => (listWalkAt xs j).1) (by simp)

theorem eq_walkMinR_iff (xs : List Step) :
    (listWalkAt xs xs.length).2 = walkMinR xs ↔
      ∀ j ≤ xs.length, (listWalkAt xs xs.length).2 ≤ (listWalkAt xs j).2 := by
  unfold walkMinR
  constructor
  · intro h j hj
    rw [h]
    exact Finset.inf'_le (fun j => (listWalkAt xs j).2) (by simp; omega)
  · intro h
    refine le_antisymm (Finset.le_inf' _ _ fun j hj => h j (by simp at hj; omega)) ?_
    exact Finset.inf'_le (fun j => (listWalkAt xs j).2) (by simp)

/-- (3.1): the stage `n ≥ 1` is critical in stack form iff `n` is a simultaneous running minimum
time of the walk. -/
theorem isCriticalAt_iff (Z : ℕ → Step) {n : ℕ} (hn : 1 ≤ n) :
    IsCriticalAt (prefixList Z n) ↔ IsSimultaneousRunningMin Z n := by
  unfold IsCriticalAt IsSimultaneousRunningMin
  rw [lst_all_yellow_iff, rst_all_purple_iff, eq_walkMinL_iff, eq_walkMinR_iff,
    prefixList_length]
  rw [listWalkAt_prefixList Z le_rfl]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hn, fun j hj => ⟨?_, ?_⟩⟩
    · have := h1 j hj; rwa [listWalkAt_prefixList Z hj] at this
    · have := h2 j hj; rwa [listWalkAt_prefixList Z hj] at this
  · rintro ⟨-, h⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [listWalkAt_prefixList Z hj]; exact (h j hj).1
    · rw [listWalkAt_prefixList Z hj]; exact (h j hj).2

/-- Criticality of the empty prefix (`t_0`): both stacks are empty. -/
theorem isCriticalAt_nil : IsCriticalAt [] := by
  refine ⟨?_, ?_⟩ <;> intro d hd <;> simp [ofWalk_nil, init_lst, init_rst] at hd

/-! ### Lemma 3.2: arrows cross a critical cut only at `u_n` -/

section Arrow

/-- `v` is a vertex id of `S` (red, or `0`). -/
def IsVertT (S : MullinTriangulation) (v : ℕ) : Prop := v = 0 ∨ S.vred[v]? = some true

theorem isVert_iff_isVertT (xs : List Step) (v : ℕ) :
    IsVert xs v ↔ IsVertT (MullinTriangulation.ofWalk xs) v := Iff.rfl

variable {S T : MullinTriangulation}

theorem vred_length_pos (hS : WF S) : 0 < S.vred.length := by
  have h := hS.edge_lt _ (List.mem_of_getElem? hS.edge0)
  exact lt_of_le_of_lt (Nat.zero_le _) h.1

theorem IsVertT.lt (hS : WF S) {v : ℕ} (h : IsVertT S v) : v < S.vred.length := by
  rcases h with rfl | h
  · exact vred_length_pos hS
  · exact (List.getElem?_eq_some_iff.1 h).1

theorem not_isVertT_of_newOrCut (hS : WF S) {v : ℕ} (h : IsNewOrCut S v) (hv : v ≠ S.u) :
    ¬ IsVertT S v := by
  intro hV
  have := hV.lt hS
  rcases h with h | h
  · exact hv h
  · omega

theorem isVertT_of_red (hpre : S.vred <+: T.vred) {v : ℕ} (hlt : v < S.vred.length)
    (h : T.vred[v]! = true) : IsVertT S v := by
  right
  obtain ⟨t, ht⟩ := hpre
  rw [getElem!_pos T.vred v (by rw [← ht, List.length_append]; omega)] at h
  rw [List.getElem?_eq_getElem hlt]
  congr 1
  rw [← h]
  simp [← ht, List.getElem_append_left hlt]

theorem isVertT_redV (hS : WF S) {tr : TTri} (htr : tr ∈ S.tris) : IsVertT S (S.redV tr) := by
  unfold MullinTriangulation.redV
  cases h : (tr.darts.map S.dtail).find? fun v => S.vred[v]! with
  | none => exact Or.inl rfl
  | some v =>
    have hmem := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hmem
    have hlt := hS.dtail_lt (hS.tri_lt tr htr d hd)
    simp only [Option.getD_some]
    exact isVertT_of_red (List.prefix_refl _) hlt (by simpa using hp)

theorem getElem!_mem_drop {α : Type*} [Inhabited α] {l : List α} {n i : ℕ} (hn : n ≤ i)
    (hi : i < l.length) : l[i]! ∈ l.drop n := by
  rw [getElem!_pos l i hi, List.mem_drop_iff_getElem]
  exact ⟨i - n, by omega, by congr 1; omega⟩

theorem dart_edge (T : MullinTriangulation) (d : ℕ) :
    T.dcol d = (T.edges[d / 2]!).col ∧
      ((T.dtail d = (T.edges[d / 2]!).tail ∧ T.dhead d = (T.edges[d / 2]!).head) ∨
       (T.dtail d = (T.edges[d / 2]!).head ∧ T.dhead d = (T.edges[d / 2]!).tail)) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, d = 2 * k ∨ d = 2 * k + 1 := ⟨d / 2, by omega⟩
  · have : 2 * k / 2 = k := by omega
    rw [this]
    exact ⟨dcol_even T k, Or.inl ⟨dtail_even T k, dhead_even T k⟩⟩
  · have : (2 * k + 1) / 2 = k := by omega
    rw [this]
    exact ⟨dcol_odd T k, Or.inr ⟨dtail_odd T k, dhead_odd T k⟩⟩

theorem dartRev_ge {n d : ℕ} (h : 2 * n ≤ d) : 2 * n ≤ dartRev d := by
  unfold dartRev; split_ifs <;> omega

/-- the endpoints of a dart of `M̄` of a later stage: both old vertices, or both new-or-cut. -/
theorem mdart_inl_ends (hS : WF S) (hT : WF T) (hI : CutInvT S T) {d : ℕ}
    (hd : d < 2 * T.edges.length) (hry : T.dcol d = .red ∨ T.dcol d = .yellow) :
    (IsVertT S (T.dtail d) ∧ IsVertT S (T.dhead d)) ∨
      (IsNewOrCut S (T.dtail d) ∧ IsNewOrCut S (T.dhead d)) := by
  obtain ⟨E0, hE0⟩ := hI.edges_pre
  by_cases hold : d < 2 * S.edges.length
  · left
    obtain ⟨h1, h2⟩ := hT.ry_dart hd hry
    have e1 := dtail_ext hE0 hold
    have e2 := dhead_ext hE0 hold
    refine ⟨isVertT_of_red hI.vred_pre ?_ h1, isVertT_of_red hI.vred_pre ?_ h2⟩
    · rw [e1]; exact hS.dtail_lt hold
    · rw [e2]; exact hS.dhead_lt hold
  · right
    have hge : S.edges.length ≤ d / 2 := by omega
    have hmem := getElem!_mem_drop hge (i := d / 2) (l := T.edges) (by omega)
    obtain ⟨hc, hends⟩ := dart_edge T d
    have hnew := hI.edges_new _ hmem (by rw [← hc]; exact hry)
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hnew
    · rw [h1, h2]; exact ⟨hnew.2, hnew.1⟩

theorem isVertT_redV_old (hS : WF S) (hI : CutInvT S T) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ S.tris.length) : IsVertT S (T.redV (T.tri j)) := by
  obtain ⟨E0, hE0⟩ := hI.edges_pre
  obtain ⟨N0, hN0⟩ := hI.tris_pre
  obtain ⟨V0, hV0⟩ := hI.vred_pre
  rw [tri_ext hN0 hj1 hj, redV_ext hS hE0 hV0.symm (hS.tri_mem hj1 hj).1]
  exact isVertT_redV hS (hS.tri_mem hj1 hj).1

theorem alp_inr_eq (T : MullinTriangulation) (j : ℕ) :
    ∃ j', T.alp (.inr j) = .inr j' := by
  simp only [MullinTriangulation.alp]
  cases T.triOf (dartRev (T.ng (T.tri j))) with
  | none => exact ⟨j, rfl⟩
  | some t' => exact ⟨t'.birth, rfl⟩

theorem mdart_inr_ends (hS : WF S) (hT : WF T) (hI : CutInvT S T) {j : ℕ} (hj1 : 1 ≤ j)
    (hjT : j ≤ T.tris.length) :
    (IsVertT S (T.redV (T.tri j)) ∧ IsVertT S (T.tailM (T.alp (.inr j)))) ∨
      (IsNewOrCut S (T.redV (T.tri j)) ∧ IsNewOrCut S (T.tailM (T.alp (.inr j)))) := by
  obtain ⟨E0, hE0⟩ := hI.edges_pre
  obtain ⟨N0, hN0⟩ := hI.tris_pre
  by_cases hold : j ≤ S.tris.length
  · left
    refine ⟨isVertT_redV_old hS hI hj1 hold, ?_⟩
    obtain ⟨j', hj'⟩ := alp_inr_eq T j
    rw [hj']
    show IsVertT S (T.redV (T.tri j'))
    have hS' := hI.alp_old j hj1 hold j' hj'
    have hj'old : 1 ≤ j' ∧ j' ≤ S.tris.length := by
      simp only [MullinTriangulation.alp] at hS'
      cases hto : S.triOf (dartRev (S.ng (S.tri j))) with
      | none => rw [hto] at hS'; simp at hS'; subst hS'; exact ⟨hj1, hold⟩
      | some t' =>
        rw [hto] at hS'
        simp only [Sum.inr.injEq] at hS'
        subst hS'
        have := (triOf_mem hto).1
        have := hS.tri_birth_mem this
        exact ⟨this.1, this.2.1⟩
    exact isVertT_redV_old hS hI hj'old.1 hj'old.2
  · right
    have hold' : S.tris.length < j := by omega
    have hmem : T.tri j ∈ T.tris.drop S.tris.length := by
      unfold MullinTriangulation.tri
      exact getElem!_mem_drop (by omega) (by omega)
    refine ⟨hI.tris_new _ hmem, ?_⟩
    obtain ⟨j', hj'⟩ := alp_inr_eq T j
    rw [hj']
    show IsNewOrCut S (T.redV (T.tri j'))
    simp only [MullinTriangulation.alp] at hj'
    cases hto : T.triOf (dartRev (T.ng (T.tri j))) with
    | none => rw [hto] at hj'; simp at hj'; subst hj'; exact hI.tris_new _ hmem
    | some t' =>
      rw [hto] at hj'
      simp only [Sum.inr.injEq] at hj'
      subst hj'
      obtain ⟨ht', hdart⟩ := triOf_mem hto
      have hng := hI.tris_ng_new _ hmem
      have hge := dartRev_ge hng
      have ht'N : t' ∈ T.tris.drop S.tris.length := by
        have h' := ht'
        rw [hN0, List.mem_append] at h'
        rw [hN0, List.drop_left]
        rcases h' with h | h
        · exfalso
          have := hS.tri_lt t' h _ hdart
          omega
        · exact h
      rw [(hT.tri_birth_mem ht').2.2]
      exact hI.tris_new _ ht'N

theorem mdart_ends (hS : WF S) (hT : WF T) (hI : CutInvT S T) {x : MDart}
    (hx : x ∈ T.mdarts) :
    (IsVertT S (T.tailM x) ∧ IsVertT S (T.headM x)) ∨
      (IsNewOrCut S (T.tailM x) ∧ IsNewOrCut S (T.headM x)) := by
  rcases x with d | j
  · unfold MullinTriangulation.mdarts at hx
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hx
    rcases hx with ⟨d', ⟨hd, hry⟩, hdd⟩ | ⟨tr, ⟨htr, -⟩, hh⟩
    · cases hdd
      unfold MullinTriangulation.isRY at hry
      simp only [Bool.or_eq_true, beq_iff_eq] at hry
      exact mdart_inl_ends hS hT hI hd hry
    · cases hh
  · unfold MullinTriangulation.mdarts at hx
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hx
    rcases hx with ⟨d', -, hdd⟩ | ⟨tr, ⟨htr, -⟩, hh⟩
    · cases hdd
    · cases hh
      obtain ⟨h1, h2, h3⟩ := hT.tri_birth_mem htr
      exact mdart_inr_ends hS hT hI h1 h2

end Arrow

/-! ### Arrows of later stages -/

theorem prefixList_append_of_le (Z : ℕ → Step) {n N : ℕ} (h : n ≤ N) :
    ∃ zs, prefixList Z N = prefixList Z n ++ zs := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨(List.range k).map fun i => Z (n + i), ?_⟩
  unfold prefixList
  rw [List.range_add, List.map_append, List.map_map]
  rfl

theorem orientation_subset_mdarts (xs : List Step) {x : MDart} (hx : x ∈ orientation xs) :
    x ∈ (MullinTriangulation.ofWalk xs).mdarts := by
  unfold orientation MData.orient at hx
  exact List.mem_of_mem_filter hx

/-- Dichotomy for an arrow of a later stage `xs ++ zs` of a critical stage `xs`: both endpoints are
vertices of `m_{0,|xs|}`, or both are new-or-cut (new vertices, or the cut vertex `u`). -/
theorem arr_ends (xs zs : List Step) (hc : IsCriticalAt xs) {a b : ℕ} (hab : Arr (xs ++ zs) a b) :
    (IsVert xs a ∧ IsVert xs b) ∨
      (IsNewOrCut (MullinTriangulation.ofWalk xs) a ∧ IsNewOrCut (MullinTriangulation.ofWalk xs) b) := by
  obtain ⟨x, hx, rfl, rfl⟩ := hab
  exact mdart_ends (ofWalk_wf xs) (ofWalk_wf _) (cutInvT_append xs zs hc.1 hc.2)
    (orientation_subset_mdarts _ hx)

/-- Lemma 3.2, arrow form: at a critical stage `xs`, no arrow of a later stage joins
`V(m_{0,|xs|}) \ {u}` to a vertex outside `V(m_{0,|xs|})`. -/
theorem lemma_3_2_arrow_of_append (xs zs : List Step) (hc : IsCriticalAt xs) {a b : ℕ}
    (hab : Arr (xs ++ zs) a b) :
    (IsVert xs a ∧ a ≠ (MullinTriangulation.ofWalk xs).u → IsVert xs b) ∧
    (IsVert xs b ∧ b ≠ (MullinTriangulation.ofWalk xs).u → IsVert xs a) := by
  have hS := ofWalk_wf xs
  rcases arr_ends xs zs hc hab with h | h
  · exact ⟨fun _ => h.2, fun _ => h.1⟩
  · exact ⟨fun ha => absurd ha.1 (not_isVertT_of_newOrCut hS h.1 ha.2),
      fun hb => absurd hb.1 (not_isVertT_of_newOrCut hS h.2 hb.2)⟩

/-- No arrow of `m_{0,∞}` (at any stage `N ≥ n`) joins `V(m_{0,n}) \ {u_n}` to the complement. -/
theorem lemma_3_2_arrow (Z : ℕ → Step) {n N : ℕ} (hn : IsCriticalAt (prefixList Z n))
    (hnN : n ≤ N) {a b : ℕ} (hab : Arr (prefixList Z N) a b) :
    (IsVert (prefixList Z n) a ∧ a ≠ (MullinTriangulation.ofWalk (prefixList Z n)).u →
        IsVert (prefixList Z n) b) ∧
    (IsVert (prefixList Z n) b ∧ b ≠ (MullinTriangulation.ofWalk (prefixList Z n)).u →
        IsVert (prefixList Z n) a) := by
  obtain ⟨zs, hzs⟩ := prefixList_append_of_le Z hnN
  rw [hzs] at hab
  exact lemma_3_2_arrow_of_append _ zs hn hab

/-! ### Non-vacuity -/

theorem isCriticalAt_n1 : IsCriticalAt [Step.n1] := by
  unfold IsCriticalAt; decide

theorem isCriticalAt_n1_n2 : IsCriticalAt [Step.n1, Step.n2] := by
  unfold IsCriticalAt; decide

theorem not_isCriticalAt_e1 : ¬ IsCriticalAt [Step.e1] := by
  unfold IsCriticalAt; decide

/-- `CutInv` is satisfied by real critical stages and later stages. -/
theorem cutInv_n1_example : CutInv [Step.n1] [Step.e1, Step.e2, Step.n2, Step.n1] :=
  cutInv_append _ _ isCriticalAt_n1.1 isCriticalAt_n1.2

end DirectedUST.Mullin
