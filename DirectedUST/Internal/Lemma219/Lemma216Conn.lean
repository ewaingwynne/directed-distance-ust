module

public import DirectedUST.Internal.Lemma219.Lemma216Path
public import DirectedUST.Internal.Lemma219.Lemma216Card

/-!
# Lemma 2.16, connectivity of the two cut trees (packet LG13, part 5)

Generic statements on a Mullin data `m` with a directed geodesic `P`, and the restrictions of `m`
to the duplicate-free dart lists `DL`, `DR` (`leftDartSet`, `rightDartSet`).

* `tconn_rot`, `tconn_tree`: the two kinds of steps of `TConn` in a restriction.
* `conn_left`: every dart of `DL` is joined to any `c1 ∈ DL` by rotations and tree edges of `m^L`
  (the paper's connectivity argument, `tree_path_left_edges`).
* `conn_right`: every dart of `DR` is joined to the first dart of `P` by rotations and tree edges
  of `m^R` (the tree of `m^R` contains the edges of `P`; right of `P`, a branch of `T` reaches `P`
  inside the right set).
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

section Gen

variable {D : Type} [DecidableEq D] {m : MData D} (h : m.IsMullin) {P : List D}

/-- darts of `S` at one vertex are joined by rotations of the restriction -/
theorem tconn_rot {S : List D} (hS : S ⊆ m.dom) (tr : D → Bool) (c1 c2 : D) (v : ℕ) {x y : D}
    (hx : x ∈ S) (hy : y ∈ S) (hv : vt h x = vt h y) :
    TConn (restrict m S tr c1 c2 v) x y := by
  have hex : ∃ k, m.sig^[k] x = y := (vt_eq_iff h (hS hx) (hS hy)).1 hv
  have h1 : y ∈ (restrict m S tr c1 c2 v).orbit (sigOn m S) x :=
    (orbit_sigOn m h hS hx tr c1 c2 v).2
      ⟨hy, (mem_orbit_iff_of_permOn h.permOn_sig (hS hx)).2 hex⟩
  obtain ⟨k, hk⟩ := mem_orbit_exists h1
  rw [← hk]
  exact tconn_sig_iterate x k

/-- a tree dart of the restriction is crossed -/
theorem tconn_tree {S : List D} (tr : D → Bool) (c1 c2 : D) (v : ℕ) {x : D} (hx : tr x = true) :
    TConn (restrict m S tr c1 c2 v) x (m.alp x) :=
  Relation.ReflTransGen.single (Or.inr ⟨hx, rfl⟩)

/-- chosen tree darts along a path of the tree graph, constant membership of the left set along
the inner vertices off `P` -/
theorem path_setup (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) {u w : Vtx h}
    (p : (treeGraph h).Walk u w) :
    ∃ a : ℕ → D, (∀ i, i < p.length → a i ∈ trS m ∧ vt h (a i) = p.getVert i ∧
        vt h (m.alp (a i)) = p.getVert (i + 1)) ∧
      ∀ i, 1 ≤ i → i < p.length → (¬ ∃ x, x ≤ P.length ∧ pv h P x = p.getVert i) →
        (leftDartSet h P (a (i - 1)) ↔ leftDartSet h P (a i)) := by
  classical
  have : Nonempty D := ⟨m.c1⟩
  have hadj : ∀ i, i < p.length → ∃ a, a ∈ trS m ∧ vt h a = p.getVert i ∧
      vt h (m.alp a) = p.getVert (i + 1) := by
    intro i hi
    have hA := p.adj_getVert_succ hi
    unfold treeGraph at hA
    rw [SimpleGraph.fromRel_adj] at hA
    rcases hA.2 with h1 | h1
    · obtain ⟨a, ha, h2, h3⟩ := (treeAdj_iff h _ _).1 h1
      exact ⟨a, ha, h2, h3⟩
    · obtain ⟨a, ha, h2, h3⟩ := (treeAdj_iff h _ _).1 h1
      refine ⟨m.alp a, alp_mem_trS h ha, h3, ?_⟩
      rw [h.alp_alp (mem_trS.1 ha).1]
      exact h2
  choose! a ha using hadj
  refine ⟨a, ha, ?_⟩
  intro i hi1 hi2 hnP
  have hdom : ∀ i, i < p.length → a i ∈ m.dom := fun i hi => (mem_trS.1 (ha i hi).1).1
  have hLalp : ∀ i, i < p.length → (leftDartSet h P (m.alp (a i)) ↔ leftDartSet h P (a i)) := by
    intro i hi
    constructor
    · intro hl
      have := leftDartSet_alp h (h.alp_mem (hdom i hi)) hl
      rwa [h.alp_alp (hdom i hi)] at this
    · intro hl
      exact leftDartSet_alp h (hdom i hi) hl
  have e1 := (ha (i - 1) (by omega)).2.2
  rw [Nat.sub_add_cancel hi1] at e1
  have e2 := (ha i hi2).2.1
  have hx : m.alp (a (i - 1)) ∈ m.dom := h.alp_mem (hdom (i - 1) (by omega))
  have hy := hdom i hi2
  have hv : vt h (m.alp (a (i - 1))) = vt h (a i) := by rw [e1, e2]
  have := left_iff_of_nonP h hP hne hs hx hy hv (by rw [e1]; exact hnP)
  exact (hLalp (i - 1) (by omega)).symm.trans this

/-- **`T^L` is connected**: every dart of `DL` is joined to `c1 ∈ DL` by rotations and tree edges of
the restriction `m^L` -/
theorem conn_left (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) {DL : List D}
    (hL : ∀ z, z ∈ DL ↔ z ∈ m.dom ∧ leftDartSet h P z) (c1 c2 : D) (v : ℕ) (hc1 : c1 ∈ DL) :
    ∀ d ∈ DL, TConn (restrict m DL m.tree c1 c2 v) c1 d := by
  classical
  have hsub : DL ⊆ m.dom := fun z hz => ((hL z).1 hz).1
  intro d hd
  have hc1d := ((hL c1).1 hc1).1
  obtain ⟨p, hp, -⟩ := ((treeGraph_connected h).preconnected (vt h c1) (vt h d)).exists_path_of_dist
  have hedges := tree_path_left_edges h hP hne hs ⟨c1, hc1d, ((hL c1).1 hc1).2, rfl⟩
    ⟨d, ((hL d).1 hd).1, ((hL d).1 hd).2, rfl⟩ p hp
  have key : ∀ i, i ≤ p.length → ∃ z ∈ DL, vt h z = p.getVert i ∧
      TConn (restrict m DL m.tree c1 c2 v) c1 z := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨c1, hc1, by rw [p.getVert_zero], Relation.ReflTransGen.refl⟩
    | succ i ih =>
      intro hi
      obtain ⟨z, hz, hzv, hzc⟩ := ih (by omega)
      obtain ⟨a, ha, hav, hav', hal⟩ := hedges i (by omega)
      have hadom := (mem_trS.1 ha).1
      have haL : a ∈ DL := (hL a).2 ⟨hadom, hal⟩
      have haL' : m.alp a ∈ DL := (hL _).2 ⟨h.alp_mem hadom, leftDartSet_alp h hadom hal⟩
      refine ⟨m.alp a, haL', hav', ?_⟩
      refine hzc.trans ((tconn_rot h hsub m.tree c1 c2 v hz haL (by rw [hzv, hav])).trans ?_)
      exact tconn_tree m.tree c1 c2 v (mem_trS.1 ha).2
  obtain ⟨z, hz, hzv, hzc⟩ := key p.length le_rfl
  refine hzc.trans (tconn_rot h hsub m.tree c1 c2 v hz hd ?_)
  rw [hzv, p.getVert_length]

/-- **`T^R` is connected**: every dart of `DR` is joined to the first dart of `P` by rotations and
tree edges of the restriction `m^R` (whose tree contains the edges of `P`) -/
theorem conn_right (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) {DR : List D}
    (hR : ∀ z, z ∈ DR ↔ z ∈ m.dom ∧ rightDartSet h P z) {tr : D → Bool}
    (htr : ∀ d ∈ DR, tr d = true ↔ (m.tree d = true ∨ d ∈ P ∨ m.alp d ∈ P)) (c2 : D) (v : ℕ) :
    ∀ d ∈ DR, TConn (restrict m DR tr (qd m P 0) c2 v) (qd m P 0) d := by
  classical
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  have hsub : DR ⊆ m.dom := fun z hz => ((hR z).1 hz).1
  have hqR : ∀ i, i < P.length → qd m P i ∈ DR := fun i hi =>
    (hR _).2 ⟨qd_dom hP hi, rightDartSet_of_mem h (qd_mem m hi)⟩
  have hqt : ∀ i, i < P.length → tr (qd m P i) = true := fun i hi =>
    (htr _ (hqR i hi)).2 (Or.inr (Or.inl (qd_mem m hi)))
  -- the vertices of `P` are joined to the first dart
  have R1 : ∀ i, i ≤ P.length → ∃ z ∈ DR, vt h z = pv h P i ∧
      TConn (restrict m DR tr (qd m P 0) c2 v) (qd m P 0) z := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨qd m P 0, hqR 0 hn, (pv_lt h hn).symm, Relation.ReflTransGen.refl⟩
    | succ i ih =>
      intro hi
      have hi' : i < P.length := by omega
      obtain ⟨z, hz, hzv, hzc⟩ := ih (by omega)
      have hal : m.alp (qd m P i) ∈ DR := (hR _).2 ⟨alp_qd_dom h hP hi',
        rightDartSet_alp h (qd_dom hP hi') (rightDartSet_of_mem h (qd_mem m hi'))⟩
      refine ⟨m.alp (qd m P i), hal, (pv_succ h hP hi').symm, ?_⟩
      refine hzc.trans ((tconn_rot h hsub tr _ c2 v hz (hqR i hi')
        (by rw [hzv, pv_lt h hi'])).trans ?_)
      exact tconn_tree tr _ c2 v (hqt i hi')
  have R2 : ∀ d ∈ DR, (∃ x, x ≤ P.length ∧ pv h P x = vt h d) →
      TConn (restrict m DR tr (qd m P 0) c2 v) (qd m P 0) d := by
    intro d hd ⟨x, hx, e⟩
    obtain ⟨z, hz, hzv, hzc⟩ := R1 x hx
    exact hzc.trans (tconn_rot h hsub tr _ c2 v hz hd (by rw [hzv, e]))
  intro d hd
  obtain ⟨p, hp, -⟩ := ((treeGraph_connected h).preconnected (vt h (qd m P 0))
    (vt h d)).exists_path_of_dist
  obtain ⟨a, ha, hprop⟩ := path_setup h hP hne hs p
  set N := p.length with hN
  let Pv : ℕ → Prop := fun i => ∃ x, x ≤ P.length ∧ pv h P x = p.getVert i
  let Lf : ℕ → Prop := fun i => leftDartSet h P (a i)
  have hPv0 : Pv 0 := ⟨0, Nat.zero_le _, by rw [p.getVert_zero]; exact pv_lt h hn⟩
  rcases exists_left Pv N with ⟨lo, hlo, hPlo, hnoL⟩ | hall
  swap
  · exact absurd hPv0 (hall 0 (Nat.zero_le _))
  by_cases hloN : lo = N
  · subst hloN
    obtain ⟨x, hx, e⟩ := hPlo
    exact R2 d hd ⟨x, hx, by rw [e]; exact p.getVert_length⟩
  have hlt : lo < N := by omega
  have hdn : ¬ ∃ x, x ≤ P.length ∧ pv h P x = vt h d := by
    intro ⟨x, hx, e⟩
    exact hnoL N hlt le_rfl ⟨x, hx, by rw [p.getVert_length]; exact e⟩
  have hdL : ¬ leftDartSet h P d := by
    intro hl
    have := (left_and_right_iff h).1 ⟨hl, ((hR d).1 hd).2⟩
    exact hdn (vertex_of_P_edge h hP (hsub hd) this)
  have hdomN : a (N - 1) ∈ m.dom := (mem_trS.1 (ha (N - 1) (by omega)).1).1
  have hLN : ¬ Lf (N - 1) := by
    intro hl
    have h1 : leftDartSet h P (m.alp (a (N - 1))) := leftDartSet_alp h hdomN hl
    have e1 := (ha (N - 1) (by omega)).2.2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N), p.getVert_length] at e1
    have := left_iff_of_nonP h hP hne hs (h.alp_mem hdomN) (hsub hd) e1 (by rw [e1]; exact hdn)
    exact hdL (this.1 h1)
  have hconst : ∀ i, lo ≤ i → i < N → ¬ Lf i := by
    intro i hi1 hi2 hl
    exact hLN ((run_const Pv Lf hprop (a := i) (b := N - 1) (by omega) (by omega)
      (fun i' hi1' hi2' => hnoL i' (by omega) (by omega))).1 hl)
  have key : ∀ i, lo ≤ i → i ≤ N → ∃ z ∈ DR, vt h z = p.getVert i ∧
      TConn (restrict m DR tr (qd m P 0) c2 v) (qd m P 0) z := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨x, hx, e⟩ := hPlo
      obtain ⟨z, hz, hzv, hzc⟩ := R1 x hx
      exact ⟨z, hz, by rw [hzv, e], hzc⟩
    | succ i hi ih =>
      intro hiN
      obtain ⟨z, hz, hzv, hzc⟩ := ih (by omega)
      obtain ⟨hat, hav, hav'⟩ := ha i (by omega)
      have hadom := (mem_trS.1 hat).1
      have haR : a i ∈ DR := (hR _).2 ⟨hadom, rightDartSet_of_not_left h (hconst i hi (by omega))⟩
      have haR' : m.alp (a i) ∈ DR := (hR _).2 ⟨h.alp_mem hadom,
        rightDartSet_alp h hadom (rightDartSet_of_not_left h (hconst i hi (by omega)))⟩
      refine ⟨m.alp (a i), haR', hav', ?_⟩
      refine hzc.trans ((tconn_rot h hsub tr _ c2 v hz haR (by rw [hzv, hav])).trans ?_)
      exact tconn_tree tr _ c2 v ((htr _ haR).2 (Or.inl (mem_trS.1 hat).2))
  obtain ⟨z, hz, hzv, hzc⟩ := key N hlo le_rfl
  exact hzc.trans (tconn_rot h hsub tr _ c2 v hz hd (by rw [hzv, p.getVert_length]))

end Gen

end DirectedUST.Internal
