module

public import DirectedUST.Internal.Lemma219.Lemma216Conn
public import DirectedUST.Internal.Lemma219.Lemma216Count
public import DirectedUST.Infrastructure.Mullin.Procedure.TreeReach

/-!
# Lemma 2.16, the two spanning-tree statements for a cut of a Mullin datum (packet LG13, part 6)

`Lemma216Concl m'`: the content of Lemma 2.16 for a cut map `m'`: the tree darts are closed under
`α̂` and are not half edges, every dart is tree-reachable from `c1` (`treeReach`), the number of
tree edges is `V - 1`, and `m'` is connected as a rotation system (`RConn`).

`cut_tree_gen`: for a Mullin datum `m` with a directed geodesic `P`, the restrictions `m^L`
(tree `m.tree`) and `m^R` (tree: the tree of `m` and the edges of `P`) to the dart lists of the
left and right sets satisfy `Lemma216Concl`.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

section Gen

variable {D : Type} [DecidableEq D] {m : MData D} (h : m.IsMullin) {P : List D}

/-- the conclusions of Lemma 2.16 for a cut map `m'` -/
def Lemma216Concl (m' : MData D) : Prop :=
  (∀ d ∈ m'.dom, m'.tree d = true → m'.alp d ∈ m'.dom ∧ m'.alp d ≠ d) ∧
    (∀ d ∈ m'.dom, d ∈ m'.treeReach) ∧
    ((m'.dom.filter fun d => m'.tree d).length / 2 + 1 = m'.orbCount m'.sig) ∧ RConn m'

theorem treeWF_of_isMullin (h : m.IsMullin) : TreeWF m :=
  ⟨h.nodup, fun _ hd => h.alp_mem hd, fun _ hd => h.alp_alp hd, h.permOn_sig,
    fun _ hd ht => ⟨h.tree_alp hd ht, h.alp_ne_of_tree hd ht⟩, h.c1_mem⟩

omit [DecidableEq D] in
/-- `RConn` from the tree connectivity of every dart -/
theorem rconn_of_tconn {m' : MData D} (hc1 : m'.c1 ∈ m'.dom)
    (hc : ∀ d ∈ m'.dom, TConn m' m'.c1 d) : RConn m' := by
  refine ⟨m'.c1, hc1, fun d hd => ?_⟩
  have key : ∀ e, TConn m' m'.c1 e →
      Relation.ReflTransGen (fun x y => y = m'.sig x ∨ y = m'.alp x) m'.c1 e := by
    intro e he
    induction he with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with hab | ⟨_, hab⟩
      · exact ih.tail (Or.inl hab)
      · exact ih.tail (Or.inr hab)
  exact key d (hc d hd)

/-- from the weak laws, the connectivity and the edge count `V ≤ E + 1` to `Lemma216Concl`, once the
count is known to be exact -/
theorem concl_of_count {m' : MData D} (hw : TreeWF m') (hc : ∀ d ∈ m'.dom, TConn m' m'.c1 d)
    {E : ℕ} (hE : (m'.dom.filter fun d => m'.tree d).length = 2 * E)
    (hV : m'.orbCount m'.sig = E + 1) : Lemma216Concl m' := by
  refine ⟨fun d hd ht => ⟨hw.alp_mem d hd, (hw.tree_alp d hd ht).2⟩, fun d hd =>
    mem_treeReach_of_tconn_aux hw.nodup hw.permSig hw.alp_mem hw.c1_mem (hc d hd), ?_,
    rconn_of_tconn hw.c1_mem hc⟩
  rw [hE, hV]
  omega

/-- **Lemma 2.16, generic form.**  Let `m` be a Mullin datum with a directed geodesic `P` from
`x¹` to `x²` and let `DL`, `DR` be the dart lists of the left and right sets.  Then the left cut
map (tree `m.tree`) and the right cut map (tree: `m.tree` and the edges of `P`) both satisfy the
conclusions of Lemma 2.16. -/
theorem cut_tree_gen (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P)
    {DL DR : List D} (hL : ∀ z, z ∈ DL ↔ z ∈ m.dom ∧ leftDartSet h P z)
    (hR : ∀ z, z ∈ DR ↔ z ∈ m.dom ∧ rightDartSet h P z) (ndL : DL.Nodup) (ndR : DR.Nodup)
    {trR : D → Bool} (htr : ∀ d ∈ DR, trR d = true ↔ (m.tree d = true ∨ d ∈ P ∨ m.alp d ∈ P))
    {c1L : D} (hc1L : c1L ∈ DL) (c2L c2R : D) (vL vR : ℕ) :
    Lemma216Concl (restrict m DL m.tree c1L c2L vL) ∧
      Lemma216Concl (restrict m DR trR (qd m P 0) c2R vR) := by
  classical
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  have hsubL : DL ⊆ m.dom := fun z hz => ((hL z).1 hz).1
  have hsubR : DR ⊆ m.dom := fun z hz => ((hR z).1 hz).1
  have hαL : ∀ x ∈ DL, m.alp x ∈ DL := fun x hx =>
    (hL _).2 ⟨h.alp_mem (hsubL hx), leftDartSet_alp h (hsubL hx) ((hL x).1 hx).2⟩
  have hαR : ∀ x ∈ DR, m.alp x ∈ DR := fun x hx =>
    (hR _).2 ⟨h.alp_mem (hsubR hx), rightDartSet_alp h (hsubR hx) ((hR x).1 hx).2⟩
  have hq0 : qd m P 0 ∈ DR := (hR _).2 ⟨qd_dom hP hn, rightDartSet_of_mem h (qd_mem m hn)⟩
  have hwL : TreeWF (restrict m DL m.tree c1L c2L vL) :=
    ⟨ndL, hαL, fun d hd => h.alp_alp (hsubL hd), permOn_sigOn m h hsubL _ _ _ _,
      fun d hd ht => ⟨h.tree_alp (hsubL hd) ht, h.alp_ne_of_tree (hsubL hd) ht⟩, hc1L⟩
  have hwR : TreeWF (restrict m DR trR (qd m P 0) c2R vR) := by
    refine ⟨ndR, hαR, fun d hd => h.alp_alp (hsubR hd), permOn_sigOn m h hsubR _ _ _ _,
      fun d hd ht => ?_, hq0⟩
    have hdd := hsubR hd
    have ht' : trR d = true := ht
    refine ⟨(htr _ (hαR d hd)).2 ?_, ?_⟩
    · rcases (htr d hd).1 ht' with h1 | h1 | h1
      · exact Or.inl (h.tree_alp hdd h1)
      · exact Or.inr (Or.inr (by rw [h.alp_alp hdd]; exact h1))
      · exact Or.inr (Or.inl h1)
    · rcases (htr d hd).1 ht' with h1 | h1 | h1
      · exact h.alp_ne_of_tree hdd h1
      · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem h1
        rw [← qd_eq_getElem m hl]
        exact alp_qd_ne h hP hl
      · intro e
        change m.alp d = d at e
        obtain ⟨l, hl, e'⟩ := List.getElem_of_mem h1
        have e2 : qd m P l = d := by rw [qd_eq_getElem m hl, e']; exact e
        apply alp_qd_ne h hP hl
        rw [e2]
        exact e
  have hcL := conn_left h hP hne hs hL c1L c2L vL hc1L
  have hcR := conn_right h hP hne hs hR htr c2R vR
  -- the counts
  obtain ⟨EL, hEL, hVL⟩ := TreeWF.card_vertices_le hwL hcL
  obtain ⟨ER, hER, hVR⟩ := TreeWF.card_vertices_le hwR hcR
  obtain ⟨A, -, -, hA⟩ := wcard_tree_half (treeWF_of_isMullin h)
  have hm := h.card_tree
  have hcnt := tree_count_gen h hP hne hs hL hR ndL ndR trR htr
  have hvert := vertex_add_gen h hP hne hs hL hR ndL ndR m.tree trR c1L c2L (qd m P 0) c2R vL vR
  have hEL' : (DL.filter fun d => m.tree d).length = 2 * EL := hEL
  have hER' : (DR.filter fun d => trR d).length = 2 * ER := hER
  have hVL' : (restrict m DL m.tree c1L c2L vL).orbCount (restrict m DL m.tree c1L c2L vL).sig
      ≤ EL + 1 := hVL
  have hVR' : (restrict m DR trR (qd m P 0) c2R vR).orbCount
      (restrict m DR trR (qd m P 0) c2R vR).sig ≤ ER + 1 := hVR
  refine ⟨concl_of_count hwL hcL (E := EL) hEL ?_, concl_of_count hwR hcR (E := ER) hER ?_⟩
  · omega
  · omega

end Gen

end DirectedUST.Internal
