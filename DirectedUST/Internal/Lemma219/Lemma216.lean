module

public import DirectedUST.Internal.Lemma219.Lemma216Tree
public import DirectedUST.Internal.Lemma219.Sep

/-!
# Lemma 2.16: `T^L` and `T^R` are spanning trees of the cut maps (packet LG13)

For `w ∈ A_{ℓ,r}` the frozen cut maps `leftGeodesicMap w`, `rightGeodesicMap w` are, by
`geodesicCutMaps_eq`, the restrictions of the Mullin map of `w` to the dart lists `DL`, `DR` of the
left and right sets (`leftDarts`, `rightDarts`), with the tree `inT` (left) and `inT` together with
the edges of the leftmost geodesic `P` (right).  `cut_tree_gen` (generic) gives the conclusions of
Lemma 2.16 for both restrictions; here they are transported to the real objects.

* `lemma_2_16_left`, `lemma_2_16_right`: the tree darts of the cut map are closed under `α̂` and are
  not half edges, every dart is tree-reachable from `c1` (`treeReach`), and `|T|/2 + 1` is the
  number of vertices.
* `rConn_leftGeodesicMap`, `rConn_rightGeodesicMap`: the cut maps are connected rotation systems
  (the hypothesis `RConn` of `isMullin_euler_of_add`).
* `lemma216Concl_left`, `lemma216Concl_right`: all four conclusions together.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

section Real

variable {w : List Step}

/-- the dart lists `DL`, `DR` of the real cut are the generic ones -/
theorem leftDarts_mem_iff (hne : w ≠ []) {P : List MDart}
    (hPm : ∀ x ∈ P, x ∈ (MullinTriangulation.ofWalk w).mdarts) (z : MDart) :
    z ∈ leftDarts (MullinTriangulation.ofWalk w)
        ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P ↔
      z ∈ (MullinTriangulation.ofWalk w).toData.dom ∧
        leftDartSet (ofWalk_isMullin w hne) P z := by
  have hba := baDarts_eq' w
  rw [hba]
  exact ⟨fun hz => ⟨leftDarts_subset _ _ z hz,
      (mem_leftDarts_iff_leftDartSet (ofWalk_wf w) (ofWalk_isMullin w hne) hPm
        (leftDarts_subset _ _ z hz)).1 hz⟩,
    fun hz => (mem_leftDarts_iff_leftDartSet (ofWalk_wf w) (ofWalk_isMullin w hne) hPm hz.1).2
      hz.2⟩

theorem rightDarts_mem_iff (hne : w ≠ []) {P : List MDart}
    (hPm : ∀ x ∈ P, x ∈ (MullinTriangulation.ofWalk w).mdarts) (z : MDart) :
    z ∈ rightDarts (MullinTriangulation.ofWalk w)
        ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P ↔
      z ∈ (MullinTriangulation.ofWalk w).toData.dom ∧
        rightDartSet (ofWalk_isMullin w hne) P z := by
  have hba := baDarts_eq' w
  rw [hba]
  exact ⟨fun hz => ⟨rightDarts_subset _ _ z hz,
      (mem_rightDarts_iff_rightDartSet (ofWalk_wf w) (ofWalk_isMullin w hne) hPm
        (rightDarts_subset _ _ z hz)).1 hz⟩,
    fun hz => (mem_rightDarts_iff_rightDartSet (ofWalk_wf w) (ofWalk_isMullin w hne) hPm hz.1).2
      hz.2⟩

theorem leftDarts_nodup (hne : w ≠ []) (P : List MDart) :
    (leftDarts (MullinTriangulation.ofWalk w)
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P).Nodup :=
  (ofWalk_isMullin w hne).nodup.filter _

theorem rightDarts_nodup (hne : w ≠ []) (P : List MDart) :
    (rightDarts (MullinTriangulation.ofWalk w)
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P).Nodup :=
  (ofWalk_isMullin w hne).nodup.filter _

/-- the tree of the right cut map: the tree of `m` and the edges of `P` -/
theorem rightTree_iff {P : List MDart}
    (hPm : ∀ x ∈ P, x ∈ (MullinTriangulation.ofWalk w).mdarts) {d : MDart}
    (hd : d ∈ (MullinTriangulation.ofWalk w).mdarts) :
    ((MullinTriangulation.ofWalk w).inT d ||
        (P.map (MullinTriangulation.ofWalk w).edgeId).contains
          ((MullinTriangulation.ofWalk w).edgeId d)) = true ↔
      ((MullinTriangulation.ofWalk w).toData.tree d = true ∨ d ∈ P ∨
        (MullinTriangulation.ofWalk w).toData.alp d ∈ P) := by
  rw [Bool.or_eq_true, List.contains_iff_mem, edgeId_mem_iff (ofWalk_wf w) hPm hd]
  rfl

/-- the cases of the right cut map, with the first dart `p1` of `P` recorded -/
theorem rightCut_data (w : List Step) {mR : MData MDart} (hR : rightGeodesicMap w = .proper mR) :
    (w ≠ [] ∧ mR = (MullinTriangulation.ofWalk w).toData) ∨
    ∃ (P : List MDart) (p1 pl : MDart), w ≠ [] ∧ leftmostGeodesic w = some P ∧
      P.head? = some p1 ∧
      mR = restrict (MullinTriangulation.ofWalk w).toData
          (rightDarts (MullinTriangulation.ofWalk w)
            ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
          (fun y => (MullinTriangulation.ofWalk w).inT y ||
            (P.map (MullinTriangulation.ofWalk w).edgeId).contains
              ((MullinTriangulation.ofWalk w).edgeId y)) p1
          (sigOn (MullinTriangulation.ofWalk w).toData
            (rightDarts (MullinTriangulation.ofWalk w)
              ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
            ((MullinTriangulation.ofWalk w).alp pl)) P.length := by
  have hmm : mullinMap w = .proper mR → w ≠ [] ∧ mR = (MullinTriangulation.ofWalk w).toData := by
    intro h
    unfold mullinMap at h
    by_cases hw : w.isEmpty = true
    · simp [hw] at h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      refine ⟨by simpa using hw, (MMap.proper.inj h).symm⟩
  by_cases hdeg : ∃ (P : List MDart) (b1 bl p1 pl : MDart), leftmostGeodesic w = some P ∧
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl : List MDart).head? = some b1 ∧
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl : List MDart).getLast? = some bl ∧
      P.head? = some p1 ∧ P.getLast? = some pl
  · obtain ⟨P, b1, bl, p1, pl, hP, hb1, hbl, hp1, hpl⟩ := hdeg
    right
    refine ⟨P, p1, pl, ?_, hP, hp1, ?_⟩
    · rintro rfl
      have h0 : leftmostGeodesic ([] : List Step) = some [] :=
        leftmostGeodesic_unfold_zero (len := 0)
          (by rw [u_ofWalk_nil]; exact dist_self [] (Or.inl rfl)) rfl
      rw [h0] at hP
      obtain rfl := (Option.some.inj hP).symm
      simp at hp1
    have := geodesicCutMaps_eq w P hP hb1 hbl hp1 hpl
    unfold rightGeodesicMap at hR
    rw [this] at hR
    exact (MMap.proper.inj hR).symm
  · left
    apply hmm
    unfold rightGeodesicMap geodesicCutMaps at hR
    rcases hP : leftmostGeodesic w with _ | P
    · rw [hP] at hR; simpa using hR
    · rw [hP] at hR
      simp only at hR
      rcases hb1 :
        ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl : List MDart).head? with _ | b1
      · rw [hb1] at hR; simpa using hR
      rcases hbl :
        ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl : List MDart).getLast? with _ | bl
      · rw [hbl] at hR; simpa using hR
      rcases hp1 : P.head? with _ | p1
      · rw [hp1] at hR; simpa using hR
      rcases hpl : P.getLast? with _ | pl
      · rw [hpl] at hR; simpa using hR
      exact absurd ⟨P, b1, bl, p1, pl, hP, hb1, hbl, hp1, hpl⟩ hdeg

/-- **Lemma 2.16, left cut map** (all four conclusions) -/
theorem lemma216Concl_left (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) {m : MData MDart}
    (hL : leftGeodesicMap w = .proper m) : Lemma216Concl m := by
  obtain ⟨P, b1, bl, p1, pl, hP, hb1, hbl, hp1, hpl⟩ := cutMaps_proper_data w hL
  have hne := ofWalk_ne_nil_of_leftProper w hL
  have hm : m = restrict (MullinTriangulation.ofWalk w).toData
      (leftDarts (MullinTriangulation.ofWalk w)
        ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
      (MullinTriangulation.ofWalk w).inT b1
      (sigOn (MullinTriangulation.ofWalk w).toData
        (leftDarts (MullinTriangulation.ofWalk w)
          ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
        ((MullinTriangulation.ofWalk w).alp bl)) (MullinTriangulation.ofWalk w).lst.length := by
    have := geodesicCutMaps_eq w P hP hb1 hbl hp1 hpl
    unfold leftGeodesicMap at hL
    rw [this] at hL
    exact (MMap.proper.inj hL).symm
  have hM := ofWalk_isMullin w hne
  obtain ⟨hPath, hS, hPm⟩ := toData_geo ℓ r hw hne hP
  have hPne : P ≠ [] := by rintro rfl; simp at hp1
  have hb1m : b1 ∈ (MullinTriangulation.ofWalk w).toData.baSeg := by
    rw [← baDarts_eq' w]
    exact List.mem_of_mem_head? hb1
  have hb1d : b1 ∈ leftDarts (MullinTriangulation.ofWalk w)
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P :=
    (leftDarts_mem_iff hne hPm b1).2 ⟨hM.baSeg_subset_dom hb1m,
      Or.inl (List.mem_append.2 (Or.inl hb1m))⟩
  rw [hm]
  exact (cut_tree_gen hM hPath hPne hS (leftDarts_mem_iff hne hPm) (rightDarts_mem_iff hne hPm)
    (leftDarts_nodup hne P) (rightDarts_nodup hne P) (trR := fun y =>
      (MullinTriangulation.ofWalk w).inT y || (P.map (MullinTriangulation.ofWalk w).edgeId).contains
        ((MullinTriangulation.ofWalk w).edgeId y))
    (fun d hd => rightTree_iff hPm (rightDarts_subset _ _ d hd)) hb1d _ b1 _ 0).1

/-- **Lemma 2.16, right cut map** (all four conclusions) -/
theorem lemma216Concl_right (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) {m : MData MDart}
    (hR : rightGeodesicMap w = .proper m) : Lemma216Concl m := by
  rcases rightCut_data w hR with ⟨hne, rfl⟩ | ⟨P, p1, pl, hne, hP, hp1, rfl⟩
  · have hM := ofWalk_isMullin w hne
    exact ⟨fun d hd ht => ⟨hM.alp_mem hd, hM.alp_ne_of_tree hd ht⟩, hM.treeReach_complete,
      hM.card_tree, rconn_of_tconn hM.c1_mem fun d hd => tconn_of_mem_dom hM hd⟩
  · have hM := ofWalk_isMullin w hne
    obtain ⟨hPath, hS, hPm⟩ := toData_geo ℓ r hw hne hP
    have hPne : P ≠ [] := by rintro rfl; simp at hp1
    have hp1' := head?_eq_qd (m := (MullinTriangulation.ofWalk w).toData) hp1
    -- a dart of the left list, to serve as `c1` of the (unused) left restriction
    have hq0 : qd (MullinTriangulation.ofWalk w).toData P 0 ∈
        leftDarts (MullinTriangulation.ofWalk w)
          ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P := by
      have hn : 0 < P.length := List.length_pos_iff.2 hPne
      exact (leftDarts_mem_iff hne hPm _).2 ⟨qd_dom hPath hn, leftDartSet_of_mem hM (qd_mem _ hn)⟩
    rw [hp1']
    exact (cut_tree_gen hM hPath hPne hS (leftDarts_mem_iff hne hPm) (rightDarts_mem_iff hne hPm)
      (leftDarts_nodup hne P) (rightDarts_nodup hne P) (trR := fun y =>
        (MullinTriangulation.ofWalk w).inT y ||
          (P.map (MullinTriangulation.ofWalk w).edgeId).contains
            ((MullinTriangulation.ofWalk w).edgeId y))
      (fun d hd => rightTree_iff hPm (rightDarts_subset _ _ d hd)) hq0 (qd (MullinTriangulation.ofWalk w).toData P 0) _ 0 _).2

end Real

/-! ### The statements of Lemma 2.16 -/

/-- **Lemma 2.16 (left).**  For `w ∈ A_{ℓ,r}`, the tree of the left geodesic map `m^L` is a spanning
tree: its darts are closed under `α̂` and contain no half edge, every dart of `m^L` is reachable
from `c1` by rotations and tree edges (`treeReach`), and the number of tree edges is the number of
vertices minus one. -/
theorem lemma_2_16_left (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) {m : MData MDart}
    (hL : leftGeodesicMap w = .proper m) :
    (∀ d ∈ m.dom, m.tree d = true → m.alp d ∈ m.dom ∧ m.alp d ≠ d) ∧
      (∀ d ∈ m.dom, d ∈ m.treeReach) ∧
      (m.dom.filter fun d => m.tree d).length / 2 + 1 = m.orbCount m.sig := by
  obtain ⟨h1, h2, h3, -⟩ := lemma216Concl_left ℓ r w hw hL
  exact ⟨h1, h2, h3⟩

/-- **Lemma 2.16 (right).**  The same for the right geodesic map `m^R`, whose tree is the tree of
the Mullin map together with the edges of the geodesic `P`. -/
theorem lemma_2_16_right (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) {m : MData MDart}
    (hR : rightGeodesicMap w = .proper m) :
    (∀ d ∈ m.dom, m.tree d = true → m.alp d ∈ m.dom ∧ m.alp d ≠ d) ∧
      (∀ d ∈ m.dom, d ∈ m.treeReach) ∧
      (m.dom.filter fun d => m.tree d).length / 2 + 1 = m.orbCount m.sig := by
  obtain ⟨h1, h2, h3, -⟩ := lemma216Concl_right ℓ r w hw hR
  exact ⟨h1, h2, h3⟩

/-- the left geodesic map is a connected rotation system (the hypothesis of
`isMullin_euler_of_add`) -/
theorem rConn_leftGeodesicMap (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) {m : MData MDart}
    (hL : leftGeodesicMap w = .proper m) : RConn m :=
  (lemma216Concl_left ℓ r w hw hL).2.2.2

/-- the right geodesic map is a connected rotation system -/
theorem rConn_rightGeodesicMap (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) {m : MData MDart}
    (hR : rightGeodesicMap w = .proper m) : RConn m :=
  (lemma216Concl_right ℓ r w hw hR).2.2.2

end DirectedUST.Internal
