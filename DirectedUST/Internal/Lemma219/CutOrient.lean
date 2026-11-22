module

public import DirectedUST.Infrastructure.Mullin.Geodesic.Orient
public import DirectedUST.Internal.Lemma219.CutMullin
public import DirectedUST.Frozen.Geodesic.LeftRestrictedOrient
public import DirectedUST.Frozen.Geodesic.RightRestrictedOrient
public import DirectedUST.Frozen.MullinMap.MMap_orient

/-!
# `cut_orient`: the intrinsic orientations of the geodesic cut maps (packet LG15)

For `w ∈ A_{ℓ,r}` the orientation `E^L` of the left geodesic map is the restriction of `E_m` to the
left map, and the orientation `E^R` of the right geodesic map is the restriction of `E_m` to the
right map with every edge of the leftmost geodesic `P` singly oriented along `P`.  This is
conjunct 1 of the frozen `lemma_2_19` (Definition 2.15, `paper.txt:L1470-1530`).

* `restrict_orient_right_tr`: the right restriction form of `restrict_orient_right`, with the
  tree marking only prescribed on the restricted dart set (the real right cut map marks by edge
  identifiers, which agree with the generic marking on its darts only).
* `IsCut.orient_left`, `IsCut.orient_right`: the generic statements for a geodesic cut.
* `real_cut_pack`: the real cut maps of a nonempty geodesic are the generic restrictions.
* `cut_orient_left`, `cut_orient_right`, `cut_orient`: the anchor's conjunct 1, both sides, all
  `w ∈ A_{ℓ,r}`, including the degenerate branches (point map, `P = []`).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D]

/-- (O-R) the orientation of the right restriction: the restriction of the orientation, with the
edges of `P = ba(m')` singly oriented along `P`.  `hbaS`: a dart of `S` on an edge of `ba(m)` is on
an edge of `P`. -/
theorem restrict_orient_right_tr {m m' : MData D} (h : m.IsMullin) (h' : m'.IsMullin)
    {S : List D} {tr : D → Bool} {c1 c2 : D} {v : ℕ} {P : List D} (hP : IsPath12 m P)
    (hm' : m' = restrict m S tr c1 c2 v)
    (htrS : ∀ x ∈ S, tr x = (m.tree x || P.contains x || P.contains (m.alp x)))
    (hS : S ⊆ m.dom) (hba : m'.baSeg = P)
    (hbaS : ∀ x ∈ S, (x ∈ m.baSeg ∨ m.alp x ∈ m.baSeg) → x ∈ P ∨ m.alp x ∈ P)
    (hext : ∀ C : List D, (∀ x ∈ C, x ∈ S) → FReach h C {fc h m.c1} (fc h c1)) :
    ∀ d ∈ S, d ∈ m'.orient ↔ (if d ∈ P ∨ m.alp d ∈ P then d ∈ P else d ∈ m.orient) := by
  have hO := orient_isOrientationL212 h
  have hPo : ∀ x ∈ P, x ∈ m.orient := hP.1.1
  have hal : ∀ x, m'.alp x = m.alp x := fun x => by subst hm'; rfl
  have hdom : m'.dom = S := by subst hm'; rfl
  have htr : ∀ x ∈ S,
      m'.tree x = (m.tree x || P.contains x || P.contains (m.alp x)) := fun x hx => by
    subst hm'; exact htrS x hx
  have hα : ∀ x ∈ S, m.alp x ∈ S := fun x hx => by
    have := h'.alp_mem (show x ∈ m'.dom by rw [hdom]; exact hx)
    rwa [hal, hdom] at this
  have hPS : ∀ x ∈ P, x ∈ S := fun x hx => by
    have := h'.baSeg_subset_dom (show x ∈ m'.baSeg by rw [hba]; exact hx)
    rwa [hdom] at this
  have hPalp : ∀ x ∈ P, m.alp x ∉ P := fun x hx hax => by
    have := alp_baSeg_ne_baSeg h' (b := x) (b' := m.alp x) (by rw [hba]; exact hx)
      (by rw [hba]; exact hax)
    exact this (hal x)
  have hE : IsOrientationL212 h'
      (fun d => d ∈ S ∧ (if d ∈ P ∨ m.alp d ∈ P then d ∈ P else d ∈ m.orient)) := by
    refine ⟨fun x hx => ⟨by rw [hdom]; exact hx.1, ?_⟩, ?_, ?_, ?_, ?_⟩
    · obtain ⟨hxS, hx2⟩ := hx
      rw [hal]
      by_cases hc : x ∈ P ∨ m.alp x ∈ P
      · simp only [hc, ↓reduceIte] at hx2
        exact (hO.subset x (hPo x hx2)).2
      · simp only [hc, ↓reduceIte] at hx2
        exact (hO.subset x hx2).2
    · intro x hx ht hb hab
      rw [hdom] at hx
      rw [hba] at hb hab
      rw [hal] at hab
      rw [htr x hx] at ht
      have hnt : m.tree x = true := by simpa [hb, hab] using ht
      have hnb : x ∉ m.baSeg ∧ m.alp x ∉ m.baSeg := by
        constructor <;> intro hh <;> rcases hbaS x hx (by tauto) with hh' | hh' <;> contradiction
      refine ⟨hx, ?_⟩
      simp only [show ¬ (x ∈ P ∨ m.alp x ∈ P) by tauto, ↓reduceIte]
      exact hO.tree_off_ba x (hS hx) hnt hnb.1 hnb.2
    · intro x hx
      have hxP : x ∈ P := by rwa [hba] at hx
      have hxa : x ∈ P ∨ m.alp x ∈ P := Or.inl hxP
      refine ⟨⟨hPS x hxP, ?_⟩, fun hn => ?_⟩
      · simp only [hxa, ↓reduceIte]; exact hxP
      · obtain ⟨-, hn2⟩ := hn
        rw [hal] at hn2
        have hxx : m.alp (m.alp x) ∈ P := by rw [h.alp_alp (hS (hPS x hxP))]; exact hxP
        simp only [show m.alp x ∈ P ∨ m.alp (m.alp x) ∈ P from Or.inr hxx, ↓reduceIte] at hn2
        exact hPalp x hxP hn2
    · intro x hx ht hab
      rw [hdom] at hx
      rw [htr x hx] at ht
      rw [hal] at hab
      have hnt : m.tree x = false ∧ x ∉ P ∧ m.alp x ∉ P := by
        simpa [Bool.or_eq_false_iff, not_or, and_assoc] using ht
      have hdd := h.alp_alp (hS hx)
      have hax := hα x hx
      have e1 : ¬ (x ∈ P ∨ m.alp x ∈ P) := by tauto
      have e2 : ¬ (m.alp x ∈ P ∨ m.alp (m.alp x) ∈ P) := by rw [hdd]; tauto
      have := hO.nontree_single x (hS hx) hnt.1 hab
      simp only [hal, e1, e2, ↓reduceIte]
      constructor
      · intro hh hh'
        exact (this.1 hh.2) hh'.2
      · intro hh
        refine ⟨hx, ?_⟩
        by_contra hn
        exact hh ⟨hax, by_contra fun h2 => hn (this.2 h2)⟩
    · intro C hC hCE hcw
      have hCS : ∀ x ∈ C, x ∈ S := fun x hx => by
        have := (hC.mem_dom x hx).1
        rwa [hdom] at this
      obtain ⟨hc, hcw'⟩ := isCW_transfer h h' hm' hS hC (hext C hCS) hcw
      refine no_cw_cycle h hc (fun x hx => ?_) hcw'
      obtain ⟨-, hx2⟩ := hCE x hx
      by_cases hcc : x ∈ P ∨ m.alp x ∈ P
      · simp only [hcc, ↓reduceIte] at hx2; exact hPo x hx2
      · simp only [hcc, ↓reduceIte] at hx2; exact hx2
  intro d hd
  rw [← orient_unique h' hE d]
  exact ⟨fun hh => hh.2, fun hh => ⟨hd, hh⟩⟩

end DirectedUST.Mullin

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

section Gen

variable {D : Type} [DecidableEq D] {m : MData D} {h : m.IsMullin} {P SL SR : List D}

namespace IsCut

variable (hc : IsCut h P SL SR)
include hc

/-- the boundary arc of the left restriction is the boundary arc of `m` -/
theorem left_baSeg (trL : D → Bool) :
    (restrict m SL trL (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
      m.baSeg.length).baSeg = m.baSeg := by
  have hpos := baSeg_length_pos h hc.path hc.simple hc.ne
  have hbaS : ∀ j < m.baSeg.length, bd m j ∈ SL := fun j hj =>
    (hc.memL _).2 ⟨bd_mem_dom h j, Or.inl (List.mem_append.2 (Or.inl (bd_mem_baSeg h hj)))⟩
  have hbinj : ∀ i < m.baSeg.length, ∀ j < m.baSeg.length, bd m i = bd m j → i = j :=
    fun i hi j hj e => uv_inj h hi.le hj.le (congrArg (vt h) e)
  have hstep : ∀ j, j + 1 < m.baSeg.length →
      sigOn m SL (m.alp (bd m j)) = bd m (j + 1) := by
    intro j hj
    rw [bd_succ_eq]
    exact sigOn_eq_sig h.permOn_sig (h.alp_mem (bd_mem_dom h j)) (by
      rw [← bd_succ_eq]; exact hbaS _ hj)
  have hc2 : ∀ j < m.baSeg.length, bd m j ≠ sigOn m SL (m.alp (bd m (m.baSeg.length - 1))) := by
    intro j hj e
    have hl : m.baSeg.length - 1 < m.baSeg.length := by omega
    have h1 := vt_sigOn_gen h hc.subL (hc.alpL _ (hbaS _ hl))
    rw [← e, vt_alp_bd, Nat.sub_add_cancel hpos] at h1
    exact absurd (uv_inj h hj.le le_rfl h1) (by omega)
  obtain ⟨hba, -⟩ := restrict_boundary m h hc.subL hc.alpL trL
    m.baSeg.length (bd m) (L := m.baSeg.length) hpos hbaS hbinj hstep hc2
  exact hba.trans (baSeg_eq_map h).symm

/-- **(ORI, left, generic)** the orientation of the left cut map is the restriction of `E_m`. -/
theorem orient_left
    (h' : (restrict m SL m.tree (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1))))
      m.baSeg.length).IsMullin) :
    ∀ d ∈ SL, d ∈ (restrict m SL m.tree (bd m 0)
        (sigOn m SL (m.alp (bd m (m.baSeg.length - 1)))) m.baSeg.length).orient ↔
      d ∈ m.orient := by
  have hpos := baSeg_length_pos h hc.path hc.simple hc.ne
  exact restrict_orient_left h h' rfl hc.subL (hc.left_baSeg _)
    (fun C _ => hext_left_of_mem h (bd_mem_baSeg h hpos) C)


/-- the boundary arc of the right restriction is `P` -/
theorem right_baSeg (trR : D → Bool) :
    (restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1)))) P.length).baSeg
      = P := by
  have hn : 0 < P.length := List.length_pos_iff.2 hc.ne
  have hPS : ∀ d ∈ P, d ∈ SR := fun d hd =>
    (hc.memR _).2 ⟨hc.P_sub_dom hd, Or.inl hd⟩
  have hbaS : ∀ j < P.length, qd m P j ∈ SR := fun j hj => hPS _ (qd_mem m hj)
  have hbinj : ∀ i < P.length, ∀ j < P.length, qd m P i = qd m P j → i = j := by
    intro i hi j hj e
    have := congrArg (vt h) e
    rw [← pv_lt h hi, ← pv_lt h hj] at this
    exact pv_inj h hc.ne hc.simple hi.le hj.le this
  have hstep : ∀ j, j + 1 < P.length →
      sigOn m SR (m.alp (qd m P j)) = qd m P (j + 1) := fun j hj => sigOn_alp_qd_right hc hj
  have hc2 : ∀ j < P.length, qd m P j ≠ sigOn m SR (m.alp (qd m P (P.length - 1))) := by
    intro j hj e
    have hl : P.length - 1 < P.length := by omega
    have h1 := vt_sigOn_gen h hc.subR (hc.alpR _ (hbaS _ hl))
    rw [← e, ← pv_lt h hj, ← pv_n h hc.ne] at h1
    exact absurd (pv_inj h hc.ne hc.simple hj.le le_rfl h1) (by omega)
  obtain ⟨hba, -⟩ := restrict_boundary m h hc.subR hc.alpR trR
    P.length (qd m P) (L := P.length) hn hbaS hbinj hstep hc2
  have hB : (List.range P.length).map (qd m P) = P := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [qd_eq_getElem m h2]
  exact hba.trans hB

/-- **(ORI, right, generic)** the orientation of the right cut map is the restriction of `E_m`,
with the edges of `P` oriented along `P`. -/
theorem orient_right (trR : D → Bool)
    (htrR : ∀ d ∈ SR, trR d = true ↔ (m.tree d = true ∨ d ∈ P ∨ m.alp d ∈ P))
    (h' : (restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1))))
      P.length).IsMullin) :
    ∀ d ∈ SR, d ∈ (restrict m SR trR (qd m P 0)
        (sigOn m SR (m.alp (qd m P (P.length - 1)))) P.length).orient ↔
      (if d ∈ P ∨ m.alp d ∈ P then d ∈ P else d ∈ m.orient) := by
  have hn : 0 < P.length := List.length_pos_iff.2 hc.ne
  have hp1 : P.head? = some (qd m P 0) := by
    cases P with
    | nil => exact absurd rfl hc.ne
    | cons a l => simp [qd]
  refine restrict_orient_right_tr h h' hc.path rfl ?_ hc.subR (hc.right_baSeg trR) ?_
    (hext_right_of_subset h hc.path hc.simple (fun x hx => ((hc.memR x).1 hx).2) hp1)
  · intro x hx
    rw [Bool.eq_iff_iff]
    simpa [Bool.or_eq_true, List.contains_iff_mem, or_assoc] using htrR x hx
  · intro x hx hb
    obtain ⟨-, hr⟩ := (hc.memR x).1 hx
    rcases hr with h1 | h1 | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · exfalso
      apply h1
      rcases hb with hb | hb
      · exact Or.inl (List.mem_append.2 (Or.inl hb))
      · exact Or.inr (List.mem_append.2 (Or.inl hb))

end IsCut

end Gen



/-- the real data of a nondegenerate geodesic cut: the cut of the Mullin datum `m = toData` along
`P`, with the generic dart lists, and both cut maps as generic restrictions -/
theorem real_cut_pack (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) (hne : w ≠ [])
    {P : List MDart} (hP : leftmostGeodesic w = some P) (hPne : P ≠ []) :
    ∃ _hic : IsCut (ofWalk_isMullin w hne) P
        (leftDarts (MullinTriangulation.ofWalk w)
          ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
        (rightDarts (MullinTriangulation.ofWalk w)
          ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P),
      leftGeodesicMap w = .proper (restrict (MullinTriangulation.ofWalk w).toData
        (leftDarts (MullinTriangulation.ofWalk w)
          ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
        (MullinTriangulation.ofWalk w).toData.tree
        (bd (MullinTriangulation.ofWalk w).toData 0)
        (sigOn (MullinTriangulation.ofWalk w).toData
          (leftDarts (MullinTriangulation.ofWalk w)
            ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
          ((MullinTriangulation.ofWalk w).toData.alp
            (bd (MullinTriangulation.ofWalk w).toData
              ((MullinTriangulation.ofWalk w).toData.baSeg.length - 1))))
        (MullinTriangulation.ofWalk w).toData.baSeg.length) ∧
      rightGeodesicMap w = .proper (restrict (MullinTriangulation.ofWalk w).toData
        (rightDarts (MullinTriangulation.ofWalk w)
          ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
        (fun y => (MullinTriangulation.ofWalk w).inT y ||
          (P.map (MullinTriangulation.ofWalk w).edgeId).contains
            ((MullinTriangulation.ofWalk w).edgeId y))
        (qd (MullinTriangulation.ofWalk w).toData P 0)
        (sigOn (MullinTriangulation.ofWalk w).toData
          (rightDarts (MullinTriangulation.ofWalk w)
            ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
          ((MullinTriangulation.ofWalk w).toData.alp
            (qd (MullinTriangulation.ofWalk w).toData P (P.length - 1)))) P.length) := by
  have hM := ofWalk_isMullin w hne
  obtain ⟨hPath, hS, hPm⟩ := toData_geo ℓ r hw hne hP
  have hba := baDarts_eq' w
  set t := MullinTriangulation.ofWalk w with htdef
  set m := t.toData with hmdef
  have hL0 : 0 < m.baSeg.length := baSeg_length_pos hM hPath hS hPne
  obtain ⟨b1, hb1⟩ : ∃ b1, (t.lst.reverse.map Sum.inl : List MDart).head? = some b1 := by
    rw [hba]; exact ⟨_, baSeg_head? hM hL0⟩
  obtain ⟨bl, hbl⟩ : ∃ bl, (t.lst.reverse.map Sum.inl : List MDart).getLast? = some bl := by
    rw [hba]; exact ⟨_, baSeg_getLast? hM hL0⟩
  obtain ⟨p1, hp1⟩ : ∃ p1, P.head? = some p1 := by
    cases P with
    | nil => exact absurd rfl hPne
    | cons a l => exact ⟨a, rfl⟩
  obtain ⟨pl, hpl⟩ : ∃ pl, P.getLast? = some pl :=
    ⟨_, List.getLast?_eq_some_getLast hPne⟩
  have heq := geodesicCutMaps_eq w P hP hb1 hbl hp1 hpl
  have hb1' : b1 = bd m 0 := by
    have := baSeg_head? hM hL0
    have h2 : (t.lst.reverse.map Sum.inl : List MDart).head? = m.baSeg.head? := by rw [hba]
    rw [← h2, hb1] at this
    exact Option.some.inj this
  have hbl' : bl = bd m (m.baSeg.length - 1) := by
    have := baSeg_getLast? hM hL0
    have h2 : (t.lst.reverse.map Sum.inl : List MDart).getLast? = m.baSeg.getLast? := by rw [hba]
    rw [← h2, hbl] at this
    exact Option.some.inj this
  have hp1' : p1 = qd m P 0 := head?_eq_qd hp1
  have hpl' : pl = qd m P (P.length - 1) := getLast?_eq_qd hpl
  have hlen : t.lst.length = m.baSeg.length := by
    rw [← hba]; simp
  have hic : IsCut hM P (leftDarts t (t.lst.reverse.map Sum.inl) P)
      (rightDarts t (t.lst.reverse.map Sum.inl) P) :=
    { path := hPath, ne := hPne, simple := hS
      ndL := leftDarts_nodup hne P
      ndR := rightDarts_nodup hne P
      memL := leftDarts_mem_iff hne hPm
      memR := rightDarts_mem_iff hne hPm }
  subst hb1' hbl' hp1' hpl'
  rw [hlen] at heq
  refine ⟨hic, ?_, ?_⟩
  · unfold leftGeodesicMap; rw [heq]; try rfl
  · unfold rightGeodesicMap; rw [heq]; try rfl


/-- **`cut_orient`, left.** -/
theorem cut_orient_left (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) :
    ∀ d, d ∈ (leftGeodesicMap w).orient ↔ d ∈ leftRestrictedOrient w := by
  intro d
  rcases hL : leftGeodesicMap w with _ | mL
  · simp [MMap.orient, leftRestrictedOrient, hL]
  · obtain ⟨P, b1, bl, p1, pl, hP, -, -, hp1, -⟩ := cutMaps_proper_data w hL
    have hPne : P ≠ [] := by rintro rfl; simp at hp1
    have hne := ofWalk_ne_nil_of_leftProper w hL
    obtain ⟨hic, hL', -⟩ := real_cut_pack ℓ r w hw hne hP hPne
    rw [hL] at hL'
    have hmL := MMap.proper.inj hL'
    have hI : mL.IsMullin := by
      have h0 := cut_isMullin_left ℓ r w hw
      rw [hL] at h0
      exact h0
    have hrw : leftRestrictedOrient w = mL.dom.filter fun d => d ∈ orientation w := by
      unfold leftRestrictedOrient; rw [hL]
    rw [hrw, List.mem_filter, decide_eq_true_iff]
    change d ∈ mL.orient ↔ _
    have hdom : mL.dom = leftDarts (MullinTriangulation.ofWalk w)
        ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P := by rw [hmL]; rfl
    constructor
    · intro hd
      have hd' : d ∈ mL.dom := mem_dom_of_mem_orient hd
      refine ⟨hd', ?_⟩
      rw [hdom] at hd'
      rw [hmL] at hd
      exact (hic.orient_left (hmL ▸ hI) d hd').1 hd
    · rintro ⟨hd', hd⟩
      rw [hdom] at hd'
      rw [hmL]
      exact (hic.orient_left (hmL ▸ hI) d hd').2 hd


/-- `leftmostGeodesic` of the empty walk is the empty arc -/
theorem leftmostGeodesic_nil_eq : leftmostGeodesic ([] : List Step) = some [] :=
  leftmostGeodesic_unfold_zero (len := 0)
    (by rw [u_ofWalk_nil]; exact dist_self [] (Or.inl rfl)) rfl

/-- **`cut_orient`, right.** -/
theorem cut_orient_right (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) :
    ∀ d, d ∈ (rightGeodesicMap w).orient ↔ d ∈ rightRestrictedOrient w := by
  intro d
  rcases hR : rightGeodesicMap w with _ | mR
  · simp [MMap.orient, rightRestrictedOrient, hR]
  · obtain ⟨P, hP⟩ := leftmostGeodesic_some ℓ r w hw
    have hrw : rightRestrictedOrient w = mR.dom.filter fun d =>
        let P := (leftmostGeodesic w).getD []
        if d ∈ P ∨ (MullinTriangulation.ofWalk w).alp d ∈ P then d ∈ P else
          d ∈ orientation w := by
      unfold rightRestrictedOrient; rw [hR]
    rw [hrw, List.mem_filter]
    change d ∈ mR.orient ↔ _
    simp only [hP, Option.getD_some]
    by_cases hPne : P = []
    · subst hPne
      simp only [List.not_mem_nil, or_self, ↓reduceIte, decide_eq_true_eq]
      rcases rightCut_data w hR with ⟨hne, rfl⟩ | ⟨P', p1, pl, -, hP', hp1, -⟩
      · exact ⟨fun hd => ⟨mem_dom_of_mem_orient hd, hd⟩, fun hd => hd.2⟩
      · rw [hP] at hP'
        obtain rfl := (Option.some.inj hP').symm
        simp at hp1
    · have hne : w ≠ [] := by
        rintro rfl
        rw [leftmostGeodesic_nil_eq] at hP
        exact hPne (Option.some.inj hP).symm
      obtain ⟨hic, -, hR'⟩ := real_cut_pack ℓ r w hw hne hP hPne
      rw [hR] at hR'
      have hmR := MMap.proper.inj hR'
      have hI : mR.IsMullin := by
        have h0 := cut_isMullin_right ℓ r w hw
        rw [hR] at h0
        exact h0
      have hdom : mR.dom = rightDarts (MullinTriangulation.ofWalk w)
          ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P := by rw [hmR]; rfl
      have htr : ∀ x ∈ rightDarts (MullinTriangulation.ofWalk w)
          ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P,
          ((MullinTriangulation.ofWalk w).inT x ||
            (P.map (MullinTriangulation.ofWalk w).edgeId).contains
              ((MullinTriangulation.ofWalk w).edgeId x)) = true ↔
          ((MullinTriangulation.ofWalk w).toData.tree x = true ∨ x ∈ P ∨
            (MullinTriangulation.ofWalk w).toData.alp x ∈ P) := fun x hx =>
        rightTree_iff (toData_geo ℓ r hw hne hP).2.2 (rightDarts_subset _ _ x hx)
      have e : (MullinTriangulation.ofWalk w).alp d =
          (MullinTriangulation.ofWalk w).toData.alp d := rfl
      have key := hic.orient_right _ htr (hmR ▸ hI)
      constructor
      · intro hd
        have hd' : d ∈ mR.dom := mem_dom_of_mem_orient hd
        refine ⟨hd', ?_⟩
        rw [hdom] at hd'
        rw [hmR] at hd
        have := (key d hd').1 hd
        by_cases hc : d ∈ P ∨ (MullinTriangulation.ofWalk w).toData.alp d ∈ P
        · simpa [hc, e, orientation, decide_eq_true_eq] using this
        · simp only [hc, ↓reduceIte] at this
          simp only [e, hc, ↓reduceIte, decide_eq_true_eq]
          exact this
      · rintro ⟨hd', hd⟩
        rw [hdom] at hd'
        rw [hmR]
        refine (key d hd').2 ?_
        by_cases hc : d ∈ P ∨ (MullinTriangulation.ofWalk w).toData.alp d ∈ P
        · simpa [hc, e, orientation, decide_eq_true_eq] using hd
        · have hc' : ¬ (d ∈ P ∨ (MullinTriangulation.ofWalk w).alp d ∈ P) := hc
          simp only [hc', ↓reduceIte, decide_eq_true_eq] at hd
          simp only [hc, ↓reduceIte]
          exact hd

/-- **`cut_orient`** (LG15): conjunct 1 of the frozen `lemma_2_19`. -/
theorem cut_orient (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) :
    (∀ d, d ∈ (leftGeodesicMap w).orient ↔ d ∈ leftRestrictedOrient w) ∧
    (∀ d, d ∈ (rightGeodesicMap w).orient ↔ d ∈ rightRestrictedOrient w) :=
  ⟨cut_orient_left ℓ r w hw, cut_orient_right ℓ r w hw⟩

end DirectedUST.Internal
