module

public import DirectedUST.Infrastructure.Mullin.Generic.ReconstructAbstract
public import DirectedUST.Infrastructure.Mullin.Generic.DualTree
public import DirectedUST.Infrastructure.Mullin.Generic.TreeContour
public import DirectedUST.Infrastructure.Mullin.Generic.BaOrder
public import DirectedUST.Infrastructure.Mullin.Generic.HalfOrder

/-!
# The encoding walk determines a Mullin map up to isomorphism (packet C3-B, finish)

`iso_of_encodingWalk_eq`: two intrinsic Mullin data with the same encoding walk are isomorphic.

The conditional helper `iso_of_encodingWalk_eq_of_props` of `ReconstructAbstract` assumes that no
position carrying a half edge or a dart of `ba` lies inside a pair of the contour.  This is false:
a half edge may lie inside the pair of a tree edge (the walk `e1 e2 n1`), and a dart of `ba` inside
the pair of a non-tree edge (`e2 n1 n2`).  What holds, and what the reconstruction uses, is
that no *half edge* lies inside a non-tree pair (`ntpair_no_half`) and no dart of `ba` lies inside
a tree pair (`tpair_no_ba`).  The matchings are therefore rebuilt here under these corrected
hypotheses (`posMatchingT`, `posMatchingNT` are the proofs of `ReconstructPairs` with the single
use of the false hypothesis replaced), giving `iso_of_encodingWalk_eq_of_pair_props`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

namespace Recon

variable {D : Type} [DecidableEq D]

section Matchings'

variable {m : MData D}

theorem posMatchingT (hm : m.IsMullin) (hnd : m.contour.Nodup)
    (hmem : ∀ d ∈ m.dom, d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg)
    (hnest : ∀ {i j k l : ℕ}, TPair m i j → TPair m k l → i < k → k < j → l < j)
    (hnb : ∀ {i j t : ℕ}, TPair m i j → i < t → t < j → ¬ BaAt m t) :
    PosMatching (fun i => m.encodingWalk[i]? = some Step.e1)
      (fun i => m.encodingWalk[i]? = some Step.n1) (TPair m) where
  lt := fun h => h.1
  opener := fun h => (tpair_labels hm hnd h).1
  closer := fun h => (tpair_labels hm hnd h).2
  right_unique := by
    intro i j j' h h'
    obtain ⟨-, x, hx, hj, -⟩ := h
    obtain ⟨-, x', hx', hj', -⟩ := h'
    rw [hx] at hx'
    obtain rfl := Option.some.inj hx'
    exact pos_inj hnd hj hj'
  left_unique := by
    intro i i' j h h'
    obtain ⟨-, x, hx, hj, -⟩ := h
    obtain ⟨-, x', hx', hj', -⟩ := h'
    rw [hj] at hj'
    have e := Option.some.inj hj'
    have := congrArg m.alp e
    rw [(mu_closure m hm (contour_sub_dom m hm hx)).2.2.2.1,
      (mu_closure m hm (contour_sub_dom m hm hx')).2.2.2.1] at this
    subst this
    exact pos_inj hnd hx hx'
  nested := hnest
  cover := by
    intro i j t hij hit htj hOC
    have htn : t < m.contour.length := by
      obtain ⟨-, x0, -, hj, -⟩ := hij
      have := getElem?_lt hj
      omega
    obtain ⟨x, hx⟩ : ∃ x, m.contour[t]? = some x := ⟨_, List.getElem?_eq_getElem htn⟩
    have hun : x ∉ m.baSeg := fun h => hnb hij hit htj ⟨x, hx, h⟩
    have htree : m.tree x = true := tree_of_letter1 hm hx (by
      rcases hOC with h | h
      · exact Or.inl h
      · exact Or.inr h)
    obtain ⟨j', hj', hne, h⟩ := tpair_partner hm hnd hmem hba hx hun htree
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inr ⟨j', h⟩
    · exact Or.inl ⟨j', h⟩
  order := by
    intro s t hst hOs hns hCt hnt
    have hwl := encodingWalk_length' m
    have hsn : s < m.contour.length := by
      by_contra hcon
      rw [List.getElem?_eq_none (by omega)] at hOs
      simp at hOs
    have htn : t < m.contour.length := by
      by_contra hcon
      rw [List.getElem?_eq_none (by omega)] at hCt
      simp at hCt
    obtain ⟨x, hx⟩ : ∃ x, m.contour[s]? = some x := ⟨_, List.getElem?_eq_getElem hsn⟩
    obtain ⟨y, hy⟩ : ∃ y, m.contour[t]? = some y := ⟨_, List.getElem?_eq_getElem htn⟩
    have htx := tree_of_letter1 hm hx (Or.inl hOs)
    have hty := tree_of_letter1 hm hy (Or.inr hCt)
    have hxb : x ∈ m.baSeg := by
      by_contra hxb
      obtain ⟨j', hj', hne, h⟩ := tpair_partner hm hnd hmem hba hx hxb htx
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact hns ⟨j', h⟩
      · have := (tpair_labels hm hnd h).2
        rw [hOs] at this
        simp at this
    have hyb : y ∈ m.baSeg := by
      by_contra hyb
      obtain ⟨j', hj', hne, h⟩ := tpair_partner hm hnd hmem hba hy hyb hty
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · have := (tpair_labels hm hnd h).1
        rw [hCt] at this
        simp at this
      · exact hnt ⟨j', h⟩
    have hlt := ba_idx_lt hnd hba hx hy hst hxb hyb
    rw [lab_ba m hx hxb] at hOs
    rw [lab_ba m hy hyb] at hCt
    have hvx := mu_vidx m hm
    by_cases h1 : m.baSeg.idxOf x < m.vidx
    · simp [h1] at hOs
    · by_cases h2 : m.baSeg.idxOf y < m.vidx
      · omega
      · simp [h2] at hCt


theorem posMatchingNT (hm : m.IsMullin) (hnd : m.contour.Nodup)
    (hmem : ∀ d ∈ m.dom, d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg)
    (hhal : m.contour.filter (fun x => decide (m.alp x = x)) = m.halves.reverse)
    (hnest : ∀ {i j k l : ℕ}, NTPair m i j → NTPair m k l → i < k → k < j → l < j)
    (hnh : ∀ {i j t : ℕ}, NTPair m i j → i < t → t < j → ¬ HalfAt m t) :
    PosMatching (fun i => m.encodingWalk[i]? = some Step.e2)
      (fun i => m.encodingWalk[i]? = some Step.n2) (NTPair m) where
  lt := fun h => h.1
  opener := fun h => (ntpair_labels hm hnd h).1
  closer := fun h => (ntpair_labels hm hnd h).2
  right_unique := by
    intro i j j' h h'
    obtain ⟨-, x, hx, hj, -⟩ := h
    obtain ⟨-, x', hx', hj', -⟩ := h'
    rw [hx] at hx'
    obtain rfl := Option.some.inj hx'
    exact pos_inj hnd hj hj'
  left_unique := by
    intro i i' j h h'
    obtain ⟨-, x, hx, hj, -⟩ := h
    obtain ⟨-, x', hx', hj', -⟩ := h'
    rw [hj] at hj'
    have e := Option.some.inj hj'
    have := congrArg m.alp e
    rw [(mu_closure m hm (contour_sub_dom m hm hx)).2.2.2.1,
      (mu_closure m hm (contour_sub_dom m hm hx')).2.2.2.1] at this
    subst this
    exact pos_inj hnd hx hx'
  nested := hnest
  cover := by
    intro i j t hij hit htj hOC
    have htn : t < m.contour.length := by
      obtain ⟨-, x0, -, hj, -⟩ := hij
      have := getElem?_lt hj
      omega
    obtain ⟨x, hx⟩ : ∃ x, m.contour[t]? = some x := ⟨_, List.getElem?_eq_getElem htn⟩
    have hun : m.alp x ≠ x := fun h => hnh hij hit htj ⟨x, hx, h⟩
    have htree : m.tree x = false := tree_false_of_letter2 hm hx (by
      rcases hOC with h | h
      · exact Or.inl h
      · exact Or.inr h)
    obtain ⟨j', hj', hne, h⟩ := ntpair_partner hm hnd hmem hba hx htree hun
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inr ⟨j', h⟩
    · exact Or.inl ⟨j', h⟩
  order := by
    intro s t hst hOs hns hCt hnt
    have hwl := encodingWalk_length' m
    have hsn : s < m.contour.length := by
      by_contra hcon
      rw [List.getElem?_eq_none (by omega)] at hOs
      simp at hOs
    have htn : t < m.contour.length := by
      by_contra hcon
      rw [List.getElem?_eq_none (by omega)] at hCt
      simp at hCt
    obtain ⟨x, hx⟩ : ∃ x, m.contour[s]? = some x := ⟨_, List.getElem?_eq_getElem hsn⟩
    obtain ⟨y, hy⟩ : ∃ y, m.contour[t]? = some y := ⟨_, List.getElem?_eq_getElem htn⟩
    have htx := tree_false_of_letter2 hm hx (Or.inl hOs)
    have hty := tree_false_of_letter2 hm hy (Or.inr hCt)
    have hxb : x ∉ m.baSeg := fun h => by
      have := mu_baT m hm x h
      rw [htx] at this; exact absurd this (by simp)
    have hyb : y ∉ m.baSeg := fun h => by
      have := mu_baT m hm y h
      rw [hty] at this; exact absurd this (by simp)
    have hax : m.alp x = x := by
      by_contra hne
      obtain ⟨j', hj', -, h⟩ := ntpair_partner hm hnd hmem hba hx htx hne
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact hns ⟨j', h⟩
      · have := (ntpair_labels hm hnd h).2
        rw [hOs] at this
        simp at this
    have hay : m.alp y = y := by
      by_contra hne
      obtain ⟨j', hj', -, h⟩ := ntpair_partner hm hnd hmem hba hy hty hne
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · have := (ntpair_labels hm hnd h).1
        rw [hCt] at this
        simp at this
      · exact hnt ⟨j', h⟩
    have hlt := half_idx_lt hnd hhal hx hy hst hax hay
    rcases mu_ebar m hm with he | ⟨e, -, he, -⟩
    · rw [lab_half_none m hx hxb htx hax he] at hOs
      simp at hOs
    · rw [lab_half_some m hx hxb htx hax he] at hOs
      rw [lab_half_some m hy hyb hty hay he] at hCt
      by_cases h1 : m.halves.idxOf x ≤ m.halves.idxOf e
      · by_cases h2 : m.halves.idxOf y ≤ m.halves.idxOf e
        · simp [h2] at hCt
        · omega
      · simp [h1] at hOs

end Matchings'

end Recon

/-- **Corrected conditional helper** for `iso_of_encodingWalk_eq`: as
`iso_of_encodingWalk_eq_of_props`, with the non-crossing hypotheses `hnu`, `htu` replaced by the
true statements that no half edge lies inside a non-tree pair (`hnh`) and no dart of `ba` lies
inside a tree pair (`htb`). -/
theorem iso_of_encodingWalk_eq_of_pair_props {D D' : Type} [DecidableEq D] [DecidableEq D']
    {m : MData D} {m' : MData D'} (hm : m.IsMullin) (hm' : m'.IsMullin)
    (hw : m.encodingWalk = m'.encodingWalk)
    (hnd : m.contour.Nodup)
    (hmem : ∀ d ∈ m.dom, d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp)
    (hend : ∀ x, m.contour.getLast? = some x → m.cstep x = m.sigInv m.c2)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg)
    (hhal : m.contour.filter (fun x => decide (m.alp x = x)) = m.halves.reverse)
    (hnn : ∀ {i j k l : ℕ}, NTPair m i j → NTPair m k l → i < k → k < j → l < j)
    (hnh : ∀ {i j t : ℕ}, NTPair m i j → i < t → t < j → ¬ HalfAt m t)
    (htn : ∀ {i j k l : ℕ}, TPair m i j → TPair m k l → i < k → k < j → l < j)
    (htb : ∀ {i j t : ℕ}, TPair m i j → i < t → t < j → ¬ BaAt m t)
    (hnd' : m'.contour.Nodup)
    (hmem' : ∀ d ∈ m'.dom, d ∈ m'.contour ↔ d ∉ m'.baSeg.map m'.alp)
    (hend' : ∀ x, m'.contour.getLast? = some x → m'.cstep x = m'.sigInv m'.c2)
    (hba' : m'.contour.filter (fun x => decide (x ∈ m'.baSeg)) = m'.baSeg)
    (hhal' : m'.contour.filter (fun x => decide (m'.alp x = x)) = m'.halves.reverse)
    (hnn' : ∀ {i j k l : ℕ}, NTPair m' i j → NTPair m' k l → i < k → k < j → l < j)
    (hnh' : ∀ {i j t : ℕ}, NTPair m' i j → i < t → t < j → ¬ HalfAt m' t)
    (htn' : ∀ {i j k l : ℕ}, TPair m' i j → TPair m' k l → i < k → k < j → l < j)
    (htb' : ∀ {i j t : ℕ}, TPair m' i j → i < t → t < j → ¬ BaAt m' t) :
    MData.Iso m m' := by
  have Pt := Recon.posMatchingT hm hnd hmem hba htn htb
  have Pt' := Recon.posMatchingT hm' hnd' hmem' hba' htn' htb'
  have Pn := Recon.posMatchingNT hm hnd hmem hba hhal hnn hnh
  have Pn' := Recon.posMatchingNT hm' hnd' hmem' hba' hhal' hnn' hnh'
  obtain ⟨Rt, Rn⟩ := Recon.rel_eq hw Pt Pt' Pn Pn'
  exact ⟨Recon.reconF m m', Recon.recon_isIso hw
    (fun hx hx' => Recon.pos_data hw Rt Rn hm hnd hmem hba hm' hnd' hmem' hba' hx hx')
    hm hnd hmem hba hhal hend hm' hnd' hmem' hba' hhal' hend'⟩

/-- **The encoding walk determines a Mullin map up to isomorphism** (marks included). -/
theorem iso_of_encodingWalk_eq {D D' : Type} [DecidableEq D] [DecidableEq D']
    {m : MData D} {m' : MData D'} (hm : m.IsMullin) (hm' : m'.IsMullin)
    (h : m.encodingWalk = m'.encodingWalk) : MData.Iso m m' :=
  iso_of_encodingWalk_eq_of_pair_props hm hm' h
    (IsMullin.contour_nodup hm) (fun _ hd => IsMullin.mem_contour_iff hm hd)
    (IsMullin.contour_hend hm) (contour_filter_ba hm) (contour_filter_half hm)
    (fun hij hkl hik hkj => IsMullin.ntpair_nested hm hij hkl hik hkj)
    (fun hij hit htj => IsMullin.ntpair_no_half hm hij hit htj)
    (fun hij hkl hik hkj => IsMullin.tpair_nested hm hij hkl hik hkj)
    (fun hij hit htj => IsMullin.tpair_no_ba hm hij hit htj)
    (IsMullin.contour_nodup hm') (fun _ hd => IsMullin.mem_contour_iff hm' hd)
    (IsMullin.contour_hend hm') (contour_filter_ba hm') (contour_filter_half hm')
    (fun hij hkl hik hkj => IsMullin.ntpair_nested hm' hij hkl hik hkj)
    (fun hij hit htj => IsMullin.ntpair_no_half hm' hij hit htj)
    (fun hij hkl hik hkj => IsMullin.tpair_nested hm' hij hkl hik hkj)
    (fun hij hit htj => IsMullin.tpair_no_ba hm' hij hit htj)

end DirectedUST.Mullin
