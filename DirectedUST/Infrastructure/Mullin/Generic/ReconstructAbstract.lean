module

public import DirectedUST.Infrastructure.Mullin.Generic.ReconstructPairs

/-!
# Reconstruction of a Mullin map from its encoding walk: the abstract spike (packet C3-B)

`iso_of_encodingWalk_eq_of_props` is the **conditional helper** for `iso_of_encodingWalk_eq`: two
intrinsic Mullin data `m`, `m'` with equal encoding walks are isomorphic (`MData.Iso`, marks
included), *assuming* for each of them the coverage facts of the contour and the four non-crossing
properties of the contour (`NTPair`/`TPair` nested, no unmatched position inside a pair).  These
are hypotheses of this helper only (hard rule 3); packets C2-B/C2-C discharge them for every
`m.IsMullin`.  The isomorphism sends the dart at contour position `i` of `m` to the dart at
position `i` of `m'` and the reverse of a dart of `ba` to the reverse of the image
(`reconF`).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

namespace Recon

variable {D : Type} [DecidableEq D]

/-! ### The reconstruction map -/

section Construction

variable {D' : Type} [DecidableEq D']

/-- The candidate isomorphism: a contour dart goes to the dart at the same contour position; the
reverse of a boundary dart goes to the reverse of the image. -/
def reconF (m : MData D) (m' : MData D') (d : D) : D' :=
  if d ∈ m.contour then m'.contour.getD (m.contour.idxOf d) m'.c1
  else m'.alp (m'.contour.getD (m.contour.idxOf (m.alp d)) m'.c1)

theorem reconF_contour {m : MData D} {m' : MData D'} (hnd : m.contour.Nodup) {i : ℕ} {x : D}
    {x' : D'} (hx : m.contour[i]? = some x) (hx' : m'.contour[i]? = some x') :
    reconF m m' x = x' := by
  have hxc : x ∈ m.contour := List.mem_iff_getElem?.mpr ⟨i, hx⟩
  obtain ⟨hi, hxi⟩ := List.getElem?_eq_some_iff.mp hx
  have hidx : m.contour.idxOf x = i := by
    rw [← hxi]; exact hnd.idxOf_getElem i hi
  unfold reconF
  simp only [hxc, ↓reduceIte]
  rw [hidx, List.getD_eq_getElem?_getD, hx']
  rfl

theorem reconF_alp_ba {m : MData D} {m' : MData D'} {b : D} (hb : b ∈ m.contour)
    (hab : m.alp b ∉ m.contour) (haa : m.alp (m.alp b) = b) :
    reconF m m' (m.alp b) = m'.alp (reconF m m' b) := by
  unfold reconF
  simp only [hab, hb, ↓reduceIte]
  rw [haa]


theorem sig_cstep {m : MData D} (hm : m.IsMullin) {x : D} (hx : x ∈ m.dom) :
    m.sig (m.cstep x) = if m.tree x = true then m.alp x else x := by
  unfold MData.cstep
  by_cases ht : m.tree x = true
  · simp only [ht, ↓reduceIte]
    exact (mu_closure m hm (mu_closure m hm hx).1).2.2.2.2.1
  · simp only [ht, ↓reduceIte]
    exact (mu_closure m hm hx).2.2.2.2.1

theorem c2_eq {m : MData D} (hm : m.IsMullin)
    (hend : ∀ x, m.contour.getLast? = some x → m.cstep x = m.sigInv m.c2) {k : ℕ} {x : D}
    (hk : m.contour[k]? = some x) (hkn : k + 1 = m.contour.length) :
    m.c2 = if m.tree x = true then m.alp x else x := by
  have hl : m.contour.getLast? = some x := by
    rw [List.getLast?_eq_getElem?, ← hkn]; simpa using hk
  have h1 := hend x hl
  have h2 := sig_cstep hm (contour_sub_dom m hm hk)
  rw [h1, (mu_closure m hm (mu_c2 m hm)).2.2.2.2.1] at h2
  exact h2

theorem sig_succ {m : MData D} (hm : m.IsMullin) {i : ℕ} {x y : D} (hx : m.contour[i]? = some x)
    (hy : m.contour[i+1]? = some y) : m.sig y = if m.tree x = true then m.alp x else x := by
  obtain ⟨x2, hx2, rfl⟩ := contour_succ m hy
  rw [hx] at hx2
  obtain rfl := Option.some.inj hx2
  exact sig_cstep hm (contour_sub_dom m hm hx)

theorem sig_zero {m : MData D} (hm : m.IsMullin) {x : D} (hx : m.contour[0]? = some x) :
    m.sig x = m.c1 := by
  rw [contour_zero] at hx
  obtain rfl := Option.some.inj hx
  exact (mu_closure m hm (mu_c1 m hm)).2.2.2.2.1

theorem halves_facts {m : MData D} (hm : m.IsMullin)
    (hhal : m.contour.filter (fun x => decide (m.alp x = x)) = m.halves.reverse) {h : D}
    (hh : h ∈ m.halves) :
    ∃ i : ℕ, m.contour[i]? = some h ∧ m.tree h = false ∧ m.alp h = h ∧ h ∉ m.baSeg := by
  have h1 : h ∈ m.halves.reverse := List.mem_reverse.mpr hh
  rw [← hhal] at h1
  obtain ⟨hc, hp⟩ := List.mem_filter.mp h1
  have hal : m.alp h = h := by simpa using hp
  have hd := mem_contour_sub_dom m hm hc
  have ht : m.tree h = false := by
    by_contra hne
    exact (mu_tree m hm hd (by simpa using hne)).2 hal
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
  refine ⟨i, hi, ht, hal, ?_⟩
  intro hb
  have := mu_baT m hm h hb
  rw [ht] at this; exact absurd this (by simp)

theorem mem_halves_of_half {m : MData D} (hm : m.IsMullin) {e : D} (he : e ∈ m.dom)
    (hh : m.alp e = e) : e ∈ m.halves := by
  have := mu_half m hm e he hh
  unfold MData.halves
  exact List.mem_filter.mpr ⟨this, by simpa using hh⟩

end Construction

section Iso

variable {D' : Type} [DecidableEq D'] {m : MData D} {m' : MData D'}

theorem recon_isIso (hw : m.encodingWalk = m'.encodingWalk)
    (hpos : ∀ {i : ℕ} {x : D} {x' : D'}, m.contour[i]? = some x → m'.contour[i]? = some x' →
      m.tree x = m'.tree x' ∧ (x ∈ m.baSeg ↔ x' ∈ m'.baSeg) ∧ (m.alp x = x ↔ m'.alp x' = x') ∧
        ∀ j : ℕ, m.contour[j]? = some (m.alp x) ↔ m'.contour[j]? = some (m'.alp x'))
    (hm : m.IsMullin) (hnd : m.contour.Nodup)
    (hmem : ∀ d ∈ m.dom, d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg)
    (hhal : m.contour.filter (fun x => decide (m.alp x = x)) = m.halves.reverse)
    (hend : ∀ x, m.contour.getLast? = some x → m.cstep x = m.sigInv m.c2)
    (hm' : m'.IsMullin) (hnd' : m'.contour.Nodup)
    (hmem' : ∀ d ∈ m'.dom, d ∈ m'.contour ↔ d ∉ m'.baSeg.map m'.alp)
    (hba' : m'.contour.filter (fun x => decide (x ∈ m'.baSeg)) = m'.baSeg)
    (hhal' : m'.contour.filter (fun x => decide (m'.alp x = x)) = m'.halves.reverse)
    (hend' : ∀ x, m'.contour.getLast? = some x → m'.cstep x = m'.sigInv m'.c2) :
    MData.IsIso (reconF m m') m m' := by
  set f := reconF m m' with hf
  have hlen : m.contour.length = m'.contour.length := by
    rw [← encodingWalk_length' m, ← encodingWalk_length' m', hw]
  have hex : ∀ {i : ℕ} {x : D}, m.contour[i]? = some x → ∃ x', m'.contour[i]? = some x' := by
    intro i x hx
    have := getElem?_lt hx
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hfc : ∀ {i : ℕ} {x : D} {x' : D'}, m.contour[i]? = some x → m'.contour[i]? = some x' →
      f x = x' := fun hx hx' => reconF_contour hnd hx hx'
  have hmap : m'.contour = m.contour.map f := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map]
    by_cases hi : i < m.contour.length
    · obtain ⟨x, hx⟩ : ∃ x, m.contour[i]? = some x := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨x', hx'⟩ := hex hx
      rw [hx, hx', Option.map_some, hfc hx hx']
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; rfl
  have hfinj : ∀ x ∈ m.contour, ∀ y ∈ m.contour, f x = f y → x = y := by
    have := hnd'
    rw [hmap] at this
    exact fun x hx y hy h => List.inj_on_of_nodup_map this hx hy h
  -- local data at a contour dart
  have hposc : ∀ x ∈ m.contour, m'.tree (f x) = m.tree x ∧ (f x ∈ m'.baSeg ↔ x ∈ m.baSeg) ∧
      (m'.alp (f x) = f x ↔ m.alp x = x) := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨x', hx'⟩ := hex hi
    have := hpos hi hx'
    rw [hfc hi hx']
    exact ⟨this.1.symm, this.2.1.symm, this.2.2.1.symm⟩
  have hbamap : m'.baSeg = m.baSeg.map f := by
    have h1 : m'.contour.filter (fun x => decide (x ∈ m'.baSeg)) = m.baSeg.map f := by
      rw [hmap, List.filter_map]
      conv_rhs => rw [← hba]
      congr 1
      apply List.filter_congr
      intro x hx
      have := (hposc x hx).2.1
      simp only [Function.comp, decide_eq_decide]
      exact this
    rw [hba'] at h1; exact h1
  have hhalmap : m'.halves = m.halves.map f := by
    have h1 : m'.contour.filter (fun x => decide (m'.alp x = x)) = (m.halves.map f).reverse := by
      rw [hmap, List.filter_map, ← List.map_reverse, ← hhal]
      congr 1
      apply List.filter_congr
      intro x hx
      have := (hposc x hx).2.2
      simp only [Function.comp, decide_eq_decide]
      exact this
    rw [hhal'] at h1
    exact List.reverse_inj.mp h1
  have hdom : ∀ d ∈ m.dom, d ∈ m.contour ∨ ∃ b ∈ m.baSeg, d = m.alp b := by
    intro d hd
    by_cases hc : d ∈ m.contour
    · exact Or.inl hc
    · right
      have : d ∈ m.baSeg.map m.alp := by
        by_contra h; exact hc ((hmem d hd).mpr h)
      obtain ⟨b, hb, e⟩ := List.mem_map.mp this
      exact ⟨b, hb, e.symm⟩
  have hbI : ∀ b ∈ m.baSeg, b ∈ m.contour ∧ m.alp b ∉ m.contour ∧ m.alp (m.alp b) = b ∧
      b ∈ m.dom ∧ m.alp b ∈ m.dom := by
    intro b hb
    have h1 := ba_sub_contour hba b hb
    have h4 := mem_contour_sub_dom m hm h1
    obtain ⟨h5, -, -, h3, -⟩ := mu_closure m hm h4
    exact ⟨h1, alp_ba_not_mem hm hmem hba hb, h3, h4, h5⟩
  have hfb : ∀ b ∈ m.baSeg, f (m.alp b) = m'.alp (f b) ∧ f b ∈ m'.baSeg := by
    intro b hb
    obtain ⟨h1, h2, h3, -⟩ := hbI b hb
    exact ⟨reconF_alp_ba h1 h2 h3, by rw [hbamap]; exact List.mem_map_of_mem hb⟩
  have hfc' : ∀ x ∈ m.contour, f x ∈ m'.contour := by
    intro x hx; rw [hmap]; exact List.mem_map_of_mem hx
  have hfd' : ∀ x ∈ m.contour, f x ∈ m'.dom := fun x hx => mem_contour_sub_dom m' hm' (hfc' x hx)
  have hfalp : ∀ d ∈ m.dom, f (m.alp d) = m'.alp (f d) := by
    intro d hd
    rcases hdom d hd with hdc | ⟨b, hb, rfl⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hdc
      obtain ⟨x', hx'⟩ := hex hi
      have hfd := hfc hi hx'
      by_cases hdb : d ∈ m.baSeg
      · exact (hfb d hdb).1
      · obtain ⟨hac, -⟩ := alp_mem_contour hm hmem hba hdc hdb
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hac
        have hj' := ((hpos hi hx').2.2.2 j).mp hj
        rw [hfc hj hj', hfd]
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hbI b hb
      rw [h3, (hfb b hb).1]
      exact ((mu_closure m' hm' (hfd' b h1)).2.2.2.1).symm
  have hftree : ∀ d ∈ m.dom, m'.tree (f d) = m.tree d := by
    intro d hd
    rcases hdom d hd with hdc | ⟨b, hb, rfl⟩
    · exact (hposc d hdc).1
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hbI b hb
      rw [(hfb b hb).1, tree_alp m' hm' (hfd' b h1), tree_alp m hm h4]
      exact (hposc b h1).1
  have hn : 0 < m.contour.length := List.length_pos_of_ne_nil (contour_ne_nil m)
  obtain ⟨xl, hxl⟩ : ∃ x, m.contour[m.contour.length - 1]? = some x :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨xl', hxl'⟩ : ∃ x, m'.contour[m.contour.length - 1]? = some x :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hc2m := c2_eq hm hend hxl (by omega)
  have hc2m' := c2_eq hm' hend' hxl' (by omega)
  have hfa : ∀ y ∈ m.dom, f (if m.tree y = true then m.alp y else y) =
      if m'.tree (f y) = true then m'.alp (f y) else f y := by
    intro y hy
    rw [hftree y hy]
    split_ifs
    exacts [hfalp y hy, rfl]
  have hfc2 : f m.c2 = m'.c2 := by
    rw [hc2m, hc2m', hfa xl (contour_sub_dom m hm hxl), hfc hxl hxl']
  have hfc1 : f m.c1 = m'.c1 := by
    by_cases hbn : m.baSeg = []
    · have hbn' : m'.baSeg = [] := by rw [hbamap, hbn]; rfl
      rw [ba_nil_imp hm hbn, ba_nil_imp hm' hbn']; exact hfc2
    · have hbn' : m'.baSeg ≠ [] := by rw [hbamap]; simpa using hbn
      have h1 := ba_head hm hbn
      have h2 := ba_head hm' hbn'
      rw [hbamap, List.getElem?_map, h1] at h2
      simpa using h2
  have hfsig : ∀ d ∈ m.dom, f (m.sig d) = m'.sig (f d) := by
    intro d hd
    rcases hdom d hd with hdc | ⟨b, hb, rfl⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hdc
      obtain ⟨x', hx'⟩ := hex hi
      have hfd := hfc hi hx'
      rw [hfd]
      cases i with
      | zero =>
        rw [sig_zero hm hi, sig_zero hm' hx']; exact hfc1
      | succ k =>
        obtain ⟨xk, hxk, -⟩ := contour_succ m hi
        obtain ⟨xk', hxk'⟩ := hex hxk
        rw [sig_succ hm hxk hi, sig_succ hm' hxk' hx', hfa xk (contour_sub_dom m hm hxk),
          hfc hxk hxk']
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hbI b hb
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hb
      have hk' : m'.baSeg[k]? = some (f b) := by rw [hbamap, List.getElem?_map, hk]; rfl
      rw [(hfb b hb).1]
      show f (m.phi b) = m'.phi (f b)
      rcases ba_chain hm hk with ⟨b2, hb2, hphi⟩ | ⟨hnone, hphi⟩ <;>
        rcases ba_chain hm' hk' with ⟨b2', hb2', hphi'⟩ | ⟨hnone', hphi'⟩
      · rw [hphi, hphi']
        have : m'.baSeg[k+1]? = some (f b2) := by rw [hbamap, List.getElem?_map, hb2]; rfl
        rw [hb2'] at this
        exact (Option.some.inj this).symm
      · rw [hbamap, List.getElem?_map, hb2] at hnone'; simp at hnone'
      · rw [hbamap, List.getElem?_map, hnone] at hb2'; simp at hb2'
      · rw [hphi, hphi']; exact hfc2
  have hmaps : ∀ d ∈ m.dom, f d ∈ m'.dom := by
    intro d hd
    rcases hdom d hd with hdc | ⟨b, hb, rfl⟩
    · exact hfd' d hdc
    · obtain ⟨h1, -⟩ := hbI b hb
      rw [(hfb b hb).1]
      exact (mu_closure m' hm' (hfd' b h1)).1
  have hinj : ∀ d ∈ m.dom, ∀ e ∈ m.dom, f d = f e → d = e := by
    intro d hd e he hde
    rcases hdom d hd with hdc | ⟨b, hb, rfl⟩ <;> rcases hdom e he with hec | ⟨b2, hb2, rfl⟩
    · exact hfinj d hdc e hec hde
    · exfalso
      rw [(hfb b2 hb2).1] at hde
      exact alp_ba_not_mem hm' hmem' hba' (hfb b2 hb2).2 (hde ▸ hfc' d hdc)
    · exfalso
      rw [(hfb b hb).1] at hde
      exact alp_ba_not_mem hm' hmem' hba' (hfb b hb).2 (hde ▸ hfc' e hec)
    · obtain ⟨h1, -⟩ := hbI b hb
      obtain ⟨h1', -⟩ := hbI b2 hb2
      rw [(hfb b hb).1, (hfb b2 hb2).1] at hde
      have := congrArg m'.alp hde
      rw [(mu_closure m' hm' (hfd' b h1)).2.2.2.1,
        (mu_closure m' hm' (hfd' b2 h1')).2.2.2.1] at this
      rw [hfinj b h1 b2 h1' this]
  have hsurj : ∀ d' ∈ m'.dom, ∃ d ∈ m.dom, f d = d' := by
    intro d' hd'
    by_cases hc : d' ∈ m'.contour
    · rw [hmap] at hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      exact ⟨x, mem_contour_sub_dom m hm hx, rfl⟩
    · have : d' ∈ m'.baSeg.map m'.alp := by
        by_contra h; exact hc ((hmem' d' hd').mpr h)
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp this
      rw [hbamap] at hb'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
      obtain ⟨h1, h2, h3, h4, h5⟩ := hbI b hb
      exact ⟨m.alp b, h5, (hfb b hb).1⟩
  have hvidx : m.vidx = m'.vidx := by
    have hlet : ∀ k b, m.baSeg[k]? = some b → (k < m.vidx ↔ k < m'.vidx) := by
      intro k b hk
      have hb : b ∈ m.baSeg := List.mem_iff_getElem?.mpr ⟨k, hk⟩
      obtain ⟨hbc, -⟩ := hbI b hb
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hbc
      obtain ⟨x', hx'⟩ := hex hp
      have hfp := hfc hp hx'
      have hb' : x' ∈ m'.baSeg := by rw [← hfp]; exact (hfb b hb).2
      have w1 := lab_ba m hp hb
      have w2 := lab_ba m' hx' hb'
      have hi1 : m.baSeg.idxOf b = k := by
        obtain ⟨hk1, hk2⟩ := List.getElem?_eq_some_iff.mp hk
        rw [← hk2]; exact (ba_nodup hnd hba).idxOf_getElem k hk1
      have hi2 : m'.baSeg.idxOf x' = k := by
        rw [← hfp, hbamap, idxOf_map_of_injOn (fun x hx y hy h =>
          hfinj x (ba_sub_contour hba x hx) y (ba_sub_contour hba y hy) h) hb, hi1]
      rw [hw] at w1
      have h := Option.some.inj (w1.symm.trans w2)
      rw [hi1, hi2] at h
      by_cases h1 : k < m.vidx <;> by_cases h2 : k < m'.vidx <;> simp [h1, h2] at h ⊢
    by_contra hne
    have hv1 := mu_vidx m hm
    have hv2 := mu_vidx m' hm'
    have hbl : m'.baSeg.length = m.baSeg.length := by rw [hbamap]; simp
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have hkl : m.vidx < m.baSeg.length := by omega
      obtain ⟨b, hb⟩ : ∃ b, m.baSeg[m.vidx]? = some b := ⟨_, List.getElem?_eq_getElem hkl⟩
      exact lt_irrefl _ ((hlet _ b hb).mpr h)
    · have hkl : m'.vidx < m.baSeg.length := by omega
      obtain ⟨b, hb⟩ : ∃ b, m.baSeg[m'.vidx]? = some b := ⟨_, List.getElem?_eq_getElem hkl⟩
      exact lt_irrefl _ ((hlet _ b hb).mp h)
  have hinjH : ∀ x ∈ m.halves, ∀ y ∈ m.halves, f x = f y → x = y := by
    intro x hx y hy h
    obtain ⟨i, hi, -⟩ := halves_facts hm hhal hx
    obtain ⟨j, hj, -⟩ := halves_facts hm hhal hy
    exact hfinj x (List.mem_iff_getElem?.mpr ⟨i, hi⟩) y (List.mem_iff_getElem?.mpr ⟨j, hj⟩) h
  have hebar : m.ebar.map f = m'.ebar := by
    rcases mu_ebar m hm with he | ⟨e, hed, he, hea⟩
    · rw [he]
      rcases mu_ebar m' hm' with he' | ⟨e', hed', he', hea'⟩
      · rw [he']; rfl
      · exfalso
        have hh' : e' ∈ m'.halves := mem_halves_of_half hm' hed' hea'
        rw [hhalmap] at hh'
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hh'
        obtain ⟨i, hi, ht, ha, hb⟩ := halves_facts hm hhal hh
        obtain ⟨x', hx'⟩ := hex hi
        have hfi := hfc hi hx'
        have p := hpos hi hx'
        have w1 := lab_half_none m hi hb ht ha he
        have hb' : x' ∉ m'.baSeg := fun hh => hb (p.2.1.mpr hh)
        have ht' : m'.tree x' = false := by rw [← p.1]; exact ht
        have ha' : m'.alp x' = x' := p.2.2.1.mp ha
        rw [hfi] at he'
        have w2 := lab_half_some m' hx' hb' ht' ha' he'
        rw [← hw, w1] at w2
        simp at w2
    · have heh : e ∈ m.halves := mem_halves_of_half hm hed hea
      obtain ⟨i, hi, ht, ha, hb⟩ := halves_facts hm hhal heh
      obtain ⟨x', hx'⟩ := hex hi
      have hfi := hfc hi hx'
      have p := hpos hi hx'
      have hb' : x' ∉ m'.baSeg := fun hh => hb (p.2.1.mpr hh)
      have ht' : m'.tree x' = false := by rw [← p.1]; exact ht
      have ha' : m'.alp x' = x' := p.2.2.1.mp ha
      have w1 : m.encodingWalk[i]? = some Step.e2 := by
        rw [lab_half_some m hi hb ht ha he]; simp
      rcases mu_ebar m' hm' with he' | ⟨e', hed', he', hea'⟩
      · exfalso
        have w2 := lab_half_none m' hx' hb' ht' ha' he'
        rw [← hw, w1] at w2
        simp at w2
      · rw [he]
        show some (f e) = m'.ebar
        rw [he']
        congr 1
        have hh' : e' ∈ m'.halves := mem_halves_of_half hm' hed' hea'
        have hfeh : f e ∈ m'.halves := by rw [hhalmap]; exact List.mem_map_of_mem heh
        have w2 := lab_half_some m' hx' hb' ht' ha' he'
        have ineq1 : m'.halves.idxOf x' ≤ m'.halves.idxOf e' := by
          rw [← hw, w1] at w2
          by_contra hcon
          simp [hcon] at w2
        have hh2 := hh'
        rw [hhalmap] at hh2
        obtain ⟨h, hh, hfh⟩ := List.mem_map.mp hh2
        obtain ⟨i2, hi2, ht2, ha2, hb2⟩ := halves_facts hm hhal hh
        obtain ⟨y', hy'⟩ := hex hi2
        have hfi2 := hfc hi2 hy'
        have p2 := hpos hi2 hy'
        have hb2' : y' ∉ m'.baSeg := fun hh => hb2 (p2.2.1.mpr hh)
        have ht2' : m'.tree y' = false := by rw [← p2.1]; exact ht2
        have ha2' : m'.alp y' = y' := p2.2.2.1.mp ha2
        have hyy : y' = e' := hfi2.symm.trans hfh
        have w3 := lab_half_some m hi2 hb2 ht2 ha2 he
        have w4 : m'.encodingWalk[i2]? = some Step.e2 := by
          rw [lab_half_some m' hy' hb2' ht2' ha2' he', hyy]; simp
        rw [← hw, w3] at w4
        have ineq2 : m.halves.idxOf h ≤ m.halves.idxOf e := by
          by_contra hcon
          simp [hcon] at w4
        have e1 : m'.halves.idxOf (f h) = m.halves.idxOf h := by
          rw [hhalmap]; exact idxOf_map_of_injOn hinjH hh
        have e2 : m'.halves.idxOf (f e) = m.halves.idxOf e := by
          rw [hhalmap]; exact idxOf_map_of_injOn hinjH heh
        rw [hfi] at e2
        rw [hfh] at e1
        have : m'.halves.idxOf x' = m'.halves.idxOf e' := by omega
        rw [← hfi] at this
        exact ((List.idxOf_inj hfeh).mp this)
  exact ⟨⟨⟨fun d hd => hmaps d hd, fun d hd e he h => hinj d hd e he h, fun d' hd' => by
      obtain ⟨d, hd, e⟩ := hsurj d' hd'
      exact ⟨d, hd, e⟩⟩,
    fun d hd => ⟨hfalp d hd, hfsig d hd, hftree d hd⟩, hfc1, hfc2⟩, hvidx, hebar⟩

end Iso

end Recon

/-- **Conditional helper for `iso_of_encodingWalk_eq`.**  Two intrinsic Mullin data with equal
encoding walks are isomorphic, provided each satisfies the following facts (to be discharged for
every `IsMullin` datum by packets C2-B and C2-C):
* `hnd`, `hmem`: the contour is duplicate-free and contains exactly the darts of `dom` that are
  not reverses of darts of `ba`;
* `hend`: the exploration stops where the contour definition says;
* `hba`, `hhal`: the darts of `ba` occur in the contour in the order of `ba`, and the half edges
  occur in the contour in the reverse of the order of `halves`;
* the four non-crossing properties `hnn`, `hnu`, `htn`, `htu`. -/
theorem iso_of_encodingWalk_eq_of_props {D D' : Type} [DecidableEq D] [DecidableEq D']
    {m : MData D} {m' : MData D'} (hm : m.IsMullin) (hm' : m'.IsMullin)
    (hw : m.encodingWalk = m'.encodingWalk)
    (hnd : m.contour.Nodup)
    (hmem : ∀ d ∈ m.dom, d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp)
    (hend : ∀ x, m.contour.getLast? = some x → m.cstep x = m.sigInv m.c2)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg)
    (hhal : m.contour.filter (fun x => decide (m.alp x = x)) = m.halves.reverse)
    (hnn : ∀ {i j k l : ℕ}, NTPair m i j → NTPair m k l → i < k → k < j → l < j)
    (hnu : ∀ {i j t : ℕ}, NTPair m i j → i < t → t < j → ¬ Unmatched m t)
    (htn : ∀ {i j k l : ℕ}, TPair m i j → TPair m k l → i < k → k < j → l < j)
    (htu : ∀ {i j t : ℕ}, TPair m i j → i < t → t < j → ¬ Unmatched m t)
    (hnd' : m'.contour.Nodup)
    (hmem' : ∀ d ∈ m'.dom, d ∈ m'.contour ↔ d ∉ m'.baSeg.map m'.alp)
    (hend' : ∀ x, m'.contour.getLast? = some x → m'.cstep x = m'.sigInv m'.c2)
    (hba' : m'.contour.filter (fun x => decide (x ∈ m'.baSeg)) = m'.baSeg)
    (hhal' : m'.contour.filter (fun x => decide (m'.alp x = x)) = m'.halves.reverse)
    (hnn' : ∀ {i j k l : ℕ}, NTPair m' i j → NTPair m' k l → i < k → k < j → l < j)
    (hnu' : ∀ {i j t : ℕ}, NTPair m' i j → i < t → t < j → ¬ Unmatched m' t)
    (htn' : ∀ {i j k l : ℕ}, TPair m' i j → TPair m' k l → i < k → k < j → l < j)
    (htu' : ∀ {i j t : ℕ}, TPair m' i j → i < t → t < j → ¬ Unmatched m' t) :
    MData.Iso m m' := by
  have Pt := Recon.posMatching_t hm hnd hmem hba htn htu
  have Pt' := Recon.posMatching_t hm' hnd' hmem' hba' htn' htu'
  have Pn := Recon.posMatching_nt hm hnd hmem hba hhal hnn hnu
  have Pn' := Recon.posMatching_nt hm' hnd' hmem' hba' hhal' hnn' hnu'
  obtain ⟨Rt, Rn⟩ := Recon.rel_eq hw Pt Pt' Pn Pn'
  exact ⟨Recon.reconF m m', Recon.recon_isIso hw
    (fun hx hx' => Recon.pos_data hw Rt Rn hm hnd hmem hba hm' hnd' hmem' hba' hx hx')
    hm hnd hmem hba hhal hend hm' hnd' hmem' hba' hhal' hend'⟩

end DirectedUST.Mullin
