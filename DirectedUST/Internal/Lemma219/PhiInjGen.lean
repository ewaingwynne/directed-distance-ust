module

public import DirectedUST.Internal.Lemma219.CutClasses2b
public import DirectedUST.Infrastructure.Mullin.Generic.TransportGeo

/-!
# Injectivity of Φ, generic part (packet LG17, part 1)

Two Mullin data `m`, `m'` with geodesic cuts `IsCut h P SL SR`, `IsCut h' P' SL' SR'` whose left and
right restrictions are isomorphic (`fL`, `fR`, as unmarked isomorphisms) are unmarked-isomorphic.

The piecewise map `f = fL` on `SL`, `fR` elsewhere is well defined because both `fL` and `fR` carry
`P` onto `P'` (`P = ccwArc m^L` is intrinsic in the left restriction by `IsCut.left_ccwArc`, and
`P = ba (m^R)` by `IsCut.right_baSeg`), hence agree on the common darts `P ∪ α̂ P`.  That `f`
commutes with `σ` follows from the corner-corrected interleaving of the two restricted rotations
(`GlueSigEq`, which is the statement of `sig_glue`, see `glueSigEq_real` in `PhiInj.lean` for the
real instance).
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

section Gen

theorem injIte_pos {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem injIte_neg {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

variable {D : Type} [DecidableEq D]

/-- the left cut map of `m` along a set `SL` of left darts -/
abbrev injCutL (m : MData D) (SL : List D) : MData D :=
  restrict m SL m.tree (bd m 0) (sigOn m SL (m.alp (bd m (m.baSeg.length - 1)))) m.baSeg.length

/-- the right cut map of `m` along the path `P` and the set `SR` of right darts -/
abbrev injCutR (m : MData D) (P SR : List D) (trR : D → Bool) : MData D :=
  restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1)))) P.length

/-- the rotation of `m` is the interleaving of the two restricted rotations, with the two corner
exceptions (the statement of `sig_glue`) -/
def GlueSigEq (m : MData D) (P SL SR : List D) (trR : D → Bool) : Prop :=
  ∀ x ∈ m.dom, m.sig x =
    if x = (injCutL m SL).sigInv (injCutL m SL).c2 then (injCutR m P SR trR).c2
    else if x = (injCutR m P SR trR).sigInv (injCutR m P SR trR).c1 then (injCutL m SL).c1
    else if x ∈ (injCutR m P SR trR).dom ∧ (x ∈ P ∨ x ∉ (injCutL m SL).dom) then
      (injCutR m P SR trR).sig x
    else (injCutL m SL).sig x

/-- the hypotheses of the generic piecewise-isomorphism argument -/
structure CutIsoData {m m' : MData D} (h : m.IsMullin) (h' : m'.IsMullin)
    (P SL SR P' SL' SR' : List D) (trR trR' : D → Bool) where
  hc : IsCut h P SL SR
  hc' : IsCut h' P' SL' SR'
  htrR : ∀ d ∈ SR, trR d = true ↔ (m.tree d = true ∨ d ∈ P ∨ m.alp d ∈ P)
  htrR' : ∀ d ∈ SR', trR' d = true ↔ (m'.tree d = true ∨ d ∈ P' ∨ m'.alp d ∈ P')
  hgl : GlueSigEq m P SL SR trR
  hgl' : GlueSigEq m' P' SL' SR' trR'
  hML : (injCutL m SL).IsMullin
  hMR : (injCutR m P SR trR).IsMullin
  hML' : (injCutL m' SL').IsMullin
  hMR' : (injCutR m' P' SR' trR').IsMullin
  fL : D → D
  fR : D → D
  hfL : MData.IsUnmarkedIso fL (injCutL m SL) (injCutL m' SL')
  hfR : MData.IsUnmarkedIso fR (injCutR m P SR trR) (injCutR m' P' SR' trR')

namespace CutIsoData

variable {m m' : MData D} {h : m.IsMullin} {h' : m'.IsMullin} {P SL SR P' SL' SR' : List D}
  {trR trR' : D → Bool}

/-- the corner `σ α̂ b_{L-1}` of `m` lies in the right set (it is `c2` of the right cut map) -/
theorem corner_mem (hc : IsCut h P SL SR) (hgl : GlueSigEq m P SL SR trR)
    (hMR : (injCutR m P SR trR).IsMullin) :
    m.sig (m.alp (bd m (m.baSeg.length - 1))) ∈ SR := by
  have hpos := baSeg_length_pos h hc.path hc.simple hc.ne
  have hx : m.alp (bd m (m.baSeg.length - 1)) ∈ SL := hc.alpL _ ((hc.memL _).2
    ⟨bd_mem_dom h _, Or.inl (List.mem_append.2 (Or.inl (bd_mem_baSeg h (by omega))))⟩)
  have hxd : m.alp (bd m (m.baSeg.length - 1)) ∈ m.dom := hc.subL hx
  have h1 := hgl _ hxd
  have e : (injCutL m SL).sigInv (injCutL m SL).c2 = m.alp (bd m (m.baSeg.length - 1)) :=
    sigInvOn_sigOn m h hc.subL hx
  rw [injIte_pos e.symm] at h1
  rw [h1]
  exact hMR.c2_mem

variable (X : CutIsoData h h' P SL SR P' SL' SR' trR trR')

theorem TL : Transport X.fL (injCutL m SL) (injCutL m' SL') :=
  Transport.of_isUnmarkedIso X.hML X.hML' X.hfL

theorem TR : Transport X.fR (injCutR m P SR trR) (injCutR m' P' SR' trR') :=
  Transport.of_isUnmarkedIso X.hMR X.hMR' X.hfR

include X in
theorem hsgL : m.sig (m.alp (bd m (m.baSeg.length - 1))) ∈ SR := corner_mem X.hc X.hgl X.hMR
include X in
theorem hsgL' : m'.sig (m'.alp (bd m' (m'.baSeg.length - 1))) ∈ SR' :=
  corner_mem X.hc' X.hgl' X.hMR'

include X in
/-- `P' = f_L P` -/
theorem P_map_L : P' = P.map X.fL := by
  have h1 := X.TL.ccwArc_map
  have e1 := X.hc'.left_ccwArc X.hsgL' m'.tree
  have e2 := X.hc.left_ccwArc X.hsgL m.tree
  rw [e1, e2] at h1
  exact h1

include X in
/-- `P' = f_R P` -/
theorem P_map_R : P' = P.map X.fR := by
  have h1 := X.TR.baSeg
  rw [X.hc'.right_baSeg trR', X.hc.right_baSeg trR] at h1
  exact h1


/-- `bd m j` is the `j`-th dart of `ba`, `c2 = σ α̂ b_{L-1}` -/
theorem c2_eq_sig_alp_bd (h : m.IsMullin) (hpos : 0 < m.baSeg.length) :
    m.c2 = m.sig (m.alp (bd m (m.baSeg.length - 1))) := by
  obtain ⟨L, hL, -, -, hc2, -⟩ := ba_spec h
  have e : bd m L = m.c2 := hc2
  rw [← e, ← hL]
  obtain ⟨n, hn⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  rw [hn, bd_succ, Nat.add_sub_cancel]
  rfl

/-- off `SL`, a right dart is not on `P` (nor is its reverse) -/
theorem tr_iff_of_notL (hc : IsCut h P SL SR) {trR : D → Bool}
    (htrR : ∀ d ∈ SR, trR d = true ↔ (m.tree d = true ∨ d ∈ P ∨ m.alp d ∈ P))
    {d : D} (hdR : d ∈ SR) (hdL : d ∉ SL) : trR d = true ↔ m.tree d = true := by
  have hdm : d ∈ m.dom := hc.subR hdR
  rw [htrR d hdR]
  constructor
  · rintro (h1 | h1 | h1)
    · exact h1
    · exact absurd (hc.P_mem_SL h1) hdL
    · exact absurd ((hc.inter_iff.2 ⟨hdm, Or.inr h1⟩).1) hdL
  · exact fun h1 => Or.inl h1


theorem P_mem_SR (hc : IsCut h P SL SR) {p : D} (hp : p ∈ P) : p ∈ SR :=
  (hc.memR _).2 ⟨hc.P_sub_dom hp, Or.inl hp⟩

/-- the piecewise map: `f_L` on the left set, `f_R` elsewhere -/
def pwMap : D → D := fun d => if d ∈ SL then X.fL d else X.fR d

theorem pwMap_of_L {d : D} (hd : d ∈ SL) : X.pwMap d = X.fL d := injIte_pos hd

include X in
/-- `f_L` and `f_R` agree on the common darts -/
theorem agree {d : D} (hL : d ∈ SL) (hR : d ∈ SR) : X.fL d = X.fR d := by
  obtain ⟨hdm, hP⟩ := X.hc.inter_iff.1 ⟨hL, hR⟩
  have key : ∀ p ∈ P, X.fL p = X.fR p := by
    have : P.map X.fL = P.map X.fR := X.P_map_L.symm.trans X.P_map_R
    exact List.map_inj_left.1 this
  rcases hP with hp | hp
  · exact key d hp
  · have e1 := key _ hp
    have a1 : X.fL (m.alp d) = m'.alp (X.fL d) := X.TL.alp d hL
    have a2 : X.fR (m.alp d) = m'.alp (X.fR d) := X.TR.alp d hR
    have e2 : m'.alp (X.fL d) = m'.alp (X.fR d) := a1.symm.trans (e1.trans a2)
    have b1 : X.fL d ∈ m'.dom := X.hc'.subL (X.TL.mem' hL)
    have b2 : X.fR d ∈ m'.dom := X.hc'.subR (X.TR.mem' hR)
    rw [← h'.alp_alp b1, ← h'.alp_alp b2, e2]

include X in
theorem pwMap_of_R {d : D} (hd : d ∈ SR) : X.pwMap d = X.fR d := by
  by_cases hL : d ∈ SL
  · rw [X.pwMap_of_L hL]; exact X.agree hL hd
  · exact injIte_neg hL

include X in
theorem memP'_L (x : D) : x ∈ P' ↔ x ∈ P.map X.fL := by rw [← X.P_map_L]

include X in
theorem memP'_R (x : D) : x ∈ P' ↔ x ∈ P.map X.fR := by rw [← X.P_map_R]

include X in
theorem pullP_L {d : D} (hd : d ∈ SL) : X.fL d ∈ P' ↔ d ∈ P := by
  constructor
  · intro hmem
    have hmem := (X.memP'_L _).1 hmem
    obtain ⟨p, hp, hpd⟩ := List.mem_map.1 hmem
    have := (X.TL.inj (X.hc.P_mem_SL hp) hd).1 hpd
    rwa [← this]
  · intro hp
    exact (X.memP'_L _).2 (List.mem_map_of_mem hp)

include X in
theorem pullP_R {d : D} (hd : d ∈ SR) : X.fR d ∈ P' ↔ d ∈ P := by
  constructor
  · intro hmem
    have hmem := (X.memP'_R _).1 hmem
    obtain ⟨p, hp, hpd⟩ := List.mem_map.1 hmem
    have := (X.TR.inj (P_mem_SR X.hc hp) hd).1 hpd
    rwa [← this]
  · intro hp
    exact (X.memP'_R _).2 (List.mem_map_of_mem hp)

include X in
theorem pw_memL {d : D} (hd : d ∈ SL) : X.pwMap d ∈ SL' := by
  rw [X.pwMap_of_L hd]; exact X.TL.mem' hd

include X in
theorem pw_memR {d : D} (hd : d ∈ SR) : X.pwMap d ∈ SR' := by
  rw [X.pwMap_of_R hd]; exact X.TR.mem' hd

include X in
theorem pw_notL {d : D} (hdm : d ∈ m.dom) (hd : d ∉ SL) : X.pwMap d ∉ SL' := by
  intro hmem
  have hdR : d ∈ SR := (X.hc.cover d hdm).resolve_left hd
  rw [X.pwMap_of_R hdR] at hmem
  obtain ⟨-, hP⟩ := X.hc'.inter_iff.1 ⟨hmem, X.TR.mem' hdR⟩
  rcases hP with hp | hp
  · exact hd (X.hc.P_mem_SL ((X.pullP_R hdR).1 hp))
  · have a : X.fR (m.alp d) = m'.alp (X.fR d) := X.TR.alp d hdR
    rw [← a] at hp
    have := (X.pullP_R (X.hc.alpR d hdR)).1 hp
    exact hd ((X.hc.inter_iff.2 ⟨hdm, Or.inr this⟩).1)

include X in
theorem pw_notR {d : D} (hdm : d ∈ m.dom) (hd : d ∉ SR) : X.pwMap d ∉ SR' := by
  intro hmem
  have hdL : d ∈ SL := (X.hc.cover d hdm).resolve_right hd
  rw [X.pwMap_of_L hdL] at hmem
  obtain ⟨-, hP⟩ := X.hc'.inter_iff.1 ⟨X.TL.mem' hdL, hmem⟩
  rcases hP with hp | hp
  · exact hd (P_mem_SR X.hc ((X.pullP_L hdL).1 hp))
  · have a : X.fL (m.alp d) = m'.alp (X.fL d) := X.TL.alp d hdL
    rw [← a] at hp
    have := (X.pullP_L (X.hc.alpL d hdL)).1 hp
    exact hd ((X.hc.inter_iff.2 ⟨hdm, Or.inr this⟩).2)

include X in
theorem pw_memL_iff {d : D} (hdm : d ∈ m.dom) : d ∈ SL ↔ X.pwMap d ∈ SL' :=
  ⟨X.pw_memL, fun h1 => by_contra fun h2 => X.pw_notL hdm h2 h1⟩

include X in
theorem pw_memR_iff {d : D} (hdm : d ∈ m.dom) : d ∈ SR ↔ X.pwMap d ∈ SR' :=
  ⟨X.pw_memR, fun h1 => by_contra fun h2 => X.pw_notR hdm h2 h1⟩

include X in
theorem pw_memP_iff {d : D} (hdm : d ∈ m.dom) : d ∈ P ↔ X.pwMap d ∈ P' := by
  by_cases hL : d ∈ SL
  · rw [X.pwMap_of_L hL]; exact (X.pullP_L hL).symm
  · have hR : d ∈ SR := (X.hc.cover d hdm).resolve_left hL
    rw [X.pwMap_of_R hR]
    refine (X.pullP_R hR).symm.trans ?_
    exact Iff.rfl

include X in
theorem pw_dom_mem {d : D} (hdm : d ∈ m.dom) : X.pwMap d ∈ m'.dom := by
  rcases X.hc.cover d hdm with hL | hR
  · exact X.hc'.subL (X.pw_memL hL)
  · exact X.hc'.subR (X.pw_memR hR)

include X in
theorem pw_inj {d e : D} (hd : d ∈ m.dom) (he : e ∈ m.dom) (hde : X.pwMap d = X.pwMap e) :
    d = e := by
  have hiff : d ∈ SL ↔ e ∈ SL := by
    rw [X.pw_memL_iff hd, X.pw_memL_iff he, hde]
  by_cases hL : d ∈ SL
  · have hL' : e ∈ SL := hiff.1 hL
    rw [X.pwMap_of_L hL, X.pwMap_of_L hL'] at hde
    exact (X.TL.inj hL hL').1 hde
  · have hL' : e ∉ SL := fun h1 => hL (hiff.2 h1)
    have hR := (X.hc.cover d hd).resolve_left hL
    have hR' := (X.hc.cover e he).resolve_left hL'
    rw [X.pwMap_of_R hR, X.pwMap_of_R hR'] at hde
    exact (X.TR.inj hR hR').1 hde

include X in
theorem pw_surj {d' : D} (hd' : d' ∈ m'.dom) : ∃ d ∈ m.dom, X.pwMap d = d' := by
  rcases X.hc'.cover d' hd' with hL | hR
  · obtain ⟨d, hd, rfl⟩ := X.TL.surj hL
    exact ⟨d, X.hc.subL hd, X.pwMap_of_L hd⟩
  · obtain ⟨d, hd, rfl⟩ := X.TR.surj hR
    exact ⟨d, X.hc.subR hd, X.pwMap_of_R hd⟩

include X in
theorem pw_alp {d : D} (hdm : d ∈ m.dom) : X.pwMap (m.alp d) = m'.alp (X.pwMap d) := by
  rcases X.hc.cover d hdm with hL | hR
  · rw [X.pwMap_of_L (X.hc.alpL d hL), X.pwMap_of_L hL]; exact X.TL.alp d hL
  · rw [X.pwMap_of_R (X.hc.alpR d hR), X.pwMap_of_R hR]; exact X.TR.alp d hR

include X in
theorem pw_tree {d : D} (hdm : d ∈ m.dom) : m'.tree (X.pwMap d) = m.tree d := by
  by_cases hL : d ∈ SL
  · rw [X.pwMap_of_L hL]; exact X.TL.tree d hL
  · have hR : d ∈ SR := (X.hc.cover d hdm).resolve_left hL
    have hnL : X.pwMap d ∉ SL' := X.pw_notL hdm hL
    have hR' := X.pw_memR hR
    have k1 := tr_iff_of_notL X.hc X.htrR hR hL
    have k2 := tr_iff_of_notL X.hc' X.htrR' hR' hnL
    have k3 : trR' (X.pwMap d) = trR d := by rw [X.pwMap_of_R hR]; exact X.TR.tree d hR
    rw [Bool.eq_iff_iff, ← k2, k3, k1]


include X in
theorem pw_inj_iff {d e : D} (hd : d ∈ m.dom) (he : e ∈ m.dom) :
    X.pwMap d = X.pwMap e ↔ d = e :=
  ⟨X.pw_inj hd he, fun h1 => h1 ▸ rfl⟩

include X in
theorem pw_sig {d : D} (hdm : d ∈ m.dom) : X.pwMap (m.sig d) = m'.sig (X.pwMap d) := by
  have hfd : X.pwMap d ∈ m'.dom := X.pw_dom_mem hdm
  have hs := X.hgl d hdm
  have hs' := X.hgl' _ hfd
  have hXL : (injCutL m SL).sigInv (injCutL m SL).c2 ∈ SL := X.hML.sigInv_mem X.hML.c2_mem
  have hXR : (injCutR m P SR trR).sigInv (injCutR m P SR trR).c1 ∈ SR :=
    X.hMR.sigInv_mem X.hMR.c1_mem
  have eXL : X.pwMap ((injCutL m SL).sigInv (injCutL m SL).c2) =
      (injCutL m' SL').sigInv (injCutL m' SL').c2 := by
    rw [X.pwMap_of_L hXL, X.TL.sigInv _ X.hML.c2_mem, X.TL.c2]
  have eXR : X.pwMap ((injCutR m P SR trR).sigInv (injCutR m P SR trR).c1) =
      (injCutR m' P' SR' trR').sigInv (injCutR m' P' SR' trR').c1 := by
    rw [X.pwMap_of_R hXR, X.TR.sigInv _ X.hMR.c1_mem, X.TR.c1]
  have iL : d = (injCutL m SL).sigInv (injCutL m SL).c2 ↔
      X.pwMap d = (injCutL m' SL').sigInv (injCutL m' SL').c2 := by
    rw [← eXL]; exact (X.pw_inj_iff hdm (X.hc.subL hXL)).symm
  have iR : d = (injCutR m P SR trR).sigInv (injCutR m P SR trR).c1 ↔
      X.pwMap d = (injCutR m' P' SR' trR').sigInv (injCutR m' P' SR' trR').c1 := by
    rw [← eXR]; exact (X.pw_inj_iff hdm (X.hc.subR hXR)).symm
  have iC : (d ∈ (injCutR m P SR trR).dom ∧ (d ∈ P ∨ d ∉ (injCutL m SL).dom)) ↔
      (X.pwMap d ∈ (injCutR m' P' SR' trR').dom ∧
        (X.pwMap d ∈ P' ∨ X.pwMap d ∉ (injCutL m' SL').dom)) := by
    change (d ∈ SR ∧ (d ∈ P ∨ d ∉ SL)) ↔ (X.pwMap d ∈ SR' ∧ (X.pwMap d ∈ P' ∨ X.pwMap d ∉ SL'))
    rw [X.pw_memR_iff hdm, X.pw_memP_iff hdm, X.pw_memL_iff hdm]
  by_cases c1 : d = (injCutL m SL).sigInv (injCutL m SL).c2
  · rw [injIte_pos c1] at hs
    rw [injIte_pos (iL.1 c1)] at hs'
    rw [hs, hs']
    rw [X.pwMap_of_R X.hMR.c2_mem]
    exact X.TR.c2
  by_cases c2 : d = (injCutR m P SR trR).sigInv (injCutR m P SR trR).c1
  · rw [injIte_neg c1, injIte_pos c2] at hs
    rw [injIte_neg (fun hh => c1 (iL.2 hh)), injIte_pos (iR.1 c2)] at hs'
    rw [hs, hs']
    rw [X.pwMap_of_L X.hML.c1_mem]
    exact X.TL.c1
  by_cases c3 : d ∈ (injCutR m P SR trR).dom ∧ (d ∈ P ∨ d ∉ (injCutL m SL).dom)
  · rw [injIte_neg c1, injIte_neg c2, injIte_pos c3] at hs
    rw [injIte_neg (fun hh => c1 (iL.2 hh)), injIte_neg (fun hh => c2 (iR.2 hh)),
      injIte_pos (iC.1 c3)] at hs'
    rw [hs, hs']
    have hdR : d ∈ SR := c3.1
    rw [X.pwMap_of_R hdR, X.pwMap_of_R (X.hMR.sig_mem hdR)]
    exact X.TR.sig d hdR
  · rw [injIte_neg c1, injIte_neg c2, injIte_neg c3] at hs
    rw [injIte_neg (fun hh => c1 (iL.2 hh)), injIte_neg (fun hh => c2 (iR.2 hh)),
      injIte_neg (fun hh => c3 (iC.2 hh))] at hs'
    rw [hs, hs']
    have hdL : d ∈ SL := by
      by_contra hn
      exact c3 ⟨(X.hc.cover d hdm).resolve_left hn, Or.inr hn⟩
    rw [X.pwMap_of_L hdL, X.pwMap_of_L (X.hML.sig_mem hdL)]
    exact X.TL.sig d hdL

include X in
theorem pw_c1 : X.pwMap m.c1 = m'.c1 := by
  have h0 : m.c1 = bd m 0 := rfl
  have h0' : m'.c1 = bd m' 0 := rfl
  rw [h0, h0', X.pwMap_of_L X.hc.bd_zero_mem_SL]
  exact X.TL.c1

include X in
/-- the last dart of `ba` is carried to the last dart of `ba'` -/
theorem ba_last : m'.baSeg.length = m.baSeg.length ∧
    X.fL (bd m (m.baSeg.length - 1)) = bd m' (m'.baSeg.length - 1) := by
  have hpos := baSeg_length_pos h X.hc.path X.hc.simple X.hc.ne
  have hpos' := baSeg_length_pos h' X.hc'.path X.hc'.simple X.hc'.ne
  have e1 : (injCutL m SL).baSeg = m.baSeg := X.hc.left_baSeg m.tree
  have e2 : (injCutL m' SL').baSeg = m'.baSeg := X.hc'.left_baSeg m'.tree
  have e3 := X.TL.baSeg
  rw [e1, e2] at e3
  refine ⟨by rw [e3, List.length_map], ?_⟩
  have g1 := baSeg_getLast? h hpos
  have g2 := baSeg_getLast? h' hpos'
  have g3 : m'.baSeg.getLast? = some (X.fL (bd m (m.baSeg.length - 1))) := by
    rw [e3, List.getLast?_map, g1]; rfl
  exact Option.some.inj (g3.symm.trans g2)

include X in
theorem pw_c2 : X.pwMap m.c2 = m'.c2 := by
  obtain ⟨hlen, hlast⟩ := X.ba_last
  have hpos := baSeg_length_pos h X.hc.path X.hc.simple X.hc.ne
  have hpos' := baSeg_length_pos h' X.hc'.path X.hc'.simple X.hc'.ne
  have hb : bd m (m.baSeg.length - 1) ∈ SL := (X.hc.memL _).2
    ⟨bd_mem_dom h _, Or.inl (List.mem_append.2 (Or.inl (bd_mem_baSeg h (by omega))))⟩
  have hxd : m.alp (bd m (m.baSeg.length - 1)) ∈ m.dom := h.alp_mem (bd_mem_dom h _)
  rw [c2_eq_sig_alp_bd h hpos, c2_eq_sig_alp_bd h' hpos', X.pw_sig hxd, X.pw_alp (bd_mem_dom h _),
    X.pwMap_of_L hb, hlast]

include X in
/-- **The piecewise map is an isomorphism of the unmarked data.** -/
theorem isUnmarkedIso : MData.IsUnmarkedIso X.pwMap m m' :=
  ⟨⟨fun _ hd => X.pw_dom_mem hd, fun _ hd _ he hde => X.pw_inj hd he hde,
    fun _ hd' => X.pw_surj hd'⟩,
    fun _ hd => ⟨X.pw_alp hd, X.pw_sig hd, X.pw_tree hd⟩, X.pw_c1, X.pw_c2⟩

end CutIsoData

end Gen

end DirectedUST.Internal
