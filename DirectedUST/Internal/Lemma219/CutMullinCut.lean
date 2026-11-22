module

public import DirectedUST.Internal.Lemma219.Sep
public import DirectedUST.Infrastructure.Mullin.Geodesic.EulerAdd

/-!
# The generic geodesic cut (packet LG14, part 1)

For a Mullin datum `m` and a directed geodesic `P` (`IsPath12`, `PSimple`), `IsCut h P SL SR` says that
`SL`, `SR` are the dart lists of the left and right sets (`leftDartSet`, `rightDartSet`).  The fields
of the sector package `CutSplit0` (all of `CutSplit` of `EulerAdd` except the single-orbit fields
of the faces) are proved here: cover, `α̂`-closure, the `2 s` common darts, SEP-LR, the `s + 1`
vertices of `P`, and the face dichotomy `fdich` (via `freach_P_all`, `ba_right_not_R`).
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

section Generic

variable {D : Type} [DecidableEq D] {m : MData D}

/-- the generic tools on keys, faces and dual reachability -/
theorem ck_orbKey_iff_vt (h : m.IsMullin) {x y : D} (hx : x ∈ m.dom) (hy : y ∈ m.dom) :
    m.orbKey m.sig x = m.orbKey m.sig y ↔ vt h x = vt h y := by
  rw [orbKey_eq_iff h.nodup h.permOn_sig hx hy, vt_eq_iff h hx hy]

theorem ck_phi_iff_fc (h : m.IsMullin) {x y : D} (hx : x ∈ m.dom) (hy : y ∈ m.dom) :
    OrbReach m.phi x y ↔ fc h x = fc h y := (fc_eq_iff h hx hy).symm

theorem ck_phi_mem (h : m.IsMullin) {x y : D} (hx : x ∈ m.dom) (hxy : OrbReach m.phi x y) :
    y ∈ m.dom := by
  obtain ⟨k, rfl⟩ := hxy
  exact h.permOn_phi.iterate_mem hx k

theorem ck_freach_inv (h : m.IsMullin) {C : List D} {a f : Fc h} (hf : FReach h C {a} f)
    (hne : f ≠ a) : ∃ x ∈ m.dom, x ∉ C ∧ m.alp x ∉ C ∧ fc h (m.alp x) = f := by
  cases hf with
  | seed hf => exact absurd (Set.mem_singleton_iff.1 hf) hne
  | step x _ hx _ hxC haxC => exact ⟨x, hx, hxC, haxC, rfl⟩

/-- the generic data of a geodesic cut: `SL`, `SR` are the dart lists of the left and right sets
of the directed geodesic `P` of the Mullin datum `m` -/
structure IsCut (h : m.IsMullin) (P SL SR : List D) : Prop where
  path : IsPath12 m P
  ne : P ≠ []
  simple : PSimple h P
  ndL : SL.Nodup
  ndR : SR.Nodup
  memL : ∀ z, z ∈ SL ↔ z ∈ m.dom ∧ leftDartSet h P z
  memR : ∀ z, z ∈ SR ↔ z ∈ m.dom ∧ rightDartSet h P z

namespace IsCut

variable {h : m.IsMullin} {P SL SR : List D} (hc : IsCut h P SL SR)
include hc

theorem subL : SL ⊆ m.dom := fun _ hz => ((hc.memL _).1 hz).1
theorem subR : SR ⊆ m.dom := fun _ hz => ((hc.memR _).1 hz).1

theorem cover : ∀ d ∈ m.dom, d ∈ SL ∨ d ∈ SR := by
  intro d hd
  by_cases hl : leftDartSet h P d
  · exact Or.inl ((hc.memL _).2 ⟨hd, hl⟩)
  · right
    refine (hc.memR _).2 ⟨hd, ?_⟩
    unfold leftDartSet at hl
    push Not at hl
    obtain ⟨h1, h2, h3⟩ := hl
    exact Or.inr (Or.inr ⟨fun e => e.elim h1 h2, h3⟩)

theorem inter_iff {z : D} : (z ∈ SL ∧ z ∈ SR) ↔ z ∈ m.dom ∧ (z ∈ P ∨ m.alp z ∈ P) := by
  constructor
  · rintro ⟨hl, hr⟩
    obtain ⟨hd, hl⟩ := (hc.memL _).1 hl
    obtain ⟨-, hr⟩ := (hc.memR _).1 hr
    refine ⟨hd, ?_⟩
    rcases hr with h1 | h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · exfalso
      rcases hl with h3 | h3 | h3
      · exact h1 (Or.inl h3)
      · exact h1 (Or.inr h3)
      · exact h3 h2
  · rintro ⟨hd, hz⟩
    refine ⟨(hc.memL _).2 ⟨hd, ?_⟩, (hc.memR _).2 ⟨hd, ?_⟩⟩
    · rcases hz with hz | hz
      · exact Or.inl (List.mem_append.2 (Or.inr hz))
      · exact Or.inr (Or.inl (List.mem_append.2 (Or.inr hz)))
    · exact hz.elim Or.inl (fun e => Or.inr (Or.inl e))

theorem alpL : ∀ x ∈ SL, m.alp x ∈ SL := by
  intro x hx
  obtain ⟨hd, hl⟩ := (hc.memL _).1 hx
  refine (hc.memL _).2 ⟨h.alp_mem hd, ?_⟩
  unfold leftDartSet at hl ⊢
  rw [h.alp_alp hd]
  by_cases hI : x ∈ m.baSeg ++ P ∨ m.alp x ∈ m.baSeg ++ P
  · exact hI.elim (fun e => Or.inr (Or.inl e)) (fun e => Or.inl e)
  · push Not at hI
    right; right
    rcases hl with h1 | h1 | h1
    · exact absurd h1 hI.1
    · exact absurd h1 hI.2
    · rw [rf_cross h hd hI.1 hI.2]; exact h1

theorem alpR : ∀ x ∈ SR, m.alp x ∈ SR := by
  intro x hx
  obtain ⟨hd, hr⟩ := (hc.memR _).1 hx
  refine (hc.memR _).2 ⟨h.alp_mem hd, ?_⟩
  unfold rightDartSet at hr ⊢
  rw [h.alp_alp hd]
  rcases hr with h1 | h1 | ⟨h1, h2⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h1
  · right; right
    push Not at h1
    refine ⟨fun e => ?_, ?_⟩
    · rcases e with e | e
      · exact h1.2 e
      · exact h1.1 e
    · rwa [rf_cross h hd h1.1 h1.2]

theorem P_sub_dom : P ⊆ m.dom := fun _ hx => mem_dom_of_mem_orient (hc.path.1.1 _ hx)

theorem P_nodup : P.Nodup := by
  have := hc.simple
  unfold PSimple at this
  exact List.Nodup.of_map _ (List.nodup_append.1 this).1

theorem alp_P_not_mem {p : D} (hp : p ∈ P) : m.alp p ∉ P := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  intro hq
  obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hq
  rw [← qd_eq_getElem m hi] at hjq
  rw [← qd_eq_getElem m hj] at hjq
  exact alp_qd_ne_qd h hc.path hc.ne hc.simple hi hj hjq.symm

theorem inter_length : (SL.filter fun d => decide (d ∈ SR)).length = 2 * P.length := by
  classical
  have hnd : (P ++ P.map m.alp).Nodup := by
    rw [List.nodup_append]
    refine ⟨hc.P_nodup, ?_, ?_⟩
    · refine List.Nodup.map_on ?_ hc.P_nodup
      intro x hx y hy hxy
      have := congrArg m.alp hxy
      rwa [h.alp_alp (hc.P_sub_dom hx), h.alp_alp (hc.P_sub_dom hy)] at this
    · intro x hx y hy hxy
      subst hxy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      exact hc.alp_P_not_mem hp hx
  have hperm : (SL.filter fun d => decide (d ∈ SR)).Perm (P ++ P.map m.alp) := by
    rw [List.perm_ext_iff_of_nodup (hc.ndL.filter _) hnd]
    intro z
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_append, List.mem_map]
    constructor
    · rintro hz
      obtain ⟨hd, hz'⟩ := (hc.inter_iff).1 hz
      rcases hz' with hz' | hz'
      · exact Or.inl hz'
      · exact Or.inr ⟨m.alp z, hz', h.alp_alp hd⟩
    · rintro (hz | ⟨p, hp, rfl⟩)
      · exact hc.inter_iff.2 ⟨hc.P_sub_dom hz, Or.inl hz⟩
      · exact hc.inter_iff.2 ⟨h.alp_mem (hc.P_sub_dom hp), Or.inr (by rw [h.alp_alp (hc.P_sub_dom hp)]; exact hp)⟩
  rw [hperm.length_eq, List.length_append, List.length_map]
  omega

/-- the dart of `P ∪ α̂ P` at the `i`-th vertex of `P` -/
def cutRep (m : MData D) (P : List D) (i : ℕ) : D :=
  if i < P.length then qd m P i else m.alp (qd m P (P.length - 1))

theorem cutRep_vt {i : ℕ} (hi : i ≤ P.length) : vt h (cutRep m P i) = pv h P i := by
  unfold cutRep
  split_ifs with hlt
  · exact (pv_lt h hlt).symm
  · have : i = P.length := by omega
    subst this
    exact (pv_n h hc.ne).symm

theorem cutRep_mem {i : ℕ} (hi : i ≤ P.length) : cutRep m P i ∈ m.dom ∧ (cutRep m P i ∈ SL ∧ cutRep m P i ∈ SR) := by
  unfold cutRep
  split_ifs with hlt
  · exact ⟨qd_dom hc.path hlt, hc.inter_iff.2 ⟨qd_dom hc.path hlt, Or.inl (qd_mem m hlt)⟩⟩
  · have hpos : 0 < P.length := List.length_pos_iff.2 hc.ne
    have h1 := alp_qd_dom h hc.path (i := P.length - 1) (by omega)
    refine ⟨h1, hc.inter_iff.2 ⟨h1, Or.inr ?_⟩⟩
    rw [h.alp_alp (qd_dom hc.path (by omega))]
    exact qd_mem m (by omega)

theorem vsplit : ∀ x ∈ SL, ∀ y ∈ SR, OrbReach m.sig x y → x ∉ SR → y ∉ SL →
    ∃ z, z ∈ SL ∧ z ∈ SR ∧ OrbReach m.sig x z := by
  intro x hx y hy hxy hxR hyL
  obtain ⟨hxd, hxl⟩ := (hc.memL _).1 hx
  obtain ⟨hyd, -⟩ := (hc.memR _).1 hy
  have hyl : ¬ leftDartSet h P y := fun hl => hyL ((hc.memL _).2 ⟨hyd, hl⟩)
  have hv : vt h x = vt h y := (vt_eq_iff h hxd hyd).2 hxy
  obtain ⟨i, hi, hiv⟩ := sep_lr_gen h hc.path hc.ne hc.simple hxd hyd hxl hyl hv
  obtain ⟨hzd, hzL, hzR⟩ := hc.cutRep_mem hi
  refine ⟨cutRep m P i, hzL, hzR, (vt_eq_iff h hxd hzd).1 ?_⟩
  rw [hc.cutRep_vt hi, hiv]

theorem vcount : ((SL.filter fun d => decide (d ∈ SR)).map (m.orbKey m.sig)).toFinset.card =
    P.length + 1 := by
  classical
  have himg : ((SL.filter fun d => decide (d ∈ SR)).map (m.orbKey m.sig)).toFinset =
      (Finset.range (P.length + 1)).image (fun i => m.orbKey m.sig (cutRep m P i)) := by
    ext n
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨z, ⟨hzL, hzR⟩, rfl⟩
      obtain ⟨hzd, hz⟩ := hc.inter_iff.1 ⟨hzL, hzR⟩
      rcases hz with hz | hz
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
        rw [← qd_eq_getElem m hi]
        refine ⟨i, by omega, ?_⟩
        rw [ck_orbKey_iff_vt h (hc.cutRep_mem (by omega)).1 (qd_dom hc.path hi), hc.cutRep_vt (by omega),
          pv_lt h hi]
      · obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem hz
        rw [← qd_eq_getElem m hi] at hiq
        refine ⟨i + 1, by omega, ?_⟩
        rw [ck_orbKey_iff_vt h (hc.cutRep_mem (by omega)).1 hzd, hc.cutRep_vt (by omega),
          pv_succ h hc.path hi, hiq, h.alp_alp hzd]
    · rintro ⟨i, hi, rfl⟩
      have := hc.cutRep_mem (i := i) (by omega)
      exact ⟨cutRep m P i, this.2, rfl⟩
  rw [himg, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have := (ck_orbKey_iff_vt h (hc.cutRep_mem (by omega)).1 (hc.cutRep_mem (by omega)).1).1 hij
  rw [hc.cutRep_vt (by omega), hc.cutRep_vt (by omega)] at this
  exact pv_inj h hc.ne hc.simple (by omega) (by omega) this

theorem fdich : ∀ d ∈ m.dom, ¬ OrbReach m.phi m.c1 d →
    ((∀ y, OrbReach m.phi d y → y ∈ SL) ↔ ¬ ∀ y, OrbReach m.phi d y → y ∈ SR) := by
  intro d hd hext
  have hfne : fc h d ≠ fc h m.c1 := fun e => hext ((ck_phi_iff_fc h h.c1_mem hd).2 e.symm)
  have hmem : ∀ y, OrbReach m.phi d y → y ∈ m.dom ∧ fc h y = fc h d := fun y hy =>
    ⟨ck_phi_mem h hd hy, ((ck_phi_iff_fc h hd (ck_phi_mem h hd hy)).1 hy).symm⟩
  by_cases hR : fc h d ∈ RFaces h (m.baSeg ++ P)
  · have h1 : ¬ ∀ y, OrbReach m.phi d y → y ∈ SL := by
      intro hall
      obtain ⟨x, hx, hxC, haxC, hfx⟩ := ck_freach_inv h hR hfne
      have hy : m.alp x ∈ SL := hall _ ((ck_phi_iff_fc h hd (h.alp_mem hx)).2 hfx.symm)
      obtain ⟨-, hl⟩ := (hc.memL _).1 hy
      rcases hl with h2 | h2 | h2
      · exact haxC h2
      · rw [h.alp_alp hx] at h2; exact hxC h2
      · apply h2; rw [hfx]; exact hR
    have h2 : ∀ y, OrbReach m.phi d y → y ∈ SR := by
      intro y hy
      obtain ⟨hyd, hfy⟩ := hmem y hy
      refine (hc.memR _).2 ⟨hyd, ?_⟩
      by_cases hP1 : y ∈ P
      · exact Or.inl hP1
      by_cases hP2 : m.alp y ∈ P
      · exact Or.inr (Or.inl hP2)
      right; right
      refine ⟨fun e => ?_, by rw [hfy]; exact hR⟩
      rcases e with e | e
      · rcases List.mem_append.1 e with e | e
        · exact hfne (hfy.symm.trans (fc_ba h e))
        · exact hP1 e
      · rcases List.mem_append.1 e with e | e
        · obtain ⟨j, hj, hbd⟩ := (mem_baSeg_iff h).1 e
          have hbd : m.alp y = bd m j := hbd.symm
          have hbP : bd m j ∉ P := by rw [← hbd]; exact hP2
          have := ba_right_not_R h hc.path hc.ne hc.simple j hj hbP
          rw [← hbd, h.alp_alp hyd, hfy] at this
          exact this hR
        · exact hP2 e
    exact ⟨fun hall => absurd hall h1, fun hall => absurd h2 hall⟩
  · have h1 : ∀ y, OrbReach m.phi d y → y ∈ SL := by
      intro y hy
      obtain ⟨hyd, hfy⟩ := hmem y hy
      exact (hc.memL _).2 ⟨hyd, Or.inr (Or.inr (by rw [hfy]; exact hR))⟩
    have h2 : ¬ ∀ y, OrbReach m.phi d y → y ∈ SR := by
      intro hall
      have hfP := freach_P_all h hc.path hc.simple (fc h d)
      obtain ⟨x, hx, hxC, haxC, hfx⟩ := ck_freach_inv h hfP hfne
      have hy : m.alp x ∈ SR := hall _ ((ck_phi_iff_fc h hd (h.alp_mem hx)).2 hfx.symm)
      obtain ⟨-, hr⟩ := (hc.memR _).1 hy
      rcases hr with h2 | h2 | ⟨-, h2⟩
      · exact haxC h2
      · rw [h.alp_alp hx] at h2; exact hxC h2
      · apply hR; rw [← hfx]; exact h2
    exact ⟨fun _ => h2, fun _ => h1⟩

end IsCut
end Generic
end DirectedUST.Internal
