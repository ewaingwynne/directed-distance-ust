module

public import DirectedUST.Internal.Lemma219.CutMullinWeak

/-!
# The cut package `CutSplit` of a generic geodesic cut (packet LG14, part 3)

`IsCut.cutSplit`: for a geodesic cut whose two pieces are connected rotation systems, the package
`CutSplit` of `EulerAdd` holds, including its two single-orbit fields `remL`, `remR`.  Those are
derived from the Euler bound `χ ≤ 2` (DLQG1) of the two connected pieces, the additivity of the
vertex, edge and face counts, and the lower bound `orbCount_phi_restrict_ge` for the faces of a
restriction.  `IsCut.cutSplit0` is the part that does not use connectedness.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

variable {D : Type} [DecidableEq D] {m : MData D}

namespace IsCut

variable {h : m.IsMullin} {P SL SR : List D} (hc : IsCut h P SL SR)
include hc

theorem c1_mem_SL : m.c1 ∈ SL := by
  have hpos := baSeg_length_pos h hc.path hc.simple hc.ne
  refine (hc.memL _).2 ⟨h.c1_mem, Or.inl (List.mem_append.2 (Or.inl ?_))⟩
  exact bd_mem_baSeg h hpos

theorem cutSplit0 : CutSplit0 m SL SR P.length m.c1 where
  subL := hc.subL
  subR := hc.subR
  ndL := hc.ndL
  ndR := hc.ndR
  alpL := hc.alpL
  alpR := hc.alpR
  cover := hc.cover
  s_pos := List.length_pos_iff.2 hc.ne
  inter_ne := by
    intro z hzL hzR hfix
    obtain ⟨hd, hz⟩ := hc.inter_iff.1 ⟨hzL, hzR⟩
    have hzP : z ∈ P := by
      rcases hz with hz | hz
      · exact hz
      · rwa [hfix] at hz
    exact hc.alp_P_not_mem hzP (by rwa [hfix])
  inter_len := hc.inter_length
  vsplit := hc.vsplit
  vcount := hc.vcount
  e0_mem := h.c1_mem
  fdich := hc.fdich

/-- a dart of the right set that is remaining: the first dart of `P` -/
theorem remR0 : qd m P 0 ∈ SR ∧ FaceRem m m.c1 SR (qd m P 0) := by
  have hn : 0 < P.length := List.length_pos_iff.2 hc.ne
  have hq0 : qd m P 0 ∈ P := qd_mem m hn
  have hq0d : qd m P 0 ∈ m.dom := qd_dom hc.path hn
  have hq0R : qd m P 0 ∈ SR := (hc.memR _).2 ⟨hq0d, Or.inl hq0⟩
  refine ⟨hq0R, ?_⟩
  by_cases hext : fc h (qd m P 0) = fc h m.c1
  · exact Or.inl ((ck_phi_iff_fc h h.c1_mem hq0d).2 hext.symm)
  · right
    have hf : fc h (qd m P 0) ∉ RFaces h (m.baSeg ++ P) := by
      refine left_of_P_not_R h hc.path hc.simple hq0 ⟨fun hb => hext ?_, fun hb => ?_⟩
      · exact fc_ba h hb
      · obtain ⟨t, ht, e⟩ := (mem_baSeg_iff h).1 hb
        exact (alp_qd_ne_bd h hc.path hn ht e.symm).elim
    have hfP := freach_P_all h hc.path hc.simple (fc h (qd m P 0))
    have hne' : fc h (qd m P 0) ≠ fc h m.c1 := hext
    obtain ⟨x, hx, hxC, haxC, hfx⟩ := ck_freach_inv h hfP hne'
    refine ⟨m.alp x, ?_, ?_⟩
    · exact (ck_phi_iff_fc h hq0d (h.alp_mem hx)).2 hfx.symm
    · intro hy
      obtain ⟨-, hr⟩ := (hc.memR _).1 hy
      rcases hr with h2 | h2 | ⟨-, h2⟩
      · exact haxC h2
      · rw [h.alp_alp hx] at h2; exact hxC h2
      · apply hf; rw [← hfx]; exact h2

open Classical in
/-- **The cut package** `CutSplit`, with its two single-orbit fields, for any geodesic cut whose two
pieces are connected rotation systems: the single-orbit fields follow from the Euler bound
`χ ≤ 2` (DLQG1) of the connected pieces and the additivity of the counts. -/
theorem cutSplit (trL trR : D → Bool) (c1L c2L c1R c2R : D) (vL vR : ℕ)
    (hcL : RConn (restrict m SL trL c1L c2L vL)) (hcR : RConn (restrict m SR trR c1R c2R vR)) :
    CutSplit m SL SR P.length m.c1 := by
  have hc0 := hc.cutSplit0
  have hrL : FaceRem m m.c1 SL m.c1 := Or.inl (orbReach_refl _ _)
  obtain ⟨hrRS, hrR⟩ := hc.remR0
  have geL := orbCount_phi_restrict_ge (e0 := m.c1) h hc.subL hc.alpL trL c1L c2L vL hc.ndL
    hc.c1_mem_SL hrL
  have geR := orbCount_phi_restrict_ge (e0 := m.c1) h hc.subR hc.alpR trR c1R c2R vR hc.ndR hrRS hrR
  have hV := hc0.vertex_add h trL trR c1L c2L c1R c2R vL vR
  have hE := hc0.nfc_add h.nodup
  have hF := hc0.orbCount_phi h
  have hsL := rotSys_restrict h hc.subL hc.ndL hc.alpL trL c1L c2L vL
  have hsR := rotSys_restrict h hc.subR hc.ndR hc.alpR trR c1R c2R vR
  have hbL := orbCount_sig_add_phi_le hsL hcL
  have hbR := orbCount_sig_add_phi_le hsR hcR
  have hevL : 2 ∣ (SL.filter fun d => m.alp d ≠ d).length := hsL.two_dvd_nfcOf
  have hevR : 2 ∣ (SR.filter fun d => m.alp d ≠ d).length := hsR.two_dvd_nfcOf
  have hχ := h.2.2.1
  unfold nfcOf at hbL hbR
  change _ + _ ≤ (SL.filter fun d => m.alp d ≠ d).length / 2 + 2 at hbL
  change _ + _ ≤ (SR.filter fun d => m.alp d ≠ d).length / 2 + 2 at hbR
  have hnexL : ¬ ∃ d ∈ SL, FaceRem m m.c1 SL d ∧
      ¬ OrbReach (restrict m SL trL c1L c2L vL).phi m.c1 d := by
    intro hex
    simp only [hex, ite_true] at geL
    split_ifs at geR; all_goals omega
  have hnexR : ¬ ∃ d ∈ SR, FaceRem m m.c1 SR d ∧
      ¬ OrbReach (restrict m SR trR c1R c2R vR).phi (qd m P 0) d := by
    intro hex
    simp only [hex, ite_true] at geR
    split_ifs at geL; all_goals omega
  refine ⟨hc.subL, hc.subR, hc.ndL, hc.ndR, hc.alpL, hc.alpR, hc.cover, hc0.s_pos, hc0.inter_ne,
    hc0.inter_len, hc0.vsplit, hc0.vcount, hc0.e0_mem, hc0.fdich, ⟨m.c1, hc.c1_mem_SL, hrL, ?_⟩,
    ⟨qd m P 0, hrRS, hrR, ?_⟩⟩
  · intro d hd hdr
    by_contra hno
    exact hnexL ⟨d, hd, hdr, hno⟩
  · intro d hd hdr
    by_contra hno
    exact hnexR ⟨d, hd, hdr, hno⟩

end IsCut

end DirectedUST.Internal
