module

public import DirectedUST.Internal.Lemma219.PhiSurjCut
public import DirectedUST.Infrastructure.Mullin.Geodesic.GlueGeoSeg

/-!
# Directed paths of the glue lie in blocks (packet LG18b, part 1)

Transfer lemmas: a directed chain of the glue inside the left block `SL` (resp. inside the right
block `SR` off the edges of `Pg`) is a directed path of `mL` (resp. `mR`) after applying the partial
inverses `unl`, `unemb`.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens DirectedUST.Mullin.GM

section Transfer

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem sameVtx_restrict {m : MData D} (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom) {z y : D}
    (hz : z ∈ S) (hy : y ∈ S) (tr : D → Bool) (c1 c2 : D) (v : ℕ) :
    SameVtx (restrict m S tr c1 c2 v) z y ↔ SameVtx m z y := by
  unfold SameVtx
  rw [restrict_sig, orbit_sigOn m hm hS hz tr c1 c2 v]
  exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩

theorem dirPath_restrict_iff {m : MData D} (hm : m.IsMullin) {S : List D} (hS : S ⊆ m.dom)
    (hα : ∀ x ∈ S, m.alp x ∈ S) (tr : D → Bool) (c1 c2 : D) (v : ℕ) {R : List D}
    (hR : ∀ x ∈ R, x ∈ S) :
    DirPath (restrict m S tr c1 c2 v) R ↔
      (∀ x ∈ R, x ∈ (restrict m S tr c1 c2 v).orient) ∧
        List.IsChain (fun a b => SameVtx m (m.alp a) b) R := by
  rw [dirPath_iff]
  refine and_congr_right fun _ => ?_
  rw [List.isChain_iff_getElem, List.isChain_iff_getElem]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have h1 := hR _ (List.getElem_mem (by omega : i < R.length))
  have h2 := hR _ (List.getElem_mem hi)
  rw [restrict_alp]
  exact sameVtx_restrict hm hS (hα _ h1) h2 tr c1 c2 v

theorem glue_left_dirPath (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) {R : List (D ⊕ D')}
    (hRS : ∀ x ∈ R, x ∈ glueSL mL mR) (hRo : ∀ x ∈ R, x ∈ (glue mL mR).orient)
    (hch : List.IsChain (fun a b => SameVtx (glue mL mR) ((glue mL mR).alp a) b) R) :
    DirPath mL (R.map (unl mL mR)) := by
  have T := glue_left_transport G hg
  have hc := glue_isCut G hg
  have hO := hc.orient_left (glue_left_isMullin G hg)
  have hD : DirPath (glueCutL mL mR) R := by
    refine (dirPath_restrict_iff hg (glueSL_sub G) (glueSL_alp G) _ _ _ _ hRS).2 ⟨fun x hx => ?_, hch⟩
    exact (hO x (hRS x hx)).2 (hRo x hx)
  exact (T.dirPath_map_iff (fun x hx => hRS x hx)).2 hD

theorem glue_right_dirPath (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin)
    {trR : D ⊕ D' → Bool}
    (htr : ∀ d ∈ glueSR mL mR, trR d = true ↔
      ((glue mL mR).tree d = true ∨ d ∈ glueP mL mR ∨ (glue mL mR).alp d ∈ glueP mL mR))
    {R : List (D ⊕ D')}
    (hRS : ∀ x ∈ R, x ∈ glueSR mL mR)
    (hRP : ∀ x ∈ R, x ∉ glueP mL mR ∧ (glue mL mR).alp x ∉ glueP mL mR)
    (hRo : ∀ x ∈ R, x ∈ (glue mL mR).orient)
    (hch : List.IsChain (fun a b => SameVtx (glue mL mR) ((glue mL mR).alp a) b) R) :
    DirPath mR (R.map (unemb mL mR)) := by
  have T := glue_right_transport G hg htr
  have hc := glue_isCut G hg
  have hO := hc.orient_right trR htr (glue_right_isMullin G hg htr)
  have hD : DirPath (glueCutR mL mR trR) R := by
    refine (dirPath_restrict_iff hg (glueSR_sub G) (glueSR_alp G) _ _ _ _ hRS).2 ⟨fun x hx => ?_, hch⟩
    rw [hO x (hRS x hx)]
    simp only [(hRP x hx).1, (hRP x hx).2, or_self, ite_false]
    exact hRo x hx
  exact (T.dirPath_map_iff (fun x hx => hRS x hx)).2 hD

theorem glue_left_sameVtx (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) {z y : D ⊕ D'}
    (hz : z ∈ glueSL mL mR) (hy : y ∈ glueSL mL mR) (h : SameVtx (glue mL mR) z y) :
    SameVtx mL (unl mL mR z) (unl mL mR y) := by
  have T := glue_left_transport G hg
  exact (T.sameVtx_map hz hy).2 ((sameVtx_restrict hg (glueSL_sub G) hz hy _ _ _ _).2 h)

theorem glue_right_sameVtx (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin)
    {trR : D ⊕ D' → Bool}
    (htr : ∀ d ∈ glueSR mL mR, trR d = true ↔
      ((glue mL mR).tree d = true ∨ d ∈ glueP mL mR ∨ (glue mL mR).alp d ∈ glueP mL mR))
    {z y : D ⊕ D'} (hz : z ∈ glueSR mL mR) (hy : y ∈ glueSR mL mR) (h : SameVtx (glue mL mR) z y) :
    SameVtx mR (unemb mL mR z) (unemb mL mR y) := by
  have T := glue_right_transport G hg htr
  exact (T.sameVtx_map hz hy).2 ((sameVtx_restrict hg (glueSR_sub G) hz hy _ _ _ _).2 h)

end Transfer

section Blocks

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {mL : MData D} {mR : MData D'}

/-- the vertex of `z` is the `j`-th vertex of `Pg` for some `j ≤ s` -/
def OnP (hg : (glue mL mR).IsMullin) (z : D ⊕ D') : Prop :=
  ∃ j, j ≤ (glueP mL mR).length ∧ vt hg z = pv hg (glueP mL mR) j

theorem onP_of_inter (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) {z : D ⊕ D'}
    (hL : z ∈ glueSL mL mR) (hR : z ∈ glueSR mL mR) : OnP hg z := by
  have hc := glue_isCut G hg
  have hP := glue_isPath12 G hg
  obtain ⟨hzd, hz⟩ := hc.inter_iff.1 ⟨hL, hR⟩
  rcases hz with hz | hz
  · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hz
    refine ⟨a, ha.le, ?_⟩
    rw [pv_lt hg ha, qd_eq_getElem]
  · obtain ⟨a, ha, he⟩ := List.getElem_of_mem hz
    have hz' : z = (glue mL mR).alp (glueP mL mR)[a] := by
      rw [he, hg.alp_alp hzd]
    refine ⟨a + 1, by omega, ?_⟩
    rw [pv_succ hg hP ha, qd_eq_getElem, hz']

theorem onP_sameVtx (hg : (glue mL mR).IsMullin) {z y : D ⊕ D'} (hz : z ∈ (glue mL mR).dom)
    (hy : y ∈ (glue mL mR).dom) (h : SameVtx (glue mL mR) z y) (hp : OnP hg z) : OnP hg y := by
  obtain ⟨j, hj, e⟩ := hp
  exact ⟨j, hj, ((sameVtx_iff_vt hg hz hy).1 h).symm.trans e⟩

theorem not_onP_sameVtx (hg : (glue mL mR).IsMullin) {z y : D ⊕ D'} (hz : z ∈ (glue mL mR).dom)
    (hy : y ∈ (glue mL mR).dom) (h : SameVtx (glue mL mR) z y) (hp : ¬ OnP hg z) : ¬ OnP hg y :=
  fun hy' => hp (onP_sameVtx hg hy hz (sameVtx_symm' hg hz hy h) hy')

/-- from a dart of the left block off `Pg`, at a vertex off `Pg`, the next dart stays in the left
block off `Pg` -/
theorem block_step_L (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) {a b : D ⊕ D'}
    (ha : a ∈ glueSL mL mR) (haR : a ∉ glueSR mL mR) (hb : b ∈ (glue mL mR).dom)
    (hab : SameVtx (glue mL mR) ((glue mL mR).alp a) b) (hn : ¬ OnP hg ((glue mL mR).alp a)) :
    b ∈ glueSL mL mR ∧ b ∉ glueSR mL mR := by
  have hc := glue_isCut G hg
  have had : (glue mL mR).alp a ∈ glueSL mL mR := hc.alpL a ha
  have hadR : (glue mL mR).alp a ∉ glueSR mL mR := fun h' => by
    have := hc.alpR _ h'
    rw [hg.alp_alp (hc.subL ha)] at this
    exact haR this
  have hbd : (glue mL mR).alp a ∈ (glue mL mR).dom := hc.subL had
  have hv : vt hg ((glue mL mR).alp a) = vt hg b := (sameVtx_iff_vt hg hbd hb).1 hab
  rcases hc.cover b hb with hbL | hbR
  · refine ⟨hbL, fun hbR => ?_⟩
    exact hn (onP_sameVtx hg hb hbd (sameVtx_symm' hg hbd hb hab) (onP_of_inter G hg hbL hbR))
  · exfalso
    by_cases hbL : b ∈ glueSL mL mR
    · exact hn (onP_sameVtx hg hb hbd (sameVtx_symm' hg hbd hb hab) (onP_of_inter G hg hbL hbR))
    · obtain ⟨-, hxL⟩ := (hc.memL _).1 had
      have hyL : ¬ leftDartSet hg (glueP mL mR) b := fun h' => hbL ((hc.memL _).2 ⟨hb, h'⟩)
      obtain ⟨i, hi, e⟩ := sep_lr_gen hg hc.path hc.ne hc.simple hbd hb hxL hyL hv
      exact hn ⟨i, hi, e.symm⟩

theorem block_step_R (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) {a b : D ⊕ D'}
    (ha : a ∈ glueSR mL mR) (haL : a ∉ glueSL mL mR) (hb : b ∈ (glue mL mR).dom)
    (hab : SameVtx (glue mL mR) ((glue mL mR).alp a) b) (hn : ¬ OnP hg ((glue mL mR).alp a)) :
    b ∈ glueSR mL mR ∧ b ∉ glueSL mL mR := by
  have hc := glue_isCut G hg
  have had : (glue mL mR).alp a ∈ glueSR mL mR := hc.alpR a ha
  have hadL : (glue mL mR).alp a ∉ glueSL mL mR := fun h' => by
    have := hc.alpL _ h'
    rw [hg.alp_alp (hc.subR ha)] at this
    exact haL this
  have hbd : (glue mL mR).alp a ∈ (glue mL mR).dom := hc.subR had
  have hv : vt hg ((glue mL mR).alp a) = vt hg b := (sameVtx_iff_vt hg hbd hb).1 hab
  rcases hc.cover b hb with hbL | hbR
  · exfalso
    by_cases hbR : b ∈ glueSR mL mR
    · exact hn (onP_sameVtx hg hb hbd (sameVtx_symm' hg hbd hb hab) (onP_of_inter G hg hbL hbR))
    · have hyL : ¬ leftDartSet hg (glueP mL mR) ((glue mL mR).alp a) :=
        fun h' => hadL ((hc.memL _).2 ⟨hbd, h'⟩)
      obtain ⟨-, hxL⟩ := (hc.memL _).1 hbL
      obtain ⟨i, hi, e⟩ := sep_lr_gen hg hc.path hc.ne hc.simple hb hbd hxL hyL hv.symm
      exact hn ⟨i, hi, hv.trans e.symm⟩
  · refine ⟨hbR, fun hbL => ?_⟩
    exact hn (onP_sameVtx hg hb hbd (sameVtx_symm' hg hbd hb hab) (onP_of_inter G hg hbL hbR))

end Blocks


section ListLemmas

theorem chain_block {α : Type} {R : α → α → Prop} {N B : α → Prop}
    (step : ∀ a b, R a b → B a → ¬ N a → B b) :
    ∀ (Q : List α), List.IsChain R Q → (∀ a ∈ Q.head?, B a) → (∀ a ∈ Q.dropLast, ¬ N a) →
      ∀ a ∈ Q, B a
  | [], _, _, _ => by simp
  | [a], _, hh, _ => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact hh x (by simp)
  | a :: b :: Q, hch, hh, hN => by
    rw [List.isChain_cons_cons] at hch
    have ha : B a := hh a (by simp)
    have hna : ¬ N a := hN a (by simp [List.dropLast_cons_of_ne_nil])
    have hb : B b := step a b hch.1 ha hna
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    · exact chain_block step (b :: Q) hch.2 (fun y hy => by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy; exact hb) (fun y hy => hN y (by
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b Q)]
        exact List.mem_cons_of_mem _ hy)) x hx

theorem first_return {α : Type} {N : α → Prop} :
    ∀ (Q : List α), Q ≠ [] → (∀ a ∈ Q.getLast?, N a) →
      ∃ Q1 Q2, Q = Q1 ++ Q2 ∧ Q1 ≠ [] ∧ (∀ a ∈ Q1.getLast?, N a) ∧ (∀ a ∈ Q1.dropLast, ¬ N a)
  | [], h, _ => absurd rfl h
  | [a], _, hl => ⟨[a], [], by simp, by simp, hl, by simp⟩
  | a :: b :: Q, _, hl => by
    by_cases hN : N a
    · exact ⟨[a], b :: Q, by simp, by simp, fun x hx => by
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        subst hx; exact hN, by simp⟩
    · obtain ⟨Q1, Q2, he, hne, hlast, hdl⟩ := first_return (b :: Q) (by simp) (fun x hx => hl x (by
        simpa [List.getLast?_cons_cons] using hx))
      obtain ⟨c, Q1', rfl⟩ := List.exists_cons_of_ne_nil hne
      refine ⟨a :: c :: Q1', Q2, by simp [he], by simp, fun x hx => hlast x ?_, fun x hx => ?_⟩
      · simpa [List.getLast?_cons_cons] using hx
      · simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil c Q1'), List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hN
        · exact hdl x hx

end ListLemmas


section Rep

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {mL : MData D} {mR : MData D'}

/-- the dart of `Pg ∪ α Pg` at the `j`-th vertex of `Pg` -/
abbrev rep (mL : MData D) (mR : MData D') (j : ℕ) : D ⊕ D' :=
  IsCut.cutRep (glue mL mR) (glueP mL mR) j

theorem rep_lt (G : GlueGood mL mR) {j : ℕ} (hj : j < (ccwArc mL).length) :
    rep mL mR j = Sum.inl (ccwArc mL)[j] := by
  have hlt : j < (glueP mL mR).length := by simpa using hj
  simp only [rep, IsCut.cutRep, hlt, ↓reduceIte]
  exact qd_glue_cut G hj

theorem rep_len (G : GlueGood mL mR) {k : ℕ} (hk : k + 1 = (ccwArc mL).length) :
    rep mL mR (ccwArc mL).length = Sum.inl (mL.alp (ccwArc mL)[k]) := by
  have hlt : ¬ (ccwArc mL).length < (glueP mL mR).length := by simp
  simp only [rep, IsCut.cutRep, List.length_map, lt_self_iff_false, ↓reduceIte]
  rw [show (ccwArc mL).length - 1 = k by omega, qd_glue_cut G (by omega)]
  rfl

theorem rep_mem (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) {j : ℕ}
    (hj : j ≤ (ccwArc mL).length) :
    rep mL mR j ∈ (glue mL mR).dom ∧ rep mL mR j ∈ glueSL mL mR ∧ rep mL mR j ∈ glueSR mL mR :=
  (glue_isCut G hg).cutRep_mem (by simpa using hj)

theorem rep_vt (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) {j : ℕ}
    (hj : j ≤ (ccwArc mL).length) : vt hg (rep mL mR j) = pv hg (glueP mL mR) j :=
  (glue_isCut G hg).cutRep_vt (by simpa using hj)

theorem unl_rep (G : GlueGood mL mR) {j : ℕ} (hj : j ≤ (ccwArc mL).length) :
    SameVtx mL (unl mL mR (rep mL mR j)) ((ccwArc mL).getD j mL.c2) := by
  rcases lt_or_eq_of_le hj with hj | rfl
  · rw [rep_lt G hj, getD_eq_getElem hj]
    exact SameVtx.refl G.hL.permOn_sig (G.mem_domP (List.getElem_mem hj))
  · have h0 := G.hpos
    rw [rep_len G (k := (ccwArc mL).length - 1) (by omega)]
    have := vd_succ G.gL (k := (ccwArc mL).length - 1) (by omega)
    rw [Nat.sub_add_cancel h0] at this
    exact this

theorem unemb_rep (G : GlueGood mL mR) {j : ℕ} (hj : j ≤ (ccwArc mL).length) :
    SameVtx mR (unemb mL mR (rep mL mR j)) (mR.baSeg.getD j mR.c2) := by
  have hl := G.hlen
  rcases lt_or_eq_of_le hj with hj | rfl
  · have hj' : j < mR.baSeg.length := hl ▸ hj
    have hqd := G.mem_domQ (List.getElem_mem hj')
    rw [rep_lt G hj, ← emb_ba G hj', unemb_embR G hqd, getD_eq_getElem hj']
    exact SameVtx.refl G.hR.permOn_sig hqd
  · have h0 := G.hpos
    have hj' : (ccwArc mL).length - 1 < mR.baSeg.length := by omega
    rw [rep_len G (k := (ccwArc mL).length - 1) (by omega)]
    have hqd := G.hR.alp_mem (G.mem_domQ (List.getElem_mem hj'))
    have e := emb_alp_ba G hj'
    rw [← e, unemb_embR G hqd]
    have := vd_succ G.gR (k := (ccwArc mL).length - 1) hj'
    rw [show (ccwArc mL).length - 1 + 1 = (ccwArc mL).length by omega] at this
    exact this

end Rep


section Seg

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem seg_both (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) {d : D ⊕ D'}
    (hL : d ∈ glueSL mL mR) (hR : d ∈ glueSR mL mR) {i k : ℕ} (hi : i ≤ (ccwArc mL).length)
    (hk : k ≤ (ccwArc mL).length) (hstart : SameVtx (glue mL mR) (rep mL mR i) d)
    (hend : SameVtx (glue mL mR) ((glue mL mR).alp d) (rep mL mR k)) : k ≤ i + 1 := by
  have hc := glue_isCut G hg
  have hP := glue_isPath12 G hg
  have hd : d ∈ (glue mL mR).dom := hc.subL hL
  have had : (glue mL mR).alp d ∈ (glue mL mR).dom := hg.alp_mem hd
  have e1 := (sameVtx_iff_vt hg (rep_mem G hg hi).1 hd).1 hstart
  have e2 := (sameVtx_iff_vt hg had (rep_mem G hg hk).1).1 hend
  rw [rep_vt G hg hi] at e1
  rw [rep_vt G hg hk] at e2
  have hs : (glueP mL mR).length = (ccwArc mL).length := by simp
  obtain ⟨-, hz⟩ := hc.inter_iff.1 ⟨hL, hR⟩
  rcases hz with hz | hz
  · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hz
    have h1 : pv hg (glueP mL mR) a = vt hg (glueP mL mR)[a] := by
      rw [pv_lt hg ha, qd_eq_getElem]
    have h2 := pv_succ hg hP ha
    rw [qd_eq_getElem _ ha] at h2
    have i1 := pv_inj hg hc.ne hc.simple (by omega) (by omega) (e1.trans h1.symm)
    have i2 := pv_inj hg hc.ne hc.simple (by omega) (by omega) (e2.symm.trans h2.symm)
    omega
  · obtain ⟨a, ha, he⟩ := List.getElem_of_mem hz
    have hd' : d = (glue mL mR).alp (glueP mL mR)[a] := by rw [he, hg.alp_alp hd]
    have h2 := pv_succ hg hP ha
    rw [qd_eq_getElem _ ha] at h2
    have h1 : pv hg (glueP mL mR) a = vt hg (glueP mL mR)[a] := by
      rw [pv_lt hg ha, qd_eq_getElem]
    rw [hd'] at e1
    have i1 := pv_inj hg hc.ne hc.simple (by omega) (by omega) (e1.trans h2.symm)
    rw [← he] at e2
    have i2 := pv_inj hg hc.ne hc.simple (by omega) (by omega) (h1.trans e2)
    omega


omit [DecidableEq D] [DecidableEq D'] in
theorem unl_mem_dom {z : D ⊕ D'} (hz : z ∈ glueSL mL mR) : unl mL mR z ∈ mL.dom := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  exact hx

theorem unl_alp {z : D ⊕ D'} (hz : z ∈ glueSL mL mR) :
    unl mL mR ((glue mL mR).alp z) = mL.alp (unl mL mR z) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  rfl

omit [DecidableEq D] [DecidableEq D'] in
theorem inl_unl {z : D ⊕ D'} (hz : z ∈ glueSL mL mR) : z = Sum.inl (unl mL mR z) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  rfl

theorem unemb_mem_dom (G : GlueGood mL mR) {z : D ⊕ D'} (hz : z ∈ glueSR mL mR) :
    unemb mL mR z ∈ mR.dom := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
  rw [unemb_embR G hu]; exact hu

theorem unemb_alp (G : GlueGood mL mR) {z : D ⊕ D'} (hz : z ∈ glueSR mL mR) :
    unemb mL mR ((glue mL mR).alp z) = mR.alp (unemb mL mR z) := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
  rw [glue_alp_embR G hu, unemb_embR G hu, unemb_embR G (G.hR.alp_mem hu)]

theorem seg_left (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin)
    (hU : ∀ Q, IsGeo12 mL Q → Q = ccwArc mL) {R : List (D ⊕ D')} (hne : R ≠ [])
    (hRS : ∀ x ∈ R, x ∈ glueSL mL mR) (hRn : ∀ x ∈ R.head?, x ∉ glueSR mL mR)
    (hRo : ∀ x ∈ R, x ∈ (glue mL mR).orient)
    (hch : List.IsChain (fun a b => SameVtx (glue mL mR) ((glue mL mR).alp a) b) R)
    {i k : ℕ} (hi : i ≤ (ccwArc mL).length) (hk : k ≤ (ccwArc mL).length)
    (hstart : ∀ x ∈ R.head?, SameVtx (glue mL mR) (rep mL mR i) x)
    (hend : ∀ y ∈ R.getLast?, SameVtx (glue mL mR) ((glue mL mR).alp y) (rep mL mR k)) :
    k ≤ i + R.length ∧ k ≠ i + R.length := by
  have hc := glue_isCut G hg
  have hR1 : 0 < R.length := List.length_pos_iff.2 hne
  by_cases hik : i < k
  · have hD := glue_left_dirPath G hg hRS hRo hch
    have hne' : R.map (unl mL mR) ≠ [] := by simpa using hne
    obtain ⟨d0, R', hR'⟩ := List.exists_cons_of_ne_nil hne
    have hd0 : d0 ∈ glueSL mL mR := hRS d0 (by simp [hR'])
    have hhead : R.head? = some d0 := by simp [hR']
    obtain ⟨e, hlast⟩ : ∃ e, R.getLast? = some e :=
      Option.ne_none_iff_exists'.1 (by simpa using hne)
    have he : e ∈ glueSL mL mR := hRS e (List.mem_of_getLast? hlast)
    have hs : ∀ x ∈ (R.map (unl mL mR)).head?, SameVtx mL ((ccwArc mL).getD i mL.c2) x := by
      intro x hx
      rw [List.head?_map, hhead] at hx
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
      subst hx
      have h1 := glue_left_sameVtx G hg (rep_mem G hg hi).2.1 hd0 (hstart d0 (by simp [hhead]))
      exact sameVtx_trans' G.hL (vd_mem_dom G.hL G.gL hi) (unl_mem_dom (rep_mem G hg hi).2.1)
        (unl_mem_dom hd0) (sameVtx_symm' G.hL (unl_mem_dom (rep_mem G hg hi).2.1)
          (vd_mem_dom G.hL G.gL hi) (unl_rep G hi)) h1
    have hE : ∀ y ∈ (R.map (unl mL mR)).getLast?, SameVtx mL (mL.alp y) ((ccwArc mL).getD k mL.c2) := by
      intro y hy
      rw [List.getLast?_map, hlast] at hy
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hy
      subst hy
      have h1 := glue_left_sameVtx G hg (hc.alpL e he) (rep_mem G hg hk).2.1
        (hend e (by simp [hlast]))
      rw [unl_alp he] at h1
      exact sameVtx_trans' G.hL (G.hL.alp_mem (unl_mem_dom he))
        (unl_mem_dom (rep_mem G hg hk).2.1) (vd_mem_dom G.hL G.gL hk) h1 (unl_rep G hk)
    obtain ⟨hle, hgeo⟩ := geo_segment_ge G.hL G.gL hD hne' hik hk hs hE
    rw [List.length_map] at hle hgeo
    refine ⟨by omega, fun heq => ?_⟩
    have hgeo' := hgeo heq
    have hP := hU _ hgeo'
    have hik' : i < (ccwArc mL).length := by omega
    have hl1 : ((ccwArc mL).take i).length = i := by simp only [List.length_take]; omega
    have h1 : ((ccwArc mL).take i ++ R.map (unl mL mR) ++ (ccwArc mL).drop k)[i]? =
        (R.map (unl mL mR))[0]? := by
      have hlt : i < ((ccwArc mL).take i ++ R.map (unl mL mR)).length := by
        simp only [List.length_append, List.length_map]; omega
      rw [List.getElem?_append_left hlt, List.getElem?_append_right (by omega), hl1, Nat.sub_self]
    rw [hP, List.getElem?_eq_getElem hik'] at h1
    have h2 : (R.map (unl mL mR))[0]? = some (unl mL mR d0) := by simp [hR']
    rw [h2] at h1
    have h3 : unl mL mR d0 ∈ ccwArc mL := by
      have := Option.some.inj h1
      rw [← this]; exact List.getElem_mem hik'
    have h4 : d0 ∈ glueP mL mR := by
      rw [inl_unl hd0]
      exact List.mem_map.2 ⟨_, h3, rfl⟩
    exact hRn d0 (by simp [hhead]) (hc.inter_iff.2 ⟨hc.subL hd0, Or.inl h4⟩).2
  · refine ⟨by omega, by omega⟩

theorem seg_right (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin)
    {trR : D ⊕ D' → Bool}
    (htr : ∀ d ∈ glueSR mL mR, trR d = true ↔
      ((glue mL mR).tree d = true ∨ d ∈ glueP mL mR ∨ (glue mL mR).alp d ∈ glueP mL mR))
    {R : List (D ⊕ D')} (hne : R ≠ [])
    (hRS : ∀ x ∈ R, x ∈ glueSR mL mR) (hRL : ∀ x ∈ R, x ∉ glueSL mL mR)
    (hRo : ∀ x ∈ R, x ∈ (glue mL mR).orient)
    (hch : List.IsChain (fun a b => SameVtx (glue mL mR) ((glue mL mR).alp a) b) R)
    {i k : ℕ} (hi : i ≤ (ccwArc mL).length) (hk : k ≤ (ccwArc mL).length)
    (hstart : ∀ x ∈ R.head?, SameVtx (glue mL mR) (rep mL mR i) x)
    (hend : ∀ y ∈ R.getLast?, SameVtx (glue mL mR) ((glue mL mR).alp y) (rep mL mR k)) :
    k ≤ i + R.length := by
  have hc := glue_isCut G hg
  have hR1 : 0 < R.length := List.length_pos_iff.2 hne
  by_cases hik : i < k
  · have hRP : ∀ x ∈ R, x ∉ glueP mL mR ∧ (glue mL mR).alp x ∉ glueP mL mR := by
      intro x hx
      refine ⟨fun h' => hRL x hx (hc.inter_iff.2 ⟨hc.subR (hRS x hx), Or.inl h'⟩).1,
        fun h' => hRL x hx (hc.inter_iff.2 ⟨hc.subR (hRS x hx), Or.inr h'⟩).1⟩
    have hD := glue_right_dirPath G hg htr hRS hRP hRo hch
    have hne' : R.map (unemb mL mR) ≠ [] := by simpa using hne
    obtain ⟨d0, R', hR'⟩ := List.exists_cons_of_ne_nil hne
    have hd0 : d0 ∈ glueSR mL mR := hRS d0 (by simp [hR'])
    have hhead : R.head? = some d0 := by simp [hR']
    obtain ⟨e, hlast⟩ : ∃ e, R.getLast? = some e :=
      Option.ne_none_iff_exists'.1 (by simpa using hne)
    have he : e ∈ glueSR mL mR := hRS e (List.mem_of_getLast? hlast)
    have hlen := G.hlen
    have hs : ∀ x ∈ (R.map (unemb mL mR)).head?, SameVtx mR (mR.baSeg.getD i mR.c2) x := by
      intro x hx
      rw [List.head?_map, hhead] at hx
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
      subst hx
      have h1 := glue_right_sameVtx G hg htr (rep_mem G hg hi).2.2 hd0 (hstart d0 (by simp [hhead]))
      exact sameVtx_trans' G.hR (vd_mem_dom G.hR G.gR (hlen ▸ hi))
        (unemb_mem_dom G (rep_mem G hg hi).2.2) (unemb_mem_dom G hd0)
        (sameVtx_symm' G.hR (unemb_mem_dom G (rep_mem G hg hi).2.2)
          (vd_mem_dom G.hR G.gR (hlen ▸ hi)) (unemb_rep G hi)) h1
    have hE : ∀ y ∈ (R.map (unemb mL mR)).getLast?,
        SameVtx mR (mR.alp y) (mR.baSeg.getD k mR.c2) := by
      intro y hy
      rw [List.getLast?_map, hlast] at hy
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hy
      subst hy
      have h1 := glue_right_sameVtx G hg htr (hc.alpR e he) (rep_mem G hg hk).2.2
        (hend e (by simp [hlast]))
      rw [unemb_alp G he] at h1
      exact sameVtx_trans' G.hR (G.hR.alp_mem (unemb_mem_dom G he))
        (unemb_mem_dom G (rep_mem G hg hk).2.2) (vd_mem_dom G.hR G.gR (hlen ▸ hk)) h1
        (unemb_rep G hk)
    obtain ⟨hle, -⟩ := geo_segment_ge G.hR G.gR hD hne' hik (hlen ▸ hk) hs hE
    rw [List.length_map] at hle
    omega
  · omega


theorem seg_first_return (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin)
    (hU : ∀ Q, IsGeo12 mL Q → Q = ccwArc mL) {trR : D ⊕ D' → Bool}
    (htr : ∀ d ∈ glueSR mL mR, trR d = true ↔
      ((glue mL mR).tree d = true ∨ d ∈ glueP mL mR ∨ (glue mL mR).alp d ∈ glueP mL mR))
    {Q1 : List (D ⊕ D')} (hne : Q1 ≠ []) (ho : ∀ x ∈ Q1, x ∈ (glue mL mR).orient)
    (hch : List.IsChain (fun a b => SameVtx (glue mL mR) ((glue mL mR).alp a) b) Q1)
    {i k : ℕ} (hi : i ≤ (ccwArc mL).length) (hk : k ≤ (ccwArc mL).length)
    (hstart : ∀ x ∈ Q1.head?, SameVtx (glue mL mR) (rep mL mR i) x)
    (hend : ∀ y ∈ Q1.getLast?, SameVtx (glue mL mR) ((glue mL mR).alp y) (rep mL mR k))
    (hint : ∀ a ∈ Q1.dropLast, ¬ OnP hg ((glue mL mR).alp a)) :
    k ≤ i + Q1.length ∧ (k = i + Q1.length → ∀ q ∈ Q1, q ∈ glueSR mL mR) := by
  have hc := glue_isCut G hg
  have hdom : ∀ x ∈ Q1, x ∈ (glue mL mR).dom := fun x hx => mem_dom_of_mem_orient (ho x hx)
  obtain ⟨d0, R', hQ1⟩ := List.exists_cons_of_ne_nil hne
  have hhead : Q1.head? = some d0 := by simp [hQ1]
  have hd0 : d0 ∈ (glue mL mR).dom := hdom d0 (by simp [hQ1])
  by_cases hL : d0 ∈ glueSL mL mR
  · by_cases hR : d0 ∈ glueSR mL mR
    · have hR'nil : R' = [] := by
        by_contra hne'
        have hmem : d0 ∈ Q1.dropLast := by
          rw [hQ1, List.dropLast_cons_of_ne_nil hne']; simp
        exact hint d0 hmem (onP_of_inter G hg (hc.alpL d0 hL) (hc.alpR d0 hR))
      have hlen : Q1.length = 1 := by simp [hQ1, hR'nil]
      have hlast : Q1.getLast? = some d0 := by simp [hQ1, hR'nil]
      have := seg_both G hg hL hR hi hk (hstart d0 (by simp [hhead])) (hend d0 (by simp [hlast]))
      refine ⟨by omega, fun _ q hq => ?_⟩
      rw [hQ1, hR'nil] at hq
      simp only [List.mem_singleton] at hq
      subst hq; exact hR
    · have hB : ∀ a ∈ Q1, a ∈ glueSL mL mR ∧ a ∉ glueSR mL mR := by
        refine chain_block (N := fun a => OnP hg ((glue mL mR).alp a))
          (B := fun a => a ∈ glueSL mL mR ∧ a ∉ glueSR mL mR) ?_ Q1 hch ?_ hint
        · intro a b hab ha hn
          have hadom : (glue mL mR).alp a ∈ (glue mL mR).dom := hg.alp_mem (hc.subL ha.1)
          exact block_step_L G hg ha.1 ha.2 (sameVtx_mem_dom hg.permOn_sig hadom hab) hab hn
        · intro a ha
          rw [hhead] at ha
          obtain rfl := Option.some.inj ha.symm
          exact ⟨hL, hR⟩
      have := seg_left G hg hU hne (fun x hx => (hB x hx).1) (fun x hx => by
          rw [hhead] at hx; obtain rfl := Option.some.inj hx.symm; exact hR) ho hch hi hk hstart hend
      exact ⟨this.1, fun h' => absurd h' this.2⟩
  · have hR : d0 ∈ glueSR mL mR := by
      rcases hc.cover d0 hd0 with h | h
      · exact absurd h hL
      · exact h
    have hB : ∀ a ∈ Q1, a ∈ glueSR mL mR ∧ a ∉ glueSL mL mR := by
      refine chain_block (N := fun a => OnP hg ((glue mL mR).alp a))
        (B := fun a => a ∈ glueSR mL mR ∧ a ∉ glueSL mL mR) ?_ Q1 hch ?_ hint
      · intro a b hab ha hn
        have hadom : (glue mL mR).alp a ∈ (glue mL mR).dom := hg.alp_mem (hc.subR ha.1)
        exact block_step_R G hg ha.1 ha.2 (sameVtx_mem_dom hg.permOn_sig hadom hab) hab hn
      · intro a ha
        rw [hhead] at ha
        obtain rfl := Option.some.inj ha.symm
        exact ⟨hR, hL⟩
    have := seg_right G hg htr hne (fun x hx => (hB x hx).1) (fun x hx => (hB x hx).2) ho hch hi hk
      hstart hend
    exact ⟨this, fun _ q hq => (hB q hq).1⟩


theorem path_bound (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin)
    (hU : ∀ Q, IsGeo12 mL Q → Q = ccwArc mL) {trR : D ⊕ D' → Bool}
    (htr : ∀ d ∈ glueSR mL mR, trR d = true ↔
      ((glue mL mR).tree d = true ∨ d ∈ glueP mL mR ∨ (glue mL mR).alp d ∈ glueP mL mR)) :
    ∀ (n : ℕ) (Q : List (D ⊕ D')), Q.length = n → Q ≠ [] →
      (∀ x ∈ Q, x ∈ (glue mL mR).orient) →
      List.IsChain (fun a b => SameVtx (glue mL mR) ((glue mL mR).alp a) b) Q →
      ∀ {i j : ℕ}, i ≤ (ccwArc mL).length → j ≤ (ccwArc mL).length →
      (∀ x ∈ Q.head?, SameVtx (glue mL mR) (rep mL mR i) x) →
      (∀ y ∈ Q.getLast?, SameVtx (glue mL mR) ((glue mL mR).alp y) (rep mL mR j)) →
      j ≤ i + Q.length ∧ (j = i + Q.length → ∀ q ∈ Q, q ∈ glueSR mL mR) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q hn hne ho hch i j hi hj hstart hend
  have hdom : ∀ x ∈ Q, x ∈ (glue mL mR).dom := fun x hx => mem_dom_of_mem_orient (ho x hx)
  have hN : ∀ a ∈ Q.getLast?, OnP hg ((glue mL mR).alp a) := by
    intro a ha
    have had : (glue mL mR).alp a ∈ (glue mL mR).dom :=
      hg.alp_mem (hdom a (List.mem_of_getLast? ha))
    have := (sameVtx_iff_vt hg had (rep_mem G hg hj).1).1 (hend a ha)
    exact ⟨j, by simpa using hj, by rw [this, rep_vt G hg hj]⟩
  obtain ⟨Q1, Q2, hQ, hQ1ne, hlast1, hdl⟩ := first_return (N := fun a => OnP hg ((glue mL mR).alp a)) Q hne hN
  subst hQ
  have hch1 := (List.isChain_append.1 hch).1
  have ho1 : ∀ x ∈ Q1, x ∈ (glue mL mR).orient := fun x hx => ho x (List.mem_append_left _ hx)
  have hstart1 : ∀ x ∈ Q1.head?, SameVtx (glue mL mR) (rep mL mR i) x := by
    intro x hx
    apply hstart
    rwa [List.head?_append_of_ne_nil _ hQ1ne]
  by_cases hQ2 : Q2 = []
  · subst hQ2
    simp only [List.append_nil] at hend hn ⊢
    exact seg_first_return G hg hU htr hQ1ne ho1 hch1 hi hj hstart1 hend hdl
  · obtain ⟨e, hlaste⟩ : ∃ e, Q1.getLast? = some e :=
      Option.ne_none_iff_exists'.1 (by simpa using hQ1ne)
    obtain ⟨k, hk, hkv⟩ := hlast1 e hlaste
    have hed : e ∈ (glue mL mR).dom := hdom e (List.mem_append_left _ (List.mem_of_getLast? hlaste))
    have haed : (glue mL mR).alp e ∈ (glue mL mR).dom := hg.alp_mem hed
    have hk' : k ≤ (ccwArc mL).length := by simpa using hk
    have hendk : SameVtx (glue mL mR) ((glue mL mR).alp e) (rep mL mR k) := by
      rw [sameVtx_iff_vt hg haed (rep_mem G hg hk').1, hkv, rep_vt G hg hk']
    have hend1 : ∀ y ∈ Q1.getLast?, SameVtx (glue mL mR) ((glue mL mR).alp y) (rep mL mR k) := by
      intro y hy
      rw [hlaste] at hy
      obtain rfl := Option.some.inj hy.symm
      exact hendk
    obtain ⟨b1, b2⟩ := seg_first_return G hg hU htr hQ1ne ho1 hch1 hi hk' hstart1 hend1 hdl
    have hQ2ne : Q2 ≠ [] := hQ2
    have hch2 := (List.isChain_append.1 hch).2.1
    have hjoin := (List.isChain_append.1 hch).2.2
    have hstart2 : ∀ x ∈ Q2.head?, SameVtx (glue mL mR) (rep mL mR k) x := by
      intro x hx
      have hxd : x ∈ (glue mL mR).dom := hdom x (List.mem_append_right _ (List.mem_of_mem_head? hx))
      exact sameVtx_trans' hg (rep_mem G hg hk').1 haed hxd
        (sameVtx_symm' hg haed (rep_mem G hg hk').1 hendk) (hjoin e hlaste x hx)
    have hend2 : ∀ y ∈ Q2.getLast?, SameVtx (glue mL mR) ((glue mL mR).alp y) (rep mL mR j) := by
      intro y hy
      apply hend
      rw [List.getLast?_append]
      rw [Option.mem_def] at hy ⊢
      rw [hy]; rfl
    have hlt : Q2.length < n := by
      rw [← hn]; simp only [List.length_append]
      have := List.length_pos_iff.2 hQ1ne
      omega
    obtain ⟨c1, c2⟩ := ih Q2.length hlt Q2 rfl hQ2ne
      (fun x hx => ho x (List.mem_append_right _ hx)) hch2 hk' hj hstart2 hend2
    simp only [List.length_append]
    refine ⟨by omega, fun heq q hq => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact b2 (by omega) q hq
    · exact c2 (by omega) q hq


end Seg

section Main

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem rep_zero_sameVtx (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) :
    SameVtx (glue mL mR) (glue mL mR).c1 (rep mL mR 0) := by
  have hP := glue_isPath12 G hg
  have h0 := G.hpos
  have hlP : 0 < (glueP mL mR).length := by simpa using h0
  have hgl : (glueP mL mR)[0]'hlP = Sum.inl (ccwArc mL)[0] := by simp
  have e := hP.2.1 ((glueP mL mR)[0]'hlP) (by
    simp [List.head?_eq_getElem?, List.getElem?_eq_getElem hlP])
  rw [rep_lt G h0, ← hgl]
  exact e

theorem rep_end_sameVtx (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin) :
    SameVtx (glue mL mR) (rep mL mR (ccwArc mL).length) (glue mL mR).c2 := by
  have hP := glue_isPath12 G hg
  have h0 := G.hpos
  have hl : (glueP mL mR).length = (ccwArc mL).length := by simp
  have e := hP.2.2.1 (glueP mL mR)[(glueP mL mR).length - 1] (by
    simp [List.getLast?_eq_getElem?])
  rw [rep_len G (k := (ccwArc mL).length - 1) (by omega)]
  have : (glueP mL mR)[(glueP mL mR).length - 1]'(by omega) =
      Sum.inl ((ccwArc mL)[(ccwArc mL).length - 1]'(by omega)) := by simp
  rw [this] at e
  exact e

/-- **Lower bound.**  Every directed path `x¹ → x²` of the glue has length at least `s` (given
uniqueness of the geodesic of `mL`, a class property), and one of length `s` lies in `SR` (the dart
set of the right block, which contains `Pg`). -/
theorem glue_path_bound (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin)
    (hU : ∀ Q, IsGeo12 mL Q → Q = ccwArc mL) {Q : List (D ⊕ D')}
    (hQ : IsPath12 (glue mL mR) Q) :
    (ccwArc mL).length ≤ Q.length ∧
      (Q.length = (ccwArc mL).length → ∀ q ∈ Q, q ∈ glueSR mL mR) := by
  obtain ⟨trR, htr⟩ := exists_trR mL mR
  have hs := G.hpos
  by_cases hQne : Q = []
  · exfalso
    subst hQne
    have h1 := hQ.2.2.2 rfl
    have e1 := rep_zero_sameVtx G hg
    have e2 := rep_end_sameVtx G hg
    have hdom0 := (rep_mem G hg (Nat.zero_le (ccwArc mL).length)).1
    have hdoms := (rep_mem G hg (le_refl (ccwArc mL).length)).1
    have hc1 := hg.c1_mem
    have hc2 := hg.c2_mem
    have e3 := sameVtx_trans' hg (rep_mem G hg (Nat.zero_le _)).1 hc1 hc2
      (sameVtx_symm' hg hc1 hdom0 e1) h1
    have e4 := sameVtx_trans' hg hdom0 hc2 hdoms e3 (sameVtx_symm' hg hdoms hc2 e2)
    have := (sameVtx_iff_vt hg hdom0 hdoms).1 e4
    rw [rep_vt G hg (Nat.zero_le _), rep_vt G hg le_rfl] at this
    have hc := glue_isCut G hg
    have := pv_inj hg hc.ne hc.simple (Nat.zero_le _) (by simp) this
    omega
  · have hch := (dirPath_iff _ Q).1 hQ.1
    have hstart : ∀ x ∈ Q.head?, SameVtx (glue mL mR) (rep mL mR 0) x := by
      intro x hx
      exact sameVtx_trans' hg (rep_mem G hg (Nat.zero_le _)).1 hg.c1_mem
        (mem_dom_of_mem_orient (hch.1 x (List.mem_of_mem_head? hx)))
        (sameVtx_symm' hg hg.c1_mem (rep_mem G hg (Nat.zero_le _)).1 (rep_zero_sameVtx G hg))
        (hQ.2.1 x hx)
    have hend : ∀ y ∈ Q.getLast?, SameVtx (glue mL mR) ((glue mL mR).alp y)
        (rep mL mR (ccwArc mL).length) := by
      intro y hy
      have hyd := mem_dom_of_mem_orient (hch.1 y (List.mem_of_mem_getLast? hy))
      exact sameVtx_trans' hg (hg.alp_mem hyd) hg.c2_mem (rep_mem G hg le_rfl).1 (hQ.2.2.1 y hy)
        (sameVtx_symm' hg (rep_mem G hg le_rfl).1 hg.c2_mem (rep_end_sameVtx G hg))
    obtain ⟨b1, b2⟩ := path_bound G hg hU htr Q.length Q rfl hQne hch.1 hch.2 (Nat.zero_le _) le_rfl
      hstart hend
    exact ⟨by omega, fun h q hq => b2 (by omega) q hq⟩

/-- **`Pg` is a geodesic of the glue.** -/
theorem glue_isGeo12 (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin)
    (hU : ∀ Q, IsGeo12 mL Q → Q = ccwArc mL) : IsGeo12 (glue mL mR) (glueP mL mR) :=
  ⟨glue_isPath12 G hg, fun Q hQ => by
    have := (glue_path_bound G hg hU hQ).1
    simpa using this⟩

/-- **The geodesics of the glue.**  `d_g(x¹, x²) = s`, and every directed geodesic `x¹ → x²` of the
glue consists of darts of the right block `SR ⊇ Pg` (no dart of the left block off `Pg`). -/
theorem glue_geo_mem (G : GlueGood mL mR) (hg : (glue mL mR).IsMullin)
    (hU : ∀ Q, IsGeo12 mL Q → Q = ccwArc mL) {Q : List (D ⊕ D')}
    (hQ : IsGeo12 (glue mL mR) Q) :
    Q.length = (ccwArc mL).length ∧ ∀ q ∈ Q, q ∈ glueP mL mR ∨ q ∈ glueSR mL mR := by
  have h1 := (glue_path_bound G hg hU hQ.1).1
  have h2 := hQ.2 _ (glue_isPath12 G hg)
  simp only [List.length_map] at h2
  have hlen : Q.length = (ccwArc mL).length := by omega
  exact ⟨hlen, fun q hq => Or.inr ((glue_path_bound G hg hU hQ.1).2 hlen q hq)⟩

end Main

end DirectedUST.Internal
