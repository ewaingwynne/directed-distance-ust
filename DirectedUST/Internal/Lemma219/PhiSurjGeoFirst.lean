module

public import DirectedUST.Internal.Lemma219.PhiSurjGeo
public import DirectedUST.Internal.Lemma219.PhiSurjGeoArc

/-!
# The first right-block dart met by the glued rotation (packet LG18b, part 2)

`first_of_sigOn` unpacks `sigOn m S z = y` into the first return `σ^n (σ z) = y` with no dart of `S`
before; the three computations `firstSR_c1`, `firstSR_arc`, `firstSR_end` are the instances for the
glue at the corner `C¹`, along the interior of `Pg`, and at the corner `C²`.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens DirectedUST.Mullin.GM

section FirstHit

variable {D : Type} [DecidableEq D]

theorem first_of_sigOn {m : MData D} {S : List D} (hp : PermOn m m.sig) {z y : D}
    (hz : z ∈ m.dom) (h : sigOn m S z = y) (hy : y ∈ S) :
    ∃ n, m.sig^[n] (m.sig z) = y ∧ ∀ j < n, m.sig^[j] (m.sig z) ∉ S := by
  by_cases hex : ∃ k, m.sig^[k + 1] z ∈ S
  · obtain ⟨k, hk, -, hmin⟩ := sigOn_spec hp hz hex
    refine ⟨k, ?_, fun j hj => ?_⟩
    · rw [← Function.iterate_succ_apply, ← hk, h]
    · rw [← Function.iterate_succ_apply]; exact hmin j hj
  · exfalso
    have hnone : firstOn m S (m.sig z) = none := by
      by_contra hne
      obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨hyS, k, hk, -⟩ := (firstOn_eq_some_iff hp (hp.1 z hz)).1 hy'
      exact hex ⟨k, by rw [Function.iterate_succ_apply, hk]; exact hyS⟩
    have : sigOn m S z = z := by unfold sigOn; rw [hnone]; rfl
    rw [this] at h
    subst h
    exact hex (meets_of_mem hp hz hy)

end FirstHit

section Glue

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {mL : MData D} {mR : MData D'}

theorem firstSR_c1 (G : GlueGood mL mR) :
    ∃ n, (glue mL mR).sig^[n] (glue mL mR).c1 = Sum.inl ((ccwArc mL)[0]'G.hpos) ∧
      ∀ j < n, (glue mL mR).sig^[j] (glue mL mR).c1 ∉ glueSR mL mR := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have hz : (glue mL mR).c1 ∈ (glue mL mR).dom := glue_c1_mem G
  have hg0 := glue_sigInv_mem G hz
  have hsig := glue_sig_sigInv G hz
  have hc1 : (glue mL mR).sig ((glue mL mR).sigInv (glue mL mR).c1) = Sum.inl (mL.sig p0) := by
    rw [hsig, glue_c1, c1_eq_p0_sig G hp0]
  have h := sigOn_SR_exit_x1 G hp0 hpl hg0 hc1
  have hp0m : p0 = (ccwArc mL)[0]'G.hpos := (head_getElem hp0 G.hpos).symm
  have hyS : (Sum.inl p0 : D ⊕ D') ∈ glueSR mL mR :=
    (inl_mem_glueSR G (G.mem_domP (List.mem_of_mem_head? hp0))).2
      (Or.inl (List.mem_of_mem_head? hp0))
  obtain ⟨n, hn, hmin⟩ := first_of_sigOn (glue_permOn_sig G) hg0 h hyS
  rw [hsig] at hn hmin
  exact ⟨n, by rw [hn, hp0m], hmin⟩

theorem firstSR_arc (G : GlueGood mL mR) {k : ℕ} (hk : k + 1 < (ccwArc mL).length) :
    ∃ n, (glue mL mR).sig^[n] ((glue mL mR).sig (Sum.inl (mL.alp ((ccwArc mL)[k]'(by omega)))))
        = Sum.inl ((ccwArc mL)[k + 1]) ∧
      ∀ j < n, (glue mL mR).sig^[j] ((glue mL mR).sig (Sum.inl (mL.alp ((ccwArc mL)[k]'(by omega)))))
        ∉ glueSR mL mR := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have hxd : mL.alp (ccwArc mL)[k] ∈ mL.dom :=
    G.hL.alp_mem (G.mem_domP (List.getElem_mem (by omega)))
  have hzd : (Sum.inl (mL.alp (ccwArc mL)[k]) : D ⊕ D') ∈ (glue mL mR).dom :=
    mem_glue_dom.2 (Or.inl ⟨_, hxd, rfl⟩)
  have h := sigOn_SR_arc G hpl hk
  have hyS : (Sum.inl (ccwArc mL)[k + 1] : D ⊕ D') ∈ glueSR mL mR :=
    (inl_mem_glueSR G (G.mem_domP (List.getElem_mem hk))).2 (Or.inl (List.getElem_mem hk))
  exact first_of_sigOn (glue_permOn_sig G) hzd h hyS

theorem firstSR_end (G : GlueGood mL mR) :
    ∃ n, (glue mL mR).sig^[n] ((glue mL mR).sig (Sum.inl (mL.alp
        ((ccwArc mL)[(ccwArc mL).length - 1]'(by have := G.hpos; omega))))) = (glue mL mR).c2 ∧
      ∀ j < n, (glue mL mR).sig^[j] ((glue mL mR).sig (Sum.inl (mL.alp
        ((ccwArc mL)[(ccwArc mL).length - 1]'(by have := G.hpos; omega))))) ∉ glueSR mL mR := by
  obtain ⟨p0, pl, q0, ql, hp0, hpl, hq0, hql⟩ := G.exists_ends
  have h0 := G.hpos
  have hpld : pl ∈ mL.dom := G.mem_domP (List.mem_of_getLast? hpl)
  have hzd : (Sum.inl (mL.alp pl) : D ⊕ D') ∈ (glue mL mR).dom :=
    mem_glue_dom.2 (Or.inl ⟨_, G.hL.alp_mem hpld, rfl⟩)
  have h := sigOn_SR_end G hpl hql
  rw [sig_alp_ql' G hql, ← c2g_eq_emb G] at h
  have hyS : (glue mL mR).c2 ∈ glueSR mL mR := by
    rw [c2g_eq_emb G]
    exact embR_mem_glueSR G.hR.c2_mem
  have := first_of_sigOn (glue_permOn_sig G) hzd h hyS
  rw [last_getElem hpl h0]
  exact this

end Glue

end DirectedUST.Internal
