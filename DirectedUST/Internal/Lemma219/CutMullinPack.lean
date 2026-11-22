module

public import DirectedUST.Internal.Lemma219.CutMullinSector
public import DirectedUST.Internal.Lemma219.Lemma216Tree

/-!
# Rest segment and assembly of the 14 conjuncts for a restriction (packet LG14, part 5)

* `mem_restSeg_of_orbit`: a dart of the orbit of `c1` that is not on `ba` is on the rest segment.
* `restrict_isMullin_of`: generic assembly of `MData.IsMullin` for a restriction `restrict m S tr c1 c2 v`
  from the Euler relation, the tree statements (`Lemma216Concl`) and the boundary data.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

variable {D : Type} [DecidableEq D]

section RestSeg

/-- every dart of the orbit of `c1` that is not on `ba` is on the rest segment (the orbit of `c1` is
`ba` followed by the rest segment) -/
theorem mem_restSeg_of_orbit {m : MData D} (hp : PermOn m m.phi) (hc1 : m.c1 ∈ m.dom) {L : ℕ}
    (hL : L < m.dom.length) (h1 : m.phi^[L] m.c1 = m.c2) (h2 : ∀ j < L, m.phi^[j] m.c1 ≠ m.c2)
    {d : D} (hd : ∃ k, m.phi^[k] m.c1 = d) (hdba : d ∉ m.baSeg) : d ∈ m.restSeg := by
  classical
  obtain ⟨p, hp0, hpl, hpfix⟩ := hp.exists_period hc1
  have hper : Function.IsPeriodicPt m.phi p m.c1 := hpfix
  set N := Function.minimalPeriod m.phi m.c1 with hN
  have hNpos : 0 < N := hper.minimalPeriod_pos hp0
  have hNle : N ≤ m.dom.length := le_trans (hper.minimalPeriod_le hp0) hpl
  have hNper : Function.IsPeriodicPt m.phi N m.c1 := Function.isPeriodicPt_minimalPeriod _ _
  have hNfix : m.phi^[N] m.c1 = m.c1 := hNper.eq
  have hLN : L < N := by
    by_contra hge
    rw [not_lt] at hge
    have : m.phi^[L] m.c1 = m.phi^[L - N] m.c1 := by
      conv_lhs => rw [← Nat.sub_add_cancel hge]
      rw [Function.iterate_add_apply, hNfix]
    exact h2 (L - N) (by omega) (this.symm.trans h1)
  obtain ⟨k, rfl⟩ := hd
  have hk' : m.phi^[k % N] m.c1 = m.phi^[k] m.c1 := hNper.iterate_mod_apply k
  have hkN : k % N < N := Nat.mod_lt _ hNpos
  have hbase : m.baSeg = iterList m.phi L m.c1 := (baSeg_of_chain hL h1 h2).1
  have hkL : L ≤ k % N := by
    by_contra hlt
    rw [not_le] at hlt
    exact hdba (by rw [hbase, ← hk']; exact mem_iterList.2 ⟨_, hlt, rfl⟩)
  -- the rest segment
  set st := iterList m.phi (m.dom.length + 1) m.c2 with hst
  have hstlen : st.length = m.dom.length + 1 := length_iterList _ _ _
  have hstget : ∀ i (hi : i < st.length), st[i] = m.phi^[i] m.c2 := fun i hi => getElem_iterList _ _ _ i hi
  set U := (st.drop 1).take m.dom.length with hU
  have hUlen : U.length = m.dom.length := by
    simp [hU, hstlen]
  have hUget : ∀ j (hj : j < U.length), U[j] = m.phi^[j + 1] m.c2 := by
    intro j hj
    simp only [hU, List.getElem_take, List.getElem_drop]
    rw [hstget, Nat.add_comm]
  have hc2f : ∀ i, m.phi^[i] m.c2 = m.phi^[i + L] m.c1 := by
    intro i; rw [← h1, ← Function.iterate_add_apply]
  obtain ⟨hle, hall, hstop⟩ := takeWhile_length_spec (fun x => decide (x ≠ m.c1)) U
  set n := (U.takeWhile fun x => decide (x ≠ m.c1)).length with hn
  have hnval : n = N - L - 1 := by
    apply le_antisymm
    · by_contra hgt
      rw [not_le] at hgt
      have hj : N - L - 1 < U.length := by omega
      have := hall (N - L - 1) hj hgt
      rw [hUget _ hj, hc2f] at this
      simp only [decide_eq_true_eq] at this
      apply this
      rw [show N - L - 1 + 1 + L = N by omega]
      exact hNfix
    · by_contra hlt
      rw [not_le] at hlt
      have hnU : n < U.length := by omega
      have := hstop hnU
      rw [hUget _ hnU, hc2f] at this
      simp only [decide_eq_false_iff_not, ne_eq, not_not] at this
      have h3 : m.phi^[n + 1 + L] m.c1 = m.phi^[0] m.c1 := this
      have := Function.iterate_injOn_Iio_minimalPeriod (f := m.phi) (x := m.c1)
        (show n + 1 + L ∈ Set.Iio N from by simp; omega) (show 0 ∈ Set.Iio N from by simp; omega) h3
      omega
  have hrest : m.restSeg = st.take (n + 1) := rfl
  rw [hrest, ← hk']
  have hidx : k % N - L < n + 1 := by omega
  rw [show m.phi^[k % N] m.c1 = st[k % N - L]'(by omega) from by
    rw [hstget, hc2f, show k % N - L + L = k % N by omega]]
  exact List.mem_iff_getElem.2 ⟨k % N - L, by simp; omega, by simp⟩

end RestSeg

section Pack

/-- the keys of the `σ`-orbits of a restriction separate exactly the vertices of `m` -/
theorem ck_key_restrict_iff (m : MData D) (h : m.IsMullin) {S : List D} (hS : S ⊆ m.dom)
    (hnd : S.Nodup) (tr : D → Bool) (c1 c2 : D) (v : ℕ) {x y : D} (hx : x ∈ S) (hy : y ∈ S) :
    (restrict m S tr c1 c2 v).orbKey (sigOn m S) x = (restrict m S tr c1 c2 v).orbKey (sigOn m S) y ↔
      vt h x = vt h y := by
  have hp := permOn_sigOn m h hS tr c1 c2 v
  rw [orbKey_eq_iff (m := restrict m S tr c1 c2 v) hnd hp hx hy]
  have e1 := mem_orbit_iff_of_permOn hp (m := restrict m S tr c1 c2 v) (x := x) (y := y) hx
  have e2 := orbit_sigOn m h hS hx tr c1 c2 v (y := y)
  have e3 := mem_orbit_iff_of_permOn h.permOn_sig (x := x) (y := y) (hS hx)
  have e4 := vt_eq_iff h (hS hx) (hS hy)
  exact ⟨fun hk => e4.2 (e3.1 (e2.1 (e1.2 hk)).2), fun hv => e1.1 (e2.2 ⟨hy, e3.2 (e4.1 hv)⟩)⟩

theorem ck_nodup_map_iff {α β γ : Type} (T : List α) (f : α → β) (g : α → γ)
    (hfg : ∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ g x = g y) : (T.map f).Nodup ↔ (T.map g).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map, List.pairwise_map]
  exact List.Pairwise.iff_of_mem (fun hx hy => not_congr (hfg _ hx _ hy))

/-- **Assembly of the 14 conjuncts for a restriction** (generic): the restriction of the Mullin datum
`m` to `S` with marks `(tr, c1, c2, v)` is a Mullin datum once the Euler relation, the tree
statements of Lemma 2.16, and the boundary data (`ba`, `c2`, half edges) are known. -/
theorem restrict_isMullin_of (m : MData D) (h : m.IsMullin) {S : List D} (hS : S ⊆ m.dom)
    (hα : ∀ x ∈ S, m.alp x ∈ S) (hnd : S.Nodup) (tr : D → Bool) (c1 c2 : D) (v : ℕ)
    (B : List D) (bl : D)
    (heul : ((restrict m S tr c1 c2 v).orbCount (restrict m S tr c1 c2 v).sig : ℤ) -
        (((restrict m S tr c1 c2 v).dom.filter fun d =>
          (restrict m S tr c1 c2 v).alp d ≠ d).length / 2 : ℕ) +
        (restrict m S tr c1 c2 v).orbCount (restrict m S tr c1 c2 v).phi = 2)
    (hT : Lemma216Concl (restrict m S tr c1 c2 v))
    (hba : (restrict m S tr c1 c2 v).baSeg = B) (hbl : B.getLast? = some bl)
    (horb : c2 ∈ (restrict m S tr c1 c2 v).orbit (restrict m S tr c1 c2 v).phi c1)
    (hc1 : c1 ∈ S) (hc2 : c2 ∈ S) (htr : ∀ d ∈ B, tr d = true)
    (htra : ∀ d ∈ S, tr d = true → tr (m.alp d) = true)
    (hBS : ∀ d ∈ B, d ∈ S)
    (hkeys : ((B ++ [m.alp bl]).map (vt h)).Nodup) (hv : v ≤ B.length)
    (hhalf : ∀ d ∈ S, m.alp d = d → d ∈ (restrict m S tr c1 c2 v).restSeg) :
    (restrict m S tr c1 c2 v).IsMullin := by
  have hbl' : bl ∈ B := List.mem_of_getLast? hbl
  refine ⟨hnd, restrict_rotLaws m h hS hα tr c1 c2 v, heul, fun d hd ht => ⟨htra d hd ht, (hT.1 d hd ht).2⟩, hT.2.2.1, hT.2.1, hc1, hc2, horb,
    ?_, ?_, ?_, ?_, Or.inl rfl⟩
  · intro d hd
    rw [hba] at hd
    exact htr d hd
  · simp only [hba, hbl]
    have hsub : ∀ x ∈ B ++ [m.alp bl], x ∈ S := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hBS x hx
      · rw [List.mem_singleton] at hx; subst hx; exact hα _ (hBS _ hbl')
    have e : (B.map ((restrict m S tr c1 c2 v).orbKey (sigOn m S)) ++
        [(restrict m S tr c1 c2 v).orbKey (sigOn m S) (m.alp bl)]) =
        (B ++ [m.alp bl]).map ((restrict m S tr c1 c2 v).orbKey (sigOn m S)) := by simp
    show (B.map ((restrict m S tr c1 c2 v).orbKey (sigOn m S)) ++
        [(restrict m S tr c1 c2 v).orbKey (sigOn m S) (m.alp bl)]).Nodup
    rw [e, ck_nodup_map_iff (B ++ [m.alp bl]) ((restrict m S tr c1 c2 v).orbKey (sigOn m S)) (vt h)
      (fun x hx y hy => ck_key_restrict_iff m h hS hnd tr c1 c2 v (hsub x hx) (hsub y hy))]
    exact hkeys
  · rw [hba]; exact hv
  · exact hhalf

end Pack

end DirectedUST.Internal
