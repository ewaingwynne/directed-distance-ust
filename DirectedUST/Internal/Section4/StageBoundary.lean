module

public import DirectedUST.Internal.Section4.IncrStage
public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryStep
public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryPushL
public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryPushR
public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryPopL
public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryPopR
public import DirectedUST.Infrastructure.Mullin.Orientation.TimePairs
public import DirectedUST.Infrastructure.Mullin.Orientation.IncreasingDict
public import DirectedUST.Infrastructure.Mullin.Infinite.CutInv
public import DirectedUST.Infrastructure.Mullin.Infinite.TimeModel
public import DirectedUST.Infrastructure.Mullin.Infinite.CutVertex
public import DirectedUST.Internal.Lemma218.Basic

/-!
# The stage vertices `x_{-i}`, `x_j` are boundary vertices of the Mullin map (packet BV)

For every finite walk `w` (not only `w ∈ A_{ℓ,r}`), with `ℓ' = -min L`, `r' = -min R`:

* **left** (`xStage_neg_eq_headM`, `xStage_neg_eq_tailM`, `xStage_neg_eq_leftBdryVert`): for
  `1 ≤ i ≤ ℓ'` the vertex `xStage w (-i)` is `headM` of the dart `ba[i-1]` of `ba = baSeg`
  (`0`-indexed from `x¹ = u_0`, the start of the yellow arc), equivalently `tailM ba[i]` for
  `i < |ba|`; `xStage w 0 = u_0`; the vertices `xStage w (-i)`, `0 ≤ i ≤ ℓ'`, are pairwise
  distinct (`xStage_neg_injOn`);
* **right** (`xStage_pos_eq_tailM`): for `1 ≤ j ≤ r'` the vertex `xStage w j` is `tailM` of the
  half edge `lowerRight.reverse[j-1]`, i.e. of `lowerRight[r' - j]` (`lowerRight_length`); these
  vertices are in general not distinct;
* for `w ∈ A_{ℓ,r}` (`stageBoundary_left_of_isA`, `stageBoundary_right_of_isA`): `ℓ' = ℓ`,
  `r' = r`, `|ba| = ℓ`, `x_{-ℓ} = u`.

Since the statements hold for every walk, they apply verbatim to the encoding walks of the cut
maps `m^L`, `m^R` (Lemma 2.19).  The proofs track the stack decomposition: at the first hit of
`L = -i` an `n1` step pushes a yellow dart on an all-yellow left stack (`lst_extend`), and at the
first hit of `R = -j` an `n2` step pushes a purple half edge on an all-purple right stack
(`rst_extend_purple`); later steps never touch these darts.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Internal.Lemma218

/-- Extending a walk whose left stack is all yellow: the old left stack stays at the bottom. -/
theorem lst_extend (pre zs : List Step)
    (hy : ∀ d ∈ (MullinTriangulation.ofWalk pre).lst, (MullinTriangulation.ofWalk pre).dcol d = .yellow) :
    ∃ B, (MullinTriangulation.ofWalk (pre ++ zs)).lst = B ++ (MullinTriangulation.ofWalk pre).lst := by
  induction zs using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton zs x ih =>
    obtain ⟨B, hB⟩ := ih
    have hs := ofWalk_wf (pre ++ zs)
    rw [← List.append_assoc, ofWalk_append_singleton]
    generalize (pre ++ zs).length + 1 = j
    rcases step_cases (MullinTriangulation.ofWalk (pre ++ zs)) j x with
      ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, p, rest, hl, hp, h⟩ | ⟨-, -, h⟩ | ⟨-, q, rest, hr, hq, h⟩ | ⟨-, -, h⟩
    · rw [h]; exact ⟨2 * (MullinTriangulation.ofWalk (pre ++ zs)).edges.length :: B, by simp [MullinTriangulation.pushL, hB]⟩
    · rw [h]; exact ⟨B, by simp [MullinTriangulation.pushR, hB]⟩
    · rw [h]
      rw [hB] at hl
      cases B with
      | nil =>
        exfalso
        simp only [List.nil_append] at hl
        have hpm : p ∈ (MullinTriangulation.ofWalk pre).lst := by rw [hl]; exact List.mem_cons_self
        have h1 := ofWalk_ext_dcol pre zs ((ofWalk_wf pre).lst_lt p hpm)
        have h2 := hy p hpm
        rw [h1, h2] at hp
        cases hp
      | cons b B' =>
        simp only [List.cons_append, List.cons.injEq] at hl
        exact ⟨B', by simp [MullinTriangulation.popL, hl.2]⟩
    · rw [h]; exact ⟨2 * (MullinTriangulation.ofWalk (pre ++ zs)).edges.length :: B, by simp [MullinTriangulation.pushL, hB]⟩
    · rw [h]; exact ⟨B, by simp [MullinTriangulation.popR, hB]⟩
    · rw [h]; exact ⟨B, by simp [MullinTriangulation.pushR, hB]⟩


/-- An `n1` step on an all-yellow left stack pushes a yellow dart. -/
theorem step_n1_yellow (q : List Step)
    (hy : ∀ d ∈ (MullinTriangulation.ofWalk q).lst, (MullinTriangulation.ofWalk q).dcol d = .yellow) :
    MullinTriangulation.ofWalk (q ++ [Step.n1]) =
      (MullinTriangulation.ofWalk q).pushL (q.length + 1) .yellow := by
  rw [ofWalk_append_singleton]
  rcases step_cases (MullinTriangulation.ofWalk q) (q.length + 1) .n1 with
    ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, p, rest, hl, hp, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · cases h
  · cases h
  · exfalso
    have := hy p (by rw [hl]; exact List.mem_cons_self)
    rw [this] at hp; cases hp
  · exact h
  · cases h
  · cases h

/-- **Left vertex dictionary, walk level.**  If `q` has an all-yellow left stack, then in every
extension `(q ++ [n1]) ++ zs` the new left-stack dart `2k` (`k` the number of edges of `ofWalk q`)
lies directly above the old left stack, its head is the new vertex `|vred|`, and that vertex is
the active vertex `u` right after the `n1` step. -/
theorem n1_yellow_facts (q zs : List Step)
    (hy : ∀ d ∈ (MullinTriangulation.ofWalk q).lst, (MullinTriangulation.ofWalk q).dcol d = .yellow) :
    (MullinTriangulation.ofWalk (q ++ [Step.n1])).u = (MullinTriangulation.ofWalk q).vred.length ∧
    (∃ B, (MullinTriangulation.ofWalk ((q ++ [Step.n1]) ++ zs)).lst =
      B ++ (2 * (MullinTriangulation.ofWalk q).edges.length :: (MullinTriangulation.ofWalk q).lst)) ∧
    (MullinTriangulation.ofWalk ((q ++ [Step.n1]) ++ zs)).dhead
      (2 * (MullinTriangulation.ofWalk q).edges.length) = (MullinTriangulation.ofWalk q).vred.length ∧
    (MullinTriangulation.ofWalk ((q ++ [Step.n1]) ++ zs)).dtail
      (2 * (MullinTriangulation.ofWalk q).edges.length) = (MullinTriangulation.ofWalk q).u := by
  set s := MullinTriangulation.ofWalk q with hs
  have hp := step_n1_yellow q hy
  have ho := pushL_appendOnly s (q.length + 1) .yellow
  have n0 := new_dart0 s (s.pushL (q.length + 1) .yellow) ⟨.yellow, s.dtail s.act, s.vred.length, q.length + 1⟩
    [⟨.green, s.vred.length, s.dhead s.act, q.length + 1⟩] rfl
  have n1 := new_dart1 s (s.pushL (q.length + 1) .yellow) ⟨.yellow, s.dtail s.act, s.vred.length, q.length + 1⟩
    ⟨.green, s.vred.length, s.dhead s.act, q.length + 1⟩ [] rfl
  obtain ⟨E, Ts, hE, -⟩ := ofWalk_ext (q ++ [Step.n1]) zs
  rw [hp] at hE ⊢
  have hlt : 2 * s.edges.length < 2 * (s.pushL (q.length + 1) .yellow).edges.length := by
    have : (s.pushL (q.length + 1) .yellow).edges.length = s.edges.length + 2 := by
      simp [MullinTriangulation.pushL]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (s.pushL (q.length + 1) .yellow).dtail (2 * (s.edges.length + 1)) = _
    rw [show 2 * (s.edges.length + 1) = 2 * s.edges.length + 2 by omega]
    exact n1.2.1
  · obtain ⟨B, hB⟩ := lst_extend (q ++ [Step.n1]) zs (by
      rw [hp]
      intro d hd
      have hd' : d = 2 * s.edges.length ∨ d ∈ s.lst := by
        simpa [MullinTriangulation.pushL] using hd
      rcases hd' with rfl | hd'
      · exact n0.1
      · rw [ho.dcol_old ((ofWalk_wf q).lst_lt d hd')]; exact hy d hd')
    rw [hp] at hB
    exact ⟨B, hB⟩
  · rw [dhead_ext hE hlt]; exact n0.2.2.1
  · rw [dtail_ext hE hlt]; exact n0.2.1


/-! ### The first hit of `-i` by `L` -/

theorem lHit_decomp (w : List Step) {i : ℕ} (hi1 : 1 ≤ i) (hi : (i : ℤ) ≤ -walkMinL w) :
    ∃ q zs : List Step, w = (q ++ [Step.n1]) ++ zs ∧ lHit w i = q.length + 1 ∧
      Lpos q q.length = -((i : ℤ) - 1) ∧ walkMinL q = -((i : ℤ) - 1) := by
  classical
  have hex : ∃ t, t < w.length + 1 ∧ Lpos w t ≤ -(i : ℤ) := by
    obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (w.length + 1))
      ⟨0, by simp⟩ (fun j => (listWalkAt w j).1)
    exact ⟨t, Finset.mem_range.1 ht, by unfold Lpos; unfold walkMinL at hi; omega⟩
  set n := Nat.find hex with hn
  have hn1 : n < w.length + 1 ∧ Lpos w n ≤ -(i : ℤ) := Nat.find_spec hex
  have hnmin : ∀ t < n, ¬ Lpos w t ≤ -(i : ℤ) := fun t ht h =>
    Nat.find_min hex ht ⟨by omega, h⟩
  have hn0 : n ≠ 0 := by
    intro h0
    have := hn1.2
    rw [h0, Lpos_zero] at this
    omega
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmlen : m < w.length := by omega
  have hwm : w[m]? = some w[m] := List.getElem?_eq_getElem hmlen
  have hsucc := Lpos_succ w hwm
  have hlow := hnmin m (by omega)
  have hstep : (w[m]).vec.1 = -1 ∧ w[m] = Step.n1 := by
    have h1 := hn1.2
    rw [hm, hsucc] at h1
    have h2 : (w[m]).vec.1 ≥ -1 := by
      generalize w[m] = y; cases y <;> simp [Step.vec]
    have h3 : (w[m]).vec.1 = -1 := by omega
    refine ⟨h3, ?_⟩
    generalize w[m] = y at h3; cases y <;> simp [Step.vec] at h3 ⊢
  have hmain : Lpos w (m + 1) = -(i : ℤ) := by
    have h1 := hn1.2
    rw [hm] at h1
    omega
  have hq : Lpos (w.take m) m = -((i : ℤ) - 1) := by
    rw [Lpos_take w (le_refl m)]
    rw [hsucc, hstep.1] at hmain
    omega
  have hl : (w.take m).length = m := by simp; omega
  refine ⟨w.take m, w.drop (m + 1), ?_, ?_, ?_, ?_⟩
  · rw [← hstep.2, ← List.take_succ_eq_append_getElem hmlen, List.take_append_drop]
  · rw [hl]
    unfold lHit
    have := head?_filter_range (fun n' => ((walkPos (w.take n')).getLastD (0, 0)).1 = -(i : ℤ))
      (m + 1) (w.length + 1) (by omega) hmain (fun j hj hj' => hnmin j (by omega) (le_of_eq hj'))
    rw [List.headD_eq_head?_getD, this]; rfl
  · rw [hl]; exact hq
  · unfold walkMinL
    refine le_antisymm ?_ ?_
    · have hmem : m ∈ Finset.range ((w.take m).length + 1) := by rw [hl]; simp
      have := Finset.inf'_le (fun j => (listWalkAt (w.take m) j).1) hmem
      have hq' : Lpos (w.take m) m = -((i : ℤ) - 1) := hq
      unfold Lpos at hq'
      omega
    · refine Finset.le_inf' _ _ fun j hj => ?_
      have hjm : j ≤ m := by rw [hl] at hj; simp at hj; omega
      have h1 := hnmin j (by omega)
      have h2 : Lpos (w.take m) j = Lpos w j := Lpos_take w hjm
      unfold Lpos at h2 h1
      omega


theorem rHit_decomp (w : List Step) {i : ℕ} (hi1 : 1 ≤ i) (hi : (i : ℤ) ≤ -walkMinR w) :
    ∃ q zs : List Step, w = (q ++ [Step.n2]) ++ zs ∧ rHit w i = q.length + 1 ∧
      Rw q q.length = -((i : ℤ) - 1) ∧ walkMinR q = -((i : ℤ) - 1) := by
  classical
  have hex : ∃ t, t < w.length + 1 ∧ Rw w t ≤ -(i : ℤ) := by
    obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (w.length + 1))
      ⟨0, by simp⟩ (fun j => (listWalkAt w j).2)
    exact ⟨t, Finset.mem_range.1 ht, by unfold Rw; unfold walkMinR at hi; omega⟩
  set n := Nat.find hex with hn
  have hn1 : n < w.length + 1 ∧ Rw w n ≤ -(i : ℤ) := Nat.find_spec hex
  have hnmin : ∀ t < n, ¬ Rw w t ≤ -(i : ℤ) := fun t ht h =>
    Nat.find_min hex ht ⟨by omega, h⟩
  have hn0 : n ≠ 0 := by
    intro h0
    have := hn1.2
    rw [h0, Rw_zero] at this
    omega
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmlen : m < w.length := by omega
  have hwm : w[m]? = some w[m] := List.getElem?_eq_getElem hmlen
  have hsucc := Rw_succ w hwm
  have hlow := hnmin m (by omega)
  have hstep : (w[m]).vec.2 = -1 ∧ w[m] = Step.n2 := by
    have h1 := hn1.2
    rw [hm, hsucc] at h1
    have h2 : (w[m]).vec.2 ≥ -1 := by
      generalize w[m] = y; cases y <;> simp [Step.vec]
    have h3 : (w[m]).vec.2 = -1 := by omega
    refine ⟨h3, ?_⟩
    generalize w[m] = y at h3; cases y <;> simp [Step.vec] at h3 ⊢
  have hmain : Rw w (m + 1) = -(i : ℤ) := by
    have h1 := hn1.2
    rw [hm] at h1
    omega
  have hq : Rw (w.take m) m = -((i : ℤ) - 1) := by
    rw [Rw_take w (le_refl m)]
    rw [hsucc, hstep.1] at hmain
    omega
  have hl : (w.take m).length = m := by simp; omega
  refine ⟨w.take m, w.drop (m + 1), ?_, ?_, ?_, ?_⟩
  · rw [← hstep.2, ← List.take_succ_eq_append_getElem hmlen, List.take_append_drop]
  · rw [hl]
    unfold rHit
    have := head?_filter_range (fun n' => ((walkPos (w.take n')).getLastD (0, 0)).2 = -(i : ℤ))
      (m + 1) (w.length + 1) (by omega) hmain (fun j hj hj' => hnmin j (by omega) (le_of_eq hj'))
    rw [List.headD_eq_head?_getD, this]; rfl
  · rw [hl]; exact hq
  · unfold walkMinR
    refine le_antisymm ?_ ?_
    · have hmem : m ∈ Finset.range ((w.take m).length + 1) := by rw [hl]; simp
      have := Finset.inf'_le (fun j => (listWalkAt (w.take m) j).2) hmem
      have hq' : Rw (w.take m) m = -((i : ℤ) - 1) := hq
      unfold Rw at hq'
      omega
    · refine Finset.le_inf' _ _ fun j hj => ?_
      have hjm : j ≤ m := by rw [hl] at hj; simp at hj; omega
      have h1 := hnmin j (by omega)
      have h2 : Rw (w.take m) j = Rw w j := Rw_take w hjm
      unfold Rw at h2 h1
      omega


theorem lst_yellow_of (q : List Step) {i : ℕ} (hL : Lpos q q.length = -((i : ℤ) - 1))
    (hm : walkMinL q = -((i : ℤ) - 1)) :
    (∀ d ∈ (MullinTriangulation.ofWalk q).lst, (MullinTriangulation.ofWalk q).dcol d = .yellow) ∧
      (MullinTriangulation.ofWalk q).lst.length + 1 = i := by
  obtain ⟨c, d, hmap, hc, hd⟩ := ofWalk_lst_inv q
  have hL' : (listWalkAt q q.length).1 = -((i : ℤ) - 1) := hL
  have hc0 : c = 0 := by omega
  subst hc0
  simp only [List.replicate_zero, List.nil_append] at hmap
  refine ⟨fun d' hd' => ?_, ?_⟩
  · have : (MullinTriangulation.ofWalk q).dcol d' ∈ List.replicate d EdgeColor.yellow := by
      rw [← hmap]; exact List.mem_map_of_mem hd'
    exact List.eq_of_mem_replicate this
  · have := congrArg List.length hmap
    simp only [List.length_map, List.length_replicate] at this
    omega

theorem rst_purple_of (q : List Step) {i : ℕ} (hL : Rw q q.length = -((i : ℤ) - 1))
    (hm : walkMinR q = -((i : ℤ) - 1)) :
    (∀ d ∈ (MullinTriangulation.ofWalk q).rst, (MullinTriangulation.ofWalk q).dcol d = .purple) ∧
      (MullinTriangulation.ofWalk q).rst.length + 1 = i := by
  obtain ⟨c, d, hmap, hc, hd⟩ := ofWalk_rst_inv q
  have hL' : (listWalkAt q q.length).2 = -((i : ℤ) - 1) := hL
  have hc0 : c = 0 := by omega
  subst hc0
  simp only [List.replicate_zero, List.nil_append] at hmap
  refine ⟨fun d' hd' => ?_, ?_⟩
  · have : (MullinTriangulation.ofWalk q).dcol d' ∈ List.replicate d EdgeColor.purple := by
      rw [← hmap]; exact List.mem_map_of_mem hd'
    exact List.eq_of_mem_replicate this
  · have := congrArg List.length hmap
    simp only [List.length_map, List.length_replicate] at this
    omega

/-- **Left boundary vertices, `headM` form.**  For every walk `w` and `1 ≤ i ≤ -min L`, the
stage vertex `x_{-i}` is the head of the `(i-1)`-st dart of `ba` (counted from the start of `ba`,
i.e. from `x¹` along the yellow arc). -/
theorem xStage_neg_eq_headM (w : List Step) {i : ℕ} (hi1 : 1 ≤ i) (hi : (i : ℤ) ≤ -walkMinL w) :
    ∃ d, (MullinTriangulation.ofWalk w).toData.baSeg[i - 1]? = some (Sum.inl d) ∧
      xStage w (-(i : ℤ)) = (MullinTriangulation.ofWalk w).headM (Sum.inl d) := by
  obtain ⟨q, zs, hw, hl, hL, hm⟩ := lHit_decomp w hi1 hi
  obtain ⟨hy, hlen⟩ := lst_yellow_of q hL hm
  obtain ⟨hu, ⟨B, hB⟩, hh, -⟩ := n1_yellow_facts q zs hy
  have hxs : xStage w (-(i : ℤ)) = (MullinTriangulation.ofWalk (q ++ [Step.n1])).u := by
    unfold xStage
    have hc : -(i : ℤ) ≤ 0 := by omega
    simp only [hc, ↓reduceIte]
    rw [show (-(i : ℤ)).natAbs = i by simp, hl]
    congr 2
    rw [hw]
    exact List.take_left' (by simp)
  subst hw
  refine ⟨2 * (MullinTriangulation.ofWalk q).edges.length, ?_, ?_⟩
  · rw [ofWalk_baSeg, hB]
    have hi' : i - 1 = (MullinTriangulation.ofWalk q).lst.length := by omega
    rw [hi']
    simp [List.reverse_append]
  · rw [hxs, hu]
    unfold MullinTriangulation.headM MullinTriangulation.alp MullinTriangulation.tailM
    simp only
    rw [← hh]; rfl


/-! ### The left boundary cycle -/

/-- The list of darts `1, lst.reverse, act` of the boundary, from `λ₀` to the active edge. -/
def leftBdryDarts (s : MullinTriangulation) : List ℕ := 1 :: (s.lst.reverse ++ [s.act])

/-- The `i`-th vertex of the left boundary of `s`, from `x¹ = u_0` along the left arc to `u`. -/
def leftBdryVert (s : MullinTriangulation) (i : ℕ) : ℕ :=
  s.dtail ((s.lst.reverse ++ [s.act]).getD i 0)

theorem leftBdryDarts_chain {s : MullinTriangulation} (hs : WF s) {i : ℕ} {a b : ℕ}
    (ha : (leftBdryDarts s)[i]? = some a) (hb : (leftBdryDarts s)[i + 1]? = some b) :
    s.dhead a = s.dtail b := by
  have h : List.IsChain (fun x y => s.dhead x = s.dtail y) (leftBdryDarts s) := by
    have e : leftBdryDarts s = (s.act :: (s.lst ++ [1])).reverse := by simp [leftBdryDarts]
    rw [e]; exact List.isChain_reverse.2 hs.lchain
  rw [List.isChain_iff_getElem] at h
  have hi : i + 1 < (leftBdryDarts s).length := (List.getElem?_eq_some_iff.1 hb).1
  have := h i hi
  rw [List.getElem?_eq_getElem (by omega)] at ha
  rw [List.getElem?_eq_getElem hi] at hb
  cases ha; cases hb
  exact this


theorem leftBdryDarts_nodup {s : MullinTriangulation} (hs : WF s) : ((leftBdryDarts s).map s.dtail).Nodup := by
  have h := hs.bdry_vert_nodup
  have e : s.bdry = leftBdryDarts s ++ s.rst := by simp [MullinTriangulation.bdry, leftBdryDarts]
  rw [e, List.map_append] at h
  exact (List.nodup_append.1 h).1

theorem dhead_one_of_wf {s : MullinTriangulation} (hs : WF s) : s.dhead 1 = 0 := by
  have h := hs.edge0
  have h' : s.edges[0]! = ⟨.green, 0, 1, 0⟩ := by
    rw [getElem!_pos s.edges 0 (by simpa using (List.getElem?_eq_some_iff.1 h).1)]
    exact Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.1 h).1).symm.trans h)
  simp [MullinTriangulation.dhead, MullinTriangulation.dtail, dartRev, h']

theorem xStage_zero_eq (w : List Step) : xStage w 0 = 0 := by
  unfold xStage
  simp only [le_refl, ↓reduceIte, Int.natAbs_zero]
  have : lHit w 0 = 0 := by
    unfold lHit
    have := head?_filter_range (fun n' => ((walkPos (w.take n')).getLastD (0, 0)).1 = -((0 : ℕ) : ℤ))
      0 (w.length + 1) (by omega) (by simp [walkPos]) (fun j hj => absurd hj (by omega))
    rw [List.headD_eq_head?_getD, this]; rfl
  rw [this, List.take_zero]; rfl


theorem leftBdryDarts_getElem?_succ (s : MullinTriangulation) {i : ℕ}
    (hi : i < (s.lst.reverse ++ [s.act]).length) :
    (leftBdryDarts s)[i + 1]? = some ((s.lst.reverse ++ [s.act]).getD i 0) := by
  simp only [leftBdryDarts, List.getElem?_cons_succ]
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem?_eq_getElem hi

/-- **Left boundary vertices.**  For every walk `w` and `0 ≤ i ≤ -min L`, the stage vertex
`x_{-i}` is the `i`-th vertex `leftBdryVert` of the left boundary: the tail of the `i`-th dart of
`lst.reverse ++ [act]`. -/
theorem xStage_neg_eq_leftBdryVert (w : List Step) {i : ℕ} (hi : (i : ℤ) ≤ -walkMinL w) :
    xStage w (-(i : ℤ)) = leftBdryVert (MullinTriangulation.ofWalk w) i := by
  have hs := ofWalk_wf w
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · simp only [Nat.cast_zero, neg_zero]
    rw [xStage_zero_eq]
    have h := leftBdryDarts_chain hs (i := 0) (a := 1) rfl
      (leftBdryDarts_getElem?_succ (MullinTriangulation.ofWalk w) (i := 0) (by simp))
    rw [dhead_one_of_wf hs] at h
    exact h
  · obtain ⟨d, hd, hx⟩ := xStage_neg_eq_headM w hi1 hi
    rw [hx]
    rw [ofWalk_baSeg] at hd
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hd
    obtain ⟨d', hd', hdd⟩ := hd
    cases hdd
    have hlt : i - 1 < (MullinTriangulation.ofWalk w).lst.reverse.length := (List.getElem?_eq_some_iff.1 hd').1
    have hlt' : i < ((MullinTriangulation.ofWalk w).lst.reverse ++ [(MullinTriangulation.ofWalk w).act]).length := by
      simp at hlt ⊢; omega
    have h := leftBdryDarts_chain hs (i := i) (a := d) ?_ (leftBdryDarts_getElem?_succ (MullinTriangulation.ofWalk w) hlt')
    · exact h
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      simp only [leftBdryDarts, List.getElem?_cons_succ]
      simp only [Nat.add_sub_cancel] at hd'
      rw [List.getElem?_append_left (by simpa using hlt)]; exact hd'


/-! ### The right side -/

/-- Extending a walk whose right stack is all purple: the old right stack stays at the bottom and
its half edges, with their tails, are unchanged. -/
theorem rst_extend_purple (pre zs : List Step)
    (hy : ∀ d ∈ (MullinTriangulation.ofWalk pre).rst, (MullinTriangulation.ofWalk pre).dcol d = .purple) :
    ∃ B, (MullinTriangulation.ofWalk (pre ++ zs)).rst = B ++ (MullinTriangulation.ofWalk pre).rst ∧
      ∀ q ∈ (MullinTriangulation.ofWalk pre).rst,
        (MullinTriangulation.ofWalk (pre ++ zs)).dcol q = (MullinTriangulation.ofWalk pre).dcol q ∧
        hOf (MullinTriangulation.ofWalk (pre ++ zs)) q = hOf (MullinTriangulation.ofWalk pre) q ∧
        (MullinTriangulation.ofWalk (pre ++ zs)).tailM (hOf (MullinTriangulation.ofWalk (pre ++ zs)) q) =
          (MullinTriangulation.ofWalk pre).tailM (hOf (MullinTriangulation.ofWalk pre) q) := by
  induction zs using List.reverseRecOn with
  | nil => exact ⟨[], by simp, fun q _ => by simp⟩
  | append_singleton zs x ih =>
    obtain ⟨B, hB, hF⟩ := ih
    have hs := ofWalk_wf (pre ++ zs)
    rw [← List.append_assoc, ofWalk_append_singleton]
    generalize (pre ++ zs).length + 1 = j
    have key : ∀ {new : List TEdge} {T : TTri} {s' : MullinTriangulation},
        AppendOnly (MullinTriangulation.ofWalk (pre ++ zs)) s' new T →
        ∀ q ∈ (MullinTriangulation.ofWalk pre).rst,
          s'.dcol q = (MullinTriangulation.ofWalk pre).dcol q ∧
          hOf s' q = hOf (MullinTriangulation.ofWalk pre) q ∧
          s'.tailM (hOf s' q) = (MullinTriangulation.ofWalk pre).tailM (hOf (MullinTriangulation.ofWalk pre) q) := by
      intro new T s' ho q hq
      obtain ⟨h1, h2, h3⟩ := hF q hq
      have hqs : q ∈ (MullinTriangulation.ofWalk (pre ++ zs)).rst := by rw [hB]; exact List.mem_append_right _ hq
      obtain ⟨c1, c2, c3⟩ := rst_old_facts hs ho hqs (hOf_mem_mdarts (pre ++ zs) hqs)
      exact ⟨c1.trans h1, c2.trans h2, c3.trans h3⟩
    rcases step_cases (MullinTriangulation.ofWalk (pre ++ zs)) j x with
      ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, p, rest, hl, hp, h⟩ | ⟨-, -, h⟩ | ⟨-, q, rest, hr, hq, h⟩ | ⟨-, -, h⟩
    · rw [h]
      exact ⟨B, by simp [MullinTriangulation.pushL, hB], key (pushL_appendOnly _ j .red)⟩
    · rw [h]
      exact ⟨2 * (MullinTriangulation.ofWalk (pre ++ zs)).edges.length :: B,
        by simp [MullinTriangulation.pushR, hB], key (pushR_appendOnly _ j .blue)⟩
    · rw [h]
      exact ⟨B, by simp [MullinTriangulation.popL, hB], key (popL_appendOnly _ j p rest)⟩
    · rw [h]
      exact ⟨B, by simp [MullinTriangulation.pushL, hB], key (pushL_appendOnly _ j .yellow)⟩
    · rw [h]
      rw [hB] at hr
      cases B with
      | nil =>
        exfalso
        simp only [List.nil_append] at hr
        have hqm : q ∈ (MullinTriangulation.ofWalk pre).rst := by rw [hr]; exact List.mem_cons_self
        have := (hF q hqm).1
        rw [(hy q hqm)] at this
        rw [this] at hq; cases hq
      | cons b B' =>
        simp only [List.cons_append, List.cons.injEq] at hr
        exact ⟨B', by simp [MullinTriangulation.popR, hr.2], key (popR_appendOnly _ j q rest)⟩
    · rw [h]
      exact ⟨2 * (MullinTriangulation.ofWalk (pre ++ zs)).edges.length :: B,
        by simp [MullinTriangulation.pushR, hB], key (pushR_appendOnly _ j .purple)⟩

/-- An `n2` step on an all-purple right stack pushes a purple dart. -/
theorem step_n2_purple (q : List Step)
    (hy : ∀ d ∈ (MullinTriangulation.ofWalk q).rst, (MullinTriangulation.ofWalk q).dcol d = .purple) :
    MullinTriangulation.ofWalk (q ++ [Step.n2]) =
      (MullinTriangulation.ofWalk q).pushR (q.length + 1) .purple := by
  rw [ofWalk_append_singleton]
  rcases step_cases (MullinTriangulation.ofWalk q) (q.length + 1) .n2 with
    ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, p, rest, hl, hp, -⟩ | ⟨-, -, h⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · exfalso
    have := hy p (by rw [hl]; exact List.mem_cons_self)
    rw [this] at hp; cases hp
  · exact h

theorem purple_suffix_of_append_eq {α : Type} {c : α → EdgeColor} {B' P B S : List α}
    (h : B' ++ P = B ++ S) (hB' : ∀ x ∈ B', c x = .blue) (hS : ∀ x ∈ S, c x = .purple) :
    ∃ B2, P = B2 ++ S := by
  rcases List.append_eq_append_iff.1 h with ⟨a', -, hP'⟩ | ⟨c', hB'', hS'⟩
  · exact ⟨a', hP'⟩
  · cases c' with
    | nil => exact ⟨[], by simpa using hS'.symm⟩
    | cons x xs =>
      exfalso
      have h1 : c x = .blue := hB' x (by rw [hB'']; simp)
      have h2 : c x = .purple := hS x (by rw [hS']; simp)
      rw [h1] at h2; cases h2

/-- **Right boundary vertices.**  For every walk `w` and `1 ≤ j ≤ -min R`, the stage vertex `x_j`
is the tail of the `(j-1)`-st half edge of the lower-right boundary read from its end (`v_0`
side, i.e. the half edge of the `j`-th unmatched `n2` step). -/
theorem xStage_pos_eq_tailM (w : List Step) {j : ℕ} (hj1 : 1 ≤ j) (hj : (j : ℤ) ≤ -walkMinR w) :
    ∃ x, (MullinTriangulation.ofWalk w).toData.lowerRight.reverse[j - 1]? = some x ∧
      xStage w (j : ℤ) = (MullinTriangulation.ofWalk w).tailM x := by
  obtain ⟨q, zs, hw, hl, hR, hm⟩ := rHit_decomp w hj1 hj
  obtain ⟨hy, hlen⟩ := rst_purple_of q hR hm
  set s := MullinTriangulation.ofWalk q with hs
  have hp := step_n2_purple q hy
  have ho := pushR_appendOnly s (q.length + 1) .purple
  have hj' : q.length + 1 = s.tris.length + 1 := by rw [hs, tris_length_ofWalk]
  obtain ⟨hnr, hncol, hntail⟩ := pushR_new_rst (ofWalk_wf q) hj' .purple
  have n1 := new_dart1 s (s.pushR (q.length + 1) .purple) ⟨.purple, s.vred.length, s.dhead s.act, q.length + 1⟩
    ⟨.green, s.dtail s.act, s.vred.length, q.length + 1⟩ [] rfl
  have hu : (MullinTriangulation.ofWalk (q ++ [Step.n2])).u = s.u := by
    rw [hp]
    change (s.pushR (q.length + 1) .purple).dtail (2 * (s.edges.length + 1)) = _
    rw [show 2 * (s.edges.length + 1) = 2 * s.edges.length + 2 by omega]
    exact n1.2.1
  have hxs : xStage w (j : ℤ) = (MullinTriangulation.ofWalk (q ++ [Step.n2])).u := by
    unfold xStage
    have hc : ¬ (j : ℤ) ≤ 0 := by omega
    simp only [hc, ↓reduceIte]
    rw [show ((j : ℤ)).natAbs = j by simp, hl]
    congr 2
    rw [hw]
    exact List.take_left' (by simp)
  have hpy : ∀ d ∈ (MullinTriangulation.ofWalk (q ++ [Step.n2])).rst,
      (MullinTriangulation.ofWalk (q ++ [Step.n2])).dcol d = .purple := by
    rw [hp]
    intro d hd
    have hd' : d = 2 * s.edges.length ∨ d ∈ s.rst := by simpa [MullinTriangulation.pushR] using hd
    rcases hd' with rfl | hd'
    · exact hncol
    · rw [ho.dcol_old ((ofWalk_wf q).rst_lt d hd')]; exact hy d hd'
  obtain ⟨B, hB, hF⟩ := rst_extend_purple (q ++ [Step.n2]) zs hpy
  have hrp : (MullinTriangulation.ofWalk (q ++ [Step.n2])).rst = 2 * s.edges.length :: s.rst := by
    rw [hp]; exact hnr
  subst hw
  have hne : ((q ++ [Step.n2]) ++ zs) ≠ [] := by simp
  obtain ⟨B', P, hBP, hB'c, hPc⟩ := rst_decomp ((q ++ [Step.n2]) ++ zs)
  obtain ⟨-, hLR⟩ := right_arcs hne hBP hB'c hPc
  have hSp : ∀ x ∈ (MullinTriangulation.ofWalk (q ++ [Step.n2])).rst,
      (MullinTriangulation.ofWalk ((q ++ [Step.n2]) ++ zs)).dcol x = .purple := fun x hx =>
    ((hF x hx).1).trans (hpy x hx)
  obtain ⟨B2, hB2⟩ := purple_suffix_of_append_eq (c := (MullinTriangulation.ofWalk ((q ++ [Step.n2]) ++ zs)).dcol)
    (hBP.symm.trans hB) hB'c hSp
  have hmem : 2 * s.edges.length ∈ (MullinTriangulation.ofWalk (q ++ [Step.n2])).rst := by
    rw [hrp]; exact List.mem_cons_self
  obtain ⟨-, -, hF3⟩ := hF _ hmem
  refine ⟨hOf (MullinTriangulation.ofWalk ((q ++ [Step.n2]) ++ zs)) (2 * s.edges.length), ?_, ?_⟩
  · rw [hLR, hB2, hrp]
    have hj1' : j - 1 = s.rst.length := by omega
    rw [hj1']
    simp [List.reverse_append]
  · rw [hxs, hu, hF3, hp, hntail]

/-! ### Consequences -/

theorem neg_walkMinL_le_length_lst (w : List Step) :
    (-walkMinL w).toNat ≤ (MullinTriangulation.ofWalk w).lst.length := by
  obtain ⟨c, d, hmap, hc, hd⟩ := ofWalk_lst_inv w
  have := congrArg List.length hmap
  simp only [List.length_map, List.length_append, List.length_replicate] at this
  omega

/-- The `i`-th vertices of the left boundary are pairwise distinct for `i ≤ |lst|`. -/
theorem leftBdryVert_injOn {s : MullinTriangulation} (hs : WF s) {i j : ℕ} (hi : i ≤ s.lst.length)
    (hj : j ≤ s.lst.length) (h : leftBdryVert s i = leftBdryVert s j) : i = j := by
  have hnd := leftBdryDarts_nodup hs
  have hlen : (leftBdryDarts s).length = s.lst.length + 2 := by simp [leftBdryDarts]
  have hi' : i < (s.lst.reverse ++ [s.act]).length := by simp; omega
  have hj' : j < (s.lst.reverse ++ [s.act]).length := by simp; omega
  have e1 := leftBdryDarts_getElem?_succ s hi'
  have e2 := leftBdryDarts_getElem?_succ s hj'
  have h1 : ((leftBdryDarts s).map s.dtail)[i + 1]? = some (leftBdryVert s i) := by
    rw [List.getElem?_map, e1]; rfl
  have h2 : ((leftBdryDarts s).map s.dtail)[j + 1]? = some (leftBdryVert s j) := by
    rw [List.getElem?_map, e2]; rfl
  have := (List.Nodup.getElem?_inj (i := i + 1) (j := j + 1) (xs := (leftBdryDarts s).map s.dtail)
    (by simp [hlen]; omega) hnd).1 (by rw [h1, h2, h])
  omega

/-- **Left boundary vertices are pairwise distinct**: `x_{-i}`, `0 ≤ i ≤ -min L`, are distinct. -/
theorem xStage_neg_injOn (w : List Step) {i j : ℕ} (hi : (i : ℤ) ≤ -walkMinL w)
    (hj : (j : ℤ) ≤ -walkMinL w) (h : xStage w (-(i : ℤ)) = xStage w (-(j : ℤ))) : i = j := by
  rw [xStage_neg_eq_leftBdryVert w hi, xStage_neg_eq_leftBdryVert w hj] at h
  have := neg_walkMinL_le_length_lst w
  exact leftBdryVert_injOn (ofWalk_wf w) (by omega) (by omega) h

/-- **Left boundary vertices, `tailM` form.**  For `0 ≤ i ≤ -min L` with `i < |ba|`, `x_{-i}` is the
tail of the `i`-th dart of `ba` (from the start of `ba`). -/
theorem xStage_neg_eq_tailM (w : List Step) {i : ℕ} (hi : (i : ℤ) ≤ -walkMinL w)
    (hlt : i < (MullinTriangulation.ofWalk w).toData.baSeg.length) :
    ∃ d, (MullinTriangulation.ofWalk w).toData.baSeg[i]? = some (Sum.inl d) ∧
      xStage w (-(i : ℤ)) = (MullinTriangulation.ofWalk w).tailM (Sum.inl d) := by
  rw [xStage_neg_eq_leftBdryVert w hi]
  rw [ofWalk_baSeg] at hlt ⊢
  simp only [List.length_map, List.length_reverse] at hlt
  refine ⟨(MullinTriangulation.ofWalk w).lst.reverse[i]'(by simpa using hlt), ?_, ?_⟩
  · rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hlt)]; rfl
  · unfold leftBdryVert MullinTriangulation.tailM
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using hlt)]


/-! ### Walks in `A_{ℓ,r}` -/

/-- For `w ∈ A_{ℓ,r}` the final position is the simultaneous running minimum. -/
theorem walkMin_of_isA {ℓ r : ℕ} {w : List Step} (h : IsA ℓ r w) :
    walkMinL w = -(ℓ : ℤ) ∧ walkMinR w = -(r : ℤ) := by
  have h1 := (isA_prefixList_iff ℓ r w.length (extW w)).1 (by rw [prefixList_extW]; exact h)
  have e : ∀ j ≤ w.length, listWalkAt w j = walkAt (extW w) j := fun j hj => by
    have := listWalkAt_prefixList (extW w) hj
    rwa [prefixList_extW] at this
  refine ⟨?_, ?_⟩
  · have := (eq_walkMinL_iff w).2 (fun j hj => by
      rw [e _ le_rfl, e j hj, h1.1]; exact (h1.2 j hj).1)
    rw [← this, e _ le_rfl, h1.1]
  · have := (eq_walkMinR_iff w).2 (fun j hj => by
      rw [e _ le_rfl, e j hj, h1.1]; exact (h1.2 j hj).2)
    rw [← this, e _ le_rfl, h1.1]

/-- For `w ∈ A_{ℓ,r}` the left stack is `yellow^ℓ`, so `ba` has length `ℓ`. -/
theorem lst_length_of_isA {ℓ r : ℕ} {w : List Step} (h : IsA ℓ r w) :
    (MullinTriangulation.ofWalk w).lst.length = ℓ ∧
      ∀ d ∈ (MullinTriangulation.ofWalk w).lst, (MullinTriangulation.ofWalk w).dcol d = .yellow := by
  have hm := (walkMin_of_isA h).1
  have hL : (listWalkAt w w.length).1 = walkMinL w := by
    rw [hm]; have := h.1; unfold listWalkAt; rw [List.take_length, this]
  refine ⟨?_, (lst_all_yellow_iff w).2 hL⟩
  obtain ⟨c, d, hmap, hc, hd⟩ := ofWalk_lst_inv w
  have := congrArg List.length hmap
  simp only [List.length_map, List.length_append, List.length_replicate] at this
  omega


/-- The number of lower-right half edges of the Mullin map of a nonempty walk is `-min R`. -/
theorem lowerRight_length (w : List Step) (hw : w ≠ []) :
    (((MullinTriangulation.ofWalk w).toData.lowerRight.length : ℕ) : ℤ) = -walkMinR w := by
  obtain ⟨B', P, hBP, hB, hP⟩ := rst_decomp w
  obtain ⟨-, hLR⟩ := right_arcs hw hBP hB hP
  rw [hLR, List.length_map]
  have h2 := (lemma_2_3 w).2.1
  rw [hBP, List.filter_append, List.filter_eq_nil_iff.2 (fun q hq => by simp [hB q hq]),
    List.filter_eq_self.2 (fun q hq => by simp [hP q hq])] at h2
  simpa using h2

theorem leftBdryVert_length (s : MullinTriangulation) : leftBdryVert s s.lst.length = s.u := by
  unfold leftBdryVert MullinTriangulation.u
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

/-- **Left boundary of an `A`-walk.**  For `w ∈ A_{ℓ,r}`: `ba` has `ℓ` darts, and for `1 ≤ i ≤ ℓ` the
vertex `x_{-i}` is the head of the `(i-1)`-st dart of `ba` (`0`-indexed from `x¹`); for `i < ℓ` it
is the tail of the `i`-th dart; `x_{-ℓ} = u`; and `x_0, …, x_{-ℓ}` are pairwise distinct. -/
theorem stageBoundary_left_of_isA {ℓ r : ℕ} {w : List Step} (h : IsA ℓ r w) :
    (MullinTriangulation.ofWalk w).toData.baSeg.length = ℓ ∧
    (∀ i, 1 ≤ i → i ≤ ℓ → ∃ d, (MullinTriangulation.ofWalk w).toData.baSeg[i - 1]? = some (Sum.inl d) ∧
      xStage w (-(i : ℤ)) = (MullinTriangulation.ofWalk w).headM (Sum.inl d)) ∧
    (∀ i, i < ℓ → ∃ d, (MullinTriangulation.ofWalk w).toData.baSeg[i]? = some (Sum.inl d) ∧
      xStage w (-(i : ℤ)) = (MullinTriangulation.ofWalk w).tailM (Sum.inl d)) ∧
    xStage w (-(ℓ : ℤ)) = (MullinTriangulation.ofWalk w).u ∧
    (∀ i j, i ≤ ℓ → j ≤ ℓ → xStage w (-(i : ℤ)) = xStage w (-(j : ℤ)) → i = j) := by
  have hm := (walkMin_of_isA h).1
  have hlen := (lst_length_of_isA h).1
  have hbl : (MullinTriangulation.ofWalk w).toData.baSeg.length = ℓ := by
    rw [ofWalk_baSeg]; simpa using hlen
  refine ⟨hbl, fun i hi1 hi => ?_, fun i hi => ?_, ?_, fun i j hi hj hij => ?_⟩
  · exact xStage_neg_eq_headM w hi1 (by rw [hm]; omega)
  · exact xStage_neg_eq_tailM w (by rw [hm]; omega) (by omega)
  · rw [xStage_neg_eq_leftBdryVert w (by rw [hm]; omega), ← hlen, leftBdryVert_length]
  · exact xStage_neg_injOn w (by rw [hm]; omega) (by rw [hm]; omega) hij

/-- **Right boundary of an `A`-walk.**  For `w ∈ A_{ℓ,r}`: the lower-right boundary has `r` half edges
and for `1 ≤ j ≤ r` the vertex `x_j` is the tail of the half edge `∂_R m` number `r - j`
(`0`-indexed in the order of `lowerRight`, i.e. the `j`-th from its end). -/
theorem stageBoundary_right_of_isA {ℓ r : ℕ} {w : List Step} (h : IsA ℓ r w) :
    ∀ j, 1 ≤ j → j ≤ r → ∃ x, (MullinTriangulation.ofWalk w).toData.lowerRight[r - j]? = some x ∧
      xStage w (j : ℤ) = (MullinTriangulation.ofWalk w).tailM x := by
  intro j hj1 hj
  have hm := (walkMin_of_isA h).2
  obtain ⟨x, hx, hxs⟩ := xStage_pos_eq_tailM w hj1 (by rw [hm]; omega)
  have hne : w ≠ [] := by
    rintro rfl
    have := h.1
    simp [walkPos] at this
    omega
  have hl := lowerRight_length w hne
  rw [hm] at hl
  refine ⟨x, ?_, hxs⟩
  rw [List.getElem?_reverse (by omega)] at hx
  have : (MullinTriangulation.ofWalk w).toData.lowerRight.length - 1 - (j - 1) = r - j := by omega
  rwa [this] at hx

end DirectedUST.Internal
