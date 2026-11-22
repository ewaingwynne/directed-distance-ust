module

public import DirectedUST.Internal.Section4.ShiftRight

/-!
# Lemma 5.1, cases `e1`, `e2`, and the combined `lemma_5_1` (packet L51)

All statements are about the canonical Busemann function `busemannFn` (design `SEC45-design.md`
§2.7, item 1).  The cases `n1`, `n2` are `busemannFn_step_n1`, `busemannFn_step_n2` (`ShiftLeft`).

An `e1` or `e2` first step adds exactly one dart `e` to the map of the shifted walk: the red dart
`(0, 1)` resp. the black dart `(1, 1 + η')` (`window_darts_e1`, `window_darts_e2`); all other darts
lie in the window `E_{1,T}` and are those of the shifted map (`path_down_win`).  Distances, not
geodesics, are used (S4-P3):

* `sdp_start_split`: from the vertex of the tail class of `e`, the distance to the apex is
  `min (d', 1 + d'(head e, ·))` (a path either lies in the window or ends with a window path after
  its last use of `e`);
* `sdp_drop_apex_start`: from a cut time or purple time `1 + s`, `s ≥ 1` (the vertices `x_{±1}`),
  every dart of a shortest path starts after time `1` (Lemma 2.13, `lemma_2_13_start_le`), so `e` is
  avoided and the distance is the shifted one;
* `busemannFn_step_e1`, `busemannFn_step_e2`: the cases (5.5), (5.6), read at a common critical
  stage and normalised by `cutBase`; `lemma_5_1` collects the four cases; `fpm`, `gpm` are the pmfs
  (5.1) of the two increments.
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Mullin

open DirectedUST.Internal

/-- paths of the window walk are paths of the whole map, so distances only decrease -/
theorem sdp_uVtx_drop_le (xs : List Step) {c : ℕ} (hc : c ≤ xs.length) {s t : ℕ}
    (hs : s ≤ (xs.drop c).length) (ht : t ≤ (xs.drop c).length) :
    DirectedDistances.sdp (uVtx xs (c + s)) (uVtx xs (c + t)) ≤
      DirectedDistances.sdp (uVtx (xs.drop c) s) (uVtx (xs.drop c) t) := by
  have hlen : (xs.drop c).length = xs.length - c := List.length_drop
  refine le_iInf fun p => ?_
  obtain ⟨t0, ht0, hw, hq⟩ := path_up xs hc p s hs rfl (uVtx xs (c + s)) rfl
  obtain ⟨q, hq⟩ := hq (uVtx xs (c + t))
    ((uIdx_drop_iff' xs (by omega) (by omega)).1 hw)
  exact (DirectedDistances.sdp_le_length q).trans (by exact_mod_cast hq.le)

/-- a path either lies entirely in the window `c`, or ends with a path in the window that starts at
the head of a dart outside the window (and is strictly shorter) -/
theorem path_window_or_split (xs : List Step) (c : ℕ) {v w : MullinVertex xs}
    (p : Quiver.Path v w) :
    (∀ x ∈ pathDarts p, InWindow c xs.length x (tpair xs x)) ∨
    ∃ (z : MullinVertex xs) (r : Quiver.Path z w), r.length + 1 ≤ p.length ∧
      (∀ x ∈ pathDarts r, InWindow c xs.length x (tpair xs x)) ∧
      ∃ f ∈ orientation xs, ¬ InWindow c xs.length f (tpair xs f) ∧
        z.val = uAt xs (tpair xs f).2 := by
  induction p with
  | nil => left; intro x hx; simp [pathDarts_nil] at hx
  | @cons b w q e ih =>
    obtain ⟨x, hx, htl, hhd⟩ := e
    by_cases hw : InWindow c xs.length x (tpair xs x)
    · rcases ih with h | ⟨z, r, hr, hrW, f, hf, hfW, hz⟩
      · left
        intro y hy
        rw [pathDarts_cons] at hy
        rcases List.mem_append.1 hy with hy | hy
        · exact h y hy
        · simp at hy; subst hy; exact hw
      · right
        refine ⟨z, r.cons ⟨x, hx, htl, hhd⟩, ?_, ?_, f, hf, hfW, hz⟩
        · simp only [Quiver.Path.length_cons]; omega
        · intro y hy
          rw [pathDarts_cons] at hy
          rcases List.mem_append.1 hy with hy | hy
          · exact hrW y hy
          · simp at hy; subst hy; exact hw
    · right
      refine ⟨w, Quiver.Path.nil, ?_, ?_, x, hx, hw, ?_⟩
      · simp
      · intro y hy; simp [pathDarts_nil] at hy
      · rw [← hhd]; exact tpair_head hx


/-- **Distance from the tail class of the extra dart.**  Suppose the only darts of the map of `xs`
outside the window `c = 1` have the time pair `(a0, b0)`, and there is one.  Then from a vertex
`u_{1+s0}` in the class of the tail `u_{a0}` the distance to the apex is the minimum of the window
distance and `1` plus the window distance from `u_{b0}`. -/
theorem sdp_start_split (xs : List Step) {a0 b0 s0 : ℕ} (hb0 : 1 ≤ b0) (hb0n : b0 ≤ xs.length)
    (hs0 : s0 ≤ (xs.drop 1).length)
    (he : ∃ x ∈ orientation xs, tpair xs x = (a0, b0))
    (hcl : uIdx xs a0 = uIdx xs (1 + s0))
    (hwin : ∀ x ∈ orientation xs, ¬ InWindow 1 xs.length x (tpair xs x) →
      tpair xs x = (a0, b0)) :
    DirectedDistances.sdp (uVtx xs (1 + s0)) (uVtx xs (1 + (xs.drop 1).length)) =
      min (DirectedDistances.sdp (uVtx (xs.drop 1) s0) (uVtx (xs.drop 1) (xs.drop 1).length))
        (DirectedDistances.sdp (uVtx (xs.drop 1) (b0 - 1)) (uVtx (xs.drop 1) (xs.drop 1).length)
          + 1) := by
  have hlen : (xs.drop 1).length = xs.length - 1 := List.length_drop
  have hc : 1 ≤ xs.length := by omega
  apply le_antisymm
  · refine le_min (sdp_uVtx_drop_le xs hc hs0 le_rfl) ?_
    obtain ⟨x, hx, hxt⟩ := he
    have harrow : DirectedDistances.sdp (uVtx xs (1 + s0)) (uVtx xs b0) ≤ 1 := by
      have : Nonempty ((uVtx xs (1 + s0)) ⟶ (uVtx xs b0)) :=
        ⟨⟨x, hx, by rw [tpair_tail hx, hxt]; exact hcl, by rw [tpair_head hx, hxt]; rfl⟩⟩
      obtain ⟨f⟩ := this
      exact (DirectedDistances.sdp_le_length f.toPath).trans (by simp [Quiver.Hom.toPath])
    have h2 := sdp_uVtx_drop_le xs hc (s := b0 - 1) (t := (xs.drop 1).length) (by omega) le_rfl
    rw [show 1 + (b0 - 1) = b0 by omega] at h2
    calc DirectedDistances.sdp (uVtx xs (1 + s0)) (uVtx xs (1 + (xs.drop 1).length))
        ≤ DirectedDistances.sdp (uVtx xs (1 + s0)) (uVtx xs b0) +
          DirectedDistances.sdp (uVtx xs b0) (uVtx xs (1 + (xs.drop 1).length)) :=
          DirectedDistances.sdp_triangle _ _ _
      _ ≤ 1 + DirectedDistances.sdp (uVtx (xs.drop 1) (b0 - 1)) (uVtx (xs.drop 1) (xs.drop 1).length) :=
          add_le_add harrow h2
      _ = _ := add_comm _ _
  · refine le_iInf fun p => ?_
    rcases path_window_or_split xs 1 p with hW | ⟨z, r, hr, hrW, f, hf, hfW, hz⟩
    · obtain ⟨t0, ht0, hw, hq⟩ := path_down_win xs hc p hW s0 hs0 rfl (uVtx (xs.drop 1) s0) rfl
      obtain ⟨q, hq⟩ := hq (uVtx (xs.drop 1) (xs.drop 1).length)
        ((uIdx_drop_iff' xs (by omega) (by omega)).2 hw)
      refine (min_le_left _ _).trans ((DirectedDistances.sdp_le_length q).trans ?_)
      exact_mod_cast hq.le
    · have hft := hwin f hf hfW
      have hz' : z.val = uIdx xs (1 + (b0 - 1)) := by
        rw [hz, hft, show 1 + (b0 - 1) = b0 by omega]; rfl
      obtain ⟨t0, ht0, hw, hq⟩ := path_down_win xs hc r hrW (b0 - 1) (by omega) hz'
        (uVtx (xs.drop 1) (b0 - 1)) rfl
      obtain ⟨q, hq⟩ := hq (uVtx (xs.drop 1) (xs.drop 1).length)
        ((uIdx_drop_iff' xs (by omega) (by omega)).2 hw)
      refine (min_le_right _ _).trans ?_
      calc DirectedDistances.sdp (uVtx (xs.drop 1) (b0 - 1)) (uVtx (xs.drop 1) (xs.drop 1).length)
            + 1 ≤ (q.length : ℕ∞) + 1 := by gcongr; exact DirectedDistances.sdp_le_length q
        _ ≤ p.length := by
          have : q.length + 1 ≤ p.length := by omega
          exact_mod_cast this

/-- **Window transfer from a start time** (`c = 1`): from a cut time or purple time `1 + s` with
`s ≥ 1`, every dart of a shortest path to the apex starts at a time `> 1`, hence lies in the window;
so the distance to the apex is the one of the window walk. -/
theorem sdp_drop_apex_start (xs : List Step) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ (xs.drop 1).length)
    (hstart : IsStartTime xs (1 + s)) :
    DirectedDistances.sdp (uVtx xs (1 + s)) (uVtx xs (1 + (xs.drop 1).length)) =
      DirectedDistances.sdp (uVtx (xs.drop 1) s) (uVtx (xs.drop 1) (xs.drop 1).length) := by
  have hlen : (xs.drop 1).length = xs.length - 1 := List.length_drop
  have hc : 1 ≤ xs.length := by omega
  have hct : 1 + (xs.drop 1).length = xs.length := by omega
  apply le_antisymm
  · exact sdp_uVtx_drop_le xs hc hs le_rfl
  · by_cases htop : DirectedDistances.sdp (uVtx xs (1 + s)) (uVtx xs (1 + (xs.drop 1).length)) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨p, hp⟩ := DirectedDistances.exists_length_eq_sdp (reachable_of_sdp_ne_top htop)
      have hsimple := isShortest_vertices_nodup p
        ((DirectedDistances.isShortest_iff_length_eq_sdp p).2 hp)
      have hb : TimeTarget xs (uVtx xs (1 + (xs.drop 1).length)).val := by
        rw [hct]; exact timeTarget_apex xs
      have h1 := lemma_2_13_start_le xs p hsimple hstart rfl hb
      have h2 := (lemma_2_13_of_startTime xs p hsimple hstart rfl hb).2
      have hW : ∀ x ∈ pathDarts p, InWindow 1 xs.length x (tpair xs x) := by
        intro x hx
        have h1x := h1 x hx
        refine ⟨?_, (h2 x hx).2⟩
        cases x with
        | inl d => exact le_trans (by omega) h1x
        | inr a => exact lt_of_lt_of_le (by omega) h1x
      obtain ⟨t0, ht0, hw, hq⟩ := path_down_win xs hc p hW s hs rfl (uVtx (xs.drop 1) s) rfl
      obtain ⟨q, hq⟩ := hq (uVtx (xs.drop 1) (xs.drop 1).length)
        ((uIdx_drop_iff' xs (by omega) (by omega)).2 hw)
      calc DirectedDistances.sdp (uVtx (xs.drop 1) s) (uVtx (xs.drop 1) (xs.drop 1).length)
          ≤ q.length := DirectedDistances.sdp_le_length q
        _ = p.length := by exact_mod_cast hq
        _ = _ := hp

end DirectedUST.Mullin

namespace DirectedUST.Internal

theorem walkAt_one_of_e1 {Z : ℕ → Step} (h : Z 0 = Step.e1) : walkAt Z 1 = (1, 0) := by
  rw [walkAt_succ_eq, walkAt_zero_eq, h]; simp [Step.vec]

theorem walkAt_one_of_e2 {Z : ℕ → Step} (h : Z 0 = Step.e2) : walkAt Z 1 = (0, 1) := by
  rw [walkAt_succ_eq, walkAt_zero_eq, h]; simp [Step.vec]

/-- after an `e1` first step, the first hit of `-1` by `L` is one step after the first hit of `-2`
by the shifted walk -/
theorem hitTimeL_shift_e1 {Z : ℕ → Step} (h : walkAt Z 1 = (1, 0)) {τ : ℕ}
    (h' : hitTimeL (shiftN 1 Z) 2 = some τ) : hitTimeL Z 1 = some (1 + τ) := by
  have h1 : (walkAt Z 1).1 = 1 := by rw [h]
  have hm := (hitTimeL_eq_some_iff _ 2 τ).1 h'
  rw [hitTimeL_eq_some_iff]
  refine ⟨by rw [walkAt_add]; simp only; omega, fun j hj => ?_⟩
  by_cases hj0 : j = 0
  · subst hj0; rw [walkAt_zero_fst]; omega
  · obtain ⟨j', rfl⟩ : ∃ j', j = 1 + j' := ⟨j - 1, by omega⟩
    have := hm.2 j' (by omega)
    rw [walkAt_add]; simp only; push_cast; omega

/-- after an `e2` first step, the first hit of `-1` by `R` is one step after the first hit of `-2`
by the shifted walk -/
theorem hitTimeR_shift_e2 {Z : ℕ → Step} (h : walkAt Z 1 = (0, 1)) {τ : ℕ}
    (h' : hitTimeR (shiftN 1 Z) 2 = some τ) : hitTimeR Z 1 = some (1 + τ) := by
  have h1 : (walkAt Z 1).2 = 1 := by rw [h]
  have hm := (hitTimeR_eq_some_iff _ 2 τ).1 h'
  rw [hitTimeR_eq_some_iff]
  refine ⟨by rw [walkAt_add]; simp only; push_cast; omega, fun j hj => ?_⟩
  by_cases hj0 : j = 0
  · subst hj0; rw [walkAt_zero_eq]; simp
  · obtain ⟨j', rfl⟩ : ∃ j', j = 1 + j' := ⟨j - 1, by omega⟩
    have := hm.2 j' (by omega)
    rw [walkAt_add]; simp only; push_cast; omega

theorem recordLow_of_hitTimeL (ω : ℕ → Step) {k n T : ℕ} (h : hitTimeL ω k = some n)
    (hnT : n ≤ T) : RecordLow (prefixList ω T) n := by
  refine ⟨by rw [prefixList_length]; exact hnT, fun t ht => ?_⟩
  rw [Lpos_prefixList ω (by omega), Lpos_prefixList ω (by omega)]
  have := walkAt_fst_gt_of_lt_hitTimeL h t ht
  have := ((hitTimeL_eq_some_iff ω k n).1 h).1
  omega

theorem toNat_min_add_one {a c : ℕ∞} (ha : a ≠ ⊤) (hc : c ≠ ⊤) :
    (min a (c + 1)).toNat = min a.toNat (c.toNat + 1) := by
  lift a to ℕ using ha
  lift c to ℕ using hc
  have : min (a : ℕ∞) ((c : ℕ∞) + 1) = ((min a (c + 1) : ℕ) : ℕ∞) := by push_cast; rfl
  rw [this]
  simp

end DirectedUST.Internal

namespace DirectedUST.Mullin

open DirectedUST.Internal

/-- the darts of the map of `e1 :: _` outside the window `1` : only the red dart `(0, 1)` -/
theorem window_darts_e1 (xs : List Step) (h0 : xs[0]? = some Step.e1) :
    ∀ x ∈ orientation xs, ¬ InWindow 1 xs.length x (tpair xs x) → tpair xs x = (0, 1) := by
  intro x hx hnw
  have hlt := tpair_lt hx
  cases x with
  | inl d =>
    rcases dart_kind hx with ⟨-, j, h1, h2, h3, h4⟩ | ⟨h, -⟩
    · rw [h4] at hnw ⊢
      have : j = 1 := by
        by_contra hj
        exact hnw ⟨by simp only; omega, by rw [h4] at hlt; simp only at hlt ⊢; omega⟩
      subst this; rfl
    · simp [isBlack] at h
  | inr a =>
    exfalso
    apply hnw
    rcases dart_kind hx with ⟨h, -⟩ | ⟨-, h1, h2⟩
    · simp [isBlack] at h
    · refine ⟨?_, hlt.2⟩
      show 1 < (tpair xs (Sum.inr a)).1
      by_contra hne
      have heq : (tpair xs (Sum.inr a)).1 = 1 := by omega
      rw [heq] at h2
      simp at h2
      rw [h0] at h2
      simp at h2

theorem exists_dart_e1 (xs : List Step) (h0 : xs[0]? = some Step.e1) :
    ∃ x ∈ orientation xs, tpair xs x = (0, 1) := by
  have hl : 1 ≤ xs.length := by
    have := (List.getElem?_eq_some_iff.1 h0).1; omega
  have hmem : ((false, 0, 1) : Bool × ℕ × ℕ) ∈ tpairSet xs := by
    rw [tpairSet_eq]
    exact Or.inl ⟨1, ⟨le_rfl, hl, Or.inl h0⟩, rfl⟩
  obtain ⟨x, hx, hq⟩ := hmem
  exact ⟨x, hx, (Prod.mk.inj hq).2.symm⟩

end DirectedUST.Mullin

namespace DirectedUST.Internal

open DirectedUST.Mullin

/-- **Lemma 5.1, case `e1`** ((5.5)). -/
theorem busemannFn_step_e1 : ∀ᵐ ω ∂walkLaw, ω 0 = Step.e1 →
    busemannFn ω (-1) = busemannFn (shiftN 1 ω) (-2) - min (busemannFn (shiftN 1 ω) (-1)) 1 ∧
      busemannFn ω 1 = busemannFn (shiftN 1 ω) 1 - min (busemannFn (shiftN 1 ω) (-1)) 1 := by
  filter_upwards [DirectedUST.prop_3_5, ae_xVertex_isSome, ae_good_shift 1] with ω hS hx hs h0
  obtain ⟨hS', hx'⟩ := hs
  have hw1 := walkAt_one_of_e1 h0
  obtain ⟨τ1, h1⟩ := hitTimeL_isSome_of_xVertex hx' 1
  obtain ⟨τ2, h2⟩ := hitTimeL_isSome_of_xVertex hx' 2
  obtain ⟨η, hη⟩ := hitTimeR_isSome_of_xVertex hx' (m := 1) one_ne_zero
  have hL1 := hitTimeL_shift_e1 hw1 h2
  have hR1 := hitTimeR_shift_one (by rw [hw1]) one_ne_zero hη
  have hτ1 : 1 ≤ τ1 := by
    by_contra hc
    obtain rfl : τ1 = 0 := by omega
    have := ((hitTimeL_eq_some_iff _ 1 0).1 h1).1
    rw [walkAt_zero_fst] at this; omega
  have hτ2 : 1 ≤ τ2 := by
    by_contra hc
    obtain rfl : τ2 = 0 := by omega
    have := ((hitTimeL_eq_some_iff _ 2 0).1 h2).1
    rw [walkAt_zero_fst] at this; omega
  have hη1 : 1 ≤ η := by
    by_contra hc
    obtain rfl : η = 0 := by omega
    have := ((hitTimeR_eq_some_iff _ 1 0).1 hη).1
    rw [walkAt_zero_eq] at this; simp at this
  obtain ⟨T, hTS, hT2⟩ := hS.exists_gt (1 + τ1 + τ2 + η)
  obtain ⟨T', rfl⟩ : ∃ T', T = 1 + T' := ⟨T - 1, by omega⟩
  have hT : IsCriticalAt (prefixList ω (1 + T')) := (isCriticalAt_iff ω (by omega)).2 hTS
  have hS2 := isSRM_shift hTS (by omega : 1 < 1 + T')
  rw [show 1 + T' - 1 = T' by omega] at hS2
  have hT' : IsCriticalAt (prefixList (shiftN 1 ω) T') := (isCriticalAt_iff _ hS2.1).2 hS2
  have hxs0 : (prefixList ω (1 + T'))[0]? = some Step.e1 := by
    rw [prefixList_getElem_zero ω (by omega), h0]
  have hd := prefixList_drop ω 1 T'
  have hlen : (prefixList (shiftN 1 ω) T').length = T' := prefixList_length _ _
  have hlenX : (prefixList ω (1 + T')).length = 1 + T' := prefixList_length _ _
  -- the three transfers
  have k2 := sdp_drop_apex_start (prefixList ω (1 + T')) (s := τ2) hτ2
    (by rw [hd, hlen]; omega)
    (Or.inl (recordLow_of_hitTimeL ω hL1 (by omega)).isCutTime)
  have kη := sdp_drop_apex_start (prefixList ω (1 + T')) (s := η) hη1
    (by rw [hd, hlen]; omega)
    (Or.inr (recordLowR_of_hitTimeR ω hR1 (by omega)).isPurpleTime)
  -- the class of `u_0`
  have hcl : uIdx (prefixList ω (1 + T')) 0 = uIdx (prefixList ω (1 + T')) (1 + τ1) := by
    have hm1 := (hitTimeL_eq_some_iff _ 1 τ1).1 h1
    apply level_eq_u _ (by omega) (by omega)
    · rw [Lpos_prefixList ω (by omega), Lpos_prefixList ω (by omega), walkAt_add]
      simp only; rw [hw1, walkAt_zero_fst]; simp only; omega
    · intro r hr1 hr2
      rw [Lpos_prefixList ω (by omega), Lpos_prefixList ω (by omega), walkAt_zero_fst]
      by_cases hr0 : r = 0
      · subst hr0; rw [walkAt_zero_fst]
      · obtain ⟨r', rfl⟩ : ∃ r', r = 1 + r' := ⟨r - 1, by omega⟩
        rw [walkAt_add]; simp only; rw [hw1]
        simp only
        have := walkAt_fst_gt_of_lt_hitTimeL h1
        rcases Nat.lt_or_ge r' τ1 with hlt | hge
        · have := this r' hlt; omega
        · obtain rfl : r' = τ1 := by omega
          omega
  have key0 := sdp_start_split (prefixList ω (1 + T')) (a0 := 0) (b0 := 1) (s0 := τ1) le_rfl
    (by omega) (by rw [hd, hlen]; omega) (exists_dart_e1 _ hxs0) hcl.symm.symm
    (window_darts_e1 _ hxs0)
  rw [hd, hlen] at key0 k2 kη
  simp only [Nat.sub_self] at key0
  have hv0 : uVtx (prefixList ω (1 + T')) 0 = uVtx (prefixList ω (1 + T')) (1 + τ1) :=
    mullinVertex_ext' hcl
  have n0 := sdp_ne_top_stage (shiftN 1 ω) hT' (τ := 0) (by omega)
  have n1 := sdp_ne_top_stage (shiftN 1 ω) hT' (τ := τ1) (by omega)
  have n2 := sdp_ne_top_stage (shiftN 1 ω) hT' (τ := τ2) (by omega)
  have nη := sdp_ne_top_stage (shiftN 1 ω) hT' (τ := η) (by omega)
  have cb := cutBase_eq_stage ω hT
  have cb' := cutBase_eq_stage (shiftN 1 ω) hT'
  rw [hv0, key0, toNat_min_add_one n1 n0] at cb
  have b1 := busemannFn_left_self ω hS hx hL1 hT (by omega : 1 + τ2 ≤ 1 + T')
  have bR := busemannFn_right_self ω hS hx one_ne_zero hR1 hT (by omega : 1 + η ≤ 1 + T')
  have c2 := busemannFn_left_self (shiftN 1 ω) hS' hx' h2 hT' (by omega : τ2 ≤ T')
  have c1 := busemannFn_left_self (shiftN 1 ω) hS' hx' h1 hT' (by omega : τ1 ≤ T')
  have cη := busemannFn_right_self (shiftN 1 ω) hS' hx' one_ne_zero hη hT' (by omega : η ≤ T')
  rw [k2] at b1
  rw [kη] at bR
  rw [cb'] at c2 c1 cη
  simp only [Nat.cast_one, Nat.cast_ofNat] at b1 c2 c1 cη bR
  rw [b1, bR, c2, c1, cη, cb]
  generalize (DirectedDistances.sdp (uVtx (prefixList (shiftN 1 ω) T') τ1) (uVtx (prefixList (shiftN 1 ω) T') T')).toNat = b
  generalize (DirectedDistances.sdp (uVtx (prefixList (shiftN 1 ω) T') τ2) (uVtx (prefixList (shiftN 1 ω) T') T')).toNat = a
  generalize (DirectedDistances.sdp (uVtx (prefixList (shiftN 1 ω) T') η) (uVtx (prefixList (shiftN 1 ω) T') T')).toNat = d
  generalize (DirectedDistances.sdp (uVtx (prefixList (shiftN 1 ω) T') 0) (uVtx (prefixList (shiftN 1 ω) T') T')).toNat = c
  push_cast
  constructor <;> omega

end DirectedUST.Internal

namespace DirectedUST.Mullin

open DirectedUST.Internal

theorem blackPairs_snd_unique (xs : List Step) {a b b' : ℕ} (h : (a, b) ∈ blackPairs xs)
    (h' : (a, b') ∈ blackPairs xs) : b = b' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h'
  simp only at h1 h2 h3 h4 h5 h6 h7 g1 g2 g3 g4 g5 g6 g7
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := g7 b (by omega) hlt
    omega
  · have := h7 b' (by omega) hlt
    omega

/-- the darts of the map of `e2 :: _` outside the window `1` : only the black dart `(1, b)` -/
theorem window_darts_e2 (xs : List Step) (h0 : xs[0]? = some Step.e2) {b : ℕ}
    (hbp : (1, b) ∈ blackPairs xs) :
    ∀ x ∈ orientation xs, ¬ InWindow 1 xs.length x (tpair xs x) → tpair xs x = (1, b) := by
  intro x hx hnw
  have hlt := tpair_lt hx
  rcases mem_dictSet_of_orientation hx with ⟨j, ⟨h1, h2, h3⟩, hq⟩ | ⟨p, hp, hq⟩
  · exfalso
    have e : tpair xs x = (j - 1, j) := (Prod.mk.inj hq).2
    have hb : isBlack x = false := (Prod.mk.inj hq).1
    apply hnw
    cases x with
    | inl d =>
      refine ⟨?_, hlt.2⟩
      show 1 ≤ (tpair xs (Sum.inl d)).1
      rw [e]
      show 1 ≤ j - 1
      by_contra hj
      have : j = 1 := by omega
      subst this
      rw [h0] at h3
      simp at h3
    | inr a => simp [isBlack] at hb
  · have e : tpair xs x = (p.1, p.2) := (Prod.mk.inj hq).2
    have hb : isBlack x = true := (Prod.mk.inj hq).1
    cases x with
    | inl d => simp [isBlack] at hb
    | inr a =>
      have hp1 : 1 ≤ p.1 := hp.1
      have hp1' : p.1 = 1 := by
        by_contra hne
        apply hnw
        refine ⟨?_, hlt.2⟩
        show 1 < (tpair xs (Sum.inr a)).1
        rw [e]; show 1 < p.1; omega
      have : (p.1, p.2) = (1, p.2) := by rw [hp1']
      have hmem : (1, p.2) ∈ blackPairs xs := by rw [← this]; exact hp
      rw [e, this, blackPairs_snd_unique xs hmem hbp]

theorem exists_dart_e2 (xs : List Step) {b : ℕ} (hbp : (1, b) ∈ blackPairs xs) :
    ∃ x ∈ orientation xs, tpair xs x = (1, b) := by
  have hmem : ((true, 1, b) : Bool × ℕ × ℕ) ∈ tpairSet xs := by
    rw [tpairSet_eq]
    exact Or.inr ⟨(1, b), hbp, rfl⟩
  obtain ⟨x, hx, hq⟩ := hmem
  exact ⟨x, hx, (Prod.mk.inj hq).2.symm⟩

end DirectedUST.Mullin

namespace DirectedUST.Internal

open DirectedUST.Mullin

/-- **Lemma 5.1, case `e2`** ((5.6)). -/
theorem busemannFn_step_e2 : ∀ᵐ ω ∂walkLaw, ω 0 = Step.e2 →
    busemannFn ω (-1) =
        busemannFn (shiftN 1 ω) (-1) - min (busemannFn (shiftN 1 ω) 1 + 1) 0 ∧
      busemannFn ω 1 = busemannFn (shiftN 1 ω) 2 - min (busemannFn (shiftN 1 ω) 1 + 1) 0 := by
  filter_upwards [DirectedUST.prop_3_5, ae_xVertex_isSome, ae_good_shift 1] with ω hS hx hs h0
  obtain ⟨hS', hx'⟩ := hs
  have hw1 := walkAt_one_of_e2 h0
  obtain ⟨τ1, h1⟩ := hitTimeL_isSome_of_xVertex hx' 1
  obtain ⟨η1, hη1⟩ := hitTimeR_isSome_of_xVertex hx' (m := 1) one_ne_zero
  obtain ⟨η2, hη2⟩ := hitTimeR_isSome_of_xVertex hx' (m := 2) two_ne_zero
  have hL1 := hitTimeL_shift_one (by rw [hw1]) one_ne_zero h1
  have hR1 := hitTimeR_shift_e2 hw1 hη2
  have hτ1 : 1 ≤ τ1 := by
    by_contra hc
    obtain rfl : τ1 = 0 := by omega
    have := ((hitTimeL_eq_some_iff _ 1 0).1 h1).1
    rw [walkAt_zero_fst] at this; omega
  have hη1' : 1 ≤ η1 := by
    by_contra hc
    obtain rfl : η1 = 0 := by omega
    have := ((hitTimeR_eq_some_iff _ 1 0).1 hη1).1
    rw [walkAt_zero_eq] at this; simp at this
  have hη2' : 1 ≤ η2 := by
    by_contra hc
    obtain rfl : η2 = 0 := by omega
    have := ((hitTimeR_eq_some_iff _ 2 0).1 hη2).1
    rw [walkAt_zero_eq] at this; simp at this
  obtain ⟨T, hTS, hT2⟩ := hS.exists_gt (1 + τ1 + η1 + η2)
  obtain ⟨T', rfl⟩ : ∃ T', T = 1 + T' := ⟨T - 1, by omega⟩
  have hT : IsCriticalAt (prefixList ω (1 + T')) := (isCriticalAt_iff ω (by omega)).2 hTS
  have hS2 := isSRM_shift hTS (by omega : 1 < 1 + T')
  rw [show 1 + T' - 1 = T' by omega] at hS2
  have hT' : IsCriticalAt (prefixList (shiftN 1 ω) T') := (isCriticalAt_iff _ hS2.1).2 hS2
  have hxs0 : (prefixList ω (1 + T'))[0]? = some Step.e2 := by
    rw [prefixList_getElem_zero ω (by omega), h0]
  have hd := prefixList_drop ω 1 T'
  have hlen : (prefixList (shiftN 1 ω) T').length = T' := prefixList_length _ _
  have hlenX : (prefixList ω (1 + T')).length = 1 + T' := prefixList_length _ _
  have k1 := sdp_drop_apex_start (prefixList ω (1 + T')) (s := τ1) hτ1
    (by rw [hd, hlen]; omega)
    (Or.inl (recordLow_of_hitTimeL ω hL1 (by omega)).isCutTime)
  have k2 := sdp_drop_apex_start (prefixList ω (1 + T')) (s := η2) hη2'
    (by rw [hd, hlen]; omega)
    (Or.inr (recordLowR_of_hitTimeR ω hR1 (by omega)).isPurpleTime)
  -- the black pair `(1, 1 + η1)`
  have hbp : (1, 1 + η1) ∈ blackPairs (prefixList ω (1 + T')) := by
    have hm := (hitTimeR_eq_some_iff _ 1 η1).1 hη1
    refine ⟨le_rfl, by simp only; omega, by simp only; rw [hlenX]; omega, hxs0, ?_, ?_, ?_⟩
    · simp only
      rw [show 1 + η1 - 1 = η1 by omega, prefixList_getElem?_lt ω (by omega : η1 < 1 + T')]
      have := step_eq_n2_of_hitTimeR hη1 hη1'
      simp only [shiftN] at this
      rw [show 1 + (η1 - 1) = η1 by omega] at this
      rw [this]
    · simp only
      rw [Rw_zero, Rw_prefixList_walkAt ω (by omega : 1 + η1 ≤ 1 + T'), walkAt_add]
      simp only
      rw [hw1]; simp only; omega
    · intro j hj1 hj2
      simp only at hj2 ⊢
      rw [Rw_prefixList_walkAt ω (by omega : 1 + η1 ≤ 1 + T'),
        Rw_prefixList_walkAt ω (by omega : j ≤ 1 + T')]
      obtain ⟨j', rfl⟩ : ∃ j', j = 1 + j' := ⟨j - 1, by omega⟩
      rw [walkAt_add, walkAt_add]; simp only; rw [hw1]; simp only
      have := walkAt_snd_gt_of_lt_hitTimeR hη1 j' (by omega)
      have h2 := hm.1
      omega
  have hcl0 : uIdx (prefixList ω (1 + T')) 0 = uIdx (prefixList ω (1 + T')) 1 := by
    apply level_eq_u _ (by omega) (by omega)
    · rw [Lpos_prefixList ω (by omega), Lpos_prefixList ω (by omega)]
      rw [hw1, walkAt_zero_fst]
    · intro r hr1 hr2
      rw [Lpos_prefixList ω (by omega), Lpos_prefixList ω (by omega), walkAt_zero_fst]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr2 with rfl | rfl
      · rw [walkAt_zero_fst]
      · rw [hw1]
  have key0 := sdp_start_split (prefixList ω (1 + T')) (a0 := 1) (b0 := 1 + η1) (s0 := 0)
    (by omega) (by rw [hlenX]; omega) (by rw [hd, hlen]; omega) (exists_dart_e2 _ hbp)
    (by rw [Nat.add_zero]) (window_darts_e2 _ hxs0 hbp)
  rw [hd, hlen] at key0 k1 k2
  simp only [Nat.add_sub_cancel_left, Nat.add_zero] at key0
  have hv0 : uVtx (prefixList ω (1 + T')) 0 = uVtx (prefixList ω (1 + T')) 1 :=
    mullinVertex_ext' hcl0
  have n0 := sdp_ne_top_stage (shiftN 1 ω) hT' (τ := 0) (by omega)
  have n1 := sdp_ne_top_stage (shiftN 1 ω) hT' (τ := η1) (by omega)
  have cb := cutBase_eq_stage ω hT
  have cb' := cutBase_eq_stage (shiftN 1 ω) hT'
  rw [hv0, key0, toNat_min_add_one n0 n1] at cb
  have b1 := busemannFn_left_self ω hS hx hL1 hT (by omega : 1 + τ1 ≤ 1 + T')
  have bR := busemannFn_right_self ω hS hx one_ne_zero hR1 hT (by omega : 1 + η2 ≤ 1 + T')
  have c1 := busemannFn_left_self (shiftN 1 ω) hS' hx' h1 hT' (by omega : τ1 ≤ T')
  have cη1 := busemannFn_right_self (shiftN 1 ω) hS' hx' one_ne_zero hη1 hT' (by omega : η1 ≤ T')
  have cη2 := busemannFn_right_self (shiftN 1 ω) hS' hx' two_ne_zero hη2 hT' (by omega : η2 ≤ T')
  rw [k1] at b1
  rw [k2] at bR
  rw [cb'] at c1 cη1 cη2
  simp only [Nat.cast_one, Nat.cast_ofNat] at b1 c1 cη1 cη2 bR
  rw [b1, bR, c1, cη1, cη2, cb]
  generalize (DirectedDistances.sdp (uVtx (prefixList (shiftN 1 ω) T') τ1) (uVtx (prefixList (shiftN 1 ω) T') T')).toNat = b
  generalize (DirectedDistances.sdp (uVtx (prefixList (shiftN 1 ω) T') η1) (uVtx (prefixList (shiftN 1 ω) T') T')).toNat = d
  generalize (DirectedDistances.sdp (uVtx (prefixList (shiftN 1 ω) T') η2) (uVtx (prefixList (shiftN 1 ω) T') T')).toNat = e
  generalize (DirectedDistances.sdp (uVtx (prefixList (shiftN 1 ω) T') 0) (uVtx (prefixList (shiftN 1 ω) T') T')).toNat = c
  push_cast
  constructor <;> omega

end DirectedUST.Internal

namespace DirectedUST.Internal

open DirectedUST.Mullin

/-- **Lemma 5.1** (5.3)-(5.6), pathwise on the canonical Busemann function and its one-step
shift: the four cases of the first step. -/
theorem lemma_5_1 : ∀ᵐ ω ∂walkLaw,
    (ω 0 = Step.n1 → busemannFn ω (-1) = -1 ∧ busemannFn ω 1 = busemannFn (shiftN 1 ω) 1 - 1) ∧
    (ω 0 = Step.n2 → busemannFn ω (-1) = busemannFn (shiftN 1 ω) (-1) ∧ busemannFn ω 1 = 0) ∧
    (ω 0 = Step.e1 → busemannFn ω (-1) = busemannFn (shiftN 1 ω) (-2) - min (busemannFn (shiftN 1 ω) (-1)) 1 ∧
      busemannFn ω 1 = busemannFn (shiftN 1 ω) 1 - min (busemannFn (shiftN 1 ω) (-1)) 1) ∧
    (ω 0 = Step.e2 → busemannFn ω (-1) =
        busemannFn (shiftN 1 ω) (-1) - min (busemannFn (shiftN 1 ω) 1 + 1) 0 ∧
      busemannFn ω 1 = busemannFn (shiftN 1 ω) 2 - min (busemannFn (shiftN 1 ω) 1 + 1) 0) := by
  filter_upwards [busemannFn_step_n1, busemannFn_step_n2, busemannFn_step_e1,
    busemannFn_step_e2] with ω h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- the pmf `f(x) = P[B(0) - B(-1) = x]` (5.1) -/
noncomputable def fpm (x : ℤ) : ℝ := walkLaw.real {ω | busemannFn ω 0 - busemannFn ω (-1) = x}

/-- the pmf `g(y) = P[B(1) - B(0) = y]` (5.1) -/
noncomputable def gpm (y : ℤ) : ℝ := walkLaw.real {ω | busemannFn ω 1 - busemannFn ω 0 = y}

end DirectedUST.Internal
