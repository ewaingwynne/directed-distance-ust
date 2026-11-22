module

public import DirectedUST.Internal.Section4.PrefixLeft
public import DirectedUST.Infrastructure.Mullin.Orientation.IncreasingGeneral

/-!
# Right shift identity SI-R (packet SR)

`busemannFn_shift_right`: at `n = η_k` (the first hit of `-k` by `R`, `k ≥ 1`), the increments
`k + i`, `i ≥ 1`, of the canonical Busemann function are those of the walk shifted at `n`.

Proof (no planar topology beyond the walk-level Lemma 2.13): at a critical stage `T`, the Busemann
value at `x_{k+m} = u_{η_{k+m}}` is the stage distance `d(u_{η_{k+m}}, u_T)` minus a constant that
cancels in an increment.  The time `t = η_{k+m} ≥ n` is a strict record low of `R` (a purple time),
so by Lemma 2.13 (`lemma_2_13_start_le`) every dart of a simple path from `u_t` to the apex `u_T` has
time pair `(a, b)` with `a ≥ t ≥ n`; a black dart with `a = n` is impossible because step `n` is an
`n2` step.  Hence the path lies in the window `E_{n,T}` (`InWindow`, AUTO-4) and the window transfer
`path_down_win` turns it into a path of the shifted map; `sdp_uVtx_drop_apex` is the equality of
distances.  (The old part is *not* closed under out-darts at `c = η_k`, `NewClosed` fails: the red
arc is shared, so the closure comes from Lemma 2.13 instead.)
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Mullin

open DirectedUST.Internal

/-! ### Window transfer along a path whose darts lie in the window -/

theorem path_down_win (xs : List Step) {c : ℕ} (hc : c ≤ xs.length) {v w : MullinVertex xs}
    (p : Quiver.Path v w) (hW : ∀ x ∈ pathDarts p, InWindow c xs.length x (tpair xs x)) :
    ∀ (s : ℕ), s ≤ (xs.drop c).length → v.val = uIdx xs (c + s) →
    ∀ y : MullinVertex (xs.drop c), y.val = uIdx (xs.drop c) s →
    ∃ t, t ≤ (xs.drop c).length ∧ w.val = uIdx xs (c + t) ∧
      ∀ z : MullinVertex (xs.drop c), z.val = uIdx (xs.drop c) t →
        ∃ q : Quiver.Path y z, q.length = p.length := by
  have hlen : (xs.drop c).length = xs.length - c := List.length_drop
  induction p with
  | nil =>
    intro s hs hv y hy
    refine ⟨s, hs, hv, fun z hz => ?_⟩
    have : y = z := mullinVertex_ext' (hy.trans hz.symm)
    subst this
    exact ⟨Quiver.Path.nil, rfl⟩
  | @cons b w q e ih =>
    intro s hs hv y hy
    have hWq : ∀ x ∈ pathDarts q, InWindow c xs.length x (tpair xs x) := fun x hx =>
      hW x (by rw [pathDarts_cons]; exact List.mem_append_left _ hx)
    obtain ⟨t0, ht0, hb, hq⟩ := ih hWq s hs hv y hy
    obtain ⟨x, hx, htl, hhd⟩ := e
    have hw : InWindow c xs.length x (tpair xs x) :=
      hW x (by rw [pathDarts_cons]; simp)
    have hlt := tpair_lt hx
    have ht1 := tpair_tail hx
    have hh1 := tpair_head hx
    have hcl : uIdx xs (tpair xs x).1 = uIdx xs (c + t0) := by
      rw [← hb, ← htl, ht1]; rfl
    have hwle := hw.le
    obtain ⟨x', hx', -, hxt⟩ := exists_dart_of_window xs hc hx hw
    have e1 : uIdx (xs.drop c) ((tpair xs x).1 - c) = uIdx (xs.drop c) t0 := by
      rw [uIdx_drop_iff' xs (by omega) (by omega),
        show c + ((tpair xs x).1 - c) = (tpair xs x).1 by omega]
      exact hcl
    obtain ⟨q', hq'⟩ := hq (uVtx (xs.drop c) t0) rfl
    refine ⟨(tpair xs x).2 - c, by omega, ?_, fun z hz => ?_⟩
    · rw [← hhd, hh1, show c + ((tpair xs x).2 - c) = (tpair xs x).2 by omega]; rfl
    · refine ⟨q'.cons ⟨x', hx', ?_, ?_⟩,
        by rw [Quiver.Path.length_cons, Quiver.Path.length_cons, hq']⟩
      · rw [tpair_tail hx', hxt]; exact e1
      · rw [tpair_head hx', hxt]; exact hz.symm

/-- **Window transfer of directed distances towards the apex, from a purple start.**  If `c + s` is
a strict record low of `R` (a purple time) and step `c` is not an `e2` step, the directed distance
from `u_{c+s}` to the apex `u_{|xs|}` in the map of `xs` is the one from `u_s` to the apex in the
map of the window walk `xs.drop c`.  No closure of the new part is needed (Lemma 2.13). -/
theorem sdp_uVtx_drop_apex (xs : List Step) {c s : ℕ} (hc : c ≤ xs.length)
    (hs : s ≤ (xs.drop c).length) (hrec : RecordLowR xs (c + s))
    (hblack : 1 ≤ c → xs[c - 1]? ≠ some Step.e2) :
    DirectedDistances.sdp (uVtx xs (c + s)) (uVtx xs (c + (xs.drop c).length)) =
      DirectedDistances.sdp (uVtx (xs.drop c) s) (uVtx (xs.drop c) (xs.drop c).length) := by
  have hlen : (xs.drop c).length = xs.length - c := List.length_drop
  have hct : c + (xs.drop c).length = xs.length := by omega
  apply le_antisymm
  · refine le_iInf fun p => ?_
    obtain ⟨t0, ht0, hw, hq⟩ := path_up xs hc p s hs rfl (uVtx xs (c + s)) rfl
    obtain ⟨q, hq⟩ := hq (uVtx xs (c + (xs.drop c).length))
      ((uIdx_drop_iff' xs (by omega) (by omega)).1 hw)
    exact (DirectedDistances.sdp_le_length q).trans (by exact_mod_cast hq.le)
  · by_cases htop : DirectedDistances.sdp (uVtx xs (c + s)) (uVtx xs (c + (xs.drop c).length)) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨p, hp⟩ := DirectedDistances.exists_length_eq_sdp (reachable_of_sdp_ne_top htop)
      have hsimple := isShortest_vertices_nodup p
        ((DirectedDistances.isShortest_iff_length_eq_sdp p).2 hp)
      have hstart : IsStartTime xs (c + s) := Or.inr hrec.isPurpleTime
      have hb : TimeTarget xs (uVtx xs (c + (xs.drop c).length)).val := by
        rw [hct]; exact timeTarget_apex xs
      have h1 := lemma_2_13_start_le xs p hsimple hstart rfl hb
      have h2 := (lemma_2_13_of_startTime xs p hsimple hstart rfl hb).2
      have hW : ∀ x ∈ pathDarts p, InWindow c xs.length x (tpair xs x) := by
        intro x hx
        have h1x := h1 x hx
        refine ⟨?_, (h2 x hx).2⟩
        cases x with
        | inl d => exact le_trans (by omega) h1x
        | inr a =>
          rcases dart_kind (mem_orientation_of_mem_pathDarts p hx) with ⟨h, -⟩ | ⟨-, hge, he2⟩
          · simp [isBlack] at h
          · change c < (tpair xs (Sum.inr a)).1
            by_contra hne
            have heq : (tpair xs (Sum.inr a)).1 = c := by omega
            rw [heq] at he2 hge
            exact hblack hge he2
      obtain ⟨t0, ht0, hw, hq⟩ := path_down_win xs hc p hW s hs rfl (uVtx (xs.drop c) s) rfl
      obtain ⟨q, hq⟩ := hq (uVtx (xs.drop c) (xs.drop c).length)
        ((uIdx_drop_iff' xs (by omega) (by omega)).2 hw)
      calc DirectedDistances.sdp (uVtx (xs.drop c) s) (uVtx (xs.drop c) (xs.drop c).length)
          ≤ q.length := DirectedDistances.sdp_le_length q
        _ = p.length := by exact_mod_cast hq
        _ = _ := hp

end DirectedUST.Mullin

namespace DirectedUST.Internal

/-- hitting times of `R` of the walk shifted at `η_k` -/
theorem hitTimeR_shift {Z : ℕ → Step} {k n m τ : ℕ} (h : hitTimeR Z k = some n)
    (h' : hitTimeR (shiftN n Z) m = some τ) : hitTimeR Z (k + m) = some (n + τ) := by
  have hk := (hitTimeR_eq_some_iff Z k n).1 h
  have hm := (hitTimeR_eq_some_iff _ m τ).1 h'
  rw [hitTimeR_eq_some_iff]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [walkAt_add]; simp only; push_cast; omega
  · by_cases hjn : j < n
    · have := walkAt_snd_gt_of_lt_hitTimeR h j hjn
      push_cast; omega
    · obtain ⟨j', rfl⟩ : ∃ j', j = n + j' := ⟨j - n, by omega⟩
      have := hm.2 j' (by omega)
      rw [walkAt_add]; simp only; push_cast; omega

theorem hitTimeR_isSome_all {Z : ℕ → Step} (hx : ∀ k, (xVertex Z k).isSome) (m : ℕ) :
    ∃ n, hitTimeR Z m = some n := by
  by_cases hm : m = 0
  · subst hm; exact ⟨0, hitTimeR_zero Z⟩
  · exact hitTimeR_isSome_of_xVertex hx hm

/-- `busemannFn` at `x_m`, `m ≥ 0`, read as a stage distance at a critical stage `T` -/
theorem busemannFn_right_self' (ω : ℕ → Step) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ j, (xVertex ω j).isSome) {m τ : ℕ} (hm : hitTimeR ω m = some τ) {T : ℕ}
    (hT : IsCriticalAt (prefixList ω T)) (hτ : τ ≤ T) :
    busemannFn ω (m : ℤ) =
      ((DirectedDistances.sdp (uVtx (prefixList ω T) τ) (uVtx (prefixList ω T) T)).toNat : ℤ) -
        cutBase ω T := by
  by_cases hm0 : m = 0
  · subst hm0
    rw [hitTimeR_zero] at hm
    obtain rfl := (Option.some.inj hm).symm
    rw [Nat.cast_zero, busemannFn_eq_cut ω hS hx (xVertex_zero ω) hT (isVert_futureOrigin ω _)]
    congr 1
    have := cutBase_eq_stage ω hT
    unfold cutBase at this
    exact this
  · exact busemannFn_right_self ω hS hx hm0 hm hT hτ

/-- the step before time `n` of a prefix list -/
theorem prefixList_getElem?_lt (Z : ℕ → Step) {N j : ℕ} (hj : j < N) :
    (prefixList Z N)[j]? = some (Z j) := by
  unfold prefixList
  rw [List.getElem?_map, List.getElem?_range hj]
  rfl

/-- **Window transfer at `η_k`**: the distance from `u_{η_{k+m}}` to the apex in the map of the
prefix walk is the shifted one. -/
theorem sdp_shift_right (ω : ℕ → Step) {k n : ℕ} (hk1 : 1 ≤ k) (hk : hitTimeR ω k = some n)
    {T' m τ : ℕ} (hτ : hitTimeR (shiftN n ω) m = some τ) (hτT : τ ≤ T') :
    DirectedDistances.sdp (uVtx (prefixList ω (n + T')) (n + τ))
        (uVtx (prefixList ω (n + T')) (n + T')) =
      DirectedDistances.sdp (uVtx (prefixList (shiftN n ω) T') τ)
        (uVtx (prefixList (shiftN n ω) T') T') := by
  have hr := hitTimeR_shift hk hτ
  have hn1 : 1 ≤ n := by
    by_contra h0
    have h2 := ((hitTimeR_eq_some_iff ω k n).1 hk).1
    obtain rfl : n = 0 := by omega
    rw [walkAt_zero_eq] at h2
    simp at h2
    omega
  have hd := prefixList_drop ω n T'
  have hlen : (prefixList (shiftN n ω) T').length = T' := prefixList_length _ _
  have := sdp_uVtx_drop_apex (prefixList ω (n + T')) (c := n) (s := τ)
    (by rw [prefixList_length]; omega) (by rw [hd, hlen]; exact hτT)
    (recordLowR_of_hitTimeR ω hr (by omega))
    (fun _ => by
      rw [prefixList_getElem?_lt ω (by omega : n - 1 < n + T'), step_eq_n2_of_hitTimeR hk hn1]
      simp)
  rw [hd, hlen] at this
  exact this

/-- **SI-R**, deterministic form: at `n = η_k`, `k ≥ 1`, the increments `k + i`, `i ≥ 1`, of
`busemannFn ω` are those of `busemannFn (shiftN n ω)`. -/
theorem busemannFn_shift_right_det (ω : ℕ → Step) {k n : ℕ} (hk1 : 1 ≤ k)
    (hk : hitTimeR ω k = some n) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ j, (xVertex ω j).isSome)
    (hS' : (simultaneousRunningMinTimes (shiftN n ω)).Infinite)
    (hx' : ∀ j, (xVertex (shiftN n ω) j).isSome) {i : ℕ} (hi : 1 ≤ i) :
    incr (busemannFn ω) ((k : ℤ) + i) = incr (busemannFn (shiftN n ω)) (i : ℤ) := by
  obtain ⟨τ1, h1⟩ := hitTimeR_isSome_all hx' i
  obtain ⟨τ0, h0⟩ := hitTimeR_isSome_all hx' (i - 1)
  obtain ⟨T, hTS, hT2⟩ := hS.exists_gt (n + τ1 + τ0)
  have hn : n < T := by omega
  obtain ⟨T', rfl⟩ : ∃ T', T = n + T' := ⟨T - n, by omega⟩
  have hT : IsCriticalAt (prefixList ω (n + T')) := (isCriticalAt_iff ω (by omega)).2 hTS
  have hS2 := isSRM_shift hTS hn
  rw [show n + T' - n = T' by omega] at hS2
  have hT' : IsCriticalAt (prefixList (shiftN n ω) T') :=
    (isCriticalAt_iff _ hS2.1).2 hS2
  have r1 := hitTimeR_shift hk h1
  have r0 := hitTimeR_shift hk h0
  have b1 := busemannFn_right_self' ω hS hx r1 hT (by omega : n + τ1 ≤ n + T')
  have b0 := busemannFn_right_self' ω hS hx r0 hT (by omega : n + τ0 ≤ n + T')
  have c1 := busemannFn_right_self' (shiftN n ω) hS' hx' h1 hT' (by omega : τ1 ≤ T')
  have c0 := busemannFn_right_self' (shiftN n ω) hS' hx' h0 hT' (by omega : τ0 ≤ T')
  have t1 := sdp_shift_right ω hk1 hk h1 (by omega : τ1 ≤ T')
  have t0 := sdp_shift_right ω hk1 hk h0 (by omega : τ0 ≤ T')
  unfold incr
  have e1 : ((k : ℤ) + i) = ((k + i : ℕ) : ℤ) := by push_cast; ring
  have e2 : ((k : ℤ) + i - 1) = ((k + (i - 1) : ℕ) : ℤ) := by push_cast; omega
  have e3 : ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) := by omega
  rw [e2, e1, b1, b0, e3, c1, c0, t1, t0]
  ring

/-- **SI-R** (design §2.3): right of the cut `x_k`, `k ≥ 1`, the increments `k + i`, `i ≥ 1`, of the
canonical Busemann function are those of the walk shifted at `η_k`. -/
theorem busemannFn_shift_right (k : ℕ) (hk : 1 ≤ k) :
    ∀ᵐ ω ∂walkLaw, ∀ n, hitTimeR ω k = some n → ∀ i : ℕ, 1 ≤ i →
      incr (busemannFn ω) ((k : ℤ) + i) = incr (busemannFn (shiftN n ω)) (i : ℤ) := by
  have hall : ∀ᵐ ω ∂walkLaw, ∀ n : ℕ, (simultaneousRunningMinTimes (shiftN n ω)).Infinite ∧
      ∀ j, (xVertex (shiftN n ω) j).isSome := ae_all_iff.2 ae_good_shift
  filter_upwards [DirectedUST.prop_3_5, ae_xVertex_isSome, hall] with ω hS hx hs n hn i hi
  exact busemannFn_shift_right_det ω hk hn hS hx (hs n).1 (hs n).2 hi

end DirectedUST.Internal
