module

public import DirectedUST.Internal.Thm15.Busemann
public import DirectedUST.Internal.Thm15.Hit
public import DirectedUST.Frozen.Anchors.Prop_3_5
public import DirectedUST.Infrastructure.Mullin.Infinite.TimeModel
public import DirectedUST.Infrastructure.Mullin.Infinite.DartSplit

/-!
# Left shift identities (packet SL): SI-L and Lemma 5.1, cases `n1`, `n2`

All statements are about the canonical Busemann function `busemannFn` (design `SEC45-design.md`
§2.1: every a.s.-Busemann version equals it, `ae_eq_busemannFn`).

* `busemannFn_eq_cut`: `busemannFn ω j` is the infinite distance difference read at *any* critical
  stage `T` containing `x_j` (by `exists_admissible`, `IsBusemann` and `sdp_diff_at_cut`);
  `busemannFn_left_self`, `busemannFn_right_self` read it as a finite stage distance between the
  vertices `u_τ` and `u_T`;
* `busemannFn_left_shifted`: the same for `x_{-(k+m)}` against the walk shifted at `n = τ_k`; the
  window transfer `sdp_uVtx_of_eq_drop` (TM, record low `newClosed_of_recordLow`) turns it into the
  stage distance of the shifted walk;
* `busemannFn_shift_left_det`, `busemannFn_shift_left` (**SI-L**): beyond `x_{-k}` the increments of
  `busemannFn ω` are those of `busemannFn (shiftN τ_k ω)`; no topology is used;
* `busemannFn_step_n1`, `busemannFn_step_n2`: the cases (5.3), (5.4) of Lemma 5.1.  Case `n1` uses
  that the only dart leaving `u_0` is the red dart `(0, 1)` (`sdp_uVtx_zero_n1`), case `n2` that no
  dart starts at time `0` and `u_1 = u_0` (`newClosed_one_of_n2`).
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

/-- the increment of an integer function -/
def incr (X : ℤ → ℤ) (j : ℤ) : ℤ := X j - X (j - 1)

/-- every a.s.-Busemann version equals `busemannFn` a.s. (reduction of design §2.1) -/
theorem ae_eq_busemannFn (X : (ℕ → Step) → ℤ → ℤ)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) : ∀ᵐ ω ∂walkLaw, X ω = busemannFn ω := by
  filter_upwards [hB, DirectedUST.prop_3_5, ae_xVertex_isSome] with ω h hS hx
  exact isBusemann_unique ω hS hx h (isBusemann_busemannFn ω hS hx)

/-- the `x_0`-term of the Busemann function read at the cut `T` -/
noncomputable def cutBase (ω : ℕ → Step) (T : ℕ) : ℤ :=
  ((DirectedDistances.sdp (futureOrigin ω) (uVert ω T)).toNat : ℤ)

/-- `busemannFn` read at any critical stage `T` containing `x_j` -/
theorem busemannFn_eq_cut (ω : ℕ → Step) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ k, (xVertex ω k).isSome) {j : ℤ} {a : FutureVertex ω} (ha : xVertex ω j = some a)
    {T : ℕ} (hT : IsCriticalAt (prefixList ω T)) (hv : IsVert (prefixList ω T) a.val) :
    busemannFn ω j = ((DirectedDistances.sdp a (uVert ω T)).toNat : ℤ) - cutBase ω T := by
  have hB := isBusemann_busemannFn ω hS hx
  have h0 : xVertex ω 0 = some (futureOrigin ω) := xVertex_zero ω
  obtain ⟨K, w, hw, -, hreach⟩ := exists_admissible ω hS hx (futureOrigin ω) a
  obtain ⟨J, hJ⟩ := hB.2 0 j (futureOrigin ω) a h0 ha w hw hreach
  have hinj : Function.Injective fun i => (w i).val := fun i j h => hw (FutureVertex.ext_val h)
  obtain ⟨J1, hJ1⟩ := exists_inj_ge _ hinj
    (MullinTriangulation.ofWalk (prefixList ω T)).vred.length
  have e1 := hJ (max J J1) (le_max_left _ _)
  have hn : ¬ IsVert (prefixList ω T) (w (max J J1)).val := fun h => by
    have := (IsVertT.lt (ofWalk_wf _) h); have := hJ1 (max J J1) (le_max_right _ _)
    omega
  have e2 := sdp_diff_at_cut ω hT hv hn (reachable_of_sdp_ne_top (hreach (max J J1)).2)
  rw [hB.1] at e1
  unfold cutBase
  have : ((DirectedDistances.sdp (futureOrigin ω) (w (max J J1))).toNat : ℤ) - 0 ≥ 0 := by simp
  linarith


/-! ### The shifted walk -/

theorem prefixList_drop (Z : ℕ → Step) (c m : ℕ) :
    (prefixList Z (c + m)).drop c = prefixList (shiftN c Z) m := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop]
  unfold prefixList shiftN
  by_cases hi : i < m
  · rw [List.getElem?_map, List.getElem?_map, List.getElem?_range (by omega),
      List.getElem?_range hi]
    simp
  · rw [List.getElem?_eq_none, List.getElem?_eq_none] <;> simp <;> omega

theorem walkAt_eq_listWalkAt (Z : ℕ → Step) {n j : ℕ} (h : j ≤ n) :
    walkAt Z j = listWalkAt (prefixList Z n) j := by
  unfold walkAt listWalkAt
  rw [prefixList_take' Z h]

theorem walkAt_add (Z : ℕ → Step) (c t : ℕ) :
    walkAt Z (c + t) = ((walkAt Z c).1 + (walkAt (shiftN c Z) t).1,
      (walkAt Z c).2 + (walkAt (shiftN c Z) t).2) := by
  have h := prefixList_drop Z c t
  have hl := listWalkAt_drop (prefixList Z (c + t)) c t
  rw [h, ← walkAt_eq_listWalkAt _ (by omega : t ≤ t),
    ← walkAt_eq_listWalkAt Z (by omega : c + t ≤ c + t),
    ← walkAt_eq_listWalkAt Z (by omega : c ≤ c + t)] at hl
  rw [hl]
  ext <;> simp


theorem walkAt_zero_fst (Z : ℕ → Step) : (walkAt Z 0).1 = 0 := by rw [walkAt_zero_eq]

theorem walkAt_succ_fst_ge (Z : ℕ → Step) (n : ℕ) :
    (walkAt Z n).1 - 1 ≤ (walkAt Z (n + 1)).1 := by
  rw [walkAt_succ_eq]
  cases Z n <;> (simp [Step.vec]; try omega)

/-- before the first hit of level `-k`, `L` stays above `-k` -/
theorem walkAt_fst_gt_of_lt_hitTimeL {Z : ℕ → Step} {k n : ℕ} (h : hitTimeL Z k = some n) :
    ∀ j < n, -(k : ℤ) < (walkAt Z j).1 := by
  rw [hitTimeL_eq_some_iff] at h
  obtain ⟨-, hmin⟩ := h
  intro j
  induction j with
  | zero =>
    intro hj
    have := hmin 0 hj
    rw [walkAt_zero_fst] at this ⊢
    omega
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hmin (j + 1) hj
    have := walkAt_succ_fst_ge Z j
    omega

theorem hitTimeL_zero (Z : ℕ → Step) : hitTimeL Z 0 = some 0 := by
  rw [hitTimeL_eq_some_iff]
  exact ⟨by simp [walkAt_zero_fst], fun j hj => absurd hj (by omega)⟩

theorem uVert_zero_eq_origin (Z : ℕ → Step) : uVert Z 0 = futureOrigin Z := by
  apply FutureVertex.ext_val
  rw [uVert_val]
  have : prefixList Z 0 = [] := rfl
  rw [this]; rfl

theorem xVertex_neg_eq (Z : ℕ → Step) {m n : ℕ} (h : hitTimeL Z m = some n) :
    xVertex Z (-(m : ℤ)) = some (uVert Z n) := by
  cases m with
  | zero =>
    rw [hitTimeL_zero] at h
    obtain rfl := (Option.some.inj h).symm
    simp only [Nat.cast_zero, neg_zero]
    rw [uVert_zero_eq_origin]; exact xVertex_zero Z
  | succ j =>
    rw [show -((j + 1 : ℕ) : ℤ) = Int.negSucc j by omega]
    exact xVertex_negSucc_eq Z h

theorem hitTimeL_isSome_of_xVertex {Z : ℕ → Step} (hx : ∀ k, (xVertex Z k).isSome) (m : ℕ) :
    ∃ n, hitTimeL Z m = some n := by
  cases m with
  | zero => exact ⟨0, hitTimeL_zero Z⟩
  | succ j =>
    have := (xVertex_isSome_iff Z (-((j + 1 : ℕ) : ℤ))).1 (hx _)
    rcases this with h | h | h
    · omega
    · omega
    · have h2 : (-(-((j + 1 : ℕ) : ℤ))).toNat = j + 1 := by omega
      rw [h2] at h
      exact Option.isSome_iff_exists.1 h.2

/-- hitting times of `L` of the walk shifted at `τ_k` -/
theorem hitTimeL_shift {Z : ℕ → Step} {k n m τ : ℕ} (h : hitTimeL Z k = some n)
    (h' : hitTimeL (shiftN n Z) m = some τ) : hitTimeL Z (k + m) = some (n + τ) := by
  have hk := (hitTimeL_eq_some_iff Z k n).1 h
  have hm := (hitTimeL_eq_some_iff _ m τ).1 h'
  rw [hitTimeL_eq_some_iff]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [walkAt_add]; simp only; push_cast; omega
  · by_cases hjn : j < n
    · have := walkAt_fst_gt_of_lt_hitTimeL h j hjn
      push_cast; omega
    · obtain ⟨j', rfl⟩ : ∃ j', j = n + j' := ⟨j - n, by omega⟩
      have := hm.2 j' (by omega)
      rw [walkAt_add]; simp only; push_cast; omega

theorem isSRM_shift {Z : ℕ → Step} {n T : ℕ} (hT : IsSimultaneousRunningMin Z T) (hn : n < T) :
    IsSimultaneousRunningMin (shiftN n Z) (T - n) := by
  refine ⟨by omega, fun j hj => ?_⟩
  have := hT.2 (n + j) (by omega)
  have e1 := walkAt_add Z n j
  have e2 := walkAt_add Z n (T - n)
  rw [show n + (T - n) = T by omega] at e2
  rw [e1] at this
  rw [e2] at this
  simp only at this
  omega


/-! ### Stage distances -/

theorem uVtx_eq_stageEmb (ω : ℕ → Step) {T τ : ℕ} (hτ : τ ≤ T) :
    stageEmb ω T (uVtx (prefixList ω T) τ) = uVert ω τ := by
  apply FutureVertex.ext_val
  rw [uVert_val]
  show uIdx (prefixList ω T) τ = _
  unfold uIdx uV
  rw [prefixList_take' ω hτ]

theorem uVtx_length_eq (ω : ℕ → Step) (T : ℕ) :
    stageEmb ω T (uVtx (prefixList ω T) T) = uVert ω T :=
  uVtx_eq_stageEmb ω le_rfl

theorem sdp_uVert_stage (ω : ℕ → Step) {T τ : ℕ} (hT : IsCriticalAt (prefixList ω T)) (hτ : τ ≤ T) :
    DirectedDistances.sdp (uVert ω τ) (uVert ω T) =
      DirectedDistances.sdp (uVtx (prefixList ω T) τ) (uVtx (prefixList ω T) T) := by
  rw [← uVtx_eq_stageEmb ω hτ, ← uVtx_length_eq ω T]
  exact sdp_stage_eq ω hT _ _


/-! ### SI-L, deterministic form -/

/-- the value of `busemannFn` at the left vertex `x_{-m}`, shifted by `n`, as a finite stage
distance in the map of the shifted walk (the cut `T'` is critical for the shifted walk) -/
theorem busemannFn_left_shifted (ω : ℕ → Step) {k n : ℕ} (hk : hitTimeL ω k = some n)
    (hS : (simultaneousRunningMinTimes ω).Infinite) (hx : ∀ j, (xVertex ω j).isSome)
    {m τ : ℕ} (hm : hitTimeL (shiftN n ω) m = some τ) {T' : ℕ}
    (hT : IsCriticalAt (prefixList ω (n + T'))) (hτ : τ ≤ T') :
    busemannFn ω (-((k + m : ℕ) : ℤ)) =
      ((DirectedDistances.sdp (uVtx (prefixList (shiftN n ω) T') τ)
        (uVtx (prefixList (shiftN n ω) T') T')).toNat : ℤ) - cutBase ω (n + T') := by
  have hm' := hitTimeL_shift hk hm
  have ha := xVertex_neg_eq ω hm'
  rw [busemannFn_eq_cut ω hS hx ha hT
    (isVert_mono ω (by omega) (isVert_uVert ω (n + τ)))]
  rw [sdp_uVert_stage ω hT (by omega)]
  congr 2
  have hrec : ∀ r < n, Lpos (prefixList ω (n + T')) n < Lpos (prefixList ω (n + T')) r := by
    intro r hr
    rw [Lpos_prefixList ω (by omega), Lpos_prefixList ω (by omega)]
    have := walkAt_fst_gt_of_lt_hitTimeL hk r hr
    have := ((hitTimeL_eq_some_iff ω k n).1 hk).1
    omega
  exact congrArg ENat.toNat (sdp_uVtx_of_eq_drop (prefixList ω (n + T')) (prefixList (shiftN n ω) T')
    (c := n) (by rw [prefixList_length]; omega) (newClosed_of_recordLow _ hrec)
    (prefixList_drop ω n T').symm (s := τ) (t := T') (by rw [prefixList_length]; omega)
    (by rw [prefixList_length]))


theorem busemannFn_left_self (ω : ℕ → Step) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ j, (xVertex ω j).isSome) {m τ : ℕ} (hm : hitTimeL ω m = some τ) {T : ℕ}
    (hT : IsCriticalAt (prefixList ω T)) (hτ : τ ≤ T) :
    busemannFn ω (-(m : ℤ)) =
      ((DirectedDistances.sdp (uVtx (prefixList ω T) τ) (uVtx (prefixList ω T) T)).toNat : ℤ) -
        cutBase ω T := by
  rw [busemannFn_eq_cut ω hS hx (xVertex_neg_eq ω hm) hT
    (isVert_mono ω hτ (isVert_uVert ω τ)), sdp_uVert_stage ω hT hτ]

/-- **SI-L**, deterministic form: at `n = τ_k`, the left increments of `busemannFn ω` beyond `x_{-k}`
are those of `busemannFn (shiftN n ω)`. -/
theorem busemannFn_shift_left_det (ω : ℕ → Step) {k n : ℕ} (hk : hitTimeL ω k = some n)
    (hS : (simultaneousRunningMinTimes ω).Infinite) (hx : ∀ j, (xVertex ω j).isSome)
    (hS' : (simultaneousRunningMinTimes (shiftN n ω)).Infinite)
    (hx' : ∀ j, (xVertex (shiftN n ω) j).isSome) (i : ℕ) :
    incr (busemannFn ω) (-(k : ℤ) - i) = incr (busemannFn (shiftN n ω)) (-(i : ℤ)) := by
  obtain ⟨τ1, h1⟩ := hitTimeL_isSome_of_xVertex hx' i
  obtain ⟨τ2, h2⟩ := hitTimeL_isSome_of_xVertex hx' (i + 1)
  obtain ⟨T, hTS, hT2⟩ := hS.exists_gt (n + τ1 + τ2)
  have hn : n < T := by omega
  obtain ⟨T', rfl⟩ : ∃ T', T = n + T' := ⟨T - n, by omega⟩
  have hT : IsCriticalAt (prefixList ω (n + T')) := (isCriticalAt_iff ω (by omega)).2 hTS
  have hS2 := isSRM_shift hTS hn
  rw [show n + T' - n = T' by omega] at hS2
  have hT' : IsCriticalAt (prefixList (shiftN n ω) T') :=
    (isCriticalAt_iff _ hS2.1).2 hS2
  have b1 := busemannFn_left_shifted ω hk hS hx h1 hT (by omega : τ1 ≤ T')
  have b2 := busemannFn_left_shifted ω hk hS hx h2 hT (by omega : τ2 ≤ T')
  have c1 := busemannFn_left_self (shiftN n ω) hS' hx' h1 hT' (by omega : τ1 ≤ T')
  have c2 := busemannFn_left_self (shiftN n ω) hS' hx' h2 hT' (by omega : τ2 ≤ T')
  unfold incr
  have e1 : (-(k : ℤ) - i) = -((k + i : ℕ) : ℤ) := by push_cast; ring
  have e2 : (-(k : ℤ) - i - 1) = -((k + (i + 1) : ℕ) : ℤ) := by push_cast; ring
  have e3 : (-(i : ℤ) - 1) = -((i + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e2, e1, b1, b2, e3, c1, c2]
  ring


/-- almost surely, every shift of the walk is a good walk -/
theorem ae_good_shift (n : ℕ) : ∀ᵐ ω ∂walkLaw,
    (simultaneousRunningMinTimes (shiftN n ω)).Infinite ∧ ∀ j, (xVertex (shiftN n ω) j).isSome := by
  have h : ∀ᵐ ω ∂walkLaw, (simultaneousRunningMinTimes ω).Infinite ∧ ∀ j, (xVertex ω j).isSome := by
    filter_upwards [DirectedUST.prop_3_5, ae_xVertex_isSome] with ω h1 h2 using ⟨h1, h2⟩
  exact (measurePreserving_shiftN uniformStep n).quasiMeasurePreserving.ae h

/-- **SI-L** (design §2.3): left of the cut `x_{-k}`, the increments of the canonical Busemann
function are those of the walk shifted at `τ_k`. -/
theorem busemannFn_shift_left (k : ℕ) :
    ∀ᵐ ω ∂walkLaw, ∀ n, hitTimeL ω k = some n → ∀ i : ℕ,
      incr (busemannFn ω) (-(k : ℤ) - i) = incr (busemannFn (shiftN n ω)) (-(i : ℤ)) := by
  have hall : ∀ᵐ ω ∂walkLaw, ∀ n : ℕ, (simultaneousRunningMinTimes (shiftN n ω)).Infinite ∧
      ∀ j, (xVertex (shiftN n ω) j).isSome := ae_all_iff.2 ae_good_shift
  filter_upwards [DirectedUST.prop_3_5, ae_xVertex_isSome, hall] with ω hS hx hs n hk i
  exact busemannFn_shift_left_det ω hk hS hx (hs n).1 (hs n).2 i


/-! ### Lemma 5.1, cases `n1` and `n2` -/

theorem cutBase_eq_stage (ω : ℕ → Step) {T : ℕ} (hT : IsCriticalAt (prefixList ω T)) :
    cutBase ω T =
      ((DirectedDistances.sdp (uVtx (prefixList ω T) 0) (uVtx (prefixList ω T) T)).toNat : ℤ) := by
  unfold cutBase
  rw [← uVert_zero_eq_origin ω, sdp_uVert_stage ω hT (Nat.zero_le _)]

theorem sdp_shift_prefix (ω : ℕ → Step) {c T' : ℕ} (hN : NewClosed (prefixList ω (c + T')) c)
    {s t : ℕ} (hs : s ≤ T') (ht : t ≤ T') :
    DirectedDistances.sdp (uVtx (prefixList ω (c + T')) (c + s))
        (uVtx (prefixList ω (c + T')) (c + t)) =
      DirectedDistances.sdp (uVtx (prefixList (shiftN c ω) T') s)
        (uVtx (prefixList (shiftN c ω) T') t) :=
  sdp_uVtx_of_eq_drop (prefixList ω (c + T')) (prefixList (shiftN c ω) T') (c := c)
    (by rw [prefixList_length]; omega) hN (prefixList_drop ω c T').symm (s := s) (t := t)
    (by rw [prefixList_length]; exact hs) (by rw [prefixList_length]; exact ht)

theorem busemannFn_right_self (ω : ℕ → Step) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ j, (xVertex ω j).isSome) {m τ : ℕ} (hm0 : m ≠ 0) (hm : hitTimeR ω m = some τ) {T : ℕ}
    (hT : IsCriticalAt (prefixList ω T)) (hτ : τ ≤ T) :
    busemannFn ω (m : ℤ) =
      ((DirectedDistances.sdp (uVtx (prefixList ω T) τ) (uVtx (prefixList ω T) T)).toNat : ℤ) -
        cutBase ω T := by
  rw [busemannFn_eq_cut ω hS hx (xVertex_nat_eq ω hm0 hm) hT
    (isVert_mono ω hτ (isVert_uVert ω τ)), sdp_uVert_stage ω hT hτ]

theorem hitTimeR_isSome_of_xVertex {Z : ℕ → Step} (hx : ∀ k, (xVertex Z k).isSome) {m : ℕ}
    (hm : m ≠ 0) : ∃ n, hitTimeR Z m = some n := by
  have := (xVertex_nat_isSome_iff Z hm).1 (hx _)
  exact Option.isSome_iff_exists.1 this

theorem hitTimeL_shift_one {Z : ℕ → Step} (h : (walkAt Z 1).1 = 0) {m τ : ℕ} (hm : m ≠ 0)
    (h' : hitTimeL (shiftN 1 Z) m = some τ) : hitTimeL Z m = some (1 + τ) := by
  have hm' := (hitTimeL_eq_some_iff _ m τ).1 h'
  rw [hitTimeL_eq_some_iff]
  refine ⟨by rw [walkAt_add]; simp only; omega, fun j hj => ?_⟩
  by_cases hj0 : j = 0
  · subst hj0; rw [walkAt_zero_fst]; omega
  · obtain ⟨j', rfl⟩ : ∃ j', j = 1 + j' := ⟨j - 1, by omega⟩
    have := hm'.2 j' (by omega)
    rw [walkAt_add]; simp only; omega

theorem hitTimeR_shift_one {Z : ℕ → Step} (h : (walkAt Z 1).2 = 0) {m τ : ℕ} (hm : m ≠ 0)
    (h' : hitTimeR (shiftN 1 Z) m = some τ) : hitTimeR Z m = some (1 + τ) := by
  have hm' := (hitTimeR_eq_some_iff _ m τ).1 h'
  rw [hitTimeR_eq_some_iff]
  refine ⟨by rw [walkAt_add]; simp only; omega, fun j hj => ?_⟩
  by_cases hj0 : j = 0
  · subst hj0; rw [walkAt_zero_eq]; simp only; omega
  · obtain ⟨j', rfl⟩ : ∃ j', j = 1 + j' := ⟨j - 1, by omega⟩
    have := hm'.2 j' (by omega)
    rw [walkAt_add]; simp only; omega

theorem walkAt_one_of_n1 {Z : ℕ → Step} (h : Z 0 = Step.n1) : walkAt Z 1 = (-1, 0) := by
  rw [walkAt_succ_eq, walkAt_zero_eq, h]; simp [Step.vec]

theorem walkAt_one_of_n2 {Z : ℕ → Step} (h : Z 0 = Step.n2) : walkAt Z 1 = (0, -1) := by
  rw [walkAt_succ_eq, walkAt_zero_eq, h]; simp [Step.vec]

theorem prefixList_getElem_zero (Z : ℕ → Step) {T : ℕ} (hT : 1 ≤ T) :
    (prefixList Z T)[0]? = some (Z 0) := by
  unfold prefixList
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem sdp_ne_top_stage (ω : ℕ → Step) {T τ : ℕ} (hT : IsCriticalAt (prefixList ω T)) (hτ : τ ≤ T) :
    DirectedDistances.sdp (uVtx (prefixList ω T) τ) (uVtx (prefixList ω T) T) ≠ ⊤ := by
  rw [← sdp_uVert_stage ω hT hτ]
  exact reachable_cut ω hT (uVert ω τ) (isVert_mono ω hτ (isVert_uVert ω τ))

/-- **Lemma 5.1, case `n1`** ((5.3)). -/
theorem busemannFn_step_n1 : ∀ᵐ ω ∂walkLaw, ω 0 = Step.n1 →
    busemannFn ω (-1) = -1 ∧ busemannFn ω 1 = busemannFn (shiftN 1 ω) 1 - 1 := by
  filter_upwards [DirectedUST.prop_3_5, ae_xVertex_isSome, ae_good_shift 1] with ω hS hx hs h0
  obtain ⟨hS', hx'⟩ := hs
  have hw1 := walkAt_one_of_n1 h0
  have hL1 : hitTimeL ω 1 = some 1 := by
    rw [hitTimeL_eq_some_iff]
    refine ⟨by rw [hw1]; rfl, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [walkAt_zero_fst]; omega
  obtain ⟨η, hη⟩ := hitTimeR_isSome_of_xVertex hx' (m := 1) one_ne_zero
  have hR1 := hitTimeR_shift_one (by rw [hw1]) one_ne_zero hη
  obtain ⟨T, hTS, hT2⟩ := hS.exists_gt (1 + η)
  obtain ⟨T', rfl⟩ : ∃ T', T = 1 + T' := ⟨T - 1, by omega⟩
  have hT : IsCriticalAt (prefixList ω (1 + T')) := (isCriticalAt_iff ω (by omega)).2 hTS
  have hS2 := isSRM_shift hTS (by omega : 1 < 1 + T')
  rw [show 1 + T' - 1 = T' by omega] at hS2
  have hT' : IsCriticalAt (prefixList (shiftN 1 ω) T') := (isCriticalAt_iff _ hS2.1).2 hS2
  have hxs0 : (prefixList ω (1 + T'))[0]? = some Step.n1 := by
    rw [prefixList_getElem_zero ω (by omega), h0]
  have hrec : ∀ r < 1, Lpos (prefixList ω (1 + T')) 1 < Lpos (prefixList ω (1 + T')) r := by
    intro r hr
    obtain rfl : r = 0 := by omega
    rw [Lpos_zero, Lpos_one_n1 _ hxs0]; omega
  have hN := newClosed_of_recordLow _ hrec
  have hbase : cutBase ω (1 + T') =
      ((DirectedDistances.sdp (uVtx (prefixList ω (1 + T')) 1)
        (uVtx (prefixList ω (1 + T')) (1 + T'))).toNat : ℤ) + 1 := by
    rw [cutBase_eq_stage ω hT, sdp_uVtx_zero_n1 _ hxs0 (T := 1 + T') (by omega)
      (by rw [prefixList_length]),
      ENat.toNat_add (sdp_ne_top_stage ω hT (by omega)) (by simp)]
    simp
  have hne := sdp_ne_top_stage ω hT (by omega : 1 ≤ 1 + T')
  constructor
  · have := busemannFn_left_self ω hS hx hL1 hT (by omega)
    rw [hbase] at this
    simpa using this
  · rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, busemannFn_right_self ω hS hx one_ne_zero hR1 hT
      (by omega), busemannFn_right_self (shiftN 1 ω) hS' hx' one_ne_zero hη hT' (by omega),
      hbase, cutBase_eq_stage (shiftN 1 ω) hT',
      sdp_shift_prefix ω (c := 1) hN (s := η) (t := T') (by omega) le_rfl]
    have := sdp_shift_prefix ω (c := 1) hN (s := 0) (t := T') (by omega) le_rfl
    rw [Nat.add_zero] at this
    rw [← this]
    ring


/-- **Lemma 5.1, case `n2`** ((5.4)). -/
theorem busemannFn_step_n2 : ∀ᵐ ω ∂walkLaw, ω 0 = Step.n2 →
    busemannFn ω (-1) = busemannFn (shiftN 1 ω) (-1) ∧ busemannFn ω 1 = 0 := by
  filter_upwards [DirectedUST.prop_3_5, ae_xVertex_isSome, ae_good_shift 1] with ω hS hx hs h0
  obtain ⟨hS', hx'⟩ := hs
  have hw1 := walkAt_one_of_n2 h0
  obtain ⟨τ, hτ⟩ := hitTimeL_isSome_of_xVertex hx' 1
  have hL1 := hitTimeL_shift_one (by rw [hw1]) one_ne_zero hτ
  have hR1 : hitTimeR ω 1 = some 1 := by
    rw [hitTimeR_eq_some_iff]
    refine ⟨by rw [hw1]; rfl, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [walkAt_zero_eq]; simp
  obtain ⟨T, hTS, hT2⟩ := hS.exists_gt (1 + τ)
  obtain ⟨T', rfl⟩ : ∃ T', T = 1 + T' := ⟨T - 1, by omega⟩
  have hT : IsCriticalAt (prefixList ω (1 + T')) := (isCriticalAt_iff ω (by omega)).2 hTS
  have hS2 := isSRM_shift hTS (by omega : 1 < 1 + T')
  rw [show 1 + T' - 1 = T' by omega] at hS2
  have hT' : IsCriticalAt (prefixList (shiftN 1 ω) T') := (isCriticalAt_iff _ hS2.1).2 hS2
  have hxs0 : (prefixList ω (1 + T'))[0]? = some Step.n2 := by
    rw [prefixList_getElem_zero ω (by omega), h0]
  have hN := newClosed_one_of_n2 _ hxs0
  have h01 : uVtx (prefixList ω (1 + T')) 1 = uVtx (prefixList ω (1 + T')) 0 :=
    mullinVertex_ext' (uIdx_one_of_n2 _ hxs0)
  constructor
  · rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by rfl,
      busemannFn_left_self ω hS hx hL1 hT (by omega),
      busemannFn_left_self (shiftN 1 ω) hS' hx' hτ hT' (by omega),
      cutBase_eq_stage ω hT, cutBase_eq_stage (shiftN 1 ω) hT',
      ← h01, sdp_shift_prefix ω (c := 1) hN (s := τ) (t := T') (by omega) le_rfl]
    have := sdp_shift_prefix ω (c := 1) hN (s := 0) (t := T') (by omega) le_rfl
    rw [Nat.add_zero] at this
    rw [this]
  · have hx1 : xVertex ω ((1 : ℕ) : ℤ) = some (futureOrigin ω) := by
      rw [xVertex_nat_eq ω one_ne_zero hR1]
      congr 1
      apply FutureVertex.ext_val
      rw [uVert_val]
      show (MullinTriangulation.ofWalk (prefixList ω 1)).u = 0
      have := uIdx_one_of_n2 (prefixList ω 1) (by rw [prefixList_getElem_zero ω le_rfl, h0])
      unfold uIdx at this
      rw [List.take_of_length_le (by rw [prefixList_length])] at this
      rw [List.take_zero] at this
      exact this.trans rfl
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, busemannFn_eq_cut ω hS hx hx1 hT (isVert_futureOrigin ω _)]
    unfold cutBase
    ring

end DirectedUST.Internal
