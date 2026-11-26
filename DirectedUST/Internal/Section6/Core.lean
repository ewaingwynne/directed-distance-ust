module

public import DirectedUST.Internal.Section6.ExitDart
public import DirectedUST.Internal.Section4.PrefixLeft
public import DirectedUST.Internal.Section4.IncrStage
public import DirectedUST.Internal.Section4.TailAnti

/-!
# Theorem 6.4 (1), deterministic core (packet S6-F)

The walk-level assembly of `ExitDart.lean` (paper `paper.txt:L3915-4090`, Figure 25):

* `xk_data`: `x_k` of `m_{0,n}` is `u_β`, `β ≤ n` the hit time, and `X(k) = d_T(u_β, u_T) - cutBase`
  at a critical time `T ≥ n` (`busemannFn_left_self`, `busemannFn_right_self`);
* `busemannFn_left_stage`, `busemannFn_right_stage`: the shifted values `X^n(-i)`, `X^n(i)` as window
  distances (the vertex `u'_s` of a time `s` at the level `-i` equals the first hit);
* `busemannFn_norm`, `busemannFn_norm_prefix`: the normalising identity (6.35),
  `X^n(-σ_n-1) - X(-σ_0-1) = cutBase - cutBase'` (the vertex `x_{-σ_0-1} = x^n_{-σ_n-1}` is a strict
  record low `> n`, `busemannFn_left_shifted` at both walks);
* `shift_good`: shift invariance of the goodness hypotheses;
* **`sec6_64_key`** (and `sec6_64_key_lower`, for every vertex of `lowerVertices`): the deterministic
  core of Theorem 6.4 (1), checked numerically on 3104 vertices of random walks (n = 5, 12, 30;
  0 violations; probe `chk.py`).
-/

@[expose] public section

open DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

theorem exists_walkMinL_eq (ys : List Step) : ∃ j, j ≤ ys.length ∧ Lpos ys j = walkMinL ys := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (ys.length + 1))
    ⟨0, by simp⟩ (fun j => (listWalkAt ys j).1)
  exact ⟨j, by simpa [Nat.lt_succ_iff] using hj, h.symm⟩

theorem exists_walkMinR_eq (ys : List Step) : ∃ j, j ≤ ys.length ∧ Rw ys j = walkMinR ys := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (ys.length + 1))
    ⟨0, by simp⟩ (fun j => (listWalkAt ys j).2)
  exact ⟨j, by simpa [Nat.lt_succ_iff] using hj, h.symm⟩

/-- The stage vertex `x_{-m}` of `prefixList ω T'` is `u_β`, `β` the first hit time of `-m` by `L`. -/
theorem xStage_left_eq (ω : ℕ → Step) {m β T' : ℕ} (h : hitTimeL ω m = some β) (hβ : β ≤ T') :
    xStage (prefixList ω T') (-(m : ℤ)) = uIdx (prefixList ω T') β := by
  unfold xStage
  simp only [neg_nonpos, Nat.cast_nonneg, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
  rw [lHit_eq ω h hβ]; rfl

theorem xStage_right_eq (ω : ℕ → Step) {m β T' : ℕ} (hm : m ≠ 0) (h : hitTimeR ω m = some β)
    (hβ : β ≤ T') : xStage (prefixList ω T') (m : ℤ) = uIdx (prefixList ω T') β := by
  unfold xStage
  have : ¬ ((m : ℤ) ≤ 0) := by omega
  simp only [this, ↓reduceIte, Int.natAbs_natCast]
  rw [rHit_eq ω h hβ]; rfl

/-- **The vertex `x_k` of `m_n` and its Busemann value** read at a critical time `T ≥ n`. -/
theorem xk_data (ω : ℕ → Step) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ j, (xVertex ω j).isSome) {n T : ℕ} (hT : IsCriticalAt (prefixList ω T)) (hnT : n ≤ T)
    {k : ℤ} (hk1 : walkMinL (prefixList ω n) ≤ k) (hk2 : k ≤ -walkMinR (prefixList ω n)) :
    ∃ β, β ≤ n ∧ xStage (prefixList ω n) k = uIdx (prefixList ω n) β ∧
      xStage (prefixList ω T) k = uIdx (prefixList ω T) β ∧
      busemannFn ω k = ((DirectedDistances.sdp (uVtx (prefixList ω T) β)
        (uVtx (prefixList ω T) T)).toNat : ℤ) - cutBase ω T := by
  rcases le_or_gt k 0 with hk | hk
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
    obtain ⟨j, hj, hjm⟩ := exists_walkMinL_eq (prefixList ω n)
    rw [prefixList_length] at hj
    rw [Lpos_prefixList ω hj] at hjm
    obtain ⟨β, hβ, hβj⟩ := hitTimeL_le_of_le ω (T := j) (i := m) (by omega)
    refine ⟨β, by omega, ?_, ?_, ?_⟩
    · rw [xStage_left_eq ω hβ (by omega)]
    · rw [xStage_left_eq ω hβ (by omega)]
    · exact busemannFn_left_self ω hS hx hβ hT (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
    have hm0 : m ≠ 0 := by omega
    obtain ⟨j, hj, hjm⟩ := exists_walkMinR_eq (prefixList ω n)
    rw [prefixList_length] at hj
    rw [Rw_prefixList_walkAt ω hj] at hjm
    obtain ⟨β, hβ, hβj⟩ := hitTimeR_le_of_le ω (T := j) (i := m) (by omega)
    refine ⟨β, by omega, ?_, ?_, ?_⟩
    · rw [xStage_right_eq ω hm0 hβ (by omega)]
    · rw [xStage_right_eq ω hm0 hβ (by omega)]
    · exact busemannFn_right_self ω hS hx hm0 hβ hT (by omega)


/-- **Case (A) value.**  If `s` is a time of the walk `Z` (stage `T'`, critical) at which `L` is at
the level `-i` and never below it before, the Busemann value `X(-i)` plus `cutBase` is the stage
distance from `u_s` to the apex. -/
theorem busemannFn_left_stage (Z : ℕ → Step) (hS : (simultaneousRunningMinTimes Z).Infinite)
    (hx : ∀ j, (xVertex Z j).isSome) {T' : ℕ} (hT : IsCriticalAt (prefixList Z T')) {s i : ℕ}
    (hs : s ≤ T') (hL : Lpos (prefixList Z T') s = -(i : ℤ))
    (hmin : ∀ r, r ≤ s → -(i : ℤ) ≤ Lpos (prefixList Z T') r) :
    busemannFn Z (-(i : ℤ)) + cutBase Z T' =
      ((DirectedDistances.sdp (uVtx (prefixList Z T') s)
        (uVtx (prefixList Z T') T')).toNat : ℤ) := by
  rw [Lpos_prefixList Z hs] at hL
  obtain ⟨τ, hτ, hτs⟩ := hitTimeL_le_of_le Z (T := s) (i := i) (by omega)
  have hτ' := (hitTimeL_eq_some_iff Z i τ).1 hτ
  have hLτ : Lpos (prefixList Z T') τ = -(i : ℤ) := by
    rw [Lpos_prefixList Z (by omega)]; exact hτ'.1
  have hu : uAt (prefixList Z T') τ = uAt (prefixList Z T') s := by
    refine uAt_of_level _ hτs (by rw [prefixList_length]; exact hs) (by rw [hLτ, Lpos_prefixList Z hs, hL])
      (fun r hr1 hr2 => ?_)
    rw [hLτ]; exact hmin r hr2
  have hv : uVtx (prefixList Z T') τ = uVtx (prefixList Z T') s := mullinVertex_ext' hu
  rw [busemannFn_left_self Z hS hx hτ hT (by omega), hv]
  ring

/-- **Case (B) value.**  If `s` is the first time `R` is at the level `-i ≠ 0`. -/
theorem busemannFn_right_stage (Z : ℕ → Step) (hS : (simultaneousRunningMinTimes Z).Infinite)
    (hx : ∀ j, (xVertex Z j).isSome) {T' : ℕ} (hT : IsCriticalAt (prefixList Z T')) {s i : ℕ}
    (hi : 1 ≤ i) (hs : s ≤ T') (hR : Rw (prefixList Z T') s = -(i : ℤ))
    (hfirst : ∀ r, r < s → -(i : ℤ) < Rw (prefixList Z T') r) :
    busemannFn Z (i : ℤ) + cutBase Z T' =
      ((DirectedDistances.sdp (uVtx (prefixList Z T') s)
        (uVtx (prefixList Z T') T')).toNat : ℤ) := by
  have hτ : hitTimeR Z i = some s := by
    rw [hitTimeR_eq_some_iff]
    refine ⟨by rw [← Rw_prefixList_walkAt Z hs]; exact hR, fun r hr => ?_⟩
    have := hfirst r hr
    rw [Rw_prefixList_walkAt Z (by omega : r ≤ T')] at this
    omega
  rw [busemannFn_right_self Z hS hx (by omega) hτ hT hs]
  ring


/-- **The normalising identity (6.35)**, deterministic form: if `τ = n + n'` is the first hit of the
level `-m` by `L` and `n'` is the first hit of `-m'` by the walk shifted at `n`, then the vertex
`x_{-m} = x^n_{-m'}` has the same window distance in both pictures, so that
`X^n(-m') + cutBase' = X(-m) + cutBase`. -/
theorem busemannFn_norm (ω : ℕ → Step) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ j, (xVertex ω j).isSome) {n n' T'' m m' : ℕ}
    (hS' : (simultaneousRunningMinTimes (shiftN n ω)).Infinite)
    (hx' : ∀ j, (xVertex (shiftN n ω) j).isSome)
    (hk : hitTimeL ω m = some (n + n')) (hk' : hitTimeL (shiftN n ω) m' = some n')
    (hT : IsCriticalAt (prefixList ω (n + (n' + T''))))
    (hT' : IsCriticalAt (prefixList (shiftN n ω) (n' + T''))) :
    busemannFn (shiftN n ω) (-(m' : ℤ)) + cutBase (shiftN n ω) (n' + T'') =
      busemannFn ω (-(m : ℤ)) + cutBase ω (n + (n' + T'')) := by
  have h1 := busemannFn_left_shifted ω hk hS hx (m := 0) (τ := 0) (hitTimeL_zero _)
    (T' := T'') (by rw [Nat.add_assoc]; exact hT) (Nat.zero_le _)
  have h2 := busemannFn_left_shifted (shiftN n ω) hk' hS' hx' (m := 0) (τ := 0)
    (hitTimeL_zero _) (T' := T'') hT' (Nat.zero_le _)
  rw [← shiftN_add'] at h2
  simp only [Nat.add_zero] at h1 h2
  rw [h1, h2, ← Nat.add_assoc]
  ring


theorem core_list' (ys zs xs : List Step) (hxs : xs ≠ []) {n : ℕ} (hn : n ≤ xs.length) (hn0 : n ≠ 0)
    (hys : ys = xs.take n) (hzs : zs = xs.drop n)
    {β : ℕ} (hβ : β ≤ n) (ha : (uVtx xs β).val ∈ (MullinTriangulation.ofWalk xs).lowerVertices)
    (p : Quiver.Path (uVtx xs β) (uVtx xs xs.length)) (hp : DirectedDistances.IsShortest p) :
    ∃ (t' j : ℕ), t' ≤ n ∧
      (∃ q : Quiver.Path (uVtx ys β) (uVtx ys t'), q.length = j) ∧
      uIdx xs t' ∈ (MullinTriangulation.ofWalk ys).upperVertices ∧
      ((∃ s i rl : ℕ, s ≤ zs.length ∧ Lpos zs s = -(i : ℤ) ∧
          (∀ r, r ≤ s → -(i : ℤ) ≤ Lpos zs r) ∧ walkMinL ys + i ≤ Lpos xs n ∧
          j + rl = p.length ∧
          DirectedDistances.sdp (uVtx zs s) (uVtx zs zs.length) ≤ rl) ∨
       (∃ s i rl : ℕ, s ≤ zs.length ∧ 1 ≤ i ∧ Rw zs s = -(i : ℤ) ∧
          (∀ r, r < s → -(i : ℤ) < Rw zs r) ∧ walkMinR ys + i ≤ Rw xs n ∧
          j + 1 + rl = p.length ∧
          DirectedDistances.sdp (uVtx zs s) (uVtx zs zs.length) ≤ rl)) := by
  subst hys hzs
  exact core_list xs hxs hn hn0 hβ ha p hp


/-- **Normalising identity (6.35) in the prefix variables.**  Let `τ` be the first hit of the level
`walkMinL(m_n) - 1 = -σ_0 - 1` by `L`; it lies after `n`, and `x_{-σ_0-1} = x^n_{-σ_n-1}`. -/
theorem busemannFn_norm_prefix (ω : ℕ → Step) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ j, (xVertex ω j).isSome) {n T' τ : ℕ}
    (hS' : (simultaneousRunningMinTimes (shiftN n ω)).Infinite)
    (hx' : ∀ j, (xVertex (shiftN n ω) j).isSome)
    (hτ : hitTimeL ω ((-walkMinL (prefixList ω n)).toNat + 1) = some τ) (hτT : τ ≤ n + T')
    (hT : IsCriticalAt (prefixList ω (n + T')))
    (hT' : IsCriticalAt (prefixList (shiftN n ω) T')) :
    busemannFn (shiftN n ω) (-(Lpos (prefixList ω n) n - walkMinL (prefixList ω n)) - 1) +
        cutBase (shiftN n ω) T' =
      busemannFn ω (walkMinL (prefixList ω n) - 1) + cutBase ω (n + T') := by
  have hge : ∀ j, j ≤ n → walkMinL (prefixList ω n) ≤ (walkAt ω j).1 := by
    intro j hj
    have := walkMinL_le_Lpos (prefixList ω n) (t := j) (by rw [prefixList_length]; exact hj)
    rwa [Lpos_prefixList ω hj] at this
  have hmin0 : walkMinL (prefixList ω n) ≤ 0 := walkMinL_le_zero _
  have hLn : Lpos (prefixList ω n) n = (walkAt ω n).1 := Lpos_prefixList ω le_rfl
  have hτ' := (hitTimeL_eq_some_iff ω _ τ).1 hτ
  have hnτ : n < τ := by
    by_contra hcon
    have := hge τ (by omega)
    have h1 := hτ'.1
    omega
  obtain ⟨n', rfl⟩ : ∃ n', τ = n + n' := ⟨τ - n, by omega⟩
  obtain ⟨T'', rfl⟩ : ∃ T'', T' = n' + T'' := ⟨T' - n', by omega⟩
  have hadd := walkAt_add ω n n'
  have hk' : hitTimeL (shiftN n ω)
      ((Lpos (prefixList ω n) n - walkMinL (prefixList ω n)).toNat + 1) = some n' := by
    rw [hitTimeL_eq_some_iff]
    have hgt := hge n le_rfl
    refine ⟨?_, fun j hj => ?_⟩
    · have h1 := hτ'.1
      rw [hadd] at h1
      simp only at h1
      omega
    · have h1 := walkAt_fst_gt_of_lt_hitTimeL hτ (n + j) (by omega)
      rw [walkAt_add ω n j] at h1
      simp only at h1
      have hgt := hge n le_rfl
      omega
  have := busemannFn_norm ω hS hx hS' hx' hτ hk' hT hT'
  have hm1 : (-(((-walkMinL (prefixList ω n)).toNat + 1 : ℕ) : ℤ)) =
      walkMinL (prefixList ω n) - 1 := by omega
  have hm2 : (-((((Lpos (prefixList ω n) n - walkMinL (prefixList ω n)).toNat + 1 : ℕ)) : ℤ)) =
      -(Lpos (prefixList ω n) n - walkMinL (prefixList ω n)) - 1 := by
    have hgt := hge n le_rfl
    omega
  rw [hm1] at this
  rw [hm2] at this
  exact this


theorem walkMinL_prefix_le (ω : ℕ → Step) {n T : ℕ} (hnT : n ≤ T) :
    walkMinL (prefixList ω T) ≤ walkMinL (prefixList ω n) := by
  obtain ⟨j, hj, hjm⟩ := exists_walkMinL_eq (prefixList ω n)
  rw [prefixList_length] at hj
  rw [← hjm, Lpos_prefixList ω hj, ← Lpos_prefixList ω (by omega : j ≤ T)]
  exact walkMinL_le_Lpos _ (by rw [prefixList_length]; omega)

theorem walkMinR_prefix_le (ω : ℕ → Step) {n T : ℕ} (hnT : n ≤ T) :
    walkMinR (prefixList ω T) ≤ walkMinR (prefixList ω n) := by
  obtain ⟨j, hj, hjm⟩ := exists_walkMinR_eq (prefixList ω n)
  rw [prefixList_length] at hj
  rw [← hjm, Rw_prefixList_walkAt ω hj, ← Rw_prefixList_walkAt ω (by omega : j ≤ T)]
  exact walkMinR_le_Rw _ (by rw [prefixList_length]; omega)

/-- **Theorem 6.4 (1), deterministic core** (`sec6_64_key`, design §2.3), with the goodness of the
shifted walk as explicit hypotheses (discharged by `shift_good` in `sec6_64_key`).  For `ω` with infinitely
many simultaneous running minima and all `x_j` defined (also for the walk shifted at `n`), every
vertex `x_k`, `-σ_0 ≤ k ≤ σ^R_0`, of `lowerVertices(m_{0,n})` has a vertex `b` of `upperVertices(m_{0,n})`
and `κ ∈ [-σ_n, σ^R_n]` with
`sdp_{m_{0,n}}(x_k, b) ≤ X(k) - X^n(κ) + X^n(-σ_n-1) - X(-σ_0-1)`;
here `σ_0 = -min L`, `σ_n = L(n) - min L`, `σ^R_n = R(n) - min R`, `X = busemannFn ω` and
`X^n = busemannFn (shiftN n ω)`. -/
theorem sec6_64_key_of_good (ω : ℕ → Step) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ j, (xVertex ω j).isSome) {n : ℕ} (hn : 1 ≤ n)
    (hS' : (simultaneousRunningMinTimes (shiftN n ω)).Infinite)
    (hx' : ∀ j, (xVertex (shiftN n ω) j).isSome) {k : ℤ}
    (hk1 : walkMinL (prefixList ω n) ≤ k) (hk2 : k ≤ -walkMinR (prefixList ω n))
    (a : MullinVertex (prefixList ω n)) (ha : a.val = xStage (prefixList ω n) k) :
    ∃ (b : MullinVertex (prefixList ω n)) (κ : ℤ) (d : ℕ),
      b.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).upperVertices ∧
      -(Lpos (prefixList ω n) n - walkMinL (prefixList ω n)) ≤ κ ∧
      κ ≤ Rw (prefixList ω n) n - walkMinR (prefixList ω n) ∧
      DirectedDistances.sdp a b = (d : ℕ∞) ∧
      (d : ℤ) ≤ busemannFn ω k - busemannFn (shiftN n ω) κ +
        busemannFn (shiftN n ω)
          (-(Lpos (prefixList ω n) n - walkMinL (prefixList ω n)) - 1) -
        busemannFn ω (walkMinL (prefixList ω n) - 1) := by
  obtain ⟨τ, hτ⟩ := hitTimeL_isSome_of_xVertex hx ((-walkMinL (prefixList ω n)).toNat + 1)
  obtain ⟨T, hTS, hTgt⟩ := hS.exists_gt (n + τ)
  obtain ⟨T', rfl⟩ : ∃ T', T = n + T' := ⟨T - n, by omega⟩
  have hT : IsCriticalAt (prefixList ω (n + T')) := (isCriticalAt_iff ω (by omega)).2 hTS
  have hS2 := isSRM_shift hTS (by omega : n < n + T')
  rw [show n + T' - n = T' by omega] at hS2
  have hT' : IsCriticalAt (prefixList (shiftN n ω) T') := (isCriticalAt_iff _ hS2.1).2 hS2
  have hnorm := busemannFn_norm_prefix ω hS hx hS' hx' hτ (by omega) hT hT'
  obtain ⟨β, hβn, hβy, hβx, hX⟩ := xk_data ω hS hx hT (by omega : n ≤ n + T') hk1 hk2
  have hlen : (prefixList ω (n + T')).length = n + T' := prefixList_length ω _
  have hxsne : prefixList ω (n + T') ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  have hlow : (uVtx (prefixList ω (n + T')) β).val ∈
      (MullinTriangulation.ofWalk (prefixList ω (n + T'))).lowerVertices := by
    refine (mem_lowerVertices_iff_exists_xStage hxsne).2 ⟨k, ?_, ?_, hβx⟩
    · exact (walkMinL_prefix_le ω (by omega : n ≤ n + T')).trans hk1
    · have := walkMinR_prefix_le ω (by omega : n ≤ n + T')
      omega
  have hreach : Nonempty (Quiver.Path (uVtx (prefixList ω (n + T')) β)
      (uVtx (prefixList ω (n + T')) (prefixList ω (n + T')).length)) :=
    path_of_rtg (stage_reach _ hT _ (uVtx (prefixList ω (n + T')) β).property) _ _ rfl
      (by simp only [uVtx_val]; exact (uAt_length _))
  obtain ⟨p, hp⟩ := DirectedDistances.exists_length_eq_sdp hreach
  have hpS := (DirectedDistances.isShortest_iff_length_eq_sdp p).2 hp
  have hys : prefixList ω n = (prefixList ω (n + T')).take n := (prefixList_take' ω (by omega)).symm
  have hzs : prefixList (shiftN n ω) T' = (prefixList ω (n + T')).drop n :=
    (prefixList_drop ω n T').symm
  obtain ⟨t', j, ht', ⟨q, hq⟩, hup, hcase⟩ := core_list' (prefixList ω n)
    (prefixList (shiftN n ω) T') (prefixList ω (n + T')) hxsne (by omega) (by omega) hys hzs hβn
    hlow p hpS
  have ha' : a = uVtx (prefixList ω n) β := mullinVertex_ext' (by rw [ha, hβy]; rfl)
  have e1 : uIdx (prefixList ω n) t' = uIdx (prefixList ω (n + T')) t' := by
    rw [hys]; exact uIdx_take _ ht'
  have hsdb : DirectedDistances.sdp a (uVtx (prefixList ω n) t') ≤ j := by
    rw [ha']
    exact (DirectedDistances.sdp_le_length q).trans (by rw [hq])
  have hfin : DirectedDistances.sdp a (uVtx (prefixList ω n) t') ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top j) hsdb
  have hdj : (DirectedDistances.sdp a (uVtx (prefixList ω n) t')).toNat ≤ j :=
    ENat.toNat_le_of_le_natCast hsdb
  have hupb : (uVtx (prefixList ω n) t').val ∈
      (MullinTriangulation.ofWalk (prefixList ω n)).upperVertices := by
    rw [uVtx_val, e1, hys]; rw [← hys]; exact hup
  have e2 : uVtx (prefixList ω (n + T')) (n + T') =
      uVtx (prefixList ω (n + T')) (prefixList ω (n + T')).length := by rw [hlen]
  have hsd : (DirectedDistances.sdp (uVtx (prefixList ω (n + T')) β)
      (uVtx (prefixList ω (n + T')) (n + T'))).toNat = p.length := by
    rw [e2, ← hp]; simp
  have hX' : busemannFn ω k = (p.length : ℤ) - cutBase ω (n + T') := by rw [hX, hsd]
  have hLn : Lpos (prefixList ω (n + T')) n = Lpos (prefixList ω n) n := by
    rw [Lpos_prefixList ω (by omega : n ≤ n + T'), Lpos_prefixList ω le_rfl]
  have hRn : Rw (prefixList ω (n + T')) n = Rw (prefixList ω n) n := by
    rw [Rw_prefixList_walkAt ω (by omega : n ≤ n + T'), Rw_prefixList_walkAt ω le_rfl]
  have hmL := walkMinL_le_Lpos (prefixList ω n) (t := n) (by rw [prefixList_length])
  have hmR := walkMinR_le_Rw (prefixList ω n) (t := n) (by rw [prefixList_length])
  have ez : uVtx (prefixList (shiftN n ω) T') T' =
      uVtx (prefixList (shiftN n ω) T') (prefixList (shiftN n ω) T').length := by
    rw [prefixList_length]
  rcases hcase with ⟨s, i, rl, hs, hL, hmin, hσ, hjr, hsdp⟩ | ⟨s, i, rl, hs, hi, hR, hfirst, hσ, hjr, hsdp⟩
  · rw [prefixList_length] at hs
    rw [prefixList_length] at hsdp
    have hval := busemannFn_left_stage (shiftN n ω) hS' hx' hT' hs hL hmin
    have hV : (DirectedDistances.sdp (uVtx (prefixList (shiftN n ω) T') s)
        (uVtx (prefixList (shiftN n ω) T') T')).toNat ≤ rl := ENat.toNat_le_of_le_natCast hsdp
    refine ⟨uVtx (prefixList ω n) t', -(i : ℤ), (DirectedDistances.sdp a (uVtx (prefixList ω n) t')).toNat,
      hupb, ?_, ?_, (ENat.natCast_toNat hfin).symm, ?_⟩
    · omega
    · omega
    · have h1 := hval
      omega
  · rw [prefixList_length] at hs
    rw [prefixList_length] at hsdp
    have hval := busemannFn_right_stage (shiftN n ω) hS' hx' hT' hi hs hR hfirst
    have hV : (DirectedDistances.sdp (uVtx (prefixList (shiftN n ω) T') s)
        (uVtx (prefixList (shiftN n ω) T') T')).toNat ≤ rl := ENat.toNat_le_of_le_natCast hsdp
    refine ⟨uVtx (prefixList ω n) t', (i : ℤ), (DirectedDistances.sdp a (uVtx (prefixList ω n) t')).toNat,
      hupb, ?_, ?_, (ENat.natCast_toNat hfin).symm, ?_⟩
    · omega
    · omega
    · have h1 := hval
      omega


/-- **Shift invariance of goodness**: if `ω` has infinitely many simultaneous running minima and all
`x_j`, so does the shifted walk `θ_n ω` (deterministic form of `ae_good_shift`). -/
theorem shift_good (ω : ℕ → Step) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ j, (xVertex ω j).isSome) (n : ℕ) :
    (simultaneousRunningMinTimes (shiftN n ω)).Infinite ∧
      ∀ j, (xVertex (shiftN n ω) j).isSome := by
  have key : ∀ N m : ℕ, ∃ T', N < T' ∧ IsSimultaneousRunningMin (shiftN n ω) T' ∧
      (walkAt (shiftN n ω) T').1 ≤ -(m : ℤ) ∧ (walkAt (shiftN n ω) T').2 ≤ -(m : ℤ) := by
    intro N m
    set c : ℕ := (walkAt ω n).1.natAbs + (walkAt ω n).2.natAbs + m + 1 with hc
    obtain ⟨t0, ht0⟩ := hitTimeL_isSome_of_xVertex hx c
    obtain ⟨t1, ht1⟩ := hitTimeR_isSome_of_xVertex hx (m := c) (by omega)
    obtain ⟨T, hTS, hTgt⟩ := hS.exists_gt (n + N + t0 + t1)
    have hTS' : IsSimultaneousRunningMin ω T := hTS
    have hsr := isSRM_shift hTS' (by omega : n < T)
    refine ⟨T - n, by omega, hsr, ?_, ?_⟩
    · have e := walkAt_add ω n (T - n)
      rw [show n + (T - n) = T by omega] at e
      have h1 := (hitTimeL_eq_some_iff ω c t0).1 ht0
      have h2 := (hTS'.2 t0 (by omega)).1
      have h3 := congrArg Prod.fst e
      simp only at h3
      omega
    · have e := walkAt_add ω n (T - n)
      rw [show n + (T - n) = T by omega] at e
      have h1 := (hitTimeR_eq_some_iff ω c t1).1 ht1
      have h2 := (hTS'.2 t1 (by omega)).2
      have h3 := congrArg Prod.snd e
      simp only at h3
      omega
  refine ⟨Set.infinite_of_forall_exists_gt fun N => ?_, fun j => ?_⟩
  · obtain ⟨T', hT', hs, -⟩ := key N 0
    exact ⟨T', hs, hT'⟩
  · rw [xVertex_isSome_iff]
    rcases lt_trichotomy j 0 with hj | hj | hj
    · right; right
      refine ⟨hj, ?_⟩
      obtain ⟨T', -, -, hL, -⟩ := key 0 (-j).toNat
      obtain ⟨t, ht, -⟩ := hitTimeL_le_of_le (shiftN n ω) (T := T') (i := (-j).toNat) hL
      rw [ht]; rfl
    · left; exact hj
    · right; left
      refine ⟨hj, ?_⟩
      obtain ⟨T', -, -, -, hR⟩ := key 0 j.toNat
      obtain ⟨t, ht, -⟩ := hitTimeR_le_of_le (shiftN n ω) (T := T') (i := j.toNat) hR
      rw [ht]; rfl


/-- **Theorem 6.4 (1), deterministic core** (`sec6_64_key`, design §2.3).  For `ω` with infinitely
many simultaneous running minima and all `x_j` defined, every vertex `x_k`, `-σ_0 ≤ k ≤ σ^R_0`, of
`lowerVertices(m_{0,n})` has a vertex `b` of `upperVertices(m_{0,n})` and `κ ∈ [-σ_n, σ^R_n]` with
`sdp_{m_{0,n}}(x_k, b) ≤ X(k) - X^n(κ) + X^n(-σ_n-1) - X(-σ_0-1)`;
here `σ_0 = -min L`, `σ_n = L(n) - min L`, `σ^R_n = R(n) - min R`, `X = busemannFn ω`,
`X^n = busemannFn (shiftN n ω)` (the critical time `T ≥ n` of the paper is chosen inside the proof). -/
theorem sec6_64_key (ω : ℕ → Step) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ j, (xVertex ω j).isSome) {n : ℕ} (hn : 1 ≤ n) {k : ℤ}
    (hk1 : walkMinL (prefixList ω n) ≤ k) (hk2 : k ≤ -walkMinR (prefixList ω n))
    (a : MullinVertex (prefixList ω n)) (ha : a.val = xStage (prefixList ω n) k) :
    ∃ (b : MullinVertex (prefixList ω n)) (κ : ℤ) (d : ℕ),
      b.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).upperVertices ∧
      -(Lpos (prefixList ω n) n - walkMinL (prefixList ω n)) ≤ κ ∧
      κ ≤ Rw (prefixList ω n) n - walkMinR (prefixList ω n) ∧
      DirectedDistances.sdp a b = (d : ℕ∞) ∧
      (d : ℤ) ≤ busemannFn ω k - busemannFn (shiftN n ω) κ +
        busemannFn (shiftN n ω)
          (-(Lpos (prefixList ω n) n - walkMinL (prefixList ω n)) - 1) -
        busemannFn ω (walkMinL (prefixList ω n) - 1) :=
  sec6_64_key_of_good ω hS hx hn (shift_good ω hS hx n).1 (shift_good ω hS hx n).2 hk1 hk2 a ha


/-- **`sec6_64_key` for every vertex of `lowerVertices`** (the form consumed by S6-J): every vertex `v`
of `lowerVertices(m_{0,n})` is `x_k`, `-σ_0 ≤ k ≤ σ^R_0`, a vertex `a` of `m_{0,n}`, and the
inequality of `sec6_64_key` holds for it. -/
theorem sec6_64_key_lower (ω : ℕ → Step) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ j, (xVertex ω j).isSome) {n : ℕ} (hn : 1 ≤ n) {v : ℕ}
    (hv : v ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices) :
    ∃ (k : ℤ) (a b : MullinVertex (prefixList ω n)) (κ : ℤ) (d : ℕ),
      walkMinL (prefixList ω n) ≤ k ∧ k ≤ -walkMinR (prefixList ω n) ∧ a.val = v ∧
      b.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).upperVertices ∧
      -(Lpos (prefixList ω n) n - walkMinL (prefixList ω n)) ≤ κ ∧
      κ ≤ Rw (prefixList ω n) n - walkMinR (prefixList ω n) ∧
      DirectedDistances.sdp a b = (d : ℕ∞) ∧
      (d : ℤ) ≤ busemannFn ω k - busemannFn (shiftN n ω) κ +
        busemannFn (shiftN n ω)
          (-(Lpos (prefixList ω n) n - walkMinL (prefixList ω n)) - 1) -
        busemannFn ω (walkMinL (prefixList ω n) - 1) := by
  have hne : prefixList ω n ≠ [] := by
    intro h
    have := prefixList_length ω n
    rw [h] at this; simp at this; omega
  obtain ⟨k, hk1, hk2, hkv⟩ := lowerVertices_subset_xStage hne hv
  obtain ⟨T, hTS, hTgt⟩ := hS.exists_gt n
  have hT : IsCriticalAt (prefixList ω T) := (isCriticalAt_iff ω (by omega)).2 hTS
  obtain ⟨β, -, hβy, -, -⟩ := xk_data ω hS hx hT (by omega : n ≤ T) hk1 hk2
  obtain ⟨b, κ, d, h1, h2, h3, h4, h5⟩ := sec6_64_key ω hS hx hn hk1 hk2
    (uVtx (prefixList ω n) β) (by rw [uVtx_val, hβy])
  exact ⟨k, uVtx (prefixList ω n) β, b, κ, d, hk1, hk2, by rw [uVtx_val, ← hβy, hkv], h1, h2, h3, h4, h5⟩

end DirectedUST.Internal
