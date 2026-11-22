module

public import DirectedUST.Internal.Section4.CutTransfer
public import DirectedUST.Internal.Section4.Stages

/-!
# Critical-time window transfer and excursion additivity (4.26) (packet S4E, part 2)

* `sdp_cut_transfer`: for critical times `a ≤ a + b` of `ω`, the infinite directed distance
  `d_∞(u_a, u_{a+b})` is the finite distance from `u_0` to the apex in the map of the shifted walk
  `prefixList (shiftN a ω) b` (from `sdp_uVtx_drop_apex_srm` and `sdp_stage_eq`);
* `fdist`: the finite distance `SDP(u_0, u_n)` of the map of a walk (the quantity of `stageDist`);
  `fdist_eq_sdp_inf` identifies it with the infinite distance at a critical stage;
* `fdist_add`: `SDP(u_0, u_{a+b}) = SDP(u_0, u_a) + SDP(u_a, u_{a+b})`, the second term being
  `fdist (prefixList (shiftN a ω) b)`;
* `fdist_srmTime_eq_sum` (**excursion additivity (4.26)**): `SDP(u_0, u_{T_j}) = Σ_{i < j} f (exc i ω)`
  with `f = fdist`, i.e. the `i`-th term is a function of the `i`-th excursion.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

/-- `SDP(u_0, u_n)` in the finite map of the walk `xs` (junk value `0` if unreachable). -/
def fdist (xs : List Step) : ℕ :=
  (MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u).getD 0

theorem stageDist_eq_fdist (m : ℕ) (ω : ℕ → Step) :
    stageDist m ω = fdist (prefixList ω (stageTime m ω)) := rfl

theorem isCriticalAt_of_srm (ω : ℕ → Step) {n : ℕ} (h : n = 0 ∨ IsSimultaneousRunningMin ω n) :
    IsCriticalAt (prefixList ω n) := by
  rcases h with rfl | h
  · exact isCriticalAt_prefixList_zero ω
  · exact (isCriticalAt_iff ω h.1).2 h

theorem srm_of_isCriticalAt (ω : ℕ → Step) {n : ℕ} (h : IsCriticalAt (prefixList ω n)) :
    n = 0 ∨ IsSimultaneousRunningMin ω n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl rfl
  · exact Or.inr ((isCriticalAt_iff ω hn).1 h)

theorem isCriticalAt_srmTime {ω : ℕ → Step} {k : ℕ} (h : srmTime k ω ≠ ⊤) :
    IsCriticalAt (prefixList ω (srmTime k ω).toNat) :=
  isCriticalAt_of_srm ω (srmTime_mem (ENat.natCast_toNat h).symm)

/-- the finite distance `SDP(u_0,u_n)` at a critical stage is the infinite one -/
theorem fdist_eq_sdp_inf (ω : ℕ → Step) {n : ℕ} (hn : IsCriticalAt (prefixList ω n)) :
    fdist (prefixList ω n) =
      (DirectedDistances.sdp (futureOrigin ω) (uVert ω n)).toNat := by
  have h0 : IsVert (prefixList ω n) 0 := Or.inl rfl
  have hu : stageEmb ω n ⟨(MullinTriangulation.ofWalk (prefixList ω n)).u, isVert_u _⟩ = uVert ω n :=
    FutureVertex.ext_val (by rw [uVert_val]; rfl)
  have hO : stageEmb ω n ⟨0, h0⟩ = futureOrigin ω := FutureVertex.ext_val rfl
  have h2 := sdp_stage_eq ω hn ⟨0, h0⟩ ⟨(MullinTriangulation.ofWalk (prefixList ω n)).u, isVert_u _⟩
  rw [hu, hO] at h2
  have h1 := reachable_cut ω hn (futureOrigin ω) (isVert_futureOrigin ω n)
  unfold fdist
  rw [dist_eq_sdp _ h0 (isVert_u _) (by rw [← h2]; exact h1)]
  simp only [Option.getD_some]
  rw [h2]

/-- Infinite additivity at a critical cut. -/
theorem sdp_inf_add (ω : ℕ → Step) {a N : ℕ} (ha : IsCriticalAt (prefixList ω a))
    (hN : IsCriticalAt (prefixList ω N)) (haN : a ≤ N) :
    (DirectedDistances.sdp (futureOrigin ω) (uVert ω N)).toNat =
      (DirectedDistances.sdp (futureOrigin ω) (uVert ω a)).toNat +
        (DirectedDistances.sdp (uVert ω a) (uVert ω N)).toNat := by
  by_cases hv : IsVert (prefixList ω a) (uVert ω N).val
  · have hS := ofWalk_wf (prefixList ω a)
    obtain ⟨zs, hzs⟩ := prefixList_append_of_le ω haN
    have hnew := (cutInv_append (prefixList ω a) zs ha.1 ha.2).active_new
    rw [← hzs] at hnew
    have hlt := IsVertT.lt hS ((isVert_iff_isVertT _ _).1 hv)
    rw [uVert_val] at hlt
    rcases hnew with h | h
    · have : uVert ω N = uVert ω a := FutureVertex.ext_val (by rw [uVert_val, uVert_val, h])
      rw [this]; simp
    · omega
  · have hreach := reachable_cut ω hN (uVert ω a)
      (isVert_mono ω haN (isVert_uVert ω a))
    have h := sdp_diff_at_cut ω ha (isVert_uVert ω a) hv (reachable_of_sdp_ne_top hreach)
    simp only [DirectedDistances.sdp_self, ENat.toNat_zero, Nat.cast_zero] at h
    omega

theorem uIdx_zero (xs : List Step) : uIdx xs 0 = 0 := by
  unfold uIdx uV; simp [List.take_zero]; rfl

theorem lpos_prefix_eq (ω : ℕ → Step) {n j : ℕ} (hj : j ≤ n) :
    Lpos (prefixList ω n) j = (walkAt ω j).1 := by
  unfold Lpos; rw [listWalkAt_prefixList ω hj]

theorem rw_prefix_eq (ω : ℕ → Step) {n j : ℕ} (hj : j ≤ n) :
    Rw (prefixList ω n) j = (walkAt ω j).2 := by
  unfold Rw; rw [listWalkAt_prefixList ω hj]

/-- **Critical-time window transfer**: the infinite directed distance from `u_a` to `u_{a+b}`, for
critical times `a ≤ a + b`, is the finite distance from `u_0` to the apex in the map of the shifted
prefix `prefixList (shiftN a ω) b`. -/
theorem sdp_cut_transfer (ω : ℕ → Step) {a b : ℕ} (ha : IsCriticalAt (prefixList ω a))
    (hab : IsCriticalAt (prefixList ω (a + b))) :
    DirectedDistances.sdp (uVert ω a) (uVert ω (a + b)) =
      DirectedDistances.sdp (uVtx (prefixList (shiftN a ω) b) 0)
        (uVtx (prefixList (shiftN a ω) b) b) := by
  have hlen : (prefixList ω (a + b)).length = a + b := prefixList_length _ _
  have hsrm := srm_of_isCriticalAt ω ha
  have hL : ∀ j ≤ a, Lpos (prefixList ω (a + b)) a ≤ Lpos (prefixList ω (a + b)) j := by
    intro j hj
    rw [lpos_prefix_eq ω (by omega), lpos_prefix_eq ω (by omega)]
    rcases hsrm with rfl | h
    · obtain rfl : j = 0 := by omega
      exact le_rfl
    · exact (h.2 j hj).1
  have hR : ∀ j ≤ a, Rw (prefixList ω (a + b)) a ≤ Rw (prefixList ω (a + b)) j := by
    intro j hj
    rw [rw_prefix_eq ω (by omega), rw_prefix_eq ω (by omega)]
    rcases hsrm with rfl | h
    · obtain rfl : j = 0 := by omega
      exact le_rfl
    · exact (h.2 j hj).2
  have h1 := sdp_uVtx_drop_apex_srm (prefixList ω (a + b)) (c := a) (by omega) hL hR
  have hd := prefixList_drop ω a b
  have hdl : (prefixList (shiftN a ω) b).length = b := prefixList_length _ _
  rw [hd, hdl] at h1
  have hs := sdp_stage_eq ω hab (uVtx (prefixList ω (a + b)) a) (uVtx (prefixList ω (a + b)) (a + b))
  have e1 : stageEmb ω (a + b) (uVtx (prefixList ω (a + b)) a) = uVert ω a := by
    apply FutureVertex.ext_val
    rw [uVert_val]
    change uIdx (prefixList ω (a + b)) a = _
    unfold uIdx uV
    rw [prefixList_take ω (by omega)]
  have e2 : stageEmb ω (a + b) (uVtx (prefixList ω (a + b)) (a + b)) = uVert ω (a + b) := by
    apply FutureVertex.ext_val
    rw [uVert_val]
    change (MullinTriangulation.ofWalk ((prefixList ω (a + b)).take (a + b))).u = _
    rw [List.take_of_length_le (by rw [hlen])]
  rw [e1, e2] at hs
  rw [hs]
  rw [hlen] at h1
  exact h1

/-- `SDP(u_0,u_{a+b}) = SDP(u_0,u_a) + SDP(u_a,u_{a+b})`, the second term read in the shifted
walk. -/
theorem fdist_add (ω : ℕ → Step) {a b : ℕ} (ha : IsCriticalAt (prefixList ω a))
    (hab : IsCriticalAt (prefixList ω (a + b))) :
    fdist (prefixList ω (a + b)) =
      fdist (prefixList ω a) + fdist (prefixList (shiftN a ω) b) := by
  rw [fdist_eq_sdp_inf ω hab, fdist_eq_sdp_inf ω ha, sdp_inf_add ω ha hab (by omega)]
  congr 1
  have ht := sdp_cut_transfer ω ha hab
  have hfin : DirectedDistances.sdp (uVert ω a) (uVert ω (a + b)) ≠ ⊤ := by
    have := reachable_cut ω hab (uVert ω a) (isVert_mono ω (by omega) (isVert_uVert ω a))
    exact this
  rw [ht] at hfin
  unfold fdist
  have h0 : IsVert (prefixList (shiftN a ω) b) 0 := Or.inl rfl
  have e0 : (⟨0, h0⟩ : MullinVertex (prefixList (shiftN a ω) b)) = uVtx (prefixList (shiftN a ω) b) 0 :=
    MullinVertex.eq_of_val (uIdx_zero _).symm
  have eu : (⟨(MullinTriangulation.ofWalk (prefixList (shiftN a ω) b)).u, isVert_u _⟩ :
      MullinVertex (prefixList (shiftN a ω) b)) = uVtx (prefixList (shiftN a ω) b) b := by
    apply MullinVertex.eq_of_val
    change _ = (MullinTriangulation.ofWalk ((prefixList (shiftN a ω) b).take b)).u
    rw [List.take_of_length_le (by rw [prefixList_length])]
  have hfin' : DirectedDistances.sdp (⟨0, h0⟩ : MullinVertex (prefixList (shiftN a ω) b))
      ⟨(MullinTriangulation.ofWalk (prefixList (shiftN a ω) b)).u, isVert_u _⟩ ≠ ⊤ := by
    rw [e0, eu]; exact hfin
  rw [dist_eq_sdp _ h0 (isVert_u _) hfin']
  simp only [Option.getD_some]
  rw [e0, eu, ht]

/-! ### Excursion additivity (4.26) -/

theorem fdist_prefixList_zero (ω : ℕ → Step) : fdist (prefixList ω 0) = 0 := by
  rw [fdist_eq_sdp_inf ω (isCriticalAt_prefixList_zero ω)]
  have : uVert ω 0 = futureOrigin ω := by
    apply FutureVertex.ext_val
    rw [uVert_val]
    have e : prefixList ω 0 = [] := rfl
    have := uIdx_zero (prefixList ω 0)
    unfold uIdx uV at this
    rw [e] at this ⊢
    simpa [futureOrigin] using this
  rw [this]; simp

theorem enat_add_sub_cancel (a b : ℕ∞) (ha : a ≠ ⊤) : a + b - a = b := by
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 ha
  induction b using ENat.recTopCoe with
  | top => simp
  | coe m => norm_cast; simp

theorem toNat_srmTime_succ {ω : ℕ → Step} (hZ : ∀ i, srmTime i ω ≠ ⊤) (j : ℕ) :
    (srmTime (j + 1) ω).toNat =
      (srmTime j ω).toNat + (srmTime 1 (shiftN (srmTime j ω).toNat ω)).toNat := by
  have h := srmTime_add j 1 ω
  have h1 : srmTime 1 (shiftN (srmTime j ω).toNat ω) ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at h
    exact hZ (j + 1) h
  rw [h, ENat.toNat_add (hZ j) h1]

theorem exc_eq_prefixList_shift {ω : ℕ → Step} (hZ : ∀ i, srmTime i ω ≠ ⊤) (j : ℕ) :
    exc j ω = prefixList (shiftN (srmTime j ω).toNat ω)
      (srmTime 1 (shiftN (srmTime j ω).toNat ω)).toNat := by
  have h := toNat_srmTime_succ hZ j
  have hsum := srmTime_add j 1 ω
  have h2 : (srmTime (j + 1) ω - srmTime j ω).toNat =
      (srmTime 1 (shiftN (srmTime j ω).toNat ω)).toNat := by
    rw [hsum, enat_add_sub_cancel _ _ (hZ j)]
  rw [exc_eq_block_srmTime, h2]
  rfl

/-- **Excursion additivity (4.26)**: `SDP(u_0, u_{T_j}) = Σ_{i < j} SDP(u_{T_i}, u_{T_{i+1}})`, with
`SDP(u_{T_i}, u_{T_{i+1}}) = fdist (exc i ω)` a function of the `i`-th excursion only. -/
theorem fdist_srmTime_eq_sum {ω : ℕ → Step} (hZ : ∀ i, srmTime i ω ≠ ⊤) (j : ℕ) :
    fdist (prefixList ω (srmTime j ω).toNat) = ((List.range j).map fun i => fdist (exc i ω)).sum := by
  induction j with
  | zero => simp [srmTime_zero, fdist_prefixList_zero]
  | succ j ih =>
    have h := toNat_srmTime_succ hZ j
    have hc1 := isCriticalAt_srmTime (hZ j)
    have hc2 := isCriticalAt_srmTime (hZ (j + 1))
    rw [h] at hc2 ⊢
    rw [fdist_add ω hc1 hc2, ih, List.range_succ, List.map_append, List.sum_append, ← exc_eq_prefixList_shift hZ j]
    simp

end DirectedUST.Internal
