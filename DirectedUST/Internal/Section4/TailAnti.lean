module

public import DirectedUST.Internal.Section4.Additivity

/-!
# `Fsig_antitone` (packet S4E, part 3)

The σ-algebras `Fsig m` (`F_{m+1}` of (4.18)) decrease.  Everywhere (not only almost surely), by the
junk-consistent definition of `kIdx` (AUTO-23):

`stageData_succ`: the stage data `(Z|[T_{k_{m+2}},∞), Z(T_{k_{m+2}}), SDP(u_0,u_{T_{k_{m+2}}}))` is a
function `gStep m` of the stage data at `k_{m+1}`, namely the data of the shifted walk
`Z' = Z|[T_{k_{m+1}},∞)` at the (shifted-level) stage `-(m+2) - L(T_{k_{m+1}})`, with the position
and the distance added (excursion additivity `fdist_add`).  `gStep m` is measurable
(`measurable_gStep`), which gives `Fsig_antitone`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

theorem shiftN_add' (a b : ℕ) (ω : ℕ → Step) : shiftN (a + b) ω = shiftN b (shiftN a ω) := by
  funext i; simp only [shiftN]; rw [add_assoc]

theorem shiftN_zero' (ω : ℕ → Step) : shiftN 0 ω = ω := by
  funext i; simp [shiftN]

theorem walkAt_fst_succ_ge (Z : ℕ → Step) (n : ℕ) :
    (walkAt Z n).1 - 1 ≤ (walkAt Z (n + 1)).1 := by
  rw [walkAt_succ_eq]
  have := (vec_fst_bound (Z n)).1
  simp only
  omega

theorem walkAt_fst_gt_of_ne (Z : ℕ → Step) {M : ℕ} (hM : 0 < M) :
    ∀ j, (∀ j' ≤ j, (walkAt Z j').1 ≠ -(M : ℤ)) → -(M : ℤ) < (walkAt Z j).1 := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [walkAt_zero_eq]
    simp only
    omega
  | succ j ih =>
    intro h
    have h1 := ih (fun j' hj' => h j' (by omega))
    have h2 := h (j + 1) le_rfl
    have h3 := walkAt_fst_succ_ge Z j
    omega

theorem tauE_zero (ω : ℕ → Step) : tauE ω 0 = 0 := by
  have : hitTimeL ω 0 = some 0 :=
    (hitTimeL_eq_some_iff ω 0 0).2 ⟨by simp [walkAt_zero_eq], fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  unfold tauE
  rw [this]
  rfl

theorem tauE_pos (ω : ℕ → Step) {M : ℕ} (hM : 0 < M) : 0 < tauE ω M := by
  unfold tauE
  cases hh : hitTimeL ω M with
  | none => simp
  | some n =>
    simp only [Option.elim]
    have h1 := ((hitTimeL_eq_some_iff ω M n).1 hh).1
    have : n ≠ 0 := by
      rintro rfl
      rw [walkAt_zero_eq] at h1
      simp only at h1
      omega
    exact_mod_cast Nat.pos_of_ne_zero this

theorem fst_gt_of_lt_tauE {ω : ℕ → Step} {M j : ℕ} (h : (j : ℕ∞) < tauE ω M) :
    -(M : ℤ) < (walkAt ω j).1 := by
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · rw [tauE_zero] at h; simp at h
    · exact hM
  apply walkAt_fst_gt_of_ne ω hM
  intro j' hj'
  cases hh : hitTimeL ω M with
  | none => exact (hitTimeL_eq_none_iff ω M).1 hh j'
  | some n =>
    have h' := h
    unfold tauE at h'
    rw [hh] at h'
    simp only [Option.elim] at h'
    have hjn : j < n := by exact_mod_cast h'
    exact ((hitTimeL_eq_some_iff ω M n).1 hh).2 j' (by omega)

/-- Hitting time of the level `-M` after a time `T` before which the walk stays above `-M`. -/
theorem tauE_shift (ω : ℕ → Step) {T M : ℕ} (h : ∀ j ≤ T, -(M : ℤ) < (walkAt ω j).1) :
    tauE ω M = (T : ℕ∞) + tauE (shiftN T ω) ((M : ℤ) + (walkAt ω T).1).toNat := by
  have hpos : (0 : ℤ) < M + (walkAt ω T).1 := by have := h T le_rfl; omega
  set M' := ((M : ℤ) + (walkAt ω T).1).toNat with hM'
  have hM'z : (M' : ℤ) = M + (walkAt ω T).1 := Int.toNat_of_nonneg hpos.le
  have hW : ∀ t, (walkAt ω (T + t)).1 = (walkAt ω T).1 + (walkAt (shiftN T ω) t).1 := fun t => by
    rw [walkAt_add]
  unfold tauE
  cases hs : hitTimeL (shiftN T ω) M' with
  | some τ' =>
    have hs' := (hitTimeL_eq_some_iff _ _ _).1 hs
    have : hitTimeL ω M = some (T + τ') := by
      rw [hitTimeL_eq_some_iff]
      refine ⟨by rw [hW]; omega, fun j hj => ?_⟩
      by_cases hjT : j ≤ T
      · have := h j hjT; omega
      · obtain ⟨j', rfl⟩ : ∃ j', j = T + j' := ⟨j - T, by omega⟩
        have := hs'.2 j' (by omega)
        rw [hW]; omega
    rw [this]; simp
  | none =>
    have hs' := (hitTimeL_eq_none_iff _ _).1 hs
    have : hitTimeL ω M = none := by
      rw [hitTimeL_eq_none_iff]
      intro n
      by_cases hn : n ≤ T
      · have := h n hn; omega
      · obtain ⟨n', rfl⟩ : ∃ n', n = T + n' := ⟨n - T, by omega⟩
        have := hs' n'
        rw [hW]; omega
    rw [this]; simp

theorem tauE_ne_top_pred {ω : ℕ → Step} {n : ℕ} (h : tauE ω (n + 1) ≠ ⊤) : tauE ω n ≠ ⊤ := by
  unfold tauE at h
  cases hh : hitTimeL ω (n + 1) with
  | none => rw [hh] at h; simp at h
  | some i =>
    have h1 := ((hitTimeL_eq_some_iff ω (n + 1) i).1 hh).1
    obtain ⟨n', -, hn'⟩ := exists_le_hit ω n i (by rw [h1]; push_cast; omega)
    exact tauE_ne_top_of_hit ⟨n', hn'⟩

/-! ### `kRaw` -/

theorem srmTime_ge' {Z : ℕ → Step} : ∀ k, srmTime k Z ≠ ⊤ → (k : ℕ∞) ≤ srmTime k Z := by
  intro k
  induction k with
  | zero => intro _; simp [srmTime_zero]
  | succ k ih =>
    intro h
    have hk : srmTime k Z ≠ ⊤ := ne_top_of_le_ne_top h (srmTime_mono_of_le (Nat.le_succ k))
    have h' : nextSRM (srmTime k Z) Z ≠ ⊤ := by rw [← srmTime_succ_eq]; exact h
    obtain ⟨m, hm, hlt, -⟩ := nextSRM_spec h'
    have h1 := ih hk
    rw [srmTime_succ_eq, hm]
    have : (k : ℕ∞) < m := lt_of_le_of_lt h1 hlt
    exact_mod_cast this

theorem kRaw_bdd {ω : ℕ → Step} {M : ℕ} (hτ : tauE ω M ≠ ⊤) :
    BddAbove {k : ℕ | srmTime k ω < tauE ω M} := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hτ
  refine ⟨n, fun k hk => ?_⟩
  have h1 := srmTime_ge' k (ne_top_of_lt (hn ▸ hk))
  have h2 : (k : ℕ∞) < n := by rw [hn]; exact lt_of_le_of_lt h1 hk
  exact_mod_cast h2.le

theorem kRaw_mem {ω : ℕ → Step} {M : ℕ} (hτ : tauE ω M ≠ ⊤) (h0 : 0 < tauE ω M) :
    srmTime (kRaw M ω) ω < tauE ω M :=
  Nat.sSup_mem (s := {k : ℕ | srmTime k ω < tauE ω M}) ⟨0, by simpa [srmTime_zero] using h0⟩
    (kRaw_bdd hτ)

theorem le_kRaw {ω : ℕ → Step} {M K : ℕ} (hτ : tauE ω M ≠ ⊤) (hK : srmTime K ω < tauE ω M) :
    K ≤ kRaw M ω := le_csSup (kRaw_bdd hτ) hK

theorem stageTime_eq_of_ne_top {ω : ℕ → Step} {n : ℕ} (h : tauE ω (n + 1) ≠ ⊤) :
    stageTime (n + 1) ω = (srmTime (kRaw (n + 1) ω) ω).toNat := by
  unfold stageTime; rw [kIdx_succ_of_ne_top h]

theorem stageTime_lt {ω : ℕ → Step} {n : ℕ} (h : tauE ω (n + 1) ≠ ⊤) :
    ((stageTime (n + 1) ω : ℕ) : ℕ∞) < tauE ω (n + 1) := by
  rw [stageTime_eq_of_ne_top h]
  have := kRaw_mem h (tauE_pos ω (Nat.succ_pos n))
  rwa [ENat.natCast_toNat (ne_top_of_lt this)]

/-- before the stage time `T_{k_n}` the walk stays above `-(n+1)` -/
theorem stage_fst_gt (n : ℕ) (ω : ℕ → Step) :
    ∀ j ≤ stageTime n ω, -((n : ℤ) + 1) < (walkAt ω j).1 := by
  induction n with
  | zero =>
    intro j hj
    have : stageTime 0 ω = 0 := by simp [stageTime, kIdx, srmTime_zero]
    rw [this] at hj
    obtain rfl : j = 0 := by omega
    rw [walkAt_zero_eq]; simp
  | succ n ih =>
    intro j hj
    by_cases h : tauE ω (n + 1) = ⊤
    · have : stageTime (n + 1) ω = stageTime n ω := by unfold stageTime; rw [kIdx_succ_of_top h]
      rw [this] at hj
      have := ih j hj
      push_cast
      omega
    · have hlt := stageTime_lt h
      have : (j : ℕ∞) < tauE ω (n + 1) := lt_of_le_of_lt (by exact_mod_cast hj) hlt
      have := fst_gt_of_lt_tauE this
      push_cast at this ⊢
      omega

/-! ### The stage step `gStep` -/

/-- the level, in the shifted walk, of the next stage `-(m+2)`, from the position `pos` -/
def ttLevel (m : ℕ) (pos : ℤ × ℤ) : ℕ := (((m + 2 : ℕ) : ℤ) + pos.1).toNat

/-- the time of the next stage in the shifted walk (`0` on `{τ = ⊤}`) -/
def ttStep (m : ℕ) (Z : ℕ → Step) (pos : ℤ × ℤ) : ℕ :=
  if tauE Z (ttLevel m pos) = ⊤ then 0 else (srmTime (kRaw (ttLevel m pos) Z) Z).toNat

/-- the stage step: data at `k_{m+1}` ↦ data at `k_{m+2}` -/
def gStep (m : ℕ) : (ℕ → Step) × ((ℤ × ℤ) × ℕ) → (ℕ → Step) × ((ℤ × ℤ) × ℕ) := fun x =>
  (shiftN (ttStep m x.1 x.2.1) x.1,
    (x.2.1.1 + (walkAt x.1 (ttStep m x.1 x.2.1)).1, x.2.1.2 + (walkAt x.1 (ttStep m x.1 x.2.1)).2),
    x.2.2 + fdist (prefixList x.1 (ttStep m x.1 x.2.1)))

theorem stageData_succ (m : ℕ) (ω : ℕ → Step) :
    (shiftN (stageTime (m + 2) ω) ω, walkAt ω (stageTime (m + 2) ω), stageDist (m + 2) ω) =
      gStep m (shiftN (stageTime (m + 1) ω) ω, walkAt ω (stageTime (m + 1) ω),
        stageDist (m + 1) ω) := by
  set T := stageTime (m + 1) ω with hT
  have hS := stage_fst_gt (m + 1) ω
  have hshift : tauE ω (m + 2) =
      (T : ℕ∞) + tauE (shiftN T ω) (ttLevel m (walkAt ω T)) :=
    tauE_shift ω (M := m + 2) (T := T) (fun j hj => by
      have := hS j hj; push_cast at this ⊢; omega)
  by_cases htop : tauE ω (m + 2) = ⊤
  · -- the junk case
    have hT' : stageTime (m + 2) ω = T := by
      unfold stageTime; rw [kIdx_succ_of_top htop]; rfl
    have hτ' : tauE (shiftN T ω) (ttLevel m (walkAt ω T)) = ⊤ := by
      by_contra hne
      rw [hshift] at htop
      exact hne (by
        rcases ENat.ne_top_iff_exists.1 hne with ⟨x, hx⟩
        rw [← hx] at htop
        exact absurd htop (by simp [← Nat.cast_add]))
    have h0 : ttStep m (shiftN T ω) (walkAt ω T) = 0 := by simp [ttStep, hτ']
    simp only [gStep, h0, hT', shiftN_zero', walkAt_zero_eq, add_zero, fdist_prefixList_zero]
    unfold stageDist
    rw [hT']
  · have htop1 : tauE ω (m + 1) ≠ ⊤ := tauE_ne_top_pred htop
    have hk1 := kRaw_mem htop1 (tauE_pos ω (Nat.succ_pos m))
    set k := kRaw (m + 1) ω with hk
    have hTk : srmTime k ω ≠ ⊤ := ne_top_of_lt hk1
    have hTeq : T = (srmTime k ω).toNat := stageTime_eq_of_ne_top htop1
    have hTcast : srmTime k ω = (T : ℕ∞) := by rw [hTeq, ENat.natCast_toNat hTk]
    have hτ'ne : tauE (shiftN T ω) (ttLevel m (walkAt ω T)) ≠ ⊤ := by
      intro hh; rw [hh] at hshift; simp at hshift; exact htop hshift
    have hMpos : 0 < ttLevel m (walkAt ω T) := by
      have := hS T le_rfl
      unfold ttLevel
      push_cast at this ⊢
      omega
    have hτ'pos := tauE_pos (shiftN T ω) hMpos
    set M' := ttLevel m (walkAt ω T) with hM'
    set Z' := shiftN T ω with hZ'
    set i := kRaw M' Z' with hi
    have hi_mem := kRaw_mem hτ'ne hτ'pos
    have hTfin : (T : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top T
    -- `T_{k + j}` in terms of the shifted walk
    have hadd : ∀ j, srmTime (k + j) ω = (T : ℕ∞) + srmTime j Z' := by
      intro j
      rw [srmTime_add, hTcast, ENat.toNat_natCast]
    have hiff : ∀ j, srmTime (k + j) ω < tauE ω (m + 2) ↔ srmTime j Z' < tauE Z' M' := by
      intro j
      rw [hadd, hshift]
      exact ENat.add_lt_add_iff_left hTfin
    have hgreat : IsGreatest {j : ℕ | srmTime j ω < tauE ω (m + 2)} (k + i) := by
      refine ⟨(hiff i).2 hi_mem, fun j hj => ?_⟩
      by_cases hjk : j ≤ k
      · omega
      · obtain ⟨d, rfl⟩ : ∃ d, j = k + d := ⟨j - k, by omega⟩
        have := le_kRaw hτ'ne ((hiff d).1 hj)
        omega
    have hk' : kRaw (m + 2) ω = k + i := hgreat.csSup_eq
    have hT'ne : srmTime (k + i) ω ≠ ⊤ := ne_top_of_lt ((hiff i).2 hi_mem)
    have hTi : srmTime i Z' ≠ ⊤ := ne_top_of_lt hi_mem
    have hT'toNat : stageTime (m + 2) ω = T + (srmTime i Z').toNat := by
      rw [stageTime_eq_of_ne_top htop, hk', hadd, ENat.toNat_add hTfin hTi]
      simp
    have htt : ttStep m Z' (walkAt ω T) = (srmTime i Z').toNat := by
      unfold ttStep
      rw [← hM']
      split_ifs with h
      · exact absurd h hτ'ne
      · rfl
    -- critical times
    have hcrit1 : IsCriticalAt (prefixList ω T) := by
      have := isCriticalAt_srmTime hTk
      rwa [← hTeq] at this
    have hcrit2 : IsCriticalAt (prefixList ω (T + (srmTime i Z').toNat)) := by
      have := isCriticalAt_srmTime hT'ne
      rwa [hadd, ENat.toNat_add hTfin hTi, ENat.toNat_natCast] at this
    rw [hT'toNat]
    simp only [gStep, htt]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact shiftN_add' _ _ _
    · simp only
      rw [walkAt_add]
    · simp only
      show fdist (prefixList ω (stageTime (m + 2) ω)) = fdist (prefixList ω T) + _
      rw [hT'toNat, fdist_add ω hcrit1 hcrit2]

/-! ### Measurability of `gStep` -/

theorem measurable_walkAt' (n : ℕ) : Measurable fun Z : ℕ → Step => walkAt Z n :=
  (Measurable.of_discrete (f := fun xs : List Step => (walkPos xs).getLastD (0, 0))).comp
    (measurable_prefixList n)

theorem measurable_gStep (m : ℕ) : Measurable (gStep m) := by
  refine measurable_from_prod_countable_left fun y => ?_
  obtain ⟨pos, D⟩ := y
  have htt : Measurable fun Z : ℕ → Step => ttStep m Z pos := by
    unfold ttStep
    have hset : MeasurableSet {Z : ℕ → Step | tauE Z (ttLevel m pos) = ⊤} :=
      measurable_tauE _ (measurableSet_singleton ⊤)
    refine Measurable.ite hset measurable_const ?_
    exact measurable_comp_nat (kRaw (ttLevel m pos)) (measurable_kRaw _)
      (fun k Z => (srmTime k Z).toNat)
      fun k => (measurable_from_top (f := ENat.toNat)).comp (measurable_srmTime k)
  unfold gStep
  refine Measurable.prodMk ?_ (Measurable.prodMk (Measurable.prodMk ?_ ?_) ?_)
  · exact measurable_comp_nat _ htt (fun n Z => shiftN n Z) fun n => measurable_shiftN n
  · exact measurable_comp_nat _ htt (fun n Z => pos.1 + (walkAt Z n).1)
      fun n => measurable_const.add ((measurable_fst).comp (measurable_walkAt' n))
  · exact measurable_comp_nat _ htt (fun n Z => pos.2 + (walkAt Z n).2)
      fun n => measurable_const.add ((measurable_snd).comp (measurable_walkAt' n))
  · exact measurable_comp_nat _ htt (fun n Z => D + fdist (prefixList Z n))
      fun n => measurable_const.add
        ((Measurable.of_discrete (f := fdist)).comp (measurable_prefixList n))

/-- **`Fsig_antitone`**: the σ-algebras `F_m` of (4.18) decrease. -/
theorem Fsig_antitone : Antitone Fsig := by
  refine antitone_nat_of_succ_le fun m => ?_
  have hfac : (fun ω : ℕ → Step =>
      (shiftN (stageTime (m + 1 + 1) ω) ω, walkAt ω (stageTime (m + 1 + 1) ω),
        stageDist (m + 1 + 1) ω)) =
      gStep m ∘ fun ω : ℕ → Step =>
        (shiftN (stageTime (m + 1) ω) ω, walkAt ω (stageTime (m + 1) ω), stageDist (m + 1) ω) := by
    funext ω
    exact stageData_succ m ω
  unfold Fsig
  rw [hfac, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_gStep m).comap_le

end DirectedUST.Internal
