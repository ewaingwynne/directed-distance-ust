module

public import DirectedUST.Internal.Section4.TailAnti
public import DirectedUST.Internal.Section4.ShiftLeft
public import DirectedUST.Internal.Lemma218.Basic
public import DirectedUST.Frozen.Boltzmann.IsA

/-!
# Lemma 4.5: factorization at a deterministic time and the stage cylinders (packet S4F)
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk
open scoped ENNReal

namespace DirectedUST.Internal

theorem srmTime_one_lt_iff (q : ℕ → Step) (t : ℕ∞) :
    srmTime 1 q < t ↔ ∃ j : ℕ, 1 ≤ j ∧ (j : ℕ∞) < t ∧ IsSimultaneousRunningMin q j := by
  rw [srmTime_succ_eq, srmTime_zero]
  constructor
  · intro h
    have hne : nextSRM 0 q ≠ ⊤ := ne_top_of_lt h
    obtain ⟨m, hm, -, hq⟩ := nextSRM_spec hne
    exact ⟨m, hq.1, hm ▸ h, hq⟩
  · rintro ⟨j, -, hj, hq⟩
    exact lt_of_le_of_lt (nextSRM_le (by exact_mod_cast hq.1) hq) hj

theorem Hset_eq (ℓ m : ℕ) : Hset ℓ m = {q | ¬ srmTime 1 q < tauE q (m - ℓ)} := by
  ext q
  simp only [Hset, Set.mem_ofPred_eq, srmTime_one_lt_iff]
  push Not
  rfl

theorem measurableSet_Hset (ℓ m : ℕ) : MeasurableSet (Hset ℓ m) := by
  rw [Hset_eq]
  exact (measurableSet_srm_lt_tauE 1 (m - ℓ)).compl

/-- **Lemma 4.5 (4.14)** (factorization at a deterministic time). -/
theorem lemma_4_5_factor (m ℓ r : ℕ) (_hℓ : ℓ < m) (w : List Step) (_hw : IsA ℓ r w)
    {E : Set (ℕ → Step)} (hE : MeasurableSet E) :
    walkLaw {ω | prefixList ω w.length = w ∧ shiftN w.length ω ∈ E ∩ Hset ℓ m} =
      (4⁻¹ : ℝ≥0∞) ^ w.length * walkLaw (E ∩ Hset ℓ m) := by
  have h := Prop35.walkLaw_inter_shift (Lemma218.depsBelow_cyl w) (hE.inter (measurableSet_Hset ℓ m))
  rw [Lemma218.walkLaw_cyl] at h
  exact h


theorem enat_nat_add_lt_add_iff (n : ℕ) (a b : ℕ∞) : (n : ℕ∞) + a < n + b ↔ a < b := by
  induction a using ENat.recTopCoe <;> induction b using ENat.recTopCoe <;> simp [← Nat.cast_add]

theorem srmTime_lt_succ {ω : ℕ → Step} (hZ : ∀ j, srmTime j ω ≠ ⊤) (k : ℕ) :
    srmTime k ω < srmTime (k + 1) ω := by
  have h' : nextSRM (srmTime k ω) ω ≠ ⊤ := by rw [← srmTime_succ_eq]; exact hZ _
  obtain ⟨m, hm, hlt, -⟩ := nextSRM_spec h'
  rw [srmTime_succ_eq, hm]; exact hlt

theorem strictMono_srmTime {ω : ℕ → Step} (hZ : ∀ j, srmTime j ω ≠ ⊤) :
    StrictMono fun k => srmTime k ω :=
  strictMono_nat_of_lt_succ (srmTime_lt_succ hZ)

theorem exists_srmTime_eq {ω : ℕ → Step} (hS : (simultaneousRunningMinTimes ω).Infinite) {n : ℕ}
    (h : n = 0 ∨ IsSimultaneousRunningMin ω n) : ∃ k, srmTime k ω = n := by
  classical
  rcases h with rfl | h
  · exact ⟨0, by simp [srmTime_zero]⟩
  · refine ⟨Nat.count (· ∈ simultaneousRunningMinTimes ω) n + 1, ?_⟩
    rw [srmTime_succ_eq_nth hS]
    have := Nat.nth_count (p := (· ∈ simultaneousRunningMinTimes ω)) (n := n) h
    rw [this]

theorem kRaw_eq_iff {ω : ℕ → Step} {M k0 : ℕ} (hZ : ∀ j, srmTime j ω ≠ ⊤) (hτ : tauE ω M ≠ ⊤)
    (hk0 : srmTime k0 ω < tauE ω M) :
    kRaw M ω = k0 ↔ ¬ srmTime (k0 + 1) ω < tauE ω M := by
  constructor
  · intro h hlt
    have := le_kRaw hτ hlt
    omega
  · intro h
    apply le_antisymm _ (le_kRaw hτ hk0)
    by_contra hgt
    have hgt : k0 + 1 ≤ kRaw M ω := by omega
    have hm := kRaw_mem hτ (lt_of_le_of_lt bot_le hk0)
    exact h (lt_of_le_of_lt ((strictMono_srmTime hZ).monotone hgt) hm)

/-- **Identification of the stage event.** -/
theorem stageTime_eq_iff_shift_mem {ω : ℕ → Step} {n ℓ r m : ℕ} (hm : 1 ≤ m) (hℓ : ℓ < m)
    (hZ : ∀ j, srmTime j ω ≠ ⊤) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hA : IsA ℓ r (prefixList ω n)) (hτ : tauE ω m ≠ ⊤) :
    stageTime m ω = n ↔ shiftN n ω ∈ Hset ℓ m := by
  obtain ⟨hpos, hmin⟩ := (Lemma218.isA_prefixList_iff ℓ r n ω).1 hA
  have hn : n = 0 ∨ IsSimultaneousRunningMin ω n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact Or.inl h0
    · refine Or.inr ⟨h0, fun j hj => ?_⟩
      have := hmin j hj
      rw [hpos]
      exact ⟨this.1, this.2⟩
  obtain ⟨k0, hk0⟩ := exists_srmTime_eq hS hn
  have hgt : ∀ j ≤ n, -(m : ℤ) < (walkAt ω j).1 := fun j hj => by
    have := (hmin j hj).1; omega
  have hT := tauE_shift ω hgt
  have hL : ((m : ℤ) + (walkAt ω n).1).toNat = m - ℓ := by
    rw [hpos]; simp only; omega
  rw [hL] at hT
  set q := shiftN n ω with hq
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hτpos : srmTime k0 ω < tauE ω (m' + 1) := by
    rw [hk0, hT]
    have hqpos : 0 < tauE q (m' + 1 - ℓ) := tauE_pos q (by omega)
    have hq0 : (0 : ℕ∞) ≠ ⊤ := by simp
    calc (n : ℕ∞) = n + 0 := by simp
      _ < n + tauE q (m' + 1 - ℓ) := (enat_nat_add_lt_add_iff n 0 _).2 hqpos
  have hst : stageTime (m' + 1) ω = n ↔ kRaw (m' + 1) ω = k0 := by
    rw [stageTime_eq_of_ne_top hτ]
    have hfin : srmTime (kRaw (m' + 1) ω) ω ≠ ⊤ := hZ _
    constructor
    · intro h
      apply (strictMono_srmTime hZ).injective
      show srmTime _ ω = srmTime _ ω
      rw [hk0, ← h, ENat.natCast_toNat hfin]
    · intro h
      rw [h, hk0]; simp
  rw [hst, kRaw_eq_iff hZ hτ hτpos, Hset_eq]
  have hadd := srmTime_add k0 1 ω
  rw [hk0, ENat.toNat_natCast] at hadd
  rw [hadd, hT, enat_nat_add_lt_add_iff]
  rfl


/-! ### The stage prefix and its cylinders -/

/-- the finite walk `Z|[0,T_{k_M}]` read at the stage -/
def stagePref (M : ℕ) (ω : ℕ → Step) : List Step := prefixList ω (stageTime M ω)

/-- the final position of the walk `w` -/
def endPos (w : List Step) : ℤ × ℤ := (walkPos w).getLastD (0, 0)

/-- `ℓ = -L(|w|)` -/
def ellW (w : List Step) : ℕ := (-(endPos w).1).toNat

/-- `r = -R(|w|)` -/
def rrW (w : List Step) : ℕ := (-(endPos w).2).toNat

/-- the stage data `(Z|[T_{k_{m+1}},∞), Z(T_{k_{m+1}}), SDP(u_0,u_{T_{k_{m+1}}}))` generating `Fsig m` -/
def stageData (m : ℕ) (ω : ℕ → Step) : (ℕ → Step) × (ℤ × ℤ) × ℕ :=
  (shiftN (stageTime (m + 1) ω) ω, walkAt ω (stageTime (m + 1) ω), stageDist (m + 1) ω)

theorem Fsig_eq_comap (m : ℕ) :
    Fsig m = MeasurableSpace.comap (stageData m) inferInstance := rfl

theorem measurable_stageData' (m : ℕ) : Measurable (stageData m) := measurable_stageData m

theorem measurable_stagePref (M : ℕ) : Measurable (stagePref M) :=
  measurable_comp_nat (stageTime M) (measurable_stageTime M) (fun n ω => prefixList ω n)
    measurable_prefixList

theorem measurableSet_listStep (S : Set (List Step)) : MeasurableSet S :=
  MeasurableSpace.measurableSet_top

theorem walkAt_eq_endPos (ω : ℕ → Step) (n : ℕ) : walkAt ω n = endPos (prefixList ω n) := rfl

theorem stageDist_eq_fdist' (M : ℕ) (ω : ℕ → Step) : stageDist M ω = fdist (stagePref M ω) := rfl

/-- the almost sure set on which the stage objects are well behaved -/
theorem ae_stage_good : ∀ᵐ ω ∂walkLaw, (∀ j, srmTime j ω ≠ ⊤) ∧
    (simultaneousRunningMinTimes ω).Infinite ∧ ∀ k, tauE ω k ≠ ⊤ := by
  filter_upwards [ae_all_iff.2 ae_srmTime_ne_top, DirectedUST.prop_3_5, ae_hit] with ω h1 h2 h3
  exact ⟨h1, h2, fun k => tauE_ne_top_of_hit (h3 k).1⟩

theorem isA_prefixList_of_srm {ω : ℕ → Step} {T : ℕ} (hmem : T = 0 ∨ IsSimultaneousRunningMin ω T) :
    IsA (ellW (prefixList ω T)) (rrW (prefixList ω T)) (prefixList ω T) := by
  have hw0 : walkAt ω 0 = (0, 0) := walkAt_zero_eq ω
  have hle : (walkAt ω T).1 ≤ 0 ∧ (walkAt ω T).2 ≤ 0 ∧
      ∀ j ≤ T, (walkAt ω T).1 ≤ (walkAt ω j).1 ∧ (walkAt ω T).2 ≤ (walkAt ω j).2 := by
    rcases hmem with h0 | hs
    · subst h0
      refine ⟨by rw [hw0], by rw [hw0], fun j hj => ?_⟩
      obtain rfl : j = 0 := by omega
      exact ⟨le_rfl, le_rfl⟩
    · have := hs.2 0 (Nat.zero_le _)
      rw [hw0] at this
      exact ⟨this.1, this.2, hs.2⟩
  obtain ⟨h1, h2, h3⟩ := hle
  have hell : (ellW (prefixList ω T) : ℤ) = -(walkAt ω T).1 := by
    unfold ellW; rw [← walkAt_eq_endPos]; omega
  have hrr : (rrW (prefixList ω T) : ℤ) = -(walkAt ω T).2 := by
    unfold rrW; rw [← walkAt_eq_endPos]; omega
  exact (Lemma218.isA_prefixList_iff _ _ T ω).2
      ⟨by ext <;> simp [hell, hrr], fun j hj => by
        have := h3 j hj; rw [hell, hrr]; omega⟩

/-- on the good set, the stage prefix is a walk of `A_{ℓ,r}` with `ℓ < M` -/
theorem isA_stagePref {ω : ℕ → Step} {M : ℕ} (hM : 1 ≤ M) (hZ : ∀ j, srmTime j ω ≠ ⊤)
    (hτ : tauE ω M ≠ ⊤) :
    IsA (ellW (stagePref M ω)) (rrW (stagePref M ω)) (stagePref M ω) ∧ ellW (stagePref M ω) < M := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  have hfin : srmTime (kRaw (n + 1) ω) ω ≠ ⊤ := hZ _
  have hTeq : srmTime (kRaw (n + 1) ω) ω = (stageTime (n + 1) ω : ℕ∞) := by
    rw [stageTime_eq_of_ne_top hτ, ENat.natCast_toNat hfin]
  have hmem := srmTime_mem hTeq
  refine ⟨isA_prefixList_of_srm hmem, ?_⟩
  have hlt := stageTime_lt hτ
  have h := fst_gt_of_lt_tauE hlt
  have hle : (walkAt ω (stageTime (n + 1) ω)).1 ≤ 0 := by
    rcases hmem with h0 | hs
    · rw [h0, walkAt_zero_eq]
    · have := (hs.2 0 (Nat.zero_le _)).1
      rwa [walkAt_zero_eq] at this
  unfold ellW stagePref endPos
  change (-(walkAt ω (stageTime (n + 1) ω)).1).toNat < n + 1
  omega

theorem measurableSet_stagePref_eq (M : ℕ) (w : List Step) :
    MeasurableSet {ω | stagePref M ω = w} :=
  measurable_stagePref M (measurableSet_singleton w)

open Classical in
/-- the mass of a stage cylinder intersected with a stage-data event (Lemma 4.5 + identification) -/
theorem walkLaw_stagePref_inter (m : ℕ) {B : Set ((ℕ → Step) × (ℤ × ℤ) × ℕ)} (hB : MeasurableSet B)
    (w : List Step) :
    walkLaw ({ω | stagePref (m + 1) ω = w} ∩ stageData m ⁻¹' B) =
      if IsA (ellW w) (rrW w) w ∧ ellW w < m + 1 then
        (4⁻¹ : ℝ≥0∞) ^ w.length *
          walkLaw ({q | (q, endPos w, fdist w) ∈ B} ∩ Hset (ellW w) (m + 1))
      else 0 := by
  have hEm : MeasurableSet {q : ℕ → Step | (q, endPos w, fdist w) ∈ B} :=
    (measurable_id.prodMk measurable_const) hB
  split_ifs with hgood
  · rw [← lemma_4_5_factor (m + 1) (ellW w) (rrW w) hgood.2 w hgood.1 hEm]
    apply measure_congr
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [ae_stage_good] with ω ⟨hZ, hS, hτ⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      have hlen : stageTime (m + 1) ω = w.length := by
        have := congrArg List.length h1
        simpa [stagePref, Lemma218.length_prefixList] using this
      have hpre : prefixList ω w.length = w := by rw [← hlen]; exact h1
      have hA : IsA (ellW w) (rrW w) (prefixList ω w.length) := by rw [hpre]; exact hgood.1
      have hsh : shiftN w.length ω ∈ Hset (ellW w) (m + 1) :=
        (stageTime_eq_iff_shift_mem (by omega) hgood.2 hZ hS hA (hτ _)).1 hlen
      refine ⟨hpre, ?_, hsh⟩
      have h2' := h2
      simp only [stageData, hlen, walkAt_eq_endPos, hpre, stageDist_eq_fdist', stagePref] at h2'
      exact h2'
    · rintro ⟨hpre, hE, hsh⟩
      have hA : IsA (ellW w) (rrW w) (prefixList ω w.length) := by rw [hpre]; exact hgood.1
      have hlen : stageTime (m + 1) ω = w.length :=
        (stageTime_eq_iff_shift_mem (by omega) hgood.2 hZ hS hA (hτ _)).2 hsh
      refine ⟨by simp only [stagePref, hlen]; exact hpre, ?_⟩
      simp only [stageData, hlen, walkAt_eq_endPos, hpre, stageDist_eq_fdist', stagePref]
      exact hE
  · rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_stage_good] with ω ⟨hZ, hS, hτ⟩ hω
    exact hgood (hω.1 ▸ isA_stagePref (by omega) hZ (hτ _))

end DirectedUST.Internal
