module

public import DirectedUST.Internal.Thm15.Measurable
public import DirectedUST.Internal.Thm15.Hit
public import DirectedUST.Frozen.Walk.IsSimultaneousRunningMin
public import Mathlib.Topology.Instances.ENat
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Stage times, stage distances and the σ-algebras `Fsig` (packet S4D, part 1)

Definitions of design `SEC45-design.md` §2.4 (Appendix B shapes): `tauE`, `kIdx` (`k_m`), `stageTime`
(`T_{k_m}`), `stageDist`, `Fsig` (`F_{m+1}` of (4.18)), `Hset` (`H_ℓ`, (4.12)), and the stage levels
`ellStage`, `rStage` (`-L`, `-R` at `T_{k_{m+1}}`) with the event `Em s m = {s ≤ ℓ, s ≤ r}`.

Proved here: measurability of all stage data (`measurable_stageData`), `Fsig_le`, `Em_meas`, and
`Em_tendsto` (`k_m ↑ ∞`, `L(T_{k_m}), R(T_{k_m}) → -∞` a.s., `ae_stage_levels`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

/-- `τ_m` as an extended natural number. -/
def tauE (ω : ℕ → Step) (m : ℕ) : ℕ∞ := (hitTimeL ω m).elim ⊤ (fun n => (n : ℕ∞))

/-- the raw index `max {k : T_k < τ_m}` (the junk value `0` when the set is unbounded). -/
def kRaw (m : ℕ) (ω : ℕ → Step) : ℕ := sSup {k : ℕ | srmTime k ω < tauE ω m}

/-- `k_m = max {k : T_k < τ_m}` (4.6).  On the null set `{τ_{m+1} = ⊤}` the junk value is defined
consistently across `m` (AUTO-23): `k_{m+1} := k_m` there. -/
def kIdx : ℕ → (ℕ → Step) → ℕ
  | 0, _ => 0
  | m + 1, ω => if tauE ω (m + 1) = ⊤ then kIdx m ω else kRaw (m + 1) ω

theorem kIdx_succ_of_ne_top {ω : ℕ → Step} {m : ℕ} (h : tauE ω (m + 1) ≠ ⊤) :
    kIdx (m + 1) ω = kRaw (m + 1) ω := by
  simp [kIdx, kRaw, h]

theorem kIdx_succ_of_top {ω : ℕ → Step} {m : ℕ} (h : tauE ω (m + 1) = ⊤) :
    kIdx (m + 1) ω = kIdx m ω := by
  simp [kIdx, h]

/-- the cut time `T_{k_m}` -/
def stageTime (m : ℕ) (ω : ℕ → Step) : ℕ := (srmTime (kIdx m ω) ω).toNat

/-- `SDP(u_0, u_{T_{k_m}})` -/
def stageDist (m : ℕ) (ω : ℕ → Step) : ℕ :=
  (MullinVertex.dist (prefixList ω (stageTime m ω)) 0
    (MullinTriangulation.ofWalk (prefixList ω (stageTime m ω))).u).getD 0

/-- `F_m = σ(Z|[T_{k_m},∞), SDP(u_0,u_{T_{k_m}}))` (4.18), indexed from `m+1`. -/
@[instance_reducible]
def Fsig (m : ℕ) : MeasurableSpace (ℕ → Step) :=
  MeasurableSpace.comap
    (fun ω => (shiftN (stageTime (m + 1) ω) ω, walkAt ω (stageTime (m + 1) ω), stageDist (m + 1) ω))
    inferInstance

/-- the event `H_ℓ` (4.12) -/
def Hset (ℓ m : ℕ) : Set (ℕ → Step) :=
  {q | ∀ j : ℕ, 1 ≤ j → (j : ℕ∞) < tauE q (m - ℓ) → ¬ IsSimultaneousRunningMin q j}

theorem isCoordStoppingTime_tauE (m : ℕ) : IsCoordStoppingTime (fun ω => tauE ω m) := by
  have := isCoordStoppingTime_hitTimeL m
  convert this using 2 with ω
  unfold tauE
  cases hitTimeL ω m <;> rfl

theorem measurable_tauE (m : ℕ) : Measurable fun ω => tauE ω m :=
  measurable_to_countable' fun n => by
    cases n with
    | top => exact (isCoordStoppingTime_tauE m).measurableSet_top
    | coe n => exact (isCoordStoppingTime_tauE m).measurableSet_eq n

theorem measurable_srmTime (k : ℕ) : Measurable (srmTime k : (ℕ → Step) → ℕ∞) :=
  measurable_to_countable' fun n => by
    cases n with
    | top => exact (isCoordStoppingTime_srmTime k).measurableSet_top
    | coe n => exact (isCoordStoppingTime_srmTime k).measurableSet_eq n

theorem measurableSet_srm_lt_tauE (k m : ℕ) : MeasurableSet {ω | srmTime k ω < tauE ω m} :=
  (measurable_srmTime k).prodMk (measurable_tauE m) (MeasurableSet.of_discrete (s := {p : ℕ∞ × ℕ∞ | p.1 < p.2}))

theorem measurable_prefixList (k : ℕ) : Measurable (fun ω : ℕ → Step => prefixList ω k) := by
  have h1 : Measurable (fun ω : ℕ → Step => (fun i : Fin k => ω i)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have h2 : Measurable (fun f : Fin k → Step => List.ofFn f) := Measurable.of_discrete
  have : (fun ω : ℕ → Step => prefixList ω k) = (fun f : Fin k → Step => List.ofFn f) ∘ (fun ω : ℕ → Step => (fun i : Fin k => ω i)) := by
    funext ω
    apply List.ext_getElem
    · simp [prefixList]
    · intro i h1 h2
      simp [prefixList]
  rw [this]; exact h2.comp h1

open Classical in
theorem sSup_nat_eq_toNat_iSup (s : Set ℕ) :
    sSup s = (⨆ k : ℕ, if k ∈ s then (k : ℕ∞) else 0).toNat := by
  by_cases hb : BddAbove s
  · have hle : ∀ k ∈ s, k ≤ sSup s := fun k hk => le_csSup hb hk
    have : (⨆ k : ℕ, if k ∈ s then (k : ℕ∞) else 0) = (sSup s : ℕ) := by
      apply le_antisymm
      · refine iSup_le fun k => ?_
        by_cases hk : k ∈ s
        · simp only [hk, ite_true]; exact_mod_cast hle k hk
        · simp only [hk, ite_false]; exact bot_le
      · by_cases hne : s.Nonempty
        · have hm := Nat.sSup_mem hne hb
          refine le_trans ?_ (le_iSup _ (sSup s))
          simp [hm]
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          subst hne
          simp
    rw [this]; rfl
  · have : (⨆ k : ℕ, if k ∈ s then (k : ℕ∞) else 0) = ⊤ := by
      rw [ENat.eq_top_iff_forall_gt]
      intro N
      obtain ⟨k, hk, hkN⟩ := not_bddAbove_iff.1 hb N
      refine lt_of_lt_of_le ?_ (le_iSup _ k)
      simp only [hk, ite_true]
      exact_mod_cast hkN
    rw [this, Nat.sSup_of_not_bddAbove hb]
    rfl

theorem measurable_comp_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (N : α → ℕ)
    (hN : Measurable N) (f : ℕ → α → β) (hf : ∀ n, Measurable (f n)) :
    Measurable fun ω => f (N ω) ω := by
  have : Measurable (fun p : ℕ × α => f p.1 p.2) := measurable_from_prod_countable_right hf
  exact this.comp (hN.prodMk measurable_id)

theorem measurable_sSup_nat {α : Type*} [MeasurableSpace α] (P : ℕ → Set α) (hP : ∀ k, MeasurableSet (P k)) :
    Measurable fun ω => sSup {k : ℕ | ω ∈ P k} := by
  classical
  have : (fun ω => sSup {k : ℕ | ω ∈ P k}) =
      fun ω => (⨆ k : ℕ, if k ∈ {k : ℕ | ω ∈ P k} then (k : ℕ∞) else 0).toNat :=
    funext fun ω => sSup_nat_eq_toNat_iSup _
  rw [this]
  have : BorelSpace ℕ∞ := ⟨borel_eq_top_of_countable.symm⟩
  refine (measurable_from_top (f := ENat.toNat)).comp ?_
  refine Measurable.iSup fun k => ?_
  exact Measurable.ite (hP k) measurable_const measurable_const

theorem measurable_kRaw (m : ℕ) : Measurable (kRaw m) :=
  measurable_sSup_nat (fun k => {ω | srmTime k ω < tauE ω m}) (fun k => measurableSet_srm_lt_tauE k m)

theorem measurable_kIdx : ∀ m : ℕ, Measurable (kIdx m)
  | 0 => measurable_const
  | m + 1 => by
    have hm : MeasurableSet {ω : ℕ → Step | tauE ω (m + 1) = ⊤} :=
      measurable_tauE (m + 1) (measurableSet_singleton ⊤)
    exact Measurable.ite hm (measurable_kIdx m) (measurable_kRaw (m + 1))

theorem measurable_stageTime (m : ℕ) : Measurable (stageTime m) := by
  unfold stageTime
  exact measurable_comp_nat (kIdx m) (measurable_kIdx m) (fun k ω => (srmTime k ω).toNat)
    fun k => (measurable_from_top (f := ENat.toNat)).comp (measurable_srmTime k)

theorem measurable_shiftN_stageTime (m : ℕ) : Measurable fun ω => shiftN (stageTime m ω) ω :=
  measurable_comp_nat (stageTime m) (measurable_stageTime m) (fun n ω => shiftN n ω)
    fun n => measurable_shiftN n

theorem measurable_walkAt_stageTime (m : ℕ) : Measurable fun ω => walkAt ω (stageTime m ω) :=
  measurable_comp_nat (stageTime m) (measurable_stageTime m) (fun n ω => walkAt ω n)
    fun n => (Measurable.of_discrete (f := fun xs : List Step => (walkPos xs).getLastD (0, 0))).comp
      (measurable_prefixList n)

theorem measurable_stageDist (m : ℕ) : Measurable (stageDist m) := by
  unfold stageDist
  exact measurable_comp_nat (stageTime m) (measurable_stageTime m)
    (fun n ω => (MullinVertex.dist (prefixList ω n) 0
      (MullinTriangulation.ofWalk (prefixList ω n)).u).getD 0)
    fun n => (Measurable.of_discrete (f := fun xs : List Step => (MullinVertex.dist xs 0
      (MullinTriangulation.ofWalk xs).u).getD 0)).comp (measurable_prefixList n)

theorem measurable_stageData (m : ℕ) :
    Measurable fun ω : ℕ → Step =>
      (shiftN (stageTime (m + 1) ω) ω, walkAt ω (stageTime (m + 1) ω), stageDist (m + 1) ω) :=
  (measurable_shiftN_stageTime (m + 1)).prodMk
    ((measurable_walkAt_stageTime (m + 1)).prodMk (measurable_stageDist (m + 1)))

theorem Fsig_le (m : ℕ) : Fsig m ≤ (inferInstance : MeasurableSpace (ℕ → Step)) :=
  (measurable_stageData m).comap_le

/-- `ℓ_{m+1} = -L(T_{k_{m+1}})` -/
def ellStage (m : ℕ) (ω : ℕ → Step) : ℕ := (-(walkAt ω (stageTime (m + 1) ω)).1).toNat

/-- `r_{m+1} = -R(T_{k_{m+1}})` -/
def rStage (m : ℕ) (ω : ℕ → Step) : ℕ := (-(walkAt ω (stageTime (m + 1) ω)).2).toNat

def Em (s m : ℕ) : Set (ℕ → Step) := {ω | s ≤ ellStage m ω ∧ s ≤ rStage m ω}

theorem Em_meas (s m : ℕ) : MeasurableSet[Fsig m] (Em s m) := by
  refine ⟨(fun x : (ℕ → Step) × (ℤ × ℤ) × ℕ => x.2.1) ⁻¹' {p : ℤ × ℤ | s ≤ (-p.1).toNat ∧ s ≤ (-p.2).toNat},
    ?_, rfl⟩
  exact (measurable_fst.comp measurable_snd) (MeasurableSet.of_discrete)

/-! ### `k_m ↑ ∞` and `L(T_{k_m}), R(T_{k_m}) → -∞` almost surely -/

theorem srmTime_ge {Z : ℕ → Step} (hZ : ∀ j, srmTime j Z ≠ ⊤) (k : ℕ) : (k : ℕ∞) ≤ srmTime k Z := by
  induction k with
  | zero => simp [srmTime_zero]
  | succ k ih =>
    obtain ⟨a, b, ha, hb, hab, -⟩ := srmTime_data hZ k
    rw [hb]
    rw [ha] at ih
    have h1 : k ≤ a := by exact_mod_cast ih
    have h2 : k + 1 ≤ b := by omega
    exact_mod_cast h2

theorem srmTime_mono_of_le {Z : ℕ → Step} {i j : ℕ} (hij : i ≤ j) : srmTime i Z ≤ srmTime j Z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [srmTime_add]
  exact le_self_add

/-- `L` and `R` at the times `T_j` get below every level: a coordinate `π` with steps `d` -/
theorem exists_level_le (π : ℤ × ℤ → ℤ) (d : Step → ℤ)
    (hmin : ∀ Z n, IsSimultaneousRunningMin Z n → ∀ j ≤ n, π (walkAt Z n) ≤ π (walkAt Z j))
    (hπ : ∀ p : ℤ × ℤ, ∀ s : Step, π (p.1 + s.vec.1, p.2 + s.vec.2) = π p + d s)
    (hπ0 : π (0, 0) = 0) (s0 : Step) (hs0 : d s0 = -1)
    {Z : ℕ → Step} (hZ : ∀ j, srmTime j Z ≠ ⊤) (hfreq : ∀ N, ∃ j ≥ N, exc j Z = [s0]) (k : ℕ) :
    ∃ j, π (walkAt Z (srmTime j Z).toNat) ≤ -(k : ℤ) := by
  have anti : ∀ i j, i ≤ j →
      π (walkAt Z (srmTime j Z).toNat) ≤ π (walkAt Z (srmTime i Z).toNat) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (level_succ_le π hmin hZ j).trans ih
  induction k with
  | zero => exact ⟨0, by simp [srmTime_zero, walkAt_zero_eq, hπ0]⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨j', hj', hex⟩ := hfreq j
    refine ⟨j' + 1, ?_⟩
    rw [level_succ_of_exc π d hπ hZ j' s0 hs0 hex]
    have := anti j j' hj'
    push_cast
    omega

theorem walkAt_fst_ge (Z : ℕ → Step) (n : ℕ) : -(n : ℤ) ≤ (walkAt Z n).1 := by
  induction n with
  | zero => simp [walkAt_zero_eq]
  | succ n ih =>
    rw [walkAt_succ_eq]
    have : ∀ s : Step, -1 ≤ s.vec.1 := fun s => by cases s <;> simp [Step.vec]
    have := this (Z n)
    push_cast; omega

theorem tauE_ge {ω : ℕ → Step} {m : ℕ} (h : tauE ω m ≠ ⊤) : (m : ℕ∞) ≤ tauE ω m := by
  unfold tauE at *
  cases hh : hitTimeL ω m with
  | none => simp [hh] at h
  | some n =>
    simp only [Option.elim]
    have h1 := (hitTimeL_eq_some_iff ω m n).1 hh
    have := walkAt_fst_ge ω n
    have h2 := h1.1
    exact_mod_cast (by omega : m ≤ n)

theorem tauE_ne_top_of_hit {ω : ℕ → Step} {m : ℕ} (h : ∃ n, (walkAt ω n).1 = -(m : ℤ)) :
    tauE ω m ≠ ⊤ := by
  unfold tauE hitTimeL
  simp [h]

theorem le_kIdx {ω : ℕ → Step} {m K : ℕ} (hZ : ∀ j, srmTime j ω ≠ ⊤) (hτ : tauE ω (m + 1) ≠ ⊤)
    (hK : srmTime K ω < tauE ω (m + 1)) : K ≤ kIdx (m + 1) ω := by
  rw [kIdx_succ_of_ne_top hτ]
  unfold kRaw
  apply le_csSup _ hK
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hτ
  refine ⟨n, fun k hk => ?_⟩
  have h1 := srmTime_ge hZ k
  have h2 : (k : ℕ∞) < n := by rw [hn]; exact lt_of_le_of_lt h1 hk
  exact_mod_cast h2.le

theorem level_anti (π : ℤ × ℤ → ℤ)
    (hmin : ∀ Z n, IsSimultaneousRunningMin Z n → ∀ j ≤ n, π (walkAt Z n) ≤ π (walkAt Z j))
    {Z : ℕ → Step} (hZ : ∀ j, srmTime j Z ≠ ⊤) {i j : ℕ} (hij : i ≤ j) :
    π (walkAt Z (srmTime j Z).toNat) ≤ π (walkAt Z (srmTime i Z).toNat) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (level_succ_le π hmin hZ j).trans ih

theorem exists_level_forall_le (π : ℤ × ℤ → ℤ) (d : Step → ℤ)
    (hmin : ∀ Z n, IsSimultaneousRunningMin Z n → ∀ j ≤ n, π (walkAt Z n) ≤ π (walkAt Z j))
    (hπ : ∀ p : ℤ × ℤ, ∀ s : Step, π (p.1 + s.vec.1, p.2 + s.vec.2) = π p + d s)
    (hπ0 : π (0, 0) = 0) (s0 : Step) (hs0 : d s0 = -1)
    {Z : ℕ → Step} (hZ : ∀ j, srmTime j Z ≠ ⊤) (hfreq : ∀ N, ∃ j ≥ N, exc j Z = [s0]) (k : ℕ) :
    ∃ j, ∀ j' ≥ j, π (walkAt Z (srmTime j' Z).toNat) ≤ -(k : ℤ) := by
  obtain ⟨j, hj⟩ := exists_level_le π d hmin hπ hπ0 s0 hs0 hZ hfreq k
  exact ⟨j, fun j' hj' => (level_anti π hmin hZ hj').trans hj⟩

theorem ae_stage_levels : ∀ᵐ ω ∂walkLaw, ∀ N : ℕ, ∃ M : ℕ, ∀ m ≥ M,
    N ≤ ellStage m ω ∧ N ≤ rStage m ω := by
  filter_upwards [ae_all_iff.2 ae_srmTime_ne_top,
    ae_frequently_exc_singleton Step.n1 (fun _ h => isSRM_one_of_n1 h),
    ae_frequently_exc_singleton Step.n2 (fun _ h => isSRM_one_of_n2 h), ae_hit] with ω hZ h1 h2 hh N
  obtain ⟨j1, hj1⟩ := exists_level_forall_le Prod.fst (fun s => s.vec.1)
      (fun Z n hn j hj => (hn.2 j hj).1) (fun p s => rfl) rfl Step.n1 (by simp [Step.vec]) hZ h1 N
  obtain ⟨j2, hj2⟩ := exists_level_forall_le Prod.snd (fun s => s.vec.2)
      (fun Z n hn j hj => (hn.2 j hj).2) (fun p s => rfl) rfl Step.n2 (by simp [Step.vec]) hZ h2 N
  set K := max j1 j2 with hK
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (hZ K)
  refine ⟨a + 1, fun m hm => ?_⟩
  have hτ : tauE ω (m + 1) ≠ ⊤ := tauE_ne_top_of_hit (hh (m + 1)).1
  have hlt : srmTime K ω < tauE ω (m + 1) := by
    refine lt_of_lt_of_le ?_ (tauE_ge hτ)
    rw [← ha]; exact_mod_cast (by omega : a < m + 1)
  have hk := le_kIdx hZ hτ hlt
  have e1 := hj1 (kIdx (m + 1) ω) (le_trans (le_max_left _ _) hk)
  have e2 := hj2 (kIdx (m + 1) ω) (le_trans (le_max_right _ _) hk)
  unfold ellStage rStage stageTime
  constructor <;> omega

theorem measurableSet_Em (s m : ℕ) : MeasurableSet (Em s m) := Fsig_le m _ (Em_meas s m)

theorem Em_tendsto (s : ℕ) : Tendsto (fun m => walkLaw (Em s m)) atTop (𝓝 1) := by
  have hG : ∀ᵐ ω ∂walkLaw, ω ∈ ⋃ M, ⋂ m ≥ M, Em s m := by
    filter_upwards [ae_stage_levels] with ω h
    obtain ⟨M, hM⟩ := h s
    exact Set.mem_iUnion.2 ⟨M, Set.mem_iInter₂.2 fun m hm => hM m hm⟩
  have hbad : walkLaw (⋂ M, ⋃ m ≥ M, (Em s m)ᶜ) = 0 := by
    have : (⋂ M, ⋃ m ≥ M, (Em s m)ᶜ) = (⋃ M, ⋂ m ≥ M, Em s m)ᶜ := by
      ext ω; simp
    rw [this]
    exact ae_iff.1 hG
  have hanti : Antitone fun M => ⋃ m ≥ M, (Em s m)ᶜ := fun M M' h =>
    Set.iUnion₂_mono' fun m hm => ⟨m, le_trans h hm, subset_rfl⟩
  have hmeas : ∀ M, NullMeasurableSet (⋃ m ≥ M, (Em s m)ᶜ) walkLaw := fun M =>
    (MeasurableSet.biUnion (Set.to_countable _) fun m _ => (measurableSet_Em s m).compl).nullMeasurableSet
  have h0 := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩
  rw [hbad] at h0
  have h1 : Tendsto (fun M => walkLaw ((Em s M)ᶜ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le)
      (fun M => measure_mono (fun ω hω => Set.mem_iUnion₂.2 ⟨M, le_refl M, hω⟩))
  refine (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top
    (fun M => prob_le_one)).1 (h1.congr fun M => ?_)
  rw [prob_compl_eq_one_sub (measurableSet_Em s M)]

end DirectedUST.Internal
