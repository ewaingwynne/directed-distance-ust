module

public import DirectedUST.Internal.Section4.ShiftLeft
public import DirectedUST.Internal.Section3.Lemma34
public import DirectedUST.Internal.Thm15.Hit

/-!
# Special cut vertices and the sign of the Busemann function (packet FM, geometric core)

At a simultaneous running minimum time `T_{j+1} = T_j + 1` whose excursion is a single step `n1`
(resp. `n2`), the left (resp. right) coordinate attains a strict new minimum, so `T_{j+1}` is the
hitting time `τ_m` (resp. `η_m`) of the level `-m` and `u_{T_{j+1}} = x_{-m}` (resp. `x_m`) is a cut
vertex.  Reading the Busemann function at this critical stage gives `B(-m) ≤ 0` (resp. `B(m) ≤ 0`)
for infinitely many `m` almost surely (Lemma 3.2 in the form `busemannFn_left_self`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin DirectedUST.Internal.Prop35
  DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

/-- the structure of the `j`-th simultaneous running minimum time and the following one -/
theorem srmTime_pred_data {Z : ℕ → Step} (hZ : ∀ j, srmTime j Z ≠ ⊤) (j : ℕ) :
    ∃ a : ℕ, srmTime j Z = a ∧ (a = 0 ∨ IsSimultaneousRunningMin Z a) := by
  cases j with
  | zero => exact ⟨0, by simp [srmTime_zero], Or.inl rfl⟩
  | succ j =>
    obtain ⟨a, b, ha, hb, hab, hS⟩ := srmTime_data hZ j
    exact ⟨b, hb, Or.inr hS⟩

/-- levels `≤ -k` at a special time (deterministic) -/
theorem exists_special_level (π : ℤ × ℤ → ℤ) (d : Step → ℤ)
    (hmin : ∀ Z n, IsSimultaneousRunningMin Z n → ∀ j ≤ n, π (walkAt Z n) ≤ π (walkAt Z j))
    (hπ : ∀ p : ℤ × ℤ, ∀ s : Step, π (p.1 + s.vec.1, p.2 + s.vec.2) = π p + d s)
    (hπ0 : π (0, 0) = 0) (s0 : Step) (hs0 : d s0 = -1)
    {Z : ℕ → Step} (hZ : ∀ j, srmTime j Z ≠ ⊤) (hfreq : ∀ N, ∃ j ≥ N, exc j Z = [s0]) (k : ℕ) :
    ∃ j, exc j Z = [s0] ∧ π (walkAt Z (srmTime (j + 1) Z).toNat) ≤ -(k : ℤ) := by
  have anti : ∀ i j, i ≤ j →
      π (walkAt Z (srmTime j Z).toNat) ≤ π (walkAt Z (srmTime i Z).toNat) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (level_succ_le π hmin hZ j).trans ih
  induction k with
  | zero =>
    obtain ⟨j, -, hj⟩ := hfreq 0
    refine ⟨j, hj, ?_⟩
    rw [level_succ_of_exc π d hπ hZ j s0 hs0 hj]
    have := anti 0 j (Nat.zero_le _)
    simp only [srmTime_zero, ENat.toNat_zero, walkAt_zero_eq, hπ0] at this
    push_cast
    omega
  | succ k ih =>
    obtain ⟨j, -, hj⟩ := ih
    obtain ⟨j', hj', hex⟩ := hfreq (j + 1)
    refine ⟨j', hex, ?_⟩
    rw [level_succ_of_exc π d hπ hZ j' s0 hs0 hex]
    have := anti (j + 1) j' (by omega)
    push_cast
    omega

/-- a special time: a simultaneous running minimum time at which the coordinate `π` attains a
strict new minimum, at level `≤ -k` -/
theorem exists_strict_record (π : ℤ × ℤ → ℤ) (d : Step → ℤ)
    (hmin : ∀ Z n, IsSimultaneousRunningMin Z n → ∀ j ≤ n, π (walkAt Z n) ≤ π (walkAt Z j))
    (hπ : ∀ p : ℤ × ℤ, ∀ s : Step, π (p.1 + s.vec.1, p.2 + s.vec.2) = π p + d s)
    (hπ0 : π (0, 0) = 0) (s0 : Step) (hs0 : d s0 = -1)
    {Z : ℕ → Step} (hZ : ∀ j, srmTime j Z ≠ ⊤) (hfreq : ∀ N, ∃ j ≥ N, exc j Z = [s0]) (k : ℕ) :
    ∃ b : ℕ, IsSimultaneousRunningMin Z b ∧ π (walkAt Z b) ≤ -(k : ℤ) ∧
      ∀ i < b, π (walkAt Z b) < π (walkAt Z i) := by
  obtain ⟨j, hexc, hlev⟩ := exists_special_level π d hmin hπ hπ0 s0 hs0 hZ hfreq k
  obtain ⟨a, b, ha, hb, hab, hSb⟩ := srmTime_data hZ j
  obtain ⟨a', ha', hacase⟩ := srmTime_pred_data hZ j
  have haa : a' = a := by
    have := ha.symm.trans ha'
    exact_mod_cast this.symm
  subst haa
  have hstep := level_succ_of_exc π d hπ hZ j s0 hs0 hexc
  rw [ha, hb] at hstep
  rw [hb] at hlev
  simp only [ENat.toNat_natCast] at hstep hlev
  have hb' : b = a' + 1 := by
    have h1 := hexc
    rw [exc_eq_block_srmTime, ha, hb] at h1
    have hba : ((b : ℕ∞) - (a' : ℕ∞)).toNat = b - a' := by
      rw [← ENat.natCast_sub, ENat.toNat_natCast]
    rw [hba] at h1
    have hlen := congrArg List.length h1
    simp only [List.length_map, List.length_range, List.length_singleton] at hlen
    omega
  refine ⟨b, hSb, hlev, fun i hi => ?_⟩
  have hia : i ≤ a' := by omega
  rcases hacase with h0 | hSa
  · subst h0
    have : i = 0 := by omega
    subst this
    rw [walkAt_zero_eq, hπ0] at hstep ⊢
    omega
  · have := hmin Z a' hSa i hia
    omega

/-- the left coordinate has a special time at every level, on a good walk -/
theorem exists_hitTimeL_srm {Z : ℕ → Step} (hZ : ∀ j, srmTime j Z ≠ ⊤)
    (hfreq : ∀ N, ∃ j ≥ N, exc j Z = [Step.n1]) (N : ℕ) :
    ∃ m ≥ N, ∃ b : ℕ, hitTimeL Z m = some b ∧ IsSimultaneousRunningMin Z b := by
  obtain ⟨b, hSb, hlev, hstrict⟩ := exists_strict_record Prod.fst (fun s => s.vec.1)
    (fun Z n hn j hj => (hn.2 j hj).1) (fun p s => rfl) rfl Step.n1 rfl hZ hfreq N
  have h0 : (walkAt Z b).1 ≤ 0 := by
    have := (hSb.2 0 (Nat.zero_le _)).1
    rwa [walkAt_zero_eq] at this
  refine ⟨(-(walkAt Z b).1).toNat, by omega, b, ?_, hSb⟩
  rw [hitTimeL_eq_some_iff]
  refine ⟨by omega, fun i hi => ?_⟩
  have := hstrict i hi
  omega

/-- the right coordinate has a special time at every level, on a good walk -/
theorem exists_hitTimeR_srm {Z : ℕ → Step} (hZ : ∀ j, srmTime j Z ≠ ⊤)
    (hfreq : ∀ N, ∃ j ≥ N, exc j Z = [Step.n2]) (N : ℕ) :
    ∃ m ≥ N, ∃ b : ℕ, hitTimeR Z m = some b ∧ IsSimultaneousRunningMin Z b := by
  obtain ⟨b, hSb, hlev, hstrict⟩ := exists_strict_record Prod.snd (fun s => s.vec.2)
    (fun Z n hn j hj => (hn.2 j hj).2) (fun p s => rfl) rfl Step.n2 rfl hZ hfreq N
  have h0 : (walkAt Z b).2 ≤ 0 := by
    have := (hSb.2 0 (Nat.zero_le _)).2
    rwa [walkAt_zero_eq] at this
  refine ⟨(-(walkAt Z b).2).toNat, by omega, b, ?_, hSb⟩
  rw [hitTimeR_eq_some_iff]
  refine ⟨by omega, fun i hi => ?_⟩
  have := hstrict i hi
  omega

/-- at a special time the Busemann function is nonpositive on the left -/
theorem busemannFn_left_nonpos (ω : ℕ → Step) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ j, (xVertex ω j).isSome) {m b : ℕ} (hm : hitTimeL ω m = some b)
    (hb : IsSimultaneousRunningMin ω b) : busemannFn ω (-(m : ℤ)) ≤ 0 := by
  have hT : IsCriticalAt (prefixList ω b) := (isCriticalAt_iff ω hb.1).2 hb
  rw [busemannFn_left_self ω hS hx hm hT le_rfl]
  simp [cutBase]

/-- at a special time the Busemann function is nonpositive on the right -/
theorem busemannFn_right_nonpos (ω : ℕ → Step) (hS : (simultaneousRunningMinTimes ω).Infinite)
    (hx : ∀ j, (xVertex ω j).isSome) {m b : ℕ} (hm0 : m ≠ 0) (hm : hitTimeR ω m = some b)
    (hb : IsSimultaneousRunningMin ω b) : busemannFn ω (m : ℤ) ≤ 0 := by
  have hT : IsCriticalAt (prefixList ω b) := (isCriticalAt_iff ω hb.1).2 hb
  rw [busemannFn_right_self ω hS hx hm0 hm hT le_rfl]
  simp [cutBase]

/-- almost surely `B(-m) ≤ 0` for infinitely many `m` -/
theorem ae_frequently_busemannFn_left_nonpos :
    ∀ᵐ ω ∂walkLaw, ∀ N : ℕ, ∃ m ≥ N, busemannFn ω (-(m : ℤ)) ≤ 0 := by
  filter_upwards [DirectedUST.prop_3_5, ae_xVertex_isSome, ae_all_iff.2 ae_srmTime_ne_top,
    ae_frequently_exc_singleton Step.n1 (fun _ h => isSRM_one_of_n1 h)] with ω hS hx hZ hf N
  obtain ⟨m, hm, b, hb, hSb⟩ := exists_hitTimeL_srm hZ hf N
  exact ⟨m, hm, busemannFn_left_nonpos ω hS hx hb hSb⟩

/-- almost surely `B(m) ≤ 0` for infinitely many `m ≥ 1` -/
theorem ae_frequently_busemannFn_right_nonpos :
    ∀ᵐ ω ∂walkLaw, ∀ N : ℕ, ∃ m ≥ N, 1 ≤ m ∧ busemannFn ω (m : ℤ) ≤ 0 := by
  filter_upwards [DirectedUST.prop_3_5, ae_xVertex_isSome, ae_all_iff.2 ae_srmTime_ne_top,
    ae_frequently_exc_singleton Step.n2 (fun _ h => isSRM_one_of_n2 h)] with ω hS hx hZ hf N
  obtain ⟨m, hm, b, hb, hSb⟩ := exists_hitTimeR_srm hZ hf (N + 1)
  have hm0 : m ≠ 0 := by omega
  exact ⟨m, by omega, by omega, busemannFn_right_nonpos ω hS hx hm0 hb hSb⟩

end DirectedUST.Internal
