module

public import DirectedUST.Internal.Lemma218.Basic

/-!
# Lemma 2.18: the time `τ`, the event `E_{ℓ,r}` and first-passage walks

`τ = m + 1` exactly when step `m` is `n1` taken at a simultaneous weak running minimum of `(L, R)`
and no earlier step is (`First`).  Hence `E_{ℓ,r}` is the disjoint union over first-passage walks
`w` of the cylinders of `w ++ [n1]`, and `τ` is a stopping time of the coordinate filtration.
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Infrastructure.Walk
open scoped ENNReal

namespace DirectedUST.Internal.Lemma218

/-- Step `k` is `n1` and taken at a simultaneous weak running minimum of the walk at time `k`. -/
def Hit (ω : ℕ → Step) (k : ℕ) : Prop :=
  ω k = Step.n1 ∧ ∀ j ≤ k, (walkAt ω k).1 ≤ (walkAt ω j).1 ∧ (walkAt ω k).2 ≤ (walkAt ω j).2

/-- `k = m` is the first `Hit` time. -/
def First (ω : ℕ → Step) (m : ℕ) : Prop := Hit ω m ∧ ∀ k < m, ¬ Hit ω k

/-- `First` together with the endpoint `(-ℓ, -r)` at time `m`. -/
def G (ℓ r : ℕ) (ω : ℕ → Step) (m : ℕ) : Prop := First ω m ∧ walkAt ω m = (-(ℓ : ℤ), -(r : ℤ))

theorem hit_congr {ω ω' : ℕ → Step} {k : ℕ} (h : ∀ i ≤ k, ω i = ω' i) : Hit ω k ↔ Hit ω' k := by
  have hw : ∀ j ≤ k, walkAt ω j = walkAt ω' j :=
    fun j hj => walkAt_congr (n := k) (fun i hi => h i hi.le) hj
  unfold Hit
  rw [h k le_rfl]
  refine and_congr Iff.rfl (forall₂_congr fun j hj => ?_)
  rw [hw k le_rfl, hw j hj]

theorem first_congr {ω ω' : ℕ → Step} {m : ℕ} (h : ∀ i ≤ m, ω i = ω' i) :
    First ω m ↔ First ω' m := by
  unfold First
  refine and_congr (hit_congr h) (forall₂_congr fun k hk => ?_)
  rw [hit_congr (fun i hi => h i (by omega))]

theorem g_congr {ℓ r : ℕ} {ω ω' : ℕ → Step} {m : ℕ} (h : ∀ i ≤ m, ω i = ω' i) :
    G ℓ r ω m ↔ G ℓ r ω' m := by
  unfold G
  rw [first_congr h, walkAt_congr (n := m) (j := m) (fun i hi => h i hi.le) le_rfl]

theorem not_isTauCandidate_zero (ω : ℕ → Step) : ¬ IsTauCandidate ω 0 := by
  intro h
  exact absurd h.1 (by omega)

theorem isTauCandidate_succ_iff (ω : ℕ → Step) (m : ℕ) : IsTauCandidate ω (m + 1) ↔ Hit ω m := by
  have hL := walkAt_succ_fst ω m
  have hR := walkAt_succ_snd ω m
  unfold IsTauCandidate IsMinOver Hit
  simp only [Nat.add_sub_cancel]
  constructor
  · rintro ⟨-, ⟨hL1, -⟩, ⟨hR1, -⟩⟩
    have h1 := hL1 m le_rfl
    have hs : (ω m).vec.1 = -1 := by
      have : -1 ≤ (ω m).vec.1 := by cases ω m <;> simp [Step.vec]
      omega
    have hsn := vec_fst_eq_neg_one hs
    have hv : (ω m).vec = (-1, 0) := by rw [hsn]; rfl
    rw [hv] at hL hR
    refine ⟨hsn, fun j hj => ⟨?_, ?_⟩⟩
    · have := hL1 j hj
      omega
    · have := hR1 j (by omega)
      omega
  · rintro ⟨hs, hmin⟩
    have hv : (ω m).vec = (-1, 0) := by rw [hs]; rfl
    rw [hv] at hL hR
    refine ⟨by omega, ⟨fun j hj => ?_, m, le_rfl, by omega⟩, ⟨fun j hj => ?_, m + 1, le_rfl, rfl⟩⟩
    · have := (hmin j hj).1
      omega
    · by_cases hjm : j ≤ m
      · have := (hmin j hjm).2
        omega
      · have : j = m + 1 := by omega
        subst this
        exact le_rfl

theorem tauOf_eq_iff (ω : ℕ → Step) (n : ℕ) :
    tauOf ω = (n : ℕ∞) ↔ IsTauCandidate ω n ∧ ∀ k < n, ¬ IsTauCandidate ω k := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ k, IsTauCandidate ω k
    · have hk := (Nat.find_spec hex)
      have hmin : ∀ k < Nat.find hex, ¬ IsTauCandidate ω k := fun k hk => Nat.find_min hex hk
      have key : tauOf ω = (Nat.find hex : ℕ∞) := by
        apply le_antisymm
        · exact iInf₂_le (Nat.find hex) hk
        · refine le_iInf₂ fun k hkc => ?_
          exact_mod_cast Nat.find_min' hex hkc
      rw [key] at h
      have : Nat.find hex = n := by exact_mod_cast h
      rw [← this]
      exact ⟨hk, hmin⟩
    · have : tauOf ω = ⊤ :=
        top_le_iff.1 (le_iInf₂ fun k hk => absurd ⟨k, hk⟩ hex)
      rw [this] at h
      exact absurd h.symm (ENat.natCast_ne_top n)
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · exact iInf₂_le n h1
    · refine le_iInf₂ fun k hk => ?_
      by_contra hlt
      push Not at hlt
      exact h2 k (by exact_mod_cast hlt) hk

theorem tauOf_ne_zero (ω : ℕ → Step) : tauOf ω ≠ ((0 : ℕ) : ℕ∞) := fun h =>
  not_isTauCandidate_zero ω ((tauOf_eq_iff ω 0).1 h).1

theorem tauOf_succ_iff (ω : ℕ → Step) (m : ℕ) :
    tauOf ω = ((m + 1 : ℕ) : ℕ∞) ↔ First ω m := by
  rw [tauOf_eq_iff, isTauCandidate_succ_iff]
  unfold First
  refine and_congr Iff.rfl ⟨fun h k hk => ?_, fun h k hk => ?_⟩
  · rw [← isTauCandidate_succ_iff]
    exact h (k + 1) (by omega)
  · rcases k with _ | k
    · exact not_isTauCandidate_zero ω
    · rw [isTauCandidate_succ_iff]
      exact h k (by omega)

theorem mem_eEvent_iff (ℓ r : ℕ) (ω : ℕ → Step) : ω ∈ EEvent ℓ r ↔ ∃ m, G ℓ r ω m := by
  change (∃ n : ℕ, tauOf ω = n ∧ (walkAt ω (n - 1)).1 = -(ℓ : ℤ) ∧ (walkAt ω n).2 = -(r : ℤ)) ↔ _
  constructor
  · rintro ⟨n, hn, hL, hR⟩
    cases n with
    | zero => exact absurd hn (tauOf_ne_zero ω)
    | succ m =>
      have hF := (tauOf_succ_iff ω m).1 hn
      have hs := hF.1.1
      rw [walkAt_succ_snd, hs] at hR
      simp only [Nat.add_sub_cancel] at hL
      refine ⟨m, hF, Prod.ext hL ?_⟩
      simpa [Step.vec] using hR
  · rintro ⟨m, hF, hw⟩
    refine ⟨m + 1, (tauOf_succ_iff ω m).2 hF, ?_, ?_⟩
    · simpa using congrArg Prod.fst hw
    · rw [walkAt_succ_snd, hF.1.1]
      simpa [Step.vec] using congrArg Prod.snd hw

theorem tauOf_of_g {ℓ r : ℕ} {ω : ℕ → Step} {m : ℕ} (h : G ℓ r ω m) :
    tauOf ω = ((m + 1 : ℕ) : ℕ∞) := (tauOf_succ_iff ω m).2 h.1

theorem mem_eEvent_of_g {ℓ r : ℕ} {ω : ℕ → Step} {m : ℕ} (h : G ℓ r ω m) : ω ∈ EEvent ℓ r :=
  (mem_eEvent_iff ℓ r ω).2 ⟨m, h⟩

theorem g_unique {ℓ r : ℕ} {ω : ℕ → Step} {m m' : ℕ} (h : G ℓ r ω m) (h' : G ℓ r ω m') :
    m = m' := by
  have := (tauOf_of_g h).symm.trans (tauOf_of_g h')
  have := ENat.natCast_inj.1 this
  omega

/-! ### Prefixes at the time `τ - 1` -/

/-- The prefix `Z|[0, τ-1]`, as in the statement of Lemma 2.18. -/
noncomputable def fpre (ω : ℕ → Step) : List Step := prefixList ω ((tauOf ω).toNat - 1)

theorem fpre_of_tau {ω : ℕ → Step} {m : ℕ} (h : tauOf ω = ((m + 1 : ℕ) : ℕ∞)) :
    fpre ω = prefixList ω m := by
  unfold fpre
  rw [h, ENat.toNat_natCast, Nat.add_sub_cancel]

/-! ### First-passage walks -/

theorem mem_firstPassage_iff (ℓ r : ℕ) (w : List Step) :
    w ∈ FirstPassage ℓ r ↔ G ℓ r (extW w) w.length := by
  constructor
  · rintro ⟨ω, hE, htau, hpre⟩
    obtain ⟨m, hm⟩ := (mem_eEvent_iff ℓ r ω).1 hE
    have hm' : m = w.length := by
      have := (tauOf_of_g hm).symm.trans htau
      have := ENat.natCast_inj.1 this
      omega
    subst hm'
    refine (g_congr (fun i hi => ?_)).1 hm
    rcases Nat.lt_or_ge i w.length with hlt | hge
    · rw [prefixList_getD hpre hlt]; rfl
    · have : i = w.length := le_antisymm hi hge
      subst this
      rw [hm.1.1.1, extW_length]
  · intro h
    exact ⟨extW w, mem_eEvent_of_g h, tauOf_of_g h, prefixList_extW w⟩

theorem inter_fpre_of_mem {ℓ r : ℕ} {w : List Step} (hw : w ∈ FirstPassage ℓ r) :
    EEvent ℓ r ∩ fpre ⁻¹' {w} = Cyl (w ++ [Step.n1]) := by
  have hg := (mem_firstPassage_iff ℓ r w).1 hw
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, mem_cyl,
    List.length_append, List.length_singleton, prefixList_succ]
  constructor
  · rintro ⟨hE, hf⟩
    obtain ⟨m, hm⟩ := (mem_eEvent_iff ℓ r ω).1 hE
    rw [fpre_of_tau (tauOf_of_g hm)] at hf
    have hlen : m = w.length := by rw [← hf, length_prefixList]
    subst hlen
    rw [hf, hm.1.1.1]
  · intro h
    have h' := List.append_inj h (by simp [length_prefixList])
    obtain ⟨h1, h2⟩ := h'
    have h2' : ω w.length = Step.n1 := by simpa using h2
    have hg' : G ℓ r ω w.length := by
      refine (g_congr (fun i hi => ?_)).1 hg
      rcases Nat.lt_or_ge i w.length with hlt | hge
      · rw [prefixList_getD h1 hlt]; rfl
      · have : i = w.length := le_antisymm hi hge
        subst this
        rw [h2', extW_length]
    exact ⟨mem_eEvent_of_g hg', by rw [fpre_of_tau (tauOf_of_g hg'), h1]⟩

theorem inter_fpre_of_not_mem {ℓ r : ℕ} {w : List Step} (hw : w ∉ FirstPassage ℓ r) :
    EEvent ℓ r ∩ fpre ⁻¹' {w} = ∅ := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hE hf
  apply hw
  obtain ⟨m, hm⟩ := (mem_eEvent_iff ℓ r ω).1 hE
  rw [fpre_of_tau (tauOf_of_g hm)] at hf
  have hlen : m = w.length := by rw [← hf, length_prefixList]
  subst hlen
  exact ⟨ω, hE, tauOf_of_g hm, hf⟩

/-! ### `IsA` and first-passage walks -/

theorem isA_of_g {ℓ r : ℕ} {ω : ℕ → Step} {m : ℕ} (h : G ℓ r ω m) :
    IsA ℓ r (prefixList ω m) := by
  rw [isA_prefixList_iff]
  refine ⟨h.2, fun j hj => ?_⟩
  have := h.1.1.2 j hj
  rw [h.2] at this
  exact this

theorem isA_of_mem_firstPassage {ℓ r : ℕ} {w : List Step} (hw : w ∈ FirstPassage ℓ r) :
    IsA ℓ r w := by
  have := isA_of_g ((mem_firstPassage_iff ℓ r w).1 hw)
  rwa [prefixList_extW] at this

/-- For `ℓ = 0`, every walk of `A_{0,r}` is a first-passage walk. -/
theorem mem_firstPassage_of_isA_zero {r : ℕ} {w : List Step} (hw : IsA 0 r w) :
    w ∈ FirstPassage 0 r := by
  rw [mem_firstPassage_iff]
  have hA := hw
  rw [← prefixList_extW w, isA_prefixList_iff] at hA
  obtain ⟨hend, hge⟩ := hA
  refine ⟨⟨⟨extW_length w, fun j hj => ?_⟩, fun k hk hHit => ?_⟩, ?_⟩
  · rw [hend]
    have := hge j hj
    simp only [Nat.cast_zero, neg_zero] at this ⊢
    exact this
  · have h1 := hge (k + 1) (by omega)
    have h2 := hHit.2 0 (Nat.zero_le _)
    have h3 := walkAt_succ_fst (extW w) k
    rw [hHit.1] at h3
    simp [Step.vec, walkAt_zero] at h2 h3
    simp only [Nat.cast_zero, neg_zero] at h1
    omega
  · exact hend

end DirectedUST.Internal.Lemma218
