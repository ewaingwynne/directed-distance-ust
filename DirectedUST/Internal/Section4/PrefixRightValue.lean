module

public import DirectedUST.Internal.Section4.PrefixRightOld

/-!
# PM-R, determinism of the Busemann values at `x_j`, `j ≤ k` (packet S4C)

For two walks with the same prefix up to `η_k` and the same left Busemann values `B'(-i)` of the
walk shifted at `η_k` (up to a finite level), `value_eq_at_right` says that
`B(m') + Δ`, `Δ = baseShift` the base shift of the stage, agree for every `m' ≤ k`:

* old vertices (`x_{m'}`, `0 ≤ m' ≤ k`, and the left vertices hit before `n`): `old_value_eq_right`
  (the min formula);
* new left vertices (`x_{-m}` hit after `n`): `value_new_left` (window transfer from a cut time, no
  closure needed by Lemma 2.13).
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

theorem hitTimeR_lt_of_lt {ω : ℕ → Step} {k n m η : ℕ} (hk : hitTimeR ω k = some n)
    (hm : hitTimeR ω m = some η) (hmk : m < k) : η < n := by
  by_contra h
  push Not at h
  have h1 := ((hitTimeR_eq_some_iff ω k n).1 hk).1
  have h2 := ((hitTimeR_eq_some_iff ω m η).1 hm).1
  rcases Nat.eq_or_lt_of_le h with h | h
  · subst h; omega
  · have := walkAt_snd_gt_of_lt_hitTimeR hm n h
    omega

theorem hitTimeL_ne_of_hitTimeR {ω : ℕ → Step} {k n m τ : ℕ} (hk : hitTimeR ω k = some n)
    (hm : hitTimeL ω m = some τ) (hn : 1 ≤ n) : τ ≠ n := by
  intro h
  subst h
  have a := step_eq_n1_of_hitTimeL hm hn
  have b := step_eq_n2_of_hitTimeR hk hn
  rw [a] at b
  exact absurd b (by decide)

theorem hitTimeR_pos_of_one_le {ω : ℕ → Step} {k n : ℕ} (hk1 : 1 ≤ k) (hk : hitTimeR ω k = some n) :
    1 ≤ n := by
  by_contra h0
  have h2 := ((hitTimeR_eq_some_iff ω k n).1 hk).1
  obtain rfl : n = 0 := by omega
  rw [walkAt_zero_eq] at h2
  simp at h2
  omega

/-- a stage `T'` that is critical for `ω` (at `n + T'`) and for the shifted walk, and contains the
first `NB` left hits of the shifted walk -/
theorem exists_stage_left {ω : ℕ → Step} {n : ℕ} (g : GoodWalk ω) (g' : GoodWalk (shiftN n ω))
    (NB : ℕ) :
    ∃ T', IsCriticalAt (prefixList ω (n + T')) ∧ IsCriticalAt (prefixList (shiftN n ω) T') ∧
      ∀ i ≤ NB, ∃ η, hitTimeL (shiftN n ω) i = some η ∧ η ≤ T' := by
  have hex : ∀ i, ∃ η, hitTimeL (shiftN n ω) i = some η := fun i =>
    hitTimeL_isSome_of_xVertex g'.2 i
  set H := ∑ i ∈ Finset.range (NB + 1), hitL (shiftN n ω) i with hH
  obtain ⟨T, hTS, hT⟩ := g.1.exists_gt (n + H)
  obtain ⟨T', rfl⟩ : ∃ T', T = n + T' := ⟨T - n, by omega⟩
  have hS2 := isSRM_shift hTS (by omega : n < n + T')
  rw [show n + T' - n = T' by omega] at hS2
  refine ⟨T', (isCriticalAt_iff ω (by omega)).2 hTS, (isCriticalAt_iff _ hS2.1).2 hS2,
    fun i hi => ?_⟩
  obtain ⟨η, hη⟩ := hex i
  refine ⟨η, hη, ?_⟩
  have : hitL (shiftN n ω) i ≤ H :=
    Finset.single_le_sum (f := fun i => hitL (shiftN n ω) i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  rw [hitL_eq hη] at this
  omega

/-- the Busemann values `B'(-i)` agree as soon as the increments do -/
theorem busemannFn_eq_of_incr_eq_left {ω₁ ω₂ : ℕ → Step} (g₁ : GoodWalk ω₁) (g₂ : GoodWalk ω₂)
    (N : ℕ) (hD : ∀ i < N, incr (busemannFn ω₁) (-(i : ℤ)) = incr (busemannFn ω₂) (-(i : ℤ))) :
    ∀ i ≤ N, busemannFn ω₁ (-(i : ℤ)) = busemannFn ω₂ (-(i : ℤ)) := by
  intro i
  induction i with
  | zero => intro _; simp [busemannFn_zero_of_good g₁, busemannFn_zero_of_good g₂]
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := hD i (by omega)
    unfold incr at h2
    have e : -(i : ℤ) - 1 = -((i + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at h2
    linarith

/-- the value of `busemannFn` at a new left vertex `x_m = u_{n+η}` -/
theorem value_new_left (ω : ℕ → Step) {m : ℤ} {q n η i T' : ℕ} (hg : GoodWalk ω)
    (hg' : GoodWalk (shiftN n ω)) (hk : ∃ k, hitTimeR ω k = some n) (hn1 : 1 ≤ n)
    (hxq : hitTimeL ω q = some (n + η))
    (hx : xVertex ω m = some (uVert ω (n + η))) (hη : hitTimeL (shiftN n ω) i = some η)
    (hηT : η ≤ T') (hT : IsCriticalAt (prefixList ω (n + T')))
    (hT' : IsCriticalAt (prefixList (shiftN n ω) T')) :
    busemannFn ω m + baseShift ω n T' = busemannFn (shiftN n ω) (-(i : ℤ)) := by
  obtain ⟨k, hk⟩ := hk
  have h := value_old ω hg hx hT (by omega : n + η ≤ n + T')
  rw [h]
  have hd := prefixList_drop ω n T'
  have hlen : (prefixList (shiftN n ω) T').length = T' := prefixList_length _ _
  have := sdp_uVtx_drop_apex_start (prefixList ω (n + T')) (c := n) (s := η)
    (by rw [prefixList_length]; omega) (by rw [hd, hlen]; exact hηT)
    (startTime_of_hitTimeL hxq (by omega))
    (fun _ => by
      rw [prefixList_getElem?_lt ω (by omega : n - 1 < n + T'), step_eq_n2_of_hitTimeR hk hn1]
      simp)
  rw [hd, hlen] at this
  rw [this, busemannFn_left_self (shiftN n ω) hg'.1 hg'.2 hη hT' hηT]

/-- **PM-R, pointwise**: for a vertex `x_{m'}`, `m' ≤ k`, the quantity `B(m') + Δ`, where `Δ` is the
base shift of the stage, is determined by the prefix and by `B'(-i)`, `i ≤ NB` -/
theorem value_eq_at_right (ω₁ ω₂ : ℕ → Step) {k n T₁ T₂ NB : ℕ} (hk1 : 1 ≤ k)
    (hk₁ : hitTimeR ω₁ k = some n) (hk₂ : hitTimeR ω₂ k = some n)
    (hw : prefixList ω₁ n = prefixList ω₂ n)
    (g₁ : GoodWalk ω₁) (g₂ : GoodWalk ω₂)
    (g₁' : GoodWalk (shiftN n ω₁)) (g₂' : GoodWalk (shiftN n ω₂))
    (hC₁ : IsCriticalAt (prefixList ω₁ (n + T₁))) (hC₂ : IsCriticalAt (prefixList ω₂ (n + T₂)))
    (hT₁ : IsCriticalAt (prefixList (shiftN n ω₁) T₁))
    (hT₂ : IsCriticalAt (prefixList (shiftN n ω₂) T₂))
    (hTb₁ : ∀ i ≤ NB, ∃ η, hitTimeL (shiftN n ω₁) i = some η ∧ η ≤ T₁)
    (hTb₂ : ∀ i ≤ NB, ∃ η, hitTimeL (shiftN n ω₂) i = some η ∧ η ≤ T₂)
    (hβ : ∀ i ≤ NB, busemannFn (shiftN n ω₁) (-(i : ℤ)) = busemannFn (shiftN n ω₂) (-(i : ℤ)))
    (hlvl : ∀ s ∈ leftSet (prefixList ω₁ n), lvl (prefixList ω₁ n) s ≤ NB)
    {m' : ℤ} (hm' : m' ≤ k) (hnew : -m' + (walkAt ω₁ n).1 ≤ NB) :
    busemannFn ω₁ m' + baseShift ω₁ n T₁ = busemannFn ω₂ m' + baseShift ω₂ n T₂ := by
  have hn1 := hitTimeR_pos_of_one_le hk1 hk₁
  have hold : ∀ {τ : ℕ}, τ ≤ n → IsStartTime (prefixList ω₁ (n + T₁)) τ →
      IsStartTime (prefixList ω₂ (n + T₂)) τ → ∀ {m₁ m₂ : ℤ},
      xVertex ω₁ m₁ = some (uVert ω₁ τ) → xVertex ω₂ m₂ = some (uVert ω₂ τ) →
      busemannFn ω₁ m₁ + baseShift ω₁ n T₁ = busemannFn ω₂ m₂ + baseShift ω₂ n T₂ := by
    intro τ hτ hs₁ hs₂ m₁ m₂ hx₁ hx₂
    rw [value_old ω₁ g₁ hx₁ hC₁ (by omega), value_old ω₂ g₂ hx₂ hC₂ (by omega)]
    exact old_value_eq_right ω₁ ω₂ hk1 hk₁ hk₂ hw g₁' g₂' hT₁ hT₂
      (fun s hs => hTb₁ _ (hlvl s hs)) (fun s hs => hTb₂ _ (hlvl s hs))
      (fun s hs => hβ _ (hlvl s hs)) hτ hs₁ hs₂ (by omega) (by omega) hC₁ hC₂
  rcases lt_trichotomy m' 0 with hneg | hzero | hpos
  · -- left vertices
    obtain ⟨m'', rfl⟩ : ∃ m'' : ℕ, m' = -(m'' : ℤ) := ⟨(-m').toNat, by omega⟩
    obtain ⟨τ, hτ⟩ := hitTimeL_isSome_of_xVertex g₁.2 m''
    have hne := hitTimeL_ne_of_hitTimeR hk₁ hτ hn1
    rcases Nat.lt_or_ge τ n with hlt | hge
    · have hτ₂ := hitTimeL_of_prefix_eq hw hτ hlt.le
      exact hold hlt.le (startTime_of_hitTimeL hτ (by omega)) (startTime_of_hitTimeL hτ₂ (by omega))
        (xVertex_neg_eq ω₁ hτ) (xVertex_neg_eq ω₂ hτ₂)
    · have hgt : n < τ := lt_of_le_of_ne hge (Ne.symm hne)
      obtain ⟨τ₂, hτ₂⟩ := hitTimeL_isSome_of_xVertex g₂.2 m''
      have hgt₂ : n < τ₂ := by
        by_contra hle
        have hlt₂ : τ₂ < n := lt_of_le_of_ne (not_lt.1 hle)
          (hitTimeL_ne_of_hitTimeR hk₂ hτ₂ hn1)
        have := hitTimeL_of_prefix_eq hw.symm hτ₂ hlt₂.le
        rw [hτ] at this
        have := Option.some.inj this
        omega
      obtain ⟨i₁, hi₁, hi₁1, hh₁⟩ := hitTimeL_shift_gt hτ hgt
      obtain ⟨i₂, hi₂, hi₂1, hh₂⟩ := hitTimeL_shift_gt hτ₂ hgt₂
      have hR := walkAt_of_prefix_eq hw
      have hii : i₁ = i₂ := by
        have : (i₁ : ℤ) = i₂ := by rw [hi₁, hi₂, hR]
        exact_mod_cast this
      subst hii
      have hiN : i₁ ≤ NB := by omega
      obtain ⟨e₁, he₁, he₁'⟩ := hTb₁ i₁ hiN
      obtain ⟨e₂, he₂, he₂'⟩ := hTb₂ i₁ hiN
      rw [hh₁] at he₁
      rw [hh₂] at he₂
      obtain rfl := Option.some.inj he₁
      obtain rfl := Option.some.inj he₂
      have x₁ : xVertex ω₁ (-(m'' : ℤ)) = some (uVert ω₁ (n + (τ - n))) := by
        rw [show n + (τ - n) = τ by omega]; exact xVertex_neg_eq ω₁ hτ
      have x₂ : xVertex ω₂ (-(m'' : ℤ)) = some (uVert ω₂ (n + (τ₂ - n))) := by
        rw [show n + (τ₂ - n) = τ₂ by omega]; exact xVertex_neg_eq ω₂ hτ₂
      have q₁ : hitTimeL ω₁ m'' = some (n + (τ - n)) := by
        rw [show n + (τ - n) = τ by omega]; exact hτ
      have q₂ : hitTimeL ω₂ m'' = some (n + (τ₂ - n)) := by
        rw [show n + (τ₂ - n) = τ₂ by omega]; exact hτ₂
      rw [value_new_left ω₁ g₁ g₁' ⟨k, hk₁⟩ hn1 q₁ x₁ hh₁ he₁' hC₁ hT₁,
        value_new_left ω₂ g₂ g₂' ⟨k, hk₂⟩ hn1 q₂ x₂ hh₂ he₂' hC₂ hT₂]
      exact hβ i₁ hiN
  · subst hzero
    exact hold (τ := 0) (by omega) (startTime_zero _ _) (startTime_zero _ _) (m₁ := 0) (m₂ := 0)
      (by rw [uVert_zero_eq_origin]; exact xVertex_zero ω₁)
      (by rw [uVert_zero_eq_origin]; exact xVertex_zero ω₂)
  · obtain ⟨m'', rfl⟩ : ∃ m'' : ℕ, m' = (m'' : ℤ) := ⟨m'.toNat, by omega⟩
    have hm0 : m'' ≠ 0 := by omega
    have hmk : m'' ≤ k := by omega
    obtain ⟨η₁, h1⟩ := hitTimeR_isSome_of_xVertex g₁.2 hm0
    obtain ⟨η₂, h2⟩ := hitTimeR_isSome_of_xVertex g₂.2 hm0
    have hη₁ : η₁ ≤ n := by
      rcases Nat.lt_or_ge m'' k with h | h
      · exact (hitTimeR_lt_of_lt hk₁ h1 h).le
      · have : m'' = k := by omega
        subst this
        rw [hk₁] at h1; exact (Option.some.inj h1).symm.le
    have h2' := hitTimeR_of_prefix_eq hw h1 hη₁
    obtain rfl : η₂ = η₁ := by rw [h2] at h2'; exact Option.some.inj h2'
    exact hold hη₁ (startTime_of_hitTimeR h1 (by omega)) (startTime_of_hitTimeR h2 (by omega))
      (xVertex_nat_eq ω₁ hm0 h1) (xVertex_nat_eq ω₂ hm0 h2)

end DirectedUST.Internal
