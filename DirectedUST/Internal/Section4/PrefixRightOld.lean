module

public import DirectedUST.Internal.Section4.PrefixRightFormula

/-!
# PM-R, old values (packet S4C)

* `sdp_uVtx_drop_apex_start`: the window transfer towards the apex from any start time (cut times
  `τ_m` as well as purple times `η_m`);
* `startTime_of_hitTimeL`, `startTime_of_hitTimeR`, `startTime_zero`: the vertices `x_j` are starts;
* `hitTimeL_shift_gt`: first hits of `L` after the cut are first hits of the shifted walk;
* `old_value_eq_right`: for an old start `t ≤ n = η_k`, the quantity
  `d(u_t, u_{n+T'}) - cutBase(ω', T')` depends only on the prefix and on the Busemann values `B'(-q)`
  of the shifted walk at the hand-over levels `q` (from `min_formula_right`).
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Mullin

open DirectedUST.Internal

/-- **Window transfer towards the apex from any start time** (generalizes `sdp_uVtx_drop_apex`,
which is the purple case): if `c + s` is a start time and step `c` is not an `e2` step, the distance
from `u_{c+s}` to the apex in the map of `xs` is the one in the map of the window walk. -/
theorem sdp_uVtx_drop_apex_start (xs : List Step) {c s : ℕ} (hc : c ≤ xs.length)
    (hs : s ≤ (xs.drop c).length) (hstart : IsStartTime xs (c + s))
    (hblack : 1 ≤ c → xs[c - 1]? ≠ some Step.e2) :
    DirectedDistances.sdp (uVtx xs (c + s)) (uVtx xs (c + (xs.drop c).length)) =
      DirectedDistances.sdp (uVtx (xs.drop c) s) (uVtx (xs.drop c) (xs.drop c).length) := by
  have hlen : (xs.drop c).length = xs.length - c := List.length_drop
  have hct : c + (xs.drop c).length = xs.length := by omega
  apply le_antisymm
  · exact sdp_drop_le xs hc hs le_rfl
  · by_cases htop : DirectedDistances.sdp (uVtx xs (c + s)) (uVtx xs (c + (xs.drop c).length)) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨p, hp⟩ := DirectedDistances.exists_length_eq_sdp (reachable_of_sdp_ne_top htop)
      have hsimple := isShortest_vertices_nodup p
        ((DirectedDistances.isShortest_iff_length_eq_sdp p).2 hp)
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

theorem startTime_of_hitTimeL {ω : ℕ → Step} {m τ N : ℕ} (h : hitTimeL ω m = some τ) (hτ : τ ≤ N) :
    IsStartTime (prefixList ω N) τ :=
  Or.inl (RecordLow.isCutTime ⟨by rw [prefixList_length]; exact hτ,
    fun r hr => by
      have := hrec_of_hitTimeL h hτ r hr
      exact this⟩)

theorem startTime_of_hitTimeR {ω : ℕ → Step} {m η N : ℕ} (h : hitTimeR ω m = some η) (hη : η ≤ N) :
    IsStartTime (prefixList ω N) η :=
  Or.inr (recordLowR_of_hitTimeR ω h hη).isPurpleTime

theorem startTime_zero (ω : ℕ → Step) (N : ℕ) : IsStartTime (prefixList ω N) 0 :=
  Or.inl (recordLow_zero _).isCutTime

/-- the first hit of the level `-m` by `L` after `n`, seen from the shifted walk -/
theorem hitTimeL_shift_gt {ω : ℕ → Step} {n m τ : ℕ} (h : hitTimeL ω m = some τ) (hn : n < τ) :
    ∃ i : ℕ, (i : ℤ) = m + (walkAt ω n).1 ∧ 1 ≤ i ∧ hitTimeL (shiftN n ω) i = some (τ - n) := by
  have hgt := walkAt_fst_gt_of_lt_hitTimeL h n hn
  have h1 := ((hitTimeL_eq_some_iff ω m τ).1 h).1
  have hmin := ((hitTimeL_eq_some_iff ω m τ).1 h).2
  refine ⟨((m : ℤ) + (walkAt ω n).1).toNat, ?_, ?_, ?_⟩
  · exact Int.toNat_of_nonneg (by omega)
  · omega
  · rw [hitTimeL_eq_some_iff]
    have hw := congrArg Prod.fst (walkAt_add ω n (τ - n))
    rw [show n + (τ - n) = τ by omega] at hw
    simp only at hw
    refine ⟨by rw [Int.toNat_of_nonneg (by omega)]; omega, fun j hj => ?_⟩
    have h1 := walkAt_fst_gt_of_lt_hitTimeL h (n + j) (by omega)
    have hw2 := congrArg Prod.fst (walkAt_add ω n j)
    simp only at hw2
    rw [Int.toNat_of_nonneg (by omega)]
    omega

/-- `min_formula_right` with the prefix named by an equation -/
theorem min_formula_right' (ω : ℕ → Step) {k n T' : ℕ} (hk1 : 1 ≤ k) (hk : hitTimeR ω k = some n)
    (W : List Step) (hW : W = prefixList ω n)
    {t : ℕ} (ht : t ≤ n) (hst : IsStartTime (prefixList ω (n + T')) t)
    (hη : ∀ s ∈ leftSet W, ∃ τ, hitTimeL (shiftN n ω) (lvl W s) = some τ ∧ τ ≤ T') :
    DirectedDistances.sdp (uVtx (prefixList ω (n + T')) t) (uVtx (prefixList ω (n + T')) (n + T')) =
      ⨅ s : leftSet W,
        (DirectedDistances.sdp (uVtx W t) (uVtx W s.1) +
          DirectedDistances.sdp (uVtx (prefixList (shiftN n ω) T')
              (hitL (shiftN n ω) (lvl W s.1)))
            (uVtx (prefixList (shiftN n ω) T') T')) := by
  subst hW
  exact min_formula_right ω hk1 hk ht hst hη

/-- **old vertices**: for an old start time `t ≤ n = η_k` the quantity
`d(u_t, u_{n+T'}) - d'(x'_0, u'_{T'})` depends only on the prefix and on the Busemann values `B'(-q)`
at the levels `q` of the hand-over times -/
theorem old_value_eq_right (ω₁ ω₂ : ℕ → Step) {k n T₁ T₂ : ℕ} (hk1 : 1 ≤ k)
    (hk₁ : hitTimeR ω₁ k = some n) (hk₂ : hitTimeR ω₂ k = some n)
    (hw : prefixList ω₁ n = prefixList ω₂ n)
    (g₁ : GoodWalk (shiftN n ω₁)) (g₂ : GoodWalk (shiftN n ω₂))
    (hT₁ : IsCriticalAt (prefixList (shiftN n ω₁) T₁))
    (hT₂ : IsCriticalAt (prefixList (shiftN n ω₂) T₂))
    (hη₁ : ∀ s ∈ leftSet (prefixList ω₁ n),
      ∃ τ, hitTimeL (shiftN n ω₁) (lvl (prefixList ω₁ n) s) = some τ ∧ τ ≤ T₁)
    (hη₂ : ∀ s ∈ leftSet (prefixList ω₁ n),
      ∃ τ, hitTimeL (shiftN n ω₂) (lvl (prefixList ω₁ n) s) = some τ ∧ τ ≤ T₂)
    (hβ : ∀ s ∈ leftSet (prefixList ω₁ n),
      busemannFn (shiftN n ω₁) (-(lvl (prefixList ω₁ n) s : ℤ)) =
        busemannFn (shiftN n ω₂) (-(lvl (prefixList ω₁ n) s : ℤ)))
    {t : ℕ} (ht : t ≤ n) (hs₁ : IsStartTime (prefixList ω₁ (n + T₁)) t)
    (hs₂ : IsStartTime (prefixList ω₂ (n + T₂)) t) (hn₁ : t ≤ n + T₁) (hn₂ : t ≤ n + T₂)
    (hC₁ : IsCriticalAt (prefixList ω₁ (n + T₁))) (hC₂ : IsCriticalAt (prefixList ω₂ (n + T₂))) :
    ((DirectedDistances.sdp (uVtx (prefixList ω₁ (n + T₁)) t)
        (uVtx (prefixList ω₁ (n + T₁)) (n + T₁))).toNat : ℤ) - cutBase (shiftN n ω₁) T₁ =
      ((DirectedDistances.sdp (uVtx (prefixList ω₂ (n + T₂)) t)
        (uVtx (prefixList ω₂ (n + T₂)) (n + T₂))).toNat : ℤ) - cutBase (shiftN n ω₂) T₂ := by
  have f₁ := min_formula_right' ω₁ hk1 hk₁ (prefixList ω₁ n) rfl ht hs₁ hη₁
  have f₂ := min_formula_right' ω₂ hk1 hk₂ (prefixList ω₁ n) hw ht hs₂ hη₂
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℕ, cutBase (shiftN n ω₁) T₁ = c :=
    ⟨_, cutBase_eq_stage _ hT₁⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℕ, cutBase (shiftN n ω₂) T₂ = c :=
    ⟨_, cutBase_eq_stage _ hT₂⟩
  have key : (DirectedDistances.sdp (uVtx (prefixList ω₁ (n + T₁)) t)
        (uVtx (prefixList ω₁ (n + T₁)) (n + T₁))) + c₂ =
      (DirectedDistances.sdp (uVtx (prefixList ω₂ (n + T₂)) t)
        (uVtx (prefixList ω₂ (n + T₂)) (n + T₂))) + c₁ := by
    rw [f₁, f₂]
    refine iInf_shift _ _ _ _ fun ⟨s, hs⟩ => ?_
    obtain ⟨η₁, h1, h1'⟩ := hη₁ s hs
    obtain ⟨η₂, h2, h2'⟩ := hη₂ s hs
    simp only [hitL_eq h1, hitL_eq h2]
    have s1 := busemannFn_left_self (shiftN n ω₁) g₁.1 g₁.2 h1 hT₁ h1'
    have s2 := busemannFn_left_self (shiftN n ω₂) g₂.1 g₂.2 h2 hT₂ h2'
    have n1 := sdp_ne_top_stage (shiftN n ω₁) hT₁ h1'
    have n2 := sdp_ne_top_stage (shiftN n ω₂) hT₂ h2'
    obtain ⟨m₁, hm₁⟩ := ENat.ne_top_iff_exists.1 n1
    obtain ⟨m₂, hm₂⟩ := ENat.ne_top_iff_exists.1 n2
    rw [← hm₁] at s1 ⊢
    rw [← hm₂] at s2 ⊢
    have hb := hβ s hs
    simp only [ENat.toNat_natCast] at s1 s2
    rw [hc₁] at s1
    rw [hc₂] at s2
    have hnat : m₁ + c₂ = m₂ + c₁ := by
      have : (m₁ : ℤ) + c₂ = m₂ + c₁ := by linarith
      exact_mod_cast this
    have : (m₁ : ℕ∞) + c₂ = m₂ + c₁ := by exact_mod_cast hnat
    rw [add_assoc _ (m₁ : ℕ∞), this, ← add_assoc]
  have n1 := sdp_ne_top_stage ω₁ hC₁ hn₁
  have n2 := sdp_ne_top_stage ω₂ hC₂ hn₂
  obtain ⟨a₁, ha₁⟩ := ENat.ne_top_iff_exists.1 n1
  obtain ⟨a₂, ha₂⟩ := ENat.ne_top_iff_exists.1 n2
  rw [← ha₁, ← ha₂] at key ⊢
  have : a₁ + c₂ = a₂ + c₁ := by exact_mod_cast key
  simp only [ENat.toNat_natCast]
  rw [hc₁, hc₂]
  have : (a₁ : ℤ) + c₂ = a₂ + c₁ := by exact_mod_cast this
  linarith

end DirectedUST.Internal
