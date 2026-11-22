module

public import DirectedUST.Internal.Section4.PrefixRightSplit

/-!
# PM-R, the min formula (packet S4C)

For `n = η_k`, `k ≥ 1`, and the walk `ω' = θ_n ω`, `min_formula_right` computes the distance from an
old start `u_t`, `t ≤ n`, to the apex `u_{n+T'}` of the map of `ω` as

`min_{s ∈ leftSet W} [ d_{E_{0,n}}(u_t, u_s) + d'(x'_{-q_s}, u'_{T'}) ]`,

`W` the prefix, `q_s = L(n) - L(s)`, `x'_{-q}` the left-hit vertex of the shifted walk.  The
inequality `≤` is the triangle inequality with `sdp_take_le` and `sdp_drop_le`; `≥` splits a shortest
path with `path_split_right` (old darts, then new darts) and uses the level characterization of the
vertex classes (`u_eq_level`, `level_eq_u`) at the hand-over.
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

/-- the old times `s` of the prefix `w` from which `L` stays at or above `L(s)` until the end -/
def leftSet (w : List Step) : Set ℕ :=
  {s | s ≤ w.length ∧ ∀ r, s ≤ r → r ≤ w.length → Lpos w s ≤ Lpos w r}

/-- the level `L(n) - L(s)` of a time `s` of the prefix `w` -/
def lvl (w : List Step) (s : ℕ) : ℕ := (Lpos w w.length - Lpos w s).toNat

/-- the hitting time of level `-i` by `L`, `0` if there is none -/
noncomputable def hitL (ω : ℕ → Step) (i : ℕ) : ℕ := (hitTimeL ω i).getD 0

theorem hitL_eq {ω : ℕ → Step} {i η : ℕ} (h : hitTimeL ω i = some η) : hitL ω i = η := by
  simp [hitL, h]

/-- a hand-over time `s ≤ n` with `u_s = u_{n+a}` is a point of `leftSet`, and the window time `a`
is a weak running minimum of the shifted `L` at the level `lvl s` -/
theorem hand_over (ω : ℕ → Step) {n T' s a : ℕ} (hs : s ≤ n) (ha : a ≤ T')
    (hcl : uIdx (prefixList ω (n + T')) s = uIdx (prefixList ω (n + T')) (n + a)) :
    s ∈ leftSet (prefixList ω n) ∧
      (walkAt (shiftN n ω) a).1 = -(lvl (prefixList ω n) s : ℤ) ∧
      ∀ j ≤ a, -(lvl (prefixList ω n) s : ℤ) ≤ (walkAt (shiftN n ω) j).1 := by
  have hlen : (prefixList ω n).length = n := prefixList_length _ _
  obtain ⟨h1, h2⟩ := u_eq_level _ (by omega : s ≤ n + a) (by rw [prefixList_length]; omega) hcl
  have hL : ∀ r, r ≤ n + T' → Lpos (prefixList ω (n + T')) r = (walkAt ω r).1 :=
    fun r hr => Lpos_prefixList ω hr
  have hLn : ∀ r, r ≤ n → Lpos (prefixList ω n) r = (walkAt ω r).1 :=
    fun r hr => Lpos_prefixList ω hr
  have hmin : ∀ r, s ≤ r → r ≤ n + a → (walkAt ω s).1 ≤ (walkAt ω r).1 := by
    intro r hr1 hr2
    have := h2 r hr1 hr2
    rwa [hL _ (by omega), hL _ (by omega)] at this
  have hsn : (walkAt ω s).1 ≤ (walkAt ω n).1 := hmin n hs (by omega)
  have hlv : (lvl (prefixList ω n) s : ℤ) = (walkAt ω n).1 - (walkAt ω s).1 := by
    unfold lvl
    rw [hlen, hLn _ le_rfl, hLn _ hs]
    exact Int.toNat_of_nonneg (by omega)
  have hadd := fun j => congrArg Prod.fst (walkAt_add ω n j)
  simp only at hadd
  refine ⟨⟨by omega, fun r hr1 hr2 => ?_⟩, ?_, fun j hj => ?_⟩
  · rw [hlen] at hr2
    rw [hLn _ hs, hLn _ hr2]
    exact hmin r hr1 (by omega)
  · rw [hlv]
    have := hadd a
    rw [hL _ (by omega), hL _ (by omega)] at h1
    omega
  · rw [hlv]
    have := hmin (n + j) (by omega) (by omega)
    have := hadd j
    omega

/-- at the first hit time `τ` of the level `-q`, any weak running minimum `a` at level `-q` is in the
class of `u_τ` -/
theorem hit_class (Z : ℕ → Step) {q τ T a : ℕ} (hq : hitTimeL Z q = some τ) (ha : a ≤ T)
    (hLa : (walkAt Z a).1 = -(q : ℤ)) (hmin : ∀ j ≤ a, -(q : ℤ) ≤ (walkAt Z j).1) :
    τ ≤ a ∧ uVtx (prefixList Z T) τ = uVtx (prefixList Z T) a := by
  have hq' := (hitTimeL_eq_some_iff Z q τ).1 hq
  have hτa : τ ≤ a := by
    by_contra hlt
    push Not at hlt
    have := walkAt_fst_gt_of_lt_hitTimeL hq a hlt
    omega
  refine ⟨hτa, mullinVertex_ext' ?_⟩
  show uIdx (prefixList Z T) τ = uIdx (prefixList Z T) a
  refine level_eq_u _ hτa (by rw [prefixList_length]; exact ha) ?_ ?_
  · rw [Lpos_prefixList Z (by omega), Lpos_prefixList Z ha, hq'.1, hLa]
  · intro r hr1 hr2
    rw [Lpos_prefixList Z (by omega), Lpos_prefixList Z (by omega), hq'.1]
    exact hmin r (by omega)

/-- **The min formula** (design §2.3, PM-R): at `n = η_k`, for an old start `u_t`, `t ≤ n`, that is
a start time, `d(u_t, u_{n+T'})` is the minimum over the hand-over times `s ∈ leftSet` of the prefix of
`d_{E_{0,n}}(u_t, u_s) + d'(x'_{-q}, u'_{T'})`, `q = L(n) - L(s)`, the last distance computed in the
shifted walk. -/
theorem min_formula_right (ω : ℕ → Step) {k n T' : ℕ} (hk1 : 1 ≤ k) (hk : hitTimeR ω k = some n)
    {t : ℕ} (ht : t ≤ n) (hst : IsStartTime (prefixList ω (n + T')) t)
    (hη : ∀ s ∈ leftSet (prefixList ω n),
      ∃ τ, hitTimeL (shiftN n ω) (lvl (prefixList ω n) s) = some τ ∧ τ ≤ T') :
    DirectedDistances.sdp (uVtx (prefixList ω (n + T')) t) (uVtx (prefixList ω (n + T')) (n + T')) =
      ⨅ s : leftSet (prefixList ω n),
        (DirectedDistances.sdp (uVtx (prefixList ω n) t) (uVtx (prefixList ω n) s.1) +
          DirectedDistances.sdp (uVtx (prefixList (shiftN n ω) T')
              (hitL (shiftN n ω) (lvl (prefixList ω n) s.1)))
            (uVtx (prefixList (shiftN n ω) T') T')) := by
  have hlen : (prefixList ω (n + T')).length = n + T' := prefixList_length _ _
  have hn1 : 1 ≤ n := by
    by_contra h0
    have h2 := ((hitTimeR_eq_some_iff ω k n).1 hk).1
    obtain rfl : n = 0 := by omega
    rw [walkAt_zero_eq] at h2
    simp at h2
    omega
  have hlenW : (prefixList (shiftN n ω) T').length = T' := prefixList_length _ _
  have hd := prefixList_drop ω n T'
  have htk : (prefixList ω (n + T')).take n = prefixList ω n := prefixList_take' ω (by omega)
  apply le_antisymm
  · refine le_iInf fun ⟨s, hs⟩ => ?_
    obtain ⟨τ, hτ, hτT⟩ := hη s hs
    have hτ' := (hitTimeL_eq_some_iff _ _ _).1 hτ
    simp only [hitL_eq hτ]
    have hsn : s ≤ n := by have := hs.1; rwa [prefixList_length] at this
    have e1 := sdp_take_le (prefixList ω (n + T')) n ht hsn
    rw [htk] at e1
    -- the hand-over vertex
    have hcl : uIdx (prefixList ω (n + T')) s = uIdx (prefixList ω (n + T')) (n + τ) := by
      have hsl : (lvl (prefixList ω n) s : ℤ) = (walkAt ω n).1 - (walkAt ω s).1 := by
        have h1 := hs.2 n hsn (by rw [prefixList_length])
        rw [Lpos_prefixList ω le_rfl, Lpos_prefixList ω hsn] at h1
        unfold lvl
        rw [prefixList_length, Lpos_prefixList ω le_rfl, Lpos_prefixList ω hsn]
        exact Int.toNat_of_nonneg (by omega)
      have hadd := fun j => congrArg Prod.fst (walkAt_add ω n j)
      simp only at hadd
      refine level_eq_u _ (by omega) (by rw [hlen]; omega) ?_ ?_
      · rw [Lpos_prefixList ω (by omega), Lpos_prefixList ω (by omega)]
        have := hadd τ
        omega
      · intro r hr1 hr2
        rw [Lpos_prefixList ω (by omega), Lpos_prefixList ω (by omega)]
        by_cases hrn : r ≤ n
        · have := hs.2 r hr1 (by rw [prefixList_length]; exact hrn)
          rwa [Lpos_prefixList ω hsn, Lpos_prefixList ω hrn] at this
        · obtain ⟨j, rfl⟩ : ∃ j, r = n + j := ⟨r - n, by omega⟩
          have h3 : -(lvl (prefixList ω n) s : ℤ) ≤ (walkAt (shiftN n ω) j).1 := by
            rcases Nat.lt_or_ge j τ with hj | hj
            · have := walkAt_fst_gt_of_lt_hitTimeL hτ j hj
              omega
            · have : j = τ := by omega
              subst this; omega
          have := hadd j
          omega
    have hv : uVtx (prefixList ω (n + T')) s = uVtx (prefixList ω (n + T')) (n + τ) :=
      mullinVertex_ext' hcl
    have e2 : DirectedDistances.sdp (uVtx (prefixList ω (n + T')) s)
        (uVtx (prefixList ω (n + T')) (n + T')) ≤
        DirectedDistances.sdp (uVtx (prefixList (shiftN n ω) T') τ)
          (uVtx (prefixList (shiftN n ω) T') T') := by
      rw [hv]
      have := sdp_drop_le (prefixList ω (n + T')) (c := n) (by omega) (s := τ) (t := T')
        (by rw [hd, hlenW]; exact hτT) (by rw [hd, hlenW])
      rwa [hd] at this
    exact (DirectedDistances.sdp_triangle _ (uVtx (prefixList ω (n + T')) s) _).trans
      (add_le_add e1 e2)
  · by_cases htop : DirectedDistances.sdp (uVtx (prefixList ω (n + T')) t)
        (uVtx (prefixList ω (n + T')) (n + T')) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨p, hp⟩ := DirectedDistances.exists_length_eq_sdp (reachable_of_sdp_ne_top htop)
      have hsimple := isShortest_vertices_nodup p
        ((DirectedDistances.isShortest_iff_length_eq_sdp p).2 hp)
      have hb : TimeTarget (prefixList ω (n + T'))
          (uVtx (prefixList ω (n + T')) (n + T')).val := by
        have := timeTarget_apex (prefixList ω (n + T'))
        rwa [hlen] at this
      have hchain := (lemma_2_13_of_startTime _ p hsimple hst rfl hb).1
      have hrec := recordLowR_of_hitTimeR ω hk (Nat.le_add_right n T')
      have hblack : 1 ≤ n → (prefixList ω (n + T'))[n - 1]? ≠ some Step.e2 := fun _ => by
        rw [prefixList_getElem?_lt ω (by omega : n - 1 < n + T'), step_eq_n2_of_hitTimeR hk hn1]
        simp
      -- the final bound, once the hand-over `(s0, a)` is known
      have fin : ∀ s0 a : ℕ, s0 ≤ n → a ≤ T' →
          uIdx (prefixList ω (n + T')) s0 = uIdx (prefixList ω (n + T')) (n + a) →
          ∀ (m1 m2 : ℕ∞),
          DirectedDistances.sdp (uVtx ((prefixList ω (n + T')).take n) t)
            (uVtx ((prefixList ω (n + T')).take n) s0) ≤ m1 →
          DirectedDistances.sdp (uVtx ((prefixList ω (n + T')).drop n) a)
            (uVtx ((prefixList ω (n + T')).drop n) T') ≤ m2 → m1 + m2 = (p.length : ℕ∞) →
          (⨅ s : leftSet (prefixList ω n),
            (DirectedDistances.sdp (uVtx (prefixList ω n) t) (uVtx (prefixList ω n) s.1) +
              DirectedDistances.sdp (uVtx (prefixList (shiftN n ω) T')
                  (hitL (shiftN n ω) (lvl (prefixList ω n) s.1)))
                (uVtx (prefixList (shiftN n ω) T') T'))) ≤
            DirectedDistances.sdp (uVtx (prefixList ω (n + T')) t)
              (uVtx (prefixList ω (n + T')) (n + T')) := by
        intro s0 a hs0 ha hcl m1 m2 h1 h2 hsum
        rw [htk] at h1
        rw [hd] at h2
        obtain ⟨hmem, hLa, hmin⟩ := hand_over ω hs0 ha hcl
        obtain ⟨τ0, hτ0, hτ0T⟩ := hη s0 hmem
        obtain ⟨-, hvv⟩ := hit_class (shiftN n ω) hτ0 (T := T') ha hLa hmin
        refine (iInf_le _ (⟨s0, hmem⟩ : leftSet (prefixList ω n))).trans ?_
        simp only [hitL_eq hτ0, hvv]
        rw [← hp, ← hsum]
        exact add_le_add h1 h2
      rcases path_split_right _ (by omega) hrec hblack ht p hchain with
        ⟨t', ht', hz, q, hq⟩ | ⟨s', a'', t'', hs', ha'', ht'', hcl, hz, -, q, hr⟩
      · -- the whole path is old: hand-over at the end
        have hz' : uIdx (prefixList ω (n + T')) t' = uIdx (prefixList ω (n + T')) (n + T') :=
          hz.symm
        refine fin t' T' ht' le_rfl hz' q.length 0 ?_ ?_ (by rw [hq]; simp)
        · exact_mod_cast DirectedDistances.sdp_le_length q
        · exact (DirectedDistances.sdp_le_length (Quiver.Path.nil :
            Quiver.Path (uVtx ((prefixList ω (n + T')).drop n) T') _)).trans (by simp)
      · have hdl : ((prefixList ω (n + T')).drop n).length = T' := by rw [hd]; exact hlenW
        have ha3 : a'' ≤ T' := by omega
        have hv'' : uVtx ((prefixList ω (n + T')).drop n) T' =
            uVtx ((prefixList ω (n + T')).drop n) t'' :=
          mullinVertex_ext' ((uIdx_drop_iff' _ (by omega) (by omega)).2 hz)
        obtain ⟨r, hr⟩ := hr (uVtx ((prefixList ω (n + T')).drop n) t'') rfl
        have hr1 := DirectedDistances.sdp_le_length r
        have hr2 : DirectedDistances.sdp (uVtx ((prefixList ω (n + T')).drop n) a'')
            (uVtx ((prefixList ω (n + T')).drop n) T') ≤ r.length := by
          rw [hv'']; exact hr1
        refine fin s' a'' hs' ha3 hcl q.length r.length ?_ hr2 (by rw [← hr]; push_cast; rfl)
        exact_mod_cast DirectedDistances.sdp_le_length q

end DirectedUST.Internal
