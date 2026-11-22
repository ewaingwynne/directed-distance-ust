module

public import DirectedUST.Internal.Section4.ShiftLeft
public import DirectedUST.Infrastructure.Mullin.Infinite.DartSplit

/-!
# PM-L: the left cut as a function of the prefix (packet SL)

For `n = τ_k` and the shifted walk `ω' = θ_n ω`, the increments `D_j`, `j > -k`, of the canonical
Busemann function are a measurable function of the prefix `Z|[0,n]` and of finitely many right
increments `D'_1, …, D'_N` of the shifted walk (`busemannFn_prefix_left`).  Proof (no topology):

* `path_decomp` (TM): a directed path from an old vertex to a vertex visited at a time `≥ n` splits
  into a path of the prefix map `E_{0,n}`, one *exit dart* `(a, b)`, `a < n ≤ b`, and a path of the
  window map; `exit_classify`, `exit_arrow` identify the exit darts with the exits `(a, i)` of the
  prefix (`exitSet`: the red dart `(n-1, n)` for `i = 0`, and the black darts of the open `e2`
  steps `a` of the prefix, `i = R(n) - R(a-1)`), whose heads are the vertices `x'_i` of the shifted
  walk;
* `exit_formula`: `d(u_t, u_{n+T'}) = min_{(a,i)} [d_{E_{0,n}}(u_t, u_a) + 1 + d'(x'_i, u'_{T'})]` for
  old times `t < n` (oracle: 9848 vertex checks, 0 mismatches);
* `old_value_eq`: hence `d(u_t, u_{n+T'}) - d'(x'_0, u'_{T'})` depends only on the prefix and on the
  values `B'(i)` at the exit indices (`iInf_shift`);
* `value_eq_at`, `prefix_left_det`: the same for the vertices `x_{-k}`, `x_{m}` (`m > -k`), old or new;
* `busemannFn_prefix_left`: `Ψ` is read off by choice from the deterministic statement, using only
  the first `prefixDepth w j` right increments, hence it is measurable.
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

theorem Rw_prefixList_walkAt (Z : ℕ → Step) {n j : ℕ} (hj : j ≤ n) :
    Rw (prefixList Z n) j = (walkAt Z j).2 := by
  unfold Rw; rw [← walkAt_eq_listWalkAt Z hj]

theorem walkAt_succ_snd_ge (Z : ℕ → Step) (n : ℕ) :
    (walkAt Z n).2 - 1 ≤ (walkAt Z (n + 1)).2 := by
  rw [walkAt_succ_eq]
  cases Z n <;> (simp [Step.vec]; try omega)

/-- before the first hit of level `-m` by `R`, `R` stays above `-m` -/
theorem walkAt_snd_gt_of_lt_hitTimeR {Z : ℕ → Step} {m n : ℕ} (h : hitTimeR Z m = some n) :
    ∀ j < n, -(m : ℤ) < (walkAt Z j).2 := by
  rw [hitTimeR_eq_some_iff] at h
  obtain ⟨-, hmin⟩ := h
  intro j
  induction j with
  | zero =>
    intro hj
    have := hmin 0 hj
    rw [walkAt_zero_eq] at this ⊢
    simp only at this ⊢
    omega
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hmin (j + 1) hj
    have := walkAt_succ_snd_ge Z j
    omega

theorem hitTimeR_zero (Z : ℕ → Step) : hitTimeR Z 0 = some 0 := by
  rw [hitTimeR_eq_some_iff]
  exact ⟨by simp [walkAt_zero_eq], fun j hj => absurd hj (by omega)⟩

/-- the step before the first hit of level `-m` is an `n2` step -/
theorem step_eq_n2_of_hitTimeR {Z : ℕ → Step} {m n : ℕ} (h : hitTimeR Z m = some n) (hn : 1 ≤ n) :
    Z (n - 1) = Step.n2 := by
  have h1 := walkAt_snd_gt_of_lt_hitTimeR h (n - 1) (by omega)
  have h2 := ((hitTimeR_eq_some_iff Z m n).1 h).1
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 ⊢
  rw [walkAt_succ_eq] at h2
  cases hz : Z n' <;> simp only [hz, Step.vec] at h2 <;> first | rfl | (exfalso; omega)

/-- the step before the first hit of level `-k` by `L` is an `n1` step -/
theorem step_eq_n1_of_hitTimeL {Z : ℕ → Step} {m n : ℕ} (h : hitTimeL Z m = some n) (hn : 1 ≤ n) :
    Z (n - 1) = Step.n1 := by
  have h1 := walkAt_fst_gt_of_lt_hitTimeL h (n - 1) (by omega)
  have h2 := ((hitTimeL_eq_some_iff Z m n).1 h).1
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 ⊢
  rw [walkAt_succ_eq] at h2
  cases hz : Z n' <;> simp only [hz, Step.vec] at h2 <;> first | rfl | (exfalso; omega)


/-! ### Exit data of a prefix -/

theorem Rw_take (xs : List Step) {n j : ℕ} (hj : j ≤ n) : Rw (xs.take n) j = Rw xs j := by
  unfold Rw listWalkAt; rw [List.take_take, Nat.min_eq_left hj]

theorem getElem?_prefixList (Z : ℕ → Step) {N i : ℕ} (hi : i < N) :
    (prefixList Z N)[i]? = some (Z i) := by
  unfold prefixList
  rw [List.getElem?_map, List.getElem?_range hi]
  rfl

/-- the exit data of a prefix `w`: pairs `(a, i)` such that the dart leaving the prefix map from the
tail `u_a` ends at the vertex `x'_i` of the shifted walk (`i = 0`: the red dart `(n-1, n)`; `i ≥ 1`:
the black dart of an open `e2` step `a` of `w`, `i = R(n) - R(a-1)`) -/
def exitSet (w : List Step) : Set (ℕ × ℕ) :=
  {p | (p.2 = 0 ∧ 1 ≤ w.length ∧ p.1 = w.length - 1) ∨
    (1 ≤ p.1 ∧ p.1 ≤ w.length ∧ w[p.1 - 1]? = some Step.e2 ∧
      (∀ j, p.1 ≤ j → j ≤ w.length → Rw w (p.1 - 1) < Rw w j) ∧
      (p.2 : ℤ) = Rw w w.length - Rw w (p.1 - 1))}

theorem dart_kind' {xs : List Step} {x : MDart} (hx : x ∈ orientation xs) :
    (isBlack x = false ∧ ∃ j ∈ redTimes xs, tpair xs x = (j - 1, j)) ∨
    (isBlack x = true ∧ tpair xs x ∈ blackPairs xs) := by
  rcases mem_dictSet_of_orientation hx with ⟨j, hj, hq⟩ | ⟨p, hp, hq⟩
  · exact Or.inl ⟨(Prod.mk.inj hq).1, j, hj, (Prod.mk.inj hq).2⟩
  · have e : tpair xs x = (p.1, p.2) := (Prod.mk.inj hq).2
    refine Or.inr ⟨(Prod.mk.inj hq).1, ?_⟩
    rw [e]; exact hp

/-- **Exit classification**: a dart of the whole map leaving the prefix map `E_{0,n}` (`a < n ≤ b`)
is an exit of the prefix, and its head is the vertex `x'_i` of the shifted walk -/
theorem exit_classify (ω : ℕ → Step) {k n T' : ℕ} (hk : hitTimeL ω k = some n)
    {x : MDart} (hx : x ∈ orientation (prefixList ω (n + T'))) {a b : ℕ}
    (hab : tpair (prefixList ω (n + T')) x = (a, b)) (ha : a < n) (hb : n ≤ b) :
    ∃ i, (a, i) ∈ exitSet ((prefixList ω (n + T')).take n) ∧
      hitTimeR (shiftN n ω) i = some (b - n) := by
  have hlt := tpair_lt hx
  rw [hab] at hlt
  simp only at hlt
  have hlen : (prefixList ω (n + T')).length = n + T' := prefixList_length _ _
  have htake : ((prefixList ω (n + T')).take n).length = n := by rw [List.length_take]; omega
  have hn1 : 1 ≤ n := by omega
  have hstep := step_eq_n1_of_hitTimeL hk hn1
  rcases dart_kind' hx with ⟨-, j, ⟨hj1, hj2, hj3⟩, hq⟩ | ⟨-, hbp⟩
  · rw [hab] at hq
    obtain ⟨h1, h2⟩ := Prod.mk.inj hq
    refine ⟨0, Or.inl ⟨rfl, by rw [htake]; omega, by rw [htake]; omega⟩, ?_⟩
    rw [show b - n = 0 by omega]; exact hitTimeR_zero _
  · rw [hab] at hbp
    obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := hbp
    simp only at hp1 hp2 hp3 hp4 hp5 hp6 hp7
    have hbn : n < b := by
      rcases Nat.eq_or_lt_of_le hb with h | h
      · exfalso
        rw [← h] at hp5
        have := getElem?_prefixList ω (N := n + T') (i := n - 1) (by omega)
        rw [hp5] at this
        have h2 := Option.some.inj this
        rw [hstep] at h2
        exact absurd h2 (by decide)
      · exact h
    have hR : ∀ j, j ≤ n + T' → Rw (prefixList ω (n + T')) j = (walkAt ω j).2 :=
      fun j hj => Rw_prefixList_walkAt ω hj
    have hp6' : (walkAt ω (a - 1)).2 = (walkAt ω b).2 := by
      rw [← hR _ (by omega), ← hR _ (by omega)]; exact hp6
    have hp7' : ∀ j, a ≤ j → j < b → (walkAt ω b).2 < (walkAt ω j).2 := by
      intro j h1 h2
      have := hp7 j h1 h2
      rwa [hR _ (by omega), hR _ (by omega)] at this
    have hRa : (walkAt ω (a - 1)).2 < (walkAt ω n).2 := by
      have := hp7' n ha.le hbn
      rw [hp6']; exact this
    have hi : ((((walkAt ω n).2 - (walkAt ω (a - 1)).2).toNat : ℕ) : ℤ) =
        (walkAt ω n).2 - (walkAt ω (a - 1)).2 := Int.toNat_of_nonneg (by omega)
    refine ⟨((walkAt ω n).2 - (walkAt ω (a - 1)).2).toNat,
      Or.inr ⟨hp1, by rw [htake]; omega, ?_, ?_, ?_⟩, ?_⟩
    · simp only
      rw [List.getElem?_take_of_lt (by omega)]; exact hp4
    · intro j hj1 hj2
      simp only at hj1 ⊢
      rw [htake] at hj2
      rw [Rw_take _ (by omega), Rw_take _ (by omega), hR _ (by omega), hR _ (by omega)]
      have := hp7' j hj1 (by omega)
      omega
    · simp only
      rw [htake, Rw_take _ (by omega), Rw_take _ (by omega), hR _ (by omega), hR _ (by omega), hi]
    · rw [hitTimeR_eq_some_iff]
      have hw := walkAt_add ω n (b - n)
      rw [show n + (b - n) = b by omega] at hw
      have hw' := congrArg Prod.snd hw
      simp only at hw'
      refine ⟨?_, fun j hj => ?_⟩
      · omega
      · have h1 := hp7' (n + j) (by omega) (by omega)
        have hw2 := congrArg Prod.snd (walkAt_add ω n j)
        simp only at hw2
        omega


/-- **Exit darts exist**: for an exit `(a, i)` of the prefix, with `hitTimeR ω' i = some η`, there is
an arrow `u_a → u_{n+η}` of the map of `m_{0,n+T'}` -/
theorem exit_arrow (ω : ℕ → Step) {k n T' : ℕ} (hk : hitTimeL ω k = some n) {a i η : ℕ}
    (he : (a, i) ∈ exitSet ((prefixList ω (n + T')).take n))
    (hη : hitTimeR (shiftN n ω) i = some η) (hηT : η ≤ T') :
    DirectedDistances.sdp (uVtx (prefixList ω (n + T')) a)
      (uVtx (prefixList ω (n + T')) (n + η)) ≤ 1 := by
  have hlen : (prefixList ω (n + T')).length = n + T' := prefixList_length _ _
  have htake : ((prefixList ω (n + T')).take n).length = n := by rw [List.length_take]; omega
  have hR : ∀ j, j ≤ n + T' → Rw (prefixList ω (n + T')) j = (walkAt ω j).2 :=
    fun j hj => Rw_prefixList_walkAt ω hj
  have hmem : ∃ q : Bool × ℕ × ℕ, q ∈ dictSet (prefixList ω (n + T')) ∧ q.2 = (a, n + η) := by
    rcases he with ⟨h0, h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
    · simp only at h0 h2
      rw [htake] at h1 h2
      have hη0 : η = 0 := by
        rw [h0, hitTimeR_zero] at hη; exact (Option.some.inj hη).symm
      have hstep := step_eq_n1_of_hitTimeL hk h1
      refine ⟨(false, n - 1, n), Or.inl ⟨n, ⟨h1, by omega, Or.inr ?_⟩, rfl⟩, ?_⟩
      · rw [getElem?_prefixList ω (by omega), hstep]
      · simp only [hη0, h2, Nat.add_zero]
    · simp only at h1 h2 h3 h4 h5
      rw [htake] at h2 h4 h5
      have hRw : ∀ j, j ≤ n → Rw ((prefixList ω (n + T')).take n) j = (walkAt ω j).2 := fun j hj => by
        rw [Rw_take _ hj, hR _ (by omega)]
      have hi1 : 1 ≤ i := by
        have := h4 n h2 le_rfl
        rw [hRw _ (by omega), hRw _ le_rfl] at this
        rw [hRw _ le_rfl, hRw _ (by omega)] at h5
        omega
      have hη1 : 1 ≤ η := by
        by_contra h0
        have : η = 0 := by omega
        rw [this] at hη
        have := ((hitTimeR_eq_some_iff _ i 0).1 hη).1
        rw [walkAt_zero_eq] at this
        simp only at this
        omega
      have hstep := step_eq_n2_of_hitTimeR hη hη1
      have hwη := (hitTimeR_eq_some_iff _ i η).1 hη
      have hw := congrArg Prod.snd (walkAt_add ω n η)
      simp only at hw
      refine ⟨(true, a, n + η), Or.inr ⟨(a, n + η), ⟨h1, by omega, by omega, ?_, ?_, ?_, ?_⟩, rfl⟩, ?_⟩
      · simp only
        rw [List.getElem?_take_of_lt (by omega)] at h3
        exact h3
      · simp only
        rw [getElem?_prefixList ω (by omega)]
        simp only [shiftN] at hstep
        rw [show n + (η - 1) = n + η - 1 by omega] at hstep
        rw [hstep]
      · simp only
        rw [hR _ (by omega), hR _ (by omega)]
        have := hwη.1
        rw [hRw _ le_rfl, hRw _ (by omega)] at h5
        omega
      · intro j hj1 hj2
        simp only at hj1 hj2 ⊢
        rw [hR _ (by omega), hR _ (by omega)]
        by_cases hjn : j ≤ n
        · have := h4 j hj1 (by omega)
          rw [hRw _ (by omega), hRw _ hjn] at this
          have := hwη.1
          rw [hRw _ le_rfl, hRw _ (by omega)] at h5
          omega
        · have := walkAt_snd_gt_of_lt_hitTimeR hη (j - n) (by omega)
          have hw2 := congrArg Prod.snd (walkAt_add ω n (j - n))
          simp only at hw2
          rw [show n + (j - n) = j by omega] at hw2
          have := hwη.1
          rw [hRw _ le_rfl, hRw _ (by omega)] at h5
          omega
      · rfl
  obtain ⟨q, hq, hq2⟩ := hmem
  have hq' : q ∈ tpairSet (prefixList ω (n + T')) := by rw [tpairSet_eq]; exact hq
  obtain ⟨x, hx, rfl⟩ := hq'
  have hxt : tpair (prefixList ω (n + T')) x = (a, n + η) := hq2
  have : Nonempty (uVtx (prefixList ω (n + T')) a ⟶ uVtx (prefixList ω (n + T')) (n + η)) :=
    ⟨⟨x, hx, by rw [tpair_tail hx, hxt]; rfl, by rw [tpair_head hx, hxt]; rfl⟩⟩
  obtain ⟨f⟩ := this
  exact (DirectedDistances.sdp_le_length f.toPath).trans (by simp [Quiver.Hom.toPath])


/-- the hitting time of level `-i` by `R`, `0` if there is none -/
noncomputable def hitR (ω : ℕ → Step) (i : ℕ) : ℕ := (hitTimeR ω i).getD 0

theorem hrec_of_hitTimeL {ω : ℕ → Step} {k n N : ℕ} (hk : hitTimeL ω k = some n) (hN : n ≤ N) :
    ∀ r < n, Lpos (prefixList ω N) n < Lpos (prefixList ω N) r := by
  intro r hr
  rw [Lpos_prefixList ω hN, Lpos_prefixList ω (by omega)]
  have := walkAt_fst_gt_of_lt_hitTimeL hk r hr
  have := ((hitTimeL_eq_some_iff ω k n).1 hk).1
  omega

/-- **The exit formula** (design §2.3, PM-L): for an old vertex `u_t`, `t < n = τ_k`, and a critical
stage `n + T'`, `d(u_t, u_T)` is the minimum over the exits `(a, i)` of the prefix of
`d_{E_{0,n}}(u_t, u_a) + 1 + d'(x'_i, u'_{T'})`, the last distance computed in the shifted walk. -/
theorem exit_formula (ω : ℕ → Step) {k n T' : ℕ} (hk : hitTimeL ω k = some n)
    (hη : ∀ e ∈ exitSet ((prefixList ω (n + T')).take n),
      ∃ η, hitTimeR (shiftN n ω) e.2 = some η ∧ η ≤ T') {t : ℕ} (ht : t < n) :
    DirectedDistances.sdp (uVtx (prefixList ω (n + T')) t) (uVtx (prefixList ω (n + T')) (n + T')) =
      ⨅ e : exitSet ((prefixList ω (n + T')).take n),
        (DirectedDistances.sdp (uVtx ((prefixList ω (n + T')).take n) t)
            (uVtx ((prefixList ω (n + T')).take n) e.1.1) + 1 +
          DirectedDistances.sdp (uVtx (prefixList (shiftN n ω) T') (hitR (shiftN n ω) e.1.2))
            (uVtx (prefixList (shiftN n ω) T') T')) := by
  have hlen : (prefixList ω (n + T')).length = n + T' := prefixList_length _ _
  have hrec := hrec_of_hitTimeL hk (Nat.le_add_right n T')
  have hN := newClosed_of_recordLow _ hrec
  apply le_antisymm
  · refine le_iInf fun ⟨⟨a, i⟩, he⟩ => ?_
    obtain ⟨η, hη1, hη2⟩ := hη _ he
    have hhit : hitR (shiftN n ω) i = η := by simp [hitR, hη1]
    simp only [hhit]
    have hale : a ≤ n := by
      rcases he with ⟨h0, h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩ <;> simp only at * <;>
        (rw [List.length_take, hlen] at *; omega)
    have e1 := sdp_take_le (prefixList ω (n + T')) n ht.le hale
    have e2 := exit_arrow ω hk he hη1 hη2
    have e3 := sdp_shift_prefix ω (c := n) hN (s := η) (t := T') hη2 le_rfl
    have h1 : DirectedDistances.sdp (uVtx (prefixList ω (n + T')) a)
        (uVtx (prefixList ω (n + T')) (n + T')) ≤
        1 + DirectedDistances.sdp (uVtx (prefixList (shiftN n ω) T') η)
          (uVtx (prefixList (shiftN n ω) T') T') := by
      refine (DirectedDistances.sdp_triangle _ (uVtx (prefixList ω (n + T')) (n + η)) _).trans ?_
      rw [e3]
      gcongr
    calc DirectedDistances.sdp (uVtx (prefixList ω (n + T')) t) (uVtx (prefixList ω (n + T')) (n + T'))
        ≤ DirectedDistances.sdp (uVtx (prefixList ω (n + T')) t) (uVtx (prefixList ω (n + T')) a) +
            DirectedDistances.sdp (uVtx (prefixList ω (n + T')) a) (uVtx (prefixList ω (n + T')) (n + T')) :=
          DirectedDistances.sdp_triangle _ _ _
      _ ≤ DirectedDistances.sdp (uVtx ((prefixList ω (n + T')).take n) t)
            (uVtx ((prefixList ω (n + T')).take n) a) +
          (1 + DirectedDistances.sdp (uVtx (prefixList (shiftN n ω) T') η)
          (uVtx (prefixList (shiftN n ω) T') T')) := add_le_add e1 h1
      _ = _ := by rw [add_assoc]
  · refine le_iInf fun p => ?_
    rcases path_decomp (prefixList ω (n + T')) (by omega) hrec ht p with
      ⟨t', ht', hz, -⟩ | ⟨a, b, x, hx, hab, hxa, hxb, q, r, hqr⟩
    · exfalso
      have : uIdx (prefixList ω (n + T')) (n + T') = uIdx (prefixList ω (n + T')) t' := hz
      have := lt_of_uIdx_eq_old _ hrec ht' (by omega) this
      omega
    · obtain ⟨i, hi, hhit⟩ := exit_classify ω hk hx hab hxa hxb
      have hlt := tpair_lt hx
      rw [hab] at hlt
      have hhit' : hitR (shiftN n ω) i = b - n := by simp [hitR, hhit]
      have e3 := sdp_shift_prefix ω (c := n) hN (s := b - n) (t := T') (by omega) le_rfl
      rw [show n + (b - n) = b by omega] at e3
      refine (iInf_le _ (⟨(a, i), hi⟩ : exitSet ((prefixList ω (n + T')).take n))).trans ?_
      simp only [hhit']
      have h1 := DirectedDistances.sdp_le_length q
      have h2 := DirectedDistances.sdp_le_length r
      rw [← e3] at *
      calc _ ≤ (q.length : ℕ∞) + 1 + (r.length : ℕ∞) := by gcongr
        _ = _ := by rw [← hqr]; push_cast; ring


theorem exit_formula' (ω : ℕ → Step) {k n T' : ℕ} (hk : hitTimeL ω k = some n) (W : List Step)
    (hW : W = (prefixList ω (n + T')).take n)
    (hη : ∀ e ∈ exitSet W, ∃ η, hitTimeR (shiftN n ω) e.2 = some η ∧ η ≤ T') {t : ℕ} (ht : t < n) :
    DirectedDistances.sdp (uVtx (prefixList ω (n + T')) t) (uVtx (prefixList ω (n + T')) (n + T')) =
      ⨅ e : exitSet W,
        (DirectedDistances.sdp (uVtx W t) (uVtx W e.1.1) + 1 +
          DirectedDistances.sdp (uVtx (prefixList (shiftN n ω) T') (hitR (shiftN n ω) e.1.2))
            (uVtx (prefixList (shiftN n ω) T') T')) := by
  subst hW
  exact exit_formula ω hk hη ht

theorem iInf_add_nat {ι : Type*} (f : ι → ℕ∞) (c : ℕ) : (⨅ e, f e) + c = ⨅ e, (f e + c) := by
  apply le_antisymm
  · exact le_iInf fun e => by gcongr; exact iInf_le f e
  · by_cases hι : Nonempty ι
    · obtain ⟨e0, he0⟩ := ENat.exists_eq_iInf f
      calc (⨅ e, (f e + c)) ≤ f e0 + c := iInf_le (fun e => f e + c) e0
        _ = (⨅ e, f e) + c := by rw [← he0]
    · rw [not_nonempty_iff] at hι
      simp [iInf_of_isEmpty]

theorem iInf_shift {ι : Type*} (F G : ι → ℕ∞) (c d : ℕ) (h : ∀ e, F e + d = G e + c) :
    (⨅ e, F e) + d = (⨅ e, G e) + c := by
  rw [iInf_add_nat, iInf_add_nat]
  exact iInf_congr h


/-- the walks for which the Busemann function is available -/
def GoodWalk (ω : ℕ → Step) : Prop :=
  (simultaneousRunningMinTimes ω).Infinite ∧ ∀ j, (xVertex ω j).isSome

theorem busemannFn_zero_of_good {ω : ℕ → Step} (hg : GoodWalk ω) : busemannFn ω 0 = 0 :=
  (isBusemann_busemannFn ω hg.1 hg.2).1

/-- the stage distance to `u_{T}` of the vertex `x_i` as a Busemann value plus the base term -/
theorem stage_toNat {ω : ℕ → Step} (hg : GoodWalk ω) {i η T : ℕ} (hη : hitTimeR ω i = some η)
    (hT : IsCriticalAt (prefixList ω T)) (hηT : η ≤ T) :
    ((DirectedDistances.sdp (uVtx (prefixList ω T) η) (uVtx (prefixList ω T) T)).toNat : ℤ) =
      busemannFn ω i + cutBase ω T := by
  by_cases hi : i = 0
  · subst hi
    rw [hitTimeR_zero] at hη
    obtain rfl := (Option.some.inj hη).symm
    rw [Nat.cast_zero, busemannFn_zero_of_good hg, cutBase_eq_stage ω hT]; ring
  · rw [busemannFn_right_self ω hg.1 hg.2 hi hη hT hηT]; ring

theorem hitR_eq {ω : ℕ → Step} {i η : ℕ} (h : hitTimeR ω i = some η) : hitR ω i = η := by
  simp [hitR, h]

/-- **old vertices**: for an old time `t < n = τ_k` the quantity
`d(u_t, u_{n+T'}) - d'(x'_0, u'_{T'})` depends only on the prefix and on the Busemann values
`B'(i)` at the exit indices -/
theorem old_value_eq (ω₁ ω₂ : ℕ → Step) {k n T₁ T₂ : ℕ} (hk₁ : hitTimeL ω₁ k = some n)
    (hk₂ : hitTimeL ω₂ k = some n) (hw : prefixList ω₁ n = prefixList ω₂ n)
    (g₁ : GoodWalk (shiftN n ω₁)) (g₂ : GoodWalk (shiftN n ω₂))
    (hC₁ : IsCriticalAt (prefixList ω₁ (n + T₁))) (hC₂ : IsCriticalAt (prefixList ω₂ (n + T₂)))
    (hT₁ : IsCriticalAt (prefixList (shiftN n ω₁) T₁))
    (hT₂ : IsCriticalAt (prefixList (shiftN n ω₂) T₂))
    (hη₁ : ∀ e ∈ exitSet (prefixList ω₁ n), ∃ η, hitTimeR (shiftN n ω₁) e.2 = some η ∧ η ≤ T₁)
    (hη₂ : ∀ e ∈ exitSet (prefixList ω₁ n), ∃ η, hitTimeR (shiftN n ω₂) e.2 = some η ∧ η ≤ T₂)
    (hβ : ∀ e ∈ exitSet (prefixList ω₁ n),
      busemannFn (shiftN n ω₁) e.2 = busemannFn (shiftN n ω₂) e.2)
    {t : ℕ} (ht : t < n) :
    ((DirectedDistances.sdp (uVtx (prefixList ω₁ (n + T₁)) t)
        (uVtx (prefixList ω₁ (n + T₁)) (n + T₁))).toNat : ℤ) - cutBase (shiftN n ω₁) T₁ =
      ((DirectedDistances.sdp (uVtx (prefixList ω₂ (n + T₂)) t)
        (uVtx (prefixList ω₂ (n + T₂)) (n + T₂))).toNat : ℤ) - cutBase (shiftN n ω₂) T₂ := by
  have hW₁ : prefixList ω₁ n = (prefixList ω₁ (n + T₁)).take n :=
    (prefixList_take' ω₁ (Nat.le_add_right n T₁)).symm
  have hW₂ : prefixList ω₁ n = (prefixList ω₂ (n + T₂)).take n := by
    rw [hw]; exact (prefixList_take' ω₂ (Nat.le_add_right n T₂)).symm
  have f₁ := exit_formula' ω₁ hk₁ (prefixList ω₁ n) hW₁ hη₁ ht
  have f₂ := exit_formula' ω₂ hk₂ (prefixList ω₁ n) hW₂ hη₂ ht
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℕ, cutBase (shiftN n ω₁) T₁ = c :=
    ⟨_, cutBase_eq_stage _ hT₁⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℕ, cutBase (shiftN n ω₂) T₂ = c :=
    ⟨_, cutBase_eq_stage _ hT₂⟩
  have key : (DirectedDistances.sdp (uVtx (prefixList ω₁ (n + T₁)) t)
        (uVtx (prefixList ω₁ (n + T₁)) (n + T₁))) + c₂ =
      (DirectedDistances.sdp (uVtx (prefixList ω₂ (n + T₂)) t)
        (uVtx (prefixList ω₂ (n + T₂)) (n + T₂))) + c₁ := by
    rw [f₁, f₂]
    refine iInf_shift _ _ _ _ fun ⟨e, he⟩ => ?_
    obtain ⟨η₁, h1, h1'⟩ := hη₁ e he
    obtain ⟨η₂, h2, h2'⟩ := hη₂ e he
    rw [hitR_eq h1, hitR_eq h2]
    have s1 := stage_toNat g₁ h1 hT₁ h1'
    have s2 := stage_toNat g₂ h2 hT₂ h2'
    have n1 := sdp_ne_top_stage (shiftN n ω₁) hT₁ h1'
    have n2 := sdp_ne_top_stage (shiftN n ω₂) hT₂ h2'
    obtain ⟨m₁, hm₁⟩ := ENat.ne_top_iff_exists.1 n1
    obtain ⟨m₂, hm₂⟩ := ENat.ne_top_iff_exists.1 n2
    rw [← hm₁] at s1 ⊢
    rw [← hm₂] at s2 ⊢
    have hb := hβ e he
    simp only [ENat.toNat_natCast] at s1 s2
    rw [hc₁] at s1
    rw [hc₂] at s2
    have hnat : m₁ + c₂ = m₂ + c₁ := by
      have : (m₁ : ℤ) + c₂ = m₂ + c₁ := by rw [s1, s2, hb]; ring
      exact_mod_cast this
    have : (m₁ : ℕ∞) + c₂ = m₂ + c₁ := by exact_mod_cast hnat
    simp only
    rw [add_assoc _ (m₁ : ℕ∞), this, ← add_assoc]
  have n1 := sdp_ne_top_stage ω₁ hC₁ (by omega : t ≤ n + T₁)
  have n2 := sdp_ne_top_stage ω₂ hC₂ (by omega : t ≤ n + T₂)
  obtain ⟨a₁, ha₁⟩ := ENat.ne_top_iff_exists.1 n1
  obtain ⟨a₂, ha₂⟩ := ENat.ne_top_iff_exists.1 n2
  rw [← ha₁, ← ha₂] at key ⊢
  have : a₁ + c₂ = a₂ + c₁ := by exact_mod_cast key
  simp only [ENat.toNat_natCast]
  rw [hc₁, hc₂]
  have : (a₁ : ℤ) + c₂ = a₂ + c₁ := by exact_mod_cast this
  linarith


/-! ### Values of the Busemann function at the old, shared and new vertices -/

/-- `busemannFn` at a vertex `x_m = u_τ` read at the critical stage `T` -/
theorem busemannFn_vertex_stage (ω : ℕ → Step) (hg : GoodWalk ω) {m : ℤ} {τ T : ℕ}
    (hx : xVertex ω m = some (uVert ω τ)) (hT : IsCriticalAt (prefixList ω T)) (hτ : τ ≤ T) :
    busemannFn ω m =
      ((DirectedDistances.sdp (uVtx (prefixList ω T) τ) (uVtx (prefixList ω T) T)).toNat : ℤ) -
        cutBase ω T := by
  rw [busemannFn_eq_cut ω hg.1 hg.2 hx hT (isVert_mono ω hτ (isVert_uVert ω τ)),
    sdp_uVert_stage ω hT hτ]

/-- the base shift between the map of `ω` at the stage `n + T'` and the shifted map at `T'` -/
noncomputable def baseShift (ω : ℕ → Step) (n T' : ℕ) : ℤ :=
  cutBase ω (n + T') - cutBase (shiftN n ω) T'

theorem value_old (ω : ℕ → Step) (hg : GoodWalk ω) {m : ℤ} {τ n T' : ℕ}
    (hx : xVertex ω m = some (uVert ω τ)) (hT : IsCriticalAt (prefixList ω (n + T')))
    (hτ : τ ≤ n + T') :
    busemannFn ω m + baseShift ω n T' =
      ((DirectedDistances.sdp (uVtx (prefixList ω (n + T')) τ)
        (uVtx (prefixList ω (n + T')) (n + T'))).toNat : ℤ) - cutBase (shiftN n ω) T' := by
  rw [busemannFn_vertex_stage ω hg hx hT hτ]
  unfold baseShift; ring

theorem value_shared (ω : ℕ → Step) (hg : GoodWalk ω) {k n T' : ℕ} (hk : hitTimeL ω k = some n)
    (hT : IsCriticalAt (prefixList ω (n + T'))) (hT' : IsCriticalAt (prefixList (shiftN n ω) T'))
    (hrec : NewClosed (prefixList ω (n + T')) n) :
    busemannFn ω (-(k : ℤ)) + baseShift ω n T' = 0 := by
  have h := value_old ω hg (xVertex_neg_eq ω hk) hT (Nat.le_add_right n T')
  rw [h]
  have e := sdp_shift_prefix ω (c := n) hrec (s := 0) (t := T') (by omega) le_rfl
  rw [Nat.add_zero] at e
  rw [e, cutBase_eq_stage _ hT']
  ring

theorem value_new (ω : ℕ → Step) {m : ℤ} {n η i T' : ℕ} (hg : GoodWalk ω) (hg' : GoodWalk (shiftN n ω))
    (hx : xVertex ω m = some (uVert ω (n + η))) (hη : hitTimeR (shiftN n ω) i = some η)
    (hηT : η ≤ T') (hT : IsCriticalAt (prefixList ω (n + T')))
    (hT' : IsCriticalAt (prefixList (shiftN n ω) T'))
    (hrec : NewClosed (prefixList ω (n + T')) n) :
    busemannFn ω m + baseShift ω n T' = busemannFn (shiftN n ω) i := by
  have h := value_old ω hg hx hT (by omega : n + η ≤ n + T')
  rw [h]
  have e := sdp_shift_prefix ω (c := n) hrec (s := η) (t := T') hηT le_rfl
  rw [e]
  have := stage_toNat hg' hη hT' hηT
  rw [this]; ring


/-! ### Hitting times and prefixes -/

theorem eq_of_prefixList_eq {ω₁ ω₂ : ℕ → Step} {N : ℕ} (h : prefixList ω₁ N = prefixList ω₂ N) :
    ∀ i < N, ω₁ i = ω₂ i := by
  intro i hi
  have := congrArg (fun l => l[i]?) h
  simp only [getElem?_prefixList ω₁ hi, getElem?_prefixList ω₂ hi] at this
  exact Option.some.inj this

theorem hitTimeL_of_prefix_eq {ω₁ ω₂ : ℕ → Step} {N m τ : ℕ}
    (hp : prefixList ω₁ N = prefixList ω₂ N) (h : hitTimeL ω₁ m = some τ) (hτ : τ ≤ N) :
    hitTimeL ω₂ m = some τ :=
  (hitTimeL_eq_some_congr (fun i hi => eq_of_prefixList_eq hp i (by omega)) m).1 h

theorem hitTimeR_of_prefix_eq {ω₁ ω₂ : ℕ → Step} {N m τ : ℕ}
    (hp : prefixList ω₁ N = prefixList ω₂ N) (h : hitTimeR ω₁ m = some τ) (hτ : τ ≤ N) :
    hitTimeR ω₂ m = some τ :=
  (hitTimeR_eq_some_congr (fun i hi => eq_of_prefixList_eq hp i (by omega)) m).1 h

theorem walkAt_of_prefix_eq {ω₁ ω₂ : ℕ → Step} {N : ℕ}
    (hp : prefixList ω₁ N = prefixList ω₂ N) : walkAt ω₁ N = walkAt ω₂ N :=
  walkAt_congr (fun i hi => eq_of_prefixList_eq hp i hi)

theorem hitTimeL_lt {ω : ℕ → Step} {k n m τ : ℕ} (hk : hitTimeL ω k = some n)
    (hm : hitTimeL ω m = some τ) (hmk : m < k) : τ < n := by
  by_contra h
  push Not at h
  have h1 := ((hitTimeL_eq_some_iff ω k n).1 hk).1
  have h2 := ((hitTimeL_eq_some_iff ω m τ).1 hm).1
  rcases Nat.eq_or_lt_of_le h with h | h
  · subst h; omega
  · have := walkAt_fst_gt_of_lt_hitTimeL hm n h
    omega

theorem hitTimeR_ne_of_hitTimeL {ω : ℕ → Step} {k n m η : ℕ} (hk : hitTimeL ω k = some n)
    (hm : hitTimeR ω m = some η) (hn : 1 ≤ n) : η ≠ n := by
  intro h
  subst h
  have a := step_eq_n1_of_hitTimeL hk hn
  have b := step_eq_n2_of_hitTimeR hm hn
  rw [a] at b
  exact absurd b (by decide)

theorem hitTimeR_shift_gt {ω : ℕ → Step} {n m η : ℕ} (h : hitTimeR ω m = some η) (hn : n < η) :
    ∃ i : ℕ, (i : ℤ) = m + (walkAt ω n).2 ∧ 1 ≤ i ∧ hitTimeR (shiftN n ω) i = some (η - n) := by
  have hgt := walkAt_snd_gt_of_lt_hitTimeR h n hn
  have h1 := ((hitTimeR_eq_some_iff ω m η).1 h).1
  have hmin := ((hitTimeR_eq_some_iff ω m η).1 h).2
  refine ⟨((m : ℤ) + (walkAt ω n).2).toNat, ?_, ?_, ?_⟩
  · exact Int.toNat_of_nonneg (by omega)
  · omega
  · rw [hitTimeR_eq_some_iff]
    have hw := congrArg Prod.snd (walkAt_add ω n (η - n))
    rw [show n + (η - n) = η by omega] at hw
    simp only at hw
    refine ⟨by rw [Int.toNat_of_nonneg (by omega)]; omega, fun j hj => ?_⟩
    have := walkAt_snd_gt_of_lt_hitTimeR h (n + j) (by omega)
    have hw2 := congrArg Prod.snd (walkAt_add ω n j)
    simp only at hw2
    rw [Int.toNat_of_nonneg (by omega)]
    omega

/-- the Busemann values `B'(i)` agree as soon as the increments do -/
theorem busemannFn_eq_of_incr_eq {ω₁ ω₂ : ℕ → Step} (g₁ : GoodWalk ω₁) (g₂ : GoodWalk ω₂) (N : ℕ)
    (hD : ∀ i < N, incr (busemannFn ω₁) ((i : ℤ) + 1) = incr (busemannFn ω₂) ((i : ℤ) + 1)) :
    ∀ i ≤ N, busemannFn ω₁ i = busemannFn ω₂ i := by
  intro i
  induction i with
  | zero => intro _; simp [busemannFn_zero_of_good g₁, busemannFn_zero_of_good g₂]
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := hD i (by omega)
    unfold incr at h2
    simp only [add_sub_cancel_right] at h2
    push_cast
    linarith


/-! ### Determinism of the left increments -/

/-- **PM-L, pointwise**: for a vertex `x_{m'}`, `m' ≥ -k`, the quantity `B(m') + Δ`, where
`Δ` is the base shift of the stage, is determined by the prefix and by `B'(i)`, `i ≤ NB` -/
theorem value_eq_at (ω₁ ω₂ : ℕ → Step) {k n T₁ T₂ NB : ℕ} (hn : 1 ≤ n)
    (hk₁ : hitTimeL ω₁ k = some n) (hk₂ : hitTimeL ω₂ k = some n)
    (hw : prefixList ω₁ n = prefixList ω₂ n)
    (g₁ : GoodWalk ω₁) (g₂ : GoodWalk ω₂)
    (g₁' : GoodWalk (shiftN n ω₁)) (g₂' : GoodWalk (shiftN n ω₂))
    (hC₁ : IsCriticalAt (prefixList ω₁ (n + T₁))) (hC₂ : IsCriticalAt (prefixList ω₂ (n + T₂)))
    (hT₁ : IsCriticalAt (prefixList (shiftN n ω₁) T₁))
    (hT₂ : IsCriticalAt (prefixList (shiftN n ω₂) T₂))
    (hTb₁ : ∀ i ≤ NB, ∃ η, hitTimeR (shiftN n ω₁) i = some η ∧ η ≤ T₁)
    (hTb₂ : ∀ i ≤ NB, ∃ η, hitTimeR (shiftN n ω₂) i = some η ∧ η ≤ T₂)
    (hβ : ∀ i ≤ NB, busemannFn (shiftN n ω₁) i = busemannFn (shiftN n ω₂) i)
    (hexit : ∀ e ∈ exitSet (prefixList ω₁ n), e.2 ≤ NB)
    {m' : ℤ} (hm' : -(k : ℤ) ≤ m') (hnew : m' + (walkAt ω₁ n).2 ≤ NB) :
    busemannFn ω₁ m' + baseShift ω₁ n T₁ = busemannFn ω₂ m' + baseShift ω₂ n T₂ := by
  have hN₁ := newClosed_of_recordLow _ (hrec_of_hitTimeL hk₁ (Nat.le_add_right n T₁))
  have hN₂ := newClosed_of_recordLow _ (hrec_of_hitTimeL hk₂ (Nat.le_add_right n T₂))
  have hold : ∀ {τ : ℕ}, τ < n → ∀ {m₁ m₂ : ℤ}, xVertex ω₁ m₁ = some (uVert ω₁ τ) →
      xVertex ω₂ m₂ = some (uVert ω₂ τ) →
      busemannFn ω₁ m₁ + baseShift ω₁ n T₁ = busemannFn ω₂ m₂ + baseShift ω₂ n T₂ := by
    intro τ hτ m₁ m₂ hx₁ hx₂
    rw [value_old ω₁ g₁ hx₁ hC₁ (by omega), value_old ω₂ g₂ hx₂ hC₂ (by omega)]
    exact old_value_eq ω₁ ω₂ hk₁ hk₂ hw g₁' g₂' hC₁ hC₂ hT₁ hT₂
      (fun e he => by
        obtain ⟨η, h1, h2⟩ := hTb₁ e.2 (hexit e he); exact ⟨η, h1, h2⟩)
      (fun e he => by
        obtain ⟨η, h1, h2⟩ := hTb₂ e.2 (hexit e he); exact ⟨η, h1, h2⟩)
      (fun e he => hβ e.2 (hexit e he)) hτ
  rcases lt_trichotomy m' 0 with hneg | hzero | hpos
  · -- left vertices
    obtain ⟨m'', rfl⟩ : ∃ m'' : ℕ, m' = -(m'' : ℤ) := ⟨(-m').toNat, by omega⟩
    rcases Nat.lt_or_ge m'' k with hlt | hge
    · obtain ⟨τ, hτ⟩ := hitTimeL_isSome_of_xVertex g₁.2 m''
      have hτn := hitTimeL_lt hk₁ hτ hlt
      have hτ₂ := hitTimeL_of_prefix_eq hw hτ hτn.le
      exact hold hτn (xVertex_neg_eq ω₁ hτ) (xVertex_neg_eq ω₂ hτ₂)
    · have : m'' = k := by omega
      subst this
      rw [value_shared ω₁ g₁ hk₁ hC₁ hT₁ hN₁, value_shared ω₂ g₂ hk₂ hC₂ hT₂ hN₂]
  · subst hzero
    have := hold (τ := 0) (by omega) (m₁ := 0) (m₂ := 0)
      (by rw [uVert_zero_eq_origin]; exact xVertex_zero ω₁) (by rw [uVert_zero_eq_origin]; exact xVertex_zero ω₂)
    exact this
  · obtain ⟨m'', rfl⟩ : ∃ m'' : ℕ, m' = (m'' : ℤ) := ⟨m'.toNat, by omega⟩
    have hm0 : m'' ≠ 0 := by omega
    obtain ⟨η₁, h1⟩ := hitTimeR_isSome_of_xVertex g₁.2 hm0
    obtain ⟨η₂, h2⟩ := hitTimeR_isSome_of_xVertex g₂.2 hm0
    have hhw : prefixList ω₂ n = prefixList ω₁ n := hw.symm
    by_cases hlt : η₁ < n
    · have h2' := hitTimeR_of_prefix_eq hw h1 hlt.le
      obtain rfl : η₂ = η₁ := by rw [h2] at h2'; exact Option.some.inj h2'
      exact hold hlt (xVertex_nat_eq ω₁ hm0 h1) (xVertex_nat_eq ω₂ hm0 h2)
    · have hgt₁ : n < η₁ := lt_of_le_of_ne (not_lt.1 hlt) (hitTimeR_ne_of_hitTimeL hk₁ h1 hn).symm
      have hgt₂ : n < η₂ := by
        by_contra hle
        have hlt₂ : η₂ < n := lt_of_le_of_ne (not_lt.1 hle) (hitTimeR_ne_of_hitTimeL hk₂ h2 hn)
        have := hitTimeR_of_prefix_eq hhw h2 hlt₂.le
        rw [h1] at this
        have := Option.some.inj this
        omega
      obtain ⟨i₁, hi₁, hi₁1, hh₁⟩ := hitTimeR_shift_gt h1 hgt₁
      obtain ⟨i₂, hi₂, hi₂1, hh₂⟩ := hitTimeR_shift_gt h2 hgt₂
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
      have x₁ : xVertex ω₁ (m'' : ℤ) = some (uVert ω₁ (n + (η₁ - n))) := by
        rw [show n + (η₁ - n) = η₁ by omega]; exact xVertex_nat_eq ω₁ hm0 h1
      have x₂ : xVertex ω₂ (m'' : ℤ) = some (uVert ω₂ (n + (η₂ - n))) := by
        rw [show n + (η₂ - n) = η₂ by omega]; exact xVertex_nat_eq ω₂ hm0 h2
      rw [value_new ω₁ g₁ g₁' x₁ hh₁ he₁' hC₁ hT₁ hN₁, value_new ω₂ g₂ g₂' x₂ hh₂ he₂' hC₂ hT₂ hN₂]
      exact hβ i₁ hiN


/-- the largest exit index of a prefix: `max_a (R(n) - R(a))` -/
def exitBound (w : List Step) : ℕ :=
  (Finset.range (w.length + 1)).sup fun a => (Rw w w.length - Rw w a).toNat

/-- the number of right increments of the shifted walk on which `incr B j` can depend -/
def prefixDepth (w : List Step) (j : ℤ) : ℕ := exitBound w + (j + Rw w w.length).toNat

theorem exit_le_exitBound {w : List Step} {e : ℕ × ℕ} (he : e ∈ exitSet w) : e.2 ≤ exitBound w := by
  rcases he with ⟨h0, -, -⟩ | ⟨h1, h2, -, -, h5⟩
  · omega
  · have : e.2 = (Rw w w.length - Rw w (e.1 - 1)).toNat := by omega
    rw [this]
    exact Finset.le_sup (f := fun a => (Rw w w.length - Rw w a).toNat)
      (Finset.mem_range.2 (by omega))

theorem exists_stage {ω : ℕ → Step} {n : ℕ} (g : GoodWalk ω) (g' : GoodWalk (shiftN n ω)) (NB : ℕ) :
    ∃ T', IsCriticalAt (prefixList ω (n + T')) ∧ IsCriticalAt (prefixList (shiftN n ω) T') ∧
      ∀ i ≤ NB, ∃ η, hitTimeR (shiftN n ω) i = some η ∧ η ≤ T' := by
  have hex : ∀ i, ∃ η, hitTimeR (shiftN n ω) i = some η := fun i => by
    by_cases hi : i = 0
    · subst hi; exact ⟨0, hitTimeR_zero _⟩
    · exact hitTimeR_isSome_of_xVertex g'.2 hi
  set H := ∑ i ∈ Finset.range (NB + 1), hitR (shiftN n ω) i with hH
  obtain ⟨T, hTS, hT⟩ := g.1.exists_gt (n + H)
  obtain ⟨T', rfl⟩ : ∃ T', T = n + T' := ⟨T - n, by omega⟩
  have hS2 := isSRM_shift hTS (by omega : n < n + T')
  rw [show n + T' - n = T' by omega] at hS2
  refine ⟨T', (isCriticalAt_iff ω (by omega)).2 hTS, (isCriticalAt_iff _ hS2.1).2 hS2, fun i hi => ?_⟩
  obtain ⟨η, hη⟩ := hex i
  refine ⟨η, hη, ?_⟩
  have : hitR (shiftN n ω) i ≤ H :=
    Finset.single_le_sum (f := fun i => hitR (shiftN n ω) i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  rw [hitR_eq hη] at this
  omega

/-- **PM-L, deterministic form**: two walks with the same prefix up to `τ_k` and the same first
`prefixDepth` right increments of the shifted walk have the same increments right of `x_{-k}`. -/
theorem prefix_left_det (ω₁ ω₂ : ℕ → Step) {k n : ℕ} (hk₁ : hitTimeL ω₁ k = some n)
    (hk₂ : hitTimeL ω₂ k = some n) (hw : prefixList ω₁ n = prefixList ω₂ n)
    (g₁ : GoodWalk ω₁) (g₂ : GoodWalk ω₂)
    (g₁' : GoodWalk (shiftN n ω₁)) (g₂' : GoodWalk (shiftN n ω₂))
    {j : ℤ} (hj : -(k : ℤ) < j)
    (hD : ∀ i < prefixDepth (prefixList ω₁ n) j,
      incr (busemannFn (shiftN n ω₁)) ((i : ℤ) + 1) = incr (busemannFn (shiftN n ω₂)) ((i : ℤ) + 1)) :
    incr (busemannFn ω₁) j = incr (busemannFn ω₂) j := by
  by_cases hn : n = 0
  · subst hn
    have hk : k = 0 := by
      have := ((hitTimeL_eq_some_iff ω₁ k 0).1 hk₁).1
      rw [walkAt_zero_fst] at this; omega
    subst hk
    have e1 : shiftN 0 ω₁ = ω₁ := by funext i; simp [shiftN]
    have e2 : shiftN 0 ω₂ = ω₂ := by funext i; simp [shiftN]
    have hN : ((j - 1).toNat : ℕ) < prefixDepth (prefixList ω₁ 0) j := by
      unfold prefixDepth
      have : Rw (prefixList ω₁ 0) (prefixList ω₁ 0).length = 0 := by
        rw [prefixList_length]; exact Rw_zero _
      rw [this]; omega
    have := hD _ hN
    rw [e1, e2] at this
    rw [show ((j - 1).toNat : ℤ) + 1 = j by omega] at this
    exact this
  · have hn1 : 1 ≤ n := by omega
    set NB := prefixDepth (prefixList ω₁ n) j with hNB
    obtain ⟨T₁, hC₁, hT₁, hTb₁⟩ := exists_stage g₁ g₁' NB
    obtain ⟨T₂, hC₂, hT₂, hTb₂⟩ := exists_stage g₂ g₂' NB
    have hβ := busemannFn_eq_of_incr_eq g₁' g₂' NB hD
    have hexit : ∀ e ∈ exitSet (prefixList ω₁ n), e.2 ≤ NB := fun e he =>
      (exit_le_exitBound he).trans (Nat.le_add_right _ _)
    have hRn : Rw (prefixList ω₁ n) (prefixList ω₁ n).length = (walkAt ω₁ n).2 := by
      rw [prefixList_length]; exact Rw_prefixList_walkAt ω₁ le_rfl
    have hnew : ∀ m' : ℤ, m' ≤ j → m' + (walkAt ω₁ n).2 ≤ NB := fun m' hm' => by
      rw [hNB]; unfold prefixDepth; rw [hRn]; omega
    have v1 := value_eq_at ω₁ ω₂ hn1 hk₁ hk₂ hw g₁ g₂ g₁' g₂' hC₁ hC₂ hT₁ hT₂ hTb₁ hTb₂
      (fun i hi => hβ i hi) hexit (m' := j) (by omega) (hnew j le_rfl)
    have v2 := value_eq_at ω₁ ω₂ hn1 hk₁ hk₂ hw g₁ g₂ g₁' g₂' hC₁ hC₂ hT₁ hT₂ hTb₁ hTb₂
      (fun i hi => hβ i hi) hexit (m' := j - 1) (by omega) (hnew (j - 1) (by omega))
    unfold incr
    linarith


open Classical in
/-- the value of `incr B j` over the walks with prefix `w` and shifted right increments `σ`, if any -/
noncomputable def prefixValue (k : ℕ) (w : List Step) (j : ℤ) (σ : Fin (prefixDepth w j) → ℤ) : ℤ :=
  if h : ∃ ω : ℕ → Step, hitTimeL ω k = some w.length ∧ prefixList ω w.length = w ∧
      GoodWalk ω ∧ GoodWalk (shiftN w.length ω) ∧
      ∀ i : Fin (prefixDepth w j), incr (busemannFn (shiftN w.length ω)) ((i : ℕ) + 1 : ℤ) = σ i
  then incr (busemannFn h.choose) j else 0

open Classical in
/-- **PM-L** (design §2.3): right of the cut `x_{-k}`, the increments of the canonical Busemann
function are a measurable function of the prefix `Z|[0,τ_k]` and of the right increments
`(D'_{i+1})_{i ≥ 0}` of the walk shifted at `τ_k` (only finitely many of them are used). -/
theorem busemannFn_prefix_left (k : ℕ) :
    ∃ Ψ : List Step → (ℕ → ℤ) → ℤ → ℤ, (∀ w j, Measurable fun s => Ψ w s j) ∧
      ∀ᵐ ω ∂walkLaw, ∀ n, hitTimeL ω k = some n → ∀ j : ℤ, -(k : ℤ) < j →
        incr (busemannFn ω) j =
          Ψ (prefixList ω n) (fun i => incr (busemannFn (shiftN n ω)) ((i : ℤ) + 1)) j := by
  refine ⟨fun w s j => prefixValue k w j (fun i => s i), fun w j => ?_, ?_⟩
  · have h1 : Measurable fun s : ℕ → ℤ => fun i : Fin (prefixDepth w j) => s i :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    exact (measurable_of_countable (prefixValue k w j)).comp h1
  · have hall : ∀ᵐ ω ∂walkLaw, ∀ n : ℕ, (simultaneousRunningMinTimes (shiftN n ω)).Infinite ∧
        ∀ j, (xVertex (shiftN n ω) j).isSome := ae_all_iff.2 ae_good_shift
    filter_upwards [DirectedUST.prop_3_5, ae_xVertex_isSome, hall] with ω hS hx hs n hk j hj
    have hlen : (prefixList ω n).length = n := prefixList_length ω n
    generalize hw : prefixList ω n = w at hlen ⊢
    subst hlen
    have hex : ∃ ω' : ℕ → Step, hitTimeL ω' k = some w.length ∧ prefixList ω' w.length = w ∧
        GoodWalk ω' ∧ GoodWalk (shiftN w.length ω') ∧
        ∀ i : Fin (prefixDepth w j), incr (busemannFn (shiftN w.length ω')) ((i : ℕ) + 1 : ℤ) =
          incr (busemannFn (shiftN w.length ω)) ((i : ℕ) + 1 : ℤ) :=
      ⟨ω, hk, hw, ⟨hS, hx⟩, ⟨(hs _).1, (hs _).2⟩, fun i => rfl⟩
    unfold prefixValue
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hex.choose_spec
    exact prefix_left_det ω hex.choose hk h1 (hw.trans h2.symm) ⟨hS, hx⟩ h3
      ⟨(hs _).1, (hs _).2⟩ h4 hj
      (fun i hi => by rw [hw] at hi; exact (h5 ⟨i, hi⟩).symm)

end DirectedUST.Internal
