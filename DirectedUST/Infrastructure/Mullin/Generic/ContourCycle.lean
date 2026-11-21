module

public import DirectedUST.Infrastructure.Mullin.Generic.EulerBridge

/-!
# The contour exploration is a single cycle (packet C2-B)

`cstep` has exactly one cycle on `dom` (`orbCount_cstep_le_one`, via the doubled map), so the
exploration `x₀ = σ⁻¹ c₁, x₁ = cstep x₀, …` visits every dart once per period `|dom|`.  The darts
of the arc `ba = [d₀, …, d_{L-1}]` (`d_{j+1} = φ d_j`, `d_L = c₂`) give the backward run
`cstep (σ⁻¹ d_{j+1}) = σ⁻¹ d_j`, which shows that the exploration stops after `|dom| - L` steps and
that the darts it misses are exactly the reverses `α d_j`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

/-! ### `takeWhile` -/

theorem takeWhile_length_spec {α : Type*} (p : α → Bool) :
    ∀ L : List α, (L.takeWhile p).length ≤ L.length ∧
      (∀ i (hi : i < L.length), i < (L.takeWhile p).length → p L[i] = true) ∧
      (∀ hn : (L.takeWhile p).length < L.length, p L[(L.takeWhile p).length] = false)
  | [] => by simp
  | a :: L => by
    by_cases ha : p a = true
    · have ih := takeWhile_length_spec p L
      simp only [List.takeWhile_cons, ha, ite_true, List.length_cons]
      refine ⟨by omega, ?_, ?_⟩
      · intro i hi hi'
        cases i with
        | zero => simpa using ha
        | succ i => simpa using ih.2.1 i (by simpa using hi) (by omega)
      · intro hn
        simpa using ih.2.2 (by omega)
    · simp only [Bool.not_eq_true] at ha
      simp [ha]

/-! ### One cycle -/

theorem cstep_reach (h : m.IsMullin) {x y : D} (hx : x ∈ m.dom) (hy : y ∈ m.dom) :
    ∃ k, m.cstep^[k] x = y := by
  have hc := orbCount_cstep_le_one h
  have h1 : (m.dom.map (m.orbKey m.cstep)).toFinset.card ≤ 1 := by
    unfold MData.orbCount at hc
    rwa [length_eraseDups_eq_card] at hc
  have hk : m.orbKey m.cstep x = m.orbKey m.cstep y :=
    Finset.card_le_one.1 h1 _ (List.mem_toFinset.2 (List.mem_map_of_mem hx))
      _ (List.mem_toFinset.2 (List.mem_map_of_mem hy))
  exact (orbKey_eq_iff h.nodup h.permOn_cstep hx hy).1 hk

/-- The `cstep`-orbit of every dart has exactly `|dom|` elements. -/
theorem cstep_minimalPeriod (h : m.IsMullin) {x : D} (hx : x ∈ m.dom) :
    Function.minimalPeriod m.cstep x = m.dom.length := by
  classical
  obtain ⟨p0, hp0, -, hfix⟩ := h.permOn_cstep.exists_period hx
  have hper : x ∈ Function.periodicPts m.cstep := ⟨p0, hp0, hfix⟩
  have hpos : 0 < Function.minimalPeriod m.cstep x :=
    Function.minimalPeriod_pos_of_mem_periodicPts hper
  set p := Function.minimalPeriod m.cstep x with hp
  apply le_antisymm
  · have hinj : Set.InjOn (fun i => m.cstep^[i] x) (Finset.range p : Set ℕ) := by
      intro i hi j hj hij
      simpa using Function.iterate_injOn_Iio_minimalPeriod (f := m.cstep) (x := x)
        (by simpa using hi) (by simpa using hj) hij
    have := Finset.card_le_card_of_injOn (s := Finset.range p) (t := m.dom.toFinset)
      (fun i => m.cstep^[i] x) (fun i _ => by
        simpa using h.permOn_cstep.iterate_mem hx i) hinj
    rw [Finset.card_range] at this
    exact this.trans (List.toFinset_card_le _)
  · have hsub : m.dom.toFinset ⊆ (Finset.range p).image (fun i => m.cstep^[i] x) := by
      intro y hy
      obtain ⟨k, hk⟩ := cstep_reach h hx (List.mem_toFinset.1 hy)
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨k % p, Nat.mod_lt _ hpos, by
        rw [Function.iterate_mod_minimalPeriod_eq]; exact hk⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range, List.toFinset_card_of_nodup h.nodup] at this
    exact this

theorem cstep_iterate_inj (h : m.IsMullin) {x : D} (hx : x ∈ m.dom) {i j : ℕ}
    (hi : i < m.dom.length) (hj : j < m.dom.length) (hij : m.cstep^[i] x = m.cstep^[j] x) :
    i = j := by
  have := cstep_minimalPeriod h hx
  exact Function.iterate_injOn_Iio_minimalPeriod (f := m.cstep) (x := x)
    (by simpa [this] using hi) (by simpa [this] using hj) hij

theorem cstep_iterate_period (h : m.IsMullin) {x : D} (hx : x ∈ m.dom) (k : ℕ) :
    m.cstep^[k] x = x ↔ m.dom.length ∣ k := by
  rw [← cstep_minimalPeriod h hx]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd


/-! ### The arc `ba` -/

theorem iterList_take (f : D → D) {n k : ℕ} (hk : k ≤ n) (x : D) :
    (iterList f n x).take k = iterList f k x := by
  apply List.ext_getElem
  · simp [length_iterList]; omega
  · intro i h1 h2
    simp only [length_iterList, List.length_take] at h1 h2
    rw [List.getElem_take, getElem_iterList, getElem_iterList]

theorem ba_spec (h : m.IsMullin) :
    ∃ L, L = m.baSeg.length ∧ L < m.dom.length ∧ m.baSeg = iterList m.phi L m.c1 ∧
      m.phi^[L] m.c1 = m.c2 ∧ ∀ j < L, m.phi^[j] m.c1 ≠ m.c2 := by
  have hc2 : m.c2 ∈ iterList m.phi m.dom.length m.c1 := h.c2_mem_orbit
  set st := iterList m.phi m.dom.length m.c1 with hst
  obtain ⟨hle, hall, hstop⟩ := takeWhile_length_spec (fun x => decide (x ≠ m.c2)) st
  set L := (st.takeWhile fun x => decide (x ≠ m.c2)).length with hL
  have hlen : st.length = m.dom.length := length_iterList _ _ _
  have hLlt : L < m.dom.length := by
    by_contra hge
    have hLeq : L = m.dom.length := by omega
    obtain ⟨j, hj, hjeq⟩ := mem_iterList.1 hc2
    have := hall j (by omega) (by omega)
    simp only [decide_eq_true_eq] at this
    apply this
    rw [getElem_iterList]; exact hjeq
  have hbase : m.baSeg = iterList m.phi L m.c1 := by
    unfold MData.baSeg
    exact iterList_take _ hLlt.le _
  refine ⟨L, ?_, hLlt, hbase, ?_, ?_⟩
  · rw [hbase, length_iterList]
  · have := hstop (by omega)
    simp only [decide_eq_false_iff_not, ne_eq, not_not] at this
    rwa [getElem_iterList] at this
  · intro j hj
    have := hall j (by omega) hj
    simp only [decide_eq_true_eq] at this
    rwa [getElem_iterList] at this


/-! ### The contour -/

theorem contour_spec (h : m.IsMullin) :
    ∃ k, 1 ≤ k ∧ k ≤ m.dom.length ∧ m.contour = iterList m.cstep k (m.sigInv m.c1) ∧
      m.cstep^[k] (m.sigInv m.c1) = m.sigInv m.c2 ∧
      ∀ i, 1 ≤ i → i < k → m.cstep^[i] (m.sigInv m.c1) ≠ m.sigInv m.c2 := by
  have hx0 : m.sigInv m.c1 ∈ m.dom := h.sigInv_mem h.c1_mem
  have ht : m.sigInv m.c2 ∈ m.dom := h.sigInv_mem h.c2_mem
  set N := m.dom.length with hN
  set x0 := m.sigInv m.c1 with hx0def
  set t := m.sigInv m.c2 with htdef
  have hNpos : 0 < N := List.length_pos_of_mem hx0
  have hper : Function.minimalPeriod m.cstep x0 = N := cstep_minimalPeriod h hx0
  -- an index in `[1, N]` with `x_i = t`
  obtain ⟨i0, hi0a, hi0b, hi0⟩ : ∃ i, 1 ≤ i ∧ i ≤ N ∧ m.cstep^[i] x0 = t := by
    obtain ⟨k, hk⟩ := cstep_reach h hx0 ht
    have hmod : m.cstep^[k % N] x0 = t := by
      rw [← hper, Function.iterate_mod_minimalPeriod_eq]; exact hk
    by_cases h0 : k % N = 0
    · refine ⟨N, hNpos, le_rfl, ?_⟩
      have : m.cstep^[N] x0 = x0 := by
        rw [← hper]; exact Function.iterate_minimalPeriod
      rw [this, ← hmod, h0]; rfl
    · exact ⟨k % N, Nat.pos_of_ne_zero h0, (Nat.mod_lt _ hNpos).le, hmod⟩
  set st := iterList m.cstep (N + 2) x0 with hst
  set L := (st.drop 1).take N with hL
  have hLlen : L.length = N := by
    simp only [hL, List.length_take, List.length_drop, hst, length_iterList]; omega
  have hLget : ∀ i (hi : i < L.length), L[i] = m.cstep^[i + 1] x0 := by
    intro i hi
    simp only [hL, List.getElem_take, List.getElem_drop, hst, getElem_iterList]
    rw [add_comm 1 i]
  obtain ⟨hle, hall, hstop⟩ := takeWhile_length_spec (fun x => decide (x ≠ t)) L
  set n := (L.takeWhile fun x => decide (x ≠ t)).length with hn
  have hnlt : n < N := by
    by_contra hge
    have h1 := hall (i0 - 1) (by omega) (by omega)
    simp only [decide_eq_true_eq] at h1
    rw [hLget _ (by omega)] at h1
    apply h1
    rw [show i0 - 1 + 1 = i0 by omega]; exact hi0
  have hstop' := hstop (by omega)
  simp only [decide_eq_false_iff_not, ne_eq, not_not] at hstop'
  rw [hLget _ (by omega)] at hstop'
  refine ⟨n + 1, by omega, by omega, ?_, hstop', ?_⟩
  · have hc : m.contour = st.take (n + 1) := rfl
    rw [hc, hst, iterList_take _ (by omega)]
  · intro i hi1 hi2
    have h1 := hall (i - 1) (by omega) (by omega)
    simp only [decide_eq_true_eq] at h1
    rw [hLget _ (by omega), show i - 1 + 1 = i by omega] at h1
    exact h1


/-! ### The darts missed by the contour -/

/-- All the facts about the contour used downstream, in one statement: the contour is the first
`k = |dom| - |ba|` states `E 0, …, E (k-1)` of the exploration `E i = cstep^[i] (σ⁻¹ c₁)`,
`E k = σ⁻¹ c₂`, and the states missed are the reverses `α d_j` of the darts of `ba`,
`α d_j = E (|dom| - 1 - j)`. -/
theorem contour_data (h : m.IsMullin) :
    ∃ k L, L = m.baSeg.length ∧ 1 ≤ k ∧ k + L = m.dom.length ∧
      m.contour = iterList m.cstep k (m.sigInv m.c1) ∧
      m.cstep^[k] (m.sigInv m.c1) = m.sigInv m.c2 ∧
      m.baSeg = iterList m.phi L m.c1 ∧
      ∀ j < L, m.alp (m.phi^[j] m.c1) = m.cstep^[m.dom.length - 1 - j] (m.sigInv m.c1) := by
  obtain ⟨k, hk1, hkN, hcont, hkt, -⟩ := contour_spec h
  obtain ⟨L, hLeq, hLN, hba, hphiL, -⟩ := ba_spec h
  have hx0 : m.sigInv m.c1 ∈ m.dom := h.sigInv_mem h.c1_mem
  set d : ℕ → D := fun j => m.phi^[j] m.c1 with hd
  have hdmem : ∀ j, d j ∈ m.dom := fun j => h.permOn_phi.iterate_mem h.c1_mem j
  have hdsucc : ∀ j, d (j + 1) = m.sig (m.alp (d j)) := fun j => by
    simp only [hd]; rw [Function.iterate_succ_apply']; rfl
  have halp : ∀ j, m.alp (d j) = m.sigInv (d (j + 1)) := fun j => by
    rw [hdsucc, h.sigInv_sig (h.alp_mem (hdmem j))]
  have hback : ∀ j < L, m.cstep (m.sigInv (d (j + 1))) = m.sigInv (d j) := by
    intro j hj
    have hdj : d j ∈ m.baSeg := by
      rw [hba]; exact mem_iterList.2 ⟨j, hj, rfl⟩
    have htj : m.tree (d j) = true := h.tree_baSeg _ hdj
    rw [← halp]
    have : m.tree (m.alp (d j)) = true := h.tree_alp (hdmem j) htj
    simp only [MData.cstep, this, ite_true, h.alp_alp (hdmem j)]
  have hrun : ∀ i ≤ L, m.cstep^[i] (m.sigInv (d L)) = m.sigInv (d (L - i)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega),
        show L - i = (L - (i + 1)) + 1 by omega]
      exact hback _ (by omega)
  have hdL : d L = m.c2 := hphiL
  have hd0 : d 0 = m.c1 := rfl
  have hrunL : m.cstep^[L] (m.sigInv m.c2) = m.sigInv m.c1 := by
    have := hrun L le_rfl
    rwa [hdL, Nat.sub_self, hd0] at this
  have hper := cstep_minimalPeriod h hx0
  have hkL : k + L = m.dom.length := by
    have hfix : m.cstep^[k + L] (m.sigInv m.c1) = m.sigInv m.c1 := by
      rw [add_comm, Function.iterate_add_apply, hkt, hrunL]
    have hdvd := (cstep_iterate_period h hx0 _).1 hfix
    obtain ⟨c, hc⟩ := hdvd
    have hNpos : 0 < m.dom.length := List.length_pos_of_mem hx0
    rcases c with _ | _ | c
    · omega
    · omega
    · nlinarith
  refine ⟨k, L, hLeq, hk1, hkL, hcont, hkt, hba, ?_⟩
  intro j hj
  show m.alp (d j) = _
  rw [halp]
  have h1 := hrun (L - (j + 1)) (by omega)
  rw [show L - (L - (j + 1)) = j + 1 by omega, hdL] at h1
  rw [← h1, ← hkt, ← Function.iterate_add_apply]
  congr 1
  omega


/-! ### Adequacy of the contour -/

theorem IsMullin.contour_subset_dom (h : m.IsMullin) {d : D} (hd : d ∈ m.contour) : d ∈ m.dom := by
  obtain ⟨k, L, -, -, -, hcont, -⟩ := contour_data h
  rw [hcont] at hd
  obtain ⟨i, -, rfl⟩ := mem_iterList.1 hd
  exact h.permOn_cstep.iterate_mem (h.sigInv_mem h.c1_mem) i

/-- The contour is a duplicate-free list of darts. -/
theorem IsMullin.contour_nodup (h : m.IsMullin) : m.contour.Nodup := by
  obtain ⟨k, L, -, -, hkL, hcont, -⟩ := contour_data h
  have hx0 : m.sigInv m.c1 ∈ m.dom := h.sigInv_mem h.c1_mem
  rw [hcont, List.nodup_iff_injective_get]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hi' : i < k := by simpa [length_iterList] using hi
  have hj' : j < k := by simpa [length_iterList] using hj
  simp only [List.get_eq_getElem, getElem_iterList] at hij
  exact Fin.ext (cstep_iterate_inj h hx0 (i := i) (j := j) (by omega) (by omega) hij)

/-- The contour contains exactly the darts which are not reverses of darts of `ba`. -/
theorem IsMullin.mem_contour_iff (h : m.IsMullin) {d : D} (hd : d ∈ m.dom) :
    d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp := by
  obtain ⟨k, L, hL, hk1, hkL, hcont, hkt, hba, halp⟩ := contour_data h
  have hx0 : m.sigInv m.c1 ∈ m.dom := h.sigInv_mem h.c1_mem
  have hNpos : 0 < m.dom.length := List.length_pos_of_mem hx0
  have hmapmem : d ∈ m.baSeg.map m.alp ↔ ∃ j < L, m.alp (m.phi^[j] m.c1) = d := by
    rw [hba, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, hj, rfl⟩ := mem_iterList.1 hx
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, mem_iterList.2 ⟨j, hj, rfl⟩, rfl⟩
  rw [hcont, mem_iterList, hmapmem]
  constructor
  · rintro ⟨i, hik, rfl⟩ ⟨j, hj, hjeq⟩
    rw [halp j hj] at hjeq
    have := cstep_iterate_inj h hx0 (by omega) (by omega) hjeq.symm
    omega
  · intro hn
    obtain ⟨i, hi⟩ := cstep_reach h hx0 hd
    have hper : Function.minimalPeriod m.cstep (m.sigInv m.c1) = m.dom.length :=
      cstep_minimalPeriod h hx0
    have hi' : m.cstep^[i % m.dom.length] (m.sigInv m.c1) = d := by
      rw [← hper, Function.iterate_mod_minimalPeriod_eq]; exact hi
    have hlt : i % m.dom.length < m.dom.length := Nat.mod_lt _ hNpos
    by_cases hik : i % m.dom.length < k
    · exact ⟨_, hik, hi'⟩
    · exfalso
      apply hn
      refine ⟨m.dom.length - 1 - i % m.dom.length, by omega, ?_⟩
      rw [halp _ (by omega), show m.dom.length - 1 - (m.dom.length - 1 - i % m.dom.length) =
        i % m.dom.length by omega]
      exact hi'

/-- The contour has `size` darts. -/
theorem IsMullin.contour_length (h : m.IsMullin) : m.contour.length = m.size := by
  obtain ⟨k, L, hL, hk1, hkL, hcont, -⟩ := contour_data h
  rw [hcont, length_iterList, MData.IsMullin.size_eq h]
  omega

/-- The last dart of the contour is followed by the state `σ⁻¹ c₂`. -/
theorem IsMullin.contour_hend (h : m.IsMullin) :
    ∀ x, m.contour.getLast? = some x → m.cstep x = m.sigInv m.c2 := by
  obtain ⟨k, L, hL, hk1, hkL, hcont, hkt, -⟩ := contour_data h
  intro x hx
  rw [hcont, List.getLast?_eq_getElem?, length_iterList,
    getElem?_iterList] at hx
  simp only [show k - 1 < k by omega, ite_true, Option.some.injEq] at hx
  rw [← hx, ← Function.iterate_succ_apply' m.cstep (k - 1) (m.sigInv m.c1),
    show (k - 1).succ = k by omega]
  exact hkt

end DirectedUST.Mullin
