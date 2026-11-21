/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Frozen.Anchors.Prop_3_5
public import DirectedUST.Infrastructure.Walk.StrongMarkov
public import DirectedUST.Internal.Prop35.Renewal1
public import Mathlib.Data.Nat.Nth

/-!
# Lemma 3.4: the simultaneous running minimum times `T_k` and the i.i.d. excursions

`srmTime k Z : ℕ∞` is the `k`-th simultaneous running minimum time `T_k` of the walk `Z`
(Definition 3.3: `T_0 = 0`, `T_{k+1}` is the smallest element of `S` strictly after `T_k`, and `⊤`
if there is none).  We prove:

* `srmTime_add`: `T_{k+j} = T_k + T_j ∘ θ_{T_k}` (shift invariance, `lem:3.4#shift-invariance`);
* `isCoordStoppingTime_srmTime`: each `T_k` is a stopping time of the natural filtration;
* `exc j = block (T 1) j` are the excursions (3.3) as lists of steps; under `walkLaw` they are i.i.d.
  (`iIndepFun_exc`, `identDistrib_exc`), `T_{j+1} - T_j = |exc j|` a.s. (`ae_length_exc`), and `Z` is
  recovered by concatenating them (`ae_flatten_exc`).

By Proposition 3.5 (sealed anchor) all `T_k` are almost surely finite, so conditioning on
`{T_k < ∞}` in the source statement is vacuous.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Infrastructure.Walk
  DirectedUST.Internal.Prop35

namespace DirectedUST.Internal

/-- The first simultaneous running minimum time of `Z` strictly after `t` (`⊤` if there is none). -/
def nextSRM (t : ℕ∞) (Z : ℕ → Step) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ m : ℕ, n = m ∧ t < m ∧ IsSimultaneousRunningMin Z m}

/-- The `k`-th simultaneous running minimum time `T_k` (Definition 3.3), with value `⊤` when
`k > #S`; `T_0 = 0`. -/
def srmTime : ℕ → (ℕ → Step) → ℕ∞
  | 0, _ => 0
  | k + 1, Z => nextSRM (srmTime k Z) Z

theorem srmTime_zero (Z : ℕ → Step) : srmTime 0 Z = 0 := rfl

theorem srmTime_succ_eq (k : ℕ) (Z : ℕ → Step) : srmTime (k + 1) Z = nextSRM (srmTime k Z) Z := rfl

theorem nextSRM_top (Z : ℕ → Step) : nextSRM ⊤ Z = ⊤ := by
  have : {n : ℕ∞ | ∃ m : ℕ, n = m ∧ (⊤ : ℕ∞) < m ∧ IsSimultaneousRunningMin Z m} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    rintro m ⟨-, h, -⟩; exact absurd h (not_lt_of_ge le_top)
  unfold nextSRM
  rw [this, sInf_empty]

theorem nextSRM_spec {t : ℕ∞} {Z : ℕ → Step} (h : nextSRM t Z ≠ ⊤) :
    ∃ m : ℕ, nextSRM t Z = m ∧ t < m ∧ IsSimultaneousRunningMin Z m := by
  have hne : {n : ℕ∞ | ∃ m : ℕ, n = m ∧ t < m ∧ IsSimultaneousRunningMin Z m}.Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    exact h (by unfold nextSRM; rw [hE, sInf_empty])
  obtain ⟨m, hm, htm, hZ⟩ := csInf_mem hne
  exact ⟨m, hm, htm, hZ⟩

theorem nextSRM_le {t : ℕ∞} {Z : ℕ → Step} {m : ℕ} (htm : t < m) (hZ : IsSimultaneousRunningMin Z m) :
    nextSRM t Z ≤ m := sInf_le ⟨m, rfl, htm, hZ⟩

theorem nextSRM_ne_top_of {t : ℕ∞} {Z : ℕ → Step} {m : ℕ} (htm : t < m)
    (hZ : IsSimultaneousRunningMin Z m) : nextSRM t Z ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top m) (nextSRM_le htm hZ)

theorem srm_add_iff' {Z : ℕ → Step} {a : ℕ} (ha : a = 0 ∨ IsSimultaneousRunningMin Z a) {k : ℕ}
    (hk : 1 ≤ k) : IsSimultaneousRunningMin Z (a + k) ↔ IsSimultaneousRunningMin (shiftN a Z) k := by
  rcases ha with rfl | ha
  · have : shiftN 0 Z = Z := by funext i; simp [shiftN]
    rw [this]; simp
  · exact srm_add_iff ha hk

/-- Shift invariance of `nextSRM` at a time `a` which is `0` or a simultaneous running minimum time. -/
theorem nextSRM_shift {Z : ℕ → Step} {a : ℕ} (ha : a = 0 ∨ IsSimultaneousRunningMin Z a)
    (u : ℕ∞) : nextSRM (a + u) Z = a + nextSRM u (shiftN a Z) := by
  induction u using ENat.recTopCoe with
  | top => simp [nextSRM_top]
  | coe b =>
    by_cases hb : nextSRM (b : ℕ∞) (shiftN a Z) = ⊤
    · rw [hb, add_top]
      by_contra hne
      obtain ⟨m, -, hlt, hm⟩ := nextSRM_spec hne
      have hlt' : a + b < m := by exact_mod_cast hlt
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ m by omega)
      have hj : 1 ≤ j := by omega
      exact nextSRM_ne_top_of (t := (b : ℕ∞)) (m := j) (by exact_mod_cast (by omega : b < j))
        ((srm_add_iff' ha hj).1 hm) hb
    · obtain ⟨j, hj, hbj, hjZ⟩ := nextSRM_spec hb
      have hmin : ∀ j' : ℕ, b < j' → IsSimultaneousRunningMin (shiftN a Z) j' → j ≤ j' := by
        intro j' hj' hZ'
        have := nextSRM_le (t := (b : ℕ∞)) (m := j') (by exact_mod_cast hj') hZ'
        rw [hj] at this; exact_mod_cast this
      have hbj' : b < j := by exact_mod_cast hbj
      have hj1 : 1 ≤ j := by omega
      rw [hj]
      apply le_antisymm
      · refine nextSRM_le (m := a + j) (by exact_mod_cast (by omega : a + b < a + j)) ?_
        exact (srm_add_iff' ha hj1).2 hjZ
      · refine le_sInf ?_
        rintro n ⟨m, rfl, hlt, hm⟩
        have hlt' : a + b < m := by exact_mod_cast hlt
        obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ m by omega)
        have := hmin j' (by omega) ((srm_add_iff' ha (by omega)).1 hm)
        have h2 : a + j ≤ a + j' := by omega
        calc ((a : ℕ∞) + (j : ℕ∞)) = ((a + j : ℕ) : ℕ∞) := by push_cast; rfl
          _ ≤ ((a + j' : ℕ) : ℕ∞) := by exact_mod_cast h2

theorem nextSRM_eq {t : ℕ∞} {Z : ℕ → Step} {m : ℕ} (hZ : IsSimultaneousRunningMin Z m)
    (htm : t < m) (hmin : ∀ j : ℕ, t < j → IsSimultaneousRunningMin Z j → m ≤ j) :
    nextSRM t Z = m := by
  apply le_antisymm (nextSRM_le htm hZ)
  refine le_sInf ?_
  rintro x ⟨j, rfl, htj, hj⟩
  exact_mod_cast hmin j htj hj

/-- Agreement with Definition 3.3: when `S` is infinite, `T_{k+1}` is the `(k+1)`-st smallest
element of `S` (`Nat.nth` is zero-indexed). -/
theorem srmTime_succ_eq_nth {Z : ℕ → Step} (hS : (simultaneousRunningMinTimes Z).Infinite)
    (k : ℕ) : srmTime (k + 1) Z = (Nat.nth (· ∈ simultaneousRunningMinTimes Z) k : ℕ) := by
  classical
  set p : ℕ → Prop := (· ∈ simultaneousRunningMinTimes Z) with hp
  have hinf : (Set.ofPred p).Infinite := hS
  have hsm := Nat.nth_strictMono hinf
  have hmem : ∀ n, IsSimultaneousRunningMin Z (Nat.nth p n) := fun n =>
    Nat.nth_mem_of_infinite hinf n
  have hidx : ∀ j, IsSimultaneousRunningMin Z j → ∃ i, Nat.nth p i = j := fun j hj =>
    ⟨Nat.count p j, Nat.nth_count (p := p) hj⟩
  induction k with
  | zero =>
    rw [srmTime_succ_eq, srmTime_zero]
    refine nextSRM_eq (hmem 0) (by exact_mod_cast (hmem 0).1) fun j _ hj => ?_
    obtain ⟨i, rfl⟩ := hidx j hj
    exact hsm.monotone (Nat.zero_le i)
  | succ k ih =>
    rw [srmTime_succ_eq, ih]
    refine nextSRM_eq (hmem (k + 1)) (by exact_mod_cast hsm (Nat.lt_succ_self k)) fun j hj hjZ => ?_
    obtain ⟨i, rfl⟩ := hidx j hjZ
    have : k < i := hsm.lt_iff_lt.1 (by exact_mod_cast hj)
    exact hsm.monotone this

theorem srmTime_mem {k : ℕ} {Z : ℕ → Step} {m : ℕ} (h : srmTime k Z = m) :
    m = 0 ∨ IsSimultaneousRunningMin Z m := by
  cases k with
  | zero => left; rw [srmTime_zero] at h; exact_mod_cast h.symm
  | succ k =>
    right
    rw [srmTime_succ_eq] at h
    have hne : nextSRM (srmTime k Z) Z ≠ ⊤ := by rw [h]; exact ENat.natCast_ne_top m
    obtain ⟨m', hm', -, hZ⟩ := nextSRM_spec hne
    rw [hm'] at h
    have : m' = m := by exact_mod_cast h
    rwa [← this]

theorem srmTime_top {k : ℕ} {Z : ℕ → Step} (h : srmTime k Z = ⊤) (j : ℕ) :
    srmTime (k + j) Z = ⊤ := by
  induction j with
  | zero => exact h
  | succ j ih => rw [← add_assoc, srmTime_succ_eq, ih, nextSRM_top]

/-- Shift invariance (`lem:3.4#shift-invariance`): `T_{k+j} = T_k + T_j ∘ θ_{T_k}`. -/
theorem srmTime_add (k j : ℕ) (Z : ℕ → Step) :
    srmTime (k + j) Z = srmTime k Z + srmTime j (shiftN (srmTime k Z).toNat Z) := by
  by_cases hk : srmTime k Z = ⊤
  · rw [srmTime_top hk, hk]; simp
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hk
  have hmem := srmTime_mem (k := k) (Z := Z) (m := a) ha.symm
  rw [← ha, ENat.toNat_natCast]
  induction j with
  | zero => simp [srmTime_zero, ← ha]
  | succ j ih =>
    rw [← add_assoc, srmTime_succ_eq, ih, nextSRM_shift hmem, srmTime_succ_eq]

/-- The first time `T_1` is the first simultaneous running minimum time. -/
theorem srmTime_one_eq_iff (Z : ℕ → Step) (n : ℕ) :
    srmTime 1 Z = n ↔ Z ∈ firstSRM n := by
  rw [srmTime_succ_eq, srmTime_zero]
  constructor
  · intro h
    have hne : nextSRM 0 Z ≠ ⊤ := by rw [h]; exact ENat.natCast_ne_top n
    obtain ⟨m, hm, -, hZ⟩ := nextSRM_spec hne
    rw [hm] at h
    have : m = n := by exact_mod_cast h
    subst this
    refine ⟨hZ, fun j hj1 hjn hj => ?_⟩
    have := nextSRM_le (t := 0) (m := j) (by exact_mod_cast hj1) hj
    rw [hm] at this
    have : m ≤ j := by exact_mod_cast this
    omega
  · rintro ⟨hZ, hmin⟩
    apply le_antisymm
    · exact nextSRM_le (by exact_mod_cast hZ.1) hZ
    · refine le_sInf ?_
      rintro x ⟨m, rfl, hlt, hm⟩
      have hm1 : 1 ≤ m := hm.1
      by_contra hlt'
      have : m < n := by exact_mod_cast not_le.1 hlt'
      exact hmin m hm1 this hm

theorem isCoordStoppingTime_srmTime_one :
    IsCoordStoppingTime (srmTime 1 : (ℕ → Step) → ℕ∞) := by
  intro n
  have : {Z : ℕ → Step | srmTime 1 Z = n} = firstSRM n := by
    ext Z; exact srmTime_one_eq_iff Z n
  rw [this]; exact depsBelow_firstSRM n

/-- `T_k` is the `k`-th iterate of `T_1` under the shifted recursion `τ_{k+1} = τ_k + τ ∘ θ_{τ_k}`. -/
theorem srmTime_eq_iterTime (k : ℕ) : (srmTime k : (ℕ → Step) → ℕ∞) = iterTime (srmTime 1) k := by
  funext Z
  induction k with
  | zero => rfl
  | succ k ih => rw [iterTime_succ, ← ih]; exact srmTime_add k 1 Z

/-- **`lem:3.4#stopping-time`**: each `T_k` is a stopping time of the natural filtration. -/
theorem isCoordStoppingTime_srmTime (k : ℕ) :
    IsCoordStoppingTime (srmTime k : (ℕ → Step) → ℕ∞) := by
  rw [srmTime_eq_iterTime]
  exact isCoordStoppingTime_srmTime_one.iterTime k

theorem ae_srmTime_one_ne_top : ∀ᵐ Z ∂walkLaw, srmTime 1 Z ≠ ⊤ := by
  filter_upwards [prop_3_5] with Z hZ
  obtain ⟨m, hm⟩ := hZ.nonempty
  have hm' : IsSimultaneousRunningMin Z m := hm
  rw [srmTime_succ_eq, srmTime_zero]
  exact nextSRM_ne_top_of (by exact_mod_cast hm'.1) hm'

/-- All `T_k` are almost surely finite (Proposition 3.5). -/
theorem ae_srmTime_ne_top (k : ℕ) : ∀ᵐ Z ∂walkLaw, srmTime k Z ≠ ⊤ := by
  have := ae_iterTime_ne_top uniformStep isCoordStoppingTime_srmTime_one ae_srmTime_one_ne_top k
  rw [← srmTime_eq_iterTime] at this
  exact this

/-- The `j`-th excursion `Z(· + T_j) - Z(T_j)` restricted to `[0, T_{j+1} - T_j]`, recorded as the
list of its increments `(Z (T_j + i))_{i < T_{j+1} - T_j}` (equation (3.3), index shifted by one). -/
def exc (j : ℕ) : (ℕ → Step) → List Step := block (srmTime 1) j

theorem exc_eq_block_srmTime (j : ℕ) (Z : ℕ → Step) :
    exc j Z = (List.range (srmTime (j + 1) Z - srmTime j Z).toNat).map
      fun i => Z ((srmTime j Z).toNat + i) := by
  unfold exc block
  rw [← srmTime_eq_iterTime, ← srmTime_eq_iterTime]

/-- **`lem:3.4#strong-markov-excursions` (independence)**: the excursions are independent. -/
theorem iIndepFun_exc : iIndepFun exc walkLaw :=
  iIndepFun_block uniformStep isCoordStoppingTime_srmTime_one ae_srmTime_one_ne_top

/-- **`lem:3.4#strong-markov-excursions` (identical law)**: every excursion has the law of the first. -/
theorem identDistrib_exc (k : ℕ) : IdentDistrib (exc k) (exc 0) walkLaw walkLaw :=
  identDistrib_block uniformStep isCoordStoppingTime_srmTime_one ae_srmTime_one_ne_top k

/-- Increments of any functionals of the excursions are independent. -/
theorem iIndepFun_comp_exc {β : ℕ → Type*} [∀ j, MeasurableSpace (β j)]
    (f : ∀ j, List Step → β j) : iIndepFun (fun j => f j ∘ exc j) walkLaw :=
  iIndepFun_exc.comp f fun _ => measurable_from_top

/-- Functionals of the excursions are identically distributed. -/
theorem identDistrib_comp_exc {β : Type*} [MeasurableSpace β] (f : List Step → β) (k : ℕ) :
    IdentDistrib (f ∘ exc k) (f ∘ exc 0) walkLaw walkLaw :=
  (identDistrib_exc k).comp measurable_from_top

/-- `T_{k+1} - T_k = |exc k|` almost surely. -/
theorem ae_length_exc (k : ℕ) :
    ∀ᵐ Z ∂walkLaw, ((exc k Z).length : ℕ∞) = srmTime (k + 1) Z - srmTime k Z := by
  filter_upwards [ae_srmTime_ne_top (k + 1)] with Z hZ
  have h := block_length_of_ne_top (τ := srmTime 1) (k := k) (ω := Z) (by
    rw [← srmTime_eq_iterTime]; exact hZ)
  rw [← srmTime_eq_iterTime, ← srmTime_eq_iterTime] at h
  exact h

/-- Reconstruction of `Z` from its excursions: almost surely the concatenation of the first `k`
excursions is the prefix of `Z` of length `T_k`. -/
theorem ae_flatten_exc :
    ∀ᵐ Z ∂walkLaw, ∀ k : ℕ,
      ((List.range k).map fun j => exc j Z).flatten = prefixList Z (srmTime k Z).toNat := by
  have : ∀ᵐ Z ∂walkLaw, ∀ k, srmTime k Z ≠ ⊤ := ae_all_iff.2 ae_srmTime_ne_top
  filter_upwards [this] with Z hZ k
  have := flatten_block (τ := srmTime 1) (ω := Z) (fun k => by
    rw [← srmTime_eq_iterTime]; exact hZ k) k
  rw [← srmTime_eq_iterTime] at this
  exact this

theorem measurable_exc (j : ℕ) : Measurable (exc j) := fun _ _ =>
  measurableSet_block_preimage isCoordStoppingTime_srmTime_one j _

/-- **`lem:3.4#strong-markov-excursions` (increments)**: `T_{k+1} - T_k` has the law of `T_1`. -/
theorem identDistrib_srmTime_diff (k : ℕ) :
    IdentDistrib (fun Z => srmTime (k + 1) Z - srmTime k Z) (srmTime 1) walkLaw walkLaw := by
  set L : List Step → ℕ∞ := fun l => (l.length : ℕ∞) with hL
  have hLm : ∀ j, AEMeasurable (L ∘ exc j) walkLaw := fun j =>
    ((measurable_from_top (f := L)).comp (measurable_exc j)).aemeasurable
  have e : ∀ j, (fun Z => srmTime (j + 1) Z - srmTime j Z) =ᵐ[walkLaw] (L ∘ exc j) :=
    fun j => (ae_length_exc j).mono fun Z h => h.symm
  have e0 : (fun Z => srmTime (0 + 1) Z - srmTime 0 Z) = srmTime 1 := by
    funext Z; simp [srmTime_zero]
  have h1 : IdentDistrib (fun Z => srmTime (k + 1) Z - srmTime k Z) (L ∘ exc k) walkLaw walkLaw :=
    IdentDistrib.of_ae_eq ((hLm k).congr (e k).symm) (e k)
  have h3 : IdentDistrib (L ∘ exc 0) (fun Z => srmTime (0 + 1) Z - srmTime 0 Z) walkLaw walkLaw :=
    IdentDistrib.of_ae_eq (hLm 0) (e 0).symm
  rw [e0] at h3
  exact (h1.trans (identDistrib_comp_exc L k)).trans h3

/-- **`lem:3.4`** (Lemma 3.4, with conditioning on `{T_k < ∞}` vacuous since all `T_k` are a.s.
finite): the `T_k` are stopping times, `T_{k+1} - T_k` has the law of `T_1`, and the excursions
are i.i.d., with `T_{k+1} - T_k` their lengths. -/
theorem lemma_3_4 :
    (∀ k : ℕ, IsCoordStoppingTime (srmTime k : (ℕ → Step) → ℕ∞)) ∧
    (∀ k : ℕ, IdentDistrib (fun Z => srmTime (k + 1) Z - srmTime k Z) (srmTime 1)
      walkLaw walkLaw) ∧
    iIndepFun exc walkLaw ∧
    (∀ k : ℕ, IdentDistrib (exc k) (exc 0) walkLaw walkLaw) ∧
    (∀ k : ℕ, ∀ᵐ Z ∂walkLaw, ((exc k Z).length : ℕ∞) = srmTime (k + 1) Z - srmTime k Z) :=
  ⟨isCoordStoppingTime_srmTime, identDistrib_srmTime_diff, iIndepFun_exc, identDistrib_exc,
    ae_length_exc⟩

end DirectedUST.Internal

end
