module

public import DirectedUST.Internal.Section4.TailPerm
public import DirectedDistances.Probability.IIDHewittSavage

/-!
# `Fsig_trivial`: the tail σ-algebra `⋂ F_m` is trivial (Lemma 4.7 (ii), packet S4E, part 6)

Hewitt–Savage for the i.i.d. excursions `exc j` (DLQG1 `iid_sequence_hs_zero_one`).  For
`E ∈ ⨅ m, Fsig m` put
`A* := {x : ℕ → List Step | ∀ σ finite permutation, exFlat (x ∘ σ) ∈ E}`.  It is measurable (a
countable intersection) and exactly invariant under finite permutations.  Almost surely
`exFlat (exc · ω) = ω` (`ae_flatten_exc`), and `ω ∈ E ↔ (exc · ω) ∈ A*`: `⇐` is `σ = id`; `⇒` is
`stageData_perm`, which says that the stage data at `k_{m+1}`, for `m` large, does not see a
permutation of the first `K` excursions, so membership in `E ∈ Fsig m` is unchanged.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

/-- finitely supported permutations of `ℕ` -/
abbrev FinPerm : Type := {σ : Equiv.Perm ℕ // {i | σ i ≠ i}.Finite}

theorem FinPerm.exists_fixed (σ : FinPerm) : ∃ K, ∀ i, K ≤ i → σ.1 i = i := by
  obtain ⟨K, hK⟩ := σ.2.bddAbove
  refine ⟨K + 1, fun i hi => ?_⟩
  by_contra h
  have := hK (show i ∈ {i | σ.1 i ≠ i} from h)
  omega

/-- the code of a finite permutation: its values below the first fixed-point bound -/
def finPermCode (σ : FinPerm) : List ℕ := by
  classical
  exact (List.range (Nat.find (FinPerm.exists_fixed σ))).map σ.1

theorem finPermCode_injective : Function.Injective finPermCode := by
  classical
  intro σ τ h
  unfold finPermCode at h
  have hl := congrArg List.length h
  simp only [List.length_map, List.length_range] at hl
  apply Subtype.ext
  apply Equiv.ext
  intro i
  by_cases hi : i < Nat.find (FinPerm.exists_fixed σ)
  · have hi' : i < Nat.find (FinPerm.exists_fixed τ) := hl ▸ hi
    have := congrArg (fun l => l[i]?) h
    simpa [List.getElem?_range hi, List.getElem?_range hi'] using this
  · have hi' : ¬ i < Nat.find (FinPerm.exists_fixed τ) := hl ▸ hi
    rw [Nat.find_spec (FinPerm.exists_fixed σ) i (not_lt.1 hi),
      Nat.find_spec (FinPerm.exists_fixed τ) i (not_lt.1 hi')]

instance : Countable FinPerm := finPermCode_injective.countable

def FinPerm.mul (σ τ : FinPerm) : FinPerm :=
  ⟨σ.1 * τ.1, (σ.2.union τ.2).subset fun i hi => by
    have hi' : (σ.1 * τ.1) i ≠ i := hi
    by_cases h : τ.1 i = i
    · left; intro h'; apply hi'; simp [Equiv.Perm.mul_apply, h, h']
    · right; exact h⟩

def FinPerm.inv (σ : FinPerm) : FinPerm :=
  ⟨σ.1⁻¹, σ.2.subset fun i hi h => hi (by
    have : σ.1 i = i := h
    exact (σ.1.symm_apply_eq).2 this.symm)⟩

/-! ### The set `A*` -/

/-- `A* = {x | ∀ finite σ, exFlat (x ∘ σ) ∈ E}` -/
def Astar (E : Set (ℕ → Step)) : Set (ℕ → List Step) :=
  {x | ∀ σ : FinPerm, exFlat (fun j => x (σ.1 j)) ∈ E}

theorem measurable_flatTo (k : ℕ) : Measurable fun x : ℕ → List Step => flatTo x k := by
  induction k with
  | zero => simp only [flatTo_zero]; exact measurable_const
  | succ k ih =>
    have : (fun x : ℕ → List Step => flatTo x (k + 1)) = fun x => flatTo x k ++ x k :=
      funext fun x => flatTo_succ x k
    rw [this]
    exact (Measurable.of_discrete (f := fun p : List Step × List Step => p.1 ++ p.2)).comp
      (ih.prodMk (measurable_pi_apply k))

theorem measurable_exFlat : Measurable (exFlat : (ℕ → List Step) → ℕ → Step) := by
  refine measurable_pi_iff.2 fun n => ?_
  exact (Measurable.of_discrete (f := fun l : List Step => l.getD n Step.n1)).comp
    (measurable_flatTo (n + 1))

theorem measurable_comp_perm (σ : Equiv.Perm ℕ) :
    Measurable fun x : ℕ → List Step => fun j => x (σ j) :=
  measurable_pi_iff.2 fun j => measurable_pi_apply (σ j)

theorem measurableSet_Astar {E : Set (ℕ → Step)} (hE : MeasurableSet E) :
    MeasurableSet (Astar E) := by
  have : Astar E = ⋂ σ : FinPerm, (fun x : ℕ → List Step => exFlat (fun j => x (σ.1 j))) ⁻¹' E := by
    ext x; simp [Astar]
  rw [this]
  exact MeasurableSet.iInter fun σ =>
    (measurable_exFlat.comp (measurable_comp_perm σ.1)) hE

theorem astar_perm (E : Set (ℕ → Step)) (σ : FinPerm) :
    (fun x i => x (σ.1 i)) ⁻¹' Astar E = Astar E := by
  ext x
  simp only [Set.mem_preimage, Astar, Set.mem_ofPred_eq]
  constructor
  · intro h ρ
    have := h (σ.inv.mul ρ)
    have e : (fun j => x (σ.1 ((σ.inv.mul ρ).1 j))) = fun j => x (ρ.1 j) := by
      funext j
      simp [FinPerm.mul, FinPerm.inv, Equiv.Perm.mul_apply]
    rwa [e] at this
  · intro h τ
    have := h (σ.mul τ)
    simpa [FinPerm.mul, Equiv.Perm.mul_apply] using this

/-! ### Almost sure reconstruction -/

theorem ae_exFlat_exc : ∀ᵐ ω ∂walkLaw, exFlat (fun j => exc j ω) = ω := by
  have hfin : ∀ᵐ ω ∂walkLaw, ∀ j, srmTime j ω ≠ ⊤ := ae_all_iff.2 ae_srmTime_ne_top
  filter_upwards [hfin, ae_flatten_exc] with ω hZ hf
  funext n
  have h1 := hf (n + 1)
  have h2 := srmTime_ge' (Z := ω) (n + 1) (hZ (n + 1))
  have hlt : n < (srmTime (n + 1) ω).toNat := by
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (hZ (n + 1))
    rw [← ha, ENat.toNat_natCast]
    rw [← ha] at h2
    exact_mod_cast Nat.lt_of_succ_le (by exact_mod_cast h2)
  unfold exFlat flatTo
  rw [h1]
  simp only [prefixList]
  rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
  simp

theorem ae_good : ∀ᵐ ω ∂walkLaw,
    (∀ j, srmTime j ω ≠ ⊤) ∧ (∀ M, tauE ω M ≠ ⊤) ∧ exFlat (fun j => exc j ω) = ω := by
  filter_upwards [ae_all_iff.2 ae_srmTime_ne_top, ae_hit, ae_exFlat_exc] with ω h1 h2 h3
  exact ⟨h1, fun M => tauE_ne_top_of_hit (h2 M).1, h3⟩

/-- membership in a set of the tail σ-algebra is determined by the stage data -/
theorem mem_iff_of_stageData_eq {s : Set (ℕ → Step)} (hs : ∀ m, MeasurableSet[Fsig m] s) {m : ℕ}
    {a b : ℕ → Step}
    (h : (shiftN (stageTime (m + 1) a) a, walkAt a (stageTime (m + 1) a), stageDist (m + 1) a) =
      (shiftN (stageTime (m + 1) b) b, walkAt b (stageTime (m + 1) b), stageDist (m + 1) b)) :
    a ∈ s ↔ b ∈ s := by
  obtain ⟨B, -, hB⟩ := hs m
  rw [← hB]
  simp only [Set.mem_preimage, h]

/-- **`Fsig_trivial`** (Lemma 4.7 (ii)): the tail σ-algebra `⋂ F_m` is trivial. -/
theorem Fsig_trivial (s : Set (ℕ → Step)) (hs : MeasurableSet[⨅ m, Fsig m] s) :
    walkLaw s = 0 ∨ walkLaw s = 1 := by
  have hsF : ∀ m, MeasurableSet[Fsig m] s := fun m => (iInf_le Fsig m) s hs
  have hsm : MeasurableSet s := Fsig_le 0 s (hsF 0)
  have hA : MeasurableSet (Astar s) := measurableSet_Astar hsm
  have hiff : ∀ᵐ ω ∂walkLaw, ω ∈ s ↔ ω ∈ (fun ω i => exc i ω) ⁻¹' Astar s := by
    filter_upwards [ae_good] with ω ⟨hZ, hτ, hflat⟩
    have hx : ∀ j, IsExc ((fun j => exc j ω) j) := isExc_exc hZ
    simp only [Set.mem_preimage]
    constructor
    · intro hω σ
      obtain ⟨K, hK⟩ := FinPerm.exists_fixed σ
      have hτ' : ∀ M, tauE (exFlat fun j => exc j ω) M ≠ ⊤ := by
        rw [hflat]; exact hτ
      have := stageData_perm hx σ.1 hK hτ' (m := lenSum (fun j => exc j ω) K)
        (Nat.lt_succ_self _)
      rw [hflat] at this
      show exFlat (fun j => exc (σ.1 j) ω) ∈ s
      exact (mem_iff_of_stageData_eq hsF this).1 hω
    · intro h
      have := h ⟨1, by simp⟩
      simpa [hflat] using this
  have hae : s =ᵐ[walkLaw] (fun ω i => exc i ω) ⁻¹' Astar s :=
    Filter.eventuallyEqSet_iff.2 hiff
  rw [measure_congr hae]
  exact DirectedDistances.Probability.iid_sequence_hs_zero_one walkLaw (walkLaw.map (exc 0)) exc
    measurable_exc iIndepFun_exc (fun n => (identDistrib_exc n).map_eq) hA
    (fun σ hσ => astar_perm s ⟨σ, hσ⟩)

end DirectedUST.Internal
