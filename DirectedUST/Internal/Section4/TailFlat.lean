module

public import DirectedUST.Internal.Section4.TailAnti
public import Mathlib.Data.List.GetD

/-!
# Concatenation of excursions (packet S4E, part 4)

`exFlat x` is the infinite concatenation of a sequence `x` of excursions (`IsExc`: the first
excursion `exc 0 ζ` of some walk `ζ` with `T_1(ζ) < ⊤`).  For such `x`, the walk `exFlat x` has
`T_j = lenSum x j` (the sum of the first `j` lengths), `exc j (exFlat x) = x j`, position
`W(T_j) = Σ_{i<j} lpos (x i)` and `SDP(u_0,u_{T_j}) = Σ_{i<j} fdist (x i)`; the tail
`Z|[T_j,∞)` is `exFlat (x (j + ·))`.  These are the ingredients of the permutation argument of
Lemma 4.7 (`Tail.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

/-- the concatenation of the first `k` lists -/
def flatTo (x : ℕ → List Step) (k : ℕ) : List Step := ((List.range k).map x).flatten

/-- the sum of the lengths of the first `k` lists -/
def lenSum (x : ℕ → List Step) (k : ℕ) : ℕ := ((List.range k).map fun i => (x i).length).sum

/-- the infinite concatenation of a sequence of (nonempty) lists -/
def exFlat (x : ℕ → List Step) : ℕ → Step := fun n => (flatTo x (n + 1)).getD n Step.n1

variable {x : ℕ → List Step}

theorem flatTo_zero (x : ℕ → List Step) : flatTo x 0 = [] := by simp [flatTo]

theorem flatTo_succ (x : ℕ → List Step) (k : ℕ) : flatTo x (k + 1) = flatTo x k ++ x k := by
  simp [flatTo, List.range_succ]

theorem lenSum_zero (x : ℕ → List Step) : lenSum x 0 = 0 := by simp [lenSum]

theorem lenSum_succ (x : ℕ → List Step) (k : ℕ) : lenSum x (k + 1) = lenSum x k + (x k).length := by
  simp [lenSum, List.range_succ]

theorem length_flatTo (x : ℕ → List Step) (k : ℕ) : (flatTo x k).length = lenSum x k := by
  induction k with
  | zero => simp [flatTo_zero, lenSum_zero]
  | succ k ih => rw [flatTo_succ, List.length_append, ih, lenSum_succ]

theorem flatTo_add (x : ℕ → List Step) (j k : ℕ) :
    flatTo x (j + k) = flatTo x j ++ flatTo (fun i => x (j + i)) k := by
  induction k with
  | zero => simp [flatTo_zero]
  | succ k ih => rw [← add_assoc, flatTo_succ, ih, flatTo_succ, List.append_assoc]

theorem lenSum_add (x : ℕ → List Step) (j k : ℕ) :
    lenSum x (j + k) = lenSum x j + lenSum (fun i => x (j + i)) k := by
  rw [← length_flatTo, flatTo_add, List.length_append, length_flatTo, length_flatTo]

theorem le_lenSum (hx : ∀ j, x j ≠ []) (k : ℕ) : k ≤ lenSum x k := by
  induction k with
  | zero => simp [lenSum_zero]
  | succ k ih =>
    rw [lenSum_succ]
    have := List.length_pos_iff.2 (hx k)
    omega

theorem lenSum_mono (x : ℕ → List Step) {j k : ℕ} (h : j ≤ k) : lenSum x j ≤ lenSum x k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [lenSum_add]; omega

theorem flatTo_prefix (x : ℕ → List Step) {j k : ℕ} (h : j ≤ k) : flatTo x j <+: flatTo x k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, (flatTo_add x j d).symm⟩

theorem getD_prefix {α : Type*} {l1 l2 : List α} (h : l1 <+: l2) {n : ℕ} (hn : n < l1.length)
    (d : α) : l2.getD n d = l1.getD n d := by
  obtain ⟨t, rfl⟩ := h
  exact List.getD_append _ _ _ _ hn

theorem exFlat_eq_of_lt (hx : ∀ j, x j ≠ []) {k n : ℕ} (h : n < lenSum x k) :
    exFlat x n = (flatTo x k).getD n Step.n1 := by
  unfold exFlat
  rcases le_total k (n + 1) with hk | hk
  · exact getD_prefix (flatTo_prefix x hk) (by rw [length_flatTo]; exact h) _
  · have := le_lenSum hx (n + 1)
    exact (getD_prefix (flatTo_prefix x hk) (by rw [length_flatTo]; omega) _).symm

theorem prefixList_exFlat (hx : ∀ j, x j ≠ []) (k : ℕ) :
    prefixList (exFlat x) (lenSum x k) = flatTo x k := by
  apply List.ext_getElem
  · rw [prefixList_length, length_flatTo]
  · intro n h1 h2
    have hn : n < lenSum x k := by rwa [prefixList_length] at h1
    simp only [prefixList, List.getElem_map, List.getElem_range]
    rw [exFlat_eq_of_lt hx hn, List.getD_eq_getElem _ _ h2]

theorem shiftN_exFlat (hx : ∀ j, x j ≠ []) (j : ℕ) :
    shiftN (lenSum x j) (exFlat x) = exFlat (fun i => x (j + i)) := by
  funext n
  have hx' : ∀ i, (fun i => x (j + i)) i ≠ [] := fun i => hx (j + i)
  have hlt : lenSum x j + n < lenSum x (j + (n + 1)) := by
    rw [lenSum_add]; have := le_lenSum hx' (n + 1); omega
  show exFlat x (lenSum x j + n) = exFlat (fun i => x (j + i)) n
  rw [exFlat_eq_of_lt hx hlt, flatTo_add, List.getD_append_right _ _ _ _ (by rw [length_flatTo]; omega),
    length_flatTo, Nat.add_sub_cancel_left]
  rfl

theorem prefixList_exFlat_zero (hx : ∀ j, x j ≠ []) :
    prefixList (exFlat x) (x 0).length = x 0 := by
  have := prefixList_exFlat hx 1
  rwa [lenSum_succ, lenSum_zero, flatTo_succ, flatTo_zero, zero_add, List.nil_append] at this

/-! ### Excursions -/

/-- `e` is the first excursion `exc 0 ζ` of some walk `ζ` with `T_1(ζ) < ⊤`. -/
def IsExc (e : List Step) : Prop :=
  ∃ ζ : ℕ → Step, srmTime 1 ζ ≠ ⊤ ∧ e = prefixList ζ (srmTime 1 ζ).toNat

theorem IsExc.ne_nil {e : List Step} (h : IsExc e) : e ≠ [] := by
  obtain ⟨ζ, hne, rfl⟩ := h
  have h1 := srmTime_ge' 1 hne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
  intro hnil
  have h2 : (prefixList ζ (srmTime 1 ζ).toNat).length = 0 := by rw [hnil]; rfl
  rw [prefixList_length, ← hn, ENat.toNat_natCast] at h2
  subst h2
  rw [← hn] at h1
  simp at h1

theorem agree_of_prefixList_eq {Z Z' : ℕ → Step} {n : ℕ} (h : prefixList Z n = prefixList Z' n) :
    ∀ i < n, Z i = Z' i := by
  intro i hi
  have := congrArg (fun l => l[i]?) h
  simpa [prefixList, List.getElem?_range hi] using this

theorem IsExc.srmTime_one {e : List Step} (h : IsExc e) {ζ' : ℕ → Step}
    (hag : prefixList ζ' e.length = e) : srmTime 1 ζ' = (e.length : ℕ∞) := by
  obtain ⟨ζ, hne, rfl⟩ := h
  set n := (srmTime 1 ζ).toNat with hn
  have hn' : srmTime 1 ζ = n := (ENat.natCast_toNat hne).symm
  rw [prefixList_length] at hag ⊢
  have hagree := agree_of_prefixList_eq hag
  have := isCoordStoppingTime_srmTime_one n ζ' ζ (fun i hi => hagree i hi)
  have h2 : ζ ∈ {Z : ℕ → Step | srmTime 1 Z = n} := hn'
  exact this.2 h2

theorem isExc_exc {ω : ℕ → Step} (hZ : ∀ i, srmTime i ω ≠ ⊤) (j : ℕ) : IsExc (exc j ω) := by
  have h := srmTime_add j 1 ω
  have h1 : srmTime 1 (shiftN (srmTime j ω).toNat ω) ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at h
    exact hZ (j + 1) h
  exact ⟨_, h1, exc_eq_prefixList_shift hZ j⟩

theorem srmTime_one_exFlat (hx : ∀ j, IsExc (x j)) : srmTime 1 (exFlat x) = ((x 0).length : ℕ∞) :=
  (hx 0).srmTime_one (prefixList_exFlat_zero fun j => (hx j).ne_nil)

theorem srmTime_exFlat (hx : ∀ j, IsExc (x j)) (j : ℕ) :
    srmTime j (exFlat x) = (lenSum x j : ℕ∞) := by
  have hne : ∀ j, x j ≠ [] := fun j => (hx j).ne_nil
  induction j with
  | zero => simp [srmTime_zero, lenSum_zero]
  | succ j ih =>
    rw [srmTime_add j 1, ih, ENat.toNat_natCast, shiftN_exFlat hne j,
      srmTime_one_exFlat (x := fun i => x (j + i)) (fun i => hx (j + i)), lenSum_succ]
    simp

theorem srmTime_exFlat_ne_top (hx : ∀ j, IsExc (x j)) (j : ℕ) : srmTime j (exFlat x) ≠ ⊤ := by
  rw [srmTime_exFlat hx]; exact ENat.natCast_ne_top _

theorem exc_exFlat (hx : ∀ j, IsExc (x j)) (j : ℕ) : exc j (exFlat x) = x j := by
  have hne : ∀ j, x j ≠ [] := fun j => (hx j).ne_nil
  rw [exc_eq_prefixList_shift (srmTime_exFlat_ne_top hx) j, srmTime_exFlat hx, ENat.toNat_natCast,
    shiftN_exFlat hne j, srmTime_one_exFlat (x := fun i => x (j + i)) (fun i => hx (j + i))]
  simp only [ENat.toNat_natCast, add_zero]
  exact prefixList_exFlat_zero (x := fun i => x (j + i)) fun i => hne (j + i)

/-! ### Positions and distances -/

/-- the endpoint of the walk of a list -/
def lpos (e : List Step) : ℤ × ℤ := (walkPos e).getLastD (0, 0)

theorem walkAt_eq_lpos (Z : ℕ → Step) (n : ℕ) : walkAt Z n = lpos (prefixList Z n) := rfl

theorem walkAt_exFlat (hx : ∀ j, IsExc (x j)) (j : ℕ) :
    walkAt (exFlat x) (lenSum x j) =
      (((List.range j).map fun i => (lpos (x i)).1).sum,
        ((List.range j).map fun i => (lpos (x i)).2).sum) := by
  have hne : ∀ j, x j ≠ [] := fun j => (hx j).ne_nil
  induction j with
  | zero => simp [lenSum_zero, walkAt_zero_eq]
  | succ j ih =>
    rw [lenSum_succ, walkAt_add, ih, shiftN_exFlat hne j, walkAt_eq_lpos]
    have := prefixList_exFlat_zero (x := fun i => x (j + i)) fun i => hne (j + i)
    simp only [add_zero] at this
    rw [this]
    simp [List.range_succ, List.sum_append]

theorem fdist_exFlat (hx : ∀ j, IsExc (x j)) (j : ℕ) :
    fdist (prefixList (exFlat x) (lenSum x j)) = ((List.range j).map fun i => fdist (x i)).sum := by
  have h := fdist_srmTime_eq_sum (srmTime_exFlat_ne_top hx) j
  rw [srmTime_exFlat hx, ENat.toNat_natCast] at h
  rw [h]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [exc_exFlat hx]

/-- reindexing a sum over `[0,k)` by a permutation fixing the indices `≥ K ≤ k` -/
theorem sum_range_perm {G : Type*} [AddCommMonoid G] (f : ℕ → G) (σ : Equiv.Perm ℕ) {K : ℕ}
    (hσ : ∀ i, K ≤ i → σ i = i) {k : ℕ} (hk : K ≤ k) :
    ((List.range k).map fun i => f (σ i)).sum = ((List.range k).map f).sum := by
  have conv : ∀ (g : ℕ → G) (k : ℕ), ((List.range k).map g).sum = ∑ i ∈ Finset.range k, g i := by
    intro g k
    induction k with
    | zero => simp
    | succ k ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]
  rw [conv, conv]
  refine Finset.sum_equiv σ (fun i => ?_) (fun i _ => rfl)
  simp only [Finset.mem_range]
  constructor
  · intro hi
    by_contra hcon
    have h1 : σ (σ i) = σ i := hσ _ (by omega)
    have := σ.injective h1
    omega
  · intro hi
    by_contra hcon
    have := hσ i (by omega)
    omega

end DirectedUST.Internal
