module

public import DirectedUST.Internal.Lemma210.Measure
public import DirectedUST.Internal.Section6.Cut

/-!
# Class counting for unmarked-isomorphism classes (packet S6-A, eq. (6.2)-(6.7))

For `k` steps let `ClassInvariant A` say that a set `A` of walks of length `k` is a union of
unmarked-isomorphism classes of Mullin maps, and `CutSet k` the walks whose Mullin map has its
marks at the cut position (`vIdx = arcLen`, `eIdx = 0`).  Each class has exactly one walk in
`CutSet k` (`Lemma210/Marks.exists_unique_walk_with_marks`) and at most `(k+1)²` walks
(`class_ncard`, `arcLen, halfCount ≤ k`), whence `|A| ≤ (k+1)² |A ∩ CutSet k|`.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin

/-- The walks of length `k` whose Mullin map has the marks at the cut position `v̄ = x²`, `ē = ∅`. -/
def CutSet (k : ℕ) : Set (Fin k → Step) :=
  {w | (mullinMap (List.ofFn w)).vIdx = (mullinMap (List.ofFn w)).arcLen ∧
    (mullinMap (List.ofFn w)).eIdx = 0}

/-- A set of walks of length `k` is a union of unmarked-isomorphism classes of Mullin maps. -/
def ClassInvariant {k : ℕ} (A : Set (Fin k → Step)) : Prop :=
  ∀ w w' : Fin k → Step, (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w')) →
    (w ∈ A ↔ w' ∈ A)

theorem arcLen_halfCount_of_iso {xs ys : List Step}
    (h : (mullinMap xs).UnmarkedIso (mullinMap ys)) :
    (mullinMap xs).arcLen = (mullinMap ys).arcLen ∧ (mullinMap xs).halfCount = (mullinMap ys).halfCount :=
  mmap_arcLen_halfCount_unmarkedIso (DirectedUST.prop_2_7.1 xs).1 (DirectedUST.prop_2_7.1 ys).1 h

private theorem mem_class_bound {k : ℕ} (w₀ : Fin k → Step) :
    ((mullinMap (List.ofFn w₀)).arcLen + 1) * ((mullinMap (List.ofFn w₀)).halfCount + 1) ≤
      (k + 1) ^ 2 := by
  have h1 := arcLen_le (List.ofFn w₀)
  have h2 := halfCount_le (List.ofFn w₀)
  simp only [List.length_ofFn] at h1 h2
  rw [sq]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- The class of a walk has at most `(k+1)²` elements. -/
theorem class_ncard_le {k : ℕ} (w₀ : Fin k → Step) :
    {w : Fin k → Step |
      (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀))}.ncard ≤ (k + 1) ^ 2 := by
  rw [class_ncard]; exact mem_class_bound w₀

/-- The normal form of a walk: the unique walk of its class with the marks at the cut position. -/
noncomputable def cutNormal {k : ℕ} (w : Fin k → Step) : Fin k → Step :=
  Classical.choose (exists_unique_walk_with_marks k w (mullinMap (List.ofFn w)).arcLen 0 le_rfl
    (Nat.zero_le _)).exists

theorem cutNormal_spec {k : ℕ} (w : Fin k → Step) :
    (mullinMap (List.ofFn (cutNormal w))).UnmarkedIso (mullinMap (List.ofFn w)) ∧
      (mullinMap (List.ofFn (cutNormal w))).vIdx = (mullinMap (List.ofFn w)).arcLen ∧
      (mullinMap (List.ofFn (cutNormal w))).eIdx = 0 :=
  Classical.choose_spec (exists_unique_walk_with_marks k w (mullinMap (List.ofFn w)).arcLen 0
    le_rfl (Nat.zero_le _)).exists

theorem cutNormal_mem_cutSet {k : ℕ} (w : Fin k → Step) : cutNormal w ∈ CutSet k := by
  obtain ⟨h1, h2, h3⟩ := cutNormal_spec w
  exact ⟨h2.trans (arcLen_halfCount_of_iso h1).1.symm, h3⟩

theorem cutNormal_mem_iff {k : ℕ} {A : Set (Fin k → Step)} (hA : ClassInvariant A)
    (w : Fin k → Step) : cutNormal w ∈ A ↔ w ∈ A :=
  hA _ _ (cutNormal_spec w).1

/-- **Class counting.**  If `A` is a union of unmarked-isomorphism classes of walks of length `k`,
then `|A| ≤ (k+1)² |A ∩ B|`, where `B` is the set of walks with marks at the cut position. -/
theorem ncard_le_of_classInvariant {k : ℕ} {A : Set (Fin k → Step)} (hA : ClassInvariant A) :
    A.ncard ≤ (k + 1) ^ 2 * (A ∩ CutSet k).ncard := by
  classical
  have hAf : A.Finite := A.toFinite
  set s : Finset (Fin k → Step) := hAf.toFinset with hs
  have himg : s.image cutNormal ⊆ (A ∩ CutSet k).toFinite.toFinset := by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
    simp only [hs, Set.Finite.mem_toFinset] at hw
    simp only [Set.Finite.mem_toFinset]
    exact ⟨(cutNormal_mem_iff hA w).2 hw, cutNormal_mem_cutSet w⟩
  have hfib : ∀ a ∈ s.image cutNormal, (s.filter fun w => cutNormal w = a).card ≤ (k + 1) ^ 2 := by
    intro a ha
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.1 ha
    have hsub : ((s.filter fun w => cutNormal w = cutNormal w₁) : Set (Fin k → Step)) ⊆
        {w : Fin k → Step |
          (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn (cutNormal w₁)))} := by
      intro w hw
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hw
      simp only [Set.mem_ofPred_eq]
      have := (cutNormal_spec w).1
      rw [hw.2] at this
      exact mmap_unmarkedIso_symm (DirectedUST.prop_2_7.1 _).1 this
    calc (s.filter fun w => cutNormal w = cutNormal w₁).card
        = ((s.filter fun w => cutNormal w = cutNormal w₁ : Finset _) : Set (Fin k → Step)).ncard :=
          (Set.ncard_coe_finset _).symm
      _ ≤ _ := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (class_ncard_le _)
  have key := Finset.card_le_mul_card_image s ((k + 1) ^ 2) hfib
  have h1 : A.ncard = s.card := by rw [hs, Set.ncard_eq_toFinset_card A hAf]
  have h2 : (A ∩ CutSet k).ncard = (A ∩ CutSet k).toFinite.toFinset.card :=
    Set.ncard_eq_toFinset_card _ _
  rw [h1, h2]
  exact key.trans (Nat.mul_le_mul_left _ (Finset.card_le_card himg))

end DirectedUST.Internal
