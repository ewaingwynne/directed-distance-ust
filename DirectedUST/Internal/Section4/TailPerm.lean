module

public import DirectedUST.Internal.Section4.TailFlat

/-!
# Permutation invariance of the stage data (packet S4E, part 5)

`stageData_perm`: let `ω = exFlat x` be the concatenation of the excursions `x`, and let `y` be the
concatenation of the excursions permuted by a permutation `σ` fixing all indices `≥ K`.  Then
for every `m` with `T_K < m + 1`, the stage data `(Z|[T_{k_{m+1}},∞), Z(T_{k_{m+1}}),
SDP(u_0,u_{T_{k_{m+1}}}))` of `ω` and `y` coincide.  This is the source's observation that `k_m`,
`τ_m`, the shifted walk, the position and `stageDist` are invariant under permutations of the first
`k ≤ k_m` excursions (every excursion ends at a simultaneous running minimum, so the minimum of the
walk over `[0,T_k]` and the position at `T_k` are permutation invariant).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

variable {x : ℕ → List Step}

theorem stageData_perm (hx : ∀ j, IsExc (x j)) (σ : Equiv.Perm ℕ) {K : ℕ}
    (hσ : ∀ i, K ≤ i → σ i = i) (hτ : ∀ M, tauE (exFlat x) M ≠ ⊤) {m : ℕ}
    (hm : lenSum x K < m + 1) :
    (shiftN (stageTime (m + 1) (exFlat x)) (exFlat x), walkAt (exFlat x) (stageTime (m + 1) (exFlat x)),
        stageDist (m + 1) (exFlat x)) =
      (shiftN (stageTime (m + 1) (exFlat fun j => x (σ j))) (exFlat fun j => x (σ j)),
        walkAt (exFlat fun j => x (σ j)) (stageTime (m + 1) (exFlat fun j => x (σ j))),
        stageDist (m + 1) (exFlat fun j => x (σ j))) := by
  have hne : ∀ j, x j ≠ [] := fun j => (hx j).ne_nil
  have hx' : ∀ j, IsExc ((fun j => x (σ j)) j) := fun j => hx (σ j)
  have hne' : ∀ j, (fun j => x (σ j)) j ≠ [] := fun j => (hx (σ j)).ne_nil
  set x' : ℕ → List Step := fun j => x (σ j) with hx'def
  set ω := exFlat x with hω
  set y := exFlat x' with hy
  have hS : ∀ k, K ≤ k → lenSum x' k = lenSum x k := fun k hk =>
    sum_range_perm (fun i => (x i).length) σ hσ hk
  have hxtail : ∀ k, K ≤ k → ∀ i, x' (k + i) = x (k + i) := fun k hk i => by
    simp only [hx'def]; rw [hσ (k + i) (by omega)]
  have hshift : ∀ k, K ≤ k → shiftN (lenSum x' k) y = shiftN (lenSum x k) ω := by
    intro k hk
    rw [hy, hω, shiftN_exFlat hne' k, shiftN_exFlat hne k]
    exact congrArg exFlat (funext (hxtail k hk))
  have hpos : ∀ k, K ≤ k → walkAt y (lenSum x' k) = walkAt ω (lenSum x k) := by
    intro k hk
    rw [hy, hω, walkAt_exFlat hx' k, walkAt_exFlat hx k]
    have h1 := sum_range_perm (fun i => (lpos (x i)).1) σ hσ hk
    have h2 := sum_range_perm (fun i => (lpos (x i)).2) σ hσ hk
    exact Prod.ext h1 h2
  have hdist : ∀ k, K ≤ k → fdist (prefixList y (lenSum x' k)) = fdist (prefixList ω (lenSum x k)) := by
    intro k hk
    rw [hy, hω, fdist_exFlat hx' k, fdist_exFlat hx k]
    exact sum_range_perm (fun i => fdist (x i)) σ hσ hk
  -- hitting times
  set T := lenSum x K with hT
  have hTy : lenSum x' K = T := hS K le_rfl
  have hlow : ∀ (Z : ℕ → Step), ∀ j ≤ T, -(((m + 1 : ℕ)) : ℤ) < (walkAt Z j).1 := by
    intro Z j hj
    have := walkAt_fst_ge Z j
    push_cast
    omega
  have hτω := tauE_shift ω (hlow ω)
  have hτy := tauE_shift y (hlow y)
  have hKy : shiftN T y = shiftN T ω := by
    have := hshift K le_rfl; rwa [hTy] at this
  have hposy : walkAt y T = walkAt ω T := by
    have := hpos K le_rfl; rwa [hTy] at this
  have hτeq : tauE y (m + 1) = tauE ω (m + 1) := by rw [hτω, hτy, hKy, hposy]
  have hτne := hτ (m + 1)
  have hTlt : (T : ℕ∞) < tauE ω (m + 1) := by
    have := tauE_ge hτne
    exact lt_of_lt_of_le (by exact_mod_cast hm) this
  have hsetω : ∀ j, srmTime j ω < tauE ω (m + 1) ↔ srmTime j y < tauE y (m + 1) := by
    intro j
    rw [hω, hy, srmTime_exFlat hx, srmTime_exFlat hx', ← hω, ← hy, hτeq]
    by_cases hj : K ≤ j
    · rw [hS j hj]
    · have h1 : lenSum x j ≤ T := lenSum_mono x (by omega)
      have h2 : lenSum x' j ≤ T := by rw [← hTy]; exact lenSum_mono x' (by omega)
      constructor <;> intro _
      · exact lt_of_le_of_lt (by exact_mod_cast h2) hTlt
      · exact lt_of_le_of_lt (by exact_mod_cast h1) hTlt
  have hkRaw : kRaw (m + 1) y = kRaw (m + 1) ω := by
    unfold kRaw
    congr 1
    ext j
    exact (hsetω j).symm
  have hKle : K ≤ kRaw (m + 1) ω :=
    le_kRaw hτne (by rw [hω, srmTime_exFlat hx]; exact hTlt)
  have hτyne : tauE y (m + 1) ≠ ⊤ := by rw [hτeq]; exact hτne
  set k := kRaw (m + 1) ω with hk
  have hst : stageTime (m + 1) ω = lenSum x k := by
    rw [stageTime_eq_of_ne_top hτne, ← hk, hω, srmTime_exFlat hx, ENat.toNat_natCast]
  have hsty : stageTime (m + 1) y = lenSum x' k := by
    rw [stageTime_eq_of_ne_top hτyne, hkRaw, hy, srmTime_exFlat hx', ENat.toNat_natCast]
  rw [hst, hsty]
  refine Prod.ext (hshift k hKle).symm (Prod.ext (hpos k hKle).symm ?_)
  show stageDist (m + 1) ω = stageDist (m + 1) y
  rw [stageDist_eq_fdist, stageDist_eq_fdist, hst, hsty, hdist k hKle]

end DirectedUST.Internal
