module

public import DirectedUST.Internal.Thm17.PathBound

/-!
# Theorem 1.7(4): the left chain of arrows and the almost sure bound `X(k) - X(k-1) ≤ 1` (packet TH2)

`exists_arrow_xneg`: for `k ≤ 0` there is an arrow `x_k ⟶ x_{k-1}` of the infinite map (the yellow
edge created at `τ_{|k|+1}`; this is `arrow_xVertex_neg`).  Combined with `busemann_path_bound`
this gives `X k - X (k-1) ≤ 1` for every Busemann function.
-/

public section

open MeasureTheory DirectedUST DirectedUST.Mullin

namespace DirectedUST.Internal

/-- For `k ≤ 0` there is an arrow `x_k ⟶ x_{k-1}` in the infinite quiver. -/
theorem exists_arrow_xneg (Z : ℕ → Step) {k : ℤ} (hk : k ≤ 0) {a b : FutureVertex Z}
    (ha : xVertex Z k = some a) (hb : xVertex Z (k - 1) = some b) : Nonempty (a ⟶ b) := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = -(i : ℤ) := ⟨(-k).toNat, by omega⟩
  have hb' : xVertex Z (-((i + 1 : ℕ) : ℤ)) = some b := by
    have : -((i + 1 : ℕ) : ℤ) = -(i : ℤ) - 1 := by push_cast; ring
    rw [this]; exact hb
  exact (arrow_xVertex_neg Z ha hb').1

/-- Almost surely, every Busemann function satisfies `X k - X (k-1) ≤ 1` for `k ≤ 0`. -/
theorem ae_busemann_left_increment : ∀ᵐ Z ∂walkLaw, ∀ X : ℤ → ℤ, IsBusemann Z X →
    ∀ k : ℤ, k ≤ 0 → X k - X (k - 1) ≤ 1 := by
  filter_upwards [Prop35.ae_srm_infinite, ae_xVertex_isSome] with Z hS hx X hB k hk
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hx k)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hx (k - 1))
  obtain ⟨f⟩ := exists_arrow_xneg Z hk ha hb
  have := busemann_path_bound Z hS hx hB ha hb (Quiver.Path.nil.cons f)
  simpa using this

end DirectedUST.Internal
