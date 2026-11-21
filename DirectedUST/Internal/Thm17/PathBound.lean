module

public import DirectedUST.Internal.Thm15.Hit
public import DirectedUST.Internal.Prop35.Infinite
public import DirectedUST.Infrastructure.Mullin.Infinite.CutPaths
public import DirectedUST.Frozen.Future.IsBusemann

/-!
# Busemann increments are bounded by directed path lengths (packet TH1)

`busemann_path_bound`: if `X` is a Busemann function of `Z` (with all `x_k` existing and infinitely
many simultaneous running minimum times) and `p` is a directed path in the infinite quiver from
`x_k` to `x_{k'}`, then `X k - X k' ≤ p.length`. The proof uses an admissible sequence
(`exists_admissible`, footnote 3 of the source) and the triangle inequality for `sdp`.
-/

public section

open DirectedUST DirectedUST.Mullin

namespace DirectedUST.Internal

theorem busemann_path_bound (Z : ℕ → Step) (hS : (simultaneousRunningMinTimes Z).Infinite)
    (hx : ∀ k, (xVertex Z k).isSome) {X : ℤ → ℤ} (hB : IsBusemann Z X) {k k' : ℤ}
    {a b : FutureVertex Z} (ha : xVertex Z k = some a) (hb : xVertex Z k' = some b)
    (p : Quiver.Path a b) : X k - X k' ≤ p.length := by
  obtain ⟨K, w, hinj, -, hreach⟩ := exists_admissible Z hS hx a b
  obtain ⟨J, hJ⟩ := hB.2 k k' a b ha hb w hinj hreach
  have h := hJ J le_rfl
  obtain ⟨h1, h2⟩ := hreach J
  have tri : DirectedDistances.sdp a (w J) ≤ p.length + DirectedDistances.sdp b (w J) :=
    (DirectedDistances.sdp_triangle a b (w J)).trans
      (add_le_add (DirectedDistances.sdp_le_length p) le_rfl)
  lift DirectedDistances.sdp a (w J) to ℕ using h1 with sa
  lift DirectedDistances.sdp b (w J) to ℕ using h2 with sb
  have : sa ≤ p.length + sb := by exact_mod_cast tri
  simp only [ENat.toNat_natCast] at h
  omega

end DirectedUST.Internal
