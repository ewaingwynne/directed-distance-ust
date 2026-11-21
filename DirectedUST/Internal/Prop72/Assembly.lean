module

public import DirectedUST.Internal.Prop72.Step4
public import DirectedUST.Frozen.Probability.CompEvent

/-!
# Proposition 7.2: the deterministic comparison `GoodEvent n c → CompEvent n (c ^ 3)` (packet P72b)

The four steps of Proposition 7.2 are combined by the stretch lemma (`sdpE_le_mul_of_adj`) along the
label identifications `openEquiv`, `crtEquiv` and `two_sided_of_stretch`.
-/

@[expose] public section

namespace DirectedUST.Internal

open Quiver DirectedUST DirectedUST.Mated
open scoped ENNReal NNReal

/-- An arrow of `t*_{0,n}` is an arrow of `IMS_{0,n}(coordL, coordR)` between the same labels. -/
theorem open_hom_of_mated (xs : List Step) (n : ℕ) (hn : n ≤ xs.length)
    (a b : MatedVertex xs 0 n) :
    Nonempty (a ⟶ b) ↔ Nonempty (a.toOpenMeandric (coordL xs) (coordR xs) ⟶
      b.toOpenMeandric (coordL xs) (coordR xs)) := by
  rw [matedVertex_nonempty_hom_iff xs hn, open_nonempty_hom_iff]
  simp only [MatedVertex.toOpenMeandric]
  refine and_congr (by omega) (or_congr ?_ Iff.rfl)
  omega

variable {n : ℕ} {c : ℝ} {z : Fin n → Step} {s : Fin n → Bool × Bool} {bl br : ℝ≥0 → ℝ}

/-- The deterministic comparison: on the good event `E^n(c)` the event `CompEvent n (c ^ 3)` holds
(`n ≥ 3`, `c ≥ 1`). -/
theorem compEvent_of_goodEvent (hn : 3 ≤ n) (hc : 1 ≤ c) (h : GoodEvent n c z s bl br) :
    CompEvent n (c ^ 3) z s bl br := by
  have hL := log_ge_one_of_three_le hn
  have hK1 := one_le_K hc hL
  have hKpos : 0 < c ^ 3 * Real.log n ^ 3 := by linarith
  have hK0 : ENNReal.ofReal (c ^ 3 * Real.log n ^ 3) ≠ 0 := by simpa using hKpos
  have hnl : n ≤ (List.ofFn z).length := by simp
  have hinv : (c ^ 3)⁻¹ * ((Real.log n) ^ 3)⁻¹ = (c ^ 3 * Real.log n ^ 3)⁻¹ := (mul_inv _ _).symm
  intro a b hab
  rw [hinv]
  have hDM := sdpE_matedVertex_eq_open (List.ofFn z) n hnl
  set eI := openEquiv (List.ofFn z) n (signWalk (fun i => (s i).1)) (signWalk (fun i => (s i).2))
    with heI
  set eC := crtEquiv (List.ofFn z) n (fun t : ℝ => bl t.toNNReal) (fun t : ℝ => br t.toNNReal)
    with heC
  -- IMS ≤ K * DM
  have hA : sdpE (eI a) (eI b) ≤ ENNReal.ofReal (c ^ 3 * Real.log n ^ 3) * sdpE a b :=
    sdpE_le_mul_of_adj eI _ hK0 (fun x y hxy =>
      step2_dm_to_ims_mated hn hc h x y ((open_hom_of_mated _ n hnl x y).mp hxy)) a b
  -- DM ≤ K * IMS
  have hB : sdpE a b ≤ ENNReal.ofReal (c ^ 3 * Real.log n ^ 3) * sdpE (eI a) (eI b) := by
    have := sdpE_le_mul_of_adj eI.symm _ hK0 (fun x y hxy => by
      have h1 := step1_ims_to_dm_mated hn hc h (eI.symm x) (eI.symm y)
        (by change Nonempty (eI (eI.symm x) ⟶ eI (eI.symm y)); simpa using hxy)
      rwa [hDM] at h1) (eI a) (eI b)
    simpa using this
  -- CRT ≤ K * DM
  have hC : sdpE (eC a) (eC b) ≤ ENNReal.ofReal (c ^ 3 * Real.log n ^ 3) * sdpE a b :=
    sdpE_le_mul_of_adj eC _ hK0 (fun x y hxy => step4_dm_to_crt hn hc h x y hxy) a b
  -- DM ≤ K * CRT
  have hD : sdpE a b ≤ ENNReal.ofReal (c ^ 3 * Real.log n ^ 3) * sdpE (eC a) (eC b) := by
    have := sdpE_le_mul_of_adj eC.symm _ hK0 (fun x y hxy => by
      have h1 := step3_crt_to_dm_mated hn hc h (eC.symm x) (eC.symm y)
        (by change Nonempty (eC (eC.symm x) ⟶ eC (eC.symm y)); simpa using hxy)
      rwa [hDM] at h1) (eC a) (eC b)
    simpa using this
  exact ⟨two_sided_of_stretch hKpos hB hA, two_sided_of_stretch hKpos hD hC⟩

end DirectedUST.Internal
