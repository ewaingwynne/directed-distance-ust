/-
Adapted from DLQG1-bipolar-triangulations-Lean, DirectedDistances.Probability
and DirectedDistances.DirectedPath.Distance (shortest path definition).
Copyright 2026 Jacopo Borga.
Copyright (c) 2026 DirectedDistances contributors. All rights reserved.
Released under the Apache License, Version 2.0.
Changes for Palomar include expanding both J1 distance formulas on unbundled paths
and presenting metric constructions and càdlàg proofs as compared obligations.
-/
module

public import DirectedUST.Frozen.Anchors.Thm_1_5
public import DirectedUST.Frozen.Anchors.Thm_1_6
public import DirectedUST.Frozen.Anchors.Thm_1_7_1
public import DirectedUST.Frozen.Anchors.Thm_1_7_2
public import DirectedUST.Frozen.Anchors.Thm_1_7_3
public import DirectedUST.Frozen.Anchors.Thm_1_7_4
public import DirectedUST.Frozen.Anchors.Thm_1_8
public import DirectedUST.Frozen.Anchors.Thm_1_10
public import DirectedUST.Frozen.Anchors.Thm_1_12
public import DirectedUST.Frozen.Anchors.Prop_2_7
public import DirectedUST.Frozen.Anchors.Lemma_2_10
public import DirectedUST.ArxivV2.Lemma_2_18
public import DirectedUST.Frozen.Anchors.Lemma_2_19
public import DirectedUST.Frozen.Anchors.Prop_3_5
public import DirectedUST.Frozen.Anchors.Thm_6_1
public import DirectedUST.Frozen.Anchors.Thm_6_2
public import DirectedUST.Frozen.Anchors.Thm_6_4
public import DirectedUST.Frozen.Anchors.Prop_7_1
public import DirectedUST.Frozen.Anchors.Prop_7_2
public import DirectedUST.Frozen.Anchors.Lemma_7_3
import all DirectedDistances.Probability.WholeLineGlueLaw
import all DirectedDistances.Probability.SkorokhodJ1WholeLineLocal

/-! # Proofs from the pinned DirectedUST formalization of arXiv:2609.22514v2 -/
@[expose] public section

namespace DirectedDistances.Probability
/-- Window J1 distance using increasing bijections of the time interval. -/
noncomputable def palomarWindowDist {T : ℝ} (f g : J1Window T → ℝ) : ℝ := ⨅ φ : J1TimeChange T,
    max (⨆ t : J1Window T, |((φ t : ℝ) - (t : ℝ))|)
        (⨆ t : J1Window T, |f (φ t) - g t|)

/-- On the half-line, taper linearly to zero between n and n + 1. -/
noncomputable def palomarLocalWindow (n : ℕ) (x : CadlagLocal) : J1Window ((n : ℝ) + 1) → ℝ :=
  fun t => x.1 ⟨t.1, t.2.1⟩ * max 0 (min 1 ((n : ℝ) + 1 - (t : ℝ)))

/-- Shift the two-sided cutoff window to start at zero. -/
noncomputable def palomarWholeWindow (m : ℕ) (f : WholeLineCadlag) : J1Window (2 * ((m : ℝ) + 1)) → ℝ :=
  fun u =>
    let t := (u : ℝ) - ((m : ℝ) + 1)
    max 0 (min 1 ((m : ℝ) + 1 - |t|)) * f.1 t

/-- The precise local J1 metric on paths on the nonnegative half-line. -/
theorem palomarLocalDist_eq (x y : CadlagLocal) : @dist _ j1LocalMetricSpace.toDist x y = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
        min 1 (palomarWindowDist (palomarLocalWindow n x) (palomarLocalWindow n y)) := by rfl

/-- The precise local J1 metric on paths on the whole line. -/
theorem palomarWholeDist_eq (f g : WholeLineCadlag) : @dist _ wholeLineLocalMetricSpace.toDist f g = ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) *
        min 1 (palomarWindowDist (palomarWholeWindow m f) (palomarWholeWindow m g)) := by rfl

/-- The metric topologies and their Borel measurable structures on both path spaces. -/
theorem palomarPathStructures_eq : j1LocalTopologicalSpace = j1LocalMetricSpace.toUniformSpace.toTopologicalSpace ∧
    wholeLineLocalTopologicalSpace = wholeLineLocalMetricSpace.toUniformSpace.toTopologicalSpace ∧
    j1LocalMeasurableSpace = borel CadlagLocal ∧ wholeLineLocalMeasurableSpace = borel WholeLineCadlag := by exact ⟨rfl, rfl, rfl, rfl⟩
/-- The Borel property used by convergence in law, derived from the compared equality. -/
instance (priority := high) palomarWholeLineBorelSpace : BorelSpace WholeLineCadlag := ⟨palomarPathStructures_eq.2.2.2⟩
end DirectedDistances.Probability

noncomputable section
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Palomar

/-- Theorem 1.5: almost surely there is a unique `X: ℤ → ℤ` satisfying the Busemann predicate `IsBusemann`, and there is a measurable version `ω ↦ X ω` of it. -/
theorem thm_1_5 : (∀ᵐ ω ∂walkLaw, ∃! X : ℤ → ℤ, IsBusemann ω X) ∧
    ∃ X : (ℕ → Step) → ℤ → ℤ, Measurable X ∧ ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω) :=
  DirectedUST.thm_1_5

/-- Theorem 1.6: for every measurable almost sure Busemann function `X`, the rescaled paths `k^{-2/3} X(⌊k ·⌋)` converge in law, in the local Skorokhod J1 topology, to the whole-line path obtained by gluing two independent copies, with the left-limit reversal of `wholeLineGlueZero`, of a strictly `3/2`-stable mean zero Lévy process `μ` with only upward jumps. -/
theorem thm_1_6 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) : ∃ μ : ProbabilityMeasure DirectedDistances.Probability.CadlagLocalZero,
      IsStrictStableUpwardLevyLaw (3 / 2) (μ : Measure DirectedDistances.Probability.CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : ℕ → Step) => scalingPath (X ω) k) atTop
        DirectedDistances.Probability.wholeLineGlueZero (fun _ => walkLaw)
        ((μ : Measure DirectedDistances.Probability.CadlagLocalZero).prod
          (μ : Measure DirectedDistances.Probability.CadlagLocalZero)) :=
  DirectedUST.thm_1_6 X hX hB

/-- Theorem 1.7(1): the increments `X(k) - X(k-1)`, `k ∈ ℤ`, of the Busemann function are mutually independent. -/
theorem thm_1_7_1 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) : iIndepFun (fun (k : ℤ) (ω : ℕ → Step) => X ω k - X ω (k - 1)) walkLaw :=
  DirectedUST.thm_1_7_1 X hX hB

/-- Theorem 1.7(2): the increments for `k ≥ 1` have the same distribution, and the increments for `k ≤ 0` have the same distribution. -/
theorem thm_1_7_2 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) : (∀ k : ℤ, 1 ≤ k →
      IdentDistrib (fun ω => X ω k - X ω (k - 1)) (fun ω => X ω 1 - X ω 0) walkLaw walkLaw) ∧ (∀ k : ℤ, k ≤ 0 →
      IdentDistrib (fun ω => X ω k - X ω (k - 1)) (fun ω => X ω 0 - X ω (-1)) walkLaw walkLaw) :=
  DirectedUST.thm_1_7_2 X hX hB

/-- Theorem 1.7(3): there is `c₁ > 0` with `P[X(1) - X(0) ≤ -x] ≤ exp(-c₁ x)` for all `x ≥ 0`. -/
theorem thm_1_7_3 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → walkLaw.real {ω | ((X ω 1 - X ω 0 : ℤ) : ℝ) ≤ -x} ≤ Real.exp (-(c * x)) :=
  DirectedUST.thm_1_7_3 X hX hB

/-- Theorem 1.7(4): almost surely `X(k) - X(k-1) ≤ 1` for all `k ≤ 0`. -/
theorem thm_1_7_4 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) : ∀ᵐ ω ∂walkLaw, ∀ k : ℤ, k ≤ 0 → X ω k - X ω (k - 1) ≤ 1 :=
  DirectedUST.thm_1_7_4 X hX hB

/-- Theorem 1.8: `X(1) - X(0)` and `X(0) - X(-1)` are integrable with mean `0`, and with one constant `c₂ > 0`, `P[X(1) - X(0) ≥ x] = c₂ x^{-3/2} + o(x^{-3/2})` and `P[X(0) - X(-1) ≤ -x] = c₂ x^{-3/2} + o(x^{-3/2})` as `x → ∞`. -/
theorem thm_1_8 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    (Integrable (fun ω => ((X ω 1 - X ω 0 : ℤ) : ℝ)) walkLaw ∧ ∫ ω, ((X ω 1 - X ω 0 : ℤ) : ℝ) ∂walkLaw = 0) ∧
    (Integrable (fun ω => ((X ω 0 - X ω (-1) : ℤ) : ℝ)) walkLaw ∧ ∫ ω, ((X ω 0 - X ω (-1) : ℤ) : ℝ) ∂walkLaw = 0) ∧ ∃ c : ℝ, 0 < c ∧
      ((fun x : ℝ => walkLaw.real {ω | x ≤ ((X ω 1 - X ω 0 : ℤ) : ℝ)} - c * x ^ (-(3 / 2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) ∧ ((fun x : ℝ => walkLaw.real {ω | ((X ω 0 - X ω (-1) : ℤ) : ℝ) ≤ -x} - c * x ^ (-(3 / 2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) :=
  DirectedUST.thm_1_8 X hX hB

/-- Theorem 1.10: for the directed uniform meandric system `(MS_n, E_{MS_n})` of size `n`, for every `p > 0`, `P[n^{1/3} (log n)^{-5} ≤ max_{i ≤ j} sdp(i,j) ≤ n^{1/3} (log n)^8] = 1 - O_n(n^{-p})`. -/
theorem thm_1_10 (p : ℝ) (hp : 0 < p) : (fun n : ℕ => (uniformMeandricSystem n).real {M | ¬ (
        (∃ a b : MeandricPoint M, a.pt ≤ b.pt ∧ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤ sdpE a b) ∧
        (∀ a b : MeandricPoint M, a.pt ≤ b.pt → sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) :=
  DirectedUST.thm_1_10 p hp

/-- Theorem 1.12: for the induced `√2`-mated-CRT map `(G_{0,n}, E_{G_{0,n}})` of a two-sided planar Brownian motion `(L, R)`, for every `p > 0`, `P[n^{1/3} (log n)^{-5} ≤ max_{i ≤ j} sdp(i,j) ≤ n^{1/3} (log n)^8] = 1 - O_n(n^{-p})`. -/
theorem thm_1_12 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L R : ℝ → Ω → ℝ) (hB : IsTwoSidedPlanarBM L R P) (p : ℝ) (hp : 0 < p) : (fun n : ℕ => P.real {ω | ¬ (
        (∃ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val ∧ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤ sdpE a b) ∧
        (∀ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val → sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) :=
  DirectedUST.thm_1_12 P L R hB p hp

/-- Proposition 2.7: `f₂ ∘ f₁` maps every walk to an intrinsic Mullin map of the same size with `f₃ ∘ f₂ ∘ f₁ = id`, and every intrinsic Mullin map (over any dart type) has an encoding walk of length its size and is isomorphic to `f₂ (f₁ (f₃ m))`; so `f₁`, `f₂`, `f₃` are bijections between walks of length `n`, Mullin triangulations of size `n` and isomorphism classes of Mullin maps of size `n`; the encoding walk is invariant under isomorphism (the third conjunct: `f₃` is well defined on isomorphism classes, so `f₂ ∘ f₁` is injective up to isomorphism). -/
theorem prop_2_7 : (∀ xs : List Step, (mullinMap xs).IsMullin ∧ (mullinMap xs).size = xs.length ∧ (mullinMap xs).encodingWalk = xs) ∧
    (∀ (D : Type) [DecidableEq D] (m : MMap D), m.IsMullin → m.encodingWalk.length = m.size ∧ MMap.Iso m (mullinMap m.encodingWalk)) ∧
    (∀ (D D' : Type) [DecidableEq D] [DecidableEq D'] (m : MMap D) (m' : MMap D'),
      m.IsMullin → m'.IsMullin → MMap.Iso m m' → m.encodingWalk = m'.encodingWalk) :=
  DirectedUST.prop_2_7

/-- Lemma 2.10: for the uniform Mullin map `m_n` of size `n` (the Mullin map of the uniform walk `uniformWalk n`), (1) the orientation `E_m` depends only on the unmarked data `(M̄, T, C¹, C²)`: an isomorphism of unmarked data maps oriented darts to oriented darts; (2) conditionally on the isomorphism class of the unmarked data of a walk `w₀`, the pair of indices of `(v̄, ē)` is uniform on `{0..|ba|} × {0..H}` (`|ba| + 1` vertices of the arc and `H` half edges plus the empty mark), which is uniformity of each and independence of the two. -/
theorem lemma_2_10 (n : ℕ) : (∀ (w w' : Fin n → Step) (m m' : MData MDart), mullinMap (List.ofFn w) = .proper m →
      mullinMap (List.ofFn w') = .proper m' → ∀ f : MDart → MDart, MData.IsUnmarkedIso f m m' → ∀ d ∈ m.dom, (d ∈ m.orient ↔ f d ∈ m'.orient)) ∧
    (∀ (w₀ : Fin n → Step) (i j : ℕ), i ≤ (mullinMap (List.ofFn w₀)).arcLen → j ≤ (mullinMap (List.ofFn w₀)).halfCount →
        (uniformWalk n)[| {w | (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀))}]
            {w | (mullinMap (List.ofFn w)).vIdx = i ∧ (mullinMap (List.ofFn w)).eIdx = j} =
          ((((mullinMap (List.ofFn w₀)).arcLen + 1) * ((mullinMap (List.ofFn w₀)).halfCount + 1) : ℕ) : ℝ≥0∞)⁻¹) :=
  DirectedUST.lemma_2_10 n

/-- The unnormalized Boltzmann mass in Definition 2.17 is finite for all boundary sizes. -/
theorem lemma_2_18_v2 (ℓ r : ℕ) : boltzC ℓ r < ⊤ :=
  DirectedUST.lemma_2_18_v2 ℓ r

/-- Lemma 2.19: for the Boltzmann Mullin map with parameter `(ℓ, r)`, whose leftmost directed geodesic `P` (literal boundary arc, Definition 2.14; `|P|` is the length of `leftmostGeodesic w`) cuts it into the left and right geodesic maps (Definition 2.15): the intrinsic orientation of each cut map is the restriction `E^L`, `E^R` (so `m^L` determines `E^L` and `m^R` determines `E^R`), and the encoding walks of `m^L` and `m^R` are conditionally independent given `|P| = s`. -/
theorem lemma_2_19 (ℓ r s : ℕ) : (∀ w : List Step, IsA ℓ r w → (∀ d, d ∈ (leftGeodesicMap w).orient ↔ d ∈ leftRestrictedOrient w) ∧
      (∀ d, d ∈ (rightGeodesicMap w).orient ↔ d ∈ rightRestrictedOrient w)) ∧ (∀ a b : List Step,
      (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
          {w | (leftGeodesicMap w).encodingWalk = a ∧ (rightGeodesicMap w).encodingWalk = b} =
        (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (leftGeodesicMap w).encodingWalk = a} *
          (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (rightGeodesicMap w).encodingWalk = b}) :=
  DirectedUST.lemma_2_19 ℓ r s

/-- Proposition 3.5: almost surely the one-sided simple random walk has infinitely many simultaneous running minimum times (Definition 3.3). -/
theorem prop_3_5 : ∀ᵐ ω ∂walkLaw, (simultaneousRunningMinTimes ω).Infinite :=
  DirectedUST.prop_3_5

/-- Theorem 6.1: there are `c₃, c₄ > 0` such that for all `n ≥ 2` and `C > 0`, for the directed uniform Mullin map of size `n`, `P[max_{0≤i≤j≤n} sdp(u_i, u_j) ≥ C n^{1/3} (log n)²] ≤ c₃ exp(-c₄ C^{3/4})`. -/
theorem thm_6_1 : ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧ ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C → walkLaw.real {ω | ∃ i j : Fin ((prefixList ω n).length + 1), i ≤ j ∧
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) ≤
          sdpE (MullinVertex.u (prefixList ω n) i) (MullinVertex.u (prefixList ω n) j)} ≤
      c₃ * Real.exp (-(c₄ * C ^ (3 / 4 : ℝ))) :=
  DirectedUST.thm_6_1

/-- Theorem 6.2: there are `c₅, c₆ > 0` such that for all `n ≥ 2` and `C > 0`, for the directed UST map with `n` edges, `P[max_{x,x'} sdp(x,x') ≥ C n^{1/3} (log n)²] ≤ c₅ exp(-c₆ C^{3/4})`. -/
theorem thm_6_2 : ∃ c₅ c₆ : ℝ, 0 < c₅ ∧ 0 < c₆ ∧ ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C → (ustWalkLaw n).real {w | ∃ x y : MullinVertex (List.ofFn w),
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) ≤ sdpE x y} ≤
      c₅ * Real.exp (-(c₆ * C ^ (3 / 4 : ℝ))) :=
  DirectedUST.thm_6_2

/-- Theorem 6.4: for each `δ ∈ (0,1)` there are `A > 1` and `N` such that for all `n ≥ N`, with probability at least `1 - δ` for the directed uniform Mullin map of size `n`: (1) every vertex of `V(m)` is within directed distance `A n^{1/3}` of some vertex of `V̄(m)`, and (2) some vertex of `V(m)` has directed distance at least `A⁻¹ n^{1/3}` from `u_0`. -/
theorem thm_6_4 : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ A : ℝ, 1 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → walkLaw.real {ω | ¬ (
      (∀ v : MullinVertex (prefixList ω n),
        v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices → ∃ w : MullinVertex (prefixList ω n),
            w.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).upperVertices ∧ sdpE v w ≤ ENNReal.ofReal (A * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∃ v : MullinVertex (prefixList ω n),
        v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices ∧
          ENNReal.ofReal (A⁻¹ * (n : ℝ) ^ (1 / 3 : ℝ)) ≤ sdpE (MullinVertex.u (prefixList ω n) 0) v))} ≤ δ :=
  DirectedUST.thm_6_4

/-- Proposition 7.1: for every `p ≥ 0` there is `c_pd > 0` such that with probability `1 - O_n(n^{-p})`: `sdp_{DM_{0,n}}(i*, j*) ≥ sdp_{m_{0,n}}(u_i, u_j)` for all `1 ≤ i < j ≤ n`, and `sdp_{DM_{0,n}}(1*, n*) ≤ c_pd log n (sdp_{m_{0,n}}(u_0, u_n) + 1)`. -/
theorem prop_7_1 (p : ℝ) (hp : 0 ≤ p) : ∃ c : ℝ, 0 < c ∧ (fun n : ℕ => walkLaw.real {ω | ¬ (
      (∀ a b : MatedVertex (prefixList ω n) 0 (prefixList ω n).length, a.val < b.val →
        sdpE (MullinVertex.u (prefixList ω n) ⟨a.val, Nat.lt_succ_of_le a.le_hi⟩)
            (MullinVertex.u (prefixList ω n) ⟨b.val, Nat.lt_succ_of_le b.le_hi⟩) ≤ sdpE a b) ∧
      (∀ a b : MatedVertex (prefixList ω n) 0 (prefixList ω n).length,
        a.val = 1 → b.val = (prefixList ω n).length → sdpE a b ≤ ENNReal.ofReal (c * Real.log n) *
            (sdpE (MullinVertex.u (prefixList ω n) 0)
              (MullinVertex.u (prefixList ω n) (Fin.last (prefixList ω n).length)) + 1)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) :=
  DirectedUST.prop_7_1 p hp

/-- Proposition 7.2: there is a sequence of couplings of `Z|[0,n]`, `Z̃|[0,n]` and `B|[0,n]` such that for every `p > 0` there is `c_du > 0` with `P_n[CompEvent] = 1 - O_n(n^{-p})`. -/
theorem prop_7_2 : ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool) (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      IsCouplingSeq P Z S L R ∧ ∀ p : ℝ, 0 < p → ∃ c : ℝ, 0 < c ∧ (fun n : ℕ => (P n).real {ω | ¬ CompEvent n c (Z n ω) (S n ω) (L n · ω) (R n · ω)})
          =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) :=
  DirectedUST.prop_7_2

/-- Lemma 7.3: for `b₀ > 0`, `b₁` and `p > 0` there is `c₀ > 0`, depending only on `(p, b₀, b₁)`, such that for every sequence of couplings with the exponential moment (7.8) and every `c ≥ c₀`, `P_n[E^n(c)] = 1 - O_n(n^{-p})` (condition (3) counted inside `[0,n]`). -/
theorem lemma_7_3 (b₀ b₁ : ℝ) (hb₀ : 0 < b₀) (p : ℝ) (hp : 0 < p) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool) (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      IsCouplingSeq P Z S L R → KMTMoment P Z S L R b₀ b₁ → ∀ c : ℝ, c₀ ≤ c →
        (fun n : ℕ => (P n).real {ω | ¬ GoodEvent n c (Z n ω) (S n ω) (L n · ω) (R n · ω)})
          =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) :=
  DirectedUST.lemma_7_3 b₀ b₁ hb₀ p hp

end DirectedUST.Palomar
end
end
