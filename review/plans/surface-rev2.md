# Surface revision 2 (F0c)

Probe: `.lake/probes/surface3/Surface.lean`, sha256 `6a425024b2d22b719d2c2e8ae9a7ff2e535a739fb0f628a2a0a78326e13bab48` (base: surface2 `eb674f2b...`). Diff: `surface3/rev2.diff`.

## Changes
1. A-1 `prop_2_7`: third conjunct (iso-invariance of `encodingWalk`, over two dart types; `MMap.Iso` is already heterogeneous). Docstring updated.
2. A-2: `geodesicCutMaps`, `leftGeodesicMap`, `rightGeodesicMap`, `leftRestrictedOrient`, `rightRestrictedOrient` no longer take `P`; they use `leftmostGeodesic xs` (`none` -> `(point, m)`; `some P` -> cut inline). No declaration removed or added (same names, new signatures; the public helper over arbitrary `P` never existed separately). `lemma_2_19` restated without quantifying over `P`: the conditioning set is `{w | (leftmostGeodesic w).map List.length = some s}`. The orientation clause now has no `leftmostGeodesic w = some P` hypothesis (for `none` both sides are `[]`/point, so it holds trivially).
3. B-1 `IsCouplingSeq.hLR` restricted to `Set.Icc 0 n`; docstring updated.
4. A-7 module docstring repaired.
No consumer changes elsewhere (`prop_7_2`, `lemma_7_3` only mention `IsCouplingSeq`).

## New Lean text

```lean
/-- Proposition 2.7 (`paper.txt:L1112-1134`; ruling AUTO-1, with the simple-path repair AUTO-3): `f₂ ∘ f₁` maps every
walk to an intrinsic Mullin map of the same size with `f₃ ∘ f₂ ∘ f₁ = id`, and every intrinsic Mullin map (over any
dart type) has an encoding walk of length its size and is isomorphic to `f₂ (f₁ (f₃ m))`; so `f₁`, `f₂`, `f₃` are
bijections between walks of length `n`, Mullin triangulations of size `n` and isomorphism classes of Mullin maps of
size `n`; the encoding walk is invariant under isomorphism (the third conjunct: `f₃` is well defined on
isomorphism classes, so `f₂ ∘ f₁` is injective up to isomorphism). -/
theorem prop_2_7 :
    (∀ xs : List Step, (mullinMap xs).IsMullin ∧ (mullinMap xs).size = xs.length ∧
      (mullinMap xs).encodingWalk = xs) ∧
    (∀ (D : Type) [DecidableEq D] (m : MMap D), m.IsMullin →
      m.encodingWalk.length = m.size ∧ MMap.Iso m (mullinMap m.encodingWalk)) ∧
    (∀ (D D' : Type) [DecidableEq D] [DecidableEq D'] (m : MMap D) (m' : MMap D'),
      m.IsMullin → m'.IsMullin → MMap.Iso m m' → m.encodingWalk = m'.encodingWalk) := by
  sorry
```

```lean
/-- The left and right geodesic maps `(m^L, m^R)` of the Mullin map of `xs` cut by its leftmost directed
geodesic `P = leftmostGeodesic xs` from `x¹` to `x²` (Definitions 2.14 and 2.15, `paper.txt:L1470-1530`) with
the corrections D1A-2: let `I = ba ∪ P`; the left set is `I` together with the faces not reachable
from the external face across edges not in `I`, the right set is `P` together with the faces
reachable from the external face (so `ba ∖ P` is not in the right set); `m^L` is the restriction of
`M̄`, `T` to the left set (corners: the first dart of `ba`, and the corner after its last dart;
marked vertex `x²` = index `|ba|`, no marked half edge), `m^R` is the restriction to the right set
with `T^R = P ∪ (T ∩ right set)` (corners from `P` likewise, marked vertex index `|P|`).  When
`x¹ = x²` (`P` empty) the left map is the point map and the right map is `m`.  The case
`leftmostGeodesic xs = none` is degenerate (the pair `(point, m)`) and never occurs for any walk, because
the boundary arc `ba` is a directed path; the existence of a geodesic is a lemma to be proved later. -/
def geodesicCutMaps (xs : List Step) : MMap MDart × MMap MDart :=
  match leftmostGeodesic xs with
  | none => (.point, mullinMap xs)
  | some P =>
    let t := MullinTriangulation.ofWalk xs
    let baD : List MDart := t.lst.reverse.map Sum.inl
    match baD.head?, baD.getLast?, P.head?, P.getLast? with
    | some b1, some bl, some p1, some pl =>
      let IE := (baD ++ P).map t.edgeId
      let PE := P.map t.edgeId
      let R := t.floodFaces IE (t.faceId t.endM)
      let inR := fun y => R.contains (t.faceId y)
      let DL := t.mdarts.filter fun y => IE.contains (t.edgeId y) || !(inR y)
      let DR := t.mdarts.filter fun y => PE.contains (t.edgeId y) || (!(IE.contains (t.edgeId y)) && inR y)
      (.proper
        { dom := DL, alp := t.alp, sig := t.sigOn DL, sigInv := t.sigInvOn DL, tree := t.inT,
          c1 := b1, c2 := t.sigOn DL (t.alp bl), vidx := baD.length, ebar := none },
       .proper
        { dom := DR, alp := t.alp, sig := t.sigOn DR, sigInv := t.sigInvOn DR,
          tree := fun y => t.inT y || PE.contains (t.edgeId y),
          c1 := p1, c2 := t.sigOn DR (t.alp pl), vidx := P.length, ebar := none })
    | _, _, _, _ => (.point, mullinMap xs)
```

```lean
/-- The left geodesic map `m^L` of the Mullin map of `xs` cut by its leftmost directed geodesic
(Definition 2.15). Source: `paper.txt:L1470-1530`. -/
def leftGeodesicMap (xs : List Step) : MMap MDart :=
  (geodesicCutMaps xs).1
```

```lean
/-- The right geodesic map `m^R` of the Mullin map of `xs` cut by its leftmost directed geodesic
(Definition 2.15; the geodesic itself is singly oriented and in the tree `T^R`). Source: `paper.txt:L1470-1530`. -/
def rightGeodesicMap (xs : List Step) : MMap MDart :=
  (geodesicCutMaps xs).2
```

```lean
/-- The orientation `E^L` of the left geodesic map, as a set of darts of the left map: the restriction to the
left map of the orientation `E_m` of the Mullin map of `xs` (Definition 2.15, `paper.txt:L1470-1530`). -/
def leftRestrictedOrient (xs : List Step) : List MDart :=
  match leftGeodesicMap xs with
  | .point => []
  | .proper m => m.dom.filter fun d => d ∈ orientation xs
```

```lean
/-- The orientation `E^R` of the right geodesic map, as a set of darts of the right map: the restriction to the
right map of `E_m`, except that every edge of the leftmost directed geodesic `P` is singly oriented along `P`
(Definition 2.15, `paper.txt:L1470-1530`); for `leftmostGeodesic xs = none` (which never occurs) the
geodesic is taken empty. -/
def rightRestrictedOrient (xs : List Step) : List MDart :=
  match rightGeodesicMap xs with
  | .point => []
  | .proper m => m.dom.filter fun d =>
    let P := (leftmostGeodesic xs).getD []
    if d ∈ P ∨ (MullinTriangulation.ofWalk xs).alp d ∈ P then d ∈ P else d ∈ orientation xs
```

```lean
/-- Lemma 2.19 (`paper.txt:L1643-1680`; on the encoding walks of the cut maps, ruling AUTO-1): for the Boltzmann Mullin map
with parameter `(ℓ, r)`, whose leftmost directed geodesic `P` (literal boundary arc, Definition 2.14; `|P|` is the length
of `leftmostGeodesic w`) cuts it into the left and right geodesic maps (Definition 2.15): the intrinsic orientation of
each cut map is the restriction `E^L`, `E^R` (so `m^L` determines `E^L` and `m^R` determines `E^R`), and the encoding
walks of `m^L` and `m^R` are conditionally independent given `|P| = s`. -/
theorem lemma_2_19 (ℓ r s : ℕ) :
    (∀ w : List Step, IsA ℓ r w →
      (∀ d, d ∈ (leftGeodesicMap w).orient ↔ d ∈ leftRestrictedOrient w) ∧
      (∀ d, d ∈ (rightGeodesicMap w).orient ↔ d ∈ rightRestrictedOrient w)) ∧
    (∀ a b : List Step,
      (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
          {w | (leftGeodesicMap w).encodingWalk = a ∧ (rightGeodesicMap w).encodingWalk = b} =
        (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (leftGeodesicMap w).encodingWalk = a} *
          (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (rightGeodesicMap w).encodingWalk = b}) := by
  sorry
```

```lean
/-- A sequence of couplings of `Z|[0,n]` (a simple random walk on `ℤ²`), `Z̃|[0,n]` (a pair of independent simple
random walks on `ℤ`) and `B|[0,n]` (a planar Brownian motion `(L, R)`), labelled by `n ∈ ℤ₊`
(Proposition 7.2, `paper.txt:L4506-4530`): the `n`-th coupling lives on a probability space `(Ω n, P n)` carrying the
steps `Z n` and `S n` (laws `uniformWalk n` and the product of `uniformSignPair`) and two coordinates
`L n`, `R n` which are Brownian on `[0,n]` and independent as paths on `[0,n]` (the source couples only `B|[0,n]`).  The coupling is not required to be an independent product. -/
structure IsCouplingSeq {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool)
    (L R : ∀ n, ℝ≥0 → Ω n → ℝ) : Prop where
  prob : ∀ n, IsProbabilityMeasure (P n)
  hZ : ∀ n, HasLaw (Z n) (uniformWalk n) (P n)
  hS : ∀ n, HasLaw (S n) (Measure.pi fun _ : Fin n => uniformSignPair) (P n)
  hL : ∀ n : ℕ, IsBrownianRealOn (n : ℝ≥0) (L n) (P n)
  hR : ∀ n : ℕ, IsBrownianRealOn (n : ℝ≥0) (R n) (P n)
  hLR : ∀ n : ℕ, IndepFun (fun ω (t : Set.Icc (0 : ℝ≥0) (n : ℝ≥0)) => L n t ω)
    (fun ω (t : Set.Icc (0 : ℝ≥0) (n : ℝ≥0)) => R n t ω) (P n)
```

## Validation
- `lake env lean .lake/probes/surface3/Surface.lean`: exactly 21 `declaration uses sorry` warnings, nothing else.
- `surface3/check_format.py`: format ok (192 declarations).
- Oracle (`gen.sh` builds the test from Surface.lean + `gen_tdefs.py` output + `CarriersTests.part.lean`; the cut-map definitions depend on noncomputable `sdp`, so the test uses mechanically generated copies suffixed `T` with the BFS distance table, same text otherwise): S2 (all walks length <= 7 plus two figures) 21847 compared, 0 disagreements; D1b cut battery (A_{l,r}, length <= 7) 2593 checked, 0 failures; D1g Lemma 2.19 orientation clause 2593 checked, 0 failures; TOTAL disagreements 0. No Lemma 2.19 factorization check exists in the test file, so none was re-run.
- `surface3/DEPS.txt` regenerated by `gen_deps.sh` + `deps_probe.part.lean` (564 lines; now also lists Cond3, IsBrownianRealOn, IsTwoSidedPlanarBM, which the old file lacked).
- `SPEC.json`: titles of the 8 changed declarations updated; names/order/files unchanged. `python3 -I tools/freeze_from_probe.py ... --dry-run` exit 0.
