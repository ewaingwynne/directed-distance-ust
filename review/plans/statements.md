# D2: statement-shape design for the probabilistic carriers and the theorem anchors

Status: design document (brief `briefs/D2-statement-design.md`), nothing frozen. Author: Sonnet design agent.
Inputs read: `CLAUDE.md`, `PLAN.md` §§5-6, `ERRATA.md` (R0-R3, AUTO-1), `review/M0-dlqg1-api.md`,
`review/plans/carriers.md` (§§1, 3 Q2/Q5/Q7, 4-6, Appendix A), `review/source-audit/S1.md`, `S2.md`, `S3.md`,
`review/audits/D1A.md`, the TeX of `Intro.tex`, `prelim.tex`, `Increments.tex`, `Finite.tex`, `Universality.tex`,
DLQG1 `WholeLineGlueLaw.lean`, `SkorokhodJ1WholeLineGlue.lean`, `BusemannConvergenceIdentified.lean`, Mathlib
`ProductMeasure`, `Independence/InfinitePi`, `BrownianMotion/Basic`, `ConvergenceInDistribution`.

**Carrier version used.** `review/plans/carriers.md` **original (Revision 1) as corrected by D1A §5**. At the time of
writing (2026-11-20, last check at the end of this task) no "Revision 2" section had landed at the top of
`carriers.md`; the carrier-dependent declarations below are therefore *stubs* (`sorry`-bodied, listed in §2.6) whose
names follow `carriers.md` §5 and whose representation follows D1A §5 (index-marked `v̄`, `Option` corners, size-0
case, simple arc). When Revision 2 lands the stub names must be re-aligned; every stub is listed in one table
(§2.6) for that purpose. See §7 for the final alignment check.

All Lean below is **verbatim from one module**, `Appendix A` (`lake env lean`, Lean v4.36.0-rc2, Mathlib `9d581dff`,
imports DLQG1 `DirectedDistances.Probability.WholeLineGlueLaw` and `DirectedDistances.DirectedPath.Distance`;
`autoImplicit` off). It elaborates with 0 errors; the only warnings are `declaration uses sorry` for the anchors
(whose proofs are future work) and for the carrier stubs. Section snippets are copies of declarations in that module.
Names are probe names in namespace `D2`; the production namespace is `DirectedUST.*` (DLQG1 has
`boltzmannLaw`/`boltzmannWeight` in `PlanarMap/FiniteBoltzmannMapLaw.lean`, under its own namespace; no clash
under `DirectedUST`, but do not `open DirectedDistances` in files that define ours).

## 1. Summary

1. **Everything driven by the one-sided walk lives on the canonical space** `(ℕ → Step, walkLaw)` with
   `walkLaw = Measure.infinitePi (fun _ => uniformStep)`; Mathlib gives the probability-measure instance and the
   iid-uniform coordinates (`iIndepFun_infinitePi`, `Measure.infinitePi_map_eval`), checked in the probe (§2.1). Couplings
   (Prop 7.2, Lemma 7.3) and the Brownian premise (Thm 1.12) are stated on **arbitrary** probability spaces; Lemmas
   4.5-4.7 (graph nodes) use the canonical space with shifts.
2. **Failure probabilities are always stated through the measure of the complement**, `μ.real {bad} ≤ …` or
   `(fun n => μ.real {bad n}) =O[atTop] (fun n => n^(-p))`. Mathlib measures are outer measures, so this is the
   strong form (it implies a measurable superset of the bad set with the same bound); a lower bound `P[good] ≥ 1-δ` is never
   stated on a possibly non-measurable event. Measurability companions are listed in §5.
3. **Thm 1.5** is one a.s. event on which `∃! X : ℤ → ℤ`, with the admissible sequences quantified inside; `x_k` is
   `Option`-valued so that the a.s. event also forces all `x_k` to exist. The Busemann function is then *defined*
   (`busemann`, choice on the existence event, junk `0` elsewhere) and Thms 1.7, 1.8 are stated about it.
4. **Thm 1.6** is `∃ μ`, `IsStrictStableUpwardLevyLaw (3/2) μ` ∧ `TendstoInDistribution` of the rescaled floor paths
   to `wholeLineGlueZero` applied to `μ ⊗ μ` (DLQG1's left-limit reversal). The Lévy predicate is **process-level** (independent
   stationary increments, scaling `X_t =d t^{2/3} X_1`, nondegenerate, mean zero, a.s. no downward jumps), not a
   characteristic-function shortcut; this is an author item (§6.B1).
5. **Thm 1.7** is four anchors (no shared witness; (1) is mutual independence of the ℤ-indexed family, S3-P1);
   **Thm 1.8** one joint anchor (same `c₂`); **Thms 1.10, 1.12**: `=O[atTop]`, the `(log n)^{-5}` at `n ≤ 1` is harmless
   eventually; **Thms 6.1, 6.2**: constants before `n` and `C`, `n ≥ 2`; **Thm 6.4** one joint anchor, one event
   (equivalent to two separate statements by monotonicity in `A`, §3.7).
6. **Lemma 2.18 is false for ℓ ≥ 1** (S2-F1, D1A-1). The Boltzmann law is *defined* directly (`boltzmannLaw`, weights
   `4^{-|w|}` on encoding walks whose map has counts `(ℓ,r,0,0)`). Two replacement anchors are proposed
   (§3.13): `lemma_2_18_corrected` (`0 < C_{ℓ,r} < ∞` for all `ℓ,r`, plus the printed identity for `ℓ = 0`) and
   `lemma_2_18_restricted` (the true statement for all `ℓ`: the law of `m_{τ-1}` given `E_{ℓ,r}` is the Boltzmann law
   restricted to first-passage walks, and `4 P[E_{ℓ,r}]` is its total mass).
7. **Lemma 2.19** is stated on the encoding walks of the two cut maps (AUTO-1, D1A-12) together with the
   determination clause "`m^L` determines `E^L`, `m^R` determines `E^R`", so it implies the paper's statement.
   **Prop 2.7** is `f3∘f2∘f1 = id` + `f2∘f1` lands in intrinsic Mullin maps of the right size + every intrinsic Mullin
   map is isomorphic to `f2 f1 f3` of itself.
8. **Prop 4.4**: independence of the two *sequences of finite sub-maps* `(gm_s^L)_s`, `(gm_s^R)_s` valued in a countable
   discrete type of isomorphism classes; this is the paper's own exhaustion (last step of its proof) and the local-limit σ-algebra.
9. **Prop 7.2**: one sequence of couplings (existential, packaged as `IsCouplingSeq`), then `∀ p > 0, ∃ c`; **Lemma 7.3**
   is a standalone anchor over *all* coupling sequences with the exponential-moment hypothesis (7.8) of the paper's proof
   (uniform `c₀(p, b₀, b₁)`), so it does not depend on Prop 7.2's existential witness.
10. Source-text repairs recorded for the errata ledger: Lemma 2.18 (false), L575 shift rule (black `c < a`), Lemma 7.3 /
   (7.13) indexes `j = i₁ = 0` (needs `bmt` on `[-1,0]`), Thm 2.2(3) root (S1-P1), `(log n)^{-5}` undefined at `n = 1`.

## 2. Probability carriers

### 2.1 Simple random walk: canonical space versus arbitrary `(Ω, P)`

```lean
noncomputable def walkLaw : Measure (ℕ → Step) := Measure.infinitePi fun _ => uniformStep
instance : IsProbabilityMeasure walkLaw := by unfold walkLaw; infer_instance
noncomputable def uniformStep : Measure Step := uniformOn (Set.univ : Set Step)
instance : IsProbabilityMeasure uniformStep :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
```
(`Step` is the inductive type of carriers.md Appendix A with a hand-written `Fintype` instance; `deriving Fintype`
fails inside `module` files, so the production file must write the instance by hand as in the probe.)
The probe also checks, with Mathlib only:

```lean
example : iIndepFun (fun (n : ℕ) (ω : ℕ → Step) => ω n) walkLaw :=
  iIndepFun_infinitePi (P := fun _ : ℕ => uniformStep) (X := fun _ x => x) (fun _ => measurable_id)
example (n : ℕ) : walkLaw.map (fun ω => ω n) = uniformStep := Measure.infinitePi_map_eval _ n
instance : IsProbabilityMeasure walkLaw := by unfold walkLaw; infer_instance
```
**Decision: canonical space for every theorem about one random map or one random walk** (Thms 1.5-1.8, 6.1, 6.4, Props
3.5, 4.4, 7.1 and the walk-level Lemmas 2.18, 2.19). Reasons: (i) these theorems are about laws; any `(Ω, P)` carrying an
iid uniform sequence `Z` gives `HasLaw Z walkLaw P` by `iIndepFun_iff_hasLaw_Pi_infinitePi`, so a transfer lemma
(mechanical, graph node) recovers the statement for every realisation; (ii) every random object is a deterministic
function of `ω`, which keeps `x_k`, `T_k`, `τ_k`, `η_k` as total functions (D1A-12); (iii) shifts `θ_n : (ℕ → Step) → (ℕ →
Step)` and stopping times are available for Lemmas 4.5-4.7 (`θ_n` is measure preserving by `infinitePi` invariance under
the coordinate shift, DLQG1's Hewitt-Savage `iid_sequence_hs_zero_one` applies to the iid excursions). **Arbitrary `(Ω, P)`**
is used exactly where the paper's statement is existential or about a given process: couplings (`IsCouplingSeq`, the
paper says "a sequence of couplings") and the Brownian premise (`IsTwoSidedPlanarBM L R P`).

### 2.2 Finite maps and their laws

* **Uniform Mullin map of size `n`** (Def 2.5 uniform law): the directed map `(m_{0,n}, E_{0,n})` of the prefix
  `prefixList ω n` under `walkLaw`. By Prop 2.7 (AUTO-1) this is the uniform law on isomorphism classes of intrinsic Mullin
  maps of size `n`; Thms 6.1, 6.4 are stated on the infinite space with the prefix, as the paper does (Finite.tex:
  "all the maps are coupled together and are encoded by the same one-sided infinite simple random walk").
  `Lemma 2.10` is stated on `uniformWalk n = Measure.pi (fun _ => uniformStep)`.
* **Directed UST map with `n` edges** (R1): `ustWalkLaw n = uniformOn {w : Fin (2n) → Step | IsQuadrantExcursion w}`;
  `uniformOn` is `cond count`, a probability measure iff the set is non-empty (`quadrantExcursion_nonempty`, §5).
* **Boltzmann Mullin map** (Def 2.17): a measure on `List Step` (discrete σ-algebra, `⊤`), §3.13.
* **Uniform meandric system** (Def 1.9): `NCMatching N` is the type
  `{U : Fin N → Fin N // involution ∧ no fixed point ∧ no crossing}` (the representation of
  `~/meander-sublinear-crossings/MeanderCrossings/Infrastructure/Matchings/Counting.lean`, `NoncrossingMatching`,
  read-only, not imported; Mathlib has no non-crossing matchings); `uniformMS n` is `uniformOn univ` on pairs
  (upper, lower); `msRel U V` is the orientation `i → j` iff `i < j` and (`j = i+1`, or an arc joins them).
* **Two-sided planar BM and the `√2`-mated-CRT map** (Def 1.11), §2.3.
* **Multigraph convention (D1A-10).** All directed graphs are turned into quivers by `relQuiver r`
  (arrow `a → b` iff `r a b`, Prop-valued). Multiplicities are invisible to `sdp`; the paper's multi-edges (Def 1.9, Def 1.11,
  `t*`) therefore change nothing. `sdpInd r n i j` is `sdp` in the induced map on `{1..n}` (`G_{0,n}`, `IMS_{0,n}`,
  `DM_{0,n}`), valued in `ℕ∞` (`⊤` for `i, j` outside `1..n`, never used).

```lean
/-- the quiver with one arrow `a → b` iff `r a b` -/
def relQuiver {V : Type} (r : V → V → Prop) : Quiver.{0} V := ⟨fun a b => PLift (r a b)⟩
/-- shortest directed distance in the directed graph with adjacency `r` -/
noncomputable def sdpRel {V : Type} (r : V → V → Prop) (a b : V) : ℕ∞ :=
  @DirectedDistances.sdp V (relQuiver r) a b
/-- vertices `{1,…,n} ⊂ ℤ` -/
abbrev Vert (n : ℕ) : Type := {k : ℤ // 1 ≤ k ∧ k ≤ n}
/-- induced submap on `{1..n}` of a directed graph on `ℤ` (`G_{0,n}` of the paper) -/
def indRel (r : ℤ → ℤ → Prop) (n : ℕ) : Vert n → Vert n → Prop := fun a b => r a.1 b.1
/-- `sdp` in the induced map `{1..n}` between integers `1 ≤ i ≤ n`, `1 ≤ j ≤ n`, as `ℝ≥0∞` -/
noncomputable def sdpInd (r : ℤ → ℤ → Prop) (n : ℕ) (i j : ℤ) : ℕ∞ :=
  if h : 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n then sdpRel (indRel r n) ⟨i, h.1, h.2.1⟩ ⟨j, h.2.2.1, h.2.2.2⟩ else ⊤
/-- induced submap on `{1..n}` of a directed graph on `ℤ` (`G_{0,n}` of the paper) -/
def indRel (r : ℤ → ℤ → Prop) (n : ℕ) : Vert n → Vert n → Prop := fun a b => r a.1 b.1
/-- `sdp` in the induced map `{1..n}` between integers `1 ≤ i ≤ n`, `1 ≤ j ≤ n`, as `ℝ≥0∞` -/
noncomputable def sdpInd (r : ℤ → ℤ → Prop) (n : ℕ) (i j : ℤ) : ℕ∞ :=
  if h : 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n then sdpRel (indRel r n) ⟨i, h.1, h.2.1⟩ ⟨j, h.2.2.1, h.2.2.2⟩ else ⊤
/-- `sdp` in the induced map `{1..n}` between integers `1 ≤ i ≤ n`, `1 ≤ j ≤ n`, as `ℝ≥0∞` -/
noncomputable def sdpInd (r : ℤ → ℤ → Prop) (n : ℕ) (i j : ℤ) : ℕ∞ :=
  if h : 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n then sdpRel (indRel r n) ⟨i, h.1, h.2.1⟩ ⟨j, h.2.2.1, h.2.2.2⟩ else ⊤
noncomputable abbrev sdpE {V : Type} [Quiver.{0} V] (a b : V) : ℝ≥0∞ := (DirectedDistances.sdp a b : ℕ∞)
```

### 2.3 Brownian premise and the existence statement making Thm 1.12 non-vacuous

Mathlib has `ProbabilityTheory.IsBrownianReal (X : ℝ≥0 → Ω → ℝ) (P)` (fdd = `projectiveFamily`, a.s. continuous paths,
no existence theorem). A bi-infinite one-dimensional Brownian motion with `B(0) = 0` is the pair of forward
`t ↦ B(t)` and backward `t ↦ B(-t)` Brownian motions, independent; the pair `(L,R)` of Def 1.11 is two such, independent.
The four paths are mutually independent as elements of `ℝ≥0 → ℝ` (product σ-algebra):

```lean
structure IsTwoSidedPlanarBM {Ω : Type*} [MeasurableSpace Ω] (L R : ℝ → Ω → ℝ) (P : Measure Ω) : Prop where
  brownian : ∀ (c s : Bool), IsBrownianReal
    (fun (t : ℝ≥0) ω => (if c then L else R) (if s then (t : ℝ) else -(t : ℝ)) ω) P
  indep : iIndepFun (fun (i : Bool × Bool) ω (t : ℝ≥0) =>
    (if i.1 then L else R) (if i.2 then (t : ℝ) else -(t : ℝ)) ω) P
```
(`L 0 = 0` holds a.s. because `IsBrownianReal` gives `B 0 = 0` a.s.). The edge relation of `G_{-∞,∞}` is (1.11) read
literally, with `sInf` of the image of the closed interval standing for `inf_{t ∈ [a,b]}`:

```lean
/-- the two-sided mated-CRT edge condition (1.11) for one path `B` -/
def matedCond (B : ℝ → ℝ) (i j : ℤ) : Prop :=
  max (sInf (B '' Set.Icc ((i : ℝ) - 1) i)) (sInf (B '' Set.Icc ((j : ℝ) - 1) j)) ≤
    sInf (B '' Set.Icc (i : ℝ) ((j : ℝ) - 1))
/-- orientation of `G_{-∞,∞}`: `i → j` iff `i < j` and (1.11) holds for `L` or for `R` -/
def matedRel (L R : ℝ → ℝ) (i j : ℤ) : Prop := i < j ∧ (matedCond L i j ∨ matedCond R i j)
/-- orientation of `G_{-∞,∞}`: `i → j` iff `i < j` and (1.11) holds for `L` or for `R` -/
def matedRel (L R : ℝ → ℝ) (i j : ℤ) : Prop := i < j ∧ (matedCond L i j ∨ matedCond R i j)
```
On the a.s. event that both paths are continuous each `sInf` is a minimum over a compact set; off that null event the
`sInf` is a junk value (this is the only role of "a.s." in the premise, see §5).
**Existence statement that makes Thm 1.12 non-vacuous** (R2, in-project): `exists_twoSidedPlanarBM` (§5), i.e. there is
a probability space carrying `L, R` with `IsTwoSidedPlanarBM L R P`. Thm 1.12 is `∀ (Ω, P, L, R), IsTwoSidedPlanarBM L R P → …`,
which, with that lemma, is exactly the paper's statement ("independent bi-infinite 1-D Brownian motions"): every
realisation satisfies the bound, and some realisation exists.

### 2.4 Convergence in law carrier (Thm 1.6)

`ProbabilityTheory`'s `TendstoInDistribution X l Z μ μ'` (Mathlib `MeasureTheory/Function/ConvergenceInDistribution`)
has the two `AEMeasurable` fields and the `Tendsto` of the pushforward probability measures: the measurability of the
rescaled Busemann path is therefore *part of the conclusion* (this is what DLQG1 builds by hand as
`aemeasurable_identifiedSDPScalingPath`). The value space is DLQG1's `WholeLineCadlag` with the local Skorokhod J1
topology (`wholeLineLocalMetricSpace`, Borel σ-algebra). Gluing two half-line paths into a whole-line path uses DLQG1's
`wholeLineGlueZero` (importable from `Probability.WholeLineGlueLaw`, 45 modules / 13.6k lines, inside UNION-B).

### 2.5 Directed distances

`DirectedDistances.sdp : V → V → ℕ∞` (DLQG1, `Quiver`-generic, `⊤` iff unreachable). Inequalities between `ℕ∞`-valued
distances and real bounds are written in `ℝ≥0∞`: `ENNReal.ofReal B ≤ (sdp a b : ℝ≥0∞)` and
`(sdp a b : ℝ≥0∞) ≤ ENNReal.ofReal B` (`sdpE`), so `⊤` is treated correctly (`⊤ ≥ B` true, `⊤ ≤ B` false) and the paper's
"`max sdp ≥ …`" is the existential statement over pairs (no `iSup` junk).

### 2.6 Carrier stubs used by the statements (to re-align with Revision 2)

| Stub (probe name) | Type | Carrier source | Used by |
|---|---|---|---|
| `FVtx ω`, `Quiver (FVtx ω)`, `xv ω k : Option (FVtx ω)` | vertices of `m_{0,∞}` (red vertices), orientation `E_{0,∞}`, `x_k` (`some` iff the vertex exists, D1A §5) | carriers.md Q7, §5 (`infinite maps`, `x k`) | Thm 1.5 |
| `MVtx xs`, `Quiver (MVtx xs)`, `MVtx.u xs i`, `MVtx.LV xs`, `MVtx.UV xs` | vertices of `m_{0,n}`, `E_{0,n}`, `u_i`, `V(m)`, `V̄(m)` (as vertex sets, not time sets) | Q2, Q3, §5 (`LV`,`UV`) | Thms 6.1, 6.2, 6.4, Prop 7.1 |
| `dmRel xs a b` | arrow `a* → b*` of the discrete mated map `DM_{0,n}` (dual cubic map of `t_n` minus external face), on integers `1..n` | Q8 (`matedMap`; (7.4)-(7.6) are lemmas) | Prop 7.1, 7.2 |
| `MData D`, `mullinMap xs : MData (MDart xs)`, `MData.IsMullin`, `MData.size`, `MData.encodingWalk` (`f3`), `MData.orient` (`E_m` as a set of darts), `MData.cnt{LL,UL,LR,UR}` | intrinsic data (verbatim `MData` of Appendix A of carriers.md) and its derived notions | Q2, Q3, §4; D1A-7, D1A-8 (`v̄` index, size-0, simple arc) | Prop 2.7, Lemmas 2.8, 2.10, 2.18, 2.19 |
| `MData.vIdx`, `MData.eIdx`, `MData.arcLen`, `MData.halfCount`, `unmarkedKey` | index of `v̄` along `ba`, rank of `ē`, `|ba|`, `H`, canonical walk of the unmarked class | D1A-7 | Lemma 2.10 |
| `geoLen`, `LDart`, `RDart`, `leftCutMap`, `rightCutMap`, `leftRestrictedOrient`, `rightRestrictedOrient` | `|P|`, cut maps of Def 2.15 with marks `x²`, `∅` (D1A-2), `E^L`, `E^R` as dart sets | §4(b), D1A-2 | Lemma 2.19 |
| `DMapClass`, `leftGeoSub ω s`, `rightGeoSub ω s` | countable discrete type of iso classes of finite directed maps with marked boundary path; `(gm_s^L,E_s^L)`, `(gm_s^R,E_s^R)` of the proof of Prop 4.4 (needs Def 4.1 incl. `k = 0`, D1A-3) | Q5, Q7 | Prop 4.4 |

(The probe replaces `DMapClass` by `ℕ` with discrete σ-algebra, only to elaborate; production needs the iso-class type.)
`MData` is `structure MData (D : Type)` as in carriers.md Appendix A (`tree : D → Bool`, `vbar : D`, `ebar : Option D`); D1A-7
asks for `vbar` to become an index along `ba` and for a size-0 case; none of the statements below mentions `vbar` or `ebar`
except Lemma 2.10 (through `vIdx`, `eIdx`) and `MData.Iso` (Prop 2.7), which must be adapted.

## 3. Anchors

Notation. "TeX" = `source/arxiv-2609.22514v1/*.tex`; "L" = `paper.txt` line. Each subsection: source text, proposed Lean (verbatim from
Appendix A), justification of binders and quantifier order, open readings.

### 3.1 Thm 1.5 (Busemann function exists; `Intro.tex` `thm:Busemann exists`, L436)

> *Almost surely, there exists a unique function `Bu : ℤ → ℤ` … such that `Bu(0)` is `0` and the following holds. Let `k,k' ∈ ℤ` and let `{w_j}_{j∈ℤ₊}` be
> an arbitrary sequence of distinct vertices of `M_{0,∞}` such that, for each `j`, each of `x_k` and `x_{k'}` can be joined to `w_j` by a directed path in
> `(M_{0,∞}, E_{0,∞})`. Then for each sufficiently large `j ∈ ℤ₊`, `Bu(k') − Bu(k) = sdp(x_{k'}, w_j) − sdp(x_k, w_j)`.*

```lean
/-- `x_k`, `k ∈ ℤ`, as a total function valued in `Option` (some iff the vertex exists) -/
def xv (ω : ℕ → Step) (k : ℤ) : Option (FVtx ω) := sorry

/-! ## Busemann function (Thm 1.5) -/
def IsBusemann (ω : ℕ → Step) (X : ℤ → ℤ) : Prop :=
  X 0 = 0 ∧ ∀ (k k' : ℤ) (a b : FVtx ω), xv ω k = some a → xv ω k' = some b →
    ∀ w : ℕ → FVtx ω, Function.Injective w →
      (∀ j, sdp a (w j) ≠ ⊤ ∧ sdp b (w j) ≠ ⊤) →
      ∃ J : ℕ, ∀ j ≥ J, X k' - X k = ((sdp b (w j)).toNat : ℤ) - ((sdp a (w j)).toNat : ℤ)
theorem thm_1_5 : ∀ᵐ ω ∂walkLaw, ∃! X : ℤ → ℤ, IsBusemann ω X := sorry
noncomputable def busemann (ω : ℕ → Step) : ℤ → ℤ :=
  if h : ∃! X : ℤ → ℤ, IsBusemann ω X then h.choose else fun _ => 0
noncomputable def busemannIncr (ω : ℕ → Step) (k : ℤ) : ℤ := busemann ω k - busemann ω (k - 1)
```
* **One a.s. event**; the sequence `(w_j)` is quantified inside `IsBusemann ω X` (for each realisation, all sequences), not a.s. per sequence (S1-Q5).
  `∃!` is over `X : ℤ → ℤ` with `X 0 = 0` built into `IsBusemann`.
* `xv ω k : Option (FVtx ω)`: the hypothesis "`x_k = a`" is `xv ω k = some a`. If some `x_k` did not exist the clause for that `k` would be void and
  `X k` would be unconstrained, so `∃!` would fail: the a.s. statement therefore *also* asserts that all `x_k` exist (this is the paper's
  implicit "`(2.27)` holds a.s.", S3 verdict; the existence of `x_k` for `k ≥ 1` needs `η_k < ∞`).
* "distinct" is `Function.Injective w`; "can be joined by a directed path" is `sdp … ≠ ⊤` (`sdp_eq_top_iff_not_reachable`); `.toNat` is faithful on finite distances.
  "for each sufficiently large `j`" is `∃ J, ∀ j ≥ J` with `J` depending on `(k,k',w)`, inside the `∀ w`.
* The existence of an admissible sequence is the paper's footnote (`x_{-K-j}`); it is not part of the statement (S3-P2: used inside the proof).
* `busemann ω` is `h.choose` when `∃! X, IsBusemann ω X` holds, else `0`; this is a *definition* (anchor of kind definition) and Thms 1.6-1.8 are about it.
  Off the a.s. event it is a junk constant; every consumer is an a.s. or law statement, so the junk never matters. `busemannIncr ω k = Bu(k) − Bu(k−1)`.
* **Open reading (none).** Measurability: see §5 (the a.s. formulation needs none; `aemeasurable_busemannIncr` is a companion).

### 3.2 Thm 1.6 (scaling limit; `thm:scaling limit`, L454)

> *Under the local Skorokhod topology on ℝ, as `k → ∞`, the re-scaled Busemann function `{k^{-2/3} Bu(⌊kt⌋)}_{t∈ℝ}` converges in law to a stochastic process `X`
> from ℝ to ℝ such that `X|_{[0,∞)}` and `X(−·)|_{[0,∞)}` are i.i.d. strictly stable mean zero 3/2-stable Lévy processes with only upward jumps.*
> (Remark in the paper: the law of `X` is specified only up to a deterministic positive multiplicative constant.)

```lean
/-- time-`t` value of a path on `[0,∞)`, `0` for `t < 0` (so a total function) -/
noncomputable def evalAt (t : ℝ) (x : CadlagLocalZero) : ℝ := x.1.1 ⟨max t 0, le_max_right _ _⟩
/-- `μ` is the law (on cadlag paths `[0,∞) → ℝ` started at `0`) of a strictly `α`-stable
Lévy process with mean zero and only upward jumps. -/
structure IsStrictStableUpwardLevyLaw (α : ℝ) (μ : Measure CadlagLocalZero) : Prop where
  isProb : IsProbabilityMeasure μ
  indepIncr : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t →
    iIndepFun (fun (j : Fin n) (x : CadlagLocalZero) => evalAt (t j.succ) x - evalAt (t j.castSucc) x) μ
  stationaryIncr : ∀ s h : ℝ, 0 ≤ s → 0 ≤ h →
    μ.map (fun x => evalAt (s + h) x - evalAt s x) = μ.map (evalAt h)
  strictlyStable : ∀ t : ℝ, 0 < t → μ.map (evalAt t) = μ.map (fun x => t ^ (1 / α) * evalAt 1 x)
  nondegenerate : μ {x | evalAt 1 x ≠ 0} ≠ 0
  meanZero : Integrable (evalAt 1) μ ∧ ∫ x, evalAt 1 x ∂μ = 0
  upwardJumps : ∀ᵐ x ∂μ, ∀ t : Set.Ici (0 : ℝ), Function.leftLim x.1.1 t ≤ x.1.1 t
/-- `k^{-2/3} X(⌊k t⌋)`, with `k` replaced by `k+1` so that it is positive. -/
noncomputable def scalingPath (X : ℤ → ℤ) (k : ℕ) : WholeLineCadlag :=
  ⟨fun t => (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * (X ⌊((k + 1 : ℕ) : ℝ) * t⌋ : ℝ),
    floorStep_isCadlag (fun j => (X j : ℝ)) _ ((k + 1 : ℕ) : ℝ) (by positivity)⟩
theorem thm_1_6 :
    ∃ μ : ProbabilityMeasure CadlagLocalZero,
      IsStrictStableUpwardLevyLaw (3 / 2) (μ : Measure CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : ℕ → Step) => scalingPath (busemann ω) k) atTop
        wholeLineGlueZero (fun _ => walkLaw)
        ((μ : Measure CadlagLocalZero).prod (μ : Measure CadlagLocalZero)) := sorry
```
* **Value space and topology.** `WholeLineCadlag` with DLQG1's local J1 topology; the rescaled path is cadlag by DLQG1's `floorStep_isCadlag`
  (importable). `scalingPath X k` uses `k+1` for `k`, so that the scale is positive for all `k : ℕ` (the limit `k → ∞` along `atTop` is unchanged;
  alternative: `ℕ+`-indexed, equivalent). `⌊(k+1)t⌋` is used for all `t ∈ ℝ`, also `t < 0` (S1-Q6), exactly as in the paper.
* **`X|_{[0,∞)}` and `X(−·)|_{[0,∞)}` i.i.d.** is `μ ⊗ μ` pushed by DLQG1's `wholeLineGlueZero`, whose value at `t < 0` is the *left limit* of the second path at `−t`
  (`SkorokhodJ1WholeLineGlue`: "left-limit negative-time ruling"; `reversedWindowValue`). This is the convention DLQG1 records: for a cadlag `X`, `s ↦ X(−s)` is left-continuous and its cadlag version is `s ↦ X((−s)−)`; `wholeLineGlueZero` reconstructs the whole-line path from the cadlag second half-path accordingly, and the rescaled floor path `F` is right-continuous so the comparison is with `F((−s)−)`. Because the pair `(X|_{[0,∞)}, X((−·)−)|_{[0,∞)})` has law `μ ⊗ μ` the statement says: independent, same law `μ`, both strictly stable etc.
* **`IsStrictStableUpwardLevyLaw α μ`** is a *process-level* definition on the Skorokhod space `CadlagLocalZero` (cadlag paths on `[0,∞)` with value `0` at `0`), so
  `μ` is the law of a Lévy process in the standard sense (standard definition, e.g. Sato, *Lévy processes and infinitely divisible distributions*, §§1, 13): `indepIncr` (independent increments over every finite partition from a `t ≥ 0`),
  `stationaryIncr` (`X_{s+h} − X_s =d X_h`), cadlag by the type; `strictlyStable`: `X_t =d t^{1/α} X_1` for all `t > 0` (for a Lévy process
  this is the standard definition of strict `α`-stability; for `α = 3/2` the scaling is `t^{2/3}`); `nondegenerate` (excludes the zero process, which satisfies all
  scaling identities); `meanZero` (integrable with zero mean; automatic for strictly `3/2`-stable but the paper states it); `upwardJumps`: a.s. for every `t`, the left limit
  at `t` is `≤ x(t)` (`Function.leftLim`), i.e. no negative jump. There is no characteristic function. The pair `strictlyStable ∧ upwardJumps ∧ nondegenerate` forces
  the spectrally positive `3/2`-stable family (a one-parameter family under the scale constant), so "the law of `X` only up to a constant" is represented by the
  existential over `μ`. The theorem asserts existence of the limit law: the Lévy process is *constructed* (as the limit), in particular the in-project proof must supply
  tightness and identification (DLQG1's `scaledPartialSumWindow_isTight_gt_one`, `tendsto_skewStable_processVector_law`, `tendsto_of_tight_of_fdd`,
  `tendsto_of_tendsto_finiteCutoffWindows`) and a no-negative-jump argument (DLQG1's is in a 1226-module closure and is re-proved, PLAN §3a).
  DLQG1 characterizes the half-line limit only by the partition characteristic function (`StablePartitionLaw`), which is *equivalent* but is not what the
  paper says; the equivalence (a Lévy process with that characteristic exponent is strictly stable) can be a graph node but is not part of this statement.
* **Quantifier order.** `∃ μ` first, then convergence along `atTop`; the paper does not fix the constant, so `μ` is chosen by the theorem.
* **Open (author, §6.B1).** Whether the predicate may include `meanZero` (redundant), and whether the `t^{1/α} X_1` marginal formulation of strict stability is
  accepted instead of process-level scaling `(c^{-1/α} X_{ct})_t =d (X_t)_t` (the two are equivalent for Lévy processes; the marginal version avoids
  re-parametrising cadlag paths).

### 3.3 Thm 1.7 (properties of the Busemann function; `thm:properties of Busemann`, L464-491): four anchors

> *(1) The increments `{Bu(k) − Bu(k−1)}_{k∈ℤ}` are independent. (2) The increments for `k ≥ 1` have the same distribution, and the increments for `k ≤ 0` have the same
> distribution. (3) There is a positive constant `c₁` such that `P[Bu(1) − Bu(0) ≤ −x] ≤ exp(−c₁ x)` for all `x ∈ ℝ₊`. (4) `Bu(k) − Bu(k−1) ≤ 1` for all `k ∈ ℤ_{≤0}`.*

```lean
/-- `x_k`, `k ∈ ℤ`, as a total function valued in `Option` (some iff the vertex exists) -/
def xv (ω : ℕ → Step) (k : ℤ) : Option (FVtx ω) := sorry

/-! ## Busemann function (Thm 1.5) -/
def IsBusemann (ω : ℕ → Step) (X : ℤ → ℤ) : Prop :=
  X 0 = 0 ∧ ∀ (k k' : ℤ) (a b : FVtx ω), xv ω k = some a → xv ω k' = some b →
    ∀ w : ℕ → FVtx ω, Function.Injective w →
      (∀ j, sdp a (w j) ≠ ⊤ ∧ sdp b (w j) ≠ ⊤) →
      ∃ J : ℕ, ∀ j ≥ J, X k' - X k = ((sdp b (w j)).toNat : ℤ) - ((sdp a (w j)).toNat : ℤ)

theorem thm_1_5 : ∀ᵐ ω ∂walkLaw, ∃! X : ℤ → ℤ, IsBusemann ω X := sorry

open Classical in
noncomputable def busemann (ω : ℕ → Step) : ℤ → ℤ :=
  if h : ∃! X : ℤ → ℤ, IsBusemann ω X then h.choose else fun _ => 0

noncomputable def busemannIncr (ω : ℕ → Step) (k : ℤ) : ℤ := busemann ω k - busemann ω (k - 1)

/-! ## Thm 1.7 -/
theorem thm_1_7_1 : iIndepFun (fun (k : ℤ) (ω : ℕ → Step) => busemannIncr ω k) walkLaw := sorry
theorem thm_1_7_2 :
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ω => busemannIncr ω k) (fun ω => busemannIncr ω 1) walkLaw walkLaw) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ω => busemannIncr ω k) (fun ω => busemannIncr ω 0) walkLaw walkLaw) := sorry
theorem thm_1_7_3 : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x →
    walkLaw.real {ω | (busemannIncr ω 1 : ℝ) ≤ -x} ≤ Real.exp (-(c * x)) := sorry
theorem thm_1_7_4 : ∀ᵐ ω ∂walkLaw, ∀ k : ℤ, k ≤ 0 → busemannIncr ω k ≤ 1 := sorry
theorem thm_1_7_2 :
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ω => busemannIncr ω k) (fun ω => busemannIncr ω 1) walkLaw walkLaw) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ω => busemannIncr ω k) (fun ω => busemannIncr ω 0) walkLaw walkLaw) := sorry
theorem thm_1_7_3 : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x →
    walkLaw.real {ω | (busemannIncr ω 1 : ℝ) ≤ -x} ≤ Real.exp (-(c * x)) := sorry
theorem thm_1_7_4 : ∀ᵐ ω ∂walkLaw, ∀ k : ℤ, k ≤ 0 → busemannIncr ω k ≤ 1 := sorry
theorem thm_1_7_3 : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x →
    walkLaw.real {ω | (busemannIncr ω 1 : ℝ) ≤ -x} ≤ Real.exp (-(c * x)) := sorry
theorem thm_1_7_4 : ∀ᵐ ω ∂walkLaw, ∀ k : ℤ, k ≤ 0 → busemannIncr ω k ≤ 1 := sorry
theorem thm_1_7_4 : ∀ᵐ ω ∂walkLaw, ∀ k : ℤ, k ≤ 0 → busemannIncr ω k ≤ 1 := sorry
```
* **(1) independence of a ℤ-indexed family** is `iIndepFun` (mutual independence of all finite subfamilies), not pairwise independence and not the splitting
  independence "`(D_j)_{j≤k} ⟂ (D_j)_{j>k}`" that the paper's proof delivers (S3-P1); mutual independence follows (3-line argument, S3) and is the standard meaning of
  "independent increments"; the statement is therefore stronger than what the printed proof states and equal to what the theorem says. Codomain `ℤ` with the discrete
  σ-algebra, so `iIndepFun` needs only the sets `{D_k = m}`.
* **(2)** `IdentDistrib f g μ ν` (Mathlib) includes the `AEMeasurable` fields, so measurability is asserted. "Have the same distribution" for `k ≥ 1` is expressed against the
  representative `k = 1`; for `k ≤ 0` against `k = 0`. The two claims are one conjunction: no shared witness, but the paper states them as one item.
* **(3)** `∃ c₁ > 0` *before* `x` (so uniform in `x`); `x ∈ ℝ₊` is `0 ≤ x` (for `x = 0` the bound is `P ≤ 1`, harmless; the strict-positive reading is implied). `.real` of a set
  is the outer-measure form, the strong direction for an upper bound.
* **(4)** a.s. (`∀ᵐ`) rather than surely: the Busemann function is itself only an a.s. object (Thm 1.5), and our `busemann` is a junk constant off the existence event.
  (S3: the inequality is deterministic once `Bu` exists, so "surely on the existence event" is a corollary; the a.s. form is the literal one.)
* **Open (none).**

### 3.4 Thm 1.8 (tail; `thm:tail estimate`, L495): one joint anchor

> *Both `Bu(1) − Bu(0)` and `Bu(0) − Bu(−1)` have mean 0. In addition, there is a positive constant `c₂` such that as `x → ∞`,
> `P[Bu(1) − Bu(0) ≥ x] = c₂ x^{-3/2} + o(x^{-3/2})` and `P[Bu(0) − Bu(−1) ≤ −x] = c₂ x^{-3/2} + o(x^{-3/2})`.*

```lean
/-- `x_k`, `k ∈ ℤ`, as a total function valued in `Option` (some iff the vertex exists) -/
def xv (ω : ℕ → Step) (k : ℤ) : Option (FVtx ω) := sorry

/-! ## Busemann function (Thm 1.5) -/
def IsBusemann (ω : ℕ → Step) (X : ℤ → ℤ) : Prop :=
  X 0 = 0 ∧ ∀ (k k' : ℤ) (a b : FVtx ω), xv ω k = some a → xv ω k' = some b →
    ∀ w : ℕ → FVtx ω, Function.Injective w →
      (∀ j, sdp a (w j) ≠ ⊤ ∧ sdp b (w j) ≠ ⊤) →
      ∃ J : ℕ, ∀ j ≥ J, X k' - X k = ((sdp b (w j)).toNat : ℤ) - ((sdp a (w j)).toNat : ℤ)

theorem thm_1_5 : ∀ᵐ ω ∂walkLaw, ∃! X : ℤ → ℤ, IsBusemann ω X := sorry

open Classical in
noncomputable def busemann (ω : ℕ → Step) : ℤ → ℤ :=
  if h : ∃! X : ℤ → ℤ, IsBusemann ω X then h.choose else fun _ => 0

noncomputable def busemannIncr (ω : ℕ → Step) (k : ℤ) : ℤ := busemann ω k - busemann ω (k - 1)

/-! ## Thm 1.7 -/
theorem thm_1_7_1 : iIndepFun (fun (k : ℤ) (ω : ℕ → Step) => busemannIncr ω k) walkLaw := sorry
theorem thm_1_7_2 :
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ω => busemannIncr ω k) (fun ω => busemannIncr ω 1) walkLaw walkLaw) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ω => busemannIncr ω k) (fun ω => busemannIncr ω 0) walkLaw walkLaw) := sorry
theorem thm_1_7_3 : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x →
    walkLaw.real {ω | (busemannIncr ω 1 : ℝ) ≤ -x} ≤ Real.exp (-(c * x)) := sorry
theorem thm_1_7_4 : ∀ᵐ ω ∂walkLaw, ∀ k : ℤ, k ≤ 0 → busemannIncr ω k ≤ 1 := sorry

/-! ## Thm 1.8 -/
theorem thm_1_8 :
    (Integrable (fun ω => (busemannIncr ω 1 : ℝ)) walkLaw ∧ ∫ ω, (busemannIncr ω 1 : ℝ) ∂walkLaw = 0) ∧
    (Integrable (fun ω => (busemannIncr ω 0 : ℝ)) walkLaw ∧ ∫ ω, (busemannIncr ω 0 : ℝ) ∂walkLaw = 0) ∧
    ∃ c : ℝ, 0 < c ∧
      ((fun x : ℝ => walkLaw.real {ω | x ≤ (busemannIncr ω 1 : ℝ)} - c * x ^ (-(3/2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3/2 : ℝ))) ∧
      ((fun x : ℝ => walkLaw.real {ω | (busemannIncr ω 0 : ℝ) ≤ -x} - c * x ^ (-(3/2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3/2 : ℝ))) := sorry
```
* One anchor, one `c₂`: `∃ c` sits outside both `=o[atTop]` clauses (the same constant for the positive and the negative tail, as printed);
  "both have mean 0" includes finiteness of the mean (`Integrable`), as the Tauberian input requires. `x → ∞` is `atTop` on `ℝ`; `x^{-3/2}` is `Real.rpow`.
  The splitting into (mean) and (tails) would be a split *with* a shared witness only for the two tails, so no split is proposed.

### 3.5 Prop 3.5 (infinitely many simultaneous running minimum times; `prop:infinitely many cone time`, L2053)

> *Definition 3.3: `S = {n ∈ ℤ₊ : L(n) = min_{0≤j≤n} L(j) and R(n) = min_{0≤j≤n} R(j)}`. Prop 3.5: almost surely `#S = ∞`.*

```lean
/-- Def 3.3: simultaneous running minimum times -/
def simRunMinTimes (ω : ℕ → Step) : Set ℕ :=
  {n | 1 ≤ n ∧ (∀ j ≤ n, walkL ω n ≤ walkL ω j) ∧ (∀ j ≤ n, walkR ω n ≤ walkR ω j)}
/-- Prop 3.5 -/
theorem prop_3_5 : ∀ᵐ ω ∂walkLaw, (simRunMinTimes ω).Infinite := sorry
```
Pure walk statement on the canonical space; `ℤ₊ = {n ≥ 1}` is `1 ≤ n` (S3: `0 ∉ S`). `L(n) = min` is `L n ≤ L j` for all `j ≤ n` (equivalent, avoids a `Finset.inf'`).
No carrier dependence. (PLAN I3: the Denisov-Wachtel citation is replaced by a direct ballot proof, S3.)

### 3.6 Thms 6.1, 6.2 (uniform upper bounds; `thm:uniform upper bound Mullin map`, L3626; `thm:uniform upper bound ust`, L3809)

> *6.1: There exist positive constants `c_ba, c_rta` such that for all `n ≥ 2` and `C > 0`, for the directed uniform Mullin map `(m_{0,n}, E_{0,n})` of size `n`:
> `P[max_{0≤i≤j≤n} sdp_{m_{0,n}}(u_i, u_j) ≥ C n^{1/3} (log n)²] ≤ c_ba exp(−c_rta C^{3/4})`.
> 6.2: There exist positive constants `c_b, c_rt` such that for every `n ≥ 2`, for a directed UST map `(M_n, E_{M_n})` with `n` edges,
> `P[max_{x,x'∈V(M_n)} sdp_{M_n}(x,x') ≥ C n^{1/3} (log n)²] ≤ c_b exp(−c_rt C^{3/4})` for all `C > 0`.*

```lean
/-- `max_{0≤i≤j≤n} sdp(u_i,u_j) ≥ x`, as an existence statement -/
def BigDist (xs : List Step) (x : ℝ) : Prop :=
  ∃ i j : ℕ, i ≤ j ∧ j ≤ xs.length ∧ ENNReal.ofReal x ≤ sdpE (MVtx.u xs i) (MVtx.u xs j)
/-- Thm 6.1 -/
theorem thm_6_1 : ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧ ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C →
    walkLaw.real {ω | BigDist (prefixList ω n) (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2)} ≤
      c₃ * Real.exp (-(c₄ * C ^ (3 / 4 : ℝ))) := sorry
/-- quadrant excursions of length `2n`: both coordinates `≥ 0`, ending at `(0,0)` -/
def IsQuadrantExcursion {m : ℕ} (w : Fin m → Step) : Prop :=
  (∀ k : ℕ, k ≤ m → 0 ≤ (walkPos (fun i => if h : i < m then w ⟨i, h⟩ else default) k).1 ∧
      0 ≤ (walkPos (fun i => if h : i < m then w ⟨i, h⟩ else default) k).2) ∧
  walkPos (fun i => if h : i < m then w ⟨i, h⟩ else default) m = (0, 0)
/-- law of the directed UST map with `n` edges: uniform quadrant excursion of length `2n` (R1) -/
noncomputable def ustWalkLaw (n : ℕ) : Measure (Fin (2 * n) → Step) :=
  uniformOn {w | IsQuadrantExcursion w}
/-- Thm 6.2 -/
theorem thm_6_2 : ∃ c₅ c₆ : ℝ, 0 < c₅ ∧ 0 < c₆ ∧ ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C →
    (ustWalkLaw n).real {w | ∃ x y : MVtx (List.ofFn w),
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) ≤ sdpE x y} ≤
      c₅ * Real.exp (-(c₆ * C ^ (3 / 4 : ℝ))) := sorry
```
* Quantifier order exactly as printed: constants `∃ c₃ c₄ > 0` (called `c_ba, c_rta`; `c₅, c₆` for 6.2) first, then `∀ n ≥ 2`, `∀ C > 0`; `n ≥ 2` so that `(log n)²` is meaningful
  (`log 1 = 0` would make the event `0 ≥ 0`-trivial and is excluded by the paper). The statements are *not* `O_n` statements.
* The "max ≥ x" event is `∃ i ≤ j ≤ n, ofReal x ≤ sdp`. For 6.1 the maximum ranges over time pairs `(i, j)`, `u_i = MVtx.u xs i`.
* **UST law.** R1: the directed UST map with `n` edges is the Mullin map of a uniform quadrant excursion of length `2n`; `IsQuadrantExcursion w` (both coordinates `≥ 0` at all times,
  ends at `(0,0)`) and the law is `uniformOn` of that finite set. Vertices of `M_n` are all vertices of `MVtx (List.ofFn w)` (`ba` trivial and no half edges for excursions,
  S1). Non-vacuity: `quadrantExcursion_nonempty` (`(e1 n1)^n`-type excursions exist for every `n`; the count is `C_n C_{n+1}`, S1).
* The orientation of the ST map `(M_n, E_{M_n})` of Def 1.2 and the Mullin orientation `E_{0,2n}` coincide by R1 (S1-Q3: convention differences are absorbed by the uniform choice of marked edge).
* **Open (none).** The `C^{3/4}` is `Real.rpow` with exponent `3/4`.

### 3.7 Thm 6.4 (up-to-constant bounds; `thm:constant upper and lower bound Mullin map`, L3898): one joint anchor

> *For each `δ ∈ (0,1)`, there exists `A = A(δ) > 1` such that for each sufficiently large `n ≥ N(δ)`, the following holds with probability at least `1 − δ` for the directed uniform
> Mullin map `(m_{0,n}, E_{0,n})`: (1) for every vertex `u_i ∈ V(m_{0,n})` there exists a vertex `u_j ∈ V̄(m_{0,n})` with `sdp(u_i,u_j) ≤ A n^{1/3}`;
> (2) there exists `u_i ∈ V(m_{0,n})` with `sdp(u_0, u_i) ≥ A^{-1} n^{1/3}`.*

```lean
/-- Thm 6.4 (joint) -/
theorem thm_6_4 : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ A : ℝ, 1 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    walkLaw.real {ω | ¬ (
      (∀ v ∈ MVtx.LV (prefixList ω n), ∃ w ∈ MVtx.UV (prefixList ω n),
          sdpE v w ≤ ENNReal.ofReal (A * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∃ v ∈ MVtx.LV (prefixList ω n),
          ENNReal.ofReal (A⁻¹ * (n : ℝ) ^ (1 / 3 : ℝ)) ≤ sdpE (MVtx.u (prefixList ω n) 0) v))} ≤ δ := sorry
```
* **One event or two?** Printed: "the following holds with probability ≥ `1−δ`: (1) …; (2) …", read as the single event `(1) ∧ (2)`. The paper proves (1) and (2) separately
  (each "stochastically bounded"); the joint reading is equivalent to the separate reading up to renaming `δ`, because both bounds weaken as `A` grows: applying the separate
  statements with `δ/2`, taking the larger `A` and `N`, gives the joint one with `δ`. The joint reading is the stronger-looking and the one proposed (PLAN §6: one joint anchor,
  shared `A(δ)`, `N(δ)`). Conversely separate statements follow from the joint one with the same `δ`.
* `∀ δ ∈ (0,1)`, `∃ A > 1`, `∃ N`, `∀ n ≥ N`: failure probability `≤ δ` (so `P[good] ≥ 1 − δ`), stated through the measure of the complement. `A` and `N` depend on `δ` only.
* "vertex `u_i ∈ V(m)`" quantifies over **vertices** of the map belonging to `V(m)` (`v ∈ MVtx.LV xs`), not over time indices (different `i` may give the same vertex); likewise
  for `V̄(m)`. In (2) `u_0` is `MVtx.u xs 0` (apex of `C¹`).

### 3.8 Prop 7.1 (Mullin map versus discrete mated map; `prop:comparison Mullin cell and cubic map`, L4242)

> *For every `p ≥ 0` there exists a constant `c_pd = c_pd(p)` such that with probability `1 − O_n(n^{-p})` as `n → ∞`, `sdp_{DM_{0,n}}(i*, j*) ≥ sdp_{m_{0,n}}(u_i, u_j)` for all `1 ≤ i < j ≤ n`, and
> `sdp_{DM_{0,n}}(1*, n*) ≤ c_pd log n · (sdp_{m_{0,n}}(u_0, u_n) + 1)`.*

```lean
/-- Prop 7.1 -/
theorem prop_7_1 (p : ℝ) (hp : 0 ≤ p) : ∃ c : ℝ, 0 < c ∧
    (fun n : ℕ => walkLaw.real {ω | ¬ (
      (∀ a b : ℕ, 1 ≤ a → a < b → b ≤ n →
        sdpE (MVtx.u (prefixList ω n) a) (MVtx.u (prefixList ω n) b) ≤
          (sdpInd (dmRel (prefixList ω n)) n a b : ℝ≥0∞)) ∧
      ((sdpInd (dmRel (prefixList ω n)) n 1 n : ℝ≥0∞) ≤
        ENNReal.ofReal (c * Real.log n) *
          (sdpE (MVtx.u (prefixList ω n) 0) (MVtx.u (prefixList ω n) n) + 1)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := sorry
```
* `∀ p ≥ 0, ∃ c > 0` before the `O`; the two inequalities form one event (`≤`/`≥` in `ℝ≥0∞`, `⊤` consistent). `=O[atTop]` of the failure probability (the printed
  "`1 − O_n(n^{-p})`"; `O_n` means `f/g` bounded as `n → ∞`, so only large `n` matter and `log 0`, `log 1` are irrelevant).
* `DM_{0,n}` is the *induced* map on `{1*,…,n*}` (`sdpInd (dmRel xs) n`), `dmRel` a carrier stub (dual cubic map; (7.4)-(7.6) are lemmas, D1A-10 multigraph).

### 3.9 Prop 7.2 (couplings; `prop:comparison cubic map and other model`, L4506)

> *There is a sequence of couplings labeled by `n ∈ ℤ₊`, where the `n`-th coupling is a coupling of `Z|_{[0,n]}`, `Z̃|_{[0,n]}`, `B|_{[0,n]}`, such that: for each `p > 0` there is a constant
> `c_du = c_du(p) > 0` such that, with probability `1 − O_n(n^{-p})`, for all `1 ≤ i < j ≤ n`:
> `c_du^{-1}(log n)^{-3} sdp_{DM_{0,n}}(i*,j*) ≤ sdp_{IMS_{0,n}}(i,j) ≤ c_du (log n)^3 sdp_{DM_{0,n}}(i*,j*)` and the same with `G_{0,n}` in place of `IMS_{0,n}`.*

```lean
/-- `IsBrownianReal` restricted to the time window `[0,T]` -/
structure IsBrownianRealOn {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  hasLaw : ∀ I : Finset ℝ≥0, (∀ t ∈ I, t ≤ T) →
    HasLaw (fun ω => I.restrict (B · ω)) (BrownianReal.projectiveFamily I) P
  cont : ∀ᵐ ω ∂P, ContinuousOn (B · ω) {t | t ≤ T}
/-- A sequence of couplings of `Z|[0,n]` (SRW on `ℤ²`), `Z̃|[0,n]` (pair of independent SRWs on `ℤ`) and
`B|[0,n]` (planar BM). -/
structure IsCouplingSeq {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool)
    (L R : ∀ n, ℝ≥0 → Ω n → ℝ) : Prop where
  prob : ∀ n, IsProbabilityMeasure (P n)
  hZ : ∀ n, HasLaw (Z n) (Measure.pi fun _ : Fin n => uniformStep) (P n)
  hS : ∀ n, HasLaw (S n) (Measure.pi fun _ : Fin n => uniformBB) (P n)
  hL : ∀ n : ℕ, IsBrownianRealOn (n : ℝ≥0) (L n) (P n)
  hR : ∀ n : ℕ, IsBrownianRealOn (n : ℝ≥0) (R n) (P n)
  hLR : ∀ n, IndepFun (fun ω t => L n t ω) (fun ω t => R n t ω) (P n)
def msPos {n : ℕ} (s : Fin n → Bool × Bool) (k : ℕ) : ℤ × ℤ :=
  (∑ j : Fin n with j.val < k, sgn (s j).1, ∑ j : Fin n with j.val < k, sgn (s j).2)
/-- (7.7): edge `i → j` of `IMS` for two integer-time paths `A`, `B` -/
def imsCond (A : ℕ → ℤ) (i j : ℤ) : Prop :=
  A (i - 1).toNat = A j.toNat ∧ ∀ k : ℤ, i ≤ k → k ≤ j - 1 → A j.toNat < A k.toNat
def imsRel (A B : ℕ → ℤ) (i j : ℤ) : Prop :=
  i < j ∧ (j = i + 1 ∨ imsCond A i j ∨ imsCond B i j)
def imsRel (A B : ℕ → ℤ) (i j : ℤ) : Prop :=
  i < j ∧ (j = i + 1 ∨ imsCond A i j ∨ imsCond B i j)
/-- the event of (7.8) at `(n, i, j)` -/
noncomputable def CompEvent (n : ℕ) (c : ℝ) (z : Fin n → Step) (s : Fin n → Bool × Bool) (bl br : ℝ≥0 → ℝ) : Prop :=
  ∀ i j : ℤ, 1 ≤ i → i < j → j ≤ n →
    ((ENNReal.ofReal (c⁻¹ * ((Real.log n) ^ 3)⁻¹) * (sdpInd (dmRel (List.ofFn z)) n i j : ℝ≥0∞) ≤
        (sdpInd (imsRel (fun k => (msPos s k).1) (fun k => (msPos s k).2)) n i j : ℝ≥0∞) ∧
      (sdpInd (imsRel (fun k => (msPos s k).1) (fun k => (msPos s k).2)) n i j : ℝ≥0∞) ≤
        ENNReal.ofReal (c * (Real.log n) ^ 3) * (sdpInd (dmRel (List.ofFn z)) n i j : ℝ≥0∞)) ∧
     (ENNReal.ofReal (c⁻¹ * ((Real.log n) ^ 3)⁻¹) * (sdpInd (dmRel (List.ofFn z)) n i j : ℝ≥0∞) ≤
        (sdpInd (matedRel (fun t => bl t.toNNReal) (fun t => br t.toNNReal)) n i j : ℝ≥0∞) ∧
      (sdpInd (matedRel (fun t => bl t.toNNReal) (fun t => br t.toNNReal)) n i j : ℝ≥0∞) ≤
        ENNReal.ofReal (c * (Real.log n) ^ 3) * (sdpInd (dmRel (List.ofFn z)) n i j : ℝ≥0∞)))
where dmRelW (z : Fin n → Step) := dmRel (List.ofFn z)
/-- Prop 7.2 -/
theorem prop_7_2 :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool) (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      IsCouplingSeq P Z S L R ∧
      ∀ p : ℝ, 0 < p → ∃ c : ℝ, 0 < c ∧
        (fun n : ℕ => (P n).real {ω | ¬ CompEvent n c (Z n ω) (S n ω) (L n · ω) (R n · ω)})
          =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := sorry
```
* **"A coupling of `Z|[0,n]`, `Z̃|[0,n]`, `B|[0,n]`"** is a probability space `(Ω n, P n)` carrying `Z n : Ω n → (Fin n → Step)` (the steps of the 2-D SRW `Z`), `S n : Ω n → (Fin n → Bool × Bool)`
  (the `±1` steps of the pair `Z̃` of independent SRWs on ℤ) and the two Brownian coordinates `L n, R n : ℝ≥0 → Ω n → ℝ`; the marginal laws are `HasLaw (Z n) (Measure.pi uniformStep)`,
  `HasLaw (S n) (Measure.pi uniformBB)` and `IsBrownianRealOn n (L n)`, `IsBrownianRealOn n (R n)`, `IndepFun (L n) (R n)`. `IsBrownianRealOn T B P` is `IsBrownianReal` restricted
  to the window `[0,T]` (fdd on finite subsets of `[0,T]` equal `projectiveFamily`, a.s. continuity on `[0,T]`), which is precisely "`B|_{[0,n]}` has the law of a planar BM restricted to `[0,n]`"
  and is implied by (and, by extension with an independent BM after time `n`, equivalent to) the full-time `IsBrownianReal`. The coupling is **not** required to be an independent product.
* **Quantifier order** (the paper's): the sequence of couplings is chosen *first* (`∃ Ω P Z S L R, IsCouplingSeq ∧ …`), *then* `∀ p > 0, ∃ c_du > 0`, then the `=O[atTop]` bound
  (which hides a constant `C(p)` and a threshold `N(p)`, as the printed `O_n`). The coupling does not depend on `p`.
* The event (`CompEvent`): for all `1 ≤ i < j ≤ n` both double inequalities, in `ℝ≥0∞` with the multipliers `ofReal(c^{-1} (log n)^{-3})` and `ofReal(c (log n)^3)`; `IMS_{0,n}` and
  `G_{0,n}` are the maps induced on `{1..n}` from the infinite maps: `imsRel` is (7.7) (with the segment edges `j = i+1`), `matedRel` is (1.11); `DM` is `dmRel (List.ofFn (Z n ω))`.
* **Open reading (obvious).** "`B|_{[0,n]}`" as a path on the window rather than a process on `ℝ≥0` (first bullet).

### 3.10 Lemma 7.3 (`lem:En on walks with high probability` = [GHS20, Lemma 2.2]; L4579): standalone anchor

> *For each `p > 0`, if the constant `c_en` is chosen sufficiently large in a manner depending only on `p`, then `P_n[E^n] = 1 − O_n(n^{-p})`.*
> (`E^n = E^n(c_en)` is defined in the proof of Prop 7.2 by conditions (1)-(3) (7.9)-(7.13); `P_n` is the `n`-th coupling of that proof, constructed from
> the strong coupling theorem [Zai98, Thm 1.3] so that `E^n[exp(b₀ max_j |√2 Z(j) − B(j)|)]` and the same with `Z̃` are `O_n(n^{b₁})` (7.8).)

```lean
/-- the event `E^n(c)` of (7.9)-(7.13) (Lemma 7.3); `j` below ranges over `j ≥ 1` (see open question) -/
noncomputable def eucl (a b : ℝ × ℝ) : ℝ := Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)
def Cond3 (n : ℕ) (c : ℝ) (b : ℝ≥0 → ℝ) : Prop :=
  ∀ i₁ i₂ : ℕ, i₁ < i₂ → i₂ ≤ n →
    (∀ t : ℝ≥0, (i₁ : ℝ) ≤ t → (t : ℝ) ≤ i₂ → -(6 * c * Real.log n) ≤ b t - b i₁) →
    |b i₂ - b i₁| ≤ 6 * c * Real.log n →
    (((Finset.Icc i₁ i₂).filter (fun j : ℕ => 1 ≤ j ∧
        sInf ((fun t : ℝ≥0 => b t - b i₁) '' {t | (j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j}) ≤ 7 * c * Real.log n)).card : ℝ)
      ≤ c ^ 3 * (Real.log n) ^ 3
def GoodEvent (n : ℕ) (c : ℝ) (z : Fin n → Step) (s : Fin n → Bool × Bool) (bl br : ℝ≥0 → ℝ) : Prop :=
  (∀ j : ℕ, j ≤ n →
      eucl (Real.sqrt 2 * (walkL (stepSeq z) j), Real.sqrt 2 * (walkR (stepSeq z) j)) (bl j, br j) ≤ c / 10 * Real.log n ∧
      eucl (((msPos s j).1 : ℝ), ((msPos s j).2 : ℝ)) (bl j, br j) ≤ c / 10 * Real.log n) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ u v : ℝ≥0, (i : ℝ) - 1 ≤ u → (u : ℝ) ≤ i → (i : ℝ) - 1 ≤ v → (v : ℝ) ≤ i →
      eucl (bl u, br u) (bl v, br v) ≤ Real.log n) ∧
  Cond3 n c bl ∧ Cond3 n c br
/-- exponential moment (7.8) of a coupling sequence -/
def KMTMoment {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool)
    (L R : ∀ n, ℝ≥0 → Ω n → ℝ) (b₀ b₁ : ℝ) : Prop :=
  (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
      eucl (Real.sqrt 2 * (walkL (stepSeq (Z n ω)) j), Real.sqrt 2 * (walkR (stepSeq (Z n ω)) j))
        (L n j ω, R n j ω))) ∂(P n) ≤ ENNReal.ofReal (C * (n : ℝ) ^ b₁)) ∧
  (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
      eucl (((msPos (S n ω) j).1 : ℝ), ((msPos (S n ω) j).2 : ℝ)) (L n j ω, R n j ω))) ∂(P n)
        ≤ ENNReal.ofReal (C * (n : ℝ) ^ b₁))
/-- Lemma 7.3 ([GHS20, Lemma 2.2]) -/
theorem lemma_7_3 (b₀ b₁ : ℝ) (hb₀ : 0 < b₀) (p : ℝ) (hp : 0 < p) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool) (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      IsCouplingSeq P Z S L R → KMTMoment P Z S L R b₀ b₁ →
      ∀ c : ℝ, c₀ ≤ c →
        (fun n : ℕ => (P n).real {ω | ¬ GoodEvent n c (Z n ω) (S n ω) (L n · ω) (R n · ω)})
          =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := sorry
```
* **Anchor, not a graph node.** The lemma refers to "the coupling of Prop 7.2's proof", but its *only* use of the coupling is the exponential-moment property (7.8), a stated premise of
  the paper's proof. Stated as: for given `b₀ > 0`, `b₁` and `p > 0` there is `c₀ > 0` (depending on `p, b₀, b₁` only, uniform over couplings) such that for **every** sequence of
  couplings with the marginal laws (`IsCouplingSeq`) and (7.8) (`KMTMoment`, in `lintegral` form so that a non-integrable moment cannot satisfy it vacuously) and every `c ≥ c₀`,
  `P_n[¬E^n(c)] = O(n^{-p})`. Prop 7.2's witness is then an application of `exists_kmt_coupling` + this lemma; the dependence of the lemma on Prop 7.2 disappears.
  **Non-vacuity**: `exists_kmt_coupling` (R2/KMT, §5).
* "chosen sufficiently large in a manner depending only on `p`": read as `∃ c₀(p, b₀, b₁), ∀ c ≥ c₀`. The weaker reading `∃ c` suffices for Prop 7.2 and is what the proof
  needs; the stronger is literal and plausible (the GHS20 proof is a union bound with `n^{-a c}` decay for the Brownian conditions and an exponential Markov bound for (1)). Flagged (§6.B3).
* **Event `E^n` (formal).** (1) for every integer time `j ≤ n`, Euclidean distance `|√2 Z(j) − B(j)|` and `|Z̃(j) − B(j)|` at most `(c/10) log n`; (2) for each `i ∈ [1,n]`
  and `s,t ∈ [i−1,i]`, `|B(s) − B(t)| ≤ log n`; (3) for `B^1 ∈ {bml, bmr}`: for each `i₁ < i₂ ≤ n` with `inf_{[i₁,i₂]}(B^1 − B^1(i₁)) ≥ −6c log n` and `|B^1(i₂) − B^1(i₁)| ≤ 6c log n`,
  `#{j ∈ [i₁,i₂] : inf_{[j−1,j]}(B^1 − B^1(i₁)) ≤ 7c log n} ≤ c³ (log n)³`. Norm: the paper writes `|·|` for a vector in ℝ²; Euclidean is chosen (it dominates the sup norm, so
  the Euclidean bounds imply the sup-norm ones).
* **Source defect (S-level, recorded).** In (3) the index set `j ∈ [i₁,i₂] ∩ ℤ` includes `j = 0` when `i₁ = 0`, requiring `B` on `[−1,0]`, while the coupling is of `B|_{[0,n]}` only (GHS20's
  version uses `[−n,n]`). In Lean `GoodEvent` counts `j ≥ 1` (`Cond3`: `1 ≤ j ∧ …`). Every use in the proof of Prop 7.2 has `i₁ ≥ 1`, and the omitted term changes the count by at most `1`
  (so the event changes only by an additive `1` in the count bound). Recommendation: accept (obvious repair, §6.A5); without it the literal event is undefined for `i₁ = 0`.

### 3.11 Prop 2.7, Lemma 2.8 (Mullin bijection; L1112, L1134)

> *Prop 2.7: The maps `f₁`, `f₂`, `f₃` are bijections (`f₁`: walks of length `n` → Mullin triangulations of size `n`; `f₂`: → Mullin maps of size `n`; `f₃` the inverse walk of Def 2.6).
> Lemma 2.8: `#∂_L m = −min_{0≤j≤n} L(j)`, `#∂_R m = −min R`, `#∂^L m = L(n) − min L`, `#∂^R m = R(n) − min R`.*

```lean
/-- Lemma 7.3 ([GHS20, Lemma 2.2]) -/
theorem lemma_7_3 (b₀ b₁ : ℝ) (hb₀ : 0 < b₀) (p : ℝ) (hp : 0 < p) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool) (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      IsCouplingSeq P Z S L R → KMTMoment P Z S L R b₀ b₁ →
      ∀ c : ℝ, c₀ ≤ c →
        (fun n : ℕ => (P n).real {ω | ¬ GoodEvent n c (Z n ω) (S n ω) (L n · ω) (R n · ω)})
          =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := sorry


open scoped Classical

/-! ## Carrier fragments copied from carriers.md Appendix A (PMap/MData) and stubs for the rest -/
structure PMap (D : Type) where
  alp : D → D
  sig : D → D
  sigInv : D → D
  alp_invol : ∀ d, alp (alp d) = d
  sig_sigInv : ∀ d, sig (sigInv d) = d
  sigInv_sig : ∀ d, sigInv (sig d) = d

structure MData (D : Type) extends PMap D where
  tree : D → Bool
  tree_alp : ∀ d, tree (alp d) = tree d
  tree_full : ∀ d, tree d = true → alp d ≠ d
  c1 : D
  c2 : D
  vbar : D
  ebar : Option D
/-- Prop 2.7 (AUTO-1 form): `f3 ∘ f2 ∘ f1 = id`, `f2 ∘ f1` lands in the intrinsic Mullin maps of
the right size, and every intrinsic Mullin map is isomorphic to `f2 (f1 (f3 m))`. -/
theorem prop_2_7 :
    (∀ xs : List Step, (mullinMap xs).IsMullin ∧ (mullinMap xs).size = xs.length ∧
        (mullinMap xs).encodingWalk = xs) ∧
    (∀ {D : Type} (m : MData D), m.IsMullin →
        m.encodingWalk.length = m.size ∧ MData.Iso m (mullinMap m.encodingWalk)) := sorry
/-- Lemma 2.8 (2.12): the four boundary counts in terms of the walk minima -/
theorem lemma_2_8 (xs : List Step) :
    let ω : ℕ → Step := listSeq xs
    let n := xs.length
    ((mullinMap xs).cntLL : ℤ) = - (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (walkL ω) ∧
    ((mullinMap xs).cntLR : ℤ) = - (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (walkR ω) ∧
    ((mullinMap xs).cntUL : ℤ) = walkL ω n - (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (walkL ω) ∧
    ((mullinMap xs).cntUR : ℤ) = walkR ω n - (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (walkR ω) := sorry
```
* AUTO-1 form: intrinsic Mullin maps (Def 2.5 with "the arc `∂(C¹,C²)` is a simple path", S1-P2). `prop_2_7` has three conjuncts per walk: `f2∘f1` lands in `IsMullin` with
  `size = |xs|`, and `f3∘f2∘f1 = id`; and for every intrinsic Mullin map `m` over *any* dart type `D`: `|f3 m| = size m` and `m ≅ f2 f1 f3 m` (`MData.Iso`: a bijection of darts commuting with
  `α, σ, T, C¹, C², v̄, ē`). Together: `f2∘f1` is a bijection from walks of length `n` onto isomorphism classes of intrinsic Mullin maps of size `n` with inverse `f3` (injective by
  `f3∘f2∘f1 = id`, surjective by the last conjunct); `f1` (walks → Mullin triangulations, which are by definition the images of `f1`) is injective by the first conjunct.
  A split into (a) and (b) is a conjunct split without shared witness and may be taken as AUTO.
* **Dependent on Revision 2:** `vbar` as a dart (D1A-7) must become an index; `MData.Iso` must then compare indices; size-0 maps need the single-point case (`encodingWalk = []`).
  `MData.cnt*` and `IsMullin`, `size`, `encodingWalk`, `orient` are carrier stubs.
* Lemma 2.8 is stated on the maps (the four boundary-piece counts) with `min` over `0 ≤ j ≤ n` as `Finset.inf'`; the triangulation form (Lemma 2.3) is the same shape on `t_n`. Not requested by the
  brief, included because PLAN §6 lists it.

### 3.12 Lemma 2.10 (uniform marked point; `lem:uniform marked point`, L1204)

> *Fix `n ∈ ℤ₊`, `m_n = (M̄,T,C¹,C²,v̄,ē)` a uniform Mullin map of size `n`. Then given `(M̄,T,C¹,C²)` the conditional law of `v̄` is uniform over vertices of `ba`, the conditional law of `ē` is uniform over `∅ ∪ {half edges}`;
> the orientation `E_{m_n}` only depends on `(M̄,T,C¹,C²)` and is independent of `v̄`, `ē` given `(M̄,T,C¹,C²)`.*

```lean
/-- Lemma 2.8 (2.12): the four boundary counts in terms of the walk minima -/
theorem lemma_2_8 (xs : List Step) :
    let ω : ℕ → Step := listSeq xs
    let n := xs.length
    ((mullinMap xs).cntLL : ℤ) = - (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (walkL ω) ∧
    ((mullinMap xs).cntLR : ℤ) = - (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (walkR ω) ∧
    ((mullinMap xs).cntUL : ℤ) = walkL ω n - (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (walkL ω) ∧
    ((mullinMap xs).cntUR : ℤ) = walkR ω n - (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (walkR ω) := sorry


open scoped Classical

/-! ## Lemma 2.10 -/
noncomputable def uniformWalk (n : ℕ) : Measure (Fin n → Step) := Measure.pi fun _ => uniformStep
/-- STUB: index of `v̄` along the arc `ba` (`0 ≤ · ≤ |ba|`, canonical, D1A-7) -/
def MData.vIdx {D : Type} (m : MData D) : ℕ := sorry
/-- STUB: `0` if `ē = ∅`, otherwise the rank of `ē` among the half edges in clockwise order from `C²` -/
def MData.eIdx {D : Type} (m : MData D) : ℕ := sorry
/-- STUB: `|ba|` (number of arc edges) and number `H` of half edges -/
def MData.arcLen {D : Type} (m : MData D) : ℕ := sorry
def MData.halfCount {D : Type} (m : MData D) : ℕ := sorry
/-- STUB: a canonical representative of the unmarked data `(M̄,T,C¹,C²)` (`v̄` := first arc vertex, `ē := ∅`),
as a walk (`f3` of the re-marked map) -/
def unmarkedKey (xs : List Step) : List Step := sorry
theorem lemma_2_10 (n : ℕ) :
    (∀ w w' : Fin n → Step, ∀ e : MDart (List.ofFn w) ≃ MDart (List.ofFn w'),
        (mullinMap (List.ofFn w)).UnmarkedIsoVia (mullinMap (List.ofFn w')) e →
        ∀ d, d ∈ (mullinMap (List.ofFn w)).orient ↔ e d ∈ (mullinMap (List.ofFn w')).orient) ∧
    (∀ k : List Step, uniformWalk n {w | unmarkedKey (List.ofFn w) = k} ≠ 0 →
      ∀ i j : ℕ, ∀ w₀ : Fin n → Step, unmarkedKey (List.ofFn w₀) = k →
        i ≤ (mullinMap (List.ofFn w₀)).arcLen → j ≤ (mullinMap (List.ofFn w₀)).halfCount →
        (uniformWalk n)[| {w | unmarkedKey (List.ofFn w) = k}]
          {w | (mullinMap (List.ofFn w)).vIdx = i ∧ (mullinMap (List.ofFn w)).eIdx = j}
          = ((((mullinMap (List.ofFn w₀)).arcLen + 1) * ((mullinMap (List.ofFn w₀)).halfCount + 1) : ℕ) : ℝ≥0∞)⁻¹) := sorry
```
* **Uniform Mullin map of size `n`** = image of the uniform walk (Prop 2.7); the conditioning is on the unmarked class, represented by the canonical key `unmarkedKey` (re-mark `v̄ := x¹`, `ē := ∅`, encode by `f3`).
  Index representations of the marks (`vIdx`, `eIdx`, D1A-7): `vIdx ∈ {0..|ba|}` (so `|ba|+1` vertices of the simple arc), `eIdx ∈ {0..H}` (`0` is `∅`); conditional uniformity is the exact value
  `1/((|ba|+1)(H+1))` for every pair of indices, i.e. the independence-and-uniformity of `(v̄, ē)` given the class. (S1 verified the product structure for all walks ≤ 6.)
* **Orientation clause:** for any *explicit* bijection of dart types `e` that is an isomorphism of the unmarked data (`UnmarkedIsoVia`: `α, σ, T, C¹, C²` preserved, marks ignored), `e` maps `E_m`
  onto `E_{m'}`. This says `E` depends only on the unmarked data and (taking `m' = m` with different marks) is independent of `v̄, ē`.
* `uniformWalk n ≠ 0` on the class is the hypothesis for conditioning (equal to "the class occurs").
* **Open (carrier-dependent).** `unmarkedKey`, `vIdx`, `eIdx`, `arcLen`, `halfCount` are stubs (D1A-7).

### 3.13 Def 2.17 and Lemma 2.18 (Boltzmann Mullin map; L1579, L1603)

> *Def 2.17: for `ℓ, r ≥ 0` a normalising `C_{ℓ,r} ∈ (0,∞)` with `P[m(ℓ,r) = m] = 4^{-n} C_{ℓ,r}^{-1} 1{#∂_L m = ℓ, #∂_R m = r, #∂^L m = #∂^R m = 0}` for each Mullin map of size `n`.
> Lemma 2.18 (printed): `τ` the least `n ≥ 1` with `L(n) = min_{j≤n−1} L(j) − 1`, `R(n) = min_{j≤n} R(j)`; `E_{ℓ,r} = {τ < ∞, L(τ−1) = −ℓ, R(τ) = −r}`; conditionally on `E_{ℓ,r}` the law of `m(w|_{[0,τ−1]})` is the Boltzmann law and `C_{ℓ,r} = 4 P[E_{ℓ,r}]`.*

**The printed Lemma 2.18 is false for `ℓ ≥ 1`** (S2-F1, D1A-1; smallest counterexample `(ℓ,r) = (1,0)`, walk `W`: weight `4^{-1}/C` in Def 2.17, probability `0` under the τ-conditioning). Equality holds exactly for `ℓ = 0`.
The Boltzmann law is therefore defined directly (the law (2.18) used by Lemma 2.19 and Lemma 4.5), not through τ. Its definition, as a law on encoding walks (valid by Prop 2.7 / AUTO-1, which makes `w ↦ [f2 f1 w]` a bijection onto the iso classes of Mullin maps):

```lean
/-- `4^{-n}` if the map of `w` has boundary counts `(ℓ, r, 0, 0)`, else `0` -/
noncomputable def boltzmannWeight (ℓ r : ℕ) (w : List Step) : ℝ≥0∞ :=
  if (mullinMap w).cntLL = ℓ ∧ (mullinMap w).cntLR = r ∧ (mullinMap w).cntUL = 0 ∧ (mullinMap w).cntUR = 0
  then (4⁻¹ : ℝ≥0∞) ^ w.length else 0
noncomputable def boltzmannConst (ℓ r : ℕ) : ℝ≥0∞ := ∑' w : List Step, boltzmannWeight ℓ r w
/-- the law (2.18) of the encoding walk of `𝔪(ℓ,r)` -/
noncomputable def boltzmannLaw (ℓ r : ℕ) : Measure (List Step) :=
  (boltzmannConst ℓ r)⁻¹ • Measure.sum fun w => boltzmannWeight ℓ r w • Measure.dirac w
noncomputable def boltzmannConst (ℓ r : ℕ) : ℝ≥0∞ := ∑' w : List Step, boltzmannWeight ℓ r w
/-- the law (2.18) of the encoding walk of `𝔪(ℓ,r)` -/
noncomputable def boltzmannLaw (ℓ r : ℕ) : Measure (List Step) :=
  (boltzmannConst ℓ r)⁻¹ • Measure.sum fun w => boltzmannWeight ℓ r w • Measure.dirac w
/-- the law (2.18) of the encoding walk of `𝔪(ℓ,r)` -/
noncomputable def boltzmannLaw (ℓ r : ℕ) : Measure (List Step) :=
  (boltzmannConst ℓ r)⁻¹ • Measure.sum fun w => boltzmannWeight ℓ r w • Measure.dirac w
```
(`List Step` carries `⊤`; `boltzmannLaw` is a probability measure iff `0 < C < ∞`; `boltzmannLaw_isProbabilityMeasure` is a companion, §5. The counts are those of the carrier map (not their walk-minimum description, which is the lemma 2.8),
so the definition is the literal Def 2.17 transported along the bijection. By Lemma 2.8 the support is the set `A_{ℓ,r}` of walks of any length ending at the simultaneous running minimum `(−ℓ,−r)`, as in Increments.tex `lem:existence of Boltzmann Mullin map`.)

**Candidate replacements for the anchor "Lemma 2.18" (author item, §6.B2).**

```lean
/-- the condition (2.20) at time `n` -/
def TauCond (ω : ℕ → Step) (n : ℕ) : Prop :=
  1 ≤ n ∧ walkL ω n = minTo (walkL ω) (n - 1) - 1 ∧ walkR ω n = minTo (walkR ω) n
/-- `τ` (junk `0` if `τ = ∞`) -/
noncomputable def tauOf (ω : ℕ → Step) : ℕ := sInf {n | TauCond ω n}
/-- `E_{ℓ,r}` (2.21) -/
def EEvent (ℓ r : ℕ) : Set (ℕ → Step) :=
  {ω | (∃ n, TauCond ω n) ∧ walkL ω (tauOf ω - 1) = -(ℓ : ℤ) ∧ walkR ω (tauOf ω) = -(r : ℤ)}
/-- `τ` (junk `0` if `τ = ∞`) -/
noncomputable def tauOf (ω : ℕ → Step) : ℕ := sInf {n | TauCond ω n}
/-- `E_{ℓ,r}` (2.21) -/
def EEvent (ℓ r : ℕ) : Set (ℕ → Step) :=
  {ω | (∃ n, TauCond ω n) ∧ walkL ω (tauOf ω - 1) = -(ℓ : ℤ) ∧ walkR ω (tauOf ω) = -(r : ℤ)}
/-- `E_{ℓ,r}` (2.21) -/
def EEvent (ℓ r : ℕ) : Set (ℕ → Step) :=
  {ω | (∃ n, TauCond ω n) ∧ walkL ω (tauOf ω - 1) = -(ℓ : ℤ) ∧ walkR ω (tauOf ω) = -(r : ℤ)}
/-- candidate (A)+(C): finiteness/positivity of `C_{ℓ,r}` and the printed identity for `ℓ = 0` -/
theorem lemma_2_18_corrected :
    (∀ ℓ r : ℕ, 0 < boltzmannConst ℓ r ∧ boltzmannConst ℓ r < ⊤) ∧
    (∀ r : ℕ, walkLaw (EEvent 0 r) ≠ 0 ∧ boltzmannConst 0 r = 4 * walkLaw (EEvent 0 r) ∧
      (walkLaw[| EEvent 0 r]).map (fun ω => prefixList ω (tauOf ω - 1)) = boltzmannLaw 0 r) := sorry
/-- candidate (B): the true restricted law, for all `ℓ, r` -/
def FirstPassage (ℓ r : ℕ) : Set (List Step) :=
  {w | ∃ ω ∈ EEvent ℓ r, tauOf ω = w.length + 1 ∧ prefixList ω w.length = w}
noncomputable def boltzmannLawFirst (ℓ r : ℕ) : Measure (List Step) :=
  (∑' w : List Step, (if w ∈ FirstPassage ℓ r then (4⁻¹ : ℝ≥0∞) ^ w.length else 0))⁻¹ •
    Measure.sum fun w => (if w ∈ FirstPassage ℓ r then (4⁻¹ : ℝ≥0∞) ^ w.length else 0) • Measure.dirac w
theorem lemma_2_18_restricted (ℓ r : ℕ) :
    walkLaw (EEvent ℓ r) ≠ 0 ∧
    (walkLaw[| EEvent ℓ r]).map (fun ω => prefixList ω (tauOf ω - 1)) = boltzmannLawFirst ℓ r ∧
    4 * walkLaw (EEvent ℓ r) = ∑' w : List Step, (if w ∈ FirstPassage ℓ r then (4⁻¹ : ℝ≥0∞) ^ w.length else 0) := sorry
noncomputable def boltzmannLawFirst (ℓ r : ℕ) : Measure (List Step) :=
  (∑' w : List Step, (if w ∈ FirstPassage ℓ r then (4⁻¹ : ℝ≥0∞) ^ w.length else 0))⁻¹ •
    Measure.sum fun w => (if w ∈ FirstPassage ℓ r then (4⁻¹ : ℝ≥0∞) ^ w.length else 0) • Measure.dirac w
theorem lemma_2_18_restricted (ℓ r : ℕ) :
    walkLaw (EEvent ℓ r) ≠ 0 ∧
    (walkLaw[| EEvent ℓ r]).map (fun ω => prefixList ω (tauOf ω - 1)) = boltzmannLawFirst ℓ r ∧
    4 * walkLaw (EEvent ℓ r) = ∑' w : List Step, (if w ∈ FirstPassage ℓ r then (4⁻¹ : ℝ≥0∞) ^ w.length else 0) := sorry
theorem lemma_2_18_restricted (ℓ r : ℕ) :
    walkLaw (EEvent ℓ r) ≠ 0 ∧
    (walkLaw[| EEvent ℓ r]).map (fun ω => prefixList ω (tauOf ω - 1)) = boltzmannLawFirst ℓ r ∧
    4 * walkLaw (EEvent ℓ r) = ∑' w : List Step, (if w ∈ FirstPassage ℓ r then (4⁻¹ : ℝ≥0∞) ^ w.length else 0) := sorry
```
* **(A) `0 < C_{ℓ,r} < ∞`** for all `ℓ, r` (what Def 2.17 needs; the paper says "the fact that Def 2.17 is well-defined follows from Lemma 2.18"); D1A: `C = E[#{n : Z_n = (−ℓ,−r) at simultaneous running minima}] ≤ 2`.
* **(C) the printed identity for `ℓ = 0`**: `E_{0,r}` has positive probability, `C_{0,r} = 4 P[E_{0,r}]`, and the conditional law of the encoding walk of `m_{τ−1}` is `boltzmannLaw 0 r` (`map` of the conditional measure under the
  prefix of length `τ−1`; the map `ω ↦ prefixList ω (τ−1)` is measurable, §5; `tauOf` is the junk `0` off `{τ < ∞}`, where `E_{0,r}` is empty anyway). **`lemma_2_18_corrected` = (A) ∧ (C)** is the proposed anchor.
* **(B) the true restricted statement for all `ℓ`**: `lemma_2_18_restricted` says that the conditional law of the encoding walk of `m_{τ−1}` given `E_{ℓ,r}` is the Boltzmann law restricted to *first-passage* walks
  (`w ∈ FirstPassage ℓ r` iff some walk with prefix `w` has `τ = |w|+1`, `E_{ℓ,r}`), and `4 P[E_{ℓ,r}]` equals the restricted total mass. It is the literal τ-statement with the correct law on the right; the paper never uses it
  (S3: Lemma 4.5 proves the free law (4.3) directly; S2: with the restricted law Lemma 2.19 fails, 694 violations at `n ≤ 10`). It is optional; recommended as a second anchor only to keep the paper's τ-claim formalised in its true form.
* **Rejected:** keep Lemma 2.18 verbatim (unprovable); `∀ ℓ, 4P[E_{ℓ,r}] = C_{ℓ,r}` (false, `C_{1,0} ≈ 0.419` vs `4P[E_{1,0}] ≈ 0.053`, S2).

### 3.14 Lemma 2.19 (conditional independence; `lem:conditional independence of Boltzmann Mullin map`, L1643)

> *Let `ℓ, r ≥ 0` and `m(ℓ,r)` a Boltzmann Mullin map with orientation `E(ℓ,r)`; `P` the leftmost directed geodesic `x¹ → x²` (possibly a point). Let `dm^L`, `dm^R` be the directed left and right geodesic maps cut by `P`.
> Then `m^L` determines `E^L`, `m^R` determines `E^R`, and `dm^L`, `dm^R` are conditionally independent given the length `|P|`.* (proof: `P[m = m' | |P| = s] = 4^s (C P[|P| = s])^{-1} 4^{-s(m^L)} 4^{-s(m^R)}`.)

```lean
theorem lemma_2_19 (ℓ r s : ℕ) :
    (∀ w : List Step, boltzmannWeight ℓ r w ≠ 0 →
      (leftCutMap w).orient = leftRestrictedOrient w ∧ (rightCutMap w).orient = rightRestrictedOrient w) ∧
    (boltzmannLaw ℓ r {w | geoLen w = s} ≠ 0 →
      ∀ a b : List Step,
        (boltzmannLaw ℓ r)[| {w | geoLen w = s}]
            {w | (leftCutMap w).encodingWalk = a ∧ (rightCutMap w).encodingWalk = b} =
          (boltzmannLaw ℓ r)[| {w | geoLen w = s}] {w | (leftCutMap w).encodingWalk = a} *
          (boltzmannLaw ℓ r)[| {w | geoLen w = s}] {w | (rightCutMap w).encodingWalk = b}) := sorry
```
* **On encoding walks** (AUTO-1; canonical, no isomorphism-quotient needed): `leftCutMap w`, `rightCutMap w` are the cut maps of Def 2.15 *with the corrections of D1A-2* (marks `x²` and `∅`; right set excludes `ba ∖ P`; corners from `ba` resp. `P`),
  `.encodingWalk` is `f3`. `|P| = s` is `geoLen w = s` (`sdp x¹ x²` of the map of `w`, which is the length of every geodesic, in particular of the leftmost one).
* **Conditional independence given `|P| = s` with `P[|P| = s] > 0`:** `P[F_L = a ∧ F_R = b | |P| = s] = P[F_L = a | |P| = s] · P[F_R = b | |P| = s]` for all `a, b`, with `cond` the Mathlib conditional measure of the probability measure
  `boltzmannLaw ℓ r` on the discrete space `List Step` (all sets measurable). The positivity hypothesis is redundant (if `P[|P|=s] = 0` both sides vanish since `cond` is then `0`) but is kept, as in the brief.
* **Does it imply the paper's statement?** The directed maps `dm^L = (m^L, E^L)`, `dm^R = (m^R, E^R)` are functions of the encoding walks: `m^L ≅ f2 f1 (F_L)` (Prop 2.7 surjectivity applied to the cut map, D1A-12) and `E^L` is then
  determined by the first conjunct (`orient (leftCutMap w) = leftRestrictedOrient w`, i.e. `E^L` of the paper equals the intrinsic Def 2.9 orientation of the cut map, so `m^L` determines `E^L`; likewise right with `P` singly oriented).
  Conditional independence of `(F_L, F_R)` therefore gives the conditional independence of any functions of them, in particular of `(dm^L, dm^R)`; conversely `F_L` is a function of `m^L`. So the encoded statement is equivalent.
* The support of the conditional law and the exact weights (2.25) are in the proof, not in the statement.
* **Dependent on Revision 2** (cut/glue design of D1A-2, D1A-7); `leftRestrictedOrient`, `rightRestrictedOrient` are stubs that spell out Def 2.15's `E^L`, `E^R`.

### 3.15 Prop 4.4 (independence of the left and right infinite geodesic maps; `prop:independence of directed left and right geodesic map`, L2668)

> *The directed geodesic maps `(gm^L_{0,∞}, E^L_{0,∞})` and `(gm^R_{0,∞}, E^R_{0,∞})` are independent.*

```lean
theorem prop_4_4 :
    IndepFun (fun (ω : ℕ → Step) (s : ℕ) => leftGeoSub ω s) (fun ω s => rightGeoSub ω s) walkLaw := sorry
```
* **Measurable value spaces.** The paper never names a σ-algebra on "infinite directed maps with a marked infinite boundary path". Its proof (Increments.tex) works with the finite directed submaps `(gm_s^L, E_s^L)`, `(gm_s^R, E_s^R)`, `s ∈ ℤ₊`
  (the part of the map inside the region bounded by the boundary arc up to the cut vertex `x_{-k}` (resp. `y_k`) with `k ≥ s` minimal, and `P_0`), and concludes "sending `s → ∞`" because they increase to the infinite maps. The natural σ-algebra on
  maps with the local topology is generated by these finite sub-maps. The statement therefore takes the value space `ℕ → DMapClass` with `DMapClass` the countable discrete type of isomorphism classes of finite directed maps with a marked boundary path,
  product σ-algebra, and asserts `IndepFun` of the two *sequences* (`s ↦ gm_s^L` and `s ↦ gm_s^R`). This is equivalent to independence of the two infinite maps as random elements of the local space (the sub-map sequence is a measurable
  bijection onto its image with the sub-map σ-algebra) and avoids building a Polish space of infinite maps. Recommendation: accept (obvious); the alternative is a separately constructed measurable space of infinite decorated maps (large, unneeded).
* On the **canonical space**; `s` ranges over `ℕ` (shift by one for `ℤ₊`). The carrier must provide `leftGeoSub`, `rightGeoSub` (Def 4.1 for `k = 0`, which is the `k ≤ 0` case and therefore unaffected by D1A-3, but needs the infinite leftmost geodesic `P_0`, D1A-5).
* Measurability of `ω ↦ leftGeoSub ω s` (§5) is a companion; `IndepFun` does not need it but is meaningless without it.

### 3.16 Remaining anchors listed by PLAN §6 (no new design)

Thm 1.10 and Thm 1.12 are in §4.1 below (they need the carriers of §2.2-2.3).

## 4. Finite-system anchors (Thms 1.10, 1.12)

### 4.1 Thm 1.10 (`thm:bound ms`, L571) and Thm 1.12 (`thm:bound mated crt`, L637)

> *1.10: For each `n ∈ ℤ₊`, `(MS_n, E_{MS_n})` the directed uniform meandric system of size `n`: `P[n^{1/3}(log n)^{-5} ≤ max_{1≤i≤j≤2n} sdp_{MS_n}(i,j) ≤ n^{1/3}(log n)^8] = 1 − O_n(n^{-p})` for every `p > 0`.
> 1.12: `(G_{0,n}, E_{G_{0,n}})` the induced `√2`-mated-CRT map on `1, …, n`: the same with `max_{1≤i≤j≤n} sdp_{G_{0,n}}(i,j)`.*

```lean
/-- Thm 1.12 -/
theorem thm_1_12 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L R : ℝ → Ω → ℝ) (hB : IsTwoSidedPlanarBM L R P) (p : ℝ) (hp : 0 < p) :
    (fun n : ℕ => P.real {ω | ¬ (
        (∃ i j : ℤ, 1 ≤ i ∧ i ≤ j ∧ j ≤ n ∧
          ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤
            (sdpInd (matedRel (L · ω) (R · ω)) n i j : ℝ≥0∞)) ∧
        (∀ i j : ℤ, 1 ≤ i → i ≤ j → j ≤ n →
          (sdpInd (matedRel (L · ω) (R · ω)) n i j : ℝ≥0∞) ≤
            ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := sorry

/-! ## meandric systems -/
def NCMatching (N : ℕ) : Type :=
  {U : Fin N → Fin N // (∀ i, U (U i) = i) ∧ (∀ i, U i ≠ i) ∧
    ∀ a b : Fin N, a < b → b < U a → U a < U b → False}
instance (N : ℕ) : Finite (NCMatching N) := Subtype.finite
instance (N : ℕ) : MeasurableSpace (NCMatching N) := ⊤
instance (N : ℕ) : MeasurableSingletonClass (NCMatching N) := ⟨fun _ => trivial⟩
instance (n : ℕ) : Nonempty (NCMatching (2 * n)) := sorry   -- mechanical lemma (non-vacuity of Def 1.9); false for odd N
/-- uniform law on pairs (upper, lower) of arc diagrams of size `n` -/
noncomputable def uniformMS (n : ℕ) : Measure (NCMatching (2 * n) × NCMatching (2 * n)) :=
  uniformOn Set.univ
instance (n : ℕ) : IsProbabilityMeasure (uniformMS n) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
/-- orientation of `MS_n` (Def 1.9): `a → b` iff `a < b` and `b = a+1` (segment) or an arc joins them;
 multiplicities are irrelevant for `sdp`. -/
def msRel {N : ℕ} (U V : Fin N → Fin N) (a b : Fin N) : Prop :=
  a < b ∧ (b.val = a.val + 1 ∨ U a = b ∨ V a = b)
/-- orientation of `MS_n` (Def 1.9): `a → b` iff `a < b` and `b = a+1` (segment) or an arc joins them;
 multiplicities are irrelevant for `sdp`. -/
def msRel {N : ℕ} (U V : Fin N → Fin N) (a b : Fin N) : Prop :=
  a < b ∧ (b.val = a.val + 1 ∨ U a = b ∨ V a = b)
/-- Thm 1.10 -/
theorem thm_1_10 (p : ℝ) (hp : 0 < p) :
    (fun n : ℕ => (uniformMS n).real {m | ¬ (
        (∃ i j : Fin (2 * n), i ≤ j ∧
          ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤
            (sdpRel (msRel m.1.1 m.2.1) i j : ℝ≥0∞)) ∧
        (∀ i j : Fin (2 * n), i ≤ j →
          (sdpRel (msRel m.1.1 m.2.1) i j : ℝ≥0∞) ≤
            ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := sorry
/-- Thm 1.12 -/
theorem thm_1_12 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L R : ℝ → Ω → ℝ) (hB : IsTwoSidedPlanarBM L R P) (p : ℝ) (hp : 0 < p) :
    (fun n : ℕ => P.real {ω | ¬ (
        (∃ i j : ℤ, 1 ≤ i ∧ i ≤ j ∧ j ≤ n ∧
          ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤
            (sdpInd (matedRel (L · ω) (R · ω)) n i j : ℝ≥0∞)) ∧
        (∀ i j : ℤ, 1 ≤ i → i ≤ j → j ≤ n →
          (sdpInd (matedRel (L · ω) (R · ω)) n i j : ℝ≥0∞) ≤
            ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := sorry
```
* `∀ p > 0` outside, the bound inside as `=O[atTop]` of the failure probability (the printed `1 − O_n(n^{-p})`). `log n`, `n^{1/3}` are `Real.log`, `Real.rpow` of the cast; for `n ≤ 1` the lower bound
  `n^{1/3}/(log n)^5` is `0` in Lean (`x/0 = 0`), so the problem the S1 audit flagged (`(log n)^{-5}` undefined at `n = 1`) is moot because `=O[atTop]` only sees large `n` (equivalently `∃ C ∀ n ≥ 2`).
* Both events are the conjunction (lower bound on the max) ∧ (upper bound on the max): "max ≥ a" is `∃ i ≤ j`, "max ≤ b" is `∀ i ≤ j`; in `ℝ≥0∞` so `⊤` violates the upper bound.
* **1.10**: points `1..2n` are `Fin (2n)` (shift immaterial). The uniform measure is on *pairs* (upper, lower) of non-crossing matchings (`C_n²` pairs); `msRel` is `i → j` iff `i < j` and `j = i+1` or an arc of either diagram joins `i,j`.
  Non-vacuity: `Nonempty (NCMatching (2 n))` (the matching `{2k, 2k+1}`), companion lemma, otherwise `uniformOn` would be the zero measure; the instance is `sorry` in the probe.
* **1.12**: `∀ (Ω, P, L, R)`, `IsTwoSidedPlanarBM L R P → …`; `sdpInd (matedRel (L · ω) (R · ω)) n i j` is `sdp` in the map induced on `{1..n}` (so the events are for the *finite induced map* `G_{0,n}`, including that paths may not leave `[1,n]`;
  by the paper's remark `sdp_{G_{i,j}} = sdp_{G_{0,n}}`, only the induced reading matters). Non-vacuity: `exists_twoSidedPlanarBM` (§5).
* The events involve `sInf` over `[a,b]`; see §5 for measurability (outer-measure bound is the strong form).

## 5. Measurability notes and non-vacuity map

### 5.1 Measurability (item 3 of the brief)

Convention: every theorem about a failure probability bounds `μ.real {bad}` (outer measure, strong form, §1.2), every a.s. statement is `∀ᵐ` (needs no measurability, only that the exceptional set is contained in a null set), and every statement that
mentions the *law* of a random object (`IdentDistrib`, `iIndepFun`, `TendstoInDistribution`, `IndepFun`, `cond`, `Measure.map`) either contains an `AEMeasurable` field (`IdentDistrib`, `TendstoInDistribution`) or needs a companion measurability lemma (listed).

| Random object | Value space and σ-algebra | Measurability needed / provided |
|---|---|---|
| walk `ω` | `ℕ → Step`, product σ-algebra, `Step` discrete | `walkLaw` is a probability measure; coordinates measurable |
| prefix `prefixList ω n`, `m_{0,n}`, all events of Thms 6.1, 6.4, Prop 7.1 | finite discrete (`List Step` of length `n`) | each event is the preimage of a subset of a finite discrete set under a measurable map: **trivially measurable** (`measurableSet_goodEvent_6_1` is mechanical) |
| `busemann ω k`, `busemannIncr ω k` | `ℤ` discrete | **non-trivial**: defined by `choice` on the existence event; `aemeasurable_busemannIncr` (§5.2) via (3.6)-(3.8): `X(k) = sdp(x_k, u_{T_m}) − sdp(x_0,u_{T_m})` for `m` large, an a.s. eventually-constant sequence of functions of the prefix up to the stopping time `T_m`. Needed by Thms 1.7(1)-(3), 1.8 (events `{Bu increments ≤ −x}`), and by Thm 1.6 (the `AEMeasurable` field) |
| existence/uniqueness event of Thm 1.5 | subset of `ℕ → Step` | not needed: the statement is `∀ᵐ` (complement inside a null set). The uniqueness clause quantifies over uncountably many `X` and over all injective sequences `w`, which would make the event hard to show measurable; the a.s. form avoids it, and the proof gives uniqueness *per realisation* (each `X(k)` is pinned by one admissible sequence). |
| rescaled path `scalingPath (busemann ω) k` | `WholeLineCadlag`, Borel σ-algebra of the local J1 metric | `AEMeasurable` is a field of `TendstoInDistribution`; provable as in DLQG1 (`aemeasurable_identifiedSDPScalingPath`): the path is a finite-valued step function of finitely many `busemann ω j` on each window |
| limit `μ` on `CadlagLocalZero`, `evalAt t` | Borel σ-algebra of J1 | `evalAt t` is Borel for the J1 σ-algebra (evaluation is J1-measurable, Billingsley Thm 16.6 type lemma; **to be proved or imported**); needed to make `μ.map (evalAt t)` meaningful in `stationaryIncr`, `strictlyStable`. `wholeLineGlueZero` is continuous hence measurable (DLQG1 `measurable_wholeLineGlueZero`) |
| `leftGeoSub ω s`, `rightGeoSub ω s` | `DMapClass` countable discrete | `measurable_leftGeoSub` (§5.2): the sub-map is determined by `ω` restricted to a random finite time (a stopping time `T`), so `{leftGeoSub ω s = c}` is a countable union of cylinder sets. The same for `geoLen`, the cut maps and their encoding walks (they live on the discrete `List Step`: all sets measurable) |
| Brownian paths, events of Thm 1.12, Prop 7.2, Lemma 7.3 | `P`-a.s. continuous, so `sInf` over `[a,b]` equals the `inf` over rationals a.s.; the events are *null-measurable* (measurable up to a `P`-null set) | handled by the outer-measure form `P.real {bad} ≤ …`: it implies the existence of a measurable superset with the same bound. For Lemma 7.3 and Prop 7.2 the `HasLaw`/`IsBrownianRealOn` fields assert measurability of the finite-dimensional restrictions. A companion `NullMeasurableSet (badEvent n) (P n)` is mechanical (continuity + rational `inf`) |
| meandric events (Thm 1.10) | finite discrete (`NCMatching × NCMatching`, `⊤`) | trivially measurable |
| UST law, Boltzmann law | finite resp. countable discrete | trivially measurable (`List Step` has `⊤`) |

Places where measurability is genuinely non-trivial (flagged): (i) `busemann`/`busemannIncr` (a.s. limit of measurable functions of unbounded prefixes: Thm 1.5 proof); (ii) the sup over infinitely many vertex pairs does *not* occur in any anchor
(Thms 6.1, 6.2, 6.4, 1.10, 1.12, Props 7.1, 7.2 involve finitely many pairs, `i ≤ j ≤ n`) — the only infinite-pair quantification is the sequences `w` of Thm 1.5, handled by the a.s. form; (iii) the uniqueness clause of Thm 1.5 (above);
(iv) J1-Borel measurability of evaluation in the Lévy predicate; (v) the random sub-maps of Prop 4.4 (stopping-time-indexed).

### 5.2 Non-vacuity map (item 4)

All of these are graph nodes (non-anchor lemmas), elaborated as statements in Appendix A (`F1`-section; `sorry` there).

| Statement | Premise that could be vacuous | Existence/companion result that rules vacuity out | Appendix A name |
|---|---|---|---|
| Thm 1.12 | `IsTwoSidedPlanarBM L R P` | two-sided planar BM exists (R2, Lévy-Ciesielski in-project) | `exists_twoSidedPlanarBM` |
| Prop 7.2 | the coupling is the *conclusion* (`∃`), no premise | KMT in-project (R2) yields it; no extra lemma needed for non-vacuity, but `IsCouplingSeq` is satisfiable only by `exists_kmt_coupling` (same lemma) | `exists_kmt_coupling` |
| Lemma 7.3 | `IsCouplingSeq ∧ KMTMoment b₀ b₁` | KMT in-project gives a coupling with some `(b₀ > 0, b₁)` satisfying (7.8); without it the lemma would be vacuous | `exists_kmt_coupling` |
| Thm 6.2 | `uniformOn {excursions}` is the zero measure if the set is empty | the set is non-empty for every `n` (and has `C_n C_{n+1}` elements, S1) | `quadrantExcursion_nonempty`, instance `IsProbabilityMeasure (ustWalkLaw n)` |
| Thm 1.10 | `uniformOn` of an empty set | `NCMatching (2 n)` non-empty | instance `Nonempty (NCMatching (2 * n))` (sorry in probe) |
| Def 2.17 / Lemma 2.19 | `boltzmannLaw ℓ r` is a probability measure | `0 < C_{ℓ,r} < ∞` | `lemma_2_18_corrected` (A), `boltzmannLaw_isProbabilityMeasure` |
| Lemma 2.19 conditioning | `P[|P| = s] > 0` | the hypothesis of the anchor; satisfied for `s = 0` iff `ℓ = 0` and for `s = ℓ`-ish values; non-triviality is part of the proof (D1A §3: 175 groups) | (in the statement) |
| Thms 1.7(1)-(4) | `busemann` is the junk constant `0` off the existence event, and **the constant `0` satisfies (1)-(4)**: independent, identically distributed, tail bound, `≤ 1` | Thm 1.5 (a.s. `∃!`, so `busemann` is the real function a.s.) **must precede** Thm 1.7 in the dependency graph, and Thms 1.6 and 1.8 (non-zero tails, non-degenerate limit) show that the real function is the one meant; none of the Thm 1.7 anchors is meaningful alone | `thm_1_5`, `thm_1_8` |
| Thm 1.5 | none: the statement is falsifiable (if some `x_k` were missing, or no admissible sequence existed, uniqueness would fail; `X` free) | — | — |
| Thm 1.6 | the Lévy predicate must not be satisfiable only by the zero process | `nondegenerate`; the limit law is the output of the theorem (existence of the spectrally positive 3/2-stable Lévy law on `CadlagLocalZero` is therefore part of its proof) | (in the statement) |
| Prop 4.4 | `DMapClass`-valued sub-maps must not be constant | follows from the carrier (non-trivial sub-maps exist) | — |
| Thm 6.4 | `LV` and `UV` non-empty | `u_0 ∈ LV`, `u_n ∈ UV` (Def, S1) | carrier lemma |

## 6. Open questions for the orchestrator

### A. Obvious (recommendation + reason; AUTO candidates)

* **A1 Canonical space.** Statements about one map or walk on `(ℕ → Step, walkLaw)`; couplings and the Brownian premise on arbitrary `(Ω, P)`. Reason: laws only; transfer lemma is mechanical (§2.1).
* **A2 Failure-probability form.** Always `P.real {bad} ≤ …` (outer measure, strong form), `=O[atTop]` for `O_n` statements; no `P[good] ≥ …` on possibly non-measurable events (§1.2). Reason: avoids measurability without weakening.
* **A3 `O_n(n^{-p})` and `n ≥ 2`.** Thms 1.10, 1.12, Props 7.1, 7.2 as `=O[atTop]` (the printed `f = O_n(g)` means `f/g` bounded as `n → ∞`); Thms 6.1, 6.2 "for all `n ≥ 2`", Thm 6.4 "for `n ≥ N(δ)`" as printed. Reason: literal; `(log n)^{-5}` at `n = 1` is irrelevant.
* **A4 Thm 6.4 joint.** One event `(1) ∧ (2)` with shared `A(δ), N(δ)` (equivalent to the separate readings, §3.7). Reason: PLAN §6; strictly one anchor, no loss.
* **A5 Lemma 7.3 event.** `j ≥ 1` in the count of condition (3) (the literal `j = i₁ = 0` needs `B` on `[−1,0]`, outside the coupling), Euclidean norm in (1), (2). Reason: repair of an index slip, changes the event by one term; the norm choice is the stronger conclusion.
* **A6 Prop 4.4 value space.** Independence of the two sequences of finite sub-maps `(gm_s^L)_s`, `(gm_s^R)_s`, equivalent to independence of the infinite maps for the local σ-algebra (§3.15). Reason: the paper's own exhaustion; no Polish space of infinite maps needed.
* **A7 Prop 7.2 processes.** Brownian component on the window `[0,n]` (`IsBrownianRealOn`), equivalent to a full-time BM by independent extension; steps as `Fin n → Step`, `Fin n → Bool × Bool`. Reason: literal "`B|_{[0,n]}`".
* **A8 Lemma 2.19 and Prop 2.7 on encoding walks / intrinsic maps** (AUTO-1); includes the determination clause. Reason: AUTO-1, D1A-12.
* **A9 Thm 1.5/1.7 details.** `x_k` `Option`-valued (so existence of all `x_k` is forced by the a.s. `∃!`); Thm 1.7(1) is mutual independence (`iIndepFun`), (4) is a.s.; Thm 1.7 split into four anchors (no shared witness). Reason: S1-Q5, S3-P1; (4) is the literal a.s. statement about an a.s.-defined object.
* **A10 Multigraph convention.** All maps become quivers via `relQuiver` (Prop-valued arrows, multiplicity ignored): affects `MS_n`, `G_{i,j}`, `DM`, `IMS`. Reason: D1A-10; `sdp` is multiplicity-blind.
* **A11 Scaling index.** `scalingPath` uses `k+1`; same limit along `atTop`. Reason: total function without `k > 0` hypotheses.
* **A12 Errata to log in `ERRATA.md` ("Source errata").** (i) Lemma 2.18 false for `ℓ ≥ 1`; (ii) L575 `e_{(a,b)} ∈ ori_{c,d} iff c ≤ a < b ≤ d`: black edges need `c < a`; (iii) Thm 2.2(3) root dart not unique (S1-P1); (iv) (7.13) `j ∈ [i₁,i₂]` with `i₁ = 0` (this document, A5); (v) S1-T1 typo, S2 `x_k/x_{-k}` typo in Lemma 2.20.
* **A13 Names.** Production namespace `DirectedUST.*`; check at freeze that `boltzmannLaw`, `boltzmannWeight` (present in DLQG1 `PlanarMap/FiniteBoltzmannMapLaw`, namespace-qualified) and `busemann` (DLQG1 has many `busemann*` names) do not collide with imported modules; the probe names listed in Appendix A are free in this project and in the UNION-B closure (checked by grep over `DirectedDistances`: no clash for `walkLaw`, `uniformStep`, `IsBusemann`, `scalingPath`, `evalAt`, `relQuiver`, `sdpRel`, `sdpInd`, `matedRel`, `IsTwoSidedPlanarBM`, `IsBrownianRealOn`, `IsCouplingSeq`, `GoodEvent`, `CompEvent`, `KMTMoment`, `NCMatching`, `msRel`, `imsRel`, `prefixList`, `tauOf`, `EEvent`).

### B. Need the author

* **B1 Thm 1.6: the limit predicate.** `IsStrictStableUpwardLevyLaw (3/2) μ` is a new *definition* in the statement (process-level: independent and stationary increments, `X_t =d t^{2/3} X_1`, non-degenerate, mean zero, a.s. no negative jump), with `∃ μ` in the theorem. Alternatives: (a) DLQG1 style: partition characteristic function `StablePartitionLaw (c |u|^{3/2}(1 − i tan(3π/4) sign u))` plus a separate "only upward jumps" clause (literal difference from the paper: no Lévy process in the statement; needs the equivalence as a lemma); (b) process-level scaling `(c^{-1/α} X_{ct})_t =d (X_t)_t` instead of the one-marginal scaling (more literal, needs a re-parametrisation map on `CadlagLocalZero`). Recommendation: the proposed predicate (faithful to "strictly stable Lévy process with only upward jumps", no characteristic function, equivalence to (a)/(b) a graph node). Also confirm `meanZero` stays (redundant but printed) and `nondegenerate` is accepted as the meaning of "3/2-stable".
* **B2 Lemma 2.18 replacement** (D1A §5 item 1; the anchor text changes). Proposed: **`lemma_2_18_corrected`** = (A) `0 < C_{ℓ,r} < ∞` for all `ℓ, r` ∧ (C) for `ℓ = 0` the printed identity (`C_{0,r} = 4 P[E_{0,r}]`, conditional law of `m_{τ−1}` is the Boltzmann law); optionally **`lemma_2_18_restricted`** = (B) the true statement for all `ℓ` (law given `E_{ℓ,r}` = Boltzmann restricted to first-passage walks; `4 P[E_{ℓ,r}]` = its mass). Also confirm that `boltzmannLaw` (Def 2.17 transported to encoding walks, defined by counts of the carrier map, `C_{ℓ,r} := Σ_w 4^{-|w|} 1{counts}`) is the frozen definition. Recommendation: anchor (A)∧(C); add (B) only if the author wants the paper's τ-claim formalised in its true form (it is unused downstream, S3).
* **B3 Lemma 7.3 as a standalone anchor.** Hypotheses: the marginal laws of `IsCouplingSeq` and the exponential-moment bound (7.8) (`KMTMoment`), both the paper's own premises; readings: `c₀` depending only on `(p, b₀, b₁)` (uniform over couplings) and `∀ c ≥ c₀` ("chosen sufficiently large"). Weaker fallback: `∃ c` for a *given* coupling (all that Prop 7.2 uses). The stronger reading may need a longer proof (monotonicity in `c` fails for condition (3)); the author picks. Recommendation: stronger reading as the anchor, fall back to `∃ c` if the proof shows monotonicity fails.

### C. Unresolved carrier-dependent items (re-check when Revision 2 lands)

`prop_2_7`, `lemma_2_8`, `lemma_2_10`, `lemma_2_19`, `prop_4_4`, `thm_1_5` (via `FVtx`, `xv`), `thm_6_1/6_2/6_4`, `prop_7_1/7_2` (via `MVtx`, `dmRel`) mention carrier stubs only through the names in §2.6; no statement depends on the *representation* of vertices except through `Quiver` and `sdp`.

## 7. Final alignment check, commands

* Re-read of `review/plans/carriers.md` at the end of this task: **Revision 1 as corrected by D1A §5.** `carriers.md` (mtime 21:34, unchanged during this task, no "Revision 2" heading) had no Revision 2 section at the last check; `.lake/probes/D1/Rev2*.lean` shows the author's work in progress, which was *not* read (not mine). Names used are those of `carriers.md` §5 (`mullinMap`, `encodingWalk`/`f3`, `LV`/`UV`, `x k`, `leftGeodesicMap`/`rightGeodesicMap`→`leftCutMap`/`rightCutMap`) plus the D1A §5 representation changes; all are stubs listed in §2.6. If Revision 2 renames anything, only §2.6's table and the stub block of Appendix A change.
* Commands (from `P = ~/directed-distance-ust`, `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`): `lake env lean .lake/probes/D2/All.lean` (the concatenation `Hdr + A1 + A2 + B1 + C1 + D1 + E1 + E2 + F1`): 0 errors, 65 `declaration uses sorry` warnings (anchors, carrier stubs, companion lemmas) and 1 `semireducible` linter note on `relQuiver`
  (production: mark `@[instance_reducible]`). Partial files `A1f`, `A2f`, `B1f`, `C1f`, `D1f`, `E1f`, `E2f` were compiled along the way. Wall time ≈ 1.5 s per file (DLQG1 `WholeLineGlueLaw` and Mathlib oleans are built).
* No `lake build`, `lake clean`, `lake update` was run; no DLQG1 module outside the already-built UNION-B closure was imported (`WholeLineGlueLaw`, `DirectedPath.Distance`; `floorStep_isCadlag`, `CadlagLocalZero`, `WholeLineCadlag`, `IsCadlag` come from that closure).
* `#print axioms`: not applicable (probe-only, all anchors `sorry`); the production anchors are `DRAFT_SORRY` by the freeze procedure and have no proofs here.
* The probe files `.lake/probes/D2/*` are deleted after this document is complete (§ below lists the final file state).

## Appendix A. The elaborated module (verbatim; `All.lean` of the deleted probe directory)


```lean
module
public import DirectedDistances.Probability.WholeLineGlueLaw
public import DirectedDistances.DirectedPath.Distance
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Constructions.Pi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology
open DirectedDistances DirectedDistances.Probability
namespace D2

/-! ## Walk carrier -/
inductive Step | e1 | e2 | n1 | n2
  deriving DecidableEq, Inhabited

instance : Fintype Step := ⟨{.e1, .e2, .n1, .n2}, by intro x; cases x <;> simp⟩

def Step.vec : Step → ℤ × ℤ
  | .e1 => (1,0) | .e2 => (0,1) | .n1 => (-1,0) | .n2 => (0,-1)

instance : MeasurableSpace Step := ⊤
instance : MeasurableSingletonClass Step := ⟨fun _ => trivial⟩
instance : DiscreteMeasurableSpace Step := ⟨fun _ => trivial⟩

noncomputable def uniformStep : Measure Step := uniformOn (Set.univ : Set Step)
instance : IsProbabilityMeasure uniformStep :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

noncomputable def walkLaw : Measure (ℕ → Step) := Measure.infinitePi fun _ => uniformStep
instance : IsProbabilityMeasure walkLaw := by unfold walkLaw; infer_instance

example : iIndepFun (fun (n : ℕ) (ω : ℕ → Step) => ω n) walkLaw :=
  iIndepFun_infinitePi (P := fun _ : ℕ => uniformStep) (X := fun _ x => x) (fun _ => measurable_id)
example (n : ℕ) : walkLaw.map (fun ω => ω n) = uniformStep := Measure.infinitePi_map_eval _ n
example (xs : Fin 3 → Step) : walkLaw {ω | ∀ i : Fin 3, ω i = xs i} = (1/4:ℝ≥0∞)^3 := by sorry

def walkPos (ω : ℕ → Step) (k : ℕ) : ℤ × ℤ := ∑ j ∈ Finset.range k, (ω j).vec
def walkL (ω : ℕ → Step) (k : ℕ) : ℤ := (walkPos ω k).1
def walkR (ω : ℕ → Step) (k : ℕ) : ℤ := (walkPos ω k).2

/-- Def 3.3: simultaneous running minimum times -/
def simRunMinTimes (ω : ℕ → Step) : Set ℕ :=
  {n | 1 ≤ n ∧ (∀ j ≤ n, walkL ω n ≤ walkL ω j) ∧ (∀ j ≤ n, walkR ω n ≤ walkR ω j)}

/-- Prop 3.5 -/
theorem prop_3_5 : ∀ᵐ ω ∂walkLaw, (simRunMinTimes ω).Infinite := sorry


def prefixList (ω : ℕ → Step) (n : ℕ) : List Step := List.ofFn fun i : Fin n => ω i
def listSeq (xs : List Step) : ℕ → Step := fun i => xs.getD i default



/-! ## STUB: infinite-map carrier (to be replaced by the carrier API; names as in carriers.md §5 / D1A §5) -/
def FVtx (ω : ℕ → Step) : Type := sorry
instance (ω : ℕ → Step) : Quiver.{0} (FVtx ω) := sorry
/-- `x_k`, `k ∈ ℤ`, as a total function valued in `Option` (some iff the vertex exists) -/
def xv (ω : ℕ → Step) (k : ℤ) : Option (FVtx ω) := sorry

/-! ## Busemann function (Thm 1.5) -/
def IsBusemann (ω : ℕ → Step) (X : ℤ → ℤ) : Prop :=
  X 0 = 0 ∧ ∀ (k k' : ℤ) (a b : FVtx ω), xv ω k = some a → xv ω k' = some b →
    ∀ w : ℕ → FVtx ω, Function.Injective w →
      (∀ j, sdp a (w j) ≠ ⊤ ∧ sdp b (w j) ≠ ⊤) →
      ∃ J : ℕ, ∀ j ≥ J, X k' - X k = ((sdp b (w j)).toNat : ℤ) - ((sdp a (w j)).toNat : ℤ)

theorem thm_1_5 : ∀ᵐ ω ∂walkLaw, ∃! X : ℤ → ℤ, IsBusemann ω X := sorry

open Classical in
noncomputable def busemann (ω : ℕ → Step) : ℤ → ℤ :=
  if h : ∃! X : ℤ → ℤ, IsBusemann ω X then h.choose else fun _ => 0

noncomputable def busemannIncr (ω : ℕ → Step) (k : ℤ) : ℤ := busemann ω k - busemann ω (k - 1)

/-! ## Thm 1.7 -/
theorem thm_1_7_1 : iIndepFun (fun (k : ℤ) (ω : ℕ → Step) => busemannIncr ω k) walkLaw := sorry
theorem thm_1_7_2 :
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ω => busemannIncr ω k) (fun ω => busemannIncr ω 1) walkLaw walkLaw) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ω => busemannIncr ω k) (fun ω => busemannIncr ω 0) walkLaw walkLaw) := sorry
theorem thm_1_7_3 : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x →
    walkLaw.real {ω | (busemannIncr ω 1 : ℝ) ≤ -x} ≤ Real.exp (-(c * x)) := sorry
theorem thm_1_7_4 : ∀ᵐ ω ∂walkLaw, ∀ k : ℤ, k ≤ 0 → busemannIncr ω k ≤ 1 := sorry

/-! ## Thm 1.8 -/
theorem thm_1_8 :
    (Integrable (fun ω => (busemannIncr ω 1 : ℝ)) walkLaw ∧ ∫ ω, (busemannIncr ω 1 : ℝ) ∂walkLaw = 0) ∧
    (Integrable (fun ω => (busemannIncr ω 0 : ℝ)) walkLaw ∧ ∫ ω, (busemannIncr ω 0 : ℝ) ∂walkLaw = 0) ∧
    ∃ c : ℝ, 0 < c ∧
      ((fun x : ℝ => walkLaw.real {ω | x ≤ (busemannIncr ω 1 : ℝ)} - c * x ^ (-(3/2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3/2 : ℝ))) ∧
      ((fun x : ℝ => walkLaw.real {ω | (busemannIncr ω 0 : ℝ) ≤ -x} - c * x ^ (-(3/2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3/2 : ℝ))) := sorry

/-! ## Thm 1.6 -/
/-- time-`t` value of a path on `[0,∞)`, `0` for `t < 0` (so a total function) -/
noncomputable def evalAt (t : ℝ) (x : CadlagLocalZero) : ℝ := x.1.1 ⟨max t 0, le_max_right _ _⟩

/-- `μ` is the law (on cadlag paths `[0,∞) → ℝ` started at `0`) of a strictly `α`-stable
Lévy process with mean zero and only upward jumps. -/
structure IsStrictStableUpwardLevyLaw (α : ℝ) (μ : Measure CadlagLocalZero) : Prop where
  isProb : IsProbabilityMeasure μ
  indepIncr : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t →
    iIndepFun (fun (j : Fin n) (x : CadlagLocalZero) => evalAt (t j.succ) x - evalAt (t j.castSucc) x) μ
  stationaryIncr : ∀ s h : ℝ, 0 ≤ s → 0 ≤ h →
    μ.map (fun x => evalAt (s + h) x - evalAt s x) = μ.map (evalAt h)
  strictlyStable : ∀ t : ℝ, 0 < t → μ.map (evalAt t) = μ.map (fun x => t ^ (1 / α) * evalAt 1 x)
  nondegenerate : μ {x | evalAt 1 x ≠ 0} ≠ 0
  meanZero : Integrable (evalAt 1) μ ∧ ∫ x, evalAt 1 x ∂μ = 0
  upwardJumps : ∀ᵐ x ∂μ, ∀ t : Set.Ici (0 : ℝ), Function.leftLim x.1.1 t ≤ x.1.1 t

/-- `k^{-2/3} X(⌊k t⌋)`, with `k` replaced by `k+1` so that it is positive. -/
noncomputable def scalingPath (X : ℤ → ℤ) (k : ℕ) : WholeLineCadlag :=
  ⟨fun t => (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * (X ⌊((k + 1 : ℕ) : ℝ) * t⌋ : ℝ),
    floorStep_isCadlag (fun j => (X j : ℝ)) _ ((k + 1 : ℕ) : ℝ) (by positivity)⟩

theorem thm_1_6 :
    ∃ μ : ProbabilityMeasure CadlagLocalZero,
      IsStrictStableUpwardLevyLaw (3 / 2) (μ : Measure CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : ℕ → Step) => scalingPath (busemann ω) k) atTop
        wholeLineGlueZero (fun _ => walkLaw)
        ((μ : Measure CadlagLocalZero).prod (μ : Measure CadlagLocalZero)) := sorry



/-! ## generic directed-map helpers (multiplicity-free convention, D1A-10) -/
/-- the quiver with one arrow `a → b` iff `r a b` -/
def relQuiver {V : Type} (r : V → V → Prop) : Quiver.{0} V := ⟨fun a b => PLift (r a b)⟩
/-- shortest directed distance in the directed graph with adjacency `r` -/
noncomputable def sdpRel {V : Type} (r : V → V → Prop) (a b : V) : ℕ∞ :=
  @DirectedDistances.sdp V (relQuiver r) a b
/-- vertices `{1,…,n} ⊂ ℤ` -/
abbrev Vert (n : ℕ) : Type := {k : ℤ // 1 ≤ k ∧ k ≤ n}
/-- induced submap on `{1..n}` of a directed graph on `ℤ` (`G_{0,n}` of the paper) -/
def indRel (r : ℤ → ℤ → Prop) (n : ℕ) : Vert n → Vert n → Prop := fun a b => r a.1 b.1
/-- `sdp` in the induced map `{1..n}` between integers `1 ≤ i ≤ n`, `1 ≤ j ≤ n`, as `ℝ≥0∞` -/
noncomputable def sdpInd (r : ℤ → ℤ → Prop) (n : ℕ) (i j : ℤ) : ℕ∞ :=
  if h : 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n then sdpRel (indRel r n) ⟨i, h.1, h.2.1⟩ ⟨j, h.2.2.1, h.2.2.2⟩ else ⊤

/-- the two-sided mated-CRT edge condition (1.11) for one path `B` -/
def matedCond (B : ℝ → ℝ) (i j : ℤ) : Prop :=
  max (sInf (B '' Set.Icc ((i : ℝ) - 1) i)) (sInf (B '' Set.Icc ((j : ℝ) - 1) j)) ≤
    sInf (B '' Set.Icc (i : ℝ) ((j : ℝ) - 1))
/-- orientation of `G_{-∞,∞}`: `i → j` iff `i < j` and (1.11) holds for `L` or for `R` -/
def matedRel (L R : ℝ → ℝ) (i j : ℤ) : Prop := i < j ∧ (matedCond L i j ∨ matedCond R i j)

/-! ## two-sided planar Brownian motion -/
open ProbabilityTheory in
structure IsTwoSidedPlanarBM {Ω : Type*} [MeasurableSpace Ω] (L R : ℝ → Ω → ℝ) (P : Measure Ω) : Prop where
  brownian : ∀ (c s : Bool), IsBrownianReal
    (fun (t : ℝ≥0) ω => (if c then L else R) (if s then (t : ℝ) else -(t : ℝ)) ω) P
  indep : iIndepFun (fun (i : Bool × Bool) ω (t : ℝ≥0) =>
    (if i.1 then L else R) (if i.2 then (t : ℝ) else -(t : ℝ)) ω) P

/-- Thm 1.12 -/
theorem thm_1_12 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L R : ℝ → Ω → ℝ) (hB : IsTwoSidedPlanarBM L R P) (p : ℝ) (hp : 0 < p) :
    (fun n : ℕ => P.real {ω | ¬ (
        (∃ i j : ℤ, 1 ≤ i ∧ i ≤ j ∧ j ≤ n ∧
          ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤
            (sdpInd (matedRel (L · ω) (R · ω)) n i j : ℝ≥0∞)) ∧
        (∀ i j : ℤ, 1 ≤ i → i ≤ j → j ≤ n →
          (sdpInd (matedRel (L · ω) (R · ω)) n i j : ℝ≥0∞) ≤
            ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := sorry

/-! ## meandric systems -/
def NCMatching (N : ℕ) : Type :=
  {U : Fin N → Fin N // (∀ i, U (U i) = i) ∧ (∀ i, U i ≠ i) ∧
    ∀ a b : Fin N, a < b → b < U a → U a < U b → False}
instance (N : ℕ) : Finite (NCMatching N) := Subtype.finite
instance (N : ℕ) : MeasurableSpace (NCMatching N) := ⊤
instance (N : ℕ) : MeasurableSingletonClass (NCMatching N) := ⟨fun _ => trivial⟩
instance (n : ℕ) : Nonempty (NCMatching (2 * n)) := sorry   -- mechanical lemma (non-vacuity of Def 1.9); false for odd N

/-- uniform law on pairs (upper, lower) of arc diagrams of size `n` -/
noncomputable def uniformMS (n : ℕ) : Measure (NCMatching (2 * n) × NCMatching (2 * n)) :=
  uniformOn Set.univ
instance (n : ℕ) : IsProbabilityMeasure (uniformMS n) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
/-- orientation of `MS_n` (Def 1.9): `a → b` iff `a < b` and `b = a+1` (segment) or an arc joins them;
 multiplicities are irrelevant for `sdp`. -/
def msRel {N : ℕ} (U V : Fin N → Fin N) (a b : Fin N) : Prop :=
  a < b ∧ (b.val = a.val + 1 ∨ U a = b ∨ V a = b)

/-- Thm 1.10 -/
theorem thm_1_10 (p : ℝ) (hp : 0 < p) :
    (fun n : ℕ => (uniformMS n).real {m | ¬ (
        (∃ i j : Fin (2 * n), i ≤ j ∧
          ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤
            (sdpRel (msRel m.1.1 m.2.1) i j : ℝ≥0∞)) ∧
        (∀ i j : Fin (2 * n), i ≤ j →
          (sdpRel (msRel m.1.1 m.2.1) i j : ℝ≥0∞) ≤
            ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := sorry



/-! ## STUB: finite directed Mullin map carrier (names to be aligned with carriers.md §5 / Revision 2) -/
/-- vertices of `m_{0,n}` (red vertices of `t_n`) for the walk `xs` -/
def MVtx (xs : List Step) : Type := sorry
/-- orientation `E_{0,n}` as a quiver (arrows = oriented darts incl. black, no half edges) -/
instance (xs : List Step) : Quiver.{0} (MVtx xs) := sorry
/-- `u_i`, the red vertex at time `i` (`i ≤ |xs|`; junk beyond) -/
def MVtx.u (xs : List Step) (i : ℕ) : MVtx xs := sorry
/-- `V(m_{0,n})`, `V̄(m_{0,n})` -/
def MVtx.LV (xs : List Step) : Set (MVtx xs) := sorry
def MVtx.UV (xs : List Step) : Set (MVtx xs) := sorry

noncomputable abbrev sdpE {V : Type} [Quiver.{0} V] (a b : V) : ℝ≥0∞ := (DirectedDistances.sdp a b : ℕ∞)

/-- `max_{0≤i≤j≤n} sdp(u_i,u_j) ≥ x`, as an existence statement -/
def BigDist (xs : List Step) (x : ℝ) : Prop :=
  ∃ i j : ℕ, i ≤ j ∧ j ≤ xs.length ∧ ENNReal.ofReal x ≤ sdpE (MVtx.u xs i) (MVtx.u xs j)

/-- Thm 6.1 -/
theorem thm_6_1 : ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧ ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C →
    walkLaw.real {ω | BigDist (prefixList ω n) (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2)} ≤
      c₃ * Real.exp (-(c₄ * C ^ (3 / 4 : ℝ))) := sorry

/-- quadrant excursions of length `2n`: both coordinates `≥ 0`, ending at `(0,0)` -/
def IsQuadrantExcursion {m : ℕ} (w : Fin m → Step) : Prop :=
  (∀ k : ℕ, k ≤ m → 0 ≤ (walkPos (fun i => if h : i < m then w ⟨i, h⟩ else default) k).1 ∧
      0 ≤ (walkPos (fun i => if h : i < m then w ⟨i, h⟩ else default) k).2) ∧
  walkPos (fun i => if h : i < m then w ⟨i, h⟩ else default) m = (0, 0)

/-- law of the directed UST map with `n` edges: uniform quadrant excursion of length `2n` (R1) -/
noncomputable def ustWalkLaw (n : ℕ) : Measure (Fin (2 * n) → Step) :=
  uniformOn {w | IsQuadrantExcursion w}

/-- Thm 6.2 -/
theorem thm_6_2 : ∃ c₅ c₆ : ℝ, 0 < c₅ ∧ 0 < c₆ ∧ ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C →
    (ustWalkLaw n).real {w | ∃ x y : MVtx (List.ofFn w),
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) ≤ sdpE x y} ≤
      c₅ * Real.exp (-(c₆ * C ^ (3 / 4 : ℝ))) := sorry

/-- Thm 6.4 (joint) -/
theorem thm_6_4 : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ A : ℝ, 1 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    walkLaw.real {ω | ¬ (
      (∀ v ∈ MVtx.LV (prefixList ω n), ∃ w ∈ MVtx.UV (prefixList ω n),
          sdpE v w ≤ ENNReal.ofReal (A * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∃ v ∈ MVtx.LV (prefixList ω n),
          ENNReal.ofReal (A⁻¹ * (n : ℝ) ^ (1 / 3 : ℝ)) ≤ sdpE (MVtx.u (prefixList ω n) 0) v))} ≤ δ := sorry

/-! ## STUB: discrete mated map -/
/-- orientation of `DM_{0,∞}` on dual vertices `k* ↔ k ≥ 1`, from the walk `xs` (dual cubic map of `t_n`) -/
def dmRel (xs : List Step) (a b : ℤ) : Prop := sorry

/-- Prop 7.1 -/
theorem prop_7_1 (p : ℝ) (hp : 0 ≤ p) : ∃ c : ℝ, 0 < c ∧
    (fun n : ℕ => walkLaw.real {ω | ¬ (
      (∀ a b : ℕ, 1 ≤ a → a < b → b ≤ n →
        sdpE (MVtx.u (prefixList ω n) a) (MVtx.u (prefixList ω n) b) ≤
          (sdpInd (dmRel (prefixList ω n)) n a b : ℝ≥0∞)) ∧
      ((sdpInd (dmRel (prefixList ω n)) n 1 n : ℝ≥0∞) ≤
        ENNReal.ofReal (c * Real.log n) *
          (sdpE (MVtx.u (prefixList ω n) 0) (MVtx.u (prefixList ω n) n) + 1)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := sorry


open scoped Classical

def stepSeq {n : ℕ} (z : Fin n → Step) : ℕ → Step := fun i => if h : i < n then z ⟨i, h⟩ else default

noncomputable def uniformBB : Measure (Bool × Bool) := uniformOn Set.univ
instance : IsProbabilityMeasure uniformBB := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- position of the walk `(msl, msr)` with `±1` steps -/
def sgn (b : Bool) : ℤ := if b then 1 else -1
def msPos {n : ℕ} (s : Fin n → Bool × Bool) (k : ℕ) : ℤ × ℤ :=
  (∑ j : Fin n with j.val < k, sgn (s j).1, ∑ j : Fin n with j.val < k, sgn (s j).2)

/-- (7.7): edge `i → j` of `IMS` for two integer-time paths `A`, `B` -/
def imsCond (A : ℕ → ℤ) (i j : ℤ) : Prop :=
  A (i - 1).toNat = A j.toNat ∧ ∀ k : ℤ, i ≤ k → k ≤ j - 1 → A j.toNat < A k.toNat
def imsRel (A B : ℕ → ℤ) (i j : ℤ) : Prop :=
  i < j ∧ (j = i + 1 ∨ imsCond A i j ∨ imsCond B i j)

/-- `IsBrownianReal` restricted to the time window `[0,T]` -/
structure IsBrownianRealOn {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  hasLaw : ∀ I : Finset ℝ≥0, (∀ t ∈ I, t ≤ T) →
    HasLaw (fun ω => I.restrict (B · ω)) (BrownianReal.projectiveFamily I) P
  cont : ∀ᵐ ω ∂P, ContinuousOn (B · ω) {t | t ≤ T}

/-- A sequence of couplings of `Z|[0,n]` (SRW on `ℤ²`), `Z̃|[0,n]` (pair of independent SRWs on `ℤ`) and
`B|[0,n]` (planar BM). -/
structure IsCouplingSeq {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool)
    (L R : ∀ n, ℝ≥0 → Ω n → ℝ) : Prop where
  prob : ∀ n, IsProbabilityMeasure (P n)
  hZ : ∀ n, HasLaw (Z n) (Measure.pi fun _ : Fin n => uniformStep) (P n)
  hS : ∀ n, HasLaw (S n) (Measure.pi fun _ : Fin n => uniformBB) (P n)
  hL : ∀ n : ℕ, IsBrownianRealOn (n : ℝ≥0) (L n) (P n)
  hR : ∀ n : ℕ, IsBrownianRealOn (n : ℝ≥0) (R n) (P n)
  hLR : ∀ n, IndepFun (fun ω t => L n t ω) (fun ω t => R n t ω) (P n)

/-- the event of (7.8) at `(n, i, j)` -/
noncomputable def CompEvent (n : ℕ) (c : ℝ) (z : Fin n → Step) (s : Fin n → Bool × Bool) (bl br : ℝ≥0 → ℝ) : Prop :=
  ∀ i j : ℤ, 1 ≤ i → i < j → j ≤ n →
    ((ENNReal.ofReal (c⁻¹ * ((Real.log n) ^ 3)⁻¹) * (sdpInd (dmRel (List.ofFn z)) n i j : ℝ≥0∞) ≤
        (sdpInd (imsRel (fun k => (msPos s k).1) (fun k => (msPos s k).2)) n i j : ℝ≥0∞) ∧
      (sdpInd (imsRel (fun k => (msPos s k).1) (fun k => (msPos s k).2)) n i j : ℝ≥0∞) ≤
        ENNReal.ofReal (c * (Real.log n) ^ 3) * (sdpInd (dmRel (List.ofFn z)) n i j : ℝ≥0∞)) ∧
     (ENNReal.ofReal (c⁻¹ * ((Real.log n) ^ 3)⁻¹) * (sdpInd (dmRel (List.ofFn z)) n i j : ℝ≥0∞) ≤
        (sdpInd (matedRel (fun t => bl t.toNNReal) (fun t => br t.toNNReal)) n i j : ℝ≥0∞) ∧
      (sdpInd (matedRel (fun t => bl t.toNNReal) (fun t => br t.toNNReal)) n i j : ℝ≥0∞) ≤
        ENNReal.ofReal (c * (Real.log n) ^ 3) * (sdpInd (dmRel (List.ofFn z)) n i j : ℝ≥0∞)))
where dmRelW (z : Fin n → Step) := dmRel (List.ofFn z)


/-- Prop 7.2 -/
theorem prop_7_2 :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool) (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      IsCouplingSeq P Z S L R ∧
      ∀ p : ℝ, 0 < p → ∃ c : ℝ, 0 < c ∧
        (fun n : ℕ => (P n).real {ω | ¬ CompEvent n c (Z n ω) (S n ω) (L n · ω) (R n · ω)})
          =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := sorry

/-- the event `E^n(c)` of (7.9)-(7.13) (Lemma 7.3); `j` below ranges over `j ≥ 1` (see open question) -/
noncomputable def eucl (a b : ℝ × ℝ) : ℝ := Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)

def Cond3 (n : ℕ) (c : ℝ) (b : ℝ≥0 → ℝ) : Prop :=
  ∀ i₁ i₂ : ℕ, i₁ < i₂ → i₂ ≤ n →
    (∀ t : ℝ≥0, (i₁ : ℝ) ≤ t → (t : ℝ) ≤ i₂ → -(6 * c * Real.log n) ≤ b t - b i₁) →
    |b i₂ - b i₁| ≤ 6 * c * Real.log n →
    (((Finset.Icc i₁ i₂).filter (fun j : ℕ => 1 ≤ j ∧
        sInf ((fun t : ℝ≥0 => b t - b i₁) '' {t | (j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j}) ≤ 7 * c * Real.log n)).card : ℝ)
      ≤ c ^ 3 * (Real.log n) ^ 3

def GoodEvent (n : ℕ) (c : ℝ) (z : Fin n → Step) (s : Fin n → Bool × Bool) (bl br : ℝ≥0 → ℝ) : Prop :=
  (∀ j : ℕ, j ≤ n →
      eucl (Real.sqrt 2 * (walkL (stepSeq z) j), Real.sqrt 2 * (walkR (stepSeq z) j)) (bl j, br j) ≤ c / 10 * Real.log n ∧
      eucl (((msPos s j).1 : ℝ), ((msPos s j).2 : ℝ)) (bl j, br j) ≤ c / 10 * Real.log n) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ u v : ℝ≥0, (i : ℝ) - 1 ≤ u → (u : ℝ) ≤ i → (i : ℝ) - 1 ≤ v → (v : ℝ) ≤ i →
      eucl (bl u, br u) (bl v, br v) ≤ Real.log n) ∧
  Cond3 n c bl ∧ Cond3 n c br

/-- exponential moment (7.8) of a coupling sequence -/
def KMTMoment {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool)
    (L R : ∀ n, ℝ≥0 → Ω n → ℝ) (b₀ b₁ : ℝ) : Prop :=
  (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
      eucl (Real.sqrt 2 * (walkL (stepSeq (Z n ω)) j), Real.sqrt 2 * (walkR (stepSeq (Z n ω)) j))
        (L n j ω, R n j ω))) ∂(P n) ≤ ENNReal.ofReal (C * (n : ℝ) ^ b₁)) ∧
  (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
      eucl (((msPos (S n ω) j).1 : ℝ), ((msPos (S n ω) j).2 : ℝ)) (L n j ω, R n j ω))) ∂(P n)
        ≤ ENNReal.ofReal (C * (n : ℝ) ^ b₁))

/-- Lemma 7.3 ([GHS20, Lemma 2.2]) -/
theorem lemma_7_3 (b₀ b₁ : ℝ) (hb₀ : 0 < b₀) (p : ℝ) (hp : 0 < p) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool) (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      IsCouplingSeq P Z S L R → KMTMoment P Z S L R b₀ b₁ →
      ∀ c : ℝ, c₀ ≤ c →
        (fun n : ℕ => (P n).real {ω | ¬ GoodEvent n c (Z n ω) (S n ω) (L n · ω) (R n · ω)})
          =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) := sorry


open scoped Classical

/-! ## Carrier fragments copied from carriers.md Appendix A (PMap/MData) and stubs for the rest -/
structure PMap (D : Type) where
  alp : D → D
  sig : D → D
  sigInv : D → D
  alp_invol : ∀ d, alp (alp d) = d
  sig_sigInv : ∀ d, sig (sigInv d) = d
  sigInv_sig : ∀ d, sigInv (sig d) = d

structure MData (D : Type) extends PMap D where
  tree : D → Bool
  tree_alp : ∀ d, tree (alp d) = tree d
  tree_full : ∀ d, tree d = true → alp d ≠ d
  c1 : D
  c2 : D
  vbar : D
  ebar : Option D

/-- STUB: intrinsic Mullin map (Def 2.5, with the S1-P2 repair "the arc is a simple path") -/
def MData.IsMullin {D : Type} (m : MData D) : Prop := sorry
/-- STUB: size (Def 2.5) -/
def MData.size {D : Type} (m : MData D) : ℕ := sorry
/-- STUB: `f3`, the encoding walk (Def 2.6) -/
def MData.encodingWalk {D : Type} (m : MData D) : List Step := sorry
/-- STUB: orientation `E_m` (Def 2.9), as a set of darts -/
def MData.orient {D : Type} (m : MData D) : Set D := sorry
/-- STUB: the four boundary counts `#∂_L, #∂^L, #∂_R, #∂^R` (yellow, red, purple, blue) -/
def MData.cntLL {D : Type} (m : MData D) : ℕ := sorry
def MData.cntUL {D : Type} (m : MData D) : ℕ := sorry
def MData.cntLR {D : Type} (m : MData D) : ℕ := sorry
def MData.cntUR {D : Type} (m : MData D) : ℕ := sorry
/-- STUB: `f2 ∘ f1` -/
def MDart (xs : List Step) : Type := sorry
def mullinMap (xs : List Step) : MData (MDart xs) := sorry

/-- isomorphism of Mullin maps (all six data) -/
def MData.Iso {D D' : Type} (m : MData D) (m' : MData D') : Prop :=
  ∃ e : D ≃ D', (∀ d, e (m.alp d) = m'.alp (e d)) ∧ (∀ d, e (m.sig d) = m'.sig (e d)) ∧
    (∀ d, m'.tree (e d) = m.tree d) ∧ e m.c1 = m'.c1 ∧ e m.c2 = m'.c2 ∧ e m.vbar = m'.vbar ∧
    m.ebar.map e = m'.ebar
/-- isomorphism of the unmarked data `(M̄, T, C¹, C²)` given by an explicit bijection -/
def MData.UnmarkedIsoVia {D D' : Type} (m : MData D) (m' : MData D') (e : D ≃ D') : Prop :=
  (∀ d, e (m.alp d) = m'.alp (e d)) ∧ (∀ d, e (m.sig d) = m'.sig (e d)) ∧
    (∀ d, m'.tree (e d) = m.tree d) ∧ e m.c1 = m'.c1 ∧ e m.c2 = m'.c2

/-- Prop 2.7 (AUTO-1 form): `f3 ∘ f2 ∘ f1 = id`, `f2 ∘ f1` lands in the intrinsic Mullin maps of
the right size, and every intrinsic Mullin map is isomorphic to `f2 (f1 (f3 m))`. -/
theorem prop_2_7 :
    (∀ xs : List Step, (mullinMap xs).IsMullin ∧ (mullinMap xs).size = xs.length ∧
        (mullinMap xs).encodingWalk = xs) ∧
    (∀ {D : Type} (m : MData D), m.IsMullin →
        m.encodingWalk.length = m.size ∧ MData.Iso m (mullinMap m.encodingWalk)) := sorry

/-- Lemma 2.8 (2.12): the four boundary counts in terms of the walk minima -/
theorem lemma_2_8 (xs : List Step) :
    let ω : ℕ → Step := listSeq xs
    let n := xs.length
    ((mullinMap xs).cntLL : ℤ) = - (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (walkL ω) ∧
    ((mullinMap xs).cntLR : ℤ) = - (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (walkR ω) ∧
    ((mullinMap xs).cntUL : ℤ) = walkL ω n - (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (walkL ω) ∧
    ((mullinMap xs).cntUR : ℤ) = walkR ω n - (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (walkR ω) := sorry


open scoped Classical

/-! ## Lemma 2.10 -/
noncomputable def uniformWalk (n : ℕ) : Measure (Fin n → Step) := Measure.pi fun _ => uniformStep
/-- STUB: index of `v̄` along the arc `ba` (`0 ≤ · ≤ |ba|`, canonical, D1A-7) -/
def MData.vIdx {D : Type} (m : MData D) : ℕ := sorry
/-- STUB: `0` if `ē = ∅`, otherwise the rank of `ē` among the half edges in clockwise order from `C²` -/
def MData.eIdx {D : Type} (m : MData D) : ℕ := sorry
/-- STUB: `|ba|` (number of arc edges) and number `H` of half edges -/
def MData.arcLen {D : Type} (m : MData D) : ℕ := sorry
def MData.halfCount {D : Type} (m : MData D) : ℕ := sorry
/-- STUB: a canonical representative of the unmarked data `(M̄,T,C¹,C²)` (`v̄` := first arc vertex, `ē := ∅`),
as a walk (`f3` of the re-marked map) -/
def unmarkedKey (xs : List Step) : List Step := sorry

theorem lemma_2_10 (n : ℕ) :
    (∀ w w' : Fin n → Step, ∀ e : MDart (List.ofFn w) ≃ MDart (List.ofFn w'),
        (mullinMap (List.ofFn w)).UnmarkedIsoVia (mullinMap (List.ofFn w')) e →
        ∀ d, d ∈ (mullinMap (List.ofFn w)).orient ↔ e d ∈ (mullinMap (List.ofFn w')).orient) ∧
    (∀ k : List Step, uniformWalk n {w | unmarkedKey (List.ofFn w) = k} ≠ 0 →
      ∀ i j : ℕ, ∀ w₀ : Fin n → Step, unmarkedKey (List.ofFn w₀) = k →
        i ≤ (mullinMap (List.ofFn w₀)).arcLen → j ≤ (mullinMap (List.ofFn w₀)).halfCount →
        (uniformWalk n)[| {w | unmarkedKey (List.ofFn w) = k}]
          {w | (mullinMap (List.ofFn w)).vIdx = i ∧ (mullinMap (List.ofFn w)).eIdx = j}
          = ((((mullinMap (List.ofFn w₀)).arcLen + 1) * ((mullinMap (List.ofFn w₀)).halfCount + 1) : ℕ) : ℝ≥0∞)⁻¹) := sorry

/-! ## Def 2.17 (Boltzmann Mullin map) as a law on encoding walks -/
instance : MeasurableSpace (List Step) := ⊤
instance : MeasurableSingletonClass (List Step) := ⟨fun _ => trivial⟩

/-- `4^{-n}` if the map of `w` has boundary counts `(ℓ, r, 0, 0)`, else `0` -/
noncomputable def boltzmannWeight (ℓ r : ℕ) (w : List Step) : ℝ≥0∞ :=
  if (mullinMap w).cntLL = ℓ ∧ (mullinMap w).cntLR = r ∧ (mullinMap w).cntUL = 0 ∧ (mullinMap w).cntUR = 0
  then (4⁻¹ : ℝ≥0∞) ^ w.length else 0
noncomputable def boltzmannConst (ℓ r : ℕ) : ℝ≥0∞ := ∑' w : List Step, boltzmannWeight ℓ r w
/-- the law (2.18) of the encoding walk of `𝔪(ℓ,r)` -/
noncomputable def boltzmannLaw (ℓ r : ℕ) : Measure (List Step) :=
  (boltzmannConst ℓ r)⁻¹ • Measure.sum fun w => boltzmannWeight ℓ r w • Measure.dirac w

/-! ## Lemma 2.18 (corrected candidates) -/
/-- running minimum over `0..n` -/
def minTo (f : ℕ → ℤ) (n : ℕ) : ℤ := (Finset.range (n + 1)).inf' ⟨0, by simp⟩ f
/-- the condition (2.20) at time `n` -/
def TauCond (ω : ℕ → Step) (n : ℕ) : Prop :=
  1 ≤ n ∧ walkL ω n = minTo (walkL ω) (n - 1) - 1 ∧ walkR ω n = minTo (walkR ω) n
/-- `τ` (junk `0` if `τ = ∞`) -/
noncomputable def tauOf (ω : ℕ → Step) : ℕ := sInf {n | TauCond ω n}
/-- `E_{ℓ,r}` (2.21) -/
def EEvent (ℓ r : ℕ) : Set (ℕ → Step) :=
  {ω | (∃ n, TauCond ω n) ∧ walkL ω (tauOf ω - 1) = -(ℓ : ℤ) ∧ walkR ω (tauOf ω) = -(r : ℤ)}

/-- candidate (A)+(C): finiteness/positivity of `C_{ℓ,r}` and the printed identity for `ℓ = 0` -/
theorem lemma_2_18_corrected :
    (∀ ℓ r : ℕ, 0 < boltzmannConst ℓ r ∧ boltzmannConst ℓ r < ⊤) ∧
    (∀ r : ℕ, walkLaw (EEvent 0 r) ≠ 0 ∧ boltzmannConst 0 r = 4 * walkLaw (EEvent 0 r) ∧
      (walkLaw[| EEvent 0 r]).map (fun ω => prefixList ω (tauOf ω - 1)) = boltzmannLaw 0 r) := sorry

/-- candidate (B): the true restricted law, for all `ℓ, r` -/
def FirstPassage (ℓ r : ℕ) : Set (List Step) :=
  {w | ∃ ω ∈ EEvent ℓ r, tauOf ω = w.length + 1 ∧ prefixList ω w.length = w}
noncomputable def boltzmannLawFirst (ℓ r : ℕ) : Measure (List Step) :=
  (∑' w : List Step, (if w ∈ FirstPassage ℓ r then (4⁻¹ : ℝ≥0∞) ^ w.length else 0))⁻¹ •
    Measure.sum fun w => (if w ∈ FirstPassage ℓ r then (4⁻¹ : ℝ≥0∞) ^ w.length else 0) • Measure.dirac w
theorem lemma_2_18_restricted (ℓ r : ℕ) :
    walkLaw (EEvent ℓ r) ≠ 0 ∧
    (walkLaw[| EEvent ℓ r]).map (fun ω => prefixList ω (tauOf ω - 1)) = boltzmannLawFirst ℓ r ∧
    4 * walkLaw (EEvent ℓ r) = ∑' w : List Step, (if w ∈ FirstPassage ℓ r then (4⁻¹ : ℝ≥0∞) ^ w.length else 0) := sorry

/-! ## Lemma 2.19 -/
/-- STUB: `|P|`, the length of the leftmost geodesic `x¹ → x²` of `(m,E_m)`, as a function of the walk -/
def geoLen (w : List Step) : ℕ∞ := sorry
/-- STUB: left/right cut maps (Def 2.15 with the corrections of D1A-2, marks `x²`, `∅`) -/
def LDart (w : List Step) : Type := sorry
def RDart (w : List Step) : Type := sorry
def leftCutMap (w : List Step) : MData (LDart w) := sorry
def rightCutMap (w : List Step) : MData (RDart w) := sorry
/-- STUB: `E^L = E|_{M^L}` and `E^R = E|_{M^R}` with `P` singly oriented (Def 2.15), as sets of darts of the cut maps -/
def leftRestrictedOrient (w : List Step) : Set (LDart w) := sorry
def rightRestrictedOrient (w : List Step) : Set (RDart w) := sorry

theorem lemma_2_19 (ℓ r s : ℕ) :
    (∀ w : List Step, boltzmannWeight ℓ r w ≠ 0 →
      (leftCutMap w).orient = leftRestrictedOrient w ∧ (rightCutMap w).orient = rightRestrictedOrient w) ∧
    (boltzmannLaw ℓ r {w | geoLen w = s} ≠ 0 →
      ∀ a b : List Step,
        (boltzmannLaw ℓ r)[| {w | geoLen w = s}]
            {w | (leftCutMap w).encodingWalk = a ∧ (rightCutMap w).encodingWalk = b} =
          (boltzmannLaw ℓ r)[| {w | geoLen w = s}] {w | (leftCutMap w).encodingWalk = a} *
          (boltzmannLaw ℓ r)[| {w | geoLen w = s}] {w | (rightCutMap w).encodingWalk = b}) := sorry

/-! ## Prop 4.4 -/
/-- STUB: countable set of iso classes of finite directed maps with a marked boundary path -/
def DMapClass : Type := ℕ
instance : MeasurableSpace DMapClass := ⊤
/-- STUB: iso class of the directed submap `(gm_s^L, E_s^L)` (resp. `R`) of the left (right) geodesic map of `m_{0,∞}` -/
def leftGeoSub (ω : ℕ → Step) (s : ℕ) : DMapClass := sorry
def rightGeoSub (ω : ℕ → Step) (s : ℕ) : DMapClass := sorry

theorem prop_4_4 :
    IndepFun (fun (ω : ℕ → Step) (s : ℕ) => leftGeoSub ω s) (fun ω s => rightGeoSub ω s) walkLaw := sorry


open scoped Classical

/-! ## Non-vacuity / companion statements (all `sorry` here; these are graph nodes, not anchors) -/
/-- R2: existence of two-sided planar Brownian motion; makes Thm 1.12 non-vacuous -/
theorem exists_twoSidedPlanarBM :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (L R : ℝ → Ω → ℝ),
      IsTwoSidedPlanarBM L R P := sorry

/-- R2: KMT; makes Lemma 7.3 and Prop 7.2 non-vacuous -/
theorem exists_kmt_coupling : ∃ b₀ b₁ : ℝ, 0 < b₀ ∧
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool) (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      IsCouplingSeq P Z S L R ∧ KMTMoment P Z S L R b₀ b₁ := sorry

theorem quadrantExcursion_nonempty (n : ℕ) : {w : Fin (2 * n) → Step | IsQuadrantExcursion w}.Nonempty := sorry
instance (n : ℕ) : IsProbabilityMeasure (ustWalkLaw n) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _) (quadrantExcursion_nonempty n)

theorem boltzmannLaw_isProbabilityMeasure (ℓ r : ℕ) : IsProbabilityMeasure (boltzmannLaw ℓ r) := sorry

/-- measurability companions (AEMeasurability suffices) -/
theorem aemeasurable_busemannIncr (k : ℤ) : AEMeasurable (fun ω => busemannIncr ω k) walkLaw := sorry
theorem measurableSet_goodEvent_6_1 (n : ℕ) (x : ℝ) : MeasurableSet {ω : ℕ → Step | BigDist (prefixList ω n) x} := sorry
theorem measurable_leftGeoSub (s : ℕ) : Measurable fun ω => leftGeoSub ω s := sorry


end D2

```
