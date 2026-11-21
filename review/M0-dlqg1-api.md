# M0 — API survey of DLQG1 (BG25 Lean formalization) for reuse in the BGW formalization

Repo surveyed (read-only): `~/ext-src/dlqg1` = jacopoborga/DLQG1-bipolar-triangulations-Lean @ 5c4602b.
Lean `v4.36.0-rc2`, Mathlib rev `9d581dfff2e41de989072ea63abf3daf69311520` (tag `v4.36.0-rc2`), Lean module system.
All paths below are relative to `~/ext-src/dlqg1/DirectedDistances/` unless stated. NS = namespace.
Closure script: `/tmp/claude-636356804/-home-ewain/764ac799-278d-4fd9-af85-a143cf1c3674/scratchpad/closure.py`
(raw output: `.../scratchpad/closure_out.txt`). Mathlib itself is NOT on disk, so claims about what Mathlib provides are not checked here.

## 0. Bottom line (read this first)

1. **Almost everything probabilistic in DLQG1 is hard-wired to the KMSW 3-step lazy walk** (`ℕ → Fin 3`, steps (1,-1),(-1,0),(0,1); `iidCodeMeasure`, `codeWalk`, `wholePlaneIIDCodeMeasure`). Strong Markov, frontier independence, Pitman/cone estimates, FCLT for the walk, the Busemann function and infinite geodesics all live on that carrier. For BGW's 4-step (±e1, ±e2) Mullin walk only the *pattern* is reusable, not the declarations.
2. **Generic and directly reusable**: (a) quiver-level `sdp`/`ldp`/`IsShortest`/`IsLongest`/`Reachable` (`DirectedPath/*`, 1–6 modules, <700 lines, Mathlib `Quiver` only); (b) heavy-tail partial-sum **tightness in the J1 window topology** for iid sums with `P[|X|>x] ≤ C x^{-ν}` (ν∈(0,1) and ν∈(1,2) mean zero); (c) finite-dimensional convergence of normalized iid sums to skew-stable block/process vectors given a one-sided characteristic-function expansion; (d) "tight + fdd ⇒ weak convergence" in the J1 window space; (e) local-J1 topology on `{x : Ici 0 → ℝ // IsCadlag x}`, whole-line gluing `wholeLineGlueZero`, and laws-converge criteria; (f) the **Tauberian Proposition 6.1 / Lemma A.3** (ℕ-valued X, both cases); (g) generic independence/0-1/conditional-law lemmas (CutIndependence, Hewitt–Savage, Hoeffding for finite alphabets, backward-martingale factorization, two-sided independence).
3. **There is NO end-to-end "iid heavy-tailed walk ⇒ local-J1 convergence to a Lévy process" theorem.** BG25's Thm 1.6 is proved by Busemann-specific assembly (compactness of window laws + fdd identification), `Recursive/BusemannWindowLimitSDP.lean` (closure 385 modules / 110k lines). The pieces (b)(c)(d)(e) are generic; the assembly is not, and the **limit is never constructed as a Lévy process**: it is only characterized as a `ProbabilityMeasure CadlagLocalZero` satisfying a partition-characteristic-function predicate (`StablePartitionLaw`). Also **no theorem "tail ~ c x^{-α} (+ mean 0) ⇒ char. function expansion 1 − κ|t|^α + o(|t|^α)"** exists (BG25 gets the expansion from its recursive/master equation); it must be written for BGW (it is the converse of the Tauberian direction).
4. **NOT AVAILABLE (confirmed by search)**: Mullin bijection / spanning-tree-decorated maps / dual map / spanning trees; KMT strong coupling; Skorokhod embedding; Denisov–Wachtel cone estimates (DLQG1 bypasses them for the 3-step walk with an exact closed-form quadrant count, `RandomWalk/ConeProbLowerCorrected.lean`); local CLT; existence of Brownian motion/measure (Brownian laws are *hypotheses* `IsBrownianReal …`); Gaussian tail/Mill's-ratio lemma; Azuma/Chernoff in generic form; durrett-3.3.18 (`E|X|<∞ ⇒ charFun C¹`) in general (only stable-law and ℕ-valued special cases).
5. Licence Apache-2.0, every file starts with `module`, 0 `sorry`, only `propext/Classical.choice/Quot.sound` (VERIFICATION.md). Importing is feasible as a Lake git dependency if pinned to the same Lean/Mathlib revision; import only narrow modules (closure numbers in §H).

---

## A. Planar-map carriers, directed paths, distances

### A.1 Carriers (two parallel ones; neither is "spanning-tree" aware)

**Combinatorial (finite, dart-based).** `PlanarMap/CombinatorialMap.lean` (490 lines, closure 1 module).
```lean
structure DirectedDistances.PlanarMap.CombinatorialMap (D : Type*) [Fintype D] [DecidableEq D] where
  edgeInv : Equiv.Perm D
  edgeInv_invol : ∀ d, edgeInv (edgeInv d) = d
  edgeInv_ne : ∀ d, edgeInv d ≠ d
  rot : Equiv.Perm D
-- faceSucc := rot⁻¹ * edgeInv ; vertices/edges/faces = SameCycle quotients (VertexQuotient/EdgeQuotient/FaceQuotient)
@[expose] def CombinatorialMap.IsConnected (M : CombinatorialMap D) : Prop
@[expose] def CombinatorialMap.IsPlanar (M : CombinatorialMap D) : Prop := M.IsConnected ∧ M.eulerChar = 2
```
Rotation system on darts: half-edges = `D`, rooted/outer face = a marked dart's `faceSucc`-orbit.

```lean
structure DirectedDistances.PlanarMap.DirectedMapWithMissing (D : Type*) [Fintype D] [DecidableEq D]
    extends CombinatorialMap D where
  missing : D → Prop
  missing_edgeInv : ∀ d, missing d ↔ missing (edgeInv d)
  tail : D → Prop
  tail_iff : ∀ d, ¬ missing d → (tail d ↔ ¬ tail (edgeInv d))
  tail_missing : ∀ d, missing d → ¬ tail d
  outer : D
  missing_outer : ∀ d, missing d →
    CombinatorialMap.IsOuter toCombinatorialMap outer d ∨
      CombinatorialMap.IsOuter toCombinatorialMap outer (edgeInv d)
@[expose] def DirectedMapWithMissing.directedStep (M : DirectedMapWithMissing D)
    (v w : CombinatorialMap.VertexQuotient M.toCombinatorialMap) : Prop
@[expose] def DirectedMapWithMissing.IsAcyclic (M : DirectedMapWithMissing D) : Prop :=
  ∀ v, ¬ Relation.TransGen (directedStep M) v v
```
(`PlanarMap/CombinatorialMap.lean` l.228ff). Orientation = "exactly one dart of each present edge is `tail`". Boundary data: `ulDarts`, `lrDarts`, `IsUpperLeftEdge`, `IsLowerRightEdge`; bipolar boundary structures `BipolarMapWithBoundaryBase D ℓ r` (`PlanarMap/FiniteBipolarBoundary.lean:26`), `BipolarTriangulationWithBoundaryBase` (`PlanarMap/GeneralBipolarBoundary.lean:19`), `SimpleDirectedDartPath M x y n` (`PlanarMap/BipolarBoundaryData.lean:33`).

**Geometric (infinite OK, plane drawings in ℂ).** `PlanarMap/GeneralPlaneMap.lean` (closure 3 modules, 851 lines).
```lean
structure PlaneGraphDrawing (V E : Type*) where
  src : E → V
  tgt : E → V
  pos : V → ℂ
  pos_injective : Function.Injective pos
  arc : (e : E) → Path (pos (src e)) (pos (tgt e))
  arc_injOn : ∀ e, Set.InjOn (arc e) openParams
  openArc_disjoint : ∀ e e', e ≠ e' → Disjoint ((arc e) '' openParams) ((arc e') '' openParams)
  openArc_avoids : ∀ e v, pos v ∉ (arc e) '' openParams
abbrev PlaneGraphDrawing.Face := {F : Set ℂ // ∃ z, z ∉ D.image ∧ F = connectedComponentIn D.imageᶜ z}
def PlaneGraphDrawing.IsExternal (F : D.Face) : Prop := ¬ Bornology.IsBounded F.val
noncomputable def PlaneGraphDrawing.faceDegree (F : D.Face) : ℕ∞
structure DirectedPlaneMap (V E : Type*) extends PlaneGraphDrawing V E where  forward : E → Bool
structure PlaneMapWithMissing (V E : Type*) extends PlaneGraphDrawing V E where
  missing : E → Prop
  missing_on_external : ∀ e, missing e → ∃ F : toPlaneGraphDrawing.Face, PlaneGraphDrawing.IsExternal toPlaneGraphDrawing F ∧ Set.range (arc e) ⊆ closure F.1
structure DirectedPlaneMapWithMissing (V E : Type*) extends PlaneMapWithMissing V E where
  forward : {e : E // ¬ toPlaneMapWithMissing.missing e} → Bool
def DirectedPlaneMap.IsAcyclic / IsSource / IsSink / IsBipolar / IsBipolarTriangulation
```
Faces = components of the complement of the drawing; "dual map" and "spanning tree" do not exist (grep `spanning|dual|Mullin`: only comment hits in `PlanarMap/D39BallOrbitComponents*.lean`). Submaps: ball submaps (`D39FiniteBall`, `FramedBall`, `PlanarMap/D39FacedBallClass.lean:22`, `D39Ball.lean`), future/past maps (`Paper.Section1.defn_future_map`, `PlanarMap/*Past*`) — all KMSW-oriented.

**Locally finite countable carrier** `structure RootedLocallyFiniteMap` (`PlanarMap/RootedLocallyFiniteMap.lean:47`; `D : Type`, `countableD`, `rot`, `edgeInv`, `missing`, `tail`, root) — combinatorial, infinite, 7 modules / 2116 lines. This is the most plausible host for a walk-grown infinite map (generic over how the map was built).

### A.2 Distances and paths (fully generic — Mathlib `Quiver`)
`DirectedPath/Distance.lean` (82 lines; imports only Mathlib):
```lean
noncomputable def DirectedDistances.sdp {V : Type u} [Quiver.{v} V] (a b : V) : ℕ∞ := ⨅ p : Path a b, (p.length : ℕ∞)
theorem sdp_le_length (p : Path a b) : sdp a b ≤ p.length
@[simp] theorem sdp_eq_top_iff_not_reachable : sdp a b = ⊤ ↔ ¬ Reachable a b
theorem exists_length_eq_sdp (h : Reachable a b) : ∃ p : Path a b, (p.length : ℕ∞) = sdp a b
theorem sdp_triangle (a b c : V) : sdp a c ≤ sdp a b + sdp b c
```
`DirectedPath/LongestDistance.lean` (169 lines):
```lean
@[expose] noncomputable def DirectedDistances.ldp {V} [Quiver V] (a b : V) : WithBot ℕ∞ :=
  ⨆ p : Path a b, (((p.length : ℕ) : ℕ∞) : WithBot ℕ∞)
theorem ldp_eq_bot_iff_not_reachable : ldp a b = ⊥ ↔ ¬ Reachable a b
theorem ldp_eq_top_of_unbounded (hu : ∀ N : ℕ, ∃ p : Path a b, N < p.length) : ldp a b = ⊤
theorem exists_ldp_max_of_bounded (h : Reachable a b) (hb : ∃ N : ℕ, ∀ p : Path a b, p.length ≤ N) : ∃ p : Path a b, ldp a b = ((p.length : ℕ∞) : WithBot ℕ∞) ∧ ∀ q : Path a b, q.length ≤ p.length
```
`DirectedPath/Extremal.lean`: `def IsShortest (p : Path a b) : Prop := ∀ q : Path a b, p.length ≤ q.length`; `def IsLongest (p : Path a b) : Prop := ∀ q : Path a b, q.length ≤ p.length`; `isShortest_iff_length_eq_sdp`. `DirectedPath/Acyclic.lean`: `def acyclic (V) [Quiver V] : Prop := ∀ (a : V) (p : Path a a), p.length = 0`. `DirectedPath/Maps.lean`: `theorem sdp_map_le (F : V ⥤q W) (a b : V) : sdp (F.obj a) (F.obj b) ≤ sdp a b`.
**Busemann-type cancellation (generic, deterministic)** `DirectedPath/Separator.lean`:
```lean
theorem sdp_difference_eq_of_common_separator
    (hb : ∀ r : Path a c, b ∈ r.vertices) (hb' : ∀ r : Path a' c, b ∈ r.vertices)
    (hab : Reachable a b) (ha'b : Reachable a' b) (hbc : Reachable b c) :
    ((sdp a' c).toNat : ℤ) - ((sdp a c).toNat : ℤ) = ((sdp a' b).toNat : ℤ) - ((sdp a b).toNat : ℤ)
```
Paper-facing: `Paper.Section1.def_ldp` (`Paper/Section1/LdpSdp.lean`) is a trichotomy statement over `[Quiver V]`.
Map-to-quiver bridge: `PlanarMap/GeneralEndpointGeodesic.lean` (10 modules, 1916 lines):
```lean
abbrev MapDart (M : DirectedMapWithMissing D) := {d : D // ¬ M.missing d ∧ M.tail d}
instance mapQuiver (M : DirectedMapWithMissing D) : Quiver (MapVertex M)   -- Hom x y := {d : MapDart M // dartTailVertex M d.1 = x ∧ dartHeadVertex M d.1 = y}
structure MapPath (M) (x y : MapVertex M) (n : ℕ) where  path : Path x y ; length_eq : path.length = n
theorem mapQuiver_acyclic (M) (hM : M.IsAcyclic) : DirectedDistances.acyclic (MapVertex M)
def GeneralEndpointGeodesic.IsXDPGeodesic (M) (_hM : M.IsAcyclic) (choice : XDP) {x y} {n} (P : MapPath M x y n) : Prop
```
(`XDP` = `.ldp | .sdp`, `PlanarMap/FiniteBipolarXDP.lean:16`.) Geodesics for ANY finite acyclic `DirectedMapWithMissing` — generic over map family, finite only.

### A.3 Geodesics, leftmost geodesics, infinite geodesics, Busemann, coalescence
* Leftmost geodesics: `Paper.Section3.def_geodesic` (`Paper/Section3/GeodesicDefinition.lean`), statement about `IsLeftmostXDPGeodesic B choice P` for `B : BipolarMapWithBoundaryBase D ℓ r` (finite bipolar maps with boundary; uses `B.WeaklyRightOf`, `B.threePathFilledDarts`). Bipolar-specific (needs left/right order from bipolar boundary).
* Infinite geodesics: `Paper.Section4.infinite_geo`, `geo_exist`, `geo_exist_both_modes` — all over `w : ℕ → Fin 3` and `kmswStage w`; `structure InfinitePresentPath (w : ℕ → Fin 3) (start : PresentVertex w)` (`KMSW/InfiniteGeodesic.lean:989`; fields `edge : ℕ → ℕ`, `initial : (N : ℕ) → (v : PresentVertex w) × Path start v`, `prefix_length`, `prefix_edges`); `kmswRightmostPath w hfin hL htrans hR v : InfinitePresentPath w ⟨v⟩` (`KMSW/RightmostCoalescenceM0.lean:190`). The **shape** (infinite path = compatible family of finite quiver-path prefixes) is reusable, the declarations are KMSW-specific.
* Busemann function (the object in the BGW task): defined by the *predicate*
```lean
-- PaperProofs/Section1/BusemannM0Identified.lean:30
@[expose] def IsIdentifiedM0BusemannSDP {W : ℤ → Fin 3} {H : WholePlaneRotationHypothesis W} (D : M0CutData W H) (X : ℤ → ℤ) : Prop :=
  X 0 = 0 ∧ ∀ k k' : ℤ, ∀ y : ℕ → WholePlaneVertex W, Function.Injective y →
    (∀ j, m0CutReachable W H D.seam (D.x k) (y j) ∧ m0CutReachable W H D.seam (D.x k') (y j)) →
    ∃ N, ∀ j, N ≤ j → X k' - X k = ((D.sdp (D.x k') (y j)).toNat : ℤ) - ((D.sdp (D.x k) (y j)).toNat : ℤ)
```
  (and `…LDP`, line 46). Main statement `Paper.Section1.thm_busemann` (`Paper/Section1/BusemannM0.lean`): a.e. over `wholePlaneIIDCodeMeasure : Measure (ℤ → Fin 3)` there exists a unique `X : ℤ → ℤ` with `IsIdentifiedM0BusemannSDP D X` (`∃! X : ℤ → ℤ, …`), with boundary data `m0CutData W H h hLL` (KMSW whole-plane map). Properties `Paper.Section1.thm_busemann_property` (independent increments `iIndepFun (fun k W => identifiedSDPBusemann W k - identifiedSDPBusemann W (k - 1)) wholePlaneIIDCodeMeasure`; identical distribution for k≥1 and for k≤0 separately; `-1 ≤ X k - X (k-1)` for k≥1 ; reflection `IdentDistrib … (X (k-1) - X k)` for k≤0). Tail `Paper.Section1.thm_busemann_tail`: `∃ c, 0 < c ∧ (fun x => P.real {W | x ≤ (X 1 - X 0 : ℤ)} - c * x ^ (-(4/3))) =o[atTop] (fun x => x ^ (-(4/3)))`, plus `Integrable` and mean 0 for SDP.
* Coalescence: `KMSW/RightmostCoalescenceM0.lean`, `UIQBOTLaw…busemann_coalescence_predicate` (`PaperProofs/Section3/UIBOTLawStatementsSections135.lean:1345,1472`); KMSW-only.

### A.4 Genericity verdict (A)
| Component | Generic? | Could host a walk-driven growth map? |
|---|---|---|
| `sdp`/`ldp`/`IsShortest`/`IsLongest`/`Reachable`/`acyclic`, `Separator` | Yes (any `Quiver`) | Yes — instantiate with your own quiver of present edges |
| `CombinatorialMap`, `DirectedMapWithMissing`, `mapQuiver`, `IsXDPGeodesic` | Yes for finite maps | Yes for finite stages; infinite only via `RootedLocallyFiniteMap` or your own quiver |
| `PlaneGraphDrawing` & friends, `D39*` local topology | Generic over `V E`, planar drawings | Needs a drawing (embedding in ℂ) of your map; big (closure 21 modules for the V2 provider) |
| Leftmost geodesics, boundary data, `BipolarMapWithBoundaryBase` | Bipolar-specific | No (left/right order from bipolar structure) |
| `kmswStage`, `PresentVertex w`, `InfinitePresentPath w`, `M0CutData`, Busemann predicates | KMSW (`w : ℕ → Fin 3`) | No; copy the pattern (Busemann := eventual stabilization of `sdp` differences along an injective sequence) |

---

## B. Random walks

All on the specific carrier `ℕ → Fin 3`. `RandomWalk/IIDVectorWalk.lean` (imports `VectorPitman`, `CountableMarkovTrajectory`):
```lean
@[expose] noncomputable def iidCodeMeasure : Measure (ℕ → Fin 3)
@[expose] def codeWalk (ω : ℕ → Fin 3) (n : ℕ) : ℤ × ℤ
theorem iIndepFun_codeWalk_increments : iIndepFun (fun i ω => codeWalk ω (i + 1) - codeWalk ω i) iidCodeMeasure
theorem map_codeWalk_increment (i : ℕ) : iidCodeMeasure.map (fun ω => codeWalk ω (i + 1) - codeWalk ω i) = Measure.uniformOfFinset ({(1, -1), (-1, 0), (0, 1)} : Finset (ℤ × ℤ))
```
Bi-infinite: `RandomWalk/TwoSidedIIDCodeMeasure.lean`: `@[expose] noncomputable def wholePlaneIIDCodeMeasure : Measure (ℤ → Fin 3)`; `wholePlaneIIDCodeMeasure_map_shift (t : ℤ) : wholePlaneIIDCodeMeasure.map (fun W k => W (k + t)) = wholePlaneIIDCodeMeasure` (stationarity); `…_map_shiftedPath (N : ℕ) : wholePlaneIIDCodeMeasure.map (fun W => shiftedCodePath W N) = iidCodeMeasure`. (Imports `KMSW.KMSWWholePlaneColimit` — heavy.)

Strong Markov (`RandomWalk/IIDCodeStrongMarkov.lean`, closure 28 modules/5215 lines):
```lean
@[expose] def codeShift (k : ℕ) (ω : ℕ → Fin 3) : ℕ → Fin 3
theorem map_codeShift (k : ℕ) : iidCodeMeasure.map (codeShift k) = iidCodeMeasure
@[expose] def codePast (k : ℕ) : MeasurableSpace (ℕ → Fin 3)
theorem iidCodeMeasure_strongMarkov (tau : (ℕ → Fin 3) → ℕ∞)
    (_htau : ∀ k : ℕ, MeasurableSet[codePast k] {ω | tau ω = k})
    {A : Set (ℕ → Fin 3)} (hA : ∀ k : ℕ, MeasurableSet[codePast k] (A ∩ {ω | tau ω = k}))
    {B : Set (ℕ → Fin 3)} (hB : MeasurableSet B) :
    iidCodeMeasure (A ∩ {ω | tau ω < ⊤} ∩ {ω | codeShift (tau ω).toNat ω ∈ B}) = iidCodeMeasure (A ∩ {ω | tau ω < ⊤}) * iidCodeMeasure B
```
Also `ae_codeSndFirstHit_lt_top`, `codeSndFirstHit`. Frontier independence (`Probability/FrontierIndependence.lean`): `theorem indepFun_frontier_of_strongMarkov (τ …) (hτ …) (hfin : ∀ᵐ ω ∂iidCodeMeasure, τ ω < ⊤) … : IndepFun (fun ω => F (τ ω).toNat (codePastVector τ ω) (G (codeShift (τ ω).toNat ω))) (fun ω => H (codeShift (τ ω).toNat ω)) iidCodeMeasure` — again `Fin 3`-bound.
Generic Markov chain on countable state: `Probability/CountableMarkovTrajectory.lean`: `markovTrajectory (κ : Kernel S S) [IsMarkovKernel κ] (s : S) : Measure (ℕ → S)`, `markovHistoryKernel`.

Generic shift/stationarity (`Probability/ShiftIndependenceInduction.lean`, 5-module closure 499 lines with Split & DeterminedStationarity2):
```lean
theorem indepFun_increment_future_shifted {μ} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {D : ℕ → Ω → ℤ}
    (hD : ∀ n, Measurable (D n)) (hshift : ∀ n, D (n + 1) =ᵐ[μ] (D n ∘ T))
    (hhead : IndepFun (D 0) (fun ω (k : ℕ) => D (k + 1) ω) μ) (n : ℕ) : IndepFun (D n) (fun ω (k : ℕ) => D (n + k + 1) ω) μ
theorem map_eq_of_ae_determined … (hLaw : ∀ k ∈ S, μ.map (L k) = μ.map (L k₀)) (hDet : ∀ k ∈ S, G k =ᵐ[μ] fun ω => Φ (L k ω)) : ∀ k ∈ S, μ.map (G k) = μ.map (G k₀)   -- Probability/DeterminedStationarity2.lean
```
Running minima / Pitman: `RandomWalk/VectorPitman.lean` `vectorPitman (z : ℕ → ℤ × ℤ) (n : ℕ) : ℤ × ℤ`; `KMSW/BoundaryDynamics.lean:145 runningMin (f : ℕ → ℤ) : ℕ → ℤ`; `RandomWalk/LazyPath.lean:31 runningMinimum`; `map_vectorPitman_codeWalk : iidCodeMeasure.map (fun ω k => vectorPitman (codeWalk ω) k) = conditionedVectorPathLaw 0 0`. Time reversal: used for the KMSW boundary reversal (`PlanarMap/BdyReverse*.lean`, `Paper.Section3.bdy_reverse`), not a generic walk-reversal lemma (searched `reverse`/`reversal`).
Cones: `Paper.Section5.cone_prob_lower_corrected` (`Paper/Section5/ConeProbLower.lean`):
```lean
theorem cone_prob_lower_corrected : ∀ A : ℝ, 1 < A → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ l : ℤ,
  A⁻¹ * Real.sqrt n ≤ l → (l : ℝ) ≤ A * Real.sqrt n → l ≤ n → (∃ q : ℤ, (n : ℤ) = l + 3 * q) →
  c * (n : ℝ) ^ (-3 : ℝ) ≤ DirectedDistances.RandomWalk.iidCodeMeasure.real {ω | (∀ j ≤ n, 0 ≤ ((l, 0) + codeWalk ω j).1 ∧ 0 ≤ ((l, 0) + codeWalk ω j).2) ∧ (l, 0) + codeWalk ω n = (0, 0)}
```
proved by an exact closed-form quadrant count (`RandomWalk/ConeClosedFormLower.lean`, `QuadrantReturnCount.lean`), explicitly *instead of* Denisov–Wachtel (file header of `RandomWalk/ConeProbLowerCorrected.lean`). **Denisov–Wachtel is NOT formalized.** Conditioned-in-cone limit: `Paper.Section4.lem_cond_walk_bm` (Brownian hypotheses `IsBrownianReal`, `RandomWalk/IIDWalkFunctionalConvergence.lean`).
FCLT for the 3-step walk (Donsker-type; `RandomWalk/IIDWalkFunctionalConvergence.lean`, closure 39 modules): `isTightMeasureSet_codeWalk_compactPathRestriction`, `codeWalk_interpolation_evaluations_clt`; fdd CLT `codeWalk_projection_clt`. Uses Mathlib CLT (`Mathlib.Probability.CentralLimitTheorem`). Not generic in the step law.
Not found: local CLT (`grep -i "local limit|lclt|local CLT"` → none), time-reversal lemma for a general walk.
Hewitt–Savage: `Probability/IIDHewittSavage.lean` (generic):
```lean
theorem iid_sequence_hs_zero_one {Ω S} [MeasurableSpace Ω] [MeasurableSpace S] (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure S) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → S) (hZ_meas : ∀ n, Measurable (Z n)) (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ n, μ.map (Z n) = ν)
    {A : Set (ℕ → S)} (hA : MeasurableSet A) (hA_perm : ∀ σ : Equiv.Perm ℕ, {i | σ i ≠ i}.Finite → (fun x i => x (σ i)) ⁻¹' A = A) :
    μ ((fun ω i => Z i ω) ⁻¹' A) = 0 ∨ μ ((fun ω i => Z i ω) ⁻¹' A) = 1
```

---

## C. Local limits

Benjamini–Schramm topology on rooted directed plane maps (`Paper.Section3.def_bs_topology`, `Paper/Section3/BSTopologyDefinition.lean`; implemented in `PaperProofs/Section3/D39Geometric*.lean`, `PaperProofs/SourceResults/D39GeometricSourceProviderV2.lean`, 21-module closure / 6471 lines):
```lean
structure D39DomainRootedMapV2 where
  V : Type uD39V2 ; E : Type uD39V2
  map : DirectedPlaneMapWithMissing V E
  root : E × Bool
  domain : D39GeomDomain map root
@[expose] noncomputable def d39LocalDistanceV2 (A B : D39DomainRootedMapV2.{uD39V2}) : ENNReal := d39GeomDistanceV2 A.map A.root B.map B.root
abbrev D39GeomRootedMapClass := Quotient d39DomainSetoid      -- PaperProofs/Section3/D39GeometricClassSpace.lean:52
noncomputable instance : PseudoEMetricSpace D39GeomRootedMapClass   -- PaperProofs/Section3/D39GeometricClassMetric.lean:38
```
Balls: `d39GeomBallVertices/Edges`, `d39GeomRetainedFaces`; `D39GeomBallIsoV2 r A.map A.root B.map B.root`; `d39LocalDistanceV2 A B ≤ (1/2)^r ↔ Nonempty (D39GeomBallIsoV2 r …)` (r>0). **Measurable/Borel structure on `D39GeomRootedMapClass` is declared per-file as `local instance … := borel _`** (e.g. `Paper/Section3/UIBOTLocalLimit.lean`), so a downstream file must re-declare it. This is generic over `V E` (any `DirectedPlaneMapWithMissing`), but requires a plane drawing.
Infinite-volume construction: `Paper.Section3.prop_kmsw_uibot` (`Paper/Section3/UIBOTLocalLimit.lean`): `∃ (F : (ℤ → Fin 3) → D39GeomRootedMapClass.{0}) (μ : ProbabilityMeasure D39GeomRootedMapClass.{0}), Measurable F ∧ … ∧ (μ : Measure _) = wholePlaneIIDCodeMeasure.map F ∧ ∀ ℓ ρ …, Tendsto (fun k => uibotFiniteSourceEdgeProbabilityLaw ℓ ρ (ns k)) atTop (𝓝 μ)` — local convergence of uniform finite KMSW maps to the whole-plane map built from the bi-infinite walk (`WholePlanePastGlueDrawing.glueDrawing`, KMSW colimit `KMSW/KMSWWholePlaneColimit.lean`). Generic criterion: `Probability/BSLocalCriterion.lean` (`BSLocalCriterionSubspace.lean`, `BSLocalCylinderMeasurable.lean`) — not inspected in detail; it is the abstract "convergence of balls ⇒ convergence of laws" and is the right file to read before reusing.
Combinatorial analog for locally-finite rooted maps: `PlanarMap/RootedLocallyFiniteBall.lean` (`structure RootedLocallyFinitePlanarMap extends RootedLocallyFiniteMap`, l.215), `rootedLocallyFiniteWithinRadius` (`RootedLocallyFiniteMap.lean:198`).

---

## D. Heavy-tailed limit theorems (the critical item)

### D.1 BG25 Theorem 1.6 export
`Paper.Section1.thm_busemann_conv` (`Paper/Section1/BusemannConvergence.lean`, closure **1228 modules / 411,050 lines — unusable as a dependency**). Third conjunct (signature copied):
```lean
theorem thm_busemann_conv :
    (∀ᵐ W ∂wholePlaneIIDCodeMeasure, ∃ H : WholePlaneRotationHypothesis W, ∃ h : BoundaryHitWitnesses (shiftedStream W 0), ∃ hLL : …,
        IsIdentifiedM0BusemannLDP (m0CutData W H h hLL) (identifiedLDPBusemann W)) ∧
    (∀ᵐ W ∂wholePlaneIIDCodeMeasure, … IsIdentifiedM0BusemannSDP (m0CutData W H h hLL) (identifiedSDPBusemann W)) ∧
    (∃ (a b : ℝ) (μL νL μS νS : ProbabilityMeasure CadlagLocalZero),
      LdpStableHalfLaw a μL ∧ SymmetricStableProcessLaw (2 / 3) a νL ∧
      SdpStableHalfLaw b μS ∧ SymmetricStableProcessLaw (4 / 3) b νS ∧
      Tendsto identifiedLDPScalingLaw atTop (𝓝 ((probabilityProduct μL νL).map wholeLineGlueZero)) ∧
      Tendsto identifiedSDPScalingLaw atTop (𝓝 ((probabilityProduct μS νS).map wholeLineGlueZero)))
```
Proof: `PaperProofs.SourceResults.thm_busemann_conv_provider` ← `PaperProofs.Section1.thm16_holds : thm16Statement` (`PaperProofs/Section1/BusemannConvergenceUnconditional.lean:88`), `PaperProofs.Section1.thm16_of_negativeHalves` (`PaperProofs/Section1/BusemannConvergenceIdentified.lean`), `identifiedScalingLaws_tendsto`.
Note the BG25 limit is *positive half: spectrally one-sided stable; negative half: symmetric stable*, glued with left-limit reversal ("X((−t)−)" convention, ERRATA). For BGW the two-sided limit must be re-stated (your paper: one 3/2-stable Lévy process with only upward jumps on both sides, presumably the same law for both sides after reversal).

### D.2 Encoding of the limit
Path space: `Probability/SkorokhodJ1LocalPositive.lean:27`
```lean
abbrev CadlagLocal := {x : Set.Ici (0 : ℝ) → ℝ // IsCadlag x}
noncomputable def localJ1Term (n : ℕ) (x y : CadlagLocal) : ℝ := (1 / 2 : ℝ) ^ (n + 1) * min 1 (j1WindowDist (by positivity) (cutoffWindow n x) (cutoffWindow n y))
noncomputable def j1LocalDist (x y : CadlagLocal) : ℝ := ∑' n : ℕ, localJ1Term n x y
```
(topology/metric instances in `…LocalLawCriterionFinal.lean`: `j1LocalTopologicalSpace`, `j1LocalMeasurableSpace := borel`, `j1LocalBorelSpace`; separability `Probability/CadlagLocalSeparable.lean`.) Whole line: `Probability/SkorokhodJ1WholeLineLocal.lean`: `abbrev WholeLineCadlag := {f : ℝ → ℝ // IsCadlag f}`, `wholeLineLocalJ1Distance`, Billingsley weighted local-J1 distance on windows `[-m-1,m+1]`; instances `wholeLineLocalMetricSpace`, `wholeLineLocalMeasurableSpace := borel` (`Probability/WholeLineGlueLaw.lean`). Zero-at-zero subtype `abbrev CadlagLocalZero := {x : CadlagLocal // x.1 ⟨0, le_rfl⟩ = 0}`. Gluing:
```lean
noncomputable def wholeLineGlueZero (p : CadlagLocalZero × CadlagLocalZero) : WholeLineCadlag    -- glue p.1 on t≥0, left-limit reversal of p.2 on t<0
theorem continuous_wholeLineGlueZero : Continuous wholeLineGlueZero
theorem tendsto_probabilityProduct_map_wholeLineGlueZero {μn νn : ℕ → ProbabilityMeasure CadlagLocalZero} {μ ν : ProbabilityMeasure CadlagLocalZero}
    (hμ : Tendsto μn atTop (𝓝 μ)) (hν : Tendsto νn atTop (𝓝 ν)) :
    Tendsto (fun n => (probabilityProduct (μn n) (νn n)).map wholeLineGlueZero) atTop (𝓝 ((probabilityProduct μ ν).map wholeLineGlueZero))
```
(`Probability/WholeLineGlueLaw.lean`, `ProductLawConvergence.lean`; closure 45 modules/13.6k lines.) `probabilityProduct μ ν : ProbabilityMeasure (X × Y)`; `tendsto_prod_of_tendsto`.
**Stable process = a predicate on a law, not an object**. `PaperProofs/Section1/BusemannConvergenceIdentified.lean`:
```lean
@[expose] def StablePartitionLaw (Ψ : ℝ → ℂ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  ∀ (k : ℕ) (t : Fin (k + 1) → Set.Ici (0 : ℝ)), (t 0 : ℝ) = 0 → Monotone t → ∀ u : Fin k → ℝ,
    (∫ x : CadlagLocalZero, Complex.exp (((∑ j : Fin k, u j * (x.1.1 (t j.succ) - x.1.1 (t j.castSucc)) : ℝ) : ℂ) * Complex.I) ∂(μ : Measure CadlagLocalZero)) =
      ∏ j : Fin k, Complex.exp (-((((t j.succ : ℝ) - (t j.castSucc : ℝ) : ℝ) : ℂ) * Ψ (u j)))
@[expose] def SdpStableHalfLaw (b : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  0 < b ∧ StablePartitionLaw (fun u => ((b / 2 : ℝ) : ℂ) * (|u| ^ (4 / 3 : ℝ) : ℝ) * (1 + Complex.I * (Real.sqrt 3 : ℂ) * ((if 0 < u then (1 : ℝ) else if u < 0 then -1 else 0) : ℂ))) μ
@[expose] def SymmetricStableProcessLaw (α c : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop := 0 < α ∧ α ≤ 2 ∧ 0 < c ∧ StablePartitionLaw (fun u => (c : ℂ) * (|u| ^ α : ℝ)) μ
```
(`Ψ(u)=c|u|^α(1 − i tan(πα/2) sign u)`: "spectrally positive"). "Only upward jumps" is **not** part of the predicate; it is a separate a.e. path property: `sdpBusemannPositiveHalfLimit_ae_no_negative_jumps` (`Probability/StableProcessPathSupport.lean:416`, closure 1226 modules — heavy), generic ingredient `isClosed_j1Window_jump_lower_bound {T} (hT : 0 < T) (ε : ℝ)` (l.236, same file). One-dimensional marginal predicates (generic, `Probability/StrictStableLaws.lean`, closure 1 module, 161 lines):
```lean
@[expose] def SpectrallyPositiveStableLaw (α c : ℝ) (μ : ProbabilityMeasure ℝ) : Prop :=
  1 < α ∧ α < 2 ∧ 0 < c ∧ ∀ u : ℝ, charFun μ u = Complex.exp (-((c * |u| ^ α : ℝ) : ℂ) * (1 - Complex.I * (((if 0 < u then (1 : ℝ) else if u < 0 then -1 else 0) * Real.tan (Real.pi * α / 2) : ℝ) : ℂ)))
@[expose] def SymmetricStrictStableLaw (α c : ℝ) (μ : ProbabilityMeasure ℝ) : Prop
@[expose] def StableSubordinatorLaw (α c : ℝ) (μ : ProbabilityMeasure ℝ) : Prop
theorem spectrally_positive_stable_law_unique {α c : ℝ} …   -- also symmetric_*, stable_subordinator_*
```
Existence of the stable Lévy process as a measure: **not constructed anywhere** (limit existence comes from compactness: `sdp_window_tendsto_exists`, `Recursive/BusemannWindowLimitSDP.lean`). Uniqueness of a process law from partition formula is built into the predicate.

### D.3 Generic ingredients (the pieces BGW can import) — EXACT hypotheses

(1) **Tightness, 1<ν<2, mean 0** — `Probability/ScaledWindowModulusGtOne.lean:986`:
```lean
theorem scaledPartialSumWindow_isTight_gt_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    {ν C T : ℝ} (hν1 : 1 < ν) (hν2 : ν < 2) (hC : 0 < C)
    (hTail : ∀ x : ℝ, 1 ≤ x → P.real {ω | x < |X 0 ω|} ≤ C * x ^ (-ν))
    (hint : Integrable (X 0) P) (hmean : ∫ ω, X 0 ω ∂P = 0) (hT : 0 < T) :
    MeasureTheory.IsTightMeasureSet (Set.range fun n : ℕ => P.map (scaledPartialSumWindow X ν n hT))
```
Fits BGW (ν=3/2): two-sided bound on |X|, i.i.d., integrable mean zero. 1-sided time `[0,T]`; the window is
```lean
-- Probability/ScaledPartialSumWindow.lean
def partialSumZ (X : ℕ → Ω → ℝ) (ω : Ω) : ℤ → ℝ := fun m => if 0 < m then ∑ j ∈ Finset.range m.toNat, X j ω else 0
noncomputable def scaledPartialSumWindow (X : ℕ → Ω → ℝ) (ν : ℝ) (n : ℕ) {T : ℝ} (hT : 0 < T) (ω : Ω) : J1WindowD T hT :=
  ⟨floorStepWindow (partialSumZ X ω) (((n + 1 : ℕ) : ℝ) ^ (-(1 / ν))) ((n + 1 : ℕ) : ℝ) (by positivity) T hT⟩
-- apply: (…).path.1 t = (n+1)^(-(1/ν)) * partialSumZ X ω ⌊(n+1) * t⌋
```
Also α<1: `scaledPartialSumWindow_isTight_lt_one'` (`Probability/ScaledWindowModulusGtOne.lean:20`, same hypotheses minus `hint/hmean`, `ν<1`) and `…_isTight_lt_one` (`ScaledWindowSeparatedCuts.lean:480`, extra `[MeasurableSpace (J1WindowD T hT)] [BorelSpace …] (hWmeas : ∀ n, AEMeasurable (scaledPartialSumWindow X ν n hT) P)`). Sup-bound: `scaledPartialSumWindow_sampleMax_tight (X) (ν C T) (hT) (hν0 : 0<ν) (hν2 : ν<2) (_hνne : ν≠1) … (hcenter : ν < 1 ∨ (1 < ν ∧ Integrable (X 0) P ∧ ∫ X 0 = 0)) : ∀ ε > 0, ∃ M, ∀ n, P.real {ω | M < scaledPartialSumWindow_sampleMax X ν T n ω} ≤ ε` (`ScaledPartialSumWindow.lean:135`).
Maximal inequalities: `Probability/HeavyTailMaximal.lean:576`
```lean
theorem heavyTail_maximal {xi : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (xi i)) (hind : iIndepFun xi P) (hid : ∀ i, IdentDistrib (xi i) (xi 0) P P)
    (alpha C : ℝ) (ha0 : 0 < alpha) (ha2 : alpha < 2) (hC : 0 < C)
    (htail : ∀ x : ℝ, 1 ≤ x → P.real {ω | x < |xi 0 ω|} ≤ C * x ^ (-alpha))
    (hcenter : (∀ t : ℝ, 0 ≤ t → ∫ ω, Set.indicator {ω | |xi 0 ω| ≤ t} (xi 0) ω ∂P = 0) ∨ (1 < alpha ∧ Integrable (xi 0) P ∧ ∫ ω, xi 0 ω ∂P = 0)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ k : ℕ, 1 ≤ k → ∀ A : ℝ, 1 ≤ A → P.real {ω | ∃ j ≤ k, A * (k : ℝ) ^ (1 / alpha) < |∑ i ∈ Finset.range j, xi i ω|} ≤ C' * A ^ (-alpha)
```
(`P` and `Ω` are section variables; `heavyTail_maximal_lt_one` in `HeavyTailNoCenter.lean:207`, no centering, α<1.) **Two-sided walk** (independent increments, identically distributed for k≥1 and separately for k≤0, possibly different tail constants `Cp`, `Cn`) — exactly BGW's shape — `Probability/TwoSidedFluctuation.lean`:
```lean
@[expose] noncomputable def twoSidedWalk (xi : ℤ → Ω → ℝ) (l : ℤ) (ω : Ω) : ℝ := if 0 ≤ l then ∑ j ∈ Finset.Ioc 0 l, xi j ω else -∑ j ∈ Finset.Ioc l 0, xi j ω
theorem twoSidedWalk_fluctuation {P : Measure Ω} [IsProbabilityMeasure P] {xi : ℤ → Ω → ℝ} (hmeas : ∀ k, Measurable (xi k)) (hind : iIndepFun xi P)
    (hidPos : ∀ k : ℤ, 1 ≤ k → IdentDistrib (xi k) (xi 1) P P) (hidNeg : ∀ k : ℤ, k ≤ 0 → IdentDistrib (xi k) (xi 0) P P)
    (alpha Cp Cn : ℝ) (ha0 : 0 < alpha) (ha2 : alpha < 2) (hCp : 0 < Cp) (hCn : 0 < Cn)
    (htailPos : ∀ x : ℝ, 1 ≤ x → P.real {ω | x < |xi 1 ω|} ≤ Cp * x ^ (-alpha)) (htailNeg : ∀ x : ℝ, 1 ≤ x → P.real {ω | x < |xi 0 ω|} ≤ Cn * x ^ (-alpha))
    (hcenterPos : (∀ t, 0 ≤ t → ∫ ω, Set.indicator {ω | |xi 1 ω| ≤ t} (xi 1) ω ∂P = 0) ∨ (1 < alpha ∧ Integrable (xi 1) P ∧ ∫ ω, xi 1 ω ∂P = 0))
    (hcenterNeg : <same for xi 0>) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ k : ℕ, 1 ≤ k → ∀ A : ℝ, 1 ≤ A → P.real {ω | ∃ l : ℤ, -(k : ℤ) ≤ l ∧ l ≤ k ∧ A * (k : ℝ) ^ (1 / alpha) < |twoSidedWalk xi l ω|} ≤ C' * A ^ (-alpha)
```
Asymptotic tail → bound: `Probability/PowerTailBounds.lean` (661 lines, Mathlib-only):
```lean
theorem exists_powerTailBound {Y : Ω → ℝ} (_hY : Measurable Y) {ν cPlus cMinus : ℝ} (hν : 0 < ν)
    (hplus : Tendsto (fun x : ℝ => x ^ ν * P.real {ω | x < Y ω}) atTop (𝓝 cPlus))
    (hminus : Tendsto (fun x : ℝ => x ^ ν * P.real {ω | x < -Y ω}) atTop (𝓝 cMinus)) : ∃ C > 0, ∀ x : ℝ, 1 ≤ x → P.real {ω | x < |Y ω|} ≤ C * x ^ (-ν)
```
(plus `truncated_first_moment_power_tail_bound`, `truncated_second_moment_power_tail_bound`, `tail_first_moment_power_tail_bound`.)

(2) **Finite-dimensional convergence to skew-stable** — `Probability/SkewedStableProcessFdd.lean:143` (closure 9 modules/1152 lines):
```lean
theorem tendsto_skewStable_processVector_law {Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : ∀ i, Measurable (X i)) {κp κm : ℂ} {ν : ℝ} (hν : 0 < ν)
    (hexp : (fun t ↦ charFun (P.map (X 0)) t - (1 - (if 0 ≤ t then κp else κm) * (|t| ^ ν : ℝ))) =o[𝓝 0] (fun t ↦ |t| ^ ν))
    {k : ℕ} {t : ℕ → ℝ} (ht0 : 0 ≤ t 0) (hmono : Monotone t) :
    ∃ μlim : ProbabilityMeasure (EuclideanSpace ℝ (Fin k)),
      (∀ θ, charFun (μlim : Measure _) θ = ∏ i : Fin k, Complex.exp (-(((t (i.val + 1) - t i.val : ℝ) : ℂ) * ((if 0 ≤ θ i then κp else κm) * (|θ i| ^ ν : ℝ))))) ∧
      Tendsto (fun n : ℕ ↦ (⟨P.map (skewStableProcessVector (k := k) (t := t) (ν := ν) X n), inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k)))) atTop (𝓝 (μlim.map (cumulativeSum (k := k))))
```
Normalization `n^(-1/ν) * ∑_{j ∈ [⌊n t₀⌋, ⌊n t_{i+1}⌋)} X j`. The hypothesis `hexp` = char. function expansion (valid for mean-zero ν∈(1,2) since the linear term vanishes). One-sided → two-sided: `charFun_hexp_of_pos_expansion {μ : Measure ℝ} [IsProbabilityMeasure μ] {κp : ℂ} {ν : ℝ} (hν : 0 < ν) (hpos : (fun t : ℝ ↦ charFun μ t - (1 - κp * ((t ^ ν : ℝ) : ℂ))) =o[𝓝[>] 0] (fun t ↦ t ^ ν)) : (fun t ↦ charFun μ t - (1 - (if 0 ≤ t then κp else star κp) * (|t| ^ ν : ℝ))) =o[𝓝 0] (fun t ↦ |t| ^ ν)` (`Probability/SkewedStableHexpOfPos.lean:70`). Marginal version `exists_skewStableLaw_tendstoInDistribution` (`SkewedStableCLT.lean:75`: needs `hκ : 0 < κp.re ∧ 0 < κm.re`), `tendsto_charFun_skewStable_sum`. Generic stable-law existence from char. fn: `Probability/StableCLT.lean` `existsUnique_probabilityMeasure_of_tendsto_charFun`, `exists_stableLaw_tendstoInDistribution` (symmetric case).

(3) **Tight + fdd ⇒ weak convergence** — `Probability/SkorokhodJ1WindowConvergence.lean:156` (34 modules/9783 lines):
```lean
theorem tendsto_of_tight_of_fdd {T : ℝ} {hT : 0 < T} (μ : ℕ → ProbabilityMeasure (J1WindowD T hT)) (μLimit : ProbabilityMeasure (J1WindowD T hT))
    (htight : IsTightMeasureSet (Set.range fun n => (μ n : Measure (J1WindowD T hT)))) (S : Set (J1Window T)) (hS : Sᶜ.Countable)
    (hEndpoint : (⟨T, hT.le, le_rfl⟩ : J1Window T) ∈ S)
    (hfdd : ∀ (k : ℕ) (t : Fin k → S), Tendsto (fun n => (μ n).map (windowEvalVec (fun i => (t i).val))) atTop (𝓝 (μLimit.map (windowEvalVec (fun i => (t i).val))))) :
    Tendsto μ atTop (𝓝 μLimit)
```
(the J1 window space is `structure J1WindowD (T : ℝ) (_hT : 0 < T)` in `Probability/SkorokhodJ1WindowPolish.lean:21`, Polish via `SkorokhodJ1WindowPolishInstance.lean`; `abbrev J1Window (T) := Set.Icc (0 : ℝ) T`.) The caller has to *supply the limit law* `μLimit` and prove fdd at continuity-time set `S`; BG25 obtains μLimit by subsequence compactness (`private theorem sdp_window_tendsto_exists`, `Recursive/BusemannWindowLimitSDP.lean:309`, with `S := insert endpoint (continuityTimes ν)`, `countable_compl_continuityTimes`) — copy this proof pattern. Windows → local topology: `tendsto_of_tendsto_finiteCutoffWindows (μn : ℕ → ProbabilityMeasure CadlagLocal) (μ : ProbabilityMeasure CadlagLocal) (hfinite : ∀ N, Tendsto (fun k => (μn k).map (finiteCutoffWindows N)) atTop (𝓝 (μ.map (finiteCutoffWindows N)))) : Tendsto μn atTop (𝓝 μ)` (`Probability/SkorokhodJ1LocalLawCriterionFinal.lean`, closure 39 modules/11,975 lines) and `tendsto_map_finiteCutoffWindows_of_factor` (`SkorokhodJ1LocalLawCriterion.lean:141`). Also `SkorokhodJ1LocalProjectiveLimit.lean` (Kolmogorov-style projective limit on inverse limit of windows: `projectiveProbabilityOnInverseLimit`; closure 32 modules, only 5 public).
Instantiated-for-Busemann templates (not generic, read as recipes): `ldp_busemann_window_isTight`/`sdp_busemann_window_isTight` (`Recursive/BusemannWindowLimit.lean:115`, `…SDP.lean:142`), `sdp_busemann_window_fdd` (l.206), `sdp_busemann_window_tendsto` (l.358); negative half `negativeHalfSdpWindow_isTight_of_sym` (`Recursive/BusemannNegativeHalfLimitSdp.lean:240`).

### D.4 Hypothesis checklist vs. BGW needs
| Item | DLQG1 form | BGW |
|---|---|---|
| independence | `iIndepFun X P` (ℕ-indexed) / `iIndepFun xi P` (ℤ-indexed, two-sided) | independent increments of X: ℤ-indexed → use `twoSidedWalk` + `iIndepFun_of_indepFun_int_cuts` |
| identical dist. | `∀ i, IdentDistrib (X i) (X 0) P P`; two-sided: separately k≥1, k≤0 | ok |
| tail | only an *upper bound* `P.real {x < |X 0|} ≤ C x^{-ν}`, x≥1 (not asymptotic ~ c x^{-α}); asymptotic needed only in the char-fn expansion `hexp` | BGW tail ~ c x^{-3/2}: use `exists_powerTailBound` for the bound; the *expansion* must be proved |
| light lower tail | not used (symmetric bound on |X|) | fine, but expansion with κp≠κm encodes skewness |
| mean zero | `Integrable (X 0) P ∧ ∫ X 0 = 0` for ν>1 | ok |
| α range | tightness: ν∈(0,1) and ν∈(1,2), ν=1 excluded | α=3/2 ok |
| upward jumps only | not in any generic statement | must be proved separately (no-negative-jump closedness `isClosed_j1Window_jump_lower_bound`) |
| limit object | predicate on `ProbabilityMeasure CadlagLocalZero` / `WholeLineCadlag` | construct or keep as predicate |

---

## E. Tauberian

`Paper.Section6.tauberian_characteristic` (`Paper/Section6/Tauberian.lean`) = BG25 Proposition 6.1, both cases, ℕ-valued `X` (copied verbatim):
```lean
theorem tauberian_characteristic :
∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℕ) (_hX : Measurable X),
  (∀ (c : ℂ) (_hc : c.re ≠ 0) (ν : ℝ) (_hν₀ : 0 < ν) (_hν₁ : ν < 1),
    (fun t : ℝ => (∫ ω, Complex.exp ((((t * (X ω : ℝ)) : ℝ) : ℂ) * Complex.I) ∂μ) - 1 -
      (if 0 < t then c else starRingEnd ℂ c) * (((|t| : ℝ) ^ ν : ℝ) : ℂ)) =o[𝓝[≠] (0 : ℝ)] (fun t : ℝ => (|t| : ℝ) ^ ν) →
    let a : ℝ := -(c.re / Real.Gamma (1 - ν)) / Real.cos (Real.pi * ν / 2)
    c.re < 0 ∧ 0 < c.im ∧ 0 < a ∧ (fun R : ℝ => μ.real {ω | R < (X ω : ℝ)} - a * R ^ (-ν)) =o[atTop] (fun R : ℝ => R ^ (-ν))) ∧
  (∀ (c₁ : ℝ) (_hc₁ : 0 < c₁) (c₂ : ℂ) (_hc₂ : c₂.im ≠ 0) (ν : ℝ) (_hν₀ : 0 < ν) (_hν₁ : ν < 1),
    (fun t : ℝ => (∫ ω, Complex.exp ((((t * (X ω : ℝ)) : ℝ) : ℂ) * Complex.I) ∂μ) - 1 - (c₁ : ℂ) * Complex.I * (t : ℂ) -
      (if 0 < t then c₂ else starRingEnd ℂ c₂) * (((|t| : ℝ) ^ (1 + ν) : ℝ) : ℂ)) =o[𝓝[≠] (0 : ℝ)] (fun t : ℝ => (|t| : ℝ) ^ (1 + ν)) →
    let a : ℝ := -((ν * c₂.im) / Real.Gamma (1 - ν)) / Real.cos (Real.pi * ν / 2)
    c₂.im < 0 ∧ 0 < a ∧ (fun R : ℝ => μ.real {ω | R < (X ω : ℝ)} - a * R ^ (-ν - 1)) =o[atTop] (fun R : ℝ => R ^ (-ν - 1)))
```
"Case 2" = second conjunct: mean `c₁>0` linear term, `|t|^{1+ν}` singularity, ν∈(0,1) ⇒ tail `~ a R^{-ν-1}` (for BGW tail exponent 3/2 take ν=1/2). Standalone forms (identical content, one case each; recommended entry points, smaller import closure): `Paper.AppendixA.tauberian` (below one, `Paper/AppendixA/Tauberian.lean`), `Paper.AppendixA.tauberian_above_one` (`Paper/AppendixA/TauberianAboveOne.lean`; closure 39 modules/5327 lines; its proof module `PaperProofs.AppendixA.TauberianAboveOne` has closure 38/5275, preferable to avoid the `Paper` wrapper). Real-valued nonneg versions `real_tauberian_below_one`, `real_tauberian_above_one` (`X : Ω → ℝ`, `_hX₀ : ∀ᵐ ω ∂μ, 0 ≤ X ω`; closures 40/48 modules). Elaborated for **nonnegative** X only (ℕ or ℝ≥0): BGW's X(1)−X(0) has both signs and mean 0, so the Tauberian must be applied to a nonnegative derived variable (e.g., an excursion/first-passage or the positive part with a transfer lemma), or a signed version must be written; the mean `c₁ > 0` hypothesis excludes mean-zero X.
Supporting generic pieces: `Paper.AppendixA.holomorphic_asymptotic` (Lemma A.1, `ψ : ℂ → ℂ` continuous on closed unit disc, holomorphic inside; `Paper/AppendixA/HolomorphicAsymptotics.lean`), `abel`, `riemann`, `positive_sine`; `Tauberian/*.lean` (Karamata, Abel, Dirichlet, Poisson-barrier, 56 files).
**Durrett 3.3.18-type smoothness**: no general statement. Found only
* `Tauberian/NonnegativeFirstMoment.lean:257` `theorem first_moment_of_characteristic_derivative (f : ℕ → ℝ) (hn : ∀ k, 0 ≤ f k) (hsum : HasSum f 1) {c₁ : ℝ} (hd : HasDerivAt (fun t : ℝ => ∑' k, (f k : ℂ) * Complex.exp ((((t * (k : ℝ) : ℝ)) : ℂ) * Complex.I)) ((c₁ : ℂ) * Complex.I) 0) : Summable (fun k : ℕ => (k : ℝ) * f k) ∧ (∑' k : ℕ, (k : ℝ) * f k) = c₁` (converse direction: derivative ⇒ finite mean, nonneg ℕ-valued);
* `Probability/StableNegativeMass.lean:244` `spectrally_positive_stable_charFun_hasDerivAt_zero … : HasDerivAt (fun u => charFun μ u) (Complex.I * ((∫ x, x ∂μ : ℝ) : ℂ)) 0` (only for spectrally positive stable laws);
* `Tauberian/RealRoundingDerivative.lean:59 hasDerivAt_CFroundingdifference` (rounding differences).
General `E|X|<∞ ⇒ charFun C¹ at 0 with φ'(0)=iE X` is NOT present (and I did not check Mathlib).

---

## F. Brownian motion, coupling

* Brownian motion is taken from Mathlib: `IsBrownianReal` via `public import Mathlib.Probability.BrownianMotion.Basic` (`Probability/PitmanBessel3.lean:8`). **No existence theorem** in DLQG1; docstring `Probability/PitmanBessel3.lean` l.217: "Existence of Brownian measures on these continuous path spaces is a separate obligation; no choice-defined Brownian law is introduced here." All statements take `(W : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure W] (hW : IsBrownianReal (fun t (f : C(ℝ≥0, ℝ)) => f t) W)` as hypotheses (e.g. `Paper.Section4.lem_cond_walk_bm`: `(W₄ : Measure C(ℝ≥0, Fin 4 → ℝ)) [IsProbabilityMeasure W₄] (hB : ∀ i : Fin 4, IsBrownianReal (fun t (p : C(ℝ≥0, Fin 4 → ℝ)) => p t i) W₄) (hI : iIndepFun (fun i p => pathCoordinate p i) W₄) : TendstoInDistribution (fun n z => UniformOnFun.ofFun {K | IsCompact K} (diffusiveStep n z)) atTop (fun p => UniformOnFun.ofFun {K | IsCompact K} (conditionedBrownianPath p)) (fun _ => conditionedVectorPathLaw 0 0) W₄`). Product of independent Brownian paths: `Probability/BrownianPathMeasure4.lean` (`fourPathProduct (W : Measure C(ℝ≥0, ℝ)) : Measure C(ℝ≥0, Fin 4 → ℝ)`, `fourPathProduct_isBrownianReal`, `fourPathProduct_iIndepFun`; closure 30 modules/5819 lines because it imports `RandomWalk.ConditionedLimitPathLaw2`).
* Pitman 2M−X: `Probability/PitmanBessel3.lean` (`scalarPitman (f : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ)`, `brownianMix`, 2 modules/399 lines); the whole 1-D Pitman theorem `W.map scalarPitman = bessel3PathLaw W₃` is recorded in the file as an **OPEN** docstring block (l.205ff); the discrete conditioned-walk version is proved: `Paper.Section5.pitman_transform_conditioned_prefix_law`, `RandomWalk/CanonicalPitmanLaw.lean`.
* Tightness criteria generic: `Probability/MomentTightnessContinuous2.lean`: `isTightMeasureSet_restrict_of_norm_fourth_moment` (E finite-dim; `(hzero : ∀ n ω, X n ω 0 = 0)`, `(hmom : ∀ n s t, s ≤ t → ∫ ‖X n ω t - X n ω s‖^4 ∂μ ≤ C * (t - s)^2)` ⇒ tight on `C(Icc 0 T, E)`; 2 modules/610 lines). Docstring `MomentTightnessContinuous.lean:401`: Mathlib's `IsKolmogorovProcess` does not export Kolmogorov–Chentsov. `continuousPath_tendsto_of_tight_of_fdd (μ ν : ProbabilityMeasure C(X, ℝ × ℝ)) (htight) (hfdd) : Tendsto μ atTop (𝓝 ν)` (`Probability/PitmanBessel3B.lean:166`) is the continuous-path analogue of D.3(3) (hard-coded to ℝ×ℝ values).
* **KMT / strong coupling / Skorokhod embedding**: searched `KMT|Komlos|Komlós|strong approximation|Skorokhod embedding|coupling` — nothing (the only "Denisov–Wachtel" hits are the comments saying they were *avoided*). NOT AVAILABLE. Gaussian tail/maximal (Mill's ratio, reflection principle for BM): none found (`reflection` hits are geometric); Kolmogorov's maximal inequality only as `private theorem kolmogorov_max` in `Probability/HeavyTailMaximal.lean:188` (bounded summands, via Doob).

---

## G. Other reusable probability (all generic unless marked)

| Need | Declaration (file) | Signature (essential) |
|---|---|---|
| ℤ-indexed independence from cuts | `iIndepFun_of_indepFun_int_cuts` (`Probability/CutIndependence.lean`, 69 lines) | `{β : ℤ → Type*} [∀ j, MeasurableSpace (β j)] {μ} [IsProbabilityMeasure μ] {G : ∀ j, Ω → β j} (hcut : ∀ k : ℤ, IndepFun (fun ω (j : {j : ℤ // j ≤ k}) => G j ω) (fun ω (j : {j : ℤ // k + 1 ≤ j}) => G j ω) μ) : iIndepFun G μ` (also `iIndepFun_of_indepFun_int_splits`, `Probability/SplitIndependence.lean`) |
| two-sided independence from two halves | `iIndepFun_int_of_two_sides` (`Probability/IndependenceTwoSided.lean`) | `{D : ℤ → Ω → ℤ} (hD : ∀ k, Measurable (D k)) (hR : iIndepFun (fun n : ℕ => D ((n : ℤ) + 1)) μ) (hL : iIndepFun (fun n : ℕ => D (-(n : ℤ))) μ) (hLR : IndepFun (fun ω (n : ℕ) => D (-(n : ℤ)) ω) (fun ω (n : ℕ) => D ((n : ℤ) + 1) ω) μ) : iIndepFun D μ` |
| 0–1 law | `iid_sequence_hs_zero_one` (Hewitt–Savage, `Probability/IIDHewittSavage.lean`, 2 modules) — see §B; Kolmogorov 0–1: not in DLQG1 (use Mathlib); `prob_eq_one_of_zero_one_of_pos` (`Probability/UnboundedAboveOfUniformTail.lean`) | `prob_unbounded_above_ge_of_uniform_tail_int … : c ≤ μ {ω | ∀ A : ℤ, ∃ k, A < S k ω}` |
| decreasing σ-algebras, trivial intersection | `condExp_ae_eq_mean_of_trivial`, `tendsto_eLpNorm_condExp_iInf`, `integral_mul_eq_mul_integral_of_backward_factorization` (`Probability/BackwardIndependenceAssembly.lean`, 1 module) | `(F : ℕ → MeasurableSpace Ω) (hF : ∀ k, F k ≤ m0) (hanti : Antitone F) (htriv : ∀ s, MeasurableSet[⨅ k, F k] s → μ s = 0 ∨ μ s = 1) …` ; KMSW instance: `Paper.Section4.filtration_mono` (Lemma 4.15; `sourceCutFiltration x`, 0–1 for `⨅ j, sourceCutFiltration x (j+1)`) |
| Hoeffding | `finiteAlphabetHoeffding` (`Probability/FiniteAlphabetHoeffding.lean`) | `[Fintype α] … (hX : ∀ s, Measurable (X s)) (hind : iIndepFun X μ) (hlaw : ∀ s, μ.map (X s) = ν) (L) (hL : 0 < L) (δ) (hδ : 0 < δ) : μ.real {ω | ∃ a : α, δ < |(L:ℝ)⁻¹ * ∑ s ∈ range L, (if X s ω = a then 1 else 0) - ν.real {a}|} ≤ 2 * Fintype.card α * Real.exp (-2 * δ^2 * L)` (finite alphabets only; uses Mathlib `SubGaussian`). Azuma/Chernoff generic: none (`Chernoff` only in `PaperProofs/Section3/UIBOTRootWindowConcentration.lean:52`, KMSW-specific) |
| Borel–Cantelli | no use of Mathlib's `measure_limsup_*`; renewal-style counting: `ae_infinite_of_geometric_count` (`Probability/RenewalCountDichotomy.lean`) | `(hrenew : ∀ m : ℕ, …)` geometric success events ⇒ infinitely many a.s. |
| conditional/regular conditional laws | `map_pair_eq_prod_of_restrict_map_eq_smul`, `condDistrib_ae_eq_const_of_restrict_map_eq_smul` (`Probability/ConditionalLawFromTests.lean`); `map_restrict_iUnion_inter_eq_smul` (`Probability/CountableRegenerationAssembly.lean`) | `(htest : ∀ A, MeasurableSet A → (μ.restrict (H ⁻¹' A)).map F = μ (H ⁻¹' A) • ρ) : μ.map (fun x => (H x, F x)) = (μ.map H).prod ρ` |
| equality-in-law transport | `map_eq_of_ae_determined` (`DeterminedStationarity2.lean`); `map_eq_of_tendsto_of_map_eq` (`LawInvarianceLimit.lean`: limit of laws invariant under continuous `m` is invariant); `measure_eq_of_integral_mul_sinc_eq_nnreal` (PitmanBessel3*; characterization by sinc transform) | |
| shift-invariance independence | `indepFun_increment_future_shifted` (§B) | |
| stopping-time frontier decomposition | `indepFun_frontier_of_strongMarkov`, `map_comp_codeShift_stoppingTime` (`Probability/FrontierIndependence.lean`) — `Fin 3`-bound; `Paper.Section4.thin_ind`, `finite_ind` KMSW-bound | |

Statements named in your list: CutIndependence ✔ (generic); FrontierIndependence ✔ (Fin 3 walk only); BackwardIndependence* ✔ (generic `BackwardIndependenceAssembly`).

---

## H. Build cost (transitive import closure inside `DirectedDistances`)

Script: `/tmp/claude-636356804/-home-ewain/764ac799-278d-4fd9-af85-a143cf1c3674/scratchpad/closure.py` (run `python3 -I closure.py`); parses `import`, `public import`, `import all`, `meta import` at file head; counts modules and `wc -l` lines. `mods` = full closure (what must be built); `pubmods` = public-import-only closure; `extMathlib` = distinct non-DLQG1 modules directly imported by the closure (Mathlib files, not their closures). Whole library: **2768 modules (incl. root), 873,113 lines**; core CI build there took 8058 s with 4 threads (VERIFICATION.md).

| Candidate top module (recommended role) | mods | lines | pubmods |
|---|---:|---:|---:|
| `DirectedPath.Distance` (sdp) | 1 | 82 | 1 |
| `DirectedPath.LongestDistance` (ldp) | 2 | 251 | 2 |
| `DirectedPath.Bounded` + `Separator` (Busemann cancellation) | 6 | 614 | 6 |
| `PlanarMap.CombinatorialMap` | 1 | 490 | 1 |
| `PlanarMap.GeneralPlaneMap` (drawing, directed, missing) | 3 | 851 | 3 |
| `PlanarMap.GeneralEndpointGeodesic` (map→quiver, geodesic) | 10 | 1916 | 10 |
| `PlanarMap.RootedLocallyFiniteMap` | 7 | 2116 | 7 |
| `PaperProofs.SourceResults.D39GeometricSourceProviderV2` (BS topology) | 21 | 6471 | 21 |
| `Probability.PowerTailBounds` | 1 | 661 | 1 |
| `Probability.HeavyTailMaximal` | 1 | 743 | 1 |
| `Probability.TwoSidedFluctuation` | 2 | 918 | 2 |
| `Probability.StrictStableLaws` | 1 | 161 | 1 |
| `Probability.StableCLT` | 1 | 208 | 1 |
| `Probability.SkewedStableProcessFdd` | 9 | 1152 | 9 |
| `Probability.ScaledPartialSumWindow` | 25 | 6954 | 25 |
| `Probability.ScaledWindowModulusGtOne` (tightness 1<ν<2 and ν<1) | 34 | 12,315 | 34 |
| `Probability.ScaledWindowSeparatedCuts` (tightness ν<1) | 32 | 10,998 | 32 |
| `Probability.SkorokhodJ1WindowConvergence` (tight+fdd) | 34 | 9783 | 33 |
| `Probability.SkorokhodJ1LocalLawCriterionFinal` (local J1 laws) | 39 | 11,975 | 38 |
| `Probability.SkorokhodJ1LocalProjectiveLimit` | 32 | 9941 | 5 |
| `Probability.WholeLineGlueLaw` (whole-line gluing) | 45 | 13,580 | 44 |
| `Probability.MomentTightnessContinuous2` | 2 | 610 | 2 |
| `Paper.AppendixA.TauberianAboveOne` (Prop 6.1 Case 2) | 39 | 5327 | 34 |
| `PaperProofs.AppendixA.TauberianAboveOne` (no wrapper) | 38 | 5275 | 33 |
| `Paper.Section6.Tauberian` (Prop 6.1, both cases) | 47 | 6238 | 42 |
| `Paper.AppendixA.RealTauberianAboveOne` | 48 | 6182 | 37 |
| `Tauberian.RealPowerCharacteristic` | 4 | 349 | 4 |
| `Tauberian.NonnegativeFirstMoment` | 1 | 293 | 1 |
| `Probability.CutIndependence` | 1 | 69 | 1 |
| `Probability.IIDHewittSavage` | 2 | 469 | 2 |
| `Probability.FiniteAlphabetHoeffding` | 1 | 218 | 1 |
| `Probability.BackwardIndependenceAssembly` | 1 | 238 | 1 |
| `Probability.IndependenceTwoSided` | 2 | 349 | 2 |
| `Probability.ConditionalLawFromTests` | 1 | 61 | 1 |
| `Probability.ShiftIndependenceInduction`+`SplitIndependence`+`DeterminedStationarity2` | 5 | 499 | 5 |
| `Probability.PitmanBessel3` (Brownian/Pitman) | 2 | 399 | 2 |
| `Probability.BrownianPathMeasure4` | 30 | 5819 | 28 |
| `RandomWalk.IIDCodeStrongMarkov` (Fin 3 only) | 28 | 5215 | 25 |
| `RandomWalk.IIDWalkFunctionalConvergence` (Fin 3 only) | 39 | 8914 | 37 |
| **Avoid:** `Probability.StableProcessPathSupport` | 1226 | 410,789 | 1138 |
| **Avoid:** `Recursive.BusemannWindowLimitSDP` | 385 | 110,527 | 365 |
| **Avoid:** `Paper.Section1.BusemannConvergence` (Thm 1.6) | 1228 | 411,050 | 1140 |

**Union closures**
| Recommended import set | mods | lines | pubmods |
|---|---:|---:|---:|
| UNION-A: `ScaledWindowModulusGtOne`, `SkewedStableProcessFdd`, `SkorokhodJ1WindowConvergence`, `SkorokhodJ1LocalLawCriterionFinal`, `WholeLineGlueLaw`, `PowerTailBounds`, `Paper.AppendixA.TauberianAboveOne`, `DirectedPath.Distance`, `DirectedPath.LongestDistance` | **102** | **24,366** | 96 |
| UNION-B: A + `CutIndependence`, `IIDHewittSavage`, `FiniteAlphabetHoeffding`, `BackwardIndependenceAssembly`, `IndependenceTwoSided`, `ConditionalLawFromTests`, `StrictStableLaws` | **111** | **25,931** | 105 |
| UNION-C: B + `PlanarMap.CombinatorialMap`, `PlanarMap.GeneralPlaneMap`, `Probability.BrownianPathMeasure4` | **144** | **32,601** | 136 |

UNION-C is ≈ 5.2% of modules and 3.7% of lines of the library; excluding `BrownianPathMeasure4` (pulls 30 modules of 3-step conditioned-walk code, not needed for BGW) it is smaller still. Wall-clock not measured (no builds allowed); line-proportional extrapolation of the 8058 s core run is only a rough order-of-magnitude (a few minutes to ~15 min with 4 threads, plus unavoidable Mathlib build/cache).

---

## I. Module-system and licensing facts

* Every one of the 2767 `.lean` files under `DirectedDistances/` has a line `module` (checked: `grep -L '^module$'` → 0). Imports: 2766 files contain `public import`; plain `import DirectedDistances…` lines: 829; `import all …`: 127 (e.g., `import all DirectedDistances.KMSW.KMSWWindowInfiniteMaps`, 7 uses; `import all DirectedDistances.Probability.SkorokhodJ1WholeLineLocal`, 6 uses).
* Sections: 2705 files use `public section`; 59 use `@[expose] public section` (exposes all definitions' bodies); 3 files have no `public section` (`DeliveryVerificationRoot.lean`, `PaperProofs/Section5/Prop516GeomToCombBallIso16.lean`, `PaperProofs/Section3/BoundaryChanneledGeometry18.lean`); 3905 individual `@[expose]` attributes appear on `def`s inside plain `public section`s. Consequence for reuse: a `def` in a plain `public section` WITHOUT `@[expose]` is not unfoldable downstream (module system); theorem statements are fine. E.g. `Probability/HeavyTailMaximal.lean` and `Probability/PowerTailBounds.lean` are plain `public section` (their public `def`s, e.g. `twoSidedWalk`, carry an explicit `@[expose]`; helpers such as `psum`/`psumSq` are `private`). Check `@[expose]` on any def you need to `unfold`/`simp [def]` before relying on it.
* `DirectedDistances.lean` = `module` + `public import DirectedDistances.DeliveryVerificationRoot` (the whole 2767-module library) — do NOT import the root.
* Lake: package `DirectedDistances` v0.1.0, `[[lean_lib]] name = "DirectedDistances"`, `defaultTargets = ["DirectedDistances"]`; `[[require]] mathlib scope = leanprover-community rev = "v4.36.0-rc2"`; `lean-toolchain` = `leanprover/lean4:v4.36.0-rc2`; `leanOptions`: `pp.unicode.fun = true`, `relaxedAutoImplicit = false`, `weak.linter.mathlibStandardSet = true`, `maxSynthPendingDepth = 3` (options apply when building DLQG1's own modules; downstream files compile with downstream options). `verification/` is not part of the lib.
* Blockers / cautions for a downstream Lake git dependency:
  1. Toolchain and Mathlib must be exactly `v4.36.0-rc2` / rev `9d581dfff…`; a different Mathlib pin makes the DLQG1 modules unbuildable (or forces rebuilding them). Pin your project to the same revs.
  2. `require … from git "https://github.com/jacopoborga/DLQG1-bipolar-triangulations-Lean" @ "5c4602b…"` builds only the modules you import (Lake builds the transitive closure, not the full lib); so import narrow modules (§H); never `import DirectedDistances`.
  3. Many "paper-facing" `Paper.*` wrappers are `by exact PaperProofs.…` and import the entire proof chain; prefer `PaperProofs.*`/`Tauberian.*`/`Probability.*` modules (e.g. `PaperProofs.AppendixA.TauberianAboveOne`).
  4. Measurable/Borel instances on `C(A,B)`, `UniformOnFun …`, `D39GeomRootedMapClass` are `local instance`s in each consuming file (e.g. `Paper/Section4/CondWalkBM.lean`, `Paper/Section3/UIBOTLocalLimit.lean`) → re-declare `borel` locally downstream. In contrast, the `CadlagLocal`/`WholeLineCadlag`/`J1WindowD` metric/Borel instances are global public `instance`s (`@[instance_reducible]`).
  5. Elaboration heavy: universe-polymorphic `D39*` structures (`.{0}` annotations needed).
  6. Heavy dependencies are non-obvious: `Probability.StableProcessPathSupport`, `…BusemannConvergenceIdentified` pull 1200+ modules; `RandomWalk.TwoSidedIIDCodeMeasure` imports `KMSW.*`; `BrownianPathMeasure4` imports `RandomWalk.ConditionedLimitPathLaw2`.
  7. No `sorry`; 0 declared axioms (the 5 `axiom` grep hits are comments). VERIFICATION.md: only `propext`, `Classical.choice`, `Quot.sound`; fresh-kernel replay of `DirectedDistances.DeliveryVerificationRoot` passed.
* Licence: `LICENSE` = Apache License 2.0 (standard text; appendix boilerplate left unfilled `{yyyy} {name of copyright owner}`). `NOTICE`: "DLQG1-bipolar-triangulations-Lean — Copyright 2026 Jacopo Borga. Mathematical source: Directed distances in bipolar-oriented triangulations: exact exponents and scaling limits, by Jacopo Borga and Ewain Gwynne. Built using Lean 4, Mathlib, Lake and elan. Individual source notices and third-party dependency licenses retain their effect." File headers: "Copyright (c) 2026 DirectedDistances contributors. All rights reserved. Released under Apache 2.0 license as described in the file LICENSE." `CITATION.cff`: `license: Apache-2.0`, asks to cite software (v0.1.0, repo above) and the paper (arXiv 2510.26123). Reuse obligations (Apache-2.0): keep licence/NOTICE and copyright headers in any copied file, mark modifications; import-as-dependency imposes nothing beyond attribution. `formalization.yaml`: author endorsement recorded as "other"; "no endorsement by other paper authors is asserted".

---

## REUSE RECOMMENDATIONS (ranked)

Fit: DIRECT = import and apply (hypotheses match BGW up to bookkeeping); ADAPT = pattern/proof reusable, statement must be re-done; NOT AVAILABLE.

| # | BGW (2609.22514) need | DLQG1 export(s) | Fit | Notes |
|---|---|---|---|---|
| 1 | Tauberian Prop. 6.1 case 2 (char. fn expansion with `c₁ iτ + c₂|t|^{3/2}` ⇒ tail `~ a R^{-3/2}`) | `Paper.AppendixA.tauberian_above_one` (via `PaperProofs.AppendixA.tauberian_above_one`), `Paper.Section6.tauberian_characteristic` (both cases) | DIRECT (with caveat) | `X : Ω → ℕ`, requires mean `c₁ > 0`: BGW's mean-zero signed increment is NOT covered; apply to a nonneg auxiliary variable or re-prove a signed version. 38–39 modules / ~5.3k lines. Real nonneg version: `real_tauberian_above_one` |
| 2 | Quiver SDP/LDP distances with ∞, shortest/longest paths, acyclicity, Busemann cancellation along a common separator | `DirectedDistances.sdp`, `ldp`, `IsShortest`, `IsLongest`, `acyclic`, `sdp_triangle`, `sdp_difference_eq_of_common_separator`, `ldp_eq_top_of_unbounded` (`DirectedPath/*`) | DIRECT | 1–6 modules, <700 lines; instantiate with a `Quiver` of oriented edges of the Mullin-decorated map. `ℕ∞`-valued `sdp` matches "∞ if no directed path" |
| 3 | Stable-FCLT tightness for iid increments (α=3/2, mean 0, P[|X|>x]≤C x^{-3/2}) | `scaledPartialSumWindow_isTight_gt_one`, `heavyTail_maximal`, `scaledPartialSumWindow_sampleMax_tight`, `exists_powerTailBound`, two-sided `twoSidedWalk_fluctuation` | DIRECT | 34 modules / 12.3k lines (`ScaledWindowModulusGtOne`). Input to Whitt-type FCLT; window `[0,T]`, one side at a time |
| 4 | Finite-dimensional convergence of scaled sums to skew-stable process | `tendsto_skewStable_processVector_law`, `charFun_hexp_of_pos_expansion`, `exists_skewStable_blockVector_limit` | DIRECT given `hexp` | Needs the char-fn expansion `1 − κ|t|^{3/2}` which is **NOT** derived from the tail in DLQG1; write `tail ~ c x^{-α} ⇒ expansion` (≈ converse of Prop 6.1) — NOT AVAILABLE |
| 5 | Tight + fdd ⇒ convergence in J1 window; window ⇒ local J1 on [0,∞); two-sided gluing | `tendsto_of_tight_of_fdd`, `tendsto_of_tendsto_finiteCutoffWindows`, `tendsto_map_finiteCutoffWindows_of_factor`, `wholeLineGlueZero`, `tendsto_probabilityProduct_map_wholeLineGlueZero`, `CadlagLocal`, `WholeLineCadlag` | DIRECT (topology) / ADAPT (assembly) | The generic assembly "iid sums ⇒ local-J1 limit" is not packaged: copy the pattern of `sdp_window_tendsto_exists` (`Recursive/BusemannWindowLimitSDP.lean`). Left-limit reversal convention for X(−t) built into `wholeLineGlueZero` (matches ERRATA note). Local J1 / glue closures 39–45 modules / 12–14k lines |
| 6 | "Two-sided 3/2-stable Lévy process with only upward jumps" as limit object | `StablePartitionLaw`, `SpectrallyPositiveStableLaw`, `SymmetricStableProcessLaw`, `isClosed_j1Window_jump_lower_bound` | ADAPT | Limit is a predicate on a law (partition char. fn), not a constructed Lévy process; no-negative-jump property proved separately and only inside heavy modules (`Probability/StableProcessPathSupport.lean`, 1226-module closure) → copy lemma, don't import |
| 7 | Independent increments on ℤ, two-sided independence, stationarity under shift, 0–1 laws | `iIndepFun_of_indepFun_int_cuts`, `iIndepFun_int_of_two_sides`, `indepFun_increment_future_shifted`, `map_eq_of_ae_determined`, `iid_sequence_hs_zero_one`, `condExp_ae_eq_mean_of_trivial`, `tendsto_eLpNorm_condExp_iInf`, `integral_mul_eq_mul_integral_of_backward_factorization` | DIRECT | Each 1–5 modules, ≤500 lines; generic |
| 8 | Tail → power-law bounds, truncated moments | `exists_powerTailBound`, `truncated_*_power_tail_bound`, `tail_first_moment_power_tail_bound` (`Probability/PowerTailBounds.lean`) | DIRECT | 1 module / 661 lines |
| 9 | Local limits / Benjamini–Schramm of rooted maps | `d39LocalDistanceV2`, `D39GeomRootedMapClass`, `D39DomainRootedMapV2`; `BSLocalCriterion*`; `RootedLocallyFiniteMap` | ADAPT | Needs plane drawing (`DirectedPlaneMapWithMissing`) or use countable-dart `RootedLocallyFiniteMap`; 21 modules / 6.5k lines; Borel instance must be re-declared locally. BGW probably only needs the abstract limiting walk, not maps ⇒ low priority |
| 10 | Finite combinatorial maps, faces, rooted outer face, directed acyclic maps with quiver SDP/geodesics | `CombinatorialMap`, `DirectedMapWithMissing`, `mapQuiver`, `MapPath`, `IsXDPGeodesic`, `mapQuiver_acyclic` | ADAPT | Finite only; DirectedMapWithMissing demands `outer`/`missing` fields tailored to BG25 (missing edges on external face). A Mullin-decorated map could instantiate it (tail dart = orientation) |
| 11 | Brownian motion, mated-CRT inputs | `IsBrownianReal` (Mathlib), `fourPathProduct`, `brownianMix`, `scalarPitman`, `isTightMeasureSet_restrict_of_norm_fourth_moment`, `continuousPath_tendsto_of_tight_of_fdd` | ADAPT | Brownian laws are hypotheses (no existence theorem); fourth-moment tightness criterion reusable; Pitman 1-D whole-path theorem is stated OPEN in docstring |
| 12 | Strong Markov / stopping-time independence for iid steps | `iidCodeMeasure_strongMarkov`, `indepFun_frontier_of_strongMarkov`, `codeShift`, `codePast` | ADAPT | Hard-coded to `ℕ → Fin 3` with 3 steps; the proof pattern (shift preserves iid measure; `MeasurableSet[codePast k]` stopping times) transplants to `ℕ → Fin 4` (Mullin 4 steps) |
| 13 | Walk in cone estimates / conditioned walks | `cone_prob_lower_corrected`, `conditionedVectorPathLaw`, `lem_cond_walk_bm`, `ConeClosedFormLower` | ADAPT (3-step only) | Exact quadrant count specific to 3-step walk; Denisov–Wachtel NOT AVAILABLE |
| 14 | Hoeffding / concentration | `finiteAlphabetHoeffding` | DIRECT (finite alphabets) | Generic Azuma/Chernoff NOT AVAILABLE |
| 15 | Busemann function existence/uniqueness on a bi-infinite boundary | `IsIdentifiedM0BusemannSDP`/`LDP`, `thm_busemann`, `thm_busemann_property`, `thm_busemann_tail` | NOT AVAILABLE (KMSW only); pattern ADAPT | Statements over `W : ℤ → Fin 3` and `M0CutData`; reuse only the definition pattern + `sdp_difference_eq_of_common_separator` |
| 16 | Mullin bijection / spanning-tree-decorated maps / dual maps / orientation from contour exploration | — | **NOT AVAILABLE** | Searched `spanning|Mullin|dual|tree` in all .lean: only KMSW "inverse trees" for bipolar (`PlanarMap/BipolarCanonicalTrees.lean`, `BipolarParentTrees.lean`) and comments. `Paper.Section3.kmsw` (KMSW bijection, `Paper/Section3/KMSW.lean`) is the 3-step bipolar analogue, a template for how to state a walk↔map bijection |
| 17 | KMT strong coupling of walk with BM; Skorokhod embedding | — | **NOT AVAILABLE** | Searched KMT/Komlós/strong approximation/Skorokhod embedding/coupling: no hits |
| 18 | Denisov–Wachtel cone estimates | — | **NOT AVAILABLE** | Explicitly avoided via closed-form count (`RandomWalk/ConeProbLowerCorrected.lean`) |
| 19 | Whitt-type heavy-tailed FCLT as a single theorem (iid ⇒ local J1 limit) | pieces #3,#4,#5 | **NOT AVAILABLE as one theorem** | Remaining: tail ⇒ expansion, existence/identification of limit law, no-negative-jump, assembly |
| 20 | Local CLT; `E|X|<∞ ⇒ φ ∈ C¹` (Durrett 3.3.18) | `spectrally_positive_stable_charFun_hasDerivAt_zero`, `first_moment_of_characteristic_derivative` (special cases only) | **NOT AVAILABLE** (general) | Check Mathlib for `charFun` differentiability before writing |

Suggested import set for BGW: UNION-B (111 modules, 25.9k lines): items 1–5, 7, 8, 14. Add `PlanarMap.CombinatorialMap`/`GeneralEndpointGeodesic` only if the map is built as a `DirectedMapWithMissing`; otherwise state the map as your own `Quiver` and reuse `DirectedPath.*`.
