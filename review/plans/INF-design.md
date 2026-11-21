# INF-design: the infinite maps (§2.4–2.7) and §3 up to Theorem 1.5 on the frozen carriers

Author: Sonnet design agent D3, 2026-11-21. Read-only on `DirectedUST/`; artifacts are this file and transient probes
(`.lake/probes/D3/`, deleted at the end; every statement used below is reproduced verbatim in Appendices A–D, and the
evaluation harness in Appendix E). Sources read: `CLAUDE.md`, `ERRATA.md`, `STATUS.md`, `carriers.md` Q3/Q4/Q5/Q7, `COMB-design.md`,
`paper.txt` L1216-1961 and L1962-2273, the frozen `Future/*`, `Geodesic/*`, `MullinMap/*`, `Triangulation/*`, `Walk/*`, `Anchors/Thm_1_5`,
`DEPGRAPH.md` (closure of `thm:1.5`), the landed `Procedure/{WF,Stacks,…}`, `Internal/Section3/Lemma34`, `tools/ref/busemann.py`.

## 0. Verdict

1. **No defect in any frozen definition on the infinite side.** `FutureVertex`, `instQuiverFutureVertex`, `xVertex`, `hitTimeL/R`, `IsBusemann`,
   `orientation`, `MullinVertex.dist`, `leftmostGeodesic` all behave as the paper's objects on every input tested (§1.2: exhaustive for walks of
   length ≤ 7, 80 random walks of length 20–60, agreement with the Python oracle `tools/ref/busemann.py` on cut times, Busemann values and the
   time-pair multiset of the orientation). No author ruling needed. AUTO-4's window rule is confirmed by evaluation (0 failures on all `c ≤ d ≤ 20`, 40 walks).
2. **Correction to the brief's chain (a scoping fact, not a defect).** The published closure of `thm:1.5` (84 nodes, recomputed from `DEPGRAPH.md`) does **not**
   contain Lemmas 2.11, 2.12, 2.13, 2.16, 2.21, Def 3.7 or Cors 3.8–3.11 (those are in the 204-node closure of `thm:1.7.1`). The proof of Thm 1.5 uses
   only Prop 3.5, Lemma 3.2, Lemma 2.20 / (3.1), Lemma 3.4 and the finite-prefix structure of §2.7. I therefore split the chain into
   **Tier A = Theorem 1.5 (design complete, ~6.0k lines, no planar topology, no Jordan lemma)** and **Tier B = geodesics, Cors 3.8–3.11, Lemmas 2.11–2.13, 2.16, 2.21
   (statements elaborated, packets sketched, ~11k lines, the planar-topology risk lives here)**. Tier B is not on the path of `thm_1_5`.
3. **Key simplification found.** Directed reachability to the cut vertex (the substance of `sec3#branch-through-cut`) does not need Lemmas 2.11/2.12 or any
   tree theory: at a critical stage the left stack consists exactly of the yellow edges, so every red edge has both darts oriented (it was popped) and every
   yellow edge is oriented away from `x_0`; the parent-pointer induction on vertex ids gives a directed path to `u_T` (§2.3, packet INF-A3).
4. **Lemma 3.2 is purely a procedure invariant** (carriers Q4 is right), but the invariant must be formulated carefully: the naive "all new darts of both stacks have
   endpoints in `{u_n} ∪ new`" is FALSE for `rst` (its darts end at blue vertices, old or new; counterexample: seed 700 of Appendix E, `n = 1`, `N = 5`). The corrected
   invariant `CutInv` (Appendix D) passes on all cut times and all later stages of 40 random walks.
5. **Almost-sure existence of every `x_k`** (graph node `eq:2.27#almost-sure`, SOURCE_GAP) is proved from Lemma 3.4 (i.i.d. excursions, landed) and the second
   Borel–Cantelli lemma, not from recurrence of the walk (§2.5): about 350 lines.
6. **Monotonicity of the orientation (`E_{0,m} ⊆ E_{0,n}`)** is the one place where the infinite side genuinely depends on the Prop 2.7 packets (contour append, COMB `P4`).
   Everything of Tier A except `sdp_stage_eq` and the measurable version can run before it lands.

## 1. Frozen-definition reconnaissance

### 1.1 What each definition computes and what it forces first

| Frozen declaration | Computes (checked) | Stability / monotonicity lemma it forces first |
|---|---|---|
| `prefixList Z n` = `(range n).map Z`; `walkAt Z n` = last of `walkPos` | the first `n` steps; `W(n)` | `prefixList Z (n+1) = prefixList Z n ++ [Z n]` (trivial) |
| `MullinTriangulation.ofWalk xs` = `foldl step init` | `t_n` as an append-only dart structure | `vred_prefix_mono`: `(ofWalk (prefixList Z m)).vred <+: (ofWalk (prefixList Z n)).vred` for `m ≤ n` (every step only appends to `vred`; `pushL` appends `true`, `pushR` appends `false`, pops do not touch it). ~100 lines. |
| `FutureVertex Z` (`val`, `val = 0 ∨ ∃ n, vred[val]? = some true`) | a red vertex id of some `t_{0,n}`; equal iff `val` equal (proof field) | by `vred_prefix_mono` the `∃ n` can be taken as `∀ n ≥ n₀`; `IsVert xs v` (Appendix A) is monotone in the stage |
| `instQuiverFutureVertex` (`Hom a b = {x : MDart // ∃ n, x ∈ orientation (prefix n) ∧ tailM = a ∧ headM = b}`) | one arrow per dart id `x` that is oriented at some stage with the right endpoints | `orientation_prefix_mono`, `tailM/headM_prefix_stable` (A4). Without them the arrow type could in principle contain two arrows `x` with different endpoints. **Evaluated: stable on all 21 844 walks of length 1–7 and on 80 random longer walks.** |
| `orientation xs` = `toData.orient` | both darts of a tree edge off `ba`, the clockwise dart of each `ba` edge, the first-crossed dart of each non-tree edge; no half edges | contour append (COMB `P4`) + dictionary `baSeg = lst.reverse.map inl` (`SurgeryDict.toData_baSeg`, PR2, present in the working tree) |
| `hitTimeL/R Z k` (`Nat.find` of `∃ n, W(n).i = -k`) | `τ_k`, `η_k` (first hitting times), `none` iff the level is never reached | measurability: `{hitTime = n}` depends on the first `n` coordinates (`IsCoordStoppingTime`, ~120 lines) |
| `xVertex Z k` | `x_0 = 0`; `x_{-j} = u_{τ_j}`, `x_j = u_{η_j}`; `none` iff the hitting time is infinite **or `vred[u_n]? ≠ some true`** | `u_red : vred[(ofWalk xs).u]? = some true` (from `WF.edge_green`, ~40 lines) so that `xVertex = none ↔ hitTime = none`; `xVertex_isSome_iff` |
| `IsBusemann ω X` | `X 0 = 0` and the eventual-stabilisation relation of (1.5) along every injective sequence reachable from both `x_k`, `x_{k'}` | admissible sequences must exist (footnote 3) or the uniqueness half is vacuous: `w_j = x_{-K-j}`, §2.4 |
| `MullinVertex.dist xs a b` | finite stage distance `sdp` (`none` if `⊤` or an id is not a vertex) | `sdp_stage_eq` (stage-`T` distance = infinite-map distance at a critical `T`), used to make `X` a function of a finite prefix |
| `leftmostGeodesic xs`, `geodesicArrows`, `leftmostBoundaryArcWith dist xs` | the clockwise boundary arc of the union of geodesic arrows from `u_0` to `u_n` (literal Def 2.14, no greedy rule) | frozen only for the pair `(x¹, x²)`; the pairs `(x_k, u_{T_m})` of Cors 3.8–3.10 need the general node `def:2.14#leftmost-general` (AUTO-15), §3.2 |

### 1.2 Evidence (frozen definitions evaluated; harness in Appendix E)

Python oracle: `tools/ref/busemann.py` (`Prefix`, `cut_times`, `busemann`, time-pair darts `(a, b, tail-step, head-step)` with vertex id = creation step). Lean side: the frozen
`step`, `orientation` (= `toData.orient`), `tailM`, `headM`, `alp`, `triOf`, with vertex ids converted to creation steps through `vred.length` of the prefixes.

| Check | Input | Result |
|---|---|---|
| E6: (i) stage stability (`vred` prefix; every `E_{0,n}` dart is in `E_{0,n+1}` with the same `tailM`, `headM`, both red); (ii) `(3.1)` in stack form (`lst` all yellow ∧ `rst` all purple ⇔ `n ∈ S`); (iii) Lemma 3.2 on the undirected arrow graph of stage `N = |w|`, at every cut time | **all 21 844 walks of length 1..7** | 0 failures |
| E3: same three checks; plus Busemann `B(k) = d(x_k,u_T) − d(x_0,u_T)`, `|k| ≤ 3`, at **every** cut time `T ≥ max(τ_3, η_3)` | 40 random walks (seeds 100–139), length 60 | 0 failures; 13 walks have a Busemann value, `B` is the same at all later cut times (up to 13 cut times per walk); `T` and `B` equal the Python oracle on 13/13; cut times equal on 40/40 |
| E4: multiset of `(a,b,tail step,head step)` of the Lean orientation vs the Python model; AUTO-4 window rule: for all `c ≤ d ≤ 20`, the time-pair multiset of the shifted walk `E_{c,d}` equals that of the darts of `E_{0,d}` passing the rule (red/yellow `c ≤ a`, black `c < a`, `b ≤ d`) | 40 random walks of length 20 (seeds 300–339) | multiset equal 40/40; window `bad = 0` on every walk |
| E5: `xVertex(-k)` = head of the `k`-th yellow dart of `lst.reverse` (identification `x_{-k}` = yellow arc, Lemma 2.20) | 12 random walks, length 50 | 12/12 |
| E7: invariant `CutInv` (Appendix D) at every cut time `n` and every stage `m ≥ n` | 40 random walks, length 40 | holds; the variant with an endpoint clause for new `rst` darts fails (seed 700, `n = 1`, `m = 5`) |

Observations (no defect):
* `IsSimultaneousRunningMin` requires `1 ≤ n`; stage `0` is critical in stack form (`lst = rst = []`), `u_0 = 0`. `m_{0,0}` has the single vertex `0`. So the cut-vertex lemmas are
  stated with `IsCriticalAt (prefixList Z n)` (stack form) and `n = 0` is covered; for `n ≥ 1` `isCriticalAt_iff` identifies it with the frozen `IsSimultaneousRunningMin`.
* A vertex of `m_{0,n}` has two forms of id: red ids `v` with `vred[v] = true` (plus `0`). New ids are `≥ |vred_n|`. The only red/new interface at a critical stage is `u_n`.
* `x_k` (`k > 0`) is `u_{η_k}` (the red endpoint of the active edge at the first time `R = −k`), `x_{−j} = u_{τ_j}`; both agree with the oracle.
* Window rule: AUTO-4 as stated in ERRATA is correct and complete as evaluated; `carriers.md` Q3(b)'s statement (red `c ≤ a`, black `c < a`, `b ≤ d`) is the same rule.

## 2. Lemma chain

All statements below are in Appendices A–D and elaborate against the frozen modules (`sorry` only in probes). Namespace `DirectedUST.Inf` (checked: none of
`uVert, IsVert, busemannFn, InfPath, IsCriticalAt, stageEmb, RotInf, measurable_stopped, InWindow` is used in the project or in DLQG1; `pathDarts` exists only as `KMSWMapIsoCode.pathDarts`).

### 2.1 Tier A: Theorem 1.5

Final assembly (Appendix A, `thm_1_5_assembled`, **proved in the probe from the sorried ingredients**; it is the body of the provider `Internal/Anchors/Thm_1_5.lean`):

```
theorem thm_1_5_assembled : (∀ᵐ ω ∂walkLaw, ∃! X, IsBusemann ω X) ∧ ∃ X, Measurable X ∧ ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)
  from  prop_3_5 (sealed)  +  ae_xVertex_isSome  +  exists_isBusemann  +  isBusemann_unique  +  measurable_busemannFn  +  isBusemann_busemannFn
```

| Lean statement (Appendix) | Graph node(s) | Content / proof route | Packet |
|---|---|---|---|
| `vred_prefix_mono`, `IsVert` monotone, `u_red`, `xVertex_isSome_iff`, `nonempty_hom_iff` (A) | `def:fui-mullin-map#increasing-union`, `#V-exhaustion`, `sec3#m1-witness`, `def:xVertex` | induction on steps; unfolding of the quiver | INF-A1 |
| `isCriticalAt_iff` (A) | `eq:3.1`, `def:3.1`, `lem:2.20`, `lem:2.20#boundary-count` | `lemma_2_3` (landed: `#red in lst = L(n) − min L`, `#blue in rst = R(n) − min R`) + WF colour shape of the stacks (`lst`: red then yellow, `rst`: blue then purple) | INF-A2 |
| `CutInv` and `cutInv_append` (D) | `lem:3.2#edge-structure`, `#boundary-decomposition` | induction on `zs` over the six step cases; see §2.2 | INF-A2 |
| `lemma_3_2_arrow` (A) | `lem:3.2#exit-through-u_n` | consequence of `CutInv` for every dart of stage `N`: red/yellow edges, black darts (`tailM`: `redV` of a new triangle, `headM = tailM ∘ alp`, and `alp` of old triangles is stable) | INF-A2 |
| `lemma_3_2` (A: path form in the frozen quiver) | `lem:3.2` | first vertex of the path outside `m_{0,n}`: its entering arrow lives at a stage `n'`; `n' < n` is impossible (ids of stage `n'` are ids of stage `n`), so `n' ≥ n` and `lemma_3_2_arrow` gives tail `= u_n` | INF-A5 |
| `reachable_cut` (A) | `sec3#branch-through-cut` | §2.3 | INF-A3 |
| `sdp_stage_eq` (A) | (part of `thm:1.5#define-X` / `#measurable-version`) | `stageFunctor` gives `≤`; for `≥` a shortest path of the infinite quiver between stage-`n` vertices never leaves `m_{0,n}` (it would visit `u_n` twice), and arrows of stage `n' < n` are arrows of stage `n` by `arr_prefix_mono` | INF-A4/A5 |
| `exists_isBusemann` (A) | `thm:1.5#define-X`, `#splitting`, `sec3#m1-witness` | `X(k) := d(x_k,u_T) − d(x_0,u_T)` at `T = T_{m₁(k)}`; for `(k,k',w)` take `T₂ = T_{m₁(k)∨m₁(k')}`, `J` with `w_j ∉ m_{0,T₂}` for `j ≥ J`; **DLQG1 `sdp_difference_eq_of_common_separator`** (hypotheses `∀ r : Path a c, b ∈ r.vertices` = `lemma_3_2`, reachabilities = `reachable_cut` + a suffix of the given path) with `b = u_{T_{m₁(k)}}`, `c = w_j` (`w_j` is outside `m_{0,T_{m₁(k)}} ⊆ m_{0,T₂}`), then subtract. No independence of the choice of `m₁` is needed (AUTO-8 note) | INF-A5 |
| `isBusemann_unique` (A) | `thm:1.5#uniqueness`, `#admissible-sequence` | `w_j = x_{-K-j}`, `K` from the cut `T_{m₂}` with `u_T = x_{-j(T)}`; reachability from `x_k`, `x_{k'}` = `reachable_cut` + the oriented yellow arc | INF-A3 + A5 |
| `ae_hit`, `ae_xVertex_isSome` (A) | `eq:2.27#almost-sure` (SOURCE_GAP), `eq:2.27`, `lem:3.4#strong-markov-excursions` | §2.5 | INF-A6 |
| `measurable_stopped` (B), `busemannFn` (B), `measurable_busemannFn`, `isBusemann_busemannFn` (A) | `thm:1.5#measurable-version`, `lem:3.4#stopping-time`, `def:3.3#T-k` | §2.6 | INF-A7 |

### 2.2 Lemma 3.2 on the frozen carriers (INF-A2)

Facts used (all landed): `WF` (`lchain`, `rchain`, colours, `act_eq`, `tri_close`), the lookup specs of `Procedure/Lookup`, the push/pop WF lemmas, `lemma_2_3`.
Setting: `xs` critical (`lst` all yellow, `rst` all purple), `zs` arbitrary, `t = ofWalk (xs ++ zs)`. The invariant `CutInv xs zs` (Appendix D):
`t.lst = Rs ++ s.lst` and `t.rst = Rs' ++ s.rst` with `Rs`, `Rs'` made of new darts (`≥ 2·|s.edges|`), the endpoints of `Rs` new-or-cut (`= u_s` or `≥ |s.vred|`);
all red/yellow edges born after `xs` have both endpoints new-or-cut; `redV` of every triangle born after `xs` is new-or-cut; `t.u` is new-or-cut; `alp (inr j)` for `j ≤ |xs|` is unchanged.
Inductive step by the six cases of `step`: `e1` (pushL red: new vertex joined to `u`); `n1` with top of `lst` yellow/empty (pushL yellow, same); `n1` with a red top (popL: top is in `Rs` by criticality, so `Rs ≠ []`);
`e2` (pushR blue); `n2` with top of `rst` blue (popR: top is in `Rs'`) or purple/empty (pushR purple). **Why the criticality hypotheses are exactly what is needed:** if `Rs = []` the top of `lst` is a yellow dart of `s`, so `n1` pushes (never pops an old edge); if `Rs' = []` the top of `rst` is purple, so `n2` pushes; hence an old blue half edge is never paired (`alp_old`).
Then `lemma_3_2_arrow` for a stage-`N` dart `x`: `inl d` red/yellow: old edge (both endpoints old: id `< |s.vred|` by `WF.edge_lt` on `s`) or new edge (both endpoints new-or-cut); `inr j`: `tailM = redV (tri j)`, `headM = tailM (alp x)`; old `j` has stable `alp` hence old partner, new `j` has a partner in `Rs'` triangles, hence new. Size ~1.2k lines (six cases ~150 each, statement bookkeeping, `isCriticalAt_iff`).

### 2.3 Directed reachability to the cut vertex (INF-A3), no topology

At a critical stage `T` (stack form): every red/yellow edge of `t_T` has a forward dart `2k` (tail → head, tail older); `lst` contains exactly the yellow edges (never popped), so
(a) a **red** edge has its reverse dart `2k+1` oriented (`orient` keeps a tree dart `x` iff `x ∈ ba ∨ α x ∉ ba`; `2k ∉ lst` since it is not yellow) — both darts of every red edge are oriented;
(b) a **yellow** edge has its forward dart in `ba = lst.reverse.map inl` (dictionary from PR2), hence oriented; the yellow edges form the path `x_0 → x_{−1} → … → x_{−j} = u_T` (WF `lchain`).
By strong induction on the id of a red vertex `w`: its creating edge `(p → w)` (colour red: arrow `w → p` by (a); yellow: `w` is on the arc and the arc reaches `u_T`) and `p < w` give a directed path to `u_T`. The same dictionary gives the arrows `x_{−j} → x_{−j−1}` of the yellow arc at stage `b` (`λ`-edge created at step `b`), hence:
`u_T = x_{−j(T)}` (the `j`-th yellow edge is created at `τ_j` and never popped, so `xVertex Z (−j) = some (uVert Z T)` when `L(T) = −j`; this is the finite content of Lemma 2.20), and **admissible sequences** `w_i = x_{−K−i}` are reachable from every `x_k` (via `u_T` for `T` a cut time with `x_k` a vertex of `m_{0,T}`). ~900 lines.
(Compare the paper: it says "the infinite branch in `T_{0,∞}` is a directed path"; the formalization never needs an infinite branch.)

### 2.4 The deterministic core (INF-A5)

`exists_isBusemann` and `isBusemann_unique` take only `(simultaneousRunningMinTimes Z).Infinite` and `∀ k, (xVertex Z k).isSome`. Therefore the *a.s.* part is exactly `prop_3_5` (sealed) and `ae_xVertex_isSome`. Statement shapes in Appendix A. The cut vertex of `m₁(k)`:
`m₁(k)` = first index `j` with `T_j < ∞` and `x_k` a vertex of `m_{0,T_j}`; it exists because `T_j → ∞` (`S` infinite) and ids are stable (`vred_prefix_mono`). Both `thm:1.5#splitting` identities (3.7), (3.8) become two applications of `sdp_difference_eq_of_common_separator` (it returns the difference form directly).

### 2.5 Almost-sure existence of all `x_k` (INF-A6; replaces the SOURCE_GAP node `eq:2.27#almost-sure`)

`ae_hit`: a.s. every level `−k` is hit by both coordinates. Route: `exc j` (Lemma 3.4, i.i.d., identically distributed) and `T_j < ∞` a.s. (`ae_srmTime_ne_top`, landed). The event `A_j = {exc j = [n1]}` has probability `P[Z 0 = n1] = 1/4` (`T_1 = 1` on `{Z 0 = n1}`), the `A_j` are independent, so by the second Borel–Cantelli lemma (`ProbabilityTheory.measure_limsup_eq_one`) infinitely many occur; on `A_j`, `L(T_{j+1}) = L(T_j) − 1`, always `L(T_{j+1}) ≤ L(T_j)`, so `L(T_j) → −∞`; the steps of `L` lie in `{0, ±1}`, so every level is hit. Same for `R` with `[n2]`. ~350 lines. (A recurrence theorem for the walk is not needed.)

### 2.6 Measurable version (INF-A7)

`busemannFn ω k` (Appendix B) is `d(x_k,u_T) − d(x_0,u_T)` at stage `T = T_{m₁(ω,k)}`, with the frozen finite distance `MullinVertex.dist` (so it is a function of the finite prefix `prefixList ω T`),
`0` if `x_k` does not exist; **all choices are by `Nat.find`, no random choice.** Measurability: `ω ↦ X ω k` is, on each cell `{m₁ = j, T_j = n}` (which depends only on the first `n` coordinates: the stopping times `srmTime j` of Lemma 3.4 and the finiteness of the hitting times), a function of `prefixList ω n`;
generic lemma `measurable_stopped` (Appendix B, for `Infrastructure/Walk/StoppedMeasurable.lean`) plus `measurable_pi_iff`. `isBusemann_busemannFn` is `exists_isBusemann`'s proof read for this particular `X` (so the two should share one lemma `isBusemann_of_stageDefinition`; the existence proof is organized that way from the start, with `X` an arbitrary function satisfying `∀ k, ∃ T cut, x_k ∈ m_{0,T} ∧ X k = busemannAt T`). ~900 lines with the stopping-time bookkeeping.

### 2.7 Tier B: geodesics and the topological lemmas (not on the path of `thm_1_5`)

Statements elaborated in Appendix C: `tpair`, `InWindow`, `lemma_2_21`, `VL`, `pathDarts`, `lemma_2_13`, `InfPath`, `InfPath.IsGeodesic`, `RotInf`, `cor_3_8_exists`, `cor_3_10`, `lemma_3_11` (Lean forms of Def 3.7 / Cors 3.8–3.10 / Lemma 3.11 are graph nodes only, AUTO-12; they are given here to fix the interface with Thm 1.7).
Observations:
* **Cor 3.10, Lemma 3.11 and the geodesic *existence* of Cor 3.8 need no planar topology** once Lemma 3.2 and `reachable_cut` are available: existence of infinite geodesics in `m_{0,∞}` follows from the Busemann structure
  (a geodesic from `x_k` to `u_{T_m}` is nested in one to `u_{T_{m'}}` by `lemma_3_2` and additivity of `sdp` at the cut vertex; take the union). Only the *leftmost* choice (Def 3.7's boundary arc, Cor 3.8 "unique leftmost", Cor 3.9) uses the literal boundary-arc definition and hence the rotation system `σ̂` (eventual `RotInf`).
* Lemma 2.13 needs Lemma 2.11 on `m_{0,b}` (`E_b ⊆ E_n`, i.e. `arr_prefix_mono`), the interface lemma (S) of carriers Q4 and the non-crossing lemmas of COMB `C2-C`; Lemma 3.11 needs 2.13 and the first exit time. These are the planar-topology consumers; carriers Q4's route ((J) combinatorial Jordan via Euler or via the dual tree) stands. The corrected COMB lemmas `ntpair_no_half`/`tpair_no_ba` are the likely ingredients for (S).
* The general leftmost geodesic `def:2.14#leftmost-general` (AUTO-15): the frozen `leftmostBoundaryArcWith dist xs` is the pair `(startM, endM)` instance. Design: a provider definition `leftmostArcBetween dist xs (cs ce : MDart)` taking the start and end corners (`startM`/`endM` for the frozen instance; for `x_k` the external corner at `x_k` of `m_{0,T}`), with a lemma identifying it with the frozen one at `(startM, endM)`; the greedy rule of carriers Q5 as a lemma.
  Risk: whether `x_k` (`k > 0`) lies on `∂m_{0,T}` in the combinatorial sense used by the definition (the paper's hypothesis "x, x' ∈ ∂M") must be an explicit lemma (`x_k = u_{η_k}`, vertex of the blue-triangle fan at the boundary); not tested here.

## 3. Packet plan

Sizes: S < 500, M < 3000 lines. Owned files under `DirectedUST/Infrastructure/Mullin/Infinite/` (source-independent), `DirectedUST/Infrastructure/Walk/StoppedMeasurable.lean`, `DirectedUST/Internal/Thm15/` (provider), `DirectedUST/Internal/Anchors/Thm_1_5.lean` (assembly; currently an empty quarantined provider). Imports allowed: sealed `prop_3_5`, `Internal/Section3/Lemma34`, `Procedure/*`, DLQG `DirectedPath/*`.

| Packet | Size | Files | Content | Depends on | Risk |
|---|---|---|---|---|---|
| **INF-A1** | S ~400 | `Infinite/Prefix.lean` | `vred_prefix_mono`, `IsVert`, `uVert`, `u_red`, `xVertex_isSome_iff`, `nonempty_hom_iff`, `stageEmb`/`stageFunctor`, `hitTime` stopping-time dependence | landed `WF` | low |
| **INF-A2** | M ~1200 | `Infinite/CutInv.lean`, `Infinite/CutVertex.lean` | `isCriticalAt_iff`, `CutInv`, `cutInv_append`, `lemma_3_2_arrow` | `WF`, `Stacks.lemma_2_3`, lookups (landed) | medium |
| **INF-A3** | M ~900 | `Infinite/CutPaths.lean` | `reachable_cut`, yellow-arc orientation, `u_T = x_{−j}`, admissible sequences | A1, A2, PR2 dictionary `baSeg = lst.reverse.map inl` | medium |
| **INF-A4** | M ~900 | `Infinite/Monotone.lean` | `orientation_prefix_mono`, `tailM/headM_prefix_stable`, `arr_prefix_mono`, `E_{c,d} ⊆ E_{0,d}` (AUTO-4 window, with `tpair`) | A1, **Prop 2.7 `P4` (contour append) and PR2 locality of `sig`/`alp`** | **medium-high (schedule)** |
| **INF-A5** | M ~1000 | `Internal/Thm15/Core.lean` | `lemma_3_2`, `sdp_stage_eq`, `exists_isBusemann`, `isBusemann_unique` (deterministic) | A1–A4, DLQG `Separator` | medium |
| **INF-A6** | S ~450 | `Internal/Thm15/Hit.lean` | `ae_hit`, `ae_xVertex_isSome` | sealed `prop_3_5`, `Lemma34` | low-medium |
| **INF-A7** | M ~900 | `Infrastructure/Walk/StoppedMeasurable.lean`, `Internal/Thm15/Measurable.lean` | `measurable_stopped`, `m1`, `busemannFn`, `measurable_busemannFn`, `isBusemann_busemannFn` | A1, A5, `StrongMarkov` | medium |
| **INF-A8** | S ~100 | `Internal/Anchors/Thm_1_5.lean` | assembly `thm_1_5_assembled` (already closes in the probe) + gate | A5–A7 | low |
| Tier A total | ~5.8k (range 4.5–7.5k) | | | | |
| **INF-B1** | M ~2500 | `Mullin/Orientation/Jordan.lean`, `.../NoCwCycle.lean` | (J), Lemma 2.11 | COMB `C2-C` (`Faces`, `DualTree`), P4 | **high** |
| **INF-B2** | M ~1000 | `Orientation/Characterize.lean` | Lemma 2.12 | B1 | medium |
| **INF-B3** | M ~1500 | `Orientation/TimePairs.lean` | `tpair` lemmas (injective on `E`, `a < b`, red `(b−1,b)`, black step `(0,−1)`), Lemma 2.21 (AUTO-4) | A4, PR2 | medium |
| **INF-B4** | M ~1800 | `Orientation/Increasing.lean` | interface lemma (S), Lemma 2.13 | B1, B3, A4 | **high** |
| **INF-B5** | M ~1500 | `Geodesic/LeftmostGeneral.lean` | `def:2.14#leftmost-general`, greedy lemma, agreement with the frozen instance | COMB `L2`-style API, A5 | medium-high |
| **INF-B6** | M ~1500 | `Internal/Thm15/InfGeodesic.lean` | `InfPath`, Def 3.7, Cors 3.8–3.10 | A5, B5 | medium |
| **INF-B7** | S ~500 | `Internal/Thm15/Lemma311.lean` | Lemma 3.11 | B4, B6 | medium |
| Tier B total | ~10.3k (range 8–14k) | | | | |

**Parallelism with two workers alongside the Prop 2.7 procedure packets (PR2–PR4, worker Y).** Worker W1: `A1 → A2 → A3` (needs only the landed `Procedure/{WF,Lookup,Stacks}` for A1–A2; A3 needs the PR2 dictionary `SurgeryDict.toData_baSeg` (present in the working tree)),
worker W2: `A6` (independent: only `Lemma34` and `prop_3_5`) `→ A7 skeleton (measurable_stopped)`; then `A4` as soon as PR4 (`contour m_{j+1} = contour m_j ++ [d]`) lands; then `A5`, `A7`, `A8`. A1–A3 and A6 can start now. Tier B starts after A5 (B1/B2/B3 are independent of `thm_1_5` and only wait on COMB `C2-C`, `P4`).

**Order of attack (riskiest first):** (1) A4 (the only coupling to the unfinished Prop 2.7 core); (2) A2 `CutInv` (spike the `e1` and `n1`-pop cases, one packet-day, then the rest); (3) A7 measurability bookkeeping; (4) B1/B4 (planar topology; only after `thm_1_5` is sealed).

**Risks.**
1. A4 schedule coupling (contour append in Prop 2.7 `P4`). Mitigation: A5's statements are written against `arr_prefix_mono` as the only hypothesis of this kind, so A5 can be built in parallel; `lemma_3_2`, `reachable_cut`, `exists_isBusemann` (with `X` defined by *infinite* `sdp`) do not need A4.
2. `CutInv` subtleties (the false `rst` endpoint clause; new darts bookkeeping; `alp_old`). Mitigation: Appendix E invariant check is executable; every sub-clause can be re-checked by `#eval` before proving.
3. Measurability of `m₁` and of `busemannFn` (selection by `Nat.find` over a stopping-time-dependent condition). Mitigation: `measurable_stopped` is generic and elaborates; the cell decomposition is the same as for `srmTime` in Lemma 3.4.
4. The AUTO-8 form of the statement: uniqueness is on the nose (`∃! X`), so the admissible-sequence construction must be fully proved (footnote 3 is not optional).
5. Tier B: planar topology (J), interface lemma (S), general leftmost geodesics, and the `x_k ∈ ∂m_{0,T}` hypothesis of Def 2.14.
6. Elaboration cost: the frozen imports are heavy but a probe importing five Frozen modules plus `Stacks` elaborates in ~1.5 s; no special measures.

**What later results need exported.**
* Thm 1.7 (`thm:1.7.*`, 204-node closure), §4, §6: from Tier A: `IsCriticalAt`/`T_m` cut vertices and `u_{T_m} = x_{−j}`, `lemma_3_2` (path form), `stageFunctor` and `sdp_stage_eq` (distances inside `m_{0,T}`), `busemannFn` with `isBusemann_busemannFn` (the discharge of the `hX`, `hB` hypotheses of Thms 1.6–1.8, as the graph requires), the stopped-prefix measurability lemma (for the independent-increment constructions of Thm 1.7); from Tier B: `tpair`, `InWindow` and Lemma 2.21 (§4 decomposition at `τ_k`, `η_k`), Lemma 2.13 and Lemma 3.11, Def 3.7 / Cors 3.8–3.10 (`InfPath`, `IsGeodesic`, leftmost `P_k`), `arr_prefix_mono`.
* Lemma 2.19 (61-node closure) uses only the finite objects (Lemmas 2.11, 2.12, 2.16, finite Def 2.14/2.15); of this design it needs B1/B2 only.
* The graph's open Q2 (`def:4.1#Pj-determined-by-map`) is not affected.

### Comparison with `carriers.md`
* **Q7 (infinite maps).** Confirmed: increasing union by stable ids, `Option ℕ` hitting times, window rule, `E_{0,∞} := ⋃ E_{0,n}` as the quiver. Changed: the orientation monotonicity is not an assumed design fact ("monotone, `EdirsMono`") but packet A4, which depends on Prop 2.7 `P4`; `IsRotInf` is only needed for Tier B.
* **Q4 (planar topology).** The row for Lemma 3.2 ("purely graph-theoretic, ~300 lines") is right in kind, but the size is ~1.2k and the invariant has a trap (the `rst` endpoints). Lemmas 2.11–2.13 are **not** needed for Thm 1.5 (Q4's table lists them as consumers of "3.11, 4.2", which is consistent).
* **Q5 (geodesics).** `IsDirectedGeodesic` as `sdp`-optimal path matches the elaborated `InfPath.IsGeodesic` (`sdp (P i) (P j) = j − i`). The frozen `leftmostGeodesic` is the literal boundary arc (AUTO-12), not the greedy path of Q5; `def:2.14#leftmost-general` needs the start/end corners as parameters (design above).
* **Brief vs graph.** See Verdict 2.

## 4. Open questions

1. (Orchestrator) Confirm the Tier A / Tier B split of this brief's chain: `thm_1_5` does not need Lemmas 2.11–2.13, 2.16, 2.21, Def 3.7, Cors 3.8–3.11. Tier B should get its own design brief (D4) when `thm_1_5`'s packets are scheduled; `x_k ∈ ∂m_{0,T}` for `k > 0` and the exact `V̄(m)` clause of Lemma 2.13 (`VL` in Appendix C is the left half only) are the first items.
2. (Orchestrator) Is it acceptable that `ae_hit` (`eq:2.27#almost-sure`, SOURCE_GAP in the graph) be proved through Lemma 3.4 and Borel–Cantelli rather than by a recurrence theorem? It is a different route to the same fact (no statement changes).
3. (Orchestrator) The measurable version uses the frozen `MullinVertex.dist` and `Nat.find`; no new frozen definition is needed. The provider for `thm_1_5` would be the first consumer of Tier A; no author item.
4. (Worker Y, PR2/PR4) Please keep `contour (ofWalk (xs ++ [x])).toData = contour (ofWalk xs).toData ++ [d]` and the dictionary `baSeg = lst.reverse.map inl` exported under stable names; A3/A4 consume exactly these.


## Appendix A. Elaborated statements: stability, critical times, Lemma 3.2, deterministic core, assembly (probe `S1.lean`, verbatim)

```lean
import DirectedUST.Frozen.Future.IsBusemann
import DirectedUST.Frozen.Anchors.Prop_3_5
import DirectedUST.Internal.Section3.Lemma34
import DirectedUST.Infrastructure.Mullin.Procedure.Stacks
import DirectedDistances.DirectedPath.Separator
import DirectedUST.Frozen.MullinMap.InstQuiverMullinVertex
import DirectedUST.Frozen.MullinMap.MullinVertex_u

open MeasureTheory ProbabilityTheory
open DirectedUST DirectedDistances

namespace DirectedUST.Inf

/-! ### Layer 0: the stage-`n` directed map as a relation on vertex ids -/

/-- `a → b` is an arrow of `(m_{0,|xs|}, E)`. -/
def Arr (xs : List Step) (a b : ℕ) : Prop :=
  ∃ x ∈ orientation xs, (MullinTriangulation.ofWalk xs).tailM x = a ∧
    (MullinTriangulation.ofWalk xs).headM x = b

/-- vertices of `m_{0,|xs|}` as ids. -/
def IsVert (xs : List Step) (v : ℕ) : Prop :=
  v = 0 ∨ (MullinTriangulation.ofWalk xs).vred[v]? = some true

-- (S1) stability under extending the prefix
theorem vred_prefix_mono (Z : ℕ → Step) {m n : ℕ} (h : m ≤ n) :
    (MullinTriangulation.ofWalk (prefixList Z m)).vred <+:
      (MullinTriangulation.ofWalk (prefixList Z n)).vred := sorry
theorem orientation_prefix_mono (Z : ℕ → Step) {m n : ℕ} (h : m ≤ n) {x : MDart}
    (hx : x ∈ orientation (prefixList Z m)) : x ∈ orientation (prefixList Z n) := sorry
theorem tailM_prefix_stable (Z : ℕ → Step) {m n : ℕ} (h : m ≤ n) {x : MDart}
    (hx : x ∈ orientation (prefixList Z m)) :
    (MullinTriangulation.ofWalk (prefixList Z n)).tailM x =
      (MullinTriangulation.ofWalk (prefixList Z m)).tailM x := sorry
theorem headM_prefix_stable (Z : ℕ → Step) {m n : ℕ} (h : m ≤ n) {x : MDart}
    (hx : x ∈ orientation (prefixList Z m)) :
    (MullinTriangulation.ofWalk (prefixList Z n)).headM x =
      (MullinTriangulation.ofWalk (prefixList Z m)).headM x := sorry

theorem arr_prefix_mono (Z : ℕ → Step) {m n : ℕ} (h : m ≤ n) {a b : ℕ}
    (hab : Arr (prefixList Z m) a b) : Arr (prefixList Z n) a b := sorry

/-- arrows of the infinite map = arrows at some finite stage -/
theorem nonempty_hom_iff (Z : ℕ → Step) (a b : FutureVertex Z) :
    Nonempty (a ⟶ b) ↔ ∃ n, Arr (prefixList Z n) a.val b.val := sorry

/-- the finite stage quiver embeds in the infinite one (functor on vertices `MullinVertex → FutureVertex`) -/
def stageEmb (Z : ℕ → Step) (n : ℕ) (v : MullinVertex (prefixList Z n)) : FutureVertex Z :=
  ⟨v.val, by
    rcases v.property with h | h
    · exact Or.inl h
    · exact Or.inr ⟨n, h⟩⟩

noncomputable def stageFunctor (Z : ℕ → Step) (n : ℕ) :
    MullinVertex (prefixList Z n) ⥤q FutureVertex Z where
  obj := stageEmb Z n
  map := fun {a b} f => ⟨f.1, n, f.2.1, f.2.2.1, f.2.2.2⟩

/-! ### Critical times, Lemma 2.20 / (3.1) -/

/-- λ_n critical (Def 3.1) in stack form: the left stack is all yellow, the right stack all purple. -/
def IsCriticalAt (xs : List Step) : Prop :=
  (∀ d ∈ (MullinTriangulation.ofWalk xs).lst, (MullinTriangulation.ofWalk xs).dcol d = .yellow) ∧
  (∀ d ∈ (MullinTriangulation.ofWalk xs).rst, (MullinTriangulation.ofWalk xs).dcol d = .purple)

theorem isCriticalAt_iff (Z : ℕ → Step) {n : ℕ} (hn : 1 ≤ n) :
    IsCriticalAt (prefixList Z n) ↔ IsSimultaneousRunningMin Z n := sorry

/-! ### Lemma 3.2 (arrow form); hypothesis in stack form so that `n = 0` is covered -/

/-- No arrow of `m_{0,∞}` (at any stage `N ≥ n`) joins `V(m_{0,n}) \ {u_n}` to the complement. -/
theorem lemma_3_2_arrow (Z : ℕ → Step) {n N : ℕ} (hn : IsCriticalAt (prefixList Z n))
    (hnN : n ≤ N) {a b : ℕ} (hab : Arr (prefixList Z N) a b) :
    (IsVert (prefixList Z n) a ∧ a ≠ (MullinTriangulation.ofWalk (prefixList Z n)).u →
        IsVert (prefixList Z n) b) ∧
    (IsVert (prefixList Z n) b ∧ b ≠ (MullinTriangulation.ofWalk (prefixList Z n)).u →
        IsVert (prefixList Z n) a) := sorry

/-- `u_n` as a vertex of `m_{0,∞}` (red at stage `n`). -/
noncomputable def uVert (Z : ℕ → Step) (n : ℕ) : FutureVertex Z :=
  if h : (MullinTriangulation.ofWalk (prefixList Z n)).vred[(MullinTriangulation.ofWalk (prefixList Z n)).u]? = some true
  then ⟨_, Or.inr ⟨n, h⟩⟩ else ⟨0, Or.inl rfl⟩

/-- Lemma 3.2 (path form, in the frozen quiver). -/
theorem lemma_3_2 (Z : ℕ → Step) {n : ℕ} (hn : IsCriticalAt (prefixList Z n))
    {a c : FutureVertex Z} (ha : IsVert (prefixList Z n) a.val) (hc : ¬ IsVert (prefixList Z n) c.val)
    (p : Quiver.Path a c) : uVert Z n ∈ p.vertices := sorry

/-! ### Directed paths to the cut vertex -/

theorem reachable_cut (Z : ℕ → Step) {n : ℕ} (hn : IsCriticalAt (prefixList Z n))
    (a : FutureVertex Z) (ha : IsVert (prefixList Z n) a.val) :
    sdp a (uVert Z n) ≠ ⊤ := sorry

/-- the stage-`n` and infinite distances to the cut vertex agree -/
theorem sdp_stage_eq (Z : ℕ → Step) {n : ℕ} (hn : IsCriticalAt (prefixList Z n))
    (a : MullinVertex (prefixList Z n)) (b : MullinVertex (prefixList Z n)) :
    sdp (stageEmb Z n a) (stageEmb Z n b) = sdp a b := sorry

/-! ### Deterministic Busemann core -/

/-- `X(k)` of (3.6) computed at stage `T` -/
noncomputable def busemannAt (Z : ℕ → Step) (T : ℕ) (a b : FutureVertex Z) : ℤ :=
  ((sdp a (uVert Z T)).toNat : ℤ) - ((sdp b (uVert Z T)).toNat : ℤ)

theorem exists_isBusemann (Z : ℕ → Step) (hS : (simultaneousRunningMinTimes Z).Infinite)
    (hx : ∀ k, (xVertex Z k).isSome) : ∃ X, IsBusemann Z X := sorry

theorem isBusemann_unique (Z : ℕ → Step) (hS : (simultaneousRunningMinTimes Z).Infinite)
    (hx : ∀ k, (xVertex Z k).isSome) {X X' : ℤ → ℤ} (h : IsBusemann Z X) (h' : IsBusemann Z X') :
    X = X' := sorry

/-! ### Almost-sure inputs -/
theorem ae_hit : ∀ᵐ Z ∂walkLaw, ∀ k : ℕ, (∃ n, (walkAt Z n).1 = -(k : ℤ)) ∧ (∃ n, (walkAt Z n).2 = -(k : ℤ)) := sorry
theorem ae_xVertex_isSome : ∀ᵐ Z ∂walkLaw, ∀ k, (xVertex Z k).isSome := sorry

/-! ### Measurable version -/
noncomputable def busemannFn : (ℕ → Step) → ℤ → ℤ := sorry
theorem measurable_busemannFn : Measurable busemannFn := sorry
theorem isBusemann_busemannFn (Z : ℕ → Step) (hS : (simultaneousRunningMinTimes Z).Infinite)
    (hx : ∀ k, (xVertex Z k).isSome) : IsBusemann Z (busemannFn Z) := sorry

theorem thm_1_5_assembled :
    (∀ᵐ ω ∂walkLaw, ∃! X : ℤ → ℤ, IsBusemann ω X) ∧
    ∃ X : (ℕ → Step) → ℤ → ℤ, Measurable X ∧ ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω) := by
  have h1 := DirectedUST.prop_3_5
  have h2 := ae_xVertex_isSome
  refine ⟨?_, busemannFn, measurable_busemannFn, ?_⟩
  · filter_upwards [h1, h2] with ω hS hx
    obtain ⟨X, hX⟩ := exists_isBusemann ω hS hx
    exact ⟨X, hX, fun Y hY => isBusemann_unique ω hS hx hY hX⟩
  · filter_upwards [h1, h2] with ω hS hx
    exact isBusemann_busemannFn ω hS hx

end DirectedUST.Inf
```

## Appendix B. Measurable version (probe `S2.lean`, verbatim)

```lean
import DirectedUST.Frozen.Future.IsBusemann
import DirectedUST.Frozen.MullinMap.MullinVertex_dist
import DirectedUST.Frozen.Future.XVertex
import DirectedUST.Frozen.Probability.WalkLaw
import DirectedUST.Internal.Section3.Lemma34
import DirectedUST.Infrastructure.Walk.StrongMarkov

open MeasureTheory ProbabilityTheory
open DirectedUST DirectedUST.Internal DirectedUST.Infrastructure.Walk

namespace DirectedUST.Inf

/-- generic: a function of the prefix read at a coordinate stopping time is measurable -/
theorem measurable_stopped {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    {τ : (ℕ → Step) → ℕ∞} (hτ : IsCoordStoppingTime τ) (f : List Step → β) (d : β) :
    Measurable fun ω => if τ ω = ⊤ then d else f (prefixList ω (τ ω).toNat) := sorry

open Classical in
/-- the choice `m₁(k)`: first index `j` with `T_j < ∞` such that `x_k` is a vertex of `m_{0,T_j}`
(x_0 always is). -/
noncomputable def m1 (ω : ℕ → Step) (k : ℤ) : ℕ :=
  if h : ∃ j : ℕ, srmTime j ω ≠ ⊤ ∧ ∃ a, xVertex ω k = some a ∧
      (a.val = 0 ∨ (MullinTriangulation.ofWalk (prefixList ω (srmTime j ω).toNat)).vred[a.val]? = some true)
  then Nat.find h else 0

open Classical in
/-- `X(k) = d(x_k, u_T) - d(x_0, u_T)` at stage `T = T_{m₁(k)}`, computed with the frozen finite
distance `MullinVertex.dist` -/
noncomputable def busemannFn (ω : ℕ → Step) (k : ℤ) : ℤ :=
  let T := (srmTime (m1 ω k) ω).toNat
  let xs := prefixList ω T
  match xVertex ω k with
  | none => 0
  | some a =>
    ((MullinVertex.dist xs a.val (MullinTriangulation.ofWalk xs).u).getD 0 : ℤ) -
      ((MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u).getD 0 : ℤ)

theorem measurable_busemannFn : Measurable (fun ω : ℕ → Step => busemannFn ω) := sorry

end DirectedUST.Inf
```

## Appendix C. Tier B statements: time pairs, Lemma 2.21, Lemma 2.13, infinite geodesics (probe `S3.lean`, verbatim)

```lean
import DirectedUST.Frozen.Future.IsBusemann
import DirectedUST.Frozen.MullinMap.InstQuiverMullinVertex
import DirectedUST.Frozen.MullinMap.MullinVertex_u
import DirectedUST.Frozen.Triangulation.MullinTriangulation_sig
import DirectedUST.Frozen.Triangulation.MullinTriangulation_alp
import DirectedUST.Frozen.Triangulation.MullinTriangulation_triOf
import DirectedUST.Frozen.Triangulation.DartRev
import DirectedUST.Frozen.Walk.SimultaneousRunningMinTimes
import DirectedUST.Frozen.Triangulation.MullinTriangulation_lowerLeft
import DirectedUST.Frozen.Triangulation.MullinTriangulation_dhead
import DirectedUST.Frozen.Triangulation.MullinTriangulation_dcol
import DirectedUST.Frozen.Triangulation.MullinTriangulation_redV
import DirectedUST.Frozen.Triangulation.MullinTriangulation_tri
import DirectedUST.Frozen.Triangulation.MullinTriangulation_dtail

open DirectedDistances
open DirectedUST

namespace DirectedUST.Inf

/-! ### Time pairs (end of §2.7); provider-level definition, validated against the Python oracle -/

/-- time pair of an oriented dart of `m_{|xs|}` (red/yellow: `(b-1,b)`, `b` = birth of the triangle
containing the reverse dart; black: `(a,b)` births of the two blue/purple triangles). -/
def tpair (xs : List Step) (x : MDart) : ℕ × ℕ :=
  let t := MullinTriangulation.ofWalk xs
  match x with
  | .inl d => let b := ((t.triOf (dartRev d)).map TTri.birth).getD 0; (b - 1, b)
  | .inr j => match t.alp x with
     | .inr j' => (min j j', max j j')
     | .inl _ => (0, 0)

/-- window rule (AUTO-4) for the infinite map: red/yellow `c ≤ a`, black `c < a`, and `b ≤ d` -/
def InWindow (c d : ℕ) (x : MDart) (p : ℕ × ℕ) : Prop :=
  (match x with | .inl _ => c ≤ p.1 | .inr _ => c < p.1) ∧ p.2 ≤ d

/-- Lemma 2.21 in dart/time-pair form: arrows of `E_{0,a}` (b ≤ a) and of `E_{a,∞}` (window `a ≤ ·`)
are disjoint as time-pair sets; stated on the full prefix, `d` arbitrary -/
theorem lemma_2_21 (Z : ℕ → Step) (a d : ℕ) (x : MDart) (hx : x ∈ orientation (prefixList Z d))
    (hw : InWindow a d x (tpair (prefixList Z d) x)) (hb : (tpair (prefixList Z d) x).2 ≤ a) : False := sorry

/-! ### Boundary vertex sets V(m), V̄(m) for Lemma 2.13 -/

/-- `V(m)`: vertices on the yellow arc, or the red vertex of a purple triangle incident to ∂^R t
(here: the endpoints of darts of the left stack, plus `0`) -/
def VL (xs : List Step) : Set ℕ :=
  {v | v = 0 ∨ ∃ d ∈ (MullinTriangulation.ofWalk xs).lst,
      (MullinTriangulation.ofWalk xs).dhead d = v ∨ (MullinTriangulation.ofWalk xs).dtail d = v}
-- (the design leaves V̄ and the exact purple-triangle clause to the Lemma 2.13 packet; see INF-design §4)

/-- darts along a path in the stage quiver -/
def pathDarts {xs : List Step} : {a b : MullinVertex xs} → Quiver.Path a b → List MDart
  | _, _, .nil => []
  | _, _, .cons p e => pathDarts p ++ [e.1]

/-- Lemma 2.13: time pairs along a directed simple path are ordered. -/
theorem lemma_2_13 (xs : List Step) {a b : MullinVertex xs} (p : Quiver.Path a b)
    (hsimple : p.vertices.Nodup) (ha : a.val ∈ VL xs) (hb : b.val ∈ VL xs) :
    ((pathDarts p).map (tpair xs)).IsChain (fun u v => u.2 ≤ v.1) ∧
    ∀ x ∈ pathDarts p, (tpair xs x).1 < (tpair xs x).2 ∧ (tpair xs x).2 ≤ xs.length := sorry

/-! ### Infinite directed geodesics (Def 3.7) in the frozen quiver -/

/-- an infinite directed path from `x` in `(m_{0,∞}, E_{0,∞})` -/
structure InfPath (Z : ℕ → Step) (x : FutureVertex Z) where
  vtx : ℕ → FutureVertex Z
  arr : ∀ i, vtx i ⟶ vtx (i + 1)
  start : vtx 0 = x

/-- Def 3.7: every finite segment is a directed geodesic -/
def InfPath.IsGeodesic {Z : ℕ → Step} {x : FutureVertex Z} (P : InfPath Z x) : Prop :=
  ∀ i j, i ≤ j → sdp (P.vtx i) (P.vtx j) = ((j - i : ℕ) : ℕ∞)

/-- eventual rotation `σ̂` of `m_{0,∞}` (stable for large stages at every dart of an oriented edge) -/
def RotInf (Z : ℕ → Step) (e e' : MDart) : Prop :=
  ∃ N, ∀ n ≥ N, (MullinTriangulation.ofWalk (prefixList Z n)).sig e = e'

/-- Cor 3.8 (existence part) -/
theorem cor_3_8_exists (Z : ℕ → Step) (hS : (simultaneousRunningMinTimes Z).Infinite)
    (k : ℤ) (x : FutureVertex Z) (hx : xVertex Z k = some x) :
    ∃ P : InfPath Z x, P.IsGeodesic := sorry

/-- Cor 3.10, length-difference form, given the Busemann function X -/
theorem cor_3_10 (Z : ℕ → Step) (X : ℤ → ℤ) (hX : IsBusemann Z X) (k k' : ℤ) (a b : FutureVertex Z)
    (ha : xVertex Z k = some a) (hb : xVertex Z k' = some b) (P : InfPath Z a) (P' : InfPath Z b)
    (hP : P.IsGeodesic) (hP' : P'.IsGeodesic) :
    ∃ i i', P.vtx i = P'.vtx i' ∧ (∀ s, P.vtx (i + s) = P'.vtx (i' + s)) ∧
      X k' - X k = (i' : ℤ) - (i : ℤ) := sorry

/-- Lemma 3.11 (first dart outside `E_{0,n}`), in time-pair form: along `P_k` the time pairs are
strictly chained, the part after index `T` lies in the window `E_{n,∞}` -/
theorem lemma_3_11 (Z : ℕ → Step) (n : ℕ) {x : FutureVertex Z} (P : InfPath Z x) (hP : P.IsGeodesic)
    (hx : x.val = 0 ∨ (MullinTriangulation.ofWalk (prefixList Z n)).vred[x.val]? = some true) :
    ∃ T : ℕ, ∀ i ≥ T, ∃ y : MDart, ∃ m, y ∈ orientation (prefixList Z m) ∧
       InWindow n m y (tpair (prefixList Z m) y) := sorry

end DirectedUST.Inf
```

## Appendix D. The invariant `CutInv` for Lemma 3.2 (probe `S4.lean`, verbatim)

```lean
import DirectedUST.Frozen.Future.IsBusemann
import DirectedUST.Infrastructure.Mullin.Procedure.WF
import DirectedUST.Infrastructure.Mullin.Procedure.Stacks
import DirectedUST.Frozen.Triangulation.MullinTriangulation_redV
import DirectedUST.Frozen.Triangulation.MullinTriangulation_dcol
import DirectedUST.Frozen.Triangulation.MullinTriangulation_dhead

open DirectedUST
namespace DirectedUST.Inf

/-- "new" vertex ids and the cut vertex: the only vertices through which stage `s` and the later
stages communicate -/
def IsNewOrCut (s : MullinTriangulation) (v : ℕ) : Prop := v = s.u ∨ s.vred.length ≤ v

/-- Strong invariant of the procedure after a critical stage `xs`, for the later stage `xs ++ zs`
(the induction is on `zs`).  (1) the left stack is `Rs ++ lst_s` with the new darts `Rs` having both
endpoints new-or-cut, similarly `rst`; (2) all red/yellow edges created after `xs` have both
endpoints new-or-cut; (3) the red vertex of every triangle born after `xs` is new-or-cut; (4) the
active edge's tail `u` is new-or-cut. -/
structure CutInv (xs zs : List Step) : Prop where
  lst_suffix : ∃ Rs, (MullinTriangulation.ofWalk (xs ++ zs)).lst = Rs ++ (MullinTriangulation.ofWalk xs).lst ∧
    (∀ d ∈ Rs, 2 * (MullinTriangulation.ofWalk xs).edges.length ≤ d) ∧
    ∀ d ∈ Rs, IsNewOrCut (MullinTriangulation.ofWalk xs) ((MullinTriangulation.ofWalk (xs ++ zs)).dtail d) ∧
      IsNewOrCut (MullinTriangulation.ofWalk xs) ((MullinTriangulation.ofWalk (xs ++ zs)).dhead d)
  /-- (the endpoints of new `rst` darts are blue vertices, old or new: NO endpoint clause; checked false) -/
  rst_suffix : ∃ Rs, (MullinTriangulation.ofWalk (xs ++ zs)).rst = Rs ++ (MullinTriangulation.ofWalk xs).rst ∧
    ∀ d ∈ Rs, 2 * (MullinTriangulation.ofWalk xs).edges.length ≤ d
  edges_new : ∀ e ∈ (MullinTriangulation.ofWalk (xs ++ zs)).edges.drop (MullinTriangulation.ofWalk xs).edges.length,
    (e.col = .red ∨ e.col = .yellow) →
      IsNewOrCut (MullinTriangulation.ofWalk xs) e.tail ∧ IsNewOrCut (MullinTriangulation.ofWalk xs) e.head
  tris_new : ∀ t ∈ (MullinTriangulation.ofWalk (xs ++ zs)).tris.drop (MullinTriangulation.ofWalk xs).tris.length,
    IsNewOrCut (MullinTriangulation.ofWalk xs) ((MullinTriangulation.ofWalk (xs ++ zs)).redV t)
  active_new : IsNewOrCut (MullinTriangulation.ofWalk xs) (MullinTriangulation.ofWalk (xs ++ zs)).u
  /-- the old half edges: no unpaired blue/purple triangle of `xs` is paired later (blue part of `rst` empty) -/
  alp_old : ∀ j, j ≤ xs.length → ∀ j', (MullinTriangulation.ofWalk (xs ++ zs)).alp (.inr j) = .inr j' →
    (MullinTriangulation.ofWalk xs).alp (.inr j) = .inr j'

theorem cutInv_append (xs zs : List Step)
    (hc : ∀ d ∈ (MullinTriangulation.ofWalk xs).lst, (MullinTriangulation.ofWalk xs).dcol d = .yellow)
    (hc' : ∀ d ∈ (MullinTriangulation.ofWalk xs).rst, (MullinTriangulation.ofWalk xs).dcol d = .purple) :
    CutInv xs zs := sorry

end DirectedUST.Inf
```

## Appendix E. Evaluation harness (frozen definitions run with `#eval`; the probe files `E3`, `E4`, `E7`, `E6`)

`E3` (core; `report` prints stability, (3.1) in stack form, Lemma 3.2, and Busemann values at all later cut times; the oracle comparison script reads its output):

```lean
import DirectedUST.Frozen.Future.IsBusemann
open DirectedUST Step

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64
def genWalk (seed N : Nat) : List Step := Id.run do
  let mut s := seed
  let mut out : List Step := []
  for _ in [0:N] do
    s := lcg s
    let r := (s / 2^33) % 4
    out := out ++ [match r with | 0 => e1 | 1 => e2 | 2 => n1 | _ => n2]
  return out
def wstr (w : List Step) : String :=
  String.ofList (w.map fun | e1 => 'E' | e2 => 'N' | n1 => 'W' | n2 => 'S')


structure Cache where
  w : List Step
  tris : Array MullinTriangulation
  oris : Array (List (MDart × Nat × Nat))

def mkCache (w : List Step) : Cache := Id.run do
  let mut ts : Array MullinTriangulation := #[MullinTriangulation.init]
  let mut t := MullinTriangulation.init
  for (x, j) in w.zipIdx do
    t := t.step (j+1) x
    ts := ts.push t
  let os := ts.map fun t => (t.toData.orient).map fun x => (x, t.tailM x, t.headM x)
  return { w, tris := ts, oris := os }

def pos (w : List Step) (n : Nat) : Int × Int :=
  (w.take n).foldl (fun (p : Int × Int) s => match s with
    | e1 => (p.1+1,p.2) | e2 => (p.1,p.2+1) | n1 => (p.1-1,p.2) | n2 => (p.1,p.2-1)) (0,0)
def isCut (w : List Step) (n : Nat) : Bool :=
  1 ≤ n && (List.range (n+1)).all fun j => (pos w n).1 ≤ (pos w j).1 && (pos w n).2 ≤ (pos w j).2
def cutTimes (w : List Step) : List Nat := (List.range (w.length+1)).filter (isCut w)

def stableCheck (c : Cache) : Bool :=
  (List.range c.w.length).all fun n =>
    let t0 := c.tris[n]!; let t1 := c.tris[n+1]!
    t0.vred.isPrefixOf t1.vred &&
    c.oris[n]!.all fun (x, a, b) =>
      c.oris[n+1]!.contains (x, a, b) && t0.vred[a]? == some true && t0.vred[b]? == some true

def stackCrit (c : Cache) (n : Nat) : Bool :=
  let t := c.tris[n]!
  t.lst.all (fun d => t.dcol d == .yellow) && t.rst.all (fun d => t.dcol d == .purple)

def firstHitL (w : List Step) (k : Nat) : Option Nat :=
  (List.range (w.length+1)).find? fun n => (pos w n).1 == -(k:Int)
def firstHitR (w : List Step) (k : Nat) : Option Nat :=
  (List.range (w.length+1)).find? fun n => (pos w n).2 == -(k:Int)
def xv (c : Cache) (k : Int) : Option Nat :=
  let go (o : Option Nat) := o.bind fun n => let t := c.tris[n]!
    if t.vred[t.u]? == some true then some t.u else none
  if k = 0 then some 0 else if k > 0 then go (firstHitR c.w k.toNat) else go (firstHitL c.w (-k).toNat)

def distTo (edges : List (Nat × Nat)) (V target : Nat) : List (Option Nat) := Id.run do
  let mut d : Array (Option Nat) := Array.replicate V none
  d := d.set! target (some 0)
  for _ in [0:V] do
    for (a,b) in edges do
      match d[b]!, d[a]! with
      | some x, none => d := d.set! a (some (x+1))
      | some x, some y => if x+1 < y then d := d.set! a (some (x+1))
      | _, _ => pure ()
  return d.toList

def lem32 (c : Cache) (n : Nat) : Bool := Id.run do
  let N := c.w.length
  let tN := c.tris[N]!; let tn := c.tris[n]!
  let es := c.oris[N]!.map fun (_, a, b) => (a, b)
  let un := tn.u
  let inside := fun v => v == 0 || tn.vred[v]? == some true
  let V := tN.vred.length
  let mut seen : Array Bool := Array.replicate V false
  for v in List.range V do
    if inside v && v != un && tN.vred[v]? == some true then seen := seen.set! v true
  let mut ok := true
  for _ in [0:V] do
    for (a,b) in es do
      for (p,q) in [(a,b),(b,a)] do
        if seen[p]! && q != un then
          if !(inside q) then ok := false
          seen := seen.set! q true
  return ok

def busemann (c : Cache) (K : Nat) (T : Nat) : Option (List (Int × Int)) :=
  let N := c.w.length
  let es := c.oris[N]!.map fun (_, a, b) => (a, b)
  let d := distTo es c.tris[N]!.vred.length c.tris[T]!.u
  match xv c 0 with
  | none => none
  | some x0 =>
  let ks : List Int := (List.range (2*K+1)).map fun i => (i:Int) - K
  (ks.mapM fun k => do
    let xk ← xv c k
    let dk ← d[xk]!
    let d0 ← d[x0]!
    pure (k, (dk:Int) - d0))

```

`E4` additions (time pairs of the orientation and AUTO-4 window check):

```lean
def stepOf (c : Cache) (v : Nat) : Nat :=
  if v == 0 then 0 else ((List.range (c.w.length+1)).find? fun n => c.tris[n]!.vred.length > v).getD 9999

def tpair (t : MullinTriangulation) (x : MDart) : Nat × Nat :=
  match x with
  | .inl d => let b := ((t.triOf (dartRev d)).map TTri.birth).getD 9999; (b - 1, b)
  | .inr j => match t.alp x with
     | .inr j' => (min j j', max j j')
     | .inl _ => (9999, 9999)

def enc (a b t h : Nat) : Nat := ((a*1000+b)*1000+t)*1000+h

def tpairs (c : Cache) (n : Nat) : List Nat :=
  let t := c.tris[n]!
  ((c.oris[n]!).map fun (x, a, b) => let p := tpair t x; enc p.1 p.2 (stepOf c a) (stepOf c b)).mergeSort (· ≤ ·)

-- window rule (AUTO-4): red/yellow darts (b-1,b) : c <= a, b <= d ; black darts (a,b): c < a, b <= d
def isBlack (x : MDart) : Bool := match x with | .inr _ => true | _ => false
def windowF (c : Cache) (cc d : Nat) : List Nat :=
  let t := c.tris[d]!
  ((c.oris[d]!).filterMap fun (x, a, b) =>
    let p := tpair t x
    if (if isBlack x then cc < p.1 else cc ≤ p.1) && p.2 ≤ d then some (enc p.1 p.2 0 0) else none).mergeSort (· ≤ ·)
def windowS (w : List Step) (cc d : Nat) : List Nat :=
  let w' := (w.drop cc).take (d - cc)
  let c' := mkCache w'
  let t := c'.tris[w'.length]!
  ((c'.oris[w'.length]!).map fun (x, _, _) =>
    let p := tpair t x; enc (p.1+cc) (p.2+cc) 0 0).mergeSort (· ≤ ·)

```

`E7` (invariant check of Appendix D at every cut time `n` and stage `m ≥ n`; `newOrCut s v := v == s.u || s.vred.length ≤ v`):

```lean
def newOrCut (s : MullinTriangulation) (v : Nat) : Bool := v == s.u || s.vred.length ≤ v

def invCheck (c : Cache) (n m : Nat) : Bool :=
  let s := c.tris[n]!; let t := c.tris[m]!
  let lstOK := (t.lst.length ≥ s.lst.length) && (t.lst.drop (t.lst.length - s.lst.length) == s.lst) &&
    ((t.lst.take (t.lst.length - s.lst.length)).all fun d => newOrCut s (t.dtail d) && newOrCut s (t.dhead d))
  let rstOK := (t.rst.length ≥ s.rst.length) && (t.rst.drop (t.rst.length - s.rst.length) == s.rst)
  let edgesOK := (t.edges.drop s.edges.length).all fun e =>
    !(e.col == .red || e.col == .yellow) || (newOrCut s e.tail && newOrCut s e.head)
  let trisOK := (t.tris.drop s.tris.length).all fun tr => newOrCut s (t.redV tr)
  let actOK := newOrCut s t.u
  let alpOK := (List.range (n+1)).all fun j => t.alp (.inr j) == s.alp (.inr j)
  lstOK && rstOK && edgesOK && trisOK && actOK && alpOK

```

`E6` (exhaustive): `allWalks n` = all `4^n` step lists; `chk w := stableCheck c && (∀ n, n = 0 || isCut w n == stackCrit c n) && (cutTimes w).all (lem32 c)`; run for `n = 1..7`.

## Appendix F. Commands and results

All from `~/directed-distance-ust` with `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`. `df -h ~` before building: 13 G free (nothing was built; probes only import already-built modules).

| Command | Result |
|---|---|
| `lake env lean .lake/probes/D3/S1.lean` | 0 errors; 18 `declaration uses sorry` warnings (the sorried ingredients; `thm_1_5_assembled` is proved) |
| `lake env lean .lake/probes/D3/S2.lean` | 0 errors; 2 sorry warnings (`measurable_stopped`, `measurable_busemannFn`) |
| `lake env lean .lake/probes/D3/S3.lean` | 0 errors; 5 sorry warnings |
| `lake env lean .lake/probes/D3/S4.lean` | 0 errors; 1 sorry warning |
| `lake env lean .lake/probes/D3/E6.lean` (exhaustive, lengths 1–7) | `total=21844 bad=0` |
| `lake env lean .lake/probes/D3/E3.lean` (seeds 100–139, length 60, `K = 3`) | 40/40 `stable=true crit31=true lem32=true consistent=true`; 13 with Busemann data; oracle: `python3 -I` with `tools/ref/busemann.Prefix`: `cut_times` equal 40/40, `(T, B)` equal 13/13 |
| `lake env lean .lake/probes/D3/E4.lean` (seeds 300–339, length 20) | time-pair multiset equal to `Prefix.darts` 40/40; `WIN … bad=0` 40/40 (all `c ≤ d ≤ 20`) |
| `lake env lean .lake/probes/D3/E5.lean` (seeds 500–511, length 50) | `yellowOK=true admiss=true` 12/12 |
| `lake env lean .lake/probes/D3/E7.lean` (seeds 700–739, length 40) | `bad=0` for the corrected invariant; the variant with an endpoint clause on new `rst` darts fails (seed 700) |
