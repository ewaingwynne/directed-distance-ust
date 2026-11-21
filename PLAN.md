# Launch plan: Lean formalization of *Directed distances in spanning-tree-decorated planar maps*

Status: **ACCEPTED 2026-11-20**. The author chose the recommended option on Q1–Q3 (§11); recorded
as rulings R0–R3 in `ERRATA.md`. Everything else below is an orchestrator default.
Repository: private `https://github.com/ewaingwynne/directed-distance-ust`, local
`~/directed-distance-ust`, default branch `master`.

## 1. Goal and pinned source

Formalize every numbered definition and result of Borga–Gwynne–Wang, *Directed distances in
spanning-tree-decorated planar maps: exact exponent, scaling limit and universality*
(arXiv:2609.22514v1, 18 Sep 2026, 89 pp.), together with the displayed claims they rest on. The
release must compile with **no `sorry`, no `admit`, no custom axioms**: `#print axioms` may show only
`propext`, `Classical.choice`, `Quot.sound`. The only hypotheses allowed are the definitions of the
objects, the paper's stated premises, and explicit author rulings.

| File (`source/`, all hashes in `source/SHA256SUMS`) | Role |
|---|---|
| `arxiv-2609.22514v1.pdf` (`4e3e8185…6dfc`) | compiled paper; result numbers follow it |
| `paper.txt` (`pdftotext -layout`, 4945 lines, `128fd448…cc8`) | line locators `paper.txt:Lx-Ly` |
| `arxiv-2609.22514v1/*.tex` (arXiv e-print) | authoritative for formulas (the transcript garbles them) |
| `secondary/ghs20-arxiv-1711.00723/` | Gwynne–Holden–Sun [GHS20] source, for the proofs of Lemma 7.3 (= [GHS20, Lemma 2.2]) and the degree bound [GHS20, Lemma 3.4] used in Prop 7.1 |

## 2. Inventory (`paper.txt` lines)

| § | Items |
|---|---|
| 1.1 | **Def 1.1** ST, ST map, dual ST map L169 · **Def 1.2** contour orientation (1.1) L211 · **Def 1.3** directed path, SDP L239 |
| 1.2 | UIST map as Benjamini–Schramm limit [She16, Che17] L335-363 (cited) · **Def 1.4** FUIST map + orientation L378 · vertices x_k, y_k, e_k L414-419 · heuristic (1.3)-(1.4) · **Thm 1.5** Busemann function L436 · **Thm 1.6** k^{-2/3}X(⌊kt⌋) → two-sided 3/2-stable Lévy L454 · **Thm 1.7** (1)-(4) L464-491 · **Thm 1.8** mean zero, (1.8), (1.9) L495 · "Proof of Thm 1.6 given 1.7, 1.8" via [Whi02] L526 |
| 1.3 | **Def 1.9** meandric system L556 · **Thm 1.10** (1.10) L571 · **Def 1.11** √2-mated-CRT map (1.11) L598 · induced maps G_{i,j} L621 · **Thm 1.12** (1.12) L637 |
| 1.4 | Connection with LQG, **Conj 1.13** L663-716 (exposition) |
| 2.1 | **Def 2.1** Mullin procedure L792 · **Thm 2.2** Mullin bijection (cited [Mul67, Ber07, She16]) L860 · properties (1)-(3) of Mullin triangulations, boundary arcs L895-940 · **Lemma 2.3** (2.9) L943 |
| 2.2 | maps with boundary and half edges L962 · **Def 2.4** L985 · **Def 2.5** intrinsic Mullin map + size L1014 · contour exploration L1053 · **Def 2.6** inverse walk L1083 · **Prop 2.7** f1, f2, f3 bijections L1112 · **Lemma 2.8** (2.12) L1134 |
| 2.3 | **Def 2.9** orientation (2.13) L1157 · **Lemma 2.10** L1204 |
| 2.4 | **Lemma 2.11** no clockwise directed simple cycle L1223 · **Lemma 2.12** uniqueness of the orientation L1249 · V(m), V̄(m) L1278 · time pairs L1305 · **Lemma 2.13** (2.14) L1350 |
| 2.5 | **Def 2.14** directed geodesic, leftmost L1450 · **Def 2.15** left/right geodesic maps L1470 · **Lemma 2.16** L1537 |
| 2.6 | **Def 2.17** Boltzmann Mullin map (2.18) L1579 · **Lemma 2.18** (2.20)-(2.22) L1603 · **Lemma 2.19** conditional independence L1643 (bijection Φ, (2.25)) |
| 2.7 | FUI Mullin triangulation t_{0,∞}, (2.27), properties (1)-(3) L1817-1858 · **Lemma 2.20** L1862 · FUI Mullin map m_{0,∞}, identification with the FUIST map L1879-1905 · t_{a,b}, m_{a,b}, time pairs on m_{0,∞} L1906-1950 · **Lemma 2.21** L1953 |
| 3 | **Def 3.1** critical edge, boundary cut vertex L1992 · **Lemma 3.2** L2005 · (3.1) · **Def 3.3** simultaneous running minimum times L2031 · **Lemma 3.4** L2041 · **Prop 3.5** L2053 (uses [DW15]) · Remark 3.6 · proof of Thm 1.5 (3.6)-(3.8) L2086-2134 · **Def 3.7** infinite (leftmost) directed geodesic L2142 · **Cor 3.8** L2157 · **Cor 3.9** L2185 · **Cor 3.10** L2204 · **Lemma 3.11** L2227 |
| 4 | proof of Thm 1.7(3) (4.1)-(4.2) L2314 · proof of Thm 1.7(4) L2367 · stopping times τ_k, η_k (4.3) L2385 · **Def 4.1** L2410 · **Lemma 4.2** L2504 · E^cross L2570 · **Lemma 4.3** (4.4)-(4.5) L2578 · stationarity proof L2620-2665 · **Prop 4.4** L2668 · proof of Thm 1.7(1) L2672-2725 · k_m (4.6) · **Lemma 4.5** L2744 (A_{ℓ,r}, (4.7)-(4.16)) · **Lemma 4.6** L2905 · F_m (4.18) · **Lemma 4.7** Hewitt–Savage L2921 · proof of Prop 4.4 |
| 5 | f, g, F, G (5.1)-(5.2) L3094-3104 · **Lemma 5.1** (5.3)-(5.10) L3155 · **Lemma 5.2** (5.11) L3259 · functional equation and expansion (5.13)-(5.30) L3275-3395 · **Lemma 5.3** L3401 · **Lemma 5.4** L3445 · **Lemma 5.5** L3464 · proof of Thm 1.8 via [BG25, Prop 6.1] L3540-3587 |
| 6 | **Thm 6.1** (6.1) L3626 (proof (6.2)-(6.17), uses [GM21a, Lemma 5.4]) · **Thm 6.2** (6.18) L3809 (uses (6.19) [Mul67, (4.7)], Stirling (6.20)) · Remark 6.3 · **Thm 6.4** (1), (2) L3898 |
| 7 | FUI discrete mated map t*_{0,∞} L4200-4240 · **Prop 7.1** (7.1) L4242 (uses [GHS20, Lemma 3.4]) · (7.4)-(7.6) L4390-4425 · infinite / induced open meandric systems (7.7) L4440-4500 · **Prop 7.2** (7.8) L4506 (KMT [KMT76, Zai98], events (7.9)-(7.13)) · **Lemma 7.3** = [GHS20, Lemma 2.2] L4579 · proofs of Thms 1.10 and 1.12 (7.22)-(7.33) L4693-4825 |

**Out of scope by default:** §1.4 and Conjecture 1.13 (exposition), Remarks 3.6 and 6.3, figures,
and the heuristic (1.3)-(1.4). The Benjamini–Schramm limit statement in §1.2 and the abstract-map
half of Theorem 2.2 / Prop 2.7 are the subject of **Q1**.

Counts: 22 numbered definitions (1.1–1.4, 1.9, 1.11, 2.1, 2.4–2.6, 2.9, 2.14, 2.15, 2.17, 3.1, 3.3,
3.7, 4.1, plus the time-pair and FUI-map definitions), 45 numbered results.

## 3. Base libraries and toolchain

- **DLQG1** (`jacopoborga/DLQG1-bipolar-triangulations-Lean` @ `5c4602b`, Apache-2.0; the
  formalization of [BG25], 2767 files / 873k lines, Lean module system). Used as a **Lake git
  dependency**, never copied or edited. Lake builds only the import closure of what we import.
  The API survey is `review/M0-dlqg1-api.md`; §3a below records what it found.
- **Pins:** `leanprover/lean4:v4.36.0-rc2`, Mathlib `9d581dff` (= DLQG1's pins, and the pins of
  `~/meander-sublinear-crossings` and `~/complex-sle`). The Mathlib build is hard-linked from there,
  at no disk cost.
- **Lean module project** (every file starts with `module`), because DLQG1 and this Mathlib are
  modular. The checker runs without `--allow-non-module`.
- **Mathlib already has:** Stirling, Catalan numbers and Dyck words, Hoeffding/sub-Gaussian bounds,
  the strong law, characteristic functions, Gaussian measures, `IsBrownianReal` (predicate only, no
  existence theorem), Kolmogorov-condition processes, filtrations, stopping times.
- **The author's own `~/meander-sublinear-crossings`** (same pins) has non-crossing matchings,
  combinatorial maps and a planar toolkit. Its code may be imported or adapted for arc diagrams
  (Def 1.9) and their Dyck-path encoding; decided in M1.

### 3a. What DLQG1 provides (`review/M0-dlqg1-api.md`, Sonnet survey, read-only)

Almost all of DLQG1's random-walk and map code is hard-wired to the 3-step KMSW walk
(`ℕ → Fin 3`) and bipolar triangulations, so it gives *patterns* there, not declarations. The generic,
directly importable part is small. The recommended import set is 111 modules and 26k lines, a small
build:

| Need | DLQG1 | Fit |
|---|---|---|
| SDP with ∞ on any quiver, shortest paths, Busemann cancellation along a common separator | `DirectedDistances.sdp`, `IsShortest`, `sdp_difference_eq_of_common_separator` (`DirectedPath/*`) | direct |
| Tauberian [BG25, Prop 6.1 Case 2] for ℕ-valued X | `PaperProofs.AppendixA.tauberian_above_one` | direct. The paper applies it to the ℕ-valued variables X(−1)+1 and X(1)·1{X(1) ≥ 0} (L3580), which fits the ℕ-valued statement exactly |
| Heavy-tailed tightness in the J1 window, fdd convergence to skew-stable vectors given a characteristic-function expansion, tight + fdd ⇒ convergence, local J1 on [0,∞), two-sided gluing | `scaledPartialSumWindow_isTight_gt_one`, `tendsto_skewStable_processVector_law`, `tendsto_of_tight_of_fdd`, `tendsto_of_tendsto_finiteCutoffWindows`, `wholeLineGlueZero` | direct pieces. The assembly copies BG25's pattern (`Recursive/BusemannWindowLimitSDP.lean`). As in BG25, the expansion comes from §5 (Lemmas 5.4–5.5), not from the tail |
| Independence on ℤ from cuts, two-sided independence, Hewitt–Savage for i.i.d. sequences, Hoeffding (finite alphabet), power-tail bounds | `iIndepFun_of_indepFun_int_cuts`, `iIndepFun_int_of_two_sides`, `iid_sequence_hs_zero_one`, `finiteAlphabetHoeffding`, `exists_powerTailBound` | direct |
| Strong Markov for i.i.d.-step walks; Busemann/leftmost-geodesic definitions | KMSW-specific | pattern only |
| Brownian motion | Mathlib `IsBrownianReal` is a predicate; DLQG1 takes Brownian laws as hypotheses | **existence not available** |
| Mullin bijection, spanning trees, dual maps; KMT; Skorokhod embedding; Denisov–Wachtel; local CLT; Gaussian/reflection estimates; E\|X\| < ∞ ⇒ φ′(0) = iEX | — | **not available** |

The limit object in DLQG1's Thm 1.6 is a law characterized by its partition characteristic function,
not a constructed Lévy process. Our Thm 1.6 anchor follows the paper ("converges in law to a process
X with …") and needs the limit law to exist, so the 3/2-stable law and the "only upward jumps"
property are built in-project. DLQG1's no-negative-jump lemma sits in a 1226-module closure and is
re-proved, not imported.

## 4. Process (skills `lean-orchestrator`, `build-proof-dependency-graph`, `lean-statement-audit`)

Order: **author-frozen anchors → anchored source graph → Lean proofs → seal + audit**.

1. **Source audit + statement surface (M1).** Fresh Sonnet auditors read the paper slice by slice,
   refute-first, and check every explicit count and constant numerically where possible (walk
   counts, (2.9)/(2.12), (2.22), (5.11), (6.19), the Dyck-path probability bound). A carrier design
   spike fixes the Lean representation of the Mullin procedure before any anchor is written. Exact
   Lean declarations are elaborated in untracked probes; a fresh reviewer compares each one with the
   source.
2. **Freeze (M2).** One public declaration per file in `Frozen/`, one manifest entry each (source
   lines, export, ABI hash, state), theorem bodies `by sorry` in state `DRAFT_SORRY`. These are the
   only `sorry`s ever allowed; they are quarantined, and the release gate requires zero of them.
3. **Dependency graph (M3).** `DEPGRAPH.md` + `DEPGRAPH_COVERAGE.md` cover every environment,
   labeled display and substantive unnamed step. Cited inputs are explicit leaves. Extraction runs in
   slices, each with a fresh slice reviewer, then a global reviewer and a global verifier. The full
   linter gate must pass.
4. **Proofs (M4–M10).** Provider modules below the anchors, assigned from the dependency-ready
   frontier. Each worker brief is bounded: owned files, allowed inputs, stop condition, and the hard
   rules verbatim.
5. **Seal + audit.** A seal changes only the proof body (`by exact …`). Then the checker, an
   exact-export compile, `#print axioms` and an independent refute-first Sonnet audit. An anchor is
   `PROVED` only when all of them pass.
6. **Tooling** copied from `~/meander-sublinear-crossings/tools` (the module-project versions):
   `check.sh`, `check_frozen_anchors.py`, `check_lean_modules.py`, `leanprobe.py`,
   `freeze_from_probe.py`, `manifest_add.py`, `graph_merge.py`, `apply_review.py`,
   `mark_reviewed.py`, `make_inventory.py`, `packet_edit.py`, `check_results.py`,
   `proof_depgraph.py`, plus `seal.py` from `~/skew-brownian-semiclassical`. The gate checks joint
   importability (duplicate declaration names broke builds in three earlier projects).

## 5. Cited inputs

With no `sorry` and no externals, every cited input is either proved in-project, taken from
Mathlib/DLQG1, or re-routed.

| # | Input | Used for | Plan |
|---|---|---|---|
| I1 | UIST map = Benjamini–Schramm limit of UST maps [She16, Che17]; FUIST map = half-edge deletion of the walk-encoded FUI Mullin map (asserted in §2.7, L1879-1905) | Def 1.4, Thms 1.5–1.8 | **Q1** |
| I2 | Mullin bijection, Thm 2.2 [Mul67, Ber07, She16]; Prop 2.7 surjectivity onto intrinsic Mullin maps (Def 2.5) | UST law in Thm 6.2; Lemma 2.18; Lemma 2.19 | **Q1** |
| I3 | Denisov–Wachtel [DW15] cone estimate P[min L = min R = 0 up to n] ≥ c/n | Prop 3.5 | Re-route, no ruling needed: conditionally on which coordinate moves, L and R are independent simple walks, so the ballot bound for each and binomial concentration give c/n |
| I4 | [Che17, Prop 6] vertex-degree tail | remark only | not needed; the paper's own geometric-domination proof of Thm 1.7(3) is used |
| I5 | Heavy-tailed FCLT [Whi02, Thms 4.5.1-4.5.3] | Thm 1.6 | assembled in-project from DLQG1's tightness, fdd and local-J1 pieces (§3a), as BG25 did |
| I6 | Tauberian [BG25, Prop 6.1, Case 2] | Thm 1.8 | DLQG1, direct |
| I7 | [Dur19, Thm 3.3.18]: E\|X\| < ∞ ⇒ φ′(0) = i E X | Lemma 5.4 | in-project (dominated differentiation) |
| I8 | Hewitt–Savage 0-1 law | Lemma 4.7 | DLQG1 `iid_sequence_hs_zero_one` |
| I9 | [GM21a, Lemma 5.4] concentration for i.i.d. sums bounded above | Thm 6.1 (6.12) | in-project |
| I10 | number of ST maps with n edges (6.19) [Mul67, (4.7)] | Thm 6.2 | in-project as the number of quadrant excursions of length 2n (only the polynomial lower bound is consumed) |
| I11 | **KMT strong coupling** [KMT76], [Zai98, Thm 1.3] (multi-dimensional) | Prop 7.2 → Thms 1.10, 1.12 | **Q2**. Only the 1-D theorem for the simple ±1 walk is needed: (L+R, L−R) are independent simple walks, so √2·Z is a 45° rotation of two independent simple walks, and Z̃ is a pair of independent simple walks |
| I12 | [GHS20, Lemma 2.2] (= Lemma 7.3) and [GHS20, Lemma 3.4] (max degree ≤ C log n) | Prop 7.1, Prop 7.2 | in-project, following the pinned GHS20 source (Brownian strong Markov, scaling, reflection, Gaussian tails; walk excursion counts) |
| I13 | Two-sided planar Brownian motion, its strong Markov property, reflection principle | Def 1.11, Thm 1.12, Prop 7.2, Lemma 7.3 | in-project (neither Mathlib nor DLQG1 has existence). Lévy–Ciesielski gives continuous paths directly; strong Markov by dyadic approximation of stopping times |
| I14 | Arc diagrams ↔ Dyck paths ("standard fact", L4430), Dyck path count, Stirling | Thm 1.10 | in-project / Mathlib / meander code |

## 6. Carriers and proposed frozen surface (fixed in M1, approved in one packet)

**Carrier design (M1 spike, audited before any anchor):**
- Walks: `Fin (n+1) → ℤ × ℤ` and `ℕ → ℤ × ℤ` with steps in {±e₁, ±e₂}; the simple random walk law
  as the product of uniform steps.
- **Mullin procedure (Def 2.1) as a literal construction.** A Mullin triangulation is an explicit
  finite combinatorial triangulation built step by step from the walk: vertices with colors, edges
  with colors and creation times, triangles Δ_j, the boundary as the six colored arcs, and the
  active edge λ_j. The map structure is a rotation system (darts with vertex rotation and edge
  involution) so that faces, corners, the external face and planarity (Euler characteristic 2,
  proved by induction on the procedure) are genuine.
- **Mullin map (Def 2.4), contour exploration, orientation (Def 2.9)** defined literally on that
  structure: the contour exploration is the combinatorial tour of the tree T from corner C¹ to C²,
  and the orientation is read off it. The time-pair description (L1305-1349), the walk-minimum
  descriptions (Lemmas 2.3, 2.8, 2.20, (7.4)-(7.6)) and f3∘f2∘f1 = id (Prop 2.7) are then lemmas,
  never definitions.
- **Infinite maps (§2.7):** the increasing union over n of the finite structures for one walk
  `ℕ → ℤ × ℤ`, with the yellow→red and purple→blue recoloring; m_{a,b}, m_{a,∞} for shifted walks.
- **Directed paths, SDP, geodesics (Defs 1.3, 2.14, 3.7):** SDP valued in `ℕ∞` (∞ when no path).
  "Leftmost" is defined through the planar structure (the paper's boundary-arc definition, expressed
  with the rotation system); an equivalent greedy-leftmost characterization is a lemma.
- **Meandric systems (Def 1.9):** pairs of non-crossing perfect matchings of `Fin (2n)`, uniform law;
  **mated-CRT map (Def 1.11):** the graph on ℤ defined by (1.11) from a two-sided planar Brownian
  motion; induced finite maps G_{i,j}.

**Theorem anchors** (about 25; splits without a shared witness are AUTO):

| Anchor | Shape |
|---|---|
| Thm 1.5 | a.s. ∃! X : ℤ → ℤ, X 0 = 0, with (1.5) for every admissible sequence (w_j) |
| Thm 1.6 | k^{-2/3} X(⌊k·⌋) → X∞ in law in the local Skorokhod J1 topology on functions ℝ → ℝ, with X∞|[0,∞) and X∞(−·)|[0,∞) i.i.d. strictly 3/2-stable, mean zero, upward jumps only |
| Thm 1.7 (1)–(4) | independent increments; stationarity on each side; (1.6); (1.7) |
| Thm 1.8 (a)–(c) | both increments have mean 0; (1.8); (1.9) with one shared constant c₂ (joint anchor) |
| Thm 1.10, Thm 1.12 | (1.10), (1.12) as `1 − P[…] = O(n^{-p})` for every p > 0 |
| Thm 6.1, Thm 6.2 | (6.1), (6.18) with constants quantified before n and C |
| Thm 6.4 (1), (2) | one joint anchor (shared A(δ), N(δ), same probability-1−δ event) |
| Prop 2.7, Lemmas 2.3/2.8, 2.10, 2.18, 2.19 | the combinatorial and Boltzmann statements |
| Prop 3.5, Prop 4.4, Prop 7.1, Prop 7.2, Lemma 7.3 | literal |

The remaining lemmas (2.11–2.13, 2.16, 2.20, 2.21, 3.2, 3.4, 3.8–3.11, 4.2–4.7, 5.1–5.5) become
graph nodes. Their exact Lean forms are designed when they are proved, audited against the source
and mapped in `RESULTS.md`, as in the earlier projects.

## 7. Phases

Three fronts can run in parallel once the surface is frozen: **A** combinatorial core, **B** random
walk + limit theory, **C** Brownian motion + KMT.

| Phase | Content | Main risk |
|---|---|---|
| **M0** | Lake project + DLQG1 dependency; hard-linked Mathlib; DLQG1 import closure measured and built; tools; API surveys (`review/M0-dlqg1-api.md`, Mathlib) | disk (Q3) |
| **M1** | Source audit (4 Sonnet slices: §§1–2.3, 2.4–2.7, 3–5, 6–7 + GHS20 lemmas), numerics; carrier design spike (`review/plans/carriers.md`) + independent design audit; anchor probes; fresh surface review | carrier choice |
| **M2** | Freeze; statement packet `review/approvals/M1-M2.md` (**the single planned approval stop**) | — |
| **M3** | Dependency graph: 7 slices, slice reviews, global review + verifier, linter gate | — |
| **M4** (A) | Mullin procedure and triangulations (properties (1)-(3), Lemma 2.3), Mullin maps (Defs 2.4–2.6, Prop 2.7, Lemma 2.8), orientation (Def 2.9, Lemma 2.10), topological lemmas 2.11–2.13 proved combinatorially (stack/time-pair induction on the procedure instead of the Jordan curve theorem), geodesic maps (Defs 2.14–2.15, Lemma 2.16), infinite maps (Lemmas 2.20, 2.21) | **high**: planar cut-and-glue |
| **M5** (A) | Boltzmann Mullin maps (Def 2.17, Lemma 2.18), **Lemma 2.19** (bijection Φ, (2.25)) | **highest** |
| **M6** (B) | SRW on ℤ²: strong Markov at stopping times, reversal, Prop 3.5, Lemma 3.4, τ_k, η_k; §3 (Lemma 3.2, Thm 1.5, Cors 3.8–3.10, Lemma 3.11); Thm 1.7(3), (4) | — |
| **M7** (A+B) | §4: Def 4.1, Lemmas 4.2–4.7, Prop 4.4, Hewitt–Savage; Thm 1.7(1), (2) | conditional laws |
| **M8** (B) | §5: Lemmas 5.1–5.5, functional equation, Tauberian, Thm 1.8; Thm 1.6 via the heavy-tailed FCLT | analytic expansion |
| **M9** (B) | §6: Thms 6.1, 6.2, 6.4 | — |
| **M10** (C) | Planar Brownian motion; KMT for the simple walk (Q2); Gaussian/reflection estimates; Lemma 7.3; degree bound [GHS20, Lemma 3.4] | KMT size |
| **M11** | §7: discrete mated maps, Prop 7.1, meandric systems + Dyck encoding, Prop 7.2, Thms 1.10, 1.12 | — |
| **M12** | Closure: seals and audits, `RESULTS.md` (paper → Lean, with gaps), dead-code removal, fresh-clone build, README, final report. Optional M12b per Q1 | — |

Rough size: order 2·10⁵ Lean lines, comparable to the larger earlier campaigns. Milestones roll
over automatically.

## 8. Agents and budget

- At most **two subagents at once** (Fable counts). Writers, extractors and auditors are Sonnet.
- **Fable** only for an especially hard packet, normally after a Sonnet attempt failed; never two at
  once; resumed with `SendMessage` rather than relaunched. Likely candidates: Lemma 2.19 (M5), the
  dyadic KMT construction (M10), the §5 expansion (M8).
- Hard packets are split into Sonnet-sized briefs: a conditional `X_of_h (h : …)` helper plus a
  separate prover for `h`, closed by a 3-line provider.
- Every audit uses a fresh agent. Subagents never spawn subagents.

## 9. Risks

1. **Planar topology without the Jordan curve theorem** (Lemmas 2.11–2.13, 2.16, 2.19, 3.2, 3.11,
   4.2, 4.3). Mitigation: carry the Mullin procedure's boundary stacks in the carrier and prove
   these by induction over the procedure; design spike in M1 before freezing anything.
2. **Lemma 2.19** cut-and-glue bijection. It needs that the left and right geodesic maps are again
   Mullin maps (Lemma 2.16) and that sizes add (2.25). Mitigation: design spike; DLQG1's proof of
   the analogous [BG25, Lemma 3.15] is mined for structure.
3. **KMT** (if proved in-project): a dyadic construction with Tusnády-type quantile coupling,
   10–25k lines. Mitigation: only the 1-D simple-walk case; front C starts in parallel with M4.
4. **Errata.** An unrefereed arXiv paper. The M1 audit checks every stated count and constant.
5. **Disk.** 4.0 GB free today (Q3).

## 10. Approvals, pushes, ledgers

- **Approvals (same policy as the last five projects).** The orchestrator AUTO-approves obvious
  decisions and logs them as `AUTO-n` in `ERRATA.md`: literal transcriptions or convention choices
  with two fresh ACCEPT reviews, local errata with one unambiguous fix, conjunct splits without a
  shared witness, mechanical companions, re-routes that keep the statement (like I3). Everything else
  goes into **one packet per phase**, asked as one clickable question set. The only planned stop is
  the statement surface (M1+M2). AUTO never covers anything weaker than the literal source.
- **Pushes:** to the private repo after every milestone commit, without asking. The repo is never
  made public without asking.
- **Ledgers:** `STATUS.md` (anchors, packets, campaign fields `DRAFT_ANCHORS`,
  `UNREGISTERED_SORRIES`, `DRAFT_IMPORT_VIOLATIONS`, `SEALED_THIS_TURN`), `ERRATA.md` (rulings `R*`,
  `AUTO-*`), `RESULTS.md` (paper → Lean), `review/` (audits, packets, plans).

## 11. Questions for the author (the only stop before M0)

Answers are recorded as rulings R1–R3 in `ERRATA.md`.

- **Q1. Map definitions (I1, I2).** Default: walk-built. The FUIST map is the FUI Mullin map of a
  one-sided simple random walk with half edges deleted (§2.7). The directed UST map with n edges is
  the Mullin construction of a uniform quadrant excursion of length 2n (Thm 2.2). Mullin
  triangulations and maps are built literally as planar combinatorial maps. Prop 2.7 is proved as:
  the construction is injective, and its contour exploration recovers the walk. The local-limit
  identification [She16, Che17] and the surjectivity onto abstract ST maps are cited, not
  formalized. Alternatives: add an optional last phase with abstract ST maps up to isomorphism and
  the full Mullin bijection; or use abstract maps and the local limit throughout (much larger: it
  needs local limits of walks conditioned to stay in a cone).
- **Q2. KMT (I11).** Default: prove the 1-D KMT theorem for the simple ±1 walk in-project, plus
  planar Brownian motion. Estimate: 15–30k lines, run in parallel with the combinatorial front.
  Alternatives: state Prop 7.2 and Thms 1.10/1.12 with the coupling as an explicit hypothesis; or
  leave §7 out.
- **Q3. Disk.** 4.0 GB free on a shared disk is not enough. Default: delete the rebuildable
  `.lake/build` folders of the five finished projects (about 12.7 GB). Their sources, git history
  and the shared Mathlib builds stay untouched.
