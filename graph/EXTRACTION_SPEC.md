# Dependency-graph extraction specification (frozen before extraction)

Writer (single merger and adjudicator): `orchestrator/opus-5.5/session-764ac799`.
Workflow: `~/.claude/skills/build-proof-dependency-graph/SKILL.md` and `references/agent-packets.md`.
Node schema: `~/.claude/skills/build-proof-dependency-graph/assets/DEPGRAPH.template.md`.

STATUS: FROZEN 2026-11-21 (after the M2 freeze, commit 473c0c8; manifest `frozen-anchor-manifest.json`).

## 1. Roots (frozen theorem anchors)

`prop:2.7`, `lem:2.10`, `lem:2.18`, `lem:2.18.restricted`, `lem:2.19`, `prop:3.5`, `thm:1.5`, `thm:1.6`, `thm:1.7.1`,
`thm:1.7.2`, `thm:1.7.3`, `thm:1.7.4`, `thm:1.8`, `thm:1.10`, `thm:1.12`, `thm:6.1`, `thm:6.2`, `thm:6.4`, `prop:7.1`,
`prop:7.2`, `lem:7.3`.

Every graph root is one of these. Every other node must feed at least one root. A source result that feeds no root is
`EXCLUDED` in coverage with the reason "feeds no current root" (there should be very few: Theorem 1.6 needs §§3–5, Thms
1.10/1.12 need §§6–7).

## 2. Corpus

Primary: `source/paper.txt` (sha256 `128fd448ff138491d507dcfc73f2fdb574deb18e1c75f8abecfcd2192f606cc8`), lines L88-L4822
(the references start at L4823). It is the `pdftotext -layout` transcript of the pinned PDF; read formulas in the TeX
`source/arxiv-2609.22514v1/*.tex` (or the PDF). Locators: `source/paper.txt#<stable-anchor>@Lx-Ly`.

Secondary (slice G only, for the proof of Lemma 7.3 = [GHS20, Lemma 2.2]): `source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex`
(locators `source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#<anchor>@Lx-Ly`), lines of `lem-sg-map-event`,
`lem-bm-bad-cell` and their proofs (~L860-935).

External results: `external:<KEY>#<result>` with the paper's citation keys (e.g. `external:KMT76`, `external:Zai98#thm1.3`,
`external:DW15#thm1`, `external:Whi02#thm4.5.1-4.5.3`, `external:BG25#prop6.1`, `external:Dur19#thm3.3.18`,
`external:GM21a#lem5.4`, `external:Mul67#eq4.7`, `external:GHS20#lem3.4`, `external:She16`, `external:Che17`); unnamed standard
results `external:standard#<name>`. Result numbers follow the compiled PDF.

## 3. Conventions and rulings to track (`ERRATA.md`)

- R1 walk-built maps: the FUIST map is the FUI Mullin map of a one-sided simple random walk with half edges deleted; the
  UST map with n edges is the Mullin construction of a uniform quadrant excursion of length 2n. The local-limit
  identification [She16, Che17] and surjectivity onto abstract ST maps are not formalized: model the paper's uses of them
  as `external` leaves or EXCLUDE them with the reason "R1".
- AUTO-1 (Prop 2.7 in full for intrinsic Mullin maps), AUTO-2/3/4 (local errata: root dart, simple arc, window rule),
  AUTO-5 (Prop 3.5 via the ballot bound instead of [DW15] — model as a second `route` node beside the source's [DW15]
  route), AUTO-6 (Thm 1.7(1) mutual independence: the induction from cut independence is a step node), AUTO-8 (Busemann
  function for every measurable version), AUTO-9 (degree bound in t_{0,n} instead of [GHS20, Lemma 3.4] — a second route),
  AUTO-10 (Lemma 7.3 cells inside [0,n]), AUTO-11 (KMT via Chatterjee — Lean status only; topologically KMT is the external
  leaf the paper cites), AUTO-12 (Prop 4.4 and Defs 3.7, 4.1 are ordinary nodes; leftmost geodesic literal), AUTO-13
  (left-limit reversal in Thm 1.6), E1 (Lemma 2.18 false for ℓ ≥ 1: the root `lem:2.18` is the corrected statement; the
  printed claim is not a node).
- Source-audit findings `review/source-audit/S1–S5.md` (P items): where the source asserts a bridge without proof,
  model it as a `step`/`application` node with `NOTE: SOURCE_GAP: <S-ID> …` (e.g. S3-P1, S4-P1, S5's Thm 6.4(1) case
  split, the §7.3 uniform union bound). Typos are read as corrected; mention them in NOTE.
- The design documents `review/plans/{carriers,statements,KMT-design}.md` are NOT sources and must not be read for
  topology (they are Lean planning); the only Lean files you may read are the frozen anchor files you own (statement only).

## 4. Standing assumptions

`STANDING_ASSUMPTIONS: -`. Section-wide settings ("all maps are coupled through the same one-sided walk Z", the fixed
walk of §§3–7, the fixed constants of §7) are local hypothesis packages: record them in each consuming node's
`SOURCE_HYPOTHESES`, and record at each application which node supplies them.

## 5. External-input policy

Cited results and named standard theorems that a proof explicitly invokes are `KIND: external` leaves
(`LEAN_STATUS: EXTERNAL`). R2 requires every one of them to be proved in-project or taken from Mathlib/DLQG1; that is Lean
status, not topology. Canonical IDs (add new ones only with prefix `ext:` and report them):

| ID | Statement source | Content |
|---|---|---|
| `ext:mullin-bijection` | `external:Mul67` / `external:Ber07` / `external:She16` | Thm 2.2: the Mullin construction is a bijection onto ST maps |
| `ext:local-limit` | `external:She16` / `external:Che17` | BS local limit of UST maps = UIST map (R1: not formalized) |
| `ext:dw15-cone` | `external:DW15#thm1` | random walk in the quadrant cone: P[min L = min R = 0 up to n] ≥ c/n |
| `ext:whitt-fclt` | `external:Whi02#thm4.5.1-4.5.3` | heavy-tailed functional CLT for i.i.d. increments |
| `ext:bg25-tauberian` | `external:BG25#prop6.1` | Tauberian Prop 6.1 (Case 2) |
| `ext:durrett-chf` | `external:Dur19#thm3.3.18` | E\|X\| < ∞ ⇒ characteristic function differentiable at 0 with φ′(0) = iEX |
| `ext:gm21a-concentration` | `external:GM21a#lem5.4` | concentration for i.i.d. sums bounded above |
| `ext:mullin-count` | `external:Mul67#eq4.7` | number of ST maps with n edges (6.19) |
| `ext:kmt` | `external:KMT76` / `external:Zai98#thm1.3` | strong coupling of random walks with Brownian motion |
| `ext:ghs20-degree` | `external:GHS20#lem3.4` | max vertex degree ≤ C log n with probability 1 − O(n^{-p}) |
| `ext:hewitt-savage` | `external:standard#hewitt-savage` | Hewitt–Savage 0-1 law |
| `ext:strong-markov-walk` | `external:standard#strong-markov` | strong Markov property of the simple random walk |
| `ext:slln` | `external:standard#strong-law` | strong law of large numbers |
| `ext:hoeffding` | `external:standard#hoeffding` | Hoeffding's inequality |
| `ext:stirling` | `external:standard#stirling` | Stirling's formula (6.20) |
| `ext:dyck-arc-bijection` | `external:standard#arc-diagrams-dyck-paths` | arc diagrams of size n ↔ Dyck paths of length 2n ("standard fact", L4430) |
| `ext:brownian-strong-markov` | `external:standard#brownian-strong-markov` | strong Markov property and scaling of Brownian motion (GHS20 `lem-bm-bad-cell`) |
| `ext:gaussian-tail` | `external:standard#gaussian-tail` | Gaussian tail / reflection-principle bound (GHS20, condition (7.11)) |

Routine algebra, Markov/Chebyshev, union bounds and elementary calculus below the step threshold are not nodes.

## 6. Step threshold

Create a `step` / `application` node when omitting it would hide a plausible independent Lean lemma or an independently
failing obligation: a nontrivial estimate; a construction (one step of the Mullin procedure, cutting/gluing along a
geodesic, the bijection Φ, the infinite union, shifted maps m_{a,b}); an injectivity / inverse claim; a case split (the
four cases of Z(1) in Lemma 5.1, Cases A/B of Thm 6.4(1)); a parameter or witness choice (constants, k_m, the times
T_k, τ_k, η_k); an application of a theorem whose premises must be discharged; a limit interchange or passage to the limit;
a measurability / σ-algebra claim (F_m, tail triviality); a carrier change (finite ↔ infinite map, walk ↔ map, Mullin map ↔
discrete mated map ↔ meandric system ↔ mated-CRT map); a probabilistic decomposition (strong Markov at a stopping time,
conditional laws given the future); or a reused intermediate claim (time-pair inequalities, cut-vertex coalescence). An
asserted but unproved bridge is a `step` with `NOTE: SOURCE_GAP: …`. Alternatives in the source (or adopted re-routes
AUTO-5, AUTO-9) are separate `KIND: route` nodes.

## 7. Exclusions (orchestrator decides; extractors may propose more with reasons)

- §1.4 and Conjecture 1.13 (L663-716); Remarks 3.6 (L2076-2085) and 6.3 (L3882-3891); the abstract; the §1.1 overview
  paragraphs that only announce results (L245-330, the bullet list of results and the proof strategy, except where a
  definition is given); headings; figures and captions (their content is in the text — if a proof genuinely relies on a
  figure, say so and map it).
- Citations used only for attribution or context (e.g. the LQG literature in §1.1).
- The printed Lemma 2.18 for ℓ ≥ 1 (E1): map its inventory item to the root `lem:2.18` / `lem:2.18.restricted` with a NOTE.
- Results feeding no root.

## 8. Frozen anchors (copy these fields exactly; never infer or edit)

See `graph/anchor-table.md` (generated from `frozen-anchor-manifest.json`; 54 graph anchors: the 21 theorem roots of §1
and 33 source-facing definitions, each with an owning slice). Copy the identity fields of every anchor node you own
exactly from that table. Definition anchors are `KIND: definition` nodes with IDs `def:<Lean name>`; the theorem anchors
use the root IDs of §1. Other source definitions (e.g. Def 3.1, 3.7, 4.1, the time pairs) are ordinary `definition`
nodes with `-` in every `FROZEN_*` field.

## 9. Slices (node ownership is exclusive; read-only context may overlap)

| Slice | Lines | Owns |
|---|---|---|
| A | L88-L1215 | §1: Defs 1.1–1.4, x_k/y_k/e_k, the statements of Thms 1.5–1.8, 1.10, 1.12 (roots; their proofs are owned by the slices containing them), Defs 1.9, 1.11, the proof of Thm 1.6 from 1.7 and 1.8 via [Whi02] (L526); §§2.1–2.3: Def 2.1, Thm 2.2, Properties (1)-(3), Lemma 2.3, Defs 2.4–2.6, root `prop:2.7`, Lemma 2.8, Def 2.9, root `lem:2.10`, and the definition anchors of slice A. |
| B | L1216-L1961 | §§2.4–2.7: Lemmas 2.11–2.13, V(m), V̄(m), time pairs, Defs 2.14, 2.15, Lemma 2.16, Def 2.17, roots `lem:2.18`, `lem:2.18.restricted`, `lem:2.19`, the FUI objects of §2.7, Lemmas 2.20, 2.21. |
| C | L1962-L2273 | §3: Def 3.1, Lemma 3.2, (3.1), Def 3.3, Lemma 3.4, root `prop:3.5` (two routes: [DW15] and AUTO-5), the proof of Thm 1.5 (`thm:1.5#proof`), Def 3.7, Cors 3.8–3.10, Lemma 3.11. |
| D | L2274-L3093 | §4: proofs of Thm 1.7(3), (4) (`thm:1.7.3#proof`, `thm:1.7.4#proof`), (4.3), Def 4.1, Lemmas 4.2, 4.3, the stationarity proof (`thm:1.7.2#proof`), Prop 4.4, the proof of Thm 1.7(1) (`thm:1.7.1#proof`, with the AUTO-6 induction step), (4.6), Lemmas 4.5–4.7. |
| E | L3094-L3587 | §5: (5.1)-(5.2), Lemmas 5.1–5.5, the functional equation and expansion (5.13)-(5.30), the proof of Thm 1.8 (`thm:1.8#proof`) via [BG25, Prop 6.1]. |
| F | L3588-L4173 | §6: roots `thm:6.1`, `thm:6.2`, `thm:6.4` with their proof steps (incl. the S5 case-split repair of Thm 6.4(1)). |
| G | L4174-L4822 + GHS20 | §7: the FUI discrete mated map, (7.4)-(7.6), roots `prop:7.1` (two routes for the degree bound: [GHS20, Lemma 3.4] and AUTO-9), the meandric systems (7.7), root `prop:7.2`, root `lem:7.3` with the proof from [GHS20, Lemma 2.2] (`lem-sg-map-event`, `lem-bm-bad-cell`), and §7.3 (`thm:1.10#proof`, `thm:1.12#proof`). |

Proofs of roots in another slice: the root's owner records DEPS on the canonical assembly ID (`thm:1.5#proof`,
`thm:1.6#proof` (owned by A, L526), `thm:1.7.1#proof`, `thm:1.7.2#proof`, `thm:1.7.3#proof`, `thm:1.7.4#proof`,
`thm:1.8#proof`, `thm:1.10#proof`, `thm:1.12#proof`); the slice owning the proof text owns the assembly node and the
step nodes inside that proof.

Canonical cross-slice IDs: numbered results `thm:N.M`, `lem:N.M`, `prop:N.M`, `cor:N.M`, `def:N.M` (for unfrozen
definitions) or `def:<LeanName>` (frozen definition anchors, §8); numbered displays `eq:N.M`; the assembly IDs above;
`def:time-pair` (L1305-1349, slice B), `def:fui-mullin-map` (§2.7, slice B), `def:boundary-sets` (V(m), V̄(m), L1278-1300,
slice B). Unlabeled steps: `<parent>#<slug>`.

## 10. Field rules (from the template)

Every node block uses exactly the schema fields, in template order. Initial Lean fields: `LEAN_STATUS: NOT_STARTED`
(`EXTERNAL` for external nodes), `LEAN_REF: -`, `LEAN_NOTE: -`. `TOPOLOGY_STATUS: PROPOSED`, `REVIEWER: -`. One `EDGE:`
line per DEPS/ROUTES entry, citing where the **consumer's** proof uses it; the EDGE text must not contain `|` except as the
field separator (write `abs()` / `norm()`). `DEPS` direction is `NODE -> prerequisite`. External nodes are owned by the
first slice (alphabetically) that cites them; others refer to the canonical ID and do not redefine it (the orchestrator
deduplicates).
