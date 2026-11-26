# Brief D9: design spike for the proofs of Theorems 1.10 and 1.12 (meandric systems and the √2-mated-CRT map)

You are a Sonnet design agent for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (all rulings), `P/PLAN.md` (rows for Thms 1.10, 1.12 and the inputs I11 KMT, I13 planar Brownian
motion, I14 arc diagrams ↔ Dyck paths), `P/STATUS.md` (sealed: `prop_7_1`, `prop_7_2`, `lemma_7_3`, …; landed `Infrastructure/Mated/*`, the KMT coupling, the Brownian-motion infrastructure — grep for `exists_wiener`,
`ContPath`, `IsTwoSidedPlanarBM`), the §7 design `P/review/plans/SEC7-design.md` §4 (what Thms 1.10/1.12 need exported: window lemma, Dyck/meandric bijection MT4, Prop 7.2 at size 2n, and the open Brownian law-transfer
item Q-D5-4), the source `P/source/paper.txt:L4693-4825` (§7.3, proofs of Thms 1.10 and 1.12 with (7.22)-(7.33)) plus Defs 1.9, 1.11 (`paper.txt:L556-650`) and the TeX source (authoritative). Frozen (read-only):
`P/DirectedUST/Frozen/Anchors/{Thm_1_10,Thm_1_12}.lean` and their definition closures (`uniformMeandricSystem`, `MeandricPoint`, `MatedCRTVertex`, `IsTwoSidedPlanarBM`, `sdpE`, …), and the §6 anchors
`P/DirectedUST/Frozen/Anchors/{Thm_6_1,Thm_6_4}.lean` (designed in `P/review/plans/SEC6-design.md`, packets S6-A…S6-J in progress: consume them as statements, and say which internal §6 lemmas — e.g. `sec6_tail_prefix` (AUTO-24) — Thms 1.10/1.12 need instead, if any). `lemma_2_19`, `thm_1_7_1`, `thm_1_8`, `thm_1_6` are now SEALED. Published graph `P/DEPGRAPH.md` (read-only): closures of `thm:1.10`, `thm:1.12`. Do not spawn
subagents.

## Goal

A design document `P/review/plans/T110-design.md` fixing, before any code:

1. **Frozen-definition reconnaissance** for `uniformMeandricSystem n`, `MeandricPoint`, `MatedCRTVertex (L · ω) (R · ω) 0 n` (how `G_{0,n}` and its directed distances are defined on a given path; measurability of the
   events; the `n^{1/3} (log n)^{-5}` / `(log n)^8` bounds and the `=O[atTop] n^{-p}` form), with a numerical sanity check on small `n` where feasible (meandric systems ↔ pairs of Dyck paths). Report any defect precisely
   with a counterexample (it needs an author ruling, so it must be found now).
2. **Lemma chain** for each theorem with exact Lean statements elaborated in probes (`sorry` only in probes), mapped to graph nodes: the block decomposition and union bounds (7.22)-(7.33), the exact use of
   `prop_7_1`, `prop_7_2`, `lemma_7_3`, Thms 6.1/6.4 (or the parts of their proofs actually needed), the window lemma; for Thm 1.10 the Dyck conditioning (MT4: `Dyck_{2n} ≃ ArcDiagram n`, `MS_n ≃ Dyck × Dyck`, the
   polynomial lower bound on the Dyck probability); for Thm 1.12 the **law transfer** between the coupling's Brownian motion and an arbitrary `IsTwoSidedPlanarBM` (Q-D5-4: design it concretely — canonical space,
   measurability of the `sdpE` events or an outer-measure comparison, and what infrastructure exists).
3. **Packet plan** (S < 500, M < 3000 lines) with dependencies, owned files (`P/DirectedUST/Internal/Thm110/…`, `Internal/Thm112/…`, `Infrastructure/Mated/…`), two-worker parallelism, risks (riskiest first), size
   estimates.

## Method

Elaborate every proposed statement in transient module probes under `P/.lake/probes/D9/` (`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/D9/X.lean`; `sorry` only in these
untracked probes; delete the directory at the end). Check `df -h ~` before building anything.

## Ownership and rules

Create only `P/review/plans/T110-design.md` and transient files in `P/.lake/probes/D9/`. Hard rules: `P/briefs/_hard_rules.md`, verbatim. Do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/` (other workers are writing
there).

## Handoff

Path; 15-line summary (frozen-definition findings — especially any defect —, lemma chain, packet plan with sizes, biggest risks); open questions.
