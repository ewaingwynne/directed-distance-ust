# Brief D2: statement-shape design for the probabilistic carriers and the theorem anchors

You are a Sonnet design agent for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read
`P/CLAUDE.md`, `P/PLAN.md` (§§5–6 especially), `P/ERRATA.md` (R0–R3, AUTO-1),
`P/review/M0-dlqg1-api.md`, `P/review/plans/carriers.md` (§§1, 5, 6 and Appendix A — the combinatorial
carrier you build on), `P/review/source-audit/S1.md` §D (Lean-facing notes), and, when present,
`P/review/audits/D1A.md` and `P/review/source-audit/S2.md`. Do not spawn subagents.

## Goal

Write `P/review/plans/statements.md`: for every theorem anchor of PLAN.md §6 and every definition
those statements need beyond the combinatorial carrier, the **exact proposed Lean statement**, elaborated
in a transient probe (statement-only; `sorry` proofs are allowed in untracked probe files only), with a
line-by-line justification against the source. This document is what the statement reviewer and
then the author will check, so binders, quantifier order, constant scope and every "a.s." must be
right.

## Items

1. **Probability carriers.**
   - The simple random walk: law on `ℕ → Step` as the infinite product of the uniform law on `Step`
     (find the right Mathlib construction, e.g. `Measure.infinitePi`, and check it is a probability
     measure with the iid coordinate property). Decide between stating theorems on the canonical space
     versus on an arbitrary `(Ω, P)` carrying a walk with iid uniform steps; justify (the paper's
     Thms 1.5–1.8 are about one random map; Prop 7.2 needs couplings; Lemmas 4.5–4.7 need conditional
     laws and shifts).
   - Uniform Mullin map of size n (Def 2.5 uniform law = law of `m_{0,n}` for the uniform walk of length n,
     by Prop 2.7); directed UST map with n edges (R1: Mullin construction of a uniform quadrant excursion of
     length 2n); Boltzmann Mullin map (Def 2.17 via Lemma 2.18); uniform meandric system of size n (Def 1.9:
     a uniform pair of non-crossing perfect matchings of `Fin (2n)`, as a directed graph with i → j for
     i < j and the segments; check how `Mathlib` or `~/meander-sublinear-crossings/MeanderCrossings/
     Infrastructure/Matchings/` represents non-crossing matchings — read-only, do not import it yet);
     the two-sided planar Brownian motion and the √2-mated-CRT map G_{−∞,∞} and its induced maps G_{i,j}
     (Def 1.11, (1.11)): state the Brownian premise with Mathlib's `IsBrownianReal` (and independence /
     two-sidedness / continuity as needed); the existence of such a process is a separate in-project
     theorem (R2), so say exactly which existence statement makes Thm 1.12 non-vacuous.
2. **Theorem anchors**, each with the exact Lean statement and source locator:
   Thm 1.5 (one a.s. event; ∃! X : ℤ → ℤ with X 0 = 0 and (1.5) for all k, k′ and every admissible
   sequence (w_j) of distinct vertices — see S1 §A); Thm 1.6 (study how DLQG1 renders its Theorem 1.6:
   `DirectedDistances/Paper/Section1/BusemannConvergence.lean` and the predicates it uses —
   `SdpStableHalfLaw`, `SymmetricStableProcessLaw`, `CadlagLocalZero`, `wholeLineGlueZero`,
   `probabilityProduct`; propose the analogous faithful form for "converges in law in the local Skorokhod
   topology on ℝ to X with X|[0,∞) and X(−·)|[0,∞) i.i.d. strictly 3/2-stable mean-zero Lévy processes with
   only upward jumps", including the left-limit reversal convention DLQG1 records in its errata; define
   "strictly 3/2-stable Lévy process with only upward jumps" so that it means exactly that, not a
   characteristic-function shortcut, or justify an equivalent characterization that will be proved);
   Thm 1.7 (1)–(4) (what "independent" means for a ℤ-indexed family; the two stationarity claims; (1.6)
   with ∃ c₁ > 0 before x; (1.7) surely or a.s.?); Thm 1.8 (one joint anchor: both means 0 and ∃ c₂ > 0
   with (1.8) and (1.9) as `=o[atTop]` statements — the same c₂ for both); Thm 1.10 and Thm 1.12
   ("= 1 − O_n(n^{-p}) for every p > 0", for n ≥ 2 so that (log n)^{−5} is defined; see S1-Q items);
   Thms 6.1, 6.2 (∃ c₃ c₄ > 0, ∀ n ≥ 2, ∀ C > 0, …), Thm 6.4 (one joint anchor: ∀ δ ∈ (0,1), ∃ A > 1, ∃ N,
   ∀ n ≥ N, P[(1) ∧ (2)] ≥ 1 − δ — check whether the paper means one event for both parts or each part
   separately), Prop 2.7 (full bijection per AUTO-1: state it for intrinsic Mullin maps up to the
   carrier's isomorphism notion, plus f3∘f2∘f1 = id), Lemma 2.10, Lemma 2.18, Lemma 2.19 (on encoding walks,
   per AUTO-1: make the conditional independence statement precise — conditional on the event |P| = s
   with P[|P| = s] > 0, the encoding walks of the two directed geodesic maps are independent — and check it
   implies the paper's statement), Prop 3.5, Prop 4.4 (independence of two random infinite directed maps:
   choose the measurable value spaces), Prop 7.1, Prop 7.2 (one sequence of couplings chosen before p;
   say how a "coupling of Z|[0,n], Z̃|[0,n], Z|[0,n]" is represented — a probability space with three
   processes with the right marginal laws), Lemma 7.3 (note it refers to the coupling of Prop 7.2's proof:
   decide whether it can be an anchor or must be a graph node).
3. **Measurability.** For each random object in a statement, the σ-algebra on its value space and why the
   events in the statement are measurable (or how the statement avoids needing it, e.g. outer measure is
   not acceptable — use measurable events). Flag every place where measurability is nontrivial (sup over
   infinitely many vertex pairs; Busemann function as a random function ℤ → ℤ; the uniqueness clause in
   Thm 1.5).
4. **Non-vacuity.** For each statement that quantifies over a premise (Brownian motion, couplings, a.s.
   events), the existence result that makes it non-vacuous.

## Method

Elaborate every statement in transient module probes under `P/.lake/probes/D2/` (Appendix A of
carriers.md can be copied in as a stub for the carrier; `sorry` is allowed only inside these untracked
probe files, and they are deleted at the end). Run from `P`: `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH";
lake env lean .lake/probes/D2/X.lean`. DLQG1 modules are importable (`public import DirectedDistances.…`);
only the modules listed in `P/review/M0-dlqg1-api.md` §H UNION-B are built — if you need another DLQG1
module, check its closure size first and say so in the report instead of building a large closure.

## Output

`P/review/plans/statements.md`: (1) summary; (2) probability carriers; (3) one subsection per anchor:
source text (from the TeX), proposed Lean statement (elaborated, verbatim), justification of every binder
and of quantifier order, open readings; (4) measurability notes; (5) non-vacuity map; (6) open questions
for the orchestrator, separated into those that are obvious (recommendation + reason) and those that
need the author.

## Ownership and rules

Create only `P/review/plans/statements.md` and transient files in `P/.lake/probes/D2/`. Hard rules:
`P/briefs/_hard_rules.md`, verbatim.

## Handoff

Path; a 15-line summary; the list of statements with any unresolved reading; open questions.
