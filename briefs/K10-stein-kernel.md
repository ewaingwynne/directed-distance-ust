# Brief K10: Chatterjee's Lemma 2.3 (Stein kernel / integration by parts) for the KMT layer

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`,
`P/review/plans/KMT-design.md` §§1, 2.3, 3, 4 (item KM2a), 7, and the source: Chatterjee, *A new approach to strong
embeddings*, arXiv:0711.0501v3, pinned at `P/source/secondary/chatterjee-arxiv-0711.0501v3/embedding10.tex`
(Lemma 2.3 is `\label{ipartslemma}` at about line 505, used in the proof of Thm 1.2 `\label{coupling}`, line 151, whose
proof starts at line 359). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent infrastructure (ruling R2, AUTO-11: KMT via
Chatterjee's route).

## Goal (bounded)

State and prove Chatterjee's **Lemma 2.3** in the generality the proof of Thm 1.2 uses (read how it is applied there,
in KM2a of the design and in the source, before choosing hypotheses): for a probability density `ρ` on ℝ that is
continuous and positive (or whatever regularity the source assumes), with mean zero and finite second moment,
the Stein kernel `h(x) = (∫_x^∞ y ρ(y) dy) / ρ(x)`, the integration-by-parts identity
`E[W φ(W)] = E[h(W) φ'(W)]` for Lipschitz/bounded-derivative `φ` (as `IsSteinCoeff` of KMT-design §2.3 phrases it with
`deriv φ`), nonnegativity of `h`, and the converse/uniqueness statement if the source's Lemma 2.3 includes it. Keep
the statement faithful to the source; if the source's lemma is stated for a general random variable via its law, do
the same with Mathlib measures (`Measure ℝ` with a density `withDensity`), and document every regularity hypothesis
you add with a reason (the downstream Thm 1.2 assembly smooths `W` by an independent uniform/Gaussian, so positive
continuous densities are available there).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.KMT.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.KMT.<Module> <FullDeclName>`; `tools/check.sh --quick`.
Check `df -h ~` before building.

## Ownership and rules

New file(s) only: `P/DirectedUST/Infrastructure/KMT/SteinKernel.lean` (split if > 1500 lines; stay under
`Infrastructure/KMT/`). Namespace `DirectedUST.Infrastructure.KMT`. Hard rules: `P/briefs/_hard_rules.md`, verbatim.
**Draft exclusively in `P/.lake/probes/K10/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.**
Delete the probe directory at the end. Do not edit existing files; do not touch `P/.lake/probes/surface/`. Stop
condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim) with the source lemma they correspond to; hypotheses added and why; build/axiom/gate
outputs; what the Thm 1.2 assembly (K12) can use.
