# Directed distances in spanning-tree-decorated planar maps — Lean formalization

Formalization of Borga–Gwynne–Wang, *Directed distances in spanning-tree-decorated planar maps: exact
exponent, scaling limit and universality* (arXiv:2609.22514v1, 89 pp.). Workflow:
LeanAutoformalizationSkills (`lean-orchestrator`, `build-proof-dependency-graph`,
`lean-statement-audit`) in `~/.claude/skills/`. Plan: `PLAN.md`. Status ledger: `STATUS.md`. Author
rulings and errata: `ERRATA.md`.

## Source of truth

- `source/arxiv-2609.22514v1.pdf` (compiled paper; result numbers follow it), its line-addressable
  transcript `source/paper.txt` (`pdftotext -layout`; cite as `paper.txt:Lx-Ly`), and the arXiv TeX
  source `source/arxiv-2609.22514v1/*.tex`, which is authoritative for formulas (the transcript garbles
  fractions, sub/superscripts and arrows). Hashes: `source/SHA256SUMS`.
- Secondary source: `source/secondary/ghs20-arxiv-1711.00723/` (Gwynne–Holden–Sun), only for the proofs
  of Lemma 7.3 (= [GHS20, Lemma 2.2]) and [GHS20, Lemma 3.4].
- Toolchain and Mathlib pins (`lean-toolchain`, `lake-manifest.json`) are frozen once M0 lands.

## Dependencies (read-only)

- `.lake/packages/DirectedDistances` = `jacopoborga/DLQG1-bipolar-triangulations-Lean` @ `5c4602b`
  (Apache-2.0, Lean module system; the formalization of [BG25]). API map: `review/M0-dlqg1-api.md`.
- Reuse anything by importing it. Never copy its code into this repository, never edit
  `.lake/packages/`.

## Environment

```bash
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
```

`lake`/`lean` print harmless `getpwuid_r` and `could not canonicalize path` warnings.

- Compile one file: `lake env lean DirectedUST/Path/To/File.lean`
- Build one module: `lake build DirectedUST.Path.To.File`
- Full gate (orchestrator): `tools/check.sh` (`--quick` skips the build)
- Probes: `python3 -I tools/leanprobe.py axioms MODULE DECL` / `abi MODULE DECL`
- Disk is shared and tight: check `df -h ~` before any large build.

## Layout

- `DirectedUST/Frozen/` — author-approved anchors, **one public declaration per file**, bound by
  `frozen-anchor-manifest.json`. **Read-only for everyone except the orchestrator, and only after an
  author ruling.**
- `DirectedUST/Internal/` — providers (implementation modules) below the anchors.
- `DirectedUST/Infrastructure/` — reusable, source-independent mathematics (walks, Mullin procedure,
  combinatorial maps, directed paths, limit theory, Brownian motion, strong coupling).
- No root aggregator module (it would import draft anchors). `lake build` builds every module under
  `DirectedUST/` via a glob.
- Lean module project: every file is a `module`.

## Approvals

Milestones roll over automatically. The orchestrator AUTO-approves obvious decisions (literal
transcriptions or convention choices with two fresh ACCEPT reviews, local errata with one unambiguous
fix, conjunct splits without shared witness, mechanical companions, re-routes that keep the statement),
logging `AUTO-n` in ERRATA.md. All remaining decisions go into **one packet per phase**
(`review/approvals/<phase>.md`), asked as one clickable question set. Never ask the author one item at a
time; never ask "start the next milestone?". AUTO never applies to anything weaker than the literal
source. Push to the private repo after every milestone commit; never make it public without asking.

## Agents

At most two subagents at once (Fable counts). Writers, extractors, auditors: Sonnet. Fable only for an
especially hard packet (normally one a Sonnet attempt failed on), never two at once. Audits always by a
fresh agent. Workers never spawn subagents of their own.

## Hard rules (repeat verbatim in every worker brief; copy in `briefs/_hard_rules.md`)

1. Never edit a file under `DirectedUST/Frozen/`, `frozen-anchor-manifest.json`, `DEPGRAPH*.md`,
   `STATUS.md`, `ERRATA.md`, `PLAN.md`, `CLAUDE.md`, `lakefile.toml`, `lean-toolchain`,
   `lake-manifest.json`, or anything under `.lake/packages/`. If a frozen declaration looks wrong, stop
   and report.
2. No `sorry`, `admit`, `axiom`, `opaque` placeholders, `native_decide`, `implemented_by`, `@[extern]`,
   `unsafe`, or `set_option maxHeartbeats` (or any other heartbeat / recursion / debug override) anywhere
   in tracked files — never, not even for one command in a tracked file. Unfinished work stays out of
   `DirectedUST/` or is reported as unfinished.
3. Never add a hypothesis to a source-facing statement to make a proof go through. A needed intermediate
   result is proved, not assumed. Conditional helpers get distinct names. A `Prop` package you define
   must come with a satisfiability (non-vacuity) lemma for the real objects.
4. Never import a frozen anchor that is in state `DRAFT_SORRY`, nor its provider module (see the
   manifest). Consume only sealed anchors, your own files, dependency modules, and Mathlib.
5. Every Lean file is a `module`: `module`, imports (`public import` for anything statements need),
   module docstring `/-! … -/`, `public section` (`@[expose] public section` for source-facing
   definitions). `autoImplicit` is off project-wide.
6. At most 1500 lines per file. Split larger files.
7. Do not run `lake clean`, delete anything under `.lake/` except your own probes, or modify Mathlib or
   the dependencies. `.lake/packages/*` may be hard links into other projects: never write there.
8. Do not commit; the orchestrator commits. Do not touch files you were not given.
9. Scratch and probe files go in `.lake/probes/` and are deleted after use.
10. Report exactly: files changed, approach, the exact commands run and their output, `#print axioms`
    for every new public theorem, and anything unproved or uncertain.
11. Do not spawn subagents.
12. Before defining a new global name, check it is not already used in this project or the imported
    dependency modules (duplicate names across modules block joint imports).

Gate note: no line of a tracked file may begin with the lowercase word `axiom` or `unsafe`, even inside
a docstring — `tools/check.sh` greps `^[[:space:]]*(axiom|unsafe)[[:space:]]`.
