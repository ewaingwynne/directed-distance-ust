#!/usr/bin/env python3
"""Generate review/approvals/M1-M2.md from the exact candidate probe bytes (one-off packet generator)."""
import hashlib, re, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
probe = Path(sys.argv[1]); head = Path(sys.argv[2]).read_text(encoding="utf-8")
text = probe.read_text(encoding="utf-8"); sha = hashlib.sha256(probe.read_bytes()).hexdigest()
paras = re.split(r"\n\s*\n", text)
DECL = re.compile(r"^(def|theorem|structure|abbrev|instance|inductive) (\S+)")
thms, defs = [], []
for p in paras:
    lines = p.split("\n"); d = [l for l in lines if DECL.match(l)]
    if len(d) != 1: continue
    kind, name = DECL.match(d[0]).groups()
    doc = re.search(r"/--(.*?)-/", p, re.S)
    first = re.sub(r"\s+", " ", doc.group(1)).strip() if doc else ""
    (thms if kind == "theorem" else defs).append((kind, name, first, p.strip()))
out = [head.replace("@@SHA@@", sha).replace("@@NDEF@@", str(len(defs))).replace("@@NTHM@@", str(len(thms)))]
out.append("\n## 5. The 21 theorem anchors (exact Lean text; bodies become `by sorry`, state DRAFT_SORRY)\n")
for kind, name, first, p in thms:
    out.append(f"### `{name}`\n\n```lean\n{p}\n```\n")
out.append("\n## 6. The definitions (one frozen file each; full text in §7)\n\n| # | kind | name | meaning (docstring) |\n|---|---|---|---|")
for i, (kind, name, first, p) in enumerate(defs, 1):
    out.append(f"| {i} | {kind} | `{name}` | {first.replace('|', '\\|')[:220]} |")
out.append(f"\n## 7. The complete candidate (exact bytes, sha256 `{sha}`)\n\n```lean\n{text}\n```\n")
Path(sys.argv[3]).write_text("\n".join(out), encoding="utf-8")
print(sha, len(defs), len(thms))
