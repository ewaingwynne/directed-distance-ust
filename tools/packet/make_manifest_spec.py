#!/usr/bin/env python3
"""Build the manifest_add.py SPEC for the M2 freeze from the approved probe, DEPS.txt and SPEC.json."""
import json, re, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
probe, deps, spec = (Path(a) for a in sys.argv[1:4])
out = Path(sys.argv[4])
sp = json.loads(spec.read_text(encoding="utf-8"))
names = [d["name"] for d in sp["decls"]]
full = {f"DirectedUST.{n}": n for n in names}
def owner(c):
    best = None
    for f in full:
        if c == f or c.startswith(f + "."):
            if best is None or len(f) > len(best): best = f
    return full[best] if best else None
direct = {n: set() for n in names}
for line in deps.read_text(encoding="utf-8").splitlines():
    m = re.match(r"^DEP (\S+) :: \[(.*)\]$", line)
    if not m: continue
    o = owner(m.group(1))
    if o is None: continue
    for u in (x.strip() for x in m.group(2).split(",") if x.strip()):
        ou = owner(u)
        if ou is not None and ou != o: direct[o].add(ou)
kind = {d["name"]: d["kind"] for d in sp["decls"]}
path = {d["name"]: d["file"].replace(".", "/") + ".lean" for d in sp["decls"]}
def closure(n):
    seen, stack = set(), list(direct[n])
    while stack:
        u = stack.pop()
        if u in seen: continue
        seen.add(u); stack.extend(direct[u])
    return sorted(path[u] for u in seen if kind[u] == "definition")
text = probe.read_text(encoding="utf-8")
paras = re.split(r"\n\s*\n", text)
DECL = re.compile(r"^(def|theorem|structure|abbrev|instance|inductive) (\S+)")
loc = {}
for p in paras:
    d = [l for l in p.split("\n") if DECL.match(l)]
    if len(d) != 1: continue
    n = DECL.match(d[0]).group(2)
    m = re.search(r"paper\.txt:L\d+(?:-\d+)?", p)
    loc[n] = m.group(0) if m else None
FALLBACK = {"iterList": "paper.txt:L1053-1065"}
for n, r in FALLBACK.items():
    if not loc.get(n): loc[n] = r
missing = [n for n in names if not loc.get(n)]
if missing: raise SystemExit(f"no source locator: {missing}")
ref = ("review/approvals/M1-M2.md (probe sha256 6d330d8d8563f79393b09f8175a0b618c0b46da12ca7d70753823f8d4dc4a329); "
       "review/audits/AU-M1-surface-A.md; review/audits/AU-M1-surface-B.md; review/audits/AU-M1-surface-C.md; ERRATA.md R4")
items = []
for d in sp["decls"]:
    n = d["name"]; k = d["kind"]
    it = {"id": f"{'thm' if k == 'theorem' else 'def'}.{n}.v1", "kind": k, "export": f"DirectedUST.{n}",
          "path": path[n], "source_range": loc[n], "contract_id": f"paper.{n}", "approved_at": "2026-11-21",
          "approval_ref": ref, "ruling_ref": "ERRATA.md R1, R4, AUTO-1…AUTO-13, E1", "closure": closure(n)}
    if k == "theorem":
        it["implementation"] = {"module": d["file"].replace(".Frozen.", ".Internal."),
                                "export": f"DirectedUST.Internal.{n}"}
    items.append(it)
out.write_text(json.dumps(items, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
print(len(items), "items;", sum(1 for i in items if i["kind"] == "theorem"), "theorems; max closure",
      max(len(i["closure"]) for i in items))
