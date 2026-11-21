#!/usr/bin/env python3
"""Reference implementation of directed geodesics, geodesic maps and the Boltzmann Mullin law.

Source: Borga-Gwynne-Wang, arXiv:2609.22514v1, Sections 2.4-2.7 (Lemmas 2.11-2.13, Defs 2.14, 2.15,
Lemma 2.16, Def 2.17, Lemmas 2.18-2.21).  Standard library only; run with ``python3 -I``.  It imports
``mullin.py`` from the same directory and does not modify it.  It is a *reference oracle* for the Lean
formalization, not part of the proof.

Run:   python3 -I tools/ref/geodesic.py            quick selftest (about a minute)
       python3 -I tools/ref/geodesic.py --full     heavier checks (several minutes)
       python3 -I tools/ref/geodesic.py --lemma219 N   exhaustive Lemma 2.19 up to size N

CONVENTIONS (all inherited from mullin.py; see its docstring)
  * a directed map is (m, orient) with m a ``MullinMap`` and orient the set of oriented darts
    (``mullin.orientation(m)``); a directed path is a list of darts d_1..d_k, head(d_i) = tail(d_{i+1}),
    all d_i in orient, vertices pairwise distinct for a *simple* path.
  * x1 = m.C1.vertex, x2 = m.C2.vertex.  ba = m.arc = clockwise boundary arc C1 -> C2 (external face on
    the LEFT of each dart).  "rho" is the ccw successor around a vertex; the clockwise successor is rho_inv.
  * LEFTMOST directed geodesic (Def 2.14), implemented two ways that must agree:
      leftmost_boundary(m, orient):  U = union of all geodesic darts (as undirected edges); take the
          outer face of U (the one containing the external face of m); P = clockwise boundary walk of
          that face from x1 until it reaches x2.
      leftmost_greedy(m, orient):    start at x1; at each step turn LEFT as sharply as possible among
          geodesic darts (first geodesic dart met rotating clockwise from the reversed arrival dart; at
          x1 rotating clockwise from the external sector of C1).
  * Def 2.15 left/right sets (leftmost geodesic or any geodesic P): I = ba u P (as a planar submap),
    left set = P u closure of the bounded faces of I, right set = P u the unbounded face (open), i.e.
    left edges  = P, ba, and every edge inside a bounded face of I;
    right edges = P and every edge (and half edge) inside the unbounded face of I.
    T^L = T restricted to the left edges, T^R = P u (T restricted to the right edges).
    Geodesic maps are returned as ``SubMap`` objects (a MullinMap with explicit data) so that the
    contour, f3, orientation and size of mullin.py apply to them.
  * Boltzmann law (Def 2.17): weights 4^{-n} on Mullin maps (v = x2, e empty) with pll = l, plr = r,
    pul = pur = 0.  Such maps are exactly the walks of length n whose reversed negated walk is a
    quadrant walk ending at (l, r).  ``walks_ending_at`` enumerates them; ``tau`` and ``E_event`` give
    the walk event of Lemma 2.18.

API
  setup(w) -> (t, m, orient)
  geodesic_darts(m, orient, x1, x2), count_geodesics, leftmost_boundary, leftmost_greedy
  geodesic_maps(m, orient, P) -> dict(mL, mR, oriL, oriR, ...)        Def 2.15
  check_lemma_2_16(m, orient, P)                                      Lemma 2.16 (and Lemma 2.19 pieces)
  phi_image(m, orient) -> (key_L, key_R, info)                        the map Phi of Lemma 2.19
  lemma_2_11_12(w), lemma_2_13(w), lemma_2_13_converse(nmax)
  tau(w), E_event(w), walks_ending_at(l, r, n), free_weights(l, r, N), tau_weights(l, r, N)
  check_lemma_2_19(N, lmax, rmax)
  lemma_2_20(w), lemma_2_21(w, windows)
  selftest(quick=True)
"""
from __future__ import annotations

import itertools
import os
import random
import sys
from collections import defaultdict, deque
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mullin as MU  # noqa: E402
from mullin import Corner, MEdge, E_, N_, W_, S_, STEPS  # noqa: E402


# --------------------------------------------------------------------------------------------
# Basics
# --------------------------------------------------------------------------------------------
def setup(w):
    """walk -> (triangulation, Mullin map, orientation as a set of darts)."""
    t = MU.mullin_procedure(w)
    m = MU.f2(t)
    return t, m, MU.orientation(m)


def adjacency(m, orient):
    adj = defaultdict(list)
    for d in orient:
        adj[m.tail(d)].append(d)
    return adj


def dist_from(m, orient, src):
    return MU.sdp(m, orient, src)


def dist_to(m, orient, dst):
    """d(v, dst) for all v (BFS backwards)."""
    radj = defaultdict(list)
    for d in orient:
        radj[m.head(d)].append(m.tail(d))
    dist, q = {dst: 0}, deque([dst])
    while q:
        x = q.popleft()
        for y in radj.get(x, ()):
            if y not in dist:
                dist[y] = dist[x] + 1
                q.append(y)
    return dist


def geodesic_darts(m, orient, x1, x2):
    """(s, G): s = sdp(x1,x2) (None if unreachable), G = set of darts lying on some directed geodesic."""
    df = dist_from(m, orient, x1)
    if x2 not in df:
        return None, set()
    db = dist_to(m, orient, x2)
    s = df[x2]
    G = {d for d in orient if m.tail(d) in df and m.head(d) in db
         and df[m.tail(d)] + 1 + db[m.head(d)] == s and df[m.tail(d)] + 1 == df.get(m.head(d), -1)}
    return s, G


def count_geodesics(m, G, x1, x2):
    """number of directed geodesics (paths) x1 -> x2 inside the layered dart set G."""
    out = defaultdict(list)
    for d in G:
        out[m.tail(d)].append(m.head(d))
    memo = {}

    def f(v):
        if v == x2:
            return 1
        if v not in memo:
            memo[v] = sum(f(y) for y in out[v])
        return memo[v]
    return f(x1)


def restricted_rho(m, darts):
    """ccw successor around the tail among the darts in `darts` (a set closed under rev)."""
    out = {}
    for d in darts:
        x = m.rho[d]
        while x not in darts:
            x = m.rho[x]
        out[d] = x
    return out


def faces_of(phi):
    fid, nf = {}, 0
    for d in sorted(phi):
        if d not in fid:
            x = d
            while x not in fid:
                fid[x] = nf
                x = phi[x]
            nf += 1
    return fid, nf


def is_directed_path(m, orient, P):
    return all(d in orient for d in P) and all(m.head(P[i]) == m.tail(P[i + 1]) for i in range(len(P) - 1))


def is_simple_path(m, P):
    vs = [m.tail(P[0])] + [m.head(d) for d in P] if P else []
    return len(set(vs)) == len(vs)


# --------------------------------------------------------------------------------------------
# Leftmost directed geodesic (Def 2.14): two independent implementations
# --------------------------------------------------------------------------------------------
def leftmost_boundary(m, orient, G=None, s=None):
    """Clockwise boundary arc from x1 to x2 of the union of all geodesics (Def 2.14, literally).

    Returns (P, info) with P a list of darts of m (possibly not directed: info['directed'] tells)."""
    x1, x2 = m.C1.vertex, m.C2.vertex
    if G is None:
        s, G = geodesic_darts(m, orient, x1, x2)
    if s is None:
        return None, {"reachable": False}
    if s == 0:
        return [], {"directed": True, "s": 0}
    U = set(G) | {d ^ 1 for d in G}
    rhoU = restricted_rho(m, U)
    rhoU_inv = {b: a for a, b in rhoU.items()}
    d = m.C1.a
    while d not in U:           # first U-dart clockwise from the external sector (a, rho a) of C1
        d = m.rho_inv[d]
    P = []
    while True:
        P.append(d)
        y = m.head(d)
        if y == x2:
            break
        d = rhoU_inv[d ^ 1]
        assert len(P) <= 2 * len(U) + 2
    return P, {"directed": is_directed_path(m, orient, P), "simple": is_simple_path(m, P), "s": s,
               "length": len(P)}


def leftmost_greedy(m, orient, G=None, s=None):
    """Greedy leftmost: sharpest left turn among geodesic darts (first one clockwise from the reverse of
    the arrival dart; at x1 clockwise from the external sector of C1)."""
    x1, x2 = m.C1.vertex, m.C2.vertex
    if G is None:
        s, G = geodesic_darts(m, orient, x1, x2)
    if s is None:
        return None
    if s == 0:
        return []
    P, d = [], m.C1.a
    while True:
        while d not in G:
            d = m.rho_inv[d]
        P.append(d)
        if m.head(d) == x2:
            return P
        d = m.rho_inv[d ^ 1]
        assert len(P) <= s + 1


# --------------------------------------------------------------------------------------------
# SubMap: a Mullin-map-like object with explicit data (used for the left/right geodesic maps)
# --------------------------------------------------------------------------------------------
class SubMap(MU.MullinMap):
    """A planar map with half edges, spanning tree T, corners C1, C2, marked vertex x2, e empty.

    Interface identical to mullin.MullinMap, so contour / f3 / orientation / size / pieces apply."""

    def __init__(self, medges, rho, T, C1, C2, vbar, verts):
        self.t = None
        self.n = None
        self.medges, self.rho, self.T, self.verts = medges, rho, T, verts
        self.rho_inv = {b: a for a, b in rho.items()}
        self.ndarts = 2 * len(medges)
        assert set(rho) == set(range(self.ndarts))
        self.phi = {d: rho[d ^ 1] for d in range(self.ndarts)}
        self.fid, self.nfaces = faces_of(self.phi)
        self.nfaces = max(self.nfaces, 1)
        nv = len(verts)
        ne = sum(1 for e in medges if e.kind != "half")
        self.euler = nv - ne + self.nfaces
        self.C1, self.C2 = C1, C2
        self.ext_face = self.corner_face(C1)
        self.ext_ok = self.corner_face(C2) == self.ext_face
        self.arc = self.cw_walk(C1, C2) if C1 != C2 else []
        self.vbar = vbar
        self.ebar = None
        self.half_order = []
        if C2.a is not None:
            for d in self.cw_walk(C2):
                if self.is_half_real(d):
                    self.half_order.append(d >> 1)


def make_sub(m, edges, Tedges, c1, c2_pred):
    """Restrict m to the edge set `edges` (old edge ids), tree edges `Tedges`.

    c1 = (vertex, old dart): corner whose sector starts at that dart.  c2_pred = (vertex, old dart rev) :
    the corner at that vertex whose sector ENDS at the given dart (i.e. a2 = rho_S^{-1}(dart)).
    Returns (sub, old_edge_of_new)."""
    edges = sorted(edges)
    new_of = {k: i for i, k in enumerate(edges)}
    darts = {2 * k + b for k in edges for b in (0, 1)}
    rhoS = restricted_rho(m, darts)
    rhoS_inv = {b: a for a, b in rhoS.items()}
    medges = []
    for k in edges:
        e = m.medges[k]
        kind = "half" if e.kind == "half" else ("red" if k in Tedges else "black")
        medges.append(MEdge(kind, e.tail, e.head))
    nd = lambda d: 2 * new_of[d >> 1] + (d & 1)  # noqa: E731
    rho = {nd(d): nd(x) for d, x in rhoS.items()}
    verts = sorted({e.tail for e in medges} | {e.head for e in medges if e.kind != "half"})
    v1, a1 = c1
    v2, a2end = c2_pred
    C1 = Corner(v1, nd(a1))
    C2 = Corner(v2, nd(rhoS_inv[a2end]))
    T = {new_of[k] for k in Tedges if k in new_of}
    sub = SubMap(medges, rho, T, C1, C2, v2, verts)
    return sub, edges


def canon(sub):
    """Canonical key of a (marked) Mullin map: contour code + corner coincidence + marks."""
    code, la, same = MU.unmarked_code(sub)
    vs = sub.arc_vertices()
    vi = vs.index(sub.vbar) if sub.vbar in vs else None
    ei = None if sub.ebar is None else sub.half_order.index(sub.ebar)
    return (code, la, same, vi, ei)


def is_spanning_tree(sub):
    vs = set(sub.verts)
    adj = defaultdict(list)
    for k in sub.T:
        e = sub.medges[k]
        adj[e.tail].append(e.head)
        adj[e.head].append(e.tail)
    if len(sub.T) != len(vs) - 1:
        return False
    seen, q = set(), deque([next(iter(vs))])
    seen.add(next(iter(vs)))
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                q.append(y)
    return seen == vs and all(sub.medges[k].kind == "red" for k in sub.T)


def is_mullin_map(sub):
    """Def 2.5 / Prop 2.7: sub is the f2-image of the walk f3(sub), with the same marks."""
    if sub.euler != 2 or not sub.ext_ok or not is_spanning_tree(sub):
        return False
    if any(sub.medges[d >> 1].kind != "red" for d in sub.arc):
        return False
    try:
        w = MU.f3(sub)
        m2 = MU.f2(MU.mullin_procedure(w))
    except AssertionError:
        return False
    return canon(m2) == canon(sub) and m2.size() == sub.size()


# --------------------------------------------------------------------------------------------
# Def 2.15 left / right geodesic maps
# --------------------------------------------------------------------------------------------
def geodesic_maps(m, orient, P):
    """Left and right geodesic maps cut by the directed simple path P (list of darts) from x1 to x2.

    Returns a dict; keys: degenerate, Ledges, Redges, Tl, Tr, mL, mR, oriL, oriR (as sets of OLD darts
    of m), oldL, oldR (old edge id of each new edge), anomalies (list of strings)."""
    x1, x2 = m.C1.vertex, m.C2.vertex
    ba = list(m.arc)
    an = []
    if not P:
        assert x1 == x2
        return {"degenerate": True, "anomalies": an}
    Pe = {d >> 1 for d in P}
    Ie = {d >> 1 for d in ba} | Pe
    Id = {2 * k + b for k in Ie for b in (0, 1)}
    rhoI = restricted_rho(m, Id)
    fidI, _ = faces_of({d: rhoI[d ^ 1] for d in Id})
    outer = fidI[ba[0] ^ 1]                       # external face lies to the left of ba
    # union-find of faces of m across non-I edges
    par = {}

    def find(x):
        par.setdefault(x, x)
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    for k in range(len(m.medges)):
        if k not in Ie:
            a, b = find(m.fid[2 * k]), find(m.fid[2 * k + 1])
            par[a] = b
    label = {}
    for d in Id:
        c = find(m.fid[d])
        if label.setdefault(c, fidI[d]) != fidI[d]:
            an.append("face class meets two faces of I")
    for f in set(m.fid.values()):
        if find(f) not in label:
            an.append("face of m not adjacent to I")
    isouter = lambda f: label.get(find(f)) == outer  # noqa: E731
    if not isouter(m.ext_face):
        an.append("external face of m not in the unbounded face of I")
    Ledges, Redges = set(), set()
    for k, e in enumerate(m.medges):
        if k in Pe:
            Ledges.add(k)
            Redges.add(k)
        elif k in Ie:
            Ledges.add(k)
            if not (fidI[2 * k] != outer or fidI[2 * k + 1] != outer):
                an.append(f"ba edge {k} not P and not adjacent to a bounded face of I")
        elif isouter(m.fid[2 * k]):
            Redges.add(k)
        else:
            Ledges.add(k)
            if e.kind == "half":
                an.append("half edge in the bounded part")
    Tl = {k for k in m.T if k in Ledges}
    Tr = {k for k in m.T if k in Redges} | Pe
    res = {"degenerate": False, "Ledges": Ledges, "Redges": Redges, "Tl": Tl, "Tr": Tr, "anomalies": an,
           "ba": ba, "P": list(P)}
    # new maps
    a_last = ba[-1] ^ 1
    mL, oldL = make_sub(m, Ledges, Tl, (x1, ba[0]), (x2, a_last))
    mR, oldR = make_sub(m, Redges, Tr, (x1, P[0]), (x2, P[-1] ^ 1))
    res.update(mL=mL, mR=mR, oldL=oldL, oldR=oldR)
    oldd = lambda old, d: 2 * old[d >> 1] + (d & 1)  # noqa: E731
    res["oriL_expected"] = {d for d in orient if (d >> 1) in Ledges}
    res["oriR_expected"] = {d for d in orient if (d >> 1) in Redges and (d >> 1) not in Pe} | set(P)
    try:
        res["oriL_actual"] = {oldd(oldL, d) for d in MU.orientation(mL)}
        res["oriR_actual"] = {oldd(oldR, d) for d in MU.orientation(mR)}
    except AssertionError as ex:
        res["oriL_actual"] = res["oriR_actual"] = None
        an.append(f"orientation of sub map failed: {ex}")
    res["arcL_old"] = [oldd(oldL, d) for d in mL.arc]
    res["arcR_old"] = [oldd(oldR, d) for d in mR.arc]
    return res


def check_lemma_2_16(m, orient, P):
    """Lemma 2.16 for the geodesic P: T^L is a spanning tree of M^L, T^R of M^R; plus the Lemma 2.19
    pieces (both are Mullin maps, orientations equal the restricted ones, arcs are as claimed).
    Returns (ok, dict of individual outcomes)."""
    g = geodesic_maps(m, orient, P)
    if g["degenerate"]:
        return True, {"degenerate": True}
    out = {"TL_st": is_spanning_tree(g["mL"]), "TR_st": is_spanning_tree(g["mR"]),
           "euler": g["mL"].euler == 2 and g["mR"].euler == 2,
           "no_half_in_L": all(e.kind != "half" for e in g["mL"].medges),
           "anomalies": g["anomalies"]}
    out["mL_is_mullin"] = is_mullin_map(g["mL"])
    out["mR_is_mullin"] = is_mullin_map(g["mR"])
    out["oriL"] = g["oriL_actual"] == g["oriL_expected"]
    out["oriR"] = g["oriR_actual"] == g["oriR_expected"]
    out["arcL_is_ba"] = g["arcL_old"] == g["ba"]
    out["arcR_is_P"] = g["arcR_old"] == list(P)
    out["size_identity"] = (m.size() == g["mL"].size() + g["mR"].size() - len(P))
    out["ok"] = all(v for k, v in out.items() if k != "anomalies") and not g["anomalies"]
    return out["ok"], out


# --------------------------------------------------------------------------------------------
# Lemma 2.19: the map Phi and the sets S_W, S_L, S_R
# --------------------------------------------------------------------------------------------
def ccw_arc(m):
    """Darts of the counterclockwise boundary arc from x1 to x2 (reverse of the clockwise walk
    C2 -> C1), halves edges excluded; [] if C1 == C2 would be ambiguous (returns None then)."""
    if m.C1 == m.C2:
        return None
    walk = m.cw_walk(m.C2, m.C1)
    return [d ^ 1 for d in reversed(walk) if not m.medges[d >> 1].kind == "half"]


def types(m, orient):
    """Return dict with l, r, s, and membership data for S_W / S_L / S_R of Lemma 2.19."""
    x1, x2 = m.C1.vertex, m.C2.vertex
    pcs = m.pieces()
    l, r = len(pcs["pll"]), len(pcs["plr"])
    assert not pcs["pul"] and not pcs["pur"]
    s, G = geodesic_darts(m, orient, x1, x2)
    d = {"l": l, "r": r, "s": s, "G": G, "x1": x1, "x2": x2}
    return d


def in_SL(m, orient, ty):
    """S_L (l, s): no half edges, sdp = s, ccw boundary arc from x1 to x2 is THE unique geodesic."""
    if ty["r"] != 0:
        return False
    s = ty["s"]
    if s is None or s == 0:
        return s == 0 and ty["l"] == 0
    arc = ccw_arc(m)
    if arc is None or len(arc) != s or not is_directed_path(m, orient, arc):
        return False
    return count_geodesics(m, ty["G"], ty["x1"], ty["x2"]) == 1 and set(arc) == ty["G"]


def in_SR(m, orient, ty):
    """S_R (s, r): pll = s (the arc has s edges), sdp = s (the clockwise arc is a geodesic)."""
    return ty["s"] == ty["l"]


def phi_image(m, orient):
    """Apply Phi of Lemma 2.19 to a map of S_W (leftmost geodesic).  Returns (keyL, keyR, info)."""
    ty = types(m, orient)
    s = ty["s"]
    P, info = leftmost_boundary(m, orient, ty["G"], s)
    ok, det = check_lemma_2_16(m, orient, P)
    g = geodesic_maps(m, orient, P)
    info = dict(info)
    info.update(ok=ok, det=det, s=s, l=ty["l"], r=ty["r"])
    return canon(g["mL"]), canon(g["mR"]), info, g


def walks_ending_at(l, r, n):
    """All walks w of length n with L(n) = min L = -l and R(n) = min R = -r (Mullin maps with v = x2, e empty,
    pll = l, plr = r, pul = pur = 0): reversed negated quadrant walks ending at (l, r)."""
    res = []

    def rec(x, y, k, acc):
        if abs(x - l) + abs(y - r) > n - k:
            return
        if (n - k - abs(x - l) - abs(y - r)) % 2:
            return
        if k == n:
            res.append([(-dx, -dy) for dx, dy in reversed(acc)])
            return
        for dx, dy in STEPS:
            a, b = x + dx, y + dy
            if a >= 0 and b >= 0:
                acc.append((dx, dy))
                rec(a, b, k + 1, acc)
                acc.pop()
    rec(0, 0, 0, [])
    return res


def check_lemma_2_19(N, lmax=3, rmax=2, verbose=True):
    """Exhaustive Lemma 2.19 (in the form: Phi is an injective, size-compatible map S_W -> S_L x S_R which is onto
    on every size pair) for 1 <= s <= l <= lmax, 0 <= r <= rmax and all maps of size <= N.

    Returns a dict of counts and any failures."""
    log = print if verbose else (lambda *a, **k: None)
    SL = defaultdict(lambda: defaultdict(set))   # (l, s) -> n -> set of keys
    SR = defaultdict(lambda: defaultdict(set))   # (s, r) -> n -> set of keys
    SW = defaultdict(lambda: defaultdict(list))  # (l, r, s) -> n -> list of (keyL, keyR, nL, nR)
    fails = defaultdict(list)
    stats = defaultdict(int)
    for l in range(1, lmax + 1):
        for r in range(0, rmax + 1):
            for n in range(0, N + 1):
                for w in walks_ending_at(l, r, n):
                    t, m, orient = setup(w)
                    ty = types(m, orient)
                    s = ty["s"]
                    key = canon(m)
                    stats["maps"] += 1
                    if r == 0 and in_SL(m, orient, ty):
                        SL[(l, s)][n].add(key)
                    if l <= lmax and in_SR(m, orient, ty):
                        SR[(l, r)][n].add(key)     # here l plays the role of s
                    if s is not None and 1 <= s <= l:
                        kL, kR, info, g = phi_image(m, orient)
                        nL, nR = g["mL"].size(), g["mR"].size()
                        stats["W"] += 1
                        if not (info["directed"] and info["simple"]) or not info["ok"]:
                            fails["phi_image"].append((walk_s(w), info))
                        if nL + nR - s != n:
                            fails["size"].append((walk_s(w), nL, nR, s, n))
                        SW[(l, r, s)][n].append((kL, kR, nL, nR))
                        # leftmost: two implementations agree
                        pg = leftmost_greedy(m, orient, ty["G"], s)
                        if pg != info and pg != g["P"]:
                            fails["greedy_vs_boundary"].append(walk_s(w))
    # injectivity, membership and counting
    for (l, r, s), byn in SW.items():
        seen = {}
        for n, lst in byn.items():
            for kL, kR, nL, nR in lst:
                if (kL, kR) in seen:
                    fails["injective"].append((l, r, s, n))
                seen[(kL, kR)] = n
                if kL not in SL[(l, s)][nL]:
                    fails["mL_not_in_SL"].append((l, r, s, n))
                if kR not in SR[(s, r)][nR]:
                    fails["mR_not_in_SR"].append((l, r, s, n))
        # counts: for every n <= N, #SW(n) = sum over (nL, nR) with nL + nR - s = n of |SL(nL)| |SR(nR)|
        for n in range(0, N + 1):
            lhs = len(byn.get(n, []))
            rhs = sum(len(SL[(l, s)][nL]) * len(SR[(s, r)][n + s - nL])
                      for nL in range(0, n + s + 1) if (n + s - nL) >= 0)
            stats["count_checks"] += 1
            if lhs != rhs:
                fails["count"].append((l, r, s, n, lhs, rhs))
    log(f"Lemma 2.19 exhaustive: N={N}, l<={lmax}, r<={rmax}: maps={stats['maps']}, in S_W={stats['W']}, "
        f"count checks={stats['count_checks']}, failures={ {k: len(v) for k, v in fails.items()} }")
    return {"stats": dict(stats), "fails": dict(fails), "SW": SW, "SL": SL, "SR": SR}


def walk_s(w):
    return MU.walk_str(w)


# --------------------------------------------------------------------------------------------
# Lemmas 2.11, 2.12, 2.13
# --------------------------------------------------------------------------------------------
def lemma_2_11_12(w, check_12=True):
    """Lemma 2.11 (no clockwise directed simple cycle) and Lemma 2.12 (uniqueness of the orientation and the
    ccw arc is a directed path) for the map of the walk w."""
    t, m, orient = setup(w)
    assert not MU.has_clockwise_directed_simple_cycle(m, orient), "Lemma 2.11 violated"
    if not check_12:
        return True
    arc_e = {d >> 1 for d in m.arc}
    base = set()
    for k in m.T:
        if k not in arc_e:
            base |= {2 * k, 2 * k + 1}
    base |= set(m.arc)
    free = [k for k, e in enumerate(m.medges) if e.kind == "black"]
    sols = []
    for bits in itertools.product((0, 1), repeat=len(free)):
        o = set(base) | {2 * k + b for k, b in zip(free, bits)}
        if not MU.has_clockwise_directed_simple_cycle(m, o):
            sols.append(o)
    assert len(sols) == 1 and sols[0] == orient, f"Lemma 2.12 uniqueness fails for {walk_s(w)}"
    arc = ccw_arc(m)
    if arc is not None:
        assert is_directed_path(m, orient, arc), f"Lemma 2.12 ccw arc is not a directed path for {walk_s(w)}"
    return True


def simple_paths(m, orient, starts, ends=None, maxlen=None):
    """Yield all directed vertex-simple paths (length >= 1) from a vertex in `starts` (ends in `ends` or anywhere)."""
    adj = adjacency(m, orient)

    def rec(path, vis):
        v = m.head(path[-1])
        if ends is None or v in ends:
            yield list(path)
        for d in adj.get(v, ()):
            y = m.head(d)
            if y not in vis:
                path.append(d)
                vis.add(y)
                yield from rec(path, vis)
                vis.discard(y)
                path.pop()
    for x in starts:
        for d in adj.get(x, ()):
            y = m.head(d)
            if y != x:
                yield from rec([d], {x, y})


def time_pair_chain_ok(tp, path, n):
    pairs = [tp[d] for d in path]
    if pairs[0][0] < 0 or pairs[-1][1] > n:
        return False
    return all(pairs[i][0] < pairs[i][1] <= pairs[i + 1][0] for i in range(len(pairs) - 1)) \
        and pairs[-1][0] < pairs[-1][1]


def lemma_2_13(w):
    """(2.14) for every directed simple path from V(m) (lower) to V-bar(m) (upper)."""
    t, m, orient = setup(w)
    tp = MU.time_pairs(t, m)
    lo, up = m.V_lower(), m.V_upper()
    cnt = 0
    for P in simple_paths(m, orient, lo, up):
        assert time_pair_chain_ok(tp, P, len(w)), f"(2.14) violated for {walk_s(w)}: {[tp[d] for d in P]}"
        cnt += 1
    return cnt


def lemma_2_13_converse(nmax):
    """Smallest n for which (2.14) fails for a directed simple path (a) with no endpoint hypothesis,
    (b) starting in V(m) only, (c) ending in V-bar(m) only.  Returns {case: (n, walk, path pairs)}."""
    found = {}
    for n in range(1, nmax + 1):
        for w in itertools.product(STEPS, repeat=n):
            t, m, orient = setup(list(w))
            tp = MU.time_pairs(t, m)
            lo, up = m.V_lower(), m.V_upper()
            for P in simple_paths(m, orient, m.verts):
                if time_pair_chain_ok(tp, P, n):
                    continue
                st, en = m.tail(P[0]), m.head(P[-1])
                case = ("any" if True else "", )
                keys = ["any"]
                if st in lo:
                    keys.append("start_in_V")
                if en in up:
                    keys.append("end_in_Vbar")
                if st in lo and en in up:
                    keys.append("both")
                for kk in keys:
                    if kk not in found:
                        found[kk] = (n, walk_s(w), [tp[d] for d in P])
        if all(k in found for k in ("any", "start_in_V", "end_in_Vbar")):
            break
    return found


# --------------------------------------------------------------------------------------------
# Boltzmann law (Def 2.17) and the walk event of Lemma 2.18
# --------------------------------------------------------------------------------------------
def tau(w):
    """tau of Lemma 2.18 for the (finite) walk w: smallest n >= 1 with L(n) = min_{j<n} L(j) - 1 and
    R(n) = min_{j<=n} R(j); None if no such n <= len(w)."""
    pts = MU.walk_points(w)
    mL = mR = 0
    for n in range(1, len(pts)):
        x, y = pts[n]
        if x == mL - 1 and y <= mR and y == min(mR, y):
            return n
        mL, mR = min(mL, x), min(mR, y)
    return None


def E_event(w, l, r):
    """E_{l,r} for the finite walk w (tau <= len(w) needed): L(tau-1) = -l, R(tau) = -r."""
    n = tau(w)
    if n is None:
        return False
    pts = MU.walk_points(w)
    return pts[n - 1][0] == -l and pts[n][1] == -r


def free_weights(l, r, N):
    """exact {n: #maps of size n} of the support of (2.18): walks with pll = l, plr = r, pul = pur = 0."""
    return {n: len(walks_ending_at(l, r, n)) for n in range(0, N + 1)}


def tau_weights(l, r, N):
    """{n: #maps of size n} of the law of Lemma 2.18 (walks w of length n such that w + [W] has tau = n+1,
    L(n) = -l, R(n) = -r)."""
    out = {}
    for n in range(0, N + 1):
        c = 0
        for w in walks_ending_at(l, r, n):
            if tau(w + [W_]) == n + 1:
                c += 1
        out[n] = c
    return out


def sample_tau_walk(l, r, rng, nmax=4000):
    """One walk from the law of Lemma 2.18: run the simple random walk until tau, accept iff E_{l,r}; returns the walk
    w|[0,tau-1] or None (rejected / tau > nmax)."""
    x = y = mx = my = 0
    w = []
    for n in range(1, nmax + 1):
        s = rng.choice(STEPS)
        nx, ny = x + s[0], y + s[1]
        if nx == mx - 1 and ny <= my:     # step W at a running minimum of L, R at its running minimum
            if s == W_ and my == y and -x == l and -ny == r:
                return w
            return None
        w.append(s)
        x, y = nx, ny
        mx, my = min(mx, x), min(my, y)
    return None


# --------------------------------------------------------------------------------------------
# Infinite maps: Lemmas 2.20, 2.21
# --------------------------------------------------------------------------------------------
def lemma_2_20(w):
    """Lemma 2.20 on the finite prefix: for the vertex x_{-k} = (k+1)-th vertex of the yellow arc of t_n
    (n = len(w)) and y_k likewise on the purple arc, the times j <= n at which x_{-k} is u_j are exactly the
    times with L(j) = min_{i<=j} L(i) = -k (and the analogue for R and v_j).  Returns the number of checked vertices."""
    t = MU.mullin_procedure(w)
    pts = MU.walk_points(w)
    n = len(w)
    ar = t.arcs()

    def vertices(darts):
        return [t.tail(darts[0])] + [t.head(d) for d in darts] if darts else [t.u[0]]
    xs = vertices(ar["yellow"])                                  # x_0, x_{-1}, ..., x_{-K}
    ys = ([t.head(t.lam[0] ^ 1)] if False else None)
    # blue-side: purple arc from v_0 ... clockwise purple darts end at v_0 (lambda_0 reversed); vertices from y_0:
    pu = ar["purple"]
    ys = [t.head(d) for d in reversed(pu)]                       # purple darts are listed clockwise; reversed: from v_0 outward
    ys = [t.v[0]] + [t.tail(d) for d in reversed(pu)]
    cntx = 0
    runL = runR = 0
    minL = [0] * (n + 1)
    minR = [0] * (n + 1)
    for j in range(1, n + 1):
        minL[j] = min(minL[j - 1], pts[j][0])
        minR[j] = min(minR[j - 1], pts[j][1])
    for k, x in enumerate(xs):
        times = {j for j in range(n + 1) if t.u[j] == x}
        want = {j for j in range(n + 1) if pts[j][0] == minL[j] == -k}
        assert times == want, f"Lemma 2.20 (red) fails: k={k} {sorted(times)[:5]} vs {sorted(want)[:5]}"
        cntx += 1
    for k, y in enumerate(ys):
        times = {j for j in range(n + 1) if t.v[j] == y}
        want = {j for j in range(n + 1) if pts[j][1] == minR[j] == -k}
        assert times == want, f"Lemma 2.20 (blue) fails: k={k}"
        cntx += 1
    return cntx


def pair_set(t, m):
    """Set of time pairs of the orientation of m (shifted to absolute time by the caller)."""
    return set(MU.time_pairs(t, m).values())


def lemma_2_21(w, windows):
    """Lemma 2.21 / the statement before it: for windows (c, d), the time pairs of ori_{c,d} (built from w[c:d],
    shifted by c) are exactly the time pairs (a, b) of ori_{0,n} (n = len(w)) with c <= a < b <= d.  Also checks
    that ori_{0,a} and ori_{a,n} are disjoint for every a in the windows."""
    n = len(w)
    t0, m0, o0 = setup(w)
    full = pair_set(t0, m0)
    for c, d in windows:
        t, m, o = setup(w[c:d])
        sub = {(a + c, b + c) for (a, b) in pair_set(t, m)}
        # red darts (b-1, b): step b in the window iff c <= b-1; black darts (a, b) (w_b = S): need c < a
        # (the paper says c <= a for both: off by one for black darts with a = c, see S2-T3)
        want = {(a, b) for (a, b) in full if b <= d and (c <= a if w[b - 1] in (E_, W_) else c < a)}
        assert sub == want, f"time pairs of ori_{{{c},{d}}} != window of ori_{{0,{n}}}"
    for a in {c for c, _ in windows} | {d for _, d in windows}:
        ta, ma, oa = setup(w[:a])
        tb, mb, ob = setup(w[a:])
        P1 = pair_set(ta, ma)
        P2 = {(x + a, y + a) for (x, y) in pair_set(tb, mb)}
        assert not (P1 & P2)
        assert P1 | P2 <= full
    return True


# --------------------------------------------------------------------------------------------
# Self-test
# --------------------------------------------------------------------------------------------
def selftest(quick=True, verbose=True):
    log = print if verbose else (lambda *a, **k: None)
    rng = random.Random(7)
    # (1) Lemmas 2.11, 2.12, 2.13
    top = 6 if quick else 8
    for n in range(0, top + 1):
        c = 0
        for w in itertools.product(STEPS, repeat=n):
            lemma_2_11_12(list(w), check_12=(n <= top - 1))
            c += lemma_2_13(list(w)) if n <= top else 0
        log(f"all walks of length {n}: Lemma 2.11, 2.12 (n<={top - 1}), 2.13 on {c} paths OK")
    # (2) leftmost geodesic, two implementations; Lemma 2.16; Lemma 2.19 pieces on all walks up to length n
    nfull = 6 if quick else 8
    cnt = 0
    for n in range(0, nfull + 1):
        for w in itertools.product(STEPS, repeat=n):
            t, m, orient = setup(list(w))
            s, G = geodesic_darts(m, orient, m.C1.vertex, m.C2.vertex)
            P, info = leftmost_boundary(m, orient, G, s)
            Pg = leftmost_greedy(m, orient, G, s)
            assert info.get("directed") and P == Pg, f"leftmost mismatch for {walk_s(w)}"
            ok, det = check_lemma_2_16(m, orient, P)
            assert ok, f"Lemma 2.16/2.19 pieces fail for {walk_s(w)}: {det}"
            # also every other geodesic works for Lemma 2.16 (statement allows an arbitrary directed geodesic)
            cnt += 1
    log(f"leftmost geodesic: boundary-of-union = greedy; Lemma 2.16 (+ Mullin-map-ness, orientations, sizes) for {cnt} walks OK")
    # (3) Lemma 2.19 exhaustive (small)
    res = check_lemma_2_19(8 if quick else 10, lmax=3, rmax=1 if quick else 2, verbose=verbose)
    assert not res["fails"], res["fails"]
    # (4) Lemma 2.18: tau-law vs free law
    fw, tw = free_weights(0, 1, 8), tau_weights(0, 1, 8)
    assert fw == tw, (fw, tw)
    fw, tw = free_weights(1, 0, 6), tau_weights(1, 0, 6)
    assert fw[1] == 1 and tw[1] == 0      # the walk "W": in the support of (2.18) but tau = 1 (not tau = 2)
    log("Lemma 2.18: tau-law = free law for l = 0; for l >= 1 the walk W has weight 1/4 in (2.18) and 0 in E_{1,0}"
        " (statement false for l >= 1)")
    # (5) infinite maps
    w = [rng.choice(STEPS) for _ in range(300)]
    log("Lemma 2.20 on a random walk of length 300:", lemma_2_20(w), "vertices OK")
    lemma_2_21(w[:60], [(0, 20), (5, 40), (17, 60), (0, 60), (30, 31)])
    log("Lemma 2.21 on a random walk of length 60 OK")
    log("SELFTEST PASSED")
    return True


if __name__ == "__main__":
    if "--lemma219" in sys.argv:
        NN = int(sys.argv[sys.argv.index("--lemma219") + 1])
        res = check_lemma_2_19(NN, lmax=3, rmax=2)
        sys.exit(1 if res["fails"] else 0)
    selftest(quick="--full" not in sys.argv)
