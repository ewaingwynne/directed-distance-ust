#!/usr/bin/env python3
"""Reference implementation of the Mullin procedure, Mullin maps and their orientation.

Source: Borga-Gwynne-Wang, arXiv:2609.22514v1, Section 2.1-2.3 (Def 2.1, Thm 2.2, Lemma 2.3,
Defs 2.4-2.6, Prop 2.7, Lemma 2.8, Def 2.9).  Standard library only; run with ``python3 -I``.
This module is a *reference oracle* for the Lean formalization: it implements the paper's
definitions literally and checks the paper's claims numerically.  It is not part of the proof.

Run the self-test:   python3 -I tools/ref/mullin.py            (about a minute)
                     python3 -I tools/ref/mullin.py --quick    (exhaustive up to length 6)

CONVENTIONS (all fixed by the paper; the self-test fails if any is mirrored)
  * A walk is a list of increments in {E=(1,0), N=(0,1), W=(-1,0), S=(0,-1)}; ``parse_walk("ENWS")``.
    Step j (1-based) builds triangle Delta_j from t_{j-1}.
  * Darts: edge i has darts 2i (a->b) and 2i+1 (b->a); rev(d) = d ^ 1.
  * Every face is traced with the face on the RIGHT of each dart (bounded triangles clockwise).
    ``rho(d)`` is the next dart counterclockwise around tail(d); phi(d) = rho(rev d) is the next dart
    on the face to the right of d.  The external face is the unbounded one.
  * ``clockwise`` along the boundary = external face on the LEFT (paper: "unbounded component to the
    left").  The boundary of t is stored clockwise starting at u_0: yellow arc, red arc, active edge
    lambda_j (u_j -> v_j), blue arc, purple arc, then back along lambda_0 (dart 1: v_0 -> u_0).
  * A corner of the external face at a vertex u is a sector (u, a) between the dart a and rho(a)
    (counterclockwise from a); ``a=None`` for a vertex without darts.

API (names are stable; later slices import them)
  parse_walk(s), walk_points(w), walk_str(w)
  Triangulation / mullin_procedure(w)           Def 2.1 (f1)
        .vcolor .edges[i]=(color,a,b,created) .tris[j]=Tri(step,darts,verts,third_edge,color)
        .u[j] .v[j] .lam[j]  (u_j, v_j, active dart lambda_j for j=0..n),  .bd (clockwise darts)
        .arcs()  -> dict(yellow,red,active,blue,purple) lists of darts;  .check()  properties (1)-(3)
  MullinMap / f2(t)                              Def 2.4:  .verts .medges .T .C1 .C2 .vbar .ebar .arc
        .size()  (Def 2.5 formula)   .pieces() -> dict(pll,pul,plr,pur)   .V_lower() .V_upper()
  contour(m) -> list of Move(kind,'visit'|'cross', dart)          contour exploration eta (Def 2.6)
  f3(m) -> walk                                                   Def 2.6 (inverse walk)
  orientation(m) -> set of darts                                  Def 2.9, literal, from the contour
  time_pairs(t, m) -> {mdart: (a,b)}                              L1305-1349, from the steps only
  sdp(m, orient, src) -> {vertex: directed distance}              BFS (Def 1.3)
  quadrant_excursions(n), count_quadrant_excursions(n), catalan(n)
  st_map_check(w)                                                 Thm 2.2 for a quadrant excursion
  selftest(quick=False)
"""
from __future__ import annotations

import itertools
import random
import sys
from collections import deque
from dataclasses import dataclass, field
from math import comb

E_, N_, W_, S_ = (1, 0), (0, 1), (-1, 0), (0, -1)
STEPS = (E_, N_, W_, S_)
_LETTER = {"E": E_, "N": N_, "W": W_, "S": S_}
_NAME = {E_: "E", N_: "N", W_: "W", S_: "S"}


def parse_walk(s):
    """'ENWS' -> list of increments."""
    return [_LETTER[c] for c in s if c in _LETTER]


def walk_str(w):
    return "".join(_NAME[x] for x in w)


def walk_points(w):
    """Positions Z(0..n) of the walk started at (0,0)."""
    pts = [(0, 0)]
    for dx, dy in w:
        pts.append((pts[-1][0] + dx, pts[-1][1] + dy))
    return pts


# --------------------------------------------------------------------------------------------
# Def 2.1: the Mullin procedure
# --------------------------------------------------------------------------------------------
@dataclass
class Tri:
    step: int          # j: the triangle added at step j
    darts: tuple       # 3 darts, face on the right, cyclic
    verts: tuple       # the three vertices
    third: int         # edge id of the non-green edge
    color: str         # red / yellow / blue / purple (colour of the third edge)


class Triangulation:
    """A Mullin triangulation t_n together with all intermediate data (Def 2.1)."""

    def __init__(self, w):
        self.w = list(w)
        self.n = len(self.w)
        self.vcolor = []         # 'red' / 'blue'
        self.vcreated = []       # step at which the vertex was created
        self.edges = []          # [color, a, b, created]
        self.tris = [None]       # tris[j], j = 1..n
        self.u = []              # u_j, v_j, lam_j (dart u_j -> v_j) for j = 0..n
        self.v = []
        self.lam = []
        self._build()

    # basic dart helpers
    def tail(self, d):
        e = self.edges[d >> 1]
        return e[1] if d & 1 == 0 else e[2]

    def head(self, d):
        return self.tail(d ^ 1)

    def ecolor(self, d):
        return self.edges[d >> 1][0]

    def _vertex(self, color, step):
        self.vcolor.append(color)
        self.vcreated.append(step)
        return len(self.vcolor) - 1

    def _edge(self, color, a, b, step):
        assert a != b, "Mullin triangulations have no self loops"
        self.edges.append([color, a, b, step])
        return 2 * (len(self.edges) - 1)

    def _build(self):
        u0 = self._vertex("red", 0)
        v0 = self._vertex("blue", 0)
        lam0 = self._edge("green", u0, v0, 0)          # dart 0 = u0->v0 (active), dart 1 = v0->u0 (starting)
        bd = [lam0, lam0 ^ 1]                          # clockwise boundary (2-gon); both sides external
        lam = lam0
        self.u, self.v, self.lam = [u0], [v0], [lam0]
        for j, inc in enumerate(self.w, start=1):
            pos = bd.index(lam)
            L = len(bd)
            bd = bd[(pos - 1) % L:] + bd[:(pos - 1) % L]       # now bd[0]=preceding, bd[1]=lam
            prec, foll = bd[0], bd[2 % L]
            u, v = self.tail(lam), self.head(lam)
            assert self.vcolor[u] == "red" and self.vcolor[v] == "blue"
            if inc == E_:
                w_ = self._vertex("red", j)
                e1 = self._edge("red", u, w_, j)
                g = self._edge("green", w_, v, j)
                cyc, new, third = (lam ^ 1, e1, g), [e1, g], e1
                bd = [bd[0]] + new + bd[2:]
                lam = g
                tv = (v, u, w_)
            elif inc == N_ or (inc == S_ and self.ecolor(foll) != "blue"):
                w_ = self._vertex("blue", j)
                g = self._edge("green", u, w_, j)
                col = "blue" if inc == N_ else "purple"
                b_ = self._edge(col, w_, v, j)
                cyc, new, third = (lam ^ 1, g, b_), [g, b_], b_
                bd = [bd[0]] + new + bd[2:]
                lam = g
                tv = (v, u, w_)
            elif inc == W_ and self.ecolor(prec) == "red":
                x = self.tail(prec)
                g = self._edge("green", x, v, j)
                cyc, third = (lam ^ 1, prec ^ 1, g), prec
                bd = [g] + bd[2:]
                lam = g
                tv = (v, u, x)
            elif inc == W_:
                w_ = self._vertex("red", j)
                y_ = self._edge("yellow", u, w_, j)
                g = self._edge("green", w_, v, j)
                cyc, new, third = (lam ^ 1, y_, g), [y_, g], y_
                bd = [bd[0]] + new + bd[2:]
                lam = g
                tv = (v, u, w_)
            else:                                          # inc == S_, following edge is blue
                y = self.head(foll)
                g = self._edge("green", u, y, j)
                cyc, third = (foll ^ 1, lam ^ 1, g), foll
                bd = [bd[0]] + [g] + bd[3:] if L > 2 else [g]
                lam = g
                tv = (y, v, u)
            self.tris.append(Tri(j, cyc, tv, third >> 1, self.edges[third >> 1][0]))
            self.u.append(self.tail(lam))
            self.v.append(self.head(lam))
            self.lam.append(lam)
        # normalise: boundary starts at u_0 (just after dart 1 = v0->u0), which is last
        idx = bd.index(1)
        self.bd = bd[idx + 1:] + bd[:idx + 1]
        # face-on-right permutation and rotation system
        self.face = {}                                    # dart -> step of the triangle on its right (0 = external)
        self.phi = {}
        for tr in self.tris[1:]:
            for k, d in enumerate(tr.darts):
                self.face[d] = tr.step
                self.phi[d] = tr.darts[(k + 1) % 3]
        ext = [x ^ 1 for x in reversed(self.bd)]
        for k, d in enumerate(ext):
            self.face[d] = 0
            self.phi[d] = ext[(k + 1) % len(ext)]
        self.rho = {d: self.phi[d ^ 1] for d in self.phi}   # next dart counterclockwise around tail(d)
        assert len(self.phi) == 2 * len(self.edges)

    # ---- structure ----
    def vertex_cycle(self, x):
        """Darts with tail x in counterclockwise order (starting at an arbitrary one)."""
        start = next(d for d in range(2 * len(self.edges)) if self.tail(d) == x)
        out, d = [start], self.rho[start]
        while d != start:
            out.append(d)
            d = self.rho[d]
        return out

    def arcs(self):
        """The six boundary arcs as lists of darts (clockwise): yellow, red, active, blue, purple.

        Derived from the colours of the final boundary list, so it independently checks the
        'six consecutive arcs' claim (Property (2) after Thm 2.2).  Raises if the pattern fails.
        """
        order = ["yellow", "red", "green", "blue", "purple"]
        seq = self.bd[:-1]                               # drop the starting edge lambda_0 (last)
        cols = [self.ecolor(d) for d in seq]
        assert self.ecolor(self.bd[-1]) == "green" and self.bd[-1] == 1
        assert cols == sorted(cols, key=order.index), f"boundary colours not in arc order: {cols}"
        assert cols.count("green") == 1
        res = {c: [d for d in seq if self.ecolor(d) == c] for c in order}
        res["active"] = res.pop("green")
        assert res["active"] == [self.lam[self.n]]
        return res

    def check(self):
        """Euler characteristic, Properties (1)-(3), boundary simplicity, Lemma 2.3 arcs partition."""
        V, Ec, F = len(self.vcolor), len(self.edges), self.n + 1
        assert V - Ec + F == 2, "Euler"
        for e in self.edges:
            c, a, b = e[0], e[1], e[2]
            ca, cb = self.vcolor[a], self.vcolor[b]
            if ca == cb == "red":
                assert c in ("red", "yellow")
            elif ca == cb == "blue":
                assert c in ("blue", "purple")
            else:
                assert c == "green"
        for tr in self.tris[1:]:
            greens = sum(1 for d in tr.darts if self.ecolor(d) == "green")
            assert greens == 2
        for cols in (("red", "yellow"), ("blue", "purple")):
            vs = [i for i, c in enumerate(self.vcolor) if c == cols[0]]
            es = [e for e in self.edges if e[0] in cols]
            assert len(es) == len(vs) - 1
            par = {x: x for x in vs}

            def find(x):
                while par[x] != x:
                    par[x] = par[par[x]]
                    x = par[x]
                return x
            for e in es:
                ra, rb = find(e[1]), find(e[2])
                assert ra != rb, "cycle in the red/blue tree"
                par[ra] = rb
        self.arcs()
        tails = [self.tail(d) for d in self.bd]
        assert len(set(tails)) == len(tails) or self.n == 0, "boundary is not a simple cycle"
        return True


def mullin_procedure(w):
    """f1: walk -> Mullin triangulation t_n (Def 2.1)."""
    return Triangulation(w)


# --------------------------------------------------------------------------------------------
# Def 2.4: Mullin triangulation -> Mullin map
# --------------------------------------------------------------------------------------------
@dataclass
class MEdge:
    kind: str                 # 'red' (incl. recoloured yellow) / 'black' / 'half'
    tail: int                 # red vertex (id of the vertex in t)
    head: int                 # red vertex, or negative stub id for a half edge
    tedge: int = -1           # red: edge id in t.  black/half: id of the crossed blue/purple edge in t
    origin: tuple = ()        # black/half: steps of the triangles at the tail / head ends


@dataclass
class Corner:
    vertex: int
    a: int | None             # sector from dart a counterclockwise to rho(a); None if no darts

    def __hash__(self):
        return hash((self.vertex, self.a))


@dataclass
class Move:
    kind: str                 # 'visit' (tree edge, traversed along dart) or 'cross' (crossing the dart / half edge)
    dart: int


class MullinMap:
    """A Mullin map (Def 2.4/2.5) as a planar rotation system with half edges.

    Vertices are the red vertices of the triangulation (original vertex ids).  Half edge k has
    real dart 2k (red vertex -> stub) and stub dart 2k+1; the stub vertex has id -(k+1).
    """

    def __init__(self, t):
        self.t = t
        self.n = t.n
        self._build_edges()
        self._build_rotation()
        self._faces_and_corners()
        self._marked()

    # darts of M-bar
    def tail(self, d):
        e = self.medges[d >> 1]
        return e.tail if d & 1 == 0 else e.head

    def head(self, d):
        return self.tail(d ^ 1)

    def is_half_real(self, d):
        return self.medges[d >> 1].kind == "half" and d & 1 == 0

    def _build_edges(self):
        t = self.t
        self.verts = [i for i, c in enumerate(t.vcolor) if c == "red"]
        self.medges = []
        self.tdart2m = {}                               # red/yellow t-dart -> M-bar dart
        for i, e in enumerate(t.edges):
            if e[0] in ("red", "yellow"):
                self.medges.append(MEdge("red", e[1], e[2], tedge=i))
                k = len(self.medges) - 1
                self.tdart2m[2 * i] = 2 * k
                self.tdart2m[2 * i + 1] = 2 * k + 1
        self.black_at = {}                              # step of a blue/purple triangle -> M-bar dart at its red vertex
        by_edge = {}
        for tr in t.tris[1:]:
            if tr.color in ("blue", "purple"):
                by_edge.setdefault(tr.third, []).append(tr.step)
        for te in sorted(by_edge):
            steps = sorted(by_edge[te])
            reds = [next(x for x in t.tris[s].verts if t.vcolor[x] == "red") for s in steps]
            assert len(steps) in (1, 2)
            k = len(self.medges)
            if len(steps) == 2:
                self.medges.append(MEdge("black", reds[0], reds[1], te, (steps[0], steps[1])))
                self.black_at[steps[0]], self.black_at[steps[1]] = 2 * k, 2 * k + 1
            else:
                self.medges.append(MEdge("half", reds[0], -(k + 1), te, (steps[0], None)))
                self.black_at[steps[0]] = 2 * k
        self.T = {k for k, e in enumerate(self.medges) if e.kind == "red"}   # edge ids of the spanning tree

    def _build_rotation(self):
        t = self.t
        self.rho = {}
        self.ext_corner_t = {}                           # red vertex on bd(t) -> Corner of M-bar containing its external t-sector
        for u in self.verts:
            cyc = t.vertex_cycle(u)
            ext = [i for i, d in enumerate(cyc) if t.face[d ^ 1] == 0]       # sector (d, rho d) is external iff face(rev d)=0
            assert len(ext) <= 1, "boundary of t not simple at a vertex"
            order = cyc if not ext else cyc[ext[0] + 1:] + cyc[:ext[0] + 1]
            out = []
            for d in order:
                if t.ecolor(d) in ("red", "yellow"):
                    out.append(self.tdart2m[d])
                s = t.face[d ^ 1]
                if s and t.tris[s].color in ("blue", "purple"):
                    out.append(self.black_at[s])
            for i, d in enumerate(out):
                self.rho[d] = out[(i + 1) % len(out)]
            if ext:
                self.ext_corner_t[u] = Corner(u, out[-1] if out else None)
        for k, e in enumerate(self.medges):
            if e.kind == "half":
                self.rho[2 * k + 1] = 2 * k + 1
        self.rho_inv = {b: a for a, b in self.rho.items()}
        self.ndarts = 2 * len(self.medges)
        assert set(self.rho) == set(range(self.ndarts))

    def _faces_and_corners(self):
        self.phi = {d: self.rho[d ^ 1] for d in range(self.ndarts)}
        self.fid = {}
        nf = 0
        for d in range(self.ndarts):
            if d not in self.fid:
                x = d
                while x not in self.fid:
                    self.fid[x] = nf
                    x = self.phi[x]
                nf += 1
        nf = max(nf, 1)                                 # a map without darts has one face
        self.nfaces = nf
        nv = len(self.verts)
        ne = sum(1 for e in self.medges if e.kind != "half")
        assert nv - ne + nf == 2, "Euler for M-bar"
        t = self.t
        self.C1 = self.ext_corner_t[t.u[0]]
        self.C2 = self.ext_corner_t[t.u[t.n]]
        self.ext_face = self.corner_face(self.C1)
        assert self.corner_face(self.C2) == self.ext_face

    def corner_face(self, c):
        if c.a is None:
            return 0 if self.nfaces == 1 else None
        return self.fid[c.a ^ 1]                       # the face of the sector (a, rho a) contains rev(a)

    def cw_step(self, c):
        """One step of the clockwise boundary walk (external face on the left): (dart, next corner)."""
        a = c.a
        w = self.head(a)
        return a, Corner(w, self.rho_inv[a ^ 1])

    def cw_walk(self, start, stop=None):
        """Darts of the clockwise boundary walk from corner `start` until corner `stop`
        (default: until it returns to `start`).  Empty if start == stop."""
        stop = start if stop is None else stop
        if start.a is None:
            return []
        out, c = [], start
        while True:
            d, c = self.cw_step(c)
            out.append(d)
            if c == stop:
                return out
            assert len(out) <= 2 * self.ndarts + 2

    def _marked(self):
        t = self.t
        arcs = t.arcs()
        # arc of M-bar from C1 to C2 (clockwise); empty iff C1 == C2
        self.arc = self.cw_walk(self.C1, self.C2) if self.C1 != self.C2 else []
        assert all(self.medges[d >> 1].kind == "red" for d in self.arc), "arc contains a non-tree edge"
        # marked vertex vbar: common vertex of yellow and red arcs of t
        ny = len(arcs["yellow"])
        if ny:
            self.vbar = t.head(arcs["yellow"][-1])
        else:
            self.vbar = t.u[0]
        # marked half edge: half edge of the last blue triangle met going clockwise from the active edge
        blue = arcs["blue"]
        if blue:
            s = t.face[blue[-1]]
            self.ebar = self.black_at[s] >> 1
            assert self.medges[self.ebar].kind == "half"
        else:
            self.ebar = None
        # half edges in clockwise order around the external face from C2
        self.half_order = []
        for d in self.cw_walk(self.C2):
            if self.is_half_real(d):
                self.half_order.append(d >> 1)

    # ---- Def 2.5 ----
    def size(self):
        """s(m) = 2 #edges(M-bar) + #half edges - #edges of the arc  (Def 2.5)."""
        e = sum(1 for x in self.medges if x.kind != "half")
        h = sum(1 for x in self.medges if x.kind == "half")
        return 2 * e + h - len(self.arc)

    def arc_vertices(self):
        if self.C1.a is None and not self.arc:
            return [self.C1.vertex]
        vs = [self.tail(self.arc[0])] if self.arc else [self.C1.vertex]
        vs += [self.head(d) for d in self.arc]
        return vs

    def pieces(self):
        """The four boundary pieces of m (text before Def 2.6): sets of edge ids.

        pll / pul: arc edges before / after vbar when traversing the arc from x^1.
        plr / pur: half edges after / before-and-including ebar when going clockwise from C^2.
        """
        vs = self.arc_vertices()
        p = vs.index(self.vbar)
        assert vs.count(self.vbar) == 1
        pll = [d >> 1 for d in self.arc[:p]]
        pul = [d >> 1 for d in self.arc[p:]]
        if self.ebar is None:
            pur, plr = [], list(self.half_order)
        else:
            i = self.half_order.index(self.ebar)
            pur, plr = self.half_order[:i + 1], self.half_order[i + 1:]
        return {"pll": pll, "pul": pul, "plr": plr, "pur": pur}

    def V_lower(self):
        """underline-V(m): x^1 together with vertices incident to pll edges / plr half edges."""
        p = self.pieces()
        s = {self.C1.vertex}
        for k in p["pll"]:
            s |= {self.medges[k].tail, self.medges[k].head}
        for k in p["plr"]:
            s.add(self.medges[k].tail)
        return s

    def V_upper(self):
        """overline-V(m): x^2 together with vertices incident to pul edges / pur half edges."""
        p = self.pieces()
        s = {self.C2.vertex}
        for k in p["pul"]:
            s |= {self.medges[k].tail, self.medges[k].head}
        for k in p["pur"]:
            s.add(self.medges[k].tail)
        return s


def f2(t):
    """Def 2.4: Mullin triangulation -> Mullin map."""
    return MullinMap(t)


# --------------------------------------------------------------------------------------------
# Contour exploration (before Def 2.6), inverse walk f3, orientation (Def 2.9)
# --------------------------------------------------------------------------------------------
def contour(m):
    """The contour exploration eta: winds counterclockwise around T keeping T on its left.

    State = corner (u, a), the sector between a and b = rho(a) (counterclockwise).  If b is a tree
    dart the path visits the edge along b and arrives in the corner (head b, rev b); otherwise it
    crosses the dart b (a non-tree edge near its tail, or the half edge) staying at u in the corner
    (u, b).  It runs from C^1 to the first arrival at C^2 (a full tour if C^1 = C^2).
    """
    moves, c = [], m.C1
    if c.a is None:
        return moves
    while True:
        b = m.rho[c.a]
        if (b >> 1) in m.T:
            moves.append(Move("visit", b))
            c = Corner(m.head(b), b ^ 1)
        else:
            moves.append(Move("cross", b))
            c = Corner(c.vertex, b)
        if c == m.C2:
            break
        assert len(moves) <= m.ndarts + 2, "contour did not reach C2"
    return moves


def f3(m):
    """Def 2.6: Mullin map -> walk, read off the contour exploration."""
    mv = contour(m)
    assert len(mv) == m.size(), f"contour has {len(mv)} moves, size is {m.size()}"
    arcpos = {}
    p = m.pieces()
    for k in p["pll"]:
        arcpos[k] = "pll"
    for k in p["pul"]:
        arcpos[k] = "pul"
    halfpos = {k: "plr" for k in p["plr"]}
    halfpos.update({k: "pur" for k in p["pur"]})
    seen = {}
    w = []
    for x in mv:
        k = x.dart >> 1
        kind = m.medges[k].kind
        if x.kind == "visit":
            assert kind == "red"
            if k in arcpos:
                w.append(W_ if arcpos[k] == "pll" else E_)
            else:
                seen[k] = seen.get(k, 0) + 1
                w.append(E_ if seen[k] == 1 else W_)
        else:
            if kind == "half":
                w.append(S_ if halfpos[k] == "plr" else N_)
            else:
                assert kind == "black"
                seen[k] = seen.get(k, 0) + 1
                w.append(N_ if seen[k] == 1 else S_)
    return w


def orientation(m):
    """Def 2.9, literally: the set of oriented darts of (m, E_m).

    * edges of T not on the arc: both darts;  * arc edges: the dart of the clockwise boundary walk;
    * non-tree edges: the dart crossed FIRST by the contour exploration (first crossing -> second).
    Half edges are not oriented.
    """
    arc_edges = {d >> 1 for d in m.arc}
    out = set()
    for k in m.T:
        if k not in arc_edges:
            out |= {2 * k, 2 * k + 1}
    out |= set(m.arc)
    first = {}
    for x in contour(m):
        k = x.dart >> 1
        if x.kind == "cross" and m.medges[k].kind == "black" and k not in first:
            first[k] = x.dart
    out |= set(first.values())
    for k, e in enumerate(m.medges):
        if e.kind == "black":
            assert k in first
    return out


# --------------------------------------------------------------------------------------------
# Time pairs (text before Lemma 2.13), computed from the construction steps only
# --------------------------------------------------------------------------------------------
def time_pairs(t, m):
    """Time pair (a,b) of every directed edge, via the triangles of t; returns {M-bar dart: (a,b)}.

    red dart d: the red/yellow triangle on its right is Delta_b -> (b-1, b).
    black edge crossing blue edge e: triangles added at steps a<b -> dart from u_a to u_b, pair (a,b).
    Asserts the claim 'e points from u_a to u_b'.
    """
    res = {}
    for td, md in m.tdart2m.items():
        b = t.face[td]
        if b:
            assert t.tris[b].color in ("red", "yellow")
            res[md] = (b - 1, b)
            assert t.tail(td) == t.u[b - 1] and t.head(td) == t.u[b], "red dart does not point u_{b-1} -> u_b"
    for k, e in enumerate(m.medges):
        if e.kind == "black":
            a, b = e.origin
            assert a < b and t.tris[b].third == t.tris[a].third == e.tedge
            res[2 * k] = (a, b)
            assert e.tail == t.u[a] and e.head == t.u[b], "black edge does not point u_a -> u_b"
            assert t.w[b - 1] == S_ and t.w[a - 1] == N_
    return res


def sdp(m, orient, src):
    """Directed distances from `src` in (m, orient): BFS over oriented darts (Def 1.3)."""
    adj = {}
    for d in orient:
        adj.setdefault(m.tail(d), []).append(m.head(d))
    dist, q = {src: 0}, deque([src])
    while q:
        x = q.popleft()
        for y in adj.get(x, ()):
            if y not in dist:
                dist[y] = dist[x] + 1
                q.append(y)
    return dist


def has_clockwise_directed_simple_cycle(m, orient):
    """Lemma 2.11 check: is there a directed simple cycle (distinct vertices, distinct edges) with the
    external face on its LEFT?  (The cycle is clockwise iff the unbounded component is on its left.)"""
    adj = {}
    for d in orient:
        adj.setdefault(m.tail(d), []).append(d)
    seen = set()

    def right_has_ext(cyc):
        edges = {d >> 1 for d in cyc}
        todo = [m.fid[d] for d in cyc]
        got = set(todo)
        while todo:
            f = todo.pop()
            for d in range(m.ndarts):
                if m.fid[d] == f and (d >> 1) not in edges:
                    g = m.fid[d ^ 1]
                    if g not in got:
                        got.add(g)
                        todo.append(g)
        return m.ext_face in got

    def dfs(start, x, path, vis):
        for d in adj.get(x, ()):
            y = m.head(d)
            if (d >> 1) in {e >> 1 for e in path}:
                continue
            if y == start:
                cyc = tuple(path + [d])
                key = frozenset(cyc)
                if key not in seen:
                    seen.add(key)
                    if not right_has_ext(cyc):
                        return True
            elif y > start and y not in vis:
                if dfs(start, y, path + [d], vis | {y}):
                    return True
        return False

    return any(dfs(s, s, [], {s}) for s in m.verts)



def unmarked_code(m):
    """Canonical code of (M-bar, T, C^1, C^2) read along the contour (edges relabelled by first visit)."""
    ids, code = {}, []
    for x in contour(m):
        k = x.dart >> 1
        ids.setdefault(k, len(ids))
        code.append((x.kind, m.medges[k].kind, ids[k]))
    return (tuple(code), len(m.arc), m.C1 == m.C2)


def lemma_2_10_check(w):
    """Lemma 2.10: every choice of the marked vertex on the arc and of the marked half edge (or empty)
    occurs exactly once: re-marking and applying f3 then f2 f1 gives a walk with the same unmarked map and
    the chosen marks; the number of such walks is (arc edges + 1) (half edges + 1)."""
    m = f2(mullin_procedure(w))
    base = unmarked_code(m)
    vs = m.arc_vertices()
    hs = [None] + list(m.half_order)
    walks = set()
    for v in vs:
        for e in hs:
            m.vbar, m.ebar = v, e
            w2 = f3(m)
            m2 = f2(mullin_procedure(w2))
            assert unmarked_code(m2) == base
            assert f3(m2) == w2
            assert m2.vbar == v or len(vs) == 1
            assert m2.ebar == e
            walks.add(tuple(w2))
    assert len(walks) == len(vs) * len(hs)
    return len(walks)

# --------------------------------------------------------------------------------------------
# Quadrant excursions, Thm 2.2
# --------------------------------------------------------------------------------------------
def catalan(n):
    return comb(2 * n, n) // (n + 1)


def quadrant_excursions(n):
    """All walks of length 2n with steps E,N,W,S from (0,0) to (0,0) in the closed first quadrant."""
    L = 2 * n

    def rec(x, y, w):
        k = len(w)
        if x + y > L - k:
            return
        if k == L:
            yield list(w)
            return
        for s in STEPS:
            nx, ny = x + s[0], y + s[1]
            if nx >= 0 and ny >= 0:
                w.append(s)
                yield from rec(nx, ny, w)
                w.pop()
    yield from rec(0, 0, [])


def count_quadrant_excursions(n):
    """DP count of quadrant excursions of length 2n."""
    L = 2 * n
    cur = {(0, 0): 1}
    for _ in range(L):
        nxt = {}
        for (x, y), c in cur.items():
            for dx, dy in STEPS:
                a, b = x + dx, y + dy
                if a >= 0 and b >= 0:
                    nxt[(a, b)] = nxt.get((a, b), 0) + c
        cur = nxt
    return cur.get((0, 0), 0)


def st_map_check(w):
    """Thm 2.2 for a quadrant excursion w of length 2n: M has n edges, the red edges form a spanning
    tree, t_2n has boundary {u, v}, and the unique root dart e (face f of v on its left, terminal u)
    exists.  Also checks that the corner of f at u is C^1 = C^2 and that e = rev(first contour dart)."""
    t = mullin_procedure(w)
    m = f2(t)
    n = len(w) // 2
    assert all(e.kind != "half" for e in m.medges)
    assert len(m.medges) == n, f"M has {len(m.medges)} edges, expected {n}"
    assert len(m.T) == len(m.verts) - 1                 # spanning tree (acyclic by Euler count + connectivity of t)
    assert sorted(len(set(t.tail(d) for d in t.bd)) for _ in [0]) == [2] or n == 0
    u = t.u[t.n]
    assert u == t.u[0] and t.v[t.n] == t.v[0]
    if n == 0:
        return 0
    cands = [d for d in range(m.ndarts) if m.head(d) == u and m.fid[d ^ 1] == m.ext_face]
    # NOTE (finding S1-P?): the paper's "unique directed edge with f on its left and terminal vertex u"
    # is NOT unique when u is a cut vertex (e.g. w = EWEW): f has several corners at u.  The correct
    # root is the dart of the corner C^1 (= C^2) containing lambda_0, i.e. rev(first contour dart).
    assert m.C1 == m.C2 and m.C1.a is not None
    root = m.rho[m.C1.a] ^ 1
    assert root in cands
    return len(cands)


# --------------------------------------------------------------------------------------------
# Self-test
# --------------------------------------------------------------------------------------------
def _fig6_walk():
    # Figure 6 (size 16), read from the PDF page 18: rows left->right, row 2 is read right->left.
    row1 = [E_, N_, E_, S_, N_]
    row2 = [S_, S_, N_, W_, E_]
    row3 = [S_, N_, W_, W_, W_, E_]
    return row1 + row2 + row3


def _fig9_middle_walk():
    # Figure 9 middle (size 20), increments printed in the text (paper.txt L1100-1106).
    s = [S_, S_, E_, E_, E_, N_, W_, E_, S_, N_, N_, W_, W_, S_, N_, E_, W_, W_, N_, N_]
    return s


def check_walk(w, deep=False):
    """All per-walk checks; returns a small summary dict."""
    t = mullin_procedure(w)
    t.check()
    n = len(w)
    pts = walk_points(w)
    L = [p[0] for p in pts]
    R = [p[1] for p in pts]
    # Lemma 2.3
    ar = t.arcs()
    assert len(ar["yellow"]) == -min(L) and len(ar["purple"]) == -min(R)
    assert len(ar["red"]) == L[-1] - min(L) and len(ar["blue"]) == R[-1] - min(R)
    m = f2(t)
    assert m.size() == n
    # Lemma 2.8
    pc = m.pieces()
    assert len(pc["pll"]) == -min(L) and len(pc["plr"]) == -min(R)
    assert len(pc["pul"]) == L[-1] - min(L) and len(pc["pur"]) == R[-1] - min(R)
    # Prop 2.7: f3 f2 f1 = id
    assert f3(m) == list(w), f"f3(f2(f1(w))) != w for {walk_str(w)}"
    # contour/time pairs/orientation
    orient = orientation(m)
    tp = time_pairs(t, m)
    assert set(tp) == orient, "literal Def 2.9 orientation != time-pair orientation"
    # contour visits arc edges only along the clockwise darts
    for x in contour(m):
        if x.kind == "visit" and (x.dart >> 1) in {d >> 1 for d in m.arc}:
            assert x.dart in m.arc
    # V(m) sanity
    assert m.C1.vertex in m.V_lower() and m.C2.vertex in m.V_upper()
    if deep:
        assert not has_clockwise_directed_simple_cycle(m, orient), "Lemma 2.11 violated"
    return {"arc": len(m.arc), "verts": len(m.verts), "half": sum(e.kind == "half" for e in m.medges)}


def selftest(quick=False, maxlen=None, nrandom=40, seed=2026, verbose=True):
    log = print if verbose else (lambda *a, **k: None)
    # Figures 6 and 9
    w6 = _fig6_walk()
    assert len(w6) == 16
    s6 = check_walk(w6, deep=True)
    t6 = mullin_procedure(w6)
    m6 = f2(t6)
    assert (len(t6.arcs()["yellow"]), len(t6.arcs()["red"]), len(t6.arcs()["blue"]), len(t6.arcs()["purple"])) == (1, 1, 1, 1)
    assert m6.C1 != m6.C2 and len(m6.arc) == 2 and m6.ebar is not None
    log("Figure 6/9-left walk OK:", walk_str(w6), s6)
    w9 = _fig9_middle_walk()
    assert len(w9) == 20
    s9 = check_walk(w9, deep=True)
    m9 = f2(mullin_procedure(w9))
    assert m9.C1 == m9.C2 and m9.arc == [] and s9["half"] == 6 and s9["verts"] >= 2
    log("Figure 9-middle walk OK:", walk_str(w9), s9)
    # Prop 2.7 on all short walks
    top = maxlen if maxlen is not None else (6 if quick else 8)
    for n in range(0, top + 1):
        cnt = 0
        for w in itertools.product(STEPS, repeat=n):
            check_walk(list(w), deep=(n <= 5))
            cnt += 1
        log(f"all {cnt} walks of length {n}: Lemma 2.3, 2.8, Prop 2.7, time pairs, Def 2.9 (literal=time pairs)"
            + (", Lemma 2.11" if n <= 5 else "") + " OK")
    for n in range(0, 7):
        for w in itertools.product(STEPS, repeat=n):
            lemma_2_10_check(list(w))
    log("Lemma 2.10: re-marking (v, e) gives distinct walks with the same unmarked map, for all walks of length <= 6 OK")
    # random long walks
    rng = random.Random(seed)
    for _ in range(nrandom):
        w = [rng.choice(STEPS) for _ in range(200)]
        check_walk(w)
    log(f"{nrandom} random walks of length 200 OK")
    # Eq. (6.19)
    for n in range(0, 13):
        assert count_quadrant_excursions(n) == catalan(n) * catalan(n + 1) \
            == (comb(2 * n, n) * comb(2 * n + 2, n + 1)) // ((n + 1) * (n + 2)), n
    for n in range(0, 7):
        assert sum(1 for _ in quadrant_excursions(n)) == catalan(n) * catalan(n + 1)
    log("quadrant excursion counts = C_n C_{n+1} for n <= 12 (enumeration for n <= 6) OK")
    # Thm 2.2
    cnt = nonuniq = 0
    for n in range(0, 7):
        for w in quadrant_excursions(n):
            nonuniq += st_map_check(w) not in (0, 1) if n else 0
            cnt += 1
    log(f"Thm 2.2: {cnt} quadrant excursions with n <= 6: n edges, red spanning tree, root dart = C^1 OK; "
        f"'unique root dart' of Thm 2.2(3) fails for {nonuniq} of them")
    log("SELFTEST PASSED")
    return True


if __name__ == "__main__":
    selftest(quick="--quick" in sys.argv)
