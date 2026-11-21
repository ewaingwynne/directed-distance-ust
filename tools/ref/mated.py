#!/usr/bin/env python3
"""Reference implementation of the discrete mated maps and meandric systems of Section 7.

Source: Borga-Gwynne-Wang, arXiv:2609.22514v1, Sections 6-7 (FUI discrete mated map, eqs. (7.4)-(7.6),
Prop 7.1, infinite meandric system (7.7), Prop 7.2, Thm 1.10).  STANDARD LIBRARY ONLY (no numpy);
run with ``python3 -I tools/ref/mated.py``.  It imports ``mullin.py`` from the same directory and
does not modify it.  This is a *reference oracle* for the Lean formalization, not part of the proof.

    python3 -I tools/ref/mated.py            selftest (about 1-2 minutes)
    python3 -I tools/ref/mated.py --quick    smaller ranges
    python3 -I tools/ref/mated.py --mc       Monte Carlo scaling tables (several minutes)

CONVENTIONS
  * A 2-D walk is a list of increments in {E,N,W,S} (as in mullin.py); L = first coordinate, R = second.
    A 1-D walk is a list of +1/-1.  Step j (1-based) goes from time j-1 to time j.  Vertex j* of the
    discrete mated map is the dual vertex of the triangle Delta_j; vertex j of a meandric system is the
    point j; windows [a,b] give the induced maps on the vertices a+1..b (they depend on the walk on [a,b]).
  * Adjacency (7.6): i<j adjacent iff L(i-1)=L(j)<min_{i<=k<=j-1}L(k)  or the same for R  or j-i=1.
    Multiplicity = number of the three conditions that hold (a red and a green edge may coincide, e.g.
    walk EW: Delta_1, Delta_2 share a red edge and a green edge).  Distances do not see multiplicity.
  * Orientation: every edge is directed from the smaller to the larger index.  So a directed path
    is an increasing sequence and sdp(i,j) for i<j is a DAG distance; sdp(i,j)=inf for i>j.
  * Fast Mullin map (``mullin_fast``): vertices u_0..u_n are read off a stack of red vertices, edges
    from time pairs: for every L-step j the dart u_{j-1}->u_j (E and W steps, so interior tree edges
    are doubly oriented, arc edges singly), and for every N/S pair (a,b) matched by (7.5) the black dart
    u_a->u_b.  It is validated against the literal construction of mullin.py in the selftest.

API
  mated_edges(w, lo=0, hi=None)            multiset of edges (i,j) of DM_{lo,hi} from the walk via (7.6) (stack form)
  mated_edges_bruteforce(w, lo, hi)        the same from the displayed inequalities (independent code)
  dual_edges_of_triangulation(t)           multiset of edges of the dual of t_{0,n} (mullin.Triangulation), external face removed
  ims_edges(a, b, lo, hi)                  induced open meandric system IMS_{lo,hi} from two 1-D walks via (7.7)
  dyck_to_matching(path), all_dyck(n), all_matchings(n), uniform_dyck(n, rng), uniform_meandric_edges(n, rng)
  sdp_from(n, edges, src), all_pairs_max_sdp(n, edges), start_end_sdp(n, edges)
  mullin_fast(w) -> (u, adj)               u[j] = id of u_j (0..n), adj = directed adjacency of (M_{0,n}, O_{0,n})
  degrees_fast(w)                          number of triangles of t_{0,n} at each red vertex
  selftest(quick)                          all checks of the audit S5
"""
from __future__ import annotations

import itertools
import math
import os
import random
import sys
from collections import deque, Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mullin as MU  # noqa: E402
from mullin import E_, N_, W_, S_, STEPS  # noqa: E402


# --------------------------------------------------------------------------------------------
# Walk helpers
# --------------------------------------------------------------------------------------------
def coords(w):
    """L(0..n), R(0..n) of a 2-D walk started at (0,0)."""
    L, R = [0], [0]
    for dx, dy in w:
        L.append(L[-1] + dx)
        R.append(R[-1] + dy)
    return L, R


def _match_pairs(steps, lo, hi):
    """Stack matching of +1 / -1 steps inside the window [lo,hi]: returns pairs (i,j), lo<i<j<=hi
    (step i is +1, step j is the first later -1 returning to the level L(i-1)), cf. (7.6)/(7.7)."""
    out, st = [], []
    for k in range(lo + 1, hi + 1):
        s = steps[k - 1]
        if s > 0:
            st.append(k)
        elif s < 0 and st:
            out.append((st.pop(), k))
    return out


def mated_edges(w, lo=0, hi=None):
    """Edge multiset (sorted list of (i,j), i<j) of the induced discrete mated map DM_{lo,hi}, eq. (7.6)."""
    hi = len(w) if hi is None else hi
    stepL = [x[0] for x in w]            # E=+1, W=-1, N/S=0 -> only +-1 act
    stepR = [x[1] for x in w]
    edges = [(k, k + 1) for k in range(lo + 1, hi)]
    edges += _match_pairs(stepL, lo, hi)
    edges += _match_pairs(stepR, lo, hi)
    return sorted(edges)


def mated_edges_bruteforce(w, lo=0, hi=None):
    """Literal (7.6): for all lo<i<j<=hi test L(i-1)=L(j)<min_{i<=k<=j-1}L(k) (or R, or j=i+1)."""
    hi = len(w) if hi is None else hi
    L, R = coords(w)
    out = []
    for i in range(lo + 1, hi + 1):
        for j in range(i + 1, hi + 1):
            mult = 0
            for X in (L, R):
                if X[i - 1] == X[j] < min(X[k] for k in range(i, j)):
                    mult += 1
            if j - i == 1:
                mult += 1
            out += [(i, j)] * mult
    return sorted(out)


def dual_edges_of_triangulation(t):
    """Edges of the dual of t_{0,n} without the external-face vertex: for every edge whose two sides are
    bounded triangles Delta_a, Delta_b (a<b) the pair (a,b); sorted multiset."""
    out = []
    for e in range(len(t.edges)):
        a, b = t.face[2 * e], t.face[2 * e + 1]
        if a >= 1 and b >= 1:
            out.append((min(a, b), max(a, b)))
    return sorted(out)


def ims_edges(a, b, lo=0, hi=None):
    """Induced open meandric system IMS_{lo,hi}: segments [k,k+1] and the arcs (7.7) of the upper walk a and
    the lower walk b (lists of +-1), on the points lo+1..hi.  Sorted multiset (i,j), i<j."""
    hi = len(a) if hi is None else hi
    edges = [(k, k + 1) for k in range(lo + 1, hi)]
    edges += _match_pairs(a, lo, hi)
    edges += _match_pairs(b, lo, hi)
    return sorted(edges)


# --------------------------------------------------------------------------------------------
# Dyck paths <-> arc diagrams, uniform meandric systems
# --------------------------------------------------------------------------------------------
def dyck_to_matching(path):
    """Dyck path (list of +-1, length 2n, nonneg, ends at 0) -> arc diagram on 1..2n via (7.7)."""
    n2 = len(path)
    pairs = _match_pairs(path, 0, n2)
    assert len(pairs) * 2 == n2, "not a Dyck path"
    return tuple(sorted(pairs))


def all_dyck(n):
    out = []

    def rec(p, h):
        if len(p) == 2 * n:
            if h == 0:
                out.append(list(p))
            return
        if h < 2 * n - len(p):
            p.append(1); rec(p, h + 1); p.pop()
        if h > 0:
            p.append(-1); rec(p, h - 1); p.pop()
    rec([], 0)
    return out


def all_matchings(n):
    """All non-crossing perfect matchings of {1..2n} (independent recursion)."""
    def rec(pts):
        if not pts:
            yield ()
            return
        a = pts[0]
        for k in range(1, len(pts), 2):
            for inner in rec(pts[1:k]):
                for outer in rec(pts[k + 1:]):
                    yield ((a, pts[k]),) + inner + outer
    return [tuple(sorted(m)) for m in rec(list(range(1, 2 * n + 1)))]


def uniform_dyck(n, rng):
    """Uniform Dyck path of length 2n by the cycle lemma (n up-steps, n+1 down-steps, uniform order)."""
    s = [1] * n + [-1] * (n + 1)
    rng.shuffle(s)
    S, m, p = 0, 0, 0
    for k, x in enumerate(s):
        S += x
        if S < m:                      # first strict new minimum: rotation point is after the FIRST minimum
            m, p = S, k + 1
    r = s[p:] + s[:p]
    S = 0
    for x in r[:-1]:
        S += x
        assert S >= 0
    assert r[-1] == -1
    return r[:-1]


def uniform_meandric_edges(n, rng):
    """Edge multiset of a uniform meandric system of size n (2n points): segments + the two arc diagrams."""
    a, b = uniform_dyck(n, rng), uniform_dyck(n, rng)
    return ims_edges(a, b, 0, 2 * n), a, b


# --------------------------------------------------------------------------------------------
# Directed distances on the DAG (all edges i->j, i<j)
# --------------------------------------------------------------------------------------------
INF = 10 ** 9


def _out_lists(n, edges):
    """Out-adjacency lists on vertices 1..n for edges (i,j), i<j (vertex 0 unused)."""
    out = [[] for _ in range(n + 2)]
    for i, j in edges:
        out[i].append(j)
    return out


def sdp_from(n, edges, src, out=None):
    """sdp(src, j) for j=src..n in the DAG (list indexed by j, INF if unreachable / j<src)."""
    out = _out_lists(n, edges) if out is None else out
    d = [INF] * (n + 2)
    d[src] = 0
    for i in range(src, n + 1):
        di = d[i]
        if di == INF:
            continue
        for j in out[i]:
            if d[j] > di + 1:
                d[j] = di + 1
    return d


def all_pairs_max_sdp(n, edges, sources=None):
    """max_{i<=j} sdp(i,j) (over the given sources only if `sources` is given)."""
    out = _out_lists(n, edges)
    best = 0
    for i in (range(1, n + 1) if sources is None else sources):
        d = sdp_from(n, edges, i, out)
        best = max(best, max(x for x in d[i:n + 1] if x < INF))
    return best


def start_end_sdp(n, edges):
    return sdp_from(n, edges, 1)[n]


# --------------------------------------------------------------------------------------------
# Fast model of the directed Mullin map (M_{0,n}, O_{0,n}) and of the vertex degrees of t_{0,n}
# --------------------------------------------------------------------------------------------
def mullin_fast(w):
    """u[j] (vertex id of u_j) and adjacency dict of the directed Mullin map from the walk (time pairs)."""
    nv = 1
    stack = [0]
    u = [0]
    darts = []
    bstack = []
    for j, (dx, dy) in enumerate(w, start=1):
        cur = stack[-1]
        if dx != 0:
            if dx == 1:                              # E: new red vertex, red edge u_{j-1}->u_j
                new = nv; nv += 1
                stack.append(new)
            elif len(stack) >= 2:                    # W (i): pop, red edge child->parent
                stack.pop()
                new = stack[-1]
            else:                                    # W (ii): yellow edge, red arc was empty
                new = nv; nv += 1
                stack[-1] = new
            darts.append((cur, new))
        elif dy == 1:                                # N: push a blue edge, remember u_a
            bstack.append(cur)
        elif bstack:                                 # S (i): black edge u_a -> u_b
            a = bstack.pop()
            darts.append((a, cur))
        u.append(stack[-1])
    adj = {}
    for a, b in darts:
        adj.setdefault(a, []).append(b)
    return u, adj, nv


def bfs(adj, src):
    d = {src: 0}
    q = deque([src])
    while q:
        x = q.popleft()
        for y in adj.get(x, ()):
            if y not in d:
                d[y] = d[x] + 1
                q.append(y)
    return d


def degrees_fast(w):
    """Number of triangles of t_{0,n} incident to each red vertex (vertex ids as in mullin_fast).
    Triangle Delta_j has red vertices u_{j-1}, u_j (L-steps; two vertices) or u_j = u_{j-1} (N/S steps)."""
    u, _, nv = mullin_fast(w)
    deg = [0] * nv
    for j in range(1, len(w) + 1):
        deg[u[j]] += 1
        if u[j - 1] != u[j]:
            deg[u[j - 1]] += 1
    return deg


def mullin_sdp_matrix_ok(w):
    """Compare mullin_fast with the literal directed Mullin map of mullin.py: all sdp(u_i,u_j)."""
    t = MU.mullin_procedure(w)
    m = MU.f2(t)
    orient = MU.orientation(m)
    u, adj, _ = mullin_fast(w)
    for i in range(len(w) + 1):
        d_lit = MU.sdp(m, orient, t.u[i])
        d_fast = bfs(adj, u[i])
        for j in range(len(w) + 1):
            a = d_lit.get(t.u[j])
            b = d_fast.get(u[j])
            if a != b:
                return False
    # vertex identification u_i = u_j agrees
    for i in range(len(w) + 1):
        for j in range(len(w) + 1):
            if (t.u[i] == t.u[j]) != (u[i] == u[j]):
                return False
    # degrees (number of triangles of t_{0,n} at each red vertex)
    degs = degrees_fast(w)
    lit = Counter()
    for tr in t.tris[1:]:
        for v in tr.verts:
            if t.vcolor[v] == "red":
                lit[v] += 1
    for j in range(len(w) + 1):
        if lit[t.u[j]] != degs[u[j]]:
            return False
    return True


# --------------------------------------------------------------------------------------------
# Checks
# --------------------------------------------------------------------------------------------
def check_dual_equals_76(w):
    t = MU.mullin_procedure(w)
    d = dual_edges_of_triangulation(t)
    a = mated_edges(w)
    b = mated_edges_bruteforce(w)
    assert d == a == b, (MU.walk_str(w), d, a, b)


def check_first_inequality(w):
    """(7.1) first inequality: sdp_DM(i*,j*) >= sdp_M(u_i,u_j) for 1<=i<j<=n; also the deterministic
    chain bound  sdp_DM(1*,n*) <= (D-1)(k+1)+k  with D = max red degree in t_{0,n}, k = sdp_M(u_0,u_n)."""
    n = len(w)
    u, adj, _ = mullin_fast(w)
    edges = mated_edges(w)
    out = _out_lists(n, edges)
    for i in range(1, n + 1):
        dDM = sdp_from(n, edges, i, out)
        dM = bfs(adj, u[i])
        for j in range(i + 1, n + 1):
            assert dDM[j] >= dM[u[j]], ("first inequality fails", MU.walk_str(w), i, j)
    if n >= 1:
        k = bfs(adj, u[0])[u[n]]
        D = max(degrees_fast(w))
        assert sdp_from(n, edges, 1, out)[n] <= (D - 1) * (k + 1) + k, ("chain bound", MU.walk_str(w))


def check_meandric_bijection(nmax=5):
    for n in range(1, nmax + 1):
        dy = all_dyck(n)
        ms = all_matchings(n)
        im = {dyck_to_matching(p) for p in dy}
        assert len(dy) == len(ms) == math.comb(2 * n, n) // (n + 1)
        assert im == set(ms), n
        # arcs of the induced open meandric system of a Dyck pair = the arc diagrams plus the segments
        for p, q in itertools.islice(itertools.product(dy, dy), 50):
            e = ims_edges(p, q, 0, 2 * n)
            exp = sorted([(k, k + 1) for k in range(1, 2 * n)] + list(dyck_to_matching(p)) + list(dyck_to_matching(q)))
            assert e == exp


def check_uniform_dyck(n=4, trials=28000, seed=1):
    rng = random.Random(seed)
    c = Counter(tuple(uniform_dyck(n, rng)) for _ in range(trials))
    k = len(all_dyck(n))
    assert len(c) == k
    exp = trials / k
    chi2 = sum((v - exp) ** 2 / exp for v in c.values())
    assert chi2 < 40, chi2     # 13 degrees of freedom: 99.9th percentile is 34.5
    return chi2


def check_class_bookkeeping(kmax=5):
    """Thm 6.1 setup: walks of length k are grouped by the unmarked map (M-bar,T,C1,C2); class size is
    N_L*N_R with N_L = 1 + L(k) - 2 min L, N_R likewise; sdp(u_0,u_k) is constant on classes; classes
    containing a walk with k in S (L(k)=min L, R(k)=min R) have N_L=1-L(k), N_R=1-R(k) <= k+1 <= 4k."""
    for k in range(1, kmax + 1):
        classes = {}
        for w in itertools.product(STEPS, repeat=k):
            w = list(w)
            m = MU.f2(MU.mullin_procedure(w))
            code = MU.unmarked_code(m)
            u, adj, _ = mullin_fast(w)
            d = bfs(adj, u[0])[u[k]]
            L, R = coords(w)
            NL, NR = 1 + L[-1] - 2 * min(L), 1 + R[-1] - 2 * min(R)
            inS = (L[-1] == min(L)) and (R[-1] == min(R))
            classes.setdefault(code, []).append((d, NL, NR, inS))
        for code, lst in classes.items():
            assert len({x[0] for x in lst}) == 1, "sdp(u_0,u_k) not constant on the class"
            assert len(lst) == lst[0][1] * lst[0][2] and all(x[1:3] == lst[0][1:3] for x in lst)
            assert sum(x[3] for x in lst) in (0, 1)       # the class has exactly one k-in-S member iff N_L,N_R are minimal
            if any(x[3] for x in lst):
                assert lst[0][1] <= k + 1 and lst[0][2] <= k + 1
            assert lst[0][1] <= 4 * k and lst[0][2] <= 4 * k
    return True


def check_submap_monotone(w, pairs=40, rng=None):
    """(6.15): sdp_{M_{0,n}}(u_i,u_j) <= sdp_{M_{i,j}}(u_i,u_j) (M_{i,j} built from the walk on [i,j] alone)."""
    rng = rng or random.Random(3)
    n = len(w)
    u, adj, _ = mullin_fast(w)
    for _ in range(pairs):
        i, j = sorted(rng.sample(range(0, n + 1), 2))
        v, adj2, _ = mullin_fast(w[i:j])
        a = bfs(adj, u[i]).get(u[j], INF)
        b = bfs(adj2, v[0]).get(v[j - i], INF)
        assert a <= b, (MU.walk_str(w), i, j, a, b)


def exponent_arithmetic():
    from fractions import Fraction as F
    assert F(8) > F(4) + F(11, 3)
    assert F(17, 4) > 4
    assert F(5) > F(17, 4) + F(2, 3)
    assert F(2) + F(5, 3) == F(11, 3)                      # C = (log n)^{5/3} in Thm 6.1
    assert F(5, 3) * F(3, 4) == F(5, 4)                    # C^{3/4} = (log n)^{5/4}
    assert F(4) + F(11, 3) < 8
    # exponent in Thm 6.1 union bound: n^2 pairs * k^3 = n^5 ; Thm 6.2: extra n^3 from P[E_n]
    assert 2 + 3 == 5 and 5 + 3 == 8
    # K_n = n/(log n)^2: K_n^{1/3} (log K_n)^{-17/4} ~ n^{1/3} (log n)^{-2/3-17/4} > n^{1/3}(log n)^{-5}
    assert F(2, 3) + F(17, 4) < 5
    return True


def counts_and_probabilities(nmax=60):
    """C_n C_{n+1} = (2n)!(2n+2)!/(n!(n+1)!^2(n+2)!), P[E_n] = C_nC_{n+1}/16^n, P[two Dyck] = (C_n/4^n)^2."""
    mn1 = mn2 = 10.0
    for n in range(1, nmax + 1):
        cn, cn1 = math.comb(2 * n, n) // (n + 1), math.comb(2 * n + 2, n + 1) // (n + 2)
        f = (math.factorial(2 * n) * math.factorial(2 * n + 2)) // (math.factorial(n) * math.factorial(n + 1) ** 2 * math.factorial(n + 2))
        assert f == cn * cn1
        mn1 = min(mn1, n ** 3 * cn * cn1 / 16 ** n)
        mn2 = min(mn2, n ** 3 * (cn / 4 ** n) ** 2)
    return mn1, mn2


def selftest(quick=False, verbose=True):
    log = print if verbose else (lambda *a, **k: None)
    top = 6 if quick else 8
    # (7.6) = dual adjacency of t_{0,n} = literal inequalities, all walks n <= top
    cnt = 0
    for n in range(0, top + 1):
        for w in itertools.product(STEPS, repeat=n):
            check_dual_equals_76(list(w))
            cnt += 1
    log(f"(7.6) = dual of t_(0,n) (external face removed) = brute-force inequalities, all {cnt} walks n <= {top}: OK")
    # fast Mullin map vs literal
    cnt = 0
    for n in range(0, 6 if quick else 7):
        for w in itertools.product(STEPS, repeat=n):
            assert mullin_sdp_matrix_ok(list(w)), MU.walk_str(w)
            cnt += 1
    rng = random.Random(7)
    for _ in range(25 if quick else 60):
        w = [rng.choice(STEPS) for _ in range(rng.randint(20, 60))]
        assert mullin_sdp_matrix_ok(w)
        cnt += 1
    log(f"mullin_fast (stack/time pairs) = literal directed Mullin map (identification of u_j, all sdp(u_i,u_j), degrees): {cnt} walks OK")
    # first inequality of (7.1) and the chain bound
    cnt = 0
    for n in range(1, 7):
        for w in itertools.product(STEPS, repeat=n):
            check_first_inequality(list(w))
            cnt += 1
    for _ in range(300 if quick else 1500):
        w = [rng.choice(STEPS) for _ in range(rng.randint(5, 120))]
        check_first_inequality(w)
        cnt += 1
    log(f"(7.1) first inequality and deterministic chain bound sdp_DM(1*,n*) <= (D-1)(k+1)+k: {cnt} walks OK")
    check_class_bookkeeping(4 if quick else 6)
    log("Thm 6.1 bookkeeping: classes of walks with the same (M-bar,T,C1,C2) have size N_L N_R, sdp(u_0,u_k) constant, N_L,N_R<=4k: OK")
    for _ in range(100 if quick else 400):
        check_submap_monotone([rng.choice(STEPS) for _ in range(rng.randint(10, 80))], rng=rng)
    log("(6.15) sdp_{M_{0,n}}(u_i,u_j) <= sdp_{M_{i,j}}(u_i,u_j) on random walks: OK")
    # dual of the FUI: induced maps depend only on walk increments in the window
    for _ in range(100):
        w = [rng.choice(STEPS) for _ in range(40)]
        lo, hi = sorted(rng.sample(range(0, 41), 2))
        assert mated_edges(w, lo, hi) == [(i + lo, j + lo) for i, j in mated_edges(w[lo:hi])] == mated_edges_bruteforce(w, lo, hi)
    log("induced maps DM_{i,j} depend on the walk on [i,j] only (shift invariance): OK")
    # meandric: Dyck <-> arc diagrams, uniform sampler
    check_meandric_bijection(4 if quick else 5)
    chi2 = check_uniform_dyck()
    log(f"Dyck paths <-> non-crossing matchings (n<=5, C_n counts), uniform_dyck chi2={chi2:.1f} (13 dof): OK")
    # R2: (L+R, L-R) independent simple walks; sqrt2*Z = 45-degree rotation of the pair
    c = Counter()
    for s in STEPS:
        c[(s[0] + s[1], s[0] - s[1])] += 1
    assert set(c) == {(1, 1), (1, -1), (-1, 1), (-1, -1)} and set(c.values()) == {1}
    log("(L+R, L-R) has the uniform law on {+-1}^2 (independent simple walks): OK")
    # exponent arithmetic and counts
    exponent_arithmetic()
    m1, m2 = counts_and_probabilities(40 if quick else 400)
    log(f"exponent arithmetic of Sec 7.3 OK; min_n n^3 P[E_n] = {m1:.4f} (limit 4/pi={4/math.pi:.4f}), "
        f"min_n n^3 P[both Dyck] = {m2:.4f} (limit 1/pi={1/math.pi:.4f}) -> c-bar > 0")
    log("SELFTEST PASSED")
    return True


# --------------------------------------------------------------------------------------------
# Monte Carlo (sanity checks of scaling, not proofs)
# --------------------------------------------------------------------------------------------
def random_walk2(n, rng):
    return [STEPS[rng.randrange(4)] for _ in range(n)]


def random_walk1(n, rng):
    return [1 if rng.random() < 0.5 else -1 for _ in range(n)]


def mc_scaling(ns, trials, nsrc=30, seed=11, log=print):
    """For each n: mean of sdp(1,n)/n^{1/3} and of max over sources (all, or nsrc random sources for large n)
    for the four models.  M_{0,n}: sdp(u_0,u_n) and max over sources u_i."""
    rng = random.Random(seed)
    log(f"{'n':>7} {'model':>6} {'mean sdp(start,end)/n^(1/3)':>30} {'mean max_src/n^(1/3)':>24}")
    for n in ns:
        s13 = n ** (1 / 3)
        acc = {k: [[], []] for k in ("M", "DM", "IMS", "MS")}
        for _ in range(trials):
            w = random_walk2(n, rng)
            u, adj, nv = mullin_fast(w)
            srcs = list(range(0, n + 1)) if n <= 400 else rng.sample(range(0, n + 1), nsrc)
            best = 0
            for i in srcs:
                d = bfs(adj, u[i])
                best = max(best, max(d[u[j]] for j in range(i, n + 1)))
            acc["M"][0].append(bfs(adj, u[0])[u[n]]); acc["M"][1].append(best)
            e = mated_edges(w)
            acc["DM"][0].append(start_end_sdp(n, e))
            ss = list(range(1, n + 1)) if n <= 400 else rng.sample(range(1, n + 1), nsrc)
            acc["DM"][1].append(all_pairs_max_sdp(n, e, ss))
            a, b = random_walk1(n, rng), random_walk1(n, rng)
            e = ims_edges(a, b)
            acc["IMS"][0].append(start_end_sdp(n, e))
            acc["IMS"][1].append(all_pairs_max_sdp(n, e, ss))
            if n % 2 == 0:
                e, _, _ = uniform_meandric_edges(n // 2, rng)
                acc["MS"][0].append(start_end_sdp(n, e))
                acc["MS"][1].append(all_pairs_max_sdp(n, e, ss))
        for k, (x, y) in acc.items():
            if x:
                log(f"{n:>7} {k:>6} {sum(x) / len(x) / s13:>30.3f} {sum(y) / len(y) / s13:>24.3f}")


def mc_degrees(ns, trials, seed=5, log=print):
    rng = random.Random(seed)
    log(f"{'n':>7} {'mean max deg':>13} {'mean maxdeg/log n':>18}")
    for n in ns:
        vals = [max(degrees_fast(random_walk2(n, rng))) for _ in range(trials)]
        log(f"{n:>7} {sum(vals) / len(vals):>13.2f} {sum(vals) / len(vals) / math.log(n):>18.3f}")


if __name__ == "__main__":
    if "--mc" in sys.argv:
        mc_degrees([10 ** 2, 10 ** 3, 10 ** 4, 10 ** 5], 40)
        mc_scaling([100, 400, 1600, 6400, 25600, 100000], 6)
    else:
        selftest(quick="--quick" in sys.argv)
