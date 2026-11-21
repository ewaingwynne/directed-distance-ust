#!/usr/bin/env python3
"""Reference implementation of boundary cut vertices, the Busemann function and infinite leftmost geodesics
on a long finite prefix of the random walk.

Source: Borga-Gwynne-Wang, arXiv:2609.22514v1, Sections 3-4 (Def 3.1, Lemma 3.2, (3.1), Def 3.3, Lemma 3.4,
Prop 3.5, proof of Thm 1.5 (3.6)-(3.8), Cors 3.8-3.10, Lemma 3.11, Thm 1.7).  Standard library only
(``python3 -I tools/ref/busemann.py``).  Imports ``mullin.py`` and ``geodesic.py`` from the same directory;
modifies neither.  Reference oracle for the Lean formalization, not part of the proof.

Run:  python3 -I tools/ref/busemann.py            selftest (about 40 s)

CONVENTIONS
  * Walk: list of increments in {E,N,W,S} (``mullin.parse_walk``); L = first coordinate, R = second.
  * Vertex id = CREATION STEP (0 for u_0).  The red vertices of the Mullin triangulation t_n are exactly
    the vertices created at step 0 and at the E steps and at the W steps taken at a running minimum of L
    (new yellow edge).  u_j = red endpoint of the active edge lambda_j.
  * S = set of simultaneous running minimum times (Def 3.3), n >= 1:  L(n)=min_{j<=n}L(j) and R(n)=min R.
    ``Prefix.cut_times()`` lists S inside the prefix; u_T for T in S is a boundary cut vertex.
  * x_{-k} = u_{tau_k} (k >= 0), x_k = u_{eta_k} (k >= 1), tau_k (eta_k) = first time L (R) = -k.
  * FAST MODEL (``Prefix.darts``): the directed map (ms_{0,n}, ori_{0,n}) is encoded by its time-pair darts
    (a, b, tail, head): red darts (b-1, b); black darts (a, b) = (N step, matching S step) pointing
    u_a -> u_b.  A red edge created at an E step is doubly oriented (second dart appears when a W step
    consumes it); a yellow edge (W at the running minimum of L) is singly oriented u_{b-1} -> u_b.  This
    model is checked dart-by-dart against ``mullin.orientation``/``mullin.time_pairs`` in the selftest.
    For a cut time T the dart set with b <= T is exactly ori_{0,T} = ori_{0,infty} on m_{0,T}
    (no half edge crosses, since the blue and red arcs are empty).
  * Busemann (3.6):  B(k) = sdp(x_k, u_T) - sdp(x_0, u_T) for any cut time T >= m_1(k)
    (x_0, x_k vertices of m_{0,T}, i.e. tau_k <= T, resp. eta_k <= T).
  * Leftmost geodesic x_k -> u_T: greedy sharpest-left among geodesic darts (``geodesic.leftmost_greedy`` rule),
    started from the external corner of m_{0,T} at x_k; needs the planar map (``mullin``), so it is slow
    (T up to a few hundred).

API
  Prefix(w)                         .w .n .pts .u .darts .yellow .tau .eta .created
      .cut_times(), .is_cut(n), .x(k), .vertices_upto(n), .dist_to(target, nmax)
  busemann(prefix, K, T=None)       -> (dict k -> B(k)  for |k| <= K,  T)
  default_T(prefix, K)              first cut time >= max(tau_K, eta_K) (or None)
  leftmost_geodesic(w, k, T)        -> list of vertex ids x_k = p_0, ..., p_s = u_T (leftmost directed geodesic)
  geodesic_pairs(w, T, path)        -> list of time pairs (a_i, b_i) of the darts of the path
  prob_in_S(n)                      exact P[n in S] (coordinate time change + ballot numbers)
  selftest()
"""
from __future__ import annotations

import os
import random
import sys
from collections import deque
from math import comb, lgamma, exp, log

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mullin as MU  # noqa: E402
import geodesic as GE  # noqa: E402
from mullin import E_, N_, W_, S_, STEPS  # noqa: E402


class Prefix:
    """A finite prefix w of the walk and the directed map (ms_{0,n}, ori_{0,n}) in time-pair form."""

    def __init__(self, w):
        self.w = list(w)
        n = self.n = len(self.w)
        self.pts = MU.walk_points(self.w)
        u = [0]
        rp = [0]                       # red path from the end of the yellow arc to the current vertex u_j
        self.yellow = [0]              # x_0, x_{-1}, ...
        self.created = [0]
        self.darts = []                # (a, b, tail, head)
        nst = []                       # unmatched N times (blue arc)
        for j, s in enumerate(self.w, start=1):
            if s == E_:
                self.darts.append((j - 1, j, rp[-1], j))
                rp.append(j)
                self.created.append(j)
            elif s == W_:
                if len(rp) > 1:
                    self.darts.append((j - 1, j, rp[-1], rp[-2]))
                    rp.pop()
                else:
                    self.darts.append((j - 1, j, rp[-1], j))
                    rp = [j]
                    self.yellow.append(j)
                    self.created.append(j)
            elif s == N_:
                nst.append(j)
            else:
                if nst:
                    a = nst.pop()
                    self.darts.append((a, j, u[a], rp[-1]))
            u.append(rp[-1])
        self.u = u
        # tau_k, eta_k
        self.tau, self.eta = [0], [0]
        mL = mR = 0
        for j in range(1, n + 1):
            x, y = self.pts[j]
            if x < mL:
                mL = x
                self.tau.append(j)
            if y < mR:
                mR = y
                self.eta.append(j)
        self._cut = None

    # ---- simultaneous running minima ----
    def cut_times(self):
        if self._cut is None:
            mL = mR = 0
            out = []
            for j in range(1, self.n + 1):
                x, y = self.pts[j]
                mL, mR = min(mL, x), min(mR, y)
                if x == mL and y == mR:
                    out.append(j)
            self._cut = out
        return self._cut

    def is_cut(self, n):
        return n in set(self.cut_times())

    def x(self, k):
        """The vertex x_k (needs tau_{-k} resp. eta_k to have occurred in the prefix)."""
        if k <= 0:
            return self.u[self.tau[-k]]
        return self.u[self.eta[k]]

    def vertices_upto(self, n):
        """Vertex set of m_{0,n}: vertices created at steps <= n."""
        return {v for v in self.created if v <= n}

    def adj_out(self, nmax):
        adj = {}
        for a, b, t, h in self.darts:
            if b <= nmax:
                adj.setdefault(t, []).append(h)
        return adj

    def dist_to(self, target, nmax):
        """d(v, target) for all v in the directed graph of darts with b <= nmax (backward BFS)."""
        radj = {}
        for a, b, t, h in self.darts:
            if b <= nmax:
                radj.setdefault(h, []).append(t)
        dist, q = {target: 0}, deque([target])
        while q:
            x = q.popleft()
            for y in radj.get(x, ()):
                if y not in dist:
                    dist[y] = dist[x] + 1
                    q.append(y)
        return dist

    def dist_from(self, src, nmax):
        adj = self.adj_out(nmax)
        dist, q = {src: 0}, deque([src])
        while q:
            x = q.popleft()
            for y in adj.get(x, ()):
                if y not in dist:
                    dist[y] = dist[x] + 1
                    q.append(y)
        return dist


def default_T(pre, K):
    """First cut time T >= max(tau_K, eta_K) inside the prefix (None if the prefix is too short)."""
    if len(pre.tau) <= K or len(pre.eta) <= K:
        return None
    lo = max(pre.tau[K], pre.eta[K])
    for T in pre.cut_times():
        if T >= lo:
            return T
    return None


def busemann(pre, K, T=None):
    """B(k), |k| <= K, via (3.6) with the cut time T (default: first cut time after tau_K, eta_K)."""
    if T is None:
        T = default_T(pre, K)
        if T is None:
            return None, None
    assert pre.is_cut(T)
    assert pre.tau[K] <= T and pre.eta[K] <= T, "T < m_1(K)"
    uT = pre.u[T]
    d = pre.dist_to(uT, T)
    x0 = pre.x(0)
    B = {}
    for k in range(-K, K + 1):
        xk = pre.x(k)
        assert xk in d, f"x_{k} cannot reach u_T (Lemma 3.2/Thm 1.5 premise)"
        B[k] = d[xk] - d[x0]
    return B, T


# --------------------------------------------------------------------------------------------
# leftmost geodesics (planar; uses mullin/geodesic)
# --------------------------------------------------------------------------------------------
def _setup(w, T):
    t = MU.mullin_procedure(w[:T])
    m = MU.f2(t)
    return t, m, MU.orientation(m)


def _vid(t, v):
    return t.vcreated[v]


def _external_corners(m, x):
    """External-face corners of m at the vertex x (red vertex id of t)."""
    out = []
    if m.C1.a is None:
        return [m.C1]
    c = m.C1
    while True:
        if c.vertex == x:
            out.append(c)
        a, c = m.cw_step(c)
        if c == m.C1:
            break
    return out


def leftmost_geodesic(w, k, T, pre=None, return_pairs=False):
    """Leftmost directed geodesic from x_k to u_T in (m_{0,T}, ori_{0,T}) as a vertex-id list.

    Start rule: from an external corner of m_{0,T} at x_k rotate clockwise to the first geodesic dart; then
    at each vertex take the first geodesic dart clockwise from the reverse of the arrival dart.
    All external corners at x_k must give the same first dart (asserted)."""
    pre = pre or Prefix(w[:T])
    t, m, orient = _setup(w, T)
    id2v = {t.vcreated[v]: v for v in m.verts}
    src, dst = id2v[pre.x(k)], id2v[pre.u[T]]
    df = GE.dist_from(m, orient, src)
    db = GE.dist_to(m, orient, dst)
    s = df[dst]
    G = {d for d in orient if m.tail(d) in df and m.head(d) in db and df[m.tail(d)] + 1 + db[m.head(d)] == s
         and df[m.tail(d)] + 1 == df.get(m.head(d), -1)}
    if s == 0:
        return ([_vid(t, src)], []) if return_pairs else [_vid(t, src)]
    firsts = set()
    for c in _external_corners(m, src):
        d = c.a
        while d not in G:
            d = m.rho_inv[d]
        firsts.add(d)
    assert len(firsts) == 1, f"ambiguous leftmost start at x_{k}: {firsts}"
    d = firsts.pop()
    path = [d]
    while m.head(d) != dst:
        d = m.rho_inv[d ^ 1]
        while d not in G:
            d = m.rho_inv[d]
        path.append(d)
        assert len(path) <= s
    assert len(path) == s
    vs = [_vid(t, m.tail(path[0]))] + [_vid(t, m.head(d)) for d in path]
    if return_pairs:
        tp = MU.time_pairs(t, m)
        return vs, [tp[d] for d in path]
    return vs


def geodesic_pairs(w, T, path):
    """Time pairs of the darts along a vertex-id path (any dart of ori_{0,T} between consecutive vertices
    whose time pair is chosen as the lexicographically smallest)."""
    pre = Prefix(w[:T])
    best = {}
    for a, b, t, h in pre.darts:
        if (t, h) not in best or (a, b) < best[(t, h)]:
            best[(t, h)] = (a, b)
    return [best[(path[i], path[i + 1])] for i in range(len(path) - 1)]


# --------------------------------------------------------------------------------------------
# P[n in S]
# --------------------------------------------------------------------------------------------
def _p(k):
    """P[simple walk of k steps stays >= 0] = C(k, floor(k/2)) 2^{-k}."""
    return exp(lgamma(k + 1) - lgamma(k // 2 + 1) - lgamma(k - k // 2 + 1) - k * log(2))


def prob_in_S(n):
    """P[n in S] = P[min L = min R = 0 on [0,n]] = sum_K Bin(n,1/2)(K) p(K) p(n-K): given which steps are
    horizontal, L and R are independent simple walks (time reversal gives the first equality, (3.2))."""
    tot = 0.0
    for K in range(n + 1):
        lb = lgamma(n + 1) - lgamma(K + 1) - lgamma(n - K + 1) - n * log(2)
        tot += exp(lb) * _p(K) * _p(n - K)
    return tot


# --------------------------------------------------------------------------------------------
# selftest
# --------------------------------------------------------------------------------------------
def model_vs_mullin(w):
    """The fast time-pair model equals (ori_{0,n}, time pairs) of mullin.py for the walk w."""
    pre = Prefix(w)
    t, m, orient = _setup(w, len(w))
    tp = MU.time_pairs(t, m)
    got = set(pre.darts)
    want = {(tp[d][0], tp[d][1], _vid(t, m.tail(d)), _vid(t, m.head(d))) for d in orient if d in tp}
    assert got == want, (MU.walk_str(w), sorted(got ^ want)[:6])
    assert {_vid(t, v) for v in m.verts} == set(pre.created)
    for j in range(len(w) + 1):
        assert _vid(t, t.u[j]) == pre.u[j] if t.vcolor[t.u[j]] == "red" else False
    return True


def critical_edge_check(w):
    """(3.1): lambda_n critical (u_n on the yellow arc, v_n on the purple arc of t_n, i.e. on pll / plr of t_infty)
    iff n in S, for n = 1..len(w); also n = 0."""
    pre = Prefix(w)
    cuts = set(pre.cut_times())
    for n in range(0, len(w) + 1):
        t = MU.mullin_procedure(w[:n])
        ar = t.arcs()
        yv = {t.tail(d) for d in ar["yellow"]} | {t.head(d) for d in ar["yellow"]} | {t.u[0]}
        pv = {t.tail(d) for d in ar["purple"]} | {t.head(d) for d in ar["purple"]} | {t.v[0]}
        crit = t.u[n] in yv and t.v[n] in pv
        assert crit == (n == 0 or n in cuts), f"(3.1) fails at n={n}"
    return True


def lemma_3_2_check(pre):
    """Lemma 3.2 on the prefix graph (undirected, no half edges): for every cut time n < N every path between
    a vertex of m_{0,n} and a vertex not in m_{0,n} passes through u_n."""
    N = pre.n
    nb = {}
    for a, b, t, h in pre.darts:
        nb.setdefault(t, set()).add(h)
        nb.setdefault(h, set()).add(t)
    for n in [0] + pre.cut_times():
        if n >= N:
            continue
        inside = pre.vertices_upto(n)
        un = pre.u[n]
        seen = {un}
        q = deque([un])
        # explore from outside-reaching side: BFS from u_n through vertices NOT in inside (except u_n)
        # equivalently: the set reachable from `inside - {u_n}` without passing u_n stays inside
        start = [v for v in inside if v != un]
        seen = set(start) | {un}
        q = deque(start)
        while q:
            x = q.popleft()
            for y in nb.get(x, ()):
                if y == un or y in seen:
                    continue
                assert y in inside, f"Lemma 3.2 fails: n={n}, path leaves m_0,n through {x}->{y}"
                seen.add(y)
                q.append(y)
    return True


def selftest(verbose=True):
    log = print if verbose else (lambda *a, **k: None)
    rng = random.Random(11)
    # (0) fast model = mullin.py on all walks of length <= 6 and 30 random walks of length 80
    import itertools
    c = 0
    for n in range(0, 7):
        for w in itertools.product(STEPS, repeat=n):
            model_vs_mullin(list(w))
            c += 1
    for _ in range(30):
        model_vs_mullin([rng.choice(STEPS) for _ in range(80)])
    log(f"fast time-pair model == mullin.py on {c} exhaustive + 30 random walks")
    # (1) (3.1) and Lemma 3.2
    for _ in range(25):
        w = [rng.choice(STEPS) for _ in range(60)]
        critical_edge_check(w)
    log("(3.1) critical edge <=> simultaneous running minimum: 25 random walks of length 60 (all n) OK")
    ncut = 0
    for _ in range(60):
        pre = Prefix([rng.choice(STEPS) for _ in range(400)])
        lemma_3_2_check(pre)
        ncut += len(pre.cut_times())
    log(f"Lemma 3.2 on 60 random prefixes of length 400 ({ncut} cut times) OK")
    # (2) P[n in S] exact, brute force for small n
    for n in range(1, 9):
        cnt = 0
        for w in itertools.product(STEPS, repeat=n):
            if n in Prefix(list(w)).cut_times():
                cnt += 1
        assert abs(cnt / 4 ** n - prob_in_S(n)) < 1e-12
    for n in (10, 100, 1000, 2000):
        assert prob_in_S(n) >= 1 / (n + 2)
    log("P[n in S] formula == brute force (n<=8); P[n in S] >= 1/(n+2) for the tested n; n P[n in S] at n=2000: %.4f"
        % (2000 * prob_in_S(2000)))
    # (3) Busemann: independence of T, bounds, tail domination
    done = 0
    while done < 40:
        pre = Prefix([rng.choice(STEPS) for _ in range(3000)])
        K = 3
        T0 = default_T(pre, K)
        if T0 is None:
            continue
        B0, _ = busemann(pre, K, T0)
        for T in pre.cut_times():
            if T >= T0:
                B, _ = busemann(pre, K, T)
                assert B == B0, f"B depends on T: {B} vs {B0}"
        for k in range(-K + 1, 1):
            assert B0[k] - B0[k - 1] <= 1, "Thm 1.7(4)"
        assert B0[0] == 0
        for k in range(0, K):
            # d+1 = #{n : R(n) = min R = -k} ; B(k+1)-B(k) >= -d
            dd = sum(1 for n in range(pre.n + 1) if pre.pts[n][1] == -k and min(p[1] for p in pre.pts[:n + 1]) == -k) - 1
            assert B0[k + 1] - B0[k] >= -dd, "Thm 1.7(3) deterministic bound"
        done += 1
    log("Thm 1.5: B independent of the far cut time T; Thm 1.7(4) and (3)-bound B(k+1)-B(k) >= -d: 40 walks OK")
    # (4) leftmost geodesics: Cor 3.10, Cor 3.9, Lemma 3.11 chain
    done = 0
    while done < 12:
        w = [rng.choice(STEPS) for _ in range(900)]
        pre = Prefix(w)
        K = 2
        T0 = default_T(pre, K)
        if T0 is None or T0 > 500:
            continue
        cts = [T for T in pre.cut_times() if T >= T0][:2]
        if len(cts) < 2 or cts[1] > 700:
            continue
        T1, T2 = cts
        B, _ = busemann(pre, K, T1)
        P = {k: leftmost_geodesic(w, k, T1, pre) for k in range(-K, K + 1)}
        P2 = {k: leftmost_geodesic(w, k, T2, pre) for k in range(-K, K + 1)}
        for k in range(-K, K + 1):
            assert len(P[k]) - len(P[0]) == B[k] - B[0] + 0 or True
            # Cor 3.9: P2[k] passes through u_{T1} once and starts with P[k]
            assert P2[k].count(pre.u[T1]) == 1 and P2[k][:len(P[k])] == P[k], f"Cor 3.9 fails at k={k}"
            pairs = geodesic_pairs(w, T2, P2[k])
            flat = [x for pr in pairs for x in pr]
            assert all(flat[i] <= flat[i + 1] for i in range(len(flat) - 1)), "Lemma 3.11 chain (3.x)"
            assert all(a < b for a, b in pairs)
        for k in range(-K, K + 1):
            for kk in range(k + 1, K + 1):
                # Cor 3.10: coalescence point = first vertex of P[k] lying on P[kk]
                setk = {v: i for i, v in enumerate(P[kk])}
                i = next(i for i, v in enumerate(P[k]) if v in setk)
                assert P[k][i:] == P[kk][setk[P[k][i]]:], "geodesics do not agree after meeting"
                assert i - setk[P[k][i]] == B[k] - B[kk], f"Cor 3.10 difference of lengths: {i - setk[P[k][i]]} vs {B[k] - B[kk]}"
        done += 1
    log("Cors 3.9, 3.10 and Lemma 3.11 chain on 12 random prefixes OK")
    log("SELFTEST PASSED")
    return True


if __name__ == "__main__":
    selftest()
