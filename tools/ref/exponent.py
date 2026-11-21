#!/usr/bin/env python3
"""Reference checks for Section 5 of Borga-Gwynne-Wang (arXiv:2609.22514v1): recursive relation of Busemann
increments (Lemma 5.1), the law identity (5.11)/(5.13) for f, g, and the functional equation (5.14)-(5.20).

Standard library only (``python3 -I tools/ref/exponent.py``).  Imports ``busemann.py`` and ``mullin.py`` from the
same directory; modifies neither.  Reference oracle, not part of the proof.

CONVENTIONS
  * B = Busemann function of busemann.py (B(0) = 0); B1 = Busemann function of the shifted walk w[1:].
  * f(x) = P[B(0)-B(-1) = x] = P[-B(-1) = x];  g(y) = P[B(1)-B(0) = y] = P[B(1) = y].
  * ``relation_residual(w)`` returns None if a prefix is too short, else (step, (B(-1),B(1)), predicted) with
    the prediction from Lemma 5.1 (5.3)-(5.6) applied to B1 (two-sided K = 2 on the shifted walk).
  * ``rhs_513(f, g, x, y)`` is the right-hand side of (5.13); ``lhs_513`` is 4 f(x) g(y).
  * ``F(f,t)``, ``G(g,s)`` characteristic functions; ``Rfun(f,g,t)`` is R(t) of (5.19) (note R uses only f(0),
    f(1) and g(y), y <= -1); ``func_eq_residual`` checks F(t)^2+(R(t)-2)F(t)+1 and G(t)^2-(R(t)+2)G(t)+1.
  * ``r_coeffs(f, g)`` = (r_1, r_3) from (5.33), with 6 r_3 + r_1 = sum_{y<=-1} g(y)(y - y^3).

API
  relation_residual(w) ; rhs_513 ; lhs_513 ; F ; G ; Rfun ; func_eq_residual ; r_coeffs ; selftest()
"""
from __future__ import annotations

import cmath
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import busemann as BU  # noqa: E402
import mullin as MU  # noqa: E402


def relation_residual(w):
    """Check Lemma 5.1 on the walk w (list of steps).  Returns None (prefix too short) or (step, got, pred)."""
    B, _ = BU.busemann(BU.Prefix(w), 1)
    B1, _ = BU.busemann(BU.Prefix(w[1:]), 2)
    if B is None or B1 is None:
        return None
    s = w[0]
    if s == (-1, 0):
        pred = (-1, B1[1] - 1)
    elif s == (0, -1):
        pred = (B1[-1], 0)
    elif s == (1, 0):
        c = min(B1[-1], 1)
        pred = (B1[-2] - c, B1[1] - c)
    else:
        c = min(B1[1] + 1, 0)
        pred = (B1[-1] - c, B1[2] - c)
    return s, (B[-1], B[1]), pred


def lhs_513(f, g, x, y):
    return 4 * f.get(x, 0.0) * g.get(y, 0.0)


def rhs_513(f, g, x, y):
    fg, gg = f.get, g.get
    r = (1 if x == 1 else 0) * gg(y + 1, 0.0) + fg(x, 0.0) * (1 if y == 0 else 0)
    r += fg(x, 0.0) * sum(fg(z, 0.0) * gg(y - z, 0.0) for z in (0, 1))
    r += gg(y + 1, 0.0) * sum(p * fg(x - z - 1, 0.0) for z, p in f.items() if z <= -1)
    r += gg(y + 1, 0.0) * sum(p * fg(x - z - 1, 0.0) for z, p in g.items() if z <= -1)
    r += fg(x, 0.0) * sum(p * gg(y - z, 0.0) for z, p in g.items() if z >= 0)
    return r


def F(f, t):
    return sum(p * cmath.exp(1j * t * x) for x, p in f.items())


G = F


def Rfun(f, g, t):
    c = lambda u: f.get(0, 0.0) + f.get(1, 0.0) * cmath.exp(1j * u)
    gm = lambda u: sum(p * cmath.exp(1j * u * y) for y, p in g.items() if y <= -1)
    e = cmath.exp(-1j * t)
    return e * c(0) - c(t) - e * gm(0) + gm(t) - 2 * e + 2


def func_eq_residual(f, g, t):
    """(|F^2+(R-2)F+1|, |G^2-(R+2)G+1|) at t; both vanish iff f,g satisfy (5.20) at t."""
    R, Ft, Gt = Rfun(f, g, t), F(f, t), G(g, t)
    return abs(Ft * Ft + (R - 2) * Ft + 1), abs(Gt * Gt - (R + 2) * Gt + 1)


def r_coeffs(f, g):
    r1 = -f.get(0, 0.0) - 2 * f.get(1, 0.0) + sum(p * (1 + y) for y, p in g.items() if y <= -1) + 2
    r3 = (f.get(0, 0.0) + 2 * f.get(1, 0.0) - sum(p * (1 + y ** 3) for y, p in g.items() if y <= -1) - 2) / 6
    return r1, r3


def selftest(verbose=True):
    rng = random.Random(11)
    # (a) Lemma 5.1 on random walks, all four cases
    seen, bad = {}, 0
    for _ in range(400):
        w = [rng.choice(MU.STEPS) for _ in range(3000)]
        r = relation_residual(w)
        if r is None:
            continue
        seen[r[0]] = seen.get(r[0], 0) + 1
        bad += r[1] != r[2]
    assert bad == 0 and len(seen) == 4, (bad, seen)
    # (b) generating-function bookkeeping: for ARBITRARY finitely supported f (<= 1) and g, the double sum of
    # (5.13)'s right-hand side times e^{itx+isy} equals the RHS of (5.14)
    f = {x: rng.random() for x in range(-4, 2)}
    g = {y: rng.random() for y in range(-4, 6)}
    t, s = 0.37, -0.81
    E = cmath.exp
    tot = sum(rhs_513(f, g, x, y) * E(1j * (t * x + s * y)) for x in range(-40, 40) for y in range(-40, 40))
    c = lambda u: f[0] + f[1] * E(1j * u)
    gm = lambda u: sum(p * E(1j * u * y) for y, p in g.items() if y <= -1)
    Ft, Gs = F(f, t), G(g, s)
    ref = (E(1j * (t - s)) * Gs + Ft + Ft * Gs * c(s) + E(1j * (t - s)) * Ft * Gs * (Ft - c(t))
           + E(1j * (t - s)) * Ft * Gs * gm(t) + Ft * Gs * (Gs - gm(s)))
    assert abs(tot - ref) < 1e-9, abs(tot - ref)
    # (c) r_1, r_3 formulas against a numerical Taylor expansion of R
    h = 1e-2
    R = lambda u: Rfun(f, g, u)
    r1, r3 = r_coeffs(f, g)
    assert abs(R(h).imag - (r1 * h + r3 * h ** 3)) < 5e-9 * 10 ** 2
    if verbose:
        print("exponent.py selftest PASSED; Lemma 5.1 cases seen:", seen)
    return True


if __name__ == "__main__":
    selftest()
