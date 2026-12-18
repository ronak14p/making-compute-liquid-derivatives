#!/usr/bin/env python3
"""Independent exact-rational test suite.

For every theorem of the Lean library ``LiquidComputeDerivatives`` this script evaluates
the statement on seeded, randomly drawn rational instances together with boundary,
counterexample-regime and tight-witness instances, in exact ``fractions.Fraction``
arithmetic.  Finite objects that a statement quantifies over (states, default sets, pure
strategy profiles) are enumerated; real-valued quantifiers (quotes, margins, positions,
benefit levels) are sampled on finite candidate grids that contain the analytically
critical points.  The suite is a regression test of instances.  It is not a proof and not
an exhaustive search: the proofs are the Lean theorems.

Every tested quantity is a ``Fraction`` and every random draw is an integer draw
(``randint`` / ``randrange`` / ``choice`` / ``sample``), so no floating-point value enters
any instance, branch selection or comparison.  The section names are the Lean theorem
names; ``main`` checks that they coincide with the theorems declared in the Lean sources.

Run:  python3 verify.py        (exit code 0 iff every check passes)
"""
import itertools
import os
import random
import re
import sys
from collections import OrderedDict
from fractions import Fraction as Fr

random.seed(20261217)
COUNTS = OrderedDict()
FAILS = []
_current = [None]


def section(name):
    _current[0] = name
    COUNTS.setdefault(name, 0)


def check(cond, detail=""):
    COUNTS[_current[0]] += 1
    if not cond:
        FAILS.append((_current[0], detail))


def rq(lo, hi, den=12):
    """Random rational in [lo, hi] with denominator dividing `den`."""
    return Fr(random.randint(int(lo * den), int(hi * den)), den)


def rpos(lo=Fr(1, 12), hi=10, den=12):
    return Fr(random.randint(max(1, int(lo * den)), int(hi * den)), den)


def rmix(n, zeros=False):
    raw = [random.randint(0 if zeros else 1, 6) for _ in range(n)]
    if sum(raw) == 0:
        raw[random.randrange(n)] = 1
    tot = sum(raw)
    return [Fr(x, tot) for x in raw]


def pos(x):
    return x if x > 0 else Fr(0)


def subsets(n, maxsize=None):
    for r in range(0, (n if maxsize is None else min(n, maxsize)) + 1):
        for comb in itertools.combinations(range(n), r):
            yield comb


# ---------------------------------------------------------------------------------------
# Module 1: Fungibility
# ---------------------------------------------------------------------------------------
def unit_cost(p, c, f):
    return [p[i] / c[i] + f[i] for i in range(len(p))]


def is_ctd(d, i):
    return all(d[i] <= dj for dj in d)


def mix_cost(d, w):
    return sum(wi * di for wi, di in zip(w, d))


def m1():
    section("exists_isCTD")
    for _ in range(80):
        n = random.randint(1, 6)
        d = unit_cost([rpos() for _ in range(n)], [rpos() for _ in range(n)],
                      [rq(0, 2) for _ in range(n)])
        check(any(is_ctd(d, i) for i in range(n)))

    section("mixCost_ge_of_isCTD")
    for _ in range(120):
        n = random.randint(1, 6)
        d = [rq(0, 9) for _ in range(n)]
        w = rmix(n, zeros=True)
        k = min(range(n), key=lambda i: d[i])
        check(is_ctd(d, k) and d[k] <= mix_cost(d, w))

    section("mixCost_eq_iff_support_isCTD")
    for _ in range(160):
        n = random.randint(1, 6)
        d = [Fr(random.randint(1, 3)) for _ in range(n)]       # many ties
        w = rmix(n, zeros=True)
        k = min(range(n), key=lambda i: d[i])
        lhs = mix_cost(d, w) == d[k]
        rhs = all(is_ctd(d, i) for i in range(n) if w[i] > 0)
        check(lhs == rhs)

    section("expiry_noArb_iff")
    for _ in range(120):
        n = random.randint(1, 5)
        d = [rq(1, 6, 4) for _ in range(n)]
        k = min(range(n), key=lambda i: d[i])
        for F in [d[k], random.choice(d), rq(0, 7, 4), d[k] + Fr(1, 4), d[k] - Fr(1, 4)]:
            no_short_arb = all(F <= di for di in d)      # sell future, buy & deliver grade i
            no_long_arb = any(di <= F for di in d)       # short picks the grade delivered
            check((no_short_arb and no_long_arb) == (F == d[k]))

    section("ctdCost_anti")
    for _ in range(120):
        n = random.randint(2, 7)
        d = [rq(0, 9) for _ in range(n)]
        T = random.sample(range(n), random.randint(1, n))
        S = random.sample(T, random.randint(1, len(T)))
        check(min(d[i] for i in T) <= min(d[i] for i in S))

    section("ctdCost_insert_lt_iff")
    for _ in range(160):
        n = random.randint(2, 7)
        d = [Fr(random.randint(1, 5)) for _ in range(n)]
        S = random.sample(range(n), random.randint(1, n))
        a = random.randrange(n)
        new = min(d[i] for i in set(S) | {a})
        old = min(d[i] for i in S)
        check((new < old) == (d[a] < old))

    section("deliveryOption_zero_iff")
    for _ in range(120):
        n = random.randint(1, 6)
        d = [Fr(random.randint(1, 4)) for _ in range(n)]
        k = min(range(n), key=lambda i: d[i])
        for j in range(n):
            check(d[j] - d[k] >= 0 and ((d[j] - d[k] == 0) == is_ctd(d, j)))

    section("calibration_iff")
    for t in range(150):
        n = random.randint(2, 5)
        theta = [rpos() for _ in range(n)]
        if t % 3 == 0:                                   # calibrated, uniform friction
            r = rpos()
            c = [th / r for th in theta]
            f = [rq(0, 2)] * n
        elif t % 3 == 1:                                 # calibrated, non-uniform friction
            r = rpos()
            c = [th / r for th in theta]
            f = [rq(0, 2) for _ in range(n)]
        else:
            c = [rpos() for _ in range(n)]
            f = [rq(0, 2) for _ in range(n)]
        cond = all(theta[i] / c[i] == theta[j] / c[j] and f[i] == f[j]
                   for i in range(n) for j in range(n))
        svals = [Fr(1), Fr(2), rpos(), rpos(), rpos()]
        flat = all(len(set(unit_cost([th * s for th in theta], c, f))) == 1 for s in svals)
        check(flat == cond)

    section("gresham_ctd")
    for _ in range(120):
        n = random.randint(2, 5)
        theta = [rpos() for _ in range(n)]
        c = [rpos() for _ in range(n)]
        f0 = rq(0, 2)
        s = rpos()
        d = unit_cost([th * s for th in theta], c, [f0] * n)
        rho = [theta[i] / c[i] for i in range(n)]
        for i in range(n):
            check(is_ctd(d, i) == all(rho[i] <= rj for rj in rho))
        j, k = random.randrange(n), random.randrange(n)
        check(d[j] - d[k] == s * (rho[j] - rho[k]))

    section("exact_hedge_ratio_iff")
    for _ in range(120):
        thj, thk, cj, ck = rpos(), rpos(), rpos(), rpos()
        hstar = thj * ck / thk
        svals = [Fr(1), rpos(), rpos()]
        check(all(thj * s - hstar * (thk * s / ck) == 0 for s in svals))
        h = hstar + rq(-2, 2)
        zero = all(thj * s - h * (thk * s / ck) == 0 for s in svals)
        check(zero == (h == hstar))
        naive_zero = all(thj * s - cj * (thk * s / ck) == 0 for s in svals)
        check(naive_zero == (thj / cj == thk / ck))
        s = rpos()
        check(thj * s - cj * (thk * s / ck) == cj * s * (thj / cj - thk / ck))

    section("basis_bound_calibrated")
    for _ in range(120):
        n = random.randint(1, 6)
        e = rq(0, 3)
        s = rq(4, 9)
        eps = [rq(-1, 1) * e for _ in range(n)]
        d = [s + x for x in eps]
        k = min(range(n), key=lambda i: d[i])
        w = rmix(n, zeros=True)
        idx = mix_cost(d, w)
        j = random.randrange(n)
        check(0 <= d[j] - d[k] <= 2 * e)
        check(abs(idx - s) <= e)
        check(0 <= idx - d[k] <= 2 * e)

    section("basis_bound_tight")
    for _ in range(60):
        e = rq(0, 5)
        s = rq(1, 9)
        eps = {True: e, False: -e}
        d = [s + eps[False], s + eps[True]]
        check(all(abs(x) <= e for x in eps.values()) and is_ctd(d, 0) and d[1] - d[0] == 2 * e)

    section("basis_decomposition_bound")
    for _ in range(150):
        n = random.randint(1, 6)
        rho = [rpos(Fr(1, 2), 3) for _ in range(n)]
        s = rq(2, 9)
        e = rq(0, 1) * s
        eps = [rq(-1, 1) * e for _ in range(n)]
        d = [rho[i] * (s + eps[i]) for i in range(n)]
        k = min(range(n), key=lambda i: d[i])
        m = min(range(n), key=lambda i: rho[i])
        j = random.randrange(n)
        basis = d[j] - d[k]
        check(0 <= basis <= (rho[j] - rho[m]) * s + (rho[j] + rho[m]) * e)

    section("ctd_switch_at_reference")
    for _ in range(100):
        ri = rpos()
        rj = ri + rpos()
        s0 = rq(1, 6)
        fj = rq(0, 2)
        fi = rj * s0 + fj - ri * s0
        for s in [s0, s0 + rpos(), s0 - rpos(), rq(-3, 9)]:
            di, dj = ri * s + fi, rj * s + fj
            check((di < dj) == (s0 < s) and (dj < di) == (s < s0))


# ---------------------------------------------------------------------------------------
# Module 2: Non-storable pricing
# ---------------------------------------------------------------------------------------
def spot(a, b, K, m):
    return max(m, a - b * K)


def rdist(n):
    return rmix(n, zeros=True)


def m2():
    section("carry_bound_vacuous_iff")
    for _ in range(120):
        delta, S0, R, F = rpos(Fr(1, 12), 1), rpos(), rpos(1, 2), rq(0, 40)
        check(((delta * F - S0 * R) > 0) == (S0 * R / delta < F))
        Fb = S0 * R / delta                               # boundary: zero profit
        check(delta * Fb - S0 * R == 0)
        # the bound is one-sided: no forward price at or below it gives a carry profit,
        # however deep the backwardation
        check(all(delta * (t * Fb) - S0 * R <= 0 for t in [Fr(0), Fr(1, 10 ** 6), rq(0, 1)]))
    for _ in range(100):
        S0, R = rpos(), rpos(1, 2)
        delta = rq(0, 1)
        if delta > 0:
            F = (S0 * R + 1) / delta
            check(delta * F - S0 * R == 1)                # carry strictly profitable
        else:
            check(all(delta * F - S0 * R < 0 for F in [rq(0, 10 ** 6) for _ in range(5)]))
        check(all(Fr(0) * F - S0 * R <= 0 for F in [Fr(10 ** 9), rq(0, 99)]))

    section("forward_corridor")
    for _ in range(120):
        n = random.randint(1, 6)
        m = rq(0, 3)
        v = m + rq(0, 6)
        S = [m + rq(0, 1) * (v - m) for _ in range(n)]
        pi = rdist(n)
        F = mix_cost(S, pi)
        check(m <= F <= v)

    section("forward_noArb_iff")
    for _ in range(140):
        n = random.randint(2, 5)
        m = rq(0, 3)
        v = m + rpos()
        S = [m, v] + [m + rq(0, 1) * (v - m) for _ in range(n - 2)]
        for F in [m, v, m + rq(0, 1) * (v - m), m - rpos(), v + rpos()]:
            arb = False
            for a in (Fr(1), Fr(-1), rpos(), -rpos()):   # payoff sign depends only on sign(a)
                pay = [a * (x - F) for x in S]
                if all(p >= 0 for p in pay) and any(p > 0 for p in pay):
                    arb = True
            check((not arb) == (m < F < v))
    # regime m = v (hypothesis m < v dropped): the spot is deterministic, F = m admits no
    # arbitrage although the strict corridor is empty, so the strict hypothesis is needed
    for _ in range(40):
        m = rq(0, 3)
        S = [m] * random.randint(1, 4)
        arb = any(all(a * (x - m) >= 0 for x in S) and any(a * (x - m) > 0 for x in S)
                  for a in (Fr(1), Fr(-1), rpos(), -rpos()))
        check(not arb)

    section("forward_corridor_exact")
    for _ in range(120):
        m = rq(0, 3)
        v = m + rpos()
        F = m + rq(-1, 2, 24) * (v - m)
        q = (F - m) / (v - m)
        check(F == (1 - q) * m + q * v)
        check((m < F < v) == (0 < q < 1))
        # endpoint prices are expectations of degenerate laws (weak pricing) ...
        check(1 * m + 0 * v == m and 0 * m + 1 * v == v)
        # ... yet each is an arbitrage as soon as the other endpoint state is possible
        check(all(1 * (x - m) >= 0 for x in (m, v)) and 1 * (v - m) > 0)
        check(all(-1 * (x - v) >= 0 for x in (m, v)) and -1 * (m - v) > 0)

    section("call_superhedge")
    for _ in range(150):
        m = rq(0, 3)
        v = m + rpos()
        X = m + rq(0, 1) * (v - m)
        S = m + rq(0, 1) * (v - m)
        check(pos(S - X) <= (v - X) / (v - m) * (S - m))
        for Sx in (m, v):                                 # hedge is exact at both endpoints
            check(pos(Sx - X) == (v - X) / (v - m) * (Sx - m))

    section("call_outside_corridor_arbitrage")
    for _ in range(120):
        m = rq(0, 3)
        v = m + rpos()
        X = m + rq(0, 1) * (v - m)
        F = m + rq(0, 1) * (v - m)
        U = (v - X) * (F - m) / (v - m)
        C = U + rpos()
        grid = [m, v, X, F] + [m + rq(0, 1) * (v - m) for _ in range(4)]
        check(all(C - pos(S - X) + (v - X) / (v - m) * (S - F) > 0 for S in grid))
        check(min(C - pos(S - X) + (v - X) / (v - m) * (S - F) for S in grid) >= C - U)
        C2 = -rpos()
        check(all(pos(S - X) - C2 > 0 for S in grid + [rq(-9, 99)]))
        C3 = (F - X) - rpos()
        check(all(pos(S - X) - C3 - (S - F) > 0 for S in grid + [rq(-9, 99)]))

    section("call_corridor")
    for _ in range(150):
        n = random.randint(1, 6)
        m = rq(0, 3)
        v = m + rpos()
        X = m + rq(0, 1) * (v - m)
        S = [m + rq(0, 1) * (v - m) for _ in range(n)]
        pi = rdist(n)
        F = mix_cost(S, pi)
        C = mix_cost([pos(x - X) for x in S], pi)
        check(pos(F - X) <= C <= (v - X) * (F - m) / (v - m))

    section("call_corridor_attained")
    for _ in range(150):
        m = rq(0, 3)
        v = m + rpos()
        X = m + rq(0, 1) * (v - m)
        F = m + rq(0, 1) * (v - m)
        L, U = pos(F - X), (v - X) * (F - m) / (v - m)
        check(L <= U)
        t = rq(0, 1, 24)
        C = L + t * (U - L)
        a, b, c = t * (v - F) / (v - m), 1 - t, t * (F - m) / (v - m)
        check(a >= 0 and b >= 0 and c >= 0 and a + b + c == 1)
        check(a * m + b * F + c * v == F)
        check(a * pos(m - X) + b * pos(F - X) + c * pos(v - X) == C)
        # outside the closed corridor the bounds cross, so F in [m, v] is needed
        Xin = m + Fr(random.randint(1, 23), 24) * (v - m)
        Fout = v + rpos()
        check(pos(Fout - Xin) > (v - Xin) * (Fout - m) / (v - m))

    section("put_corridor")
    for _ in range(150):
        n = random.randint(1, 6)
        m = rq(0, 3)
        v = m + rpos()
        X = m + rq(0, 1) * (v - m)
        S = [m + rq(0, 1) * (v - m) for _ in range(n)]
        pi = rdist(n)
        F = mix_cost(S, pi)
        C = mix_cost([pos(x - X) for x in S], pi)
        P = mix_cost([pos(X - x) for x in S], pi)
        check(C - P == F - X)
        check(pos(X - F) <= P <= (X - m) * (v - F) / (v - m))

    section("spot_clearing_eq")
    for _ in range(120):
        b, K, m = rpos(), rpos(), rq(0, 4)
        a = rq(0, 30)

        def clears(Q):
            P = a - b * Q
            return (Q == K and m <= P) or (Q < K and P == m)

        Qstar = K if a - b * K >= m else (a - m) / b
        Pstar = a - b * Qstar
        check(clears(Qstar) and Pstar == spot(a, b, K, m))
        check((not (m < Pstar)) or Qstar == K)
        for Q in [K, (a - m) / b, rq(-2, 12), K - rpos(), rq(0, 1) * K]:
            if clears(Q):
                check(a - b * Q == spot(a, b, K, m))
        # compatibility of the linear scarcity model with a price cap vbar >= m:
        # the clearing price respects the cap iff the demand intercept is at most b K + vbar
        vbar = m + rq(0, 8)
        a2 = random.choice([b * K + vbar, rq(0, 60)])
        check((spot(a2, b, K, m) <= vbar) == (a2 <= b * K + vbar))

    section("scarcity_premium_is_capacity_call")
    for _ in range(120):
        n = random.randint(1, 6)
        b, K, m = rpos(), rpos(), rq(0, 4)
        a = [rq(0, 40) for _ in range(n)]
        pi = rdist(n)
        F = mix_cost([spot(x, b, K, m) for x in a], pi)
        call = mix_cost([pos(x - (b * K + m)) for x in a], pi)
        check(F - m == call)

    section("forward_capacity_sandwich")
    for _ in range(150):
        n = random.randint(1, 6)
        b, K, m, D = rpos(), rpos(), rq(0, 4), rq(0, 5)
        a = [rq(0, 60) for _ in range(n)]
        pi = rdist(n)
        F0 = mix_cost([spot(x, b, K, m) for x in a], pi)
        F1 = mix_cost([spot(x, b, K + D, m) for x in a], pi)
        q0 = sum(p for p, x in zip(pi, a) if spot(x, b, K, m) > m)
        q1 = sum(p for p, x in zip(pi, a) if spot(x, b, K + D, m) > m)
        check(b * D * q1 <= F0 - F1 <= b * D * q0)

    section("scarcity_premium_le")
    for _ in range(120):
        n = random.randint(1, 6)
        m = rq(0, 3)
        v = m + rpos()
        S = [m + random.choice([Fr(0), Fr(1), rq(0, 1)]) * (v - m) for _ in range(n)]
        pi = rdist(n)
        q = sum(p for p, x in zip(pi, S) if x > m)
        check(mix_cost(S, pi) - m <= q * (v - m))

    section("backwardation_bound")
    for _ in range(140):
        m = rpos()
        v = m + rq(0, 6)
        S0 = m + random.choice([Fr(0), Fr(1), rq(0, 1)]) * (v - m)
        F = m + random.choice([Fr(0), Fr(1), rq(0, 1)]) * (v - m)
        check(m / v <= F / S0 <= v / m)
        check((F / S0 == m / v) == (F == m and S0 == v))

    section("physical_cash_parity_corridor")
    for _ in range(140):
        kl, ks = rq(0, 2), rq(0, 2)
        Fc = rq(1, 9)
        Fp = Fc + rq(-3, 3)
        grid = [Fr(0), rq(0, 20), rq(0, 20)]
        no_arb = all((S - kl - Fp) + (Fc - S) <= 0 and (Fp - S - ks) + (S - Fc) <= 0
                     for S in grid)
        check(no_arb == (-kl <= Fp - Fc <= ks))
        no_arb0 = all((S - Fp) + (Fc - S) <= 0 and (Fp - S) + (S - Fc) <= 0 for S in grid)
        check(no_arb0 == (Fp == Fc))

    section("calendar_decoupling")
    for _ in range(120):
        m = rq(0, 3)
        v = m + rpos()
        F1 = m + rq(0, 1) * (v - m)
        F2 = m + rq(0, 1) * (v - m)
        q1, q2 = (F1 - m) / (v - m), (F2 - m) / (v - m)
        pi = {(b1, b2): (q1 if b1 else 1 - q1) * (q2 if b2 else 1 - q2)
              for b1 in (False, True) for b2 in (False, True)}
        check(all(p >= 0 for p in pi.values()) and sum(pi.values()) == 1)
        check(sum(p * (v if w[0] else m) for w, p in pi.items()) == F1)
        check(sum(p * (v if w[1] else m) for w, p in pi.items()) == F2)


# ---------------------------------------------------------------------------------------
# Module 3: Clearing
# ---------------------------------------------------------------------------------------
def uncovered(e, m, g):
    return pos(e - m - g)


def waterfall(e, m, g, k, G):
    """Sequential absorption of the loss `e` layer by layer (independent of the formulas)."""
    left = e
    layers = []
    for cap in (m, g, k, G):
        take = min(left, cap) if left > 0 else Fr(0)
        layers.append(take)
        left -= take
    layers.append(left)
    return layers


def others(profile, i):
    return sum(1 for j, x in enumerate(profile) if j != i and x)


def payoff(profile, i, S0, eta, F, P):
    """Actual (un-normalised) payoff: deliver earns F; default earns the spot minus penalty."""
    if profile[i]:
        return S0 + eta * others(profile, i) - P
    return F


def is_nash(profile, S0, eta, F, P):
    n = len(profile)
    for i in range(n):
        dev = list(profile)
        dev[i] = not dev[i]
        if payoff(dev, i, S0, eta, F, P) > payoff(profile, i, S0, eta, F, P):
            return False
    return True


def m3():
    section("waterfall_conservation")
    for _ in range(160):
        e, m, g, k, G = rq(0, 20), rq(0, 6), rq(0, 4), rq(0, 4), rq(0, 6)
        u = uncovered(e, m, g)
        formula = [min(e, m), min(pos(e - m), g), min(u, k), min(pos(u - k), G),
                   pos(u - k - G)]
        check(sum(formula) == e)
        check(formula == waterfall(e, m, g, k, G))

    section("waterfall_seniority")
    for _ in range(160):
        e, m, g, k, G = rq(0, 20), rq(0, 6), rq(0, 4), rq(0, 4), rq(0, 6)
        L = waterfall(e, m, g, k, G)
        if L[3] > 0:
            check(L[0] == m and L[1] == g and L[2] == k)
        if L[4] > 0:
            check(L[3] == G)

    section("zero_contagion_all_iff")
    for _ in range(90):
        n = random.randint(1, 5)
        e = [rq(0, 9) for _ in range(n)]
        m = [rq(0, 6) for _ in range(n)]
        g = [rq(0, 3) for _ in range(n)]
        tot = sum(uncovered(e[i], m[i], g[i]) for i in range(n))
        for k in (tot, tot - Fr(1, 12), rq(0, 12)):
            allsafe = all(sum(uncovered(e[i], m[i], g[i]) for i in D) <= k
                          for D in subsets(n))
            check(allsafe == (tot <= k))

    section("defaulter_pays_iff")
    for _ in range(120):
        n = random.randint(1, 4)
        x = [rq(-5, 5) for _ in range(n)]
        m = [rq(0, 8) for _ in range(n)]
        g = [rq(0, 4) for _ in range(n)]
        sg = rq(0, 3)
        grid = [sg, -sg, Fr(0)] + [rq(-1, 1) * sg for _ in range(4)]
        lhs = all(uncovered(-x[i] * D, m[i], g[i]) == 0 for D in grid for i in range(n))
        rhs = all(abs(x[i]) * sg <= m[i] + g[i] for i in range(n))
        check(lhs == rhs)

    section("cover_d_zero_contagion_iff")
    for _ in range(130):
        n = random.randint(1, 5)
        d = random.randint(1, n)
        e, m, g, k = rq(0, 9), rq(0, 6), rq(0, 3), rq(0, 6)
        if random.randrange(10) < 3:                          # exact boundary instance
            k = d * uncovered(e, m, g)
        u = uncovered(e, m, g)
        lhs = all(len(D) * u <= k for D in subsets(n, d))
        check(lhs == (e - k / d <= m + g))

    section("cover_d_solvency_iff")
    for _ in range(130):
        n = random.randint(1, 5)
        d = random.randint(0, n)
        e, m, g, k = rq(0, 12), rq(0, 6), rq(0, 3), rq(0, 4)
        if random.randrange(10) < 3:                          # exact boundary instance
            g = pos(d * (e - m) - k) / n
        u = uncovered(e, m, g)
        lhs = all(len(D) * u <= k + (n - len(D)) * g for D in subsets(n, d))
        check(lhs == (d * (e - m) - k <= n * g))

    section("survivor_loss_le_contribution")
    for _ in range(120):
        n = random.randint(1, 6)
        g = [rq(0, 4) for _ in range(n)]
        if sum(g) == 0:
            g[0] = Fr(1)
        H = rq(0, 2) * sum(g)
        G = sum(g)
        alloc = [min(H, G) * (gj / G) for gj in g]
        check(all(a <= gj for a, gj in zip(alloc, g)))
        check(sum(alloc) == min(H, G))

    section("wrongway_margin_iff")
    for _ in range(140):
        w, beta = rq(0, 1), rq(0, 1, 13)
        e = rpos()
        N = rq(0, 30)
        if w * beta >= 1:
            continue
        req = e / (1 - w * beta)
        check((e <= N * (1 - w * beta)) == (req <= N))
        check(e <= req * (1 - w * beta))                   # the requirement itself covers
        if w * beta > 0:
            check(e < req)
        else:
            check(e == req)

    section("wrongway_spiral")
    for t in range(140):
        x, gam = rpos(), rq(0, 2)
        w = Fr(1) if t % 4 == 0 else rq(0, 1)
        sg = random.choice([rpos(Fr(1, 12), 3), (1 / gam if gam > 0 else rpos())])
        loss = min(gam * sg, Fr(1))                        # collateral loss rate, capped at 100%
        keep = 1 - w * loss
        cands = [Fr(0), Fr(10 ** 12), rq(0, 10 ** 6)] + ([x * sg / keep] if keep > 0 else [])
        exists = any(N >= 0 and x * sg <= N * keep for N in cands)
        check(exists == (w < 1 or gam * sg < 1))
        if w < 1:                                          # uniform cover for every stress level
            check(x * sg <= x * sg / (1 - w) * keep)
        # amplification is strictly increasing in the stress level below the cap
        if w * gam > 0:
            top = min(1 / gam, 1 / (w * gam))
            s2 = Fr(random.randint(2, 24), 24) * top
            s1 = Fr(random.randint(1, 23), 24) * s2
            if 0 < s1 < s2 and gam * s2 <= 1 and w * gam * s2 < 1:
                check(x / (1 - w * min(gam * s1, 1)) < x / (1 - w * min(gam * s2, 1)))
            # the uncapped linear specification is singular at 1/(w gam); with the loss
            # capped at 100% the requirement stays finite there unless w = 1
            crit = 1 / (w * gam)
            check(1 - w * gam * crit == 0)
            check((1 - w * min(gam * crit, 1) > 0) == (w < 1))

    section("haircut_neutral_iff")
    for _ in range(140):
        w, eta, e = rpos(Fr(1, 12), 1), rq(0, 1, 13), rpos()
        beta = random.choice([eta, eta + rq(0, 1), eta - rq(0, 1), rq(0, 1)])
        if w * eta >= 1:
            continue
        Ns = [e / (1 - w * eta), e / (1 - w * eta) + rpos(), rq(0, 40), Fr(0)]
        lhs = all((not (e <= N * (1 - w * eta))) or e <= N * (1 - w * beta) for N in Ns)
        check(lhs == (beta <= eta))

    section("ic_margin_sharp")
    for _ in range(140):
        v, F, V, M = rq(2, 12), rq(0, 12), rq(0, 3), rq(0, 12)
        if random.randrange(10) < 3:
            M = v - F - V                                    # boundary
        pens = [M, M + rpos(), Fr(10 ** 9), rq(0, 1) * M, Fr(0)]
        spots = [v, v - rpos(), rq(-3, 1) * v]

        def deters(pen):
            return all(S - min(pen, M) - V <= F for S in spots if S <= v)

        check(any(deters(p) for p in pens) == (v - F - V <= M))
        # limited liability: penalties above the posted collateral change nothing
        check(deters(M + rpos()) == deters(M))

    section("delivery_game_equilibria")
    for _ in range(140):
        n = random.randint(1, 5)
        S0, eta, F = rq(0, 10), rq(-1, 2), rq(0, 10)
        lo, hi = S0 - F, S0 + eta * (n - 1) - F
        P = random.choice([lo, hi, rq(-3, 14), lo + rq(0, 1) * (hi - lo)])
        none = is_nash([False] * n, S0, eta, F, P)
        every = is_nash([True] * n, S0, eta, F, P)
        check(none == (lo <= P))
        check(every == (P <= hi))
        check((none and every) == (lo <= P <= hi))

    section("run_proof_iff")
    for _ in range(110):
        n = random.randint(1, 5)
        S0, eta, F = rq(0, 10), rq(0, 2), rq(0, 10)
        P = random.choice([S0 + eta * (n - 1) - F, rq(-3, 16)])
        dominant = True
        for prof in itertools.product((False, True), repeat=n):
            for i in range(n):
                a = list(prof)
                a[i] = False
                bdev = list(prof)
                bdev[i] = True
                if not payoff(a, i, S0, eta, F, P) > payoff(bdev, i, S0, eta, F, P):
                    dominant = False
        check(dominant == (S0 + eta * (n - 1) - F < P))
    for n in range(1, 6):                                  # at most n - 1 others can default
        for prof in itertools.product((False, True), repeat=n):
            check(all(others(prof, i) <= n - 1 for i in range(n)))

    section("run_proof_unique")
    for _ in range(110):
        n = random.randint(1, 5)
        S0, eta, F = rq(0, 10), rq(0, 2), rq(0, 10)
        P = S0 + eta * (n - 1) - F + rpos()
        eqs = [prof for prof in itertools.product((False, True), repeat=n)
               if is_nash(list(prof), S0, eta, F, P)]
        check(eqs == [tuple([False] * n)])


# ---------------------------------------------------------------------------------------
# Module 4: Market making
# ---------------------------------------------------------------------------------------
def mm_profit(lam, inf, delta, c, b, h):
    out = Fr(0)
    if h <= b:
        out += lam * (h - c)
    if h < delta:
        out += inf * (h - delta - c)
    return out


def mm_volume(lam, inf, delta, b, h):
    return (lam if h <= b else 0) + (inf if h < delta else 0)


def quote_grid(lam, inf, delta, c, b):
    """Finite candidate quotes: the critical points, small offsets around them, midpoints."""
    alpha = inf / (inf + lam)
    cands = {b, delta, c, alpha * delta + c, Fr(0)}
    base = sorted(cands)
    for x in list(base):
        for step in (Fr(1, 97), Fr(1, 7), Fr(1)):
            cands.add(x - step)
            cands.add(x + step)
    for u, v in zip(base, base[1:]):
        cands.add((u + v) / 2)
    return cands


def liquid_brute(lam, inf, delta, c, b):
    """Search the candidate quote grid for a break-even quote with volume, using the
    profit and volume predicates themselves (no closed form)."""
    return any(mm_volume(lam, inf, delta, b, h) > 0 and mm_profit(lam, inf, delta, c, b, h) >= 0
               for h in quote_grid(lam, inf, delta, c, b))


def exact_floor(alpha, delta, c):
    return min(alpha * delta + c, max(delta, c))


def pool_edge(delta, n):
    return 2 * delta / 2 ** n


def pool_basis(delta, n):
    return delta * (1 - Fr(2, 2 ** n))


def pooled_cost(alpha, rho, delta, c, n):
    return alpha * pool_edge(delta, n) + c + rho * pool_basis(delta, n)


def pooled_threshold(alpha, rho, delta, c, n):
    return rho * pool_basis(delta, n) + exact_floor(alpha, pool_edge(delta, n), c)


def pooled_liquid(lam, inf, delta, c, b, rho, n):
    """Actual liquidity of the pooled contract, by quote search."""
    return liquid_brute(n * lam, n * inf, pool_edge(delta, n), c, b - rho * pool_basis(delta, n))


def m4():
    section("glosten_milgrom_quotes")
    for _ in range(120):
        alpha, mu, delta = rq(0, 1, 24), rq(2, 9), rq(0, 3)
        # joint law over (value, trader type, order): brute-force Bayes
        joint = []
        for val, pv in ((mu + delta, Fr(1, 2)), (mu - delta, Fr(1, 2))):
            joint.append((val, "buy" if val > mu or delta == 0 else "sell", pv * alpha))
            joint.append((val, "buy", pv * (1 - alpha) / 2))
            joint.append((val, "sell", pv * (1 - alpha) / 2))
        if delta == 0:
            continue
        pb = sum(p for _, o, p in joint if o == "buy")
        ps = sum(p for _, o, p in joint if o == "sell")
        ask = sum(val * p for val, o, p in joint if o == "buy") / pb
        bid = sum(val * p for val, o, p in joint if o == "sell") / ps
        check(ask == mu + alpha * delta and bid == mu - alpha * delta)
        check(ask - bid == 2 * alpha * delta)

    section("spread_floor_iff")
    for _ in range(160):
        lam, inf, delta, c = rpos(), rpos(), rpos(1, 8), rq(0, 2)
        alpha = inf / (inf + lam)
        h = random.choice([alpha * delta + c, rq(0, 8)])
        b = h + rq(0, 3)
        if not (h < delta):
            continue
        check((mm_profit(lam, inf, delta, c, b, h) >= 0) == (alpha * delta + c <= h))

    section("joint_quote_iff")
    for t in range(200):
        lam, inf, delta, c = rpos(), rpos(), rpos(1, 8), rq(0, 3)
        alpha = inf / (inf + lam)
        A = alpha * delta + c
        b = random.choice([A, delta, c, rq(0, 9), rq(0, 9)])
        joint = any(h <= b and h < delta and mm_profit(lam, inf, delta, c, b, h) >= 0
                    for h in quote_grid(lam, inf, delta, c, b))
        check(joint == (A <= b and A < delta))
        if t % 4 == 0:                                     # regime delta <= A <= b
            c = (1 - alpha) * delta + rq(0, 2)
            A = alpha * delta + c
            b = A + rq(0, 2)
            joint = any(h <= b and h < delta and mm_profit(lam, inf, delta, c, b, h) >= 0
                        for h in quote_grid(lam, inf, delta, c, b))
            check(not joint)                               # no jointly served break-even quote
            check(mm_volume(lam, inf, delta, b, b) == lam  # yet the hedger-only quote h = b
                  and mm_profit(lam, inf, delta, c, b, b) >= 0)
            check(liquid_brute(lam, inf, delta, c, b))

    section("liquid_iff")
    for _ in range(220):
        lam, inf, delta, c = rpos(), rpos(), rpos(1, 8), rq(0, 3)
        alpha = inf / (inf + lam)
        b = random.choice([alpha * delta + c, delta, c, rq(0, 9), rq(0, 9)])
        closed = (alpha * delta + c <= b) or (delta <= b and c <= b)
        check(liquid_brute(lam, inf, delta, c, b) == closed)

    section("liquid_iff_floor")
    for _ in range(220):
        lam, inf, delta, c = rpos(), rpos(), rpos(1, 8), rq(0, 3)
        alpha = inf / (inf + lam)
        fl = exact_floor(alpha, delta, c)
        b = random.choice([fl, fl - Fr(1, random.randint(1, 500)), alpha * delta + c, delta, c,
                           rq(0, 9)])
        check(liquid_brute(lam, inf, delta, c, b) == (fl <= b))

    section("spread_floor_mono")
    for _ in range(120):
        lam, inf, delta, c = rpos(), rpos(), rpos(), rq(0, 2)

        def floor(lam_, inf_, delta_):
            return inf_ / (inf_ + lam_) * delta_ + c

        check(floor(lam, inf, delta) < floor(lam, inf + rpos(), delta))
        check(floor(lam, inf, delta) < floor(lam, inf, delta + rpos()))
        check(floor(lam + rpos(), inf, delta) < floor(lam, inf, delta))

    section("expiry_liquid_window")
    horizon = 81
    for t in range(60):
        lam, inf, delta = rpos(), rpos(), rpos(1, 6)
        alpha = inf / (inf + lam)
        a = Fr(random.randint(2, 11), 12)
        if t % 2 == 0:                                     # b < delta: informed cannot be priced out
            ell = rpos()
            h0 = alpha * delta
            b = h0 + Fr(random.randint(1, 23), 24) * min(ell, delta - h0)
        else:                                              # b >= delta: exclusion quote available
            ell = delta + rpos()
            h0 = Fr(0)
            b = delta + Fr(random.randint(0, 23), 24) * (ell - delta)
        check(h0 < b < h0 + ell and (h0 == alpha * delta) == (b < delta))
        cost = [(1 - a) ** tau * ell for tau in range(horizon)]
        liquid = [liquid_brute(lam, inf, delta, cost[tau], b) for tau in range(horizon)]
        check(True in liquid and not liquid[0])
        ts = liquid.index(True)
        check(ts >= 1 and all(liquid[tau] == (tau >= ts) for tau in range(horizon)))
        check(all(liquid[tau] == (h0 + cost[tau] <= b) for tau in range(horizon)))
        a2 = a + Fr(random.randint(0, 11), 12) * (1 - a)   # faster offsetting arrivals
        for tau in (ts, ts + 1, random.randrange(horizon)):
            if liquid[tau]:
                check(liquid_brute(lam, inf, delta, (1 - a2) ** tau * ell, b))
    # counterexample to the scalar cutoff "alpha delta + cost <= b" when b >= delta:
    # lam = inf = 1, delta = b = 2, ell = 4, a = 1/2 is already liquid one period out
    lam, inf, delta, b, ell, a = Fr(1), Fr(1), Fr(2), Fr(2), Fr(4), Fr(1, 2)
    alpha = inf / (inf + lam)
    liquid = [liquid_brute(lam, inf, delta, (1 - a) ** tau * ell, b) for tau in range(12)]
    check(liquid[1] and not liquid[0])
    check(not (alpha * delta + (1 - a) * ell <= b))        # the scalar test fails at tau = 1
    check(liquid.index(True) == 1 and all(liquid[1:]))
    check(all(liquid[tau] == (0 + (1 - a) ** tau * ell <= b) for tau in range(12)))

    section("ctdShock_eq_inf")
    for n in range(1, 6):
        for _ in range(3):
            delta = rq(0, 4)
            for w in itertools.product((False, True), repeat=n):
                grade = [delta if x else -delta for x in w]
                ctd = delta if all(w) else -delta
                check(ctd == min(grade))

    section("card_coord_true")
    for n in range(1, 9):
        states = list(itertools.product((False, True), repeat=n))
        for g in range(n):
            check(2 * sum(1 for w in states if w[g]) == 2 ** n)

    section("ctd_informed_edge")
    for n in range(1, 8):
        states = list(itertools.product((False, True), repeat=n))
        for _ in range(3):
            delta = rq(0, 5)
            val = {w: min(delta if x else -delta for x in w) for w in states}
            mean = sum(val.values()) / len(states)
            check(mean == -delta + pool_edge(delta, n))
            for g in range(n):
                up = [val[w] for w in states if w[g]]
                dn = [val[w] for w in states if not w[g]]
                check(sum(up) / len(up) - mean == pool_edge(delta, n))
                check(mean - sum(dn) / len(dn) == pool_edge(delta, n))
            # comparison remark in the paper: an equal-weighted index dilutes only at rate 1/n
            avg = {w: sum(delta if x else -delta for x in w) / n for w in states}
            amean = sum(avg.values()) / len(states)
            aup = [avg[w] for w in states if w[0]]
            check(sum(aup) / len(aup) - amean == delta / n)

    section("ctd_expected_basis")
    for n in range(1, 8):
        states = list(itertools.product((False, True), repeat=n))
        for _ in range(3):
            delta = rq(0, 5)
            for g in range(n):
                basis = sum((delta if w[g] else -delta) - min(delta if x else -delta for x in w)
                            for w in states) / len(states)
                check(basis == pool_basis(delta, n))
                check(basis == delta - pool_edge(delta, n))

    section("ctd_edge_basis_dependent")
    def dependent_law(n, g):
        """Arbitrary joint law of the grade labels with a fair marginal for grade g."""
        states = list(itertools.product((False, True), repeat=n))
        raw = {w: random.randint(0, 6) for w in states}
        law = {}
        for side in (False, True):
            part = [w for w in states if w[g] == side]
            if sum(raw[w] for w in part) == 0:
                raw[random.choice(part)] = 1
            tot = sum(raw[w] for w in part)
            for w in part:
                law[w] = Fr(raw[w], 2 * tot)
        return states, law

    def edge_basis(states, law, delta, g):
        ctd = {w: min(delta if x else -delta for x in w) for w in states}
        mean = sum(law[w] * ctd[w] for w in states)
        up = sum(law[w] * ctd[w] for w in states if w[g]) / Fr(1, 2)
        dn = sum(law[w] * ctd[w] for w in states if not w[g]) / Fr(1, 2)
        basis = sum(law[w] * ((delta if w[g] else -delta) - ctd[w]) for w in states)
        return mean, up - mean, mean - dn, basis

    for _ in range(150):
        n = random.randint(1, 5)
        g = random.randrange(n)
        delta = rq(0, 5)
        states, law = dependent_law(n, g)
        check(sum(law.values()) == 1 and sum(law[w] for w in states if w[g]) == Fr(1, 2))
        p = sum(law[w] for w in states if all(w))
        mean, eup, edn, basis = edge_basis(states, law, delta, g)
        check(mean == -delta + 2 * delta * p)
        check(eup == 2 * delta * p and edn == 2 * delta * p)
        check(basis == delta - 2 * delta * p)
        check(eup + basis == delta)                        # one-for-one, no independence used
    # the two-grade dependent law (3/8, 1/8, 1/8, 3/8): p = 3/8, not the independent 1/4
    states = list(itertools.product((False, True), repeat=2))
    law = {(True, True): Fr(3, 8), (True, False): Fr(1, 8), (False, True): Fr(1, 8),
           (False, False): Fr(3, 8)}
    for g in (0, 1):
        delta = rpos()
        mean, eup, edn, basis = edge_basis(states, law, delta, g)
        check(eup == Fr(3, 4) * delta and edn == Fr(3, 4) * delta and basis == delta / 4)
        check(eup != pool_edge(delta, 2) and basis != pool_basis(delta, 2))
    for n in range(1, 6):                                  # independence supplies p = 2^-n
        states = list(itertools.product((False, True), repeat=n))
        law = {w: Fr(1, 2 ** n) for w in states}
        delta = rpos()
        mean, eup, edn, basis = edge_basis(states, law, delta, 0)
        check(eup == pool_edge(delta, n) and edn == eup and basis == pool_basis(delta, n))

    section("pooled_liquid_iff")
    for _ in range(200):
        lam, inf, delta, rho = rpos(), rpos(), rpos(1, 8), rq(0, 1)
        n = random.randint(1, 5)
        alpha = inf / (inf + lam)
        regime = random.randrange(10) < 6
        c = rq(0, 1) * (1 - alpha) * pool_edge(delta, n) if regime else rq(0, 3)
        T = pooled_cost(alpha, rho, delta, c, n)
        b = random.choice([T, T + rq(-1, 1), rq(0, 9)])
        liq = liquid_brute(n * lam, n * inf, pool_edge(delta, n), c, b - rho * pool_basis(delta, n))
        if T <= b:
            check(liq)
        if c <= (1 - alpha) * pool_edge(delta, n):
            check(liq == (T <= b))

    section("pooled_liquid_iff_exact")
    for _ in range(220):
        lam, inf, delta, rho = rpos(), rpos(), rpos(1, 8), rq(0, 1)
        n = random.randint(1, 5)
        alpha = inf / (inf + lam)
        edge = pool_edge(delta, n)
        c = random.choice([rq(0, 1) * (1 - alpha) * edge, (1 - alpha) * edge, edge, rq(0, 3)])
        L = pooled_threshold(alpha, rho, delta, c, n)
        T = pooled_cost(alpha, rho, delta, c, n)
        b = random.choice([L, L - Fr(1, random.randint(1, 500)), T, rq(0, 9)])
        check(pooled_liquid(lam, inf, delta, c, b, rho, n) == (L <= b))
        check(L <= T)
        check((L == T) == (c <= (1 - alpha) * edge))
    # boundary equality c = (1 - alpha) * delta_n gives L_n = T_n, yet no solvent joint quote
    # exists: at lam = inf = 1, delta = 4, n = 2, c = 1, net benefit 2 trades hedgers only at h = 2
    lam, inf, delta, n, c = Fr(1), Fr(1), Fr(4), 2, Fr(1)
    alpha, edge = Fr(1, 2), pool_edge(delta, n)
    check(c == (1 - alpha) * edge and pooled_threshold(alpha, Fr(0), delta, c, n)
          == pooled_cost(alpha, Fr(0), delta, c, n) == Fr(2))
    check(not any(h <= Fr(2) and h < edge and mm_profit(n * lam, n * inf, edge, c, Fr(2), h) >= 0
                  for h in quote_grid(n * lam, n * inf, edge, c, Fr(2))))
    check(mm_volume(n * lam, n * inf, edge, Fr(2), Fr(2)) == Fr(2)
          and mm_profit(n * lam, n * inf, edge, c, Fr(2), Fr(2)) == Fr(2))

    section("pooling_monotone_iff")
    for _ in range(200):
        alpha = rq(0, 1, 24)
        rho = random.choice([alpha, rq(0, 1, 24)])
        delta, c = rpos(), rq(0, 2)
        n = random.randint(0, 8)
        t0, t1 = pooled_cost(alpha, rho, delta, c, n), pooled_cost(alpha, rho, delta, c, n + 1)
        check((t1 < t0) == (rho < alpha) and (t0 < t1) == (alpha < rho))
        check(t0 - t1 == (alpha - rho) * delta / 2 ** n)

    section("pooledCost_lt_fragmented_iff")
    for _ in range(160):
        alpha, rho, delta = rq(0, 1, 24), rq(0, 2, 24), rq(-2, 8)
        cf, cp = rq(-1, 4), rq(-1, 4)
        n = random.randint(0, 7)
        if random.randrange(4) == 0:                       # exact boundary of the comparison
            cf = cp + (rho - alpha) * pool_basis(delta, n)
        check((pooled_cost(alpha, rho, delta, cp, n) < alpha * delta + cf)
              == ((rho - alpha) * pool_basis(delta, n) < cf - cp))

    section("standardization_pooling")
    def transition(lam, inf, delta, cf, cp, rho, n, b):
        """Fragmented market frozen and pooled market liquid, by quote search."""
        return (not liquid_brute(lam, inf, delta, cf, b)) and \
            pooled_liquid(lam, inf, delta, cp, b, rho, n)

    for _ in range(200):
        lam, inf, delta, rho = rpos(), rpos(), rpos(1, 8), rq(0, 1)
        n = random.randint(1, 5)
        alpha = inf / (inf + lam)
        edge = pool_edge(delta, n)
        cp = random.choice([rq(0, 1) * (1 - alpha) * edge, rq(0, 3)])
        cf = random.choice([cp + rq(0, 1), rq(0, 1) * (1 - alpha) * delta, rq(0, 4)])
        L = pooled_threshold(alpha, rho, delta, cp, n)
        Ff = exact_floor(alpha, delta, cf)
        grid = [L, Ff, (L + Ff) / 2, Ff - Fr(1, 997), L - Fr(1, 997), rq(0, 9), rq(0, 9)]
        for b in grid[:4]:
            check(transition(lam, inf, delta, cf, cp, rho, n, b) == (L <= b < Ff))
        exists = any(transition(lam, inf, delta, cf, cp, rho, n, b) for b in grid)
        check(exists == (L < Ff))
        if cp <= (1 - alpha) * edge and cf <= (1 - alpha) * delta:
            check(exists == ((rho - alpha) * pool_basis(delta, n) < cf - cp))
    # counterexample to "cost comparison implies a transition interval":
    # lam = inf = 1, delta = 4, n = 2, rho = 1, pooled cost 1, fragmented cost 3
    lam, inf, delta, n, rho, cp, cf = Fr(1), Fr(1), Fr(4), 2, Fr(1), Fr(1), Fr(3)
    alpha = Fr(1, 2)
    check(pooled_cost(alpha, rho, delta, cp, n) == 4 and alpha * delta + cf == 5)
    check((rho - alpha) * pool_basis(delta, n) < cf - cp)          # the comparison holds
    check(pooled_threshold(alpha, rho, delta, cp, n) == 4 and exact_floor(alpha, delta, cf) == 4)
    for b in [Fr(4), Fr(5), Fr(9, 2), Fr(4) - Fr(1, 97), Fr(4) + Fr(1, 97)] + \
            [rq(0, 9) for _ in range(40)]:
        check(not transition(lam, inf, delta, cf, cp, rho, n, b))  # yet no benefit level works
    # threshold-equality bounds are sufficient, not necessary, for cost comparison and interval
    # existence to hold together: at rho = 1/4, cp = 2, cf = 3 both bounds fail yet b = 5/2 works
    rho, cp, cf, b = Fr(1, 4), Fr(2), Fr(3), Fr(5, 2)
    check(not (cp <= (1 - alpha) * pool_edge(delta, n)) and not (cf <= (1 - alpha) * delta))
    check(pooled_cost(alpha, rho, delta, cp, n) == Fr(7, 2) < Fr(5) == alpha * delta + cf)
    check(pooled_threshold(alpha, rho, delta, cp, n) == Fr(5, 2) < Fr(4) == exact_floor(alpha, delta, cf))
    check(transition(lam, inf, delta, cf, cp, rho, n, b))

    section("pooling_eventually_liquid_iff")
    for _ in range(160):
        rho = rq(0, 1, 24)
        alpha = rho + Fr(random.randint(1, 24), 24)
        delta, c = rpos(), rq(0, 2)
        lim = rho * delta + c
        b = random.choice([lim, lim + Fr(1, random.randint(2, 4000)), lim - rpos(), rq(0, 9)])
        found = any(pooled_cost(alpha, rho, delta, c, n) <= b for n in range(1, 80))
        check(found == (lim < b))
        check(all(pooled_cost(alpha, rho, delta, c, n) > lim for n in range(1, 30)))

    section("pooling_zero_inventory_exact")
    for _ in range(120):
        lam, inf, delta = rpos(), rpos(), rpos(1, 8)
        alpha = inf / (inf + lam)
        rho = random.choice([alpha, rq(0, 1, 24) * alpha, rq(0, 1, 24) * alpha, rq(0, 1)])
        lim = rho * delta
        b = random.choice([lim, lim + Fr(1, random.randint(2, 4000)), lim - rpos(), rq(0, 9)])
        liq = [None] + [pooled_liquid(lam, inf, delta, Fr(0), b, rho, n) for n in range(1, 40)]
        for n in (1, 2, random.randint(3, 39)):
            check(liq[n] == (pooled_cost(alpha, rho, delta, Fr(0), n) <= b))
        if rho < alpha:
            check(any(liq[1:]) == (lim < b))
        if rho <= alpha:
            check(all((not liq[n]) or liq[n + 1] for n in range(1, 39)))

    section("pooled_threshold_tail")
    for _ in range(150):
        lam, inf, delta, rho = rpos(), rpos(), rpos(1, 8), rpos(Fr(1, 12), 1)
        alpha = inf / (inf + lam)
        n = random.randint(1, 6)
        c = pool_edge(delta, n) + random.choice([Fr(0), rq(0, 2)])     # tail: edge <= cost
        L0 = pooled_threshold(alpha, rho, delta, c, n)
        L1 = pooled_threshold(alpha, rho, delta, c, n + 1)
        check(L0 == rho * pool_basis(delta, n) + c)
        check(L0 < L1 < rho * delta + c)
        check(all(L0 < pooled_threshold(alpha, rho, delta, c, m) for m in (n + 1, n + 2, n + 4)))
        # at rho = 0 the exclusion tail is flat at c
        check(pooled_threshold(alpha, Fr(0), delta, c, n) == c
              == pooled_threshold(alpha, Fr(0), delta, c, n + 1))
        # actual liquidity: liquid at the threshold, frozen just below, and the wider
        # basket is frozen at a benefit level at which the narrower one trades
        check(pooled_liquid(lam, inf, delta, c, L0, rho, n))
        check(not pooled_liquid(lam, inf, delta, c, L0 - Fr(1, 997), rho, n))
        check(not pooled_liquid(lam, inf, delta, c, L0, rho, n + 1))

    section("pooling_exclusion_witness")
    for t in range(40):
        u = Fr(1) if t == 0 else rpos()                    # common scale of edge, cost, benefit
        z = Fr(1) if t == 0 else rpos()                    # common scale of the two masses
        lam, inf, delta = z, z, 4 * u
        alpha = Fr(1, 2)
        # (i) rho = 1/4 < alpha, cost 1, benefit 7/4 < rho delta + cost = 2
        rho, c, b = Fr(1, 4), u, Fr(7, 4) * u
        check(b < rho * delta + c and rho < alpha)
        check(not liquid_brute(lam, inf, delta, c, b))
        check(not pooled_liquid(lam, inf, delta, c, b, rho, 1))
        check(not pooled_liquid(lam, inf, delta, c, b, rho, 2))
        check(pooled_liquid(lam, inf, delta, c, b, rho, 3))
        check(not pooled_liquid(lam, inf, delta, c, b, rho, 4))
        check([pooled_threshold(alpha, rho, delta, c, n) for n in (1, 2, 3, 4)]
              == [3 * u, Fr(5, 2) * u, Fr(7, 4) * u, Fr(15, 8) * u])
        check(not any(pooled_cost(alpha, rho, delta, c, n) <= b for n in range(1, 60)))
        # (ii) rho = 3/5 > alpha, cost 2, benefit 16/5
        rho, c, b = Fr(3, 5), 2 * u, Fr(16, 5) * u
        check(alpha < rho)
        check(not liquid_brute(lam, inf, delta, c, b))
        check(pooled_liquid(lam, inf, delta, c, b, rho, 2))
        check(pooled_threshold(alpha, rho, delta, c, 1) == 4 * u
              and pooled_threshold(alpha, rho, delta, c, 2) == Fr(16, 5) * u)
        check(pooled_cost(alpha, rho, delta, c, 1) < pooled_cost(alpha, rho, delta, c, 2))
        # (iii) rho = 2/5 < alpha, cost 7/4, benefit 14/5: n* = 3 is the first tail size
        # (delta_2 = 2 > 7/4, delta_3 = 1 <= 7/4), yet stepping from n = 2 into n = 3 freezes
        rho, c, b = Fr(2, 5), Fr(7, 4) * u, Fr(14, 5) * u
        check(c < pool_edge(delta, 2) and pool_edge(delta, 3) <= c)
        check(pooled_liquid(lam, inf, delta, c, b, rho, 2))
        check(not pooled_liquid(lam, inf, delta, c, b, rho, 3))
        check(pooled_cost(alpha, rho, delta, c, 3) < pooled_cost(alpha, rho, delta, c, 2))
        vals = [pooled_threshold(alpha, rho, delta, c, k) for k in range(1, 15)]
        check(vals[1] == Fr(14, 5) * u and vals[2] == Fr(59, 20) * u and min(vals) == vals[1])


# ---------------------------------------------------------------------------------------
# Module 5: Synthesis
# ---------------------------------------------------------------------------------------
class Market:
    def __init__(self, **kw):
        self.__dict__.update(kw)

    @property
    def alpha(self):
        return self.inf / (self.inf + self.lam)

    def cover_req(self):
        return (self.sigma - self.k / self.d) / (1 - self.w * self.beta)

    def run_req(self, N):
        return self.v - self.F - self.V + self.eta * (N - 1)

    def cost(self):
        return pooled_threshold(self.alpha, self.rho, self.delta, self.c, self.n)

    def margin_cap(self):
        return (self.b - self.cost()) / self.phi

    def parts(self, N, M):
        """Brute-force definition, condition by condition: default sets of at most d
        members, pure strategy profiles at sampled base spot prices up to the cap, and the
        quote search."""
        u = uncovered(self.sigma, M * (1 - self.w * self.beta), Fr(0))
        safe = all(len(D) * u <= self.k for D in subsets(N, self.d))
        dominant = True
        for S0 in (self.v, self.v - rpos(), self.v - 5):
            for prof in itertools.product((False, True), repeat=N):
                for i in range(N):
                    gain = S0 + self.eta * others(prof, i) - self.F - (M + self.V)
                    if not gain < 0:
                        dominant = False
        liq = pooled_liquid(self.lam, self.inf, self.delta, self.c, self.b - self.phi * M,
                            self.rho, self.n)
        return safe, dominant, liq

    def supports(self, N, M):
        return all(self.parts(N, M))


def random_market(N):
    """Random market for N members; the inventory cost is drawn both inside and outside
    the threshold-equality regime c <= (1 - alpha) * pool_edge."""
    lam, inf, delta = rpos(), rpos(), rpos(1, 8)
    n = random.randint(1, 4)
    alpha = inf / (inf + lam)
    c = random.choice([rq(0, 1) * (1 - alpha) * pool_edge(delta, n), rq(0, 3)])
    return Market(sigma=rpos(), w=rq(0, 1), beta=Fr(random.randint(0, 12), 13), k=rq(0, 3),
                  d=random.randint(1, N), v=rq(6, 12), F=rq(2, 8), V=rq(0, 2), eta=rq(0, 1),
                  lam=lam, inf=inf, delta=delta, c=c, b=rq(0, 12), rho=rq(0, 1),
                  phi=rpos(Fr(1, 12), 1), n=n)


def witness_market(b):
    return Market(sigma=Fr(7, 2), w=Fr(1, 2), beta=Fr(1, 2), k=Fr(1), d=2, v=Fr(10), F=Fr(6),
                  V=Fr(1), eta=Fr(1, 2), lam=Fr(3), inf=Fr(1), delta=Fr(4), c=Fr(1, 2), b=b,
                  rho=Fr(1, 8), phi=Fr(1, 10), n=2)


def forward_arbitrage(S, F):
    """A forward position with non-negative payoff in every state and positive in some."""
    for a in (Fr(1), Fr(-1), rpos(), -rpos()):
        pay = [a * (x - F) for x in S]
        if all(p >= 0 for p in pay) and any(p > 0 for p in pay):
            return True
    return False


def m5():
    section("design_margin_iff")
    for _ in range(110):
        N = random.randint(1, 3)
        mk = random_market(N)
        lo, run, cap = mk.cover_req(), mk.run_req(N), mk.margin_cap()
        for M in [lo, run, cap, rq(0, 20), max(lo, run) + Fr(1, 97), cap - Fr(1, 97)]:
            safe, dominant, liq = mk.parts(N, M)
            check(safe == (lo <= M))
            check(dominant == (run < M))
            check(liq == (M <= cap))
            check(mk.supports(N, M) == (lo <= M and run < M and M <= cap))

    section("compute_liquidity_frontier")
    for _ in range(110):
        N = random.randint(1, 3)
        mk = random_market(N)
        lo, run, cap = mk.cover_req(), mk.run_req(N), mk.margin_cap()
        frontier = lo <= cap and run < cap
        grid = [cap, lo, run, max(lo, run), (max(lo, run) + cap) / 2] + [rq(0, 30) for _ in range(4)]
        exists = any(mk.supports(N, M) for M in grid)
        check(exists == frontier)
        if frontier:
            check(mk.supports(N, cap))
        else:
            # trilemma: every margin level fails in one of three named ways
            for M in grid:
                u = uncovered(mk.sigma, M * (1 - mk.w * mk.beta), Fr(0))
                hits_survivors = any(len(D) * u > mk.k for D in subsets(N, mk.d))
                run_equilibrium = is_nash([True] * N, mk.v, mk.eta, mk.F, M + mk.V)
                frozen = not pooled_liquid(mk.lam, mk.inf, mk.delta, mk.c, mk.b - mk.phi * M,
                                           mk.rho, mk.n)
                check(hits_survivors or run_equilibrium or frozen)

        # comparative statics of the frontier slack (Section 8 of the paper)
        def slack(market, n_sup):
            return market.margin_cap() - max(market.cover_req(), market.run_req(n_sup))

        base = slack(mk, N)

        def bumped(**kw):
            return Market(**{**mk.__dict__, **kw})

        up = rpos()
        check(slack(bumped(sigma=mk.sigma + up), N) <= base)
        check(slack(bumped(v=mk.v + up), N) <= base)
        check(slack(bumped(eta=mk.eta + up), N) <= base)
        check(slack(mk, N + 1) <= base)
        check(slack(bumped(c=mk.c + up), N) <= base)       # weak: exclusion pricing can be flat
        check(slack(bumped(d=mk.d + 1), N) <= base)
        check(slack(bumped(F=mk.F + up), N) >= base)
        check(slack(bumped(V=mk.V + up), N) >= base)
        check(slack(bumped(k=mk.k + up), N) >= base)
        check(slack(bumped(b=mk.b + up), N) > base)
        room = 1 - mk.w * mk.beta
        if mk.sigma - mk.k / mk.d >= 0:                    # wrong-way risk raises a positive need
            if mk.beta > 0:
                check(slack(bumped(w=mk.w + Fr(random.randint(0, 23), 24) * room / mk.beta), N)
                      <= base)
            if mk.w > 0:
                check(slack(bumped(beta=mk.beta + Fr(random.randint(0, 23), 24) * room / mk.w), N)
                      <= base)
        if mk.b > mk.cost():
            check(bumped(phi=mk.phi + up).margin_cap() < mk.margin_cap())

    section("frontier_tight_witness")
    mk = witness_market(Fr(33, 20))
    check(mk.cover_req() == 4 and mk.run_req(2) == Fr(7, 2) and mk.margin_cap() == 4)
    check(mk.cost() == Fr(5, 4))
    check(mk.supports(2, Fr(4)))
    for _ in range(60):
        M = Fr(4) + random.choice([1, -1]) * Fr(1, random.randint(1, 5000))
        check(not mk.supports(2, M))
    for _ in range(60):
        eps = Fr(1, random.randint(1, 5000))
        mk2 = witness_market(Fr(33, 20) - eps)
        check(not (mk2.cover_req() <= mk2.margin_cap()))
        check(not any(mk2.supports(2, M) for M in [Fr(4), mk2.margin_cap(), Fr(4) - 10 * eps,
                                                    rq(0, 9)]))
    # survivor exposure depends on clearinghouse capital: with stress loss 3, benefit 13/8
    # and no capital the margin cap 15/4 leaves 3/16 per defaulter uncovered; capital 1
    # absorbs it, so the capital-free frontier does not determine survivor exposure
    bare = Market(**{**witness_market(Fr(13, 8)).__dict__, "sigma": Fr(3), "k": Fr(0), "d": 1})
    check(bare.margin_cap() == Fr(15, 4) and bare.cover_req() == 4)
    check(uncovered(bare.sigma, Fr(15, 4) * (1 - bare.w * bare.beta), Fr(0)) == Fr(3, 16))
    check(not any(bare.supports(2, M) for M in [Fr(15, 4), Fr(4), rq(0, 9), rq(0, 9)]))
    funded = Market(**{**bare.__dict__, "k": Fr(1)})
    check(funded.cover_req() == Fr(8, 3) and funded.supports(2, Fr(15, 4)))
    check(funded.parts(2, Fr(15, 4))[0] and not bare.parts(2, Fr(15, 4))[0])

    section("pooling_expands_frontier")
    done = 0
    while done < 110:
        N = random.randint(1, 3)
        mk = random_market(N)
        mk.rho = random.choice([mk.alpha, rq(0, 1, 24) * mk.alpha])            # rho <= alpha
        mk.c = rq(0, 1) * (1 - mk.alpha) * pool_edge(mk.delta, mk.n)           # regime at n
        lo, run, cap = mk.cover_req(), mk.run_req(N), mk.margin_cap()
        if not (lo <= cap and run < cap):
            mk.b = mk.cost() + mk.phi * (max(lo, run) + rpos())
            cap = mk.margin_cap()
        wide = Market(**{**mk.__dict__, "n": mk.n + 1})
        low = max(lo, run)
        # every supporting margin M at size n is preserved at size n + 1
        for M in (cap, (low + cap) / 2, low + Fr(random.randint(1, 24), 24) * (cap - low),
                  low, cap + rpos()):
            check((not mk.supports(N, M)) or wide.supports(N, M))
        check(mk.supports(N, cap) and wide.supports(N, cap))
        check(wide.cost() <= mk.cost())
        done += 1
    # without the regime hypothesis the conclusion fails although rho < alpha: in the
    # exclusion tail one more grade raises the exact threshold and destroys feasibility
    for _ in range(30):
        phi, M0 = rpos(Fr(1, 12), 1), rpos()
        mk = Market(sigma=M0, w=Fr(0), beta=Fr(0), k=Fr(0), d=1, v=Fr(5), F=Fr(6), V=Fr(1),
                    eta=Fr(0), lam=Fr(1), inf=Fr(1), delta=Fr(4), c=Fr(1), b=Fr(7, 4) + phi * M0,
                    rho=Fr(1, 4), phi=phi, n=3)
        wide = Market(**{**mk.__dict__, "n": 4})
        check(mk.rho < mk.alpha and not mk.c <= (1 - mk.alpha) * pool_edge(mk.delta, mk.n))
        check(mk.cover_req() == M0 and mk.margin_cap() == M0 and mk.supports(2, M0))
        check(wide.margin_cap() < wide.cover_req())
        check(not any(wide.supports(2, M) for M in [M0, wide.margin_cap(), rq(0, 12), rq(0, 12)]))

    section("calibrated_corridor_synthesis")
    for _ in range(110):
        n = random.randint(1, 5)
        k = random.randint(1, 5)
        theta = [rpos() for _ in range(n)]
        m = rq(0, 3)
        v = m + rq(0, 6)
        s = [m + rq(0, 1) * (v - m) for _ in range(k)]
        pi = rdist(k)
        ok = True
        for sw in s:
            d = unit_cost([th * sw for th in theta], theta, [Fr(0)] * n)
            ok = ok and all(is_ctd(d, i) for i in range(n))
            ok = ok and mix_cost(d, rmix(n, zeros=True)) == sw
        check(ok)
        check(m <= mix_cost(s, pi) <= v)

    section("joint_liquidity_witness")
    jmk = Market(sigma=Fr(6), w=Fr(1, 2), beta=Fr(1, 2), k=Fr(3), d=2, v=Fr(12), F=Fr(6),
                 V=Fr(1), eta=Fr(1, 2), lam=Fr(3), inf=Fr(1), delta=Fr(4), c=Fr(1, 2),
                 b=Fr(37, 20), rho=Fr(1, 8), phi=Fr(1, 10), n=2)
    om = list(itertools.product((False, True), repeat=jmk.n))
    pi = [Fr(1, 4)] * len(om)
    check(len(om) == 4 and sum(pi) == 1 and all(p >= 0 for p in pi))
    for _ in range(40):
        theta = [rpos(), rpos()]                               # fixed 2-grade basket (card == jmk.n)
        check(len(theta) == jmk.n)
        p_spot = [[theta[i] * (8 + (jmk.delta if w[i] else -jmk.delta)) for i in range(jmk.n)]
                  for w in om]
        d_cost = [unit_cost(p_spot[idx], theta, [Fr(0)] * jmk.n) for idx in range(len(om))]
        S_ctd = [min(dc) for dc in d_cost]
        for idx, w in enumerate(om):
            check(d_cost[idx] == [8 + (jmk.delta if w[i] else -jmk.delta) for i in range(jmk.n)])
            check(S_ctd[idx] == 8 + (jmk.delta if all(w) else -jmk.delta))
            check(S_ctd[idx] <= mix_cost(d_cost[idx], rmix(jmk.n, zeros=True)))
            check(all(0 <= d_cost[idx][i] - S_ctd[idx] <= 2 * jmk.delta for i in range(jmk.n)))
            check(Fr(4) <= S_ctd[idx] <= jmk.v and abs(S_ctd[idx] - jmk.F) <= jmk.sigma)
        check(S_ctd[0] == Fr(4) and S_ctd[-1] == jmk.v)
        F_exp = mix_cost(S_ctd, pi)
        check(F_exp == jmk.F and not forward_arbitrage(S_ctd, jmk.F))
        # derive insider directional edges and hedger expected basis from the SAME d_cost and S_ctd
        for g in range(jmk.n):
            up = [S_ctd[idx] for idx, w in enumerate(om) if w[g]]
            dn = [S_ctd[idx] for idx, w in enumerate(om) if not w[g]]
            e_up = sum(up) / len(up) - F_exp
            e_dn = F_exp - sum(dn) / len(dn)
            e_bas = sum(pi[idx] * (d_cost[idx][g] - S_ctd[idx]) for idx in range(len(om)))
            check(e_up == pool_edge(jmk.delta, jmk.n) == Fr(2))
            check(e_dn == pool_edge(jmk.delta, jmk.n) == Fr(2))
            check(e_bas == pool_basis(jmk.delta, jmk.n) == Fr(2))
    # tight support at M = 6, with solvent joint quote h = 1 < derived edge 2
    check(jmk.cover_req() == 6 and jmk.run_req(2) == Fr(11, 2) and jmk.margin_cap() == 6)
    check(jmk.supports(2, Fr(6)))
    net_b = (jmk.b - jmk.phi * Fr(6)) - jmk.rho * Fr(2)
    check(net_b == Fr(1) and mm_volume(Fr(6), Fr(2), Fr(2), net_b, Fr(1)) == Fr(8)
          and mm_profit(Fr(6), Fr(2), Fr(2), jmk.c, net_b, Fr(1)) == Fr(0))
    for _ in range(30):
        M = Fr(6) + random.choice([1, -1]) * Fr(1, random.randint(1, 5000))
        check(not jmk.supports(2, M))
    # by contrast, perfectly comoving two-state prices {2, 10} have derived edge 4 and basis 0,
    # which freezes witness_market(33/20) at M = 4; and raising F above v creates arbitrage
    check(not liquid_brute(Fr(6), Fr(2), Fr(4), Fr(1, 2), Fr(5, 4) - Fr(1, 8) * Fr(0)))
    for _ in range(20):
        rich = Market(**{**jmk.__dict__, "F": jmk.v + rpos()})
        check(rich.supports(2, Fr(6)))
        check(forward_arbitrage([Fr(4), Fr(4), Fr(4), Fr(12)], rich.F))


def lean_theorem_names():
    """Theorem names declared in the Lean sources next to this script (None if absent)."""
    here = os.path.dirname(os.path.abspath(__file__))
    folder = os.path.join(here, "LiquidComputeDerivatives")
    if not os.path.isdir(folder):
        return None
    names = []
    for fn in sorted(os.listdir(folder)):
        if fn.endswith(".lean"):
            with open(os.path.join(folder, fn), encoding="utf-8") as fh:
                for line in fh:
                    mt = re.match(r"^\s*(?:theorem|lemma)\s+([^\s:({\[]+)", line)
                    if mt:
                        names.append(mt.group(1))
    return names


def main():
    m1()
    m2()
    m3()
    m4()
    m5()
    total = sum(COUNTS.values())
    width = max(len(k) for k in COUNTS)
    for name, cnt in COUNTS.items():
        nfail = sum(1 for f in FAILS if f[0] == name)
        print(f"{name:<{width}}  checks={cnt:5d}  failures={nfail}")
    print("-" * (width + 30))
    print(f"theorems covered: {len(COUNTS)}   total checks: {total}   "
          f"min per theorem: {min(COUNTS.values())}   failures: {len(FAILS)}")
    assert all(c > 0 for c in COUNTS.values()), "a theorem has no checks"
    assert total >= 5000, f"only {total} checks"
    declared = lean_theorem_names()
    if declared is not None:
        missing = sorted(set(declared) - set(COUNTS))
        extra = sorted(set(COUNTS) - set(declared))
        assert not missing and not extra, f"name mismatch: missing={missing} extra={extra}"
        print(f"section names match the {len(declared)} Lean theorem names")
    if FAILS:
        for name, detail in FAILS[:20]:
            print("FAIL", name, detail)
        return 1
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
