"""verify_alt.py -- independent sanity checks for PROOF.md (girao-janzer-janzer-2401-02360-p41, seat 2).

The proof is an asymptotic induction, so it cannot be "replayed" numerically.  This script checks,
with exact brute force and exact/interval-free arithmetic, every ingredient that CAN be checked:

 (1) Lemma 1 (KST counting) on random bipartite graphs at the stated size thresholds (t = 1, 2).
 (2) Lemma 2 (gluing) on random planted instances for (t, s) in {(1,2), (1,3), (2,2), (2,3)},
     validated against the literal definition of Q_m^{t,s}.
 (3) Claims A and B of PROOF.md Section 3.2 in the exact toy model t = 1, s = 2, s_1 = 1
     (where Lemma 1 is trivial, so Claim B holds for the union of ALL cones): on random and structured
     colourings of K_N, N <= 11, for every level l_1, the set Z of vertices outside all level-l_1 cones
     contains no red Q_m with m >= l_1, and the union A of the cones contains no red Q_{m'} with
     l_1 + m' > (longest red Q in the whole colouring).
 (4) The analytic inequalities and constant choices of Sections 3.1-3.2 for several epsilon.

Exit code 0 iff all checks pass.
"""
from __future__ import annotations

import decimal
import itertools
import math
import random
import sys


# ---------------------------------------------------------------- (1) Lemma 1
def check_lemma1(rng: random.Random) -> None:
    for t in (1, 2):
        lam = 0.5
        a = math.ceil(2 * t / lam)
        b = t * math.ceil(2 / lam) ** t
        for _ in range(300):
            A = list(range(a + rng.randint(0, 2)))
            nb = b + rng.randint(0, 2)
            need = math.ceil(lam * len(A))
            nbrs = []
            for _ in range(nb):
                d = rng.randint(need, len(A))
                nbrs.append(set(rng.sample(A, d)))
            found = False
            for Bsub in itertools.combinations(range(nb), t):
                common = set(A)
                for x in Bsub:
                    common &= nbrs[x]
                if len(common) >= t:
                    found = True
                    break
            assert found, "Lemma 1 failed"


# ---------------------------------------------------------------- (2) Lemma 2
def is_Q(seq, t, s, red) -> bool:
    """Literal definition of a red Q_m^{t,s}: seq = list of vertex lists."""
    m = len(seq)
    if m < 2:
        return False
    if len(seq[0]) != s or len(seq[-1]) != s:
        return False
    if any(len(x) != t for x in seq[1:-1]):
        return False
    for i in range(m - 1):
        if not max(seq[i]) < min(seq[i + 1]):
            return False
    for x in seq:
        for u, v in itertools.combinations(sorted(x), 2):
            if not red[u][v]:
                return False
    for i in range(m - 1):
        for u in seq[i]:
            for v in seq[i + 1]:
                if not red[u][v]:
                    return False
    return True


def check_lemma2(rng: random.Random) -> None:
    for (t, s) in ((1, 2), (1, 3), (2, 2), (2, 3)):
        for _ in range(200):
            m = rng.randint(2, 4)
            mp = rng.randint(2, 4)
            sizeS = rng.randint(t, s + 1)
            sizes = [s] + [t] * (m - 2) + [sizeS] + [s] + [t] * (mp - 2) + [s]
            pos = 0
            sets = []
            for sz in sizes:
                pos += rng.randint(0, 1)          # optional gap vertex
                sets.append(list(range(pos, pos + sz)))
                pos += sz
            n = pos + 1
            red = [[rng.random() < 0.5 for _ in range(n)] for _ in range(n)]

            def setred(u, v):
                red[u][v] = red[v][u] = True

            tail = sets[:m]            # X_1..X_{m-1}, S
            Q = sets[m:]               # Y_1..Y_{m'}
            for grp in (tail, Q):
                for x in grp:
                    for u, v in itertools.combinations(x, 2):
                        setred(u, v)
                for i in range(len(grp) - 1):
                    for u in grp[i]:
                        for v in grp[i + 1]:
                            setred(u, v)
            for i in range(n):
                for j in range(i):
                    red[i][j] = red[j][i]
            U = rng.sample(tail[-1], t)
            Up = rng.sample(Q[0], t)
            for u in U:
                for v in Up:
                    setred(u, v)
            assert is_Q(Q, t, s, red)
            glued = tail[:-1] + [sorted(U), sorted(Up)] + Q[1:]
            assert len(glued) == m + mp
            assert is_Q(glued, t, s, red), "Lemma 2 failed"


# ---------------------------------------------------------------- (3) toy model t=1, s=2
def toy_levels(red, verts):
    """t=1, s=2.  Restricted to the ordered vertex list `verts`.
    f1[v] = max length m of a red tail X_1 < ... < X_{m-1} < {v}  (0 if none),
    rho   = max length of a red Q_m^{1,2} (0 if none)."""
    f1 = {v: 0 for v in verts}
    for iv, v in enumerate(verts):
        best = 0
        left = verts[:iv]
        # m = 2: X_1 = red pair {a<b}, both red to v
        for ia in range(len(left)):
            a = left[ia]
            if not red[a][v]:
                continue
            for b in left[ia + 1:]:
                if red[a][b] and red[b][v]:
                    best = max(best, 2)
        # step: previous singleton u
        for u in left:
            if red[u][v] and f1[u] >= 2:
                best = max(best, f1[u] + 1)
        f1[v] = best
    rho = 0
    for ic, c in enumerate(verts):
        for d in verts[ic + 1:]:
            if not red[c][d]:
                continue
            left = verts[:ic]
            # preceded directly by X_1 = red pair, complete to {c,d}
            for ia in range(len(left)):
                a = left[ia]
                if not (red[a][c] and red[a][d]):
                    continue
                for b in left[ia + 1:]:
                    if red[a][b] and red[b][c] and red[b][d]:
                        rho = max(rho, 2)
            for u in left:
                if f1[u] >= 2 and red[u][c] and red[u][d]:
                    rho = max(rho, f1[u] + 1)
    return f1, rho


def check_toy(rng: random.Random) -> int:
    tested = 0
    for trial in range(2500):
        N = rng.randint(6, 11)
        p = rng.choice([0.35, 0.5, 0.65, 0.8, 0.9])
        mode = trial % 4
        red = [[False] * N for _ in range(N)]
        for u in range(N):
            for v in range(u + 1, N):
                if mode == 0:
                    c = rng.random() < p
                elif mode == 1:                      # block structure (E-S blocks, noisy)
                    c = (u // 3 == v // 3) ^ (rng.random() < 0.1)
                elif mode == 2:                      # half-graph structure, noisy
                    c = (u % 4 < v % 4) ^ (rng.random() < 0.1)
                else:                                # dense red
                    c = rng.random() < 0.92
                red[u][v] = red[v][u] = c
        verts = list(range(N))
        f1, rho = toy_levels(red, verts)
        if rho < 4:
            continue
        for l1 in range(2, rho):                     # levels 2 <= l1 <= rho-1
            # witnesses: singletons {x} with f1[x] >= l1 (every witness S contains such x, and
            # C(S) is contained in the union of the cones of its singletons when lambda*|S| <= 1)
            A = set()
            for x in verts:
                if f1[x] >= l1:
                    for v in range(x + 1, N):
                        if red[x][v]:
                            A.add(v)
            Z = [v for v in verts if v not in A]
            _, rhoZ = toy_levels(red, Z)
            assert rhoZ < l1, ("Claim A failed", N, l1, rhoZ)
            Al = sorted(A)
            _, rhoA = toy_levels(red, Al)
            # Claim B: a red Q_{m'} inside A glues with a level->=l1 tail: l1 + m' <= rho
            assert rhoA == 0 or l1 + rhoA <= rho, ("Claim B failed", N, l1, rhoA, rho)
            tested += 1
    return tested


# ---------------------------------------------------------------- (4) arithmetic
def check_arithmetic() -> None:
    rng = random.Random(7)
    for eps in (0.02, 0.05, 0.1, 0.25, 0.5, 0.75, 1.0):
        theta = 0.5 * 4 ** (-1 / eps)
        assert theta <= 1 / 8 + 1e-15
        assert abs((2 * theta) ** eps - 0.25) < 1e-12
        eta = theta / 16
        p0 = eta / 4
        lam = p0 / 2
        logK = ((1 + eps) / eps) * math.log(8 / eta)          # K = ceil(exp(logK)) >= exp(logK)
        # 8 K^{-eps/(1+eps)} <= eta
        assert math.log(8) - (eps / (1 + eps)) * logK <= math.log(eta) + 1e-9
        # M > 8K/(p0*eta)  =>  N/M < p0*eta*N/(8K) < (p0/2)*(eta*N/(2K))
        # (p0 - lam)/(1 - lam) >= p0/2
        assert (p0 - lam) / (1 - lam) >= p0 / 2
        # 2 p0 w / (1-lam) bound: p0/(1-lam) <= 2 p0
        assert p0 / (1 - lam) <= 2 * p0
        # theta is astronomically small for small eps: use 250-digit decimals for these checks
        decimal.getcontext().prec = 250
        Dm = decimal.Decimal
        d_eps = Dm(str(eps))
        d_theta = (Dm(4) ** (Dm(-1) / d_eps)) / 2
        d_eta = d_theta / 16
        slack = Dm(10) ** -200                      # relative rounding slack
        for i in range(0, 101):
            th1 = d_theta * (1 + Dm(i) / 100)        # theta_1 in [theta, 2 theta]
            a_pow = th1 ** (1 + d_eps)               # theta_1^{1+eps}
            b_pow = (1 - th1) ** (1 + d_eps)         # (1-theta_1)^{1+eps}
            assert a_pow <= (th1 / 4) * (1 + slack)
            assert b_pow <= (1 - th1) * (1 + slack)
            # Case I:  a_pow + b_pow <= 1 - (3/4) theta_1 < 1 - eta
            assert a_pow + b_pow <= (1 - Dm(3) * th1 / 4) * (1 + slack)
            assert 1 - Dm(3) * th1 / 4 < (1 - d_eta) * (1 - slack)
            # Case II: 2 a_pow + b_pow + 4 eta <= 1 - theta_1/4 < 1
            case2 = 2 * a_pow + b_pow + 4 * d_eta
            assert case2 <= (1 - th1 / 4) * (1 + slack)
            assert case2 < 1
        for k in range(2, 2000):
            assert (k + 1) ** (1 + eps) <= 4 * k ** (1 + eps)
        for n in range(3, 2000):
            assert 4 * (1 - 1 / n) ** (1 + eps) >= 1
        for _ in range(20000):
            x = math.exp(rng.uniform(-30, 30))
            y = math.exp(rng.uniform(-30, 30))
            assert min(x, y) <= x ** (1 / (1 + eps)) * y ** (eps / (1 + eps)) * (1 + 1e-9)
        # sum of psi bound: n * (4 D l^{1+eps})^{1/(1+eps)} * (2G/K)^{eps/(1+eps)} <= 8 G K^{-eps/(1+eps)}
        for _ in range(2000):
            D = math.exp(rng.uniform(0, 20))
            l = rng.randint(2, 10 ** 6)
            n = rng.randint(3, 10 ** 6)
            G = D * (l * n) ** (1 + eps)
            lhs_log = (math.log(n) + (math.log(4 * D) + (1 + eps) * math.log(l)) / (1 + eps)
                       + (eps / (1 + eps)) * (math.log(2 * G) - logK))
            rhs_log = math.log(8 * G) - (eps / (1 + eps)) * logK
            assert lhs_log <= rhs_log + 1e-9
    # Lemma 1 product inequality
    for t in range(1, 6):
        for lam_inv in (2, 3, 5, 10, 40):
            lam = 1 / lam_inv
            for a in range(math.ceil(2 * t / lam), math.ceil(2 * t / lam) + 60):
                m = math.ceil(lam * a)
                ratio = math.comb(m, t) / math.comb(a, t)
                assert ratio >= (lam / 2) ** t * (1 - 1e-12)
    # (Q1)/(Q2) vertex counts
    for t in range(1, 6):
        for s in range(t, 12):
            for m in range(2, 30):
                assert 2 * s + (m - 2) * t >= m
                assert 2 * s + (m - 2) * t <= m * s


def main() -> int:
    rng = random.Random(20261204)
    check_lemma1(rng)
    check_lemma2(rng)
    tested = check_toy(rng)
    assert tested > 500, tested
    check_arithmetic()
    print(f"verify_alt: all checks passed (toy-model (colouring, level) pairs tested: {tested})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
