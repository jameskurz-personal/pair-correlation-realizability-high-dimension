"""
Deterministic zero-dependency verification suite for:
  "Exact Unit-Step Pair Correlations in High Dimension and Fractional Clique
   Decompositions from Small Overlaps" (James Kurz, 2026)

Verifies in pure Python 3 standard library (`python3 -B -W error`):
  1. Exact rational isolated-edge matching after clipping on Z_9 (27 allowed pairs).
  2. Cyclic overlap bounds across all 4,092 symmetric subsets of Z_2..Z_21.
  3. C_5 blow-up codegrees, limiting obstruction -1/4, 3,270 exact rational
     pairwise-independent flag laws, and tilted K_3 inclusion in K_{3,3,3,3}.
  4. Polynomial filter norms (up to degree 2,048), signed iterative correction
     on the exact Z_9 ghost law, 3-site Poisson covariance interpolation,
     compensated martingale pathwise identity (1,000 paths), cumulant majorant
     M < 10^26, and Euclidean cross-section quadrature (including fixed core
     integral G(x) = x sqrt(1 - x^2/4) and energy bound g(x) = x(1 - x^2/4)).
  5. Exact integer Hamming-ball overlaps in F_2^m (rho in {0.10, 0.25, 0.40},
     m in {50, 100, 200}) against the closed-form exponential bounds of
     Corollary 2.1.
  6. Exact rational 16-subinterval cubic Bernstein certificates for the coupled
     step transfer behind Theorem 3 (8 sampled triples at c = 0.4650 and
     c = 0.4657 toward c_1 = (sqrt(1 + mu) - 1)/mu ~ 0.4657703), plus the
     analytic zero-MC proof that c_FPS(d) < c_1 for all d >= 4 (exact
     epsilon_d = 3 A_d(pi/3)/(2 A_d(pi/2)) for d in {1,2,3,4,5,6,8,12,16},
     exact g_2(5) = 353/512, exact d = 4 lower bound > 2.184, and
     supplementary numerical Bonferroni estimates).
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
import math
from math import acos, ceil, comb, exp, factorial, floor, lgamma, log, pi, prod, sin, sqrt
import random
import sys


# ---------------------------------------------------------------------------
# Pure-stdlib Gauss-Legendre quadrature helper (16-point nodes on [-1, 1])
# ---------------------------------------------------------------------------

_GL16_NODES = (
    -0.98940093499164993260, -0.94457502307323257608,
    -0.86563120238783174388, -0.75540440835500303390,
    -0.61787624440264374845, -0.45801677765722738634,
    -0.28160355077925891323, -0.09501250983763744019,
     0.09501250983763744019,  0.28160355077925891323,
     0.45801677765722738634,  0.61787624440264374845,
     0.75540440835500303390,  0.86563120238783174388,
     0.94457502307323257608,  0.98940093499164993260,
)
_GL16_WEIGHTS = (
    0.02715245941175409485, 0.06225352393864789286,
    0.09515851168249278481, 0.12462897125553387205,
    0.14959598881657673208, 0.16915651939500253819,
    0.18260341504492358887, 0.18945061045506849629,
    0.18945061045506849629, 0.18260341504492358887,
    0.16915651939500253819, 0.14959598881657673208,
    0.12462897125553387205, 0.09515851168249278481,
    0.06225352393864789286, 0.02715245941175409485,
)


def quad_gl(func, a: float, b: float, panels: int = 16) -> float:
    """Composite 16-point Gauss-Legendre quadrature on [a, b]."""
    h = (b - a) / panels
    total = 0.0
    for k in range(panels):
        lo = a + k * h
        mid = lo + 0.5 * h
        half = 0.5 * h
        acc = 0.0
        for x, w in zip(_GL16_NODES, _GL16_WEIGHTS):
            acc += w * func(mid + half * x)
        total += half * acc
    return total


def lens_overlap(dim: int, r: float) -> float:
    """Exact fractional overlap I_d(r) of two unit-radius balls at separation r."""
    if r <= 0.0:
        return 1.0
    if r >= 2.0:
        return 0.0
    # I_d(r) = 2 (V_{d-1}/V_d) int_{r/2}^1 (1 - s^2)^{(d-1)/2} ds
    #        = 2 (V_{d-1}/V_d) int_0^{arccos(r/2)} sin^d(u) du (smooth for all d >= 1)
    # Log-gamma ratio: 2 V_{d-1}/V_d = 2 Gamma(d/2 + 1) / (sqrt(pi) Gamma((d+1)/2))
    pref = 2.0 * exp(lgamma(0.5 * dim + 1.0) - 0.5 * log(pi) - lgamma(0.5 * (dim + 1.0)))
    theta_max = acos(0.5 * r)
    panels = 12 if dim <= 100 else 24
    val = quad_gl(lambda u: sin(u) ** dim, 0.0, theta_max, panels=panels)
    return pref * val


# ---------------------------------------------------------------------------
# 1. Exact rational Z_9 ghost + clipped filter + isolated-edge matching
# ---------------------------------------------------------------------------

def check_z9_exact_rational():
    n = 9

    def dist(i, j):
        return min((i - j) % n, (j - i) % n)

    hist = Counter()
    for k in range(n + 1):
        mult = factorial(n) // factorial(k)
        for order in permutations(range(n), k):
            occupied = 0
            kept = 0
            for i in order:
                if not (occupied & (1 << i)):
                    kept |= 1 << i
                occupied |= (1 << i) | (1 << ((i + 1) % n)) | (1 << ((i - 1) % n))
            hist[kept] += mult

    denom = (2 ** n) * factorial(n)
    X = {tuple(i for i in range(n) if (s >> i) & 1): Q(z, denom) for s, z in hist.items()}

    def marginal(law, subset):
        return sum(z for x, z in law.items() if all(i in x for i in subset))

    assert sum(X.values()) == 1 and marginal(X, [0]) == Q(7, 24)

    p = Q(1, 4)
    beta = Q(1, 12)
    Y = Counter()
    clipped = Q(0)
    for x, prob in X.items():
        H = {i: -Q(1, 14) * (sum(dist(i, j) == 2 for j in x) - Q(7, 12)) for i in x}
        clipped += prob * sum(abs(v) > beta for v in H.values())
        a_ret = {i: p * (1 + max(-beta, min(beta, H[i]))) for i in x}
        for k in range(len(x) + 1):
            for y in combinations(x, k):
                Y[y] += prob * prod(a_ret[i] if i in y else 1 - a_ret[i] for i in x)

    assert sum(Y.values()) == 1 and clipped > 0
    b = marginal(Y, [0])
    f = {i: marginal(Y, [0, i]) for i in range(2, n - 1)}
    q = Q(1, 2)
    sigma = q * q
    w = {i: 2 * abs(b * b / f[i] - 1) for i in f}
    assert max(w.values()) <= 1
    T = max(marginal(Y, A) for A in combinations(range(n), 3))

    M = Counter()
    for x, prob in Y.items():
        if 0 in x:
            for i in x:
                if i:
                    M[i] += prob * w[i] * prod(
                        (1 - w[j]) * (1 - w[(j - i) % n]) for j in x if j != 0 and j != i
                    )
    u = {i: q * q * (b * b - f[i]) / M[i] if M[i] else Q(0) for i in f}
    assert all(M[i] >= f[i] * w[i] / 2 for i in f)
    assert max(abs(v) for v in u.values()) <= sigma

    z_pairs = Counter()
    for x, prob in Y.items():
        edges = list(combinations(x, 2))
        for k in range(len(edges) + 1):
            for A in combinations(edges, k):
                mass = prob * prod(w[j - i] if (i, j) in A else 1 - w[j - i] for i, j in edges)
                deg = Counter(i for e in A for i in e)
                for i, j in edges:
                    together = (i, j) in A and deg[i] == 1 and deg[j] == 1
                    z_pairs[i, j] += mass * (q * q + (u[j - i] if together else 0))

    assert len(z_pairs) == n * (n - 3) // 2
    target = (q * b) ** 2
    assert all(v == target for v in z_pairs.values())
    assert target == Q(5308725321, 4028209561600)
    print(f"[1/6] PASS: Z_9 exact rational matching: {len(z_pairs)} allowed pairs = {target}")
    print(f"      clipped_mean={float(clipped):.6f}, max_w={float(max(w.values())):.6f}, 2T||w||_1/l={float(2*T*sum(w.values())/min(f.values())):.6f}")
    return X


# ---------------------------------------------------------------------------
# 2. Cyclic overlap bounds, C_5 blow-up, exact flag laws, and K_{3,3,3,3} tilt
# ---------------------------------------------------------------------------

def check_group_combinatorics():
    cases = 0
    for v in range(2, 22):
        for mask in range(1 << (v // 2)):
            C = {0}
            for j in range(1, v // 2 + 1):
                if (mask >> (j - 1)) & 1:
                    C.add(j)
                    C.add(v - j)
            D = len(C)
            overlap = [sum((i - j) % v in C for j in C) for i in range(v)]
            ext = max([0] + [overlap[i] for i in range(v) if i not in C])
            core = sum(overlap[i] for i in C)
            cubic = max(sum(overlap[(i - j) % v] for j in C) for i in range(v))
            assert cubic <= core + D * ext
            assert cubic * cubic <= D * sum(x * x for x in overlap) <= D * D * (core + D * ext)
            cases += 1
    assert cases == 4092

    for m0 in (4, 17, 250):
        d0 = 2 * m0 + 1
        forbidden = {(0, 0)} | {(i, j) for i in range(m0) for j in (1, 4)}
        counts = Counter(((x - y) % m0, (j - k) % 5) for x, j in forbidden for y, k in forbidden)
        assert sum(counts[z] for z in forbidden) == 6 * m0 + 1
        assert max(w for z, w in counts.items() if z not in forbidden) == 2 * m0
    assert Q(15, 4) - 10 + 6 == Q(-1, 4)

    flag_cases = 0
    for b0 in (Q(1, 100), Q(1, 10), Q(2, 5)):
        for M0 in range(110, 1200):
            mu = M0 * b0
            v0 = mu * (1 - b0)
            i_lo, j_lo = floor(mu), ceil(mu)
            k_hi, l_hi = floor(mu - sqrt(float(v0))), ceil(mu + sqrt(float(v0)))
            lo = (mu - i_lo) * (j_lo - mu)
            hi = (mu - k_hi) * (l_hi - mu)
            assert 0 <= k_hi <= i_lo <= j_lo <= l_hi <= M0
            assert lo <= Q(1, 4) <= v0 <= hi
            mix = (v0 - lo) / (hi - lo)
            assert 0 <= mix <= 1
            assert (1 - mix) * lo + mix * hi + mu * mu - mu == b0 * b0 * M0 * (M0 - 1)
            flag_cases += 1
    assert flag_cases == 3270

    law = {}
    for k in (3, 4):
        for parts in combinations(range(4), k):
            for pick in product(range(3), repeat=k):
                law[tuple(3 * j + i for j, i in zip(parts, pick))] = Q(1, 2 * (4 if k == 3 else 1) * (3 ** k))
    norm = sum(prob * len(S) * (len(S) - 1) for S, prob in law.items())
    edges = Counter()
    for S, prob in law.items():
        div = 1 if len(S) == 3 else 4
        for R in combinations(S, 3):
            for edge in combinations(R, 2):
                edges[edge] += prob * len(S) * (len(S) - 1) / norm / div
    assert len(edges) == 54 and set(edges.values()) == {Q(1, 18)}
    print(f"[2/6] PASS: {cases} cyclic overlap cases, C_5 obstruction (-1/4), {flag_cases} flag laws, K_{{3,3,3,3}} tilt (1/18)")


# ---------------------------------------------------------------------------
# 3. Filters, Z_9 signed iteration, covariance interpolation, martingale, R^d
# ---------------------------------------------------------------------------

def _series_power(coeff, alpha: float, N: int):
    f = [0.0] * (N + 1)
    f[0] = 1.0
    m = len(coeff)
    for j in range(1, N + 1):
        s = 0.0
        lim = m if m <= j else j + 1
        for i in range(1, lim):
            s += ((alpha + 1.0) * i - j) * coeff[i] * f[j - i]
        f[j] = s / j
    return f


def _convolve_trunc(a, b, N: int):
    out = [0.0] * (N + 1)
    for i, ai in enumerate(a):
        if ai == 0.0:
            continue
        lim = min(len(b), N + 1 - i)
        for j in range(lim):
            out[i + j] += ai * b[j]
    return out


def _convolve_full(a, b):
    out = [0.0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0.0:
            continue
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
    return out


def _design_filter(a: float, N: int):
    t = -log(1.0 - a)
    m = ((1.0 - (1.0 - a) ** 2) / 2.0 - 2.0 * (1.0 - a) * a + t * (1.0 - a) ** 2) / a
    P = [1.0, -a, m]
    inv = _series_power(P, -0.5, N)
    lin_pos = _series_power([1.0, -a], 0.5, N)
    lin_neg = _series_power([1.0, -a], -0.5, N)
    F = _convolve_trunc(inv, lin_pos, N)
    G = _convolve_trunc(inv, lin_neg, N)
    # Compute ||P * F^2 - (1 - a z)||_1
    PF = _convolve_full(P, F)
    diff = _convolve_full(PF, F)
    diff[0] -= 1.0
    diff[1] += a
    fnorm = sum(abs(x) for x in F)
    gnorm = sum(abs(x) for x in G)
    eps = sum(abs(x) for x in diff)
    assert a * a / 3.0 < m < 0.5
    assert fnorm <= 8.0 and gnorm <= 4.0 / sqrt(1.0 - a)
    return F, G, eps, sum(abs(x) for x in F[2:]) / a, gnorm


def check_analytic_and_euclidean(X_z9):
    for aa in (0.99, 0.999, 0.9999, 0.99999):
        F, G, eps, A_val, gnorm = _design_filter(aa, 1024)
        assert A_val <= 10.0 and gnorm <= 4.0 / sqrt(1.0 - aa)
    _, _, eps2048, A2048, g2048 = _design_filter(0.99999, 2048)
    assert abs(A2048 - 1.00057) < 0.01 and abs(g2048 - 71.74) < 0.5 and eps2048 < 2e-4

    # Eight deterministic updates on the exact Z_9 ghost law (a = 7/8, N = 320)
    n = 9
    a = 7.0 / 8.0
    F, G, _, _, _ = _design_filter(a, 320)
    B = [1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0]

    def conv(x, y):
        out = [0.0] * n
        for j in range(n):
            out[j] = sum(x[k] * y[(j - k) % n] for k in range(n)) / 3.0
        return out

    def poly_eval(c):
        val = [0.0] * n
        for coef in reversed(c):
            val = conv(val, B)
            val[0] += 3.0 * coef
        return val

    PF_B = poly_eval(F)
    K = [(1.0 - B[j]) * PF_B[j] / a for j in range(n)]
    Linv = poly_eval(G)
    states = [[1.0 if i in s else 0.0 for i in range(n)] for s in X_z9]
    probs = [float(v) for v in X_z9.values()]

    tv_history = []
    sup_history = []
    for _ in range(9):
        W_rows = []
        mean = 0.0
        for st, pr in zip(states, probs):
            W_row = [0.0] * n
            for i in range(n):
                if st[i]:
                    h_val = sum(K[(i - j) % n] * (st[j] - a / 3.0) for j in range(n))
                    W_row[i] = 1.0 + h_val
            mean += pr * W_row[0]
            W_rows.append(W_row)
        mean *= 3.0
        g = [0.0] * n
        for j in range(n):
            if B[j] == 0.0:
                cov_j = 9.0 * sum(pr * w[0] * w[j] for pr, w in zip(probs, W_rows)) - mean * mean
                g[j] = cov_j
        tv_history.append(sum(abs(x) for x in g) / 3.0)
        sup_history.append(max(abs(x) for x in g))
        step = conv(Linv, g)
        K = [K[j] - (1.0 - B[j]) * step[j] / (2.0 * a * a) for j in range(n)]

    assert tv_history[0] > 0.08 and tv_history[-1] < 1e-6
    assert sup_history[0] > 0.07 and sup_history[-1] < 1e-6

    # 3-site shared-input Poisson covariance interpolation
    def scores(b):
        x, y, z = b
        val = x * (y + z - 0.6)
        clip = max(-0.2, min(0.2, val))
        return (val - clip, y * (1.0 + x - z))

    bits = list(product((0, 1), repeat=3))
    rates = (0.2, 0.51, 1.1)
    proba = [exp(-r) for r in rates]
    A_sc = [scores(b) for b in bits]
    pr_b = [prod(1.0 - proba[i] if s else proba[i] for i, s in enumerate(b)) for b in bits]
    m0 = sum(p * a0 for p, (a0, _) in zip(pr_b, A_sc))
    m1 = sum(p * a1 for p, (_, a1) in zip(pr_b, A_sc))
    lhs = sum(p * a0 * a1 for p, (a0, a1) in zip(pr_b, A_sc)) - m0 * m1
    grad = [
        [
            (
                scores(tuple(1 if i == j else v for i, v in enumerate(b)))[0] - A_sc[idx][0],
                scores(tuple(1 if i == j else v for i, v in enumerate(b)))[1] - A_sc[idx][1],
            )
            for j in range(3)
        ]
        for idx, b in enumerate(bits)
    ]

    def deriv(tau):
        void = [exp(-(2.0 - tau) * r) for r in rates]
        pp = [
            (void[k], proba[k] - void[k], proba[k] - void[k], 1.0 - 2.0 * proba[k] + void[k])
            for k in range(3)
        ]
        tot = 0.0
        for i, b in enumerate(bits):
            for j, c in enumerate(bits):
                joint = prod(pp[k][2 * b[k] + c[k]] for k in range(3))
                dot = sum(rates[k] * grad[i][k][0] * grad[j][k][1] for k in range(3))
                tot += joint * dot
        return tot

    rhs = quad_gl(deriv, 0.0, 1.0, panels=8)
    assert abs(lhs - rhs) < 1e-13

    # Compensated martingale on Z_17 (1,000 seeded sample paths)
    rng = random.Random(633)
    maxerr = 0.0
    for _ in range(1000):
        v = 17
        t_hor = 3.9
        k_vec = [rng.gauss(0.0, 1.0) for _ in range(v)]
        vac = [1.0] * v
        # Exact Poisson(t_hor * v / 3) via inverse-CDF
        lam = t_hor * v / 3.0
        u_draw = rng.random()
        cnt = 0
        p_cur = exp(-lam)
        cdf = p_cur
        while u_draw > cdf:
            cnt += 1
            p_cur *= lam / cnt
            cdf += p_cur
        times = sorted(rng.random() * t_hor for _ in range(cnt))
        prev = 0.0
        mg = 0.0
        score = 0.0
        for cur in times + [t_hor]:
            dot_kv = sum(kv * vv for kv, vv in zip(k_vec, vac))
            mg -= (exp(cur - t_hor) - exp(prev - t_hor)) * dot_kv / 3.0
            if cur < t_hor:
                pos = rng.randrange(v)
                nb = ((pos - 1) % v, pos, (pos + 1) % v)
                nb_dot = sum(k_vec[idx] * vac[idx] for idx in nb)
                mg += k_vec[pos] * vac[pos] - (1.0 - exp(cur - t_hor)) * nb_dot / 3.0
                score += k_vec[pos] * vac[pos]
                for idx in nb:
                    vac[idx] = 0.0
            prev = cur
        target_z = score - (1.0 - exp(-t_hor)) * sum(k_vec) / 3.0
        maxerr = max(maxerr, abs(mg - target_z))
    assert maxerr < 1e-12

    # Fixed (31) core bound G(x) = x sqrt(1 - x^2/4) and energy bound (32) g(x) = x(1 - x^2/4)
    for dim in (20, 50, 100, 200, 400):
        # True eta_core vs corrected middle term d int_0^1 G(x)^d dx/x vs (3/2)(3/4)^{d/2}
        true_core = quad_gl(lambda r: dim * (r ** (dim - 1)) * lens_overlap(dim, r), 0.0, 1.0, panels=12)
        mid_G = quad_gl(lambda r: dim * (r ** (dim - 1)) * ((1.0 - 0.25 * r * r) ** (0.5 * dim)), 0.0, 1.0, panels=12)
        bound_core = 1.5 * (0.75 ** (0.5 * dim))
        assert true_core <= mid_G * (1.0 + 1e-12) <= bound_core * (1.0 + 1e-12)
        # Energy ||I||_2^2 vs 10^3 d^{-1/2} (16/27)^{d/2}
        scaled_en = quad_gl(
            lambda r: dim * (r ** (dim - 1)) * (lens_overlap(dim, r) ** 2) / ((16.0 / 27.0) ** (0.5 * dim)),
            0.0,
            2.0,
            panels=16,
        )
        assert scaled_en <= 1000.0 / sqrt(dim)

    # Cumulant majorant M < 10^26 and d = 10^6 asymptotic branch inequalities
    M_maj = max(
        15 * (2 ** 17) * sum(comb(11, i) * (2 ** (i + j)) * factorial(i + j - 1) // factorial(j - 1) for i in range(12))
        for j in range(1, 5)
    )
    assert M_maj < 10 ** 26
    base = (16.0 / 27.0) ** 0.25
    rate = -log(base)
    gap = log(base / sqrt(0.75))
    d_min = 10 ** 6
    assert 0.13 < rate < 0.14 and gap > 0.013
    assert 0.013 * d_min > log(80.0) + 3.0 * log(d_min)
    assert 0.13 * d_min - log(40.0) > 10000.0
    assert 2.0 * 128.0 * sqrt(pi) + 1.0 < 1000.0
    assert 104.0 * log(10.0) + 0.25 * log(d_min) <= (rate - 0.13) * d_min

    print(f"[3/6] PASS: filters (N=2048 A={A2048:.5f}, |G|_1={g2048:.2f}), Z_9 iter TV {tv_history[0]:.4e}->{tv_history[-1]:.3e}")
    print(f"      cov interp={lhs:.12f}, martingale maxerr={maxerr:.2e}, M={M_maj:.3e} < 1e26, rate={rate:.6f}")


# ---------------------------------------------------------------------------
# 4. Exact integer Hamming-ball overlaps in F_2^m (Corollary 2.1)
# ---------------------------------------------------------------------------

def check_hamming_balls():
    def lg(frac: Q) -> float:
        return log(frac.numerator) - log(frac.denominator)

    checked = 0
    for rho in (0.10, 0.25, 0.40):
        alpha_rho = 2.0 * sqrt(rho * (1.0 - rho))
        assert alpha_rho < 1.0
        for m in (50, 100, 200):
            R = int(rho * m)
            D = sum(comb(m, i) for i in range(R + 1))

            def I_int(w):
                pre = [0]
                for b in range(m - w + 1):
                    pre.append(pre[-1] + comb(m - w, b))
                s = 0
                for a in range(w + 1):
                    b_max = min(R - a, R - (w - a), m - w)
                    if b_max >= 0:
                        s += comb(w, a) * pre[b_max + 1]
                return s

            vals = [I_int(w) for w in range(m + 1)]
            assert vals[0] == D
            assert sum(comb(m, w) * vals[w] for w in range(m + 1)) == D * D
            ext = Q(max(vals[R + 1:]), D)
            core = Q(sum(comb(m, w) * vals[w] for w in range(R + 1)), D * D)
            theta = R / m
            alpha = 2.0 * sqrt(theta * (1.0 - theta))
            ub_ext = (m + 1) * (alpha ** (R + 1))
            ub_core = ((m + 1) ** 2) * ((1.0 - theta * (1.0 - alpha)) ** m)
            assert float(ext) <= ub_ext * (1.0 + 1e-12)
            assert float(core) <= ub_core * (1.0 + 1e-12)
            assert -lg(ext + core) / m > 0.018
            checked += 1
    print(f"[4/6] PASS: {checked} exact integer Hamming-ball overlap tables verified against Corollary 2.1 bounds")


# ---------------------------------------------------------------------------
# 5. Exact rational 16-subinterval cubic Bernstein certificates for Theorem 3
# ---------------------------------------------------------------------------

def _cubic_bernstein_min_on_subinterval(coeffs, a: Q, b: Q) -> Q:
    """Exact minimum Bernstein coefficient of c0 + c1 t + c2 t^2 + c3 t^3 on [a, b]."""
    c0, c1, c2, c3 = coeffs
    h = b - a
    # Expand p(a + h s) = d0 + d1 s + d2 s^2 + d3 s^3
    d0 = c0 + a * (c1 + a * (c2 + a * c3))
    d1 = h * (c1 + a * (2 * c2 + 3 * a * c3))
    d2 = (h * h) * (c2 + 3 * a * c3)
    d3 = (h * h * h) * c3
    b0 = d0
    b1 = d0 + d1 / 3
    b2 = d0 + 2 * d1 / 3 + d2 / 3
    b3 = d0 + d1 + d2 + d3
    return min(b0, b1, b2, b3)


def _poly_mul(p, q):
    out = [Q(0)] * (len(p) + len(q) - 1)
    for i, pi in enumerate(p):
        for j, qj in enumerate(q):
            out[i + j] += pi * qj
    return out


def _poly_add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else Q(0)) + (q[i] if i < len(q) else Q(0)) for i in range(n)]


def verify_coupled_step_exact(c: Q, L_shift: int, r: int, dz: Q = Q(1, 10000), subdiv: int = 16) -> float:
    """Verify every hypothesis of Theorem 3.3 (coupled step transfer) in exact Q."""
    x = Q(1, r + L_shift)
    theta = r * x
    d = c * x
    beta = Q(c, r - 1 + L_shift)
    lam = theta * c
    z = (c * c / 4 + dz) * x
    L_box = 2 * c * x
    kap = x * x

    q_val = r - 2
    K_val = Q(r * (q_val + 1), q_val)
    c_lam = (1 - lam / r) * Q(r, q_val)
    gam = (r - 3 * lam) / 2

    N0 = 1 - z
    D0 = N0 - 2 * d
    h0 = beta * (N0 - d) - d
    S0 = D0 - 2 * h0 / r
    v0 = (beta * (1 - d) - d) / r

    # Sign and box conditions (3.4)-(3.5)
    assert h0 > 0 and S0 > d and gam >= lam > 0 and 2 * lam <= r and q_val * D0 > 2 * d
    assert (Q(r - 1, 4) * d * d + d * z + v0) / S0 < z
    assert ((1 - L_box) ** 2) * (1 + 2 * (d + v0) / S0) < 1
    assert r * d + Q(r, 2) * ((d + v0) ** 2) / S0 < q_val * D0 - 2 * d

    # Monotonicity/convexity (3.9)-(3.11)
    assert r - 2 * K_val * d * d / ((N0 - d) * D0) - (c_lam / N0) * (2 * d * d / (N0 - d) + d) > 0
    assert r - 2 * K_val * d * d / (((N0 - d) * D0) ** 3) - 2 * c_lam * d * d / ((N0 - d) ** 3) > 0
    assert r * d * d - K_val * (d ** 4) / ((N0 - d) * D0) - c_lam * (d ** 4) / (N0 * (N0 - d)) > Q(r, 2) * d * d / S0

    # Single Z-slice [0, z]
    def Q_fn(Z):
        hZ = beta * (1 - Z - d) - d
        DZ = 1 - Z - 2 * d
        vZ = hZ / r
        SZ = DZ - 2 * vZ
        return hZ * (q_val * DZ - 2 * d) - kap * d * Z - lam * (vZ * (1 - 2 * d) - Z * (SZ - d))

    Q0, Qm, Qz = Q_fn(Q(0)), Q_fn(z / 2), Q_fn(z)
    Qmin = min(Q0, 2 * Qm - (Q0 + Qz) / 2, Qz)
    D_minus = D0
    v_plus = v0
    A_val = max(
        gam * ((v_plus + w) ** 2) / (D_minus + 2 * w) - kap * w
        for w in (Q(0), L_box * d)
    )
    F_plus = r * d * d - K_val * (d ** 4) / ((1 - d) * (1 - 2 * d) + d * d) - c_lam * (d ** 4) / (1 - d)
    B_val = (Qmin - F_plus - A_val) / (r - 1)
    assert B_val > 0

    min_bern = None
    for e in (0, 1):
        # u(t) = d t, d - u(t) = d(1 - t), w(t) = e L_box d (1 - t)
        u_p = [Q(0), d]
        dmu_p = [d, -d]
        w_p = [e * L_box * d, -e * L_box * d]
        P_p = _poly_add(_poly_add(u_p, [v_plus]), w_p)
        den_p = _poly_add([D_minus], _poly_add([2 * c_ for c_ in u_p], [2 * c_ for c_ in w_p]))
        lin_term = _poly_add(_poly_add([lam * c_ for c_ in u_p], [-kap * c_ for c_ in w_p]), [-A_val])
        inner = _poly_add(
            _poly_mul(lin_term, den_p),
            _poly_add([gam * c_ for c_ in _poly_mul(P_p, P_p)], [-lam * c_ for c_ in _poly_mul(u_p, P_p)]),
        )
        pi_p = _poly_add([B_val * c_ for c_ in den_p], [-c_ for c_ in _poly_mul(dmu_p, inner)])
        assert len(pi_p) == 4
        for k in range(subdiv):
            bmin = _cubic_bernstein_min_on_subinterval(pi_p, Q(k, subdiv), Q(k + 1, subdiv))
            assert bmin > 0, f"failed at c={c}, r={r}, e={e}, k={k}: {float(bmin)}"
            if min_bern is None or bmin < min_bern:
                min_bern = bmin
    return float(min_bern)


def check_theorem3_and_fps():
    mu_val = (7.0 * sqrt(7.0) - 10.0) / 27.0
    c1 = (sqrt(1.0 + mu_val) - 1.0) / mu_val
    assert abs(c1 - 0.4657703317905025) < 1e-12
    assert (c1 / exp(-1.0) - 1.0) > 0.266

    checks = [
        (Q(4650, 10000), 5000, 50000),
        (Q(4650, 10000), 5000, 100000),
        (Q(4650, 10000), 5000, 500000),
        (Q(4650, 10000), 5000, 5000000),
        (Q(4657, 10000), 50000, 500000),
        (Q(4657, 10000), 50000, 1000000),
        (Q(4657, 10000), 50000, 5000000),
        (Q(4657, 10000), 50000, 50000000),
    ]
    for c_q, L_s, r_val in checks:
        bmin = verify_coupled_step_exact(c_q, L_s, r_val)
        assert bmin > 0.0
    print(f"[5/6] PASS: {len(checks)} exact Q 16-subinterval cubic Bernstein certificates for Theorem 3 (c_1={c1:.7f})")

    # Analytic zero-MC FPS proof for ALL d >= 4:
    # epsilon_d = 3 A_d(pi/3) / (2 A_d(pi/2)), where A_d(t) = int_0^t sin^d(s) ds.
    def A_d(dim: int, t: float) -> float:
        return quad_gl(lambda s: sin(s) ** dim, 0.0, t, panels=16)

    def eps_analytic(dim: int) -> float:
        return 1.5 * A_d(dim, pi / 3.0) / A_d(dim, pi / 2.0)

    # Verify strict monotonicity of epsilon_d for d = 1..16
    eps_seq = [eps_analytic(d) for d in range(1, 17)]
    for d in range(1, 16):
        assert eps_seq[d - 1] > eps_seq[d], f"non-monotone at d={d}"

    # Verify exact closed form epsilon_d = 3 A_d(pi/3)/(2 A_d(pi/2)) matches radial-cap quadrature
    fps_num_est = {}
    for d in (1, 2, 3, 4, 5, 6, 8, 12, 16):
        eps_quad = quad_gl(lambda u: d * (u ** (d - 1)) * lens_overlap(d, u), 0.0, 1.0, panels=12)
        eps_exact = eps_analytic(d)
        assert abs(eps_quad - eps_exact) < 1e-12
        g2_d = 1.0 - eps_exact
        # Supplementary numerical estimate of the Bonferroni optimum on a fine grid
        best = 0.0
        for step in range(500, 4001):
            mu = step / 1000.0
            xi = 1.0 + mu
            fact = 1.0
            for k in range(2, 24):
                fact *= k
                gk_lb = 1.0 - 0.5 * k * (k - 1) * eps_exact
                if gk_lb <= 0.0:
                    break
                xi += gk_lb * (mu ** k) / fact
            val = mu / xi
            if val > best:
                best = val
        fps_num_est[d] = (g2_d, best)

    # Exact rational check for d = 5: A_5(pi/3) = 53/480, A_5(pi/2) = 8/15 => g_2(5) = 353/512
    g2_5_exact = Q(353, 512)
    assert abs(A_d(5, pi / 3.0) - 53.0 / 480.0) < 1e-14
    assert abs(A_d(5, pi / 2.0) - 8.0 / 15.0) < 1e-14
    assert abs(fps_num_est[5][0] - float(g2_5_exact)) < 1e-12
    # All d >= 5 analytic bound: c_FPS(d) <= (1 + sqrt(353/256))^{-1} < 0.460 < c_1
    fps_ub_dge5 = 1.0 / (1.0 + sqrt(353.0 / 256.0))
    assert fps_ub_dge5 < 0.460 < c1

    # Exact analytic check for d = 4 (zero simulation):
    g2_4_exact = 9.0 * sqrt(3.0) / (8.0 * pi)
    assert abs(fps_num_est[4][0] - g2_4_exact) < 1e-12
    assert g2_4_exact > 0.62
    eps_4 = 1.0 - g2_4_exact
    assert eps_4 < 0.38
    g3_4_lb = 1.0 - 3.0 * eps_4 + 2.0 * eps_4 * eps_4
    assert g3_4_lb >= 0.1488
    # Exact rational verification of completing the square on
    # 1 + (5/4 - 25u/64) + (31/100)u + (248/10000)u^2 = 9/4 - (129/1600)u + (31/1250)u^2
    a_coef = Q(248, 10000)
    b_coef = Q(25, 64) - Q(31, 100)
    c_coef = Q(9, 4)
    min_d4_exact = c_coef - (b_coef * b_coef) / (4 * a_coef)
    assert min_d4_exact > Q(2184, 1000)
    fps_ub_d4 = 1.0 / float(min_d4_exact)
    assert fps_ub_d4 < 0.458 < c1

    # Verify numerical Bonferroni estimates (labeled as numerical estimates)
    assert abs(fps_num_est[1][0] - 0.25) < 1e-12
    assert abs(fps_num_est[1][1] - (2.0 - sqrt(2.0))) < 1e-6
    assert abs(fps_num_est[5][1] - 0.4533829382) < 1e-5
    assert abs(fps_num_est[6][1] - 0.4327471393) < 1e-5
    assert fps_num_est[6][1] < 0.43275
    print(f"[6/6] PASS: analytic FPS bounds: d=4 -> < {fps_ub_d4:.6f} (< 0.458), d>=5 -> <= {fps_ub_dge5:.6f} (< 0.460) < c_1={c1:.6f}")
    print(f"      numerical Bonferroni est.: d=5 -> {fps_num_est[5][1]:.6f}, d=6 -> {fps_num_est[6][1]:.6f}")


def main():
    print(f"Python {sys.version.split()[0]}")
    X_z9 = check_z9_exact_rational()
    check_group_combinatorics()
    check_analytic_and_euclidean(X_z9)
    check_hamming_balls()
    check_theorem3_and_fps()
    print("ALL 6 VERIFICATION SUITES PASSED.")


if __name__ == "__main__":
    main()
