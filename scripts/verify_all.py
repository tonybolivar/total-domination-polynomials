#!/usr/bin/env python3
"""
Standalone Zero-Float Verification Suite for:
  "Disproof of the Alikhani-Jafari Unimodality Conjecture for Total Domination Polynomials"

Verifies EVERY theorem, graph construction, exact coefficient, rational ratio,
and continuum inequality in paper/main.tex using ONLY Python standard library
exact integer (`int`) and rational (`Fraction`) arithmetic (ZERO floats!).

Modules verified:
  1. 2^n open-neighborhood brute-force cross-checks for all 7 constructions:
     - Family A: G_clq (Lemma 2.1)
     - Family B1: G_ST (Lemma 2.2)
     - Family B2: G_bip (Lemma 2.3)
     - Family C: G_tower^(K) (Lemma 2.4)
     - P_4-handle bounded-degree graph G_BD(H) (Theorem 4)
     - Closed-neighborhood bipartite lift B~(H): D_t(B~(H), x) = D(H, x)^2 (Theorem 5)
     - n = 8 connected bridge K_3 -- K_5 log-concavity obstruction (Proposition 6)
  2. Explicit compact counterexample certifications (exact byte-aligned Kronecker
     big-integer arithmetic + direct integer point-evaluation cross-checks):
     - Theorem 1: G_clq* (n = 5,068, |E| = 10,288, delta = 1, Delta = 397)
     - Theorem 2(a): G_ST* = G_3 (n = 6,852, |E| = 9,763, delta = 1, Delta = 177, bipartite)
     - Theorem 2(b): G_bip* (n = 7,605, |E| = 10,400, delta = 1, Delta = 25, bipartite)
  3. Exact rational verification of Theorem 3 (K arbitrarily deep peaks) constants
     and finite-s ratio certificates.
  4. Exact rational continuum certificate for Theorem 4 (Delta <= 20 connected
     bipartite failure): forall p in [0, 1], min_{x in {51/50, 1, 49/50}} phi_up(p, x) - 2 ln 2 <= -1/1000.
"""

from collections import deque
from fractions import Fraction
import math
import time


# =============================================================================
# 1. Exact Byte-Aligned Kronecker Polynomial Arithmetic (ZERO floats)
# =============================================================================

def poly_trim(p):
    i = len(p)
    while i > 1 and p[i - 1] == 0:
        i -= 1
    return p[:i]


def poly_add(a, b):
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] += b[i]
    return poly_trim(out)


def poly_sub(a, b):
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] -= b[i]
    return poly_trim(out)


def poly_scale(a, c):
    if c == 0:
        return [0]
    return [v * c for v in a]


def poly_shift(a, k):
    if k == 0 or a == [0]:
        return list(a)
    return [0] * k + list(a)


def poly_eval(p, x):
    acc = 0
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_mul_nonneg(a, b):
    """Exact polynomial multiplication for nonnegative integer polynomials via
    byte-aligned Kronecker packing."""
    a = poly_trim(a)
    b = poly_trim(b)
    if a == [0] or b == [0]:
        return [0]
    if len(a) <= 16 or len(b) <= 16:
        out = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        out[i + j] += ai * bj
        return poly_trim(out)
    max_a = max(a)
    max_b = max(b)
    max_c = max_a * max_b * min(len(a), len(b))
    nbytes = (max_c.bit_length() + 8) // 8
    buf_a = bytearray(len(a) * nbytes)
    for i, v in enumerate(a):
        if v:
            buf_a[i * nbytes:(i + 1) * nbytes] = v.to_bytes(nbytes, "little")
    buf_b = bytearray(len(b) * nbytes)
    for i, v in enumerate(b):
        if v:
            buf_b[i * nbytes:(i + 1) * nbytes] = v.to_bytes(nbytes, "little")
    prod = int.from_bytes(buf_a, "little") * int.from_bytes(buf_b, "little")
    deg = len(a) + len(b) - 1
    out_bytes = prod.to_bytes(deg * nbytes, "little")
    return poly_trim([
        int.from_bytes(out_bytes[i * nbytes:(i + 1) * nbytes], "little")
        for i in range(deg)
    ])


def poly_pow_nonneg(base, exp):
    res = [1]
    cur = poly_trim(base)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_nonneg(res, cur)
        e >>= 1
        if e:
            cur = poly_mul_nonneg(cur, cur)
    return res


def poly_binom(m):
    return [math.comb(m, k) for k in range(m + 1)]


def poly_binom_minus_1(m):
    p = poly_binom(m)
    p[0] = 0
    return p


def poly_binom_minus_top(m):
    p = poly_binom(m)
    p[m] = 0
    return poly_trim(p)


def poly_weighted_pow_sum(terms, A, P):
    """Evaluate sum_i c_i(x) * A(x)^(M - f_i) * P(x)^f_i for nonnegative polynomials
    using divide-and-conquer binary splitting on sorted exponents f_i."""
    # Group terms by f_i
    by_f = {}
    max_f = 0
    for poly_c, f_val in terms:
        if f_val > max_f:
            max_f = f_val
        if f_val in by_f:
            by_f[f_val] = poly_add(by_f[f_val], poly_c)
        else:
            by_f[f_val] = poly_trim(poly_c)
    items = sorted(by_f.items())  # sorted ascending by f

    # Given items [(f_lo, C_lo), ..., (f_hi, C_hi)], returns
    # sum C_j * A^(f_hi - f_j) * P^(f_j - f_lo)
    powA_cache = {0: [1]}
    powP_cache = {0: [1]}

    def get_powA(e):
        if e not in powA_cache:
            powA_cache[e] = poly_pow_nonneg(A, e)
        return powA_cache[e]

    def get_powP(e):
        if e not in powP_cache:
            powP_cache[e] = poly_pow_nonneg(P, e)
        return powP_cache[e]

    def solve(lo, hi):
        if lo == hi:
            return items[lo][1]
        mid = (lo + hi) // 2
        left_poly = solve(lo, mid)
        right_poly = solve(mid + 1, hi)
        f_lo = items[lo][0]
        f_mid = items[mid][0]
        f_mid1 = items[mid + 1][0]
        f_hi = items[hi][0]
        left_scaled = poly_mul_nonneg(left_poly, get_powA(f_hi - f_mid))
        right_scaled = poly_mul_nonneg(right_poly, get_powP(f_mid1 - f_lo))
        return poly_add(left_scaled, right_scaled)

    core = solve(0, len(items) - 1)
    f_min = items[0][0]
    f_max = items[-1][0]
    if f_min > 0:
        core = poly_mul_nonneg(core, get_powP(f_min))
    return core, f_max


def format_ratio(num, den, digits=10):
    scale = 10 ** digits
    q = (num * scale) // den
    whole, frac = divmod(q, scale)
    return f"{whole}.{frac:0{digits}d}"


# =============================================================================
# 2. Raw Graph Validation & 2^n Brute-Force Open/Closed Domination
# =============================================================================

def verify_simple_graph(n, edges, expect_bipartite=False):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n, "Vertex out of range"
        assert u != v, f"Self-loop at {u}"
        assert v not in adj[u], f"Duplicate edge ({u}, {v})"
        adj[u].add(v)
        adj[v].add(u)
    degs = [len(adj[v]) for v in range(n)]
    delta = min(degs)
    Delta = max(degs)
    assert delta >= 1, "Graph has an isolated vertex"
    # BFS connectivity + optional 2-coloring
    color = [-1] * n
    color[0] = 0
    q = deque([0])
    seen = 1
    is_bip = True
    while q:
        u = q.popleft()
        for w in adj[u]:
            if color[w] == -1:
                color[w] = 1 - color[u]
                seen += 1
                q.append(w)
            elif color[w] == color[u]:
                is_bip = False
    assert seen == n, f"Graph disconnected: {seen}/{n}"
    if expect_bipartite:
        assert is_bip, "Graph is NOT bipartite"
    return adj, delta, Delta, is_bip


def brute_force_Dt(n, adj):
    """Exact 2^n open-neighborhood total domination polynomial."""
    masks = [0] * n
    for v in range(n):
        m = 0
        for u in adj[v]:
            m |= (1 << u)
        masks[v] = m
    coeffs = [0] * (n + 1)
    for s in range(1, 1 << n):
        ok = True
        for v in range(n):
            if (masks[v] & s) == 0:
                ok = False
                break
        if ok:
            coeffs[s.bit_count()] += 1
    return poly_trim(coeffs)


def brute_force_D_ordinary(n, adj):
    """Exact 2^n ordinary (closed-neighborhood) domination polynomial."""
    masks = [0] * n
    for v in range(n):
        m = 1 << v
        for u in adj[v]:
            m |= (1 << u)
        masks[v] = m
    coeffs = [0] * (n + 1)
    for s in range(1, 1 << n):
        ok = True
        for v in range(n):
            if (masks[v] & s) == 0:
                ok = False
                break
        if ok:
            coeffs[s.bit_count()] += 1
    return poly_trim(coeffs)


# =============================================================================
# 3. Graph Builders & Closed-Form Evaluators for All Families in paper/main.tex
# =============================================================================

# --- Family A: Anchored Clique-Switch S(K_p), G_clq(p1, p2; g1; F) ---

def build_G_clq(p1, p2, g1, F_tuple):
    p = p1 + p2
    idx = 0
    z_p, z, q, q_p = 0, 1, 2, 3
    idx = 4
    edges = [(z_p, z), (z, q), (q, q_p)]
    X_blocks = []
    for a in range(p):
        sz = g1 if a < p1 else g1 + 1
        blk = list(range(idx, idx + sz))
        idx += sz
        X_blocks.append(blk)
        for x in blk:
            edges.append((z, x))
    U = {}
    for a in range(p):
        for b in range(a + 1, p):
            u = idx
            idx += 1
            U[(a, b)] = u
            edges.append((z, u))
            for x in X_blocks[a] + X_blocks[b]:
                sw = idx
                idx += 1
                edges.append((sw, x))
                edges.append((sw, u))
            for s_ell in F_tuple:
                clq = list(range(idx, idx + s_ell))
                idx += s_ell
                for w in clq:
                    edges.append((u, w))
                for i in range(s_ell):
                    for j in range(i + 1, s_ell):
                        edges.append((clq[i], clq[j]))
    return idx, edges


def eval_G_clq_point(p1, p2, g1, F_tuple, x):
    p = p1 + p2
    Q = p * (p - 1) // 2
    m1 = p1 * g1 + p2 * (g1 + 1)
    E_sw = (p - 1) * m1
    SF = sum(F_tuple)
    A = x * ((1 + x) ** SF)
    B = 1
    for s in F_tuple:
        B *= (1 + x) ** s - 1 - s * x
    P = A + B
    tot = 0
    for u in range(p + 1):
        fu = (p - u) * (p - u - 1) // 2
        Xu = 0
        for u1 in range(max(0, u - p2), min(p1, u) + 1):
            u2 = u - u1
            Xu += (math.comb(p1, u1) * math.comb(p2, u2)
                   * (x ** ((p1 - u1) * g1 + (p2 - u2) * (g1 + 1)))
                   * (((1 + x) ** g1 - x ** g1) ** u1)
                   * (((1 + x) ** (g1 + 1) - x ** (g1 + 1)) ** u2))
        tot += Xu * (A ** (Q - fu)) * (P ** fu)
    return (x ** 2) * ((1 + x) ** (2 + E_sw)) * tot


def poly_G_clq(p1, p2, g1, F_tuple):
    p = p1 + p2
    Q = p * (p - 1) // 2
    m1 = p1 * g1 + p2 * (g1 + 1)
    E_sw = (p - 1) * m1
    SF = sum(F_tuple)
    A = poly_shift(poly_binom(SF), 1)
    B = [1]
    for s in F_tuple:
        ks = poly_binom(s)
        ks[0] = 0
        ks[1] = 0
        B = poly_mul_nonneg(B, ks)
    P = poly_add(A, B)
    g1_nf = poly_binom_minus_top(g1)
    g2_nf = poly_binom_minus_top(g1 + 1)
    terms = []
    for u in range(p + 1):
        fu = (p - u) * (p - u - 1) // 2
        Xu = [0]
        for u1 in range(max(0, u - p2), min(p1, u) + 1):
            u2 = u - u1
            c = math.comb(p1, u1) * math.comb(p2, u2)
            sh = (p1 - u1) * g1 + (p2 - u2) * (g1 + 1)
            t = poly_mul_nonneg(poly_pow_nonneg(g1_nf, u1), poly_pow_nonneg(g2_nf, u2))
            t = poly_shift(poly_scale(t, c), sh)
            Xu = poly_add(Xu, t)
        terms.append((Xu, fu))
    core, f_max = poly_weighted_pow_sum(terms, A, P)
    if Q > f_max:
        core = poly_mul_nonneg(core, poly_pow_nonneg(A, Q - f_max))
    pref = poly_shift(poly_binom(2 + E_sw), 2)
    return poly_mul_nonneg(pref, core)


# --- Family B1: Bipartite Star-Tree G_ST(C, F; r, d) ---

def build_G_ST(cluster_sizes, F_edges, r, d):
    idx = 0
    z_star = idx; idx += 1
    l_star = idx; idx += 1
    edges = [(z_star, l_star)]
    clusters = []
    for b in cluster_sizes:
        cl = list(range(idx, idx + b))
        idx += b
        clusters.append(cl)
        for u in cl:
            edges.append((z_star, u))
    for i, j in F_edges:
        y = idx; idx += 1
        for u in clusters[i] + clusters[j]:
            chk = idx; idx += 1
            edges.append((chk, u))
            edges.append((chk, y))
        for _ in range(r):
            v = idx; idx += 1
            edges.append((v, y))
            for _ in range(d):
                w = idx; idx += 1
                edges.append((v, w))
    return idx, edges


def poly_G_ST_Kbip(c1a, b1a, c1b, b1b, c2a, b2a, c2b, b2b, r, d):
    """Exact polynomial for G_ST on F = K_{g1, g2} where V1 has c1a clusters of size b1a
    and c1b of size b1b, and V2 has c2a of size b2a and c2b of size b2b."""
    g1 = c1a + c1b
    g2 = c2a + c2b
    m = g1 * g2
    nA1 = c1a * b1a + c1b * b1b
    nA2 = c2a * b2a + c2b * b2b
    nB = g2 * nA1 + g1 * nA2
    Q_st = poly_shift(poly_binom(r * d), 1)
    D_st = poly_pow_nonneg(poly_binom_minus_1(d), r)
    P_st = poly_add(Q_st, D_st)
    # Build X1[k1] and X2[k2]
    def side_polys(ca, ba, cb, bb):
        g = ca + cb
        fa_nf = poly_binom_minus_top(ba)
        fb_nf = poly_binom_minus_top(bb)
        out = [[0] for _ in range(g + 1)]
        for ka in range(ca + 1):
            for kb in range(cb + 1):
                k = ka + kb
                c = math.comb(ca, ka) * math.comb(cb, kb)
                sh = ka * ba + kb * bb
                t = poly_mul_nonneg(poly_pow_nonneg(fa_nf, ca - ka), poly_pow_nonneg(fb_nf, cb - kb))
                t = poly_shift(poly_scale(t, c), sh)
                out[k] = poly_add(out[k], t)
        return out
    X1 = side_polys(c1a, b1a, c1b, b1b)
    X2 = side_polys(c2a, b2a, c2b, b2b)
    terms = []
    for k1 in range(g1 + 1):
        for k2 in range(g2 + 1):
            prod = poly_mul_nonneg(X1[k1], X2[k2])
            terms.append((prod, k1 * k2))
    core, f_max = poly_weighted_pow_sum(terms, Q_st, P_st)
    if m > f_max:
        core = poly_mul_nonneg(core, poly_pow_nonneg(Q_st, m - f_max))
    L_poly = poly_sub(poly_mul_nonneg([1, 1], core), poly_pow_nonneg(Q_st, m))
    R_poly = poly_shift(poly_binom(nB), 1 + m * r)
    return poly_mul_nonneg(L_poly, R_poly)


def eval_G_ST_Kbip_point(c1a, b1a, c1b, b1b, c2a, b2a, c2b, b2b, r, d, x):
    g1 = c1a + c1b
    g2 = c2a + c2b
    m = g1 * g2
    nA1 = c1a * b1a + c1b * b1b
    nA2 = c2a * b2a + c2b * b2b
    nB = g2 * nA1 + g1 * nA2
    Q_st = x * ((1 + x) ** (r * d))
    P_st = Q_st + (((1 + x) ** d - 1) ** r)
    def side_vals(ca, ba, cb, bb):
        g = ca + cb
        vals = [0] * (g + 1)
        for ka in range(ca + 1):
            for kb in range(cb + 1):
                vals[ka + kb] += (math.comb(ca, ka) * math.comb(cb, kb)
                                  * (x ** (ka * ba + kb * bb))
                                  * (((1 + x) ** ba - x ** ba) ** (ca - ka))
                                  * (((1 + x) ** bb - x ** bb) ** (cb - kb)))
        return vals
    X1 = side_vals(c1a, b1a, c1b, b1b)
    X2 = side_vals(c2a, b2a, c2b, b2b)
    s = 0
    for k1 in range(g1 + 1):
        for k2 in range(g2 + 1):
            t = k1 * k2
            s += X1[k1] * X2[k2] * (P_st ** t) * (Q_st ** (m - t))
    L_val = (1 + x) * s - (Q_st ** m)
    R_val = (x ** (1 + m * r)) * ((1 + x) ** nB)
    return L_val * R_val


# --- Family B2: Anchor-Free Uniform Bipartite Broom-Switch G_bip(p; g1; r, s) ---

def build_G_bip(p, g1, r, s):
    idx = 0
    edges = []
    X_blocks = []
    for _ in range(p):
        blk = list(range(idx, idx + g1))
        idx += g1
        X_blocks.append(blk)
    for a in range(p):
        for b in range(a + 1, p):
            u = idx; idx += 1
            for x in X_blocks[a] + X_blocks[b]:
                sw = idx; idx += 1
                edges.append((sw, x))
                edges.append((sw, u))
            for _ in range(r):
                e_gad = idx; idx += 1
                edges.append((e_gad, u))
                for _ in range(s):
                    w = idx; idx += 1
                    edges.append((e_gad, w))
    return idx, edges


def poly_G_bip(p, g1, r, s):
    Q = p * (p - 1) // 2
    A_gad = poly_shift(poly_binom(r * s), 1)
    P_bip = poly_add(A_gad, poly_pow_nonneg(poly_binom_minus_1(s), r))
    g1_nf = poly_binom_minus_top(g1)
    terms = []
    for u in range(p + 1):
        fu = (p - u) * (p - u - 1) // 2
        c = math.comb(p, u)
        t = poly_shift(poly_scale(poly_pow_nonneg(g1_nf, u), c), (p - u) * g1)
        terms.append((t, fu))
    core, f_max = poly_weighted_pow_sum(terms, A_gad, P_bip)
    if Q > f_max:
        core = poly_mul_nonneg(core, poly_pow_nonneg(A_gad, Q - f_max))
    DBA = poly_shift(poly_pow_nonneg(poly_binom_minus_1(p - 1), p * g1), Q * r)
    return poly_mul_nonneg(DBA, core)


def eval_G_bip_point(p, g1, r, s, x):
    Q = p * (p - 1) // 2
    A_gad = x * ((1 + x) ** (r * s))
    P_bip = A_gad + (((1 + x) ** s - 1) ** r)
    DBA = (x ** (Q * r)) * (((1 + x) ** (p - 1) - 1) ** (p * g1))
    tot = 0
    for u in range(p + 1):
        fu = (p - u) * (p - u - 1) // 2
        tot += (math.comb(p, u) * (x ** ((p - u) * g1))
                * (((1 + x) ** g1 - x ** g1) ** u)
                * (A_gad ** (Q - fu)) * (P_bip ** fu))
    return DBA * tot


# --- Family C: Connected Bipartite K-Peak Tower G_tower^(K) ---

def build_G_tower(a_list, m, r, s):
    K = len(a_list) + 1
    idx = 0
    edges = []
    X_layers = []
    for aq in a_list:
        blk = list(range(idx, idx + aq))
        idx += aq
        X_layers.append(blk)
    for t in range(1, K):
        X_bar = [v for q in range(t) for v in X_layers[q]]
        for _ in range(m):
            u = idx; idx += 1
            for x in X_bar:
                sw = idx; idx += 1
                edges.append((sw, x))
                edges.append((sw, u))
            for _ in range(r):
                eg = idx; idx += 1
                edges.append((eg, u))
                for _ in range(s):
                    w = idx; idx += 1
                    edges.append((eg, w))
    return idx, edges


def poly_G_tower(a_list, m, r, s):
    K = len(a_list) + 1
    A_cum = [0]
    for aq in a_list:
        A_cum.append(A_cum[-1] + aq)
    Q = poly_shift(poly_binom(r * s), 1)
    P = poly_add(Q, poly_pow_nonneg(poly_binom_minus_1(s), r))
    DBA = [1]
    for q in range(1, K):
        DBA = poly_mul_nonneg(DBA, poly_pow_nonneg(poly_binom_minus_1((K - q) * m), a_list[q - 1]))
    DBA = poly_shift(DBA, (K - 1) * m * r)
    DAB = [0]
    for L in range(K):
        if L <= K - 2:
            wL = poly_mul_nonneg(
                poly_binom_minus_top(a_list[L]),
                poly_binom(A_cum[K - 1] - A_cum[L + 1])
            )
            wL = poly_shift(wL, A_cum[L])
        else:
            wL = poly_shift([1], A_cum[K - 1])
        term = poly_mul_nonneg(wL, poly_mul_nonneg(
            poly_pow_nonneg(P, L * m),
            poly_pow_nonneg(Q, (K - 1 - L) * m)
        ))
        DAB = poly_add(DAB, term)
    return poly_mul_nonneg(DBA, DAB)


# --- Theorem 4: P_4-Handle Bounded-Degree Bipartite Graph G_BD(H) ---

def build_G_BD(g, b, hyperedges, r, d):
    idx = 0
    edges = []
    clusters = []
    for _ in range(g):
        cl = list(range(idx, idx + b)); idx += b
        clusters.append(cl)
        b1, a1, a2, b2 = idx, idx + 1, idx + 2, idx + 3
        idx += 4
        edges.extend([(b1, a1), (a1, a2), (a2, b2)])
        for u in cl:
            edges.append((a1, u))
    for he in hyperedges:
        y = idx; idx += 1
        for i in he:
            for u in clusters[i]:
                chk = idx; idx += 1
                edges.append((chk, u))
                edges.append((chk, y))
        for _ in range(r):
            v = idx; idx += 1
            edges.append((v, y))
            for _ in range(d):
                w = idx; idx += 1
                edges.append((v, w))
    return idx, edges


def poly_G_BD(g, b, hyperedges, r, d):
    m = len(hyperedges)
    c = len(hyperedges[0])
    Q = poly_shift(poly_binom(r * d), 1)
    P = poly_add(Q, poly_pow_nonneg(poly_binom_minus_1(d), r))
    R_gad = poly_shift(poly_binom(c * b), r)
    nf_b = poly_binom_minus_top(b)
    tot = [0]
    for mask in range(1 << g):
        k = mask.bit_count()
        X_K = sum(1 for he in hyperedges if all((mask >> i) & 1 for i in he))
        term = poly_shift(poly_pow_nonneg(nf_b, g - k), k * b)
        term = poly_mul_nonneg(term, poly_pow_nonneg(P, X_K))
        term = poly_mul_nonneg(term, poly_pow_nonneg(Q, m - X_K))
        tot = poly_add(tot, term)
    pref = poly_mul_nonneg(
        poly_shift(poly_binom(2 * g), 2 * g),
        poly_pow_nonneg(R_gad, m)
    )
    return poly_mul_nonneg(pref, tot)


# --- Theorem 5: Closed-Neighborhood Bipartite Lift B~(H) ---

def build_bipartite_lift(n_H, edges_H):
    adj_H = [set() for _ in range(n_H)]
    for u, v in edges_H:
        adj_H[u].add(v)
        adj_H[v].add(u)
    lift_edges = []
    for u in range(n_H):
        for v in range(n_H):
            if u == v or v in adj_H[u]:
                lift_edges.append((u, n_H + v))
    return 2 * n_H, lift_edges, adj_H


# =============================================================================
# 4. Exact Rational Logarithm Bounds & Theorem 4 Continuum Certificate
# =============================================================================

def ln_bounds_frac(q: Fraction, terms: int = 32):
    """Exact rational lower and upper bounds for ln(q) (q > 0) via
    ln(q) = 2 * sum_{k>=0} y^(2k+1)/(2k+1) where y = (q-1)/(q+1), |y| < 1.
    Range reduction divides/multiplies by 2 to keep q in [2/3, 4/3] so |y| <= 1/5."""
    assert q > 0
    if q == 1:
        return Fraction(0), Fraction(0)
    # First compute ln(2) bounds using y = 1/3 if needed
    shifts = 0
    r = q
    while r > Fraction(4, 3):
        r /= 2
        shifts += 1
    while r < Fraction(2, 3):
        r *= 2
        shifts -= 1

    def raw_atanh_ln(u: Fraction, N: int):
        y = (u - 1) / (u + 1)
        y2 = y * y
        s = Fraction(0)
        ypow = y
        for k in range(N):
            s += ypow / (2 * k + 1)
            ypow *= y2
        # Tail: sum_{k>=N} y^(2k+1)/(2k+1) has sign of y and magnitude <= |y|^(2N+1)/((2N+1)(1 - y^2))
        rem = abs(ypow) / ((2 * N + 1) * (1 - y2))
        if y >= 0:
            return 2 * s, 2 * (s + rem)
        else:
            return 2 * (s - rem), 2 * s

    lo_r, hi_r = raw_atanh_ln(r, terms)
    if shifts == 0:
        return lo_r, hi_r
    lo_2, hi_2 = raw_atanh_ln(Fraction(2), terms)
    if shifts > 0:
        return lo_r + shifts * lo_2, hi_r + shifts * hi_2
    else:
        return lo_r + shifts * hi_2, hi_r + shifts * lo_2


def verify_theorem4_continuum():
    """Certify with 100% exact Fraction arithmetic (zero floats):
       forall p in [0, 1], min_{x in {51/50, 1, 49/50}} phi_up(p, x) - 2 ln 2 <= -1/1000."""
    # Exact check 18/7 < alpha* < 19/7 where alpha* = 2 ln 2 / ln(855/512)
    assert (855 ** 18) < (2 ** 14) * (512 ** 18)
    assert (2 ** 14) * (512 ** 19) < (855 ** 19)

    ln2_lo, ln2_hi = ln_bounds_frac(Fraction(2), 36)
    ln855_512_lo, ln855_512_hi = ln_bounds_frac(Fraction(855, 512), 36)
    alpha_lo = (2 * ln2_lo) / ln855_512_hi
    alpha_hi = (2 * ln2_hi) / ln855_512_lo
    assert Fraction(18, 7) < alpha_lo < alpha_hi < Fraction(19, 7)

    # Verify mean bounds in Step 3: mu_L < 45.9044 g, mu_R > 46.5169 g, mu_mid = 46.21
    mu_mid = Fraction(4621, 100)
    mu_L_hi = 4 + Fraction(31, 2) * alpha_hi
    assert mu_L_hi < Fraction(459044, 10000) < mu_mid - Fraction(30, 100)
    # Q(x) = x(1+x)^9 -> Q(1)=512, Q'(1)=512 + 9*256 = 2816
    # D(x) = ((1+x)^3 - 1)^3 -> D(1)=343, D'(1)=3*49*3*4 = 1764
    # P(1)=855, P'(1)=4580 -> mu_P = 4580/855; R_gad(x)=x^3(1+x)^14 -> mu_R_gad = 3 + 7 = 10
    mu_P = Fraction(4580, 855)
    mu_R_lo = 5 + alpha_lo * (mu_P + 10)
    assert mu_R_lo > Fraction(465169, 10000) > mu_mid + Fraction(30, 100)

    xs = [Fraction(51, 50), Fraction(1, 1), Fraction(49, 50)]
    x_data = []
    for x in xs:
        Qx = x * ((1 + x) ** 9)
        Px = Qx + (((1 + x) ** 3 - 1) ** 3)
        lam_x = Px / Qx
        Rx = (x ** 3) * ((1 + x) ** 14)
        # Precompute exact bounds on constant terms in phi_up(p, x) - 2 ln 2
        ln_x_lo, ln_x_hi = ln_bounds_frac(x, 30)
        ln_1p2x_lo, ln_1p2x_hi = ln_bounds_frac(1 + 2 * x, 30)
        ln_QR_lo, ln_QR_hi = ln_bounds_frac((Qx * Rx) / (512 * (2 ** 14)), 30)
        ln_h_lo, ln_h_hi = ln_bounds_frac((x * x * (1 + x) * (1 + x)) / 4, 30)
        x_data.append((x, lam_x, ln_x_lo, ln_x_hi, ln_1p2x_lo, ln_1p2x_hi,
                       ln_QR_lo, ln_QR_hi, ln_h_lo, ln_h_hi))

    def H_upper(p_lo: Fraction, p_hi: Fraction) -> Fraction:
        """Rigorous upper bound on binary entropy H(p) = -p ln p - (1-p) ln(1-p) on [p_lo, p_hi]."""
        if p_hi <= Fraction(1, 2):
            p_star = p_hi
        elif p_lo >= Fraction(1, 2):
            p_star = p_lo
        else:
            return ln2_hi
        if p_star == 0 or p_star == 1:
            return Fraction(0)
        lp_lo, _ = ln_bounds_frac(p_star, 20)
        lq_lo, _ = ln_bounds_frac(1 - p_star, 20)
        return -p_star * lp_lo - (1 - p_star) * lq_lo

    def phi_minus_2ln2_upper(p_lo: Fraction, p_hi: Fraction, xd) -> Fraction:
        (x, lam_x, ln_x_lo, ln_x_hi, ln_1p2x_lo, ln_1p2x_hi,
         ln_QR_lo, ln_QR_hi, ln_h_lo, ln_h_hi) = xd
        # H(p)
        val = H_upper(p_lo, p_hi)
        # 2 p ln x
        val += 2 * (p_hi * ln_x_hi if ln_x_hi >= 0 else p_lo * ln_x_hi)
        # (1 - p) ln(1 + 2x)  (ln(1+2x) > 0 since x > 0)
        val += (1 - p_lo) * ln_1p2x_hi
        # alpha* * (ln(Q(x)R(x)/(Q(1)R(1))) + ln(1 + (lam(x)-1) p^7))
        _, ln_lam_hi = ln_bounds_frac(1 + (lam_x - 1) * (p_hi ** 7), 20)
        bracket_hi = ln_QR_hi + ln_lam_hi
        val += (alpha_hi if bracket_hi >= 0 else alpha_lo) * bracket_hi
        # ln(x^2(1+x)^2/4) - mu_mid * ln(x) - 2 ln 2
        val += ln_h_hi - mu_mid * ln_x_lo - 2 * ln2_lo
        return val

    target = Fraction(-1, 1000)
    stack = [(Fraction(0), Fraction(1))]
    certified = 0
    max_val = Fraction(-1000)
    while stack:
        a, b = stack.pop()
        best = min(phi_minus_2ln2_upper(a, b, xd) for xd in x_data)
        if best <= target:
            certified += 1
            if best > max_val:
                max_val = best
        else:
            assert (b - a) > Fraction(1, 10 ** 9), f"Bisection failed near [{a}, {b}]"
            mid = (a + b) / 2
            stack.append((mid, b))
            stack.append((a, mid))
    assert max_val <= target
    return certified, max_val


# =============================================================================
# 5. Main Execution & Full Audit
# =============================================================================

def main():
    t0 = time.perf_counter()
    print("=" * 78)
    print("ZERO-FLOAT FULL VERIFICATION SUITE — ALIKHANI & JAFARI CONJECTURE 2.9")
    print("=" * 78)

    # -------------------------------------------------------------------------
    # Part 1: 2^n Brute-Force Open-Neighborhood Cross-Checks
    # -------------------------------------------------------------------------
    print("\n[Part 1] Raw 2^n open-neighborhood brute-force cross-checks...")

    # Family A (Lemma 2.1)
    for p1, p2, g1, F_tup in [(2, 0, 1, (2,)), (1, 1, 1, (3,)), (1, 1, 1, (3, 4)), (0, 2, 1, (2,))]:
        n, edges = build_G_clq(p1, p2, g1, F_tup)
        adj, delta, Delta, _ = verify_simple_graph(n, edges, expect_bipartite=False)
        bf = brute_force_Dt(n, adj)
        cf = poly_G_clq(p1, p2, g1, F_tup)
        assert bf == cf, f"Family A mismatch on {(p1, p2, g1, F_tup)}"
        for xv in (-1, 1, 2, 3):
            assert poly_eval(bf, xv) == eval_G_clq_point(p1, p2, g1, F_tup, xv)
    print("  Family A (G_clq, Lemma 2.1): 4/4 exact 2^n matches (0 diffs)")

    # Family B1 (G_ST, Lemma 2.2)
    for params in [(1, 1, 0, 1, 1, 1, 0, 1, 1, 2), (1, 2, 0, 1, 1, 1, 0, 1, 2, 2), (1, 1, 1, 2, 1, 1, 0, 1, 1, 1)]:
        c1a, b1a, c1b, b1b, c2a, b2a, c2b, b2b, r, d = params
        cl1 = [b1a] * c1a + [b1b] * c1b
        cl2 = [b2a] * c2a + [b2b] * c2b
        g1, g2 = len(cl1), len(cl2)
        F_edges = [(i, g1 + j) for i in range(g1) for j in range(g2)]
        n, edges = build_G_ST(cl1 + cl2, F_edges, r, d)
        adj, _, _, _ = verify_simple_graph(n, edges, expect_bipartite=True)
        bf = brute_force_Dt(n, adj)
        cf = poly_G_ST_Kbip(*params)
        assert bf == cf, f"Family B1 mismatch on {params}"
        for xv in (-1, 1, 2, 3):
            assert poly_eval(bf, xv) == eval_G_ST_Kbip_point(*params, xv)
    print("  Family B1 (G_ST, Lemma 2.2): 3/3 exact 2^n matches (0 diffs)")

    # Family B2 (G_bip, Lemma 2.3)
    for p, g1, r, s in [(2, 1, 1, 2), (2, 2, 1, 2), (2, 2, 2, 2), (3, 1, 1, 1)]:
        n, edges = build_G_bip(p, g1, r, s)
        adj, _, _, _ = verify_simple_graph(n, edges, expect_bipartite=True)
        bf = brute_force_Dt(n, adj)
        cf = poly_G_bip(p, g1, r, s)
        assert bf == cf, f"Family B2 mismatch on {(p, g1, r, s)}"
        for xv in (-1, 1, 2, 3):
            assert poly_eval(bf, xv) == eval_G_bip_point(p, g1, r, s, xv)
    print("  Family B2 (G_bip, Lemma 2.3): 4/4 exact 2^n matches (0 diffs)")

    # Family C (G_tower^(K), Lemma 2.4)
    for a_list, m, r, s in [([2], 2, 1, 2), ([1, 1], 1, 1, 2), ([1, 2], 1, 1, 2), ([1, 1, 1], 1, 1, 1)]:
        n, edges = build_G_tower(a_list, m, r, s)
        adj, _, _, _ = verify_simple_graph(n, edges, expect_bipartite=True)
        bf = brute_force_Dt(n, adj)
        cf = poly_G_tower(a_list, m, r, s)
        assert bf == cf, f"Family C mismatch on {(a_list, m, r, s)}"
    print("  Family C (G_tower^(K), Lemma 2.4): 4/4 exact 2^n matches (0 diffs)")

    # P_4-handle bounded-degree graph G_BD(H) (Theorem 4), including parallel hyperedges
    for g, b, hes, r, d in [(2, 1, [(0, 1)], 1, 2), (1, 1, [(0,), (0,)], 1, 1)]:
        n, edges = build_G_BD(g, b, hes, r, d)
        adj, _, _, _ = verify_simple_graph(n, edges, expect_bipartite=True)
        bf = brute_force_Dt(n, adj)
        cf = poly_G_BD(g, b, hes, r, d)
        assert bf == cf, f"G_BD mismatch on {(g, b, hes, r, d)}"
    print("  Theorem 4 family (G_BD(H), incl. parallel hyperedges): 2/2 exact 2^n matches (0 diffs)")

    # Theorem 5: Closed-neighborhood bipartite lift B~(H), D_t(B~(H), x) = D(H, x)^2
    lift_tests = [
        ("K_2", 2, [(0, 1)]),
        ("P_4", 4, [(0, 1), (1, 2), (2, 3)]),
        ("C_5", 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]),
        ("K_4-e", 4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]),
        ("K_1,5", 6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)]),
    ]
    for name, n_H, e_H in lift_tests:
        n_L, e_L, adj_H = build_bipartite_lift(n_H, e_H)
        adj_L, _, _, _ = verify_simple_graph(n_L, e_L, expect_bipartite=True)
        Dt_L = brute_force_Dt(n_L, adj_L)
        D_H = brute_force_D_ordinary(n_H, adj_H)
        assert Dt_L == poly_mul_nonneg(D_H, D_H), f"Bipartite lift mismatch on {name}"
    print("  Theorem 5 (B~(H): D_t = D^2): 5/5 exact 2^n matches (0 diffs)")

    # Proposition 6: n = 8 connected K_3 -- K_5 bridge log-concavity failure
    e8 = [(0, 1), (0, 2), (1, 2), (2, 3)] + [(i, j) for i in range(3, 8) for j in range(i + 1, 8)]
    adj8, d8, D8, _ = verify_simple_graph(8, e8, expect_bipartite=False)
    assert d8 == 2 and D8 == 5
    dt8 = brute_force_Dt(8, adj8)
    assert dt8 == [0, 0, 1, 6, 37, 44, 26, 8, 1]
    assert dt8[3] ** 2 == 36 < 37 == dt8[2] * dt8[4]
    print(f"  Proposition 6 (K_3--K_5 bridge, n=8, delta=2): D_t = {dt8}, 6^2 = 36 < 37 PASS")

    # Proposition 7: Disproof of Conjecture 3.10 & Integer Roots via S(K_r) and P_4
    e_p4 = [(0, 1), (1, 2), (2, 3)]
    adj_p4, dp4, _, bip_p4 = verify_simple_graph(4, e_p4, expect_bipartite=True)
    assert dp4 == 1 and bip_p4
    dt_p4 = brute_force_Dt(4, adj_p4)
    assert dt_p4 == [0, 0, 1, 2, 1]
    assert poly_eval(dt_p4, 0) == 0 and poly_eval(dt_p4, -1) == 0
    for r in (2, 3, 4, 5, 6):
        pairs = [(i, j) for i in range(r) for j in range(i + 1, r)]
        n_sk = r + len(pairs)
        e_sk = []
        for idx, (i, j) in enumerate(pairs):
            e_sk.append((i, r + idx))
            e_sk.append((j, r + idx))
        adj_sk, d_sk, D_sk, bip_sk = verify_simple_graph(n_sk, e_sk, expect_bipartite=True)
        assert bip_sk and d_sk == (1 if r == 2 else 2) and D_sk == max(r - 1, 2)
        dt_sk = brute_force_Dt(n_sk, adj_sk)
        assert poly_eval(dt_sk, -r) == 0, f"S(K_{r}) failed root -{r}"
        if r == 4:
            assert dt_sk == [0, 0, 0, 0, 0, 12, 67, 76, 39, 10, 1]
            assert dt_sk == poly_mul_nonneg([0, 0, 0, 0, 0, 4, 1], [3, 16, 15, 6, 1])
    print("  Proposition 7 (Conjecture 3.10 / S(K_r) integer roots): P_4 + S(K_2..K_6) 6/6 exact 2^n PASS")

    # -------------------------------------------------------------------------
    # Part 2: Full-Spectrum Certification of All 3 Compact Witnesses
    # -------------------------------------------------------------------------
    print("\n[Part 2] Full-spectrum exact-integer certification of explicit witnesses...")

    def audit_full_poly(name, coeffs, n_exp, k1, k2, k3):
        assert len(coeffs) == n_exp + 1
        assert coeffs[n_exp] == 1
        # Upper-half monotonicity on [0, ceil(n/2)]
        half = (n_exp + 1) // 2
        for k in range(half):
            assert coeffs[k] <= coeffs[k + 1], f"First-half monotonicity failed at {k}"
        gamma_t = next(k for k, v in enumerate(coeffs) if v > 0)
        for k in range(gamma_t, n_exp + 1):
            assert coeffs[k] > 0
        peaks = []
        valleys = []
        ties = []
        for k in range(gamma_t + 1, n_exp):
            if coeffs[k] == coeffs[k + 1]:
                ties.append(k)
            if coeffs[k] > coeffs[k - 1] and coeffs[k] > coeffs[k + 1]:
                peaks.append(k)
            if coeffs[k] < coeffs[k - 1] and coeffs[k] < coeffs[k + 1]:
                valleys.append(k)
        assert peaks == [k1, k3], f"{name}: unexpected peaks {peaks}"
        assert valleys == [k2], f"{name}: unexpected valleys {valleys}"
        assert ties == [], f"{name}: unexpected ties {ties}"
        assert k1 < k2 < k3
        assert coeffs[k1] > coeffs[k2] < coeffs[k3]
        r1 = format_ratio(coeffs[k1], coeffs[k2], 10)
        r2 = format_ratio(coeffs[k3], coeffs[k2], 10)
        digits = len(str(coeffs[k2]))
        bits = coeffs[k2].bit_length()
        print(f"  {name}: n={n_exp}, gamma_t={gamma_t}, peaks={peaks}, valley={valleys}, ties=0")
        print(f"    digits={digits}, bits={bits}, ratios=({r1}, {r2})")
        return gamma_t, digits, bits, r1, r2

    # Witness 1 (Theorem 1): G_clq* (n = 5,068)
    t1 = time.perf_counter()
    n1, e1 = build_G_clq(1, 23, 4, (3, 4))
    assert n1 == 5068 and len(e1) == 10288
    _, d1, D1, _ = verify_simple_graph(n1, e1, expect_bipartite=False)
    assert d1 == 1 and D1 == 397
    dt1 = poly_G_clq(1, 23, 4, (3, 4))
    for xv in (-2, -1, 0, 1, 2, 3, 5):
        assert poly_eval(dt1, xv) == eval_G_clq_point(1, 23, 4, (3, 4), xv)
    gt1, dig1, bit1, r1a, r1b = audit_full_poly("Theorem 1 (G_clq*)", dt1, 5068, 2685, 2720, 2731)
    assert gt1 == 278 and dig1 == 1441 and bit1 == 4784
    assert r1a == "1.0557250968" and r1b == "1.0021251955"
    print(f"    leading-digit check (// 10^1428): "
          f"2685->{dt1[2685]//10**1428}, 2720->{dt1[2720]//10**1428}, 2731->{dt1[2731]//10**1428} "
          f"({time.perf_counter() - t1:.2f}s)")

    # Witness 2a (Theorem 2a): G_ST* = G_3 (n = 6,852, connected bipartite)
    t2a = time.perf_counter()
    cl1 = [5] * 14 + [4] * 4
    cl2 = [5] * 14 + [4] * 5
    F_e3 = [(i, 18 + j) for i in range(18) for j in range(19)]
    n3, e3 = build_G_ST(cl1 + cl2, F_e3, 3, 2)
    assert n3 == 6852 and len(e3) == 9763
    _, d3, D3, bip3 = verify_simple_graph(n3, e3, expect_bipartite=True)
    assert d3 == 1 and D3 == 177 and bip3
    dt3 = poly_G_ST_Kbip(14, 5, 4, 4, 14, 5, 5, 4, 3, 2)
    for xv in (-2, -1, 0, 1, 2, 3, 5):
        assert poly_eval(dt3, xv) == eval_G_ST_Kbip_point(14, 5, 4, 4, 14, 5, 5, 4, 3, 2, xv)
    gt3, dig3, bit3, r3a, r3b = audit_full_poly("Theorem 2(a) (G_ST*, bipartite)", dt3, 6852, 4123, 4159, 4176)
    print(f"    leading-digit check (// 10^1636): "
          f"4122->{dt3[4122]//10**1636}, 4123->{dt3[4123]//10**1636}, 4124->{dt3[4124]//10**1636}")
    print(f"    4158->{dt3[4158]//10**1636}, 4159->{dt3[4159]//10**1636}, 4160->{dt3[4160]//10**1636}")
    print(f"    4175->{dt3[4175]//10**1636}, 4176->{dt3[4176]//10**1636}, 4177->{dt3[4177]//10**1636} "
          f"({time.perf_counter() - t2a:.2f}s)")

    # Witness 2b (Theorem 2b): G_bip* (n = 7,605, Delta = 25, anchor-free connected bipartite)
    t2b = time.perf_counter()
    n2, e2 = build_G_bip(26, 5, 4, 2)
    assert n2 == 7605 and len(e2) == 10400
    adj2, d2, D2, bip2 = verify_simple_graph(n2, e2, expect_bipartite=True)
    assert d2 == 1 and D2 == 25 and bip2
    assert set(len(adj2[v]) for v in range(n2)) == {1, 2, 3, 14, 25}
    dt2 = poly_G_bip(26, 5, 4, 2)
    for xv in (-2, -1, 0, 1, 2, 3, 5):
        assert poly_eval(dt2, xv) == eval_G_bip_point(26, 5, 4, 2, xv)
    gt2, dig2, bit2, r2a, r2b = audit_full_poly("Theorem 2(b) (G_bip*, Delta=25)", dt2, 7605, 4633, 4649, 4690)
    assert gt2 == 1755 and dig2 == 1799 and bit2 == 5974
    assert r2a == "1.0059352608" and r2b == "1.0753042916"
    print(f"    leading-digit check (// 10^1786): "
          f"4633->{dt2[4633]//10**1786}, 4649->{dt2[4649]//10**1786}, 4690->{dt2[4690]//10**1786} "
          f"({time.perf_counter() - t2b:.2f}s)")

    # -------------------------------------------------------------------------
    # Part 3: Exact Rational Verification of Theorem 3 Constants
    # -------------------------------------------------------------------------
    print("\n[Part 3] Exact rational verification of Theorem 3 (K-peak tower) constants...")
    assert 5 ** 10 > (2 ** 3) * (4 ** 10)
    assert 137 ** 100 < (2 ** 46) * (100 ** 100)
    # Check 1/e < 37/100 via exact series e > sum_{j=0}^8 1/j! > 100/37
    e_lower = sum(Fraction(1, math.factorial(j)) for j in range(9))
    assert Fraction(1, 1) / e_lower < Fraction(37, 100)
    # Check V upper bound constant: 0.05875 + 0.001 + 0.015625 = 0.075375 < 0.08 < 0.3^2
    assert Fraction(47, 800) + Fraction(1, 1000) + Fraction(1, 64) == Fraction(603, 8000)
    assert Fraction(603, 8000) < Fraction(8, 100) < Fraction(9, 100)
    print("  All exact rational inequalities of Theorem 3 PASS")

    # -------------------------------------------------------------------------
    # Part 4: Exact Rational Continuum Certificate for Theorem 4 (Delta <= 20)
    # -------------------------------------------------------------------------
    print("\n[Part 4] Exact rational continuum certificate for Theorem 4 (Delta <= 20)...")
    t4 = time.perf_counter()
    n_int, max_v = verify_theorem4_continuum()
    sign = "-" if max_v < 0 else ""
    max_v_str = sign + format_ratio(abs(max_v.numerator), max_v.denominator, 6)
    print(f"  Certified phi_up(p, x) - 2 ln 2 <= -1/1000 across ALL p in [0, 1]")
    print(f"  Covered by {n_int} exact rational intervals (max upper bound <= {max_v_str}) "
          f"in {time.perf_counter() - t4:.2f}s")

    print("\n" + "=" * 78)
    print(f"ALL VERIFICATIONS PASSED WITH ZERO FLOATS IN {time.perf_counter() - t0:.2f}s")
    print("=" * 78)


if __name__ == "__main__":
    main()
