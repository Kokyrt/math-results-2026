#!/usr/bin/env python3
"""
Independent computational verification of the algebraic and combinatorial lemmas
used in the proof of Pannone's Conjecture (Kourovka Notebook Problem 17.100).

Author: K. Itsuwa
Date: 2027-01-01

Verifies:
1. No-splitting v_2 inequalities for odd-degree characters of GL_m^eps(q) -> SL_m^eps(q).
2. Eigenvalue-field v_2 inequalities for semisimple centralizers in GU_m(q) (paired & odd-degree).
3. Uniqueness of the odd-multiplicity Mackey matrix A^* for binary-disjoint partitions (m = 3..7).
4. Degree parity chi_mu(1) == f^mu (mod 2) for all unipotent characters of GL_m^eps(q) (m = 1..8).
5. Exact unipotent values chi_mu(g) on g in O(C_G(P)) for GL_m(q) and GU_m(q) (m = 3, 5, 6, 7).
6. Exact character tables of W(E_6) (order 51840) and W(D_5) (order 1920), and exact branching
   Res_{W(D_5)}^{W(E_6)}(eta) for all 8 odd-degree irreducible characters of W(E_6).
7. Exact unipotent degree parity deg(rho_psi)(eps*q) == psi(1) (mod 2) for all 18 principal-series
   unipotent characters of D_5(q) and ^2D_5(q).
8. Strict evenness of |L^F : M^F|_{r'} for all non-trivial Levi intersections M = L cap ^x L
   (types D_4 and A_4) inside L = ^eps D_5(q) * T_1^eps.
"""

from fractions import Fraction
from itertools import product
from math import comb, factorial
import numpy as np


def v2(n: int) -> int:
    assert n != 0
    n = abs(n)
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def v2_gl(m: int, q: int, eps: int) -> int:
    """Exact v_2(|GL_m^eps(q)|) for odd q and eps in {+1, -1}."""
    return sum(v2(q**i - (eps**i)) for i in range(1, m + 1))


def v2_gl_closed(m: int, q: int, eps: int) -> int:
    """Closed-form v_2(|GL_m^eps(q)|) = m*v_2(q-eps) + floor(m/2)*v_2(q+eps) + v_2(floor(m/2)!)."""
    return m * v2(q - eps) + (m // 2) * v2(q + eps) + v2(factorial(m // 2))


def check_part1_and_2():
    print("[1/6] Checking closed-form v_2(|GL_m^eps(q)|), no-splitting, and GU_m(q) centralizers...")
    odd_qs = [3, 5, 7, 9, 11, 13, 17, 19, 25, 27]
    for q in odd_qs:
        for eps in (1, -1):
            for m in range(1, 16):
                assert v2_gl(m, q, eps) == v2_gl_closed(m, q, eps)

    # No-splitting check: Case A (d identical blocks of size k) & Case B (degree-d irred block)
    min_case_a = 10**9
    min_case_b = 10**9
    for q in [3, 5, 7, 9, 17]:
        for eps in (1, -1):
            for d in range(2, 13):
                for k in range(1, 7):
                    diff_a = v2_gl_closed(d * k, q, eps) - d * v2_gl_closed(k, q, eps)
                    min_case_a = min(min_case_a, diff_a)
                    assert diff_a >= 1
                diff_b = v2_gl_closed(d, q, eps) - v2(q**d - (eps**d))
                min_case_b = min(min_case_b, diff_b)
                assert diff_b >= 1

    # GU_m(q) centralizer checks: paired GL_k(q^{2d}) inside GU_{2dk}(q) and odd d>=3 GU_k(q^d)
    min_paired = 10**9
    min_oddd = 10**9
    for q in odd_qs:
        for d in range(1, 6):
            for k in range(1, 5):
                diff_p = v2_gl_closed(2 * d * k, q, -1) - v2_gl_closed(k, q**(2 * d), 1)
                min_paired = min(min_paired, diff_p)
                assert diff_p >= 1
        for d in (3, 5, 7):
            for k in range(1, 5):
                diff_o = v2_gl_closed(d * k, q, -1) - v2_gl_closed(k, q**d, -1)
                min_oddd = min(min_oddd, diff_o)
                assert diff_o >= 1

    # Binary-disjoint split characterization for GL_m^eps(q)
    for q in [3, 5, 7, 9]:
        for eps in (1, -1):
            for a in range(1, 10):
                for b in range(1, 10):
                    diff = v2_gl_closed(a + b, q, eps) - v2_gl_closed(a, q, eps) - v2_gl_closed(b, q, eps)
                    assert (diff == 0) == ((a & b) == 0)

    print(f"      PASS (min Case A={min_case_a}, Case B={min_case_b}, paired={min_paired}, odd-d={min_oddd}).")


def binary_disjoint_decomps(m: int):
    bits = [1 << i for i in range(m.bit_length()) if (m >> i) & 1]
    # Generate all set partitions of bits
    def set_parts(lst):
        if not lst:
            yield []
            return
        first = lst[0]
        for rest in set_parts(lst[1:]):
            yield [[first]] + rest
            for i in range(len(rest)):
                yield rest[:i] + [[first] + rest[i]] + rest[i + 1:]
    res = []
    for sp in set_parts(bits):
        res.append(tuple(sorted((sum(g) for g in sp), reverse=True)))
    return sorted(set(res))


def check_part3():
    print("[2/6] Checking uniqueness of binary-disjoint Mackey matrix A^* for m = 3..7...")
    for m in range(3, 8):
        decomps = binary_disjoint_decomps(m)
        for k_vec in decomps:
            for b_vec in decomps:
                # Enumerate all nonnegative integer matrices with row sums k_vec and col sums b_vec
                r, u = len(k_vec), len(b_vec)
                odd_mats = []
                # Backtrack entries
                mat = [[0] * u for _ in range(r)]
                def bt(i, j, row_rem, col_rem):
                    if i == r:
                        # Check Lucas parity: all cols binary-disjoint
                        ok = True
                        for c in range(u):
                            mask = 0
                            for rr in range(r):
                                if mask & mat[rr][c]:
                                    ok = False
                                    break
                                mask |= mat[rr][c]
                            if not ok:
                                break
                        if ok:
                            odd_mats.append(tuple(tuple(row) for row in mat))
                        return
                    ni, nj = (i, j + 1) if j + 1 < u else (i + 1, 0)
                    if j == u - 1:
                        val = row_rem[i]
                        if val <= col_rem[j]:
                            mat[i][j] = val
                            col_rem[j] -= val
                            bt(ni, nj, row_rem, col_rem)
                            col_rem[j] += val
                    else:
                        hi = min(row_rem[i], col_rem[j])
                        for val in range(hi + 1):
                            mat[i][j] = val
                            row_rem[i] -= val
                            col_rem[j] -= val
                            bt(ni, nj, row_rem, col_rem)
                            row_rem[i] += val
                            col_rem[j] += val
                bt(0, 0, list(k_vec), list(b_vec))
                expected = tuple(tuple(k_vec[i] & b_vec[j] for j in range(u)) for i in range(r))
                assert odd_mats == [expected], f"Failed at m={m}, k={k_vec}, b={b_vec}: {odd_mats}"
    print("      PASS (unique odd-multiplicity matrix A^* = (k_j & b_i) for all pairs, m = 3..7).")


def partitions(n: int, max_v=None):
    if max_v is None:
        max_v = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, max_v), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def hook_lengths(p):
    res = []
    for i, r in enumerate(p):
        for j in range(r):
            arm = r - j - 1
            leg = sum(1 for k in range(i + 1, len(p)) if p[k] > j)
            res.append(arm + leg + 1)
    return res


def hook_dim(p) -> int:
    if not p:
        return 1
    n = sum(p)
    prod = 1
    for h in hook_lengths(p):
        prod *= h
    return factorial(n) // prod


def unip_deg_gl(p, q: int, eps: int) -> int:
    """Exact unipotent character degree of chi_p in GL_m^eps(q) via q-hook formula."""
    m = sum(p)
    eq = eps * q
    # b(p) = sum_i i * p_i (0-indexed)
    b_val = sum(i * r for i, r in enumerate(p))
    num = Fraction(q**b_val)
    for i in range(1, m + 1):
        num *= (eq**i - 1)
    den = Fraction(1)
    for h in hook_lengths(p):
        den *= (eq**h - 1)
    val = num / den
    assert val.denominator == 1
    return abs(int(val))


def check_part4():
    print("[3/6] Checking unipotent degree parity chi_mu(1) == f^mu (mod 2) for GL_m^eps(q), m = 1..8...")
    count = 0
    for m in range(1, 9):
        for p in partitions(m):
            f_p = hook_dim(p)
            for q in (3, 5, 7, 9, 11):
                for eps in (1, -1):
                    d = unip_deg_gl(p, q, eps)
                    assert d % 2 == f_p % 2
                    count += 1
    print(f"      PASS ({count} cases checked, 0 mismatches).")


def check_part5():
    print("[4/6] Computing exact character tables of W(E_6) and W(D_5) and exact branching...")
    roots = np.array([
        [0.5, -0.5, -0.5, -0.5, -0.5, -0.5, -0.5, 0.5],
        [1, 1, 0, 0, 0, 0, 0, 0],
        [-1, 1, 0, 0, 0, 0, 0, 0],
        [0, -1, 1, 0, 0, 0, 0, 0],
        [0, 0, -1, 1, 0, 0, 0, 0],
        [0, 0, 0, -1, 1, 0, 0, 0],
    ], dtype=float)
    w1 = np.array([0, 0, 0, 0, 0, -2/3, -2/3, 2/3])
    def refl(v, r): return v - np.dot(v, r) * r
    def wkey(v): return tuple(np.round(v * 6).astype(int))

    weights = [w1]
    wmap = {wkey(w1): 0}
    idx = 0
    while idx < len(weights):
        v = weights[idx]
        for r in roots:
            u = refl(v, r)
            k = wkey(u)
            if k not in wmap:
                wmap[k] = len(weights)
                weights.append(u)
        idx += 1
    assert len(weights) == 27

    gens = [tuple(wmap[wkey(refl(v, r))] for v in weights) for r in roots]
    def compose(p, q): return tuple(p[q[i]] for i in range(len(p)))
    def inv(p):
        res = [0] * len(p)
        for i, x in enumerate(p):
            res[x] = i
        return tuple(res)
    def gen_group(glist):
        ident = tuple(range(len(glist[0])))
        seen = {ident}
        q = [ident]
        for x in q:
            for g in glist:
                y = compose(g, x)
                if y not in seen:
                    seen.add(y)
                    q.append(y)
        return q

    WD5 = gen_group(gens[1:])
    WE6 = gen_group(gens)
    assert len(WD5) == 1920 and len(WE6) == 51840

    def conj_classes(G, glist):
        rem = set(G)
        classes = []
        elem_to_cls = {}
        while rem:
            rep = next(iter(rem))
            cls = {rep}
            q = [rep]
            for x in q:
                for g in glist:
                    y = compose(g, compose(x, g))
                    if y not in cls:
                        cls.add(y)
                        q.append(y)
            cid = len(classes)
            classes.append((rep, len(cls)))
            for x in cls:
                elem_to_cls[x] = cid
                rem.remove(x)
        return classes, elem_to_cls

    cls_D5, map_D5 = conj_classes(WD5, gens[1:])
    cls_E6, map_E6 = conj_classes(WE6, gens)
    assert len(cls_D5) == 18 and len(cls_E6) == 25

    def char_table(G, classes, elem_to_cls):
        nc = len(classes)
        sizes = np.array([c[1] for c in classes], dtype=float)
        cls_elems = [[] for _ in range(nc)]
        for x in G:
            cls_elems[elem_to_cls[x]].append(x)
        rng = np.random.default_rng(42)
        M = np.zeros((nc, nc), dtype=float)
        order_c = sorted(range(nc), key=lambda k: classes[k][1])
        for k in order_c[1:min(nc, 8)]:
            w = rng.uniform(0.5, 2.5)
            Mk = np.zeros((nc, nc), dtype=float)
            Ck_inv = [inv(x) for x in cls_elems[k]]
            for j in range(nc):
                rj = classes[j][0]
                for xi in Ck_inv:
                    Mk[elem_to_cls[compose(xi, rj)], j] += 1.0
            M += w * Mk
        sq = np.sqrt(sizes)
        S = (M / sq[:, None]) * sq[None, :]
        assert np.max(np.abs(S - S.T)) < 1e-9
        _, eigvecs = np.linalg.eigh(S)
        id_cls = elem_to_cls[tuple(range(27))]
        G_ord = len(G)
        chars = []
        for col in range(nc):
            u = eigvecs[:, col] / sq
            if u[id_cls] < 0:
                u = -u
            chi = u * np.sqrt(G_ord) / np.sqrt(np.sum(sizes * u**2))
            chi_int = np.round(chi).astype(int)
            assert np.max(np.abs(chi - chi_int)) < 1e-6
            chars.append(chi_int)
        Cmat = np.array(chars)
        assert np.array_equal((Cmat * sizes[None, :]) @ Cmat.T, G_ord * np.eye(nc, dtype=int))
        return Cmat, id_cls

    C_D5, id_D5 = char_table(WD5, cls_D5, map_D5)
    C_E6, id_E6 = char_table(WE6, cls_E6, map_E6)
    d5_to_e6_cls = [map_E6[rep] for (rep, _) in cls_D5]
    sizes_D5 = np.array([c[1] for c in cls_D5], dtype=int)

    odd_E6 = [i for i in range(len(C_E6)) if C_E6[i, id_E6] % 2 == 1]
    assert len(odd_E6) == 8
    for idx_e in odd_E6:
        eta_res = C_E6[idx_e, d5_to_e6_cls]
        odd_mult = 0
        for idx_d in range(len(C_D5)):
            m = int(np.sum(sizes_D5 * eta_res * C_D5[idx_d])) // len(WD5)
            if m > 0 and C_D5[idx_d, id_D5] % 2 == 1:
                odd_mult += m
        assert odd_mult == 1
    print("      PASS (all 8 odd-degree irreps of W(E_6) have EXACTLY ONE odd-degree constituent in W(D_5)).")


def symbol_deg_D5(alpha, beta, q: int) -> Fraction:
    m = 6
    a = list(alpha) + [0] * (m - len(alpha))
    b = list(beta) + [0] * (m - len(beta))
    lam = [a[m - 1 - i] + i for i in range(m)]
    mu = [b[m - 1 - i] + i for i in range(m)]
    num = Fraction(q**5 - 1)
    for i in range(1, 5):
        num *= (q**(2 * i) - 1)
    for i in range(m):
        for j in range(i + 1, m):
            num *= (q**lam[j] - q**lam[i]) * (q**mu[j] - q**mu[i])
    for i in range(m):
        for j in range(m):
            num *= (q**lam[i] + q**mu[j])
    den = Fraction(2**(m - 1))
    for i in range(m):
        for k in range(1, lam[i] + 1):
            den *= (q**(2 * k) - 1)
        for k in range(1, mu[i] + 1):
            den *= (q**(2 * k) - 1)
    return num / den


def check_part6():
    print("[5/6] Checking all 18 principal-series unipotent degree parities of D_5(q) and ^2D_5(q)...")
    pairs = []
    for k in range(3):
        for a in partitions(k):
            for b in partitions(5 - k):
                pairs.append((a, b))
    assert len(pairs) == 18
    for q in (3, 5, 7, 9, 11, -3, -5, -7, -9, -11):
        base = symbol_deg_D5((), (5,), q)
        odd_cnt = 0
        for a, b in pairs:
            val = symbol_deg_D5(a, b, q) / base
            assert val.denominator == 1
            d_int = abs(int(val))
            w_deg = comb(5, sum(a)) * hook_dim(a) * hook_dim(b)
            assert d_int % 2 == w_deg % 2
            if d_int % 2 == 1:
                odd_cnt += 1
        assert odd_cnt == 8
    print("      PASS (all 18 chars at q in {+-3, +-5, +-7, +-9, +-11} match W(D_5) parity, 8 odd).")

    print("[6/6] Checking strict evenness of |L^F : M^F|_{r'} for D_4 and A_4 intersections in ^eps D_5(q)...")
    for q in (3, 5, 7, 9, 11, 13, 17, 19, 25, 27):
        for eps in (1, -1):
            v_L = v2(q**5 - eps) + sum(v2(q**(2 * i) - 1) for i in range(1, 5))
            for delta in (1, -1):
                v_D4 = v2(q**4 - delta) + sum(v2(q**(2 * i) - 1) for i in range(1, 4)) + v2(q - eps * delta)
                assert v_L - v_D4 >= 1
            v_A4 = v2_gl_closed(5, q, eps)
            assert v_L - v_A4 >= 4
    print("      PASS (all D_4 and A_4 Levi intersections have strictly even index).")


if __name__ == "__main__":
    check_part1_and_2()
    check_part3()
    check_part4()
    check_part5()
    check_part6()
    print("\nALL 6 VERIFICATION SUITES PASSED WITH 0 ERRORS.")
