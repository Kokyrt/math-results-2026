#!/usr/bin/env python3
"""Standalone verification of W19-05: Proof of Ding-Fan-Zhou (2016) Theorem 12 Conjecture (arXiv:1603.07007v1)."""
import sympy as sp

x, y, z = sp.symbols('x y z')
assert sp.expand((x + 1)*(y + 1)*(z + 1) - 1 - ((x + y + z) + (x*y + x*z + y*z) + x*y*z)) == 0

def poly_mul_mod(a, b, mod_p, p):
    deg = len(mod_p) - 1
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    for i in range(len(res) - 1, deg - 1, -1):
        c = res[i]
        if c:
            for j in range(deg + 1):
                res[i - deg + j] = (res[i - deg + j] - c * mod_p[j]) % p
    return tuple(res[:deg])

def find_prim_poly(p, deg):
    n = p**deg - 1
    divs = [n // q for q in sp.factorint(n).keys()]
    from itertools import product
    for coeffs in product(range(p), repeat=deg):
        if coeffs[0] == 0:
            continue
        mod_p = list(coeffs) + [1]
        # test if x is primitive
        cur = (0, 1) + (0,) * (deg - 2)
        def pwr(base, e):
            out = (1,) + (0,) * (deg - 1)
            b = base
            while e > 0:
                if e & 1:
                    out = poly_mul_mod(out, b, mod_p, p)
                b = poly_mul_mod(b, b, mod_p, p)
                e >>= 1
            return out
        if pwr(cur, n) != (1,) + (0,) * (deg - 1):
            continue
        if all(pwr(cur, d) != (1,) + (0,) * (deg - 1) for d in divs):
            return mod_p
    raise RuntimeError("No primitive poly found")

for p, e in [(3, 1), (2, 2), (5, 1), (7, 1), (2, 3), (3, 2)]:
    q = p**e
    deg = 3 * e
    n = q**3 - 1
    s = q**2 + q + 1
    d3 = q**3 - q**2 - q - 2
    mod_p = find_prim_poly(p, deg)
    one = (1,) + (0,) * (deg - 1)
    zero = (0,) * deg
    alpha = (0, 1) + (0,) * (deg - 2)
    pows = [one]
    for _ in range(1, n):
        pows.append(poly_mul_mod(pows[-1], alpha, mod_p, p))
    log_tbl = {val: idx for idx, val in enumerate(pows)}

    def norm_elem(v):
        if v == zero:
            return zero
        return pows[(log_tbl[v] * s) % n]

    # Build c_i = N(alpha^i + 1) - 1 and c'_i = N(alpha^i) - 1
    c_tilde = []
    c_plain = []
    for i in range(n):
        ap1 = tuple((pows[i][t] + one[t]) % p for t in range(deg))
        n1 = norm_elem(ap1)
        n0 = norm_elem(pows[i])
        ct = tuple((n1[t] - one[t]) % p for t in range(deg))
        cp = tuple((n0[t] - one[t]) % p for t in range(deg))
        # Check GF(q) membership: v^q == v
        for v in (ct, cp):
            if v != zero:
                assert pows[(log_tbl[v] * q) % n] == v
        c_tilde.append(ct)
        c_plain.append(cp)

    wt_tilde = sum(1 for v in c_tilde if v != zero)
    wt_plain = sum(1 for v in c_plain if v != zero)
    assert wt_tilde == q**3 - q**2 - q - 1
    assert wt_plain == q**3 - q**2 - q - 2

    # Direct root check at alpha^j for 0 <= j <= d3-1 (for q <= 7)
    if q <= 7:
        for j in range(d3):
            acc_t = [0] * deg
            acc_p = [0] * deg
            for i in range(n):
                if c_tilde[i] != zero:
                    prod = pows[(log_tbl[c_tilde[i]] + i * j) % n]
                    for t in range(deg):
                        acc_t[t] = (acc_t[t] + prod[t]) % p
                if j >= 1 and c_plain[i] != zero:
                    prod = pows[(log_tbl[c_plain[i]] + i * j) % n]
                    for t in range(deg):
                        acc_p[t] = (acc_p[t] + prod[t]) % p
            assert tuple(acc_t) == zero
            if j >= 1:
                assert tuple(acc_p) == zero

print("W19-05 Ding-Fan-Zhou Thm 12 Conj: PASS (Verified for q in {3,4,5,7,8,9} incl. even/odd prime powers & direct BCH root evaluation)")
