#!/usr/bin/env python3
"""Standalone verification of W19-08: Peter Bala (2021) Supercongruence for OEIS A262732."""
from fractions import Fraction
from math import comb, factorial
import sympy as sp

def a_binom(n):
    return 1 if n == 0 else sum(comb(5*n, i) * comb(4*n - i - 1, n - i) for i in range(n + 1))

def a_fact2(n):
    return int((factorial(5*n) * sp.factorial2(3*n) << n) // (sp.factorial2(5*n) * factorial(3*n) * factorial(n)))

def vp(x, p):
    if x == 0: return 10**9
    x = abs(x); c = 0
    while x % p == 0: x //= p; c += 1
    return c

for n in range(26):
    assert a_binom(n) == a_fact2(n) == int((4**n) * sp.binomial(sp.Rational(5*n - 1, 2), n))

for p, r in [(5, 1), (5, 2), (7, 1), (7, 2), (11, 1), (13, 1)]:
    pr, mod3 = p**r, p**(3*r)
    phi = (p - 1) * (p**(r - 1))
    T_r = [w for w in range(1, pr) if w % p != 0]
    I_r = [v for v in range(1, pr // 2 + 1) if v % p != 0]
    prod_I = 1
    for v in I_r: prod_I = (prod_I * v) % mod3
    prod_T = 1
    for w in T_r: prod_T = (prod_T * w) % mod3
    R = ((-1)**(phi//2) * pow(4, phi, mod3) * prod_I * prod_I * pow(prod_T, -1, mod3)) % mod3
    assert R == 1

checked = 0
for p in [5, 7, 11, 13, 17, 19]:
    for k in [1, 2]:
        for n in range(1, 10):
            if n * (p**k) > 160: continue
            lhs, rhs = a_fact2(n * p**k), a_fact2(n * p**(k - 1))
            r = k + vp(n, p)
            assert vp(lhs - rhs, p) >= 3*r + vp(rhs, p)
            assert (lhs - rhs) % (p**(3*k)) == 0
            checked += 1

print(f"W19-08 OEIS A262732: PASS (Generalized Morley mod p^(3r) + {checked} supercongruence triples verified)")
