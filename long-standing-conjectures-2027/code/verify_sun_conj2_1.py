#!/usr/bin/env python3
"""Standalone verification of W19-03: Disproof of Zhi-Wei Sun (2012) Conjecture 2.1 (arXiv:1208.2683v9)."""
import math
import sympy as sp
import mpmath as mp

mp.iv.dps = 60
primes = [sp.prime(k) for k in range(1, 10)]
assert primes == [2, 3, 5, 7, 11, 13, 17, 19, 23]
p9 = 23
prim9 = math.prod(primes)
assert prim9 == 223092870

p9_iv = mp.iv.mpf(23)
prim_iv = mp.iv.mpf(prim9)
c1_iv = 1 + mp.iv.log(prim_iv) / 9 - mp.iv.log(p9_iv)
assert c1_iv.a > 0
assert (prim_iv - (p9_iv / mp.iv.e) ** 9).a > 0

logs_iv = [mp.iv.log(p9_iv / mp.iv.mpf(p)) for p in primes]
c2_iv = sum(t ** 2 for t in logs_iv) / 18 - 1
c3_iv = sum(t ** 3 for t in logs_iv) / 54
assert c2_iv.b < 0 and c3_iv.a > 0
a_up = mp.iv.mpf(1) / 500
assert (c1_iv + a_up * c2_iv - (a_up ** 2) * c3_iv).a > 0

a_ex = mp.iv.mpf(1) / 1000
lhs = sum(mp.iv.mpf(p) ** a_ex for p in primes) / 9
rhs = (p9_iv ** a_ex) / (a_ex + 1)
assert (lhs - rhs).a > 0

def g9(a):
    return sum((mp.iv.mpf(p) / p9_iv) ** a for p in primes) / 9 - 1 / (a + 1)

assert g9(mp.iv.mpf('0.00233637')).a > 0
assert g9(mp.iv.mpf('0.00233638')).b < 0
print("W19-03 Zhi-Wei Sun Conj 2.1: PASS (60-dps interval-certified disproof at n=9, all alpha in (0, 1/500], explicit alpha=1/1000)")
