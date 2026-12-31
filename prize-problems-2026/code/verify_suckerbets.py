#!/usr/bin/env python3
"""Independent verification for PB-01: Trivariate Gaussian CLT for Sucker's Bets (Ekhad & Zeilberger, 2017)."""
from fractions import Fraction
from itertools import permutations
import math
import sympy as sp

def exact_words_stats(n):
    dp = {(0, 0, 0): {(0, 0, 0): 1}}
    for _ in range(3 * n):
        ndp = {}
        for (c1, c2, c3), dist in dp.items():
            if c1 < n:
                d = ndp.setdefault((c1 + 1, c2, c3), {})
                for (s1, s2, s3), cnt in dist.items():
                    ns = (s1 - c2, s2, s3 + c3)
                    d[ns] = d.get(ns, 0) + cnt
            if c2 < n:
                d = ndp.setdefault((c1, c2 + 1, c3), {})
                for (s1, s2, s3), cnt in dist.items():
                    ns = (s1 + c1, s2 - c3, s3)
                    d[ns] = d.get(ns, 0) + cnt
            if c3 < n:
                d = ndp.setdefault((c1, c2, c3 + 1), {})
                for (s1, s2, s3), cnt in dist.items():
                    ns = (s1, s2 + c2, s3 - c1)
                    d[ns] = d.get(ns, 0) + cnt
        dp = ndp
    return dp[(n, n, n)]

for n in (1, 2, 3):
    dist = exact_words_stats(n)
    total = sum(dist.values())
    assert total == math.factorial(3 * n) // (math.factorial(n) ** 3)
    var_s1 = Fraction(sum(s1 * s1 * cnt for (s1, s2, s3), cnt in dist.items()), total)
    cov_s1s2 = Fraction(sum(s1 * s2 * cnt for (s1, s2, s3), cnt in dist.items()), total)
    var_sum = Fraction(sum((s1 + s2 + s3) ** 2 * cnt for (s1, s2, s3), cnt in dist.items()), total)
    assert var_s1 == Fraction(n * n * (2 * n + 1), 3)
    assert cov_s1s2 == Fraction(-(n ** 3), 3)
    assert var_sum == Fraction(n * n, 1)

words_222 = set(permutations([1, 1, 2, 2, 3, 3]))
assert len(words_222) == 90
for w in words_222:
    pos = {1: [], 2: [], 3: []}
    for idx, ch in enumerate(w, start=1):
        pos[ch].append(idx)
    def pair_score(a, b):
        return sum(1 if pa < pb else -1 for pa in pos[a] for pb in pos[b])
    s1, s2, s3 = pair_score(1, 2), pair_score(2, 3), pair_score(3, 1)
    T1, T2, T3 = sum(pos[1]), sum(pos[2]), sum(pos[3])
    S = s1 + s2 + s3
    assert 3 * s1 - S == 2 * (T2 - T1)
    assert 3 * s2 - S == 2 * (T3 - T2)
    assert 3 * s3 - S == 2 * (T1 - T3)

t1, t2, t3 = sp.symbols("t1 t2 t3")
Q = sp.Rational(1, 2) * (t1**2 + t2**2 + t3**2 - t1*t2 - t2*t3 - t3*t1)
for k in range(1, 5):
    poly = sp.expand(Q**(3 * k))
    coeff = poly.coeff(t1, 2 * k).coeff(t2, 2 * k).coeff(t3, 2 * k)
    mom = sp.simplify(coeff * (sp.factorial(2 * k)**3) / sp.factorial(3 * k))
    expected = sp.factorial(3 * k) * sp.factorial(2 * k) / (8**k * sp.factorial(k)**2)
    assert sp.simplify(mom - expected) == 0

N, i = sp.symbols("N i", positive=True, integer=True)
ED1_sq = sp.simplify(sp.summation(i * (N + 1 - i), (i, 1, N)) / (N * (N + 1)**2 * (N + 2)))
assert sp.simplify(ED1_sq - 1 / (6 * (N + 1))) == 0
print("PASS PB-01: Trivariate Gaussian CLT identities, exact W(n,n,n) moments (n=1..3), rank-sum identity, S(2k,2k,2k), and Hajek variance verified.")
