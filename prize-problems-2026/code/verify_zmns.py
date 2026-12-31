#!/usr/bin/env python3
"""Independent verification for PB-02: Zmns(n, n, s) -> 1/(e * s!) with explicit finite-n error bound."""
from fractions import Fraction
import math

def Zmns(m, n, s):
    M = min(m, n)
    total = Fraction(0)
    for r in range(s, M + 1):
        num = math.comb(r, s) * math.perm(m, r) * math.perm(n, r)
        den = math.factorial(r) * ((m * n) ** r)
        term = Fraction(num, den)
        total += term if (r - s) % 2 == 0 else -term
    return total

for s in range(0, 8):
    limit_val = 1.0 / (math.e * math.factorial(s))
    C_s = math.e * (s * s + s + 1) / math.factorial(s)
    for n in (5, 10, 20, 40):
        val = float(Zmns(n, n, s))
        assert abs(val - limit_val) <= C_s / n + 1e-15

for n in range(1, 25):
    for r in range(0, n + 1):
        prod = Fraction(1)
        for j in range(r):
            prod *= Fraction(n - j, n) ** 2
        assert 0 <= 1 - prod <= Fraction(r * (r - 1), n)

print("PASS PB-02: Zmns(n,n,s) exact rational values, product inequality, and explicit O(1/n) bound verified.")
