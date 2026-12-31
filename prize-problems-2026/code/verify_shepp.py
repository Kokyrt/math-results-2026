#!/usr/bin/env python3
"""Independent verification for PB-03: Shepp Urn Asymptotics E(m, m+k) = k*sqrt(pi*m) - k^2 + O(m^(-1/2))."""
from fractions import Fraction
import math
import mpmath as mp

def E_closed(m, p):
    return Fraction((p - m) * sum(math.comb(m + p + 1, j) for j in range(m + 1)), math.comb(m + p, m))

for k in range(1, 9):
    for m in range(1, 25):
        lhs = E_closed(m, m + k)
        c_denom = math.comb(2 * m + k, m)
        mid_sum = sum(math.comb(2 * m + k + 1, j) for j in range(m + 1, m + k + 1))
        rhs = Fraction(k * (2 ** (2 * m + k + 1) - mid_sum), 2 * c_denom)
        assert lhs == rhs

mp.mp.dps = 40
for k in (1, 2, 3, 5):
    for m in (200, 1000):
        c_denom = mp.binomial(2 * m + k, m)
        mid_sum = mp.fsum(mp.binomial(2 * m + k + 1, j) for j in range(m + 1, m + k + 1))
        val = k * (mp.power(2, 2 * m + k) / c_denom - mp.mpf("0.5") * mid_sum / c_denom)
        asymp = k * mp.sqrt(mp.pi * m) - k * k
        assert abs(val - asymp) * mp.sqrt(m) < 5 * k**3 + 10

print("PASS PB-03: Exact symmetry identity and E(m,m+k) = k*sqrt(pi*m) - k^2 + O(m^(-1/2)) verified.")
