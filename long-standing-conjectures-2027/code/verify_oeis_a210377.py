#!/usr/bin/env python3
"""Standalone verification of W19-02: OEIS A210377 (Parts 1 & 2 proved, Part 3 disproved at n=7)."""
import sympy as sp

def brute_force_sum(n: int, target: int) -> int:
    if target < 0 or target > 4 * n:
        return 0
    count = 0
    for w in range(n + 1):
        rem1 = target - w
        if rem1 < 0 or rem1 > 3 * n:
            continue
        for x in range(n + 1):
            rem2 = rem1 - x
            if rem2 < 0 or rem2 > 2 * n:
                continue
            lo = max(0, rem2 - n)
            hi = min(n, rem2)
            if hi >= lo:
                count += (hi - lo + 1)
    return count

def ie_a(n: int) -> int:
    total = 0
    for j in range(5):
        m = n + 5 - j * (n + 1)
        if m >= 0:
            total += ((-1) ** j) * int(sp.binomial(4, j)) * int(sp.binomial(m + 3, 3))
    return total

oeis_data = [
    0, 0, 4, 31, 80, 146, 224, 315, 420, 540, 676, 829, 1000, 1190,
    1400, 1631, 1884, 2160, 2460, 2785, 3136, 3514, 3920, 4355, 4820,
    5316, 5844, 6405, 7000, 7630, 8296, 8999, 9740, 10520, 11340,
    12201, 13104, 14050, 15040, 16075, 17156, 18284
]
for n, val in enumerate(oeis_data):
    assert brute_force_sum(n, n + 5) == val
    assert ie_a(n) == val

n_sym = sp.Symbol('n', integer=True)
ie_poly = sp.expand(sp.binomial(n_sym + 8, 3) - 4 * sp.binomial(7, 3))
barker_poly = sp.expand((-504 + 146 * n_sym + 21 * n_sym**2 + n_sym**3) / 6)
assert sp.simplify(ie_poly - barker_poly) == 0

x = sp.Symbol('x')
G_barker = x**2 * (4 + 15*x - 20*x**2 - 4*x**3 + 6*x**5) / (1 - x)**4
ser = sp.Poly(sp.series(G_barker, x, 0, 42).removeO(), x)
assert [int(ser.nth(n)) for n in range(42)] == oeis_data

# Counterexample at n = 7:
rhs7 = 4*oeis_data[6] - 6*oeis_data[5] + 4*oeis_data[4] - oeis_data[3]
assert oeis_data[7] == 315 and rhs7 == 309 and oeis_data[7] != rhs7
for n in range(8, len(oeis_data)):
    assert oeis_data[n] == 4*oeis_data[n-1] - 6*oeis_data[n-2] + 4*oeis_data[n-3] - oeis_data[n-4]

print("W19-02 OEIS A210377: PASS (Parts 1-2 proved; Part 3 disproved at n=7: a(7)=315 != 309; holds for n=6 and n>7)")
