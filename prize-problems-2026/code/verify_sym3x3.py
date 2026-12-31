#!/usr/bin/env python3
"""Independent verification for PB-08: Exact count of symmetric 3x3 games with only mixed NE."""
from fractions import Fraction
from itertools import permutations

total = 0
no_pure_sym = 0
no_pure_any = 0

for perm in permutations(range(9)):
    total += 1
    # Payoff matrix A[i][j] = perm[3*i + j]
    # Best response to column j is argmax_i A[i][j]
    br0 = max(range(3), key=lambda i: perm[3 * i + 0])
    br1 = max(range(3), key=lambda i: perm[3 * i + 1])
    br2 = max(range(3), key=lambda i: perm[3 * i + 2])
    br = (br0, br1, br2)
    has_pure_sym = (br[0] == 0) or (br[1] == 1) or (br[2] == 2)
    if not has_pure_sym:
        no_pure_sym += 1
        # Check if any 2-cycle exists (asymmetric pure NE (i,j) with br[j]=i and br[i]=j)
        has_2cycle = any(br[br[j]] == j for j in range(3))
        if not has_2cycle:
            no_pure_any += 1

assert total == 362880
assert no_pure_sym == 107520
assert no_pure_any == 26880
assert Fraction(no_pure_sym, total) == Fraction(8, 27)
assert Fraction(no_pure_any, total) == Fraction(2, 27)
print("PASS PB-08: Exhaustive 9!=362,880 verification: no_pure_any=26,880 (2/27), no_pure_sym=107,520 (8/27).")
