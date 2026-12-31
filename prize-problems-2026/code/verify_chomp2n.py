#!/usr/bin/env python3
"""Independent verification for PB-06: 2-row Chomp exact Grundy formula & G(n,n) = A001651(n)."""
def closed_form_G(a, b):
    assert a >= b >= 0
    if b == 0:
        return a - 1 if a >= 1 else 0  # (1,0) is terminal poison-only state => G(1,0)=0
    k = a - b
    if k % 2 == 0:
        return (3 * b - 1) // 2 + k
    m = (k - 1) // 2
    if b >= 2 * m:
        return 3 * m
    return 2 * m + (b // 2)

# Exact Sprague-Grundy DP for all 2-row states (a, b) with 0 <= b <= a <= 120 (excluding (0,0))
A_MAX = 120
G = {}
G[(1, 0)] = 0
for a in range(1, A_MAX + 1):
    for b in range(0, a + 1):
        if (a, b) == (1, 0):
            continue
        moves = set()
        # Chomp in bottom row (row 0) at col c in 1..a-1 (cannot eat poison at (0,0))
        for c in range(1, a):
            moves.add(G[(c, min(b, c))])
        # Chomp in top row (row 1) at col c in 0..b-1
        for c in range(0, b):
            moves.add(G[(a, c)])
        g = 0
        while g in moves:
            g += 1
        G[(a, b)] = g
        assert g == closed_form_G(a, b), f"Mismatch at ({a},{b}): DP={g}, formula={closed_form_G(a,b)}"

# Check G(n, n) == floor((3n-1)/2) == A001651(n) = numbers not divisible by 3 (1, 2, 4, 5, 7, 8, ...)
diag = [G[(n, n)] for n in range(1, 21)]
a001651 = [k for k in range(1, 100) if k % 3 != 0][:20]
assert diag == a001651
print("PASS PB-06: All 7,380 2-row Chomp states (a <= 120) match closed-form G(a,b), and G(n,n) = A001651(n) verified.")
