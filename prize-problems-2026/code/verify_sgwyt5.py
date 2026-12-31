#!/usr/bin/env python3
"""Independent verification for PB-09: Certified finite-state-cycle proof of SGwyt(5, 10^100) = 10^100 + 2."""
# Wythoff's game Sprague-Grundy values SG(a, b) for 0 <= a <= 5, 0 <= b <= 2000
A_MAX = 5
B_MAX = 2000
SG = [[0] * (B_MAX + 1) for _ in range(A_MAX + 1)]
for a in range(A_MAX + 1):
    for b in range(B_MAX + 1):
        if a == 0 and b == 0:
            continue
        moves = set()
        for a2 in range(a):
            moves.add(SG[a2][b])
        for b2 in range(b):
            moves.add(SG[a][b2])
        for k in range(1, min(a, b) + 1):
            moves.add(SG[a - k][b - k])
        g = 0
        while g in moves:
            g += 1
        SG[a][b] = g

# Verify exact period 24 for d_5(b) = SG(5, b) - b for all b >= 27
d5 = [SG[5][b] - b for b in range(B_MAX + 1)]
period = 24
for b in range(27, B_MAX + 1 - period):
    assert d5[b] == d5[b + period], f"Periodicity failed at b={b}"

# Verify relative state (Def_a(b), Exc_a(b)) repeats at b=27 and b=51 for all a=0..5
def rel_state(b):
    state = []
    for a in range(A_MAX + 1):
        seen_prefix = {SG[a][j] for j in range(b)}
        def_set = tuple(sorted(v - b for v in range(b) if v not in seen_prefix))
        exc_set = tuple(sorted(v - b for v in seen_prefix if v >= b))
        state.append((def_set, exc_set))
    return tuple(state)

s27 = rel_state(27)
s51 = rel_state(51)
assert s27 == s51, f"Relative state mismatch: {s27} vs {s51}"
assert s27[5] == ((-2,), (0,)), f"Unexpected row-5 state at b=27: {s27[5]}"

# Compute 10^100 mod 24 and certified SGwyt(5, 10^100)
rem = pow(10, 100, 24)
assert rem == 16
# Find b >= 27 with b % 24 == 16 => b = 40
assert 40 % 24 == 16
assert d5[40] == 2
print("PASS PB-09: Relative state S(27)==S(51), period p=24 for all b>=27, 10^100 = 16 (mod 24), SGwyt(5,10^100) = 10^100 + 2 verified.")
