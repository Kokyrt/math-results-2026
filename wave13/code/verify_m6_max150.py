#!/usr/bin/env python3
"""Independent zero-dependency verifier for the 55-class irredundant distinct
covering system of Z with min modulus 6, max modulus 150, LCM = 1,663,200.
Disproves Conjecture 1 of J. Klein (Integers 26, A38, 2026; arXiv:2508.18062).
"""
from fractions import Fraction
import math

SYSTEM = [
    (3, 6), (0, 7), (0, 8), (5, 9), (8, 10), (7, 11),
    (7, 12), (12, 14), (1, 15), (12, 16), (17, 18), (2, 20),
    (1, 21), (20, 22), (13, 24), (0, 25), (20, 27), (18, 28),
    (6, 30), (25, 32), (11, 33), (9, 35), (11, 36), (20, 40),
    (2, 42), (34, 44), (11, 45), (1, 48), (10, 50), (11, 54),
    (5, 55), (52, 56), (30, 60), (29, 63), (32, 66), (34, 70),
    (62, 72), (70, 75), (17, 77), (52, 80), (62, 84), (70, 88),
    (26, 90), (73, 96), (47, 99), (90, 100), (99, 105), (29, 108),
    (30, 110), (4, 112), (50, 120), (8, 126), (2, 132), (94, 140),
    (130, 150),
]

def main():
    moduli = [m for _, m in SYSTEM]
    assert len(SYSTEM) == 55, f"Expected 55 classes, got {len(SYSTEM)}"
    assert len(set(moduli)) == len(moduli), "Moduli not distinct"
    assert all(0 <= a < m for a, m in SYSTEM), "Residue out of range"
    assert min(moduli) == 6, f"Expected min 6, got {min(moduli)}"
    assert max(moduli) == 150, f"Expected max 150, got {max(moduli)}"

    L = 1
    for m in moduli:
        L = math.lcm(L, m)
    assert L == 1663200, f"Expected LCM 1663200, got {L}"

    cov = bytearray(L)
    for a, m in SYSTEM:
        for r in range(a, L, m):
            cov[r] += 1

    uncovered = cov.count(0)
    assert uncovered == 0, f"Found {uncovered} uncovered residues!"

    min_unique = L
    for a, m in SYSTEM:
        u = sum(1 for r in range(a, L, m) if cov[r] == 1)
        if u < min_unique:
            min_unique = u
    assert min_unique > 0, "System is redundant!"

    recip = sum(Fraction(1, m) for m in moduli)
    print("TRACK 9 COVERING SYSTEM VERIFIED OK")
    print(f"  classes      : {len(SYSTEM)}")
    print(f"  min modulus  : {min(moduli)}")
    print(f"  max modulus  : {max(moduli)}")
    print(f"  LCM          : {L}")
    print(f"  uncovered    : {uncovered} / {L}")
    print(f"  min unique   : {min_unique} (irredundant: {min_unique > 0})")
    print(f"  sum(1/m)     : {recip} ({float(recip):.8f})")

if __name__ == "__main__":
    main()
