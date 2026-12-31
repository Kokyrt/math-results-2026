#!/usr/bin/env python3
"""
Independent verifier for Wave 16 UBT-10:
Complete Disproof of Zhi-Wei Sun (Sep 22, 2013, arXiv:1309.1679v9, Conjecture 3.10(ii)):
  For any set A of n > 3 distinct nonzero real numbers, there is a circular permutation
  (a_1, ..., a_n) of A such that a_1-a_2, ..., a_n-a_1 are pairwise distinct AND
  a_1 a_2, ..., a_n a_1 are pairwise distinct, unless |A|=4 and A={+/- s, +/- t}.

Verifies:
1. Infinite 1-parameter family A(s) = {2s, 3s, 4s, 6s} (s in R\{0}):
   - |A(s)| = 4 > 3, all elements nonzero and pairwise distinct, all same sign
     (so A(s) is NEVER of the form {+/- u, +/- v}).
   - All 24 linear permutations (all 6 circular equivalence classes) fail to have both
     pairwise distinct adjacent differences and pairwise distinct adjacent products.
"""
import itertools
import sympy as sp


def main():
    s = sp.Symbol("s", real=True, nonzero=True)
    A = [2 * s, 3 * s, 4 * s, 6 * s]
    assert len(set(A)) == 4
    # Check A(s) is not of form {+/- u, +/- v}: all ratios are strictly positive
    for x in A:
        for y in A:
            assert sp.simplify(x + y) != 0

    print("=== Symbolic verification of all 24 linear permutations of A(s) = {2s, 3s, 4s, 6s} ===")
    all_fail = True
    circular_checked = 0
    for perm in itertools.permutations(A):
        diffs = [sp.simplify(perm[i] - perm[(i + 1) % 4]) for i in range(4)]
        prods = [sp.simplify(perm[i] * perm[(i + 1) % 4]) for i in range(4)]
        diff_ok = len(set(diffs)) == 4
        prod_ok = len(set(prods)) == 4
        if diff_ok and prod_ok:
            all_fail = False
        if perm[0] == 2 * s:
            circular_checked += 1
            reason = []
            if not diff_ok:
                reason.append("diff collision")
            if not prod_ok:
                reason.append("prod collision")
            print(f"  Class {circular_checked}: {perm} -> diffs={diffs}, prods={prods} -> FAIL ({' & '.join(reason)})")

    assert circular_checked == 6
    assert all_fail, "Found a valid permutation!"
    print("\nVerified 6/6 circular classes (24/24 linear permutations) fail for ALL s != 0.")
    print("ALL INDEPENDENT CHECKS PASSED FOR UBT-10 (Zhi-Wei Sun 2013 Conjecture 3.10(ii) Disproof)!")


if __name__ == "__main__":
    main()
