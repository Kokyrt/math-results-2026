#!/usr/bin/env python3
"""
Independent verifier for Wave 16 UBT-08:
Complete Disproof of Zhi-Wei Sun (Sep 12, 2012, arXiv:1208.2683v9, Conjecture 2.1):
  "For any alpha > 0 we have (1/n) sum_{k=1}^n p_k^alpha < p_n^alpha / (alpha + 1)
   for all n >= 2 * ceil(alpha)^2 + ceil(alpha) + 6."

Verifies:
1. Exact rational proof that f'(0) > 0 at n = 9 (p_9 = 23):
   (2718/1000)^9 * (2*3*5*7*11*13*17*19*23) > 23^9 (and e > 2718/1000 via Taylor partial sum).
2. Certified mpmath.iv (100-digit interval arithmetic) disproof at explicit rational
   counterexamples alpha = 1/1000, 1/500, 1/2000 at n = 9 = 2*ceil(alpha)^2 + ceil(alpha) + 6.
3. Exact failure interval (0, alpha_max) at n = 9 and check of f_n'(0) for n = 9..200.
"""
from fractions import Fraction
import math
import mpmath as mp


def first_n_primes(n):
    primes = []
    cand = 2
    while len(primes) < n:
        is_p = True
        for p in primes:
            if p * p > cand:
                break
            if cand % p == 0:
                is_p = False
                break
        if is_p:
            primes.append(cand)
        cand += 1
    return primes


def main():
    primes = first_n_primes(200)
    p9_list = primes[:9]
    assert p9_list == [2, 3, 5, 7, 11, 13, 17, 19, 23]

    P9 = 1
    for p in p9_list:
        P9 *= p
    assert P9 == 223092870
    p9_pow9 = 23 ** 9
    assert p9_pow9 == 1801152661463

    # 1. Pure rational lower bound on e via sum_{k=0}^{7} 1/k! = 685/252 = 2.7182539...
    e_lo = sum(Fraction(1, math.factorial(k)) for k in range(8))
    assert e_lo == Fraction(685, 252)
    assert e_lo > Fraction(2718, 1000)
    lhs_rat = (Fraction(2718, 1000) ** 9) * P9
    assert lhs_rat > p9_pow9, "Rational lower bound check failed!"
    print("=== PART 1: Pure Rational Proof of f'(0) > 0 at n = 9 ===")
    print(f"  P_9 = {P9}, 23^9 = {p9_pow9}")
    print(f"  e > sum_{{k=0}}^7 1/k! = {e_lo} > 2718/1000")
    print(f"  (2718/1000)^9 * P_9 - 23^9 = {float(lhs_rat - p9_pow9):.6e} > 0  [EXACT RATIONAL PASS]")

    # 2. Certified mpmath.iv (100 dps) verification at explicit rational alpha values
    print("\n=== PART 2: Certified mpmath.iv (100 dps) Explicit Counterexamples at n = 9 ===")
    mp.iv.dps = 100
    iv_primes = [mp.iv.mpf(p) for p in p9_list]
    iv_p9 = mp.iv.mpf(23)

    # Verify f'(0) interval
    iv_fprime0 = (mp.iv.mpf(9) + mp.iv.log(mp.iv.mpf(P9)) - 9 * mp.iv.log(iv_p9)) / 9
    assert iv_fprime0.a > 0
    print(f"  f'(0) in [{mp.nstr(iv_fprime0.a, 18)}, {mp.nstr(iv_fprime0.b, 18)}] > 0  [PASS]")

    for num, den in [(1, 10000), (1, 2000), (1, 1000), (2, 1000)]:
        alpha = mp.iv.mpf(num) / mp.iv.mpf(den)
        ceil_a = (num + den - 1) // den
        n_min = 2 * ceil_a * ceil_a + ceil_a + 6
        assert n_min == 9
        lhs = sum(p ** alpha for p in iv_primes) / 9
        rhs = (iv_p9 ** alpha) / (alpha + 1)
        diff = lhs - rhs
        assert diff.a > 0, f"Failed at alpha={num}/{den}"
        print(
            f"  alpha={num}/{den} (n_min={n_min}): LHS - RHS in "
            f"[{mp.nstr(diff.a, 12)}, {mp.nstr(diff.b, 12)}] > 0  [COUNTEREXAMPLE PASS]"
        )

    # 3. Exact crossing root alpha_max at n = 9
    mp.mp.dps = 60
    def f_minus_1(a):
        return (a + 1) / 9 * sum((mp.mpf(p) / 23) ** a for p in p9_list) - 1

    alpha_max = mp.findroot(f_minus_1, mp.mpf("0.0023"))
    print(f"\n  Exact crossing root at n = 9: alpha_max = {mp.nstr(alpha_max, 30)}")

    # 4. Check which n in [9, 200] have f_n'(0) > 0
    pos_ns = []
    prod_log = mp.mpf(0)
    for k, p in enumerate(primes, 1):
        prod_log += mp.log(p)
        if k >= 9:
            fp0 = 1 + prod_log / k - mp.log(p)
            if fp0 > 0:
                pos_ns.append((k, p, float(fp0)))
    print(f"  All n in [9, 200] with f_n'(0) > 0 (count={len(pos_ns)}): {pos_ns[:10]}")
    print("\nALL INDEPENDENT CHECKS PASSED FOR UBT-08 (Zhi-Wei Sun 2012 Conjecture 2.1 Disproof)!")


if __name__ == "__main__":
    main()
