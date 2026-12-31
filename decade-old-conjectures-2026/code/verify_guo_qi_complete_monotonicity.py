#!/usr/bin/env python3
"""
Independent Certified Verification for Wave 16 UBT-02:
Complete Disproof of Guo-Qi (2014) Complete Monotonicity Conjecture on BOTH (-1, inf) and (0, inf).

Conjecture (Guo & Qi, Analysis (Berlin) 34(2):201-208, 2014, Remark 3.7;
            repeated as open on (0, inf) in Qi & Mortici, arXiv:1503.03020, 2015, p. 2):
  Q(x) = exp(psi(x+1)) - x is completely monotonic on (-1, inf) [and on (0, inf)],
  i.e., (-1)^k Q^{(k)}(x) >= 0 for all k >= 0.

Proof of formula:
  For k >= 2, (-1)^k Q^{(k)}(x) = (-1)^k (d/dx)^k exp(psi(x+1)).
  Since (d/dx)^m psi(x+1) = (-1)^{m+1} m! zeta(m+1, x+1) for m >= 1,
  Taylor expansion around x gives:
    exp(psi(x+1-t) - psi(x+1)) = exp( - sum_{m=1}^inf zeta(m+1, x+1) t^m )
                               = sum_{k=0}^inf d_k(x) t^k,
  where d_k(x) = ((-1)^k / k!) * exp(-psi(x+1)) * (d/dx)^k exp(psi(x+1)).
  Differentiating log G_x(t) yields the exact recurrence:
    d_0(x) = 1,
    d_k(x) = -(1/k) * sum_{m=1}^k m * zeta(m+1, x+1) * d_{k-m}(x).
  Hence for EVERY k >= 2, (-1)^k Q^{(k)}(x) = k! * exp(psi(x+1)) * d_k(x) has the exact same sign as d_k(x).
  (Note: for k=1, (-1)^1 Q'(x) = 1 - exp(psi(x+1)) * zeta(2, x+1) > 0, whereas d_1(x) = -zeta(2, x+1) < 0.)

Certified outward-rounded interval arithmetic (mpmath.iv, 60-digit precision):
  Using the elementary integral test for decreasing f(n) = (n+x+1)^{-s} (s >= 2, x > -1):
    sum_{n=0}^{N-1} (n+x+1)^{-s} + (N+x+1)^{1-s}/(s-1)
      <= zeta(s, x+1)
      <= sum_{n=0}^{N-1} (n+x+1)^{-s} + (N+x)^{1-s}/(s-1).
"""

from mpmath import iv, mp


def certified_hurwitz_zeta(s: int, a_iv, N: int = 400):
    """Certified enclosure of zeta(s, a) = sum_{n=0}^inf (n+a)^{-s} for integer s >= 2, a > 0."""
    assert s >= 2
    partial = iv.mpf(0)
    for n in range(N):
        partial += (a_iv + n) ** (-s)
    lo_tail = ((a_iv + N) ** (1 - s)) / (s - 1)
    hi_tail = ((a_iv + N - 1) ** (1 - s)) / (s - 1)
    tail = iv.mpf([lo_tail.a, hi_tail.b])
    return partial + tail


def compute_dk_certified(x_num: int, x_den: int, k_max: int, N: int = 500):
    iv.dps = 60
    x_iv = iv.mpf(x_num) / iv.mpf(x_den)
    a_iv = x_iv + 1
    z = {m: certified_hurwitz_zeta(m + 1, a_iv, N=N) for m in range(1, k_max + 1)}
    d = [iv.mpf(1)]
    for k in range(1, k_max + 1):
        s = iv.mpf(0)
        for m in range(1, k + 1):
            s += m * z[m] * d[k - m]
        d.append(-s / k)
    return d


def fmt_iv(v, digits=10):
    lo = mp.mpf(v.a)
    hi = mp.mpf(v.b)
    return f"[{mp.nstr(lo, digits)}, {mp.nstr(hi, digits)}]"


def verify_ubt02():
    print("=== Wave 16 UBT-02 Independent Certified Verification (Guo-Qi 2014) ===")
    test_points = [
        (0, 1, 12, 11),      # x = 0: d_11(0) < 0
        (1, 1000, 12, 11),   # x = 0.001 > 0: d_11(0.001) < 0
        (1, 100, 12, 11),    # x = 0.01 > 0: d_11(0.01) < 0
        (1, 10, 13, 12),     # x = 0.1 > 0: d_12(0.1) < 0
        (1, 1, 23, 22),      # x = 1 > 0: d_22(1) < 0
    ]

    for num, den, k_max, k_neg in test_points:
        d = compute_dk_certified(num, den, k_max, N=600)
        val = d[k_neg]
        print(f"x = {num}/{den}: d_{k_neg}(x) in {fmt_iv(val, 10)}")
        assert mp.mpf(val.b) < 0, f"FAILED: upper endpoint not strictly negative at x={num}/{den}, k={k_neg}"
        if num == 0 and den == 1:
            for k in range(2, 11):
                assert mp.mpf(d[k].a) > 0, f"Expected d_{k}(0) > 0"
            print(f"  Also certified d_2(0)..d_10(0) > 0; d_10(0) in {fmt_iv(d[10], 10)}")

    # Cross-check with mpmath high-precision numerical differentiation of exp(psi(x+1)) - x at x=0.01, k=11
    mp.dps = 80
    f = lambda t: mp.exp(mp.digamma(t + 1)) - t
    deriv11 = mp.diff(f, mp.mpf('0.01'), 11)
    signed_deriv11 = (-1) ** 11 * deriv11
    d11_from_diff = signed_deriv11 / (mp.factorial(11) * mp.exp(mp.digamma(mp.mpf('1.01'))))
    d_check = compute_dk_certified(1, 100, 11, N=600)[11]
    print(f"\nCross-check at x=1/100, k=11:")
    print(f"  mp.diff -> d_11(1/100) = {mp.nstr(d11_from_diff, 12)}")
    print(f"  iv cert -> d_11(1/100) in {fmt_iv(d_check, 12)}")
    assert mp.mpf(d_check.a) <= d11_from_diff <= mp.mpf(d_check.b), "Cross-check outside certified interval!"
    assert signed_deriv11 < 0

    print("\nOVERALL STATUS: PASS (UBT-02 independently certified on both (-1, inf) and (0, inf))")


if __name__ == "__main__":
    verify_ubt02()
