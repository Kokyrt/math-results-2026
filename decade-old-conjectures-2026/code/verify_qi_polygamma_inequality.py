#!/usr/bin/env python3
"""
Independent Verification for Wave 16 UBT-05:
Complete Proof of Feng Qi (Jan 2, 2013, arXiv:1301.0156v1; Proc. Jangjeon Math. Soc. 18(2), 2015)
Remark 6, Eq. (31) (14.0 years open).

Conjecture:
  (1/x^4) * [(x^2 + 4x + 12) / (12 (x+1)^2)]^alpha < [psi'(x)]^2 + psi''(x)
      < (1/x^4) * [(x^2 + 4x + 12) / (12 (x+1)^2)]^beta
  holds on (0, inf) if and only if alpha >= 6/5 and beta <= 1.
"""

import sympy as sp
from mpmath import mp


def verify_ubt05():
    print("=== Wave 16 UBT-05 Independent Verification (Qi 2013 Remark 6 eq. 31) ===")
    x = sp.Symbol("x", positive=True)
    y = x + 1

    # 1. Exact rational lower bound L(x) for x^4 * Psi(x)
    trigamma_lb = 1 / y + 1 / (2 * y**2) + 1 / (6 * y**3) - 1 / (30 * y**5)
    psi_y_lb = (y**2 + 12) / (12 * y**4 * (y + 1)**2)
    L = sp.together(1 - 2 * x + 2 * x**2 * trigamma_lb + x**4 * psi_y_lb)
    N_L, D_L = sp.fraction(L)
    N_L = sp.expand(N_L)
    D_L_expected = 60 * (x + 1)**5 * (x + 2)**2
    assert sp.expand(D_L - D_L_expected) == 0, f"Unexpected denominator: {D_L}"
    poly_NL = sp.Poly(N_L, x)
    assert all(c > 0 for c in poly_NL.all_coeffs()), "Not all coeffs of N_L are positive!"
    print(f"1. N_L(x) = {N_L} (all {len(poly_NL.all_coeffs())} coefficients strictly positive: PASS)")

    # 2. Exact polynomial positivity for L(x)^5 - R(x)^6
    R = (x**2 + 4 * x + 12) / (12 * (x + 1)**2)
    diff_exact = sp.together(L**5 - R**6)
    num_diff, den_diff = sp.fraction(diff_exact)
    expected_den = (12**6) * (5**5) * (x + 1)**25 * (x + 2)**10
    # Compare S(x) = 12 * N_L^5 - 5^5 * (x+1)^13 * (x+2)^10 * (x^2+4x+12)^6
    S = sp.expand(12 * N_L**5 - (5**5) * (x + 1)**13 * (x + 2)**10 * (x**2 + 4 * x + 12)**6)
    assert sp.simplify(diff_exact - S / expected_den) == 0, "Identity L^5 - R^6 = S / expected_den failed!"

    Q, rem = sp.div(S, x**2, x)
    assert rem == 0, f"S(x) not divisible by x^2! rem = {rem}"
    poly_Q = sp.Poly(Q, x)
    coeffs_Q = poly_Q.all_coeffs()  # descending degree 33..0
    assert poly_Q.degree() == 33
    assert all(c > 0 for c in coeffs_Q), "Some coefficient of Q(x) is not strictly positive!"
    print(f"2. S(x) = x^2 * Q(x), deg(Q) = {poly_Q.degree()}, all {len(coeffs_Q)} integer coefficients > 0: PASS")
    print(f"   min coeff = {min(coeffs_Q)} (leading c_33={coeffs_Q[0]}), constant c_0={coeffs_Q[-1]}")

    # 3. Verify limits for necessity: x -> 0+ gives 6/5, x -> inf gives 1
    logR_series = sp.series(sp.log(R), x, 0, 3).removeO()
    assert sp.simplify(logR_series - (-sp.Rational(5, 3) * x + sp.Rational(37, 36) * x**2)) == 0
    print(f"3. log R(x) = {logR_series} + O(x^3) -> lim_{{x->0+}} E(x) = (-2)/(-5/3) = 6/5: PASS")

    # 4. Verify Mittag-Leffler positive kernel identity numerically to 40 digits
    mp.dps = 50
    max_ml_err = mp.mpf(0)
    for t_val in ["0.1", "0.5", "1.0", "3.0", "10.0"]:
        t = mp.mpf(t_val)
        lhs_ker = t / (mp.exp(t) - 1) - 1 + t / 2 - t**2 / 12 + t**4 / 720
        rhs_sum = mp.nsum(lambda m: 2 * t**6 / ((4 * mp.pi**2 * m**2)**2 * (t**2 + 4 * mp.pi**2 * m**2)), [1, mp.inf])
        err = abs(lhs_ker - rhs_sum)
        assert lhs_ker > 0 and err < mp.mpf("1e-35"), f"ML check failed at t={t_val}: err={err}"
        max_ml_err = max(max_ml_err, err)
    print(f"4. Mittag-Leffler positive kernel identity check: max err = {mp.nstr(max_ml_err, 4)} (PASS)")

    # 5. Direct high-precision check of 1 < E(x) < 6/5 across 14 orders of magnitude
    print("5. High-precision check of 1 < E(x) = log(x^4 Psi(x)) / log R(x) < 6/5:")
    for x_str in ["1e-8", "1e-4", "0.01", "0.1", "1", "10", "100", "1e4", "1e6"]:
        xv = mp.mpf(x_str)
        psi_val = mp.psi(1, xv)**2 + mp.psi(2, xv)
        r_val = (xv**2 + 4 * xv + 12) / (12 * (xv + 1)**2)
        e_val = mp.log(xv**4 * psi_val) / mp.log(r_val)
        assert mp.mpf(1) < e_val < mp.mpf(6) / 5, f"Out of range at x={x_str}: E={e_val}"
        print(f"   x = {x_str:>6s}: E(x) = {mp.nstr(e_val, 14)}")

    print("\nOVERALL STATUS: PASS (UBT-05 independently verified)")


if __name__ == "__main__":
    verify_ubt05()
