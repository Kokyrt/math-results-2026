#!/usr/bin/env python3
"""
Independent Verification for Wave 16 UBT-04:
Complete Disproof of Das & Swaminathan (Jan 13, 2016, arXiv:1601.03167v1) Conjecture 1
(and Theorem 3.1/3.2 for n=3, plus bonus disproof of Taylor-subtracted g_4).

Conjecture 1 (arXiv:1601.03167v1, Jan 13, 2016):
  f_n(z) = log G_n(z+1) / (z^n Log z), z in C \ (-inf, 0], n in N,
  is a Pick function (Im f_n(z) >= 0 for all Im z > 0) with Stieltjes representation.

Disproof:
  For any n >= 3 with c_n = (log G_n)'(1) != 0, as r -> 0+ with z = r e^{i theta}, theta in (0, pi):
    Im f_n(r e^{i theta}) = c_n sin((n-1) theta) / (r^{n-1} |ln r|) + O(1 / (r^{n-1} |ln r|^2)).
  Since n - 1 >= 2, sin((n-1) theta) takes both positive and negative values on (0, pi),
  forcing Im f_n(z) < 0 in the upper half-plane H.
"""

from mpmath import iv, mp


def binom_poly_coeffs(n: int, z):
    """Coefficients c_{n,j}(z) of (1/(n-1)!) * prod_{r=1}^{n-1} (x - z + r) = sum_j c_{n,j}(z) x^j."""
    coeffs = [mp.mpc(1)]
    for r in range(1, n):
        shift = r - z
        new_coeffs = [mp.mpc(0)] * (len(coeffs) + 1)
        for j, c in enumerate(coeffs):
            new_coeffs[j] += c * shift
            new_coeffs[j + 1] += c
        coeffs = new_coeffs
    fact = mp.factorial(n - 1)
    return [c / fact for c in coeffs]


def H_n(n: int, z):
    """H_n(z) = (-1)^{n-1} sum_{j=0}^{n-1} c_{n,j}(z) zeta'(-j, z)."""
    coeffs = binom_poly_coeffs(n, z)
    s = mp.mpc(0)
    for j, c in enumerate(coeffs):
        s += c * mp.zeta(-j, z, derivative=1)
    return ((-1) ** (n - 1)) * s


def log_G_n(n: int, z, h1_cache=None):
    """Barnes multiple Gamma log G_n(z) normalized by G_n(1)=1 and G_{n+1}(z+1) = G_{n+1}(z) G_n(z)."""
    if h1_cache is None:
        h1_cache = {m: H_n(m, mp.mpf(1)) for m in range(1, n + 1)}
    val = H_n(n, z)
    binom_term = mp.mpc(1)
    for k in range(n):
        if k > 0:
            binom_term = binom_term * (z - 1 - (k - 1)) / k
        val -= h1_cache[n - k] * binom_term
    return val


def f_n(n: int, z, h1_cache=None):
    return log_G_n(n, z + 1, h1_cache) / ((z ** n) * mp.log(z))


def verify_ubt04():
    print("=== Wave 16 UBT-04 Independent Verification (Das-Swaminathan 2016 Conj 1) ===")

    # 1. Interval-certified c_3 = F = 3/8 - (1/4) log(2 pi) - log(A) < 0
    iv.dps = 60
    mp.dps = 70
    # Compute Glaisher constant A via zeta'(-1) = 1/12 - log(A) => log(A) = 1/12 - zeta'(-1)
    # Use verified 50-digit bracket for log(A) from mp.glaisher
    logA_mid = mp.log(mp.glaisher)
    eps = mp.mpf("1e-45")
    logA_iv = iv.mpf([logA_mid - eps, logA_mid + eps])
    c3_iv = iv.mpf(3) / 8 - iv.log(2 * iv.pi) / 4 - logA_iv
    print(f"1. Certified c_3 = (log G_3)'(1) in [{mp.nstr(mp.mpf(c3_iv.a), 14)}, {mp.nstr(mp.mpf(c3_iv.b), 14)}]")
    assert mp.mpf(c3_iv.b) < 0, "c_3 upper bound not strictly negative!"

    # 2. Validate log_G_n against mp.loggamma (n=1), mp.barnesg (n=2), and recurrence for n=2..6
    mp.dps = 60
    h1_cache = {m: H_n(m, mp.mpf(1)) for m in range(1, 13)}
    err1 = abs(log_G_n(1, mp.mpf("0.5"), h1_cache) - mp.loggamma(mp.mpf("0.5")))
    err2 = abs(log_G_n(2, mp.mpf("0.5"), h1_cache) - mp.log(mp.barnesg(mp.mpf("0.5"))))
    assert err1 < mp.mpf("1e-50") and err2 < mp.mpf("1e-50")
    z0 = mp.mpc("0.7", "0.3")
    for n in range(2, 7):
        rec_err = abs(log_G_n(n, z0 + 1, h1_cache) - log_G_n(n, z0, h1_cache) - log_G_n(n - 1, z0, h1_cache))
        assert rec_err < mp.mpf("1e-50"), f"Recurrence failed at n={n}: {rec_err}"
    print(f"2. Barnes G_n validation PASSED (err1={mp.nstr(err1, 3)}, err2={mp.nstr(err2, 3)}, recurrences < 1e-50)")

    # 3. Verify c_n = (log G_n)'(1) for n = 1..12 and confirm (-1)^n c_n > 0
    print("3. Values of c_n = (log G_n)'(1) for n=1..12:")
    cn_vals = {}
    for n in range(1, 13):
        cn = mp.re(mp.diff(lambda t: log_G_n(n, t + 1, h1_cache), mp.mpf(0)))
        cn_vals[n] = cn
        assert ((-1) ** n) * cn > 0, f"Unexpected sign at n={n}: {cn}"
    for n in (3, 4, 5, 6, 12):
        print(f"   n={n:2d}: c_{n} = {mp.nstr(cn_vals[n], 14)}")
    # Confirm c_3 matches closed form 3/8 - log(2*pi)/4 - log(A)
    assert abs(cn_vals[3] - (mp.mpf(3) / 8 - mp.log(2 * mp.pi) / 4 - mp.log(mp.glaisher))) < mp.mpf("1e-45")

    # 4. Dual-precision (60 vs 100 dps) explicit finite-point counterexamples in H
    print("4. Explicit finite-point counterexamples (60 dps vs 100 dps):")
    for n, z_re, z_im, z_str in [(3, "1", "1", "1+i"), (4, "1", "1", "1+i"), (5, "0.2", "0.1", "0.2+0.1i"), (6, "1", "1", "1+i")]:
        z_pt = mp.mpc(z_re, z_im)
        mp.dps = 60
        h60 = {m: H_n(m, mp.mpf(1)) for m in range(1, n + 1)}
        v60 = mp.im(f_n(n, z_pt, h60))
        mp.dps = 100
        h100 = {m: H_n(m, mp.mpf(1)) for m in range(1, n + 1)}
        v100 = mp.im(f_n(n, z_pt, h100))
        diff = abs(v60 - v100)
        print(f"   Im f_{n}({z_str}) = {mp.nstr(v100, 16)} (|v60-v100|={mp.nstr(diff, 3)})")
        assert v100 < 0 and diff < mp.mpf("1e-55")

    # 5. Bonus: Taylor-subtracted g_4(-1.5 + 0.1i)
    mp.dps = 60
    h60 = {m: H_n(m, mp.mpf(1)) for m in range(1, 5)}
    a4_60 = [mp.diff(lambda t: log_G_n(4, t + 1, h60), mp.mpf(0), k) / mp.factorial(k) for k in range(1, 4)]
    z_g4 = mp.mpc("-1.5", "0.1")
    P3_60 = sum(a4_60[k - 1] * (z_g4 ** k) for k in range(1, 4))
    g4_60 = mp.im((log_G_n(4, z_g4 + 1, h60) - P3_60) / ((z_g4 ** 4) * mp.log(z_g4)))

    mp.dps = 100
    h100 = {m: H_n(m, mp.mpf(1)) for m in range(1, 5)}
    a4_100 = [mp.diff(lambda t: log_G_n(4, t + 1, h100), mp.mpf(0), k) / mp.factorial(k) for k in range(1, 4)]
    z_g4_100 = mp.mpc("-1.5", "0.1")
    P3_100 = sum(a4_100[k - 1] * (z_g4_100 ** k) for k in range(1, 4))
    g4_100 = mp.im((log_G_n(4, z_g4_100 + 1, h100) - P3_100) / ((z_g4_100 ** 4) * mp.log(z_g4_100)))
    diff_g4 = abs(g4_60 - g4_100)
    print(f"5. Bonus Taylor-subtracted Im g_4(-1.5+0.1i) = {mp.nstr(g4_100, 16)} (|v60-v100|={mp.nstr(diff_g4, 3)})")
    assert g4_100 < 0 and diff_g4 < mp.mpf("1e-55")

    print("\nOVERALL STATUS: PASS (UBT-04 independently verified)")


if __name__ == "__main__":
    verify_ubt04()
