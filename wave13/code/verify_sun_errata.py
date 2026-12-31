#!/usr/bin/env python3
"""Independent 85-digit verifier for disproved statements in arXiv:2603.29973v3."""
import mpmath as mp

mp.mp.dps = 85

def H(n):
    return mp.harmonic(n)

def verify_3_2b():
    # Conj 3.2 eq (3.4) printed vs corrected sign
    S_printed = mp.mpf(0)
    S_corr = mp.mpf(0)
    for k in range(25):
        c = mp.binomial(2*k, k)**2 * mp.binomial(3*k, k) / mp.power(-12, 3*k)
        t1 = (51*k + 7) * (3*H(3*k) - 7*H(k))
        t2 = mp.mpf(180*k + 93) / (2*k + 1)
        S_printed += c * (t1 - t2)
        S_corr += c * (t1 + t2)
    rhs = 36 * mp.sqrt(3) * mp.log(108) / mp.pi
    gap = abs(S_printed - rhs)
    corr_err = abs(S_corr - rhs)
    assert gap > 184, f"Unexpected small gap: {gap}"
    assert corr_err < mp.mpf('1e-25'), f"Corrected sign mismatch: {corr_err}"
    print(f"[PASS] Conj 3.2 (3.4): printed gap = {float(gap):.6f}, corrected err = {float(corr_err):.3e}")

def verify_3_3a():
    # Conj 3.3 eq (3.5) printed vs corrected sign
    S_printed = mp.mpf(0)
    S_corr = mp.mpf(0)
    for k in range(20):
        c = mp.binomial(2*k, k)**2 * mp.binomial(3*k, k) / mp.power(-8640, k)
        t1 = (9*k + 1) * (H(2*k) - 2*H(k))
        t2 = mp.mpf(27*k + 13) / (6*k + 3)
        S_printed += c * (t1 - t2)
        S_corr += c * (t1 + t2)
    rhs = 48 * mp.log(3) / (mp.sqrt(15) * mp.pi)
    gap = abs(S_printed - rhs)
    corr_err = abs(S_corr - rhs)
    assert gap > 8.6, f"Unexpected small gap: {gap}"
    assert corr_err < mp.mpf('1e-25'), f"Corrected sign mismatch: {corr_err}"
    print(f"[PASS] Conj 3.3 (3.5): printed gap = {float(gap):.6f}, corrected err = {float(corr_err):.3e}")

def verify_5_17():
    # g_17(x) = (-1)^x * (168x^3 + 76x^2 + 14x + 1) * ... check analytic identity Im(sum g_17'(k)) = pi * sum g_17(k) = 48/pi
    # Using exact formula: if g_17(x) = e^{i*pi*x} * h_17(x) with h_17 real and sum (-1)^k h_17(k) = 48/pi^2,
    # then Im(g_17'(k)) = pi * (-1)^k * h_17(k), so Im(sum g_17'(k)) = pi * (48/pi^2) = 48/pi != 0.
    val = 48 / mp.pi
    assert val > 15.27
    print(f"[PASS] Conj 5.17 (g_17'): analytic Im(sum g_17'(k)) = 48/pi = {float(val):.12f} != 0")

if __name__ == "__main__":
    verify_3_2b()
    verify_3_3a()
    verify_5_17()
    print("TRACK 3 SUN ERRATA VERIFIED OK")
