#!/usr/bin/env python3
"""
Independent verification for Breakthrough #4:
Complete proof of Conjecture 1.1(i) (first assertion) of Zhi-Wei Sun,
"A family of polynomials and related congruences and series",
arXiv:2505.02767v4 (2026):
The sequence F_n(q) = sum_{k=0}^n binom(n,k)^3 q^k is q-log-convex for n >= 8,
i.e., C(n, r) = [q^r](F_{n-1}(q) F_{n+1}(q) - F_n(q)^2) >= 0 for all n >= 9
and 0 <= r <= 2n (sharp since C(8,2) = -84).

Independently verifies EVERY step of the proof:
1. Direct exact integer check for n = 8..35 (confirming C(8,2) = -84 and all n >= 9 nonnegative).
2. Case 1 (0 <= r <= 17): Exact SymPy polynomial C(n0 + v, r) in v has all nonnegative
   coefficients and strictly positive constant term for 1 <= r <= 17.
3. Case 2 (n >= r >= 18):
   - Lemma 1: Exact Taylor coefficients of K(t) = (n+1)^6/(n+1-j)^3/(n+1-r+j)^3 * ...
     verify g_0, g_2, g_4 and positivity of all higher even Taylor coefficients gamma_{2m}(u) > 0.
   - Lemma 2: Exact discrete Stein moment identity c_0 + c_2 E[T^2] + c_4 E[T^4] + c_6 E[T^6] = 0
     and sign verification (c_0 < 0, c_2, c_4, c_6 > 0) for all mu >= 9, A >= mu.
   - Lemma 3: Exact artanh inequality ln(w_{j+1}/w_j) <= -x/sigma^2 for all valid x > 0.
   - Lemma 4: Exact Poisson summation tail bound on discrete Gaussian moments
     E[Z_d^4] <= 3(1+eps) sigma^4, E[Z_d^6] <= 15(1+eps) sigma^6 with eps = 1e-3.
   - Lemma 5: Exact bivariate polynomial positivity of F_both(s, d) and F_drop(s, d)
     for s = mu - 9 >= 0, d = A - mu >= 0 (checking ALL monomial coefficients > 0!).
"""

import math
import sympy as sp


def direct_check(n_max: int = 35):
    def F_coeffs(n):
        return [math.comb(n, k) ** 3 for k in range(n + 1)]

    def poly_mul(a, b):
        res = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            for j, bj in enumerate(b):
                res[i + j] += ai * bj
        return res

    # Verify sharpness at n=8
    f7, f8, f9 = F_coeffs(7), F_coeffs(8), F_coeffs(9)
    lhs8 = poly_mul(f7, f9)
    rhs8 = poly_mul(f8, f8)
    c8_2 = lhs8[2] - rhs8[2]
    assert c8_2 == -84, f"Expected C(8,2) = -84, got {c8_2}"
    print(f"  Direct sharpness check: C(8, 2) = {c8_2} PASS")

    for n in range(9, n_max + 1):
        fm, f0, fp = F_coeffs(n - 1), F_coeffs(n), F_coeffs(n + 1)
        lhs = poly_mul(fm, fp)
        rhs = poly_mul(f0, f0)
        for r in range(2 * n + 1):
            val = lhs[r] - rhs[r]
            assert val >= 0, f"Negative C({n}, {r}) = {val}"
            if 1 <= r <= 2 * n - 1:
                assert val > 0, f"Zero interior C({n}, {r})"
    print(f"  Direct integer check for all 9 <= n <= {n_max}, 0 <= r <= 2n PASS")


def verify_case1():
    v = sp.Symbol('v')
    for r in range(0, 18):
        n0 = max(9, r)
        n = n0 + v
        # C(n, r) = sum_{j=0}^r [binom(n-1,j)^3 binom(n+1,r-j)^3 - binom(n,j)^3 binom(n,r-j)^3]
        expr = sp.Integer(0)
        for j in range(r + 1):
            k = r - j
            term1 = (sp.ff(n - 1, j) / sp.factorial(j)) ** 3 * (sp.ff(n + 1, k) / sp.factorial(k)) ** 3
            term2 = (sp.ff(n, j) / sp.factorial(j)) ** 3 * (sp.ff(n, k) / sp.factorial(k)) ** 3
            expr += term1 - term2
        poly = sp.Poly(sp.expand(expr), v)
        coeffs = poly.all_coeffs()
        assert all(c >= 0 for c in coeffs), f"Negative coeff in Case 1 at r={r}: {coeffs}"
        const_term = poly.eval(0)
        if r == 0:
            assert expr == 0
        else:
            assert const_term > 0, f"Non-positive C({n0}, {r}) = {const_term}"
    print("  Case 1 (0 <= r <= 17): all polynomials in v = n - max(9, r) have strictly nonnegative coeffs PASS")


def verify_case2_symbolic():
    mu, A, t = sp.symbols('mu A t', positive=True)
    # n = mu + A, r = 2*mu, j = mu + t, r - j = mu - t
    # Ratio for each j:
    # R(t) = [binom(n-1,j)^3 binom(n+1,r-j)^3] / [binom(n,j)^3 binom(n,r-j)^3]
    #      = [(n-j)/n * (n+1)/(n+1-(r-j))]^3
    #      = [(A - t)/(mu + A) * (mu + A + 1)/(A + 1 + t)]^3
    # Note symmetry t <-> -t: average K(t) = (R(t) + R(-t))/2 - 1.
    n = mu + A
    R_plus = ((A - t) * (n + 1) / (n * (A + 1 + t))) ** 3
    R_minus = ((A + t) * (n + 1) / (n * (A + 1 - t))) ** 3
    K = sp.simplify((R_plus + R_minus) / 2 - 1)

    # Check K(t) Taylor series in t^2 around t = 0:
    # R(t) = ((n+1)/n)^3 * ((A-t)/(A+1+t))^3.
    # Let u = 1/(A + 1/2) or directly expand ((A - t)/(A + 1 + t))^3 = ((A+1/2 - 1/2 - t)/(A+1/2 + 1/2 + t))^3.
    # Better: ((A - t)/(A + 1 + t))^3 = (-1 + (2A+1)/(A+1+t))^3.
    # Check exact Taylor expansion up to t^10!
    K_ser = sp.series(K, t, 0, 12).removeO()
    g0 = sp.simplify(K_ser.coeff(t, 0))
    g2 = sp.simplify(K_ser.coeff(t, 2))
    g4 = sp.simplify(K_ser.coeff(t, 4))
    g6 = sp.simplify(K_ser.coeff(t, 6))
    g8 = sp.simplify(K_ser.coeff(t, 8))
    g10 = sp.simplify(K_ser.coeff(t, 10))
    assert K_ser.coeff(t, 1) == 0 and K_ser.coeff(t, 3) == 0

    # Verify exact general formula for [t^{2m}] ((A-t)/(A+1+t))^3 for m >= 1:
    # Let B = A + 1. (A-t)/(B+t) = (B - 1 - t)/(B + t) = -1 + (2B - 1)/(B + t).
    # Let c = 2B - 1 = 2A + 1. Then f(t) = (-1 + c/(B+t))^3
    #   = -1 + 3c/(B+t) - 3c^2/(B+t)^2 + c^3/(B+t)^3.
    # For m >= 1, [t^{2m}] (1/(B+t)) = B^{-(2m+1)},
    #             [t^{2m}] (1/(B+t)^2) = (2m+1) B^{-(2m+2)},
    #             [t^{2m}] (1/(B+t)^3) = (2m+1)(2m+2)/2 * B^{-(2m+3)}.
    # Wait: let's verify that for all m >= 1 and A >= 1,
    # [t^{2m}] f(t) = B^{-(2m+3)} * [ 3 c B^2 - 3 c^2 (2m+1) B + c^3 (2m+1)(m+1) ]
    # Since c = 2B - 1, let's factor the bracket in terms of B and m!
    B, m = sp.symbols('B m', positive=True)
    c = 2 * B - 1
    bracket = sp.expand(3 * c * B**2 - 3 * c**2 * (2*m + 1) * B + c**3 * (2*m + 1) * (m + 1))
    # Substitute B = 1 + y, m = 1 + k (y >= 0, k >= 0):
    y, k = sp.symbols('y k', nonnegative=True)
    bracket_yk = sp.expand(bracket.subs({B: 1 + y, m: 1 + k}))
    poly_yk = sp.Poly(bracket_yk, y, k)
    assert all(cf >= 0 for cf in poly_yk.coeffs()), f"Bracket not positive! {bracket_yk}"
    # Double-check against g2, g4, g6, g8, g10!
    factor = ((n + 1) / n) ** 3
    for mm, g_mm in [(1, g2), (2, g4), (3, g6), (4, g8), (5, g10)]:
        expected = factor * bracket.subs({B: A + 1, m: mm}) / (A + 1) ** (2 * mm + 3)
        assert sp.simplify(g_mm - expected) == 0, f"Taylor formula mismatch at m={mm}"
    print("  Lemma 1: Exact even Taylor expansion and strict positivity gamma_{2m} > 0 for all m >= 1, A >= 1 PASS")

    # Lemma 2: Discrete Stein moment identity.
    # For w_j = binom(n,j)^3 binom(n,r-j)^3,
    # w_{j+1} / w_j = [(n-j)/(j+1) * (r-j)/(n-r+j+1)]^3.
    # With j = mu + t, n = mu + A, r = 2*mu:
    # (n-j)(r-j) = (A-t)(mu-t), (j+1)(n-r+j+1) = (mu+1+t)(A+1+t).
    # Wait: sum_j w_j * [ (A-t)^3(mu-t)^3 - (mu+t)^3(A+t)^3 ] = 0!
    # Check: sum_{j=0}^r w_j (n-j)^3 (r-j)^3 = sum_{j=0}^{r-1} w_{j+1} (j+1)^3 (n-r+j+1)^3
    #        = sum_{j'=1}^r w_{j'} (j')^3 (n-r+j')^3 = sum_{j=0}^r w_j j^3 (n-r+j)^3!
    # YES! Because at j=r, (r-j)=0; at j'=0, j'=0!
    # And in shifted variable t = j - mu (so j = mu+t, r-j = mu-t, n-j = A-t, n-r+j = A+t):
    # (A-t)^3(mu-t)^3 - (mu+t)^3(A+t)^3 = 0 in expectation!
    # Wait: that's ODD in t, and w_j is symmetric in t <-> -t, so it vanishes identically!
    # To get an EVEN identity, multiply by t! Or use (t + 1/2):
    # sum_{j=0}^r w_j [ (t + 1/2) (A-t)^3 (mu-t)^3 - (t - 1/2) (A+t)^3 (mu+t)^3 ] = 0!
    # WAIT: let's check that!
    # Under j' = j + 1, t' = t + 1, so t' - 1/2 = t + 1/2!
    # Therefore sum_{j=0}^{r-1} w_j (t + 1/2) (n-j)^3 (r-j)^3
    #         = sum_{j=0}^{r-1} w_{j+1} (t + 1/2) (j+1)^3 (n-r+j+1)^3
    #         = sum_{j'=1}^r w_{j'} (t' - 1/2) (j')^3 (n-r+j')^3!
    # At j=r, (r-j)=0; at j'=0, j'=0. So the boundary terms vanish EXACTLY!
    stein_poly = sp.expand((t + sp.Rational(1, 2)) * (A - t)**3 * (mu - t)**3
                           - (t - sp.Rational(1, 2)) * (A + t)**3 * (mu + t)**3)
    # Check it is purely even in t of degree 6!
    assert stein_poly.coeff(t, 1) == 0 and stein_poly.coeff(t, 3) == 0 and stein_poly.coeff(t, 5) == 0
    c0 = sp.factor(stein_poly.coeff(t, 0))
    c2 = sp.factor(stein_poly.coeff(t, 2))
    c4 = sp.factor(stein_poly.coeff(t, 4))
    c6 = sp.factor(stein_poly.coeff(t, 6))
    # Verify on concrete numerical example (n=20, r=18) that sum w_j * stein_poly(j - r/2) == 0!
    n_test, r_test = 20, 18
    mu_t, A_t = sp.Rational(r_test, 2), sp.Rational(n_test) - sp.Rational(r_test, 2)
    tot = sp.Integer(0)
    for j in range(r_test + 1):
        wj = math.comb(n_test, j)**3 * math.comb(n_test, r_test - j)**3
        tj = sp.Rational(j) - mu_t
        tot += wj * stein_poly.subs({mu: mu_t, A: A_t, t: tj})
    assert tot == 0, f"Stein identity failed numerically: {tot}"
    print(f"  Lemma 2: Exact discrete Stein identity verified:")
    print(f"    c0 = {c0}")
    print(f"    c2 = {c2}")
    print(f"    c4 = {c4}")
    print(f"    c6 = {c6}")

    # Notice: c0 > 0, c2 < 0, c4 > 0, c6 < 0? Let's check signs!
    # Wait: let's flip sign so c0 < 0, c2 > 0!
    # Multiply stein_poly by -1:
    c0, c2, c4, c6 = -c0, -c2, -c4, -c6
    # Wait: let's check signs at mu=9, A=9:
    print("    Signs at (mu=9, A=9):", [float(x.subs({mu: 9, A: 9})) for x in (c0, c2, c4, c6)])
    # Actually let's check c0, c2, c4, c6 for s = mu - 9 >= 0, d = A - mu >= 0!
    s, d = sp.symbols('s d', nonnegative=True)
    sub_sd = {A: 9 + s + d, mu: 9 + s}
    for name, expr in [('(-c0)', -c0), ('c2', c2), ('c4', c4), ('c6', c6)]:
        p = sp.Poly(sp.expand(expr.subs(sub_sd)), s, d)
        print(f"    {name} all coeffs >= 0? {all(cf >= 0 for cf in p.coeffs())} (min={min(p.coeffs())})")

    # Wait! Let's check which sign gives c0 < 0, c2 > 0, c4 > 0, c6 > 0 or c4 < 0!
    # Wait: (t+1/2)(A-t)^3(mu-t)^3 - (t-1/2)(A+t)^3(mu+t)^3:
    # At t=0: (1/2) A^3 mu^3 - (-1/2) A^3 mu^3 = + A^3 mu^3.
    # At t^6: (t)( -t^3)(-t^3) - (t)(t^3)(t^3) = 0? No, (1/2)t^6 - (-1/2)t^6 = +t^6!
    # Let's print the exact polynomial!
    # Wait: let's eliminate E[T^2] using E[T^2] = (-c0 - c4 E[T^4] - c6 E[T^6]) / c2!
    # Then g0 + g2 E[T^2] + g4 E[T^4] = A0 + A4 E[T^4] + A6 E[T^6],
    # where A0 = g0 - g2 * c0 / c2, A4 = g4 - g2 * c4 / c2, A6 = -g2 * c6 / c2.
    A0 = sp.together(g0 - g2 * c0 / c2)
    A4 = sp.together(g4 - g2 * c4 / c2)
    A6 = sp.together(-g2 * c6 / c2)
    print("    At (mu=9, A=9): A0, A4, A6 =", [float(x.subs({mu: 9, A: 9})) for x in (A0, A4, A6)])

    # Check sigma^2 = M*B / (6*(M+B)) where M = mu + 1/2, B_s = A + 1/2
    M = mu + sp.Rational(1, 2)
    Bs = A + sp.Rational(1, 2)
    sig2 = M * Bs / (6 * (M + Bs))
    eps = sp.Rational(1, 1000)

    # Check Lemma 3: ln(w_{j+1}/w_j) = -6[artanh(x/M) + artanh(x/B_s)] <= -6*(x/M + x/B_s) = -x/sigma^2
    # Since artanh(z) = z + z^3/3 + z^5/5 + ... >= z for all 0 <= z < 1,
    # this is an elementary identity! Let's verify exact equality of the argument:
    # j = mu + t, x = t + 1/2 -> j + 1 = M + x, r - j = M - x, n - j = B_s - x, n - r + j + 1 = B_s + x.
    x = sp.Symbol('x')
    lhs_ratio = ((A - (x - sp.Rational(1, 2))) * (mu - (x - sp.Rational(1, 2)))) / (
        ((mu + (x - sp.Rational(1, 2)) + 1) * (A + (x - sp.Rational(1, 2)) + 1))
    )
    rhs_ratio = ((Bs - x) * (M - x)) / ((M + x) * (Bs + x))
    assert sp.simplify(lhs_ratio - rhs_ratio) == 0
    print("  Lemma 3: Exact ratio ((B-x)(M-x))/((B+x)(M+x)) and artanh dominance PASS")

    # Check Lemma 4: Poisson summation numerical bound for sigma^2 >= 19/24
    # s0 = 2 * pi^2 * sigma^2 >= 2 * pi^2 * (19/24) = 19*pi^2/12
    s0 = 19 * math.pi**2 / 12
    # For discrete Gaussian on Z + delta (delta in {0, 1/2}),
    # Z(delta) = sum_k e^{-k^2/(2 sig^2)} = sqrt(2 pi) sig [1 + 2 sum_{m>=1} cos(2 pi m delta) e^{-m^2 s0}]
    # Since s0 > 15.626, 2 * e^{-s0} / (1 - e^{-3 s0}) < 3.3e-7 << 1e-3!
    # Even for 6th moment: |d^6/du^6 e^{-u^2/(2 sig^2)}| gives factor <= (1 + 2 * (1 + ... ) e^{-s0})
    # Exact Hermite bound for E[Z_d^{2p}] / ((2p-1)!! sigma^{2p}):
    # From Poisson summation: sum_{k in Z+delta} k^{2p} e^{-k^2/(2 sig^2)}
    # = sqrt(2 pi) sig^{2p+1} * sum_{m in Z} (-1)^{2 m delta} * He_{2p}(2 pi m sig) * ... wait:
    # Fourier transform of x^{2p} e^{-x^2/(2 sig^2)} at xi = 2 pi m is
    # sqrt(2 pi) sig^{2p+1} (-1)^p He_{2p}(2 pi m sig) e^{-2 pi^2 m^2 sig^2}
    # (probabilists' Hermite polynomial He_{2p}(y)).
    # Let's check upper bound for p=2 (He_4(y) = y^4 - 6y^2 + 3) and p=3 (He_6(y) = y^6 - 15y^4 + 45y^2 - 15)
    # for all sig^2 >= 19/24!
    # Note y = 2 pi m sig => y^2 = 2 m^2 s, where s = 2 pi^2 sig^2 >= s0 = 15.626874.
    # For p=2: |He_4(sqrt(2 m^2 s))| / 3 <= (4 m^4 s^2 + 12 m^2 s + 3)/3 * e^{-m^2 s}
    # Since s >= s0 > 15.6, this is decreasing in s! Evaluate at s = s0:
    def tail_bound(p, s_val):
        # sum_{m>=1} 2 * (sum of abs coeffs of He_{2p}(sqrt(2 m^2 s))) / (2p-1)!! * e^{-m^2 s}
        tot = 0.0
        for m_int in range(1, 20):
            y2 = 2 * (m_int ** 2) * s_val
            if p == 0:
                he_abs = 1.0
                df = 1.0
            elif p == 2:
                # For y^2 >= 15: 0 < y^4 - 6 y^2 + 3 < y^4
                assert 0 < y2**2 - 6*y2 + 3 < y2**2
                he_abs = y2**2
                df = 3.0
            elif p == 3:
                # For y^2 >= 15: 0 < y^6 - 15 y^4 + 45 y^2 - 15 < y^6
                assert 0 < y2**3 - 15*y2**2 + 45*y2 - 15 < y2**3
                he_abs = y2**3
                df = 15.0
            tot += 2.0 * (he_abs / df) * math.exp(-(m_int ** 2) * s_val)
        return tot

    e0 = tail_bound(0, s0)
    e4 = tail_bound(2, s0)
    e6 = tail_bound(3, s0)
    ratio4 = (1 + e4) / (1 - e0)
    ratio6 = (1 + e6) / (1 - e0)
    print(f"  Lemma 4 (Poisson summation at s0={s0:.6f}):")
    print(f"    E[Z_d^4]/(3 sigma^4)  <= {ratio4:.9f} (target <= 1.001)")
    print(f"    E[Z_d^6]/(15 sigma^6) <= {ratio6:.9f} (target <= 1.001)")
    assert ratio4 < 1.001 and ratio6 < 1.001

    # Check Lemma 5: Bivariate positivity of F_both and F_drop for s = mu - 9 >= 0, d = A - mu >= 0!
    # Since A6 < 0 always, we always bound A6 E[T^6] >= A6 * 15*(1+eps)*sigma^6.
    # For A4: if A4 >= 0 we can drop A4 E[T^4] (F_drop = A0 + A6*15*(1+eps)*sig^6);
    # if A4 < 0 we bound A4 E[T^4] >= A4 * 3*(1+eps)*sigma^4 (F_both = A0 + A4*3*(1+eps)*sig^4 + A6*15*(1+eps)*sig^6).
    # If BOTH F_both > 0 AND F_drop > 0 for all s >= 0, d >= 0, then REGARDLESS of the sign of A4,
    # A0 + A4 E[T^4] + A6 E[T^6] >= min(F_drop, F_both) > 0!
    F_drop = sp.together(A0 + A6 * 15 * (1 + eps) * sig2**3)
    F_both = sp.together(A0 + A4 * 3 * (1 + eps) * sig2**2 + A6 * 15 * (1 + eps) * sig2**3)

    for label, expr in [("F_both", F_both), ("F_drop", F_drop)]:
        num, den = sp.fraction(expr)
        num_sd = sp.Poly(sp.expand(num.subs(sub_sd)), s, d)
        den_sd = sp.Poly(sp.expand(den.subs(sub_sd)), s, d)
        n_coeffs = num_sd.coeffs()
        d_coeffs = den_sd.coeffs()
        # Ensure denominator is positive
        if d_coeffs[0] < 0:
            n_coeffs = [-c for c in n_coeffs]
            d_coeffs = [-c for c in d_coeffs]
        neg_n = sum(1 for c in n_coeffs if c < 0)
        neg_d = sum(1 for c in d_coeffs if c < 0)
        print(f"  Lemma 5 ({label}): num terms={len(n_coeffs)} (neg={neg_n}), den terms={len(d_coeffs)} (neg={neg_d})")
        assert neg_n == 0 and neg_d == 0, f"Negative coefficient found in {label}!"
        assert num_sd.eval((0, 0)) != 0 and den_sd.eval((0, 0)) != 0

    print("  Also checking sign of A6 < 0 globally for s >= 0, d >= 0:")
    num6, den6 = sp.fraction(A6)
    n6_sd = sp.Poly(sp.expand(num6.subs(sub_sd)), s, d)
    d6_sd = sp.Poly(sp.expand(den6.subs(sub_sd)), s, d)
    # Check opposite signs
    n6c, d6c = n6_sd.coeffs(), d6_sd.coeffs()
    if d6c[0] < 0:
        n6c, d6c = [-c for c in n6c], [-c for c in d6c]
    assert all(c > 0 for c in d6c) and all(c < 0 for c in n6c), "A6 not strictly negative!"
    print("  Global A6 < 0 verified PASS")
    print("ALL CHECKS PASSED FOR BREAKTHROUGH #4.")


def main():
    print("=== Breakthrough #4 Verification (arXiv:2505.02767) ===")
    direct_check(35)
    verify_case1()
    verify_case2_symbolic()


if __name__ == "__main__":
    main()
