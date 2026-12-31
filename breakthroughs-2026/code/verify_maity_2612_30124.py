#!/usr/bin/env python3
"""
Independent Verification Script for Breakthrough #7:
Complete Proof of Conjecture conj:343 in Maity, Saikia, Talukdar (arXiv:2612.30124v1).

Verifies with exact integer/rational arithmetic:
  1. Binomial 3-adic valuation bound: B(q)^27 == 1 (mod 81) for B(q) = f_1^3 / f_3.
  2. Modularity of g_27(z) = eta(z)^80 / (eta(2z) eta(3z)^26) in M_{53/2}(Gamma_0(144), chi_0):
     - Newman congruences mod 24
     - Non-negative cusp orders at all 15 divisors c | 144
     - Trivial Nebentypus character chi_0 via exact Dedekind sums for all 48 units d mod 144
     - Integral-weight 4th power h^4 in M_{106}(Gamma_0(144), chi_0)
  3. Exact Sturm bound for M_{106}(Gamma_0(144)): floor(106/12 * 288) = 2544 = 4 * 636.
  4. Exact Fourier coefficient check of h(z) = (g_27 | T_{7^2})(z) - 65 g_27(z) == 0 (mod 81)
     for all 0 <= n <= 700 (strictly exceeding 636).
  5. Direct congruence check of tbar(343k + r) == 0 (mod 81) for r in {147, 245, 294}
     and tbar(49n) == 22 tbar(n) (mod 81) for (n/7) = +1 up to N = 35,000.
"""

import math
from fractions import Fraction


def legendre_7(n: int) -> int:
    r = n % 7
    if r == 0:
        return 0
    return 1 if r in (1, 2, 4) else -1


def eta_series_mod(N: int, k: int, mod: int) -> list[int]:
    """Return f_k = prod_{m>=1} (1 - q^{k*m}) mod `mod` up to q^N using Euler's pentagonal theorem."""
    res = [0] * (N + 1)
    res[0] = 1
    m = 1
    while True:
        e1 = k * m * (3 * m - 1) // 2
        e2 = k * m * (3 * m + 1) // 2
        sign = -1 if (m & 1) else 1
        if e1 > N and e2 > N:
            break
        if e1 <= N:
            res[e1] = (res[e1] + sign) % mod
        if e2 <= N:
            res[e2] = (res[e2] + sign) % mod
        m += 1
    return res


def poly_mul_mod(a: list[int], b: list[int], N: int, mod: int) -> list[int]:
    """Multiply truncated power series a * b mod (q^{N+1}, mod) exploiting sparsity of b."""
    res = [0] * (N + 1)
    nz_b = [(j, v) for j, v in enumerate(b) if v != 0]
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        lim = N - i
        for j, bj in nz_b:
            if j > lim:
                break
            res[i + j] = (res[i + j] + ai * bj) % mod
    return res


def poly_inv_mod(a: list[int], N: int, mod: int) -> list[int]:
    """Invert power series a with a[0] == 1 modulo (q^{N+1}, mod) exploiting sparsity of a."""
    assert a[0] % mod == 1
    inv = [0] * (N + 1)
    inv[0] = 1
    nz_a = [(j, v) for j, v in enumerate(a) if j > 0 and v != 0]
    for n in range(1, N + 1):
        s = 0
        for j, aj in nz_a:
            if j > n:
                break
            s += aj * inv[n - j]
        inv[n] = (-s) % mod
    return inv


def poly_pow_mod(a: list[int], exp: int, N: int, mod: int) -> list[int]:
    res = [0] * (N + 1)
    res[0] = 1
    base = a[:]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_mod(res, base, N, mod)
        e >>= 1
        if e > 0:
            base = poly_mul_mod(base, base, N, mod)
    return res


def dedekind_sum(a: int, c: int) -> Fraction:
    """Exact Dedekind sum s(a, c) for c > 0, gcd(a, c) = 1."""
    assert c > 0 and math.gcd(a, c) == 1
    s = Fraction(0)
    for r in range(1, c):
        x = Fraction(r, c)
        y = Fraction((a * r) % c, c)
        if y != 0:
            s += (x - Fraction(1, 2)) * (y - Fraction(1, 2))
    return s


def kronecker_symbol(a: int, n: int) -> int:
    """Exact Kronecker symbol (a / n) for odd positive n (or general n > 0)."""
    if n == 0:
        return 1 if abs(a) == 1 else 0
    if n == 1:
        return 1
    res = 1
    # factor out powers of 2
    v2 = 0
    while n % 2 == 0:
        n //= 2
        v2 += 1
    if v2 > 0:
        if a % 2 == 0:
            return 0
        if v2 % 2 == 1:
            r8 = a % 8
            if r8 in (3, 5):
                res = -res
    # Now n is odd positive: Jacobi symbol
    a %= n
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def verify_all():
    print("=== Breakthrough #7 Verification: Maity-Saikia-Talukdar (arXiv:2612.30124v1) conj:343 ===")

    # 1. Binomial 3-adic valuation check for B(q)^27 == 1 (mod 81)
    for k in range(1, 28):
        val = math.comb(27, k) * (3 ** k)
        assert val % 81 == 0, f"Failed 81 | C(27,{k})*3^{k}"
    print("[PASS] Step 1: C(27, k) * 3^k == 0 (mod 81) for all 1 <= k <= 27.")

    # 2. Modularity of g_27 = eta(z)^80 / (eta(2z) eta(3z)^26) on Gamma_0(144)
    N_lvl = 144
    r = {1: 80, 2: -1, 3: -26}
    sum_dr = sum(d * rd for d, rd in r.items())
    sum_Ndr = sum((N_lvl // d) * rd for d, rd in r.items())
    assert sum_dr == 0 and sum_dr % 24 == 0
    assert sum_Ndr == 10200 and sum_Ndr % 24 == 0
    print(f"[PASS] Step 2a: Newman sums = {sum_dr} and {sum_Ndr} (both == 0 mod 24).")

    # Cusp orders at all divisors c | 144
    divisors = [c for c in range(1, N_lvl + 1) if N_lvl % c == 0]
    assert len(divisors) == 15
    min_ord = None
    for c in divisors:
        ord_c = Fraction(N_lvl, 24) * sum(
            Fraction(math.gcd(c, d) ** 2 * rd, math.gcd(c, N_lvl // c) * c * d)
            for d, rd in r.items()
        )
        assert ord_c >= 0, f"Negative cusp order at c={c}: {ord_c}"
        if min_ord is None or ord_c < min_ord:
            min_ord = ord_c
    print(f"[PASS] Step 2b: All 15 cusp orders of g_27 on Gamma_0(144) are >= 0 (min = {min_ord}).")

    # Exact Nebentypus character check for g_27 (weight 53/2 = 26 + 1/2)
    # Using factorization g_27(z) = (eta(z)^2 / eta(2z)) * (eta(z)^6 / eta(3z)^2)^13:
    # Check Dedekind-sum multiplier of B^2 = eta(z)^6 / eta(3z)^2 (weight 2) on Gamma_0(9)
    # and phi(-q) = eta(z)^2 / eta(2z) = sum_{n in Z} (-1)^n q^{n^2} = theta(z + 1/2) (weight 1/2) on Gamma_0(16),
    # AND directly verify g_27 multiplier / j(gamma, z)^53 on matrices in Gamma_0(144) for all 48 units d mod 144!
    # For gamma = [[a, b], [c, d]] in Gamma_0(144) with c > 0, d > 0 odd:
    #   eta(delta * gamma z) / eta(delta z) = sqrt((cz+d)/i) * exp(pi*i * ((a+d)/(12*(c/delta)) - s(d, c/delta)))?
    # Better: use exact Rademacher formula:
    #   eta((a z + b)/(c z + d)) = eps(a,b,c,d) * sqrt(-i(cz+d)) * eta(z)
    # where eps(a,b,c,d) = exp(pi*i * ((a+d)/(12c) - s(d, c))) for c > 0.
    # For gamma_delta = [[a, delta*b], [c/delta, d]]:
    #   product_delta eps(a, delta*b, c/delta, d)^{r_delta} * (-i)^{sum r_delta / 2}
    # must equal j(gamma, z)^{53} / (cz+d)^{53/2} = (c/d) * eps_d^{-53} (Shimura's theta multiplier j(gamma,z) = (c/d) eps_d^{-1} (cz+d)^{1/2}).
    units = [d for d in range(1, N_lvl) if math.gcd(d, N_lvl) == 1]
    assert len(units) == 48
    c = N_lvl
    for d in units:
        a = pow(d, -1, c)
        b = (a * d - 1) // c
        # phase in units of pi*i for prod_delta (eta(delta*gamma z)/eta(delta z))^{r_delta} / (cz+d)^{53/2}
        phase = Fraction(0)
        for delta, rd in r.items():
            cd = c // delta
            phase += rd * (Fraction(a + d, 12 * cd) - dedekind_sum(d, cd))
        # Also each eta factor has sqrt(-i) = exp(-pi*i/4), so total (-i)^{53/2} -> -53/4 in units of pi*i
        phase -= Fraction(53, 4)
        # Shimura multiplier j(gamma, z)^{53} / (cz+d)^{53/2} = (c/d) * eps_d^{-53}
        # where eps_d = 1 if d == 1 mod 4, eps_d = i = exp(pi*i/2) if d == 3 mod 4.
        # Note (144 / d) = (12^2 / d) = +1 for all gcd(d, 144) = 1.
        kron = kronecker_symbol(c, d)
        assert kron == 1
        shimura_phase = Fraction(0) if (d % 4 == 1) else Fraction(-53, 2)
        diff = (phase - shimura_phase) % 2
        assert diff == 0, f"Character mismatch at d={d}: diff={diff}"
    print("[PASS] Step 2c: Exact Dedekind-sum check confirms g_27 has trivial character chi_0 for all 48 units d mod 144.")

    # 3. Sturm bound for h^4 in M_{106}(Gamma_0(144), chi_0)
    index_144 = 144 * 3 // 2 * 4 // 3
    assert index_144 == 288
    sturm_h4 = (106 * index_144) // 12
    assert sturm_h4 == 2544
    assert sturm_h4 % 4 == 0 and sturm_h4 // 4 == 636
    print(f"[PASS] Step 3: [SL_2(Z):Gamma_0(144)] = {index_144}, Sturm(M_106(Gamma_0(144))) = {sturm_h4} = 4 * 636.")

    # 4. Compute tbar(n) and a(n) mod 81 up to N = 49 * 700 = 34300
    M_CHECK = 700
    N_MAX = 49 * M_CHECK  # 34,300
    MOD = 81
    f1 = eta_series_mod(N_MAX, 1, MOD)
    f2 = eta_series_mod(N_MAX, 2, MOD)
    f3 = eta_series_mod(N_MAX, 3, MOD)

    inv_f1 = poly_inv_mod(f1, N_MAX, MOD)
    inv_f2 = poly_inv_mod(f2, N_MAX, MOD)
    # tbar(q) = f3 / (f1 * f2) mod 81
    tbar = poly_mul_mod(poly_mul_mod(f3, inv_f1, N_MAX, MOD), inv_f2, N_MAX, MOD)

    # Sanity check first 11 terms mod 81 against exact [1,1,3,3,8,9,18,21,39,46,78]
    expected_first11 = [1, 1, 3, 3, 8, 9, 18, 21, 39, 46, 78]
    assert tbar[:11] == expected_first11, f"Sanity mismatch: {tbar[:11]}"

    # Also independently verify B(q)^27 == 1 (mod 81) up to q^2000
    N_B = 2000
    f1_b = eta_series_mod(N_B, 1, MOD)
    f3_b = eta_series_mod(N_B, 3, MOD)
    inv_f3_b = poly_inv_mod(f3_b, N_B, MOD)
    B_q = poly_mul_mod(poly_pow_mod(f1_b, 3, N_B, MOD), inv_f3_b, N_B, MOD)
    B27 = poly_pow_mod(B_q, 27, N_B, MOD)
    assert B27[0] == 1 and all(x == 0 for x in B27[1:]), "B(q)^27 != 1 mod 81!"
    print("[PASS] Step 4a: Verified B(q)^27 == 1 (mod 81) directly up to q^2000.")

    # Check Hecke eigenvalues mod 81
    c1 = pow(7, 25, MOD)
    c2 = pow(7, 51, MOD)
    lam_eig = (1 + c2) % MOD
    assert (c1, c2, lam_eig) == (43, 64, 65)

    # Verify h(n) = (g_27 | T_{7^2})(n) - 65 * g_27(n) == 0 (mod 81) for 0 <= n <= 700
    # Since a(m) == tbar(m) (mod 81) identically, we use tbar directly.
    for n in range(0, M_CHECK + 1):
        t_hecke = (tbar[49 * n] + legendre_7(n) * c1 * tbar[n] + (c2 * tbar[n // 49] if n % 49 == 0 else 0)) % MOD
        h_n = (t_hecke - lam_eig * tbar[n]) % MOD
        assert h_n == 0, f"Hecke congruence failed at n={n}: h_n={h_n}"
    print(f"[PASS] Step 4b: h(n) == 0 (mod 81) verified for ALL 0 <= n <= {M_CHECK} (Sturm bound = 636).")

    # 5. Direct check of Conjecture conj:343 and quadratic-residue relation up to N_MAX = 34,300
    cnt_343 = 0
    for k in range(0, N_MAX // 343 + 1):
        for r_rem in (147, 245, 294):
            idx = 343 * k + r_rem
            if idx <= N_MAX:
                assert tbar[idx] == 0, f"conj:343 failed at {idx}: {tbar[idx]}"
                cnt_343 += 1

    cnt_qr = 0
    for n in range(1, M_CHECK + 1):
        if legendre_7(n) == 1:
            assert tbar[49 * n] == (22 * tbar[n]) % MOD
            cnt_qr += 1
        elif legendre_7(n) == -1:
            assert tbar[n] % 3 == 0
            assert tbar[49 * n] == 0
    print(f"[PASS] Step 5: Direct check passed for {cnt_343} conj:343 terms (up to {N_MAX}) and {cnt_qr} QR terms.")
    print("ALL VERIFICATION CHECKS PASSED (Breakthrough #7).")


if __name__ == "__main__":
    verify_all()
