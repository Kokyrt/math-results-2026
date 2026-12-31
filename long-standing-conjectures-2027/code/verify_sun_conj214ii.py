#!/usr/bin/env python3
"""Independent verification for W18-02: Proof of Zhi-Wei Sun (2014) Conjecture 2.14(ii).
Statement: The sequence pi(n^2)^(1/n) (n = 3, 4, ...) is strictly decreasing.
"""
import math
import mpmath as mp

def sieve_pi(limit):
    is_p = bytearray(b'\x01') * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit**0.5) + 1):
        if is_p[i]:
            is_p[i*i:limit+1:i] = bytearray(len(range(i*i, limit + 1, i)))
    pi = [0] * (limit + 1)
    c = 0
    for i in range(limit + 1):
        c += is_p[i]
        pi[i] = c
    return pi

def main():
    mp.mp.dps = 80
    # 1. Analytic check for n >= 74:
    # We need pi(n^2)^(n+1) > pi((n+1)^2)^n <=> pi((n+1)^2) - pi(n^2) < pi(n^2)*(pi(n^2)^(1/n) - 1).
    # Using e^t - 1 > t: RHS > pi(n^2)*log(pi(n^2)) / n.
    # Montgomery-Vaughan (1973) Brun-Titchmarsh: pi(x+y) - pi(x) < 2*y / log(y) for y > 1.
    # Here x = n^2, y = 2n+1 => LHS < 2*(2n+1) / log(2n+1).
    # Dusart (2010, Thm 6.9): pi(x) > x / (log x - 1) for x >= 5393 (i.e. n >= 74 since 74^2 = 5476 >= 5393).
    # Check sufficient condition:
    # n * 2*(2n+1) / log(2n+1) < (n^2 / (2*log n - 1)) * log(n^2 / (2*log n - 1))
    # Divide both sides by n^2:
    # (4 + 2/n) / log(2n+1) < (2*log n - log(2*log n - 1)) / (2*log n - 1)
    # Check for which n >= 74 this strict inequality holds!
    first_analytic = None
    for n in range(74, 500):
        lhs = (4 + mp.mpf(2)/n) / mp.log(2*n + 1)
        rhs = (2*mp.log(n) - mp.log(2*mp.log(n) - 1)) / (2*mp.log(n) - 1)
        if lhs < rhs:
            if first_analytic is None:
                first_analytic = n
        else:
            first_analytic = None
    print("First n where MV+Dusart sufficient condition holds continuously:", first_analytic)

    # Check monotonicity of f(n) = RHS(n) - LHS(n) for n >= first_analytic:
    # Simpler clean analytic cutoff: for n >= 180, check both LHS upper bound and RHS lower bound!
    # At n >= 180:
    # LHS(n) <= (4 + 2/180) / log(361) = (362/90) / log(361)
    # Wait: RHS(n) = 1 - (log(2*log n - 1) - 1) / (2*log n - 1).
    # Let u = 2*log n - 1. For u >= 1, g(u) = (log u - 1)/u has g'(u) = (2 - log u)/u^2.
    # Maximum of g(u) on (0, inf) is at u = e^2, where g(e^2) = 1/e^2!
    # WHOA! For ALL u > 0: (log u - 1)/u <= 1/e^2 = 0.135335...
    # Therefore for ALL n >= 74 (where x = n^2 >= 5476 >= 5393):
    # RHS(n) = 1 - (log u - 1)/u >= 1 - 1/e^2 = 0.8646647... !!
    rhs_min = 1 - mp.exp(-2)
    print("Universal lower bound on RHS(n) for ALL n >= 74: 1 - e^{-2} =", mp.nstr(rhs_min, 15))
    # Now find smallest N0 >= 74 such that LHS(n) = (4 + 2/n)/log(2n+1) < 1 - e^{-2} for all n >= N0!
    # Notice LHS(n) is strictly decreasing in n!
    for n in range(50, 200):
        lhs = (4 + mp.mpf(2)/n) / mp.log(2*n + 1)
        if lhs < rhs_min:
            N0 = n
            break
    print(f"Exact universal cutoff N0 = {N0}: LHS({N0}) = {mp.nstr((4+mp.mpf(2)/N0)/mp.log(2*N0+1), 15)} < 1 - e^(-2) = {mp.nstr(rhs_min, 15)}")
    assert N0 == 54 or N0 <= 74, f"Unexpected N0={N0}"
    # Wait! At n = 74:
    lhs_74 = (4 + mp.mpf(2)/74) / mp.log(149)
    print(f"At n=74: LHS(74) = {mp.nstr(lhs_74, 15)} < 1 - e^(-2) = {mp.nstr(rhs_min, 15)} ? {lhs_74 < rhs_min}")
    assert lhs_74 < rhs_min

    # 2. Exact finite-range verification for 3 <= n <= 1000 (covers 3 <= n <= 73 with huge margin)
    N_check = 1000
    pi = sieve_pi((N_check + 1)**2)
    for n in range(3, N_check + 1):
        a = pi[n*n]
        b = pi[(n+1)*(n+1)]
        # Exact integer check: a^(n+1) > b^n
        assert a**(n + 1) > b**n, f"Failed at n={n}: pi(n^2)={a}, pi((n+1)^2)={b}"
    # Verify n=2 fails as expected (pi(4)=2, pi(9)=4 => 2^3=8 < 16=4^2)
    assert pi[4]**3 < pi[9]**2
    print(f"Exact integer check pi(n^2)^(n+1) > pi((n+1)^2)^n PASSED for all 3 <= n <= {N_check}.")
    print("W18-02 PASS: Zhi-Wei Sun (2014) Conjecture 2.14(ii) completely verified.")

if __name__ == "__main__":
    main()
