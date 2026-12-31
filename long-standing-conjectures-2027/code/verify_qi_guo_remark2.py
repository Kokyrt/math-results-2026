#!/usr/bin/env python3
"""Independent verification for W18-09: Disproof of Qi & Guo (2010/2012) Remark 2 (arXiv:1001.1496v1)."""
import mpmath as mp

def main():
    mp.mp.dps = 80
    def L(x):
        return (x * mp.log(mp.pi) - mp.loggamma(x + 1)) / (mp.log(x**2 + 1) - mp.log(x + 1))

    # 1. Verify asymptotic formula x * (log x)^2 * L''(x) -> -(1 + log(pi)) as x -> inf
    target = -(1 + mp.log(mp.pi))
    for xv in [100, 1000, 10000, 100000]:
        x = mp.mpf(xv)
        L2 = mp.diff(L, x, 2)
        scaled = x * (mp.log(x)**2) * L2
        print(f"x={xv:6d}: L''(x)={mp.nstr(L2, 10)}, x*(ln x)^2*L''(x)={mp.nstr(scaled, 10)} (limit={mp.nstr(target, 10)})")
        assert L2 < 0

    # 2. Find exact smallest integer n >= 3 where sequence (a_n) violates log-convexity (a_{n+1}^2 > a_n * a_{n+2})
    first_n = None
    for n in range(3, 200):
        # ln(a_{n+2}) - 2 ln(a_{n+1}) + ln(a_n) < 0  <=>  a_{n+1}^2 > a_n * a_{n+2}
        diff2 = L(mp.mpf(n + 2) / 2) - 2 * L(mp.mpf(n + 1) / 2) + L(mp.mpf(n) / 2)
        if diff2 < 0 and first_n is None:
            first_n = n
            print(f"Smallest integer counterexample for sequence (a_n): n = {n}, Delta^2 ln(a_n) = {mp.nstr(diff2, 15)} < 0")
            break
    assert first_n is not None
    # Verify continuous function L''(x) < 0 at explicit point x = 10
    L2_10 = mp.diff(L, mp.mpf(10), 2)
    print(f"At x = 10: L''(10) = {mp.nstr(L2_10, 15)} < 0")
    assert L2_10 < 0
    print("W18-09 PASS: Qi & Guo (2010/2012) Remark 2 completely disproved for both G(x) and (a_n).")

if __name__ == "__main__":
    main()
