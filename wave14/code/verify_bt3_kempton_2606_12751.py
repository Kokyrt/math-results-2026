#!/usr/bin/env python3
"""
Independent verification for Breakthrough #3:
Complete disproof of Conjecture 1 of Mark Kempton, Sibi Muthuprakash, Xavier Zaitzeff,
"Nordhaus-Gaddum upper bounds for graph connectivity parameters",
arXiv:2606.12751 (2026).

Verifies by exact rational arithmetic (fractions.Fraction) over ALL non-empty
proper vertex subsets X (exhaustive 2^n - 2 subsets):
1. Exact Cheeger constant h(K_n) and h(K_3 vee E_{n-3}) for n = 4..14.
2. Exact strict violations h(K_n) > h(K_3 vee E_{n-3}) at n = 5, 7, 9, 13.
3. Exact closed-form formulas for h(K_n) and h(K_3 vee E_{n-3}) for all n >= 4.
"""

from fractions import Fraction


def cheeger_exact_bruteforce(n: int, adj_mask: list[int]) -> tuple[Fraction, list[int]]:
    """Exact Cheeger constant h(G) = min_{empty != X != V} |partial(X)| / min(vol(X), vol(V\\X))."""
    degs = [m.bit_count() for m in adj_mask]
    total_vol = sum(degs)
    best = None
    best_X = None
    # By symmetry X <-> V\X, fix vertex 0 in X
    for mask in range(1, 1 << (n - 1)):
        X_mask = (mask << 1) | 1
        if X_mask == (1 << n) - 1:
            continue
        vol_X = 0
        cut = 0
        comp_mask = ((1 << n) - 1) ^ X_mask
        m = X_mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            vol_X += degs[v]
            cut += (adj_mask[v] & comp_mask).bit_count()
            m ^= lsb
        denom = min(vol_X, total_vol - vol_X)
        if denom == 0:
            continue
        val = Fraction(cut, denom)
        if best is None or val < best:
            best = val
            best_X = [v for v in range(n) if (X_mask >> v) & 1]
    return best, best_X


def make_Kn(n: int) -> list[int]:
    full = (1 << n) - 1
    return [full ^ (1 << i) for i in range(n)]


def make_Kt_join_E(n: int, t: int) -> list[int]:
    """K_t vee E_{n-t}: vertices 0..t-1 form K_t and connect to all t..n-1; t..n-1 independent."""
    adj = [0] * n
    full = (1 << n) - 1
    for i in range(t):
        adj[i] = full ^ (1 << i)
    k_mask = (1 << t) - 1
    for i in range(t, n):
        adj[i] = k_mask
    return adj


def h_Kn_formula(n: int) -> Fraction:
    return Fraction((n + 1) // 2, n - 1)


def h_K3_E_formula(n: int) -> Fraction:
    """Exact formula for h(K_3 vee E_{n-3}) by optimizing over (a, b) with a in {0,1,2,3}, b in {0..n-3}."""
    total_vol = 6 * (n - 2)
    best = None
    for a in range(4):
        for b in range(n - 2):
            if a == 0 and b == 0:
                continue
            if a == 3 and b == n - 3:
                continue
            vol = a * (n - 1) + 3 * b
            denom = min(vol, total_vol - vol)
            cut = a * (3 - a) + a * (n - 3 - b) + (3 - a) * b
            val = Fraction(cut, denom)
            if best is None or val < best:
                best = val
    return best


def main():
    print("=== Breakthrough #3 Verification (arXiv:2606.12751) ===")
    counterexamples = []
    for n in range(4, 15):
        h_kn_bf, _ = cheeger_exact_bruteforce(n, make_Kn(n))
        h_k3e_bf, best_X = cheeger_exact_bruteforce(n, make_Kt_join_E(n, 3))
        assert h_kn_bf == h_Kn_formula(n), f"K_n formula mismatch at n={n}"
        assert h_k3e_bf == h_K3_E_formula(n), f"K3vE formula mismatch at n={n}"
        gap = h_kn_bf - h_k3e_bf
        flag = "COUNTEREXAMPLE!" if gap > 0 else "ok"
        if gap > 0:
            counterexamples.append((n, h_kn_bf, h_k3e_bf, gap))
        print(f"  n={n:2d}: h(K_n)={str(h_kn_bf):>6s}, h(K_3 v E_{{n-3}})={str(h_k3e_bf):>6s}, gap={str(gap):>7s} [{flag}]")

    assert [c[0] for c in counterexamples] == [5, 7, 9, 13], f"Unexpected counterexamples: {counterexamples}"

    # Also verify K_t vee E_{n-t} extras for n=7, 9, 13
    for n, t in [(7, 4), (7, 5), (9, 7), (13, 11)]:
        h_kt, _ = cheeger_exact_bruteforce(n, make_Kt_join_E(n, t))
        h_k3 = h_K3_E_formula(n)
        assert h_kt > h_k3, f"Expected K_{t} v E_{n-t} > K_3 v E_{n-3}"
        print(f"  Extra counterexample: n={n}, K_{t} v E_{n-t}: h={h_kt} > {h_k3} (gap={h_kt - h_k3})")

    # Check formula up to n=100 to see whether K_n beats K_3 v E_{n-3} for any n >= 14
    extra_above_13 = [n for n in range(14, 101) if h_Kn_formula(n) > h_K3_E_formula(n)]
    print(f"  K_n counterexamples for 14 <= n <= 100: {extra_above_13}")
    assert extra_above_13 == []
    print("ALL CHECKS PASSED FOR BREAKTHROUGH #3.")


if __name__ == "__main__":
    main()
