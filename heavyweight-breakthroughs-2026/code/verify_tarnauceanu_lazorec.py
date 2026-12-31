#!/usr/bin/env python3
"""Independent verification of Tarnauceanu & Lazorec (2018/2019) Conjecture 2.5
(arXiv:1805.00301, Bull. Math. Soc. Sci. Math. Roumanie 62(110)(4), 2019).
Verifies across all partitions of n for p=2 (n<=20) and p in {3,5,7,11} (n<=16):
1. Direct count of |L_1(G)| from element orders vs closed-form canonical triple (M, S, t).
2. Strict injectivity of |L_1(G)| on all abelian p-groups of order p^n.
3. Exact constructive inverse recovering the partition from (|L_1(G)|, n, p).
"""
def partitions(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest

def L1_direct(part, p):
    # part = (d_k >= ... >= d_1 >= 1), sum = n
    dk = part[0]
    total = 1
    prev_N = 1
    for i in range(1, dk + 1):
        h_i = sum(min(i, d) for d in part)
        N_i = p**h_i
        phi_pi = (p - 1) * (p**(i - 1))
        assert (N_i - prev_N) % phi_pi == 0
        total += (N_i - prev_N) // phi_pi
        prev_N = N_i
    return total

def canonical_triple(part):
    n = sum(part)
    dk = part[0]
    r = [sum(1 for d in part if d >= i) for i in range(1, dk + 1)]
    M = n - dk
    q = sum(1 for x in r if x >= 2)
    t = dk - q
    assert M + q + t == n
    if M == 0:
        return (0, frozenset(), n)
    s = 0
    S = []
    for i in range(q - 1):
        s += r[i] - 1
        S.append(s)
    return (M, frozenset(S), t)

def L1_from_triple(triple, p):
    M, S, t = triple
    if M == 0:
        return t + 1
    return 1 + sum(p**j for j in range(M)) + (t + 1) * (p**M) + sum(p**s for s in S)

def invert_L1(val, n, p):
    if val == n + 1:
        return (n,)
    # Recover (M, S, t) constructively
    if p >= 3:
        X = val - 1
        S = set()
        M = 0
        cur = X
        while True:
            # Check if remaining cur could be (t+1) with M + |S| + 1 + t = n
            t_cand = cur - 1
            if t_cand >= 0 and M >= 1 and M + (len(S) + 1) + t_cand == n:
                triple = (M, frozenset(S), t_cand)
                break
            digit = cur % p
            assert digit in (1, 2), f"Unexpected digit {digit}"
            if digit == 2:
                assert M >= 1
                S.add(M)
            cur //= p
            M += 1
    else:
        # p == 2: val = (t+2)*2^M + sum_{s in S} 2^s with S subset {1..M-1}
        S = set()
        M = 0
        cur = val
        while True:
            t_cand = cur - 2
            if t_cand >= 0 and M >= 1 and M + (len(S) + 1) + t_cand == n:
                triple = (M, frozenset(S), t_cand)
                break
            bit = cur & 1
            if bit == 1:
                assert M >= 1
                S.add(M)
            cur >>= 1
            M += 1
    M, S, t = triple
    s_list = [0] + sorted(S) + [M]
    r = [s_list[i] - s_list[i - 1] + 1 for i in range(1, len(s_list))] + [1] * t
    # Conjugate back to part
    max_r = r[0]
    part = tuple(sum(1 for x in r if x >= j) for j in range(1, max_r + 1))
    return part

def main():
    total_groups = 0
    for p, nmax in [(2, 20), (3, 16), (5, 16), (7, 16), (11, 16)]:
        for n in range(1, nmax + 1):
            seen = {}
            for part in partitions(n):
                total_groups += 1
                c_dir = L1_direct(part, p)
                tr = canonical_triple(part)
                c_tr = L1_from_triple(tr, p)
                assert c_dir == c_tr, f"Formula mismatch for p={p}, part={part}"
                assert c_dir not in seen, f"Collision for p={p}, n={n}: {part} vs {seen[c_dir]}"
                seen[c_dir] = part
                rec = invert_L1(c_dir, n, p)
                assert rec == part, f"Inverse failed for p={p}, part={part}, got {rec}"
    print(f"CHECK PASS: Verified all {total_groups} finite abelian p-groups (p=2 n<=20; p in {{3,5,7,11}} n<=16).")
    print("Direct count == Closed-form == Strict Injectivity == Constructive Inverse: 100% PASS.")
    print("OVERALL BT-04: PASS")

if __name__ == "__main__":
    main()
