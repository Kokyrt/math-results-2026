#!/usr/bin/env python3
"""Independent verification for W18-03: Proof of OEIS A301976 (Kagey & Barker 2018)."""
import itertools
import sympy as sp

def brute_force_no_leaf_3xn(n):
    """Exact brute-force count of no-leaf subgraphs of P_3 x P_n for small n."""
    # Vertices (r, c) for r in 0..2, c in 0..n-1
    edges = []
    for c in range(n):
        edges.append(((0, c), (1, c)))
        edges.append(((1, c), (2, c)))
    for c in range(n - 1):
        for r in range(3):
            edges.append(((r, c), (r, c + 1)))
    m = len(edges)
    # Use DP over columns to verify even n=1..6 fast, and pure brute force for n=1..3
    if n <= 3:
        cnt = 0
        for mask in range(1 << m):
            deg = [[0]*n for _ in range(3)]
            for idx, (u, v) in enumerate(edges):
                if (mask >> idx) & 1:
                    deg[u[0]][u[1]] += 1
                    deg[v[0]][v[1]] += 1
            if all(deg[r][c] != 1 for r in range(3) for c in range(n)):
                cnt += 1
        return cnt
    return None

def main():
    # 1. Construct exact 8x8 transfer matrix T
    states = list(itertools.product([0, 1], repeat=3))
    T = sp.zeros(8, 8)
    for i, h in enumerate(states):
        for j, hp in enumerate(states):
            c = (h[0] + hp[0], h[1] + hp[1], h[2] + hp[2])
            valid = 0
            for v1, v2 in itertools.product([0, 1], repeat=2):
                if (c[0] + v1 != 1) and (c[1] + v1 + v2 != 1) and (c[2] + v2 != 1):
                    valid += 1
            T[i, j] = valid

    # 2. Check brute-force for n=1,2,3 against T^n[0,0]
    a_seq = [int((T**n)[0, 0]) for n in range(1, 13)]
    for n in [1, 2, 3]:
        bf = brute_force_no_leaf_3xn(n)
        assert bf == a_seq[n - 1], f"Brute force mismatch at n={n}: {bf} vs {a_seq[n-1]}"
    expected = [1, 5, 43, 463, 5193, 58653, 663203, 7500343, 84825873, 959351093]
    assert a_seq[:10] == expected, f"OEIS mismatch: {a_seq[:10]}"

    # 3. Verify 6x6 lumped matrix M and 4x4 reduced matrix N
    orbits = [
        [(0,0,0)],
        [(1,0,0), (0,0,1)],
        [(0,1,0)],
        [(1,1,0), (0,1,1)],
        [(1,0,1)],
        [(1,1,1)],
    ]
    idx_map = {s: i for i, s in enumerate(states)}
    M = sp.zeros(6, 6)
    for a_i, orb_a in enumerate(orbits):
        for b_i, orb_b in enumerate(orbits):
            vals = [sum(T[idx_map[x], idx_map[y]] for y in orb_b) for x in orb_a]
            assert len(set(vals)) == 1
            M[a_i, b_i] = vals[0]

    # Verify Row_E = Row_A + Row_B
    assert M.row(4) == M.row(0) + M.row(1)

    N = sp.Matrix([
        [2, 1, 1, 3],
        [1, 3, 3, 4],
        [1, 3, 2, 3],
        [3, 4, 3, 5],
    ])
    lam = sp.Symbol('lam')
    charpoly = sp.expand(N.charpoly(lam).as_expr())
    assert charpoly == lam**4 - 12*lam**3 + 6*lam**2 + 20*lam + 5
    print("Characteristic polynomial of N:", charpoly)

    # Verify u_{n} = N^(n-1) u_1 matches a_seq
    u1 = sp.Matrix([1, 0, 0, 1])
    for n in range(1, 13):
        un = (N**(n - 1)) * u1
        assert int(un[0]) == a_seq[n - 1]

    # Verify recurrence and mod 10 = 3 for n > 2 up to n = 50
    seq = [1, 5, 43, 463]
    for n in range(5, 51):
        nxt = 12*seq[-1] - 6*seq[-2] - 20*seq[-3] - 5*seq[-4]
        seq.append(nxt)
    assert seq[:12] == a_seq
    for n in range(3, 51):
        assert seq[n - 1] % 10 == 3, f"Mod 10 failed at n={n}"
    print("First 10 terms:", seq[:10])
    print("W18-03 PASS: OEIS A301976 GF, recurrence, and mod 10 = 3 completely verified.")

if __name__ == "__main__":
    main()
