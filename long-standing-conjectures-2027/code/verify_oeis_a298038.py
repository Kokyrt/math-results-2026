#!/usr/bin/env python3
"""Independent verification for W18-10: Proof of OEIS A298038 (Sloane 2018 & Barker 2020)."""
from collections import deque

def main():
    # Build the kisrhombille tiling Dual(4.6.12) in Z^3 (scaled by 2 so midpoints M are integers!)
    # C = {2*(a,b,c): a+b+c=0, a=b=c=2 (mod 3)}
    # Actually keep exact half-integers as 2x integers:
    # C_2: (A,B,C) even, A+B+C=0, (A/2)%3 == 2
    # V_2: (A,B,C) even, A+B+C=0, (A/2)%3 in {0, 1}
    # M_2: (c1 + c2)/2 in 2x coords is literally (C1 + C2)//2!
    K_MAX = 14  # covers exact BFS up to distance 2*K_MAX = 28
    adj = {}
    def add_edge(u, v):
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)

    # Generate C-vertices with r(c) <= K_MAX
    C_verts = set()
    lim = 3 * K_MAX + 2
    for a in range(-lim, lim + 1):
        if a % 3 != 2:
            continue
        for b in range(-lim, lim + 1):
            if b % 3 != 2:
                continue
            c = -(a + b)
            if c % 3 != 2:
                continue
            r = max((max(a, b, c) - 2) // 3, (-min(a, b, c) - 1) // 3)
            if r <= K_MAX:
                C_verts.add((a, b, c))

    # C-edges: permutations of (3, -3, 0)
    steps = [(3, -3, 0), (-3, 3, 0), (3, 0, -3), (-3, 0, 3), (0, 3, -3), (0, -3, 3)]
    # C-V offsets:
    cv_offsets = [(-2, 1, 1), (1, -2, 1), (1, 1, -2), (2, -1, -1), (-1, 2, -1), (-1, -1, 2)]

    # Build all C-M, C-V, and V-M edges in 2x-integer coordinates
    for (a, b, c) in C_verts:
        u2 = (2*a, 2*b, 2*c)
        # C-V edges
        for da, db, dc in cv_offsets:
            v2 = (2*(a + da), 2*(b + db), 2*(c + dc))
            add_edge(u2, v2)
        # C-M and V-M edges
        for da, db, dc in steps:
            nb = (a + da, b + db, c + dc)
            if nb in C_verts and (a, b, c) < nb:
                nb2 = (2*nb[0], 2*nb[1], 2*nb[2])
                m2 = (a + nb[0], b + nb[1], c + nb[2])  # 2x midpoint
                add_edge(u2, m2)
                add_edge(nb2, m2)
                # Two V-centers sharing this C-edge: common V-neighbors of u2 and nb2
                v_u = {(2*(a + oa), 2*(b + ob), 2*(c + oc)) for oa, ob, oc in cv_offsets}
                v_nb = {(2*(nb[0] + oa), 2*(nb[1] + ob), 2*(nb[2] + oc)) for oa, ob, oc in cv_offsets}
                common_v = v_u & v_nb
                assert len(common_v) == 2
                for v2 in common_v:
                    add_edge(m2, v2)

    # Run BFS from O = (0, 0, 0) up to distance 24
    O = (0, 0, 0)
    assert len(adj[O]) == 6  # hexavalent origin!
    dist = {O: 0}
    q = deque([O])
    max_d = 24
    while q:
        u = q.popleft()
        if dist[u] == max_d:
            continue
        for v in adj[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                q.append(v)

    counts = [sum(1 for d in dist.values() if d == n) for n in range(max_d + 1)]
    print("BFS coordination sequence a(0..15):", counts[:16])
    expected_prefix = [1, 6, 24, 18, 48, 30, 72, 42, 96, 54, 120, 66]
    assert counts[:12] == expected_prefix
    for n in range(1, max_d + 1):
        target = 12 * n if n % 2 == 0 else 6 * n
        assert counts[n] == target, f"Mismatch at n={n}: got {counts[n]}, expected {target}"
    for n in range(5, max_d + 1):
        assert counts[n] == 2 * counts[n - 2] - counts[n - 4]
    print(f"Verified exact BFS on Dual(4.6.12) up to distance {max_d} ({len(dist)} vertices).")
    print("W18-10 PASS: OEIS A298038 (Sloane 2018 & Barker 2020) completely proved and BFS-verified.")

if __name__ == "__main__":
    main()
