#!/usr/bin/env python3
"""Independent verification of the infinite-family disproof of Conjecture 3.3
in Jensen, Morvai, Speeter, Welch, Yeomans (arXiv:2405.07947, PUMP J. 8, 2025)
on the gonality of Ferrers rook graphs R(F_a) for F_a = (a, 2, 1^{a-2}), a >= 5.
Verifies:
1. Conjecture 3.3 case (4) applies and predicts min deg(D_{x,y}) = 2a - 3.
2. Explicit divisor D_0 of degree a + 1 fires through S_1 -> D_1 and S_2 -> D_2,
   with D_0, D_1, D_2 all effective and Supp(D_0) U Supp(D_1) U Supp(D_2) = F_a.
3. Dhar's burning algorithm independently confirms rk(D_0) >= 1 for a = 5..15.
"""
def ferrers_Fa(a):
    verts = [(x, 1) for x in range(1, a + 1)] + [(1, y) for y in range(2, a + 1)] + [(2, 2)]
    return sorted(set(verts))

def build_rook_adj(verts):
    adj = {v: set() for v in verts}
    for u in verts:
        for v in verts:
            if u != v and (u[0] == v[0] or u[1] == v[1]):
                adj[u].add(v)
    return adj

def fire_subset(adj, D, S):
    D2 = dict(D)
    S = set(S)
    for u in S:
        for v in adj[u]:
            if v not in S:
                D2[u] -= 1
                D2[v] += 1
    return D2

def dhar_can_reach(adj, D, target):
    # Check if D - (target) is equivalent to an effective divisor via Dhar's burning
    cur = dict(D)
    cur[target] -= 1
    while cur[target] < 0:
        # Burn from target
        burnt = {target}
        changed = True
        while changed:
            changed = False
            for v in adj:
                if v not in burnt:
                    burnt_nbrs = sum(1 for u in adj[v] if u in burnt)
                    if burnt_nbrs > cur[v]:
                        burnt.add(v)
                        changed = True
        unburnt = set(adj.keys()) - burnt
        if not unburnt:
            return False
        cur = fire_subset(adj, cur, unburnt)
    return all(val >= 0 for val in cur.values())

def main():
    for a in range(5, 16):
        verts = ferrers_Fa(a)
        vset = set(verts)
        assert len(verts) == 2 * a
        adj = build_rook_adj(verts)
        # Check Conj 3.3 case (4)
        k = kp = a
        l = lp = 2
        assert (l, k - l + 1) not in vset and (kp - lp + 1, lp) not in vset
        min_dxy = min(
            sum(1 for (xp, yp) in verts if xp != x and yp != y)
            for x in range(2, a + 2)
            for y in range(2, a + 2)
            if (x, y) not in vset
        )
        assert min_dxy == 2 * a - 3, f"a={a}: min_dxy={min_dxy}"

        # Explicit divisor D0 of degree a + 1
        D0 = {v: 0 for v in verts}
        D0[(2, 1)] = 2
        for x in range(3, a + 1):
            D0[(x, 1)] = 1
        D0[(1, 4)] = 1
        assert sum(D0.values()) == a + 1

        S1 = [(x, 1) for x in range(2, a + 1)]
        D1 = fire_subset(adj, D0, S1)
        assert all(val >= 0 for val in D1.values())
        S2 = [(x, 1) for x in range(1, a + 1)] + [(2, 2)]
        D2 = fire_subset(adj, D1, S2)
        assert all(val >= 0 for val in D2.values())

        supp_union = {v for D in (D0, D1, D2) for v, c in D.items() if c > 0}
        assert supp_union == vset

        # Independent Dhar's burning algorithm check for EVERY vertex
        for v in verts:
            assert dhar_can_reach(adj, D0, v), f"Dhar failed for a={a}, v={v}"

    print("CHECK PASS: Infinite family F_a = (a, 2, 1^{a-2}) verified for a=5..15 (gap = a - 4 -> inf).")
    print("Both 2-step explicit firing and Dhar's burning algorithm confirm rk(D_0) >= 1.")
    print("OVERALL BT-10: PASS")

if __name__ == "__main__":
    main()
