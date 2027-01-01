#!/usr/bin/env python3
"""
Standalone verification of the counterexample to Kourovka Notebook Problem 20.28
and Theorem 1 of I. B. Gorshkov (J. Algebra Appl. 21(11), 2250226, 2022).
"""


from collections import Counter




def mat_mul(A, B):
    return (
        (A[0] * B[0] + A[1] * B[2]) % 5,
        (A[0] * B[1] + A[1] * B[3]) % 5,
        (A[2] * B[0] + A[3] * B[2]) % 5,
        (A[2] * B[1] + A[3] * B[3]) % 5,
    )




def mat_inv(A):
    return (A[3] % 5, (-A[1]) % 5, (-A[2]) % 5, A[0] % 5)




def build_sl2_5():
    elems = []
    for a in range(5):
        for b in range(5):
            for c in range(5):
                for d in range(5):
                    if (a * d - b * c) % 5 == 1:
                        elems.append((a, b, c, d))
    return elems




def main():
    H = build_sl2_5()
    H_set = set(H)
    I = (1, 0, 0, 1)
    negI = (4, 0, 0, 4)
    assert len(H) == 120
    assert I in H_set and negI in H_set


    unvisited = set(H)
    classes_H = []
    while unvisited:
        x = next(iter(unvisited))
        cl = {mat_mul(mat_mul(g, x), mat_inv(g)) for g in H}
        classes_H.append(cl)
        unvisited -= cl


    cs_H_mult = Counter(len(cl) for cl in classes_H)
    cs_H = sorted(cs_H_mult.keys())
    Z_H = [next(iter(cl)) for cl in classes_H if len(cl) == 1]


    assert cs_H == [1, 12, 20, 30]
    assert dict(cs_H_mult) == {1: 2, 12: 4, 20: 2, 30: 1}
    assert set(Z_H) == {I, negI}


    def g_mul(u, v):
        h1, r1 = u
        h2, r2 = v
        prod = mat_mul(h1, h2)
        s = r1 + r2
        if s >= 2:
            prod = mat_mul(negI, prod)
            s -= 2
        return (prod, s)


    def g_inv(u):
        h, r = u
        if r == 0:
            return (mat_inv(h), 0)
        return (mat_mul(negI, mat_inv(h)), 1)


    G = [(h, r) for h in H for r in (0, 1)]
    id_G = (I, 0)
    assert len(G) == 240


    G_set = set(G)
    for u in G:
        inv_u = g_inv(u)
        assert inv_u in G_set
        assert g_mul(u, inv_u) == id_G and g_mul(inv_u, u) == id_G


    unvisited_G = set(G)
    classes_G = []
    while unvisited_G:
        x = next(iter(unvisited_G))
        cl = {g_mul(g_mul(g, x), g_inv(g)) for g in G}
        classes_G.append(cl)
        unvisited_G -= cl


    cs_G_mult = Counter(len(cl) for cl in classes_G)
    cs_G = sorted(cs_G_mult.keys())
    assert cs_G == cs_H == [1, 12, 20, 30]
    assert dict(cs_G_mult) == {1: 4, 12: 8, 20: 4, 30: 2}


    Z_G = [next(iter(cl)) for cl in classes_G if len(cl) == 1]
    assert len(Z_G) == 4


    def elem_order(x):
        cur = x
        k = 1
        while cur != id_G:
            cur = g_mul(cur, x)
            k += 1
        return k


    z_orders = Counter(elem_order(z) for z in Z_G)
    assert dict(z_orders) == {1: 1, 2: 1, 4: 2}


    comms = set()
    for a in G:
        a_inv = g_inv(a)
        for b in G:
            comms.add(g_mul(g_mul(a_inv, g_inv(b)), g_mul(a, b)))
    derived = set(comms)
    frontier = list(comms)
    while frontier:
        x = frontier.pop()
        for y in comms:
            p = g_mul(x, y)
            if p not in derived:
                derived.add(p)
                frontier.append(p)
    assert len(derived) == 120
    assert derived == {(h, 0) for h in H}


    non_id_classes = [cl for cl in classes_G if id_G not in cl]
    divisors = [d for d in range(2, 240) if 240 % d == 0]


    def is_subgroup(S):
        for x in S:
            for y in S:
                if g_mul(x, y) not in S:
                    return False
        return True


    normal_subgroups = []
    n_cl = len(non_id_classes)


    def dfs(idx, cur_size, chosen):
        if cur_size in divisors:
            S = {id_G}
            for c_i in chosen:
                S |= non_id_classes[c_i]
            if is_subgroup(S):
                normal_subgroups.append(frozenset(S))
        if idx == n_cl or cur_size >= 120:
            return
        sz = len(non_id_classes[idx])
        if cur_size + sz <= 120:
            chosen.append(idx)
            dfs(idx + 1, cur_size + sz, chosen)
            chosen.pop()
        dfs(idx + 1, cur_size, chosen)


    dfs(0, 1, [])
    normal_sizes = sorted(len(N) for N in normal_subgroups)


    direct_decomp_found = False
    for U in normal_subgroups:
        for V in normal_subgroups:
            if len(U) * len(V) == 240 and len(U & V) == 1:
                direct_decomp_found = True
    assert not direct_decomp_found


    print("PASS: Kourovka 20.28 & Gorshkov (2022) Theorem 1 counterexample verified (pure Python GF(5)).")
    print(f"  |H| = |SL_2(5)| = {len(H)}, cs(H) = {cs_H}, multiplicities = {dict(sorted(cs_H_mult.items()))}")
    print(f"  |G| = |SL_2(5) o_{{C_2}} C_4| = {len(G)}, cs(G) = {cs_G}, multiplicities = {dict(sorted(cs_G_mult.items()))}")
    print(f"  |G'| = {len(derived)} (G' ~= SL_2(5)), Z(G) element orders = {dict(sorted(z_orders.items()))} (Z(G) ~= C_4)")
    print(f"  Proper nontrivial normal subgroup orders of G: {normal_sizes}")
    print("  Direct product decompositions G = U x V (|U|,|V| > 1): NONE (G is directly indecomposable).")
    print("  Therefore G != SL_2(5) x A for any abelian group A.")




if __name__ == "__main__":
    main()