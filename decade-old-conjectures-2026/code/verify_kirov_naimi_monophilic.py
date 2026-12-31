#!/usr/bin/env python3
"""
Independent Verification for Wave 16 UBT-01:
Complete Disproof of Kirov-Naimi (2010) Question 1 for all k >= 2 (in particular all k >= 3).

Conjecture / Question (Kirov-Naimi 2010, arXiv:1004.5183, Sec. 6 Q1; Ars Combin. 124 (2016);
West REGS Open Problems):
  "When k > 2, is the cartesian product of two k-monophilic graphs always k-monophilic?"

Counterexample family for every k >= 2:
  G_k = K_k \square K_{1, k!}
  - K_k is k-monophilic (chordal, greedy ordering gives col(K_k, L) >= k! = col(K_k, k)).
  - K_{1, k!} is k-monophilic (chordal, root + leaves gives col(K_{1,k!}, L) >= k*(k-1)^{k!} = col(K_{1,k!}, k)).
  - col(G_k, k) = k! * (!k)^{k!} > 0 (where !k is the k-th derangement number, !k >= 1 for k >= 2).
  - Explicit k-uniform list assignment L gives col(G_k, L) = 0, so G_k is not even k-choosable,
    hence NOT k-monophilic.
"""

import itertools
import math


def derangement(k: int) -> int:
    return sum(1 for p in itertools.permutations(range(k)) if all(p[i] != i for i in range(k)))


def count_list_colorings_exact(n_verts, edges, lists):
    """Exact backtracking counter of proper L-colorings."""
    adj = [set() for _ in range(n_verts)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)

    # Order vertices by MRV (smallest list size, then highest degree)
    order = sorted(range(n_verts), key=lambda v: (len(lists[v]), -len(adj[v])))
    color = {}
    count = 0

    def backtrack(idx):
        nonlocal count
        if idx == n_verts:
            count += 1
            return
        v = order[idx]
        used = {color[u] for u in adj[v] if u in color}
        for c in lists[v]:
            if c not in used:
                color[v] = c
                backtrack(idx + 1)
                del color[v]

    backtrack(0)
    return count


def build_Gk(k: int):
    """Build G_k = K_k \square K_{1, k!}."""
    perms = list(itertools.permutations(range(1, k + 1)))
    m = len(perms)  # k!
    # Vertex indexing: (i, t) -> t * k + i, where i in 0..k-1, t=0 is star center, t=1..m are leaves
    n_verts = k * (m + 1)
    edges = []
    # Cliques K_k x {t}
    for t in range(m + 1):
        for i in range(k):
            for j in range(i + 1, k):
                edges.append((t * k + i, t * k + j))
    # Star edges {i} x (0, t)
    for t in range(1, m + 1):
        for i in range(k):
            edges.append((i, t * k + i))
    return n_verts, edges, perms


def verify_ubt01():
    print("=== Wave 16 UBT-01 Independent Verification (Kirov-Naimi 2010 Q1) ===")
    for k in (2, 3, 4):
        n_verts, edges, perms = build_Gk(k)
        dk = derangement(k)
        formula_col_k = math.factorial(k) * (dk ** math.factorial(k))
        print(f"\n[k={k}] G_{k} = K_{k} [] K_{{1,{math.factorial(k)}}}: "
              f"|V|={n_verts}, |E|={len(edges)}, !k={dk}, formula col(G_{k}, {k})={formula_col_k}")

        # Construct adversarial k-uniform list assignment L
        fresh = [100 + j for j in range(k - 1)]
        lists_adv = {}
        for i in range(k):
            lists_adv[i] = list(range(1, k + 1))
        for idx_p, pi in enumerate(perms, start=1):
            for i in range(k):
                lists_adv[idx_p * k + i] = [pi[i]] + fresh
                assert len(set(lists_adv[idx_p * k + i])) == k, "List must have size k"

        # Verify col(G_k, L) == 0 via exact backtracking for k=2, 3
        if k <= 3:
            lists_const = {v: list(range(1, k + 1)) for v in range(n_verts)}
            col_const = count_list_colorings_exact(n_verts, edges, lists_const)
            col_adv = count_list_colorings_exact(n_verts, edges, lists_adv)
            print(f"  Exact backtracking col(G_{k}, {k}) = {col_const} (matches formula: {col_const == formula_col_k})")
            print(f"  Exact backtracking col(G_{k}, L)  = {col_adv}")
            assert col_const == formula_col_k and col_const > 0
            assert col_adv == 0
        else:
            # For k=4 (|V|=100), verify structurally that EVERY proper coloring of the center K_4
            # forces a leaf K_4 to have only k-1=3 available colors, hence 0 extensions.
            center_colorings = list(itertools.permutations(range(1, k + 1)))
            for pi in center_colorings:
                # Find the leaf indexed by pi
                idx_p = perms.index(pi) + 1
                avail = [set(lists_adv[idx_p * k + i]) - {pi[i]} for i in range(k)]
                union_avail = set().union(*avail)
                assert len(union_avail) == k - 1, f"Expected k-1 available colors, got {union_avail}"
            print(f"  Exhaustive check over all {len(center_colorings)} center colorings of K_{k}: "
                  f"every coloring leaves only {k-1} colors on its matching leaf K_{k} => col(G_{k}, L) = 0.")

    # Also verify K_3 and K_{1,6} monophilicity on random & adversarial k-list assignments
    print("\n[Sanity check] Verifying k-monophilicity of K_3 and K_{1,6} on 200 random 3-list assignments...")
    import random
    rng = random.Random(20261231)
    # K_3: col(K_3, 3) = 6
    k3_edges = [(0, 1), (0, 2), (1, 2)]
    for _ in range(200):
        L = {v: rng.sample(range(1, 8), 3) for v in range(3)}
        c = count_list_colorings_exact(3, k3_edges, L)
        assert c >= 6, f"K_3 failed monophilicity: {c}"
    # K_{1,6}: col(K_{1,6}, 3) = 3 * 2^6 = 192
    star_edges = [(0, i) for i in range(1, 7)]
    for _ in range(200):
        L = {v: rng.sample(range(1, 8), 3) for v in range(7)}
        c = count_list_colorings_exact(7, star_edges, L)
        assert c >= 192, f"K_{{1,6}} failed monophilicity: {c}"
    print("  All 200 random 3-list tests for K_3 (>=6) and K_{1,6} (>=192) PASSED.")
    print("\nOVERALL STATUS: PASS (UBT-01 independently verified)")


if __name__ == "__main__":
    verify_ubt01()
