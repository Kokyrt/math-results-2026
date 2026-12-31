#!/usr/bin/env python3
"""
Independent Verification for Wave 16 UBT-03:
Complete Proof of You-Ren-Yu (2016) Conjecture 4.5 (arXiv:1607.00473v1, July 2, 2016;
Discrete Applied Mathematics 223 (2017), 140-147).

Conjecture 4.5:
  Let G be a simple, connected bipartite graph with n >= 2 vertices.
  Then S_Q(G) >= S_Q(K_{floor(n/2), ceil(n/2)}) with equality iff G = K_{floor(n/2), ceil(n/2)}.
"""

import itertools
import math
import networkx as nx
import numpy as np
import sympy as sp


def distance_signless_laplacian_spread(G: nx.Graph) -> float:
    n = G.number_of_nodes()
    nodes = list(G.nodes())
    idx = {v: i for i, v in enumerate(nodes)}
    D = np.zeros((n, n), dtype=float)
    for u, lengths in nx.all_pairs_shortest_path_length(G):
        i = idx[u]
        for v, dist in lengths.items():
            D[i, idx[v]] = dist
    Q = np.diag(D.sum(axis=1)) + D
    evals = np.linalg.eigvalsh(Q)
    return float(evals[-1] - evals[0])


def closed_form_target(n: int) -> float:
    if n == 2:
        return 2.0
    if n == 3:
        return (5.0 + math.sqrt(17.0)) / 2.0
    if n % 2 == 0:
        return 1.5 * n
    k = n // 2
    return 2 * k + (3.0 + math.sqrt(4 * k * k + 4 * k + 9)) / 2.0


def verify_symbolic():
    print("=== 1. Symbolic Verification of All Proof Identities ===")
    a, b, k, n = sp.symbols("a b k n", positive=True, integer=True)
    d11, d22, d12 = sp.symbols("d11 d22 d12", real=True)
    D11, D22, D12 = sp.symbols("D11 D22 D12", nonnegative=True)

    # Symmetrized quotient matrix B_tilde and ub1
    B_tilde = sp.Matrix([
        [(4 * d11 + d12) / a, d12 / sp.sqrt(a * b)],
        [d12 / sp.sqrt(a * b), (4 * d22 + d12) / b],
    ])
    ub1 = d12 / a + 2 * (a - 2) * d11 / (a * (a - 1))
    C_tilde = sp.simplify(B_tilde - ub1 * sp.eye(2))

    # Substitute d11 = a(a-1) + D11, d22 = b(b-1) + D22, d12 = ab + D12
    subs_kab = {d11: a * (a - 1) + D11, d22: b * (b - 1) + D22, d12: a * b + D12}
    C_sub = sp.simplify(C_tilde.subs(subs_kab))
    C_kab = sp.simplify(C_sub.subs({D11: 0, D22: 0, D12: 0}))
    assert C_kab == sp.Matrix([[2 * a, sp.sqrt(a * b)], [sp.sqrt(a * b), 3 * b - a]])
    print("  PASS: C_tilde(K_{a,b}) = [[2a, sqrt(ab)], [sqrt(ab), 3b - a]]")

    # Case 2: n = 2k, a = b = k, u = (1/sqrt(2), 1/sqrt(2))
    u2 = sp.Matrix([1 / sp.sqrt(2), 1 / sp.sqrt(2)])
    val2 = sp.simplify((u2.T * C_sub.subs({a: k, b: k}) * u2)[0])
    expected2 = 3 * k + 2 * D11 / (k * (k - 1)) + 2 * D22 / k + D12 / k
    assert sp.simplify(val2 - expected2) == 0
    print(f"  PASS: Case 2 (a=b=k >= 2): u^T C u = {expected2}")

    # Case 3: n = 2k+1, a = k, b = k+1, u = (sqrt(k-2), sqrt(k)) / sqrt(2k-2) (for k >= 3)
    # Use direct dot product without expanding under sqrt
    C3 = C_sub.subs({a: k, b: k + 1})
    u1_sq = (k - 2) / (2 * k - 2)
    u2_sq = k / (2 * k - 2)
    u1_u2 = sp.sqrt(k * (k - 2)) / (2 * k - 2)
    val3 = sp.expand(C3[0, 0] * u1_sq + 2 * C3[0, 1] * u1_u2 + C3[1, 1] * u2_sq)
    c_D11 = sp.simplify(sp.diff(val3, D11))
    c_D22 = sp.simplify(sp.diff(val3, D22))
    c_D12 = sp.simplify(sp.expand_power_base(sp.diff(val3, D12), force=True))
    q0_3 = sp.simplify(sp.expand_power_base(val3.subs({D11: 0, D22: 0, D12: 0}), force=True))
    assert c_D11 == 0
    assert sp.simplify(c_D22 - 2 * k / (k**2 - 1)) == 0
    m = sp.Symbol("m", positive=True)
    assert sp.simplify(sp.expand_power_base((c_D12 - (2 * sp.sqrt((k - 2) * (k + 1)) - 1) / (2 * (k**2 - 1))).subs(k, m + 2), force=True)) == 0
    assert sp.simplify(sp.expand_power_base((q0_3 - k * (4 * k - 1 + 2 * sp.sqrt((k - 2) * (k + 1))) / (2 * (k - 1))).subs(k, m + 2), force=True)) == 0

    # Check Case 3 lower bound polynomial for k >= 4
    sk = k - sp.Rational(1, 2) - sp.Rational(3, 2) / (k - 1)
    assert sp.simplify((k**2 - k - 2) - sk**2 - 3 * (k - 2) * (k + 2) / (4 * (k - 1)**2)) == 0
    lb3 = k * (4 * k - 1 + 2 * sk) / (2 * (k - 1)) + (2 * sk - 1) / (k**2 - 1) - (3 * k + 2 + 1 / k)
    lb3_s = sp.factor(sp.together(lb3))
    expected_lb3 = (3 * k**3 - 9 * k**2 - 4 * k - 2) / (2 * k * (k - 1)**2 * (k + 1))
    assert sp.simplify(lb3_s - expected_lb3) == 0
    # k = 3 exact check
    m3 = sp.simplify(q0_3.subs(k, 3) + 2 * c_D12.subs(k, 3) - (6 + (3 + sp.sqrt(57)) / 2))
    assert sp.simplify(m3 - (sp.Rational(33, 8) - sp.sqrt(57) / 2)) == 0
    assert float(m3.evalf()) > 0.35
    print(f"  PASS: Case 3 (k >= 4) lower bound = {expected_lb3}; k=3 margin = {float(m3.evalf()):.6f} > 0")

    # Case 4: a >= 3, b = n - a, u = (sqrt(a-2), sqrt(a)) / sqrt(2a-2) (for a >= 3, n > a)
    C4 = C_sub.subs(b, n - a)
    v1_sq = (a - 2) / (2 * a - 2)
    v2_sq = a / (2 * a - 2)
    v1_v2 = sp.sqrt(a * (a - 2)) / (2 * a - 2)
    val4 = sp.expand(C4[0, 0] * v1_sq + 2 * C4[0, 1] * v1_v2 + C4[1, 1] * v2_sq)
    assert sp.simplify(sp.diff(val4, D11)) == 0
    q0_4 = sp.simplify(sp.expand_power_base(val4.subs({D11: 0, D22: 0, D12: 0}), force=True))
    exp4 = a * (3 * n - 2 * a - 4 + 2 * sp.sqrt((n - a) * (a - 2))) / (2 * (a - 1))
    ma, mb = sp.symbols("ma mb", positive=True)
    assert sp.simplify(sp.expand_power_base((q0_4 - exp4).subs({n: ma + mb + 2, a: ma + 2}), force=True)) == 0
    print("  PASS: Case 4 algebraic formula verified identically")

    # Verify closed-form S_Q(K_{floor(n/2), ceil(n/2)}) numerically against eigvalsh for n=2..25
    for nv in range(2, 26):
        G = nx.complete_bipartite_graph(nv // 2, nv - nv // 2)
        s_num = distance_signless_laplacian_spread(G)
        s_cf = closed_form_target(nv)
        assert abs(s_num - s_cf) < 1e-10, f"Mismatch at n={nv}: {s_num} vs {s_cf}"
    print("  PASS: Closed-form S_Q(K_{floor(n/2), ceil(n/2)}) verified for n=2..25")


def verify_small_orders():
    print("\n=== 2. Exhaustive Verification of All Small Orders (n <= 7) ===")
    # Check ALL connected bipartite graphs for n = 2..7 with a <= 2, plus stars S_n
    for n in range(2, 8):
        target = closed_form_target(n)
        # a = 1: unique connected bipartite graph is the star K_{1, n-1}
        S = nx.star_graph(n - 1)
        s_star = distance_signless_laplacian_spread(S)
        if n <= 3:
            assert abs(s_star - target) < 1e-10
            print(f"  n={n}, (1,{n-1}): unique graph, S_Q={s_star:.6f} == target={target:.6f}")
        else:
            assert s_star > target + 1e-9
            print(f"  n={n}, (1,{n-1}): star S_{n}, S_Q={s_star:.6f} > target={target:.6f}")

        # a = 2 (for n >= 4): enumerate ALL connected subgraphs of K_{2, n-2}
        if n >= 4:
            a, b = 2, n - 2
            all_edges = [(i, a + j) for i in range(a) for j in range(b)]
            conn_count = 0
            min_non = float("inf")
            for mask in range(1, 1 << len(all_edges)):
                if mask.bit_count() < n - 1:
                    continue
                G = nx.Graph()
                G.add_nodes_from(range(n))
                for bit, e in enumerate(all_edges):
                    if (mask >> bit) & 1:
                        G.add_edge(*e)
                if not nx.is_connected(G):
                    continue
                conn_count += 1
                sq = distance_signless_laplacian_spread(G)
                is_extremal = (a == n // 2 and mask == (1 << len(all_edges)) - 1)
                if is_extremal:
                    assert abs(sq - target) < 1e-10
                else:
                    assert sq > target + 1e-9, f"Counterexample at n={n}, mask={mask}: {sq} <= {target}"
                    min_non = min(min_non, sq)
            print(f"  n={n}, (2,{b}): all {conn_count} connected subgraphs checked; min_non={min_non:.6f} > target={target:.6f}")

    # Note: remaining n <= 7 pairs are:
    # (2,2) handled above (and Case 2), (3,3) handled by Case 2 (k=3 >= 2), (3,4) handled by Case 3 (k=3).
    print("  (Note: (3,3) covered by Case 2 k=3; (3,4) covered by Case 3 k=3.)")


def verify_finite_cases_and_range():
    print("\n=== 3. Finite-Case Margins (n=8..13) & Coverage Sweep (n=8..200) ===")
    min_c1 = (float("inf"), None)
    min_c4 = (float("inf"), None)
    for n in range(8, 201):
        target = closed_form_target(n)
        for a in range(1, n // 2 + 1):
            b = n - a
            if a == n // 2:
                continue  # Case 2 (even) or Case 3 (odd)
            if a <= 2 or 4 * b * (a - 2) < (b - a) ** 2:
                lb = 2 * n - 2 * a * b / (n - 1)
                margin = lb - target
                assert margin > 0, f"Case 1 failed at {(n, a, b)}: margin={margin}"
                if margin < min_c1[0]:
                    min_c1 = (margin, (n, a, b))
            else:
                lb = a * (3 * n - 2 * a - 4 + 2 * math.sqrt(b * (a - 2))) / (2 * (a - 1))
                margin = lb - target
                assert margin > 0, f"Case 4 failed at {(n, a, b)}: margin={margin}"
                if margin < min_c4[0]:
                    min_c4 = (margin, (n, a, b))
    print(f"  PASS: Case 1 (n=8..200) min margin = +{min_c1[0]:.6f} at {min_c1[1]}")
    print(f"  PASS: Case 4 (n=8..200) min margin = +{min_c4[0]:.6f} at {min_c4[1]}")
    print("\nOVERALL STATUS: PASS (UBT-03 independently verified)")


if __name__ == "__main__":
    verify_symbolic()
    verify_small_orders()
    verify_finite_cases_and_range()
