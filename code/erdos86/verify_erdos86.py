#!/usr/bin/env python3
"""Dual independent pure-integer verifier for Q9/Q10/Q11 C4-free hypercube subgraphs."""
from collections import Counter
from fractions import Fraction
import hashlib, os

def verify_graph(path, n):
    N = 1 << n
    edges = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith('#'):
                continue
            u, v = map(int, line.split())
            assert 0 <= u < N and 0 <= v < N and u != v
            diff = u ^ v
            assert (diff & (diff - 1)) == 0, f"Not a Q_{n} edge: {u}, {v}"
            edges.append((min(u, v), max(u, v)))
    edge_set = set(edges)
    assert len(edge_set) == len(edges), "Duplicate edges!"
    sha = hashlib.sha256(open(path, 'rb').read()).hexdigest()

    # Verifier 1: Enumerate all square faces (x, x^ei, x^ei^ej, x^ej)
    face_counts = Counter()
    for x in range(N):
        for i in range(n):
            if (x >> i) & 1:
                continue
            for j in range(i + 1, n):
                if (x >> j) & 1:
                    continue
                a, b, c, d = x, x ^ (1 << i), x ^ (1 << j), x ^ (1 << i) ^ (1 << j)
                cnt = (int((min(a,b), max(a,b)) in edge_set) +
                       int((min(a,c), max(a,c)) in edge_set) +
                       int((min(b,d), max(b,d)) in edge_set) +
                       int((min(c,d), max(c,d)) in edge_set))
                face_counts[cnt] += 1
    assert face_counts[4] == 0, f"C4 FOUND: {face_counts[4]}"

    # Verifier 2: Pure-integer bitmask A^2 and Tr(A^4)
    rows = [0] * N
    deg = [0] * N
    for u, v in edge_set:
        rows[u] |= (1 << v)
        rows[v] |= (1 << u)
        deg[u] += 1
        deg[v] += 1
    max_off = 0
    tr_a4 = sum(d * d for d in deg)
    dist2_pairs = 0
    for u in range(N):
        for v in range(u + 1, N):
            cn = (rows[u] & rows[v]).bit_count()
            if cn > 0:
                if cn > max_off:
                    max_off = cn
                tr_a4 += 2 * cn * cn
                dist2_pairs += 1
    assert max_off == 1, f"C4 found via A^2: max_off={max_off}"
    # Trace check for C4-free graph: Tr(A^4) = sum d_v^2 + sum_{uv in E}(d_u+d_v) - 2|E|
    tr_formula = sum(d * d for d in deg) + sum(deg[u] + deg[v] for u, v in edge_set) - 2 * len(edge_set)
    assert tr_a4 == tr_formula, f"Trace mismatch: {tr_a4} vs {tr_formula}"
    hbar = Fraction(4 * len(edge_set) - n * N, N)
    print(f"[PASS] {os.path.basename(path)} (Q_{n}): |E|={len(edge_set)}/{n*N//2}, "
          f"faces={dict(sorted(face_counts.items()))}, max_off_A2={max_off}, "
          f"dist2_pairs={dist2_pairs}, deg_hist={dict(sorted(Counter(deg).items()))}, "
          f"hbar={hbar} ({float(hbar):.6f}), Tr(A^4)={tr_a4}, sha256={sha}")

if __name__ == "__main__":
    base = os.path.join(os.path.dirname(__file__), "..", "data")
    verify_graph(os.path.join(base, "q9_edges_1532.txt"), 9)
    verify_graph(os.path.join(base, "q10_edges_3318.txt"), 10)
    verify_graph(os.path.join(base, "q11_edges_7230.txt"), 11)
