#!/usr/bin/env python3
"""Independent verification of the simultaneous disproof of:
- Bernshteyn-Lee Open Problem 70 (arXiv:2104.01739, EJC 29(3) #P3.9, 2022)
- Althoetmar-Schurenberg-Schade Conjecture 7 (arXiv:2505.11082, LIPIcs.WG.2026.4)
on the 25-vertex, 27-edge graph G = Star(3; P_1 + C_7).
Verifies:
1. Exhaustive BFS (m=3) on G: NO WIN (in(G) = ffn(G) >= 4).
2. Explicit winning 4-searcher strategy (in(G) = ffn(G) = 4).
3. Exhaustive BFS (m=3) on all 6 edge-automorphism orbits G - e: WIN (edge-critical).
4. Explicit subsets C_s (0<=s<=25) with |partial_G(C_s)| <= 2 (refuting OP70).
5. Explicit subsets W_i (1<=i<=22) with |N_G(W_i)| <= 2 (refuting Conj 7).
"""
import subprocess
import tempfile
import os

CPP_CODE = r"""
#include <iostream>
#include <vector>
#include <queue>
#include <unordered_set>
#include <cstdint>
#include <algorithm>
using namespace std;

struct Graph {
    int n;
    uint32_t adj[32];
};

Graph build_G(int skip_u = -1, int skip_v = -1) {
    Graph g;
    g.n = 25;
    for (int i = 0; i < 32; ++i) g.adj[i] = 0;
    auto add = [&](int u, int v) {
        if ((u == skip_u && v == skip_v) || (u == skip_v && v == skip_u)) return;
        g.adj[u] |= (1u << v);
        g.adj[v] |= (1u << u);
    };
    for (int b = 0; b < 3; ++b) {
        int p = 1 + 8 * b;
        int c0 = 2 + 8 * b;
        add(0, p);
        add(p, c0);
        for (int j = 0; j < 7; ++j) {
            add(c0 + j, c0 + ((j + 1) % 7));
        }
    }
    return g;
}

inline uint32_t spread(const Graph& g, uint32_t B) {
    uint32_t nb = B;
    uint32_t x = B;
    while (x) {
        int v = __builtin_ctz(x);
        nb |= g.adj[v];
        x &= x - 1;
    }
    return nb;
}

// Exhaustive BFS over all burning sets B reachable from full graph with m=3 firefighters
pair<bool, size_t> bfs_m3(const Graph& g) {
    uint32_t start = (1u << g.n) - 1;
    unordered_set<uint32_t> vis;
    vis.reserve(1 << 16);
    queue<uint32_t> q;
    vis.insert(start);
    q.push(start);
    int verts[25];
    while (!q.empty()) {
        uint32_t B = q.front();
        q.pop();
        if (B == 0) return {true, vis.size()};
        int k = 0;
        uint32_t x = B;
        while (x) {
            verts[k++] = __builtin_ctz(x);
            x &= x - 1;
        }
        if (k <= 3) return {true, vis.size()};
        // Choose up to 3 vertices in B to extinguish (clearly choosing 3 from B is optimal)
        for (int i = 0; i < k; ++i) {
            uint32_t b1 = B ^ (1u << verts[i]);
            for (int j = i + 1; j < k; ++j) {
                uint32_t b2 = b1 ^ (1u << verts[j]);
                for (int l = j + 1; l < k; ++l) {
                    uint32_t rem = b2 ^ (1u << verts[l]);
                    uint32_t nxt = spread(g, rem);
                    if (nxt == 0) return {true, vis.size()};
                    if (vis.insert(nxt).second) {
                        q.push(nxt);
                    }
                }
            }
        }
    }
    return {false, vis.size()};
}

int main() {
    Graph G = build_G();
    auto [winG, statesG] = bfs_m3(G);
    cout << "G: win=" << winG << " states=" << statesG << "\n";
    if (winG) return 1;
    int orbits[6][2] = {{0,1},{1,2},{2,3},{3,4},{4,5},{5,6}};
    for (int i = 0; i < 6; ++i) {
        Graph H = build_G(orbits[i][0], orbits[i][1]);
        auto [w, st] = bfs_m3(H);
        cout << "G-(" << orbits[i][0] << "," << orbits[i][1] << "): win=" << w << " states=" << st << "\n";
        if (!w) return 2;
    }
    return 0;
}
"""

def build_adj():
    adj = {i: set() for i in range(25)}
    def add(u, v):
        adj[u].add(v); adj[v].add(u)
    for b in range(3):
        p = 1 + 8*b
        c0 = 2 + 8*b
        add(0, p)
        add(p, c0)
        for j in range(7):
            add(c0 + j, c0 + (j + 1) % 7)
    return adj

def internal_boundary(adj, C):
    return {v for v in C if any(u not in C for u in adj[v])}

def external_neighborhood(adj, W):
    out = set()
    for v in W:
        for u in adj[v]:
            if u not in W:
                out.add(u)
    return out

def main():
    adj = build_adj()
    assert sum(len(v) for v in adj.values()) // 2 == 27

    # 1 & 3: Compile & run exact C++ exhaustive BFS (no symmetry reduction)
    with tempfile.TemporaryDirectory() as td:
        cpp_path = os.path.join(td, "bfs.cpp")
        bin_path = os.path.join(td, "bfs")
        with open(cpp_path, "w") as f:
            f.write(CPP_CODE)
        subprocess.run(["g++", "-O3", "-std=c++17", cpp_path, "-o", bin_path], check=True)
        res = subprocess.run([bin_path], check=True, capture_output=True, text=True)
        print(res.stdout.strip())

    # 2: Verify explicit 4-searcher winning strategy on G
    B = set(range(25))
    moves = []
    for b in range(3):
        p = 1 + 8*b
        c0 = 2 + 8*b
        # Hold 0 and c0; sweep p and path c0+1..c0+6 with 2 searchers
        moves.append({0, c0, p, c0 + 1})
        for j in range(1, 6):
            moves.append({0, c0, c0 + j, c0 + j + 1})
        moves.append({0, c0, c0 + 6})
    moves.append({0})
    for F in moves:
        assert len(F) <= 4
        rem = B - F
        B = set(rem)
        for v in rem:
            B |= adj[v]
    assert len(B) == 0, f"4-searcher strategy did not clear G, left {B}"
    print("CHECK 2 PASS: Explicit 4-searcher strategy clears G completely (ffn(G) = in(G) = 4).")

    # 4: Explicit C_s for all s=0..25 with |partial_G(C_s)| <= 2
    C_sets = {
        0: set(),
        1: {17},
        2: {17, 18},
        3: {18, 19, 20},
        4: {18, 19, 20, 21},
        5: {18, 19, 20, 21, 22},
        6: {18, 19, 20, 21, 22, 23},
        7: set(range(18, 25)),
        8: set(range(17, 25)),
        9: {0} | set(range(17, 25)),
        10: {0, 9} | set(range(17, 25)),
        11: {0, 1, 9} | set(range(17, 25)),
        12: {0, 1, 2, 9} | set(range(17, 25)),
        13: {0, 1, 2, 9, 10} | set(range(17, 25)),
        14: set(range(10, 17)) | set(range(18, 25)),
        15: set(range(10, 17)) | set(range(17, 25)),
        16: set(range(9, 25)),
        17: {0} | set(range(9, 25)),
        18: {0, 1} | set(range(9, 25)),
        19: {0, 1, 2} | set(range(9, 25)),
        20: {0, 1, 2, 3} | set(range(9, 25)),
        21: {0, 1, 2, 3, 4} | set(range(9, 25)),
        22: {0, 1, 2, 3, 4, 5} | set(range(9, 25)),
        23: {0, 1, 2, 3, 4, 5, 6} | set(range(9, 25)),
        24: {0, 1, 2, 3, 4, 5, 6, 7} | set(range(9, 25)),
        25: set(range(25)),
    }
    for s in range(26):
        C = C_sets[s]
        assert len(C) == s, f"Wrong size for C_{s}"
        bdy = internal_boundary(adj, C)
        assert len(bdy) <= 2, f"C_{s} has |partial|={len(bdy)}: {bdy}"
    print("CHECK 4 PASS: All 26 subsets C_0..C_25 satisfy |partial_G(C_s)| <= 2 (OP70 disproved).")

    # 5: Explicit W_i for all i=1..22 with |N_G(W_i)| <= 2
    W_sets = {}
    for i in range(1, 7):
        W_sets[i] = set(range(19, 19 + i))
    W_sets[7] = set(range(18, 25))
    W_sets[8] = set(range(17, 25))
    W_sets[9] = {9} | set(range(17, 25))
    W_sets[10] = {0, 9} | set(range(17, 25))
    W_sets[11] = {0, 1, 9} | set(range(17, 25))
    W_sets[12] = set(range(11, 17)) | set(range(19, 25))
    W_sets[13] = set(range(11, 17)) | set(range(18, 25))
    W_sets[14] = set(range(11, 25))
    W_sets[15] = set(range(10, 25))
    W_sets[16] = set(range(9, 25))
    W_sets[17] = {0} | set(range(9, 25))
    W_sets[18] = {0, 1} | set(range(9, 25))
    for i in range(19, 22):
        W_sets[i] = set(range(0, i - 16)) | set(range(9, 25))
    W_sets[22] = set(range(3, 25))
    for i in range(1, 23):
        W = W_sets[i]
        assert len(W) == i, f"Wrong size for W_{i}"
        nb = external_neighborhood(adj, W)
        assert len(nb) <= 2, f"W_{i} has |N_G|={len(nb)}: {nb}"
    print("CHECK 5 PASS: All 22 subsets W_1..W_22 satisfy |N_G(W_i)| <= 2 (Conj 7 disproved).")
    print("OVERALL BT-05: PASS")

if __name__ == "__main__":
    main()
