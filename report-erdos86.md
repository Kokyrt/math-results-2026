# Erdős Problem #86 — improved lower bounds ex(Q_10, C_4) ≥ 3,318 and ex(Q_11, C_4) ≥ 7,230

<!-- Draft post for the discussion thread at https://www.erdosproblems.com/forum/discuss/86
     Not yet posted. Attach/link the edge-list files listed at the end before posting. -->

I would like to report explicit $C_4$-free subgraphs of the hypercubes $Q_{10}$ and $Q_{11}$ that improve on the best values I am aware of in this thread.

**Results.**

- $\operatorname{ex}(Q_{10}, C_4) \ge 3{,}318$, improving on the previously reported $3{,}304$ (explicit edge list in [rafalwronapl/erdos86-hypercube-c4](https://github.com/rafalwronapl/erdos86-hypercube-c4)) by 14 edges.
- $\operatorname{ex}(Q_{11}, C_4) \ge 7{,}230$, improving on the previously reported $7{,}164$ (same source; independently verified by Minamoto) by 66 edges.

For completeness I also have an explicit $C_4$-free subgraph of $Q_9$ with $1{,}532$ edges. This matches the known value (Marinari–Parisi–Ritort, 1994; explicit certificate October 2026) and is not claimed as an improvement.

**Method.** The constructions were found by parallel tempering (replica exchange) over edge subsets of $Q_n$, with an energy penalising $C_4$'s. The search code is included with the data (see below); the results themselves are just the explicit edge lists, so no trust in the search procedure is needed.

**Verification.** Each edge list can be checked directly: vertices are integers in $[0, 2^n)$, each line is one edge `u v`, and one verifies (i) every edge joins vertices at Hamming distance 1, (ii) no pair of vertices has two common neighbours (equivalently, the off-diagonal entries of $A^2$ are all $\le 1$), which is exactly $C_4$-freeness. A short independent Python script performing this check (plus a $\operatorname{Tr}(A^4)$ cross-check) is included; it reports:

```
[PASS] q10_edges_3318.txt (Q_10): |E|=3318/5120, max_off_A2=1, Tr(A^4)=80004,
       sha256=e35635267359fe87025074667e848934e49a34f9348fe15991d1680a6144715d
[PASS] q11_edges_7230.txt (Q_11): |E|=7230/11264, max_off_A2=1, Tr(A^4)=191020,
       sha256=5c239bddb03dba9bb20b264fc439db7a51c44358e2c1fffc5b42e0c5f25d7eb6
```

**Caveats.** These are lower bounds only; optimality is not claimed, and the asymptotic question in #86 is untouched. I have not found larger values in the published literature, but I cannot rule out larger values in unpublished tables (e.g. from statistical-physics ground-state computations); if anyone knows of such, I would be glad to hear of it.

**Data.** Edge lists `q10_edges_3318.txt` (3,318 lines) and `q11_edges_7230.txt` (7,230 lines), the $Q_9$ list, the verification script, and the search code are available at https://github.com/Kokyrt/math-results-2026.

— K. Itsuwa, 31 December 2026
