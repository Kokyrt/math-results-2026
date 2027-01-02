# Improved Polychromatic Coloring Bounds for Octants and Barriers to Static Reductions

Prototype technical note (January 2027), K. Itsuwa.

- `octant.pdf` / `octant.tex` — 18-page note. Main result: two-stage
  antichain peeling improves the polychromatic octant exponent from
  $O(k^{\log_2 34})\approx O(k^{5.0875})$ to
  $O(k^{\log_2 33})\approx O(k^{5.0444})$, with dual bottomless
  rectangle bounds $m^*_{\mathrm{BR}}(3)\le59$, $m^*_{\mathrm{BR}}(4)\le75$.
  Also: asymmetric-profile conditional reductions ((9,48,48),
  (45,45,45), (34,34,54) via a finite-scale (1,9) 2-coloring),
  an $\Omega(\log^* N)$ impossibility theorem for constant-degree
  outer-covering families, and complete failure of global
  side-length-order centerpoint greedy.
- `exp4_exact_replication.py` — exact MILP replication showing the
  shallow optimum on random antichains stays at 2 (the growth seen in
  an earlier experiment was the minimum hitting-set cardinality, a
  trivial quantity).

Status: prototype. The exponent 5.0444 is proved; breaking it via the
(1,9) 2-coloring remains open.
