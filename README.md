# Math Results 2026 — K. Itsuwa

Papers, records and verification code. Each result links to its paper (PDF/TeX) and a runnable verification script.

## Highlights

- **Covering systems**: counterexample to Klein Conjecture 1, M(6) <= 150 — `covering-systems-and-errata/papers/covering_m6_max150.pdf`, verify with `wave13/code/verify_m6_max150.py`
- **Sun conjectures**: Franel supercongruences proof (`papers/`), errata for arXiv:2603.29973 (`covering-systems-and-errata/papers/sun_2603_29973_errata.pdf`), q-log-convexity of Franel polynomials (`breakthroughs-2026/papers/sun_franel_qlogconvex.pdf`)
- **Amalgamation Nim**: counterexamples to Locke-Handley Conjecture 10 (`papers/`, Lean in `lean/locke/`)
- **Records**: Erdős #86 ex(Q10,C4)>=3318, ex(Q11,C4)>=7230 (`report-erdos86.md`); B4 sets R4^{-1}(k) k=7..10 (`report-b4.md`)
- **Ordered Ramsey**: forest decomposition bound (`papers/`, Lean in `lean/ramsey/`)
- **Breakthroughs #2-#6**: Garg misère quotient, Kempton Cheeger disproof, Sun q-log-convexity, D'León-Wachs disproof, Szykuła Conjecture 8 (`breakthroughs-2026/`)

## Layout

- `papers/` — main papers and notes
- `breakthroughs-2026/` — five breakthroughs (Garg, Kempton, Sun, D'León-Wachs, Szykuła)
- `covering-systems-and-errata/` — covering systems, Sun errata, Conway involution
- `lean/` — Lean 4 formalizations (sun, locke, ramsey) with verification matrix
- `data/`, `code/` — record data and verification/search code

Keywords: supercongruence, Franel numbers, Amalgamation Nim, Erdős problem 86, B4 sets, covering systems, Cheeger constant, q-log-convexity, synchronizing automaton, ordered Ramsey numbers.
