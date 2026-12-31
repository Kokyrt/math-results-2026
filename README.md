# Math Results 2026 — K. Itsuwa

Papers, records and verification code. Each result links to its paper (PDF/TeX) and a runnable verification script.

## Highlights

- **Covering systems**: counterexample to Klein Conjecture 1, M(6) <= 150 — `covering-systems-and-errata/papers/covering_m6_max150.pdf`, verify with `covering-systems-and-errata/code/verify_m6_max150.py`
- **Sun conjectures**: Franel supercongruences proof (`papers/`), errata for arXiv:2603.29973 (`covering-systems-and-errata/papers/sun_2603_29973_errata.pdf`), q-log-convexity of Franel polynomials (`conjecture-resolutions-2026/papers/sun_franel_qlogconvex.pdf`)
- **Amalgamation Nim**: counterexamples to Locke-Handley Conjecture 10 (`papers/`, Lean in `lean/locke/`)
- **Records**: Erdős #86 ex(Q10,C4)>=3318, ex(Q11,C4)>=7230 (`report-erdos86.md`); B4 sets R4^{-1}(k) k=7..10 (`report-b4.md`)
- **Ordered Ramsey**: forest decomposition bound (`papers/`, Lean in `lean/ramsey/`)
- **Conjecture resolutions #2-#10**: Garg misère quotient, Kempton Cheeger disproof, Sun q-log-convexity, D'León-Wachs disproof, Szykuła Conj. 8 proof, Maity overpartition Conj. 3.4.3, Sahoo tournament spectral, Cohen-Rider-Dow pi^2, Shah-Kiselev A392714 valuation (`conjecture-resolutions-2026/`)

## Layout

- `papers/` — main papers and notes
- `conjecture-resolutions-2026/` — nine conjecture resolutions (Garg, Kempton, Sun, D'León-Wachs, Szykuła, Maity, Sahoo, Cohen-Rider-Dow, Shah-Kiselev)
- `long-standing-conjectures-2026/` — long-standing conjectures collection
- `covering-systems-and-errata/` — covering systems, Sun errata, Conway involution
- `lean/` — Lean 4 formalizations (sun, locke, ramsey) with verification matrix
- `data/`, `code/` — record data and verification/search code

Keywords: supercongruence, Franel numbers, Amalgamation Nim, Erdős problem 86, B4 sets, covering systems, Cheeger constant, misère quotient, q-log-convexity, tournament spectral gap.
