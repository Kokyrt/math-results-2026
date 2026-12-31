# Math Results 2026

Papers, records and verification code by **K. Itsuwa**.

Keywords: Zhi-Wei Sun conjecture, Franel numbers supercongruence, Amalgamation Nim
counterexample, Locke-Handley conjecture, Conway 99-graph, Frankl star closure,
ordered Ramsey numbers, forest decomposition, Erdős problem 86, C4-free hypercube,
B4 sets, Graham rearrangement, Brualdi-Cao, IDP polytope, Lean 4 formalization.

## Papers (`papers/`)

- **Two supercongruences for Franel numbers: a proof of a conjecture of Zhi-Wei Sun**
  (`sun-franel-supercongruences.pdf`) — proof of Conjecture 3.3 of arXiv:2607.07638v1.
- **Counterexamples and an infinite P-position family in Amalgamation Nim**
  (`locke-handley-counterexample.pdf`) — disproof of Locke–Handley Conjecture 10
  (Integers 21, #G2, 2021), with verification code in `code/locke/`.
- **Uniform edge abundance in star closures of bounded-codegree hypergraphs**
  (`frankl-star-closure.pdf`).
- **Excluding four or more triangles in the two-mask case of Conway's 99-graph problem**
  (`conway99-two-masks.pdf`) — conditional exclusion (T=6, two masks), CP-SAT certificates.
- **Forest decomposition of AP-free ordered graphs** (`ramsey-forest-decomposition.pdf`).
- **Small results** (`notes-small-results.md`) — Graham rearrangement families,
  a Brualdi–Cao upper bound, and a 34-dimensional smooth IDP polytope
  (independent rediscovery; see the note for prior work).

## Records (`data/`, `code/`)

- **Erdős problem 86**: C4-free subgraphs of hypercubes with
  ex(Q10, C4) ≥ 3,318 and ex(Q11, C4) ≥ 7,230 (edge lists in `data/erdos86/`,
  verifier in `code/erdos86/`). See `report-erdos86.md`.
- **B4 sets**: R4^{-1}(k) ≤ 220 / 490 / 1028 / 2066 for k = 7..10
  (witnesses in `data/b4/`, verifiers in `code/b4/`). See `report-b4.md`.

All verification scripts are included so every claim can be checked independently.
