# Lean verification status (2026-12-31)

Environment: Lean 4.37.1 / Mathlib v4.37.1 (the sources originally targeted
v4.14.0; they were ported and fixed until they compile cleanly).

## locke/ (Amalgamation Nim)
- All modules compile: Basic, Mirror, InfiniteFamily, Decision, Counterexamples.
- `sorry`/`admit`: none. `native_decide`: only the three counterexamples.
- Axiom audit (`Audit.lean`):
  - `theorem_1_6`, `isP_double`: propext, Classical.choice, Quot.sound only.
  - `counterexample_3351`, `counterexample_1159`, `not_conjecture10`:
    the above plus the respective `native_decide` axiom.
- Notable fix: `IsP` was originally an inductive definition that is not
  strictly positive (kernel rejects it in any version); it is now defined by
  well-founded recursion on the potential, with the same characterization
  lemma `isP_iff_forall_move_isN`.
- Counterexamples.lean takes ~4 minutes to build (native_decide).

## ramsey/ (forest decomposition)
- All modules compile: Basic, ForestDecomp, RamseyBound.
- `sorry`/`admit`/`native_decide`: none.
- Axiom audit: `lemma_2_1_forest_decomposition`,
  `theorem_3_1_ramsey_upper`, `corollary_3_2_exact` depend only on
  propext, Classical.choice, Quot.sound.
