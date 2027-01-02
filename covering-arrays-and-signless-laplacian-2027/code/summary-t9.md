# Summary — Wave CA-t10 (High-Strength Binary Covering Arrays, t=7..10, v=2)

- **Author**: K. Itsuwa
- **Date**: 2027-01-02 (JST)
- **Baseline**: `coveringarraytools.org` / `chrispbsmolen/ca-tools` (`main` HEAD `dbba48bd6d`, 2027-01-02T05:02:33Z; open PR #546 has zero overlap with `t = 7..10, v = 2`).
- **Compute**: Local CPU only (no GPU/Colab).

## Outcome

- **Primary Goal (`t = 10, v = 2`)**: **Unachieved** within the local 2-core/worker CPU budget. Zero ties or partial progress are counted. Full quantitative barriers (positive single-bit flip wall `have_break <= 2 = 0` across `k = 16..24`, first-order melting transition at `T ≈ 55` on `k = 16`, and algebraic coset snap-back at `missing = 960` on `k = 16 -> 17`) are documented in `search_log.md`.
- **High-Strength Accepted Goal (`t = 9, v = 2`)**: **1 strict world record achieved and double-verified**:
  - **`CA(2992; 9, 21, 2)`** — strictly improves the published world record `N = 2995` by **-3 rows** (`2995 -> 2994 -> 2993 -> 2992`).
  - Strictly Pareto non-dominated against adjacent official records (`N(9, 20, 2) = 2670 < 2992 < 3256 = N(9, 22, 2)`).

## Verified World Record Table

| File | `(t, k, v)` | Old `N` | New `N` | Delta | Seed | Output SHA256 | Official `ca_verify.c` | Independent `ca_verify.py` |
|---|---|---:|---:|---:|---|---|---|---|
| `CA_2992_9_21_2.txt` | `(9, 21, 2)` | 2995 | **2992** | **-3** | `CA_2995_9_21_2.txt` | `9c4735ac73e352172f962902ecc9bb38021b835b2c75ba51b03911fb6152f9a4` | PASS (3.97 s, exit 0) | PASS (13.75 s, exit 0) |

## Re-Executable Verification Commands

```bash
# Official C AVX2 verifier (chrispbsmolen/ca-tools ca_verify.c)
./ca_verify CA_2992_9_21_2.txt 9 2

# Independent pure-Python exact bitset-DFS verifier
python3 ca_verify.py CA_2992_9_21_2.txt 9 2
```

## Package Contents

- `CA_2992_9_21_2.txt`: Canonical 0-indexed space-separated covering array (2992 rows x 21 columns, no header).
- `ca_verify.py`: Independent exact full-enumeration verifier (big-int bitset DFS for `v = 2`, general enumeration for `v >= 2`).
- `search_log.md`: Complete 10-track search log, lone-tuple diagnostics across 19 seeds, quantitative `t = 10` barrier analysis, and next steps.
- `provenance.md`: Upstream commit, seed URLs, SHA256 hashes, derivation chain, and verification logs.
- `summary.md`: This summary.
