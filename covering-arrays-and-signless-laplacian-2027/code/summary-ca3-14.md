# Wave CA-3 — Covering Array World Records Summary

- **Author**: K. Itsuwa
- **Date**: 2027-01-02
- **Reference Baseline**: `coveringarraytools.org` / `chrispbsmolen/ca-tools` (`main` HEAD `10d08b57a7`, 2027-01-01T23:18:29Z; open PR #546 checked with zero overlap)
- **New Strict World Records**: **14** (all mutually strictly Pareto non-dominated; zero overlap or dominance conflict with all 22 published K. Itsuwa records and all 15 Wave CA-2 records)
- **Total Row Reduction**: **47 rows** across 14 records and 6 alphabets ($v \in \{8, 9, 10, 11, 12, 14\}$), up to **-12 rows** on `CA(387; 2, 69, 14)`
- **Verification**: 14/14 double-verified (`exit 0` via official C AVX2 `ca_verify.c` and `14 checked, ALL PASSED` via independent `ca_verify.py`)

## Summary Table of New World Records

| # | New Record | File | Previous Best `N` | Improvement | Method Summary |
|---:|---|---|---:|---:|---|
| 1 | `CA(163; 2, 315, 8)` | `CA_163_2_315_8.txt` | 166 | **-3** | Step-up column extension from `CA_162_2_314_8.txt` + full-matrix CDTS cascade (`165 → 164 → 163`) |
| 2 | `CA(167; 2, 322, 8)` | `CA_167_2_322_8.txt` | 169 | **-2** | Step-up column extension from `CA_166_2_321_8.txt` + full-matrix CDTS cascade (`168 → 167`) |
| 3 | `CA(172; 2, 331, 8)` | `CA_172_2_331_8.txt` | 174 | **-2** | Step-up column extension from `CA_169_2_330_8.txt` + full-matrix CDTS cascade (`173 → 172`) |
| 4 | `CA(133; 2, 31, 9)` | `CA_133_2_31_9.txt` | 134 | **-1** | Step-up column extension from `CA_126_2_30_9.txt` + full-matrix CDTS repair |
| 5 | `CA(198; 2, 298, 9)` | `CA_198_2_298_9.txt` | 204 | **-6** | Step-up column extension from `CA_198_2_297_9.txt` + CDTS row-deletion cascade (`204 → 198`, zero extra rows) |
| 6 | `CA(221; 2, 172, 10)` | `CA_221_2_172_10.txt` | 225 | **-4** | Step-up column extension from `CA_222_2_171_10.txt` + DLS/CDTS cascade (`224 → 221`, strictly non-conflicting with `CA(220; 2, 171, 10)`) |
| 7 | `CA(235; 2, 177, 10)` | `CA_235_2_177_10.txt` | 237 | **-2** | Step-up column extension from `CA_232_2_176_10.txt` + DLS/CDTS cascade (`236 → 235`) |
| 8 | `CA(252; 2, 208, 10)` | `CA_252_2_208_10.txt` | 253 | **-1** | Step-up column extension from `CA_250_2_207_10.txt` + DLS/CDTS repair |
| 9 | `CA(251; 2, 147, 11)` | `CA_251_2_147_11.txt` | 252 | **-1** | Step-up column extension from `CA_246_2_146_11.txt` + DLS/CDTS repair |
| 10 | `CA(318; 2, 227, 12)` | `CA_318_2_227_12.txt` | 319 | **-1** | Step-up column extension from `CA_312_2_226_12.txt` + incremental SA/CDTS repair |
| 11 | `CA(323; 2, 228, 12)` | `CA_323_2_228_12.txt` | 326 | **-3** | Chained column extension from `CA_318_2_227_12.txt` + SA/CDTS cascade (`324 → 323`) |
| 12 | `CA(382; 2, 67, 14)` | `CA_382_2_67_14.txt` | 384 | **-2** | Step-up column extension from `CA_381_2_66_14.txt` + CDTS repair |
| 13 | `CA(384; 2, 68, 14)` | `CA_384_2_68_14.txt` | 391 | **-7** | Chained column extension from `CA_382_2_67_14.txt` + CDTS repair |
| 14 | `CA(387; 2, 69, 14)` | `CA_387_2_69_14.txt` | 399 | **-12** | Chained column extension from `CA_384_2_68_14.txt` + CDTS repair |

## Methodology Highlights

1. **Step-Up Cliff Column Extension & Full-Matrix Unfreezing (`t=2`, `v ∈ {8, 9, 10, 11, 12, 14}`)**:
   - Large row jumps in `ca_table.csv` were targeted by appending one new column and $d < \Delta N$ rows to the preceding record `CA(N_prev; 2, k-1, v)`, initializing greedily, and solving with full-matrix Conflict-Directed Tabu Search (CDTS), Dynamic Local Search (DLS), or Simulated Annealing (SA) followed by greedy row-deletion cascades.
   - Chaining new records across consecutive columns produced compounding improvements: `(2, 227→228, 12)` yielded `-1` and `-3` rows, and `(2, 67→68→69, 14)` yielded `-2`, `-7`, and `-12` rows from a single root seed `CA_381_2_66_14.txt`.
2. **Strength `t=3` and `t=4` Campaigns**:
   - Long-plateau CDTS (`plat=400k–800k`) with PAWS-style dynamic tuple weighting and 2-cell escape was applied to `t=3` (`v ∈ {3, 4, 5, 6}`), reaching near-misses `u=2` on `(3, 11, 4)` at `N=107`, `u=11` on `(3, 32, 5)` at `N=289`, and `u=20` on `(3, 20, 6)` at `N=565`.
   - Non-group-orbit column-extension SA/CDTS on `t=4` (`v ∈ {3, 4}`) reached `u=18` (99.9976% tuple coverage) on `CA(378; 4, 40, 3)`. Only verified `u=0` strict improvements are included in this release.

## Reproducibility

Run the standalone Python verifier on all 14 array files:

```bash
python3 ca_verify.py CA_*.txt
```

Or compile and run the official C verifier (`ca_verify.c`):

```bash
gcc -O3 -march=native -pthread ca_verify.c -o ca_verify
./ca_verify CA_387_2_69_14.txt 2 14
```
