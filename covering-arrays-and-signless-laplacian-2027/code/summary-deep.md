# Covering Array Deepening Results (`t=10, v=2`)

- **Author**: K. Itsuwa
- **Date**: 2027-01-02
- **Scope**: Strict deepening of two strength-10 binary covering array targets (`CA(N; 10, 20, 2)` from `N=4927` and `CA(N; 10, 22, 2)` from `N=6992`) on local CPU only.
- **Verification Policy**: Every accepted array passes independent double verification — official `ca_verify.c` (AVX2 binary planes, exit 0) and independent Python `ca_verify.py` (exact integer bitset verification, exit 0).

## Accepted World Records (2 / 2 Targets Strictly Improved)

| Parameters `(t, k, v)` | Upstream Baseline | Input Seed `N` | New Best `N` | Gain vs. Seed | Gain vs. Upstream | Pareto Window | Canonical File | SHA256 |
|---|---:|---:|---:|---:|---:|---|---|---|
| `(10, 20, 2)` | 4937 | 4927 | **4917** | **-10** | **-20** | `3072 < N < 5986` | `CA_4917_10_20_2.txt` | `c3526fc0b8dbd4af28e53f84343f19bd1747cb8c676681e2fb02e832f6456932` |
| `(10, 22, 2)` | 6992 | 6992 | **6972** | **-20** | **-20** | `5986 < N < 7590` | `CA_6972_10_22_2.txt` | `fa5e6fefb59532b11ab099709579b25bd43eb41e332a29402ac254c38d0ee6f0` |

- **Total Row Reduction**: **-30 rows** relative to input seeds (**-40 rows** relative to upstream `chrispbsmolen/ca-tools` baseline `dbba48bd6d`).

## Double Verification Summary

### 1. `CA_4917_10_20_2.txt` (`4917 x 20`, `v=2`, `t=10`, 196,680 bytes)
- **Official `ca_verify.c` (AVX2, 4 threads)**:
  - `read 4917 rows x 20 columns over v=2 (t=10, 4 threads)`
  - `checked 184756 column sets in 10.91 s (avx2, binary planes)`
  - `VERIFIED: CA(N=4917; t=10, k=20, v=2) - all 184756 column sets fully cover all 1024 tuples` (exit `0`)
- **Independent `ca_verify.py` (exact Python bitsets)**:
  - `PASS: CA(4917; 10, 20, 2) verified (184756 column tuples, 32.26s)` (exit `0`)

### 2. `CA_6972_10_22_2.txt` (`6972 x 22`, `v=2`, `t=10`, 306,768 bytes)
- **Official `ca_verify.c` (AVX2, 4 threads)**:
  - `read 6972 rows x 22 columns over v=2 (t=10, 4 threads)`
  - `checked 646646 column sets in 79.31 s (avx2, binary planes)`
  - `VERIFIED: CA(N=6972; t=10, k=22, v=2) - all 646646 column sets fully cover all 1024 tuples` (exit `0`)
- **Independent `ca_verify.py` (exact Python bitsets)**:
  - `PASS: CA(6972; 10, 22, 2) verified (646646 column tuples, 147.55s)` (exit `0`)

## Methodology Highlights

1. **`CA(4917; 10, 20, 2)` — Endgame Closure Long-Plateau CDTS**:
   - Started from `CA_4927_10_20_2.txt` (`-10` vs. `4937`).
   - Used `_pext_u32` bit-extraction + XOR-owner `lone_col[N][20]` exact-delta tracking (`O(1)` loss lookup) with `d=5` batch row deletion (`4927 -> 4922 -> 4917`).
   - Added an Endgame Closure Mode for $U \le 8$: extended plateau patience, mild PAWS weights on stubborn uncovered tuples, and exact 2-flip closure when $U \le 3$.
   - Converged `4927 -> 4922` in 2,694 steps (65.6 s) and `4922 -> 4917` in 20,939 steps (191.8 s), with exact 2-flip moves closing $U: 3 \to 2$ (step 11,296) and $U: 2 \to 1$ (step 20,934) before reaching $U=0$ at step 20,939.
   - Independently reproduced at `N=4917` via a direct `d=10` jump with endgame checkpointing (`U0=72 -> 2 -> 1 -> 0`).

2. **`CA(6972; 10, 22, 2)` — Soft-Orbit Hamming-Clustered Batch Deletion + Long-Plateau CDTS**:
   - Structural analysis of `CA_6992_10_22_2.txt` (`C(22,10)=646,646` column tuples) revealed **630 zero-loss flips** (`lone_col == 0`) and **1,512 soft-orbit rows** with `lone <= 50` (`wt=7/15`: 252 rows min `lone=45`; `wt=8/14`: 420 rows min `48`; `wt=10/12`: 840 rows min `48`).
   - Compact 2.02 GB RAM layout (`uint8_t cnt[646646*1024]` = 662 MB, `uint16_t xor_owner[646646*1024]` = 1,324 MB, packed `col_list[22][293930]` = 25.9 MB) enabled exact global `delta = gain - loss` evaluation on local CPU.
   - Hamming-clustered `d=20` deletion inside the `wt=10/12` soft orbit (`sum_lone_del=960`, `init_miss=1631`, 331 initial improving moves, `min_delta=-34`), combined with LRU tie-breaking (20% random mix) and a 3-step escape kick after 600 stagnant steps, converged to $U=0$ in **4,746 steps (251.76 s)**.
   - Independent solver variants also verified strict improvements at `N=6982`, `N=6981`, `N=6980`, and `N=6977` before `N=6972` established the best record.

## Package Contents
- `CA_4917_10_20_2.txt` — Verified canonical covering array (`4917 x 20`, 0-indexed space-separated, no header).
- `CA_6972_10_22_2.txt` — Verified canonical covering array (`6972 x 22`, 0-indexed space-separated, no header).
- `ca_verify.py` — Independent Python verifier (`python3 ca_verify.py <array_file> 10 2`).
- `summary.md` — Executive summary and double-verification results.
- `search_log.md` — Complete experimental progression log across all solver runs and near-misses.
- `provenance.md` — Seed provenance, hashes, upstream baseline commit, and reproducibility instructions.
