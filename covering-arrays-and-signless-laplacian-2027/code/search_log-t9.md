# Search Log — Wave CA-t10 (High-Strength Binary Covering Arrays, t=7..10, v=2)

- **Author**: K. Itsuwa
- **Date**: 2027-01-02 (JST)
- **Compute**: Local CPU only (Intel Xeon Platinum 8481C, BMI2 `_pext_u32` / AVX2, 2 vCPUs per worker, no GPU/Colab).
- **Baseline**: `chrispbsmolen/ca-tools` `main` HEAD `dbba48bd6d` (`2027-01-02T05:02:33Z`).

## 1. Pre-Search Structural Lone-Tuple Diagnostics

Exact lone-tuple counts (`lone[r]` = number of `(t-subset, pattern)` pairs uniquely covered by row `r`) across 16 binary seeds:

| Strength `t` | `k` | Record `N` | `C(k, t)` | `min_lone` | `p05` | `median` | `max_lone` | `lone == 0` | `<= 50` | `<= 100` | Structure |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 10 | 12 | 1365 | 66 | 31 | 31 | 31 | 55 | 0 | 1353 | 1365 | Johnson-Entringer weight-class (optimal/tight) |
| 10 | 16 | 2688 | 8,008 | 420 | 420 | 420 | 768 | 0 | 0 | 0 | 2048 odd (`lone=420`) + 640 even (`lone=768`, GF(2) rank 11) |
| 10 | 17 | 2816 | 19,448 | 960 | 960 | 960 | 1728 | 0 | 0 | 0 | Permutation-group orbits (order 1920) |
| 10 | 18 | 2944 | 43,758 | 2040 | 2040 | 2130 | 3768 | 0 | 0 | 0 | Permutation-group orbits (order 960) |
| 10 | 19 | 3072 | 92,378 | 4210 | 4210 | 4210 | 8008 | 0 | 0 | 0 | 100% odd weight; 3 lone classes (`4210, 4240, 8008`) |
| 10 | 20 | 4937 | 184,756 | **26** | 45 | 998 | 2872 | 0 | 424 | 635 | Asymmetric orbit union (47 distinct lone values) |
| 10 | 21 | 5986 | 352,716 | 128 | 190 | 376 | 1772 | 0 | 0 | 0 | Permutation-group orbits (order 20160) |
| 10 | 22 | 6992 | 646,646 | **45** | 48 | 70 | 252 | 0 | 1512 | 4832 | Self-complementary orbits (order 5040); 630 free `(r,c)` flips |
| 10 | 23 | 7590 | 1,144,066 | **26** | 26 | 66 | 130 | 0 | 3542 | 5566 | Column-0 projection of `CA_7590_10_24_2.txt` (15 classes x 506) |
| 10 | 24 | 7590 | 1,961,256 | **48** | 48 | 108 | 216 | 0 | 1518 | 3036 | 15 orbits x 506 rows, 100% even weight (`8, 12, 16`) |
| 9 | 17 | 1472 | 24,310 | 1080 | 1170 | 1170 | 2040 | 0 | 0 | 0 | Permutation-group orbits |
| 9 | 18 | 1536 | 48,620 | 2080 | 2080 | 2080 | 4240 | 0 | 0 | 0 | Permutation-group orbits |
| 9 | 19 | 2127 | 92,378 | 65 | 276 | 1154 | 2550 | 0 | 0 | 34 | Permutation-group orbits (order 960) |
| **9** | **21** | **2995** | **293,930** | **0** | **35** | **163** | **336** | **16** | **216** | **721** | **Permutation-group orbits (order 1920) — 16 redundant rows** |
| 8 | 18 | 1049 | 43,758 | 56 | 144 | 482 | 1638 | 0 | 0 | 16 | Permutation-group orbits |
| 8 | 22 | 1388 | 319,770 | 54 | 55 | 416 | 1048 | 0 | 0 | 117 | Permutation-group orbits |
| 7 | 17 | 358 | 19,448 | 96 | 168 | 758 | 926 | 0 | 0 | 2 | Complement-symmetric orbits |
| 7 | 19 | 518 | 50,388 | 40 | 40 | 66 | 345 | 0 | 204 | 380 | Complement-symmetric orbits |
| 7 | 21 | 570 | 116,280 | 120 | 360 | 889 | 1800 | 0 | 0 | 0 | Permutation-group orbits |

## 2. Track-by-Track Execution Summary (10 Vertical Tracks)

| Track | Target `(t, k, v)` | Current `N` | Method | Trials / Steps / Wall Time | Best Reached | Status |
|---:|---|---:|---|---|---|---|
| 1 | `(10, 20, 2)` | 4937 | `_pext_u32` Hamming-1 PAWS Weighted Tabu + low-lone filter | 2,022 steps (`solver_v2`, 3 restarts, 480.2 s) + 231 pilot steps | `N=4936, missing=26` (`min_delta=+16` on best sampled H1 flip) | Unachieved |
| 2 | `(10, 20, 2)` | 4937 | Batch Multi-Row Deletion + Long-Plateau CDTS | Blocked in execution | — | Blocked |
| 3 | `(10, 21, 2)` | 5986 | `_pext_u32` PAWS Weighted Tabu + exhaustive 1-flip scan | 6,400 steps (8 restarts, 485.2 s) + exhaustive 125,685-flip scan | `N=5985, missing=128` (exhaustive `min_delta=+32`, 0 flips `<=0`) | Unachieved |
| 4 | `(10, 16, 2)` | 2688 | Cache-resident SA (`T=45..200`), PAWS + kicks, Zero-Missing Lone-Drain | >9.6M SA steps + 64.5k CDTS/PAWS steps (~1,080 s total) + exhaustive 1-flip & 2-flip scans | `N=2687, missing=420` (exhaustive 1-flip `min_delta=+84`, 0 improving 2-flips) | Unachieved |
| 5 | `(10, 17/18, 2)` | 2816 / 2944 | Column Extension (`CA_2688 -> k=17`) + Selective Unfreezing (`s=24, 32`) + Direct SA | Stage 1 converged to `133,120`; Stage 2 (`m=127`) hit `missing=960`; >209k SA iters (600 s) | `N=2815, missing=960` (`min_delta=+524`, 0 flips `<=0`); `k=18` Stage 1 `282,496` | Unachieved |
| 6 | `(10, 16/22/23/24, 2)` | 2688 / 6992 / 7590 | Exact orbit decomposition, `k=23` col-0 projection, 1-flip break-count probe, PAWS | Full scans + 1-flip break probes + PAWS probes (`k=16, 20, 23`) | `k=22`: `min_lone=45`, 630 free flips, `avg_min_break=6.0`; `k=23`: `min_lone=26`, `avg_min_break=7.27` | Unachieved |
| **7** | **`(9, 21, 2)`** | **2995** | **Exact Zero-Lone Pruning + `_pext_u32` Hamming-1 PAWS Cascade** | **Phase 1: 2.81 s (`-1`); Phase 2: 5 steps (`0.62 s`, `-1`) + 1 step (`0.12 s`, `-1`); `target=2991` stalled at `missing=8`** | **`N=2992` (`-3 rows`), double-verified PASS** | **WORLD RECORD** |
| 8 | `(9, 19, 2)` | 2127 | Single-row PAWS (`wA`) + Batch-5 PAWS (`wB`) | `wA`: 4,480 flips (317 s); `wB`: 4,224 flips (362 s) | `N=2126, missing=65`; `N=2122, missing=325` (down from 349) | Unachieved |
| 9 | `(8, 18/22, 2)` | 1049 / 1388 | `_pext_u32` PAWS Weighted Tabu with `heavy_bits` bitmap | `k=18`: 28,224 steps (480.3 s); `k=22`: 160 pilot steps + 10m parallel run | `k=18`: `N=1048, missing=32` (down from 56); `k=22`: `missing=54` | Unachieved |
| 10 | `(7, 17/19/21, 2)` | 358 / 518 / 570 | `_pext_u32` PAWS Cascade + Lone-Drain + Metropolis SA | `k=19`: 63,599 flips (300 s); `k=17`: 164,410 flips (480 s); `k=21`: 6,325 flips (181 s) | `k=19`: `N=517, missing=39` (down from 40); `k=17`: `96`; `k=21`: `120` | Unachieved |

## 3. Quantitative Barrier Analysis for `t = 10, v = 2`

Three structural barriers prevented single-bit local search from breaking `t = 10, v = 2` within the local 2-core CPU budget:

1. **Positive Single-Bit Flip Wall (`have_break <= 2 = 0`)**: At strength `t = 10`, flipping 1 bit alters `C(k-1, 9)` column 10-tuples simultaneously (`5,005` at `k=16`, `92,378` at `k=20`, `167,960` at `k=21`, `352,716` at `k=22`). Even on soft rows (`min_lone = 26` at `k=20` and `k=23`, `45` at `k=22`), every Hamming-1 candidate flip for any uncovered tuple breaks strictly more lone tuples than it covers:
   - `k=16`: exhaustive 1-flip `min_delta = +84` (0 improving 2-flips).
   - `k=17`: random 200-flip `min_delta = +524`.
   - `k=20`: best sampled low-lone H1 flip `cov = 4, brk = 20, delta = +16`; `avg_min_break = 17.69`.
   - `k=21`: exhaustive 125,685-flip scan `min_delta = +32` (`delta <= 0: 0`).
   - `k=22`: `avg_min_break = 6.0`, `have_break <= 2 = 0`.
   - `k=23` (col-0 drop): `avg_min_break = 7.27`, `have_break <= 2 = 0`.
2. **Sharp First-Order Melting Transition (`CA_2688_10_16_2.txt`)**: Simulated annealing on `N = 2687` exhibits a sharp first-order transition at `T ≈ 55`: below `T = 52` the array remains frozen in exact multiples of 84 (`420, 504, 672`), while at `T >= 55` the `2048 + 640` orbit structure abruptly melts to `missing ≈ 80,000–173,000` and freezes into a disordered glass basin near `missing ≈ 68,600–72,500`.
3. **Algebraic Rigidity of Column Extension (`k=16 -> 17`)**: Extending `CA_2688_10_16_2.txt` to `k=17` converged independently across three random/symmetric runs to `missing = 133,120 = 130 * 1024`; appending `m = 127` greedy rows snapped directly into `missing = 960` — reproducing the exact `CA_2816_10_17_2.txt` coset structure minus one row, with zero improving moves even after unfreezing `s = 24..32` seed rows and subsequently unlocking all `2815 x 17` cells.

## 4. Recommended Next Steps for `t = 10, v = 2`

1. **Multi-Row / Whole-Orbit Replacement & Algebraic Group Search (Not Single-Bit Flips)**: All current `t = 10, k = 16..30` records are permutation-group orbit unions. Directly searching over alternative subgroup actions (e.g., smaller-order subgroups of `AGL`/`PSL`/`PGL` or stabilizer-reduced orbit unions via exact set-cover / ILP / MaxSAT over orbits) bypasses the single-bit break wall completely.
2. **Exploiting the 630 Free Flips on `CA_6992_10_22_2.txt`**: Unlike `k=16, 17, 21, 23`, `CA_6992_10_22_2.txt` has 630 zero-break `(r, c)` flips (`lone_col == 0`) and `avg_min_break = 6.0`. A pre-deletion zero-missing walk restricted to these free flips (draining a soft `lone = 45` row toward `lone <= 6` before deleting it) is the highest-leverage local-search attack for `t = 10`.
3. **Coupled 2-Bit / Row-Pair Moves & Higher Throughput**: On `CA_4937_10_20_2.txt` (`min_lone = 26`, 93 free flips) and `CA_2992_9_21_2.txt` (`min_lone = 8` for `N = 2991`), replacing single-bit moves with coupled 2-row/2-bit moves or AVX-512 bit-plane incremental evaluation on higher core counts (or longer multi-hour CPU runs) is needed to cross the `+6` to `+16` break barrier.
