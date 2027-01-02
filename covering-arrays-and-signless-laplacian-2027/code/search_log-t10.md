# Search Log — Wave CA-t10 (High-Strength Binary Covering Arrays, t=7..10, v=2)

- **Author**: K. Itsuwa
- **Date**: 2027-01-02 (JST)
- **Compute**: Local CPU only (Intel Xeon Platinum 8481C, BMI2 `_pext_u32` / AVX2, 2 vCPUs per worker, no GPU/Colab).
- **Baseline**: `chrispbsmolen/ca-tools` `main` HEAD `dbba48bd6d` (`2027-01-02T05:02:33Z`).

## 1. Pre-Search Structural Lone-Tuple Diagnostics

Exact lone-tuple counts (`lone[r]` = number of `(t-subset, pattern)` pairs uniquely covered by row `r`) across 19 binary seeds:

| Strength `t` | `k` | Record `N` | `C(k, t)` | `min_lone` | `p05` | `median` | `max_lone` | `lone == 0` | `<= 50` | `<= 100` | Structure |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 10 | 12 | 1365 | 66 | 31 | 31 | 31 | 55 | 0 | 1353 | 1365 | Johnson-Entringer weight-class (optimal/tight) |
| 10 | 16 | 2688 | 8,008 | 420 | 420 | 420 | 768 | 0 | 0 | 0 | 2048 odd (`lone=420`) + 640 even (`lone=768`, GF(2) rank 11) |
| 10 | 17 | 2816 | 19,448 | 960 | 960 | 960 | 1728 | 0 | 0 | 0 | Permutation-group orbits (order 1920) |
| 10 | 18 | 2944 | 43,758 | 2040 | 2040 | 2130 | 3768 | 0 | 0 | 0 | Permutation-group orbits (order 960) |
| 10 | 19 | 3072 | 92,378 | 4210 | 4210 | 4210 | 8008 | 0 | 0 | 0 | 100% odd weight; 3 lone classes (`4210, 4240, 8008`) |
| **10** | **20** | **4937** | **184,756** | **26** | **45** | **998** | **2872** | **0** | **424** | **635** | **Asymmetric orbit union (47 lone values); 93 zero-loss flips** |
| 10 | 21 | 5986 | 352,716 | 128 | 190 | 376 | 1772 | 0 | 0 | 0 | Permutation-group orbits (order 20160) |
| 10 | 22 | 6992 | 646,646 | **45** | 48 | 70 | 252 | 0 | 1512 | 4832 | Self-complementary orbits (order 5040); 630 zero-loss flips |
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

## 2. Track-by-Track Execution Summary (All 10 Vertical Tracks Completed)

| Track | Target `(t, k, v)` | Current `N` | Method | Trials / Steps / Wall Time | Best Reached | Status |
|---:|---|---:|---|---|---|---|
| 1 | `(10, 20, 2)` | 4937 | Single-row deletion (`d=1`) + `_pext_u32` Hamming-1 PAWS Tabu | 2,022 steps (`solver_v2`, 3 restarts, 480.2 s) + 231 pilot steps | `N=4936, missing=26` (`min_delta=+16` on sampled H1 flips) | Unachieved |
| **2** | **`(10, 20, 2)`** | **4937** | **Batch Multi-Row Deletion (`d=10`) + Global Exact-Delta Long-Plateau CDTS (`lone_col` XOR-owner + zero-loss escape)** | **W0 (`rand`, `--keep-d`): `U: 462 -> 0` in 6,154 steps (66.3 s); follow-ups from 4927: `N=4922` (`U=1`, 8,503 steps, 29.1 s) & `N=4917` (`U=2`, 15,930 steps, 59.5 s)** | **`N=4927` (`-10 rows`), double-verified PASS** | **WORLD RECORD** |
| 3 | `(10, 21, 2)` | 5986 | `_pext_u32` PAWS Weighted Tabu + exhaustive 1-flip scan | 6,400 steps (8 restarts, 485.2 s) + exhaustive 125,685-flip scan | `N=5985, missing=128` (exhaustive `min_delta=+32`, 0 flips `<=0`) | Unachieved |
| 4 | `(10, 16, 2)` | 2688 | Cache-resident SA (`T=45..200`), PAWS + kicks, Zero-Missing Lone-Drain | >9.6M SA steps + 64.5k CDTS/PAWS steps (~1,080 s total) + exhaustive 1-flip & 2-flip scans | `N=2687, missing=420` (exhaustive 1-flip `min_delta=+84`, 0 improving 2-flips) | Unachieved |
| 5 | `(10, 17/18, 2)` | 2816 / 2944 | Column Extension (`CA_2688 -> k=17`) + Selective Unfreezing (`s=24, 32`) + Direct SA | Stage 1 converged to `133,120`; Stage 2 (`m=127`) hit `missing=960`; >209k SA iters (600 s) | `N=2815, missing=960` (`min_delta=+524`, 0 flips `<=0`); `k=18` Stage 1 `282,496` | Unachieved |
| 6 | `(10, 16/22/23/24, 2)` | 2688 / 6992 / 7590 | Exact orbit decomposition, `k=23` col-0 projection, 1-flip break-count probe, PAWS | Full scans + 1-flip break probes + PAWS probes (`k=16, 20, 23`) | `k=22`: `min_lone=45`, 630 free flips, `avg_min_break=6.0`; `k=23`: `min_lone=26`, `avg_min_break=7.27` | Unachieved |
| **7** | **`(9, 21, 2)`** | **2995** | **Exact Zero-Lone Pruning + `_pext_u32` Hamming-1 PAWS Cascade** | **Phase 1: 2.81 s (`-1`); Phase 2: 5 steps (`0.62 s`, `-1`) + 1 step (`0.12 s`, `-1`); `target=2991` stalled at `missing=8`** | **`N=2992` (`-3 rows`), double-verified PASS** | **WORLD RECORD** |
| 8 | `(9, 19, 2)` | 2127 | Single-row PAWS (`wA`) + Batch-5 PAWS (`wB`) | `wA`: 4,480 flips (317 s); `wB`: 4,224 flips (362 s) | `N=2126, missing=65`; `N=2122, missing=325` (down from 349) | Unachieved |
| 9 | `(8, 18/22, 2)` | 1049 / 1388 | `_pext_u32` PAWS Weighted Tabu with `heavy_bits` bitmap | `k=18`: 28,224 steps (480.3 s); `k=22`: 160 pilot steps + 10m parallel run | `k=18`: `N=1048, missing=32` (down from 56); `k=22`: `missing=54` | Unachieved |
| 10 | `(7, 17/19/21, 2)` | 358 / 518 / 570 | `_pext_u32` PAWS Cascade + Lone-Drain + Metropolis SA | `k=19`: 63,599 flips (300 s); `k=17`: 164,410 flips (480 s); `k=21`: 6,325 flips (181 s) | `k=19`: `N=517, missing=39` (down from 40); `k=17`: `96`; `k=21`: `120` | Unachieved |

## 3. Why Batch Multi-Row Deletion (`d=10`) Broke `t = 10, k = 20` Where `d = 1` Stalled

Comparing Track 1 (`d = 1`, stuck at `U = 26`, `min_delta = +16`) vs. Track 2 (`d = 10`, solved `U: 462 -> 0` in 66.3 s) exposes a key landscape mechanism at `t = 10`:
- At `d = 1`, removing a single `lone = 26` row leaves only 26 scattered missing tuples, so no single `(r, c)` bit-flip covers enough of them simultaneously to offset its own lone-tuple break cost (`min_delta = +16`).
- At `d = 10` (and `d = 25`), deleting multiple low-lone rows creates overlapping missing-tuple demand across shared `(r, c)` neighborhoods AND exploits the **93 zero-loss (`loss == 0`) `(r, c)` moves** via exact `lone_col` XOR-owner tracking, immediately opening strictly negative global moves (`delta = -3` at `d = 5`, `-15` at `d = 10`, `-45` at `d = 25`) and allowing Long-Plateau CDTS to descend smoothly to `U = 0` (`N = 4927`).
- Starting from `CA_4927_10_20_2.txt`, Track 2 already reached `bestU = 1` at `N = 4922` (`-15` rows) and `bestU = 2` at `N = 4917` (`-20` rows), confirming further headroom below `4927`.

## 4. Remaining Barriers on Rigid `t = 10` Targets & Next Steps

1. **Further Push on `CA_4927_10_20_2.txt`**: Since `N = 4922` reached `U = 1` twice and `N = 4917` reached `U = 2` in <60 s, running the same Track-2 XOR-owner `lone_col` Long-Plateau CDTS engine from `CA_4927_10_20_2.txt` with `d = 5, 10` and longer plateau horizons will likely push `t = 10, k = 20` below `4915`.
2. **Apply Track 2's Batch-Deletion + Zero-Loss `lone_col` Engine to `CA_6992_10_22_2.txt`**: Track 6 proved `CA_6992_10_22_2.txt` has **630 zero-loss (`lone_col == 0`) flips** (nearly 7x more than `CA_4937_10_20_2.txt`'s 93!) and `1,512` rows with `lone <= 50`. Applying Track 2's batch multi-row deletion (`d = 10..30`) + global exact-delta CDTS directly to `k = 22` is the highest-probability next `t = 10` target.
3. **Rigid Small-`k` Orbit Arrays (`k = 16, 17, 18, 19, 21`)**: On `CA_2688_10_16_2.txt` (first-order melting at `T ≈ 55`, exhaustive `min_delta = +84`, 0 improving 2-flips) and `CA_2816_10_17_2.txt` (`min_delta = +524`, col-ext snaps back to `missing = 960`), single-bit local search cannot escape the algebraic orbit basin; subgroup/orbit-level ILP/set-cover search is required.
