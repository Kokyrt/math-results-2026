# Wave CA-3 — Search Log

- **Author**: K. Itsuwa
- **Date**: 2027-01-02
- **Compute**: Local CPU only (`x86_64` AVX2, `g++ -O3 -march=native -std=c++17`)
- **Baseline**: `chrispbsmolen/ca-tools` `main` HEAD `10d08b57a7` (`ca_table.csv`, 21,708 rows); PR #546 (`q ∈ {7,11,13,17,19}`, `t=4..6`) excluded. All 22 published K. Itsuwa records and all 15 Wave CA-2 records excluded from re-targeting and verified non-conflicting.

## 1. Winning Runs (14 Verified World Records)

| Target `(t, k, v)` | Prev `N` | New `N` | Improvement | Seed | Solver & Schedule | Iterations | Wall Time | Result |
|---|---:|---:|---:|---|---|---:|---:|---|
| `(2, 315, 8)` | 166 | **163** | -3 | `CA_162_2_314_8.txt` | `solver_t2` (`freeze=0`, cascade `165→164→163`) | 315 + 205 + 1,988 | 0.36s | **WIN (VERIFIED)** |
| `(2, 322, 8)` | 169 | **167** | -2 | `CA_166_2_321_8.txt` | `solver_t2` (`freeze=0`, cascade `168→167`) | 659 + 58 | 0.12s | **WIN (VERIFIED)** |
| `(2, 331, 8)` | 174 | **172** | -2 | `CA_169_2_330_8.txt` | `solver_t2` (`freeze=0`, cascade `173→172`) | 397 + 1,202 | 0.22s | **WIN (VERIFIED)** |
| `(2, 31, 9)` | 134 | **133** | -1 | `CA_126_2_30_9.txt` | `solver_t2` (full-matrix CDTS) | 2,222,715 | 16.41s | **WIN (VERIFIED)** |
| `(2, 298, 9)` | 204 | **198** | -6 | `CA_198_2_297_9.txt` | `solver_t2` (cascade `204→198`) | 98 + 88 | 3.47s | **WIN (VERIFIED)** |
| `(2, 172, 10)` | 225 | **221** | -4 | `CA_222_2_171_10.txt` | `solver_t2_dls` (cascade `224→221`; `220` omitted to avoid conflict with `CA(220;2,171,10)`) | 111,498 | 10.58s | **WIN (VERIFIED)** |
| `(2, 177, 10)` | 237 | **235** | -2 | `CA_232_2_176_10.txt` | `solver_t2_dls` (cascade `236→235`) | 76,837 | 21.99s | **WIN (VERIFIED)** |
| `(2, 208, 10)` | 253 | **252** | -1 | `CA_250_2_207_10.txt` | `solver_t2_dls` (`tenure=6`, `wt_period=500`) | 179,484 | 14.73s | **WIN (VERIFIED)** |
| `(2, 147, 11)` | 252 | **251** | -1 | `CA_246_2_146_11.txt` | `solver_t2_dls` (`tenure=6`, `wt_period=100`) | 15,014 | 2.40s | **WIN (VERIFIED)** |
| `(2, 227, 12)` | 319 | **318** | -1 | `CA_312_2_226_12.txt` | `solver_t2_sa` (col-ext + SA/CDTS) | 383,815 | 29.68s | **WIN (VERIFIED)** |
| `(2, 228, 12)` | 326 | **323** | -3 | `CA_318_2_227_12.txt` | `solver_t2_sa` (cascade `324→323`) | 356,605 + 57,414 | 25.18s | **WIN (VERIFIED)** |
| `(2, 67, 14)` | 384 | **382** | -2 | `CA_381_2_66_14.txt` | `solver_t2` (col-ext + CDTS) | 231,643 | 5.12s | **WIN (VERIFIED)** |
| `(2, 68, 14)` | 391 | **384** | -7 | `CA_382_2_67_14.txt` | `solver_t2` (chained col-ext + CDTS) | 826,709 | 24.35s | **WIN (VERIFIED)** |
| `(2, 69, 14)` | 399 | **387** | -12 | `CA_384_2_68_14.txt` | `solver_t2` (chained col-ext + CDTS) | 1,506,740 | 27.35s | **WIN (VERIFIED)** |

## 2. Non-Winning & Near-Miss Runs

### Strength `t=2` (`v ∈ {8, 9, 10, 11, 12}`)
- **`v=8`**:
  - `(2, 315, 8)` cascade `N=162`: `best_u=11`; `(2, 322, 8)` `N=166`: `best_u=8`; `(2, 331, 8)` `N=171`: `best_u=7`
  - `(2, 18, 8)` `N=91`: `best_u=8` (2.7M iters); `(2, 19, 8)` `N=97`: `best_u=11` (5.26M iters); `(2, 20, 8)` `N=101`: `best_u=15`; `(2, 37, 8)` `N=112`: `best_u=21`; `(2, 82, 8)` `N=124`: `best_u=26`; `(2, 161, 8)` `N=146`: `best_u=37`
- **`v=9`**:
  - `(2, 31, 9)` cascade `N=132`: `best_u=2` (1.74M iters, 8.59s)
  - `(2, 12, 9)` `N=104`: `best_u=13` (15.28M iters); `(2, 30, 9)` `N=125`: `best_u=18`; `(2, 34, 9)` `N=143`: `best_u=29`; `(2, 101..104, 9)`: `best_u=19..36`; `(2, 289, 9)` `N=193`: `best_u=49`; `(2, 298, 9)` `N=197`: `best_u=87`
- **`v=10`**:
  - `(2, 208, 10)` cascade `N=251`: `best_u=2` (367,872 iters, 28.16s)
  - `(2, 207, 10)` `N=249`: `best_u=8` (387,584 iters, 28.11s); `(2, 17, 10)` `N=148`: `best_u=29`; `(2, 29, 10)` `N=189`: `best_u=30`; `(2, 8, 10)` `N=111`: `best_u=40`; `(2, 177, 10)` cascade `N=234`: `best_u=54`
- **`v=11`**:
  - `(2, 146, 11)` `N=245` (`CA_242_2_145_11.txt`): `best_u=5` (708,352 iters, 28.04s)
  - `(2, 147, 11)` cascade `N=250`: `best_u=6` (651,008 iters, 28.04s); `(2, 14, 11)` `N=154`: `best_u=150`; `(2, 145, 11)` `N=241`: `best_u=352`
- **`v=12`**:
  - `(2, 227, 12)` cascade `N=317`: `best_u=4` (90.9k iters); `(2, 228, 12)` cascade `N=322`: `best_u=6` (126.2k iters)
  - `(2, 21, 12)` `N=226`: `best_u=18` (2.91M iters); `(2, 60, 12)` `N=287`: `best_u=22`; `(2, 111, 12)` `N=302`: `best_u=35`; `(2, 58, 12)` `N=279`: `best_u=36`; `(2, 229, 12)` `N=331`: `best_u=49`; `(2, 17, 12)` `N=187`: `best_u=119`; `(2, 276, 12)` `N=363`: `best_u=301`; `(2, 275, 12)` `N=358`: `best_u=446`

### Strength `t=3` (`v ∈ {3, 4, 5, 6}`)
- **`v=3` (PAWS-weighted long-plateau CDTS, `plat=500k`)**:
  - `(3, 27, 3)` `N=69` (`CA_70_3_27_3.txt`): `best_u=18` (1.46M iters, 30.11s)
  - `(3, 29, 3)` `N=75` (`CA_76_3_29_3.txt`): `best_u=30` (1.39M iters, 30.03s)
  - `(3, 30, 3)` `N=77` (`CA_78_3_30_3.txt`): `best_u=32` (1.02M iters, 25.29s)
  - `(3, 31, 3)` `N=79` (`CA_80_3_31_3.txt`): `best_u=36` (1.02M iters, 25.21s)
  - `(3, 54, 3)` `N=101` (`CA_102_3_54_3.txt`): `best_u=18` (442k iters, 41.49s)
- **`v=4` (PAWS-weighted long-plateau CDTS + 2-cell escape, `plat=400k–800k`)**:
  - `(3, 11, 4)` `N=107` (`CA_108_3_11_4.txt`): `best_u=2` across multiple schedules (up to 7.02M iters, 17 restarts, 40.01s)
  - `(3, 18, 4)` `N=115`: `del best_u=24` (983k iters, 25.11s), `ext best_u=32` (812k iters, 20.14s)
  - `(3, 33, 4)` `N=139`: `del best_u=48` (360k iters, 25.06s), `ext best_u=128` (344k iters, 26.28s)
  - `(3, 34, 4)` `N=143`: `del best_u=80` (377k iters, 25.68s), `ext best_u=250` (328k iters, 25.82s)
- **`v=5` (long-plateau CDTS)**:
  - `(3, 32, 5)` `N=289`: `best_u=11` (137k iters, 35.18s)
  - `(3, 33, 5)` `N=318`: `del best_u=28`, `ext best_u=446`
  - `(3, 34, 5)` `N=322`: `best_u=19`; `(3, 35, 5)` `N=323`: `best_u=31`; `(3, 37, 5)` `N=338`: `best_u=75`; `(3, 38, 5)` `N=342`: `best_u=79`; `(3, 44, 5)` `N=360`: `best_u=248`
- **`v=6` (long-plateau CDTS, `plat=400k`)**:
  - `(3, 17, 6)` `N=540` (`CA_541_3_17_6.txt`): `best_u=29` (3.56M iters, 8 restarts, 35.01s)
  - `(3, 20, 6)` `N=565` (`CA_566_3_20_6.txt`): `best_u=20` (2.28M iters, 4 restarts, 35.03s)

### Strength `t=4` (`v ∈ {3, 4}`, Non-Group-Orbit Column-Extension SA/CDTS)
- `(4, 40, 3)` `N=378` (cur `379`, frozen-seed col-ext from `CA_336_4_39_3.txt`, `+42` rows): `best_u=18` out of 740,259 tuples (99.9976% covered) in 60.05s (`3.26M` iters), still improving at cutoff; subsequent polish kept `u=18`.
- `(4, 8, 4)` `N=415` (`CA_382_4_7_4.txt`): `best_u=46` (158.3M iters, 45.00s, frozen seed).
- `(4, 30, 3)` `N=326` (`CA_312_4_29_3.txt`): `best_u=86` (1.78M iters, 12.00s).
- `(4, 14, 3)` `N=197` (`CA_183_4_13_3.txt`): `best_u=147` (26.9M iters, 15.00s).
- `(4, 13, 3)` `N=182` (`CA_168_4_12_3.txt` / `CA_183_4_13_3.txt`): `del best_u=30`, `frozen col-ext best_u=188`.
- `(4, 29, 3)` `N=311` (`CA_303_4_28_3.txt`): `best_u=208` (3.66M iters, 12.02s).
- Structural observation: existing `t=4` records (`CA_183_4_13_3.txt` vs `CA_168_4_12_3.txt`: 159/168 matching prefixes; `CA_312_4_29_3.txt` vs `CA_303_4_28_3.txt`: 295/303 matching prefixes) modify ~8–9 seed rows, indicating selective unfreezing of seed rows is key for breaking through `u=18 → 0` in future work.
