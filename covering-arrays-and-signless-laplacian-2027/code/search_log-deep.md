# Search Log — Covering Array Deepening (`t=10, v=2`)

- **Author**: K. Itsuwa
- **Date**: 2027-01-02
- **Compute Environment**: Local CPU only (Intel Xeon x86-64 with AVX2 & BMI2 `_pext_u32`; no external GPU).

---

## Target 1: `CA(N; 10, 20, 2)` from `CA_4927_10_20_2.txt`

Seed: `CA_4927_10_20_2.txt` (SHA256 `b95c06e7a39f8565944f1c4bd99e5d581705ee3565ac9da07e8f9c273e80bcf7`), itself a `-10` improvement over upstream `CA_4937_10_20_2.txt`.

### Run Group 1A — Endgame Closure Long-Plateau CDTS (`_pext_u32` + XOR-owner `lone_col` + Exact 2-Flip)
2 parallel workers, 500 s budget per worker:

| Worker | Seed `N` | Batch `d` | Target `N` | Init `U` | Best `U` | Steps | Wall Time | Outcome / Notes |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| W0 (`d=5`) | 4927 | 5 | 4922 | 90 | **0** | 2,694 | 65.6 s | **WIN** (`CA_4922_10_20_2.txt`, SHA256 `a1e94d7379b5990908c167be1bdc58715ffb71f511e866ad406b07de6be0a9f4`) |
| W0 (`d=5`) | 4922 | 5 | 4917 | 119 | 16 | 5,228 | 34.4 s | Restarted |
| **W0 (`d=5`)** | **4922** | **5** | **4917** | **116** | **0** | **20,939** | **191.8 s** | **ADOPTED WIN** (`CA_4917_10_20_2.txt`, SHA256 `c3526fc0b8dbd4af28e53f84343f19bd1747cb8c676681e2fb02e832f6456932`); closed via exact 2-flip `r=1756,c1=4,c2=18 (U:3->2)` at step 11,296 and `r=1296,c1=10,c2=19 (U:2->1)` at step 20,934, then `U=0` at step 20,939 |
| W0 (`d=5`) | 4917 | 5 | 4912 | 128 | 4 | 10,464 | 178.2 s | Near-miss (`bestU=4`, wall limit reached) |
| W1 (`d=10`) | 4927 | 10 | 4917 | 240 | 11 | 9,352 | 115.7 s | Restarted |
| W1 (`d=10`) | 4927 | 10 | 4917 | 243 | 2 | 30,816 | 366.6 s | Near-miss (`bestU=2`, wall limit reached) |

### Run Group 1B — Adaptive Tabu / Variable-Batch Probe
| Batch `d` | Target `N` | Best `U` | Steps | Wall Time | Outcome |
|---:|---:|---:|---:|---:|---|
| 5 | 4922 | 4 | 40,000 | 480 s | Near-miss |
| 8 | 4919 | 9 | 17,100 | 240 s | Near-miss |
| 12 | 4915 | 21 | 15,000+ | 240 s | Near-miss |

### Run Group 1C — Direct `d=10` Jump + Endgame Checkpointing (Independent Reproduction)
| Batch `d` | Target `N` | Trajectory | Official `ca_verify` | Outcome |
|---:|---:|---|---|---|
| **10** | **4917** | `U0=72 -> 2 -> 1 -> 0` | PASS (12.85 s, exit 0) | **Independent WIN** (SHA256 `ac65343665c73e2e2ea5ad84a59a3ae98277227f7db7d1b86d5651400ead9da4`; Run 1A's double-verified `CA_4917_10_20_2.txt` selected as canonical deliverable) |
| 15 | 4912 | `bestU=32` | — | Near-miss |
| 20 | 4907 | `bestU=52` | — | Near-miss |

---

## Target 2: `CA(N; 10, 22, 2)` from `CA_6992_10_22_2.txt`

Seed: `CA_6992_10_22_2.txt` (SHA256 `150196da4c7cc5eef5f679520bb48e3fcf6bd8bd0036388d50cb202d0d34267c`), `C(22,10) = 646,646` column sets, `630` zero-loss flips (`lone_col == 0`), `1,512` soft-orbit rows with `lone <= 50` (`wt=7/15`: 252 rows min `45`; `wt=8/14`: 420 rows min `48`; `wt=10/12`: 840 rows min `48`).

### Move-Landscape Probe (`CA_6992_10_22_2.txt`)
| Batch `d` | Deletion Strategy | Target `N` | Init `U` | `min_delta` | Neg Moves | Zero Moves | `loss == 0` Flips |
|---:|---|---:|---:|---:|---:|---:|---:|
| 5 | `low` (lowest lone) | 6987 | 225 | 0 | 0 | 333 | 331 |
| 5 | `rand50` (`lone <= 50`) | 6987 | 237 | -4 | 34 | 485 | 512 |
| 10 | `low` (lowest lone) | 6982 | 479 | -2 | 8 | 188 | 158 |
| 10 | `rand50` (`lone <= 50`) | 6982 | 497 | -7 | 98 | 337 | 384 |
| 15 | `low` (lowest lone) | 6977 | 760 | -4 | 24 | 121 | 70 |
| 15 | `rand50` (`lone <= 50`) | 6977 | 750 | -8 | 112 | 336 | 367 |
| 20 | `low` (lowest lone) | 6972 | 1087 | -8 | 42 | 94 | 34 |
| 20 | `rand50` (`lone <= 50`) | 6972 | 1013 | -10 | 154 | 247 | 248 |

### Run Group 2B — Hamming-Clustered Soft-Orbit Batch Deletion + LRU/Kick Exact-Delta CDTS (`~2.02 GB` RAM)
| Soft Orbit | Batch `d` | Target `N` | Init `U` | Best `U` | Steps | Wall Time | Outcome / Notes |
|---|---:|---:|---:|---:|---:|---:|---|
| **`wt=10/12` (Hamming-clustered)** | **20** | **6972** | **1,631** | **0** | **4,746** | **251.76 s** | **ADOPTED WIN** (`CA_6972_10_22_2.txt`, SHA256 `fa5e6fefb59532b11ab099709579b25bd43eb41e332a29402ac254c38d0ee6f0`); `sum_lone_del=960`, 331 initial improving moves (`min_delta=-34`), `18.85 flips/s`, `neg/0/+ = 529/4157/60`, LRU tie-breaking (20% random mix) + 3-step escape kick after 600 stagnant steps |
| `wt=10/12` | 30 | 6962 | 3,253 | 166 | 1,199 | — | Frontier probe (`best_miss=166@1199`) |
| `wt=10/12` | 15 | 6977 | — | 5 | 1,922 | — | Near-miss (`best_miss=5@1922`) |
| `wt=8/14` | 20 | 6972 | — | 15 | — | — | Near-miss |
| `wt=7/15` | 20 | 6972 | — | 25 | — | — | Near-miss |

### Run Group 2A — `rand50` Batch Deletion Cascade (`d=10`, then `d=5`) + Long-Plateau CDTS
| Stage | Batch `d` | Target `N` | Init `U` | Best `U` | Steps | Wall Time | Official `ca_verify` | Outcome |
|---|---:|---:|---:|---:|---:|---:|---|---|
| Stage 1 (`6992 -> 6982`) | 10 | 6982 | 503 | **0** | 2,718 | 165.45 s | PASS (83.46 s) | Verified intermediate win (`SHA256 f40d2de9...`) |
| Stage 2 probe (`6982 -> 6972`) | 10 | 6972 | 445 | 11 | 4,542 | 241.3 s | — | Stalled at `best_U=11` |
| Stage 2 (`6982 -> 6977`) | 5 | 6977 | 231 | **0** | 5,934 | 160.52 s | PASS (77.28 s) | Verified win (`SHA256 e99ee959...`, superseded by `6972`) |

### Run Group 2D — Hybrid Sparse-PAWS + Zero-Loss `lone_col` CDTS (`1.88 GiB` RSS, `26.2 step/s`)
| Stage | Target `N` | Gain | Wall Time | Official `ca_verify` | Outcome |
|---|---:|---:|---:|---|---|
| Cascade 1 | 6984 | -8 | 15.91 s | PASS | Intermediate win |
| Cascade 2 | 6980 | -12 | 44.13 s | PASS | Intermediate win |
| Cascade 3 | 6977 | -15 | — | PASS (78.89 s) | Verified win (`SHA256 60c33b7d...`, superseded by `6972`) |

### Run Group 2C — Phase 1 Zero-Loss Lone-Drain + Low-Memory (`670 MB`) Cascade
- Phase 1 Zero-Loss Lone-Drain reduced `min_lone` from `45` to `4` in 6 flips (`0.6 s`).
- Low-memory cascade converged `6992 -> 6981` (`-11` rows, official `ca_verify` PASS in `111.80 s`, `SHA256 489d0c97...`, superseded by `6972`), then stalled at `N=6980` (`best_U=2`).

---

## Final Parent Double Verification Log
Both adopted canonical files were independently verified on the parent CPU node:

```text
=== [1/4] Official C ca_verify: CA_4917_10_20_2.txt ===
read 4917 rows x 20 columns over v=2 (t=10, 4 threads)
checked 184756 column sets in 10.91 s (avx2, binary planes)
VERIFIED: CA(N=4917; t=10, k=20, v=2) - all 184756 column sets fully cover all 1024 tuples
EXIT=0

=== [2/4] Independent Python ca_verify.py: CA_4917_10_20_2.txt ===
PASS: CA(4917; 10, 20, 2) verified (184756 column tuples, 32.26s)
EXIT=0

=== [3/4] Official C ca_verify: CA_6972_10_22_2.txt ===
read 6972 rows x 22 columns over v=2 (t=10, 4 threads)
checked 646646 column sets in 79.31 s (avx2, binary planes)
VERIFIED: CA(N=6972; t=10, k=22, v=2) - all 646646 column sets fully cover all 1024 tuples
EXIT=0

=== [4/4] Independent Python ca_verify.py: CA_6972_10_22_2.txt ===
PASS: CA(6972; 10, 22, 2) verified (646646 column tuples, 147.55s)
EXIT=0
```
