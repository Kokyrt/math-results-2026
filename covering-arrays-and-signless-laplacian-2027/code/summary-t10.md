# Summary — Wave CA-t10 (High-Strength Binary Covering Arrays, t=7..10, v=2)

- **Author**: K. Itsuwa
- **Date**: 2027-01-02 (JST)
- **Baseline**: `coveringarraytools.org` / `chrispbsmolen/ca-tools` (`main` HEAD `dbba48bd6d`, 2027-01-02T05:02:33Z; open PR #546 has zero overlap with `t = 7..10, v = 2`).
- **Compute**: Local CPU only (no GPU/Colab).

## Outcome

**2 High-Strength Binary World Records Achieved and Double-Verified (-13 rows total)**:

1. **Primary Goal (`t = 10, v = 2`) — ACHIEVED**:
   - **`CA(4927; 10, 20, 2)`** — strictly improves the published world record `N = 4937` by **-10 rows** (`4937 -> 4927`).
   - Method: Batch multi-row deletion (`d = 10`) + global exact-delta Long-Plateau CDTS (`_pext_u32` + XOR-owner `lone_col` tracking + zero-loss plateau escape), solving `U: 462 -> 0` in 6,154 steps (66.3 s).
   - Strictly Pareto non-dominated (`N(10, 19, 2) = 3072 < 4927 < 5986 = N(10, 21, 2)`).
2. **High-Strength Accepted Goal (`t = 9, v = 2`) — ACHIEVED**:
   - **`CA(2992; 9, 21, 2)`** — strictly improves the published world record `N = 2995` by **-3 rows** (`2995 -> 2994 -> 2993 -> 2992`).
   - Method: Exact zero-lone pruning (`2995 -> 2994`) + `_pext_u32` Hamming-1 PAWS weighted tabu cascade (`2994 -> 2993 -> 2992`).
   - Strictly Pareto non-dominated (`N(9, 20, 2) = 2670 < 2992 < 3256 = N(9, 22, 2)`).

## Verified World Record Table

| File | `(t, k, v)` | Old `N` | New `N` | Delta | Seed | Output SHA256 | Official `ca_verify.c` | Independent `ca_verify.py` |
|---|---|---:|---:|---:|---|---|---|---|
| `CA_4927_10_20_2.txt` | `(10, 20, 2)` | 4937 | **4927** | **-10** | `CA_4937_10_20_2.txt` | `b95c06e7a39f8565944f1c4bd99e5d581705ee3565ac9da07e8f9c273e80bcf7` | PASS (`10.19 s`, exit 0) | PASS (`28.50 s`, exit 0) |
| `CA_2992_9_21_2.txt` | `(9, 21, 2)` | 2995 | **2992** | **-3** | `CA_2995_9_21_2.txt` | `9c4735ac73e352172f962902ecc9bb38021b835b2c75ba51b03911fb6152f9a4` | PASS (`3.97 s`, exit 0) | PASS (`13.75 s`, exit 0) |

## Re-Executable Verification Commands

```bash
# Official C AVX2 verifier (chrispbsmolen/ca-tools ca_verify.c)
./ca_verify CA_4927_10_20_2.txt 10 2
./ca_verify CA_2992_9_21_2.txt 9 2

# Independent pure-Python exact bitset-DFS verifier
python3 ca_verify.py CA_4927_10_20_2.txt 10 2
python3 ca_verify.py CA_2992_9_21_2.txt 9 2
```

## Package Contents

- `CA_4927_10_20_2.txt`: Canonical 0-indexed space-separated covering array (4927 rows x 20 columns, no header).
- `CA_2992_9_21_2.txt`: Canonical 0-indexed space-separated covering array (2992 rows x 21 columns, no header).
- `ca_verify.py`: Independent exact full-enumeration verifier (big-int bitset DFS for `v = 2`, general enumeration for `v >= 2`).
- `search_log.md`: Complete 10-track search log, lone-tuple diagnostics across 19 seeds, batch-deletion breakthrough analysis, remaining rigid-orbit barriers, and next steps.
- `provenance.md`: Upstream commit, seed URLs, SHA256 hashes, derivation chains, and double-verification logs.
- `summary.md`: This summary.
