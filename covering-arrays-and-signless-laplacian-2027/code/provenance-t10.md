# Provenance — Wave CA-t10 (High-Strength Binary Covering Arrays, t=7..10, v=2)

- **Author**: K. Itsuwa
- **Date**: 2027-01-02 (JST)
- **Upstream Reference Repository**: `https://github.com/chrispbsmolen/ca-tools`
- **Upstream `main` HEAD**: `dbba48bd6d` (`2027-01-02T05:02:33Z`, `Add submissions jawale-2026-12-ck-external-exact to the table`)
- **Open PR Conflict Check**: Only 1 open PR at campaign start — PR #546 (`Six larger coset-lift arrays on q + 2 columns (q = 7, 11, 13, 17, 19; t = 4 to 6)`). Zero overlap with `t = 7..10, v = 2`.

## Verified Winning Outputs (2 Strict World Records)

| Output File | Parameters `(N; t, k, v)` | Previous Best `N` | Delta | Output SHA256 | Seed File & URL | Seed SHA256 |
|---|---|---:|---:|---|---|---|
| `CA_4927_10_20_2.txt` | `CA(4927; 10, 20, 2)` | 4937 | **-10** | `b95c06e7a39f8565944f1c4bd99e5d581705ee3565ac9da07e8f9c273e80bcf7` | [`CA_4937_10_20_2.txt`](https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_4937_10_20_2.txt) | `a96d0980b0b2a06f07818fc8863ee371f8149626ed4460e31ae01797266ce822` |
| `CA_2992_9_21_2.txt` | `CA(2992; 9, 21, 2)` | 2995 | **-3** | `9c4735ac73e352172f962902ecc9bb38021b835b2c75ba51b03911fb6152f9a4` | [`CA_2995_9_21_2.txt`](https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_2995_9_21_2.txt) | `f75188287ae53d5de2a5cc5b9d0df3ed1da6c12e0828e4be0cb62b9e79fb2242` |

### Derivation Chain for `CA_4927_10_20_2.txt`
1. **Seed**: `CA_4937_10_20_2.txt` (SHA256 `a96d0980b0b2a06f07818fc8863ee371f8149626ed4460e31ae01797266ce822`, union of row orbits under a group of order 240 acting on 20 columns; 424 rows with `lone <= 50` and 93 zero-loss `(r, c)` flips).
2. **Batch Multi-Row Deletion + Global Exact-Delta Long-Plateau CDTS**: Deleted `d = 10` low-lone rows simultaneously (`4937 -> 4927`, initial uncovered `U = 462`), then repaired `U: 462 -> 0` in 6,154 steps (66.3 s) using `_pext_u32` + XOR-owner `lone_col` tracking + zero-loss plateau escape (`--keep-d`), producing `CA_4927_10_20_2.txt` (SHA256 `b95c06e7a39f8565944f1c4bd99e5d581705ee3565ac9da07e8f9c273e80bcf7`).

### Derivation Chain for `CA_2992_9_21_2.txt`
1. **Seed**: `CA_2995_9_21_2.txt` (SHA256 `f75188287ae53d5de2a5cc5b9d0df3ed1da6c12e0828e4be0cb62b9e79fb2242`, permutation-group orbit union of order 1920, 16 rows with `lone = 0`).
2. **Phase 1 (Zero-Lone Pruning)**: Deleted 1 zero-lone row -> `CA_2994_9_21_2.txt` (SHA256 `e1858dcf17daf3b8ea03d515f946c434ab3afda7b096bb661e7c75c5ce04ec58`, `missing = 0`, `min_lone = 4`).
3. **Phase 2 Step 1 (Row Deletion + PAWS Weighted Tabu)**: Deleted row 1453 (`lone = 4`), repaired `missing: 4 -> 0` in 5 flips (0.62 s) -> `CA_2993_9_21_2.txt` (SHA256 `8523a34affd2847ed386aaad0896b442bcaf62f1e9d831a75c74e4d612e8e58d`).
4. **Phase 2 Step 2 (Row Deletion + PAWS Weighted Tabu)**: Deleted row 1965 (`lone = 6`), repaired `missing: 6 -> 0` in 1 flip (0.12 s) -> `CA_2992_9_21_2.txt` (SHA256 `9c4735ac73e352172f962902ecc9bb38021b835b2c75ba51b03911fb6152f9a4`).

## Verification Tool Provenance

| Verifier | Source | SHA256 | Results |
|---|---|---|---|
| Official `ca_verify.c` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/ca_verify.c` | `c6bb97b7c946ceddf84a439f1cd84713bf98bf0d93b3b58abc87bc78a0e51c37` | `CA_4927_10_20_2.txt`: PASS (`10.19 s`, 184,756 sets, exit 0); `CA_2992_9_21_2.txt`: PASS (`3.97 s`, 293,930 sets, exit 0) |
| Independent `ca_verify.py` | Included in this package (exact big-int bitset DFS) | `b1f445f31e197b8708ff97c8ee6ed796f2c45c29ba2f433e4adca7fb383ce9c2` | `CA_4927_10_20_2.txt`: PASS (`28.50 s`, 184,756 tuples, exit 0); `CA_2992_9_21_2.txt`: PASS (`13.75 s`, 293,930 tuples, exit 0) |

## All Inspected Seed Arrays

| Seed File | URL | SHA256 |
|---|---|---|
| `CA_2688_10_16_2.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_2688_10_16_2.txt` | `fd153b2479407a4a27d1e527317a01e1fd1476e765d8cc618fb1a8433fdd9f72` |
| `CA_2816_10_17_2.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_2816_10_17_2.txt` | `3e9000148881486d55411bbec1f296225c268bd625a632f5b8b61162955f5eba` |
| `CA_3072_10_19_2.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_3072_10_19_2.txt` | `8f7c25743569747150cb70c12759681d87a193a1d1ccb2f142630c7caf25eeda` |
| `CA_4937_10_20_2.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_4937_10_20_2.txt` | `a96d0980b0b2a06f07818fc8863ee371f8149626ed4460e31ae01797266ce822` |
| `CA_5986_10_21_2.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_5986_10_21_2.txt` | `0c2a50e1a7cdbfa9eb44654e3cc68c29818bd14d08d5003ed62dd75d3e874954` |
| `CA_6992_10_22_2.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_6992_10_22_2.txt` | `150196da4c7cc5eef5f679520bb48e3fcf6bd8bd0036388d50cb202d0d34267c` |
| `CA_7590_10_24_2.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_7590_10_24_2.txt` | `d563be692e295e78c090bfa23c02ac9322d4ae386abd90b99b736c96596381b5` |
| `CA_2127_9_19_2.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_2127_9_19_2.txt` | `b3deadeb2897f67055951be8bd279b6476f870c6d2f5e7b4a6b8023ef07e0a49` |
| `CA_2995_9_21_2.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_2995_9_21_2.txt` | `f75188287ae53d5de2a5cc5b9d0df3ed1da6c12e0828e4be0cb62b9e79fb2242` |
| `CA_1049_8_18_2.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_1049_8_18_2.txt` | `2559d184e63d21c51d5f8de726a4631895bf3434d43dcf583e56965d4d790d97` |
| `CA_1388_8_22_2.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_1388_8_22_2.txt` | `f91acca0a192e410806134ab380fd61817bb94b757522c69e755cf94129990fa` |
| `CA_358_7_17_2.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_358_7_17_2.txt` | `a2aaacbc64507e9f29da5e553a35d880b549808dcf9c077a51198301bf65bfc5` |
| `CA_518_7_19_2.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_518_7_19_2.txt` | `bbe122cac5966277aaf4361a096f2799f1adc047d1637ddea6bad31c768eadbe` |
| `CA_570_7_21_2.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_570_7_21_2.txt` | `11416383f0912245cd572b8ad52ea57c9e0816d458ed82ead74510a1cf5d0a81` |
