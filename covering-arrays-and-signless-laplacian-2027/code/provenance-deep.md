# Provenance & Reproducibility Record

- **Author**: K. Itsuwa
- **Date**: 2027-01-02
- **Upstream Reference Repository**: `https://github.com/chrispbsmolen/ca-tools` (`main` HEAD `dbba48bd6d`, checked `2027-01-02T05:02:33Z`; no overlapping open PRs for `t=10, v=2`).

## Verifier Provenance

1. **Official C Verifier (`ca_verify.c`)**
   - **URL**: `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/ca_verify.c`
   - **SHA256**: `c6bb97b7c946ceddf84a439f1cd84713bf98bf0d93b3b58abc87bc78a0e51c37`
   - **Build**: `gcc -O3 -march=native -pthread -o ca_verify ca_verify.c`
2. **Independent Python Verifier (`ca_verify.py`)**
   - **Included in package**: `ca_verify.py`
   - **SHA256**: `b1f445f31e197b8708ff97c8ee6ed796f2c45c29ba2f433e4adca7fb383ce9c2`
   - **Method**: Exact arbitrary-precision integer bitmask coverage verification over all $\binom{k}{t}$ column tuples (`v^t = 1024` binary tuples per column set).

## Seed & Output Lineage

### Target 1: `CA(N; 10, 20, 2)`
- **Upstream Baseline Seed**: `CA_4937_10_20_2.txt`
  - **URL**: `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_4937_10_20_2.txt`
  - **SHA256**: `a96d0980b0b2a06f07818fc8863ee371f8149626ed4460e31ae01797266ce822`
- **Prior Improvement Seed (K. Itsuwa, 2027-01-02)**: `CA_4927_10_20_2.txt` (`-10` vs. `4937`)
  - **SHA256**: `b95c06e7a39f8565944f1c4bd99e5d581705ee3565ac9da07e8f9c273e80bcf7`
- **Intermediate Stepping Stone**: `CA_4922_10_20_2.txt` (`-5` vs. `4927`, `-15` vs. `4937`)
  - **SHA256**: `a1e94d7379b5990908c167be1bdc58715ffb71f511e866ad406b07de6be0a9f4`
- **Final Adopted Deliverable**: `CA_4917_10_20_2.txt` (`-10` vs. `4927`, **`-20` vs. `4937`**)
  - **Dimensions**: `4917` rows × `20` columns, `v=2`, `t=10`
  - **Format**: Canonical 0-indexed (`0`/`1`), single-space separated, LF line endings, no header (`196,680` bytes)
  - **SHA256**: `c3526fc0b8dbd4af28e53f84343f19bd1747cb8c676681e2fb02e832f6456932`
  - **Method**: Batch row deletion (`d=5` cascade `4927 -> 4922 -> 4917`) + XOR-owner `lone_col` Long-Plateau CDTS with Endgame Closure Mode (mild PAWS weights for $U \le 8$ + exact 2-flip closure for $U \le 3$).

### Target 2: `CA(N; 10, 22, 2)`
- **Upstream Baseline Seed**: `CA_6992_10_22_2.txt`
  - **URL**: `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_6992_10_22_2.txt`
  - **SHA256**: `150196da4c7cc5eef5f679520bb48e3fcf6bd8bd0036388d50cb202d0d34267c`
- **Final Adopted Deliverable**: `CA_6972_10_22_2.txt` (**`-20` vs. `6992`**)
  - **Dimensions**: `6972` rows × `22` columns, `v=2`, `t=10`
  - **Format**: Canonical 0-indexed (`0`/`1`), single-space separated, LF line endings, no header (`306,768` bytes)
  - **SHA256**: `fa5e6fefb59532b11ab099709579b25bd43eb41e332a29402ac254c38d0ee6f0`
  - **Method**: Hamming-clustered `d=20` batch deletion within the `wt=10/12` soft orbit (`lone <= 50`) + global exact-delta XOR-owner `lone_col` Long-Plateau CDTS with LRU tie-breaking (20% random mix) and 3-step escape kick after 600 stagnant steps.

## Independent Verification Commands

```bash
# Verify hashes
sha256sum CA_4917_10_20_2.txt CA_6972_10_22_2.txt ca_verify.py

# Official C verifier (AVX2)
./ca_verify CA_4917_10_20_2.txt 10 2
./ca_verify CA_6972_10_22_2.txt 10 2

# Independent Python verifier
python3 ca_verify.py CA_4917_10_20_2.txt 10 2
python3 ca_verify.py CA_6972_10_22_2.txt 10 2
```
