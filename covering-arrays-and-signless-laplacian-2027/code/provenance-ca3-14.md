# Wave CA-3 — Seed & Output Provenance

- **Author**: K. Itsuwa
- **Date**: 2027-01-02
- **Upstream Repository**: `https://github.com/chrispbsmolen/ca-tools` (`main` commit `10d08b57a7`, `2027-01-01T23:18:29Z`)
- **Official Verifier**:
  - URL: `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/ca_verify.c`
  - SHA256: `c6bb97b7c946ceddf84a439f1cd84713bf98bf0d93b3b58abc87bc78a0e51c37`
- **Array Format**: Canonical 0-indexed, single-space-separated integers, LF line endings, no header line.

## Provenance Table (All 14 Verified Records)

All root seeds were downloaded verbatim from `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/<SEED_FILE>`.

| # | Output File | Output Bytes | Output SHA256 | Direct Parent / Root Seed | Root Seed URL | Root Seed SHA256 |
|---:|---|---:|---|---|---|---|
| 1 | `CA_163_2_315_8.txt` | 102,690 | `8cca63a4319a527ed57659cddd74e6b352a0be610e8850a523b8f99bf62e82fd` | `CA_162_2_314_8.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_162_2_314_8.txt` | `82c41f7e228dfb6975d3f42734e6d5e69c228712dbf7c4e662fd7ec6355e8593` |
| 2 | `CA_167_2_322_8.txt` | 107,548 | `2138c149d76d519f5c2f446ff586efcd87fee37cd2459995d46c3c319fd3f118` | `CA_166_2_321_8.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_166_2_321_8.txt` | `9e66daa68403498426b7794fd2c149376cb40bfb32d451f604f9546954b04c6b` |
| 3 | `CA_172_2_331_8.txt` | 113,864 | `95e1b22a4518d33a693b024c5e9ddbb4477fd26ef351fb04e410dedd3addf012` | `CA_169_2_330_8.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_169_2_330_8.txt` | `4de49651d3d35bdc6b857a41894d64206eecbcc14daa48ab69375f3e2ae8cc09` |
| 4 | `CA_133_2_31_9.txt` | 8,246 | `b3956b094d3997e902f69e42339ad37724def5ff1e592432f902162648f6a9f7` | `CA_126_2_30_9.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_126_2_30_9.txt` | `2e909f233ecb0af752133c1e88c34e0869cc04e6c84a64e18580e9fd5eb7cfc6` |
| 5 | `CA_198_2_298_9.txt` | 118,008 | `5540a1db03eb5135d1cd870dc08dc2a3d0988c66f4c7bb439ee4d241a1b9d79c` | `CA_198_2_297_9.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_198_2_297_9.txt` | `84c0bb71c02c05fe72b2bd4f40a0bcc4d5d292aa26c3271db4b09dc34fd947ac` |
| 6 | `CA_221_2_172_10.txt` | 76,024 | `44116e8d422f4c4f7345216e1280a9ba74048ec59f61d0f7c84672aff14e91eb` | `CA_222_2_171_10.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_222_2_171_10.txt` | `72b604dbb80cd1d3f718026042db8a1be569223df118b1c26a9cafc5d499b323` |
| 7 | `CA_235_2_177_10.txt` | 83,190 | `e34095bbe391c5cefa64fe4cf765aeabd2592f537942be79a8bbb5a523628df0` | `CA_232_2_176_10.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_232_2_176_10.txt` | `e65babdfb22ca8eb3895c24d7dc4fa67f150a99aac7538881e4f9de3024ceec4` |
| 8 | `CA_252_2_208_10.txt` | 104,832 | `8782a2c0013ffbc1d9c6459f25725843c8454cfed31ceb3e1cfb07b84c32ece9` | `CA_250_2_207_10.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_250_2_207_10.txt` | `0f0d7ac9e195937f909968de5a845d5989ba0ef8af568e78b50d2043e4406828` |
| 9 | `CA_251_2_147_11.txt` | 77,199 | `c05be93fc3c3231e7026aa280dfc9414e120206ed255a631ddb72127729ed020` | `CA_246_2_146_11.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_246_2_146_11.txt` | `b4dc7d6221e3db9d7d9007455fa304c722264be8a4291c06fda016191a05766e` |
| 10 | `CA_318_2_227_12.txt` | 156,562 | `336cc6bac168eca24fac8b3f998a273b0c0419bfac04b09362d7722d47755c7d` | `CA_312_2_226_12.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_312_2_226_12.txt` | `a6df2bad560dd52afaee7e667ae7da36f3fafbe38695c102c91e84aff82f3f08` |
| 11 | `CA_323_2_228_12.txt` | 159,715 | `24c9fd94f4c17787dd7b4153da1a18984540e9b95dd5c6c57fc42ee851be3ac6` | Chained from `CA_318_2_227_12.txt` (root: `CA_312_2_226_12.txt`) | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_312_2_226_12.txt` | `a6df2bad560dd52afaee7e667ae7da36f3fafbe38695c102c91e84aff82f3f08` |
| 12 | `CA_382_2_67_14.txt` | 58,560 | `254036b45600810bfb6f724feec172c4dbcb68335315d303e769a48bf753b2d8` | `CA_381_2_66_14.txt` | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_381_2_66_14.txt` | `6151fa51594993984cb904cf9729a70a0127f5c75c8bae584f0ce4d094b2d7e3` |
| 13 | `CA_384_2_68_14.txt` | 59,740 | `97c98f3c0442b46c0867c62f4bf273f7ccaf62afd94eaa405ed97f0b0eb7059b` | Chained from `CA_382_2_67_14.txt` (root: `CA_381_2_66_14.txt`) | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_381_2_66_14.txt` | `6151fa51594993984cb904cf9729a70a0127f5c75c8bae584f0ce4d094b2d7e3` |
| 14 | `CA_387_2_69_14.txt` | 61,029 | `e7b94650fe43b7e2be89c3e7fc253d18c3e98c292491ef9090e083123452bbca` | Chained from `CA_384_2_68_14.txt` (root: `CA_381_2_66_14.txt`) | `https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_381_2_66_14.txt` | `6151fa51594993984cb904cf9729a70a0127f5c75c8bae584f0ce4d094b2d7e3` |

## Double-Verification Audit Log

Every file passed both:
1. Official C AVX2 verifier (`ca_verify <file> <t> <v>`, exit code `0`).
2. Independent Python verifier (`ca_verify.py <files>`, `Summary: 14 checked, ALL PASSED`).

- `CA_133_2_31_9.txt`: 465 column sets, 81 tuples/set — PASS
- `CA_163_2_315_8.txt`: 49,455 column sets, 64 tuples/set — PASS
- `CA_167_2_322_8.txt`: 51,681 column sets, 64 tuples/set — PASS
- `CA_172_2_331_8.txt`: 54,615 column sets, 64 tuples/set — PASS
- `CA_198_2_298_9.txt`: 44,253 column sets, 81 tuples/set — PASS
- `CA_221_2_172_10.txt`: 14,706 column sets, 100 tuples/set — PASS
- `CA_235_2_177_10.txt`: 15,576 column sets, 100 tuples/set — PASS
- `CA_251_2_147_11.txt`: 10,731 column sets, 121 tuples/set — PASS
- `CA_252_2_208_10.txt`: 21,528 column sets, 100 tuples/set — PASS
- `CA_318_2_227_12.txt`: 25,651 column sets, 144 tuples/set — PASS
- `CA_323_2_228_12.txt`: 25,878 column sets, 144 tuples/set — PASS
- `CA_382_2_67_14.txt`: 2,211 column sets, 196 tuples/set — PASS
- `CA_384_2_68_14.txt`: 2,278 column sets, 196 tuples/set — PASS
- `CA_387_2_69_14.txt`: 2,346 column sets, 196 tuples/set — PASS
