Provenance Record (2027-01-02)
* Author: K. Itsuwa
* Seed Repository: https://github.com/chrispbsmolen/ca-tools (main, commits 8f41bd0 / 10d08b5, accessed 2027-01-01/02)
* Official Verifier: https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/ca_verify.c
   * SHA256: c6bb97b7c946ceddf84a439f1cd84713bf98bf0d93b3b58abc87bc78a0e51c37
* Format: All output files follow canonical ca-tools plain-text format (CA_N_t_k_v.txt, 0-indexed integers 0..v-1, single-space separated, no header, LF line endings).
Per-Array Provenance & Checksums
1. CA_503_3_16_6.txt
* Output SHA256: db86ff0a3b6ad8903bf03e78cad885bd0cc7a4c81d1d5ff9e5dee1d77be2e1a6
* Initial Seed: https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_505_3_16_6.txt
* Seed SHA256: f32c8c584afec0efcd4cbebf3abd1fe043ef4d2fc1557df6d24a38681f7c8539
* Derivation: Two-stage row deletion (505 -> 504 -> 503) via t3_fast Conflict-Driven Tabu Search (CDTS) on local CPU (505 -> 504: 8.77s, 361,912 iterations; 504 -> 503: 49.65s, 1,667,792 iterations).
2. CA_544_3_19_6.txt
* Output SHA256: a4b0af1f017d13e3b8c29838bc315cae417c8e1580bd5adf1df5bad96abcd7b0
* Initial Seed: https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_546_3_19_6.txt
* Seed SHA256: 6f2620ac70ecf4236a6537d3aaae3bdea2e28fe0cd83ccae1c042bac119ad957
* Derivation: Two-stage row deletion (546 -> 545 -> 544) via t3_fast CDTS on local CPU (546 -> 545: 6.14s, 257,315 iterations; 545 -> 544: 44.01s, 1,893,968 iterations).
3. CA_43_2_194_4.txt
* Output SHA256: 1561fc14b218dda3a35703504f84e67dc92fbee272a291b6e1622aaea3ba8473
* Initial Seed: https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_43_2_191_4.txt
* Seed SHA256: fafcb214f23551236fa20451527892d1cf3f9a6ffc23151b7da1596beedc6da8
* Derivation: Column extension (+3 columns at fixed N=43) via t2_cdts (freeze=1, 28.75s, 1,097,623 iterations).
4. CA_44_2_291_4.txt
* Output SHA256: fdbd5eb31813dcc4c1951490fdda897dfd4b2f3d200188b641f85f5fcc56ce31
* Initial Seed: https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_44_2_287_4.txt
* Seed SHA256: 5c2213600a3abd444132c1d4714c4c0b363b06196540dee6d9a59a8437b6a8dd
* Derivation: Column extension (+4 columns at fixed N=44) via t2_cdts (freeze=1, 11.15s, 306,997 iterations).
5. CA_48_2_462_4.txt
* Output SHA256: 07d785195b4639bde8ca0da203d751053375ba6d44c4419ab135007e6d41abce
* Initial Seed: https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_48_2_444_4.txt
* Seed SHA256: f7c56b4831ec2ef555f10f3f210ed1e5a278231ddba980bcb848a316fa10026c
* Derivation: Column extension (+18 columns at fixed N=48) via t2_cdts (freeze=1, 44.3s).
6. CA_66_2_226_5.txt
* Output SHA256: d697ad3a7cba9ec56abcaaf188acdd85c6cda4ef4ae06c9e695928af46feecbd
* Initial Seed: https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_66_2_225_5.txt
* Seed SHA256: 10d1aecec41ff57aa3b56395f50b211c15fb600da2e89ba1166c510a864274a5
* Derivation: Column extension (+1 column at fixed N=66) via t2_cdts (freeze=0, 29.12s, 1,027,671 iterations).
7. CA_67_2_237_5.txt
* Output SHA256: 7713488577d8b59897313a3f7780adc5e220d977fbdad0953e0f44db737ac36f
* Initial Seed: https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_67_2_230_5.txt
* Seed SHA256: d39fca910f5be1483e3410168ff4798dd256104438f9959db2f9a06d8b6a6db1
* Derivation: Column extension (+7 columns at fixed N=67) via t2_cdts (freeze=1, 20.00s).
8. CA_66_2_26_6.txt
* Output SHA256: 28b78b2d03908621db3a13a19a6f8ae425bb7bfab0e4a2de4eb342f2ada9617e
* Initial Seed: https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_66_2_25_6.txt
* Seed SHA256: 5c55aea96b33cd8bc4014e9815447c52c38daf4478276f57daa8f618fc74e770
* Derivation: Column extension (+1 column at fixed N=66) via t2_cdts (freeze=0, 4.03s, 754,564 iterations).
9. CA_77_2_18_7.txt
* Output SHA256: 769e69bb279a7696680499a637359b037dccebe78bf9ff9b1952d9ae12de83b9
* Initial Seed: https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_77_2_17_7.txt
* Seed SHA256: 02f2d87b2f58ef8e995debb452d18cb68cadfab80257f7bd89e6b9c4712907a5
* Derivation: Column extension + row-deletion cascade via solver_t2.cpp CDTS (0.02s, 3,679 iterations).
10. CA_78_2_19_7.txt
* Output SHA256: 82a429c8a21331d22b5deae2dc50859d67eb685bc0c76c96fb89068e7d533e9c
* Initial Seed: Chained from CA_77_2_18_7.txt (SHA256 769e69bb279a7696680499a637359b037dccebe78bf9ff9b1952d9ae12de83b9), rooted at https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_77_2_17_7.txt (SHA256 02f2d87b2f58ef8e995debb452d18cb68cadfab80257f7bd89e6b9c4712907a5).
* Derivation: Row-addition (+1 row) and column-extension (+1 col) CDTS via solver_t2.cpp (1.72s, 364,623 iterations).
11. CA_100_2_73_7.txt
* Output SHA256: 3526acf9cd6537dec0758be1e340a111a0b04b29f134e06fde06eb5b656f2c92
* Initial Seed: https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_97_2_72_7.txt
* Seed SHA256: 4d4de4bbff34eb723e08324645ab881700a36556ea86b22e35578c0da87d2322
* Derivation: Row-addition (+3 rows) and column-extension (+1 col) CDTS via solver_t2.cpp (0.69s, 50,930 iterations).
12. CA_114_2_120_7.txt
* Output SHA256: f5588c9dd331e866cb1d6a89232e58cb449993fb52ecb9c7fecf38f7b83879cf
* Initial Seed: https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_112_2_119_7.txt
* Seed SHA256: b9dd3afd49039aac801fc296edbe89bea3aa6b999c5925937f1eb182195951ae
* Derivation: Row-addition (+2 rows) and column-extension (+1 col) CDTS via solver_t2.cpp (0.07s, 4,092 iterations).
13. CA_117_2_124_7.txt
* Output SHA256: 55d2d93bea7f8950998b84bead19c0c80b9ebf2bcb3a4777c121eb37673235d3
* Initial Seed: https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_115_2_123_7.txt
* Seed SHA256: e4d1cb300bb1a8a6ef7ba4efa384657315a76f3490c7ca36e37625f4366caabc
* Derivation: Row-addition (+2 rows) and column-extension (+1 col) CDTS via solver_t2.cpp (16.47s, 832,231 iterations).
14. CA_122_2_152_7.txt
* Output SHA256: a56e49679315345bcaf18ec9fec9d18ac283f6b29b62d2c4febb1567980d7fd5
* Initial Seed: https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_120_2_151_7.txt
* Seed SHA256: bc80fc0d7e4ae47345f7d347f0f930152294d1184bfff7ecf5abdda0522d9466
* Derivation: Row-addition (+2 rows) and column-extension (+1 col) CDTS via solver_t2.cpp (0.13s, 4,645 iterations).
15. CA_220_2_171_10.txt
* Output SHA256: 65346b016477b2a90f0eabd8e471a9baf38c97eb4d443d785a780b7776b735c6
* Initial Seed: https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/arrays/CA_220_2_170_10.txt
* Seed SHA256: a8c1e69f9cacbdadfdf8e9bd120ea67ab6aabb06d69fac92ffe1ca0e6b371673
* Derivation: Column extension (+1 column at fixed N=220) via ca2_blitz.cpp CDTS (18.28s, trial 1).