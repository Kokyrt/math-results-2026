# Improved upper bounds for R_4^{-1}(k), k = 7, 8, 9, 10 (B_4-sets)

<!-- Draft report. Intended either as a comment related to OEIS A365300
     or as a note to Kevin O'Bryant. Not yet sent/posted.
     For OEIS use, reformat the witness sets in OEIS comment style and
     check the current A365300 entry first (it lists the greedy sequence). -->

I would like to report explicit $B_4$-sets improving the upper bounds for $R_4^{-1}(k)$ — the smallest $n$ such that a $B_4$-set of size $k$ fits in $[1,n]$, in the notation of O'Bryant, "Constructing Thick $B_h$-Sets", *J. Integer Seq.* **27** (2024), Art. 24.1.2 ([arXiv:2308.12406](https://arxiv.org/abs/2308.12406)), Table 3 — for $k = 7, 8, 9, 10$.

**Results.** Writing $D_4(k)$ for the smallest diameter, so that $R_4^{-1}(k) \le D_4(k) + 1$:

| $k$ | previous best $R_4^{-1}(k) \le$ (O'Bryant 2024, Table 3) | new bound | witness $A_k$ (diameter $D_4(k)$) |
|---|---|---|---|
| 7 | 369 | **220** | {0, 8, 14, 129, 158, 214, 219} (diam. 219) |
| 8 | 693 | **490** | {0, 2, 9, 175, 386, 403, 452, 489} (diam. 489) |
| 9 | 1290 | **1028** | {0, 4, 5, 215, 277, 398, 958, 977, 1027} (diam. 1027) |
| 10 | 2345 | **2066** | {0, 81, 270, 599, 1477, 1722, 1740, 1913, 2052, 2065} (diam. 2065) |

Each $A_k$ is a $B_4$-set: all $\binom{k+3}{4}$ four-term sums $a_1+a_2+a_3+a_4$ ($a_i \in A_k$, repetitions allowed) are distinct — 210, 330, 495 and 715 distinct sums respectively, with zero collisions. Translating by 1 gives $B_4$-sets in $[1, 220]$, $[1, 490]$, $[1, 1028]$ and $[1, 2066]$.

**Method.** The sets were found by parallel simulated annealing on the diameter, with a penalty for collisions among four-term sums. The search code is available with the data; the witnesses above are self-contained and need no trust in the search.

**Verification.** Checking a witness is elementary: enumerate all four-term sums with repetitions and confirm they are pairwise distinct. This has been done with two independent implementations (exact-integer Python and C with `int64` sorting), both reporting zero collisions for all four sets; the scripts are included with the data.

**Caveats.** These are constructive upper bounds only; optimality (minimality of the diameters) is not claimed. I have not found smaller diameters in the published literature — O'Bryant notes that computations of minimal diameters for $h > 3$ are not known to him — but I cannot rule out unpublished or unindexed tables of $B_4$ diameters.

**Data.** Witness sets, verification scripts and search code: https://github.com/Kokyrt/math-results-2026.

— K. Itsuwa, 31 December 2026
