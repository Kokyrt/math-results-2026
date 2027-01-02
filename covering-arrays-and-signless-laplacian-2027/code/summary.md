Covering Array Search Summary (2027-01-02)
* Author: K. Itsuwa
* Target Repository Baseline: chrispbsmolen/ca-tools (main, commits 8f41bd0 / 10d08b5, 2027-01-01) and coveringarraytools.org
* Verification: All 15 arrays independently verified with both official ca_verify.c (SHA256 c6bb97b7c946ceddf84a439f1cd84713bf98bf0d93b3b58abc87bc78a0e51c37) and ca_verify.py (exhaustive t-tuple check across all C(k, t) column subsets).
* Non-Dominance Audit: All 15 records are mutually strictly Pareto non-dominated and disjoint from / non-dominating with all 22 previously published K. Itsuwa records on coveringarraytools.org.
* Compute Environment: Local CPU only.
New Strict World Records (15 Total: 2 at t=3, 13 at t=2)
#
	Array
	Strength (t)
	Prev Best N
	Improvement
	Column Sets
	Tuples/Set
	Method Summary
	1
	CA(503; 3, 16, 6)
	3
	505
	-2 rows
	560
	216
	Long-plateau CDTS (t3_fast) two-step row deletion (505 -> 504 -> 503)
	2
	CA(544; 3, 19, 6)
	3
	546
	-2 rows
	969
	216
	Long-plateau CDTS (t3_fast) two-step row deletion (546 -> 545 -> 544; also dominates (3,18,6) prev N=564)
	3
	CA(43; 2, 194, 4)
	2
	44
	-1 row
	18,721
	16
	Column-extension CDTS (freeze=1, +3 cols over k=191 at N=43)
	4
	CA(44; 2, 291, 4)
	2
	46
	-2 rows
	42,195
	16
	Column-extension CDTS (freeze=1, +4 cols over k=287 at N=44)
	5
	CA(48; 2, 462, 4)
	2
	49
	-1 row
	106,491
	16
	Column-extension CDTS (freeze=1, +18 cols over k=444 at N=48)
	6
	CA(66; 2, 226, 5)
	2
	67
	-1 row
	25,425
	25
	Column-extension CDTS (freeze=0, +1 col over k=225 at N=66)
	7
	CA(67; 2, 237, 5)
	2
	68
	-1 row
	27,966
	25
	Column-extension CDTS (freeze=1, +7 cols over k=230 at N=67)
	8
	CA(66; 2, 26, 6)
	2
	67
	-1 row
	325
	36
	Column-extension CDTS (freeze=0, +1 col over k=25 at N=66)
	9
	CA(77; 2, 18, 7)
	2
	81
	-4 rows
	153
	49
	Column-extension + row-deletion cascade CDTS (+1 col over k=17 at N=77)
	10
	CA(78; 2, 19, 7)
	2
	81
	-3 rows
	171
	49
	Chained column-extension CDTS from CA(77; 2, 18, 7) (+1 row, +1 col)
	11
	CA(100; 2, 73, 7)
	2
	102
	-2 rows
	2,628
	49
	Row-addition + column-extension CDTS from CA(97; 2, 72, 7) (+3 rows, +1 col)
	12
	CA(114; 2, 120, 7)
	2
	115
	-1 row
	7,140
	49
	Row-addition + column-extension CDTS from CA(112; 2, 119, 7) (+2 rows, +1 col)
	13
	CA(117; 2, 124, 7)
	2
	118
	-1 row
	7,626
	49
	Row-addition + column-extension CDTS from CA(115; 2, 123, 7) (+2 rows, +1 col)
	14
	CA(122; 2, 152, 7)
	2
	123
	-1 row
	11,476
	49
	Row-addition + column-extension CDTS from CA(120; 2, 151, 7) (+2 rows, +1 col)
	15
	CA(220; 2, 171, 10)
	2
	222
	-2 rows
	14,535
	100
	Column-extension CDTS (ca2_blitz, +1 col over k=170 at N=220)
	Key Methodological Notes
1. Strength t=3 Row-Deletion (t3_fast): Direct row deletion on Chateauneuf-Kreher partial-doubling seeds (CA(505; 3, 16, 6) and CA(546; 3, 19, 6)) using Conflict-Driven Tabu Search (CDTS) with extended plateau budgets (plat=400,000) successfully reduced each array by 2 rows (505 -> 504 -> 503 and 546 -> 545 -> 544).
2. Strength t=2 Step-Up Cliff Column Extension: Targeting step-up cliffs in ca_table.csv where CAN(2, k, v) jumps sharply over CAN(2, k-1, v), initializing from the preceding k-1 (or k-c) optimal array with either frozen seed columns (freeze=1) or full-matrix relaxation (freeze=0) plus incremental row-deletion cascades yielded 13 strict improvements across v in {4, 5, 6, 7, 10}, including a 4-row reduction at (2, 18, 7) and a 3-row reduction at (2, 19, 7).