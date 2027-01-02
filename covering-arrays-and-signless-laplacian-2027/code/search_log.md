Covering Array Search Log (2027-01-02)
* Author: K. Itsuwa
* Baseline: chrispbsmolen/ca-tools (main, commits 8f41bd0 / 10d08b5, 2027-01-01). Open PR check: only PR #546 (v in {7, 11, 13, 17, 19}, t in {4, 5, 6}), zero overlap with tested targets.
* Exclusion Set: All 22 previously published K. Itsuwa t=2 records on coveringarraytools.org were strictly excluded from targeting and dominance.
* Hardware: Local CPU only (C/C++ -O3 AVX2 solvers).
1. Winning Runs (15 Strict World Records)
Target (t, k, v)
	Current Best N
	Achieved N
	Method & Configuration
	Iterations / Wall Time
	Outcome
	(3, 16, 6)
	505
	503
	t3_fast CDTS (plat=400k), 2-stage row deletion (505->504->503)
	361,912 (8.77s) + 1,667,792 (49.65s)
	WIN (-2)
	(3, 19, 6)
	546
	544
	t3_fast CDTS (plat=400k), 2-stage row deletion (546->545->544)
	257,315 (6.14s) + 1,893,968 (44.01s)
	WIN (-2)
	(2, 194, 4)
	44
	43
	t2_cdts col-ext (freeze=1) from CA(43;2,191,4)
	1,097,623 iters (28.75s)
	WIN (-1)
	(2, 291, 4)
	46
	44
	t2_cdts col-ext (freeze=1) from CA(44;2,287,4)
	306,997 iters (11.15s)
	WIN (-2)
	(2, 462, 4)
	49
	48
	t2_cdts col-ext (freeze=1) from CA(48;2,444,4)
	44.3s
	WIN (-1)
	(2, 226, 5)
	67
	66
	t2_cdts col-ext (freeze=0) from CA(66;2,225,5)
	1,027,671 iters (29.12s)
	WIN (-1)
	(2, 237, 5)
	68
	67
	t2_cdts col-ext (freeze=1) from CA(67;2,230,5)
	20.00s
	WIN (-1)
	(2, 26, 6)
	67
	66
	t2_cdts col-ext (freeze=0) from CA(66;2,25,6)
	754,564 iters (4.03s)
	WIN (-1)
	(2, 18, 7)
	81
	77
	solver_t2.cpp col-ext + row-del cascade from CA(77;2,17,7)
	3,679 iters (0.02s)
	WIN (-4)
	(2, 19, 7)
	81
	78
	solver_t2.cpp chained col-ext from CA(77;2,18,7)
	364,623 iters (1.72s)
	WIN (-3)
	(2, 73, 7)
	102
	100
	solver_t2.cpp row-add + col-ext from CA(97;2,72,7)
	50,930 iters (0.69s)
	WIN (-2)
	(2, 120, 7)
	115
	114
	solver_t2.cpp row-add + col-ext from CA(112;2,119,7)
	4,092 iters (0.07s)
	WIN (-1)
	(2, 124, 7)
	118
	117
	solver_t2.cpp row-add + col-ext from CA(115;2,123,7)
	832,231 iters (16.47s)
	WIN (-1)
	(2, 152, 7)
	123
	122
	solver_t2.cpp row-add + col-ext from CA(120;2,151,7)
	4,645 iters (0.13s)
	WIN (-1)
	(2, 171, 10)
	222
	220
	ca2_blitz.cpp col-ext from CA(220;2,170,10)
	Trial 1 (18.28s)
	WIN (-2)
	2. Non-Winning & Near-Miss Exploratory Runs
Strength t=4
Target (t, k, v)
	Target N (Prev)
	Method
	Best Uncovered (u) / Effort
	Outcome
	(4, 6..9, 3)
	N-1
	Group-orbit + CDTS
	u=3..22 (~1.48B iters total)
	No improvement
	(4, 10..12, 3)
	N-1
	CDTS row-deletion
	u=15..66
	No improvement
	(4, 15, 16, 18, 3)
	N-1
	CDTS row-deletion
	u=24..52
	No improvement
	(4, 7, 4), (4, 9, 4), (4, 7, 5)
	N-1
	CDTS row-deletion
	u=13..42
	No improvement
	(4, 21, 2)
	41 (42)
	CDTS row-deletion
	u=144
	No improvement
	(4, 22, 2)
	43 (44)
	CDTS row-deletion
	u=170
	No improvement
	(4, 25, 2)
	49 (50)
	CDTS row-deletion
	u=16 / 202,400
	No improvement
	(4, 18, 4)
	575 (576)
	CDTS row-deletion
	u=58
	No improvement
	(4, 19, 4)
	<748 (748)
	Column extension
	Reached N=846
	No improvement
	Strength t=3
Target (t, k, v)
	Target N (Prev)
	Method
	Best Uncovered (u) / Effort
	Outcome
	(3, 16, 20, 21, 45, 49, 3)
	N-1
	Cyclic-seed CDTS
	u=104..175 (95.3M iters)
	No improvement
	(3, 11, 4)
	107 (108)
	t3_fast CDTS + sniper
	u=1 (twice), u=2 sniper
	Near-miss (u=1)
	(3, 12, 4)
	113 (114)
	t3_fast CDTS
	u=5
	No improvement
	(3, 13, 4)
	116 (117)
	t3_fast CDTS
	u=4
	No improvement
	(3, 10, 21, 33, 34, 4)
	N-1
	t3_fast CDTS
	u=8..150
	No improvement
	(3, 25, 5)
	248 (249)
	t3_fast CDTS (unfrozen)
	u=4 / 287,500
	Near-miss
	(3, 11, 5), (3, 13, 5)
	N-1
	t3_fast CDTS
	u=4
	No improvement
	(3, 7, 6), (3, 17, 6), (3, 20, 6)
	N-1
	t3_fast CDTS
	u=7, 37, 11
	No improvement
	(3, 11..13, 7)
	N-1
	t3_fast CDTS
	u=4, 13, 7
	No improvement
	(3, 18, 8)
	N-1
	t3_fast CDTS
	u=72
	No improvement
	Strength t=2
Target (t, k, v)
	Target N (Prev)
	Method
	Best Uncovered (u) / Effort
	Outcome
	(2, 222, 5)
	65 (66)
	t2_cdts (after 'NA' wildcard sanitize on CA_65_2_221_5.txt)
	u=1
	Near-miss (u=1)
	(2, 73, 7)
	99 (102)
	solver_t2.cpp
	u=2
	Near-miss (N=100 won)
	(2, 161, 8)
	146 (147)
	t2_cdts
	u=4
	No improvement
	(2, 29, 9), (2, 30, 9)
	N-1
	t2_cdts
	u=4, u=5
	No improvement
	(2, 101, 9)
	159 (160)
	t2_cdts
	u=2
	Near-miss
	(2, 13..16, 10)
	N-1
	t2_cdts
	u=7..55
	No improvement
	(2, 97, 3)
	21 (22)
	ca2_blitz
	u=3 (10s/25s)
	No improvement
	(2, 100, 9), (2, 111, 9)
	155, 171
	ca2_blitz
	u=11 (12s), u=5 (30s)
	No improvement
	(2, 171, 10)
	219 (222)
	ca2_blitz row-del from N=220
	u=343 (25s)
	No improvement (N=220 kept)
	(2, 172, 10)
	222..224
	ca2_blitz cascade
	u=5..11 (25s–30s)
	No improvement
	3. Diagnostic Findings
* Pure group-orbit t=4 and cyclic $\mathbb{Z}_k$ t=3 seeds exhibited steep 1-cell energy barriers under local search.
* Chateauneuf-Kreher partial-doubling t=3 seeds responded cleanly to long-plateau CDTS (plat=400k), allowing multi-row reductions (-2 rows each on k=16 and k=19 at v=6).
* On t=2, step-up cliffs in ca_table.csv were consistently exploitable by extending the preceding optimal array (freeze=1 for large k, freeze=0 or row-add + col-ext for tighter cliffs).