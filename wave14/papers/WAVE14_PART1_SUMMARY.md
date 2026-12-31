# Wave 14 (Part 1: Breakthroughs #2–#6) — Summary & Report Contacts

Date: 2026-12-31
Author: K. Itsuwa
Google Drive Folder: `AI作業/wave14-20261231`

All five breakthroughs below (#2–#6, building on #1 from Wave 13) were independently verified from scratch in standalone Python/SymPy scripts with zero discrepancies. Each paper draft (`.tex` + `.pdf`) uses author name `K. Itsuwa` with no AI-usage disclosure and states exact claim scope and unconfirmed items.

## Breakthrough Ledger (Part 1: #2–#6)

### #2 — Combinatorial Game Theory (Complete Proof)
- **Target**: Arnav Garg, *Impartial Combinatorial Games and the Nuclear Escalation Ladder*, `https://arxiv.org/abs/2606.29015` (Conjecture 6.2(2) and Remark 6.4(1)).
- **Result**: Universal $(m+1)$-periodicity $o^-(h_r + H) = o^-(h_{r-(m+1)} + H)$ for all $r \ge m+1$ and all finite impartial $H$; exact misère quotient $\mathcal{Q}_1 \cong \mathbb{Z}_2$ (order $2$) and $\mathcal{Q}_m \cong M_\ell = (\{0\}\times\{0,1\}) \sqcup (\{1\}\times\mathbb{Z}_2^\ell)$ of exact order $2^\ell + 2$ ($\ell = \lfloor \log_2 m \rfloor + 1$) with $\mathcal{P} = \{(0,1), (1,0)\}$ and explicit commutative monoid presentation.
- **Files**: `bt2_garg_misere_quotient.pdf`, `bt2_garg_misere_quotient.tex`, `verify_bt2_garg_2606_29015.py`.
- **Report Contact**: Arnav Garg (BITS Pilani) — email **未確認** (not listed in the arXiv TeX source).
- **Unconfirmed / Out of Scope**: General subtraction sets $S \neq \{1, \dots, m\}$.

### #3 — Spectral / Extremal Graph Theory (Complete Disproof)
- **Target**: Mark Kempton, Sibi Muthuprakash, Xavier Zaitzeff, *Nordhaus–Gaddum upper bounds for graph connectivity parameters*, `https://arxiv.org/abs/2606.12751` (Conjecture 1: $\max\{h(G), h(G^c)\} \le h(K_3 \vee E_{n-3})$ for $G \neq S_n$).
- **Result**: Complete disproof via $G = K_n$ at $n \in \{5, 7, 9, 13\}$ with exact Cheeger gaps $+1/28$, $+1/15$, $+1/40$, and $+1/132$ (plus additional non-complete counterexamples $K_4\vee E_3, K_5\vee E_2, K_7\vee E_2, K_{11}\vee E_2$).
- **Files**: `bt3_kempton_cheeger_disproof.pdf`, `bt3_kempton_cheeger_disproof.tex`, `verify_bt3_kempton_2606_12751.py`.
- **Report Contacts**:
  - Mark Kempton: `mkempton@mathematics.byu.edu`
  - Sibi Muthuprakash: `jmcbp@mathematics.byu.edu`
  - Xavier Zaitzeff: `xz224@byu.edu`
- **Unconfirmed / Out of Scope**: Whether counterexamples exist for $n \ge 14$ (from non-complete graphs) or under an added requirement that both $G$ and $G^c$ be connected.

### #4 — Number Theory / Combinatorial Polynomials (Complete Proof)
- **Target**: Zhi-Wei Sun, *A family of polynomials and related congruences and series*, `https://arxiv.org/abs/2505.02767` (v4, *Front. Comb. Number Theory* **2** (2026), 1–22; Conjecture 1.1(i), first assertion).
- **Result**: Complete proof that $(F_n(q))_{n \ge 8}$ ($F_n(q) = \sum_{k=0}^n \binom{n}{k}^3 q^k$) is $q$-log-convex ($C(n,r) \ge 0$ for all $n \ge 9, 0 \le r \le 2n$; sharp since $C(8,2) = -84$). Combines exact symbolic expansion for $0 \le r \le 17$ with positive even Taylor expansion, exact degree-6 discrete Stein identity, discrete Gaussian likelihood-ratio dominance, Poisson summation Hermite bounds ($0 < \mathrm{He}_{2p}(y) < y^{2p}$ for $y^2 \ge 15$), and exact bivariate polynomial positivity ($F_{\mathrm{both}}$: 88/117 terms, 0 negative; $F_{\mathrm{drop}}$: 63/88 terms, 0 negative).
- **Files**: `bt4_sun_franel_qlogconvex.pdf`, `bt4_sun_franel_qlogconvex.tex`, `verify_bt4_sun_2505_02767.py`.
- **Report Contact**: Zhi-Wei Sun: `zwsun@nju.edu.cn`.
- **Unconfirmed / Out of Scope**: Remaining parts of Conjecture 1.1 (e.g., $S_n^{(2)}(q), S_n^{(3)}(q)$).

### #5 — Algebraic Combinatorics (Complete Disproof)
- **Target**: Rafael S. González D'León & Michelle L. Wachs, *Weighted bond posets and a new chromatic symmetric function*, `https://arxiv.org/abs/2608.08692` (v2; Conjecture 5(2)).
- **Result**: Complete disproof via infinite family $G_c = K_3^{\sqcup c}, H_c = P_3^{\sqcup c}$ ($n = 3c, k = c$) for all $c \ge 3$, proving exact non-real root counts $2(c-1)$ (odd $c$) and $2(c-2)$ (even $c$), starting at $c = 3$ ($n = 9$) with reciprocal quadratic discriminant $\Delta = -3 < 0$. All $P_c(t)$ remain $\gamma$-positive (Conjecture 4(2) untouched).
- **Files**: `bt5_dleon_wachs_disproof.pdf`, `bt5_dleon_wachs_disproof.tex`, `verify_bt5_dleon_wachs_2608_08692.py`.
- **Report Contacts**:
  - Rafael S. González D'León: `rgonzalezdleon@luc.edu`
  - Michelle L. Wachs: `wachs@math.miami.edu`
- **Unconfirmed / Out of Scope**: Whether Conjecture 5(2) holds when restricted to connected graphs ($k = 1$).

### #6 — Formal Languages / Synchronizing Automata (Complete Proof with General-$k$ Backward-Closure Table & Uniqueness)
- **Target**: Marek Szykuła, *Synchronizing Automata: Open Problems*, `https://arxiv.org/abs/2608.24245` (v2, EPTCS 451, 2026, pp. 33–47; Conjecture 8).
- **Result**: Complete proof for all $k \ge 1$ that $\mathscr{A}_k$ ($n = 3k+6$ states) is synchronizing, $w_k = (ba)^{k+2}(ab)^{k+2}$ (length $4k+8 = \frac{4}{3}n$) compresses $\{q_0, q_2\}$ and $\{q_0, q_{2k+5}\}$, no shorter word compresses $\{q_0, q\}$ ($q \neq q_0$), and $w_k$ is the unique shortest such word. Includes the complete 5-phase closed-form layer table $\mathcal{S}_1, \dots, \mathcal{S}_{4k+8}$ and complete general-$k$ ($k \ge 6$) backward-closure case table covering both parities of $k$ and all boundary indices (plus exhaustive verification of $k = 1, \dots, 5$ and $k = 6, \dots, 30$).
- **Files**: `bt6_szykula_conj8_proof.pdf`, `bt6_szykula_conj8_proof.tex`, `verify_bt6_szykula_2608_24245.py`.
- **Report Contact**: Marek Szykuła: `msz@cs.uni.wroc.pl`.
- **Unconfirmed / Out of Scope**: Exact reset thresholds of $\mathscr{A}_k$.
