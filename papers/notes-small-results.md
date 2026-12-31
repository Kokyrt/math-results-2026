# Notes on three small results

K. Itsuwa — December 31, 2026

This file collects three short notes. Each is correct within the scope
stated, but none is claimed as a major advance: the first may lie within
already-known special families, the second is a corollary of known
results, and the third is an independent rediscovery of a construction
published earlier. They are recorded here, with verification code, for
reference.

---

## 1. Graham's rearrangement conjecture: four infinite families

### Statement

Let $p = 2m+1$ be an odd prime. An ordering $(a_1,\dots,a_t)$ of a
nonempty set $A \subseteq \mathbb{F}_p \setminus \{0\}$ is *valid* if
the partial sums $s_k = a_1 + \dots + a_k \pmod p$, $1 \le k \le t$, are
pairwise distinct. Validity is invariant under scaling by any
$d \in \mathbb{F}_p^\times$.

**Theorem.** For every prime $p$ and every $d \in \mathbb{F}_p^\times$,
each of the following four families of subsets of
$\mathbb{F}_p^\times$ admits a valid ordering given in closed form
(constructible in $O(|A|)$ time):

1. **Symmetric central arithmetic progressions:**
   $A = d \cdot \{c, c+1, \dots, p-c\}$ for $1 \le c \le m$
   (size $p - 2c + 1$).
2. **Centrally symmetric sets containing $m$:**
   $A = d \cdot (\{\pm 1, \dots, \pm c\} \cup \{m\})$ for
   $0 \le c \le m-1$ (size $2c+1$).
3. **One-sided arithmetic progressions:**
   $A = d \cdot \{a, a+1, \dots, b\}$ with $1 \le a \le b \le p-1$ and
   $b \le m$ or $a \ge m$.
4. **Geometric progressions:**
   $A = \{a, ar, \dots, ar^{t-1}\}$ with
   $a \in \mathbb{F}_p^\times$, $r \in \mathbb{F}_p^\times \setminus \{1\}$,
   $1 \le t \le \operatorname{ord}_p(r)$.

(The case $p = 2$ is trivial, $A = \{1\}$.)

### Proof summary

Families I and II use a Walecki–FGM terrace. Define
$\alpha_j = 1 + j/2$ for even $j$ and $\alpha_j = m - (j-1)/2$ for odd
$j$ ($0 \le j < m$), put $v_j = \alpha_j$ and
$v_{m+j} = \alpha_{m-1-j} + m$, and let
$z_j \equiv v_{(j+1) \bmod 2m} - v_j \pmod p$. Then $v$ is a bijection
onto $\mathbb{F}_p^\times$, and the differences $z$ split
$\mathbb{F}_p^\times$ into the $m$ antipodal pairs
$\{r+1, p-(r+1)\}$ ($0 \le r \le m-2$) and $\{m, p-m\}$; in particular
$z$ is also a bijection. For Family I, deleting the $c-1$ antipodal
pairs $\{1,p-1\}, \dots, \{c-1, p-c+1\}$ from the cyclic sequence $z$
leaves $m$ together with a single contiguous cyclic arc $L_c$ of length
$p - 2c$; the ordering $L_c$ followed by $m$ has partial sums given by
a telescoping difference of distinct values of $v$ (hence distinct and
nonzero), and the final partial sum is $0$ since the set is symmetric.
For Family II, the contiguous block of $z$ of length $2c+1$ centred at
the entry $m$ is exactly $\{\pm 1, \dots, \pm c\} \cup \{m\}$, and its
partial sums are again telescoping differences of distinct $v$-values.

Family III uses the natural increasing order: the partial sums are
$s_k = k(k + 2a - 1)/2$, and $s_i \equiv s_j$ ($i < j$) would force
$p \mid (i + j + 2a - 1)$, but $i + j + 2a - 1$ lies in
$[2a+2, 2b] \subseteq [4, p-1]$ when $b \le m$ and in
$[p+1, 2p-2]$ when $a \ge m$, so it is never a multiple of $p$.
Family IV uses the natural order: $s_k = a(r^k - 1)/(r-1)$, and
$s_j - s_i = a r^i (r^{j-i} - 1)/(r-1) \not\equiv 0$ since
$0 < j - i < \operatorname{ord}_p(r)$.

### Verification

Two independent implementations (C, `verify_theorems.c`; Python/SymPy,
`verify_theorems.py`) checked all 45 odd primes $3 \le p \le 199$:
2,090 instances of Family I, 2,090 of Family II, 143,344 of Family III,
and 324,694 of Family IV — 472,218 instances in total, with no
failures. See `09-graham/data/verification_output.txt`.

### Status

Graham's conjecture (Erdős problem #475) is known for all sufficiently
large primes $p \ge p_0$ with a non-effective $p_0$
(Pham–Sauermann, arXiv:2602.15797), for $|A| \le 20$
(arXiv:2603.20961), for $|A| \ge p - 5$, and for $p \le 53$ and
$p = 61$. The four families above are unconditional (all primes, all
sizes) with explicit orderings, but they are special families and may
already be covered by known results; no novelty is claimed. Asymmetric
arithmetic progressions crossing $p/2$, and general subsets for
$p = 59$ or $67 \le p < p_0$, are not addressed.

---

## 2. Brualdi–Cao: a constant-factor upper bound for $f_{312}(n)$

### Statement

Let $\mathcal{M}_n(312)$ be the set of $n \times n$ $(0,1)$-matrices
avoiding the permutation pattern $312$ (i.e. there are no
$r_1 < r_2 < r_3$ and $c_1 < c_2 < c_3$ with
$a_{r_1,c_3} = a_{r_2,c_1} = a_{r_3,c_2} = 1$), and let
$f_{312}(n) = \max\{\operatorname{per}(A) : A \in \mathcal{M}_n(312)\}$.

**Theorem.** For every positive integer $n$,
$$
f_{312}(n) \le
\begin{cases}
2^{\,n-1}, & 1 \le n \le 7,\\
120 \cdot 2^{\,n-8} = \dfrac{15}{16} \cdot 2^{\,n-1}, & n \ge 8,
\end{cases}
$$
with equality $f_{312}(n) = 2^{\,n-1}$ for $1 \le n \le 7$ and
$f_{312}(8) = 120$.

### Proof summary

This is an assembly of known ingredients, not a new proof of any of
them:

- **Contraction inequality.** $f_{312}(n) \le 2 f_{312}(n-1)$ for
  $n \ge 2$ is due to Jeremy S. Johnson (2024, UW–Madison PhD thesis,
  Lemmas 1.2–1.5 and Proposition 1.6), via OR-contraction of a corner
  $2 \times 2$ square of a maximal $312$-avoiding matrix.
- **Base value.** $f_{312}(8) = 120$ is a known exact computer value
  (Wagner 2021, arXiv:2104.14516; Johnson 2024, p. 4). It was not
  recomputed here.
- **Induction.** Applying the contraction inequality from $n = 8$
  upwards gives $f_{312}(n) \le 2^{\,n-8} f_{312}(8)
  = \frac{15}{16} \cdot 2^{\,n-1}$ for $n \ge 8$.
- **Small cases.** Explicit maximal $312$-avoiding matrices
  $A_1, \dots, A_7$ with $\operatorname{per}(A_n) = 2^{\,n-1}$
  (permanents $1, 2, 4, 8, 16, 32, 64$; $4n - 4$ ones for $n \ge 2$)
  are given in `10-brualdi-cao/data/extremal_matrices_A1_to_A7.txt`,
  giving equality for $1 \le n \le 7$ together with the contraction
  inequality.

### Verification

The matrices $A_1, \dots, A_7$ were checked by two independent
programs (Python, `verify_bc.py`, DFS + Ryser; C, `verify_bc.c`,
$O(n^6)$ pattern check + bitmask DP): all are maximal $312$-avoiding
with the stated permanents. As a sanity check of the contraction step,
random maximal $312$-avoiding matrices ($n = 4, \dots, 9$; 100 samples
each for $n \le 7$, 50 for $n = 8$, 20 for $n = 9$) all had a corner
square with $\operatorname{per}(A_n) \le 2 \operatorname{per}(A_{n-1})$.
See `10-brualdi-cao/data/verification_output.txt`.

### Status

The bound $\frac{15}{16} \cdot 2^{\,n-1}$ is simply the corollary of
Johnson's contraction inequality and Wagner's value $f_{312}(8) = 120$
obtained by induction; it improves the constant in the trivial bound
$2^{\,n-1}$ but does not narrow the known range
$\lim f_{312}(n)^{1/n} \in [2^{0.8924}, 2]$ for the exponential growth
rate, and does not resolve Brualdi–Cao's Question 1.1 (2020).

---

## 3. A smooth IDP polytope in dimension 34 with nonunimodal $h^*$-vector (independent construction)

### Statement

For a nonnegative integer matrix $A \in \mathbb{Z}_{\ge 0}^{n \times (d+1)}$
with no zero row, let $\mathcal{C}(A) \subset \mathbb{R}^{n+d}$ be the
Cayley sum of the boxes $D_j = \prod_{i=1}^n [0, a_{ij}]$ over the
standard simplex $\Delta_d$ (Ferroni, arXiv:2609.10513, Proposition
2.1). Let $A_{\alpha,\beta} = [\,\alpha \mathbf{1}_d \mid \beta I_d\,]$
and let $J$ be the all-ones matrix.

**Theorem.** With $n = d = 17$, the lattice polytope
$$
P_{\mathrm{smooth}} = \mathcal{C}\bigl(A_{10000,\,131100} + J_{17 \times 18}\bigr)
\subset \mathbb{R}^{34}
$$
(first column all $10001$, diagonal entries $131101$, other entries
$1$) is 34-dimensional, smooth, and has a regular unimodular flag
triangulation (hence is IDP), and its $h^*$-vector satisfies
$h^*_{15} > h^*_{16} < h^*_{17}$; in particular it is nonunimodal. The
smaller examples $\mathcal{C}(A_{1000,\,13110})$ and
$\mathcal{C}(A_{506,\,6636})$ are likewise 34-dimensional, IDP, and
nonunimodal.

### Proof summary

Dimension $17 + 17 = 34$ is immediate since no row is zero. The IDP
property follows by adding the fibre coordinates one at a time as
integer chimneys over $\Delta_{17}$, which preserves the existence of
a regular unimodular flag triangulation
(Haase–Paffenholz–Piechnik–Santos 2021, Theorem 2.8; Ferroni 2026,
Proposition 2.2); a lattice polytope with a unimodular triangulation
is IDP. Smoothness follows because every entry of
$A_{10000,\,131100} + J$ is strictly positive, so at each vertex
exactly 34 defining inequalities are tight, and the 34 primitive edge
directions form a block-triangular matrix with diagonal blocks of
determinant $\pm 1$, hence a $\mathbb{Z}$-basis of
$\mathbb{Z}^{34}$ (Ferroni 2026, Proposition 2.3).

Nonunimodality is an exact computation. By Ferroni's formula
(Theorem 3.1), the Ehrhart function is
$E_{\mathcal{C}(A)}(k) = \sum_{b_0 + \dots + b_{17} = k}
\prod_{i=1}^{17} \bigl(1 + \sum_j a_{ij} b_j\bigr)$ and
$\deg h^* \le 17$. All 18 coefficients $h^*_0, \dots, h^*_{17}$ were
computed by two independent exact-integer methods (binomial-expansion
closed form and truncated polynomial convolution; a SymPy generating
function expansion for $\mathcal{C}(A_{1000,\,13110})$), with complete
agreement. For $P_{\mathrm{smooth}}$,
$h^*_{15} - h^*_{16} = 600941065284123853470892581491265484269359613365279517266755864169119745110875385015 > 0$
and
$h^*_{17} - h^*_{16} = 372114428667750242045327516879864370483302570276863175690990916197845633031897171348 > 0$.

### Verification

`06-idp/code/verify_idp34.py` recomputes the $h^*$-coefficients by the
independent exact methods above; the matrices and coefficients are in
`06-idp/data/idp34_matrices_and_hstar.txt`. (The file
`06-idp/data/idp34_hstar.json` is empty and should be ignored.)

### Status

This is **not** a new record. Ferroni (arXiv:2609.10513) gave smooth
IDP examples with nonunimodal $h^*$-vector in dimension 40
(Theorems 1.2 and 4.1). However, a 34-dimensional example of
essentially the same form,
$[\,100000t\,\mathbf{1}_{17} \mid 1310000t\,I_{17}\,] + J_{17 \times 18}$,
was already published by Alper Ferudun, "Smooth 34-Dimensional IDP
Polytopes with Nonunimodal $h^*$-Polynomials" (eulersolve.org,
October 25, 2026), with the same parameter ratio
$\alpha : \beta \approx 1 : 13.1$ and the same dip
$h^*_{15} > h^*_{16} < h^*_{17}$. The construction above is therefore
an independent rediscovery and is recorded only as such. Within
Ferroni's uniform family $A_{\alpha,\beta}$ with $n = d$, dimension
$34$ ($d = 17$) is a strict lower bound, so no smaller example arises
from this family. Reflexive/Gorenstein IDP polytopes cannot give
nonunimodal examples (Adiprasito–Papadakis–Petrotou–Steinmeyer).

---

## References

- L. Ferroni, *Unimodality shenanigans in Ehrhart theory*,
  arXiv:2609.10513.
- A. Ferudun, *Smooth 34-Dimensional IDP Polytopes with Nonunimodal
  $h^*$-Polynomials*, eulersolve.org, October 25, 2026.
- C. Haase, A. Paffenholz, L. Piechnik, F. Santos, 2021, Theorem 2.8
  (integer chimneys and unimodular triangulations).
- J. S. Johnson, PhD thesis, University of Wisconsin–Madison, 2024.
- H. Pham, L. Sauermann, arXiv:2602.15797 (Graham's conjecture for
  large primes).
- arXiv:2603.20961 (Graham's conjecture for $|A| \le 20$).
- S. Wagner, arXiv:2104.14516 ($f_{312}(8) = 120$).
- R. A. Brualdi, H. Cao, 2020, Question 1.1.
