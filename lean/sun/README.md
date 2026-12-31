# Lean 4 (Mathlib) Formalization: Sun Franel Supercongruences

論文 `sun-franel-supercongruences-v3.tex`（*Two supercongruences for Franel numbers: a proof of a conjecture of Zhi-Wei Sun*, K. Itsuwa）の段階的 Lean 4 / Mathlib（`v4.14.0`）形式化プロジェクトです。

## コンパイル環境に関する申告

本コードを作成した環境には Lean 4 / `lake` がインストールされていないため、**コンパイル確認は未実施**です。手元環境で `lake build` を実行し、エラーログを返していただければ修正します。

### コンパイル時にエラーが出やすい箇所（自己申告）
1. **`SunFranel/Basic.lean`**:
   - `Rat.add_den_dvd` / `Rat.mul_den_dvd` / `Rat.den_dvd` / `Rat.divInt_eq_div` の正確な補題名・引数順（Mathlib `v4.14.0` の `Mathlib.Data.Rat.Defs` / `Mathlib.Data.Rat.Lemmas`）。
   - `bernoulli_two` の名前（`Mathlib.NumberTheory.Bernoulli` で `bernoulli_two` または `norm_num [bernoulli]` による展開が必要な可能性）。
   - `Icc 1 (5 - 1) = {1, 2, 3, 4}` の `decide` および `sum_insert` の簡約。
2. **`SunFranel/StrehlFranel.lean`**:
   - `Finset.Nat.sum_antidiagonal_eq_sum_range_succ` の名前・import（`Mathlib.Data.Nat.Choose.Sum` または `Mathlib.Algebra.BigOperators.NatAntidiagonal`）。
   - `sum_range_reflect` のシグネチャ（`Finset.sum_range_reflect` の引数の向き）。
   - `sum_nbij'` の引数順（5引数の順序がバージョンにより微妙に異なる場合あり）。
3. **`SunFranel/PartialFractions.lean`**:
   - `Multiset.le_iff_subset` の正確な補題名（`Multiset.le_iff_subset` vs `Multiset.Nodup.le_iff_subset`）。
   - `mul_prod_erase` の名前（`Finset.mul_prod_erase`）。
4. **`SunFranel/HarmonicCongruences.lean`**:
   - `Odd.neg_one_pow` および `Nat.not_even_iff_odd` の名前（`Mathlib.Data.Nat.Parity`）。

## 論文との対応表

| 論文の定義・命題 | Lean ファイル | Lean 宣言名 | 状態 |
| :--- | :--- | :--- | :--- |
| $f_n = \sum_{k=0}^n \binom{n}{k}^3$ | `Basic.lean` | `franel` | 定義済 |
| $H_n^{(r)}, H_n$ | `Basic.lean` | `harmonicPow`, `harmonic` | 定義済 |
| $S_1(p), S_2(p)$ | `Basic.lean` | `franelSum`, `S1`, `S2` | 定義済 |
| $\mathbb{Z}_p$ における $\bmod\,p^k$ 合同 | `Basic.lean` | `RatModEq`, `IsPIntegral` | 定義＋基本性質証明済（**sorry なし**） |
| Theorem 1.1（$p=5$ 直接確認） | `Basic.lean` | `sun_congruence_1_five`, `sun_congruence_2_five` | **完全証明済（sorry なし）** |
| Lemma 2.1（Strehl–Franel 恒等式） | `StrehlFranel.lean` | `macmahon_identity`, `strehl_termwise`, `strehl_franel` | **完全証明済（sorry なし）** |
| Eq. (2.1)（和の順序交換） | `StrehlFranel.lean` | `franelSum_swap` | **完全証明済（sorry なし）** |
| Lemma 2.2（$F_k(x), I_1(k), I_2(k)$） | `PartialFractions.lean` | `F_k_poly_identity`, `F_k_eq_prod`, `I_1_eq_zero`, `I_2_eq` | `F_k_eq_prod`, `I_1_eq_zero` は多項式恒等式から証明済；多項式恒等式と `I_2_eq` に `sorry` |
| Eq. (2.3)（テール分離）と $S_1=T_0+T_1$ | `PartialFractions.lean` | `franelSum_tail_split`, `S1_eq_T0_add_T1` | 未証明補題（`sorry`） |
| Lemma 5.1（$R_m(t)$ 部分分数展開・$\sum c_a=0$） | `PartialFractions.lean` | `R_m_partial_fraction`, `sum_c_coeff_eq_zero` | 未証明補題（`sorry`） |
| Lemma 5.2（$A(m), B(m)$ と厳密相殺） | `PartialFractions.lean` | `A_sum_one`, `B_sum_one`, `A_sum_eval`, `B_sum_eval`, `A_sub_B_eq` | $m=1$ と相殺 `A_sub_B_eq` は証明済；一般 $m$ の評価2本は `sorry` |
| Eq. (3.2)（Glaisher / Z.-H. Sun / Sun–Tauraso 4本） | `HarmonicCongruences.lean` | `glaisher_H_sq`, `sun_H_half_sq`, `sun_H_half_cube`, `sun_tauraso_s1` | Mathlib 未収録のため**公理化せず**未証明補題（`sorry`） |
| Section 3（$s_2, s_3, s_4$ 導出） | `HarmonicCongruences.lean` | `s4_eq_two_mul_s1_add_s2`, `s2_cong`, `s4_cong`, `s3_cong`, `s4_sub_two_s3_cong` | `s4_eq_two_mul_s1_add_s2` は**完全証明済**；`s4_cong`, `s4_sub_two_s3_cong` は導出済 |
| Eq. (3.1), (3.3)（$T_0 \bmod p^3$） | `Main.lean` | `T0_expansion`, `T0_cong` | `T0_cong` は導出済；`T0_expansion` に `sorry` |
| Section 4（Eq. (1.2), $p > 5$） | `Main.lean` | `S2_reduction`, `S2_cong_gt_five` | `S2_cong_gt_five` は導出済；`S2_reduction` に `sorry` |
| Section 5（Eq. (5.2), (5.3), $T_1 \bmod p^3$, Eq. (1.1), $p > 5$） | `Main.lean` | `T1_div_p_sq_cong`, `R_m_sum_cong_A_sub_B`, `T1_div_p_sq_eval`, `T1_cong`, `S1_cong_gt_five` | `T1_cong`, `S1_cong_gt_five` は導出済；上流3本に `sorry` |
| **Theorem 1.1（全素数 $p>3$）** | `Main.lean` | `sun_congruence_1`, `sun_congruence_2` | $p=5$ は完全証明済、$p>5$ は下記 `sorry` 補題群に依存 |

## `sorry` なしで完結している部分（外部仮定ゼロ）

- `Basic.lean` 全体（`RatModEq` の反射・対称・推移・加減乗・$p$ 倍・$p$ 除算、および $p=5$ の2本の超合同式 `sun_congruence_1_five`, `sun_congruence_2_five`）
- `StrehlFranel.lean` 全体（`choose_mul_symm`, `chu_vandermonde_symm`, `macmahon_identity`, `strehl_termwise`, `strehl_franel`, `franelSum_swap`）
- `PartialFractions.lean` の `poly_eq_of_natDegree_lt_card_of_eval_eq`, `A_sum_one`, `B_sum_one`
- `HarmonicCongruences.lean` の `s4_eq_two_mul_s1_add_s2`

## `sorry` 一覧と理由（全22箇所・公理 `axiom` は不使用）

### A. Mathlib 未収録の古典的調和数合同式（4箇所）
1. `HarmonicCongruences.lean`: `glaisher_H_sq` — $H_{p-1}^{(2)} \equiv \frac{2}{3} p B_{p-3} \pmod{p^2}$（Z.-H. Sun 2000, Cor. 5.1）。Mathlib に Wolstenholme/Glaisher 型の調和数–ベルヌーイ数合同式が未整備。
2. `HarmonicCongruences.lean`: `sun_H_half_sq` — $H_{(p-1)/2}^{(2)} \equiv \frac{7}{3} p B_{p-3} \pmod{p^2}$（Z.-H. Sun 2000, Cor. 5.2）。同上。
3. `HarmonicCongruences.lean`: `sun_H_half_cube` — $H_{(p-1)/2}^{(3)} \equiv -2 B_{p-3} \pmod{p}$（Z.-H. Sun 2000, Cor. 5.2）。同上。
4. `HarmonicCongruences.lean`: `sun_tauraso_s1` — $s_1(p) = \sum_{k=1}^{p-1} H_{k-1}/k^2 \equiv B_{p-3} \pmod{p}$（Sun–Tauraso, Sun 2012 Rem. 1.1）。同上。

### B. 広義積分・部分積分による厳密評価（2箇所）
5. `PartialFractions.lean`: `A_sum_eval` — Lemma 5.2 の $A(m) = 1/m$。論文では $[0, 1-\varepsilon]$ 上の $(m-1)$ 回部分積分と $\varepsilon \to 0^+$ 極限で証明（あるいは純組合せ論的帰納法への書き換えが別途必要）。
6. `PartialFractions.lean`: `B_sum_eval` — Lemma 5.2 の $B(m) = -(\binom{2m}{m}-1)/m$。論文では係数抽出と $[0,1]$ 積分＋Chu–Vandermonde で証明。

### C. 多項式補間・階乗計算・$p$ 進展開の中間補題（16箇所、Mathlib 既存基盤から新規証明可能）
7. `PartialFractions.lean`: `F_k_poly_identity` — `poly_eq_of_natDegree_lt_card_of_eval_eq` による $X = -(k+m)$ での留数計算（階乗比の符号整理）。
8. `PartialFractions.lean`: `I_2_eq` — `F_k_poly_identity` の形式微分 `Polynomial.derivative` の $X=0$ 評価。
9. `PartialFractions.lean`: `franelSum_tail_split` — Eq. (2.3) の和の分割と添字置換 $k=p-m, t=k+j-p$。
10. `PartialFractions.lean`: `S1_eq_T0_add_T1` — Eq. (2.3) で $r=1, I_1(k)=0$ から $t=0$ と $t \ge 1$ を分離。
11. `PartialFractions.lean`: `R_m_partial_fraction` — Lemma 5.1 の部分分数展開（多項式補間）。
12. `PartialFractions.lean`: `sum_c_coeff_eq_zero` — Lemma 5.1 の $\sum c_a = 0$（最高次係数比較）。
13. `HarmonicCongruences.lean`: `harmonic_p_sub_one_mod_p` — $H_{p-1} \equiv 0 \pmod p$（$k \leftrightarrow p-k$ ペアリング）。
14. `HarmonicCongruences.lean`: `harmonicPow_cube_mod_p` — $H_{p-1}^{(3)} \equiv 0 \pmod p$（同上）。
15. `HarmonicCongruences.lean`: `harmonic_reflect_mod_p` — $H_{p-k} \equiv H_{k-1} \pmod p$。
16. `HarmonicCongruences.lean`: `s2_cong` — $s_2 \equiv \frac{1}{4} B_{p-3} \pmod p$（$k \mapsto p-k$ 置換）。
17. `HarmonicCongruences.lean`: `s3_cong` — $s_3 \equiv \frac{3}{2} B_{p-3} \pmod p$（$s_1$ の前半・後半分割）。
18. `Main.lean`: `T0_expansion` — Eq. (3.1) の二項係数3因子の $\bmod\,p^2$ 展開。
19. `Main.lean`: `S2_reduction` — Section 4 の $t \ge 1$ 項の $\bmod\,p^2$ 消去。
20. `Main.lean`: `T1_div_p_sq_cong` — Section 5 の4因子の $\bmod\,p$ 簡約。
21. `Main.lean`: `R_m_sum_cong_A_sub_B` — Eq. (5.2) の調和数テレスコーピング。
22. `Main.lean`: `T1_div_p_sq_eval` — Eq. (5.3) の `A_sub_B_eq` 代入による中央二項係数の相殺。

## ビルド方法

```bash
lake update
lake build
```
