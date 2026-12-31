# Lean 4 (Mathlib) Formalization: Sun Franel Supercongruences

論文 `sun-franel-supercongruences-v3.tex`（*Two supercongruences for Franel numbers: a proof of a conjecture of Zhi-Wei Sun*, K. Itsuwa）の段階的 Lean 4 / Mathlib 形式化プロジェクトです。

## 現在の進捗（カテゴリ C 全 16 箇所解消済）

- **全 22 箇所あった `sorry` のうち、カテゴリ C（Mathlib 既存基盤で証明可能な中間補題）16/16 箇所をすべて解消**しました。
- **残る `sorry` は合計 6 箇所**（カテゴリ A: 古典調和数合同式 4 箇所、カテゴリ B: Lemma 5.2 一般 $m$ 評価 2 箇所）のみで、公理 `axiom` は一切使用していません。
- `SunFranel/Basic.lean`、`SunFranel/StrehlFranel.lean`、`SunFranel/Main.lean` の 3 ファイルは **`sorry` ゼロ**です。

## コンパイル環境に関する申告（v4.37.1 向け注意点）

本コードを作成した環境には Lean 4 / `lake` がインストールされていないため、**カテゴリ C 解消版のコンパイル確認は未実施**です。手元環境（Lean/Mathlib `v4.37.1`）で `lake build` を実行し、エラーログを返していただければ修正します。

### `v4.37.1` で修正が必要になり得る箇所（自己申告）
1. **`SunFranel/PartialFractions.lean`**:
   - `eval_finsetSum` / `eval_finsetProd`（251, 335, 369, 384, 424, 648, 860 行目）：`v4.37.1` での改名に合わせて置換が必要になる可能性があります。
   - `finset_sum_coeff`（881 行目）・`Polynomial.derivative_prod`（367 行目）・`Multiset.le_iff_subset`（44 行目）の補題名・import。
2. **`SunFranel/HarmonicCongruences.lean`**:
   - `Rat.den_dvd 1 (n : ℤ)`（49 行目）：`Basic.lean` と同様に `v4.37.1` の `Rat.den_dvd` 型変更への適合が必要になる可能性があります。
   - `Odd.neg_one_pow` / `Nat.not_even_iff_odd` の名前。
3. **`SunFranel/Main.lean`**:
   - `Nat.card_Icc` や `prod_nbij'` の引数順、`linear_combination` / `nlinarith` での有理数簡約。

※ Drive 上の `Basic.lean` / `StrehlFranel.lean` は未更新（15:54 JST 版）だったため、手元で `v4.37.1` 適合済みの `Basic.lean` / `StrehlFranel.lean` を壊さないよう、今回の更新対象は `PartialFractions.lean`、`HarmonicCongruences.lean`、`Main.lean` の 3 ファイルに限定しています。

## 論文との対応表

| 論文の定義・命題 | Lean ファイル | Lean 宣言名 | 状態 |
| :--- | :--- | :--- | :--- |
| $f_n, H_n^{(r)}, H_n, S_1, S_2$, `RatModEq` | `Basic.lean` | `franel`, `harmonicPow`, `RatModEq`, `sun_congruence_*_five` | **完全証明済（sorry なし）** |
| Lemma 2.1（Strehl–Franel）, Eq. (2.1) | `StrehlFranel.lean` | `macmahon_identity`, `strehl_franel`, `franelSum_swap` | **完全証明済（sorry なし）** |
| Lemma 2.2（$F_k, I_1, I_2$）, Eq. (2.3), Lemma 5.1 | `PartialFractions.lean` | `F_k_poly_identity`, `I_2_eq`, `franelSum_tail_split`, `S1_eq_T0_add_T1`, `R_m_partial_fraction`, `sum_c_coeff_eq_zero` | **完全証明済（カテゴリ C 6/6 解消）** |
| Lemma 5.2（$A(m), B(m)$ と厳密相殺） | `PartialFractions.lean` | `A_sum_one`, `B_sum_one`, `A_sum_eval`, `B_sum_eval`, `A_sub_B_eq` | $m=1$ と相殺は証明済；一般 $m$ 評価 2 本が**残 `sorry`（カテゴリ B）** |
| Eq. (3.2)（古典調和数合同式 4 本） | `HarmonicCongruences.lean` | `glaisher_H_sq`, `sun_H_half_sq`, `sun_H_half_cube`, `sun_tauraso_s1` | **残 `sorry`（カテゴリ A, 4 本）** |
| Section 3（反射合同式・$s_2, s_3, s_4$ 導出） | `HarmonicCongruences.lean` | `harmonic_p_sub_one_mod_p`, `harmonicPow_cube_mod_p`, `harmonic_reflect_mod_p`, `s2_cong`, `s3_cong`, `s4_cong`, `s4_sub_two_s3_cong` | **完全証明済（カテゴリ C 5/5 解消）** |
| Sections 3–5 & **Theorem 1.1** | `Main.lean` | `T0_expansion`, `S2_reduction`, `T1_div_p_sq_cong`, `R_m_sum_cong_A_sub_B`, `T1_div_p_sq_eval`, `sun_congruence_1`, `sun_congruence_2` | **ファイル内 `sorry` ゼロ（カテゴリ C 5/5 解消）** |

## 残る `sorry` 一覧（全 6 箇所・公理 `axiom` は不使用）

### A. Mathlib 未収録の古典的調和数合同式（4 箇所）
1. `HarmonicCongruences.lean`: `glaisher_H_sq` — $H_{p-1}^{(2)} \equiv \frac{2}{3} p B_{p-3} \pmod{p^2}$
2. `HarmonicCongruences.lean`: `sun_H_half_sq` — $H_{(p-1)/2}^{(2)} \equiv \frac{7}{3} p B_{p-3} \pmod{p^2}$
3. `HarmonicCongruences.lean`: `sun_H_half_cube` — $H_{(p-1)/2}^{(3)} \equiv -2 B_{p-3} \pmod{p}$
4. `HarmonicCongruences.lean`: `sun_tauraso_s1` — $s_1(p) = \sum_{k=1}^{p-1} H_{k-1}/k^2 \equiv B_{p-3} \pmod{p}$

### B. Lemma 5.2 一般 $m$ 評価（2 箇所）
5. `PartialFractions.lean`: `A_sum_eval` — $A(m) = 1/m$
6. `PartialFractions.lean`: `B_sum_eval` — $B(m) = -(\binom{2m}{m}-1)/m$
（次フェーズでは実解析を回避し、形式的積分汎関数 $L(\sum \alpha_k u^k) = \sum \alpha_k / (k+1)$ による代数証明を実装予定）
