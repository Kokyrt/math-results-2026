# Lean 4 (Mathlib) Formalization: Forest Decomposition & Linear Ordered Ramsey Bound

`ramsey-forest-decomposition.pdf`（`.tex`）の Lean 4 + Mathlib 形式化です。

## 重要事項（定義の確認・未コンパイル申告・`sorry`）

- **$\mathrm{AP}_\ell$ の定義に関する重要な確認**: ご指示の目標 1 には「等差数列をなす頂点集合上のクリーク」と記載がありましたが、論文 `ramsey-forest-decomposition.tex`（1. Introduction, lines 27–29, 51–57）における $\mathrm{AP}_\ell$ の実際の定義は **交互パス（alternating path）**（頂点 $x_1 < \dots < x_\ell$ を $x_1, x_\ell, x_2, x_{\ell-1}, \dots$ の順に辿る順序パス）です。森分解補題・上界 $2(\ell-2)(k-1)+1$・$\ell=3$ での厳密値 $2k-1$ はすべてこの交互パス定義のもとで成立するため、本形式化では**論文の定義（交互パス $\mathrm{AP}_\ell$）に厳密に一致させています**。
- **未コンパイル申告**: 作成元の実行環境には Lean 4 / Lake / elan が入っていないため、**ローカルでのコンパイル確認は未実施**です。コンパイルエラーが出た箇所を返していただければ修正を往復します。
- **`sorry` の数**: **0 件**（全ファイルに `sorry` を残していません）。`native_decide` も不使用で、全定理が純粋なカーネル証明（記号的証明）です。

## ファイル構成

- `lean-toolchain`: `leanprover/lean4:v4.14.0`
- `lakefile.lean`: Mathlib 4 (`v4.14.0`) 依存設定
- `RamseyForest.lean`: ルートモジュール
- `RamseyForest/Basic.lean`: 順序グラフ・交互パス $\mathrm{AP}_\ell$（`apIdx`, `HasAP`, `APFree`）・順序ラムゼー性質（`HasOrderedRamseyProperty`）・$\mathrm{AP}_3$-free の特徴付け
- `RamseyForest/ForestDecomp.lean`: 鏡像反転持ち上げ（`apFree_reverse_peelResidual`）・森分解補題（`lemma_2_1_forest_decomposition`）・辺数/次数和上界（`sum_deg_le_of_apFree`）・$(2\ell-5)$-縮退性（`exists_low_degree_vertex`）
- `RamseyForest/RamseyBound.lean`: 貪欲彩色 $\chi(B) \le 2(\ell-2)$（`exists_proper_coloring_of_apFree`）・主定理 $R_{\mathrm{ord}}(K_k, \mathrm{AP}_\ell) \le 2(\ell-2)(k-1)+1$（`theorem_3_1_ramsey_upper`）・$\ell=3$ での厳密値 $2k-1$（`corollary_3_2_lower`, `corollary_3_2_exact`）

## ビルド方法

```bash
lake update
lake exe cache get
lake build
```

## 論文と Lean 定義の対応表

| 論文 (`ramsey-forest-decomposition.tex`) | Lean 4 定義 / 定理 | ファイル | 一致性・注記 |
| :--- | :--- | :--- | :--- |
| 順序グラフ（全順序付き頂点集合上のグラフ） | `SimpleGraph V` with `[LinearOrder V]` | `Basic.lean` | 有限順序グラフは `[Fintype V]`、ラムゼー数は `Fin N` |
| 交互パス $\mathrm{AP}_\ell$: $x_1, x_\ell, x_2, x_{\ell-1}, \dots$ | `def apIdx (ℓ i : ℕ) : ℕ`, `def HasAP`, `def APFree` | `Basic.lean` | 0-indexed (`0, ℓ-1, 1, ℓ-2, ...`) で全 $\ell$ の偶奇に厳密一致 |
| 左近傍 $N_B^-(v) = \{u < v : uv \in E(B)\}$ | `def leftNeighbors`, `def AtMostOneLeftNeighbor` | `Basic.lean` | `APFree B 3 ↔ AtMostOneLeftNeighbor B` を証明済 |
| 左端辺の森 $F = \{(\min N_B^-(v), v)\}$ | `def leftmostForest`, `def peelResidual` | `ForestDecomp.lean` | 無向単純グラフとして定義し `AtMostOneLeftNeighbor` を証明 |
| 順序反転グラフ $\overline{B'}$ と持ち上げ | `def reverseGraph`, `theorem apFree_reverse_peelResidual` | `ForestDecomp.lean` | `Vᵒᵈ`（`OrderDual V`）上で `apIdx_lift` により全偶奇を一括証明 |
| Lemma 2.1（$\ell-2$ 個の森への辺素分解） | `theorem lemma_2_1_forest_decomposition` | `ForestDecomp.lean` | 各成分の `SimpleGraph.IsAcyclic`・辺素性・和の一致をすべて証明 |
| Corollary 2.2（辺数上界・$(2\ell-5)$-縮退性） | `sum_deg_le_of_apFree`, `exists_low_degree_vertex` | `ForestDecomp.lean` | 各森の片側次数 $\le 1$ から直接 `∑ deg_S ≤ 2(ℓ-2)(|S|-1)` を導出 |
| Corollary 2.2（彩色数 $\chi(B) \le 2(\ell-2)$） | `theorem exists_proper_coloring_of_apFree` | `RamseyBound.lean` | `|S|` に関する帰納法による貪欲彩色 |
| Theorem 3.1（$R_{\mathrm{ord}}(K_k, \mathrm{AP}_\ell) \le 2(\ell-2)(k-1)+1$） | `theorem theorem_3_1_ramsey_upper` | `RamseyBound.lean` | `HasOrderedRamseyProperty` として全 $k \ge 2, \ell \ge 3$ で証明 |
| Corollary 3.2（$R_{\mathrm{ord}}(K_k, \mathrm{AP}_3) = 2k-1$） | `matchingGraph`, `corollary_3_2_lower`, `corollary_3_2_exact` | `RamseyBound.lean` | 下界構成 $(0,1),(2,3),\dots,(2k-4,2k-3)$ を含む厳密値証明 |

## コンパイル時にエラーになりやすい箇所の自己申告

Lean 4 / Mathlib の版（`v4.14.0` 前後）によって調整が必要になり得る箇所を以下に申告します。

1. **`ForestDecomp.lean` — `SimpleGraph.Walk` 周り（`isAcyclic_of_atMostOneLeftNeighbor`, lines 42–96）**:
   - `hc.rotate hm_mem`、`SimpleGraph.Walk.mem_support_rotate_iff`、`SimpleGraph.Walk.edges_reverse`、`SimpleGraph.Walk.length_edges`、`List.getLast?_cons_cons`、`List.mem_of_getLast?` は Mathlib の版によって補題名や暗黙引数が変わりやすい箇所です。
   - 特に `isAcyclic_reverseGraph_iff` 内の `hc.map e.symm.injective`（`SimpleGraph.Walk.IsCycle.map`）のシグネチャが版によって異なる場合があります。
2. **`ForestDecomp.lean` — `import Mathlib.Algebra.BigOperators.Group.Finset`**:
   - Mathlib 4.14 以降では `Mathlib.Algebra.BigOperators.Group.Finset.Basic` に分割されている可能性があります。
3. **`ForestDecomp.lean` — `apFree_reverse_peelResidual`（lines 222–297）**:
   - `hw_mono hij` で `Vᵒᵈ` の `<` が `V` の `>` に自動展開される箇所（`hv_anti`）で、`OrderDual.ofDual_lt_ofDual` 等の明示が必要な場合があります。
4. **`RamseyBound.lean` — `Finset.card_eq_sum_card_fiberwise`（line 89）**:
   - 引数順や `{f}` の暗黙指定が Mathlib の版で微調整されることがあります。また `Function.update_noteq` は Lean 4.14 以降 `Function.update_of_ne` にリネームされている可能性があります。
