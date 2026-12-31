# Lean 4 (Mathlib) Formalization: Amalgamation Nim

`locke-handley-counterexample-v3.pdf`（Locke & Handley, *Integers* 21, #G2, 2021 の Amalgamation Nim Conjecture 10 に対する反例と無限 $\mathcal{P}$-族定理）の Lean 4 + Mathlib 形式化です。

## 重要事項（コンパイル状態・`native_decide`・`sorry`）

- **未コンパイル申告**: 作成元の実行環境には Lean 4 / Lake / elan がインストールされていないため、**ローカルでのコンパイル確認は未実施**です。コンパイルエラーが出た箇所を返していただければ即座に修正する往復を前提としています。
- **`sorry` の数**: **0 件**（全ファイルに `sorry` を残していません）。
- **`native_decide` の使用**: `AmalgamationNim/Counterexamples.lean` の 3 定理（`counterexample_3351`, `counterexample_3153`, `counterexample_1159`）において、決定手続き `decideP` の有限評価（`decideP ... = true`）に **`native_decide` を使用**しています。
  - 数学的健全性（`decideP p = true → IsP (toPos p)`）は `AmalgamationNim/Decision.lean` でカーネル検査可能な通常証明として完結しています。
  - `native_decide` は Lean 4 コンパイラによるネイティブ評価を信頼する公理（`Lean.ofReduceBool`）に依存します。特に `<1,1,5,9>` は非鏡像 $\mathcal{P}$-ノードが 10,238 個、非 Lemma 8 探索が 313,857 局面あるため、メモ化付き決定手続き + `native_decide` としています。

## ファイル構成

- `lean-toolchain`: `leanprover/lean4:v4.14.0`
- `lakefile.lean`: Mathlib 4 (`v4.14.0`) 依存の Lake プロジェクト設定
- `AmalgamationNim.lean`: ルートモジュール（全サブモジュールを import）
- `AmalgamationNim/Basic.lean`: 局面・合法手・ポテンシャル $\varepsilon$・$\mathcal{P}/\mathcal{N}$ 定義・予想 10 の定式化
- `AmalgamationNim/Mirror.lean`: 鏡像局面補題（Lemma 6）および奇数重複度補題（Lemma 8(a)–(c)）
- `AmalgamationNim/InfiniteFamily.lean`: 無限 $\mathcal{P}$-族定理 $\langle 2k_1+1, 2k_2+1, 0, 2k_4+1\rangle \in \mathcal{P}$（Theorem 1.6）
- `AmalgamationNim/Decision.lean`: 自前 Trie メモ化＋Lemma 6/8 枝刈り付きの検証済み決定手続き `decideP` と健全性証明 `isP_of_decideP`
- `AmalgamationNim/Counterexamples.lean`: 反例 3 件の証明と `¬ Conjecture10`（Theorem 1.4）

## ビルド方法

```bash
lake update          # 初回のみ（Mathlib 取得）
lake exe cache get   # Mathlib のビルド済み olean を取得（推奨）
lake build
```

## 論文と Lean 定義の対応表

| 論文 (`locke-handley-counterexample-v3.tex`) | Lean 4 定義 / 定理 | ファイル | 一致性・注記 |
| :--- | :--- | :--- | :--- |
| 局面 $[a_1, \dots, a_n]$（正整数の有限多重集合） | `abbrev Pos := Multiset ℕ+` | `Basic.lean` | 順序無視・重複あり・全元正整数で厳密一致 |
| 多重度表記 $\langle b_1, b_2, b_3, b_4 \rangle$ | `def ofCounts (b₁ b₂ b₃ b₄ : ℕ) : Pos` | `Basic.lean` | サイズ 1,2,3,4 のヒープを各 $b_j$ 個持つ多重集合 |
| 合法手（縮小・除去）: $a_i \to y$ ($0 \le y < a_i$) | `Move.remove` ($y=0$) / `Move.reduce` ($0 < y < x$) | `Basic.lean` | $y=0$ の除去と $0 < y < x$ の縮小を分離して表現（同値） |
| 合法手（無制限合併）: $\{a_i, a_j\} \to a_i + a_j$ | `Move.merge` | `Basic.lean` | 任意の 2 ヒープ $x, y$ を $x + y$ に合併 |
| ポテンシャル $\varepsilon(P) = \sum (1 + a_i)$ | `def potential (P : Pos) : ℕ` | `Basic.lean` | 任意の合法手で厳密減少（`potential_lt_of_move`） |
| 正規形 $\mathcal{P}$-局面・$\mathcal{N}$-局面 | `inductive IsP` / `def IsN` | `Basic.lean` | 終端局面 `0` は `IsP 0`、`IsN P ↔ ¬ IsP P` 証明済 |
| Locke–Handley Conjecture 10 (Conjecture 1.3) | `def Conjecture10 : Prop` | `Basic.lean` | `Even (b₁ + b₃)` かつ少なくとも 1 つが奇数 $\implies$ `IsN (ofCounts b₁ b₂ b₃ b₄)` |
| 鏡像局面（全サイズの重複度が偶数） | `def IsMirror (P : Pos) : Prop` | `Mirror.lean` | `IsMirror P ↔ ∃ M, P = M + M` を証明済 |
| Lemma 1.1（Locke–Handley Lemma 6） | `theorem lemma6_mirror` / `isP_double` | `Mirror.lean` | すべての鏡像局面が $\mathcal{P}$-局面であることを証明 |
| Lemma 1.2（Locke–Handley Lemma 8(a)–(c)） | `lemma8_a`, `lemma8_b`, `lemma8_b_ne`, `lemma8_c` | `Mirror.lean` | 奇数重複度集合 $O$ の大きさ 1, 2 および $\{i, j, i+j\}$ |
| Theorem 1.6（無限 $\mathcal{P}$-族定理） | `theorem theorem_1_6` | `InfiniteFamily.lean` | $k_4$ に関する帰納法、全 13 通りの手型を網羅 |
| Theorem 1.4 & Table 1（反例 3 件） | `counterexample_3351`, `counterexample_3153`, `counterexample_1159`, `not_conjecture10` | `Counterexamples.lean` | `isP_of_decideP` + `native_decide` で証明 |

## コンパイル時にエラーになりやすい箇所の自己申告

Lean 4 / Mathlib のバージョン差（`v4.14.0` 前後）で調整が必要になる可能性がある箇所を列挙します。

1. **`Basic.lean` / `Mirror.lean`**:
   - `PNat.add_coe`（`Basic.lean:77`, `Mirror.lean:164`）: Mathlib の版によっては `PNat.add_coe` が `simp` で自動展開されるか、名称が `PNat.val_add` / `PNat.coe_add` になっている場合があります。
   - `Multiset.cons_inj_right`（`Mirror.lean`, `InfiniteFamily.lean`, `Decision.lean`）: `Multiset.cons_inj_right` の引数順や暗黙引数が版により異なる場合があります（例: `(Multiset.cons_inj_right x).mp` vs `Multiset.cons_inj_right.mp`）。
   - `cases hmove` 後の `rename_i hEq`（`Mirror.lean:77, 98, 119`）: `Move (M + M) Q` に対する `cases` が生成する等式仮説の個数・順序が版により変わる可能性があります（`InfiniteFamily.lean` のように `generalize hP : M + M = P at hmove` に書き換えると確実です）。
2. **`InfiniteFamily.lean`**:
   - `simp only [← Multiset.singleton_add]; ac_rfl`: `Multiset.singleton_add` の向き（`{a} + s = a ::ₘ s`）と `ac_rfl` の組み合わせは標準的ですが、`ac_rfl` が `Pos`（`abbrev Pos := Multiset ℕ+`）の型クラス解決で詰まる場合は `change` や `show` で `Multiset ℕ+` を明示する必要があります。
   - `Multiset.count_cons` / `Multiset.count_replicate`（`family_count_p1/p2/p4`）: `if p1 = p2 then ...` の簡約に `p1_ne_p2` が使われない場合は `simp [..., Ne.symm]` や `decide` で調整が必要です。
3. **`Decision.lean`**:
   - `List.elem_eq_true_iff_mem`（`mem_dedupMoves_iff` 内、`Decision.lean:258`）: Lean 4.14 の `List.contains` に対する補題名は `List.contains_iff_mem` または `List.elem_iff` に変更されている可能性が高いです。
   - `List.flatMap`（`movesRaw` 内、`Decision.lean:268`）: Lean 4.12 以前では `List.bind`、4.14 以降では `List.flatMap` です。`List.mem_flatMap` の補題名も版に依存します。
   - `beq_false_of_ne` / `beq_iff_eq`（`Decision.lean:133, 198, 355`）: `Nat` の `BEq` 補題は `Nat.beq_eq_false_iff_ne` / `beq_eq_false_iff_ne` 等に調整が必要な場合があります。
   - `Option.getD_none` / `Option.getD_some`（`Decision.lean:380-383`）: `simp` で直接簡約できるため、名前が違う場合は `simp` に置換してください。
4. **`Counterexamples.lean`**:
   - `native_decide` の実行時間: `<3,3,5,1>` と `<3,1,5,3>` はミリ秒〜1秒未満で終わる想定ですが、`<1,1,5,9>` は約 31 万回の探索を行うため、マシン性能によっては数秒〜十数秒かかる可能性があります。万一スタックや時間が厳しい場合は `Trie` の子リスト探索を二分探索または `Array` / `Std.HashMap` ベースに差し替えるか、`<1,1,5,9>` のみ証明証（certificate）検証型に切り替えます。
