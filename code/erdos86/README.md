# Track 05 検証・探索コード (`05-erdos86/code/`)

## ファイル構成
- `pt_q9.c`, `pt_q10.c`, `pt_q11.c`, `general_q9.c`: 元の探索セッションで作成・実行された C レプリカ交換法ソルバー実物。
- `verify_erdos86.py`: `../data/q9_edges_1532.txt`, `q10_edges_3318.txt`, `q11_edges_7230.txt` をディスクから読み込み、全 4-サイクル面列挙と純整数ビットマスク $A^2$/$\operatorname{Tr}(A^4)$ の二重検証を行う独立検証スクリプト（アーカイブ作成時に新規作成・実実行）。

## 実行コマンド
```bash
# 3つの辺集合証明書の独立厳密検証（数秒で完了）
python3 verify_erdos86.py

# C ソルバーのコンパイル例（再探索用）
gcc -O3 -march=native -o pt_q10 pt_q10.c -lm
```

## 期待出力
`verify_erdos86.py` の実出力は `../data/verification_report.txt` に保存済み（3ファイルすべて `[PASS]`、SHA-256 ハッシュ・面分布・次数ヒストグラム・$\operatorname{Tr}(A^4)$ 一致）。
