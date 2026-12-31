# Track 07 検証・探索コード (`07-b4/code/`)

すべて元の探索・検証セッションで作成・実行された実物コードです。

## 実行コマンド
```bash
# Python 厳密整数検証
python3 verify_b4.py

# C int64_t ソート独立検証
gcc -O3 -o verify_b4_indep verify_b4_indep.c && ./verify_b4_indep

# C 並列焼きなまし探索コード（コンパイル例）
gcc -O3 -o b4_sa_par b4_sa_par.c -lm
```

## 期待出力
実出力は `../data/verification_output.txt` に保存済み（Python・C ともに $k=7..10$ すべて `PASS`、`dups=0`、負の対照実験の衝突数 `28, 21, 165, 8` も完全一致）。
