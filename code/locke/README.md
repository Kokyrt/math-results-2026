# Ancillary files for "Counterexamples and an infinite P-position family in Amalgamation Nim"

Verification code for the computational results (Theorems 1.4 and 1.5 of the
paper; numbering as in the submitted version). All programs are
self-contained and need no input files.

## Python (independent implementation, no Lemma 8 pruning)

    python3 verify_an.py     # <3,3,5,1> and <3,1,5,3> are P-positions
    python3 verify_more.py   # <1,1,5,9> is a P-position
    python3 cert_an.py       # winning-reply certificates (Tables 1 and 2)

Expected output: each counterexample is reported as a P-position
(`is_P=True`). The output of `cert_an.py` is saved in
`winning_reply_certificates.txt`.

## C (gcc -O3, 8-bit packing, Lemma 8 pruning)

    gcc -O3 -o an_final_check an_final_check.c && ./an_final_check
    # three counterexamples + 56 test cases of the infinite family

    gcc -O3 -o an_fast an_fast.c && ./an_fast
    # exhaustive search over b1+b2+b3+b4 <= 16 (Conjecture 10)

    gcc -O3 -o an_explore an_explore.c && ./an_explore
    # non-mirror P-positions with even total <= 18

`an_8bit.c` and `an_h4_check.c` are earlier exploratory variants kept for
completeness; the results in the paper are reproduced by the programs above.
`counterexamples_summary.txt` records the expected summary output.
