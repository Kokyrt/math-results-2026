# Pre-publication Audit (2027-01-02)

- Drive folder `AI作業/wave31-20270102` (id 1cOLfeMq16D3dPy17iiiSVfHNE-0A0uXk), 6 files, all Google-Docs-converted; text reconstructed via Docs API (proxy off). Drive-reported sizes / reconstructed text bytes: tex 7947/21520, py 4055/10793, g 1271/2330, search_log 1755/3384, provenance 2343/3685, summary 1492/1964. (Drive size for Docs is not plain-text bytes.)
- `verify_kourovka_14_3.py` independent sandboxed run: ALL CHECKS PASSED (Steps 1-4), exit 0.
- Additional direct audit `verify_G_direct.py`: constructs u, w in Z[G] (|G|=20736; support 1618 each) and verifies u*w=1, u*=z u, centrality w.r.t. generators h, a and V-basis, and Z(G)={1,z}. All True.
- TeX fixes before staging: (1) Section 2 proposition proof contained an unfinished draft passage ("Wait---actually...") and an unproved claim (2); replaced with a complete proof of (1) (corrected sign z^{-1}g^{-1}) and the normal-Sylow case. Main theorem unchanged. (2) Lemma headings with nested brackets broke LaTeX; fixed. (3) Added citations Bakshi--Maheshwary--Passi arXiv:1805.08965 and Polcino Milies--Sehgal 1999.
- PDF: lualatex, 7 pages, exit 0, no undefined references.
- Prior-art recheck: see search_log.md appendix. No prior solution found in searched scope.
- AI acknowledgment: not present in the TeX as received; decision pending (cf. Kourovka 17.100 precedent).
