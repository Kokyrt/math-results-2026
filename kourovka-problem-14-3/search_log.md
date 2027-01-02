# Prior-Art Search Log — Kourovka Notebook Problem 14.3 (Wave 31)

- **Audit Date**: 2027-01-02
- **Problem**: Kourovka Notebook Problem 14.3 (R. Zh. Aleev, 14th edition, 1999; 27+ years open)
- **Exact Statement**: "Is it true that every central unit of the integral group ring of a finite group is a product of a central element of the group and a symmetric central unit? (A unit is called symmetric if it is invariant under the standard involution $g \mapsto g^{-1}$.)"
- **OEIS Status**: N/A (structural conjecture on integral group rings, not an integer sequence).
- **Verdict**: **CLEAN — Confirmed OPEN in Kourovka Notebook No. 21 (Dec 21, 2026); zero prior solutions or claims found across literature and all checked registries.**

## Executed Queries and Results

1. **Kourovka Notebook & Author Search**
   - Query: `"14.3" "Aleev" "central unit" "symmetric" Kourovka`
   - Results:
     - *The Kourovka Notebook No. 21* (Dec 21, 2026): `https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt-2.pdf` — Problem 14.3 listed as **OPEN** (no comment/solution).
     - `https://arxiv.org/html/1401.0300v38` and `https://arxiv.org/html/1401.0300v52` — Problem 14.3 listed as **OPEN**.

2. **Exact Wording Search**
   - Query: `"every central unit" "integral group ring" "symmetric central unit" Aleev`
   - Results: Only editions of the Kourovka Notebook (`1401.0300v14`, `1401.0300v38`, `21tkt-2.pdf`). No proof or counterexample found.

3. **Mandatory 9 AI/Lean Registries**
   - Query: `"Kourovka" "14.3" "Left to Solve" OR trureturing OR F8Labs-ai OR nilradical.ai OR aliuyar.dev OR expositions.dev OR ColdHarvest OR formal-conjectures OR erdosproblems.com`
   - Results: **0 hits**.

4. **Extended AI/Formal-Math Registries**
   - Query: `"Aleev" "14.3" lean4human OR qunxingmath OR eulersolve OR hexagonmath OR aiXiv`
   - Results: **0 registry hits** (only Kourovka Notebook `1401.0300v52` and unrelated block-theory notes).
   - Query: `site:maidenhead.solutions "14.3" OR "symmetric central unit"`
   - Results: **0 hits for Problem 14.3** (only Problem 13.1 `maidenhead.solutions/proofs/13.1.pdf` and an unrelated Lemma 14.3 in a Burnside group paper).

5. **Recent Literature / Counterexample Follow-up Search (2024–2027)**
   - Query: `"Aleev" "central units" "integral group ring" counterexample OR disproved OR solved 2024 OR 2025 OR 2026 OR 2027`
   - Results: Chahal–Maheshwary survey *Cut Groups: The Progress and the Problems* (`arXiv:2505.09281`, May 2025), maidenhead 13.1 note, and ResearchGate 2021 cut-group paper. None solve or claim to solve Problem 14.3.
   - Query: `"Kourovka" "14.3" "symmetric" "central element" 2025 OR 2026 OR 2027`
   - Results: Only Kourovka Notebook No. 21 (`21tkt-2.pdf`, `1401.0300v52`).
   - Query: `"central unit" "product of a central element" "symmetric" ZG counterexample`
   - Results: Only Kourovka Notebook listings; **0 counterexamples found**.
   - Query: `"14.3" "R. Zh. Aleev" site:arxiv.org`
   - Results: Only Kourovka Notebook arXiv versions (`1401.0300v28`, `1401.0300v38`).
   - Query: `site:mathoverflow.net "14.3" "Aleev" OR "symmetric central unit"` — **0 hits**.
   - Query: `site:github.com "Kourovka" "14.3" OR "Aleev" "central unit"` — **0 hits**.
   - Query: `"Aleev" "symmetric central unit" OR "product of a central element"` — Only Kourovka Notebook listings.


## Independent Recheck (2027-01-02, pre-publication audit)
- Queries: `"Kourovka" "14.3" Aleev central unit symmetric`; `"every central unit" "integral group ring" "symmetric central unit"`; `Aleev central units integral group ring counterexample symmetric product central element`; `"14.3" Kourovka Aleev "Left to Solve" OR trureturing OR F8Labs OR nilradical OR aliuyar OR expositions OR ColdHarvest`; `"symmetric central unit" Kourovka 14.3 counterexample OR disproof OR solution 2026`.
- Results: No prior solution or counterexample found. Kourovka Notebook No. 21 (arXiv:1401.0300) still lists 14.3 as open. Registry hits were for other problems (e.g. 14.30, 14.41, 14.85), not 14.3.
- Relevant prior literature found and now cited in the paper: Bakshi--Maheshwary--Passi, *Group rings and the RS-property*, arXiv:1805.08965, Theorem 13(ii) ($u = g u^*$ for some $g \in Z(G)$); Polcino Milies--Sehgal, *Central units of integral group rings*, Commun. Algebra 27 (1999), 6233--6241. Neither solves Problem 14.3: Theorem 13 gives $u^2 \in Z(G)\mathcal{S}$, not $u \in Z(G)\mathcal{S}$.
- Verdict: **Problemなし** in the searched scope (not a guarantee of novelty).
