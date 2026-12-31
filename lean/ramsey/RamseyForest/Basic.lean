import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Order.TypeTags

/-!
# Ordered Graphs and Alternating Paths `AP_ℓ`

This file formalizes the basic definitions of *A forest decomposition of
alternating-path-free ordered graphs and a linear Ramsey bound*
(`ramsey-forest-decomposition.tex`):

- An ordered graph on a finite linearly ordered vertex set `V` is a `SimpleGraph V`
  together with `[LinearOrder V]`.
- The alternating path `AP_ℓ` on vertices `x₀ < x₁ < ... < x_{ℓ-1}` visits them
  in the order `x₀, x_{ℓ-1}, x₁, x_{ℓ-2}, ...` (in 1-indexed notation:
  `1, ℓ, 2, ℓ-1, ...`).
- `HasAP B ℓ` means `B` contains an ordered copy of `AP_ℓ`; `APFree B ℓ := ¬ HasAP B ℓ`.
- `HasOrderedRamseyProperty N k ℓ` means every red/blue edge-coloring of `K_N`
  (represented by the blue graph `B : SimpleGraph (Fin N)`) contains either a red
  clique of size `k` (an independent set of size `k` in `B`) or a blue `AP_ℓ`.
-/

namespace RamseyForest

/-- Visit order of the alternating path `AP_ℓ` in 0-indexed coordinates `{0, ..., ℓ-1}`:
`0, ℓ-1, 1, ℓ-2, 2, ...`. -/
def apIdx (ℓ i : ℕ) : ℕ :=
  if i % 2 = 0 then i / 2 else ℓ - 1 - i / 2

theorem apIdx_lt {ℓ i : ℕ} (hi : i < ℓ) : apIdx ℓ i < ℓ := by
  unfold apIdx
  split <;> omega

/-- `HasAP B ℓ` asserts that the ordered graph `B` contains an ordered copy of the
alternating path `AP_ℓ` on `ℓ` vertices `y₀ < y₁ < ... < y_{ℓ-1}`. -/
def HasAP {V : Type*} [LinearOrder V] (B : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ∃ y : Fin ℓ → V,
    StrictMono y ∧
    ∀ (i : ℕ) (hi : i + 1 < ℓ),
      B.Adj (y ⟨apIdx ℓ i, apIdx_lt (by omega)⟩)
            (y ⟨apIdx ℓ (i + 1), apIdx_lt hi⟩)

/-- `APFree B ℓ` asserts that `B` contains no ordered copy of `AP_ℓ`. -/
def APFree {V : Type*} [LinearOrder V] (B : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ¬ HasAP B ℓ

/-- An independent set of size `k` in the blue graph `B` (equivalently, a red `K_k`). -/
def HasRedClique {V : Type*} (B : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ B.Adj u v

/-- `HasOrderedRamseyProperty N k ℓ` states that every 2-coloring of the ordered
complete graph on `N` vertices contains a red `K_k` or a blue `AP_ℓ`, i.e.,
`R_ord(K_k, AP_ℓ) ≤ N`. -/
def HasOrderedRamseyProperty (N k ℓ : ℕ) : Prop :=
  ∀ B : SimpleGraph (Fin N), HasRedClique B k ∨ HasAP B ℓ

/-- Left-neighbor set `N_B^-(v) = {u < v : uv ∈ E(B)}`. -/
def leftNeighbors {V : Type*} [Fintype V] [LinearOrder V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => u < v ∧ B.Adj u v)

/-- Every vertex has at most one left neighbor in `B`. -/
def AtMostOneLeftNeighbor {V : Type*} [LinearOrder V] (B : SimpleGraph V) : Prop :=
  ∀ v u₁ u₂ : V, u₁ < v → u₂ < v → B.Adj u₁ v → B.Adj u₂ v → u₁ = u₂

/-- `AP_3`-freeness is equivalent to every vertex having at most one left neighbor. -/
theorem apFree_three_iff_atMostOneLeftNeighbor {V : Type*} [LinearOrder V]
    (B : SimpleGraph V) :
    APFree B 3 ↔ AtMostOneLeftNeighbor B := by
  constructor
  · intro hfree v u₁ u₂ hu₁ hu₂ hadj₁ hadj₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply hfree
      let y : Fin 3 → V := ![u₁, u₂, v]
      refine ⟨y, ?_, ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp [y] at hab ⊢ <;>
          first | exact hlt | exact hu₁ | exact hu₂ | omega
      · intro i hi
        have hi2 : i = 0 ∨ i = 1 := by omega
        rcases hi2 with rfl | rfl
        · simpa [apIdx, y] using hadj₁
        · simpa [apIdx, y] using hadj₂.symm
    · apply hfree
      let y : Fin 3 → V := ![u₂, u₁, v]
      refine ⟨y, ?_, ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp [y] at hab ⊢ <;>
          first | exact hgt | exact hu₁ | exact hu₂ | omega
      · intro i hi
        have hi2 : i = 0 ∨ i = 1 := by omega
        rcases hi2 with rfl | rfl
        · simpa [apIdx, y] using hadj₂
        · simpa [apIdx, y] using hadj₁.symm
  · intro hone ⟨y, hmono, hadj⟩
    have h02 : B.Adj (y ⟨0, by decide⟩) (y ⟨2, by decide⟩) := by
      simpa [apIdx] using hadj 0 (by decide)
    have h21 : B.Adj (y ⟨2, by decide⟩) (y ⟨1, by decide⟩) := by
      simpa [apIdx] using hadj 1 (by decide)
    have h0lt : y ⟨0, by decide⟩ < y ⟨2, by decide⟩ := hmono (by decide)
    have h1lt : y ⟨1, by decide⟩ < y ⟨2, by decide⟩ := hmono (by decide)
    have heq : y ⟨0, by decide⟩ = y ⟨1, by decide⟩ :=
      hone (y ⟨2, by decide⟩) (y ⟨0, by decide⟩) (y ⟨1, by decide⟩) h0lt h1lt h02 h21.symm
    have h01 : y ⟨0, by decide⟩ < y ⟨1, by decide⟩ := hmono (by decide)
    exact (ne_of_lt h01) heq

end RamseyForest
