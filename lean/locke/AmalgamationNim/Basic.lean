import Mathlib.Tactic.NormNum
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count
import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.MapFold
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Amalgamation Nim: Positions, Legal Moves, Potential, and P/N Classification

This file formalizes Section 1 of *Counterexamples and an infinite P-position family
in Amalgamation Nim* (Locke & Handley, *Integers* 21, #G2, 2021):

- A position `Pos` is a finite multiset of positive integers (`Multiset ℕ+`).
- Legal moves (`Move P Q`):
  1. Remove a heap of size `x` (`Move.remove`, the `y = 0` case of reduction).
  2. Reduce a heap of size `x` to `y` with `0 < y < x` (`Move.reduce`).
  3. Merge two nonempty heaps `x, y` into a single heap `x + y` (`Move.merge`).
- The potential `potential P = ∑ a ∈ P, (1 + a)` strictly decreases under every move.
- Normal-play P-positions (`IsP`) and N-positions (`IsN`), with `IsN P ↔ ¬ IsP P`.
- Locke–Handley Conjecture 10 (`Conjecture10`) on positions `⟨b₁, b₂, b₃, b₄⟩`.
-/

namespace AmalgamationNim

/-- A position in Amalgamation Nim is a finite multiset of positive integers. -/
abbrev Pos : Type := Multiset ℕ+

/-- Convenience constructors for small positive heap sizes. -/
def p1 : ℕ+ := ⟨1, by decide⟩
def p2 : ℕ+ := ⟨2, by decide⟩
def p3 : ℕ+ := ⟨3, by decide⟩
def p4 : ℕ+ := ⟨4, by decide⟩
def p5 : ℕ+ := ⟨5, by decide⟩
def p6 : ℕ+ := ⟨6, by decide⟩
def p8 : ℕ+ := ⟨8, by decide⟩

/-- The position `⟨b₁, b₂, b₃, b₄⟩` with `bⱼ` heaps of size `j` for `j ∈ {1,2,3,4}`. -/
def ofCounts (b₁ b₂ b₃ b₄ : ℕ) : Pos :=
  Multiset.replicate b₁ p1 + Multiset.replicate b₂ p2 +
  Multiset.replicate b₃ p3 + Multiset.replicate b₄ p4

/-- Legal moves in Amalgamation Nim (normal play, unrestricted merges). -/
inductive Move : Pos → Pos → Prop
  | remove (P : Pos) (x : ℕ+) :
      Move (x ::ₘ P) P
  | reduce (P : Pos) (x y : ℕ+) (h : (y : ℕ) < (x : ℕ)) :
      Move (x ::ₘ P) (y ::ₘ P)
  | merge (P : Pos) (x y : ℕ+) :
      Move (x ::ₘ y ::ₘ P) ((x + y) ::ₘ P)

/-- The potential `ε([a₁, ..., aₙ]) = ∑ (1 + aᵢ)` from Section 1. -/
def potential (P : Pos) : ℕ :=
  (P.map (fun a : ℕ+ => 1 + (a : ℕ))).sum

@[simp] theorem potential_zero : potential 0 = 0 := by
  simp [potential]

@[simp] theorem potential_cons (a : ℕ+) (P : Pos) :
    potential (a ::ₘ P) = 1 + (a : ℕ) + potential P := by
  simp [potential]

@[simp] theorem potential_add (P Q : Pos) :
    potential (P + Q) = potential P + potential Q := by
  simp [potential]

/-- Every legal move strictly decreases the potential `ε`. -/
theorem potential_lt_of_move {P Q : Pos} (h : Move P Q) :
    potential Q < potential P := by
  cases h with
  | remove P x =>
    simp only [potential_cons]
    have hx : 0 < (x : ℕ) := x.pos
    omega
  | reduce P x y hxy =>
    simp only [potential_cons]
    omega
  | merge P x y =>
    simp only [potential_cons, PNat.add_coe]
    omega

/-- Previous-player winning positions (`P`-positions) in normal play:
`P ∈ P` iff every legal move from `P` has a legal reply back into `P`.
Defined by well-founded recursion on the potential (the naive inductive
definition is not strictly positive). -/
def IsP (P : Pos) : Prop :=
  WellFounded.fix (C := fun _ : Pos => Prop) (measure potential).wf
    (fun P rec => ∀ Q, ∀ hPQ : Move P Q, ∃ R, ∃ hQR : Move Q R,
      rec R (Nat.lt_trans (potential_lt_of_move hQR) (potential_lt_of_move hPQ))) P

/-- Next-player winning positions (`N`-positions): there is a legal move to a `P`-position. -/
def IsN (P : Pos) : Prop :=
  ∃ Q, Move P Q ∧ IsP Q

theorem isP_iff_forall_move_isN (P : Pos) :
    IsP P ↔ ∀ Q, Move P Q → IsN Q := by
  unfold IsP
  rw [WellFounded.fix_eq]
  constructor
  · intro h Q hPQ
    rcases h Q hPQ with ⟨R, hQR, hR⟩
    exact ⟨R, hQR, hR⟩
  · intro h Q hPQ
    rcases h Q hPQ with ⟨R, hQR, hR⟩
    exact ⟨R, hQR, hR⟩

/-- No position is both a `P`-position and an `N`-position. -/
theorem not_isP_and_isN : ∀ P : Pos, ¬ (IsP P ∧ IsN P) := by
  intro P
  induction hpot : potential P using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    rintro ⟨hP, ⟨Q, hPQ, hQ⟩⟩
    have hQN : IsN Q := (isP_iff_forall_move_isN P).mp hP Q hPQ
    have hlt : potential Q < n := by
      rw [← hpot]
      exact potential_lt_of_move hPQ
    exact ih (potential Q) hlt Q rfl ⟨hQ, hQN⟩

/-- Every position is either a `P`-position or an `N`-position. -/
theorem isP_or_isN : ∀ P : Pos, IsP P ∨ IsN P := by
  intro P
  induction hpot : potential P using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases h : ∃ Q, Move P Q ∧ IsP Q
    · exact Or.inr h
    · left
      rw [isP_iff_forall_move_isN]
      intro Q hPQ
      have hlt : potential Q < n := by
        rw [← hpot]
        exact potential_lt_of_move hPQ
      rcases ih (potential Q) hlt Q rfl with hQP | hQN
      · exact False.elim (h ⟨Q, hPQ, hQP⟩)
      · exact hQN

/-- Equivalence `IsN P ↔ ¬ IsP P`. -/
theorem isN_iff_not_isP (P : Pos) : IsN P ↔ ¬ IsP P := by
  constructor
  · intro hN hP
    exact not_isP_and_isN P ⟨hP, hN⟩
  · intro hnotP
    rcases isP_or_isN P with hP | hN
    · exact False.elim (hnotP hP)
    · exact hN

/-- Locke–Handley Conjecture 10 (Conjecture 1.3 of the paper):
If `b₁ + b₃` is even and at least one of `b₁, b₂, b₃, b₄` is odd,
then `⟨b₁, b₂, b₃, b₄⟩ ∈ N`. -/
def Conjecture10 : Prop :=
  ∀ b₁ b₂ b₃ b₄ : ℕ,
    Even (b₁ + b₃) →
    (Odd b₁ ∨ Odd b₂ ∨ Odd b₃ ∨ Odd b₄) →
    IsN (ofCounts b₁ b₂ b₃ b₄)

end AmalgamationNim
