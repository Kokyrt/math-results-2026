import RamseyForest.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Forest Decomposition of `AP_ℓ`-Free Ordered Graphs (Lemma 2.1 & Corollary 2.2)

This file formalizes Section 2 of `ramsey-forest-decomposition.tex`:
- `isAcyclic_of_atMostOneLeftNeighbor`: a graph in which every vertex has at most one
  left neighbor is acyclic (a forest).
- `lemma_2_1_forest_decomposition`: for every `ℓ ≥ 3`, every `AP_ℓ`-free ordered graph
  on a finite linearly ordered type `V` is the edge-disjoint union of `ℓ - 2` forests,
  each admitting a unit-indegree orientation (either under `<` or under `>`).
- `sum_deg_le_of_apFree`: edge-count bound `∑ v ∈ S, deg_S(v) ≤ 2 (ℓ - 2) (|S| - 1)`
  for every nonempty vertex subset `S`.
- `exists_low_degree_vertex`: `(2ℓ - 5)`-degeneracy of every `AP_ℓ`-free ordered graph.
-/

open scoped BigOperators

namespace RamseyForest

/-- Transport a `SimpleGraph V` to the reversed linear order `Vᵒᵈ`. -/
def reverseGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph Vᵒᵈ where
  Adj u v := G.Adj (OrderDual.ofDual u) (OrderDual.ofDual v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩

theorem isAcyclic_reverseGraph_iff {V : Type*} (G : SimpleGraph V) :
    (reverseGraph G).IsAcyclic ↔ G.IsAcyclic := by
  let e : reverseGraph G ≃g G :=
    { toEquiv := OrderDual.ofDual
      map_rel_iff' := Iff.rfl }
  constructor
  · intro h v c hc
    exact h (c.map e.symm.toHom) (hc.map e.symm.injective)
  · intro h v c hc
    exact h (c.map e.toHom) (hc.map e.injective)

/-- Every vertex having at most one left neighbor implies the graph is acyclic (a forest). -/
theorem isAcyclic_of_atMostOneLeftNeighbor {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (hone : AtMostOneLeftNeighbor G) : G.IsAcyclic := by
  classical
  intro v c hc
  have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  let m : V := c.support.toFinset.max' hne
  have hm_mem : m ∈ c.support := List.mem_toFinset.mp (Finset.max'_mem _ hne)
  let q : G.Walk m m := c.rotate m hm_mem
  have hq : q.IsCycle := hc.rotate hm_mem
  have hlen3 : 3 ≤ q.length := hq.three_le_length
  have hm_max : ∀ x ∈ q.support, x ≤ m := by
    intro x hx
    have hx' : x ∈ c.support := (SimpleGraph.Walk.mem_support_rotate_iff c m hm_mem).mp hx
    exact Finset.le_max' c.support.toFinset x (List.mem_toFinset.mpr hx')
  obtain ⟨u₁, hadj₁, q₁, hq_eq⟩ : ∃ u₁, ∃ hadj₁ : G.Adj m u₁, ∃ q₁ : G.Walk u₁ m,
      q = SimpleGraph.Walk.cons hadj₁ q₁ := by
    cases hq_cases : q with
    | nil => rw [hq_cases] at hlen3; simp at hlen3
    | @cons _ u₁ _ hadj₁ q₁ => exact ⟨u₁, hadj₁, q₁, rfl⟩
  rw [hq_eq] at hq hlen3 hm_max
  have hrev_cyc : (SimpleGraph.Walk.cons hadj₁ q₁).reverse.IsCycle := hq.reverse
  have hrev_len : 3 ≤ (SimpleGraph.Walk.cons hadj₁ q₁).reverse.length := hrev_cyc.three_le_length
  cases hrev : (SimpleGraph.Walk.cons hadj₁ q₁).reverse with
  | nil =>
    rw [hrev] at hrev_len
    simp at hrev_len
  | @cons _ u₂ _ hadj₂ q₂ =>
    have hu₁_sup : u₁ ∈ (SimpleGraph.Walk.cons hadj₁ q₁).support := by
      simp [SimpleGraph.Walk.support_cons]
    have hu₂_sup : u₂ ∈ (SimpleGraph.Walk.cons hadj₁ q₁).support := by
      have h1 : u₂ ∈ (SimpleGraph.Walk.cons hadj₁ q₁).reverse.support := by
        rw [hrev]; simp [SimpleGraph.Walk.support_cons]
      rw [SimpleGraph.Walk.support_reverse] at h1
      exact List.mem_reverse.mp h1
    have hu₁_lt : u₁ < m := lt_of_le_of_ne (hm_max u₁ hu₁_sup) (G.ne_of_adj hadj₁.symm)
    have hu₂_lt : u₂ < m := lt_of_le_of_ne (hm_max u₂ hu₂_sup) (G.ne_of_adj hadj₂.symm)
    have heq_u : u₁ = u₂ := hone m u₁ u₂ hu₁_lt hu₂_lt hadj₁.symm hadj₂.symm
    -- Show `u₁ = u₂` contradicts `hq.edges_nodup` because the first and last edges coincide.
    have hedges_nodup : (SimpleGraph.Walk.cons hadj₁ q₁).edges.Nodup := hq.edges_nodup
    have hfirst : (SimpleGraph.Walk.cons hadj₁ q₁).edges.head? = some s(m, u₁) := rfl
    have hrev_edges :
        (SimpleGraph.Walk.cons hadj₁ q₁).edges.reverse =
          s(m, u₂) :: q₂.edges := by
      have := congrArg SimpleGraph.Walk.edges hrev
      simpa [SimpleGraph.Walk.edges_reverse, Sym2.eq_swap] using this
    have hlast : (SimpleGraph.Walk.cons hadj₁ q₁).edges.getLast? = some s(m, u₂) := by
      rw [← List.head?_reverse, hrev_edges]
      rfl
    have hedges_len : 3 ≤ (SimpleGraph.Walk.cons hadj₁ q₁).edges.length := by
      simpa [SimpleGraph.Walk.length_edges] using hlen3
    subst heq_u
    -- A list of length ≥ 3 with `Nodup` cannot have equal first and last elements.
    generalize hL : (SimpleGraph.Walk.cons hadj₁ q₁).edges = L at hedges_nodup hfirst hlast hedges_len
    cases L with
    | nil => simp at hedges_len
    | cons e es =>
      cases es with
      | nil => simp at hedges_len
      | cons e₂ es' =>
        simp only [List.head?_cons, Option.some.injEq] at hfirst
        subst hfirst
        have hmem_last : s(m, u₁) ∈ (e₂ :: es') := by
          have hlast' : (e₂ :: es').getLast? = some s(m, u₁) := by
            simpa [List.getLast?_cons_cons] using hlast
          exact List.mem_of_getLast? hlast'
        exact (List.nodup_cons.mp hedges_nodup).1 hmem_last

/-- A graph has a unit-indegree orientation if every vertex has at most one neighbor on one
side of the linear order (either `<` or `>`). -/
def HasUnitOrientation {V : Type*} [LinearOrder V] (G : SimpleGraph V) : Prop :=
  AtMostOneLeftNeighbor G ∨ AtMostOneLeftNeighbor (reverseGraph G)

theorem isAcyclic_of_hasUnitOrientation {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (h : HasUnitOrientation G) : G.IsAcyclic := by
  rcases h with hL | hR
  · exact isAcyclic_of_atMostOneLeftNeighbor hL
  · exact (isAcyclic_reverseGraph_iff G).mp (isAcyclic_of_atMostOneLeftNeighbor hR)

theorem hasUnitOrientation_reverse {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (h : HasUnitOrientation (reverseGraph G)) :
    HasUnitOrientation G := by
  rcases h with hL | hR
  · exact Or.inr hL
  · exact Or.inl hR

/-- Handshaking sum bound for a graph with `AtMostOneLeftNeighbor` on any nonempty `S`. -/
theorem sum_deg_le_of_atMostOneLeftNeighbor {V : Type*} [LinearOrder V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hone : AtMostOneLeftNeighbor G) (S : Finset V) (hS : S.Nonempty) :
    ∑ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ 2 * (S.card - 1) := by
  -- Split each vertex's neighbors in `S` into left (`u < v`) and right (`v < u`) neighbors.
  have hsplit : ∀ v ∈ S,
      (S.filter (fun u => G.Adj v u)).card =
        (S.filter (fun u => u < v ∧ G.Adj u v)).card +
        (S.filter (fun u => v < u ∧ G.Adj v u)).card := by
    intro v _
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hu, hadj⟩
        rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
        · exact Or.inr ⟨hu, hlt, hadj⟩
        · exact Or.inl ⟨hu, hgt, hadj.symm⟩
      · rintro (⟨hu, _, hadj⟩ | ⟨hu, _, hadj⟩)
        · exact ⟨hu, hadj.symm⟩
        · exact ⟨hu, hadj⟩
    · rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [Finset.mem_filter] at hu₁ hu₂
      exact lt_asymm hu₁.2.1 hu₂.2.1
  have hsum_eq :
      ∑ v ∈ S, (S.filter (fun u => G.Adj v u)).card =
        (∑ v ∈ S, (S.filter (fun u => u < v ∧ G.Adj u v)).card) +
        (∑ v ∈ S, (S.filter (fun u => v < u ∧ G.Adj v u)).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hsplit
  -- The sum of right degrees equals the sum of left degrees by double counting ordered pairs.
  have hsymm :
      (∑ v ∈ S, (S.filter (fun u => v < u ∧ G.Adj v u)).card) =
        (∑ v ∈ S, (S.filter (fun u => u < v ∧ G.Adj u v)).card) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  -- Bound the sum of left degrees by `S.card - 1`: the minimum of `S` has 0 left neighbors,
  -- and every other vertex in `S` has at most 1 left neighbor.
  let vmin := S.min' hS
  have hvmin : vmin ∈ S := Finset.min'_mem S hS
  have hmin_zero : (S.filter (fun u => u < vmin ∧ G.Adj u vmin)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu ⟨hlt, _⟩
    exact not_lt_of_ge (Finset.min'_le S u hu) hlt
  have hle_one : ∀ v ∈ S, (S.filter (fun u => u < v ∧ G.Adj u v)).card ≤ 1 := by
    intro v _
    rw [Finset.card_le_one]
    intro u₁ hu₁ u₂ hu₂
    simp only [Finset.mem_filter] at hu₁ hu₂
    exact hone v u₁ u₂ hu₁.2.1 hu₂.2.1 hu₁.2.2 hu₂.2.2
  have hleft_le : ∑ v ∈ S, (S.filter (fun u => u < v ∧ G.Adj u v)).card ≤ S.card - 1 := by
    calc
      ∑ v ∈ S, (S.filter (fun u => u < v ∧ G.Adj u v)).card
          = (S.filter (fun u => u < vmin ∧ G.Adj u vmin)).card +
            ∑ v ∈ S.erase vmin, (S.filter (fun u => u < v ∧ G.Adj u v)).card := by
            exact (Finset.add_sum_erase _ _ hvmin).symm
      _ = ∑ v ∈ S.erase vmin, (S.filter (fun u => u < v ∧ G.Adj u v)).card := by
            rw [hmin_zero, zero_add]
      _ ≤ ∑ _v ∈ S.erase vmin, 1 :=
            Finset.sum_le_sum (fun v hv => hle_one v (Finset.mem_of_mem_erase hv))
      _ = (S.erase vmin).card := by simp
      _ = S.card - 1 := Finset.card_erase_of_mem hvmin
  rw [hsum_eq, hsymm]
  omega

/-- Handshaking sum bound for any graph with `HasUnitOrientation`. -/
theorem sum_deg_le_of_hasUnitOrientation {V : Type*} [LinearOrder V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : HasUnitOrientation G) (S : Finset V) (hS : S.Nonempty) :
    ∑ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ 2 * (S.card - 1) := by
  rcases h with hL | hR
  · exact sum_deg_le_of_atMostOneLeftNeighbor G hL S hS
  · classical
    let S' : Finset Vᵒᵈ := S.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩
    have hS' : S'.Nonempty := by
      obtain ⟨v, hv⟩ := hS
      exact ⟨OrderDual.toDual v, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩
    have hbd := sum_deg_le_of_atMostOneLeftNeighbor (reverseGraph G) hR S' hS'
    have hcard : S'.card = S.card := Finset.card_map _
    have hsum :
        ∑ v ∈ S', (S'.filter (fun u => (reverseGraph G).Adj v u)).card =
          ∑ v ∈ S, (S.filter (fun u => G.Adj v u)).card := by
      simp only [S', Finset.sum_map]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      have : (S.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩).filter
          (fun u => (reverseGraph G).Adj (OrderDual.toDual v) u) =
          (S.filter (fun u => G.Adj v u)).map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩ := by
        ext u
        constructor
        · intro h
          simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk] at h
          obtain ⟨⟨w, hwS, rfl⟩, hadj⟩ := h
          exact Finset.mem_map.mpr ⟨w, Finset.mem_filter.mpr ⟨hwS, hadj⟩, rfl⟩
        · intro h
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter] at h
          obtain ⟨w, ⟨hwS, hadj⟩, rfl⟩ := h
          exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨w, hwS, rfl⟩, hadj⟩
      have h2 := congrArg Finset.card this
      rwa [Finset.card_map] at h2
    rw [hsum, hcard] at hbd
    exact hbd

/-- Peeling off the leftmost edge at each vertex: `F₀` connects `v` to `min N_B^-(v)`. -/
def leftmostForest {V : Type*} [LinearOrder V] (B : SimpleGraph V) : SimpleGraph V where
  Adj u v :=
    (u < v ∧ B.Adj u v ∧ ∀ w < u, ¬ B.Adj w v) ∨
    (v < u ∧ B.Adj v u ∧ ∀ w < v, ¬ B.Adj w u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩ <;> exact lt_irrefl _ hlt⟩

theorem leftmostForest_le {V : Type*} [LinearOrder V] (B : SimpleGraph V) {u v : V}
    (h : (leftmostForest B).Adj u v) : B.Adj u v := by
  rcases h with ⟨_, hadj, _⟩ | ⟨_, hadj, _⟩
  · exact hadj
  · exact hadj.symm

theorem leftmostForest_atMostOneLeftNeighbor {V : Type*} [LinearOrder V] (B : SimpleGraph V) :
    AtMostOneLeftNeighbor (leftmostForest B) := by
  intro v u₁ u₂ hu₁ hu₂ h₁ h₂
  have h₁' : B.Adj u₁ v ∧ ∀ w < u₁, ¬ B.Adj w v := by
    rcases h₁ with ⟨_, ha, hmin⟩ | ⟨hgt, _, _⟩
    · exact ⟨ha, hmin⟩
    · exact absurd hgt (not_lt_of_gt hu₁)
  have h₂' : B.Adj u₂ v ∧ ∀ w < u₂, ¬ B.Adj w v := by
    rcases h₂ with ⟨_, ha, hmin⟩ | ⟨hgt, _, _⟩
    · exact ⟨ha, hmin⟩
    · exact absurd hgt (not_lt_of_gt hu₂)
  rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt
  · exact absurd h₁'.1 (h₂'.2 u₁ hlt)
  · exact heq
  · exact absurd h₂'.1 (h₁'.2 u₂ hgt)

/-- The residual graph `B' = B \ F₀`. -/
def peelResidual {V : Type*} [LinearOrder V] (B : SimpleGraph V) : SimpleGraph V where
  Adj u v := B.Adj u v ∧ ¬ (leftmostForest B).Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hf => h.2 hf.symm⟩⟩
  loopless := ⟨fun _ h => B.ne_of_adj h.1 rfl⟩

/-- Key index identity for lifting an `AP_{n+3}` in `reverseGraph (peelResidual B)`
to an `AP_{n+4}` in `B`. -/
private theorem apIdx_lift (n i : ℕ) (hi : i < n + 3) :
    apIdx (n + 4) (i + 1) = (n + 2 - apIdx (n + 3) i) + 1 := by
  unfold apIdx
  by_cases hpar : i % 2 = 0
  · have hpar1 : (i + 1) % 2 ≠ 0 := by omega
    simp only [hpar, ↓reduceIte, hpar1]
    omega
  · have hpar1 : (i + 1) % 2 = 0 := by omega
    simp only [hpar, ↓reduceIte, hpar1]
    omega

/-- Key lifting lemma: if `B` is `AP_{n+4}`-free, then `reverseGraph (peelResidual B)`
is `AP_{n+3}`-free. -/
theorem apFree_reverse_peelResidual {V : Type*} [LinearOrder V] {B : SimpleGraph V} {n : ℕ}
    (hfree : APFree B (n + 4)) :
    APFree (reverseGraph (peelResidual B)) (n + 3) := by
  intro ⟨w, hw_mono, hw_adj⟩
  -- Let `v_i = OrderDual.ofDual (w i)`; then `v_{n+2} < ... < v_1 < v_0` in `V`.
  let v : Fin (n + 3) → V := fun i => OrderDual.ofDual (w i)
  have hv_anti : ∀ i j : Fin (n + 3), i < j → v j < v i := by
    intro i j hij
    exact hw_mono hij
  -- The first edge of `AP_{n+3}` in `reverseGraph (peelResidual B)` is `w 0 ~ w (n+2)`,
  -- i.e. `v (n+2) < v 0` with `B.Adj (v (n+2)) (v 0)` and `¬ (leftmostForest B).Adj ...`.
  have hfirst : (reverseGraph (peelResidual B)).Adj
      (w ⟨apIdx (n + 3) 0, apIdx_lt (by omega)⟩)
      (w ⟨apIdx (n + 3) 1, apIdx_lt (by omega)⟩) :=
    hw_adj 0 (by omega)
  have h0_eq : apIdx (n + 3) 0 = 0 := by simp [apIdx]
  have h1_eq : apIdx (n + 3) 1 = n + 2 := by simp [apIdx]
  have hfirst' : (peelResidual B).Adj (v ⟨n + 2, by omega⟩) (v ⟨0, by omega⟩) := by
    have htmp : (peelResidual B).Adj (v ⟨0, by omega⟩) (v ⟨n + 2, by omega⟩) := by
      simpa [reverseGraph, v, h0_eq, h1_eq] using hfirst
    exact htmp.symm
  have hvn2_lt_v0 : v ⟨n + 2, by omega⟩ < v ⟨0, by omega⟩ :=
    hv_anti ⟨0, by omega⟩ ⟨n + 2, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _))
  -- Because `(v (n+2), v 0) ∉ leftmostForest B`, there exists `a < v (n+2)` with `B.Adj a (v 0)`.
  have hex_a : ∃ a : V, a < v ⟨n + 2, by omega⟩ ∧ B.Adj a (v ⟨0, by omega⟩) := by
    by_contra hno
    push_neg at hno
    exact hfirst'.2 (Or.inl ⟨hvn2_lt_v0, hfirst'.1, hno⟩)
  obtain ⟨a, ha_lt, ha_adj⟩ := hex_a
  -- Build the `n + 4` vertices `a < v (n+2) < v (n+1) < ... < v 1 < v 0` in `B`.
  let y : Fin (n + 4) → V := fun j =>
    if hj : j.val = 0 then a
    else v ⟨n + 3 - j.val, by omega⟩
  have hy_mono : StrictMono y := by
    intro j₁ j₂ hlt
    by_cases h1 : j₁.val = 0
    · have h2 : j₂.val ≠ 0 := by omega
      simp only [y, h1, h2, ↓reduceDIte]
      have hle : n + 3 - j₂.val ≤ n + 2 := by omega
      rcases eq_or_lt_of_le hle with heq | hlt'
      · have hfin : (⟨n + 3 - j₂.val, by omega⟩ : Fin (n + 3)) = ⟨n + 2, by omega⟩ :=
          Fin.ext heq
        rw [hfin]; exact ha_lt
      · exact lt_trans ha_lt (hv_anti ⟨n + 3 - j₂.val, by omega⟩ ⟨n + 2, by omega⟩ hlt')
    · have h2 : j₂.val ≠ 0 := by omega
      simp only [y, h1, h2, ↓reduceDIte]
      exact hv_anti ⟨n + 3 - j₂.val, by omega⟩ ⟨n + 3 - j₁.val, by omega⟩ (by
        show n + 3 - j₂.val < n + 3 - j₁.val; omega)
  have hy_lift : ∀ (i : ℕ) (hi : i < n + 3),
      y ⟨apIdx (n + 4) (i + 1), apIdx_lt (by omega)⟩ =
        v ⟨apIdx (n + 3) i, apIdx_lt hi⟩ := by
    intro i hi
    have hidx := apIdx_lift n i hi
    have hne0 : apIdx (n + 4) (i + 1) ≠ 0 := by omega
    simp only [y, hne0, ↓reduceDIte]
    congr 1
    apply Fin.ext
    have hlt_ap : apIdx (n + 3) i < n + 3 := apIdx_lt hi
    show n + 3 - apIdx (n + 4) (i + 1) = apIdx (n + 3) i
    omega
  apply hfree
  refine ⟨y, hy_mono, ?_⟩
  intro i hi
  cases i with
  | zero =>
    have h0' : apIdx (n + 4) 0 = 0 := by simp [apIdx]
    have h1' : apIdx (n + 4) 1 = n + 3 := by simp [apIdx]
    have hy0 : y ⟨apIdx (n + 4) 0, apIdx_lt (by omega)⟩ = a := by
      simp [y, h0']
    have hy1 : y ⟨apIdx (n + 4) 1, apIdx_lt hi⟩ = v ⟨0, by omega⟩ := by
      have hne : apIdx (n + 4) 1 ≠ 0 := by omega
      simp only [y, hne, ↓reduceDIte]
      congr 1; apply Fin.ext; show n + 3 - apIdx (n + 4) 1 = 0; omega
    rw [hy0, hy1]
    exact ha_adj
  | succ i' =>
    have hi'1 : i' + 1 < n + 3 := by omega
    rw [hy_lift i' (by omega), hy_lift (i' + 1) hi'1]
    exact (hw_adj i' hi'1).1

/-- **Lemma 2.1**: For every `ℓ ≥ 3`, every `AP_ℓ`-free ordered graph `B` is the
edge-disjoint union of `ℓ - 2` forests (each with a unit-indegree orientation). -/
theorem lemma_2_1_forest_decomposition :
    ∀ (n : ℕ) {V : Type*} [LinearOrder V] (B : SimpleGraph V),
      APFree B (n + 3) →
      ∃ F : Fin (n + 1) → SimpleGraph V,
        (∀ i, (F i).IsAcyclic) ∧
        (∀ i, HasUnitOrientation (F i)) ∧
        (∀ i j, i ≠ j → ∀ u v, ¬ ((F i).Adj u v ∧ (F j).Adj u v)) ∧
        (∀ u v, B.Adj u v ↔ ∃ i, (F i).Adj u v) := by
  intro n
  induction n with
  | zero =>
    intro V _ B hfree
    have hone : AtMostOneLeftNeighbor B := (apFree_three_iff_atMostOneLeftNeighbor B).mp hfree
    refine ⟨fun _ => B, ?_, ?_, ?_, ?_⟩
    · intro _; exact isAcyclic_of_atMostOneLeftNeighbor hone
    · intro _; exact Or.inl hone
    · intro i j hij; exact absurd (Subsingleton.elim (α := Fin 1) i j) hij
    · intro u v
      constructor
      · intro h; exact ⟨0, h⟩
      · rintro ⟨_, h⟩; exact h
  | succ n ih =>
    intro V _ B hfree
    have hres_free : APFree (reverseGraph (peelResidual B)) (n + 3) :=
      apFree_reverse_peelResidual hfree
    obtain ⟨G, hG_acyc, hG_ori, hG_disj, hG_union⟩ :=
      ih (V := Vᵒᵈ) (reverseGraph (peelResidual B)) hres_free
    -- Transport each `G i` back to `V`.
    let G' : Fin (n + 1) → SimpleGraph V := fun i =>
      { Adj := fun u v => (G i).Adj (OrderDual.toDual u) (OrderDual.toDual v)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => (G i).ne_of_adj h rfl⟩ }
    have hG'_rev : ∀ i, reverseGraph (G' i) = G i := fun _ => rfl
    let F : Fin (n + 2) → SimpleGraph V :=
      Fin.cases (leftmostForest B) G'
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact isAcyclic_of_atMostOneLeftNeighbor (leftmostForest_atMostOneLeftNeighbor B)
      · intro j
        exact (isAcyclic_reverseGraph_iff (G' j)).mp (by rw [hG'_rev]; exact hG_acyc j)
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact Or.inl (leftmostForest_atMostOneLeftNeighbor B)
      · intro j
        exact hasUnitOrientation_reverse (by show HasUnitOrientation (reverseGraph (G' j)); rw [hG'_rev]; exact hG_ori j)
    · intro i j hij u v ⟨h1, h2⟩
      refine Fin.cases ?_ ?_ i hij h1 h2
      · refine Fin.cases ?_ ?_ j
        · intro hne _ _; exact hne rfl
        · intro j' _ hF0 h2
          have h2' : (G j').Adj (OrderDual.toDual u) (OrderDual.toDual v) := h2
          have hmem : (reverseGraph (peelResidual B)).Adj
              (OrderDual.toDual u) (OrderDual.toDual v) :=
            (hG_union _ _).mpr ⟨j', h2'⟩
          exact hmem.2 hF0
      · intro i' hij h1 h2
        refine Fin.cases ?_ ?_ j hij h2
        · intro _ h2
          have hGi' : (G i').Adj (OrderDual.toDual u) (OrderDual.toDual v) := h1
          have hmem : (reverseGraph (peelResidual B)).Adj
              (OrderDual.toDual u) (OrderDual.toDual v) :=
            (hG_union _ _).mpr ⟨i', hGi'⟩
          have h2' : (leftmostForest B).Adj u v := h2
          exact hmem.2 h2'
        · intro j' hne h2
          have hne' : i' ≠ j' := fun h => hne (congrArg Fin.succ h)
          have hGi'' : (G i').Adj (OrderDual.toDual u) (OrderDual.toDual v) := h1
          have h2' : (G j').Adj (OrderDual.toDual u) (OrderDual.toDual v) := h2
          exact hG_disj i' j' hne' (OrderDual.toDual u) (OrderDual.toDual v) ⟨hGi'', h2'⟩
    · intro u v
      constructor
      · intro hB
        by_cases hF0 : (leftmostForest B).Adj u v
        · exact ⟨0, hF0⟩
        · have hres : (reverseGraph (peelResidual B)).Adj
              (OrderDual.toDual u) (OrderDual.toDual v) := ⟨hB, hF0⟩
          obtain ⟨j, hj⟩ := (hG_union _ _).mp hres
          exact ⟨j.succ, hj⟩
      · rintro ⟨i, hi⟩
        refine Fin.cases ?_ ?_ i hi
        · intro hF0; exact leftmostForest_le B hF0
        · intro j hj
          have hres := (hG_union (OrderDual.toDual u) (OrderDual.toDual v)).mpr ⟨j, hj⟩
          exact hres.1

/-- **Corollary 2.2 (edge/degree-sum bound)**: Every nonempty vertex subset `S` of an
`AP_ℓ`-free ordered graph `B` satisfies `∑ v ∈ S, deg_S(v) ≤ 2 (ℓ - 2) (|S| - 1)`. -/
theorem sum_deg_le_of_apFree {V : Type*} [LinearOrder V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (hfree : APFree B ℓ) (S : Finset V) (hS : S.Nonempty) :
    ∑ v ∈ S, (S.filter (fun u => B.Adj v u)).card ≤ 2 * (ℓ - 2) * (S.card - 1) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 3 := ⟨ℓ - 3, by omega⟩
  obtain ⟨F, _, hF_ori, _, hF_union⟩ := lemma_2_1_forest_decomposition n B hfree
  have hdeg_le : ∀ v ∈ S,
      (S.filter (fun u => B.Adj v u)).card ≤
        ∑ i : Fin (n + 1), (S.filter (fun u => (F i).Adj v u)).card := by
    intro v _
    have hsub : S.filter (fun u => B.Adj v u) ⊆
        Finset.univ.biUnion (fun i : Fin (n + 1) => S.filter (fun u => (F i).Adj v u)) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hu ⊢
      obtain ⟨i, hi⟩ := (hF_union v u).mp hu.2
      exact ⟨i, hu.1, hi⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    ∑ v ∈ S, (S.filter (fun u => B.Adj v u)).card
        ≤ ∑ v ∈ S, ∑ i : Fin (n + 1), (S.filter (fun u => (F i).Adj v u)).card :=
          Finset.sum_le_sum hdeg_le
    _ = ∑ i : Fin (n + 1), ∑ v ∈ S, (S.filter (fun u => (F i).Adj v u)).card :=
          Finset.sum_comm
    _ ≤ ∑ _i : Fin (n + 1), (2 * (S.card - 1)) :=
          Finset.sum_le_sum (fun i _ => sum_deg_le_of_hasUnitOrientation (F i) (hF_ori i) S hS)
    _ = (n + 1) * (2 * (S.card - 1)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = 2 * (n + 3 - 2) * (S.card - 1) := by
          have h : n + 3 - 2 = n + 1 := by omega
          rw [h]
          ring

/-- **Corollary 2.2 (degeneracy)**: Every nonempty induced subgraph `S` of an `AP_ℓ`-free
ordered graph has a vertex of degree at most `2ℓ - 5` in `S`. -/
theorem exists_low_degree_vertex {V : Type*} [LinearOrder V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (hfree : APFree B ℓ) (S : Finset V) (hS : S.Nonempty) :
    ∃ v ∈ S, (S.filter (fun u => B.Adj v u)).card ≤ 2 * ℓ - 5 := by
  by_contra hno
  push_neg at hno
  have hge : ∀ v ∈ S, 2 * (ℓ - 2) ≤ (S.filter (fun u => B.Adj v u)).card := by
    intro v hv
    have := hno v hv
    omega
  have hsum_ge : S.card * (2 * (ℓ - 2)) ≤ ∑ v ∈ S, (S.filter (fun u => B.Adj v u)).card := by
    calc
      S.card * (2 * (ℓ - 2)) = ∑ _v ∈ S, (2 * (ℓ - 2)) := by simp
      _ ≤ ∑ v ∈ S, (S.filter (fun u => B.Adj v u)).card := Finset.sum_le_sum hge
  have hsum_le := sum_deg_le_of_apFree B hℓ hfree S hS
  have hcard_pos : 1 ≤ S.card := Finset.Nonempty.card_pos hS
  have h2l_pos : 1 ≤ 2 * (ℓ - 2) := by omega
  have hcontra : S.card * (2 * (ℓ - 2)) ≤ 2 * (ℓ - 2) * (S.card - 1) :=
    le_trans hsum_ge hsum_le
  obtain ⟨a, ha⟩ : ∃ a, S.card = a + 1 := ⟨S.card - 1, by omega⟩
  rw [ha] at hcontra
  simp only [Nat.add_sub_cancel] at hcontra
  have hpos : 0 < 2 * (ℓ - 2) := by omega
  nlinarith [hcontra, hpos]

end RamseyForest
