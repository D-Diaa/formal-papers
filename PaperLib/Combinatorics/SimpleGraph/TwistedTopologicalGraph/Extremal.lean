/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.TwistedTopologicalGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Data.Sym.Sym2

/-!
# Extremal Plane Subgraphs, Crossing Inequalities, and Thrackles in Twisted Graphs

This module develops the extremal combinatorics of plane subgraphs, crossing numbers, Hamiltonian
cycles, and thrackles in twisted topological graphs. All results are proved under standard Lean
axioms:

* **Product-order chains**: `twistedCrossing G = ⊥` iff the upper-triangular oriented edge set
  `PaperLib.SimpleGraph.upperEdgeSet G` is a chain in the componentwise product partial order on
  `V × V`.
* **Anti-diagonal clique fibers**: on `Fin n`, each anti-diagonal fiber
  `PaperLib.SimpleGraph.twistedAntidiagSet G s` is a clique in `twistedCrossing G`, with endpoint
  sums in `[1, 2 * n - 3]` when `2 ≤ n`.
* **Crossing inequalities & plane bound**: for finite `(G, C)` with `2 ≤ Fintype.card V`,
  `G.edgeFinset.card + 3 ≤ C.edgeFinset.card + 2 * Fintype.card V` and
  `G.edgeFinset.card ^ 2 ≤ (2 * Fintype.card V - 3) * (2 * C.edgeFinset.card + G.edgeFinset.card)`,
  specializing to `G.edgeFinset.card ≤ 2 * Fintype.card V - 3` when `C = ⊥`.
* **Squared paths & plane Hamiltonian cycles**: `PaperLib.SimpleGraph.twistedSquaredPath n` is
  crossing-free with `2 * n - 3` edges (`2 ≤ n`), is Hamiltonian iff `n = 1 ∨ 3 ≤ n`, and
  contains the explicit plane cycle `PaperLib.SimpleGraph.twistedPlaneCycle n` via
  `PaperLib.SimpleGraph.twistedAltEquiv n`.
* **Conway's thrackle theorem**: every finite twisted topological thrackle `(G, C)` satisfies
  `G.edgeFinset.card ≤ Fintype.card V`, attained for `3 ≤ n` by
  `PaperLib.SimpleGraph.twistedExtremalThrackle n`.

## Main definitions

* `PaperLib.SimpleGraph.upperEdgeSet`: upper-triangular oriented edge set `{p | p.1 < p.2 ∧
  G.Adj p.1 p.2}`.
* `PaperLib.SimpleGraph.twistedAntidiagSet`, `PaperLib.SimpleGraph.twistedAntidiagFiber`:
  anti-diagonal edge set and finite edge fiber on `Fin n` at endpoint sum `s`.
* `PaperLib.SimpleGraph.twistedSquaredPath`: squared path graph `P_n^2` on `Fin n`.
* `PaperLib.SimpleGraph.twistedAltEquiv`, `PaperLib.SimpleGraph.twistedPlaneCycle`,
  `PaperLib.SimpleGraph.twistedPlaneCycleIso`: alternating even-ascending / odd-descending
  permutation and explicit crossing-free Hamiltonian cycle in `twistedSquaredPath n`.
* `PaperLib.SimpleGraph.twistedExtremalThrackle`: extremal `n`-edge twisted thrackle on `Fin n`.

## Main results

* `PaperLib.SimpleGraph.twistedCrossing_eq_bot_iff_isChain`
* `PaperLib.SimpleGraph.isClique_twistedAntidiagSet`,
  `PaperLib.SimpleGraph.isClique_twistedAntidiagFiber`,
  `PaperLib.SimpleGraph.one_le_and_inf_add_sup_le_of_mem_edgeSet`
* `PaperLib.SimpleGraph.card_edgeFinset_add_three_le_of_isTwistedTopological`,
  `PaperLib.SimpleGraph.card_edgeFinset_le_add_of_isTwistedTopological`,
  `PaperLib.SimpleGraph.sq_card_edgeFinset_le_of_isTwistedTopological`,
  `PaperLib.SimpleGraph.card_edgeFinset_le_of_isTwistedTopological_of_eq_bot`,
  `PaperLib.SimpleGraph.card_edgeFinset_le_of_twistedCrossing_eq_bot`
* `PaperLib.SimpleGraph.twistedCrossing_twistedSquaredPath`,
  `PaperLib.SimpleGraph.card_edgeFinset_twistedSquaredPath`,
  `PaperLib.SimpleGraph.sq_card_edgeFinset_twistedSquaredPath_eq`,
  `PaperLib.SimpleGraph.twistedPlaneCycle_le_twistedSquaredPath`,
  `PaperLib.SimpleGraph.twistedCrossing_twistedPlaneCycle`,
  `PaperLib.SimpleGraph.cycleGraph_isContained_twistedSquaredPath`,
  `PaperLib.SimpleGraph.isHamiltonian_twistedSquaredPath_iff`
* `PaperLib.SimpleGraph.card_edgeFinset_le_of_isThrackle_twistedCrossing`,
  `PaperLib.SimpleGraph.card_edgeFinset_le_card_of_isTwistedTopological_of_isThrackle`,
  `PaperLib.SimpleGraph.isThrackle_twistedExtremalThrackle`,
  `PaperLib.SimpleGraph.card_edgeFinset_twistedExtremalThrackle`

## References

* [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Graduate Texts in Mathematics 173,
  Springer, doi:10.1007/978-3-662-70107-2.
* [M. Aigner, *Combinatorial theory*][aigner1997] (1997), Classics in Mathematics,
  Springer-Verlag, Berlin, ISBN 3-540-61787-6, doi:10.1007/978-3-642-59101-3, MR1434477.

## Tags

twisted topological graph, plane subgraph, crossing inequality, squared path, Hamiltonian cycle,
thrackle
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

section OrderedHelpers

variable {V : Type*} [LinearOrder V]

private theorem mem_edgeSet_iff_adj_inf_sup {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ G.edgeSet ↔ G.Adj e.inf e.sup := by
  conv_lhs => rw [← PaperLib.Sym2.mk_inf_sup e]
  exact G.mem_edgeSet

private theorem inf_lt_sup_of_mem_edgeSet {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    e.inf < e.sup :=
  (Sym2.inf_le_sup e).lt_of_ne (mem_edgeSet_iff_adj_inf_sup.mp he).ne

private theorem mem_iff_eq_inf_or_eq_sup {e : Sym2 V} {x : V} : x ∈ e ↔ x = e.inf ∨ x = e.sup := by
  conv_lhs => rw [← PaperLib.Sym2.mk_inf_sup e]
  exact Sym2.mem_iff

end OrderedHelpers

/-! ### Product-order chain characterization of plane subgraphs -/

section ProductOrderChain

variable {V : Type*} [LinearOrder V]

/-- The upper-triangular oriented edge set `{p : V × V | p.1 < p.2 ∧ G.Adj p.1 p.2}` of `G`. -/
def upperEdgeSet (G : SimpleGraph V) : Set (V × V) := {p : V × V | p.1 < p.2 ∧ G.Adj p.1 p.2}

/-- Membership characterization for `PaperLib.SimpleGraph.upperEdgeSet`. -/
@[grind =]
theorem mem_upperEdgeSet (G : SimpleGraph V) (p : V × V) :
    p ∈ upperEdgeSet G ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := Iff.rfl

/-- The upper-triangular oriented edge set of the edgeless graph is empty. -/
@[simp]
theorem upperEdgeSet_bot : upperEdgeSet (⊥ : SimpleGraph V) = ∅ := by
  ext p
  simp [mem_upperEdgeSet]

/-- `PaperLib.SimpleGraph.upperEdgeSet` is monotone with respect to subgraph inclusion. -/
@[gcongr]
theorem upperEdgeSet_mono {G H : SimpleGraph V} (h : G ≤ H) :
    upperEdgeSet G ⊆ upperEdgeSet H :=
  fun _ ⟨hlt, hadj⟩ ↦ ⟨hlt, h hadj⟩

/-- A simple graph on a linearly ordered vertex set has edgeless twisted crossing graph if and only
if its upper-triangular oriented edge set `PaperLib.SimpleGraph.upperEdgeSet G` is a chain under
the componentwise product partial order on `V × V`. -/
theorem twistedCrossing_eq_bot_iff_isChain (G : SimpleGraph V) :
    twistedCrossing G = ⊥ ↔ IsChain (· ≤ ·) (upperEdgeSet G) := by
  rw [eq_bot_iff_forall_not_adj]
  constructor
  · -- Step 1: A crossing-free edge set cannot have incomparable pairs in `upperEdgeSet G`.
    rintro hbot ⟨u₁, v₁⟩ ⟨hu₁, ha₁⟩ ⟨u₂, v₂⟩ ⟨hu₂, ha₂⟩ _
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · refine .inl ⟨hlt.le, le_of_not_gt fun hv ↦ hbot s(u₁, v₁) s(u₂, v₂) ?_⟩
      rw [twistedCrossing_adj]
      exact ⟨G.mem_edgeSet.mpr ha₁, G.mem_edgeSet.mpr ha₂,
        (PaperLib.Sym2.isNested_mk_iff_of_lt hu₁ hu₂).mpr (.inl ⟨hlt, hv⟩)⟩
    · exact (le_total v₁ v₂).imp (fun hv ↦ ⟨le_rfl, hv⟩) (fun hv ↦ ⟨le_rfl, hv⟩)
    · refine .inr ⟨hgt.le, le_of_not_gt fun hv ↦ hbot s(u₁, v₁) s(u₂, v₂) ?_⟩
      rw [twistedCrossing_adj]
      exact ⟨G.mem_edgeSet.mpr ha₁, G.mem_edgeSet.mpr ha₂,
        (PaperLib.Sym2.isNested_mk_iff_of_lt hu₁ hu₂).mpr (.inr ⟨hgt, hv⟩)⟩
  · -- Step 2: Any pair of strictly nested edges yields an incomparable pair in `upperEdgeSet G`.
    intro hchain e f hadj
    rw [twistedCrossing_adj] at hadj
    rcases hadj with ⟨he, hf, hnest⟩
    have hp : (e.inf, e.sup) ∈ upperEdgeSet G :=
      ⟨inf_lt_sup_of_mem_edgeSet he, mem_edgeSet_iff_adj_inf_sup.mp he⟩
    have hq : (f.inf, f.sup) ∈ upperEdgeSet G :=
      ⟨inf_lt_sup_of_mem_edgeSet hf, mem_edgeSet_iff_adj_inf_sup.mp hf⟩
    rcases PaperLib.Sym2.isNested_iff.mp hnest with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
    · rcases hchain hp hq (fun h ↦ h1.ne (congrArg Prod.fst h)) with ⟨_, hle⟩ | ⟨hle, _⟩
      exacts [h3.not_ge hle, h1.not_ge hle]
    · rcases hchain hp hq (fun h ↦ h1.ne' (congrArg Prod.fst h)) with ⟨hle, _⟩ | ⟨_, hle⟩
      exacts [h1.not_ge hle, h3.not_ge hle]

end ProductOrderChain

/-! ### Anti-diagonal clique partition on `Fin n` -/

section AntidiagonalFibers

variable {n : ℕ}

/-- The anti-diagonal edge set of `G : SimpleGraph (Fin n)` at endpoint sum `s : ℕ`. -/
def twistedAntidiagSet (G : SimpleGraph (Fin n)) (s : ℕ) : Set (Sym2 (Fin n)) :=
  {e ∈ G.edgeSet | e.inf.val + e.sup.val = s}

/-- Membership characterization for `PaperLib.SimpleGraph.twistedAntidiagSet`. -/
@[grind =]
theorem mem_twistedAntidiagSet (G : SimpleGraph (Fin n)) (s : ℕ) (e : Sym2 (Fin n)) :
    e ∈ twistedAntidiagSet G s ↔ e ∈ G.edgeSet ∧ e.inf.val + e.sup.val = s := Iff.rfl

/-- The anti-diagonal edge set of the edgeless graph is empty. -/
@[simp]
theorem twistedAntidiagSet_bot (s : ℕ) :
    twistedAntidiagSet (⊥ : SimpleGraph (Fin n)) s = ∅ := by
  ext e
  simp [mem_twistedAntidiagSet]

/-- `PaperLib.SimpleGraph.twistedAntidiagSet` is monotone with respect to subgraph inclusion. -/
@[gcongr]
theorem twistedAntidiagSet_mono {G H : SimpleGraph (Fin n)} (h : G ≤ H) (s : ℕ) :
    twistedAntidiagSet G s ⊆ twistedAntidiagSet H s :=
  fun _ ⟨he, hs⟩ ↦ ⟨edgeSet_mono h he, hs⟩

/-- Finite anti-diagonal edge fiber of `G : SimpleGraph (Fin n)` at endpoint sum `s : ℕ`. -/
def twistedAntidiagFiber (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : ℕ) :
    Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter (fun e ↦ e.inf.val + e.sup.val = s)

/-- Membership characterization for `PaperLib.SimpleGraph.twistedAntidiagFiber`. -/
@[grind =]
theorem mem_twistedAntidiagFiber (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : ℕ)
    (e : Sym2 (Fin n)) :
    e ∈ twistedAntidiagFiber G s ↔ e ∈ G.edgeSet ∧ e.inf.val + e.sup.val = s := by
  simp [twistedAntidiagFiber]

/-- Coercion of `PaperLib.SimpleGraph.twistedAntidiagFiber` to `Set` recovers
`PaperLib.SimpleGraph.twistedAntidiagSet`. -/
@[simp, norm_cast]
theorem coe_twistedAntidiagFiber (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : ℕ) :
    (twistedAntidiagFiber G s : Set (Sym2 (Fin n))) = twistedAntidiagSet G s := by
  ext e
  simp [mem_twistedAntidiagFiber, mem_twistedAntidiagSet]

/-- The finite anti-diagonal edge fiber of the edgeless graph is empty. -/
@[simp]
theorem twistedAntidiagFiber_bot (s : ℕ) :
    twistedAntidiagFiber (⊥ : SimpleGraph (Fin n)) s = ∅ := by
  ext e
  simp [mem_twistedAntidiagFiber]

/-- `PaperLib.SimpleGraph.twistedAntidiagFiber` is monotone with respect to subgraph inclusion. -/
@[gcongr]
theorem twistedAntidiagFiber_mono {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : G ≤ H) (s : ℕ) :
    twistedAntidiagFiber G s ⊆ twistedAntidiagFiber H s := by
  intro e he
  rw [mem_twistedAntidiagFiber] at he ⊢
  exact ⟨edgeSet_mono h he.1, he.2⟩

/-- Each anti-diagonal edge set `PaperLib.SimpleGraph.twistedAntidiagSet G s` is a clique in
`twistedCrossing G`. -/
theorem isClique_twistedAntidiagSet (G : SimpleGraph (Fin n)) (s : ℕ) :
    (twistedCrossing G).IsClique (twistedAntidiagSet G s) := by
  rintro e ⟨he, hse⟩ f ⟨hf, hsf⟩ hef
  have he_lt : e.inf < e.sup := inf_lt_sup_of_mem_edgeSet he
  have hf_lt : f.inf < f.sup := inf_lt_sup_of_mem_edgeSet hf
  have hinf_ne : e.inf.val ≠ f.inf.val := fun hval ↦
    hef (Sym2.inf_eq_inf_and_sup_eq_sup.mp ⟨Fin.ext hval, Fin.ext (by omega)⟩)
  rw [twistedCrossing_adj]
  refine ⟨he, hf, PaperLib.Sym2.isNested_iff.mpr ?_⟩
  rcases lt_or_gt_of_ne hinf_ne with hlt | hgt
  · exact .inl ⟨Fin.lt_def.mpr hlt, hf_lt, Fin.lt_def.mpr (by omega)⟩
  · exact .inr ⟨Fin.lt_def.mpr hgt, he_lt, Fin.lt_def.mpr (by omega)⟩

/-- Each finite anti-diagonal fiber `PaperLib.SimpleGraph.twistedAntidiagFiber G s` is a clique in
`twistedCrossing G`. -/
theorem isClique_twistedAntidiagFiber (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : ℕ) :
    (twistedCrossing G).IsClique (twistedAntidiagFiber G s) := by
  rw [coe_twistedAntidiagFiber]
  exact isClique_twistedAntidiagSet G s

/-- On `Fin n` with `2 ≤ n`, the endpoint sum `e.inf.val + e.sup.val` of every edge `e` of `G`
lies in `[1, 2 * n - 3]`. -/
theorem one_le_and_inf_add_sup_le_of_mem_edgeSet (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    {e : Sym2 (Fin n)} (he : e ∈ G.edgeSet) :
    1 ≤ e.inf.val + e.sup.val ∧ e.inf.val + e.sup.val ≤ 2 * n - 3 := by
  have hlt : e.inf.val < e.sup.val := Fin.lt_def.mp (inf_lt_sup_of_mem_edgeSet he)
  have : e.sup.val < n := e.sup.isLt
  omega

end AntidiagonalFibers

/-! ### Linear and quadratic crossing inequalities and maximum plane edge bound -/

section CrossingInequalities

private theorem two_mul_choose_two_add_self : ∀ k : ℕ, 2 * k.choose 2 + k = k ^ 2
  | 0 => rfl
  | k + 1 => by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    have ih := two_mul_choose_two_add_self k
    calc 2 * (k + k.choose 2) + (k + 1) = (2 * k.choose 2 + k) + (2 * k + 1) := by ring
      _ = k ^ 2 + (2 * k + 1) := by rw [ih]
      _ = (k + 1) ^ 2 := by ring

private theorem le_choose_two_add_one (k : ℕ) : k ≤ k.choose 2 + 1 := by
  rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · have hsq := two_mul_choose_two_add_self (k + 1 + 1 + 1)
    have hmul : 3 * (k + 1 + 1 + 1) ≤ (k + 1 + 1 + 1) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

private theorem card_inter_sym2_of_isClique {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] {S : Finset α} (hS : H.IsClique (S : Set α)) :
    (H.edgeFinset ∩ S.sym2).card = S.card.choose 2 := by
  have hmap := congrArg Finset.card (H.map_edgeFinset_induce (s := (S : Set α)))
  rw [Finset.card_map, Finset.toFinset_coe] at hmap
  have htop : H.induce (S : Set α) = ⊤ := induce_eq_top.mpr hS
  have hnat :
      Nat.card (H.induce (S : Set α)).edgeSet = Nat.card (⊤ : SimpleGraph (S : Set α)).edgeSet :=
    Nat.card_congr ((htop ▸ _root_.SimpleGraph.Iso.refl : H.induce (S : Set α) ≃g ⊤).mapEdgeSet)
  have hScard : Fintype.card (S : Set α) = S.card :=
    (Set.toFinset_card (S : Set α)).symm.trans (congrArg Finset.card (Finset.toFinset_coe S))
  rw [← hmap, edgeFinset, Set.toFinset_card, Fintype.card_eq_nat_card, hnat,
    Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two, hScard]

private theorem sum_card_twistedAntidiagFiber {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ∑ k : Fin (2 * n - 3), (twistedAntidiagFiber G (k.val + 1)).card = G.edgeFinset.card := by
  have hdisj : ((Finset.univ : Finset (Fin (2 * n - 3))) : Set (Fin (2 * n - 3))).PairwiseDisjoint
      (fun k ↦ twistedAntidiagFiber G (k.val + 1)) := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun e hei hej ↦ by
      rw [mem_twistedAntidiagFiber] at hei hej
      exact hij (Fin.ext (by omega))
  have hbi : Finset.univ.biUnion (fun k : Fin (2 * n - 3) ↦ twistedAntidiagFiber G (k.val + 1)) =
      G.edgeFinset := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_twistedAntidiagFiber,
      mem_edgeFinset]
    refine ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ?_⟩
    have hb := one_le_and_inf_add_sup_le_of_mem_edgeSet hn he
    exact ⟨⟨e.inf.val + e.sup.val - 1, by omega⟩, he, by dsimp; omega⟩
  rw [← Finset.card_biUnion hdisj, hbi]

private theorem sum_choose_two_twistedAntidiagFiber_le {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ∑ k : Fin (2 * n - 3), (twistedAntidiagFiber G (k.val + 1)).card.choose 2 ≤
      (twistedCrossing G).edgeFinset.card := by
  let E : Fin (2 * n - 3) → Finset (Sym2 (Sym2 (Fin n))) :=
    fun k ↦ (twistedCrossing G).edgeFinset ∩ (twistedAntidiagFiber G (k.val + 1)).sym2
  have hcard : ∀ k : Fin (2 * n - 3),
      (twistedAntidiagFiber G (k.val + 1)).card.choose 2 = (E k).card :=
    fun k ↦ (card_inter_sym2_of_isClique (twistedCrossing G)
      (isClique_twistedAntidiagFiber G (k.val + 1))).symm
  have hdisj :
      ((Finset.univ : Finset (Fin (2 * n - 3))) : Set (Fin (2 * n - 3))).PairwiseDisjoint E :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun p hpi hpj ↦ by
      induction p using Sym2.ind with
      | _ e f =>
        have hi := Finset.mem_sym2_iff.mp (Finset.mem_inter.mp hpi).2 e (Sym2.mem_mk_left e f)
        have hj := Finset.mem_sym2_iff.mp (Finset.mem_inter.mp hpj).2 e (Sym2.mem_mk_left e f)
        rw [mem_twistedAntidiagFiber] at hi hj
        exact hij (Fin.ext (by omega))
  have hsub : Finset.univ.biUnion E ⊆ (twistedCrossing G).edgeFinset := fun _ hp ↦
    let ⟨_, _, hpk⟩ := Finset.mem_biUnion.mp hp
    (Finset.mem_inter.mp hpk).1
  calc ∑ k : Fin (2 * n - 3), (twistedAntidiagFiber G (k.val + 1)).card.choose 2
      = ∑ k : Fin (2 * n - 3), (E k).card := Finset.sum_congr rfl fun k _ ↦ hcard k
    _ = (Finset.univ.biUnion E).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (twistedCrossing G).edgeFinset.card := Finset.card_le_card hsub

private theorem card_edgeFinset_add_three_le_fin {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    G.edgeFinset.card + 3 ≤ (twistedCrossing G).edgeFinset.card + 2 * n := by
  have hm := sum_card_twistedAntidiagFiber hn G
  have hcr := sum_choose_two_twistedAntidiagFiber_le G
  have hlin : G.edgeFinset.card ≤ (twistedCrossing G).edgeFinset.card + (2 * n - 3) := by
    calc G.edgeFinset.card
        = ∑ k : Fin (2 * n - 3), (twistedAntidiagFiber G (k.val + 1)).card := hm.symm
      _ ≤ ∑ k : Fin (2 * n - 3), ((twistedAntidiagFiber G (k.val + 1)).card.choose 2 + 1) :=
          Finset.sum_le_sum fun k _ ↦ le_choose_two_add_one _
      _ = (∑ k : Fin (2 * n - 3), (twistedAntidiagFiber G (k.val + 1)).card.choose 2) +
            (2 * n - 3) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
      _ ≤ (twistedCrossing G).edgeFinset.card + (2 * n - 3) := Nat.add_le_add_right hcr _
  omega

private theorem sq_card_edgeFinset_le_fin {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    G.edgeFinset.card ^ 2 ≤
      (2 * n - 3) * (2 * (twistedCrossing G).edgeFinset.card + G.edgeFinset.card) := by
  let f : Fin (2 * n - 3) → ℕ := fun k ↦ (twistedAntidiagFiber G (k.val + 1)).card
  have hm : ∑ k : Fin (2 * n - 3), f k = G.edgeFinset.card := sum_card_twistedAntidiagFiber hn G
  have hcr : ∑ k : Fin (2 * n - 3), (f k).choose 2 ≤ (twistedCrossing G).edgeFinset.card :=
    sum_choose_two_twistedAntidiagFiber_le G
  -- Step 1: Bound `∑ k, (f k) ^ 2` by `2 * cr + m` via `k ^ 2 = 2 * choose k 2 + k`.
  have hsq_sum : ∑ k : Fin (2 * n - 3), (f k) ^ 2 ≤
      2 * (twistedCrossing G).edgeFinset.card + G.edgeFinset.card := by
    calc ∑ k : Fin (2 * n - 3), (f k) ^ 2
        = ∑ k : Fin (2 * n - 3), (2 * (f k).choose 2 + f k) :=
            Finset.sum_congr rfl fun k _ ↦ (two_mul_choose_two_add_self (f k)).symm
      _ = 2 * (∑ k : Fin (2 * n - 3), (f k).choose 2) + ∑ k : Fin (2 * n - 3), f k := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * (twistedCrossing G).edgeFinset.card + G.edgeFinset.card := by
            rw [hm]
            exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcr) _
  -- Step 2: Apply Cauchy-Schwarz (`sq_sum_le_card_mul_sum_sq`) on `Fin (2 * n - 3)`.
  have hcs_nat : (∑ k : Fin (2 * n - 3), f k) ^ 2 ≤
      (2 * n - 3) * ∑ k : Fin (2 * n - 3), (f k) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_id] using hcs
  rw [hm] at hcs_nat
  exact hcs_nat.trans (Nat.mul_le_mul_left (2 * n - 3) hsq_sum)

private theorem exists_weakCrossingIso_fin_of_isTwistedTopological {V : Type*} [Fintype V]
    {G : SimpleGraph V} {C : SimpleGraph (Sym2 V)} (h : IsTwistedTopological G C) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      Iso.IsWeakCrossingIso (_root_.SimpleGraph.Iso.comap e G)
        (twistedCrossing (G.comap e)) C := by
  rcases isTwistedTopological_iff.mp h with ⟨inst, rfl⟩
  let φ := @Fintype.orderIsoFinOfCardEq V inst _ (Fintype.card V) rfl
  let e : Fin (Fintype.card V) ≃ V := φ.toEquiv
  have hmono : @StrictMono (Fin (Fintype.card V)) V _ inst.toPreorder e :=
    @OrderIso.strictMono _ _ _ inst.toPreorder φ
  have hcomap := @comap_twistedCrossing_of_strictMono (Fin (Fintype.card V)) _ V inst G e hmono
  refine ⟨e, Iso.isWeakCrossingIso_iff.mpr fun e₁ e₂ ↦ ?_⟩
  change ((@twistedCrossing V inst G).comap (Sym2.map e)).Adj e₁ e₂ ↔
    (twistedCrossing (G.comap e)).Adj e₁ e₂
  rw [hcomap]

/-- **Linear crossing inequality** for finite twisted topological graphs: if `2 ≤ Fintype.card V`
and `(G, C)` is a twisted topological graph on `V`, then
`G.edgeFinset.card + 3 ≤ C.edgeFinset.card + 2 * Fintype.card V`. -/
theorem card_edgeFinset_add_three_le_of_isTwistedTopological {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : SimpleGraph (Sym2 V)} [DecidableRel C.Adj]
    (hn : 2 ≤ Fintype.card V) (h : IsTwistedTopological G C) :
    G.edgeFinset.card + 3 ≤ C.edgeFinset.card + 2 * Fintype.card V := by
  rcases exists_weakCrossingIso_fin_of_isTwistedTopological h with ⟨e, he⟩
  rw [← (_root_.SimpleGraph.Iso.comap e G).card_edgeFinset_eq,
    ← he.crossingIso.card_edgeFinset_eq]
  exact card_edgeFinset_add_three_le_fin hn (G.comap e)

/-- Subtracted form of the linear crossing inequality for finite twisted topological graphs:
for `2 ≤ Fintype.card V`, `G.edgeFinset.card ≤ C.edgeFinset.card + (2 * Fintype.card V - 3)`. -/
theorem card_edgeFinset_le_add_of_isTwistedTopological {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : SimpleGraph (Sym2 V)} [DecidableRel C.Adj]
    (hn : 2 ≤ Fintype.card V) (h : IsTwistedTopological G C) :
    G.edgeFinset.card ≤ C.edgeFinset.card + (2 * Fintype.card V - 3) := by
  have hlin := card_edgeFinset_add_three_le_of_isTwistedTopological hn h
  omega

/-- **Quadratic crossing inequality** for finite twisted topological graphs: if
`2 ≤ Fintype.card V` and `(G, C)` is a twisted topological graph on `V`, then
`G.edgeFinset.card ^ 2 ≤ (2 * Fintype.card V - 3) * (2 * C.edgeFinset.card + G.edgeFinset.card)`.
-/
theorem sq_card_edgeFinset_le_of_isTwistedTopological {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : SimpleGraph (Sym2 V)} [DecidableRel C.Adj]
    (hn : 2 ≤ Fintype.card V) (h : IsTwistedTopological G C) :
    G.edgeFinset.card ^ 2 ≤
      (2 * Fintype.card V - 3) * (2 * C.edgeFinset.card + G.edgeFinset.card) := by
  rcases exists_weakCrossingIso_fin_of_isTwistedTopological h with ⟨e, he⟩
  rw [← (_root_.SimpleGraph.Iso.comap e G).card_edgeFinset_eq,
    ← he.crossingIso.card_edgeFinset_eq]
  exact sq_card_edgeFinset_le_fin hn (G.comap e)

/-- **Maximum plane edge bound** for finite twisted topological graphs: any crossing-free twisted
topological graph `(G, C)` (`C = ⊥`) on `2 ≤ Fintype.card V` vertices has at most
`2 * Fintype.card V - 3` edges. -/
theorem card_edgeFinset_le_of_isTwistedTopological_of_eq_bot {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : SimpleGraph (Sym2 V)}
    (hn : 2 ≤ Fintype.card V) (h : IsTwistedTopological G C) (hbot : C = ⊥) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - 3 := by
  classical
  have hle := card_edgeFinset_le_add_of_isTwistedTopological hn h
  have hzero : C.edgeFinset.card = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun _ he ↦ by simp [hbot] at he)
  rwa [hzero, zero_add] at hle

/-- On a finite linearly ordered vertex set with `2 ≤ Fintype.card V`, any graph `G` with
`twistedCrossing G = ⊥` has at most `2 * Fintype.card V - 3` edges. -/
theorem card_edgeFinset_le_of_twistedCrossing_eq_bot {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hbot : twistedCrossing G = ⊥) : G.edgeFinset.card ≤ 2 * Fintype.card V - 3 :=
  card_edgeFinset_le_of_isTwistedTopological_of_eq_bot hn (isTwistedTopological_twistedCrossing G)
    hbot

end CrossingInequalities

/-! ### Squared paths and plane Hamiltonian cycles -/

section SquaredPathAndHamiltonian

/-- The squared path graph `P_n^2` on `Fin n`, joining distinct vertices whose indices differ by
at most `2`. -/
@[expose]
def twistedSquaredPath (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.val ≤ j.val + 2 ∧ j.val ≤ i.val + 2
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization in `PaperLib.SimpleGraph.twistedSquaredPath`. -/
@[grind =]
theorem twistedSquaredPath_adj {n : ℕ} (i j : Fin n) :
    (twistedSquaredPath n).Adj i j ↔ i ≠ j ∧ i.val ≤ j.val + 2 ∧ j.val ≤ i.val + 2 :=
  Iff.rfl

/-- Decidability of adjacency in `PaperLib.SimpleGraph.twistedSquaredPath`. -/
instance instDecidableRelTwistedSquaredPathAdj (n : ℕ) :
    DecidableRel (twistedSquaredPath n).Adj :=
  fun i j ↦ inferInstanceAs <| Decidable (i ≠ j ∧ i.val ≤ j.val + 2 ∧ j.val ≤ i.val + 2)

/-- The twisted crossing graph of `PaperLib.SimpleGraph.twistedSquaredPath n` is edgeless for all
`n : ℕ`. -/
@[simp]
theorem twistedCrossing_twistedSquaredPath (n : ℕ) :
    twistedCrossing (twistedSquaredPath n) = ⊥ := by
  rw [eq_bot_iff_forall_not_adj]
  intro e f hadj
  rw [twistedCrossing_adj] at hadj
  rcases hadj with ⟨he, hf, hnest⟩
  have hae := mem_edgeSet_iff_adj_inf_sup.mp he
  have haf := mem_edgeSet_iff_adj_inf_sup.mp hf
  rw [twistedSquaredPath_adj] at hae haf
  rcases PaperLib.Sym2.isNested_iff.mp hnest with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    · have := Fin.lt_def.mp h1
      have := Fin.lt_def.mp h2
      have := Fin.lt_def.mp h3
      omega

/-- For `2 ≤ n`, the squared path `PaperLib.SimpleGraph.twistedSquaredPath n` has `2 * n - 3`
edges, attaining the maximum plane edge bound for twisted topological graphs. -/
theorem card_edgeFinset_twistedSquaredPath {n : ℕ} (hn : 2 ≤ n) :
    (twistedSquaredPath n).edgeFinset.card = 2 * n - 3 := by
  have hle : (twistedSquaredPath n).edgeFinset.card ≤ 2 * n - 3 := by
    simpa only [Fintype.card_fin] using card_edgeFinset_le_of_twistedCrossing_eq_bot
      (G := twistedSquaredPath n) (by simpa only [Fintype.card_fin] using hn)
      (twistedCrossing_twistedSquaredPath n)
  let g : Fin (2 * n - 3) → Sym2 (Fin n) :=
    fun k ↦ s(⟨k.val / 2, by omega⟩, ⟨(k.val + 1) / 2 + 1, by omega⟩)
  have hge : 2 * n - 3 ≤ (twistedSquaredPath n).edgeFinset.card := by
    rw [← Fintype.card_fin (2 * n - 3), ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn g (fun k _ ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_)
    · simp only [Finset.mem_coe, mem_edgeFinset, mem_edgeSet, twistedSquaredPath_adj, g]
      exact ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega, by omega, by omega⟩
    · simp only [g, Sym2.eq_iff, Fin.ext_iff] at heq
      omega
  exact le_antisymm hle hge

/-- For `2 ≤ n`, `PaperLib.SimpleGraph.twistedSquaredPath n` attains equality in the quadratic
crossing inequality `m ^ 2 = (2 * n - 3) * (2 * cr + m)`. -/
theorem sq_card_edgeFinset_twistedSquaredPath_eq {n : ℕ} (hn : 2 ≤ n) :
    (twistedSquaredPath n).edgeFinset.card ^ 2 =
      (2 * n - 3) * (2 * (twistedCrossing (twistedSquaredPath n)).edgeFinset.card +
        (twistedSquaredPath n).edgeFinset.card) := by
  have hzero : (twistedCrossing (twistedSquaredPath n)).edgeFinset.card = 0 :=
    Finset.card_eq_zero.mpr <| Finset.eq_empty_iff_forall_notMem.mpr fun _ he ↦ by
      simp [twistedCrossing_twistedSquaredPath] at he
  rw [card_edgeFinset_twistedSquaredPath hn, hzero]
  ring

/-- The alternating even-ascending / odd-descending permutation of `Fin n`, enumerating all even
indices `0, 2, 4, ...` ascending followed by all odd indices `..., 3, 1` descending. -/
@[expose]
def twistedAltEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun k := if h : 2 * k.val < n then ⟨2 * k.val, h⟩ else ⟨2 * (n - 1 - k.val) + 1, by omega⟩
  invFun v := if v.val % 2 = 0 then ⟨v.val / 2, by omega⟩ else ⟨n - 1 - v.val / 2, by omega⟩
  left_inv k := by
    ext
    dsimp
    split_ifs <;> dsimp at * <;> omega
  right_inv v := by
    by_cases hv : v.val % 2 = 0 <;> simp only [hv, ite_true, ite_false] <;>
      · ext
        split_ifs <;> dsimp <;> omega

/-- Underlying `ℕ` value of `PaperLib.SimpleGraph.twistedAltEquiv n k`. -/
@[simp, grind =]
theorem val_twistedAltEquiv {n : ℕ} (k : Fin n) :
    (twistedAltEquiv n k).val =
      if 2 * k.val < n then 2 * k.val else 2 * (n - 1 - k.val) + 1 := by
  change (dite (2 * k.val < n) _ _ : Fin n).val = _
  split_ifs <;> rfl

/-- Underlying `ℕ` value of `(PaperLib.SimpleGraph.twistedAltEquiv n).symm v`. -/
@[simp, grind =]
theorem val_twistedAltEquiv_symm {n : ℕ} (v : Fin n) :
    ((twistedAltEquiv n).symm v).val =
      if v.val % 2 = 0 then v.val / 2 else n - 1 - v.val / 2 := by
  change (ite (v.val % 2 = 0) _ _ : Fin n).val = _
  split_ifs <;> rfl

/-- The explicit crossing-free cycle graph on `Fin n` obtained by pushing `SimpleGraph.cycleGraph n`
forward along `PaperLib.SimpleGraph.twistedAltEquiv n`. -/
@[expose]
def twistedPlaneCycle (n : ℕ) : SimpleGraph (Fin n) :=
  (cycleGraph n).map (twistedAltEquiv n).toEmbedding

/-- Explicit graph isomorphism `cycleGraph n ≃g twistedPlaneCycle n` via
`PaperLib.SimpleGraph.twistedAltEquiv n`. -/
@[expose]
def twistedPlaneCycleIso (n : ℕ) : cycleGraph n ≃g twistedPlaneCycle n :=
  _root_.SimpleGraph.Iso.map (twistedAltEquiv n) (cycleGraph n)

/-- Evaluation of `PaperLib.SimpleGraph.twistedPlaneCycleIso` on vertices. -/
@[simp]
theorem twistedPlaneCycleIso_apply {n : ℕ} (k : Fin n) :
    twistedPlaneCycleIso n k = twistedAltEquiv n k := rfl

/-- Evaluation of `(PaperLib.SimpleGraph.twistedPlaneCycleIso n).symm` on vertices. -/
@[simp]
theorem twistedPlaneCycleIso_symm_apply {n : ℕ} (v : Fin n) :
    (twistedPlaneCycleIso n).symm v = (twistedAltEquiv n).symm v := rfl

/-- Adjacency characterization in `PaperLib.SimpleGraph.twistedPlaneCycle`. -/
@[simp, grind =]
theorem twistedPlaneCycle_adj {n : ℕ} (u v : Fin n) :
    (twistedPlaneCycle n).Adj u v ↔
      (cycleGraph n).Adj ((twistedAltEquiv n).symm u) ((twistedAltEquiv n).symm v) :=
  (twistedPlaneCycleIso n).symm.map_adj_iff.symm

/-- Decidability of adjacency in `PaperLib.SimpleGraph.twistedPlaneCycle`. -/
instance instDecidableRelTwistedPlaneCycleAdj (n : ℕ) :
    DecidableRel (twistedPlaneCycle n).Adj :=
  fun u v ↦ decidable_of_iff _ (twistedPlaneCycle_adj u v).symm

private theorem val_add_one_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) :
    (a + 1).val = if a.val + 1 < n then a.val + 1 else 0 := by
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show a.val + 1 = n by omega, Nat.mod_self]

private theorem adj_twistedSquaredPath_twistedAltEquiv_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (a : Fin n) :
    (twistedSquaredPath n).Adj (twistedAltEquiv n a) (twistedAltEquiv n (a + 1)) := by
  have hval := val_add_one_fin hn a
  have hne_a : a ≠ a + 1 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [hval] at hv
    split_ifs at hv <;> omega
  rw [twistedSquaredPath_adj]
  refine ⟨(twistedAltEquiv n).injective.ne hne_a, ?_, ?_⟩ <;>
    · rw [val_twistedAltEquiv, val_twistedAltEquiv, hval]
      split_ifs <;> omega

/-- `PaperLib.SimpleGraph.twistedPlaneCycle n` is a subgraph of
`PaperLib.SimpleGraph.twistedSquaredPath n` for every `n : ℕ`. -/
theorem twistedPlaneCycle_le_twistedSquaredPath (n : ℕ) :
    twistedPlaneCycle n ≤ twistedSquaredPath n := by
  change (cycleGraph n).map (twistedAltEquiv n).toEmbedding ≤ twistedSquaredPath n
  rw [map_le_iff_le_comap]
  intro a b hadj
  rcases lt_or_ge n 3 with hn3 | hn3
  · rcases n with _ | _ | _ | n
    · exact a.elim0
    · exact absurd hadj cycleGraph_one_adj
    · rw [comap_adj, Equiv.toEmbedding_apply, Equiv.toEmbedding_apply, twistedSquaredPath_adj]
      have := (twistedAltEquiv 2 a).isLt
      have := (twistedAltEquiv 2 b).isLt
      exact ⟨(twistedAltEquiv 2).injective.ne hadj.ne, by omega, by omega⟩
    · omega
  · have : NeZero n := ⟨by omega⟩
    rw [comap_adj, Equiv.toEmbedding_apply, Equiv.toEmbedding_apply]
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · exact adj_twistedSquaredPath_twistedAltEquiv_add_one hn3 a
    · exact (adj_twistedSquaredPath_twistedAltEquiv_add_one hn3 b).symm

/-- `PaperLib.SimpleGraph.twistedPlaneCycle n` has edgeless twisted crossing graph for every
`n : ℕ`. -/
@[simp]
theorem twistedCrossing_twistedPlaneCycle (n : ℕ) :
    twistedCrossing (twistedPlaneCycle n) = ⊥ :=
  le_bot_iff.mp <| (twistedCrossing_mono (twistedPlaneCycle_le_twistedSquaredPath n)).trans_eq
    (twistedCrossing_twistedSquaredPath n)

/-- `SimpleGraph.cycleGraph n` is contained in `PaperLib.SimpleGraph.twistedSquaredPath n` for all
`n`. -/
theorem cycleGraph_isContained_twistedSquaredPath (n : ℕ) :
    cycleGraph n ⊑ twistedSquaredPath n :=
  ⟨(Copy.ofLE _ _ (twistedPlaneCycle_le_twistedSquaredPath n)).comp
    (twistedPlaneCycleIso n).toCopy⟩

/-- `PaperLib.SimpleGraph.twistedSquaredPath n` is Hamiltonian if and only if `n = 1` or `3 ≤ n`.
-/
theorem isHamiltonian_twistedSquaredPath_iff {n : ℕ} :
    (twistedSquaredPath n).IsHamiltonian ↔ n = 1 ∨ 3 ≤ n := by
  rcases n with _ | _ | _ | n
  · simp [not_isHamiltonian_of_isEmpty]
  · simp [IsHamiltonian.of_card_eq_one (Fintype.card_fin 1)]
  · simp [not_isHamiltonian_of_card_eq_two (Fintype.card_fin 2)]
  · have hn3 : 3 ≤ n + 3 := by omega
    refine ⟨fun _ ↦ .inr hn3, fun _ ↦ ?_⟩
    rw [isHamiltonian_iff_cycleGraph_isContained (by simp [Fintype.card_fin]), Fintype.card_fin]
    exact cycleGraph_isContained_twistedSquaredPath (n + 3)

end SquaredPathAndHamiltonian

/-! ### Conway's thrackle theorem for twisted topological graphs -/

section TwistedThrackle

private theorem isNested_of_isThrackle_twistedCrossing {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (hthr : IsThrackle G (twistedCrossing G)) {e f : Sym2 V}
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hdisj : ∀ x : V, ¬ (x ∈ e ∧ x ∈ f)) :
    PaperLib.Sym2.IsNested e f :=
  ((twistedCrossing_adj G e f).mp (hthr.adj_of_disjoint he hf hdisj)).2.2

private theorem isThrackle_comap_of_strictMono {m n : ℕ} {G : SimpleGraph (Fin n)}
    (hthr : IsThrackle G (twistedCrossing G)) {φ : Fin m → Fin n} (hφ : StrictMono φ) :
    IsThrackle (G.comap φ) (twistedCrossing (G.comap φ)) := by
  refine isThrackle_iff.mpr ⟨isSimpleCrossing_twistedCrossing _, fun e f he hf hdisj ↦ ?_⟩
  have hmem : ∀ d : Sym2 (Fin m), d ∈ (G.comap φ).edgeSet → d.map φ ∈ G.edgeSet :=
    Sym2.ind fun _ _ h ↦ h
  have hdisj' : ∀ y : Fin n, ¬ (y ∈ e.map φ ∧ y ∈ f.map φ) := fun y ⟨hye, hyf⟩ ↦ by
    rw [Sym2.mem_map] at hye hyf
    rcases hye with ⟨x₁, hx₁, rfl⟩
    rcases hyf with ⟨x₂, hx₂, hx⟩
    exact hdisj x₁ ⟨hx₁, hφ.injective hx ▸ hx₂⟩
  rw [twistedCrossing_adj]
  exact ⟨he, hf, (PaperLib.Sym2.IsNested.map_iff_of_strictMono hφ).mp
    (isNested_of_isThrackle_twistedCrossing hthr (hmem e he) (hmem f hf) hdisj')⟩

private theorem card_le_card_comap_of_map_eq {m n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {φ : Fin m → Fin n} {S : Finset (Sym2 (Fin n))} (hS : S ⊆ G.edgeFinset)
    (g : Sym2 (Fin n) → Sym2 (Fin m)) (hg : ∀ e ∈ S, (g e).map φ = e) :
    S.card ≤ (G.comap φ).edgeFinset.card :=
  Finset.card_le_card_of_injOn g
    (fun e he ↦ by
      simp only [Finset.mem_coe, mem_edgeFinset]
      have hmem : (g e).map φ ∈ G.edgeSet := by
        rw [hg e he]
        exact mem_edgeFinset.mp (hS he)
      exact Sym2.ind (fun _ _ h ↦ h) (g e) hmem)
    (fun e₁ h₁ e₂ h₂ hge ↦ by rw [← hg e₁ h₁, ← hg e₂ h₂, hge])

private theorem card_le_of_injOn_range {α : Type*} (S : Finset α) (k : ℕ) (f : α → ℕ)
    (hf : ∀ x ∈ S, f x < k) (hinj : ∀ x₁ ∈ S, ∀ x₂ ∈ S, f x₁ = f x₂ → x₁ = x₂) :
    S.card ≤ k := by
  rw [← Finset.card_range k]
  exact Finset.card_le_card_of_injOn f
    (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (hf x hx)))
    (fun x₁ h₁ x₂ h₂ h ↦ hinj x₁ h₁ x₂ h₂ h)

private theorem sup_lt_of_thrackle_adj_zero {n : ℕ} {G : SimpleGraph (Fin n)}
    (hthr : IsThrackle G (twistedCrossing G)) {z b : Fin n} (hz_lt_b : z < b) (hzb : G.Adj z b)
    {e : Sym2 (Fin n)} (he : e ∈ G.edgeSet) (hz_lt_inf : z < e.inf) (hib : e.inf ≠ b)
    (hsb : e.sup ≠ b) : e.sup < b := by
  have he_lt : e.inf < e.sup := inf_lt_sup_of_mem_edgeSet he
  have hdisj : ∀ x : Fin n, ¬ (x ∈ s(z, b) ∧ x ∈ e) := fun x ⟨hx1, hx2⟩ ↦ by
    rw [Sym2.mem_iff] at hx1
    rw [mem_iff_eq_inf_or_eq_sup] at hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with hx | hx
    exacts [hz_lt_inf.ne hx, (hz_lt_inf.trans he_lt).ne hx, hib hx.symm, hsb hx.symm]
  have hnest := isNested_of_isThrackle_twistedCrossing hthr (G.mem_edgeSet.mpr hzb) he hdisj
  rw [← PaperLib.Sym2.mk_inf_sup e] at hnest
  rcases (PaperLib.Sym2.isNested_mk_iff_of_lt hz_lt_b he_lt).mp hnest with
      ⟨_, hlt⟩ | ⟨hlt, _⟩
  exacts [hlt, absurd hlt hz_lt_inf.not_gt]

private theorem thrackle_edge_trichotomy {n : ℕ} {G : SimpleGraph (Fin n)}
    (hthr : IsThrackle G (twistedCrossing G)) {z b₁ b₂ : Fin n} (hz : z.val = 0)
    (hb₁_adj : G.Adj z b₁) (hb₂_adj : G.Adj z b₂) (hb₁_lt_b₂ : b₁ < b₂)
    (hmin : ∀ w : Fin n, G.Adj z w → w = b₁ ∨ b₂ ≤ w) {e : Sym2 (Fin n)} (he : e ∈ G.edgeSet) :
    (e.inf = z ∧ e.sup = b₁) ∨ (e.inf = z ∧ b₂ ≤ e.sup) ∨
      (z < e.inf ∧ e.sup = b₁) ∨ (z < e.inf ∧ e.sup < b₁) ∨ (e.inf = b₁ ∧ e.sup ≤ b₂) := by
  have hz_lt_b₁ : z < b₁ := Fin.lt_def.mpr (hz.symm ▸ Nat.pos_of_ne_zero fun h0 ↦
    hb₁_adj.ne (Fin.ext (hz.trans h0.symm)))
  rcases eq_or_ne e.inf z with hiz | hiz
  · exact (hmin e.sup (hiz ▸ mem_edgeSet_iff_adj_inf_sup.mp he)).imp
      (fun hsb₁ ↦ ⟨hiz, hsb₁⟩) (fun hsb₂ ↦ .inl ⟨hiz, hsb₂⟩)
  · have hz_lt_inf : z < e.inf := Fin.lt_def.mpr (hz.symm ▸ Nat.pos_of_ne_zero fun h0 ↦
      hiz (Fin.ext (h0.trans hz.symm)))
    rcases eq_or_ne e.inf b₁ with hib₁ | hib₁
    · refine .inr (.inr (.inr (.inr ⟨hib₁, ?_⟩)))
      exact (eq_or_ne e.sup b₂).elim Eq.le fun hsb₂ ↦
        (sup_lt_of_thrackle_adj_zero hthr (hz_lt_b₁.trans hb₁_lt_b₂) hb₂_adj he hz_lt_inf
          (hib₁ ▸ hb₁_lt_b₂.ne) hsb₂).le
    · rcases eq_or_ne e.sup b₁ with hsb₁ | hsb₁
      · exact .inr (.inr (.inl ⟨hz_lt_inf, hsb₁⟩))
      · exact .inr (.inr (.inr (.inl ⟨hz_lt_inf,
          sup_lt_of_thrackle_adj_zero hthr hz_lt_b₁ hb₁_adj he hz_lt_inf hib₁ hsb₁⟩)))

private theorem thrackle_fin_dichotomy_empty {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hthr : IsThrackle G (twistedCrossing G)) (z b₁ b₂ : Fin n) :
    G.edgeFinset.filter (fun e ↦ z < e.inf ∧ e.sup < b₁) = ∅ ∨
      G.edgeFinset.filter (fun e ↦ e.inf = b₁ ∧ e.sup ≤ b₂) = ∅ := by
  rw [or_iff_not_imp_left]
  intro hE₁
  rcases Finset.nonempty_iff_ne_empty.mpr hE₁ with ⟨e₁, he₁⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e₂ he₂
  rcases Finset.mem_filter.mp he₁ with ⟨he₁G, _, hs₁⟩
  rcases Finset.mem_filter.mp he₂ with ⟨he₂G, hi₂, _⟩
  have he₁_lt := inf_lt_sup_of_mem_edgeSet (mem_edgeFinset.mp he₁G)
  have he₂_lt := inf_lt_sup_of_mem_edgeSet (mem_edgeFinset.mp he₂G)
  have hsep : e₁.sup < e₂.inf := hi₂ ▸ hs₁
  have hdisj : ∀ x : Fin n, ¬ (x ∈ e₁ ∧ x ∈ e₂) := fun x ⟨hx1, hx2⟩ ↦ by
    rw [mem_iff_eq_inf_or_eq_sup] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with hx | hx
    exacts [(he₁_lt.trans hsep).ne hx, ((he₁_lt.trans hsep).trans he₂_lt).ne hx,
      hsep.ne hx, (hsep.trans he₂_lt).ne hx]
  rcases PaperLib.Sym2.isNested_iff.mp (isNested_of_isThrackle_twistedCrossing hthr
      (mem_edgeFinset.mp he₁G) (mem_edgeFinset.mp he₂G) hdisj) with ⟨_, _, h3⟩ | ⟨h1, _, _⟩
  exacts [lt_asymm (hsep.trans he₂_lt) h3, lt_asymm (he₁_lt.trans hsep) h1]

private theorem thrackle_fin_card_S_ge_le {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (z b₂ : Fin n) :
    (G.edgeFinset.filter (fun e ↦ e.inf = z ∧ b₂ ≤ e.sup)).card ≤ n - b₂.val :=
  card_le_of_injOn_range _ (n - b₂.val) (fun e ↦ e.sup.val - b₂.val)
    (fun e he ↦ by have := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp he).2.2; omega)
    (fun e₁ h₁ e₂ h₂ hval ↦ by
      rcases Finset.mem_filter.mp h₁ with ⟨_, hi₁, hs₁⟩
      rcases Finset.mem_filter.mp h₂ with ⟨_, hi₂, hs₂⟩
      have := Fin.le_iff_val_le_val.mp hs₁
      have := Fin.le_iff_val_le_val.mp hs₂
      exact Sym2.inf_eq_inf_and_sup_eq_sup.mp ⟨hi₁.trans hi₂.symm, Fin.ext (by omega)⟩)

private theorem thrackle_fin_step_empty_low {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {z b₁ b₂ : Fin n} (hb₁_pos : 1 ≤ b₁.val)
    (hb₁₂ : b₁.val < b₂.val)
    (hedge : ∀ e ∈ G.edgeSet, (e.inf = z ∧ e.sup = b₁) ∨ (e.inf = z ∧ b₂ ≤ e.sup) ∨
      (z < e.inf ∧ e.sup = b₁) ∨ (z < e.inf ∧ e.sup < b₁) ∨ (e.inf = b₁ ∧ e.sup ≤ b₂))
    (hE₁_emp : G.edgeFinset.filter (fun e ↦ z < e.inf ∧ e.sup < b₁) = ∅) :
    G.edgeFinset.card ≤ n := by
  let S₀ : Finset (Sym2 (Fin n)) := {s(z, b₁)}
  let B := G.edgeFinset.filter (fun e ↦ z < e.inf ∧ e.sup = b₁)
  let E₂ := G.edgeFinset.filter (fun e ↦ e.inf = b₁ ∧ e.sup ≤ b₂)
  let S_ge := G.edgeFinset.filter (fun e ↦ e.inf = z ∧ b₂ ≤ e.sup)
  have hsub : G.edgeFinset ⊆ S₀ ∪ B ∪ E₂ ∪ S_ge := fun e he ↦ by
    rcases hedge e (mem_edgeFinset.mp he) with ⟨h1, h2⟩ | h | h | h | h
    · have heq : e = s(z, b₁) := (PaperLib.Sym2.mk_inf_sup e).symm.trans (by rw [h1, h2])
      simp [S₀, heq]
    · simp [S_ge, he, h]
    · simp [B, he, h]
    · exact absurd (hE₁_emp ▸ Finset.mem_filter.mpr ⟨he, h⟩) (Finset.notMem_empty e)
    · simp [E₂, he, h]
  have hB : B.card ≤ b₁.val - 1 :=
    card_le_of_injOn_range B (b₁.val - 1) (fun e ↦ e.inf.val - 1)
      (fun e he ↦ by
        rcases Finset.mem_filter.mp he with ⟨heG, hzi, hsb⟩
        have := Fin.lt_def.mp (hsb ▸ inf_lt_sup_of_mem_edgeSet (mem_edgeFinset.mp heG))
        have := Fin.lt_def.mp hzi
        omega)
      (fun e₁ h₁ e₂ h₂ hval ↦ by
        rcases Finset.mem_filter.mp h₁ with ⟨_, hzi₁, hs₁⟩
        rcases Finset.mem_filter.mp h₂ with ⟨_, hzi₂, hs₂⟩
        have := Fin.lt_def.mp hzi₁
        have := Fin.lt_def.mp hzi₂
        exact Sym2.inf_eq_inf_and_sup_eq_sup.mp ⟨Fin.ext (by omega), hs₁.trans hs₂.symm⟩)
  have hE₂ : E₂.card ≤ b₂.val - b₁.val :=
    card_le_of_injOn_range E₂ (b₂.val - b₁.val) (fun e ↦ e.sup.val - (b₁.val + 1))
      (fun e he ↦ by
        rcases Finset.mem_filter.mp he with ⟨heG, hib, hsb⟩
        have := Fin.lt_def.mp (hib ▸ inf_lt_sup_of_mem_edgeSet (mem_edgeFinset.mp heG))
        have := Fin.le_iff_val_le_val.mp hsb
        omega)
      (fun e₁ h₁ e₂ h₂ hval ↦ by
        rcases Finset.mem_filter.mp h₁ with ⟨he₁G, hi₁, _⟩
        rcases Finset.mem_filter.mp h₂ with ⟨he₂G, hi₂, _⟩
        have := Fin.lt_def.mp (hi₁ ▸ inf_lt_sup_of_mem_edgeSet (mem_edgeFinset.mp he₁G))
        have := Fin.lt_def.mp (hi₂ ▸ inf_lt_sup_of_mem_edgeSet (mem_edgeFinset.mp he₂G))
        exact Sym2.inf_eq_inf_and_sup_eq_sup.mp ⟨hi₁.trans hi₂.symm, Fin.ext (by omega)⟩)
  have hS_ge : S_ge.card ≤ n - b₂.val := thrackle_fin_card_S_ge_le (G := G) z b₂
  have : b₂.val < n := b₂.isLt
  have htot : G.edgeFinset.card ≤ S₀.card + B.card + E₂.card + S_ge.card :=
    (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
      Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _
  have hS₀ : S₀.card = 1 := Finset.card_singleton _
  omega

private theorem thrackle_fin_step_empty_mid {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hthr : IsThrackle G (twistedCrossing G)) {z b₁ b₂ : Fin n}
    (hb₁₂ : b₁.val < b₂.val)
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      IsThrackle H (twistedCrossing H) → H.edgeFinset.card ≤ m)
    (hedge : ∀ e ∈ G.edgeSet, (e.inf = z ∧ e.sup = b₁) ∨ (e.inf = z ∧ b₂ ≤ e.sup) ∨
      (z < e.inf ∧ e.sup = b₁) ∨ (z < e.inf ∧ e.sup < b₁) ∨ (e.inf = b₁ ∧ e.sup ≤ b₂))
    (hE₂_emp : G.edgeFinset.filter (fun e ↦ e.inf = b₁ ∧ e.sup ≤ b₂) = ∅) :
    G.edgeFinset.card ≤ n := by
  let F_le := G.edgeFinset.filter (fun e ↦ e.sup ≤ b₁)
  let S_ge := G.edgeFinset.filter (fun e ↦ e.inf = z ∧ b₂ ≤ e.sup)
  have hsub : G.edgeFinset ⊆ F_le ∪ S_ge := fun e he ↦ by
    rcases hedge e (mem_edgeFinset.mp he) with ⟨_, h2⟩ | h | ⟨_, h2⟩ | ⟨_, h2⟩ | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h2.le⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h2.le⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h2.le⟩)
    · exact absurd (hE₂_emp ▸ Finset.mem_filter.mpr ⟨he, h⟩) (Finset.notMem_empty e)
  have : b₂.val < n := b₂.isLt
  let ι₁ : Fin (b₁.val + 1) → Fin n := fun k ↦ ⟨k.val, by omega⟩
  have hι₁ : StrictMono ι₁ := fun a b hab ↦ Fin.lt_def.mpr (Fin.lt_def.mp hab)
  have ih_le := ih (b₁.val + 1) (by omega) (G.comap ι₁) (isThrackle_comap_of_strictMono hthr hι₁)
  let g₁ : Sym2 (Fin n) → Sym2 (Fin (b₁.val + 1)) := fun e ↦
    if h : e.sup.val ≤ b₁.val then
      s(⟨e.inf.val, Nat.lt_succ_of_le ((Fin.le_iff_val_le_val.mp (Sym2.inf_le_sup e)).trans h)⟩,
        ⟨e.sup.val, Nat.lt_succ_of_le h⟩)
    else s(⟨0, by omega⟩, ⟨0, by omega⟩)
  have hF_le : F_le.card ≤ (G.comap ι₁).edgeFinset.card :=
    card_le_card_comap_of_map_eq G (Finset.filter_subset _ _) g₁ fun e he ↦ by
      have hle : e.sup.val ≤ b₁.val := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp he).2
      dsimp only [g₁]
      split_ifs
      simp only [Sym2.map_mk]
      exact (congrArg₂ (fun a b ↦ s(a, b)) (Fin.ext rfl) (Fin.ext rfl)).trans
        (PaperLib.Sym2.mk_inf_sup e)
  have hS_ge : S_ge.card ≤ n - b₂.val := thrackle_fin_card_S_ge_le (G := G) z b₂
  have htot := (Finset.card_le_card hsub).trans (Finset.card_union_le F_le S_ge)
  omega

private theorem thrackle_fin_step_of_two_le_deg {n : ℕ} (hn3 : 3 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hthr : IsThrackle G (twistedCrossing G))
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      IsThrackle H (twistedCrossing H) → H.edgeFinset.card ≤ m)
    (hd : 1 < (G.neighborFinset ⟨0, by omega⟩).card) : G.edgeFinset.card ≤ n := by
  -- Step 1: Select the smallest two neighbors `b₁ < b₂` of `z = 0`.
  let z : Fin n := ⟨0, by omega⟩
  let N₀ : Finset (Fin n) := G.neighborFinset z
  have hd' : 1 < N₀.card := hd
  have hN₀_ne : N₀.Nonempty := Finset.card_pos.mp (by omega)
  let b₁ : Fin n := N₀.min' hN₀_ne
  have hb₁_mem : b₁ ∈ N₀ := Finset.min'_mem N₀ hN₀_ne
  have hN₀'_ne : (N₀.erase b₁).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb₁_mem]; omega)
  let b₂ : Fin n := (N₀.erase b₁).min' hN₀'_ne
  have hb₂_erase : b₂ ∈ N₀.erase b₁ := Finset.min'_mem _ hN₀'_ne
  have hb₁_lt_b₂ : b₁ < b₂ :=
    (Finset.min'_le N₀ b₂ (Finset.mem_erase.mp hb₂_erase).2).lt_of_ne
      (Finset.mem_erase.mp hb₂_erase).1.symm
  have hz_adj_b₁ : G.Adj z b₁ := (mem_neighborFinset G z b₁).mp hb₁_mem
  have hz_adj_b₂ : G.Adj z b₂ := (mem_neighborFinset G z b₂).mp (Finset.mem_erase.mp hb₂_erase).2
  have hmin : ∀ w : Fin n, G.Adj z w → w = b₁ ∨ b₂ ≤ w := fun w hw ↦
    (eq_or_ne w b₁).imp_right fun hne ↦
      Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨hne, (mem_neighborFinset G z w).mpr hw⟩)
  -- Step 2: Classify every edge of `G` and apply the low/mid emptiness dichotomy.
  have hedge := fun e (he : e ∈ G.edgeSet) ↦
    thrackle_edge_trichotomy hthr (z := z) rfl hz_adj_b₁ hz_adj_b₂ hb₁_lt_b₂ hmin he
  have hb₁_pos : 1 ≤ b₁.val := Nat.pos_of_ne_zero fun h0 ↦ hz_adj_b₁.ne (Fin.ext h0.symm)
  have hb₁₂_val : b₁.val < b₂.val := Fin.lt_def.mp hb₁_lt_b₂
  -- Step 3: Dispatch to either the direct partition bound (`E₁ = ∅`) or induction on `[b₁ + 1]`.
  rcases thrackle_fin_dichotomy_empty hthr z b₁ b₂ with hE₁_emp | hE₂_emp
  · exact thrackle_fin_step_empty_low hb₁_pos hb₁₂_val hedge hE₁_emp
  · exact thrackle_fin_step_empty_mid hthr hb₁₂_val ih hedge hE₂_emp

private theorem thrackle_fin_step_of_deg_le_one {n : ℕ} (hn3 : 3 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hthr : IsThrackle G (twistedCrossing G))
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      IsThrackle H (twistedCrossing H) → H.edgeFinset.card ≤ m)
    (hd : (G.neighborFinset ⟨0, by omega⟩).card ≤ 1) : G.edgeFinset.card ≤ n := by
  let z : Fin n := ⟨0, by omega⟩
  have hd' : (G.neighborFinset z).card ≤ 1 := hd
  let φ : Fin (n - 1) → Fin n := fun k ↦ ⟨k.val + 1, by omega⟩
  have hφ : StrictMono φ :=
    fun a b hab ↦ Fin.lt_def.mpr (Nat.add_lt_add_right (Fin.lt_def.mp hab) 1)
  have ih1 := ih (n - 1) (by omega) (G.comap φ) (isThrackle_comap_of_strictMono hthr hφ)
  have hpart := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (fun e ↦ e.inf = z)
  have hc1 : (G.edgeFinset.filter (fun e ↦ e.inf = z)).card ≤ (G.neighborFinset z).card :=
    Finset.card_le_card_of_injOn Sym2.sup
      (fun e he ↦ by
        rcases Finset.mem_filter.mp he with ⟨heG, hiz⟩
        simp only [Finset.mem_coe, mem_neighborFinset]
        exact hiz ▸ mem_edgeSet_iff_adj_inf_sup.mp (mem_edgeFinset.mp heG))
      (fun e₁ h₁ e₂ h₂ hs ↦ Sym2.inf_eq_inf_and_sup_eq_sup.mp
        ⟨(Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm, hs⟩)
  let g : Sym2 (Fin n) → Sym2 (Fin (n - 1)) :=
    fun e ↦ s(⟨e.inf.val - 1, by omega⟩, ⟨e.sup.val - 1, by omega⟩)
  have hc2 : (G.edgeFinset.filter (fun e ↦ ¬ e.inf = z)).card ≤ (G.comap φ).edgeFinset.card :=
    card_le_card_comap_of_map_eq G (Finset.filter_subset _ _) g fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨heG, hiz⟩
      have hlt := Fin.lt_def.mp (inf_lt_sup_of_mem_edgeSet (mem_edgeFinset.mp heG))
      have hpos : 0 < e.inf.val := Nat.pos_of_ne_zero fun h0 ↦ hiz (Fin.ext h0)
      simp only [g, Sym2.map_mk]
      exact (congrArg₂ (fun a b ↦ s(a, b))
        (Fin.ext (by dsimp [φ]; omega)) (Fin.ext (by dsimp [φ]; omega))).trans
          (PaperLib.Sym2.mk_inf_sup e)
  omega

/-- On `Fin n`, every graph `G` that forms a thrackle with its standard twisted crossing graph
`twistedCrossing G` has at most `n` edges. -/
theorem card_edgeFinset_le_of_isThrackle_twistedCrossing {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hthr : IsThrackle G (twistedCrossing G)) :
    G.edgeFinset.card ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 3 with hn3 | hn3
    · have hc := G.card_edgeFinset_le_card_choose_two
      rw [Fintype.card_fin] at hc
      rcases n with _ | _ | _ | n <;> dsimp [Nat.choose] at hc <;> omega
    · rcases le_or_gt (G.neighborFinset ⟨0, by omega⟩).card 1 with hd | hd
      · exact thrackle_fin_step_of_deg_le_one hn3 G hthr ih hd
      · exact thrackle_fin_step_of_two_le_deg hn3 G hthr ih hd

/-- **Conway's thrackle theorem for twisted topological graphs**: every finite twisted topological
graph `(G, C)` that is also a thrackle satisfies `G.edgeFinset.card ≤ Fintype.card V`. -/
theorem card_edgeFinset_le_card_of_isTwistedTopological_of_isThrackle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : SimpleGraph (Sym2 V)}
    (hT : IsTwistedTopological G C) (hthr : IsThrackle G C) :
    G.edgeFinset.card ≤ Fintype.card V := by
  rcases exists_weakCrossingIso_fin_of_isTwistedTopological hT with ⟨e, he⟩
  rw [← (_root_.SimpleGraph.Iso.comap e G).card_edgeFinset_eq]
  exact card_edgeFinset_le_of_isThrackle_twistedCrossing (G.comap e) (he.isThrackle_iff.mpr hthr)

/-- The extremal twisted thrackle graph on `Fin n`, consisting of all star edges incident to `0`
together with the edge `{1, 2}` (when `3 ≤ n`). -/
@[expose]
def twistedExtremalThrackle (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val = 0 ∨ j.val = 0) ∨ (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization in `PaperLib.SimpleGraph.twistedExtremalThrackle`. -/
@[grind =]
theorem twistedExtremalThrackle_adj {n : ℕ} (i j : Fin n) :
    (twistedExtremalThrackle n).Adj i j ↔
      i ≠ j ∧ ((i.val = 0 ∨ j.val = 0) ∨ (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1)) :=
  Iff.rfl

/-- Decidability of adjacency in `PaperLib.SimpleGraph.twistedExtremalThrackle`. -/
instance instDecidableRelTwistedExtremalThrackleAdj (n : ℕ) :
    DecidableRel (twistedExtremalThrackle n).Adj :=
  fun i j ↦ inferInstanceAs <|
    Decidable (i ≠ j ∧
      ((i.val = 0 ∨ j.val = 0) ∨ (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1)))

/-- `PaperLib.SimpleGraph.twistedExtremalThrackle n` forms a thrackle with its standard twisted
crossing graph for every `n : ℕ`. -/
theorem isThrackle_twistedExtremalThrackle (n : ℕ) :
    IsThrackle (twistedExtremalThrackle n) (twistedCrossing (twistedExtremalThrackle n)) := by
  refine isThrackle_iff.mpr ⟨isSimpleCrossing_twistedCrossing _, fun e f he hf hdisj ↦ ?_⟩
  rw [twistedCrossing_adj]
  refine ⟨he, hf, ?_⟩
  have he_lt : e.inf.val < e.sup.val := Fin.lt_def.mp (inf_lt_sup_of_mem_edgeSet he)
  have hf_lt : f.inf.val < f.sup.val := Fin.lt_def.mp (inf_lt_sup_of_mem_edgeSet hf)
  have hae := mem_edgeSet_iff_adj_inf_sup.mp he
  have haf := mem_edgeSet_iff_adj_inf_sup.mp hf
  rw [twistedExtremalThrackle_adj] at hae haf
  have he_cases : e.inf.val = 0 ∨ (e.inf.val = 1 ∧ e.sup.val = 2) := by omega
  have hf_cases : f.inf.val = 0 ∨ (f.inf.val = 1 ∧ f.sup.val = 2) := by omega
  have hne_end {x y : Fin n} (hx : x ∈ e) (hy : y ∈ f) : x ≠ y :=
    fun h ↦ hdisj x ⟨hx, h ▸ hy⟩
  have hne_ii := hne_end (mem_iff_eq_inf_or_eq_sup.mpr (.inl rfl))
    (mem_iff_eq_inf_or_eq_sup.mpr (.inl rfl))
  have hne_si := hne_end (mem_iff_eq_inf_or_eq_sup.mpr (.inr rfl))
    (mem_iff_eq_inf_or_eq_sup.mpr (.inl rfl))
  have hne_ss := hne_end (mem_iff_eq_inf_or_eq_sup.mpr (.inr rfl))
    (mem_iff_eq_inf_or_eq_sup.mpr (.inr rfl))
  have hne_is := hne_end (mem_iff_eq_inf_or_eq_sup.mpr (.inl rfl))
    (mem_iff_eq_inf_or_eq_sup.mpr (.inr rfl))
  rcases he_cases with he0 | ⟨he1, he2⟩ <;> rcases hf_cases with hf0 | ⟨hf1, hf2⟩
  · exact absurd (Fin.ext (he0.trans hf0.symm)) hne_ii
  · have hb1 : e.sup.val ≠ 1 := fun h ↦ hne_si (Fin.ext (h.trans hf1.symm))
    have hb2 : e.sup.val ≠ 2 := fun h ↦ hne_ss (Fin.ext (h.trans hf2.symm))
    exact PaperLib.Sym2.isNested_iff.mpr (.inl ⟨Fin.lt_def.mpr (by omega),
      Fin.lt_def.mpr hf_lt, Fin.lt_def.mpr (by omega)⟩)
  · have hd1 : f.sup.val ≠ 1 := fun h ↦ hne_is (Fin.ext (he1.trans h.symm))
    have hd2 : f.sup.val ≠ 2 := fun h ↦ hne_ss (Fin.ext (he2.trans h.symm))
    exact PaperLib.Sym2.isNested_iff.mpr (.inr ⟨Fin.lt_def.mpr (by omega),
      Fin.lt_def.mpr he_lt, Fin.lt_def.mpr (by omega)⟩)
  · exact absurd (Fin.ext (he1.trans hf1.symm)) hne_ii

/-- For `3 ≤ n`, `PaperLib.SimpleGraph.twistedExtremalThrackle n` has `n` edges, attaining Conway's
thrackle bound for twisted topological graphs. -/
theorem card_edgeFinset_twistedExtremalThrackle {n : ℕ} (hn : 3 ≤ n) :
    (twistedExtremalThrackle n).edgeFinset.card = n := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  let f : Fin n → Sym2 (Fin n) := fun k ↦ if k.val = 0 then s(v₁, v₂) else s(v₀, k)
  have hv₀ : v₀.val = 0 := rfl
  have hv₁ : v₁.val = 1 := rfl
  have hv₂ : v₂.val = 2 := rfl
  have hinj : Function.Injective f := fun k₁ k₂ heq ↦ by
    by_cases h1 : k₁.val = 0 <;> by_cases h2 : k₂.val = 0 <;>
      simp only [f, h1, h2, ite_true, ite_false, Sym2.eq_iff, Fin.ext_iff, hv₀, hv₁, hv₂] at heq <;>
      exact Fin.ext (by omega)
  have himg : Finset.univ.image f = (twistedExtremalThrackle n).edgeFinset := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_edgeFinset]
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk0 : k.val = 0
      · simp only [f, hk0, ite_true, mem_edgeSet, twistedExtremalThrackle_adj, hv₁, hv₂]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; omega, .inr (.inl ⟨trivial, trivial⟩)⟩
      · simp only [f, hk0, ite_false, mem_edgeSet, twistedExtremalThrackle_adj, hv₀]
        exact ⟨fun h ↦ hk0 (congrArg Fin.val h).symm, .inl (.inl trivial)⟩
    · intro he
      have he_lt : e.inf.val < e.sup.val := Fin.lt_def.mp (inf_lt_sup_of_mem_edgeSet he)
      have hae := mem_edgeSet_iff_adj_inf_sup.mp he
      rw [twistedExtremalThrackle_adj] at hae
      rcases (show e.inf.val = 0 ∨ (e.inf.val = 1 ∧ e.sup.val = 2) by omega) with
          he0 | ⟨he1, he2⟩
      · refine ⟨e.sup, ?_⟩
        have hs0 : e.sup.val ≠ 0 := by omega
        simp only [f, hs0, ite_false]
        exact (congrArg (fun a ↦ s(a, e.sup)) (Fin.ext he0.symm)).trans
          (PaperLib.Sym2.mk_inf_sup e)
      · refine ⟨v₀, ?_⟩
        simp only [f, hv₀, ite_true]
        exact (congrArg₂ (fun a b ↦ s(a, b)) (Fin.ext he1.symm) (Fin.ext he2.symm)).trans
          (PaperLib.Sym2.mk_inf_sup e)
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

end TwistedThrackle

section Examples

example : (twistedSquaredPath 4).Adj 0 2 := by decide

example : (twistedPlaneCycle 4).Adj 0 2 := by decide

example : (twistedExtremalThrackle 4).Adj 1 2 := by decide

end Examples

end PaperLib.SimpleGraph
