/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.StatisticalMechanics.DimerModel

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Urban Renewal (Spider Move) and Unique Local Coupling for Finite Dimer Models

This module proves the urban renewal (spider / square move) transformation and its unique
external-edge-preserving local Markov coupling for finite weighted dimer models under standard
Lean axioms:

1. **Graphs and weights**: for a graph `G₀` and a `SimpleGraph.SpiderSite` `(A, B, C, D)` lacking
   direct diamond edges in `G₀`, we construct `SimpleGraph.spiderExpandedGraph` on `V ⊕ Fin 4`
   with weights `ProbabilityTheory.spiderExpandedWeight` (`ν`, unit legs, inner diamond
   `(w, x, y, z)`) and `SimpleGraph.spiderContractedGraph` on `V` with weights
   `ProbabilityTheory.spiderContractedWeight` (`ν` and `(z/Δ, y/Δ, x/Δ, w/Δ)`, `Δ = w * z + x * y`).
2. **Partition function identity**: for `Δ ≠ 0`, `Z(G) = (w * z + x * y) * Z(G')`
   (`ProbabilityTheory.dimerPartitionFn_spiderExpanded`).
3. **Unique local coupling**: `ProbabilityTheory.spiderCouplingKernel` is nonnegative for
   `w, x, y, z ≥ 0`, `Δ > 0` (`ProbabilityTheory.spiderCouplingKernel_nonneg`) and row-stochastic
   for `Δ ≠ 0` (`ProbabilityTheory.sum_spiderCouplingKernel_eq_one`). It induces
   `ProbabilityTheory.spiderCoupling`, which has the expanded and contracted dimer marginals
   (`ProbabilityTheory.spiderCoupling_fst_marginal`,
   `ProbabilityTheory.spiderCoupling_snd_marginal`), preserves external edges
   (`ProbabilityTheory.spiderCoupling_support`), and is unique among external-edge-preserving
   couplings (`ProbabilityTheory.spiderCoupling_unique`).
4. **Concrete witness**: on `⊥ : SimpleGraph (Fin 4)` with `SimpleGraph.SpiderSite.emptyFour`,
   `Z(G_exp) = 1` (`ProbabilityTheory.dimerPartitionFn_spiderExpanded_emptyFour`) and
   `Z(G_con) = (w * z + x * y)⁻¹` (`ProbabilityTheory.dimerPartitionFn_spiderContracted_emptyFour`).

## Main declarations

* `SimpleGraph.SpiderSite`, `SimpleGraph.SpiderSite.outer`,
  `SimpleGraph.SpiderSite.outer_injective`, `SimpleGraph.SpiderSite.emptyFour`.
* `SimpleGraph.spiderExpandedGraph`, `SimpleGraph.spiderExpandedGraph_adj`,
  `SimpleGraph.spiderContractedGraph`, `SimpleGraph.spiderContractedGraph_adj`.
* `ProbabilityTheory.spiderExpandedWeight`, `ProbabilityTheory.spiderContractedWeight`,
  `ProbabilityTheory.externalEdgesExpanded`, `ProbabilityTheory.externalEdgesContracted`.
* `ProbabilityTheory.spiderCouplingKernel`, `ProbabilityTheory.spiderCoupling`,
  `ProbabilityTheory.spiderCouplingKernel_nonneg`,
  `ProbabilityTheory.sum_spiderCouplingKernel_eq_one`,
  `ProbabilityTheory.dimerPartitionFn_spiderExpanded`,
  `ProbabilityTheory.dimerPartitionFn_spiderContracted_ne_zero_iff`,
  `ProbabilityTheory.spiderCoupling_nonneg`, `ProbabilityTheory.spiderCoupling_support`,
  `ProbabilityTheory.spiderCoupling_fst_marginal`,
  `ProbabilityTheory.spiderCoupling_snd_marginal`, `ProbabilityTheory.spiderCoupling_unique`.
* `ProbabilityTheory.dimerPartitionFn_spiderExpanded_emptyFour`,
  `ProbabilityTheory.dimerPartitionFn_spiderContracted_emptyFour`.
-/

public section

open scoped BigOperators

universe u

namespace SimpleGraph

variable {V : Type u}

/-- A spider-move site inside an external graph `G₀`: four pairwise distinct boundary vertices
`A, B, C, D` such that none of the four diamond edges `B--A`, `A--C`, `D--B`, `D--C` belong to
`G₀`. -/
structure SpiderSite (G₀ : SimpleGraph V) where
  /-- First boundary vertex (attached to inner vertex `0`). -/
  A : V
  /-- Second boundary vertex (attached to inner vertex `1`). -/
  B : V
  /-- Third boundary vertex (attached to inner vertex `2`). -/
  C : V
  /-- Fourth boundary vertex (attached to inner vertex `3`). -/
  D : V
  /-- `A ≠ B`. -/
  hAB : A ≠ B
  /-- `A ≠ C`. -/
  hAC : A ≠ C
  /-- `A ≠ D`. -/
  hAD : A ≠ D
  /-- `B ≠ C`. -/
  hBC : B ≠ C
  /-- `B ≠ D`. -/
  hBD : B ≠ D
  /-- `C ≠ D`. -/
  hCD : C ≠ D
  /-- Edge `B--A` is not already in `G₀`. -/
  not_adj_BA : ¬ G₀.Adj B A
  /-- Edge `A--C` is not already in `G₀`. -/
  not_adj_AC : ¬ G₀.Adj A C
  /-- Edge `D--B` is not already in `G₀`. -/
  not_adj_DB : ¬ G₀.Adj D B
  /-- Edge `D--C` is not already in `G₀`. -/
  not_adj_DC : ¬ G₀.Adj D C

namespace SpiderSite

/-- The boundary vertex corresponding to inner index `i : Fin 4`:
`0 ↦ A`, `1 ↦ B`, `2 ↦ C`, `3 ↦ D`. -/
def outer {G₀ : SimpleGraph V} (site : SpiderSite G₀) : Fin 4 → V
  | 0 => site.A | 1 => site.B | 2 => site.C | 3 => site.D

/-- Unfolding formula for `SpiderSite.outer`. -/
theorem outer_def {G₀ : SimpleGraph V} (site : SpiderSite G₀) :
    site.outer = fun i : Fin 4 ↦ match i with
      | 0 => site.A | 1 => site.B | 2 => site.C | 3 => site.D := by
  ext i; fin_cases i <;> rfl

@[simp] theorem outer_zero {G₀ : SimpleGraph V} (site : SpiderSite G₀) :
    site.outer 0 = site.A := by rfl

@[simp] theorem outer_one {G₀ : SimpleGraph V} (site : SpiderSite G₀) :
    site.outer 1 = site.B := by rfl

@[simp] theorem outer_two {G₀ : SimpleGraph V} (site : SpiderSite G₀) :
    site.outer 2 = site.C := by rfl

@[simp] theorem outer_three {G₀ : SimpleGraph V} (site : SpiderSite G₀) :
    site.outer 3 = site.D := by rfl

/-- `SpiderSite.outer` is injective. -/
theorem outer_injective {G₀ : SimpleGraph V} (site : SpiderSite G₀) :
    Function.Injective site.outer := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp [outer, site.hAB, site.hAB.symm, site.hAC, site.hAC.symm, site.hAD, site.hAD.symm,
      site.hBC, site.hBC.symm, site.hBD, site.hBD.symm, site.hCD, site.hCD.symm] at h ⊢

/-- Canonical spider site on the empty graph `⊥ : SimpleGraph (Fin 4)` with boundary vertices
`0, 1, 2, 3`. -/
@[expose] def emptyFour : SpiderSite (⊥ : SimpleGraph (Fin 4)) :=
  ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, id, id, id, id⟩

end SpiderSite

private def innerDiamondAdj (i j : Fin 4) : Prop :=
  s(i, j) = s(1, 0) ∨ s(i, j) = s(0, 2) ∨ s(i, j) = s(3, 1) ∨ s(i, j) = s(3, 2)

/-- The expanded spider graph on `V ⊕ Fin 4`: external edges of `G₀`, four legs attaching `inl A`,
`inl B`, `inl C`, `inl D` to `inr 0`, `inr 1`, `inr 2`, `inr 3`, and the inner diamond edges
`1--0`, `0--2`, `3--1`, `3--2`. -/
def spiderExpandedGraph {G₀ : SimpleGraph V} (site : SpiderSite G₀) : SimpleGraph (V ⊕ Fin 4) where
  Adj a b := match a, b with
    | Sum.inl u, Sum.inl v => G₀.Adj u v
    | Sum.inl u, Sum.inr i => u = site.outer i
    | Sum.inr i, Sum.inl u => u = site.outer i
    | Sum.inr i, Sum.inr j => innerDiamondAdj i j
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact h.symm
    · exact h
    · exact h
    · simpa [innerDiamondAdj, Sym2.eq_swap] using h⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | inl u => exact G₀.loopless.irrefl u h
    | inr i => fin_cases i <;> simp [innerDiamondAdj] at h⟩

/-- Adjacency characterization of `SimpleGraph.spiderExpandedGraph`. -/
theorem spiderExpandedGraph_adj {G₀ : SimpleGraph V} (site : SpiderSite G₀) (a b : V ⊕ Fin 4) :
    (spiderExpandedGraph site).Adj a b ↔ match a, b with
      | Sum.inl u, Sum.inl v => G₀.Adj u v
      | Sum.inl u, Sum.inr i => u = site.outer i
      | Sum.inr i, Sum.inl u => u = site.outer i
      | Sum.inr i, Sum.inr j =>
          s(i, j) = s(1, 0) ∨ s(i, j) = s(0, 2) ∨ s(i, j) = s(3, 1) ∨ s(i, j) = s(3, 2) := by rfl

@[simp] theorem spiderExpandedGraph_adj_inl_inl {G₀ : SimpleGraph V} (site : SpiderSite G₀)
    (u v : V) : (spiderExpandedGraph site).Adj (Sum.inl u) (Sum.inl v) ↔ G₀.Adj u v := by rfl

@[simp] theorem spiderExpandedGraph_adj_inl_inr {G₀ : SimpleGraph V} (site : SpiderSite G₀)
    (u : V) (i : Fin 4) :
    (spiderExpandedGraph site).Adj (Sum.inl u) (Sum.inr i) ↔ u = site.outer i := by rfl

@[simp] theorem spiderExpandedGraph_adj_inr_inl {G₀ : SimpleGraph V} (site : SpiderSite G₀)
    (i : Fin 4) (u : V) :
    (spiderExpandedGraph site).Adj (Sum.inr i) (Sum.inl u) ↔ u = site.outer i := by rfl

@[simp] theorem spiderExpandedGraph_adj_inr_inr {G₀ : SimpleGraph V} (site : SpiderSite G₀)
    (i j : Fin 4) : (spiderExpandedGraph site).Adj (Sum.inr i) (Sum.inr j) ↔
      s(i, j) = s(1, 0) ∨ s(i, j) = s(0, 2) ∨ s(i, j) = s(3, 1) ∨ s(i, j) = s(3, 2) := by rfl

/-- The contracted spider graph on `V`: external edges of `G₀` together with the four direct
diamond edges `B--A`, `A--C`, `D--B`, `D--C`. -/
@[expose]
def spiderContractedGraph {G₀ : SimpleGraph V} (site : SpiderSite G₀) : SimpleGraph V where
  Adj u v := G₀.Adj u v ∨ s(u, v) = s(site.B, site.A) ∨ s(u, v) = s(site.A, site.C) ∨
    s(u, v) = s(site.D, site.B) ∨ s(u, v) = s(site.D, site.C)
  symm := ⟨fun u v h ↦ by
    rcases h with h | h | h | h | h
    · exact Or.inl h.symm
    all_goals rw [Sym2.eq_swap]; tauto⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h | h | h | h
    · exact G₀.loopless.irrefl u h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact site.hAB.symm h
      · exact site.hAB h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact site.hAC h
      · exact site.hAC.symm h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact site.hBD.symm h
      · exact site.hBD h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact site.hCD.symm h
      · exact site.hCD h⟩

/-- Adjacency characterization of `SimpleGraph.spiderContractedGraph`. -/
theorem spiderContractedGraph_adj {G₀ : SimpleGraph V} (site : SpiderSite G₀) (u v : V) :
    (spiderContractedGraph site).Adj u v ↔
      G₀.Adj u v ∨ s(u, v) = s(site.B, site.A) ∨ s(u, v) = s(site.A, site.C) ∨
        s(u, v) = s(site.D, site.B) ∨ s(u, v) = s(site.D, site.C) := by rfl

end SimpleGraph

namespace ProbabilityTheory

section SpiderMove

variable {V : Type u} {G₀ : SimpleGraph V}

/-- Edge weights on the expanded spider graph: external weights `ν` on `G₀`, unit weight `1` on
the four legs, and `(w, x, y, z)` on the inner diamond edges `1--0`, `0--2`, `3--1`, `3--2`. -/
def spiderExpandedWeight (_site : SimpleGraph.SpiderSite G₀) (ν : Sym2 V → ℝ) (w x y z : ℝ) :
    Sym2 (V ⊕ Fin 4) → ℝ :=
  Sym2.lift ⟨fun a b ↦ match a, b with
    | Sum.inl u, Sum.inl v => ν s(u, v)
    | Sum.inl _, Sum.inr _ => 1
    | Sum.inr _, Sum.inl _ => 1
    | Sum.inr i, Sum.inr j =>
        if s(i, j) = s(1, 0) then w
        else if s(i, j) = s(0, 2) then x
        else if s(i, j) = s(3, 1) then y
        else if s(i, j) = s(3, 2) then z else 0,
    fun a b ↦ by dsimp only; cases a <;> cases b <;> simp [Sym2.eq_swap]⟩

/-- Unfolding formula for `ProbabilityTheory.spiderExpandedWeight`. -/
theorem spiderExpandedWeight_def (site : SimpleGraph.SpiderSite G₀) (ν : Sym2 V → ℝ)
    (w x y z : ℝ) :
    spiderExpandedWeight site ν w x y z = Sym2.lift ⟨fun a b ↦ match a, b with
      | Sum.inl u, Sum.inl v => ν s(u, v)
      | Sum.inl _, Sum.inr _ => 1
      | Sum.inr _, Sum.inl _ => 1
      | Sum.inr i, Sum.inr j =>
          if s(i, j) = s(1, 0) then w
          else if s(i, j) = s(0, 2) then x
          else if s(i, j) = s(3, 1) then y
          else if s(i, j) = s(3, 2) then z else 0,
      fun a b ↦ by dsimp only; cases a <;> cases b <;> simp [Sym2.eq_swap]⟩ := by rfl

@[simp] theorem spiderExpandedWeight_inl_inl (site : SimpleGraph.SpiderSite G₀) (ν : Sym2 V → ℝ)
    (w x y z : ℝ) (u v : V) :
    spiderExpandedWeight site ν w x y z s(Sum.inl u, Sum.inl v) = ν s(u, v) := by rfl

@[simp] theorem spiderExpandedWeight_inl_inr (site : SimpleGraph.SpiderSite G₀) (ν : Sym2 V → ℝ)
    (w x y z : ℝ) (u : V) (i : Fin 4) :
    spiderExpandedWeight site ν w x y z s(Sum.inl u, Sum.inr i) = 1 := by rfl

@[simp] theorem spiderExpandedWeight_inr_inl (site : SimpleGraph.SpiderSite G₀) (ν : Sym2 V → ℝ)
    (w x y z : ℝ) (i : Fin 4) (u : V) :
    spiderExpandedWeight site ν w x y z s(Sum.inr i, Sum.inl u) = 1 := by rfl

@[simp] theorem spiderExpandedWeight_10 (site : SimpleGraph.SpiderSite G₀) (ν : Sym2 V → ℝ)
    (w x y z : ℝ) : spiderExpandedWeight site ν w x y z s(Sum.inr 1, Sum.inr 0) = w := by
  rw [spiderExpandedWeight_def]; simp

@[simp] theorem spiderExpandedWeight_02 (site : SimpleGraph.SpiderSite G₀) (ν : Sym2 V → ℝ)
    (w x y z : ℝ) : spiderExpandedWeight site ν w x y z s(Sum.inr 0, Sum.inr 2) = x := by
  rw [spiderExpandedWeight_def]; simp

@[simp] theorem spiderExpandedWeight_31 (site : SimpleGraph.SpiderSite G₀) (ν : Sym2 V → ℝ)
    (w x y z : ℝ) : spiderExpandedWeight site ν w x y z s(Sum.inr 3, Sum.inr 1) = y := by
  rw [spiderExpandedWeight_def]; simp

@[simp] theorem spiderExpandedWeight_32 (site : SimpleGraph.SpiderSite G₀) (ν : Sym2 V → ℝ)
    (w x y z : ℝ) : spiderExpandedWeight site ν w x y z s(Sum.inr 3, Sum.inr 2) = z := by
  rw [spiderExpandedWeight_def]; simp

/-- Edge weights on the contracted spider graph: external weights `ν` on `G₀` and weights
`z/Δ`, `y/Δ`, `x/Δ`, `w/Δ` (`Δ = w z + x y`) on `B--A`, `A--C`, `D--B`, `D--C`. -/
noncomputable def spiderContractedWeight [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (ν : Sym2 V → ℝ) (w x y z : ℝ) (e : Sym2 V) : ℝ :=
  if e = s(site.B, site.A) then z / (w * z + x * y)
  else if e = s(site.A, site.C) then y / (w * z + x * y)
  else if e = s(site.D, site.B) then x / (w * z + x * y)
  else if e = s(site.D, site.C) then w / (w * z + x * y) else ν e

/-- Unfolding formula for `ProbabilityTheory.spiderContractedWeight`. -/
theorem spiderContractedWeight_def [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (ν : Sym2 V → ℝ) (w x y z : ℝ) :
    spiderContractedWeight site ν w x y z = fun e ↦
      if e = s(site.B, site.A) then z / (w * z + x * y)
      else if e = s(site.A, site.C) then y / (w * z + x * y)
      else if e = s(site.D, site.B) then x / (w * z + x * y)
      else if e = s(site.D, site.C) then w / (w * z + x * y) else ν e := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.spiderContractedWeight`. -/
theorem spiderContractedWeight_apply [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (ν : Sym2 V → ℝ) (w x y z : ℝ) (e : Sym2 V) :
    spiderContractedWeight site ν w x y z e =
      if e = s(site.B, site.A) then z / (w * z + x * y)
      else if e = s(site.A, site.C) then y / (w * z + x * y)
      else if e = s(site.D, site.B) then x / (w * z + x * y)
      else if e = s(site.D, site.C) then w / (w * z + x * y) else ν e := by rfl

private lemma site_diamond_ne (site : SimpleGraph.SpiderSite G₀) :
    s(site.B, site.A) ≠ s(site.A, site.C) ∧ s(site.B, site.A) ≠ s(site.D, site.B) ∧
    s(site.B, site.A) ≠ s(site.D, site.C) ∧ s(site.A, site.C) ≠ s(site.D, site.B) ∧
    s(site.A, site.C) ≠ s(site.D, site.C) ∧ s(site.D, site.B) ≠ s(site.D, site.C) := by
  simp [site.hAB, site.hAB.symm, site.hAC, site.hAD, site.hBC, site.hBC.symm, site.hBD,
    site.hCD, site.hCD.symm]

@[simp] theorem spiderContractedWeight_BA [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (ν : Sym2 V → ℝ) (w x y z : ℝ) :
    spiderContractedWeight site ν w x y z s(site.B, site.A) = z / (w * z + x * y) := by
  simp [spiderContractedWeight_apply]

@[simp] theorem spiderContractedWeight_AC [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (ν : Sym2 V → ℝ) (w x y z : ℝ) :
    spiderContractedWeight site ν w x y z s(site.A, site.C) = y / (w * z + x * y) := by
  simp [spiderContractedWeight_apply, (site_diamond_ne site).1.symm]

@[simp] theorem spiderContractedWeight_DB [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (ν : Sym2 V → ℝ) (w x y z : ℝ) :
    spiderContractedWeight site ν w x y z s(site.D, site.B) = x / (w * z + x * y) := by
  have h := site_diamond_ne site; simp [spiderContractedWeight_apply, h.2.1.symm, h.2.2.2.1.symm]

@[simp] theorem spiderContractedWeight_DC [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (ν : Sym2 V → ℝ) (w x y z : ℝ) :
    spiderContractedWeight site ν w x y z s(site.D, site.C) = w / (w * z + x * y) := by
  have h := site_diamond_ne site
  simp [spiderContractedWeight_apply, h.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm]

/-- The external edges (those in `G₀`) of a perfect matching of the expanded spider graph. -/
noncomputable def externalEdgesExpanded (site : SimpleGraph.SpiderSite G₀)
    (M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching) : Finset (Sym2 V) :=
  M.edges.preimage (Sym2.map Sum.inl) (Sym2.map.injective Sum.inl_injective).injOn

/-- Unfolding formula for `ProbabilityTheory.externalEdgesExpanded`. -/
theorem externalEdgesExpanded_def (site : SimpleGraph.SpiderSite G₀)
    (M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching) :
    externalEdgesExpanded site M =
      M.edges.preimage (Sym2.map Sum.inl) (Sym2.map.injective Sum.inl_injective).injOn := by rfl

/-- Membership characterization for `ProbabilityTheory.externalEdgesExpanded`. -/
@[simp] theorem mem_externalEdgesExpanded_iff (site : SimpleGraph.SpiderSite G₀)
    (M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching) (e : Sym2 V) :
    e ∈ externalEdgesExpanded site M ↔ Sym2.map Sum.inl e ∈ M.edges := by
  rw [externalEdgesExpanded_def, Finset.mem_preimage]

/-- The external edges (those in `G₀`) of a perfect matching of the contracted spider graph. -/
def externalEdgesContracted [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching) : Finset (Sym2 V) :=
  M'.edges.filter fun e ↦ e ≠ s(site.B, site.A) ∧ e ≠ s(site.A, site.C) ∧
    e ≠ s(site.D, site.B) ∧ e ≠ s(site.D, site.C)

/-- Unfolding formula for `ProbabilityTheory.externalEdgesContracted`. -/
theorem externalEdgesContracted_def [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching) :
    externalEdgesContracted site M' = M'.edges.filter fun e ↦ e ≠ s(site.B, site.A) ∧
      e ≠ s(site.A, site.C) ∧ e ≠ s(site.D, site.B) ∧ e ≠ s(site.D, site.C) := by rfl

/-- Membership characterization for `ProbabilityTheory.externalEdgesContracted`. -/
@[simp] theorem mem_externalEdgesContracted_iff [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching) (e : Sym2 V) :
    e ∈ externalEdgesContracted site M' ↔ e ∈ M'.edges ∧ e ≠ s(site.B, site.A) ∧
      e ≠ s(site.A, site.C) ∧ e ≠ s(site.D, site.B) ∧ e ≠ s(site.D, site.C) := by
  rw [externalEdgesContracted_def, Finset.mem_filter]

/-- The local Markov transition kernel of the urban renewal spider coupling. -/
noncomputable def spiderCouplingKernel [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (w x y z : ℝ) (M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching)
    (M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching) : ℝ :=
  if externalEdgesExpanded site M = externalEdgesContracted site M' then
    if s(Sum.inl site.A, Sum.inr 0) ∈ M.edges ∧ s(Sum.inl site.B, Sum.inr 1) ∈ M.edges ∧
       s(Sum.inl site.C, Sum.inr 2) ∈ M.edges ∧ s(Sum.inl site.D, Sum.inr 3) ∈ M.edges then
      if s(site.B, site.A) ∈ M'.edges then w * z / (w * z + x * y) else x * y / (w * z + x * y)
    else 1
  else 0

/-- Unfolding formula for `ProbabilityTheory.spiderCouplingKernel`. -/
theorem spiderCouplingKernel_def [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (w x y z : ℝ) :
    spiderCouplingKernel site w x y z = fun M M' ↦
      if externalEdgesExpanded site M = externalEdgesContracted site M' then
        if s(Sum.inl site.A, Sum.inr 0) ∈ M.edges ∧ s(Sum.inl site.B, Sum.inr 1) ∈ M.edges ∧
           s(Sum.inl site.C, Sum.inr 2) ∈ M.edges ∧ s(Sum.inl site.D, Sum.inr 3) ∈ M.edges then
          if s(site.B, site.A) ∈ M'.edges then w * z / (w * z + x * y)
          else x * y / (w * z + x * y)
        else 1
      else 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.spiderCouplingKernel`. -/
@[simp] theorem spiderCouplingKernel_apply [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (w x y z : ℝ) (M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching)
    (M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching) :
    spiderCouplingKernel site w x y z M M' =
      if externalEdgesExpanded site M = externalEdgesContracted site M' then
        if s(Sum.inl site.A, Sum.inr 0) ∈ M.edges ∧ s(Sum.inl site.B, Sum.inr 1) ∈ M.edges ∧
           s(Sum.inl site.C, Sum.inr 2) ∈ M.edges ∧ s(Sum.inl site.D, Sum.inr 3) ∈ M.edges then
          if s(site.B, site.A) ∈ M'.edges then w * z / (w * z + x * y)
          else x * y / (w * z + x * y)
        else 1
      else 0 := by rfl

/-- The urban renewal joint coupling between the dimer distributions of the expanded and contracted
spider graphs. -/
noncomputable def spiderCoupling [Fintype V] [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (ν : Sym2 V → ℝ) (w x y z : ℝ) (M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching)
    (M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching) : ℝ :=
  dimerProb (SimpleGraph.spiderExpandedGraph site) (spiderExpandedWeight site ν w x y z) M *
    spiderCouplingKernel site w x y z M M'

/-- Unfolding formula for `ProbabilityTheory.spiderCoupling`. -/
theorem spiderCoupling_def [Fintype V] [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (ν : Sym2 V → ℝ) (w x y z : ℝ) (M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching)
    (M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching) :
    spiderCoupling site ν w x y z M M' =
      dimerProb (SimpleGraph.spiderExpandedGraph site) (spiderExpandedWeight site ν w x y z) M *
        spiderCouplingKernel site w x y z M M' := by rfl

/-! #### Internal fiber classification for the spider move -/

private def spiderInlEmb (V : Type u) : Sym2 V ↪ Sym2 (V ⊕ Fin 4) :=
  ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩

private abbrev spLeg (site : SimpleGraph.SpiderSite G₀) (i : Fin 4) : Sym2 (V ⊕ Fin 4) :=
  s(Sum.inl (site.outer i), Sum.inr i)

private abbrev spD10 (V : Type u) : Sym2 (V ⊕ Fin 4) := s(Sum.inr 1, Sum.inr 0)

private abbrev spD02 (V : Type u) : Sym2 (V ⊕ Fin 4) := s(Sum.inr 0, Sum.inr 2)

private abbrev spD31 (V : Type u) : Sym2 (V ⊕ Fin 4) := s(Sum.inr 3, Sum.inr 1)

private abbrev spD32 (V : Type u) : Sym2 (V ⊕ Fin 4) := s(Sum.inr 3, Sum.inr 2)

private abbrev allFourLegs (site : SimpleGraph.SpiderSite G₀)
    (M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching) : Prop :=
  s(Sum.inl site.A, Sum.inr 0) ∈ M.edges ∧ s(Sum.inl site.B, Sum.inr 1) ∈ M.edges ∧
  s(Sum.inl site.C, Sum.inr 2) ∈ M.edges ∧ s(Sum.inl site.D, Sum.inr 3) ∈ M.edges

private abbrev isDiamondEdge (site : SimpleGraph.SpiderSite G₀) (e : Sym2 V) : Prop :=
  e = s(site.B, site.A) ∨ e = s(site.A, site.C) ∨ e = s(site.D, site.B) ∨ e = s(site.D, site.C)

/-- An external matching `E` together with the boundary subset `S ⊆ Fin 4` of vertices left
uncovered by `E`. -/
private structure ExtBoundary (site : SimpleGraph.SpiderSite G₀) (E : Finset (Sym2 V))
    (S : Finset (Fin 4)) : Prop where
  isMatching : G₀.IsMatchingSet (E : Set (Sym2 V))
  uncovered : ∀ v : V, (∃ e ∈ E, v ∈ e) ↔ ∀ i ∈ S, v ≠ site.outer i

private lemma exists_fin4_outer (site : SimpleGraph.SpiderSite G₀) (v : V) :
    (∃ i : Fin 4, v = site.outer i) ↔ v = site.A ∨ v = site.B ∨ v = site.C ∨ v = site.D := by
  refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all, ?_⟩
  rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

private lemma not_mem_G0_diamond (site : SimpleGraph.SpiderSite G₀) {e : Sym2 V}
    (he : e ∈ G₀.edgeSet) :
    e ≠ s(site.B, site.A) ∧ e ≠ s(site.A, site.C) ∧
    e ≠ s(site.D, site.B) ∧ e ≠ s(site.D, site.C) :=
  ⟨by rintro rfl; exact site.not_adj_BA he, by rintro rfl; exact site.not_adj_AC he,
   by rintro rfl; exact site.not_adj_DB he, by rintro rfl; exact site.not_adj_DC he⟩

private lemma spiderInlEmb_ne_of_inr (f : Sym2 V) {e : Sym2 (V ⊕ Fin 4)} {i : Fin 4}
    (hi : Sum.inr i ∈ e) : spiderInlEmb V f ≠ e := by
  intro h; obtain ⟨_, _, hEq⟩ := Sym2.mem_map.mp (h ▸ hi); exact Sum.inl_ne_inr hEq

private lemma noInl_of_inr {I : Finset (Sym2 (V ⊕ Fin 4))}
    (h : ∀ e ∈ I, ∃ i : Fin 4, Sum.inr i ∈ e) :
    ∀ e ∈ I, ∀ f : Sym2 V, spiderInlEmb V f ≠ e := fun e he f ↦
  let ⟨_, hi⟩ := h e he; spiderInlEmb_ne_of_inr f hi

private lemma not_allFourLegs_of_union [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    {M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching} {E : Finset (Sym2 V)}
    {I : Finset (Sym2 (V ⊕ Fin 4))} (hM : M.edges = E.map (spiderInlEmb V) ∪ I)
    (i : Fin 4) (hi : spLeg site i ∉ I) : ¬ allFourLegs site M := by
  intro hall
  have hmem : spLeg site i ∈ M.edges := by fin_cases i <;> tauto
  rw [hM, Finset.mem_union] at hmem
  rcases hmem with hE | hI
  · obtain ⟨f, _, hf⟩ := Finset.mem_map.mp hE
    exact spiderInlEmb_ne_of_inr f (Sym2.mem_mk_right _ _) hf
  · exact hi hI

private lemma dimerWeight_singleton {α : Type*} (w : Sym2 α → ℝ) (e : Sym2 α) :
    dimerWeight w {e} = w e := by
  rw [dimerWeight_def, Finset.prod_singleton]

private lemma dimerWeight_expanded_union [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (ν : Sym2 V → ℝ) (w x y z : ℝ) {E : Finset (Sym2 V)} {I : Finset (Sym2 (V ⊕ Fin 4))}
    (hI_noInl : ∀ e ∈ I, ∀ f : Sym2 V, spiderInlEmb V f ≠ e) :
    dimerWeight (spiderExpandedWeight site ν w x y z) (E.map (spiderInlEmb V) ∪ I) =
      dimerWeight ν E * dimerWeight (spiderExpandedWeight site ν w x y z) I := by
  have hdisj : Disjoint (E.map (spiderInlEmb V)) I := Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
    obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp he₁; exact hI_noInl _ he₂ f rfl
  rw [dimerWeight_def, Finset.prod_union hdisj, Finset.prod_map, dimerWeight_def, dimerWeight_def]
  congr 1
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => exact spiderExpandedWeight_inl_inl site ν w x y z u v

private lemma dimerWeight_contracted_union [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (ν : Sym2 V → ℝ) (w x y z : ℝ) {E K : Finset (Sym2 V)}
    (hE : G₀.IsMatchingSet (E : Set (Sym2 V)))
    (hK_sub : ∀ e ∈ K, e = s(site.B, site.A) ∨ e = s(site.A, site.C) ∨
      e = s(site.D, site.B) ∨ e = s(site.D, site.C)) :
    dimerWeight (spiderContractedWeight site ν w x y z) (E ∪ K) =
      dimerWeight ν E * dimerWeight (spiderContractedWeight site ν w x y z) K := by
  have hdisj : Disjoint E K := Finset.disjoint_left.mpr fun e heE heK ↦ by
    have hnot := not_mem_G0_diamond site (hE.1 heE)
    rcases hK_sub e heK with rfl | rfl | rfl | rfl <;> tauto
  rw [dimerWeight_def, Finset.prod_union hdisj, dimerWeight_def, dimerWeight_def]
  congr 1
  refine Finset.prod_congr rfl fun e heE ↦ ?_
  have hnot := not_mem_G0_diamond site (hE.1 heE)
  simp [spiderContractedWeight_apply, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]

private def mkSpiderExpanded [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (E : Finset (Sym2 V)) (S : Finset (Fin 4)) (hE : ExtBoundary site E S)
    (I : Finset (Sym2 (V ⊕ Fin 4)))
    (hI_match : (SimpleGraph.spiderExpandedGraph site).IsMatchingSet (I : Set (Sym2 (V ⊕ Fin 4))))
    (hI_cov : ∀ a : V ⊕ Fin 4, (∃ e ∈ I, a ∈ e) ↔
      match a with | Sum.inl v => ∃ i ∈ S, v = site.outer i | Sum.inr _ => True) :
    (SimpleGraph.spiderExpandedGraph site).PerfectMatching where
  edges := E.map (spiderInlEmb V) ∪ I
  isPerfectMatching := by
    rw [SimpleGraph.isPerfectMatchingSet_iff]; refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      simp only [Finset.coe_union, Finset.coe_map, Set.mem_union, Set.mem_image,
        Finset.mem_coe] at he
      rcases he with ⟨f, hf, rfl⟩ | heI
      · induction f using Sym2.ind with | _ u v => exact hE.isMatching.1 hf
      · exact hI_match.1 heI
    · intro e₁ he₁ e₂ he₂ hne; rw [Set.disjoint_left]; intro a ha₁ ha₂
      simp only [Finset.coe_union, Finset.coe_map, Set.mem_union, Set.mem_image,
        Finset.mem_coe] at he₁ he₂
      rcases he₁ with ⟨f₁, hf₁, rfl⟩ | he₁I <;> rcases he₂ with ⟨f₂, hf₂, rfl⟩ | he₂I
      · obtain ⟨u₁, hu₁, hEq₁⟩ := Sym2.mem_map.mp ha₁
        obtain ⟨u₂, hu₂, hEq₂⟩ := Sym2.mem_map.mp ha₂
        have : u₁ = u₂ := Sum.inl.inj (hEq₁.trans hEq₂.symm); subst this
        exact hne (congrArg (spiderInlEmb V) (hE.isMatching.eq_of_mem_of_mem hf₁ hf₂ hu₁ hu₂))
      · obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.mp ha₁
        obtain ⟨i, hiS, rfl⟩ := (hI_cov (Sum.inl u)).mp ⟨e₂, he₂I, ha₂⟩
        exact ((hE.uncovered (site.outer i)).mp ⟨f₁, hf₁, hu⟩ i hiS) rfl
      · obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.mp ha₂
        obtain ⟨i, hiS, rfl⟩ := (hI_cov (Sum.inl u)).mp ⟨e₁, he₁I, ha₁⟩
        exact ((hE.uncovered (site.outer i)).mp ⟨f₂, hf₂, hu⟩ i hiS) rfl
      · exact hne (hI_match.eq_of_mem_of_mem he₁I he₂I ha₁ ha₂)
    · intro a; cases a with
      | inr i =>
        obtain ⟨e, heI, hae⟩ := (hI_cov (Sum.inr i)).mpr trivial
        exact ⟨e, Finset.mem_union_right _ heI, hae⟩
      | inl v =>
        by_cases hv : ∃ i ∈ S, v = site.outer i
        · obtain ⟨e, heI, hae⟩ := (hI_cov (Sum.inl v)).mpr hv
          exact ⟨e, Finset.mem_union_right _ heI, hae⟩
        · push Not at hv; obtain ⟨f, hfE, hvf⟩ := (hE.uncovered v).mpr hv
          exact ⟨spiderInlEmb V f, Finset.mem_union_left _ (Finset.mem_map_of_mem _ hfE),
            Sym2.mem_map.mpr ⟨v, hvf, rfl⟩⟩

private lemma externalEdgesExpanded_mkSpiderExpanded [DecidableEq V]
    {site : SimpleGraph.SpiderSite G₀} {E : Finset (Sym2 V)} {S : Finset (Fin 4)}
    {hE : ExtBoundary site E S} {I : Finset (Sym2 (V ⊕ Fin 4))}
    {hI_match : (SimpleGraph.spiderExpandedGraph site).IsMatchingSet (I : Set (Sym2 (V ⊕ Fin 4)))}
    {hI_cov : ∀ a : V ⊕ Fin 4, (∃ e ∈ I, a ∈ e) ↔
      match a with | Sum.inl v => ∃ i ∈ S, v = site.outer i | Sum.inr _ => True}
    (hI_noInl : ∀ e ∈ I, ∀ f : Sym2 V, spiderInlEmb V f ≠ e) :
    externalEdgesExpanded site (mkSpiderExpanded site E S hE I hI_match hI_cov) = E := by
  ext f
  simp only [mem_externalEdgesExpanded_iff, mkSpiderExpanded, Finset.mem_union, Finset.mem_map]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hg, hgf⟩ ↦ (spiderInlEmb V).injective hgf ▸ hg)
    (fun hfI ↦ absurd rfl (hI_noInl _ hfI f)), fun hf ↦ Or.inl ⟨f, hf, rfl⟩⟩

private def mkSpiderContracted [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (E : Finset (Sym2 V)) (S : Finset (Fin 4)) (hE : ExtBoundary site E S) (K : Finset (Sym2 V))
    (hK_sub : ∀ e ∈ K, e = s(site.B, site.A) ∨ e = s(site.A, site.C) ∨
      e = s(site.D, site.B) ∨ e = s(site.D, site.C))
    (hK_disj : (K : Set (Sym2 V)).PairwiseDisjoint (fun e ↦ (e : Set V)))
    (hK_cov : ∀ v : V, (∃ e ∈ K, v ∈ e) ↔ ∃ i ∈ S, v = site.outer i) :
    (SimpleGraph.spiderContractedGraph site).PerfectMatching where
  edges := E ∪ K
  isPerfectMatching := by
    rw [SimpleGraph.isPerfectMatchingSet_iff]; refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he; simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he
      rcases he with heE | heK
      · induction e using Sym2.ind with | _ u v => exact Or.inl (hE.isMatching.1 heE)
      · induction e using Sym2.ind with | _ u v => exact Or.inr (hK_sub s(u, v) heK)
    · intro e₁ he₁ e₂ he₂ hne; rw [Set.disjoint_left]; intro v hv₁ hv₂
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at he₁ he₂
      rcases he₁ with he₁E | he₁K <;> rcases he₂ with he₂E | he₂K
      · exact hne (hE.isMatching.eq_of_mem_of_mem he₁E he₂E hv₁ hv₂)
      · obtain ⟨i, hiS, rfl⟩ := (hK_cov v).mp ⟨e₂, he₂K, hv₂⟩
        exact ((hE.uncovered (site.outer i)).mp ⟨e₁, he₁E, hv₁⟩ i hiS) rfl
      · obtain ⟨i, hiS, rfl⟩ := (hK_cov v).mp ⟨e₁, he₁K, hv₁⟩
        exact ((hE.uncovered (site.outer i)).mp ⟨e₂, he₂E, hv₂⟩ i hiS) rfl
      · exact Set.disjoint_left.mp (hK_disj he₁K he₂K hne) hv₁ hv₂
    · intro v; by_cases hv : ∃ i ∈ S, v = site.outer i
      · obtain ⟨e, heK, hve⟩ := (hK_cov v).mpr hv; exact ⟨e, Finset.mem_union_right _ heK, hve⟩
      · push Not at hv; obtain ⟨e, heE, hve⟩ := (hE.uncovered v).mpr hv
        exact ⟨e, Finset.mem_union_left _ heE, hve⟩

private lemma externalEdgesContracted_mkSpiderContracted [DecidableEq V]
    {site : SimpleGraph.SpiderSite G₀} {E : Finset (Sym2 V)} {S : Finset (Fin 4)}
    {hE : ExtBoundary site E S} {K : Finset (Sym2 V)}
    {hK_sub : ∀ e ∈ K, e = s(site.B, site.A) ∨ e = s(site.A, site.C) ∨
      e = s(site.D, site.B) ∨ e = s(site.D, site.C)}
    {hK_disj : (K : Set (Sym2 V)).PairwiseDisjoint (fun e ↦ (e : Set V))}
    {hK_cov : ∀ v : V, (∃ e ∈ K, v ∈ e) ↔ ∃ i ∈ S, v = site.outer i} :
    externalEdgesContracted site (mkSpiderContracted site E S hE K hK_sub hK_disj hK_cov) = E := by
  ext e; simp only [mem_externalEdgesContracted_iff, mkSpiderContracted, Finset.mem_union]
  refine ⟨fun ⟨he, h1, h2, h3, h4⟩ ↦ he.elim id fun heK ↦ ?_,
    fun heE ↦ ⟨Or.inl heE, not_mem_G0_diamond site (hE.isMatching.1 heE)⟩⟩
  rcases hK_sub e heK with rfl | rfl | rfl | rfl <;> tauto

private lemma expanded_edges_cases [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching) :
    let E := (externalEdgesExpanded site M).map (spiderInlEmb V)
    (M.edges = E ∪ {spD10 V, spD32 V}) ∨ (M.edges = E ∪ {spD02 V, spD31 V}) ∨
    (M.edges = E ∪ {spLeg site 0, spLeg site 1, spD32 V}) ∨
    (M.edges = E ∪ {spLeg site 0, spLeg site 2, spD31 V}) ∨
    (M.edges = E ∪ {spLeg site 3, spLeg site 1, spD02 V}) ∨
    (M.edges = E ∪ {spLeg site 3, spLeg site 2, spD10 V}) ∨
    (M.edges = E ∪ {spLeg site 0, spLeg site 1, spLeg site 2, spLeg site 3}) := by
  intro E
  have hfinish : ∀ I : Finset (Sym2 (V ⊕ Fin 4)), (∀ e ∈ I, e ∈ M.edges) →
      (∀ i : Fin 4, ∃ e ∈ I, Sum.inr i ∈ e) → M.edges = E ∪ I := by
    intro I hIsub hIcov; ext e; simp only [Finset.mem_union]
    refine ⟨fun heM ↦ ?_, fun h ↦ h.elim (fun heE ↦ by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp heE
      exact (mem_externalEdgesExpanded_iff site M f).mp hf) (hIsub e)⟩
    by_cases heE : e ∈ E
    · exact Or.inl heE
    · right
      have hinr : ∃ i : Fin 4, Sum.inr i ∈ e := by
        induction e using Sym2.ind with
        | _ a b => cases a with
          | inr i => exact ⟨i, Sym2.mem_mk_left _ _⟩
          | inl u => cases b with
            | inr j => exact ⟨j, Sym2.mem_mk_right _ _⟩
            | inl v => exact absurd (Finset.mem_map.mpr
                ⟨s(u, v), (mem_externalEdgesExpanded_iff site M _).mpr heM, rfl⟩) heE
      obtain ⟨i, hi⟩ := hinr; obtain ⟨f, hfI, hif⟩ := hIcov i
      exact (M.eq_of_mem_of_mem heM (hIsub f hfI) hi hif) ▸ hfI
  have hpart : ∀ i : Fin 4, spLeg site i ∈ M.edges ∨
      ∃ j : Fin 4, (SimpleGraph.spiderExpandedGraph site).Adj (Sum.inr i) (Sum.inr j) ∧
        s(Sum.inr i, Sum.inr j) ∈ M.edges := by
    intro i; obtain ⟨y, hyM, _⟩ := M.existsUnique_partner (Sum.inr i)
    cases y with
    | inl u =>
      have hu : u = site.outer i :=
        (SimpleGraph.spiderExpandedGraph_adj_inr_inl site i u).mp (M.adj_of_mem hyM)
      subst hu; left; rwa [Sym2.eq_swap] at hyM
    | inr j => exact Or.inr ⟨j, M.adj_of_mem hyM, hyM⟩
  have hp : ∀ i j₁ j₂ : Fin 4,
      (∀ k : Fin 4, (SimpleGraph.spiderExpandedGraph site).Adj (Sum.inr i) (Sum.inr k) →
        k = j₁ ∨ k = j₂) →
      spLeg site i ∈ M.edges ∨ s(Sum.inr i, Sum.inr j₁) ∈ M.edges ∨
        s(Sum.inr i, Sum.inr j₂) ∈ M.edges := fun i j₁ j₂ hnbr ↦ by
    rcases hpart i with h | ⟨k, hk, hM⟩
    · exact Or.inl h
    · rcases hnbr k hk with rfl | rfl
      · exact Or.inr (Or.inl hM)
      · exact Or.inr (Or.inr hM)
  have hp0 : spLeg site 0 ∈ M.edges ∨ spD10 V ∈ M.edges ∨ spD02 V ∈ M.edges := by
    simpa [Sym2.eq_swap] using hp 0 1 2 fun k hk ↦ by fin_cases k <;> simp at hk ⊢
  have hp3 : spLeg site 3 ∈ M.edges ∨ spD31 V ∈ M.edges ∨ spD32 V ∈ M.edges :=
    hp 3 1 2 fun k hk ↦ by fin_cases k <;> simp at hk ⊢
  have hp1 : spLeg site 1 ∈ M.edges ∨ spD10 V ∈ M.edges ∨ spD31 V ∈ M.edges := by
    simpa [Sym2.eq_swap] using hp 1 0 3 fun k hk ↦ by fin_cases k <;> simp at hk ⊢
  have hp2 : spLeg site 2 ∈ M.edges ∨ spD02 V ∈ M.edges ∨ spD32 V ∈ M.edges := by
    simpa [Sym2.eq_swap] using hp 2 0 3 fun k hk ↦ by fin_cases k <;> simp at hk ⊢
  have hcl : ∀ (i : Fin 4) {e₁ e₂ : Sym2 (V ⊕ Fin 4)},
      e₁ ∈ M.edges → e₂ ∈ M.edges → Sum.inr i ∈ e₁ → Sum.inr i ∈ e₂ → e₁ ≠ e₂ → False :=
    fun _ {_ _} h1 h2 hi1 hi2 hne ↦ hne (M.eq_of_mem_of_mem h1 h2 hi1 hi2)
  have hl1 : ∀ {e₀ e₃}, e₀ ∈ M.edges → e₃ ∈ M.edges → Sum.inr 0 ∈ e₀ → Sum.inr 3 ∈ e₃ →
      spD10 V ≠ e₀ → spD31 V ≠ e₃ → spLeg site 1 ∈ M.edges := fun h0 h3 i0 i3 n0 n3 ↦ by
    rcases hp1 with h | h | h
    · exact h
    · exact (hcl 0 h h0 (by simp) i0 n0).elim
    · exact (hcl 3 h h3 (by simp) i3 n3).elim
  have hl2 : ∀ {e₀ e₃}, e₀ ∈ M.edges → e₃ ∈ M.edges → Sum.inr 0 ∈ e₀ → Sum.inr 3 ∈ e₃ →
      spD02 V ≠ e₀ → spD32 V ≠ e₃ → spLeg site 2 ∈ M.edges := fun h0 h3 i0 i3 n0 n3 ↦ by
    rcases hp2 with h | h | h
    · exact h
    · exact (hcl 0 h h0 (by simp) i0 n0).elim
    · exact (hcl 3 h h3 (by simp) i3 n3).elim
  rcases hp0 with h0 | h10 | h02 <;> rcases hp3 with h3 | h31 | h32
  · have h1 := hl1 h0 h3 (by simp) (by simp) (by simp) (by simp)
    have h2 := hl2 h0 h3 (by simp) (by simp) (by simp) (by simp)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (hfinish _ (by simp [h0, h1, h2, h3]) fun i ↦ by fin_cases i <;> simp))))))
  · have h2 := hl2 h0 h31 (by simp) (by simp) (by simp) (by simp)
    exact Or.inr (Or.inr (Or.inr (Or.inl
      (hfinish _ (by simp [h0, h2, h31]) fun i ↦ by fin_cases i <;> simp))))
  · have h1 := hl1 h0 h32 (by simp) (by simp) (by simp) (by simp)
    exact Or.inr (Or.inr (Or.inl
      (hfinish _ (by simp [h0, h1, h32]) fun i ↦ by fin_cases i <;> simp)))
  · have h2 := hl2 h10 h3 (by simp) (by simp) (by simp) (by simp)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (hfinish _ (by simp [h3, h2, h10]) fun i ↦ by fin_cases i <;> simp))))))
  · exact (hcl 1 h10 h31 (by simp) (by simp) (by simp)).elim
  · exact Or.inl (hfinish _ (by simp [h10, h32]) fun i ↦ by fin_cases i <;> simp)
  · have h1 := hl1 h02 h3 (by simp) (by simp) (by simp) (by simp)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (hfinish _ (by simp [h3, h1, h02]) fun i ↦ by fin_cases i <;> simp)))))
  · exact Or.inr (Or.inl (hfinish _ (by simp [h02, h31]) fun i ↦ by fin_cases i <;> simp))
  · exact (hcl 2 h02 h32 (by simp) (by simp) (by simp)).elim

private lemma contracted_edges_cases [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching) :
    let E := externalEdgesContracted site M'
    (M'.edges = E) ∨ (M'.edges = E ∪ {s(site.B, site.A)}) ∨
    (M'.edges = E ∪ {s(site.A, site.C)}) ∨ (M'.edges = E ∪ {s(site.D, site.B)}) ∨
    (M'.edges = E ∪ {s(site.D, site.C)}) ∨
    (M'.edges = E ∪ {s(site.B, site.A), s(site.D, site.C)}) ∨
    (M'.edges = E ∪ {s(site.A, site.C), s(site.D, site.B)}) := by
  intro E
  have hdisj : ∀ {e₁ e₂ : Sym2 V} {v : V}, e₁ ∈ M'.edges → e₂ ∈ M'.edges →
      v ∈ e₁ → v ∈ e₂ → e₁ ≠ e₂ → False :=
    fun h1 h2 hv1 hv2 hne ↦ hne (M'.eq_of_mem_of_mem h1 h2 hv1 hv2)
  have hmk : ∀ K : Finset (Sym2 V), (∀ e ∈ K, e ∈ M'.edges) →
      (∀ e ∈ M'.edges, e = s(site.B, site.A) ∨ e = s(site.A, site.C) ∨
        e = s(site.D, site.B) ∨ e = s(site.D, site.C) → e ∈ K) →
      M'.edges = E ∪ K := by
    intro K hsub hcov; ext e
    simp only [E, mem_externalEdgesContracted_iff, Finset.mem_union]
    refine ⟨fun he ↦ ?_, fun h ↦ h.elim (fun h ↦ h.1) (hsub e)⟩
    by_cases h : e = s(site.B, site.A) ∨ e = s(site.A, site.C) ∨
        e = s(site.D, site.B) ∨ e = s(site.D, site.C)
    · exact Or.inr (hcov e he h)
    · push Not at h; exact Or.inl ⟨he, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  by_cases hBA : s(site.B, site.A) ∈ M'.edges
  · have hAC : s(site.A, site.C) ∉ M'.edges := fun h ↦
      hdisj hBA h (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) (site_diamond_ne site).1
    have hDB : s(site.D, site.B) ∉ M'.edges := fun h ↦
      hdisj hBA h (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) (site_diamond_ne site).2.1
    by_cases hDC : s(site.D, site.C) ∈ M'.edges
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmk _ (by simp [hBA, hDC])
        fun _ _ h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp_all))))))
    · exact Or.inr (Or.inl (hmk _ (by simp [hBA])
        fun _ _ h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp_all))
  · by_cases hAC : s(site.A, site.C) ∈ M'.edges
    · have hDC : s(site.D, site.C) ∉ M'.edges := fun h ↦
        hdisj hAC h (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _) (site_diamond_ne site).2.2.2.2.1
      by_cases hDB : s(site.D, site.B) ∈ M'.edges
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmk _ (by simp [hAC, hDB])
          fun _ _ h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp_all))))))
      · exact Or.inr (Or.inr (Or.inl (hmk _ (by simp [hAC])
          fun _ _ h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp_all)))
    · by_cases hDB : s(site.D, site.B) ∈ M'.edges
      · have hDC : s(site.D, site.C) ∉ M'.edges := fun h ↦
          hdisj hDB h (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) (site_diamond_ne site).2.2.2.2.2
        exact Or.inr (Or.inr (Or.inr (Or.inl (hmk _ (by simp [hDB])
          fun _ _ h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp_all))))
      · by_cases hDC : s(site.D, site.C) ∈ M'.edges
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmk _ (by simp [hDC])
            fun _ _ h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp_all)))))
        · exact Or.inl (by simpa using hmk ∅ (by simp) (fun _ _ h ↦ by
            rcases h with rfl | rfl | rfl | rfl <;> simp_all))

private lemma extBoundary_of_expanded [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching)
    (I : Finset (Sym2 (V ⊕ Fin 4))) (S : Finset (Fin 4))
    (hME : M.edges = (externalEdgesExpanded site M).map (spiderInlEmb V) ∪ I)
    (hI_noInl : ∀ e ∈ I, ∀ f : Sym2 V, spiderInlEmb V f ≠ e)
    (hI_cov : ∀ v : V, (∃ e ∈ I, Sum.inl v ∈ e) ↔ ∃ i ∈ S, v = site.outer i) :
    ExtBoundary site (externalEdgesExpanded site M) S where
  isMatching := ⟨fun e he ↦ by
    have heM : spiderInlEmb V e ∈ M.edges := (mem_externalEdgesExpanded_iff site M e).mp he
    induction e using Sym2.ind with | _ u v => exact M.adj_of_mem heM,
   fun e₁ he₁ e₂ he₂ hne ↦ by
    change Disjoint (e₁ : Set V) (e₂ : Set V); rw [Set.disjoint_left]; intro v hv₁ hv₂
    exact hne ((spiderInlEmb V).injective (M.eq_of_mem_of_mem
      ((mem_externalEdgesExpanded_iff site M e₁).mp he₁)
      ((mem_externalEdgesExpanded_iff site M e₂).mp he₂)
      (Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩) (Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩)))⟩
  uncovered v := ⟨by
    rintro ⟨f, hfE, hvf⟩ i hiS rfl
    obtain ⟨e, heI, hve⟩ := (hI_cov (site.outer i)).mpr ⟨i, hiS, rfl⟩
    have heM : e ∈ M.edges := by rw [hME]; exact Finset.mem_union_right _ heI
    exact hI_noInl e heI f (M.eq_of_mem_of_mem ((mem_externalEdgesExpanded_iff site M f).mp hfE)
      heM (Sym2.mem_map.mpr ⟨_, hvf, rfl⟩) hve), fun hv ↦ by
    obtain ⟨e, heM, hve⟩ :=
      (SimpleGraph.isPerfectMatchingSet_iff.mp M.isPerfectMatching).2 (Sum.inl v)
    rw [Finset.mem_coe, hME, Finset.mem_union] at heM
    rcases heM with heE | heI
    · obtain ⟨f, hfE, rfl⟩ := Finset.mem_map.mp heE
      obtain ⟨u, huf, hEq⟩ := Sym2.mem_map.mp hve; exact ⟨f, hfE, Sum.inl.inj hEq ▸ huf⟩
    · obtain ⟨i, hiS, rfl⟩ := (hI_cov v).mp ⟨e, heI, hve⟩; exact absurd rfl (hv i hiS)⟩

private lemma extBoundary_of_contracted [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching)
    (K : Finset (Sym2 V)) (S : Finset (Fin 4))
    (hME : M'.edges = externalEdgesContracted site M' ∪ K)
    (hK_sub : ∀ e ∈ K, e = s(site.B, site.A) ∨ e = s(site.A, site.C) ∨
      e = s(site.D, site.B) ∨ e = s(site.D, site.C))
    (hK_cov : ∀ v : V, (∃ e ∈ K, v ∈ e) ↔ ∃ i ∈ S, v = site.outer i) :
    ExtBoundary site (externalEdgesContracted site M') S where
  isMatching := ⟨fun e he ↦ by
    have ⟨heM', h1, h2, h3, h4⟩ := (mem_externalEdgesContracted_iff site M' e).mp he
    induction e using Sym2.ind with
    | _ u v =>
      rcases (SimpleGraph.spiderContractedGraph_adj site u v).mp (M'.adj_of_mem heM') with
        h | h | h | h | h <;> tauto,
   fun e₁ he₁ e₂ he₂ hne ↦ M'.isPerfectMatching.isMatchingSet.2
      ((mem_externalEdgesContracted_iff site M' e₁).mp he₁).1
      ((mem_externalEdgesContracted_iff site M' e₂).mp he₂).1 hne⟩
  uncovered v := ⟨by
    rintro ⟨f, hfE, hvf⟩ i hiS rfl
    obtain ⟨e, heK, hve⟩ := (hK_cov (site.outer i)).mpr ⟨i, hiS, rfl⟩
    have heM' : e ∈ M'.edges := by rw [hME]; exact Finset.mem_union_right _ heK
    have hfM' := (mem_externalEdgesContracted_iff site M' f).mp hfE
    have hEq := M'.eq_of_mem_of_mem hfM'.1 heM' hvf hve
    rcases hK_sub e heK with rfl | rfl | rfl | rfl <;> tauto, fun hv ↦ by
    obtain ⟨e, heM', hve⟩ := (SimpleGraph.isPerfectMatchingSet_iff.mp M'.isPerfectMatching).2 v
    rw [Finset.mem_coe, hME, Finset.mem_union] at heM'
    rcases heM' with heE | heK
    · exact ⟨e, heE, hve⟩
    · obtain ⟨i, hiS, rfl⟩ := (hK_cov v).mp ⟨e, heK, hve⟩; exact absurd rfl (hv i hiS)⟩

private lemma extBoundary_unique_S (site : SimpleGraph.SpiderSite G₀) {E : Finset (Sym2 V)}
    {S₁ S₂ : Finset (Fin 4)} (h₁ : ExtBoundary site E S₁) (h₂ : ExtBoundary site E S₂) :
    S₁ = S₂ := by
  ext i
  have hmem : ∀ {S}, ExtBoundary site E S → (i ∉ S ↔ ∃ e ∈ E, site.outer i ∈ e) := by
    intro S hS; rw [hS.uncovered]
    exact ⟨fun hi j hj hEq ↦ hi (site.outer_injective hEq ▸ hj), fun h hi ↦ h i hi rfl⟩
  rw [← not_iff_not, hmem h₁, hmem h₂]

private lemma expanded_boundary_cases [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching) :
    let E := externalEdgesExpanded site M
    (ExtBoundary site E ∅ ∧ (M.edges = E.map (spiderInlEmb V) ∪ {spD10 V, spD32 V} ∨
      M.edges = E.map (spiderInlEmb V) ∪ {spD02 V, spD31 V})) ∨
    (ExtBoundary site E {0, 1} ∧
      M.edges = E.map (spiderInlEmb V) ∪ {spLeg site 0, spLeg site 1, spD32 V}) ∨
    (ExtBoundary site E {0, 2} ∧
      M.edges = E.map (spiderInlEmb V) ∪ {spLeg site 0, spLeg site 2, spD31 V}) ∨
    (ExtBoundary site E {3, 1} ∧
      M.edges = E.map (spiderInlEmb V) ∪ {spLeg site 3, spLeg site 1, spD02 V}) ∨
    (ExtBoundary site E {3, 2} ∧
      M.edges = E.map (spiderInlEmb V) ∪ {spLeg site 3, spLeg site 2, spD10 V}) ∨
    (ExtBoundary site E Finset.univ ∧ M.edges = E.map (spiderInlEmb V) ∪
      {spLeg site 0, spLeg site 1, spLeg site 2, spLeg site 3}) := by
  intro E
  rcases expanded_edges_cases site M with h | h | h | h | h | h | h
  · exact Or.inl ⟨extBoundary_of_expanded site M _ ∅ h (noInl_of_inr (by simp)) (by simp), Or.inl h⟩
  · exact Or.inl ⟨extBoundary_of_expanded site M _ ∅ h (noInl_of_inr (by simp)) (by simp), Or.inr h⟩
  · exact Or.inr (Or.inl ⟨extBoundary_of_expanded site M _ {0, 1} h (noInl_of_inr (by simp))
      (by simp), h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨extBoundary_of_expanded site M _ {0, 2} h
      (noInl_of_inr (by simp)) (by simp), h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨extBoundary_of_expanded site M _ {3, 1} h
      (noInl_of_inr (by simp)) (by simp), h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨extBoundary_of_expanded site M _ {3, 2} h
      (noInl_of_inr (by simp)) (by simp), h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨extBoundary_of_expanded site M _ Finset.univ h
      (noInl_of_inr (by simp)) (by simp [exists_fin4_outer]), h⟩))))

private lemma contracted_boundary_cases [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching) :
    let E := externalEdgesContracted site M'
    (ExtBoundary site E ∅ ∧ M'.edges = E) ∨
    (ExtBoundary site E {0, 1} ∧ M'.edges = E ∪ {s(site.B, site.A)}) ∨
    (ExtBoundary site E {0, 2} ∧ M'.edges = E ∪ {s(site.A, site.C)}) ∨
    (ExtBoundary site E {3, 1} ∧ M'.edges = E ∪ {s(site.D, site.B)}) ∨
    (ExtBoundary site E {3, 2} ∧ M'.edges = E ∪ {s(site.D, site.C)}) ∨
    (ExtBoundary site E Finset.univ ∧
      (M'.edges = E ∪ {s(site.B, site.A), s(site.D, site.C)} ∨
       M'.edges = E ∪ {s(site.A, site.C), s(site.D, site.B)})) := by
  intro E
  rcases contracted_edges_cases site M' with h | h | h | h | h | h | h
  · exact Or.inl ⟨extBoundary_of_contracted site M' ∅ ∅ (by simpa using h) (by simp) (by simp), h⟩
  · exact Or.inr (Or.inl ⟨extBoundary_of_contracted site M' _ {0, 1} h (by simp)
      (by simp [or_comm]), h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨extBoundary_of_contracted site M' _ {0, 2} h (by simp)
      (by simp), h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨extBoundary_of_contracted site M' _ {3, 1} h (by simp)
      (by simp), h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨extBoundary_of_contracted site M' _ {3, 2} h
      (by simp) (by simp), h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨extBoundary_of_contracted site M' _ Finset.univ h
      (by simp) (by intro v; simp [exists_fin4_outer]; tauto), Or.inl h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨extBoundary_of_contracted site M' _ Finset.univ h
      (by simp) (by intro v; simp [exists_fin4_outer]; tauto), Or.inr h⟩))))

private def mkExpTwoInner [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (E : Finset (Sym2 V)) (hE : ExtBoundary site E ∅) (i₁ j₁ i₂ j₂ : Fin 4)
    (ha₁ : (SimpleGraph.spiderExpandedGraph site).Adj (Sum.inr i₁) (Sum.inr j₁))
    (ha₂ : (SimpleGraph.spiderExpandedGraph site).Adj (Sum.inr i₂) (Sum.inr j₂))
    (hdisj : i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂)
    (hcov : ∀ k : Fin 4, k = i₁ ∨ k = j₁ ∨ k = i₂ ∨ k = j₂) :
    (SimpleGraph.spiderExpandedGraph site).PerfectMatching :=
  mkSpiderExpanded site E ∅ hE {s(Sum.inr i₁, Sum.inr j₁), s(Sum.inr i₂, Sum.inr j₂)}
    ⟨by intro e he; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he; rcases he with rfl | rfl <;> assumption,
     by intro e₁ he₁ e₂ he₂ hne; rw [Set.disjoint_left]; intro a ha₁' ha₂'
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he₁ he₂
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        all_goals
          first
          | exact hne rfl
          | (rcases Sym2.mem_iff.mp ha₁' with rfl | rfl <;>
              rcases Sym2.mem_iff.mp ha₂' with h | h <;> simp_all)⟩
    (by intro a; cases a with
      | inl _ => simp
      | inr k =>
        simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
          Sym2.mem_iff, Sum.inr.injEq, iff_true]
        rcases hcov k with rfl | rfl | rfl | rfl <;> simp)

private def mkExpTwoLegs [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (E : Finset (Sym2 V)) (i₁ i₂ j₁ j₂ : Fin 4) (hE : ExtBoundary site E {i₁, i₂}) (hii : i₁ ≠ i₂)
    (ha : (SimpleGraph.spiderExpandedGraph site).Adj (Sum.inr j₁) (Sum.inr j₂))
    (hdisj : i₁ ≠ j₁ ∧ i₁ ≠ j₂ ∧ i₂ ≠ j₁ ∧ i₂ ≠ j₂)
    (hcov : ∀ k : Fin 4, k = i₁ ∨ k = i₂ ∨ k = j₁ ∨ k = j₂) :
    (SimpleGraph.spiderExpandedGraph site).PerfectMatching :=
  mkSpiderExpanded site E {i₁, i₂} hE {spLeg site i₁, spLeg site i₂, s(Sum.inr j₁, Sum.inr j₂)}
    ⟨by intro e he
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he
        rcases he with rfl | rfl | rfl <;> first | exact rfl | exact ha,
     by intro e₁ he₁ e₂ he₂ hne; rw [Set.disjoint_left]; intro a ha₁ ha₂
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he₁ he₂
        rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl
        · exact hne rfl
        · rcases Sym2.mem_iff.mp ha₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp ha₂ with h | h <;>
            first | exact hii (site.outer_injective (Sum.inl.inj h)) | exact hii (Sum.inr.inj h) |
              exact Sum.inl_ne_inr h | exact Sum.inr_ne_inl h
        · rcases Sym2.mem_iff.mp ha₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp ha₂ with h | h <;>
            first | exact Sum.inl_ne_inr h | exact hdisj.1 (Sum.inr.inj h) |
              exact hdisj.2.1 (Sum.inr.inj h)
        · rcases Sym2.mem_iff.mp ha₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp ha₂ with h | h <;>
            first | exact hii (site.outer_injective (Sum.inl.inj h)).symm |
              exact hii (Sum.inr.inj h).symm | exact Sum.inl_ne_inr h | exact Sum.inr_ne_inl h
        · exact hne rfl
        · rcases Sym2.mem_iff.mp ha₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp ha₂ with h | h <;>
            first | exact Sum.inl_ne_inr h | exact hdisj.2.2.1 (Sum.inr.inj h) |
              exact hdisj.2.2.2 (Sum.inr.inj h)
        · rcases Sym2.mem_iff.mp ha₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp ha₂ with h | h <;>
            first | exact Sum.inr_ne_inl h | exact hdisj.1.symm (Sum.inr.inj h) |
              exact hdisj.2.1.symm (Sum.inr.inj h)
        · rcases Sym2.mem_iff.mp ha₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp ha₂ with h | h <;>
            first | exact Sum.inr_ne_inl h | exact hdisj.2.2.1.symm (Sum.inr.inj h) |
              exact hdisj.2.2.2.symm (Sum.inr.inj h)
        · exact hne rfl⟩
    (by intro a; cases a with
      | inl _ => simp
      | inr k =>
        simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
          Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or, iff_true]
        rcases hcov k with rfl | rfl | rfl | rfl <;> simp)

private def mkExpFourLegs [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (E : Finset (Sym2 V)) (hE : ExtBoundary site E Finset.univ) :
    (SimpleGraph.spiderExpandedGraph site).PerfectMatching :=
  mkSpiderExpanded site E Finset.univ hE {spLeg site 0, spLeg site 1, spLeg site 2, spLeg site 3}
    ⟨by intro e he; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he; rcases he with rfl | rfl | rfl | rfl <;> exact rfl,
     by intro e₁ he₁ e₂ he₂ hne
        have hmem : ∀ e ∈ ({spLeg site 0, spLeg site 1, spLeg site 2, spLeg site 3} :
            Finset (Sym2 (V ⊕ Fin 4))), ∃ i : Fin 4, e = spLeg site i := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
        obtain ⟨i, rfl⟩ := hmem e₁ he₁; obtain ⟨j, rfl⟩ := hmem e₂ he₂
        rw [Set.disjoint_left]; intro a ha₁ ha₂
        rcases Sym2.mem_iff.mp ha₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp ha₂ with h | h
        · exact hne (congrArg (spLeg site) (site.outer_injective (Sum.inl.inj h)))
        · exact Sum.inl_ne_inr h
        · exact Sum.inr_ne_inl h
        · exact hne (congrArg (spLeg site) (Sum.inr.inj h))⟩
    (by intro a; cases a with | inl _ => simp [exists_fin4_outer] | inr k => fin_cases k <;> simp)

private def mkConEmpty [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (E : Finset (Sym2 V)) (hE : ExtBoundary site E ∅) :
    (SimpleGraph.spiderContractedGraph site).PerfectMatching :=
  mkSpiderContracted site E ∅ hE ∅ (by simp) (by simp) (by simp)

private def mkConSingle [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (E : Finset (Sym2 V)) (i j : Fin 4) (hE : ExtBoundary site E {i, j})
    (hsub : isDiamondEdge site s(site.outer i, site.outer j)) :
    (SimpleGraph.spiderContractedGraph site).PerfectMatching :=
  mkSpiderContracted site E {i, j} hE {s(site.outer i, site.outer j)}
    (fun e he ↦ Finset.mem_singleton.mp he ▸ hsub) (by simp) (by simp)

private def mkConDouble [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (E : Finset (Sym2 V)) (hE : ExtBoundary site E Finset.univ) (i₁ j₁ i₂ j₂ : Fin 4)
    (hsub₁ : isDiamondEdge site s(site.outer i₁, site.outer j₁))
    (hsub₂ : isDiamondEdge site s(site.outer i₂, site.outer j₂))
    (hdisj : i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂)
    (hcov : ∀ k : Fin 4, k = i₁ ∨ k = j₁ ∨ k = i₂ ∨ k = j₂) :
    (SimpleGraph.spiderContractedGraph site).PerfectMatching :=
  mkSpiderContracted site E Finset.univ hE
    {s(site.outer i₁, site.outer j₁), s(site.outer i₂, site.outer j₂)}
    (by intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> assumption)
    (by intro e₁ he₁ e₂ he₂ hne; change Disjoint (e₁ : Set V) (e₂ : Set V)
        rw [Set.disjoint_left]; intro v hv₁ hv₂
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he₁ he₂
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        all_goals
          first
          | exact hne rfl
          | (rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h | h <;>
              (have h' := site.outer_injective h; tauto)))
    (by intro v
        simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
          Sym2.mem_iff, Finset.mem_univ, true_and]
        exact ⟨by rintro ((rfl | rfl) | (rfl | rfl)) <;> exact ⟨_, rfl⟩,
          fun ⟨k, hk⟩ ↦ by subst hk; rcases hcov k with rfl | rfl | rfl | rfl <;> simp⟩)

private lemma contracted_eq_of_extBoundary [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    {E : Finset (Sym2 V)} {S : Finset (Fin 4)} (hE : ExtBoundary site E S) (hS : S ≠ Finset.univ)
    {M₁' M₂' : (SimpleGraph.spiderContractedGraph site).PerfectMatching}
    (h1 : externalEdgesContracted site M₁' = E) (h2 : externalEdgesContracted site M₂' = E) :
    M₁' = M₂' := by
  apply SimpleGraph.PerfectMatching.ext
  rcases contracted_boundary_cases site M₁' with
    ⟨hB₁, e₁⟩ | ⟨hB₁, e₁⟩ | ⟨hB₁, e₁⟩ | ⟨hB₁, e₁⟩ | ⟨hB₁, e₁⟩ | ⟨hB₁, _⟩ <;>
  rcases contracted_boundary_cases site M₂' with
    ⟨hB₂, e₂⟩ | ⟨hB₂, e₂⟩ | ⟨hB₂, e₂⟩ | ⟨hB₂, e₂⟩ | ⟨hB₂, e₂⟩ | ⟨hB₂, _⟩
  all_goals
    first
    | exact absurd (extBoundary_unique_S site (h1 ▸ hB₁) (h2 ▸ hB₂)) (by decide)
    | (rw [e₁, e₂, h1, h2])
    | exact absurd (extBoundary_unique_S site hE (h1 ▸ hB₁)) hS

private lemma expanded_eq_of_extBoundary (site : SimpleGraph.SpiderSite G₀)
    {E : Finset (Sym2 V)} {S : Finset (Fin 4)} (hE : ExtBoundary site E S) (hS : S ≠ ∅)
    {M₁ M₂ : (SimpleGraph.spiderExpandedGraph site).PerfectMatching}
    (h1 : externalEdgesExpanded site M₁ = E) (h2 : externalEdgesExpanded site M₂ = E) :
    M₁ = M₂ := by
  classical
  apply SimpleGraph.PerfectMatching.ext
  rcases expanded_boundary_cases site M₁ with
    ⟨hB₁, _⟩ | ⟨hB₁, e₁⟩ | ⟨hB₁, e₁⟩ | ⟨hB₁, e₁⟩ | ⟨hB₁, e₁⟩ | ⟨hB₁, e₁⟩ <;>
  rcases expanded_boundary_cases site M₂ with
    ⟨hB₂, _⟩ | ⟨hB₂, e₂⟩ | ⟨hB₂, e₂⟩ | ⟨hB₂, e₂⟩ | ⟨hB₂, e₂⟩ | ⟨hB₂, e₂⟩
  all_goals
    first
    | exact absurd (extBoundary_unique_S site (h1 ▸ hB₁) (h2 ▸ hB₂)) (by decide)
    | (rw [e₁, e₂, h1, h2])
    | exact absurd (extBoundary_unique_S site hE (h1 ▸ hB₁)) hS

/-! #### Main Urban Renewal and Unique Coupling Theorems -/

/-- The urban renewal coupling kernel is nonnegative whenever the inner diamond weights are
nonnegative and `w * z + x * y > 0`. -/
theorem spiderCouplingKernel_nonneg [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    {w x y z : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hΔ : 0 < w * z + x * y)
    (M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching)
    (M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching) :
    0 ≤ spiderCouplingKernel site w x y z M M' := by
  rw [spiderCouplingKernel_apply]
  split_ifs
  · exact div_nonneg (mul_nonneg hw hz) hΔ.le
  · exact div_nonneg (mul_nonneg hx hy) hΔ.le
  · exact zero_le_one
  · exact le_rfl

/-- Row-stochasticity of the urban renewal coupling kernel whenever `w * z + x * y ≠ 0`. -/
theorem sum_spiderCouplingKernel_eq_one [Fintype V] [DecidableEq V]
    (site : SimpleGraph.SpiderSite G₀) {w x y z : ℝ} (hΔ : w * z + x * y ≠ 0)
    (M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching) :
    ∑ M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching,
      spiderCouplingKernel site w x y z M M' = 1 := by
  let E := externalEdgesExpanded site M
  have hsingle : ∀ {S : Finset (Fin 4)} (hE : ExtBoundary site E S) (hS : S ≠ Finset.univ)
      (M₀' : (SimpleGraph.spiderContractedGraph site).PerfectMatching),
      externalEdgesContracted site M₀' = E → ¬ allFourLegs site M →
      ∑ M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching,
        spiderCouplingKernel site w x y z M M' = 1 := by
    intro S hE hS M₀' hExt₀ hnot4
    rw [Finset.sum_eq_single M₀']
    · rw [spiderCouplingKernel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hExt₀.symm h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot4)]
    · intro M' _ hne
      rw [spiderCouplingKernel_apply, ite_eq_right_iff.mpr (fun hEq ↦
        absurd (contracted_eq_of_extBoundary site hE hS hEq.symm hExt₀) hne)]
    · exact fun h ↦ absurd (Finset.mem_univ M₀') h
  rcases expanded_boundary_cases site M with
    ⟨hE, hM⟩ | ⟨hE, hM⟩ | ⟨hE, hM⟩ | ⟨hE, hM⟩ | ⟨hE, hM⟩ | ⟨hE, hM⟩
  · refine hsingle hE (by decide) (mkConEmpty site E hE)
      externalEdgesContracted_mkSpiderContracted ?_
    rcases hM with hM | hM <;> exact not_allFourLegs_of_union site hM 0 (by simp)
  · exact hsingle hE (by decide) (mkConSingle site E 0 1 hE (Or.inl (by simp [Sym2.eq_swap])))
      externalEdgesContracted_mkSpiderContracted (not_allFourLegs_of_union site hM 2 (by simp))
  · exact hsingle hE (by decide) (mkConSingle site E 0 2 hE (Or.inr (Or.inl (by simp))))
      externalEdgesContracted_mkSpiderContracted (not_allFourLegs_of_union site hM 1 (by simp))
  · exact hsingle hE (by decide) (mkConSingle site E 3 1 hE (Or.inr (Or.inr (Or.inl (by simp)))))
      externalEdgesContracted_mkSpiderContracted (not_allFourLegs_of_union site hM 0 (by simp))
  · exact hsingle hE (by decide) (mkConSingle site E 3 2 hE (Or.inr (Or.inr (Or.inr (by simp)))))
      externalEdgesContracted_mkSpiderContracted (not_allFourLegs_of_union site hM 0 (by simp))
  · let M₁' := mkConDouble site E hE 1 0 3 2 (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl)))
      (by decide) (by intro k; fin_cases k <;> decide)
    let M₂' := mkConDouble site E hE 0 2 3 1 (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr (Or.inl rfl))) (by decide) (by intro k; fin_cases k <;> decide)
    have hExt₁ : externalEdgesContracted site M₁' = E := by
      dsimp only [M₁', mkConDouble]; exact externalEdgesContracted_mkSpiderContracted
    have hExt₂ : externalEdgesContracted site M₂' = E := by
      dsimp only [M₂', mkConDouble]; exact externalEdgesContracted_mkSpiderContracted
    have hBA₁ : s(site.B, site.A) ∈ M₁'.edges := by simp [M₁', mkConDouble, mkSpiderContracted]
    have hBA₂ : s(site.B, site.A) ∉ M₂'.edges := by
      simp only [M₂', mkConDouble, mkSpiderContracted, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ (not_mem_G0_diamond site (hE.isMatching.1 h)).1 rfl,
        (site_diamond_ne site).1, (site_diamond_ne site).2.1⟩
    have hall4 : allFourLegs site M := by dsimp only [allFourLegs]; rw [hM]; simp [spLeg]
    rw [Finset.sum_eq_add M₁' M₂' (fun h ↦ hBA₂ (h ▸ hBA₁))]
    · rw [spiderCouplingKernel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hExt₁.symm h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hall4 h), ite_eq_left_iff.mpr (fun h ↦ absurd hBA₁ h),
        spiderCouplingKernel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hExt₂.symm h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hall4 h), ite_eq_right_iff.mpr (fun h ↦ absurd h hBA₂),
        ← add_div, div_self hΔ]
    · rintro M' _ ⟨h1, h2⟩
      rw [spiderCouplingKernel_apply, ite_eq_right_iff.mpr]; intro hEq; exfalso
      rcases contracted_boundary_cases site M' with
        ⟨hB, _⟩ | ⟨hB, _⟩ | ⟨hB, _⟩ | ⟨hB, _⟩ | ⟨hB, _⟩ | ⟨_, he | he⟩
      all_goals
        first
        | exact absurd (extBoundary_unique_S site hE (hEq.symm ▸ hB)) (by decide)
        | exact h1 (SimpleGraph.PerfectMatching.ext (by rw [he, ← hEq]; rfl))
        | exact h2 (SimpleGraph.PerfectMatching.ext (by rw [he, ← hEq]; rfl))
    · exact fun h ↦ absurd (Finset.mem_univ M₁') h
    · exact fun h ↦ absurd (Finset.mem_univ M₂') h

private lemma sum_dimerWeight_mul_spiderCouplingKernel [Fintype V] [DecidableEq V]
    (site : SimpleGraph.SpiderSite G₀) (ν : Sym2 V → ℝ) {w x y z : ℝ} (hΔ : w * z + x * y ≠ 0)
    (M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching) :
    ∑ M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching,
      dimerWeight (spiderExpandedWeight site ν w x y z) M.edges *
        spiderCouplingKernel site w x y z M M' =
      (w * z + x * y) * dimerWeight (spiderContractedWeight site ν w x y z) M'.edges := by
  let E := externalEdgesContracted site M'
  have hpair : ∀ (i₁ i₂ j₁ j₂ : Fin 4) (hE : ExtBoundary site E {i₁, i₂}) (hii : i₁ ≠ i₂)
      (ha : (SimpleGraph.spiderExpandedGraph site).Adj (Sum.inr j₁) (Sum.inr j₂))
      (hdisj : i₁ ≠ j₁ ∧ i₁ ≠ j₂ ∧ i₂ ≠ j₁ ∧ i₂ ≠ j₂)
      (hcov : ∀ k : Fin 4, k = i₁ ∨ k = i₂ ∨ k = j₁ ∨ k = j₂) (c : ℝ),
      spiderExpandedWeight site ν w x y z s(Sum.inr j₁, Sum.inr j₂) = c →
      dimerWeight (spiderContractedWeight site ν w x y z) M'.edges =
        dimerWeight ν E * (c / (w * z + x * y)) →
      ∑ M, dimerWeight (spiderExpandedWeight site ν w x y z) M.edges *
        spiderCouplingKernel site w x y z M M' =
        (w * z + x * y) * dimerWeight (spiderContractedWeight site ν w x y z) M'.edges := by
    intro i₁ i₂ j₁ j₂ hE hii ha hdisj hcov c hc hW'
    let M₀ := mkExpTwoLegs site E i₁ i₂ j₁ j₂ hE hii ha hdisj hcov
    have hnoInl := noInl_of_inr (V := V)
      (I := {spLeg site i₁, spLeg site i₂, s(Sum.inr j₁, Sum.inr j₂)})
      (by intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          exacts [⟨i₁, Sym2.mem_mk_right _ _⟩, ⟨i₂, Sym2.mem_mk_right _ _⟩,
            ⟨j₁, Sym2.mem_mk_left _ _⟩])
    have hExt₀ : externalEdgesExpanded site M₀ = E := by
      dsimp only [M₀, mkExpTwoLegs]; exact externalEdgesExpanded_mkSpiderExpanded hnoInl
    have hnot4 : ¬ allFourLegs site M₀ :=
      not_allFourLegs_of_union site (M := M₀)
        (I := {spLeg site i₁, spLeg site i₂, s(Sum.inr j₁, Sum.inr j₂)})
        (by dsimp only [M₀, mkExpTwoLegs, mkSpiderExpanded]) j₁
        (by simp [hdisj.1.symm, hdisj.2.2.1.symm])
    have hW₀ : dimerWeight (spiderExpandedWeight site ν w x y z) M₀.edges =
        dimerWeight ν E * c := by
      change dimerWeight _ (E.map (spiderInlEmb V) ∪ _) = _
      rw [dimerWeight_expanded_union site ν w x y z hnoInl, dimerWeight_insert _ (by simp [hii]),
        dimerWeight_insert _ (by simp), dimerWeight_singleton,
        spiderExpandedWeight_inl_inr, spiderExpandedWeight_inl_inr, hc]; ring
    rw [Finset.sum_eq_single M₀]
    · rw [spiderCouplingKernel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hExt₀ h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot4), hW₀, hW']; field_simp [hΔ]
    · intro M _ hne
      rw [spiderCouplingKernel_apply, ite_eq_right_iff.mpr
        (fun hEq ↦ absurd (expanded_eq_of_extBoundary site hE (by simp) hEq hExt₀) hne), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ M₀) h
  have hfour : ∀ (hE : ExtBoundary site E Finset.univ) (p : ℝ),
      (if s(site.B, site.A) ∈ M'.edges then w * z / (w * z + x * y)
        else x * y / (w * z + x * y)) = p →
      dimerWeight (spiderContractedWeight site ν w x y z) M'.edges =
        dimerWeight ν E * (p / (w * z + x * y)) →
      ∑ M, dimerWeight (spiderExpandedWeight site ν w x y z) M.edges *
        spiderCouplingKernel site w x y z M M' =
        (w * z + x * y) * dimerWeight (spiderContractedWeight site ν w x y z) M'.edges := by
    intro hE p hp hW'
    let M₀ := mkExpFourLegs site E hE
    have hnoInl := noInl_of_inr
      (I := {spLeg site 0, spLeg site 1, spLeg site 2, spLeg site 3}) (by simp)
    have hExt₀ : externalEdgesExpanded site M₀ = E := by
      dsimp only [M₀, mkExpFourLegs]; exact externalEdgesExpanded_mkSpiderExpanded hnoInl
    have hall4 : allFourLegs site M₀ := by simp [allFourLegs, M₀, mkExpFourLegs, mkSpiderExpanded]
    have hW₀ : dimerWeight (spiderExpandedWeight site ν w x y z) M₀.edges = dimerWeight ν E := by
      change dimerWeight _ (E.map (spiderInlEmb V) ∪ _) = _
      rw [dimerWeight_expanded_union site ν w x y z hnoInl, dimerWeight_insert _ (by simp),
        dimerWeight_insert _ (by simp), dimerWeight_insert _ (by simp), dimerWeight_singleton]; simp
    rw [Finset.sum_eq_single M₀]
    · rw [spiderCouplingKernel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hExt₀ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hall4 h), hp, hW₀, hW']; field_simp [hΔ]
    · intro M _ hne
      rw [spiderCouplingKernel_apply, ite_eq_right_iff.mpr
        (fun hEq ↦ absurd (expanded_eq_of_extBoundary site hE (by decide) hEq hExt₀) hne), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ M₀) h
  rcases contracted_boundary_cases site M' with
    ⟨hE, hM'⟩ | ⟨hE, hM'⟩ | ⟨hE, hM'⟩ | ⟨hE, hM'⟩ | ⟨hE, hM'⟩ | ⟨hE, hM' | hM'⟩
  · let M₁ := mkExpTwoInner site E hE 1 0 3 2 (by simp) (by simp) (by decide)
      (by intro k; fin_cases k <;> decide)
    let M₂ := mkExpTwoInner site E hE 0 2 3 1 (by simp) (by simp) (by decide)
      (by intro k; fin_cases k <;> decide)
    have hno₁ := noInl_of_inr (I := {spD10 V, spD32 V}) (by simp)
    have hno₂ := noInl_of_inr (I := {spD02 V, spD31 V}) (by simp)
    have hExt₁ : externalEdgesExpanded site M₁ = E := by
      dsimp only [M₁, mkExpTwoInner]; exact externalEdgesExpanded_mkSpiderExpanded hno₁
    have hExt₂ : externalEdgesExpanded site M₂ = E := by
      dsimp only [M₂, mkExpTwoInner]; exact externalEdgesExpanded_mkSpiderExpanded hno₂
    have hne : M₁ ≠ M₂ := by
      intro h; have h10 : spD10 V ∈ M₁.edges := by simp [M₁, mkExpTwoInner, mkSpiderExpanded]
      rw [h] at h10
      simp only [M₂, mkExpTwoInner, mkSpiderExpanded, Finset.mem_union, Finset.mem_map,
        Finset.mem_insert, Finset.mem_singleton] at h10
      rcases h10 with ⟨f, _, hf⟩ | h10 | h10
      · exact spiderInlEmb_ne_of_inr f (Sym2.mem_mk_left _ _) hf
      all_goals simp at h10
    have hnot₁ : ¬ allFourLegs site M₁ :=
      not_allFourLegs_of_union site (I := {spD10 V, spD32 V}) rfl 0 (by simp)
    have hnot₂ : ¬ allFourLegs site M₂ :=
      not_allFourLegs_of_union site (I := {spD02 V, spD31 V}) rfl 0 (by simp)
    have hW₁ : dimerWeight (spiderExpandedWeight site ν w x y z) M₁.edges =
        dimerWeight ν E * (w * z) := by
      change dimerWeight _ (E.map (spiderInlEmb V) ∪ _) = _
      rw [dimerWeight_expanded_union site ν w x y z hno₁, dimerWeight_insert _ (by simp),
        dimerWeight_singleton, spiderExpandedWeight_10, spiderExpandedWeight_32]
    have hW₂ : dimerWeight (spiderExpandedWeight site ν w x y z) M₂.edges =
        dimerWeight ν E * (x * y) := by
      change dimerWeight _ (E.map (spiderInlEmb V) ∪ _) = _
      rw [dimerWeight_expanded_union site ν w x y z hno₂, dimerWeight_insert _ (by simp),
        dimerWeight_singleton, spiderExpandedWeight_02, spiderExpandedWeight_31]
    have hW' : dimerWeight (spiderContractedWeight site ν w x y z) M'.edges = dimerWeight ν E := by
      have hU : M'.edges = E ∪ ∅ := by simpa using hM'
      rw [hU, dimerWeight_contracted_union site ν w x y z hE.isMatching (by simp),
        dimerWeight_empty, mul_one]
    rw [Finset.sum_eq_add M₁ M₂ hne]
    · rw [spiderCouplingKernel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hExt₁ h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot₁),
        spiderCouplingKernel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hExt₂ h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot₂), hW₁, hW₂, hW']; ring
    · rintro M _ ⟨h1, h2⟩
      rw [spiderCouplingKernel_apply, ite_eq_right_iff.mpr]; · exact mul_zero _
      · intro hEq; exfalso
        rcases expanded_boundary_cases site M with
          ⟨_, he | he⟩ | ⟨hB, _⟩ | ⟨hB, _⟩ | ⟨hB, _⟩ | ⟨hB, _⟩ | ⟨hB, _⟩
        all_goals
          first
          | exact h1 (SimpleGraph.PerfectMatching.ext (by rw [he, hEq]; rfl))
          | exact h2 (SimpleGraph.PerfectMatching.ext (by rw [he, hEq]; rfl))
          | exact absurd (extBoundary_unique_S site hE (hEq ▸ hB)) (by decide)
    · exact fun h ↦ absurd (Finset.mem_univ M₁) h
    · exact fun h ↦ absurd (Finset.mem_univ M₂) h
  · refine hpair 0 1 3 2 hE (by decide) (by simp) (by decide) (by intro k; fin_cases k <;> decide)
      z (spiderExpandedWeight_32 ..) ?_
    rw [hM', dimerWeight_contracted_union site ν w x y z hE.isMatching (by simp),
      dimerWeight_singleton, spiderContractedWeight_BA]
  · refine hpair 0 2 3 1 hE (by decide) (by simp) (by decide) (by intro k; fin_cases k <;> decide)
      y (spiderExpandedWeight_31 ..) ?_
    rw [hM', dimerWeight_contracted_union site ν w x y z hE.isMatching (by simp),
      dimerWeight_singleton, spiderContractedWeight_AC]
  · refine hpair 3 1 0 2 hE (by decide) (by simp) (by decide) (by intro k; fin_cases k <;> decide)
      x (spiderExpandedWeight_02 ..) ?_
    rw [hM', dimerWeight_contracted_union site ν w x y z hE.isMatching (by simp),
      dimerWeight_singleton, spiderContractedWeight_DB]
  · refine hpair 3 2 1 0 hE (by decide) (by simp) (by decide) (by intro k; fin_cases k <;> decide)
      w (spiderExpandedWeight_10 ..) ?_
    rw [hM', dimerWeight_contracted_union site ν w x y z hE.isMatching (by simp),
      dimerWeight_singleton, spiderContractedWeight_DC]
  · have hBA : s(site.B, site.A) ∈ M'.edges := by rw [hM']; simp
    refine hfour hE (w * z / (w * z + x * y)) (ite_eq_left_iff.mpr fun h ↦ absurd hBA h) ?_
    rw [hM', dimerWeight_contracted_union site ν w x y z hE.isMatching (by simp),
      dimerWeight_insert _ (by simp [(site_diamond_ne site).2.2.1]),
      dimerWeight_singleton, spiderContractedWeight_BA, spiderContractedWeight_DC]; ring
  · have hBA : s(site.B, site.A) ∉ M'.edges := by
      rw [hM']; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ (not_mem_G0_diamond site (hE.isMatching.1 h)).1 rfl,
        (site_diamond_ne site).1, (site_diamond_ne site).2.1⟩
    refine hfour hE (x * y / (w * z + x * y)) (ite_eq_right_iff.mpr fun h ↦ absurd h hBA) ?_
    rw [hM', dimerWeight_contracted_union site ν w x y z hE.isMatching (by simp),
      dimerWeight_insert _ (by simp [(site_diamond_ne site).2.2.2.1]),
      dimerWeight_singleton, spiderContractedWeight_AC, spiderContractedWeight_DB]; ring

/-- Exact urban renewal partition function identity: whenever `w * z + x * y ≠ 0`,
`Z(G_exp) = (w * z + x * y) * Z(G_con)`. -/
theorem dimerPartitionFn_spiderExpanded [Fintype V] [DecidableEq V]
    (site : SimpleGraph.SpiderSite G₀) (ν : Sym2 V → ℝ) {w x y z : ℝ} (hΔ : w * z + x * y ≠ 0) :
    dimerPartitionFn (SimpleGraph.spiderExpandedGraph site) (spiderExpandedWeight site ν w x y z) =
      (w * z + x * y) * dimerPartitionFn (SimpleGraph.spiderContractedGraph site)
        (spiderContractedWeight site ν w x y z) := by
  rw [dimerPartitionFn_def, dimerPartitionFn_def, Finset.mul_sum]
  calc ∑ M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching,
        dimerWeight (spiderExpandedWeight site ν w x y z) M.edges
      = ∑ M, dimerWeight (spiderExpandedWeight site ν w x y z) M.edges *
          ∑ M', spiderCouplingKernel site w x y z M M' :=
        Finset.sum_congr rfl fun M _ ↦ by rw [sum_spiderCouplingKernel_eq_one site hΔ M, mul_one]
    _ = ∑ M, ∑ M', dimerWeight (spiderExpandedWeight site ν w x y z) M.edges *
          spiderCouplingKernel site w x y z M M' := Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
    _ = ∑ M', ∑ M, dimerWeight (spiderExpandedWeight site ν w x y z) M.edges *
          spiderCouplingKernel site w x y z M M' := Finset.sum_comm
    _ = ∑ M', (w * z + x * y) *
          dimerWeight (spiderContractedWeight site ν w x y z) M'.edges :=
        Finset.sum_congr rfl fun M' _ ↦ sum_dimerWeight_mul_spiderCouplingKernel site ν hΔ M'

/-- When `w * z + x * y ≠ 0`, the contracted partition function is nonzero if and only if the
expanded partition function is nonzero. -/
theorem dimerPartitionFn_spiderContracted_ne_zero_iff [Fintype V] [DecidableEq V]
    (site : SimpleGraph.SpiderSite G₀) (ν : Sym2 V → ℝ) {w x y z : ℝ} (hΔ : w * z + x * y ≠ 0) :
    dimerPartitionFn (SimpleGraph.spiderContractedGraph site)
        (spiderContractedWeight site ν w x y z) ≠ 0 ↔
      dimerPartitionFn (SimpleGraph.spiderExpandedGraph site)
        (spiderExpandedWeight site ν w x y z) ≠ 0 := by
  rw [dimerPartitionFn_spiderExpanded site ν hΔ, mul_ne_zero_iff]
  exact ⟨fun h ↦ ⟨hΔ, h⟩, fun h ↦ h.2⟩

/-- Nonnegativity of `ProbabilityTheory.spiderCoupling` under nonnegative external and inner
weights with `w * z + x * y > 0`. -/
theorem spiderCoupling_nonneg [Fintype V] [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    {ν : Sym2 V → ℝ} {w x y z : ℝ} (hν : ∀ e ∈ G₀.edgeSet, 0 ≤ ν e)
    (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hΔ : 0 < w * z + x * y)
    (M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching)
    (M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching) :
    0 ≤ spiderCoupling site ν w x y z M M' := by
  rw [spiderCoupling_def]
  refine mul_nonneg (dimerProb_nonneg ?_ M) (spiderCouplingKernel_nonneg site hw hx hy hz hΔ M M')
  intro e he; induction e using Sym2.ind with | _ a b =>
  cases a with
  | inl u => cases b with
    | inl v => exact hν s(u, v) he
    | inr _ => rw [spiderExpandedWeight_inl_inr]; exact zero_le_one
  | inr _ => cases b with
    | inl _ => rw [spiderExpandedWeight_inr_inl]; exact zero_le_one
    | inr _ =>
      rw [spiderExpandedWeight_def]; dsimp only [Sym2.lift_mk]
      split_ifs <;> first | exact hw | exact hx | exact hy | exact hz | exact le_rfl

/-- `ProbabilityTheory.spiderCoupling` vanishes whenever external edges disagree. -/
theorem spiderCoupling_support [Fintype V] [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (ν : Sym2 V → ℝ) (w x y z : ℝ)
    (M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching)
    (M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching)
    (h : externalEdgesExpanded site M ≠ externalEdgesContracted site M') :
    spiderCoupling site ν w x y z M M' = 0 := by
  rw [spiderCoupling_def, spiderCouplingKernel_apply, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h),
    mul_zero]

/-- The first marginal of `ProbabilityTheory.spiderCoupling` is the expanded dimer distribution. -/
theorem spiderCoupling_fst_marginal [Fintype V] [DecidableEq V]
    (site : SimpleGraph.SpiderSite G₀) (ν : Sym2 V → ℝ) {w x y z : ℝ} (hΔ : w * z + x * y ≠ 0)
    (M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching) :
    ∑ M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching,
      spiderCoupling site ν w x y z M M' =
      dimerProb (SimpleGraph.spiderExpandedGraph site) (spiderExpandedWeight site ν w x y z) M := by
  simp_rw [spiderCoupling_def]
  rw [← Finset.mul_sum, sum_spiderCouplingKernel_eq_one site hΔ M, mul_one]

/-- The second marginal of `ProbabilityTheory.spiderCoupling` is the contracted dimer
distribution. -/
theorem spiderCoupling_snd_marginal [Fintype V] [DecidableEq V]
    (site : SimpleGraph.SpiderSite G₀) (ν : Sym2 V → ℝ) {w x y z : ℝ} (hΔ : w * z + x * y ≠ 0)
    (hZ : dimerPartitionFn (SimpleGraph.spiderExpandedGraph site)
      (spiderExpandedWeight site ν w x y z) ≠ 0)
    (M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching) :
    ∑ M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching,
      spiderCoupling site ν w x y z M M' =
      dimerProb (SimpleGraph.spiderContractedGraph site)
        (spiderContractedWeight site ν w x y z) M' := by
  have hZ' : dimerPartitionFn (SimpleGraph.spiderContractedGraph site)
      (spiderContractedWeight site ν w x y z) ≠ 0 :=
    (dimerPartitionFn_spiderContracted_ne_zero_iff site ν hΔ).mpr hZ
  simp_rw [spiderCoupling_def, dimerProb_def, div_mul_eq_mul_div]
  rw [← Finset.sum_div, div_eq_div_iff hZ hZ',
    sum_dimerWeight_mul_spiderCouplingKernel site ν hΔ M',
    dimerPartitionFn_spiderExpanded site ν hΔ]; ring

/-- Uniqueness of the urban renewal local coupling: any coupling between the expanded and
contracted dimer distributions supported on matching pairs with identical external edges equals
`ProbabilityTheory.spiderCoupling`. -/
theorem spiderCoupling_unique [Fintype V] [DecidableEq V] (site : SimpleGraph.SpiderSite G₀)
    (ν : Sym2 V → ℝ) {w x y z : ℝ} (hΔ : w * z + x * y ≠ 0)
    (hZ : dimerPartitionFn (SimpleGraph.spiderExpandedGraph site)
      (spiderExpandedWeight site ν w x y z) ≠ 0)
    (C : (SimpleGraph.spiderExpandedGraph site).PerfectMatching →
      (SimpleGraph.spiderContractedGraph site).PerfectMatching → ℝ)
    (hsupp : ∀ M M', externalEdgesExpanded site M ≠ externalEdgesContracted site M' → C M M' = 0)
    (hfst : ∀ M, ∑ M', C M M' =
      dimerProb (SimpleGraph.spiderExpandedGraph site) (spiderExpandedWeight site ν w x y z) M)
    (hsnd : ∀ M', ∑ M, C M M' =
      dimerProb (SimpleGraph.spiderContractedGraph site)
        (spiderContractedWeight site ν w x y z) M')
    (M : (SimpleGraph.spiderExpandedGraph site).PerfectMatching)
    (M' : (SimpleGraph.spiderContractedGraph site).PerfectMatching) :
    C M M' = spiderCoupling site ν w x y z M M' := by
  by_cases hExt : externalEdgesExpanded site M = externalEdgesContracted site M'
  · have hfst_case : ∀ {S : Finset (Fin 4)}, ExtBoundary site (externalEdgesExpanded site M) S →
        S ≠ Finset.univ → C M M' = spiderCoupling site ν w x y z M M' := by
      intro S hE hS
      have huniq : ∀ N', N' ≠ M' → externalEdgesExpanded site M ≠ externalEdgesContracted site N' :=
        fun _ hne hEq ↦ hne (contracted_eq_of_extBoundary site hE hS hEq.symm hExt.symm)
      have h1 : ∑ N', C M N' = C M M' := Finset.sum_eq_single M'
        (fun N' _ hne ↦ hsupp M N' (huniq N' hne)) (fun h ↦ absurd (Finset.mem_univ M') h)
      have h2 : ∑ N', spiderCoupling site ν w x y z M N' = spiderCoupling site ν w x y z M M' :=
        Finset.sum_eq_single M'
          (fun N' _ hne ↦ spiderCoupling_support site ν w x y z M N' (huniq N' hne))
          (fun h ↦ absurd (Finset.mem_univ M') h)
      rw [← h1, ← h2, hfst M, spiderCoupling_fst_marginal site ν hΔ M]
    have hsnd_case : ExtBoundary site (externalEdgesExpanded site M) Finset.univ →
        C M M' = spiderCoupling site ν w x y z M M' := fun hE ↦ by
      have huniq : ∀ N, N ≠ M → externalEdgesExpanded site N ≠ externalEdgesContracted site M' :=
        fun _ hne hEq ↦ hne
          (expanded_eq_of_extBoundary site hE (by decide) (hEq.trans hExt.symm) rfl)
      have h1 : ∑ N, C N M' = C M M' := Finset.sum_eq_single M
        (fun N _ hne ↦ hsupp N M' (huniq N hne)) (fun h ↦ absurd (Finset.mem_univ M) h)
      have h2 : ∑ N, spiderCoupling site ν w x y z N M' = spiderCoupling site ν w x y z M M' :=
        Finset.sum_eq_single M (fun N _ hne ↦ spiderCoupling_support site ν w x y z N M'
          (huniq N hne)) (fun h ↦ absurd (Finset.mem_univ M) h)
      rw [← h1, ← h2, hsnd M', spiderCoupling_snd_marginal site ν hΔ hZ M']
    rcases expanded_boundary_cases site M with
      ⟨hE, _⟩ | ⟨hE, _⟩ | ⟨hE, _⟩ | ⟨hE, _⟩ | ⟨hE, _⟩ | ⟨hE, _⟩
    all_goals first | exact hsnd_case hE | exact hfst_case hE (by decide)
  · rw [hsupp M M' hExt, spiderCoupling_support site ν w x y z M M' hExt]

/-! #### Concrete Witness on the Empty Four-Vertex Graph -/

/-- On the empty 4-vertex graph `⊥ : SimpleGraph (Fin 4)` with `SpiderSite.emptyFour`, the expanded
spider graph has a unique perfect matching (the four legs), so its partition function equals `1`. -/
theorem dimerPartitionFn_spiderExpanded_emptyFour (ν : Sym2 (Fin 4) → ℝ) (w x y z : ℝ) :
    dimerPartitionFn (SimpleGraph.spiderExpandedGraph SimpleGraph.SpiderSite.emptyFour)
      (spiderExpandedWeight SimpleGraph.SpiderSite.emptyFour ν w x y z) = 1 := by
  let s := SimpleGraph.SpiderSite.emptyFour
  have hE : ExtBoundary s ∅ Finset.univ := ⟨⟨by simp, by simp⟩, fun v ↦ by
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.mem_univ, forall_true_left,
      false_iff, not_forall, not_ne_iff]; exact ⟨v, by fin_cases v <;> rfl⟩⟩
  let M₀ := mkExpFourLegs s ∅ hE
  have hnoInl := noInl_of_inr (I := {spLeg s 0, spLeg s 1, spLeg s 2, spLeg s 3}) (by simp)
  have hExt₀ : externalEdgesExpanded s M₀ = ∅ := by
    dsimp only [M₀, mkExpFourLegs]; exact externalEdgesExpanded_mkSpiderExpanded hnoInl
  have huniq : ∀ M : (SimpleGraph.spiderExpandedGraph s).PerfectMatching, M = M₀ := fun M ↦ by
    refine expanded_eq_of_extBoundary s hE (by decide) ?_ hExt₀
    ext e; simp only [mem_externalEdgesExpanded_iff, Finset.notMem_empty, iff_false]
    intro he; induction e using Sym2.ind with | _ u v => exact M.adj_of_mem he
  rw [dimerPartitionFn_def, Finset.sum_eq_single M₀ (fun M _ hne ↦ absurd (huniq M) hne)
    (fun h ↦ absurd (Finset.mem_univ M₀) h)]
  change dimerWeight _ (Finset.map (spiderInlEmb (Fin 4)) ∅ ∪ _) = 1
  rw [dimerWeight_expanded_union s ν w x y z hnoInl, dimerWeight_empty, one_mul,
    dimerWeight_insert _ (by simp), dimerWeight_insert _ (by simp),
    dimerWeight_insert _ (by simp), dimerWeight_singleton]; simp

/-- On the empty 4-vertex graph `⊥ : SimpleGraph (Fin 4)` with `SpiderSite.emptyFour`, the
contracted spider graph is the 4-cycle on `Fin 4` with dimer partition function `(w * z + x * y)⁻¹`
whenever `w * z + x * y ≠ 0`. -/
theorem dimerPartitionFn_spiderContracted_emptyFour (ν : Sym2 (Fin 4) → ℝ) {w x y z : ℝ}
    (hΔ : w * z + x * y ≠ 0) :
    dimerPartitionFn (SimpleGraph.spiderContractedGraph SimpleGraph.SpiderSite.emptyFour)
      (spiderContractedWeight SimpleGraph.SpiderSite.emptyFour ν w x y z) =
      (w * z + x * y)⁻¹ := by
  have h := dimerPartitionFn_spiderExpanded SimpleGraph.SpiderSite.emptyFour ν hΔ
  rw [dimerPartitionFn_spiderExpanded_emptyFour] at h
  exact eq_inv_of_mul_eq_one_right h.symm

end SpiderMove

end ProbabilityTheory
