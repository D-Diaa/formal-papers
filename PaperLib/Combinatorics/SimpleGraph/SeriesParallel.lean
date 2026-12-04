/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.CactusGraph.Attach
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Basic.Finite.Sum
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Two-Terminal Series-Parallel Graphs and Treewidth at Most 2

This module formalizes two-terminal series composition (`SimpleGraph.seriesCompose`), parallel
composition (`SimpleGraph.parallelCompose`), inductive two-terminal series-parallel simple graphs
(`SimpleGraph.IsTwoTerminalSeriesParallel`), and series-parallel simple graphs
(`SimpleGraph.IsSeriesParallel`), together with connectedness, finiteness, cross-universe
isomorphism invariance, path and cycle membership, the treewidth bound `G.treewidth ≤ 2`, and
concrete separation witnesses (`cycleGraph 4` is series-parallel, while `completeGraph (Fin 4)` is
not).

## Main declarations

- **Series and parallel compositions**: `SimpleGraph.seriesCompose`,
  `SimpleGraph.seriesCompose_def`, `SimpleGraph.seriesCompose_eq_attachGraph`,
  `SimpleGraph.parallelCompose`, `SimpleGraph.parallelCompose_def`,
  `SimpleGraph.seriesComposeIso`, `SimpleGraph.parallelComposeIso`.
- **Series-parallel classes**: `SimpleGraph.IsTwoTerminalSeriesParallel`,
  `SimpleGraph.IsSeriesParallel`, `SimpleGraph.isSeriesParallel_def`,
  `SimpleGraph.isSeriesParallel_iff`, `SimpleGraph.IsTwoTerminalSeriesParallel.ne`,
  `SimpleGraph.IsTwoTerminalSeriesParallel.symm`,
  `SimpleGraph.IsTwoTerminalSeriesParallel.connected`,
  `SimpleGraph.IsTwoTerminalSeriesParallel.finite`,
  `SimpleGraph.Iso.isTwoTerminalSeriesParallel_iff`,
  `SimpleGraph.IsSeriesParallel.connected`, `SimpleGraph.IsSeriesParallel.finite`,
  `SimpleGraph.Iso.isSeriesParallel_iff`.
- **Canonical families and treewidth bound**:
  `SimpleGraph.isTwoTerminalSeriesParallel_completeGraph_fin_two`,
  `SimpleGraph.isTwoTerminalSeriesParallel_pathGraph`,
  `SimpleGraph.isTwoTerminalSeriesParallel_cycleGraph`,
  `SimpleGraph.isSeriesParallel_pathGraph`, `SimpleGraph.isSeriesParallel_cycleGraph`,
  `SimpleGraph.IsTwoTerminalSeriesParallel.hasTreewidthLe_two`,
  `SimpleGraph.IsSeriesParallel.hasTreewidthLe_two`,
  `SimpleGraph.IsSeriesParallel.treewidth_le_two`,
  `SimpleGraph.isSeriesParallel_cycleGraph_four`,
  `SimpleGraph.not_isSeriesParallel_completeGraph_four`,
  `SimpleGraph.not_isSeriesParallel_bot_fin_two`.
-/

public section

namespace SimpleGraph

open Set

universe u v

/-! ### 1. Series and Parallel Compositions of Two-Terminal Graphs -/

section Compositions

variable {V₁ : Type u} {V₂ : Type v}

/-- **Series composition** of two-terminal graphs `(G₁, s₁, t₁)` and `(G₂, s₂, t₂)`: identifies
the sink `t₁` of `G₁` with the source `s₂` of `G₂`, forming a `SimpleGraph` on
`V₁ ⊕ {y : V₂ // y ≠ s₂}`. Coincides definitionally with
`SimpleGraph.attachGraph G₁ t₁ {y | G₂.Adj s₂ y.1} (G₂.induce {y | y ≠ s₂})`. -/
def seriesCompose (G₁ : SimpleGraph V₁) (t₁ : V₁) (G₂ : SimpleGraph V₂) (s₂ : V₂) :
    SimpleGraph (V₁ ⊕ {y : V₂ // y ≠ s₂}) :=
  attachGraph G₁ t₁ {y : {y : V₂ // y ≠ s₂} | G₂.Adj s₂ y.1} (G₂.induce {y : V₂ | y ≠ s₂})

lemma seriesCompose_eq_attachGraph (G₁ : SimpleGraph V₁) (t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ : V₂) :
    seriesCompose G₁ t₁ G₂ s₂ =
      attachGraph G₁ t₁ {y : {y : V₂ // y ≠ s₂} | G₂.Adj s₂ y.1} (G₂.induce {y : V₂ | y ≠ s₂}) :=
  by rfl

lemma seriesCompose_def (G₁ : SimpleGraph V₁) (t₁ : V₁) (G₂ : SimpleGraph V₂) (s₂ : V₂)
    {a b : V₁ ⊕ {y : V₂ // y ≠ s₂}} :
    (seriesCompose G₁ t₁ G₂ s₂).Adj a b ↔
      match a, b with
      | Sum.inl x, Sum.inl y => G₁.Adj x y
      | Sum.inr y, Sum.inr w => G₂.Adj y.1 w.1
      | Sum.inl x, Sum.inr y => x = t₁ ∧ G₂.Adj s₂ y.1
      | Sum.inr y, Sum.inl x => x = t₁ ∧ G₂.Adj s₂ y.1 := by
  simp only [seriesCompose_eq_attachGraph, attachGraph_def]
  cases a <;> cases b <;> rfl

@[simp, grind =]
lemma seriesCompose_adj_inl_inl (G₁ : SimpleGraph V₁) (t₁ : V₁) (G₂ : SimpleGraph V₂) (s₂ : V₂)
    (x y : V₁) :
    (seriesCompose G₁ t₁ G₂ s₂).Adj (Sum.inl x) (Sum.inl y) ↔ G₁.Adj x y := by rfl

@[simp, grind =]
lemma seriesCompose_adj_inr_inr (G₁ : SimpleGraph V₁) (t₁ : V₁) (G₂ : SimpleGraph V₂) (s₂ : V₂)
    (y w : {y : V₂ // y ≠ s₂}) :
    (seriesCompose G₁ t₁ G₂ s₂).Adj (Sum.inr y) (Sum.inr w) ↔ G₂.Adj y.1 w.1 := by rfl

@[simp, grind =]
lemma seriesCompose_adj_inl_inr (G₁ : SimpleGraph V₁) (t₁ : V₁) (G₂ : SimpleGraph V₂) (s₂ : V₂)
    (x : V₁) (y : {y : V₂ // y ≠ s₂}) :
    (seriesCompose G₁ t₁ G₂ s₂).Adj (Sum.inl x) (Sum.inr y) ↔ x = t₁ ∧ G₂.Adj s₂ y.1 := by rfl

@[simp, grind =]
lemma seriesCompose_adj_inr_inl (G₁ : SimpleGraph V₁) (t₁ : V₁) (G₂ : SimpleGraph V₂) (s₂ : V₂)
    (y : {y : V₂ // y ≠ s₂}) (x : V₁) :
    (seriesCompose G₁ t₁ G₂ s₂).Adj (Sum.inr y) (Sum.inl x) ↔ x = t₁ ∧ G₂.Adj s₂ y.1 := by rfl

instance instDecidableRelSeriesComposeAdj (G₁ : SimpleGraph V₁) (t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ : V₂) [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (seriesCompose G₁ t₁ G₂ s₂).Adj
  | Sum.inl x, Sum.inl y => decidable_of_iff' _ (seriesCompose_adj_inl_inl G₁ t₁ G₂ s₂ x y)
  | Sum.inr y, Sum.inr w => decidable_of_iff' _ (seriesCompose_adj_inr_inr G₁ t₁ G₂ s₂ y w)
  | Sum.inl x, Sum.inr y => decidable_of_iff' _ (seriesCompose_adj_inl_inr G₁ t₁ G₂ s₂ x y)
  | Sum.inr y, Sum.inl x => decidable_of_iff' _ (seriesCompose_adj_inr_inl G₁ t₁ G₂ s₂ y x)

/-- **Parallel composition** of two-terminal graphs `(G₁, s₁, t₁)` and `(G₂, s₂, t₂)`: merges
sources `s₁` with `s₂` and sinks `t₁` with `t₂`, collapsing any duplicate terminal edge `(s, t)`
into a single simple-graph edge. -/
def parallelCompose (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁) (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) :
    SimpleGraph (V₁ ⊕ {y : V₂ // y ≠ s₂ ∧ y ≠ t₂}) where
  Adj a b :=
    match a, b with
    | Sum.inl x, Sum.inl y =>
        G₁.Adj x y ∨ (x ≠ y ∧ ((x = s₁ ∧ y = t₁) ∨ (x = t₁ ∧ y = s₁)) ∧ G₂.Adj s₂ t₂)
    | Sum.inr y, Sum.inr w => G₂.Adj y.1 w.1
    | Sum.inl x, Sum.inr y => (x = s₁ ∧ G₂.Adj s₂ y.1) ∨ (x = t₁ ∧ G₂.Adj t₂ y.1)
    | Sum.inr y, Sum.inl x => (x = s₁ ∧ G₂.Adj y.1 s₂) ∨ (x = t₁ ∧ G₂.Adj y.1 t₂)
  symm := ⟨by
    intro a b h
    rcases a with x | y <;> rcases b with z | w
    · rcases h with h | ⟨hne, hpair, h2⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨hne.symm, hpair.symm.imp And.symm And.symm, h2⟩
    · exact h.imp (And.imp_right Adj.symm) (And.imp_right Adj.symm)
    · exact h.imp (And.imp_right Adj.symm) (And.imp_right Adj.symm)
    · exact h.symm⟩
  loopless := ⟨by
    intro a h
    rcases a with x | y
    · rcases h with h | ⟨hne, _⟩
      · exact G₁.loopless.irrefl x h
      · exact hne rfl
    · exact G₂.loopless.irrefl y.1 h⟩

lemma parallelCompose_def (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁) (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂)
    {a b : V₁ ⊕ {y : V₂ // y ≠ s₂ ∧ y ≠ t₂}} :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj a b ↔
      match a, b with
      | Sum.inl x, Sum.inl y =>
          G₁.Adj x y ∨ (x ≠ y ∧ ((x = s₁ ∧ y = t₁) ∨ (x = t₁ ∧ y = s₁)) ∧ G₂.Adj s₂ t₂)
      | Sum.inr y, Sum.inr w => G₂.Adj y.1 w.1
      | Sum.inl x, Sum.inr y => (x = s₁ ∧ G₂.Adj s₂ y.1) ∨ (x = t₁ ∧ G₂.Adj t₂ y.1)
      | Sum.inr y, Sum.inl x => (x = s₁ ∧ G₂.Adj y.1 s₂) ∨ (x = t₁ ∧ G₂.Adj y.1 t₂) := by
  cases a <;> cases b <;> rfl

@[simp, grind =]
lemma parallelCompose_adj_inl_inl (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) (x y : V₁) :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj (Sum.inl x) (Sum.inl y) ↔
      G₁.Adj x y ∨ (x ≠ y ∧ ((x = s₁ ∧ y = t₁) ∨ (x = t₁ ∧ y = s₁)) ∧ G₂.Adj s₂ t₂) := by rfl

@[simp, grind =]
lemma parallelCompose_adj_inr_inr (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) (y w : {y : V₂ // y ≠ s₂ ∧ y ≠ t₂}) :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj (Sum.inr y) (Sum.inr w) ↔ G₂.Adj y.1 w.1 := by rfl

@[simp, grind =]
lemma parallelCompose_adj_inl_inr (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) (x : V₁) (y : {y : V₂ // y ≠ s₂ ∧ y ≠ t₂}) :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj (Sum.inl x) (Sum.inr y) ↔
      (x = s₁ ∧ G₂.Adj s₂ y.1) ∨ (x = t₁ ∧ G₂.Adj t₂ y.1) := by rfl

@[simp, grind =]
lemma parallelCompose_adj_inr_inl (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) (y : {y : V₂ // y ≠ s₂ ∧ y ≠ t₂}) (x : V₁) :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj (Sum.inr y) (Sum.inl x) ↔
      (x = s₁ ∧ G₂.Adj y.1 s₂) ∨ (x = t₁ ∧ G₂.Adj y.1 t₂) := by rfl

instance instDecidableRelParallelComposeAdj (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) [DecidableEq V₁] [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] : DecidableRel (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj
  | Sum.inl x, Sum.inl y =>
      decidable_of_iff' _ (parallelCompose_adj_inl_inl G₁ s₁ t₁ G₂ s₂ t₂ x y)
  | Sum.inr y, Sum.inr w =>
      decidable_of_iff' _ (parallelCompose_adj_inr_inr G₁ s₁ t₁ G₂ s₂ t₂ y w)
  | Sum.inl x, Sum.inr y =>
      decidable_of_iff' _ (parallelCompose_adj_inl_inr G₁ s₁ t₁ G₂ s₂ t₂ x y)
  | Sum.inr y, Sum.inl x =>
      decidable_of_iff' _ (parallelCompose_adj_inr_inl G₁ s₁ t₁ G₂ s₂ t₂ y x)

private lemma seriesCompose_map_adj_iff {W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {t₁ : V₁} {s₂ : V₂} {t₁' : W₁} {s₂' : W₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (ht₁ : e₁ t₁ = t₁') (hs₂ : e₂ s₂ = s₂')
    (f : V₁ ⊕ {y : V₂ // y ≠ s₂} → W₁ ⊕ {y : W₂ // y ≠ s₂'})
    (hf_inl : ∀ x, f (Sum.inl x) = Sum.inl (e₁ x))
    (hf_inr : ∀ y : {y : V₂ // y ≠ s₂}, f (Sum.inr y) =
      Sum.inr ⟨e₂ y.1, fun h ↦ y.2 (e₂.injective (h.trans hs₂.symm))⟩)
    (a b : V₁ ⊕ {y : V₂ // y ≠ s₂}) :
    (seriesCompose H₁ t₁' H₂ s₂').Adj (f a) (f b) ↔ (seriesCompose G₁ t₁ G₂ s₂).Adj a b := by
  rcases a with x | y <;> rcases b with z | w <;> simp only [hf_inl, hf_inr,
    seriesCompose_adj_inl_inl, seriesCompose_adj_inr_inr, seriesCompose_adj_inl_inr,
    seriesCompose_adj_inr_inl]
  · exact e₁.map_adj_iff
  · refine and_congr ⟨fun h ↦ e₁.injective (h.trans ht₁.symm), fun h ↦ ht₁ ▸ congrArg e₁ h⟩ ?_
    rw [← hs₂]; exact e₂.map_adj_iff
  · refine and_congr ⟨fun h ↦ e₁.injective (h.trans ht₁.symm), fun h ↦ ht₁ ▸ congrArg e₁ h⟩ ?_
    rw [← hs₂]; exact e₂.map_adj_iff
  · exact e₂.map_adj_iff

/-- Graph isomorphism on `seriesCompose` induced by terminal-preserving graph isomorphisms. -/
def seriesComposeIso {W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {t₁ : V₁} {s₂ : V₂} {t₁' : W₁} {s₂' : W₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (ht₁ : e₁ t₁ = t₁') (hs₂ : e₂ s₂ = s₂') :
    seriesCompose G₁ t₁ G₂ s₂ ≃g seriesCompose H₁ t₁' H₂ s₂' where
  toEquiv := Equiv.sumCongr e₁.toEquiv
    { toFun := fun y ↦ ⟨e₂ y.1, fun h ↦ y.2 (e₂.injective (h.trans hs₂.symm))⟩
      invFun := fun w ↦ ⟨e₂.symm w.1, fun h ↦ w.2 ((e₂.symm_apply_eq.mp h).trans hs₂)⟩
      left_inv := fun y ↦ Subtype.ext (e₂.symm_apply_apply y.1)
      right_inv := fun w ↦ Subtype.ext (e₂.apply_symm_apply w.1) }
  map_rel_iff' := fun {a b} ↦
    seriesCompose_map_adj_iff e₁ e₂ ht₁ hs₂ _ (fun _ ↦ rfl) (fun _ ↦ rfl) a b

@[simp]
lemma seriesComposeIso_apply_inl {W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {t₁ : V₁} {s₂ : V₂} {t₁' : W₁} {s₂' : W₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (ht₁ : e₁ t₁ = t₁') (hs₂ : e₂ s₂ = s₂') (x : V₁) :
    seriesComposeIso e₁ e₂ ht₁ hs₂ (Sum.inl x) = Sum.inl (e₁ x) := by rfl

@[simp]
lemma seriesComposeIso_apply_inr {W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {t₁ : V₁} {s₂ : V₂} {t₁' : W₁} {s₂' : W₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (ht₁ : e₁ t₁ = t₁') (hs₂ : e₂ s₂ = s₂')
    (y : {y : V₂ // y ≠ s₂}) :
    (seriesComposeIso e₁ e₂ ht₁ hs₂ (Sum.inr y) : W₁ ⊕ {w : W₂ // w ≠ s₂'}) =
      Sum.inr ⟨e₂ y.1, fun h ↦ y.2 (e₂.injective (h.trans hs₂.symm))⟩ := by rfl

/-- Graph isomorphism on `parallelCompose` induced by terminal-preserving graph isomorphisms. -/
def parallelComposeIso {W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {s₁ t₁ : V₁} {s₂ t₂ : V₂} {s₁' t₁' : W₁} {s₂' t₂' : W₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂)
    (hs₁ : e₁ s₁ = s₁') (ht₁ : e₁ t₁ = t₁') (hs₂ : e₂ s₂ = s₂') (ht₂ : e₂ t₂ = t₂') :
    parallelCompose G₁ s₁ t₁ G₂ s₂ t₂ ≃g parallelCompose H₁ s₁' t₁' H₂ s₂' t₂' where
  toEquiv := Equiv.sumCongr e₁.toEquiv
    { toFun := fun y ↦ ⟨e₂ y.1, fun h ↦ y.2.1 (e₂.injective (h.trans hs₂.symm)),
        fun h ↦ y.2.2 (e₂.injective (h.trans ht₂.symm))⟩
      invFun := fun w ↦ ⟨e₂.symm w.1,
        fun h ↦ w.2.1 ((e₂.symm_apply_eq.mp h).trans hs₂),
        fun h ↦ w.2.2 ((e₂.symm_apply_eq.mp h).trans ht₂)⟩
      left_inv := fun y ↦ Subtype.ext (e₂.symm_apply_apply y.1)
      right_inv := fun w ↦ Subtype.ext (e₂.apply_symm_apply w.1) }
  map_rel_iff' := by
    intro a b
    rcases a with x | y <;> rcases b with z | w <;>
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.coe_fn_mk,
        RelIso.coe_fn_toEquiv, parallelCompose_adj_inl_inl, parallelCompose_adj_inr_inr,
        parallelCompose_adj_inl_inr, parallelCompose_adj_inr_inl]
    · rw [e₁.map_adj_iff, e₁.injective.ne_iff, ← hs₁, ← ht₁, ← hs₂, ← ht₂, e₂.map_adj_iff]
      simp only [e₁.injective.eq_iff]
    · rw [← hs₁, ← ht₁, ← hs₂, ← ht₂, e₁.injective.eq_iff, e₁.injective.eq_iff,
        e₂.map_adj_iff, e₂.map_adj_iff]
    · rw [← hs₁, ← ht₁, ← hs₂, ← ht₂, e₁.injective.eq_iff, e₁.injective.eq_iff,
        e₂.map_adj_iff, e₂.map_adj_iff]
    · exact e₂.map_adj_iff

@[simp]
lemma parallelComposeIso_apply_inl {W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {s₁ t₁ : V₁} {s₂ t₂ : V₂} {s₁' t₁' : W₁} {s₂' t₂' : W₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂)
    (hs₁ : e₁ s₁ = s₁') (ht₁ : e₁ t₁ = t₁') (hs₂ : e₂ s₂ = s₂') (ht₂ : e₂ t₂ = t₂') (x : V₁) :
    parallelComposeIso e₁ e₂ hs₁ ht₁ hs₂ ht₂ (Sum.inl x) = Sum.inl (e₁ x) := by rfl

@[simp]
lemma parallelComposeIso_apply_inr {W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {s₁ t₁ : V₁} {s₂ t₂ : V₂} {s₁' t₁' : W₁} {s₂' t₂' : W₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂)
    (hs₁ : e₁ s₁ = s₁') (ht₁ : e₁ t₁ = t₁') (hs₂ : e₂ s₂ = s₂') (ht₂ : e₂ t₂ = t₂')
    (y : {y : V₂ // y ≠ s₂ ∧ y ≠ t₂}) :
    (parallelComposeIso e₁ e₂ hs₁ ht₁ hs₂ ht₂ (Sum.inr y) :
        W₁ ⊕ {w : W₂ // w ≠ s₂' ∧ w ≠ t₂'}) =
      Sum.inr ⟨e₂ y.1, fun h ↦ y.2.1 (e₂.injective (h.trans hs₂.symm)),
        fun h ↦ y.2.2 (e₂.injective (h.trans ht₂.symm))⟩ := by rfl

private noncomputable def seriesComposeSwapIso (G₁ : SimpleGraph V₁) (t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ : V₂) :
    seriesCompose G₁ t₁ G₂ s₂ ≃g seriesCompose G₂ s₂ G₁ t₁ where
  toEquiv := by
    classical
    exact
      { toFun := Sum.elim (fun x ↦ if hx : x = t₁ then Sum.inl s₂ else Sum.inr ⟨x, hx⟩)
          (fun y ↦ Sum.inl y.1)
        invFun := Sum.elim (fun y ↦ if hy : y = s₂ then Sum.inl t₁ else Sum.inr ⟨y, hy⟩)
          (fun x ↦ Sum.inl x.1)
        left_inv := fun a ↦ by
          rcases a with x | y
          · by_cases hx : x = t₁ <;> simp [hx]
          · simp [y.2]
        right_inv := fun b ↦ by
          rcases b with y | x
          · by_cases hy : y = s₂ <;> simp [hy]
          · simp [x.2] }
  map_rel_iff' := by
    intro a b
    rcases a with x | y <;> rcases b with z | w <;> dsimp
    · by_cases hx : x = t₁ <;> by_cases hz : z = t₁ <;>
        simp [hx, hz, G₁.adj_comm]
    · by_cases hx : x = t₁ <;> simp [hx, w.2]
    · by_cases hz : z = t₁ <;> simp [hz, y.2, G₂.adj_comm]
    · simp

private def parallelComposeSwapIso (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) :
    parallelCompose G₁ s₁ t₁ G₂ s₂ t₂ ≃g parallelCompose G₁ t₁ s₁ G₂ t₂ s₂ where
  toEquiv := Equiv.sumCongr (Equiv.refl V₁)
    { toFun := fun y ↦ ⟨y.1, y.2.2, y.2.1⟩
      invFun := fun y ↦ ⟨y.1, y.2.2, y.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    intro a b
    rcases a with x | y <;> rcases b with z | w
    · simp [parallelCompose_adj_inl_inl, G₂.adj_comm, or_comm]
    · simp [parallelCompose_adj_inl_inr, or_comm]
    · simp [parallelCompose_adj_inr_inl, or_comm]
    · simp [parallelCompose_adj_inr_inr]

end Compositions

/-! ### 2. Two-Terminal Series-Parallel and Series-Parallel Graphs -/

section SeriesParallelClass

/-- A two-terminal graph `(G, s, t)` on `V : Type u` is **two-terminal series-parallel**
(`IsTwoTerminalSeriesParallel G s t`) if it is obtained from `K₂` (`completeGraph (Fin 2)`) via
graph isomorphisms, series compositions (`seriesCompose`), and parallel compositions
(`parallelCompose`). -/
inductive IsTwoTerminalSeriesParallel : ∀ {V : Type u}, SimpleGraph V → V → V → Prop where
  | edge {V : Type u} {G : SimpleGraph V} {s t : V} (hst : s ≠ t)
      (e : G ≃g completeGraph (Fin 2)) :
      IsTwoTerminalSeriesParallel G s t
  | iso {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
      {s₁ t₁ : V₁} {s₂ t₂ : V₂} (e : G₁ ≃g G₂) (hs : e s₁ = s₂) (ht : e t₁ = t₂) :
      IsTwoTerminalSeriesParallel G₁ s₁ t₁ → IsTwoTerminalSeriesParallel G₂ s₂ t₂
  | series {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
      {s₁ t₁ : V₁} {s₂ t₂ : V₂}
      (h₁ : IsTwoTerminalSeriesParallel G₁ s₁ t₁)
      (h₂ : IsTwoTerminalSeriesParallel G₂ s₂ t₂)
      (hne₂ : s₂ ≠ t₂) :
      IsTwoTerminalSeriesParallel (seriesCompose G₁ t₁ G₂ s₂) (Sum.inl s₁)
        (Sum.inr ⟨t₂, hne₂.symm⟩)
  | parallel {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
      {s₁ t₁ : V₁} {s₂ t₂ : V₂}
      (h₁ : IsTwoTerminalSeriesParallel G₁ s₁ t₁)
      (h₂ : IsTwoTerminalSeriesParallel G₂ s₂ t₂) :
      IsTwoTerminalSeriesParallel (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂) (Sum.inl s₁) (Sum.inl t₁)

/-- The terminals `s` and `t` of any two-terminal series-parallel graph `(G, s, t)` are distinct.
-/
theorem IsTwoTerminalSeriesParallel.ne {V : Type u} {G : SimpleGraph V} {s t : V}
    (h : G.IsTwoTerminalSeriesParallel s t) : s ≠ t := by
  induction h with
  | edge hst _ => exact hst
  | iso e hs ht _ ih =>
      intro hst
      exact ih (e.injective (hs.trans (hst.trans ht.symm)))
  | series _ _ _ _ _ => exact Sum.inl_ne_inr
  | parallel _ _ ih₁ _ => exact fun h ↦ ih₁ (Sum.inl.inj h)

/-- Simpler series-composition constructor whose distinctness side condition is supplied by
`h₂.ne`. -/
theorem IsTwoTerminalSeriesParallel.series' {V₁ V₂ : Type u}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {s₁ t₁ : V₁} {s₂ t₂ : V₂}
    (h₁ : G₁.IsTwoTerminalSeriesParallel s₁ t₁)
    (h₂ : G₂.IsTwoTerminalSeriesParallel s₂ t₂) :
    (seriesCompose G₁ t₁ G₂ s₂).IsTwoTerminalSeriesParallel (Sum.inl s₁)
      (Sum.inr ⟨t₂, h₂.ne.symm⟩) :=
  IsTwoTerminalSeriesParallel.series h₁ h₂ h₂.ne

/-- Two-terminal series-parallelness is symmetric in the source and sink terminals `s` and `t`. -/
theorem IsTwoTerminalSeriesParallel.symm {V : Type u} {G : SimpleGraph V} {s t : V}
    (h : G.IsTwoTerminalSeriesParallel s t) : G.IsTwoTerminalSeriesParallel t s := by
  induction h with
  | edge hst e => exact IsTwoTerminalSeriesParallel.edge hst.symm e
  | iso e hs ht _ ih => exact IsTwoTerminalSeriesParallel.iso e ht hs ih
  | @series _ _ G₁ G₂ s₁ t₁ s₂ t₂ _ _ hne₂ ih₁ ih₂ =>
      have hne₁ : t₁ ≠ s₁ := ih₁.ne
      have hsub := IsTwoTerminalSeriesParallel.series ih₂ ih₁ hne₁
      refine IsTwoTerminalSeriesParallel.iso (seriesComposeSwapIso G₂ s₂ G₁ t₁) ?_ ?_ hsub
      · simp [seriesComposeSwapIso, hne₂.symm]
      · simp [seriesComposeSwapIso]
  | @parallel _ _ G₁ G₂ s₁ t₁ s₂ t₂ _ _ ih₁ ih₂ =>
      have hsub := IsTwoTerminalSeriesParallel.parallel ih₁ ih₂
      exact IsTwoTerminalSeriesParallel.iso (parallelComposeSwapIso G₁ t₁ s₁ G₂ t₂ s₂) rfl rfl hsub

/-- Every two-terminal series-parallel graph has a finite vertex type. -/
theorem IsTwoTerminalSeriesParallel.finite {V : Type u} {G : SimpleGraph V} {s t : V}
    (h : G.IsTwoTerminalSeriesParallel s t) : Finite V := by
  induction h with
  | edge _ e => exact Finite.of_equiv (Fin 2) e.toEquiv.symm
  | iso e _ _ _ ih => exact @Finite.of_equiv _ _ ih e.toEquiv
  | series _ _ _ ih₁ ih₂ =>
      let _ : Finite _ := ih₁
      let _ : Finite _ := ih₂
      exact inferInstance
  | parallel _ _ ih₁ ih₂ =>
      let _ : Finite _ := ih₁
      let _ : Finite _ := ih₂
      exact inferInstance

private lemma connected_seriesCompose {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (t₁ : V₁) (s₂ : V₂) (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) :
    (seriesCompose G₁ t₁ G₂ s₂).Connected := by
  classical
  refine Connected.mk (fun a b ↦ ?_) (nonempty := ⟨Sum.inl t₁⟩)
  have hreach (z : V₁ ⊕ {y : V₂ // y ≠ s₂}) :
      (seriesCompose G₁ t₁ G₂ s₂).Reachable (Sum.inl t₁) z := by
    rcases z with x | ⟨y, hy⟩
    · obtain ⟨p⟩ := hG₁.preconnected t₁ x
      exact ⟨p.map (attachGraphInlEmb _ _ _ _).toHom⟩
    · obtain ⟨p⟩ := hG₂.preconnected s₂ y
      obtain ⟨q, hq⟩ := p.toPath
      cases q with
      | nil => exact (hy rfl).elim
      | @cons _ w _ hadj q' =>
          have hw : w ≠ s₂ := hadj.ne.symm
          have hadj1 : (seriesCompose G₁ t₁ G₂ s₂).Adj (Sum.inl t₁) (Sum.inr ⟨w, hw⟩) :=
            ⟨rfl, hadj⟩
          have hnot : s₂ ∉ q'.support := fun hs₂ ↦ by
            have hnodup := hq.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnodup
            exact hnodup.1 hs₂
          let ι : G₂.induce {v | v ≠ s₂} →g seriesCompose G₁ t₁ G₂ s₂ :=
            (attachGraphInrEmb _ _ _ _).toHom
          have hreach2 : (seriesCompose G₁ t₁ G₂ s₂).Reachable
              (Sum.inr ⟨w, hw⟩) (Sum.inr ⟨y, hy⟩) := by
            have hin : (G₂.induce {v | v ≠ s₂}).Reachable ⟨w, hw⟩ ⟨y, hy⟩ :=
              ⟨q'.induce {v | v ≠ s₂} fun z hz ↦ fun heq ↦ hnot (heq ▸ hz)⟩
            exact hin.map ι
          exact hadj1.reachable.trans hreach2
  exact (hreach a).symm.trans (hreach b)

private lemma connected_parallelCompose {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {s₁ t₁ : V₁} {s₂ t₂ : V₂} (hst₁ : s₁ ≠ t₁)
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Connected := by
  classical
  refine Connected.mk (fun a b ↦ ?_) (nonempty := ⟨Sum.inl s₁⟩)
  let φ₁ : G₁ →g parallelCompose G₁ s₁ t₁ G₂ s₂ t₂ :=
    { toFun := Sum.inl
      map_rel' := fun hadj ↦ Or.inl hadj }
  let f₂ : V₂ → V₁ ⊕ {y : V₂ // y ≠ s₂ ∧ y ≠ t₂} := fun y ↦
    if hys : y = s₂ then Sum.inl s₁
    else if hyt : y = t₂ then Sum.inl t₁ else Sum.inr ⟨y, hys, hyt⟩
  let φ₂ : G₂ →g parallelCompose G₁ s₁ t₁ G₂ s₂ t₂ :=
    { toFun := f₂
      map_rel' := by
        intro u v huv
        by_cases hus : u = s₂ <;> by_cases hvs : v = s₂
        · subst u v; exact (G₂.loopless.irrefl _ huv).elim
        · subst u
          by_cases hvt : v = t₂
          · subst v
            have hf_u : f₂ s₂ = Sum.inl s₁ := by simp [f₂]
            have hf_v : f₂ t₂ = Sum.inl t₁ := by simp [f₂, huv.ne.symm]
            rw [hf_u, hf_v, parallelCompose_adj_inl_inl]
            exact Or.inr ⟨hst₁, Or.inl ⟨rfl, rfl⟩, huv⟩
          · dsimp [f₂]; simp [hvs, hvt, huv]
        · subst v
          by_cases hut : u = t₂
          · subst u
            have hf_u : f₂ t₂ = Sum.inl t₁ := by simp [f₂, huv.ne]
            have hf_v : f₂ s₂ = Sum.inl s₁ := by simp [f₂]
            rw [hf_u, hf_v, parallelCompose_adj_inl_inl]
            exact Or.inr ⟨hst₁.symm, Or.inr ⟨rfl, rfl⟩, huv.symm⟩
          · dsimp [f₂]; simp [hus, hut, huv]
        · by_cases hut : u = t₂ <;> by_cases hvt : v = t₂
          · subst u v; exact (G₂.loopless.irrefl _ huv).elim
          · subst u; dsimp [f₂]; simp [hus, hvs, hvt, huv]
          · subst v; dsimp [f₂]; simp [hus, hvs, hut, huv]
          · dsimp [f₂]; simp [hus, hvs, hut, hvt, huv] }
  have hreach (z : V₁ ⊕ {y : V₂ // y ≠ s₂ ∧ y ≠ t₂}) :
      (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Reachable (Sum.inl s₁) z := by
    rcases z with x | y
    · exact (hG₁.preconnected s₁ x).map φ₁
    · obtain ⟨p⟩ := hG₂.preconnected s₂ y.1
      have hf₂_s₂ : φ₂ s₂ = Sum.inl s₁ := by simp [φ₂, f₂]
      have hf₂_y : φ₂ y.1 = Sum.inr y := by simp [φ₂, f₂, y.2.1, y.2.2]
      rw [← hf₂_s₂, ← hf₂_y]
      exact ⟨p.map φ₂⟩
  exact (hreach a).symm.trans (hreach b)

/-- Every two-terminal series-parallel graph is connected. -/
theorem IsTwoTerminalSeriesParallel.connected {V : Type u} {G : SimpleGraph V} {s t : V}
    (h : G.IsTwoTerminalSeriesParallel s t) : G.Connected := by
  induction h with
  | edge _ e => exact e.symm.connected_iff.mp (Connected.mk (fun a b ↦
      if hab : a = b then hab ▸ Reachable.refl a
      else Adj.reachable (by simp [hab])) (nonempty := ⟨0⟩))
  | iso e _ _ _ ih => exact e.connected_iff.mp ih
  | series _ _ _ ih₁ ih₂ => exact connected_seriesCompose _ _ ih₁ ih₂
  | parallel h₁ _ ih₁ ih₂ => exact connected_parallelCompose h₁.ne ih₁ ih₂

private lemma isTwoTerminalSeriesParallel_cross_imp {V₁ : Type u} {G₁ : SimpleGraph V₁}
    {s₁ t₁ : V₁} (h : G₁.IsTwoTerminalSeriesParallel s₁ t₁) :
    ∀ {V₂ : Type v} {G₂ : SimpleGraph V₂} {s₂ t₂ : V₂} (e : G₁ ≃g G₂),
      e s₁ = s₂ → e t₁ = t₂ → G₂.IsTwoTerminalSeriesParallel s₂ t₂ := by
  induction h with
  | @edge V₁ G₁ s₁ t₁ hst e₀ =>
      intro V₂ G₂ s₂ t₂ e hs ht
      have hst₂ : s₂ ≠ t₂ := fun h ↦ hst (e.injective (hs.trans (h.trans ht.symm)))
      exact IsTwoTerminalSeriesParallel.edge hst₂ (e.symm.trans e₀)
  | @iso V₁ W₁ G₁ H₁ s₁ t₁ r₁ p₁ e₀ hs₀ ht₀ _ ih =>
      intro V₂ G₂ s₂ t₂ e hs ht
      exact ih (e₀.trans e) (by simp [hs₀, hs]) (by simp [ht₀, ht])
  | @series V₁ W₁ G₁ H₁ s₁ t₁ r₁ p₁ h₁ h₂ hne₂ ih₁ ih₂ =>
      intro V₂ G₂ s₂ t₂ e hs ht
      have fin₁ : Finite V₁ := h₁.finite
      have fin₂ : Finite W₁ := h₂.finite
      let f₁ : V₁ ≃ ULift.{v} (Fin (Nat.card V₁)) :=
        (Finite.equivFin V₁).trans Equiv.ulift.symm
      let f₂ : W₁ ≃ ULift.{v} (Fin (Nat.card W₁)) :=
        (Finite.equivFin W₁).trans Equiv.ulift.symm
      let K₁ : SimpleGraph (ULift.{v} (Fin (Nat.card V₁))) := G₁.comap f₁.symm
      let K₂ : SimpleGraph (ULift.{v} (Fin (Nat.card W₁))) := H₁.comap f₂.symm
      let iso₁ : G₁ ≃g K₁ := { toEquiv := f₁, map_rel_iff' := by simp [K₁] }
      let iso₂ : H₁ ≃g K₂ := { toEquiv := f₂, map_rel_iff' := by simp [K₂] }
      have hk₁ : K₁.IsTwoTerminalSeriesParallel (iso₁ s₁) (iso₁ t₁) := ih₁ iso₁ rfl rfl
      have hk₂ : K₂.IsTwoTerminalSeriesParallel (iso₂ r₁) (iso₂ p₁) := ih₂ iso₂ rfl rfl
      have hne_k₂ : iso₂ r₁ ≠ iso₂ p₁ := fun h ↦ hne₂ (iso₂.injective h)
      have hser := IsTwoTerminalSeriesParallel.series hk₁ hk₂ hne_k₂
      let phi := seriesComposeIso (t₁ := t₁) (s₂ := r₁) (t₁' := iso₁ t₁) (s₂' := iso₂ r₁)
        iso₁ iso₂ rfl rfl
      let isoS := phi.symm.trans e
      refine IsTwoTerminalSeriesParallel.iso isoS ?_ ?_ hser
      · change e (phi.symm (Sum.inl (iso₁ s₁))) = s₂
        rw [← seriesComposeIso_apply_inl (t₁ := t₁) (s₂ := r₁)
          (t₁' := iso₁ t₁) (s₂' := iso₂ r₁) iso₁ iso₂ rfl rfl s₁]
        change e (phi.symm (phi (Sum.inl s₁))) = s₂
        rw [phi.symm_apply_apply]; exact hs
      · have hpinr : phi (Sum.inr ⟨p₁, hne₂.symm⟩) = Sum.inr ⟨iso₂ p₁, hne_k₂.symm⟩ :=
          seriesComposeIso_apply_inr (t₁ := t₁) (s₂ := r₁)
            (t₁' := iso₁ t₁) (s₂' := iso₂ r₁) iso₁ iso₂ rfl rfl ⟨p₁, hne₂.symm⟩
        change e (phi.symm (Sum.inr ⟨iso₂ p₁, hne_k₂.symm⟩)) = t₂
        rw [← hpinr, phi.symm_apply_apply]; exact ht
  | @parallel V₁ W₁ G₁ H₁ s₁ t₁ r₁ p₁ h₁ h₂ ih₁ ih₂ =>
      intro V₂ G₂ s₂ t₂ e hs ht
      have fin₁ : Finite V₁ := h₁.finite
      have fin₂ : Finite W₁ := h₂.finite
      let f₁ : V₁ ≃ ULift.{v} (Fin (Nat.card V₁)) :=
        (Finite.equivFin V₁).trans Equiv.ulift.symm
      let f₂ : W₁ ≃ ULift.{v} (Fin (Nat.card W₁)) :=
        (Finite.equivFin W₁).trans Equiv.ulift.symm
      let K₁ : SimpleGraph (ULift.{v} (Fin (Nat.card V₁))) := G₁.comap f₁.symm
      let K₂ : SimpleGraph (ULift.{v} (Fin (Nat.card W₁))) := H₁.comap f₂.symm
      let iso₁ : G₁ ≃g K₁ := { toEquiv := f₁, map_rel_iff' := by simp [K₁] }
      let iso₂ : H₁ ≃g K₂ := { toEquiv := f₂, map_rel_iff' := by simp [K₂] }
      have hk₁ : K₁.IsTwoTerminalSeriesParallel (iso₁ s₁) (iso₁ t₁) := ih₁ iso₁ rfl rfl
      have hk₂ : K₂.IsTwoTerminalSeriesParallel (iso₂ r₁) (iso₂ p₁) := ih₂ iso₂ rfl rfl
      have hpar := IsTwoTerminalSeriesParallel.parallel hk₁ hk₂
      let phi := parallelComposeIso (s₁ := s₁) (t₁ := t₁) (s₂ := r₁) (t₂ := p₁)
        (s₁' := iso₁ s₁) (t₁' := iso₁ t₁) (s₂' := iso₂ r₁) (t₂' := iso₂ p₁)
        iso₁ iso₂ rfl rfl rfl rfl
      let isoP := phi.symm.trans e
      refine IsTwoTerminalSeriesParallel.iso isoP ?_ ?_ hpar
      · change e (phi.symm (Sum.inl (iso₁ s₁))) = s₂
        rw [← parallelComposeIso_apply_inl (s₁ := s₁) (t₁ := t₁) (s₂ := r₁) (t₂ := p₁)
          (s₁' := iso₁ s₁) (t₁' := iso₁ t₁) (s₂' := iso₂ r₁) (t₂' := iso₂ p₁)
          iso₁ iso₂ rfl rfl rfl rfl s₁]
        change e (phi.symm (phi (Sum.inl s₁))) = s₂
        rw [phi.symm_apply_apply]; exact hs
      · change e (phi.symm (Sum.inl (iso₁ t₁))) = t₂
        rw [← parallelComposeIso_apply_inl (s₁ := s₁) (t₁ := t₁) (s₂ := r₁) (t₂ := p₁)
          (s₁' := iso₁ s₁) (t₁' := iso₁ t₁) (s₂' := iso₂ r₁) (t₂' := iso₂ p₁)
          iso₁ iso₂ rfl rfl rfl rfl t₁]
        change e (phi.symm (phi (Sum.inl t₁))) = t₂
        rw [phi.symm_apply_apply]; exact ht

/-- Cross-universe graph isomorphism invariance of `SimpleGraph.IsTwoTerminalSeriesParallel`. -/
theorem Iso.isTwoTerminalSeriesParallel_iff {V₁ : Type u} {V₂ : Type v}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {s₁ t₁ : V₁} {s₂ t₂ : V₂}
    (e : G₁ ≃g G₂) (hs : e s₁ = s₂) (ht : e t₁ = t₂) :
    G₁.IsTwoTerminalSeriesParallel s₁ t₁ ↔ G₂.IsTwoTerminalSeriesParallel s₂ t₂ :=
  ⟨fun h ↦ isTwoTerminalSeriesParallel_cross_imp h e hs ht,
   fun h ↦ isTwoTerminalSeriesParallel_cross_imp h e.symm
     (e.symm_apply_eq.mpr hs.symm) (e.symm_apply_eq.mpr ht.symm)⟩

/-- A simple graph `G` is **series-parallel** (`G.IsSeriesParallel`) if there exist source and
sink vertices `s, t : V` such that `G.IsTwoTerminalSeriesParallel s t`.

Note that this is the classical two-terminal notion of series-parallel graphs (in particular,
every such graph is connected and has at least two vertices), which is strictly stronger than
the class of generalized series-parallel ($K_4$-minor-free, equivalently treewidth $\le 2$)
graphs. -/
def IsSeriesParallel {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ s t : V, G.IsTwoTerminalSeriesParallel s t

lemma isSeriesParallel_def {V : Type u} (G : SimpleGraph V) :
    G.IsSeriesParallel = ∃ s t : V, G.IsTwoTerminalSeriesParallel s t := by rfl

lemma isSeriesParallel_iff {V : Type u} (G : SimpleGraph V) :
    G.IsSeriesParallel ↔ ∃ s t : V, G.IsTwoTerminalSeriesParallel s t := by rfl

theorem IsTwoTerminalSeriesParallel.isSeriesParallel {V : Type u} {G : SimpleGraph V} {s t : V}
    (h : G.IsTwoTerminalSeriesParallel s t) : G.IsSeriesParallel :=
  ⟨s, t, h⟩

/-- Every series-parallel simple graph is connected. -/
theorem IsSeriesParallel.connected {V : Type u} {G : SimpleGraph V} (h : G.IsSeriesParallel) :
    G.Connected :=
  let ⟨_, _, hst⟩ := h; hst.connected

/-- Every series-parallel simple graph has a finite vertex type. -/
theorem IsSeriesParallel.finite {V : Type u} {G : SimpleGraph V} (h : G.IsSeriesParallel) :
    Finite V :=
  let ⟨_, _, hst⟩ := h; hst.finite

/-- Cross-universe graph isomorphism invariance of `SimpleGraph.IsSeriesParallel`. -/
theorem Iso.isSeriesParallel_iff {V₁ : Type u} {V₂ : Type v}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.IsSeriesParallel ↔ G₂.IsSeriesParallel := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, t, hst⟩
    exact ⟨e s, e t, (e.isTwoTerminalSeriesParallel_iff rfl rfl).mp hst⟩
  · rintro ⟨s, t, hst⟩
    exact ⟨e.symm s, e.symm t,
      (e.isTwoTerminalSeriesParallel_iff (e.apply_symm_apply s) (e.apply_symm_apply t)).mpr hst⟩

end SeriesParallelClass

/-! ### 3. Canonical Families: $K_2$, Paths, and Cycles -/

section CanonicalFamilies

/-- `completeGraph (Fin 2)` is two-terminal series-parallel between any two distinct vertices. -/
theorem isTwoTerminalSeriesParallel_completeGraph_fin_two {s t : Fin 2} (hst : s ≠ t) :
    (completeGraph (Fin 2)).IsTwoTerminalSeriesParallel s t :=
  IsTwoTerminalSeriesParallel.edge hst (Iso.refl)

/-- Every path graph `pathGraph n` (`2 ≤ n`) is two-terminal series-parallel between its endpoint
`⟨0, _⟩` and `⟨n - 1, _⟩`. -/
theorem isTwoTerminalSeriesParallel_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).IsTwoTerminalSeriesParallel ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  induction m with
  | zero =>
      have htop : pathGraph 2 = completeGraph (Fin 2) := by
        ext u v
        fin_cases u <;> fin_cases v <;> simp [pathGraph_adj]
      rw [htop]
      exact isTwoTerminalSeriesParallel_completeGraph_fin_two (by simp)
  | succ m ih =>
      let G₁ := pathGraph (m + 2)
      let G₂ := completeGraph (Fin 2)
      have hser : (seriesCompose G₁ ⟨m + 1, by omega⟩ G₂ 0).IsTwoTerminalSeriesParallel
          (Sum.inl 0) (Sum.inr ⟨1, by decide⟩) :=
        IsTwoTerminalSeriesParallel.series (ih (by omega))
          (isTwoTerminalSeriesParallel_completeGraph_fin_two (by decide)) (by decide)
      let eFun : Fin (m + 2) ⊕ {y : Fin 2 // y ≠ 0} → Fin (m + 3) :=
        Sum.elim Fin.castSucc (fun _ ↦ Fin.last (m + 2))
      let eInv : Fin (m + 3) → Fin (m + 2) ⊕ {y : Fin 2 // y ≠ 0} := fun k ↦
        if hk : k.1 < m + 2 then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨1, by decide⟩
      let eqv : Fin (m + 2) ⊕ {y : Fin 2 // y ≠ 0} ≃ Fin (m + 3) :=
        { toFun := eFun
          invFun := eInv
          left_inv := fun a ↦ by
            rcases a with x | y
            · simp [eFun, eInv, x.isLt]
            · have hy1 : y.1 = 1 := by omega
              simp only [eFun, Sum.elim_inr, eInv, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
                Sum.inr.injEq]
              exact Subtype.ext (Fin.ext (by simp [hy1]))
          right_inv := fun k ↦ by
            by_cases hk : k.1 < m + 2
            · simp [eInv, eFun, hk]
            · have hkeq : k = Fin.last (m + 2) := Fin.ext (by rw [Fin.val_last]; omega)
              simp [eInv, eFun, hkeq] }
      let isoP : seriesCompose G₁ ⟨m + 1, by omega⟩ G₂ 0 ≃g pathGraph (m + 3) :=
        { toEquiv := eqv
          map_rel_iff' := by
            intro a b
            rcases a with x | y <;> rcases b with z | w <;>
              simp only [Equiv.coe_fn_mk, eqv, eFun, Sum.elim_inl, Sum.elim_inr,
                seriesCompose_adj_inl_inl, seriesCompose_adj_inr_inr,
                seriesCompose_adj_inl_inr, seriesCompose_adj_inr_inl, G₁, G₂]
            · simp [pathGraph_adj]
            · have hw1 : w.1 = 1 := by omega
              simp only [hw1, top_adj, ne_eq, zero_ne_one, not_false_eq_true, and_true,
                pathGraph_adj, Fin.val_castSucc, Fin.val_last]
              constructor
              · rintro (h | h) <;> exact Fin.ext (by dsimp; have := x.isLt; omega)
              · intro hx; left; rw [hx]
            · have hy1 : y.1 = 1 := by omega
              simp only [hy1, top_adj, ne_eq, zero_ne_one, not_false_eq_true, and_true,
                pathGraph_adj, Fin.val_castSucc, Fin.val_last]
              constructor
              · rintro (h | h) <;> exact Fin.ext (by dsimp; have := z.isLt; omega)
              · intro hz; right; rw [hz]
            · have hy1 : y.1 = 1 := by omega
              have hw1 : w.1 = 1 := by omega
              simp [hy1, hw1] }
      refine IsTwoTerminalSeriesParallel.iso isoP ?_ ?_ hser
      · simp [isoP, eqv, eFun]
      · simp [isoP, eqv, eFun, Fin.last]

/-- Every path graph `pathGraph n` (`2 ≤ n`) is series-parallel. -/
theorem isSeriesParallel_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).IsSeriesParallel :=
  (isTwoTerminalSeriesParallel_pathGraph hn).isSeriesParallel

/-- Every cycle graph `cycleGraph n` (`3 ≤ n`) is two-terminal series-parallel between `⟨0, _⟩`
and `⟨n - 1, _⟩`. -/
theorem isTwoTerminalSeriesParallel_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsTwoTerminalSeriesParallel ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let G₁ := pathGraph (m + 3)
  let G₂ := completeGraph (Fin 2)
  have hpar : (parallelCompose G₁ 0 ⟨m + 2, by omega⟩ G₂ 0 1).IsTwoTerminalSeriesParallel
      (Sum.inl 0) (Sum.inl ⟨m + 2, by omega⟩) :=
    IsTwoTerminalSeriesParallel.parallel
      (isTwoTerminalSeriesParallel_pathGraph (by omega))
      (isTwoTerminalSeriesParallel_completeGraph_fin_two (by decide))
  have hempty : IsEmpty {y : Fin 2 // y ≠ 0 ∧ y ≠ 1} := ⟨fun y ↦ by omega⟩
  let eqv : Fin (m + 3) ⊕ {y : Fin 2 // y ≠ 0 ∧ y ≠ 1} ≃ Fin (m + 3) :=
    Equiv.sumEmpty (Fin (m + 3)) {y : Fin 2 // y ≠ 0 ∧ y ≠ 1}
  let isoC : parallelCompose G₁ 0 ⟨m + 2, by omega⟩ G₂ 0 1 ≃g cycleGraph (m + 3) :=
    { toEquiv := eqv
      map_rel_iff' := by
        rintro (x | y) (z | w)
        · simp only [eqv, Equiv.sumEmpty_apply_inl,
            parallelCompose_adj_inl_inl, G₁, G₂, top_adj, ne_eq, zero_ne_one, not_false_eq_true,
            and_true, pathGraph_adj]
          constructor
          · intro hc
            rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hc with h | h
            · have hzval : z.1 = (x.1 + 1) % (m + 3) := by
                rw [h, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
              by_cases hwrap : x.1 + 1 < m + 3
              · left; left; rw [hzval, Nat.mod_eq_of_lt hwrap]
              · have hxlast : x = ⟨m + 2, by omega⟩ := Fin.ext (by
                  dsimp; have := x.isLt; omega)
                have hz0 : z = 0 := Fin.ext (by
                  have := x.isLt
                  rw [hzval, show x.1 + 1 = m + 3 by omega, Nat.mod_self]; rfl)
                right; refine ⟨?_, Or.inr ⟨hxlast, hz0⟩⟩
                rw [hxlast, hz0]; exact Fin.ne_of_val_ne (by simp)
            · have hxval : x.1 = (z.1 + 1) % (m + 3) := by
                rw [h, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
              by_cases hwrap : z.1 + 1 < m + 3
              · left; right; rw [hxval, Nat.mod_eq_of_lt hwrap]
              · have hzlast : z = ⟨m + 2, by omega⟩ := Fin.ext (by
                  dsimp; have := z.isLt; omega)
                have hx0 : x = 0 := Fin.ext (by
                  have := z.isLt
                  rw [hxval, show z.1 + 1 = m + 3 by omega, Nat.mod_self]; rfl)
                right; refine ⟨?_, Or.inl ⟨hx0, hzlast⟩⟩
                rw [hx0, hzlast]; exact Fin.ne_of_val_ne (by simp)
          · rintro ((h | h) | ⟨_, ⟨hx0, hzlast⟩ | ⟨hxlast, hz0⟩⟩)
            · have hzx : z = x + 1 := Fin.ext (by
                rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 3),
                  Nat.mod_eq_of_lt (by omega : x.1 + 1 < m + 3)]
                exact h.symm)
              rw [hzx]; exact TauCeti.cycleGraph_adj_add_one (by omega) x
            · have hxz : x = z + 1 := Fin.ext (by
                rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 3),
                  Nat.mod_eq_of_lt (by omega : z.1 + 1 < m + 3)]
                exact h.symm)
              rw [hxz]; exact (TauCeti.cycleGraph_adj_add_one (by omega) z).symm
            · have heq : (0 : Fin (m + 3)) = ⟨m + 2, by omega⟩ + 1 := Fin.ext (by
                rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
                simp [show m + 2 + 1 = m + 3 by omega])
              rw [hx0, hzlast, heq]
              exact (TauCeti.cycleGraph_adj_add_one (by omega) _).symm
            · have heq : (0 : Fin (m + 3)) = ⟨m + 2, by omega⟩ + 1 := Fin.ext (by
                rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
                simp [show m + 2 + 1 = m + 3 by omega])
              rw [hxlast, hz0, heq]
              exact TauCeti.cycleGraph_adj_add_one (by omega) _
        · exact isEmptyElim w
        · exact isEmptyElim y
        · exact isEmptyElim y }
  exact IsTwoTerminalSeriesParallel.iso isoC rfl rfl hpar

/-- Every cycle graph `cycleGraph n` (`3 ≤ n`) is series-parallel. -/
theorem isSeriesParallel_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsSeriesParallel :=
  (isTwoTerminalSeriesParallel_cycleGraph hn).isSeriesParallel

end CanonicalFamilies

/-! ### 4. Treewidth at Most 2 and $K_4$ Obstruction -/

section TreewidthTwo

private def glueTreeEdge {I₁ I₂ : Type*} (T₁ : SimpleGraph I₁) (r₁ : I₁)
    (T₂ : SimpleGraph I₂) (r₂ : I₂) : SimpleGraph (I₁ ⊕ I₂) where
  Adj a b :=
    match a, b with
    | Sum.inl x, Sum.inl y => T₁.Adj x y
    | Sum.inr x, Sum.inr y => T₂.Adj x y
    | Sum.inl x, Sum.inr y => x = r₁ ∧ y = r₂
    | Sum.inr y, Sum.inl x => x = r₁ ∧ y = r₂
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact T₁.loopless.irrefl x h
    · exact T₂.loopless.irrefl x h⟩

private lemma glueTreeEdge_adj_inl_inr {I₁ I₂ : Type*} (T₁ : SimpleGraph I₁) (r₁ : I₁)
    (T₂ : SimpleGraph I₂) (r₂ : I₂) :
    (glueTreeEdge T₁ r₁ T₂ r₂).Adj (Sum.inl r₁) (Sum.inr r₂) :=
  ⟨rfl, rfl⟩

private lemma walk_crossCount_parity {I₁ I₂ : Type*} [DecidableEq I₁] [DecidableEq I₂]
    (T₁ : SimpleGraph I₁) (r₁ : I₁) (T₂ : SimpleGraph I₂) (r₂ : I₂) {a b : I₁ ⊕ I₂}
    (w : (glueTreeEdge T₁ r₁ T₂ r₂).Walk a b) :
    w.edges.count s(Sum.inl r₁, Sum.inr r₂) % 2 =
      if (Sum.isLeft a) = (Sum.isLeft b) then 0 else 1 := by
  induction w with
  | nil => simp
  | @cons a b c hadj _ ih =>
      have hs : s(a, b) = s(Sum.inl r₁, Sum.inr r₂) ↔ Sum.isLeft a ≠ Sum.isLeft b := by
        rcases a with x | x <;> rcases b with y | y
        · simp
        · obtain ⟨rfl, rfl⟩ := hadj; simp
        · obtain ⟨rfl, rfl⟩ := hadj; simp [Sym2.eq_swap]
        · simp
      rw [Walk.edges_cons, List.count_cons]
      by_cases heq : s(a, b) = s(Sum.inl r₁, Sum.inr r₂)
      · have hdiff : Sum.isLeft a ≠ Sum.isLeft b := hs.mp heq
        simp only [beq_iff_eq, heq, ↓reduceIte]
        rw [Nat.add_mod, ih]
        cases ha : Sum.isLeft a <;> cases hb : Sum.isLeft b <;>
          cases hc : Sum.isLeft c <;> simp_all
      · have hsame : Sum.isLeft a = Sum.isLeft b := by
          by_contra hne
          exact heq (hs.mpr hne)
        simp only [beq_iff_eq, heq, ↓reduceIte, Nat.add_zero, ih, hsame]

private lemma isTree_glueTreeEdge {I₁ I₂ : Type*} {T₁ : SimpleGraph I₁} {r₁ : I₁}
    {T₂ : SimpleGraph I₂} {r₂ : I₂} (h₁ : T₁.IsTree) (h₂ : T₂.IsTree) :
    (glueTreeEdge T₁ r₁ T₂ r₂).IsTree := by
  classical
  let G := glueTreeEdge T₁ r₁ T₂ r₂
  have hconn : G.Connected := by
    refine Connected.mk (fun a b ↦ ?_) (nonempty := ⟨Sum.inl r₁⟩)
    have hreach (z : I₁ ⊕ I₂) : G.Reachable (Sum.inl r₁) z := by
      rcases z with x | y
      · let φ₁ : T₁ →g G := { toFun := Sum.inl, map_rel' := id }
        exact (h₁.connected.preconnected r₁ x).map φ₁
      · let φ₂ : T₂ →g G := { toFun := Sum.inr, map_rel' := id }
        exact (glueTreeEdge_adj_inl_inr T₁ r₁ T₂ r₂).reachable.trans
          ((h₂.connected.preconnected r₂ y).map φ₂)
    exact (hreach a).symm.trans (hreach b)
  refine ⟨hconn, fun v c hc ↦ ?_⟩
  have hcount_le : c.edges.count s(Sum.inl r₁, Sum.inr r₂) ≤ 1 :=
    List.nodup_iff_count_le_one.mp hc.edges_nodup _
  have hpar := walk_crossCount_parity T₁ r₁ T₂ r₂ c
  simp only [↓reduceIte] at hpar
  have hzero : c.edges.count s(Sum.inl r₁, Sum.inr r₂) = 0 := by omega
  have hnot_mem : s(Sum.inl r₁, Sum.inr r₂) ∉ c.edges := List.count_eq_zero.mp hzero
  have hsame : ∀ {u w : I₁ ⊕ I₂} (q : G.Walk u w),
      s(Sum.inl r₁, Sum.inr r₂) ∉ q.edges → ∀ x ∈ q.support, Sum.isLeft x = Sum.isLeft u := by
    intro u w q hq
    induction q with
    | nil => intro x hx; rw [Walk.support_nil, List.mem_singleton] at hx; rw [hx]
    | @cons a b d hadj q' ih =>
        rw [Walk.edges_cons, List.mem_cons, not_or] at hq
        have hba : Sum.isLeft b = Sum.isLeft a := by
          rcases a with x | x <;> rcases b with y | y
          · rfl
          · obtain ⟨rfl, rfl⟩ := hadj; exact (hq.1 rfl).elim
          · obtain ⟨rfl, rfl⟩ := hadj; exact (hq.1 Sym2.eq_swap).elim
          · rfl
        intro x hx
        rw [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · rfl
        · exact (ih hq.2 x hx').trans hba
  rcases v with v₁ | v₂
  · let S : Set (I₁ ⊕ I₂) := {x | x.isLeft = true}
    have hsub : ∀ x ∈ c.support, x ∈ S := fun x hx ↦ hsame c hnot_mem x hx
    let cS := c.induce S hsub
    have hcS : cS.IsCycle := Walk.IsCycle.of_map ((Walk.map_induce c hsub).symm ▸ hc)
    let f₁ : G.induce S →g T₁ :=
      { toFun := fun x ↦ match h : x.1 with
          | Sum.inl a => a
          | Sum.inr _ => False.elim (by have := x.2; simp [S, h] at this)
        map_rel' := by
          rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ hab
          · exact hab
          · simp [S] at hb
          · simp [S] at ha
          · simp [S] at ha }
    have hf₁_inj : Function.Injective f₁ := by
      rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ h
      · exact Subtype.ext (congrArg Sum.inl h)
      · simp [S] at hb
      · simp [S] at ha
      · simp [S] at ha
    exact h₁.isAcyclic (cS.map f₁) (hcS.map hf₁_inj)
  · let S : Set (I₁ ⊕ I₂) := {x | x.isLeft = false}
    have hsub : ∀ x ∈ c.support, x ∈ S := fun x hx ↦ hsame c hnot_mem x hx
    let cS := c.induce S hsub
    have hcS : cS.IsCycle := Walk.IsCycle.of_map ((Walk.map_induce c hsub).symm ▸ hc)
    let f₂ : G.induce S →g T₂ :=
      { toFun := fun x ↦ match h : x.1 with
          | Sum.inl _ => False.elim (by have := x.2; simp [S, h] at this)
          | Sum.inr b => b
        map_rel' := by
          rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ hab
          · simp [S] at ha
          · simp [S] at ha
          · simp [S] at hb
          · exact hab }
    have hf₂_inj : Function.Injective f₂ := by
      rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ h
      · simp [S] at ha
      · simp [S] at ha
      · simp [S] at hb
      · exact Subtype.ext (congrArg Sum.inr h)
    exact h₂.isAcyclic (cS.map f₂) (hcS.map hf₂_inj)

private lemma preconnected_glueTreeEdge_of_left {I₁ I₂ : Type*} {T₁ : SimpleGraph I₁} {r₁ : I₁}
    {T₂ : SimpleGraph I₂} {r₂ : I₂} {P : I₁ ⊕ I₂ → Prop}
    (hnone : ∀ i₂ : I₂, ¬ P (Sum.inr i₂))
    (h₁ : (T₁.induce {i₁ : I₁ | P (Sum.inl i₁)}).Preconnected) :
    ((glueTreeEdge T₁ r₁ T₂ r₂).induce {z | P z}).Preconnected := by
  let φ : T₁.induce {i₁ : I₁ | P (Sum.inl i₁)} →g
      (glueTreeEdge T₁ r₁ T₂ r₂).induce {z | P z} :=
    { toFun := fun x ↦ ⟨Sum.inl x.1, x.2⟩
      map_rel' := id }
  rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
  · exact (h₁ ⟨a, ha⟩ ⟨b, hb⟩).map φ
  · exact (hnone b hb).elim
  · exact (hnone a ha).elim
  · exact (hnone a ha).elim

private lemma preconnected_glueTreeEdge_of_right {I₁ I₂ : Type*} {T₁ : SimpleGraph I₁} {r₁ : I₁}
    {T₂ : SimpleGraph I₂} {r₂ : I₂} {P : I₁ ⊕ I₂ → Prop}
    (hnone : ∀ i₁ : I₁, ¬ P (Sum.inl i₁))
    (h₂ : (T₂.induce {i₂ : I₂ | P (Sum.inr i₂)}).Preconnected) :
    ((glueTreeEdge T₁ r₁ T₂ r₂).induce {z | P z}).Preconnected := by
  let φ : T₂.induce {i₂ : I₂ | P (Sum.inr i₂)} →g
      (glueTreeEdge T₁ r₁ T₂ r₂).induce {z | P z} :=
    { toFun := fun x ↦ ⟨Sum.inr x.1, x.2⟩
      map_rel' := id }
  rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
  · exact (hnone a ha).elim
  · exact (hnone a ha).elim
  · exact (hnone b hb).elim
  · exact (h₂ ⟨a, ha⟩ ⟨b, hb⟩).map φ

private lemma preconnected_glueTreeEdge_of_both {I₁ I₂ : Type*} {T₁ : SimpleGraph I₁} {r₁ : I₁}
    {T₂ : SimpleGraph I₂} {r₂ : I₂} {P : I₁ ⊕ I₂ → Prop}
    (hr₁ : P (Sum.inl r₁)) (hr₂ : P (Sum.inr r₂))
    (h₁ : (T₁.induce {i₁ : I₁ | P (Sum.inl i₁)}).Preconnected)
    (h₂ : (T₂.induce {i₂ : I₂ | P (Sum.inr i₂)}).Preconnected) :
    ((glueTreeEdge T₁ r₁ T₂ r₂).induce {z | P z}).Preconnected := by
  let G := (glueTreeEdge T₁ r₁ T₂ r₂).induce {z | P z}
  let φ₁ : T₁.induce {i₁ : I₁ | P (Sum.inl i₁)} →g G :=
    { toFun := fun x ↦ ⟨Sum.inl x.1, x.2⟩, map_rel' := id }
  let φ₂ : T₂.induce {i₂ : I₂ | P (Sum.inr i₂)} →g G :=
    { toFun := fun x ↦ ⟨Sum.inr x.1, x.2⟩, map_rel' := id }
  have hadj : G.Adj ⟨Sum.inl r₁, hr₁⟩ ⟨Sum.inr r₂, hr₂⟩ := ⟨rfl, rfl⟩
  have hreach (z : {z // P z}) : G.Reachable ⟨Sum.inl r₁, hr₁⟩ z := by
    rcases z with ⟨a | b, hab⟩
    · exact (h₁ ⟨r₁, hr₁⟩ ⟨a, hab⟩).map φ₁
    · exact hadj.reachable.trans ((h₂ ⟨r₂, hr₂⟩ ⟨b, hab⟩).map φ₂)
  intro a b
  exact (hreach a).symm.trans (hreach b)

private lemma exists_treeDecomp_terminals {V : Type u} {G : SimpleGraph V} {s t : V}
    (h : G.IsTwoTerminalSeriesParallel s t) :
    ∃ (I : Type) (_ : Finite I) (T : SimpleGraph I) (X : I → Set V) (r : I),
      G.IsTreeDecompositionOfWidthLe T X 2 ∧ s ∈ X r ∧ t ∈ X r := by
  induction h with
  | @edge V G s t _ e =>
      have hfinV : Finite V := Finite.of_equiv (Fin 2) e.toEquiv.symm
      refine ⟨Unit, inferInstance, ⊥, fun _ ↦ Set.univ, (), ⟨⟨IsTree.of_subsingleton,
        Set.iUnion_const _, fun _ _ _ ↦ ⟨(), trivial, trivial⟩,
        fun _ ↦ Preconnected.of_subsingleton⟩, fun _ ↦ ⟨Set.finite_univ, ?_⟩⟩,
        trivial, trivial⟩
      rw [Set.ncard_univ, Nat.card_congr e.toEquiv, Nat.card_fin]
      decide
  | @iso V₁ V₂ G₁ G₂ s₁ t₁ s₂ t₂ e hs ht _ ih =>
      obtain ⟨I, hfinI, T, X, r, ⟨hTD, hbags⟩, hsr, htr⟩ := ih
      refine ⟨I, hfinI, T, fun i ↦ e '' X i, r, ⟨⟨hTD.isTree, ?_, ?_, ?_⟩, fun i ↦ ?_⟩,
        ⟨s₁, hsr, hs⟩, ⟨t₁, htr, ht⟩⟩
      · ext w
        simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
        obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex (e.symm w)
        exact ⟨i, e.symm w, hi, e.apply_symm_apply w⟩
      · intro u v hadj
        obtain ⟨i, hu, hv⟩ := hTD.exists_bag_of_adj (e.symm.map_adj_iff.mpr hadj)
        exact ⟨i, ⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
      · intro w
        have hset : {i : I | w ∈ e '' X i} = {i : I | e.symm w ∈ X i} := by
          ext i
          simp only [Set.mem_ofPred_eq, Set.mem_image]
          exact ⟨fun ⟨x, hx, hfx⟩ ↦ by rw [← hfx]; simpa using hx,
            fun h ↦ ⟨e.symm w, h, e.apply_symm_apply w⟩⟩
        change (T.induce {i : I | w ∈ e '' X i}).Preconnected
        rw [hset]
        exact hTD.preconnected_fiber (e.symm w)
      · exact ⟨(hbags i).1.image e,
          (Set.ncard_image_of_injective _ e.injective).symm ▸ (hbags i).2⟩
  | @series V₁ V₂ G₁ G₂ s₁ t₁ s₂ t₂ _ _ hne₂ ih₁ ih₂ =>
      classical
      obtain ⟨I₁, hfin₁, T₁, X₁, r₁, ⟨hTD₁, hbags₁⟩, hs₁, ht₁⟩ := ih₁
      obtain ⟨I₂, hfin₂, T₂, X₂, r₂, ⟨hTD₂, hbags₂⟩, hs₂, ht₂⟩ := ih₂
      let _ : Finite I₁ := hfin₁
      let _ : Finite I₂ := hfin₂
      let T₀ : SimpleGraph (I₁ ⊕ Unit) := glueTreeEdge T₁ r₁ (⊥ : SimpleGraph Unit) ()
      let T : SimpleGraph ((I₁ ⊕ Unit) ⊕ I₂) := glueTreeEdge T₀ (Sum.inr ()) T₂ r₂
      have hT₀ : T₀.IsTree := isTree_glueTreeEdge hTD₁.isTree IsTree.of_subsingleton
      have hT : T.IsTree := isTree_glueTreeEdge hT₀ hTD₂.isTree
      let ι₂ : V₂ → V₁ ⊕ {y : V₂ // y ≠ s₂} := fun y ↦
        if hy : y = s₂ then Sum.inl t₁ else Sum.inr ⟨y, hy⟩
      have hι₂_inj : Function.Injective ι₂ := by
        intro a b hab
        dsimp only [ι₂] at hab
        split at hab <;> split at hab
        · next ha hb => exact ha.trans hb.symm
        · cases hab
        · cases hab
        · exact congrArg Subtype.val (Sum.inr.inj hab)
      have hι₂_s₂ : ι₂ s₂ = Sum.inl t₁ := by simp [ι₂]
      have hι₂_ne (y : {y : V₂ // y ≠ s₂}) : ι₂ y.1 = Sum.inr y := by simp [ι₂, y.2]
      let X : (I₁ ⊕ Unit) ⊕ I₂ → Set (V₁ ⊕ {y : V₂ // y ≠ s₂}) :=
        Sum.elim
          (Sum.elim (fun i₁ ↦ Sum.inl '' X₁ i₁)
            (fun _ ↦ {Sum.inl s₁, Sum.inl t₁, Sum.inr ⟨t₂, hne₂.symm⟩}))
          (fun i₂ ↦ ι₂ '' X₂ i₂)
      refine ⟨(I₁ ⊕ Unit) ⊕ I₂, inferInstance, T, X, Sum.inl (Sum.inr ()), ⟨⟨hT, ?_, ?_, ?_⟩, ?_⟩,
        by simp [X], by simp [X]⟩
      · ext z
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        rcases z with x | y
        · obtain ⟨i₁, hi₁⟩ := hTD₁.exists_mem_of_vertex x
          exact ⟨Sum.inl (Sum.inl i₁), x, hi₁, rfl⟩
        · obtain ⟨i₂, hi₂⟩ := hTD₂.exists_mem_of_vertex y.1
          exact ⟨Sum.inr i₂, y.1, hi₂, hι₂_ne y⟩
      · rintro (x | y) (z | w) hadj
        · rw [seriesCompose_adj_inl_inl] at hadj
          obtain ⟨i₁, hxi, hzi⟩ := hTD₁.exists_bag_of_adj hadj
          exact ⟨Sum.inl (Sum.inl i₁), ⟨x, hxi, rfl⟩, ⟨z, hzi, rfl⟩⟩
        · rw [seriesCompose_adj_inl_inr] at hadj
          obtain ⟨rfl, hadj₂⟩ := hadj
          obtain ⟨i₂, hsi, hwi⟩ := hTD₂.exists_bag_of_adj hadj₂
          exact ⟨Sum.inr i₂, ⟨s₂, hsi, hι₂_s₂⟩, ⟨w.1, hwi, hι₂_ne w⟩⟩
        · rw [seriesCompose_adj_inr_inl] at hadj
          obtain ⟨rfl, hadj₂⟩ := hadj
          obtain ⟨i₂, hsi, hyi⟩ := hTD₂.exists_bag_of_adj hadj₂
          exact ⟨Sum.inr i₂, ⟨y.1, hyi, hι₂_ne y⟩, ⟨s₂, hsi, hι₂_s₂⟩⟩
        · rw [seriesCompose_adj_inr_inr] at hadj
          obtain ⟨i₂, hyi, hwi⟩ := hTD₂.exists_bag_of_adj hadj
          exact ⟨Sum.inr i₂, ⟨y.1, hyi, hι₂_ne y⟩, ⟨w.1, hwi, hι₂_ne w⟩⟩
      · rintro (x | y)
        · by_cases hxt₁ : x = t₁
          · subst x
            have hT₀_pre :
                (T₀.induce {j : I₁ ⊕ Unit | Sum.inl t₁ ∈ X (Sum.inl j)}).Preconnected :=
              preconnected_glueTreeEdge_of_both (P := fun j ↦ Sum.inl t₁ ∈ X (Sum.inl j))
                ⟨t₁, ht₁, rfl⟩ (by simp [X]) (by
                  have hset : {i₁ : I₁ | Sum.inl t₁ ∈ X (Sum.inl (Sum.inl i₁))} =
                      {i₁ : I₁ | t₁ ∈ X₁ i₁} := by ext i₁; simp [X]
                  change (T₁.induce {i₁ | Sum.inl t₁ ∈ X (Sum.inl (Sum.inl i₁))}).Preconnected
                  rw [hset]; exact hTD₁.preconnected_fiber t₁)
                (fun _ _ ↦ Preconnected.of_subsingleton _ _)
            refine preconnected_glueTreeEdge_of_both (by simp [X])
              ⟨s₂, hs₂, hι₂_s₂⟩ hT₀_pre ?_
            have hset : {i₂ : I₂ | Sum.inl t₁ ∈ X (Sum.inr i₂)} = {i₂ : I₂ | s₂ ∈ X₂ i₂} := by
              ext i₂
              simp only [X, Sum.elim_inr, Set.mem_ofPred_eq, Set.mem_image]
              refine ⟨?_, fun h ↦ ⟨s₂, h, hι₂_s₂⟩⟩
              rintro ⟨v, hv, heq⟩
              exact hι₂_inj (heq.trans hι₂_s₂.symm) ▸ hv
            change (T₂.induce {i₂ | Sum.inl t₁ ∈ X (Sum.inr i₂)}).Preconnected
            rw [hset]
            exact hTD₂.preconnected_fiber s₂
          · refine preconnected_glueTreeEdge_of_left (fun i₂ hmem ↦ ?_) ?_
            · obtain ⟨v, _, heq⟩ := hmem
              by_cases hv : v = s₂
              · simp [ι₂, hv] at heq; exact hxt₁ heq.symm
              · simp [ι₂, hv] at heq
            · have hleft_fib :
                  (T₁.induce {i₁ : I₁ | Sum.inl x ∈ X (Sum.inl (Sum.inl i₁))}).Preconnected := by
                have hset : {i₁ : I₁ | Sum.inl x ∈ X (Sum.inl (Sum.inl i₁))} =
                    {i₁ : I₁ | x ∈ X₁ i₁} := by ext i₁; simp [X]
                change (T₁.induce _).Preconnected
                rw [hset]; exact hTD₁.preconnected_fiber x
              by_cases hxs₁ : x = s₁
              · subst x
                exact preconnected_glueTreeEdge_of_both ⟨s₁, hs₁, rfl⟩ (by simp [X])
                  hleft_fib (fun _ _ ↦ Preconnected.of_subsingleton _ _)
              · refine preconnected_glueTreeEdge_of_left (fun _ hmem ↦ ?_) hleft_fib
                simp [X, hxs₁, hxt₁] at hmem
        · by_cases hyt₂ : y.1 = t₂
          · have hy_eq : y = ⟨t₂, hne₂.symm⟩ := Subtype.ext hyt₂
            have hT₀_pre :
                (T₀.induce {j : I₁ ⊕ Unit | Sum.inr y ∈ X (Sum.inl j)}).Preconnected := by
              refine preconnected_glueTreeEdge_of_right (fun i₁ hmem ↦ ?_)
                (fun _ _ ↦ Preconnected.of_subsingleton _ _)
              obtain ⟨_, _, heq⟩ := hmem
              cases heq
            refine preconnected_glueTreeEdge_of_both (by simp [X, hy_eq])
              ⟨y.1, hy_eq ▸ ht₂, hι₂_ne y⟩ hT₀_pre ?_
            have hset : {i₂ : I₂ | Sum.inr y ∈ X (Sum.inr i₂)} = {i₂ : I₂ | y.1 ∈ X₂ i₂} := by
              ext i₂
              simp only [X, Sum.elim_inr, Set.mem_ofPred_eq, Set.mem_image]
              refine ⟨?_, fun h ↦ ⟨y.1, h, hι₂_ne y⟩⟩
              rintro ⟨v, hv, heq⟩
              exact hι₂_inj (heq.trans (hι₂_ne y).symm) ▸ hv
            change (T₂.induce _).Preconnected
            rw [hset]; exact hTD₂.preconnected_fiber y.1
          · refine preconnected_glueTreeEdge_of_right ?_ ?_
            · rintro (i₁ | ⟨⟩) hmem
              · obtain ⟨_, _, heq⟩ := hmem; cases heq
              · change Sum.inr y ∈ ({Sum.inl s₁, Sum.inl t₁, Sum.inr ⟨t₂, hne₂.symm⟩} :
                    Set (V₁ ⊕ {y : V₂ // y ≠ s₂})) at hmem
                rcases hmem with h | h | h
                · cases h
                · cases h
                · exact hyt₂ (congrArg Subtype.val (Sum.inr.inj h))
            · have hset : {i₂ : I₂ | Sum.inr y ∈ X (Sum.inr i₂)} = {i₂ : I₂ | y.1 ∈ X₂ i₂} := by
                ext i₂
                simp only [X, Sum.elim_inr, Set.mem_ofPred_eq, Set.mem_image]
                refine ⟨?_, fun h ↦ ⟨y.1, h, hι₂_ne y⟩⟩
                rintro ⟨v, hv, heq⟩
                exact hι₂_inj (heq.trans (hι₂_ne y).symm) ▸ hv
              change (T₂.induce _).Preconnected
              rw [hset]; exact hTD₂.preconnected_fiber y.1
      · rintro ((i₁ | ⟨⟩) | i₂)
        · exact ⟨(hbags₁ i₁).1.image Sum.inl,
            (Set.ncard_image_of_injective _ Sum.inl_injective).symm ▸ (hbags₁ i₁).2⟩
        · refine ⟨(Set.finite_singleton _).insert _ |>.insert _, ?_⟩
          change ({Sum.inl s₁, Sum.inl t₁, Sum.inr ⟨t₂, hne₂.symm⟩} :
            Set (V₁ ⊕ {y : V₂ // y ≠ s₂})).ncard ≤ 2 + 1
          exact (Set.ncard_insert_le _ _).trans
            (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
              (by rw [Set.ncard_singleton])))
        · exact ⟨(hbags₂ i₂).1.image ι₂,
            (Set.ncard_image_of_injective _ hι₂_inj).symm ▸ (hbags₂ i₂).2⟩
  | @parallel V₁ V₂ G₁ G₂ s₁ t₁ s₂ t₂ h₁ h₂ ih₁ ih₂ =>
      classical
      obtain ⟨I₁, hfin₁, T₁, X₁, r₁, ⟨hTD₁, hbags₁⟩, hs₁, ht₁⟩ := ih₁
      obtain ⟨I₂, hfin₂, T₂, X₂, r₂, ⟨hTD₂, hbags₂⟩, hs₂, ht₂⟩ := ih₂
      let _ : Finite I₁ := hfin₁
      let _ : Finite I₂ := hfin₂
      have hst₁ : s₁ ≠ t₁ := h₁.ne
      have hst₂ : s₂ ≠ t₂ := h₂.ne
      let T : SimpleGraph (I₁ ⊕ I₂) := glueTreeEdge T₁ r₁ T₂ r₂
      have hT : T.IsTree := isTree_glueTreeEdge hTD₁.isTree hTD₂.isTree
      let κ₂ : V₂ → V₁ ⊕ {y : V₂ // y ≠ s₂ ∧ y ≠ t₂} := fun y ↦
        if hys : y = s₂ then Sum.inl s₁
        else if hyt : y = t₂ then Sum.inl t₁ else Sum.inr ⟨y, hys, hyt⟩
      have hκ₂_inj : Function.Injective κ₂ := by
        intro a b hab
        by_cases has : a = s₂ <;> by_cases hbs : b = s₂
        · exact has.trans hbs.symm
        · by_cases hbt : b = t₂
          · exfalso
            have h1 : κ₂ a = Sum.inl s₁ := by simp [κ₂, has]
            have h2 : κ₂ b = Sum.inl t₁ := by simp [κ₂, hbt, hst₂.symm]
            exact hst₁ (Sum.inl.inj (h1.symm.trans (hab.trans h2)))
          · exfalso
            have h1 : κ₂ a = Sum.inl s₁ := by simp [κ₂, has]
            have h2 : κ₂ b = Sum.inr ⟨b, hbs, hbt⟩ := by simp [κ₂, hbs, hbt]
            cases h1.symm.trans (hab.trans h2)
        · by_cases hat : a = t₂
          · exfalso
            have h1 : κ₂ a = Sum.inl t₁ := by simp [κ₂, hat, hst₂.symm]
            have h2 : κ₂ b = Sum.inl s₁ := by simp [κ₂, hbs]
            exact hst₁ (Sum.inl.inj (h2.symm.trans (hab.symm.trans h1)))
          · exfalso
            have h1 : κ₂ a = Sum.inr ⟨a, has, hat⟩ := by simp [κ₂, has, hat]
            have h2 : κ₂ b = Sum.inl s₁ := by simp [κ₂, hbs]
            cases h1.symm.trans (hab.trans h2)
        · by_cases hat : a = t₂ <;> by_cases hbt : b = t₂
          · exact hat.trans hbt.symm
          · exfalso
            have h1 : κ₂ a = Sum.inl t₁ := by simp [κ₂, hat, hst₂.symm]
            have h2 : κ₂ b = Sum.inr ⟨b, hbs, hbt⟩ := by simp [κ₂, hbs, hbt]
            cases h1.symm.trans (hab.trans h2)
          · exfalso
            have h1 : κ₂ a = Sum.inr ⟨a, has, hat⟩ := by simp [κ₂, has, hat]
            have h2 : κ₂ b = Sum.inl t₁ := by simp [κ₂, hbt, hst₂.symm]
            cases h1.symm.trans (hab.trans h2)
          · have h1 : κ₂ a = Sum.inr ⟨a, has, hat⟩ := by simp [κ₂, has, hat]
            have h2 : κ₂ b = Sum.inr ⟨b, hbs, hbt⟩ := by simp [κ₂, hbs, hbt]
            exact congrArg Subtype.val (Sum.inr.inj (h1.symm.trans (hab.trans h2)))
      have hκ₂_s₂ : κ₂ s₂ = Sum.inl s₁ := by simp [κ₂]
      have hκ₂_t₂ : κ₂ t₂ = Sum.inl t₁ := by simp [κ₂, hst₂.symm]
      have hκ₂_val (y : {y : V₂ // y ≠ s₂ ∧ y ≠ t₂}) : κ₂ y.1 = Sum.inr y := by
        simp [κ₂, y.2.1, y.2.2]
      let X : I₁ ⊕ I₂ → Set (V₁ ⊕ {y : V₂ // y ≠ s₂ ∧ y ≠ t₂}) :=
        Sum.elim (fun i₁ ↦ Sum.inl '' X₁ i₁) (fun i₂ ↦ κ₂ '' X₂ i₂)
      refine ⟨I₁ ⊕ I₂, inferInstance, T, X, Sum.inl r₁, ⟨⟨hT, ?_, ?_, ?_⟩, ?_⟩,
        ⟨s₁, hs₁, rfl⟩, ⟨t₁, ht₁, rfl⟩⟩
      · ext z
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        rcases z with x | y
        · obtain ⟨i₁, hi₁⟩ := hTD₁.exists_mem_of_vertex x
          exact ⟨Sum.inl i₁, x, hi₁, rfl⟩
        · obtain ⟨i₂, hi₂⟩ := hTD₂.exists_mem_of_vertex y.1
          exact ⟨Sum.inr i₂, y.1, hi₂, hκ₂_val y⟩
      · rintro (x | y) (z | w) hadj
        · rw [parallelCompose_adj_inl_inl] at hadj
          rcases hadj with hG₁ | ⟨_, hpair, _⟩
          · obtain ⟨i₁, hxi, hzi⟩ := hTD₁.exists_bag_of_adj hG₁
            exact ⟨Sum.inl i₁, ⟨x, hxi, rfl⟩, ⟨z, hzi, rfl⟩⟩
          · rcases hpair with ⟨hxs₁, hzt₁⟩ | ⟨hxt₁, hzs₁⟩
            · rw [hxs₁, hzt₁]
              exact ⟨Sum.inl r₁, ⟨s₁, hs₁, rfl⟩, ⟨t₁, ht₁, rfl⟩⟩
            · rw [hxt₁, hzs₁]
              exact ⟨Sum.inl r₁, ⟨t₁, ht₁, rfl⟩, ⟨s₁, hs₁, rfl⟩⟩
        · rw [parallelCompose_adj_inl_inr] at hadj
          rcases hadj with ⟨rfl, hadj₂⟩ | ⟨rfl, hadj₂⟩
          · obtain ⟨i₂, hsi, hwi⟩ := hTD₂.exists_bag_of_adj hadj₂
            exact ⟨Sum.inr i₂, ⟨s₂, hsi, hκ₂_s₂⟩, ⟨w.1, hwi, hκ₂_val w⟩⟩
          · obtain ⟨i₂, hti, hwi⟩ := hTD₂.exists_bag_of_adj hadj₂
            exact ⟨Sum.inr i₂, ⟨t₂, hti, hκ₂_t₂⟩, ⟨w.1, hwi, hκ₂_val w⟩⟩
        · rw [parallelCompose_adj_inr_inl] at hadj
          rcases hadj with ⟨rfl, hadj₂⟩ | ⟨rfl, hadj₂⟩
          · obtain ⟨i₂, hyi, hsi⟩ := hTD₂.exists_bag_of_adj hadj₂
            exact ⟨Sum.inr i₂, ⟨y.1, hyi, hκ₂_val y⟩, ⟨s₂, hsi, hκ₂_s₂⟩⟩
          · obtain ⟨i₂, hyi, hti⟩ := hTD₂.exists_bag_of_adj hadj₂
            exact ⟨Sum.inr i₂, ⟨y.1, hyi, hκ₂_val y⟩, ⟨t₂, hti, hκ₂_t₂⟩⟩
        · rw [parallelCompose_adj_inr_inr] at hadj
          obtain ⟨i₂, hyi, hwi⟩ := hTD₂.exists_bag_of_adj hadj
          exact ⟨Sum.inr i₂, ⟨y.1, hyi, hκ₂_val y⟩, ⟨w.1, hwi, hκ₂_val w⟩⟩
      · rintro (x | y)
        · have hleft_fib : (T₁.induce {i₁ : I₁ | Sum.inl x ∈ X (Sum.inl i₁)}).Preconnected := by
            have hset : {i₁ : I₁ | Sum.inl x ∈ X (Sum.inl i₁)} = {i₁ : I₁ | x ∈ X₁ i₁} := by
              ext i₁; simp [X]
            change (T₁.induce _).Preconnected
            rw [hset]; exact hTD₁.preconnected_fiber x
          by_cases hxs₁ : x = s₁
          · subst x
            refine preconnected_glueTreeEdge_of_both ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hκ₂_s₂⟩
              hleft_fib ?_
            have hset : {i₂ : I₂ | Sum.inl s₁ ∈ X (Sum.inr i₂)} = {i₂ : I₂ | s₂ ∈ X₂ i₂} := by
              ext i₂
              simp only [X, Sum.elim_inr, Set.mem_ofPred_eq, Set.mem_image]
              exact ⟨fun ⟨v, hv, heq⟩ ↦ hκ₂_inj (heq.trans hκ₂_s₂.symm) ▸ hv,
                fun h ↦ ⟨s₂, h, hκ₂_s₂⟩⟩
            change (T₂.induce _).Preconnected
            rw [hset]; exact hTD₂.preconnected_fiber s₂
          · by_cases hxt₁ : x = t₁
            · subst x
              refine preconnected_glueTreeEdge_of_both ⟨t₁, ht₁, rfl⟩
                ⟨t₂, ht₂, hκ₂_t₂⟩ hleft_fib ?_
              have hset : {i₂ : I₂ | Sum.inl t₁ ∈ X (Sum.inr i₂)} =
                  {i₂ : I₂ | t₂ ∈ X₂ i₂} := by
                ext i₂
                simp only [X, Sum.elim_inr, Set.mem_ofPred_eq, Set.mem_image]
                exact ⟨fun ⟨v, hv, heq⟩ ↦ hκ₂_inj (heq.trans hκ₂_t₂.symm) ▸ hv,
                  fun h ↦ ⟨t₂, h, hκ₂_t₂⟩⟩
              change (T₂.induce _).Preconnected
              rw [hset]; exact hTD₂.preconnected_fiber t₂
            · refine preconnected_glueTreeEdge_of_left (fun i₂ hmem ↦ ?_) hleft_fib
              obtain ⟨v, _, heq⟩ := hmem
              by_cases hvs : v = s₂
              · simp [κ₂, hvs] at heq; exact hxs₁ heq.symm
              · by_cases hvt : v = t₂
                · simp [κ₂, hvt, hst₂.symm] at heq; exact hxt₁ heq.symm
                · simp [κ₂, hvs, hvt] at heq
        · refine preconnected_glueTreeEdge_of_right ?_ ?_
          · intro i₁ hmem
            obtain ⟨_, _, heq⟩ := hmem
            cases heq
          · have hset : {i₂ : I₂ | Sum.inr y ∈ X (Sum.inr i₂)} = {i₂ : I₂ | y.1 ∈ X₂ i₂} := by
              ext i₂
              simp only [X, Sum.elim_inr, Set.mem_ofPred_eq, Set.mem_image]
              exact ⟨fun ⟨v, hv, heq⟩ ↦ hκ₂_inj (heq.trans (hκ₂_val y).symm) ▸ hv,
                fun h ↦ ⟨y.1, h, hκ₂_val y⟩⟩
            change (T₂.induce _).Preconnected
            rw [hset]; exact hTD₂.preconnected_fiber y.1
      · rintro (i₁ | i₂)
        · exact ⟨(hbags₁ i₁).1.image Sum.inl,
            (Set.ncard_image_of_injective _ Sum.inl_injective).symm ▸ (hbags₁ i₁).2⟩
        · exact ⟨(hbags₂ i₂).1.image κ₂,
            (Set.ncard_image_of_injective _ hκ₂_inj).symm ▸ (hbags₂ i₂).2⟩

/-- Every two-terminal series-parallel graph has treewidth at most `2`. -/
theorem IsTwoTerminalSeriesParallel.hasTreewidthLe_two {V : Type u} {G : SimpleGraph V}
    {s t : V} (h : G.IsTwoTerminalSeriesParallel s t) : G.HasTreewidthLe 2 :=
  let ⟨_, hfin, _, _, _, hTDW, _⟩ := exists_treeDecomp_terminals h
  let _ := hfin
  HasTreewidthLe.of_finite hTDW

/-- Every series-parallel graph has treewidth at most `2`. -/
theorem IsSeriesParallel.hasTreewidthLe_two {V : Type u} {G : SimpleGraph V}
    (h : G.IsSeriesParallel) : G.HasTreewidthLe 2 :=
  let ⟨_, _, hst⟩ := h
  hst.hasTreewidthLe_two

/-- Every series-parallel graph satisfies `G.treewidth ≤ 2`. -/
theorem IsSeriesParallel.treewidth_le_two {V : Type u} [Finite V] {G : SimpleGraph V}
    (h : G.IsSeriesParallel) : G.treewidth ≤ 2 :=
  treewidth_le_iff.mpr h.hasTreewidthLe_two

/-- The `4`-cycle `cycleGraph 4` is series-parallel. -/
theorem isSeriesParallel_cycleGraph_four : (cycleGraph 4).IsSeriesParallel :=
  isSeriesParallel_cycleGraph (by decide)

/-- The complete graph $K_4$ is not series-parallel (as its treewidth is `3`). -/
theorem not_isSeriesParallel_completeGraph_four : ¬ (completeGraph (Fin 4)).IsSeriesParallel := by
  intro hsp
  have hle := hsp.treewidth_le_two
  rw [treewidth_completeGraph_fin_four] at hle
  omega

/-- The disconnected `2`-vertex edgeless graph is not series-parallel. -/
theorem not_isSeriesParallel_bot_fin_two : ¬ (⊥ : SimpleGraph (Fin 2)).IsSeriesParallel := by
  intro hsp
  obtain ⟨p⟩ := hsp.connected (0 : Fin 2) 1
  match p with
  | .cons hadj _ => exact hadj

end TreewidthTwo

end SimpleGraph
