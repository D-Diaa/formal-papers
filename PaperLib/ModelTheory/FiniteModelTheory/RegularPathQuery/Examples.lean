/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.FiniteModelTheory.RegularPathQuery

import Mathlib.Tactic.FinCases

/-!
# Concrete Conjunctive Regular Path Query Examples

This module provides concrete examples of conjunctive two-way regular path queries (`C2RPQ`)
illustrating bounded-width satisfaction on a finite graph database and exact syntactic treewidth
separation via the directed triangle query, formalized under standard Lean axioms.

## Main definitions

* `PaperLib.ModelTheory.C2RPQ.coauthorChainQuery`: binary one-way conjunctive chain query
  `q(x₀, x₂) ← adv(x₀, x₁) ∧ coauth(x₁, x₂)` over `Fin 3` and `GraphDatabase.WitnessLabel`.
* `PaperLib.ModelTheory.C2RPQ.triangleQuery`: ternary triangle query
  `q(x₀, x₁, x₂) ← x₀ → x₁ → x₂ → x₀` over `Fin 3` and `Unit`.

## Main results

* `PaperLib.ModelTheory.C2RPQ.triangleQuery_not_hasTreewidthLe_one`: `triangleQuery` has syntactic
  treewidth `2`, fails both `HasTreewidthLe 1` and `HasPathwidthLe 1`, and is unsatisfiable at `id`
  on `GraphDatabase.emptyDB (Fin 3) Unit`.

## References

* Diego Calvanese, Giuseppe De Giacomo, Maurizio Lenzerini, and Moshe Y. Vardi,
  *Rewriting of regular expressions and regular path queries*, J. Comput. System Sci. **64** (2002),
  no. 3, 443–465, DOI `10.1006/jcss.2001.1805`.
* Pablo Barceló, Miguel Romero, and Moshe Y. Vardi,
  *Semantic acyclicity on graph databases*, SIAM J. Comput. **45** (2016), no. 4, 1339–1376,
  DOI `10.1137/15M1034714`.
* Reinhard Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics **173**, Springer, 2025,
  DOI `10.1007/978-3-662-70107-2`.
-/

open ModelTheory

namespace PaperLib.ModelTheory

namespace C2RPQ

/-- Concrete binary one-way conjunctive chain query
`q(x₀, x₂) ← adv(x₀, x₁) ∧ coauth(x₁, x₂)` over `Fin 3` and `GraphDatabase.WitnessLabel`. -/
@[expose]
public def coauthorChainQuery : C2RPQ (Fin 3) GraphDatabase.WitnessLabel 2 where
  outVars := ![0, 2]
  atoms :=
    [(0, {[TwoWayLetter.fwd .adv]}, 1),
     (1, {[TwoWayLetter.fwd .coauth]}, 2)]

example :
    coauthorChainQuery.IsOneWayCQ ∧
      coauthorChainQuery.HasPathwidthLe 1 ∧
      coauthorChainQuery.HasTreewidthLe 1 ∧
      coauthorChainQuery.Satisfies GraphDatabase.academicWitnessDB ![0, 2] := by
  have h1wcq : coauthorChainQuery.IsOneWayCQ := by
    rw [isOneWayCQ_iff_forall_fwd]
    intro atom hatom
    simp only [coauthorChainQuery, List.mem_cons, List.not_mem_nil, or_false] at hatom
    rcases hatom with rfl | rfl
    · exact ⟨.adv, rfl⟩
    · exact ⟨.coauth, rfl⟩
  have hpw : coauthorChainQuery.HasPathwidthLe 1 := by
    rw [hasPathwidthLe_iff, Combinatorics.Multigraph.hasPathwidthLe_iff,
      SimpleGraph.hasPathwidthLe_iff]
    have h1 : (1 : Fin 3) ∈ coauthorChainQuery.vars :=
      coauthorChainQuery.snd_mem_vars (atom := (0, {[TwoWayLetter.fwd .adv]}, 1))
        (by simp [coauthorChainQuery])
    let X : Fin 2 → Set {x : Fin 3 // x ∈ coauthorChainQuery.vars} := fun i ↦
      if i = 0 then {⟨0, coauthorChainQuery.outVars_mem_vars 0⟩, ⟨1, h1⟩}
      else {⟨1, h1⟩, ⟨2, coauthorChainQuery.outVars_mem_vars 1⟩}
    refine ⟨2, X, SimpleGraph.isPathDecompositionOfWidthLe_iff.mpr
      ⟨SimpleGraph.isPathDecomposition_iff.mpr ⟨by decide, ?_, ?_, ?_⟩, fun i ↦ ?_⟩⟩
    · ext ⟨x, hx⟩
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      fin_cases x <;> [exact ⟨0, by simp [X]⟩; exact ⟨0, by simp [X]⟩; exact ⟨1, by simp [X]⟩]
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hadj
      rw [Combinatorics.Multigraph.toSimpleGraph_adj, Combinatorics.Multigraph.adj_iff] at hadj
      obtain ⟨_, e, he⟩ := hadj
      fin_cases e
      · rw [toMultigraph_ends, Sym2.eq_iff] at he
        rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · have hx0 : (0 : Fin 3) = x := congrArg Subtype.val h₁
          have hy1 : (1 : Fin 3) = y := congrArg Subtype.val h₂
          subst hx0 hy1; exact ⟨0, by simp [X]⟩
        · have hx1 : (1 : Fin 3) = x := congrArg Subtype.val h₂
          have hy0 : (0 : Fin 3) = y := congrArg Subtype.val h₁
          subst hx1 hy0; exact ⟨0, by simp [X]⟩
      · rw [toMultigraph_ends, Sym2.eq_iff] at he
        rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · have hx1 : (1 : Fin 3) = x := congrArg Subtype.val h₁
          have hy2 : (2 : Fin 3) = y := congrArg Subtype.val h₂
          subst hx1 hy2; exact ⟨1, by simp [X]⟩
        · have hx2 : (2 : Fin 3) = x := congrArg Subtype.val h₂
          have hy1 : (1 : Fin 3) = y := congrArg Subtype.val h₁
          subst hx2 hy1; exact ⟨1, by simp [X]⟩
    · intro i j l hij hjl
      fin_cases i <;> fin_cases j <;> fin_cases l <;> first
        | exact Set.inter_subset_left
        | exact Set.inter_subset_right
        | exact False.elim (by revert hij hjl; decide)
    · fin_cases i <;>
        exact ⟨Set.toFinite _, (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])⟩
  have hsat : coauthorChainQuery.Satisfies GraphDatabase.academicWitnessDB ![0, 2] := by
    rw [satisfies_iff]
    refine ⟨![0, 1, 2], fun i ↦ by fin_cases i <;> rfl, fun atom hatom ↦ ?_⟩
    simp only [coauthorChainQuery, List.mem_cons, List.not_mem_nil, or_false] at hatom
    rcases hatom with rfl | rfl <;> rw [GraphDatabase.pathInLang_iff]
    · refine ⟨[.fwd .adv], rfl, GraphDatabase.PathWord.cons ?_ (GraphDatabase.PathWord.nil _)⟩
      exact (GraphDatabase.twoWay_adj_fwd GraphDatabase.academicWitnessDB 0 .adv 1).mpr
        ((GraphDatabase.academicWitnessDB_adj_adv 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
    · refine ⟨[.fwd .coauth], rfl, GraphDatabase.PathWord.cons ?_ (GraphDatabase.PathWord.nil _)⟩
      exact (GraphDatabase.twoWay_adj_fwd GraphDatabase.academicWitnessDB 1 .coauth 2).mpr
        ((GraphDatabase.academicWitnessDB_adj_coauth 1 2).mpr (Or.inl ⟨rfl, rfl⟩))
  exact ⟨h1wcq, hpw, hpw.hasTreewidthLe, hsat⟩

/-- Concrete ternary triangle query `q(x₀, x₁, x₂) ← x₀ → x₁ → x₂ → x₀` over `Fin 3` and `Unit`. -/
@[expose]
public def triangleQuery : C2RPQ (Fin 3) Unit 3 where
  outVars := id
  atoms :=
    [(0, {[TwoWayLetter.fwd ()]}, 1),
     (1, {[TwoWayLetter.fwd ()]}, 2),
     (2, {[TwoWayLetter.fwd ()]}, 0)]

private theorem triangleQuery_has_edge (a b : Fin 3) (hne : a ≠ b) :
    ∃ e : Fin triangleQuery.atoms.length, triangleQuery.toMultigraph.ends e =
      s(⟨a, triangleQuery.outVars_mem_vars a⟩, ⟨b, triangleQuery.outVars_mem_vars b⟩) := by
  fin_cases a <;> fin_cases b <;> first
    | exact (hne rfl).elim
    | exact ⟨⟨0, Nat.zero_lt_succ 2⟩, rfl⟩
    | exact ⟨⟨0, Nat.zero_lt_succ 2⟩, Sym2.eq_swap⟩
    | exact ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, rfl⟩
    | exact ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, Sym2.eq_swap⟩
    | exact ⟨⟨2, Nat.lt_succ_self 2⟩, rfl⟩
    | exact ⟨⟨2, Nat.lt_succ_self 2⟩, Sym2.eq_swap⟩

private def triangleSimpleIso :
    triangleQuery.toMultigraph.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 3) where
  toEquiv :=
    { toFun := fun x ↦ x.val
      invFun := fun x ↦ ⟨x, triangleQuery.outVars_mem_vars x⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {u v} ↦ by
    rw [Combinatorics.Multigraph.toSimpleGraph_adj, Combinatorics.Multigraph.adj_iff,
      SimpleGraph.top_adj, ne_eq, ne_eq]
    constructor
    · intro hne
      refine ⟨fun heq ↦ hne (congrArg Subtype.val heq), ?_⟩
      obtain ⟨e, he⟩ := triangleQuery_has_edge u.val v.val hne
      exact ⟨e, by simpa only [Subtype.eta] using he⟩
    · rintro ⟨hne, -⟩ heq
      exact hne (Subtype.ext heq)

/-- `triangleQuery` has syntactic treewidth `2`, so it fails both `HasTreewidthLe 1` and
`HasPathwidthLe 1`, and is unsatisfiable at `id` on `GraphDatabase.emptyDB (Fin 3) Unit`. -/
public theorem triangleQuery_not_hasTreewidthLe_one :
    triangleQuery.treewidth = 2 ∧
      ¬ triangleQuery.HasTreewidthLe 1 ∧
      ¬ triangleQuery.HasPathwidthLe 1 ∧
      ¬ triangleQuery.Satisfies (GraphDatabase.emptyDB (Fin 3) Unit) id := by
  have htw_le : ∀ k : ℕ, triangleQuery.treewidth ≤ k ↔ 2 ≤ k := fun k ↦ by
    rw [treewidth_le_iff, hasTreewidthLe_iff, Combinatorics.Multigraph.hasTreewidthLe_iff,
      triangleSimpleIso.hasTreewidthLe_iff, ← SimpleGraph.treewidth_le_iff,
      SimpleGraph.treewidth_completeGraph_fin]
  have htw : triangleQuery.treewidth = 2 := by
    apply Nat.le_antisymm
    · exact (htw_le 2).mpr le_rfl
    · by_contra hlt
      have h1 : triangleQuery.treewidth ≤ 1 := by omega
      have h2 : 2 ≤ 1 := (htw_le 1).mp h1
      omega
  have hnot_tw1 : ¬ triangleQuery.HasTreewidthLe 1 := by rw [← treewidth_le_iff, htw]; omega
  have hnot_pw1 : ¬ triangleQuery.HasPathwidthLe 1 := fun hpw ↦ hnot_tw1 hpw.hasTreewidthLe
  have hunsat : ¬ triangleQuery.Satisfies (GraphDatabase.emptyDB (Fin 3) Unit) id := by
    rw [satisfies_iff]
    rintro ⟨μ, -, hsat⟩
    obtain ⟨w, hw, hpath⟩ := (GraphDatabase.pathInLang_iff _ _ _ _).mp
      (hsat (0, {[TwoWayLetter.fwd ()]}, 1) (by simp [triangleQuery]))
    change w = [.fwd ()] at hw
    subst hw
    rw [GraphDatabase.pathWord_singleton_iff, GraphDatabase.twoWay_adj_fwd] at hpath
    exact GraphDatabase.not_emptyDB_adj (Fin 3) Unit _ () _ hpath
  exact ⟨htw, hnot_tw1, hnot_pw1, hunsat⟩

end C2RPQ

end PaperLib.ModelTheory
