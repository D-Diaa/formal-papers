/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Subgraph
public import TauCeti.Combinatorics.Graph.Isomorphism

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Labeled Multigraphs, Disjoint Sums, and Canonical Realization on `ℕ`

This module develops finite vertex- and edge-labeled multigraphs built over Mathlib's `Graph V E`
and TauCeti's multigraph isomorphisms `Graph.Iso`, together with relabeling, binary and iterated
disjoint sums, and canonical embeddings into `(ℕ, ℕ)`.

## Main definitions

- `PaperLib.Graph.IsFinite`: finiteness of an undirected multigraph (both vertex and edge sets are
  finite).
- `PaperLib.Graph.sumGraph`, `PaperLib.Graph.listSumGraph`: binary and list-indexed disjoint sums
  of multigraphs.
- `PaperLib.GraphGrammar.LabeledGraph`, `PaperLib.GraphGrammar.LabeledGraph.IsFinite`,
  `PaperLib.GraphGrammar.LabeledGraph.IsEmpty`, `PaperLib.GraphGrammar.LabeledGraph.empty`,
  `PaperLib.GraphGrammar.LabeledGraph.singleVertex`: `(VLab, ELab)`-labeled multigraphs,
  finiteness, emptiness, and canonical empty and single-vertex constructors on `(ℕ, ℕ)`.
- `PaperLib.GraphGrammar.LabeledGraph.IsIso`: label-preserving multigraph isomorphism.
- `PaperLib.GraphGrammar.LabeledGraph.relabel`,
  `PaperLib.GraphGrammar.LabeledGraph.relabelVertices`: alphabet and vertex relabelings.
- `PaperLib.GraphGrammar.LabeledGraph.sumGraph`,
  `PaperLib.GraphGrammar.LabeledGraph.listSumGraph`: binary and iterated disjoint sums of labeled
  multigraphs.

## Main results

- `PaperLib.Graph.sumGraphCommIso`, `PaperLib.Graph.sumGraphAssocIso`,
  `PaperLib.Graph.sumGraphEmptyLeftIso`, `PaperLib.Graph.sumGraphEmptyRightIso`: commutative
  monoid laws up to isomorphism for binary multigraph disjoint sum.
- `PaperLib.Graph.IsFinite.exists_isIso_nat`,
  `PaperLib.GraphGrammar.LabeledGraph.IsFinite.exists_isIso_nat`: canonical realization of every
  finite (unlabeled or labeled) multigraph on `(ℕ, ℕ)`.
- `PaperLib.GraphGrammar.LabeledGraph.sumGraph_comm_isIso`,
  `PaperLib.GraphGrammar.LabeledGraph.sumGraph_assoc_isIso`,
  `PaperLib.GraphGrammar.LabeledGraph.listSumGraph_append_isIso`: isomorphism laws for binary and
  iterated disjoint sums of labeled multigraphs.

## References

- B. Courcelle and J. Engelfriet, *Graph Structure and Monadic Second-Order Logic*, Cambridge
  University Press, 2012. DOI: `10.1017/cbo9780511977619`.
- R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics 173, Springer, 2025.
  DOI: `10.1007/978-3-662-70107-2`.
- G. Rozenberg (ed.), *Handbook of Graph Grammars and Computing by Graph Transformation*, Vol. 1:
  Foundations, World Scientific, 1997.
-/

public section

open Set
open scoped Graph

namespace PaperLib.Graph

section Finite

variable {V E V₁ E₁ V₂ E₂ : Type*}

/-- A multigraph `G` is finite when both its vertex set `V(G)` and edge set `E(G)` are finite. -/
def IsFinite (G : Graph V E) : Prop := V(G).Finite ∧ E(G).Finite

theorem isFinite_def {G : Graph V E} : IsFinite G ↔ V(G).Finite ∧ E(G).Finite := Iff.rfl

theorem IsFinite.vertexSet_finite {G : Graph V E} (h : IsFinite G) : V(G).Finite := h.1

theorem IsFinite.edgeSet_finite {G : Graph V E} (h : IsFinite G) : E(G).Finite := h.2

@[simp] theorem isFinite_bot : IsFinite (⊥ : Graph V E) := ⟨Set.finite_empty, Set.finite_empty⟩

@[simp] theorem isFinite_noEdge {S : Set V} : IsFinite (_root_.Graph.noEdge S E) ↔ S.Finite := by
  simp [IsFinite]

@[simp] theorem isFinite_banana {u v : V} {F : Set E} :
    IsFinite (_root_.Graph.banana u v F) ↔ F.Finite := by
  simp [IsFinite, (Set.finite_singleton v).insert u]

/-- A multigraph isomorphism transfers finiteness from source to target. -/
theorem Iso.isFinite {G : Graph V₁ E₁} {H : Graph V₂ E₂} (e : G.Iso H) (h : IsFinite G) :
    IsFinite H := by
  have _ : Finite G.vertexSet := h.1.to_subtype
  have _ : Finite G.edgeSet := h.2.to_subtype
  exact ⟨Finite.of_equiv G.vertexSet e.vertexEquiv, Finite.of_equiv G.edgeSet e.edgeEquiv⟩

/-- Multigraph isomorphisms preserve and reflect finiteness. -/
theorem Iso.isFinite_iff {G : Graph V₁ E₁} {H : Graph V₂ E₂} (e : G.Iso H) :
    IsFinite G ↔ IsFinite H := ⟨Iso.isFinite e, Iso.isFinite e.symm⟩

end Finite

section SumGraph

variable {V₁ E₁ V₂ E₂ V₃ E₃ V₄ E₄ : Type*}

/-- Disjoint union of two multigraphs `G₁` and `G₂` on `V₁ ⊕ V₂` and `E₁ ⊕ E₂`. -/
def sumGraph (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) : Graph (V₁ ⊕ V₂) (E₁ ⊕ E₂) where
  vertexSet := Sum.inl '' V(G₁) ∪ Sum.inr '' V(G₂)
  edgeSet := Sum.inl '' E(G₁) ∪ Sum.inr '' E(G₂)
  IsLink e x y :=
    (∃ e₁ x₁ y₁, e = Sum.inl e₁ ∧ x = Sum.inl x₁ ∧ y = Sum.inl y₁ ∧ G₁.IsLink e₁ x₁ y₁) ∨
    (∃ e₂ x₂ y₂, e = Sum.inr e₂ ∧ x = Sum.inr x₂ ∧ y = Sum.inr y₂ ∧ G₂.IsLink e₂ x₂ y₂)
  isLink_symm _ _ := {
    symm := by
      rintro x y (⟨e₁, x₁, y₁, rfl, rfl, rfl, h⟩ | ⟨e₂, x₂, y₂, rfl, rfl, rfl, h⟩)
      · exact Or.inl ⟨e₁, y₁, x₁, rfl, rfl, rfl, h.symm⟩
      · exact Or.inr ⟨e₂, y₂, x₂, rfl, rfl, rfl, h.symm⟩ }
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w
      (⟨e₁, x₁, y₁, rfl, rfl, rfl, h₁⟩ | ⟨e₂, x₂, y₂, rfl, rfl, rfl, h₂⟩)
      (⟨e₁', v₁, w₁, h, rfl, rfl, h₁'⟩ | ⟨e₂', v₂, w₂, h, rfl, rfl, h₂'⟩) <;> cases h
    · rcases h₁.left_eq_or_eq h₁' with rfl | rfl <;> simp
    · rcases h₂.left_eq_or_eq h₂' with rfl | rfl <;> simp
  edge_mem_iff_exists_isLink e := by
    constructor
    · rintro (⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩)
      · obtain ⟨x₁, y₁, hxy⟩ := G₁.exists_isLink_of_mem_edgeSet he₁
        exact ⟨Sum.inl x₁, Sum.inl y₁, Or.inl ⟨e₁, x₁, y₁, rfl, rfl, rfl, hxy⟩⟩
      · obtain ⟨x₂, y₂, hxy⟩ := G₂.exists_isLink_of_mem_edgeSet he₂
        exact ⟨Sum.inr x₂, Sum.inr y₂, Or.inr ⟨e₂, x₂, y₂, rfl, rfl, rfl, hxy⟩⟩
    · rintro ⟨x, y, ⟨e₁, x₁, y₁, rfl, rfl, rfl, h⟩ | ⟨e₂, x₂, y₂, rfl, rfl, rfl, h⟩⟩
      · exact Or.inl ⟨e₁, h.edge_mem, rfl⟩
      · exact Or.inr ⟨e₂, h.edge_mem, rfl⟩
  left_mem_of_isLink := by
    rintro e x y (⟨e₁, x₁, y₁, rfl, rfl, rfl, h⟩ | ⟨e₂, x₂, y₂, rfl, rfl, rfl, h⟩)
    · exact Or.inl ⟨x₁, h.left_mem, rfl⟩
    · exact Or.inr ⟨x₂, h.left_mem, rfl⟩

@[simp] theorem vertexSet_sumGraph (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) :
    V(sumGraph G₁ G₂) = Sum.inl '' V(G₁) ∪ Sum.inr '' V(G₂) := by rfl

@[simp] theorem edgeSet_sumGraph (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) :
    E(sumGraph G₁ G₂) = Sum.inl '' E(G₁) ∪ Sum.inr '' E(G₂) := by rfl

theorem isLink_sumGraph (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) (e : E₁ ⊕ E₂)
    (x y : V₁ ⊕ V₂) :
    (sumGraph G₁ G₂).IsLink e x y ↔
      (∃ e₁ x₁ y₁, e = Sum.inl e₁ ∧ x = Sum.inl x₁ ∧ y = Sum.inl y₁ ∧ G₁.IsLink e₁ x₁ y₁) ∨
      (∃ e₂ x₂ y₂, e = Sum.inr e₂ ∧ x = Sum.inr x₂ ∧ y = Sum.inr y₂ ∧ G₂.IsLink e₂ x₂ y₂) :=
  Iff.rfl

@[simp] theorem isFinite_sumGraph (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) :
    IsFinite (sumGraph G₁ G₂) ↔ IsFinite G₁ ∧ IsFinite G₂ := by
  simp only [IsFinite, vertexSet_sumGraph, edgeSet_sumGraph, Set.finite_union,
    Set.finite_image_iff Sum.inl_injective.injOn, Set.finite_image_iff Sum.inr_injective.injOn]
  tauto

/-- Equivalence between disjoint union sets `Sum.inl '' S₁ ∪ Sum.inr '' S₂`. -/
def sumUnionEquiv {α₁ α₂ β₁ β₂ : Type*} {S₁ : Set α₁} {S₂ : Set α₂}
    {T₁ : Set β₁} {T₂ : Set β₂} {U₁ : Set (α₁ ⊕ α₂)} {U₂ : Set (β₁ ⊕ β₂)}
    (hU₁ : U₁ = Sum.inl '' S₁ ∪ Sum.inr '' S₂) (hU₂ : U₂ = Sum.inl '' T₁ ∪ Sum.inr '' T₂)
    (e₁ : S₁ ≃ T₁) (e₂ : S₂ ≃ T₂) : U₁ ≃ U₂ where
  toFun := fun v ↦ match v with
    | ⟨Sum.inl x, hx⟩ => ⟨Sum.inl (e₁ ⟨x, by rw [hU₁] at hx; simpa using hx⟩).1,
        by rw [hU₂]; exact Or.inl ⟨_, (e₁ ⟨x, by rw [hU₁] at hx; simpa using hx⟩).2, rfl⟩⟩
    | ⟨Sum.inr x, hx⟩ => ⟨Sum.inr (e₂ ⟨x, by rw [hU₁] at hx; simpa using hx⟩).1,
        by rw [hU₂]; exact Or.inr ⟨_, (e₂ ⟨x, by rw [hU₁] at hx; simpa using hx⟩).2, rfl⟩⟩
  invFun := fun v ↦ match v with
    | ⟨Sum.inl x, hx⟩ => ⟨Sum.inl (e₁.symm ⟨x, by rw [hU₂] at hx; simpa using hx⟩).1,
        by rw [hU₁]; exact Or.inl ⟨_, (e₁.symm ⟨x, by rw [hU₂] at hx; simpa using hx⟩).2, rfl⟩⟩
    | ⟨Sum.inr x, hx⟩ => ⟨Sum.inr (e₂.symm ⟨x, by rw [hU₂] at hx; simpa using hx⟩).1,
        by rw [hU₁]; exact Or.inr ⟨_, (e₂.symm ⟨x, by rw [hU₂] at hx; simpa using hx⟩).2, rfl⟩⟩
  left_inv := by rintro ⟨x | x, hx⟩ <;> simp
  right_inv := by rintro ⟨x | x, hx⟩ <;> simp

@[simp]
theorem sumUnionEquiv_inl {α₁ α₂ β₁ β₂ : Type*} {S₁ : Set α₁} {S₂ : Set α₂}
    {T₁ : Set β₁} {T₂ : Set β₂} {U₁ : Set (α₁ ⊕ α₂)} {U₂ : Set (β₁ ⊕ β₂)}
    (hU₁ : U₁ = Sum.inl '' S₁ ∪ Sum.inr '' S₂) (hU₂ : U₂ = Sum.inl '' T₁ ∪ Sum.inr '' T₂)
    (e₁ : S₁ ≃ T₁) (e₂ : S₂ ≃ T₂) (x : α₁) (hx : Sum.inl x ∈ U₁) :
    (sumUnionEquiv hU₁ hU₂ e₁ e₂ ⟨Sum.inl x, hx⟩).1 =
      Sum.inl (e₁ ⟨x, by rw [hU₁] at hx; simpa using hx⟩).1 := by rfl

@[simp]
theorem sumUnionEquiv_inr {α₁ α₂ β₁ β₂ : Type*} {S₁ : Set α₁} {S₂ : Set α₂}
    {T₁ : Set β₁} {T₂ : Set β₂} {U₁ : Set (α₁ ⊕ α₂)} {U₂ : Set (β₁ ⊕ β₂)}
    (hU₁ : U₁ = Sum.inl '' S₁ ∪ Sum.inr '' S₂) (hU₂ : U₂ = Sum.inl '' T₁ ∪ Sum.inr '' T₂)
    (e₁ : S₁ ≃ T₁) (e₂ : S₂ ≃ T₂) (x : α₂) (hx : Sum.inr x ∈ U₁) :
    (sumUnionEquiv hU₁ hU₂ e₁ e₂ ⟨Sum.inr x, hx⟩).1 =
      Sum.inr (e₂ ⟨x, by rw [hU₁] at hx; simpa using hx⟩).1 := by rfl

/-- Congruence of `PaperLib.Graph.sumGraph` under multigraph isomorphisms. -/
def sumGraphIso {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂} {H₁ : Graph V₃ E₃} {H₂ : Graph V₄ E₄}
    (f₁ : G₁.Iso H₁) (f₂ : G₂.Iso H₂) : (sumGraph G₁ G₂).Iso (sumGraph H₁ H₂) where
  vertexEquiv := sumUnionEquiv (vertexSet_sumGraph G₁ G₂) (vertexSet_sumGraph H₁ H₂)
    f₁.vertexEquiv f₂.vertexEquiv
  edgeEquiv := sumUnionEquiv (edgeSet_sumGraph G₁ G₂) (edgeSet_sumGraph H₁ H₂)
    f₁.edgeEquiv f₂.edgeEquiv
  map_isLink_iff := by
    rintro ⟨e₁ | e₂, he⟩ ⟨x₁ | x₂, hx⟩ ⟨y₁ | y₂, hy⟩
    all_goals
      simp only [sumUnionEquiv_inl, sumUnionEquiv_inr, isLink_sumGraph, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false, false_or,
        exists_and_left, exists_eq_left']
    · exact f₁.map_isLink_iff _ _ _
    · exact f₂.map_isLink_iff _ _ _

/-- Transport an ambient equivalence `e : α ≃ β` to a subtype equivalence `S ≃ T` given
membership compatibility. -/
def subtypeEquivOfIff {α β : Type*} {S : Set α} {T : Set β} (e : α ≃ β)
    (h : ∀ x, x ∈ S ↔ e x ∈ T) : S ≃ T where
  toFun v := ⟨e v.1, (h v.1).mp v.2⟩
  invFun v := ⟨e.symm v.1, (h _).mpr (by simp)⟩
  left_inv v := by ext; simp
  right_inv v := by ext; simp

@[simp]
theorem coe_subtypeEquivOfIff {α β : Type*} {S : Set α} {T : Set β} (e : α ≃ β)
    (h : ∀ x, x ∈ S ↔ e x ∈ T) (v : S) : (subtypeEquivOfIff e h v).1 = e v.1 := by rfl

/-- Commutativity isomorphism for `PaperLib.Graph.sumGraph`. -/
def sumGraphCommIso (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) :
    (sumGraph G₁ G₂).Iso (sumGraph G₂ G₁) where
  vertexEquiv := subtypeEquivOfIff (Equiv.sumComm V₁ V₂) (fun x ↦ by rcases x with _ | _ <;> simp)
  edgeEquiv := subtypeEquivOfIff (Equiv.sumComm E₁ E₂) (fun e ↦ by rcases e with _ | _ <;> simp)
  map_isLink_iff := by
    rintro ⟨_ | _, _⟩ ⟨_ | _, _⟩ ⟨_ | _, _⟩
    all_goals
      simp only [coe_subtypeEquivOfIff, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
        isLink_sumGraph, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, and_false,
        exists_false, or_false, false_or, exists_and_left, exists_eq_left']

/-- Associativity isomorphism for `PaperLib.Graph.sumGraph`. -/
def sumGraphAssocIso (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) (G₃ : Graph V₃ E₃) :
    (sumGraph (sumGraph G₁ G₂) G₃).Iso (sumGraph G₁ (sumGraph G₂ G₃)) where
  vertexEquiv := subtypeEquivOfIff (Equiv.sumAssoc V₁ V₂ V₃)
    (fun x ↦ by rcases x with (_ | _) | _ <;> simp)
  edgeEquiv := subtypeEquivOfIff (Equiv.sumAssoc E₁ E₂ E₃)
    (fun e ↦ by rcases e with (_ | _) | _ <;> simp)
  map_isLink_iff := by
    rintro ⟨(e₁ | e₂) | e₃, _⟩ ⟨(x₁ | x₂) | x₃, _⟩ ⟨(y₁ | y₂) | y₃, _⟩
    all_goals
      simp only [isLink_sumGraph, coe_subtypeEquivOfIff, Equiv.sumAssoc_apply_inl_inl,
        Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, false_and, and_false, exists_false, or_false, false_or, exists_and_left,
        exists_eq_left']

/-- Subtype equivalence `U ≃ S₂` when `U = Sum.inl '' S₁ ∪ Sum.inr '' S₂` and `S₁ = ∅`. -/
def sumEmptyLeftEquiv {A B : Type*} {S₁ : Set A} {S₂ : Set B} {U : Set (A ⊕ B)}
    (hU : U = Sum.inl '' S₁ ∪ Sum.inr '' S₂) (hS₁ : S₁ = ∅) : U ≃ S₂ where
  toFun v := match v with
    | ⟨Sum.inl _, hv⟩ => False.elim (by rw [hU] at hv; simp [hS₁] at hv)
    | ⟨Sum.inr x, hx⟩ => ⟨x, by rw [hU] at hx; simpa [hS₁] using hx⟩
  invFun v := ⟨Sum.inr v.1, by rw [hU]; exact Or.inr ⟨v.1, v.2, rfl⟩⟩
  left_inv v := by
    rcases v with ⟨_ | _, hv⟩
    · rw [hU] at hv; exact False.elim (by simp [hS₁] at hv)
    · rfl
  right_inv _ := rfl

@[simp]
theorem coe_sumEmptyLeftEquiv {A B : Type*} {S₁ : Set A} {S₂ : Set B} {U : Set (A ⊕ B)}
    (hU : U = Sum.inl '' S₁ ∪ Sum.inr '' S₂) (hS₁ : S₁ = ∅) (x : B) (hx : Sum.inr x ∈ U) :
    (sumEmptyLeftEquiv hU hS₁ ⟨Sum.inr x, hx⟩).1 = x := by rfl

/-- Left-unit isomorphism for `PaperLib.Graph.sumGraph` when the left summand is empty. -/
def sumGraphEmptyLeftIso {E₀ : Graph V₁ E₁} (hV : V(E₀) = ∅) (hE : E(E₀) = ∅)
    (G : Graph V₂ E₂) : (sumGraph E₀ G).Iso G where
  vertexEquiv := sumEmptyLeftEquiv rfl hV
  edgeEquiv := sumEmptyLeftEquiv rfl hE
  map_isLink_iff := by
    rintro ⟨e₁ | e₂, he⟩ ⟨x₁ | x₂, hx⟩ ⟨y₁ | y₂, hy⟩
    · exact False.elim (by simp [hE] at he)
    · exact False.elim (by simp [hE] at he)
    · exact False.elim (by simp [hE] at he)
    · exact False.elim (by simp [hE] at he)
    · exact False.elim (by simp [hV] at hx)
    · exact False.elim (by simp [hV] at hx)
    · exact False.elim (by simp [hV] at hy)
    · simp only [sumEmptyLeftEquiv, Equiv.coe_fn_mk, isLink_sumGraph, Sum.inr.injEq,
        reduceCtorEq, false_and, exists_false, false_or, exists_and_left, exists_eq_left']

/-- Right-unit isomorphism for `PaperLib.Graph.sumGraph` when the right summand is empty. -/
def sumGraphEmptyRightIso (G : Graph V₁ E₁) {E₀ : Graph V₂ E₂} (hV : V(E₀) = ∅)
    (hE : E(E₀) = ∅) : (sumGraph G E₀).Iso G :=
  (sumGraphCommIso G E₀).trans (sumGraphEmptyLeftIso hV hE G)

end SumGraph

section ListSumGraph

/-- Iterated disjoint union of a finite list of multigraphs on `(ℕ, ℕ)`, realized on
`(ℕ × ℕ, ℕ × ℕ)` by tagging each component with its list index. -/
def listSumGraph (gs : List (Graph ℕ ℕ)) : Graph (ℕ × ℕ) (ℕ × ℕ) where
  vertexSet := { p : ℕ × ℕ | ∃ h : p.1 < gs.length, p.2 ∈ V(gs[p.1]) }
  edgeSet := { e : ℕ × ℕ | ∃ h : e.1 < gs.length, e.2 ∈ E(gs[e.1]) }
  IsLink e x y := ∃ h : e.1 < gs.length, x.1 = e.1 ∧ y.1 = e.1 ∧ gs[e.1].IsLink e.2 x.2 y.2
  isLink_symm _ _ := { symm := by rintro x y ⟨h, hx, hy, hl⟩; exact ⟨h, hy, hx, hl.symm⟩ }
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w ⟨_, hx, _, hl₁⟩ ⟨_, hv, hw, hl₂⟩
    rcases hl₁.left_eq_or_eq hl₂ with hxv | hxw
    · exact Or.inl (Prod.ext (hx.trans hv.symm) hxv)
    · exact Or.inr (Prod.ext (hx.trans hw.symm) hxw)
  edge_mem_iff_exists_isLink e := by
    constructor
    · rintro ⟨h, he⟩
      obtain ⟨x, y, hxy⟩ := gs[e.1].exists_isLink_of_mem_edgeSet he
      exact ⟨(e.1, x), (e.1, y), h, rfl, rfl, hxy⟩
    · rintro ⟨x, y, h, _, _, hxy⟩
      exact ⟨h, hxy.edge_mem⟩
  left_mem_of_isLink := by
    rintro e ⟨x₁, x₂⟩ y ⟨h, hx, _, hxy⟩
    dsimp at hx; subst hx
    exact ⟨h, hxy.left_mem⟩

theorem mem_vertexSet_listSumGraph (gs : List (Graph ℕ ℕ)) (p : ℕ × ℕ) :
    p ∈ V(listSumGraph gs) ↔ ∃ h : p.1 < gs.length, p.2 ∈ V(gs[p.1]) := Iff.rfl

theorem mem_edgeSet_listSumGraph (gs : List (Graph ℕ ℕ)) (e : ℕ × ℕ) :
    e ∈ E(listSumGraph gs) ↔ ∃ h : e.1 < gs.length, e.2 ∈ E(gs[e.1]) := Iff.rfl

theorem isLink_listSumGraph (gs : List (Graph ℕ ℕ)) (e x y : ℕ × ℕ) :
    (listSumGraph gs).IsLink e x y ↔
      ∃ h : e.1 < gs.length, x.1 = e.1 ∧ y.1 = e.1 ∧ gs[e.1].IsLink e.2 x.2 y.2 := Iff.rfl

theorem isFinite_listSumGraph (gs : List (Graph ℕ ℕ)) :
    IsFinite (listSumGraph gs) ↔ ∀ g ∈ gs, IsFinite g := by
  constructor
  · intro ⟨hV, hE⟩ g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    refine ⟨Set.Finite.of_finite_image (f := fun v : ℕ ↦ (i, v))
      (hV.subset fun p ⟨v, hv, hp⟩ ↦ hp ▸ ⟨hi, hv⟩) (fun a _ b _ hab ↦ by simpa using hab),
      Set.Finite.of_finite_image (f := fun e : ℕ ↦ (i, e))
      (hE.subset fun p ⟨e, he, hp⟩ ↦ hp ▸ ⟨hi, he⟩) (fun a _ b _ hab ↦ by simpa using hab)⟩
  · intro hfin
    have hVeq : V(listSumGraph gs) = ⋃ i : Fin gs.length, (fun v ↦ (i.1, v)) '' V(gs[i]) := by
      ext ⟨i, v⟩
      simp only [mem_vertexSet_listSumGraph, mem_iUnion, mem_image, Prod.mk.injEq,
        exists_eq_right_right, Fin.exists_iff]
      exact ⟨fun ⟨hi, hv⟩ ↦ ⟨i, hi, hv, rfl⟩, fun ⟨j, hj, hv, hji⟩ ↦ hji ▸ ⟨hj, hv⟩⟩
    have hEeq : E(listSumGraph gs) = ⋃ i : Fin gs.length, (fun e ↦ (i.1, e)) '' E(gs[i]) := by
      ext ⟨i, e⟩
      simp only [mem_edgeSet_listSumGraph, mem_iUnion, mem_image, Prod.mk.injEq,
        exists_eq_right_right, Fin.exists_iff]
      exact ⟨fun ⟨hi, he⟩ ↦ ⟨i, hi, he, rfl⟩, fun ⟨j, hj, he, hji⟩ ↦ hji ▸ ⟨hj, he⟩⟩
    exact ⟨hVeq ▸ Set.finite_iUnion fun i ↦ (hfin _ (List.getElem_mem i.2)).1.image _,
      hEeq ▸ Set.finite_iUnion fun i ↦ (hfin _ (List.getElem_mem i.2)).2.image _⟩

end ListSumGraph

section NatEmbedding

variable {V E : Type*}

private def finLtEquiv {α : Type*} {n : ℕ} (e : α ≃ Fin n) : α ≃ ↥{ i : ℕ | i < n } where
  toFun a := ⟨(e a).1, (e a).2⟩
  invFun i := e.symm ⟨i.1, i.2⟩
  left_inv _ := by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp

/-- Every finite multigraph on arbitrary ambient types `(V, E)` is isomorphic to a finite
multigraph on `(ℕ, ℕ)`. -/
theorem IsFinite.exists_isIso_nat {G : Graph V E} (h : IsFinite G) :
    ∃ H : Graph ℕ ℕ, IsFinite H ∧ Nonempty (G.Iso H) := by
  classical
  have _ : Finite G.vertexSet := h.1.to_subtype
  have _ : Finite G.edgeSet := h.2.to_subtype
  obtain ⟨nV, ⟨eV⟩⟩ := Finite.exists_equiv_fin G.vertexSet
  obtain ⟨nE, ⟨eE⟩⟩ := Finite.exists_equiv_fin G.edgeSet
  let H : Graph ℕ ℕ :=
    { vertexSet := { i : ℕ | i < nV }
      edgeSet := { j : ℕ | j < nE }
      IsLink j i₁ i₂ :=
        ∃ (hj : j < nE) (h₁ : i₁ < nV) (h₂ : i₂ < nV),
          G.IsLink (eE.symm ⟨j, hj⟩).1 (eV.symm ⟨i₁, h₁⟩).1 (eV.symm ⟨i₂, h₂⟩).1
      isLink_symm := fun _ _ ↦
        { symm := fun _ _ ⟨hj, h₁, h₂, hl⟩ ↦ ⟨hj, h₂, h₁, hl.symm⟩ }
      eq_or_eq_of_isLink_of_isLink := by
        rintro j i₁ i₂ k₁ k₂ ⟨hj, h₁, h₂, hl₁⟩ ⟨hj', hk₁, hk₂, hl₂⟩
        have heq : (eE.symm ⟨j, hj⟩).1 = (eE.symm ⟨j, hj'⟩).1 := rfl
        rw [heq] at hl₁
        rcases hl₁.left_eq_or_eq hl₂ with hleft | hleft
        · exact Or.inl (congrArg Fin.val (eV.symm.injective (Subtype.ext hleft)))
        · exact Or.inr (congrArg Fin.val (eV.symm.injective (Subtype.ext hleft)))
      edge_mem_iff_exists_isLink := fun j ↦ by
        constructor
        · intro hj
          obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (eE.symm ⟨j, hj⟩).2
          let i₁ : Fin nV := eV ⟨x, hxy.left_mem⟩
          let i₂ : Fin nV := eV ⟨y, hxy.right_mem⟩
          exact ⟨i₁.1, i₂.1, hj, i₁.2, i₂.2, by simpa [i₁, i₂] using hxy⟩
        · rintro ⟨_, _, hj, _⟩; exact hj
      left_mem_of_isLink := fun _ _ _ ⟨_, h₁, _⟩ ↦ h₁ }
  refine ⟨H, ⟨Set.finite_lt_nat nV, Set.finite_lt_nat nE⟩, ⟨{
    vertexEquiv := finLtEquiv eV
    edgeEquiv := finLtEquiv eE
    map_isLink_iff := fun e x y ↦ by
      dsimp [finLtEquiv]; simp only [H]
      exact ⟨fun ⟨_, _, _, hl⟩ ↦ by simpa using hl,
        fun hl ↦ ⟨(eE e).2, (eV x).2, (eV y).2, by simpa using hl⟩⟩ }⟩⟩

end NatEmbedding

end PaperLib.Graph

namespace PaperLib.GraphGrammar

/-- A `(VLab, ELab)`-labeled multigraph over ambient vertex and edge types `(V, E)`. -/
@[ext]
structure LabeledGraph (VLab ELab V E : Type*) where
  /-- The underlying multigraph. -/
  graph : Graph V E
  /-- Vertex labeling map on ambient vertices. -/
  vLabel : V → VLab
  /-- Edge labeling map on ambient edges. -/
  eLabel : E → ELab

namespace LabeledGraph

section Core

variable {VLab ELab V E V₁ E₁ V₂ E₂ V₃ E₃ VLab' ELab' : Type*}

@[simp] theorem mk_graph (g : Graph V E) (lv : V → VLab) (le : E → ELab) :
    (LabeledGraph.mk g lv le).graph = g := rfl

@[simp] theorem mk_vLabel (g : Graph V E) (lv : V → VLab) (le : E → ELab) :
    (LabeledGraph.mk g lv le).vLabel = lv := rfl

@[simp] theorem mk_eLabel (g : Graph V E) (lv : V → VLab) (le : E → ELab) :
    (LabeledGraph.mk g lv le).eLabel = le := rfl

/-- A labeled multigraph is finite if its underlying multigraph is finite. -/
def IsFinite (G : LabeledGraph VLab ELab V E) : Prop := PaperLib.Graph.IsFinite G.graph

theorem isFinite_def {G : LabeledGraph VLab ELab V E} :
    G.IsFinite ↔ V(G.graph).Finite ∧ E(G.graph).Finite := Iff.rfl

/-- A labeled multigraph is empty if both its vertex set and edge set are empty. -/
def IsEmpty (G : LabeledGraph VLab ELab V E) : Prop := V(G.graph) = ∅ ∧ E(G.graph) = ∅

theorem isEmpty_def {G : LabeledGraph VLab ELab V E} :
    G.IsEmpty ↔ V(G.graph) = ∅ ∧ E(G.graph) = ∅ := Iff.rfl

theorem IsEmpty.isFinite {G : LabeledGraph VLab ELab V E} (h : G.IsEmpty) : G.IsFinite := by
  rw [isFinite_def, h.1, h.2]; exact ⟨Set.finite_empty, Set.finite_empty⟩

theorem isEmpty_iff_graph_eq_bot {G : LabeledGraph VLab ELab V E} :
    G.IsEmpty ↔ G.graph = ⊥ :=
  ⟨fun h ↦ _root_.Graph.vertexSet_eq_empty_iff.mp h.1, fun h ↦ by simp [IsEmpty, h]⟩

/-- Canonical empty `(VLab, ELab)`-labeled multigraph on `(ℕ, ℕ)` with default labels `s₀, g₀`. -/
def empty (s₀ : VLab) (g₀ : ELab) : LabeledGraph VLab ELab ℕ ℕ where
  graph := ⊥
  vLabel _ := s₀
  eLabel _ := g₀

@[simp] theorem empty_graph (s₀ : VLab) (g₀ : ELab) : (empty s₀ g₀).graph = ⊥ := by rfl

@[simp] theorem empty_vLabel (s₀ : VLab) (g₀ : ELab) (v : ℕ) : (empty s₀ g₀).vLabel v = s₀ := by rfl

@[simp] theorem empty_eLabel (s₀ : VLab) (g₀ : ELab) (e : ℕ) : (empty s₀ g₀).eLabel e = g₀ := by rfl

@[simp] theorem isFinite_empty (s₀ : VLab) (g₀ : ELab) : (empty s₀ g₀).IsFinite :=
  PaperLib.Graph.isFinite_bot

@[simp] theorem isEmpty_empty (s₀ : VLab) (g₀ : ELab) : (empty s₀ g₀).IsEmpty := ⟨rfl, rfl⟩

/-- Canonical edgeless single-vertex labeled multigraph at vertex `v : ℕ` labeled `a`. -/
def singleVertex (v : ℕ) (a : VLab) (g₀ : ELab) : LabeledGraph VLab ELab ℕ ℕ where
  graph := _root_.Graph.noEdge {v} ℕ
  vLabel _ := a
  eLabel _ := g₀

@[simp] theorem singleVertex_graph (v : ℕ) (a : VLab) (g₀ : ELab) :
    (singleVertex v a g₀).graph = _root_.Graph.noEdge {v} ℕ := by rfl

@[simp] theorem singleVertex_vLabel (v : ℕ) (a : VLab) (g₀ : ELab) (x : ℕ) :
    (singleVertex v a g₀).vLabel x = a := by rfl

@[simp] theorem singleVertex_eLabel (v : ℕ) (a : VLab) (g₀ : ELab) (e : ℕ) :
    (singleVertex v a g₀).eLabel e = g₀ := by rfl

@[simp] theorem isFinite_singleVertex (v : ℕ) (a : VLab) (g₀ : ELab) :
    (singleVertex v a g₀).IsFinite := by simp [IsFinite]

@[simp] theorem not_isEmpty_singleVertex (v : ℕ) (a : VLab) (g₀ : ELab) :
    ¬ (singleVertex v a g₀).IsEmpty := fun h ↦ by
  have hv : v ∈ V((singleVertex v a g₀).graph) := by simp
  rw [h.1] at hv; exact hv

/-- Two labeled multigraphs are isomorphic if there is an isomorphism of their underlying
multigraphs preserving actual vertex and edge labels. -/
def IsIso (G : LabeledGraph VLab ELab V₁ E₁) (H : LabeledGraph VLab ELab V₂ E₂) : Prop :=
  ∃ e : G.graph.Iso H.graph,
    (∀ v : G.graph.vertexSet, H.vLabel (e.vertexEquiv v).1 = G.vLabel v.1) ∧
    (∀ ed : G.graph.edgeSet, H.eLabel (e.edgeEquiv ed).1 = G.eLabel ed.1)

theorem isIso_def {G : LabeledGraph VLab ELab V₁ E₁} {H : LabeledGraph VLab ELab V₂ E₂} :
    G.IsIso H ↔ ∃ e : G.graph.Iso H.graph,
      (∀ v : G.graph.vertexSet, H.vLabel (e.vertexEquiv v).1 = G.vLabel v.1) ∧
      (∀ ed : G.graph.edgeSet, H.eLabel (e.edgeEquiv ed).1 = G.eLabel ed.1) := Iff.rfl

@[refl] theorem isIso_refl (G : LabeledGraph VLab ELab V E) : G.IsIso G :=
  ⟨_root_.Graph.Iso.refl G.graph, fun _ ↦ by simp, fun _ ↦ by simp⟩

@[symm] theorem isIso_symm {G : LabeledGraph VLab ELab V₁ E₁} {H : LabeledGraph VLab ELab V₂ E₂}
    (h : G.IsIso H) : H.IsIso G := by
  rcases h with ⟨e, hv, he⟩
  exact ⟨e.symm,
    fun v ↦ by simpa [_root_.Graph.Iso.symm_vertexEquiv] using (hv (e.vertexEquiv.symm v)).symm,
    fun ed ↦ by simpa [_root_.Graph.Iso.symm_edgeEquiv] using (he (e.edgeEquiv.symm ed)).symm⟩

@[trans] theorem isIso_trans {G : LabeledGraph VLab ELab V₁ E₁} {H : LabeledGraph VLab ELab V₂ E₂}
    {K : LabeledGraph VLab ELab V₃ E₃} (h₁ : G.IsIso H) (h₂ : H.IsIso K) : G.IsIso K := by
  rcases h₁ with ⟨e₁, hv₁, he₁⟩; rcases h₂ with ⟨e₂, hv₂, he₂⟩
  exact ⟨e₁.trans e₂, fun v ↦ by simpa using (hv₂ (e₁.vertexEquiv v)).trans (hv₁ v),
    fun ed ↦ by simpa using (he₂ (e₁.edgeEquiv ed)).trans (he₁ ed)⟩

/-- Extract an underlying multigraph isomorphism from a proof of `LabeledGraph.IsIso`. -/
noncomputable def IsIso.toGraphIso {G : LabeledGraph VLab ELab V₁ E₁}
    {H : LabeledGraph VLab ELab V₂ E₂} (h : G.IsIso H) : G.graph.Iso H.graph :=
  Classical.choose h

theorem IsIso.toGraphIso_vLabel {G : LabeledGraph VLab ELab V₁ E₁}
    {H : LabeledGraph VLab ELab V₂ E₂} (h : G.IsIso H) (v : G.graph.vertexSet) :
    H.vLabel (h.toGraphIso.vertexEquiv v).1 = G.vLabel v.1 := (Classical.choose_spec h).1 v

theorem IsIso.toGraphIso_eLabel {G : LabeledGraph VLab ELab V₁ E₁}
    {H : LabeledGraph VLab ELab V₂ E₂} (h : G.IsIso H) (ed : G.graph.edgeSet) :
    H.eLabel (h.toGraphIso.edgeEquiv ed).1 = G.eLabel ed.1 := (Classical.choose_spec h).2 ed

theorem IsIso.isFinite_iff {G : LabeledGraph VLab ELab V₁ E₁}
    {H : LabeledGraph VLab ELab V₂ E₂} (h : G.IsIso H) : G.IsFinite ↔ H.IsFinite :=
  PaperLib.Graph.Iso.isFinite_iff h.toGraphIso

theorem IsIso.isEmpty_iff {G : LabeledGraph VLab ELab V₁ E₁}
    {H : LabeledGraph VLab ELab V₂ E₂} (h : G.IsIso H) : G.IsEmpty ↔ H.IsEmpty := by
  let e := h.toGraphIso
  have hv : V(G.graph) = ∅ ↔ V(H.graph) = ∅ := by
    simp only [Set.eq_empty_iff_forall_notMem]
    exact ⟨fun hG _ hy ↦ hG _ (e.vertexEquiv.symm ⟨_, hy⟩).2,
      fun hH _ hx ↦ hH _ (e.vertexEquiv ⟨_, hx⟩).2⟩
  have he : E(G.graph) = ∅ ↔ E(H.graph) = ∅ := by
    simp only [Set.eq_empty_iff_forall_notMem]
    exact ⟨fun hG _ hed ↦ hG _ (e.edgeEquiv.symm ⟨_, hed⟩).2,
      fun hH _ hed ↦ hH _ (e.edgeEquiv ⟨_, hed⟩).2⟩
  exact and_congr hv he

theorem IsIso.vertexSet_nonempty_iff {G : LabeledGraph VLab ELab V₁ E₁}
    {H : LabeledGraph VLab ELab V₂ E₂} (h : G.IsIso H) :
    V(G.graph).Nonempty ↔ V(H.graph).Nonempty := by
  let e := h.toGraphIso
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨(e.vertexEquiv ⟨v, hv⟩).1, (e.vertexEquiv ⟨v, hv⟩).2⟩,
    fun ⟨w, hw⟩ ↦ ⟨(e.vertexEquiv.symm ⟨w, hw⟩).1, (e.vertexEquiv.symm ⟨w, hw⟩).2⟩⟩

/-- Transport a labeled multigraph along vertex- and edge-label maps `f` and `g`. -/
def relabel (f : VLab → VLab') (g : ELab → ELab') (G : LabeledGraph VLab ELab V E) :
    LabeledGraph VLab' ELab' V E where
  graph := G.graph
  vLabel := f ∘ G.vLabel
  eLabel := g ∘ G.eLabel

@[simp] theorem relabel_graph (f : VLab → VLab') (g : ELab → ELab')
    (G : LabeledGraph VLab ELab V E) : (G.relabel f g).graph = G.graph := by rfl

@[simp] theorem relabel_vLabel (f : VLab → VLab') (g : ELab → ELab')
    (G : LabeledGraph VLab ELab V E) (v : V) : (G.relabel f g).vLabel v = f (G.vLabel v) := by rfl

@[simp] theorem relabel_eLabel (f : VLab → VLab') (g : ELab → ELab')
    (G : LabeledGraph VLab ELab V E) (e : E) : (G.relabel f g).eLabel e = g (G.eLabel e) := by rfl

@[simp] theorem relabel_id (G : LabeledGraph VLab ELab V E) : G.relabel id id = G := by rfl

@[simp] theorem relabel_comp {VLab'' ELab'' : Type*} (f' : VLab' → VLab'') (g' : ELab' → ELab'')
    (f : VLab → VLab') (g : ELab → ELab') (G : LabeledGraph VLab ELab V E) :
    (G.relabel f g).relabel f' g' = G.relabel (f' ∘ f) (g' ∘ g) := by rfl

@[simp] theorem isFinite_relabel_iff (f : VLab → VLab') (g : ELab → ELab')
    (G : LabeledGraph VLab ELab V E) : (G.relabel f g).IsFinite ↔ G.IsFinite := Iff.rfl

theorem IsIso.relabel (f : VLab → VLab') (g : ELab → ELab')
    {G : LabeledGraph VLab ELab V₁ E₁} {H : LabeledGraph VLab ELab V₂ E₂} (h : G.IsIso H) :
    (G.relabel f g).IsIso (H.relabel f g) :=
  let ⟨e, hv, he⟩ := h; ⟨e, fun v ↦ congrArg f (hv v), fun ed ↦ congrArg g (he ed)⟩

/-- Replace the vertex-labeling function while keeping the underlying graph and edge labels. -/
def relabelVertices (f : V → VLab) (G : LabeledGraph VLab ELab V E) :
    LabeledGraph VLab ELab V E where
  graph := G.graph
  vLabel := f
  eLabel := G.eLabel

@[simp] theorem relabelVertices_graph (f : V → VLab) (G : LabeledGraph VLab ELab V E) :
    (G.relabelVertices f).graph = G.graph := by rfl

@[simp] theorem relabelVertices_vLabel (f : V → VLab) (G : LabeledGraph VLab ELab V E) (v : V) :
    (G.relabelVertices f).vLabel v = f v := by rfl

@[simp] theorem relabelVertices_eLabel (f : V → VLab) (G : LabeledGraph VLab ELab V E) (e : E) :
    (G.relabelVertices f).eLabel e = G.eLabel e := by rfl

@[simp] theorem isFinite_relabelVertices_iff (f : V → VLab) (G : LabeledGraph VLab ELab V E) :
    (G.relabelVertices f).IsFinite ↔ G.IsFinite := Iff.rfl

end Core

section Sums

variable {VLab ELab V₁ E₁ V₂ E₂ V₃ E₃ V₄ E₄ : Type*}

/-- Disjoint sum of two labeled multigraphs on sum ambient types `(V₁ ⊕ V₂, E₁ ⊕ E₂)`. -/
def sumGraph (G₁ : LabeledGraph VLab ELab V₁ E₁) (G₂ : LabeledGraph VLab ELab V₂ E₂) :
    LabeledGraph VLab ELab (V₁ ⊕ V₂) (E₁ ⊕ E₂) where
  graph := PaperLib.Graph.sumGraph G₁.graph G₂.graph
  vLabel := Sum.elim G₁.vLabel G₂.vLabel
  eLabel := Sum.elim G₁.eLabel G₂.eLabel

@[simp] theorem sumGraph_graph (G₁ : LabeledGraph VLab ELab V₁ E₁)
    (G₂ : LabeledGraph VLab ELab V₂ E₂) :
    (G₁.sumGraph G₂).graph = PaperLib.Graph.sumGraph G₁.graph G₂.graph := by rfl

@[simp] theorem vLabel_sumGraph (G₁ : LabeledGraph VLab ELab V₁ E₁)
    (G₂ : LabeledGraph VLab ELab V₂ E₂) (v : V₁ ⊕ V₂) :
    (G₁.sumGraph G₂).vLabel v = Sum.elim G₁.vLabel G₂.vLabel v := by rfl

@[simp] theorem eLabel_sumGraph (G₁ : LabeledGraph VLab ELab V₁ E₁)
    (G₂ : LabeledGraph VLab ELab V₂ E₂) (e : E₁ ⊕ E₂) :
    (G₁.sumGraph G₂).eLabel e = Sum.elim G₁.eLabel G₂.eLabel e := by rfl

@[simp] theorem isFinite_sumGraph (G₁ : LabeledGraph VLab ELab V₁ E₁)
    (G₂ : LabeledGraph VLab ELab V₂ E₂) :
    (G₁.sumGraph G₂).IsFinite ↔ G₁.IsFinite ∧ G₂.IsFinite :=
  PaperLib.Graph.isFinite_sumGraph G₁.graph G₂.graph

theorem IsIso.sumGraph {G₁ : LabeledGraph VLab ELab V₁ E₁} {G₂ : LabeledGraph VLab ELab V₂ E₂}
    {H₁ : LabeledGraph VLab ELab V₃ E₃} {H₂ : LabeledGraph VLab ELab V₄ E₄}
    (h₁ : G₁.IsIso H₁) (h₂ : G₂.IsIso H₂) : (G₁.sumGraph G₂).IsIso (H₁.sumGraph H₂) := by
  rcases h₁ with ⟨f₁, hv₁, he₁⟩; rcases h₂ with ⟨f₂, hv₂, he₂⟩
  refine ⟨PaperLib.Graph.sumGraphIso f₁ f₂, ?_, ?_⟩
  · rintro ⟨x₁ | x₂, hx⟩
    · exact hv₁ ⟨x₁, by simpa using hx⟩
    · exact hv₂ ⟨x₂, by simpa using hx⟩
  · rintro ⟨e₁ | e₂, he⟩
    · exact he₁ ⟨e₁, by simpa using he⟩
    · exact he₂ ⟨e₂, by simpa using he⟩

theorem sumGraph_comm_isIso (G₁ : LabeledGraph VLab ELab V₁ E₁)
    (G₂ : LabeledGraph VLab ELab V₂ E₂) : (G₁.sumGraph G₂).IsIso (G₂.sumGraph G₁) :=
  ⟨PaperLib.Graph.sumGraphCommIso G₁.graph G₂.graph,
    by rintro ⟨_ | _, _⟩ <;> rfl, by rintro ⟨_ | _, _⟩ <;> rfl⟩

theorem sumGraph_assoc_isIso (G₁ : LabeledGraph VLab ELab V₁ E₁)
    (G₂ : LabeledGraph VLab ELab V₂ E₂) (G₃ : LabeledGraph VLab ELab V₃ E₃) :
    ((G₁.sumGraph G₂).sumGraph G₃).IsIso (G₁.sumGraph (G₂.sumGraph G₃)) :=
  ⟨PaperLib.Graph.sumGraphAssocIso G₁.graph G₂.graph G₃.graph,
    by rintro ⟨(_ | _) | _, _⟩ <;> rfl, by rintro ⟨(_ | _) | _, _⟩ <;> rfl⟩

theorem IsEmpty.sumGraph_left_isIso {E₀ : LabeledGraph VLab ELab V₁ E₁} (hE₀ : E₀.IsEmpty)
    (G : LabeledGraph VLab ELab V₂ E₂) : (E₀.sumGraph G).IsIso G := by
  refine ⟨PaperLib.Graph.sumGraphEmptyLeftIso hE₀.1 hE₀.2 G.graph, ?_, ?_⟩
  · rintro ⟨x₁ | x₂, hx⟩
    · exact False.elim (by simp [hE₀.1] at hx)
    · rfl
  · rintro ⟨e₁ | e₂, he⟩
    · exact False.elim (by simp [hE₀.2] at he)
    · rfl

theorem IsEmpty.sumGraph_right_isIso (G : LabeledGraph VLab ELab V₁ E₁)
    {E₀ : LabeledGraph VLab ELab V₂ E₂} (hE₀ : E₀.IsEmpty) : (G.sumGraph E₀).IsIso G :=
  isIso_trans (sumGraph_comm_isIso G E₀) (hE₀.sumGraph_left_isIso G)

theorem sumGraph_empty_left_isIso (s₀ : VLab) (g₀ : ELab)
    (G : LabeledGraph VLab ELab V₁ E₁) : ((empty s₀ g₀).sumGraph G).IsIso G :=
  (isEmpty_empty s₀ g₀).sumGraph_left_isIso G

theorem sumGraph_empty_right_isIso (G : LabeledGraph VLab ELab V₁ E₁)
    (s₀ : VLab) (g₀ : ELab) : (G.sumGraph (empty s₀ g₀)).IsIso G :=
  (isEmpty_empty s₀ g₀).sumGraph_right_isIso G

/-- Iterated disjoint sum of a list of labeled multigraphs on `(ℕ, ℕ)`, realized on
`(ℕ × ℕ, ℕ × ℕ)` with fallback labels `s₀, g₀` outside active indices. -/
def listSumGraph (gs : List (LabeledGraph VLab ELab ℕ ℕ)) (s₀ : VLab) (g₀ : ELab) :
    LabeledGraph VLab ELab (ℕ × ℕ) (ℕ × ℕ) where
  graph := PaperLib.Graph.listSumGraph (gs.map LabeledGraph.graph)
  vLabel p := if h : p.1 < gs.length then gs[p.1].vLabel p.2 else s₀
  eLabel e := if h : e.1 < gs.length then gs[e.1].eLabel e.2 else g₀

@[simp] theorem listSumGraph_graph (gs : List (LabeledGraph VLab ELab ℕ ℕ)) (s₀ : VLab)
    (g₀ : ELab) :
    (listSumGraph gs s₀ g₀).graph = PaperLib.Graph.listSumGraph (gs.map LabeledGraph.graph) := by
  rfl

@[simp] theorem vLabel_listSumGraph_of_lt {gs : List (LabeledGraph VLab ELab ℕ ℕ)}
    {s₀ : VLab} {g₀ : ELab} {p : ℕ × ℕ} (hp : p.1 < gs.length) :
    (listSumGraph gs s₀ g₀).vLabel p = gs[p.1].vLabel p.2 := by
  simp [listSumGraph, hp]

@[simp] theorem eLabel_listSumGraph_of_lt {gs : List (LabeledGraph VLab ELab ℕ ℕ)}
    {s₀ : VLab} {g₀ : ELab} {e : ℕ × ℕ} (he : e.1 < gs.length) :
    (listSumGraph gs s₀ g₀).eLabel e = gs[e.1].eLabel e.2 := by
  simp [listSumGraph, he]

theorem isFinite_listSumGraph (gs : List (LabeledGraph VLab ELab ℕ ℕ))
    (s₀ : VLab) (g₀ : ELab) : (listSumGraph gs s₀ g₀).IsFinite ↔ ∀ g ∈ gs, g.IsFinite := by
  simp only [IsFinite, listSumGraph_graph, PaperLib.Graph.isFinite_listSumGraph, List.mem_map]
  exact ⟨fun h g hg ↦ h g.graph ⟨g, hg, rfl⟩, fun h _ ⟨g, hg, heq⟩ ↦ heq ▸ h g hg⟩

theorem listSumGraph_nil_isEmpty (s₀ : VLab) (g₀ : ELab) :
    (listSumGraph ([] : List (LabeledGraph VLab ELab ℕ ℕ)) s₀ g₀).IsEmpty := by
  refine ⟨?_, ?_⟩ <;> ext ⟨i, x⟩ <;>
    simp [PaperLib.Graph.mem_vertexSet_listSumGraph, PaperLib.Graph.mem_edgeSet_listSumGraph]

theorem listSumGraph_relabel_fallback (gs : List (LabeledGraph VLab ELab ℕ ℕ))
    (s₀ s₁ : VLab) (g₀ g₁ : ELab) :
    (listSumGraph gs s₀ g₀).IsIso (listSumGraph gs s₁ g₁) := by
  let iso : (listSumGraph gs s₀ g₀).graph.Iso (listSumGraph gs s₁ g₁).graph :=
    { vertexEquiv :=
        { toFun := fun v ↦ ⟨v.1, v.2⟩, invFun := fun v ↦ ⟨v.1, v.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      edgeEquiv :=
        { toFun := fun e ↦ ⟨e.1, e.2⟩, invFun := fun e ↦ ⟨e.1, e.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      map_isLink_iff := fun _ _ _ ↦ Iff.rfl }
  refine ⟨iso, ?_, ?_⟩
  · rintro ⟨⟨i, v⟩, hv⟩
    have hi : i < gs.length := by
      simpa [listSumGraph_graph, PaperLib.Graph.mem_vertexSet_listSumGraph] using hv.1
    change (listSumGraph gs s₁ g₁).vLabel (i, v) = (listSumGraph gs s₀ g₀).vLabel (i, v)
    simp [listSumGraph, hi]
  · rintro ⟨⟨i, e⟩, he⟩
    have hi : i < gs.length := by
      simpa [listSumGraph_graph, PaperLib.Graph.mem_edgeSet_listSumGraph] using he.1
    change (listSumGraph gs s₁ g₁).eLabel (i, e) = (listSumGraph gs s₀ g₀).eLabel (i, e)
    simp [listSumGraph, hi]

theorem listSumGraph_singleton_isIso (G : LabeledGraph VLab ELab ℕ ℕ)
    (s₀ : VLab) (g₀ : ELab) : (listSumGraph [G] s₀ g₀).IsIso G := by
  let vEquiv : (listSumGraph [G] s₀ g₀).graph.vertexSet ≃ G.graph.vertexSet :=
    { toFun := fun p ↦ ⟨p.1.2, by
        have hp := (PaperLib.Graph.mem_vertexSet_listSumGraph [G.graph] p.1).mp p.2
        have h0 : p.1.1 = 0 := Nat.lt_one_iff.mp (by simpa using hp.1)
        simpa [h0] using hp.2⟩
      invFun := fun v ↦ ⟨(0, v.1), by
        simp [listSumGraph_graph, PaperLib.Graph.mem_vertexSet_listSumGraph, v.2]⟩
      left_inv := fun ⟨⟨i, v⟩, hp⟩ ↦ by
        have h0 : i = 0 := Nat.lt_one_iff.mp (by
          simpa [listSumGraph_graph, PaperLib.Graph.mem_vertexSet_listSumGraph] using hp.1)
        subst h0; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let eEquiv : (listSumGraph [G] s₀ g₀).graph.edgeSet ≃ G.graph.edgeSet :=
    { toFun := fun e ↦ ⟨e.1.2, by
        have he := (PaperLib.Graph.mem_edgeSet_listSumGraph [G.graph] e.1).mp e.2
        have h0 : e.1.1 = 0 := Nat.lt_one_iff.mp (by simpa using he.1)
        simpa [h0] using he.2⟩
      invFun := fun e ↦ ⟨(0, e.1), by
        simp [listSumGraph_graph, PaperLib.Graph.mem_edgeSet_listSumGraph, e.2]⟩
      left_inv := fun ⟨⟨i, e⟩, he⟩ ↦ by
        have h0 : i = 0 := Nat.lt_one_iff.mp (by
          simpa [listSumGraph_graph, PaperLib.Graph.mem_edgeSet_listSumGraph] using he.1)
        subst h0; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hv_coe : ∀ p, (vEquiv p).1 = p.1.2 := fun _ ↦ rfl
  have he_coe : ∀ e, (eEquiv e).1 = e.1.2 := fun _ ↦ rfl
  let iso : (listSumGraph [G] s₀ g₀).graph.Iso G.graph :=
    { vertexEquiv := vEquiv
      edgeEquiv := eEquiv
      map_isLink_iff := by
        rintro ⟨⟨ie, e⟩, he⟩ ⟨⟨ix, x⟩, hx⟩ ⟨⟨iy, y⟩, hy⟩
        have hie : ie = 0 := by
          simpa [listSumGraph_graph, PaperLib.Graph.mem_edgeSet_listSumGraph] using he.1
        have hix : ix = 0 := by
          simpa [listSumGraph_graph, PaperLib.Graph.mem_vertexSet_listSumGraph] using hx.1
        have hiy : iy = 0 := by
          simpa [listSumGraph_graph, PaperLib.Graph.mem_vertexSet_listSumGraph] using hy.1
        subst hie hix hiy; rw [he_coe, hv_coe, hv_coe]
        simp [listSumGraph_graph, PaperLib.Graph.isLink_listSumGraph] }
  refine ⟨iso, fun ⟨⟨i, v⟩, hv⟩ ↦ ?_, fun ⟨⟨i, e⟩, he⟩ ↦ ?_⟩
  · have hi : i = 0 := by
      simpa [listSumGraph_graph, PaperLib.Graph.mem_vertexSet_listSumGraph] using hv.1
    subst hi; rfl
  · have hi : i = 0 := by
      simpa [listSumGraph_graph, PaperLib.Graph.mem_edgeSet_listSumGraph] using he.1
    subst hi; rfl

theorem listSumGraph_cons_isIso (G : LabeledGraph VLab ELab ℕ ℕ)
    (gs : List (LabeledGraph VLab ELab ℕ ℕ)) (s₀ : VLab) (g₀ : ELab) :
    (listSumGraph (G :: gs) s₀ g₀).IsIso (G.sumGraph (listSumGraph gs s₀ g₀)) := by
  let vEquiv : (listSumGraph (G :: gs) s₀ g₀).graph.vertexSet ≃
      (G.sumGraph (listSumGraph gs s₀ g₀)).graph.vertexSet :=
    { toFun := fun p ↦ match p with
        | ⟨(0, v), hp⟩ => ⟨Sum.inl v, Or.inl ⟨v, by
            simpa [listSumGraph_graph, PaperLib.Graph.mem_vertexSet_listSumGraph] using hp, rfl⟩⟩
        | ⟨(i + 1, v), hp⟩ => ⟨Sum.inr (i, v), Or.inr ⟨(i, v), by
            simp only [listSumGraph_graph, PaperLib.Graph.mem_vertexSet_listSumGraph,
              List.length_map, List.length_cons, Nat.add_lt_add_iff_right] at hp ⊢
            simpa using hp, rfl⟩⟩
      invFun := fun q ↦ match q with
        | ⟨Sum.inl v, hq⟩ => ⟨(0, v), by
            rcases hq with ⟨_, hw, h⟩ | ⟨_, _, h⟩
            · cases h; simp [listSumGraph_graph, PaperLib.Graph.mem_vertexSet_listSumGraph, hw]
            · cases h⟩
        | ⟨Sum.inr (i, v), hq⟩ => ⟨(i + 1, v), by
            rcases hq with ⟨_, _, h⟩ | ⟨⟨_, _⟩, hw, h⟩
            · cases h
            · cases h
              simp only [listSumGraph_graph, PaperLib.Graph.mem_vertexSet_listSumGraph,
                List.length_map] at hw ⊢
              simpa using hw⟩
      left_inv := by rintro ⟨⟨_ | _, _⟩, _⟩ <;> rfl
      right_inv := by rintro ⟨_ | ⟨_, _⟩, _⟩ <;> rfl }
  let eEquiv : (listSumGraph (G :: gs) s₀ g₀).graph.edgeSet ≃
      (G.sumGraph (listSumGraph gs s₀ g₀)).graph.edgeSet :=
    { toFun := fun e ↦ match e with
        | ⟨(0, ed), he⟩ => ⟨Sum.inl ed, Or.inl ⟨ed, by
            simpa [listSumGraph_graph, PaperLib.Graph.mem_edgeSet_listSumGraph] using he, rfl⟩⟩
        | ⟨(i + 1, ed), he⟩ => ⟨Sum.inr (i, ed), Or.inr ⟨(i, ed), by
            simp only [listSumGraph_graph, PaperLib.Graph.mem_edgeSet_listSumGraph,
              List.length_map, List.length_cons, Nat.add_lt_add_iff_right] at he ⊢
            simpa using he, rfl⟩⟩
      invFun := fun q ↦ match q with
        | ⟨Sum.inl ed, hq⟩ => ⟨(0, ed), by
            rcases hq with ⟨_, hw, h⟩ | ⟨_, _, h⟩
            · cases h; simp [listSumGraph_graph, PaperLib.Graph.mem_edgeSet_listSumGraph, hw]
            · cases h⟩
        | ⟨Sum.inr (i, ed), hq⟩ => ⟨(i + 1, ed), by
            rcases hq with ⟨_, _, h⟩ | ⟨⟨_, _⟩, hw, h⟩
            · cases h
            · cases h
              simp only [listSumGraph_graph, PaperLib.Graph.mem_edgeSet_listSumGraph,
                List.length_map] at hw ⊢
              simpa using hw⟩
      left_inv := by rintro ⟨⟨_ | _, _⟩, _⟩ <;> rfl
      right_inv := by rintro ⟨_ | ⟨_, _⟩, _⟩ <;> rfl }
  have hv0 : ∀ v hv, (vEquiv ⟨(0, v), hv⟩).1 = Sum.inl v := fun _ _ ↦ rfl
  have hvS : ∀ i v hv, (vEquiv ⟨(i + 1, v), hv⟩).1 = Sum.inr (i, v) := fun _ _ _ ↦ rfl
  have he0 : ∀ e he, (eEquiv ⟨(0, e), he⟩).1 = Sum.inl e := fun _ _ ↦ rfl
  have heS : ∀ i e he, (eEquiv ⟨(i + 1, e), he⟩).1 = Sum.inr (i, e) := fun _ _ _ ↦ rfl
  let iso : (listSumGraph (G :: gs) s₀ g₀).graph.Iso
      (G.sumGraph (listSumGraph gs s₀ g₀)).graph :=
    { vertexEquiv := vEquiv
      edgeEquiv := eEquiv
      map_isLink_iff := by
        rintro ⟨⟨_ | ie, ed⟩, he⟩ ⟨⟨_ | ix, x⟩, hx⟩ ⟨⟨_ | iy, y⟩, hy⟩ <;>
          (first | rw [he0] | rw [heS]
           first | rw [hv0] | rw [hvS]
           first | rw [hv0] | rw [hvS]
           simp [listSumGraph_graph, PaperLib.Graph.isLink_sumGraph,
             PaperLib.Graph.isLink_listSumGraph]) }
  refine ⟨iso, ?_, ?_⟩
  · rintro ⟨⟨_ | i, v⟩, hv⟩
    · rfl
    · have hi : i < gs.length := by
        simpa [listSumGraph_graph, PaperLib.Graph.mem_vertexSet_listSumGraph] using hv.1
      change (listSumGraph gs s₀ g₀).vLabel (i, v) =
        (listSumGraph (G :: gs) s₀ g₀).vLabel (i + 1, v)
      simp [listSumGraph, hi]
  · rintro ⟨⟨_ | i, ed⟩, he⟩
    · rfl
    · have hi : i < gs.length := by
        simpa [listSumGraph_graph, PaperLib.Graph.mem_edgeSet_listSumGraph] using he.1
      change (listSumGraph gs s₀ g₀).eLabel (i, ed) =
        (listSumGraph (G :: gs) s₀ g₀).eLabel (i + 1, ed)
      simp [listSumGraph, hi]

theorem listSumGraph_append_isIso (gs₁ gs₂ : List (LabeledGraph VLab ELab ℕ ℕ))
    (s₀ : VLab) (g₀ : ELab) :
    (listSumGraph (gs₁ ++ gs₂) s₀ g₀).IsIso
      ((listSumGraph gs₁ s₀ g₀).sumGraph (listSumGraph gs₂ s₀ g₀)) := by
  induction gs₁ with
  | nil =>
    exact isIso_symm ((listSumGraph_nil_isEmpty s₀ g₀).sumGraph_left_isIso (listSumGraph gs₂ s₀ g₀))
  | cons G gs ih =>
    exact isIso_trans (listSumGraph_cons_isIso G (gs ++ gs₂) s₀ g₀)
      (isIso_trans ((isIso_refl G).sumGraph ih)
        (isIso_trans (isIso_symm (sumGraph_assoc_isIso G (listSumGraph gs s₀ g₀)
          (listSumGraph gs₂ s₀ g₀)))
          ((isIso_symm (listSumGraph_cons_isIso G gs s₀ g₀)).sumGraph
            (isIso_refl (listSumGraph gs₂ s₀ g₀)))))

theorem IsIso.listSumGraph {gs₁ gs₂ : List (LabeledGraph VLab ELab ℕ ℕ)}
    (h : List.Forall₂ LabeledGraph.IsIso gs₁ gs₂) (s₀ s₁ : VLab) (g₀ g₁ : ELab) :
    (listSumGraph gs₁ s₀ g₀).IsIso (listSumGraph gs₂ s₁ g₁) := by
  induction h with
  | nil => exact listSumGraph_relabel_fallback [] s₀ s₁ g₀ g₁
  | cons hG _ ih =>
    exact isIso_trans (listSumGraph_cons_isIso _ _ s₀ g₀)
      (isIso_trans (hG.sumGraph ih) (isIso_symm (listSumGraph_cons_isIso _ _ s₁ g₁)))

theorem listSumGraph_isIso_of_length_eq {gs₁ gs₂ : List (LabeledGraph VLab ELab ℕ ℕ)}
    (hlen : gs₁.length = gs₂.length)
    (h : ∀ i : Fin gs₁.length, gs₁[i].IsIso gs₂[i.cast hlen]) (s₀ s₁ : VLab) (g₀ g₁ : ELab) :
    (listSumGraph gs₁ s₀ g₀).IsIso (listSumGraph gs₂ s₁ g₁) :=
  IsIso.listSumGraph (List.forall₂_iff_get.mpr ⟨hlen, fun i hi₁ _ ↦ by simpa using h ⟨i, hi₁⟩⟩)
    s₀ s₁ g₀ g₁

end Sums

section NatEmbedding

variable {VLab ELab V E : Type*}

/-- Every finite `(VLab, ELab)`-labeled multigraph over arbitrary ambient types `(V, E)` is
isomorphic to a finite labeled multigraph over `(ℕ, ℕ)` when `VLab` and `ELab` are nonempty. -/
theorem IsFinite.exists_isIso_nat [Nonempty VLab] [Nonempty ELab]
    {G : LabeledGraph VLab ELab V E} (h : G.IsFinite) :
    ∃ H : LabeledGraph VLab ELab ℕ ℕ, H.IsFinite ∧ G.IsIso H := by
  classical
  obtain ⟨H₀, hH₀fin, ⟨iso⟩⟩ := PaperLib.Graph.IsFinite.exists_isIso_nat h
  let H : LabeledGraph VLab ELab ℕ ℕ :=
    { graph := H₀
      vLabel := fun n ↦ if hn : n ∈ V(H₀) then
        G.vLabel (iso.vertexEquiv.symm ⟨n, hn⟩).1 else Classical.arbitrary VLab
      eLabel := fun e ↦ if he : e ∈ E(H₀) then
        G.eLabel (iso.edgeEquiv.symm ⟨e, he⟩).1 else Classical.arbitrary ELab }
  exact ⟨H, hH₀fin, ⟨iso, fun v ↦ by simp [H, (iso.vertexEquiv v).2],
    fun ed ↦ by simp [H, (iso.edgeEquiv ed).2]⟩⟩

end NatEmbedding

end LabeledGraph

end PaperLib.GraphGrammar
