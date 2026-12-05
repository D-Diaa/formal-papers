/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Computability.FormalLanguage.GraphGrammar.LabeledGraph

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

/-!
# Gluing Operations and Graph Language Constructors

This module develops vertex-gluing and central-hub star-gluing operations on multigraphs
(`joinTwoGraph`, `starJoinGraphs`) together with isomorphism-closed operations on labeled and
unlabeled multigraph languages over `(ℕ, ℕ)` (`disjointSumLang`, `kleeneSumLang`,
`kleeneSumPosLang`, `underlyingLang`, `chainConcatUnderlying`, `starConcatUnderlying`,
`starConcatPosUnderlying`), as well as finite edge-list multigraph constructors.

## Main definitions

- `PaperLib.GraphGrammar.joinTwoGraph`, `PaperLib.GraphGrammar.starJoinGraphs`: bridge-edge
  gluing of two multigraphs and central-hub star gluing of a finite list of multigraphs.
- `PaperLib.GraphGrammar.disjointSumLang`, `PaperLib.GraphGrammar.kleeneSumLang`,
  `PaperLib.GraphGrammar.kleeneSumPosLang`, `PaperLib.GraphGrammar.underlyingLang`,
  `PaperLib.GraphGrammar.chainConcatUnderlying`, `PaperLib.GraphGrammar.starConcatUnderlying`,
  `PaperLib.GraphGrammar.starConcatPosUnderlying`: isomorphism-closed graph language operations.
- `PaperLib.GraphGrammar.ofEdgeList`, `PaperLib.GraphGrammar.pathTwoGraph`: finite multigraph
  constructors from explicit edge lists on `(ℕ, ℕ)`.

## Main results

- `PaperLib.GraphGrammar.listSumGraphIso`, `PaperLib.GraphGrammar.joinTwoGraphIso`,
  `PaperLib.GraphGrammar.starJoinGraphsIso`: isomorphism congruences for list sums, bridge-edge
  gluing, and central-hub star gluing.
- `PaperLib.GraphGrammar.underlyingLang_disjointSumLang`,
  `PaperLib.GraphGrammar.underlyingLang_kleeneSumLang`,
  `PaperLib.GraphGrammar.underlyingLang_kleeneSumPosLang`: commutation of the underlying-graph
  functor with disjoint sum and Kleene sums.

## References

- B. Courcelle and J. Engelfriet, *Graph Structure and Monadic Second-Order Logic*, Cambridge
  University Press, 2012. DOI: `10.1017/cbo9780511977619`.
- R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics 173, Springer, 2025.
  DOI: `10.1007/978-3-662-70107-2`.
- J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*,
  Addison-Wesley, Reading, MA, 1979. ISBN: `0-201-02988-X`.
- G. Rozenberg (ed.), *Handbook of Graph Grammars and Computing by Graph Transformation*, Vol. 1:
  Foundations, World Scientific, 1997.
-/

public section

open Set
open scoped Graph

namespace PaperLib.GraphGrammar

section Gluing

variable {V₁ E₁ V₂ E₂ V₃ E₃ V₄ E₄ : Type*}

/-- Isomorphism congruence for `PaperLib.Graph.listSumGraph` over aligned component
isomorphisms. -/
def listSumGraphIso {gs₁ gs₂ : List (Graph ℕ ℕ)} (hlen : gs₁.length = gs₂.length)
    (fs : ∀ i : Fin gs₁.length, gs₁[i].Iso gs₂[i.cast hlen]) :
    (PaperLib.Graph.listSumGraph gs₁).Iso (PaperLib.Graph.listSumGraph gs₂) :=
  let vEquiv : (PaperLib.Graph.listSumGraph gs₁).vertexSet ≃
      (PaperLib.Graph.listSumGraph gs₂).vertexSet :=
    { toFun := fun ⟨⟨i, v⟩, hv⟩ ↦
        let hv' := (PaperLib.Graph.mem_vertexSet_listSumGraph gs₁ (i, v)).mp hv
        let v' := (fs ⟨i, hv'.1⟩).vertexEquiv ⟨v, hv'.2⟩
        ⟨(i, v'.1), (PaperLib.Graph.mem_vertexSet_listSumGraph gs₂ (i, v'.1)).mpr
          ⟨Nat.lt_of_lt_of_eq hv'.1 hlen, v'.2⟩⟩
      invFun := fun ⟨⟨i, w⟩, hw⟩ ↦
        let hw' := (PaperLib.Graph.mem_vertexSet_listSumGraph gs₂ (i, w)).mp hw
        let hi₁ : i < gs₁.length := Nat.lt_of_lt_of_eq hw'.1 hlen.symm
        let w' := (fs ⟨i, hi₁⟩).vertexEquiv.symm ⟨w, hw'.2⟩
        ⟨(i, w'.1), (PaperLib.Graph.mem_vertexSet_listSumGraph gs₁ (i, w'.1)).mpr ⟨hi₁, w'.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
  let eEquiv : (PaperLib.Graph.listSumGraph gs₁).edgeSet ≃
      (PaperLib.Graph.listSumGraph gs₂).edgeSet :=
    { toFun := fun ⟨⟨i, e⟩, he⟩ ↦
        let he' := (PaperLib.Graph.mem_edgeSet_listSumGraph gs₁ (i, e)).mp he
        let e' := (fs ⟨i, he'.1⟩).edgeEquiv ⟨e, he'.2⟩
        ⟨(i, e'.1), (PaperLib.Graph.mem_edgeSet_listSumGraph gs₂ (i, e'.1)).mpr
          ⟨Nat.lt_of_lt_of_eq he'.1 hlen, e'.2⟩⟩
      invFun := fun ⟨⟨i, e⟩, he⟩ ↦
        let he' := (PaperLib.Graph.mem_edgeSet_listSumGraph gs₂ (i, e)).mp he
        let hi₁ : i < gs₁.length := Nat.lt_of_lt_of_eq he'.1 hlen.symm
        let e' := (fs ⟨i, hi₁⟩).edgeEquiv.symm ⟨e, he'.2⟩
        ⟨(i, e'.1), (PaperLib.Graph.mem_edgeSet_listSumGraph gs₁ (i, e'.1)).mpr ⟨hi₁, e'.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
  have hv_coe : ∀ i v hv, (vEquiv ⟨(i, v), hv⟩).1 =
      (i, ((fs ⟨i, ((PaperLib.Graph.mem_vertexSet_listSumGraph gs₁ (i, v)).mp hv).1⟩).vertexEquiv
        ⟨v, ((PaperLib.Graph.mem_vertexSet_listSumGraph gs₁ (i, v)).mp hv).2⟩).1) :=
    fun _ _ _ ↦ rfl
  have he_coe : ∀ i e he, (eEquiv ⟨(i, e), he⟩).1 =
      (i, ((fs ⟨i, ((PaperLib.Graph.mem_edgeSet_listSumGraph gs₁ (i, e)).mp he).1⟩).edgeEquiv
        ⟨e, ((PaperLib.Graph.mem_edgeSet_listSumGraph gs₁ (i, e)).mp he).2⟩).1) :=
    fun _ _ _ ↦ rfl
  { vertexEquiv := vEquiv
    edgeEquiv := eEquiv
    map_isLink_iff := by
      rintro ⟨⟨ie, ed⟩, hed⟩ ⟨⟨ix, x⟩, hx⟩ ⟨⟨iy, y⟩, hy⟩
      have hed' := (PaperLib.Graph.mem_edgeSet_listSumGraph gs₁ (ie, ed)).mp hed
      have hx' := (PaperLib.Graph.mem_vertexSet_listSumGraph gs₁ (ix, x)).mp hx
      have hy' := (PaperLib.Graph.mem_vertexSet_listSumGraph gs₁ (iy, y)).mp hy
      simp only [PaperLib.Graph.isLink_listSumGraph]
      rw [he_coe ie ed hed, hv_coe ix x hx, hv_coe iy y hy]
      dsimp
      constructor
      · rintro ⟨_, hix, hiy, hlink⟩
        change ix = ie at hix; change iy = ie at hiy; subst ix; subst iy
        exact ⟨hed'.1, rfl, rfl, ((fs ⟨ie, hed'.1⟩).map_isLink_iff ⟨ed, hed'.2⟩
          ⟨x, hx'.2⟩ ⟨y, hy'.2⟩).mp (by simpa using hlink)⟩
      · rintro ⟨hie₁, hix, hiy, hlink⟩
        change ix = ie at hix; change iy = ie at hiy; subst ix; subst iy
        exact ⟨Nat.lt_of_lt_of_eq hie₁ hlen, rfl, rfl, ((fs ⟨ie, hie₁⟩).map_isLink_iff
          ⟨ed, hed'.2⟩ ⟨x, hx'.2⟩ ⟨y, hy'.2⟩).mpr hlink⟩ }

@[simp] theorem listSumGraphIso_vertexEquiv {gs₁ gs₂ : List (Graph ℕ ℕ)}
    (hlen : gs₁.length = gs₂.length) (fs : ∀ i : Fin gs₁.length, gs₁[i].Iso gs₂[i.cast hlen])
    (i v : ℕ) (hv : (i, v) ∈ V(PaperLib.Graph.listSumGraph gs₁)) :
    ((listSumGraphIso hlen fs).vertexEquiv ⟨(i, v), hv⟩).1 =
      (i, ((fs ⟨i, ((PaperLib.Graph.mem_vertexSet_listSumGraph gs₁ (i, v)).mp hv).1⟩).vertexEquiv
        ⟨v, ((PaperLib.Graph.mem_vertexSet_listSumGraph gs₁ (i, v)).mp hv).2⟩).1) := by rfl

/-- Disjoint union of `G₁` and `G₂` augmented with one new bridge edge joining `v₁ ∈ V(G₁)` and
`v₂ ∈ V(G₂)`. -/
def joinTwoGraph (G₁ : Graph V₁ E₁) (v₁ : V₁) (G₂ : Graph V₂ E₂) (v₂ : V₂)
    (hv₁ : v₁ ∈ V(G₁)) (hv₂ : v₂ ∈ V(G₂)) : Graph (V₁ ⊕ V₂) (E₁ ⊕ E₂ ⊕ Unit) where
  vertexSet := Sum.inl '' V(G₁) ∪ Sum.inr '' V(G₂)
  edgeSet := Sum.inl '' E(G₁) ∪ (Sum.inr ∘ Sum.inl) '' E(G₂) ∪ {Sum.inr (Sum.inr ())}
  IsLink e x y :=
    (∃ e₁ x₁ y₁, e = Sum.inl e₁ ∧ x = Sum.inl x₁ ∧ y = Sum.inl y₁ ∧ G₁.IsLink e₁ x₁ y₁) ∨
    (∃ e₂ x₂ y₂, e = Sum.inr (Sum.inl e₂) ∧ x = Sum.inr x₂ ∧ y = Sum.inr y₂ ∧
      G₂.IsLink e₂ x₂ y₂) ∨
    (e = Sum.inr (Sum.inr ()) ∧
      ((x = Sum.inl v₁ ∧ y = Sum.inr v₂) ∨ (x = Sum.inr v₂ ∧ y = Sum.inl v₁)))
  isLink_symm _ _ := {
    symm := by
      rintro x y (⟨e₁, x₁, y₁, rfl, rfl, rfl, h⟩ | ⟨e₂, x₂, y₂, rfl, rfl, rfl, h⟩ | ⟨rfl, h⟩)
      · exact Or.inl ⟨e₁, y₁, x₁, rfl, rfl, rfl, h.symm⟩
      · exact Or.inr (Or.inl ⟨e₂, y₂, x₂, rfl, rfl, rfl, h.symm⟩)
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
        · exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) }
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w
      (⟨e₁, x₁, y₁, rfl, rfl, rfl, h₁⟩ | ⟨e₂, x₂, y₂, rfl, rfl, rfl, h₂⟩ | ⟨rfl, h⟩)
      (⟨e₁', v₁', w₁', heq, rfl, rfl, h₁'⟩ | ⟨e₂', v₂', w₂', heq, rfl, rfl, h₂'⟩ | ⟨heq, h'⟩) <;>
      cases heq
    · rcases h₁.left_eq_or_eq h₁' with rfl | rfl <;> simp
    · rcases h₂.left_eq_or_eq h₂' with rfl | rfl <;> simp
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := by
    constructor
    · rintro ((⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩) | heq)
      · obtain ⟨x₁, y₁, hxy⟩ := G₁.exists_isLink_of_mem_edgeSet he₁
        exact ⟨Sum.inl x₁, Sum.inl y₁, Or.inl ⟨e₁, x₁, y₁, rfl, rfl, rfl, hxy⟩⟩
      · obtain ⟨x₂, y₂, hxy⟩ := G₂.exists_isLink_of_mem_edgeSet he₂
        exact ⟨Sum.inr x₂, Sum.inr y₂, Or.inr (Or.inl ⟨e₂, x₂, y₂, rfl, rfl, rfl, hxy⟩)⟩
      · rw [Set.mem_singleton_iff] at heq; subst heq
        exact ⟨Sum.inl v₁, Sum.inr v₂, Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩
    · rintro ⟨x, y, ⟨e₁, x₁, y₁, rfl, rfl, rfl, h⟩ | ⟨e₂, x₂, y₂, rfl, rfl, rfl, h⟩ | ⟨rfl, _⟩⟩
      · exact Or.inl (Or.inl ⟨e₁, h.edge_mem, rfl⟩)
      · exact Or.inl (Or.inr ⟨e₂, h.edge_mem, rfl⟩)
      · exact Or.inr rfl
  left_mem_of_isLink := by
    rintro e x y (⟨e₁, x₁, y₁, rfl, rfl, rfl, h⟩ | ⟨e₂, x₂, y₂, rfl, rfl, rfl, h⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨x₁, h.left_mem, rfl⟩
    · exact Or.inr ⟨x₂, h.left_mem, rfl⟩
    · exact Or.inl ⟨v₁, hv₁, rfl⟩
    · exact Or.inr ⟨v₂, hv₂, rfl⟩

@[simp] theorem vertexSet_joinTwoGraph (G₁ : Graph V₁ E₁) (v₁ : V₁) (G₂ : Graph V₂ E₂) (v₂ : V₂)
    (hv₁ : v₁ ∈ V(G₁)) (hv₂ : v₂ ∈ V(G₂)) :
    V(joinTwoGraph G₁ v₁ G₂ v₂ hv₁ hv₂) = Sum.inl '' V(G₁) ∪ Sum.inr '' V(G₂) := by rfl

@[simp] theorem edgeSet_joinTwoGraph (G₁ : Graph V₁ E₁) (v₁ : V₁) (G₂ : Graph V₂ E₂) (v₂ : V₂)
    (hv₁ : v₁ ∈ V(G₁)) (hv₂ : v₂ ∈ V(G₂)) :
    E(joinTwoGraph G₁ v₁ G₂ v₂ hv₁ hv₂) =
      Sum.inl '' E(G₁) ∪ (Sum.inr ∘ Sum.inl) '' E(G₂) ∪ {Sum.inr (Sum.inr ())} := by rfl

theorem isLink_joinTwoGraph (G₁ : Graph V₁ E₁) (v₁ : V₁) (G₂ : Graph V₂ E₂) (v₂ : V₂)
    (hv₁ : v₁ ∈ V(G₁)) (hv₂ : v₂ ∈ V(G₂)) (e : E₁ ⊕ E₂ ⊕ Unit) (x y : V₁ ⊕ V₂) :
    (joinTwoGraph G₁ v₁ G₂ v₂ hv₁ hv₂).IsLink e x y ↔
      (∃ e₁ x₁ y₁, e = Sum.inl e₁ ∧ x = Sum.inl x₁ ∧ y = Sum.inl y₁ ∧ G₁.IsLink e₁ x₁ y₁) ∨
      (∃ e₂ x₂ y₂, e = Sum.inr (Sum.inl e₂) ∧ x = Sum.inr x₂ ∧ y = Sum.inr y₂ ∧
        G₂.IsLink e₂ x₂ y₂) ∨
      (e = Sum.inr (Sum.inr ()) ∧
        ((x = Sum.inl v₁ ∧ y = Sum.inr v₂) ∨ (x = Sum.inr v₂ ∧ y = Sum.inl v₁))) := Iff.rfl

@[simp] theorem isFinite_joinTwoGraph (G₁ : Graph V₁ E₁) (v₁ : V₁) (G₂ : Graph V₂ E₂) (v₂ : V₂)
    (hv₁ : v₁ ∈ V(G₁)) (hv₂ : v₂ ∈ V(G₂)) :
    PaperLib.Graph.IsFinite (joinTwoGraph G₁ v₁ G₂ v₂ hv₁ hv₂) ↔
      PaperLib.Graph.IsFinite G₁ ∧ PaperLib.Graph.IsFinite G₂ := by
  have hinj2 : Function.Injective (Sum.inr ∘ Sum.inl : E₂ → E₁ ⊕ E₂ ⊕ Unit) :=
    Sum.inr_injective.comp Sum.inl_injective
  simp only [PaperLib.Graph.isFinite_def, vertexSet_joinTwoGraph, edgeSet_joinTwoGraph,
    Set.finite_union, Set.finite_singleton, and_true,
    Set.finite_image_iff Sum.inl_injective.injOn,
    Set.finite_image_iff Sum.inr_injective.injOn, Set.finite_image_iff hinj2.injOn]
  tauto

/-- Edge-set equivalence for `joinTwoGraphIso`. -/
def joinTwoEdgeEquiv {S₁ : Set E₁} {S₂ : Set E₂} {T₁ : Set E₃} {T₂ : Set E₄}
    {U₁ : Set (E₁ ⊕ E₂ ⊕ Unit)} {U₂ : Set (E₃ ⊕ E₄ ⊕ Unit)}
    (hU₁ : U₁ = Sum.inl '' S₁ ∪ (Sum.inr ∘ Sum.inl) '' S₂ ∪ {Sum.inr (Sum.inr ())})
    (hU₂ : U₂ = Sum.inl '' T₁ ∪ (Sum.inr ∘ Sum.inl) '' T₂ ∪ {Sum.inr (Sum.inr ())})
    (f₁ : S₁ ≃ T₁) (f₂ : S₂ ≃ T₂) : U₁ ≃ U₂ where
  toFun e := match e with
    | ⟨Sum.inl e₁, he⟩ => ⟨Sum.inl (f₁ ⟨e₁, by rw [hU₁] at he; simpa using he⟩).1,
        by rw [hU₂]; exact Or.inl (Or.inl ⟨_, (f₁ ⟨e₁, by rw [hU₁] at he; simpa using he⟩).2, rfl⟩)⟩
    | ⟨Sum.inr (Sum.inl e₂), he⟩ =>
        ⟨Sum.inr (Sum.inl (f₂ ⟨e₂, by rw [hU₁] at he; simpa using he⟩).1),
          by rw [hU₂]
             exact Or.inl (Or.inr ⟨_, (f₂ ⟨e₂, by rw [hU₁] at he; simpa using he⟩).2, rfl⟩)⟩
    | ⟨Sum.inr (Sum.inr ()), _⟩ => ⟨Sum.inr (Sum.inr ()), by rw [hU₂]; exact Or.inr rfl⟩
  invFun e := match e with
    | ⟨Sum.inl e₃, he⟩ =>
        ⟨Sum.inl (f₁.symm ⟨e₃, by rw [hU₂] at he; simpa using he⟩).1,
          by rw [hU₁]
             exact Or.inl (Or.inl ⟨_, (f₁.symm ⟨e₃, by rw [hU₂] at he; simpa using he⟩).2, rfl⟩)⟩
    | ⟨Sum.inr (Sum.inl e₄), he⟩ =>
        ⟨Sum.inr (Sum.inl (f₂.symm ⟨e₄, by rw [hU₂] at he; simpa using he⟩).1),
          by rw [hU₁]
             exact Or.inl (Or.inr ⟨_, (f₂.symm ⟨e₄, by rw [hU₂] at he; simpa using he⟩).2, rfl⟩)⟩
    | ⟨Sum.inr (Sum.inr ()), _⟩ => ⟨Sum.inr (Sum.inr ()), by rw [hU₁]; exact Or.inr rfl⟩
  left_inv := by rintro ⟨e₁ | (e₂ | ⟨⟩), he⟩ <;> simp
  right_inv := by rintro ⟨e₃ | (e₄ | ⟨⟩), he⟩ <;> simp

@[simp] theorem joinTwoEdgeEquiv_inl {S₁ : Set E₁} {S₂ : Set E₂} {T₁ : Set E₃} {T₂ : Set E₄}
    {U₁ : Set (E₁ ⊕ E₂ ⊕ Unit)} {U₂ : Set (E₃ ⊕ E₄ ⊕ Unit)}
    (hU₁ : U₁ = Sum.inl '' S₁ ∪ (Sum.inr ∘ Sum.inl) '' S₂ ∪ {Sum.inr (Sum.inr ())})
    (hU₂ : U₂ = Sum.inl '' T₁ ∪ (Sum.inr ∘ Sum.inl) '' T₂ ∪ {Sum.inr (Sum.inr ())})
    (f₁ : S₁ ≃ T₁) (f₂ : S₂ ≃ T₂) (e₁ : E₁) (he : Sum.inl e₁ ∈ U₁) :
    (joinTwoEdgeEquiv hU₁ hU₂ f₁ f₂ ⟨Sum.inl e₁, he⟩).1 =
      Sum.inl (f₁ ⟨e₁, by rw [hU₁] at he; simpa using he⟩).1 := by rfl

@[simp] theorem joinTwoEdgeEquiv_inr_inl {S₁ : Set E₁} {S₂ : Set E₂} {T₁ : Set E₃} {T₂ : Set E₄}
    {U₁ : Set (E₁ ⊕ E₂ ⊕ Unit)} {U₂ : Set (E₃ ⊕ E₄ ⊕ Unit)}
    (hU₁ : U₁ = Sum.inl '' S₁ ∪ (Sum.inr ∘ Sum.inl) '' S₂ ∪ {Sum.inr (Sum.inr ())})
    (hU₂ : U₂ = Sum.inl '' T₁ ∪ (Sum.inr ∘ Sum.inl) '' T₂ ∪ {Sum.inr (Sum.inr ())})
    (f₁ : S₁ ≃ T₁) (f₂ : S₂ ≃ T₂) (e₂ : E₂) (he : Sum.inr (Sum.inl e₂) ∈ U₁) :
    (joinTwoEdgeEquiv hU₁ hU₂ f₁ f₂ ⟨Sum.inr (Sum.inl e₂), he⟩).1 =
      Sum.inr (Sum.inl (f₂ ⟨e₂, by rw [hU₁] at he; simpa using he⟩).1) := by rfl

@[simp] theorem joinTwoEdgeEquiv_bridge {S₁ : Set E₁} {S₂ : Set E₂} {T₁ : Set E₃} {T₂ : Set E₄}
    {U₁ : Set (E₁ ⊕ E₂ ⊕ Unit)} {U₂ : Set (E₃ ⊕ E₄ ⊕ Unit)}
    (hU₁ : U₁ = Sum.inl '' S₁ ∪ (Sum.inr ∘ Sum.inl) '' S₂ ∪ {Sum.inr (Sum.inr ())})
    (hU₂ : U₂ = Sum.inl '' T₁ ∪ (Sum.inr ∘ Sum.inl) '' T₂ ∪ {Sum.inr (Sum.inr ())})
    (f₁ : S₁ ≃ T₁) (f₂ : S₂ ≃ T₂) (he : Sum.inr (Sum.inr ()) ∈ U₁) :
    (joinTwoEdgeEquiv hU₁ hU₂ f₁ f₂ ⟨Sum.inr (Sum.inr ()), he⟩).1 = Sum.inr (Sum.inr ()) := by
  rfl

/-- Isomorphism congruence for `joinTwoGraph` when basepoints match along the component
isomorphisms. -/
def joinTwoGraphIso {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂} {H₁ : Graph V₃ E₃} {H₂ : Graph V₄ E₄}
    {v₁ : V₁} {v₂ : V₂} {hv₁ : v₁ ∈ V(G₁)} {hv₂ : v₂ ∈ V(G₂)}
    {w₁ : V₃} {w₂ : V₄} {hw₁ : w₁ ∈ V(H₁)} {hw₂ : w₂ ∈ V(H₂)}
    (f₁ : G₁.Iso H₁) (f₂ : G₂.Iso H₂)
    (hvw₁ : (f₁.vertexEquiv ⟨v₁, hv₁⟩).1 = w₁) (hvw₂ : (f₂.vertexEquiv ⟨v₂, hv₂⟩).1 = w₂) :
    (joinTwoGraph G₁ v₁ G₂ v₂ hv₁ hv₂).Iso (joinTwoGraph H₁ w₁ H₂ w₂ hw₁ hw₂) :=
  let vEquiv := PaperLib.Graph.sumUnionEquiv (vertexSet_joinTwoGraph G₁ v₁ G₂ v₂ hv₁ hv₂)
    (vertexSet_joinTwoGraph H₁ w₁ H₂ w₂ hw₁ hw₂) f₁.vertexEquiv f₂.vertexEquiv
  let eEquiv := joinTwoEdgeEquiv (edgeSet_joinTwoGraph G₁ v₁ G₂ v₂ hv₁ hv₂)
    (edgeSet_joinTwoGraph H₁ w₁ H₂ w₂ hw₁ hw₂) f₁.edgeEquiv f₂.edgeEquiv
  have hvl : ∀ x hx, (vEquiv ⟨Sum.inl x, hx⟩).1 =
      Sum.inl (f₁.vertexEquiv ⟨x, by simpa using hx⟩).1 := fun _ _ ↦
    PaperLib.Graph.sumUnionEquiv_inl _ _ _ _ _ _
  have hvr : ∀ x hx, (vEquiv ⟨Sum.inr x, hx⟩).1 =
      Sum.inr (f₂.vertexEquiv ⟨x, by simpa using hx⟩).1 := fun _ _ ↦
    PaperLib.Graph.sumUnionEquiv_inr _ _ _ _ _ _
  have hel : ∀ e he, (eEquiv ⟨Sum.inl e, he⟩).1 =
      Sum.inl (f₁.edgeEquiv ⟨e, by simpa using he⟩).1 := fun _ _ ↦ rfl
  have herl : ∀ e he, (eEquiv ⟨Sum.inr (Sum.inl e), he⟩).1 =
      Sum.inr (Sum.inl (f₂.edgeEquiv ⟨e, by simpa using he⟩).1) := fun _ _ ↦ rfl
  have herb : ∀ he, (eEquiv ⟨Sum.inr (Sum.inr ()), he⟩).1 = Sum.inr (Sum.inr ()) := fun _ ↦ rfl
  have h1eq : ∀ x (hx : x ∈ V(G₁)), (f₁.vertexEquiv ⟨x, hx⟩).1 = w₁ ↔ x = v₁ := fun x hx ↦ by
    rw [← hvw₁, ← Subtype.ext_iff, Equiv.apply_eq_iff_eq, Subtype.ext_iff]
  have h2eq : ∀ x (hx : x ∈ V(G₂)), (f₂.vertexEquiv ⟨x, hx⟩).1 = w₂ ↔ x = v₂ := fun x hx ↦ by
    rw [← hvw₂, ← Subtype.ext_iff, Equiv.apply_eq_iff_eq, Subtype.ext_iff]
  { vertexEquiv := vEquiv
    edgeEquiv := eEquiv
    map_isLink_iff := by
      rintro ⟨e₁ | (e₂ | u), he⟩ ⟨x₁ | x₂, hx⟩ ⟨y₁ | y₂, hy⟩
      all_goals
        try cases u
        simp only [isLink_joinTwoGraph]
        try rw [hel]
        try rw [herl]
        try rw [herb]
        try rw [hvl]
        try rw [hvr]
        try rw [hvl]
        try rw [hvr]
        simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, and_false,
          exists_false, or_false, false_or, exists_and_left, exists_eq_left']
      · exact f₁.map_isLink_iff _ _ _
      · exact f₂.map_isLink_iff _ _ _
      · simp [h1eq, h2eq]
      · simp [h1eq, h2eq] }

/-- Star gluing of a list `gs` of multigraphs on `(ℕ, ℕ)` by adding a new center `Sum.inr ()`
linked to each chosen vertex `vs i ∈ V(gs[i])`. -/
def starJoinGraphs (gs : List (Graph ℕ ℕ)) (vs : Fin gs.length → ℕ)
    (hvs : ∀ i, vs i ∈ V(gs[i])) : Graph ((ℕ × ℕ) ⊕ Unit) ((ℕ × ℕ) ⊕ Fin gs.length) where
  vertexSet := Sum.inl '' V(PaperLib.Graph.listSumGraph gs) ∪ {Sum.inr ()}
  edgeSet := Sum.inl '' E(PaperLib.Graph.listSumGraph gs) ∪ Set.range Sum.inr
  IsLink e x y :=
    (∃ e' x' y', e = Sum.inl e' ∧ x = Sum.inl x' ∧ y = Sum.inl y' ∧
      (PaperLib.Graph.listSumGraph gs).IsLink e' x' y') ∨
    (∃ i : Fin gs.length, e = Sum.inr i ∧
      ((x = Sum.inr () ∧ y = Sum.inl (i.1, vs i)) ∨
        (x = Sum.inl (i.1, vs i) ∧ y = Sum.inr ())))
  isLink_symm _ _ := {
    symm := by
      rintro x y (⟨e', x', y', rfl, rfl, rfl, h⟩ | ⟨i, rfl, h⟩)
      · exact Or.inl ⟨e', y', x', rfl, rfl, rfl, h.symm⟩
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨i, rfl, Or.inr ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨i, rfl, Or.inl ⟨rfl, rfl⟩⟩ }
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨e', x', y', rfl, rfl, rfl, h₁⟩ | ⟨i, rfl, h₁⟩)
      (⟨e'', v', w', heq, rfl, rfl, h₂⟩ | ⟨j, heq, h₂⟩) <;> cases heq
    · rcases h₁.left_eq_or_eq h₂ with rfl | rfl <;> simp
    · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := by
    constructor
    · rintro (⟨e', he', rfl⟩ | ⟨i, rfl⟩)
      · obtain ⟨x', y', hxy⟩ := (PaperLib.Graph.listSumGraph gs).exists_isLink_of_mem_edgeSet he'
        exact ⟨Sum.inl x', Sum.inl y', Or.inl ⟨e', x', y', rfl, rfl, rfl, hxy⟩⟩
      · exact ⟨Sum.inr (), Sum.inl (i.1, vs i), Or.inr ⟨i, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    · rintro ⟨x, y, ⟨e', x', y', rfl, rfl, rfl, h⟩ | ⟨i, rfl, _⟩⟩
      · exact Or.inl ⟨e', h.edge_mem, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
  left_mem_of_isLink := by
    rintro e x y (⟨e', x', y', rfl, rfl, rfl, h⟩ | ⟨i, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨x', h.left_mem, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨(i.1, vs i),
        (PaperLib.Graph.mem_vertexSet_listSumGraph gs (i.1, vs i)).mpr ⟨i.2, hvs i⟩, rfl⟩

@[simp] theorem vertexSet_starJoinGraphs (gs : List (Graph ℕ ℕ)) (vs : Fin gs.length → ℕ)
    (hvs : ∀ i, vs i ∈ V(gs[i])) :
    V(starJoinGraphs gs vs hvs) = Sum.inl '' V(PaperLib.Graph.listSumGraph gs) ∪ {Sum.inr ()} := by
  rfl

@[simp] theorem edgeSet_starJoinGraphs (gs : List (Graph ℕ ℕ)) (vs : Fin gs.length → ℕ)
    (hvs : ∀ i, vs i ∈ V(gs[i])) :
    E(starJoinGraphs gs vs hvs) =
      Sum.inl '' E(PaperLib.Graph.listSumGraph gs) ∪ Set.range Sum.inr := by
  rfl

theorem isLink_starJoinGraphs (gs : List (Graph ℕ ℕ)) (vs : Fin gs.length → ℕ)
    (hvs : ∀ i, vs i ∈ V(gs[i])) (e : (ℕ × ℕ) ⊕ Fin gs.length) (x y : (ℕ × ℕ) ⊕ Unit) :
    (starJoinGraphs gs vs hvs).IsLink e x y ↔
      (∃ e' x' y', e = Sum.inl e' ∧ x = Sum.inl x' ∧ y = Sum.inl y' ∧
        (PaperLib.Graph.listSumGraph gs).IsLink e' x' y') ∨
      (∃ i : Fin gs.length, e = Sum.inr i ∧
        ((x = Sum.inr () ∧ y = Sum.inl (i.1, vs i)) ∨
          (x = Sum.inl (i.1, vs i) ∧ y = Sum.inr ()))) := Iff.rfl

theorem isFinite_starJoinGraphs (gs : List (Graph ℕ ℕ)) (vs : Fin gs.length → ℕ)
    (hvs : ∀ i, vs i ∈ V(gs[i])) :
    PaperLib.Graph.IsFinite (starJoinGraphs gs vs hvs) ↔ ∀ g ∈ gs, PaperLib.Graph.IsFinite g := by
  have hfin : PaperLib.Graph.IsFinite (starJoinGraphs gs vs hvs) ↔
      PaperLib.Graph.IsFinite (PaperLib.Graph.listSumGraph gs) := by
    simp only [PaperLib.Graph.isFinite_def, vertexSet_starJoinGraphs, edgeSet_starJoinGraphs,
      Set.finite_union, Set.finite_singleton, and_true, Set.finite_range,
      Set.finite_image_iff Sum.inl_injective.injOn]
  exact hfin.trans (PaperLib.Graph.isFinite_listSumGraph gs)

/-- Isomorphism congruence for `starJoinGraphs` over aligned component isomorphisms. -/
def starJoinGraphsIso {gs₁ gs₂ : List (Graph ℕ ℕ)}
    {vs₁ : Fin gs₁.length → ℕ} {hvs₁ : ∀ i, vs₁ i ∈ V(gs₁[i])}
    {vs₂ : Fin gs₂.length → ℕ} {hvs₂ : ∀ i, vs₂ i ∈ V(gs₂[i])}
    (hlen : gs₁.length = gs₂.length)
    (fs : ∀ i : Fin gs₁.length, gs₁[i].Iso gs₂[i.cast hlen])
    (hvs : ∀ i : Fin gs₁.length, ((fs i).vertexEquiv ⟨vs₁ i, hvs₁ i⟩).1 = vs₂ (i.cast hlen)) :
    (starJoinGraphs gs₁ vs₁ hvs₁).Iso (starJoinGraphs gs₂ vs₂ hvs₂) :=
  let listIso := listSumGraphIso hlen fs
  let vEquiv : (starJoinGraphs gs₁ vs₁ hvs₁).vertexSet ≃
      (starJoinGraphs gs₂ vs₂ hvs₂).vertexSet :=
    { toFun := fun v ↦ match v with
        | ⟨Sum.inl p, hp⟩ => ⟨Sum.inl (listIso.vertexEquiv ⟨p, by simpa using hp⟩).1,
            Or.inl ⟨_, (listIso.vertexEquiv ⟨p, by simpa using hp⟩).2, rfl⟩⟩
        | ⟨Sum.inr (), _⟩ => ⟨Sum.inr (), Or.inr rfl⟩
      invFun := fun v ↦ match v with
        | ⟨Sum.inl p, hp⟩ => ⟨Sum.inl (listIso.vertexEquiv.symm ⟨p, by simpa using hp⟩).1,
            Or.inl ⟨_, (listIso.vertexEquiv.symm ⟨p, by simpa using hp⟩).2, rfl⟩⟩
        | ⟨Sum.inr (), _⟩ => ⟨Sum.inr (), Or.inr rfl⟩
      left_inv := by rintro ⟨p | ⟨⟩, hp⟩ <;> simp
      right_inv := by rintro ⟨p | ⟨⟩, hp⟩ <;> simp }
  let eEquiv : (starJoinGraphs gs₁ vs₁ hvs₁).edgeSet ≃
      (starJoinGraphs gs₂ vs₂ hvs₂).edgeSet :=
    { toFun := fun e ↦ match e with
        | ⟨Sum.inl ed, hed⟩ => ⟨Sum.inl (listIso.edgeEquiv ⟨ed, by simpa using hed⟩).1,
            Or.inl ⟨_, (listIso.edgeEquiv ⟨ed, by simpa using hed⟩).2, rfl⟩⟩
        | ⟨Sum.inr i, _⟩ => ⟨Sum.inr (i.cast hlen), Or.inr ⟨i.cast hlen, rfl⟩⟩
      invFun := fun e ↦ match e with
        | ⟨Sum.inl ed, hed⟩ => ⟨Sum.inl (listIso.edgeEquiv.symm ⟨ed, by simpa using hed⟩).1,
            Or.inl ⟨_, (listIso.edgeEquiv.symm ⟨ed, by simpa using hed⟩).2, rfl⟩⟩
        | ⟨Sum.inr j, _⟩ => ⟨Sum.inr (j.cast hlen.symm), Or.inr ⟨j.cast hlen.symm, rfl⟩⟩
      left_inv := by rintro ⟨ed | i, hed⟩ <;> simp
      right_inv := by rintro ⟨ed | j, hed⟩ <;> simp }
  have hvl : ∀ p hp, (vEquiv ⟨Sum.inl p, hp⟩).1 =
      Sum.inl (listIso.vertexEquiv ⟨p, by simpa using hp⟩).1 := fun _ _ ↦ rfl
  have hvr : ∀ u hu, (vEquiv ⟨Sum.inr u, hu⟩).1 = Sum.inr () := fun u _ ↦ by cases u; rfl
  have hel : ∀ ed hed, (eEquiv ⟨Sum.inl ed, hed⟩).1 =
      Sum.inl (listIso.edgeEquiv ⟨ed, by simpa using hed⟩).1 := fun _ _ ↦ rfl
  have her : ∀ i hi, (eEquiv ⟨Sum.inr i, hi⟩).1 = Sum.inr (i.cast hlen) := fun _ _ ↦ rfl
  have hmatch : ∀ (i : Fin gs₁.length) (p : ℕ × ℕ) (hp : p ∈ V(PaperLib.Graph.listSumGraph gs₁)),
      (listIso.vertexEquiv ⟨p, hp⟩).1 = (i.1, vs₂ (i.cast hlen)) ↔ p = (i.1, vs₁ i) := by
    intro i ⟨k, v⟩ hp
    have hp' := (PaperLib.Graph.mem_vertexSet_listSumGraph gs₁ (k, v)).mp hp
    change ((listSumGraphIso hlen fs).vertexEquiv ⟨(k, v), hp⟩).1 = _ ↔ _
    rw [listSumGraphIso_vertexEquiv]
    constructor
    · intro heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hk, hv₂⟩
      change k = i.1 at hk; cases hk
      have h1 : (fs i).vertexEquiv ⟨v, hp'.2⟩ = (fs i).vertexEquiv ⟨vs₁ i, hvs₁ i⟩ :=
        Subtype.ext (hv₂.trans (hvs i).symm)
      exact Prod.ext rfl (congrArg Subtype.val ((fs i).vertexEquiv.injective h1))
    · intro heq; cases heq; simp [hvs i]
  { vertexEquiv := vEquiv
    edgeEquiv := eEquiv
    map_isLink_iff := by
      rintro ⟨ed | i, hed⟩ ⟨p | u, hp⟩ ⟨q | v, hq⟩
      · simp only [isLink_starJoinGraphs]; rw [hel, hvl, hvl]
        simp [listIso.map_isLink_iff ⟨ed, by simpa using hed⟩
          ⟨p, by simpa using hp⟩ ⟨q, by simpa using hq⟩]
      · cases v; simp only [isLink_starJoinGraphs]; rw [hel, hvl, hvr]; simp
      · cases u; simp only [isLink_starJoinGraphs]; rw [hel, hvr, hvl]; simp
      · cases u; cases v; simp only [isLink_starJoinGraphs]; rw [hel, hvr]; simp
      · simp only [isLink_starJoinGraphs]; rw [her, hvl, hvl]; simp
      · cases v; simp only [isLink_starJoinGraphs]; rw [her, hvl, hvr]
        simp [hmatch i p (by simpa using hp)]
      · cases u; simp only [isLink_starJoinGraphs]; rw [her, hvr, hvl]
        simp [hmatch i q (by simpa using hq)]
      · cases u; cases v; simp only [isLink_starJoinGraphs]; rw [her, hvr]; simp }

end Gluing

section Languages

variable {VLab ELab : Type*}

/-- Disjoint sum `L₁ ⊕ L₂` of labeled multigraph languages over `(ℕ, ℕ)`. -/
def disjointSumLang (L₁ L₂ : Set (LabeledGraph VLab ELab ℕ ℕ)) :
    Set (LabeledGraph VLab ELab ℕ ℕ) :=
  { G | ∃ G₁ ∈ L₁, ∃ G₂ ∈ L₂, (G₁.sumGraph G₂).IsIso G }

/-- Kleene sum `L^⊕` of a labeled multigraph language over `(ℕ, ℕ)`. -/
def kleeneSumLang (L : Set (LabeledGraph VLab ELab ℕ ℕ)) :
    Set (LabeledGraph VLab ELab ℕ ℕ) :=
  { G | ∃ gs : List (LabeledGraph VLab ELab ℕ ℕ), (∀ g ∈ gs, g ∈ L) ∧
      (LabeledGraph.listSumGraph gs (G.vLabel 0) (G.eLabel 0)).IsIso G }

/-- Positive Kleene sum `L^{⊕+}` of a labeled multigraph language over `(ℕ, ℕ)`. -/
def kleeneSumPosLang (L : Set (LabeledGraph VLab ELab ℕ ℕ)) :
    Set (LabeledGraph VLab ELab ℕ ℕ) :=
  { G | ∃ gs : List (LabeledGraph VLab ELab ℕ ℕ), gs ≠ [] ∧ (∀ g ∈ gs, g ∈ L) ∧
      (LabeledGraph.listSumGraph gs (G.vLabel 0) (G.eLabel 0)).IsIso G }

/-- Underlying unlabeled multigraph language `U(L)` of a labeled multigraph language `L`. -/
def underlyingLang (L : Set (LabeledGraph VLab ELab ℕ ℕ)) : Set (Graph ℕ ℕ) :=
  { G | ∃ H ∈ L, Nonempty (H.graph.Iso G) }

/-- Chain concatenation `U₁ ⊙ U₂` of unlabeled multigraph languages over `(ℕ, ℕ)`. -/
def chainConcatUnderlying (L₁ L₂ : Set (Graph ℕ ℕ)) : Set (Graph ℕ ℕ) :=
  { G | ∃ G₁ ∈ L₁, ∃ G₂ ∈ L₂, ∃ v₁ v₂, ∃ (hv₁ : v₁ ∈ V(G₁)) (hv₂ : v₂ ∈ V(G₂)),
      Nonempty ((joinTwoGraph G₁ v₁ G₂ v₂ hv₁ hv₂).Iso G) }

/-- Star concatenation `U^⊛` of an unlabeled multigraph language over `(ℕ, ℕ)`. -/
def starConcatUnderlying (L : Set (Graph ℕ ℕ)) : Set (Graph ℕ ℕ) :=
  { G | ∃ gs : List (Graph ℕ ℕ), (∀ g ∈ gs, g ∈ L) ∧ ∃ vs : Fin gs.length → ℕ,
      ∃ hvs : ∀ i, vs i ∈ V(gs[i]), Nonempty ((starJoinGraphs gs vs hvs).Iso G) }

/-- Positive star concatenation `U^{⊛+}` of an unlabeled multigraph language over `(ℕ, ℕ)`. -/
def starConcatPosUnderlying (L : Set (Graph ℕ ℕ)) : Set (Graph ℕ ℕ) :=
  { G | ∃ gs : List (Graph ℕ ℕ), gs ≠ [] ∧ (∀ g ∈ gs, g ∈ L) ∧ ∃ vs : Fin gs.length → ℕ,
      ∃ hvs : ∀ i, vs i ∈ V(gs[i]), Nonempty ((starJoinGraphs gs vs hvs).Iso G) }

theorem mem_disjointSumLang_iff {L₁ L₂ : Set (LabeledGraph VLab ELab ℕ ℕ)}
    {G : LabeledGraph VLab ELab ℕ ℕ} :
    G ∈ disjointSumLang L₁ L₂ ↔ ∃ G₁ ∈ L₁, ∃ G₂ ∈ L₂, (G₁.sumGraph G₂).IsIso G := Iff.rfl

theorem mem_kleeneSumLang_iff {L : Set (LabeledGraph VLab ELab ℕ ℕ)}
    {G : LabeledGraph VLab ELab ℕ ℕ} :
    G ∈ kleeneSumLang L ↔ ∃ gs : List (LabeledGraph VLab ELab ℕ ℕ), (∀ g ∈ gs, g ∈ L) ∧
      (LabeledGraph.listSumGraph gs (G.vLabel 0) (G.eLabel 0)).IsIso G := Iff.rfl

theorem mem_kleeneSumLang_iff_with {L : Set (LabeledGraph VLab ELab ℕ ℕ)}
    {G : LabeledGraph VLab ELab ℕ ℕ} (s₀ : VLab) (g₀ : ELab) :
    G ∈ kleeneSumLang L ↔ ∃ gs : List (LabeledGraph VLab ELab ℕ ℕ), (∀ g ∈ gs, g ∈ L) ∧
      (LabeledGraph.listSumGraph gs s₀ g₀).IsIso G :=
  ⟨fun ⟨gs, hm, hi⟩ ↦ ⟨gs, hm, LabeledGraph.isIso_trans
    (LabeledGraph.listSumGraph_relabel_fallback gs s₀ (G.vLabel 0) g₀ (G.eLabel 0)) hi⟩,
   fun ⟨gs, hm, hi⟩ ↦ ⟨gs, hm, LabeledGraph.isIso_trans
    (LabeledGraph.listSumGraph_relabel_fallback gs (G.vLabel 0) s₀ (G.eLabel 0) g₀) hi⟩⟩

theorem mem_kleeneSumPosLang_iff {L : Set (LabeledGraph VLab ELab ℕ ℕ)}
    {G : LabeledGraph VLab ELab ℕ ℕ} :
    G ∈ kleeneSumPosLang L ↔ ∃ gs : List (LabeledGraph VLab ELab ℕ ℕ),
      gs ≠ [] ∧ (∀ g ∈ gs, g ∈ L) ∧
        (LabeledGraph.listSumGraph gs (G.vLabel 0) (G.eLabel 0)).IsIso G := Iff.rfl

theorem mem_underlyingLang_iff {L : Set (LabeledGraph VLab ELab ℕ ℕ)} {G : Graph ℕ ℕ} :
    G ∈ underlyingLang L ↔ ∃ H ∈ L, Nonempty (H.graph.Iso G) := Iff.rfl

theorem mem_chainConcatUnderlying_iff {L₁ L₂ : Set (Graph ℕ ℕ)} {G : Graph ℕ ℕ} :
    G ∈ chainConcatUnderlying L₁ L₂ ↔ ∃ G₁ ∈ L₁, ∃ G₂ ∈ L₂, ∃ v₁ v₂,
      ∃ (hv₁ : v₁ ∈ V(G₁)) (hv₂ : v₂ ∈ V(G₂)),
        Nonempty ((joinTwoGraph G₁ v₁ G₂ v₂ hv₁ hv₂).Iso G) := Iff.rfl

theorem mem_starConcatUnderlying_iff {L : Set (Graph ℕ ℕ)} {G : Graph ℕ ℕ} :
    G ∈ starConcatUnderlying L ↔ ∃ gs : List (Graph ℕ ℕ), (∀ g ∈ gs, g ∈ L) ∧
      ∃ vs : Fin gs.length → ℕ, ∃ hvs : ∀ i, vs i ∈ V(gs[i]),
        Nonempty ((starJoinGraphs gs vs hvs).Iso G) := Iff.rfl

theorem mem_starConcatPosUnderlying_iff {L : Set (Graph ℕ ℕ)} {G : Graph ℕ ℕ} :
    G ∈ starConcatPosUnderlying L ↔ ∃ gs : List (Graph ℕ ℕ), gs ≠ [] ∧ (∀ g ∈ gs, g ∈ L) ∧
      ∃ vs : Fin gs.length → ℕ, ∃ hvs : ∀ i, vs i ∈ V(gs[i]),
        Nonempty ((starJoinGraphs gs vs hvs).Iso G) := Iff.rfl

theorem kleeneSumPosLang_subset_kleeneSumLang (L : Set (LabeledGraph VLab ELab ℕ ℕ)) :
    kleeneSumPosLang L ⊆ kleeneSumLang L := fun _ ⟨gs, _, hm, hi⟩ ↦ ⟨gs, hm, hi⟩

theorem starConcatPosUnderlying_subset_starConcatUnderlying (L : Set (Graph ℕ ℕ)) :
    starConcatPosUnderlying L ⊆ starConcatUnderlying L :=
  fun _ ⟨gs, _, hm, vs, hvs, hi⟩ ↦ ⟨gs, hm, vs, hvs, hi⟩

private def emptySetEquiv {α β : Type*} {S : Set α} {T : Set β} (hS : S = ∅) (hT : T = ∅) :
    S ≃ T where
  toFun x := False.elim (by simpa [hS] using x.2)
  invFun y := False.elim (by simpa [hT] using y.2)
  left_inv x := False.elim (by simpa [hS] using x.2)
  right_inv y := False.elim (by simpa [hT] using y.2)

theorem empty_mem_kleeneSumLang (L : Set (LabeledGraph VLab ELab ℕ ℕ))
    (s₀ : VLab) (g₀ : ELab) : LabeledGraph.empty s₀ g₀ ∈ kleeneSumLang L := by
  refine ⟨[], fun _ h ↦ False.elim (by cases h), ?_⟩
  have hnil := LabeledGraph.isEmpty_def.mp (LabeledGraph.listSumGraph_nil_isEmpty s₀ g₀)
  have hempty := LabeledGraph.isEmpty_def.mp (LabeledGraph.isEmpty_empty s₀ g₀)
  rw [LabeledGraph.empty_vLabel, LabeledGraph.empty_eLabel, LabeledGraph.isIso_def]
  refine ⟨{
    vertexEquiv := emptySetEquiv hnil.1 hempty.1
    edgeEquiv := emptySetEquiv hnil.2 hempty.2
    map_isLink_iff := fun ⟨_, he⟩ ↦ False.elim (by rw [hnil.2] at he; exact he) },
    fun ⟨_, hv⟩ ↦ False.elim (by rw [hnil.1] at hv; exact hv),
    fun ⟨_, he⟩ ↦ False.elim (by rw [hnil.2] at he; exact he)⟩

theorem mem_disjointSumLang_of_isIso {L₁ L₂ : Set (LabeledGraph VLab ELab ℕ ℕ)}
    {G H : LabeledGraph VLab ELab ℕ ℕ} (hG : G ∈ disjointSumLang L₁ L₂) (hIso : G.IsIso H) :
    H ∈ disjointSumLang L₁ L₂ := by
  rcases hG with ⟨G₁, h₁, G₂, h₂, hiso⟩; exact ⟨G₁, h₁, G₂, h₂, LabeledGraph.isIso_trans hiso hIso⟩

theorem mem_kleeneSumLang_of_isIso {L : Set (LabeledGraph VLab ELab ℕ ℕ)}
    {G H : LabeledGraph VLab ELab ℕ ℕ} (hG : G ∈ kleeneSumLang L) (hIso : G.IsIso H) :
    H ∈ kleeneSumLang L := by
  rcases hG with ⟨gs, hmem, hiso⟩
  exact ⟨gs, hmem, LabeledGraph.isIso_trans (LabeledGraph.listSumGraph_relabel_fallback gs
    (H.vLabel 0) (G.vLabel 0) (H.eLabel 0) (G.eLabel 0)) (LabeledGraph.isIso_trans hiso hIso)⟩

theorem mem_kleeneSumPosLang_of_isIso {L : Set (LabeledGraph VLab ELab ℕ ℕ)}
    {G H : LabeledGraph VLab ELab ℕ ℕ} (hG : G ∈ kleeneSumPosLang L) (hIso : G.IsIso H) :
    H ∈ kleeneSumPosLang L := by
  rcases hG with ⟨gs, hne, hmem, hiso⟩
  exact ⟨gs, hne, hmem, LabeledGraph.isIso_trans (LabeledGraph.listSumGraph_relabel_fallback gs
    (H.vLabel 0) (G.vLabel 0) (H.eLabel 0) (G.eLabel 0)) (LabeledGraph.isIso_trans hiso hIso)⟩

theorem mem_underlyingLang_of_iso {L : Set (LabeledGraph VLab ELab ℕ ℕ)} {G H : Graph ℕ ℕ}
    (hG : G ∈ underlyingLang L) (hIso : Nonempty (G.Iso H)) : H ∈ underlyingLang L :=
  let ⟨K, hK, ⟨e₁⟩⟩ := hG; let ⟨e₂⟩ := hIso; ⟨K, hK, ⟨e₁.trans e₂⟩⟩

theorem mem_chainConcatUnderlying_of_iso {L₁ L₂ : Set (Graph ℕ ℕ)} {G H : Graph ℕ ℕ}
    (hG : G ∈ chainConcatUnderlying L₁ L₂) (hIso : Nonempty (G.Iso H)) :
    H ∈ chainConcatUnderlying L₁ L₂ :=
  let ⟨G₁, h₁, G₂, h₂, v₁, v₂, hv₁, hv₂, ⟨e₁⟩⟩ := hG
  let ⟨e₂⟩ := hIso; ⟨G₁, h₁, G₂, h₂, v₁, v₂, hv₁, hv₂, ⟨e₁.trans e₂⟩⟩

theorem mem_starConcatUnderlying_of_iso {L : Set (Graph ℕ ℕ)} {G H : Graph ℕ ℕ}
    (hG : G ∈ starConcatUnderlying L) (hIso : Nonempty (G.Iso H)) :
    H ∈ starConcatUnderlying L :=
  let ⟨gs, hmem, vs, hvs, ⟨e₁⟩⟩ := hG; let ⟨e₂⟩ := hIso; ⟨gs, hmem, vs, hvs, ⟨e₁.trans e₂⟩⟩

theorem mem_starConcatPosUnderlying_of_iso {L : Set (Graph ℕ ℕ)} {G H : Graph ℕ ℕ}
    (hG : G ∈ starConcatPosUnderlying L) (hIso : Nonempty (G.Iso H)) :
    H ∈ starConcatPosUnderlying L :=
  let ⟨gs, hne, hmem, vs, hvs, ⟨e₁⟩⟩ := hG; let ⟨e₂⟩ := hIso
  ⟨gs, hne, hmem, vs, hvs, ⟨e₁.trans e₂⟩⟩

private noncomputable def transportLabels {VLab ELab V₁ E₁ : Type*}
    {G₀ : LabeledGraph VLab ELab V₁ E₁} {G : Graph ℕ ℕ}
    (e : G₀.graph.Iso G) (s₀ : VLab) (g₀ : ELab) : LabeledGraph VLab ELab ℕ ℕ where
  graph := G
  vLabel n := @dite _ (n ∈ V(G)) (Classical.propDecidable _)
    (fun hn ↦ G₀.vLabel (e.vertexEquiv.symm ⟨n, hn⟩).1) (fun _ ↦ s₀)
  eLabel ed := @dite _ (ed ∈ E(G)) (Classical.propDecidable _)
    (fun hed ↦ G₀.eLabel (e.edgeEquiv.symm ⟨ed, hed⟩).1) (fun _ ↦ g₀)

private theorem transportLabels_isIso {VLab ELab V₁ E₁ : Type*}
    {G₀ : LabeledGraph VLab ELab V₁ E₁} {G : Graph ℕ ℕ}
    (e : G₀.graph.Iso G) (s₀ : VLab) (g₀ : ELab) :
    G₀.IsIso (transportLabels e s₀ g₀) := by
  classical
  rw [LabeledGraph.isIso_def]
  refine ⟨e, fun v ↦ ?_, fun ed ↦ ?_⟩
  · change (if hn : (e.vertexEquiv v).1 ∈ V(G) then
      G₀.vLabel (e.vertexEquiv.symm ⟨(e.vertexEquiv v).1, hn⟩).1 else s₀) = G₀.vLabel v.1
    split_ifs with h
    · simp [Subtype.coe_eta]
    · exact False.elim (h (e.vertexEquiv v).2)
  · change (if hed : (e.edgeEquiv ed).1 ∈ E(G) then
      G₀.eLabel (e.edgeEquiv.symm ⟨(e.edgeEquiv ed).1, hed⟩).1 else g₀) = G₀.eLabel ed.1
    split_ifs with h
    · simp [Subtype.coe_eta]
    · exact False.elim (h (e.edgeEquiv ed).2)

/-- Underlying unlabeled language of a disjoint sum equals the unlabeled disjoint sum. -/
theorem underlyingLang_disjointSumLang (L₁ L₂ : Set (LabeledGraph VLab ELab ℕ ℕ)) :
    underlyingLang (disjointSumLang L₁ L₂) =
      { G | ∃ G₁ ∈ underlyingLang L₁, ∃ G₂ ∈ underlyingLang L₂,
          Nonempty ((PaperLib.Graph.sumGraph G₁ G₂).Iso G) } := by
  ext G
  constructor
  · rintro ⟨H, ⟨H₁, h₁, H₂, h₂, hiso⟩, ⟨e⟩⟩
    exact ⟨H₁.graph, ⟨H₁, h₁, ⟨_root_.Graph.Iso.refl _⟩⟩,
      H₂.graph, ⟨H₂, h₂, ⟨_root_.Graph.Iso.refl _⟩⟩,
      ⟨LabeledGraph.sumGraph_graph H₁ H₂ ▸ hiso.toGraphIso.trans e⟩⟩
  · rintro ⟨G₁, ⟨H₁, h₁, ⟨e₁⟩⟩, G₂, ⟨H₂, h₂, ⟨e₂⟩⟩, ⟨e⟩⟩
    let e₀ : (H₁.sumGraph H₂).graph.Iso G :=
      (LabeledGraph.sumGraph_graph H₁ H₂).symm ▸ (PaperLib.Graph.sumGraphIso e₁ e₂).trans e
    exact ⟨transportLabels e₀ (H₁.vLabel 0) (H₁.eLabel 0),
      ⟨H₁, h₁, H₂, h₂, transportLabels_isIso e₀ _ _⟩, ⟨_root_.Graph.Iso.refl G⟩⟩

private theorem liftUnderlyingList {VLab ELab : Type*}
    (L : Set (LabeledGraph VLab ELab ℕ ℕ)) (gs : List (Graph ℕ ℕ))
    (hmem : ∀ g ∈ gs, g ∈ underlyingLang L) :
    ∃ ks : List (LabeledGraph VLab ELab ℕ ℕ), ks.length = gs.length ∧ (∀ k ∈ ks, k ∈ L) ∧
      Nonempty ((PaperLib.Graph.listSumGraph (ks.map LabeledGraph.graph)).Iso
        (PaperLib.Graph.listSumGraph gs)) := by
  classical
  have hchoice : ∀ i : Fin gs.length,
      ∃ K : LabeledGraph VLab ELab ℕ ℕ, K ∈ L ∧ Nonempty (K.graph.Iso gs[i]) :=
    fun i ↦ hmem gs[i] (List.getElem_mem i.2)
  let ks := List.ofFn fun i : Fin gs.length ↦ Classical.choose (hchoice i)
  have hlen : (ks.map LabeledGraph.graph).length = gs.length := by simp [ks]
  refine ⟨ks, by simp [ks], fun k hk ↦ ?_, ⟨listSumGraphIso hlen fun i ↦ ?_⟩⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
    exact (Classical.choose_spec (hchoice i)).1
  · have hi : i.1 < gs.length := hlen ▸ i.2
    simpa [ks] using Classical.choice (Classical.choose_spec (hchoice ⟨i.1, hi⟩)).2

/-- Underlying unlabeled language of a Kleene sum equals the unlabeled Kleene sum. -/
theorem underlyingLang_kleeneSumLang [Nonempty VLab] [Nonempty ELab]
    (L : Set (LabeledGraph VLab ELab ℕ ℕ)) :
    underlyingLang (kleeneSumLang L) =
      { G | ∃ gs : List (Graph ℕ ℕ), (∀ g ∈ gs, g ∈ underlyingLang L) ∧
          Nonempty ((PaperLib.Graph.listSumGraph gs).Iso G) } := by
  classical
  ext G
  constructor
  · rintro ⟨H, ⟨hs, hmem, hiso⟩, ⟨e⟩⟩
    refine ⟨hs.map LabeledGraph.graph, ?_,
      ⟨LabeledGraph.listSumGraph_graph hs (H.vLabel 0) (H.eLabel 0) ▸ hiso.toGraphIso.trans e⟩⟩
    rintro g hg
    obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hg
    exact ⟨K, hmem K hK, ⟨_root_.Graph.Iso.refl _⟩⟩
  · rintro ⟨gs, hmem, ⟨e⟩⟩
    obtain ⟨ks, _, hks_mem, ⟨e_ks⟩⟩ := liftUnderlyingList L gs hmem
    let s₀ : VLab := Classical.arbitrary VLab
    let g₀ : ELab := Classical.arbitrary ELab
    let e₀ : (LabeledGraph.listSumGraph ks s₀ g₀).graph.Iso G :=
      (LabeledGraph.listSumGraph_graph ks s₀ g₀).symm ▸ e_ks.trans e
    exact ⟨transportLabels e₀ s₀ g₀,
      (mem_kleeneSumLang_iff_with s₀ g₀).mpr ⟨ks, hks_mem, transportLabels_isIso e₀ s₀ g₀⟩,
      ⟨_root_.Graph.Iso.refl G⟩⟩

/-- Underlying unlabeled language of a positive Kleene sum equals the positive unlabeled
Kleene sum. -/
theorem underlyingLang_kleeneSumPosLang (L : Set (LabeledGraph VLab ELab ℕ ℕ)) :
    underlyingLang (kleeneSumPosLang L) =
      { G | ∃ gs : List (Graph ℕ ℕ), gs ≠ [] ∧ (∀ g ∈ gs, g ∈ underlyingLang L) ∧
          Nonempty ((PaperLib.Graph.listSumGraph gs).Iso G) } := by
  classical
  ext G
  constructor
  · rintro ⟨H, ⟨hs, hne, hmem, hiso⟩, ⟨e⟩⟩
    refine ⟨hs.map LabeledGraph.graph, by simpa using hne, ?_,
      ⟨LabeledGraph.listSumGraph_graph hs (H.vLabel 0) (H.eLabel 0) ▸ hiso.toGraphIso.trans e⟩⟩
    rintro g hg
    obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hg
    exact ⟨K, hmem K hK, ⟨_root_.Graph.Iso.refl _⟩⟩
  · rintro ⟨gs, hne, hmem, ⟨e⟩⟩
    obtain ⟨ks, hks_len, hks_mem, ⟨e_ks⟩⟩ := liftUnderlyingList L gs hmem
    have hpos : 0 < ks.length := hks_len.symm ▸ List.length_pos_iff.mpr hne
    have hks_ne : ks ≠ [] := List.length_pos_iff.mp hpos
    let K₀ := ks[0]
    let e₀ : (LabeledGraph.listSumGraph ks (K₀.vLabel 0) (K₀.eLabel 0)).graph.Iso G :=
      (LabeledGraph.listSumGraph_graph ks (K₀.vLabel 0) (K₀.eLabel 0)).symm ▸ e_ks.trans e
    let H := transportLabels e₀ (K₀.vLabel 0) (K₀.eLabel 0)
    exact ⟨H, ⟨ks, hks_ne, hks_mem, LabeledGraph.isIso_trans
      (LabeledGraph.listSumGraph_relabel_fallback ks (H.vLabel 0) (K₀.vLabel 0)
        (H.eLabel 0) (K₀.eLabel 0))
      (transportLabels_isIso e₀ _ _)⟩, ⟨_root_.Graph.Iso.refl G⟩⟩

end Languages

section Witnesses

/-- Finite multigraph on `(ℕ, ℕ)` with vertex set `V` and edge `i < es.length` linking `es[i]`. -/
def ofEdgeList (V : Set ℕ) (es : List (ℕ × ℕ)) (hes : ∀ p ∈ es, p.1 ∈ V ∧ p.2 ∈ V) :
    Graph ℕ ℕ where
  vertexSet := V
  edgeSet := { i : ℕ | i < es.length }
  IsLink i x y := ∃ _ : i < es.length, (x = es[i].1 ∧ y = es[i].2) ∨ (x = es[i].2 ∧ y = es[i].1)
  isLink_symm i _ := {
    symm := by
      rintro x y ⟨h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨h, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨h, Or.inl ⟨rfl, rfl⟩⟩ }
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨_, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ <;> simp [h₁, h₂]
  edge_mem_iff_exists_isLink i :=
    ⟨fun hi ↦ ⟨es[i].1, es[i].2, hi, Or.inl ⟨rfl, rfl⟩⟩, by rintro ⟨_, _, hi, _⟩; exact hi⟩
  left_mem_of_isLink := by
    rintro i x y ⟨hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hes _ (List.getElem_mem hi)).1
    · exact (hes _ (List.getElem_mem hi)).2

@[simp] theorem isFinite_ofEdgeList {V : Set ℕ} (hV : V.Finite) (es : List (ℕ × ℕ))
    (hes : ∀ p ∈ es, p.1 ∈ V ∧ p.2 ∈ V) : PaperLib.Graph.IsFinite (ofEdgeList V es hes) :=
  PaperLib.Graph.isFinite_def.mpr
    ⟨hV, by convert (Finset.range es.length).finite_toSet; ext i; simp [ofEdgeList]⟩

/-- Two-vertex path multigraph `P₂` on `(ℕ, ℕ)` with vertices `{0, 1}` and edge `0` linking `0`
and `1`. -/
def pathTwoGraph : Graph ℕ ℕ := _root_.Graph.banana 0 1 {0}

@[simp] theorem isFinite_pathTwoGraph : PaperLib.Graph.IsFinite pathTwoGraph :=
  PaperLib.Graph.isFinite_banana.mpr (Set.finite_singleton 0)

end Witnesses

end PaperLib.GraphGrammar
