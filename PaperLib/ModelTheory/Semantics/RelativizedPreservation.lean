/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Universal.DefinableFactor.Compact
public import PaperLib.ModelTheory.FiniteModelTheory.RelationalStructure

import PaperLib.ModelTheory.Saturation.SpecialPreservation
import PaperLib.ModelTheory.Semantics.Preservation
import Mathlib.Tactic.FinCases

/-!
# Homomorphism and Monotonicity Preservation of Relativized Positive Existential Formulas

This module proves syntactic closure of `BoundedFormula.IsPrimitivePositive` and
`BoundedFormula.IsPositiveExistential` under finite conjunctions and disjunctions, together with
homomorphism preservation and unary-predicate monotonicity for unary relativizations
`PaperLib.RelLanguage.BoundedFormula.relativizeUnary`.

## Main results

- **Finite Boolean folds**: `PaperLib.ModelTheory.Semantics.isPrimitivePositive_foldr_inf`,
  `PaperLib.ModelTheory.Semantics.isPositiveExistential_foldr_inf`, and
  `PaperLib.ModelTheory.Semantics.isPositiveExistential_foldr_sup`.
- **Relativized homomorphism preservation**:
  `PaperLib.ModelTheory.Semantics.isPositiveExistential_realize_relativizeUnary_map_hom`,
  `PaperLib.ModelTheory.Semantics.isPrimitivePositive_realize_relativizeUnary_map_hom`, and
  `PaperLib.ModelTheory.Semantics.isPositiveExistential_realize_relativizeUnary_formula_map_hom`.
- **Relativized predicate monotonicity**:
  `PaperLib.ModelTheory.Semantics.isPositiveExistential_realize_relativizeUnary_mono` and
  `PaperLib.ModelTheory.Semantics.isPrimitivePositive_realize_relativizeUnary_mono`.

## References

- W. Hodges, *Model Theory*, Encyclopedia of Mathematics and Its Applications 42, Cambridge
  University Press, 1993, Chapter 2.
- D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer,
  New York, 2002, Chapter 1.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic 40, Cambridge
  University Press, 2012, Chapter 2.

## Tags

model theory, positive existential formula, primitive positive formula, relativization,
homomorphism preservation
-/

public section

namespace PaperLib.ModelTheory.Semantics

open _root_.FirstOrder _root_.FirstOrder.Language

universe u v w

/-- Folded finite conjunction of primitive-positive formulas is primitive-positive. -/
theorem isPrimitivePositive_foldr_inf {L : Language.{u, v}} {α : Type w} {n : ℕ}
    {l : List (L.BoundedFormula α n)} (hl : ∀ φ ∈ l, φ.IsPrimitivePositive) :
    (l.foldr (· ⊓ ·) ⊤).IsPrimitivePositive := by
  induction l with
  | nil => exact .top
  | cons φ rest ih => exact (hl φ (by simp)).inf (ih fun ψ hψ ↦ hl ψ (by simp [hψ]))

/-- Folded finite conjunction of positive existential formulas is positive existential. -/
theorem isPositiveExistential_foldr_inf {L : Language.{u, v}} {α : Type w} {n : ℕ}
    {l : List (L.BoundedFormula α n)} (hl : ∀ φ ∈ l, φ.IsPositiveExistential) :
    (l.foldr (· ⊓ ·) ⊤).IsPositiveExistential := by
  induction l with
  | nil => exact .top
  | cons φ rest ih => exact (hl φ (by simp)).inf (ih fun ψ hψ ↦ hl ψ (by simp [hψ]))

/-- Folded finite disjunction of positive existential formulas is positive existential. -/
theorem isPositiveExistential_foldr_sup {L : Language.{u, v}} {α : Type w} {n : ℕ}
    {l : List (L.BoundedFormula α n)} (hl : ∀ φ ∈ l, φ.IsPositiveExistential) :
    (l.foldr (· ⊔ ·) ⊥).IsPositiveExistential := by
  induction l with
  | nil => exact .bot
  | cons φ rest ih => exact (hl φ (by simp)).sup (ih fun ψ hψ ↦ hl ψ (by simp [hψ]))

private theorem relativizeUnary_top {L : Language.{u, v}} {α : Type w} {n : ℕ}
    (topRel : L.Relations 1) :
    PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel (⊤ : L.BoundedFormula α n) = ⊤ :=
  rfl

private theorem relativizeUnary_inf {L : Language.{u, v}} {α : Type w} {n : ℕ}
    (topRel : L.Relations 1) (φ ψ : L.BoundedFormula α n) :
    PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel (φ ⊓ ψ) =
      PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel φ ⊓
        PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel ψ := rfl

private theorem relativizeUnary_sup {L : Language.{u, v}} {α : Type w} {n : ℕ}
    (topRel : L.Relations 1) (φ ψ : L.BoundedFormula α n) :
    PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel (φ ⊔ ψ) =
      PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel φ ⊔
        PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel ψ := rfl

private theorem relativizeUnary_of_isAtomic {L : Language.{u, v}} {α : Type w} {n : ℕ}
    (topRel : L.Relations 1) {φ : L.BoundedFormula α n} (h : φ.IsAtomic) :
    PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel φ = φ := by
  cases h <;> rfl

/-- Unary relativization of any positive existential bounded formula is preserved forward along
every `L`-homomorphism. -/
theorem isPositiveExistential_realize_relativizeUnary_map_hom {L : Language.{u, v}} {α : Type w}
    {M N : Type*} [L.Structure M] [L.Structure N] {F : Type*} [FunLike F M N] [HomClass L F M N]
    (topRel : L.Relations 1) {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveExistential)
    (f : F) {v : α → M} {xs : Fin n → M} :
    (PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel φ).Realize v xs →
      (PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel φ).Realize (f ∘ v) (f ∘ xs) := by
  induction hφ with
  | bot =>
    rw [PaperLib.RelLanguage.BoundedFormula.relativizeUnary_bot]
    exact False.elim
  | top => intro _; rw [relativizeUnary_top]; exact BoundedFormula.realize_top.mpr trivial
  | of_isAtomic ha =>
    intro h; rw [relativizeUnary_of_isAtomic topRel ha] at h ⊢
    exact ha.isPositiveExistential.realize_hom f h
  | inf _ _ ih₁ ih₂ =>
    intro h; rw [relativizeUnary_inf, BoundedFormula.realize_inf] at h ⊢; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | sup _ _ ih₁ ih₂ =>
    intro h; rw [relativizeUnary_sup, BoundedFormula.realize_sup] at h ⊢
    exact h.elim (fun h1 ↦ Or.inl (ih₁ h1)) (fun h2 ↦ Or.inr (ih₂ h2))
  | ex _ ih =>
    intro h; rw [PaperLib.RelLanguage.BoundedFormula.realize_relativizeUnary_ex] at h ⊢
    rcases h with ⟨m, hmtop, hmφ⟩
    have htopN : Structure.RelMap topRel ![f m] := by
      have hmap := HomClass.map_rel f topRel ![m] hmtop
      have hvec : f ∘ ![m] = ![f m] := by funext i; fin_cases i; rfl
      rwa [hvec] at hmap
    exact ⟨f m, htopN, by rw [← Fin.comp_snoc]; exact ih hmφ⟩

/-- Unary relativization of any primitive-positive bounded formula is preserved forward along
every `L`-homomorphism. -/
theorem isPrimitivePositive_realize_relativizeUnary_map_hom {L : Language.{u, v}} {α : Type w}
    {M N : Type*} [L.Structure M] [L.Structure N] {F : Type*} [FunLike F M N] [HomClass L F M N]
    (topRel : L.Relations 1) {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsPrimitivePositive)
    (f : F) {v : α → M} {xs : Fin n → M} :
    (PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel φ).Realize v xs →
      (PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel φ).Realize (f ∘ v) (f ∘ xs) :=
  isPositiveExistential_realize_relativizeUnary_map_hom topRel hφ.isPositiveExistential f

/-- Unary relativization of any positive existential formula is preserved along homomorphisms. -/
theorem isPositiveExistential_realize_relativizeUnary_formula_map_hom {L : Language.{u, v}}
    {α : Type w} {M N : Type*} [L.Structure M] [L.Structure N] {F : Type*} [FunLike F M N]
    [HomClass L F M N] (topRel : L.Relations 1) {φ : L.Formula α} (hφ : φ.IsPositiveExistential)
    (f : F) {v : α → M} :
    (PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel φ).Realize v default →
      (PaperLib.RelLanguage.BoundedFormula.relativizeUnary topRel φ).Realize (f ∘ v) default := by
  intro h
  have heq : f ∘ (default : Fin 0 → M) = (default : Fin 0 → N) := funext fun i ↦ Fin.elim0 i
  rw [← heq]; exact isPositiveExistential_realize_relativizeUnary_map_hom topRel hφ f h

/-- Widening a unary relativization predicate `top₁ → top₂` on an `L`-structure `M` preserves
relativized satisfaction of every positive existential formula. -/
theorem isPositiveExistential_realize_relativizeUnary_mono {L : Language.{u, v}} {α : Type w}
    {M : Type*} [L.Structure M] {top₁ top₂ : L.Relations 1}
    (htop : ∀ m : M, Structure.RelMap top₁ ![m] → Structure.RelMap top₂ ![m])
    {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveExistential)
    {v : α → M} {xs : Fin n → M} :
    (PaperLib.RelLanguage.BoundedFormula.relativizeUnary top₁ φ).Realize v xs →
      (PaperLib.RelLanguage.BoundedFormula.relativizeUnary top₂ φ).Realize v xs := by
  induction hφ with
  | bot =>
    rw [PaperLib.RelLanguage.BoundedFormula.relativizeUnary_bot]
    exact False.elim
  | top => intro _; rw [relativizeUnary_top]; exact BoundedFormula.realize_top.mpr trivial
  | of_isAtomic ha =>
    intro h; rw [relativizeUnary_of_isAtomic top₁ ha] at h
    rwa [relativizeUnary_of_isAtomic top₂ ha]
  | inf _ _ ih₁ ih₂ =>
    intro h; rw [relativizeUnary_inf, BoundedFormula.realize_inf] at h ⊢; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | sup _ _ ih₁ ih₂ =>
    intro h; rw [relativizeUnary_sup, BoundedFormula.realize_sup] at h ⊢
    exact h.elim (fun h1 ↦ Or.inl (ih₁ h1)) (fun h2 ↦ Or.inr (ih₂ h2))
  | ex _ ih =>
    intro h; rw [PaperLib.RelLanguage.BoundedFormula.realize_relativizeUnary_ex] at h ⊢
    rcases h with ⟨m, hm₁, hφ₁⟩
    exact ⟨m, htop m hm₁, ih hφ₁⟩

/-- Widening a unary relativization predicate `top₁ → top₂` preserves relativized satisfaction of
every primitive-positive formula. -/
theorem isPrimitivePositive_realize_relativizeUnary_mono {L : Language.{u, v}} {α : Type w}
    {M : Type*} [L.Structure M] {top₁ top₂ : L.Relations 1}
    (htop : ∀ m : M, Structure.RelMap top₁ ![m] → Structure.RelMap top₂ ![m])
    {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsPrimitivePositive)
    {v : α → M} {xs : Fin n → M} :
    (PaperLib.RelLanguage.BoundedFormula.relativizeUnary top₁ φ).Realize v xs →
      (PaperLib.RelLanguage.BoundedFormula.relativizeUnary top₂ φ).Realize v xs :=
  isPositiveExistential_realize_relativizeUnary_mono htop hφ.isPositiveExistential

end PaperLib.ModelTheory.Semantics

end
