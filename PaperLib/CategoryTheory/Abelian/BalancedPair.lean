module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import PaperLib.CategoryTheory.Localization.ObjectProperty.Approximation
public import PaperLib.CategoryTheory.Exact.QuillenExact.StructureLattice
public import PaperLib.CategoryTheory.Exact.QuillenExact.CotorsionPair
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.ExactFunctor

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Balanced Pairs, Admissibility, and Relative Exact Structures

This module develops Chen's theory of balanced pairs $(\mathcal{X}, \mathcal{Y})$ in an abelian
category $\mathcal{C}$, including balanced resolutions and coresolutions, admissibility and
coadmissibility, the equivalence of the relative projective-pure and injective-pure exact
structures, coproduct stability under Grothendieck's axiom AB4 and in module categories, and
canonical witnesses.

## Main declarations

- `CategoryTheory.Abelian.HasBalancedResolution`, `CategoryTheory.Abelian.HasBalancedCoresolution`:
  balanced left $\mathcal{X}$-resolutions and right $\mathcal{Y}$-coresolutions.
- `CategoryTheory.Abelian.IsBalancedPair`, `CategoryTheory.Abelian.IsBalancedPair.op`:
  Chen's balanced pair predicate and opposite duality.
- `CategoryTheory.Abelian.IsAdmissible`, `CategoryTheory.Abelian.IsCoadmissible`,
  `CategoryTheory.Abelian.IsBalancedPair.isAdmissible_iff_isCoadmissible`:
  epimorphism/monomorphism conditions on approximations and their equivalence on balanced pairs.
- `CategoryTheory.Abelian.IsBalancedPair.projectivePure_eq_injectivePure`,
  `CategoryTheory.Abelian.IsBalancedPair.exactStructure`,
  `CategoryTheory.Abelian.IsBalancedPair.enoughProjectives_exactStructure`,
  `CategoryTheory.Abelian.IsBalancedPair.enoughInjectives_exactStructure`,
  `CategoryTheory.Abelian.IsBalancedPair.isProjective_exactStructure_eq`,
  `CategoryTheory.Abelian.IsBalancedPair.isInjective_exactStructure_eq`,
  `CategoryTheory.Abelian.IsBalancedPair.conflation_exactStructure_iff_homExact`,
  `CategoryTheory.Abelian.IsBalancedPair.conflation_exactStructure_iff_homExact_right`:
  equality of the projective-pure and injective-pure exact structures and homological exactness.
- `CategoryTheory.Abelian.injectivePure_conflation_sigma`,
  `CategoryTheory.Abelian.IsBalancedPair.exactStructure_conflation_sigma`,
  `CategoryTheory.Abelian.hasExactColimitsOfShape_discrete_moduleCat`,
  `CategoryTheory.Abelian.IsBalancedPair.moduleCat_conflation_sigma`,
  `CategoryTheory.Abelian.IsBalancedPair.isClosedUnderColimitsOfShape_left`,
  `CategoryTheory.Abelian.IsBalancedPair.isClosedUnderLimitsOfShape_right`:
  coproduct stability of conflations under AB4 and in module categories.
- `CategoryTheory.Abelian.isBalancedPair_isProjective_isInjective`,
  `CategoryTheory.Abelian.isBalancedPair_isProjective_isInjective_intMod`,
  `CategoryTheory.Abelian.exists_balancedData_not_isStableUnderRetracts`:
  non-degenerate witness on $\mathbb{Z}$-modules and retract-stability necessity counterexample on
  $\mathbb{Q}$-vector spaces.
-/

public section

namespace CategoryTheory.Abelian

open CategoryTheory CategoryTheory.Limits ZeroObject Opposite TauCeti TauCeti.ExactStructure
open PaperLib.CategoryTheory.ObjectProperty
open PaperLib.CategoryTheory.Exact.ExactStructure

universe w v u

section BalancedDefinitions

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A pair `(X, Y)` of object properties on `C` admits balanced `X`-resolutions if every object
`M : C` has a left `X`-resolution `⋯ ⟶ X_1 ⟶ X_0 ⟶ M ⟶ 0` that is exact after applying
both `Hom(X', -)` for every `X'` in `X` and `Hom(-, Y')` for every `Y'` in `Y`. -/
def HasBalancedResolution (X Y : ObjectProperty C) : Prop :=
  ∀ M : C, ∃ (Xobj : ℕ → C) (d : ∀ n, Xobj (n + 1) ⟶ Xobj n) (ε : Xobj 0 ⟶ M),
    (∀ n, X (Xobj n)) ∧ d 0 ≫ ε = 0 ∧ (∀ n, d (n + 1) ≫ d n = 0) ∧
      (∀ ⦃X' : C⦄, X X' →
        (∀ f : X' ⟶ M, ∃ g : X' ⟶ Xobj 0, g ≫ ε = f) ∧
        (∀ f : X' ⟶ Xobj 0, f ≫ ε = 0 → ∃ g : X' ⟶ Xobj 1, g ≫ d 0 = f) ∧
        (∀ (n : ℕ) (f : X' ⟶ Xobj (n + 1)), f ≫ d n = 0 →
          ∃ g : X' ⟶ Xobj (n + 2), g ≫ d (n + 1) = f)) ∧
      (∀ ⦃Y' : C⦄, Y Y' →
        (∀ f : M ⟶ Y', ε ≫ f = 0 → f = 0) ∧
        (∀ f : Xobj 0 ⟶ Y', d 0 ≫ f = 0 → ∃ g : M ⟶ Y', ε ≫ g = f) ∧
        (∀ (n : ℕ) (f : Xobj (n + 1) ⟶ Y'), d (n + 1) ≫ f = 0 →
          ∃ g : Xobj n ⟶ Y', d n ≫ g = f))

/-- Definitional characterization of `HasBalancedResolution X Y`. -/
theorem hasBalancedResolution_def (X Y : ObjectProperty C) :
    HasBalancedResolution X Y =
      (∀ M : C, ∃ (Xobj : ℕ → C) (d : ∀ n, Xobj (n + 1) ⟶ Xobj n) (ε : Xobj 0 ⟶ M),
        (∀ n, X (Xobj n)) ∧ d 0 ≫ ε = 0 ∧ (∀ n, d (n + 1) ≫ d n = 0) ∧
          (∀ ⦃X' : C⦄, X X' →
            (∀ f : X' ⟶ M, ∃ g : X' ⟶ Xobj 0, g ≫ ε = f) ∧
            (∀ f : X' ⟶ Xobj 0, f ≫ ε = 0 → ∃ g : X' ⟶ Xobj 1, g ≫ d 0 = f) ∧
            (∀ (n : ℕ) (f : X' ⟶ Xobj (n + 1)), f ≫ d n = 0 →
              ∃ g : X' ⟶ Xobj (n + 2), g ≫ d (n + 1) = f)) ∧
          (∀ ⦃Y' : C⦄, Y Y' →
            (∀ f : M ⟶ Y', ε ≫ f = 0 → f = 0) ∧
            (∀ f : Xobj 0 ⟶ Y', d 0 ≫ f = 0 → ∃ g : M ⟶ Y', ε ≫ g = f) ∧
            (∀ (n : ℕ) (f : Xobj (n + 1) ⟶ Y'), d (n + 1) ≫ f = 0 →
              ∃ g : Xobj n ⟶ Y', d n ≫ g = f))) := by rfl

/-- Equivalence unfolding `HasBalancedResolution X Y`. -/
@[grind =]
theorem hasBalancedResolution_iff (X Y : ObjectProperty C) :
    HasBalancedResolution X Y ↔
      ∀ M : C, ∃ (Xobj : ℕ → C) (d : ∀ n, Xobj (n + 1) ⟶ Xobj n) (ε : Xobj 0 ⟶ M),
        (∀ n, X (Xobj n)) ∧ d 0 ≫ ε = 0 ∧ (∀ n, d (n + 1) ≫ d n = 0) ∧
          (∀ ⦃X' : C⦄, X X' →
            (∀ f : X' ⟶ M, ∃ g : X' ⟶ Xobj 0, g ≫ ε = f) ∧
            (∀ f : X' ⟶ Xobj 0, f ≫ ε = 0 → ∃ g : X' ⟶ Xobj 1, g ≫ d 0 = f) ∧
            (∀ (n : ℕ) (f : X' ⟶ Xobj (n + 1)), f ≫ d n = 0 →
              ∃ g : X' ⟶ Xobj (n + 2), g ≫ d (n + 1) = f)) ∧
          (∀ ⦃Y' : C⦄, Y Y' →
            (∀ f : M ⟶ Y', ε ≫ f = 0 → f = 0) ∧
            (∀ f : Xobj 0 ⟶ Y', d 0 ≫ f = 0 → ∃ g : M ⟶ Y', ε ≫ g = f) ∧
            (∀ (n : ℕ) (f : Xobj (n + 1) ⟶ Y'), d (n + 1) ≫ f = 0 →
              ∃ g : Xobj n ⟶ Y', d n ≫ g = f)) := Iff.rfl

/-- A pair `(X, Y)` of object properties on `C` admits balanced `Y`-coresolutions if every object
`N : C` has a right `Y`-coresolution `0 ⟶ N ⟶ Y^0 ⟶ Y^1 ⟶ ⋯` that is exact after applying
both `Hom(-, Y')` for every `Y'` in `Y` and `Hom(X', -)` for every `X'` in `X`. -/
def HasBalancedCoresolution (X Y : ObjectProperty C) : Prop :=
  ∀ N : C, ∃ (Yobj : ℕ → C) (d : ∀ n, Yobj n ⟶ Yobj (n + 1)) (η : N ⟶ Yobj 0),
    (∀ n, Y (Yobj n)) ∧ η ≫ d 0 = 0 ∧ (∀ n, d n ≫ d (n + 1) = 0) ∧
      (∀ ⦃Y' : C⦄, Y Y' →
        (∀ f : N ⟶ Y', ∃ g : Yobj 0 ⟶ Y', η ≫ g = f) ∧
        (∀ f : Yobj 0 ⟶ Y', η ≫ f = 0 → ∃ g : Yobj 1 ⟶ Y', d 0 ≫ g = f) ∧
        (∀ (n : ℕ) (f : Yobj (n + 1) ⟶ Y'), d n ≫ f = 0 →
          ∃ g : Yobj (n + 2) ⟶ Y', d (n + 1) ≫ g = f)) ∧
      (∀ ⦃X' : C⦄, X X' →
        (∀ f : X' ⟶ N, f ≫ η = 0 → f = 0) ∧
        (∀ f : X' ⟶ Yobj 0, f ≫ d 0 = 0 → ∃ g : X' ⟶ N, g ≫ η = f) ∧
        (∀ (n : ℕ) (f : X' ⟶ Yobj (n + 1)), f ≫ d (n + 1) = 0 →
          ∃ g : X' ⟶ Yobj n, g ≫ d n = f))

/-- Definitional characterization of `HasBalancedCoresolution X Y`. -/
theorem hasBalancedCoresolution_def (X Y : ObjectProperty C) :
    HasBalancedCoresolution X Y =
      (∀ N : C, ∃ (Yobj : ℕ → C) (d : ∀ n, Yobj n ⟶ Yobj (n + 1)) (η : N ⟶ Yobj 0),
        (∀ n, Y (Yobj n)) ∧ η ≫ d 0 = 0 ∧ (∀ n, d n ≫ d (n + 1) = 0) ∧
          (∀ ⦃Y' : C⦄, Y Y' →
            (∀ f : N ⟶ Y', ∃ g : Yobj 0 ⟶ Y', η ≫ g = f) ∧
            (∀ f : Yobj 0 ⟶ Y', η ≫ f = 0 → ∃ g : Yobj 1 ⟶ Y', d 0 ≫ g = f) ∧
            (∀ (n : ℕ) (f : Yobj (n + 1) ⟶ Y'), d n ≫ f = 0 →
              ∃ g : Yobj (n + 2) ⟶ Y', d (n + 1) ≫ g = f)) ∧
          (∀ ⦃X' : C⦄, X X' →
            (∀ f : X' ⟶ N, f ≫ η = 0 → f = 0) ∧
            (∀ f : X' ⟶ Yobj 0, f ≫ d 0 = 0 → ∃ g : X' ⟶ N, g ≫ η = f) ∧
            (∀ (n : ℕ) (f : X' ⟶ Yobj (n + 1)), f ≫ d (n + 1) = 0 →
              ∃ g : X' ⟶ Yobj n, g ≫ d n = f))) := by rfl

/-- Equivalence unfolding `HasBalancedCoresolution X Y`. -/
@[grind =]
theorem hasBalancedCoresolution_iff (X Y : ObjectProperty C) :
    HasBalancedCoresolution X Y ↔
      ∀ N : C, ∃ (Yobj : ℕ → C) (d : ∀ n, Yobj n ⟶ Yobj (n + 1)) (η : N ⟶ Yobj 0),
        (∀ n, Y (Yobj n)) ∧ η ≫ d 0 = 0 ∧ (∀ n, d n ≫ d (n + 1) = 0) ∧
          (∀ ⦃Y' : C⦄, Y Y' →
            (∀ f : N ⟶ Y', ∃ g : Yobj 0 ⟶ Y', η ≫ g = f) ∧
            (∀ f : Yobj 0 ⟶ Y', η ≫ f = 0 → ∃ g : Yobj 1 ⟶ Y', d 0 ≫ g = f) ∧
            (∀ (n : ℕ) (f : Yobj (n + 1) ⟶ Y'), d n ≫ f = 0 →
              ∃ g : Yobj (n + 2) ⟶ Y', d (n + 1) ≫ g = f)) ∧
          (∀ ⦃X' : C⦄, X X' →
            (∀ f : X' ⟶ N, f ≫ η = 0 → f = 0) ∧
            (∀ f : X' ⟶ Yobj 0, f ≫ d 0 = 0 → ∃ g : X' ⟶ N, g ≫ η = f) ∧
            (∀ (n : ℕ) (f : X' ⟶ Yobj (n + 1)), f ≫ d (n + 1) = 0 →
              ∃ g : X' ⟶ Yobj n, g ≫ d n = f)) := Iff.rfl

/-- Opposite duality between balanced coresolutions in `C` and balanced resolutions in `Cᵒᵖ`. -/
theorem hasBalancedCoresolution_iff_op (X Y : ObjectProperty C) :
    HasBalancedCoresolution X Y ↔ HasBalancedResolution Y.op X.op := by
  rw [hasBalancedCoresolution_iff, hasBalancedResolution_iff]
  refine ⟨fun h M ↦ ?_, fun h N ↦ ?_⟩
  · obtain ⟨Yobj, d, η, hY, hηd, hd, hHomY, hHomX⟩ := h M.unop
    refine ⟨fun n ↦ op (Yobj n), fun n ↦ (d n).op, η.op, hY, ?_, ?_, ?_, ?_⟩
    · rw [← op_comp, hηd, op_zero]
    · intro n; rw [← op_comp, hd n, op_zero]
    · intro Y' hY'
      obtain ⟨h1, h2, h3⟩ := hHomY hY'
      refine ⟨fun f ↦ ?_, fun f hf ↦ ?_, fun n f hf ↦ ?_⟩
      · obtain ⟨g, hg⟩ := h1 f.unop
        exact ⟨g.op, Quiver.Hom.unop_inj hg⟩
      · obtain ⟨g, hg⟩ := h2 f.unop (Quiver.Hom.op_inj (by simpa using hf))
        exact ⟨g.op, Quiver.Hom.unop_inj hg⟩
      · obtain ⟨g, hg⟩ := h3 n f.unop (Quiver.Hom.op_inj (by simpa using hf))
        exact ⟨g.op, Quiver.Hom.unop_inj hg⟩
    · intro X' hX'
      obtain ⟨h1, h2, h3⟩ := hHomX hX'
      refine ⟨fun f hf ↦ Quiver.Hom.unop_inj (h1 f.unop (Quiver.Hom.op_inj (by simpa using hf))),
        fun f hf ↦ ?_, fun n f hf ↦ ?_⟩
      · obtain ⟨g, hg⟩ := h2 f.unop (Quiver.Hom.op_inj (by simpa using hf))
        exact ⟨g.op, Quiver.Hom.unop_inj hg⟩
      · obtain ⟨g, hg⟩ := h3 n f.unop (Quiver.Hom.op_inj (by simpa using hf))
        exact ⟨g.op, Quiver.Hom.unop_inj hg⟩
  · obtain ⟨Xobj, d, ε, hX, hdε, hd, hHomY, hHomX⟩ := h (op N)
    refine ⟨fun n ↦ (Xobj n).unop, fun n ↦ (d n).unop, ε.unop, hX, ?_, ?_, ?_, ?_⟩
    · rw [← unop_comp, hdε, unop_zero]
    · intro n; rw [← unop_comp, hd n, unop_zero]
    · intro Y' hY'
      obtain ⟨h1, h2, h3⟩ := hHomY hY'
      refine ⟨fun f ↦ ?_, fun f hf ↦ ?_, fun n f hf ↦ ?_⟩
      · obtain ⟨g, hg⟩ := h1 f.op
        exact ⟨g.unop, Quiver.Hom.op_inj hg⟩
      · obtain ⟨g, hg⟩ := h2 f.op (Quiver.Hom.unop_inj (by simpa using hf))
        exact ⟨g.unop, Quiver.Hom.op_inj hg⟩
      · obtain ⟨g, hg⟩ := h3 n f.op (Quiver.Hom.unop_inj (by simpa using hf))
        exact ⟨g.unop, Quiver.Hom.op_inj hg⟩
    · intro X' hX'
      obtain ⟨h1, h2, h3⟩ := hHomX hX'
      refine ⟨fun f hf ↦ Quiver.Hom.op_inj (h1 f.op (Quiver.Hom.unop_inj (by simpa using hf))),
        fun f hf ↦ ?_, fun n f hf ↦ ?_⟩
      · obtain ⟨g, hg⟩ := h2 f.op (Quiver.Hom.unop_inj (by simpa using hf))
        exact ⟨g.unop, Quiver.Hom.op_inj hg⟩
      · obtain ⟨g, hg⟩ := h3 n f.op (Quiver.Hom.unop_inj (by simpa using hf))
        exact ⟨g.unop, Quiver.Hom.op_inj hg⟩

/-- Opposite duality between balanced resolutions in `C` and balanced coresolutions in `Cᵒᵖ`. -/
theorem hasBalancedResolution_iff_op (X Y : ObjectProperty C) :
    HasBalancedResolution X Y ↔ HasBalancedCoresolution Y.op X.op := by
  rw [hasBalancedResolution_iff, hasBalancedCoresolution_iff]
  refine ⟨fun h N ↦ ?_, fun h M ↦ ?_⟩
  · obtain ⟨Xobj, d, ε, hX, hdε, hd, hHomX, hHomY⟩ := h N.unop
    refine ⟨fun n ↦ op (Xobj n), fun n ↦ (d n).op, ε.op, hX, ?_, ?_, ?_, ?_⟩
    · rw [← op_comp, hdε, op_zero]
    · intro n; rw [← op_comp, hd n, op_zero]
    · intro X' hX'
      obtain ⟨h1, h2, h3⟩ := hHomX hX'
      refine ⟨fun f ↦ ?_, fun f hf ↦ ?_, fun n f hf ↦ ?_⟩
      · obtain ⟨g, hg⟩ := h1 f.unop
        exact ⟨g.op, Quiver.Hom.unop_inj hg⟩
      · obtain ⟨g, hg⟩ := h2 f.unop (Quiver.Hom.op_inj (by simpa using hf))
        exact ⟨g.op, Quiver.Hom.unop_inj hg⟩
      · obtain ⟨g, hg⟩ := h3 n f.unop (Quiver.Hom.op_inj (by simpa using hf))
        exact ⟨g.op, Quiver.Hom.unop_inj hg⟩
    · intro Y' hY'
      obtain ⟨h1, h2, h3⟩ := hHomY hY'
      refine ⟨fun f hf ↦ Quiver.Hom.unop_inj (h1 f.unop (Quiver.Hom.op_inj (by simpa using hf))),
        fun f hf ↦ ?_, fun n f hf ↦ ?_⟩
      · obtain ⟨g, hg⟩ := h2 f.unop (Quiver.Hom.op_inj (by simpa using hf))
        exact ⟨g.op, Quiver.Hom.unop_inj hg⟩
      · obtain ⟨g, hg⟩ := h3 n f.unop (Quiver.Hom.op_inj (by simpa using hf))
        exact ⟨g.op, Quiver.Hom.unop_inj hg⟩
  · obtain ⟨Yobj, d, η, hY, hηd, hd, hHomX, hHomY⟩ := h (op M)
    refine ⟨fun n ↦ (Yobj n).unop, fun n ↦ (d n).unop, η.unop, hY, ?_, ?_, ?_, ?_⟩
    · rw [← unop_comp, hηd, unop_zero]
    · intro n; rw [← unop_comp, hd n, unop_zero]
    · intro X' hX'
      obtain ⟨h1, h2, h3⟩ := hHomX hX'
      refine ⟨fun f ↦ ?_, fun f hf ↦ ?_, fun n f hf ↦ ?_⟩
      · obtain ⟨g, hg⟩ := h1 f.op
        exact ⟨g.unop, Quiver.Hom.op_inj hg⟩
      · obtain ⟨g, hg⟩ := h2 f.op (Quiver.Hom.unop_inj (by simpa using hf))
        exact ⟨g.unop, Quiver.Hom.op_inj hg⟩
      · obtain ⟨g, hg⟩ := h3 n f.op (Quiver.Hom.unop_inj (by simpa using hf))
        exact ⟨g.unop, Quiver.Hom.op_inj hg⟩
    · intro Y' hY'
      obtain ⟨h1, h2, h3⟩ := hHomY hY'
      refine ⟨fun f hf ↦ Quiver.Hom.op_inj (h1 f.op (Quiver.Hom.unop_inj (by simpa using hf))),
        fun f hf ↦ ?_, fun n f hf ↦ ?_⟩
      · obtain ⟨g, hg⟩ := h2 f.op (Quiver.Hom.unop_inj (by simpa using hf))
        exact ⟨g.unop, Quiver.Hom.op_inj hg⟩
      · obtain ⟨g, hg⟩ := h3 n f.op (Quiver.Hom.unop_inj (by simpa using hf))
        exact ⟨g.unop, Quiver.Hom.op_inj hg⟩

/-- Chen's balanced pair `(X, Y)` on `C`: two additive (zero-containing, binary-product-closed,
retract-stable) subcategories that are respectively contravariantly finite and covariantly finite
and admit balanced `X`-resolutions and balanced `Y`-coresolutions. -/
structure IsBalancedPair (X Y : ObjectProperty C) : Prop where
  /-- `X` contains a zero object. -/
  containsZero_left : X.ContainsZero
  /-- `Y` contains a zero object. -/
  containsZero_right : Y.ContainsZero
  /-- `X` is closed under binary products (biproducts). -/
  closedUnderBinaryProducts_left : X.IsClosedUnderBinaryProducts
  /-- `Y` is closed under binary products (biproducts). -/
  closedUnderBinaryProducts_right : Y.IsClosedUnderBinaryProducts
  /-- `X` is closed under retracts (direct summands). -/
  stableUnderRetracts_left : X.IsStableUnderRetracts
  /-- `Y` is closed under retracts (direct summands). -/
  stableUnderRetracts_right : Y.IsStableUnderRetracts
  /-- `X` is contravariantly finite in `C`. -/
  contravariantlyFinite_left : IsContravariantlyFinite X
  /-- `Y` is covariantly finite in `C`. -/
  covariantlyFinite_right : IsCovariantlyFinite Y
  /-- Every object admits a balanced left `X`-resolution. -/
  hasBalancedResolution : HasBalancedResolution X Y
  /-- Every object admits a balanced right `Y`-coresolution. -/
  hasBalancedCoresolution : HasBalancedCoresolution X Y

private lemma op_isStableUnderRetracts {D : Type u} [Category.{v} D] (P : ObjectProperty D)
    [P.IsStableUnderRetracts] : P.op.IsStableUnderRetracts where
  of_retract r hY :=
    P.prop_of_retract ⟨r.r.unop, r.i.unop, Quiver.Hom.op_inj (by simp)⟩ hY

private lemma unop_isStableUnderRetracts {D : Type u} [Category.{v} D] (P : ObjectProperty D)
    (h : P.op.IsStableUnderRetracts) : P.IsStableUnderRetracts where
  of_retract r hY :=
    @ObjectProperty.prop_of_retract _ _ P.op h _ _
      ⟨r.r.op, r.i.op, Quiver.Hom.unop_inj (by simp)⟩ hY

private lemma op_isClosedUnderBinaryProducts {D : Type u} [Category.{v} D] [HasZeroMorphisms D]
    [HasBinaryBiproducts D] (P : ObjectProperty D) [P.ContainsZero]
    [P.IsClosedUnderBinaryProducts] : P.op.IsClosedUnderBinaryProducts := by
  have : P.IsClosedUnderIsomorphisms := P.isClosedUnderIsomorphisms_of_containsZero
  have : P.op.IsClosedUnderIsomorphisms := inferInstance
  refine P.op.isClosedUnderBinaryProducts_of_prop_biprod fun X Y hX hY ↦ ?_
  have hXY : P (X.unop ⊞ Y.unop) := P.prop_biprod_of_isClosedUnderBinaryProducts hX hY
  let fan : BinaryFan X Y := BinaryFan.mk
    (biprod.inl.op : op (X.unop ⊞ Y.unop) ⟶ X)
    (biprod.inr.op : op (X.unop ⊞ Y.unop) ⟶ Y)
  have hfan : IsLimit fan := BinaryFan.IsLimit.mk fan
    (fun f g ↦ (biprod.desc f.unop g.unop).op)
    (fun f g ↦ Quiver.Hom.unop_inj (by simp [fan]))
    (fun f g ↦ Quiver.Hom.unop_inj (by simp [fan]))
    (fun f g m hm₁ hm₂ ↦ Quiver.Hom.unop_inj (by
      rw [Quiver.Hom.unop_op]
      apply biprod.hom_ext'
      · have h1 := congrArg Quiver.Hom.unop hm₁
        simp only [fan, BinaryFan.mk_fst, unop_comp, Quiver.Hom.unop_op] at h1
        rw [h1, biprod.inl_desc]
      · have h2 := congrArg Quiver.Hom.unop hm₂
        simp only [fan, BinaryFan.mk_snd, unop_comp, Quiver.Hom.unop_op] at h2
        rw [h2, biprod.inr_desc]))
  let iso : op (X.unop ⊞ Y.unop) ≅ X ⊞ Y :=
    IsLimit.conePointUniqueUpToIso hfan (BinaryBiproduct.isLimit X Y)
  exact P.op.prop_of_iso iso hXY

private lemma unop_isClosedUnderBinaryProducts {D : Type u} [Category.{v} D] [HasZeroMorphisms D]
    [HasBinaryBiproducts D] (P : ObjectProperty D) (h0 : P.ContainsZero)
    (h : P.op.IsClosedUnderBinaryProducts) : P.IsClosedUnderBinaryProducts := by
  have : P.op.IsClosedUnderIsomorphisms := P.op.isClosedUnderIsomorphisms_of_containsZero
  have : P.IsClosedUnderIsomorphisms :=
    ⟨fun e hX ↦ @ObjectProperty.prop_of_iso _ _ P.op this _ _ e.symm.op hX⟩
  refine P.isClosedUnderBinaryProducts_of_prop_biprod fun X Y hX hY ↦ ?_
  have hXY : P.op (op X ⊞ op Y) :=
    @ObjectProperty.prop_biprod_of_isClosedUnderBinaryProducts _ _ _ P.op h _ _ _ hX hY
  let fan : BinaryFan X Y := BinaryFan.mk
    (biprod.inl : op X ⟶ op X ⊞ op Y).unop
    (biprod.inr : op Y ⟶ op X ⊞ op Y).unop
  have hfan : IsLimit fan := BinaryFan.IsLimit.mk fan
    (fun f g ↦ (biprod.desc f.op g.op).unop)
    (fun f g ↦ Quiver.Hom.op_inj (by simp [fan]))
    (fun f g ↦ Quiver.Hom.op_inj (by simp [fan]))
    (fun f g m hm₁ hm₂ ↦ Quiver.Hom.op_inj (by
      rw [Quiver.Hom.op_unop]
      apply biprod.hom_ext'
      · have h1 := congrArg Quiver.Hom.op hm₁
        simp only [fan, BinaryFan.mk_fst, op_comp, Quiver.Hom.op_unop] at h1
        rw [h1, biprod.inl_desc]
      · have h2 := congrArg Quiver.Hom.op hm₂
        simp only [fan, BinaryFan.mk_snd, op_comp, Quiver.Hom.op_unop] at h2
        rw [h2, biprod.inr_desc]))
  let iso : (op X ⊞ op Y).unop ≅ X ⊞ Y :=
    IsLimit.conePointUniqueUpToIso hfan (BinaryBiproduct.isLimit X Y)
  exact P.prop_of_iso iso hXY

/-- Opposite duality: if `(X, Y)` is a balanced pair in `C`, then `(Y.op, X.op)` is a balanced
pair in `Cᵒᵖ`. -/
theorem IsBalancedPair.op [HasBinaryBiproducts C] {X Y : ObjectProperty C}
    (h : IsBalancedPair X Y) : IsBalancedPair Y.op X.op where
  containsZero_left :=
    let := h.containsZero_right
    inferInstance
  containsZero_right :=
    let := h.containsZero_left
    inferInstance
  closedUnderBinaryProducts_left :=
    let := h.containsZero_right
    let := h.closedUnderBinaryProducts_right
    op_isClosedUnderBinaryProducts Y
  closedUnderBinaryProducts_right :=
    let := h.containsZero_left
    let := h.closedUnderBinaryProducts_left
    op_isClosedUnderBinaryProducts X
  stableUnderRetracts_left :=
    let := h.stableUnderRetracts_right
    op_isStableUnderRetracts Y
  stableUnderRetracts_right :=
    let := h.stableUnderRetracts_left
    op_isStableUnderRetracts X
  contravariantlyFinite_left :=
    let := h.covariantlyFinite_right
    inferInstance
  covariantlyFinite_right :=
    let := h.contravariantlyFinite_left
    inferInstance
  hasBalancedResolution := (hasBalancedCoresolution_iff_op X Y).mp h.hasBalancedCoresolution
  hasBalancedCoresolution := (hasBalancedResolution_iff_op X Y).mp h.hasBalancedResolution

/-- `(Y.op, X.op)` is a balanced pair in `Cᵒᵖ` if and only if `(X, Y)` is a balanced pair
in `C`. -/
@[simp, grind =]
theorem isBalancedPair_op_iff [HasBinaryBiproducts C] (X Y : ObjectProperty C) :
    IsBalancedPair Y.op X.op ↔ IsBalancedPair X Y := by
  refine ⟨fun h ↦ ?_, IsBalancedPair.op⟩
  have h0X : X.ContainsZero :=
    let := h.containsZero_right
    (inferInstance : X.op.unop.ContainsZero)
  have h0Y : Y.ContainsZero :=
    let := h.containsZero_left
    (inferInstance : Y.op.unop.ContainsZero)
  exact
    { containsZero_left := h0X
      containsZero_right := h0Y
      closedUnderBinaryProducts_left :=
        unop_isClosedUnderBinaryProducts X h0X h.closedUnderBinaryProducts_right
      closedUnderBinaryProducts_right :=
        unop_isClosedUnderBinaryProducts Y h0Y h.closedUnderBinaryProducts_left
      stableUnderRetracts_left := unop_isStableUnderRetracts X h.stableUnderRetracts_right
      stableUnderRetracts_right := unop_isStableUnderRetracts Y h.stableUnderRetracts_left
      contravariantlyFinite_left :=
        (isCovariantlyFinite_op_iff X).mp h.covariantlyFinite_right
      covariantlyFinite_right :=
        (isContravariantlyFinite_op_iff Y).mp h.contravariantlyFinite_left
      hasBalancedResolution := (hasBalancedResolution_iff_op X Y).mpr h.hasBalancedCoresolution
      hasBalancedCoresolution := (hasBalancedCoresolution_iff_op X Y).mpr h.hasBalancedResolution }

end BalancedDefinitions

section Admissibility

variable {C : Type u} [Category.{v} C]

/-- An object property `X` on `C` is admissible if every right `X`-approximation is an
epimorphism. -/
def IsAdmissible (X : ObjectProperty C) : Prop :=
  ∀ ⦃A M : C⦄ (f : A ⟶ M), IsRightApproximation X f → Epi f

/-- Definitional characterization of `IsAdmissible X`. -/
theorem isAdmissible_def (X : ObjectProperty C) :
    IsAdmissible X = ∀ ⦃A M : C⦄ (f : A ⟶ M), IsRightApproximation X f → Epi f := by rfl

/-- Equivalence unfolding `IsAdmissible X`. -/
@[grind =]
theorem isAdmissible_iff (X : ObjectProperty C) :
    IsAdmissible X ↔ ∀ ⦃A M : C⦄ (f : A ⟶ M), IsRightApproximation X f → Epi f := Iff.rfl

/-- An object property `Y` on `C` is coadmissible if every left `Y`-approximation is a
monomorphism. -/
def IsCoadmissible (Y : ObjectProperty C) : Prop :=
  ∀ ⦃N B : C⦄ (f : N ⟶ B), IsLeftApproximation Y f → Mono f

/-- Definitional characterization of `IsCoadmissible Y`. -/
theorem isCoadmissible_def (Y : ObjectProperty C) :
    IsCoadmissible Y = ∀ ⦃N B : C⦄ (f : N ⟶ B), IsLeftApproximation Y f → Mono f := by rfl

/-- Equivalence unfolding `IsCoadmissible Y`. -/
@[grind =]
theorem isCoadmissible_iff (Y : ObjectProperty C) :
    IsCoadmissible Y ↔ ∀ ⦃N B : C⦄ (f : N ⟶ B), IsLeftApproximation Y f → Mono f := Iff.rfl

/-- `Y.op` is coadmissible in `Cᵒᵖ` if and only if `Y` is admissible in `C`. -/
@[simp, grind =]
theorem isCoadmissible_op_iff (Y : ObjectProperty C) :
    IsCoadmissible Y.op ↔ IsAdmissible Y := by
  refine ⟨fun h A M f hf ↦ ?_, fun h N B f hf ↦ ?_⟩
  · have : Mono f.op := h f.op ((isLeftApproximation_op_iff Y f).mpr hf)
    exact unop_epi_of_mono f.op
  · have : Epi f.unop := h f.unop ((isLeftApproximation_op_iff Y f.unop).mp
      (by simpa using hf))
    exact op_mono_of_epi f.unop

/-- `Y.op` is admissible in `Cᵒᵖ` if and only if `Y` is coadmissible in `C`. -/
@[simp, grind =]
theorem isAdmissible_op_iff (Y : ObjectProperty C) :
    IsAdmissible Y.op ↔ IsCoadmissible Y := by
  refine ⟨fun h N B f hf ↦ ?_, fun h A M f hf ↦ ?_⟩
  · have : Epi f.op := h f.op ((isRightApproximation_op_iff Y f).mpr hf)
    exact unop_mono_of_epi f.op
  · have : Mono f.unop := h f.unop ((isRightApproximation_op_iff Y f.unop).mp
      (by simpa using hf))
    exact op_epi_of_mono f.unop

/-- A contravariantly finite property `X` is admissible if and only if every object admits an
epimorphism from some object in `X`. -/
theorem isAdmissible_iff_exists_epi (X : ObjectProperty C) [IsContravariantlyFinite X] :
    IsAdmissible X ↔ ∀ M : C, ∃ A : C, ∃ f : A ⟶ M, X A ∧ Epi f := by
  refine ⟨fun h M ↦ ⟨rightApproximationObj X M, rightApproximationMor X M,
    prop_rightApproximationObj X M, h _ (isRightApproximation_rightApproximationMor X M)⟩,
    fun h A M p hp ↦ ?_⟩
  obtain ⟨A', f, hA', hepi⟩ := h M
  exact epi_of_epi_fac (hp.lift_comp hA' f)

/-- A covariantly finite property `Y` is coadmissible if and only if every object admits a
monomorphism into some object in `Y`. -/
theorem isCoadmissible_iff_exists_mono (Y : ObjectProperty C) [IsCovariantlyFinite Y] :
    IsCoadmissible Y ↔ ∀ N : C, ∃ B : C, ∃ f : N ⟶ B, Y B ∧ Mono f := by
  rw [← isAdmissible_op_iff, isAdmissible_iff_exists_epi]
  refine ⟨fun h N ↦ ?_, fun h M ↦ ?_⟩
  · obtain ⟨B, f, hB, hepi⟩ := h (op N)
    exact ⟨B.unop, f.unop, hB, unop_mono_of_epi f⟩
  · obtain ⟨B, f, hB, hmono⟩ := h M.unop
    exact ⟨op B, f.op, hB, op_epi_of_mono f⟩

/-- For a balanced pair `(X, Y)` in an abelian category, `X` is admissible if and only if `Y` is
coadmissible (Chen, Corollary 2.3). -/
theorem IsBalancedPair.isAdmissible_iff_isCoadmissible [Abelian C] {X Y : ObjectProperty C}
    (h : IsBalancedPair X Y) : IsAdmissible X ↔ IsCoadmissible Y := by
  have fwd : ∀ {D : Type u} [Category.{v} D] [Abelian D] {A B : ObjectProperty D},
      IsBalancedPair A B → IsAdmissible A → IsCoadmissible B := by
    intro D _ _ A B hAB hadm N B₀ f hf
    obtain ⟨Yobj, _, η, hY, _, _, _, hHomA⟩ := hAB.hasBalancedCoresolution N
    let := hAB.contravariantlyFinite_left
    let p : rightApproximationObj A (kernel η) ⟶ kernel η := rightApproximationMor A (kernel η)
    have hp : IsRightApproximation A p := isRightApproximation_rightApproximationMor A (kernel η)
    have hepi : Epi p := hadm p hp
    have hcomp : (p ≫ kernel.ι η) ≫ η = 0 := by rw [Category.assoc, kernel.condition, comp_zero]
    have hzero : p ≫ kernel.ι η = 0 := (hHomA hp.prop).1 (p ≫ kernel.ι η) hcomp
    have hker : kernel.ι η = 0 := by
      rw [← cancel_epi p, hzero, comp_zero]
    have : Mono η := Abelian.mono_of_kernel_ι_eq_zero η hker
    exact mono_of_mono_fac (hf.comp_desc (hY 0) η)
  refine ⟨fwd h, fun hcoadm ↦ ?_⟩
  exact (isCoadmissible_op_iff X).mp (fwd h.op ((isAdmissible_op_iff Y).mpr hcoadm))

end Admissibility

section ExactStructureResults

variable {C : Type u} [Category.{v} C] [Abelian C]

private lemma op_abelian :
    (ExactStructure.abelian C).op = ExactStructure.abelian Cᵒᵖ := by
  ext S
  rw [op_conflation, abelian_conflation_unop_iff]

/-- For a balanced pair `(X, Y)` with `X` admissible, the `X`-projectively pure exact structure
and the `Y`-injectively pure exact structure coincide (Chen, Lemma 2.1). -/
theorem IsBalancedPair.projectivePure_eq_injectivePure {X Y : ObjectProperty C}
    (h : IsBalancedPair X Y) (hadm : IsAdmissible X) :
    projectivePure (ExactStructure.abelian C) X = injectivePure (ExactStructure.abelian C) Y := by
  have fwd : ∀ {D : Type u} [Category.{v} D] [Abelian D] {A B : ObjectProperty D},
      IsBalancedPair A B → IsAdmissible A →
      projectivePure (ExactStructure.abelian D) A ≤
        injectivePure (ExactStructure.abelian D) B := by
    intro D _ _ A B hAB hadmA S hS
    rw [projectivePure_conflation_iff, abelian_conflation] at hS
    rw [injectivePure_conflation_iff, abelian_conflation]
    refine ⟨hS.1, fun Y' hY' α ↦ ?_⟩
    let j : S.X₂ ⟶ pushout S.f α := pushout.inl S.f α
    let i : Y' ⟶ pushout S.f α := pushout.inr S.f α
    have sq : IsPushout S.f α j i := IsPushout.of_hasPushout S.f α
    let p : pushout S.f α ⟶ S.X₃ := cobaseChangeπ S sq
    let T : ShortComplex D := ShortComplex.mk i p (inr_cobaseChangeπ S sq)
    have hT : T.ShortExact := shortExact_cobaseChange hS.1 sq
    obtain ⟨Xobj, d, ε, hX, hdε, hd, hHomA, hHomB⟩ := hAB.hasBalancedResolution S.X₃
    have hε_approx : IsRightApproximation A ε := ⟨hX 0, fun _ hA' ↦ (hHomA hA').1⟩
    have : Epi ε := hadmA ε hε_approx
    have hlift_p : ∀ ⦃Q : D⦄, A Q → ∀ f : Q ⟶ S.X₃, ∃ g : Q ⟶ pushout S.f α, g ≫ p = f := by
      intro Q hQ f
      obtain ⟨g, hg⟩ := hS.2 hQ f
      exact ⟨g ≫ j, by rw [Category.assoc, inl_cobaseChangeπ, hg]⟩
    obtain ⟨φ₀, hφ₀⟩ := hlift_p (hX 0) ε
    have h_d0φ0 : (d 0 ≫ φ₀) ≫ p = 0 := by
      rw [Category.assoc, hφ₀, hdε]
    obtain ⟨ψ, hψ⟩ := KernelFork.IsLimit.lift' hT.fIsKernel (d 0 ≫ φ₀) h_d0φ0
    have h_d1ψ : d 1 ≫ ψ = 0 := by
      have := hT.mono_f
      rw [← cancel_mono i, zero_comp, Category.assoc]
      change d 1 ≫ ψ ≫ Fork.ι (KernelFork.ofι T.f T.zero) = 0
      rw [hψ, ← Category.assoc, hd 0, zero_comp]
    obtain ⟨χ, hχ⟩ := (hHomB hY').2.2 0 ψ h_d1ψ
    let φ₁ : Xobj 0 ⟶ pushout S.f α := φ₀ - χ ≫ i
    have h_d0φ1 : d 0 ≫ φ₁ = 0 := by
      have hψ' : ψ ≫ i = d 0 ≫ φ₀ := hψ
      simp only [φ₁, Preadditive.comp_sub, ← Category.assoc, hχ, hψ', sub_self]
    have h_φ1p : φ₁ ≫ p = ε := by
      have hip : i ≫ p = 0 := inr_cobaseChangeπ S sq
      dsimp only [φ₁]
      rw [Preadditive.sub_comp, Category.assoc, hip, comp_zero, sub_zero, hφ₀]
    let := hAB.contravariantlyFinite_left
    let q : rightApproximationObj A (kernel ε) ⟶ kernel ε := rightApproximationMor A (kernel ε)
    have hq : IsRightApproximation A q := isRightApproximation_rightApproximationMor A (kernel ε)
    have : Epi q := hadmA q hq
    have h_qker : (q ≫ kernel.ι ε) ≫ ε = 0 := by rw [Category.assoc, kernel.condition, comp_zero]
    obtain ⟨u, hu⟩ := (hHomA hq.prop).2.1 (q ≫ kernel.ι ε) h_qker
    have h_kerφ1 : kernel.ι ε ≫ φ₁ = 0 := by
      rw [← cancel_epi q, comp_zero, ← Category.assoc, ← hu, Category.assoc, h_d0φ1, comp_zero]
    let s : S.X₃ ⟶ pushout S.f α := Abelian.epiDesc ε φ₁ h_kerφ1
    have hs : s ≫ p = 𝟙 S.X₃ := by
      rw [← cancel_epi ε, Category.comp_id, ← Category.assoc, Abelian.comp_epiDesc, h_φ1p]
    let sp : T.Splitting := ((ExactStructure.abelian D).isKernelCokernelPair T
      ((abelian_conflation T).mpr hT)).splittingOfSection s hs
    exact ⟨j ≫ sp.r, by rw [← Category.assoc, sq.w, Category.assoc, sp.f_r, Category.comp_id]⟩
  refine le_antisymm (fwd h hadm) ?_
  have hcoadm : IsCoadmissible Y := h.isAdmissible_iff_isCoadmissible.mp hadm
  have hadm_op : IsAdmissible Y.op := (isAdmissible_op_iff Y).mpr hcoadm
  have hop := fwd h.op hadm_op
  rw [← op_abelian] at hop
  rw [← op_injectivePure, ← op_projectivePure, op_le_op_iff] at hop
  exact hop

/-- The canonical relative exact structure `projectivePure X` attached to a balanced pair
`(X, Y)`. -/
noncomputable def IsBalancedPair.exactStructure {X Y : ObjectProperty C}
    (_h : IsBalancedPair X Y) : ExactStructure C :=
  projectivePure (ExactStructure.abelian C) X

/-- Definitional unfolding of `h.exactStructure`. -/
theorem IsBalancedPair.exactStructure_def {X Y : ObjectProperty C} (h : IsBalancedPair X Y) :
    h.exactStructure = projectivePure (ExactStructure.abelian C) X := by rfl

/-- Conflation characterization of `h.exactStructure`. -/
@[simp, grind =]
theorem IsBalancedPair.exactStructure_conflation_iff {X Y : ObjectProperty C}
    (h : IsBalancedPair X Y) (S : ShortComplex C) :
    h.exactStructure.Conflation S ↔
      S.ShortExact ∧ ∀ ⦃Q : C⦄, X Q → ∀ f : Q ⟶ S.X₃, ∃ g : Q ⟶ S.X₂, g ≫ S.g = f := by
  rw [h.exactStructure_def, projectivePure_conflation_iff, abelian_conflation]

/-- Under admissibility, `h.exactStructure` equals `injectivePure (ExactStructure.abelian C) Y`. -/
theorem IsBalancedPair.exactStructure_eq_injectivePure {X Y : ObjectProperty C}
    (h : IsBalancedPair X Y) (hadm : IsAdmissible X) :
    h.exactStructure = injectivePure (ExactStructure.abelian C) Y :=
  h.projectivePure_eq_injectivePure hadm

/-- Passing to the opposite category takes `h.exactStructure` to `h.op.exactStructure`. -/
theorem IsBalancedPair.exactStructure_op {X Y : ObjectProperty C}
    (h : IsBalancedPair X Y) (hadm : IsAdmissible X) :
    h.op.exactStructure = h.exactStructure.op := by
  rw [h.op.exactStructure_def, h.exactStructure_eq_injectivePure hadm, op_injectivePure, op_abelian]

/-- When `(X, Y)` is a balanced pair and `X` is admissible, `h.exactStructure` has enough
projectives. -/
theorem IsBalancedPair.enoughProjectives_exactStructure {X Y : ObjectProperty C}
    (h : IsBalancedPair X Y) (hadm : IsAdmissible X) : h.exactStructure.EnoughProjectives := by
  refine ⟨fun M ↦ ⟨?_⟩⟩
  let := h.contravariantlyFinite_left
  let A : C := rightApproximationObj X M
  let p : A ⟶ M := rightApproximationMor X M
  have hA : X A := prop_rightApproximationObj X M
  have hp : IsRightApproximation X p := isRightApproximation_rightApproximationMor X M
  have : Epi p := hadm p hp
  exact
    { K := kernel p
      P := A
      i := kernel.ι p
      p := p
      zero := kernel.condition p
      conflation := (h.exactStructure_conflation_iff _).mpr
        ⟨ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance inferInstance,
          fun _ hQ f ↦ hp.exists_comp_eq hQ f⟩
      isProjective := h.exactStructure_def ▸ isProjective_projectivePure _ _ hA }

/-- When `(X, Y)` is a balanced pair and `X` is admissible, `h.exactStructure` has enough
injectives. -/
theorem IsBalancedPair.enoughInjectives_exactStructure {X Y : ObjectProperty C}
    (h : IsBalancedPair X Y) (hadm : IsAdmissible X) : h.exactStructure.EnoughInjectives := by
  rw [enoughInjectives_iff_op_enoughProjectives, ← h.exactStructure_op hadm]
  exact h.op.enoughProjectives_exactStructure
    ((isAdmissible_op_iff Y).mpr (h.isAdmissible_iff_isCoadmissible.mp hadm))

/-- When `(X, Y)` is a balanced pair and `X` is admissible, the relative projectives of
`h.exactStructure` are precisely `X`. -/
theorem IsBalancedPair.isProjective_exactStructure_eq {X Y : ObjectProperty C}
    (h : IsBalancedPair X Y) (hadm : IsAdmissible X) : h.exactStructure.isProjective = X := by
  ext Q
  refine ⟨fun hQ ↦ ?_, fun hQ ↦ h.exactStructure_def ▸ isProjective_projectivePure _ _ hQ⟩
  let := h.contravariantlyFinite_left
  let A : C := rightApproximationObj X Q
  let p : A ⟶ Q := rightApproximationMor X Q
  have hA : X A := prop_rightApproximationObj X Q
  have hp : IsRightApproximation X p := isRightApproximation_rightApproximationMor X Q
  have : Epi p := hadm p hp
  let S : ShortComplex C := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS : h.exactStructure.Conflation S := (h.exactStructure_conflation_iff S).mpr
    ⟨ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance inferInstance,
      fun _ hQ' f ↦ hp.exists_comp_eq hQ' f⟩
  obtain ⟨s, hs⟩ := isProjective_iff.mp hQ (h.exactStructure.isDeflation_g hS) (𝟙 Q)
  let := h.stableUnderRetracts_left
  exact X.prop_of_retract ⟨s, p, hs⟩ hA

/-- When `(X, Y)` is a balanced pair and `X` is admissible, the relative injectives of
`h.exactStructure` are precisely `Y`. -/
theorem IsBalancedPair.isInjective_exactStructure_eq {X Y : ObjectProperty C}
    (h : IsBalancedPair X Y) (hadm : IsAdmissible X) : h.exactStructure.isInjective = Y := by
  ext I
  rw [isInjective_iff_isProjective_op, ← h.exactStructure_op hadm]
  have hcoadm : IsCoadmissible Y := h.isAdmissible_iff_isCoadmissible.mp hadm
  rw [h.op.isProjective_exactStructure_eq ((isAdmissible_op_iff Y).mpr hcoadm)]
  exact Iff.rfl

/-- Characterization of `h.exactStructure`-conflations by `Hom(X', -)`-exactness for `X' ∈ X`. -/
theorem IsBalancedPair.conflation_exactStructure_iff_homExact {X Y : ObjectProperty C}
    (h : IsBalancedPair X Y) (hadm : IsAdmissible X) (S : ShortComplex C) :
    h.exactStructure.Conflation S ↔
      ∀ ⦃X' : C⦄, X X' →
        (∀ u : X' ⟶ S.X₁, u ≫ S.f = 0 → u = 0) ∧
        (∀ v : X' ⟶ S.X₂, v ≫ S.g = 0 → ∃ u : X' ⟶ S.X₁, u ≫ S.f = v) ∧
        (∀ w : X' ⟶ S.X₃, ∃ v : X' ⟶ S.X₂, v ≫ S.g = w) := by
  refine ⟨fun hS X' hX' ↦ ?_, fun hHom ↦ (h.exactStructure_conflation_iff S).mpr ⟨?_, ?_⟩⟩
  · obtain ⟨hSS, hLift⟩ := (h.exactStructure_conflation_iff S).mp hS
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_, hLift hX'⟩
    · have := hSS.mono_f
      rw [← cancel_mono S.f, hu, zero_comp]
    · obtain ⟨u, hu⟩ := KernelFork.IsLimit.lift' hSS.fIsKernel v hv
      exact ⟨u, hu⟩
  · let := h.contravariantlyFinite_left
    have hMono : Mono S.f := by
      let p : rightApproximationObj X (kernel S.f) ⟶ kernel S.f :=
        rightApproximationMor X (kernel S.f)
      have hp : IsRightApproximation X p :=
        isRightApproximation_rightApproximationMor X (kernel S.f)
      have : Epi p := hadm p hp
      have h0 : (p ≫ kernel.ι S.f) ≫ S.f = 0 := by rw [Category.assoc, kernel.condition, comp_zero]
      have h1 : p ≫ kernel.ι S.f = 0 := (hHom hp.prop).1 (p ≫ kernel.ι S.f) h0
      exact Abelian.mono_of_kernel_ι_eq_zero S.f (by rw [← cancel_epi p, h1, comp_zero])
    have hEpi : Epi S.g := by
      let p : rightApproximationObj X S.X₃ ⟶ S.X₃ := rightApproximationMor X S.X₃
      have hp : IsRightApproximation X p := isRightApproximation_rightApproximationMor X S.X₃
      have : Epi p := hadm p hp
      obtain ⟨v, hv⟩ := (hHom hp.prop).2.2 p
      exact epi_of_epi_fac hv
    have hExact : S.Exact := by
      rw [S.exact_iff_epi_kernel_lift]
      let p : rightApproximationObj X (kernel S.g) ⟶ kernel S.g :=
        rightApproximationMor X (kernel S.g)
      have hp : IsRightApproximation X p :=
        isRightApproximation_rightApproximationMor X (kernel S.g)
      have : Epi p := hadm p hp
      have h0 : (p ≫ kernel.ι S.g) ≫ S.g = 0 := by rw [Category.assoc, kernel.condition, comp_zero]
      obtain ⟨u, hu⟩ := (hHom hp.prop).2.1 (p ≫ kernel.ι S.g) h0
      have hu_fac : u ≫ kernel.lift S.g S.f S.zero = p := by
        rw [← cancel_mono (kernel.ι S.g), Category.assoc, kernel.lift_ι, hu]
      exact epi_of_epi_fac hu_fac
    exact ShortComplex.ShortExact.mk' hExact hMono hEpi
  · intro Q hQ w
    exact (hHom hQ).2.2 w

/-- Dual characterization of `h.exactStructure`-conflations by `Hom(-, Y')`-exactness for
`Y' ∈ Y`. -/
theorem IsBalancedPair.conflation_exactStructure_iff_homExact_right {X Y : ObjectProperty C}
    (h : IsBalancedPair X Y) (hadm : IsAdmissible X) (S : ShortComplex C) :
    h.exactStructure.Conflation S ↔
      ∀ ⦃Y' : C⦄, Y Y' →
        (∀ u : S.X₃ ⟶ Y', S.g ≫ u = 0 → u = 0) ∧
        (∀ v : S.X₂ ⟶ Y', S.f ≫ v = 0 → ∃ u : S.X₃ ⟶ Y', S.g ≫ u = v) ∧
        (∀ w : S.X₁ ⟶ Y', ∃ v : S.X₂ ⟶ Y', S.f ≫ v = w) := by
  have hcoadm : IsCoadmissible Y := h.isAdmissible_iff_isCoadmissible.mp hadm
  have hop := h.op.conflation_exactStructure_iff_homExact ((isAdmissible_op_iff Y).mpr hcoadm) S.op
  rw [h.exactStructure_op hadm, op_conflation_op_iff] at hop
  refine hop.trans ⟨fun h' Y' hY' ↦ ?_, fun h' X' hX' ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := @h' (Opposite.op Y') hY'
    dsimp [ShortComplex.op] at h1 h2 h3
    refine ⟨fun u hu ↦ Quiver.Hom.op_inj (h1 u.op (by rw [← op_comp, hu, op_zero])),
      fun v hv ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨u, hu⟩ := h2 v.op (by rw [← op_comp, hv, op_zero])
      exact ⟨u.unop, Quiver.Hom.op_inj (by rw [op_comp, Quiver.Hom.op_unop]; exact hu)⟩
    · obtain ⟨v, hv⟩ := h3 w.op
      exact ⟨v.unop, Quiver.Hom.op_inj (by rw [op_comp, Quiver.Hom.op_unop]; exact hv)⟩
  · obtain ⟨h1, h2, h3⟩ := h' hX'
    dsimp [ShortComplex.op] at h1 h2 h3 ⊢
    refine ⟨fun u hu ↦ Quiver.Hom.unop_inj (h1 u.unop (Quiver.Hom.op_inj (by
      rw [op_comp, Quiver.Hom.op_unop, op_zero]; exact hu))),
      fun v hv ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨u, hu⟩ := h2 v.unop (Quiver.Hom.op_inj (by
        rw [op_comp, Quiver.Hom.op_unop, op_zero]; exact hv))
      exact ⟨u.op, Quiver.Hom.unop_inj (by rw [unop_comp, Quiver.Hom.unop_op]; exact hu)⟩
    · obtain ⟨v, hv⟩ := h3 w.unop
      exact ⟨v.op, Quiver.Hom.unop_inj (by rw [unop_comp, Quiver.Hom.unop_op]; exact hv)⟩

end ExactStructureResults

section CoproductStability

private lemma sigma_shortExact {C : Type u} [Category.{v} C] [Abelian C]
    {I : Type w} [HasColimitsOfShape (Discrete I) C] [HasExactColimitsOfShape (Discrete I) C]
    (S : I → ShortComplex C) (hS : ∀ i, (S i).ShortExact) :
    (ShortComplex.mk (Limits.Sigma.map fun i ↦ (S i).f) (Limits.Sigma.map fun i ↦ (S i).g) (by
      apply Limits.Sigma.hom_ext
      intro i
      simp)).ShortExact := by
  let Sfun : ShortComplex (Discrete I ⥤ C) :=
    { X₁ := Discrete.functor (fun i ↦ (S i).X₁)
      X₂ := Discrete.functor (fun i ↦ (S i).X₂)
      X₃ := Discrete.functor (fun i ↦ (S i).X₃)
      f := Discrete.natTrans (fun ⟨i⟩ ↦ (S i).f)
      g := Discrete.natTrans (fun ⟨i⟩ ↦ (S i).g)
      zero := by ext ⟨i⟩; exact (S i).zero }
  have : ∀ i : Discrete I, Mono (Sfun.f.app i) := fun ⟨i⟩ ↦ (hS i).mono_f
  have : ∀ i : Discrete I, Epi (Sfun.g.app i) := fun ⟨i⟩ ↦ (hS i).epi_g
  have hMonoFun : Mono Sfun.f := NatTrans.mono_of_mono_app Sfun.f
  have hEpiFun : Epi Sfun.g := NatTrans.epi_of_epi_app Sfun.g
  have hSfunExact : Sfun.Exact := by
    let Z : Discrete I ⥤ C := (Functor.const (Discrete I)).obj 0
    have hZ : IsZero Z := by
      rw [IsZero.iff_id_eq_zero]
      ext ⟨i⟩
      simp [Z]
    have hi : IsLimit (KernelFork.ofι Sfun.f Sfun.zero) :=
      evaluationJointlyReflectsLimits _ fun ⟨i⟩ ↦
        (KernelFork.isLimitMapConeEquiv _ ((evaluation (Discrete I) C).obj ⟨i⟩)).2 <|
          (hS i).fIsKernel.ofIsoLimit (Fork.ext (Iso.refl _) (by simp [Sfun]))
    have hp : IsColimit (CokernelCofork.ofπ Sfun.g Sfun.zero) :=
      evaluationJointlyReflectsColimits _ fun ⟨i⟩ ↦
        (CokernelCofork.isColimitMapCoconeEquiv _ ((evaluation (Discrete I) C).obj ⟨i⟩)).2 <|
          (hS i).gIsCokernel.ofIsoColimit (Cofork.ext (Iso.refl _) (by simp [Sfun]))
    have hf' : Epi (hi.lift (KernelFork.ofι Sfun.f Sfun.zero)) := by
      have heq : hi.lift (KernelFork.ofι Sfun.f Sfun.zero) = 𝟙 Sfun.X₁ :=
        Fork.IsLimit.hom_ext hi (by simp)
      exact ⟨fun g₁ g₂ h ↦ by
        dsimp at g₁ g₂
        rw [← Category.id_comp g₁, ← Category.id_comp g₂, ← heq, h]⟩
    have hg' : Mono (hp.desc (CokernelCofork.ofπ Sfun.g Sfun.zero)) := by
      have heq : hp.desc (CokernelCofork.ofπ Sfun.g Sfun.zero) = 𝟙 Sfun.X₃ :=
        Cofork.IsColimit.hom_ext hp (by simp)
      exact ⟨fun g₁ g₂ h ↦ by
        dsimp at g₁ g₂
        rw [← Category.comp_id g₁, ← Category.comp_id g₂, ← heq, h]⟩
    let hl : Sfun.LeftHomologyData :=
      { K := Sfun.X₁
        H := Z
        i := Sfun.f
        π := 0
        wi := Sfun.zero
        hi := hi
        wπ := comp_zero
        hπ := CokernelCofork.IsColimit.ofEpiOfIsZero _ hf' hZ }
    let hr : Sfun.RightHomologyData :=
      { Q := Sfun.X₃
        H := Z
        p := Sfun.g
        ι := 0
        wp := Sfun.zero
        hp := hp
        wι := zero_comp
        hι := KernelFork.IsLimit.ofMonoOfIsZero _ hg' hZ }
    exact ⟨⟨{ left := hl, right := hr, iso := Iso.refl Z }, hZ⟩⟩
  have hSfunShort : Sfun.ShortExact := ShortComplex.ShortExact.mk' hSfunExact hMonoFun hEpiFun
  have : (colim (J := Discrete I) (C := C)).PreservesZeroMorphisms :=
    ⟨fun F G ↦ by apply colimit.hom_ext; intro j; simp⟩
  have hColim : (Sfun.map colim).ShortExact := hSfunShort.map_of_exact colim
  refine ShortComplex.shortExact_of_iso ?_ hColim
  refine ShortComplex.isoMk
    (Limits.Sigma.isoColimit Sfun.X₁).symm
    (Limits.Sigma.isoColimit Sfun.X₂).symm
    (Limits.Sigma.isoColimit Sfun.X₃).symm ?_ ?_
  · apply colimit.hom_ext
    rintro ⟨i⟩
    simp [Sfun]
  · apply colimit.hom_ext
    rintro ⟨i⟩
    simp [Sfun]

/-- For any object property `Y` in an abelian category with exact `I`-indexed coproducts,
the `Y`-injectively pure exact structure is closed under `I`-indexed coproducts of conflations. -/
theorem injectivePure_conflation_sigma {C : Type u} [Category.{v} C] [Abelian C]
    (Y : ObjectProperty C) {I : Type w}
    [HasColimitsOfShape (Discrete I) C] [HasExactColimitsOfShape (Discrete I) C]
    (S : I → ShortComplex C)
    (hS : ∀ i, (injectivePure (ExactStructure.abelian C) Y).Conflation (S i)) :
    (injectivePure (ExactStructure.abelian C) Y).Conflation
      (ShortComplex.mk (Limits.Sigma.map fun i ↦ (S i).f)
        (Limits.Sigma.map fun i ↦ (S i).g) (by
          apply Limits.Sigma.hom_ext
          intro i
          simp)) := by
  simp only [injectivePure_conflation_iff, abelian_conflation] at hS ⊢
  refine ⟨sigma_shortExact S (fun i ↦ (hS i).1), fun Q hQ φ ↦ ?_⟩
  choose g hg using fun i ↦ (hS i).2 hQ (Limits.Sigma.ι (fun j ↦ (S j).X₁) i ≫ φ)
  refine ⟨Limits.Sigma.desc g, ?_⟩
  apply Limits.Sigma.hom_ext
  intro i
  simp [hg i]

/-- For a balanced pair `(X, Y)` with `X` admissible and `I : Type w` such that `C` has exact
`I`-indexed coproducts, `h.exactStructure`-conflations are closed under `I`-indexed coproducts. -/
theorem IsBalancedPair.exactStructure_conflation_sigma {C : Type u} [Category.{v} C] [Abelian C]
    {X Y : ObjectProperty C} (h : IsBalancedPair X Y) (hadm : IsAdmissible X) {I : Type w}
    [HasColimitsOfShape (Discrete I) C] [HasExactColimitsOfShape (Discrete I) C]
    (S : I → ShortComplex C) (hS : ∀ i, h.exactStructure.Conflation (S i)) :
    h.exactStructure.Conflation
      (ShortComplex.mk (Limits.Sigma.map fun i ↦ (S i).f)
        (Limits.Sigma.map fun i ↦ (S i).g) (by
          apply Limits.Sigma.hom_ext
          intro i
          simp)) := by
  rw [h.exactStructure_eq_injectivePure hadm] at hS ⊢
  exact injectivePure_conflation_sigma Y S hS

/-- For any ring `R : Type u` and any index type `J : Type v`, `ModuleCat.{v} R` has exact
discrete colimits of shape `Discrete J`. -/
theorem hasExactColimitsOfShape_discrete_moduleCat (R : Type u) [Ring R] (J : Type v) :
    HasExactColimitsOfShape (Discrete J) (ModuleCat.{v} R) := by
  have : HasExactColimitsOfShape (Discrete J) AddCommGrpCat.{v} := AB4OfSize.ofShape J
  have : PreservesColimitsOfShape (Discrete J) (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) :=
    inferInstance
  have : PreservesFiniteLimits (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  have : ReflectsFiniteLimits (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  exact HasExactColimitsOfShape.domain_of_functor (Discrete J)
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})

/-- In `ModuleCat.{v} R`, `h.exactStructure`-conflations for any admissible balanced pair `(X, Y)`
are closed under `I`-indexed coproducts for `I : Type v`. -/
theorem IsBalancedPair.moduleCat_conflation_sigma {R : Type u} [Ring R]
    {X Y : ObjectProperty (ModuleCat.{v} R)} (h : IsBalancedPair X Y) (hadm : IsAdmissible X)
    {I : Type v} (S : I → ShortComplex (ModuleCat.{v} R))
    (hS : ∀ i, h.exactStructure.Conflation (S i)) :
    h.exactStructure.Conflation
      (ShortComplex.mk (Limits.Sigma.map fun i ↦ (S i).f)
        (Limits.Sigma.map fun i ↦ (S i).g) (by
          apply Limits.Sigma.hom_ext
          intro i
          simp)) := by
  have := hasExactColimitsOfShape_discrete_moduleCat R I
  exact h.exactStructure_conflation_sigma hadm S hS

/-- For a balanced pair `(X, Y)` with `X` admissible, `X` is closed under discrete colimits of any
index type `J : Type w` whenever they exist. -/
theorem IsBalancedPair.isClosedUnderColimitsOfShape_left {C : Type u} [Category.{v} C] [Abelian C]
    {X Y : ObjectProperty C} (h : IsBalancedPair X Y) (hadm : IsAdmissible X) (J : Type w) :
    X.IsClosedUnderColimitsOfShape (Discrete J) := by
  refine ⟨fun A ⟨p⟩ ↦ ?_⟩
  rw [← h.isProjective_exactStructure_eq hadm]
  refine isProjective_iff.mpr fun {B M g} hg f ↦ ?_
  choose l hl using fun j : J ↦
    isProjective_iff.mp ((h.isProjective_exactStructure_eq hadm).symm ▸ p.prop_diag_obj ⟨j⟩)
      hg (p.ι.app ⟨j⟩ ≫ f)
  let coc : Cocone p.diag :=
    { pt := B
      ι := Discrete.natTrans (fun ⟨j⟩ ↦ l j) }
  refine ⟨p.isColimit.desc coc, p.isColimit.hom_ext fun ⟨j⟩ ↦ ?_⟩
  rw [← Category.assoc, p.isColimit.fac coc ⟨j⟩]
  exact hl j

/-- For a balanced pair `(X, Y)` with `X` admissible, `Y` is closed under discrete limits of any
index type `J : Type w` whenever they exist. -/
theorem IsBalancedPair.isClosedUnderLimitsOfShape_right {C : Type u} [Category.{v} C] [Abelian C]
    {X Y : ObjectProperty C} (h : IsBalancedPair X Y) (hadm : IsAdmissible X) (J : Type w) :
    Y.IsClosedUnderLimitsOfShape (Discrete J) := by
  rw [ObjectProperty.isClosedUnderLimitsOfShape_iff_op]
  have hcoadm : IsCoadmissible Y := h.isAdmissible_iff_isCoadmissible.mp hadm
  have : Y.op.IsClosedUnderColimitsOfShape (Discrete J) :=
    h.op.isClosedUnderColimitsOfShape_left ((isAdmissible_op_iff Y).mpr hcoadm) J
  exact ObjectProperty.IsClosedUnderColimitsOfShape.of_equivalence (Discrete.opposite J).symm

end CoproductStability

section Witnesses

/-- In a category with enough projectives, the class of projective objects is admissible. -/
theorem isAdmissible_isProjective {C : Type u} [Category.{v} C] [EnoughProjectives C] :
    IsAdmissible (CategoryTheory.isProjective C) := by
  intro A M f hf
  have hpi := hf.lift_comp (inferInstance : Projective (Projective.over M)) (Projective.π M)
  exact epi_of_epi_fac hpi

/-- In a category with enough injectives, the class of injective objects is coadmissible. -/
theorem isCoadmissible_isInjective {C : Type u} [Category.{v} C] [EnoughInjectives C] :
    IsCoadmissible (CategoryTheory.isInjective C) := by
  intro N B f hf
  have hiota := hf.comp_desc (inferInstance : Injective (Injective.under N)) (Injective.ι N)
  exact mono_of_mono_fac hiota

private noncomputable abbrev projResKer {C : Type u} [Category.{v} C] [Abelian C]
    [EnoughProjectives C] (M : C) : ℕ → C :=
  Nat.rec M (fun (_ : ℕ) (K : C) ↦ kernel (Projective.π K))

private lemma hasBalancedResolution_isProjective_isInjective {C : Type u} [Category.{v} C]
    [Abelian C] [EnoughProjectives C] :
    HasBalancedResolution (CategoryTheory.isProjective C) (CategoryTheory.isInjective C) := by
  intro M
  refine ⟨fun n ↦ Projective.over (projResKer M n),
    fun n ↦ Projective.π (projResKer M (n + 1)) ≫ kernel.ι (Projective.π (projResKer M n)),
    Projective.π M, fun _ ↦ inferInstance, ?_, ?_, ?_, ?_⟩
  · dsimp [projResKer]
    rw [Category.assoc, kernel.condition, comp_zero]
  · intro n
    rw [Category.assoc, kernel.condition_assoc, zero_comp, comp_zero]
  · intro X' hX'
    have : Projective X' := hX'
    refine ⟨fun f ↦ ⟨Projective.factorThru f (Projective.π M), Projective.factorThru_comp _ _⟩,
      fun f hf ↦ ?_, fun n f hf ↦ ?_⟩
    · refine ⟨Projective.factorThru (kernel.lift (Projective.π M) f hf)
        (Projective.π (projResKer M 1)), ?_⟩
      dsimp [projResKer]
      rw [← Category.assoc, Projective.factorThru_comp, kernel.lift_ι]
    · have hf' : f ≫ Projective.π (projResKer M (n + 1)) = 0 := by
        rw [← cancel_mono (kernel.ι (Projective.π (projResKer M n))), zero_comp, Category.assoc]
        exact hf
      refine ⟨Projective.factorThru (kernel.lift (Projective.π (projResKer M (n + 1))) f hf')
        (Projective.π (projResKer M (n + 2))), ?_⟩
      rw [← Category.assoc, Projective.factorThru_comp, kernel.lift_ι]
  · intro Y' hY'
    have : Injective Y' := hY'
    refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_, fun n f hf ↦ ?_⟩
    · rw [← cancel_epi (Projective.π M), hf, comp_zero]
    · have hf' : kernel.ι (Projective.π M) ≫ f = 0 := by
        refine (cancel_epi (Projective.π (projResKer M 1))).mp ?_
        rw [comp_zero, ← Category.assoc]
        exact hf
      exact ⟨Abelian.epiDesc (Projective.π M) f hf', Abelian.comp_epiDesc (Projective.π M) f hf'⟩
    · have hf' : kernel.ι (Projective.π (projResKer M (n + 1))) ≫ f = 0 := by
        refine (cancel_epi (Projective.π (projResKer M (n + 2)))).mp ?_
        rw [comp_zero, ← Category.assoc]
        exact hf
      refine ⟨Injective.factorThru
        (Abelian.epiDesc (Projective.π (projResKer M (n + 1))) f hf')
        (kernel.ι (Projective.π (projResKer M n))), ?_⟩
      rw [Category.assoc, Injective.comp_factorThru, Abelian.comp_epiDesc]

/-- In an abelian category with enough projectives and enough injectives,
`(isProjective C, isInjective C)` forms a balanced pair. -/
theorem isBalancedPair_isProjective_isInjective {C : Type u} [Category.{v} C] [Abelian C]
    [EnoughProjectives C] [EnoughInjectives C] :
    IsBalancedPair (CategoryTheory.isProjective C) (CategoryTheory.isInjective C) where
  containsZero_left :=
    { exists_zero := ⟨0, isZero_zero C, (isZero_zero C).projective⟩ }
  containsZero_right :=
    { exists_zero := ⟨0, isZero_zero C, (isZero_zero C).injective⟩ }
  closedUnderBinaryProducts_left := by
    have : (CategoryTheory.isProjective C).IsClosedUnderIsomorphisms :=
      ⟨fun e h ↦ Projective.of_iso e h⟩
    exact (CategoryTheory.isProjective C).isClosedUnderBinaryProducts_of_prop_biprod
      fun _ _ _ _ ↦ inferInstance
  closedUnderBinaryProducts_right := by
    have : (CategoryTheory.isInjective C).IsClosedUnderIsomorphisms :=
      ⟨fun e h ↦ Injective.of_iso e h⟩
    exact (CategoryTheory.isInjective C).isClosedUnderBinaryProducts_of_prop_biprod
      fun _ _ _ _ ↦ inferInstance
  stableUnderRetracts_left :=
    { of_retract := fun r h ↦ by
        let : Projective _ := h
        exact ⟨fun f e _ ↦ ⟨r.i ≫ Projective.factorThru (r.r ≫ f) e, by
          rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, r.retract,
            Category.id_comp]⟩⟩ }
  stableUnderRetracts_right :=
    { of_retract := fun r h ↦ by
        let : Injective _ := h
        exact ⟨fun g f _ ↦ ⟨Injective.factorThru (g ≫ r.i) f ≫ r.r, by
          rw [← Category.assoc, Injective.comp_factorThru, Category.assoc, r.retract,
            Category.comp_id]⟩⟩ }
  contravariantlyFinite_left :=
    { exists_rightApproximation := fun M ↦ ⟨Projective.over M, Projective.π M,
        inferInstance, fun _ hQ g ↦ by
          let : Projective _ := hQ
          exact ⟨Projective.factorThru g (Projective.π M), Projective.factorThru_comp _ _⟩⟩ }
  covariantlyFinite_right :=
    { exists_leftApproximation := fun N ↦ ⟨Injective.under N, Injective.ι N,
        inferInstance, fun _ hQ g ↦ by
          let : Injective _ := hQ
          exact ⟨Injective.factorThru g (Injective.ι N), Injective.comp_factorThru _ _⟩⟩ }
  hasBalancedResolution := hasBalancedResolution_isProjective_isInjective
  hasBalancedCoresolution := by
    rw [hasBalancedCoresolution_iff_op]
    have h1 : (CategoryTheory.isInjective C).op = CategoryTheory.isProjective Cᵒᵖ := by
      ext X
      exact Injective.injective_iff_projective_op (J := X.unop)
    have h2 : (CategoryTheory.isProjective C).op = CategoryTheory.isInjective Cᵒᵖ := by
      ext X
      exact Injective.projective_iff_injective_op (P := X.unop)
    rw [h1, h2]
    exact hasBalancedResolution_isProjective_isInjective

/-- In `ModuleCat.{0} ℤ`, `(isProjective, isInjective)` forms a balanced pair. -/
theorem isBalancedPair_isProjective_isInjective_intMod :
    IsBalancedPair (CategoryTheory.isProjective (ModuleCat.{0} ℤ))
      (CategoryTheory.isInjective (ModuleCat.{0} ℤ)) := by
  have : EnoughProjectives (ModuleCat.{0} ℤ) := ModuleCat.enoughProjectives
  have : EnoughInjectives (ModuleCat.{0} ℤ) := by
    refine ⟨fun M ↦ ?_⟩
    obtain ⟨_, _, _, _, hpree⟩ :=
      (PaperLib.CategoryTheory.Exact.ExactStructure.isCotorsionPair_iff _ _ _).mp
        isCotorsionPair_top_isInjective_ab
    obtain ⟨S, hS, hX₁, hJ, _⟩ :=
      (PaperLib.CategoryTheory.Exact.ExactStructure.hasSpecialPreenvelope_iff _ _ _ _).mp
        (hpree M)
    subst hX₁
    have hSS : S.ShortExact := (abelian_conflation S).mp hS
    have hInj : Injective S.X₂ := (abelian_isInjective_iff S.X₂).mp hJ
    exact ⟨{ J := S.X₂
             injective := hInj
             f := S.f
             mono := hSS.mono_f }⟩
  exact isBalancedPair_isProjective_isInjective

/-- In `ModuleCat.{0} ℤ`, `isProjective` is admissible. -/
theorem isAdmissible_isProjective_intMod :
    IsAdmissible (CategoryTheory.isProjective (ModuleCat.{0} ℤ)) := by
  have : EnoughProjectives (ModuleCat.{0} ℤ) := ModuleCat.enoughProjectives
  exact isAdmissible_isProjective

/-- For `(isProjective C, isInjective C)`, the induced exact structure coincides with
`ExactStructure.abelian C`. -/
theorem exactStructure_isProjective_isInjective_eq_abelian {C : Type u} [Category.{v} C]
    [Abelian C] [EnoughProjectives C] [EnoughInjectives C] :
    (isBalancedPair_isProjective_isInjective (C := C)).exactStructure =
      ExactStructure.abelian C := by
  ext S
  rw [IsBalancedPair.exactStructure_conflation_iff, abelian_conflation]
  refine ⟨fun h ↦ h.1, fun hSS ↦ ⟨hSS, fun Q hQ f ↦ ?_⟩⟩
  let : Projective Q := hQ
  have := hSS.epi_g
  exact ⟨Projective.factorThru f S.g, Projective.factorThru_comp _ _⟩

/-- On `ModuleCat.{0} ℚ`, taking `X := {V | Module.finrank ℚ V ≠ 1}` and `Y := ⊤` yields all
balanced-pair conditions except retract stability, together with admissibility and coadmissibility,
while `ℚ ∉ X` despite `ℚ` being projective relative to `projectivePure X`. -/
theorem exists_balancedData_not_isStableUnderRetracts :
    ∃ (X Y : ObjectProperty (ModuleCat.{0} ℚ)),
      X.ContainsZero ∧ Y.ContainsZero ∧
      X.IsClosedUnderBinaryProducts ∧ Y.IsClosedUnderBinaryProducts ∧
      IsContravariantlyFinite X ∧ IsCovariantlyFinite Y ∧
      HasBalancedResolution X Y ∧ HasBalancedCoresolution X Y ∧
      IsAdmissible X ∧ IsCoadmissible Y ∧
      ¬ X (ModuleCat.of ℚ ℚ) ∧
      (projectivePure (ExactStructure.abelian (ModuleCat.{0} ℚ)) X).isProjective
        (ModuleCat.of ℚ ℚ) ∧
      ¬ X.IsStableUnderRetracts := by
  let X : ObjectProperty (ModuleCat.{0} ℚ) := fun V ↦ Module.finrank ℚ V ≠ 1
  let Y : ObjectProperty (ModuleCat.{0} ℚ) := ⊤
  have hSubsingleton : ∀ (V : Type) [AddCommGroup V] [Module ℚ V],
      Subsingleton V → Module.finrank ℚ V ≠ 1 := by
    intro V _ _ hSub h1
    have hr : 1 ≤ Module.rank ℚ V := (Module.rank_eq_one_iff_finrank_eq_one.mpr h1).ge
    obtain ⟨f, hf⟩ := Module.one_le_rank_iff.mp hr
    exact zero_ne_one (hf (Subsingleton.elim (f 0) (f 1)))
  have hBiprod : ∀ V₁ V₂ : ModuleCat.{0} ℚ, X V₁ → X V₂ → X (V₁ ⊞ V₂) := by
    intro V₁ V₂ h₁ h₂
    by_cases hs₁ : Subsingleton ↥V₁
    · have hfst0 : (biprod.fst : V₁ ⊞ V₂ ⟶ V₁) = 0 := by
        ext x
        exact Subsingleton.elim _ _
      have hsndIso : IsIso (biprod.snd : V₁ ⊞ V₂ ⟶ V₂) := by
        refine ⟨biprod.inr, ?_, biprod.inr_snd⟩
        rw [← biprod.total, hfst0, zero_comp, zero_add]
      let e : ↥(V₁ ⊞ V₂) ≃ₗ[ℚ] ↥V₂ := (asIso (biprod.snd : V₁ ⊞ V₂ ⟶ V₂)).toLinearEquiv
      change Module.finrank ℚ ↥(V₁ ⊞ V₂) ≠ 1
      rw [e.finrank_eq]
      exact h₂
    · by_cases hs₂ : Subsingleton ↥V₂
      · have hsnd0 : (biprod.snd : V₁ ⊞ V₂ ⟶ V₂) = 0 := by
          ext x
          exact Subsingleton.elim _ _
        have hfstIso : IsIso (biprod.fst : V₁ ⊞ V₂ ⟶ V₁) := by
          refine ⟨biprod.inl, ?_, biprod.inl_fst⟩
          rw [← biprod.total, hsnd0, zero_comp, add_zero]
        let e : ↥(V₁ ⊞ V₂) ≃ₗ[ℚ] ↥V₁ := (asIso (biprod.fst : V₁ ⊞ V₂ ⟶ V₁)).toLinearEquiv
        change Module.finrank ℚ ↥(V₁ ⊞ V₂) ≠ 1
        rw [e.finrank_eq]
        exact h₁
      · rw [not_subsingleton_iff_nontrivial] at hs₁ hs₂
        obtain ⟨v₁, hv₁⟩ := exists_ne (0 : ↥V₁)
        obtain ⟨v₂, hv₂⟩ := exists_ne (0 : ↥V₂)
        let u : Bool → ↥(V₁ ⊞ V₂) := fun b ↦
          Bool.rec ((biprod.inl : V₁ ⟶ V₁ ⊞ V₂) v₁) ((biprod.inr : V₂ ⟶ V₁ ⊞ V₂) v₂) b
        have hu : LinearIndependent ℚ u := by
          rw [Fintype.linearIndependent_iff]
          intro c hc b
          have hc1 := congrArg (fun z ↦ (biprod.fst : V₁ ⊞ V₂ ⟶ V₁) z) hc
          have hc2 := congrArg (fun z ↦ (biprod.snd : V₁ ⊞ V₂ ⟶ V₂) z) hc
          simp only [Fintype.sum_bool, u, map_add, map_smul, map_zero,
            ← ConcreteCategory.comp_apply, biprod.inr_fst, biprod.inl_fst,
            ConcreteCategory.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
            smul_zero, zero_add] at hc1
          simp only [Fintype.sum_bool, u, map_add, map_smul, map_zero,
            ← ConcreteCategory.comp_apply, biprod.inr_snd, biprod.inl_snd,
            ConcreteCategory.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
            smul_zero, add_zero] at hc2
          cases b
          · exact (smul_eq_zero.mp hc1).resolve_right hv₁
          · exact (smul_eq_zero.mp hc2).resolve_right hv₂
        have hle : (2 : Cardinal) ≤ Module.rank ℚ ↥(V₁ ⊞ V₂) := by
          have hcard := hu.cardinal_le_rank
          simpa using hcard
        intro h1
        rw [← Module.rank_eq_one_iff_finrank_eq_one] at h1
        rw [h1] at hle
        exact absurd hle (by norm_num)
  have hDouble : ∀ M : ModuleCat.{0} ℚ, X (M ⊞ M) := by
    intro M
    by_cases hM : X M
    · exact hBiprod M M hM hM
    · have h1 : Module.finrank ℚ M = 1 := not_not.mp hM
      have hr : 1 ≤ Module.rank ℚ M := (Module.rank_eq_one_iff_finrank_eq_one.mpr h1).ge
      obtain ⟨f, hf⟩ := Module.one_le_rank_iff.mp hr
      have hm : f 1 ≠ 0 := fun h0 ↦ one_ne_zero (hf (h0.trans (map_zero f).symm))
      let u : Bool → ↥(M ⊞ M) := fun b ↦
        Bool.rec ((biprod.inl : M ⟶ M ⊞ M) (f 1)) ((biprod.inr : M ⟶ M ⊞ M) (f 1)) b
      have hu : LinearIndependent ℚ u := by
        rw [Fintype.linearIndependent_iff]
        intro c hc b
        have hc1 := congrArg (fun z ↦ (biprod.fst : M ⊞ M ⟶ M) z) hc
        have hc2 := congrArg (fun z ↦ (biprod.snd : M ⊞ M ⟶ M) z) hc
        simp only [Fintype.sum_bool, u, map_add, map_smul, map_zero,
          ← ConcreteCategory.comp_apply, biprod.inr_fst, biprod.inl_fst,
          ConcreteCategory.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
          smul_zero, zero_add] at hc1
        simp only [Fintype.sum_bool, u, map_add, map_smul, map_zero,
          ← ConcreteCategory.comp_apply, biprod.inr_snd, biprod.inl_snd,
          ConcreteCategory.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
          smul_zero, add_zero] at hc2
        cases b
        · exact (smul_eq_zero.mp hc1).resolve_right hm
        · exact (smul_eq_zero.mp hc2).resolve_right hm
      have hle : (2 : Cardinal) ≤ Module.rank ℚ ↥(M ⊞ M) := by
        simpa using hu.cardinal_le_rank
      intro h1'
      rw [← Module.rank_eq_one_iff_finrank_eq_one] at h1'
      rw [h1'] at hle
      exact absurd hle (by norm_num)
  have hX0 : X.ContainsZero :=
    { exists_zero := ⟨0, isZero_zero _, by
        have hSub : Subsingleton ↥(0 : ModuleCat.{0} ℚ) := ⟨fun x y ↦ by
          have hid : (𝟙 (0 : ModuleCat.{0} ℚ)) = 0 := (isZero_zero _).eq_of_src _ _
          have hx := congrArg (fun f : (0 : ModuleCat.{0} ℚ) ⟶ 0 ↦ f x) hid
          have hy := congrArg (fun f : (0 : ModuleCat.{0} ℚ) ⟶ 0 ↦ f y) hid
          simp only [ConcreteCategory.id_apply, ModuleCat.hom_zero,
            LinearMap.zero_apply] at hx hy
          exact hx.trans hy.symm⟩
        exact hSubsingleton ↥(0 : ModuleCat.{0} ℚ) hSub⟩ }
  have hXiso : X.IsClosedUnderIsomorphisms :=
    { of_iso := fun e hA ↦ by
        change Module.finrank ℚ _ ≠ 1
        rw [← e.toLinearEquiv.finrank_eq]
        exact hA }
  have hXbin : X.IsClosedUnderBinaryProducts :=
    X.isClosedUnderBinaryProducts_of_prop_biprod hBiprod
  have hXcf : IsContravariantlyFinite X :=
    { exists_rightApproximation := fun M ↦ ⟨M ⊞ M, biprod.fst, hDouble M,
        fun _ _ g ↦ ⟨g ≫ biprod.inl, by simp⟩⟩ }
  have hXadm : IsAdmissible X := by
    intro A M f hf
    have hfac := hf.lift_comp (hDouble M) (biprod.fst : M ⊞ M ⟶ M)
    have : Epi (biprod.fst : M ⊞ M ⟶ M) := ⟨fun g₁ g₂ h ↦ by
      rw [← Category.id_comp g₁, ← Category.id_comp g₂,
        ← biprod.inl_fst (X := M) (Y := M), Category.assoc, h, ← Category.assoc]⟩
    exact epi_of_epi_fac hfac
  have hYcoadm : IsCoadmissible Y := by
    intro N B f hf
    have hfac := hf.comp_desc (trivial : Y N) (𝟙 N)
    exact mono_of_mono_fac hfac
  have hRes : HasBalancedResolution X Y := by
    intro M
    refine ⟨fun _ ↦ M ⊞ M, fun _ ↦ biprod.fst ≫ biprod.inr, biprod.fst,
      fun _ ↦ hDouble M, ?_, ?_, ?_, ?_⟩
    · rw [Category.assoc, biprod.inr_fst, comp_zero]
    · intro n
      rw [Category.assoc, biprod.inr_fst_assoc, zero_comp, comp_zero]
    · intro X' _
      refine ⟨fun f ↦ ⟨f ≫ biprod.inl, by simp⟩, fun f hf ↦ ?_, fun _ f hf ↦ ?_⟩
      · refine ⟨f ≫ biprod.snd ≫ biprod.inl, ?_⟩
        apply biprod.hom_ext
        · simp [hf]
        · simp
      · have hffst : f ≫ biprod.fst = 0 := by
          have := congrArg (fun φ : X' ⟶ M ⊞ M ↦ φ ≫ biprod.snd) hf
          simpa [Category.assoc] using this
        refine ⟨f ≫ biprod.snd ≫ biprod.inl, ?_⟩
        apply biprod.hom_ext
        · simp [hffst]
        · simp
    · intro Y' _
      refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_, fun _ f hf ↦ ?_⟩
      · have := congrArg (fun φ : M ⊞ M ⟶ Y' ↦ biprod.inl ≫ φ) hf
        simpa using this
      · have hinrf : (biprod.inr : M ⟶ M ⊞ M) ≫ f = 0 := by
          have := congrArg (fun φ : M ⊞ M ⟶ Y' ↦ biprod.inl ≫ φ) hf
          simpa [Category.assoc] using this
        refine ⟨biprod.inl ≫ f, ?_⟩
        apply biprod.hom_ext'
        · simp
        · simp [hinrf]
      · have hinrf : (biprod.inr : M ⟶ M ⊞ M) ≫ f = 0 := by
          have := congrArg (fun φ : M ⊞ M ⟶ Y' ↦ biprod.inl ≫ φ) hf
          simpa [Category.assoc] using this
        refine ⟨biprod.snd ≫ biprod.inl ≫ f, ?_⟩
        apply biprod.hom_ext'
        · simp
        · simp [hinrf]
  have hCores : HasBalancedCoresolution X Y := by
    intro N
    refine ⟨fun n ↦ match n with | 0 => N | _ + 1 => 0, fun _ ↦ 0, 𝟙 N,
      fun _ ↦ trivial, comp_zero, fun _ ↦ comp_zero, ?_, ?_⟩
    · intro Y' _
      refine ⟨fun f ↦ ⟨f, Category.id_comp f⟩,
        fun f hf ↦ ⟨0, zero_comp.trans (by rw [Category.id_comp] at hf; exact hf.symm)⟩,
        fun n f _ ↦ ⟨0, (isZero_zero _).eq_of_src _ _⟩⟩
    · intro X' _
      refine ⟨fun f hf ↦ by simpa using hf, fun f _ ↦ ⟨f, Category.comp_id f⟩,
        fun n f _ ↦ ⟨0, (isZero_zero _).eq_of_tgt _ _⟩⟩
  have hNotQ : ¬ X (ModuleCat.of ℚ ℚ) := by
    change ¬ (Module.finrank ℚ ℚ ≠ 1)
    rw [not_not]
    exact CommSemiring.finrank_self ℚ
  have hProjQ :
      (projectivePure (ExactStructure.abelian (ModuleCat.{0} ℚ)) X).isProjective
        (ModuleCat.of ℚ ℚ) := by
    let Q := ModuleCat.of ℚ ℚ
    have hQQ : (projectivePure (ExactStructure.abelian (ModuleCat.{0} ℚ)) X).isProjective
        (Q ⊞ Q) := isProjective_projectivePure _ _ (hDouble Q)
    exact (projectivePure (ExactStructure.abelian (ModuleCat.{0} ℚ)) X).isProjective.prop_of_retract
      ⟨biprod.inl, biprod.fst, by simp⟩ hQQ
  have hNotRetr : ¬ X.IsStableUnderRetracts := fun hr ↦
    hNotQ (hr.of_retract ⟨biprod.inl, biprod.fst, by simp⟩ (hDouble (ModuleCat.of ℚ ℚ)))
  exact ⟨X, Y, hX0, inferInstance, hXbin, inferInstance, hXcf, inferInstance, hRes, hCores,
    hXadm, hYcoadm, hNotQ, hProjQ, hNotRetr⟩

end Witnesses

end CategoryTheory.Abelian
