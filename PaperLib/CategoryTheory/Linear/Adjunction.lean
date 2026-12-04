/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Linear.LinearFunctor

import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Linear Adjunctions and Hom-Module Isomorphisms

Given an adjunction `adj : F ⊣ G` between `R`-linear preadditive categories `C` and `D` over a
semiring `R`, this module establishes automatic transfer of `R`-linearity between adjoint functors
and promotes the adjunction Hom-bijection `(F.obj X ⟶ Y) ≃ (X ⟶ G.obj Y)` to a natural
`R`-linear isomorphism of morphism modules. All declarations compile `sorry`-free under standard
Lean axioms.

## Main results

* `PaperLib.CategoryTheory.Adjunction.right_adjoint_linear`: if `F` is additive and `R`-linear,
  then its right adjoint `G` is `R`-linear.
* `PaperLib.CategoryTheory.Adjunction.left_adjoint_linear`: if `G` is additive and `R`-linear,
  then its left adjoint `F` is `R`-linear.
* `PaperLib.CategoryTheory.Adjunction.homLinearEquiv`: the `R`-linear isomorphism
  `(F.obj X ⟶ Y) ≃ₗ[R] (X ⟶ G.obj Y)` induced by `adj : F ⊣ G` when `F` is additive and
  `R`-linear, together with `homLinearEquiv_def`, `homLinearEquiv_apply`,
  `homLinearEquiv_symm_apply`, and naturality lemmas in both arguments.

## References

* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics, vol. 5,
  Springer-Verlag, New York, 1971, Chapter IV (Adjoints), DOI `10.1007/978-1-4612-9839-7`.
-/

public section

namespace PaperLib.CategoryTheory.Adjunction

open _root_.CategoryTheory

universe w v₁ v₂ u₁ u₂

section LinearAdjunction

variable {R : Type w} [Semiring R]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear R C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear R D]
  {F : C ⥤ D} {G : D ⥤ C}

/-- If `adj : F ⊣ G` is an adjunction between `R`-linear preadditive categories and `F` is
additive and `R`-linear, then the right adjoint `G` is `R`-linear. -/
theorem right_adjoint_linear (adj : F ⊣ G) [F.Additive] [F.Linear R] : G.Linear R where
  map_smul {Y₁ Y₂} g r := (adj.homAddEquiv (G.obj Y₁) Y₂).symm.injective <| by
    change (adj.homEquiv (G.obj Y₁) Y₂).symm (G.map (r • g)) =
      (adj.homEquiv (G.obj Y₁) Y₂).symm (r • G.map g)
    simp only [Adjunction.homEquiv_counit, Adjunction.counit_naturality,
      Functor.map_smul, Linear.comp_smul, Linear.smul_comp]

/-- If `adj : F ⊣ G` is an adjunction between `R`-linear preadditive categories and `G` is
additive and `R`-linear, then the left adjoint `F` is `R`-linear. -/
theorem left_adjoint_linear (adj : F ⊣ G) [G.Additive] [G.Linear R] : F.Linear R where
  map_smul {X₁ X₂} f r := by
    have _ : F.Additive := adj.left_adjoint_additive
    apply (adj.homAddEquiv X₁ (F.obj X₂)).injective
    change adj.homEquiv X₁ (F.obj X₂) (F.map (r • f)) =
      adj.homEquiv X₁ (F.obj X₂) (r • F.map f)
    simp only [Adjunction.homEquiv_unit, Adjunction.unit_naturality,
      Functor.map_smul, Linear.comp_smul, Linear.smul_comp]

variable (R) in
/-- `R`-linear promotion of `adj.homEquiv X Y : (F.obj X ⟶ Y) ≃ (X ⟶ G.obj Y)` for an adjunction
`adj : F ⊣ G` between `R`-linear preadditive categories with `[F.Additive] [F.Linear R]`. -/
@[expose] noncomputable def homLinearEquiv (adj : F ⊣ G) [F.Additive] [F.Linear R]
    (X : C) (Y : D) : (F.obj X ⟶ Y) ≃ₗ[R] (X ⟶ G.obj Y) where
  __ := adj.homAddEquiv X Y
  map_smul' r f := by
    have _ : G.Linear R := right_adjoint_linear adj
    change adj.homEquiv X Y (r • f) = r • adj.homEquiv X Y f
    simp only [Adjunction.homEquiv_unit, Functor.map_smul, Linear.comp_smul]

/-- The underlying additive equivalence of `homLinearEquiv R adj X Y` coincides definitionally with
`adj.homAddEquiv X Y`. -/
theorem homLinearEquiv_def (adj : F ⊣ G) [F.Additive] [F.Linear R] (X : C) (Y : D) :
    (homLinearEquiv R adj X Y).toAddEquiv = adj.homAddEquiv X Y :=
  rfl

/-- Forward evaluation of `homLinearEquiv R adj X Y` agrees with `adj.homEquiv X Y`. -/
@[simp, grind =]
theorem homLinearEquiv_apply (adj : F ⊣ G) [F.Additive] [F.Linear R]
    (X : C) (Y : D) (f : F.obj X ⟶ Y) :
    homLinearEquiv R adj X Y f = adj.homEquiv X Y f :=
  rfl

/-- Inverse evaluation of `homLinearEquiv R adj X Y` agrees with `(adj.homEquiv X Y).symm`. -/
@[simp, grind =]
theorem homLinearEquiv_symm_apply (adj : F ⊣ G) [F.Additive] [F.Linear R]
    (X : C) (Y : D) (g : X ⟶ G.obj Y) :
    (homLinearEquiv R adj X Y).symm g = (adj.homEquiv X Y).symm g :=
  rfl

/-- Left naturality of `homLinearEquiv R adj` with respect to morphisms in `C`. -/
theorem homLinearEquiv_natural_left (adj : F ⊣ G) [F.Additive] [F.Linear R]
    {X' X : C} {Y : D} (f : X' ⟶ X) (g : F.obj X ⟶ Y) :
    homLinearEquiv R adj X' Y (F.map f ≫ g) = f ≫ homLinearEquiv R adj X Y g :=
  adj.homEquiv_naturality_left f g

/-- Right naturality of `homLinearEquiv R adj` with respect to morphisms in `D`. -/
theorem homLinearEquiv_natural_right (adj : F ⊣ G) [F.Additive] [F.Linear R]
    {X : C} {Y Y' : D} (f : F.obj X ⟶ Y) (g : Y ⟶ Y') :
    homLinearEquiv R adj X Y' (f ≫ g) = homLinearEquiv R adj X Y f ≫ G.map g :=
  adj.homEquiv_naturality_right f g

/-- Left naturality of `(homLinearEquiv R adj).symm` with respect to morphisms in `C`. -/
theorem homLinearEquiv_symm_natural_left (adj : F ⊣ G) [F.Additive] [F.Linear R]
    {X' X : C} {Y : D} (f : X' ⟶ X) (g : X ⟶ G.obj Y) :
    (homLinearEquiv R adj X' Y).symm (f ≫ g) =
      F.map f ≫ (homLinearEquiv R adj X Y).symm g :=
  adj.homEquiv_naturality_left_symm f g

/-- Right naturality of `(homLinearEquiv R adj).symm` with respect to morphisms in `D`. -/
theorem homLinearEquiv_symm_natural_right (adj : F ⊣ G) [F.Additive] [F.Linear R]
    {X : C} {Y Y' : D} (f : X ⟶ G.obj Y) (g : Y ⟶ Y') :
    (homLinearEquiv R adj X Y').symm (f ≫ G.map g) =
      (homLinearEquiv R adj X Y).symm f ≫ g :=
  adj.homEquiv_naturality_right_symm f g

end LinearAdjunction

section SanityCheck

private example :
    let adj := _root_.CategoryTheory.Adjunction.id (C := ModuleCat ℤ)
    let _ : (𝟭 (ModuleCat ℤ)).Linear ℤ := right_adjoint_linear adj
    let _ : (𝟭 (ModuleCat ℤ)).Linear ℤ := left_adjoint_linear adj
    let X := ModuleCat.of ℤ ℤ
    homLinearEquiv ℤ adj X X (2 • 𝟙 X) = 2 • 𝟙 X ∧ (2 • 𝟙 X : X ⟶ X) ≠ 0 := by
  refine ⟨by rw [homLinearEquiv_apply]; rfl, ?_⟩
  intro h
  have h1 : (2 : ℤ) = 0 := by
    simpa using congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ f.hom 1) h
  omega

end SanityCheck

end PaperLib.CategoryTheory.Adjunction
