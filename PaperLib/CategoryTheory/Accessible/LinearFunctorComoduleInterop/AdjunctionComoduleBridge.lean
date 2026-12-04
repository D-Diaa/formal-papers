/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import PaperLib.CategoryTheory.Monoidal.Hopf.Comodule
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Whiskering

/-!
# Left-Linear Adjunctions and Hopf Comodule Action Bridge

This module establishes the interoperability bridge between left-linear functors, doctrinal
adjunctions, and internal right comodule categories over a comonoid object in a monoidal category,
proved entirely under standard Lean axioms:

1. **Left-linear natural transformations and `ofLaxLeftLinear` API**:
   characterizations `isLeftLinear_iff` and `isLeftLinear_iff_δₗ`, commutation formulas for
   vertical/horizontal composition and whiskering (`isLeftLinear_comp_whisker_simp`), and
   lineator recovery for `Functor.LeftLinear.ofLaxLeftLinear`.
2. **Projection morphism and doctrinal uniqueness**:
   for `adj : F ⊣ G` with `[Functor.OplaxLeftLinear F C]`, `projectionMorph adj C c d'` equals
   `(adj.rightAdjointLaxLeftLinear C).μₗ c d'`, satisfies mate and unit/counit factorizations,
   naturality, associativity, unitality, adjunction-composition compatibility, doctrinal
   uniqueness via counit or unit linearity, and strong-linearity promotion
   (`rightAdjointLeftLinearOfIsoProjection`, `rightAdjointLaxLinear_projectionMorph`).
3. **Left `V`-action on `RightComod V H` and cofree adjunction transport**:
   left tensoring `leftTensorComodObj` equips `RightComod V H` with `rightComodMonoidalLeftAction`,
   making `RightComod.forget H` strictly left-linear (`rightComodForgetLeftLinear`). The
   forgetful-cofree adjunction `rightComodForgetCofreeAdj H : RightComod.forget H ⊣
   cofreeRightComod H` induces projection morphisms with underlying maps `(α_ X Y H).inv`,
   yielding strong left-linearity `cofreeRightComodLeftLinear`, unit/counit linearity, and
   regular-comodule specialization (`rightComodObj_regular_actionLinear`).
4. **Isomorphism transport and cotensor-action natural isomorphism**:
   corestriction `RightComod.comap` is strictly left-linear (`comapLeftLinear`) and induces
   `comapEquiv` for comonoid isomorphisms. Transport along `RightComodObj.ofIso e₁ e₂` gives a
   left-`V`-linear natural isomorphism `cotensorActionOfIso e₁ e₂` packaged with its underlying
   `V`-endofunctor and regular-comodule comparisons in `rightComodObj_cotensorAction_iso`.
5. **Concrete non-degenerate witnesses**:
   diagonal comonoid `boolComonObj` on `Bool : Type 0`, involution automorphism `boolNotIso`,
   projection witness `cofreeRightComod_bool_projection_witness`, and cotensor transport witness
   `rightComodObj_bool_not_cotensor_witness`.

## Main declarations

All public declarations live in `namespace CategoryTheory.MonoidalActionEnrichedInterop`:

* `isLeftLinear_iff`, `isLeftLinear_iff_δₗ`, `isLeftLinear_comp_whisker_simp`,
  `ofLaxLeftLinear_μₗ_eq`, `ofLaxLeftLinear_δₗ_eq`, `ofLaxLeftLinear_μₗIso_hom`,
  `ofLaxLeftLinear_μₗIso_inv`, `isLeftLinear_ofLaxLeftLinear_iff`.
* `projectionMorph`, `projectionMorph_mate`, `rightAdjointLaxLeftLinear_eq_iff_isLeftLinear_counit`,
  `rightAdjointLaxLeftLinear_eq_iff_isLeftLinear_unit`, `rightAdjointLaxLeftLinear_comp`,
  `rightAdjointLeftLinearOfIsoProjection`, `rightAdjointLaxLinear_projectionMorph`.
* `leftTensorComodObj`, `rightComodMonoidalLeftAction`, `rightComodForgetLeftLinear`,
  `cofreeRightComod`, `rightComodForgetCofreeAdj`, `cofreeRightComodLeftLinear`,
  `tensorComodObjFunctor`, `tensorComodObjFunctorLeftLinear`,
  `rightComodObj_regular_actionLinear`.
* `comapLeftLinear`, `comapEquiv`, `cotensorActionOfIso`, `rightComodObj_cotensorAction_iso`.
* `boolComonObj`, `boolNotIso`, `cofreeRightComod_bool_projection_witness`,
  `rightComodObj_bool_not_cotensor_witness`.

## Source correspondence

* `AdjunctionComoduleBridge.tex` (`\label{sec:lahc-bridge}`):
  - `\label{prop:lahc-nattrans-api}`: `isLeftLinear_iff`, `isLeftLinear_iff_δₗ`,
    `isLeftLinear_comp_whisker_simp`.
  - `\label{prop:lahc-oflax}`: `ofLaxLeftLinear_μₗ_eq`, `ofLaxLeftLinear_δₗ_eq`,
    `ofLaxLeftLinear_μₗIso_hom`, `ofLaxLeftLinear_μₗIso_inv`, `isLeftLinear_ofLaxLeftLinear_iff`.
  - `\label{def:lahc-projection}`: `projectionMorph`, `rightAdjointLeftLinearOfIsoProjection`.
  - `\label{thm:lahc-doctrinal}`: `rightAdjointLaxLeftLinear_eq_iff_isLeftLinear_counit`,
    `rightAdjointLaxLeftLinear_eq_iff_isLeftLinear_unit`, `rightAdjointLaxLeftLinear_comp`,
    `rightAdjointLaxLinear_projectionMorph`.
  - `\label{def:lahc-comod-action}`: `leftTensorComodObj`, `rightComodMonoidalLeftAction`,
    `rightComodForgetLeftLinear`, `cofreeRightComod`, `rightComodForgetCofreeAdj`,
    `tensorComodObjFunctor`.
  - `\label{thm:lahc-cofree-linear}`: `cofreeRightComod_rightAdjointLaxLeftLinear_μₗ_hom`,
    `cofreeRightComod_isIso_μₗ`, `cofreeRightComodLeftLinear`,
    `rightComodObj_regular_actionLinear`.
  - `\label{def:lahc-cotensor-iso}`: `comapLeftLinear`, `comapEquiv`, `cotensorActionOfIso`.
  - `\label{thm:lahc-cotensor-iso}`: `rightComodObj_cotensorAction_iso`.
  - `\label{prop:lahc-witnesses}`: `boolComonObj`, `boolNotIso`,
    `cofreeRightComod_bool_projection_witness`, `rightComodObj_bool_not_cotensor_witness`.
-/

public section

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ u v

namespace CategoryTheory.MonoidalActionEnrichedInterop

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped ComonObj

/-! ### 1. Left-Linear Natural Transformations and `ofLaxLeftLinear` API -/

section LeftLinearNatTransAPI

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]
  {D' : Type u₃} [Category.{v₃} D'] [MonoidalLeftAction C D']
  {D'' : Type u₄} [Category.{v₄} D''] [MonoidalLeftAction C D'']

/-- A natural transformation between lax left-linear functors is left-linear iff it commutes
with the lax lineators `μₗ`. -/
theorem isLeftLinear_iff {F₁ F₂ : D ⥤ D'} [Functor.LaxLeftLinear F₁ C] [Functor.LaxLeftLinear F₂ C]
    (τ : F₁ ⟶ F₂) :
    NatTrans.IsLeftLinear τ C ↔
      ∀ (c : C) (d : D), μₗ F₁ c d ≫ τ.app (c ⊙ₗ d) = c ⊴ₗ τ.app d ≫ μₗ F₂ c d :=
  ⟨fun h ↦ h.μₗ_comp_app, fun h ↦ ⟨h⟩⟩

/-- Between strong left-linear functors, a natural transformation is left-linear iff it commutes
with the oplax lineators `δₗ`. -/
theorem isLeftLinear_iff_δₗ {F₁ F₂ : D ⥤ D'} [Functor.LeftLinear F₁ C] [Functor.LeftLinear F₂ C]
    (τ : F₁ ⟶ F₂) :
    NatTrans.IsLeftLinear τ C ↔
      ∀ (c : C) (d : D), τ.app (c ⊙ₗ d) ≫ δₗ F₂ c d = δₗ F₁ c d ≫ c ⊴ₗ τ.app d :=
  ⟨fun _ ↦ NatTrans.IsLeftLinear.app_comp_δₗ τ, NatTrans.IsLeftLinear.of_app_comp_δₗ τ⟩

/-- Commutation of `μₗ` with a vertical composite `τ ≫ τ'`. -/
@[reassoc]
theorem μₗ_comp_vcomp_app {F₁ F₂ F₃ : D ⥤ D'} [Functor.LaxLeftLinear F₁ C]
    [Functor.LaxLeftLinear F₂ C] [Functor.LaxLeftLinear F₃ C] (τ : F₁ ⟶ F₂) (τ' : F₂ ⟶ F₃)
    [NatTrans.IsLeftLinear τ C] [NatTrans.IsLeftLinear τ' C] (c : C) (d : D) :
    μₗ F₁ c d ≫ (τ ≫ τ').app (c ⊙ₗ d) = c ⊴ₗ (τ ≫ τ').app d ≫ μₗ F₃ c d :=
  NatTrans.IsLeftLinear.μₗ_comp_app (τ ≫ τ') c d

/-- Commutation of `δₗ` with a vertical composite `τ ≫ τ'`. -/
@[reassoc]
theorem vcomp_app_comp_δₗ {F₁ F₂ F₃ : D ⥤ D'} [Functor.LeftLinear F₁ C]
    [Functor.LeftLinear F₂ C] [Functor.LeftLinear F₃ C] (τ : F₁ ⟶ F₂) (τ' : F₂ ⟶ F₃)
    [NatTrans.IsLeftLinear τ C] [NatTrans.IsLeftLinear τ' C] (c : C) (d : D) :
    (τ ≫ τ').app (c ⊙ₗ d) ≫ δₗ F₃ c d = δₗ F₁ c d ≫ c ⊴ₗ (τ ≫ τ').app d :=
  NatTrans.IsLeftLinear.app_comp_δₗ (τ ≫ τ') c d

/-- Commutation of `μₗ` with a horizontal composite `τ ◫ σ`. -/
@[reassoc]
theorem μₗ_comp_hcomp_app {F₁ F₂ : D ⥤ D'} [Functor.LaxLeftLinear F₁ C]
    [Functor.LaxLeftLinear F₂ C] {G₁ G₂ : D' ⥤ D''} [Functor.LaxLeftLinear G₁ C]
    [Functor.LaxLeftLinear G₂ C] (τ : F₁ ⟶ F₂) (σ : G₁ ⟶ G₂) [NatTrans.IsLeftLinear τ C]
    [NatTrans.IsLeftLinear σ C] (c : C) (d : D) :
    μₗ (F₁ ⋙ G₁) c d ≫ (τ ◫ σ).app (c ⊙ₗ d) = c ⊴ₗ (τ ◫ σ).app d ≫ μₗ (F₂ ⋙ G₂) c d :=
  NatTrans.IsLeftLinear.μₗ_comp_app (τ ◫ σ) c d

/-- Commutation of `δₗ` with a horizontal composite `τ ◫ σ`. -/
@[reassoc]
theorem hcomp_app_comp_δₗ {F₁ F₂ : D ⥤ D'} [Functor.LeftLinear F₁ C] [Functor.LeftLinear F₂ C]
    {G₁ G₂ : D' ⥤ D''} [Functor.LeftLinear G₁ C] [Functor.LeftLinear G₂ C] (τ : F₁ ⟶ F₂)
    (σ : G₁ ⟶ G₂) [NatTrans.IsLeftLinear τ C] [NatTrans.IsLeftLinear σ C] (c : C) (d : D) :
    (τ ◫ σ).app (c ⊙ₗ d) ≫ δₗ (F₂ ⋙ G₂) c d = δₗ (F₁ ⋙ G₁) c d ≫ c ⊴ₗ (τ ◫ σ).app d :=
  NatTrans.IsLeftLinear.app_comp_δₗ (τ ◫ σ) c d

/-- Commutation of `μₗ` with left whiskering `Functor.whiskerLeft F σ`. -/
@[reassoc]
theorem μₗ_comp_whiskerLeft_app (F : D ⥤ D') [Functor.LaxLeftLinear F C] {G₁ G₂ : D' ⥤ D''}
    [Functor.LaxLeftLinear G₁ C] [Functor.LaxLeftLinear G₂ C] (σ : G₁ ⟶ G₂)
    [NatTrans.IsLeftLinear σ C] (c : C) (d : D) :
    μₗ (F ⋙ G₁) c d ≫ (Functor.whiskerLeft F σ).app (c ⊙ₗ d) =
      c ⊴ₗ (Functor.whiskerLeft F σ).app d ≫ μₗ (F ⋙ G₂) c d :=
  NatTrans.IsLeftLinear.μₗ_comp_app (Functor.whiskerLeft F σ) c d

/-- Commutation of `δₗ` with left whiskering `Functor.whiskerLeft F σ`. -/
@[reassoc]
theorem whiskerLeft_app_comp_δₗ (F : D ⥤ D') [Functor.LeftLinear F C] {G₁ G₂ : D' ⥤ D''}
    [Functor.LeftLinear G₁ C] [Functor.LeftLinear G₂ C] (σ : G₁ ⟶ G₂)
    [NatTrans.IsLeftLinear σ C] (c : C) (d : D) :
    (Functor.whiskerLeft F σ).app (c ⊙ₗ d) ≫ δₗ (F ⋙ G₂) c d =
      δₗ (F ⋙ G₁) c d ≫ c ⊴ₗ (Functor.whiskerLeft F σ).app d :=
  NatTrans.IsLeftLinear.app_comp_δₗ (Functor.whiskerLeft F σ) c d

/-- Commutation of `μₗ` with right whiskering `Functor.whiskerRight τ G`. -/
@[reassoc]
theorem μₗ_comp_whiskerRight_app {F₁ F₂ : D ⥤ D'} [Functor.LaxLeftLinear F₁ C]
    [Functor.LaxLeftLinear F₂ C] (τ : F₁ ⟶ F₂) [NatTrans.IsLeftLinear τ C] (G : D' ⥤ D'')
    [Functor.LaxLeftLinear G C] (c : C) (d : D) :
    μₗ (F₁ ⋙ G) c d ≫ (Functor.whiskerRight τ G).app (c ⊙ₗ d) =
      c ⊴ₗ (Functor.whiskerRight τ G).app d ≫ μₗ (F₂ ⋙ G) c d :=
  NatTrans.IsLeftLinear.μₗ_comp_app (Functor.whiskerRight τ G) c d

/-- Commutation of `δₗ` with right whiskering `Functor.whiskerRight τ G`. -/
@[reassoc]
theorem whiskerRight_app_comp_δₗ {F₁ F₂ : D ⥤ D'} [Functor.LeftLinear F₁ C]
    [Functor.LeftLinear F₂ C] (τ : F₁ ⟶ F₂) [NatTrans.IsLeftLinear τ C] (G : D' ⥤ D'')
    [Functor.LeftLinear G C] (c : C) (d : D) :
    (Functor.whiskerRight τ G).app (c ⊙ₗ d) ≫ δₗ (F₂ ⋙ G) c d =
      δₗ (F₁ ⋙ G) c d ≫ c ⊴ₗ (Functor.whiskerRight τ G).app d :=
  NatTrans.IsLeftLinear.app_comp_δₗ (Functor.whiskerRight τ G) c d

/-- Summary of composition and whiskering equivariance rules for left-linear natural
transformations. -/
theorem isLeftLinear_comp_whisker_simp {F₁ F₂ F₃ : D ⥤ D'} [Functor.LaxLeftLinear F₁ C]
    [Functor.LaxLeftLinear F₂ C] [Functor.LaxLeftLinear F₃ C] {G₁ G₂ : D' ⥤ D''}
    [Functor.LaxLeftLinear G₁ C] [Functor.LaxLeftLinear G₂ C] (τ : F₁ ⟶ F₂) (τ' : F₂ ⟶ F₃)
    (σ : G₁ ⟶ G₂) [NatTrans.IsLeftLinear τ C] [NatTrans.IsLeftLinear τ' C]
    [NatTrans.IsLeftLinear σ C] (c : C) (d : D) :
    (μₗ F₁ c d ≫ (τ ≫ τ').app (c ⊙ₗ d) = c ⊴ₗ (τ ≫ τ').app d ≫ μₗ F₃ c d) ∧
    (μₗ (F₁ ⋙ G₁) c d ≫ (τ ◫ σ).app (c ⊙ₗ d) =
      c ⊴ₗ (τ ◫ σ).app d ≫ μₗ (F₂ ⋙ G₂) c d) ∧
    (μₗ (F₁ ⋙ G₁) c d ≫ (Functor.whiskerLeft F₁ σ).app (c ⊙ₗ d) =
      c ⊴ₗ (Functor.whiskerLeft F₁ σ).app d ≫ μₗ (F₁ ⋙ G₂) c d) ∧
    (μₗ (F₁ ⋙ G₁) c d ≫ (Functor.whiskerRight τ G₁).app (c ⊙ₗ d) =
      c ⊴ₗ (Functor.whiskerRight τ G₁).app d ≫ μₗ (F₂ ⋙ G₁) c d) :=
  ⟨μₗ_comp_vcomp_app τ τ' c d, μₗ_comp_hcomp_app τ σ c d,
   μₗ_comp_whiskerLeft_app F₁ σ c d, μₗ_comp_whiskerRight_app τ G₁ c d⟩

/-- The oplax lineator of `Functor.LeftLinear.ofLaxLeftLinear F` equals `inv (μₗ F c d)`. -/
theorem ofLaxLeftLinear_δₗ_eq (F : D ⥤ D') [inst : Functor.LaxLeftLinear F C]
    [∀ (c : C) (d : D), IsIso (μₗ F c d)] (c : C) (d : D) :
    (Functor.LeftLinear.ofLaxLeftLinear (C := C) F).toOplaxLeftLinear.δₗ c d =
      CategoryTheory.inv (inst.μₗ c d) :=
  Functor.LeftLinear.ofLaxLeftLinear_δₗ (C := C) F c d

/-- The lax lineator of `Functor.LeftLinear.ofLaxLeftLinear F` agrees with `μₗ F c d`. -/
theorem ofLaxLeftLinear_μₗ_eq (F : D ⥤ D') [inst : Functor.LaxLeftLinear F C]
    [∀ (c : C) (d : D), IsIso (μₗ F c d)] (c : C) (d : D) :
    (Functor.LeftLinear.ofLaxLeftLinear (C := C) F).toLaxLeftLinear.μₗ c d = inst.μₗ c d := by
  have hcomp :
      (Functor.LeftLinear.ofLaxLeftLinear (C := C) F).toLaxLeftLinear.μₗ c d ≫
        (Functor.LeftLinear.ofLaxLeftLinear (C := C) F).toOplaxLeftLinear.δₗ c d =
          𝟙 (c ⊙ₗ F.obj d) :=
    (Functor.LeftLinear.ofLaxLeftLinear (C := C) F).μₗ_comp_δₗ c d
  rw [ofLaxLeftLinear_δₗ_eq (C := C) F c d] at hcomp
  rw [← cancel_mono (CategoryTheory.inv (inst.μₗ c d)), hcomp, IsIso.hom_inv_id]

/-- The forward morphism of `μₗIso` for `Functor.LeftLinear.ofLaxLeftLinear F` is `μₗ F c d`. -/
theorem ofLaxLeftLinear_μₗIso_hom (F : D ⥤ D') [inst : Functor.LaxLeftLinear F C]
    [∀ (c : C) (d : D), IsIso (μₗ F c d)] (c : C) (d : D) :
    let _ : Functor.LeftLinear F C := Functor.LeftLinear.ofLaxLeftLinear (C := C) F
    (Functor.LeftLinear.μₗIso F c d).hom = inst.μₗ c d :=
  ofLaxLeftLinear_μₗ_eq (C := C) F c d

/-- The inverse morphism of `μₗIso` for `Functor.LeftLinear.ofLaxLeftLinear F` is
`inv (μₗ F c d)`. -/
theorem ofLaxLeftLinear_μₗIso_inv (F : D ⥤ D') [inst : Functor.LaxLeftLinear F C]
    [∀ (c : C) (d : D), IsIso (μₗ F c d)] (c : C) (d : D) :
    let _ : Functor.LeftLinear F C := Functor.LeftLinear.ofLaxLeftLinear (C := C) F
    (Functor.LeftLinear.μₗIso F c d).inv = CategoryTheory.inv (inst.μₗ c d) :=
  ofLaxLeftLinear_δₗ_eq (C := C) F c d

/-- Left-linearity of `τ : F₁ ⟶ F₂` is preserved by `Functor.LeftLinear.ofLaxLeftLinear`. -/
theorem isLeftLinear_ofLaxLeftLinear_iff {F₁ F₂ : D ⥤ D'} [inst₁ : Functor.LaxLeftLinear F₁ C]
    [inst₂ : Functor.LaxLeftLinear F₂ C] [∀ (c : C) (d : D), IsIso (μₗ F₁ c d)]
    [∀ (c : C) (d : D), IsIso (μₗ F₂ c d)] (τ : F₁ ⟶ F₂) :
    @NatTrans.IsLeftLinear D _ D' _ F₁ F₂ τ C _ _ _ _
        (Functor.LeftLinear.ofLaxLeftLinear (C := C) F₁).toLaxLeftLinear
        (Functor.LeftLinear.ofLaxLeftLinear (C := C) F₂).toLaxLeftLinear ↔
      NatTrans.IsLeftLinear τ C := by
  constructor
  · intro h
    refine ⟨fun c d ↦ ?_⟩
    have hc := h.1 c d
    rwa [ofLaxLeftLinear_μₗ_eq (C := C) F₁ c d, ofLaxLeftLinear_μₗ_eq (C := C) F₂ c d] at hc
  · intro h
    exact @NatTrans.IsLeftLinear.mk D _ D' _ F₁ F₂ τ C _ _ _ _
      (Functor.LeftLinear.ofLaxLeftLinear (C := C) F₁).toLaxLeftLinear
      (Functor.LeftLinear.ofLaxLeftLinear (C := C) F₂).toLaxLeftLinear (fun c d ↦ by
        rw [ofLaxLeftLinear_μₗ_eq (C := C) F₁ c d, ofLaxLeftLinear_μₗ_eq (C := C) F₂ c d]
        exact h.μₗ_comp_app c d)

end LeftLinearNatTransAPI

/-! ### 2. Projection Morphism and Doctrinal Uniqueness for Right Adjoints -/

section ProjectionMorphism

/-- The projection morphism `c ⊙ₗ G.obj d' ⟶ G.obj (c ⊙ₗ d')` of an adjunction `adj : F ⊣ G`
with `[Functor.OplaxLeftLinear F C]`, defined as `(adj.rightAdjointLaxLeftLinear C).μₗ c d'`. -/
@[expose]
def projectionMorph {D : Type u₂} [Category.{v₂} D] {D' : Type u₃} [Category.{v₃} D']
    {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G) (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] [MonoidalLeftAction C D] [MonoidalLeftAction C D']
    [Functor.OplaxLeftLinear F C] (c : C) (d' : D') : c ⊙ₗ G.obj d' ⟶ G.obj (c ⊙ₗ d') :=
  (adj.rightAdjointLaxLeftLinear C).μₗ c d'

/-- Promotion of `G` to a strong left-linear functor whenever every `projectionMorph adj C c d'`
is an isomorphism. -/
@[instance_reducible]
noncomputable def rightAdjointLeftLinearOfIsoProjection {D : Type u₂} [Category.{v₂} D]
    {D' : Type u₃} [Category.{v₃} D'] {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G) (C : Type u₁)
    [Category.{v₁} C] [MonoidalCategory C] [MonoidalLeftAction C D] [MonoidalLeftAction C D']
    [Functor.OplaxLeftLinear F C] [hIso : ∀ (c : C) (d' : D'), IsIso (projectionMorph adj C c d')] :
    Functor.LeftLinear G C :=
  let _ : Functor.LaxLeftLinear G C := adj.rightAdjointLaxLeftLinear C
  have _ : ∀ (c : C) (d' : D'), IsIso (μₗ G c d') := hIso
  Functor.LeftLinear.ofLaxLeftLinear (C := C) G

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]
  {D' : Type u₃} [Category.{v₃} D'] [MonoidalLeftAction C D']
  {D'' : Type u₄} [Category.{v₄} D''] [MonoidalLeftAction C D'']

/-- Extensionality for `Functor.LaxLeftLinear` structures on a functor. -/
theorem laxLeftLinear_ext {G : D' ⥤ D} (h₁ h₂ : Functor.LaxLeftLinear G C)
    (h : ∀ (c : C) (d' : D'), h₁.μₗ c d' = h₂.μₗ c d') : h₁ = h₂ := by
  cases h₁; cases h₂; congr; funext c d'; exact h c d'

/-- Definitional formula for `projectionMorph`. -/
theorem projectionMorph_def {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G) [Functor.OplaxLeftLinear F C]
    (c : C) (d' : D') :
    projectionMorph adj C c d' = (adj.rightAdjointLaxLeftLinear C).μₗ c d' := rfl

/-- `projectionMorph adj C c d'` equals the adjunct of
`δₗ F c (G.obj d') ≫ c ⊴ₗ adj.counit.app d'`. -/
theorem projectionMorph_eq_homEquiv {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G)
    [Functor.OplaxLeftLinear F C] (c : C) (d' : D') :
    projectionMorph adj C c d' =
      adj.homEquiv _ _ (δₗ F c (G.obj d') ≫ c ⊴ₗ adj.counit.app d') :=
  adj.rightAdjointLaxLeftLinear_μₗ (C := C) c d'

/-- Unit-counit factorization of `projectionMorph`. -/
theorem projectionMorph_eq_unit_map {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G)
    [Functor.OplaxLeftLinear F C] (c : C) (d' : D') :
    projectionMorph adj C c d' =
      adj.unit.app (c ⊙ₗ G.obj d') ≫
        G.map (δₗ F c (G.obj d') ≫ c ⊴ₗ adj.counit.app d') := by
  rw [projectionMorph_eq_homEquiv, Adjunction.homEquiv_unit]

/-- Mate characterization of `projectionMorph`. -/
@[simp]
theorem projectionMorph_mate {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G) [Functor.OplaxLeftLinear F C]
    (c : C) (d' : D') :
    (adj.homEquiv (c ⊙ₗ G.obj d') (c ⊙ₗ d')).symm (projectionMorph adj C c d') =
      δₗ F c (G.obj d') ≫ c ⊴ₗ adj.counit.app d' := by
  rw [projectionMorph_eq_homEquiv]
  exact (adj.homEquiv (c ⊙ₗ G.obj d') (c ⊙ₗ d')).symm_apply_apply _

/-- Naturality of `projectionMorph` in `c : C`. -/
@[reassoc]
theorem projectionMorph_naturality_left {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G)
    [Functor.OplaxLeftLinear F C] {c₁ c₂ : C} (f : c₁ ⟶ c₂) (d' : D') :
    f ⊵ₗ G.obj d' ≫ projectionMorph adj C c₂ d' =
      projectionMorph adj C c₁ d' ≫ G.map (f ⊵ₗ d') :=
  (adj.rightAdjointLaxLeftLinear C).μₗ_naturality_left f d'

/-- Naturality of `projectionMorph` in `d' : D'`. -/
@[reassoc]
theorem projectionMorph_naturality_right {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G)
    [Functor.OplaxLeftLinear F C] (c : C) {d₁' d₂' : D'} (g : d₁' ⟶ d₂') :
    c ⊴ₗ G.map g ≫ projectionMorph adj C c d₂' =
      projectionMorph adj C c d₁' ≫ G.map (c ⊴ₗ g) :=
  (adj.rightAdjointLaxLeftLinear C).μₗ_naturality_right c g

/-- Associativity of `projectionMorph`. -/
@[reassoc]
theorem projectionMorph_associativity {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G)
    [Functor.OplaxLeftLinear F C] (c₁ c₂ : C) (d' : D') :
    (αₗ c₁ c₂ (G.obj d')).hom ≫ c₁ ⊴ₗ projectionMorph adj C c₂ d' ≫
        projectionMorph adj C c₁ (c₂ ⊙ₗ d') =
      projectionMorph adj C (c₁ ⊗ c₂) d' ≫ G.map (αₗ c₁ c₂ d').hom :=
  ((adj.rightAdjointLaxLeftLinear C).μₗ_associativity c₁ c₂ d').symm

/-- Unitality of `projectionMorph`. -/
@[reassoc]
theorem projectionMorph_unitality {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G)
    [Functor.OplaxLeftLinear F C] (d' : D') :
    projectionMorph adj C (𝟙_ C) d' ≫ G.map (λₗ d').hom = (λₗ (G.obj d')).hom :=
  ((adj.rightAdjointLaxLeftLinear C).μₗ_unitality d').symm

/-- Doctrinal uniqueness via the counit: when `F` is strong left-linear, `inst` equals
`adj.rightAdjointLaxLeftLinear C` iff `adj.counit` is left-linear. -/
theorem rightAdjointLaxLeftLinear_eq_iff_isLeftLinear_counit {F : D ⥤ D'} {G : D' ⥤ D}
    (adj : F ⊣ G) [Functor.LeftLinear F C] (inst : Functor.LaxLeftLinear G C) :
    inst = adj.rightAdjointLaxLeftLinear C ↔
      @NatTrans.IsLeftLinear D' _ D' _ (G ⋙ F) (𝟭 D') adj.counit C _ _ _ _
        (@Functor.LaxLeftLinear.comp C _ _ D' _ _ D _ _ D' _ _ G F inst _) _ := by
  constructor
  · rintro rfl; exact adj.isLeftLinear_counit C
  · intro h
    refine laxLeftLinear_ext inst (adj.rightAdjointLaxLeftLinear C) (fun c d' ↦ ?_)
    have hc := h.1 c d'
    change (μₗ F c (G.obj d') ≫ F.map (inst.μₗ c d')) ≫ adj.counit.app (c ⊙ₗ d') =
      c ⊴ₗ adj.counit.app d' ≫ 𝟙 (c ⊙ₗ (𝟭 D').obj d') at hc
    simp only [Functor.id_obj, Category.comp_id, Category.assoc] at hc
    apply (adj.homEquiv (c ⊙ₗ G.obj d') (c ⊙ₗ d')).symm.injective
    rw [Adjunction.homEquiv_counit, ← projectionMorph_def, projectionMorph_mate]
    rw [← cancel_epi (μₗ F c (G.obj d')), hc, μₗ_comp_δₗ_assoc]

/-- Doctrinal uniqueness via the unit: when `F` is strong left-linear, `inst` equals
`adj.rightAdjointLaxLeftLinear C` iff `adj.unit` is left-linear. -/
theorem rightAdjointLaxLeftLinear_eq_iff_isLeftLinear_unit {F : D ⥤ D'} {G : D' ⥤ D}
    (adj : F ⊣ G) [Functor.LeftLinear F C] (inst : Functor.LaxLeftLinear G C) :
    inst = adj.rightAdjointLaxLeftLinear C ↔
      @NatTrans.IsLeftLinear D _ D _ (𝟭 D) (F ⋙ G) adj.unit C _ _ _ _ _
        (@Functor.LaxLeftLinear.comp C _ _ D _ _ D' _ _ D _ _ F G _ inst) := by
  constructor
  · rintro rfl; exact adj.isLeftLinear_unit C
  · intro h
    refine laxLeftLinear_ext inst (adj.rightAdjointLaxLeftLinear C) (fun c d' ↦ ?_)
    have hu := h.1 c (G.obj d')
    change 𝟙 (c ⊙ₗ (𝟭 D).obj (G.obj d')) ≫ adj.unit.app (c ⊙ₗ G.obj d') =
      c ⊴ₗ adj.unit.app (G.obj d') ≫
        (inst.μₗ c (F.obj (G.obj d')) ≫ G.map (μₗ F c (G.obj d'))) at hu
    simp only [Functor.id_obj, Category.id_comp] at hu
    rw [← projectionMorph_def, projectionMorph_eq_unit_map, hu]
    simp only [Category.assoc, ← G.map_comp, μₗ_comp_δₗ_assoc]
    have hnat :
        c ⊴ₗ G.map (adj.counit.app d') ≫ inst.μₗ c d' =
          inst.μₗ c (F.obj (G.obj d')) ≫ G.map (c ⊴ₗ adj.counit.app d') := by
      simpa only [Functor.comp_obj, Functor.id_obj] using
        inst.μₗ_naturality_right c (adj.counit.app d')
    rw [← hnat, ← actionHomRight_comp_assoc, adj.right_triangle_components, actionHomRight_id,
      Category.id_comp]

/-- Compatibility of `Adjunction.rightAdjointLaxLeftLinear` with composition of adjunctions. -/
theorem rightAdjointLaxLeftLinear_comp {F₁ : D ⥤ D'} {G₁ : D' ⥤ D} {F₂ : D' ⥤ D''} {G₂ : D'' ⥤ D'}
    (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) [Functor.OplaxLeftLinear F₁ C]
    [Functor.OplaxLeftLinear F₂ C] :
    (adj₁.comp adj₂).rightAdjointLaxLeftLinear C =
      @Functor.LaxLeftLinear.comp C _ _ D'' _ _ D' _ _ D _ _ G₂ G₁
        (adj₂.rightAdjointLaxLeftLinear C) (adj₁.rightAdjointLaxLeftLinear C) := by
  refine laxLeftLinear_ext _ _ (fun c d'' ↦ ?_)
  apply ((adj₁.comp adj₂).homEquiv (c ⊙ₗ (G₂ ⋙ G₁).obj d'') (c ⊙ₗ d'')).symm.injective
  rw [← projectionMorph_def, projectionMorph_mate, Adjunction.homEquiv_counit]
  symm
  change F₂.map (F₁.map (projectionMorph adj₁ C c (G₂.obj d'') ≫
        G₁.map (projectionMorph adj₂ C c d''))) ≫
      (adj₁.comp adj₂).counit.app (c ⊙ₗ d'') =
    (F₂.map (δₗ F₁ c (G₁.obj (G₂.obj d''))) ≫ δₗ F₂ c (F₁.obj (G₁.obj (G₂.obj d'')))) ≫
      c ⊴ₗ (adj₁.comp adj₂).counit.app d''
  rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app, Functor.map_comp,
    ← F₂.map_comp_assoc, Category.assoc]
  have hnat :
      F₁.map (G₁.map (projectionMorph adj₂ C c d'')) ≫ adj₁.counit.app (G₂.obj (c ⊙ₗ d'')) =
        adj₁.counit.app (c ⊙ₗ G₂.obj d'') ≫ projectionMorph adj₂ C c d'' :=
    adj₁.counit.naturality (projectionMorph adj₂ C c d'')
  rw [hnat, ← Category.assoc]
  have hmate₁ :
      F₁.map (projectionMorph adj₁ C c (G₂.obj d'')) ≫ adj₁.counit.app (c ⊙ₗ G₂.obj d'') =
        δₗ F₁ c (G₁.obj (G₂.obj d'')) ≫ c ⊴ₗ adj₁.counit.app (G₂.obj d'') := by
    simpa [Adjunction.homEquiv_counit] using projectionMorph_mate (C := C) adj₁ c (G₂.obj d'')
  have hmate₂ :
      F₂.map (projectionMorph adj₂ C c d'') ≫ adj₂.counit.app (c ⊙ₗ d'') =
        δₗ F₂ c (G₂.obj d'') ≫ c ⊴ₗ adj₂.counit.app d'' := by
    simpa [Adjunction.homEquiv_counit] using projectionMorph_mate (C := C) adj₂ c d''
  have hδ :
      F₂.map (c ⊴ₗ adj₁.counit.app (G₂.obj d'')) ≫ δₗ F₂ c (G₂.obj d'') =
        δₗ F₂ c (F₁.obj (G₁.obj (G₂.obj d''))) ≫ c ⊴ₗ F₂.map (adj₁.counit.app (G₂.obj d'')) :=
    δₗ_naturality_right F₂ c (adj₁.counit.app (G₂.obj d''))
  rw [hmate₁, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hmate₂,
    reassoc_of% hδ, actionHomRight_comp, Category.assoc]

/-- The lax lineator of `rightAdjointLeftLinearOfIsoProjection` equals `projectionMorph`. -/
theorem rightAdjointLeftLinearOfIsoProjection_μₗ {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G)
    [Functor.OplaxLeftLinear F C] [hIso : ∀ (c : C) (d' : D'), IsIso (projectionMorph adj C c d')]
    (c : C) (d' : D') :
    (rightAdjointLeftLinearOfIsoProjection adj C).toLaxLeftLinear.μₗ c d' =
      projectionMorph adj C c d' := by
  let _ : Functor.LaxLeftLinear G C := adj.rightAdjointLaxLeftLinear C
  have _ : ∀ (c : C) (d' : D'), IsIso (μₗ G c d') := hIso
  exact ofLaxLeftLinear_μₗ_eq (C := C) G c d'

/-- The oplax lineator of `rightAdjointLeftLinearOfIsoProjection` equals the inverse of
`projectionMorph`. -/
theorem rightAdjointLeftLinearOfIsoProjection_δₗ {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G)
    [Functor.OplaxLeftLinear F C] [hIso : ∀ (c : C) (d' : D'), IsIso (projectionMorph adj C c d')]
    (c : C) (d' : D') :
    (rightAdjointLeftLinearOfIsoProjection adj C).toOplaxLeftLinear.δₗ c d' =
      CategoryTheory.inv (projectionMorph adj C c d') := by
  let _ : Functor.LaxLeftLinear G C := adj.rightAdjointLaxLeftLinear C
  have _ : ∀ (c : C) (d' : D'), IsIso (μₗ G c d') := hIso
  exact ofLaxLeftLinear_δₗ_eq (C := C) G c d'

/-- Master theorem packaging the projection morphism of `Adjunction.rightAdjointLaxLeftLinear`:
mate characterization, unit-counit factorization, doctrinal uniqueness via counit linearity, and
strong-linearity promotion when projection morphisms are invertible. -/
theorem rightAdjointLaxLinear_projectionMorph {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G)
    [Functor.LeftLinear F C] [∀ (c : C) (d' : D'), IsIso (projectionMorph adj C c d')]
    (c : C) (d' : D') :
    ((adj.homEquiv (c ⊙ₗ G.obj d') (c ⊙ₗ d')).symm (projectionMorph adj C c d') =
      δₗ F c (G.obj d') ≫ c ⊴ₗ adj.counit.app d') ∧
    (projectionMorph adj C c d' =
      adj.unit.app (c ⊙ₗ G.obj d') ≫
        G.map (δₗ F c (G.obj d') ≫ c ⊴ₗ adj.counit.app d')) ∧
    (∀ (inst : Functor.LaxLeftLinear G C),
      inst = adj.rightAdjointLaxLeftLinear C ↔
        @NatTrans.IsLeftLinear D' _ D' _ (G ⋙ F) (𝟭 D') adj.counit C _ _ _ _
          (@Functor.LaxLeftLinear.comp C _ _ D' _ _ D _ _ D' _ _ G F inst _) _) ∧
    ((rightAdjointLeftLinearOfIsoProjection adj C).toLaxLeftLinear.μₗ c d' =
      projectionMorph adj C c d') ∧
    ((rightAdjointLeftLinearOfIsoProjection adj C).toOplaxLeftLinear.δₗ c d' =
      CategoryTheory.inv (projectionMorph adj C c d')) :=
  ⟨projectionMorph_mate (C := C) adj c d', projectionMorph_eq_unit_map (C := C) adj c d',
   fun inst ↦ rightAdjointLaxLeftLinear_eq_iff_isLeftLinear_counit (C := C) adj inst,
   rightAdjointLeftLinearOfIsoProjection_μₗ (C := C) adj c d',
   rightAdjointLeftLinearOfIsoProjection_δₗ (C := C) adj c d'⟩

end ProjectionMorphism

/-! ### 3. Left `V`-Action on `RightComod V H` and Cofree Adjunction Transport -/

section RightComodLeftAction

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- Left tensoring a right `H`-comodule `M` by `X : V` equips `X ⊗ M` with right `H`-coaction
`(X ◁ ρ[H, M]) ≫ (α_ X M H).inv`. -/
@[expose, instance_reducible]
def leftTensorComodObj (H : V) [ComonObj H] (X M : V) [RightComodObj H M] :
    RightComodObj H (X ⊗ M) where
  coaction := (X ◁ ρ[H, M]) ≫ (α_ X M H).inv
  coaction_counit := by
    rw [Category.assoc, ← associator_inv_naturality_right, ← whiskerLeft_comp_assoc,
      RightComodObj.coaction_counit]
    monoidal_coherence
  coaction_comul := by
    rw [Category.assoc, Category.assoc, ← associator_inv_naturality_right,
      ← whiskerLeft_comp_assoc, RightComodObj.coaction_comul, whiskerLeft_comp, whiskerLeft_comp,
      Category.assoc, Category.assoc, comp_whiskerRight, Category.assoc,
      ← associator_inv_naturality_middle_assoc]
    congr 2
    monoidal_coherence

/-- Unfolding formula for the coaction of `leftTensorComodObj H X M`. -/
@[simp]
lemma leftTensorComodObj_coaction (H : V) [ComonObj H] (X M : V) [RightComodObj H M] :
    (leftTensorComodObj H X M).coaction = (X ◁ ρ[H, M]) ≫ (α_ X M H).inv := rfl

/-- Right whiskering `f ▷ M` is right `H`-colinear for left-tensored comodules. -/
theorem isRightComodHom_whiskerRight_leftTensor (H : V) [ComonObj H] {X Y : V} (f : X ⟶ Y)
    (M : V) [RightComodObj H M] :
    @IsRightComodHom V _ _ H _ (X ⊗ M) (Y ⊗ M)
      (leftTensorComodObj H X M) (leftTensorComodObj H Y M) (f ▷ M) :=
  @IsRightComodHom.mk V _ _ H _ (X ⊗ M) (Y ⊗ M)
    (leftTensorComodObj H X M) (leftTensorComodObj H Y M) (f ▷ M) <| by
    dsimp only [RightComodObj.coaction, leftTensorComodObj]
    rw [← whisker_exchange_assoc, associator_inv_naturality_left, Category.assoc]

/-- Left whiskering `X ◁ g` of a right `H`-colinear morphism `g` is right `H`-colinear. -/
theorem isRightComodHom_whiskerLeft_leftTensor (H : V) [ComonObj H] (X : V) {M N : V}
    [RightComodObj H M] [RightComodObj H N] (g : M ⟶ N) [IsRightComodHom H g] :
    @IsRightComodHom V _ _ H _ (X ⊗ M) (X ⊗ N)
      (leftTensorComodObj H X M) (leftTensorComodObj H X N) (X ◁ g) :=
  @IsRightComodHom.mk V _ _ H _ (X ⊗ M) (X ⊗ N)
    (leftTensorComodObj H X M) (leftTensorComodObj H X N) (X ◁ g) <| by
    dsimp only [RightComodObj.coaction, leftTensorComodObj]
    rw [← whiskerLeft_comp_assoc, IsRightComodHom.coaction_hom, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_middle, Category.assoc]

/-- The ambient associator `(α_ X Y M).hom` is right `H`-colinear for iterated left tensoring. -/
theorem isRightComodHom_associator_leftTensor (H : V) [ComonObj H] (X Y M : V)
    [RightComodObj H M] :
    @IsRightComodHom V _ _ H _ ((X ⊗ Y) ⊗ M) (X ⊗ (Y ⊗ M))
      (leftTensorComodObj H (X ⊗ Y) M)
      (let _ := leftTensorComodObj H Y M; leftTensorComodObj H X (Y ⊗ M)) (α_ X Y M).hom :=
  @IsRightComodHom.mk V _ _ H _ ((X ⊗ Y) ⊗ M) (X ⊗ (Y ⊗ M))
    (leftTensorComodObj H (X ⊗ Y) M)
    (let _ := leftTensorComodObj H Y M; leftTensorComodObj H X (Y ⊗ M)) (α_ X Y M).hom <| by
    dsimp only [RightComodObj.coaction, leftTensorComodObj]
    rw [whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc, Category.assoc]
    congr 1; monoidal_coherence

/-- The ambient left unitor `(λ_ M).hom` is right `H`-colinear. -/
theorem isRightComodHom_leftUnitor_leftTensor (H : V) [ComonObj H] (M : V) [RightComodObj H M] :
    @IsRightComodHom V _ _ H _ (𝟙_ V ⊗ M) M (leftTensorComodObj H (𝟙_ V) M) _ (λ_ M).hom :=
  @IsRightComodHom.mk V _ _ H _ (𝟙_ V ⊗ M) M (leftTensorComodObj H (𝟙_ V) M) _ (λ_ M).hom <| by
    dsimp only [RightComodObj.coaction, leftTensorComodObj]
    rw [← leftUnitor_naturality, Category.assoc]
    congr 1; monoidal_coherence

/-- Tensor product of morphisms `f ⊗ₘ g` is right `H`-colinear for left-tensored comodules. -/
theorem isRightComodHom_tensorHom_leftTensor (H : V) [ComonObj H] {X Y M N : V}
    [RightComodObj H M] [RightComodObj H N] (f : X ⟶ Y) (g : M ⟶ N) [IsRightComodHom H g] :
    @IsRightComodHom V _ _ H _ (X ⊗ M) (Y ⊗ N)
      (leftTensorComodObj H X M) (leftTensorComodObj H Y N) (f ⊗ₘ g) := by
  let _ := leftTensorComodObj H X M
  let _ := leftTensorComodObj H Y M
  let _ := leftTensorComodObj H Y N
  have _ := isRightComodHom_whiskerRight_leftTensor H f M
  have _ := isRightComodHom_whiskerLeft_leftTensor H Y g
  rw [tensorHom_def]; infer_instance

variable (V) in
/-- Canonical left `V`-action on `RightComod V H` sending `X ⊙ₗ M := X ⊗ M`. -/
@[expose, instance_reducible]
def rightComodMonoidalLeftAction (H : V) [ComonObj H] : MonoidalLeftAction V (RightComod V H) where
  actionObj X M := let _ := leftTensorComodObj H X M.X; ⟨X ⊗ M.X⟩
  actionHomLeft {X Y} f M :=
    let _ := leftTensorComodObj H X M.X; let _ := leftTensorComodObj H Y M.X
    have _ := isRightComodHom_whiskerRight_leftTensor H f M.X; ⟨f ▷ M.X⟩
  actionHomRight X {M N} g :=
    let _ := leftTensorComodObj H X M.X; let _ := leftTensorComodObj H X N.X
    have _ := isRightComodHom_whiskerLeft_leftTensor H X g.hom; ⟨X ◁ g.hom⟩
  actionHom {X Y} {M N} f g :=
    let _ := leftTensorComodObj H X M.X; let _ := leftTensorComodObj H Y N.X
    have _ := isRightComodHom_tensorHom_leftTensor H f g.hom; ⟨f ⊗ₘ g.hom⟩
  actionAssocIso X Y M :=
    let _ := leftTensorComodObj H (X ⊗ Y) M.X; let _ := leftTensorComodObj H Y M.X
    let _ := leftTensorComodObj H X (Y ⊗ M.X)
    RightComod.mkIso (α_ X Y M.X) (isRightComodHom_associator_leftTensor H X Y M.X).coaction_hom
  actionUnitIso M :=
    let _ := leftTensorComodObj H (𝟙_ V) M.X
    RightComod.mkIso (λ_ M.X) (isRightComodHom_leftUnitor_leftTensor H M.X).coaction_hom
  actionHom_def f g := by ext; exact tensorHom_def f g.hom
  actionHomRight_id X M := by ext; exact whiskerLeft_id X M.X
  id_actionHomLeft X M := by ext; exact id_whiskerRight X M.X
  actionHom_comp f₁ f₂ g₁ g₂ := by ext; exact (tensorHom_comp_tensorHom f₁ g₁.hom f₂ g₂.hom).symm
  actionAssocIso_hom_naturality f g h := by ext; exact associator_naturality f g h.hom
  actionUnitIso_hom_naturality f := by ext; exact (leftUnitor_naturality f.hom).symm
  whiskerLeft_actionHomLeft c {_ _} f d := by
    ext; change (c ◁ f) ▷ d.X = (α_ c _ d.X).hom ≫ c ◁ (f ▷ d.X) ≫ (α_ c _ d.X).inv
    rw [← associator_naturality_middle_assoc, Iso.hom_inv_id, Category.comp_id]
  whiskerRight_actionHomLeft {_ _} c'' f d := by
    ext; change (f ▷ c'') ▷ d.X = (α_ _ c'' d.X).hom ≫ f ▷ (c'' ⊗ d.X) ≫ (α_ _ c'' d.X).inv
    rw [← associator_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  associator_actionHom c₁ c₂ c₃ d := by ext; exact pentagon c₁ c₂ c₃ d.X
  leftUnitor_actionHom c d := by
    ext; change (λ_ c).hom ▷ d.X = (α_ (𝟙_ V) c d.X).hom ≫ (λ_ (c ⊗ d.X)).hom; monoidal_coherence
  rightUnitor_actionHom c d := by
    ext; change (ρ_ c).hom ▷ d.X = (α_ c (𝟙_ V) d.X).hom ≫ c ◁ (λ_ d.X).hom; monoidal_coherence

section RightComodActionAPI

variable (H : V) [ComonObj H]
attribute [local instance] rightComodMonoidalLeftAction

/-- The underlying object of `X ⊙ₗ M` in `RightComod V H` is `X ⊗ M.X`. -/
@[simp] lemma rightComod_actionObj_X (X : V) (M : RightComod V H) : (X ⊙ₗ M).X = X ⊗ M.X := rfl

/-- The coaction of `X ⊙ₗ M` is `(X ◁ ρ[H, M.X]) ≫ (α_ X M.X H).inv`. -/
@[simp] lemma rightComod_actionObj_coaction (X : V) (M : RightComod V H) :
    ρ[H, (X ⊙ₗ M).X] = (X ◁ ρ[H, M.X]) ≫ (α_ X M.X H).inv := rfl

/-- The underlying morphism of `f ⊵ₗ M` is `f ▷ M.X`. -/
@[simp] lemma rightComod_actionHomLeft_hom {X Y : V} (f : X ⟶ Y) (M : RightComod V H) :
    (f ⊵ₗ M).hom = f ▷ M.X := rfl

/-- The underlying morphism of `X ⊴ₗ g` is `X ◁ g.hom`. -/
@[simp] lemma rightComod_actionHomRight_hom (X : V) {M N : RightComod V H} (g : M ⟶ N) :
    (X ⊴ₗ g).hom = X ◁ g.hom := rfl

/-- The underlying morphism of `f ⊙ₗₘ g` is `f ⊗ₘ g.hom`. -/
@[simp] lemma rightComod_actionHom_hom {X Y : V} {M N : RightComod V H} (f : X ⟶ Y) (g : M ⟶ N) :
    (f ⊙ₗₘ g).hom = f ⊗ₘ g.hom := rfl

/-- The underlying morphism of `(αₗ X Y M).hom` is `(α_ X Y M.X).hom`. -/
@[simp] lemma rightComod_actionAssocIso_hom_hom (X Y : V) (M : RightComod V H) :
    (αₗ X Y M).hom.hom = (α_ X Y M.X).hom := rfl

/-- The underlying morphism of `(αₗ X Y M).inv` is `(α_ X Y M.X).inv`. -/
@[simp] lemma rightComod_actionAssocIso_inv_hom (X Y : V) (M : RightComod V H) :
    (αₗ X Y M).inv.hom = (α_ X Y M.X).inv := rfl

/-- The underlying morphism of `(λₗ M).hom` is `(λ_ M.X).hom`. -/
@[simp] lemma rightComod_actionUnitIso_hom_hom (M : RightComod V H) :
    (actionUnitIso (C := V) M).hom.hom = (λ_ M.X).hom := rfl

/-- The underlying morphism of `(λₗ M).inv` is `(λ_ M.X).inv`. -/
@[simp] lemma rightComod_actionUnitIso_inv_hom (M : RightComod V H) :
    (actionUnitIso (C := V) M).inv.hom = (λ_ M.X).inv := rfl

/-- The forgetful functor `RightComod.forget H : RightComod V H ⥤ V` is strictly left-`V`-linear
with identity lineators. -/
@[expose, instance_reducible]
def rightComodForgetLeftLinear : Functor.LeftLinear (RightComod.forget (C := V) H) V where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_naturality_left f M := by
    change (f ▷ M.X) ≫ 𝟙 _ = 𝟙 _ ≫ (f ▷ M.X); rw [Category.comp_id, Category.id_comp]
  μₗ_naturality_right X _ _ g := by
    change (X ◁ g.hom) ≫ 𝟙 _ = 𝟙 _ ≫ (X ◁ g.hom); rw [Category.comp_id, Category.id_comp]
  μₗ_associativity X Y M := by
    change 𝟙 _ ≫ (α_ X Y M.X).hom = (α_ X Y M.X).hom ≫ (X ◁ 𝟙 _) ≫ 𝟙 _
    rw [whiskerLeft_id, Category.id_comp, Category.comp_id, Category.comp_id]
  μₗ_unitality M := by change (λ_ M.X).hom = 𝟙 _ ≫ (λ_ M.X).hom; rw [Category.id_comp]
  δₗ_naturality_left f M := by
    change (f ▷ M.X) ≫ 𝟙 _ = 𝟙 _ ≫ (f ▷ M.X); rw [Category.comp_id, Category.id_comp]
  δₗ_naturality_right X _ _ g := by
    change (X ◁ g.hom) ≫ 𝟙 _ = 𝟙 _ ≫ (X ◁ g.hom); rw [Category.comp_id, Category.id_comp]
  δₗ_associativity X Y M := by
    change 𝟙 _ ≫ (α_ X Y M.X).hom = (α_ X Y M.X).hom ≫ 𝟙 _ ≫ (X ◁ 𝟙 _)
    rw [whiskerLeft_id, Category.id_comp, Category.comp_id, Category.comp_id]
  δₗ_unitality_inv M := by change (λ_ M.X).inv = (λ_ M.X).inv ≫ 𝟙 _; rw [Category.comp_id]
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

/-- The lax lineator of `rightComodForgetLeftLinear H` is `𝟙 (X ⊗ M.X)`. -/
@[simp] lemma rightComodForgetLeftLinear_μₗ (X : V) (M : RightComod V H) :
    (rightComodForgetLeftLinear H).toLaxLeftLinear.μₗ X M = 𝟙 (X ⊗ M.X) := rfl

/-- The oplax lineator of `rightComodForgetLeftLinear H` is `𝟙 (X ⊗ M.X)`. -/
@[simp] lemma rightComodForgetLeftLinear_δₗ (X : V) (M : RightComod V H) :
    (rightComodForgetLeftLinear H).toOplaxLeftLinear.δₗ X M = 𝟙 (X ⊗ M.X) := rfl

/-- The cofree right `H`-comodule functor `V ⥤ RightComod V H`, sending `X` to `X ⊗ H` and
`f` to `f ▷ H`. -/
@[expose]
def cofreeRightComod : V ⥤ RightComod V H where
  obj X := X ⊙ₗ RightComod.regular (C := V) H
  map f := f ⊵ₗ RightComod.regular (C := V) H
  map_id X := id_actionHomLeft X (RightComod.regular (C := V) H)
  map_comp f g := comp_actionHomLeft f g (RightComod.regular (C := V) H)

/-- The underlying object of `(cofreeRightComod H).obj X` is `X ⊗ H`. -/
@[simp] lemma cofreeRightComod_obj_X (X : V) : ((cofreeRightComod H).obj X).X = X ⊗ H := rfl

/-- The coaction of `(cofreeRightComod H).obj X` is `(X ◁ Δ[H]) ≫ (α_ X H H).inv`. -/
@[simp] lemma cofreeRightComod_obj_coaction (X : V) :
    ρ[H, ((cofreeRightComod H).obj X).X] = (X ◁ Δ[H]) ≫ (α_ X H H).inv := rfl

/-- The underlying morphism of `(cofreeRightComod H).map f` is `f ▷ H`. -/
@[simp] lemma cofreeRightComod_map_hom {X Y : V} (f : X ⟶ Y) :
    ((cofreeRightComod H).map f).hom = f ▷ H := rfl

/-- The cofree right comodule adjunction `RightComod.forget H ⊣ cofreeRightComod H`. -/
@[expose]
def rightComodForgetCofreeAdj : RightComod.forget (C := V) H ⊣ cofreeRightComod H :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun M ↦
            RightComod.Hom.mk' (M := M) (N := (cofreeRightComod H).obj M.X) ρ[H, M.X] <|
              (RightComodObj.coaction_comul_flip H M.X).symm
          naturality := fun M N f ↦ by
            ext; change f.hom ≫ ρ[H, N.X] = ρ[H, M.X] ≫ (f.hom ▷ H)
            exact IsRightComodHom.coaction_hom f.hom }
      counit :=
        { app := fun X ↦ (X ◁ ε[H]) ≫ (ρ_ X).hom
          naturality := fun X Y f ↦ by
            change (f ▷ H) ≫ (Y ◁ ε[H]) ≫ (ρ_ Y).hom = ((X ◁ ε[H]) ≫ (ρ_ X).hom) ≫ f
            rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc] }
      left_triangle := by
        ext M
        dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          Functor.associator_hom_app, NatTrans.id_app, Functor.comp_obj, Functor.id_obj]
        change (ρ[H, M.X] ≫ 𝟙 (M.X ⊗ H) ≫ (M.X ◁ ε[H]) ≫ (ρ_ M.X).hom) = 𝟙 M.X
        rw [Category.id_comp, RightComodObj.coaction_counit_assoc, Iso.inv_hom_id]
      right_triangle := by
        ext X
        dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
          Functor.associator_inv_app, NatTrans.id_app, Functor.comp_obj, Functor.id_obj]
        change (((X ◁ Δ[H]) ≫ (α_ X H H).inv) ≫ 𝟙 ((X ⊗ H) ⊗ H) ≫
            (((X ◁ ε[H]) ≫ (ρ_ X).hom) ▷ H)) = 𝟙 (X ⊗ H)
        rw [Category.id_comp, comp_whiskerRight, Category.assoc,
          ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ComonObj.counit_comul]
        monoidal_coherence }

/-- The underlying morphism of the unit of `rightComodForgetCofreeAdj H` is `ρ[H, M.X]`. -/
@[simp] lemma rightComodForgetCofreeAdj_unit_app_hom (M : RightComod V H) :
    ((rightComodForgetCofreeAdj H).unit.app M).hom = ρ[H, M.X] := by
  simp only [rightComodForgetCofreeAdj, Adjunction.mkOfUnitCounit_unit]; rfl

/-- The counit of `rightComodForgetCofreeAdj H` at `X` is `(X ◁ ε[H]) ≫ (ρ_ X).hom`. -/
@[simp] lemma rightComodForgetCofreeAdj_counit_app (X : V) :
    (rightComodForgetCofreeAdj H).counit.app X = (X ◁ ε[H]) ≫ (ρ_ X).hom := by
  simp only [rightComodForgetCofreeAdj, Adjunction.mkOfUnitCounit_counit]; rfl

/-- Forward adjunction bijection of `rightComodForgetCofreeAdj H`. -/
@[simp] lemma rightComodForgetCofreeAdj_homEquiv_apply_hom (M : RightComod V H) (X : V)
    (f : M.X ⟶ X) :
    (((rightComodForgetCofreeAdj H).homEquiv M X) f).hom = ρ[H, M.X] ≫ (f ▷ H) := by
  change (((rightComodForgetCofreeAdj H).unit.app M).hom ≫ ((cofreeRightComod H).map f).hom) = _
  rw [rightComodForgetCofreeAdj_unit_app_hom]; rfl

/-- Inverse adjunction bijection of `rightComodForgetCofreeAdj H`. -/
@[simp] lemma rightComodForgetCofreeAdj_homEquiv_symm_apply (M : RightComod V H) (X : V)
    (g : M ⟶ (cofreeRightComod H).obj X) :
    ((rightComodForgetCofreeAdj H).homEquiv M X).symm g =
      g.hom ≫ (X ◁ ε[H]) ≫ (ρ_ X).hom := by
  rw [Adjunction.homEquiv_counit]
  simp only [RightComod.forget_map, rightComodForgetCofreeAdj_counit_app]; rfl

attribute [local instance] rightComodForgetLeftLinear

/-- The projection morphism of `rightComodForgetCofreeAdj H` has underlying morphism
`(α_ X Y H).inv`. -/
theorem cofreeRightComod_rightAdjointLaxLeftLinear_μₗ_hom (X Y : V) :
    (projectionMorph (rightComodForgetCofreeAdj H) V X Y).hom = (α_ X Y H).inv := by
  rw [projectionMorph_eq_unit_map, RightComod.comp_hom', rightComodForgetCofreeAdj_unit_app_hom,
    cofreeRightComod_map_hom, rightComod_actionObj_coaction, cofreeRightComod_obj_coaction,
    rightComodForgetLeftLinear_δₗ, rightComodForgetCofreeAdj_counit_app]
  change ((X ◁ ((Y ◁ Δ[H]) ≫ (α_ Y H H).inv)) ≫ (α_ X (Y ⊗ H) H).inv) ≫
      ((𝟙 (X ⊗ Y ⊗ H) ≫ X ◁ ((Y ◁ ε[H]) ≫ (ρ_ Y).hom)) ▷ H) = (α_ X Y H).inv
  rw [Category.id_comp, whiskerLeft_comp X (Y ◁ ε[H]) (ρ_ Y).hom, comp_whiskerRight]
  have hmid :
      (α_ X (Y ⊗ H) H).inv ≫ ((X ◁ (Y ◁ ε[H])) ▷ H) =
        (X ◁ ((Y ◁ ε[H]) ▷ H)) ≫ (α_ X (Y ⊗ 𝟙_ V) H).inv :=
    (associator_inv_naturality_middle X (Y ◁ ε[H]) H).symm
  have hmid₂ :
      (α_ X (Y ⊗ 𝟙_ V) H).inv ≫ ((X ◁ (ρ_ Y).hom) ▷ H) =
        (X ◁ ((ρ_ Y).hom ▷ H)) ≫ (α_ X Y H).inv :=
    (associator_inv_naturality_middle X (ρ_ Y).hom H).symm
  rw [Category.assoc, ← Category.assoc (α_ X (Y ⊗ H) H).inv, hmid, Category.assoc, hmid₂,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
  have htri :
      (((Y ◁ Δ[H]) ≫ (α_ Y H H).inv) ≫ ((Y ◁ ε[H]) ▷ H)) ≫ ((ρ_ Y).hom ▷ H) = 𝟙 (Y ⊗ H) := by
    rw [Category.assoc, Category.assoc, ← associator_inv_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc, ComonObj.counit_comul]
    monoidal_coherence
  rw [htri, whiskerLeft_id, Category.id_comp]

/-- Every projection morphism of `rightComodForgetCofreeAdj H` is an isomorphism. -/
theorem cofreeRightComod_isIso_μₗ (X Y : V) :
    IsIso (projectionMorph (rightComodForgetCofreeAdj H) V X Y) := by
  have _ : IsIso ((RightComod.forget (C := V) H).map
      (projectionMorph (rightComodForgetCofreeAdj H) V X Y)) := by
    change IsIso (projectionMorph (rightComodForgetCofreeAdj H) V X Y).hom
    rw [cofreeRightComod_rightAdjointLaxLeftLinear_μₗ_hom]
    exact Iso.isIso_inv (α_ X Y H)
  exact isIso_of_reflects_iso _ (RightComod.forget (C := V) H)

/-- Strong left-`V`-linear structure on `cofreeRightComod H` via
`rightAdjointLeftLinearOfIsoProjection`. -/
@[instance_reducible]
noncomputable def cofreeRightComodLeftLinear : Functor.LeftLinear (cofreeRightComod H) V :=
  have _ : ∀ X Y : V, IsIso (projectionMorph (rightComodForgetCofreeAdj H) V X Y) :=
    cofreeRightComod_isIso_μₗ H
  rightAdjointLeftLinearOfIsoProjection (rightComodForgetCofreeAdj H) V

/-- The lax lineator of `cofreeRightComodLeftLinear H` has underlying morphism `(α_ X Y H).inv`. -/
@[simp] theorem cofreeRightComodLeftLinear_μₗ_hom (X Y : V) :
    ((cofreeRightComodLeftLinear H).toLaxLeftLinear.μₗ X Y).hom = (α_ X Y H).inv := by
  have _ : ∀ X Y : V, IsIso (projectionMorph (rightComodForgetCofreeAdj H) V X Y) :=
    cofreeRightComod_isIso_μₗ H
  rw [cofreeRightComodLeftLinear, rightAdjointLeftLinearOfIsoProjection_μₗ,
    cofreeRightComod_rightAdjointLaxLeftLinear_μₗ_hom]

/-- The oplax lineator of `cofreeRightComodLeftLinear H` has underlying morphism
`(α_ X Y H).hom`. -/
@[simp] theorem cofreeRightComodLeftLinear_δₗ_hom (X Y : V) :
    ((cofreeRightComodLeftLinear H).toOplaxLeftLinear.δₗ X Y).hom = (α_ X Y H).hom := by
  have hcomp :
      ((cofreeRightComodLeftLinear H).toLaxLeftLinear.μₗ X Y ≫
        (cofreeRightComodLeftLinear H).toOplaxLeftLinear.δₗ X Y).hom =
      RightComod.Hom.hom (𝟙 (X ⊙ₗ (cofreeRightComod H).obj Y)) :=
    congrArg RightComod.Hom.hom ((cofreeRightComodLeftLinear H).μₗ_comp_δₗ X Y)
  rw [RightComod.comp_hom', cofreeRightComodLeftLinear_μₗ_hom, RightComod.id_hom'] at hcomp
  change (α_ X Y H).inv ≫ _ = 𝟙 (X ⊗ Y ⊗ H) at hcomp
  exact (cancel_epi (α_ X Y H).inv).mp (hcomp.trans (α_ X Y H).inv_hom_id.symm)

/-- The unit of `rightComodForgetCofreeAdj H` is left-`V`-linear. -/
theorem rightComodForgetCofreeAdj_isLeftLinear_unit :
    let _ := cofreeRightComodLeftLinear H
    NatTrans.IsLeftLinear (rightComodForgetCofreeAdj H).unit V := by
  let _ := cofreeRightComodLeftLinear H
  refine ⟨fun X M ↦ ?_⟩; ext
  rw [RightComod.comp_hom', RightComod.comp_hom', Functor.LaxLeftLinear.id_μₗ,
    Functor.LaxLeftLinear.comp_μₗ, RightComod.comp_hom', RightComod.id_hom',
    rightComodForgetCofreeAdj_unit_app_hom, rightComod_actionObj_coaction,
    rightComod_actionHomRight_hom, rightComodForgetCofreeAdj_unit_app_hom,
    cofreeRightComodLeftLinear_μₗ_hom, rightComodForgetLeftLinear_μₗ]
  change 𝟙 (X ⊗ M.X) ≫ (X ◁ ρ[H, M.X]) ≫ (α_ X M.X H).inv =
    (X ◁ ρ[H, M.X]) ≫ (α_ X M.X H).inv ≫ (𝟙 (X ⊗ M.X) ▷ H)
  rw [id_whiskerRight, Category.id_comp, Category.comp_id]

/-- The counit of `rightComodForgetCofreeAdj H` is left-`V`-linear. -/
theorem rightComodForgetCofreeAdj_isLeftLinear_counit :
    let _ := cofreeRightComodLeftLinear H
    NatTrans.IsLeftLinear (rightComodForgetCofreeAdj H).counit V := by
  let _ := cofreeRightComodLeftLinear H
  refine ⟨fun X Y ↦ ?_⟩
  rw [Functor.LaxLeftLinear.comp_μₗ, Functor.LaxLeftLinear.id_μₗ, Category.comp_id,
    rightComodForgetLeftLinear_μₗ, RightComod.forget_map, cofreeRightComodLeftLinear_μₗ_hom,
    rightComodForgetCofreeAdj_counit_app, rightComodForgetCofreeAdj_counit_app]
  change (𝟙 (X ⊗ Y ⊗ H) ≫ (α_ X Y H).inv) ≫ ((X ⊗ Y) ◁ ε[H]) ≫ (ρ_ (X ⊗ Y)).hom =
    X ◁ ((Y ◁ ε[H]) ≫ (ρ_ Y).hom)
  rw [Category.id_comp, whiskerLeft_comp, ← associator_inv_naturality_right_assoc]
  congr 1; monoidal_coherence

end RightComodActionAPI

section TensorComodObjFunctor

attribute [local instance] rightComodMonoidalLeftAction

/-- For any right `H`-comodule `M`, the left-action functor `X ↦ X ⊙ₗ M`. -/
@[expose]
def tensorComodObjFunctor {H : V} [ComonObj H] (M : RightComod V H) : V ⥤ RightComod V H where
  obj X := X ⊙ₗ M
  map f := f ⊵ₗ M
  map_id X := id_actionHomLeft X M
  map_comp f g := comp_actionHomLeft f g M

/-- The underlying object of `(tensorComodObjFunctor M).obj X` is `X ⊗ M.X`. -/
@[simp] lemma tensorComodObjFunctor_obj_X {H : V} [ComonObj H] (M : RightComod V H) (X : V) :
    ((tensorComodObjFunctor M).obj X).X = X ⊗ M.X := rfl

/-- The underlying morphism of `(tensorComodObjFunctor M).map f` is `f ▷ M.X`. -/
@[simp] lemma tensorComodObjFunctor_map_hom {H : V} [ComonObj H] (M : RightComod V H)
    {X Y : V} (f : X ⟶ Y) : ((tensorComodObjFunctor M).map f).hom = f ▷ M.X := rfl

/-- Canonical strong left-`V`-linear structure on `tensorComodObjFunctor M`. -/
@[expose, instance_reducible]
def tensorComodObjFunctorLeftLinear {H : V} [ComonObj H] (M : RightComod V H) :
    Functor.LeftLinear (tensorComodObjFunctor M) V where
  μₗ X Y := (αₗ X Y M).inv
  δₗ X Y := (αₗ X Y M).hom
  μₗ_naturality_left f Y := by ext; exact associator_inv_naturality_left f Y M.X
  μₗ_naturality_right X _ _ g := by ext; exact associator_inv_naturality_middle X g M.X
  μₗ_associativity X Y Z := by
    ext
    change (α_ (X ⊗ Y) Z M.X).inv ≫ (α_ X Y Z).hom ▷ M.X =
      (α_ X Y (Z ⊗ M.X)).hom ≫ X ◁ (α_ Y Z M.X).inv ≫ (α_ X (Y ⊗ Z) M.X).inv
    monoidal_coherence
  μₗ_unitality X := by
    ext; change (λ_ (X ⊗ M.X)).hom = (α_ (𝟙_ V) X M.X).inv ≫ (λ_ X).hom ▷ M.X; monoidal_coherence
  δₗ_naturality_left f Y := by ext; exact associator_naturality_left f Y M.X
  δₗ_naturality_right X _ _ g := by ext; exact associator_naturality_middle X g M.X
  δₗ_associativity X Y Z := by
    ext
    change (α_ (X ⊗ Y) Z M.X).hom ≫ (α_ X Y (Z ⊗ M.X)).hom =
      (α_ X Y Z).hom ▷ M.X ≫ (α_ X (Y ⊗ Z) M.X).hom ≫ X ◁ (α_ Y Z M.X).hom
    monoidal_coherence
  δₗ_unitality_inv X := by
    ext
    change (λ_ (X ⊗ M.X)).inv = (λ_ X).inv ▷ M.X ≫ (α_ (𝟙_ V) X M.X).hom
    monoidal_coherence
  μₗ_comp_δₗ X Y := (αₗ X Y M).inv_hom_id
  δₗ_comp_μₗ X Y := (αₗ X Y M).hom_inv_id

/-- The lax lineator of `tensorComodObjFunctorLeftLinear M` has underlying map
`(α_ X Y M.X).inv`. -/
@[simp] lemma tensorComodObjFunctorLeftLinear_μₗ_hom {H : V} [ComonObj H] (M : RightComod V H)
    (X Y : V) :
    ((tensorComodObjFunctorLeftLinear M).toLaxLeftLinear.μₗ X Y).hom = (α_ X Y M.X).inv := rfl

/-- The oplax lineator of `tensorComodObjFunctorLeftLinear M` has underlying map
`(α_ X Y M.X).hom`. -/
@[simp] lemma tensorComodObjFunctorLeftLinear_δₗ_hom {H : V} [ComonObj H] (M : RightComod V H)
    (X Y : V) :
    ((tensorComodObjFunctorLeftLinear M).toOplaxLeftLinear.δₗ X Y).hom = (α_ X Y M.X).hom := rfl

variable (H : V) [ComonObj H]
attribute [local instance] rightComodForgetLeftLinear

/-- Natural isomorphism `tensorComodObjFunctor (RightComod.regular H) ≅ cofreeRightComod H`. -/
@[expose]
def tensorComodObjFunctorRegularIso :
    tensorComodObjFunctor (RightComod.regular (C := V) H) ≅ cofreeRightComod H :=
  NatIso.ofComponents
    (fun X ↦ RightComod.mkIso (Iso.refl (X ⊗ H)) (by
      change 𝟙 (X ⊗ H) ≫ ((X ◁ Δ[H]) ≫ (α_ X H H).inv) =
        ((X ◁ Δ[H]) ≫ (α_ X H H).inv) ≫ (𝟙 (X ⊗ H) ▷ H)
      rw [Category.id_comp, id_whiskerRight, Category.comp_id]))
    (fun f ↦ by ext; change (f ▷ H) ≫ 𝟙 _ = 𝟙 _ ≫ (f ▷ H); rw [Category.comp_id, Category.id_comp])

/-- The component of `tensorComodObjFunctorRegularIso H` at `X` has underlying map `𝟙 (X ⊗ H)`. -/
@[simp] lemma tensorComodObjFunctorRegularIso_hom_app_hom (X : V) :
    ((tensorComodObjFunctorRegularIso H).hom.app X).hom = 𝟙 (X ⊗ H) := rfl

/-- `tensorComodObjFunctorRegularIso H` is left-`V`-linear. -/
theorem tensorComodObjFunctorRegularIso_isLeftLinear :
    let _ := tensorComodObjFunctorLeftLinear (RightComod.regular (C := V) H)
    let _ := cofreeRightComodLeftLinear H
    NatTrans.IsLeftLinear (tensorComodObjFunctorRegularIso H).hom V := by
  let _ := tensorComodObjFunctorLeftLinear (RightComod.regular (C := V) H)
  let _ := cofreeRightComodLeftLinear H
  refine ⟨fun X Y ↦ ?_⟩; ext
  rw [RightComod.comp_hom', RightComod.comp_hom', tensorComodObjFunctorLeftLinear_μₗ_hom,
    tensorComodObjFunctorRegularIso_hom_app_hom, rightComod_actionHomRight_hom,
    tensorComodObjFunctorRegularIso_hom_app_hom, cofreeRightComodLeftLinear_μₗ_hom]
  change (α_ X Y H).inv ≫ 𝟙 ((X ⊗ Y) ⊗ H) = (X ◁ 𝟙 (Y ⊗ H)) ≫ (α_ X Y H).inv
  rw [whiskerLeft_id, Category.comp_id, Category.id_comp]

/-- Master bridge theorem for the regular right comodule `H`: `cofreeRightComod H` inherits
strong left-`V`-linearity from `rightComodForgetCofreeAdj H` with lineators `(α_ X Y H).inv` and
`(α_ X Y H).hom`, both unit and counit are left-`V`-linear, and
`tensorComodObjFunctor (RightComod.regular H) ≅ cofreeRightComod H` is left-`V`-linear. -/
theorem rightComodObj_regular_actionLinear (X Y : V) :
    let _ := cofreeRightComodLeftLinear H
    let _ := tensorComodObjFunctorLeftLinear (RightComod.regular (C := V) H)
    (((cofreeRightComodLeftLinear H).toLaxLeftLinear.μₗ X Y).hom = (α_ X Y H).inv) ∧
    (((cofreeRightComodLeftLinear H).toOplaxLeftLinear.δₗ X Y).hom = (α_ X Y H).hom) ∧
    NatTrans.IsLeftLinear (rightComodForgetCofreeAdj H).unit V ∧
    NatTrans.IsLeftLinear (rightComodForgetCofreeAdj H).counit V ∧
    NatTrans.IsLeftLinear (tensorComodObjFunctorRegularIso H).hom V :=
  ⟨cofreeRightComodLeftLinear_μₗ_hom H X Y, cofreeRightComodLeftLinear_δₗ_hom H X Y,
   rightComodForgetCofreeAdj_isLeftLinear_unit H, rightComodForgetCofreeAdj_isLeftLinear_counit H,
   tensorComodObjFunctorRegularIso_isLeftLinear H⟩

end TensorComodObjFunctor

end RightComodLeftAction

/-! ### 4. Isomorphism Transport (`RightComodObj.ofIso`) and Cotensor-Action Natural Iso -/

section CotensorActionTransport

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
attribute [local instance] rightComodMonoidalLeftAction

/-- Corestriction `RightComod.comap f` along any comonoid morphism `f : H ⟶ H'` is strictly
left-`V`-linear with underlying lineator `𝟙 (X ⊗ M.X)`. -/
@[expose, instance_reducible]
def comapLeftLinear {H H' : V} [ComonObj H] [ComonObj H'] (f : H ⟶ H') [IsComonHom f] :
    Functor.LeftLinear (RightComod.comap (C := V) f) V where
  μₗ X M :=
    RightComod.Hom.mk' (M := X ⊙ₗ (RightComod.comap f).obj M)
      (N := (RightComod.comap f).obj (X ⊙ₗ M)) (𝟙 (X ⊗ M.X)) <| by
      change 𝟙 (X ⊗ M.X) ≫ ((X ◁ ρ[H, M.X]) ≫ (α_ X M.X H).inv) ≫ ((X ⊗ M.X) ◁ f) =
        ((X ◁ (ρ[H, M.X] ≫ (M.X ◁ f))) ≫ (α_ X M.X H').inv) ≫ (𝟙 (X ⊗ M.X) ▷ H')
      rw [Category.id_comp, id_whiskerRight, Category.comp_id, whiskerLeft_comp, Category.assoc,
        Category.assoc, associator_inv_naturality_right]
  δₗ X M :=
    RightComod.Hom.mk' (M := (RightComod.comap f).obj (X ⊙ₗ M))
      (N := X ⊙ₗ (RightComod.comap f).obj M) (𝟙 (X ⊗ M.X)) <| by
      change 𝟙 (X ⊗ M.X) ≫ ((X ◁ (ρ[H, M.X] ≫ (M.X ◁ f))) ≫ (α_ X M.X H').inv) =
        (((X ◁ ρ[H, M.X]) ≫ (α_ X M.X H).inv) ≫ ((X ⊗ M.X) ◁ f)) ≫ (𝟙 (X ⊗ M.X) ▷ H')
      rw [Category.id_comp, id_whiskerRight, Category.comp_id, whiskerLeft_comp, Category.assoc,
        Category.assoc, associator_inv_naturality_right]
  μₗ_naturality_left g M := by
    ext; change (g ▷ M.X) ≫ 𝟙 _ = 𝟙 _ ≫ (g ▷ M.X); rw [Category.comp_id, Category.id_comp]
  μₗ_naturality_right X _ _ g := by
    ext; change (X ◁ g.hom) ≫ 𝟙 _ = 𝟙 _ ≫ (X ◁ g.hom); rw [Category.comp_id, Category.id_comp]
  μₗ_associativity X Y M := by
    ext; change 𝟙 _ ≫ (α_ X Y M.X).hom = (α_ X Y M.X).hom ≫ (X ◁ 𝟙 _) ≫ 𝟙 _
    rw [whiskerLeft_id, Category.id_comp, Category.comp_id, Category.comp_id]
  μₗ_unitality M := by ext; change (λ_ M.X).hom = 𝟙 _ ≫ (λ_ M.X).hom; rw [Category.id_comp]
  δₗ_naturality_left g M := by
    ext; change (g ▷ M.X) ≫ 𝟙 _ = 𝟙 _ ≫ (g ▷ M.X); rw [Category.comp_id, Category.id_comp]
  δₗ_naturality_right X _ _ g := by
    ext; change (X ◁ g.hom) ≫ 𝟙 _ = 𝟙 _ ≫ (X ◁ g.hom); rw [Category.comp_id, Category.id_comp]
  δₗ_associativity X Y M := by
    ext; change 𝟙 _ ≫ (α_ X Y M.X).hom = (α_ X Y M.X).hom ≫ 𝟙 _ ≫ (X ◁ 𝟙 _)
    rw [whiskerLeft_id, Category.id_comp, Category.comp_id, Category.comp_id]
  δₗ_unitality_inv M := by ext; change (λ_ M.X).inv = (λ_ M.X).inv ≫ 𝟙 _; rw [Category.comp_id]
  μₗ_comp_δₗ X M := by ext; change 𝟙 (X ⊗ M.X) ≫ 𝟙 _ = 𝟙 _; rw [Category.id_comp]
  δₗ_comp_μₗ X M := by ext; change 𝟙 (X ⊗ M.X) ≫ 𝟙 _ = 𝟙 _; rw [Category.id_comp]

/-- The lax lineator of `comapLeftLinear f` has underlying morphism `𝟙 (X ⊗ M.X)`. -/
@[simp] lemma comapLeftLinear_μₗ_hom {H H' : V} [ComonObj H] [ComonObj H'] (f : H ⟶ H')
    [IsComonHom f] (X : V) (M : RightComod V H) :
    ((comapLeftLinear f).toLaxLeftLinear.μₗ X M).hom = 𝟙 (X ⊗ M.X) := rfl

/-- The oplax lineator of `comapLeftLinear f` has underlying morphism `𝟙 (X ⊗ M.X)`. -/
@[simp] lemma comapLeftLinear_δₗ_hom {H H' : V} [ComonObj H] [ComonObj H'] (f : H ⟶ H')
    [IsComonHom f] (X : V) (M : RightComod V H) :
    ((comapLeftLinear f).toOplaxLeftLinear.δₗ X M).hom = 𝟙 (X ⊗ M.X) := rfl

/-- A comonoid isomorphism `e₁ : H ≅ H'` induces an equivalence
`RightComod V H ≌ RightComod V H'`. -/
def comapEquiv {H H' : V} [ComonObj H] [ComonObj H'] (e₁ : H ≅ H') [IsComonHom e₁.hom] :
    RightComod V H ≌ RightComod V H' :=
  Equivalence.mk (RightComod.comap e₁.hom) (RightComod.comap e₁.inv)
    (NatIso.ofComponents
      (fun M ↦ RightComod.mkIso (Iso.refl M.X) (by
        change 𝟙 M.X ≫ (ρ[H, M.X] ≫ (M.X ◁ e₁.hom)) ≫ (M.X ◁ e₁.inv) =
          ρ[H, M.X] ≫ (𝟙 M.X ▷ H)
        rw [Category.id_comp, id_whiskerRight, Category.comp_id, Category.assoc,
          ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]))
      (fun f ↦ by ext; change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom; rw [Category.comp_id, Category.id_comp]))
    (NatIso.ofComponents
      (fun N ↦ RightComod.mkIso (Iso.refl N.X) (by
        change 𝟙 N.X ≫ ρ[H', N.X] =
          ((ρ[H', N.X] ≫ (N.X ◁ e₁.inv)) ≫ (N.X ◁ e₁.hom)) ≫ (𝟙 N.X ▷ H')
        rw [Category.id_comp, id_whiskerRight, Category.comp_id, Category.assoc,
          ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]))
      (fun f ↦ by ext; change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom; rw [Category.comp_id, Category.id_comp]))

/-- Transport along `e₁ : H ≅ H'` and `e₂ : M ≅ N` via `RightComodObj.ofIso e₁ e₂` induces a
natural isomorphism `tensorComodObjFunctor ⟨M⟩ ⋙ RightComod.comap e₁.hom ≅
tensorComodObjFunctor ⟨N⟩` with components `X ◁ e₂.hom`. -/
@[expose]
def cotensorActionOfIso {H H' : V} [ComonObj H] [ComonObj H'] (e₁ : H ≅ H') [IsComonHom e₁.hom]
    {M N : V} (e₂ : M ≅ N) [RightComodObj H M] :
    tensorComodObjFunctor (RightComod.mk (H := H) M) ⋙ RightComod.comap e₁.hom ≅
      tensorComodObjFunctor (@RightComod.mk V _ _ H' _ N (RightComodObj.ofIso e₁ e₂)) :=
  NatIso.ofComponents
    (fun X ↦
      let _ : RightComodObj H' N := RightComodObj.ofIso e₁ e₂
      RightComod.mkIso
        { hom := X ◁ e₂.hom
          inv := X ◁ e₂.inv
          hom_inv_id := by
            change (X ◁ e₂.hom) ≫ (X ◁ e₂.inv) = 𝟙 (X ⊗ M)
            rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
          inv_hom_id := by
            change (X ◁ e₂.inv) ≫ (X ◁ e₂.hom) = 𝟙 (X ⊗ N)
            rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id] }
        (by
          change (X ◁ e₂.hom) ≫
              (X ◁ (e₂.inv ≫ ρ[H, M] ≫ (e₂.hom ⊗ₘ e₁.hom))) ≫ (α_ X N H').inv =
            (((X ◁ ρ[H, M]) ≫ (α_ X M H).inv) ≫ ((X ⊗ M) ◁ e₁.hom)) ≫ ((X ◁ e₂.hom) ▷ H')
          rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, tensorHom_def,
            whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
            associator_inv_naturality_right, associator_inv_naturality_middle_assoc,
            Category.assoc, Category.assoc]
          congr 2; exact (whisker_exchange (X ◁ e₂.hom) e₁.hom).symm))
    (fun f ↦ by ext; exact (whisker_exchange f e₂.hom).symm)

/-- Forward component of `cotensorActionOfIso e₁ e₂` at `X` is `X ◁ e₂.hom`. -/
@[simp] lemma cotensorActionOfIso_hom_app_hom {H H' : V} [ComonObj H] [ComonObj H']
    (e₁ : H ≅ H') [IsComonHom e₁.hom] {M N : V} (e₂ : M ≅ N) [RightComodObj H M] (X : V) :
    ((cotensorActionOfIso e₁ e₂).hom.app X).hom = X ◁ e₂.hom := rfl

/-- Inverse component of `cotensorActionOfIso e₁ e₂` at `X` is `X ◁ e₂.inv`. -/
@[simp] lemma cotensorActionOfIso_inv_app_hom {H H' : V} [ComonObj H] [ComonObj H']
    (e₁ : H ≅ H') [IsComonHom e₁.hom] {M N : V} (e₂ : M ≅ N) [RightComodObj H M] (X : V) :
    ((cotensorActionOfIso e₁ e₂).inv.app X).hom = X ◁ e₂.inv := rfl

/-- `cotensorActionOfIso e₁ e₂` is left-`V`-linear. -/
theorem cotensorActionOfIso_isLeftLinear {H H' : V} [ComonObj H] [ComonObj H']
    (e₁ : H ≅ H') [IsComonHom e₁.hom] {M N : V} (e₂ : M ≅ N) [RightComodObj H M] :
    let _ := comapLeftLinear e₁.hom
    let _ := tensorComodObjFunctorLeftLinear (RightComod.mk (H := H) M)
    let _ := tensorComodObjFunctorLeftLinear
      (@RightComod.mk V _ _ H' _ N (RightComodObj.ofIso e₁ e₂))
    NatTrans.IsLeftLinear (cotensorActionOfIso e₁ e₂).hom V := by
  let _ := comapLeftLinear e₁.hom
  let _ := tensorComodObjFunctorLeftLinear (RightComod.mk (H := H) M)
  let _ := tensorComodObjFunctorLeftLinear
    (@RightComod.mk V _ _ H' _ N (RightComodObj.ofIso e₁ e₂))
  refine ⟨fun X Y ↦ ?_⟩; ext
  change (𝟙 (X ⊗ Y ⊗ M) ≫ (α_ X Y M).inv) ≫ ((X ⊗ Y) ◁ e₂.hom) =
    (X ◁ (Y ◁ e₂.hom)) ≫ (α_ X Y N).inv
  rw [Category.id_comp, ← associator_inv_naturality_right]

/-- Transporting `RightComodObj.regular H` along `e₁ : H ≅ H'` recovers
`RightComodObj.regular H'`. -/
theorem rightComodObj_ofIso_regular {H H' : V} [ComonObj H] [ComonObj H']
    (e₁ : H ≅ H') [IsComonHom e₁.hom] :
    @RightComodObj.ofIso V _ _ H H' _ _ e₁ _ H H' e₁ (RightComodObj.regular H) =
      RightComodObj.regular H' := by
  ext; change e₁.inv ≫ Δ[H] ≫ (e₁.hom ⊗ₘ e₁.hom) = Δ[H']
  rw [← IsComonHom.hom_comul, Iso.inv_hom_id_assoc]

/-- Natural isomorphism `cofreeRightComod H ⋙ RightComod.comap e₁.hom ≅ cofreeRightComod H'`
with components `X ◁ e₁.hom`. -/
@[expose]
def cofreeRightComodIsoOfComonIso {H H' : V} [ComonObj H] [ComonObj H']
    (e₁ : H ≅ H') [IsComonHom e₁.hom] :
    cofreeRightComod H ⋙ RightComod.comap e₁.hom ≅ cofreeRightComod H' :=
  NatIso.ofComponents
    (fun X ↦ RightComod.mkIso
      { hom := X ◁ e₁.hom
        inv := X ◁ e₁.inv
        hom_inv_id := by
          change (X ◁ e₁.hom) ≫ (X ◁ e₁.inv) = 𝟙 (X ⊗ H)
          rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
        inv_hom_id := by
          change (X ◁ e₁.inv) ≫ (X ◁ e₁.hom) = 𝟙 (X ⊗ H')
          rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id] }
      (by
        change (X ◁ e₁.hom) ≫ (X ◁ Δ[H']) ≫ (α_ X H' H').inv =
          (((X ◁ Δ[H]) ≫ (α_ X H H).inv) ≫ ((X ⊗ H) ◁ e₁.hom)) ≫ ((X ◁ e₁.hom) ▷ H')
        rw [← whiskerLeft_comp_assoc, IsComonHom.hom_comul, tensorHom_def,
          whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
          associator_inv_naturality_right, associator_inv_naturality_middle_assoc,
          Category.assoc, Category.assoc]
        congr 2; exact (whisker_exchange (X ◁ e₁.hom) e₁.hom).symm))
    (fun f ↦ by ext; exact (whisker_exchange f e₁.hom).symm)

/-- Forward component of `cofreeRightComodIsoOfComonIso e₁` at `X` is `X ◁ e₁.hom`. -/
@[simp] lemma cofreeRightComodIsoOfComonIso_hom_app_hom {H H' : V} [ComonObj H] [ComonObj H']
    (e₁ : H ≅ H') [IsComonHom e₁.hom] (X : V) :
    ((cofreeRightComodIsoOfComonIso e₁).hom.app X).hom = X ◁ e₁.hom := rfl

/-- `cofreeRightComodIsoOfComonIso e₁` is left-`V`-linear. -/
theorem cofreeRightComodIsoOfComonIso_isLeftLinear {H H' : V} [ComonObj H] [ComonObj H']
    (e₁ : H ≅ H') [IsComonHom e₁.hom] :
    let _ := comapLeftLinear e₁.hom
    let _ := cofreeRightComodLeftLinear H
    let _ := cofreeRightComodLeftLinear H'
    NatTrans.IsLeftLinear (cofreeRightComodIsoOfComonIso e₁).hom V := by
  let _ := comapLeftLinear e₁.hom
  let _ := cofreeRightComodLeftLinear H
  let _ := cofreeRightComodLeftLinear H'
  refine ⟨fun X Y ↦ ?_⟩; ext
  rw [RightComod.comp_hom', RightComod.comp_hom', Functor.LaxLeftLinear.comp_μₗ,
    RightComod.comp_hom', RightComod.comap_map_hom, comapLeftLinear_μₗ_hom,
    cofreeRightComodLeftLinear_μₗ_hom, cofreeRightComodIsoOfComonIso_hom_app_hom,
    rightComod_actionHomRight_hom, cofreeRightComodIsoOfComonIso_hom_app_hom,
    cofreeRightComodLeftLinear_μₗ_hom]
  change (𝟙 (X ⊗ Y ⊗ H) ≫ (α_ X Y H).inv) ≫ ((X ⊗ Y) ◁ e₁.hom) =
    (X ◁ (Y ◁ e₁.hom)) ≫ (α_ X Y H').inv
  rw [Category.id_comp, ← associator_inv_naturality_right]

/-- Master cotensor-action transport theorem: `cotensorActionOfIso e₁ e₂` is left-`V`-linear on
`RightComod V H'`, its whiskering with `RightComod.forget H'` is a left-`V`-linear natural
isomorphism of underlying `V`-endofunctors with component `X ◁ e₂.hom`, and at the regular
comodule it agrees with `RightComodObj.regular H'` and `cofreeRightComodIsoOfComonIso e₁`. -/
theorem rightComodObj_cotensorAction_iso {H H' : V} [ComonObj H] [ComonObj H']
    (e₁ : H ≅ H') [IsComonHom e₁.hom] {M N : V} (e₂ : M ≅ N) [RightComodObj H M] (X : V) :
    let _ := comapLeftLinear e₁.hom
    let _ := rightComodForgetLeftLinear H'
    let _ := tensorComodObjFunctorLeftLinear (RightComod.mk (H := H) M)
    let _ := tensorComodObjFunctorLeftLinear
      (@RightComod.mk V _ _ H' _ N (RightComodObj.ofIso e₁ e₂))
    let _ := cofreeRightComodLeftLinear H
    let _ := cofreeRightComodLeftLinear H'
    NatTrans.IsLeftLinear (cotensorActionOfIso e₁ e₂).hom V ∧
    NatTrans.IsLeftLinear
      (Functor.whiskerRight (cotensorActionOfIso e₁ e₂).hom (RightComod.forget (C := V) H')) V ∧
    ((Functor.whiskerRight (cotensorActionOfIso e₁ e₂).hom
      (RightComod.forget (C := V) H')).app X = X ◁ e₂.hom) ∧
    (@RightComodObj.ofIso V _ _ H H' _ _ e₁ _ H H' e₁ (RightComodObj.regular H) =
      RightComodObj.regular H') ∧
    NatTrans.IsLeftLinear (cofreeRightComodIsoOfComonIso e₁).hom V := by
  let _ := comapLeftLinear e₁.hom
  let _ := rightComodForgetLeftLinear H'
  let _ := tensorComodObjFunctorLeftLinear (RightComod.mk (H := H) M)
  let _ := tensorComodObjFunctorLeftLinear
    (@RightComod.mk V _ _ H' _ N (RightComodObj.ofIso e₁ e₂))
  let _ := cofreeRightComodLeftLinear H
  let _ := cofreeRightComodLeftLinear H'
  have hlin : NatTrans.IsLeftLinear (cotensorActionOfIso e₁ e₂).hom V :=
    cotensorActionOfIso_isLeftLinear e₁ e₂
  refine ⟨hlin, inferInstance, cotensorActionOfIso_hom_app_hom e₁ e₂ X,
    rightComodObj_ofIso_regular e₁, cofreeRightComodIsoOfComonIso_isLeftLinear e₁⟩

end CotensorActionTransport

/-! ### 5. Concrete Non-Degenerate Witnesses in `Type 0` -/

section ConcreteWitnesses

/-- The diagonal comonoid structure on `Bool : Type 0`. -/
@[expose, instance_reducible]
def boolComonObj : ComonObj (Bool : Type 0) where
  counit := TypeCat.ofHom (fun _ ↦ PUnit.unit)
  comul := TypeCat.ofHom (fun b ↦ (b, b))
  counit_comul := ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl)
  comul_counit := ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl)
  comul_assoc := ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl)

/-- Evaluation of `boolComonObj.comul` on `b : Bool`. -/
@[simp] lemma boolComonObj_comul_apply (b : Bool) :
    (boolComonObj.comul : Bool → Bool × Bool) b = (b, b) := rfl

/-- Evaluation of `boolComonObj.counit` on `b : Bool`. -/
@[simp] lemma boolComonObj_counit_apply (b : Bool) :
    (boolComonObj.counit : Bool → PUnit) b = PUnit.unit := rfl

/-- The nontrivial involution automorphism `b ↦ !b` on `Bool : Type 0`. -/
@[expose]
def boolNotIso : (Bool : Type 0) ≅ Bool where
  hom := TypeCat.ofHom (fun b ↦ !b)
  inv := TypeCat.ofHom (fun b ↦ !b)
  hom_inv_id := ConcreteCategory.hom_ext _ _ (fun b ↦ Bool.not_not b)
  inv_hom_id := ConcreteCategory.hom_ext _ _ (fun b ↦ Bool.not_not b)

/-- Evaluation of `boolNotIso.hom` on `b : Bool`. -/
@[simp] lemma boolNotIso_hom_apply (b : Bool) : (boolNotIso.hom : Bool → Bool) b = !b := rfl

/-- Evaluation of `boolNotIso.inv` on `b : Bool`. -/
@[simp] lemma boolNotIso_inv_apply (b : Bool) : (boolNotIso.inv : Bool → Bool) b = !b := rfl

/-- Negation `boolNotIso.hom` is a comonoid automorphism of `boolComonObj`. -/
theorem boolNotIso_isComonHom :
    let _ := boolComonObj
    IsComonHom boolNotIso.hom := by
  let _ := boolComonObj
  exact ⟨ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl), ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl)⟩

/-- Non-vacuity witness for the cofree adjunction projection morphism on `Bool : Type 0`. -/
theorem cofreeRightComod_bool_projection_witness :
    let _ := boolComonObj
    let _ := rightComodMonoidalLeftAction (Type 0) Bool
    let _ := rightComodForgetLeftLinear (V := Type 0) Bool
    IsIso (projectionMorph (rightComodForgetCofreeAdj (V := Type 0) Bool) (Type 0) Bool Bool) ∧
      ((projectionMorph (rightComodForgetCofreeAdj (V := Type 0) Bool)
          (Type 0) Bool Bool).hom : Bool × (Bool × Bool) → (Bool × Bool) × Bool)
          (true, (false, true)) = ((true, false), true) := by
  let _ := boolComonObj
  let _ := rightComodMonoidalLeftAction (Type 0) Bool
  let _ := rightComodForgetLeftLinear (V := Type 0) Bool
  refine ⟨cofreeRightComod_isIso_μₗ (V := Type 0) Bool Bool Bool, ?_⟩
  rw [cofreeRightComod_rightAdjointLaxLeftLinear_μₗ_hom (V := Type 0) Bool Bool Bool]
  rfl

/-- Non-vacuity witness for `cotensorActionOfIso` along `boolNotIso`: evaluating at `(true, false)`
yields `(true, true) ≠ (true, false)`. -/
theorem rightComodObj_bool_not_cotensor_witness :
    let _ := boolComonObj
    let _ := RightComodObj.regular (C := Type 0) Bool
    have _ := boolNotIso_isComonHom
    (((cotensorActionOfIso (V := Type 0) boolNotIso boolNotIso).hom.app Bool).hom :
        Bool × Bool → Bool × Bool) (true, false) = (true, true) ∧
      ((true, true) : Bool × Bool) ≠ (true, false) := by
  let _ := boolComonObj
  let _ := RightComodObj.regular (C := Type 0) Bool
  have _ := boolNotIso_isComonHom
  refine ⟨?_, by decide⟩
  rw [cotensorActionOfIso_hom_app_hom]
  rfl

end ConcreteWitnesses

end CategoryTheory.MonoidalActionEnrichedInterop
