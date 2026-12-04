/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.ModuleFunctor
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
public import TauCeti.CategoryTheory.Semisimple.Basic
public import TauCeti.CategoryTheory.Simple.Classes

import TauCeti.CategoryTheory.Preadditive.Schur

/-!
# Fusion Categories and Monoidal Bimodule Categories

This module develops foundational definitions and categorical API for fusion categories, spherical
fusion categories, right-linear natural transformations, bilinear right actions, monoidal bimodule
categories, and bimodule functor categories at full universe generality under standard Lean axioms:

1. **Fusion and spherical fusion categories**: `PaperLib.CategoryTheory.IsFusionCategory` and
   `PaperLib.CategoryTheory.IsSphericalFusionCategory` built on
   `TauCeti.IsFiniteSemisimpleCategory`, `TauCeti.SimpleClasses`, `TauCeti.PivotalCategory`, and
   `TauCeti.SphericalCategory`.
2. **Right-linear functor operations, natural transformations, and bilinear right actions**:
   identity and composition for `Functor.LaxRightLinear`, `Functor.OplaxRightLinear`, and
   `Functor.RightLinear`, together with `PaperLib.CategoryTheory.NatTrans.IsRightLinear`, its
   oplax-lineator characterization, and `PaperLib.CategoryTheory.IsBilinearRightAction` mirroring
   `PaperLib.CategoryTheory.IsBilinearLeftAction`.
3. **Monoidal bimodule categories**: `PaperLib.CategoryTheory.MonoidalBimodule` with a coherent
   middle associator `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)` and the canonical self-bimodule instance
   `PaperLib.CategoryTheory.MonoidalBimodule.instSelf`.
4. **Bimodule functors and categories**: `PaperLib.CategoryTheory.Functor.BimoduleLinear`,
   `PaperLib.CategoryTheory.NatTrans.IsBimoduleLinear`, and `PaperLib.CategoryTheory.BimoduleFunCat`
   with its `Category` instance, faithful forgetful functor, and forgetful functor to
   `PaperLib.CategoryTheory.LeftLinearFunctor`.

## Main declarations

- `PaperLib.CategoryTheory.IsFusionCategory`, `PaperLib.CategoryTheory.isFusionCategory_iff`,
  `PaperLib.CategoryTheory.IsFusionCategory.endUnit_injective`,
  `PaperLib.CategoryTheory.IsFusionCategory.endUnit_surjective`,
  `PaperLib.CategoryTheory.IsFusionCategory.finrank_endUnit`,
  `PaperLib.CategoryTheory.IsFusionCategory.of_isAlgClosed`,
  `PaperLib.CategoryTheory.IsFusionCategory.nonempty_simpleClasses`,
  `PaperLib.CategoryTheory.IsSphericalFusionCategory`,
  `PaperLib.CategoryTheory.isSphericalFusionCategory_iff`.
- `PaperLib.CategoryTheory.Functor.LaxRightLinear.id`,
  `PaperLib.CategoryTheory.Functor.LaxRightLinear.comp`,
  `PaperLib.CategoryTheory.Functor.OplaxRightLinear.id`,
  `PaperLib.CategoryTheory.Functor.OplaxRightLinear.comp`,
  `PaperLib.CategoryTheory.Functor.RightLinear.id`,
  `PaperLib.CategoryTheory.Functor.RightLinear.comp`,
  `PaperLib.CategoryTheory.NatTrans.IsRightLinear`,
  `PaperLib.CategoryTheory.NatTrans.IsRightLinear.app_comp_δᵣ`,
  `PaperLib.CategoryTheory.NatTrans.IsRightLinear.of_app_comp_δᵣ`,
  `PaperLib.CategoryTheory.IsBilinearRightAction`,
  `PaperLib.CategoryTheory.isBilinearRightAction_iff`,
  `PaperLib.CategoryTheory.isBilinearRightAction_self`.
- `PaperLib.CategoryTheory.MonoidalBimodule`, `PaperLib.CategoryTheory.MonoidalBimodule.instSelf`,
  `PaperLib.CategoryTheory.Functor.BimoduleLinear`,
  `PaperLib.CategoryTheory.Functor.BimoduleLinear.id`,
  `PaperLib.CategoryTheory.Functor.BimoduleLinear.comp`,
  `PaperLib.CategoryTheory.NatTrans.IsBimoduleLinear`, `PaperLib.CategoryTheory.BimoduleFunCat`,
  `PaperLib.CategoryTheory.BimoduleFunCat.toLeftLinearFunctor`.

## References

- P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, American Mathematical Society, 2015, DOI `10.1090/surv/205`.
- P. Etingof, D. Nikshych, V. Ostrik, *On fusion categories*, Annals of Mathematics 162 (2005),
  581–642, DOI `10.4007/annals.2005.162.581`.
- P. Etingof, D. Nikshych, V. Ostrik, *Fusion categories and homotopy theory*, Quantum Topology 1
  (2010), 209–273, DOI `10.4171/qt/6`.
- V. Turaev, A. Virelizier, *Monoidal Categories and Topological Field Theory*, Progress in
  Mathematics 322, Birkhäuser, 2017, DOI `10.1007/978-3-319-49834-8`.
-/

public section

universe w u u₁ u₂ u₃ v v₁ v₂ v₃

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.MonoidalCategory
open scoped _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction
  _root_.CategoryTheory.MonoidalCategory.MonoidalRightAction

/-! ### 1. Fusion and spherical fusion categories -/

section FusionCategory

/-- A finitely semisimple `k`-linear abelian rigid monoidal category `C` is a **fusion category**
over `k` if it has finitely many isomorphism classes of simple objects, a simple monoidal unit
`𝟙_ C`, finite-dimensional morphism spaces over `k`, and scalar unit endomorphism ring
`End (𝟙_ C) ≃ k` (bijectivity of `c ↦ c • 𝟙 (𝟙_ C)`). -/
class IsFusionCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C]
    [TauCeti.IsFiniteSemisimpleCategory C] : Prop where
  /-- There are finitely many isomorphism classes of simple objects in `C`. -/
  finiteSimpleClasses : Finite (TauCeti.SimpleClasses C)
  /-- The monoidal unit `𝟙_ C` is a simple object. -/
  simpleUnit : Simple (𝟙_ C)
  /-- Every Hom space `X ⟶ Y` is finite-dimensional over `k`. -/
  finiteDimensionalHom : ∀ X Y : C, FiniteDimensional k (X ⟶ Y)
  /-- The canonical scalar map `k → (𝟙_ C ⟶ 𝟙_ C)` is bijective. -/
  endUnit_bijective : Function.Bijective (fun c : k => c • 𝟙 (𝟙_ C))

attribute [instance] IsFusionCategory.finiteDimensionalHom

/-- A **spherical fusion category** over `k` is a fusion category equipped with a spherical pivotal
structure. -/
class IsSphericalFusionCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [TauCeti.IsFiniteSemisimpleCategory C]
    [TauCeti.PivotalCategory C] : Prop extends IsFusionCategory k C, TauCeti.SphericalCategory C

section Lemmas

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [TauCeti.IsFiniteSemisimpleCategory C]

/-- Characterization of `IsFusionCategory` in terms of its four defining properties. -/
theorem isFusionCategory_iff :
    IsFusionCategory k C ↔
      Finite (TauCeti.SimpleClasses C) ∧
      Simple (𝟙_ C) ∧
      (∀ X Y : C, FiniteDimensional k (X ⟶ Y)) ∧
      Function.Bijective (fun c : k => c • 𝟙 (𝟙_ C)) :=
  ⟨fun h => ⟨h.finiteSimpleClasses, h.simpleUnit, h.finiteDimensionalHom, h.endUnit_bijective⟩,
   fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩⟩

/-- In a fusion category, the scalar map `k → (𝟙_ C ⟶ 𝟙_ C)` is injective. -/
theorem IsFusionCategory.endUnit_injective [IsFusionCategory k C] :
    Function.Injective (fun c : k => c • 𝟙 (𝟙_ C)) :=
  (IsFusionCategory.endUnit_bijective (k := k) (C := C)).injective

/-- In a fusion category, the scalar map `k → (𝟙_ C ⟶ 𝟙_ C)` is surjective. -/
theorem IsFusionCategory.endUnit_surjective [IsFusionCategory k C] :
    Function.Surjective (fun c : k => c • 𝟙 (𝟙_ C)) :=
  (IsFusionCategory.endUnit_bijective (k := k) (C := C)).surjective

/-- In a fusion category over `k`, the endomorphism space `𝟙_ C ⟶ 𝟙_ C` has `k`-dimension `1`. -/
theorem IsFusionCategory.finrank_endUnit [IsFusionCategory k C] :
    Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 := by
  let e : k ≃ₗ[k] (𝟙_ C ⟶ 𝟙_ C) :=
    LinearEquiv.ofBijective
      { toFun := fun c : k => c • 𝟙 (𝟙_ C)
        map_add' := fun a b => add_smul a b (𝟙 (𝟙_ C))
        map_smul' := fun a b => mul_smul a b (𝟙 (𝟙_ C)) }
      (IsFusionCategory.endUnit_bijective (k := k) (C := C))
  rw [← e.finrank_eq, Module.finrank_self]

/-- Over an algebraically closed field `k`, a finitely semisimple `k`-linear abelian rigid monoidal
category with finitely many simple isomorphism classes, simple monoidal unit, and
finite-dimensional Hom spaces is a fusion category (`endUnit_bijective` follows from Schur's
lemma). -/
theorem IsFusionCategory.of_isAlgClosed [IsAlgClosed k]
    (hfin : Finite (TauCeti.SimpleClasses C))
    (hunit : Simple (𝟙_ C))
    (hdim : ∀ X Y : C, FiniteDimensional k (X ⟶ Y)) :
    IsFusionCategory k C := by
  refine ⟨hfin, hunit, hdim, ?_⟩
  let e := TauCeti.endAlgEquivOfSimple k (𝟙_ C)
  have heq : (fun c : k => c • 𝟙 (𝟙_ C)) = fun c : k => (e.symm c).asHom := by
    ext c
    have hsmul : e.symm (c • (1 : k)) = c • e.symm (1 : k) := map_smul e.symm c (1 : k)
    have h1 : e.symm (1 : k) = 1 := map_one e.symm
    rw [smul_eq_mul, mul_one] at hsmul
    rw [hsmul, h1]
    rfl
  rw [heq]
  exact Function.Bijective.comp
    ⟨fun _ _ h => End.ext h, fun f => ⟨End.of f, rfl⟩⟩ e.symm.bijective

/-- In a fusion category, the set of isomorphism classes of simple objects is nonempty because the
monoidal unit is simple. -/
theorem IsFusionCategory.nonempty_simpleClasses [IsFusionCategory k C] :
    Nonempty (TauCeti.SimpleClasses C) := by
  have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := k) (C := C)
  exact ⟨TauCeti.SimpleClasses.classOf (𝟙_ C)⟩

/-- Characterization of `IsSphericalFusionCategory` in terms of `IsFusionCategory` and
`TauCeti.SphericalCategory`. -/
theorem isSphericalFusionCategory_iff [TauCeti.PivotalCategory C] :
    IsSphericalFusionCategory k C ↔ IsFusionCategory k C ∧ TauCeti.SphericalCategory C :=
  ⟨fun h => ⟨h.toIsFusionCategory, h.toSphericalCategory⟩,
   fun ⟨h₁, h₂⟩ => { toIsFusionCategory := h₁, toSphericalCategory := h₂ }⟩

end Lemmas

end FusionCategory

/-! ### 2. Right-linear functor operations, natural transformations, and bilinear right actions -/

section RightLinearOps

open MonoidalRightAction

namespace Functor

section RightLinearDefs

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalRightAction C D]
  {D' : Type*} [Category* D'] [MonoidalRightAction C D']
  {D'' : Type*} [Category* D''] [MonoidalRightAction C D'']

namespace LaxRightLinear

open _root_.CategoryTheory.Functor.LaxRightLinear (μᵣ μᵣ_naturality_right
  μᵣ_naturality_right_assoc μᵣ_naturality_left μᵣ_naturality_left_assoc
  μᵣ_associativity μᵣ_associativity_assoc μᵣ_unitality)

variable (C D) in
/-- The identity functor is lax right-linear with identity lineators. -/
@[expose, instance_reducible]
def id : (𝟭 D).LaxRightLinear C where
  μᵣ _ _ := 𝟙 _

/-- The right lineator of the identity lax right-linear functor is the identity morphism. -/
@[simp]
theorem id_μᵣ (d : D) (c : C) : (id C D).μᵣ d c = 𝟙 (d ⊙ᵣ c) := rfl

/-- The composite of two lax right-linear functors is lax right-linear. -/
@[expose, instance_reducible]
def comp (F : D ⥤ D') (G : D' ⥤ D'')
    [_root_.CategoryTheory.Functor.LaxRightLinear F C]
    [_root_.CategoryTheory.Functor.LaxRightLinear G C] :
    (F ⋙ G).LaxRightLinear C where
  μᵣ d c := μᵣ G (F.obj d) c ≫ G.map (μᵣ F d c)
  μᵣ_naturality_right d _ _ f := by
    simp_rw [_root_.CategoryTheory.Functor.comp_obj, _root_.CategoryTheory.Functor.comp_map,
      μᵣ_naturality_right_assoc, Category.assoc, ← G.map_comp, μᵣ_naturality_right]
  μᵣ_naturality_left f c := by
    simp_rw [_root_.CategoryTheory.Functor.comp_obj, _root_.CategoryTheory.Functor.comp_map,
      μᵣ_naturality_left_assoc, Category.assoc, ← G.map_comp, μᵣ_naturality_left]
  μᵣ_associativity d c c' := by
    simp only [_root_.CategoryTheory.Functor.comp_obj, _root_.CategoryTheory.Functor.comp_map,
      Category.assoc, comp_actionHomLeft, μᵣ_naturality_left_assoc,
      ← μᵣ_associativity_assoc G, ← G.map_comp, μᵣ_associativity]
  μᵣ_unitality d := by
    simp only [_root_.CategoryTheory.Functor.comp_obj, _root_.CategoryTheory.Functor.comp_map,
      Category.assoc, ← G.map_comp, ← μᵣ_unitality, ← μᵣ_unitality G]

/-- The right lineator of a composite lax right-linear functor. -/
@[simp]
theorem comp_μᵣ (F : D ⥤ D') (G : D' ⥤ D'')
    [_root_.CategoryTheory.Functor.LaxRightLinear F C]
    [_root_.CategoryTheory.Functor.LaxRightLinear G C]
    (d : D) (c : C) :
    (comp (C := C) F G).μᵣ d c = μᵣ G (F.obj d) c ≫ G.map (μᵣ F d c) := rfl

end LaxRightLinear

namespace OplaxRightLinear

open _root_.CategoryTheory.Functor.OplaxRightLinear (δᵣ δᵣ_naturality_right
  δᵣ_naturality_left δᵣ_naturality_left_assoc δᵣ_associativity δᵣ_unitality_inv)

variable (C D) in
/-- The identity functor is oplax right-linear with identity lineators. -/
@[expose, instance_reducible]
def id : (𝟭 D).OplaxRightLinear C where
  δᵣ _ _ := 𝟙 _

/-- The oplax right lineator of the identity functor is the identity morphism. -/
@[simp]
theorem id_δᵣ (d : D) (c : C) : (id C D).δᵣ d c = 𝟙 (d ⊙ᵣ c) := rfl

/-- The composite of two oplax right-linear functors is oplax right-linear. -/
@[expose, instance_reducible]
def comp (F : D ⥤ D') (G : D' ⥤ D'')
    [_root_.CategoryTheory.Functor.OplaxRightLinear F C]
    [_root_.CategoryTheory.Functor.OplaxRightLinear G C] :
    (F ⋙ G).OplaxRightLinear C where
  δᵣ d c := G.map (δᵣ F d c) ≫ δᵣ G (F.obj d) c
  δᵣ_naturality_right d _ _ f := by
    simp_rw [_root_.CategoryTheory.Functor.comp_obj, _root_.CategoryTheory.Functor.comp_map,
      ← G.map_comp_assoc, δᵣ_naturality_right, G.map_comp, Category.assoc, δᵣ_naturality_right]
  δᵣ_naturality_left f c := by
    simp_rw [_root_.CategoryTheory.Functor.comp_obj, _root_.CategoryTheory.Functor.comp_map,
      ← G.map_comp_assoc, δᵣ_naturality_left, G.map_comp, Category.assoc, δᵣ_naturality_left]
  δᵣ_associativity d c c' := by
    simp only [_root_.CategoryTheory.Functor.comp_obj, _root_.CategoryTheory.Functor.comp_map,
      Category.assoc, δᵣ_associativity, ← G.map_comp_assoc, comp_actionHomLeft,
      ← δᵣ_naturality_left_assoc]
  δᵣ_unitality_inv d := by
    simp only [_root_.CategoryTheory.Functor.comp_obj, _root_.CategoryTheory.Functor.comp_map,
      δᵣ_unitality_inv G, δᵣ_unitality_inv F d, G.map_comp, Category.assoc]

/-- The oplax right lineator of a composite oplax right-linear functor. -/
@[simp]
theorem comp_δᵣ (F : D ⥤ D') (G : D' ⥤ D'')
    [_root_.CategoryTheory.Functor.OplaxRightLinear F C]
    [_root_.CategoryTheory.Functor.OplaxRightLinear G C]
    (d : D) (c : C) :
    (comp (C := C) F G).δᵣ d c = G.map (δᵣ F d c) ≫ δᵣ G (F.obj d) c := rfl

end OplaxRightLinear

namespace RightLinear

variable (C D) in
/-- The identity functor is right-linear with identity lineators. -/
@[expose, instance_reducible]
def id : (𝟭 D).RightLinear C where
  toLaxRightLinear := LaxRightLinear.id C D
  toOplaxRightLinear := OplaxRightLinear.id C D
  μᵣ_comp_δᵣ _ _ := Category.id_comp _
  δᵣ_comp_μᵣ _ _ := Category.id_comp _

/-- The underlying lax structure of `RightLinear.id` is `LaxRightLinear.id`. -/
@[simp]
theorem id_toLaxRightLinear : (id C D).toLaxRightLinear = LaxRightLinear.id C D := rfl

/-- The underlying oplax structure of `RightLinear.id` is `OplaxRightLinear.id`. -/
@[simp]
theorem id_toOplaxRightLinear : (id C D).toOplaxRightLinear = OplaxRightLinear.id C D := rfl

/-- The composite of two right-linear functors is right-linear. -/
@[expose, instance_reducible]
def comp (F : D ⥤ D') (G : D' ⥤ D'')
    [_root_.CategoryTheory.Functor.RightLinear F C]
    [_root_.CategoryTheory.Functor.RightLinear G C] :
    (F ⋙ G).RightLinear C where
  toLaxRightLinear := LaxRightLinear.comp F G
  toOplaxRightLinear := OplaxRightLinear.comp F G
  μᵣ_comp_δᵣ d c := by
    change (_root_.CategoryTheory.Functor.LaxRightLinear.μᵣ G (F.obj d) c ≫
        G.map (_root_.CategoryTheory.Functor.LaxRightLinear.μᵣ F d c)) ≫
      (G.map (_root_.CategoryTheory.Functor.OplaxRightLinear.δᵣ F d c) ≫
        _root_.CategoryTheory.Functor.OplaxRightLinear.δᵣ G (F.obj d) c) = 𝟙 _
    simp [← G.map_comp_assoc]
  δᵣ_comp_μᵣ d c := by
    change (G.map (_root_.CategoryTheory.Functor.OplaxRightLinear.δᵣ F d c) ≫
        _root_.CategoryTheory.Functor.OplaxRightLinear.δᵣ G (F.obj d) c) ≫
      (_root_.CategoryTheory.Functor.LaxRightLinear.μᵣ G (F.obj d) c ≫
        G.map (_root_.CategoryTheory.Functor.LaxRightLinear.μᵣ F d c)) = 𝟙 _
    simp [← G.map_comp]

/-- The underlying lax structure of `RightLinear.comp` is `LaxRightLinear.comp`. -/
@[simp]
theorem comp_toLaxRightLinear (F : D ⥤ D') (G : D' ⥤ D'')
    [_root_.CategoryTheory.Functor.RightLinear F C]
    [_root_.CategoryTheory.Functor.RightLinear G C] :
    (comp (C := C) F G).toLaxRightLinear = LaxRightLinear.comp F G := rfl

/-- The underlying oplax structure of `RightLinear.comp` is `OplaxRightLinear.comp`. -/
@[simp]
theorem comp_toOplaxRightLinear (F : D ⥤ D') (G : D' ⥤ D'')
    [_root_.CategoryTheory.Functor.RightLinear F C]
    [_root_.CategoryTheory.Functor.RightLinear G C] :
    (comp (C := C) F G).toOplaxRightLinear = OplaxRightLinear.comp F G := rfl

end RightLinear

end RightLinearDefs

end Functor

namespace NatTrans

open Functor.LaxRightLinear Functor.OplaxRightLinear

/-- A natural transformation `τ : F₁ ⟶ F₂` between lax right-linear functors is right-linear
if it commutes with the right lineators:
`μᵣ F₁ d c ≫ τ.app (d ⊙ᵣ c) = τ.app d ⊵ᵣ c ≫ μᵣ F₂ d c`. -/
class IsRightLinear {D : Type*} [Category* D] {D' : Type*} [Category* D']
    {F₁ F₂ : D ⥤ D'} (τ : F₁ ⟶ F₂) (C : Type*) [Category* C]
    [MonoidalCategory C] [MonoidalRightAction C D] [MonoidalRightAction C D']
    [Functor.LaxRightLinear F₁ C] [Functor.LaxRightLinear F₂ C] : Prop where
  /-- Compatibility of `τ` with the lax right lineators `μᵣ`. -/
  μᵣ_comp_app (τ) (d : D) (c : C) :
    μᵣ F₁ d c ≫ τ.app (d ⊙ᵣ c) = τ.app d ⊵ᵣ c ≫ μᵣ F₂ d c := by cat_disch

namespace IsRightLinear

attribute [reassoc (attr := simp)] μᵣ_comp_app

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalRightAction C D]
  {D' : Type*} [Category* D'] [MonoidalRightAction C D']

/-- Equivalence characterizing `IsRightLinear` directly by `μᵣ_naturality`. -/
theorem iff {F₁ F₂ : D ⥤ D'} [Functor.LaxRightLinear F₁ C] [Functor.LaxRightLinear F₂ C]
    (τ : F₁ ⟶ F₂) :
    IsRightLinear τ C ↔
      ∀ (d : D) (c : C), τ.app d ⊵ᵣ c ≫ μᵣ F₂ d c = μᵣ F₁ d c ≫ τ.app (d ⊙ᵣ c) :=
  ⟨fun h d c => (h.μᵣ_comp_app d c).symm, fun h => ⟨fun d c => (h d c).symm⟩⟩

/-- The identity natural transformation is right-linear. -/
instance id {F₁ : D ⥤ D'} [Functor.LaxRightLinear F₁ C] : IsRightLinear (𝟙 F₁) C where

/-- The vertical composite of right-linear natural transformations is right-linear. -/
instance comp {F₁ F₂ F₃ : D ⥤ D'}
    [Functor.LaxRightLinear F₁ C] [Functor.LaxRightLinear F₂ C] [Functor.LaxRightLinear F₃ C]
    (τ : F₁ ⟶ F₂) (τ' : F₂ ⟶ F₃) [IsRightLinear τ C] [IsRightLinear τ' C] :
    IsRightLinear (τ ≫ τ') C where
  μᵣ_comp_app d c := by simp

/-- The inverse of a natural isomorphism whose forward map is right-linear is right-linear. -/
instance of_iso_inv {F₁ F₂ : D ⥤ D'}
    [Functor.LaxRightLinear F₁ C] [Functor.LaxRightLinear F₂ C]
    (e : F₁ ≅ F₂) [IsRightLinear e.hom C] :
    IsRightLinear e.inv C where
  μᵣ_comp_app d c := by
    rw [← cancel_mono (e.hom.app (d ⊙ᵣ c))]
    simp [← MonoidalRightAction.comp_actionHomLeft_assoc]

/-- For right-linear functors, a right-linear natural transformation commutes with the oplax
lineators `δᵣ`. -/
@[reassoc]
theorem app_comp_δᵣ {F₁ F₂ : D ⥤ D'} [Functor.RightLinear F₁ C] [Functor.RightLinear F₂ C]
    (τ : F₁ ⟶ F₂) [IsRightLinear τ C] (d : D) (c : C) :
    τ.app (d ⊙ᵣ c) ≫ δᵣ F₂ d c = δᵣ F₁ d c ≫ τ.app d ⊵ᵣ c := by
  rw [← cancel_epi (μᵣ F₁ d c), μᵣ_comp_app_assoc]
  simp

/-- For right-linear functors, commuting with the oplax lineators `δᵣ` implies right-linearity. -/
theorem of_app_comp_δᵣ {F₁ F₂ : D ⥤ D'} [Functor.RightLinear F₁ C] [Functor.RightLinear F₂ C]
    (τ : F₁ ⟶ F₂)
    (h : ∀ (d : D) (c : C), τ.app (d ⊙ᵣ c) ≫ δᵣ F₂ d c = δᵣ F₁ d c ≫ τ.app d ⊵ᵣ c) :
    IsRightLinear τ C where
  μᵣ_comp_app d c := by
    rw [← cancel_mono (δᵣ F₂ d c), Category.assoc, h]
    simp

end IsRightLinear

end NatTrans

section BilinearRightAction

variable (k D M : Type*) [Semiring k] [Category* D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [Category* M] [Preadditive M] [Linear k M] [MonoidalRightAction D M]

/-- Predicate that a right `D`-action on `M` is `k`-bilinear in each variable separately,
mirroring `PaperLib.CategoryTheory.IsBilinearLeftAction`. -/
def IsBilinearRightAction : Prop :=
  (∀ d : D, (actionRight M d).Additive ∧ Functor.Linear k (actionRight M d)) ∧
    ∀ m : M, (actionLeft D m).Additive ∧ Functor.Linear k (actionLeft D m)

/-- Definitional characterization of `IsBilinearRightAction`. -/
theorem isBilinearRightAction_iff :
    IsBilinearRightAction k D M ↔
      (∀ d : D, (actionRight M d).Additive ∧ Functor.Linear k (actionRight M d)) ∧
      ∀ m : M, (actionLeft D m).Additive ∧ Functor.Linear k (actionLeft D m) :=
  Iff.rfl

/-- Every `k`-bilinear monoidal category acts `k`-bilinearly on itself on the right. -/
theorem isBilinearRightAction_self [MonoidalPreadditive D] [MonoidalLinear k D] :
    IsBilinearRightAction k D D :=
  ⟨fun d => ⟨⟨fun {_ _} f g => by change (f + g) ▷ d = f ▷ d + g ▷ d; simp⟩,
             ⟨fun {_ _} f r => by change (r • f) ▷ d = r • (f ▷ d); simp⟩⟩,
   fun m => ⟨⟨fun {_ _} f g => by change m ◁ (f + g) = m ◁ f + m ◁ g; simp⟩,
             ⟨fun {_ _} f r => by change m ◁ (r • f) = r • (m ◁ f); simp⟩⟩⟩

end BilinearRightAction

end RightLinearOps

/-! ### 3. Monoidal bimodule categories -/

section MonoidalBimodule

/-- A `(C, D)`-bimodule category structure on `M` equips a left `C`-action and a right `D`-action
on `M` with a natural middle associator isomorphism `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)` satisfying
the left and right pentagon and triangle coherence laws. -/
class MonoidalBimodule (C : Type u₁) (D : Type u₂) (M : Type u₃)
    [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} M]
    [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] where
  /-- The middle associator isomorphism `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)`. -/
  middleAssoc (c : C) (m : M) (d : D) : (c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)
  /-- Naturality of the middle associator in all three variables. -/
  middleAssoc_naturality {c₁ c₂ : C} {m₁ m₂ : M} {d₁ d₂ : D}
      (f : c₁ ⟶ c₂) (g : m₁ ⟶ m₂) (h : d₁ ⟶ d₂) :
      ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ (middleAssoc c₂ m₂ d₂).hom =
        (middleAssoc c₁ m₁ d₁).hom ≫ (f ⊙ₗₘ (g ⊙ᵣₘ h)) := by cat_disch
  /-- Left pentagon coherence between `αₗ` and `middleAssoc`. -/
  middleAssoc_pentagon_left (c₁ c₂ : C) (m : M) (d : D) :
      (αₗ c₁ c₂ m).hom ⊵ᵣ d ≫ (middleAssoc c₁ (c₂ ⊙ₗ m) d).hom ≫
        c₁ ⊴ₗ (middleAssoc c₂ m d).hom =
      (middleAssoc (c₁ ⊗ c₂) m d).hom ≫ (αₗ c₁ c₂ (m ⊙ᵣ d)).hom := by cat_disch
  /-- Right pentagon coherence between `αᵣ` and `middleAssoc`. -/
  middleAssoc_pentagon_right (c : C) (m : M) (d₁ d₂ : D) :
      (αᵣ (c ⊙ₗ m) d₁ d₂).inv ≫ (middleAssoc c m (d₁ ⊗ d₂)).hom =
      (middleAssoc c m d₁).hom ⊵ᵣ d₂ ≫ (middleAssoc c (m ⊙ᵣ d₁) d₂).hom ≫
        c ⊴ₗ (αᵣ m d₁ d₂).inv := by cat_disch
  /-- Left triangle coherence between `λₗ` and `middleAssoc`. -/
  middleAssoc_triangle_left (m : M) (d : D) :
      (λₗ[C] m).hom ⊵ᵣ d =
        (middleAssoc (𝟙_ C) m d).hom ≫ (λₗ[C] (m ⊙ᵣ d)).hom := by cat_disch
  /-- Right triangle coherence between `ρᵣ` and `middleAssoc`. -/
  middleAssoc_triangle_right (c : C) (m : M) :
      (ρᵣ[D] (c ⊙ₗ m)).hom =
        (middleAssoc c m (𝟙_ D)).hom ≫ c ⊴ₗ (ρᵣ[D] m).hom := by cat_disch

namespace MonoidalBimodule

attribute [reassoc] middleAssoc_naturality middleAssoc_pentagon_left middleAssoc_pentagon_right
attribute [reassoc] middleAssoc_triangle_left middleAssoc_triangle_right

section Lemmas

variable {C : Type u₁} {D : Type u₂} {M : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} M]
  [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [MonoidalBimodule C D M]

/-- Naturality of `middleAssoc` in the left `C`-variable. -/
@[reassoc (attr := simp)]
theorem middleAssoc_hom_naturality_left {c₁ c₂ : C} (f : c₁ ⟶ c₂) (m : M) (d : D) :
    (f ⊵ₗ m) ⊵ᵣ d ≫ (middleAssoc c₂ m d).hom =
      (middleAssoc c₁ m d).hom ≫ f ⊵ₗ (m ⊙ᵣ d) := by
  simpa using middleAssoc_naturality (C := C) (D := D) (M := M) f (𝟙 m) (𝟙 d)

/-- Naturality of `middleAssoc` in the middle `M`-variable. -/
@[reassoc (attr := simp)]
theorem middleAssoc_hom_naturality_mid (c : C) {m₁ m₂ : M} (g : m₁ ⟶ m₂) (d : D) :
    (c ⊴ₗ g) ⊵ᵣ d ≫ (middleAssoc c m₂ d).hom =
      (middleAssoc c m₁ d).hom ≫ c ⊴ₗ (g ⊵ᵣ d) := by
  simpa using middleAssoc_naturality (C := C) (D := D) (M := M) (𝟙 c) g (𝟙 d)

/-- Naturality of `middleAssoc` in the right `D`-variable. -/
@[reassoc (attr := simp)]
theorem middleAssoc_hom_naturality_right (c : C) (m : M) {d₁ d₂ : D} (h : d₁ ⟶ d₂) :
    (c ⊙ₗ m) ⊴ᵣ h ≫ (middleAssoc c m d₂).hom =
      (middleAssoc c m d₁).hom ≫ c ⊴ₗ (m ⊴ᵣ h) := by
  simpa using middleAssoc_naturality (C := C) (D := D) (M := M) (𝟙 c) (𝟙 m) h

/-- Naturality of the inverse middle associator in all three variables. -/
@[reassoc]
theorem middleAssoc_inv_naturality {c₁ c₂ : C} {m₁ m₂ : M} {d₁ d₂ : D}
    (f : c₁ ⟶ c₂) (g : m₁ ⟶ m₂) (h : d₁ ⟶ d₂) :
    (f ⊙ₗₘ (g ⊙ᵣₘ h)) ≫ (middleAssoc c₂ m₂ d₂).inv =
      (middleAssoc c₁ m₁ d₁).inv ≫ ((f ⊙ₗₘ g) ⊙ᵣₘ h) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, middleAssoc_naturality]

end Lemmas

/-- Every monoidal category `C` is canonically a `(C, C)`-bimodule category over itself via its
associator `α_`. -/
instance instSelf (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    MonoidalBimodule C C C where
  middleAssoc c m d := α_ c m d
  middleAssoc_naturality f g h := by
    change ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ (f ⊗ₘ (g ⊗ₘ h))
    exact associator_naturality f g h
  middleAssoc_pentagon_left c₁ c₂ m d := by
    change (α_ c₁ c₂ m).hom ▷ d ≫ (α_ c₁ (c₂ ⊗ m) d).hom ≫ c₁ ◁ (α_ c₂ m d).hom =
      (α_ (c₁ ⊗ c₂) m d).hom ≫ (α_ c₁ c₂ (m ⊗ d)).hom
    exact pentagon c₁ c₂ m d
  middleAssoc_pentagon_right c m d₁ d₂ := by
    change (α_ (c ⊗ m) d₁ d₂).hom ≫ (α_ c m (d₁ ⊗ d₂)).hom =
      (α_ c m d₁).hom ▷ d₂ ≫ (α_ c (m ⊗ d₁) d₂).hom ≫ c ◁ (α_ m d₁ d₂).hom
    exact (pentagon c m d₁ d₂).symm
  middleAssoc_triangle_left m d := by
    change (λ_ m).hom ▷ d = (α_ (𝟙_ C) m d).hom ≫ (λ_ (m ⊗ d)).hom
    rw [leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]
  middleAssoc_triangle_right c m := by
    change (ρ_ (c ⊗ m)).hom = (α_ c m (𝟙_ C)).hom ≫ c ◁ (ρ_ m).hom
    exact rightUnitor_tensor_hom c m

/-- The middle associator of `MonoidalBimodule.instSelf C` is the monoidal associator `α_`. -/
@[simp]
theorem instSelf_middleAssoc {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (c m d : C) :
    (instSelf C).middleAssoc c m d = α_ c m d := rfl

end MonoidalBimodule

end MonoidalBimodule

/-! ### 4. Bimodule functors and bimodule functor categories -/

/-- A `(C, D)`-bimodule linear functor `F : M ⥤ N` is a functor equipped with left `C`-linear and
right `D`-linear structures whose lineators commute with the middle associators. -/
class Functor.BimoduleLinear {M : Type u₃} {N : Type*} [Category.{v₃} M] [Category* N]
    (F : M ⥤ N) (C : Type u₁) (D : Type u₂)
    [Category.{v₁} C] [Category.{v₂} D] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction C N] [MonoidalRightAction D N]
    [MonoidalBimodule C D M] [MonoidalBimodule C D N] extends
    Functor.LeftLinear F C, Functor.RightLinear F D where
  /-- Compatibility of left and right lineators with `MonoidalBimodule.middleAssoc`. -/
  middleAssoc_compat (F) (c : C) (m : M) (d : D) :
    Functor.LaxLeftLinear.μₗ F c m ⊵ᵣ d ≫
      Functor.LaxRightLinear.μᵣ F (c ⊙ₗ m) d ≫
      F.map (MonoidalBimodule.middleAssoc c m d).hom =
    (MonoidalBimodule.middleAssoc c (F.obj m) d).hom ≫
      c ⊴ₗ Functor.LaxRightLinear.μᵣ F m d ≫
      Functor.LaxLeftLinear.μₗ F c (m ⊙ᵣ d) := by cat_disch

namespace Functor.BimoduleLinear

open _root_.CategoryTheory.Functor (LaxLeftLinear LaxRightLinear)

attribute [reassoc] middleAssoc_compat

variable {C : Type u₁} {D : Type u₂} {M : Type u₃} {N : Type*} {P : Type*}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} M] [Category* N] [Category* P]
  [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N]
  [MonoidalLeftAction C P] [MonoidalRightAction D P]
  [MonoidalBimodule C D M] [MonoidalBimodule C D N] [MonoidalBimodule C D P]

variable (C D M) in
/-- The identity functor `𝟭 M` is canonically `(C, D)`-bimodule linear. -/
@[expose, instance_reducible]
def id : Functor.BimoduleLinear (𝟭 M) C D where
  toLeftLinear := Functor.LeftLinear.id C M
  toRightLinear := Functor.RightLinear.id D M
  middleAssoc_compat c m d := by
    change (𝟙 (c ⊙ₗ m)) ⊵ᵣ d ≫ 𝟙 ((c ⊙ₗ m) ⊙ᵣ d) ≫ (MonoidalBimodule.middleAssoc c m d).hom =
      (MonoidalBimodule.middleAssoc c m d).hom ≫ c ⊴ₗ 𝟙 (m ⊙ᵣ d) ≫ 𝟙 (c ⊙ₗ (m ⊙ᵣ d))
    simp

/-- The underlying left-linear structure of `BimoduleLinear.id` is `LeftLinear.id`. -/
@[simp]
theorem id_toLeftLinear : (id C D M).toLeftLinear = Functor.LeftLinear.id C M := rfl

/-- The underlying right-linear structure of `BimoduleLinear.id` is `RightLinear.id`. -/
@[simp]
theorem id_toRightLinear : (id C D M).toRightLinear = Functor.RightLinear.id D M := rfl

/-- The composite of two `(C, D)`-bimodule linear functors is `(C, D)`-bimodule linear. -/
@[expose, instance_reducible]
def comp (F : M ⥤ N) (G : N ⥤ P) [Functor.BimoduleLinear F C D] [Functor.BimoduleLinear G C D] :
    Functor.BimoduleLinear (F ⋙ G) C D where
  toLeftLinear := Functor.LeftLinear.comp F G
  toRightLinear := Functor.RightLinear.comp F G
  middleAssoc_compat c m d := by
    change (LaxLeftLinear.μₗ G c (F.obj m) ≫ G.map (LaxLeftLinear.μₗ F c m)) ⊵ᵣ d ≫
        (LaxRightLinear.μᵣ G (F.obj (c ⊙ₗ m)) d ≫ G.map (LaxRightLinear.μᵣ F (c ⊙ₗ m) d)) ≫
        G.map (F.map (MonoidalBimodule.middleAssoc c m d).hom) =
      (MonoidalBimodule.middleAssoc c (G.obj (F.obj m)) d).hom ≫
        c ⊴ₗ (LaxRightLinear.μᵣ G (F.obj m) d ≫ G.map (LaxRightLinear.μᵣ F m d)) ≫
        (LaxLeftLinear.μₗ G c (F.obj (m ⊙ᵣ d)) ≫ G.map (LaxLeftLinear.μₗ F c (m ⊙ᵣ d)))
    rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc,
      LaxRightLinear.μᵣ_naturality_left_assoc G (LaxLeftLinear.μₗ F c m) d,
      ← G.map_comp, ← G.map_comp, ← Category.assoc,
      Functor.BimoduleLinear.middleAssoc_compat F c m d,
      G.map_comp, G.map_comp, Category.assoc,
      Functor.BimoduleLinear.middleAssoc_compat_assoc G c (F.obj m) d,
      ← LaxLeftLinear.μₗ_naturality_right_assoc G c (LaxRightLinear.μᵣ F m d),
      MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]

/-- The underlying left-linear structure of `BimoduleLinear.comp` is `LeftLinear.comp`. -/
@[simp]
theorem comp_toLeftLinear (F : M ⥤ N) (G : N ⥤ P)
    [Functor.BimoduleLinear F C D] [Functor.BimoduleLinear G C D] :
    (comp (C := C) (D := D) F G).toLeftLinear = Functor.LeftLinear.comp F G := rfl

/-- The underlying right-linear structure of `BimoduleLinear.comp` is `RightLinear.comp`. -/
@[simp]
theorem comp_toRightLinear (F : M ⥤ N) (G : N ⥤ P)
    [Functor.BimoduleLinear F C D] [Functor.BimoduleLinear G C D] :
    (comp (C := C) (D := D) F G).toRightLinear = Functor.RightLinear.comp F G := rfl

end Functor.BimoduleLinear

/-- A natural transformation `τ : F₁ ⟶ F₂` between bimodule functors is `(C, D)`-bimodule linear
if it is both left `C`-linear and right `D`-linear. -/
class NatTrans.IsBimoduleLinear {M : Type u₃} {N : Type*} [Category.{v₃} M] [Category* N]
    {F₁ F₂ : M ⥤ N} (τ : F₁ ⟶ F₂) (C : Type u₁) (D : Type u₂)
    [Category.{v₁} C] [Category.{v₂} D] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction C N] [MonoidalRightAction D N]
    [Functor.LaxLeftLinear F₁ C] [Functor.LaxLeftLinear F₂ C]
    [Functor.LaxRightLinear F₁ D] [Functor.LaxRightLinear F₂ D] : Prop extends
    NatTrans.IsLeftLinear τ C, NatTrans.IsRightLinear τ D

namespace NatTrans.IsBimoduleLinear

open _root_.CategoryTheory.NatTrans (IsLeftLinear)

variable {C : Type u₁} {D : Type u₂} {M : Type u₃} {N : Type*}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} M] [Category* N]
  [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N]

/-- Characterization of `IsBimoduleLinear` as simultaneous left and right linearity. -/
theorem iff {F₁ F₂ : M ⥤ N}
    [Functor.LaxLeftLinear F₁ C] [Functor.LaxLeftLinear F₂ C]
    [Functor.LaxRightLinear F₁ D] [Functor.LaxRightLinear F₂ D] (τ : F₁ ⟶ F₂) :
    IsBimoduleLinear τ C D ↔ IsLeftLinear τ C ∧ IsRightLinear τ D :=
  ⟨fun h => ⟨h.toIsLeftLinear, h.toIsRightLinear⟩,
   fun ⟨h₁, h₂⟩ => { toIsLeftLinear := h₁, toIsRightLinear := h₂ }⟩

/-- The identity natural transformation is bimodule linear. -/
instance id {F₁ : M ⥤ N} [Functor.LaxLeftLinear F₁ C] [Functor.LaxRightLinear F₁ D] :
    IsBimoduleLinear (𝟙 F₁) C D where

/-- The vertical composite of bimodule linear natural transformations is bimodule linear. -/
instance comp {F₁ F₂ F₃ : M ⥤ N}
    [Functor.LaxLeftLinear F₁ C] [Functor.LaxLeftLinear F₂ C] [Functor.LaxLeftLinear F₃ C]
    [Functor.LaxRightLinear F₁ D] [Functor.LaxRightLinear F₂ D] [Functor.LaxRightLinear F₃ D]
    (τ : F₁ ⟶ F₂) (τ' : F₂ ⟶ F₃) [IsBimoduleLinear τ C D] [IsBimoduleLinear τ' C D] :
    IsBimoduleLinear (τ ≫ τ') C D where

/-- The inverse of a bimodule linear natural isomorphism is bimodule linear. -/
instance of_iso_inv {F₁ F₂ : M ⥤ N}
    [Functor.LaxLeftLinear F₁ C] [Functor.LaxLeftLinear F₂ C]
    [Functor.LaxRightLinear F₁ D] [Functor.LaxRightLinear F₂ D]
    (e : F₁ ≅ F₂) [IsBimoduleLinear e.hom C D] :
    IsBimoduleLinear e.inv C D where

end NatTrans.IsBimoduleLinear

/-- The category `Fun_{C|D}(M, N)` of `(C, D)`-bimodule functors from `M` to `N` and
`(C, D)`-bimodule linear natural transformations. -/
structure BimoduleFunCat (C : Type u₁) (D : Type u₂) (M : Type u₃) (N : Type*)
    [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} M] [Category* N]
    [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction C N] [MonoidalRightAction D N]
    [MonoidalBimodule C D M] [MonoidalBimodule C D N] where
  /-- The underlying functor `M ⥤ N`. -/
  functor : M ⥤ N
  /-- The `(C, D)`-bimodule linear structure on `functor`. -/
  [bimoduleLinear : Functor.BimoduleLinear functor C D]

namespace BimoduleFunCat

attribute [instance] BimoduleFunCat.bimoduleLinear

variable {C : Type u₁} {D : Type u₂} {M : Type u₃} {N : Type*}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} M] [Category* N]
  [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N]
  [MonoidalBimodule C D M] [MonoidalBimodule C D N]

/-- Morphisms in `BimoduleFunCat C D M N`: `(C, D)`-bimodule linear natural transformations. -/
@[ext]
structure Hom (F G : BimoduleFunCat C D M N) where
  /-- The underlying natural transformation. -/
  hom : F.functor ⟶ G.functor
  /-- Proof that `hom` is `(C, D)`-bimodule linear. -/
  [isBimoduleLinear : NatTrans.IsBimoduleLinear hom C D]

attribute [instance] Hom.isBimoduleLinear

/-- Category structure on `BimoduleFunCat C D M N`. -/
instance instCategory : Category (BimoduleFunCat C D M N) where
  Hom F G := Hom F G
  id F := ⟨𝟙 F.functor⟩
  comp f g := ⟨f.hom ≫ g.hom⟩

/-- The underlying natural transformation of an identity morphism in `BimoduleFunCat`. -/
@[simp]
theorem id_hom (F : BimoduleFunCat C D M N) : (𝟙 F : F ⟶ F).hom = 𝟙 F.functor := rfl

/-- The underlying natural transformation of a composition in `BimoduleFunCat`. -/
@[simp]
theorem comp_hom {F G H : BimoduleFunCat C D M N} (f : F ⟶ G) (g : G ⟶ H) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

variable (C D M) in
/-- The identity `(C, D)`-bimodule functor on `M`. -/
@[expose]
def idObj : BimoduleFunCat C D M M where
  functor := 𝟭 M
  bimoduleLinear := Functor.BimoduleLinear.id C D M

/-- The underlying functor of `BimoduleFunCat.idObj` is `𝟭 M`. -/
@[simp]
theorem idObj_functor : (idObj C D M).functor = 𝟭 M := rfl

/-- Composition of `(C, D)`-bimodule functors as an object of `BimoduleFunCat`. -/
@[expose]
def compObj {P : Type*} [Category* P] [MonoidalLeftAction C P]
    [MonoidalRightAction D P] [MonoidalBimodule C D P]
    (F : BimoduleFunCat C D M N) (G : BimoduleFunCat C D N P) :
    BimoduleFunCat C D M P where
  functor := F.functor ⋙ G.functor
  bimoduleLinear := Functor.BimoduleLinear.comp F.functor G.functor

/-- The underlying functor of `BimoduleFunCat.compObj F G` is `F.functor ⋙ G.functor`. -/
@[simp]
theorem compObj_functor {P : Type*} [Category* P] [MonoidalLeftAction C P]
    [MonoidalRightAction D P] [MonoidalBimodule C D P]
    (F : BimoduleFunCat C D M N) (G : BimoduleFunCat C D N P) :
    (compObj F G).functor = F.functor ⋙ G.functor := rfl

variable (C D M N) in
/-- The forgetful functor from `BimoduleFunCat C D M N` to `M ⥤ N`. -/
@[expose]
def forget : BimoduleFunCat C D M N ⥤ (M ⥤ N) where
  obj F := F.functor
  map f := f.hom

/-- Object action of `BimoduleFunCat.forget`. -/
@[simp]
theorem forget_obj (F : BimoduleFunCat C D M N) : (forget C D M N).obj F = F.functor := rfl

/-- Morphism action of `BimoduleFunCat.forget`. -/
@[simp]
theorem forget_map {F G : BimoduleFunCat C D M N} (f : F ⟶ G) :
    (forget C D M N).map f = f.hom := rfl

/-- The forgetful functor from `BimoduleFunCat C D M N` to `M ⥤ N` is faithful. -/
instance instFaithfulForget : (forget C D M N).Faithful where
  map_injective h := Hom.ext h

variable (C D M N) in
/-- The forgetful functor from `BimoduleFunCat C D M N` to the canonical left-module functor
category `LeftLinearFunctor C M N`. -/
@[expose]
def toLeftLinearFunctor : BimoduleFunCat C D M N ⥤ LeftLinearFunctor C M N where
  obj F := { toFunctor := F.functor }
  map f := { hom := f.hom }

/-- Object action of `BimoduleFunCat.toLeftLinearFunctor`. -/
@[simp]
theorem toLeftLinearFunctor_obj_toFunctor (F : BimoduleFunCat C D M N) :
    ((toLeftLinearFunctor C D M N).obj F).toFunctor = F.functor := rfl

/-- Morphism action of `BimoduleFunCat.toLeftLinearFunctor`. -/
@[simp]
theorem toLeftLinearFunctor_map_hom {F G : BimoduleFunCat C D M N} (f : F ⟶ G) :
    ((toLeftLinearFunctor C D M N).map f).hom = f.hom := rfl

end BimoduleFunCat

end PaperLib.CategoryTheory
