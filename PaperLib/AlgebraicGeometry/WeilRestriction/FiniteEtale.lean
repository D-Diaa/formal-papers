/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Functor
public import TauCeti.AlgebraicGeometry.FiniteEtale.Splitting

import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.RingTheory.Etale.Field

/-!
# Weil Restriction of Presheaves, Schemes, and Relative Cartier Divisors

Let `p : S' ⟶ S` be a morphism of schemes. The *Weil restriction* of a presheaf
`F : (Over S')ᵒᵖ ⥤ C` along `p` is the presheaf `presheafWeilRestriction p F : (Over S)ᵒᵖ ⥤ C`
obtained by precomposition with the base-change functor `(Over.pullback p).op`. When `F` is the
functor of points `yoneda.obj X'` of an `S'`-scheme `X'`, representability of
`weilRestrictionSchemeFunctor p X'` by an `S`-scheme `X` (expressed via a natural isomorphism
`yoneda.obj X ≅ weilRestrictionSchemeFunctor p X'`) encodes Grothendieck's Weil restriction
`Res_{S'/S}(X')`.

This file develops the core functorial theory, surjectivity along finite étale covers, Weil
restriction of relative effective Cartier divisors, and concrete split-cover witnesses (see
`PaperLib.AlgebraicGeometry.WeilRestriction.Picard` for the relative Picard fppf sheaf and
fppf Abel map):

1. **Functoriality and compatibilities**: natural functoriality `weilRestrictionMapOfIso` on
   represented Weil restrictions (`weilRestrictionMapOfIso_id`, `weilRestrictionMapOfIso_comp`,
   `weilRestrictionIsoOfIso`), identification of `Res_{S'/S}(S')` with `S`
   (`weilRestrictionSchemeFunctorTerminalIso`), commutation with arbitrary base change
   (`presheafWeilRestrictionBaseChangeIso`, `weilRestrictionBaseChangeIsoOfIso`), and
   fiber products (`weilRestrictionPullbackIsoOfIso`).
2. **Surjectivity under finite étale base morphisms**: if `p : S' ⟶ S` is finite étale and
   `f' : X' ⟶ Y'` is a surjective morphism of `S'`-schemes whose Weil restrictions exist, then
   `Res_{S'/S}(f')` is surjective (`surjective_weilRestrictionMap_of_isFinite_etale`), and in
   particular if `X' ⟶ S'` is surjective then `Res_{S'/S}(X') ⟶ S` is surjective
   (`surjective_hom_of_weilRestriction_isFinite_etale`).
3. **Weil restriction of relative effective Cartier divisors**: if `π' : X ⟶ S'` is any morphism
   and `η : S' ⟶ S` is flat, formally unramified, and locally of finite type (in particular étale),
   then `Div_{X/S}` is naturally isomorphic to `Res_{S'/S}(Div_{X/S'})`
   (`relativeEffectiveCartierWeilRestrictionIso`).
4. **Non-vacuity witnesses**: for any field `k` and any `Spec k`-scheme `X₀`, the binary product
   `X₀ ×_{Spec k} X₀` represents the Weil restriction of the pullback of `X₀` along the split
   degree-two finite étale cover `Spec (Fin 2 → k) ⟶ Spec k` (`weilRestrictionSplitFinTwoIso`),
   yielding a concrete nontrivial witness for `surjective_weilRestrictionMap_of_isFinite_etale`.

## Main declarations

* `AlgebraicGeometry.presheafWeilRestriction`: Weil restriction `(Over.pullback p).op ⋙ F` of a
  presheaf along a scheme morphism `p : S' ⟶ S`.
* `AlgebraicGeometry.presheafWeilRestrictionMap`: functoriality of `presheafWeilRestriction` on
  natural transformations.
* `AlgebraicGeometry.weilRestrictionSchemeFunctor`: Weil restriction functor of points
  `T ↦ Hom_{S'}(T ×_S S', X')` of an `S'`-scheme `X'`.
* `AlgebraicGeometry.weilRestrictionMapOfIso`: induced morphism `X ⟶ Y` in `Over S` between
  representing schemes of Weil restrictions.
* `AlgebraicGeometry.weilRestrictionSchemeFunctorTerminalIso`: canonical identification
  `Res_{S'/S}(S') ≅ S`.
* `AlgebraicGeometry.presheafWeilRestrictionBaseChangeIso` and
  `AlgebraicGeometry.weilRestrictionBaseChangeIsoOfIso`: Weil restriction commutes with base change.
* `AlgebraicGeometry.weilRestrictionPullbackIsoOfIso`: Weil restriction commutes with
  fiber products.
* `AlgebraicGeometry.surjective_weilRestrictionMap_of_isFinite_etale` and
  `AlgebraicGeometry.surjective_hom_of_weilRestriction_isFinite_etale`: Weil restriction along a
  finite étale morphism preserves surjectivity.
* `AlgebraicGeometry.flat_of_comp_of_formallyUnramified`: if `g ≫ f` is flat and `f` is formally
  unramified and locally of finite type, then `g` is flat.
* `AlgebraicGeometry.relativeEffectiveCartierWeilRestrictionIso`: natural isomorphism
  `Div_{X/S} ≅ Res_{S'/S}(Div_{X/S'})`.
* `AlgebraicGeometry.weilRestrictionSplitFinTwoIso` and
  `AlgebraicGeometry.surjective_weilRestrictionMap_splitFinTwo_witness`: concrete non-vacuity
  witnesses for the split degree-two cover `Spec (Fin 2 → k) ⟶ Spec k`.
-/

public section

open CategoryTheory Limits Opposite
open scoped TensorProduct

universe u v w

namespace AlgebraicGeometry

noncomputable section

/-! ### Section 1: Weil restriction of presheaves and schemes -/

section Presheaf

variable {S S' : Scheme.{u}} {C : Type w} [Category.{v} C]

/-- The **Weil restriction** of a presheaf `F : (Over S')ᵒᵖ ⥤ C` along a morphism of schemes
`p : S' ⟶ S`, defined by precomposition with the base-change functor `(Over.pullback p).op`. -/
@[expose, implicit_reducible]
def presheafWeilRestriction (p : S' ⟶ S) (F : (Over S')ᵒᵖ ⥤ C) : (Over S)ᵒᵖ ⥤ C :=
  (Over.pullback p).op ⋙ F

lemma presheafWeilRestriction_def (p : S' ⟶ S) (F : (Over S')ᵒᵖ ⥤ C) :
    presheafWeilRestriction p F = (Over.pullback p).op ⋙ F :=
  rfl

@[simp, grind =]
lemma presheafWeilRestriction_obj (p : S' ⟶ S) (F : (Over S')ᵒᵖ ⥤ C) (T : (Over S)ᵒᵖ) :
    (presheafWeilRestriction p F).obj T = F.obj (op ((Over.pullback p).obj T.unop)) :=
  rfl

@[simp, grind =]
lemma presheafWeilRestriction_map (p : S' ⟶ S) (F : (Over S')ᵒᵖ ⥤ C)
    {T₁ T₂ : (Over S)ᵒᵖ} (φ : T₁ ⟶ T₂) :
    (presheafWeilRestriction p F).map φ = F.map ((Over.pullback p).map φ.unop).op :=
  rfl

/-- Functoriality of `presheafWeilRestriction p` on natural transformations of presheaves. -/
@[expose]
def presheafWeilRestrictionMap (p : S' ⟶ S) {F G : (Over S')ᵒᵖ ⥤ C} (α : F ⟶ G) :
    presheafWeilRestriction p F ⟶ presheafWeilRestriction p G :=
  Functor.whiskerLeft (Over.pullback p).op α

lemma presheafWeilRestrictionMap_def (p : S' ⟶ S) {F G : (Over S')ᵒᵖ ⥤ C} (α : F ⟶ G) :
    presheafWeilRestrictionMap p α = Functor.whiskerLeft (Over.pullback p).op α :=
  rfl

@[simp, grind =]
lemma presheafWeilRestrictionMap_app (p : S' ⟶ S) {F G : (Over S')ᵒᵖ ⥤ C} (α : F ⟶ G)
    (T : (Over S)ᵒᵖ) :
    (presheafWeilRestrictionMap p α).app T = α.app (op ((Over.pullback p).obj T.unop)) :=
  rfl

@[simp]
lemma presheafWeilRestrictionMap_id (p : S' ⟶ S) (F : (Over S')ᵒᵖ ⥤ C) :
    presheafWeilRestrictionMap p (𝟙 F) = 𝟙 (presheafWeilRestriction p F) :=
  Functor.whiskerLeft_id (Over.pullback p).op

@[simp]
lemma presheafWeilRestrictionMap_comp (p : S' ⟶ S) {F G H : (Over S')ᵒᵖ ⥤ C}
    (α : F ⟶ G) (β : G ⟶ H) :
    presheafWeilRestrictionMap p (α ≫ β) =
      presheafWeilRestrictionMap p α ≫ presheafWeilRestrictionMap p β :=
  Functor.whiskerLeft_comp _ _ _

/-- An isomorphism of presheaves over `S'` induces an isomorphism of their Weil restrictions
along `p : S' ⟶ S`. -/
@[expose]
def presheafWeilRestrictionIso (p : S' ⟶ S) {F G : (Over S')ᵒᵖ ⥤ C} (e : F ≅ G) :
    presheafWeilRestriction p F ≅ presheafWeilRestriction p G :=
  Functor.isoWhiskerLeft (Over.pullback p).op e

@[simp]
lemma weilRestrictionPresheafIso_hom (p : S' ⟶ S) {F G : (Over S')ᵒᵖ ⥤ C} (e : F ≅ G) :
    (presheafWeilRestrictionIso p e).hom = presheafWeilRestrictionMap p e.hom :=
  rfl

@[simp]
lemma weilRestrictionPresheafIso_inv (p : S' ⟶ S) {F G : (Over S')ᵒᵖ ⥤ C} (e : F ≅ G) :
    (presheafWeilRestrictionIso p e).inv = presheafWeilRestrictionMap p e.inv :=
  rfl

/-- The **Weil restriction functor of points** of an `S'`-scheme `X'` along `p : S' ⟶ S`,
sending an `S`-scheme `T` to `Hom_{S'}(T ×_S S', X')`. -/
@[expose, implicit_reducible]
def weilRestrictionSchemeFunctor (p : S' ⟶ S) (X' : Over S') : (Over S)ᵒᵖ ⥤ Type u :=
  presheafWeilRestriction p (yoneda.obj X')

lemma weilRestrictionSchemeFunctor_def (p : S' ⟶ S) (X' : Over S') :
    weilRestrictionSchemeFunctor p X' = presheafWeilRestriction p (yoneda.obj X') :=
  rfl

@[simp, grind =]
lemma weilRestrictionSchemeFunctor_obj (p : S' ⟶ S) (X' : Over S') (T : (Over S)ᵒᵖ) :
    (weilRestrictionSchemeFunctor p X').obj T = ((Over.pullback p).obj T.unop ⟶ X') :=
  rfl

lemma weilRestrictionSchemeFunctor_map (p : S' ⟶ S) (X' : Over S')
    {T₁ T₂ : (Over S)ᵒᵖ} (φ : T₁ ⟶ T₂) (f : (Over.pullback p).obj T₁.unop ⟶ X') :
    (weilRestrictionSchemeFunctor p X').map φ f = (Over.pullback p).map φ.unop ≫ f :=
  rfl

/-- Given a morphism `f' : X' ⟶ Y'` of `S'`-schemes and schemes `X`, `Y` over `S` representing
the Weil restrictions of `X'` and `Y'` along `p : S' ⟶ S`, `weilRestrictionMapOfIso eX eY f'` is the
unique morphism `X ⟶ Y` over `S` corresponding by Yoneda to postcomposition with `f'`. -/
@[expose]
def weilRestrictionMapOfIso {p : S' ⟶ S} {X' Y' : Over S'} {X Y : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X')
    (eY : yoneda.obj Y ≅ weilRestrictionSchemeFunctor p Y')
    (f' : X' ⟶ Y') : X ⟶ Y :=
  yoneda.preimage (eX.hom ≫ presheafWeilRestrictionMap p (yoneda.map f') ≫ eY.inv)

lemma weilRestrictionMapOfIso_def {p : S' ⟶ S} {X' Y' : Over S'} {X Y : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X')
    (eY : yoneda.obj Y ≅ weilRestrictionSchemeFunctor p Y')
    (f' : X' ⟶ Y') :
    weilRestrictionMapOfIso eX eY f' =
      yoneda.preimage (eX.hom ≫ presheafWeilRestrictionMap p (yoneda.map f') ≫ eY.inv) :=
  rfl

@[simp]
lemma yoneda_map_weilRestrictionMapOfIso {p : S' ⟶ S} {X' Y' : Over S'} {X Y : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X')
    (eY : yoneda.obj Y ≅ weilRestrictionSchemeFunctor p Y')
    (f' : X' ⟶ Y') :
    yoneda.map (weilRestrictionMapOfIso eX eY f') =
      eX.hom ≫ presheafWeilRestrictionMap p (yoneda.map f') ≫ eY.inv :=
  yoneda.map_preimage _

/-- On `T`-valued points, `weilRestrictionMapOfIso eX eY f'` corresponds under `eX` and `eY` to
postcomposition with `f'`. -/
lemma weilRestrictionMapOfIso_comp_app {p : S' ⟶ S} {X' Y' : Over S'} {X Y : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X')
    (eY : yoneda.obj Y ≅ weilRestrictionSchemeFunctor p Y')
    (f' : X' ⟶ Y') {T : Over S} (t : T ⟶ X) :
    eY.hom.app (op T) (t ≫ weilRestrictionMapOfIso eX eY f') = eX.hom.app (op T) t ≫ f' := by
  have h : yoneda.map (weilRestrictionMapOfIso eX eY f') ≫ eY.hom =
      eX.hom ≫ presheafWeilRestrictionMap p (yoneda.map f') := by
    rw [yoneda_map_weilRestrictionMapOfIso, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op T)) t

@[simp]
lemma weilRestrictionMapOfIso_id {p : S' ⟶ S} {X' : Over S'} {X : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X') :
    weilRestrictionMapOfIso eX eX (𝟙 X') = 𝟙 X := by
  apply yoneda.map_injective
  rw [yoneda_map_weilRestrictionMapOfIso, yoneda.map_id, yoneda.map_id,
    presheafWeilRestrictionMap_id]
  change eX.hom ≫ 𝟙 _ ≫ eX.inv = _
  rw [Category.id_comp, eX.hom_inv_id]

lemma weilRestrictionMapOfIso_comp {p : S' ⟶ S} {X' Y' Z' : Over S'} {X Y Z : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X')
    (eY : yoneda.obj Y ≅ weilRestrictionSchemeFunctor p Y')
    (eZ : yoneda.obj Z ≅ weilRestrictionSchemeFunctor p Z')
    (f' : X' ⟶ Y') (g' : Y' ⟶ Z') :
    weilRestrictionMapOfIso eX eZ (f' ≫ g') =
      weilRestrictionMapOfIso eX eY f' ≫ weilRestrictionMapOfIso eY eZ g' := by
  apply yoneda.map_injective
  simp [yoneda_map_weilRestrictionMapOfIso]

/-- An isomorphism of `S'`-schemes induces an isomorphism of their Weil restrictions over `S`. -/
@[expose]
def weilRestrictionIsoOfIso {p : S' ⟶ S} {X' Y' : Over S'} {X Y : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X')
    (eY : yoneda.obj Y ≅ weilRestrictionSchemeFunctor p Y')
    (i' : X' ≅ Y') : X ≅ Y where
  hom := weilRestrictionMapOfIso eX eY i'.hom
  inv := weilRestrictionMapOfIso eY eX i'.inv
  hom_inv_id := by rw [← weilRestrictionMapOfIso_comp, Iso.hom_inv_id, weilRestrictionMapOfIso_id]
  inv_hom_id := by rw [← weilRestrictionMapOfIso_comp, Iso.inv_hom_id, weilRestrictionMapOfIso_id]

@[simp]
lemma weilRestrictionIsoOfIso_hom {p : S' ⟶ S} {X' Y' : Over S'} {X Y : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X')
    (eY : yoneda.obj Y ≅ weilRestrictionSchemeFunctor p Y')
    (i' : X' ≅ Y') :
    (weilRestrictionIsoOfIso eX eY i').hom = weilRestrictionMapOfIso eX eY i'.hom :=
  rfl

@[simp]
lemma weilRestrictionIsoOfIso_inv {p : S' ⟶ S} {X' Y' : Over S'} {X Y : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X')
    (eY : yoneda.obj Y ≅ weilRestrictionSchemeFunctor p Y')
    (i' : X' ≅ Y') :
    (weilRestrictionIsoOfIso eX eY i').inv = weilRestrictionMapOfIso eY eX i'.inv :=
  rfl

/-- The base scheme `S` (viewed as `Over.mk (𝟙 S)`) represents the Weil restriction of `S'`
(viewed as `Over.mk (𝟙 S')`) along any morphism `p : S' ⟶ S`. -/
def weilRestrictionSchemeFunctorTerminalIso (p : S' ⟶ S) :
    yoneda.obj (Over.mk (𝟙 S)) ≅ weilRestrictionSchemeFunctor p (Over.mk (𝟙 S')) :=
  NatIso.ofComponents
    (fun T ↦
      { hom := TypeCat.ofHom fun _ ↦ Over.homMk ((Over.pullback p).obj T.unop).hom (by simp)
        inv := TypeCat.ofHom fun _ ↦ Over.homMk T.unop.hom (by simp)
        hom_inv_id := by
          ext f
          apply Over.OverMorphism.ext
          change T.unop.hom = f.left
          simpa using (Over.w f).symm
        inv_hom_id := by
          ext f
          apply Over.OverMorphism.ext
          change ((Over.pullback p).obj T.unop).hom = f.left
          simpa using (Over.w f).symm })
    (fun φ ↦ by
      ext f
      apply Over.OverMorphism.ext
      change ((Over.pullback p).obj _).hom = ((Over.pullback p).map φ.unop).left ≫
        ((Over.pullback p).obj _).hom
      simp)

/-- The canonical morphism `X ⟶ Over.mk (𝟙 S)` representing the structure map `X.hom` coincides
with `weilRestrictionMapOfIso` applied to the structure map of `X'` over `S'`. -/
lemma weilRestrictionMapOfIso_to_terminal {p : S' ⟶ S} {X' : Over S'} {X : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X') :
    weilRestrictionMapOfIso eX (weilRestrictionSchemeFunctorTerminalIso p)
      (Over.homMk X'.hom (by simp) : X' ⟶ Over.mk (𝟙 S')) =
        (Over.homMk X.hom (by simp) : X ⟶ Over.mk (𝟙 S)) := by
  ext
  simpa using Over.w (weilRestrictionMapOfIso eX (weilRestrictionSchemeFunctorTerminalIso p)
    (Over.homMk X'.hom (by simp)))

/-- **Weil restriction of presheaves commutes with base change.** For `p : S' ⟶ S`,
`q : T ⟶ S`, and any presheaf `F : (Over S')ᵒᵖ ⥤ C`, restricting `Res_{S'/S}(F)` to `Over T`
along `Over.map q` is naturally isomorphic to taking the Weil restriction along
`pullback.fst q p : T ×_S S' ⟶ T` of `F` restricted along `pullback.snd q p : T ×_S S' ⟶ S'`. -/
def presheafWeilRestrictionBaseChangeIso (p : S' ⟶ S) {T : Scheme.{u}} (q : T ⟶ S)
    (F : (Over S')ᵒᵖ ⥤ C) :
    (Over.map q).op ⋙ presheafWeilRestriction p F ≅
      presheafWeilRestriction (pullback.fst q p) ((Over.map (pullback.snd q p)).op ⋙ F) :=
  let isoObj (U : Over T) :
      (Over.pullback p).obj ((Over.map q).obj U) ≅
        (Over.map (pullback.snd q p)).obj ((Over.pullback (pullback.fst q p)).obj U) :=
    Over.isoMk (pullbackRightPullbackFstIso q p U.hom).symm (by
      simp [pullbackRightPullbackFstIso_inv_snd_snd])
  NatIso.ofComponents
    (fun U ↦ F.mapIso (isoObj U.unop).op.symm)
    (fun {U₁ U₂} φ ↦ by
      dsimp only [Functor.comp_obj, Functor.comp_map, presheafWeilRestriction_obj,
        presheafWeilRestriction_map, Functor.mapIso_hom, Iso.symm_hom, Functor.op_map]
      rw [← F.map_comp, ← F.map_comp, Iso.op_inv, Iso.op_inv, ← op_comp, ← op_comp]
      congr 2
      ext
      apply pullback.hom_ext
      · simp [isoObj]
      · simp [isoObj])

/-- **Weil restriction of schemes commutes with base change.** If `X` represents `Res_{S'/S}(X')`,
then `X ×_S T` represents `Res_{(T ×_S S')/T}(X' ×_{S'} (T ×_S S'))`. -/
def weilRestrictionBaseChangeIsoOfIso {p : S' ⟶ S} {T : Scheme.{u}} (q : T ⟶ S)
    {X' : Over S'} {X : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X') :
    yoneda.obj ((Over.pullback q).obj X) ≅
      weilRestrictionSchemeFunctor (pullback.fst q p)
        ((Over.pullback (pullback.snd q p)).obj X') :=
  let adjYoneda {A B : Scheme.{u}} (g : A ⟶ B) (Z : Over B) :
      yoneda.obj ((Over.pullback g).obj Z) ≅ (Over.map g).op ⋙ yoneda.obj Z :=
    NatIso.ofComponents
      (fun U ↦ Equiv.toIso ((Over.mapPullbackAdj g).homEquiv U.unop Z).symm)
      (fun {U₁ U₂} φ ↦ by
        ext f
        exact (Over.mapPullbackAdj g).homEquiv_naturality_left_symm φ.unop f)
  adjYoneda q X ≪≫
    Functor.isoWhiskerLeft (Over.map q).op eX ≪≫
    presheafWeilRestrictionBaseChangeIso p q (yoneda.obj X') ≪≫
    presheafWeilRestrictionIso (pullback.fst q p) (adjYoneda (pullback.snd q p) X').symm

lemma weilRestrictionBaseChangeIsoOfIso_hom_app {p : S' ⟶ S} {T : Scheme.{u}} (q : T ⟶ S)
    {X' : Over S'} {X : Over S} (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X')
    (U : (Over T)ᵒᵖ) (w : U.unop ⟶ (Over.pullback q).obj X) :
    (weilRestrictionBaseChangeIsoOfIso q eX).hom.app U w =
      (Over.mapPullbackAdj (pullback.snd q p)).homEquiv
        ((Over.pullback (pullback.fst q p)).obj U.unop) X'
        ((Over.isoMk (pullbackRightPullbackFstIso q p U.unop.hom).symm
            (by simp [pullbackRightPullbackFstIso_inv_snd_snd])).inv ≫
          eX.hom.app (op ((Over.map q).obj U.unop))
            (((Over.mapPullbackAdj q).homEquiv U.unop X).symm w)) := by
  dsimp only [weilRestrictionBaseChangeIsoOfIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, weilRestrictionPresheafIso_hom,
    presheafWeilRestrictionMap_app, presheafWeilRestrictionBaseChangeIso, Iso.symm_hom,
    NatIso.ofComponents_hom_app, Equiv.toIso, ConcreteCategory.comp_apply, TypeCat.ofHom_apply]
  rfl

/-- Component isomorphism for `weilRestrictionPullbackIsoOfIso`. -/
private def weilRestrictionPullbackIsoOfIsoApp {p : S' ⟶ S} {X' Y' Z' : Over S'} {X Y Z : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X')
    (eY : yoneda.obj Y ≅ weilRestrictionSchemeFunctor p Y')
    (eZ : yoneda.obj Z ≅ weilRestrictionSchemeFunctor p Z')
    (f' : X' ⟶ Y') (g' : Z' ⟶ Y') (T : (Over S)ᵒᵖ) :
    (yoneda.obj (pullback (weilRestrictionMapOfIso eX eY f')
      (weilRestrictionMapOfIso eZ eY g'))).obj T ≅
      (weilRestrictionSchemeFunctor p (pullback f' g')).obj T where
  hom := TypeCat.ofHom fun (u : T.unop ⟶ pullback (weilRestrictionMapOfIso eX eY f')
      (weilRestrictionMapOfIso eZ eY g')) ↦
    pullback.lift
      (eX.hom.app T (u ≫ pullback.fst _ _))
      (eZ.hom.app T (u ≫ pullback.snd _ _)) (by
        rw [← weilRestrictionMapOfIso_comp_app eX eY f',
          ← weilRestrictionMapOfIso_comp_app eZ eY g',
          Category.assoc, Category.assoc, pullback.condition])
  inv := TypeCat.ofHom fun (v : (Over.pullback p).obj T.unop ⟶ pullback f' g') ↦
    pullback.lift
      (eX.inv.app T (v ≫ pullback.fst f' g'))
      (eZ.inv.app T (v ≫ pullback.snd f' g')) (by
        have hYeq : eY.hom.app T (eX.inv.app T (v ≫ pullback.fst f' g') ≫
              weilRestrictionMapOfIso eX eY f') =
            eY.hom.app T (eZ.inv.app T (v ≫ pullback.snd f' g') ≫
              weilRestrictionMapOfIso eZ eY g') := by
          rw [weilRestrictionMapOfIso_comp_app eX eY f', weilRestrictionMapOfIso_comp_app eZ eY g']
          have hX : eX.hom.app T (eX.inv.app T (v ≫ pullback.fst f' g')) =
              v ≫ pullback.fst f' g' := by simp
          have hZ : eZ.hom.app T (eZ.inv.app T (v ≫ pullback.snd f' g')) =
              v ≫ pullback.snd f' g' := by simp
          rw [hX, hZ, Category.assoc, Category.assoc, pullback.condition]
        have h1 : eY.inv.app T (eY.hom.app T (eX.inv.app T (v ≫ pullback.fst f' g') ≫
              weilRestrictionMapOfIso eX eY f')) =
            eX.inv.app T (v ≫ pullback.fst f' g') ≫ weilRestrictionMapOfIso eX eY f' :=
          ConcreteCategory.congr_hom (NatTrans.congr_app eY.hom_inv_id T) _
        have h2 : eY.inv.app T (eY.hom.app T (eZ.inv.app T (v ≫ pullback.snd f' g') ≫
              weilRestrictionMapOfIso eZ eY g')) =
            eZ.inv.app T (v ≫ pullback.snd f' g') ≫ weilRestrictionMapOfIso eZ eY g' :=
          ConcreteCategory.congr_hom (NatTrans.congr_app eY.hom_inv_id T) _
        rw [← h1, ← h2, hYeq])
  hom_inv_id := by
    ext (u : T.unop ⟶
      pullback (weilRestrictionMapOfIso eX eY f') (weilRestrictionMapOfIso eZ eY g'))
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    ext (v : (Over.pullback p).obj T.unop ⟶ pullback f' g')
    apply pullback.hom_ext <;> simp

/-- **Weil restriction commutes with fiber products.** Given `f' : X' ⟶ Y'` and `g' : Z' ⟶ Y'`
in `Over S'` whose Weil restrictions are represented by `X`, `Y`, `Z`, the fiber product
`X ×_Y Z` in `Over S` represents the Weil restriction of `X' ×_{Y'} Z'`. -/
def weilRestrictionPullbackIsoOfIso {p : S' ⟶ S} {X' Y' Z' : Over S'} {X Y Z : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X')
    (eY : yoneda.obj Y ≅ weilRestrictionSchemeFunctor p Y')
    (eZ : yoneda.obj Z ≅ weilRestrictionSchemeFunctor p Z')
    (f' : X' ⟶ Y') (g' : Z' ⟶ Y') :
    yoneda.obj (pullback (weilRestrictionMapOfIso eX eY f') (weilRestrictionMapOfIso eZ eY g')) ≅
      weilRestrictionSchemeFunctor p (pullback f' g') :=
  NatIso.ofComponents (weilRestrictionPullbackIsoOfIsoApp eX eY eZ f' g')
    (fun {T₁ T₂} φ ↦ by
      ext (u : T₁.unop ⟶
        pullback (weilRestrictionMapOfIso eX eY f') (weilRestrictionMapOfIso eZ eY g'))
      apply pullback.hom_ext
      · simp only [TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply,
          weilRestrictionPullbackIsoOfIsoApp, TypeCat.ofHom_apply, yoneda_obj_map,
          weilRestrictionSchemeFunctor_map, Category.assoc, pullback.lift_fst]
        have hnat := congrArg (fun k : (yoneda.obj X).obj T₁ ⟶
          (weilRestrictionSchemeFunctor p X').obj T₂ ↦ k (u ≫ pullback.fst _ _))
          (eX.hom.naturality φ)
        exact hnat
      · simp only [TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply,
          weilRestrictionPullbackIsoOfIsoApp, TypeCat.ofHom_apply, yoneda_obj_map,
          weilRestrictionSchemeFunctor_map, Category.assoc, pullback.lift_snd]
        have hnat := congrArg (fun k : (yoneda.obj Z).obj T₁ ⟶
          (weilRestrictionSchemeFunctor p Z').obj T₂ ↦ k (u ≫ pullback.snd _ _))
          (eZ.hom.naturality φ)
        exact hnat)

end Presheaf

/-! ### Section 2: Surjectivity of Weil restriction along finite étale morphisms -/

section Surjectivity

/-- The tensor product of two nonzero commutative algebras over a field `K` is nontrivial. -/
private lemma nontrivial_tensorProduct_of_field (K A B : Type u) [Field K] [CommRing A]
    [CommRing B] [Nontrivial A] [Nontrivial B] [Algebra K A] [Algebra K B] :
    Nontrivial (A ⊗[K] B) := by
  obtain ⟨rA, hrA⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K A)
    (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap K A)))
  obtain ⟨rB, hrB⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K B)
    (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap K B)))
  let Φ : A ⊗[K] B →ₗ[K] K :=
    TensorProduct.lift ((LinearMap.mul K K).comp rA |>.flip.comp rB |>.flip)
  refine ⟨⟨1 ⊗ₜ[K] 1, 0, fun h ↦ ?_⟩⟩
  have h1 : Φ (1 ⊗ₜ[K] 1) = 0 := by rw [h, map_zero]
  have hA1 : rA 1 = 1 := by
    have := LinearMap.congr_fun hrA (1 : K)
    simpa using this
  have hB1 : rB 1 = 1 := by
    have := LinearMap.congr_fun hrB (1 : K)
    simpa using this
  have hval : Φ (1 ⊗ₜ[K] 1) = 1 := by
    simp [Φ, hA1, hB1]
  exact one_ne_zero (hval.symm.trans h1)

/-- Given a surjective morphism `f' : X' ⟶ Y'` of schemes and a finite family of field-valued
points `y : Fin n → (Spec L ⟶ Y')`, there exists a field extension `Ω / L` over which every
`y i` lifts along `f'` to a morphism `Spec Ω ⟶ X'`. -/
private theorem exists_common_field_extension_lift {X' Y' : Scheme.{u}} (f' : X' ⟶ Y')
    [Surjective f'] (L : Type u) [Field L] (n : ℕ) (y : Fin n → (Spec (.of L) ⟶ Y')) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra L Ω) (x : Fin n → (Spec (.of Ω) ⟶ X')),
      ∀ i, x i ≫ f' = Spec.algebraMap L Ω ≫ y i := by
  induction n with
  | zero =>
    exact ⟨L, inferInstance, Algebra.id L, Fin.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨Ω₀, _, _, x₀, hx₀⟩ := ih (fun i : Fin n ↦ y i.castSucc)
    let z : Spec (.of Ω₀) ⟶ Y' := Spec.algebraMap L Ω₀ ≫ y (Fin.last n)
    let q : Y' := z (IsLocalRing.closedPoint Ω₀)
    obtain ⟨w, hw⟩ := f'.surjective q
    -- Factor `z` through `Y'.fromSpecResidueField q`.
    let φq : Y'.residueField q ⟶ CommRingCat.of Ω₀ :=
      Y'.descResidueField (Scheme.stalkClosedPointTo z)
    have hz : Spec.map φq ≫ Y'.fromSpecResidueField q = z :=
      Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω₀ Y' z
    let ψw : Y'.residueField q ⟶ X'.residueField w :=
      (Y'.residueFieldCongr hw.symm).hom ≫ f'.residueFieldMap w
    have hψw : Spec.map ψw ≫ Y'.fromSpecResidueField q = X'.fromSpecResidueField w ≫ f' := by
      rw [Spec.map_comp_assoc, Scheme.residueFieldCongr_fromSpecResidueField,
        Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    -- Form a field `Ω` receiving compatible homomorphisms from `Ω₀` and `κ(w)` over `κ(q)`.
    let _ : Algebra (Y'.residueField q) Ω₀ := φq.hom.toAlgebra
    let _ : Algebra (Y'.residueField q) (X'.residueField w) := ψw.hom.toAlgebra
    have hnt : Nontrivial (Ω₀ ⊗[Y'.residueField q] X'.residueField w) :=
      nontrivial_tensorProduct_of_field (Y'.residueField q) Ω₀ (X'.residueField w)
    obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (Ω₀ ⊗[Y'.residueField q] X'.residueField w)
    let Ω : Type u := (Ω₀ ⊗[Y'.residueField q] X'.residueField w) ⧸ 𝔪
    let _ : Field Ω := Ideal.Quotient.field 𝔪
    let qmk : Ω₀ ⊗[Y'.residueField q] X'.residueField w →+* Ω := Ideal.Quotient.mk 𝔪
    let iΩ₀ : Ω₀ →+* Ω := qmk.comp Algebra.TensorProduct.includeLeftRingHom
    let iκw : X'.residueField w →+* Ω := qmk.comp Algebra.TensorProduct.includeRight.toRingHom
    let _ : Algebra Ω₀ Ω := iΩ₀.toAlgebra
    let _ : Algebra L Ω := (iΩ₀.comp (algebraMap L Ω₀)).toAlgebra
    have hspecL : Spec.algebraMap L Ω = Spec.algebraMap Ω₀ Ω ≫ Spec.algebraMap L Ω₀ := by
      rw [Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
      rfl
    have hcomm : φq ≫ CommRingCat.ofHom iΩ₀ = ψw ≫ CommRingCat.ofHom iκw := by
      ext r
      change qmk (algebraMap (Y'.residueField q) Ω₀ r ⊗ₜ[Y'.residueField q] 1) =
        qmk (1 ⊗ₜ[Y'.residueField q] algebraMap (Y'.residueField q) (X'.residueField w) r)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    let xlast : Spec (.of Ω) ⟶ X' :=
      Spec.map (CommRingCat.ofHom iκw) ≫ X'.fromSpecResidueField w
    refine ⟨Ω, inferInstance, inferInstance, Fin.snoc (fun i ↦ Spec.algebraMap Ω₀ Ω ≫ x₀ i) xlast,
      fun i ↦ ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last]
      calc
        xlast ≫ f'
            = Spec.map (CommRingCat.ofHom iκw) ≫ X'.fromSpecResidueField w ≫ f' :=
              Category.assoc _ _ _
        _ = Spec.map (CommRingCat.ofHom iκw) ≫ Spec.map ψw ≫ Y'.fromSpecResidueField q := by
              rw [← hψw]
        _ = Spec.map (ψw ≫ CommRingCat.ofHom iκw) ≫ Y'.fromSpecResidueField q :=
              (Spec.map_comp_assoc ψw (CommRingCat.ofHom iκw) _).symm
        _ = Spec.map (φq ≫ CommRingCat.ofHom iΩ₀) ≫ Y'.fromSpecResidueField q := by
              rw [hcomm]
        _ = Spec.map (CommRingCat.ofHom iΩ₀) ≫ Spec.map φq ≫ Y'.fromSpecResidueField q :=
              Spec.map_comp_assoc φq (CommRingCat.ofHom iΩ₀) _
        _ = Spec.algebraMap Ω₀ Ω ≫ z := by rw [hz]
        _ = Spec.algebraMap L Ω ≫ y (Fin.last n) := by rw [hspecL, Category.assoc]
    · intro j
      simp only [Fin.snoc_castSucc, Category.assoc, hx₀ j, hspecL]

/-- Assemble `n` morphisms `Spec Ω ⟶ X'` into a single morphism `Spec (Fin n → Ω) ⟶ X'`. -/
private def assembleSpecPi {Ω : Type u} [CommRing Ω] {X' : Scheme.{u}} (n : ℕ)
    (x : Fin n → (Spec (.of Ω) ⟶ X')) : Spec (.of (Fin n → Ω)) ⟶ X' :=
  let eUlift : (Fin n → Ω) ≃+* (ULift.{u} (Fin n) → Ω) :=
    RingEquiv.piCongrLeft (fun _ ↦ Ω) Equiv.ulift.symm
  Spec.map eUlift.symm.toCommRingCatIso.hom ≫
    inv (sigmaSpec (fun _ : ULift.{u} (Fin n) ↦ CommRingCat.of Ω)) ≫
    Sigma.desc (fun i ↦ x i.down)

private lemma eval_comp_assembleSpecPi {Ω : Type u} [CommRing Ω] {X' : Scheme.{u}} (n : ℕ)
    (x : Fin n → (Spec (.of Ω) ⟶ X')) (i : Fin n) :
    Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin n ↦ Ω) i)) ≫
        assembleSpecPi n x = x i := by
  let eUlift : (Fin n → Ω) ≃+* (ULift.{u} (Fin n) → Ω) :=
    RingEquiv.piCongrLeft (fun _ ↦ Ω) Equiv.ulift.symm
  have hev : eUlift.symm.toCommRingCatIso.hom ≫
      CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin n ↦ Ω) i) =
      CommRingCat.ofHom (Pi.evalRingHom (fun _ : ULift.{u} (Fin n) ↦ Ω) (ULift.up i)) := by
    ext f
    rfl
  dsimp only [assembleSpecPi]
  rw [← Spec.map_comp_assoc, hev, ← ι_sigmaSpec (fun _ : ULift.{u} (Fin n) ↦ CommRingCat.of Ω)
    (ULift.up i), Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc]

private lemma specPi_hom_ext {Ω : Type u} [CommRing Ω] {X' : Scheme.{u}} (n : ℕ)
    {g₁ g₂ : Spec (.of (Fin n → Ω)) ⟶ X'}
    (h : ∀ i : Fin n, Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin n ↦ Ω) i)) ≫ g₁ =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin n ↦ Ω) i)) ≫ g₂) :
    g₁ = g₂ := by
  let eUlift : (Fin n → Ω) ≃+* (ULift.{u} (Fin n) → Ω) :=
    RingEquiv.piCongrLeft (fun _ ↦ Ω) Equiv.ulift.symm
  let eSpec : Spec (.of (ULift.{u} (Fin n) → Ω)) ≅ Spec (.of (Fin n → Ω)) :=
    Scheme.Spec.mapIso eUlift.toCommRingCatIso.op
  rw [← cancel_epi eSpec.hom, ← cancel_epi (sigmaSpec (fun _ : ULift.{u} (Fin n) ↦
    CommRingCat.of Ω))]
  apply Sigma.hom_ext
  intro ⟨i⟩
  have hev : eUlift.toCommRingCatIso.hom ≫
      CommRingCat.ofHom (Pi.evalRingHom (fun _ : ULift.{u} (Fin n) ↦ Ω) (ULift.up i)) =
      CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin n ↦ Ω) i) := by
    ext f
    rfl
  rw [ι_sigmaSpec_assoc, ι_sigmaSpec_assoc]
  change Spec.map (CommRingCat.ofHom (Pi.evalRingHom _ (ULift.up i))) ≫
      Spec.map eUlift.toCommRingCatIso.hom ≫ g₁ =
    Spec.map (CommRingCat.ofHom (Pi.evalRingHom _ (ULift.up i))) ≫
      Spec.map eUlift.toCommRingCatIso.hom ≫ g₂
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hev]
  exact h i

/-- Surjectivity of Weil restriction along finite étale morphisms:
let `p : S' ⟶ S` be a finite étale morphism of schemes, let `f' : X' ⟶ Y'` be a morphism of
`S'`-schemes with surjective underlying morphism, and suppose `X` and `Y` represent the Weil
restrictions of `X'` and `Y'` along `p`. Then the induced morphism
`weilRestrictionMapOfIso eX eY f' : X ⟶ Y` is surjective. -/
theorem surjective_weilRestrictionMap_of_isFinite_etale {S S' : Scheme.{u}} {p : S' ⟶ S}
    [IsFinite p] [Etale p] {X' Y' : Over S'} {X Y : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X')
    (eY : yoneda.obj Y ≅ weilRestrictionSchemeFunctor p Y')
    (f' : X' ⟶ Y') [Surjective f'.left] :
    Surjective (weilRestrictionMapOfIso eX eY f').left := by
  constructor
  intro y
  let K : Type u := Y.left.residueField y
  let sy : Spec (.of K) ⟶ S := Y.left.fromSpecResidueField y ≫ Y.hom
  let py : pullback p sy ⟶ Spec (.of K) := pullback.snd p sy
  have : IsFinite py := inferInstance
  have : Etale py := inferInstance
  obtain ⟨L, _, _, _, _, n, -, ⟨eL⟩⟩ := Scheme.Hom.exists_split_of_isFinite_of_etale py
  let sL : Spec (.of L) ⟶ S := Spec.algebraMap K L ≫ sy
  let T_L : Over S := Over.mk sL
  -- Identify `T_L ×_S S'` with `Spec (Fin n → L)` over `Spec L`.
  let eBaseL : pullback sL p ≅ Spec (.of (Fin n → L)) :=
    pullbackSymmetry sL p ≪≫
      (pullbackLeftPullbackSndIso p sy (Spec.algebraMap K L)).symm ≪≫
      (Over.forget _).mapIso eL
  have heBaseL_fst : eBaseL.hom ≫ Spec.algebraMap L (Fin n → L) = pullback.fst sL p := by
    have hw : eL.hom.left ≫ Spec.algebraMap L (Fin n → L) =
        pullback.snd py (Spec.algebraMap K L) := Over.w eL.hom
    simp only [eBaseL, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Over.forget_map,
      Category.assoc, hw, py, pullbackLeftPullbackSndIso_inv_snd_snd]
    exact pullbackSymmetry_hom_comp_snd sL p
  -- Extract the `S'`-point `y_L : T_L ×_S S' ⟶ Y'` corresponding to `Spec L ⟶ Spec K ⟶ Y`.
  let uL : T_L ⟶ Y :=
    Over.homMk (Spec.algebraMap K L ≫ Y.left.fromSpecResidueField y) (by simp [T_L, sL, sy])
  let yL : (Over.pullback p).obj T_L ⟶ Y' := eY.hom.app (op T_L) uL
  let ιL (i : Fin n) : Spec (.of L) ⟶ Spec (.of (Fin n → L)) :=
    Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin n ↦ L) i))
  let yPts (i : Fin n) : Spec (.of L) ⟶ Y'.left :=
    ιL i ≫ eBaseL.inv ≫ yL.left
  -- Lift all `n` field-valued points simultaneously after a common field extension `Ω / L`.
  obtain ⟨Ω, _, _, xPts, hxPts⟩ := exists_common_field_extension_lift f'.left L n yPts
  let _ : Algebra K Ω := ((algebraMap L Ω).comp (algebraMap K L)).toAlgebra
  have hspecKΩ : Spec.algebraMap K Ω = Spec.algebraMap L Ω ≫ Spec.algebraMap K L := by
    rw [Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
    rfl
  let sΩ : Spec (.of Ω) ⟶ S := Spec.algebraMap K Ω ≫ sy
  let T_Ω : Over S := Over.mk sΩ
  let qΩL : T_Ω ⟶ T_L := Over.homMk (Spec.algebraMap L Ω) (by simp [T_Ω, T_L, sΩ, sL, hspecKΩ])
  -- Assemble the `n` lifts into a morphism `Spec (Fin n → Ω) ⟶ X'.left`.
  let xPi : Spec (.of (Fin n → Ω)) ⟶ X'.left := assembleSpecPi n xPts
  -- Compare `T_Ω ×_S S'` with `Spec (Fin n → Ω)`.
  let algIso : Ω ⊗[L] (Fin n → L) ≃ₐ[Ω] (Fin n → Ω) :=
    Algebra.TensorProduct.piScalarRight L Ω Ω (Fin n)
  let eΩ : Over.mk (pullback.snd (Spec.algebraMap L (Fin n → L)) (Spec.algebraMap L Ω)) ≅
      Over.mk (Spec.algebraMap Ω (Fin n → Ω)) :=
    TauCeti.AlgebraicGeometry.pullbackSpecIsoOfAlgEquiv L (Fin n → L) Ω (Fin n → Ω) algIso
  let eMap : pullback (Spec.algebraMap L Ω) (pullback.fst sL p) ≅
      pullback (Spec.algebraMap L Ω) (Spec.algebraMap L (Fin n → L)) :=
    asIso (pullback.map _ _ _ _ (𝟙 (Spec (.of Ω))) eBaseL.hom (𝟙 (Spec (.of L)))
      (by simp) (by simp [heBaseL_fst]))
  have hsΩ_eq : sΩ = Spec.algebraMap L Ω ≫ sL := by
    simp [sΩ, sL, hspecKΩ]
  let eSplitΩ : pullback sΩ p ≅ Spec (.of (Fin n → Ω)) :=
    pullback.congrHom hsΩ_eq rfl ≪≫
      (pullbackRightPullbackFstIso sL p (Spec.algebraMap L Ω)).symm ≪≫
      eMap ≪≫
      pullbackSymmetry _ _ ≪≫
      (Over.forget _).mapIso eΩ
  -- Verify that `eSplitΩ.hom ≫ xPi` lifts `((Over.pullback p).map qΩL).left ≫ yL.left`.
  let ιΩ (i : Fin n) : Spec (.of Ω) ⟶ Spec (.of (Fin n → Ω)) :=
    Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin n ↦ Ω) i))
  have hfst : eSplitΩ.inv ≫ ((Over.pullback p).map qΩL).left ≫ eBaseL.hom =
      Spec.map (CommRingCat.ofHom (RingHom.pi fun j ↦
        (algebraMap L Ω).comp (Pi.evalRingHom (fun _ : Fin n ↦ L) j))) := by
    have hmap : ((Over.pullback p).map qΩL).left ≫ eBaseL.hom =
        (pullback.congrHom hsΩ_eq rfl).hom ≫
        (pullbackRightPullbackFstIso sL p (Spec.algebraMap L Ω)).inv ≫
        eMap.hom ≫ pullback.snd (Spec.algebraMap L Ω) (Spec.algebraMap L (Fin n → L)) := by
      simp only [eMap, asIso_hom, pullback.lift_snd]
      apply (cancel_mono eBaseL.inv).mp
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      apply pullback.hom_ext
      · simp [T_Ω, T_L, qΩL]
      · simp [T_Ω, T_L, qΩL]
    rw [hmap]
    have hcancel : eSplitΩ.inv ≫
        (pullback.congrHom hsΩ_eq rfl).hom ≫
        (pullbackRightPullbackFstIso sL p (Spec.algebraMap L Ω)).inv ≫
        eMap.hom ≫ pullback.snd (Spec.algebraMap L Ω) (Spec.algebraMap L (Fin n → L)) =
        ((Over.forget _).mapIso eΩ).inv ≫
          pullback.fst (Spec.algebraMap L (Fin n → L)) (Spec.algebraMap L Ω) := by
      dsimp only [eSplitΩ]
      simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.hom_inv_id_assoc, pullbackSymmetry_inv_comp_snd]
    rw [hcancel, Iso.inv_comp_eq]
    change pullback.fst _ _ =
      (TauCeti.AlgebraicGeometry.pullbackSpecIsoOfAlgEquiv L (Fin n → L) Ω (Fin n → Ω)
        algIso).hom.left ≫ _
    rw [TauCeti.AlgebraicGeometry.pullbackSpecIsoOfAlgEquiv_hom_left]
    simp only [Category.assoc, ← Spec.map_comp]
    have hring : CommRingCat.ofHom (RingHom.pi fun j ↦
          (algebraMap L Ω).comp (Pi.evalRingHom (fun _ : Fin n ↦ L) j)) ≫
        CommRingCat.ofHom algIso.symm.toRingHom =
        CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := L) (A := Ω)
          (B := Fin n → L) : (Fin n → L) →+* Ω ⊗[L] (Fin n → L)) := by
      ext f
      apply algIso.injective
      ext j
      simp [algIso, Algebra.algebraMap_eq_smul_one]
    rw [hring, pullbackSpecIso_hom_snd, pullbackSymmetry_hom_comp_snd]
  have hcompat_pi : eSplitΩ.hom ≫ xPi ≫ f'.left = ((Over.pullback p).map qΩL).left ≫ yL.left := by
    rw [← Iso.eq_inv_comp]
    apply specPi_hom_ext n
    intro i
    rw [← Category.assoc, eval_comp_assembleSpecPi n xPts i, hxPts i]
    have hcomm_i : ιΩ i ≫ eSplitΩ.inv ≫ ((Over.pullback p).map qΩL).left ≫ eBaseL.hom =
        Spec.algebraMap L Ω ≫ ιL i := by
      rw [hfst, ← Spec.map_comp, Spec.algebraMap, ← Spec.map_comp]
      congr 1
    have hcomm_i' : ιΩ i ≫ eSplitΩ.inv ≫ ((Over.pullback p).map qΩL).left =
        Spec.algebraMap L Ω ≫ ιL i ≫ eBaseL.inv := by
      have := congrArg (· ≫ eBaseL.inv) hcomm_i
      simpa [Category.assoc] using this
    simpa [yPts, Category.assoc] using congrArg (· ≫ yL.left) hcomm_i'.symm
  -- Upgrade `eSplitΩ.hom ≫ xPi` to a morphism in `Over S'`.
  let xOver : (Over.pullback p).obj T_Ω ⟶ X' :=
    Over.homMk (eSplitΩ.hom ≫ xPi) (by
      have hw : (eSplitΩ.hom ≫ xPi) ≫ f'.left ≫ Y'.hom =
          ((Over.pullback p).map qΩL).left ≫ yL.left ≫ Y'.hom := by
        simpa [Category.assoc] using congrArg (· ≫ Y'.hom) hcompat_pi
      simpa [Over.w f', Over.w yL] using hw)
  have hxOver : xOver ≫ f' = (Over.pullback p).map qΩL ≫ yL := by
    ext
    exact hcompat_pi
  -- Transport `xOver` across `eX.inv` to obtain an `S`-morphism `T_Ω ⟶ X` lifting `qΩL ≫ uL`.
  let uX : T_Ω ⟶ X := eX.inv.app (op T_Ω) xOver
  have huX : uX ≫ weilRestrictionMapOfIso eX eY f' = qΩL ≫ uL := by
    have hYeq : eY.hom.app (op T_Ω) (uX ≫ weilRestrictionMapOfIso eX eY f') =
        eY.hom.app (op T_Ω) (qΩL ≫ uL) := by
      rw [weilRestrictionMapOfIso_comp_app eX eY f']
      have hX : eX.hom.app (op T_Ω) (eX.inv.app (op T_Ω) xOver) = xOver :=
        ConcreteCategory.congr_hom (NatTrans.congr_app eX.inv_hom_id (op T_Ω)) xOver
      dsimp [uX]
      rw [hX, hxOver]
      have hnat := ConcreteCategory.congr_hom (eY.hom.naturality qΩL.op) uL
      exact hnat.symm
    have h1 : eY.inv.app (op T_Ω) (eY.hom.app (op T_Ω) (uX ≫ weilRestrictionMapOfIso eX eY f')) =
        uX ≫ weilRestrictionMapOfIso eX eY f' :=
      ConcreteCategory.congr_hom (NatTrans.congr_app eY.hom_inv_id (op T_Ω)) _
    have h2 : eY.inv.app (op T_Ω) (eY.hom.app (op T_Ω) (qΩL ≫ uL)) = qΩL ≫ uL :=
      ConcreteCategory.congr_hom (NatTrans.congr_app eY.hom_inv_id (op T_Ω)) _
    rw [← h1, ← h2, hYeq]
  let pt : T_Ω.left := IsLocalRing.closedPoint Ω
  refine ⟨uX.left pt, ?_⟩
  have hpt : (uX ≫ weilRestrictionMapOfIso eX eY f').left pt = (qΩL ≫ uL).left pt :=
    congrArg (fun g : T_Ω ⟶ Y ↦ g.left pt) huX
  have hptL : (uX ≫ weilRestrictionMapOfIso eX eY f').left pt =
      (weilRestrictionMapOfIso eX eY f').left (uX.left pt) := by
    rw [Over.comp_left, Scheme.Hom.comp_apply]
  have hptR : (qΩL ≫ uL).left pt =
      Y.left.fromSpecResidueField y
        ((Spec.algebraMap K L) ((Spec.algebraMap L Ω) pt)) := by
    rw [Over.comp_left, Scheme.Hom.comp_apply]
    simp only [qΩL, uL, Over.homMk_left, Scheme.Hom.comp_apply]
  exact (hptL.symm.trans (hpt.trans hptR)).trans (Y.left.fromSpecResidueField_apply y _)

/-- If `p : S' ⟶ S` is finite étale and `X' ⟶ S'` is surjective, then any scheme `X` representing
`Res_{S'/S}(X')` is surjective over `S`. -/
theorem surjective_hom_of_weilRestriction_isFinite_etale {S S' : Scheme.{u}} {p : S' ⟶ S}
    [IsFinite p] [Etale p] {X' : Over S'} {X : Over S}
    (eX : yoneda.obj X ≅ weilRestrictionSchemeFunctor p X') [Surjective X'.hom] :
    Surjective X.hom := by
  let f' : X' ⟶ Over.mk (𝟙 S') := Over.homMk X'.hom (by simp)
  have : Surjective f'.left := ‹Surjective X'.hom›
  have h := surjective_weilRestrictionMap_of_isFinite_etale eX
    (weilRestrictionSchemeFunctorTerminalIso p) f'
  rwa [weilRestrictionMapOfIso_to_terminal eX] at h

end Surjectivity

/-! ### Section 3: Flatness cancellation and Weil restriction of Cartier divisors -/

section Divisors

/-- If `g ≫ f` is flat and `f` is formally unramified and locally of finite type, then `g` is
flat. Proof: the graph `D ⟶ D ×_Z Y` is the base change of the open immersion `pullback.diagonal f`
and `D ×_Z Y ⟶ Y` is the base change of the flat morphism `g ≫ f`. -/
theorem flat_of_comp_of_formallyUnramified {D Y Z : Scheme.{u}} (g : D ⟶ Y) (f : Y ⟶ Z)
    [Flat (g ≫ f)] [FormallyUnramified f] [LocallyOfFiniteType f] : Flat g := by
  let γ : D ⟶ pullback (g ≫ f) f := pullback.lift (𝟙 D) g (by simp)
  let m : pullback (g ≫ f) f ⟶ pullback f f :=
    pullback.map (g ≫ f) f f f g (𝟙 Y) (𝟙 Z) (by simp) (by simp)
  have hsq : g ≫ pullback.diagonal f = γ ≫ m := by
    apply pullback.hom_ext <;> simp [γ, m]
  have hpb : IsPullback g γ (pullback.diagonal f) m := by
    refine IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk g γ hsq) fun s ↦ ?_)
    refine ⟨s.snd ≫ pullback.fst (g ≫ f) f, ?_, ?_, ?_⟩
    · have h1 := congrArg (· ≫ pullback.fst f f) s.condition
      simp only [Category.assoc, pullback.diagonal_fst, m, pullback.lift_fst] at h1
      exact h1.symm
    · apply pullback.hom_ext
      · simp [γ]
      · have hcond := s.condition
        have h1 := congrArg (· ≫ pullback.fst f f) hcond
        have h2 := congrArg (· ≫ pullback.snd f f) hcond
        simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, m,
          pullback.lift_fst, pullback.lift_snd, Category.comp_id] at h1 h2
        simpa [γ] using h1.symm.trans h2
    · intro l _ hl
      simpa [γ] using congrArg (· ≫ pullback.fst (g ≫ f) f) hl
  have hdiag : IsOpenImmersion (pullback.diagonal f) := inferInstance
  have : IsOpenImmersion γ :=
    (@IsOpenImmersion : MorphismProperty Scheme).of_isPullback hpb hdiag
  have : Flat γ := inferInstance
  have : Flat (pullback.snd (g ≫ f) f) := inferInstance
  have hcomp : γ ≫ pullback.snd (g ≫ f) f = g := pullback.lift_snd _ _ _
  rw [← hcomp]
  infer_instance

/-- Canonical scheme isomorphism `T ×_S X ≅ (T ×_S S') ×_{S'} X` for `π' : X ⟶ S'`,
`η : S' ⟶ S`, and `T : Over S`. -/
@[expose]
def baseChangeCompIso {S S' X : Scheme.{u}} (π' : X ⟶ S') (η : S' ⟶ S) (T : Over S) :
    pullback T.hom (π' ≫ η) ≅ pullback ((Over.pullback η).obj T).hom π' :=
  (pullbackLeftPullbackSndIso T.hom η π').symm

@[reassoc (attr := simp)]
lemma baseChangeCompIso_inv_fst {S S' X : Scheme.{u}} (π' : X ⟶ S') (η : S' ⟶ S) (T : Over S) :
    (baseChangeCompIso π' η T).inv ≫ pullback.fst T.hom (π' ≫ η) =
      pullback.fst ((Over.pullback η).obj T).hom π' ≫ pullback.fst T.hom η :=
  pullbackLeftPullbackSndIso_hom_fst T.hom η π'

@[reassoc (attr := simp)]
lemma baseChangeCompIso_inv_snd {S S' X : Scheme.{u}} (π' : X ⟶ S') (η : S' ⟶ S) (T : Over S) :
    (baseChangeCompIso π' η T).inv ≫ pullback.snd T.hom (π' ≫ η) =
      pullback.snd ((Over.pullback η).obj T).hom π' :=
  pullbackLeftPullbackSndIso_hom_snd T.hom η π'

@[reassoc]
lemma baseChangeCompIso_hom_fst_fst {S S' X : Scheme.{u}} (π' : X ⟶ S') (η : S' ⟶ S)
    (T : Over S) :
    (baseChangeCompIso π' η T).hom ≫ pullback.fst ((Over.pullback η).obj T).hom π' ≫
        pullback.fst T.hom η =
      pullback.fst T.hom (π' ≫ η) :=
  pullbackLeftPullbackSndIso_inv_fst T.hom η π'

@[reassoc]
lemma baseChangeCompIso_hom_snd {S S' X : Scheme.{u}} (π' : X ⟶ S') (η : S' ⟶ S) (T : Over S) :
    (baseChangeCompIso π' η T).hom ≫ pullback.snd ((Over.pullback η).obj T).hom π' =
      pullback.snd T.hom (π' ≫ η) :=
  pullbackLeftPullbackSndIso_inv_snd_snd T.hom η π'

lemma baseChangeCompIso_inv_naturality {S S' X : Scheme.{u}} (π' : X ⟶ S') (η : S' ⟶ S)
    {T₁ T₂ : Over S} (φ : T₁ ⟶ T₂) :
    (baseChangeCompIso π' η T₁).inv ≫ ((Over.pullback (π' ≫ η)).map φ).left =
      ((Over.pullback π').map ((Over.pullback η).map φ)).left ≫
        (baseChangeCompIso π' η T₂).inv := by
  apply pullback.hom_ext
  · simp [Category.assoc]
  · simp [Category.assoc]

/-- Component isomorphism at `T` for `relativeEffectiveCartierWeilRestrictionIso`. -/
private def relativeEffectiveCartierWeilRestrictionIsoApp {S S' X : Scheme.{u}}
    (π' : X ⟶ S') (η : S' ⟶ S) [Flat η] [FormallyUnramified η] [LocallyOfFiniteType η]
    (T : (Over S)ᵒᵖ) :
    (TauCeti.AlgebraicGeometry.relativeEffectiveCartierSubfunctor (π' ≫ η)).toFunctor.obj T ≅
      (presheafWeilRestriction η
        (TauCeti.AlgebraicGeometry.relativeEffectiveCartierSubfunctor π').toFunctor).obj T where
  hom := TypeCat.ofHom fun D ↦
    ⟨D.1.comap (baseChangeCompIso π' η T.unop).inv, by
      rw [TauCeti.AlgebraicGeometry.mem_relativeEffectiveCartierSubfunctor_obj_iff]
      have hD := (TauCeti.AlgebraicGeometry.mem_relativeEffectiveCartierSubfunctor_obj_iff
        (π' ≫ η)).mp D.2
      have hCart : (D.1.comap (baseChangeCompIso π' η T.unop).inv).IsEffectiveCartier :=
        hD.isEffectiveCartier.comap (baseChangeCompIso π' η T.unop).inv
      refine (Scheme.IdealSheafData.isRelativeEffectiveCartier_iff _ _).mpr ⟨hCart, ?_⟩
      have hflat : Flat (D.1.subschemeι ≫ pullback.fst T.unop.hom (π' ≫ η)) := hD.flat
      have hcompFlat : Flat (((D.1.comap (baseChangeCompIso π' η T.unop).inv).subschemeι ≫
          pullback.fst ((Over.pullback η).obj T.unop).hom π') ≫
            pullback.fst T.unop.hom η) := by
        rw [Category.assoc, ← baseChangeCompIso_inv_fst, ← Category.assoc,
          ← Scheme.IdealSheafData.comapIso_hom_fst, Category.assoc, Category.assoc,
          pullback.condition_assoc]
        infer_instance
      have : FormallyUnramified (pullback.fst T.unop.hom η) :=
        MorphismProperty.of_isPullback (P := @FormallyUnramified)
          (IsPullback.of_hasPullback T.unop.hom η).flip ‹FormallyUnramified η›
      have : LocallyOfFiniteType (pullback.fst T.unop.hom η) := inferInstance
      exact flat_of_comp_of_formallyUnramified
        ((D.1.comap (baseChangeCompIso π' η T.unop).inv).subschemeι ≫
          pullback.fst ((Over.pullback η).obj T.unop).hom π')
        (pullback.fst T.unop.hom η)⟩
  inv := TypeCat.ofHom fun D' ↦
    ⟨D'.1.comap (baseChangeCompIso π' η T.unop).hom, by
      rw [TauCeti.AlgebraicGeometry.mem_relativeEffectiveCartierSubfunctor_obj_iff]
      have hD' := (TauCeti.AlgebraicGeometry.mem_relativeEffectiveCartierSubfunctor_obj_iff
        π').mp D'.2
      have hCart : (D'.1.comap (baseChangeCompIso π' η T.unop).hom).IsEffectiveCartier :=
        hD'.isEffectiveCartier.comap (baseChangeCompIso π' η T.unop).hom
      refine (Scheme.IdealSheafData.isRelativeEffectiveCartier_iff _ _).mpr ⟨hCart, ?_⟩
      have hflat : Flat (D'.1.subschemeι ≫
          pullback.fst ((Over.pullback η).obj T.unop).hom π') := hD'.flat
      have : Flat (pullback.fst T.unop.hom η) := inferInstance
      have hcomp : D'.1.subschemeι ≫
          pullback.fst ((Over.pullback η).obj T.unop).hom π' ≫
            pullback.fst T.unop.hom η =
          (D'.1.subschemeι ≫ pullback.fst ((Over.pullback η).obj T.unop).hom π') ≫
            pullback.fst T.unop.hom η := (Category.assoc _ _ _).symm
      rw [← baseChangeCompIso_hom_fst_fst, ← Category.assoc,
        ← Scheme.IdealSheafData.comapIso_hom_fst, Category.assoc, Category.assoc,
        pullback.condition_assoc, hcomp]
      infer_instance⟩
  hom_inv_id := by
    ext D
    apply Subtype.ext
    change (D.1.comap (baseChangeCompIso π' η T.unop).inv).comap
      (baseChangeCompIso π' η T.unop).hom = D.1
    rw [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
  inv_hom_id := by
    ext D'
    apply Subtype.ext
    change (D'.1.comap (baseChangeCompIso π' η T.unop).hom).comap
      (baseChangeCompIso π' η T.unop).inv = D'.1
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

/-- Weil restriction of relative effective Cartier divisors:
let `π' : X ⟶ S'` be a morphism of schemes and `η : S' ⟶ S` be flat, formally unramified, and
locally of finite type (for instance, étale). Then the functor of relative effective Cartier
divisors of `π' ≫ η : X ⟶ S` is naturally isomorphic to the Weil restriction along `η` of the
functor of relative effective Cartier divisors of `π' : X ⟶ S'`. -/
def relativeEffectiveCartierWeilRestrictionIso {S S' X : Scheme.{u}} (π' : X ⟶ S') (η : S' ⟶ S)
    [Flat η] [FormallyUnramified η] [LocallyOfFiniteType η] :
    (TauCeti.AlgebraicGeometry.relativeEffectiveCartierSubfunctor (π' ≫ η)).toFunctor ≅
      presheafWeilRestriction η
        (TauCeti.AlgebraicGeometry.relativeEffectiveCartierSubfunctor π').toFunctor :=
  NatIso.ofComponents (relativeEffectiveCartierWeilRestrictionIsoApp π' η)
    (fun {T₁ T₂} φ ↦ by
      ext D
      apply Subtype.ext
      change (D.1.comap _).comap _ = (D.1.comap _).comap _
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        baseChangeCompIso_inv_naturality]
      rfl)

lemma relativeEffectiveCartierWeilRestrictionIso_hom_app_val {S S' X : Scheme.{u}}
    (π' : X ⟶ S') (η : S' ⟶ S) [Flat η] [FormallyUnramified η] [LocallyOfFiniteType η]
    (T : (Over S)ᵒᵖ)
    (D : (TauCeti.AlgebraicGeometry.relativeEffectiveCartierSubfunctor (π' ≫ η)).toFunctor.obj T) :
    ((relativeEffectiveCartierWeilRestrictionIso π' η).hom.app T D).1 =
      D.1.comap (baseChangeCompIso π' η T.unop).inv := by
  rfl

end Divisors

/-! ### Section 4: Split finite covers and non-vacuity witnesses -/

section SplitWitness

/-- The `i`-th clopen section `Spec A ⟶ Spec (Fin n → A)` corresponding to projection onto the
`i`-th coordinate. -/
@[expose]
def specPiEval (A : CommRingCat.{u}) (n : ℕ) (i : Fin n) :
    Spec A ⟶ Spec (.of (Fin n → A)) :=
  Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin n ↦ A) i))

@[reassoc (attr := simp)]
lemma specPiEval_comp_algebraMap (A : CommRingCat.{u}) (n : ℕ) (i : Fin n) :
    specPiEval A n i ≫ Spec.algebraMap A (Fin n → A) = 𝟙 (Spec A) := by
  rw [specPiEval, Spec.algebraMap, ← Spec.map_comp]
  have h : CommRingCat.ofHom (algebraMap A (Fin n → A)) ≫
      CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin n ↦ A) i) = 𝟙 A := by
    ext x
    rfl
  rw [h]
  exact Spec.map_id A

instance isOpenImmersion_specPiEval (A : CommRingCat.{u}) (n : ℕ) (i : Fin n) :
    IsOpenImmersion (specPiEval A n i) := by
  unfold specPiEval
  infer_instance

lemma specPiEval_jointlySurjective (A : CommRingCat.{u}) (n : ℕ)
    (x : Spec (.of (Fin n → A))) : ∃ (i : Fin n) (a : Spec A), specPiEval A n i a = x := by
  let P : PrimeSpectrum (Fin n → A) := x
  have hne : ∃ i : Fin n, Pi.single i (1 : A) ∉ P.asIdeal := by
    by_contra hall
    push Not at hall
    have hsum : (∑ i : Fin n, Pi.single i (1 : A)) ∈ P.asIdeal :=
      Ideal.sum_mem _ fun i _ ↦ hall i
    have h1 : (∑ i : Fin n, Pi.single i (1 : A)) = (1 : Fin n → A) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h1] at hsum
    exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hsum)
  obtain ⟨i, hi⟩ := hne
  let ev : (Fin n → A) →+* A := Pi.evalRingHom (fun _ : Fin n ↦ A) i
  have hker : RingHom.ker ev ≤ P.asIdeal := by
    intro f hf
    have hmul : f * Pi.single i (1 : A) = 0 := by
      ext j
      by_cases hji : j = i
      · subst hji; simpa [ev] using hf
      · simp [hji]
    have hmem : f * Pi.single i (1 : A) ∈ P.asIdeal := hmul ▸ P.asIdeal.zero_mem
    exact (P.isPrime.mem_or_mem hmem).resolve_right hi
  have hsurj : Function.Surjective ev := Function.surjective_eval i
  have hcomap : Ideal.comap ev (Ideal.map ev P.asIdeal) = P.asIdeal := by
    rw [Ideal.comap_map_of_surjective ev hsurj]
    exact sup_eq_left.mpr hker
  have hprime : (Ideal.map ev P.asIdeal).IsPrime := by
    refine ⟨fun htop ↦ P.isPrime.ne_top ?_, fun {r s} hrs ↦ ?_⟩
    · rw [← hcomap, htop, Ideal.comap_top]
    · obtain ⟨f, rfl⟩ := hsurj r
      obtain ⟨g, rfl⟩ := hsurj s
      have hfg : f * g ∈ P.asIdeal := by
        rw [← hcomap]
        simpa only [Ideal.mem_comap, map_mul] using hrs
      exact (P.isPrime.mem_or_mem hfg).imp (Ideal.mem_map_of_mem ev) (Ideal.mem_map_of_mem ev)
  refine ⟨i, ⟨Ideal.map ev P.asIdeal, hprime⟩, ?_⟩
  exact PrimeSpectrum.ext hcomap

lemma specPiEval_disjoint (A : CommRingCat.{u}) (n : ℕ) {i j : Fin n} (hij : i ≠ j)
    (a b : Spec A) : specPiEval A n i a ≠ specPiEval A n j b := by
  intro heq
  have h1 : Pi.single i (1 : A) ∈ (specPiEval A n j b).asIdeal := by
    change Pi.evalRingHom (fun _ : Fin n ↦ A) j (Pi.single i (1 : A)) ∈ b.asIdeal
    simp [hij.symm]
  rw [← heq] at h1
  have h2 : (1 : A) ∈ a.asIdeal := by
    change Pi.evalRingHom (fun _ : Fin n ↦ A) i (Pi.single i (1 : A)) ∈ a.asIdeal at h1
    simpa using h1
  exact a.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h2)

/-- Base change of `specPiEval A n i` along `q : W ⟶ Spec A`. -/
@[expose]
def pullbackSpecPiIncl {A : CommRingCat.{u}} {W : Scheme.{u}} (q : W ⟶ Spec A)
    (n : ℕ) (i : Fin n) : W ⟶ pullback q (Spec.algebraMap A (Fin n → A)) :=
  pullback.lift (𝟙 W) (q ≫ specPiEval A n i) (by
    rw [Category.id_comp, Category.assoc, specPiEval_comp_algebraMap, Category.comp_id])

@[reassoc (attr := simp)]
lemma pullbackSpecPiIncl_fst {A : CommRingCat.{u}} {W : Scheme.{u}} (q : W ⟶ Spec A)
    (n : ℕ) (i : Fin n) :
    pullbackSpecPiIncl q n i ≫ pullback.fst q (Spec.algebraMap A (Fin n → A)) = 𝟙 W :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma pullbackSpecPiIncl_snd {A : CommRingCat.{u}} {W : Scheme.{u}} (q : W ⟶ Spec A)
    (n : ℕ) (i : Fin n) :
    pullbackSpecPiIncl q n i ≫ pullback.snd q (Spec.algebraMap A (Fin n → A)) =
      q ≫ specPiEval A n i :=
  pullback.lift_snd _ _ _

lemma isPullback_pullbackSpecPiIncl {A : CommRingCat.{u}} {W : Scheme.{u}}
    (q : W ⟶ Spec A) (n : ℕ) (i : Fin n) :
    IsPullback q (pullbackSpecPiIncl q n i) (specPiEval A n i)
      (pullback.snd q (Spec.algebraMap A (Fin n → A))) := by
  have hsq : q ≫ specPiEval A n i =
      pullbackSpecPiIncl q n i ≫ pullback.snd q (Spec.algebraMap A (Fin n → A)) :=
    (pullbackSpecPiIncl_snd q n i).symm
  refine IsPullback.of_isLimit
    (PullbackCone.isLimitAux' (PullbackCone.mk q (pullbackSpecPiIncl q n i) hsq) fun s ↦ ?_)
  refine ⟨s.snd ≫ pullback.fst q (Spec.algebraMap A (Fin n → A)), ?_, ?_, ?_⟩
  · have h := congrArg (· ≫ Spec.algebraMap A (Fin n → A)) s.condition
    simp only [Category.assoc, specPiEval_comp_algebraMap, Category.comp_id,
      ← pullback.condition] at h
    exact h.symm
  · apply pullback.hom_ext
    · simp only [PullbackCone.mk_snd, Category.assoc, pullbackSpecPiIncl_fst, Category.comp_id]
    · simp only [PullbackCone.mk_snd, Category.assoc, pullbackSpecPiIncl_snd]
      have h := congrArg (· ≫ Spec.algebraMap A (Fin n → A)) s.condition
      simp only [Category.assoc, specPiEval_comp_algebraMap, Category.comp_id,
        ← pullback.condition] at h
      have h2 := congrArg (· ≫ specPiEval A n i) h
      simp only [Category.assoc] at h2
      rw [← h2, s.condition]
  · intro l _ hl
    have h := congrArg (· ≫ pullback.fst q (Spec.algebraMap A (Fin n → A))) hl
    simpa only [PullbackCone.mk_snd, Category.assoc, pullbackSpecPiIncl_fst, Category.comp_id]
      using h

instance isOpenImmersion_pullbackSpecPiIncl {A : CommRingCat.{u}} {W : Scheme.{u}}
    (q : W ⟶ Spec A) (n : ℕ) (i : Fin n) :
    IsOpenImmersion (pullbackSpecPiIncl q n i) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_pullbackSpecPiIncl q n i) inferInstance

lemma pullbackSpecPiIncl_jointlySurjective {A : CommRingCat.{u}} {W : Scheme.{u}}
    (q : W ⟶ Spec A) (n : ℕ) (z : (pullback q (Spec.algebraMap A (Fin n → A)) : Scheme.{u})) :
    ∃ (i : Fin n) (w : W), pullbackSpecPiIncl q n i w = z := by
  obtain ⟨i, a, ha⟩ := specPiEval_jointlySurjective A n (pullback.snd q _ z)
  have hpb := isPullback_pullbackSpecPiIncl q n i
  let P : Scheme.{u} := pullback (specPiEval A n i) (pullback.snd q (Spec.algebraMap A (Fin n → A)))
  let Q : Scheme.{u} := pullback q (Spec.algebraMap A (Fin n → A))
  let e : W ≅ P := hpb.isoPullback
  obtain ⟨u, _, hu2⟩ := Scheme.Pullback.exists_preimage_pullback a z ha
  refine ⟨i, e.inv u, ?_⟩
  have hcomp : e.inv ≫ pullbackSpecPiIncl q n i = pullback.snd _ _ := by
    rw [Iso.inv_comp_eq]
    exact hpb.isoPullback_hom_snd.symm
  have hpt := congrArg (fun (f : P ⟶ Q) ↦ f u) hcomp
  simpa [Scheme.Hom.comp_apply, hu2] using hpt

lemma pullbackSpecPiIncl_disjoint {A : CommRingCat.{u}} {W : Scheme.{u}} (q : W ⟶ Spec A)
    (n : ℕ) {i j : Fin n} (hij : i ≠ j) (w₁ w₂ : W) :
    pullbackSpecPiIncl q n i w₁ ≠ pullbackSpecPiIncl q n j w₂ := by
  intro heq
  have h := congrArg (pullback.snd q (Spec.algebraMap A (Fin n → A))) heq
  simp only [← Scheme.Hom.comp_apply, pullbackSpecPiIncl_snd] at h
  simp only [Scheme.Hom.comp_apply] at h
  exact specPiEval_disjoint A n hij (q w₁) (q w₂) h

/-- The canonical two-sheeted clopen cover of `W ×_{Spec k} Spec (Fin 2 → k)`. -/
private def splitFinTwoOpenCover {k : Type u} [CommRing k] {W : Scheme.{u}}
    (q : W ⟶ Spec (.of k)) :
    (pullback q (Spec.algebraMap k (Fin 2 → k)) : Scheme.{u}).OpenCover where
  I₀ := ULift.{u} (Fin 2)
  X _ := W
  f i := pullbackSpecPiIncl q 2 i.down
  mem₀ := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨fun z ↦ by
      obtain ⟨i, w, hw⟩ := pullbackSpecPiIncl_jointlySurjective q 2 z
      exact ⟨⟨i⟩, w, hw⟩, fun _ ↦ inferInstance⟩

/-- Gluing a pair of morphisms out of `W` along the split degree-two open cover of
`W ×_{Spec k} Spec (Fin 2 → k)`. -/
private def glueSplitFinTwo {k : Type u} [CommRing k] {W Y : Scheme.{u}}
    (q : W ⟶ Spec (.of k)) (f : Fin 2 → (W ⟶ Y)) :
    pullback q (Spec.algebraMap k (Fin 2 → k)) ⟶ Y :=
  (splitFinTwoOpenCover q).glueMorphisms (fun i ↦ f i.down) (fun i j ↦ by
    let 𝒰 := splitFinTwoOpenCover q
    by_cases hij : i = j
    · subst hij
      have hEq : pullback.fst (𝒰.f i) (𝒰.f i) = pullback.snd (𝒰.f i) (𝒰.f i) :=
        (cancel_mono (𝒰.f i)).mp pullback.condition
      rw [hEq]
    · have hempty : IsEmpty (pullback (𝒰.f i) (𝒰.f j) : Scheme.{u}) := ⟨fun z ↦ by
        let P : Scheme.{u} := pullback (𝒰.f i) (𝒰.f j)
        let Q : Scheme.{u} := pullback q (Spec.algebraMap k (Fin 2 → k))
        have h := congrArg (fun (g : P ⟶ Q) ↦ g z)
          (pullback.condition (f := 𝒰.f i) (g := 𝒰.f j))
        simp only [Scheme.Hom.comp_apply] at h
        exact pullbackSpecPiIncl_disjoint q 2 (fun h' ↦ hij (congrArg ULift.up h')) _ _ h⟩
      exact Scheme.hom_ext_of_forall _ _ fun z ↦ hempty.elim z)

@[reassoc (attr := simp)]
private lemma pullbackSpecPiIncl_comp_glueSplitFinTwo {k : Type u} [CommRing k]
    {W Y : Scheme.{u}} (q : W ⟶ Spec (.of k)) (f : Fin 2 → (W ⟶ Y)) (i : Fin 2) :
    pullbackSpecPiIncl q 2 i ≫ glueSplitFinTwo q f = f i :=
  (splitFinTwoOpenCover q).ι_glueMorphisms _ _ ⟨i⟩

private lemma glueSplitFinTwo_hom_ext {k : Type u} [CommRing k] {W Y : Scheme.{u}}
    (q : W ⟶ Spec (.of k)) {g₁ g₂ : pullback q (Spec.algebraMap k (Fin 2 → k)) ⟶ Y}
    (h : ∀ i : Fin 2, pullbackSpecPiIncl q 2 i ≫ g₁ = pullbackSpecPiIncl q 2 i ≫ g₂) :
    g₁ = g₂ :=
  (splitFinTwoOpenCover q).hom_ext _ _ fun ⟨i⟩ ↦ h i

/-- Component isomorphism at `T` for `weilRestrictionSplitFinTwoIso`. -/
private def weilRestrictionSplitFinTwoIsoApp (k : Type u) [CommRing k]
    (X₀ : Over (Spec (.of k))) (T : (Over (Spec (.of k)))ᵒᵖ) :
    (yoneda.obj (Limits.prod X₀ X₀)).obj T ≅
      (weilRestrictionSchemeFunctor (Spec.algebraMap k (Fin 2 → k))
        ((Over.pullback (Spec.algebraMap k (Fin 2 → k))).obj X₀)).obj T where
  hom := TypeCat.ofHom fun (u : T.unop ⟶ Limits.prod X₀ X₀) ↦
    let f : Fin 2 → (T.unop.left ⟶ X₀.left) :=
      Fin.cases (u ≫ prod.fst).left (fun _ ↦ (u ≫ prod.snd).left)
    let g : pullback T.unop.hom (Spec.algebraMap k (Fin 2 → k)) ⟶ X₀.left :=
      glueSplitFinTwo T.unop.hom f
    have hg : g ≫ X₀.hom =
        pullback.snd T.unop.hom (Spec.algebraMap k (Fin 2 → k)) ≫
          Spec.algebraMap k (Fin 2 → k) := by
      apply glueSplitFinTwo_hom_ext T.unop.hom
      intro i
      rw [pullbackSpecPiIncl_comp_glueSplitFinTwo_assoc]
      refine Fin.cases ?_ (fun _ ↦ ?_) i
      · simp only [f, Fin.cases_zero, Over.w, ← pullback.condition]
        rw [pullbackSpecPiIncl_fst_assoc]
      · simp only [f, Fin.cases_succ, Over.w, ← pullback.condition]
        rw [pullbackSpecPiIncl_fst_assoc]
    Over.homMk (pullback.lift g (pullback.snd T.unop.hom (Spec.algebraMap k (Fin 2 → k))) hg)
      (by simp)
  inv := TypeCat.ofHom fun (v : (Over.pullback (Spec.algebraMap k (Fin 2 → k))).obj T.unop ⟶
        (Over.pullback (Spec.algebraMap k (Fin 2 → k))).obj X₀) ↦
    prod.lift
      (Over.homMk (pullbackSpecPiIncl T.unop.hom 2 0 ≫ v.left ≫
          pullback.fst X₀.hom (Spec.algebraMap k (Fin 2 → k))) (by
        have hv : v.left ≫ pullback.snd X₀.hom (Spec.algebraMap k (Fin 2 → k)) =
            pullback.snd T.unop.hom (Spec.algebraMap k (Fin 2 → k)) := Over.w v
        rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hv,
          pullbackSpecPiIncl_snd_assoc, specPiEval_comp_algebraMap, Category.comp_id]))
      (Over.homMk (pullbackSpecPiIncl T.unop.hom 2 1 ≫ v.left ≫
          pullback.fst X₀.hom (Spec.algebraMap k (Fin 2 → k))) (by
        have hv : v.left ≫ pullback.snd X₀.hom (Spec.algebraMap k (Fin 2 → k)) =
            pullback.snd T.unop.hom (Spec.algebraMap k (Fin 2 → k)) := Over.w v
        rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hv,
          pullbackSpecPiIncl_snd_assoc, specPiEval_comp_algebraMap, Category.comp_id]))
  hom_inv_id := by
    ext (u : T.unop ⟶ Limits.prod X₀ X₀)
    apply prod.hom_ext
    · apply Over.OverMorphism.ext
      simp only [TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply, TypeCat.ofHom_apply,
        prod.lift_fst, Over.homMk_left, ConcreteCategory.id_apply]
      rw [pullback.lift_fst, pullbackSpecPiIncl_comp_glueSplitFinTwo]
      rfl
    · apply Over.OverMorphism.ext
      simp only [TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply, TypeCat.ofHom_apply,
        prod.lift_snd, Over.homMk_left, ConcreteCategory.id_apply]
      rw [pullback.lift_fst, pullbackSpecPiIncl_comp_glueSplitFinTwo]
      rfl
  inv_hom_id := by
    ext (v : (Over.pullback (Spec.algebraMap k (Fin 2 → k))).obj T.unop ⟶
        (Over.pullback (Spec.algebraMap k (Fin 2 → k))).obj X₀)
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · apply glueSplitFinTwo_hom_ext T.unop.hom
      intro i
      simp only [TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply, TypeCat.ofHom_apply,
        Over.homMk_left, ConcreteCategory.id_apply]
      rw [pullback.lift_fst, pullbackSpecPiIncl_comp_glueSplitFinTwo]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · obtain rfl : j = 0 := Subsingleton.elim j 0
        simp
        rfl
    · simp only [TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply, TypeCat.ofHom_apply,
        Over.homMk_left, pullback.lift_snd, ConcreteCategory.id_apply]
      exact (Over.w v).symm

/-- **Concrete representability witness for a split degree-two cover.** For any commutative ring
`k` and any `Spec k`-scheme `X₀`, the binary product `X₀ ×_{Spec k} X₀` represents the Weil
restriction along `Spec (Fin 2 → k) ⟶ Spec k` of the base change of `X₀`. -/
def weilRestrictionSplitFinTwoIso (k : Type u) [CommRing k] (X₀ : Over (Spec (.of k))) :
    yoneda.obj (Limits.prod X₀ X₀) ≅
      weilRestrictionSchemeFunctor (Spec.algebraMap k (Fin 2 → k))
        ((Over.pullback (Spec.algebraMap k (Fin 2 → k))).obj X₀) :=
  NatIso.ofComponents (weilRestrictionSplitFinTwoIsoApp k X₀) (fun {T₁ T₂} φ ↦ by
    ext (u : T₁.unop ⟶ Limits.prod X₀ X₀)
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · apply glueSplitFinTwo_hom_ext T₂.unop.hom
      intro i
      simp only [TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply,
        weilRestrictionSplitFinTwoIsoApp, TypeCat.ofHom_apply, yoneda_obj_map,
        weilRestrictionSchemeFunctor_map, Over.comp_left, Over.homMk_left, Category.assoc,
        pullback.lift_fst, pullbackSpecPiIncl_comp_glueSplitFinTwo]
      have hcomm : pullbackSpecPiIncl T₂.unop.hom 2 i ≫
            ((Over.pullback (Spec.algebraMap k (Fin 2 → k))).map φ.unop).left =
          φ.unop.left ≫ pullbackSpecPiIncl T₁.unop.hom 2 i := by
        apply pullback.hom_ext
        · simp only [Over.pullback_map_left, Category.assoc, pullback.lift_fst]
          rw [pullbackSpecPiIncl_fst_assoc, pullbackSpecPiIncl_fst, Category.comp_id]
        · simp only [Over.pullback_map_left, Category.assoc, pullback.lift_snd]
          rw [pullbackSpecPiIncl_snd, pullbackSpecPiIncl_snd, Over.w_assoc]
      rw [reassoc_of% hcomm, pullbackSpecPiIncl_comp_glueSplitFinTwo]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · obtain rfl : j = 0 := Subsingleton.elim j 0
        rfl
    · simp only [TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply,
        weilRestrictionSplitFinTwoIsoApp, TypeCat.ofHom_apply, yoneda_obj_map,
        weilRestrictionSchemeFunctor_map, Over.comp_left, Over.homMk_left, Category.assoc,
        pullback.lift_snd, Over.pullback_map_left])

/-- Non-vacuity witness for finite étale Weil-restriction surjectivity: over any field `k`,
pulling back the finite étale degree-two cover `p₂ : Spec (Fin 2 → k) ⟶ Spec k` along itself yields
a surjective morphism whose Weil restriction along `p₂` is represented by
`weilRestrictionSplitFinTwoIso` and is proved surjective by
`surjective_weilRestrictionMap_of_isFinite_etale`. -/
theorem surjective_weilRestrictionMap_splitFinTwo_witness (k : Type u) [Field k] :
    let p₂ : Spec (.of (Fin 2 → k)) ⟶ Spec (.of k) := Spec.algebraMap k (Fin 2 → k)
    let X₀ : Over (Spec (.of k)) := Over.mk p₂
    let Y₀ : Over (Spec (.of k)) := Over.mk (𝟙 (Spec (.of k)))
    let f' : (Over.pullback p₂).obj X₀ ⟶ (Over.pullback p₂).obj Y₀ :=
      (Over.pullback p₂).map (Over.homMk p₂ (Category.comp_id p₂))
    Surjective (weilRestrictionMapOfIso
      (weilRestrictionSplitFinTwoIso k X₀)
      (weilRestrictionSplitFinTwoIso k Y₀) f').left := by
  intro p₂ X₀ Y₀ f'
  have hp₂_fin : IsFinite p₂ :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have hp₂_et : Etale p₂ :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have hp₂_surj : Surjective p₂ := by
    constructor
    intro x
    refine ⟨specPiEval (.of k) 2 0 x, ?_⟩
    have h := congrArg (fun g : Spec (.of k) ⟶ Spec (.of k) ↦ g x)
      (specPiEval_comp_algebraMap (.of k) 2 0)
    simpa [p₂, Scheme.Hom.comp_apply] using h
  have hf'_surj : Surjective f'.left := by
    have hpb : IsPullback f'.left (pullback.fst X₀.hom p₂)
        (pullback.fst Y₀.hom p₂) p₂ := by
      have hsq : f'.left ≫ pullback.fst Y₀.hom p₂ = pullback.fst X₀.hom p₂ ≫ p₂ := by
        simp [f', X₀, Y₀]
      refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hsq) fun s ↦ ?_)
      refine ⟨pullback.lift s.snd (s.fst ≫ pullback.snd Y₀.hom p₂) (by
        have h1 := s.condition
        simp only [X₀, Y₀, Over.mk_hom] at h1 ⊢
        have h2 : pullback.snd (𝟙 (Spec (.of k))) p₂ ≫ p₂ =
            pullback.fst (𝟙 (Spec (.of k))) p₂ := by
          rw [← pullback.condition, Category.comp_id]
        rw [Category.assoc, h2, h1]), ?_, ?_, ?_⟩
      · apply pullback.hom_ext
        · simp only [PullbackCone.mk_fst, Category.assoc, f', Over.pullback_map_left,
            Over.homMk_left, pullback.lift_fst, pullback.lift_fst_assoc]
          exact s.condition.symm
        · simp [f', X₀, Y₀]
      · simp
      · intro l hl1 hl2
        dsimp only [PullbackCone.mk_pt, Over.pullback_obj_left] at l ⊢
        apply pullback.hom_ext
        · simpa using hl2
        · simpa [f', X₀, Y₀] using congrArg (· ≫ pullback.snd Y₀.hom p₂) hl1
    exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) hpb.flip hp₂_surj
  exact surjective_weilRestrictionMap_of_isFinite_etale
    (weilRestrictionSplitFinTwoIso k X₀) (weilRestrictionSplitFinTwoIso k Y₀) f'

end SplitWitness

end

end AlgebraicGeometry
