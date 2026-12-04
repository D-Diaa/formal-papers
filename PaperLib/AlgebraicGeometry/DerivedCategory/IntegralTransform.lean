module

public import PaperLib.AlgebraicGeometry.DerivedCategory.TwistedWeight
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.Triangulated

import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Integral Transform Calculus, Pontryagin Convolution, and Triangulated Duality Pinching

Under standard Lean axioms, categorical infrastructure extending `integralTransformFunctor` from
`PaperLib.AlgebraicGeometry.DerivedCategory.TwistedWeight`, together with triangulated
`t`-structure pinching, filtration induction, and octahedral non-splitting criteria.

## Main declarations

- **Pontryagin convolution**: `AlgebraicGeometry.pontryaginConvolution`,
  `AlgebraicGeometry.pontryaginConvolutionMap`, `AlgebraicGeometry.pontryaginConvolutionIso`,
  `AlgebraicGeometry.pontryaginConvolutionFlipIso`,
  `AlgebraicGeometry.pontryaginConvolutionCommIso`.
- **Integral-transform identities**:
  `AlgebraicGeometry.integralTransformPushforwardIsoPullback`,
  `AlgebraicGeometry.sectionPullbackIntegralTransformIsoPushforward`,
  `AlgebraicGeometry.integralTransformPontryaginIsoTensor`.
- **Triangulated `t`-structure & octahedral tools**:
  `CategoryTheory.ObjectProperty.prop_of_distinguished_filtration`,
  `CategoryTheory.ObjectProperty.prop_last_of_distinguished_filtration`,
  `CategoryTheory.Triangulated.TStructure.mem_heart_of_duality_pinching`,
  `CategoryTheory.Triangulated.TStructure.isLE_last_of_distinguished_filtration`,
  `CategoryTheory.Triangulated.TStructure.isGE_last_of_distinguished_filtration`,
  `CategoryTheory.Triangulated.TStructure.heart_last_of_distinguished_filtration`,
  `CategoryTheory.Triangulated.octahedralDistinguishedTriangle`,
  `CategoryTheory.Triangulated.octahedral_connecting_ne_zero_of_homology`,
  `CategoryTheory.Triangulated.octahedral_connecting_ne_zero_of_not_epi`.
- **Witnesses**: `AlgebraicGeometry.pontryaginConvolution_moduleCatRat_witness`,
  `AlgebraicGeometry.integralTransform_identities_moduleCatRat_witness`,
  `CategoryTheory.Triangulated.TStructure.dualityPinching_derivedRat_witness`,
  `CategoryTheory.Triangulated.TStructure.distinguishedFiltration_derivedInt_witness`,
  `CategoryTheory.Triangulated.octahedral_nonsplitting_derivedInt_witness`.
-/

@[expose] public section

open CategoryTheory Abelian Limits ZeroObject Opposite Pretriangulated Triangulated
open scoped MonoidalCategory TensorProduct

namespace AlgebraicGeometry

/-! ### 1. Pontryagin Convolution Bifunctor -/

section PontryaginConvolution

variable {C C₂ : Type*} [Category* C] [Category* C₂] [MonoidalCategory C₂]

/-- Categorical Pontryagin convolution bifunctor
`(X, Y) ↦ pushMul.obj (pull₁.obj X ⊗ pull₂.obj Y)` associated to pullback functors
`pull₁, pull₂ : C ⥤ C₂` and a multiplication pushforward `pushMul : C₂ ⥤ C`. -/
def pontryaginConvolution (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C) :
    C ⥤ C ⥤ C where
  obj X := pull₂ ⋙ MonoidalCategory.tensorLeft (pull₁.obj X) ⋙ pushMul
  map f :=
    { app Y := pushMul.map (pull₁.map f ▷ pull₂.obj Y)
      naturality {Y₁ Y₂} g := by
        dsimp
        rw [← pushMul.map_comp, ← pushMul.map_comp,
          MonoidalCategory.whisker_exchange] }
  map_id X := by ext Y; simp
  map_comp f₁ f₂ := by ext Y; simp

section PontryaginAPI

variable (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C)

/-- Definitional unfolding of `(pontryaginConvolution pull₁ pull₂ pushMul).obj X`. -/
theorem pontryaginConvolution_def (X : C) :
    (pontryaginConvolution pull₁ pull₂ pushMul).obj X =
      pull₂ ⋙ MonoidalCategory.tensorLeft (pull₁.obj X) ⋙ pushMul := rfl

/-- Object evaluation of `pontryaginConvolution` in both variables. -/
@[simp, grind =] theorem pontryaginConvolution_obj_obj (X Y : C) :
    ((pontryaginConvolution pull₁ pull₂ pushMul).obj X).obj Y =
      pushMul.obj (pull₁.obj X ⊗ pull₂.obj Y) := rfl

/-- Morphism action of `pontryaginConvolution` in the second variable. -/
@[simp, grind =] theorem pontryaginConvolution_obj_map (X : C) {Y₁ Y₂ : C}
    (g : Y₁ ⟶ Y₂) :
    ((pontryaginConvolution pull₁ pull₂ pushMul).obj X).map g =
      pushMul.map (pull₁.obj X ◁ pull₂.map g) := rfl

/-- Morphism action of `pontryaginConvolution` in the first variable at component `Y`. -/
@[simp, grind =] theorem pontryaginConvolution_map_app {X₁ X₂ : C} (f : X₁ ⟶ X₂)
    (Y : C) :
    ((pontryaginConvolution pull₁ pull₂ pushMul).map f).app Y =
      pushMul.map (pull₁.map f ▷ pull₂.obj Y) := rfl

/-- Bifunctorial naturality of `pontryaginConvolution` in both arguments. -/
theorem pontryaginConvolution_naturality {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂)
    (g : Y₁ ⟶ Y₂) :
    ((pontryaginConvolution pull₁ pull₂ pushMul).obj X₁).map g ≫
        ((pontryaginConvolution pull₁ pull₂ pushMul).map f).app Y₂ =
      ((pontryaginConvolution pull₁ pull₂ pushMul).map f).app Y₁ ≫
        ((pontryaginConvolution pull₁ pull₂ pushMul).obj X₂).map g :=
  ((pontryaginConvolution pull₁ pull₂ pushMul).map f).naturality g

end PontryaginAPI

/-- Functoriality of `pontryaginConvolution` with respect to natural transformations
`τ₁ : pull₁ ⟶ pull₁'`, `τ₂ : pull₂ ⟶ pull₂'`, and `τMul : pushMul ⟶ pushMul'`. -/
def pontryaginConvolutionMap {pull₁ pull₁' pull₂ pull₂' : C ⥤ C₂}
    {pushMul pushMul' : C₂ ⥤ C} (τ₁ : pull₁ ⟶ pull₁') (τ₂ : pull₂ ⟶ pull₂')
    (τMul : pushMul ⟶ pushMul') :
    pontryaginConvolution pull₁ pull₂ pushMul ⟶
      pontryaginConvolution pull₁' pull₂' pushMul' where
  app X :=
    { app Y := τMul.app (pull₁.obj X ⊗ pull₂.obj Y) ≫
        pushMul'.map (τ₁.app X ⊗ₘ τ₂.app Y)
      naturality {Y₁ Y₂} g := by
        dsimp
        rw [τMul.naturality_assoc, Category.assoc, ← pushMul'.map_comp,
          ← pushMul'.map_comp, MonoidalCategory.whiskerLeft_comp_tensorHom,
          MonoidalCategory.tensorHom_comp_whiskerLeft, τ₂.naturality] }
  naturality {X₁ X₂} f := by
    ext Y
    dsimp
    rw [τMul.naturality_assoc, Category.assoc, ← pushMul'.map_comp,
      ← pushMul'.map_comp, MonoidalCategory.whiskerRight_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_whiskerRight, τ₁.naturality]

/-- Component evaluation of `pontryaginConvolutionMap`. -/
@[simp, grind =] theorem pontryaginConvolutionMap_app_app
    {pull₁ pull₁' pull₂ pull₂' : C ⥤ C₂} {pushMul pushMul' : C₂ ⥤ C}
    (τ₁ : pull₁ ⟶ pull₁') (τ₂ : pull₂ ⟶ pull₂') (τMul : pushMul ⟶ pushMul')
    (X Y : C) :
    ((pontryaginConvolutionMap τ₁ τ₂ τMul).app X).app Y =
      τMul.app (pull₁.obj X ⊗ pull₂.obj Y) ≫
        pushMul'.map (τ₁.app X ⊗ₘ τ₂.app Y) := rfl

/-- Identity functoriality of `pontryaginConvolutionMap`. -/
@[simp, grind =] theorem pontryaginConvolutionMap_id (pull₁ pull₂ : C ⥤ C₂)
    (pushMul : C₂ ⥤ C) :
    pontryaginConvolutionMap (𝟙 pull₁) (𝟙 pull₂) (𝟙 pushMul) =
      𝟙 (pontryaginConvolution pull₁ pull₂ pushMul) := by
  ext X Y; simp

/-- Composition functoriality of `pontryaginConvolutionMap`. -/
@[simp, grind =] theorem pontryaginConvolutionMap_comp
    {pull₁ pull₁' pull₁'' pull₂ pull₂' pull₂'' : C ⥤ C₂}
    {pushMul pushMul' pushMul'' : C₂ ⥤ C}
    (τ₁ : pull₁ ⟶ pull₁') (τ₁' : pull₁' ⟶ pull₁'')
    (τ₂ : pull₂ ⟶ pull₂') (τ₂' : pull₂' ⟶ pull₂'')
    (τMul : pushMul ⟶ pushMul') (τMul' : pushMul' ⟶ pushMul'') :
    pontryaginConvolutionMap (τ₁ ≫ τ₁') (τ₂ ≫ τ₂') (τMul ≫ τMul') =
      pontryaginConvolutionMap τ₁ τ₂ τMul ≫
        pontryaginConvolutionMap τ₁' τ₂' τMul' := by
  ext X Y; dsimp
  rw [Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom,
    pushMul''.map_comp, ← τMul'.naturality_assoc, Category.assoc]

section PontryaginIso

variable {pull₁ pull₁' pull₂ pull₂' : C ⥤ C₂} {pushMul pushMul' : C₂ ⥤ C}
  (e₁ : pull₁ ≅ pull₁') (e₂ : pull₂ ≅ pull₂') (eMul : pushMul ≅ pushMul')

/-- Natural isomorphism between `pontryaginConvolution` bifunctors induced by
natural isomorphisms `e₁ : pull₁ ≅ pull₁'`, `e₂ : pull₂ ≅ pull₂'`, and
`eMul : pushMul ≅ pushMul'`. -/
def pontryaginConvolutionIso :
    pontryaginConvolution pull₁ pull₂ pushMul ≅
      pontryaginConvolution pull₁' pull₂' pushMul' where
  hom := pontryaginConvolutionMap e₁.hom e₂.hom eMul.hom
  inv := pontryaginConvolutionMap e₁.inv e₂.inv eMul.inv
  hom_inv_id := by
    rw [← pontryaginConvolutionMap_comp, e₁.hom_inv_id, e₂.hom_inv_id,
      eMul.hom_inv_id, pontryaginConvolutionMap_id]
  inv_hom_id := by
    rw [← pontryaginConvolutionMap_comp, e₁.inv_hom_id, e₂.inv_hom_id,
      eMul.inv_hom_id, pontryaginConvolutionMap_id]

/-- Forward component evaluation of `pontryaginConvolutionIso`. -/
@[simp, grind =] theorem pontryaginConvolutionIso_hom_app_app (X Y : C) :
    ((pontryaginConvolutionIso e₁ e₂ eMul).hom.app X).app Y =
      eMul.hom.app (pull₁.obj X ⊗ pull₂.obj Y) ≫
        pushMul'.map (e₁.hom.app X ⊗ₘ e₂.hom.app Y) := rfl

/-- Inverse component evaluation of `pontryaginConvolutionIso`. -/
@[simp, grind =] theorem pontryaginConvolutionIso_inv_app_app (X Y : C) :
    ((pontryaginConvolutionIso e₁ e₂ eMul).inv.app X).app Y =
      eMul.inv.app (pull₁'.obj X ⊗ pull₂'.obj Y) ≫
        pushMul.map (e₁.inv.app X ⊗ₘ e₂.inv.app Y) := rfl

end PontryaginIso

section Braided

variable [BraidedCategory C₂]

/-- In a braided monoidal category `C₂`, braiding induces a canonical natural
isomorphism `pontryaginConvolution pull₁ pull₂ pushMul ≅
(pontryaginConvolution pull₂ pull₁ pushMul).flip`. -/
def pontryaginConvolutionFlipIso (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C) :
    pontryaginConvolution pull₁ pull₂ pushMul ≅
      (pontryaginConvolution pull₂ pull₁ pushMul).flip :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents
      (fun Y ↦ pushMul.mapIso
        (BraidedCategory.braiding (pull₁.obj X) (pull₂.obj Y)))
      (fun {Y₁ Y₂} g ↦ by
        dsimp; rw [← pushMul.map_comp, ← pushMul.map_comp,
          BraidedCategory.braiding_naturality_right]))
    (fun {X₁ X₂} f ↦ by
      ext Y; dsimp [NatIso.ofComponents]
      rw [← pushMul.map_comp, ← pushMul.map_comp,
        BraidedCategory.braiding_naturality_left])

/-- Forward component of `pontryaginConvolutionFlipIso`. -/
@[simp, grind =] theorem pontryaginConvolutionFlipIso_hom_app_app
    (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C) (X Y : C) :
    ((pontryaginConvolutionFlipIso pull₁ pull₂ pushMul).hom.app X).app Y =
      pushMul.map (BraidedCategory.braiding (pull₁.obj X) (pull₂.obj Y)).hom := rfl

/-- Inverse component of `pontryaginConvolutionFlipIso`. -/
@[simp, grind =] theorem pontryaginConvolutionFlipIso_inv_app_app
    (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C) (X Y : C) :
    ((pontryaginConvolutionFlipIso pull₁ pull₂ pushMul).inv.app X).app Y =
      pushMul.map (BraidedCategory.braiding (pull₁.obj X) (pull₂.obj Y)).inv := rfl

/-- **Commutativity of Pontryagin convolution**: when `C₂` is braided and equipped
with a monoidal factor-swap functor `swap : C₂ ⥤ C₂` intertwining `pull₁` with
`pull₂` and leaving `pushMul` invariant (`swap ⋙ pushMul ≅ pushMul`), Pontryagin
convolution is canonically symmetric. -/
def pontryaginConvolutionCommIso (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C)
    (swap : C₂ ⥤ C₂) [swap.Monoidal] (hswap₁ : pull₁ ⋙ swap ≅ pull₂)
    (hswap₂ : pull₂ ⋙ swap ≅ pull₁) (hswapPush : swap ⋙ pushMul ≅ pushMul) :
    pontryaginConvolution pull₁ pull₂ pushMul ≅
      (pontryaginConvolution pull₁ pull₂ pushMul).flip :=
  let eSwap : pontryaginConvolution pull₁ pull₂ pushMul ≅
      pontryaginConvolution (pull₁ ⋙ swap) (pull₂ ⋙ swap) pushMul :=
    NatIso.ofComponents
      (fun X ↦ NatIso.ofComponents
        (fun Y ↦ hswapPush.symm.app (pull₁.obj X ⊗ pull₂.obj Y) ≪≫
          pushMul.mapIso
            (Functor.Monoidal.μIso swap (pull₁.obj X) (pull₂.obj Y)).symm)
        (fun {Y₁ Y₂} g ↦ by
          dsimp
          rw [hswapPush.inv.naturality_assoc]
          dsimp only [Functor.comp_map]
          rw [← pushMul.map_comp, ← Functor.OplaxMonoidal.δ_natural_right,
            pushMul.map_comp, Category.assoc]))
      (fun {X₁ X₂} f ↦ by
        ext Y; dsimp [NatIso.ofComponents]
        rw [hswapPush.inv.naturality_assoc]
        dsimp only [Functor.comp_map]
        rw [← pushMul.map_comp, ← Functor.OplaxMonoidal.δ_natural_left,
          pushMul.map_comp, Category.assoc])
  eSwap ≪≫ pontryaginConvolutionIso hswap₁ hswap₂ (Iso.refl pushMul) ≪≫
    pontryaginConvolutionFlipIso pull₂ pull₁ pushMul

/-- Forward component evaluation of `pontryaginConvolutionCommIso`. -/
@[simp, grind =] theorem pontryaginConvolutionCommIso_hom_app_app
    (pull₁ pull₂ : C ⥤ C₂) (pushMul : C₂ ⥤ C) (swap : C₂ ⥤ C₂) [swap.Monoidal]
    (hswap₁ : pull₁ ⋙ swap ≅ pull₂) (hswap₂ : pull₂ ⋙ swap ≅ pull₁)
    (hswapPush : swap ⋙ pushMul ≅ pushMul) (X Y : C) :
    ((pontryaginConvolutionCommIso pull₁ pull₂ pushMul swap hswap₁ hswap₂
        hswapPush).hom.app X).app Y =
      hswapPush.inv.app (pull₁.obj X ⊗ pull₂.obj Y) ≫
        pushMul.map (Functor.OplaxMonoidal.δ swap (pull₁.obj X) (pull₂.obj Y)) ≫
        pushMul.map (hswap₁.hom.app X ⊗ₘ hswap₂.hom.app Y) ≫
        pushMul.map (BraidedCategory.braiding (pull₂.obj X) (pull₁.obj Y)).hom := by
  dsimp [pontryaginConvolutionCommIso, NatIso.ofComponents]
  simp

end Braided

end PontryaginConvolution

/-! ### 2. Three Fundamental Categorical Theorems for `integralTransformFunctor` -/

section IntegralTransformIdentities

section PushforwardToPullback

variable {C₀ C₁ C₂ C₁₂ : Type*} [Category* C₀] [Category* C₁] [Category* C₂]
  [Category* C₁₂] [MonoidalCategory C₂] [MonoidalCategory C₁₂]
  (pull₁ : C₁ ⥤ C₁₂) (push₂ : C₁₂ ⥤ C₂) (P : C₁₂)
  (pushI : C₀ ⥤ C₁) (pullBase : C₀ ⥤ C₂) (pushJ : C₂ ⥤ C₁₂) (pullJ : C₁₂ ⥤ C₂)
  (hbc : pushI ⋙ pull₁ ≅ pullBase ⋙ pushJ)
  (hproj : pushJ ⋙ MonoidalCategory.tensorRight P ≅
    MonoidalCategory.tensorRight (pullJ.obj P) ⋙ pushJ)
  (hnorm : pullJ.obj P ≅ 𝟙_ C₂) (hcomp : pushJ ⋙ push₂ ≅ 𝟭 C₂)

/-- **Pushforward-to-pullback theorem for `integralTransformFunctor`**: given base change
`pushI ⋙ pull₁ ≅ pullBase ⋙ pushJ`, projection formula
`pushJ ⋙ tensorRight P ≅ tensorRight (pullJ.obj P) ⋙ pushJ`, kernel normalization
`pullJ.obj P ≅ 𝟙_ C₂`, and composition `pushJ ⋙ push₂ ≅ 𝟭 C₂`, the composite
`pushI ⋙ integralTransformFunctor pull₁ push₂ P` is canonically isomorphic to `pullBase`. -/
def integralTransformPushforwardIsoPullback :
    pushI ⋙ integralTransformFunctor pull₁ push₂ P ≅ pullBase :=
  NatIso.ofComponents
    (fun X ↦
      push₂.mapIso (MonoidalCategory.whiskerRightIso (hbc.app X) P) ≪≫
        push₂.mapIso (hproj.app (pullBase.obj X)) ≪≫
        push₂.mapIso (pushJ.mapIso
          (MonoidalCategory.whiskerLeftIso (pullBase.obj X) hnorm ≪≫
            MonoidalCategory.rightUnitor (pullBase.obj X))) ≪≫
        hcomp.app (pullBase.obj X))
    (fun {X Y} f ↦ by
      dsimp
      have h1 : pull₁.map (pushI.map f) ≫ (hbc.app Y).hom =
          (hbc.app X).hom ≫ pushJ.map (pullBase.map f) := hbc.hom.naturality f
      have h2 := hproj.hom.naturality (pullBase.map f)
      have h3 := hcomp.hom.naturality (pullBase.map f)
      dsimp at h2 h3
      simp only [MonoidalCategory.whiskerRightIso_hom, MonoidalCategory.whiskerLeftIso_hom,
        Category.assoc]
      rw [← push₂.map_comp_assoc, ← MonoidalCategory.comp_whiskerRight, h1,
        MonoidalCategory.comp_whiskerRight, push₂.map_comp_assoc]
      congr 1
      rw [← push₂.map_comp_assoc, h2, push₂.map_comp_assoc]
      congr 1
      rw [← push₂.map_comp_assoc, ← pushJ.map_comp,
        ← MonoidalCategory.whisker_exchange_assoc,
        MonoidalCategory.rightUnitor_naturality, ← Category.assoc,
        pushJ.map_comp, push₂.map_comp_assoc, h3])

/-- Component formula for `integralTransformPushforwardIsoPullback.hom`. -/
@[simp, grind =] theorem integralTransformPushforwardIsoPullback_hom_app (X : C₀) :
    (integralTransformPushforwardIsoPullback pull₁ push₂ P pushI pullBase pushJ
        pullJ hbc hproj hnorm hcomp).hom.app X =
      push₂.map (hbc.hom.app X ▷ P) ≫
        push₂.map (hproj.hom.app (pullBase.obj X)) ≫
        push₂.map (pushJ.map (pullBase.obj X ◁ hnorm.hom ≫
          (MonoidalCategory.rightUnitor (pullBase.obj X)).hom)) ≫
        hcomp.hom.app (pullBase.obj X) := rfl

end PushforwardToPullback

section SectionPullback

variable {C₀ C₁ C₂ C₁₂ : Type*} [Category* C₀] [Category* C₁] [Category* C₂]
  [Category* C₁₂] [MonoidalCategory C₁] [MonoidalCategory C₁₂]
  (pull₁ : C₁ ⥤ C₁₂) (push₂ : C₁₂ ⥤ C₂) (P : C₁₂)
  (pullS : C₂ ⥤ C₀) (pullSX : C₁₂ ⥤ C₁) (pushBase : C₁ ⥤ C₀) [pullSX.Monoidal]
  (hbc : push₂ ⋙ pullS ≅ pullSX ⋙ pushBase)
  (hsec : pull₁ ⋙ pullSX ≅ 𝟭 C₁) (hnorm : pullSX.obj P ≅ 𝟙_ C₁)

/-- **Section-pullback / pushforward theorem for `integralTransformFunctor`**: given
base change `push₂ ⋙ pullS ≅ pullSX ⋙ pushBase` for a monoidal functor
`pullSX : C₁₂ ⥤ C₁`, section compatibility `pull₁ ⋙ pullSX ≅ 𝟭 C₁`, and kernel
normalization `pullSX.obj P ≅ 𝟙_ C₁`, the composite
`integralTransformFunctor pull₁ push₂ P ⋙ pullS` is canonically isomorphic to
`pushBase`. -/
def sectionPullbackIntegralTransformIsoPushforward :
    integralTransformFunctor pull₁ push₂ P ⋙ pullS ≅ pushBase :=
  NatIso.ofComponents
    (fun X ↦
      hbc.app (pull₁.obj X ⊗ P) ≪≫
        pushBase.mapIso
          ((Functor.Monoidal.μIso pullSX (pull₁.obj X) P).symm ≪≫
            MonoidalCategory.tensorIso (hsec.app X) hnorm ≪≫
            MonoidalCategory.rightUnitor X))
    (fun {X Y} f ↦ by
      dsimp
      have h1 := hbc.hom.naturality (pull₁.map f ▷ P)
      have h2 := hsec.hom.naturality f
      dsimp at h2
      rw [reassoc_of% h1, ← pushBase.map_comp,
        ← Functor.OplaxMonoidal.δ_natural_left_assoc,
        MonoidalCategory.whiskerRight_comp_tensorHom_assoc, h2,
        ← MonoidalCategory.tensorHom_comp_whiskerRight_assoc,
        MonoidalCategory.rightUnitor_naturality]
      simp only [pushBase.map_comp, Category.assoc])

/-- Component formula for `sectionPullbackIntegralTransformIsoPushforward.hom`. -/
@[simp, grind =] theorem sectionPullbackIntegralTransformIsoPushforward_hom_app
    (X : C₁) :
    (sectionPullbackIntegralTransformIsoPushforward pull₁ push₂ P pullS pullSX
        pushBase hbc hsec hnorm).hom.app X =
      hbc.hom.app (pull₁.obj X ⊗ P) ≫
        pushBase.map (Functor.OplaxMonoidal.δ pullSX (pull₁.obj X) P ≫
          (hsec.hom.app X ⊗ₘ hnorm.hom) ≫ (MonoidalCategory.rightUnitor X).hom) := rfl

end SectionPullback

section PontryaginToTensor

variable {C₁ C₁₁ C₁₂ C₁₁₂ C₂ : Type*}
  [Category* C₁] [Category* C₁₁] [Category* C₁₂] [Category* C₁₁₂] [Category* C₂]
  [MonoidalCategory C₁₁] [MonoidalCategory C₁₂]
  [MonoidalCategory C₁₁₂] [BraidedCategory C₁₁₂] [MonoidalCategory C₂]
  (pull₁ : C₁ ⥤ C₁₂) (push₂ : C₁₂ ⥤ C₂) (P : C₁₂)
  (p₁ p₂ : C₁ ⥤ C₁₁) (pushMul : C₁₁ ⥤ C₁)
  (pull₁₂ : C₁₁ ⥤ C₁₁₂) (pushMul₂ : C₁₁₂ ⥤ C₁₂) (pullMul₂ : C₁₂ ⥤ C₁₁₂)
  (q₁₃ q₂₃ : C₁₂ ⥤ C₁₁₂) (pushDouble : C₁₁₂ ⥤ C₂) [q₁₃.Monoidal] [q₂₃.Monoidal]
  (hbc : pushMul ⋙ pull₁ ≅ pull₁₂ ⋙ pushMul₂)
  (hproj : pushMul₂ ⋙ MonoidalCategory.tensorRight P ≅
    MonoidalCategory.tensorRight (pullMul₂.obj P) ⋙ pushMul₂)
  (hcube : pullMul₂.obj P ≅ q₁₃.obj P ⊗ q₂₃.obj P)
  (hpull : ∀ X Y : C₁,
    pull₁₂.obj (p₁.obj X ⊗ p₂.obj Y) ≅
      q₁₃.obj (pull₁.obj X) ⊗ q₂₃.obj (pull₁.obj Y))
  (hcomp : pushMul₂ ⋙ push₂ ≅ pushDouble)
  (hkunneth : ∀ U V : C₁₂,
    pushDouble.obj (q₁₃.obj U ⊗ q₂₃.obj V) ≅ push₂.obj U ⊗ push₂.obj V)

/-- **Pontryagin-to-tensor intertwining theorem for `integralTransformFunctor`**: in a
braided monoidal ambient category `C₁₁₂`, base change along `pushMul`, projection
formula for `pushMul₂`, the theorem-of-the-cube multiplicative kernel isomorphism
`pullMul₂.obj P ≅ q₁₃.obj P ⊗ q₂₃.obj P`, pullback compatibility, monoidal functors
`q₁₃, q₂₃`, and the Künneth isomorphism intertwine
`integralTransformFunctor pull₁ push₂ P` applied to `pontryaginConvolution p₁ p₂ pushMul`
with the tensor product in `C₂`. -/
def integralTransformPontryaginIsoTensor (X Y : C₁) :
    (integralTransformFunctor pull₁ push₂ P).obj
        (((pontryaginConvolution p₁ p₂ pushMul).obj X).obj Y) ≅
      (integralTransformFunctor pull₁ push₂ P).obj X ⊗
        (integralTransformFunctor pull₁ push₂ P).obj Y :=
  push₂.mapIso (MonoidalCategory.whiskerRightIso (hbc.app (p₁.obj X ⊗ p₂.obj Y)) P) ≪≫
    push₂.mapIso (hproj.app (pull₁₂.obj (p₁.obj X ⊗ p₂.obj Y))) ≪≫
    hcomp.app (pull₁₂.obj (p₁.obj X ⊗ p₂.obj Y) ⊗ pullMul₂.obj P) ≪≫
    pushDouble.mapIso (MonoidalCategory.tensorIso (hpull X Y) hcube) ≪≫
    pushDouble.mapIso
      { hom := MonoidalCategory.tensorμ (q₁₃.obj (pull₁.obj X))
          (q₂₃.obj (pull₁.obj Y)) (q₁₃.obj P) (q₂₃.obj P)
        inv := MonoidalCategory.tensorδ (q₁₃.obj (pull₁.obj X))
          (q₂₃.obj (pull₁.obj Y)) (q₁₃.obj P) (q₂₃.obj P)
        hom_inv_id := MonoidalCategory.tensorμ_tensorδ _ _ _ _
        inv_hom_id := MonoidalCategory.tensorδ_tensorμ _ _ _ _ } ≪≫
    pushDouble.mapIso (MonoidalCategory.tensorIso
      (Functor.Monoidal.μIso q₁₃ (pull₁.obj X) P)
      (Functor.Monoidal.μIso q₂₃ (pull₁.obj Y) P)) ≪≫
    hkunneth (pull₁.obj X ⊗ P) (pull₁.obj Y ⊗ P)

/-- Forward morphism formula for `integralTransformPontryaginIsoTensor`. -/
@[simp, grind =] theorem integralTransformPontryaginIsoTensor_hom (X Y : C₁) :
    (integralTransformPontryaginIsoTensor pull₁ push₂ P p₁ p₂ pushMul pull₁₂
        pushMul₂ pullMul₂ q₁₃ q₂₃ pushDouble hbc hproj hcube hpull hcomp hkunneth
        X Y).hom =
      push₂.map (hbc.hom.app (p₁.obj X ⊗ p₂.obj Y) ▷ P) ≫
        push₂.map (hproj.hom.app (pull₁₂.obj (p₁.obj X ⊗ p₂.obj Y))) ≫
        hcomp.hom.app (pull₁₂.obj (p₁.obj X ⊗ p₂.obj Y) ⊗ pullMul₂.obj P) ≫
        pushDouble.map ((hpull X Y).hom ⊗ₘ hcube.hom) ≫
        pushDouble.map (MonoidalCategory.tensorμ (q₁₃.obj (pull₁.obj X))
          (q₂₃.obj (pull₁.obj Y)) (q₁₃.obj P) (q₂₃.obj P)) ≫
        pushDouble.map (Functor.LaxMonoidal.μ q₁₃ (pull₁.obj X) P ⊗ₘ
          Functor.LaxMonoidal.μ q₂₃ (pull₁.obj Y) P) ≫
        (hkunneth (pull₁.obj X ⊗ P) (pull₁.obj Y ⊗ P)).hom := rfl

end PontryaginToTensor

end IntegralTransformIdentities

end AlgebraicGeometry

/-! ### 3. Triangulated `t`-Structure Pinching, Filtration Induction, and Octahedral Criteria -/

namespace CategoryTheory

namespace ObjectProperty

section Filtration

variable {T : Type*} [Category* T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- **Finite distinguished-triangle filtration induction**: if `P : ObjectProperty T`
is closed under isomorphisms and extensions along distinguished triangles,
`G : Fin (k + 1) → T` is a filtration with distinguished steps
`G i.castSucc ⟶ G i.succ ⟶ Q i ⟶ (G i.castSucc)⟦1⟧`, `P (G 0)` holds, and every
graded piece `Q i` satisfies `P`, then every filtration stage `G j` satisfies `P`. -/
theorem prop_of_distinguished_filtration (P : ObjectProperty T)
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂]
    {k : ℕ} (G : Fin (k + 1) → T) (Q : Fin k → T)
    (f : ∀ i : Fin k, G i.castSucc ⟶ G i.succ)
    (g : ∀ i : Fin k, G i.succ ⟶ Q i)
    (h : ∀ i : Fin k, Q i ⟶ (G i.castSucc)⟦(1 : ℤ)⟧)
    (hdist : ∀ i : Fin k, Triangle.mk (f i) (g i) (h i) ∈ distTriang T)
    (h0 : P (G 0)) (hQ : ∀ i : Fin k, P (Q i)) (j : Fin (k + 1)) : P (G j) := by
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero => exact h0
  | succ m ih =>
    let idx : Fin k := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
    exact P.ext_of_isTriangulatedClosed₂ (Triangle.mk (f idx) (g idx) (h idx)) (hdist idx)
      (ih (Nat.lt_of_succ_lt hm)) (hQ idx)

/-- **Last-stage distinguished-triangle filtration induction**: under the hypotheses of
`prop_of_distinguished_filtration`, the top object `G (Fin.last k)` satisfies `P`. -/
theorem prop_last_of_distinguished_filtration (P : ObjectProperty T)
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂]
    {k : ℕ} (G : Fin (k + 1) → T) (Q : Fin k → T)
    (f : ∀ i : Fin k, G i.castSucc ⟶ G i.succ)
    (g : ∀ i : Fin k, G i.succ ⟶ Q i)
    (h : ∀ i : Fin k, Q i ⟶ (G i.castSucc)⟦(1 : ℤ)⟧)
    (hdist : ∀ i : Fin k, Triangle.mk (f i) (g i) (h i) ∈ distTriang T)
    (h0 : P (G 0)) (hQ : ∀ i : Fin k, P (Q i)) : P (G (Fin.last k)) :=
  P.prop_of_distinguished_filtration G Q f g h hdist h0 hQ (Fin.last k)

end Filtration

end ObjectProperty

namespace Triangulated

namespace TStructure

section DualityPinching

variable {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- **Duality amplitude pinching**: if `D : Tᵒᵖ ⥤ T` maps heart objects to `t.ge 0`,
`X` is `≤ 0`, `D.obj (op X)` lies in the heart (`≤ 0` and `≥ 0`), and
`D.obj (op (D.obj (op X))) ≅ X`, then both `D.obj (op X)` and `X` lie in `t.heart`. -/
theorem mem_heart_of_duality_pinching (t : TStructure T) (D : Tᵒᵖ ⥤ T) (X : T)
    (hX : t.IsLE X 0) (hDX_le : t.IsLE (D.obj (op X)) 0)
    (hDX_ge : t.IsGE (D.obj (op X)) 0) (e : D.obj (op (D.obj (op X))) ≅ X)
    (hD_heart : ∀ Y : T, t.IsLE Y 0 → t.IsGE Y 0 → t.IsGE (D.obj (op Y)) 0) :
    t.heart (D.obj (op X)) ∧ t.heart X := by
  have : t.IsGE (D.obj (op (D.obj (op X)))) 0 :=
    hD_heart (D.obj (op X)) hDX_le hDX_ge
  have hX_ge : t.IsGE X 0 := t.isGE_of_iso e 0
  exact ⟨(t.mem_heart_iff _).mpr ⟨hDX_le, hDX_ge⟩, (t.mem_heart_iff _).mpr ⟨hX, hX_ge⟩⟩

/-- **Duality amplitude pinching (`≤ 0 ↦ ≥ 0` form)**: if `D : Tᵒᵖ ⥤ T` sends
`t.le 0` into `t.ge 0`, both `X` and `D.obj (op X)` are `≤ 0`, and
`D.obj (op (D.obj (op X))) ≅ X`, then both `D.obj (op X)` and `X` lie in `t.heart`. -/
theorem mem_heart_of_duality_pinching_of_le_to_ge (t : TStructure T) (D : Tᵒᵖ ⥤ T)
    (X : T) (hX : t.IsLE X 0) (hDX_le : t.IsLE (D.obj (op X)) 0)
    (e : D.obj (op (D.obj (op X))) ≅ X)
    (hD_le : ∀ Y : T, t.IsLE Y 0 → t.IsGE (D.obj (op Y)) 0) :
    t.heart (D.obj (op X)) ∧ t.heart X :=
  t.mem_heart_of_duality_pinching D X hX hDX_le (hD_le X hX) e fun Y hY _ ↦ hD_le Y hY

/-- **Aisle specialization of distinguished-triangle filtration induction**: if `G 0 ≤ a`
and every graded piece `Q i ≤ a` in a finite distinguished filtration, then
`G (Fin.last k) ≤ a`. -/
theorem isLE_last_of_distinguished_filtration (t : TStructure T) (a : ℤ)
    {k : ℕ} (G : Fin (k + 1) → T) (Q : Fin k → T)
    (f : ∀ i : Fin k, G i.castSucc ⟶ G i.succ)
    (g : ∀ i : Fin k, G i.succ ⟶ Q i)
    (h : ∀ i : Fin k, Q i ⟶ (G i.castSucc)⟦(1 : ℤ)⟧)
    (hdist : ∀ i : Fin k, Triangle.mk (f i) (g i) (h i) ∈ distTriang T)
    (h0 : t.IsLE (G 0) a) (hQ : ∀ i : Fin k, t.IsLE (Q i) a) :
    t.IsLE (G (Fin.last k)) a := by
  have hClosed : (t.le a).IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.mk' fun Δ hΔ h₁ h₃ ↦ by
      rw [t.le_iff_isLE] at h₁ h₃ ⊢; exact t.isLE₂ Δ hΔ a h₁ h₃
  rw [← t.le_iff_isLE]
  exact @ObjectProperty.prop_last_of_distinguished_filtration T _ _ _ _ _ _ (t.le a)
    inferInstance hClosed k G Q f g h hdist ((t.le_iff_isLE (G 0) a).mpr h0)
    fun i ↦ (t.le_iff_isLE (Q i) a).mpr (hQ i)

/-- **Coaisle specialization of distinguished-triangle filtration induction**: if
`G 0 ≥ a` and every graded piece `Q i ≥ a` in a finite distinguished filtration, then
`G (Fin.last k) ≥ a`. -/
theorem isGE_last_of_distinguished_filtration (t : TStructure T) (a : ℤ)
    {k : ℕ} (G : Fin (k + 1) → T) (Q : Fin k → T)
    (f : ∀ i : Fin k, G i.castSucc ⟶ G i.succ)
    (g : ∀ i : Fin k, G i.succ ⟶ Q i)
    (h : ∀ i : Fin k, Q i ⟶ (G i.castSucc)⟦(1 : ℤ)⟧)
    (hdist : ∀ i : Fin k, Triangle.mk (f i) (g i) (h i) ∈ distTriang T)
    (h0 : t.IsGE (G 0) a) (hQ : ∀ i : Fin k, t.IsGE (Q i) a) :
    t.IsGE (G (Fin.last k)) a := by
  have hClosed : (t.ge a).IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.mk' fun Δ hΔ h₁ h₃ ↦ by
      rw [t.ge_iff_isGE] at h₁ h₃ ⊢; exact t.isGE₂ Δ hΔ a h₁ h₃
  rw [← t.ge_iff_isGE]
  exact @ObjectProperty.prop_last_of_distinguished_filtration T _ _ _ _ _ _ (t.ge a)
    inferInstance hClosed k G Q f g h hdist ((t.ge_iff_isGE (G 0) a).mpr h0)
    fun i ↦ (t.ge_iff_isGE (Q i) a).mpr (hQ i)

/-- **Heart specialization of distinguished-triangle filtration induction**: if `G 0`
and every graded piece `Q i` lie in `t.heart`, then `G (Fin.last k)` lies in
`t.heart`. -/
theorem heart_last_of_distinguished_filtration (t : TStructure T)
    {k : ℕ} (G : Fin (k + 1) → T) (Q : Fin k → T)
    (f : ∀ i : Fin k, G i.castSucc ⟶ G i.succ)
    (g : ∀ i : Fin k, G i.succ ⟶ Q i)
    (h : ∀ i : Fin k, Q i ⟶ (G i.castSucc)⟦(1 : ℤ)⟧)
    (hdist : ∀ i : Fin k, Triangle.mk (f i) (g i) (h i) ∈ distTriang T)
    (h0 : t.heart (G 0)) (hQ : ∀ i : Fin k, t.heart (Q i)) :
    t.heart (G (Fin.last k)) :=
  (t.mem_heart_iff _).mpr
    ⟨t.isLE_last_of_distinguished_filtration 0 G Q f g h hdist
      ((t.mem_heart_iff _).mp h0).1 (fun i ↦ ((t.mem_heart_iff _).mp (hQ i)).1),
     t.isGE_last_of_distinguished_filtration 0 G Q f g h hdist
      ((t.mem_heart_iff _).mp h0).2 (fun i ↦ ((t.mem_heart_iff _).mp (hQ i)).2)⟩

end DualityPinching

end TStructure

section OctahedralNonSplitting

variable {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {X Y Z C₁ C₂ C₃ : T} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}

/-- Given an octahedron `o`, if `H : T ⥤ A` is a homological functor into an abelian
category `A` and `IsZero (H.obj C₂)`, then `H.map` sends the octahedral connecting
morphism `w₂₃ ≫ v₁₂⟦1⟧'` to a monomorphism. -/
theorem octahedron_connecting_mono_of_homology {comm : f ≫ g = fg}
    {v₁₂ : Y ⟶ C₁} {w₁₂ : C₁ ⟶ X⟦(1 : ℤ)⟧} {h₁₂ : Triangle.mk f v₁₂ w₁₂ ∈ distTriang T}
    {v₂₃ : Z ⟶ C₃} {w₂₃ : C₃ ⟶ Y⟦(1 : ℤ)⟧} {h₂₃ : Triangle.mk g v₂₃ w₂₃ ∈ distTriang T}
    {v₁₃ : Z ⟶ C₂} {w₁₃ : C₂ ⟶ X⟦(1 : ℤ)⟧} {h₁₃ : Triangle.mk fg v₁₃ w₁₃ ∈ distTriang T}
    (o : Octahedron comm h₁₂ h₂₃ h₁₃)
    {A : Type*} [Category* A] [Abelian A] (H : T ⥤ A) [H.IsHomological]
    (hC₂ : IsZero (H.obj C₂)) : Mono (H.map (w₂₃ ≫ v₁₂⟦(1 : ℤ)⟧')) := by
  have hEx := H.map_distinguished_exact _ (rot_of_distTriang _ o.mem)
  change (ShortComplex.mk (H.map o.m₃) (H.map (w₂₃ ≫ v₁₂⟦(1 : ℤ)⟧')) _).Exact at hEx
  exact hEx.mono_g (hC₂.eq_of_src _ _)

section OctahedralAxiom

variable [IsTriangulated T] (comm : f ≫ g = fg)
  {v₁₂ : Y ⟶ C₁} {w₁₂ : C₁ ⟶ X⟦(1 : ℤ)⟧} (h₁₂ : Triangle.mk f v₁₂ w₁₂ ∈ distTriang T)
  {v₂₃ : Z ⟶ C₃} {w₂₃ : C₃ ⟶ Y⟦(1 : ℤ)⟧} (h₂₃ : Triangle.mk g v₂₃ w₂₃ ∈ distTriang T)
  {v₁₃ : Z ⟶ C₂} {w₁₃ : C₂ ⟶ X⟦(1 : ℤ)⟧} (h₁₃ : Triangle.mk fg v₁₃ w₁₃ ∈ distTriang T)

/-- Distinguished cone triangle `C₁ ⟶ C₂ ⟶ C₃ ⟶ C₁⟦1⟧` extracted from composable
triangles via Mathlib's octahedral axiom `Triangulated.someOctahedron`. -/
noncomputable def octahedralDistinguishedTriangle : Triangle T :=
  (Triangulated.someOctahedron comm h₁₂ h₂₃ h₁₃).triangle

/-- The triangle `octahedralDistinguishedTriangle` is distinguished. -/
theorem octahedralDistinguishedTriangle_distinguished :
    octahedralDistinguishedTriangle comm h₁₂ h₂₃ h₁₃ ∈ distTriang T :=
  (Triangulated.someOctahedron comm h₁₂ h₂₃ h₁₃).mem

/-- Connecting morphism of `octahedralDistinguishedTriangle`. -/
@[simp, grind =] theorem octahedralDistinguishedTriangle_mor₃ :
    (octahedralDistinguishedTriangle comm h₁₂ h₂₃ h₁₃).mor₃ = w₂₃ ≫ v₁₂⟦(1 : ℤ)⟧' := rfl

/-- **Octahedral non-splitting criterion via homological vanishing**: for composable
morphisms `f : X ⟶ Y`, `g : Y ⟶ Z` with `f ≫ g = fg`, if `H : T ⥤ A` is a homological
functor with `IsZero (H.obj C₂)` and `¬ IsZero (H.obj C₃)`, then the octahedral
connecting morphism `w₂₃ ≫ v₁₂⟦1⟧' : C₃ ⟶ C₁⟦1⟧` is nonzero and
`octahedralDistinguishedTriangle` does not split (`¬ IsSplitEpi`). -/
theorem octahedral_connecting_ne_zero_of_homology
    {A : Type*} [Category* A] [Abelian A] (H : T ⥤ A) [H.IsHomological]
    (hC₂ : IsZero (H.obj C₂)) (hC₃ : ¬ IsZero (H.obj C₃)) :
    w₂₃ ≫ v₁₂⟦(1 : ℤ)⟧' ≠ 0 ∧
      ¬ IsSplitEpi (octahedralDistinguishedTriangle comm h₁₂ h₂₃ h₁₃).mor₂ := by
  have hMono := octahedron_connecting_mono_of_homology
    (Triangulated.someOctahedron comm h₁₂ h₂₃ h₁₃) H hC₂
  have hNe : w₂₃ ≫ v₁₂⟦(1 : ℤ)⟧' ≠ 0 := fun hZero ↦ hC₃ <| by
    rw [IsZero.iff_id_eq_zero]
    exact hMono.right_cancellation _ _ (by rw [hZero, H.map_zero, comp_zero, zero_comp])
  refine ⟨hNe, fun hSplit ↦ hNe ?_⟩
  change (octahedralDistinguishedTriangle comm h₁₂ h₂₃ h₁₃).mor₃ = 0
  have hZero := comp_distTriang_mor_zero₂₃ _
    (octahedralDistinguishedTriangle_distinguished comm h₁₂ h₂₃ h₁₃)
  rw [← cancel_epi (octahedralDistinguishedTriangle comm h₁₂ h₂₃ h₁₃).mor₂, hZero, comp_zero]

/-- **General octahedral non-splitting criterion via non-epimorphism**: for any functor
`H : T ⥤ A`, if `¬ Epi (H.map (octahedralDistinguishedTriangle ...).mor₂)`, then the
connecting morphism `w₂₃ ≫ v₁₂⟦1⟧'` is nonzero and the octahedral triangle does not
split. -/
theorem octahedral_connecting_ne_zero_of_not_epi
    {A : Type*} [Category* A] (H : T ⥤ A)
    (hNotEpi : ¬ Epi (H.map (octahedralDistinguishedTriangle comm h₁₂ h₂₃ h₁₃).mor₂)) :
    w₂₃ ≫ v₁₂⟦(1 : ℤ)⟧' ≠ 0 ∧
      ¬ IsSplitEpi (octahedralDistinguishedTriangle comm h₁₂ h₂₃ h₁₃).mor₂ := by
  have hNotSplit : ¬ IsSplitEpi (octahedralDistinguishedTriangle comm h₁₂ h₂₃ h₁₃).mor₂ :=
    fun hSplit ↦ hNotEpi (hSplit.exists_splitEpi.some.map H).epi
  refine ⟨fun hZero ↦ hNotSplit ?_, hNotSplit⟩
  have := Triangle.epi₂ _ (octahedralDistinguishedTriangle_distinguished comm h₁₂ h₂₃ h₁₃) hZero
  exact isSplitEpi_of_epi _

end OctahedralAxiom

end OctahedralNonSplitting

end Triangulated

end CategoryTheory

/-! ### 4. Positive and Negative `[Nontrivial]` Witnesses -/

namespace AlgebraicGeometry

/-- Positive and negative `[Nontrivial]` witnesses for `pontryaginConvolution` and
`pontryaginConvolutionCommIso` on `ModuleCat ℚ`. -/
theorem pontryaginConvolution_moduleCatRat_witness :
    let F := pontryaginConvolution (𝟭 (ModuleCat.{0} ℚ)) (𝟭 (ModuleCat.{0} ℚ))
      (𝟭 (ModuleCat.{0} ℚ))
    let q := ModuleCat.of ℚ ℚ
    let z := ModuleCat.of ℚ PUnit
    Nontrivial ((F.obj q).obj q) ∧ Nonempty (F ≅ F.flip) ∧ Subsingleton ((F.obj q).obj z) := by
  refine ⟨Function.Injective.nontrivial (TensorProduct.lid ℚ ℚ).symm.injective,
    ⟨pontryaginConvolutionCommIso (𝟭 _) (𝟭 _) (𝟭 _) (𝟭 _)
      (Iso.refl _) (Iso.refl _) (Iso.refl _)⟩, ⟨fun a b ↦ ?_⟩⟩
  have hz : ∀ t : ℚ ⊗[ℚ] PUnit, t = 0 := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul x y => rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact (hz a).trans (hz b).symm

/-- Positive and negative `[Nontrivial]` witnesses for the three integral-transform
theorems on `ModuleCat ℚ`: unit kernel `ℚ` instantiates all three identities, whereas
rank-`2` kernel `Fin 2 → ℚ` fails Pontryagin-to-tensor intertwining (`2 ≠ 4`). -/
theorem integralTransform_identities_moduleCatRat_witness :
    let q := ModuleCat.of ℚ ℚ
    let P2 := ModuleCat.of ℚ (Fin 2 → ℚ)
    let idF := 𝟭 (ModuleCat.{0} ℚ)
    Nontrivial q ∧
      Nonempty (idF ⋙ integralTransformFunctor idF idF q ≅ idF) ∧
      Nonempty (integralTransformFunctor idF idF q ⋙ idF ≅ idF) ∧
      Nonempty ((integralTransformFunctor idF idF q).obj
          (((pontryaginConvolution idF idF idF).obj q).obj q) ≅
        (integralTransformFunctor idF idF q).obj q ⊗
          (integralTransformFunctor idF idF q).obj q) ∧
      ¬ Nonempty ((integralTransformFunctor idF idF P2).obj
          (((pontryaginConvolution idF idF idF).obj q).obj q) ≅
        (integralTransformFunctor idF idF P2).obj q ⊗
          (integralTransformFunctor idF idF P2).obj q) := by
  let q := ModuleCat.of ℚ ℚ
  let idF := 𝟭 (ModuleCat.{0} ℚ)
  refine ⟨inferInstance,
    ⟨integralTransformPushforwardIsoPullback idF idF q idF idF idF idF
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)⟩,
    ⟨sectionPullbackIntegralTransformIsoPushforward idF idF q idF idF idF
      (Iso.refl _) (Iso.refl _) (Iso.refl _)⟩,
    ⟨integralTransformPontryaginIsoTensor idF idF q idF idF idF idF idF idF idF idF
      idF (Iso.refl _) (Iso.refl _) (MonoidalCategory.leftUnitor q).symm
      (fun _ _ ↦ Iso.refl _) (Iso.refl _) (fun _ _ ↦ Iso.refl _) q q⟩, ?_⟩
  rintro ⟨e⟩
  have hDim := LinearEquiv.finrank_eq e.toLinearEquiv
  change Module.finrank ℚ ((ℚ ⊗[ℚ] ℚ) ⊗[ℚ] (Fin 2 → ℚ)) =
    Module.finrank ℚ ((ℚ ⊗[ℚ] (Fin 2 → ℚ)) ⊗[ℚ] (ℚ ⊗[ℚ] (Fin 2 → ℚ))) at hDim
  simp only [Module.finrank_tensorProduct, Module.finrank_self, Module.finrank_fin_fun] at hDim
  omega

end AlgebraicGeometry

namespace CategoryTheory.Triangulated

private theorem singleFunctor_zero_module_not_isZero
    (R : Type) [CommRing R] [Nontrivial R] [HasDerivedCategory (ModuleCat.{0} R)] :
    ¬ IsZero ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)) := by
  intro hz
  have hq : IsZero (ModuleCat.of R R) :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} R) 0).app
      (ModuleCat.of R R)).isZero_iff.mp
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) 0).map_isZero hz)
  exact one_ne_zero (congrArg (fun φ ↦ φ (1 : R)) (hq.eq_of_src (𝟙 _) 0))

namespace TStructure

/-- Positive and negative `[Nontrivial]` witnesses for `mem_heart_of_duality_pinching`
on `DerivedCategory (ModuleCat ℚ)`: `ℚ[0]` lies in `t.heart`, whereas `ℚ[0]⟦1⟧` is
`≤ 0` with `D(ℚ[0]⟦1⟧) ∈ t.heart` yet fails `t.IsGE · 0` without double duality. -/
theorem dualityPinching_derivedRat_witness :
    let := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let t : TStructure D := DerivedCategory.TStructure.t
    let X : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    let X' : D := X⟦(1 : ℤ)⟧
    ¬ IsZero X ∧ t.heart X ∧ t.IsLE X' 0 ∧ ¬ t.IsGE X' 0 := by
  let := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  let D := DerivedCategory (ModuleCat.{0} ℚ)
  let t : TStructure D := DerivedCategory.TStructure.t
  let X : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  let dualF : Dᵒᵖ ⥤ D := (Functor.const Dᵒᵖ).obj X
  have hX0 : ¬ IsZero X := singleFunctor_zero_module_not_isZero ℚ
  have hHeart := t.mem_heart_of_duality_pinching dualF X inferInstance
    (inferInstanceAs (t.IsLE X 0)) (inferInstanceAs (t.IsGE X 0)) (Iso.refl X)
    (fun _ _ _ ↦ inferInstanceAs (t.IsGE X 0))
  have : t.IsLE (X⟦(1 : ℤ)⟧) (-1) := t.isLE_shift X 0 1 (-1) (by lia)
  refine ⟨hX0, hHeart.2, t.isLE_of_le _ (-1) 0 (by lia), fun hGE' ↦ hX0 ?_⟩
  have hGE1 : t.IsGE X 1 := (t.isGE_shift_iff X 1 1 0 (by lia)).mp hGE'
  exact t.isZero X 0 1 (by lia)

private noncomputable def intMulShortComplex (n : ℤ) : ShortComplex (ModuleCat.{0} ℤ) :=
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ n)
  ShortComplex.mk f (cokernel.π f) (cokernel.condition f)

private theorem intMulShortComplex_shortExact {n : ℤ} (hn : n ≠ 0) :
    (intMulShortComplex n).ShortExact where
  exact := ShortComplex.exact_cokernel _
  mono_f := by
    dsimp [intMulShortComplex]; rw [ModuleCat.mono_iff_injective]
    intro a b hab; exact mul_left_cancel₀ hn hab
  epi_g := coequalizer.π_epi

/-- Positive and negative `[Nontrivial]` witnesses for
`heart_last_of_distinguished_filtration` on `DerivedCategory (ModuleCat ℤ)`: a `2`-step
filtration with nonzero torsion cones `(coker(×2))[0]` and `(coker(×3))[0]` preserves
`t.heart`, whereas a split extension by `ℤ[0]⟦1⟧` fails `t.IsGE · 0`. -/
theorem distinguishedFiltration_derivedInt_witness :
    let := HasDerivedCategory.standard (ModuleCat.{0} ℤ)
    let D := DerivedCategory (ModuleCat.{0} ℤ)
    let t : TStructure D := DerivedCategory.TStructure.t
    (∃ (G : Fin 3 → D) (Q : Fin 2 → D),
      t.heart (G (Fin.last 2)) ∧ ¬ IsZero (G (Fin.last 2)) ∧ ∀ i, ¬ IsZero (Q i)) ∧
    (∃ (G' : Fin 2 → D) (Q' : Fin 1 → D)
      (f' : ∀ i : Fin 1, G' i.castSucc ⟶ G' i.succ)
      (g' : ∀ i : Fin 1, G' i.succ ⟶ Q' i)
      (h' : ∀ i : Fin 1, Q' i ⟶ (G' i.castSucc)⟦(1 : ℤ)⟧),
      (∀ i, Triangle.mk (f' i) (g' i) (h' i) ∈ distTriang D) ∧
      t.heart (G' 0) ∧ ¬ t.IsGE (G' (Fin.last 1)) 0) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} ℤ)
  let D := DerivedCategory (ModuleCat.{0} ℤ)
  let t : TStructure D := DerivedCategory.TStructure.t
  let SF := DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0
  let Z0 : D := SF.obj (ModuleCat.of ℤ ℤ)
  have hZ0_ne : ¬ IsZero Z0 := singleFunctor_zero_module_not_isZero ℤ
  have hS2 : (intMulShortComplex 2).ShortExact := intMulShortComplex_shortExact (by norm_num)
  have hS3 : (intMulShortComplex 3).ShortExact := intMulShortComplex_shortExact (by norm_num)
  let G : Fin 3 → D := fun _ ↦ Z0
  let Q : Fin 2 → D := fun
    | ⟨0, _⟩ => SF.obj (intMulShortComplex 2).X₃ | ⟨1, _⟩ => SF.obj (intMulShortComplex 3).X₃
  let f : ∀ i : Fin 2, G i.castSucc ⟶ G i.succ := fun
    | ⟨0, _⟩ => SF.map (intMulShortComplex 2).f | ⟨1, _⟩ => SF.map (intMulShortComplex 3).f
  let g : ∀ i : Fin 2, G i.succ ⟶ Q i := fun
    | ⟨0, _⟩ => SF.map (intMulShortComplex 2).g | ⟨1, _⟩ => SF.map (intMulShortComplex 3).g
  let h : ∀ i : Fin 2, Q i ⟶ (G i.castSucc)⟦(1 : ℤ)⟧ :=
    fun | ⟨0, _⟩ => hS2.singleδ | ⟨1, _⟩ => hS3.singleδ
  have hdist : ∀ i : Fin 2, Triangle.mk (f i) (g i) (h i) ∈ distTriang D :=
    fun | ⟨0, _⟩ => hS2.singleTriangle_distinguished | ⟨1, _⟩ => hS3.singleTriangle_distinguished
  have h0Heart : t.heart Z0 := (t.mem_heart_iff _).mpr ⟨inferInstance, inferInstance⟩
  have hQHeart : ∀ i : Fin 2, t.heart (Q i) := fun
    | ⟨0, _⟩ => (t.mem_heart_iff _).mpr ⟨inferInstance, inferInstance⟩
    | ⟨1, _⟩ => (t.mem_heart_iff _).mpr ⟨inferInstance, inferInstance⟩
  have hNZ : ∀ n : ℤ, 1 < n → ¬ IsZero (SF.obj (intMulShortComplex n).X₃) := fun n hn hz ↦ by
    have hq : IsZero (intMulShortComplex n).X₃ :=
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} ℤ) 0).app
        _).isZero_iff.mp ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) 0).map_isZero hz)
    change IsZero (cokernel (intMulShortComplex n).f) at hq
    have hEpi : Epi (intMulShortComplex n).f :=
      Abelian.epi_of_cokernel_π_eq_zero (intMulShortComplex n).f (hq.eq_of_tgt _ 0)
    obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective _).mp hEpi (1 : ℤ)
    change ℤ at x; change n * x = 1 at hx
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨x, hx.symm⟩) with rfl | rfl <;> omega
  let Z1 : D := Z0⟦(1 : ℤ)⟧
  let G' : Fin 2 → D := fun | ⟨0, _⟩ => Z0 | ⟨1, _⟩ => Z0 ⊞ Z1
  refine ⟨⟨G, Q, t.heart_last_of_distinguished_filtration G Q f g h hdist h0Heart hQHeart,
    hZ0_ne, fun | ⟨0, _⟩ => hNZ 2 (by norm_num) | ⟨1, _⟩ => hNZ 3 (by norm_num)⟩,
    ⟨G', fun _ ↦ Z1, fun | ⟨0, _⟩ => biprod.inl, fun | ⟨0, _⟩ => biprod.snd, fun _ ↦ 0,
      fun | ⟨0, _⟩ => binaryBiproductTriangle_distinguished Z0 Z1, h0Heart, fun hGE ↦ hZ0_ne ?_⟩⟩
  have : t.IsLE Z1 (-1) := t.isLE_shift Z0 0 1 (-1) (by lia)
  have hZ1_zero : IsZero Z1 := IsZero.iff_id_eq_zero _ |>.mpr <| by
    rw [← biprod.inr_snd (X := Z0) (Y := Z1),
      t.zero_of_isLE_of_isGE (biprod.inr : Z1 ⟶ Z0 ⊞ Z1) (-1) 0 (by lia) inferInstance hGE,
      zero_comp]
  exact ((shiftFunctor D (-1)).map_isZero hZ1_zero).of_iso ((shiftEquiv D (1 : ℤ)).unitIso.app Z0)

end TStructure

/-- Positive and negative `[Nontrivial]` witnesses for
`octahedral_connecting_ne_zero_of_homology` on `DerivedCategory (ModuleCat ℤ)`: rotating
the Bockstein triangle of `0 ⟶ ℤ --(×2)--> ℤ ⟶ coker(×2) ⟶ 0` gives a non-splitting
octahedral triangle, whereas `f = g = 𝟙 (ℤ[0])` yields the split zero triangle. -/
theorem octahedral_nonsplitting_derivedInt_witness :
    let := HasDerivedCategory.standard (ModuleCat.{0} ℤ)
    let D := DerivedCategory (ModuleCat.{0} ℤ)
    let Z0 : D := (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)
    (∃ (X Y Z C₁ C₂ C₃ : D) (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (comm : f ≫ g = fg)
      (v₁₂ : Y ⟶ C₁) (w₁₂ : C₁ ⟶ X⟦(1 : ℤ)⟧)
      (h₁₂ : Triangle.mk f v₁₂ w₁₂ ∈ distTriang D)
      (v₂₃ : Z ⟶ C₃) (w₂₃ : C₃ ⟶ Y⟦(1 : ℤ)⟧)
      (h₂₃ : Triangle.mk g v₂₃ w₂₃ ∈ distTriang D)
      (v₁₃ : Z ⟶ C₂) (w₁₃ : C₂ ⟶ X⟦(1 : ℤ)⟧)
      (h₁₃ : Triangle.mk fg v₁₃ w₁₃ ∈ distTriang D),
      w₂₃ ≫ v₁₂⟦(1 : ℤ)⟧' ≠ 0 ∧
        ¬ IsSplitEpi (octahedralDistinguishedTriangle comm h₁₂ h₂₃ h₁₃).mor₂) ∧
    (∃ (comm0 : 𝟙 Z0 ≫ 𝟙 Z0 = 𝟙 Z0)
      (h12 : Triangle.mk (𝟙 Z0) (0 : Z0 ⟶ 0) 0 ∈ distTriang D)
      (h23 : Triangle.mk (𝟙 Z0) (0 : Z0 ⟶ 0) 0 ∈ distTriang D)
      (h13 : Triangle.mk (𝟙 Z0) (0 : Z0 ⟶ 0) 0 ∈ distTriang D),
      (0 : (0 : D) ⟶ Z0⟦(1 : ℤ)⟧) ≫ (0 : Z0 ⟶ (0 : D))⟦(1 : ℤ)⟧' = 0 ∧
        IsSplitEpi (octahedralDistinguishedTriangle comm0 h12 h23 h13).mor₂) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} ℤ)
  let D := DerivedCategory (ModuleCat.{0} ℤ)
  let SF := DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0
  let Z0 : D := SF.obj (ModuleCat.of ℤ ℤ)
  let S2 := TStructure.intMulShortComplex 2
  have hS2 : S2.ShortExact := TStructure.intMulShortComplex_shortExact (by norm_num)
  let X : D := SF.obj S2.X₃
  let Y : D := Z0⟦(1 : ℤ)⟧
  have hT1 : hS2.singleTriangle.rotate.rotate ∈ distTriang D :=
    rot_of_distTriang _ (rot_of_distTriang _ hS2.singleTriangle_distinguished)
  have hC2 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) (-2)).obj (X⟦(1 : ℤ)⟧)) :=
    have : DerivedCategory.TStructure.t.IsGE (X⟦(1 : ℤ)⟧) (-1) :=
      DerivedCategory.TStructure.t.isGE_shift X 0 1 (-1) (by lia)
    DerivedCategory.isZero_of_isGE (X⟦(1 : ℤ)⟧) (-1) (-2) (by lia)
  have hC3 : ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) (-2)).obj
      (Y⟦(1 : ℤ)⟧)) := by
    intro hz
    let F := DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) 0
    have hShiftIso : (F.shift (-2)).obj (Y⟦(1 : ℤ)⟧) ≅ F.obj Z0 :=
      ((F.isoShift (-2)).app (Y⟦(1 : ℤ)⟧)).symm ≪≫
        F.mapIso ((shiftFunctor D (-2)).mapIso ((shiftFunctorAdd D (1 : ℤ) (1 : ℤ)).symm.app Z0) ≪≫
          (shiftFunctorCompIsoId D (2 : ℤ) (-2 : ℤ) (by lia)).app Z0)
    have hq : IsZero (ModuleCat.of ℤ ℤ) :=
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} ℤ) 0).app
        _).isZero_iff.mp (hz.of_iso hShiftIso.symm)
    exact one_ne_zero (congrArg (fun φ ↦ φ (1 : ℤ)) (hq.eq_of_src (𝟙 _) 0))
  have hOct := octahedral_connecting_ne_zero_of_homology
    (comm := (comp_zero : hS2.singleδ ≫ (0 : Y ⟶ 0) = 0))
    hT1 (contractible_distinguished₂ Y) (contractible_distinguished₂ X)
    (DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) (-2)) hC2 hC3
  refine ⟨⟨X, Y, 0, Y, X⟦(1 : ℤ)⟧, Y⟦(1 : ℤ)⟧, hS2.singleδ, 0, 0, comp_zero,
    -(SF.map S2.f)⟦(1 : ℤ)⟧', -(SF.map S2.g)⟦(1 : ℤ)⟧', hT1,
    0, 𝟙 (Y⟦(1 : ℤ)⟧), contractible_distinguished₂ Y,
    0, 𝟙 (X⟦(1 : ℤ)⟧), contractible_distinguished₂ X, hOct⟩,
    Category.comp_id (𝟙 Z0), contractible_distinguished Z0, contractible_distinguished Z0,
    contractible_distinguished Z0, by simp, ⟨0, (isZero_zero D).eq_of_src _ _⟩⟩

end CategoryTheory.Triangulated
