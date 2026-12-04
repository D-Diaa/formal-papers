module

public import PaperLib.CategoryTheory.Monoidal.SeparableAlgebra
public import PaperLib.Algebra.Module.ExactModuleCategories.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.CategoryTheory.Monoidal.Action.Colimits
public import TauCeti.CategoryTheory.Monoidal.Mod.InternalHom
public import TauCeti.CategoryTheory.Semisimple.Finite
public import TauCeti.RingTheory.TrivSqZeroExt

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Semisimple
import TauCeti.CategoryTheory.Monoidal.Mod.Colimits
import TauCeti.CategoryTheory.Monoidal.Mod.Limits
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Linear, Abelian, and Semisimple Module Categories over Algebra Objects

Let a monoidal category `C` act on the left on a category `D`, and let `A` be a monoid (algebra)
object in `C`. This module develops the linear, homological, abelian, and semisimple structure of
the category `Mod D A` of internal left `A`-modules in `D`, together with the canonical right
`C`-action (and left `Cᴹᵒᵖ`-action) on `Mod C A` and categorical Maschke consequences for separable
algebra objects:

- Preadditive and `R`-linear morphism structures on `Mod D A` induced along the faithful forgetful
  functor `Mod.forget A : Mod D A ⥤ D` when `actionLeft D A` is additive or `R`-linear
  (`PaperLib.CategoryTheory.Mod.instPreadditive`, `PaperLib.CategoryTheory.Mod.instLinear`,
  `PaperLib.CategoryTheory.Mod.forgetHomLinearMap`), additivity and `R`-linearity of
  `TauCeti.freeMod A`, and the canonical right `C`-module category action
  `PaperLib.CategoryTheory.Mod.instMonoidalRightAction` and left `Cᴹᵒᵖ`-action
  `PaperLib.CategoryTheory.Mod.instMonoidalLeftActionMop` on `Mod C A`.
- Faithfulness and conservativity of `Mod.forget A`
  (`PaperLib.CategoryTheory.Mod.instFaithfulForgetAction`,
  `PaperLib.CategoryTheory.Mod.isIso_of_isIso_hom`,
  `PaperLib.CategoryTheory.Mod.isIso_iff_isIso_hom`,
  `PaperLib.CategoryTheory.Mod.instReflectsIsomorphismsForget`,
  `PaperLib.CategoryTheory.Mod.mono_of_mono_hom`, `PaperLib.CategoryTheory.Mod.epi_of_epi_hom`,
  `PaperLib.CategoryTheory.Mod.mono_iff_mono_hom`, `PaperLib.CategoryTheory.Mod.epi_iff_epi_hom`),
  Hom-finiteness and dimension bounds over a division ring
  (`PaperLib.CategoryTheory.Mod.instFiniteDimensionalHom`,
  `PaperLib.CategoryTheory.Mod.finrank_hom_le`), zero objects, finite biproducts, exactness of
  `Mod.forget A`, and the abelian category structure `PaperLib.CategoryTheory.Mod.instAbelian` when
  `D` is abelian and `actionLeft D A` is additive and preserves finite colimits (automatic in
  left-rigid/rigid monoidal categories).
- General finiteness transfer of `TauCeti.SimpleClasses` along a faithful right adjoint between
  finite semisimple abelian categories
  (`PaperLib.CategoryTheory.Functor.finite_simpleClasses_of_faithful_rightAdjoint`), yielding
  finite semisimplicity, finiteness of simple module isomorphism classes
  (`PaperLib.CategoryTheory.Mod.finite_simpleClasses`), and exactness over `Cᴹᵒᵖ`
  (`PaperLib.CategoryTheory.Mod.instIsExactModuleCategoryMop`) for `Mod C A` when `A` is separable.
- Internal monoid structure `PaperLib.FGModuleCat.monObjOfAlgebra` for finite `R`-algebras in
  `FGModuleCat R` with separability transfer along `forget₂`, and concrete `[Nontrivial]` positive
  and negative separation witnesses in `FGModuleCat ℚ` (`ℚ × ℚ` vs. `DualNumber ℚ`).

## Main definitions

- `PaperLib.CategoryTheory.Mod.instPreadditive`, `PaperLib.CategoryTheory.Mod.instLinear`,
  `PaperLib.CategoryTheory.Mod.forgetHomLinearMap`: preadditive and `R`-linear structures on
  `Mod D A` and bundled `R`-linear forgetful map on morphisms.
- `PaperLib.CategoryTheory.Mod.tensorLeftAssocIso`,
  `PaperLib.CategoryTheory.Mod.instMonoidalRightAction`,
  `PaperLib.CategoryTheory.Mod.instMonoidalLeftActionMop`: canonical right `C`-action and left
  `Cᴹᵒᵖ`-action on `Mod C A`.
- `PaperLib.CategoryTheory.Mod.instAbelian`: abelian category structure on `Mod D A`.
- `PaperLib.FGModuleCat.monObjOfAlgebra`: internal monoid object in `FGModuleCat R` associated to a
  finite `R`-algebra.

## Main results

- `PaperLib.CategoryTheory.Mod.instFaithfulForgetAction`,
  `PaperLib.CategoryTheory.Mod.instReflectsIsomorphismsForget`,
  `PaperLib.CategoryTheory.Mod.isIso_iff_isIso_hom`,
  `PaperLib.CategoryTheory.Mod.mono_iff_mono_hom`, `PaperLib.CategoryTheory.Mod.epi_iff_epi_hom`:
  faithfulness and conservativity of `Mod.forget A`.
- `PaperLib.CategoryTheory.Mod.instFiniteDimensionalHom`,
  `PaperLib.CategoryTheory.Mod.finrank_hom_le`, `PaperLib.CategoryTheory.Mod.instHasZeroObject`,
  `PaperLib.CategoryTheory.Mod.instHasFiniteBiproducts`,
  `PaperLib.CategoryTheory.Mod.preservesFiniteLimitsForget`,
  `PaperLib.CategoryTheory.Mod.preservesFiniteColimitsForget`: Hom-finiteness, limits, and colimits
  of `Mod D A`.
- `PaperLib.CategoryTheory.Functor.finite_simpleClasses_of_faithful_rightAdjoint`,
  `PaperLib.CategoryTheory.Mod.finite_simpleClasses`,
  `PaperLib.CategoryTheory.Mod.instIsExactModuleCategoryMop`,
  `PaperLib.CategoryTheory.Mod.finite_simpleClasses_of_leftRigid`,
  `PaperLib.CategoryTheory.Mod.isExactModuleCategoryMop_of_leftRigid`: finiteness of simple classes
  and `Cᴹᵒᵖ`-exactness of `Mod C A` over a separable algebra object.
- `PaperLib.FGModuleCat.isSeparableMonObj_iff_moduleCat`,
  `PaperLib.FGModuleCat.isSeparableMonObj_prod`,
  `PaperLib.FGModuleCat.not_isSeparableMonObj_dualNumber`,
  `PaperLib.FGModuleCat.not_isFiniteSemisimpleCategory_mod_dualNumber`: finite-module algebra
  bridge and `[Nontrivial]` separation witnesses over `ℚ`.

## References

- P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, American Mathematical Society, 2015, ISBN 978-1-4704-3441-0.
- V. Ostrik, *Module categories, weak Hopf algebras and modular invariants*, Transformation Groups
  8 (2003), 177–206, DOI 10.1007/s00031-003-0515-6.
-/

public section

universe v₁ v₂ u₁ u₂

namespace PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction

open _root_.CategoryTheory MonoidalCategory Limits MonObj MonoidalLeftAction

section SelfActionInstances

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- For the regular left self-action of a monoidal preadditive category `C` on itself, each action
functor `actionLeft C X` is additive. -/
scoped instance instAdditiveActionLeftSelf
    [Preadditive C] [MonoidalPreadditive C] (X : C) :
    (actionLeft C X).Additive where
  map_add {_ _ _ _} := MonoidalPreadditive.whiskerLeft_add _ _

/-- For the regular left self-action of a monoidal `R`-linear category `C` on itself, each action
functor `actionLeft C X` is `R`-linear. -/
scoped instance instLinearActionLeftSelf
    {R : Type*} [Semiring R] [Preadditive C] [Linear R C] [MonoidalPreadditive C]
    [MonoidalLinear R C] (X : C) :
    (actionLeft C X).Linear R where
  map_smul {Y Z} f r := MonoidalLinear.whiskerLeft_smul X (Y := Y) (Z := Z) r f

end SelfActionInstances

end PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace PaperLib.CategoryTheory.Mod

open _root_.CategoryTheory MonoidalCategory Limits MonObj MonoidalLeftAction MonoidalRightAction
open _root_.CategoryTheory.Mod
open scoped MonObj ModObj MonoidalLeftAction MonoidalRightAction ZeroObject

section Conservativity

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D] {A : C} [MonObj A]

/-- The forgetful functor `Mod.forget A : Mod D A ⥤ D` is faithful: morphisms of `A`-modules are
determined by their underlying morphisms in `D`. -/
scoped instance instFaithfulForgetAction : (forget (D := D) A).Faithful where
  map_injective h := hom_ext _ _ h

/-- A morphism of left `A`-modules in `D` whose underlying morphism in `D` is an isomorphism is
itself an isomorphism in `Mod D A`. -/
theorem isIso_of_isIso_hom {M N : _root_.CategoryTheory.Mod D A} (f : M ⟶ N) [IsIso f.hom] :
    IsIso f := by
  refine ⟨⟨Hom.mk' (inv f.hom) ?_, by ext; simp, by ext; simp⟩⟩
  rw [← cancel_mono f.hom, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  calc
    γ[A, N.X] = 𝟙 (A ⊙ₗ N.X) ≫ γ[A, N.X] := (Category.id_comp _).symm
    _ = (A ⊴ₗ inv f.hom ≫ A ⊴ₗ f.hom) ≫ γ[A, N.X] := by
        rw [← MonoidalLeftAction.actionHomRight_comp, IsIso.inv_hom_id,
          MonoidalLeftAction.actionHomRight_id]
    _ = A ⊴ₗ inv f.hom ≫ (A ⊴ₗ f.hom ≫ γ[A, N.X]) := Category.assoc _ _ _
    _ = A ⊴ₗ inv f.hom ≫ (γ[A, M.X] ≫ f.hom) := by
        rw [← IsModHom.smul_hom (A := A) (f := f.hom)]
    _ = A ⊴ₗ inv f.hom ≫ γ[A, M.X] ≫ f.hom := rfl

/-- A morphism `f` in `Mod D A` is an isomorphism if and only if its underlying morphism `f.hom` in
`D` is an isomorphism. -/
@[grind =]
theorem isIso_iff_isIso_hom {M N : _root_.CategoryTheory.Mod D A} (f : M ⟶ N) :
    IsIso f ↔ IsIso f.hom :=
  ⟨fun _ ↦ inferInstanceAs (IsIso ((forget (D := D) A).map f)), fun _ ↦ isIso_of_isIso_hom f⟩

/-- The forgetful functor `Mod.forget A : Mod D A ⥤ D` is conservative (reflects isomorphisms). -/
scoped instance instReflectsIsomorphismsForget : (forget (D := D) A).ReflectsIsomorphisms where
  reflects f (_ : IsIso ((forget A).map f)) :=
    have : IsIso f.hom := ‹IsIso ((forget A).map f)›
    isIso_of_isIso_hom f

/-- A morphism in `Mod D A` is a monomorphism whenever its underlying morphism in `D` is a
monomorphism. -/
theorem mono_of_mono_hom {M N : _root_.CategoryTheory.Mod D A} (f : M ⟶ N) [hf : Mono f.hom] :
    Mono f :=
  (forget (D := D) A).mono_of_mono_map hf

/-- A morphism in `Mod D A` is an epimorphism whenever its underlying morphism in `D` is an
epimorphism. -/
theorem epi_of_epi_hom {M N : _root_.CategoryTheory.Mod D A} (f : M ⟶ N) [hf : Epi f.hom] :
    Epi f :=
  (forget (D := D) A).epi_of_epi_map hf

/-- When `Mod.forget A` preserves monomorphisms (automatic when `D = C` or when `D` has pullbacks),
a morphism in `Mod D A` is a monomorphism if and only if its underlying morphism in `D` is a
monomorphism. -/
@[grind =]
theorem mono_iff_mono_hom [(forget (D := D) A).PreservesMonomorphisms]
    {M N : _root_.CategoryTheory.Mod D A} (f : M ⟶ N) : Mono f ↔ Mono f.hom :=
  ⟨fun _ ↦ inferInstanceAs (Mono ((forget (D := D) A).map f)), fun _ ↦ mono_of_mono_hom f⟩

/-- When `Mod.forget A` preserves epimorphisms (automatic when `D` has pushouts preserved by
`actionLeft D A`), a morphism in `Mod D A` is an epimorphism if and only if its underlying morphism
in `D` is an epimorphism. -/
@[grind =]
theorem epi_iff_epi_hom [(forget (D := D) A).PreservesEpimorphisms]
    {M N : _root_.CategoryTheory.Mod D A} (f : M ⟶ N) : Epi f ↔ Epi f.hom :=
  ⟨fun _ ↦ inferInstanceAs (Epi ((forget (D := D) A).map f)), fun _ ↦ epi_of_epi_hom f⟩

end Conservativity

section ActionAdditiveHelpers

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]

private lemma actionHomRight_zero [Preadditive D] (A : C) [(actionLeft D A).Additive]
    (X Y : D) : (A ⊴ₗ (0 : X ⟶ Y)) = 0 :=
  (actionLeft D A).map_zero X Y

private lemma actionHomRight_add [Preadditive D] (A : C) [(actionLeft D A).Additive]
    {X Y : D} (f g : X ⟶ Y) :
    (A ⊴ₗ (f + g)) = (A ⊴ₗ f) + (A ⊴ₗ g) :=
  (actionLeft D A).map_add

private lemma actionHomRight_neg [Preadditive D] (A : C) [(actionLeft D A).Additive]
    {X Y : D} (f : X ⟶ Y) :
    (A ⊴ₗ (-f)) = -(A ⊴ₗ f) :=
  (actionLeft D A).map_neg

private lemma actionHomRight_sub [Preadditive D] (A : C) [(actionLeft D A).Additive]
    {X Y : D} (f g : X ⟶ Y) :
    (A ⊴ₗ (f - g)) = (A ⊴ₗ f) - (A ⊴ₗ g) :=
  (actionLeft D A).map_sub

private lemma actionHomRight_nsmul [Preadditive D] (A : C) [(actionLeft D A).Additive]
    {X Y : D} (n : ℕ) (f : X ⟶ Y) :
    (A ⊴ₗ (n • f)) = n • (A ⊴ₗ f) :=
  (actionLeft D A).map_nsmul

private lemma actionHomRight_zsmul [Preadditive D] (A : C) [(actionLeft D A).Additive]
    {X Y : D} (n : ℤ) (f : X ⟶ Y) :
    (A ⊴ₗ (n • f)) = n • (A ⊴ₗ f) :=
  (actionLeft D A).map_zsmul

end ActionAdditiveHelpers

section Preadditive

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D] [Preadditive D]
  {A : C} [MonObj A] [(actionLeft D A).Additive]

/-- The zero morphism between left `A`-modules in `D`, given by `0` on underlying objects. -/
scoped instance instZeroHom (M N : _root_.CategoryTheory.Mod D A) : Zero (M ⟶ N) where
  zero := Hom.mk' 0 (by rw [Limits.comp_zero, actionHomRight_zero A, Limits.zero_comp])

/-- Addition of morphisms of left `A`-modules in `D`, computed on underlying morphisms. -/
scoped instance instAddHom (M N : _root_.CategoryTheory.Mod D A) : Add (M ⟶ N) where
  add f g := Hom.mk' (f.hom + g.hom) (by
    rw [Preadditive.comp_add, actionHomRight_add A, Preadditive.add_comp,
      IsModHom.smul_hom, IsModHom.smul_hom])

/-- Negation of morphisms of left `A`-modules in `D`, computed on underlying morphisms. -/
scoped instance instNegHom (M N : _root_.CategoryTheory.Mod D A) : Neg (M ⟶ N) where
  neg f := Hom.mk' (-f.hom) (by
    rw [Preadditive.comp_neg, actionHomRight_neg A, Preadditive.neg_comp, IsModHom.smul_hom])

/-- Subtraction of morphisms of left `A`-modules in `D`, computed on underlying morphisms. -/
scoped instance instSubHom (M N : _root_.CategoryTheory.Mod D A) : Sub (M ⟶ N) where
  sub f g := Hom.mk' (f.hom - g.hom) (by
    rw [Preadditive.comp_sub, actionHomRight_sub A, Preadditive.sub_comp,
      IsModHom.smul_hom, IsModHom.smul_hom])

/-- Natural-number scalar multiplication on morphisms of left `A`-modules in `D`. -/
scoped instance instSMulNatHom (M N : _root_.CategoryTheory.Mod D A) : SMul ℕ (M ⟶ N) where
  smul n f := Hom.mk' (n • f.hom) (by
    rw [Preadditive.comp_nsmul, actionHomRight_nsmul A, Preadditive.nsmul_comp,
      IsModHom.smul_hom])

/-- Integer scalar multiplication on morphisms of left `A`-modules in `D`. -/
scoped instance instSMulIntHom (M N : _root_.CategoryTheory.Mod D A) : SMul ℤ (M ⟶ N) where
  smul n f := Hom.mk' (n • f.hom) (by
    rw [Preadditive.comp_zsmul, actionHomRight_zsmul A, Preadditive.zsmul_comp,
      IsModHom.smul_hom])

/-- The underlying morphism of `0 : M ⟶ N` in `Mod D A` is `0 : M.X ⟶ N.X`. -/
@[simp, grind =]
theorem zero_hom (M N : _root_.CategoryTheory.Mod D A) : (0 : M ⟶ N).hom = 0 := rfl

/-- The underlying morphism of `f + g` in `Mod D A` is `f.hom + g.hom`. -/
@[simp, grind =]
theorem add_hom {M N : _root_.CategoryTheory.Mod D A} (f g : M ⟶ N) :
    (f + g).hom = f.hom + g.hom := rfl

/-- The underlying morphism of `-f` in `Mod D A` is `-f.hom`. -/
@[simp, grind =]
theorem neg_hom {M N : _root_.CategoryTheory.Mod D A} (f : M ⟶ N) : (-f).hom = -f.hom := rfl

/-- The underlying morphism of `f - g` in `Mod D A` is `f.hom - g.hom`. -/
@[simp, grind =]
theorem sub_hom {M N : _root_.CategoryTheory.Mod D A} (f g : M ⟶ N) :
    (f - g).hom = f.hom - g.hom := rfl

/-- The underlying morphism of `n • f` (`n : ℕ`) in `Mod D A` is `n • f.hom`. -/
@[simp, grind =]
theorem nsmul_hom {M N : _root_.CategoryTheory.Mod D A} (n : ℕ) (f : M ⟶ N) :
    (n • f).hom = n • f.hom := rfl

/-- The underlying morphism of `n • f` (`n : ℤ`) in `Mod D A` is `n • f.hom`. -/
@[simp, grind =]
theorem zsmul_hom {M N : _root_.CategoryTheory.Mod D A} (n : ℤ) (f : M ⟶ N) :
    (n • f).hom = n • f.hom := rfl

/-- When `D` is preadditive and `actionLeft D A` is additive, `Mod D A` is preadditive with
morphism addition computed in `D`. -/
scoped instance instPreadditive : Preadditive (_root_.CategoryTheory.Mod D A) where
  homGroup M N :=
    (forget (D := D) A).map_injective.addCommGroup _ (zero_hom M N) add_hom neg_hom sub_hom
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  add_comp _ _ _ _ _ _ := by ext; exact Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := by ext; exact Preadditive.comp_add _ _ _ _ _ _

/-- The forgetful functor `Mod.forget A : Mod D A ⥤ D` is additive. -/
scoped instance instAdditiveForget : (forget (D := D) A).Additive where

/-- The underlying morphism of a finite sum `∑ i ∈ s, f i` in `Mod D A` is `∑ i ∈ s, (f i).hom`. -/
@[simp, grind =]
theorem sum_hom {M N : _root_.CategoryTheory.Mod D A} {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  (forget (D := D) A).map_sum f s

end Preadditive

section Linear

variable {R : Type*} [Semiring R]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D] [Preadditive D] [Linear R D]
  {A : C} [MonObj A] [(actionLeft D A).Additive] [(actionLeft D A).Linear R]

/-- When `D` is `R`-linear and `actionLeft D A` is additive and `R`-linear, `Mod D A` is an
`R`-linear category with scalar multiplication computed on underlying morphisms in `D`. -/
scoped instance instLinear : Linear R (_root_.CategoryTheory.Mod D A) where
  homModule M N :=
    { smul r f := Hom.mk' (r • f.hom) (by
        have hsmul : (A ⊴ₗ (r • f.hom)) = r • (A ⊴ₗ f.hom) := (actionLeft D A).map_smul r f.hom
        rw [Linear.comp_smul, hsmul, Linear.smul_comp, IsModHom.smul_hom])
      one_smul _ := by ext; exact one_smul _ _
      mul_smul _ _ _ := by ext; exact mul_smul _ _ _
      smul_zero _ := by ext; exact smul_zero _
      smul_add _ _ _ := by ext; exact smul_add _ _ _
      add_smul _ _ _ := by ext; exact add_smul _ _ _
      zero_smul _ := by ext; exact zero_smul _ _ }
  smul_comp _ _ _ _ _ _ := by ext; exact Linear.smul_comp _ _ _ _ _ _
  comp_smul _ _ _ _ _ _ := by ext; exact Linear.comp_smul _ _ _ _ _ _

/-- The underlying morphism of `r • f` (`r : R`) in `Mod D A` is `r • f.hom`. -/
@[simp, grind =]
theorem smul_hom {M N : _root_.CategoryTheory.Mod D A} (r : R) (f : M ⟶ N) :
    (r • f).hom = r • f.hom := rfl

/-- The forgetful functor `Mod.forget A : Mod D A ⥤ D` is `R`-linear. -/
scoped instance instLinearForget : (forget (D := D) A).Linear R where

variable (R A) in
/-- The bundled `R`-linear map `(M ⟶ N) →ₗ[R] (M.X ⟶ N.X)` forgetting the `A`-module equivariance
of a morphism in `Mod D A`. -/
@[expose]
def forgetHomLinearMap (M N : _root_.CategoryTheory.Mod D A) : (M ⟶ N) →ₗ[R] (M.X ⟶ N.X) where
  toFun f := f.hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `PaperLib.CategoryTheory.Mod.forgetHomLinearMap`. -/
theorem forgetHomLinearMap_def (M N : _root_.CategoryTheory.Mod D A) :
    forgetHomLinearMap R A M N =
      { toFun := fun f : M ⟶ N ↦ f.hom
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } :=
  rfl

/-- Evaluating `PaperLib.CategoryTheory.Mod.forgetHomLinearMap R A M N` on `f` returns the
underlying morphism `f.hom`. -/
@[simp, grind =]
theorem forgetHomLinearMap_apply {M N : _root_.CategoryTheory.Mod D A} (f : M ⟶ N) :
    forgetHomLinearMap R A M N f = f.hom :=
  rfl

/-- `PaperLib.CategoryTheory.Mod.forgetHomLinearMap` is injective: `A`-module morphisms are
determined by their underlying morphisms in `D`. -/
theorem forgetHomLinearMap_injective (M N : _root_.CategoryTheory.Mod D A) :
    Function.Injective (forgetHomLinearMap R A M N) :=
  fun _ _ h ↦ hom_ext _ _ h

end Linear

section HomFinite

variable {k : Type*} [DivisionRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D] [Preadditive D] [Linear k D]
  {A : C} [MonObj A] [(actionLeft D A).Additive] [(actionLeft D A).Linear k]

/-- Over a division ring `k`, each morphism space `M ⟶ N` in `Mod D A` is finite-dimensional
whenever the underlying morphism space `M.X ⟶ N.X` in `D` is finite-dimensional. -/
scoped instance instFiniteDimensionalHom (M N : _root_.CategoryTheory.Mod D A)
    [FiniteDimensional k (M.X ⟶ N.X)] :
    FiniteDimensional k (M ⟶ N) :=
  FiniteDimensional.of_injective (forgetHomLinearMap k A M N)
    (forgetHomLinearMap_injective (R := k) M N)

variable (k) in
/-- Over a division ring `k`, if `M.X ⟶ N.X` is finite-dimensional, the dimension of the space of
left `A`-module morphisms `M ⟶ N` is at most the dimension of `M.X ⟶ N.X`. -/
theorem finrank_hom_le (M N : _root_.CategoryTheory.Mod D A) [FiniteDimensional k (M.X ⟶ N.X)] :
    Module.finrank k (M ⟶ N) ≤ Module.finrank k (M.X ⟶ N.X) :=
  LinearMap.finrank_le_finrank_of_injective (forgetHomLinearMap_injective (R := k) M N)

end HomFinite

section RightAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

private lemma smul_associator_inv_aux {A M₀ : C} (g : A ⊗ M₀ ⟶ M₀) (X Y : C) :
    ((α_ A M₀ (X ⊗ Y)).inv ≫ g ▷ (X ⊗ Y)) ≫ (α_ M₀ X Y).inv =
      A ◁ (α_ M₀ X Y).inv ≫ (α_ A (M₀ ⊗ X) Y).inv ≫ ((α_ A M₀ X).inv ≫ g ▷ X) ▷ Y := by
  rw [Category.assoc, associator_inv_naturality_left g X Y, comp_whiskerRight]
  have hcoh : (α_ A M₀ (X ⊗ Y)).inv ≫ (α_ (A ⊗ M₀) X Y).inv =
      A ◁ (α_ M₀ X Y).inv ≫ (α_ A (M₀ ⊗ X) Y).inv ≫ (α_ A M₀ X).inv ▷ Y := by
    monoidal
  rw [reassoc_of% hcoh]

private lemma smul_associator_hom_aux {A M₀ : C} (g : A ⊗ M₀ ⟶ M₀) (X Y : C) :
    ((α_ A (M₀ ⊗ X) Y).inv ≫ ((α_ A M₀ X).inv ≫ g ▷ X) ▷ Y) ≫ (α_ M₀ X Y).hom =
      A ◁ (α_ M₀ X Y).hom ≫ (α_ A M₀ (X ⊗ Y)).inv ≫ g ▷ (X ⊗ Y) := by
  rw [comp_whiskerRight, Category.assoc, Category.assoc, associator_naturality_left g X Y]
  have hcoh : (α_ A (M₀ ⊗ X) Y).inv ≫ (α_ A M₀ X).inv ▷ Y ≫ (α_ (A ⊗ M₀) X Y).hom =
      A ◁ (α_ M₀ X Y).hom ≫ (α_ A M₀ (X ⊗ Y)).inv := by
    monoidal
  rw [reassoc_of% hcoh]

variable {A : C} [MonObj A]

/-- The monoidal associator lifted to an isomorphism of left `A`-modules
`M ⊗ (X ⊗ Y) ≅ (M ⊗ X) ⊗ Y` for the right tensor action of `C` on `Mod C A`. -/
@[expose]
def tensorLeftAssocIso (M : _root_.CategoryTheory.Mod C A) (X Y : C) :
    (tensorLeft M).obj (X ⊗ Y) ≅ (tensorLeft ((tensorLeft M).obj X)).obj Y where
  hom := Hom.mk' (M := (tensorLeft M).obj (X ⊗ Y))
      (N := (tensorLeft ((tensorLeft M).obj X)).obj Y) (α_ M.X X Y).inv (by
    change ((tensorLeft M).obj (X ⊗ Y)).mod.smul ≫ (α_ M.X X Y).inv =
      A ◁ (α_ M.X X Y).inv ≫ ((tensorLeft ((tensorLeft M).obj X)).obj Y).mod.smul
    rw [tensorLeft_smul, tensorLeft_smul, tensorLeft_smul]
    exact smul_associator_inv_aux γ[A, M.X] X Y)
  inv := Hom.mk' (M := (tensorLeft ((tensorLeft M).obj X)).obj Y)
      (N := (tensorLeft M).obj (X ⊗ Y)) (α_ M.X X Y).hom (by
    change ((tensorLeft ((tensorLeft M).obj X)).obj Y).mod.smul ≫ (α_ M.X X Y).hom =
      A ◁ (α_ M.X X Y).hom ≫ ((tensorLeft M).obj (X ⊗ Y)).mod.smul
    rw [tensorLeft_smul, tensorLeft_smul, tensorLeft_smul]
    exact smul_associator_hom_aux γ[A, M.X] X Y)
  hom_inv_id := by ext; exact (α_ M.X X Y).inv_hom_id
  inv_hom_id := by ext; exact (α_ M.X X Y).hom_inv_id

/-- The underlying morphism of `(tensorLeftAssocIso M X Y).hom` is `(α_ M.X X Y).inv`. -/
@[simp, grind =]
theorem tensorLeftAssocIso_hom_hom (M : _root_.CategoryTheory.Mod C A) (X Y : C) :
    (tensorLeftAssocIso M X Y).hom.hom = (α_ M.X X Y).inv :=
  rfl

/-- The underlying morphism of `(tensorLeftAssocIso M X Y).inv` is `(α_ M.X X Y).hom`. -/
@[simp, grind =]
theorem tensorLeftAssocIso_inv_hom (M : _root_.CategoryTheory.Mod C A) (X Y : C) :
    (tensorLeftAssocIso M X Y).inv.hom = (α_ M.X X Y).hom :=
  rfl

/-- Canonical right `C`-module category action on `Mod C A`, sending `(M, X)` to `M ⊗ X` with `A`
acting on the left tensor factor `M` via `(α_ A M.X X).inv ≫ γ[A, M.X] ▷ X`. -/
scoped instance instMonoidalRightAction :
    MonoidalRightAction C (_root_.CategoryTheory.Mod C A) where
  actionObj M X := (_root_.CategoryTheory.Mod.tensorLeft M).obj X
  actionHomLeft f X := (_root_.CategoryTheory.Mod.tensorRight X).map f
  actionHomRight M _ _ g := (_root_.CategoryTheory.Mod.tensorLeft M).map g
  actionHom f g :=
    (_root_.CategoryTheory.Mod.tensorRight _).map f ≫
      (_root_.CategoryTheory.Mod.tensorLeft _).map g
  actionAssocIso M X Y := tensorLeftAssocIso M X Y
  actionUnitIso M := tensorLeftUnitIso M
  actionHom_def _ _ := rfl
  actionHomRight_id X M := by ext; exact whiskerLeft_id M.X X
  id_actionHomLeft X M := by ext; exact id_whiskerRight M.X X
  actionHom_comp f₁ f₂ g₁ g₂ := by
    apply hom_ext
    simp only [comp_hom', Hom.mk'_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc]
  actionAssocIso_hom_naturality f g h := by
    apply hom_ext
    simp only [comp_hom', Hom.mk'_hom, tensorLeftAssocIso_hom_hom]
    rw [← tensorHom_def, ← tensorHom_def, ← tensorHom_def]
    exact associator_inv_naturality f.hom g h
  actionUnitIso_hom_naturality f := by
    apply hom_ext
    simp only [comp_hom', Hom.mk'_hom, tensorLeftUnitIso_hom_hom]
    exact (rightUnitor_naturality f.hom).symm
  actionHomRight_whiskerRight f X M := by
    apply hom_ext
    simp only [comp_hom', Hom.mk'_hom, tensorLeftAssocIso_hom_hom, tensorLeftAssocIso_inv_hom]
    monoidal
  whiskerRight_actionHomLeft X _ _ f M := by
    apply hom_ext
    simp only [comp_hom', Hom.mk'_hom, tensorLeftAssocIso_hom_hom, tensorLeftAssocIso_inv_hom]
    simp
  actionHom_associator X₁ X₂ X₃ M := by
    apply hom_ext
    simp only [comp_hom', Hom.mk'_hom, tensorLeftAssocIso_hom_hom]
    monoidal
  actionHom_leftUnitor X M := by
    apply hom_ext
    simp only [comp_hom', Hom.mk'_hom, tensorLeftAssocIso_hom_hom, tensorLeftUnitIso_hom_hom]
    monoidal
  actionHom_rightUnitor X M := by
    apply hom_ext
    simp only [comp_hom', Hom.mk'_hom, tensorLeftAssocIso_hom_hom, tensorLeftUnitIso_hom_hom]
    monoidal

/-- Canonical left `Cᴹᵒᵖ`-module category action on `Mod C A` induced from
`PaperLib.CategoryTheory.Mod.instMonoidalRightAction` via `MonoidalOpposite.unmop`
(`mop X ⊙ₗ M = M ⊙ᵣ X`). -/
scoped instance instMonoidalLeftActionMop :
    MonoidalLeftAction Cᴹᵒᵖ (_root_.CategoryTheory.Mod C A) :=
  MonoidalLeftAction.monoidalOppositeLeftAction C (_root_.CategoryTheory.Mod C A)

/-- The underlying object of `M ⊙ᵣ X` in `Mod C A` is `M.X ⊗ X`. -/
@[simp, grind =]
theorem rightAction_obj_X (M : _root_.CategoryTheory.Mod C A) (X : C) : (M ⊙ᵣ X).X = M.X ⊗ X :=
  rfl

/-- The underlying morphism of `f ⊵ᵣ X` in `Mod C A` is `f.hom ▷ X`. -/
@[simp, grind =]
theorem rightAction_homLeft_hom {M N : _root_.CategoryTheory.Mod C A} (f : M ⟶ N) (X : C) :
    (f ⊵ᵣ X).hom = f.hom ▷ X :=
  rfl

/-- The underlying morphism of `M ⊴ᵣ g` in `Mod C A` is `M.X ◁ g`. -/
@[simp, grind =]
theorem rightAction_homRight_hom (M : _root_.CategoryTheory.Mod C A) {X Y : C} (g : X ⟶ Y) :
    (M ⊴ᵣ g).hom = M.X ◁ g :=
  rfl

/-- The underlying morphism of `(αᵣ M X Y).hom` in `Mod C A` is `(α_ M.X X Y).inv`. -/
@[simp, grind =]
theorem rightAction_assocIso_hom_hom (M : _root_.CategoryTheory.Mod C A) (X Y : C) :
    (αᵣ M X Y).hom.hom = (α_ M.X X Y).inv :=
  rfl

/-- The underlying morphism of `(αᵣ M X Y).inv` in `Mod C A` is `(α_ M.X X Y).hom`. -/
@[simp, grind =]
theorem rightAction_assocIso_inv_hom (M : _root_.CategoryTheory.Mod C A) (X Y : C) :
    (αᵣ M X Y).inv.hom = (α_ M.X X Y).hom :=
  rfl

/-- The underlying morphism of `(ρᵣ[C] M).hom` in `Mod C A` is `(ρ_ M.X).hom`. -/
@[simp, grind =]
theorem rightAction_unitIso_hom_hom (M : _root_.CategoryTheory.Mod C A) :
    (ρᵣ[C] M).hom.hom = (ρ_ M.X).hom := by
  exact tensorLeftUnitIso_hom_hom M

/-- The underlying morphism of `(ρᵣ[C] M).inv` in `Mod C A` is `(ρ_ M.X).inv`. -/
@[simp, grind =]
theorem rightAction_unitIso_inv_hom (M : _root_.CategoryTheory.Mod C A) :
    (ρᵣ[C] M).inv.hom = (ρ_ M.X).inv := by
  exact tensorLeftUnitIso_inv_hom M

/-- The underlying object of `X ⊙ₗ M` for `X : Cᴹᵒᵖ` and `M : Mod C A` is
`M.X ⊗ MonoidalOpposite.unmop X`. -/
@[simp, grind =]
theorem mopLeftAction_obj_X (X : Cᴹᵒᵖ) (M : _root_.CategoryTheory.Mod C A) :
    (X ⊙ₗ M).X = M.X ⊗ MonoidalOpposite.unmop X :=
  rfl

end RightAction

section LimitsAndAbelian

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D] {A : C} [MonObj A]

/-- If `D` has finite limits, so does `Mod D A`. -/
noncomputable scoped instance instHasFiniteLimits [HasFiniteLimits D] :
    HasFiniteLimits (_root_.CategoryTheory.Mod D A) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- If `D` has finite limits, the forgetful functor `Mod.forget A : Mod D A ⥤ D` preserves finite
limits (and hence monomorphisms and kernels). -/
noncomputable scoped instance preservesFiniteLimitsForget [HasFiniteLimits D] :
    PreservesFiniteLimits (forget (D := D) A) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- If `D` has finite colimits and `actionLeft D A` preserves finite colimits, then `Mod D A` has
finite colimits. -/
noncomputable scoped instance instHasFiniteColimits [HasFiniteColimits D]
    [PreservesFiniteColimits (actionLeft D A)] :
    HasFiniteColimits (_root_.CategoryTheory.Mod D A) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- If `D` has finite colimits and `actionLeft D A` preserves finite colimits, then the forgetful
functor `Mod.forget A : Mod D A ⥤ D` preserves finite colimits (and hence epimorphisms and
cokernels). -/
noncomputable scoped instance preservesFiniteColimitsForget [HasFiniteColimits D]
    [PreservesFiniteColimits (actionLeft D A)] :
    PreservesFiniteColimits (forget (D := D) A) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- If `D` is preadditive with a zero object and `actionLeft D A` is additive, then `Mod D A` has a
zero object, with underlying object `0 : D` and zero action morphism. -/
noncomputable scoped instance instHasZeroObject [Preadditive D] [HasZeroObject D]
    [(actionLeft D A).Additive] : HasZeroObject (_root_.CategoryTheory.Mod D A) := by
  let z := isZero_zero D
  let modZ : ModObj A (0 : D) :=
    { smul := 0
      one_smul := z.eq_of_tgt _ _
      mul_smul := z.eq_of_tgt _ _ }
  let Z : _root_.CategoryTheory.Mod D A := { X := 0, mod := modZ }
  refine ⟨⟨Z, ⟨fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ ?_⟩⟩, fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ ?_⟩⟩⟩⟩⟩
  · apply hom_ext
    exact z.eq_of_src _ _
  · apply hom_ext
    exact z.eq_of_tgt _ _

/-- If `D` is preadditive with finite biproducts and `actionLeft D A` is additive, then `Mod D A`
has finite biproducts. -/
noncomputable scoped instance instHasFiniteBiproducts [Preadditive D] [HasFiniteBiproducts D]
    [(actionLeft D A).Additive] : HasFiniteBiproducts (_root_.CategoryTheory.Mod D A) := by
  have : HasFiniteProducts D := inferInstance
  have : HasFiniteProducts (_root_.CategoryTheory.Mod D A) := ⟨fun _ ↦ inferInstance⟩
  exact HasFiniteBiproducts.of_hasFiniteProducts

/-- If `D` is an abelian category and `actionLeft D A` is additive and preserves finite colimits,
then `Mod D A` is an abelian category, with kernels and cokernels created and preserved by
`Mod.forget A`. -/
noncomputable scoped instance instAbelian [Abelian D] [(actionLeft D A).Additive]
    [PreservesFiniteColimits (actionLeft D A)] : Abelian (_root_.CategoryTheory.Mod D A) :=
  have (X Y : _root_.CategoryTheory.Mod D A) (f : X ⟶ Y) :
      IsIso (Abelian.coimageImageComparison f) := by
    have := IsIso.of_isIso_fac_right
      (Abelian.PreservesCoimage.hom_coimageImageComparison (forget (D := D) A) f).symm
    exact isIso_of_reflects_iso _ (forget (D := D) A)
  Abelian.ofCoimageImageComparisonIsIso

end LimitsAndAbelian

section FreeModLinear

open scoped PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] (A : C) [MonObj A]

/-- In a monoidal preadditive category `C`, the free module functor
`TauCeti.freeMod A : C ⥤ Mod C A` is additive. -/
scoped instance instAdditiveFreeMod : (TauCeti.freeMod A).Additive where
  map_add {_ _ f g} := by
    apply hom_ext
    exact MonoidalPreadditive.whiskerLeft_add (X := A) f g

/-- In a monoidal `R`-linear category `C`, the free module functor
`TauCeti.freeMod A : C ⥤ Mod C A` is `R`-linear. -/
scoped instance instLinearFreeMod {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C] :
    (TauCeti.freeMod A).Linear R where
  map_smul {X Y} f r := by
    apply hom_ext
    exact MonoidalLinear.whiskerLeft_smul A (Y := X) (Z := Y) r f

end FreeModLinear

end PaperLib.CategoryTheory.Mod

namespace PaperLib.CategoryTheory.Functor

open _root_.CategoryTheory MonoidalCategory Limits MonObj MonoidalLeftAction

/-- A faithful right adjoint `G : E ⥤ C` between finite semisimple abelian categories transfers
finiteness of simple isomorphism classes from `C` to `E`: every simple object `S : E` has nonzero
image `G.obj S`, which receives a nonzero morphism from a simple representative `T` of `C`,
transposing along `F ⊣ G` to a nonzero morphism `F.obj T ⟶ S` (and hence `S ⟶ F.obj T`). -/
theorem finite_simpleClasses_of_faithful_rightAdjoint
    {C : Type*} [Category* C] [Abelian C] [TauCeti.IsFiniteSemisimpleCategory C]
    {E : Type*} [Category* E] [Abelian E] [TauCeti.IsFiniteSemisimpleCategory E]
    {F : C ⥤ E} (G : E ⥤ C) [G.Faithful] (adj : F ⊣ G)
    [Finite (TauCeti.SimpleClasses C)] :
    Finite (TauCeti.SimpleClasses E) := by
  have := adj.isLeftAdjoint
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  have := F.additive_of_preservesBinaryBiproducts
  have := adj.isRightAdjoint
  have := preservesBinaryBiproducts_of_preservesBinaryProducts G
  have := G.additive_of_preservesBinaryBiproducts
  apply TauCeti.finite_simpleClasses_of_forall_simple_exists_hom_ne_zero
    (fun T : TauCeti.SimpleClasses C ↦ F.obj T.repr)
  intro S _
  have hS : ¬IsZero (G.obj S) := by
    intro h
    apply _root_.CategoryTheory.id_ne_zero S
    exact G.map_injective (h.eq_of_src (G.map (𝟙 S)) (G.map (0 : S ⟶ S)))
  obtain ⟨T, hT, f, hf⟩ := TauCeti.exists_simple_hom_ne_zero hS
  let cT : TauCeti.SimpleClasses C := TauCeti.SimpleClasses.classOf T
  let e : cT.repr ≅ T := TauCeti.SimpleClasses.classOfReprIso T
  have hf' : e.hom ≫ f ≠ 0 := fun h ↦ hf (by simpa using e.inv ≫= h)
  have htr : (adj.homEquiv cT.repr S).symm (e.hom ≫ f) ≠ 0 := fun h ↦
    hf' ((adj.homEquiv cT.repr S).symm.injective
      (h.trans (map_zero (adj.homAddEquiv cT.repr S).symm).symm))
  obtain ⟨g, hg⟩ := (TauCeti.exists_nonzero_from_simple_iff_exists_nonzero_to_simple (S := S)).mpr
    ⟨(adj.homEquiv cT.repr S).symm (e.hom ≫ f), htr⟩
  exact ⟨cT, g, hg⟩

end PaperLib.CategoryTheory.Functor

namespace PaperLib.CategoryTheory.Mod

section SeparableSemisimple

open _root_.CategoryTheory MonoidalCategory Limits MonObj MonoidalLeftAction
open scoped PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction
open scoped PaperLib.CategoryTheory.Mod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Abelian C] [MonoidalPreadditive C]
  [TauCeti.IsFiniteSemisimpleCategory C]

/-- Over a separable monoid object `A` in a finite semisimple abelian monoidal category `C` with
biadditive tensor product and `PreservesFiniteColimits (actionLeft C A)` (automatic when `A` has a
left dual, e.g. `[LeftRigidCategory C]` or `[RigidCategory C]`), if `C` has finitely many simple
isomorphism classes then so does `Mod C A`. -/
theorem finite_simpleClasses (A : C) [MonObj A] [PaperLib.CategoryTheory.IsSeparableMonObj A]
    [PreservesFiniteColimits (actionLeft C A)] [Finite (TauCeti.SimpleClasses C)] :
    Finite (TauCeti.SimpleClasses (_root_.CategoryTheory.Mod C A)) :=
  PaperLib.CategoryTheory.Functor.finite_simpleClasses_of_faithful_rightAdjoint
    (_root_.CategoryTheory.Mod.forget (D := C) A) (TauCeti.freeModAdjunction A)

/-- Over a separable monoid object `A` in a finite semisimple abelian monoidal category `C` with
biadditive tensor product and `PreservesFiniteColimits (actionLeft C A)`, `Mod C A` is an exact
module category over `Cᴹᵒᵖ`. -/
noncomputable scoped instance instIsExactModuleCategoryMop (A : C) [MonObj A]
    [PaperLib.CategoryTheory.IsSeparableMonObj A]
    [PreservesFiniteColimits (actionLeft C A)] :
    PaperLib.CategoryTheory.IsExactModuleCategory Cᴹᵒᵖ (_root_.CategoryTheory.Mod C A) :=
  PaperLib.IsFiniteSemisimpleCategory.isExactModuleCategory

/-- In a left-rigid (in particular, rigid) finite semisimple abelian monoidal category `C` with
biadditive tensor product, `Mod C A` has finitely many simple isomorphism classes whenever `A` is
separable and `C` has finitely many simple isomorphism classes. -/
theorem finite_simpleClasses_of_leftRigid [LeftRigidCategory C] (A : C) [MonObj A]
    [PaperLib.CategoryTheory.IsSeparableMonObj A] [Finite (TauCeti.SimpleClasses C)] :
    Finite (TauCeti.SimpleClasses (_root_.CategoryTheory.Mod C A)) :=
  finite_simpleClasses A

/-- In a left-rigid (in particular, rigid) finite semisimple abelian monoidal category `C` with
biadditive tensor product, `Mod C A` is an exact module category over `Cᴹᵒᵖ` whenever `A` is
separable. -/
theorem isExactModuleCategoryMop_of_leftRigid [LeftRigidCategory C] (A : C) [MonObj A]
    [PaperLib.CategoryTheory.IsSeparableMonObj A] :
    PaperLib.CategoryTheory.IsExactModuleCategory Cᴹᵒᵖ (_root_.CategoryTheory.Mod C A) :=
  inferInstance

end SeparableSemisimple

end PaperLib.CategoryTheory.Mod

namespace PaperLib.FGModuleCat

section FGModuleSeparation

open _root_.CategoryTheory MonoidalCategory Limits MonObj
open PaperLib.CategoryTheory (IsSeparableMonObj isSeparableMonObj_iff_nonempty_casimirElement)
open scoped MonObj ModObj ZeroObject
open scoped PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction
open scoped PaperLib.CategoryTheory.Mod

universe u

/-- Any `R`-algebra `A` that is finitely generated as an `R`-module defines an internal monoid
object `FGModuleCat.of R A` in the monoidal category `FGModuleCat R`, with unit
`Algebra.linearMap R A` and multiplication `LinearMap.mul' R A`. -/
@[expose, instance_reducible]
def monObjOfAlgebra {R : Type u} [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    [Module.Finite R A] : MonObj (_root_.FGModuleCat.of R A) where
  one := _root_.FGModuleCat.ofHom (Algebra.linearMap R A)
  mul := _root_.FGModuleCat.ofHom (LinearMap.mul' R A)
  one_mul := by
    apply _root_.FGModuleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro r
    apply LinearMap.ext
    intro a
    change algebraMap R A r * a = r • a
    exact (Algebra.smul_def r a).symm
  mul_one := by
    apply _root_.FGModuleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro r
    change a * algebraMap R A r = r • a
    exact (Algebra.commutes r a).symm.trans (Algebra.smul_def r a).symm
  mul_assoc := by
    apply _root_.FGModuleCat.hom_ext
    apply TensorProduct.ext_threefold
    intro a b c
    exact _root_.mul_assoc a b c

attribute [local instance] PaperLib.FGModuleCat.monObjOfAlgebra PaperLib.ModuleCat.monObjOfAlgebra

/-- The underlying `R`-linear map of the unit `η[FGModuleCat.of R A]` is
`Algebra.linearMap R A`. -/
@[simp, grind =]
theorem monObjOfAlgebra_one_hom {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
    [Module.Finite R A] :
    (η[_root_.FGModuleCat.of R A] :
        𝟙_ (_root_.FGModuleCat.{u} R) ⟶ _root_.FGModuleCat.of R A).hom.hom =
      Algebra.linearMap R A :=
  rfl

/-- The underlying `R`-linear map of the multiplication `μ[FGModuleCat.of R A]` is
`LinearMap.mul' R A`. -/
@[simp, grind =]
theorem monObjOfAlgebra_mul_hom {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
    [Module.Finite R A] :
    (μ[_root_.FGModuleCat.of R A] :
        _root_.FGModuleCat.of R A ⊗ _root_.FGModuleCat.of R A ⟶
          _root_.FGModuleCat.of R A).hom.hom =
      LinearMap.mul' R A :=
  rfl

/-- A finite `R`-algebra `A` is a separable internal monoid object in `FGModuleCat R` if and only if
it is separable in `ModuleCat R`: the fully faithful strict monoidal inclusion
`FGModuleCat R ⥤ ModuleCat R` preserves and reflects Casimir elements. -/
theorem isSeparableMonObj_iff_moduleCat {R : Type u} [CommRing R] (A : Type u) [Ring A]
    [Algebra R A] [Module.Finite R A] :
    IsSeparableMonObj (_root_.FGModuleCat.of R A) ↔
      IsSeparableMonObj (_root_.ModuleCat.of R A) := by
  rw [isSeparableMonObj_iff_nonempty_casimirElement, isSeparableMonObj_iff_nonempty_casimirElement]
  constructor
  · rintro ⟨c⟩
    refine ⟨{ casimir := c.casimir.hom
              casimir_mul := congrArg InducedCategory.Hom.hom c.casimir_mul
              comm := congrArg InducedCategory.Hom.hom c.comm }⟩
  · rintro ⟨c⟩
    refine ⟨{ casimir := ObjectProperty.homMk c.casimir
              casimir_mul := ObjectProperty.hom_ext _ c.casimir_mul
              comm := ObjectProperty.hom_ext _ c.comm }⟩

/-- For any commutative ring `R`, the product algebra `R × R` is a separable internal monoid object
in `FGModuleCat R`. -/
theorem isSeparableMonObj_prod (R : Type u) [CommRing R] :
    IsSeparableMonObj (_root_.FGModuleCat.of R (R × R)) :=
  (isSeparableMonObj_iff_moduleCat (R × R)).mpr (PaperLib.CategoryTheory.isSeparableMonObj_prod R)

/-- Over any nontrivial commutative ring `R`, the dual-number algebra `DualNumber R` is not a
separable internal monoid object in `FGModuleCat R`. -/
theorem not_isSeparableMonObj_dualNumber (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsSeparableMonObj (_root_.FGModuleCat.of R (DualNumber R)) :=
  fun h ↦ PaperLib.CategoryTheory.not_isSeparableMonObj_dualNumber R
    ((isSeparableMonObj_iff_moduleCat (DualNumber R)).mp h)

/-- Over any commutative ring `R` and nontrivial finite `R`-algebra `A`, the module category
`CategoryTheory.Mod (FGModuleCat R) (FGModuleCat.of R A)` is nontrivial, witnessed by the zero
module and the regular module `A`. -/
theorem nontrivial_mod_of_nontrivial {R : Type u} [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    [Module.Finite R A] [Nontrivial A] :
    Nontrivial (_root_.CategoryTheory.Mod (_root_.FGModuleCat.{u} R) (_root_.FGModuleCat.of R A)) :=
  by
  refine ⟨0, _root_.CategoryTheory.Mod.regular (_root_.FGModuleCat.of R A), fun h ↦ ?_⟩
  have hzero : IsZero (_root_.CategoryTheory.Mod.regular (_root_.FGModuleCat.of R A)) :=
    h ▸ isZero_zero
      (_root_.CategoryTheory.Mod (_root_.FGModuleCat.{u} R) (_root_.FGModuleCat.of R A))
  have hid : 𝟙 (_root_.CategoryTheory.Mod.regular (_root_.FGModuleCat.of R A)) = 0 :=
    hzero.eq_of_src _ _
  have hlin :
      (𝟙 (_root_.FGModuleCat.of R A) :
          _root_.FGModuleCat.of R A ⟶ _root_.FGModuleCat.of R A).hom.hom = 0 :=
    congrArg (fun f : _root_.CategoryTheory.Mod.regular (_root_.FGModuleCat.of R A) ⟶
        _root_.CategoryTheory.Mod.regular (_root_.FGModuleCat.of R A) ↦ f.hom.hom.hom) hid
  exact one_ne_zero (LinearMap.congr_fun hlin (1 : A))

/-- Over `ℚ`, the category `CategoryTheory.Mod (FGModuleCat ℚ) (FGModuleCat.of ℚ (DualNumber ℚ))`
of finite-dimensional modules over the dual-number algebra `ℚ[ε]/(ε²)` is abelian and nontrivial,
but not finite semisimple: the `ℚ[ε]/(ε²)`-submodule `ℚ·ε ↪ ℚ[ε]/(ε²)` admits no `ℚ[ε]/(ε²)`-linear
retraction. -/
theorem not_isFiniteSemisimpleCategory_mod_dualNumber :
    ¬ TauCeti.IsFiniteSemisimpleCategory
      (_root_.CategoryTheory.Mod (_root_.FGModuleCat.{0} ℚ)
        (_root_.FGModuleCat.of ℚ (DualNumber ℚ))) := by
  intro hss
  let smulQLinear : TensorProduct ℚ (DualNumber ℚ) ℚ →ₗ[ℚ] ℚ :=
    TensorProduct.lift <|
      LinearMap.mk₂ ℚ (fun (u : DualNumber ℚ) (q : ℚ) ↦ u.fst * q)
        (fun u₁ u₂ q ↦ by rw [TrivSqZeroExt.fst_add, add_mul])
        (fun c u q ↦ by rw [TrivSqZeroExt.fst_smul, smul_eq_mul, smul_eq_mul, _root_.mul_assoc])
        (fun u q₁ q₂ ↦ mul_add u.fst q₁ q₂)
        (fun c u q ↦ by rw [smul_eq_mul, smul_eq_mul, mul_left_comm])
  let smulQ :
      (_root_.FGModuleCat.of ℚ (DualNumber ℚ) ⊗ _root_.FGModuleCat.of ℚ ℚ :
        _root_.FGModuleCat.{0} ℚ) ⟶ _root_.FGModuleCat.of ℚ ℚ :=
    ObjectProperty.homMk (_root_.ModuleCat.ofHom smulQLinear)
  let modQ : ModObj (_root_.FGModuleCat.of ℚ (DualNumber ℚ)) (_root_.FGModuleCat.of ℚ ℚ) :=
    { smul := smulQ
      one_smul := by
        apply _root_.FGModuleCat.hom_ext
        apply TensorProduct.ext
        apply LinearMap.ext
        intro r
        apply LinearMap.ext
        intro q
        let r' : ℚ := r
        let q' : ℚ := q
        change ((algebraMap ℚ (DualNumber ℚ)) r').fst * q' = r' * q'
        rfl
      mul_smul := by
        apply _root_.FGModuleCat.hom_ext
        apply TensorProduct.ext_threefold
        intro u v q
        change smulQLinear ((u * v) ⊗ₜ[ℚ] q) = smulQLinear (u ⊗ₜ[ℚ] smulQLinear (v ⊗ₜ[ℚ] q))
        simp [smulQLinear, _root_.mul_assoc] }
  let Qmod :
      _root_.CategoryTheory.Mod (_root_.FGModuleCat.{0} ℚ)
        (_root_.FGModuleCat.of ℚ (DualNumber ℚ)) :=
    { X := _root_.FGModuleCat.of ℚ ℚ, mod := modQ }
  let ιMap : ℚ →ₗ[ℚ] DualNumber ℚ := LinearMap.toSpanSingleton ℚ (DualNumber ℚ) DualNumber.eps
  let ι : Qmod ⟶ _root_.CategoryTheory.Mod.regular (_root_.FGModuleCat.of ℚ (DualNumber ℚ)) :=
    _root_.CategoryTheory.Mod.Hom.mk' (M := Qmod)
      (N := _root_.CategoryTheory.Mod.regular (_root_.FGModuleCat.of ℚ (DualNumber ℚ)))
      (_root_.FGModuleCat.ofHom ιMap) (by
        apply _root_.FGModuleCat.hom_ext
        apply TensorProduct.ext
        apply LinearMap.ext
        intro u
        apply LinearMap.ext
        intro q
        change ιMap (smulQLinear (u ⊗ₜ[ℚ] q)) = u * ιMap q
        ext <;> simp [ιMap, smulQLinear, mul_comm])
  have hι_inj : Function.Injective ιMap := by
    intro q₁ q₂ hq
    have hsnd := congrArg TrivSqZeroExt.snd hq
    simpa [ιMap] using hsnd
  have hmono_base : Mono ι.hom := ConcreteCategory.mono_of_injective _ hι_inj
  have hmono : Mono ι := PaperLib.CategoryTheory.Mod.mono_of_mono_hom ι
  have hsplit : IsSplitMono ι :=
    @isSplitMono_of_mono _ _ (@TauCeti.IsFiniteSemisimpleCategory.splitMonoCategory _ _ _ hss) _ _
      ι hmono
  let r := retraction ι
  have hretr : ι ≫ r = 𝟙 Qmod := IsSplitMono.id ι
  have hr_eps : r.hom.hom.hom DualNumber.eps = 1 := by
    have h1 := LinearMap.congr_fun
      (congrArg (fun k : Qmod ⟶ Qmod ↦ k.hom.hom.hom) hretr) (1 : ℚ)
    change r.hom.hom.hom (ιMap 1) = 1 at h1
    simpa [ιMap] using h1
  have hr_equiv := congrArg
    (fun k : (_root_.FGModuleCat.of ℚ (DualNumber ℚ) ⊗
        (_root_.CategoryTheory.Mod.regular
          (_root_.FGModuleCat.of ℚ (DualNumber ℚ))).X : _root_.FGModuleCat.{0} ℚ) ⟶
        Qmod.X ↦
      k.hom.hom (TensorProduct.tmul ℚ DualNumber.eps (1 : DualNumber ℚ)))
    r.isModHom.smul_hom
  have hL : (γ[_root_.FGModuleCat.of ℚ (DualNumber ℚ),
        (_root_.CategoryTheory.Mod.regular (_root_.FGModuleCat.of ℚ (DualNumber ℚ))).X] ≫
        r.hom).hom.hom
      (TensorProduct.tmul ℚ DualNumber.eps (1 : DualNumber ℚ)) = r.hom.hom.hom DualNumber.eps := by
    change r.hom.hom.hom ((μ[_root_.FGModuleCat.of ℚ (DualNumber ℚ)] :
      _root_.FGModuleCat.of ℚ (DualNumber ℚ) ⊗ _root_.FGModuleCat.of ℚ (DualNumber ℚ) ⟶
        _root_.FGModuleCat.of ℚ (DualNumber ℚ)).hom.hom
        (TensorProduct.tmul ℚ DualNumber.eps (1 : DualNumber ℚ))) =
      r.hom.hom.hom DualNumber.eps
    rw [monObjOfAlgebra_mul_hom, LinearMap.mul'_apply, _root_.mul_one]
  have hR : (_root_.FGModuleCat.of ℚ (DualNumber ℚ) ◁ r.hom ≫
        γ[_root_.FGModuleCat.of ℚ (DualNumber ℚ), Qmod.X]).hom.hom
      (TensorProduct.tmul ℚ DualNumber.eps (1 : DualNumber ℚ)) = 0 := by
    change smulQLinear (TensorProduct.tmul ℚ DualNumber.eps (r.hom.hom.hom (1 : DualNumber ℚ))) = 0
    simp [smulQLinear]
  rw [selfLeftAction_actionHomRight] at hr_equiv
  rw [hL, hR] at hr_equiv
  exact one_ne_zero (hr_eps.symm.trans hr_equiv)

/-- Positive separation witness in `FGModuleCat ℚ`: `FGModuleCat.of ℚ (ℚ × ℚ)` is a separable
monoid object whose module category is nontrivial, abelian, finite semisimple, has finitely many
simple classes, and is exact over `(FGModuleCat ℚ)ᴹᵒᵖ`. -/
theorem exists_nontrivial_isFiniteSemisimpleCategory_mod :
    ∃ A : Mon (_root_.FGModuleCat.{0} ℚ),
      Nontrivial A.X ∧
      IsSeparableMonObj A.X ∧
      Nontrivial (_root_.CategoryTheory.Mod (_root_.FGModuleCat.{0} ℚ) A.X) ∧
      TauCeti.IsFiniteSemisimpleCategory
        (_root_.CategoryTheory.Mod (_root_.FGModuleCat.{0} ℚ) A.X) ∧
      PaperLib.CategoryTheory.IsExactModuleCategory (_root_.FGModuleCat.{0} ℚ)ᴹᵒᵖ
        (_root_.CategoryTheory.Mod (_root_.FGModuleCat.{0} ℚ) A.X) := by
  have : IsSeparableMonObj (_root_.FGModuleCat.of ℚ (ℚ × ℚ)) := isSeparableMonObj_prod ℚ
  exact ⟨Mon.mk (_root_.FGModuleCat.of ℚ (ℚ × ℚ)), inferInstance, this,
    nontrivial_mod_of_nontrivial (ℚ × ℚ), inferInstance, inferInstance⟩

/-- Negative separation witness in `FGModuleCat ℚ`: `FGModuleCat.of ℚ (DualNumber ℚ)` is a
nontrivial monoid object whose module category is nontrivial and abelian, but not finite
semisimple. -/
theorem exists_nontrivial_not_isFiniteSemisimpleCategory_mod :
    ∃ A : Mon (_root_.FGModuleCat.{0} ℚ),
      Nontrivial A.X ∧
      ¬ IsSeparableMonObj A.X ∧
      Nontrivial (_root_.CategoryTheory.Mod (_root_.FGModuleCat.{0} ℚ) A.X) ∧
      ¬ TauCeti.IsFiniteSemisimpleCategory
          (_root_.CategoryTheory.Mod (_root_.FGModuleCat.{0} ℚ) A.X) :=
  ⟨Mon.mk (_root_.FGModuleCat.of ℚ (DualNumber ℚ)), inferInstance,
    not_isSeparableMonObj_dualNumber ℚ,
    nontrivial_mod_of_nontrivial (DualNumber ℚ),
    not_isFiniteSemisimpleCategory_mod_dualNumber⟩

end FGModuleSeparation

end PaperLib.FGModuleCat
