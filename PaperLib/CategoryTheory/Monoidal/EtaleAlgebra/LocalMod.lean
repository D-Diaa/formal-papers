module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import PaperLib.CategoryTheory.Monoidal.EtaleAlgebra.Basic
public import PaperLib.CategoryTheory.Monoidal.ModuleCategory
public import TauCeti.CategoryTheory.Monoidal.Mod.Tensor

import TauCeti.CategoryTheory.Monoidal.Mod.Limits
import TauCeti.CategoryTheory.ObjectProperty.Kernels
import TauCeti.CategoryTheory.Semisimple.Split

/-!
# Abelian, Semisimple, and Braided Monoidal Structure on Dyslectic Modules

Building on the basic definitions of étale algebra objects and dyslectic (local) left modules
(`PaperLib.CategoryTheory.Monoidal.EtaleAlgebra.Basic`), abelian and semisimple module
categories (`PaperLib.CategoryTheory.Monoidal.ModuleCategory`), and balanced tensor products over
commutative monoid objects (`TauCeti.CategoryTheory.Monoidal.Mod.Tensor`), this module establishes
the categorical structure of `PaperLib.CategoryTheory.LocalMod C A`:

- **Closure, abelianity, and finite semisimplicity**: dyslecticity of the regular module `A` and
  of all modules in a symmetric monoidal category
  (`PaperLib.CategoryTheory.isLocalModObj_regular`,
  `PaperLib.CategoryTheory.instIsLocalModObjOfSymmetric`), closure under module isomorphisms,
  monomorphisms in `C`, `A`-whiskered epimorphisms, zero objects, finite limits/products/biproducts,
  kernels, and cokernels; abelianity of `PaperLib.CategoryTheory.LocalMod C A` with exact inclusion
  (`PaperLib.CategoryTheory.LocalMod.instAbelian`), finite semisimplicity
  (`PaperLib.CategoryTheory.LocalMod.instIsFiniteSemisimpleCategory`), and finiteness of simple
  isomorphism classes (`PaperLib.CategoryTheory.LocalMod.finite_simpleClasses`) over an étale
  algebra.
- **Braided monoidal structure on dyslectic modules
  (`PaperLib.CategoryTheory.LocalMod.instBraidedCategory`)**: closure of `IsLocalModObj A` under
  `⊗_A` (`PaperLib.CategoryTheory.Mod.instIsLocalModObjTensor`), descent of `(β_ M.X N.X).hom` and
  `(β_ M.X N.X).inv` (and reverse braidings) to `A`-linear isomorphisms
  `PaperLib.CategoryTheory.Mod.localBraiding M N` without symmetry of `C`, naturality and hexagon
  identities, and the braided monoidal structure on `PaperLib.CategoryTheory.LocalMod C A` with
  strong monoidal inclusion `PaperLib.CategoryTheory.LocalMod.forget₂Mod C A`.

## Main declarations

- `PaperLib.CategoryTheory.isLocalModObj_regular`,
  `PaperLib.CategoryTheory.instIsLocalModObjOfSymmetric`,
  `PaperLib.CategoryTheory.IsLocalModObj.of_mono_hom`,
  `PaperLib.CategoryTheory.IsLocalModObj.of_epi_whiskerLeft_hom`,
  `PaperLib.CategoryTheory.LocalMod.instAbelian`,
  `PaperLib.CategoryTheory.LocalMod.instIsFiniteSemisimpleCategory`,
  `PaperLib.CategoryTheory.LocalMod.finite_simpleClasses`: closure properties, abelianity, and
  finite semisimplicity of `LocalMod C A`.
- `PaperLib.CategoryTheory.Mod.instIsLocalModObjTensor`,
  `PaperLib.CategoryTheory.Mod.localBraiding`,
  `PaperLib.CategoryTheory.Mod.instIsMonoidalIsLocalObjProp`,
  `PaperLib.CategoryTheory.LocalMod.instMonoidalCategory`,
  `PaperLib.CategoryTheory.LocalMod.instBraidedCategory`: balanced tensor closure, descended
  braiding, and braided monoidal structure on `LocalMod C A`.

## References

- P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, AMS (2015),
  ISBN 978-1-4704-3441-0.
- B. Pareigis, *On Braiding and Dyslexia*, J. Algebra (1995), DOI 10.1006/jabr.1995.1019.
- A. Kirillov Jr., V. Ostrik, *On a q-Analogue of the McKay Correspondence and the ADE
  Classification of sl2 Conformal Field Theories*, Adv. Math. (2002),
  DOI 10.1006/aima.2002.2072.
- A. Davydov, M. Müger, D. Nikshych, V. Ostrik, *The Witt group of non-degenerate braided fusion
  categories*, J. Reine Angew. Math. (2012), DOI 10.1515/crelle.2012.014.
-/

public section

universe v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory MonoidalCategory BraidedCategory Limits MonObj MonoidalLeftAction
open scoped MonObj ModObj MonoidalLeftAction ZeroObject Obj
open scoped PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction
open scoped PaperLib.CategoryTheory.Mod

/-! ### Closure, abelianity, and finite semisimplicity of dyslectic modules -/

section LocalModClosureAndAbelian

section BasicClosure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A : C} [MonObj A] [IsCommMonObj A]

/-- The regular left `A`-module `A` (`ModObj.regular A`) is dyslectic. -/
theorem isLocalModObj_regular : @IsLocalModObj C _ _ _ A _ _ A (ModObj.regular A) := by
  let _ : ModObj A A := ModObj.regular A
  exact ⟨by change (β_ A A).hom ≫ (β_ A A).hom ≫ μ[A] = μ[A]; simp⟩

namespace Mod

open _root_.CategoryTheory.Mod

/-- On `Mod.regular A`, the underlying object is dyslectic. -/
instance instIsLocalModObjRegular : IsLocalModObj A (regular A).X := isLocalModObj_regular

end Mod

/-- Subobject closure: if `i : N ⟶ M` in `Mod C A` is monic in `C` and `M` is dyslectic, then `N`
is dyslectic. -/
theorem IsLocalModObj.of_mono_hom {N M : _root_.CategoryTheory.Mod C A} (i : N ⟶ M) [Mono i.hom]
    [hM : IsLocalModObj A M.X] : IsLocalModObj A N.X where
  double_braiding_smul := by
    have hsmul : γ[A, N.X] ≫ i.hom = A ◁ i.hom ≫ γ[A, M.X] := by
      simpa only [selfLeftAction_actionHomRight] using IsModHom.smul_hom (A := A) (f := i.hom)
    rw [← cancel_mono i.hom, Category.assoc, Category.assoc, hsmul,
      ← braiding_naturality_left_assoc, ← braiding_naturality_right_assoc, hM.double_braiding_smul]

/-- Dyslecticity transfers along left `A`-module isomorphisms. -/
theorem IsLocalModObj.of_iso {M N : _root_.CategoryTheory.Mod C A} (e : M ≅ N)
    [IsLocalModObj A M.X] : IsLocalModObj A N.X :=
  have : Mono e.inv.hom :=
    inferInstanceAs (Mono ((_root_.CategoryTheory.Mod.forget (D := C) A).map e.inv))
  IsLocalModObj.of_mono_hom e.inv

/-- Isomorphic left `A`-modules are simultaneously dyslectic or non-dyslectic. -/
theorem isLocalModObj_iff_of_iso {M N : _root_.CategoryTheory.Mod C A} (e : M ≅ N) :
    IsLocalModObj A M.X ↔ IsLocalModObj A N.X :=
  ⟨fun _ ↦ IsLocalModObj.of_iso e, fun _ ↦ IsLocalModObj.of_iso e.symm⟩

/-- Quotient closure: if `p : M ⟶ Q` in `Mod C A` satisfies `Epi (A ◁ p.hom)` and `M` is dyslectic,
then `Q` is dyslectic. -/
theorem IsLocalModObj.of_epi_whiskerLeft_hom {M Q : _root_.CategoryTheory.Mod C A} (p : M ⟶ Q)
    [Epi (A ◁ p.hom)] [hM : IsLocalModObj A M.X] : IsLocalModObj A Q.X where
  double_braiding_smul := by
    have hsmul : A ◁ p.hom ≫ γ[A, Q.X] = γ[A, M.X] ≫ p.hom := by
      simpa only [selfLeftAction_actionHomRight] using
        (IsModHom.smul_hom (A := A) (f := p.hom)).symm
    rw [← cancel_epi (A ◁ p.hom), braiding_naturality_right_assoc,
      braiding_naturality_left_assoc, hsmul, hM.double_braiding_smul_assoc]

/-- Any zero object in `C` carrying a left `A`-module structure is dyslectic. -/
theorem IsLocalModObj.of_isZero {Z : C} [ModObj A Z] (hZ : IsZero Z) :
    IsLocalModObj A Z where
  double_braiding_smul := hZ.eq_of_tgt _ _

namespace Mod

open _root_.CategoryTheory.Mod

/-- `Mod.isLocalObjProp C A` is closed under subobjects in `Mod C A`. -/
instance instIsClosedUnderSubobjectsIsLocalObjProp :
    (isLocalObjProp C A).IsClosedUnderSubobjects where
  prop_of_mono {_ M} i _ hM :=
    have : Mono i.hom := inferInstanceAs (Mono ((forget (D := C) A).map i))
    have : IsLocalModObj A M.X := hM
    IsLocalModObj.of_mono_hom i

/-- `Mod.isLocalObjProp C A` is closed under all limits of shape `J` that exist in `C`. -/
instance instIsClosedUnderLimitsOfShapeIsLocalObjProp {J : Type*} [Category* J]
    [HasLimitsOfShape J C] : (isLocalObjProp C A).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    refine ⟨(isLimitOfPreserves (forget (D := C) A) p.isLimit).hom_ext fun j ↦ ?_⟩
    have hj : IsLocalModObj A (p.diag.obj j).X := p.prop_diag_obj j
    have hsmul : A ◁ (p.cone.π.app j).hom ≫ γ[A, (p.diag.obj j).X] =
        γ[A, X.X] ≫ (p.cone.π.app j).hom := by
      simpa only [selfLeftAction_actionHomRight] using
        (IsModHom.smul_hom (A := A) (f := (p.cone.π.app j).hom)).symm
    change ((β_ A X.X).hom ≫ (β_ X.X A).hom ≫ γ[A, X.X]) ≫ (p.cone.π.app j).hom =
      γ[A, X.X] ≫ (p.cone.π.app j).hom
    rw [Category.assoc, Category.assoc, ← hsmul, ← braiding_naturality_left_assoc,
      ← braiding_naturality_right_assoc, hj.double_braiding_smul]

/-- When `C` has finite products, `Mod.isLocalObjProp C A` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsIsLocalObjProp [HasFiniteProducts C] :
    (isLocalObjProp C A).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.of_isClosedUnderLimitsOfShape.{0} fun _ _ ↦
    inferInstance

end Mod

end BasicClosure

section SymmetricLocal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {A : C} [MonObj A] [IsCommMonObj A]

/-- In a symmetric monoidal category `C`, every left `A`-module is automatically dyslectic. -/
instance instIsLocalModObjOfSymmetric (M : C) [ModObj A M] : IsLocalModObj A M where
  double_braiding_smul := SymmetricCategory.symmetry_assoc A M γ[A, M]

end SymmetricLocal

section PreadditiveAndAbelian

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace Mod

open _root_.CategoryTheory.Mod

/-- In a monoidal preadditive category with a zero object, `Mod.isLocalObjProp C A` contains `0`. -/
instance instContainsZeroIsLocalObjProp [Preadditive C] [HasZeroObject C]
    [MonoidalPreadditive C] {A : C} [MonObj A] [IsCommMonObj A] :
    (isLocalObjProp C A).ContainsZero where
  exists_zero := ⟨0, isZero_zero (_root_.CategoryTheory.Mod C A),
    IsLocalModObj.of_isZero
      ((forget (D := C) A).map_isZero (isZero_zero (_root_.CategoryTheory.Mod C A)))⟩

end Mod

/-- In a monoidal preadditive category, the binary biproduct of dyslectic modules is dyslectic. -/
theorem IsLocalModObj.biprod [Preadditive C] [MonoidalPreadditive C]
    {A : C} [MonObj A] [IsCommMonObj A] (M₁ M₂ : _root_.CategoryTheory.Mod C A)
    [HasBinaryBiproduct M₁ M₂] [h₁ : IsLocalModObj A M₁.X] [h₂ : IsLocalModObj A M₂.X] :
    IsLocalModObj A (M₁ ⊞ M₂).X := by
  have hb : IsLimit ((_root_.CategoryTheory.Mod.forget (D := C) A).mapCone
      (BinaryBiproduct.bicone M₁ M₂).toCone) :=
    isLimitOfPreserves (_root_.CategoryTheory.Mod.forget (D := C) A)
      (BinaryBiproduct.isBilimit M₁ M₂).isLimit
  refine ⟨hb.hom_ext fun ⟨j⟩ ↦ ?_⟩
  have check_proj {N : _root_.CategoryTheory.Mod C A} [hN : IsLocalModObj A N.X]
      (π : M₁ ⊞ M₂ ⟶ N) :
      ((β_ A (M₁ ⊞ M₂).X).hom ≫ (β_ (M₁ ⊞ M₂).X A).hom ≫ γ[A, (M₁ ⊞ M₂).X]) ≫ π.hom =
        γ[A, (M₁ ⊞ M₂).X] ≫ π.hom := by
    have hsmul : A ◁ π.hom ≫ γ[A, N.X] = γ[A, (M₁ ⊞ M₂).X] ≫ π.hom := by
      simpa only [selfLeftAction_actionHomRight] using
        (IsModHom.smul_hom (A := A) (f := π.hom)).symm
    rw [Category.assoc, Category.assoc, ← hsmul, ← braiding_naturality_left_assoc,
      ← braiding_naturality_right_assoc, hN.double_braiding_smul]
  cases j
  · exact check_proj Limits.biprod.fst
  · exact check_proj Limits.biprod.snd

namespace Mod

open _root_.CategoryTheory.Mod

/-- When `C` is abelian with biadditive tensor product and `actionLeft C A` preserves finite
colimits, `Mod.isLocalObjProp C A` is closed under cokernels in `Mod C A`. -/
instance instIsClosedUnderCokernelsIsLocalObjProp [Abelian C] [MonoidalPreadditive C]
    {A : C} [MonObj A] [IsCommMonObj A] [PreservesFiniteColimits (actionLeft C A)] :
    (isLocalObjProp C A).IsClosedUnderCokernels where
  cokernels_le := by
    rintro Q ⟨_, k, hk, ⟨_, hY⟩⟩
    have : IsLocalModObj A _ := hY
    have hepi : Epi k.π := Cofork.IsColimit.epi hk
    have : Epi k.π.hom := inferInstanceAs (Epi ((forget (D := C) A).map k.π))
    have : Epi (A ◁ k.π.hom) := inferInstanceAs (Epi ((actionLeft C A).map k.π.hom))
    exact IsLocalModObj.of_epi_whiskerLeft_hom k.π

end Mod

namespace LocalMod

/-- When `C` is abelian with biadditive tensor product and `actionLeft C A` preserves finite
colimits, `LocalMod C A` is an abelian subcategory of `Mod C A`. -/
noncomputable instance instAbelian [Abelian C] [MonoidalPreadditive C]
    {A : C} [MonObj A] [IsCommMonObj A] [PreservesFiniteColimits (actionLeft C A)] :
    Abelian (LocalMod C A) :=
  inferInstanceAs (Abelian (Mod.isLocalObjProp C A).FullSubcategory)

/-- The inclusion `LocalMod.forget₂Mod C A : LocalMod C A ⥤ Mod C A` preserves finite limits. -/
noncomputable instance preservesFiniteLimitsForget₂Mod [Abelian C] [MonoidalPreadditive C]
    {A : C} [MonObj A] [IsCommMonObj A] [PreservesFiniteColimits (actionLeft C A)] :
    PreservesFiniteLimits (forget₂Mod C A) :=
  ObjectProperty.preservesFiniteLimits_ι (Mod.isLocalObjProp C A)

/-- The inclusion `LocalMod.forget₂Mod C A : LocalMod C A ⥤ Mod C A` preserves finite colimits. -/
noncomputable instance preservesFiniteColimitsForget₂Mod [Abelian C]
    [MonoidalPreadditive C] {A : C} [MonObj A] [IsCommMonObj A]
    [PreservesFiniteColimits (actionLeft C A)] :
    PreservesFiniteColimits (forget₂Mod C A) :=
  ObjectProperty.preservesFiniteColimits_ι (Mod.isLocalObjProp C A)

/-- As a fully faithful functor, `LocalMod.forget₂Mod C A` reflects finite limits. -/
noncomputable instance reflectsFiniteLimitsForget₂Mod
    {A : C} [MonObj A] [IsCommMonObj A] : ReflectsFiniteLimits (forget₂Mod C A) :=
  inferInstance

/-- As a fully faithful functor, `LocalMod.forget₂Mod C A` reflects finite colimits. -/
noncomputable instance reflectsFiniteColimitsForget₂Mod
    {A : C} [MonObj A] [IsCommMonObj A] : ReflectsFiniteColimits (forget₂Mod C A) :=
  inferInstance

/-- Over an étale algebra `A` in an abelian `SplitMonoCategory` `C` with biadditive tensor product
and `PreservesFiniteColimits (actionLeft C A)`, every monomorphism in `LocalMod C A` splits. -/
instance instSplitMonoCategory [Abelian C] [MonoidalPreadditive C] [SplitMonoCategory C]
    {A : C} [MonObj A] [IsEtaleMonObj A] [PreservesFiniteColimits (actionLeft C A)] :
    SplitMonoCategory (LocalMod C A) where
  isSplitMono_of_mono m _ := by
    have : IsSeparableMonObj A := IsEtaleMonObj.toIsSeparableMonObj
    have : (Mod.isLocalObjProp C A).ι.PreservesMonomorphisms :=
      ObjectProperty.preservesMonomorphisms_ι_of_isNormalEpiCategory (Mod.isLocalObjProp C A)
    have : IsSplitMono ((Mod.isLocalObjProp C A).ι.map m) :=
      isSplitMono_of_mono ((Mod.isLocalObjProp C A).ι.map m)
    exact IsSplitMono.mk'
      ⟨ObjectProperty.homMk (retraction ((Mod.isLocalObjProp C A).ι.map m)),
        ObjectProperty.hom_ext _ (IsSplitMono.id ((Mod.isLocalObjProp C A).ι.map m))⟩

/-- If `C` is a finite semisimple abelian braided monoidal category with biadditive tensor product
and `A` is étale with `PreservesFiniteColimits (actionLeft C A)`, then `LocalMod C A` is finite
semisimple. -/
noncomputable instance instIsFiniteSemisimpleCategory [Abelian C] [MonoidalPreadditive C]
    [TauCeti.IsFiniteSemisimpleCategory C] {A : C} [MonObj A] [IsEtaleMonObj A]
    [PreservesFiniteColimits (actionLeft C A)] :
    TauCeti.IsFiniteSemisimpleCategory (LocalMod C A) :=
  have : IsSeparableMonObj A := IsEtaleMonObj.toIsSeparableMonObj
  TauCeti.IsFiniteSemisimpleCategory.of_faithful (forget₂Mod C A)

/-- Under the hypotheses of `LocalMod.instIsFiniteSemisimpleCategory`, finiteness of simple
isomorphism classes transfers from `C` to `LocalMod C A`. -/
theorem finite_simpleClasses [Abelian C] [MonoidalPreadditive C]
    [TauCeti.IsFiniteSemisimpleCategory C] (A : C) [MonObj A] [IsEtaleMonObj A]
    [PreservesFiniteColimits (actionLeft C A)] [Finite (TauCeti.SimpleClasses C)] :
    Finite (TauCeti.SimpleClasses (LocalMod C A)) := by
  classical
  have : IsSeparableMonObj A := IsEtaleMonObj.toIsSeparableMonObj
  have : Finite (TauCeti.SimpleClasses (_root_.CategoryTheory.Mod C A)) :=
    Mod.finite_simpleClasses A
  have hsimple (S : LocalMod C A) [Simple S] : Simple S.obj := by
    refine ⟨fun {Y} f hf ↦ ?_⟩
    have : Mono f.hom :=
      inferInstanceAs (Mono ((_root_.CategoryTheory.Mod.forget (D := C) A).map f))
    let Yloc : LocalMod C A := ⟨Y, IsLocalModObj.of_mono_hom f⟩
    let floc : Yloc ⟶ S := ObjectProperty.homMk f
    have : Mono floc := (Mod.isLocalObjProp C A).ι.mono_of_mono_map hf
    have hiso : IsIso floc ↔ IsIso f :=
      ⟨fun h ↦ by let _ := h; exact inferInstanceAs (IsIso ((Mod.isLocalObjProp C A).ι.map floc)),
       fun h ↦ by
         let _ : IsIso ((Mod.isLocalObjProp C A).ι.map floc) := h
         exact isIso_of_fully_faithful (Mod.isLocalObjProp C A).ι floc⟩
    rw [← hiso, Simple.mono_isIso_iff_nonzero floc]
    exact not_congr ⟨congrArg InducedCategory.Hom.hom, fun h ↦ ObjectProperty.hom_ext _ h⟩
  refine Finite.of_injective
    (fun c : TauCeti.SimpleClasses (LocalMod C A) ↦
      have : Simple c.repr.obj := hsimple c.repr
      TauCeti.SimpleClasses.classOf c.repr.obj)
    (fun c₁ c₂ heq ↦ ?_)
  have : Simple c₁.repr.obj := hsimple c₁.repr
  have : Simple c₂.repr.obj := hsimple c₂.repr
  obtain ⟨e⟩ := (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso c₁.repr.obj c₂.repr.obj).mp heq
  exact (TauCeti.SimpleClasses.eq_iff_nonempty_iso c₁ c₂).mpr ⟨(Mod.isLocalObjProp C A).isoMk e⟩

end LocalMod

end PreadditiveAndAbelian

end LocalModClosureAndAbelian

/-! ### Braided monoidal structure on dyslectic modules -/

section BraidedLocalMod

namespace Mod

open _root_.CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
  {A : C} [MonObj A] [IsCommMonObj A]

/-- The balanced tensor product `M ⊗ N` of two dyslectic left `A`-modules is dyslectic. -/
instance instIsLocalModObjTensor (M N : _root_.CategoryTheory.Mod C A)
    [IsLocalModObj A M.X] [IsLocalModObj A N.X] :
    IsLocalModObj A (M ⊗ N).X where
  double_braiding_smul := by
    rw [← cancel_epi (A ◁ tensorπ M N), braiding_naturality_right_assoc,
      braiding_naturality_left_assoc, whiskerLeft_tensorπ_smul,
      braiding_tensor_right_hom, braiding_tensor_left_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, IsLocalModObj.braiding_smul_eq_inv_braiding_smul A M.X,
      tensorπ_condition, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
      Category.assoc, IsLocalModObj.double_braiding_smul (A := A) (M := N.X),
      ← tensorπ_condition, ← comp_whiskerRight_assoc, Iso.hom_inv_id_assoc]

/-- When `M` is dyslectic, `(β_ M.X N.X).hom ≫ tensorπ N M` respects `A`-balancing without assuming
`C` is symmetric. -/
theorem braiding_hom_tensorπ_condition (M N : _root_.CategoryTheory.Mod C A)
    [IsLocalModObj A M.X] :
    ((β_ A M.X).inv ≫ γ[A, M.X]) ▷ N.X ≫ (β_ M.X N.X).hom ≫ tensorπ N M =
      (α_ M.X A N.X).hom ≫ M.X ◁ γ[A, N.X] ≫ (β_ M.X N.X).hom ≫ tensorπ N M := by
  rw [← IsLocalModObj.braiding_smul_eq_inv_braiding_smul A M.X]
  have hcoh : (β_ (M.X ⊗ A) N.X).hom ≫ N.X ◁ (β_ M.X A).hom =
      (α_ M.X A N.X).hom ≫ (β_ M.X (A ⊗ N.X)).hom ≫ (β_ A N.X).hom ▷ M.X ≫
        (α_ N.X A M.X).hom := by
    rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
    simp only [Category.assoc]; rw [yang_baxter]
  rw [comp_whiskerRight, Category.assoc, braiding_naturality_left_assoc,
    braiding_naturality_left_assoc, braiding_naturality_right_assoc, smul_whiskerRight_tensorπ,
    reassoc_of% hcoh]

/-- When `M` is dyslectic, `(β_ M.X N.X).inv ≫ tensorπ M N` respects `A`-balancing without assuming
`C` is symmetric. -/
theorem braiding_inv_tensorπ_condition (M N : _root_.CategoryTheory.Mod C A)
    [IsLocalModObj A M.X] :
    ((β_ A N.X).inv ≫ γ[A, N.X]) ▷ M.X ≫ (β_ M.X N.X).inv ≫ tensorπ M N =
      (α_ N.X A M.X).hom ≫ N.X ◁ γ[A, M.X] ≫ (β_ M.X N.X).inv ≫ tensorπ M N := by
  have hyb : (β_ M.X (N.X ⊗ A)).inv ≫ M.X ◁ (β_ A N.X).inv =
      (α_ N.X A M.X).hom ≫ (β_ (A ⊗ M.X) N.X).inv ≫ (β_ M.X A).inv ▷ N.X ≫
        (α_ M.X A N.X).hom := by
    rw [← cancel_epi (β_ M.X (N.X ⊗ A)).hom, Iso.hom_inv_id_assoc,
      ← cancel_epi (M.X ◁ (β_ A N.X).hom), ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
      ← cancel_mono (α_ M.X A N.X).inv]
    simp only [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← cancel_mono ((β_ M.X A).hom ▷ N.X)]
    simp only [Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      Category.comp_id]
    rw [← cancel_mono (β_ (A ⊗ M.X) N.X).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [braiding_tensor_right_hom, braiding_tensor_left_hom]
    simp only [Category.assoc]
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      yang_baxter M.X A N.X =≫ (α_ N.X A M.X).inv ≫ (α_ N.X A M.X).hom
  rw [comp_whiskerRight, Category.assoc, braiding_inv_naturality_left_assoc,
    braiding_inv_naturality_left_assoc, braiding_inv_naturality_right_assoc, reassoc_of% hyb,
    ← tensorπ_condition M N, ← IsLocalModObj.braiding_smul_eq_inv_braiding_smul A M.X,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id_assoc, ← braiding_inv_naturality_right_assoc]

/-- When `N` is dyslectic, `(β_ N.X M.X).inv ≫ tensorπ N M` also respects `A`-balancing. -/
theorem braiding_swap_inv_tensorπ_condition (M N : _root_.CategoryTheory.Mod C A)
    [IsLocalModObj A N.X] :
    ((β_ A M.X).inv ≫ γ[A, M.X]) ▷ N.X ≫ (β_ N.X M.X).inv ≫ tensorπ N M =
      (α_ M.X A N.X).hom ≫ M.X ◁ γ[A, N.X] ≫ (β_ N.X M.X).inv ≫ tensorπ N M :=
  braiding_inv_tensorπ_condition N M

/-- When `N` is dyslectic, `(β_ N.X M.X).hom ≫ tensorπ M N` also respects `A`-balancing. -/
theorem braiding_swap_hom_tensorπ_condition (M N : _root_.CategoryTheory.Mod C A)
    [IsLocalModObj A N.X] :
    ((β_ A N.X).inv ≫ γ[A, N.X]) ▷ M.X ≫ (β_ N.X M.X).hom ≫ tensorπ M N =
      (α_ N.X A M.X).hom ≫ N.X ◁ γ[A, M.X] ≫ (β_ N.X M.X).hom ≫ tensorπ M N :=
  braiding_hom_tensorπ_condition N M

/-- Left `A`-linearity of `(M ⊗ N).X ⟶ (N ⊗ M).X` descended from `(β_ M.X N.X).hom`. -/
theorem smul_tensorDesc_braiding_hom (M N : _root_.CategoryTheory.Mod C A)
    [IsLocalModObj A M.X] :
    γ[A, (M ⊗ N).X] ≫
        tensorDesc ((β_ M.X N.X).hom ≫ tensorπ N M) (braiding_hom_tensorπ_condition M N) =
      A ◁ tensorDesc ((β_ M.X N.X).hom ≫ tensorπ N M) (braiding_hom_tensorπ_condition M N) ≫
        γ[A, (N ⊗ M).X] := by
  rw [← cancel_epi (A ◁ tensorπ M N), whiskerLeft_tensorπ_smul_assoc, tensorπ_tensorDesc,
    whiskerLeft_tensorπ_tensorDesc_assoc, whiskerLeft_comp_assoc, whiskerLeft_tensorπ_smul,
    smul_whiskerRight_tensorπ, braiding_naturality_left_assoc]
  simp

/-- Left `A`-linearity of `(N ⊗ M).X ⟶ (M ⊗ N).X` descended from `(β_ M.X N.X).inv`. -/
theorem smul_tensorDesc_braiding_inv (M N : _root_.CategoryTheory.Mod C A)
    [IsLocalModObj A M.X] :
    γ[A, (N ⊗ M).X] ≫
        tensorDesc ((β_ M.X N.X).inv ≫ tensorπ M N) (braiding_inv_tensorπ_condition M N) =
      A ◁ tensorDesc ((β_ M.X N.X).inv ≫ tensorπ M N) (braiding_inv_tensorπ_condition M N) ≫
        γ[A, (M ⊗ N).X] := by
  rw [← cancel_epi (A ◁ tensorπ N M), whiskerLeft_tensorπ_smul_assoc, tensorπ_tensorDesc,
    whiskerLeft_tensorπ_tensorDesc_assoc, whiskerLeft_comp_assoc, whiskerLeft_tensorπ_smul,
    braiding_inv_naturality_left_assoc]
  have hsmul : γ[A, M.X] ▷ N.X ≫ tensorπ M N =
      (β_ M.X A).inv ▷ N.X ≫ (α_ M.X A N.X).hom ≫ M.X ◁ γ[A, N.X] ≫ tensorπ M N := by
    rw [← tensorπ_condition M N, ← IsLocalModObj.braiding_smul_eq_inv_braiding_smul A M.X,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  rw [hsmul]; simp

/-- The descended `A`-module braiding isomorphism `M ⊗ N ≅ N ⊗ M` in `Mod C A` whenever `M` is
dyslectic. -/
@[expose]
noncomputable def localBraiding (M N : _root_.CategoryTheory.Mod C A) [IsLocalModObj A M.X] :
    M ⊗ N ≅ N ⊗ M where
  hom := Hom.mk' (tensorDesc ((β_ M.X N.X).hom ≫ tensorπ N M) (braiding_hom_tensorπ_condition M N))
    (smul_tensorDesc_braiding_hom M N)
  inv := Hom.mk' (tensorDesc ((β_ M.X N.X).inv ≫ tensorπ M N) (braiding_inv_tensorπ_condition M N))
    (smul_tensorDesc_braiding_inv M N)
  hom_inv_id := by apply hom_ext; apply tensor_hom_ext; simp
  inv_hom_id := by apply hom_ext; apply tensor_hom_ext; simp

/-- On representatives, `(localBraiding M N).hom` acts as `(β_ M.X N.X).hom`. -/
@[reassoc (attr := simp, grind =)]
theorem tensorπ_localBraiding_hom_hom (M N : _root_.CategoryTheory.Mod C A)
    [IsLocalModObj A M.X] :
    tensorπ M N ≫ (localBraiding M N).hom.hom = (β_ M.X N.X).hom ≫ tensorπ N M :=
  tensorπ_tensorDesc _ _

/-- On representatives, `(localBraiding M N).inv` acts as `(β_ M.X N.X).inv`. -/
@[reassoc (attr := simp, grind =)]
theorem tensorπ_localBraiding_inv_hom (M N : _root_.CategoryTheory.Mod C A)
    [IsLocalModObj A M.X] :
    tensorπ N M ≫ (localBraiding M N).inv.hom = (β_ M.X N.X).inv ≫ tensorπ M N :=
  tensorπ_tensorDesc _ _

/-- Naturality of `Mod.localBraiding` in its first (dyslectic) variable. -/
@[reassoc]
theorem localBraiding_naturality_left {M M' : _root_.CategoryTheory.Mod C A}
    [IsLocalModObj A M.X] [IsLocalModObj A M'.X] (f : M ⟶ M')
    (N : _root_.CategoryTheory.Mod C A) :
    f ▷ N ≫ (localBraiding M' N).hom = (localBraiding M N).hom ≫ N ◁ f := by
  apply hom_ext; apply tensor_hom_ext; simp

/-- Naturality of `Mod.localBraiding` in its second variable. -/
@[reassoc]
theorem localBraiding_naturality_right (M : _root_.CategoryTheory.Mod C A)
    [IsLocalModObj A M.X] {N N' : _root_.CategoryTheory.Mod C A} (g : N ⟶ N') :
    M ◁ g ≫ (localBraiding M N').hom = (localBraiding M N).hom ≫ g ▷ M := by
  apply hom_ext; apply tensor_hom_ext; simp

/-- Forward hexagon identity for `Mod.localBraiding` on dyslectic modules. -/
@[reassoc]
theorem localBraiding_hexagon_forward (M N P : _root_.CategoryTheory.Mod C A)
    [IsLocalModObj A M.X] :
    (α_ M N P).hom ≫ (localBraiding M (N ⊗ P)).hom ≫ (α_ N P M).hom =
      (localBraiding M N).hom ▷ P ≫ (α_ N M P).hom ≫ N ◁ (localBraiding M P).hom := by
  apply hom_ext
  rw [← cancel_epi (tensorπ M N ▷ P.X ≫ tensorπ (M ⊗ N) P)]
  have h1 := congrArg (· ▷ P.X) (tensorπ_localBraiding_hom_hom M N)
  simp only [comp_whiskerRight] at h1
  have h2 := congrArg (N.X ◁ ·) (tensorπ_localBraiding_hom_hom M P)
  simp only [whiskerLeft_comp] at h2
  simp [tensorπ_associator_hom_hom, tensorπ_associator_hom_hom_assoc,
    reassoc_of% h1, reassoc_of% h2]

/-- Reverse hexagon identity for `Mod.localBraiding` on dyslectic modules. -/
@[reassoc]
theorem localBraiding_hexagon_reverse (M N P : _root_.CategoryTheory.Mod C A)
    [IsLocalModObj A M.X] [IsLocalModObj A N.X] :
    (α_ M N P).inv ≫ (localBraiding (M ⊗ N) P).hom ≫ (α_ P M N).inv =
      M ◁ (localBraiding N P).hom ≫ (α_ M P N).inv ≫ (localBraiding M P).hom ▷ N := by
  apply hom_ext
  rw [← cancel_epi (M.X ◁ tensorπ N P ≫ tensorπ M (N ⊗ P))]
  have h1 := congrArg (M.X ◁ ·) (tensorπ_localBraiding_hom_hom N P)
  simp only [whiskerLeft_comp] at h1
  have h2 := congrArg (· ▷ N.X) (tensorπ_localBraiding_hom_hom M P)
  simp only [comp_whiskerRight] at h2
  simp [tensorπ_associator_inv_hom, tensorπ_associator_inv_hom_assoc,
    reassoc_of% h1, reassoc_of% h2]

/-- `Mod.isLocalObjProp C A` contains the monoidal unit `𝟙_ (Mod C A) = Mod.regular A`. -/
instance instContainsUnitIsLocalObjProp : (isLocalObjProp C A).ContainsUnit where
  prop_unit := isLocalModObj_regular

/-- `Mod.isLocalObjProp C A` is a monoidal object property on `Mod C A`. -/
instance instIsMonoidalIsLocalObjProp : (isLocalObjProp C A).IsMonoidal where
  prop_tensor M N hM hN :=
    have : IsLocalModObj A M.X := hM
    have : IsLocalModObj A N.X := hN
    inferInstanceAs (IsLocalModObj A (M ⊗ N).X)

end Mod

namespace LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
  {A : C} [MonObj A] [IsCommMonObj A]

/-- Monoidal category structure on `LocalMod C A` under the balanced tensor product `⊗_A`. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (LocalMod C A) :=
  inferInstanceAs (MonoidalCategory (Mod.isLocalObjProp C A).FullSubcategory)

/-- The inclusion `LocalMod.forget₂Mod C A : LocalMod C A ⥤ Mod C A` is strong monoidal. -/
noncomputable instance instMonoidalForget₂Mod : (forget₂Mod C A).Monoidal :=
  inferInstanceAs (Mod.isLocalObjProp C A).ι.Monoidal

/-- The braiding isomorphism `M ⊗ N ≅ N ⊗ M` in `LocalMod C A`. -/
@[expose]
noncomputable def braiding (M N : LocalMod C A) : M ⊗ N ≅ N ⊗ M :=
  (Mod.isLocalObjProp C A).isoMk (Mod.localBraiding M.obj N.obj)

/-- Underlying forward morphism of `LocalMod.braiding` in `Mod C A`. -/
@[simp, grind =]
theorem braiding_hom_hom (M N : LocalMod C A) :
    (braiding M N).hom.hom = (Mod.localBraiding M.obj N.obj).hom := rfl

/-- Underlying inverse morphism of `LocalMod.braiding` in `Mod C A`. -/
@[simp, grind =]
theorem braiding_inv_hom (M N : LocalMod C A) :
    (braiding M N).inv.hom = (Mod.localBraiding M.obj N.obj).inv := rfl

/-- Dyslectic left `A`-modules form a braided monoidal category under `⊗_A`. -/
noncomputable instance instBraidedCategory : BraidedCategory (LocalMod C A) where
  braiding := braiding
  braiding_naturality_right M {_ _} g :=
    ObjectProperty.hom_ext _ (Mod.localBraiding_naturality_right M.obj g.hom)
  braiding_naturality_left {_ _} f N :=
    ObjectProperty.hom_ext _ (Mod.localBraiding_naturality_left f.hom N.obj)
  hexagon_forward M N P :=
    ObjectProperty.hom_ext _ (Mod.localBraiding_hexagon_forward M.obj N.obj P.obj)
  hexagon_reverse M N P :=
    ObjectProperty.hom_ext _ (Mod.localBraiding_hexagon_reverse M.obj N.obj P.obj)

end LocalMod

end BraidedLocalMod

end PaperLib.CategoryTheory
