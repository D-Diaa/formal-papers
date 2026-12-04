module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ModuleEmbedding.GabrielPopescu

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Abelian.Projective.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced

/-!
# Abstract Beilinson--Bernstein Categorical Affinity and Localization

This module develops the homological and categorical localization theory underlying the
Beilinson--Bernstein equivalence between modules over the endomorphism algebra of a global-section
object and an abelian category. Given an object `P` of a category `C`, we introduce the
Beilinson--Bernstein affinity predicate `PaperLib.CategoryTheory.IsBBAffine P` combining
projectivity of `P` (`CategoryTheory.Projective P`, corresponding to higher-cohomology vanishing
of global sections) with the separator property (`CategoryTheory.IsSeparator P`, corresponding to
global generation and faithfulness of global sections).

In any abelian category `C`, the functor
`CategoryTheory.preadditiveCoyonedaObj P : C ⥤ ModuleCat.{v} (End P)ᵐᵒᵖ`
preserves finite limits unconditionally and finite colimits iff `P` is projective. When `P` is
Beilinson--Bernstein affine, `preadditiveCoyonedaObj P` is faithful, detects zero objects, and
reflects monomorphisms, epimorphisms, and isomorphisms. For any adjunction
`Δ ⊣ preadditiveCoyonedaObj P`, we relate unit invertibility on `(End P)ᵐᵒᵖ` to `Hom(P, P)` and
`adj.counit.app P`, extend unit invertibility to all `(End P)ᵐᵒᵖ`-modules via free presentations
under coproduct preservation, establish the exact equivalence `ModuleCat.{v} (End P)ᵐᵒᵖ ≌ C` and
its converse, specialize to Grothendieck abelian categories via the Gabriel--Popescu adjunction,
and contrast the regular model `ModuleCat.of R R` against the singular wall summand in
`ModuleCat (R × R)`.

## Main definitions

* `PaperLib.CategoryTheory.IsBBAffine`: mixin class asserting `Projective P` and `IsSeparator P`.
* `PaperLib.CategoryTheory.preadditiveCoyonedaObjSelfIso`: canonical `(End P)ᵐᵒᵖ`-module
  isomorphism `(preadditiveCoyonedaObj P).obj P ≅ ModuleCat.of (End P)ᵐᵒᵖ (End P)ᵐᵒᵖ`.
* `PaperLib.CategoryTheory.fullyFaithfulLeftAdjointOfIsIsoUnitRegular`: full faithfulness of the
  left adjoint `Δ` from regular-module unit invertibility under coproduct preservation.
* `PaperLib.CategoryTheory.beilinsonBernsteinEquivalence`: abstract Beilinson--Bernstein
  equivalence `ModuleCat.{v} (End P)ᵐᵒᵖ ≌ C` from `[IsBBAffine P]` and unit invertibility.
* `PaperLib.CategoryTheory.IsGrothendieckAbelian.grothendieckBBEquivalence`: specialization to a
  compact projective separator in a Grothendieck abelian category via the Gabriel--Popescu
  adjunction.
* `PaperLib.ModuleCat.regularBBEquivalence`: regular dominant model equivalence for
  `ModuleCat.of R R`.
* `PaperLib.ModuleCat.singularWallProj`, `PaperLib.ModuleCat.singularWallKernel`,
  `PaperLib.ModuleCat.singularWallBiprodIso`: singular wall direct-summand model in
  `ModuleCat (R × R)`.

## Main results

* `PaperLib.CategoryTheory.IsBBAffine.of_retract`, `PaperLib.CategoryTheory.IsBBAffine.of_iso`,
  `PaperLib.CategoryTheory.isBBAffine_iff_of_iso`,
  `PaperLib.CategoryTheory.IsBBAffine.of_equivalence`,
  `PaperLib.CategoryTheory.Equivalence.isBBAffine_iff`: retract, isomorphism, and equivalence
  invariance of `IsBBAffine`.
* `PaperLib.CategoryTheory.exact_preadditiveCoyonedaObj_iff_projective`,
  `PaperLib.CategoryTheory.isZero_preadditiveCoyonedaObj_iff`,
  `PaperLib.CategoryTheory.subsingleton_preadditiveCoyonedaObj_iff`,
  `PaperLib.CategoryTheory.mono_map_preadditiveCoyonedaObj_iff`,
  `PaperLib.CategoryTheory.epi_map_preadditiveCoyonedaObj_iff`,
  `PaperLib.CategoryTheory.isIso_map_preadditiveCoyonedaObj_iff`: exactness, zero-object
  detection, and conservativity of `preadditiveCoyonedaObj P`.
* `PaperLib.CategoryTheory.isIso_unit_regular_iff`,
  `PaperLib.CategoryTheory.isIso_unit_regular_of_isIso_counit_self`,
  `PaperLib.CategoryTheory.isIso_unit_app_of_isIso_unit_regular`: regular-module unit criteria and
  free-presentation extension to all `(End P)ᵐᵒᵖ`-modules.
* `PaperLib.CategoryTheory.isIso_counit_app_of_isBBAffine`,
  `PaperLib.CategoryTheory.isBBAffine_of_isIso_unit_counit`,
  `PaperLib.CategoryTheory.isIso_unit_and_counit_iff_isBBAffine`: abstract Beilinson--Bernstein
  counit theorem and its sharp converse.
* `PaperLib.ModuleCat.instIsBBAffineSelf`,
  `PaperLib.ModuleCat.not_faithful_preadditiveCoyonedaObj_singularWallProj`,
  `PaperLib.ModuleCat.not_isBBAffine_singularWallProj`,
  `PaperLib.ModuleCat.exists_nontrivial_isBBAffine`,
  `PaperLib.ModuleCat.exists_nontrivial_not_isBBAffine`: regular dominant versus singular wall
  parameter models and nontrivial witnesses.

## References

* R. Hotta, K. Takeuchi, T. Tanisaki, *D-Modules, Perverse Sheaves, and Representation Theory*,
  Progress in Mathematics, Birkhäuser, 2008. DOI: `10.1007/978-0-8176-4523-6`.
* M. Kashiwara, P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften, Springer, 2006. DOI: `10.1007/3-540-27950-4`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics, Cambridge University Press, 1994. DOI: `10.1017/cbo9781139644136`.
-/

public section

universe v u v' u'

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite ZeroObject

/-! ### Beilinson--Bernstein Categorical Affinity -/

section Affinity

variable {C : Type u} [Category.{v} C]

/-- An object `P` in a category `C` is *Beilinson--Bernstein affine* (a projective separator) if
`P` is projective in `C` and `P` is a separator of `C`. -/
class IsBBAffine (P : C) : Prop where
  /-- The underlying projectivity of a Beilinson--Bernstein affine object. -/
  toProjective : Projective P
  /-- The underlying separator property of a Beilinson--Bernstein affine object. -/
  isSeparator_self : IsSeparator P

/-- Definitional equality unpacking `PaperLib.CategoryTheory.IsBBAffine P` as
`Projective P ∧ IsSeparator P`. -/
theorem isBBAffine_def (P : C) : IsBBAffine P = (Projective P ∧ IsSeparator P) :=
  propext ⟨fun h ↦ ⟨h.toProjective, h.isSeparator_self⟩,
    fun ⟨h₁, h₂⟩ ↦ @IsBBAffine.mk _ _ P h₁ h₂⟩

/-- Unfolding equivalence for `PaperLib.CategoryTheory.IsBBAffine P` as
`Projective P ∧ IsSeparator P`. -/
@[grind =]
theorem isBBAffine_iff (P : C) : IsBBAffine P ↔ Projective P ∧ IsSeparator P :=
  ⟨fun h ↦ ⟨h.toProjective, h.isSeparator_self⟩,
    fun ⟨h₁, h₂⟩ ↦ @IsBBAffine.mk _ _ P h₁ h₂⟩

/-- Extract `Projective P` from `hP : IsBBAffine P`. -/
theorem IsBBAffine.projective {P : C} (hP : IsBBAffine P) : Projective P := hP.toProjective

/-- Extract `IsSeparator P` from `hP : IsBBAffine P`. -/
theorem IsBBAffine.isSeparator {P : C} (hP : IsBBAffine P) : IsSeparator P := hP.isSeparator_self

/-- Construct `IsBBAffine P` from `Projective P` and `IsSeparator P`. -/
theorem IsBBAffine.of_projective_of_isSeparator {P : C} [hproj : Projective P]
    (hsep : IsSeparator P) : IsBBAffine P :=
  @IsBBAffine.mk _ _ P hproj hsep

/-- If `P` is a retract of `Q` (`r : Retract P Q`), `Q` is projective, and `P` is
Beilinson--Bernstein affine, then `Q` is also Beilinson--Bernstein affine. -/
theorem IsBBAffine.of_retract {P Q : C} (r : Retract P Q) [Projective Q] (hP : IsBBAffine P) :
    IsBBAffine Q where
  toProjective := inferInstance
  isSeparator_self := by
    rw [isSeparator_def]
    intro X Y f g hfg
    refine hP.isSeparator.def f g fun h ↦ ?_
    have hcomp := hfg (r.r ≫ h)
    calc
      h ≫ f = (r.i ≫ r.r) ≫ h ≫ f := by rw [r.retract, Category.id_comp]
      _ = r.i ≫ (r.r ≫ h) ≫ f := by simp only [Category.assoc]
      _ = r.i ≫ (r.r ≫ h) ≫ g := by rw [hcomp]
      _ = (r.i ≫ r.r) ≫ h ≫ g := by simp only [Category.assoc]
      _ = h ≫ g := by rw [r.retract, Category.id_comp]

/-- Transfer `IsBBAffine` across an isomorphism `P ≅ Q`. -/
theorem IsBBAffine.of_iso {P Q : C} (e : P ≅ Q) (hP : IsBBAffine P) : IsBBAffine Q :=
  have : Projective Q := Projective.of_iso e hP.projective
  IsBBAffine.of_retract e.retract hP

/-- `IsBBAffine` is invariant under isomorphism. -/
theorem isBBAffine_iff_of_iso {P Q : C} (e : P ≅ Q) : IsBBAffine P ↔ IsBBAffine Q :=
  ⟨IsBBAffine.of_iso e, IsBBAffine.of_iso e.symm⟩

/-- Transfer `IsBBAffine` forward along an equivalence of categories `E : C ≌ D`. -/
theorem IsBBAffine.of_equivalence {D : Type u'} [Category.{v'} D] {P : C}
    (hP : IsBBAffine P) (E : C ≌ D) : IsBBAffine (E.functor.obj P) :=
  @IsBBAffine.mk _ _ _ ((E.map_projective_iff P).mpr hP.projective)
    (hP.isSeparator.of_equivalence E)

/-- Equivalence of categories preserves and reflects `IsBBAffine`. -/
theorem Equivalence.isBBAffine_iff {D : Type u'} [Category.{v'} D] (E : C ≌ D) (P : C) :
    IsBBAffine (E.functor.obj P) ↔ IsBBAffine P :=
  ⟨fun h ↦ IsBBAffine.of_iso (E.unitIso.app P).symm (h.of_equivalence E.symm),
    fun h ↦ h.of_equivalence E⟩

end Affinity

/-! ### Exactness, Zero Detection, and Conservativity of Global Sections -/

section AbelianExactnessAndConservativity

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An object `P` in an abelian category `C` is projective if and only if its global-section
functor `preadditiveCoyonedaObj P` preserves both finite limits and finite colimits (is exact). -/
theorem exact_preadditiveCoyonedaObj_iff_projective (P : C) :
    (PreservesFiniteLimits (preadditiveCoyonedaObj P) ∧
      PreservesFiniteColimits (preadditiveCoyonedaObj P)) ↔
      Projective P :=
  ⟨fun ⟨_, hcolim⟩ ↦ @projective_of_preservesFiniteColimits_preadditiveCoyonedaObj _ _ _ P hcolim,
    fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

namespace IsBBAffine

/-- When `P` is Beilinson--Bernstein affine, its global-section functor
`preadditiveCoyonedaObj P` is faithful. -/
scoped instance faithful_preadditiveCoyonedaObj (P : C) [hP : IsBBAffine P] :
    (preadditiveCoyonedaObj P).Faithful :=
  (isSeparator_iff_faithful_preadditiveCoyonedaObj P).mp hP.isSeparator

end IsBBAffine

open scoped IsBBAffine

/-- When `P` is Beilinson--Bernstein affine in an abelian category `C`, the global-section module
`(preadditiveCoyonedaObj P).obj X` is a zero object if and only if `X` is a zero object in `C`. -/
@[simp]
theorem isZero_preadditiveCoyonedaObj_iff (P : C) [IsBBAffine P] (X : C) :
    IsZero ((preadditiveCoyonedaObj P).obj X) ↔ IsZero X := by
  refine ⟨fun h ↦ ?_, fun h ↦ (preadditiveCoyonedaObj P).map_isZero h⟩
  rw [IsZero.iff_id_eq_zero]
  refine (preadditiveCoyonedaObj P).map_injective ?_
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact h.eq_of_src _ _

/-- When `P` is Beilinson--Bernstein affine in an abelian category `C`, the underlying type of
global sections `(preadditiveCoyonedaObj P).obj X` is a subsingleton if and only if `X` is a zero
object in `C`. -/
theorem subsingleton_preadditiveCoyonedaObj_iff (P : C) [IsBBAffine P] (X : C) :
    Subsingleton ((preadditiveCoyonedaObj P).obj X) ↔ IsZero X := by
  rw [← isZero_preadditiveCoyonedaObj_iff P X]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun a b ↦ ?_⟩⟩
  · rw [IsZero.iff_id_eq_zero]
    ext g
    exact Subsingleton.elim _ _
  · have hid : 𝟙 ((preadditiveCoyonedaObj P).obj X) = 0 := h.eq_of_src _ _
    have ha : a = 0 := ConcreteCategory.congr_hom hid a
    have hb : b = 0 := ConcreteCategory.congr_hom hid b
    exact ha.trans hb.symm

namespace IsBBAffine

/-- When `P` is Beilinson--Bernstein affine in an abelian category `C`, its global-section functor
`preadditiveCoyonedaObj P` reflects monomorphisms. -/
scoped instance reflectsMonomorphisms_preadditiveCoyonedaObj (P : C) [IsBBAffine P] :
    (preadditiveCoyonedaObj P).ReflectsMonomorphisms := inferInstance

/-- When `P` is Beilinson--Bernstein affine in an abelian category `C`, its global-section functor
`preadditiveCoyonedaObj P` reflects epimorphisms. -/
scoped instance reflectsEpimorphisms_preadditiveCoyonedaObj (P : C) [hP : IsBBAffine P] :
    (preadditiveCoyonedaObj P).ReflectsEpimorphisms where
  reflects {X Y} f _ := by
    have : Projective P := hP.projective
    let e := PreservesCokernel.iso (preadditiveCoyonedaObj P) f
    have hcok : IsZero (cokernel ((preadditiveCoyonedaObj P).map f)) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (cokernel.π ((preadditiveCoyonedaObj P).map f)),
        Category.comp_id, Limits.comp_zero, ← cancel_epi ((preadditiveCoyonedaObj P).map f),
        cokernel.condition, Limits.comp_zero]
    have hcok0 : IsZero (cokernel f) :=
      (isZero_preadditiveCoyonedaObj_iff P (cokernel f)).mp (hcok.of_iso e)
    exact Abelian.epi_of_cokernel_π_eq_zero f (hcok0.eq_of_tgt _ _)

/-- When `P` is Beilinson--Bernstein affine in an abelian category `C`, its global-section functor
`preadditiveCoyonedaObj P` is conservative (reflects isomorphisms). -/
scoped instance reflectsIsomorphisms_preadditiveCoyonedaObj (P : C) [IsBBAffine P] :
    (preadditiveCoyonedaObj P).ReflectsIsomorphisms := inferInstance

end IsBBAffine

open scoped IsBBAffine

/-- When `P` is Beilinson--Bernstein affine in an abelian category `C`, a morphism `f` is a
monomorphism if and only if `(preadditiveCoyonedaObj P).map f` is a monomorphism. -/
theorem mono_map_preadditiveCoyonedaObj_iff (P : C) [hP : IsBBAffine P] {X Y : C} (f : X ⟶ Y) :
    Mono ((preadditiveCoyonedaObj P).map f) ↔ Mono f :=
  ⟨fun h ↦ (preadditiveCoyonedaObj P).mono_of_mono_map h,
    fun _ ↦ have : Projective P := hP.projective; inferInstance⟩

/-- When `P` is Beilinson--Bernstein affine in an abelian category `C`, a morphism `f` is an
epimorphism if and only if `(preadditiveCoyonedaObj P).map f` is an epimorphism. -/
theorem epi_map_preadditiveCoyonedaObj_iff (P : C) [hP : IsBBAffine P] {X Y : C} (f : X ⟶ Y) :
    Epi ((preadditiveCoyonedaObj P).map f) ↔ Epi f :=
  ⟨fun h ↦ (preadditiveCoyonedaObj P).epi_of_epi_map h,
    fun _ ↦ have : Projective P := hP.projective; inferInstance⟩

/-- When `P` is Beilinson--Bernstein affine in an abelian category `C`, a morphism `f` is an
isomorphism if and only if `(preadditiveCoyonedaObj P).map f` is an isomorphism. -/
theorem isIso_map_preadditiveCoyonedaObj_iff (P : C) [IsBBAffine P] {X Y : C} (f : X ⟶ Y) :
    IsIso ((preadditiveCoyonedaObj P).map f) ↔ IsIso f :=
  ⟨fun _ ↦ isIso_of_reflects_iso f (preadditiveCoyonedaObj P), fun _ ↦ inferInstance⟩

end AbelianExactnessAndConservativity

/-! ### Regular-Module Unit Criteria and Free-Presentation Colimit Extension -/

section PreadditiveSelfIso

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The canonical `(End P)ᵐᵒᵖ`-module isomorphism `(preadditiveCoyonedaObj P).obj P ≅ (End P)ᵐᵒᵖ`
identifying endomorphisms `P ⟶ P` with the regular left `(End P)ᵐᵒᵖ`-module. -/
@[expose] def preadditiveCoyonedaObjSelfIso (P : C) :
    (preadditiveCoyonedaObj P).obj P ≅ ModuleCat.of (End P)ᵐᵒᵖ (End P)ᵐᵒᵖ :=
  (Preadditive.homSelfLinearEquivEndMulOpposite P).toModuleIso

/-- Forward morphism evaluation of `preadditiveCoyonedaObjSelfIso P`. -/
@[simp, grind =] theorem preadditiveCoyonedaObjSelfIso_hom_apply (P : C) (f : P ⟶ P) :
    (preadditiveCoyonedaObjSelfIso P).hom f = MulOpposite.op (End.of f) := rfl

/-- Inverse morphism evaluation of `preadditiveCoyonedaObjSelfIso P`. -/
@[simp, grind =] theorem preadditiveCoyonedaObjSelfIso_inv_apply (P : C) (x : (End P)ᵐᵒᵖ) :
    (preadditiveCoyonedaObjSelfIso P).inv x = (MulOpposite.unop x).asHom := rfl

/-- For any localization adjunction `adj : Δ ⊣ preadditiveCoyonedaObj P`, the unit component at the
regular module `(End P)ᵐᵒᵖ` is an isomorphism if and only if the unit component at
`(preadditiveCoyonedaObj P).obj P` is an isomorphism. -/
theorem isIso_unit_regular_iff {P : C} {Δ : ModuleCat.{v} (End P)ᵐᵒᵖ ⥤ C}
    (adj : Δ ⊣ preadditiveCoyonedaObj P) :
    IsIso (adj.unit.app (ModuleCat.of (End P)ᵐᵒᵖ (End P)ᵐᵒᵖ)) ↔
      IsIso (adj.unit.app ((preadditiveCoyonedaObj P).obj P)) :=
  NatTrans.isIso_app_iff_of_iso adj.unit (preadditiveCoyonedaObjSelfIso P).symm

/-- For any localization adjunction `adj : Δ ⊣ preadditiveCoyonedaObj P`, if the counit component
`adj.counit.app P : Δ.obj ((preadditiveCoyonedaObj P).obj P) ⟶ P` is an isomorphism, then the unit
component `adj.unit.app (ModuleCat.of (End P)ᵐᵒᵖ (End P)ᵐᵒᵖ)` on the regular module is automatically
an isomorphism by the right triangle identity. -/
theorem isIso_unit_regular_of_isIso_counit_self {P : C} {Δ : ModuleCat.{v} (End P)ᵐᵒᵖ ⥤ C}
    (adj : Δ ⊣ preadditiveCoyonedaObj P) [IsIso (adj.counit.app P)] :
    IsIso (adj.unit.app (ModuleCat.of (End P)ᵐᵒᵖ (End P)ᵐᵒᵖ)) := by
  rw [isIso_unit_regular_iff adj]
  exact isIso_of_comp_hom_eq_id _ (adj.right_triangle_components P)

end PreadditiveSelfIso

section FreePresentationHelpers

private noncomputable def moduleFreeSurj (E : Type v) [Ring E] (N : ModuleCat.{v} E) :
    (∐ fun _ : N ↦ ModuleCat.of E E) ⟶ N :=
  Limits.Sigma.desc fun n : N ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton E N n)

private lemma epi_moduleFreeSurj (E : Type v) [Ring E] (N : ModuleCat.{v} E) :
    Epi (moduleFreeSurj E N) := by
  rw [ModuleCat.epi_iff_surjective]
  intro n
  have hn : Limits.Sigma.ι (fun _ : N ↦ ModuleCat.of E E) n ≫ moduleFreeSurj E N =
      ModuleCat.ofHom (LinearMap.toSpanSingleton E N n) :=
    Limits.Sigma.ι_comp_desc _ n
  refine ⟨Limits.Sigma.ι (fun _ : N ↦ ModuleCat.of E E) n 1, ?_⟩
  simpa using ConcreteCategory.congr_hom hn (1 : E)

private noncomputable def cokernelCompKernelIso {D : Type u} [Category.{v} D] [Abelian D]
    {F₀ F₁ M : D} (p₁ : F₁ ⟶ M) [Epi p₁] (p₀ : F₀ ⟶ kernel p₁) [Epi p₀] :
    cokernel (p₀ ≫ kernel.ι p₁) ≅ M :=
  { hom := cokernel.desc (p₀ ≫ kernel.ι p₁) (cokernel.π (kernel.ι p₁))
      (by rw [Category.assoc, cokernel.condition, Limits.comp_zero])
    inv := cokernel.desc (kernel.ι p₁) (cokernel.π (p₀ ≫ kernel.ι p₁))
      (by rw [← cancel_epi p₀, ← Category.assoc, cokernel.condition, Limits.comp_zero])
    hom_inv_id := by ext; simp
    inv_hom_id := by ext; simp } ≪≫ asIso (Abelian.factorThruCoimage p₁)

end FreePresentationHelpers

section UnitExtensionAndEquivalence

variable {C : Type u} [Category.{v} C] [Abelian C] {P : C}

/-- Let `adj : Δ ⊣ preadditiveCoyonedaObj P` be a localization adjunction for a projective object
`P` in an abelian category `C` such that `preadditiveCoyonedaObj P` commutes with arbitrary small
coproducts indexed by `Type v`. If the unit component at the regular module `(End P)ᵐᵒᵖ` is an
isomorphism, then the unit component `adj.unit.app M` is an isomorphism for every
`(End P)ᵐᵒᵖ`-module `M`. -/
theorem isIso_unit_app_of_isIso_unit_regular [Projective P]
    [∀ κ : Type v, PreservesColimitsOfShape (Discrete κ) (preadditiveCoyonedaObj P)]
    {Δ : ModuleCat.{v} (End P)ᵐᵒᵖ ⥤ C} (adj : Δ ⊣ preadditiveCoyonedaObj P)
    (hreg : IsIso (adj.unit.app (ModuleCat.of (End P)ᵐᵒᵖ (End P)ᵐᵒᵖ)))
    (M : ModuleCat.{v} (End P)ᵐᵒᵖ) : IsIso (adj.unit.app M) := by
  have := adj.isLeftAdjoint
  have : PreservesColimitsOfShape WalkingParallelPair (preadditiveCoyonedaObj P) :=
    PreservesFiniteColimits.preservesFiniteColimits WalkingParallelPair
  have hfree : ∀ (κ : Type v),
      IsIso (adj.unit.app (∐ fun _ : κ ↦ ModuleCat.of (End P)ᵐᵒᵖ (End P)ᵐᵒᵖ)) := fun κ ↦ by
    let K := Discrete.functor fun _ : κ ↦ ModuleCat.of (End P)ᵐᵒᵖ (End P)ᵐᵒᵖ
    have : ∀ j : Discrete κ, IsIso ((K.whiskerLeft adj.unit).app j) := fun _ ↦ hreg
    have : IsIso (K.whiskerLeft adj.unit) := NatIso.isIso_of_isIso_app _
    exact isIso_app_coconePt_of_preservesColimit K adj.unit _ (colimit.isColimit K)
  let p₁ := moduleFreeSurj (End P)ᵐᵒᵖ M
  have hp₁ : Epi p₁ := epi_moduleFreeSurj (End P)ᵐᵒᵖ M
  let p₀ := moduleFreeSurj (End P)ᵐᵒᵖ (kernel p₁)
  have hp₀ : Epi p₀ := epi_moduleFreeSurj (End P)ᵐᵒᵖ (kernel p₁)
  let hisoM : cokernel (p₀ ≫ kernel.ι p₁) ≅ M := cokernelCompKernelIso p₁ p₀
  rw [← NatTrans.isIso_app_iff_of_iso adj.unit hisoM]
  let u := p₀ ≫ kernel.ι p₁
  have : ∀ j : WalkingParallelPair, IsIso (((parallelPair u 0).whiskerLeft adj.unit).app j) := by
    rintro (_ | _) <;> exact hfree _
  have : IsIso ((parallelPair u 0).whiskerLeft adj.unit) := NatIso.isIso_of_isIso_app _
  exact isIso_app_coconePt_of_preservesColimit (parallelPair u 0) adj.unit _ (colimit.isColimit _)

/-- Under the hypotheses of `PaperLib.CategoryTheory.isIso_unit_app_of_isIso_unit_regular`, the
localization functor `Δ : ModuleCat.{v} (End P)ᵐᵒᵖ ⥤ C` is fully faithful. -/
noncomputable def fullyFaithfulLeftAdjointOfIsIsoUnitRegular [Projective P]
    [∀ κ : Type v, PreservesColimitsOfShape (Discrete κ) (preadditiveCoyonedaObj P)]
    {Δ : ModuleCat.{v} (End P)ᵐᵒᵖ ⥤ C} (adj : Δ ⊣ preadditiveCoyonedaObj P)
    (hreg : IsIso (adj.unit.app (ModuleCat.of (End P)ᵐᵒᵖ (End P)ᵐᵒᵖ))) :
    Δ.FullyFaithful :=
  have := isIso_unit_app_of_isIso_unit_regular adj hreg
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app adj.unit
  adj.fullyFaithfulLOfIsIsoUnit

/-! ### The Abstract Beilinson--Bernstein Localization Equivalence -/

/-- **Abstract Beilinson--Bernstein Counit Theorem**: if `P` is Beilinson--Bernstein affine in an
abelian category `C` and `adj : Δ ⊣ preadditiveCoyonedaObj P` is a localization adjunction whose
unit `adj.unit.app M` is an isomorphism for every `(End P)ᵐᵒᵖ`-module `M`, then every counit
component `adj.counit.app X : Δ.obj ((preadditiveCoyonedaObj P).obj X) ⟶ X` is an isomorphism in
`C`. -/
theorem isIso_counit_app_of_isBBAffine [IsBBAffine P]
    {Δ : ModuleCat.{v} (End P)ᵐᵒᵖ ⥤ C} (adj : Δ ⊣ preadditiveCoyonedaObj P)
    (hunit : ∀ M : ModuleCat.{v} (End P)ᵐᵒᵖ, IsIso (adj.unit.app M)) (X : C) :
    IsIso (adj.counit.app X) := by
  have := IsBBAffine.reflectsIsomorphisms_preadditiveCoyonedaObj P
  have := hunit ((preadditiveCoyonedaObj P).obj X)
  have : IsIso ((preadditiveCoyonedaObj P).map (adj.counit.app X)) :=
    isIso_of_hom_comp_eq_id _ (adj.right_triangle_components X)
  exact isIso_of_reflects_iso (adj.counit.app X) (preadditiveCoyonedaObj P)

/-- **Abstract Beilinson--Bernstein Localization Equivalence**: given a Beilinson--Bernstein affine
object `P` in an abelian category `C` and a localization adjunction
`adj : Δ ⊣ preadditiveCoyonedaObj P` whose unit components are all isomorphisms, `adj` upgrades to
an equivalence of categories `ModuleCat.{v} (End P)ᵐᵒᵖ ≌ C` with left quasi-inverse `Δ` and right
quasi-inverse `preadditiveCoyonedaObj P`. -/
@[expose] noncomputable def beilinsonBernsteinEquivalence [IsBBAffine P]
    {Δ : ModuleCat.{v} (End P)ᵐᵒᵖ ⥤ C} (adj : Δ ⊣ preadditiveCoyonedaObj P)
    (hunit : ∀ M : ModuleCat.{v} (End P)ᵐᵒᵖ, IsIso (adj.unit.app M)) :
    ModuleCat.{v} (End P)ᵐᵒᵖ ≌ C :=
  @Adjunction.toEquivalence _ _ _ _ _ _ adj hunit (isIso_counit_app_of_isBBAffine adj hunit)

/-- The forward functor of `beilinsonBernsteinEquivalence adj hunit` is `Δ`. -/
@[simp] theorem beilinsonBernsteinEquivalence_functor [IsBBAffine P]
    {Δ : ModuleCat.{v} (End P)ᵐᵒᵖ ⥤ C} (adj : Δ ⊣ preadditiveCoyonedaObj P)
    (hunit : ∀ M : ModuleCat.{v} (End P)ᵐᵒᵖ, IsIso (adj.unit.app M)) :
    (beilinsonBernsteinEquivalence adj hunit).functor = Δ := rfl

/-- The quasi-inverse functor of `beilinsonBernsteinEquivalence adj hunit` is
`preadditiveCoyonedaObj P`. -/
@[simp] theorem beilinsonBernsteinEquivalence_inverse [IsBBAffine P]
    {Δ : ModuleCat.{v} (End P)ᵐᵒᵖ ⥤ C} (adj : Δ ⊣ preadditiveCoyonedaObj P)
    (hunit : ∀ M : ModuleCat.{v} (End P)ᵐᵒᵖ, IsIso (adj.unit.app M)) :
    (beilinsonBernsteinEquivalence adj hunit).inverse = preadditiveCoyonedaObj P := rfl

/-- The localization functor `(beilinsonBernsteinEquivalence adj hunit).functor` preserves finite
limits (and hence is exact). -/
noncomputable instance preservesFiniteLimits_beilinsonBernsteinEquivalence_functor [IsBBAffine P]
    {Δ : ModuleCat.{v} (End P)ᵐᵒᵖ ⥤ C} (adj : Δ ⊣ preadditiveCoyonedaObj P)
    (hunit : ∀ M : ModuleCat.{v} (End P)ᵐᵒᵖ, IsIso (adj.unit.app M)) :
    PreservesFiniteLimits (beilinsonBernsteinEquivalence adj hunit).functor := inferInstance

/-- The localization functor `(beilinsonBernsteinEquivalence adj hunit).functor` preserves finite
colimits (and hence is exact). -/
noncomputable instance preservesFiniteColimits_beilinsonBernsteinEquivalence_functor [IsBBAffine P]
    {Δ : ModuleCat.{v} (End P)ᵐᵒᵖ ⥤ C} (adj : Δ ⊣ preadditiveCoyonedaObj P)
    (hunit : ∀ M : ModuleCat.{v} (End P)ᵐᵒᵖ, IsIso (adj.unit.app M)) :
    PreservesFiniteColimits (beilinsonBernsteinEquivalence adj hunit).functor := inferInstance

/-- The global-section functor `(beilinsonBernsteinEquivalence adj hunit).inverse` preserves finite
limits. -/
noncomputable instance preservesFiniteLimits_beilinsonBernsteinEquivalence_inverse [IsBBAffine P]
    {Δ : ModuleCat.{v} (End P)ᵐᵒᵖ ⥤ C} (adj : Δ ⊣ preadditiveCoyonedaObj P)
    (hunit : ∀ M : ModuleCat.{v} (End P)ᵐᵒᵖ, IsIso (adj.unit.app M)) :
    PreservesFiniteLimits (beilinsonBernsteinEquivalence adj hunit).inverse := inferInstance

/-- The global-section functor `(beilinsonBernsteinEquivalence adj hunit).inverse` preserves finite
colimits. -/
noncomputable instance preservesFiniteColimits_beilinsonBernsteinEquivalence_inverse [IsBBAffine P]
    {Δ : ModuleCat.{v} (End P)ᵐᵒᵖ ⥤ C} (adj : Δ ⊣ preadditiveCoyonedaObj P)
    (hunit : ∀ M : ModuleCat.{v} (End P)ᵐᵒᵖ, IsIso (adj.unit.app M)) :
    PreservesFiniteColimits (beilinsonBernsteinEquivalence adj hunit).inverse := inferInstance

private lemma isBBAffine_moduleCat_self (E : Type v) [Ring E] :
    IsBBAffine (ModuleCat.of E E) :=
  IsBBAffine.of_iso (Shrink.linearEquiv.{v} E E).toModuleIso
    (@IsBBAffine.mk _ _ _ (Projective.of_iso (Shrink.linearEquiv.{v} E E).symm.toModuleIso
      inferInstance) (ModuleCat.isSeparator.{v} E))

/-- Converse to the abstract Beilinson--Bernstein localization theorem: whenever a localization
adjunction `adj : Δ ⊣ preadditiveCoyonedaObj P` has all unit and counit components isomorphisms,
the representing object `P` is necessarily Beilinson--Bernstein affine. -/
theorem isBBAffine_of_isIso_unit_counit
    {Δ : ModuleCat.{v} (End P)ᵐᵒᵖ ⥤ C} (adj : Δ ⊣ preadditiveCoyonedaObj P)
    (hunit : ∀ M : ModuleCat.{v} (End P)ᵐᵒᵖ, IsIso (adj.unit.app M))
    (hcounit : ∀ X : C, IsIso (adj.counit.app X)) : IsBBAffine P := by
  let E := @Adjunction.toEquivalence _ _ _ _ _ _ adj hunit hcounit
  let hreg : IsBBAffine (ModuleCat.of (End P)ᵐᵒᵖ (End P)ᵐᵒᵖ) :=
    isBBAffine_moduleCat_self (End P)ᵐᵒᵖ
  let eP : E.functor.obj (ModuleCat.of (End P)ᵐᵒᵖ (End P)ᵐᵒᵖ) ≅ P :=
    E.functor.mapIso (preadditiveCoyonedaObjSelfIso P).symm ≪≫ E.counitIso.app P
  exact IsBBAffine.of_iso eP (hreg.of_equivalence E)

/-- Sharp two-way criterion for a localization adjunction `adj : Δ ⊣ preadditiveCoyonedaObj P` in
an abelian category `C` to have natural-isomorphism unit and counit: both unit and counit are
componentwise isomorphisms if and only if `P` is Beilinson--Bernstein affine and every unit
component `adj.unit.app M` is an isomorphism. -/
theorem isIso_unit_and_counit_iff_isBBAffine
    {Δ : ModuleCat.{v} (End P)ᵐᵒᵖ ⥤ C} (adj : Δ ⊣ preadditiveCoyonedaObj P) :
    ((∀ M : ModuleCat.{v} (End P)ᵐᵒᵖ, IsIso (adj.unit.app M)) ∧
      (∀ X : C, IsIso (adj.counit.app X))) ↔
      (IsBBAffine P ∧ ∀ M : ModuleCat.{v} (End P)ᵐᵒᵖ, IsIso (adj.unit.app M)) :=
  ⟨fun ⟨hunit, hcounit⟩ ↦ ⟨isBBAffine_of_isIso_unit_counit adj hunit hcounit, hunit⟩,
    fun ⟨hP, hunit⟩ ↦ ⟨hunit, @isIso_counit_app_of_isBBAffine _ _ _ P hP _ adj hunit⟩⟩

end UnitExtensionAndEquivalence

/-! ### Specialization to Grothendieck Abelian Categories -/

namespace IsGrothendieckAbelian

open _root_.CategoryTheory.IsGrothendieckAbelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  [_root_.CategoryTheory.IsGrothendieckAbelian.{v} C]

/-- In a Grothendieck abelian category `C`, if `P` is a separator, then by the Gabriel--Popescu
theorem `preadditiveCoyonedaObj P` is full and faithful, so every counit component of
`tensorObjPreadditiveCoyonedaObjAdjunction P` is an isomorphism. -/
theorem isIso_counit_tensorObj_of_isSeparator {P : C} (hP : IsSeparator P) (X : C) :
    IsIso ((tensorObjPreadditiveCoyonedaObjAdjunction P).counit.app X) := by
  have : (preadditiveCoyonedaObj P).Full := GabrielPopescu.full P hP
  have : (preadditiveCoyonedaObj P).Faithful :=
    (isSeparator_iff_faithful_preadditiveCoyonedaObj P).mp hP
  infer_instance

/-- In a Grothendieck abelian category `C`, if `P` is a compact Beilinson--Bernstein affine object
(so `P` is projective, a separator, and `preadditiveCoyonedaObj P` preserves arbitrary small
coproducts), then every unit component of `tensorObjPreadditiveCoyonedaObjAdjunction P` is an
isomorphism. -/
theorem isIso_unit_tensorObj_of_isBBAffine (P : C) [hP : IsBBAffine P]
    [∀ κ : Type v, PreservesColimitsOfShape (Discrete κ) (preadditiveCoyonedaObj P)]
    (M : ModuleCat.{v} (End P)ᵐᵒᵖ) :
    IsIso ((tensorObjPreadditiveCoyonedaObjAdjunction P).unit.app M) := by
  have : Projective P := hP.projective
  let adj := tensorObjPreadditiveCoyonedaObjAdjunction P
  have : IsIso (adj.counit.app P) := isIso_counit_tensorObj_of_isSeparator hP.isSeparator P
  have hreg : IsIso (adj.unit.app (ModuleCat.of (End P)ᵐᵒᵖ (End P)ᵐᵒᵖ)) :=
    isIso_unit_regular_of_isIso_counit_self adj
  exact isIso_unit_app_of_isIso_unit_regular adj hreg M

/-- **Grothendieck Beilinson--Bernstein Equivalence**: in any Grothendieck abelian category `C`,
every compact projective separator `P` (an object satisfying `[IsBBAffine P]` whose global-section
functor `preadditiveCoyonedaObj P` preserves small coproducts) induces an exact equivalence of
categories `ModuleCat.{v} (End P)ᵐᵒᵖ ≌ C` via the Gabriel--Popescu adjunction
`tensorObj P ⊣ preadditiveCoyonedaObj P`. -/
@[expose] noncomputable def grothendieckBBEquivalence (P : C) [IsBBAffine P]
    [∀ κ : Type v, PreservesColimitsOfShape (Discrete κ) (preadditiveCoyonedaObj P)] :
    ModuleCat.{v} (End P)ᵐᵒᵖ ≌ C :=
  beilinsonBernsteinEquivalence
    (tensorObjPreadditiveCoyonedaObjAdjunction P)
    (isIso_unit_tensorObj_of_isBBAffine P)

/-- The forward functor of `grothendieckBBEquivalence P` is `tensorObj P`. -/
@[simp] theorem grothendieckBBEquivalence_functor (P : C) [IsBBAffine P]
    [∀ κ : Type v, PreservesColimitsOfShape (Discrete κ) (preadditiveCoyonedaObj P)] :
    (grothendieckBBEquivalence P).functor = tensorObj P := rfl

/-- The quasi-inverse functor of `grothendieckBBEquivalence P` is `preadditiveCoyonedaObj P`. -/
@[simp] theorem grothendieckBBEquivalence_inverse (P : C) [IsBBAffine P]
    [∀ κ : Type v, PreservesColimitsOfShape (Discrete κ) (preadditiveCoyonedaObj P)] :
    (grothendieckBBEquivalence P).inverse = preadditiveCoyonedaObj P := rfl

end IsGrothendieckAbelian

end PaperLib.CategoryTheory

/-! ### Regular Dominant vs. Singular Wall Parameter Models in Module Categories -/

namespace PaperLib.ModuleCat

open _root_.CategoryTheory _root_.CategoryTheory.Limits ZeroObject _root_.ModuleCat
  PaperLib.CategoryTheory
open scoped PaperLib.CategoryTheory PaperLib.CategoryTheory.IsBBAffine

section RegularModel

variable (R : Type u) [Ring R]

/-- **Regular Dominant Parameter Model**: in the abelian category `ModuleCat R` over any ring `R`,
the rank-one free module `ModuleCat.of R R` is Beilinson--Bernstein affine (both projective and a
separator). -/
instance instIsBBAffineSelf : IsBBAffine (ModuleCat.of R R) :=
  IsBBAffine.of_iso (Shrink.linearEquiv.{u} R R).toModuleIso
    (@IsBBAffine.mk _ _ _ (Projective.of_iso (Shrink.linearEquiv.{u} R R).symm.toModuleIso
      inferInstance) (ModuleCat.isSeparator.{u} R))

private noncomputable def preadditiveCoyonedaObjSelfForget₂Iso :
    preadditiveCoyonedaObj (ModuleCat.of R R) ⋙
      forget₂ (ModuleCat.{u} (End (ModuleCat.of R R))ᵐᵒᵖ) AddCommGrpCat.{u} ≅
      forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} :=
  NatIso.ofComponents
    (fun M ↦ (ModuleCat.homAddEquiv.trans
      (LinearMap.ringLmapEquivSelf R ℕ M).toAddEquiv).toAddCommGrpIso)
    (fun {_ _} _ ↦ by ext (g : ModuleCat.of R R ⟶ _); rfl)

/-- For the regular module `ModuleCat.of R R`, the global-section functor
`preadditiveCoyonedaObj (ModuleCat.of R R)` preserves colimits of every small shape `J`. -/
scoped instance instPreservesColimitsOfShapePreadditiveCoyonedaObjSelf
    (J : Type u) [SmallCategory J] :
    PreservesColimitsOfShape J (preadditiveCoyonedaObj (ModuleCat.of R R)) := by
  have : PreservesColimitsOfShape J
      (preadditiveCoyonedaObj (ModuleCat.of R R) ⋙
        forget₂ (ModuleCat.{u} (End (ModuleCat.of R R))ᵐᵒᵖ) AddCommGrpCat.{u}) :=
    preservesColimitsOfShape_of_natIso (preadditiveCoyonedaObjSelfForget₂Iso R).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves
    (preadditiveCoyonedaObj (ModuleCat.of R R))
    (forget₂ (ModuleCat.{u} (End (ModuleCat.of R R))ᵐᵒᵖ) AddCommGrpCat.{u})

/-- The exact equivalence `ModuleCat.{u} (End (ModuleCat.of R R))ᵐᵒᵖ ≌ ModuleCat.{u} R` induced by
the regular Beilinson--Bernstein affine object `ModuleCat.of R R` via the Grothendieck
Beilinson--Bernstein theorem. -/
@[expose] noncomputable def regularBBEquivalence :
    ModuleCat.{u} (End (ModuleCat.of R R))ᵐᵒᵖ ≌ ModuleCat.{u} R :=
  PaperLib.CategoryTheory.IsGrothendieckAbelian.grothendieckBBEquivalence (ModuleCat.of R R)

/-- The forward functor of `regularBBEquivalence R` is `tensorObj (ModuleCat.of R R)`. -/
@[simp] theorem regularBBEquivalence_functor :
    (regularBBEquivalence R).functor =
      _root_.CategoryTheory.IsGrothendieckAbelian.tensorObj (ModuleCat.of R R) := rfl

/-- The quasi-inverse functor of `regularBBEquivalence R` is
`preadditiveCoyonedaObj (ModuleCat.of R R)`. -/
@[simp] theorem regularBBEquivalence_inverse :
    (regularBBEquivalence R).inverse = preadditiveCoyonedaObj (ModuleCat.of R R) := rfl

/-- Over a nontrivial ring `R`, the regular Beilinson--Bernstein affine object `ModuleCat.of R R`
is not a zero object. -/
theorem not_isZero_self [Nontrivial R] : ¬ IsZero (ModuleCat.of R R) := by
  rw [IsZero.iff_id_eq_zero]
  intro hid
  exact one_ne_zero (ConcreteCategory.congr_hom hid (1 : R))

end RegularModel

section SingularWallModel

variable (R : Type u) [Ring R]

/-- First-factor `(R × R)`-submodule `R × {0}` inside `R × R`, generated by the central idempotent
`(1, 0)`. -/
@[expose] def singularWallFstSubmodule : Submodule (R × R) (R × R) where
  carrier := {x : R × R | x.2 = 0}
  add_mem' ha hb := by change _ = 0 at ha hb; simp [ha, hb]
  zero_mem' := rfl
  smul_mem' _ x hx := by change x.2 = 0 at hx; simp [hx]

/-- Second-factor `(R × R)`-submodule `{0} × R` inside `R × R`, forming the kernel of global
sections on the singular wall. -/
@[expose] def singularWallSndSubmodule : Submodule (R × R) (R × R) where
  carrier := {x : R × R | x.1 = 0}
  add_mem' ha hb := by change _ = 0 at ha hb; simp [ha, hb]
  zero_mem' := rfl
  smul_mem' _ x hx := by change x.1 = 0 at hx; simp [hx]

/-- Definitional description of membership in `PaperLib.ModuleCat.singularWallFstSubmodule R`. -/
theorem singularWallFstSubmodule_def (x : R × R) :
    (x ∈ singularWallFstSubmodule R) = (x.2 = 0) := rfl

/-- Membership characterization for `PaperLib.ModuleCat.singularWallFstSubmodule R`. -/
@[simp, grind =] theorem mem_singularWallFstSubmodule_iff (x : R × R) :
    x ∈ singularWallFstSubmodule R ↔ x.2 = 0 := Iff.rfl

/-- Definitional description of membership in `PaperLib.ModuleCat.singularWallSndSubmodule R`. -/
theorem singularWallSndSubmodule_def (x : R × R) :
    (x ∈ singularWallSndSubmodule R) = (x.1 = 0) := rfl

/-- Membership characterization for `PaperLib.ModuleCat.singularWallSndSubmodule R`. -/
@[simp, grind =] theorem mem_singularWallSndSubmodule_iff (x : R × R) :
    x ∈ singularWallSndSubmodule R ↔ x.1 = 0 := Iff.rfl

/-- **Singular Wall Projective Object**: the first-factor projective summand `R × {0}` in the
product abelian category `ModuleCat (R × R)`. -/
@[expose] def singularWallProj : ModuleCat.{u} (R × R) :=
  ModuleCat.of (R × R) (singularWallFstSubmodule R)

/-- Definitional unfolding of `PaperLib.ModuleCat.singularWallProj R`. -/
theorem singularWallProj_def :
    singularWallProj R = ModuleCat.of (R × R) (singularWallFstSubmodule R) := rfl

/-- **Singular Wall Kernel Object**: the second-factor summand `{0} × R` in `ModuleCat (R × R)`
annihilated by `Hom(singularWallProj R, -)`. -/
@[expose] def singularWallKernel : ModuleCat.{u} (R × R) :=
  ModuleCat.of (R × R) (singularWallSndSubmodule R)

/-- Definitional unfolding of `PaperLib.ModuleCat.singularWallKernel R`. -/
theorem singularWallKernel_def :
    singularWallKernel R = ModuleCat.of (R × R) (singularWallSndSubmodule R) := rfl

/-- Explicit `(R × R)`-linear equivalence decomposing `R × R` as the direct sum
`singularWallFstSubmodule R × singularWallSndSubmodule R`. -/
@[expose] def singularWallProdLinearEquiv :
    (singularWallFstSubmodule R × singularWallSndSubmodule R) ≃ₗ[R × R] (R × R) where
  toFun p := (p.1.1.1, p.2.1.2)
  invFun y := (⟨(y.1, 0), rfl⟩, ⟨(0, y.2), rfl⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by
    ext : 1
    · ext; exacts [rfl, p.1.2.symm]
    · ext; exacts [p.2.2.symm, rfl]
  right_inv _ := rfl

/-- Forward evaluation of `PaperLib.ModuleCat.singularWallProdLinearEquiv R`. -/
@[simp, grind =] theorem singularWallProdLinearEquiv_apply
    (p : singularWallFstSubmodule R × singularWallSndSubmodule R) :
    singularWallProdLinearEquiv R p = (p.1.1.1, p.2.1.2) := rfl

/-- Inverse evaluation of `PaperLib.ModuleCat.singularWallProdLinearEquiv R`. -/
@[simp, grind =] theorem singularWallProdLinearEquiv_symm_apply (y : R × R) :
    (singularWallProdLinearEquiv R).symm y = (⟨(y.1, 0), rfl⟩, ⟨(0, y.2), rfl⟩) := rfl

/-- Canonical biproduct decomposition
`singularWallProj R ⊞ singularWallKernel R ≅ ModuleCat.of (R × R) (R × R)` in
`ModuleCat (R × R)`. -/
noncomputable def singularWallBiprodIso :
    singularWallProj R ⊞ singularWallKernel R ≅ ModuleCat.of (R × R) (R × R) :=
  biprodIsoProd (singularWallProj R) (singularWallKernel R) ≪≫
    (singularWallProdLinearEquiv R).toModuleIso

/-- Because `singularWallProj R` is a direct summand of the rank-one free module
`ModuleCat.of (R × R) (R × R)`, it is projective in `ModuleCat (R × R)`. -/
instance instProjectiveSingularWallProj : Projective (singularWallProj R) where
  factors f e _ := by
    have : Projective (singularWallProj R ⊞ singularWallKernel R) :=
      Projective.of_iso (singularWallBiprodIso R).symm inferInstance
    obtain ⟨g, hg⟩ := Projective.factors
      (biprod.fst ≫ f : singularWallProj R ⊞ singularWallKernel R ⟶ _) e
    exact ⟨biprod.inl ≫ g, by rw [Category.assoc, hg, biprod.inl_fst_assoc]⟩

/-- On the singular wall, `preadditiveCoyonedaObj (singularWallProj R)` preserves both finite limits
and finite colimits (exactness holds even though faithfulness fails). -/
theorem exact_preadditiveCoyonedaObj_singularWallProj :
    PreservesFiniteLimits (preadditiveCoyonedaObj (singularWallProj R)) ∧
      PreservesFiniteColimits (preadditiveCoyonedaObj (singularWallProj R)) :=
  ⟨inferInstance, inferInstance⟩

/-- Over a nontrivial ring `R`, the singular wall kernel object `singularWallKernel R` is not a zero
object in `ModuleCat (R × R)`. -/
theorem not_isZero_singularWallKernel [Nontrivial R] : ¬ IsZero (singularWallKernel R) := by
  rw [IsZero.iff_id_eq_zero]
  intro hid
  let v : singularWallSndSubmodule R := ⟨(0, 1), rfl⟩
  have hv := ConcreteCategory.congr_hom hid v
  have h1 : (1 : R) = 0 := congrArg (fun z : singularWallSndSubmodule R ↦ z.1.2) hv
  exact one_ne_zero h1

private lemma linearMap_singularWall_eq_zero
    (f : singularWallFstSubmodule R →ₗ[R × R] singularWallSndSubmodule R) : f = 0 := by
  ext x : 1
  have hx : ((1, 0) : R × R) • x = x := by
    apply Subtype.ext
    refine Prod.ext (one_mul x.1.1) ?_
    change (0 : R) * x.1.2 = x.1.2
    rw [zero_mul, x.2]
  have hf : f x = ((1, 0) : R × R) • f x := by
    conv_lhs => rw [← hx]
    exact f.map_smul (1, 0) x
  have hz : ((1, 0) : R × R) • f x = 0 := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change (1 : R) * (f x).1.1 = 0
      rw [(f x).2, mul_zero]
    · change (0 : R) * (f x).1.2 = 0
      exact zero_mul _
  exact hf.trans hz

/-- Every morphism `singularWallProj R ⟶ singularWallKernel R` in `ModuleCat (R × R)` vanishes. -/
theorem hom_singularWallProj_singularWallKernel_eq_zero
    (φ : singularWallProj R ⟶ singularWallKernel R) : φ = 0 :=
  ModuleCat.hom_ext (linearMap_singularWall_eq_zero R φ.hom)

/-- The global-section functor `preadditiveCoyonedaObj (singularWallProj R)` sends
`singularWallKernel R` to a zero object. -/
theorem isZero_preadditiveCoyonedaObj_singularWallKernel :
    IsZero ((preadditiveCoyonedaObj (singularWallProj R)).obj (singularWallKernel R)) := by
  rw [IsZero.iff_id_eq_zero]
  ext φ
  exact hom_singularWallProj_singularWallKernel_eq_zero R φ

/-- Over a nontrivial ring `R`, the exact global-section functor
`preadditiveCoyonedaObj (singularWallProj R)` is not faithful. -/
theorem not_faithful_preadditiveCoyonedaObj_singularWallProj [Nontrivial R] :
    ¬ (preadditiveCoyonedaObj (singularWallProj R)).Faithful := by
  intro hF
  have hzero : (preadditiveCoyonedaObj (singularWallProj R)).map (𝟙 (singularWallKernel R)) =
      (preadditiveCoyonedaObj (singularWallProj R)).map 0 :=
    (isZero_preadditiveCoyonedaObj_singularWallKernel R).eq_of_src _ _
  have hid : 𝟙 (singularWallKernel R) = 0 := hF.map_injective hzero
  exact not_isZero_singularWallKernel R ((IsZero.iff_id_eq_zero _).mpr hid)

/-- Over a nontrivial ring `R`, `singularWallProj R` is not a separator of `ModuleCat (R × R)`. -/
theorem not_isSeparator_singularWallProj [Nontrivial R] :
    ¬ IsSeparator (singularWallProj R) := by
  rw [isSeparator_iff_faithful_preadditiveCoyonedaObj]
  exact not_faithful_preadditiveCoyonedaObj_singularWallProj R

/-- Over a nontrivial ring `R`, `singularWallProj R` is projective (hence acyclic for global
sections) yet not Beilinson--Bernstein affine. -/
theorem not_isBBAffine_singularWallProj [Nontrivial R] :
    ¬ IsBBAffine (singularWallProj R) :=
  fun h ↦ not_isSeparator_singularWallProj R h.isSeparator

/-- Over a nontrivial ring `R`, `preadditiveCoyonedaObj (singularWallProj R)` does not reflect
monomorphisms: `0 : singularWallKernel R ⟶ 0` maps to an isomorphism between zero objects, yet is
not a monomorphism because `singularWallKernel R` is nonzero. -/
theorem not_reflectsMonomorphisms_preadditiveCoyonedaObj_singularWallProj [Nontrivial R] :
    ¬ (preadditiveCoyonedaObj (singularWallProj R)).ReflectsMonomorphisms := by
  intro hR
  let z : singularWallKernel R ⟶ (0 : ModuleCat.{u} (R × R)) := 0
  have hsrc := isZero_preadditiveCoyonedaObj_singularWallKernel R
  have htgt : IsZero ((preadditiveCoyonedaObj (singularWallProj R)).obj 0) :=
    (preadditiveCoyonedaObj (singularWallProj R)).map_isZero (Limits.isZero_zero _)
  have hz_iso : IsIso ((preadditiveCoyonedaObj (singularWallProj R)).map z) :=
    ⟨⟨0, hsrc.eq_of_src _ _, htgt.eq_of_src _ _⟩⟩
  have hz_mono : Mono z := (preadditiveCoyonedaObj (singularWallProj R)).mono_of_mono_map
    inferInstance
  have hid : 𝟙 (singularWallKernel R) = 0 := by rw [← cancel_mono z]; simp [z]
  exact not_isZero_singularWallKernel R ((IsZero.iff_id_eq_zero _).mpr hid)

/-- Over a nontrivial ring `R`, `preadditiveCoyonedaObj (singularWallProj R)` does not reflect
epimorphisms: `0 : 0 ⟶ singularWallKernel R` maps to an isomorphism between zero objects, yet is
not an epimorphism because `singularWallKernel R` is nonzero. -/
theorem not_reflectsEpimorphisms_preadditiveCoyonedaObj_singularWallProj [Nontrivial R] :
    ¬ (preadditiveCoyonedaObj (singularWallProj R)).ReflectsEpimorphisms := by
  intro hR
  let z : (0 : ModuleCat.{u} (R × R)) ⟶ singularWallKernel R := 0
  have hsrc : IsZero ((preadditiveCoyonedaObj (singularWallProj R)).obj 0) :=
    (preadditiveCoyonedaObj (singularWallProj R)).map_isZero (Limits.isZero_zero _)
  have htgt := isZero_preadditiveCoyonedaObj_singularWallKernel R
  have hz_iso : IsIso ((preadditiveCoyonedaObj (singularWallProj R)).map z) :=
    ⟨⟨0, hsrc.eq_of_src _ _, htgt.eq_of_src _ _⟩⟩
  have hz_epi : Epi z := (preadditiveCoyonedaObj (singularWallProj R)).epi_of_epi_map inferInstance
  have hid : 𝟙 (singularWallKernel R) = 0 := by rw [← cancel_epi z]; simp [z]
  exact not_isZero_singularWallKernel R ((IsZero.iff_id_eq_zero _).mpr hid)

/-- Over a nontrivial ring `R`, `preadditiveCoyonedaObj (singularWallProj R)` is not conservative
(does not reflect isomorphisms). -/
theorem not_reflectsIsomorphisms_preadditiveCoyonedaObj_singularWallProj [Nontrivial R] :
    ¬ (preadditiveCoyonedaObj (singularWallProj R)).ReflectsIsomorphisms := by
  intro hR
  let z : singularWallKernel R ⟶ (0 : ModuleCat.{u} (R × R)) := 0
  have hsrc := isZero_preadditiveCoyonedaObj_singularWallKernel R
  have htgt : IsZero ((preadditiveCoyonedaObj (singularWallProj R)).obj 0) :=
    (preadditiveCoyonedaObj (singularWallProj R)).map_isZero (Limits.isZero_zero _)
  have hz_map : IsIso ((preadditiveCoyonedaObj (singularWallProj R)).map z) :=
    ⟨⟨0, hsrc.eq_of_src _ _, htgt.eq_of_src _ _⟩⟩
  have hz : IsIso z := isIso_of_reflects_iso z (preadditiveCoyonedaObj (singularWallProj R))
  exact not_isZero_singularWallKernel R ((Limits.isZero_zero _).of_iso (asIso z))

/-- Non-vacuity positive witness over `ℤ`: `ModuleCat ℤ` contains a nonzero Beilinson--Bernstein
affine object. -/
theorem exists_nontrivial_isBBAffine :
    ∃ P : ModuleCat.{0} ℤ, ¬ IsZero P ∧ IsBBAffine P :=
  ⟨ModuleCat.of ℤ ℤ, not_isZero_self ℤ, inferInstance⟩

/-- Non-vacuity negative witness over `ℤ × ℤ`: `ModuleCat (ℤ × ℤ)` contains a nonzero projective
object whose global-section functor is exact yet which is not Beilinson--Bernstein affine. -/
theorem exists_nontrivial_not_isBBAffine :
    ∃ P : ModuleCat.{0} (ℤ × ℤ), ¬ IsZero P ∧ Projective P ∧ ¬ IsBBAffine P := by
  refine ⟨singularWallProj ℤ, ?_, inferInstance, not_isBBAffine_singularWallProj ℤ⟩
  rw [IsZero.iff_id_eq_zero]
  intro hid
  let v : singularWallFstSubmodule ℤ := ⟨(1, 0), rfl⟩
  have hv := ConcreteCategory.congr_hom hid v
  have h1 : (1 : ℤ) = 0 := congrArg (fun z : singularWallFstSubmodule ℤ ↦ z.1.1) hv
  exact one_ne_zero h1

end SingularWallModel

end PaperLib.ModuleCat
