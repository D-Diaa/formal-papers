module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Discrete
public import TauCeti.CategoryTheory.Exact.Injective
public import TauCeti.CategoryTheory.Monoidal.Action.FullSubcategory
public import TauCeti.CategoryTheory.Monoidal.Action.Transport
public import TauCeti.CategoryTheory.Semisimple.Basic

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Exact and Coexact Module Categories

Let a monoidal category `C` act on the left on a category `M`. Following Etingof and Ostrik,
`M` is an *exact* (resp. *coexact*) module category over `C` if acting by any projective
(resp. injective) object of `C` sends every object of `M` to a projective (resp. injective)
object of `M`. We also formulate the relative counterparts `PaperLib.ExactStructure.IsExactModule`
and `PaperLib.ExactStructure.IsCoexactModule` for Quillen exact structures on additive categories,
calibrate them against the canonical abelian and split exact structures, establish invariance under
left-linear equivalences and restriction to invariant full subcategories, prove the projective-unit,
short-exact-splitting, and finite-semisimple criteria, and exhibit concrete `[Nontrivial]` positive
and negative algebraic separation witnesses for both exactness and coexactness on `ModuleCat ℚ` and
`ModuleCat ℤ`.

## Main declarations

* `PaperLib.CategoryTheory.IsExactModuleCategory`,
  `PaperLib.CategoryTheory.isExactModuleCategory_iff`: `P ⊙ₗ X` is projective whenever `P : C` is
  projective.
* `PaperLib.CategoryTheory.IsCoexactModuleCategory`,
  `PaperLib.CategoryTheory.isCoexactModuleCategory_iff`: `I ⊙ₗ X` is injective whenever `I : C` is
  injective.
* `PaperLib.ExactStructure.IsExactModule`, `PaperLib.ExactStructure.isExactModule_iff`: relative
  exactness with respect to Quillen exact structures on `C` and `M`.
* `PaperLib.ExactStructure.IsCoexactModule`, `PaperLib.ExactStructure.isCoexactModule_iff`:
  relative coexactness with respect to Quillen exact structures on `C` and `M`.
* `PaperLib.ExactStructure.abelian_isExactModule_iff`,
  `PaperLib.ExactStructure.abelian_isCoexactModule_iff`,
  `PaperLib.ExactStructure.split_isExactModule`,
  `PaperLib.ExactStructure.split_isCoexactModule`: calibrations for canonical abelian and split
  Quillen exact structures.
* `PaperLib.CategoryTheory.Equivalence.isExactModuleCategory_iff`,
  `PaperLib.CategoryTheory.Equivalence.isCoexactModuleCategory_iff`,
  `PaperLib.CategoryTheory.Equivalence.isExactModuleCategory_transport_iff`,
  `PaperLib.CategoryTheory.Equivalence.isCoexactModuleCategory_transport_iff`: invariance under
  left-linear equivalences and transported actions.
* `PaperLib.CategoryTheory.ObjectProperty.isExactModuleCategory_fullSubcategory`,
  `PaperLib.CategoryTheory.ObjectProperty.isCoexactModuleCategory_fullSubcategory`: restriction to
  stable full subcategories whose inclusion preserves epimorphisms (resp. monomorphisms).
* `PaperLib.CategoryTheory.isExactModuleCategory_of_forall_projective`,
  `PaperLib.CategoryTheory.isCoexactModuleCategory_of_forall_injective`,
  `PaperLib.CategoryTheory.projective_of_isExactModuleCategory_of_projective_unit`,
  `PaperLib.CategoryTheory.isExactModuleCategory_iff_forall_projective_of_projective_unit`,
  `PaperLib.CategoryTheory.injective_of_isCoexactModuleCategory_of_injective_unit`,
  `PaperLib.CategoryTheory.isCoexactModuleCategory_iff_forall_injective_of_injective_unit`: when
  `𝟙_ C` is projective (resp. injective), exactness (resp. coexactness) holds if and only if every
  object of `M` is projective (resp. injective).
* `PaperLib.CategoryTheory.forall_projective_iff_forall_shortExact_splitting`,
  `PaperLib.CategoryTheory.forall_injective_iff_forall_shortExact_splitting`,
  `PaperLib.CategoryTheory.forall_projective_iff_forall_injective`,
  `PaperLib.CategoryTheory.tfae_forall_projective_shortExact_splitting_injective`, and
  `isExactModuleCategory_and_isCoexactModuleCategory_of_forall_shortExact_splitting` (in
  `PaperLib.CategoryTheory`):
  in any abelian category `M`, all objects being projective, all short exact sequences splitting,
  and all objects being injective are equivalent, implying both exactness and coexactness over any
  acting monoidal category `C`.
* `PaperLib.IsFiniteSemisimpleCategory.isExactModuleCategory`,
  `PaperLib.IsFiniteSemisimpleCategory.isCoexactModuleCategory`: every finite semisimple abelian
  category is both exact and coexact over any acting monoidal category.
* `PaperLib.CategoryTheory.instNontrivialModuleCat`,
  `PaperLib.CategoryTheory.isEmpty_iso_zero_of_self_moduleCat`,
  `PaperLib.CategoryTheory.isEmpty_iso_zero_tensorUnit_moduleCat`,
  `PaperLib.CategoryTheory.isExactModuleCategory_moduleCat_of_field`,
  `PaperLib.CategoryTheory.isCoexactModuleCategory_moduleCat_of_field`,
  `PaperLib.CategoryTheory.projective_tensorUnit_moduleCat`,
  `PaperLib.CategoryTheory.not_projective_moduleCat_zmod_two`,
  `PaperLib.CategoryTheory.not_injective_moduleCat_int`,
  `PaperLib.CategoryTheory.not_isExactModuleCategory_moduleCat_int_self`,
  `PaperLib.CategoryTheory.instProjectiveDiscrete`,
  `PaperLib.CategoryTheory.instInjectiveDiscrete`,
  `PaperLib.CategoryTheory.not_isExactModuleCategory_discrete_moduleCat_int`,
  `PaperLib.CategoryTheory.not_isCoexactModuleCategory_discrete_moduleCat_int`,
  `PaperLib.CategoryTheory.exists_nontrivial_isExactModuleCategory`,
  `PaperLib.CategoryTheory.exists_nontrivial_not_isExactModuleCategory`,
  `PaperLib.CategoryTheory.exists_nontrivial_isCoexactModuleCategory`,
  `PaperLib.CategoryTheory.exists_nontrivial_not_isCoexactModuleCategory`,
  `PaperLib.CategoryTheory.exists_nontrivial_isExactModule_and_isCoexactModule`,
  `PaperLib.CategoryTheory.exists_nontrivial_not_isExactModule`,
  `PaperLib.CategoryTheory.exists_nontrivial_not_isCoexactModule`: categorical non-isomorphism
  `0 ≇ R` over nontrivial rings and concrete `[Nontrivial]` algebraic separation witnesses on
  `ModuleCat`.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory MonoidalCategory MonoidalLeftAction

section Defs

variable (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]

/-- A category `M` equipped with a left action of a monoidal category `C` is an *exact module
category* over `C` if acting by any projective object `P : C` sends every object `X : M` to a
projective object `P ⊙ₗ X` of `M`. -/
class IsExactModuleCategory : Prop where
  /-- Acting on the left by a projective object of `C` produces a projective object of `M`. -/
  projective_actionObj (P : C) [Projective P] (X : M) : Projective (P ⊙ₗ X)

attribute [instance] IsExactModuleCategory.projective_actionObj

/-- Unfolding characterization of `IsExactModuleCategory C M`. -/
@[grind =]
theorem isExactModuleCategory_iff :
    IsExactModuleCategory C M ↔ ∀ (P : C), Projective P → ∀ (X : M), Projective (P ⊙ₗ X) :=
  ⟨fun h P hP X ↦ @IsExactModuleCategory.projective_actionObj C M _ _ _ _ h P hP X,
    fun h ↦ ⟨fun P hP X ↦ h P hP X⟩⟩

/-- A category `M` equipped with a left action of a monoidal category `C` is a *coexact module
category* over `C` if acting by any injective object `I : C` sends every object `X : M` to an
injective object `I ⊙ₗ X` of `M`. -/
class IsCoexactModuleCategory : Prop where
  /-- Acting on the left by an injective object of `C` produces an injective object of `M`. -/
  injective_actionObj (I : C) [Injective I] (X : M) : Injective (I ⊙ₗ X)

attribute [instance] IsCoexactModuleCategory.injective_actionObj

/-- Unfolding characterization of `IsCoexactModuleCategory C M`. -/
@[grind =]
theorem isCoexactModuleCategory_iff :
    IsCoexactModuleCategory C M ↔ ∀ (I : C), Injective I → ∀ (X : M), Injective (I ⊙ₗ X) :=
  ⟨fun h I hI X ↦ @IsCoexactModuleCategory.injective_actionObj C M _ _ _ _ h I hI X,
    fun h ↦ ⟨fun I hI X ↦ h I hI X⟩⟩

end Defs

section EquivalenceAndSubcategory

variable (C : Type*) [Category* C] [MonoidalCategory C]

private theorem Equivalence.isExactModuleCategory_of_equivalence {M M' : Type*} [Category* M]
    [Category* M'] [MonoidalLeftAction C M] [MonoidalLeftAction C M'] (e : M ≌ M')
    [e.functor.LeftLinear C] [IsExactModuleCategory C M] :
    IsExactModuleCategory C M' where
  projective_actionObj P _ X := by
    have hmap : Projective (e.functor.obj (P ⊙ₗ e.inverse.obj X)) :=
      (e.map_projective_iff (P ⊙ₗ e.inverse.obj X)).mpr inferInstance
    have hiso : e.functor.obj (P ⊙ₗ e.inverse.obj X) ≅ P ⊙ₗ X :=
      (Functor.LeftLinear.μₗIso e.functor P (e.inverse.obj X)).symm ≪≫
        (actionLeft M' P).mapIso (e.counitIso.app X)
    exact Projective.of_iso hiso hmap

/-- Left-linear equivalences of module categories preserve and reflect exactness over `C`. -/
theorem Equivalence.isExactModuleCategory_iff {M M' : Type*} [Category* M] [Category* M']
    [MonoidalLeftAction C M] [MonoidalLeftAction C M'] (e : M ≌ M') [e.functor.LeftLinear C] :
    IsExactModuleCategory C M ↔ IsExactModuleCategory C M' := by
  let _ : e.inverse.LeftLinear C := e.inverseLeftLinear C
  let _ : e.symm.functor.LeftLinear C := inferInstanceAs (e.inverse.LeftLinear C)
  exact ⟨fun _ ↦ Equivalence.isExactModuleCategory_of_equivalence C e,
    fun _ ↦ Equivalence.isExactModuleCategory_of_equivalence C e.symm⟩

private theorem Equivalence.isCoexactModuleCategory_of_equivalence {M M' : Type*} [Category* M]
    [Category* M'] [MonoidalLeftAction C M] [MonoidalLeftAction C M'] (e : M ≌ M')
    [e.functor.LeftLinear C] [IsCoexactModuleCategory C M] :
    IsCoexactModuleCategory C M' where
  injective_actionObj I _ X := by
    have hmap : Injective (e.functor.obj (I ⊙ₗ e.inverse.obj X)) :=
      (e.map_injective_iff (I ⊙ₗ e.inverse.obj X)).mpr inferInstance
    have hiso : e.functor.obj (I ⊙ₗ e.inverse.obj X) ≅ I ⊙ₗ X :=
      (Functor.LeftLinear.μₗIso e.functor I (e.inverse.obj X)).symm ≪≫
        (actionLeft M' I).mapIso (e.counitIso.app X)
    exact Injective.of_iso hiso hmap

/-- Left-linear equivalences of module categories preserve and reflect coexactness over `C`. -/
theorem Equivalence.isCoexactModuleCategory_iff {M M' : Type*} [Category* M] [Category* M']
    [MonoidalLeftAction C M] [MonoidalLeftAction C M'] (e : M ≌ M') [e.functor.LeftLinear C] :
    IsCoexactModuleCategory C M ↔ IsCoexactModuleCategory C M' := by
  let _ : e.inverse.LeftLinear C := e.inverseLeftLinear C
  let _ : e.symm.functor.LeftLinear C := inferInstanceAs (e.inverse.LeftLinear C)
  exact ⟨fun _ ↦ Equivalence.isCoexactModuleCategory_of_equivalence C e,
    fun _ ↦ Equivalence.isCoexactModuleCategory_of_equivalence C e.symm⟩

/-- Transporting a monoidal left action along an equivalence `e : M ≌ M'` preserves and reflects
`IsExactModuleCategory`. -/
theorem Equivalence.isExactModuleCategory_transport_iff {M M' : Type*} [Category* M]
    [Category* M'] [MonoidalLeftAction C M] (e : M ≌ M') :
    let _ := e.transportMonoidalLeftAction C
    IsExactModuleCategory C M ↔ IsExactModuleCategory C M' := by
  let _ := e.transportMonoidalLeftAction C
  let _ := e.functorLeftLinearOfTransport C
  exact Equivalence.isExactModuleCategory_iff C e

/-- Transporting a monoidal left action along an equivalence `e : M ≌ M'` preserves and reflects
`IsCoexactModuleCategory`. -/
theorem Equivalence.isCoexactModuleCategory_transport_iff {M M' : Type*} [Category* M]
    [Category* M'] [MonoidalLeftAction C M] (e : M ≌ M') :
    let _ := e.transportMonoidalLeftAction C
    IsCoexactModuleCategory C M ↔ IsCoexactModuleCategory C M' := by
  let _ := e.transportMonoidalLeftAction C
  let _ := e.functorLeftLinearOfTransport C
  exact Equivalence.isCoexactModuleCategory_iff C e

/-- Exactness of `M` over `C` restricts to any `C`-stable full subcategory whose inclusion functor
preserves epimorphisms. -/
theorem ObjectProperty.isExactModuleCategory_fullSubcategory {M : Type*} [Category* M]
    [MonoidalLeftAction C M] (P : ObjectProperty M) [P.IsStableUnderLeftAction C]
    [P.ι.PreservesEpimorphisms] [IsExactModuleCategory C M] :
    IsExactModuleCategory C P.FullSubcategory where
  projective_actionObj Q _ X :=
    P.ι.projective_of_map_projective (inferInstanceAs (Projective (Q ⊙ₗ X.obj)))

/-- Coexactness of `M` over `C` restricts to any `C`-stable full subcategory whose inclusion functor
preserves monomorphisms. -/
theorem ObjectProperty.isCoexactModuleCategory_fullSubcategory {M : Type*} [Category* M]
    [MonoidalLeftAction C M] (P : ObjectProperty M) [P.IsStableUnderLeftAction C]
    [P.ι.PreservesMonomorphisms] [IsCoexactModuleCategory C M] :
    IsCoexactModuleCategory C P.FullSubcategory where
  injective_actionObj I _ X :=
    P.ι.injective_of_map_injective (inferInstanceAs (Injective (I ⊙ₗ X.obj)))

end EquivalenceAndSubcategory

section UnitCriteria

variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]

/-- If every object of `M` is projective, then `M` is an exact module category over any acting
monoidal category `C`. -/
theorem isExactModuleCategory_of_forall_projective (h : ∀ X : M, Projective X) :
    IsExactModuleCategory C M where
  projective_actionObj P _ X := h (P ⊙ₗ X)

/-- If every object of `M` is injective, then `M` is a coexact module category over any acting
monoidal category `C`. -/
theorem isCoexactModuleCategory_of_forall_injective (h : ∀ X : M, Injective X) :
    IsCoexactModuleCategory C M where
  injective_actionObj I _ X := h (I ⊙ₗ X)

/-- If `M` is an exact module category over `C` and the monoidal unit `𝟙_ C` is projective, then
every object of `M` is projective. -/
theorem projective_of_isExactModuleCategory_of_projective_unit [IsExactModuleCategory C M]
    [Projective (𝟙_ C)] (X : M) : Projective X :=
  Projective.of_iso (λₗ[C] X) inferInstance

variable (C M) in
/-- When the monoidal unit `𝟙_ C` is projective, `M` is an exact module category over `C` if and
only if every object of `M` is projective. -/
theorem isExactModuleCategory_iff_forall_projective_of_projective_unit [Projective (𝟙_ C)] :
    IsExactModuleCategory C M ↔ ∀ X : M, Projective X :=
  ⟨fun _ X ↦ projective_of_isExactModuleCategory_of_projective_unit (C := C) X,
    isExactModuleCategory_of_forall_projective⟩

/-- If `M` is a coexact module category over `C` and the monoidal unit `𝟙_ C` is injective, then
every object of `M` is injective. -/
theorem injective_of_isCoexactModuleCategory_of_injective_unit [IsCoexactModuleCategory C M]
    [Injective (𝟙_ C)] (X : M) : Injective X :=
  Injective.of_iso (λₗ[C] X) inferInstance

variable (C M) in
/-- When the monoidal unit `𝟙_ C` is injective, `M` is a coexact module category over `C` if and
only if every object of `M` is injective. -/
theorem isCoexactModuleCategory_iff_forall_injective_of_injective_unit [Injective (𝟙_ C)] :
    IsCoexactModuleCategory C M ↔ ∀ X : M, Injective X :=
  ⟨fun _ X ↦ injective_of_isCoexactModuleCategory_of_injective_unit (C := C) X,
    isCoexactModuleCategory_of_forall_injective⟩

end UnitCriteria

section AbelianSemisimpleCriteria

open Limits

variable {M : Type*} [Category* M] [Abelian M]

/-- In an abelian category `M`, every object is projective if and only if every short exact
sequence in `M` splits. -/
theorem forall_projective_iff_forall_shortExact_splitting :
    (∀ X : M, Projective X) ↔ ∀ S : ShortComplex M, S.ShortExact → Nonempty S.Splitting := by
  refine ⟨fun h S hS ↦ ?_, fun h X ↦ ⟨fun f p _ ↦ ?_⟩⟩
  · have : Projective S.X₃ := h S.X₃
    exact ⟨hS.splittingOfProjective⟩
  · obtain ⟨sp⟩ := h (ShortComplex.mk (kernel.ι p) p (kernel.condition p))
      (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance inferInstance)
    exact ⟨f ≫ sp.s, by rw [Category.assoc, sp.s_g, Category.comp_id]⟩

/-- In an abelian category `M`, every object is injective if and only if every short exact
sequence in `M` splits. -/
theorem forall_injective_iff_forall_shortExact_splitting :
    (∀ X : M, Injective X) ↔ ∀ S : ShortComplex M, S.ShortExact → Nonempty S.Splitting := by
  refine ⟨fun h S hS ↦ ?_, fun h X ↦ ⟨fun g i _ ↦ ?_⟩⟩
  · have : Injective S.X₁ := h S.X₁
    exact ⟨hS.splittingOfInjective⟩
  · obtain ⟨sp⟩ := h (ShortComplex.mk i (cokernel.π i) (cokernel.condition i))
      (ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance)
    exact ⟨sp.r ≫ g, by rw [← Category.assoc, sp.f_r, Category.id_comp]⟩

/-- In an abelian category `M`, every object is projective if and only if every object is
injective. -/
theorem forall_projective_iff_forall_injective :
    (∀ X : M, Projective X) ↔ ∀ X : M, Injective X :=
  forall_projective_iff_forall_shortExact_splitting.trans
    forall_injective_iff_forall_shortExact_splitting.symm

variable (M) in
/-- In an abelian category `M`, the following are equivalent:
1. every object of `M` is projective;
2. every short exact sequence in `M` splits;
3. every object of `M` is injective. -/
theorem tfae_forall_projective_shortExact_splitting_injective :
    List.TFAE
      [∀ X : M, Projective X,
        ∀ S : ShortComplex M, S.ShortExact → Nonempty S.Splitting,
        ∀ X : M, Injective X] := by
  tfae_have 1 ↔ 2 := forall_projective_iff_forall_shortExact_splitting
  tfae_have 3 ↔ 2 := forall_injective_iff_forall_shortExact_splitting
  tfae_finish

/-- If `M` is an abelian module category over `C` in which every short exact sequence splits,
then `M` is both an exact and a coexact module category over `C`. -/
theorem isExactModuleCategory_and_isCoexactModuleCategory_of_forall_shortExact_splitting
    {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalLeftAction C M]
    (h : ∀ S : ShortComplex M, S.ShortExact → Nonempty S.Splitting) :
    IsExactModuleCategory C M ∧ IsCoexactModuleCategory C M :=
  ⟨isExactModuleCategory_of_forall_projective
      (forall_projective_iff_forall_shortExact_splitting.mpr h),
    isCoexactModuleCategory_of_forall_injective
      (forall_injective_iff_forall_shortExact_splitting.mpr h)⟩

end AbelianSemisimpleCriteria

end PaperLib.CategoryTheory

namespace PaperLib.ExactStructure

open _root_.CategoryTheory _root_.CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TauCeti
open PaperLib.CategoryTheory

section RelativeDefs

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [MonoidalCategory C]
variable {M : Type*} [Category* M] [Preadditive M] [HasZeroObject M] [HasBinaryBiproducts M]
  [MonoidalLeftAction C M]

/-- Relative exactness of a module category `M` over a monoidal category `C` with respect to
Quillen exact structures `EC` on `C` and `EM` on `M`: acting by any `EC`-projective object produces
an `EM`-projective object. -/
class IsExactModule (EC : TauCeti.ExactStructure C) (EM : TauCeti.ExactStructure M) : Prop where
  /-- Acting by an `EC`-projective object sends every object of `M` to an `EM`-projective object. -/
  isProjective_actionObj {P : C} (hP : EC.isProjective P) (X : M) : EM.isProjective (P ⊙ₗ X)

/-- Unfolding characterization of `PaperLib.ExactStructure.IsExactModule`. -/
@[grind =]
theorem isExactModule_iff (EC : TauCeti.ExactStructure C) (EM : TauCeti.ExactStructure M) :
    IsExactModule EC EM ↔ ∀ ⦃P : C⦄, EC.isProjective P → ∀ (X : M), EM.isProjective (P ⊙ₗ X) :=
  ⟨fun h _ hP X ↦ h.isProjective_actionObj hP X, fun h ↦ ⟨fun hP X ↦ h hP X⟩⟩

/-- Relative coexactness of a module category `M` over a monoidal category `C` with respect to
Quillen exact structures `EC` on `C` and `EM` on `M`: acting by any `EC`-injective object produces
an `EM`-injective object. -/
class IsCoexactModule (EC : TauCeti.ExactStructure C) (EM : TauCeti.ExactStructure M) : Prop where
  /-- Acting by an `EC`-injective object sends every object of `M` to an `EM`-injective object. -/
  isInjective_actionObj {I : C} (hI : EC.isInjective I) (X : M) : EM.isInjective (I ⊙ₗ X)

/-- Unfolding characterization of `PaperLib.ExactStructure.IsCoexactModule`. -/
@[grind =]
theorem isCoexactModule_iff (EC : TauCeti.ExactStructure C) (EM : TauCeti.ExactStructure M) :
    IsCoexactModule EC EM ↔ ∀ ⦃I : C⦄, EC.isInjective I → ∀ (X : M), EM.isInjective (I ⊙ₗ X) :=
  ⟨fun h _ hI X ↦ h.isInjective_actionObj hI X, fun h ↦ ⟨fun hI X ↦ h hI X⟩⟩

/-- Every module category equipped with the split exact structure is relatively exact over any
Quillen exact structure on the acting monoidal category `C`. -/
instance split_isExactModule (EC : TauCeti.ExactStructure C) :
    IsExactModule EC (TauCeti.ExactStructure.split M) where
  isProjective_actionObj _ _ := TauCeti.ExactStructure.split_isProjective _

/-- Every module category equipped with the split exact structure is relatively coexact over any
Quillen exact structure on the acting monoidal category `C`. -/
instance split_isCoexactModule (EC : TauCeti.ExactStructure C) :
    IsCoexactModule EC (TauCeti.ExactStructure.split M) where
  isInjective_actionObj _ _ := TauCeti.ExactStructure.split_isInjective _

end RelativeDefs

section AbelianCalibration

/-- For abelian categories `C` and `M` equipped with their canonical Quillen exact structures,
relative exactness `IsExactModule` coincides with
`PaperLib.CategoryTheory.IsExactModuleCategory`. -/
@[grind =]
theorem abelian_isExactModule_iff (C M : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [Category* M] [Abelian M] [MonoidalLeftAction C M] :
    IsExactModule (TauCeti.ExactStructure.abelian C) (TauCeti.ExactStructure.abelian M) ↔
      IsExactModuleCategory C M := by
  rw [isExactModule_iff, isExactModuleCategory_iff]
  simp only [TauCeti.ExactStructure.abelian_isProjective_iff]

/-- For abelian categories `C` and `M` equipped with their canonical Quillen exact structures,
relative coexactness `IsCoexactModule` coincides with
`PaperLib.CategoryTheory.IsCoexactModuleCategory`. -/
@[grind =]
theorem abelian_isCoexactModule_iff (C M : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [Category* M] [Abelian M] [MonoidalLeftAction C M] :
    IsCoexactModule (TauCeti.ExactStructure.abelian C) (TauCeti.ExactStructure.abelian M) ↔
      IsCoexactModuleCategory C M := by
  rw [isCoexactModule_iff, isCoexactModuleCategory_iff]
  simp only [TauCeti.ExactStructure.abelian_isInjective_iff]

end AbelianCalibration

end PaperLib.ExactStructure

namespace PaperLib.IsFiniteSemisimpleCategory

open _root_.CategoryTheory _root_.CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TauCeti
open PaperLib.CategoryTheory

/-- Any finite semisimple abelian category with a left action of a monoidal category `C` is an
exact module category over `C`. -/
instance isExactModuleCategory {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M]
    [Abelian M] [TauCeti.IsFiniteSemisimpleCategory M] [MonoidalLeftAction C M] :
    IsExactModuleCategory C M :=
  isExactModuleCategory_of_forall_projective
    (forall_projective_iff_forall_injective.mpr TauCeti.IsFiniteSemisimpleCategory.injective)

/-- Any finite semisimple abelian category with a left action of a monoidal category `C` is a
coexact module category over `C`. -/
instance isCoexactModuleCategory {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M]
    [Abelian M] [TauCeti.IsFiniteSemisimpleCategory M] [MonoidalLeftAction C M] :
    IsCoexactModuleCategory C M :=
  isCoexactModuleCategory_of_forall_injective TauCeti.IsFiniteSemisimpleCategory.injective

end PaperLib.IsFiniteSemisimpleCategory

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory MonoidalCategory
open scoped ZeroObject

section SeparationWitnesses

/-- For any nontrivial ring `R`, the category `ModuleCat.{max u v} R` of bundled `R`-modules is
nontrivial, witnessed by the zero module `PUnit` and `PUnit → R`. -/
instance instNontrivialModuleCat.{v, u} {R : Type u} [Ring R] [Nontrivial R] :
    Nontrivial (ModuleCat.{max u v} R) := by
  refine ⟨ModuleCat.of R PUnit.{max u v + 1},
    ModuleCat.of R (PUnit.{v + 1} → R), fun h ↦ ?_⟩
  have hzero : Limits.IsZero (ModuleCat.of R (PUnit.{v + 1} → R)) :=
    h ▸ ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit.{max u v + 1})
  have hid : 𝟙 (ModuleCat.of R (PUnit.{v + 1} → R)) = 0 := hzero.eq_of_src _ _
  have hfun := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hid) (fun _ ↦ (1 : R))
  exact one_ne_zero (congrFun hfun PUnit.unit)

/-- For any nontrivial ring `R`, the zero object `0` and the regular left `R`-module
`ModuleCat.of R R` are not isomorphic in `ModuleCat R`. -/
theorem isEmpty_iso_zero_of_self_moduleCat.{u} {R : Type u} [Ring R] [Nontrivial R] :
    IsEmpty ((0 : ModuleCat.{u} R) ≅ ModuleCat.of R R) := by
  refine ⟨fun e ↦ ?_⟩
  have hzero : Limits.IsZero (ModuleCat.of R R) := (Limits.isZero_zero _).of_iso e.symm
  have hid : 𝟙 (ModuleCat.of R R) = 0 := hzero.eq_of_src _ _
  exact one_ne_zero (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hid) (1 : R))

/-- For any nontrivial commutative ring `R`, the zero object `0` and the monoidal unit
`𝟙_ (ModuleCat R)` are not isomorphic in `ModuleCat R`. -/
theorem isEmpty_iso_zero_tensorUnit_moduleCat.{u} {R : Type u} [CommRing R] [Nontrivial R] :
    IsEmpty ((0 : ModuleCat.{u} R) ≅ 𝟙_ (ModuleCat.{u} R)) :=
  isEmpty_iso_zero_of_self_moduleCat

/-- Over a field `K`, every `K`-vector space is free and hence projective, so `ModuleCat K` is an
exact module category over any monoidal category `C` acting on it. -/
instance isExactModuleCategory_moduleCat_of_field (K : Type*) [Field K] (C : Type*) [Category* C]
    [MonoidalCategory C] [MonoidalLeftAction C (ModuleCat K)] :
    IsExactModuleCategory C (ModuleCat K) :=
  isExactModuleCategory_of_forall_projective fun _ ↦ inferInstance

/-- Over a field `K`, every `K`-vector space is projective and hence injective in the abelian
category `ModuleCat K`, so `ModuleCat K` is a coexact module category over any monoidal category
`C` acting on it. -/
instance isCoexactModuleCategory_moduleCat_of_field (K : Type*) [Field K] (C : Type*)
    [Category* C] [MonoidalCategory C] [MonoidalLeftAction C (ModuleCat K)] :
    IsCoexactModuleCategory C (ModuleCat K) :=
  isCoexactModuleCategory_of_forall_injective
    (forall_projective_iff_forall_injective.mp fun _ ↦ inferInstance)

/-- The monoidal unit `𝟙_ (ModuleCat R)` of the category of `R`-modules over a commutative ring
`R` is projective, being the free rank-one module `R`. -/
theorem projective_tensorUnit_moduleCat (R : Type*) [CommRing R] :
    Projective (𝟙_ (ModuleCat R)) := by
  have : Module.Free R (𝟙_ (ModuleCat R) : ModuleCat R) := inferInstanceAs (Module.Free R R)
  infer_instance

/-- The torsion `ℤ`-module `ℤ/2ℤ` (`ZMod 2`) is not projective in `ModuleCat ℤ`, as the canonical
projection `ℤ →ₗ[ℤ] ZMod 2` admits no `ℤ`-linear section. -/
theorem not_projective_moduleCat_zmod_two : ¬ Projective (ModuleCat.of ℤ (ZMod 2)) := by
  intro hproj
  let q : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hq : Function.Surjective q := fun x ↦ ⟨x.val, by simp [q]⟩
  have hepi : Epi (ModuleCat.ofHom q) := (ModuleCat.epi_iff_surjective _).mpr hq
  obtain ⟨s, hs⟩ := hproj.factors (𝟙 (ModuleCat.of ℤ (ZMod 2))) (ModuleCat.ofHom q)
  have htwo : (2 : ℤ) * s.hom 1 = 0 := by
    rw [two_mul, ← map_add]
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h11, map_zero]
  have hs1 : s.hom 1 = 0 := (mul_eq_zero.mp htwo).resolve_left (by decide)
  have hq1 : q (s.hom 1) = 1 := by
    simpa [q] using LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hs) (1 : ZMod 2)
  rw [hs1, map_zero] at hq1
  exact zero_ne_one hq1

/-- The regular `ℤ`-module `ℤ` (`ModuleCat.of ℤ ℤ`) is not injective in `ModuleCat ℤ`, as the
monomorphism `2 • id : ℤ →ₗ[ℤ] ℤ` admits no `ℤ`-linear retraction. -/
theorem not_injective_moduleCat_int : ¬ Injective (ModuleCat.of ℤ ℤ) := by
  intro hinj
  let i : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
  have hi : Function.Injective i := fun a b hab ↦
    mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by simpa [i] using hab)
  have hmono : Mono (ModuleCat.ofHom i) := (ModuleCat.mono_iff_injective _).mpr hi
  obtain ⟨r, hr⟩ := hinj.factors (𝟙 (ModuleCat.of ℤ ℤ)) (ModuleCat.ofHom i)
  have hi_one : i 1 = (2 : ℤ) • (1 : ℤ) := rfl
  have hr2 : (2 : ℤ) * r.hom 1 = 1 := by
    have h1 : r.hom (i 1) = 1 :=
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hr) (1 : ℤ)
    rw [hi_one, map_smul, smul_eq_mul] at h1
    exact h1
  exact absurd (Int.le_of_dvd zero_lt_one ⟨r.hom 1, hr2.symm⟩) (by decide)

/-- The regular module category `ModuleCat ℤ` is not an exact module category over itself: its
monoidal unit `ℤ` is projective, whereas `ZMod 2` is not projective. -/
theorem not_isExactModuleCategory_moduleCat_int_self :
    ¬ IsExactModuleCategory (ModuleCat ℤ) (ModuleCat ℤ) := by
  intro hexact
  have : Projective (𝟙_ (ModuleCat ℤ)) := projective_tensorUnit_moduleCat ℤ
  exact not_projective_moduleCat_zmod_two
    (projective_of_isExactModuleCategory_of_projective_unit
      (C := ModuleCat ℤ) (ModuleCat.of ℤ (ZMod 2)))

/-- Every object in the discrete category `Discrete G` is projective since every morphism in
`Discrete G` is an isomorphism. -/
instance instProjectiveDiscrete {G : Type*} (X : Discrete G) : Projective X where
  factors f e _ := ⟨f ≫ inv e, by simp⟩

/-- Every object in the discrete category `Discrete G` is injective since every morphism in
`Discrete G` is an isomorphism. -/
instance instInjectiveDiscrete {G : Type*} (X : Discrete G) : Injective X where
  factors g m _ := ⟨inv m ≫ g, by simp⟩

/-- For any monoid `G` acting on `ModuleCat ℤ` via `Discrete G`, `ModuleCat ℤ` is not an exact
module category over `Discrete G`. -/
theorem not_isExactModuleCategory_discrete_moduleCat_int (G : Type*) [Monoid G]
    [MonoidalLeftAction (Discrete G) (ModuleCat.{0} ℤ)] :
    ¬ IsExactModuleCategory (Discrete G) (ModuleCat.{0} ℤ) := by
  intro hexact
  exact not_projective_moduleCat_zmod_two
    (projective_of_isExactModuleCategory_of_projective_unit
      (C := Discrete G) (ModuleCat.of ℤ (ZMod 2)))

/-- For any monoid `G` acting on `ModuleCat ℤ` via `Discrete G`, `ModuleCat ℤ` is not a coexact
module category over `Discrete G`. -/
theorem not_isCoexactModuleCategory_discrete_moduleCat_int (G : Type*) [Monoid G]
    [MonoidalLeftAction (Discrete G) (ModuleCat.{0} ℤ)] :
    ¬ IsCoexactModuleCategory (Discrete G) (ModuleCat.{0} ℤ) := by
  intro hcoexact
  exact not_injective_moduleCat_int
    (injective_of_isCoexactModuleCategory_of_injective_unit
      (C := Discrete G) (ModuleCat.of ℤ ℤ))

@[instance_reducible]
private def trivialMonoidalLeftAction (C D : Type*) [Category* C] [MonoidalCategory C]
    [Category* D] : MonoidalLeftAction C D where
  actionObj _ X := X
  actionHomLeft _ X := 𝟙 X
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ X := Iso.refl X
  actionUnitIso X := Iso.refl X

/-- Concrete `[Nontrivial]` positive witness: there exists a nontrivial commutative ring `R`
(namely `ℚ`) such that `ModuleCat R` is nontrivial, `0` and `𝟙_ (ModuleCat R)` are not isomorphic,
and `ModuleCat R` forms both an exact and a coexact module category over itself. -/
theorem exists_nontrivial_isExactModuleCategory :
    ∃ (R : Type) (_ : CommRing R),
      Nontrivial R ∧ Nontrivial (ModuleCat.{0} R) ∧
        IsEmpty ((0 : ModuleCat.{0} R) ≅ 𝟙_ (ModuleCat.{0} R)) ∧
          IsExactModuleCategory (ModuleCat.{0} R) (ModuleCat.{0} R) ∧
            IsCoexactModuleCategory (ModuleCat.{0} R) (ModuleCat.{0} R) :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance, isEmpty_iso_zero_tensorUnit_moduleCat,
    inferInstance, inferInstance⟩

/-- Concrete `[Nontrivial]` negative witness: there exists a nontrivial commutative ring `R`
(namely `ℤ`) such that `ModuleCat R` is nontrivial, `0` and `𝟙_ (ModuleCat R)` are not isomorphic,
and `ModuleCat R` does not form an exact module category over itself. -/
theorem exists_nontrivial_not_isExactModuleCategory :
    ∃ (R : Type) (_ : CommRing R),
      Nontrivial R ∧ Nontrivial (ModuleCat.{0} R) ∧
        IsEmpty ((0 : ModuleCat.{0} R) ≅ 𝟙_ (ModuleCat.{0} R)) ∧
          ¬ IsExactModuleCategory (ModuleCat.{0} R) (ModuleCat.{0} R) :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, isEmpty_iso_zero_tensorUnit_moduleCat,
    not_isExactModuleCategory_moduleCat_int_self⟩

/-- Concrete `[Nontrivial]` positive witness for `IsCoexactModuleCategory`: there exist a
nontrivial monoidal category `C` (`Discrete (Multiplicative ℤ)`) and a nontrivial abelian left
`C`-module category `M` (`ModuleCat ℚ`) such that `M` is a coexact module category over `C`. -/
theorem exists_nontrivial_isCoexactModuleCategory :
    ∃ (C : Type) (_ : SmallCategory C) (_ : MonoidalCategory C)
      (M : Type 1) (_ : LargeCategory M) (_ : Abelian M) (_ : MonoidalLeftAction C M),
      Nontrivial C ∧ Nontrivial M ∧ IsCoexactModuleCategory C M := by
  let G := Multiplicative ℤ
  let act := trivialMonoidalLeftAction (Discrete G) (ModuleCat.{0} ℚ)
  have hG : Nontrivial (Discrete G) :=
    ⟨⟨Multiplicative.ofAdd 0⟩, ⟨Multiplicative.ofAdd 1⟩,
      fun h ↦ zero_ne_one (Multiplicative.ofAdd.injective (congrArg Discrete.as h))⟩
  exact ⟨Discrete G, inferInstance, inferInstance, ModuleCat.{0} ℚ, inferInstance, inferInstance,
    act, hG, inferInstance, @isCoexactModuleCategory_moduleCat_of_field ℚ _ (Discrete G) _ _ act⟩

/-- Concrete `[Nontrivial]` negative witness for `IsCoexactModuleCategory`: there exist a
nontrivial monoidal category `C` (`Discrete (Multiplicative ℤ)`) and a nontrivial abelian left
`C`-module category `M` (`ModuleCat ℤ`) such that `M` is not a coexact module category over `C`. -/
theorem exists_nontrivial_not_isCoexactModuleCategory :
    ∃ (C : Type) (_ : SmallCategory C) (_ : MonoidalCategory C)
      (M : Type 1) (_ : LargeCategory M) (_ : Abelian M) (_ : MonoidalLeftAction C M),
      Nontrivial C ∧ Nontrivial M ∧ ¬ IsCoexactModuleCategory C M := by
  let G := Multiplicative ℤ
  let act := trivialMonoidalLeftAction (Discrete G) (ModuleCat.{0} ℤ)
  have hG : Nontrivial (Discrete G) :=
    ⟨⟨Multiplicative.ofAdd 0⟩, ⟨Multiplicative.ofAdd 1⟩,
      fun h ↦ zero_ne_one (Multiplicative.ofAdd.injective (congrArg Discrete.as h))⟩
  exact ⟨Discrete G, inferInstance, inferInstance, ModuleCat.{0} ℤ, inferInstance, inferInstance,
    act, hG, inferInstance, @not_isCoexactModuleCategory_discrete_moduleCat_int G _ act⟩

/-- Concrete `[Nontrivial]` positive witness for `PaperLib.ExactStructure.IsExactModule` and
`PaperLib.ExactStructure.IsCoexactModule`: there exists a nontrivial abelian monoidal category `C`
(`ModuleCat ℚ`) with `0 ≇ 𝟙_ C` whose canonical abelian Quillen exact structure is both
relatively module-exact and relatively module-coexact over itself. -/
theorem exists_nontrivial_isExactModule_and_isCoexactModule :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Abelian C) (_ : MonoidalCategory C),
      Nontrivial C ∧ IsEmpty ((0 : C) ≅ 𝟙_ C) ∧
        PaperLib.ExactStructure.IsExactModule
          (TauCeti.ExactStructure.abelian C) (TauCeti.ExactStructure.abelian C) ∧
          PaperLib.ExactStructure.IsCoexactModule
            (TauCeti.ExactStructure.abelian C) (TauCeti.ExactStructure.abelian C) :=
  ⟨ModuleCat.{0} ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    isEmpty_iso_zero_tensorUnit_moduleCat,
    (PaperLib.ExactStructure.abelian_isExactModule_iff _ _).mpr inferInstance,
    (PaperLib.ExactStructure.abelian_isCoexactModule_iff _ _).mpr inferInstance⟩

/-- Concrete `[Nontrivial]` negative witness for `PaperLib.ExactStructure.IsExactModule`: there
exists a nontrivial abelian monoidal category `C` (`ModuleCat ℤ`) with `0 ≇ 𝟙_ C` whose canonical
abelian Quillen exact structure is not relatively module-exact over itself. -/
theorem exists_nontrivial_not_isExactModule :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Abelian C) (_ : MonoidalCategory C),
      Nontrivial C ∧ IsEmpty ((0 : C) ≅ 𝟙_ C) ∧
        ¬ PaperLib.ExactStructure.IsExactModule
          (TauCeti.ExactStructure.abelian C) (TauCeti.ExactStructure.abelian C) :=
  ⟨ModuleCat.{0} ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    isEmpty_iso_zero_tensorUnit_moduleCat,
    (PaperLib.ExactStructure.abelian_isExactModule_iff _ _).not.mpr
      not_isExactModuleCategory_moduleCat_int_self⟩

/-- Concrete `[Nontrivial]` negative witness for `PaperLib.ExactStructure.IsCoexactModule`: there
exist nontrivial abelian categories `C` (`ModuleCat ℚ`) and `M` (`ModuleCat ℤ`) with a left
monoidal action of `C` on `M` whose canonical abelian Quillen exact structures fail relative
module-coexactness. -/
theorem exists_nontrivial_not_isCoexactModule :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Abelian C) (_ : MonoidalCategory C)
      (M : Type 1) (_ : LargeCategory M) (_ : Abelian M) (_ : MonoidalLeftAction C M),
      Nontrivial C ∧ Nontrivial M ∧
        ¬ PaperLib.ExactStructure.IsCoexactModule
          (TauCeti.ExactStructure.abelian C) (TauCeti.ExactStructure.abelian M) := by
  let act := trivialMonoidalLeftAction (ModuleCat.{0} ℚ) (ModuleCat.{0} ℤ)
  refine ⟨ModuleCat.{0} ℚ, inferInstance, inferInstance, inferInstance,
    ModuleCat.{0} ℤ, inferInstance, inferInstance, act, inferInstance, inferInstance, ?_⟩
  rw [PaperLib.ExactStructure.abelian_isCoexactModule_iff]
  intro hcoexact
  have : Injective (𝟙_ (ModuleCat.{0} ℚ)) :=
    forall_projective_iff_forall_injective.mp (fun _ ↦ inferInstance) (𝟙_ (ModuleCat.{0} ℚ))
  exact not_injective_moduleCat_int
    (injective_of_isCoexactModuleCategory_of_injective_unit
      (C := ModuleCat.{0} ℚ) (ModuleCat.of ℤ ℤ))

end SeparationWitnesses

end PaperLib.CategoryTheory
