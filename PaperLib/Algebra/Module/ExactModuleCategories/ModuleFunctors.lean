module

public import PaperLib.Algebra.Module.ExactModuleCategories.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import TauCeti.CategoryTheory.Exact.Frobenius

import PaperLib.Algebra.Module.ExactModuleCategories.InternalHom
import TauCeti.CategoryTheory.Abelian.Exact

/-!
# Frobenius Structure and Automatic Exactness of Module Functors

Let a monoidal category `C` act on the left on categories `M` and `N`. This module shows how
epimorphisms `π : P ⟶ 𝟙_ C` from projective objects and monomorphisms `ι : 𝟙_ C ⟶ I` into
injective objects in `C` propagate along exact and coexact actions to produce projective and
injective presentations throughout `M` (exhibiting every projective or injective object of `M` as a
retract of an action object). When `C` is rigid with coinciding projective and injective objects
and `M` is an abelian exact `C`-module category whose orbit functors preserve monomorphisms and
epimorphisms, `M` inherits enough projectives, enough injectives, and coinciding projective and
injective objects, upgrading its canonical abelian Quillen exact structure
`TauCeti.ExactStructure.abelian M` into a Frobenius exact structure.

Furthermore, any strong left `C`-linear functor `F : M ⥤ N` out of an exact module category `M`
automatically preserves monomorphisms (when `𝟙_ C` embeds into a right-dualizable injective object
and orbit functors on `N` preserve monomorphisms) and epimorphisms (when `𝟙_ C` receives an
epimorphism from a left-dualizable projective object and orbit functors on `N` preserve
epimorphisms). Consequently, right-exact, left-exact, and adjoint strong left `C`-linear functors
between abelian exact module categories are automatically exact and preserve projective and
injective objects.

Module path: `PaperLib.Algebra.Module.ExactModuleCategories.ModuleFunctors`.

## Main declarations

* `PaperLib.CategoryTheory.epi_actionHomLeft_comp_actionUnitIso_hom`,
  `PaperLib.CategoryTheory.projectivePresentationOfUnitEpi`,
  `PaperLib.CategoryTheory.enoughProjectives_of_unitEpi`,
  `PaperLib.CategoryTheory.enoughProjectives_of_isExactModuleCategory`,
  `PaperLib.CategoryTheory.retractActionObjOfUnitEpi`: projective presentations, enough projectives,
  and retract realizations induced by an epimorphism `π : P ⟶ 𝟙_ C`.
* `PaperLib.CategoryTheory.mono_actionUnitIso_inv_comp_actionHomLeft`,
  `PaperLib.CategoryTheory.injectivePresentationOfUnitMono`,
  `PaperLib.CategoryTheory.enoughInjectives_of_unitMono`,
  `PaperLib.CategoryTheory.enoughInjectives_of_isCoexactModuleCategory`,
  `PaperLib.CategoryTheory.retractActionObjOfUnitMono`: dual injective presentations, enough
  injectives, and retract realizations induced by a monomorphism `ι : 𝟙_ C ⟶ I`.
* `PaperLib.CategoryTheory.projective_actionObj_of_injective`,
  `PaperLib.CategoryTheory.injective_actionObj_of_projective`,
  `PaperLib.CategoryTheory.enoughInjectives_of_isExactModuleCategory`,
  `PaperLib.CategoryTheory.injective_of_projective_of_isExactModuleCategory`,
  `PaperLib.CategoryTheory.projective_of_injective_of_isExactModuleCategory`,
  `PaperLib.CategoryTheory.projective_iff_injective_of_isExactModuleCategory`: coincidence of
  projective and injective objects in abelian exact module categories over quasi-Frobenius rigid
  categories.
* `PaperLib.ExactStructure.abelian_isFrobenius_of_isExactModuleCategory`: the canonical abelian
  Quillen exact structure on `M` is Frobenius.
* `PaperLib.CategoryTheory.Functor.preservesMonomorphisms_of_unitMono_of_isCoexactModuleCategory`,
  `PaperLib.CategoryTheory.Functor.preservesMonomorphisms_of_unitMono`,
  `PaperLib.CategoryTheory.Functor.preservesMonomorphisms_of_enoughInjectives`,
  `PaperLib.CategoryTheory.Functor.preservesFiniteLimits_of_unitMono`,
  `PaperLib.CategoryTheory.Functor.preservesFiniteLimits_of_enoughInjectives`,
  `PaperLib.CategoryTheory.Functor.preservesEpimorphisms_of_unitEpi`,
  `PaperLib.CategoryTheory.Functor.preservesEpimorphisms_of_enoughProjectives`,
  `PaperLib.CategoryTheory.Functor.preservesFiniteColimits_of_unitEpi`,
  `PaperLib.CategoryTheory.Functor.preservesFiniteColimits_of_enoughProjectives`: automatic
  monomorphism, epimorphism, finite-limit, and finite-colimit preservation for strong left
  `C`-linear functors.
* In `PaperLib.CategoryTheory.Adjunction`:
  `leftAdjoint_preservesFiniteLimits_of_isExactModuleCategory`,
  `rightAdjoint_preservesEpimorphisms_of_isExactModuleCategory`,
  `rightAdjoint_preservesFiniteColimits_of_isExactModuleCategory`,
  `leftAdjoint_preservesProjectiveObjects_of_isExactModuleCategory`,
  `rightAdjoint_preservesInjectiveObjects_of_isExactModuleCategory`,
  `leftAdjoint_preservesInjectiveObjects_of_isExactModuleCategory`,
  `rightAdjoint_preservesProjectiveObjects_of_isExactModuleCategory`: automatic exactness and
  projective/injective object preservation for adjoint module functors.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction

section UnitPresentations

variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]

/-- If `π : P ⟶ 𝟙_ C` is an epimorphism in `C` and the orbit functor `actionRight C X` preserves
epimorphisms, then the composite `(π ⊵ₗ X) ≫ (λₗ[C] X).hom : P ⊙ₗ X ⟶ X` is an epimorphism in
`M`. -/
theorem epi_actionHomLeft_comp_actionUnitIso_hom {P : C} (π : P ⟶ 𝟙_ C) [Epi π] (X : M)
    [(actionRight C X).PreservesEpimorphisms] :
    Epi ((π ⊵ₗ X) ≫ (λₗ[C] X).hom) := by
  have : Epi (π ⊵ₗ X) := inferInstanceAs (Epi ((actionRight C X).map π))
  infer_instance

/-- Given an epimorphism `π : P ⟶ 𝟙_ C` from a projective object `P : C` in an exact `C`-module
category `M`, every object `X : M` whose orbit functor `actionRight C X` preserves epimorphisms
admits an explicit projective presentation `P ⊙ₗ X ⟶ X`. -/
@[expose]
def projectivePresentationOfUnitEpi [IsExactModuleCategory C M] {P : C} (π : P ⟶ 𝟙_ C) [Epi π]
    [Projective P] (X : M) [(actionRight C X).PreservesEpimorphisms] :
    ProjectivePresentation X where
  p := P ⊙ₗ X
  projective := inferInstance
  f := (π ⊵ₗ X) ≫ (λₗ[C] X).hom
  epi := epi_actionHomLeft_comp_actionUnitIso_hom π X

/-- Definitional unfolding of `projectivePresentationOfUnitEpi`. -/
lemma projectivePresentationOfUnitEpi_def [IsExactModuleCategory C M] {P : C} (π : P ⟶ 𝟙_ C)
    [Epi π] [Projective P] (X : M) [(actionRight C X).PreservesEpimorphisms] :
    projectivePresentationOfUnitEpi π X =
      { p := P ⊙ₗ X
        projective := inferInstance
        f := (π ⊵ₗ X) ≫ (λₗ[C] X).hom
        epi := epi_actionHomLeft_comp_actionUnitIso_hom π X } :=
  rfl

/-- The projective cover object of `projectivePresentationOfUnitEpi π X` is `P ⊙ₗ X`. -/
@[simp, grind =]
lemma projectivePresentationOfUnitEpi_p [IsExactModuleCategory C M] {P : C} (π : P ⟶ 𝟙_ C)
    [Epi π] [Projective P] (X : M) [(actionRight C X).PreservesEpimorphisms] :
    (projectivePresentationOfUnitEpi π X).p = P ⊙ₗ X :=
  rfl

/-- The presentation epimorphism of `projectivePresentationOfUnitEpi π X` is
`(π ⊵ₗ X) ≫ (λₗ[C] X).hom`. -/
@[simp, grind =]
lemma projectivePresentationOfUnitEpi_f [IsExactModuleCategory C M] {P : C} (π : P ⟶ 𝟙_ C)
    [Epi π] [Projective P] (X : M) [(actionRight C X).PreservesEpimorphisms] :
    (projectivePresentationOfUnitEpi π X).f = (π ⊵ₗ X) ≫ (λₗ[C] X).hom :=
  rfl

/-- Given an epimorphism `π : P ⟶ 𝟙_ C` from a projective object `P : C`, any exact `C`-module
category `M` whose orbit functors preserve epimorphisms has enough projectives. -/
theorem enoughProjectives_of_unitEpi [IsExactModuleCategory C M] {P : C} (π : P ⟶ 𝟙_ C) [Epi π]
    [Projective P] [∀ X : M, (actionRight C X).PreservesEpimorphisms] :
    EnoughProjectives M :=
  ⟨fun X ↦ ⟨projectivePresentationOfUnitEpi π X⟩⟩

variable (C M) in
/-- If `C` has enough projectives, `M` is an exact `C`-module category, and every orbit functor
`actionRight C X` preserves epimorphisms, then `M` has enough projectives. -/
theorem enoughProjectives_of_isExactModuleCategory [EnoughProjectives C]
    [IsExactModuleCategory C M] [∀ X : M, (actionRight C X).PreservesEpimorphisms] :
    EnoughProjectives M :=
  enoughProjectives_of_unitEpi (Projective.π (𝟙_ C))

/-- Every projective object `Q : M` is a retract of `P ⊙ₗ Q` whenever `π : P ⟶ 𝟙_ C` is an
epimorphism in `C` and `actionRight C Q` preserves epimorphisms. -/
@[expose]
noncomputable def retractActionObjOfUnitEpi {P : C} (π : P ⟶ 𝟙_ C) [Epi π] (Q : M) [Projective Q]
    [(actionRight C Q).PreservesEpimorphisms] :
    Retract Q (P ⊙ₗ Q) :=
  have : Epi ((π ⊵ₗ Q) ≫ (λₗ[C] Q).hom) := epi_actionHomLeft_comp_actionUnitIso_hom π Q
  { i := Projective.factorThru (𝟙 Q) ((π ⊵ₗ Q) ≫ (λₗ[C] Q).hom)
    r := (π ⊵ₗ Q) ≫ (λₗ[C] Q).hom
    retract := Projective.factorThru_comp (𝟙 Q) ((π ⊵ₗ Q) ≫ (λₗ[C] Q).hom) }

/-- Definitional unfolding of `retractActionObjOfUnitEpi`. -/
lemma retractActionObjOfUnitEpi_def {P : C} (π : P ⟶ 𝟙_ C) [Epi π] (Q : M) [Projective Q]
    [(actionRight C Q).PreservesEpimorphisms] :
    retractActionObjOfUnitEpi π Q =
      { i := @Projective.factorThru M _ Q Q (P ⊙ₗ Q) _ (𝟙 Q) ((π ⊵ₗ Q) ≫ (λₗ[C] Q).hom)
          (epi_actionHomLeft_comp_actionUnitIso_hom π Q)
        r := (π ⊵ₗ Q) ≫ (λₗ[C] Q).hom
        retract := @Projective.factorThru_comp M _ Q Q (P ⊙ₗ Q) _ (𝟙 Q)
          ((π ⊵ₗ Q) ≫ (λₗ[C] Q).hom) (epi_actionHomLeft_comp_actionUnitIso_hom π Q) } :=
  rfl

/-- The section morphism of `retractActionObjOfUnitEpi π Q`. -/
lemma retractActionObjOfUnitEpi_i {P : C} (π : P ⟶ 𝟙_ C) [Epi π] (Q : M) [Projective Q]
    [(actionRight C Q).PreservesEpimorphisms] :
    (retractActionObjOfUnitEpi π Q).i =
      @Projective.factorThru M _ Q Q (P ⊙ₗ Q) _ (𝟙 Q) ((π ⊵ₗ Q) ≫ (λₗ[C] Q).hom)
        (epi_actionHomLeft_comp_actionUnitIso_hom π Q) :=
  rfl

/-- The retraction morphism of `retractActionObjOfUnitEpi π Q` is `(π ⊵ₗ Q) ≫ (λₗ[C] Q).hom`. -/
@[simp, grind =]
lemma retractActionObjOfUnitEpi_r {P : C} (π : P ⟶ 𝟙_ C) [Epi π] (Q : M) [Projective Q]
    [(actionRight C Q).PreservesEpimorphisms] :
    (retractActionObjOfUnitEpi π Q).r = (π ⊵ₗ Q) ≫ (λₗ[C] Q).hom :=
  rfl

/-- If `ι : 𝟙_ C ⟶ I` is a monomorphism in `C` and the orbit functor `actionRight C X` preserves
monomorphisms, then the composite `(λₗ[C] X).inv ≫ (ι ⊵ₗ X) : X ⟶ I ⊙ₗ X` is a monomorphism in
`M`. -/
theorem mono_actionUnitIso_inv_comp_actionHomLeft {I : C} (ι : 𝟙_ C ⟶ I) [Mono ι] (X : M)
    [(actionRight C X).PreservesMonomorphisms] :
    Mono ((λₗ[C] X).inv ≫ (ι ⊵ₗ X)) := by
  have : Mono (ι ⊵ₗ X) := inferInstanceAs (Mono ((actionRight C X).map ι))
  infer_instance

/-- Given a monomorphism `ι : 𝟙_ C ⟶ I` into an injective object `I : C` in a coexact `C`-module
category `M`, every object `X : M` whose orbit functor `actionRight C X` preserves monomorphisms
admits an explicit injective presentation `X ⟶ I ⊙ₗ X`. -/
@[expose]
def injectivePresentationOfUnitMono [IsCoexactModuleCategory C M] {I : C} (ι : 𝟙_ C ⟶ I) [Mono ι]
    [Injective I] (X : M) [(actionRight C X).PreservesMonomorphisms] :
    InjectivePresentation X where
  J := I ⊙ₗ X
  injective := inferInstance
  f := (λₗ[C] X).inv ≫ (ι ⊵ₗ X)
  mono := mono_actionUnitIso_inv_comp_actionHomLeft ι X

/-- Definitional unfolding of `injectivePresentationOfUnitMono`. -/
lemma injectivePresentationOfUnitMono_def [IsCoexactModuleCategory C M] {I : C} (ι : 𝟙_ C ⟶ I)
    [Mono ι] [Injective I] (X : M) [(actionRight C X).PreservesMonomorphisms] :
    injectivePresentationOfUnitMono ι X =
      { J := I ⊙ₗ X
        injective := inferInstance
        f := (λₗ[C] X).inv ≫ (ι ⊵ₗ X)
        mono := mono_actionUnitIso_inv_comp_actionHomLeft ι X } :=
  rfl

/-- The injective hull object of `injectivePresentationOfUnitMono ι X` is `I ⊙ₗ X`. -/
@[simp, grind =]
lemma injectivePresentationOfUnitMono_J [IsCoexactModuleCategory C M] {I : C} (ι : 𝟙_ C ⟶ I)
    [Mono ι] [Injective I] (X : M) [(actionRight C X).PreservesMonomorphisms] :
    (injectivePresentationOfUnitMono ι X).J = I ⊙ₗ X :=
  rfl

/-- The presentation monomorphism of `injectivePresentationOfUnitMono ι X` is
`(λₗ[C] X).inv ≫ (ι ⊵ₗ X)`. -/
@[simp, grind =]
lemma injectivePresentationOfUnitMono_f [IsCoexactModuleCategory C M] {I : C} (ι : 𝟙_ C ⟶ I)
    [Mono ι] [Injective I] (X : M) [(actionRight C X).PreservesMonomorphisms] :
    (injectivePresentationOfUnitMono ι X).f = (λₗ[C] X).inv ≫ (ι ⊵ₗ X) :=
  rfl

/-- Given a monomorphism `ι : 𝟙_ C ⟶ I` into an injective object `I : C`, any coexact `C`-module
category `M` whose orbit functors preserve monomorphisms has enough injectives. -/
theorem enoughInjectives_of_unitMono [IsCoexactModuleCategory C M] {I : C} (ι : 𝟙_ C ⟶ I)
    [Mono ι] [Injective I] [∀ X : M, (actionRight C X).PreservesMonomorphisms] :
    EnoughInjectives M :=
  ⟨fun X ↦ ⟨injectivePresentationOfUnitMono ι X⟩⟩

variable (C M) in
/-- If `C` has enough injectives, `M` is a coexact `C`-module category, and every orbit functor
`actionRight C X` preserves monomorphisms, then `M` has enough injectives. -/
theorem enoughInjectives_of_isCoexactModuleCategory [EnoughInjectives C]
    [IsCoexactModuleCategory C M] [∀ X : M, (actionRight C X).PreservesMonomorphisms] :
    EnoughInjectives M :=
  enoughInjectives_of_unitMono (Injective.ι (𝟙_ C))

/-- Every injective object `E : M` is a retract of `I ⊙ₗ E` whenever `ι : 𝟙_ C ⟶ I` is a
monomorphism in `C` and `actionRight C E` preserves monomorphisms. -/
@[expose]
noncomputable def retractActionObjOfUnitMono {I : C} (ι : 𝟙_ C ⟶ I) [Mono ι] (E : M)
    [Injective E] [(actionRight C E).PreservesMonomorphisms] :
    Retract E (I ⊙ₗ E) :=
  have : Mono ((λₗ[C] E).inv ≫ (ι ⊵ₗ E)) := mono_actionUnitIso_inv_comp_actionHomLeft ι E
  { i := (λₗ[C] E).inv ≫ (ι ⊵ₗ E)
    r := Injective.factorThru (𝟙 E) ((λₗ[C] E).inv ≫ (ι ⊵ₗ E))
    retract := Injective.comp_factorThru (𝟙 E) ((λₗ[C] E).inv ≫ (ι ⊵ₗ E)) }

/-- Definitional unfolding of `retractActionObjOfUnitMono`. -/
lemma retractActionObjOfUnitMono_def {I : C} (ι : 𝟙_ C ⟶ I) [Mono ι] (E : M) [Injective E]
    [(actionRight C E).PreservesMonomorphisms] :
    retractActionObjOfUnitMono ι E =
      { i := (λₗ[C] E).inv ≫ (ι ⊵ₗ E)
        r := @Injective.factorThru M _ E E (I ⊙ₗ E) _ (𝟙 E) ((λₗ[C] E).inv ≫ (ι ⊵ₗ E))
          (mono_actionUnitIso_inv_comp_actionHomLeft ι E)
        retract := @Injective.comp_factorThru M _ E E (I ⊙ₗ E) _ (𝟙 E)
          ((λₗ[C] E).inv ≫ (ι ⊵ₗ E)) (mono_actionUnitIso_inv_comp_actionHomLeft ι E) } :=
  rfl

/-- The section morphism of `retractActionObjOfUnitMono ι E` is `(λₗ[C] E).inv ≫ (ι ⊵ₗ E)`. -/
@[simp, grind =]
lemma retractActionObjOfUnitMono_i {I : C} (ι : 𝟙_ C ⟶ I) [Mono ι] (E : M) [Injective E]
    [(actionRight C E).PreservesMonomorphisms] :
    (retractActionObjOfUnitMono ι E).i = (λₗ[C] E).inv ≫ (ι ⊵ₗ E) :=
  rfl

/-- The retraction morphism of `retractActionObjOfUnitMono ι E`. -/
lemma retractActionObjOfUnitMono_r {I : C} (ι : 𝟙_ C ⟶ I) [Mono ι] (E : M) [Injective E]
    [(actionRight C E).PreservesMonomorphisms] :
    (retractActionObjOfUnitMono ι E).r =
      @Injective.factorThru M _ E E (I ⊙ₗ E) _ (𝟙 E) ((λₗ[C] E).inv ≫ (ι ⊵ₗ E))
        (mono_actionUnitIso_inv_comp_actionHomLeft ι E) :=
  rfl

end UnitPresentations

section FrobeniusObjects

variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M]
  [MonoidalLeftAction C M] [IsExactModuleCategory C M]

/-- Over a monoidal category `C` in which projective and injective objects coincide, acting by an
injective object `I : C` on any object `X` of an exact `C`-module category `M` produces a
projective object `I ⊙ₗ X`. -/
theorem projective_actionObj_of_injective (hFrob : ∀ X : C, Projective X ↔ Injective X)
    (I : C) [Injective I] (X : M) :
    Projective (I ⊙ₗ X) := by
  have : Projective I := (hFrob I).mpr inferInstance
  infer_instance

/-- Over a monoidal category `C` with enough injectives in which projective and injective objects
coincide, every injective object `X` of an exact `C`-module category `M` whose orbit functor
`actionRight C X` preserves monomorphisms is projective. -/
theorem projective_of_injective_of_isExactModuleCategory [EnoughInjectives C]
    (hFrob : ∀ Y : C, Projective Y ↔ Injective Y) (X : M) [Injective X]
    [(actionRight C X).PreservesMonomorphisms] :
    Projective X := by
  have : Projective (Injective.under (𝟙_ C) ⊙ₗ X) :=
    projective_actionObj_of_injective hFrob (Injective.under (𝟙_ C)) X
  exact (retractActionObjOfUnitMono (Injective.ι (𝟙_ C)) X).projective

/-- Over a rigid monoidal category `C` in which projective and injective objects coincide, acting
by a projective object `P : C` on any object `X` of an abelian exact `C`-module category `M`
produces an injective (as well as projective) object `P ⊙ₗ X`. -/
theorem injective_actionObj_of_projective [RigidCategory C] [Abelian M]
    (hFrob : ∀ X : C, Projective X ↔ Injective X) (P : C) [Projective P] (X : M) :
    Injective (P ⊙ₗ X) := by
  have : IsCoexactModuleCategory C M :=
    (isExactModuleCategory_iff_isCoexactModuleCategory C M).mp inferInstance
  have : Injective P := (hFrob P).mp inferInstance
  infer_instance

variable (C M) in
/-- Over a rigid monoidal category `C` with enough injectives, every abelian exact `C`-module
category `M` whose orbit functors preserve monomorphisms has enough injectives. -/
theorem enoughInjectives_of_isExactModuleCategory [RigidCategory C] [EnoughInjectives C]
    [Abelian M] [∀ X : M, (actionRight C X).PreservesMonomorphisms] :
    EnoughInjectives M := by
  have : IsCoexactModuleCategory C M :=
    (isExactModuleCategory_iff_isCoexactModuleCategory C M).mp inferInstance
  exact enoughInjectives_of_isCoexactModuleCategory C M

/-- Over a rigid monoidal category `C` with enough projectives in which projective and injective
objects coincide, every projective object `X` of an abelian exact `C`-module category `M` whose
orbit functor `actionRight C X` preserves epimorphisms is injective. -/
theorem injective_of_projective_of_isExactModuleCategory [RigidCategory C] [EnoughProjectives C]
    [Abelian M] (hFrob : ∀ Y : C, Projective Y ↔ Injective Y) (X : M) [Projective X]
    [(actionRight C X).PreservesEpimorphisms] :
    Injective X := by
  have : Injective (Projective.over (𝟙_ C) ⊙ₗ X) :=
    injective_actionObj_of_projective hFrob (Projective.over (𝟙_ C)) X
  exact (retractActionObjOfUnitEpi (Projective.π (𝟙_ C)) X).injective

/-- Over a rigid monoidal category `C` with enough projectives and enough injectives in which
projective and injective objects coincide, an object `X` of an abelian exact `C`-module category
`M` whose orbit functor `actionRight C X` preserves monomorphisms and epimorphisms is projective
if and only if it is injective. -/
theorem projective_iff_injective_of_isExactModuleCategory [RigidCategory C] [EnoughProjectives C]
    [EnoughInjectives C] [Abelian M] (hFrob : ∀ Y : C, Projective Y ↔ Injective Y) (X : M)
    [(actionRight C X).PreservesMonomorphisms] [(actionRight C X).PreservesEpimorphisms] :
    Projective X ↔ Injective X :=
  ⟨fun _ ↦ injective_of_projective_of_isExactModuleCategory hFrob X,
    fun _ ↦ projective_of_injective_of_isExactModuleCategory hFrob X⟩

end FrobeniusObjects

end PaperLib.CategoryTheory

namespace PaperLib.ExactStructure

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction
open PaperLib.CategoryTheory
open TauCeti (ExactStructure)
open TauCeti.ExactStructure (abelian abelian_enoughProjectives abelian_enoughInjectives
  abelian_isProjective_iff abelian_isInjective_iff)

/-- Over a rigid monoidal category `C` with enough projectives and enough injectives in which
projective and injective objects coincide, the canonical abelian Quillen exact structure
`TauCeti.ExactStructure.abelian M` on any abelian exact `C`-module category `M` whose orbit
functors preserve monomorphisms and epimorphisms is Frobenius. -/
theorem abelian_isFrobenius_of_isExactModuleCategory (C M : Type*) [Category* C]
    [MonoidalCategory C] [RigidCategory C] [_root_.CategoryTheory.EnoughProjectives C]
    [_root_.CategoryTheory.EnoughInjectives C] [Category* M] [Abelian M] [MonoidalLeftAction C M]
    [IsExactModuleCategory C M] [∀ X : M, (actionRight C X).PreservesMonomorphisms]
    [∀ X : M, (actionRight C X).PreservesEpimorphisms]
    (hFrob : ∀ X : C, Projective X ↔ Injective X) :
    (TauCeti.ExactStructure.abelian M).IsFrobenius where
  enoughProjectives := by
    have : _root_.CategoryTheory.EnoughProjectives M :=
      enoughProjectives_of_isExactModuleCategory C M
    exact abelian_enoughProjectives
  enoughInjectives := by
    have : _root_.CategoryTheory.EnoughInjectives M :=
      enoughInjectives_of_isExactModuleCategory C M
    exact abelian_enoughInjectives
  projective_iff_injective X := by
    rw [abelian_isProjective_iff, abelian_isInjective_iff]
    exact projective_iff_injective_of_isExactModuleCategory hFrob X

end PaperLib.ExactStructure

namespace PaperLib.CategoryTheory.Functor

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction
  _root_.CategoryTheory.Limits _root_.CategoryTheory.Functor
open PaperLib.CategoryTheory

section ModuleFunctors

variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M]
  [MonoidalLeftAction C M] [Category* N] [MonoidalLeftAction C N]

/-- If `M` is a coexact `C`-module category, `ι : 𝟙_ C ⟶ I₀` is a monomorphism in `C` into a
right-dualizable injective object `I₀`, and orbit functors on `N` preserve monomorphisms, then any
strong left `C`-linear functor `F : M ⥤ N` preserves monomorphisms. -/
theorem preservesMonomorphisms_of_unitMono_of_isCoexactModuleCategory (F : M ⥤ N)
    [F.LeftLinear C] [IsCoexactModuleCategory C M] {I₀ : C} [HasRightDual I₀] (ι : 𝟙_ C ⟶ I₀)
    [Mono ι] [Injective I₀] [∀ Z : N, (actionRight C Z).PreservesMonomorphisms] :
    F.PreservesMonomorphisms := by
  refine ⟨fun {X Y} k _ ↦ ?_⟩
  have hMk : Mono (I₀ ⊴ₗ k) := inferInstanceAs (Mono ((actionLeft M I₀).map k))
  have hsplit : IsSplitMono (I₀ ⊴ₗ k) :=
    IsSplitMono.mk' ⟨Injective.factorThru (𝟙 (I₀ ⊙ₗ X)) (I₀ ⊴ₗ k),
      Injective.comp_factorThru (𝟙 (I₀ ⊙ₗ X)) (I₀ ⊴ₗ k)⟩
  have hFsplit : Mono (F.map (I₀ ⊴ₗ k)) := inferInstance
  have hI₀Fk : Mono (I₀ ⊴ₗ F.map k) :=
    mono_of_mono_fac (LaxLeftLinear.μₗ_naturality_right F I₀ k)
  have hjX : Mono ((λₗ[C] (F.obj X)).inv ≫ (ι ⊵ₗ F.obj X)) :=
    mono_actionUnitIso_inv_comp_actionHomLeft ι (F.obj X)
  have hcomp : Mono (((λₗ[C] (F.obj X)).inv ≫ (ι ⊵ₗ F.obj X)) ≫ (I₀ ⊴ₗ F.map k)) :=
    inferInstance
  have hfac :
      F.map k ≫ ((λₗ[C] (F.obj Y)).inv ≫ (ι ⊵ₗ F.obj Y)) =
        ((λₗ[C] (F.obj X)).inv ≫ (ι ⊵ₗ F.obj X)) ≫ (I₀ ⊴ₗ F.map k) :=
    calc
      F.map k ≫ ((λₗ[C] (F.obj Y)).inv ≫ (ι ⊵ₗ F.obj Y))
        = (F.map k ≫ (λₗ[C] (F.obj Y)).inv) ≫ (ι ⊵ₗ F.obj Y) :=
          (Category.assoc _ _ _).symm
      _ = ((λₗ[C] (F.obj X)).inv ≫ ((𝟙_ C) ⊴ₗ F.map k)) ≫ (ι ⊵ₗ F.obj Y) := by
          rw [← actionUnitIso_inv_naturality]
      _ = (λₗ[C] (F.obj X)).inv ≫ (((𝟙_ C) ⊴ₗ F.map k) ≫ (ι ⊵ₗ F.obj Y)) :=
          Category.assoc _ _ _
      _ = (λₗ[C] (F.obj X)).inv ≫ ((ι ⊵ₗ F.obj X) ≫ (I₀ ⊴ₗ F.map k)) := by
          rw [action_exchange ι (F.map k)]
      _ = ((λₗ[C] (F.obj X)).inv ≫ (ι ⊵ₗ F.obj X)) ≫ (I₀ ⊴ₗ F.map k) :=
          (Category.assoc _ _ _).symm
  exact mono_of_mono_fac hfac

/-- Over a rigid monoidal category `C`, if `M` is an abelian exact `C`-module category,
`ι : 𝟙_ C ⟶ I₀` is a monomorphism in `C` into an injective object `I₀`, and orbit functors on `N`
preserve monomorphisms, then any strong left `C`-linear functor `F : M ⥤ N` preserves
monomorphisms. -/
theorem preservesMonomorphisms_of_unitMono (F : M ⥤ N) [F.LeftLinear C] [RigidCategory C]
    [Abelian M] [IsExactModuleCategory C M] {I₀ : C} (ι : 𝟙_ C ⟶ I₀) [Mono ι] [Injective I₀]
    [∀ Z : N, (actionRight C Z).PreservesMonomorphisms] :
    F.PreservesMonomorphisms := by
  have : IsCoexactModuleCategory C M :=
    (isExactModuleCategory_iff_isCoexactModuleCategory C M).mp inferInstance
  exact preservesMonomorphisms_of_unitMono_of_isCoexactModuleCategory F ι

variable (C) in
/-- Over a rigid monoidal category `C` with enough injectives, any strong left `C`-linear functor
`F : M ⥤ N` out of an abelian exact `C`-module category `M` into a `C`-module category `N` whose
orbit functors preserve monomorphisms preserves monomorphisms. -/
theorem preservesMonomorphisms_of_enoughInjectives (F : M ⥤ N) [F.LeftLinear C] [RigidCategory C]
    [EnoughInjectives C] [Abelian M] [IsExactModuleCategory C M]
    [∀ Z : N, (actionRight C Z).PreservesMonomorphisms] :
    F.PreservesMonomorphisms :=
  preservesMonomorphisms_of_unitMono F (Injective.ι (𝟙_ C))

/-- Over a rigid monoidal category `C`, if `M` and `N` are abelian `C`-module categories with `M`
exact, `ι : 𝟙_ C ⟶ I₀` is a monomorphism in `C` into an injective object `I₀`, and orbit functors
on `N` preserve monomorphisms, then any right-exact strong left `C`-linear functor `F : M ⥤ N`
also preserves finite limits (and is therefore exact). -/
theorem preservesFiniteLimits_of_unitMono (F : M ⥤ N) [F.LeftLinear C] [RigidCategory C]
    [Abelian M] [IsExactModuleCategory C M] [Abelian N] [PreservesFiniteColimits F] {I₀ : C}
    (ι : 𝟙_ C ⟶ I₀) [Mono ι] [Injective I₀]
    [∀ Z : N, (actionRight C Z).PreservesMonomorphisms] :
    PreservesFiniteLimits F := by
  have : F.PreservesMonomorphisms := preservesMonomorphisms_of_unitMono F ι
  exact F.preservesFiniteLimits_of_preservesMonomorphisms

variable (C) in
/-- Over a rigid monoidal category `C` with enough injectives, any right-exact strong left
`C`-linear functor `F : M ⥤ N` between abelian `C`-module categories with `M` exact and
monomorphism-preserving orbit functors on `N` also preserves finite limits. -/
theorem preservesFiniteLimits_of_enoughInjectives (F : M ⥤ N) [F.LeftLinear C] [RigidCategory C]
    [EnoughInjectives C] [Abelian M] [IsExactModuleCategory C M] [Abelian N]
    [PreservesFiniteColimits F] [∀ Z : N, (actionRight C Z).PreservesMonomorphisms] :
    PreservesFiniteLimits F :=
  preservesFiniteLimits_of_unitMono F (Injective.ι (𝟙_ C))

/-- If `M` is an exact `C`-module category, `π : P₀ ⟶ 𝟙_ C` is an epimorphism in `C` from a
left-dualizable projective object `P₀`, and orbit functors on `N` preserve epimorphisms, then any
strong left `C`-linear functor `F : M ⥤ N` preserves epimorphisms. -/
theorem preservesEpimorphisms_of_unitEpi (F : M ⥤ N) [F.LeftLinear C] [IsExactModuleCategory C M]
    {P₀ : C} [HasLeftDual P₀] (π : P₀ ⟶ 𝟙_ C) [Epi π] [Projective P₀]
    [∀ Z : N, (actionRight C Z).PreservesEpimorphisms] :
    F.PreservesEpimorphisms := by
  refine ⟨fun {X Y} q _ ↦ ?_⟩
  have hMq : Epi (P₀ ⊴ₗ q) := inferInstanceAs (Epi ((actionLeft M P₀).map q))
  have hsplit : IsSplitEpi (P₀ ⊴ₗ q) :=
    IsSplitEpi.mk' ⟨Projective.factorThru (𝟙 (P₀ ⊙ₗ Y)) (P₀ ⊴ₗ q),
      Projective.factorThru_comp (𝟙 (P₀ ⊙ₗ Y)) (P₀ ⊴ₗ q)⟩
  have hFsplit : Epi (F.map (P₀ ⊴ₗ q)) := inferInstance
  have hFδ : Epi (F.map (P₀ ⊴ₗ q) ≫ OplaxLeftLinear.δₗ F P₀ Y) := inferInstance
  have hP₀Fq : Epi (P₀ ⊴ₗ F.map q) :=
    epi_of_epi_fac (OplaxLeftLinear.δₗ_naturality_right F P₀ q).symm
  have hpY : Epi ((π ⊵ₗ F.obj Y) ≫ (λₗ[C] (F.obj Y)).hom) :=
    epi_actionHomLeft_comp_actionUnitIso_hom π (F.obj Y)
  have hcomp : Epi ((P₀ ⊴ₗ F.map q) ≫ ((π ⊵ₗ F.obj Y) ≫ (λₗ[C] (F.obj Y)).hom)) :=
    inferInstance
  have hfac :
      ((π ⊵ₗ F.obj X) ≫ (λₗ[C] (F.obj X)).hom) ≫ F.map q =
        (P₀ ⊴ₗ F.map q) ≫ ((π ⊵ₗ F.obj Y) ≫ (λₗ[C] (F.obj Y)).hom) :=
    calc
      ((π ⊵ₗ F.obj X) ≫ (λₗ[C] (F.obj X)).hom) ≫ F.map q
        = (π ⊵ₗ F.obj X) ≫ ((λₗ[C] (F.obj X)).hom ≫ F.map q) :=
          Category.assoc _ _ _
      _ = (π ⊵ₗ F.obj X) ≫ (((𝟙_ C) ⊴ₗ F.map q) ≫ (λₗ[C] (F.obj Y)).hom) := by
          rw [actionUnitIso_hom_naturality]
      _ = ((π ⊵ₗ F.obj X) ≫ ((𝟙_ C) ⊴ₗ F.map q)) ≫ (λₗ[C] (F.obj Y)).hom :=
          (Category.assoc _ _ _).symm
      _ = ((P₀ ⊴ₗ F.map q) ≫ (π ⊵ₗ F.obj Y)) ≫ (λₗ[C] (F.obj Y)).hom := by
          rw [← action_exchange π (F.map q)]
      _ = (P₀ ⊴ₗ F.map q) ≫ ((π ⊵ₗ F.obj Y) ≫ (λₗ[C] (F.obj Y)).hom) :=
          Category.assoc _ _ _
  exact epi_of_epi_fac hfac

variable (C) in
/-- Over a left-rigid monoidal category `C` with enough projectives, any strong left `C`-linear
functor `F : M ⥤ N` out of an exact `C`-module category `M` into a `C`-module category `N` whose
orbit functors preserve epimorphisms preserves epimorphisms. -/
theorem preservesEpimorphisms_of_enoughProjectives (F : M ⥤ N) [F.LeftLinear C]
    [LeftRigidCategory C] [EnoughProjectives C] [IsExactModuleCategory C M]
    [∀ Z : N, (actionRight C Z).PreservesEpimorphisms] :
    F.PreservesEpimorphisms :=
  preservesEpimorphisms_of_unitEpi F (Projective.π (𝟙_ C))

/-- If `M` and `N` are abelian `C`-module categories with `M` exact, `π : P₀ ⟶ 𝟙_ C` is an
epimorphism in `C` from a left-dualizable projective object `P₀`, and orbit functors on `N`
preserve epimorphisms, then any left-exact strong left `C`-linear functor `F : M ⥤ N` also
preserves finite colimits (and is therefore exact). -/
theorem preservesFiniteColimits_of_unitEpi (F : M ⥤ N) [F.LeftLinear C] [Abelian M]
    [IsExactModuleCategory C M] [Abelian N] [PreservesFiniteLimits F] {P₀ : C} [HasLeftDual P₀]
    (π : P₀ ⟶ 𝟙_ C) [Epi π] [Projective P₀]
    [∀ Z : N, (actionRight C Z).PreservesEpimorphisms] :
    PreservesFiniteColimits F := by
  have : F.PreservesEpimorphisms := preservesEpimorphisms_of_unitEpi F π
  exact preservesFiniteColimits_of_preservesEpimorphisms F

variable (C) in
/-- Over a left-rigid monoidal category `C` with enough projectives, any left-exact strong left
`C`-linear functor `F : M ⥤ N` between abelian `C`-module categories with `M` exact and
epimorphism-preserving orbit functors on `N` also preserves finite colimits. -/
theorem preservesFiniteColimits_of_enoughProjectives (F : M ⥤ N) [F.LeftLinear C]
    [LeftRigidCategory C] [EnoughProjectives C] [Abelian M] [IsExactModuleCategory C M]
    [Abelian N] [PreservesFiniteLimits F] [∀ Z : N, (actionRight C Z).PreservesEpimorphisms] :
    PreservesFiniteColimits F :=
  preservesFiniteColimits_of_unitEpi F (Projective.π (𝟙_ C))

end ModuleFunctors

end PaperLib.CategoryTheory.Functor

namespace PaperLib.CategoryTheory.Adjunction

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction
  _root_.CategoryTheory.Limits
open PaperLib.CategoryTheory
open PaperLib.CategoryTheory.Functor

section AdjointModuleFunctors

variable (C : Type*) [Category* C] [MonoidalCategory C] [RigidCategory C]
  {M N : Type*} [Category* M] [MonoidalLeftAction C M]
  [Category* N] [MonoidalLeftAction C N]
  {F : M ⥤ N} {G : N ⥤ M}

/-- Given an adjunction `F ⊣ G` between abelian `C`-module categories over a rigid monoidal
category `C` with enough injectives, if `M` is exact, `F` is strong left `C`-linear, and orbit
functors on `N` preserve monomorphisms, then `F` preserves finite limits (as well as all
colimits). -/
theorem leftAdjoint_preservesFiniteLimits_of_isExactModuleCategory (adj : F ⊣ G) [F.LeftLinear C]
    [EnoughInjectives C] [Abelian M] [IsExactModuleCategory C M] [Abelian N]
    [∀ Z : N, (actionRight C Z).PreservesMonomorphisms] :
    PreservesFiniteLimits F := by
  have : PreservesColimitsOfSize.{0, 0} F := adj.leftAdjoint_preservesColimits
  exact preservesFiniteLimits_of_enoughInjectives C F

/-- Given an adjunction `F ⊣ G` between `C`-module categories over a rigid monoidal category `C`
with enough projectives, if `N` is exact, `F` is strong left `C`-linear, and orbit functors on `M`
preserve epimorphisms, then the right adjoint `G` preserves epimorphisms. -/
theorem rightAdjoint_preservesEpimorphisms_of_isExactModuleCategory (adj : F ⊣ G) [F.LeftLinear C]
    [EnoughProjectives C] [IsExactModuleCategory C N]
    [∀ Z : M, (actionRight C Z).PreservesEpimorphisms] :
    G.PreservesEpimorphisms := by
  let _ : G.LeftLinear C := rightAdjointLeftLinear C adj
  exact preservesEpimorphisms_of_enoughProjectives C G

/-- Given an adjunction `F ⊣ G` between abelian `C`-module categories over a rigid monoidal
category `C` with enough projectives, if `N` is exact, `F` is strong left `C`-linear, and orbit
functors on `M` preserve epimorphisms, then the right adjoint `G` preserves finite colimits (as
well as all limits). -/
theorem rightAdjoint_preservesFiniteColimits_of_isExactModuleCategory (adj : F ⊣ G)
    [F.LeftLinear C] [EnoughProjectives C] [Abelian M] [Abelian N] [IsExactModuleCategory C N]
    [∀ Z : M, (actionRight C Z).PreservesEpimorphisms] :
    PreservesFiniteColimits G := by
  let _ : G.LeftLinear C := rightAdjointLeftLinear C adj
  have : PreservesLimitsOfSize.{0, 0} G := adj.rightAdjoint_preservesLimits
  exact preservesFiniteColimits_of_enoughProjectives C G

/-- Given an adjunction `F ⊣ G` between `C`-module categories over a rigid monoidal category `C`
with enough projectives, if `N` is exact, `F` is strong left `C`-linear, and orbit functors on `M`
preserve epimorphisms, then the left adjoint `F` preserves projective objects. -/
theorem leftAdjoint_preservesProjectiveObjects_of_isExactModuleCategory (adj : F ⊣ G)
    [F.LeftLinear C] [EnoughProjectives C] [IsExactModuleCategory C N]
    [∀ Z : M, (actionRight C Z).PreservesEpimorphisms] :
    F.PreservesProjectiveObjects := by
  have : G.PreservesEpimorphisms :=
    rightAdjoint_preservesEpimorphisms_of_isExactModuleCategory C adj
  exact Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms adj

/-- Given an adjunction `F ⊣ G` between `C`-module categories over a rigid monoidal category `C`
with enough injectives, if `M` is an abelian exact `C`-module category, `F` is strong left
`C`-linear, and orbit functors on `N` preserve monomorphisms, then the right adjoint `G` preserves
injective objects. -/
theorem rightAdjoint_preservesInjectiveObjects_of_isExactModuleCategory (adj : F ⊣ G)
    [F.LeftLinear C] [EnoughInjectives C] [Abelian M] [IsExactModuleCategory C M]
    [∀ Z : N, (actionRight C Z).PreservesMonomorphisms] :
    G.PreservesInjectiveObjects := by
  have : F.PreservesMonomorphisms := preservesMonomorphisms_of_enoughInjectives C F
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj

variable {C} in
/-- Over a rigid monoidal category `C` with enough projectives and enough injectives in which
projective and injective objects coincide, the left adjoint `F` in an adjunction `F ⊣ G` with `F`
strong left `C`-linear into an abelian exact `C`-module category `N` (from an exact `C`-module
category `M`, with orbit-exactness hypotheses) also preserves injective objects. -/
theorem leftAdjoint_preservesInjectiveObjects_of_isExactModuleCategory (adj : F ⊣ G)
    [F.LeftLinear C] [EnoughProjectives C] [EnoughInjectives C] [IsExactModuleCategory C M]
    [Abelian N] [IsExactModuleCategory C N]
    [∀ Z : M, (actionRight C Z).PreservesMonomorphisms]
    [∀ Z : M, (actionRight C Z).PreservesEpimorphisms]
    [∀ Z : N, (actionRight C Z).PreservesEpimorphisms]
    (hFrob : ∀ X : C, Projective X ↔ Injective X) :
    F.PreservesInjectiveObjects := by
  refine ⟨fun {I} _ ↦ ?_⟩
  have : Projective I := projective_of_injective_of_isExactModuleCategory hFrob I
  have : F.PreservesProjectiveObjects :=
    leftAdjoint_preservesProjectiveObjects_of_isExactModuleCategory C adj
  have : Projective (F.obj I) := F.projective_obj I
  exact injective_of_projective_of_isExactModuleCategory hFrob (F.obj I)

variable {C} in
/-- Over a rigid monoidal category `C` with enough projectives and enough injectives in which
projective and injective objects coincide, the right adjoint `G` in an adjunction `F ⊣ G` with `F`
strong left `C`-linear between abelian exact `C`-module categories `M` and `N` (with
orbit-exactness hypotheses) also preserves projective objects. -/
theorem rightAdjoint_preservesProjectiveObjects_of_isExactModuleCategory (adj : F ⊣ G)
    [F.LeftLinear C] [EnoughProjectives C] [EnoughInjectives C] [Abelian M]
    [IsExactModuleCategory C M] [Abelian N] [IsExactModuleCategory C N]
    [∀ Z : M, (actionRight C Z).PreservesMonomorphisms]
    [∀ Z : N, (actionRight C Z).PreservesMonomorphisms]
    [∀ Z : N, (actionRight C Z).PreservesEpimorphisms]
    (hFrob : ∀ X : C, Projective X ↔ Injective X) :
    G.PreservesProjectiveObjects := by
  refine ⟨fun {P} _ ↦ ?_⟩
  have : Injective P := injective_of_projective_of_isExactModuleCategory hFrob P
  have : G.PreservesInjectiveObjects :=
    rightAdjoint_preservesInjectiveObjects_of_isExactModuleCategory C adj
  have : Injective (G.obj P) := G.injective_obj P
  exact projective_of_injective_of_isExactModuleCategory hFrob (G.obj P)

end AdjointModuleFunctors

end PaperLib.CategoryTheory.Adjunction
