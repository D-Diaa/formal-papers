module

public import PaperLib.CategoryTheory.Functor.DeltaFunctor.Effaceable
public import PaperLib.CategoryTheory.Functor.DeltaFunctor.Horseshoe
public import TauCeti.CategoryTheory.Abelian.RightDerived

import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Right Derived `δ`-Functors

Given an abelian category `C` with injective resolutions (`[HasInjectiveResolutions C]`) and an
additive left-exact functor `F : C ⥤ D` into an abelian category `D`, this module constructs the
right derived cohomological `δ`-functor `Functor.rightDerivedDeltaFunctor F : DeltaFunctor C D`
using the injective horseshoe lemma (`PaperLib.CategoryTheory.Functor.DeltaFunctor.Horseshoe`),
proves resolution- and horseshoe-independence and naturality of its connecting morphisms via
horseshoe comparison lifts, shows that `Functor.rightDerivedDeltaFunctor F` is effaceable and
hence universal whenever `C` has enough injectives, and establishes the canonical isomorphism
between any universal `δ`-functor `T` and `Functor.rightDerivedDeltaFunctor (T.obj 0)`.

## Main declarations

- `PaperLib.CategoryTheory.Functor.horseshoeConnecting`,
  `PaperLib.CategoryTheory.Functor.horseshoeConnecting_naturality`,
  `PaperLib.CategoryTheory.Functor.horseshoeConnecting_eq`,
  `PaperLib.CategoryTheory.Functor.rightDerivedConnecting`,
  `PaperLib.CategoryTheory.Functor.rightDerivedConnecting_eq_horseshoeConnecting`,
  `PaperLib.CategoryTheory.Functor.rightDerivedConnecting_naturality`: connecting morphisms via
  injective horseshoes, their naturality, and independence of horseshoe and resolution choices.
- `PaperLib.CategoryTheory.Functor.rightDerivedDeltaFunctor`,
  `PaperLib.CategoryTheory.Functor.rightDerivedDeltaFunctor_obj`,
  `PaperLib.CategoryTheory.Functor.rightDerivedDeltaFunctor_δ`,
  `PaperLib.CategoryTheory.Functor.rightDerivedDeltaFunctorZeroIso`,
  `PaperLib.CategoryTheory.Functor.isZero_rightDerivedDeltaFunctor_obj_injective_succ`: the right
  derived `δ`-functor `R^• F : DeltaFunctor C D`, degree-`0` identification `R^0 F ≅ F`, and
  vanishing in positive degrees on injective objects.
- `PaperLib.CategoryTheory.DeltaFunctor.instPreservesFiniteLimitsZero`,
  `PaperLib.CategoryTheory.Functor.isEffaceable_rightDerivedDeltaFunctor`,
  `PaperLib.CategoryTheory.Functor.isUniversal_rightDerivedDeltaFunctor`: left-exactness of
  `T.obj 0`, and effaceability and universality of `Functor.rightDerivedDeltaFunctor F` when `C`
  has enough injectives.
- `PaperLib.CategoryTheory.DeltaFunctor.isoRightDerivedOfUniversal`,
  `PaperLib.CategoryTheory.DeltaFunctor.isoRightDerivedOfUniversal_unique`,
  `PaperLib.CategoryTheory.DeltaFunctor.objIsoRightDerivedOfUniversal`,
  `PaperLib.CategoryTheory.DeltaFunctor.IsUniversal.isZero_obj_injective_succ`,
  `PaperLib.CategoryTheory.DeltaFunctor.IsUniversal.isEffaceable`,
  `PaperLib.CategoryTheory.DeltaFunctor.isUniversal_iff_isEffaceable`,
  `PaperLib.CategoryTheory.DeltaFunctor.isoRightDerivedOfEffaceable`,
  `PaperLib.CategoryTheory.DeltaFunctor.objIsoRightDerivedOfEffaceable`,
  `PaperLib.CategoryTheory.DeltaFunctor.rightDerivedIsoOfUniversal`,
  `PaperLib.CategoryTheory.DeltaFunctor.rightDerivedIsoOfUniversal_unique`,
  `PaperLib.CategoryTheory.DeltaFunctor.objRightDerivedIsoOfUniversal`,
  `PaperLib.CategoryTheory.DeltaFunctor.rightDerivedIsoOfEffaceable`,
  `PaperLib.CategoryTheory.DeltaFunctor.objRightDerivedIsoOfEffaceable`: canonical isomorphism
  between any universal (equivalently, effaceable) `δ`-functor `T` and
  `Functor.rightDerivedDeltaFunctor (T.obj 0)` (or `Functor.rightDerivedDeltaFunctor F` when
  `F ≅ T.obj 0`).

## References

- A. Grothendieck, *Sur quelques points d'algèbre homologique*, Tohoku Math. J. **9** (1957),
  119–221. DOI: `10.2748/tmj/1178244839`.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, 1994. DOI: `10.1017/cbo9781139644136`,
  ISBN `0-521-43500-5`.
- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer-Verlag,
  1977. ISBN `0-387-90244-9`.
-/

public section

universe u₁ v₁ u₂ v₂

open CategoryTheory
open Category Limits ZeroObject

namespace PaperLib.CategoryTheory

/-! ### 1. Connecting morphisms via horseshoes and the right derived `δ`-functor -/

section RightDerivedDeltaFunctor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- Given an additive functor `F : C ⥤ D` and an injective horseshoe `H` over a short exact
sequence `S` in `C`, the degree-`n` connecting morphism
`(F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n + 1)).obj S.X₁` induced by the cohomology
long exact sequence of `F` applied to `H.shortComplex`. -/
@[expose]
noncomputable def Functor.horseshoeConnecting (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} {hS : S.ShortExact}
    {I₁ : InjectiveResolution S.X₁} {I₃ : InjectiveResolution S.X₃}
    (H : InjectiveResolution.Horseshoe hS I₁ I₃) (n : ℕ) :
    (F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n + 1)).obj S.X₁ :=
  (I₃.isoRightDerivedObj F n).hom ≫
    (H.shortExact_map_additive F).δ n (n + 1) (ComplexShape.up_mk n (n + 1) rfl) ≫
    (I₁.isoRightDerivedObj F (n + 1)).inv

/-- Definitional expansion of `Functor.horseshoeConnecting`. -/
lemma Functor.horseshoeConnecting_def (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} {hS : S.ShortExact}
    {I₁ : InjectiveResolution S.X₁} {I₃ : InjectiveResolution S.X₃}
    (H : InjectiveResolution.Horseshoe hS I₁ I₃) (n : ℕ) :
    Functor.horseshoeConnecting F H n = (I₃.isoRightDerivedObj F n).hom ≫
      (H.shortExact_map_additive F).δ n (n + 1) (ComplexShape.up_mk n (n + 1) rfl) ≫
      (I₁.isoRightDerivedObj F (n + 1)).inv := rfl

private noncomputable def horseshoeHomologyIso₁ (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} {hS : S.ShortExact}
    {I₁ : InjectiveResolution S.X₁} {I₃ : InjectiveResolution S.X₃}
    (H : InjectiveResolution.Horseshoe hS I₁ I₃) (n : ℕ) :
    (F.rightDerived n).obj S.X₁ ≅
      (H.shortComplex.map (F.mapHomologicalComplex (ComplexShape.up ℕ))).X₁.homology n :=
  I₁.isoRightDerivedObj F n

private noncomputable def horseshoeHomologyIso₂ (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} {hS : S.ShortExact}
    {I₁ : InjectiveResolution S.X₁} {I₃ : InjectiveResolution S.X₃}
    (H : InjectiveResolution.Horseshoe hS I₁ I₃) (n : ℕ) :
    (F.rightDerived n).obj S.X₂ ≅
      (H.shortComplex.map (F.mapHomologicalComplex (ComplexShape.up ℕ))).X₂.homology n :=
  H.middle.isoRightDerivedObj F n

private noncomputable def horseshoeHomologyIso₃ (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} {hS : S.ShortExact}
    {I₁ : InjectiveResolution S.X₁} {I₃ : InjectiveResolution S.X₃}
    (H : InjectiveResolution.Horseshoe hS I₁ I₃) (n : ℕ) :
    (F.rightDerived n).obj S.X₃ ≅
      (H.shortComplex.map (F.mapHomologicalComplex (ComplexShape.up ℕ))).X₃.homology n :=
  I₃.isoRightDerivedObj F n

private lemma horseshoeConnecting_eq_iso (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} {hS : S.ShortExact}
    {I₁ : InjectiveResolution S.X₁} {I₃ : InjectiveResolution S.X₃}
    (H : InjectiveResolution.Horseshoe hS I₁ I₃) (n : ℕ) :
    Functor.horseshoeConnecting F H n =
      (horseshoeHomologyIso₃ F H n).hom ≫
        (H.shortExact_map_additive F).δ n (n + 1) (ComplexShape.up_mk n (n + 1) rfl) ≫
        (horseshoeHomologyIso₁ F H (n + 1)).inv :=
  rfl

/-- Naturality of `Functor.horseshoeConnecting` along any morphism `φ : S ⟶ S'` of short exact
sequences and any injective horseshoes `H` over `S` and `H'` over `S'`. -/
@[reassoc]
theorem Functor.horseshoeConnecting_naturality (F : C ⥤ D) [F.Additive]
    {S S' : ShortComplex C} (φ : S ⟶ S')
    {hS : S.ShortExact} {hS' : S'.ShortExact}
    {I₁ : InjectiveResolution S.X₁} {I₃ : InjectiveResolution S.X₃}
    {J₁ : InjectiveResolution S'.X₁} {J₃ : InjectiveResolution S'.X₃}
    (H : InjectiveResolution.Horseshoe hS I₁ I₃)
    (H' : InjectiveResolution.Horseshoe hS' J₁ J₃) (n : ℕ) :
    Functor.horseshoeConnecting F H n ≫ (F.rightDerived (n + 1)).map φ.τ₁ =
      (F.rightDerived n).map φ.τ₃ ≫ Functor.horseshoeConnecting F H' n := by
  let ψ := InjectiveResolution.liftHorseshoeHom φ H H'
  let Fψ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).mapShortComplex.map ψ.hom
  have hδ : (H.shortExact_map_additive F).δ n (n + 1) (ComplexShape.up_mk n (n + 1) rfl) ≫
      HomologicalComplex.homologyMap Fψ.τ₁ (n + 1) =
      HomologicalComplex.homologyMap Fψ.τ₃ n ≫
        (H'.shortExact_map_additive F).δ n (n + 1) (ComplexShape.up_mk n (n + 1) rfl) :=
    HomologicalComplex.HomologySequence.δ_naturality
      Fψ (H.shortExact_map_additive F) (H'.shortExact_map_additive F) n (n + 1)
      (ComplexShape.up_mk n (n + 1) rfl)
  have h₁ : (horseshoeHomologyIso₁ F H (n + 1)).inv ≫ (F.rightDerived (n + 1)).map φ.τ₁ =
      HomologicalComplex.homologyMap Fψ.τ₁ (n + 1) ≫ (horseshoeHomologyIso₁ F H' (n + 1)).inv :=
    (by rw [F.rightDerived_map_eq (n + 1) φ.τ₁ ψ.hom.τ₁ ψ.comm₁, Iso.inv_hom_id_assoc] :
      (I₁.isoRightDerivedObj F (n + 1)).inv ≫ (F.rightDerived (n + 1)).map φ.τ₁ =
        (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) (n + 1)).map ψ.hom.τ₁ ≫
          (J₁.isoRightDerivedObj F (n + 1)).inv)
  have h₃ : (F.rightDerived n).map φ.τ₃ ≫ (horseshoeHomologyIso₃ F H' n).hom =
      (horseshoeHomologyIso₃ F H n).hom ≫ HomologicalComplex.homologyMap Fψ.τ₃ n :=
    (by rw [F.rightDerived_map_eq n φ.τ₃ ψ.hom.τ₃ ψ.comm₃, assoc, assoc, Iso.inv_hom_id, comp_id] :
      (F.rightDerived n).map φ.τ₃ ≫ (J₃.isoRightDerivedObj F n).hom =
        (I₃.isoRightDerivedObj F n).hom ≫
          (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
            HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map ψ.hom.τ₃)
  rw [horseshoeConnecting_eq_iso, horseshoeConnecting_eq_iso, assoc, assoc, h₁, reassoc_of% hδ,
    ← assoc, ← h₃, assoc]

/-- `Functor.horseshoeConnecting` is independent of the choice of endpoint injective resolutions
and injective horseshoe over `S`. -/
theorem Functor.horseshoeConnecting_eq (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} {hS : S.ShortExact}
    {I₁ : InjectiveResolution S.X₁} {I₃ : InjectiveResolution S.X₃}
    {J₁ : InjectiveResolution S.X₁} {J₃ : InjectiveResolution S.X₃}
    (H : InjectiveResolution.Horseshoe hS I₁ I₃)
    (H' : InjectiveResolution.Horseshoe hS J₁ J₃) (n : ℕ) :
    Functor.horseshoeConnecting F H n = Functor.horseshoeConnecting F H' n := by
  simpa using Functor.horseshoeConnecting_naturality F (𝟙 S) H H' n

/-- The degree-`n` connecting morphism
`(F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n + 1)).obj S.X₁` associated to an additive
functor `F : C ⥤ D` and a short exact sequence `S` in `C`. -/
@[expose]
noncomputable def Functor.rightDerivedConnecting (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    (F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n + 1)).obj S.X₁ :=
  Functor.horseshoeConnecting F
    (InjectiveResolution.horseshoe hS (injectiveResolution S.X₁) (injectiveResolution S.X₃)) n

/-- Definitional expansion of `Functor.rightDerivedConnecting`. -/
lemma Functor.rightDerivedConnecting_def (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    Functor.rightDerivedConnecting F hS n = Functor.horseshoeConnecting F
      (InjectiveResolution.horseshoe hS (injectiveResolution S.X₁) (injectiveResolution S.X₃))
      n := rfl

/-- `Functor.rightDerivedConnecting` agrees with `Functor.horseshoeConnecting` for any choice
of endpoint injective resolutions and any horseshoe over `S`. -/
theorem Functor.rightDerivedConnecting_eq_horseshoeConnecting (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact)
    {I₁ : InjectiveResolution S.X₁} {I₃ : InjectiveResolution S.X₃}
    (H : InjectiveResolution.Horseshoe hS I₁ I₃) (n : ℕ) :
    Functor.rightDerivedConnecting F hS n = Functor.horseshoeConnecting F H n :=
  Functor.horseshoeConnecting_eq F _ H n

/-- Naturality of `Functor.rightDerivedConnecting` with respect to morphisms of short exact
sequences in `C`. -/
@[reassoc]
theorem Functor.rightDerivedConnecting_naturality (F : C ⥤ D) [F.Additive]
    {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (n : ℕ) :
    Functor.rightDerivedConnecting F hS₁ n ≫ (F.rightDerived (n + 1)).map φ.τ₁ =
      (F.rightDerived n).map φ.τ₃ ≫ Functor.rightDerivedConnecting F hS₂ n :=
  Functor.horseshoeConnecting_naturality F φ _ _ n

@[reassoc]
private lemma horseshoe_map_f_hom (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} {hS : S.ShortExact}
    {I₁ : InjectiveResolution S.X₁} {I₃ : InjectiveResolution S.X₃}
    (H : InjectiveResolution.Horseshoe hS I₁ I₃) (n : ℕ) :
    (F.rightDerived n).map S.f ≫ (horseshoeHomologyIso₂ F H n).hom =
      (horseshoeHomologyIso₁ F H n).hom ≫
        HomologicalComplex.homologyMap
          ((H.shortComplex.map (F.mapHomologicalComplex (ComplexShape.up ℕ))).f) n :=
  (by rw [F.rightDerived_map_eq n S.f H.f H.comm_f.symm, assoc, assoc, Iso.inv_hom_id, comp_id] :
    (F.rightDerived n).map S.f ≫ (H.middle.isoRightDerivedObj F n).hom =
      (I₁.isoRightDerivedObj F n).hom ≫
        (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map H.f)

@[reassoc]
private lemma horseshoe_map_g_hom (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} {hS : S.ShortExact}
    {I₁ : InjectiveResolution S.X₁} {I₃ : InjectiveResolution S.X₃}
    (H : InjectiveResolution.Horseshoe hS I₁ I₃) (n : ℕ) :
    (F.rightDerived n).map S.g ≫ (horseshoeHomologyIso₃ F H n).hom =
      (horseshoeHomologyIso₂ F H n).hom ≫
        HomologicalComplex.homologyMap
          ((H.shortComplex.map (F.mapHomologicalComplex (ComplexShape.up ℕ))).g) n :=
  (by rw [F.rightDerived_map_eq n S.g H.g H.comm_g.symm, assoc, assoc, Iso.inv_hom_id, comp_id] :
    (F.rightDerived n).map S.g ≫ (I₃.isoRightDerivedObj F n).hom =
      (H.middle.isoRightDerivedObj F n).hom ≫
        (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map H.g)

@[reassoc]
private lemma horseshoeConnecting_hom (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} {hS : S.ShortExact}
    {I₁ : InjectiveResolution S.X₁} {I₃ : InjectiveResolution S.X₃}
    (H : InjectiveResolution.Horseshoe hS I₁ I₃) (n : ℕ) :
    Functor.horseshoeConnecting F H n ≫ (horseshoeHomologyIso₁ F H (n + 1)).hom =
      (horseshoeHomologyIso₃ F H n).hom ≫
        (H.shortExact_map_additive F).δ n (n + 1) (ComplexShape.up_mk n (n + 1) rfl) := by
  rw [horseshoeConnecting_eq_iso, assoc, assoc, Iso.inv_hom_id, comp_id]

private lemma rightDerived_map_g_comp_connecting (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    (F.rightDerived n).map S.g ≫ Functor.rightDerivedConnecting F hS n = 0 := by
  let H := InjectiveResolution.horseshoe hS (injectiveResolution S.X₁) (injectiveResolution S.X₃)
  have hFH := H.shortExact_map_additive F
  rw [Functor.rightDerivedConnecting_def,
    ← cancel_mono (horseshoeHomologyIso₁ F H (n + 1)).hom, zero_comp,
    assoc, horseshoeConnecting_hom, horseshoe_map_g_hom_assoc,
    hFH.comp_δ n (n + 1) (ComplexShape.up_mk n (n + 1) rfl), comp_zero]

private lemma rightDerivedConnecting_comp_map_f (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    Functor.rightDerivedConnecting F hS n ≫ (F.rightDerived (n + 1)).map S.f = 0 := by
  let H := InjectiveResolution.horseshoe hS (injectiveResolution S.X₁) (injectiveResolution S.X₃)
  have hFH := H.shortExact_map_additive F
  rw [Functor.rightDerivedConnecting_def,
    ← cancel_mono (horseshoeHomologyIso₂ F H (n + 1)).hom, zero_comp, assoc,
    horseshoe_map_f_hom, horseshoeConnecting_hom_assoc,
    hFH.δ_comp n (n + 1) (ComplexShape.up_mk n (n + 1) rfl), comp_zero]

/-- The right derived cohomological `δ`-functor `R^• F : DeltaFunctor C D` associated to an
additive left-exact functor `F : C ⥤ D` out of an abelian category with injective resolutions. -/
@[expose]
noncomputable def Functor.rightDerivedDeltaFunctor (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] : DeltaFunctor C D where
  obj n := F.rightDerived n
  additive _ := inferInstance
  δ hS n := Functor.rightDerivedConnecting F hS n
  mono_map_f_zero {S} hS := by
    have := hS.mono_f
    have : Mono (F.rightDerivedZeroIsoSelf.hom.app S.X₁ ≫ F.map S.f) := inferInstance
    exact mono_of_mono_fac (F.rightDerivedZeroIsoSelf.hom.naturality S.f)
  map_f_comp_map_g {S} _ n := by rw [← Functor.map_comp, S.zero, Functor.map_zero]
  exact_map_f_map_g {S} hS n := by
    let H := InjectiveResolution.horseshoe hS (injectiveResolution S.X₁)
      (injectiveResolution S.X₃)
    refine (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (S₁ := ShortComplex.mk _ _ _)
      (S₂ := ShortComplex.mk _ _ _) (horseshoeHomologyIso₁ F H n) (horseshoeHomologyIso₂ F H n)
      (horseshoeHomologyIso₃ F H n) (horseshoe_map_f_hom F H n).symm
      (horseshoe_map_g_hom F H n).symm)).2 ((H.shortExact_map_additive F).homology_exact₂ n)
  map_g_comp_δ hS n := by exact rightDerived_map_g_comp_connecting F hS n
  exact_map_g_δ {S} hS n := by
    let H := InjectiveResolution.horseshoe hS (injectiveResolution S.X₁)
      (injectiveResolution S.X₃)
    refine (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (S₁ := ShortComplex.mk _ _ _)
      (S₂ := ShortComplex.mk _ _ _) (horseshoeHomologyIso₂ F H n) (horseshoeHomologyIso₃ F H n)
      (horseshoeHomologyIso₁ F H (n + 1)) (horseshoe_map_g_hom F H n).symm
      (horseshoeConnecting_hom F H n).symm)).2
      ((H.shortExact_map_additive F).homology_exact₃ n (n + 1) (ComplexShape.up_mk n (n + 1) rfl))
  δ_comp_map_f hS n := by exact rightDerivedConnecting_comp_map_f F hS n
  exact_δ_map_f {S} hS n := by
    let H := InjectiveResolution.horseshoe hS (injectiveResolution S.X₁)
      (injectiveResolution S.X₃)
    refine (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (S₁ := ShortComplex.mk _ _ _)
      (S₂ := ShortComplex.mk _ _ _) (horseshoeHomologyIso₃ F H n)
      (horseshoeHomologyIso₁ F H (n + 1)) (horseshoeHomologyIso₂ F H (n + 1))
      (horseshoeConnecting_hom F H n).symm (horseshoe_map_f_hom F H (n + 1)).symm)).2
      ((H.shortExact_map_additive F).homology_exact₁ n (n + 1) (ComplexShape.up_mk n (n + 1) rfl))
  δ_naturality φ hS₁ hS₂ n := Functor.rightDerivedConnecting_naturality F φ hS₁ hS₂ n

@[simp]
lemma Functor.rightDerivedDeltaFunctor_obj (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (n : ℕ) : (Functor.rightDerivedDeltaFunctor F).obj n = F.rightDerived n := rfl

@[simp]
lemma Functor.rightDerivedDeltaFunctor_δ (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    (Functor.rightDerivedDeltaFunctor F).δ hS n = Functor.rightDerivedConnecting F hS n := rfl

/-- The canonical natural isomorphism `(Functor.rightDerivedDeltaFunctor F).obj 0 ≅ F` for an
additive left-exact functor `F : C ⥤ D`. -/
@[expose]
noncomputable def Functor.rightDerivedDeltaFunctorZeroIso (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] : (Functor.rightDerivedDeltaFunctor F).obj 0 ≅ F :=
  F.rightDerivedZeroIsoSelf

/-- Definitional expansion of `Functor.rightDerivedDeltaFunctorZeroIso`. -/
lemma Functor.rightDerivedDeltaFunctorZeroIso_def (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] :
    Functor.rightDerivedDeltaFunctorZeroIso F = F.rightDerivedZeroIsoSelf := rfl

@[simp]
lemma Functor.rightDerivedDeltaFunctorZeroIso_hom (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] :
    (Functor.rightDerivedDeltaFunctorZeroIso F).hom = F.rightDerivedZeroIsoSelf.hom := rfl

@[simp]
lemma Functor.rightDerivedDeltaFunctorZeroIso_inv (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] :
    (Functor.rightDerivedDeltaFunctorZeroIso F).inv = F.toRightDerivedZero := rfl

/-- For any injective object `E : C` and any `n : ℕ`,
`((Functor.rightDerivedDeltaFunctor F).obj (n + 1)).obj E` is a zero object. -/
theorem Functor.isZero_rightDerivedDeltaFunctor_obj_injective_succ (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (n : ℕ) (E : C) [Injective E] :
    IsZero (((Functor.rightDerivedDeltaFunctor F).obj (n + 1)).obj E) :=
  F.isZero_rightDerived_obj_injective_succ n E

end RightDerivedDeltaFunctor

/-! ### 2. Left-exactness of degree `0` of any `δ`-functor -/

section LeftExactZero

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- The degree-`0` component `T.obj 0` of any cohomological `δ`-functor `T : DeltaFunctor C D` is
left exact (preserves finite limits). -/
instance DeltaFunctor.instPreservesFiniteLimitsZero (T : DeltaFunctor C D) :
    PreservesFiniteLimits (T.obj 0) :=
  T.preservesFiniteLimits_zero

end LeftExactZero

/-! ### 3. Effaceability, universality, and universal characterization -/

section UniversalCharacterization

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [EnoughInjectives C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- When `C` has enough injectives, the right derived `δ`-functor
`Functor.rightDerivedDeltaFunctor F` of any additive left-exact functor `F : C ⥤ D` is
effaceable. -/
theorem Functor.isEffaceable_rightDerivedDeltaFunctor (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] :
    (Functor.rightDerivedDeltaFunctor F).IsEffaceable := by
  rw [DeltaFunctor.isEffaceable_iff_succ]
  intro n
  exact Functor.isEffaceable_of_forall_injective fun E _ ↦
    Functor.isZero_rightDerivedDeltaFunctor_obj_injective_succ F n E

/-- When `C` has enough injectives, the right derived `δ`-functor
`Functor.rightDerivedDeltaFunctor F` of any additive left-exact functor `F : C ⥤ D` is
universal. -/
theorem Functor.isUniversal_rightDerivedDeltaFunctor (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] :
    (Functor.rightDerivedDeltaFunctor F).IsUniversal :=
  DeltaFunctor.isUniversal_of_isEffaceable (Functor.isEffaceable_rightDerivedDeltaFunctor F)

/-- Given an abelian category `C` with enough injectives and a universal cohomological `δ`-functor
`T : DeltaFunctor C D`, the canonical isomorphism `T ≅ Functor.rightDerivedDeltaFunctor (T.obj 0)`
extending `(T.obj 0).toRightDerivedZero : T.obj 0 ≅ (T.obj 0).rightDerived 0`. -/
@[expose]
noncomputable def DeltaFunctor.isoRightDerivedOfUniversal (T : DeltaFunctor C D)
    (hT : T.IsUniversal) : T ≅ Functor.rightDerivedDeltaFunctor (T.obj 0) :=
  DeltaFunctor.isoOfUniversal hT (Functor.isUniversal_rightDerivedDeltaFunctor (T.obj 0))
    (T.obj 0).rightDerivedZeroIsoSelf.symm

/-- Definitional expansion of `DeltaFunctor.isoRightDerivedOfUniversal`. -/
lemma DeltaFunctor.isoRightDerivedOfUniversal_def (T : DeltaFunctor C D) (hT : T.IsUniversal) :
    T.isoRightDerivedOfUniversal hT =
      DeltaFunctor.isoOfUniversal hT (Functor.isUniversal_rightDerivedDeltaFunctor (T.obj 0))
        (T.obj 0).rightDerivedZeroIsoSelf.symm := rfl

@[simp]
lemma DeltaFunctor.isoRightDerivedOfUniversal_hom_app_zero (T : DeltaFunctor C D)
    (hT : T.IsUniversal) :
    (T.isoRightDerivedOfUniversal hT).hom.app 0 = (T.obj 0).toRightDerivedZero :=
  DeltaFunctor.isoOfUniversal_hom_app_zero hT _ _

@[simp]
lemma DeltaFunctor.isoRightDerivedOfUniversal_inv_app_zero (T : DeltaFunctor C D)
    (hT : T.IsUniversal) :
    (T.isoRightDerivedOfUniversal hT).inv.app 0 = (T.obj 0).rightDerivedZeroIsoSelf.hom :=
  DeltaFunctor.isoOfUniversal_inv_app_zero hT _ _

/-- Uniqueness of the isomorphism `T ≅ Functor.rightDerivedDeltaFunctor (T.obj 0)` extending
`(T.obj 0).toRightDerivedZero`. -/
theorem DeltaFunctor.isoRightDerivedOfUniversal_unique (T : DeltaFunctor C D)
    (hT : T.IsUniversal) (e : T ≅ Functor.rightDerivedDeltaFunctor (T.obj 0))
    (h₀ : e.hom.app 0 = (T.obj 0).toRightDerivedZero) :
    e = T.isoRightDerivedOfUniversal hT :=
  DeltaFunctor.isoOfUniversal_unique hT (Functor.isUniversal_rightDerivedDeltaFunctor (T.obj 0))
    (T.obj 0).rightDerivedZeroIsoSelf.symm e h₀

/-- The degree-`n` natural isomorphism `T.obj n ≅ (T.obj 0).rightDerived n` extracted from
`DeltaFunctor.isoRightDerivedOfUniversal`. -/
@[expose]
noncomputable def DeltaFunctor.objIsoRightDerivedOfUniversal (T : DeltaFunctor C D)
    (hT : T.IsUniversal) (n : ℕ) : T.obj n ≅ (T.obj 0).rightDerived n :=
  DeltaFunctor.isoApp (T.isoRightDerivedOfUniversal hT) n

lemma DeltaFunctor.objIsoRightDerivedOfUniversal_hom (T : DeltaFunctor C D) (hT : T.IsUniversal)
    (n : ℕ) :
    (T.objIsoRightDerivedOfUniversal hT n).hom = (T.isoRightDerivedOfUniversal hT).hom.app n := rfl

lemma DeltaFunctor.objIsoRightDerivedOfUniversal_inv (T : DeltaFunctor C D) (hT : T.IsUniversal)
    (n : ℕ) :
    (T.objIsoRightDerivedOfUniversal hT n).inv = (T.isoRightDerivedOfUniversal hT).inv.app n := rfl

@[simp]
lemma DeltaFunctor.objIsoRightDerivedOfUniversal_hom_zero (T : DeltaFunctor C D)
    (hT : T.IsUniversal) :
    (T.objIsoRightDerivedOfUniversal hT 0).hom = (T.obj 0).toRightDerivedZero :=
  T.isoRightDerivedOfUniversal_hom_app_zero hT

@[simp]
lemma DeltaFunctor.objIsoRightDerivedOfUniversal_inv_zero (T : DeltaFunctor C D)
    (hT : T.IsUniversal) :
    (T.objIsoRightDerivedOfUniversal hT 0).inv = (T.obj 0).rightDerivedZeroIsoSelf.hom :=
  T.isoRightDerivedOfUniversal_inv_app_zero hT

/-- Every universal `δ`-functor out of an abelian category with enough injectives vanishes in
positive degrees on every injective object. -/
theorem DeltaFunctor.IsUniversal.isZero_obj_injective_succ {T : DeltaFunctor C D}
    (hT : T.IsUniversal) (n : ℕ) (E : C) [Injective E] : IsZero ((T.obj (n + 1)).obj E) :=
  ((T.obj 0).isZero_rightDerived_obj_injective_succ n E).of_iso
    ((T.objIsoRightDerivedOfUniversal hT (n + 1)).app E)

/-- When `C` has enough injectives, every universal `δ`-functor `T : DeltaFunctor C D` is
effaceable. -/
theorem DeltaFunctor.IsUniversal.isEffaceable {T : DeltaFunctor C D} (hT : T.IsUniversal) :
    T.IsEffaceable :=
  (DeltaFunctor.isEffaceable_iff_of_iso (T.isoRightDerivedOfUniversal hT)).2
    (Functor.isEffaceable_rightDerivedDeltaFunctor (T.obj 0))

/-- When `C` has enough injectives, a cohomological `δ`-functor `T : DeltaFunctor C D` is universal
if and only if it is effaceable. -/
theorem DeltaFunctor.isUniversal_iff_isEffaceable (T : DeltaFunctor C D) :
    T.IsUniversal ↔ T.IsEffaceable :=
  ⟨IsUniversal.isEffaceable, DeltaFunctor.isUniversal_of_isEffaceable⟩

/-- The canonical isomorphism `T ≅ Functor.rightDerivedDeltaFunctor (T.obj 0)` for an effaceable
`δ`-functor `T` out of an abelian category with enough injectives. -/
@[expose]
noncomputable def DeltaFunctor.isoRightDerivedOfEffaceable (T : DeltaFunctor C D)
    (hT : T.IsEffaceable) : T ≅ Functor.rightDerivedDeltaFunctor (T.obj 0) :=
  T.isoRightDerivedOfUniversal (DeltaFunctor.isUniversal_of_isEffaceable hT)

@[simp]
lemma DeltaFunctor.isoRightDerivedOfEffaceable_hom_app_zero (T : DeltaFunctor C D)
    (hT : T.IsEffaceable) :
    (T.isoRightDerivedOfEffaceable hT).hom.app 0 = (T.obj 0).toRightDerivedZero :=
  T.isoRightDerivedOfUniversal_hom_app_zero _

@[simp]
lemma DeltaFunctor.isoRightDerivedOfEffaceable_inv_app_zero (T : DeltaFunctor C D)
    (hT : T.IsEffaceable) :
    (T.isoRightDerivedOfEffaceable hT).inv.app 0 = (T.obj 0).rightDerivedZeroIsoSelf.hom :=
  T.isoRightDerivedOfUniversal_inv_app_zero _

/-- The degree-`n` natural isomorphism `T.obj n ≅ (T.obj 0).rightDerived n` for an effaceable
`δ`-functor `T` out of an abelian category with enough injectives. -/
@[expose]
noncomputable def DeltaFunctor.objIsoRightDerivedOfEffaceable (T : DeltaFunctor C D)
    (hT : T.IsEffaceable) (n : ℕ) : T.obj n ≅ (T.obj 0).rightDerived n :=
  T.objIsoRightDerivedOfUniversal (DeltaFunctor.isUniversal_of_isEffaceable hT) n

lemma DeltaFunctor.objIsoRightDerivedOfEffaceable_hom (T : DeltaFunctor C D) (hT : T.IsEffaceable)
    (n : ℕ) :
    (T.objIsoRightDerivedOfEffaceable hT n).hom =
      (T.isoRightDerivedOfEffaceable hT).hom.app n := rfl

lemma DeltaFunctor.objIsoRightDerivedOfEffaceable_inv (T : DeltaFunctor C D) (hT : T.IsEffaceable)
    (n : ℕ) :
    (T.objIsoRightDerivedOfEffaceable hT n).inv =
      (T.isoRightDerivedOfEffaceable hT).inv.app n := rfl

/-- Given an additive left-exact functor `F : C ⥤ D`, a universal `δ`-functor
`T : DeltaFunctor C D`, and a natural isomorphism `e₀ : F ≅ T.obj 0`,
`rightDerivedIsoOfUniversal F T hT e₀` is the unique isomorphism
`Functor.rightDerivedDeltaFunctor F ≅ T` extending `F.rightDerivedZeroIsoSelf ≪≫ e₀`. -/
@[expose]
noncomputable def DeltaFunctor.rightDerivedIsoOfUniversal (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (T : DeltaFunctor C D) (hT : T.IsUniversal) (e₀ : F ≅ T.obj 0) :
    Functor.rightDerivedDeltaFunctor F ≅ T :=
  DeltaFunctor.isoOfUniversal (Functor.isUniversal_rightDerivedDeltaFunctor F) hT
    (F.rightDerivedZeroIsoSelf ≪≫ e₀)

@[simp]
lemma DeltaFunctor.rightDerivedIsoOfUniversal_hom_app_zero (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (T : DeltaFunctor C D) (hT : T.IsUniversal) (e₀ : F ≅ T.obj 0) :
    (DeltaFunctor.rightDerivedIsoOfUniversal F T hT e₀).hom.app 0 =
      F.rightDerivedZeroIsoSelf.hom ≫ e₀.hom :=
  DeltaFunctor.isoOfUniversal_hom_app_zero _ _ _

@[simp]
lemma DeltaFunctor.rightDerivedIsoOfUniversal_inv_app_zero (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (T : DeltaFunctor C D) (hT : T.IsUniversal) (e₀ : F ≅ T.obj 0) :
    (DeltaFunctor.rightDerivedIsoOfUniversal F T hT e₀).inv.app 0 =
      e₀.inv ≫ F.toRightDerivedZero :=
  DeltaFunctor.isoOfUniversal_inv_app_zero _ _ _

/-- Uniqueness of the isomorphism `Functor.rightDerivedDeltaFunctor F ≅ T` extending
`F.rightDerivedZeroIsoSelf ≪≫ e₀`. -/
theorem DeltaFunctor.rightDerivedIsoOfUniversal_unique (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (T : DeltaFunctor C D) (hT : T.IsUniversal) (e₀ : F ≅ T.obj 0)
    (e : Functor.rightDerivedDeltaFunctor F ≅ T)
    (h₀ : e.hom.app 0 = F.rightDerivedZeroIsoSelf.hom ≫ e₀.hom) :
    e = DeltaFunctor.rightDerivedIsoOfUniversal F T hT e₀ :=
  DeltaFunctor.isoOfUniversal_unique (Functor.isUniversal_rightDerivedDeltaFunctor F) hT
    (F.rightDerivedZeroIsoSelf ≪≫ e₀) e h₀

/-- The degree-`n` natural isomorphism `F.rightDerived n ≅ T.obj n` extracted from
`DeltaFunctor.rightDerivedIsoOfUniversal`. -/
@[expose]
noncomputable def DeltaFunctor.objRightDerivedIsoOfUniversal (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (T : DeltaFunctor C D) (hT : T.IsUniversal) (e₀ : F ≅ T.obj 0)
    (n : ℕ) : F.rightDerived n ≅ T.obj n :=
  DeltaFunctor.isoApp (DeltaFunctor.rightDerivedIsoOfUniversal F T hT e₀) n

lemma DeltaFunctor.objRightDerivedIsoOfUniversal_hom (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (T : DeltaFunctor C D) (hT : T.IsUniversal) (e₀ : F ≅ T.obj 0)
    (n : ℕ) : (DeltaFunctor.objRightDerivedIsoOfUniversal F T hT e₀ n).hom =
      (DeltaFunctor.rightDerivedIsoOfUniversal F T hT e₀).hom.app n := rfl

lemma DeltaFunctor.objRightDerivedIsoOfUniversal_inv (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (T : DeltaFunctor C D) (hT : T.IsUniversal) (e₀ : F ≅ T.obj 0)
    (n : ℕ) : (DeltaFunctor.objRightDerivedIsoOfUniversal F T hT e₀ n).inv =
      (DeltaFunctor.rightDerivedIsoOfUniversal F T hT e₀).inv.app n := rfl

/-- Given an additive left-exact functor `F : C ⥤ D`, an effaceable `δ`-functor
`T : DeltaFunctor C D`, and a natural isomorphism `e₀ : F ≅ T.obj 0`, the unique isomorphism
`Functor.rightDerivedDeltaFunctor F ≅ T` extending `F.rightDerivedZeroIsoSelf ≪≫ e₀`. -/
@[expose]
noncomputable def DeltaFunctor.rightDerivedIsoOfEffaceable (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (T : DeltaFunctor C D) (hT : T.IsEffaceable) (e₀ : F ≅ T.obj 0) :
    Functor.rightDerivedDeltaFunctor F ≅ T :=
  DeltaFunctor.rightDerivedIsoOfUniversal F T (DeltaFunctor.isUniversal_of_isEffaceable hT) e₀

/-- The degree-`n` natural isomorphism `F.rightDerived n ≅ T.obj n` extracted from
`DeltaFunctor.rightDerivedIsoOfEffaceable`. -/
@[expose]
noncomputable def DeltaFunctor.objRightDerivedIsoOfEffaceable (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (T : DeltaFunctor C D) (hT : T.IsEffaceable) (e₀ : F ≅ T.obj 0)
    (n : ℕ) : F.rightDerived n ≅ T.obj n :=
  DeltaFunctor.objRightDerivedIsoOfUniversal F T (DeltaFunctor.isUniversal_of_isEffaceable hT) e₀ n

lemma DeltaFunctor.objRightDerivedIsoOfEffaceable_hom (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (T : DeltaFunctor C D) (hT : T.IsEffaceable) (e₀ : F ≅ T.obj 0)
    (n : ℕ) : (DeltaFunctor.objRightDerivedIsoOfEffaceable F T hT e₀ n).hom =
      (DeltaFunctor.rightDerivedIsoOfEffaceable F T hT e₀).hom.app n := rfl

lemma DeltaFunctor.objRightDerivedIsoOfEffaceable_inv (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (T : DeltaFunctor C D) (hT : T.IsEffaceable) (e₀ : F ≅ T.obj 0)
    (n : ℕ) : (DeltaFunctor.objRightDerivedIsoOfEffaceable F T hT e₀ n).inv =
      (DeltaFunctor.rightDerivedIsoOfEffaceable F T hT e₀).inv.app n := rfl

/-! ### 4. Sanity check on `ModuleCat.{0} ℤ` -/

example : Nonempty (DeltaFunctor.idModuleCatInt ≅
    Functor.rightDerivedDeltaFunctor (𝟭 (ModuleCat.{0} ℤ))) :=
  ⟨DeltaFunctor.idModuleCatInt.isoRightDerivedOfUniversal DeltaFunctor.isUniversal_idModuleCatInt⟩

end UniversalCharacterization

end PaperLib.CategoryTheory
