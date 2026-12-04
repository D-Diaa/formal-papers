/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Accessible.GabrielUlmerOrthogonal.GabrielUlmerDuality
public import PaperLib.Condensed.CondensedAb.Exactness.GeneratorsInternalHom
public import PaperLib.Condensed.CondensedAb.InternallyProjective.NullSequenceGenerators
public import PaperLib.Condensed.Solid.Stability.NullSequence
public import Mathlib.CategoryTheory.Abelian.Subcategory

import all PaperLib.Condensed.CondensedAb.Exactness.GeneratorsInternalHom
import PaperLib.CategoryTheory.Presentable.Completeness
import PaperLib.CategoryTheory.Presentable.DiagramCategories
import PaperLib.CategoryTheory.Presentable.Presheaf
import PaperLib.Condensed.CondensedAb.GrothendieckAB6InternHom.AbelianInternalHom
import PaperLib.Condensed.Solid.Stability.CategoricalClosure
import PaperLib.Condensed.Solid.Stability.DiscreteSolid
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Images
import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import Mathlib.CategoryTheory.Monoidal.Braided.Reflection
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
import Mathlib.CategoryTheory.ObjectProperty.Local
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Retracts
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveColimits
import Mathlib.CategoryTheory.Sites.Coherent.RegularSheaves
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.Condensed.Discrete.LocallyConstant
import Mathlib.Condensed.Discrete.Module
import Mathlib.Condensed.Light.EffectiveEpi
import Mathlib.Condensed.Light.Explicit
import Mathlib.Condensed.Light.TopCatAdjunction
import Mathlib.Condensed.Light.TopComparison
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Solidification Left Adjoint, Completed Tensor Product, and Exact Abelian Subcategory

Constructs the idempotent solidification left adjoint
(`PaperLib.Condensed.Solid.solidification_leftAdjoint_idempotent`), completed solid tensor product
(`PaperLib.Condensed.Solid.solidProfiniteMeasure_prod_completedTensor`), and exact abelian
structure (`PaperLib.Condensed.Solid.solidModule_exactAbelian_internalHomClosed`) on
`PaperLib.Condensed.Solid.SolidLightMod R ⊆ LightCondMod.{0} R`, together with the separation
results `PaperLib.Condensed.Solid.discreteMod_isLightSolid`,
`PaperLib.Condensed.Solid.discreteIntLight_isLightSolid_and_nonzero`, and
`PaperLib.Condensed.Solid.realsTopLightCond_solidification_eq_zero`.

## Main definitions

* `PaperLib.Condensed.Solid.idSubShift`: the null-sequence test operator `1 - shift` on
  `nullSeqGenerator R`.
* `PaperLib.Condensed.Solid.isLightSolidProperty`, `PaperLib.Condensed.Solid.SolidLightMod`:
  orthogonality-characterized light solid `R`-modules and their full subcategory.
* `PaperLib.Condensed.Solid.lightSolidification`, `PaperLib.Condensed.Solid.lightSolidificationAdj`:
  the reflective solidification left adjoint and adjunction.
* `PaperLib.Condensed.Solid.solidTensor`: the completed solid tensor product `L(ιM ⊗ ιN)`.
* `PaperLib.Condensed.Solid.realsTopLightCond`: the light condensed abelian group `S ↦ C(S, ℝ)`.

## Main results

* `PaperLib.Condensed.Solid.solidification_leftAdjoint_idempotent`: reflectivity, local finite
  presentability, and idempotence of light solidification.
* `PaperLib.Condensed.Solid.solidProfiniteMeasure_prod_completedTensor`: symmetric monoidal closed
  structure on `SolidLightMod R`, colimit preservation, and profinite product compatibility.
* `PaperLib.Condensed.Solid.solidModule_exactAbelian_internalHomClosed`: exact abelian structure on
  `SolidLightMod R` and closure under small limits, small colimits, extensions, and internal homs.
* `PaperLib.Condensed.Solid.discreteMod_isLightSolid`,
  `PaperLib.Condensed.Solid.realsTopLightCond_solidification_eq_zero`: solidity of discrete
  modules and vanishing of `lightSolidification ℤ` on `realsTopLightCond`.

## References

* [P. Scholze, *Lectures on Condensed Mathematics*][scholze2019condensed], 2019,
  <https://www.math.uni-bonn.de/people/scholze/Condensed.pdf>.

## Tags

condensed mathematics, solid modules, solidification, completed tensor product, abelian category
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal MonoidalCategory MonoidalClosed
open LightProfinite OnePoint Condensed PaperLib.Condensed.AbExactness Condensed.SolidStability
open PaperLib.Condensed.AbelianHuberAnalytic PaperLib.Condensed.PyknoticSixFunctors
open PaperLib.CategoryTheory.Accessible
open scoped Topology

namespace PaperLib.Condensed.Solid

attribute [local instance] Cardinal.fact_isRegular_aleph0

universe u v w

noncomputable section

section LocalPresentabilityAndSolidification

private def moduleCatCoyonedaRingIsoForget (R : Type u) [Ring R] :
    coyoneda.obj (op (ModuleCat.of.{u} R R)) ≅ CategoryTheory.forget (ModuleCat.{u} R) :=
  NatIso.ofComponents (fun M ↦
    { hom := ↾fun f ↦ let f' : ModuleCat.of.{u} R R ⟶ M := f; f' (1 : R)
      inv := ↾fun (m : M) ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)
      hom_inv_id := by
        ext f; refine ModuleCat.hom_ext <| LinearMap.ext_ring ?_
        let f' : ModuleCat.of.{u} R R ⟶ M := f
        change (ModuleCat.ofHom (LinearMap.toSpanSingleton R M (f' (1 : R)))) 1 = f' 1; simp
      inv_hom_id := by
        ext m; change (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)) (1 : R) = m; simp })
    (fun {_ _} _ ↦ by ext _; rfl)
/-- For every ring `R : Type u`, `ModuleCat.{u} R` is locally finitely presentable. -/
theorem isCardinalLocallyPresentable_moduleCat (R : Type u) [Ring R] :
    IsCardinalLocallyPresentable.{u} (ModuleCat.{u} R) Cardinal.aleph0.{u} := by
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨ObjectProperty.singleton (ModuleCat.of.{u} R R), inferInstance, ?_, ?_⟩
  · rw [ObjectProperty.isStrongGenerator_iff]
    refine ⟨fun {X Y f g} h ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_, fun {X Y i _} h ↦ ?_⟩
    · simpa using congr_arg (fun φ : ModuleCat.of.{u} R R ⟶ Y ↦ φ (1 : R))
        (h _ ((ObjectProperty.singleton_iff _ _).mpr rfl)
          (ModuleCat.ofHom (LinearMap.toSpanSingleton R X x)))
    · have : Epi i := (ModuleCat.epi_iff_surjective i).mpr fun y ↦ by
        obtain ⟨f, hf⟩ := h _ ((ObjectProperty.singleton_iff _ _).mpr rfl)
          (ModuleCat.ofHom (LinearMap.toSpanSingleton R Y y))
        exact ⟨f (1 : R), by simpa using congr_arg (fun φ : _ ⟶ Y ↦ φ (1 : R)) hf⟩
      exact isIso_of_mono_of_epi i
  · intro X hX; rw [ObjectProperty.singleton_iff] at hX; subst hX
    change IsCardinalPresentable.{u} (ModuleCat.of.{u} R R) Cardinal.aleph0.{u}
    rw [isCardinalPresentable_iff_isCardinalAccessible_coyoneda_obj]
    have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u} R)) :=
      Limits.preservesFilteredColimitsOfSize_shrink _
    have : (CategoryTheory.forget (ModuleCat.{u} R)).IsCardinalAccessible Cardinal.aleph0.{u} :=
      Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mpr inferInstance
    exact Functor.isCardinalAccessible_of_natIso
      (moduleCatCoyonedaRingIsoForget R).symm Cardinal.aleph0.{u}
private lemma isSheaf_pointwiseFilteredColimit_lightCondMod {R : Type u} [Ring R]
    {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ LightCondMod.{u} R) :
    Presheaf.IsSheaf (coherentTopology LightProfinite.{u})
      ((F ⋙ sheafToPresheaf (coherentTopology LightProfinite.{u}) (ModuleCat.{u} R)).flip ⋙
        colim) := by
  let G := F ⋙ sheafToPresheaf (coherentTopology LightProfinite.{u}) (ModuleCat.{u} R)
  rw [Presheaf.isSheaf_iff_preservesFiniteProducts_and_equalizerCondition]
  refine ⟨?_, fun X B π _ c hc ↦ ?_⟩
  · have : PreservesFiniteProducts G.flip := ⟨fun n ↦ preservesLimitsOfShape_of_evaluation G.flip
      (Discrete (Fin n)) fun j ↦ inferInstanceAs (PreservesLimitsOfShape _ (F.obj j).obj)⟩
    exact comp_preservesFiniteProducts G.flip colim
  · have : HasExactColimitsOfShape J (ModuleCat.{u} R) := AB5OfSize.ofShape J
    let fk := Fork.ofι (G.flip.map π.op) (regularTopology.equalizerCondition_w G.flip c)
    have hfk : IsLimit fk := evaluationJointlyReflectsLimits _ fun j ↦
      (isLimitMapConeForkEquiv ((evaluation J (ModuleCat.{u} R)).obj j)
        (regularTopology.equalizerCondition_w G.flip c)).symm
        (LightCondensed.equalizerCondition (F.obj j) π c hc).some
    exact ⟨(isLimitMapConeForkEquiv colim
      (regularTopology.equalizerCondition_w G.flip c)) (isLimitOfPreserves colim hfk)⟩
/-- The inclusion `sheafToPresheaf` for `LightCondMod.{u} R` preserves `u`-small filtered
colimits. -/
theorem sheafToPresheaf_preservesFilteredColimits_lightCondMod (R : Type u) [Ring R] :
    PreservesFilteredColimitsOfSize.{u, u}
      (sheafToPresheaf (coherentTopology LightProfinite.{u}) (ModuleCat.{u} R)) where
  preserves_filtered_colimits J _ _ := { preservesColimit := fun {F} ↦
    have := Sheaf.createsColimitOfIsSheaf F fun c hc ↦ by
      let i : c.pt ≅ (F ⋙ sheafToPresheaf (coherentTopology LightProfinite.{u})
          (ModuleCat.{u} R)).flip ⋙ colim := hc.coconePointUniqueUpToIso (pointwiseIsColimit _)
      rw [Presheaf.isSheaf_of_iso_iff i]; exact isSheaf_pointwiseFilteredColimit_lightCondMod F
    inferInstance }
/-- `LightCondMod.{u} R` is locally finitely presentable for every ring `R : Type u`. -/
theorem isLocallyFinitelyPresentable_lightCondMod (R : Type u) [Ring R] :
    IsLocallyFinitelyPresentable.{u} (LightCondMod.{u} R) :=
  have := isCardinalLocallyPresentable_moduleCat R
  have : IsCardinalLocallyPresentable.{u}
      (LightProfinite.{u}ᵒᵖ ⥤ ModuleCat.{u} R) Cardinal.aleph0.{u} :=
    ((equivSmallModel.{u} LightProfinite.{u}).op.congrLeft).symm.isCardinalLocallyPresentable
      Cardinal.aleph0.{u}
  have := sheafToPresheaf_preservesFilteredColimits_lightCondMod R
  have : (sheafToPresheaf (coherentTopology LightProfinite.{u})
      (ModuleCat.{u} R)).IsCardinalAccessible Cardinal.aleph0.{u} :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mpr inferInstance
  (sheafificationAdjunction (coherentTopology LightProfinite.{u})
    (ModuleCat.{u} R)).isCardinalLocallyPresentable Cardinal.aleph0.{u}
private lemma isLocallyPresentable_lightCondMod (R : Type) [CommRing R] :
    IsLocallyPresentable.{0} (LightCondMod.{0} R) :=
  have := isLocallyFinitelyPresentable_lightCondMod R
  ⟨Cardinal.aleph0.{0}, inferInstance, inferInstance⟩

private lemma tendsto_coe_onePoint_infty :
    Filter.Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) Filter.atTop (𝓝 ∞) :=
  (OnePoint.continuous_iff_from_nat id).mp continuous_id
private def onePointNatHom (f : ℕ → ℕ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ℕ∪{∞} ⟶ ℕ∪{∞} := ConcreteCategory.ofHom
  ⟨fun x ↦ match x with | OnePoint.some n => OnePoint.some (f n) | none => ∞,
    (OnePoint.continuous_iff_from_nat _).mpr (tendsto_coe_onePoint_infty.comp hf)⟩
/-- The continuous shift map `ℕ∪{∞} ⟶ ℕ∪{∞}` sending `n ↦ n + 1` and fixing `∞`. -/
@[expose] def nullSeqShiftMap : ℕ∪{∞} ⟶ ℕ∪{∞} := ConcreteCategory.ofHom
  ⟨fun x ↦ match x with | OnePoint.some n => OnePoint.some (n + 1) | none => ∞,
    (OnePoint.continuous_iff_from_nat _).mpr
      (((OnePoint.continuous_iff_from_nat id).mp continuous_id).comp
        (Filter.tendsto_add_atTop_nat 1))⟩
/-- Evaluation of `nullSeqShiftMap` on a natural number `n : ℕ`. -/
@[simp] theorem nullSeqShiftMap_apply_some (n : ℕ) :
    nullSeqShiftMap (OnePoint.some n) = OnePoint.some (n + 1) := rfl
/-- Evaluation of `nullSeqShiftMap` at the limit point `∞`. -/
@[simp] theorem nullSeqShiftMap_apply_infty : nullSeqShiftMap (∞ : ℕ∪{∞}) = (∞ : ℕ∪{∞}) := rfl
/-- The continuous inclusion `* ⟶ ℕ∪{∞}` picking out `∞`. -/
@[expose] def nullSeqPointInftyMap : LightProfinite.of PUnit ⟶ ℕ∪{∞} :=
  ConcreteCategory.ofHom ⟨fun _ ↦ (∞ : OnePoint ℕ), continuous_const⟩
/-- Evaluation of `nullSeqPointInftyMap`. -/
@[simp] theorem nullSeqPointInftyMap_apply (x : LightProfinite.of PUnit) :
    nullSeqPointInftyMap x = (∞ : OnePoint ℕ) := rfl
/-- The point-at-infinity inclusion `* ⟶ ℕ∪{∞}` commutes with `nullSeqShiftMap`. -/
@[simp] theorem nullSeqPointInftyMap_comp_shiftMap :
    nullSeqPointInftyMap ≫ nullSeqShiftMap = nullSeqPointInftyMap := by ext _; rfl
private abbrev nullSeqIncl (R : Type) [CommRing R] :
    nullSeqGenerator R ⟶ (LightCondensed.free R).obj (ℕ∪{∞}).toCondensed :=
  kernel.ι (nullSeqAugmentation R)
private lemma eq_of_comp_nullSeqIncl {R : Type} [CommRing R] {A : LightCondMod.{0} R}
    {f g : A ⟶ nullSeqGenerator R} (h : f ≫ nullSeqIncl R = g ≫ nullSeqIncl R) : f = g :=
  have : Mono (nullSeqIncl R) := inferInstanceAs (Mono (kernel.ι (nullSeqAugmentation R)))
  (cancel_mono (nullSeqIncl R)).mp h
private lemma freeMap_comp_augmentation (R : Type) [CommRing R] (m : ℕ∪{∞} ⟶ ℕ∪{∞}) :
    (LightCondensed.free R).map (lightProfiniteToLightCondSet.map m) ≫
      nullSeqAugmentation R = nullSeqAugmentation R := by
  have hA : nullSeqAugmentation R = (LightCondensed.free R).map (lightProfiniteToLightCondSet.map
      (ConcreteCategory.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩)) := rfl
  rw [hA, ← Functor.map_comp, ← Functor.map_comp]; rfl
private def nullSeqEndo (R : Type) [CommRing R] (m : ℕ∪{∞} ⟶ ℕ∪{∞}) :
    nullSeqGenerator R ⟶ nullSeqGenerator R :=
  kernel.lift (nullSeqAugmentation R)
    (nullSeqIncl R ≫ (LightCondensed.free R).map (lightProfiniteToLightCondSet.map m))
    (by rw [Category.assoc, freeMap_comp_augmentation]; exact kernel.condition _)
private lemma nullSeqEndo_comp_incl (R : Type) [CommRing R] (m : ℕ∪{∞} ⟶ ℕ∪{∞}) :
    nullSeqEndo R m ≫ nullSeqIncl R =
      nullSeqIncl R ≫ (LightCondensed.free R).map (lightProfiniteToLightCondSet.map m) :=
  kernel.lift_ι _ _ _
private lemma nullSeqEndo_comp {R : Type} [CommRing R] (m₁ m₂ : ℕ∪{∞} ⟶ ℕ∪{∞}) :
    nullSeqEndo R m₁ ≫ nullSeqEndo R m₂ = nullSeqEndo R (m₁ ≫ m₂) := by
  apply eq_of_comp_nullSeqIncl; simp only [Category.assoc, nullSeqEndo_comp_incl]
  rw [← Category.assoc, nullSeqEndo_comp_incl, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
/-- The shift endomorphism on the null-sequence generator `P = ker(R[ℕ∪{∞}] → R[*])`. -/
def nullSeqShift (R : Type) [CommRing R] : nullSeqGenerator R ⟶ nullSeqGenerator R :=
  nullSeqEndo R nullSeqShiftMap
@[simp] lemma nullSeqShift_comp_incl (R : Type) [CommRing R] :
    nullSeqShift R ≫ kernel.ι (nullSeqAugmentation R) = kernel.ι (nullSeqAugmentation R) ≫
      (LightCondensed.free R).map (lightProfiniteToLightCondSet.map nullSeqShiftMap) :=
  nullSeqEndo_comp_incl R nullSeqShiftMap
/-- The operator `1 - shift : nullSeqGenerator R ⟶ nullSeqGenerator R` testing light solidity. -/
@[expose] def idSubShift (R : Type) [CommRing R] : nullSeqGenerator R ⟶ nullSeqGenerator R :=
  𝟙 (nullSeqGenerator R) - nullSeqShift R
lemma idSubShift_def (R : Type) [CommRing R] :
    idSubShift R = 𝟙 (nullSeqGenerator R) - nullSeqShift R := rfl
/-- Object property of light solid `R`-modules in `LightCondMod.{0} R`: modules `M` for which
precomposition with `1 - shift` on `ihom (nullSeqGenerator R) M` is an isomorphism. -/
@[expose] def isLightSolidProperty (R : Type) [CommRing R] : ObjectProperty (LightCondMod.{0} R) :=
  fun M ↦ IsIso ((MonoidalClosed.pre (idSubShift R)).app M)
/-- Definitional equality for `isLightSolidProperty`. -/
theorem isLightSolidProperty_def (R : Type) [CommRing R] :
    isLightSolidProperty R = fun M ↦ IsIso ((MonoidalClosed.pre (idSubShift R)).app M) := rfl
/-- Membership characterization for `isLightSolidProperty`. -/
@[simp] theorem isLightSolidProperty_iff (R : Type) [CommRing R] (M : LightCondMod.{0} R) :
    isLightSolidProperty R M ↔ IsIso ((MonoidalClosed.pre (idSubShift R)).app M) := Iff.rfl
/-- Full subcategory of light solid condensed `R`-modules. -/
abbrev SolidLightMod (R : Type) [CommRing R] := (isLightSolidProperty R).FullSubcategory

private def nullSeqRetractProj (R : Type) [CommRing R] :
    (LightCondensed.free R).obj (ℕ∪{∞}).toCondensed ⟶ nullSeqGenerator R :=
  kernel.lift (nullSeqAugmentation R) (𝟙 _ - nullSeqAugmentation R ≫ nullSeqInftySection R) <| by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc,
      nullSeqInftySection_comp_augmentation, Category.comp_id, sub_self]
private lemma nullSeqRetractProj_comp_incl (R : Type) [CommRing R] : nullSeqRetractProj R ≫
    nullSeqIncl R = 𝟙 _ - nullSeqAugmentation R ≫ nullSeqInftySection R := kernel.lift_ι _ _ _
private lemma incl_comp_nullSeqRetractProj (R : Type) [CommRing R] :
    nullSeqIncl R ≫ nullSeqRetractProj R = 𝟙 (nullSeqGenerator R) := by
  apply eq_of_comp_nullSeqIncl; rw [Category.assoc, nullSeqRetractProj_comp_incl,
    Preadditive.comp_sub, Category.comp_id, Category.id_comp, ← Category.assoc,
    show nullSeqIncl R ≫ nullSeqAugmentation R = 0 from kernel.condition _, zero_comp, sub_zero]
private lemma inftySection_comp_nullSeqRetractProj (R : Type) [CommRing R] :
    nullSeqInftySection R ≫ nullSeqRetractProj R = 0 := by
  apply eq_of_comp_nullSeqIncl; rw [Category.assoc, nullSeqRetractProj_comp_incl, zero_comp,
    Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
    nullSeqInftySection_comp_augmentation, Category.id_comp, sub_self]
private lemma nullSeqInftySection_eq_free (R : Type) [CommRing R] : nullSeqInftySection R =
    (LightCondensed.free R).map (lightProfiniteToLightCondSet.map nullSeqPointInftyMap) := rfl
private lemma nullSeqRetractProj_comp_endo {R : Type} [CommRing R] (m : ℕ∪{∞} ⟶ ℕ∪{∞})
    (hm : nullSeqPointInftyMap ≫ m = nullSeqPointInftyMap) :
    nullSeqRetractProj R ≫ nullSeqEndo R m =
      (LightCondensed.free R).map (lightProfiniteToLightCondSet.map m) ≫ nullSeqRetractProj R := by
  apply eq_of_comp_nullSeqIncl
  have hInf : nullSeqInftySection R ≫
      (LightCondensed.free R).map (lightProfiniteToLightCondSet.map m) = nullSeqInftySection R := by
    rw [nullSeqInftySection_eq_free, ← Functor.map_comp, ← Functor.map_comp, hm]
  rw [Category.assoc, nullSeqEndo_comp_incl, ← Category.assoc, nullSeqRetractProj_comp_incl,
    Category.assoc, nullSeqRetractProj_comp_incl, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, Category.assoc, hInf, ← Category.assoc,
    freeMap_comp_augmentation]

/-- The `0`-small generating family of morphisms `(1 - shift) ▷ R[S]` indexed by
`S : SmallModel.{0} LightProfinite.{0}`. -/
inductive lightSolidMorphisms (R : Type) [CommRing R] : MorphismProperty (LightCondMod.{0} R)
  | mk (S : SmallModel.{0} LightProfinite.{0}) :
      lightSolidMorphisms R ((idSubShift R) ▷ ((LightCondensed.free R).obj
        ((equivSmallModel.{0} LightProfinite.{0}).inverse.obj S).toCondensed))
/-- `lightSolidMorphisms R` is `0`-small. -/
theorem lightSolidMorphisms_isSmall (R : Type) [CommRing R] :
    MorphismProperty.IsSmall.{0} (lightSolidMorphisms R) :=
  ⟨small_of_surjective (f := fun S : SmallModel.{0} LightProfinite.{0} ↦
    ⟨Arrow.mk ((idSubShift R) ▷ ((LightCondensed.free R).obj
      ((equivSmallModel.{0} LightProfinite.{0}).inverse.obj S).toCondensed)),
      lightSolidMorphisms.mk S⟩) (by rintro ⟨⟨_, _, φ⟩, ⟨S⟩⟩; exact ⟨S, rfl⟩)⟩
/-- Orthogonality to `lightSolidMorphisms R` coincides with `isLightSolidProperty R`. -/
theorem lightSolidMorphisms_isLocal_eq (R : Type) [CommRing R] :
    (lightSolidMorphisms R).isLocal = isLightSolidProperty R := by
  ext M; rw [MorphismProperty.isLocal_iff, isLightSolidProperty_iff]
  have hMod : IsIso ((MonoidalClosed.pre (idSubShift R)).app M) ↔ ∀ T : LightProfinite.{0},
      Function.Bijective (((MonoidalClosed.pre (idSubShift R)).app M).hom.app ⟨T⟩) := by
    let U := sheafToPresheaf (coherentTopology LightProfinite.{0}) (ModuleCat.{0} R)
    refine ⟨fun _ T ↦ ?_, fun hT ↦ ?_⟩
    · have : IsIso ((U.map ((MonoidalClosed.pre (idSubShift R)).app M)).app ⟨T⟩) := inferInstance
      exact ConcreteCategory.bijective_of_isIso _
    · have : IsIso (U.map ((MonoidalClosed.pre (idSubShift R)).app M)) := by
        rw [NatTrans.isIso_iff_isIso_app]; rintro ⟨T⟩
        exact (ConcreteCategory.isIso_iff_bijective
          (((MonoidalClosed.pre (idSubShift R)).app M).hom.app ⟨T⟩)).mpr (hT T)
      exact isIso_of_reflects_iso _ U
  have hSmall : (∀ T : LightProfinite.{0},
        Function.Bijective (((MonoidalClosed.pre (idSubShift R)).app M).hom.app ⟨T⟩)) ↔
      ∀ S : SmallModel.{0} LightProfinite.{0},
        Function.Bijective (((MonoidalClosed.pre (idSubShift R)).app M).hom.app
          ⟨(equivSmallModel.{0} LightProfinite.{0}).inverse.obj S⟩) := by
    refine ⟨fun h S ↦ h _, fun h T ↦ ?_⟩
    let e := equivSmallModel.{0} LightProfinite.{0}
    let S' := e.inverse.obj (e.functor.obj T); let isoT : S' ≅ T := e.unitIso.symm.app T
    let α := ((MonoidalClosed.pre (idSubShift R)).app M).hom
    let F := ((ihom (nullSeqGenerator R)).obj M).obj
    have hEq : α.app ⟨T⟩ = F.map isoT.hom.op ≫ α.app ⟨S'⟩ ≫ F.map isoT.inv.op := by
      have hnat := α.naturality isoT.hom.op; dsimp [F] at hnat ⊢
      rw [← Category.assoc, hnat, Category.assoc, ← CategoryTheory.Functor.map_comp, ← op_comp,
        Iso.inv_hom_id, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
    have hFun : ⇑(ConcreteCategory.hom (α.app ⟨T⟩)) = ⇑(ConcreteCategory.hom (F.map isoT.inv.op)) ∘
        ⇑(ConcreteCategory.hom (α.app ⟨S'⟩)) ∘ ⇑(ConcreteCategory.hom (F.map isoT.hom.op)) := by
      funext x; rw [hEq]; rfl
    change Function.Bijective (⇑(ConcreteCategory.hom (α.app ⟨T⟩))); rw [hFun]
    exact (ConcreteCategory.bijective_of_isIso (F.map isoT.inv.op)).comp
      ((h (e.functor.obj T)).comp (ConcreteCategory.bijective_of_isIso (F.map isoT.hom.op)))
  refine ⟨fun hloc ↦ ?_, fun hIso X Y φ hφ ↦ ?_⟩
  · rw [hMod, hSmall]; intro S; let S' := (equivSmallModel.{0} LightProfinite.{0}).inverse.obj S
    let eQ := lightCondIhomProbeEquiv (nullSeqGenerator R) M S'
    let gMap := ⇑(ConcreteCategory.hom (((MonoidalClosed.pre (idSubShift R)).app M).hom.app ⟨S'⟩))
    have hcomp : ∀ g : nullSeqGenerator R ⊗ (LightCondensed.free R).obj S'.toCondensed ⟶ M,
        eQ (gMap (eQ.symm g)) =
          (idSubShift R ▷ (LightCondensed.free R).obj S'.toCondensed) ≫ g := fun g ↦ by
      dsimp [eQ, gMap]; rw [lightCondIhomProbeEquiv_natural_middle, Equiv.apply_symm_apply]
    have hbij := hloc _ (lightSolidMorphisms.mk S)
    refine ⟨fun x y hxy ↦ eQ.injective (hbij.1 ?_), fun y ↦ ?_⟩
    · change (idSubShift R ▷ (LightCondensed.free R).obj S'.toCondensed) ≫ eQ x =
        (idSubShift R ▷ (LightCondensed.free R).obj S'.toCondensed) ≫ eQ y
      have hx := hcomp (eQ x); have hy := hcomp (eQ y)
      rw [Equiv.symm_apply_apply] at hx hy; rw [← hx, ← hy]; exact congrArg eQ hxy
    · obtain ⟨a, ha⟩ := hbij.2 (eQ y); refine ⟨eQ.symm a, eQ.injective ?_⟩; rw [hcomp]; exact ha
  · cases hφ with
    | mk S =>
      let S' := (equivSmallModel.{0} LightProfinite.{0}).inverse.obj S
      let eQ := lightCondIhomProbeEquiv (nullSeqGenerator R) M S'
      have hcomp : (fun g : nullSeqGenerator R ⊗ (LightCondensed.free R).obj S'.toCondensed ⟶ M ↦
          (idSubShift R ▷ (LightCondensed.free R).obj S'.toCondensed) ≫ g) =
          eQ ∘ ⇑(ConcreteCategory.hom (((MonoidalClosed.pre (idSubShift R)).app M).hom.app ⟨S'⟩))
            ∘ eQ.symm := funext fun g ↦ by
        dsimp [eQ]; rw [lightCondIhomProbeEquiv_natural_middle, Equiv.apply_symm_apply]
      rw [hcomp]; exact eQ.bijective.comp (((hMod.mp hIso) S').comp eQ.symm.bijective)
/-- For every ring `R : Type u` and light profinite set `S : LightProfinite.{u}`, the free light
condensed module `R[S]` is finitely presentable in `LightCondMod.{u} R`. -/
theorem isFinitelyPresentable_freeLightCondMod (R : Type u) [Ring R] (S : LightProfinite.{u}) :
    IsFinitelyPresentable.{u} ((LightCondensed.free R).obj S.toCondensed) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  let G : LightCondMod.{u} R ⥤ Type (u + 1) :=
    sheafToPresheaf (coherentTopology LightProfinite.{u}) (ModuleCat.{u} R) ⋙
      (evaluation LightProfinite.{u}ᵒᵖ (ModuleCat.{u} R)).obj ⟨S⟩ ⋙
      CategoryTheory.forget (ModuleCat.{u} R) ⋙ uliftFunctor.{u + 1, u}
  let e : coyoneda.obj (op ((LightCondensed.free R).obj S.toCondensed)) ≅ G :=
    NatIso.ofComponents
      (fun M ↦ Equiv.toIso ((freeLightCondModAdjunctionHomEquiv S M).trans Equiv.ulift.symm))
      (fun {M N} g ↦ by
        ext f; apply ULift.down_injective
        exact freeLightCondModAdjunctionHomEquiv_comp_right S f g)
  have := sheafToPresheaf_preservesFilteredColimits_lightCondMod R
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u} R)) :=
    Limits.preservesFilteredColimitsOfSize_shrink _
  exact ⟨fun _ _ _ ↦ Limits.preservesColimitsOfShape_of_natIso e.symm⟩
/-- For every `S : LightProfinite.{0}`, `nullSeqGenerator R ⊗ R[S]` is finitely presentable. -/
theorem isFinitelyPresentable_nullSeqGenerator_tensor_free (R : Type) [CommRing R]
    (S : LightProfinite.{0}) : IsFinitelyPresentable.{0}
      (nullSeqGenerator R ⊗ (LightCondensed.free R).obj S.toCondensed) := by
  let retP : Retract (nullSeqGenerator R) ((LightCondensed.free R).obj (ℕ∪{∞}).toCondensed) :=
    ⟨nullSeqIncl R, nullSeqRetractProj R, incl_comp_nullSeqRetractProj R⟩
  have _ : IsCardinalPresentable.{0}
      ((LightCondensed.free R).obj (ℕ∪{∞} ⊗ S).toCondensed) ℵ₀ :=
    isFinitelyPresentable_freeLightCondMod R (ℕ∪{∞} ⊗ S)
  have _ : IsCardinalPresentable.{0}
      ((tensorRight ((LightCondensed.free R).obj S.toCondensed)).obj
        ((LightCondensed.free R).obj (ℕ∪{∞}).toCondensed)) ℵ₀ :=
    isCardinalPresentable_of_iso (freeLightCondModTensorIso R (ℕ∪{∞}) S).symm ℵ₀
  exact (retP.map
    (tensorRight ((LightCondensed.free R).obj S.toCondensed))).isCardinalPresentable ℵ₀
private lemma lightSolidMorphisms_isFinitelyPresentable (R : Type) [CommRing R] :
    ∀ {X Y : LightCondMod.{0} R} (f : X ⟶ Y), lightSolidMorphisms R f →
      IsCardinalPresentable.{0} X Cardinal.aleph0.{0} ∧
        IsCardinalPresentable.{0} Y Cardinal.aleph0.{0} := by
  rintro _ _ _ ⟨S⟩; have h := isFinitelyPresentable_nullSeqGenerator_tensor_free R
    ((equivSmallModel.{0} LightProfinite.{0}).inverse.obj S); exact ⟨h, h⟩

/-- Reflective inclusion `(isLightSolidProperty R).ι : SolidLightMod R ⥤ LightCondMod.{0} R`. -/
@[instance_reducible]
def lightSolidReflective (R : Type) [CommRing R] :
    Reflective (isLightSolidProperty R).ι := by
  have := isLocallyPresentable_lightCondMod R; have := lightSolidMorphisms_isSmall R
  have hRefl := orthogonalReflective (lightSolidMorphisms R) Cardinal.aleph0.{0}
    (lightSolidMorphisms_isFinitelyPresentable R)
  rwa [lightSolidMorphisms_isLocal_eq R] at hRefl
/-- The light solidification left adjoint `LightCondMod.{0} R ⥤ SolidLightMod R`. -/
def lightSolidification (R : Type) [CommRing R] :
    LightCondMod.{0} R ⥤ SolidLightMod R :=
  let _ := lightSolidReflective R; reflector (isLightSolidProperty R).ι
/-- The reflective adjunction `lightSolidification R ⊣ (isLightSolidProperty R).ι`. -/
def lightSolidificationAdj (R : Type) [CommRing R] :
    lightSolidification R ⊣ (isLightSolidProperty R).ι :=
  let _ := lightSolidReflective R; reflectorAdjunction (isLightSolidProperty R).ι
/-- `SolidLightMod R` is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_solidLightMod (R : Type) [CommRing R] :
    IsLocallyFinitelyPresentable.{0} (SolidLightMod R) := by
  have := isLocallyPresentable_lightCondMod R; have := lightSolidMorphisms_isSmall R
  have h := smallOrthogonalityClass_reflective (lightSolidMorphisms R) Cardinal.aleph0.{0}
    (lightSolidMorphisms_isFinitelyPresentable R)
  rw [lightSolidMorphisms_isLocal_eq R] at h
  exact h.2.2.2.1 (isLocallyFinitelyPresentable_lightCondMod R)
/-- The solidification unit at `M` is an isomorphism iff `M` is light solid. -/
theorem isIso_lightSolidification_unit_iff (R : Type) [CommRing R] (M : LightCondMod.{0} R) :
    IsIso ((lightSolidificationAdj R).unit.app M) ↔ isLightSolidProperty R M := by
  let _ := lightSolidReflective R
  change IsIso ((reflectorAdjunction (isLightSolidProperty R).ι).unit.app M) ↔
    isLightSolidProperty R M
  rw [Adjunction.isIso_unit_app_iff_mem_essImage]
  refine ⟨fun ⟨N, ⟨e⟩⟩ ↦ ?_, fun hM ↦ ⟨⟨M, hM⟩, ⟨Iso.refl M⟩⟩⟩
  have : (isLightSolidProperty R).IsClosedUnderIsomorphisms := by
    rw [← lightSolidMorphisms_isLocal_eq R]; infer_instance
  exact (isLightSolidProperty R).prop_of_iso e N.property
/-- When `M` is light solid, the solidification unit at `M` is an isomorphism. -/
theorem isIso_lightSolidification_unit_of_isSolid (R : Type) [CommRing R]
    (M : LightCondMod.{0} R) (hM : isLightSolidProperty R M) :
    IsIso ((lightSolidificationAdj R).unit.app M) := (isIso_lightSolidification_unit_iff R M).mpr hM
/-- Idempotence of light solidification: `L(η_M)` is an isomorphism for every `M`. -/
theorem isIso_lightSolidification_map_unit (R : Type) [CommRing R] (M : LightCondMod.{0} R) :
    IsIso ((lightSolidification R).map ((lightSolidificationAdj R).unit.app M)) := by
  let _ := lightSolidReflective R
  have hEq : (lightSolidificationAdj R).unit.app
      ((isLightSolidProperty R).ι.obj ((lightSolidification R).obj M)) =
      (isLightSolidProperty R).ι.map
        ((lightSolidification R).map ((lightSolidificationAdj R).unit.app M)) :=
    unit_obj_eq_map_unit (isLightSolidProperty R).ι M
  have : IsIso ((isLightSolidProperty R).ι.map
      ((lightSolidification R).map ((lightSolidificationAdj R).unit.app M))) := by
    rw [← hEq]
    exact isIso_lightSolidification_unit_of_isSolid R _ ((lightSolidification R).obj M).property
  exact isIso_of_fully_faithful (isLightSolidProperty R).ι _

/-- Summary of idempotent solidification properties:
1. `SolidLightMod R` is locally finitely presentable and reflective in `LightCondMod.{0} R`.
2. `(lightSolidificationAdj R).unit.app M` is an iso iff `isLightSolidProperty R M`, the counit
   is an iso, and `(lightSolidification R).map ((lightSolidificationAdj R).unit.app M)` is an iso.
3. In `CondensedMod.{u} R'`, `profiniteSolid` satisfies the universal solidification property. -/
theorem solidification_leftAdjoint_idempotent (R : Type) [CommRing R]
    (R' : Type (u + 1)) [Ring R'] :
    Nonempty (Reflective (isLightSolidProperty R).ι) ∧
      IsLocallyFinitelyPresentable.{0} (SolidLightMod R) ∧
      (∀ M : LightCondMod.{0} R,
        IsIso ((lightSolidificationAdj R).unit.app M) ↔ isLightSolidProperty R M) ∧
      (∀ M : LightCondMod.{0} R,
        IsIso ((lightSolidification R).map ((lightSolidificationAdj R).unit.app M))) ∧
      IsIso (lightSolidificationAdj R).counit ∧
      (∀ X : Profinite.{u}, CondensedMod.IsSolid R' ((profiniteSolid R').obj X)) ∧
      (∀ A : CondensedMod.{u} R',
        CondensedMod.IsSolid R' A ↔
          ∀ (X : Profinite.{u}) (g : (profiniteFree R').obj X ⟶ A),
            ∃! f : (profiniteSolid R').obj X ⟶ A,
              (profiniteSolidification R').app X ≫ f = g) ∧
      (∀ (A : CondensedMod.{u} R') [CondensedMod.IsSolid R' A] (X : Profinite.{u}),
        Nonempty (((profiniteSolid R').obj X ⟶ A) ≃
          ((Condensed.free R').obj (profiniteToCondensed.obj X) ⟶ A))) :=
  ⟨⟨lightSolidReflective R⟩, isLocallyFinitelyPresentable_solidLightMod R,
   isIso_lightSolidification_unit_iff R, isIso_lightSolidification_map_unit R,
   let _ := lightSolidReflective R; inferInstance,
   fun X ↦ isSolid_profiniteSolid R' X, fun A ↦ isSolid_iff_existsUnique A,
   fun A _ X ↦ ⟨solidLiftEquiv A X⟩⟩

end LocalPresentabilityAndSolidification

section SolidTensorAndCompletedProduct

open BraidedCategory

private def tensorLeftSwap {R : Type} [CommRing R] (P B A : LightCondMod.{0} R) :
    P ⊗ (B ⊗ A) ≅ B ⊗ (P ⊗ A) where
  hom := (α_ P B A).inv ≫ ((β_ P B).hom ▷ A) ≫ (α_ B P A).hom
  inv := (α_ B P A).inv ≫ ((β_ P B).inv ▷ A) ≫ (α_ P B A).hom
  hom_inv_id := by simp only [Category.assoc, Iso.hom_inv_id_assoc]; rw [← Category.assoc
    ((β_ P B).hom ▷ A), ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id]
  inv_hom_id := by simp only [Category.assoc, Iso.hom_inv_id_assoc]; rw [← Category.assoc
    ((β_ P B).inv ▷ A), ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id]
private lemma tensorLeftSwap_natural {R : Type} [CommRing R] {P Q : LightCondMod.{0} R}
    (f : P ⟶ Q) (B A : LightCondMod.{0} R) :
    (f ▷ (B ⊗ A)) ≫ (tensorLeftSwap Q B A).hom = (tensorLeftSwap P B A).hom ≫ (B ◁ (f ▷ A)) := by
  dsimp [tensorLeftSwap]; rw [whiskerRight_tensor]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (f ▷ B ▷ A) ((β_ Q B).hom ▷ A), ← comp_whiskerRight,
    braiding_naturality_left, comp_whiskerRight, Category.assoc]
  rw [show (B ◁ f) ▷ A ≫ (α_ B Q A).hom = (α_ B P A).hom ≫ (B ◁ (f ▷ A)) by simp]
private def ihomSwapHomEquiv {R : Type} [CommRing R] (X B A M : LightCondMod.{0} R) :
    (A ⟶ (ihom X).obj ((ihom B).obj M)) ≃ (B ⊗ A ⟶ (ihom X).obj M) where
  toFun h := MonoidalClosed.curry ((tensorLeftSwap X B A).hom ≫
    MonoidalClosed.uncurry (MonoidalClosed.uncurry h))
  invFun k := MonoidalClosed.curry (MonoidalClosed.curry ((tensorLeftSwap X B A).inv ≫
    MonoidalClosed.uncurry k))
  left_inv h := by simp
  right_inv k := by simp
private lemma ihomSwapHomEquiv_comp_pre {R : Type} [CommRing R] {P Q : LightCondMod.{0} R}
    (f : P ⟶ Q) (B A M : LightCondMod.{0} R) (g : A ⟶ (ihom Q).obj ((ihom B).obj M)) :
    ihomSwapHomEquiv P B A M (g ≫ (MonoidalClosed.pre f).app ((ihom B).obj M)) =
      ihomSwapHomEquiv Q B A M g ≫ (MonoidalClosed.pre f).app M := by
  have hcp : ∀ {X N : LightCondMod.{0} R} (k : Q ⊗ X ⟶ N),
      MonoidalClosed.curry (f ▷ X ≫ k) = MonoidalClosed.curry k ≫ (MonoidalClosed.pre f).app N :=
    fun k ↦ MonoidalClosed.uncurry_injective <| by
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_pre, ← Category.assoc, whisker_exchange, Category.assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  have hun : ∀ h : A ⟶ (ihom Q).obj ((ihom B).obj M),
      MonoidalClosed.uncurry (h ≫ (MonoidalClosed.pre f).app ((ihom B).obj M)) =
        (f ▷ A) ≫ MonoidalClosed.uncurry h := fun h ↦ by
    apply MonoidalClosed.curry_injective
    rw [MonoidalClosed.curry_uncurry, hcp, MonoidalClosed.curry_uncurry]
  dsimp [ihomSwapHomEquiv]; rw [hun, MonoidalClosed.uncurry_natural_left, ← Category.assoc,
    ← tensorLeftSwap_natural, Category.assoc, hcp]

/-- Exponential ideal property: if `M` is light solid, then so is `B ⟹ M` for every `B`. -/
theorem isLightSolidProperty_exponentialIdeal (R : Type) [CommRing R]
    {M : LightCondMod.{0} R} (hM : isLightSolidProperty R M) (B : LightCondMod.{0} R) :
    isLightSolidProperty R ((ihom B).obj M) := by
  rw [isLightSolidProperty_iff] at hM ⊢; rw [isIso_iff_isIso_yoneda_map]; intro A
  rw [isIso_iff_bijective]; let e := ihomSwapHomEquiv (nullSeqGenerator R) B A M
  have hM' : Function.Bijective (fun k : B ⊗ A ⟶ (ihom (nullSeqGenerator R)).obj M ↦
      k ≫ (MonoidalClosed.pre (idSubShift R)).app M) :=
    (isIso_iff_bijective _).mp ((isIso_iff_isIso_yoneda_map _).mp hM (B ⊗ A))
  have hcomp : ∀ g, e (g ≫ (MonoidalClosed.pre (idSubShift R)).app ((ihom B).obj M)) =
      e g ≫ (MonoidalClosed.pre (idSubShift R)).app M :=
    fun g ↦ ihomSwapHomEquiv_comp_pre (idSubShift R) B A M g
  refine ⟨fun g₁ g₂ h12 ↦ e.injective (hM'.1 ((hcomp g₁).symm.trans ((congrArg e h12).trans
    (hcomp g₂)))), fun k ↦ ?_⟩
  obtain ⟨k', hk'⟩ := hM'.2 (e k); refine ⟨e.symm k', e.injective ?_⟩
  change e (e.symm k' ≫ (MonoidalClosed.pre (idSubShift R)).app ((ihom B).obj M)) = e k
  rw [hcomp, Equiv.apply_symm_apply]; exact hk'
/-- Day's reflection condition (iii): `L(η_A ▷ B)` is an isomorphism for all `A, B`. -/
theorem isIso_lightSolidification_whiskerRight_unit (R : Type) [CommRing R]
    (A B : LightCondMod.{0} R) :
    IsIso ((lightSolidification R).map ((lightSolidificationAdj R).unit.app A ▷ B)) :=
  let _ := lightSolidReflective R
  (((Monoidal.Reflective.isIso_tfae (lightSolidificationAdj R)).out 1 3 :).mp fun c d ↦
    isIso_lightSolidification_unit_of_isSolid R _
      (isLightSolidProperty_exponentialIdeal R c.property d)) A B
/-- Day's reflection condition (iv): `L(η_A ⊗ₘ η_B)` is an isomorphism for all `A, B`. -/
theorem isIso_lightSolidification_tensor_unit (R : Type) [CommRing R]
    (A B : LightCondMod.{0} R) :
    IsIso ((lightSolidification R).map
      ((lightSolidificationAdj R).unit.app A ⊗ₘ (lightSolidificationAdj R).unit.app B)) :=
  let _ := lightSolidReflective R
  (((Monoidal.Reflective.isIso_tfae (lightSolidificationAdj R)).out 1 4 :).mp fun c d ↦
    isIso_lightSolidification_unit_of_isSolid R _
      (isLightSolidProperty_exponentialIdeal R c.property d)) A B
/-- Weak equivalences for light solidification: morphisms inverted by `lightSolidification R`. -/
@[expose] def lightSolidWeakEquivalences (R : Type) [CommRing R] :
    MorphismProperty (LightCondMod.{0} R) :=
  (MorphismProperty.isomorphisms (SolidLightMod R)).inverseImage (lightSolidification R)
theorem lightSolidWeakEquivalences_def (R : Type) [CommRing R] : lightSolidWeakEquivalences R =
      (MorphismProperty.isomorphisms (SolidLightMod R)).inverseImage (lightSolidification R) := rfl
@[simp] theorem lightSolidWeakEquivalences_iff (R : Type) [CommRing R]
    {X Y : LightCondMod.{0} R} (f : X ⟶ Y) :
    lightSolidWeakEquivalences R f ↔ IsIso ((lightSolidification R).map f) := Iff.rfl
scoped instance instIsLocalizationLightSolidification (R : Type) [CommRing R] :
    (lightSolidification R).IsLocalization (lightSolidWeakEquivalences R) :=
  (lightSolidificationAdj R).isLocalization
private lemma lightSolidification_map_whiskerRight_isIso {R : Type} [CommRing R]
    {X₁ X₂ : LightCondMod.{0} R} (f : X₁ ⟶ X₂) (hf : IsIso ((lightSolidification R).map f))
    (Y : LightCondMod.{0} R) : IsIso ((lightSolidification R).map (f ▷ Y)) := by
  have hwh := congrArg (fun u ↦ u ▷ Y) ((lightSolidificationAdj R).unit.naturality f)
  dsimp at hwh; rw [comp_whiskerRight, comp_whiskerRight] at hwh
  have hmap := congrArg (lightSolidification R).map hwh; simp only [Functor.map_comp] at hmap
  have := isIso_lightSolidification_whiskerRight_unit R X₁ Y
  have := isIso_lightSolidification_whiskerRight_unit R X₂ Y
  have : IsIso ((lightSolidification R).map (f ▷ Y) ≫
      (lightSolidification R).map ((lightSolidificationAdj R).unit.app X₂ ▷ Y)) := by
    rw [hmap]; infer_instance
  exact IsIso.of_isIso_comp_right _
    ((lightSolidification R).map ((lightSolidificationAdj R).unit.app X₂ ▷ Y))
scoped instance instIsMonoidalLightSolidWeakEquivalences (R : Type) [CommRing R] :
    (lightSolidWeakEquivalences R).IsMonoidal := by
  have : (lightSolidWeakEquivalences R).IsMultiplicative := inferInstanceAs
    ((MorphismProperty.isomorphisms (SolidLightMod R)).inverseImage _).IsMultiplicative
  refine MorphismProperty.IsMonoidal.mk' (lightSolidWeakEquivalences R)
    fun {X₁ X₂ Y₁ Y₂} f g hf hg ↦ ?_
  change IsIso ((lightSolidification R).map (f ⊗ₘ g))
  have := lightSolidification_map_whiskerRight_isIso f hf Y₁
  have : IsIso ((lightSolidification R).map (X₂ ◁ g)) := by
    have hbr : X₂ ◁ g = (β_ X₂ Y₁).hom ≫ (g ▷ X₂) ≫ (β_ X₂ Y₂).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]; exact braiding_naturality_right X₂ g
    have := lightSolidification_map_whiskerRight_isIso g hg X₂
    rw [hbr, Functor.map_comp, Functor.map_comp]; infer_instance
  rw [tensorHom_def f g, Functor.map_comp]; infer_instance
/-- Symmetric monoidal structure on `SolidLightMod R` via localization of `LightCondMod.{0} R`. -/
scoped instance instMonoidalCategorySolidLightMod (R : Type) [CommRing R] :
    MonoidalCategory (SolidLightMod R) := inferInstanceAs (MonoidalCategory
      (LocalizedMonoidal (lightSolidification R) (lightSolidWeakEquivalences R) (Iso.refl _)))
/-- Symmetric braiding structure on `SolidLightMod R` via localization. -/
scoped instance instSymmetricCategorySolidLightMod (R : Type) [CommRing R] :
    SymmetricCategory (SolidLightMod R) := inferInstanceAs (SymmetricCategory
      (LocalizedMonoidal (lightSolidification R) (lightSolidWeakEquivalences R) (Iso.refl _)))
/-- Strong monoidal structure on `lightSolidification R`. -/
scoped instance instMonoidalLightSolidification (R : Type) [CommRing R] :
    (lightSolidification R).Monoidal := inferInstanceAs (Localization.Monoidal.toMonoidalCategory
      (lightSolidification R) (lightSolidWeakEquivalences R) (Iso.refl _)).Monoidal
/-- Closed monoidal structure on `SolidLightMod R` via Day's reflection theorem. -/
scoped instance instMonoidalClosedSolidLightMod (R : Type) [CommRing R] :
    MonoidalClosed (SolidLightMod R) :=
  Monoidal.Reflective.monoidalClosed (lightSolidificationAdj R)
/-- Completed solid tensor product bifunctor `M ⊗^solid N = L(ιM ⊗ ιN)` on `SolidLightMod R`. -/
@[expose] def solidTensor (R : Type) [CommRing R] :
    SolidLightMod R ⥤ SolidLightMod R ⥤ SolidLightMod R where
  obj M := (isLightSolidProperty R).ι ⋙ tensorLeft ((isLightSolidProperty R).ι.obj M) ⋙
    lightSolidification R
  map {M₁ M₂} f :=
    { app := fun N ↦ (lightSolidification R).map
        (((isLightSolidProperty R).ι.map f) ▷ ((isLightSolidProperty R).ι.obj N))
      naturality := fun {N₁ N₂} g ↦ by
        dsimp; rw [← CategoryTheory.Functor.map_comp,
          ← CategoryTheory.Functor.map_comp, whisker_exchange] }
  map_id _ := NatTrans.ext (funext fun _ ↦ by
    dsimp; rw [id_whiskerRight, CategoryTheory.Functor.map_id])
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ by
    dsimp; rw [comp_whiskerRight, CategoryTheory.Functor.map_comp])
private def solidTensorObjIsoTensorLeft (R : Type) [CommRing R] (M : SolidLightMod R) :
    (isLightSolidProperty R).ι ⋙ tensorLeft ((isLightSolidProperty R).ι.obj M) ⋙
      lightSolidification R ≅ (curriedTensor (SolidLightMod R)).obj M :=
  NatIso.ofComponents (fun N ↦ (Functor.Monoidal.μIso (lightSolidification R)
      ((isLightSolidProperty R).ι.obj M) ((isLightSolidProperty R).ι.obj N)).symm ≪≫
    tensorIso (asIso ((lightSolidificationAdj R).counit.app M))
      (asIso ((lightSolidificationAdj R).counit.app N))) (fun {N₁ N₂} g ↦ by
    dsimp; rw [Category.assoc, ← CategoryTheory.Functor.OplaxMonoidal.δ_natural_right_assoc]
    congr 1
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
    congr 1; exact (lightSolidificationAdj R).counit.naturality g)
/-- Natural comparison between `solidTensor R` and the localized monoidal tensor on
`SolidLightMod R`. -/
def solidTensorIsoCurriedTensor (R : Type) [CommRing R] :
    solidTensor R ≅ curriedTensor (SolidLightMod R) :=
  NatIso.ofComponents (solidTensorObjIsoTensorLeft R) fun {M₁ M₂} f ↦
    NatTrans.ext (funext fun N ↦ by
      dsimp [solidTensor, solidTensorObjIsoTensorLeft]
      rw [Category.assoc, ← CategoryTheory.Functor.OplaxMonoidal.δ_natural_left_assoc]; congr 1
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
      congr 1; exact (lightSolidificationAdj R).counit.naturality f)
/-- Strong monoidal comparison `L(A ⊗ B) ≅ solidTensor R (L A) (L B)`. -/
def lightSolidificationTensorIso (R : Type) [CommRing R] (A B : LightCondMod.{0} R) :
    (lightSolidification R).obj (A ⊗ B) ≅
      ((solidTensor R).obj ((lightSolidification R).obj A)).obj ((lightSolidification R).obj B) :=
  @asIso _ _ _ _ ((lightSolidification R).map ((lightSolidificationAdj R).unit.app A ⊗ₘ
    (lightSolidificationAdj R).unit.app B)) (isIso_lightSolidification_tensor_unit R A B)
/-- `((solidTensor R).obj M)` preserves all `0`-small colimits. -/
theorem solidTensor_obj_preservesColimits (R : Type) [CommRing R] (M : SolidLightMod R) :
    PreservesColimits ((solidTensor R).obj M) :=
  let _ : PreservesColimits (tensorLeft M) :=
    Adjunction.leftAdjoint_preservesColimits (ihom.adjunction M)
  ⟨fun {_} _ ↦ Limits.preservesColimitsOfShape_of_natIso
    ((solidTensorIsoCurriedTensor R).app M).symm⟩
/-- `((solidTensor R).flip.obj N)` preserves all `0`-small colimits. -/
theorem solidTensor_flip_obj_preservesColimits (R : Type) [CommRing R] (N : SolidLightMod R) :
    PreservesColimits ((solidTensor R).flip.obj N) := by
  have : PreservesColimits (tensorLeft N) :=
    Adjunction.leftAdjoint_preservesColimits (ihom.adjunction N)
  have e : (solidTensor R).flip.obj N ≅ tensorLeft N := NatIso.ofComponents
    (fun M ↦ (((solidTensorIsoCurriedTensor R).app M).app N :
      ((solidTensor R).flip.obj N).obj M ≅ M ⊗ N) ≪≫ β_ M N)
    (fun {M₁ M₂} f ↦ by
      dsimp; have hnat := NatTrans.congr_app ((solidTensorIsoCurriedTensor R).hom.naturality f) N
      dsimp at hnat; rw [← Category.assoc, hnat, Category.assoc, braiding_naturality_left,
        Category.assoc])
  exact ⟨fun {_} _ ↦ Limits.preservesColimitsOfShape_of_natIso e.symm⟩
/-- Solidification of `R[S × T]` agrees with the solid tensor product of `L(R[S])` and
`L(R[T])`. -/
def solidFreeProdIsoSolidTensor (R : Type) [CommRing R] (S T : LightProfinite.{0}) :
    (lightSolidification R).obj ((LightCondensed.free R).obj (S ⊗ T).toCondensed) ≅
      ((solidTensor R).obj
        ((lightSolidification R).obj ((LightCondensed.free R).obj S.toCondensed))).obj
        ((lightSolidification R).obj ((LightCondensed.free R).obj T.toCondensed)) :=
  (lightSolidification R).mapIso
      (freeLightCondModTensorIso R S T).symm ≪≫
    lightSolidificationTensorIso R _ _

/-- Summary of the solid tensor product and profinite completed product properties:
1. `SolidLightMod R` carries a symmetric monoidal closed structure whose completed tensor
   `solidTensor R` preserves `0`-small colimits in each variable.
2. `lightSolidification R` is strong monoidal and satisfies
   `L(R[S × T]) ≅ L(R[S]) ⊗^solid L(R[T])`.
3. In `CondensedMod.{u} R'`, `R'[X × Y]^\solid` is solid and splits via
   `profiniteSolidIsoPiDiscrete`. -/
theorem solidProfiniteMeasure_prod_completedTensor (R : Type) [CommRing R]
    (R' : Type (u + 1)) [Ring R'] :
    Nonempty (MonoidalClosed (SolidLightMod R)) ∧
      (∀ A B : LightCondMod.{0} R, Nonempty ((lightSolidification R).obj (A ⊗ B) ≅
        ((solidTensor R).obj ((lightSolidification R).obj A)).obj
          ((lightSolidification R).obj B))) ∧
      (∀ S T : LightProfinite.{0}, Nonempty
        ((lightSolidification R).obj ((LightCondensed.free R).obj (S ⊗ T).toCondensed) ≅
          ((solidTensor R).obj
            ((lightSolidification R).obj ((LightCondensed.free R).obj S.toCondensed))).obj
            ((lightSolidification R).obj ((LightCondensed.free R).obj T.toCondensed)))) ∧
      (∀ M : SolidLightMod R,
        PreservesColimits ((solidTensor R).obj M) ∧
          PreservesColimits ((solidTensor R).flip.obj M)) ∧
      (∀ X Y : Profinite.{u},
        CondensedMod.IsSolid R' ((profiniteSolid R').obj (X ⨯ Y)) ∧
          Nonempty ((profiniteSolid R').obj (X ⨯ Y) ≅
            ∏ᶜ (fun _ : ULift.{u + 1} (Module.Free.ChooseBasisIndex ℤ
              (LocallyConstant (X ⨯ Y : Profinite.{u}) ℤ)) ↦ discreteRingMod R'))) :=
  ⟨⟨inferInstance⟩, fun A B ↦ ⟨lightSolidificationTensorIso R A B⟩,
   fun S T ↦ ⟨solidFreeProdIsoSolidTensor R S T⟩,
   fun M ↦ ⟨solidTensor_obj_preservesColimits R M, solidTensor_flip_obj_preservesColimits R M⟩,
   fun X Y ↦ ⟨isSolid_profiniteSolid R' (X ⨯ Y), ⟨profiniteSolidIsoPiDiscrete R' (X ⨯ Y)⟩⟩⟩

end SolidTensorAndCompletedProduct

section Section3_ExactAbelianAndSeparation

open BraidedCategory
open scoped ZeroObject

scoped instance instIsClosedUnderLimitsOfShapeLightSolid (R : Type) [CommRing R]
    (J : Type*) [Category* J] : (isLightSolidProperty R).IsClosedUnderLimitsOfShape J := by
  rw [← lightSolidMorphisms_isLocal_eq R]; infer_instance
scoped instance instIsClosedUnderFiniteLimitsLightSolid (R : Type) [CommRing R] :
    (isLightSolidProperty R).IsClosedUnderFiniteLimits := ⟨fun _ _ _ ↦ inferInstance⟩
scoped instance instIsClosedUnderIsomorphismsLightSolid (R : Type) [CommRing R] :
    (isLightSolidProperty R).IsClosedUnderIsomorphisms := by
  rw [← lightSolidMorphisms_isLocal_eq R]; infer_instance
scoped instance instContainsZeroLightSolid (R : Type) [CommRing R] :
    (isLightSolidProperty R).ContainsZero where
  exists_zero := ⟨(0 : LightCondMod.{0} R), isZero_zero _,
    ObjectProperty.prop_of_isTerminal (isLightSolidProperty R) _ (isZero_zero _).isTerminal⟩
scoped instance instIsClosedUnderKernelsLightSolid (R : Type) [CommRing R] :
    (isLightSolidProperty R).IsClosedUnderKernels where
  kernels_le := by
    rintro Z ⟨f, k, hk, hf⟩
    exact ObjectProperty.prop_of_isLimit (isLightSolidProperty R) hk fun b ↦ match b with
      | .zero => hf.1 | .one => hf.2
scoped instance instIsClosedUnderFiniteProductsLightSolid (R : Type) [CommRing R] :
    (isLightSolidProperty R).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.of_isClosedUnderLimitsOfShape.{0}
    (fun _ _ ↦ inferInstance)
scoped instance instIsStableUnderRetractsLightSolid (R : Type) [CommRing R] :
    (isLightSolidProperty R).IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    rw [isLightSolidProperty_iff] at hY ⊢
    let F := ihom (nullSeqGenerator R); let α := MonoidalClosed.pre (idSubShift R)
    refine ⟨⟨F.map r.i ≫ inv (α.app Y) ≫ F.map r.r, ?_, ?_⟩⟩
    · rw [← Category.assoc, ← α.naturality r.i, Category.assoc, IsIso.hom_inv_id_assoc,
        ← F.map_comp, r.retract, F.map_id]
    · rw [Category.assoc, Category.assoc, α.naturality r.r, ← Category.assoc (inv (α.app Y)),
        IsIso.inv_hom_id, Category.id_comp, ← F.map_comp, r.retract, F.map_id]
private lemma lightTensorLeft_additive {R : Type} [CommRing R] (Y : LightCondMod.{0} R) :
    (tensorLeft Y).Additive :=
  have : (tensorLeft Y).PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_map_zero_object
    ((IsInitial.ofUniqueHom (fun _ ↦ MonoidalClosed.uncurry 0)
      (fun _ _ ↦ MonoidalClosed.curry_injective ((isZero_zero _).eq_of_src _ _))).uniqueUpToIso
        (isZero_zero _).isInitial)
  let _ := preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorLeft Y)
  Functor.additive_of_preservesBinaryBiproducts (tensorLeft Y)
private lemma ihom_nullSeqGenerator_preservesCokernels (R : Type) [CommRing R]
    {X Y : LightCondMod.{0} R} (f : X ⟶ Y) :
    PreservesColimit (parallelPair f 0) (ihom (nullSeqGenerator R)) := by
  let G := ihom (nullSeqGenerator R); have := internallyProjective_nullSeqGenerator R
  have : G.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_map_zero_object
    ((IsTerminal.ofUniqueHom (fun _ ↦ MonoidalClosed.curry 0)
      (fun _ _ ↦ MonoidalClosed.uncurry_injective ((isZero_zero _).eq_of_tgt _ _))).uniqueUpToIso
        (isZero_zero _).isTerminal)
  let S := ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (kernel.condition _)
  have hCokI := (lightCondIhom_exact_of_internallyProjective
    (nullSeqGenerator R) S ⟨ShortComplex.exact_kernel (cokernel.π f)⟩).gIsCokernel
  have : Epi (G.map (Abelian.factorThruImage f)) := G.map_epi _
  exact Limits.preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
    ((isColimitMapCoconeCoforkEquiv' G (cokernel.condition f)).symm <|
      CokernelCofork.IsColimit.ofπ (G.map (cokernel.π f))
        (by rw [← G.map_comp, cokernel.condition, G.map_zero])
        (fun {T} k hk ↦ hCokI.desc (CokernelCofork.ofπ k (by
          dsimp [S]; rw [← cancel_epi (G.map (Abelian.factorThruImage f)), ← Category.assoc,
            ← G.map_comp, Abelian.image.fac, hk, comp_zero])))
        (fun {T} k hk ↦ hCokI.fac (CokernelCofork.ofπ k _) .one)
        (fun {T} k hk m hm ↦ by
          rw [← cancel_epi (G.map (cokernel.π f))]
          exact hm.trans (hCokI.fac (CokernelCofork.ofπ k _) .one).symm))
scoped instance instIsClosedUnderCokernelsLightSolid (R : Type) [CommRing R] :
    (isLightSolidProperty R).IsClosedUnderCokernels where
  cokernels_le := by
    rintro Z ⟨f, c, hc, hf⟩; rw [isLightSolidProperty_iff]
    have := ihom_nullSeqGenerator_preservesCokernels R f
    have : IsIso (Functor.whiskerLeft (parallelPair f 0) (MonoidalClosed.pre (idSubShift R))) := by
      rw [NatTrans.isIso_iff_isIso_app]; rintro (_ | _) <;> [exact hf.1; exact hf.2]
    exact Limits.isIso_app_coconePt_of_preservesColimit (parallelPair f 0)
      (MonoidalClosed.pre (idSubShift R)) c hc
/-- Stability of `isLightSolidProperty R` under extensions (`0 → X₁ → X₂ → X₃ → 0`). -/
theorem isLightSolidProperty_of_shortExact (R : Type) [CommRing R]
    (S : ShortComplex (LightCondMod.{0} R)) (hS : S.ShortExact)
    (h₁ : isLightSolidProperty R S.X₁) (h₃ : isLightSolidProperty R S.X₃) :
    isLightSolidProperty R S.X₂ := by
  rw [isLightSolidProperty_iff] at h₁ h₃ ⊢; have := internallyProjective_nullSeqGenerator R
  have hSG := lightCondIhom_exact_of_internallyProjective
    (nullSeqGenerator R) S hS
  let α := MonoidalClosed.pre (idSubShift R)
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃
    { τ₁ := α.app S.X₁, τ₂ := α.app S.X₂, τ₃ := α.app S.X₃,
      comm₁₂ := (α.naturality S.f).symm, comm₂₃ := (α.naturality S.g).symm } hSG hSG
/-- Abelian category structure on `SolidLightMod R`. -/
scoped instance instAbelianSolidLightMod (R : Type) [CommRing R] : Abelian (SolidLightMod R) :=
  inferInstanceAs (Abelian (isLightSolidProperty R).FullSubcategory)
/-- The inclusion `(isLightSolidProperty R).ι` preserves finite limits. -/
theorem preservesFiniteLimits_solidInclusion (R : Type) [CommRing R] :
    PreservesFiniteLimits (isLightSolidProperty R).ι :=
  let _ : PreservesLimitsOfSize.{0, 0} (isLightSolidProperty R).ι :=
    Adjunction.rightAdjoint_preservesLimits (lightSolidificationAdj R)
  inferInstance
/-- The inclusion `(isLightSolidProperty R).ι` preserves finite colimits. -/
theorem preservesFiniteColimits_solidInclusion (R : Type) [CommRing R] :
    PreservesFiniteColimits (isLightSolidProperty R).ι :=
  let _ := HasBinaryBiproducts.of_hasBinaryProducts (C := SolidLightMod R)
  let _ : (isLightSolidProperty R).ι.PreservesZeroMorphisms := ⟨fun {_ _} ↦ rfl⟩
  let _ := fun {X Y : SolidLightMod R} (f : X ⟶ Y) ↦
    ObjectProperty.preservesCokernels_ι (isLightSolidProperty R) f
  Functor.preservesFiniteColimits_of_preservesCokernels (isLightSolidProperty R).ι
scoped instance instIsClosedUnderFilteredLightSolid (R : Type) [CommRing R] :
    (isLightSolidProperty R).IsClosedUnderCardinalFilteredColimits Cardinal.aleph0.{0} := by
  have := isLocallyPresentable_lightCondMod R; have := lightSolidMorphisms_isSmall R
  simpa [lightSolidMorphisms_isLocal_eq R] using (smallOrthogonalityClass_reflective
    (lightSolidMorphisms R) Cardinal.aleph0.{0} (lightSolidMorphisms_isFinitelyPresentable R)).2.1
private lemma hasColimitsOfSize_lightCondMod (R : Type) [CommRing R] :
    HasColimitsOfSize.{0, 0} (LightCondMod.{0} R) :=
  have := isLocallyFinitelyPresentable_lightCondMod R
  have := isLocallyPresentable_lightCondMod R
  have : HasLimitsOfSize.{0, 0} (LightCondMod.{0} R) := hasLimitsOfSize_of_isLocallyPresentable _
  hasColimitsOfSize_of_isCardinalAccessibleCategory_of_hasLimitsOfSize _ Cardinal.aleph0.{0}
private noncomputable def lightCondColimitCocone {R : Type} [CommRing R] {J : Type}
    [SmallCategory J] (F : J ⥤ LightCondMod.{0} R) : ColimitCocone F :=
  let _ := (hasColimitsOfSize_lightCondMod R).has_colimits_of_shape J; getColimitCocone F
private abbrev discCocone {R : Type} [CommRing R] {α : Type}
    {F : Discrete α ⥤ LightCondMod.{0} R} (pt : LightCondMod.{0} R)
    (f : ∀ a : α, F.obj ⟨a⟩ ⟶ pt) : Cocone F :=
  ⟨pt, { app := fun ⟨a⟩ ↦ f a, naturality := by rintro ⟨_⟩ ⟨_⟩ ⟨⟨⟨_⟩⟩⟩; simp }⟩
private lemma isClosedUnderFiniteCoproducts_lightSolid (R : Type) [CommRing R]
    (β : Type) [Finite β] : (isLightSolidProperty R).IsClosedUnderColimitsOfShape (Discrete β) :=
  have := preservesFiniteColimits_solidInclusion R
  have : HasFiniteCoproducts (SolidLightMod R) := inferInstance
  ObjectProperty.isClosedUnderColimitsOfShape_of_preservesColimitsOfShape_ι _ _
scoped instance instIsClosedUnderCoproductsLightSolid (R : Type) [CommRing R] (α : Type) :
    (isLightSolidProperty R).IsClosedUnderColimitsOfShape (Discrete α) :=
  { colimitsOfShape_le := by
      rintro Z ⟨p⟩; let f : α → LightCondMod.{0} R := fun a ↦ p.diag.obj ⟨a⟩
      obtain ⟨cAll, hcAll⟩ := lightCondColimitCocone (Discrete.functor f)
      let ccS (S : Finset (Discrete α)) :=
        lightCondColimitCocone (Discrete.functor fun x : S ↦ f x.1.as)
      have hFin (S : Finset (Discrete α)) : isLightSolidProperty R (ccS S).cocone.pt :=
        let _ := isClosedUnderFiniteCoproducts_lightSolid R S
        (isLightSolidProperty R).prop_of_isColimit (ccS S).isColimit fun ⟨x⟩ ↦ p.prop_diag_obj x.1
      let D : Finset (Discrete α) ⥤ LightCondMod.{0} R :=
        { obj := fun S ↦ (ccS S).cocone.pt
          map := fun {S T} h ↦ (ccS S).isColimit.desc
            (discCocone _ fun x ↦ (ccS T).cocone.ι.app ⟨⟨x.1, leOfHom h x.2⟩⟩)
          map_id _ := (ccS _).isColimit.hom_ext fun _ ↦ by
            rw [(ccS _).isColimit.fac, Category.comp_id]
          map_comp := fun {S T U} _ _ ↦ (ccS S).isColimit.hom_ext fun ⟨x⟩ ↦ by
            dsimp; rw [(ccS S).isColimit.fac_assoc, (ccS T).isColimit.fac, (ccS S).isColimit.fac] }
      let c : Cocone D := ⟨cAll.pt,
        { app := fun S ↦ (ccS S).isColimit.desc (discCocone cAll.pt fun x ↦ cAll.ι.app ⟨x.1.as⟩)
          naturality := fun S T _ ↦ (ccS S).isColimit.hom_ext fun ⟨x⟩ ↦ by
            dsimp [D]; rw [(ccS S).isColimit.fac_assoc, (ccS T).isColimit.fac,
              Category.comp_id, (ccS S).isColimit.fac] }⟩
      let sing (a : α) : f a ⟶ D.obj {Discrete.mk a} :=
        (ccS {Discrete.mk a}).cocone.ι.app ⟨⟨Discrete.mk a, Finset.mem_singleton_self _⟩⟩
      have hc : IsColimit c :=
        { desc := fun s ↦ hcAll.desc (discCocone s.pt fun a ↦ sing a ≫ s.ι.app {Discrete.mk a})
          fac := fun s S ↦ (ccS S).isColimit.hom_ext fun ⟨⟨⟨a⟩, ha⟩⟩ ↦ by
            have hw := congrArg (sing a ≫ ·) (s.w (homOfLE (Finset.singleton_subset_iff.2 ha)))
            rw [← Category.assoc] at hw
            have hfac : sing a ≫ D.map (homOfLE (Finset.singleton_subset_iff.2 ha)) =
                (ccS S).cocone.ι.app ⟨⟨Discrete.mk a, ha⟩⟩ :=
              (ccS {Discrete.mk a}).isColimit.fac _ _
            rw [hfac] at hw; dsimp [c]; rw [(ccS S).isColimit.fac_assoc, hcAll.fac]; exact hw.symm
          uniq := fun s m hm ↦ hcAll.hom_ext fun ⟨a⟩ ↦ by
            have h1 := congrArg (sing a ≫ ·) (hm {Discrete.mk a}); rw [← Category.assoc] at h1
            have hfac : sing a ≫ c.ι.app {Discrete.mk a} = cAll.ι.app ⟨a⟩ :=
              (ccS {Discrete.mk a}).isColimit.fac _ _
            rw [hfac] at h1; rw [hcAll.fac]; exact h1 }
      have _ : IsCardinalFiltered (Finset (Discrete α)) Cardinal.aleph0.{0} :=
        (isCardinalFiltered_aleph0_iff _).mpr inferInstance
      have _ : (isLightSolidProperty R).IsClosedUnderColimitsOfShape (Finset (Discrete α)) :=
        ObjectProperty.IsClosedUnderCardinalFilteredColimits.isCardinalClosedUnderColimitsOfShape
          (isLightSolidProperty R) Cardinal.aleph0.{0} (Finset (Discrete α))
      have hp' : IsColimit (discCocone (F := Discrete.functor f) Z fun a ↦ p.ι.app ⟨a⟩) :=
        { desc := fun s ↦ p.isColimit.desc (discCocone s.pt fun a ↦ s.ι.app ⟨a⟩)
          fac := fun s ⟨a⟩ ↦ p.isColimit.fac _ ⟨a⟩
          uniq := fun s m hm ↦
            p.isColimit.uniq (discCocone s.pt fun a ↦ s.ι.app ⟨a⟩) m fun ⟨a⟩ ↦ hm ⟨a⟩ }
      exact (isLightSolidProperty R).prop_of_iso (hcAll.coconePointUniqueUpToIso hp')
        ((isLightSolidProperty R).prop_of_isColimit (F := D) (c := c) hc hFin) }
scoped instance instIsClosedUnderColimitsOfShapeLightSolid (R : Type) [CommRing R]
    (J : Type) [SmallCategory J] : (isLightSolidProperty R).IsClosedUnderColimitsOfShape J :=
  { colimitsOfShape_le := by
      rintro Z ⟨p⟩
      let gA := fun e : Σ j₁ j₂ : J, (j₁ ⟶ j₂) ↦ p.diag.obj e.1; let gB := fun j : J ↦ p.diag.obj j
      obtain ⟨cA, hcA⟩ := lightCondColimitCocone (Discrete.functor gA)
      obtain ⟨cB, hcB⟩ := lightCondColimitCocone (Discrete.functor gB)
      let cu := discCocone (F := Discrete.functor gA) cB.pt
        fun e ↦ p.diag.map e.2.2 ≫ cB.ι.app ⟨e.2.1⟩
      let cv := discCocone (F := Discrete.functor gA) cB.pt fun e ↦ cB.ι.app ⟨e.1⟩
      let cπ := discCocone (F := Discrete.functor gB) Z fun j ↦ p.ι.app j
      let u := hcA.desc cu; let v := hcA.desc cv; let π := hcB.desc cπ
      have hu (e) : cA.ι.app ⟨e⟩ ≫ u = p.diag.map e.2.2 ≫ cB.ι.app ⟨e.2.1⟩ := hcA.fac cu ⟨e⟩
      have hv (e) : cA.ι.app ⟨e⟩ ≫ v = cB.ι.app ⟨e.1⟩ := hcA.fac cv ⟨e⟩
      have hπ (j) : cB.ι.app ⟨j⟩ ≫ π = p.ι.app j := hcB.fac cπ ⟨j⟩
      have hw : (u - v) ≫ π = 0 := by
        rw [Preadditive.sub_comp, sub_eq_zero]; apply hcA.hom_ext; rintro ⟨e⟩
        rw [← Category.assoc, ← Category.assoc, hu, hv, Category.assoc, hπ, hπ]; simp
      let cT (T : LightCondMod.{0} R) (k : cB.pt ⟶ T) (hk : (u - v) ≫ k = 0) : Cocone p.diag :=
        ⟨T, { app := fun j ↦ cB.ι.app ⟨j⟩ ≫ k
              naturality := fun j₁ j₂ f ↦ by
                dsimp; rw [Category.comp_id]
                have h0 := congrArg (cA.ι.app ⟨⟨j₁, j₂, f⟩⟩ ≫ ·)
                  (sub_eq_zero.mp ((Preadditive.sub_comp u v k).symm.trans hk))
                rw [← Category.assoc, ← Category.assoc, hu, hv, Category.assoc] at h0; exact h0 }⟩
      have hc : IsColimit (CokernelCofork.ofπ π hw) :=
        CokernelCofork.IsColimit.ofπ π hw (fun {T} k hk ↦ p.isColimit.desc (cT T k hk))
          (fun k _ ↦ hcB.hom_ext fun ⟨j⟩ ↦ by rw [← Category.assoc, hπ, p.isColimit.fac])
          (fun {T} k hk m hm ↦ p.isColimit.uniq (cT T k hk) m fun j ↦ by
            have h1 := congrArg (cB.ι.app ⟨j⟩ ≫ ·) hm; rw [← Category.assoc, hπ] at h1; exact h1)
      exact (instIsClosedUnderCokernelsLightSolid R).cokernels_le Z ⟨u - v, CokernelCofork.ofπ π hw,
        hc, (isLightSolidProperty R).prop_of_isColimit (c := cA) hcA fun ⟨e⟩ ↦ p.prop_diag_obj e.1,
        (isLightSolidProperty R).prop_of_isColimit (c := cB) hcB fun ⟨j⟩ ↦ p.prop_diag_obj j⟩ }
/-- The inclusion `(isLightSolidProperty R).ι` preserves all `0`-small colimits. -/
theorem preservesColimits_solidInclusion (R : Type) [CommRing R] :
    PreservesColimitsOfSize.{0, 0} (isLightSolidProperty R).ι := by
  refine ⟨fun {J} _ ↦ ⟨fun {F} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩
  obtain ⟨c0, hc0⟩ := lightCondColimitCocone (F ⋙ (isLightSolidProperty R).ι)
  have hP : isLightSolidProperty R c0.pt :=
    (isLightSolidProperty R).prop_of_isColimit hc0 fun j ↦ (F.obj j).property
  let c' : Cocone F := ⟨⟨c0.pt, hP⟩,
    { app := fun j ↦ ObjectProperty.homMk (c0.ι.app j)
      naturality := fun _ _ f ↦ ObjectProperty.hom_ext _ (c0.ι.naturality f) }⟩
  have hc' : IsColimit c' :=
    { desc := fun s ↦ ObjectProperty.homMk (hc0.desc ((isLightSolidProperty R).ι.mapCocone s))
      fac := fun s j ↦ ObjectProperty.hom_ext _ (hc0.fac _ j)
      uniq := fun s m hm ↦ ObjectProperty.hom_ext _ <|
        hc0.uniq ((isLightSolidProperty R).ι.mapCocone s) m.hom fun j ↦ congrArg (·.hom) (hm j) }
  exact ⟨IsColimit.ofIsoColimit hc0
    ((Cocone.functoriality F (isLightSolidProperty R).ι).mapIso (hc'.uniqueUpToIso hc))⟩
/-- Light solidification `lightSolidification R` preserves finite colimits. -/
theorem preservesFiniteColimits_lightSolidification (R : Type) [CommRing R] :
    PreservesFiniteColimits (lightSolidification R) :=
  let _ := Adjunction.leftAdjoint_preservesColimits (lightSolidificationAdj R); inferInstance

/-- **Headline Theorem 3 (Exact Abelian Subcategory & Internal-Hom Closure)**:
1. `SolidLightMod R` is abelian with exact inclusion `(isLightSolidProperty R).ι` preserving all
   `0`-small colimits and finite limits.
2. `lightSolidification R` preserves finite colimits.
3. `isLightSolidProperty R` is closed under small limits, small colimits, finite limits, cokernels,
   retracts, extensions, and internal homs `(ihom B).obj M`. -/
theorem solidModule_exactAbelian_internalHomClosed (R : Type) [CommRing R] :
    Nonempty (Abelian (SolidLightMod R)) ∧
      PreservesFiniteLimits (isLightSolidProperty R).ι ∧
      PreservesFiniteColimits (isLightSolidProperty R).ι ∧
      PreservesColimitsOfSize.{0, 0} (isLightSolidProperty R).ι ∧
      PreservesFiniteColimits (lightSolidification R) ∧
      (∀ (J : Type) [SmallCategory J], (isLightSolidProperty R).IsClosedUnderLimitsOfShape J) ∧
      (∀ (J : Type) [SmallCategory J], (isLightSolidProperty R).IsClosedUnderColimitsOfShape J) ∧
      (isLightSolidProperty R).IsClosedUnderFiniteLimits ∧
      (isLightSolidProperty R).IsClosedUnderCokernels ∧
      (isLightSolidProperty R).IsStableUnderRetracts ∧
      (∀ S : ShortComplex (LightCondMod.{0} R), S.ShortExact →
        isLightSolidProperty R S.X₁ → isLightSolidProperty R S.X₃ →
        isLightSolidProperty R S.X₂) ∧
      (∀ (M B : LightCondMod.{0} R), isLightSolidProperty R M →
        isLightSolidProperty R ((ihom B).obj M)) :=
  ⟨⟨inferInstance⟩, preservesFiniteLimits_solidInclusion R,
   preservesFiniteColimits_solidInclusion R, preservesColimits_solidInclusion R,
   preservesFiniteColimits_lightSolidification R, fun _ _ ↦ inferInstance,
   fun _ _ ↦ inferInstance, inferInstance, inferInstance, inferInstance,
   isLightSolidProperty_of_shortExact R, fun _ B hM ↦ isLightSolidProperty_exponentialIdeal R hM B⟩

/-! ### Non-Degeneracy & Separation Witnesses -/

private lemma lightTensorRight_additive {R : Type} [CommRing R] (B : LightCondMod.{0} R) :
    (tensorRight B).Additive :=
  have := lightTensorLeft_additive B
  Functor.additive_of_iso (BraidedCategory.tensorLeftIsoTensorRight B)
private lemma whiskerRight_zero {R : Type} [CommRing R] {X Y : LightCondMod.{0} R}
    (B : LightCondMod.{0} R) : (0 : X ⟶ Y) ▷ B = 0 :=
  let _ := lightTensorRight_additive B; (tensorRight B).map_zero _ _
private lemma whiskerRight_sub {R : Type} [CommRing R] {X Y : LightCondMod.{0} R}
    (f g : X ⟶ Y) (B : LightCondMod.{0} R) : (f - g) ▷ B = f ▷ B - g ▷ B :=
  let _ := lightTensorRight_additive B; (tensorRight B).map_sub
private lemma whiskerRight_add {R : Type} [CommRing R] {X Y : LightCondMod.{0} R}
    (f g : X ⟶ Y) (B : LightCondMod.{0} R) : (f + g) ▷ B = f ▷ B + g ▷ B :=
  let _ := lightTensorRight_additive B; (tensorRight B).map_add
private def prodMapLeft {A' A : LightProfinite.{0}} (π : A' ⟶ A) (B : LightProfinite.{0}) :
    LightProfinite.of (A' × B) ⟶ LightProfinite.of (A × B) :=
  ConcreteCategory.ofHom ⟨fun p ↦ (π p.1, p.2),
    ((ConcreteCategory.hom π).continuous.comp continuous_fst).prodMk continuous_snd⟩
private def lightProfiniteProdIsoTensor (A B : LightProfinite.{0}) :
    LightProfinite.of (A × B) ≅ A ⊗ B where
  hom := CartesianMonoidalCategory.lift (ConcreteCategory.ofHom ⟨Prod.fst, continuous_fst⟩)
    (ConcreteCategory.ofHom ⟨Prod.snd, continuous_snd⟩)
  inv := ConcreteCategory.ofHom
    ⟨fun p ↦ (CartesianMonoidalCategory.fst A B p, CartesianMonoidalCategory.snd A B p),
      (ConcreteCategory.hom (CartesianMonoidalCategory.fst A B)).continuous.prodMk
        (ConcreteCategory.hom (CartesianMonoidalCategory.snd A B)).continuous⟩
  hom_inv_id := by
    ext x
    · change (CartesianMonoidalCategory.lift (ConcreteCategory.ofHom ⟨Prod.fst, continuous_fst⟩)
        (ConcreteCategory.ofHom ⟨Prod.snd, continuous_snd⟩) ≫
          CartesianMonoidalCategory.fst A B) x = x.1
      rw [CartesianMonoidalCategory.lift_fst]; rfl
    · change (CartesianMonoidalCategory.lift (ConcreteCategory.ofHom ⟨Prod.fst, continuous_fst⟩)
        (ConcreteCategory.ofHom ⟨Prod.snd, continuous_snd⟩) ≫
          CartesianMonoidalCategory.snd A B) x = x.2
      rw [CartesianMonoidalCategory.lift_snd]; rfl
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]; rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]; rfl
private lemma lightProfiniteProdIsoTensor_natural {A' A : LightProfinite.{0}} (π : A' ⟶ A)
    (B : LightProfinite.{0}) : (lightProfiniteProdIsoTensor A' B).hom ≫ (π ▷ B) =
      prodMapLeft π B ≫ (lightProfiniteProdIsoTensor A B).hom := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]; ext _; rfl
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]; ext _; rfl
private def freeProdTensorIso (R : Type) [CommRing R] (A B : LightProfinite.{0}) :
    (LightCondensed.free R).obj A.toCondensed ⊗ (LightCondensed.free R).obj B.toCondensed ≅
      (LightCondensed.free R).obj (LightProfinite.of (A × B)).toCondensed :=
  freeLightCondModTensorIso R A B ≪≫ (LightCondensed.free R).mapIso
    (lightProfiniteToLightCondSet.mapIso (lightProfiniteProdIsoTensor A B).symm)
private def freeProdHomEquiv {R : Type} [CommRing R] (A B : LightProfinite.{0})
    (M : LightCondMod.{0} R) :
    ((LightCondensed.free R).obj A.toCondensed ⊗ (LightCondensed.free R).obj B.toCondensed ⟶ M) ≃+
      M.obj.obj ⟨LightProfinite.of (A × B)⟩ where
  toFun f := freeLightCondModHomEquiv R _ M ((freeProdTensorIso R A B).inv ≫ f)
  invFun s := (freeProdTensorIso R A B).hom ≫ (freeLightCondModHomEquiv R _ M).symm s
  left_inv _ := by
    dsimp only; rw [AddEquiv.symm_apply_apply, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  right_inv _ := by
    dsimp only; rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp, AddEquiv.apply_symm_apply]
  map_add' _ _ := by rw [Preadditive.comp_add, map_add]
private lemma freeProdHomEquiv_precomp {R : Type} [CommRing R] {A' A : LightProfinite.{0}}
    (π : A' ⟶ A) (B : LightProfinite.{0}) (M : LightCondMod.{0} R)
    (f : (LightCondensed.free R).obj A.toCondensed ⊗
      (LightCondensed.free R).obj B.toCondensed ⟶ M) :
    freeProdHomEquiv A' B M (((LightCondensed.free R).map (lightProfiniteToLightCondSet.map π) ▷
        (LightCondensed.free R).obj B.toCondensed) ≫ f) =
      M.obj.map (prodMapLeft π B).op (freeProdHomEquiv A B M f) := by
  dsimp [freeProdHomEquiv]; have hnat := freeLightCondModTensorIso_natural R π (𝟙 B)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, tensorHom_id] at hnat
  have h1 : (freeLightCondModTensorIso R A' B).inv ≫ ((LightCondensed.free R).map
      (lightProfiniteToLightCondSet.map π) ▷ (LightCondensed.free R).obj B.toCondensed) =
      (LightCondensed.free R).map (lightProfiniteToLightCondSet.map (π ▷ B)) ≫
        (freeLightCondModTensorIso R A B).inv := by
    rw [Iso.inv_comp_eq]; change _ = (freeLightCondModTensorIso R A' B).hom ≫ _ ≫ _
    rw [← Category.assoc]; erw [← hnat]; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hP := congrArg (fun u ↦ (LightCondensed.free R).map (lightProfiniteToLightCondSet.map u))
    (lightProfiniteProdIsoTensor_natural π B)
  simp only [CategoryTheory.Functor.map_comp] at hP
  have hIso : (freeProdTensorIso R A' B).inv ≫ ((LightCondensed.free R).map
      (lightProfiniteToLightCondSet.map π) ▷ (LightCondensed.free R).obj B.toCondensed) =
      (LightCondensed.free R).map (lightProfiniteToLightCondSet.map (prodMapLeft π B)) ≫
        (freeProdTensorIso R A B).inv := by
    dsimp [freeProdTensorIso]; rw [Category.assoc, h1, ← Category.assoc, hP, Category.assoc]
  rw [← Category.assoc, hIso, Category.assoc, freeLightCondModHomEquiv_precomp]
private def nullSeqProdHomEquiv {R : Type} [CommRing R] (S : LightProfinite.{0})
    (M : LightCondMod.{0} R) :
    (nullSeqGenerator R ⊗ (LightCondensed.free R).obj S.toCondensed ⟶ M) ≃
      { s : M.obj.obj ⟨LightProfinite.of (OnePoint ℕ × S)⟩ //
        M.obj.map (prodMapLeft nullSeqPointInftyMap S).op s = 0 } where
  toFun f := ⟨freeProdHomEquiv (ℕ∪{∞}) S M
      ((nullSeqRetractProj R ▷ (LightCondensed.free R).obj S.toCondensed) ≫ f), by
    rw [← freeProdHomEquiv_precomp nullSeqPointInftyMap S M, ← Category.assoc, ← comp_whiskerRight,
      ← nullSeqInftySection_eq_free, inftySection_comp_nullSeqRetractProj, whiskerRight_zero,
      zero_comp, map_zero]⟩
  invFun s := (nullSeqIncl R ▷ (LightCondensed.free R).obj S.toCondensed) ≫
    (freeProdHomEquiv (ℕ∪{∞}) S M).symm s.1
  left_inv f := by
    dsimp only; rw [AddEquiv.symm_apply_apply, ← Category.assoc, ← comp_whiskerRight,
      incl_comp_nullSeqRetractProj, id_whiskerRight, Category.id_comp]
  right_inv s := by
    apply Subtype.ext; dsimp only; let g := (freeProdHomEquiv (ℕ∪{∞}) S M).symm s.1
    change freeProdHomEquiv (ℕ∪{∞}) S M ((nullSeqRetractProj R ▷ _) ≫ (nullSeqIncl R ▷ _) ≫ g) = s.1
    rw [← Category.assoc, ← comp_whiskerRight, nullSeqRetractProj_comp_incl, whiskerRight_sub,
      id_whiskerRight, Preadditive.sub_comp, Category.id_comp, map_sub, comp_whiskerRight,
      Category.assoc]
    have h0 : (nullSeqInftySection R ▷ (LightCondensed.free R).obj S.toCondensed) ≫ g = 0 := by
      apply (freeProdHomEquiv (LightProfinite.of PUnit) S M).injective
      rw [map_zero, nullSeqInftySection_eq_free, freeProdHomEquiv_precomp]
      dsimp only [g]; rw [AddEquiv.apply_symm_apply]; exact s.2
    rw [h0, comp_zero, map_zero, sub_zero]; exact AddEquiv.apply_symm_apply _ s.1
private lemma nullSeqProdHomEquiv_endo {R : Type} [CommRing R] (S : LightProfinite.{0})
    (M : LightCondMod.{0} R) (m : ℕ∪{∞} ⟶ ℕ∪{∞})
    (hm : nullSeqPointInftyMap ≫ m = nullSeqPointInftyMap)
    (f : nullSeqGenerator R ⊗ (LightCondensed.free R).obj S.toCondensed ⟶ M) :
    (nullSeqProdHomEquiv S M ((nullSeqEndo R m ▷
        (LightCondensed.free R).obj S.toCondensed) ≫ f)).1 =
      M.obj.map (prodMapLeft m S).op (nullSeqProdHomEquiv S M f).1 := by
  dsimp [nullSeqProdHomEquiv]
  rw [← Category.assoc, ← comp_whiskerRight, nullSeqRetractProj_comp_endo m hm, comp_whiskerRight,
    Category.assoc, freeProdHomEquiv_precomp]
private lemma isLightSolid_tensor_free_bijective {R : Type} [CommRing R] {M : LightCondMod.{0} R}
    (hM : isLightSolidProperty R M) (S : LightProfinite.{0}) : Function.Bijective
      (fun g : nullSeqGenerator R ⊗ (LightCondensed.free R).obj S.toCondensed ⟶ M ↦
        (idSubShift R ▷ (LightCondensed.free R).obj S.toCondensed) ≫ g) := by
  let e := equivSmallModel.{0} LightProfinite.{0}
  have hloc := ((lightSolidMorphisms_isLocal_eq R).symm ▸ hM) _
    (lightSolidMorphisms.mk (e.functor.obj S))
  let isoTen := whiskerLeftIso (nullSeqGenerator R)
    ((LightCondensed.free R).mapIso (lightProfiniteToLightCondSet.mapIso (e.unitIso.app S)))
  have hcomm : (fun g : nullSeqGenerator R ⊗ (LightCondensed.free R).obj S.toCondensed ⟶ M ↦
      (idSubShift R ▷ (LightCondensed.free R).obj S.toCondensed) ≫ g) =
      (Iso.homFromEquiv isoTen).symm ∘ (fun g' ↦ (idSubShift R ▷ _) ≫ g') ∘
        Iso.homFromEquiv isoTen := funext fun g ↦ by simp [isoTen, whisker_exchange_assoc]
  rw [hcomm]; exact (Iso.homFromEquiv isoTen).symm.bijective.comp
    (hloc.comp (Iso.homFromEquiv isoTen).bijective)
private lemma locallyConstant_vanish_tail {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    (S : LightProfinite.{0}) (f : LocallyConstant (OnePoint ℕ × S) M)
    (hinf : ∀ s : S, f (∞, s) = 0) : ∃ N : ℕ, ∀ n ≥ N, ∀ s : S, f ((n : OnePoint ℕ), s) = 0 := by
  have hsub : ({(∞ : OnePoint ℕ)} : Set (OnePoint ℕ)) ×ˢ (Set.univ : Set S) ⊆ f ⁻¹' {0} := by
    rintro ⟨x, s⟩ ⟨hx, _⟩; rw [Set.mem_singleton_iff] at hx; subst hx; exact hinf s
  obtain ⟨u, _, huOpen, _, hinfMem, hvUniv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (f.isLocallyConstant.isOpen_fiber 0) hsub
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (tendsto_coe_onePoint_infty (huOpen.mem_nhds (hinfMem rfl)))
  exact ⟨N, fun n hn s ↦ Set.mem_singleton_iff.mp (huv ⟨hN n hn, hvUniv (Set.mem_univ s)⟩)⟩
private lemma locallyConstant_finset_sum_apply {X A : Type*} [TopologicalSpace X]
    [AddCommMonoid A] (s : Finset ℕ) (f : ℕ → LocallyConstant X A) (x : X) :
    (∑ k ∈ s, f k) x = ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl | @insert a s ha ih => simp [Finset.sum_insert ha, LocallyConstant.coe_add, ih]
private lemma nullSeqShiftMap_iterate_coe (k n : ℕ) :
    nullSeqShiftMap^[k] (n : OnePoint ℕ) = ((n + k : ℕ) : OnePoint ℕ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, show nullSeqShiftMap (n : OnePoint ℕ) =
      ((n + 1 : ℕ) : OnePoint ℕ) from rfl, ih (n + 1)]; congr 1; omega
private lemma nullSeqShiftMap_iterate_infty (k : ℕ) : nullSeqShiftMap^[k] (∞ : OnePoint ℕ) = ∞ := by
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Every discrete light condensed module `(LightCondMod.LocallyConstant.functor R).obj M`
is light solid. -/
theorem discreteMod_isLightSolid (R : Type) [CommRing R] (M : ModuleCat.{0} R) :
    isLightSolidProperty R ((LightCondMod.LocallyConstant.functor R).obj M) := by
  let D := (LightCondMod.LocallyConstant.functor R).obj M
  rw [← lightSolidMorphisms_isLocal_eq R, MorphismProperty.isLocal_iff]
  rintro X Y φ ⟨S'⟩; let S := (equivSmallModel.{0} LightProfinite.{0}).inverse.obj S'
  let F := (LightCondensed.free R).obj S.toCondensed; let e := nullSeqProdHomEquiv S D
  let toLC (g : nullSeqGenerator R ⊗ F ⟶ D) : LocallyConstant (OnePoint ℕ × S) M := (e g).1
  have hinf_iff : ∀ f : LocallyConstant (OnePoint ℕ × S) M,
      (D.obj.map (prodMapLeft nullSeqPointInftyMap S).op f = 0) ↔ ∀ s : S, f (∞, s) = 0 :=
    fun f ↦ ⟨fun h s ↦ congrArg (fun k : LocallyConstant _ M ↦ k (PUnit.unit, s)) h,
      fun h ↦ LocallyConstant.ext fun p ↦ h p.2⟩
  have hact : ∀ g p, toLC ((idSubShift R ▷ F) ≫ g) p =
      toLC g p - toLC g (nullSeqShiftMap p.1, p.2) := fun g p ↦ by
    have hsub : (e ((idSubShift R ▷ F) ≫ g)).1 =
        (e g).1 - D.obj.map (prodMapLeft nullSeqShiftMap S).op (e g).1 := by
      dsimp [idSubShift, e, nullSeqProdHomEquiv]
      rw [whiskerRight_sub, id_whiskerRight, Preadditive.sub_comp, Category.id_comp,
        Preadditive.comp_sub, map_sub]; congr 1
      exact nullSeqProdHomEquiv_endo S D nullSeqShiftMap (by ext _; rfl) g
    exact congrArg (fun k : LocallyConstant (OnePoint ℕ × S) M ↦ k p) hsub
  refine ⟨fun g₁ g₂ hg ↦ e.injective <| Subtype.ext <| LocallyConstant.ext fun p ↦ ?_, fun f ↦ ?_⟩
  · have hdiff : ∀ q, toLC g₁ q - toLC g₂ q =
        toLC g₁ (nullSeqShiftMap q.1, q.2) - toLC g₂ (nullSeqShiftMap q.1, q.2) := fun q ↦ by
      have hq := congrArg (fun k : { k : LocallyConstant _ M // _ } ↦ (k.1 : LocallyConstant _ M) q)
        (congrArg e hg)
      change toLC _ q = toLC _ q at hq; rw [hact g₁ q, hact g₂ q] at hq
      exact sub_eq_sub_iff_sub_eq_sub.mp hq
    rcases p with ⟨x, s⟩; induction x using OnePoint.rec with
    | infty => exact ((hinf_iff _).mp (e g₁).2 s).trans ((hinf_iff _).mp (e g₂).2 s).symm
    | coe n =>
      obtain ⟨N₁, hN₁⟩ := locallyConstant_vanish_tail M S (toLC g₁) ((hinf_iff _).mp (e g₁).2)
      obtain ⟨N₂, hN₂⟩ := locallyConstant_vanish_tail M S (toLC g₂) ((hinf_iff _).mp (e g₂).2)
      have hind (k : ℕ) : toLC g₁ (((n + k : ℕ) : OnePoint ℕ), s) -
          toLC g₂ (((n + k : ℕ) : OnePoint ℕ), s) =
          toLC g₁ ((n : OnePoint ℕ), s) - toLC g₂ ((n : OnePoint ℕ), s) := by
        induction k with | zero => rfl | succ k ih =>
          rw [← ih, ← Nat.add_assoc]; exact (hdiff (((n + k : ℕ) : OnePoint ℕ), s)).symm
      have h0 := hind (max N₁ N₂)
      rw [hN₁ _ (le_trans (le_max_left _ _) (Nat.le_add_left _ _)) s,
        hN₂ _ (le_trans (le_max_right _ _) (Nat.le_add_left _ _)) s, sub_zero] at h0
      exact sub_eq_zero.mp h0.symm
  · obtain ⟨N, hN⟩ := locallyConstant_vanish_tail M S (toLC f) ((hinf_iff _).mp (e f).2)
    let shiftK (k : ℕ) : C(OnePoint ℕ × S, OnePoint ℕ × S) :=
      ⟨fun p ↦ (nullSeqShiftMap^[k] p.1, p.2),
        ((ConcreteCategory.hom nullSeqShiftMap).continuous.iterate k).comp continuous_fst |>.prodMk
          continuous_snd⟩
    let gLC : LocallyConstant (OnePoint ℕ × S) M := ∑ k ∈ Finset.range N, (toLC f).comap (shiftK k)
    have hginf : ∀ s : S, gLC (∞, s) = 0 := fun s ↦ by
      rw [locallyConstant_finset_sum_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      change (toLC f) (nullSeqShiftMap^[k] (∞ : OnePoint ℕ), s) = 0
      rw [nullSeqShiftMap_iterate_infty, (hinf_iff _).mp (e f).2 s]
    let g := e.symm ⟨gLC, (hinf_iff _).mpr hginf⟩
    refine ⟨g, e.injective <| Subtype.ext <| LocallyConstant.ext fun ⟨x, s⟩ ↦ ?_⟩
    change toLC ((idSubShift R ▷ _) ≫ g) (x, s) = toLC f (x, s)
    rw [hact, show toLC g = gLC from congrArg Subtype.val (e.apply_symm_apply _)]
    induction x using OnePoint.rec with
    | infty =>
      change gLC (∞, s) - gLC (nullSeqShiftMap ∞, s) = toLC f (∞, s)
      rw [nullSeqShiftMap_apply_infty, hginf s, sub_self, (hinf_iff _).mp (e f).2 s]
    | coe n =>
      rw [locallyConstant_finset_sum_apply, locallyConstant_finset_sum_apply,
        show nullSeqShiftMap (n : OnePoint ℕ) = ((n + 1 : ℕ) : OnePoint ℕ) from rfl,
        ← Finset.sum_sub_distrib]
      have hterm : ∑ k ∈ Finset.range N, ((toLC f).comap (shiftK k) ((n : OnePoint ℕ), s) -
          (toLC f).comap (shiftK k) (((n + 1 : ℕ) : OnePoint ℕ), s)) =
          ∑ k ∈ Finset.range N, ((toLC f) (((n + k : ℕ) : OnePoint ℕ), s) -
            (toLC f) (((n + (k + 1) : ℕ) : OnePoint ℕ), s)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp [shiftK]; rw [nullSeqShiftMap_iterate_coe, nullSeqShiftMap_iterate_coe,
            show n + 1 + k = n + (k + 1) by omega]
      rw [hterm, Finset.sum_range_sub' (fun k ↦ (toLC f) (((n + k : ℕ) : OnePoint ℕ), s)) N,
        hN (n + N) (Nat.le_add_left N n) s, sub_zero, Nat.add_zero]
/-- Discrete `ℤ` is a non-zero light solid abelian group. -/
theorem discreteIntLight_isLightSolid_and_nonzero :
    isLightSolidProperty ℤ ((LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ ℤ)) ∧
      ¬ IsZero ((LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ ℤ)) := by
  refine ⟨discreteMod_isLightSolid ℤ (ModuleCat.of ℤ ℤ), fun hz ↦ ?_⟩
  let D := (LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ ℤ)
  have hval := congrArg (fun ψ : D ⟶ D ↦ LocallyConstant.toFun (ψ.hom.app ⟨LightProfinite.of PUnit⟩
    (LocallyConstant.const (LightProfinite.of PUnit) (1 : ℤ))) PUnit.unit) (hz.eq_of_src (𝟙 D) 0)
  change (1 : ℤ) = 0 at hval; omega
/-- The light condensed abelian group `ℝ_cond : S ↦ C(S, ℝ)` of continuous real-valued
functions on light profinite sets. -/
@[expose] def realsTopLightCond : LightCondAb where
  obj :=
    { obj := fun S ↦ ModuleCat.of ℤ C(S.unop, ℝ)
      map := fun {_ _} f ↦ ModuleCat.ofHom
        { toFun := fun g ↦ g.comp (ConcreteCategory.hom f.unop)
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }
  property := by
    apply Presheaf.isSheaf_coherent_of_hasPullbacks_of_comp (s := CategoryTheory.forget _)
    exact (Presheaf.isSheaf_of_iso_iff (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ rfl))).mpr (TopCat.of ℝ).toLightCondSet.property
/-- `realsTopLightCond` is non-zero in `LightCondAb`. -/
theorem realsTopLightCond_not_isZero : ¬ IsZero realsTopLightCond := fun hz ↦ by
  have hval := congrArg (fun ψ : realsTopLightCond ⟶ realsTopLightCond ↦
    ContinuousMap.toFun (ψ.hom.app ⟨LightProfinite.of PUnit⟩
      (ContinuousMap.const _ (1 : ℝ))) PUnit.unit) (hz.eq_of_src (𝟙 realsTopLightCond) 0)
  change (1 : ℝ) = 0 at hval; norm_num at hval
private def doubleEvenMap : ℕ∪{∞} ⟶ ℕ∪{∞} := onePointNatHom (2 * ·)
  (Filter.tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n two_pos) Filter.tendsto_id)
private def doubleOddMap : ℕ∪{∞} ⟶ ℕ∪{∞} := onePointNatHom (fun n ↦ 2 * n + 1)
  (Filter.tendsto_atTop_mono (fun n ↦ by dsimp; omega) Filter.tendsto_id)
private def pointZeroMap : LightProfinite.of PUnit ⟶ ℕ∪{∞} :=
  ConcreteCategory.ofHom ⟨fun _ ↦ (0 : ℕ), continuous_const⟩
private lemma idSubShift_comp_doubleEven : idSubShift ℤ ≫ nullSeqEndo ℤ doubleEvenMap =
      (nullSeqEndo ℤ doubleEvenMap + nullSeqEndo ℤ doubleOddMap) ≫ idSubShift ℤ := by
  have hEO : nullSeqEndo ℤ doubleEvenMap ≫ nullSeqShift ℤ = nullSeqEndo ℤ doubleOddMap := by
    rw [nullSeqShift, nullSeqEndo_comp]; congr 1; ext x; induction x using OnePoint.rec <;> rfl
  have hOS : nullSeqEndo ℤ doubleOddMap ≫ nullSeqShift ℤ =
      nullSeqShift ℤ ≫ nullSeqEndo ℤ doubleEvenMap := by
    rw [nullSeqShift, nullSeqEndo_comp, nullSeqEndo_comp]
    congr 1; ext x; induction x using OnePoint.rec <;> rfl
  dsimp [idSubShift]; rw [Preadditive.sub_comp, Category.id_comp, Preadditive.add_comp,
    Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id, Category.comp_id, hEO, hOS]; abel
private noncomputable def posTerm (k : ℕ) : ℝ := 1 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2))
private lemma posTerm_summable : Summable posTerm := by
  refine summable_of_sum_range_le (c := 1) (fun k ↦ by dsimp [posTerm]; positivity) fun n ↦ ?_
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; have h2 : (0 : ℝ) < 2 * (k : ℝ) + 2 := by linarith
    have heq : posTerm k = 1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 2) := by
      dsimp [posTerm]; field_simp; ring
    (by rw [heq]; linarith [one_div_le_one_div_of_le h2 (by push_cast; linarith :
      2 * (k : ℝ) + 2 ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1)] :
      posTerm k ≤ 1 / (2 * (k : ℝ) + 1) - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1))
  rw [Finset.sum_range_sub' (fun k ↦ 1 / (2 * (k : ℝ) + 1)) n] at hsum
  have hpos : (0 : ℝ) ≤ 1 / (2 * (n : ℝ) + 1) := by positivity
  simp only [CharP.cast_eq_zero, mul_zero, zero_add, div_one] at hsum; linarith
private lemma posTerm_eq_invSucc (k : ℕ) :
    posTerm k = 1 / (2 * (k : ℝ) + 1) + 1 / (2 * (k : ℝ) + 2) - 1 / ((k : ℝ) + 1) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; dsimp [posTerm]; field_simp; ring
/-- **Separation Witness**: No non-zero morphism exists from `realsTopLightCond` into any light
solid abelian group, and hence `(lightSolidification ℤ).obj realsTopLightCond` is zero. -/
theorem realsTopLightCond_solidification_eq_zero :
    (∀ M : LightCondAb, isLightSolidProperty ℤ M → ∀ φ : realsTopLightCond ⟶ M, φ = 0) ∧
      IsZero ((lightSolidification ℤ).obj realsTopLightCond) := by
  have hNoHom : ∀ M : LightCondAb, isLightSolidProperty ℤ M →
      ∀ φ : realsTopLightCond ⟶ M, φ = 0 := by
    intro M hM φ; ext ⟨S⟩ a
    let invSuccReal : C(OnePoint ℕ, ℝ) :=
      ⟨fun x ↦ match x with | OnePoint.some n => 1 / ((n : ℝ) + 1) | none => 0,
        (OnePoint.continuous_iff_from_nat _).mpr <| tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)⟩
    let c0 : ℝ := ∑' k : ℕ, posTerm k
    have hc0_pos : 0 < c0 := lt_of_lt_of_le (by dsimp [posTerm]; positivity)
      (posTerm_summable.le_tsum 0 fun _ _ ↦ by dsimp [posTerm]; positivity)
    let tailSum : C(OnePoint ℕ, ℝ) :=
      ⟨fun x ↦ match x with
        | OnePoint.some n => c0 - ∑ i ∈ Finset.range n, posTerm i | none => 0,
        (OnePoint.continuous_iff_from_nat _).mpr <| by
          simpa [sub_self] using (tendsto_const_nhds.sub posTerm_summable.hasSum.tendsto_sum_nat :
            Filter.Tendsto (fun n ↦ c0 - ∑ i ∈ Finset.range n, posTerm i)
              Filter.atTop (𝓝 (c0 - c0)))⟩
    let a' : C(S, ℝ) := a; let f : C(S, ℝ) := (c0⁻¹) • a'
    have hcf : c0 • f = a' := ContinuousMap.ext fun s ↦ by
      change c0 * (c0⁻¹ * a' s) = a' s
      rw [← mul_assoc, mul_inv_cancel₀ hc0_pos.ne', one_mul]
    let uSec : C(OnePoint ℕ × S, ℝ) := ⟨fun p ↦ invSuccReal p.1 * f p.2,
      (invSuccReal.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)⟩
    let tSec : C(OnePoint ℕ × S, ℝ) := ⟨fun p ↦ tailSum p.1 * f p.2,
      (tailSum.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)⟩
    let mapR {A : LightProfinite.{0}} (m : A ⟶ ℕ∪{∞}) :=
      realsTopLightCond.obj.map (prodMapLeft m S).op
    let F := (LightCondensed.free ℤ).obj S.toCondensed
    let eR := nullSeqProdHomEquiv S realsTopLightCond
    let uHom := eR.symm ⟨uSec, ContinuousMap.ext fun p ↦ by
      change invSuccReal ∞ * f p.2 = 0; simp [invSuccReal]⟩
    let tHom := eR.symm ⟨tSec, ContinuousMap.ext fun p ↦ by
      change tailSum ∞ * f p.2 = 0; simp [tailSum]⟩
    have hu : (eR uHom).1 = uSec := congrArg Subtype.val (eR.apply_symm_apply _)
    have ht : (eR tHom).1 = tSec := congrArg Subtype.val (eR.apply_symm_apply _)
    have hEqRel : (idSubShift ℤ ▷ F) ≫ tHom = ((nullSeqEndo ℤ doubleEvenMap ▷ F) ≫ uHom) +
        ((nullSeqEndo ℤ doubleOddMap ▷ F) ≫ uHom) - uHom := by
      apply eR.injective; apply Subtype.ext; apply ContinuousMap.ext; intro p
      let tSec' : realsTopLightCond.obj.obj ⟨LightProfinite.of (ℕ∪{∞} × S)⟩ := tSec
      let uSec' : realsTopLightCond.obj.obj ⟨LightProfinite.of (ℕ∪{∞} × S)⟩ := uSec
      have hLHS_sec : (eR ((idSubShift ℤ ▷ F) ≫ tHom)).1 = tSec' - mapR nullSeqShiftMap tSec' := by
        dsimp [idSubShift, eR, nullSeqProdHomEquiv, nullSeqShift]
        rw [whiskerRight_sub, id_whiskerRight, Preadditive.sub_comp, Category.id_comp,
          Preadditive.comp_sub, map_sub]
        have hsh := nullSeqProdHomEquiv_endo S realsTopLightCond
          nullSeqShiftMap (by ext _; rfl) tHom
        dsimp [eR, nullSeqProdHomEquiv] at hsh ht; rw [hsh, ht]
      have hRHS_sec : (eR (((nullSeqEndo ℤ doubleEvenMap ▷ F) ≫ uHom) +
          ((nullSeqEndo ℤ doubleOddMap ▷ F) ≫ uHom) - uHom)).1 =
          mapR doubleEvenMap uSec' + mapR doubleOddMap uSec' - uSec' := by
        dsimp [eR, nullSeqProdHomEquiv]
        rw [Preadditive.comp_sub, map_sub, Preadditive.comp_add, map_add]
        have hE := nullSeqProdHomEquiv_endo S realsTopLightCond doubleEvenMap (by ext _; rfl) uHom
        have hO := nullSeqProdHomEquiv_endo S realsTopLightCond doubleOddMap (by ext _; rfl) uHom
        dsimp [eR, nullSeqProdHomEquiv] at hE hO hu; rw [hE, hO, hu]
      change ContinuousMap.toFun (eR _).1 p = ContinuousMap.toFun (eR _).1 p
      rw [hLHS_sec, hRHS_sec]; rcases p with ⟨x, s⟩
      induction x using OnePoint.rec with
      | infty =>
        change tailSum ∞ * f s - tailSum ∞ * f s =
          invSuccReal ∞ * f s + invSuccReal ∞ * f s - invSuccReal ∞ * f s
        simp [tailSum, invSuccReal]
      | coe n =>
        have hterm : tailSum (n : OnePoint ℕ) - tailSum ((n + 1 : ℕ) : OnePoint ℕ) = posTerm n := by
          dsimp [tailSum]; rw [Finset.sum_range_succ]; ring
        change tailSum (n : OnePoint ℕ) * f s - tailSum ((n + 1 : ℕ) : OnePoint ℕ) * f s =
          invSuccReal ((2 * n : ℕ) : OnePoint ℕ) * f s +
            invSuccReal ((2 * n + 1 : ℕ) : OnePoint ℕ) * f s - invSuccReal (n : OnePoint ℕ) * f s
        rw [← sub_mul, ← add_mul, ← sub_mul, hterm, posTerm_eq_invSucc n]
        congr 1; dsimp [invSuccReal]; push_cast; ring
    have hbij := isLightSolid_tensor_free_bijective hM S; obtain ⟨g, hg⟩ := hbij.2 (uHom ≫ φ)
    have hDiff : (nullSeqEndo ℤ doubleEvenMap ▷ F) ≫ g - g = tHom ≫ φ := by
      apply hbij.1; change (idSubShift ℤ ▷ F) ≫ ((nullSeqEndo ℤ doubleEvenMap ▷ F) ≫ g - g) =
        (idSubShift ℤ ▷ F) ≫ (tHom ≫ φ)
      rw [Preadditive.comp_sub, show (idSubShift ℤ ▷ F) ≫ ((nullSeqEndo ℤ doubleEvenMap ▷ F) ≫ g) =
          (nullSeqEndo ℤ doubleEvenMap ▷ F) ≫ (uHom ≫ φ) +
            (nullSeqEndo ℤ doubleOddMap ▷ F) ≫ (uHom ≫ φ) from by
          rw [← Category.assoc, ← comp_whiskerRight, idSubShift_comp_doubleEven, comp_whiskerRight,
            whiskerRight_add, Preadditive.add_comp, Preadditive.add_comp, Category.assoc,
            Category.assoc]
          exact congrArg₂ (· + ·) (congrArg _ hg) (congrArg _ hg),
        show (idSubShift ℤ ▷ F) ≫ g = uHom ≫ φ from hg, ← Category.assoc _ tHom φ, hEqRel,
        Preadditive.sub_comp, Preadditive.add_comp, Category.assoc, Category.assoc]
    let z0 := (LightCondensed.free ℤ).map
      (lightProfiniteToLightCondSet.map pointZeroMap) ≫ nullSeqRetractProj ℤ
    have hz0 : z0 ≫ nullSeqEndo ℤ doubleEvenMap = z0 := by
      dsimp [z0]; rw [Category.assoc, nullSeqRetractProj_comp_endo doubleEvenMap (by ext _; rfl),
        ← Category.assoc, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        show pointZeroMap ≫ doubleEvenMap = pointZeroMap from by ext _; rfl]
    have hPhi0 : φ.hom.app ⟨LightProfinite.of (LightProfinite.of PUnit × S)⟩
        (mapR pointZeroMap tSec) = 0 := by
      have hL : freeProdHomEquiv (LightProfinite.of PUnit) S realsTopLightCond
          ((z0 ▷ F) ≫ tHom) = mapR pointZeroMap tSec := by
        dsimp [z0, tHom]; rw [comp_whiskerRight, Category.assoc, freeProdHomEquiv_precomp]
        exact congrArg (mapR pointZeroMap) ht
      have hLHS0 : (z0 ▷ F) ≫ (tHom ≫ φ) = 0 := by
        rw [← hDiff, Preadditive.comp_sub, ← Category.assoc, ← comp_whiskerRight, hz0, sub_self]
      rw [← hL]; dsimp only [freeProdHomEquiv]
      have hcomp := freeLightCondModHomEquiv_comp ℤ
        (LightProfinite.of (LightProfinite.of PUnit × S))
        ((freeProdTensorIso ℤ (LightProfinite.of PUnit) S).inv ≫ (z0 ▷ F) ≫ tHom) φ
      rw [Category.assoc, Category.assoc, hLHS0, comp_zero, map_zero] at hcomp; exact hcomp.symm
    let ιS : S ⟶ LightProfinite.of (LightProfinite.of PUnit × S) :=
      ConcreteCategory.ofHom ⟨fun s ↦ (PUnit.unit, s), continuous_const.prodMk continuous_id⟩
    have hnat := ConcreteCategory.congr_hom (φ.hom.naturality ιS.op) (mapR pointZeroMap tSec)
    change φ.hom.app ⟨S⟩ (realsTopLightCond.obj.map ιS.op (mapR pointZeroMap tSec)) =
      M.obj.map ιS.op (φ.hom.app _ _) at hnat
    rw [show realsTopLightCond.obj.map ιS.op (mapR pointZeroMap tSec) = a from
      ContinuousMap.ext fun s ↦ by
        change tailSum (0 : ℕ) * f s = a' s; rw [show tailSum (0 : ℕ) = c0 by simp [tailSum]]
        exact congrArg (fun k : C(S, ℝ) ↦ k s) hcf, hPhi0, map_zero] at hnat
    exact hnat
  refine ⟨hNoHom, ?_⟩; rw [IsZero.iff_id_eq_zero]
  apply ((lightSolidificationAdj ℤ).homEquiv realsTopLightCond _).injective
  exact (hNoHom _ ((lightSolidification ℤ).obj realsTopLightCond).property _).trans
    (hNoHom _ ((lightSolidification ℤ).obj realsTopLightCond).property _).symm
end Section3_ExactAbelianAndSeparation
end
end PaperLib.Condensed.Solid
