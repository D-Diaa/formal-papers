/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Condensed.CondensedRing.InternalModule.CondensedRingModule
public import PaperLib.CategoryTheory.Adjunction.Idempotent
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Defs

import PaperLib.Condensed.CondensedAb.Exactness.GeneratorsInternalHom
import PaperLib.Condensed.Profinite.GleasonCover.GleasonTestSites
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.Generator.StrongGenerator
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.MorphismProperty.IsSmall
import Mathlib.CategoryTheory.ObjectProperty.Local
import Mathlib.CategoryTheory.ObjectProperty.Small
import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Sites.Coherent.Basic
import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveSheaves
import Mathlib.CategoryTheory.Sites.Coherent.SheafComparison
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.Algebra.Ring.ULift
import Mathlib.Condensed.Discrete.Module
import Mathlib.Condensed.Equivalence
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Topology.Category.Stonean.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Yoneda
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Pre-Analytic Rings, Complete Modules, and the Analytic Completion Functor

This module develops the general theory of pre-analytic condensed rings and their complete
module categories (Clausen–Scholze, *Lectures on Analytic Geometry*, §7):

1. **Free Condensed Modules on Extremally Disconnected Profinite Sets**: Construction of
   `freeStoneanFunctor A : Stonean.{u} ⥤ CondensedModObj.{u} A` representing sections
   `Hom(A[S], M) ≃ M(S)` via the small model of `CompHaus.{u}`, proving finite coproduct
   preservation, projectivity, `EnoughProjectives`, `HasExt.{u + 1}`, and local finite
   presentability (`IsLocallyFinitelyPresentable.{u + 1}`) of `CondensedModObj.{u} A`.
2. **Pre-Analytic Rings and Morphisms**: `PreAnalyticRing A` packages a finite-coproduct
   preserving functor `gen : Stonean.{u} ⥤ CondensedModObj.{u} A` together with a natural unit
   `unit : freeStoneanFunctor A ⟶ gen`, along with morphisms `PreAnalyticRingHom`.
3. **Complete Modules and Analytic Completion**: `IsCompleteAnalyticMod P M` (orthogonality to all
   `P.unit.app S`), the reflective full subcategory `completeAnalyticFullSubcategory P`,
   the analytic completion functor `analyticCompletionFunctor P` with idempotent left adjoint
   unit `analyticCompletionUnit P`, and categorical closure under isomorphisms, retracts,
   arbitrary limits, finite biproducts, and short exact sequences under `Ext¹` vanishing (always
   satisfied for `trivialPreAnalyticRing A`).
4. **Trivial Pre-Analytic Rings and Base Change**: The trivial pre-analytic ring
   `trivialPreAnalyticRing A` and base change along condensed ring homomorphisms as well as flat
   localizations `baseChange_preAnalyticRing_localization` (with discrete solid pre-analytic rings
   developed in `DiscreteSolidAnalytic`).

## Main declarations

* `Condensed.ProfiniteAnalytic.freeStoneanFunctor`, `freeStoneanHomEquiv`,
  `bijective_of_homEquiv_stonean`: free condensed `A`-modules on `Stonean.{u}`, Yoneda evaluation,
  projectivity, finite presentability, and `EnoughProjectives`/`HasExt` on `CondensedModObj.{u} A`.
* `Condensed.ProfiniteAnalytic.PreAnalyticRing`, `PreAnalyticRingHom`, `PreAnalyticRingHom.id`,
  `PreAnalyticRingHom.comp`: pre-analytic ring structures and morphisms over condensed rings.
* `Condensed.ProfiniteAnalytic.IsCompleteAnalyticMod`, `completeAnalyticFullSubcategory`,
  `isCompleteAnalyticMod_isLimit`, `isCompleteAnalyticMod_biproduct`,
  `isCompleteAnalyticMod_of_shortExact`: complete modules and categorical closure laws.
* `Condensed.ProfiniteAnalytic.analyticCompletionFunctor`, `analyticCompletionUnit`,
  `analyticCompletionHomEquivOfIsComplete`, `analyticCompletion_leftAdjoint_idempotent`:
  reflective analytic completion functor and idempotency.
* `Condensed.ProfiniteAnalytic.trivialPreAnalyticRing`, `baseChangePreAnalyticRing`,
  `baseChangePreAnalyticRingHom`, `baseChange_preAnalyticRing_localization`,
  `trivialPreAnalyticRing_nondegenerate_witness`: trivial pre-analytic rings, base change, flat
  localizations, and concrete `ℤ` witness.
-/

public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

namespace Condensed.ProfiniteAnalytic

open scoped Condensed.ProfiniteAnalytic

/-! ### 1. Free Condensed Modules on Stonean Spaces, Presentability, and Ext -/

section FreeStoneanAndPresentability

private noncomputable abbrev SmallCompHaus : Type (u + 1) :=
  SmallModel.{u + 1, u, u + 1} CompHaus.{u}

private noncomputable instance instSmallCategorySmallCompHaus :
    SmallCategory SmallCompHaus.{u} :=
  CategoryTheory.smallCategorySmallModel.{u + 1, u, u + 1} CompHaus.{u}

private noncomputable abbrev smallCompHausSite :
    GrothendieckTopology SmallCompHaus.{u} :=
  (CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}).inverse.inducedTopology
    (coherentTopology CompHaus.{u})

private noncomputable def smallModelRing (A : CondensedRingObj.{u}) :
    Sheaf smallCompHausSite.{u} RingCat.{u + 1} :=
  ((CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}).sheafCongr
    (coherentTopology CompHaus.{u}) smallCompHausSite.{u} RingCat.{u + 1}).functor.obj A

private noncomputable def smallModelUnitMap (A : CondensedRingObj.{u}) :
    A ⟶ ((CategoryTheory.equivSmallModel.{u + 1, u, u + 1}
      CompHaus.{u}).functor.sheafPushforwardContinuous RingCat.{u + 1}
        (coherentTopology CompHaus.{u}) smallCompHausSite.{u}).obj (smallModelRing A) :=
  let e := CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}
  ⟨{ app := fun X ↦ A.obj.map (e.unitIso.inv.app X.unop).op
     naturality := fun X Y f ↦ by
       change A.obj.map f ≫ A.obj.map (e.unitIso.inv.app Y.unop).op =
         A.obj.map (e.unitIso.inv.app X.unop).op ≫
           A.obj.map (e.inverse.map (e.functor.map f.unop)).op
       rw [← A.obj.map_comp, ← A.obj.map_comp]
       exact congrArg (fun g ↦ A.obj.map g.op) (e.unitIso.inv.naturality f.unop).symm }⟩

private noncomputable def condensedModEquivSmallModel (A : CondensedRingObj.{u}) :
    SheafOfModules.{u + 1} (smallModelRing A) ≌ CondensedModObj.{u} A := by
  let e := CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}
  let ψ : smallModelRing A ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{u + 1}
      smallCompHausSite.{u} (coherentTopology CompHaus.{u})).obj A :=
    ⟨{ app := fun _ ↦ 𝟙 _
       naturality := fun _ _ f ↦ by
         change (smallModelRing A).obj.map f ≫ 𝟙 _ = 𝟙 _ ≫ (smallModelRing A).obj.map f
         rw [Category.comp_id, Category.id_comp] }⟩
  refine SheafOfModules.pushforwardPushforwardEquivalence e (smallModelUnitMap A) ψ
    (NatTrans.ext (funext fun X ↦ by
      change A.obj.map (e.inverse.map (e.counit.app X.unop)).op =
        𝟙 _ ≫ A.obj.map (e.unitIso.inv.app (e.inverse.obj X.unop)).op
      rw [Category.id_comp, e.unitInv_app_inverse]))
    (NatTrans.ext (funext fun X ↦ by
      change (A.obj.map (e.unitIso.inv.app X.unop).op ≫ 𝟙 _) ≫
        A.obj.map (e.unit.app X.unop).op = 𝟙 _
      rw [Category.comp_id, ← A.obj.map_comp, ← op_comp, e.unitIso.hom_inv_id_app, op_id,
        A.obj.map_id]))

/-- The free condensed `A`-module functor `S ↦ A[S]` on extremally disconnected profinite sets
`Stonean.{u}`, transported from the Yoneda free sheaf of modules on the small model of
`CompHaus.{u}`. -/
noncomputable def freeStoneanFunctor (A : CondensedRingObj.{u}) :
    Stonean.{u} ⥤ CondensedModObj.{u} A :=
  Stonean.toCompHaus ⋙
    (CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}).functor ⋙
    SheafOfModules.freeYonedaFunctor (smallModelRing A) ⋙
    (condensedModEquivSmallModel A).functor

variable (A : CondensedRingObj.{u})

/-- Yoneda evaluation equivalence `(A[S] ⟶ M) ≃ M(S)` for any `S : Stonean.{u}` and condensed
`A`-module `M`. -/
noncomputable def freeStoneanHomEquiv (S : Stonean.{u}) (M : CondensedModObj.{u} A) :
    ((freeStoneanFunctor A).obj S ⟶ M) ≃ M.val.obj ⟨S.compHaus⟩ := by
  let e := CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}
  let eqv := condensedModEquivSmallModel A
  refine (eqv.toAdjunction.homEquiv (D := CondensedModObj.{u} A)
    ((SheafOfModules.freeYonedaFunctor (smallModelRing A)).obj (e.functor.obj S.compHaus))
    M).trans <| (SheafOfModules.freeYonedaEquiv (smallModelRing A) (e.functor.obj S.compHaus)
    (eqv.inverse.obj M)).trans ?_
  let α := ((condensedModToSheafAddCommGrp A).obj M).obj.mapIso (e.unitIso.app S.compHaus).op
  exact ⟨fun x ↦ α.hom.hom x, fun y ↦ α.inv.hom y,
    fun x ↦ ConcreteCategory.congr_hom α.hom_inv_id x,
    fun y ↦ ConcreteCategory.congr_hom α.inv_hom_id y⟩

lemma freeStoneanHomEquiv_comp_right (S : Stonean.{u}) {M N : CondensedModObj.{u} A}
    (f : (freeStoneanFunctor A).obj S ⟶ M) (g : M ⟶ N) :
    freeStoneanHomEquiv A S N (f ≫ g) = g.val.app ⟨S.compHaus⟩ (freeStoneanHomEquiv A S M f) := by
  let e := CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}
  let eqv := condensedModEquivSmallModel A
  let Z := (SheafOfModules.freeYonedaFunctor (smallModelRing A)).obj (e.functor.obj S.compHaus)
  let f' : eqv.functor.obj Z ⟶ M := f
  have h1 := eqv.toAdjunction.homEquiv_naturality_right (X := Z) f' g
  have h2 := SheafOfModules.freeYonedaEquiv_comp (smallModelRing A)
    (eqv.toAdjunction.homEquiv Z M f') (eqv.inverse.map g)
  have hnat : ((condensedModToSheafAddCommGrp A).map g).hom.app
      ⟨e.inverse.obj (e.functor.obj S.compHaus)⟩ ≫
      ((condensedModToSheafAddCommGrp A).obj N).obj.map (e.unitIso.app S.compHaus).hom.op =
      ((condensedModToSheafAddCommGrp A).obj M).obj.map (e.unitIso.app S.compHaus).hom.op ≫
        ((condensedModToSheafAddCommGrp A).map g).hom.app ⟨S.compHaus⟩ :=
    (((condensedModToSheafAddCommGrp A).map g).hom.naturality
      (e.unitIso.app S.compHaus).hom.op).symm
  let x' : ((condensedModToSheafAddCommGrp A).obj M).obj.obj
      ⟨e.inverse.obj (e.functor.obj S.compHaus)⟩ :=
    SheafOfModules.freeYonedaEquiv (smallModelRing A) (e.functor.obj S.compHaus)
      (eqv.inverse.obj M) (eqv.toAdjunction.homEquiv Z M f')
  have hx := ConcreteCategory.congr_hom hnat x'
  change (((condensedModToSheafAddCommGrp A).obj N).obj.map
      (e.unitIso.app S.compHaus).hom.op).hom
      (SheafOfModules.freeYonedaEquiv (smallModelRing A) (e.functor.obj S.compHaus)
        (eqv.inverse.obj N) (eqv.toAdjunction.homEquiv Z N (f' ≫ g))) =
    (((condensedModToSheafAddCommGrp A).map g).hom.app ⟨S.compHaus⟩).hom
      ((((condensedModToSheafAddCommGrp A).obj M).obj.map
        (e.unitIso.app S.compHaus).hom.op).hom x')
  rw [h1, h2]
  have h_eqv_g : ConcreteCategory.hom ((eqv.inverse.map g).val.app ⟨e.functor.obj S.compHaus⟩)
      (SheafOfModules.freeYonedaEquiv (smallModelRing A) (e.functor.obj S.compHaus)
        (eqv.inverse.obj M) (eqv.toAdjunction.homEquiv Z M f')) =
      (((condensedModToSheafAddCommGrp A).map g).hom.app
        ⟨e.inverse.obj (e.functor.obj S.compHaus)⟩).hom x' := rfl
  rw [h_eqv_g]
  simpa only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] using hx

lemma freeStoneanHomEquiv_comp_left {S T : Stonean.{u}} (φ : S ⟶ T)
    (M : CondensedModObj.{u} A) (f : (freeStoneanFunctor A).obj T ⟶ M) :
    freeStoneanHomEquiv A S M ((freeStoneanFunctor A).map φ ≫ f) =
      (((condensedModToSheafAddCommGrp A).obj M).obj.map
        (Stonean.toCompHaus.map φ).op).hom (freeStoneanHomEquiv A T M f) := by
  let e := CategoryTheory.equivSmallModel.{u + 1, u, u + 1} CompHaus.{u}
  let eqv := condensedModEquivSmallModel A
  let ZS := (SheafOfModules.freeYonedaFunctor (smallModelRing A)).obj (e.functor.obj S.compHaus)
  let ZT := (SheafOfModules.freeYonedaFunctor (smallModelRing A)).obj (e.functor.obj T.compHaus)
  let ψ : ZS ⟶ ZT := (SheafOfModules.freeYonedaFunctor (smallModelRing A)).map
    (e.functor.map (Stonean.toCompHaus.map φ))
  let f' : eqv.functor.obj ZT ⟶ M := f
  have h1 : eqv.toAdjunction.homEquiv ZS M (eqv.functor.map ψ ≫ f') =
      ψ ≫ eqv.toAdjunction.homEquiv ZT M f' :=
    eqv.toAdjunction.homEquiv_naturality_left ψ f'
  have h2 := SheafOfModules.freeYonedaEquiv_naturality (smallModelRing A)
    (e.functor.map (Stonean.toCompHaus.map φ)) (eqv.inverse.obj M)
    (eqv.toAdjunction.homEquiv ZT M f')
  let F := ((condensedModToSheafAddCommGrp A).obj M).obj
  have hnat : (e.inverse.map (e.functor.map (Stonean.toCompHaus.map φ))).op ≫
      (e.unitIso.app S.compHaus).hom.op =
      (e.unitIso.app T.compHaus).hom.op ≫ (Stonean.toCompHaus.map φ).op := by
    rw [← op_comp, ← op_comp]
    exact congrArg Quiver.Hom.op (e.unitIso.hom.naturality (Stonean.toCompHaus.map φ)).symm
  have hmap := congrArg F.map hnat
  simp only [F.map_comp] at hmap
  change (F.map (e.unitIso.app S.compHaus).hom.op).hom
      (SheafOfModules.freeYonedaEquiv (smallModelRing A) (e.functor.obj S.compHaus)
        (eqv.inverse.obj M) (eqv.toAdjunction.homEquiv ZS M (eqv.functor.map ψ ≫ f'))) = _
  rw [h1, h2]
  exact (ConcreteCategory.congr_hom hmap _).trans rfl

private lemma stoneanCocone_sections_bijective {n : ℕ} {K : Discrete (Fin n) ⥤ Stonean.{u}}
    {c : Cocone K} (hc : IsColimit c) (F : Stonean.{u}ᵒᵖ ⥤ Type (u + 1))
    (hSheafF : Presheaf.IsSheaf (coherentTopology Stonean.{u}) F) :
    Function.Bijective (fun (x : F.obj ⟨c.pt⟩) (i : Fin n) ↦ F.map (c.ι.app ⟨i⟩).op x) := by
  have hProd := (finiteDisjointUnion_sheafCondition_types_iff F).mp hSheafF n (fun i ↦ K.obj ⟨i⟩)
  let hc' : IsColimit (Cofan.mk c.pt (fun i : Fin n ↦ c.ι.app ⟨i⟩)) :=
    IsColimit.mk (fun s ↦ hc.desc (Cocone.mk s.pt
      { app := fun ⟨i⟩ ↦ s.ι.app ⟨i⟩
        naturality := fun ⟨i⟩ ⟨j⟩ f ↦ by cases Discrete.eq_of_hom f; simp }))
      (fun s ⟨i⟩ ↦ hc.fac _ ⟨i⟩)
      (fun s m hm ↦ hc.uniq (Cocone.mk s.pt
        { app := fun ⟨i⟩ ↦ s.ι.app ⟨i⟩
          naturality := fun ⟨i⟩ ⟨j⟩ f ↦ by cases Discrete.eq_of_hom f; simp })
        m (fun ⟨i⟩ ↦ hm ⟨i⟩))
  let ept : c.pt ≅ ∐ (fun i : Fin n ↦ K.obj ⟨i⟩) :=
    hc'.coconePointUniqueUpToIso (colimit.isColimit _)
  have hcomp : (fun (x : F.obj ⟨c.pt⟩) (i : Fin n) ↦ F.map (c.ι.app ⟨i⟩).op x) =
      (fun (y : F.obj ⟨∐ (fun i : Fin n ↦ K.obj ⟨i⟩)⟩) (i : Fin n) ↦
        F.map (Sigma.ι (fun j ↦ K.obj ⟨j⟩) i).op y) ∘ F.map ept.inv.op := by
    ext x i; dsimp
    rw [← Functor.map_comp_apply, ← op_comp]
    have hinv : Sigma.ι (fun j ↦ K.obj ⟨j⟩) i ≫ ept.inv = c.ι.app ⟨i⟩ :=
      hc'.comp_coconePointUniqueUpToIso_inv (colimit.isColimit _) ⟨i⟩
    rw [hinv]
  rw [hcomp]
  exact hProd.comp (F.mapIso ept.symm.op).toEquiv.bijective

/-- Any functor `G : Stonean.{u} ⥤ C` whose Hom-presheaves `G(-) ⟶ M` are naturally represented
by a coherent sheaf `F : Stonean.{u}ᵒᵖ ⥤ Type (u + 1)` carries finite disjoint union cocones in
`Stonean.{u}` to bijections `Hom(G(∐ Sᵢ), M) ≃ Πᵢ Hom(G(Sᵢ), M)`. -/
theorem bijective_of_homEquiv_stonean {C : Type*} [Category* C]
    {G : Stonean.{u} ⥤ C} {n : ℕ} {K : Discrete (Fin n) ⥤ Stonean.{u}}
    {c : Cocone K} (hc : IsColimit c) (M : C)
    (F : Stonean.{u}ᵒᵖ ⥤ Type (u + 1))
    (hSheafF : Presheaf.IsSheaf (coherentTopology Stonean.{u}) F)
    (e : ∀ S : Stonean.{u}, (G.obj S ⟶ M) ≃ F.obj ⟨S⟩)
    (hleft : ∀ {S T : Stonean.{u}} (φ : S ⟶ T) (f : G.obj T ⟶ M),
      e S (G.map φ ≫ f) = F.map φ.op (e T f)) :
    Function.Bijective (fun (f : G.obj c.pt ⟶ M) (i : Fin n) ↦ G.map (c.ι.app ⟨i⟩) ≫ f) := by
  have hbij_c := stoneanCocone_sections_bijective hc F hSheafF
  let eR : (∀ i : Fin n, G.obj (K.obj ⟨i⟩) ⟶ M) ≃ (∀ i : Fin n, F.obj ⟨K.obj ⟨i⟩⟩) :=
    Equiv.piCongrRight fun i ↦ e (K.obj ⟨i⟩)
  have hsq : (fun (f : G.obj c.pt ⟶ M) (i : Fin n) ↦ G.map (c.ι.app ⟨i⟩) ≫ f) =
      eR.symm ∘ (fun (x : F.obj ⟨c.pt⟩) (i : Fin n) ↦ F.map (c.ι.app ⟨i⟩).op x) ∘ e c.pt := by
    funext f; apply eR.injective
    change eR (fun i ↦ G.map (c.ι.app ⟨i⟩) ≫ f) =
      eR (eR.symm (fun i ↦ F.map (c.ι.app ⟨i⟩).op (e c.pt f)))
    rw [eR.apply_symm_apply]
    funext i; exact hleft (c.ι.app ⟨i⟩) f
  rw [hsq]; exact eR.symm.bijective.comp (hbij_c.comp (e c.pt).bijective)

/-- Free condensed `A`-modules on `Stonean.{u}` send finite disjoint unions in `Stonean.{u}` to
finite coproducts (biproducts) in `CondensedModObj.{u} A`. -/
noncomputable instance instPreservesFiniteCoproducts_freeStoneanFunctor :
    PreservesFiniteCoproducts (freeStoneanFunctor A) where
  preserves n :=
    ⟨fun {K} ↦ ⟨fun {c} hc ↦ by
      have hcov (M : CondensedModObj.{u} A) :=
        bijective_of_homEquiv_stonean (G := freeStoneanFunctor A) hc M
          (Stonean.toCompHaus.op ⋙ ((condensedModToSheafAddCommGrp A).obj M).obj ⋙
            CategoryTheory.forget AddCommGrpCat.{u + 1})
          ((Presheaf.isSheaf_iff_isSheaf_forget (coherentTopology Stonean.{u}) _
            (CategoryTheory.forget AddCommGrpCat.{u + 1})).mp
            ((Condensed.StoneanCompHaus.equivalence AddCommGrpCat.{u + 1}).inverse.obj
              ((condensedModToSheafAddCommGrp A).obj M)).property)
          (fun S ↦ freeStoneanHomEquiv A S M)
          (fun φ f ↦ freeStoneanHomEquiv_comp_left A φ M f)
      refine ⟨IsColimit.mk (fun s ↦ ((hcov s.pt).2 (fun i ↦ s.ι.app ⟨i⟩)).choose)
        (fun s ⟨i⟩ ↦ congrFun ((hcov s.pt).2 (fun k ↦ s.ι.app ⟨k⟩)).choose_spec i)
        (fun s m hm ↦ (hcov s.pt).1 (funext fun i ↦
          (hm ⟨i⟩).trans (congrFun ((hcov s.pt).2 (fun k ↦ s.ι.app ⟨k⟩)).choose_spec i).symm))⟩
    ⟩⟩

private lemma isStrongGenerator_freeStonean :
    (ObjectProperty.ofObj (freeStoneanFunctor A).obj).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun M N f g hfg ↦ ?_, fun M N i _ hi ↦ ?_⟩
  · rw [condensedModHom_ext_iff_stonean]
    intro S; apply ModuleCat.hom_ext; ext x
    have hEq := congrArg (freeStoneanHomEquiv A S N)
      (hfg ((freeStoneanFunctor A).obj S) (ObjectProperty.ofObj.mk S)
        ((freeStoneanHomEquiv A S M).symm x))
    rw [freeStoneanHomEquiv_comp_right, freeStoneanHomEquiv_comp_right,
      Equiv.apply_symm_apply] at hEq
    exact hEq
  · rw [condensedModHom_isIso_iff_stonean]
    intro S
    have hbij : Function.Bijective (fun (u : (freeStoneanFunctor A).obj S ⟶ M) ↦ u ≫ i) :=
      ⟨fun _ _ h ↦ (cancel_mono i).mp h,
        hi ((freeStoneanFunctor A).obj S) (ObjectProperty.ofObj.mk S)⟩
    have hbijSec : Function.Bijective (i.val.app ⟨S.compHaus⟩) := by
      let eM := freeStoneanHomEquiv A S M
      let eN := freeStoneanHomEquiv A S N
      have hcomp : (i.val.app ⟨S.compHaus⟩ : M.val.obj ⟨S.compHaus⟩ → N.val.obj ⟨S.compHaus⟩) =
          eN ∘ (fun u ↦ u ≫ i) ∘ eM.symm := by
        ext x; dsimp [eM, eN]; rw [freeStoneanHomEquiv_comp_right, Equiv.apply_symm_apply]
      rw [hcomp]; exact eN.bijective.comp (hbij.comp eM.symm.bijective)
    exact (ConcreteCategory.isIso_iff_bijective (i.val.app ⟨S.compHaus⟩)).mpr hbijSec

private noncomputable def freeStoneanCoyonedaIso (S : Stonean.{u}) :
    coyoneda.obj (op ((freeStoneanFunctor A).obj S)) ≅
      condensedModToCondensedAb A ⋙
        PaperLib.Condensed.AbExactness.evalStonean (ULift.{u + 1} ℤ) S ⋙
        CategoryTheory.forget (ModuleCat.{u + 1} (ULift.{u + 1} ℤ)) :=
  NatIso.ofComponents
    (fun M ↦ ((freeStoneanHomEquiv A S M).trans
      (condensedModToCondensedAbSectionEquiv A M ⟨S.compHaus⟩)).toIso)
    (fun {M N} g ↦ by
      ext f
      change condensedModToCondensedAbSectionEquiv A N ⟨S.compHaus⟩
          (freeStoneanHomEquiv A S N (f ≫ g)) =
        (((condensedModToCondensedAb A).map g).hom.app ⟨S.compHaus⟩).hom
          (condensedModToCondensedAbSectionEquiv A M ⟨S.compHaus⟩
            (freeStoneanHomEquiv A S M f))
      rw [freeStoneanHomEquiv_comp_right, condensedModToCondensedAb_hom_apply])

/-- Each free condensed `A`-module `A[S]` on `S : Stonean.{u}` is finitely presentable in
`CondensedModObj.{u} A`. -/
noncomputable instance instIsFinitelyPresentable_freeStonean (S : Stonean.{u}) :
    IsFinitelyPresentable.{u + 1} ((freeStoneanFunctor A).obj S) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun J _ _ ↦ ?_⟩
  let G := condensedModToCondensedAb A ⋙
    PaperLib.Condensed.AbExactness.evalStonean (ULift.{u + 1} ℤ) S ⋙
    CategoryTheory.forget (ModuleCat.{u + 1} (ULift.{u + 1} ℤ))
  have _ : PreservesColimitsOfShape J (condensedModToCondensedAb A) := inferInstance
  have _ : PreservesColimitsOfShape J
      (PaperLib.Condensed.AbExactness.evalStonean (ULift.{u + 1} ℤ) S) :=
    inferInstance
  have _ : PreservesColimitsOfShape J
      (CategoryTheory.forget (ModuleCat.{u + 1} (ULift.{u + 1} ℤ))) := inferInstance
  have _ : PreservesColimitsOfShape J G := Limits.comp_preservesColimitsOfShape _ _
  exact preservesColimitsOfShape_of_natIso (freeStoneanCoyonedaIso A S).symm

/-- `CondensedModObj.{u} A` is locally finitely `(u + 1)`-presentable. -/
noncomputable scoped instance instIsLocallyFinitelyPresentable_condensedModObj :
    IsLocallyFinitelyPresentable.{u + 1} (CondensedModObj.{u} A) := by
  let _ : Fact (Cardinal.aleph0.{u + 1}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  have _ : (ObjectProperty.ofObj (freeStoneanFunctor A).obj).Small.{u + 1} := by
    have _ : Small.{u + 1} Stonean.{u} := inferInstance
    let f : Stonean.{u} → Subtype (ObjectProperty.ofObj (freeStoneanFunctor A).obj) :=
      fun S ↦ ⟨(freeStoneanFunctor A).obj S, ObjectProperty.ofObj.mk S⟩
    exact small_of_surjective (f := f) fun ⟨_, h⟩ ↦ by
      rcases h with ⟨S⟩; exact ⟨S, rfl⟩
  have hle : ObjectProperty.ofObj (freeStoneanFunctor A).obj ≤
      isCardinalPresentable (CondensedModObj.{u} A) Cardinal.aleph0.{u + 1} := by
    rintro X ⟨S⟩
    rw [← ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable]
    exact instIsFinitelyPresentable_freeStonean A S
  exact (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator
    (CondensedModObj.{u} A) Cardinal.aleph0.{u + 1}).mpr
    ⟨ObjectProperty.ofObj (freeStoneanFunctor A).obj, inferInstance,
      isStrongGenerator_freeStonean A, hle⟩

/-- Every free condensed `A`-module `A[S]` on `S : Stonean.{u}` is projective in
`CondensedModObj.{u} A`. -/
noncomputable instance instProjective_freeStonean (S : Stonean.{u}) :
    Projective ((freeStoneanFunctor A).obj S) where
  factors {M N} f g _ := by
    let S_sc : ShortComplex (CondensedModObj.{u} A) :=
      ShortComplex.mk (kernel.ι g) g (kernel.condition g)
    have hS : S_sc.ShortExact :=
      { mono_f := inferInstance, epi_g := inferInstance, exact := ShortComplex.exact_kernel g }
    have hgAb : Epi ((condensedModToCondensedAb.{u} A).map g) :=
      (shortExact_map_condensedModToCondensedAb.{u} A hS).epi_g
    rw [CondensedMod.epi_iff_surjective_on_stonean] at hgAb
    have hsurj : Function.Surjective (g.val.app ⟨S.compHaus⟩) := by
      intro y
      obtain ⟨x, hx⟩ := hgAb S (condensedModToCondensedAbSectionEquiv A N ⟨S.compHaus⟩ y)
      exact ⟨(condensedModToCondensedAbSectionEquiv A M ⟨S.compHaus⟩).symm x, by
        apply (condensedModToCondensedAbSectionEquiv A N ⟨S.compHaus⟩).injective
        rw [condensedModToCondensedAb_hom_apply, Equiv.apply_symm_apply]
        exact hx⟩
    obtain ⟨x, hx⟩ := hsurj (freeStoneanHomEquiv A S N f)
    refine ⟨(freeStoneanHomEquiv A S M).symm x, ?_⟩
    apply (freeStoneanHomEquiv A S N).injective
    rw [freeStoneanHomEquiv_comp_right, Equiv.apply_symm_apply, hx]

/-- `CondensedModObj.{u} A` has enough projectives, generated by coproducts of `A[S]` over
`S : Stonean.{u}`. -/
noncomputable scoped instance instEnoughProjectives_condensedModObj :
    EnoughProjectives (CondensedModObj.{u} A) where
  presentation M := by
    let eS := CategoryTheory.equivSmallModel.{u + 1, u, u + 1} Stonean.{u}
    let P : Type (u + 1) :=
      Σ S : SmallModel.{u + 1, u, u + 1} Stonean.{u}, M.val.obj ⟨(eS.inverse.obj S).compHaus⟩
    let F : P → CondensedModObj.{u} A := fun p ↦ (freeStoneanFunctor A).obj (eS.inverse.obj p.1)
    let π : ∐ F ⟶ M :=
      Sigma.desc (fun p ↦ (freeStoneanHomEquiv A (eS.inverse.obj p.1) M).symm p.2)
    have hπ : Epi π := by
      refine ⟨fun {Z} h₁ h₂ hcomp ↦ ?_⟩
      rw [condensedModHom_ext_iff_stonean]
      intro S; apply ModuleCat.hom_ext; ext x
      let G := ((condensedModToSheafAddCommGrp A).obj M).obj
      let x' : M.val.obj ⟨(eS.inverse.obj (eS.functor.obj S)).compHaus⟩ :=
        (G.map (Stonean.toCompHaus.map (eS.unitIso.inv.app S)).op).hom x
      let p : P := ⟨eS.functor.obj S, x'⟩
      let f : (freeStoneanFunctor A).obj S ⟶ ∐ F :=
        (freeStoneanFunctor A).map (eS.unitIso.hom.app S) ≫ Sigma.ι F p
      have hsec : freeStoneanHomEquiv A S M (f ≫ π) = x := by
        dsimp [f]; rw [Category.assoc, Sigma.ι_comp_desc]
        change freeStoneanHomEquiv A S M
            ((freeStoneanFunctor A).map (eS.unitIso.hom.app S) ≫
              (freeStoneanHomEquiv A ((eS.functor ⋙ eS.inverse).obj S) M).symm x') = x
        rw [freeStoneanHomEquiv_comp_left, Equiv.apply_symm_apply]
        have hid : (Stonean.toCompHaus.map (eS.unitIso.inv.app S)).op ≫
            (Stonean.toCompHaus.map (eS.unitIso.hom.app S)).op = 𝟙 _ := by
          rw [← op_comp, ← Stonean.toCompHaus.map_comp, eS.unitIso.hom_inv_id_app,
            Stonean.toCompHaus.map_id, op_id]
        change (G.map (Stonean.toCompHaus.map (eS.unitIso.inv.app S)).op ≫
            G.map (Stonean.toCompHaus.map (eS.unitIso.hom.app S)).op).hom x = x
        rw [← G.map_comp, hid, G.map_id]; rfl
      have h12 : (f ≫ π) ≫ h₁ = (f ≫ π) ≫ h₂ := by
        rw [Category.assoc f π h₁, Category.assoc f π h₂, hcomp]
      have hEq := congrArg (freeStoneanHomEquiv A S Z) h12
      rw [freeStoneanHomEquiv_comp_right A S (f ≫ π) h₁,
        freeStoneanHomEquiv_comp_right A S (f ≫ π) h₂, hsec] at hEq
      exact hEq
    refine ⟨{ p := ∐ F, f := π, projective := inferInstance, epi := hπ }⟩

/-- `CondensedModObj.{u} A` admits `Ext.{u + 1}` groups via projective resolutions. -/
noncomputable scoped instance instHasExt_condensedModObj :
    HasExt.{u + 1} (CondensedModObj.{u} A) :=
  @hasExt_of_enoughProjectives (CondensedModObj.{u} A) _ _ _ _

end FreeStoneanAndPresentability

/-! ### 2. Pre-Analytic Ring Structures and Morphisms -/

section PreAnalyticStructures

/-- A pre-analytic ring structure over a condensed ring `A : CondensedRingObj.{u}` consists of a
finite-coproduct-preserving functor `gen : Stonean.{u} ⥤ CondensedModObj.{u} A` (representing
`S ↦ ℳ[S]`) equipped with a natural comparison transformation `unit : freeStoneanFunctor A ⟶ gen`.
-/
structure PreAnalyticRing (A : CondensedRingObj.{u}) where
  /-- The functor assigning the module of measures `ℳ[S]` to each `S : Stonean.{u}`. -/
  gen : Stonean.{u} ⥤ CondensedModObj.{u} A
  /-- Preservation of finite disjoint unions in `Stonean.{u}` (sending them to finite
  biproducts). -/
  preservesFiniteCoproducts : PreservesFiniteCoproducts gen := by infer_instance
  /-- The canonical natural transformation `A[S] ⟶ ℳ[S]`. -/
  unit : freeStoneanFunctor A ⟶ gen

attribute [instance] PreAnalyticRing.preservesFiniteCoproducts

@[ext (iff := false)]
lemma PreAnalyticRing.ext {A : CondensedRingObj.{u}} {P Q : PreAnalyticRing.{u} A}
    (hgen : P.gen = Q.gen)
    (hunit : ∀ S : Stonean.{u},
      P.unit.app S ≫ eqToHom (congrArg
        (fun G : Stonean.{u} ⥤ CondensedModObj.{u} A ↦ G.obj S) hgen) = Q.unit.app S) :
    P = Q := by
  cases P with
  | mk genP instP unitP =>
    cases Q with
    | mk genQ instQ unitQ =>
      dsimp only at hgen hunit
      subst hgen
      have hinst : instP = instQ := Subsingleton.elim _ _
      subst hinst
      have hu : unitP = unitQ := by
        ext S : 2
        simpa using hunit S
      subst hu
      rfl

/-- A morphism of pre-analytic rings `(A, P) ⟶ (B, Q)` is a homomorphism of condensed rings
`ringHom : A ⟶ B` together with a natural transformation `genHom : P.gen ⟶ Q.gen ⋙
condensedRestrictScalars ringHom` compatible with the unit maps under `freeStoneanFunctor`. -/
structure PreAnalyticRingHom {A B : CondensedRingObj.{u}}
    (P : PreAnalyticRing.{u} A) (Q : PreAnalyticRing.{u} B) where
  /-- The underlying morphism of condensed rings `A ⟶ B`. -/
  ringHom : A ⟶ B
  /-- Natural comparison morphism `P.gen ⟶ Q.gen ⋙ condensedRestrictScalars ringHom`. -/
  genHom : P.gen ⟶ Q.gen ⋙ condensedRestrictScalars ringHom
  /-- Compatibility of `genHom` with the unit transformations on `Stonean.{u}`. -/
  unit_comm : ∀ S : Stonean.{u},
    P.unit.app S ≫ genHom.app S =
      (freeStoneanHomEquiv A S ((condensedRestrictScalars ringHom).obj (Q.gen.obj S))).symm
        ((condensedRestrictScalarsSectionEquiv ringHom (Q.gen.obj S) ⟨S.compHaus⟩).symm
          (freeStoneanHomEquiv B S (Q.gen.obj S) (Q.unit.app S)))

@[ext (iff := false)]
lemma PreAnalyticRingHom.ext {A B : CondensedRingObj.{u}}
    {P : PreAnalyticRing.{u} A} {Q : PreAnalyticRing.{u} B}
    {f g : PreAnalyticRingHom P Q} (hring : f.ringHom = g.ringHom)
    (hgen : ∀ S : Stonean.{u},
      f.genHom.app S ≫ eqToHom (congrArg
        (fun φ : A ⟶ B ↦ (Q.gen ⋙ condensedRestrictScalars φ).obj S) hring) = g.genHom.app S) :
    f = g := by
  cases f with
  | mk r1 g1 u1 =>
    cases g with
    | mk r2 g2 u2 =>
      dsimp only at hring hgen
      subst hring
      have hg : g1 = g2 := by
        ext S : 2
        simpa using hgen S
      subst hg
      rfl

/-- Identity pre-analytic ring morphism `(A, P) ⟶ (A, P)`. -/
noncomputable def PreAnalyticRingHom.id {A : CondensedRingObj.{u}}
    (P : PreAnalyticRing.{u} A) : PreAnalyticRingHom P P where
  ringHom := 𝟙 A
  genHom :=
    { app := fun S ↦
        { val :=
            { app := fun X ↦ ModuleCat.ofHom
                (X := (P.gen.obj S).val.obj X)
                (Y := ((P.gen ⋙ condensedRestrictScalars (𝟙 A)).obj S).val.obj X)
                { toFun := fun x ↦ x
                  map_add' := fun _ _ ↦ rfl
                  map_smul' := fun _ _ ↦ rfl }
              naturality := fun {X Y} _ ↦ by
                apply ModuleCat.hom_ext; ext x; rfl } }
      naturality := fun {S T} f ↦ by
        ext X x
        rfl }
  unit_comm := fun S ↦ by
    let T := (condensedRestrictScalars (𝟙 A)).obj (P.gen.obj S)
    change P.unit.app S ≫ _ =
      (freeStoneanHomEquiv A S T).symm
        ((condensedRestrictScalarsSectionEquiv (𝟙 A) (P.gen.obj S) ⟨S.compHaus⟩).symm
          (freeStoneanHomEquiv A S (P.gen.obj S) (P.unit.app S)))
    apply (freeStoneanHomEquiv A S T).injective
    rw [freeStoneanHomEquiv_comp_right, Equiv.apply_symm_apply]
    exact (condensedRestrictScalarsSectionEquiv_symm_apply (𝟙 A)
      (P.gen.obj S) ⟨S.compHaus⟩ _).symm

/-- Composition of pre-analytic ring morphisms `(A, P) ⟶ (B, Q)` and `(B, Q) ⟶ (C, R)`. -/
noncomputable def PreAnalyticRingHom.comp {A B C : CondensedRingObj.{u}}
    {P : PreAnalyticRing.{u} A} {Q : PreAnalyticRing.{u} B} {R : PreAnalyticRing.{u} C}
    (f : PreAnalyticRingHom P Q) (g : PreAnalyticRingHom Q R) :
    PreAnalyticRingHom P R where
  ringHom := f.ringHom ≫ g.ringHom
  genHom :=
    { app := fun S ↦
        f.genHom.app S ≫
          ((condensedRestrictScalars f.ringHom).map (g.genHom.app S)) ≫
          { val :=
              { app := fun X ↦ ModuleCat.ofHom
                  (X := ((condensedRestrictScalars f.ringHom).obj
                    ((condensedRestrictScalars g.ringHom).obj (R.gen.obj S))).val.obj X)
                  (Y := ((R.gen ⋙
                    condensedRestrictScalars (f.ringHom ≫ g.ringHom)).obj S).val.obj X)
                  { toFun := fun x ↦ x
                    map_add' := fun _ _ ↦ rfl
                    map_smul' := fun _ _ ↦ rfl }
                naturality := fun _ ↦ by apply ModuleCat.hom_ext; ext x; rfl } }
      naturality := fun {S T} φ ↦ by
        ext X x
        have h1 := congrArg (fun (k : P.gen.obj S ⟶
            (condensedRestrictScalars f.ringHom).obj (Q.gen.obj T)) ↦ (k.val.app X).hom x)
          (f.genHom.naturality φ)
        have h2 := congrArg (fun (k : Q.gen.obj S ⟶
            (condensedRestrictScalars g.ringHom).obj (R.gen.obj T)) ↦ (k.val.app X).hom)
          (g.genHom.naturality φ)
        dsimp only [Functor.comp_obj, Functor.comp_map] at h1 h2 ⊢
        change (((g.genHom.app T).val.app X).hom
            ((P.gen.map φ ≫ f.genHom.app T).val.app X |>.hom x)) =
          ((R.gen.map φ).val.app X).hom
            (((g.genHom.app S).val.app X).hom ((f.genHom.app S).val.app X |>.hom x))
        rw [h1]
        have h2' := congrFun (congrArg DFunLike.coe h2)
          (((f.genHom.app S).val.app X).hom x)
        exact h2' }
  unit_comm := fun S ↦ by
    let ι : (condensedRestrictScalars f.ringHom).obj
        ((condensedRestrictScalars g.ringHom).obj (R.gen.obj S)) ⟶
        (condensedRestrictScalars (f.ringHom ≫ g.ringHom)).obj (R.gen.obj S) :=
      { val :=
          { app := fun X ↦ ModuleCat.ofHom
              (X := ((condensedRestrictScalars f.ringHom).obj
                ((condensedRestrictScalars g.ringHom).obj (R.gen.obj S))).val.obj X)
              (Y := ((condensedRestrictScalars (f.ringHom ≫ g.ringHom)).obj
                (R.gen.obj S)).val.obj X)
              { toFun := fun x ↦ x
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
            naturality := fun _ ↦ by apply ModuleCat.hom_ext; ext x; rfl } }
    let T := (condensedRestrictScalars (f.ringHom ≫ g.ringHom)).obj (R.gen.obj S)
    change P.unit.app S ≫ f.genHom.app S ≫
        (condensedRestrictScalars f.ringHom).map (g.genHom.app S) ≫ ι =
      (freeStoneanHomEquiv A S T).symm
        ((condensedRestrictScalarsSectionEquiv (f.ringHom ≫ g.ringHom)
            (R.gen.obj S) ⟨S.compHaus⟩).symm
          (freeStoneanHomEquiv C S (R.gen.obj S) (R.unit.app S)))
    apply (freeStoneanHomEquiv A S T).injective
    rw [Equiv.apply_symm_apply, ← Category.assoc, ← Category.assoc,
      freeStoneanHomEquiv_comp_right, freeStoneanHomEquiv_comp_right]
    have hf := congrArg
      (freeStoneanHomEquiv A S ((condensedRestrictScalars f.ringHom).obj (Q.gen.obj S)))
      (f.unit_comm S)
    rw [Equiv.apply_symm_apply, condensedRestrictScalarsSectionEquiv_symm_apply] at hf
    have hg := congrArg
      (freeStoneanHomEquiv B S ((condensedRestrictScalars g.ringHom).obj (R.gen.obj S)))
      (g.unit_comm S)
    rw [Equiv.apply_symm_apply, condensedRestrictScalarsSectionEquiv_symm_apply] at hg
    dsimp only [Functor.comp_obj]
    rw [hf]
    have hstep1 : (((condensedRestrictScalars f.ringHom).map (g.genHom.app S)).val.app
          ⟨S.compHaus⟩).hom (freeStoneanHomEquiv B S (Q.gen.obj S) (Q.unit.app S)) =
        ((g.genHom.app S).val.app ⟨S.compHaus⟩).hom
          (freeStoneanHomEquiv B S (Q.gen.obj S) (Q.unit.app S)) := rfl
    have hstep2 : ((g.genHom.app S).val.app ⟨S.compHaus⟩).hom
          (freeStoneanHomEquiv B S (Q.gen.obj S) (Q.unit.app S)) =
        freeStoneanHomEquiv B S ((condensedRestrictScalars g.ringHom).obj (R.gen.obj S))
          (Q.unit.app S ≫ g.genHom.app S) :=
      (freeStoneanHomEquiv_comp_right B S (Q.unit.app S) (g.genHom.app S)).symm
    change (ι.val.app ⟨S.compHaus⟩).hom
        ((((condensedRestrictScalars f.ringHom).map (g.genHom.app S)).val.app ⟨S.compHaus⟩).hom
          (freeStoneanHomEquiv B S (Q.gen.obj S) (Q.unit.app S))) = _
    rw [hstep1, hstep2, hg, condensedRestrictScalarsSectionEquiv_symm_apply]
    rfl

end PreAnalyticStructures

/-! ### 3. Complete Analytic Modules and Analytic Completion Functor -/

section CompleteAnalyticModules

variable {A : CondensedRingObj.{u}} (P : PreAnalyticRing.{u} A)

/-- A condensed `A`-module `M` is `P`-complete (`IsCompleteAnalyticMod P M`) if for every
extremally disconnected profinite set `S : Stonean.{u}`, precomposition with `P.unit.app S :
A[S] ⟶ P.gen.obj S` induces a bijection `Hom(P.gen.obj S, M) → Hom(A[S], M)`. -/
def IsCompleteAnalyticMod (M : CondensedModObj.{u} A) : Prop :=
  ∀ S : Stonean.{u}, Function.Bijective (fun f : P.gen.obj S ⟶ M ↦ P.unit.app S ≫ f)

@[simp]
lemma isCompleteAnalyticMod_iff (M : CondensedModObj.{u} A) :
    IsCompleteAnalyticMod P M ↔
      ∀ S : Stonean.{u}, Function.Bijective (fun f : P.gen.obj S ⟶ M ↦ P.unit.app S ≫ f) :=
  Iff.rfl

/-- The `ObjectProperty` of `P`-complete condensed `A`-modules inside `CondensedModObj.{u} A`. -/
def completeAnalyticObjectProperty : ObjectProperty (CondensedModObj.{u} A) :=
  IsCompleteAnalyticMod P

@[simp]
lemma mem_completeAnalyticObjectProperty_iff (M : CondensedModObj.{u} A) :
    completeAnalyticObjectProperty P M ↔ IsCompleteAnalyticMod P M := Iff.rfl

/-- The full subcategory of `P`-complete condensed `A`-modules inside `CondensedModObj.{u} A`. -/
abbrev completeAnalyticFullSubcategory : Type (u + 2) :=
  (completeAnalyticObjectProperty P).FullSubcategory

/-- `completeAnalyticObjectProperty P` is stable under isomorphisms. -/
theorem isCompleteAnalyticMod_of_iso {M N : CondensedModObj.{u} A} (e : M ≅ N)
    (hM : IsCompleteAnalyticMod P M) : IsCompleteAnalyticMod P N := by
  intro S
  have hS := hM S
  let eL : (P.gen.obj S ⟶ N) ≃ (P.gen.obj S ⟶ M) :=
    { toFun := fun f ↦ f ≫ e.inv, invFun := fun f ↦ f ≫ e.hom
      left_inv := fun f ↦ by simp, right_inv := fun f ↦ by simp }
  let eR : ((freeStoneanFunctor A).obj S ⟶ M) ≃ ((freeStoneanFunctor A).obj S ⟶ N) :=
    { toFun := fun g ↦ g ≫ e.hom, invFun := fun g ↦ g ≫ e.inv
      left_inv := fun g ↦ by simp, right_inv := fun g ↦ by simp }
  have hcomp : (fun f : P.gen.obj S ⟶ N ↦ P.unit.app S ≫ f) =
      eR ∘ (fun f : P.gen.obj S ⟶ M ↦ P.unit.app S ≫ f) ∘ eL := by
    funext f; dsimp [eL, eR]; rw [Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
  rw [hcomp]; exact eR.bijective.comp (hS.comp eL.bijective)

/-- `IsCompleteAnalyticMod P` is closed under retracts. -/
theorem isCompleteAnalyticMod_retract {M N : CondensedModObj.{u} A} (r : Retract N M)
    (hM : IsCompleteAnalyticMod P M) : IsCompleteAnalyticMod P N := by
  intro S
  have hS := hM S
  refine ⟨fun f₁ f₂ hf ↦ ?_, fun g ↦ ?_⟩
  · dsimp only at hf
    have hcomp : P.unit.app S ≫ (f₁ ≫ r.i) = P.unit.app S ≫ (f₂ ≫ r.i) := by
      rw [← Category.assoc, ← Category.assoc, hf]
    simpa [Category.assoc, r.retract] using congrArg (· ≫ r.r) (hS.1 hcomp)
  · obtain ⟨f, hf⟩ := hS.2 (g ≫ r.i)
    dsimp only at hf ⊢
    refine ⟨f ≫ r.r, ?_⟩
    rw [← Category.assoc, hf, Category.assoc, r.retract, Category.comp_id]

/-- `IsCompleteAnalyticMod P` is closed under arbitrary small limits. -/
theorem isCompleteAnalyticMod_isLimit {J : Type w} [Category.{v} J]
    {F : J ⥤ CondensedModObj.{u} A} {c : Cone F} (hc : IsLimit c)
    (hF : ∀ j : J, IsCompleteAnalyticMod P (F.obj j)) :
    IsCompleteAnalyticMod P c.pt := by
  intro S
  refine ⟨fun f₁ f₂ hf ↦ hc.hom_ext fun j ↦ (hF j S).1 (by
      dsimp only at hf ⊢; rw [← Category.assoc, ← Category.assoc, hf]), fun g ↦ ?_⟩
  have hcomp (j : J) : ∃ φ : P.gen.obj S ⟶ F.obj j, P.unit.app S ≫ φ = g ≫ c.π.app j :=
    (hF j S).2 (g ≫ c.π.app j)
  let c' : Cone F :=
    { pt := P.gen.obj S
      π :=
        { app := fun j ↦ (hcomp j).choose
          naturality := fun {j₁ j₂} φ ↦ by
            dsimp; rw [Category.id_comp]
            apply (hF j₂ S).1
            dsimp only
            rw [← Category.assoc, (hcomp j₁).choose_spec, Category.assoc, c.w φ,
              (hcomp j₂).choose_spec] } }
  refine ⟨hc.lift c', hc.hom_ext fun j ↦ ?_⟩
  dsimp only; rw [Category.assoc, hc.fac c' j]
  exact (hcomp j).choose_spec

/-- `IsCompleteAnalyticMod P` is closed under finite biproducts. -/
theorem isCompleteAnalyticMod_biproduct {ι : Type w} [Finite ι]
    (F : ι → CondensedModObj.{u} A) [HasBiproduct F]
    (hF : ∀ i : ι, IsCompleteAnalyticMod P (F i)) :
    IsCompleteAnalyticMod P (⨁ F) := by
  have _ := Fintype.ofFinite ι
  exact isCompleteAnalyticMod_isLimit P (biproduct.isLimit F) (fun ⟨i⟩ ↦ hF i)

/-- Extension closure of `IsCompleteAnalyticMod P`: in any short exact sequence
`0 → M₁ → M₂ → M₃ → 0` in `CondensedModObj.{u} A` whose outer terms `M₁, M₃` are `P`-complete
and for which `Ext¹(P.gen.obj S, M₁) = 0` for every `S : Stonean.{u}`, the middle term `M₂`
is also `P`-complete. -/
theorem isCompleteAnalyticMod_of_shortExact
    {sc : ShortComplex (CondensedModObj.{u} A)} (hsc : sc.ShortExact)
    (h₁ : IsCompleteAnalyticMod P sc.X₁) (h₃ : IsCompleteAnalyticMod P sc.X₃)
    (hext : ∀ S : Stonean.{u}, Subsingleton (Abelian.Ext.{u + 1} (P.gen.obj S) sc.X₁ 1)) :
    IsCompleteAnalyticMod P sc.X₂ := by
  intro S
  have h₁S := h₁ S; have h₃S := h₃ S
  have _ := hsc.mono_f
  constructor
  · intro f₁ f₂ hf
    dsimp only at hf
    have hdiff : P.unit.app S ≫ (f₁ - f₂) = 0 := by
      rw [Preadditive.comp_sub, sub_eq_zero]; exact hf
    have hg0 : P.unit.app S ≫ ((f₁ - f₂) ≫ sc.g) = 0 := by
      rw [← Category.assoc, hdiff, Limits.zero_comp]
    have hg : (f₁ - f₂) ≫ sc.g = 0 := h₃S.1 (hg0.trans (Limits.comp_zero).symm)
    obtain ⟨u, hu⟩ := hsc.exact.lift' (f₁ - f₂) hg
    have hu0 : P.unit.app S ≫ u = 0 := by
      rw [← cancel_mono sc.f, Category.assoc, hu, hdiff, Limits.zero_comp]
    have huEq0 : u = 0 := h₁S.1 (hu0.trans (Limits.comp_zero).symm)
    rw [huEq0, Limits.zero_comp] at hu
    exact sub_eq_zero.mp hu.symm
  · intro α
    obtain ⟨w, hw⟩ := h₃S.2 (α ≫ sc.g)
    dsimp only at hw ⊢
    let c₀ : Abelian.Ext.{u + 1} (P.gen.obj S) sc.X₃ 0 := Abelian.Ext.mk₀ w
    have _ := hext S
    have hc0 : c₀.comp hsc.extClass (zero_add 1) = 0 := Subsingleton.elim _ 0
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ (P.gen.obj S) hsc c₀ (zero_add 1) hc0
    let wtilde : P.gen.obj S ⟶ sc.X₂ := Abelian.Ext.addEquiv₀ x₂
    have hwtilde : wtilde ≫ sc.g = w := by
      have h := congrArg Abelian.Ext.addEquiv₀ hx₂
      change Abelian.Ext.addEquiv₀ (x₂.comp (Abelian.Ext.mk₀ sc.g) (add_zero 0)) =
        Abelian.Ext.addEquiv₀ (Abelian.Ext.addEquiv₀.symm w) at h
      rw [TauCeti.ext_addEquiv₀_comp_mk₀, Abelian.Ext.addEquiv₀.apply_symm_apply] at h
      exact h
    have hdiff_g : (α - P.unit.app S ≫ wtilde) ≫ sc.g = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, hwtilde, hw, sub_self]
    obtain ⟨v₀, hv₀⟩ := hsc.exact.lift' (α - P.unit.app S ≫ wtilde) hdiff_g
    obtain ⟨v, hv⟩ := h₁S.2 v₀
    dsimp only at hv
    refine ⟨wtilde + v ≫ sc.f, ?_⟩
    rw [Preadditive.comp_add, ← Category.assoc, hv, hv₀, add_sub_cancel]

private lemma isRightAdjoint_completeAnalytic :
    ((completeAnalyticObjectProperty P).ι).IsRightAdjoint := by
  let eS := CategoryTheory.equivSmallModel.{u + 1, u, u + 1} Stonean.{u}
  let ι : Type (u + 1) := SmallModel.{u + 1, u, u + 1} Stonean.{u}
  let W : MorphismProperty (CondensedModObj.{u} A) :=
    MorphismProperty.ofHoms
      (X := fun S : ι ↦ (freeStoneanFunctor A).obj (eS.inverse.obj S))
      (Y := fun S : ι ↦ P.gen.obj (eS.inverse.obj S))
      (fun S : ι ↦ P.unit.app (eS.inverse.obj S))
  have _ : MorphismProperty.IsSmall.{u + 1} W :=
    MorphismProperty.isSmall_ofHoms.{u + 1, u + 1}
      (fun S : ι ↦ P.unit.app (eS.inverse.obj S))
  have hEqProp : completeAnalyticObjectProperty P = W.isLocal := by
    ext M; constructor
    · rintro hM X Y f ⟨S⟩
      exact (mem_completeAnalyticObjectProperty_iff P M).mp hM (eS.inverse.obj S)
    · intro hloc
      rw [mem_completeAnalyticObjectProperty_iff]
      intro S
      let S' := eS.functor.obj S
      have hbijSmall : Function.Bijective
          (fun g : P.gen.obj (eS.inverse.obj S') ⟶ M ↦ P.unit.app (eS.inverse.obj S') ≫ g) :=
        hloc (P.unit.app (eS.inverse.obj S')) ⟨S'⟩
      let isoFree := (freeStoneanFunctor A).mapIso (eS.unitIso.app S)
      let isoGen := P.gen.mapIso (eS.unitIso.app S)
      have hnat : isoFree.hom ≫ P.unit.app (eS.inverse.obj S') = P.unit.app S ≫ isoGen.hom :=
        P.unit.naturality (eS.unitIso.app S).hom
      have hcomp : (fun g : P.gen.obj S ⟶ M ↦ P.unit.app S ≫ g) =
          (fun h : (freeStoneanFunctor A).obj (eS.inverse.obj S') ⟶ M ↦ isoFree.hom ≫ h) ∘
          (fun h : P.gen.obj (eS.inverse.obj S') ⟶ M ↦ P.unit.app (eS.inverse.obj S') ≫ h) ∘
          (fun g : P.gen.obj S ⟶ M ↦ isoGen.inv ≫ g) := by
        funext g; dsimp
        rw [← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id_assoc]
      change Function.Bijective (fun g : P.gen.obj S ⟶ M ↦ P.unit.app S ≫ g)
      rw [hcomp]
      refine Function.Bijective.comp ?_ (hbijSmall.comp ?_)
      · exact ⟨fun _ _ h ↦ by simpa using congrArg (isoFree.inv ≫ ·) h,
          fun h ↦ ⟨isoFree.inv ≫ h, by simp⟩⟩
      · exact ⟨fun _ _ h ↦ by simpa using congrArg (isoGen.hom ≫ ·) h,
          fun h ↦ ⟨isoGen.hom ≫ h, by simp⟩⟩
  rw [hEqProp]
  let objFam : Stonean.{u} ⊕ Stonean.{u} → CondensedModObj.{u} A :=
    Sum.elim (freeStoneanFunctor A).obj P.gen.obj
  let P_gen : ObjectProperty (CondensedModObj.{u} A) := ObjectProperty.ofObj objFam
  have _ : P_gen.Small.{u + 1} := inferInstance
  have _ : P_gen.EssentiallySmall.{u + 1} := inferInstance
  have _ : IsLocallyPresentable.{u + 1} (CondensedModObj.{u} A) :=
    ⟨⟨Cardinal.aleph0.{u + 1}, ⟨Cardinal.isRegular_aleph0⟩,
      instIsLocallyFinitelyPresentable_condensedModObj A⟩⟩
  have _ : IsAccessibleCategory.{u + 1} (CondensedModObj.{u} A) := inferInstance
  obtain ⟨κ, ⟨hκ⟩, hP⟩ := ObjectProperty.le_isCardinalPresentable.{u + 1} P_gen
  have _ : Fact κ.IsRegular := ⟨hκ⟩
  have hW : ∀ ⦃X Y : CondensedModObj.{u} A⦄ (f : X ⟶ Y), W f →
      IsCardinalPresentable.{u + 1} X κ ∧ IsCardinalPresentable.{u + 1} Y κ := by
    rintro X Y f ⟨S⟩
    exact ⟨hP _ (ObjectProperty.ofObj.mk (Sum.inl (eS.inverse.obj S))),
      hP _ (ObjectProperty.ofObj.mk (Sum.inr (eS.inverse.obj S)))⟩
  exact MorphismProperty.isRightAdjoint_ι_isLocal.{u + 1} W κ hW

/-- The inclusion `(completeAnalyticObjectProperty P).ι : completeAnalyticFullSubcategory P ⥤
CondensedModObj.{u} A` is a right adjoint, admitting analytic completion as a left adjoint. -/
theorem isRightAdjoint_completeAnalytic_inclusion :
    ((completeAnalyticObjectProperty P).ι).IsRightAdjoint :=
  isRightAdjoint_completeAnalytic P

/-- The inclusion `(completeAnalyticObjectProperty P).ι : completeAnalyticFullSubcategory P ⥤
CondensedModObj.{u} A` admits a left adjoint, making `P`-complete condensed `A`-modules a
reflective full subcategory of `CondensedModObj.{u} A`. -/
noncomputable instance completeAnalyticReflective :
    Reflective (completeAnalyticObjectProperty P).ι :=
  have _ := isRightAdjoint_completeAnalytic_inclusion P
  { L := ((completeAnalyticObjectProperty P).ι).leftAdjoint
    adj := Adjunction.ofIsRightAdjoint (completeAnalyticObjectProperty P).ι }

/-- The analytic completion functor `CondensedModObj.{u} A ⥤ CondensedModObj.{u} A`, defined as
the reflector into `completeAnalyticFullSubcategory P` followed by the inclusion. -/
noncomputable def analyticCompletionFunctor :
    CondensedModObj.{u} A ⥤ CondensedModObj.{u} A :=
  reflector (completeAnalyticObjectProperty P).ι ⋙ (completeAnalyticObjectProperty P).ι

lemma analyticCompletionFunctor_def :
    analyticCompletionFunctor P =
      reflector (completeAnalyticObjectProperty P).ι ⋙ (completeAnalyticObjectProperty P).ι := by
  simp only [analyticCompletionFunctor]

/-- The canonical analytic completion unit transformation `𝟭 _ ⟶ analyticCompletionFunctor P`. -/
noncomputable def analyticCompletionUnit :
    𝟭 (CondensedModObj.{u} A) ⟶ analyticCompletionFunctor P :=
  (reflectorAdjunction (completeAnalyticObjectProperty P).ι).unit

lemma analyticCompletionUnit_def :
    analyticCompletionUnit P =
      (reflectorAdjunction (completeAnalyticObjectProperty P).ι).unit ≫
        eqToHom (by rw [analyticCompletionFunctor_def]) := by
  simp only [analyticCompletionUnit]
  exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (eqToHom_refl _ _).symm)

/-- Every analytic completion `(analyticCompletionFunctor P).obj M` is `P`-complete. -/
lemma analyticCompletionFunctor_obj_isComplete (M : CondensedModObj.{u} A) :
    IsCompleteAnalyticMod P ((analyticCompletionFunctor P).obj M) :=
  (completeAnalyticObjectProperty P).prop_ι_obj
    ((reflector (completeAnalyticObjectProperty P).ι).obj M)

/-- Universal property of analytic completion on morphisms into any `P`-complete module `N`. -/
noncomputable def analyticCompletionHomEquivOfIsComplete (M N : CondensedModObj.{u} A)
    (hN : IsCompleteAnalyticMod P N) :
    ((analyticCompletionFunctor P).obj M ⟶ N) ≃ (M ⟶ N) where
  toFun g := (analyticCompletionUnit P).app M ≫ g
  invFun f :=
    (completeAnalyticObjectProperty P).ι.map
      (((reflectorAdjunction (completeAnalyticObjectProperty P).ι).homEquiv M ⟨N, hN⟩).symm f)
  left_inv g := by
    let adj := reflectorAdjunction (completeAnalyticObjectProperty P).ι
    let N' : completeAnalyticFullSubcategory P := ⟨N, hN⟩
    let M' : completeAnalyticFullSubcategory P :=
      (reflector (completeAnalyticObjectProperty P).ι).obj M
    let g0 : (completeAnalyticObjectProperty P).ι.obj M' ⟶
        (completeAnalyticObjectProperty P).ι.obj N' := g
    obtain ⟨g', hg'⟩ := (completeAnalyticObjectProperty P).fullyFaithfulι.map_surjective g0
    have hcomp : adj.unit.app M ≫ (completeAnalyticObjectProperty P).ι.map g' =
        (adj.homEquiv M N') g' := (adj.homEquiv_unit M N' g').symm
    change (completeAnalyticObjectProperty P).ι.map
      ((adj.homEquiv M N').symm (adj.unit.app M ≫ g0)) = g0
    rw [← hg', hcomp, Equiv.symm_apply_apply]
  right_inv f := by
    let adj := reflectorAdjunction (completeAnalyticObjectProperty P).ι
    let N' : completeAnalyticFullSubcategory P := ⟨N, hN⟩
    have h1 := adj.homEquiv_unit M N' ((adj.homEquiv M N').symm f)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm

@[simp]
lemma analyticCompletionHomEquivOfIsComplete_apply (M N : CondensedModObj.{u} A)
    (hN : IsCompleteAnalyticMod P N) (g : (analyticCompletionFunctor P).obj M ⟶ N) :
    analyticCompletionHomEquivOfIsComplete P M N hN g = (analyticCompletionUnit P).app M ≫ g := by
  unfold analyticCompletionHomEquivOfIsComplete
  rfl

@[simp]
lemma analyticCompletionHomEquivOfIsComplete_symm_apply (M N : CondensedModObj.{u} A)
    (hN : IsCompleteAnalyticMod P N) (f : M ⟶ N) :
    (analyticCompletionHomEquivOfIsComplete P M N hN).symm f =
      eqToHom (by rw [analyticCompletionFunctor_def]; rfl) ≫
        (completeAnalyticObjectProperty P).ι.map
          (((reflectorAdjunction (completeAnalyticObjectProperty P).ι).homEquiv M
            ⟨N, (mem_completeAnalyticObjectProperty_iff P N).mpr hN⟩).symm f) := by
  simp only [analyticCompletionHomEquivOfIsComplete]
  exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) (eqToHom_refl _ _).symm)

/-- The reflector adjunction for `completeAnalyticObjectProperty P` is idempotent: both
`(analyticCompletionFunctor P).map ((analyticCompletionUnit P).app M)` and
`(analyticCompletionUnit P).app ((analyticCompletionFunctor P).obj M)` are isomorphisms. -/
theorem analyticCompletion_leftAdjoint_idempotent :
    (reflectorAdjunction (completeAnalyticObjectProperty P).ι).IsIdempotent ∧
      ∀ M : CondensedModObj.{u} A,
        IsIso ((analyticCompletionFunctor P).map ((analyticCompletionUnit P).app M)) ∧
          IsIso ((analyticCompletionUnit P).app ((analyticCompletionFunctor P).obj M)) := by
  let i := (completeAnalyticObjectProperty P).ι
  have _ : (reflectorAdjunction i).IsIdempotent := inferInstance
  refine ⟨inferInstance, fun M ↦ ⟨?_, ?_⟩⟩
  · have _ : IsIso ((reflector i).map ((reflectorAdjunction i).unit.app M)) :=
      Adjunction.instIsIsoMapUnitOfIsIdempotent (reflectorAdjunction i) M
    change IsIso (i.map ((reflector i).map ((reflectorAdjunction i).unit.app M)))
    exact i.map_isIso ((reflector i).map ((reflectorAdjunction i).unit.app M))
  · exact Adjunction.instIsIsoUnitAppObjOfIsIdempotent (reflectorAdjunction i) ((reflector i).obj M)

/-- An object `M` is `P`-complete if and only if its analytic completion unit
`(analyticCompletionUnit P).app M` is an isomorphism. -/
theorem isCompleteAnalyticMod_iff_isIso_unit (M : CondensedModObj.{u} A) :
    IsCompleteAnalyticMod P M ↔ IsIso ((analyticCompletionUnit P).app M) := by
  let i := (completeAnalyticObjectProperty P).ι
  constructor
  · intro hM; exact Functor.essImage.unit_isIso ⟨⟨M, hM⟩, ⟨Iso.refl M⟩⟩
  · intro hIso
    have _ : IsIso ((reflectorAdjunction i).unit.app M) := hIso
    obtain ⟨⟨N, hN⟩, ⟨e⟩⟩ := mem_essImage_of_unit_isSplitMono (i := i) (A := M)
    exact isCompleteAnalyticMod_of_iso P e hN

end CompleteAnalyticModules

/-! ### 4. Trivial, Base-Changed, and Discrete Solid Pre-Analytic Rings -/

section ExamplesAndBaseChange

/-- The trivial pre-analytic ring structure on any condensed ring `A : CondensedRingObj.{u}`, with
`gen := freeStoneanFunctor A` and `unit := 𝟙 _`. Every condensed `A`-module is complete for this
structure. -/
noncomputable def trivialPreAnalyticRing (A : CondensedRingObj.{u}) :
    PreAnalyticRing.{u} A where
  gen := freeStoneanFunctor A
  unit := 𝟙 (freeStoneanFunctor A)

@[simp]
lemma trivialPreAnalyticRing_gen (A : CondensedRingObj.{u}) :
    (trivialPreAnalyticRing A).gen = freeStoneanFunctor A := by
  simp only [trivialPreAnalyticRing]

@[simp]
lemma trivialPreAnalyticRing_unit (A : CondensedRingObj.{u}) :
    (trivialPreAnalyticRing A).unit =
      𝟙 (freeStoneanFunctor A) ≫ eqToHom (by rw [trivialPreAnalyticRing_gen]) := by
  simp only [trivialPreAnalyticRing]
  exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (eqToHom_refl _ _).symm)

/-- Every condensed `A`-module is complete with respect to `trivialPreAnalyticRing A`. -/
lemma isCompleteAnalyticMod_trivialPreAnalyticRing (A : CondensedRingObj.{u})
    (M : CondensedModObj.{u} A) :
    IsCompleteAnalyticMod (trivialPreAnalyticRing A) M := by
  intro S
  change Function.Bijective (fun f : (freeStoneanFunctor A).obj S ⟶ M ↦ 𝟙 _ ≫ f)
  simp only [Category.id_comp]
  exact Function.bijective_id

/-- Higher `Ext¹` vanishing against free `Stonean` generators for `trivialPreAnalyticRing A`. -/
lemma trivialPreAnalyticRing_ext_vanishing (A : CondensedRingObj.{u})
    (S : Stonean.{u}) (M : CondensedModObj.{u} A) :
    Subsingleton (Abelian.Ext.{u + 1} ((trivialPreAnalyticRing A).gen.obj S) M 1) :=
  Abelian.Ext.subsingleton_of_projective ((freeStoneanFunctor A).obj S) M 0

private noncomputable def isoOfHomEquivNat {C : Type*} [Category* C] {X Y : C}
    (e : ∀ Z : C, (X ⟶ Z) ≃ (Y ⟶ Z))
    (hnat : ∀ {Z W : C} (f : X ⟶ Z) (g : Z ⟶ W), e W (f ≫ g) = e Z f ≫ g) : X ≅ Y where
  hom := (e Y).symm (𝟙 Y)
  inv := e X (𝟙 X)
  hom_inv_id := (e X).injective (by rw [hnat, Equiv.apply_symm_apply, Category.id_comp])
  inv_hom_id := by
    have h1 := hnat (𝟙 X) ((e Y).symm (𝟙 Y))
    rw [Category.id_comp, Equiv.apply_symm_apply] at h1
    exact h1.symm

section BaseChangeAndLocalization

private noncomputable def freeStoneanBaseChangeIso {A B : CondensedRingObj.{u}} (φ : A ⟶ B) :
    freeStoneanFunctor A ⋙ condensedExtendScalars φ ≅ freeStoneanFunctor B := by
  let adj := condensedExtendRestrictAdjunction φ
  let eHom (S : Stonean.{u}) (N : CondensedModObj.{u} B) :
      ((condensedExtendScalars φ).obj ((freeStoneanFunctor A).obj S) ⟶ N) ≃
        ((freeStoneanFunctor B).obj S ⟶ N) :=
    (adj.homEquiv ((freeStoneanFunctor A).obj S) N).trans <|
      (freeStoneanHomEquiv A S ((condensedRestrictScalars φ).obj N)).trans <|
      (condensedRestrictScalarsSectionEquiv φ N ⟨S.compHaus⟩).trans
        (freeStoneanHomEquiv B S N).symm
  have hnat (S : Stonean.{u}) {M N : CondensedModObj.{u} B}
      (f : (condensedExtendScalars φ).obj ((freeStoneanFunctor A).obj S) ⟶ M) (g : M ⟶ N) :
      eHom S N (f ≫ g) = eHom S M f ≫ g := by
    apply (freeStoneanHomEquiv B S N).injective; dsimp [eHom]
    rw [freeStoneanHomEquiv_comp_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      adj.homEquiv_naturality_right, freeStoneanHomEquiv_comp_right,
      condensedRestrictScalars_hom_apply]
  let hcomp (S : Stonean.{u}) := isoOfHomEquivNat (eHom S) (hnat S)
  refine NatIso.ofComponents hcomp fun {S T} f ↦ ?_
  have happ (U : Stonean.{u}) (N : CondensedModObj.{u} B) (v : (freeStoneanFunctor B).obj U ⟶ N) :
      condensedRestrictScalarsSectionEquiv φ N ⟨U.compHaus⟩
        (freeStoneanHomEquiv A U ((condensedRestrictScalars φ).obj N)
          (adj.homEquiv _ N ((hcomp U).hom ≫ v))) = freeStoneanHomEquiv B U N v := by
    have h1 := hnat U (hcomp U).hom v
    have h2 : eHom U ((freeStoneanFunctor B).obj U) (hcomp U).hom = 𝟙 _ :=
      (eHom U _).apply_symm_apply (𝟙 _)
    rw [h2, Category.id_comp] at h1
    exact (Equiv.symm_apply_eq (freeStoneanHomEquiv B U N)).mp h1
  apply (adj.homEquiv ((freeStoneanFunctor A).obj S) ((freeStoneanFunctor B).obj T)).injective
  apply (freeStoneanHomEquiv A S _).injective
  apply (condensedRestrictScalarsSectionEquiv φ _ ⟨S.compHaus⟩).injective
  dsimp only [Functor.comp_map]
  rw [adj.homEquiv_naturality_left, freeStoneanHomEquiv_comp_left,
    condensedRestrictScalars_map_apply]
  have hidT : condensedRestrictScalarsSectionEquiv φ ((freeStoneanFunctor B).obj T) ⟨T.compHaus⟩
      (freeStoneanHomEquiv A T ((condensedRestrictScalars φ).obj ((freeStoneanFunctor B).obj T))
        (adj.homEquiv ((freeStoneanFunctor A).obj T) ((freeStoneanFunctor B).obj T)
          ((hcomp T).hom ≫ 𝟙 ((freeStoneanFunctor B).obj T)))) =
      freeStoneanHomEquiv B T ((freeStoneanFunctor B).obj T) (𝟙 ((freeStoneanFunctor B).obj T)) :=
    happ T _ (𝟙 _)
  rw [Category.comp_id ((hcomp T).hom)] at hidT
  change (((condensedModToSheafAddCommGrp B).obj ((freeStoneanFunctor B).obj T)).obj.map
      (Stonean.toCompHaus.map f).op).hom _ = _
  rw [hidT, happ S _ ((freeStoneanFunctor B).map f)]
  exact (freeStoneanHomEquiv_comp_left B f ((freeStoneanFunctor B).obj T) (𝟙 _)).symm.trans
    (congrArg (freeStoneanHomEquiv B S _) (Category.comp_id _))

/-- Base change of a pre-analytic ring `(A, P)` along a condensed ring homomorphism `φ : A ⟶ B`,
given by `S ↦ B ⊗_A P[S]` (`condensedExtendScalars φ`). -/
noncomputable def baseChangePreAnalyticRing {A B : CondensedRingObj.{u}} (φ : A ⟶ B)
    (P : PreAnalyticRing.{u} A) : PreAnalyticRing.{u} B where
  gen := P.gen ⋙ condensedExtendScalars φ
  preservesFiniteCoproducts :=
    let _ : (condensedExtendScalars φ).IsLeftAdjoint :=
      (condensedExtendRestrictAdjunction φ).isLeftAdjoint
    let _ : PreservesFiniteCoproducts (condensedExtendScalars φ) :=
      ⟨fun _ ↦ PreservesFiniteCoproducts.of_preserves_binary_and_initial _ _⟩
    Limits.comp_preservesFiniteCoproducts P.gen (condensedExtendScalars φ)
  unit := (freeStoneanBaseChangeIso φ).inv ≫
    Functor.whiskerRight P.unit (condensedExtendScalars φ)

@[simp]
lemma baseChangePreAnalyticRing_gen {A B : CondensedRingObj.{u}} (φ : A ⟶ B)
    (P : PreAnalyticRing.{u} A) :
    (baseChangePreAnalyticRing φ P).gen = P.gen ⋙ condensedExtendScalars φ := by
  simp only [baseChangePreAnalyticRing]

/-- Compatibility of `(baseChangePreAnalyticRing φ P).unit` at each `S : Stonean.{u}`: it
factors via `(freeStoneanFunctor B).obj S ≅ (condensedExtendScalars φ).obj (A[S])` followed by
`(condensedExtendScalars φ).map (P.unit.app S)`. -/
lemma baseChangePreAnalyticRing_unit_eq {A B : CondensedRingObj.{u}} (φ : A ⟶ B)
    (P : PreAnalyticRing.{u} A) (S : Stonean.{u}) :
    ∃ (e : (freeStoneanFunctor B).obj S ≅
        (condensedExtendScalars φ).obj ((freeStoneanFunctor A).obj S)),
      (baseChangePreAnalyticRing φ P).unit.app S =
        e.hom ≫ (condensedExtendScalars φ).map (P.unit.app S) ≫
          eqToHom (congrArg (fun G : Stonean.{u} ⥤ CondensedModObj.{u} B ↦ G.obj S)
            (baseChangePreAnalyticRing_gen φ P).symm) :=
  ⟨((freeStoneanBaseChangeIso φ).app S).symm, by simp [baseChangePreAnalyticRing]⟩

/-- Canonical naturality lemma linking `freeStoneanBaseChangeIso φ` and Yoneda evaluation. -/
private lemma freeStoneanBaseChangeIso_eval {A B : CondensedRingObj.{u}} (φ : A ⟶ B)
    (S : Stonean.{u}) (N : CondensedModObj.{u} B)
    (v : (freeStoneanFunctor B).obj S ⟶ N) :
    condensedRestrictScalarsSectionEquiv φ N ⟨S.compHaus⟩
      (freeStoneanHomEquiv A S ((condensedRestrictScalars φ).obj N)
        ((condensedExtendRestrictAdjunction φ).homEquiv ((freeStoneanFunctor A).obj S) N
          ((freeStoneanBaseChangeIso φ).hom.app S ≫ v))) =
      freeStoneanHomEquiv B S N v := by
  let adj := condensedExtendRestrictAdjunction φ
  let eHom (U : Stonean.{u}) (M : CondensedModObj.{u} B) :
      ((condensedExtendScalars φ).obj ((freeStoneanFunctor A).obj U) ⟶ M) ≃
        ((freeStoneanFunctor B).obj U ⟶ M) :=
    (adj.homEquiv ((freeStoneanFunctor A).obj U) M).trans <|
      (freeStoneanHomEquiv A U ((condensedRestrictScalars φ).obj M)).trans <|
      (condensedRestrictScalarsSectionEquiv φ M ⟨U.compHaus⟩).trans
        (freeStoneanHomEquiv B U M).symm
  have hnat {M₁ M₂ : CondensedModObj.{u} B}
      (f : (condensedExtendScalars φ).obj ((freeStoneanFunctor A).obj S) ⟶ M₁) (g : M₁ ⟶ M₂) :
      eHom S M₂ (f ≫ g) = eHom S M₁ f ≫ g := by
    apply (freeStoneanHomEquiv B S M₂).injective; dsimp [eHom]
    rw [freeStoneanHomEquiv_comp_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      adj.homEquiv_naturality_right, freeStoneanHomEquiv_comp_right,
      condensedRestrictScalars_hom_apply]
  have hHomEq : (freeStoneanBaseChangeIso φ).hom.app S =
      (eHom S ((freeStoneanFunctor B).obj S)).symm (𝟙 ((freeStoneanFunctor B).obj S)) := rfl
  have h1 := hnat ((freeStoneanBaseChangeIso φ).hom.app S) v
  rw [hHomEq, Equiv.apply_symm_apply, Category.id_comp] at h1
  exact (Equiv.symm_apply_eq (freeStoneanHomEquiv B S N)).mp h1

/-- Canonical morphism of pre-analytic rings `(A, P) ⟶ (B, baseChangePreAnalyticRing φ P)`
induced by `φ : A ⟶ B` via the extension–restriction adjunction unit. -/
noncomputable def baseChangePreAnalyticRingHom {A B : CondensedRingObj.{u}} (φ : A ⟶ B)
    (P : PreAnalyticRing.{u} A) :
    PreAnalyticRingHom P (baseChangePreAnalyticRing φ P) where
  ringHom := φ
  genHom :=
    { app := fun S ↦ (condensedExtendRestrictAdjunction φ).unit.app (P.gen.obj S)
      naturality := fun {S T} f ↦
        (condensedExtendRestrictAdjunction φ).unit.naturality (P.gen.map f) }
  unit_comm := fun S ↦ by
    dsimp only [baseChangePreAnalyticRing]
    change P.unit.app S ≫ (condensedExtendRestrictAdjunction φ).unit.app (P.gen.obj S) =
      (freeStoneanHomEquiv A S
          ((condensedRestrictScalars φ).obj ((condensedExtendScalars φ).obj (P.gen.obj S)))).symm
        ((condensedRestrictScalarsSectionEquiv φ
            ((condensedExtendScalars φ).obj (P.gen.obj S)) ⟨S.compHaus⟩).symm
          (freeStoneanHomEquiv B S ((condensedExtendScalars φ).obj (P.gen.obj S))
            ((freeStoneanBaseChangeIso φ).inv.app S ≫
              (condensedExtendScalars φ).map (P.unit.app S))))
    let N' := (condensedExtendScalars φ).obj (P.gen.obj S)
    apply (freeStoneanHomEquiv A S ((condensedRestrictScalars φ).obj N')).injective
    apply (condensedRestrictScalarsSectionEquiv φ N' ⟨S.compHaus⟩).injective
    have hL : P.unit.app S ≫
          (condensedExtendRestrictAdjunction φ).unit.app (P.gen.obj S) =
        (condensedExtendRestrictAdjunction φ).homEquiv ((freeStoneanFunctor A).obj S) N'
          ((condensedExtendScalars φ).map (P.unit.app S)) := by
      have hnatU := (condensedExtendRestrictAdjunction φ).unit.naturality (P.unit.app S)
      dsimp only [Functor.id_map, Functor.comp_map] at hnatU
      rw [hnatU, (condensedExtendRestrictAdjunction φ).homEquiv_unit]
    have hnat : (freeStoneanBaseChangeIso φ).hom.app S ≫
          ((freeStoneanBaseChangeIso φ).inv.app S ≫
            (condensedExtendScalars φ).map (P.unit.app S)) =
        (condensedExtendScalars φ).map (P.unit.app S) := by
      rw [← Category.assoc, (freeStoneanBaseChangeIso φ).hom_inv_id_app, Category.id_comp]
    have hL0 : condensedRestrictScalarsSectionEquiv φ N' ⟨S.compHaus⟩
        (freeStoneanHomEquiv A S ((condensedRestrictScalars φ).obj N')
          (P.unit.app S ≫
            (condensedExtendRestrictAdjunction φ).unit.app (P.gen.obj S))) =
        freeStoneanHomEquiv B S N'
          ((freeStoneanBaseChangeIso φ).inv.app S ≫
            (condensedExtendScalars φ).map (P.unit.app S)) := by
      rw [hL]
      conv_lhs => rw [← hnat]
      exact freeStoneanBaseChangeIso_eval φ S N'
        ((freeStoneanBaseChangeIso φ).inv.app S ≫ (condensedExtendScalars φ).map (P.unit.app S))
    exact hL0.trans (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])

/-- Compatibility of `IsCompleteAnalyticMod` under base change `baseChangePreAnalyticRing φ P`
along `φ : A ⟶ B`, together with discrete flat localization along `R →+* Localization S` when
`A = discrete R` and `B = discrete (Localization S)`. -/
theorem baseChange_preAnalyticRing_localization
    {A B : CondensedRingObj.{u}} (φ : A ⟶ B) (P : PreAnalyticRing.{u} A)
    (N : CondensedModObj.{u} B) :
    (IsCompleteAnalyticMod (baseChangePreAnalyticRing φ P) N ↔
        IsCompleteAnalyticMod P ((condensedRestrictScalars φ).obj N)) ∧
      (∀ (R : Type (u + 1)) [CommRing R] (S : Submonoid R)
          (L : Type (u + 1)) [CommRing L] [Algebra R L] [IsLocalization S L],
        Module.Flat R L ∧
          IsCompleteAnalyticMod
            (baseChangePreAnalyticRing
              (discreteToCondensedRingFunctor.{u}.map (RingCat.ofHom (algebraMap R L)))
              (trivialPreAnalyticRing _))
            (unitCondensedMod (discreteToCondensedRingFunctor.{u}.obj (RingCat.of L)))) := by
  have hBaseEquiv : ∀ {A B : CondensedRingObj.{u}} (φ : A ⟶ B) (P : PreAnalyticRing.{u} A)
      (N : CondensedModObj.{u} B),
      IsCompleteAnalyticMod (baseChangePreAnalyticRing φ P) N ↔
        IsCompleteAnalyticMod P ((condensedRestrictScalars φ).obj N) := by
    intro A B φ P N
    let adj := condensedExtendRestrictAdjunction φ
    refine forall_congr' fun S ↦ ?_
    let eL := adj.homEquiv (P.gen.obj S) N
    let eR : ((freeStoneanFunctor B).obj S ⟶ N) ≃
        ((freeStoneanFunctor A).obj S ⟶ (condensedRestrictScalars φ).obj N) :=
      { toFun := fun g ↦ adj.homEquiv ((freeStoneanFunctor A).obj S) N
          ((freeStoneanBaseChangeIso φ).hom.app S ≫ g)
        invFun := fun g ↦ (freeStoneanBaseChangeIso φ).inv.app S ≫
          (adj.homEquiv ((freeStoneanFunctor A).obj S) N).symm g
        left_inv := fun g ↦ by
          dsimp
          rw [Equiv.symm_apply_apply, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
        right_inv := fun g ↦ by
          dsimp
          have hid : (freeStoneanBaseChangeIso φ).hom.app S ≫
              (freeStoneanBaseChangeIso φ).inv.app S = 𝟙 _ := Iso.hom_inv_id_app _ S
          have hcomp : (freeStoneanBaseChangeIso φ).hom.app S ≫
              ((freeStoneanBaseChangeIso φ).inv.app S ≫
                (adj.homEquiv ((freeStoneanFunctor A).obj S) N).symm g) =
              (adj.homEquiv ((freeStoneanFunctor A).obj S) N).symm g := by
            rw [← Category.assoc, hid, Category.id_comp]
          rw [hcomp, Equiv.apply_symm_apply] }
    have hsq : (fun f : (condensedExtendScalars φ).obj (P.gen.obj S) ⟶ N ↦
          (baseChangePreAnalyticRing φ P).unit.app S ≫ f) =
        eR.symm ∘ (fun g : P.gen.obj S ⟶ (condensedRestrictScalars φ).obj N ↦
          P.unit.app S ≫ g) ∘ eL := by
      funext f; apply eR.injective
      change eR (((freeStoneanBaseChangeIso φ).inv.app S ≫
          (condensedExtendScalars φ).map (P.unit.app S)) ≫ f) =
        eR (eR.symm (P.unit.app S ≫ eL f))
      rw [eR.apply_symm_apply]; dsimp [eR, eL]
      rw [Category.assoc, ← Category.assoc ((freeStoneanBaseChangeIso φ).hom.app S),
        Iso.hom_inv_id_app, Category.id_comp, adj.homEquiv_naturality_left]
    change Function.Bijective (fun f : (condensedExtendScalars φ).obj (P.gen.obj S) ⟶ N ↦
        (baseChangePreAnalyticRing φ P).unit.app S ≫ f) ↔
      Function.Bijective (fun g : P.gen.obj S ⟶ (condensedRestrictScalars φ).obj N ↦
        P.unit.app S ≫ g)
    rw [hsq]
    exact ⟨fun h ↦ by
      have h1 := (eR.bijective.comp h).comp eL.symm.bijective
      have hEq : (eR ∘ eR.symm ∘ (fun g ↦ P.unit.app S ≫ g) ∘ eL) ∘ eL.symm =
          (fun g ↦ P.unit.app S ≫ g) := by ext g; simp
      rwa [hEq] at h1, fun h ↦ eR.symm.bijective.comp (h.comp eL.bijective)⟩
  refine ⟨hBaseEquiv φ P N, fun R _ S L _ _ _ ↦ ⟨IsLocalization.flat L S, ?_⟩⟩
  let φL := discreteToCondensedRingFunctor.{u}.map (RingCat.ofHom (algebraMap R L))
  exact (hBaseEquiv φL
    (trivialPreAnalyticRing (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R)))
    (unitCondensedMod (discreteToCondensedRingFunctor.{u}.obj (RingCat.of L)))).mpr
    (isCompleteAnalyticMod_trivialPreAnalyticRing _ _)

end BaseChangeAndLocalization

/-! ### 5. Non-Degenerate Concrete Witness -/

/-- Unconditional non-degenerate witness for `PreAnalyticRing`, `IsCompleteAnalyticMod`,
`analyticCompletionFunctor`, and `trivialPreAnalyticRing`: exhibits the discrete condensed ring of
integers `ℤ`, its trivial pre-analytic ring structure `trivialPreAnalyticRing A`, and a nontrivial
complete module `M` (`M(*) ≠ {0}`) on which `analyticCompletionUnit` is an isomorphism. -/
theorem trivialPreAnalyticRing_nondegenerate_witness :
    let R := ULift.{1, 0} ℤ
    let A := discreteToCondensedRingFunctor.{0}.obj (RingCat.of R)
    ∃ M : CondensedModObj.{0} A,
      IsCompleteAnalyticMod (trivialPreAnalyticRing A) M ∧
        IsIso ((analyticCompletionUnit (trivialPreAnalyticRing A)).app M) ∧
        Nontrivial (M.val.obj ⟨CompHaus.of PUnit.{1}⟩) := by
  let R := ULift.{1, 0} ℤ
  let A := discreteToCondensedRingFunctor.{0}.obj (RingCat.of R)
  let eqv := discreteModEquivCondensedModObj.{0} R
  let P := trivialPreAnalyticRing A
  let M₀ : CondensedMod.{0} R :=
    (CondensedMod.LocallyConstant.functor R).obj (ModuleCat.of R R)
  let M := eqv.functor.obj M₀
  have hComp : IsCompleteAnalyticMod P M := isCompleteAnalyticMod_trivialPreAnalyticRing A M
  have hIso : IsIso ((analyticCompletionUnit P).app M) :=
    (isCompleteAnalyticMod_iff_isIso_unit P M).mp hComp
  have hNontriv : Nontrivial (M.val.obj ⟨CompHaus.of PUnit.{1}⟩) := by
    let f0 : M₀.obj.obj ⟨CompHaus.of PUnit.{1}⟩ → M.val.obj ⟨CompHaus.of PUnit.{1}⟩ := fun x ↦
      discreteModEquivCondensedModObjInverseSectionEquiv R M ⟨CompHaus.of PUnit.{1}⟩
        (((eqv.unitIso.app M₀).hom.hom.app ⟨CompHaus.of PUnit.{1}⟩).hom x)
    have hf0_inj : Function.Injective f0 := fun x y hxy ↦ by
      have h1 := (discreteModEquivCondensedModObjInverseSectionEquiv R M _).injective hxy
      have h2 := congrArg ((eqv.unitIso.app M₀).inv.hom.app ⟨CompHaus.of PUnit.{1}⟩).hom h1
      have hinv (z : M₀.obj.obj ⟨CompHaus.of PUnit.{1}⟩) :
          ((eqv.unitIso.app M₀).inv.hom.app ⟨CompHaus.of PUnit.{1}⟩).hom
            (((eqv.unitIso.app M₀).hom.hom.app ⟨CompHaus.of PUnit.{1}⟩).hom z) = z :=
        congrArg (fun (η : M₀ ⟶ M₀) ↦ (η.hom.app ⟨CompHaus.of PUnit.{1}⟩).hom z)
          (eqv.unitIso.hom_inv_id_app M₀)
      rwa [hinv x, hinv y] at h2
    have hNT0 : Nontrivial (M₀.obj.obj ⟨CompHaus.of PUnit.{1}⟩) :=
      ⟨⟨LocallyConstant.const _ (ULift.up (0 : ℤ)),
        LocallyConstant.const _ (ULift.up (1 : ℤ)),
        fun h ↦ zero_ne_one (congrArg (fun f : LocallyConstant (CompHaus.of PUnit.{1}) R ↦
          (f PUnit.unit).down) h)⟩⟩
    exact hf0_inj.nontrivial
  exact ⟨M, hComp, hIso, hNontriv⟩

end ExamplesAndBaseChange

end Condensed.ProfiniteAnalytic
