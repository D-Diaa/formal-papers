/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Condensed.Solid.SolidNullSequenceTensor.SolidCompletedTensor
public import Mathlib.CategoryTheory.MorphismProperty.IsSmall
public import Mathlib.CategoryTheory.Presentable.Basic

import PaperLib.Condensed.Solid.SolidMeasureNullSeqDual.NullSequenceShift
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
import Mathlib.Condensed.Light.Explicit
import Mathlib.Condensed.Light.Small
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Solid Profinite Free Modules, Discrete Abelian Duals, and Reflective Solidification

This module develops the dual-measure presentation and product decompositions of solidified
profinite free abelian groups together with the reflective solidification functor and solid tensor
product on `LightCondAb`, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

## Main definitions

* `PaperLib.Condensed.Solid.discreteAbDual`,
  `PaperLib.Condensed.Solid.discreteAbDualSectionEquiv`,
  `PaperLib.Condensed.Solid.discreteAbDualIsoOfAddEquiv`: the dual condensed abelian group
  `T ↦ Hom_ℤ(M, C(T, ℤ))`, its sectionwise identification, and invariance under `M ≃+ N`.
* `PaperLib.Condensed.Solid.profiniteSolidIsoDiscreteAbDual` and
  `PaperLib.Condensed.Solid.lightProfiniteSolidIsoDiscreteAbDual`: dual presentation of
  `ℤ[X]^\solid` as `discreteAbDual (LocallyConstant X ℤ)` for profinite and light profinite
  spaces.
* `PaperLib.Condensed.Solid.solidFreeProfiniteIsoInfiniteIntProduct` and
  `PaperLib.Condensed.Solid.solidFreeProfiniteIsoFiniteIntProduct`: product decompositions of
  `ℤ[S]^\solid` for light profinite spaces `S` into `∏_ℕ ℤ_disc` (when `Infinite S`) and
  `∏_S ℤ_disc` (when `Finite S`).
* `PaperLib.Condensed.Solid.solidOrthogonalClass`,
  `PaperLib.Condensed.Solid.SolidLightAb`, `PaperLib.Condensed.Solid.solidify`,
  `PaperLib.Condensed.Solid.solidifyAdjunction`, `PaperLib.Condensed.Solid.solidifyUnit`,
  `PaperLib.Condensed.Solid.solidTensorProduct`,
  `PaperLib.Condensed.Solid.solidTensorProductMapIso`,
  `PaperLib.Condensed.Solid.solidifyHomEquiv`, and
  `PaperLib.Condensed.Solid.solidifyIsoOfIsSolid`: genuine left-adjoint solidification and
  completed solid tensor product in `LightCondAb`.

## Main results

* `PaperLib.Condensed.Solid.countable_locallyConstant_int`,
  `PaperLib.Condensed.Solid.countable_chooseBasisIndex_locallyConstant`,
  `PaperLib.Condensed.Solid.infinite_chooseBasisIndex_locallyConstant`, and
  `PaperLib.Condensed.Solid.nonempty_chooseBasisIndex_equiv_nat`: countability and enumeration
  of the Nöbeling basis index of `LocallyConstant S ℤ` for light profinite spaces `S`.
* `PaperLib.Condensed.Solid.sheafToPresheaf_preservesFilteredColimits`,
  `PaperLib.Condensed.Solid.isCardinalPresentable_freeLight`, and
  `PaperLib.Condensed.Solid.isCardinalPresentable_nullSeqPTensorFree`: filtered colimits and
  `ℵ₀`-presentability in `LightCondAb`.
* `PaperLib.Condensed.Solid.solidOrthogonalClass_isLocal_iff_isSolid`,
  `PaperLib.Condensed.Solid.isSolid_solidifyObj`, and
  `PaperLib.Condensed.Solid.isSolid_solidTensorProduct`: equivalence between
  `solidOrthogonalClass`-locality and light solidity, and solidity of solidified tensor products.

## References

* [M. Artin, A. Grothendieck, and J.-L. Verdier, *Séminaire de géométrie algébrique du Bois-Marie
  1963–1964: Théorie des topos et cohomologie étale des schémas (SGA 4), Tome 1*][sga-4-tome-1]
  (1972), Lecture Notes in Mathematics 269, Exposes II--III, doi:10.1007/bfb0081551, Zbl 0234.00007.
* [J. Adámek and J. Rosický, *Locally presentable and accessible categories*][Adamek_Rosicky_1994]
  (1994), London Mathematical Society Lecture Note Series 189, xiv+316, Ch. 1, Theorem 1.39,
  doi:10.1017/cbo9780511600579, ISBN 0-521-42261-2, MR1294136.
* [B. Bhatt and P. Scholze, *The pro-étale topology for schemes*][proetale2015] (2015), De la
  géométrie algébrique aux formes automorphes (I). Une collection d'articles en l'honneur du
  soixantième anniversaire de Gérard Laumon, 99--201, ISBN 978-2-85629-805-3, Zbl 1351.19001.

## Tags

condensed mathematics, solid modules, profinite spaces, Nöbeling theorem, orthogonal reflection
-/

public section

universe u v w

open CategoryTheory Limits Opposite Condensed
open PaperLib.Condensed.AbExactness Condensed.SolidStability
open Condensed.NuclearLiquidSolid MonoidalCategory LightProfinite OnePoint
open scoped Cardinal

namespace PaperLib.Condensed.Solid

noncomputable section

/-! ## Section 1: Discrete Abelian Duals and Solidification of Light Profinite Free Modules -/

section ProfiniteMeasureDual

@[instance_reducible]
private def uliftZModule (A : Type (u + 1)) [AddCommGroup A] : Module (ULift.{u + 1} ℤ) A where
  smul r a := r.down • a
  one_smul a := one_zsmul a
  mul_smul r s a := by
    change (r.down * s.down) • a = r.down • s.down • a
    exact mul_zsmul a r.down s.down
  smul_zero r := smul_zero r.down
  smul_add r a b := smul_add r.down a b
  add_smul r s a := add_zsmul a r.down s.down
  zero_smul a := zero_zsmul a

private def discreteAbDualPresheaf (M : AddCommGrpCat.{u + 1}) :
    CompHaus.{u}ᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} ℤ) where
  obj T :=
    let _ : Module (ULift.{u + 1} ℤ) (M →+ LocallyConstant T.unop ℤ) := uliftZModule _
    ModuleCat.of.{u + 1} (ULift.{u + 1} ℤ) (M →+ LocallyConstant T.unop ℤ)
  map {S T} f :=
    let _ : Module (ULift.{u + 1} ℤ) (M →+ LocallyConstant S.unop ℤ) := uliftZModule _
    let _ : Module (ULift.{u + 1} ℤ) (M →+ LocallyConstant T.unop ℤ) := uliftZModule _
    ModuleCat.ofHom
      { toFun := fun φ ↦
          { toFun := fun m ↦ (φ m).comap f.unop.hom.hom
            map_add' := fun m₁ m₂ ↦ LocallyConstant.ext fun t ↦ by simp
            map_zero' := by simp; rfl }
        map_add' := fun _ _ ↦ AddMonoidHom.ext fun _ ↦ LocallyConstant.ext fun _ ↦ rfl
        map_smul' := fun r φ ↦ AddMonoidHom.ext fun m ↦ LocallyConstant.ext fun t ↦ by
          change r.down • (φ m) (f.unop t) = (r.down • (φ m)) (f.unop t)
          rfl }
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    AddMonoidHom.ext fun _ ↦ LocallyConstant.ext fun _ ↦ rfl
  map_comp _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    AddMonoidHom.ext fun _ ↦ LocallyConstant.ext fun _ ↦ rfl

private def discreteAbDualPresheafIso (M : AddCommGrpCat.{u + 1}) :
    discreteAbDualPresheaf M ⋙ CategoryTheory.forget (ModuleCat.{u + 1} (ULift.{u + 1} ℤ)) ≅
      (discreteRingMod.{u} (ULift.{u + 1} ℤ)).obj ⋙
        forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} ℤ)) AddCommGrpCat.{u + 1} ⋙
        coyoneda.obj (op M) :=
  NatIso.ofComponents
    (fun T ↦
      { hom := ↾fun (φ : M →+ LocallyConstant T.unop ℤ) ↦
          AddCommGrpCat.ofHom
            (X := M)
            (Y := AddCommGrpCat.of.{u + 1} (LocallyConstant T.unop (ULift.{u + 1} ℤ)))
            { toFun := fun m ↦ (φ m).map ULift.up
              map_zero' := LocallyConstant.ext fun t ↦ by
                change ULift.up ((φ 0) t) = ULift.up (0 : ℤ)
                rw [map_zero, LocallyConstant.zero_apply]
              map_add' := fun m₁ m₂ ↦ LocallyConstant.ext fun t ↦ by
                change ULift.up ((φ (m₁ + m₂)) t) = ULift.up ((φ m₁) t) + ULift.up ((φ m₂) t)
                rw [map_add, LocallyConstant.add_apply]
                rfl }
        inv := ↾fun (ψ : M ⟶ AddCommGrpCat.of.{u + 1}
              (LocallyConstant T.unop (ULift.{u + 1} ℤ))) ↦
          { toFun := fun m ↦ (ψ m).map ULift.down
            map_zero' := LocallyConstant.ext fun t ↦ by
              change ((ψ 0).map ULift.down) t = (0 : ℤ)
              rw [map_zero]
              rfl
            map_add' := fun m₁ m₂ ↦ LocallyConstant.ext fun t ↦ by
              change ((ψ (m₁ + m₂)) t).down = ((ψ m₁) t).down + ((ψ m₂) t).down
              rw [map_add, LocallyConstant.add_apply]
              rfl }
        hom_inv_id := by
          ext φ
          exact AddMonoidHom.ext fun _ ↦ LocallyConstant.ext fun _ ↦ rfl
        inv_hom_id := by
          ext ψ
          exact AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦
            LocallyConstant.ext fun _ ↦ rfl })
    (fun {_ _} _ ↦ by
      ext φ
      exact AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦
        LocallyConstant.ext fun _ ↦ rfl)

private lemma discreteAbDualPresheaf_preservesFiniteProducts (M : AddCommGrpCat.{u + 1}) :
    PreservesFiniteProducts
      (discreteAbDualPresheaf M ⋙ CategoryTheory.forget (ModuleCat.{u + 1} (ULift.{u + 1} ℤ))) := by
  have : PreservesFiniteProducts (discreteRingMod.{u} (ULift.{u + 1} ℤ)).obj := inferInstance
  have : PreservesFiniteProducts
      ((discreteRingMod.{u} (ULift.{u + 1} ℤ)).obj ⋙
        forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} ℤ)) AddCommGrpCat.{u + 1} ⋙
        coyoneda.obj (op M)) :=
    comp_preservesFiniteProducts _ _
  exact ⟨fun _ ↦ preservesLimitsOfShape_of_natIso (discreteAbDualPresheafIso M).symm⟩

private lemma discreteAbDualPresheaf_equalizerCondition (M : AddCommGrpCat.{u + 1}) :
    regularTopology.EqualizerCondition
      (discreteAbDualPresheaf M ⋙ CategoryTheory.forget (ModuleCat.{u + 1} (ULift.{u + 1} ℤ))) := by
  refine regularTopology.equalizerCondition_of_natIso (discreteAbDualPresheafIso M).symm ?_
  intro X B π _ c hc
  have hfork : Nonempty (IsLimit (Fork.ofι ((discreteRingMod.{u} (ULift.{u + 1} ℤ)).obj.map π.op)
      (regularTopology.equalizerCondition_w (discreteRingMod.{u} (ULift.{u + 1} ℤ)).obj c))) :=
    Condensed.equalizerCondition (discreteRingMod.{u} (ULift.{u + 1} ℤ)) π c hc
  let G := forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} ℤ)) AddCommGrpCat.{u + 1} ⋙
    coyoneda.obj (op M)
  have hlim : IsLimit (G.mapCone (Fork.ofι ((discreteRingMod.{u} (ULift.{u + 1} ℤ)).obj.map π.op)
      (regularTopology.equalizerCondition_w (discreteRingMod.{u} (ULift.{u + 1} ℤ)).obj c))) :=
    isLimitOfPreserves G hfork.some
  exact ⟨IsLimit.ofIsoLimit
    ((IsLimit.postcomposeHomEquiv (diagramIsoParallelPair _) _).symm hlim)
    (Cone.ext (Iso.refl _) (fun j ↦ by
      cases j with
      | zero => rfl
      | one => rfl))⟩

/-- The dual condensed abelian group `T ↦ Hom_ℤ(M, C(T, ℤ))` in `CondensedAb.{u}` associated
to an abelian group `M : AddCommGrpCat.{u + 1}`. -/
def discreteAbDual (M : AddCommGrpCat.{u + 1}) : CondensedAb.{u} :=
  have : PreservesFiniteProducts
      (discreteAbDualPresheaf M ⋙ CategoryTheory.forget (ModuleCat.{u + 1} (ULift.{u + 1} ℤ))) :=
    discreteAbDualPresheaf_preservesFiniteProducts M
  Condensed.ofSheafForgetCompHaus (discreteAbDualPresheaf M)
    (discreteAbDualPresheaf_equalizerCondition M)

/-- Canonical additive equivalence identifying `T`-sections of `discreteAbDual M` with
`M →+ LocallyConstant T ℤ`. -/
def discreteAbDualSectionEquiv (M : AddCommGrpCat.{u + 1}) (T : CompHaus.{u}) :
    ((discreteAbDual M).obj.obj ⟨T⟩) ≃+ (M →+ LocallyConstant T ℤ) := by
  exact
    { toFun := fun φ ↦ φ
      invFun := fun φ ↦ φ
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- Restriction of sections of `discreteAbDual M` along `f : S ⟶ T` corresponds under
`discreteAbDualSectionEquiv` to precomposition with `f`. -/
@[simp] lemma discreteAbDualSectionEquiv_map {M : AddCommGrpCat.{u + 1}}
    {S T : CompHaus.{u}} (f : S ⟶ T) (φ : (discreteAbDual M).obj.obj ⟨T⟩) (m : M) :
    discreteAbDualSectionEquiv M S ((discreteAbDual M).obj.map f.op φ) m =
      (discreteAbDualSectionEquiv M T φ m).comap f.hom.hom := by
  dsimp [discreteAbDualSectionEquiv, discreteAbDual, discreteAbDualPresheaf]
  rfl

private def discreteAbDualSectionHom {M N : AddCommGrpCat.{u + 1}} (e : M →+ N)
    (T : CompHaus.{u}) : ((discreteAbDual N).obj.obj ⟨T⟩) ⟶ ((discreteAbDual M).obj.obj ⟨T⟩) :=
  let eM := discreteAbDualSectionEquiv M T
  let eN := discreteAbDualSectionEquiv N T
  ModuleCat.ofHom
    { toFun := fun φ ↦ eM.symm ((eN φ).comp e)
      map_add' := fun φ₁ φ₂ ↦ by
        apply eM.injective
        ext m t
        have hR : eM (eM.symm ((eN φ₁).comp e) + eM.symm ((eN φ₂).comp e)) =
            (eN φ₁).comp e + (eN φ₂).comp e := by
          rw [map_add, eM.apply_symm_apply, eM.apply_symm_apply]
        change (eM (eM.symm ((eN (φ₁ + φ₂)).comp e))) m t =
          (eM (eM.symm ((eN φ₁).comp e) + eM.symm ((eN φ₂).comp e))) m t
        rw [eM.apply_symm_apply, hR]
        dsimp [eM, eN, discreteAbDualSectionEquiv, discreteAbDual, discreteAbDualPresheaf]
        rfl
      map_smul' := fun r φ ↦ by
        apply eM.injective
        have hr1 : eN (r • φ) = r.down • eN φ := by
          dsimp [eN, discreteAbDualSectionEquiv, discreteAbDual, discreteAbDualPresheaf]
          rfl
        have hr2 : eM (r • eM.symm ((eN φ).comp e)) = r.down • eM (eM.symm ((eN φ).comp e)) := by
          dsimp [eM, discreteAbDualSectionEquiv, discreteAbDual, discreteAbDualPresheaf]
          rfl
        change eM (eM.symm ((eN (r • φ)).comp e)) = eM (r • eM.symm ((eN φ).comp e))
        rw [eM.apply_symm_apply, hr1, hr2, eM.apply_symm_apply]
        rfl }

/-- Isomorphism `discreteAbDual M ≅ discreteAbDual N` induced by an additive equivalence
`M ≃+ N`. -/
def discreteAbDualIsoOfAddEquiv {M N : AddCommGrpCat.{u + 1}} (e : M ≃+ N) :
    discreteAbDual M ≅ discreteAbDual N := by
  refine (fullyFaithfulSheafToPresheaf _ _).preimageIso <|
    NatIso.ofComponents (fun ⟨T⟩ ↦ ?_) (fun {T₁ T₂} f ↦ ?_)
  · let eM := discreteAbDualSectionEquiv M T
    let eN := discreteAbDualSectionEquiv N T
    exact
      { hom := discreteAbDualSectionHom e.symm.toAddMonoidHom T
        inv := discreteAbDualSectionHom e.toAddMonoidHom T
        hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ by
          apply eM.injective
          change eM (eM.symm ((eN (eN.symm ((eM φ).comp e.symm.toAddMonoidHom))).comp
            e.toAddMonoidHom)) = eM φ
          rw [eM.apply_symm_apply, eN.apply_symm_apply]
          ext m t
          simp
        inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun ψ ↦ by
          apply eN.injective
          change eN (eN.symm ((eM (eM.symm ((eN ψ).comp e.toAddMonoidHom))).comp
            e.symm.toAddMonoidHom)) = eN ψ
          rw [eN.apply_symm_apply, eM.apply_symm_apply]
          ext n t
          simp }
  · refine ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ ?_
    apply (discreteAbDualSectionEquiv N T₂.unop).injective
    ext n t
    dsimp [discreteAbDualSectionEquiv, discreteAbDualSectionHom, discreteAbDual,
      discreteAbDualPresheaf]
    rfl

private lemma lc_sum_apply_int {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → LocallyConstant X ℤ) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  (congrFun (map_sum LocallyConstant.coeFnAddMonoidHom f s) x).trans (Finset.sum_apply x s _)

private def lcDown {T : CompHaus.{u}}
    (x : (discreteRingMod.{u} (ULift.{u + 1} ℤ)).obj.obj ⟨T⟩) : LocallyConstant T ℤ :=
  LocallyConstant.map ULift.down x

private lemma lcDown_add {T : CompHaus.{u}}
    (x₁ x₂ : (discreteRingMod.{u} (ULift.{u + 1} ℤ)).obj.obj ⟨T⟩) :
    lcDown (x₁ + x₂) = lcDown x₁ + lcDown x₂ := by
  ext _; rfl

private def lcUp {T : CompHaus.{u}} (f : LocallyConstant T ℤ) :
    (discreteRingMod.{u} (ULift.{u + 1} ℤ)).obj.obj ⟨T⟩ :=
  f.map ULift.up

private lemma lcUp_add {T : CompHaus.{u}} (f₁ f₂ : LocallyConstant T ℤ) :
    lcUp (f₁ + f₂) = lcUp f₁ + lcUp f₂ := by
  apply LocallyConstant.ext; intro _; rfl

private lemma lcUp_lcDown {T : CompHaus.{u}}
    (y : (discreteRingMod.{u} (ULift.{u + 1} ℤ)).obj.obj ⟨T⟩) :
    lcUp (lcDown y) = y := by
  apply LocallyConstant.ext; intro _; rfl

private lemma lcDown_lcUp {T : CompHaus.{u}} (f : LocallyConstant T ℤ) :
    lcDown (lcUp f) = f := by
  ext _; rfl

private def spanHom {X : ModuleCat.{u + 1} (ULift.{u + 1} ℤ)} (a : X) :
    ModuleCat.of.{u + 1} (ULift.{u + 1} ℤ) (ULift.{u + 1} ℤ) ⟶ X :=
  ModuleCat.ofHom (X := ModuleCat.of.{u + 1} (ULift.{u + 1} ℤ) (ULift.{u + 1} ℤ)) (Y := X)
    (LinearMap.toSpanSingleton (ULift.{u + 1} ℤ) X a)

private lemma spanHom_one {X : ModuleCat.{u + 1} (ULift.{u + 1} ℤ)} (a : X) :
    (spanHom a).hom (1 : ULift.{u + 1} ℤ) = a :=
  X.isModule.one_smul a

private lemma spanHom_comp_one {X Y : ModuleCat.{u + 1} (ULift.{u + 1} ℤ)} (a : X) (f : X ⟶ Y) :
    (spanHom a ≫ f).hom (1 : ULift.{u + 1} ℤ) = f.hom a := by
  change f.hom ((spanHom a).hom (1 : ULift.{u + 1} ℤ)) = f.hom a
  rw [spanHom_one]

private def linearMapOfAddMonoidHom {X Y : ModuleCat.{u + 1} (ULift.{u + 1} ℤ)} (f : X →+ Y) :
    X →ₗ[ULift.{u + 1} ℤ] Y where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    simp only [RingHom.id_apply]
    have hr : r = r.down • (1 : ULift.{u + 1} ℤ) := by
      cases r with | up z => exact ULift.ext (by simp)
    have hX : (spanHom x).hom r = r.down • x := by
      conv_lhs => rw [hr]
      rw [map_zsmul, spanHom_one]
    have hY : (spanHom (f x)).hom r = r.down • f x := by
      conv_lhs => rw [hr]
      rw [map_zsmul, spanHom_one]
    change f ((spanHom x).hom r) = (spanHom (f x)).hom r
    rw [hX, hY, map_zsmul]

private def piDiscreteRingModToDualFun (I : Type u) (T : CompHaus.{u})
    (x : (∏ᶜ fun _ : ULift.{u + 1} I ↦ discreteRingMod (ULift.{u + 1} ℤ)).obj.obj ⟨T⟩) :
    (discreteAbDual (AddCommGrpCat.of.{u + 1} (ULift.{u + 1} (I →₀ ℤ)))).obj.obj ⟨T⟩ :=
  let proj (i : I) := Pi.π (fun _ : ULift.{u + 1} I ↦ discreteRingMod (ULift.{u + 1} ℤ)) ⟨i⟩
  (discreteAbDualSectionEquiv _ T).symm
    { toFun := fun (g : ULift.{u + 1} (I →₀ ℤ)) ↦
        g.down.sum fun i c ↦ c • lcDown ((proj i).hom.app ⟨T⟩ x)
      map_zero' := by simp
      map_add' := fun g₁ g₂ ↦ by
        classical
        change (g₁.down + g₂.down).sum _ = _
        rw [Finsupp.sum_add_index']
        · simp
        · intro _ _ _; rw [add_zsmul] }

private lemma piDiscreteRingModToDualFun_apply (I : Type u) (T : CompHaus.{u})
    (x : (∏ᶜ fun _ : ULift.{u + 1} I ↦ discreteRingMod (ULift.{u + 1} ℤ)).obj.obj ⟨T⟩)
    (g : ULift.{u + 1} (I →₀ ℤ)) :
    discreteAbDualSectionEquiv _ T (piDiscreteRingModToDualFun I T x) g =
      g.down.sum fun i c ↦ c • lcDown
        ((Pi.π (fun _ : ULift.{u + 1} I ↦ discreteRingMod (ULift.{u +
          1} ℤ)) ⟨i⟩).hom.app ⟨T⟩ x) := by
  dsimp [piDiscreteRingModToDualFun, discreteAbDualSectionEquiv]
  rfl

private def piDiscreteRingModCompIso (I : Type u) (T : CompHaus.{u}) :
    ((∏ᶜ fun _ : ULift.{u + 1} I ↦ discreteRingMod (ULift.{u + 1} ℤ)).obj.obj ⟨T⟩) ≅
      ((discreteAbDual (AddCommGrpCat.of.{u + 1} (ULift.{u + 1} (I →₀ ℤ)))).obj.obj ⟨T⟩) := by
  let P : CondensedAb.{u} := ∏ᶜ fun _ : ULift.{u + 1} I ↦ discreteRingMod (ULift.{u + 1} ℤ)
  let M₀ : AddCommGrpCat.{u + 1} := AddCommGrpCat.of.{u + 1} (ULift.{u + 1} (I →₀ ℤ))
  let Q : CondensedAb.{u} := discreteAbDual M₀
  let ev := evalCompHaus (ULift.{u + 1} ℤ) T
  let cP := ev.mapCone
    (limit.cone (Discrete.functor fun _ : ULift.{u + 1} I ↦ discreteRingMod (ULift.{u + 1} ℤ)))
  have hc : IsLimit cP := isLimitOfPreserves ev (limit.isLimit _)
  let proj (i : I) := Pi.π (fun _ : ULift.{u + 1} I ↦ discreteRingMod (ULift.{u + 1} ℤ)) ⟨i⟩
  let eQ := discreteAbDualSectionEquiv M₀ T
  -- Step 1: Forward `ULift ℤ`-linear map from product sections to discrete-dual sections.
  let toDual : (P.obj.obj ⟨T⟩) →ₗ[ULift.{u + 1} ℤ] (Q.obj.obj ⟨T⟩) :=
    linearMapOfAddMonoidHom
      { toFun := piDiscreteRingModToDualFun I T
        map_zero' := by
          apply eQ.injective
          rw [map_zero]
          ext g t
          rw [piDiscreteRingModToDualFun_apply, Finsupp.sum, lc_sum_apply_int]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have h0 : lcDown ((proj i).hom.app ⟨T⟩ 0) = 0 := by rw [map_zero]; rfl
          change (g.down i • lcDown ((proj i).hom.app ⟨T⟩ 0)) t = 0
          rw [h0, smul_zero]
          rfl
        map_add' := fun x₁ x₂ ↦ by
          have hadd : eQ (piDiscreteRingModToDualFun I T x₁ + piDiscreteRingModToDualFun I T x₂) =
              eQ (piDiscreteRingModToDualFun I T x₁) + eQ (piDiscreteRingModToDualFun I T x₂) :=
            map_add eQ _ _
          have h12 (i : I) : lcDown ((proj i).hom.app ⟨T⟩ (x₁ + x₂)) =
              lcDown ((proj i).hom.app ⟨T⟩ x₁) + lcDown ((proj i).hom.app ⟨T⟩ x₂) := by
            rw [map_add, lcDown_add]
          apply eQ.injective
          rw [hadd]
          ext g t
          rw [AddMonoidHom.add_apply, LocallyConstant.add_apply,
            piDiscreteRingModToDualFun_apply, piDiscreteRingModToDualFun_apply,
            piDiscreteRingModToDualFun_apply, Finsupp.sum, Finsupp.sum, Finsupp.sum,
            lc_sum_apply_int, lc_sum_apply_int, lc_sum_apply_int, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [h12 i, smul_add, LocallyConstant.add_apply] }
  -- Step 2: Backward `ULift ℤ`-linear map via limit-cone lifting on basis elements.
  let toCone (φ : Q.obj.obj ⟨T⟩) :
      Cone (Discrete.functor (fun _ : ULift.{u + 1} I ↦ discreteRingMod (ULift.{u + 1} ℤ)) ⋙
        ev) :=
    { pt := ModuleCat.of.{u + 1} (ULift.{u + 1} ℤ) (ULift.{u + 1} ℤ)
      π :=
        { app := fun j ↦
            spanHom (X := ev.obj (discreteRingMod (ULift.{u + 1} ℤ)))
              (lcUp (eQ φ (ULift.up (Finsupp.single j.as.down (1 : ℤ)))))
          naturality := fun {j k} f ↦ by
            cases j; cases k; cases Discrete.eq_of_hom f; rfl } }
  have hfac (ψ : Q.obj.obj ⟨T⟩) (i : I) :
      (ev.map (proj i)).hom ((hc.lift (toCone ψ)).hom (1 : ULift.{u + 1} ℤ)) =
        lcUp (eQ ψ (ULift.up (Finsupp.single i (1 : ℤ)))) :=
    (LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom
      (hc.fac (toCone ψ) (Discrete.mk (ULift.up i)))) (1 : ULift.{u + 1} ℤ)).trans
      (spanHom_one _)
  let fromDualFun (φ : Q.obj.obj ⟨T⟩) : P.obj.obj ⟨T⟩ :=
    (hc.lift (toCone φ)).hom (1 : ULift.{u + 1} ℤ)
  let fromDual : (Q.obj.obj ⟨T⟩) →ₗ[ULift.{u + 1} ℤ] (P.obj.obj ⟨T⟩) :=
    linearMapOfAddMonoidHom
      { toFun := fromDualFun
        map_zero' := by
          let l0 := hc.lift (toCone 0)
          have hEq : l0 = 0 := hc.hom_ext fun ⟨⟨i⟩⟩ ↦ by
            refine ModuleCat.hom_ext <| LinearMap.ext_ring ?_
            have hL : (l0 ≫ cP.π.app ⟨⟨i⟩⟩).hom (1 : ULift.{u + 1} ℤ) =
                (ev.map (proj i)).hom (l0.hom 1) := rfl
            rw [hL, hfac 0 i, map_zero, AddMonoidHom.zero_apply, zero_comp]
            rfl
          exact LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom hEq) (1 : ULift.{u + 1} ℤ)
        map_add' := fun φ₁ φ₂ ↦ by
          let l1 := hc.lift (toCone φ₁)
          let l2 := hc.lift (toCone φ₂)
          let l12 := hc.lift (toCone (φ₁ + φ₂))
          have hEq : l12 = l1 + l2 := hc.hom_ext fun ⟨⟨i⟩⟩ ↦ by
            refine ModuleCat.hom_ext <| LinearMap.ext_ring ?_
            have hL : (l12 ≫ cP.π.app ⟨⟨i⟩⟩).hom (1 : ULift.{u + 1} ℤ) =
                (ev.map (proj i)).hom (l12.hom 1) := rfl
            have hR : ((l1 + l2) ≫ cP.π.app ⟨⟨i⟩⟩).hom (1 : ULift.{u + 1} ℤ) =
                (ev.map (proj i)).hom (l1.hom 1) + (ev.map (proj i)).hom (l2.hom 1) := by
              change (ev.map (proj i)).hom ((l1 + l2).hom 1) = _
              rw [ModuleCat.hom_add, LinearMap.add_apply, map_add]
            rw [hL, hR, hfac (φ₁ + φ₂) i, hfac φ₁ i, hfac φ₂ i, map_add,
              AddMonoidHom.add_apply, lcUp_add]
            rfl
          exact LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom hEq) (1 : ULift.{u + 1} ℤ) }
  -- Step 3: Mutual inverse verification via projection uniqueness and finite basis expansion.
  exact
    { hom := ModuleCat.ofHom toDual
      inv := ModuleCat.ofHom fromDual
      hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        let y' : cP.pt := fromDualFun (piDiscreteRingModToDualFun I T x)
        let x' : cP.pt := x
        have hxy : spanHom (X := cP.pt) y' = spanHom (X := cP.pt) x' :=
          hc.hom_ext fun ⟨⟨i⟩⟩ ↦ by
            refine ModuleCat.hom_ext <| LinearMap.ext_ring ?_
            rw [spanHom_comp_one, spanHom_comp_one]
            change (proj i).hom.app ⟨T⟩ (fromDualFun (piDiscreteRingModToDualFun I T x)) =
              (proj i).hom.app ⟨T⟩ x
            rw [show (proj i).hom.app ⟨T⟩ (fromDualFun _) = _ from hfac _ i,
              piDiscreteRingModToDualFun_apply, Finsupp.sum_single_index (by simp), one_zsmul,
              lcUp_lcDown]
        have h1 := LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom hxy) (1 : ULift.{u + 1} ℤ)
        rw [spanHom_one, spanHom_one] at h1
        exact h1
      inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ by
        apply eQ.injective
        have hg (g : ULift.{u + 1} (I →₀ ℤ)) :
            g = ∑ i ∈ g.down.support, ULift.up (Finsupp.single i (g.down i)) := by
          have h0 : g =
              AddEquiv.ulift.symm (∑ i ∈ g.down.support, Finsupp.single i (g.down i)) := by
            cases g with
            | up g' => exact congrArg ULift.up (Finsupp.sum_single g').symm
          rw [map_sum] at h0
          exact h0
        ext g t
        change (eQ (piDiscreteRingModToDualFun I T (fromDualFun φ)) g) t = ((eQ φ) g) t
        conv_rhs => rw [hg g, map_sum]
        rw [piDiscreteRingModToDualFun_apply, Finsupp.sum, lc_sum_apply_int]
        change _ = (∑ i ∈ g.down.support, eQ φ (ULift.up (Finsupp.single i (g.down i)))) t
        rw [lc_sum_apply_int]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show (proj i).hom.app ⟨T⟩ (fromDualFun φ) = _ from hfac φ i, lcDown_lcUp]
        have hsingle : ULift.up (Finsupp.single i (g.down i)) =
            g.down i • ULift.up (Finsupp.single i (1 : ℤ)) := by
          apply congrArg ULift.up
          ext j
          by_cases hij : i = j <;> simp [hij]
        rw [hsingle, map_zsmul] }

private lemma piDiscreteRingModCompIso_hom_apply (I : Type u) (T : CompHaus.{u})
    (x : (∏ᶜ fun _ : ULift.{u + 1} I ↦ discreteRingMod (ULift.{u + 1} ℤ)).obj.obj ⟨T⟩)
    (g : ULift.{u + 1} (I →₀ ℤ)) :
    discreteAbDualSectionEquiv (AddCommGrpCat.of.{u + 1} (ULift.{u + 1} (I →₀ ℤ))) T
      ((piDiscreteRingModCompIso I T).hom x) g =
      g.down.sum fun i c ↦ c • lcDown
        ((Pi.π (fun _ : ULift.{u + 1} I ↦ discreteRingMod (ULift.{u +
          1} ℤ)) ⟨i⟩).hom.app ⟨T⟩ x) := by
  dsimp [piDiscreteRingModCompIso]
  exact piDiscreteRingModToDualFun_apply I T x g

private def piDiscreteRingModIsoDiscreteAbDualFinsupp (I : Type u) :
    (∏ᶜ fun _ : ULift.{u + 1} I ↦ discreteRingMod (ULift.{u + 1} ℤ)) ≅
      discreteAbDual (AddCommGrpCat.of.{u + 1} (ULift.{u + 1} (I →₀ ℤ))) := by
  let P : CondensedAb.{u} := ∏ᶜ fun _ : ULift.{u + 1} I ↦ discreteRingMod (ULift.{u + 1} ℤ)
  let M₀ : AddCommGrpCat.{u + 1} := AddCommGrpCat.of.{u + 1} (ULift.{u + 1} (I →₀ ℤ))
  let Q : CondensedAb.{u} := discreteAbDual M₀
  refine (fullyFaithfulSheafToPresheaf _ _).preimageIso <|
    NatIso.ofComponents (fun ⟨T⟩ ↦ piDiscreteRingModCompIso I T) (fun {T₁ T₂} f ↦ ?_)
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  apply (discreteAbDualSectionEquiv M₀ T₂.unop).injective
  ext g t
  let proj (i : I) := Pi.π (fun _ : ULift.{u + 1} I ↦ discreteRingMod (ULift.{u + 1} ℤ)) ⟨i⟩
  have hnat (i : I) :
      lcDown ((proj i).hom.app ⟨T₂.unop⟩ (P.obj.map f x)) =
        (lcDown ((proj i).hom.app ⟨T₁.unop⟩ x)).comap f.unop.hom.hom := by
    have hn := CondensedMod.hom_naturality_apply (ULift.{u + 1} ℤ) (proj i) f x
    rw [hn]
    rfl
  change ((discreteAbDualSectionEquiv M₀ T₂.unop)
      ((piDiscreteRingModCompIso I T₂.unop).hom (P.obj.map f x)) g) t =
    ((discreteAbDualSectionEquiv M₀ T₂.unop)
      (Q.obj.map f ((piDiscreteRingModCompIso I T₁.unop).hom x)) g) t
  rw [show Q.obj.map f = (discreteAbDual M₀).obj.map f.unop.op from rfl,
    discreteAbDualSectionEquiv_map, piDiscreteRingModCompIso_hom_apply,
    piDiscreteRingModCompIso_hom_apply, LocallyConstant.coe_comap_apply,
    Finsupp.sum, Finsupp.sum, lc_sum_apply_int, lc_sum_apply_int]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LocallyConstant.smul_apply, LocallyConstant.smul_apply, hnat i]
  rfl

/-- **Dual Presentation of `ℤ[X]^\solid`**: for every profinite space `X : Profinite.{u}`,
`(profiniteSolid (ULift.{u + 1} ℤ)).obj X` is canonically isomorphic in `CondensedAb.{u}` to
`discreteAbDual (AddCommGrpCat.of (ULift.{u + 1} (LocallyConstant X ℤ)))`. -/
def profiniteSolidIsoDiscreteAbDual (X : Profinite.{u}) :
    (profiniteSolid (ULift.{u + 1} ℤ)).obj X ≅
      discreteAbDual (AddCommGrpCat.of.{u + 1} (ULift.{u + 1} (LocallyConstant X ℤ))) :=
  let b := Module.Free.chooseBasis ℤ (LocallyConstant X ℤ)
  let e : AddCommGrpCat.of.{u + 1} (ULift.{u + 1} (LocallyConstant X ℤ)) ≃+
      AddCommGrpCat.of.{u + 1}
        (ULift.{u + 1} (Module.Free.ChooseBasisIndex ℤ (LocallyConstant X ℤ) →₀ ℤ)) :=
    AddEquiv.ulift.trans (b.repr.toAddEquiv.trans AddEquiv.ulift.symm)
  profiniteSolidIsoPiDiscrete (ULift.{u + 1} ℤ) X ≪≫
    piDiscreteRingModIsoDiscreteAbDualFinsupp
      (Module.Free.ChooseBasisIndex ℤ (LocallyConstant X ℤ)) ≪≫
    (discreteAbDualIsoOfAddEquiv e).symm

/-- Light-profinite specialization of `profiniteSolidIsoDiscreteAbDual`. -/
def lightProfiniteSolidIsoDiscreteAbDual (S : LightProfinite.{u}) :
    (profiniteSolid (ULift.{u + 1} ℤ)).obj (lightToProfinite.obj S) ≅
      discreteAbDual (AddCommGrpCat.of.{u + 1} (ULift.{u + 1} (LocallyConstant S ℤ))) :=
  profiniteSolidIsoDiscreteAbDual (lightToProfinite.obj S)

/-- For every light profinite space `S : LightProfinite.{u}`, the abelian group
`LocallyConstant S ℤ` is countable. -/
theorem countable_locallyConstant_int (S : LightProfinite.{u}) :
    Countable (LocallyConstant S ℤ) := by
  let emb : LocallyConstant S ℤ →
      Σ Q : DiscreteQuotient (lightToProfinite.obj S), (Q → ℤ) :=
    fun f ↦ ⟨f.discreteQuotient, f.lift⟩
  have hemb : Function.Injective emb := by
    intro f₁ f₂ h
    have hfun : ∀ {Q₁ Q₂ : DiscreteQuotient (lightToProfinite.obj S)}
        {g₁ : Q₁ → ℤ} {g₂ : Q₂ → ℤ},
        (⟨Q₁, g₁⟩ : Σ Q : DiscreteQuotient (lightToProfinite.obj S), (Q → ℤ)) = ⟨Q₂, g₂⟩ →
          ∀ x : S, g₁ (Q₁.proj x) = g₂ (Q₂.proj x) := by
      intro Q₁ Q₂ g₁ g₂ hEq x
      cases hEq
      rfl
    ext x
    exact hfun h x
  exact Function.Injective.countable hemb

/-- For every light profinite space `S : LightProfinite.{u}`, the Nöbeling basis index of
`LocallyConstant (lightToProfinite.obj S) ℤ` is countable. -/
theorem countable_chooseBasisIndex_locallyConstant (S : LightProfinite.{u}) :
    Countable (Module.Free.ChooseBasisIndex ℤ (LocallyConstant (lightToProfinite.obj S) ℤ)) :=
  have : Countable (LocallyConstant (lightToProfinite.obj S) ℤ) :=
    countable_locallyConstant_int S
  Function.Injective.countable (Module.Free.chooseBasis ℤ
    (LocallyConstant (lightToProfinite.obj S) ℤ)).injective

/-- For every infinite light profinite space `S : LightProfinite.{u}`, the Nöbeling basis index of
`LocallyConstant (lightToProfinite.obj S) ℤ` is infinite. -/
theorem infinite_chooseBasisIndex_locallyConstant (S : LightProfinite.{u}) [Infinite S] :
    Infinite (Module.Free.ChooseBasisIndex ℤ (LocallyConstant (lightToProfinite.obj S) ℤ)) := by
  classical
  let X := lightToProfinite.obj S
  let I := Module.Free.ChooseBasisIndex ℤ (LocallyConstant X ℤ)
  let b := Module.Free.chooseBasis ℤ (LocallyConstant X ℤ)
  by_contra hnot
  have : Finite I := not_infinite_iff_finite.mp hnot
  let Φ : X → (∀ i : I, (b i).discreteQuotient) := fun x i ↦ (b i).discreteQuotient.proj x
  have : Finite (∀ i : I, (b i).discreteQuotient) := Pi.finite
  have : Infinite X := ‹Infinite S›
  obtain ⟨x, y, hne, hxy⟩ := Finite.exists_ne_map_eq_of_infinite Φ
  have hbi : ∀ i : I, (b i) x = (b i) y := fun i ↦ by
    have hi := congr_fun hxy i
    change (b i).discreteQuotient.proj x = (b i).discreteQuotient.proj y at hi
    calc
      (b i) x = (b i).lift ((b i).discreteQuotient.proj x) := rfl
      _ = (b i).lift ((b i).discreteQuotient.proj y) := congrArg (b i).lift hi
      _ = (b i) y := rfl
  have hAll : ∀ f : LocallyConstant X ℤ, f x = f y := fun f ↦ by
    have hlin := b.linearCombination_repr f
    have h1 := congr_arg (fun g : LocallyConstant X ℤ ↦ g x) hlin
    have h2 := congr_arg (fun g : LocallyConstant X ℤ ↦ g y) hlin
    rw [Finsupp.linearCombination_apply, Finsupp.sum, lc_sum_apply_int] at h1
    rw [Finsupp.linearCombination_apply, Finsupp.sum, lc_sum_apply_int] at h2
    rw [← h1, ← h2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((b.repr f i • b i) x) = ((b.repr f i • b i) y)
    rw [LocallyConstant.smul_apply, LocallyConstant.smul_apply, hbi i]
  obtain ⟨C, hC, hxC, hyC⟩ := exists_isClopen_of_totally_separated hne
  let f : LocallyConstant X ℤ :=
    (LocallyConstant.ofIsClopen hC).map (fun t : Fin 2 ↦ (t : ℤ))
  have hfx : f x = 0 := by
    change ((LocallyConstant.ofIsClopen hC x : Fin 2) : ℤ) = 0
    simp [LocallyConstant.ofIsClopen, hxC]
  have hfy : f y = 1 := by
    change ((LocallyConstant.ofIsClopen hC y : Fin 2) : ℤ) = 1
    have hy : y ∉ C := hyC
    simp [LocallyConstant.ofIsClopen, hy]
  have hEq := hAll f
  rw [hfx, hfy] at hEq
  exact zero_ne_one hEq

/-- For every infinite light profinite space `S : LightProfinite.{u}`, the Nöbeling basis index of
`LocallyConstant (lightToProfinite.obj S) ℤ` is countably infinite (`≃ ℕ`). -/
theorem nonempty_chooseBasisIndex_equiv_nat (S : LightProfinite.{u}) [Infinite S] :
    Nonempty (Module.Free.ChooseBasisIndex ℤ (LocallyConstant (lightToProfinite.obj S) ℤ) ≃ ℕ) :=
  have := countable_chooseBasisIndex_locallyConstant S
  have := infinite_chooseBasisIndex_locallyConstant S
  let _ := Encodable.ofCountable
    (Module.Free.ChooseBasisIndex ℤ (LocallyConstant (lightToProfinite.obj S) ℤ))
  ⟨@Denumerable.eqv _ (Denumerable.ofEncodableOfInfinite _)⟩

private def piCondensedEquiv {I : Type v} {J : Type w} (A : CondensedAb.{u}) (e : I ≃ J)
    [HasProduct (fun _ : I ↦ A)] [HasProduct (fun _ : J ↦ A)] :
    (∏ᶜ fun _ : I ↦ A) ≅ (∏ᶜ fun _ : J ↦ A) where
  hom := Pi.lift fun j ↦ Pi.π (fun _ : I ↦ A) (e.symm j)
  inv := Pi.lift fun i ↦ Pi.π (fun _ : J ↦ A) (e i)
  hom_inv_id := limit.hom_ext fun ⟨i⟩ ↦ by simp
  inv_hom_id := limit.hom_ext fun ⟨j⟩ ↦ by simp

/-- For every infinite light profinite space `S : LightProfinite.{u}`, the solidified free
condensed abelian group `ℤ[S]^\solid` is isomorphic to
`∏_{n : ℕ} discreteRingMod (ULift.{u + 1} ℤ)`. -/
def solidFreeProfiniteIsoInfiniteIntProduct (S : LightProfinite.{u}) [Infinite S] :
    (profiniteSolid (ULift.{u + 1} ℤ)).obj (lightToProfinite.obj S) ≅
      ∏ᶜ (fun _ : ℕ ↦ Condensed.SolidStability.discreteRingMod (ULift.{u + 1} ℤ)) :=
  let I := Module.Free.ChooseBasisIndex ℤ (LocallyConstant (lightToProfinite.obj S) ℤ)
  let e : I ≃ ℕ := (nonempty_chooseBasisIndex_equiv_nat S).some
  let _ : HasLimitsOfSize.{0, 0} CondensedAb.{u} :=
    hasLimitsOfSizeShrink.{0, 0, u + 1, u + 1} CondensedAb.{u}
  profiniteSolidIsoPiDiscrete (ULift.{u + 1} ℤ) (lightToProfinite.obj S) ≪≫
    piCondensedEquiv (discreteRingMod (ULift.{u + 1} ℤ)) (Equiv.ulift.{u + 1, u}.trans e)

/-- Finite-space complement: for every finite light profinite space `S : LightProfinite.{u}`,
`ℤ[S]^\solid` is isomorphic to `∏_{s : S} discreteRingMod (ULift.{u + 1} ℤ)`. -/
def solidFreeProfiniteIsoFiniteIntProduct (S : LightProfinite.{u}) [Finite S] :
    (profiniteSolid (ULift.{u + 1} ℤ)).obj (lightToProfinite.obj S) ≅
      ∏ᶜ (fun _ : S ↦ Condensed.SolidStability.discreteRingMod (ULift.{u + 1} ℤ)) := by
  let X := lightToProfinite.obj S
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype X := Fintype.ofFinite S
  let bS : Module.Basis S ℤ (LocallyConstant X ℤ) :=
    { repr :=
        { toFun := fun f ↦ Finsupp.onFinset Finset.univ f fun _ _ ↦ Finset.mem_univ _
          invFun := fun v ↦ ⟨v, IsLocallyConstant.of_discrete _⟩
          left_inv := fun _ ↦ LocallyConstant.ext fun _ ↦ rfl
          right_inv := fun _ ↦ Finsupp.ext fun _ ↦ rfl
          map_add' := fun _ _ ↦ Finsupp.ext fun _ ↦ rfl
          map_smul' := fun _ _ ↦ Finsupp.ext fun _ ↦ rfl } }
  let I := Module.Free.ChooseBasisIndex ℤ (LocallyConstant X ℤ)
  have hcard : (#I : Cardinal.{u}) = #S := by
    have h1 := (Module.Free.chooseBasis ℤ (LocallyConstant X ℤ)).mk_eq_rank
    have h2 := bS.mk_eq_rank
    simp only [Cardinal.lift_id] at h1 h2
    exact h1.trans h2.symm
  let e : I ≃ S := (Cardinal.eq.mp hcard).some
  let _ : HasLimitsOfSize.{u, u} CondensedAb.{u} :=
    hasLimitsOfSizeShrink.{u, u, u + 1, u + 1} CondensedAb.{u}
  exact profiniteSolidIsoPiDiscrete (ULift.{u + 1} ℤ) X ≪≫
    piCondensedEquiv (discreteRingMod (ULift.{u + 1} ℤ)) (Equiv.ulift.{u + 1, u}.trans e)

end ProfiniteMeasureDual

/-! ## Section 2: Filtered Colimits, `ℵ₀`-Presentability, and Reflective Solidification -/

section ReflectiveSolidification

private def lightProdIsoAux (X Y : LightProfinite.{0}) :
    X ⊗ Y ≅ LightProfinite.of (X × Y) :=
  let fst' : LightProfinite.of (X × Y) ⟶ X := ConcreteCategory.ofHom ⟨Prod.fst, continuous_fst⟩
  let snd' : LightProfinite.of (X × Y) ⟶ Y := ConcreteCategory.ofHom ⟨Prod.snd, continuous_snd⟩
  { hom := ConcreteCategory.ofHom
      ⟨fun z ↦ (CartesianMonoidalCategory.fst X Y z, CartesianMonoidalCategory.snd X Y z),
        (CartesianMonoidalCategory.fst X Y).hom.hom.continuous.prodMk
          (CartesianMonoidalCategory.snd X Y).hom.hom.continuous⟩
    inv := CartesianMonoidalCategory.lift fst' snd'
    hom_inv_id := by
      apply CartesianMonoidalCategory.hom_ext <;> (ext z; simp [fst', snd'])
    inv_hom_id := by
      refine ConcreteCategory.hom_ext _ _ fun z ↦ Prod.ext ?_ ?_
      · exact ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_fst fst' snd') z
      · exact ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_snd fst' snd') z }

private def freeTensorIsoAux (X Y : LightProfinite.{0}) :
    (LightCondensed.free ℤ).obj X.toCondensed ⊗ (LightCondensed.free ℤ).obj Y.toCondensed ≅
      (LightCondensed.free ℤ).obj (LightProfinite.of (X × Y)).toCondensed :=
  Functor.Monoidal.μIso (LightCondensed.free ℤ) X.toCondensed Y.toCondensed ≪≫
    (LightCondensed.free ℤ).mapIso (Functor.Monoidal.μIso lightProfiniteToLightCondSet X Y) ≪≫
    (LightCondensed.free ℤ).mapIso (lightProfiniteToLightCondSet.mapIso (lightProdIsoAux X Y))

attribute [local instance] Cardinal.fact_isRegular_aleph0

private lemma colimMap_comp_colimitObjIso_inv {J : Type} [SmallCategory J]
    (G : J ⥤ LightProfinite.{0}ᵒᵖ ⥤ ModuleCat.{0} ℤ) {A B : LightProfinite.{0}ᵒᵖ} (u : A ⟶ B) :
    colimMap
        { app := fun j ↦ (G.obj j).map u
          naturality := fun _ _ f ↦ ((G.map f).naturality u).symm } ≫
      (colimitObjIsoColimitCompEvaluation G B).inv =
    (colimitObjIsoColimitCompEvaluation G A).inv ≫ (colimit G).map u := by
  apply colimit.hom_ext
  intro j
  simp [colimitObjIsoColimitCompEvaluation]

private lemma colimit_presheaf_preservesFiniteProducts {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ LightCondAb) (c : Cocone (F ⋙ sheafToPresheaf _ _)) (hc : IsColimit c) :
    PreservesFiniteProducts c.pt := by
  let G := F ⋙ sheafToPresheaf (coherentTopology LightProfinite.{0}) (ModuleCat.{0} ℤ)
  have he : c.pt ≅ colimit G := hc.coconePointUniqueUpToIso (colimit.isColimit G)
  have hcol : PreservesFiniteProducts (colimit G) := by
    refine ⟨fun n ↦ ⟨fun {K} ↦ ⟨fun {s} hs ↦ ⟨?_⟩⟩⟩⟩
    let D : Discrete (Fin n) ⥤ (J ⥤ ModuleCat.{0} ℤ) :=
      Discrete.functor fun i ↦ G ⋙ (evaluation _ _).obj (K.obj ⟨i⟩)
    let coneObj : J ⥤ ModuleCat.{0} ℤ := G ⋙ (evaluation _ _).obj s.pt
    let coneFun : Cone D :=
      { pt := coneObj
        π :=
          { app := fun ⟨i⟩ ↦
              { app := fun j ↦ (G.obj j).map (s.π.app ⟨i⟩)
                naturality := fun _ _ f ↦ ((G.map f).naturality (s.π.app ⟨i⟩)).symm }
            naturality := fun {i₁ i₂} u ↦ by
              cases i₁; cases i₂; cases Discrete.eq_of_hom u; simp } }
    have hlim_fun : IsLimit coneFun := by
      refine evaluationJointlyReflectsLimits _ fun j ↦ ?_
      have : PreservesLimitsOfShape (Discrete (Fin n)) (F.obj j).obj :=
        PreservesFiniteProducts.preserves n
      have hj : IsLimit ((G.obj j).mapCone s) := isLimitOfPreserves (F.obj j).obj hs
      let eJ : K ⋙ G.obj j ≅ D ⋙ (evaluation J (ModuleCat.{0} ℤ)).obj j :=
        Discrete.natIso fun ⟨i⟩ ↦ Iso.refl ((G.obj j).obj (K.obj ⟨i⟩))
      have hpost := (IsLimit.postcomposeHomEquiv eJ _).symm hj
      refine IsLimit.ofIsoLimit hpost (Cone.ext (Iso.refl _) fun ⟨i⟩ ↦ ?_)
      simp [coneFun, coneObj, D, eJ]
    have hcolim_lim : IsLimit (colim.mapCone coneFun) :=
      isLimitOfPreserves (colim : (J ⥤ ModuleCat.{0} ℤ) ⥤ ModuleCat.{0} ℤ) hlim_fun
    let eDiag : D ⋙ colim ≅ K ⋙ colimit G :=
      Discrete.natIso fun ⟨i⟩ ↦ (colimitObjIsoColimitCompEvaluation G (K.obj ⟨i⟩)).symm
    have hpost := (IsLimit.postcomposeHomEquiv eDiag _).symm hcolim_lim
    refine IsLimit.ofIsoLimit hpost
      (Cone.ext (colimitObjIsoColimitCompEvaluation G s.pt).symm fun ⟨i⟩ ↦ ?_)
    dsimp [coneFun, coneObj, D, eDiag]
    exact colimMap_comp_colimitObjIso_inv G (s.π.app ⟨i⟩)
  exact ⟨fun _ ↦ preservesLimitsOfShape_of_natIso he.symm (F := colimit G)⟩

private lemma colimit_presheaf_equalizerCondition {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ LightCondAb) (c : Cocone (F ⋙ sheafToPresheaf _ _)) (hc : IsColimit c) :
    regularTopology.EqualizerCondition c.pt := by
  let G := F ⋙ sheafToPresheaf (coherentTopology LightProfinite.{0}) (ModuleCat.{0} ℤ)
  have he : c.pt ≅ colimit G := hc.coconePointUniqueUpToIso (colimit.isColimit G)
  refine regularTopology.equalizerCondition_of_natIso he.symm ?_
  intro X B π _ p hp
  let fx : (G ⋙ (evaluation _ _).obj ⟨X⟩) ⟶ (G ⋙ (evaluation _ _).obj ⟨p.pt⟩) :=
    { app := fun j ↦ (G.obj j).map p.fst.op
      naturality := fun _ _ f ↦ ((G.map f).naturality p.fst.op).symm }
  let gx : (G ⋙ (evaluation _ _).obj ⟨X⟩) ⟶ (G ⋙ (evaluation _ _).obj ⟨p.pt⟩) :=
    { app := fun j ↦ (G.obj j).map p.snd.op
      naturality := fun _ _ f ↦ ((G.map f).naturality p.snd.op).symm }
  let D : WalkingParallelPair ⥤ (J ⥤ ModuleCat.{0} ℤ) := parallelPair fx gx
  let coneObj : J ⥤ ModuleCat.{0} ℤ := G ⋙ (evaluation _ _).obj ⟨B⟩
  let coneι : coneObj ⟶ (G ⋙ (evaluation _ _).obj ⟨X⟩) :=
    { app := fun j ↦ (G.obj j).map π.op
      naturality := fun _ _ f ↦ ((G.map f).naturality π.op).symm }
  have hw : coneι ≫ fx = coneι ≫ gx :=
    NatTrans.ext (funext fun j ↦ regularTopology.equalizerCondition_w (G.obj j) p)
  let fk : Fork fx gx := Fork.ofι coneι hw
  have hlim_fun : IsLimit fk := by
    refine evaluationJointlyReflectsLimits _ fun j ↦ ?_
    have hj : Nonempty (IsLimit (Fork.ofι ((G.obj j).map π.op)
        (regularTopology.equalizerCondition_w (G.obj j) p))) :=
      LightCondensed.equalizerCondition (F.obj j) π p hp
    let eJ : parallelPair ((G.obj j).map p.fst.op) ((G.obj j).map p.snd.op) ≅
        D ⋙ (evaluation J (ModuleCat.{0} ℤ)).obj j :=
      parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp [D, fx]) (by simp [D, gx])
    have hpost := (IsLimit.postcomposeHomEquiv eJ _).symm hj.some
    refine IsLimit.ofIsoLimit hpost (Cone.ext (Iso.refl _) fun k ↦ ?_)
    cases k with
    | zero => simp [fk, coneι, coneObj, fx, eJ]
    | one => simp [fk, coneι, coneObj, fx, eJ]
  have hcolim_lim : IsLimit (colim.mapCone fk) :=
    isLimitOfPreserves (colim : (J ⥤ ModuleCat.{0} ℤ) ⥤ ModuleCat.{0} ℤ) hlim_fun
  let eDiag : D ⋙ colim ≅ parallelPair ((colimit G).map p.fst.op) ((colimit G).map p.snd.op) :=
    parallelPair.ext
      (colimitObjIsoColimitCompEvaluation G ⟨X⟩).symm
      (colimitObjIsoColimitCompEvaluation G ⟨p.pt⟩).symm
      (colimMap_comp_colimitObjIso_inv G p.fst.op)
      (colimMap_comp_colimitObjIso_inv G p.snd.op)
  have hpost := (IsLimit.postcomposeHomEquiv eDiag _).symm hcolim_lim
  refine ⟨IsLimit.ofIsoLimit hpost (Cone.ext (colimitObjIsoColimitCompEvaluation G ⟨B⟩).symm
    fun k ↦ ?_)⟩
  cases k with
  | zero =>
    dsimp [fk, coneι, coneObj, D, eDiag]
    exact colimMap_comp_colimitObjIso_inv G π.op
  | one =>
    dsimp [fk, coneι, coneObj, D, eDiag]
    have h1 := colimMap_comp_colimitObjIso_inv G π.op
    have h2 := colimMap_comp_colimitObjIso_inv G p.fst.op
    have hcomp : colimMap (coneι ≫ fx) = colimMap coneι ≫ colimMap fx :=
      Functor.map_comp colim coneι fx
    change colimMap (coneι ≫ fx) ≫ (colimitObjIsoColimitCompEvaluation G ⟨p.pt⟩).inv =
      (colimitObjIsoColimitCompEvaluation G ⟨B⟩).inv ≫
        ((colimit G).map π.op ≫ (colimit G).map p.fst.op)
    rw [hcomp, Category.assoc, h2, ← Category.assoc, h1, Category.assoc]

/-- The sheaf-to-presheaf forgetful functor on `LightCondAb` preserves all small filtered
colimits. -/
theorem sheafToPresheaf_preservesFilteredColimits :
    PreservesFilteredColimitsOfSize.{0, 0}
      (sheafToPresheaf (coherentTopology LightProfinite.{0}) (ModuleCat.{0} ℤ)) := by
  refine ⟨fun J _ _ ↦ ⟨fun {F} ↦ ?_⟩⟩
  let _ : CreatesColimit F
      (sheafToPresheaf (coherentTopology LightProfinite.{0}) (ModuleCat.{0} ℤ)) :=
    Sheaf.createsColimitOfIsSheaf F fun c hc ↦ by
      rw [Presheaf.isSheaf_iff_preservesFiniteProducts_and_equalizerCondition]
      exact ⟨colimit_presheaf_preservesFiniteProducts F c hc,
        colimit_presheaf_equalizerCondition F c hc⟩
  exact preservesColimit_of_createsColimit_and_hasColimit F
    (sheafToPresheaf (coherentTopology LightProfinite.{0}) (ModuleCat.{0} ℤ))

/-- Every free light condensed abelian group `ℤ[S]` on a light profinite space `S` is
`ℵ₀`-presentable (finitely presentable) in `LightCondAb`. -/
theorem isCardinalPresentable_freeLight (S : LightProfinite.{0}) :
    IsCardinalPresentable.{0} ((LightCondensed.free ℤ).obj S.toCondensed) ℵ₀ := by
  change IsFinitelyPresentable.{0} ((LightCondensed.free ℤ).obj S.toCondensed)
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  have : PreservesFilteredColimitsOfSize.{0, 0}
      (sheafToPresheaf (coherentTopology LightProfinite.{0}) (ModuleCat.{0} ℤ)) :=
    sheafToPresheaf_preservesFilteredColimits
  have hnat :
      coyoneda.obj (op ((LightCondensed.free ℤ).obj S.toCondensed)) ≅
        sheafToPresheaf (coherentTopology LightProfinite.{0}) (ModuleCat.{0} ℤ) ⋙
          (evaluation _ _).obj ⟨S⟩ ⋙ CategoryTheory.forget (ModuleCat.{0} ℤ) ⋙
          uliftFunctor.{1, 0} :=
    NatIso.ofComponents
      (fun M ↦ ((freeLightCondModAdjunctionHomEquiv S M).trans Equiv.ulift.symm).toIso)
      (fun {M N} f ↦ by
        ext g
        exact congrArg ULift.up (freeLightCondModAdjunctionHomEquiv_comp_right S g f))
  exact ⟨fun _ _ _ ↦ preservesColimitsOfShape_of_natIso hnat.symm⟩

/-- For every light profinite space `S`, the tensor product `lightNullSeqGenerator ⊗ ℤ[S]` is
`ℵ₀`-presentable in `LightCondAb`. -/
theorem isCardinalPresentable_nullSeqPTensorFree (S : LightProfinite.{0}) :
    IsCardinalPresentable.{0}
      (lightNullSeqGenerator ⊗ (LightCondensed.free ℤ).obj S.toCondensed) ℵ₀ := by
  have : IsCardinalPresentable.{0}
      ((LightCondensed.free ℤ).obj (LightProfinite.of ((ℕ∪{∞}) × S)).toCondensed) ℵ₀ :=
    isCardinalPresentable_freeLight (LightProfinite.of ((ℕ∪{∞}) × S))
  let ret : Retract (lightNullSeqGenerator ⊗ (LightCondensed.free ℤ).obj S.toCondensed)
      ((LightCondensed.free ℤ).obj (LightProfinite.of ((ℕ∪{∞}) × S)).toCondensed) :=
    { i := (lightNullSeqGeneratorRetract.i ▷ (LightCondensed.free ℤ).obj S.toCondensed) ≫
        (freeTensorIsoAux (ℕ∪{∞}) S).hom
      r := (freeTensorIsoAux (ℕ∪{∞}) S).inv ≫
        (lightNullSeqGeneratorRetract.r ▷ (LightCondensed.free ℤ).obj S.toCondensed)
      retract := by
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
          lightNullSeqGeneratorRetract.retract, id_whiskerRight] }
  exact ret.isCardinalPresentable ℵ₀

/-- The small generating class of morphisms `(1 - shift) ▷ ℤ[S]` indexed by a small model of
`LightProfinite.{0}` whose orthogonal objects are precisely the light-solid condensed abelian
groups. -/
def solidOrthogonalClass : MorphismProperty LightCondAb :=
  MorphismProperty.ofHoms fun S : SmallModel.{0} LightProfinite.{0} ↦
    oneSubNullSeqShift ▷
      (LightCondensed.free ℤ).obj
        ((equivSmallModel.{0} LightProfinite.{0}).inverse.obj S).toCondensed

/-- Smallness of the generating orthogonal class `solidOrthogonalClass`. -/
instance solidOrthogonalClass_isSmall : MorphismProperty.IsSmall.{0} solidOrthogonalClass := by
  dsimp only [solidOrthogonalClass]
  infer_instance

/-- Orthogonality to `solidOrthogonalClass` coincides with the light solidity predicate `IsSolid`.
-/
theorem solidOrthogonalClass_isLocal_iff_isSolid (M : LightCondAb) :
    solidOrthogonalClass.isLocal M ↔ IsSolid M := by
  rw [isSolid_iff_bijective_precomp]
  constructor
  · intro hLoc S
    let S' : SmallModel.{0} LightProfinite.{0} :=
      (equivSmallModel.{0} LightProfinite.{0}).functor.obj S
    let eS : ((equivSmallModel.{0} LightProfinite.{0}).inverse.obj S') ≅ S :=
      ((equivSmallModel.{0} LightProfinite.{0}).unitIso.app S).symm
    let eF : (LightCondensed.free ℤ).obj
          ((equivSmallModel.{0} LightProfinite.{0}).inverse.obj S').toCondensed ≅
        (LightCondensed.free ℤ).obj S.toCondensed :=
      (LightCondensed.free ℤ).mapIso (lightProfiniteToLightCondSet.mapIso eS)
    let ePF : lightNullSeqGenerator ⊗ (LightCondensed.free ℤ).obj
          ((equivSmallModel.{0} LightProfinite.{0}).inverse.obj S').toCondensed ≅
        lightNullSeqGenerator ⊗ (LightCondensed.free ℤ).obj S.toCondensed :=
      whiskerLeftIso lightNullSeqGenerator eF
    have hbij' : Function.Bijective
        (fun g : lightNullSeqGenerator ⊗ (LightCondensed.free ℤ).obj
            ((equivSmallModel.{0} LightProfinite.{0}).inverse.obj S').toCondensed ⟶ M ↦
          (oneSubNullSeqShift ▷ (LightCondensed.free ℤ).obj
            ((equivSmallModel.{0} LightProfinite.{0}).inverse.obj S').toCondensed) ≫ g) :=
      hLoc _ ⟨S'⟩
    have hcomm :
        ePF.hom ≫ (oneSubNullSeqShift ▷ (LightCondensed.free ℤ).obj S.toCondensed) =
          (oneSubNullSeqShift ▷ (LightCondensed.free ℤ).obj
            ((equivSmallModel.{0} LightProfinite.{0}).inverse.obj S').toCondensed) ≫ ePF.hom := by
      dsimp [ePF]
      rw [whiskerLeftIso_hom, MonoidalCategory.whisker_exchange]
    constructor
    · intro g₁ g₂ hEq
      dsimp only at hEq
      have h1 : ePF.hom ≫ g₁ = ePF.hom ≫ g₂ := hbij'.1 (by
        dsimp only
        rw [← Category.assoc, ← hcomm, Category.assoc, hEq,
          ← Category.assoc, hcomm, Category.assoc])
      exact (cancel_epi ePF.hom).mp h1
    · intro g
      obtain ⟨k, hk⟩ := hbij'.2 (ePF.hom ≫ g)
      dsimp only at hk
      refine ⟨ePF.inv ≫ k, ?_⟩
      apply (cancel_epi ePF.hom).mp
      rw [← Category.assoc, hcomm, Category.assoc, Iso.hom_inv_id_assoc, hk]
  · intro hShift X Y f hf
    rcases hf with ⟨S'⟩
    exact hShift ((equivSmallModel.{0} LightProfinite.{0}).inverse.obj S')

/-- The full subcategory inclusion of light-solid condensed abelian groups into `LightCondAb`
admits a genuine left adjoint (solidification). -/
instance isRightAdjoint_solidOrthogonalClass_isLocal_ι :
    solidOrthogonalClass.isLocal.ι.IsRightAdjoint := by
  let _ : HasColimitsOfSize.{0, 0} LightCondAb := IsGrothendieckAbelian.hasColimits LightCondAb
  refine MorphismProperty.isRightAdjoint_ι_isLocal (W := solidOrthogonalClass) ℵ₀ ?_
  intro X Y f hf
  rcases hf with ⟨S'⟩
  have hP := isCardinalPresentable_nullSeqPTensorFree
    ((equivSmallModel.{0} LightProfinite.{0}).inverse.obj S')
  exact ⟨hP, hP⟩

/-- The full subcategory of light-solid condensed abelian groups. -/
abbrev SolidLightAb : Type 1 :=
  solidOrthogonalClass.isLocal.FullSubcategory

/-- The left-adjoint solidification functor `(-)^■ : LightCondAb ⥤ SolidLightAb`. -/
def solidify : LightCondAb ⥤ SolidLightAb :=
  solidOrthogonalClass.isLocal.ι.leftAdjoint

/-- The adjunction `solidify ⊣ solidOrthogonalClass.isLocal.ι`. -/
def solidifyAdjunction : solidify ⊣ solidOrthogonalClass.isLocal.ι :=
  Adjunction.ofIsRightAdjoint solidOrthogonalClass.isLocal.ι

/-- The solidification unit `A ⟶ A^■` in `LightCondAb`. -/
def solidifyUnit (A : LightCondAb) :
    A ⟶ solidOrthogonalClass.isLocal.ι.obj (solidify.obj A) :=
  solidifyAdjunction.unit.app A

/-- The completed solid tensor product `A ⊗^■ B := (A ⊗ B)^■` viewed in `LightCondAb`. -/
def solidTensorProduct (A B : LightCondAb) : LightCondAb :=
  solidOrthogonalClass.isLocal.ι.obj (solidify.obj (A ⊗ B))

/-- Definitional unfolding lemma for `solidTensorProduct`. -/
lemma solidTensorProduct_def (A B : LightCondAb) :
    solidTensorProduct A B = solidOrthogonalClass.isLocal.ι.obj (solidify.obj (A ⊗ B)) := by
  rfl

/-- Functoriality of the completed solid tensor product on isomorphisms. -/
def solidTensorProductMapIso {A A' B B' : LightCondAb} (e₁ : A ≅ A') (e₂ : B ≅ B') :
    solidTensorProduct A B ≅ solidTensorProduct A' B' :=
  solidOrthogonalClass.isLocal.ι.mapIso (solidify.mapIso (tensorIso e₁ e₂))

/-- Every solidified object `A^■` is light-solid. -/
theorem isSolid_solidifyObj (A : LightCondAb) :
    IsSolid (solidOrthogonalClass.isLocal.ι.obj (solidify.obj A)) :=
  (solidOrthogonalClass_isLocal_iff_isSolid _).mp (solidify.obj A).property

/-- Every completed solid tensor product `A ⊗^■ B` is light-solid. -/
theorem isSolid_solidTensorProduct (A B : LightCondAb) :
    IsSolid (solidTensorProduct A B) :=
  isSolid_solidifyObj (A ⊗ B)

/-- Universal property of solidification: morphisms out of `A^■` into a light-solid object `M`
correspond naturally to morphisms `A ⟶ M`. -/
def solidifyHomEquiv (A : LightCondAb) {M : LightCondAb} (hM : IsSolid M) :
    (solidOrthogonalClass.isLocal.ι.obj (solidify.obj A) ⟶ M) ≃ (A ⟶ M) :=
  let M' : SolidLightAb := ⟨M, (solidOrthogonalClass_isLocal_iff_isSolid M).mpr hM⟩
  ((ObjectProperty.fullyFaithfulι _).homEquiv (X := solidify.obj A) (Y := M')).symm.trans
    (solidifyAdjunction.homEquiv A M')

/-- The equivalence `solidifyHomEquiv` sends `g : A^■ ⟶ M` to `solidifyUnit A ≫ g`. -/
lemma solidifyHomEquiv_apply (A : LightCondAb) {M : LightCondAb} (hM : IsSolid M)
    (g : solidOrthogonalClass.isLocal.ι.obj (solidify.obj A) ⟶ M) :
    solidifyHomEquiv A hM g = solidifyUnit A ≫ g := by
  dsimp [solidifyHomEquiv, solidifyUnit]
  rw [Adjunction.homEquiv_unit]
  rfl

/-- Precomposing the unique solidification extension `(solidifyHomEquiv A hM).symm f` with
`solidifyUnit A` recovers `f : A ⟶ M`. -/
lemma solidifyUnit_comp_solidifyHomEquiv_symm (A : LightCondAb) {M : LightCondAb}
    (hM : IsSolid M) (f : A ⟶ M) :
    solidifyUnit A ≫ (solidifyHomEquiv A hM).symm f = f := by
  rw [← solidifyHomEquiv_apply A hM]
  exact (solidifyHomEquiv A hM).apply_symm_apply f

/-- If `M` is already light-solid, the solidification unit `M ⟶ M^■` is an isomorphism. -/
def solidifyIsoOfIsSolid {M : LightCondAb} (hM : IsSolid M) :
    solidOrthogonalClass.isLocal.ι.obj (solidify.obj M) ≅ M :=
  let M' : SolidLightAb := ⟨M, (solidOrthogonalClass_isLocal_iff_isSolid M).mpr hM⟩
  have : IsIso (solidifyAdjunction.counit.app M') := inferInstance
  solidOrthogonalClass.isLocal.ι.mapIso (asIso (solidifyAdjunction.counit.app M'))

end ReflectiveSolidification

end

end PaperLib.Condensed.Solid
