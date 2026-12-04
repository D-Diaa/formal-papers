/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Spectra.StableEquivalence

import PaperLib.AlgebraicTopology.Spectra.EilenbergMacLane.LoopSuspension
import TauCeti.AlgebraicTopology.Spectra.Suspension

/-!
# Eilenberg–MacLane `Ω`-Spectra and Non-Tautology of Stable Homotopy Equivalences

This module deduces from the loop–suspension weak homotopy equivalences in
`PaperLib.AlgebraicTopology.Spectra.EilenbergMacLane.LoopSuspension` that the
Eilenberg–MacLane symmetric spectra `HR` (for any commutative ring `R`) and `HM` (for any
`R`-module `M`) are `Ω`-spectra, identifies level `0` of `HR` with the constant simplicial set on
`R` (yielding `π₀((HR)_0) ≃ R` and `[Nontrivial]` `π₀((Hℤ)_0) ≃ ℤ`), and uses `Hℤ` to produce
explicit `[Nontrivial]` negative witnesses showing that `IsStableHomotopyEquivalence` is
non-tautological.

## Main declarations

* `TauCeti.SymmetricSpectrum.isOmegaSpectrum_eilenbergMacLane`,
  `isOmegaSpectrum_eilenbergMacLaneModule`: `HR` and `HM` are `Ω`-spectra.
* `TauCeti.SymmetricSpectrum.eilenbergMacLaneLevelZeroRightIso`,
  `eilenbergMacLaneπ₀LevelZeroEquiv`, `eilenbergMacLaneIntπ₀LevelZeroEquiv`,
  `nontrivial_π₀_eilenbergMacLane_int_level_zero`: level `0` identification `(HR)_0 ≅ const R` and
  `π₀((Hℤ)_0) ≃ ℤ`.
* `TauCeti.SymmetricSpectrum.not_isStableHomotopyEquivalence_initial_to_unit`,
  `not_isStableHomotopyEquivalence_free_zero_unitBasepointEndo`,
  `exists_not_isStableHomotopyEquivalence`: `[Nontrivial]` negative witnesses separating
  `IsStableHomotopyEquivalence` from the total relation.
-/

public section

open CategoryTheory CategoryTheory.ConcreteCategory MonoidalCategory Limits Opposite Simplicial

namespace TauCeti.SymmetricSpectrum

/-! ### 1. Eilenberg–MacLane `Ω`-spectra `HR` and `HM` -/

private noncomputable def circleSmashSphereIso (n : ℕ) :
    PointedSSet.circle ⊗ PointedSSet.circle.smashPow (Fin n) ≅
      PointedSSet.circle.smashPow (Fin (1 + n)) :=
  ((PointedSSet.smashPowUniqueIso PointedSSet.circle (Fin 1)).symm ⊗ᵢ
      Iso.refl (PointedSSet.circle.smashPow (Fin n))) ≪≫
    Functor.Monoidal.μIso (PointedSSet.smashPowFunctor PointedSSet.circle)
      (FiniteBijection.mk 1) (FiniteBijection.mk n)

private lemma circleSmashSphereIso_hom_app_smashMk (n : ℕ) {m : SimplexCategoryᵒᵖ}
    (x : PointedSSet.circle.right.obj m)
    (y : (PointedSSet.circle.smashPow (Fin n)).right.obj m) :
    (circleSmashSphereIso n).hom.right.app m (PointedSSet.smashMk x y) =
      (Functor.LaxMonoidal.μ (PointedSSet.smashPowFunctor PointedSSet.circle)
        (FiniteBijection.mk 1) (FiniteBijection.mk n)).right.app m
        (PointedSSet.smashMk
          ((PointedSSet.smashPowUniqueIso PointedSSet.circle (Fin 1)).inv.right.app m x) y) := by
  simp [circleSmashSphereIso]

/-- For every commutative ring `R`, the Eilenberg–MacLane symmetric spectrum `HR` is an
`Ω`-spectrum. -/
instance isOmegaSpectrum_eilenbergMacLane (R : Type) [CommRing R] :
    (eilenbergMacLane R).IsOmegaSpectrum where
  isWeakHomotopyEquivalence_adjointStructureMap n := by
    let S := PointedSSet.circle; let Sn := S.smashPow (Fin n); let e := circleSmashSphereIso n
    have hstr : (eilenbergMacLane R).smashPowStructureMap n =
        PointedSSet.reducedFreeAct R S Sn ≫ (PointedSSet.reducedFree R).map e.hom := by
      ext m x v
      rw [Mod.smashPowStructureMap_def, PointedSSet.comp_right_app_apply,
        PointedSSet.whiskerRight_app_smashMk, eilenbergMacLane_dayStructureMap_app_smashMk,
        PointedSSet.comp_right_app_apply, PointedSSet.reducedFreeAct_app_smashMk,
        PointedSSet.reducedFree_map_app, ReducedFreeModule.map_map]
      congr 1; ext y; simp only [ReducedFreeModule.map_mk]
      exact congrArg (ReducedFreeModule.mk R) (circleSmashSphereIso_hom_app_smashMk n x y).symm
    rw [Mod.smashPowAdjointStructureMap_def, hstr, MonoidalClosed.curry_natural_right,
      Under.comp_right]
    have := PointedSSet.isWeakHomotopyEquivalence_reducedFree_loopSuspension R Sn
    have : IsIso ((CategoryTheory.ihom S).map ((PointedSSet.reducedFree R).map e.hom)).right :=
      (PointedSSet.forgetBasepoint.mapIso
        ((CategoryTheory.ihom S).mapIso ((PointedSSet.reducedFree R).mapIso e))).isIso_hom
    infer_instance

/-- For every commutative ring `R` and `R`-module `M`, the Eilenberg–MacLane symmetric spectrum
`HM` is an `Ω`-spectrum. -/
instance isOmegaSpectrum_eilenbergMacLaneModule (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M] :
    (eilenbergMacLaneModule R M).IsOmegaSpectrum where
  isWeakHomotopyEquivalence_adjointStructureMap n := by
    let S := PointedSSet.circle; let Sn := S.smashPow (Fin n); let e := circleSmashSphereIso n
    have hstr : (eilenbergMacLaneModule R M).smashPowStructureMap n =
        (PointedSSet.reducedFreeι R S ▷ (PointedSSet.reducedFreeTensor R M).obj Sn ≫
          PointedSSet.reducedFreeTensorAct R M S Sn) ≫
          (PointedSSet.reducedFreeTensor R M).map e.hom := by
      ext m x t
      rw [Mod.smashPowStructureMap_def, PointedSSet.comp_right_app_apply,
        PointedSSet.whiskerRight_app_smashMk, eilenbergMacLaneModule_dayStructureMap_app_smashMk,
        PointedSSet.comp_right_app_apply, PointedSSet.comp_right_app_apply,
        PointedSSet.whiskerRight_app_smashMk, PointedSSet.reducedFreeι_right_app,
        PointedSSet.reducedFreeTensorAct_app_smashMk, PointedSSet.reducedFreeTensor_map_app,
        ← LinearMap.rTensor_comp_apply]
      congr 2; ext y
      simp only [LinearMap.comp_apply, ReducedFreeModule.map₂_mk_left, ReducedFreeModule.map_mk]
      exact congrArg (ReducedFreeModule.mk R) (circleSmashSphereIso_hom_app_smashMk n x y).symm
    rw [Mod.smashPowAdjointStructureMap_def, hstr, MonoidalClosed.curry_natural_right,
      Under.comp_right]
    have := PointedSSet.isWeakHomotopyEquivalence_reducedFreeTensor_loopSuspension R M Sn
    have : IsIso ((CategoryTheory.ihom S).map
        ((PointedSSet.reducedFreeTensor R M).map e.hom)).right :=
      (PointedSSet.forgetBasepoint.mapIso
        ((CategoryTheory.ihom S).mapIso ((PointedSSet.reducedFreeTensor R M).mapIso e))).isIso_hom
    infer_instance

/-! ### 2. Level `0` of `HR` and negative witnesses for `IsStableHomotopyEquivalence` -/

/-- Level `0` of `HR` has underlying simplicial set isomorphic to the constant simplicial set on
`R`. -/
noncomputable def eilenbergMacLaneLevelZeroRightIso (R : Type) [CommRing R] :
    ((evaluation 0).obj (eilenbergMacLane R)).right ≅
      (Functor.const SimplexCategoryᵒᵖ).obj R := by
  classical
  let toR (n : SimplexCategoryᵒᵖ) :
      ReducedFreeModule R ((𝟙_ PointedSSet.{0}).point n) →ₗ[R] R :=
    ReducedFreeModule.lift R
      (fun s ↦ if s = PointedSSet.tensorUnitSimplex n then (1 : R) else 0)
      (by simp [(PointedSSet.tensorUnitSimplex_ne_point n).symm])
  refine PointedSSet.forgetBasepoint.mapIso (((PointedSSet.reducedFree R).mapIso
      (PointedSSet.smashPowUnitIso PointedSSet.circle (Fin 0))).symm) ≪≫
    { hom :=
        { app n := ↾(toR n)
          naturality n m f := ConcreteCategory.hom_ext _ _ fun v ↦ by
            change toR m (ReducedFreeModule.map R ((𝟙_ PointedSSet.{0}).right.map f ·)
                ((𝟙_ PointedSSet.{0}).map_point f) v) = toR n v
            induction v using ReducedFreeModule.induction_on with
            | zero => simp
            | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
            | smul_mk r s =>
              rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex s with rfl | rfl <;> simp [toR] }
      inv :=
        { app n := ↾fun r : R ↦ r • ReducedFreeModule.mk R (PointedSSet.tensorUnitSimplex n)
          naturality _ _ _ := by ext r; simp }
      hom_inv_id := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun v ↦ by
        change (toR n v) • ReducedFreeModule.mk R (PointedSSet.tensorUnitSimplex n) = v
        induction v using ReducedFreeModule.induction_on with
        | zero => simp
        | add _ _ ha hb => rw [map_add, add_smul, ha, hb]
        | smul_mk r s =>
          rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex s with rfl | rfl <;> simp [toR])
      inv_hom_id := by ext n r; simp [toR] }

/-- Connected components of level `0` of `HR` are in canonical bijection with `R`. -/
noncomputable def eilenbergMacLaneπ₀LevelZeroEquiv (R : Type) [CommRing R] :
    SSet.π₀ ((evaluation 0).obj (eilenbergMacLane R)).right ≃ R :=
  (SSet.π₀EquivOfIso (eilenbergMacLaneLevelZeroRightIso R)).trans (SSet.constπ₀Equiv R)

/-- Evaluation formula for `eilenbergMacLaneπ₀LevelZeroEquiv R`. -/
@[simp]
lemma eilenbergMacLaneπ₀LevelZeroEquiv_apply (R : Type) [CommRing R]
    (x : SSet.π₀ ((evaluation 0).obj (eilenbergMacLane R)).right) :
    eilenbergMacLaneπ₀LevelZeroEquiv R x =
      SSet.constπ₀Equiv R (SSet.π₀EquivOfIso (eilenbergMacLaneLevelZeroRightIso R) x) := by rfl

/-- Connected components of level `0` of the integral Eilenberg–MacLane spectrum `Hℤ` are in
canonical bijection with `ℤ`. -/
noncomputable def eilenbergMacLaneIntπ₀LevelZeroEquiv :
    SSet.π₀ ((evaluation 0).obj (eilenbergMacLane ℤ)).right ≃ ℤ :=
  eilenbergMacLaneπ₀LevelZeroEquiv ℤ

/-- Evaluation formula for `eilenbergMacLaneIntπ₀LevelZeroEquiv`. -/
@[simp]
lemma eilenbergMacLaneIntπ₀LevelZeroEquiv_apply
    (x : SSet.π₀ ((evaluation 0).obj (eilenbergMacLane ℤ)).right) :
    eilenbergMacLaneIntπ₀LevelZeroEquiv x = eilenbergMacLaneπ₀LevelZeroEquiv ℤ x := by rfl

/-- `π₀((Hℤ)_0)` is `[Nontrivial]` (in bijection with `ℤ`). -/
instance nontrivial_π₀_eilenbergMacLane_int_level_zero :
    Nontrivial (SSet.π₀ ((evaluation 0).obj (eilenbergMacLane ℤ)).right) :=
  eilenbergMacLaneIntπ₀LevelZeroEquiv.nontrivial

private lemma nontrivial_π₀_mappingSpace_free_zero_unit_int :
    Nontrivial
      (SSet.π₀ ((mappingSpace ((free 0).obj (𝟙_ PointedSSet.{0}))).obj
        (eilenbergMacLane ℤ)).right) :=
  @Equiv.nontrivial _ _
    (SSet.π₀EquivOfIso (PointedSSet.forgetBasepoint.mapIso
      (freeUnitMappingSpaceIso 0 (eilenbergMacLane ℤ))))
    nontrivial_π₀_eilenbergMacLane_int_level_zero

/-- The initial morphism `⊥_ SymmetricSpectrum ⟶ 𝟙_ SymmetricSpectrum` into the sphere spectrum is
not a stable homotopy equivalence, detected by the `Ω`-spectrum `Hℤ`. -/
theorem not_isStableHomotopyEquivalence_initial_to_unit :
    ¬ IsStableHomotopyEquivalence (initial.to (𝟙_ SymmetricSpectrum)) := by
  intro hf
  have hbij := (isStableHomotopyEquivalence_iff_of_cofibrant _).1 hf (eilenbergMacLane ℤ)
  have h0 : Subsingleton (((mappingSpace (⊥_ SymmetricSpectrum)).obj
      (eilenbergMacLane ℤ)).right _⦋0⦌) :=
    ((mappingSpaceSimplexEquiv (⊥_ SymmetricSpectrum) (eilenbergMacLane ℤ) ⦋0⦌).trans
      ((levelSmashStdSimplexZeroIso (⊥_ SymmetricSpectrum)).homCongr (Iso.refl _))).subsingleton
  have hsub : Subsingleton (SSet.π₀ ((mappingSpace (⊥_ SymmetricSpectrum)).obj
      (eilenbergMacLane ℤ)).right) := ⟨fun c₁ c₂ ↦ by
    obtain ⟨x₁, rfl⟩ := SSet.π₀.mk_surjective c₁
    obtain ⟨x₂, rfl⟩ := SSet.π₀.mk_surjective c₂
    exact congrArg SSet.π₀.mk (h0.elim x₁ x₂)⟩
  let eS : ((mappingSpace (𝟙_ SymmetricSpectrum)).obj (eilenbergMacLane ℤ)).right ≅
      ((mappingSpace ((free 0).obj (𝟙_ PointedSSet.{0}))).obj (eilenbergMacLane ℤ)).right :=
    PointedSSet.forgetBasepoint.mapIso
      { hom := mappingSpacePre suspensionUnitIso.hom (eilenbergMacLane ℤ)
        inv := mappingSpacePre suspensionUnitIso.inv (eilenbergMacLane ℤ)
        hom_inv_id := by rw [← mappingSpacePre_comp, Iso.inv_hom_id, mappingSpacePre_id]
        inv_hom_id := by rw [← mappingSpacePre_comp, Iso.hom_inv_id, mappingSpacePre_id] }
  obtain ⟨c₁, c₂, hne⟩ :=
    @Equiv.nontrivial _ _ (SSet.π₀EquivOfIso eS) nontrivial_π₀_mappingSpace_free_zero_unit_int
  exact hne (hbij.1 (hsub.elim _ _))

/-- The basepoint endomorphism `F₀(unitBasepointEndo) : F₀(S⁰) ⟶ F₀(S⁰)` on the `[Nontrivial]`
free spectrum `F₀(S⁰)` is not a stable homotopy equivalence, detected by the `Ω`-spectrum `Hℤ`. -/
theorem not_isStableHomotopyEquivalence_free_zero_unitBasepointEndo :
    ¬ IsStableHomotopyEquivalence ((free 0).map PointedSSet.unitBasepointEndo) := by
  intro hf
  have hbij := (isStableHomotopyEquivalence_iff_of_cofibrant _).1 hf (eilenbergMacLane ℤ)
  have hcomm := congrArg CommaMorphism.right
    (mappingSpacePre_comp_freeMappingSpaceIso_hom 0 PointedSSet.unitBasepointEndo
      (eilenbergMacLane ℤ))
  simp only [Under.comp_right] at hcomm
  let e := PointedSSet.forgetBasepoint.mapIso
    (freeMappingSpaceIso 0 (𝟙_ PointedSSet.{0}) (eilenbergMacLane ℤ))
  obtain ⟨c₁, c₂, hne⟩ := nontrivial_π₀_mappingSpace_free_zero_unit_int
  refine hne (hbij.1 ((SSet.π₀EquivOfIso e).injective ?_))
  change SSet.mapπ₀ e.hom _ = SSet.mapπ₀ e.hom _
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply]
  have he : e.hom = (freeMappingSpaceIso 0 (𝟙_ PointedSSet.{0}) (eilenbergMacLane ℤ)).hom.right :=
    rfl
  rw [he, hcomm, SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply]
  obtain ⟨x₁, hx₁⟩ := SSet.π₀.mk_surjective
    (SSet.mapπ₀ (freeMappingSpaceIso 0 (𝟙_ PointedSSet.{0}) (eilenbergMacLane ℤ)).hom.right c₁)
  obtain ⟨x₂, hx₂⟩ := SSet.π₀.mk_surjective
    (SSet.mapπ₀ (freeMappingSpaceIso 0 (𝟙_ PointedSSet.{0}) (eilenbergMacLane ℤ)).hom.right c₂)
  rw [← hx₁, ← hx₂, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine congrArg SSet.π₀.mk (PointedSSet.ihom_obj_right_ext fun m f s ↦ ?_)
  rw [PointedSSet.pre_right_app_coe_app_apply, PointedSSet.pre_right_app_coe_app_apply,
    PointedSSet.unitBasepointEndo_right_app, PointedSSet.ihom_obj_right_coe_app_point,
    PointedSSet.ihom_obj_right_coe_app_point]

/-- Non-tautology of `IsStableHomotopyEquivalence`: there exist symmetric spectra `X`, `Y` and a
morphism `f : X ⟶ Y` that is not a stable homotopy equivalence. -/
theorem exists_not_isStableHomotopyEquivalence :
    ∃ (X Y : SymmetricSpectrum) (f : X ⟶ Y), ¬ IsStableHomotopyEquivalence f :=
  ⟨⊥_ SymmetricSpectrum, 𝟙_ SymmetricSpectrum, initial.to (𝟙_ SymmetricSpectrum),
    not_isStableHomotopyEquivalence_initial_to_unit⟩

end TauCeti.SymmetricSpectrum
