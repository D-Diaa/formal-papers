/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Condensed.Solid.SolidNullSequenceTensor.SolidCompletedTensor

import Mathlib.Condensed.Light.Explicit

/-!
# Extensions of the Null-Sequence Solidity Criterion to General Discrete Modules

This module extends the canonical light-solid framework `Condensed.NuclearLiquidSolid`
(`SolidIntMeasures` and `SolidCompletedTensor`) without duplicating carriers, proving retract
shift identities, the bijective precomposition criterion for light solidity, and light solidity of
discrete condensed abelian groups `lightDiscrete M` for arbitrary `M : ModuleCat.{0} ℤ`, all under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Condensed.Solid.natUnionInftyInftyHom`: the continuous inclusion `* ⟶ ℕ∪{∞}` picking
  out `∞`.
* `PaperLib.Condensed.Solid.lightDiscrete`: discrete light condensed abelian group associated to a
  `ℤ`-module `M`.
* `PaperLib.Condensed.Solid.lightDiscreteIntEquivLC`: canonical additive equivalence between
  sections of `lightDiscreteInt` over `T` and `LocallyConstant T ℤ`.

## Main results

* `PaperLib.Condensed.Solid.lightNullSeqInftySection_eq_hom`,
  `PaperLib.Condensed.Solid.lightNullSeqGeneratorRetract_r_comp_i`,
  `PaperLib.Condensed.Solid.lightNullSeqInftySection_comp_retract_r`,
  `PaperLib.Condensed.Solid.lightNullSeqGeneratorRetract_r_comp_shift`: compatibility identities for
  the infinity section, retract projection, and shift operator on `lightNullSeqGenerator`.
* `PaperLib.Condensed.Solid.isSolid_iff_bijective_precomp`: characterization of `IsSolid M` via
  bijectivity of precomposition with `oneSubNullSeqShift ▷ (LightCondensed.free ℤ).obj S`.
* `PaperLib.Condensed.Solid.lightDiscrete_int_eq`,
  `PaperLib.Condensed.Solid.lightDiscreteIntEquivLC_natural`: identification and naturality of
  `lightDiscrete (ModuleCat.of ℤ ℤ)` with `lightDiscreteInt`.
* `PaperLib.Condensed.Solid.isSolid_lightDiscrete`: `IsSolid (lightDiscrete M)` for every
  `M : ModuleCat.{0} ℤ`.

## References

* [P. Scholze, *Lectures on Condensed Mathematics*][scholze2019condensed] (2019),
  Lecture V (solid abelian groups and the null-sequence generator `P`).

## Tags

condensed mathematics, light condensed abelian groups, null-sequence generator, discrete modules,
light solidity
-/

public section

open CategoryTheory Limits Condensed PaperLib.Condensed.AbExactness Condensed.SolidStability
open Condensed.NuclearLiquidSolid MonoidalCategory LightProfinite OnePoint
open scoped ZeroObject

namespace PaperLib.Condensed.Solid

noncomputable section

section ShiftSolidExtensions

/-- The continuous inclusion `* ⟶ ℕ∪{∞}` picking out `∞`. -/
@[expose] def natUnionInftyInftyHom : LightProfinite.of PUnit ⟶ (ℕ∪{∞}) :=
  ConcreteCategory.ofHom ⟨fun _ ↦ (∞ : ℕ∪{∞}), continuous_const⟩

/-- Evaluation of `natUnionInftyInftyHom` at every point equals `∞`. -/
@[simp] lemma natUnionInftyInftyHom_apply (x : LightProfinite.of PUnit) :
    natUnionInftyInftyHom x = (∞ : ℕ∪{∞}) := rfl

/-- Identification of `lightNullSeqInftySection` with the free functor applied to
`natUnionInftyInftyHom`. -/
lemma lightNullSeqInftySection_eq_hom :
    lightNullSeqInftySection =
      (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map natUnionInftyInftyHom) := by
  rw [lightNullSeqInftySection_def]; rfl

/-- Compatibility of the retract `r ≫ i` on `lightNullSeqGenerator`. -/
lemma lightNullSeqGeneratorRetract_r_comp_i :
    lightNullSeqGeneratorRetract.r ≫ lightNullSeqGeneratorRetract.i =
      𝟙 _ - lightNullSeqAugmentation ≫ lightNullSeqInftySection := by
  rw [lightNullSeqGeneratorRetract_r, lightNullSeqGeneratorRetract_i, kernel.lift_ι]

/-- Annihilation of `lightNullSeqInftySection` by the retract projection. -/
lemma lightNullSeqInftySection_comp_retract_r :
    lightNullSeqInftySection ≫ lightNullSeqGeneratorRetract.r = 0 := by
  apply (cancel_mono (kernel.ι lightNullSeqAugmentation)).mp
  rw [Category.assoc, zero_comp, ← lightNullSeqGeneratorRetract_i,
    lightNullSeqGeneratorRetract_r_comp_i, Preadditive.comp_sub,
    Category.comp_id, ← Category.assoc, lightNullSeqInftySection_comp_augmentation,
    Category.id_comp, sub_self]

/-- Compatibility of the retract projection with `Condensed.NuclearLiquidSolid.nullSeqShift`. -/
lemma lightNullSeqGeneratorRetract_r_comp_shift :
    lightNullSeqGeneratorRetract.r ≫ Condensed.NuclearLiquidSolid.nullSeqShift =
      (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map natUnionInftyShift) ≫
        lightNullSeqGeneratorRetract.r := by
  apply (cancel_mono (kernel.ι lightNullSeqAugmentation)).mp
  rw [Category.assoc, nullSeqShift_comp_ι]
  have hr : lightNullSeqGeneratorRetract.r ≫ kernel.ι lightNullSeqAugmentation =
      𝟙 _ - lightNullSeqAugmentation ≫ lightNullSeqInftySection := by
    rw [← lightNullSeqGeneratorRetract_i, lightNullSeqGeneratorRetract_r_comp_i]
  rw [← Category.assoc, hr, Category.assoc, hr, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, Category.assoc, lightNullSeqInftySection_comp_shift,
    ← Category.assoc, shift_comp_lightNullSeqAugmentation]

/-- Characterization of `Condensed.NuclearLiquidSolid.IsSolid` via bijectivity of
precomposition with `oneSubNullSeqShift ▷ ℤ[S]` for all `S : LightProfinite.{0}`. -/
theorem isSolid_iff_bijective_precomp (M : LightCondAb) :
    IsSolid M ↔
      ∀ S : LightProfinite.{0},
        Function.Bijective
          (fun f : lightNullSeqGenerator ⊗ (LightCondensed.free ℤ).obj S.toCondensed ⟶ M ↦
            (oneSubNullSeqShift ▷ (LightCondensed.free ℤ).obj S.toCondensed) ≫ f) := by
  rw [isSolid_iff_existsUnique_shiftLift]
  refine forall_congr' fun S ↦ ?_
  constructor
  · intro hex
    refine ⟨fun f₁ f₂ hEq ↦ ?_, fun g ↦ ?_⟩
    · obtain ⟨_, _, huniq⟩ := hex ((oneSubNullSeqShift ▷ _) ≫ f₁)
      exact (huniq f₁ rfl).trans (huniq f₂ hEq.symm).symm
    · obtain ⟨f, hf, _⟩ := hex g
      exact ⟨f, hf⟩
  · intro hbij g
    obtain ⟨f, hf⟩ := hbij.2 g
    exact ⟨f, hf, fun f' hf' ↦ hbij.1 (hf'.trans hf.symm)⟩

end ShiftSolidExtensions

section DiscreteModules

/-- Discrete light condensed abelian group associated to a `ℤ`-module `M`. -/
abbrev lightDiscrete (M : ModuleCat.{0} ℤ) : LightCondAb :=
  (LightCondMod.LocallyConstant.functor ℤ).obj M

/-- Identification of `lightDiscrete (ModuleCat.of ℤ ℤ)` with canonical `lightDiscreteInt`. -/
lemma lightDiscrete_int_eq :
    lightDiscrete (ModuleCat.of ℤ ℤ) = lightDiscreteInt :=
  lightDiscreteInt_def.symm

/-- Canonical additive equivalence between sections of `lightDiscreteInt` over `T` and
`LocallyConstant T ℤ`. -/
def lightDiscreteIntEquivLC (T : LightProfinite.{0}) :
    lightDiscreteInt.obj.obj ⟨T⟩ ≃+ LocallyConstant T ℤ where
  toFun x := (eqToIso lightDiscreteInt_def).hom.hom.app ⟨T⟩ x
  invFun x := (eqToIso lightDiscreteInt_def).inv.hom.app ⟨T⟩ x
  left_inv x := by
    change
      ((eqToIso lightDiscreteInt_def).hom ≫
        (eqToIso lightDiscreteInt_def).inv).hom.app ⟨T⟩ x = x
    rw [Iso.hom_inv_id]
    rfl
  right_inv x := by
    change
      ((eqToIso lightDiscreteInt_def).inv ≫
        (eqToIso lightDiscreteInt_def).hom).hom.app ⟨T⟩ x = x
    rw [Iso.inv_hom_id]
    rfl
  map_add' x y := ((eqToIso lightDiscreteInt_def).hom.hom.app ⟨T⟩).hom.map_add x y

/-- Naturality of `lightDiscreteIntEquivLC` with respect to maps of light profinite spaces. -/
@[simp] lemma lightDiscreteIntEquivLC_natural {S T : LightProfinite.{0}} (f : S ⟶ T)
    (x : lightDiscreteInt.obj.obj ⟨T⟩) :
    lightDiscreteIntEquivLC S (lightDiscreteInt.obj.map f.op x) =
      (lightDiscreteIntEquivLC T x).comap f.hom.hom :=
  LightCondMod.hom_naturality_apply ℤ (eqToIso lightDiscreteInt_def).hom f.op x

private lemma tensorLeft_additive (Y : LightCondAb) : (tensorLeft Y).Additive := by
  have : HasFiniteBiproducts LightCondAb := Abelian.hasFiniteBiproducts
  have : PreservesFiniteColimits (tensorLeft Y) := inferInstance
  have : PreservesBinaryBiproducts (tensorLeft Y) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorLeft Y)
  have : (tensorLeft Y).PreservesZeroMorphisms := by
    constructor
    intro A B
    have hinit : IsInitial (Y ⊗ (0 : LightCondAb)) :=
      IsInitial.ofUniqueHom
        (fun Z ↦ MonoidalClosed.uncurry (0 : (0 : LightCondAb) ⟶ (ihom Y).obj Z))
        (fun Z m ↦ by
          apply MonoidalClosed.curry_injective
          exact (Limits.isZero_zero _).eq_of_src _ _)
    have h0B : (tensorLeft Y).map (0 : (0 : LightCondAb) ⟶ B) = 0 := hinit.hom_ext _ _
    have hfac : (0 : A ⟶ B) = (0 : A ⟶ (0 : LightCondAb)) ≫ (0 : 0 ⟶ B) := by simp
    rw [hfac, Functor.map_comp, h0B, comp_zero]
  exact Functor.additive_of_preservesBinaryBiproducts (tensorLeft Y)

private lemma tensorRight_additive (X : LightCondAb) : (tensorRight X).Additive := by
  have : (tensorLeft X).Additive := tensorLeft_additive X
  exact Functor.additive_of_iso (BraidedCategory.tensorLeftIsoTensorRight X)

private lemma sub_whiskerRight' {A B : LightCondAb} (f g : A ⟶ B) (X : LightCondAb) :
    (f - g) ▷ X = f ▷ X - g ▷ X := by
  have : (tensorRight X).Additive := tensorRight_additive X
  exact (tensorRight X).map_sub

private lemma zero_whiskerRight' {A B : LightCondAb} (X : LightCondAb) :
    (0 : A ⟶ B) ▷ X = 0 := by
  have : (tensorRight X).Additive := tensorRight_additive X
  exact (tensorRight X).map_zero (X := A) (Y := B)

private def lightProdIso (X Y : LightProfinite.{0}) :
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

private def freeTensorIso (X Y : LightProfinite.{0}) :
    (LightCondensed.free ℤ).obj X.toCondensed ⊗ (LightCondensed.free ℤ).obj Y.toCondensed ≅
      (LightCondensed.free ℤ).obj (LightProfinite.of (X × Y)).toCondensed :=
  Functor.Monoidal.μIso (LightCondensed.free ℤ) X.toCondensed Y.toCondensed ≪≫
    (LightCondensed.free ℤ).mapIso (Functor.Monoidal.μIso lightProfiniteToLightCondSet X Y) ≪≫
    (LightCondensed.free ℤ).mapIso (lightProfiniteToLightCondSet.mapIso (lightProdIso X Y))

private lemma freeTensorIso_natural_left {X X' Y : LightProfinite.{0}} (f : X ⟶ X') :
    ((LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map f) ▷
      (LightCondensed.free ℤ).obj Y.toCondensed) ≫ (freeTensorIso X' Y).hom =
      (freeTensorIso X Y).hom ≫
        (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map
          (ConcreteCategory.ofHom
            ⟨Prod.map f id, f.hom.hom.continuous.prodMap continuous_id⟩)) := by
  have hprod :
      f ▷ Y ≫ (lightProdIso X' Y).hom =
        (lightProdIso X Y).hom ≫
          ConcreteCategory.ofHom
            ⟨Prod.map f id, f.hom.hom.continuous.prodMap continuous_id⟩ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ Prod.ext ?_ ?_
    · change (f ▷ Y ≫ CartesianMonoidalCategory.fst X' Y) z =
        f (CartesianMonoidalCategory.fst X Y z)
      rw [CartesianMonoidalCategory.whiskerRight_fst]
      rfl
    · change (f ▷ Y ≫ CartesianMonoidalCategory.snd X' Y) z =
        CartesianMonoidalCategory.snd X Y z
      rw [CartesianMonoidalCategory.whiskerRight_snd]
  dsimp only [freeTensorIso, Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom]
  simp only [← Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_left (F := LightCondensed.free ℤ)]
  simp only [Category.assoc]
  congr 1
  rw [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 1
  rw [Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc (F := lightProfiniteToLightCondSet),
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hprod]

private def inftyProdMap (S : LightProfinite.{0}) :
    LightProfinite.of (LightProfinite.of PUnit × S) ⟶ LightProfinite.of ((ℕ∪{∞}) × S) :=
  ConcreteCategory.ofHom ⟨fun p ↦ ((∞ : OnePoint ℕ), p.2), continuous_const.prodMk continuous_snd⟩

private def shiftProdMap (S : LightProfinite.{0}) :
    LightProfinite.of ((ℕ∪{∞}) × S) ⟶ LightProfinite.of ((ℕ∪{∞}) × S) :=
  ConcreteCategory.ofHom
    ⟨fun p ↦ (natUnionInftyShift p.1, p.2),
      natUnionInftyShift.hom.hom.continuous.comp continuous_fst |>.prodMk continuous_snd⟩

private lemma freeLight_zero (T : LightProfinite.{0}) (M : LightCondAb) :
    freeLightCondModAdjunctionHomEquiv T M 0 = 0 := by
  have h := freeLightCondModAdjunctionHomEquiv_comp_right T
    (0 : (LightCondensed.free ℤ).obj T.toCondensed ⟶ M) (0 : M ⟶ M)
  simpa using h

private lemma freeLight_sub (T : LightProfinite.{0}) (M : LightCondAb)
    (u v : (LightCondensed.free ℤ).obj T.toCondensed ⟶ M) :
    freeLightCondModAdjunctionHomEquiv T M (u - v) =
      freeLightCondModAdjunctionHomEquiv T M u - freeLightCondModAdjunctionHomEquiv T M v := by
  have hcomp := fun (w : (LightCondensed.free ℤ).obj T.toCondensed ⟶ M) ↦
    freeLightCondModAdjunctionHomEquiv_comp_right T (𝟙 _) w
  have h1 : freeLightCondModAdjunctionHomEquiv T M (u - v) =
      (u - v).hom.app ⟨T⟩ (freeLightCondModAdjunctionHomEquiv T _ (𝟙 _)) := by
    simpa [Category.id_comp] using hcomp (u - v)
  have h2 : freeLightCondModAdjunctionHomEquiv T M u =
      u.hom.app ⟨T⟩ (freeLightCondModAdjunctionHomEquiv T _ (𝟙 _)) := by
    simpa [Category.id_comp] using hcomp u
  have h3 : freeLightCondModAdjunctionHomEquiv T M v =
      v.hom.app ⟨T⟩ (freeLightCondModAdjunctionHomEquiv T _ (𝟙 _)) := by
    simpa [Category.id_comp] using hcomp v
  rw [h1, h2, h3]
  rfl

private def nullSeqPTensorEquiv (S : LightProfinite.{0}) (M : LightCondAb) :
    (lightNullSeqGenerator ⊗ (LightCondensed.free ℤ).obj S.toCondensed ⟶ M) ≃
      { x : M.obj.obj ⟨LightProfinite.of ((ℕ∪{∞}) × S)⟩ //
        M.obj.map (inftyProdMap S).op x = 0 } where
  toFun f :=
    ⟨freeLightCondModAdjunctionHomEquiv (LightProfinite.of ((ℕ∪{∞}) × S)) M
        ((freeTensorIso (ℕ∪{∞}) S).inv ≫
          (lightNullSeqGeneratorRetract.r ▷ (LightCondensed.free ℤ).obj S.toCondensed) ≫ f), by
      have hleft := freeLightCondModAdjunctionHomEquiv_comp_left (inftyProdMap S) M
        ((freeTensorIso (ℕ∪{∞}) S).inv ≫
          (lightNullSeqGeneratorRetract.r ▷ (LightCondensed.free ℤ).obj S.toCondensed) ≫ f)
      change _ = M.obj.map (inftyProdMap S).op _ at hleft
      rw [← hleft]
      have hcomm :
          (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map (inftyProdMap S)) ≫
            (freeTensorIso (ℕ∪{∞}) S).inv =
          (freeTensorIso (LightProfinite.of PUnit) S).inv ≫
            (lightNullSeqInftySection ▷ (LightCondensed.free ℤ).obj S.toCondensed) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, lightNullSeqInftySection_eq_hom]
        exact (freeTensorIso_natural_left natUnionInftyInftyHom).symm
      rw [← Category.assoc, hcomm, Category.assoc, ← comp_whiskerRight_assoc,
        lightNullSeqInftySection_comp_retract_r, zero_whiskerRight', zero_comp, comp_zero]
      exact freeLight_zero _ M⟩
  invFun x :=
    (lightNullSeqGeneratorRetract.i ▷ (LightCondensed.free ℤ).obj S.toCondensed) ≫
      (freeTensorIso (ℕ∪{∞}) S).hom ≫
      (freeLightCondModAdjunctionHomEquiv (LightProfinite.of ((ℕ∪{∞}) × S)) M).symm x.1
  left_inv f := by
    dsimp only
    rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      lightNullSeqGeneratorRetract.retract, id_whiskerRight, Category.id_comp]
  right_inv x := by
    apply Subtype.ext
    dsimp only
    have hsec :
        (lightNullSeqInftySection ▷ (LightCondensed.free ℤ).obj S.toCondensed) ≫
          (freeTensorIso (ℕ∪{∞}) S).hom ≫
          (freeLightCondModAdjunctionHomEquiv
            (LightProfinite.of ((ℕ∪{∞}) × S)) M).symm x.1 = 0 := by
      rw [lightNullSeqInftySection_eq_hom, ← Category.assoc,
        freeTensorIso_natural_left natUnionInftyInftyHom, Category.assoc]
      have hsub :
          (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map (inftyProdMap S)) ≫
            (freeLightCondModAdjunctionHomEquiv
              (LightProfinite.of ((ℕ∪{∞}) × S)) M).symm x.1 = 0 := by
        apply (freeLightCondModAdjunctionHomEquiv _ M).injective
        rw [freeLight_zero]
        have := freeLightCondModAdjunctionHomEquiv_comp_left
          (inftyProdMap S) M
          ((freeLightCondModAdjunctionHomEquiv (LightProfinite.of ((ℕ∪{∞}) × S)) M).symm x.1)
        rw [Equiv.apply_symm_apply] at this
        exact this.trans x.2
      have hprod :
          ConcreteCategory.ofHom
              ⟨Prod.map natUnionInftyInftyHom id,
                natUnionInftyInftyHom.hom.hom.continuous.prodMap continuous_id⟩ =
            inftyProdMap S := rfl
      rw [hprod, hsub, comp_zero]
    have h1 :
        (freeTensorIso (ℕ∪{∞}) S).inv ≫
          (lightNullSeqGeneratorRetract.r ▷ (LightCondensed.free ℤ).obj S.toCondensed) ≫
          (lightNullSeqGeneratorRetract.i ▷ (LightCondensed.free ℤ).obj S.toCondensed) ≫
          (freeTensorIso (ℕ∪{∞}) S).hom ≫
          (freeLightCondModAdjunctionHomEquiv (LightProfinite.of ((ℕ∪{∞}) × S)) M).symm x.1 =
        (freeLightCondModAdjunctionHomEquiv (LightProfinite.of ((ℕ∪{∞}) × S)) M).symm x.1 := by
      rw [← comp_whiskerRight_assoc, lightNullSeqGeneratorRetract_r_comp_i, sub_whiskerRight',
        id_whiskerRight, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
        Iso.inv_hom_id_assoc, comp_whiskerRight_assoc, hsec, comp_zero, comp_zero, sub_zero]
    rw [h1, Equiv.apply_symm_apply]

private lemma exists_nat_forall_ge_mem_of_isOpen {U : Set (OnePoint ℕ)}
    (hU : IsOpen U) (hinf : (∞ : OnePoint ℕ) ∈ U) :
    ∃ N : ℕ, ∀ m ≥ N, OnePoint.some m ∈ U := by
  classical
  rw [OnePoint.isOpen_iff_of_mem hinf] at hU
  have hfin : (OnePoint.some ⁻¹' U)ᶜ.Finite := hU.2.finite_of_discrete
  refine ⟨hfin.toFinset.sup id + 1, fun m hm ↦ ?_⟩
  by_contra hmU
  have hle : m ≤ hfin.toFinset.sup id :=
    Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmU)
  omega

private def tailSumFun {S : LightProfinite.{0}} {M : ModuleCat.{0} ℤ}
    (h : LocallyConstant (LightProfinite.of ((ℕ∪{∞}) × S)) M) (N : ℕ) :
    OnePoint ℕ × S → M
  | (Option.some n, s) => ∑ k ∈ Finset.Ico n N, h (OnePoint.some k, s)
  | (Option.none, _) => 0

private lemma isLocallyConstant_tailSumFun {S : LightProfinite.{0}} {M : ModuleCat.{0} ℤ}
    (h : LocallyConstant (LightProfinite.of ((ℕ∪{∞}) × S)) M) (N : ℕ) :
    IsLocallyConstant (tailSumFun h N) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨x, s⟩
  cases x using OnePoint.rec with
  | infty =>
    let U₀ : Set (OnePoint ℕ) := (OnePoint.some '' (Finset.range N : Set ℕ))ᶜ
    have hU₀_inf : (∞ : OnePoint ℕ) ∈ U₀ := fun ⟨k, _, hk⟩ ↦ Option.some_ne_none k hk
    have hU₀_open : IsOpen U₀ := by
      rw [OnePoint.isOpen_iff_of_mem hU₀_inf]
      refine ⟨isClosed_discrete _, Set.Finite.isCompact ?_⟩
      have hcompl : (OnePoint.some ⁻¹' U₀)ᶜ = (Finset.range N : Set ℕ) := by
        ext k
        simp [U₀]
      rw [hcompl]
      exact (Finset.range N).finite_toSet
    refine Filter.eventually_of_mem
      ((hU₀_open.prod isOpen_univ).mem_nhds ⟨hU₀_inf, Set.mem_univ s⟩) ?_
    rintro ⟨y, t⟩ ⟨hy, _⟩
    cases y using OnePoint.rec with
    | infty => rfl
    | coe m =>
      have hmN : N ≤ m := by
        by_contra hlt
        push Not at hlt
        exact hy ⟨m, Finset.mem_range.mpr hlt, rfl⟩
      simp [tailSumFun, Finset.Ico_eq_empty_of_le hmN]
  | coe n =>
    have hloc_k : ∀ k ∈ Finset.Ico n N,
        ∀ᶠ t in nhds s, h (OnePoint.some k, t) = h (OnePoint.some k, s) := fun k _ ↦
      ((IsLocallyConstant.iff_eventually_eq _).mp
        (h.isLocallyConstant.comp_continuous (continuous_const.prodMk continuous_id))) s
    obtain ⟨V', hV'eq, hV'open, hV's⟩ :=
      eventually_nhds_iff.mp ((Finset.Ico n N).eventually_all.mpr hloc_k)
    have hsn_open : IsOpen ({OnePoint.some n} : Set (OnePoint ℕ)) := by
      rw [OnePoint.isOpen_iff_of_notMem (Option.some_ne_none n).symm]
      exact isOpen_discrete _
    refine Filter.eventually_of_mem ((hsn_open.prod hV'open).mem_nhds ⟨rfl, hV's⟩) ?_
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact Finset.sum_congr rfl fun k hk ↦ hV'eq t ht k hk

private lemma nullSeqPTensorEquiv_shift {S : LightProfinite.{0}} {M : ModuleCat.{0} ℤ}
    (f : lightNullSeqGenerator ⊗ (LightCondensed.free ℤ).obj S.toCondensed ⟶ lightDiscrete M) :
    (nullSeqPTensorEquiv S (lightDiscrete M)
        ((oneSubNullSeqShift ▷ (LightCondensed.free ℤ).obj S.toCondensed) ≫ f)).1 =
      (nullSeqPTensorEquiv S (lightDiscrete M) f).1 -
        (lightDiscrete M).obj.map (shiftProdMap S).op
          (nullSeqPTensorEquiv S (lightDiscrete M) f).1 := by
  dsimp only [nullSeqPTensorEquiv, Equiv.coe_fn_mk]
  rw [oneSubNullSeqShift_def, sub_whiskerRight', id_whiskerRight,
    Preadditive.sub_comp _ _ f, Category.id_comp,
    Preadditive.comp_sub (lightNullSeqGeneratorRetract.r ▷ _),
    Preadditive.comp_sub (freeTensorIso (ℕ∪{∞}) S).inv, freeLight_sub]
  congr 1
  rw [← comp_whiskerRight_assoc, lightNullSeqGeneratorRetract_r_comp_shift,
    comp_whiskerRight_assoc]
  have hnat :
      (freeTensorIso (ℕ∪{∞}) S).inv ≫
        ((LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map natUnionInftyShift) ▷
          (LightCondensed.free ℤ).obj S.toCondensed) =
      (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map (shiftProdMap S)) ≫
        (freeTensorIso (ℕ∪{∞}) S).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact freeTensorIso_natural_left natUnionInftyShift
  rw [← Category.assoc, ← Category.assoc, hnat, Category.assoc, Category.assoc]
  exact freeLightCondModAdjunctionHomEquiv_comp_left (shiftProdMap S) (lightDiscrete M) _

/-- Every discrete light condensed abelian group `lightDiscrete M` is light-solid (`IsSolid`). -/
theorem isSolid_lightDiscrete (M : ModuleCat.{0} ℤ) : IsSolid (lightDiscrete M) := by
  rw [isSolid_iff_bijective_precomp]
  intro S
  let e := nullSeqPTensorEquiv S (lightDiscrete M)
  let toLC {T : LightProfinite.{0}} (g : (lightDiscrete M).obj.obj ⟨T⟩) : LocallyConstant T M := g
  have hvanish :
      ∀ g : (lightDiscrete M).obj.obj ⟨LightProfinite.of ((ℕ∪{∞}) × S)⟩,
        (lightDiscrete M).obj.map (inftyProdMap S).op g = 0 ↔
          ∀ s : S, toLC g ((∞ : OnePoint ℕ), s) = 0 := by
    intro g
    refine ⟨fun h s ↦ congrArg (fun k ↦ toLC k (PUnit.unit, s)) h, fun h ↦ ?_⟩
    change (LocallyConstant.comap (inftyProdMap S).hom.hom (toLC g)) = 0
    ext ⟨⟨⟩, s⟩
    exact h s
  constructor
  -- Step 1: Injectivity of precomposition with `(1 - shift) ▷ ℤ[S]`.
  · intro f₁ f₂ hEq
    apply e.injective
    apply Subtype.ext
    have hEq' := congrArg (fun f ↦ (e f).1) hEq
    rw [nullSeqPTensorEquiv_shift f₁, nullSeqPTensorEquiv_shift f₂] at hEq'
    let d : LocallyConstant (LightProfinite.of ((ℕ∪{∞}) × S)) M := toLC (e f₁).1 - toLC (e f₂).1
    have hd_inf : ∀ s : S, d ((∞ : OnePoint ℕ), s) = 0 := fun s ↦ by
      change toLC (e f₁).1 ((∞ : OnePoint ℕ), s) - toLC (e f₂).1 ((∞ : OnePoint ℕ), s) = 0
      rw [(hvanish _).mp (e f₁).2 s, (hvanish _).mp (e f₂).2 s, sub_self]
    have hd_shift : ∀ p : OnePoint ℕ × S, d p = d (natUnionInftyShift p.1, p.2) := fun p ↦ by
      have hp := congrArg (fun k ↦ toLC k p) hEq'
      exact sub_eq_sub_iff_sub_eq_sub.mp hp
    have hd_zero : d = 0 := by
      ext ⟨x, s⟩
      cases x using OnePoint.rec with
      | infty => exact hd_inf s
      | coe n =>
        have hopen : IsOpen (d ⁻¹' {0}) := d.isLocallyConstant.isOpen_fiber 0
        rw [isOpen_prod_iff] at hopen
        obtain ⟨U, V, hU, _, hinfU, hsV, hUV⟩ := hopen (∞ : OnePoint ℕ) s (hd_inf s)
        obtain ⟨N, hN⟩ := exists_nat_forall_ge_mem_of_isOpen hU hinfU
        have hstep : ∀ k : ℕ, d (OnePoint.some n, s) = d (OnePoint.some (n + k), s) := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [ih, ← Nat.add_assoc]
            have hsh : natUnionInftyShift (OnePoint.some (n + k)) = OnePoint.some (n + k + 1) := by
              rw [natUnionInftyShift_apply]; rfl
            rw [← hsh]
            exact hd_shift (OnePoint.some (n + k), s)
        rw [hstep N]
        exact hUV (Set.mk_mem_prod (hN (n + N) (Nat.le_add_left N n)) hsV)
    exact sub_eq_zero.mp hd_zero
  -- Step 2: Surjectivity via uniform finite-tail truncation from the generalized tube lemma.
  · intro g
    let h : LocallyConstant (LightProfinite.of ((ℕ∪{∞}) × S)) M := toLC (e g).1
    have hh_inf : ∀ s : S, h ((∞ : OnePoint ℕ), s) = 0 := (hvanish _).mp (e g).2
    have hsub : ({(∞ : OnePoint ℕ)} : Set (OnePoint ℕ)) ×ˢ (Set.univ : Set S) ⊆ h ⁻¹' {0} := by
      rintro ⟨x, s⟩ ⟨hx, _⟩
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hh_inf s
    obtain ⟨U, V, hU, _, hinfU, hunivV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ
        (h.isLocallyConstant.isOpen_fiber 0) hsub
    obtain ⟨N, hN⟩ := exists_nat_forall_ge_mem_of_isOpen hU (hinfU rfl)
    have hN_zero : ∀ m ≥ N, ∀ s : S, h (OnePoint.some m, s) = 0 := fun m hm s ↦
      hUV (Set.mk_mem_prod (hN m hm) (hunivV (Set.mem_univ s)))
    let sol : LocallyConstant (LightProfinite.of ((ℕ∪{∞}) × S)) M :=
      ⟨tailSumFun h N, isLocallyConstant_tailSumFun h N⟩
    let sol' : (lightDiscrete M).obj.obj ⟨LightProfinite.of ((ℕ∪{∞}) × S)⟩ := sol
    have hsol_inf : (lightDiscrete M).obj.map (inftyProdMap S).op sol' = 0 :=
      (hvanish sol').mpr fun _ ↦ rfl
    refine ⟨e.symm ⟨sol', hsol_inf⟩, e.injective (Subtype.ext ?_)⟩
    rw [nullSeqPTensorEquiv_shift, e.apply_symm_apply]
    have hEqLC : toLC (sol' - (lightDiscrete M).obj.map (shiftProdMap S).op sol') = h := by
      ext ⟨x, s⟩
      cases x using OnePoint.rec with
      | infty =>
        have hsh : natUnionInftyShift (∞ : OnePoint ℕ) = (∞ : OnePoint ℕ) := by
          rw [natUnionInftyShift_apply]; rfl
        change tailSumFun h N (∞, s) - tailSumFun h N (natUnionInftyShift ∞, s) =
          h ((∞ : OnePoint ℕ), s)
        rw [hsh]
        change (0 : M) - 0 = h ((∞ : OnePoint ℕ), s)
        rw [sub_self, hh_inf s]
      | coe n =>
        have hsh : natUnionInftyShift (OnePoint.some n) = OnePoint.some (n + 1) := by
          rw [natUnionInftyShift_apply]; rfl
        change tailSumFun h N (OnePoint.some n, s) -
          tailSumFun h N (natUnionInftyShift (OnePoint.some n), s) = h (OnePoint.some n, s)
        rw [hsh]
        change (∑ k ∈ Finset.Ico n N, h (OnePoint.some k, s)) -
          (∑ k ∈ Finset.Ico (n + 1) N, h (OnePoint.some k, s)) = h (OnePoint.some n, s)
        by_cases hn : n < N
        · rw [Finset.sum_eq_sum_Ico_succ_bot hn, add_sub_cancel_right]
        · push Not at hn
          rw [Finset.Ico_eq_empty_of_le hn, Finset.Ico_eq_empty_of_le (Nat.le_succ_of_le hn),
            Finset.sum_empty, sub_self, hN_zero n hn s]
    exact hEqLC

end DiscreteModules

end

end PaperLib.Condensed.Solid
