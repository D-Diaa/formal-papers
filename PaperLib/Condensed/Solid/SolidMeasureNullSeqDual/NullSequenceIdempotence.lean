/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Condensed.Solid.SolidNullSequenceTensor.SolidIntMeasures

import PaperLib.Condensed.Solid.SolidMeasureNullSeqDual.NullSequenceEvaluation
import PaperLib.Condensed.Solid.SolidMeasureNullSeqDual.NullSequenceShift
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Condensed.Light.Explicit
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Category.LightProfinite.Cartesian
import Mathlib.Topology.Category.LightProfinite.EffectiveEpi

/-!
# Null-Sequence Tensor Idempotence in Light Condensed Abelian Groups

This module establishes the Clausen–Scholze tensor idempotence
`lightNullSeqGenerator ⊗ lightNullSeqGenerator ≅ lightNullSeqGenerator` for the null-sequence
generator `P = ker(ℤ[ℕ ∪ {∞}] → ℤ[*])` in `LightCondAb`, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via the continuous surjection
`(ℕ ∪ {∞}) × (ℕ ∪ {∞}) ↠ ℕ ∪ {∞}` built from `Nat.pair` and the regular-topology equalizer
condition.

## Main results

* `PaperLib.Condensed.Solid.nullSeqPTensorNullSeqPIso`: canonical isomorphism `P ⊗ P ≅ P` in
  `LightCondAb`.

## References

* [P. Scholze, *Lectures on Condensed Mathematics*][scholze2019condensed] (2019),
  Lecture V (solid abelian groups and the null-sequence generator `P`).
* [M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4, Tome 1*][sga-4-tome-1] (1972),
  Lecture Notes in Mathematics **269**, Springer, Exposé II–III, doi:10.1007/BFb0081551.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006),
  Springer Berlin Heidelberg, doi:10.1007/3-540-27950-4.

## Tags

condensed mathematics, light condensed abelian groups, null-sequence generator, tensor idempotence
-/

public section

open CategoryTheory Limits Opposite Condensed
open PaperLib.Condensed.AbExactness Condensed.SolidStability
open Condensed.NuclearLiquidSolid Condensed.SixFuncSolidMeasures
open MonoidalCategory LightProfinite OnePoint
open scoped ZeroObject

namespace PaperLib.Condensed.Solid

noncomputable section

section NullSeqIdempotence

/-! ### Monoidal-Preadditive and Free-Tensor Helpers -/

private lemma tensorLeft_additive_lightCondAb (Y : LightCondAb) : (tensorLeft Y).Additive := by
  have : HasFiniteBiproducts LightCondAb := Abelian.hasFiniteBiproducts
  have : PreservesFiniteColimits (tensorLeft Y) := inferInstance
  have : PreservesBinaryBiproducts (tensorLeft Y) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorLeft Y)
  have : (tensorLeft Y).PreservesZeroMorphisms := ⟨fun A B ↦ by
    have hinit : IsInitial (Y ⊗ (0 : LightCondAb)) :=
      IsInitial.ofUniqueHom
        (fun Z ↦ MonoidalClosed.uncurry (0 : (0 : LightCondAb) ⟶ (ihom Y).obj Z))
        (fun Z m ↦ MonoidalClosed.curry_injective ((Limits.isZero_zero _).eq_of_src _ _))
    have h0B : (tensorLeft Y).map (0 : (0 : LightCondAb) ⟶ B) = 0 := hinit.hom_ext _ _
    rw [show (0 : A ⟶ B) = (0 : A ⟶ (0 : LightCondAb)) ≫ (0 : 0 ⟶ B) by simp,
      Functor.map_comp, h0B, comp_zero]⟩
  exact Functor.additive_of_preservesBinaryBiproducts (tensorLeft Y)

private lemma tensorRight_additive_lightCondAb (X : LightCondAb) : (tensorRight X).Additive :=
  have := tensorLeft_additive_lightCondAb X
  Functor.additive_of_iso (BraidedCategory.tensorLeftIsoTensorRight X)

local instance instMonoidalPreadditiveLightCondAb : MonoidalPreadditive LightCondAb where
  whiskerLeft_zero {X Y Z} :=
    have := tensorLeft_additive_lightCondAb X
    (tensorLeft X).map_zero (X := Y) (Y := Z)
  zero_whiskerRight {X Y Z} :=
    have := tensorRight_additive_lightCondAb X
    (tensorRight X).map_zero (X := Y) (Y := Z)
  whiskerLeft_add {X _ _} f g :=
    have := tensorLeft_additive_lightCondAb X
    (tensorLeft X).map_add (f := f) (g := g)
  add_whiskerRight {X _ _} f g :=
    have := tensorRight_additive_lightCondAb X
    (tensorRight X).map_add (f := f) (g := g)

private lemma sub_whiskerRight_lightCondAb {A B : LightCondAb} (f g : A ⟶ B) (X : LightCondAb) :
    (f - g) ▷ X = f ▷ X - g ▷ X :=
  have := tensorRight_additive_lightCondAb X
  (tensorRight X).map_sub

private lemma whiskerLeft_sub_lightCondAb (X : LightCondAb) {A B : LightCondAb} (f g : A ⟶ B) :
    X ◁ (f - g) = X ◁ f - X ◁ g :=
  have := tensorLeft_additive_lightCondAb X
  (tensorLeft X).map_sub

private def lightProdIso (X Y : LightProfinite.{0}) :
    X ⊗ Y ≅ LightProfinite.of (X × Y) where
  hom := ConcreteCategory.ofHom ⟨fun p : X × Y ↦ p, continuous_id⟩
  inv := ConcreteCategory.ofHom ⟨fun p : X × Y ↦ p, continuous_id⟩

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
  have hprod : f ▷ Y ≫ (lightProdIso X' Y).hom = (lightProdIso X Y).hom ≫
      ConcreteCategory.ofHom ⟨Prod.map f id, f.hom.hom.continuous.prodMap continuous_id⟩ := rfl
  dsimp only [freeTensorIso, Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom]
  simp only [← Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_left (F := LightCondensed.free ℤ)]
  simp only [Category.assoc]
  congr 1
  rw [← Functor.map_comp_assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  rw [Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc (F := lightProfiniteToLightCondSet),
    ← Functor.map_comp, ← Functor.map_comp, hprod]

private lemma freeTensorIso_natural_right {X Y Y' : LightProfinite.{0}} (g : Y ⟶ Y') :
    ((LightCondensed.free ℤ).obj X.toCondensed ◁
      (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map g)) ≫
      (freeTensorIso X Y').hom =
      (freeTensorIso X Y).hom ≫
        (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map
          (ConcreteCategory.ofHom
            ⟨Prod.map id g, continuous_id.prodMap g.hom.hom.continuous⟩)) := by
  have hprod : X ◁ g ≫ (lightProdIso X Y').hom = (lightProdIso X Y).hom ≫
      ConcreteCategory.ofHom ⟨Prod.map id g, continuous_id.prodMap g.hom.hom.continuous⟩ := rfl
  dsimp only [freeTensorIso, Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom]
  simp only [← Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_right (F := LightCondensed.free ℤ)]
  simp only [Category.assoc]
  congr 1
  rw [← Functor.map_comp_assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  rw [Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc (F := lightProfiniteToLightCondSet),
    ← Functor.map_comp, ← Functor.map_comp, hprod]

private lemma freeLight_zero (T : LightProfinite.{0}) (M : LightCondAb) :
    freeLightCondModAdjunctionHomEquiv T M 0 = 0 := by
  simpa using freeLightCondModAdjunctionHomEquiv_comp_right T
    (0 : (LightCondensed.free ℤ).obj T.toCondensed ⟶ M) (0 : M ⟶ M)

private lemma sheaf_map_injective_of_surjective {X B : LightProfinite.{0}} (π : X ⟶ B)
    (hπ : Function.Surjective π) (M : LightCondAb) :
    Function.Injective (M.obj.map π.op) := by
  have : EffectiveEpi π := (LightProfinite.effectiveEpi_iff_surjective π).mpr hπ
  have hfork := (LightCondensed.equalizerCondition M π
    (pullback.cone π π) (pullback.isLimit π π)).some
  have hmono : Mono (M.obj.map π.op) := mono_of_isLimit_fork hfork
  exact (ModuleCat.mono_iff_injective (M.obj.map π.op)).mp hmono

private lemma sheaf_eq_of_sum_inl_inr {A B : LightProfinite.{0}} (M : LightCondAb)
    {x y : M.obj.obj ⟨LightProfinite.of (A ⊕ B)⟩}
    (hL : M.obj.map (ConcreteCategory.ofHom (X := A) (Y := LightProfinite.of (A ⊕ B))
        ⟨Sum.inl, continuous_inl⟩).op x =
      M.obj.map (ConcreteCategory.ofHom (X := A) (Y := LightProfinite.of (A ⊕ B))
        ⟨Sum.inl, continuous_inl⟩).op y)
    (hR : M.obj.map (ConcreteCategory.ofHom (X := B) (Y := LightProfinite.of (A ⊕ B))
        ⟨Sum.inr, continuous_inr⟩).op x =
      M.obj.map (ConcreteCategory.ofHom (X := B) (Y := LightProfinite.of (A ⊕ B))
        ⟨Sum.inr, continuous_inr⟩).op y) : x = y := by
  let c := CompHausLike.coproductCocone A B
  have hlim : IsLimit (M.obj.mapCone (BinaryCofan.op c)) :=
    isLimitOfPreserves M.obj (BinaryCofan.IsColimit.op (CompHausLike.coproductIsColimit A B))
  let x' : (M.obj.mapCone (BinaryCofan.op c)).pt := x
  let y' : (M.obj.mapCone (BinaryCofan.op c)).pt := y
  have hlm : zSpanHom x' = zSpanHom y' := hlim.hom_ext fun ⟨j⟩ ↦ by
    refine ModuleCat.hom_ext <| LinearMap.ext_ring ?_
    change ((zSpanHom x' ≫ (M.obj.mapCone c.op).π.app ⟨j⟩).hom) (1 : ℤ) =
      ((zSpanHom y' ≫ (M.obj.mapCone c.op).π.app ⟨j⟩).hom) (1 : ℤ)
    rw [zSpanHom_comp_one, zSpanHom_comp_one]
    cases j
    · exact hL
    · exact hR
  have h1 := LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom hlm) (1 : ℤ)
  rw [zSpanHom_one, zSpanHom_one] at h1
  exact h1

/-! ### Cantor Pairing Surjection on `(ℕ ∪ {∞}) × (ℕ ∪ {∞})` -/

private def natPairOnePointFun : OnePoint ℕ × OnePoint ℕ → OnePoint ℕ
  | (Option.some m, Option.some n) => Option.some (Nat.pair m n)
  | _ => Option.none

private lemma continuous_natPairOnePointFun : Continuous natPairOnePointFun := by
  rw [continuous_def]
  intro U hU
  by_cases hinf : (∞ : OnePoint ℕ) ∈ U
  · rw [OnePoint.isOpen_iff_of_mem hinf] at hU
    have hfin : (OnePoint.some ⁻¹' U)ᶜ.Finite := hU.2.finite_of_discrete
    have hsub : (natPairOnePointFun ⁻¹' U)ᶜ ⊆
        (fun k : ℕ ↦ (OnePoint.some k.unpair.1, OnePoint.some k.unpair.2)) ''
          (OnePoint.some ⁻¹' U)ᶜ := by
      rintro ⟨x, y⟩ hxy
      simp only [Set.mem_compl_iff, Set.mem_preimage] at hxy
      cases x using OnePoint.rec with
      | infty => exact absurd hinf hxy
      | coe m =>
        cases y using OnePoint.rec with
        | infty => exact absurd hinf hxy
        | coe n =>
          refine ⟨Nat.pair m n, hxy, ?_⟩
          simp only [Nat.unpair_pair]
    have hcompl_fin : (natPairOnePointFun ⁻¹' U)ᶜ.Finite := (hfin.image _).subset hsub
    exact isClosed_compl_iff.mp hcompl_fin.isClosed
  · rw [isOpen_iff_forall_mem_open]
    rintro ⟨x, y⟩ hxy
    cases x using OnePoint.rec with
    | infty => exact absurd hxy hinf
    | coe m =>
      cases y using OnePoint.rec with
      | infty => exact absurd hxy hinf
      | coe n =>
        have hopen_m : IsOpen ({OnePoint.some m} : Set (OnePoint ℕ)) :=
          (OnePoint.isOpen_iff_of_notMem (Option.some_ne_none m).symm).mpr (isOpen_discrete _)
        have hopen_n : IsOpen ({OnePoint.some n} : Set (OnePoint ℕ)) :=
          (OnePoint.isOpen_iff_of_notMem (Option.some_ne_none n).symm).mpr (isOpen_discrete _)
        refine ⟨{OnePoint.some m} ×ˢ {OnePoint.some n}, ?_, hopen_m.prod hopen_n, ⟨rfl, rfl⟩⟩
        rintro ⟨x', y'⟩ ⟨hx', hy'⟩
        rw [Set.mem_singleton_iff] at hx' hy'
        subst hx'
        subst hy'
        exact hxy

private def natPairOnePointHom : LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞})) ⟶ (ℕ∪{∞}) :=
  ConcreteCategory.ofHom ⟨natPairOnePointFun, continuous_natPairOnePointFun⟩

private lemma natPairOnePointHom_surjective : Function.Surjective natPairOnePointHom := by
  intro x
  cases x using OnePoint.rec with
  | infty => exact ⟨((∞ : OnePoint ℕ), (∞ : OnePoint ℕ)), rfl⟩
  | coe k =>
    refine ⟨(OnePoint.some k.unpair.1, OnePoint.some k.unpair.2), ?_⟩
    change Option.some (Nat.pair k.unpair.1 k.unpair.2) = Option.some k
    rw [Nat.pair_unpair]

private def inftyLeftHom : (ℕ∪{∞}) ⟶ LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞})) :=
  ConcreteCategory.ofHom ⟨fun s ↦ ((∞ : OnePoint ℕ), s), continuous_const.prodMk continuous_id⟩

private def inftyRightHom : (ℕ∪{∞}) ⟶ LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞})) :=
  ConcreteCategory.ofHom ⟨fun s ↦ (s, (∞ : OnePoint ℕ)), continuous_id.prodMk continuous_const⟩

private def ptProjLeft :
    LightProfinite.of (LightProfinite.of PUnit × (ℕ∪{∞})) ⟶ (ℕ∪{∞}) :=
  ConcreteCategory.ofHom ⟨Prod.snd, continuous_snd⟩

private def ptProjRight :
    LightProfinite.of ((ℕ∪{∞}) × LightProfinite.of PUnit) ⟶ (ℕ∪{∞}) :=
  ConcreteCategory.ofHom ⟨Prod.fst, continuous_fst⟩

private lemma ptProjLeft_surjective : Function.Surjective ptProjLeft :=
  fun s ↦ ⟨(PUnit.unit, s), rfl⟩

private lemma ptProjRight_surjective : Function.Surjective ptProjRight :=
  fun s ↦ ⟨(s, PUnit.unit), rfl⟩

/-! ### Hom Characterization for `P ⊗ P` and Precomposition Bijectivity -/

private lemma free_inftyLeft_conj_inv :
    (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map (ptProjLeft ≫ inftyLeftHom)) ≫
        (freeTensorIso (ℕ∪{∞}) (ℕ∪{∞})).inv =
      (freeTensorIso (LightProfinite.of PUnit) (ℕ∪{∞})).inv ≫
        (lightNullSeqInftySection ▷ (LightCondensed.free ℤ).obj (ℕ∪{∞}).toCondensed) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, lightNullSeqInftySection_eq_hom]
  exact (freeTensorIso_natural_left natUnionInftyInftyHom).symm

private lemma free_inftyRight_conj_inv :
    (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map (ptProjRight ≫ inftyRightHom)) ≫
        (freeTensorIso (ℕ∪{∞}) (ℕ∪{∞})).inv =
      (freeTensorIso (ℕ∪{∞}) (LightProfinite.of PUnit)).inv ≫
        ((LightCondensed.free ℤ).obj (ℕ∪{∞}).toCondensed ◁ lightNullSeqInftySection) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, lightNullSeqInftySection_eq_hom]
  exact (freeTensorIso_natural_right natUnionInftyInftyHom).symm

private lemma infty_section_whiskerLeft_vanish {M : LightCondAb}
    {x : M.obj.obj ⟨LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞}))⟩}
    (hx : M.obj.map inftyLeftHom.op x = 0) :
    (lightNullSeqInftySection ▷ (LightCondensed.free ℤ).obj (ℕ∪{∞}).toCondensed) ≫
      (freeTensorIso (ℕ∪{∞}) (ℕ∪{∞})).hom ≫
      (freeLightCondModAdjunctionHomEquiv (LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞}))) M).symm x =
      0 := by
  let g :=
    (freeLightCondModAdjunctionHomEquiv (LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞}))) M).symm x
  rw [lightNullSeqInftySection_eq_hom, ← Category.assoc,
    freeTensorIso_natural_left natUnionInftyInftyHom, Category.assoc]
  have hsub : (LightCondensed.free ℤ).map
      (lightProfiniteToLightCondSet.map (ptProjLeft ≫ inftyLeftHom)) ≫ g = 0 := by
    apply (freeLightCondModAdjunctionHomEquiv _ M).injective
    rw [freeLight_zero]
    refine (freeLightCondModAdjunctionHomEquiv_comp_left
      (ptProjLeft ≫ inftyLeftHom) M g).trans ?_
    dsimp only [g]
    rw [Equiv.apply_symm_apply]
    change M.obj.map (ptProjLeft ≫ inftyLeftHom).op x = 0
    rw [sheaf_map_comp, hx, map_zero]
  exact (show _ = (LightCondensed.free ℤ).map
    (lightProfiniteToLightCondSet.map (ptProjLeft ≫ inftyLeftHom)) from rfl) ▸ by
    rw [hsub, comp_zero]

private lemma infty_section_whiskerRight_vanish {M : LightCondAb}
    {x : M.obj.obj ⟨LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞}))⟩}
    (hx : M.obj.map inftyRightHom.op x = 0) :
    ((LightCondensed.free ℤ).obj (ℕ∪{∞}).toCondensed ◁ lightNullSeqInftySection) ≫
      (freeTensorIso (ℕ∪{∞}) (ℕ∪{∞})).hom ≫
      (freeLightCondModAdjunctionHomEquiv (LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞}))) M).symm x =
      0 := by
  let g :=
    (freeLightCondModAdjunctionHomEquiv (LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞}))) M).symm x
  rw [lightNullSeqInftySection_eq_hom, ← Category.assoc,
    freeTensorIso_natural_right natUnionInftyInftyHom, Category.assoc]
  have hsub : (LightCondensed.free ℤ).map
      (lightProfiniteToLightCondSet.map (ptProjRight ≫ inftyRightHom)) ≫ g = 0 := by
    apply (freeLightCondModAdjunctionHomEquiv _ M).injective
    rw [freeLight_zero]
    refine (freeLightCondModAdjunctionHomEquiv_comp_left
      (ptProjRight ≫ inftyRightHom) M g).trans ?_
    dsimp only [g]
    rw [Equiv.apply_symm_apply]
    change M.obj.map (ptProjRight ≫ inftyRightHom).op x = 0
    rw [sheaf_map_comp, hx, map_zero]
  exact (show _ = (LightCondensed.free ℤ).map
    (lightProfiniteToLightCondSet.map (ptProjRight ≫ inftyRightHom)) from rfl) ▸ by
    rw [hsub, comp_zero]

private def nullSeqPSquareHomEquiv (M : LightCondAb) :
    (lightNullSeqGenerator ⊗ lightNullSeqGenerator ⟶ M) ≃
      { x : M.obj.obj ⟨LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞}))⟩ //
        M.obj.map inftyLeftHom.op x = 0 ∧ M.obj.map inftyRightHom.op x = 0 } where
  toFun f :=
    ⟨freeLightCondModAdjunctionHomEquiv (LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞}))) M
        ((freeTensorIso (ℕ∪{∞}) (ℕ∪{∞})).inv ≫
          (lightNullSeqGeneratorRetract.r ⊗ₘ lightNullSeqGeneratorRetract.r) ≫ f), by
      constructor
      · have h0 : M.obj.map (ptProjLeft ≫ inftyLeftHom).op
            (freeLightCondModAdjunctionHomEquiv _ M
              ((freeTensorIso (ℕ∪{∞}) (ℕ∪{∞})).inv ≫
                (lightNullSeqGeneratorRetract.r ⊗ₘ lightNullSeqGeneratorRetract.r) ≫ f)) =
            0 := by
          have hl := freeLightCondModAdjunctionHomEquiv_comp_left (ptProjLeft ≫ inftyLeftHom) M
            ((freeTensorIso (ℕ∪{∞}) (ℕ∪{∞})).inv ≫
              (lightNullSeqGeneratorRetract.r ⊗ₘ lightNullSeqGeneratorRetract.r) ≫ f)
          refine hl.symm.trans ?_
          rw [← Category.assoc, free_inftyLeft_conj_inv, Category.assoc, tensorHom_def,
            Category.assoc, ← comp_whiskerRight_assoc, lightNullSeqInftySection_comp_retract_r,
            MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero, freeLight_zero]
        rw [sheaf_map_comp] at h0
        exact sheaf_map_injective_of_surjective ptProjLeft ptProjLeft_surjective M
          (h0.trans (map_zero _).symm)
      · have h0 : M.obj.map (ptProjRight ≫ inftyRightHom).op
            (freeLightCondModAdjunctionHomEquiv _ M
              ((freeTensorIso (ℕ∪{∞}) (ℕ∪{∞})).inv ≫
                (lightNullSeqGeneratorRetract.r ⊗ₘ lightNullSeqGeneratorRetract.r) ≫ f)) =
            0 := by
          have hr := freeLightCondModAdjunctionHomEquiv_comp_left (ptProjRight ≫ inftyRightHom) M
            ((freeTensorIso (ℕ∪{∞}) (ℕ∪{∞})).inv ≫
              (lightNullSeqGeneratorRetract.r ⊗ₘ lightNullSeqGeneratorRetract.r) ≫ f)
          refine hr.symm.trans ?_
          rw [← Category.assoc, free_inftyRight_conj_inv, Category.assoc, tensorHom_def',
            Category.assoc, ← whiskerLeft_comp_assoc, lightNullSeqInftySection_comp_retract_r,
            MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero, freeLight_zero]
        rw [sheaf_map_comp] at h0
        exact sheaf_map_injective_of_surjective ptProjRight ptProjRight_surjective M
          (h0.trans (map_zero _).symm)⟩
  invFun x :=
    (lightNullSeqGeneratorRetract.i ⊗ₘ lightNullSeqGeneratorRetract.i) ≫
      (freeTensorIso (ℕ∪{∞}) (ℕ∪{∞})).hom ≫
      (freeLightCondModAdjunctionHomEquiv (LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞}))) M).symm x.1
  left_inv f := by
    dsimp only
    rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc, ← Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom,
      lightNullSeqGeneratorRetract.retract, MonoidalCategory.tensorHom_id, id_whiskerRight,
      Category.id_comp]
  right_inv x := by
    apply Subtype.ext
    dsimp only
    let g := (freeLightCondModAdjunctionHomEquiv (LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞}))) M).symm x.1
    have hL0 := infty_section_whiskerLeft_vanish x.2.1
    have hR0 := infty_section_whiskerRight_vanish x.2.2
    have h1 : (lightNullSeqGeneratorRetract.r ⊗ₘ lightNullSeqGeneratorRetract.r) ≫
        (lightNullSeqGeneratorRetract.i ⊗ₘ lightNullSeqGeneratorRetract.i) ≫
        (freeTensorIso (ℕ∪{∞}) (ℕ∪{∞})).hom ≫ g =
        (freeTensorIso (ℕ∪{∞}) (ℕ∪{∞})).hom ≫ g := by
      rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
        lightNullSeqGeneratorRetract_r_comp_i, tensorHom_def, Category.assoc,
        whiskerLeft_sub_lightCondAb, whiskerLeft_id, Preadditive.sub_comp,
        Category.id_comp, whiskerLeft_comp_assoc, hR0, comp_zero, sub_zero,
        sub_whiskerRight_lightCondAb, id_whiskerRight, Preadditive.sub_comp,
        Category.id_comp, comp_whiskerRight_assoc, hL0, comp_zero, sub_zero]
    rw [h1, Iso.inv_hom_id_assoc]
    exact Equiv.apply_symm_apply _ x.1

private def nullSeqPPairMor :
    lightNullSeqGenerator ⊗ lightNullSeqGenerator ⟶ lightNullSeqGenerator :=
  (lightNullSeqGeneratorRetract.i ⊗ₘ lightNullSeqGeneratorRetract.i) ≫
    (freeTensorIso (ℕ∪{∞}) (ℕ∪{∞})).hom ≫
    (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map natPairOnePointHom) ≫
    lightNullSeqGeneratorRetract.r

private lemma nullSeqPPairMor_precomp_eq (M : LightCondAb) (f : lightNullSeqGenerator ⟶ M) :
    (nullSeqPSquareHomEquiv M (nullSeqPPairMor ≫ f)).1 =
      M.obj.map natPairOnePointHom.op (nullSeqPHomEquiv M f).1 := by
  rw [nullSeqPHomEquiv_apply]
  dsimp only [nullSeqPSquareHomEquiv, nullSeqPPairMor, Equiv.coe_fn_mk]
  have h1 : (freeTensorIso (ℕ∪{∞}) (ℕ∪{∞})).inv ≫
      (lightNullSeqGeneratorRetract.r ⊗ₘ lightNullSeqGeneratorRetract.r) ≫
      ((lightNullSeqGeneratorRetract.i ⊗ₘ lightNullSeqGeneratorRetract.i) ≫
        (freeTensorIso (ℕ∪{∞}) (ℕ∪{∞})).hom ≫
        (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map natPairOnePointHom) ≫
        lightNullSeqGeneratorRetract.r) ≫ f =
      (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map natPairOnePointHom) ≫
        lightNullSeqGeneratorRetract.r ≫ f := by
    let g : (LightCondensed.free ℤ).obj (LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞}))).toCondensed ⟶
        M :=
      (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map natPairOnePointHom) ≫
        lightNullSeqGeneratorRetract.r ≫ f
    have hgx : M.obj.map inftyLeftHom.op (freeLightCondModAdjunctionHomEquiv _ M g) = 0 ∧
        M.obj.map inftyRightHom.op (freeLightCondModAdjunctionHomEquiv _ M g) = 0 := by
      have hvanish : ∀ (h : (ℕ∪{∞}) ⟶ LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞})))
          (_ : h ≫ natPairOnePointHom =
            ConcreteCategory.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩ ≫
              natUnionInftyInftyHom),
          M.obj.map h.op (freeLightCondModAdjunctionHomEquiv _ M g) = 0 := by
        intro h hcomp
        refine (freeLightCondModAdjunctionHomEquiv_comp_left h M g).symm.trans ?_
        dsimp only [g]
        rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hcomp,
          Functor.map_comp, Functor.map_comp, Category.assoc, ← lightNullSeqInftySection_eq_hom,
          ← Category.assoc lightNullSeqInftySection, lightNullSeqInftySection_comp_retract_r,
          zero_comp, comp_zero, freeLight_zero]
      exact ⟨hvanish inftyLeftHom rfl,
        hvanish inftyRightHom (by ext s; cases s using OnePoint.rec <;> rfl)⟩
    have hR := congrArg Subtype.val
      ((nullSeqPSquareHomEquiv M).right_inv ⟨freeLightCondModAdjunctionHomEquiv _ M g, hgx⟩)
    dsimp only [nullSeqPSquareHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at hR
    rw [Equiv.symm_apply_apply] at hR
    simpa only [g, Category.assoc] using (freeLightCondModAdjunctionHomEquiv _ M).injective hR
  rw [h1]
  exact freeLightCondModAdjunctionHomEquiv_comp_left natPairOnePointHom M
    (lightNullSeqGeneratorRetract.r ≫ f)

private def natPairBdryHom :
    LightProfinite.of ((ℕ∪{∞}) ⊕ (ℕ∪{∞})) ⟶ LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞})) :=
  ConcreteCategory.ofHom
    ⟨Sum.elim (fun s ↦ ((∞ : OnePoint ℕ), s)) (fun s ↦ (s, (∞ : OnePoint ℕ))),
      continuous_sum_dom.mpr ⟨continuous_const.prodMk continuous_id,
        continuous_id.prodMk continuous_const⟩⟩

private lemma natPairBdryHom_comp :
    natPairBdryHom ≫ natPairOnePointHom =
      ConcreteCategory.ofHom ⟨fun _ ↦ (∞ : OnePoint ℕ), continuous_const⟩ := by
  ext s
  cases s with
  | inl s => rfl
  | inr s => cases s using OnePoint.rec <;> rfl

private def natPairCoverDiag :
    LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞})) ⟶
      (pullback.cone natPairOnePointHom natPairOnePointHom).pt :=
  pullback.lift (𝟙 _) (𝟙 _) rfl

private def natPairCoverBdry :
    LightProfinite.of
        (LightProfinite.of ((ℕ∪{∞}) ⊕ (ℕ∪{∞})) × LightProfinite.of ((ℕ∪{∞}) ⊕ (ℕ∪{∞}))) ⟶
      (pullback.cone natPairOnePointHom natPairOnePointHom).pt :=
  pullback.lift
    (ConcreteCategory.ofHom ⟨Prod.fst, continuous_fst⟩ ≫ natPairBdryHom)
    (ConcreteCategory.ofHom ⟨Prod.snd, continuous_snd⟩ ≫ natPairBdryHom)
    (by rw [Category.assoc, Category.assoc, natPairBdryHom_comp]; rfl)

private def natPairPullbackCover :
    LightProfinite.of (LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞})) ⊕
        LightProfinite.of (LightProfinite.of ((ℕ∪{∞}) ⊕ (ℕ∪{∞})) ×
          LightProfinite.of ((ℕ∪{∞}) ⊕ (ℕ∪{∞})))) ⟶
      (pullback.cone natPairOnePointHom natPairOnePointHom).pt :=
  ConcreteCategory.ofHom
    ⟨Sum.elim natPairCoverDiag natPairCoverBdry,
      continuous_sum_dom.mpr
        ⟨natPairCoverDiag.hom.hom.continuous, natPairCoverBdry.hom.hom.continuous⟩⟩

private lemma natPairPullbackCover_surjective : Function.Surjective natPairPullbackCover := by
  intro z
  let S := (ℕ∪{∞})
  let p := pullback.cone natPairOnePointHom natPairOnePointHom
  let hp : IsLimit p := pullback.isLimit natPairOnePointHom natPairOnePointHom
  have hcovL_fst : natPairCoverDiag ≫ p.fst = 𝟙 _ := pullback.lift_fst _ _ _
  have hcovL_snd : natPairCoverDiag ≫ p.snd = 𝟙 _ := pullback.lift_snd _ _ _
  have hcovR_fst :
      natPairCoverBdry ≫ p.fst =
        ConcreteCategory.ofHom ⟨Prod.fst, continuous_fst⟩ ≫ natPairBdryHom :=
    pullback.lift_fst _ _ _
  have hcovR_snd :
      natPairCoverBdry ≫ p.snd =
        ConcreteCategory.ofHom ⟨Prod.snd, continuous_snd⟩ ≫ natPairBdryHom :=
    pullback.lift_snd _ _ _
  let a : S × S := p.fst z
  let b : S × S := p.snd z
  have hq : natPairOnePointFun a = natPairOnePointFun b :=
    ConcreteCategory.congr_hom p.condition z
  have hpt_eq : ∀ w : p.pt, p.fst w = a → p.snd w = b → w = z := fun w hw₁ hw₂ ↦ by
    let f₁ : LightProfinite.of PUnit ⟶ p.pt :=
      ConcreteCategory.ofHom ⟨fun _ ↦ w, continuous_const⟩
    let f₂ : LightProfinite.of PUnit ⟶ p.pt :=
      ConcreteCategory.ofHom ⟨fun _ ↦ z, continuous_const⟩
    have h12 : f₁ = f₂ := PullbackCone.IsLimit.hom_ext hp
      (ConcreteCategory.hom_ext _ _ fun _ ↦ hw₁)
      (ConcreteCategory.hom_ext _ _ fun _ ↦ hw₂)
    exact ConcreteCategory.congr_hom h12 PUnit.unit
  by_cases hab : a = b
  · refine ⟨Sum.inl a, hpt_eq (natPairCoverDiag a) ?_ ?_⟩
    · change (natPairCoverDiag ≫ p.fst) a = a
      rw [hcovL_fst]
      rfl
    · change (natPairCoverDiag ≫ p.snd) a = b
      rw [hcovL_snd]
      exact hab
  · have hbdry_mem : ∀ w : S × S, natPairOnePointFun w = (∞ : OnePoint ℕ) →
        ∃ u : S ⊕ S, natPairBdryHom u = w := by
      rintro ⟨w₁, w₂⟩ hw
      cases w₁ using OnePoint.rec with
      | infty => exact ⟨Sum.inl w₂, rfl⟩
      | coe m =>
        cases w₂ using OnePoint.rec with
        | infty => exact ⟨Sum.inr (OnePoint.some m), rfl⟩
        | coe n => exact absurd hw (Option.some_ne_none _)
    have hqa : natPairOnePointFun a = (∞ : OnePoint ℕ) := by
      rcases a with ⟨a₁, a₂⟩
      rcases b with ⟨b₁, b₂⟩
      cases a₁ using OnePoint.rec with
      | infty => rfl
      | coe m₁ =>
        cases a₂ using OnePoint.rec with
        | infty => rfl
        | coe n₁ =>
          cases b₁ using OnePoint.rec with
          | infty => exact hq
          | coe m₂ =>
            cases b₂ using OnePoint.rec with
            | infty => exact hq
            | coe n₂ =>
              have hp_eq := Nat.pair_eq_pair.mp (Option.some.inj hq)
              exact absurd (Prod.ext (congrArg Option.some hp_eq.1)
                (congrArg Option.some hp_eq.2)) hab
    obtain ⟨u, hu⟩ := hbdry_mem a hqa
    obtain ⟨v, hv⟩ := hbdry_mem b (hq.symm.trans hqa)
    refine ⟨Sum.inr (u, v), hpt_eq (natPairCoverBdry (u, v)) ?_ ?_⟩
    · change (natPairCoverBdry ≫ p.fst) (u, v) = a
      rw [hcovR_fst]
      exact hu
    · change (natPairCoverBdry ≫ p.snd) (u, v) = b
      rw [hcovR_snd]
      exact hv

private lemma nullSeqPPairMor_precomp_bijective (M : LightCondAb) :
    Function.Bijective (fun f : lightNullSeqGenerator ⟶ M ↦ nullSeqPPairMor ≫ f) := by
  let S := (ℕ∪{∞})
  constructor
  · -- Step 1: Injectivity via surjectivity of `natPairOnePointHom` and the equalizer condition.
    intro f₁ f₂ hEq
    dsimp only at hEq
    apply (nullSeqPHomEquiv M).injective
    apply Subtype.ext
    refine sheaf_map_injective_of_surjective
      natPairOnePointHom natPairOnePointHom_surjective M ?_
    rw [← nullSeqPPairMor_precomp_eq, ← nullSeqPPairMor_precomp_eq, hEq]
  · -- Step 2: Surjectivity by descending a boundary-vanishing section along `natPairOnePointHom`.
    intro g
    let x := nullSeqPSquareHomEquiv M g
    have : EffectiveEpi natPairOnePointHom :=
      (LightProfinite.effectiveEpi_iff_surjective natPairOnePointHom).mpr
        natPairOnePointHom_surjective
    let p := pullback.cone natPairOnePointHom natPairOnePointHom
    have hp : IsLimit p := pullback.isLimit natPairOnePointHom natPairOnePointHom
    have hfork := (LightCondensed.equalizerCondition M natPairOnePointHom p hp).some
    have hcovL_fst : natPairCoverDiag ≫ p.fst = 𝟙 _ := pullback.lift_fst _ _ _
    have hcovL_snd : natPairCoverDiag ≫ p.snd = 𝟙 _ := pullback.lift_snd _ _ _
    have hcovR_fst :
        natPairCoverBdry ≫ p.fst =
          ConcreteCategory.ofHom ⟨Prod.fst, continuous_fst⟩ ≫ natPairBdryHom :=
      pullback.lift_fst _ _ _
    have hcovR_snd :
        natPairCoverBdry ≫ p.snd =
          ConcreteCategory.ofHom ⟨Prod.snd, continuous_snd⟩ ≫ natPairBdryHom :=
      pullback.lift_snd _ _ _
    -- Step 3: Verify `M(p.fst)(x) = M(p.snd)(x)` on the diagonal and boundary-square pieces.
    have hbdry_zero : M.obj.map natPairBdryHom.op x.1 = 0 := by
      refine sheaf_eq_of_sum_inl_inr (A := S) (B := S) M ?_ ?_
      · rw [map_zero, ← sheaf_map_comp]; exact x.2.1
      · rw [map_zero, ← sheaf_map_comp]; exact x.2.2
    have hEq_pb : M.obj.map p.fst.op x.1 = M.obj.map p.snd.op x.1 := by
      refine sheaf_map_injective_of_surjective
        natPairPullbackCover natPairPullbackCover_surjective M ?_
      refine sheaf_eq_of_sum_inl_inr M ?_ ?_
      · rw [← sheaf_map_comp, ← sheaf_map_comp, ← sheaf_map_comp, ← sheaf_map_comp]
        have h1 : ConcreteCategory.ofHom ⟨Sum.inl, continuous_inl⟩ ≫ natPairPullbackCover =
            natPairCoverDiag := rfl
        rw [h1, hcovL_fst, hcovL_snd]
      · rw [← sheaf_map_comp, ← sheaf_map_comp, ← sheaf_map_comp, ← sheaf_map_comp]
        have h2 : ConcreteCategory.ofHom ⟨Sum.inr, continuous_inr⟩ ≫ natPairPullbackCover =
            natPairCoverBdry := rfl
        rw [h2, hcovR_fst, hcovR_snd, sheaf_map_comp, sheaf_map_comp,
          hbdry_zero, map_zero, map_zero]
    -- Step 4: Lift `x` along the equalizer fork and check vanishing at `∞`.
    have hcond :
        zSpanHom x.1 ≫ M.obj.map p.fst.op = zSpanHom x.1 ≫ M.obj.map p.snd.op := by
      refine ModuleCat.hom_ext <| LinearMap.ext_ring ?_
      rw [zSpanHom_comp_one, zSpanHom_comp_one]
      exact hEq_pb
    let fk : Fork (M.obj.map p.fst.op) (M.obj.map p.snd.op) := Fork.ofι (zSpanHom x.1) hcond
    let fl := hfork.lift fk
    let y : M.obj.obj ⟨S⟩ := fl.hom (1 : ℤ)
    have hy_eq : M.obj.map natPairOnePointHom.op y = x.1 := by
      have hf := LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom
        (hfork.fac fk WalkingParallelPair.zero)) (1 : ℤ)
      change (fl ≫ M.obj.map natPairOnePointHom.op).hom (1 : ℤ) =
        (zSpanHom x.1).hom (1 : ℤ) at hf
      rw [zSpanHom_one] at hf
      exact hf
    have hy_inf : M.obj.map natUnionInftyInftyHom.op y = 0 := by
      have hcomp : (natUnionInftyInftyHom ≫ inftyLeftHom) ≫ natPairOnePointHom =
          natUnionInftyInftyHom := rfl
      rw [← hcomp, sheaf_map_comp, hy_eq, sheaf_map_comp, x.2.1, map_zero]
    let f : lightNullSeqGenerator ⟶ M := (nullSeqPHomEquiv M).symm ⟨y, hy_inf⟩
    refine ⟨f, (nullSeqPSquareHomEquiv M).injective (Subtype.ext ?_)⟩
    rw [nullSeqPPairMor_precomp_eq]
    dsimp only [f]
    rw [Equiv.apply_symm_apply]
    exact hy_eq

/-- **Null-sequence tensor idempotence**:
`lightNullSeqGenerator ⊗ lightNullSeqGenerator ≅ lightNullSeqGenerator` in `LightCondAb`,
proved via the continuous surjection `q : (ℕ ∪ {∞}) × (ℕ ∪ {∞}) ↠ ℕ ∪ {∞}` built from `Nat.pair`
and the regular-topology equalizer condition. -/
def nullSeqPTensorNullSeqPIso :
    lightNullSeqGenerator ⊗ lightNullSeqGenerator ≅ lightNullSeqGenerator :=
  let hsurj :=
    (nullSeqPPairMor_precomp_bijective (lightNullSeqGenerator ⊗ lightNullSeqGenerator)).2 (𝟙 _)
  have hch :
      nullSeqPPairMor ≫ hsurj.choose = 𝟙 (lightNullSeqGenerator ⊗ lightNullSeqGenerator) :=
    hsurj.choose_spec
  { hom := nullSeqPPairMor
    inv := hsurj.choose
    hom_inv_id := hch
    inv_hom_id := (nullSeqPPairMor_precomp_bijective lightNullSeqGenerator).1 (by
      dsimp only
      rw [← Category.assoc, hch, Category.id_comp, Category.comp_id]) }

end NullSeqIdempotence

end

end PaperLib.Condensed.Solid
