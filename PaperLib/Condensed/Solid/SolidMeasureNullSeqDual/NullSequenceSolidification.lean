/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Condensed.Solid.SolidMeasureNullSeqDual.ProfiniteMeasureTensor

import PaperLib.Condensed.Solid.SolidMeasureNullSeqDual.MeasureDualTensor
import PaperLib.Condensed.Solid.SolidMeasureNullSeqDual.NullSequenceEvaluation
import PaperLib.Condensed.Solid.SolidMeasureNullSeqDual.NullSequenceIdempotence
import Mathlib.Condensed.Light.Explicit

/-!
# Null-Sequence Solidification and Completed Solid Tensor Products

This module establishes the Clausen--Scholze null-sequence presentation of `∏_ℕ ℤ_disc` and the
completed solid tensor product formula for countable products of discrete integers on the canonical
`Condensed.NuclearLiquidSolid` carriers under standard Lean axioms.

## Main definitions

* `PaperLib.Condensed.Solid.nullSeqToProdNat`: canonical morphism
  `lightNullSeqGenerator ⟶ lightPiDiscreteInt ℕ` whose `k`-th coordinate evaluates on `ℕ∪{∞}`
  to the indicator `1_{{k}}`.
* `PaperLib.Condensed.Solid.nullSeqProdIntHomEquiv`: additive isomorphism
  `(lightPiDiscreteInt ℕ ⟶ M) ≃+ (lightNullSeqGenerator ⟶ M)` induced by precomposition with
  `nullSeqToProdNat` for every light-solid condensed abelian group `M`.
* `PaperLib.Condensed.Solid.solidifyNullSeqPIsoProdInt`: solidification isomorphism
  `P^■ ≅ ∏_ℕ ℤ_disc` in `LightCondAb`.
* `PaperLib.Condensed.Solid.solidTensorProductProdIntCompletedProdIso`: completed solid tensor
  product isomorphism `(∏_I ℤ_disc) ⊗^■ (∏_J ℤ_disc) ≅ ∏_{I × J} ℤ_disc` for all countable
  index types `I` and `J`.

## Main results

* `PaperLib.Condensed.Solid.nullSeqProdIntHomEquiv_apply`,
  `PaperLib.Condensed.Solid.nullSeqToProdNat_comp_nullSeqProdIntHomEquiv_symm`: forward and
  universal extension formulas for `nullSeqProdIntHomEquiv`.
* `PaperLib.Condensed.Solid.solidifyUnit_comp_solidifyNullSeqPIsoProdInt_hom`,
  `PaperLib.Condensed.Solid.nullSeqToProdNat_comp_solidifyNullSeqPIsoProdInt_inv`: factorization
  identities for `solidifyNullSeqPIsoProdInt`.

## References

* Peter Scholze, *Lectures on Condensed Mathematics*, 2019,
  https://www.math.uni-bonn.de/people/scholze/Condensed.pdf, Lectures V--VI.
* [B. Bhatt and P. Scholze, *The pro-étale topology for schemes*][proetale2015] (2015),
  Astérisque, 99--201, ISBN 978-2-85629-805-3, Zbl 1351.19001.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006),
  Springer Berlin Heidelberg, doi:10.1007/3-540-27950-4.

## Tags

condensed mathematics, light condensed abelian groups, solid modules, null-sequence generator,
completed tensor product
-/

public section

open CategoryTheory Limits Opposite Condensed
open PaperLib.Condensed.AbExactness Condensed.SolidStability
open Condensed.NuclearLiquidSolid Condensed.SixFuncSolidMeasures
open MonoidalCategory LightProfinite OnePoint
open scoped ZeroObject Cardinal Condensed.SixFuncSolidMeasures

namespace PaperLib.Condensed.Solid

noncomputable section

section NullSeqSolidification

private def prodPi (I : Type) (i : I) : lightPiDiscreteInt I ⟶ lightDiscreteInt :=
  eqToHom (lightPiDiscreteInt_def I) ≫ Pi.π (fun _ : I ↦ lightDiscreteInt) i

private def prodLift {I : Type} {X : LightCondAb} (f : I → (X ⟶ lightDiscreteInt)) :
    X ⟶ lightPiDiscreteInt I :=
  Pi.lift f ≫ eqToHom (lightPiDiscreteInt_def I).symm

@[simp] private lemma prodLift_π {I : Type} {X : LightCondAb}
    (f : I → (X ⟶ lightDiscreteInt)) (i : I) :
    prodLift f ≫ prodPi I i = f i := by
  dsimp only [prodLift, prodPi]
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Limits.Pi.lift_comp_π]

private lemma prod_hom_ext {I : Type} {X : LightCondAb} {f g : X ⟶ lightPiDiscreteInt I}
    (h : ∀ i, f ≫ prodPi I i = g ≫ prodPi I i) : f = g := by
  apply (cancel_mono (eqToHom (lightPiDiscreteInt_def I))).mp
  apply Pi.hom_ext
  intro i
  simpa only [prodPi, Category.assoc] using h i

private abbrev evalSec (T : LightProfinite.{0}) : LightCondAb ⥤ ModuleCat.{0} ℤ :=
  sheafToPresheaf (coherentTopology LightProfinite.{0}) (ModuleCat.{0} ℤ) ⋙
    (evaluation _ _).obj ⟨T⟩

private lemma lightProdIntSec_fac {I : Type} (T : LightProfinite.{0})
    (hc : IsLimit ((evalSec T).mapCone
      (limit.cone (Discrete.functor fun _ : I ↦ lightDiscreteInt))))
    (g : I → LocallyConstant T ℤ) (i : I) :
    (prodPi I i ≫ eqToHom lightDiscreteInt_def).hom.app ⟨T⟩
        ((hc.lift
          { pt := ModuleCat.of ℤ ℤ
            π :=
              { app := fun ⟨j⟩ ↦
                  zSpanHom (X := (evalSec T).obj (lightDiscrete (ModuleCat.of ℤ ℤ))) (g j) ≫
                    (evalSec T).map (eqToHom lightDiscreteInt_def.symm)
                naturality := fun {j k} f ↦ by
                  cases j; cases k; cases Discrete.eq_of_hom f; simp } }).hom (1 : ℤ)) =
      g i := by
  let cP := (evalSec T).mapCone (limit.cone (Discrete.functor fun _ : I ↦ lightDiscreteInt))
  let proj := prodPi I i ≫ eqToHom lightDiscreteInt_def
  let toCone : Cone (Discrete.functor (fun _ : I ↦ lightDiscreteInt) ⋙ evalSec T) :=
    { pt := ModuleCat.of ℤ ℤ
      π :=
        { app := fun ⟨j⟩ ↦
            zSpanHom (X := (evalSec T).obj (lightDiscrete (ModuleCat.of ℤ ℤ))) (g j) ≫
              (evalSec T).map (eqToHom lightDiscreteInt_def.symm)
          naturality := fun {j k} f ↦ by
            cases j; cases k; cases Discrete.eq_of_hom f; simp } }
  have h1 := hc.fac toCone ⟨i⟩
  have h2 : (hc.lift toCone ≫ cP.π.app ⟨i⟩) ≫ (evalSec T).map (eqToHom lightDiscreteInt_def) =
      zSpanHom (X := (evalSec T).obj (lightDiscrete (ModuleCat.of ℤ ℤ))) (g i) := by
    rw [h1]
    dsimp only [toCone]
    rw [Category.assoc, ← (evalSec T).map_comp, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have h3 := LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom h2) (1 : ℤ)
  change ((hc.lift toCone ≫ (evalSec T).map proj).hom) (1 : ℤ) =
      (zSpanHom (X := (evalSec T).obj (lightDiscrete (ModuleCat.of ℤ ℤ))) (g i)).hom (1 : ℤ) at h3
  exact h3.trans (zSpanHom_one _)

private def lightProdIntSec (I : Type) (T : LightProfinite.{0}) :
    (lightPiDiscreteInt I).obj.obj ⟨T⟩ ≃+ (I → LocallyConstant T ℤ) := by
  let cP := (evalSec T).mapCone (limit.cone (Discrete.functor fun _ : I ↦ lightDiscreteInt))
  have hc : IsLimit cP := isLimitOfPreserves (evalSec T) (limit.isLimit _)
  let proj (i : I) : lightPiDiscreteInt I ⟶ lightDiscrete (ModuleCat.of ℤ ℤ) :=
    prodPi I i ≫ eqToHom lightDiscreteInt_def
  let toCone (g : I → LocallyConstant T ℤ) :
      Cone (Discrete.functor (fun _ : I ↦ lightDiscreteInt) ⋙ evalSec T) :=
    { pt := ModuleCat.of ℤ ℤ
      π :=
        { app := fun ⟨i⟩ ↦
            zSpanHom (X := (evalSec T).obj (lightDiscrete (ModuleCat.of ℤ ℤ))) (g i) ≫
              (evalSec T).map (eqToHom lightDiscreteInt_def.symm)
          naturality := fun {j k} f ↦ by
            cases j; cases k; cases Discrete.eq_of_hom f; simp } }
  exact
    { toFun := fun x i ↦ (proj i).hom.app ⟨T⟩ x
      invFun := fun g ↦ (hc.lift (toCone g)).hom (1 : ℤ)
      left_inv := fun x ↦ by
        let y' : cP.pt := (hc.lift (toCone fun i ↦ (proj i).hom.app ⟨T⟩ x)).hom (1 : ℤ)
        let x' : cP.pt := x
        have hxy : zSpanHom (X := cP.pt) y' = zSpanHom (X := cP.pt) x' :=
          hc.hom_ext fun ⟨i⟩ ↦ by
            apply (cancel_mono ((evalSec T).map (eqToHom lightDiscreteInt_def))).mp
            refine ModuleCat.hom_ext <| LinearMap.ext_ring ?_
            change ((zSpanHom y' ≫ (evalSec T).map (proj i)).hom) (1 : ℤ) =
              ((zSpanHom x' ≫ (evalSec T).map (proj i)).hom) (1 : ℤ)
            rw [zSpanHom_comp_one, zSpanHom_comp_one]
            exact lightProdIntSec_fac T hc (fun j ↦ (proj j).hom.app ⟨T⟩ x) i
        have h1 := LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom hxy) (1 : ℤ)
        rw [zSpanHom_one, zSpanHom_one] at h1
        exact h1
      right_inv := fun g ↦ funext fun i ↦ lightProdIntSec_fac T hc g i
      map_add' := fun x₁ x₂ ↦ funext fun i ↦ map_add ((proj i).hom.app ⟨T⟩).hom x₁ x₂ }

private lemma lightProdIntSec_apply {I : Type} {T : LightProfinite.{0}}
    (x : (lightPiDiscreteInt I).obj.obj ⟨T⟩) (i : I) :
    lightProdIntSec I T x i =
      (prodPi I i ≫ eqToHom lightDiscreteInt_def).hom.app ⟨T⟩ x :=
  rfl

private lemma lightProdIntSec_map {I : Type} {S T : LightProfinite.{0}} (f : S ⟶ T)
    (x : (lightPiDiscreteInt I).obj.obj ⟨T⟩) (i : I) :
    lightProdIntSec I S ((lightPiDiscreteInt I).obj.map f.op x) i =
      (lightProdIntSec I T x i).comap f.hom.hom := by
  rw [lightProdIntSec_apply, lightProdIntSec_apply]
  exact LightCondMod.hom_naturality_apply ℤ
    (prodPi I i ≫ eqToHom lightDiscreteInt_def) f.op x

private lemma isOpen_singleton_some (k : ℕ) : IsOpen ({OnePoint.some k} : Set (OnePoint ℕ)) :=
  (OnePoint.isOpen_iff_of_notMem (Option.some_ne_none k).symm).mpr (isOpen_discrete _)

private lemma isOpen_pair_pred (P : ℕ → ℕ → Prop) :
    IsOpen {p : OnePoint ℕ × OnePoint ℕ |
      match p with | (Option.some m, Option.some n) => P m n | _ => False} := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨x, z⟩ hxz
  cases x using OnePoint.rec with
  | infty => exact hxz.elim
  | coe m =>
    cases z using OnePoint.rec with
    | infty => exact hxz.elim
    | coe n =>
      refine ⟨{OnePoint.some m} ×ˢ {OnePoint.some n}, ?_,
        (isOpen_singleton_some m).prod (isOpen_singleton_some n), ⟨rfl, rfl⟩⟩
      rintro ⟨x', z'⟩ ⟨hx', hz'⟩
      rw [Set.mem_singleton_iff] at hx' hz'
      subst hx'
      subst hz'
      exact hxz

private def indicatorNatLC (k : ℕ) : LocallyConstant (ℕ∪{∞}) ℤ := by
  classical
  exact
    { toFun := fun x ↦ if x = OnePoint.some k then 1 else 0
      isLocallyConstant := by
        rw [IsLocallyConstant.iff_isOpen_fiber]
        intro z
        have hopen : IsOpen ({OnePoint.some k} : Set (OnePoint ℕ)) := isOpen_singleton_some k
        have hcompl : IsOpen ({OnePoint.some k}ᶜ : Set (OnePoint ℕ)) := by
          rw [OnePoint.isOpen_iff_of_mem (Option.some_ne_none k).symm]
          refine ⟨isClosed_discrete _, Set.Finite.isCompact ?_⟩
          have hEq : (OnePoint.some ⁻¹' ({OnePoint.some k}ᶜ : Set (OnePoint ℕ)))ᶜ = {k} := by
            ext n; simp
          rw [hEq]; exact Set.finite_singleton k
        by_cases h1 : (1 : ℤ) = z
        · subst h1; convert hopen using 1; ext x; by_cases hx : x = OnePoint.some k <;> simp [hx]
        · by_cases h0 : (0 : ℤ) = z
          · subst h0; convert hcompl using 1; ext x; by_cases hx : x = OnePoint.some k <;> simp [hx]
          · convert isOpen_empty using 1; ext x
            by_cases hx : x = OnePoint.some k <;> simp [hx, h1, h0] }

/-- The canonical morphism `α : lightNullSeqGenerator ⟶ ∏_ℕ ℤ_disc` whose `k`-th coordinate
evaluates on `ℕ∪{∞}` to the indicator function `1_{{k}}`. -/
def nullSeqToProdNat : lightNullSeqGenerator ⟶ lightPiDiscreteInt ℕ :=
  prodLift fun k : ℕ ↦
    lightNullSeqGeneratorRetract.i ≫
      (freeLightCondModAdjunctionHomEquiv (ℕ∪{∞}) (lightDiscrete (ModuleCat.of ℤ ℤ))).symm
        (indicatorNatLC k) ≫
      eqToHom lightDiscreteInt_def.symm

private lemma nullSeqToProdNat_sec (k : ℕ) :
    lightProdIntSec ℕ (ℕ∪{∞}) (nullSeqPHomEquiv (lightPiDiscreteInt ℕ) nullSeqToProdNat).1 k =
      indicatorNatLC k := by
  rw [lightProdIntSec_apply, nullSeqPHomEquiv_apply]
  rw [← freeLightCondModAdjunctionHomEquiv_comp_right, Category.assoc]
  have hpi : nullSeqToProdNat ≫ prodPi ℕ k ≫ eqToHom lightDiscreteInt_def =
      lightNullSeqGeneratorRetract.i ≫
        (freeLightCondModAdjunctionHomEquiv (ℕ∪{∞})
          (lightDiscrete (ModuleCat.of ℤ ℤ))).symm (indicatorNatLC k) := by
    dsimp only [nullSeqToProdNat]
    rw [← Category.assoc, prodLift_π, Category.assoc, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  rw [hpi, ← Category.assoc, lightNullSeqGeneratorRetract_r_comp_i, Preadditive.sub_comp,
    Category.id_comp, Category.assoc]
  have hinf0 :
      lightNullSeqInftySection ≫
        (freeLightCondModAdjunctionHomEquiv (ℕ∪{∞}) (lightDiscrete (ModuleCat.of ℤ ℤ))).symm
          (indicatorNatLC k) = 0 := by
    apply (freeLightCondModAdjunctionHomEquiv _ _).injective
    have hzero :
        freeLightCondModAdjunctionHomEquiv (LightProfinite.of PUnit)
          (lightDiscrete (ModuleCat.of ℤ ℤ)) 0 = 0 := by
      simpa using freeLightCondModAdjunctionHomEquiv_comp_right (LightProfinite.of PUnit)
        (0 : (LightCondensed.free ℤ).obj (LightProfinite.of PUnit).toCondensed ⟶
          lightDiscrete (ModuleCat.of ℤ ℤ))
        (0 : lightDiscrete (ModuleCat.of ℤ ℤ) ⟶ lightDiscrete (ModuleCat.of ℤ ℤ))
    rw [hzero, lightNullSeqInftySection_eq_hom]
    refine (freeLightCondModAdjunctionHomEquiv_comp_left natUnionInftyInftyHom _ _).trans ?_
    have hap :
        freeLightCondModAdjunctionHomEquiv (ℕ∪{∞}) (lightDiscrete (ModuleCat.of ℤ ℤ))
          ((freeLightCondModAdjunctionHomEquiv (ℕ∪{∞})
            (lightDiscrete (ModuleCat.of ℤ ℤ))).symm (indicatorNatLC k)) =
          indicatorNatLC k := Equiv.apply_symm_apply _ _
    rw [hap]
    refine LocallyConstant.ext fun ⟨⟩ ↦ ?_
    classical
    change (if (∞ : OnePoint ℕ) = OnePoint.some k then (1 : ℤ) else 0) = 0
    simp
  rw [hinf0, comp_zero, sub_zero]
  exact Equiv.apply_symm_apply (freeLightCondModAdjunctionHomEquiv (ℕ∪{∞})
    (lightDiscrete (ModuleCat.of ℤ ℤ))) (indicatorNatLC k)

private def evalBlock {M : LightCondAb} (hM : IsSolid M) (f : lightNullSeqGenerator ⟶ M)
    (T : LightProfinite.{0}) (a : (lightPiDiscreteInt ℕ).obj.obj ⟨T⟩) : M.obj.obj ⟨T⟩ :=
  let s := lightProdIntSec ℕ T a
  let B := boundOfZ s
  evalBlockD hM f (fun k ↦ posPartLC (s k)) B (one_le_boundOfZ s) -
    evalBlockD hM f (fun k ↦ negPartLC (s k)) B (one_le_boundOfZ s)

private lemma evalBlock_eq_of_bound {M : LightCondAb} (hM : IsSolid M)
    (f : lightNullSeqGenerator ⟶ M) {T : LightProfinite.{0}}
    (a : (lightPiDiscreteInt ℕ).obj.obj ⟨T⟩) {B : ℕ → ℕ} (hB : ∀ k, 1 ≤ B k)
    (hp : ∀ k t, posPartLC (lightProdIntSec ℕ T a k) t ≤ B k)
    (hn : ∀ k t, negPartLC (lightProdIntSec ℕ T a k) t ≤ B k) :
    evalBlock hM f T a =
      evalBlockD hM f (fun k ↦ posPartLC (lightProdIntSec ℕ T a k)) B hB -
        evalBlockD hM f (fun k ↦ negPartLC (lightProdIntSec ℕ T a k)) B hB :=
  evalBlockD_cancel hM f _ _ _ _ _ hB _ hB
    (fun k t ↦ posPartLC_le_boundOfZ _ k t) hp
    (fun k t ↦ negPartLC_le_boundOfZ _ k t) hn
    (fun _ _ ↦ rfl)

private lemma evalBlock_add {M : LightCondAb} (hM : IsSolid M) (f : lightNullSeqGenerator ⟶ M)
    (T : LightProfinite.{0}) (a b : (lightPiDiscreteInt ℕ).obj.obj ⟨T⟩) :
    evalBlock hM f T (a + b) = evalBlock hM f T a + evalBlock hM f T b := by
  let sa := lightProdIntSec ℕ T a
  let sb := lightProdIntSec ℕ T b
  let sab := lightProdIntSec ℕ T (a + b)
  let Ba := boundOfZ sa
  let Bb := boundOfZ sb
  have hcancel :
      evalBlockD hM f (fun k ↦ posPartLC (sab k)) (boundOfZ sab) (one_le_boundOfZ sab) -
        evalBlockD hM f (fun k ↦ negPartLC (sab k)) (boundOfZ sab) (one_le_boundOfZ sab) =
      evalBlockD hM f (fun k ↦ posPartLC (sa k) + posPartLC (sb k))
          (fun k ↦ Ba k + Bb k) (fun k ↦ le_trans (one_le_boundOfZ sa k) (Nat.le_add_right _ _)) -
        evalBlockD hM f (fun k ↦ negPartLC (sa k) + negPartLC (sb k))
          (fun k ↦ Ba k + Bb k)
          (fun k ↦ le_trans (one_le_boundOfZ sa k) (Nat.le_add_right _ _)) := by
    refine evalBlockD_cancel hM f _ _ _ _ _ _ _ _
      (fun k t ↦ posPartLC_le_boundOfZ _ k t)
      (fun k t ↦ Nat.add_le_add (posPartLC_le_boundOfZ _ k t) (posPartLC_le_boundOfZ _ k t))
      (fun k t ↦ negPartLC_le_boundOfZ _ k t)
      (fun k t ↦ Nat.add_le_add (negPartLC_le_boundOfZ _ k t) (negPartLC_le_boundOfZ _ k t))
      fun k t ↦ ?_
    have hpt : sab k t = sa k t + sb k t := by
      change lightProdIntSec ℕ T (a + b) k t = sa k t + sb k t
      rw [map_add]; rfl
    change (sab k t).toNat + ((-sa k t).toNat + (-sb k t).toNat) =
      (sa k t).toNat + (sb k t).toNat + (-sab k t).toNat
    omega
  change evalBlockD hM f _ _ _ - evalBlockD hM f _ _ _ = _
  rw [hcancel,
    evalBlockD_add hM f (fun k ↦ posPartLC (sa k)) (fun k ↦ posPartLC (sb k))
      (one_le_boundOfZ sa) (one_le_boundOfZ sb)
      (fun k t ↦ posPartLC_le_boundOfZ _ k t) (fun k t ↦ posPartLC_le_boundOfZ _ k t),
    evalBlockD_add hM f (fun k ↦ negPartLC (sa k)) (fun k ↦ negPartLC (sb k))
      (one_le_boundOfZ sa) (one_le_boundOfZ sb)
      (fun k t ↦ negPartLC_le_boundOfZ _ k t) (fun k t ↦ negPartLC_le_boundOfZ _ k t)]
  exact add_sub_add_comm _ _ _ _

private lemma evalBlock_natural {M : LightCondAb} (hM : IsSolid M)
    (f : lightNullSeqGenerator ⟶ M) {T' T : LightProfinite.{0}} (u : T' ⟶ T)
    (a : (lightPiDiscreteInt ℕ).obj.obj ⟨T⟩) :
    M.obj.map u.op (evalBlock hM f T a) =
      evalBlock hM f T' ((lightPiDiscreteInt ℕ).obj.map u.op a) := by
  let s := lightProdIntSec ℕ T a
  let B := boundOfZ s
  have hB : ∀ k, 1 ≤ B k := one_le_boundOfZ s
  set s' := lightProdIntSec ℕ T' ((lightPiDiscreteInt ℕ).obj.map u.op a)
  have hs' (k : ℕ) : s' k = (s k).comap u.hom.hom := lightProdIntSec_map u a k
  have hnat_d (d : ℕ → LocallyConstant T ℕ) :
      M.obj.map u.op (evalBlockD hM f d B hB) =
        evalBlockD hM f (fun k ↦ (d k).comap u.hom.hom) B hB := by
    rw [evalBlockD_def, evalBlockD_def, evalShift_natural]
    congr 1
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, t'⟩ ↦ ?_
    cases x using OnePoint.rec with
    | infty =>
      change blockPsi d B hB (∞, u t') =
        blockPsi (fun k ↦ (d k).comap u.hom.hom) B hB (∞, t')
      rw [blockPsi_apply_infty, blockPsi_apply_infty]
    | coe m =>
      change blockPsi d B hB (OnePoint.some m, u t') =
        blockPsi (fun k ↦ (d k).comap u.hom.hom) B hB (OnePoint.some m, t')
      rw [blockPsi_apply_some, blockPsi_apply_some]; rfl
  have hpos_comap : (fun k ↦ posPartLC (s' k)) = fun k ↦ (posPartLC (s k)).comap u.hom.hom :=
    funext fun k ↦ LocallyConstant.ext fun t' ↦ by
      change Int.toNat (s' k t') = Int.toNat (s k (u t'))
      rw [hs' k]; rfl
  have hneg_comap : (fun k ↦ negPartLC (s' k)) = fun k ↦ (negPartLC (s k)).comap u.hom.hom :=
    funext fun k ↦ LocallyConstant.ext fun t' ↦ by
      change Int.toNat (-s' k t') = Int.toNat (-s k (u t'))
      rw [hs' k]; rfl
  rw [evalBlock_eq_of_bound hM f ((lightPiDiscreteInt ℕ).obj.map u.op a) hB
    (fun k t' ↦ by change posPartLC (s' k) t' ≤ B k; rw [hs' k]
                   exact posPartLC_le_boundOfZ s k (u t'))
    (fun k t' ↦ by change negPartLC (s' k) t' ≤ B k; rw [hs' k]
                   exact negPartLC_le_boundOfZ s k (u t')),
    hpos_comap, hneg_comap]
  dsimp only [evalBlock]
  rw [map_sub, hnat_d, hnat_d]

private lemma evalBlock_map {M₁ M₂ : LightCondAb} (h₁ : IsSolid M₁) (h₂ : IsSolid M₂)
    (f : lightNullSeqGenerator ⟶ M₁) (g : M₁ ⟶ M₂) (T : LightProfinite.{0})
    (a : (lightPiDiscreteInt ℕ).obj.obj ⟨T⟩) :
    g.hom.app ⟨T⟩ (evalBlock h₁ f T a) = evalBlock h₂ (f ≫ g) T a := by
  dsimp only [evalBlock]
  rw [evalBlockD_def, evalBlockD_def, evalBlockD_def, evalBlockD_def, map_sub,
    evalShift_map h₁ h₂ f g, evalShift_map h₁ h₂ f g]

private def liftProd {M : LightCondAb} (hM : IsSolid M) (f : lightNullSeqGenerator ⟶ M) :
    lightPiDiscreteInt ℕ ⟶ M where
  hom :=
    { app := fun T ↦ ModuleCat.ofHom
        { toFun := evalBlock hM f T.unop
          map_add' := evalBlock_add hM f T.unop
          map_smul' := fun r x ↦
            map_intCast_smul
              (AddMonoidHom.mk' (evalBlock hM f T.unop) (evalBlock_add hM f T.unop))
              ℤ ℤ r x }
      naturality := fun {_ _} u ↦ ModuleCat.hom_ext <| LinearMap.ext fun a ↦
        (evalBlock_natural hM f u.unop a).symm }

private def upperTriDiagFun : OnePoint ℕ × OnePoint ℕ → OnePoint ℕ
  | (Option.some m, Option.some n) => if m ≤ n then OnePoint.some n else ∞
  | _ => ∞

private lemma continuous_upperTriDiagFun : Continuous upperTriDiagFun := by
  rw [continuous_def]
  intro U hU
  by_cases hUinf : (∞ : OnePoint ℕ) ∈ U
  · rw [OnePoint.isOpen_iff_of_mem hUinf] at hU
    have hfin : (OnePoint.some ⁻¹' U)ᶜ.Finite := hU.2.finite_of_discrete
    let F : Finset ℕ := hfin.toFinset
    let N : ℕ := F.sup id + 1
    have hcompl_fin : (upperTriDiagFun ⁻¹' U)ᶜ.Finite := by
      refine (Set.Finite.prod (Set.finite_lt_nat N |>.image OnePoint.some)
        (Set.finite_lt_nat N |>.image OnePoint.some)).subset ?_
      rintro ⟨x, y⟩ hxy
      simp only [Set.mem_compl_iff, Set.mem_preimage] at hxy
      cases x using OnePoint.rec with
      | infty => exact absurd hUinf hxy
      | coe m =>
        cases y using OnePoint.rec with
        | infty => exact absurd hUinf hxy
        | coe n =>
          change ¬ (if m ≤ n then OnePoint.some n else ∞) ∈ U at hxy
          split_ifs at hxy with hmn
          · have hnF : n ∈ F := hfin.mem_toFinset.mpr hxy
            have hn_lt : n < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hnF)
            have hm_lt : m < N := lt_of_le_of_lt hmn hn_lt
            exact ⟨⟨m, hm_lt, rfl⟩, ⟨n, hn_lt, rfl⟩⟩
          · exact absurd hUinf hxy
    exact isClosed_compl_iff.mp hcompl_fin.isClosed
  · rw [isOpen_iff_forall_mem_open]
    rintro ⟨x, y⟩ hxy
    cases x using OnePoint.rec with
    | infty => exact absurd hxy hUinf
    | coe m =>
      cases y using OnePoint.rec with
      | infty => exact absurd hxy hUinf
      | coe n =>
        refine ⟨{OnePoint.some m} ×ˢ {OnePoint.some n}, ?_,
          (isOpen_singleton_some m).prod (isOpen_singleton_some n), ⟨rfl, rfl⟩⟩
        rintro ⟨x', y'⟩ ⟨hx', hy'⟩
        rw [Set.mem_singleton_iff] at hx' hy'
        subst hx'
        subst hy'
        exact hxy

private def upperTriDiagMap : LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞})) ⟶ (ℕ∪{∞}) :=
  ConcreteCategory.ofHom ⟨upperTriDiagFun, continuous_upperTriDiagFun⟩

private lemma liftProd_comp_nullSeqToProdNat {M : LightCondAb} (hM : IsSolid M)
    (f : lightNullSeqGenerator ⟶ M) : nullSeqToProdNat ≫ liftProd hM f = f := by
  classical
  -- Step 1: reduce `evalBlock` of `nullSeqToProdNat` to `evalBlockD` with uniform block bound `1`.
  apply (nullSeqPHomEquiv M).injective
  apply Subtype.ext
  have hsec : (nullSeqPHomEquiv M (nullSeqToProdNat ≫ liftProd hM f)).1 =
      (liftProd hM f).hom.app ⟨ℕ∪{∞}⟩
        (nullSeqPHomEquiv (lightPiDiscreteInt ℕ) nullSeqToProdNat).1 := by
    rw [nullSeqPHomEquiv_apply, nullSeqPHomEquiv_apply, ← Category.assoc]
    exact freeLightCondModAdjunctionHomEquiv_comp_right (ℕ∪{∞})
      (lightNullSeqGeneratorRetract.r ≫ nullSeqToProdNat) (liftProd hM f)
  rw [hsec]
  change evalBlock hM f (ℕ∪{∞}) (nullSeqPHomEquiv (lightPiDiscreteInt ℕ) nullSeqToProdNat).1 =
    (nullSeqPHomEquiv M f).1
  let a₀ := (nullSeqPHomEquiv (lightPiDiscreteInt ℕ) nullSeqToProdNat).1
  let B₁ : ℕ → ℕ := fun _ ↦ 1
  have hB₁ : ∀ k, 1 ≤ B₁ k := fun _ ↦ le_rfl
  have hneg : (fun k ↦ negPartLC (lightProdIntSec ℕ (ℕ∪{∞}) a₀ k)) =
      fun _ ↦ (0 : LocallyConstant (ℕ∪{∞}) ℕ) :=
    funext fun k ↦ LocallyConstant.ext fun t ↦ by
      change Int.toNat (-(lightProdIntSec ℕ (ℕ∪{∞}) a₀ k t)) = 0
      rw [nullSeqToProdNat_sec k]
      change Int.toNat (-(if t = OnePoint.some k then (1 : ℤ) else 0)) = 0
      split_ifs <;> rfl
  have hpos_bd : ∀ k t, posPartLC (lightProdIntSec ℕ (ℕ∪{∞}) a₀ k) t ≤ B₁ k := fun k t ↦ by
    change Int.toNat (lightProdIntSec ℕ (ℕ∪{∞}) a₀ k t) ≤ 1
    rw [nullSeqToProdNat_sec k]
    change Int.toNat (if t = OnePoint.some k then (1 : ℤ) else 0) ≤ 1
    split_ifs <;> decide
  rw [evalBlock_eq_of_bound hM f a₀ hB₁ hpos_bd (fun k t ↦ by
    have h0 := congrArg (fun g : ℕ → LocallyConstant (ℕ∪{∞}) ℕ ↦ g k t) hneg
    rw [h0]; exact Nat.zero_le _), hneg, evalBlockD_zero, sub_zero]
  -- Step 2: show `upperTriDiagMap^* y` solves `(1 - shift) s = blockPsi^* y` on two closed sets.
  let τ := upperTriDiagMap
  let y := (nullSeqPHomEquiv M f).1
  have hy0 : M.obj.map natUnionInftyInftyHom.op y = 0 := (nullSeqPHomEquiv M f).2
  have hs0 : M.obj.map (inftyProdMap (ℕ∪{∞})).op (M.obj.map τ.op y) = 0 := by
    rw [← sheaf_map_comp]
    have hcomp : inftyProdMap (ℕ∪{∞}) ≫ τ =
        ConcreteCategory.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩ ≫
          natUnionInftyInftyHom := rfl
    rw [hcomp, sheaf_map_comp, hy0, map_zero]
  have hs1 : M.obj.map τ.op y - M.obj.map (shiftProdMap (ℕ∪{∞})).op (M.obj.map τ.op y) =
      M.obj.map (blockPsi (fun k ↦ posPartLC (lightProdIntSec ℕ (ℕ∪{∞}) a₀ k)) B₁ hB₁).op y := by
    let ψ := blockPsi (fun k ↦ posPartLC (lightProdIntSec ℕ (ℕ∪{∞}) a₀ k)) B₁ hB₁
    let C₁ : Set (LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞}))) :=
      {p | match p with | (Option.some m, Option.some n) => m + 1 ≤ n | _ => True}
    let C₂ : Set (LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞}))) :=
      {p | match p with | (Option.some m, Option.some n) => n ≤ m | _ => True}
    have hC₁ : IsClosed C₁ := by
      rw [← isOpen_compl_iff]
      convert isOpen_pair_pred (fun m n ↦ n ≤ m) using 1
      ext ⟨x, z⟩
      cases x using OnePoint.rec <;> cases z using OnePoint.rec <;> simp [C₁]
    have hC₂ : IsClosed C₂ := by
      rw [← isOpen_compl_iff]
      convert isOpen_pair_pred (fun m n ↦ m + 1 ≤ n) using 1
      ext ⟨x, z⟩
      cases x using OnePoint.rec <;> cases z using OnePoint.rec <;> simp [C₂]
    have hcov : ∀ p, p ∈ C₁ ∨ p ∈ C₂ := by
      rintro ⟨x, z⟩
      cases x using OnePoint.rec with
      | infty => exact Or.inl trivial
      | coe m =>
        cases z using OnePoint.rec with
        | infty => exact Or.inl trivial
        | coe n =>
          by_cases h : m + 1 ≤ n
          · exact Or.inl h
          · exact Or.inr (show n ≤ m by omega)
    have hψ_val (m : ℕ) (z : ℕ∪{∞}) :
        ψ (OnePoint.some m, z) = if z = OnePoint.some m then OnePoint.some m else ∞ := by
      have hid : idxBlock B₁ hB₁ m = m :=
        (idxBlock_eq_iff hB₁ m m).mpr (by rw [sumPrefix_def]; simp [B₁])
      rw [blockPsi_apply_some]; dsimp only
      rw [hid]
      change (if m < sumPrefix B₁ m + Int.toNat (lightProdIntSec ℕ (ℕ∪{∞}) a₀ m z)
        then OnePoint.some m else ∞) = _
      rw [nullSeqToProdNat_sec m]
      have hsum_m : sumPrefix B₁ m = m := by rw [sumPrefix_def]; simp [B₁]
      rw [hsum_m]
      change (if m < m + Int.toNat (if z = OnePoint.some m then (1 : ℤ) else 0)
        then OnePoint.some m else ∞) = _
      by_cases hz : z = OnePoint.some m <;> simp [hz]
    refine sheaf_eq_of_two_closed_cover M hC₁ hC₂ hcov ?_ ?_
    · intro _
      let ι₁ : LightProfinite.of C₁ ⟶ LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞})) :=
        ConcreteCategory.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      rw [map_sub, ← sheaf_map_comp, ← sheaf_map_comp, ← sheaf_map_comp, ← sheaf_map_comp]
      have hsh : (ι₁ ≫ shiftProdMap (ℕ∪{∞})) ≫ τ = ι₁ ≫ τ := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨⟨x, z⟩, hx⟩ ↦ ?_
        cases x using OnePoint.rec with
        | infty =>
          change upperTriDiagFun (natUnionInftyShift ∞, z) = upperTriDiagFun (∞, z)
          rw [natUnionInftyShift_apply]; rfl
        | coe m =>
          cases z using OnePoint.rec with
          | infty =>
            change upperTriDiagFun (natUnionInftyShift (OnePoint.some m), ∞) =
              upperTriDiagFun (OnePoint.some m, ∞)
            rw [natUnionInftyShift_apply]; rfl
          | coe n =>
            have hx' : m + 1 ≤ n := hx
            have hstep : shiftProdMap (ℕ∪{∞}) (OnePoint.some m, OnePoint.some n) =
                (OnePoint.some (m + 1), OnePoint.some n) := by
              change (natUnionInftyShift (OnePoint.some m), OnePoint.some n) = _
              rw [natUnionInftyShift_apply]; rfl
            change upperTriDiagFun ((shiftProdMap (ℕ∪{∞}) (OnePoint.some m, OnePoint.some n))) =
              upperTriDiagFun (OnePoint.some m, OnePoint.some n)
            rw [hstep]
            dsimp only [upperTriDiagFun]; split_ifs <;> first | rfl | omega
      have hψ1 : ι₁ ≫ ψ = ConcreteCategory.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩ ≫
          natUnionInftyInftyHom := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨⟨x, z⟩, hx⟩ ↦ ?_
        cases x using OnePoint.rec with
        | infty =>
          change ψ (∞, z) = ∞
          exact blockPsi_apply_infty _ _ _ z
        | coe m =>
          cases z using OnePoint.rec with
          | infty =>
            change ψ (OnePoint.some m, ∞) = ∞
            rw [hψ_val m ∞]; simp
          | coe n =>
            have hx' : m + 1 ≤ n := hx
            change ψ (OnePoint.some m, OnePoint.some n) = ∞
            rw [hψ_val]; split_ifs with heq
            · have := Option.some.inj heq; omega
            · rfl
      have hψ1' : M.obj.map (ι₁ ≫ ψ).op y = 0 := by rw [hψ1, sheaf_map_comp, hy0, map_zero]
      rw [hsh, sub_self, hψ1']
    · intro _
      let ι₂ : LightProfinite.of C₂ ⟶ LightProfinite.of ((ℕ∪{∞}) × (ℕ∪{∞})) :=
        ConcreteCategory.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      rw [map_sub, ← sheaf_map_comp, ← sheaf_map_comp, ← sheaf_map_comp, ← sheaf_map_comp]
      have hsh : (ι₂ ≫ shiftProdMap (ℕ∪{∞})) ≫ τ =
          ConcreteCategory.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩ ≫
            natUnionInftyInftyHom := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨⟨x, z⟩, hx⟩ ↦ ?_
        cases x using OnePoint.rec with
        | infty =>
          change upperTriDiagFun (natUnionInftyShift ∞, z) = ∞
          rw [natUnionInftyShift_apply]; rfl
        | coe m =>
          cases z using OnePoint.rec with
          | infty =>
            change upperTriDiagFun (natUnionInftyShift (OnePoint.some m), ∞) = ∞
            rw [natUnionInftyShift_apply]; rfl
          | coe n =>
            have hx' : n ≤ m := hx
            have hstep : shiftProdMap (ℕ∪{∞}) (OnePoint.some m, OnePoint.some n) =
                (OnePoint.some (m + 1), OnePoint.some n) := by
              change (natUnionInftyShift (OnePoint.some m), OnePoint.some n) = _
              rw [natUnionInftyShift_apply]; rfl
            change upperTriDiagFun ((shiftProdMap (ℕ∪{∞}) (OnePoint.some m, OnePoint.some n))) = ∞
            rw [hstep]
            dsimp only [upperTriDiagFun]; split_ifs <;> first | rfl | omega
      have hψ2 : ι₂ ≫ τ = ι₂ ≫ ψ := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨⟨x, z⟩, hx⟩ ↦ ?_
        cases x using OnePoint.rec with
        | infty =>
          change ∞ = ψ (∞, z)
          exact (blockPsi_apply_infty _ _ _ z).symm
        | coe m =>
          cases z using OnePoint.rec with
          | infty =>
            change ∞ = ψ (OnePoint.some m, ∞)
            rw [hψ_val m ∞]; simp
          | coe n =>
            have hx' : n ≤ m := hx
            change upperTriDiagFun (OnePoint.some m, OnePoint.some n) =
              ψ (OnePoint.some m, OnePoint.some n)
            rw [hψ_val]; dsimp only [upperTriDiagFun]
            by_cases hmn : m = n
            · subst hmn; simp
            · simp [show ¬ (m ≤ n) by omega,
                show (OnePoint.some n : OnePoint ℕ) ≠ OnePoint.some m from
                  fun h ↦ hmn (Option.some.inj h).symm]
      have hzero' : M.obj.map ((ι₂ ≫ shiftProdMap (ℕ∪{∞})) ≫ τ).op y = 0 := by
        rw [hsh, sheaf_map_comp, hy0, map_zero]
      rw [hzero', sub_zero, hψ2]
  -- Step 3: restrict the solution `upperTriDiagMap^* y` to slice `{0} × (ℕ∪{∞})`.
  rw [evalBlockD_def, evalShift_eq_of_sol hM f _ (blockPsi_apply_infty _ _ _)
    (M.obj.map τ.op y) hs0 hs1, ← sheaf_map_comp]
  have hzero : zeroSliceMap (ℕ∪{∞}) ≫ τ = 𝟙 (ℕ∪{∞}) := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    cases z using OnePoint.rec with
    | infty => rfl
    | coe n =>
      change upperTriDiagFun (OnePoint.some 0, OnePoint.some n) = OnePoint.some n
      simp [upperTriDiagFun]
  rw [hzero, op_id, CategoryTheory.Functor.map_id]; rfl

private lemma evalBlockD_indicator_eq {T : LightProfinite.{0}} (k : ℕ)
    (d : ℕ → LocallyConstant T ℕ) (B : ℕ → ℕ) (hB : ∀ j, 1 ≤ B j) (hbd : ∀ j t, d j t ≤ B j) :
    evalBlockD (isSolid_lightDiscrete (ModuleCat.of ℤ ℤ))
        (nullSeqToProdNat ≫ prodPi ℕ k ≫ eqToHom lightDiscreteInt_def)
        d B hB =
      (d k).map (Nat.cast : ℕ → ℤ) := by
  classical
  -- Step 1: construct the telescoping locally constant section `s` on `(ℕ∪{∞}) × T`.
  let L := lightDiscrete (ModuleCat.of ℤ ℤ)
  let f := nullSeqToProdNat ≫ prodPi ℕ k ≫ eqToHom lightDiscreteInt_def
  have hf_sec : (nullSeqPHomEquiv L f).1 = (indicatorNatLC k : L.obj.obj ⟨ℕ∪{∞}⟩) := by
    rw [nullSeqPHomEquiv_comp_right, ← lightProdIntSec_apply, nullSeqToProdNat_sec k]
  let sFun : OnePoint ℕ × T → ℤ
    | (Option.some m, t) => ((sumPrefix B k + d k t - max m (sumPrefix B k) : ℕ) : ℤ)
    | (Option.none, _) => 0
  have hs_lc : IsLocallyConstant sFun := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨x, t⟩
    have ht : ∀ᶠ t' in nhds t, d k t' = d k t :=
      ((IsLocallyConstant.iff_eventually_eq _).mp (d k).isLocallyConstant) t
    cases x using OnePoint.rec with
    | infty =>
      let U : Set (OnePoint ℕ) := {x' | ∀ m : ℕ, x' = OnePoint.some m → sumPrefix B k + B k ≤ m}
      have hU_open : IsOpen U := by
        rw [OnePoint.isOpen_iff_of_mem (fun m h ↦ absurd h (OnePoint.coe_ne_infty m).symm)]
        refine ⟨isClosed_discrete _, ?_⟩
        refine ((Set.finite_lt_nat (sumPrefix B k + B k)).subset ?_).isCompact
        intro m hm
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, U] at hm
        push Not at hm
        rcases hm with ⟨m', hm', hlt⟩
        have hmm' : m = m' := Option.some.inj hm'
        subst hmm'; exact hlt
      have hmem : (U ×ˢ (Set.univ : Set T)) ∈ nhds ((∞ : OnePoint ℕ), t) :=
        (hU_open.prod isOpen_univ).mem_nhds
          ⟨fun m h ↦ absurd h (OnePoint.coe_ne_infty m).symm, trivial⟩
      have hmem' : ∀ᶠ p : (ℕ∪{∞}) × T in nhds ((∞ : OnePoint ℕ), t), p.1 ∈ U :=
        Filter.eventually_of_mem hmem fun _ hp ↦ hp.1
      filter_upwards [hmem'] with ⟨x', t'⟩ hx'
      cases x' using OnePoint.rec with
      | infty => rfl
      | coe m =>
        have hm := hx' m rfl
        have hdk := hbd k t'
        change ((sumPrefix B k + d k t' - max m (sumPrefix B k) : ℕ) : ℤ) = 0
        have hz : sumPrefix B k + d k t' - max m (sumPrefix B k) = 0 := by omega
        rw [hz]; rfl
    | coe m =>
      have hx' : ∀ᶠ x' : ℕ∪{∞} in nhds (OnePoint.some m : ℕ∪{∞}),
          x' = OnePoint.some m := (isOpen_singleton_some m).mem_nhds rfl
      have hprod : ∀ᶠ p : (ℕ∪{∞}) × T in nhds ((OnePoint.some m : ℕ∪{∞}), t),
          p.1 = OnePoint.some m ∧ d k p.2 = d k t := by
        rw [nhds_prod_eq]
        exact hx'.prod_mk ht
      filter_upwards [hprod] with ⟨x', t'⟩ ⟨hx'', ht'⟩
      dsimp only at hx'' ht'
      subst hx''
      change ((sumPrefix B k + d k t' - max m (sumPrefix B k) : ℕ) : ℤ) =
        ((sumPrefix B k + d k t - max m (sumPrefix B k) : ℕ) : ℤ)
      rw [ht']
  -- Step 2: verify `s` vanishes at `{∞} × T` and solves `(1 - shift) s = blockPsi^* indicator_k`.
  let s : L.obj.obj ⟨LightProfinite.of ((ℕ∪{∞}) × T)⟩ :=
    (⟨sFun, hs_lc⟩ : LocallyConstant (LightProfinite.of ((ℕ∪{∞}) × T)) ℤ)
  have hs0 : L.obj.map (inftyProdMap T).op s = 0 :=
    LocallyConstant.ext fun ⟨_, _⟩ ↦ rfl
  have hs1 : s - L.obj.map (shiftProdMap T).op s =
      L.obj.map (blockPsi d B hB).op (nullSeqPHomEquiv L f).1 := by
    rw [hf_sec]
    refine LocallyConstant.ext fun ⟨x, t⟩ ↦ ?_
    cases x using OnePoint.rec with
    | infty =>
      have hsh : natUnionInftyShift (∞ : OnePoint ℕ) = ∞ := by
        rw [natUnionInftyShift_apply]; rfl
      change sFun (∞, t) - sFun (natUnionInftyShift ∞, t) =
        if blockPsi d B hB (∞, t) = OnePoint.some k then (1 : ℤ) else 0
      rw [hsh, blockPsi_apply_infty]; simp
    | coe m =>
      have hsh : natUnionInftyShift (OnePoint.some m) = OnePoint.some (m + 1) := by
        rw [natUnionInftyShift_apply]; rfl
      change sFun (OnePoint.some m, t) - sFun (natUnionInftyShift (OnePoint.some m), t) =
        if blockPsi d B hB (OnePoint.some m, t) = OnePoint.some k then (1 : ℤ) else 0
      rw [hsh, blockPsi_apply_some]; dsimp only
      set j := idxBlock B hB m
      have hj : sumPrefix B j ≤ m ∧ m < sumPrefix B j + B j := idxBlock_spec hB m
      change ((sumPrefix B k + d k t - max m (sumPrefix B k) : ℕ) : ℤ) -
          ((sumPrefix B k + d k t - max (m + 1) (sumPrefix B k) : ℕ) : ℤ) =
        if (if m < sumPrefix B j + d j t then OnePoint.some j else ∞) = OnePoint.some k
          then (1 : ℤ) else 0
      by_cases hjk : j = k
      · subst hjk
        have hjm1 : sumPrefix B j ≤ m := hj.1
        by_cases hlt : m < sumPrefix B j + d j t
        · simp only [hlt, ↓reduceIte]; omega
        · simp only [hlt, ↓reduceIte]
          have hne : (∞ : OnePoint ℕ) ≠ OnePoint.some j := (Option.some_ne_none j).symm
          simp only [hne, ↓reduceIte]; omega
      · have hnot : (if m < sumPrefix B j + d j t then OnePoint.some j else ∞) ≠
            OnePoint.some k := by
          split_ifs with hlt
          · exact fun h ↦ hjk (Option.some.inj h)
          · exact (Option.some_ne_none _).symm
        simp only [hnot, ↓reduceIte]
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hpr := sumPrefix_add_le B hlt; omega
        · have hpr := sumPrefix_add_le B hgt
          have hdk := hbd k t
          omega
  -- Step 3: conclude by restricting `s` to slice `{0} × T`.
  rw [evalBlockD_def, evalShift_eq_of_sol (isSolid_lightDiscrete _) f _
    (blockPsi_apply_infty d B hB) s hs0 hs1]
  refine LocallyConstant.ext fun t ↦ ?_
  change sFun (OnePoint.some 0, t) = (d k t : ℤ)
  dsimp only [sFun]
  have h0 : max 0 (sumPrefix B k) = sumPrefix B k := max_eq_right (Nat.zero_le _)
  rw [h0, Nat.add_sub_cancel_left]

private lemma liftProd_precomp_eq {M : LightCondAb} (hM : IsSolid M)
    (g : lightPiDiscreteInt ℕ ⟶ M) : liftProd hM (nullSeqToProdNat ≫ g) = g := by
  ext ⟨T⟩ a
  change evalBlock hM (nullSeqToProdNat ≫ g) T a = g.hom.app ⟨T⟩ a
  let s := lightProdIntSec ℕ T a
  let B := boundOfZ s
  have hB : ∀ k, 1 ≤ B k := one_le_boundOfZ s
  rw [← evalBlock_map (isSolid_lightPiDiscreteInt ℕ) hM nullSeqToProdNat g T a]
  congr 1
  apply (lightProdIntSec ℕ T).injective
  ext k t
  rw [lightProdIntSec_apply,
    evalBlock_map (isSolid_lightPiDiscreteInt ℕ) (isSolid_lightDiscrete (ModuleCat.of ℤ ℤ))
      nullSeqToProdNat (prodPi ℕ k ≫ eqToHom lightDiscreteInt_def) T a]
  dsimp only [evalBlock]
  rw [evalBlockD_indicator_eq k (fun j ↦ posPartLC (s j)) B hB
      (fun j u ↦ posPartLC_le_boundOfZ s j u),
    evalBlockD_indicator_eq k (fun j ↦ negPartLC (s j)) B hB
      (fun j u ↦ negPartLC_le_boundOfZ s j u)]
  change ((s k t).toNat : ℤ) - (((-s k t).toNat : ℕ) : ℤ) = s k t
  omega

/-- **Null-sequence Hom equivalence**: for every light-solid `M : LightCondAb`, precomposition
with `nullSeqToProdNat : lightNullSeqGenerator ⟶ ∏_ℕ ℤ_disc` defines an additive isomorphism
`(lightPiDiscreteInt ℕ ⟶ M) ≃+ (lightNullSeqGenerator ⟶ M)`. -/
def nullSeqProdIntHomEquiv (M : LightCondAb) (hM : IsSolid M) :
    (lightPiDiscreteInt ℕ ⟶ M) ≃+ (lightNullSeqGenerator ⟶ M) where
  toFun g := nullSeqToProdNat ≫ g
  invFun f := liftProd hM f
  left_inv := liftProd_precomp_eq hM
  right_inv := liftProd_comp_nullSeqToProdNat hM
  map_add' g₁ g₂ := by simp only [Preadditive.comp_add]

/-- Precomposition formula for `nullSeqProdIntHomEquiv`. -/
@[simp]
lemma nullSeqProdIntHomEquiv_apply (M : LightCondAb) (hM : IsSolid M)
    (g : lightPiDiscreteInt ℕ ⟶ M) :
    nullSeqProdIntHomEquiv M hM g = nullSeqToProdNat ≫ g := by
  rfl

/-- Extension identity for the inverse of `nullSeqProdIntHomEquiv`. -/
@[reassoc (attr := simp)]
lemma nullSeqToProdNat_comp_nullSeqProdIntHomEquiv_symm (M : LightCondAb) (hM : IsSolid M)
    (f : lightNullSeqGenerator ⟶ M) :
    nullSeqToProdNat ≫ (nullSeqProdIntHomEquiv M hM).symm f = f :=
  (nullSeqProdIntHomEquiv M hM).apply_symm_apply f

/-- **Null-sequence solidification**: `P^■ ≅ ∏_ℕ ℤ_disc` in `LightCondAb`. -/
def solidifyNullSeqPIsoProdInt :
    solidOrthogonalClass.isLocal.ι.obj (solidify.obj lightNullSeqGenerator) ≅
      lightPiDiscreteInt ℕ :=
  let P' := solidOrthogonalClass.isLocal.ι.obj (solidify.obj lightNullSeqGenerator)
  let hP' : IsSolid P' := isSolid_solidifyObj lightNullSeqGenerator
  let hN : IsSolid (lightPiDiscreteInt ℕ) := isSolid_lightPiDiscreteInt ℕ
  let hom : P' ⟶ lightPiDiscreteInt ℕ :=
    (solidifyHomEquiv lightNullSeqGenerator hN).symm nullSeqToProdNat
  let inv : lightPiDiscreteInt ℕ ⟶ P' :=
    (nullSeqProdIntHomEquiv P' hP').symm (solidifyUnit lightNullSeqGenerator)
  { hom := hom
    inv := inv
    hom_inv_id := (solidifyHomEquiv lightNullSeqGenerator hP').injective (by
      rw [solidifyHomEquiv_apply, solidifyHomEquiv_apply, Category.comp_id, ← Category.assoc]
      have h1 : solidifyUnit lightNullSeqGenerator ≫ hom = nullSeqToProdNat := by
        rw [← solidifyHomEquiv_apply lightNullSeqGenerator hN hom]
        exact (solidifyHomEquiv lightNullSeqGenerator hN).apply_symm_apply _
      rw [h1]
      exact nullSeqToProdNat_comp_nullSeqProdIntHomEquiv_symm P' hP' _)
    inv_hom_id := (nullSeqProdIntHomEquiv (lightPiDiscreteInt ℕ) hN).injective (by
      rw [nullSeqProdIntHomEquiv_apply, nullSeqProdIntHomEquiv_apply, Category.comp_id,
        ← Category.assoc, nullSeqToProdNat_comp_nullSeqProdIntHomEquiv_symm,
        ← solidifyHomEquiv_apply lightNullSeqGenerator hN hom]
      exact (solidifyHomEquiv lightNullSeqGenerator hN).apply_symm_apply nullSeqToProdNat) }

/-- The solidification morphism `solidifyNullSeqPIsoProdInt.hom` factors `nullSeqToProdNat`
through the solidification unit. -/
@[reassoc (attr := simp)]
lemma solidifyUnit_comp_solidifyNullSeqPIsoProdInt_hom :
    solidifyUnit lightNullSeqGenerator ≫ solidifyNullSeqPIsoProdInt.hom = nullSeqToProdNat := by
  dsimp only [solidifyNullSeqPIsoProdInt]
  rw [← solidifyHomEquiv_apply lightNullSeqGenerator (isSolid_lightPiDiscreteInt ℕ)]
  exact (solidifyHomEquiv lightNullSeqGenerator (isSolid_lightPiDiscreteInt ℕ)).apply_symm_apply
    nullSeqToProdNat

/-- The inverse morphism `solidifyNullSeqPIsoProdInt.inv` pulls back to the solidification unit
along `nullSeqToProdNat`. -/
@[reassoc (attr := simp)]
lemma nullSeqToProdNat_comp_solidifyNullSeqPIsoProdInt_inv :
    nullSeqToProdNat ≫ solidifyNullSeqPIsoProdInt.inv = solidifyUnit lightNullSeqGenerator := by
  dsimp only [solidifyNullSeqPIsoProdInt]
  exact nullSeqToProdNat_comp_nullSeqProdIntHomEquiv_symm _ _ _

end NullSeqSolidification

section CompletedSolidTensor

private def lightProdIntEquiv {I J : Type} (e : I ≃ J) :
    lightPiDiscreteInt I ≅ lightPiDiscreteInt J where
  hom := prodLift fun j ↦ prodPi I (e.symm j)
  inv := prodLift fun i ↦ prodPi J (e i)
  hom_inv_id := prod_hom_ext fun i ↦ by
    rw [Category.assoc, prodLift_π, prodLift_π, Equiv.symm_apply_apply, Category.id_comp]
  inv_hom_id := prod_hom_ext fun j ↦ by
    rw [Category.assoc, prodLift_π, prodLift_π, Equiv.apply_symm_apply, Category.id_comp]

private def lightProdIntProdIso (I J : Type) :
    lightPiDiscreteInt (I × J) ≅ ∏ᶜ (fun _ : I ↦ lightPiDiscreteInt J) where
  hom := Pi.lift fun i ↦ prodLift fun j ↦ prodPi (I × J) (i, j)
  inv := prodLift fun ⟨i, j⟩ ↦ Pi.π (fun _ : I ↦ lightPiDiscreteInt J) i ≫ prodPi J j
  hom_inv_id := prod_hom_ext fun ⟨i, j⟩ ↦ by
    rw [Category.assoc, prodLift_π, Limits.Pi.lift_comp_π_assoc, prodLift_π, Category.id_comp]
  inv_hom_id := Pi.hom_ext _ _ fun i ↦ prod_hom_ext fun j ↦ by
    rw [Category.assoc, Category.assoc, ← Category.assoc (Pi.lift _),
      Limits.Pi.lift_comp_π, Category.assoc, prodLift_π, prodLift_π, Category.id_comp]

private def solidTensorProductFiniteLeft (I : Type) [Finite I] (J : Type) :
    solidTensorProduct (lightPiDiscreteInt I) (lightPiDiscreteInt J) ≅
      lightPiDiscreteInt (I × J) := by
  have : HasFiniteBiproducts LightCondAb := Abelian.hasFiniteBiproducts
  let _ : Fintype I := Fintype.ofFinite I
  let _ : HasColimitsOfShape (Discrete I) LightCondAb :=
    hasColimitsOfShape_of_hasFiniteColimits LightCondAb (Discrete I)
  let B := lightPiDiscreteInt J
  have hpresL : PreservesFiniteColimits (tensorLeft B) := inferInstance
  have hpresR : PreservesFiniteColimits (tensorRight B) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight B)
  have : PreservesColimitsOfShape (Discrete I) (tensorRight B) :=
    PreservesFiniteColimits.preservesFiniteColimits (Discrete I)
  let e1 : lightPiDiscreteInt I ⊗ B ≅ (∐ fun _ : I ↦ lightDiscreteInt) ⊗ B :=
    (tensorRight B).mapIso
      (eqToIso (lightPiDiscreteInt_def I) ≪≫
        (biproduct.isoProduct (fun _ : I ↦ lightDiscreteInt)).symm ≪≫
        biproduct.isoCoproduct (fun _ : I ↦ lightDiscreteInt))
  let e2 : (∐ fun _ : I ↦ lightDiscreteInt) ⊗ B ≅ ∐ fun _ : I ↦ lightDiscreteInt ⊗ B :=
    IsColimit.coconePointsIsoOfNatIso
      (isColimitOfPreserves (tensorRight B) (coproductIsCoproduct _))
      (coproductIsCoproduct _)
      (Discrete.natIso fun _ ↦ Iso.refl _)
  let e3 : (∐ fun _ : I ↦ lightDiscreteInt ⊗ B) ≅ ∐ fun _ : I ↦ B :=
    Sigma.mapIso fun _ ↦ (lightDiscreteIntIsoUnit ⊗ᵢ Iso.refl B) ≪≫ λ_ B
  let e4 : (∐ fun _ : I ↦ B) ≅ ∏ᶜ fun _ : I ↦ B :=
    (biproduct.isoCoproduct (fun _ : I ↦ B)).symm ≪≫ biproduct.isoProduct (fun _ : I ↦ B)
  let eProd : lightPiDiscreteInt I ⊗ B ≅ lightPiDiscreteInt (I × J) :=
    e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ (lightProdIntProdIso I J).symm
  exact eqToIso (solidTensorProduct_def (lightPiDiscreteInt I) (lightPiDiscreteInt J)) ≪≫
    solidOrthogonalClass.isLocal.ι.mapIso (solidify.mapIso eProd) ≪≫
    solidifyIsoOfIsSolid (isSolid_lightPiDiscreteInt (I × J))

private lemma bijective_iso_comp {A B M : LightCondAb} (e : A ≅ B) :
    Function.Bijective (fun f : B ⟶ M ↦ e.hom ≫ f) :=
  ⟨fun f₁ f₂ h ↦ by simpa using congrArg (e.inv ≫ ·) h, fun g ↦ ⟨e.inv ≫ g, by simp⟩⟩

private lemma bijective_whiskerRight_nullSeqToProdNat (B M : LightCondAb) (hM : IsSolid M) :
    Function.Bijective (fun g : lightPiDiscreteInt ℕ ⊗ B ⟶ M ↦
      (nullSeqToProdNat ▷ B) ≫ g) := by
  let adj := ihom.adjunction B
  have heq : (fun g : lightPiDiscreteInt ℕ ⊗ B ⟶ M ↦ (nullSeqToProdNat ▷ B) ≫ g) =
      fun g ↦ (β_ B lightNullSeqGenerator).inv ≫
        (adj.homEquiv lightNullSeqGenerator M).symm (nullSeqToProdNat ≫
          adj.homEquiv (lightPiDiscreteInt ℕ) M
            ((β_ B (lightPiDiscreteInt ℕ)).hom ≫ g)) := by
    funext g
    rw [← Adjunction.homEquiv_naturality_left, Equiv.symm_apply_apply]
    change (nullSeqToProdNat ▷ B) ≫ g =
      (β_ B lightNullSeqGenerator).inv ≫
        ((B ◁ nullSeqToProdNat) ≫ (β_ B (lightPiDiscreteInt ℕ)).hom) ≫ g
    rw [BraidedCategory.braiding_naturality_right, Category.assoc, Iso.inv_hom_id_assoc]
  have hbi_nat : Function.Bijective
      (fun k : lightPiDiscreteInt ℕ ⟶ (ihom B).obj M ↦ nullSeqToProdNat ≫ k) := by
    have hEqk : (fun k : lightPiDiscreteInt ℕ ⟶ (ihom B).obj M ↦ nullSeqToProdNat ≫ k) =
        ⇑(nullSeqProdIntHomEquiv ((ihom B).obj M) (isSolid_ihom B M hM)) :=
      funext fun k ↦ (nullSeqProdIntHomEquiv_apply _ _ k).symm
    rw [hEqk]
    exact (nullSeqProdIntHomEquiv _ (isSolid_ihom B M hM)).bijective
  rw [heq]
  exact (bijective_iso_comp (β_ B lightNullSeqGenerator).symm).comp
    ((adj.homEquiv lightNullSeqGenerator M).symm.bijective.comp
      (hbi_nat.comp ((adj.homEquiv (lightPiDiscreteInt ℕ) M).bijective.comp
        (bijective_iso_comp (β_ B (lightPiDiscreteInt ℕ))))))

private lemma bijective_whiskerLeft_nullSeqToProdNat (A M : LightCondAb) (hM : IsSolid M) :
    Function.Bijective (fun g : A ⊗ lightPiDiscreteInt ℕ ⟶ M ↦
      (A ◁ nullSeqToProdNat) ≫ g) := by
  let adj := ihom.adjunction A
  have heq : (fun g : A ⊗ lightPiDiscreteInt ℕ ⟶ M ↦ (A ◁ nullSeqToProdNat) ≫ g) =
      fun g ↦ (adj.homEquiv lightNullSeqGenerator M).symm
        (nullSeqToProdNat ≫ adj.homEquiv (lightPiDiscreteInt ℕ) M g) := by
    funext g
    change ((tensorLeft A).map nullSeqToProdNat) ≫ g = _
    rw [← Adjunction.homEquiv_naturality_left, Equiv.symm_apply_apply]
  have hbi_nat : Function.Bijective
      (fun k : lightPiDiscreteInt ℕ ⟶ (ihom A).obj M ↦ nullSeqToProdNat ≫ k) := by
    have hEqk : (fun k : lightPiDiscreteInt ℕ ⟶ (ihom A).obj M ↦ nullSeqToProdNat ≫ k) =
        ⇑(nullSeqProdIntHomEquiv ((ihom A).obj M) (isSolid_ihom A M hM)) :=
      funext fun k ↦ (nullSeqProdIntHomEquiv_apply _ _ k).symm
    rw [hEqk]
    exact (nullSeqProdIntHomEquiv _ (isSolid_ihom A M hM)).bijective
  rw [heq]
  exact (adj.homEquiv lightNullSeqGenerator M).symm.bijective.comp
    (hbi_nat.comp (adj.homEquiv (lightPiDiscreteInt ℕ) M).bijective)

private def solidTensorProductNatNat :
    solidTensorProduct (lightPiDiscreteInt ℕ) (lightPiDiscreteInt ℕ) ≅ lightPiDiscreteInt ℕ := by
  let T := solidTensorProduct (lightPiDiscreteInt ℕ) (lightPiDiscreteInt ℕ)
  have hT : IsSolid T := isSolid_solidTensorProduct _ _
  have hN : IsSolid (lightPiDiscreteInt ℕ) := isSolid_lightPiDiscreteInt ℕ
  let eTS := eqToIso (solidTensorProduct_def (lightPiDiscreteInt ℕ) (lightPiDiscreteInt ℕ))
  let u : lightNullSeqGenerator ⟶ T :=
    nullSeqPTensorNullSeqPIso.inv ≫
      (nullSeqToProdNat ⊗ₘ nullSeqToProdNat) ≫
      solidifyUnit (lightPiDiscreteInt ℕ ⊗ lightPiDiscreteInt ℕ) ≫
      eTS.inv
  -- Step 1: prove precomposition with `u : P ⟶ (∏_ℕ ℤ) ⊗^■ (∏_ℕ ℤ)` is bijective into solid `M`.
  have hpreBij (M : LightCondAb) (hM : IsSolid M) :
      Function.Bijective (fun f : T ⟶ M ↦ u ≫ f) := by
    have h1 := bijective_whiskerRight_nullSeqToProdNat (lightPiDiscreteInt ℕ) M hM
    have h2 := bijective_whiskerLeft_nullSeqToProdNat lightNullSeqGenerator M hM
    have h3 : Function.Bijective (fun g : lightNullSeqGenerator ⊗ lightNullSeqGenerator ⟶ M ↦
        nullSeqPTensorNullSeqPIso.inv ≫ g) :=
      bijective_iso_comp nullSeqPTensorNullSeqPIso.symm
    have h4 : Function.Bijective (fun f : T ⟶ M ↦
        (solidifyUnit (lightPiDiscreteInt ℕ ⊗ lightPiDiscreteInt ℕ) ≫ eTS.inv) ≫ f) := by
      have heq : (fun f : T ⟶ M ↦
            (solidifyUnit (lightPiDiscreteInt ℕ ⊗ lightPiDiscreteInt ℕ) ≫ eTS.inv) ≫ f) =
          (fun g ↦ solidifyUnit (lightPiDiscreteInt ℕ ⊗ lightPiDiscreteInt ℕ) ≫ g) ∘
            (fun f : T ⟶ M ↦ eTS.inv ≫ f) := by
        funext f; simp [Category.assoc]
      have hsol_eq : (fun g : solidOrthogonalClass.isLocal.ι.obj
            (solidify.obj (lightPiDiscreteInt ℕ ⊗ lightPiDiscreteInt ℕ)) ⟶ M ↦
          solidifyUnit (lightPiDiscreteInt ℕ ⊗ lightPiDiscreteInt ℕ) ≫ g) =
          ⇑(solidifyHomEquiv (lightPiDiscreteInt ℕ ⊗ lightPiDiscreteInt ℕ) hM) :=
        funext fun g ↦ (solidifyHomEquiv_apply _ hM g).symm
      rw [heq, hsol_eq]
      exact (solidifyHomEquiv (lightPiDiscreteInt ℕ ⊗ lightPiDiscreteInt ℕ) hM).bijective.comp
        (bijective_iso_comp eTS.symm)
    have hcomp : (fun f : T ⟶ M ↦ u ≫ f) =
        (fun g ↦ nullSeqPTensorNullSeqPIso.inv ≫ g) ∘
          (fun g ↦ (lightNullSeqGenerator ◁ nullSeqToProdNat) ≫ g) ∘
          (fun g ↦ (nullSeqToProdNat ▷ lightPiDiscreteInt ℕ) ≫ g) ∘
          (fun f ↦ (solidifyUnit (lightPiDiscreteInt ℕ ⊗ lightPiDiscreteInt ℕ) ≫
            eTS.inv) ≫ f) := by
      funext f; dsimp only [Function.comp_apply, u]
      rw [tensorHom_def', Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    rw [hcomp]
    exact h3.comp (h2.comp (h1.comp h4))
  -- Step 2: construct mutually inverse morphisms `T ≅ ∏_ℕ ℤ_disc` via `u` and `nullSeqToProdNat`.
  let hex := (hpreBij (lightPiDiscreteInt ℕ) hN).2 nullSeqToProdNat
  let hom : T ⟶ lightPiDiscreteInt ℕ := hex.choose
  have hhom : u ≫ hom = nullSeqToProdNat := hex.choose_spec
  let inv : lightPiDiscreteInt ℕ ⟶ T := (nullSeqProdIntHomEquiv T hT).symm u
  exact
    { hom := hom
      inv := inv
      hom_inv_id := (hpreBij T hT).1 (by
        dsimp only
        rw [Category.comp_id, ← Category.assoc, hhom,
          nullSeqToProdNat_comp_nullSeqProdIntHomEquiv_symm])
      inv_hom_id := (nullSeqProdIntHomEquiv (lightPiDiscreteInt ℕ) hN).injective (by
        rw [nullSeqProdIntHomEquiv_apply, nullSeqProdIntHomEquiv_apply, Category.comp_id,
          ← Category.assoc, nullSeqToProdNat_comp_nullSeqProdIntHomEquiv_symm, hhom]) }

/-- **Completed solid tensor product of countable products**: for all countable types `I` and `J`,
`(∏_I ℤ_disc) ⊗^■ (∏_J ℤ_disc) ≅ ∏_{I × J} ℤ_disc` in `LightCondAb`. -/
def solidTensorProductProdIntCompletedProdIso (I J : Type) [Countable I] [Countable J] :
    solidTensorProduct (lightPiDiscreteInt I) (lightPiDiscreteInt J) ≅
      lightPiDiscreteInt (I × J) := by
  by_cases hI : Finite I
  · exact solidTensorProductFiniteLeft I J
  · by_cases hJ : Finite J
    · have : Finite J := hJ
      exact eqToIso (solidTensorProduct_def (lightPiDiscreteInt I) (lightPiDiscreteInt J)) ≪≫
        solidOrthogonalClass.isLocal.ι.mapIso
          (solidify.mapIso (β_ (lightPiDiscreteInt I) (lightPiDiscreteInt J))) ≪≫
        (eqToIso (solidTensorProduct_def (lightPiDiscreteInt J) (lightPiDiscreteInt I))).symm ≪≫
        solidTensorProductFiniteLeft J I ≪≫ lightProdIntEquiv (Equiv.prodComm J I)
    · have : Infinite I := not_finite_iff_infinite.mp hI
      have : Infinite J := not_finite_iff_infinite.mp hJ
      let _ := Encodable.ofCountable I
      let _ := Encodable.ofCountable J
      let _ := Encodable.ofCountable (I × J)
      let eI : I ≃ ℕ := @Denumerable.eqv I (Denumerable.ofEncodableOfInfinite I)
      let eJ : J ≃ ℕ := @Denumerable.eqv J (Denumerable.ofEncodableOfInfinite J)
      let eIJ : (I × J) ≃ ℕ :=
        @Denumerable.eqv (I × J) (Denumerable.ofEncodableOfInfinite (I × J))
      exact solidTensorProductMapIso (lightProdIntEquiv eI) (lightProdIntEquiv eJ) ≪≫
        solidTensorProductNatNat ≪≫ (lightProdIntEquiv eIJ).symm

-- Non-vacuity and sharpness sanity check on `ℕ∪{∞}`:
-- `ℤ_■[ℕ∪{∞}] ≅ ∏_ℕ ℤ_disc`, `Hom(∏_{ℕ∪{∞}} ℤ_disc, ℤ_disc) ≃+ ((ℕ∪{∞}) →₀ ℤ)`,
-- `P^■ ≅ ∏_ℕ ℤ_disc`, light-solidity and non-zeroness of `∏_ℕ ℤ_disc`,
-- failure of light-solidity for `ℤ[ℕ∪{∞}]`, and `(∏_ℕ ℤ_disc) ⊗^■ (∏_ℕ ℤ_disc) ≅ ∏_{ℕ×ℕ} ℤ_disc`.
example :
    Nonempty ((profiniteSolid (ULift.{1} ℤ)).obj (lightToProfinite.obj (ℕ∪{∞})) ≅
        ∏ᶜ (fun _ : ℕ ↦ Condensed.SolidStability.discreteRingMod (ULift.{1} ℤ))) ∧
      Nonempty ((lightPiDiscreteInt (ℕ∪{∞}) ⟶ lightDiscreteInt) ≃+ ((ℕ∪{∞}) →₀ ℤ)) ∧
      Nonempty (solidOrthogonalClass.isLocal.ι.obj (solidify.obj lightNullSeqGenerator) ≅
        lightPiDiscreteInt ℕ) ∧
      IsSolid (lightPiDiscreteInt ℕ) ∧
      ¬ IsZero (lightPiDiscreteInt ℕ) ∧
      ¬ IsSolid ((LightCondensed.free ℤ).obj (ℕ∪{∞}).toCondensed) ∧
      Nonempty (solidTensorProduct (lightPiDiscreteInt ℕ) (lightPiDiscreteInt ℕ) ≅
        lightPiDiscreteInt (ℕ × ℕ)) ∧
      ¬ IsZero (lightPiDiscreteInt (ℕ × ℕ)) :=
  ⟨⟨solidFreeProfiniteIsoInfiniteIntProduct (ℕ∪{∞})⟩,
    ⟨by rw [lightDiscreteInt_def]; exact homLightProdIntDiscreteEquiv (ℕ∪{∞}) (ModuleCat.of ℤ ℤ)⟩,
    ⟨solidifyNullSeqPIsoProdInt⟩,
    isSolid_lightPiDiscreteInt ℕ,
    lightPiDiscreteInt_not_isZero (I := ℕ),
    not_isSolid_lightFreeNatUnionInfty,
    ⟨solidTensorProductProdIntCompletedProdIso ℕ ℕ⟩,
    lightPiDiscreteInt_not_isZero (I := ℕ × ℕ)⟩

end CompletedSolidTensor

end

end PaperLib.Condensed.Solid
