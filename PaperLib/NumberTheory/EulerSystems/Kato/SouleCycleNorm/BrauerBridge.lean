/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.UnitsLayer
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Ideles.GaloisModule

import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Restriction
import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Splitting
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Colimit
import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.CoeffMap
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

/-!
# Brauer Bridge for `S`-Units on Open Layers of `G_{ℚ, S}`

This module establishes the finite-layer semilocal Brauer bridge for arbitrary number fields
(`sIdelesToIdeles_semilocal_eq_zero_outside`, `unitsToIdeles_semilocal_eq_zero_of_sIdeles_eq`,
`finiteInvAt_relBrInfl_eq_zero_of_sIdeles_eq`,
`forall_finiteInvAt_relBrInfl_eq_zero_iff_exists_sIdeles`,
`exists_cyclotomic_level_brBaseChange_eq_zero`,
`exists_relBrInfl_and_sIdeles_of_sBrauerTorsion_split`), and deduces the canonical isomorphism
`h2Q0SUnitsTorsionEquivSBrauer` identifying the `p^k`-torsion of `H²(W, 𝒪_{ℚ^S, S}^×)` with
`sBrauerTorsion (q0FixedField p N W) (q0RamifiedFinset p N hN W) (p ^ k)` for every open
subgroup `W ≤ G_{ℚ, S}`.
-/

public section

noncomputable section

open PaperLib

open CategoryTheory CategoryTheory.Limits Function IntermediateField IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
open NumberField TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology
open scoped AdeleGaloisAction AdicCompletionExtension NumberField TensorProduct Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

section BrauerBridge

private def q0SIdelesLayerEquivH2 (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    H2 (W.toSubgroup ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup (q0SIdelesAddSubgroup p N)) ≃+
      groupCohomology
        (sIdelesRep (K := q0FixedField p N W) (q0TopField p N W U)
          (q0RamifiedFinset p N hN W)) 2 :=
  layerEquivGroupCohomology
    (sIdelesRep (K := q0FixedField p N W) (q0TopField p N W U)
      (q0RamifiedFinset p N hN W))
    (q0QuotEquivGal p N W U) (q0SIdelesLayerCoeffEquiv p N hN W U)
    (addEquiv_symm_smul_of_mulAction (q0QuotEquivGal p N W U)
      (q0SIdelesLayerCoeffEquiv p N hN W U) (q0SIdelesLayerCoeffEquiv_smul p N hN W U))

private def q0IdeleLayerCoeffEquiv (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    ((q0NormalLayer p N W U).rep (ideleFormation ℚ)).V ≃+
      FixedPoints.addSubgroup U.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ)) where
  toFun y :=
    have hy_top : ∀ v ∈ (q0LiftTopOpenSubgroup p N W U).toSubgroup,
        (ideleFormation ℚ).toRep.ρ v y.1 = y.1 := fun v hv ↦
      (ideleFormation ℚ).mem_level.mp y.2 v (by rwa [q0NormalLayer_top])
    let z0 : FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ) :=
      ⟨(ideleCoeffEquivIdeleFormation ℚ).symm y.1,
        (FixedPoints.mem_addSubgroup _ _ _).mpr fun k ↦ by
          apply (ideleCoeffEquivIdeleFormation ℚ).injective
          change ideleCoeffEquivIdeleFormation ℚ
              (k.1 • (ideleCoeffEquivIdeleFormation ℚ).symm y.1) =
            ideleCoeffEquivIdeleFormation ℚ
              ((ideleCoeffEquivIdeleFormation ℚ).symm y.1)
          rw [ideleCoeffEquivIdeleFormation_smul, AddEquiv.apply_symm_apply]
          exact hy_top k.1 (sepSRamifiedKer_le_q0LiftTop p N W U k.2)⟩
    ⟨z0, (FixedPoints.mem_addSubgroup _ _ _).mpr fun u ↦ Subtype.ext <| by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective u.1.1
      change (u.1.1 • z0).1 = z0.1
      rw [← hg]
      change g • z0.1 = z0.1
      apply (ideleCoeffEquivIdeleFormation ℚ).injective
      rw [ideleCoeffEquivIdeleFormation_smul, AddEquiv.apply_symm_apply]
      exact hy_top g ⟨u.1, u.2, hg.symm⟩⟩
  invFun c := ⟨ideleCoeffEquivIdeleFormation ℚ c.1.1,
    (ideleFormation ℚ).mem_level.mpr fun v hv ↦ by
      rw [q0NormalLayer_top] at hv
      rcases hv with ⟨w, hwU, hvw⟩
      have hfix : (w : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) • c.1 = c.1 :=
        (FixedPoints.mem_addSubgroup U.toSubgroup _ c.1).mp c.2 ⟨w, hwU⟩
      have hvw' : (w : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) =
          QuotientGroup.mk v := hvw
      rw [hvw'] at hfix
      rw [← ideleCoeffEquivIdeleFormation_smul]
      exact congrArg (ideleCoeffEquivIdeleFormation ℚ) (congrArg Subtype.val hfix)⟩
  left_inv y := Subtype.ext (AddEquiv.apply_symm_apply _ y.1)
  right_inv c := Subtype.ext (Subtype.ext (AddEquiv.symm_apply_apply _ c.1.1))
  map_add' a b := Subtype.ext (Subtype.ext (map_add _ a.1 b.1))

private theorem coe_q0IdeleLayerCoeffEquiv_apply (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (y : ((q0NormalLayer p N W U).rep (ideleFormation ℚ)).V) :
    ((q0IdeleLayerCoeffEquiv p N W U y).1 : IdeleCoeff ℚ) =
      (ideleCoeffEquivIdeleFormation ℚ).symm y.1 :=
  (rfl)

private theorem q0IdeleLayerCoeffEquiv_smul (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) (q : (q0NormalLayer p N W U).Gal)
    (y : ((q0NormalLayer p N W U).rep (ideleFormation ℚ)).V) :
    q0IdeleLayerCoeffEquiv p N W U
        (((q0NormalLayer p N W U).rep (ideleFormation ℚ)).ρ q y) =
      q0LayerGalEquivQuot p N W U q • q0IdeleLayerCoeffEquiv p N W U y := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    apply Subtype.ext
    apply Subtype.ext
    rw [q0LayerGalEquivQuot_mk]
    let w : W.toSubgroup := ⟨QuotientGroup.mk g.1, mem_q0NormalLayer_ground p N W U g⟩
    let c := q0IdeleLayerCoeffEquiv p N W U y
    have h1 : (((QuotientGroup.mk w : W.toSubgroup ⧸ U.toSubgroup) • c).1 : IdeleCoeff ℚ) =
        g.1 • c.1.1 := (rfl)
    rw [h1, coe_q0IdeleLayerCoeffEquiv_apply, coe_q0IdeleLayerCoeffEquiv_apply,
      (q0NormalLayer p N W U).rep_ρ_mk_apply_coe (ideleFormation ℚ) g y]
    apply (ideleCoeffEquivIdeleFormation ℚ).injective
    rw [ideleCoeffEquivIdeleFormation_smul, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply]

private theorem fixedField_q0NormalLayer_top' (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    fixedField (q0NormalLayer p N W U).top.toSubgroup = q0TopField p N W U :=
  (congrArg fixedField (congrArg OpenSubgroup.toSubgroup
    (q0NormalLayer_top p N W U))).trans (q0TopField_eq p N W U).symm

private def q0IdeleDirectLayerEquiv (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    FixedPoints.addSubgroup U.toSubgroup
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ)) ≃+
      (idelesRep (q0FixedField p N W) (q0TopField p N W U)).V :=
  (q0IdeleLayerCoeffEquiv p N W U).symm.trans
    (ideleLevelEquiv (fixedField_q0NormalLayer_top' p N W U)).symm

private theorem q0IdeleDirectLayerEquiv_smul (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (q : W.toSubgroup ⧸ U.toSubgroup)
    (m : FixedPoints.addSubgroup U.toSubgroup
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ))) :
    q0IdeleDirectLayerEquiv p N W U (q • m) =
      (idelesRep (q0FixedField p N W) (q0TopField p N W U)).ρ
        (q0QuotEquivGal p N W U q) (q0IdeleDirectLayerEquiv p N W U m) :=
  addEquiv_symm_trans_smul
    ((q0NormalLayer p N W U).rep (ideleFormation ℚ))
    (idelesRep (q0FixedField p N W) (q0TopField p N W U))
    (q0LayerGalEquivQuot p N W U) (q0QuotEquivGal p N W U)
    (q0IdeleLayerCoeffEquiv p N W U)
    (ideleLevelEquiv (fixedField_q0NormalLayer_top' p N W U))
    (q0IdeleLayerCoeffEquiv_smul p N W U)
    ((q0NormalLayer p N W U).ideleLevelEquiv_ρ (fixedField_q0NormalLayer_top' p N W U)
      (coe_q0QuotEquivGal_mk_apply p N W U)) q m

private def q0IdeleLayerEquivH2 (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    H2 (W.toSubgroup ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ))) ≃+
      groupCohomology (idelesRep (q0FixedField p N W) (q0TopField p N W U)) 2 :=
  layerEquivGroupCohomologyCov (idelesRep (q0FixedField p N W) (q0TopField p N W U))
    (q0QuotEquivGal p N W U) (q0IdeleDirectLayerEquiv p N W U)
    (q0IdeleDirectLayerEquiv_smul p N W U)

private def q0IdeleClassLayerEquivH2 (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    H2 (W.toSubgroup ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ))) ≃+
      groupCohomology (ideleClassRep (q0FixedField p N W) (q0TopField p N W U)) 2 :=
  layerEquivGroupCohomologyCov (ideleClassRep (q0FixedField p N W) (q0TopField p N W U))
    (q0QuotEquivGal p N W U)
    ((q0IdeleClassLayerCoeffEquiv p N W U).symm.trans
      (ideleClassLevelEquiv (fixedField_q0NormalLayer_top' p N W U)).symm)
    (addEquiv_symm_trans_smul ((q0NormalLayer p N W U).rep (globalFormation ℚ))
      (ideleClassRep (q0FixedField p N W) (q0TopField p N W U))
      (q0LayerGalEquivQuot p N W U) (q0QuotEquivGal p N W U)
      (q0IdeleClassLayerCoeffEquiv p N W U)
      (ideleClassLevelEquiv (fixedField_q0NormalLayer_top' p N W U))
      (q0IdeleClassLayerCoeffEquiv_smul p N W U)
      ((q0NormalLayer p N W U).ideleClassLevelEquiv_ρ (fixedField_q0NormalLayer_top' p N W U)
        (coe_q0QuotEquivGal_mk_apply p N W U)))


private def q0SIdelesInclMap (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    q0SIdelesAddSubgroup p N →+[W.toSubgroup]
      FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ) where
  toFun a := a.1
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def q0PrincipalInclMap (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ) →+[W.toSubgroup]
      FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ) where
  toFun u := (q0PrincipalShortExact p N).incl u
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' w u := (q0PrincipalShortExact p N).incl_equivariant w.1 u

private def q0SIdeleInclMap (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    q0SUnitsAddSubgroup p N →+[W.toSubgroup] q0SIdelesAddSubgroup p N where
  toFun u := (q0SIdeleShortExact p N).incl u
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' w u := (q0SIdeleShortExact p N).incl_equivariant w.1 u

private def q0SIdelesToIdeleClassW (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    q0SIdelesAddSubgroup p N →+[W.toSubgroup]
      FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ) where
  toFun a := (q0ClassQuotShortExact p N).incl ((q0SIdeleShortExact p N).proj a)
  map_zero' := by rw [map_zero, map_zero]
  map_add' a b := by rw [map_add, map_add]
  map_smul' w a := by
    change (q0ClassQuotShortExact p N).incl ((q0SIdeleShortExact p N).proj (w.1 • a)) =
      w.1 • (q0ClassQuotShortExact p N).incl ((q0SIdeleShortExact p N).proj a)
    rw [(q0SIdeleShortExact p N).proj_equivariant w.1 a,
      (q0ClassQuotShortExact p N).incl_equivariant w.1 _]

private theorem q0SIdelesIncl_fwd (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (a : (sIdelesRep (K := q0FixedField p N W) (q0TopField p N W U)
      (q0RamifiedFinset p N hN W)).V) :
    q0IdeleDirectLayerEquiv p N W U
      (fixedPointsMapEquiv U.toSubgroup (q0SIdelesInclMap p N W)
        (q0SIdelesLayerCoeffEquiv p N hN W U a)) =
      (sIdelesToIdeles (K := q0FixedField p N W) (q0TopField p N W U)
        (q0RamifiedFinset p N hN W)).hom a :=
  (ideleLevelEquiv (fixedField_q0NormalLayer_top' p N W U)).injective <|
    ((ideleLevelEquiv (fixedField_q0NormalLayer_top' p N W U)).apply_symm_apply _).trans <|
      (q0IdeleLayerCoeffEquiv p N W U).injective <|
        ((q0IdeleLayerCoeffEquiv p N W U).apply_symm_apply _).trans <|
          Subtype.ext <| Subtype.ext <|
            (coe_q0SIdelesLayerCoeffEquiv_apply p N hN W U a).trans <|
              (ideleCoeffEquivIdeleFormation ℚ).injective <|
                (congrArg (ideleCoeffEquivIdeleFormation ℚ)
                  (congrArg (ideleCoeffOfIntermediateField ℚ (q0TopField p N W U))
                    (sIdelesToIdeles_hom_apply (K := q0FixedField p N W)
                      (q0TopField p N W U) (q0RamifiedFinset p N hN W) a).symm)).trans <|
                  (ideleLevelEquiv_apply_coe
                    (fixedField_q0NormalLayer_top' p N W U) _).symm.trans <|
                    ((ideleCoeffEquivIdeleFormation ℚ).apply_symm_apply _).symm.trans <|
                      congrArg (ideleCoeffEquivIdeleFormation ℚ)
                        (coe_q0IdeleLayerCoeffEquiv_apply p N W U _).symm

private theorem q0PrincipalIncl_fwd (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (u : (Rep.ofMulDistribMulAction Gal(q0TopField p N W U/q0FixedField p N W)
      (q0TopField p N W U)ˣ).V) :
    q0IdeleDirectLayerEquiv p N W U
      (fixedPointsMapEquiv U.toSubgroup (q0PrincipalInclMap p N W)
        (q0UnitsLayerCoeffEquiv p N W U u)) =
      (unitsToIdeles (q0FixedField p N W) (q0TopField p N W U)).hom u :=
  (ideleLevelEquiv (fixedField_q0NormalLayer_top' p N W U)).injective <|
    ((ideleLevelEquiv (fixedField_q0NormalLayer_top' p N W U)).apply_symm_apply _).trans <|
      (q0IdeleLayerCoeffEquiv p N W U).injective <|
        ((q0IdeleLayerCoeffEquiv p N W U).apply_symm_apply _).trans <|
          Subtype.ext <| Subtype.ext <|
            (ideleCoeffEquivIdeleFormation ℚ).injective <|
              (congrArg (ideleCoeffEquivIdeleFormation ℚ)
                (((congrArg (principalIdele ℚ)
                    (q0UnitsLayerCoeffEquiv_apply_val p N W U u)).trans
                    (principalIdele_ofMul_map_algebraMap ((Rep.toAdditive u).toMul))).trans
                  (congrArg (ideleCoeffOfIntermediateField ℚ (q0TopField p N W U))
                    (unitsToIdeles_hom_apply (K := q0FixedField p N W)
                      (q0TopField p N W U) u).symm))).trans <|
                (ideleLevelEquiv_apply_coe
                  (fixedField_q0NormalLayer_top' p N W U) _).symm.trans <|
                  ((ideleCoeffEquivIdeleFormation ℚ).apply_symm_apply _).symm.trans <|
                    congrArg (ideleCoeffEquivIdeleFormation ℚ)
                      (coe_q0IdeleLayerCoeffEquiv_apply p N W U _).symm

private theorem q0SIdelesIncl_layer_eq (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (x : H2 (W.toSubgroup ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup (q0SIdelesAddSubgroup p N))) :
    q0IdeleLayerEquivH2 p N W U
      (explicitCoeff2 (W.toSubgroup ⧸ U.toSubgroup) _
        (fixedPointsMapEquiv U.toSubgroup (q0SIdelesInclMap p N W))
        continuous_of_discreteTopology x) =
      (groupCohomology.map (MonoidHom.id _)
        (sIdelesToIdeles (K := q0FixedField p N W) (q0TopField p N W U)
          (q0RamifiedFinset p N hN W)) 2).hom
        (q0SIdelesLayerEquivH2 p N hN W U x) :=
  layerEquivGroupCohomology_explicitCoeff2
    (sIdelesRep (K := q0FixedField p N W) (q0TopField p N W U) (q0RamifiedFinset p N hN W))
    (idelesRep (q0FixedField p N W) (q0TopField p N W U))
    (q0QuotEquivGal p N W U)
    (q0SIdelesLayerCoeffEquiv p N hN W U)
    (q0IdeleDirectLayerEquiv p N W U)
    (addEquiv_symm_smul_of_mulAction (q0QuotEquivGal p N W U)
      (q0SIdelesLayerCoeffEquiv p N hN W U) (q0SIdelesLayerCoeffEquiv_smul p N hN W U))
    (q0IdeleDirectLayerEquiv_smul p N W U)
    (fixedPointsMapEquiv U.toSubgroup (q0SIdelesInclMap p N W))
    (sIdelesToIdeles (K := q0FixedField p N W) (q0TopField p N W U) (q0RamifiedFinset p N hN W))
    (q0SIdelesIncl_fwd p N hN W U) x

private theorem q0PrincipalIncl_layer_eq (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (x : H2 (W.toSubgroup ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)))) :
    q0IdeleLayerEquivH2 p N W U
      (explicitCoeff2 (W.toSubgroup ⧸ U.toSubgroup) _
        (fixedPointsMapEquiv U.toSubgroup (q0PrincipalInclMap p N W))
        continuous_of_discreteTopology x) =
      (groupCohomology.map (MonoidHom.id _)
        (unitsToIdeles (q0FixedField p N W) (q0TopField p N W U)) 2).hom
        (q0UnitsLayerEquivH2 p N W U x) := by
  have heq : layerEquivGroupCohomology
      (Rep.ofMulDistribMulAction Gal(q0TopField p N W U/q0FixedField p N W)
        (q0TopField p N W U)ˣ)
      (q0QuotEquivGal p N W U) (q0UnitsLayerCoeffEquiv p N W U)
      (q0UnitsLayerCoeffEquiv_symm_smul p N W U) x =
      q0UnitsLayerEquivH2 p N W U x :=
    DFunLike.congr_fun (q0UnitsLayerEquivH2_eq p N W U).symm x
  refine (layerEquivGroupCohomology_explicitCoeff2
    (G := W.toSubgroup ⧸ U.toSubgroup)
    (H := Gal(q0TopField p N W U/q0FixedField p N W))
    (M := FixedPoints.addSubgroup U.toSubgroup
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)))
    (N := FixedPoints.addSubgroup U.toSubgroup
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ)))
    (Rep.ofMulDistribMulAction Gal(q0TopField p N W U/q0FixedField p N W)
      (q0TopField p N W U)ˣ)
    (idelesRep (q0FixedField p N W) (q0TopField p N W U))
    (q0QuotEquivGal p N W U)
    (q0UnitsLayerCoeffEquiv p N W U)
    (q0IdeleDirectLayerEquiv p N W U)
    (q0UnitsLayerCoeffEquiv_symm_smul p N W U)
    (q0IdeleDirectLayerEquiv_smul p N W U)
    (fixedPointsMapEquiv U.toSubgroup (q0PrincipalInclMap p N W))
    (unitsToIdeles (q0FixedField p N W) (q0TopField p N W U))
    (q0PrincipalIncl_fwd p N W U) x).trans
    (congrArg
      (groupCohomology.map
        (A := Rep.ofMulDistribMulAction
          Gal(q0TopField p N W U/q0FixedField p N W) (q0TopField p N W U)ˣ)
        (B := idelesRep (q0FixedField p N W) (q0TopField p N W U))
        (MonoidHom.id Gal(q0TopField p N W U/q0FixedField p N W))
        (unitsToIdeles (q0FixedField p N W) (q0TopField p N W U)) 2).hom heq)

private theorem q0SIdelesIncl_h2_injective (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    Function.Injective
      (explicitCoeff2 W.toSubgroup (q0SIdelesAddSubgroup p N)
        (q0SIdelesInclMap p N W) continuous_of_discreteTopology) := by
  have _ : CompactSpace W.toSubgroup := compactSpace_openSubgroup W
  have _ : TotallyDisconnectedSpace W.toSubgroup := Subtype.totallyDisconnectedSpace
  refine explicitCoeff2_injective_of_forall_openNormalSubgroup (q0SIdelesInclMap p N W) fun U ↦ ?_
  exact explicitCoeff2_injective_via_groupCohomology
    (q0QuotEquivGal p N W U)
    (q0SIdelesLayerCoeffEquiv p N hN W U)
    (q0IdeleDirectLayerEquiv p N W U)
    (addEquiv_symm_smul_of_mulAction (q0QuotEquivGal p N W U)
      (q0SIdelesLayerCoeffEquiv p N hN W U) (q0SIdelesLayerCoeffEquiv_smul p N hN W U))
    (q0IdeleDirectLayerEquiv_smul p N W U)
    (fixedPointsMapEquiv U.toSubgroup (q0SIdelesInclMap p N W))
    (sIdelesToIdeles (K := q0FixedField p N W) (q0TopField p N W U) (q0RamifiedFinset p N hN W))
    (q0SIdelesIncl_fwd p N hN W U)
    (sIdelesToIdeles_groupCohomology_injective (ramifiedSupport_q0TopField_subset p N hN W U) 2)

private theorem h2WFixedUnitsToBr_eq_zero_of_principal_eq_zero (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    {d : H2 W.toSubgroup (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ))}
    (hd : explicitCoeff2 W.toSubgroup _ (q0PrincipalInclMap p N W)
      continuous_of_discreteTopology d = 0) :
    h2WFixedUnitsToBr p N W d = 0 := by
  have _ : CompactSpace W.toSubgroup := compactSpace_openSubgroup W
  have _ : TotallyDisconnectedSpace W.toSubgroup := Subtype.totallyDisconnectedSpace
  obtain ⟨U, dU, rfl, hdU0⟩ :=
    exists_openNormalSubgroup_transition_eq_zero_of_explicitCoeff2_eq_zero
      (q0PrincipalInclMap p N W) hd
  let yU := q0UnitsLayerEquivH2 p N W U dU
  have hid0 : (groupCohomology.map (MonoidHom.id _)
      (unitsToIdeles (q0FixedField p N W) (q0TopField p N W U)) 2).hom yU = 0 :=
    ((q0PrincipalIncl_layer_eq p N W U dU).symm.trans
      (congrArg (q0IdeleLayerEquivH2 p N W U) hdU0)).trans (map_zero _)
  have hloc0 := (map_unitsToIdeles_eq_zero_iff_brLocalization_eq_zero
    (q0TopAlgHom p N W U) yU).mp hid0
  have hbr0 : relBrInfl (q0FixedField p N W) (q0TopField p N W U)
      (q0TopAlgHom p N W U) yU = 0 :=
    brLocalization_injective (q0FixedField p N W) (hloc0.trans (map_zero _).symm)
  have hsymm : h2WFixedUnitsToBr p N W
      (explicitInfl2 W.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) U.toSubgroup dU) =
      h2WFixedUnitsToBr p N W
        (explicitInfl2 W.toSubgroup
          (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) U.toSubgroup
          ((q0UnitsLayerEquivH2 p N W U).symm yU)) :=
    congrArg (fun t ↦ h2WFixedUnitsToBr p N W (explicitInfl2 W.toSubgroup
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) U.toSubgroup t))
      ((q0UnitsLayerEquivH2 p N W U).symm_apply_apply dU).symm
  exact (hsymm.trans (h2WFixedUnitsToBr_infl_eq_relBrInfl p N W U yU)).trans hbr0

/-- For a finite Galois extension `L / K` of number fields unramified outside `S`, the map
`H²(Gal(L/K), 𝕁_{L, S}) → H²(Gal(L/K), 𝕁_L) → H²(Gal(L/K), (L ⊗_K K_v)^×)` vanishes at every
finite place `v ∉ S`. -/
theorem sIdelesToIdeles_semilocal_eq_zero_outside {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : NumberField.ramifiedSupport K L ⊆ S)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S)
    (z : groupCohomology (sIdelesRep (K := K) L S) 2) :
    (groupCohomology.map (MonoidHom.id _)
      (sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v) 2).hom z = 0 := by
  classical
  let F := tateCohomologyFunctor (R := ℤ) (G := L ≃ₐ[K] L) (2 : ℤ)
  let e := _root_.TateCohomology.isoGroupCohomology (R := ℤ) (G := L ≃ₐ[K] L) 2
  let y : tateCohomology (sIdelesRep (K := K) L S) 2 := (e.inv.app (sIdelesRep (K := K) L S)).hom z
  have hz_eq : (e.hom.app (sIdelesRep (K := K) L S)).hom y = z :=
    (e.app (sIdelesRep (K := K) L S)).inv_hom_id_apply z
  have hy_nat : (e.inv.app (semilocalUnitsRep L v)).hom
      ((groupCohomology.map (A := sIdelesRep (K := K) L S) (B := semilocalUnitsRep L v)
        (MonoidHom.id (L ≃ₐ[K] L))
        (sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v) 2).hom z) =
      (F.map (sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v)).hom y := by
    rw [← hz_eq, ← groupCohomology.functor_map]
    have hnat := ConcreteCategory.congr_hom
      (e.inv.naturality (sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v))
      ((e.hom.app (sIdelesRep (K := K) L S)).hom y)
    simp only [ConcreteCategory.comp_apply] at hnat
    have hcancel : (e.inv.app (sIdelesRep (K := K) L S)).hom
        ((e.hom.app (sIdelesRep (K := K) L S)).hom y) = y :=
      (e.app (sIdelesRep (K := K) L S)).hom_inv_id_apply y
    exact hnat.trans (congrArg (F.map _).hom hcancel)
  refine (e.app (semilocalUnitsRep L v)).symm.toLinearEquiv.injective
    (Eq.trans ?_ (map_zero _).symm)
  change (e.inv.app (semilocalUnitsRep L v)).hom
      ((groupCohomology.map (MonoidHom.id _)
        (sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v) 2).hom z) = 0
  refine hy_nat.trans ?_
  let v_out : {v' : HeightOneSpectrum (𝓞 K) // v' ∉ S} := ⟨v, hv⟩
  let f_inr : sIdelesRep (K := K) L S ⟶ semilocalIntegralUnitsRep L v :=
    sIdelesToFiniteSIdeles L S ≫ (finiteSIdelesPiIso L S).hom ≫ Rep.piProj _ (Sum.inr v_out)
  have hcomp : f_inr ≫ semilocalIntegralUnitsIncl L v =
      sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v := by
    ext (u : Additive (GlobalNumberFields.sIdeles (K := K) L S))
    have h1 : f_inr.hom u =
        Additive.ofMul (⟨finiteIdeleSemilocalHom L v
          (IdeleGroup.toFiniteIdele (𝓞 L) L u.toMul.1),
          mem_finiteSIdeles_iff.1 (toFiniteIdele_mem_finiteSIdeles_iff.2 u.toMul.2) v hv⟩ :
          semilocalIntegralUnits L v) :=
      (Rep.piProj_hom_apply _ _).trans <|
        (congrArg (fun q ↦ (finiteSIdelesPiIso L S).hom.hom q (Sum.inr v_out))
          (sIdelesToFiniteSIdeles_hom_apply L S u)).trans
            (finiteSIdelesPiIso_hom_apply_inr L S _ v_out)
    have h2 : (sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v).hom u =
        Additive.ofMul (finiteIdeleSemilocalHom L v
          (IdeleGroup.toFiniteIdele (𝓞 L) L u.toMul.1)) :=
      (congrArg (idelesToSemilocalUnits L v).hom
        (sIdelesToIdeles_hom_apply (K := K) L S u)).trans
          (idelesToSemilocalUnits_hom_apply L v _)
    exact ((congrArg (semilocalIntegralUnitsIncl L v).hom h1).trans
      (semilocalIntegralUnitsIncl_apply v _)).trans h2.symm
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
  have hv_not : w.under (𝓞 K) ∉ S := hw ▸ hv
  have _ := TauCeti.NumberField.isUnramifiedAway_ramifiedSupport (w.under (𝓞 K))
    (fun h ↦ hv_not (hS h)) w.asIdeal
  have hz0 : IsZero (tateCohomology (semilocalIntegralUnitsRep L v) 2) :=
    hw ▸ isZero_tateCohomology_semilocalIntegralUnitsRep_of_neZero (w.under (𝓞 K)) w 2
  have hsub := ModuleCat.subsingleton_of_isZero hz0
  rw [← hcomp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    hsub.elim ((F.map f_inr).hom y) 0, map_zero]

private theorem q0Principal_comp_q0SUnits (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    (q0PrincipalInclMap p N W).comp (q0SUnitsInclMap p N W) =
      (q0SIdelesInclMap p N W).comp (q0SIdeleInclMap p N W) :=
  DFunLike.ext _ _ fun u ↦ by
    change (q0PrincipalShortExact p N).incl (q0SUnitsInclMap p N W u) = _
    rw [q0SUnitsInclMap_apply]
    exact (coe_q0SIdeleShortExact_incl p N u).symm

private theorem fixedPointsMapEquiv_q0Principal_comp_q0SUnits (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    (fixedPointsMapEquiv U.toSubgroup (q0PrincipalInclMap p N W)).comp
        (fixedPointsMapEquiv U.toSubgroup (q0SUnitsInclMap p N W)) =
      (fixedPointsMapEquiv U.toSubgroup (q0SIdelesInclMap p N W)).comp
        (fixedPointsMapEquiv U.toSubgroup (q0SIdeleInclMap p N W)) :=
  DFunLike.ext _ _ fun m ↦ Subtype.ext <| by
    change (q0PrincipalShortExact p N).incl (q0SUnitsInclMap p N W m.1) = _
    rw [q0SUnitsInclMap_apply]
    exact (coe_q0SIdeleShortExact_incl p N m.1).symm

/-- If `u_E ∈ H²(Gal(L/K), L^×)` has the same idele image as an `S`-idele cohomology class and
`L / K` is unramified outside `S`, then its semilocal image vanishes at every `v ∉ S`. -/
theorem unitsToIdeles_semilocal_eq_zero_of_sIdeles_eq {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : NumberField.ramifiedSupport K L ⊆ S)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S)
    (u_E : groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 2)
    (s_E : groupCohomology (sIdelesRep (K := K) L S) 2)
    (hid_eq : (groupCohomology.map (MonoidHom.id Gal(L/K)) (unitsToIdeles K L) 2).hom u_E =
      (groupCohomology.map (MonoidHom.id Gal(L/K)) (sIdelesToIdeles (K := K) L S) 2).hom s_E) :
    (groupCohomology.map (MonoidHom.id Gal(L/K))
      (unitsToIdeles K L ≫ idelesToSemilocalUnits L v) 2).hom u_E = 0 := by
  rw [groupCohomology.map_id_comp, ModuleCat.comp_apply, hid_eq,
    ← ModuleCat.comp_apply, ← groupCohomology.map_id_comp]
  exact sIdelesToIdeles_semilocal_eq_zero_outside hS hv s_E

/-- If `u_E ∈ H²(Gal(L/K), L^×)` matches an `S`-idele class in `H²(Gal(L/K), 𝕁_L)` and `L / K`
is unramified outside `S`, then `relBrInfl K L iKL u_E` has vanishing local Hasse invariant at
every finite place `v ∉ S`. -/
theorem finiteInvAt_relBrInfl_eq_zero_of_sIdeles_eq
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (iKL : L →ₐ[K] SeparableClosure K)
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : NumberField.ramifiedSupport K L ⊆ S)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S)
    (u_E : groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 2)
    (s_E : groupCohomology (sIdelesRep (K := K) L S) 2)
    (hid_eq : (groupCohomology.map (MonoidHom.id Gal(L/K)) (unitsToIdeles K L) 2).hom u_E =
      (groupCohomology.map (MonoidHom.id Gal(L/K)) (sIdelesToIdeles (K := K) L S) 2).hom s_E) :
    finiteInvAt K v (relBrInfl K L iKL u_E) = 0 := by
  rw [finiteInvAt_eq_zero_iff]
  exact (map_unitsToIdeles_idelesToSemilocalUnits_eq_zero_iff_brBaseChange_eq_zero iKL u_E).mp
    (unitsToIdeles_semilocal_eq_zero_of_sIdeles_eq hS hv u_E s_E hid_eq)

/-- For a finite Galois extension `L / K` of number fields unramified outside `S`, a relative
Brauer class `relBrInfl K L iKL u` is unramified at all finite places outside `S` if and only if
the idele image of `u` lifts to `H²(Gal(L/K), 𝕁_{L, S})`. -/
theorem forall_finiteInvAt_relBrInfl_eq_zero_iff_exists_sIdeles
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (iKL : L →ₐ[K] SeparableClosure K)
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : NumberField.ramifiedSupport K L ⊆ S)
    (u : groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 2) :
    (∀ v ∉ S, finiteInvAt K v (relBrInfl K L iKL u) = 0) ↔
      ∃ s : groupCohomology (sIdelesRep (K := K) L S) 2,
        (groupCohomology.map (MonoidHom.id Gal(L/K))
          (sIdelesToIdeles (K := K) L S) 2).hom s =
        (groupCohomology.map (MonoidHom.id Gal(L/K)) (unitsToIdeles K L) 2).hom u := by
  refine ⟨fun hunram ↦ ?_, fun ⟨s, hs⟩ _ hv ↦
    finiteInvAt_relBrInfl_eq_zero_of_sIdeles_eq iKL hS hv u s hs.symm⟩
  obtain ⟨s, hs⟩ := exists_sIdeles_groupCohomology_of_semilocal_eq_zero hS 2
    ((groupCohomology.map (MonoidHom.id Gal(L/K)) (unitsToIdeles K L) 2).hom u)
    fun v hv ↦ by
      have h : groupCohomology.map (MonoidHom.id Gal(L/K))
          (unitsToIdeles K L ≫ idelesToSemilocalUnits L v) 2 u = 0 := by
        rw [map_unitsToIdeles_idelesToSemilocalUnits_eq_zero_iff_brBaseChange_eq_zero iKL u,
          ← finiteInvAt_eq_zero_iff]
        exact hunram v hv
      rwa [groupCohomology.map_id_comp, ModuleCat.comp_apply] at h
  exact ⟨s, hs⟩

private theorem finiteInvAt_h2Q0SUnitsToBr_explicitInfl2_eq_zero_outside
    (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (xU : H2 (W.toSubgroup ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup (q0SUnitsAddSubgroup p N)))
    {v : HeightOneSpectrum (𝓞 (q0FixedField p N W))}
    (hv : v ∉ q0RamifiedFinset p N hN W) :
    finiteInvAt (q0FixedField p N W) v
      (h2Q0SUnitsToBr p N W
        (explicitInfl2 W.toSubgroup (q0SUnitsAddSubgroup p N) U.toSubgroup xU)) = 0 := by
  have _ : CompactSpace W.toSubgroup := compactSpace_openSubgroup W
  let uU := explicitCoeff2 (W.toSubgroup ⧸ U.toSubgroup) _
    (fixedPointsMapEquiv U.toSubgroup (q0SUnitsInclMap p N W))
    continuous_of_discreteTopology xU
  let sU := explicitCoeff2 (W.toSubgroup ⧸ U.toSubgroup) _
    (fixedPointsMapEquiv U.toSubgroup (q0SIdeleInclMap p N W))
    continuous_of_discreteTopology xU
  have hbr_eq : h2Q0SUnitsToBr p N W
      (explicitInfl2 W.toSubgroup (q0SUnitsAddSubgroup p N) U.toSubgroup xU) =
      relBrInfl (q0FixedField p N W) (q0TopField p N W U) (q0TopAlgHom p N W U)
        (q0UnitsLayerEquivH2 p N W U uU) :=
    (h2Q0SUnitsToBr_apply p N W _).trans <|
      (congrArg (h2WFixedUnitsToBr p N W)
        (explicitInfl2_explicitCoeff2_fixedPoints U (q0SUnitsInclMap p N W) xU).symm).trans <|
      (congrArg (fun t ↦ h2WFixedUnitsToBr p N W
          (explicitInfl2 W.toSubgroup
            (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) U.toSubgroup t))
        ((q0UnitsLayerEquivH2 p N W U).symm_apply_apply uU).symm).trans
        (h2WFixedUnitsToBr_infl_eq_relBrInfl p N W U (q0UnitsLayerEquivH2 p N W U uU))
  have hid_mid : explicitCoeff2 (W.toSubgroup ⧸ U.toSubgroup) _
      (fixedPointsMapEquiv U.toSubgroup (q0PrincipalInclMap p N W))
      continuous_of_discreteTopology uU =
      explicitCoeff2 (W.toSubgroup ⧸ U.toSubgroup) _
        (fixedPointsMapEquiv U.toSubgroup (q0SIdelesInclMap p N W))
        continuous_of_discreteTopology sU :=
    (explicitCoeff2_comp_apply
      (fixedPointsMapEquiv U.toSubgroup (q0SUnitsInclMap p N W))
      (fixedPointsMapEquiv U.toSubgroup (q0PrincipalInclMap p N W)) xU).trans <|
      (congrArg (fun f ↦ explicitCoeff2 (W.toSubgroup ⧸ U.toSubgroup)
          (FixedPoints.addSubgroup U.toSubgroup (q0SUnitsAddSubgroup p N))
          f continuous_of_discreteTopology xU)
        (fixedPointsMapEquiv_q0Principal_comp_q0SUnits p N W U)).trans
      (explicitCoeff2_comp_apply
        (fixedPointsMapEquiv U.toSubgroup (q0SIdeleInclMap p N W))
        (fixedPointsMapEquiv U.toSubgroup (q0SIdelesInclMap p N W)) xU).symm
  have hid_eq : (groupCohomology.map
      (MonoidHom.id Gal(q0TopField p N W U/q0FixedField p N W))
      (unitsToIdeles (q0FixedField p N W) (q0TopField p N W U)) 2).hom
        (q0UnitsLayerEquivH2 p N W U uU) =
      (groupCohomology.map
        (MonoidHom.id Gal(q0TopField p N W U/q0FixedField p N W))
        (sIdelesToIdeles (K := q0FixedField p N W) (q0TopField p N W U)
          (q0RamifiedFinset p N hN W)) 2).hom
        (q0SIdelesLayerEquivH2 p N hN W U sU) :=
    (q0PrincipalIncl_layer_eq p N W U uU).symm.trans
      ((congrArg (q0IdeleLayerEquivH2 p N W U) hid_mid).trans
        (q0SIdelesIncl_layer_eq p N hN W U sU))
  exact (congrArg (finiteInvAt (q0FixedField p N W) v) hbr_eq).trans
    (finiteInvAt_relBrInfl_eq_zero_of_sIdeles_eq (q0TopAlgHom p N W U)
      (ramifiedSupport_q0TopField_subset p N hN W U) hv _ _ hid_eq)

private theorem finiteInvAt_h2Q0SUnitsToBr_eq_zero_outside (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (x : H2 W.toSubgroup (q0SUnitsAddSubgroup p N))
    {v : HeightOneSpectrum (𝓞 (q0FixedField p N W))}
    (hv : v ∉ q0RamifiedFinset p N hN W) :
    finiteInvAt (q0FixedField p N W) v (h2Q0SUnitsToBr p N W x) = 0 := by
  have _ : CompactSpace W.toSubgroup := compactSpace_openSubgroup W
  obtain ⟨U, xU, rfl⟩ := exists_explicitInfl2_eq x
  exact finiteInvAt_h2Q0SUnitsToBr_explicitInfl2_eq_zero_outside p N hN W U xU hv

private theorem q0SIdelesToIdeleClassW_fwd (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (a : (sIdelesRep (K := q0FixedField p N W) (q0TopField p N W U)
      (q0RamifiedFinset p N hN W)).V) :
    (ideleClassLevelEquiv (fixedField_q0NormalLayer_top' p N W U)).symm
      ((q0IdeleClassLayerCoeffEquiv p N W U).symm
        (fixedPointsMapEquiv U.toSubgroup (q0SIdelesToIdeleClassW p N W)
          (q0SIdelesLayerCoeffEquiv p N hN W U a))) =
      (sIdelesToIdeleClass (K := q0FixedField p N W) (q0TopField p N W U)
        (q0RamifiedFinset p N hN W)).hom a :=
  (ideleClassLevelEquiv (fixedField_q0NormalLayer_top' p N W U)).injective <|
    ((ideleClassLevelEquiv (fixedField_q0NormalLayer_top' p N W U)).apply_symm_apply _).trans <|
      (q0IdeleClassLayerCoeffEquiv p N W U).injective <|
        ((q0IdeleClassLayerCoeffEquiv p N W U).apply_symm_apply _).trans <|
          Subtype.ext <| Subtype.ext <|
            (coe_q0ClassQuot_incl_q0SIdele_proj p N _).trans <|
              (congrArg (ideleClassMk ℚ)
                (coe_q0SIdelesLayerCoeffEquiv_apply p N hN W U a)).trans <|
                (ideleClassCoeffEquivGlobalFormation ℚ).injective <|
                  (ideleClassLevelEquiv_mk (fixedField_q0NormalLayer_top' p N W U)
                    a.toMul.1).symm.trans <|
                    (congrArg (fun z ↦
                        (ideleClassLevelEquiv (fixedField_q0NormalLayer_top' p N W U) z).1)
                      (sIdelesToIdeleClass_hom_apply (K := q0FixedField p N W)
                        (q0TopField p N W U) (q0RamifiedFinset p N hN W) a).symm).trans <|
                      ((ideleClassCoeffEquivGlobalFormation ℚ).apply_symm_apply _).symm.trans <|
                        congrArg (ideleClassCoeffEquivGlobalFormation ℚ)
                          (coe_q0IdeleClassLayerCoeffEquiv_apply p N W U _).symm

private theorem q0SIdelesToIdeleClassW_layer_eq (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (x : H2 (W.toSubgroup ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup (q0SIdelesAddSubgroup p N))) :
    q0IdeleClassLayerEquivH2 p N W U
      (explicitCoeff2 (W.toSubgroup ⧸ U.toSubgroup) _
        (fixedPointsMapEquiv U.toSubgroup (q0SIdelesToIdeleClassW p N W))
        continuous_of_discreteTopology x) =
      (groupCohomology.map (MonoidHom.id _)
        (sIdelesToIdeleClass (K := q0FixedField p N W) (q0TopField p N W U)
          (q0RamifiedFinset p N hN W)) 2).hom
        (q0SIdelesLayerEquivH2 p N hN W U x) :=
  layerEquivGroupCohomology_explicitCoeff2
    (sIdelesRep (K := q0FixedField p N W) (q0TopField p N W U) (q0RamifiedFinset p N hN W))
    (ideleClassRep (q0FixedField p N W) (q0TopField p N W U))
    (q0QuotEquivGal p N W U)
    (q0SIdelesLayerCoeffEquiv p N hN W U)
    ((q0IdeleClassLayerCoeffEquiv p N W U).symm.trans
      (ideleClassLevelEquiv (fixedField_q0NormalLayer_top' p N W U)).symm)
    (addEquiv_symm_smul_of_mulAction (q0QuotEquivGal p N W U)
      (q0SIdelesLayerCoeffEquiv p N hN W U) (q0SIdelesLayerCoeffEquiv_smul p N hN W U))
    (addEquiv_symm_trans_smul ((q0NormalLayer p N W U).rep (globalFormation ℚ))
      (ideleClassRep (q0FixedField p N W) (q0TopField p N W U))
      (q0LayerGalEquivQuot p N W U) (q0QuotEquivGal p N W U)
      (q0IdeleClassLayerCoeffEquiv p N W U)
      (ideleClassLevelEquiv (fixedField_q0NormalLayer_top' p N W U))
      (q0IdeleClassLayerCoeffEquiv_smul p N W U)
      ((q0NormalLayer p N W U).ideleClassLevelEquiv_ρ (fixedField_q0NormalLayer_top' p N W U)
        (coe_q0QuotEquivGal_mk_apply p N W U)))
    (fixedPointsMapEquiv U.toSubgroup (q0SIdelesToIdeleClassW p N W))
    (sIdelesToIdeleClass (K := q0FixedField p N W) (q0TopField p N W U) (q0RamifiedFinset p N hN W))
    (q0SIdelesToIdeleClassW_fwd p N hN W U) x

private theorem brBaseChange_eq_zero_of_isPrimitiveRoot {F E : Type}
    [Field F] [NumberField F] [Field E] [Algebra F E]
    {p r : ℕ} (hp : p.Prime) {b_br : Br F}
    (hr : ∀ (C : Type) [Field C] [NumberField C] [Algebra F C]
      [IsCyclotomicExtension {p ^ r} F C],
      ∃ L : IntermediateField F C, IsGalois F L ∧ IsCyclic Gal(L/F) ∧
        brLocalization L (brBaseChange F L b_br) = 0)
    {ζ : E} (hζ : IsPrimitiveRoot ζ (p ^ r)) :
    brBaseChange F E b_br = 0 := by
  have _ : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let C : IntermediateField F E := adjoin F {b : E | b ^ (p ^ r) = 1}
  have _ : IsCyclotomicExtension {p ^ r} F C := hζ.isCyclotomicExtension_adjoin_nth_roots
  have _ : FiniteDimensional F C := IsCyclotomicExtension.finiteDimensional {p ^ r} F C
  have _ : NumberField C := NumberField.of_module_finite F C
  obtain ⟨L, _, _, hlocL⟩ := hr C
  have hbrL0 : brBaseChange F L b_br = 0 :=
    brLocalization_injective L (hlocL.trans (map_zero _).symm)
  have hbrC0 : brBaseChange F C b_br = 0 :=
    brBaseChange_eq_zero_of_algHom L.val hbrL0
  exact brBaseChange_eq_zero_of_algHom C.val hbrC0

/-- Every `p^k`-torsion Brauer class over a number field `F` splits over any number field
extension `E / F` containing a primitive `p^r`-th root of unity for sufficiently large `r`. -/
theorem exists_cyclotomic_level_brBaseChange_eq_zero (F : Type)
    [Field F] [NumberField F] (p k : ℕ) (hp : p.Prime) (b : Br F)
    (hb_tor : (p ^ k) • b = 0) :
    ∃ r : ℕ, ∀ {E : Type} [Field E] [NumberField E] [Algebra F E]
      {ζ : E}, IsPrimitiveRoot ζ (p ^ r) → brBaseChange F E b = 0 := by
  obtain ⟨r, hr⟩ := (eventually_exists_isCyclic_brLocalization_eq_zero F hp b hb_tor).exists
  exact ⟨r, fun hζ ↦ brBaseChange_eq_zero_of_isPrimitiveRoot hp hr hζ⟩

private theorem sIdelesToIdeleClass_eq_comp {F E : Type}
    [Field F] [Field E] [NumberField E] [Algebra F E]
    (S_F : Finset (HeightOneSpectrum (𝓞 F))) :
    sIdelesToIdeleClass (K := F) E S_F =
      sIdelesToIdeles (K := F) E S_F ≫ idelesToIdeleClass F E := by
  ext x
  exact (sIdelesToIdeleClass_hom_apply (K := F) E S_F x).trans
    ((congrArg (idelesToIdeleClass F E).hom
      (sIdelesToIdeles_hom_apply (K := F) E S_F x)).trans
      (idelesToIdeleClass_hom_apply (K := F) (L := E) _)).symm

private theorem map_id_apply_map_id_apply_eq_zero {G : Type} [Group G]
    {A B C : Rep ℤ G} (φ : A ⟶ B) (ψ : B ⟶ C) (h0 : φ ≫ ψ = 0)
    (y : groupCohomology A 2) :
    (groupCohomology.map (MonoidHom.id G) ψ 2).hom
      ((groupCohomology.map (MonoidHom.id G) φ 2).hom y) = 0 := by
  have hm : groupCohomology.map (MonoidHom.id G) (0 : A ⟶ C) 2 = 0 :=
    (groupCohomology.functor ℤ G 2).map_zero A C
  rw [← ModuleCat.comp_apply, ← groupCohomology.map_id_comp, h0, hm]
  rfl

/-- For a finite Galois extension `L / K` of number fields unramified outside `S`, any `n`-torsion
`S`-Brauer class `b ∈ Br_S(K)[n]` that splits over `L` lifts to a relative class
`u ∈ H²(Gal(L/K), L^×)[n]` and a matching `S`-idele class `z ∈ H²(Gal(L/K), 𝕁_{L, S})[n]` whose
image in `H²(Gal(L/K), C_L)` vanishes. -/
theorem exists_relBrInfl_and_sIdeles_of_sBrauerTorsion_split
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (iKL : L →ₐ[K] SeparableClosure K)
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : NumberField.ramifiedSupport K L ⊆ S)
    {n : ℕ} (b : GaloisCohomology.BrauerTorsion.sBrauerTorsion K S n)
    (hsplit : brBaseChange K L b.1 = 0) :
    ∃ (u : groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 2)
      (z : groupCohomology (sIdelesRep (K := K) L S) 2),
      relBrInfl K L iKL u = b.1 ∧
      n • u = 0 ∧
      n • z = 0 ∧
      (groupCohomology.map (MonoidHom.id Gal(L/K))
        (sIdelesToIdeles (K := K) L S) 2).hom z =
        (groupCohomology.map (MonoidHom.id Gal(L/K)) (unitsToIdeles K L) 2).hom u ∧
      (groupCohomology.map (MonoidHom.id Gal(L/K))
        (sIdelesToIdeleClass (K := K) L S) 2).hom z = 0 := by
  obtain ⟨u, hu⟩ := (mem_range_relBrInfl_iff_brBaseChange_eq_zero K L iKL b.1).mpr hsplit
  have hu_tor : n • u = 0 :=
    relBrInfl_injective K L iKL <| by
      rw [map_nsmul, hu, b.2.1, map_zero]
  obtain ⟨z, hz_id⟩ := (forall_finiteInvAt_relBrInfl_eq_zero_iff_exists_sIdeles iKL hS u).mp
    fun v hv ↦ by
      rw [hu]
      exact b.2.2 v hv
  have hz_tor : n • z = 0 :=
    sIdelesToIdeles_groupCohomology_injective hS 2 <| by
      rw [map_nsmul, show (groupCohomology.map (MonoidHom.id Gal(L/K))
        (sIdelesToIdeles (K := K) L S) 2) z =
        (groupCohomology.map (MonoidHom.id Gal(L/K)) (unitsToIdeles K L) 2).hom u from hz_id,
        ← map_nsmul, hu_tor, map_zero, map_zero]
  have hz_cls : (groupCohomology.map (MonoidHom.id Gal(L/K))
      (sIdelesToIdeleClass (K := K) L S) 2).hom z = 0 := by
    rw [sIdelesToIdeleClass_eq_comp, groupCohomology.map_id_comp, ModuleCat.comp_apply]
    change (groupCohomology.map (MonoidHom.id Gal(L/K)) (idelesToIdeleClass K L) 2).hom
      ((groupCohomology.map (MonoidHom.id Gal(L/K))
        (sIdelesToIdeles (K := K) L S) 2).hom z) = 0
    rw [hz_id]
    exact map_id_apply_map_id_apply_eq_zero (unitsToIdeles K L) (idelesToIdeleClass K L)
      (principalIdeleShortComplex K L).zero u
  exact ⟨u, z, hu, hu_tor, hz_tor, hz_id, hz_cls⟩

private theorem exists_layer_classes_of_brBaseChange_eq_zero
    {F E A_U A_S A_I A_C : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E]
    [AddCommGroup A_U] [AddCommGroup A_S] [AddCommGroup A_I] [AddCommGroup A_C]
    (iFE : E →ₐ[F] SeparableClosure F)
    {S_F : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : NumberField.ramifiedSupport F E ⊆ S_F)
    {n : ℕ} {b : Br F}
    (hb_tor : n • b = 0)
    (hb_unram : ∀ v ∉ S_F, finiteInvAt F v b = 0)
    (hbrE0 : brBaseChange F E b = 0)
    (eU : A_U ≃+ groupCohomology (Rep.ofMulDistribMulAction Gal(E/F) Eˣ) 2)
    (eS : A_S ≃+ groupCohomology (sIdelesRep (K := F) E S_F) 2)
    (eI : A_I ≃+ groupCohomology (idelesRep F E) 2)
    (eC : A_C ≃+ groupCohomology (ideleClassRep F E) 2)
    (fSI : A_S →+ A_I) (fUI : A_U →+ A_I) (fSC : A_S →+ A_C)
    (toBrU : A_U → Br F)
    (htoBrU : ∀ y_E, toBrU (eU.symm y_E) = relBrInfl F E iFE y_E)
    (hfSI : ∀ a : A_S, eI (fSI a) =
      (groupCohomology.map (MonoidHom.id Gal(E/F))
        (sIdelesToIdeles (K := F) E S_F) 2).hom (eS a))
    (hfUI : ∀ a : A_U, eI (fUI a) =
      (groupCohomology.map (MonoidHom.id Gal(E/F)) (unitsToIdeles F E) 2).hom (eU a))
    (hfSC : ∀ a : A_S, eC (fSC a) =
      (groupCohomology.map (MonoidHom.id Gal(E/F))
        (sIdelesToIdeleClass (K := F) E S_F) 2).hom (eS a)) :
    ∃ (uU : A_U) (zU : A_S),
      toBrU uU = b ∧ n • zU = 0 ∧ fSI zU = fUI uU ∧ fSC zU = 0 := by
  obtain ⟨y_E, z_E, hy_E, _, hz_E_tor, hz_E_id, hz_E_cls⟩ :=
    exists_relBrInfl_and_sIdeles_of_sBrauerTorsion_split iFE hS ⟨b, hb_tor, hb_unram⟩ hbrE0
  have lhs_eq : eI (fSI (eS.symm z_E)) =
      (groupCohomology.map (MonoidHom.id Gal(E/F)) (unitsToIdeles F E) 2).hom y_E := by
    rw [hfSI, eS.apply_symm_apply, hz_E_id]
  have rhs_eq : eI (fUI (eU.symm y_E)) =
      (groupCohomology.map (MonoidHom.id Gal(E/F)) (unitsToIdeles F E) 2).hom y_E := by
    rw [hfUI, eU.apply_symm_apply]
  refine ⟨eU.symm y_E, eS.symm z_E, (htoBrU y_E).trans hy_E,
    ((map_nsmul eS.symm n z_E).symm.trans (congrArg eS.symm hz_E_tor)).trans (map_zero _),
    eI.injective (lhs_eq.trans rhs_eq.symm), eC.injective ?_⟩
  rw [hfSC, eS.apply_symm_apply, hz_E_cls, map_zero]

private theorem exists_inflated_of_layer_classes
    {G M_W M_S M_I M_C B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M_W] [DistribMulAction G M_W] [TopologicalSpace M_W] [DiscreteTopology M_W]
    [ContinuousSMul G M_W]
    [AddCommGroup M_S] [DistribMulAction G M_S] [TopologicalSpace M_S] [DiscreteTopology M_S]
    [ContinuousSMul G M_S]
    [AddCommGroup M_I] [DistribMulAction G M_I] [TopologicalSpace M_I] [DiscreteTopology M_I]
    [ContinuousSMul G M_I]
    [AddCommGroup M_C] [DistribMulAction G M_C] [TopologicalSpace M_C] [DiscreteTopology M_C]
    [ContinuousSMul G M_C]
    [AddCommGroup B]
    (U : OpenNormalSubgroup G)
    (fSI : M_S →+[G] M_I) (fWI : M_W →+[G] M_I) (fSC : M_S →+[G] M_C)
    (toBr : H2 G M_W →+ B) {n : ℕ} {b : B}
    (hex : ∃ (uU : H2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M_W))
        (zU : H2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M_S)),
      toBr (explicitInfl2 G M_W U.toSubgroup uU) = b ∧
      n • zU = 0 ∧
      explicitCoeff2 (G ⧸ U.toSubgroup) _ (fixedPointsMapEquiv U.toSubgroup fSI)
        continuous_of_discreteTopology zU =
        explicitCoeff2 (G ⧸ U.toSubgroup) _ (fixedPointsMapEquiv U.toSubgroup fWI)
          continuous_of_discreteTopology uU ∧
      explicitCoeff2 (G ⧸ U.toSubgroup) _ (fixedPointsMapEquiv U.toSubgroup fSC)
        continuous_of_discreteTopology zU = 0) :
    ∃ (yW : H2 G M_W) (zW : H2 G M_S),
      toBr yW = b ∧ n • zW = 0 ∧
      explicitCoeff2 G M_S fSI continuous_of_discreteTopology zW =
        explicitCoeff2 G M_W fWI continuous_of_discreteTopology yW ∧
      explicitCoeff2 G M_S fSC continuous_of_discreteTopology zW = 0 := by
  obtain ⟨uU, zU, hbr, htor, hid, hcls⟩ := hex
  refine ⟨explicitInfl2 G M_W U.toSubgroup uU, explicitInfl2 G M_S U.toSubgroup zU, hbr,
    ((map_nsmul (explicitInfl2 G M_S U.toSubgroup) n zU).symm.trans
      (congrArg _ htor)).trans (map_zero _),
    (explicitInfl2_explicitCoeff2_fixedPoints U fSI zU).symm.trans <|
      (congrArg (explicitInfl2 G M_I U.toSubgroup) hid).trans
        (explicitInfl2_explicitCoeff2_fixedPoints U fWI uU),
    (explicitInfl2_explicitCoeff2_fixedPoints U fSC zU).symm.trans <|
      (congrArg (explicitInfl2 G M_C U.toSubgroup) hcls).trans (map_zero _)⟩

private theorem exists_inflated_split_of_isPrimitiveRoot
    (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) (k : ℕ)
    (β : GaloisCohomology.BrauerTorsion.sBrauerTorsion
      (q0FixedField p N W) (q0RamifiedFinset p N hN W) (p ^ k))
    (U : OpenNormalSubgroup W.toSubgroup)
    (hbrE0 : brBaseChange (q0FixedField p N W) (q0TopField p N W U) β.1 = 0) :
    ∃ (yW : H2 W.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)))
      (zW : H2 W.toSubgroup (q0SIdelesAddSubgroup p N)),
      h2WFixedUnitsToBr p N W yW = β.1 ∧
      (p ^ k) • zW = 0 ∧
      explicitCoeff2 W.toSubgroup (q0SIdelesAddSubgroup p N)
        (q0SIdelesInclMap p N W) continuous_of_discreteTopology zW =
        explicitCoeff2 W.toSubgroup
          (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ))
          (q0PrincipalInclMap p N W) continuous_of_discreteTopology yW ∧
      explicitCoeff2 W.toSubgroup (q0SIdelesAddSubgroup p N)
        (q0SIdelesToIdeleClassW p N W) continuous_of_discreteTopology zW = 0 := by
  let _ : AddCommGroup (H2 (W.toSubgroup ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)))) :=
    QuotientAddGroup.Quotient.addCommGroup _
  exact exists_inflated_of_layer_classes U
    (q0SIdelesInclMap p N W) (q0PrincipalInclMap p N W) (q0SIdelesToIdeleClassW p N W)
    (h2WFixedUnitsToBr p N W)
    (exists_layer_classes_of_brBaseChange_eq_zero (q0TopAlgHom p N W U)
      (ramifiedSupport_q0TopField_subset p N hN W U) β.2.1 β.2.2 hbrE0
      (q0UnitsLayerEquivH2 p N W U)
      (q0SIdelesLayerEquivH2 p N hN W U)
      (q0IdeleLayerEquivH2 p N W U)
      (q0IdeleClassLayerEquivH2 p N W U)
      (explicitCoeff2 (W.toSubgroup ⧸ U.toSubgroup) _
        (fixedPointsMapEquiv U.toSubgroup (q0SIdelesInclMap p N W))
        continuous_of_discreteTopology)
      (explicitCoeff2 (W.toSubgroup ⧸ U.toSubgroup) _
        (fixedPointsMapEquiv U.toSubgroup (q0PrincipalInclMap p N W))
        continuous_of_discreteTopology)
      (explicitCoeff2 (W.toSubgroup ⧸ U.toSubgroup) _
        (fixedPointsMapEquiv U.toSubgroup (q0SIdelesToIdeleClassW p N W))
        continuous_of_discreteTopology)
      (fun uU ↦ h2WFixedUnitsToBr p N W
        (explicitInfl2 W.toSubgroup
          (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) U.toSubgroup uU))
      (h2WFixedUnitsToBr_infl_eq_relBrInfl p N W U)
      (q0SIdelesIncl_layer_eq p N hN W U)
      (q0PrincipalIncl_layer_eq p N W U)
      (q0SIdelesToIdeleClassW_layer_eq p N hN W U))

private theorem exists_inflated_split_of_sBrauerTorsion
    (p N : ℕ) [hp : Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) (k : ℕ)
    (β : GaloisCohomology.BrauerTorsion.sBrauerTorsion
      (q0FixedField p N W) (q0RamifiedFinset p N hN W) (p ^ k)) :
    ∃ (yW : H2 W.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)))
      (zW : H2 W.toSubgroup (q0SIdelesAddSubgroup p N)),
      h2WFixedUnitsToBr p N W yW = β.1 ∧
      (p ^ k) • zW = 0 ∧
      explicitCoeff2 W.toSubgroup (q0SIdelesAddSubgroup p N)
        (q0SIdelesInclMap p N W) continuous_of_discreteTopology zW =
        explicitCoeff2 W.toSubgroup
          (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ))
          (q0PrincipalInclMap p N W) continuous_of_discreteTopology yW ∧
      explicitCoeff2 W.toSubgroup (q0SIdelesAddSubgroup p N)
        (q0SIdelesToIdeleClassW p N W) continuous_of_discreteTopology zW = 0 := by
  let hexr :=
    exists_cyclotomic_level_brBaseChange_eq_zero (q0FixedField p N W) p k hp.out β.1 β.2.1
  let hexU := exists_openNormalSubgroup_le_isPrimitiveRoot p N W ⊤ hexr.choose
  exact exists_inflated_split_of_isPrimitiveRoot p N hN W k β hexU.choose
    (hexr.choose_spec hexU.choose_spec.2.choose_spec)

private theorem exists_torsion_eq_of_inflated_split
    {G M_U M_W M_S M_I M_Q M_C M_C' B : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup M_U] [DistribMulAction G M_U] [TopologicalSpace M_U] [DiscreteTopology M_U]
    [ContinuousSMul G M_U]
    [AddCommGroup M_W] [DistribMulAction G M_W] [TopologicalSpace M_W] [DiscreteTopology M_W]
    [ContinuousSMul G M_W]
    [AddCommGroup M_S] [DistribMulAction G M_S] [TopologicalSpace M_S] [DiscreteTopology M_S]
    [ContinuousSMul G M_S]
    [AddCommGroup M_I] [DistribMulAction G M_I] [TopologicalSpace M_I] [DiscreteTopology M_I]
    [ContinuousSMul G M_I]
    [AddCommGroup M_Q] [DistribMulAction G M_Q] [TopologicalSpace M_Q] [DiscreteTopology M_Q]
    [ContinuousSMul G M_Q]
    [AddCommGroup M_C] [DistribMulAction G M_C] [TopologicalSpace M_C] [DiscreteTopology M_C]
    [ContinuousSMul G M_C]
    [AddCommGroup M_C'] [DistribMulAction G M_C'] [TopologicalSpace M_C'] [DiscreteTopology M_C']
    [ContinuousSMul G M_C']
    [Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ G M_C))]
    [AddCommGroup B]
    {p k : ℕ} (hp : p.Prime)
    (S₁ : DiscreteShortExact G M_U M_S M_Q)
    (S₂ : DiscreteShortExact G M_Q M_C M_C')
    (hcop : ∀ q : M_C', ∃ m : ℕ, m.Coprime p ∧ m • q = 0)
    (fUS : M_U →+[G] M_S) (hfUS : ∀ u, fUS u = S₁.incl u)
    (fSC : M_S →+[G] M_C) (hfSC : ∀ s, fSC s = S₂.incl (S₁.proj s))
    (fUW : M_U →+[G] M_W) (fWI : M_W →+[G] M_I) (fSI : M_S →+[G] M_I)
    (hcomm : fWI.comp fUW = fSI.comp fUS)
    (toBrW : H2 G M_W →+ B) (toBrU : H2 G M_U →+ B)
    (htoBrU : ∀ x, toBrU x =
      toBrW (explicitCoeff2 G M_U fUW continuous_of_discreteTopology x))
    (hprin0 : ∀ y, explicitCoeff2 G M_W fWI continuous_of_discreteTopology y = 0 →
      toBrW y = 0)
    {b : B}
    (hex : ∃ (yW : H2 G M_W) (zW : H2 G M_S),
      toBrW yW = b ∧ (p ^ k) • zW = 0 ∧
      explicitCoeff2 G M_S fSI continuous_of_discreteTopology zW =
        explicitCoeff2 G M_W fWI continuous_of_discreteTopology yW ∧
      explicitCoeff2 G M_S fSC continuous_of_discreteTopology zW = 0) :
    ∃ x : H2 G M_U, (p ^ k) • x = 0 ∧ toBrU x = b := by
  obtain ⟨yW, zW, hyW_br, hzW_tor, hzW_id, hzW_cls⟩ := hex
  obtain ⟨x, hx_tor, hx_map⟩ :=
    exists_torsionBy_lift_of_two_shortExact hp S₁ S₂ hcop fUS hfUS fSC hfSC zW hzW_tor hzW_cls
  have hprin_eq : explicitCoeff2 G M_W fWI continuous_of_discreteTopology
      (explicitCoeff2 G M_U fUW continuous_of_discreteTopology x) =
      explicitCoeff2 G M_W fWI continuous_of_discreteTopology yW :=
    (explicitCoeff2_comp_apply fUW fWI x).trans <|
      (congrArg (fun f ↦ explicitCoeff2 G M_U f continuous_of_discreteTopology x) hcomm).trans <|
        (explicitCoeff2_comp_apply fUS fSI x).symm.trans <|
          (congrArg (explicitCoeff2 G M_S fSI continuous_of_discreteTopology) hx_map).trans hzW_id
  have hdiff0 : toBrW (explicitCoeff2 G M_U fUW continuous_of_discreteTopology x - yW) = 0 :=
    hprin0 _ ((map_sub (explicitCoeff2 G M_W fWI continuous_of_discreteTopology) _ yW).trans
      (sub_eq_zero.mpr hprin_eq))
  have hx_br : toBrW (explicitCoeff2 G M_U fUW continuous_of_discreteTopology x) = toBrW yW :=
    sub_eq_zero.mp ((map_sub toBrW _ yW).symm.trans hdiff0)
  exact ⟨x, hx_tor, (htoBrU x).trans (hx_br.trans hyW_br)⟩

private theorem exists_h2Q0SUnits_torsion_eq_of_sBrauerTorsion
    (p N : ℕ) [hp : Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) (k : ℕ)
    (β : GaloisCohomology.BrauerTorsion.sBrauerTorsion
      (q0FixedField p N W) (q0RamifiedFinset p N hN W) (p ^ k)) :
    ∃ x : H2 W.toSubgroup (q0SUnitsAddSubgroup p N),
      (p ^ k) • x = 0 ∧ h2Q0SUnitsToBr p N W x = β.1 := by
  have _ : CompactSpace W.toSubgroup := compactSpace_openSubgroup W
  have _ : Subsingleton (continuousCohomology 1
      (ofDiscreteModule ℤ W.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ)))) :=
    subsingleton_h1_q0IdeleClass p N W
  exact exists_torsion_eq_of_inflated_split hp.out
    ((q0SIdeleShortExact p N).restrict W.toSubgroup)
    ((q0ClassQuotShortExact p N).restrict W.toSubgroup)
    (exists_coprime_nsmul_q0ClassQuot_eq_zero p N)
    (q0SIdeleInclMap p N W)
    (fun _ ↦ by
      rw [DiscreteShortExact.restrict_incl]
      rfl)
    (q0SIdelesToIdeleClassW p N W)
    (fun _ ↦ by
      rw [DiscreteShortExact.restrict_incl, DiscreteShortExact.restrict_proj]
      rfl)
    (q0SUnitsInclMap p N W) (q0PrincipalInclMap p N W) (q0SIdelesInclMap p N W)
    (q0Principal_comp_q0SUnits p N W)
    (h2WFixedUnitsToBr p N W) (h2Q0SUnitsToBr p N W)
    (h2Q0SUnitsToBr_apply p N W)
    (fun _ hy ↦ h2WFixedUnitsToBr_eq_zero_of_principal_eq_zero p N W hy)
    (exists_inflated_split_of_sBrauerTorsion p N hN W k β)

private theorem h2Q0SUnitsToBr_eq_zero_of_torsion (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    {k : ℕ} {x : H2 W.toSubgroup (q0SUnitsAddSubgroup p N)}
    (hx_tor : (p ^ k) • x = 0) (hx0 : h2Q0SUnitsToBr p N W x = 0) :
    x = 0 := by
  have _ : CompactSpace W.toSubgroup := compactSpace_openSubgroup W
  have _ : Subsingleton (continuousCohomology 1
      (ofDiscreteModule ℤ W.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ)))) :=
    subsingleton_h1_q0IdeleClass p N W
  have hu0 : explicitCoeff2 W.toSubgroup _ (q0SUnitsInclMap p N W)
      continuous_of_discreteTopology x = 0 :=
    (injective_iff_map_eq_zero _).mp (h2WFixedUnitsToBr_injective p N W) _
      ((h2Q0SUnitsToBr_apply p N W x).symm.trans hx0)
  have hid0 : explicitCoeff2 W.toSubgroup _ (q0SIdelesInclMap p N W)
      continuous_of_discreteTopology
      (explicitCoeff2 W.toSubgroup _ (q0SIdeleInclMap p N W)
        continuous_of_discreteTopology x) = 0 := by
    rw [explicitCoeff2_comp_apply]
    exact (congrArg (fun f ↦ explicitCoeff2 W.toSubgroup _ f continuous_of_discreteTopology x)
      (q0Principal_comp_q0SUnits p N W).symm).trans ((explicitCoeff2_comp_apply
        (q0SUnitsInclMap p N W) (q0PrincipalInclMap p N W) x).symm.trans
        ((congrArg (explicitCoeff2 W.toSubgroup _ (q0PrincipalInclMap p N W)
          continuous_of_discreteTopology) hu0).trans (map_zero _)))
  have hs0 : explicitCoeff2 W.toSubgroup _ (q0SIdeleInclMap p N W)
      continuous_of_discreteTopology x = 0 :=
    (injective_iff_map_eq_zero _).mp (q0SIdelesIncl_h2_injective p N hN W) _ hid0
  exact torsionBy_incl_injective_of_two_shortExact
    ((q0SIdeleShortExact p N).restrict W.toSubgroup)
    ((q0ClassQuotShortExact p N).restrict W.toSubgroup)
    (exists_coprime_nsmul_q0ClassQuot_eq_zero p N)
    (q0SIdeleInclMap p N W) (by
      intro _
      rw [DiscreteShortExact.restrict_incl]
      rfl)
    hx_tor hs0

private def h2Q0SUnitsTorsionToSBrauerHom (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) (k : ℕ) :
    AddSubgroup.torsionBy (H2 W.toSubgroup (q0SUnitsAddSubgroup p N)) (p ^ k) →+
      GaloisCohomology.BrauerTorsion.sBrauerTorsion
        (q0FixedField p N W) (q0RamifiedFinset p N hN W) (p ^ k) where
  toFun x := ⟨h2Q0SUnitsToBr p N W x.1,
    by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero],
    fun _ hv ↦ finiteInvAt_h2Q0SUnitsToBr_eq_zero_outside p N hN W x.1 hv⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.1 b.1)

private theorem coe_h2Q0SUnitsTorsionToSBrauerHom_apply (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) (k : ℕ)
    (x : AddSubgroup.torsionBy (H2 W.toSubgroup (q0SUnitsAddSubgroup p N)) (p ^ k)) :
    (h2Q0SUnitsTorsionToSBrauerHom p N hN W k x : Br (q0FixedField p N W)) =
      h2Q0SUnitsToBr p N W x.1 :=
  (rfl)

private theorem bijective_torsionByToAddSubgroup {A B : Type}
    [AddCommGroup A] [AddCommGroup B] (n : ℕ) (f : A →+ B)
    (C : AddSubgroup B) (Φ : AddSubgroup.torsionBy A n →+ C)
    (hΦ : ∀ x : AddSubgroup.torsionBy A n, (Φ x : B) = f x.1)
    (hinj : ∀ x : A, n • x = 0 → f x = 0 → x = 0)
    (hsurj : ∀ c : C, ∃ x : A, n • x = 0 ∧ f x = c.1) :
    Function.Bijective Φ := by
  refine ⟨?_, fun c ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    have hx0 : f x.1 = 0 := by
      have h1 := congrArg Subtype.val hx
      rwa [hΦ] at h1
    exact hinj x.1 (AddSubgroup.torsionBy.nsmul_iff.mp x.2) hx0
  · obtain ⟨x, hxn, hfx⟩ := hsurj c
    let xt : AddSubgroup.torsionBy A n := ⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr hxn⟩
    exact ⟨xt, Subtype.ext ((hΦ xt).trans hfx)⟩

/-- Canonical additive isomorphism between `(H²(W, Q0SUnits))[p^k]` and
`sBrauerTorsion (q0FixedField p N W) (q0RamifiedFinset p N hN W) (p ^ k)`. -/
def h2Q0SUnitsTorsionEquivSBrauer (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) (k : ℕ) :
    AddSubgroup.torsionBy (H2 W.toSubgroup (q0SUnitsAddSubgroup p N)) (p ^ k) ≃+
      GaloisCohomology.BrauerTorsion.sBrauerTorsion
        (q0FixedField p N W) (q0RamifiedFinset p N hN W) (p ^ k) :=
  AddEquiv.ofBijective (h2Q0SUnitsTorsionToSBrauerHom p N hN W k)
    (let _ : AddCommGroup (H2 W.toSubgroup (q0SUnitsAddSubgroup p N)) :=
      QuotientAddGroup.Quotient.addCommGroup _
    bijective_torsionByToAddSubgroup (p ^ k) (h2Q0SUnitsToBr p N W)
      (GaloisCohomology.BrauerTorsion.sBrauerTorsion
        (q0FixedField p N W) (q0RamifiedFinset p N hN W) (p ^ k))
      (h2Q0SUnitsTorsionToSBrauerHom p N hN W k)
      (coe_h2Q0SUnitsTorsionToSBrauerHom_apply p N hN W k)
      (fun _ htor h0 ↦ h2Q0SUnitsToBr_eq_zero_of_torsion p N hN W htor h0)
      (exists_h2Q0SUnits_torsion_eq_of_sBrauerTorsion p N hN W k))

/-- Underlying Brauer class of `h2Q0SUnitsTorsionEquivSBrauer`. -/
@[simp]
theorem coe_h2Q0SUnitsTorsionEquivSBrauer_apply (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) (k : ℕ)
    (x : AddSubgroup.torsionBy (H2 W.toSubgroup (q0SUnitsAddSubgroup p N)) (p ^ k)) :
    (h2Q0SUnitsTorsionEquivSBrauer p N hN W k x : Br (q0FixedField p N W)) =
      h2Q0SUnitsToBr p N W x.1 := by
  rfl

end BrauerBridge

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
