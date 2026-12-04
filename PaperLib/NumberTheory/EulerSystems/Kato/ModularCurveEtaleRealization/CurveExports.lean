/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.AdicCyclotomicParity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ChebotarevFrobeniusRigidity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.Defs
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveCover
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveReduction
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.NebentypusGaloisLift

import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass

/-!
# Canonical Modular Curve and Newform Character Namespace Exports

Re-exports the canonical modular-curve affine coordinate ring, Tate normal form moduli cover,
newform character, and Chebotarev Frobenius rigidity APIs from
`PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.*` into
`PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization`, together with two
compatibility lemmas (`y1JInvariant_eq_j` and
`exists_hom_yOne_and_eval_of_tateNormalFormExactOrder`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti.AlgebraicGeometry

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

universe u

export PaperLib.GaloisRepresentation.ModularNewform (
  residuePrime prime_residuePrime under_asIdeal_eq_span_residuePrime liesOver_span_residuePrime
  natCast_mem_asIdeal_iff_dvd residuePrime_natCast_mem_asIdeal prime_natCast_notMem_asIdeal_iff_ne
  padicToAdicCompletion continuous_padicToAdicCompletion padicIntToAdicCompletion
  continuous_padicIntToAdicCompletion adicCyclotomicChar coe_adicCyclotomicChar_apply
  newformCharUnitsHom coe_newformCharUnitsHom_apply galoisNebentypusChar
  coe_galoisNebentypusChar_apply newformDetChar coe_newformDetChar_apply goodArithFrobSet
  mem_goodArithFrobSet_of_isArithFrobAt intLatticePushforward continuous_intLatticePushforward
  ker_intLatticePushforward_eq trace_intLatticePushforward det_intLatticePushforward
)

export PaperLib.GaloisRepresentation.ModularNewform.ChebotarevFrobeniusRigidity (
  dense_goodArithFrobSet trace_eq_of_eqOn_goodArithFrobSet
  det_eq_and_isTotallyOdd_of_goodArithFrobSet chebotarev_det_and_oddness_of_goodArithFrob
)

export PaperLib.GaloisRepresentation.ModularNewform.NebentypusGaloisLift (
  isOpen_ker_galoisNebentypusChar continuous_comp_galoisNebentypusChar
  galoisNebentypusChar_archimedeanConj galoisNebentypusChar_inertia_le_ker
  galoisNebentypusChar_isArithFrobAt galoisNebentypusChar_openKer_parity_frobenius
)

export PaperLib.GaloisRepresentation.ModularNewform.AdicCyclotomicParity (
  continuous_adicCyclotomicChar_val adicCyclotomicChar_archimedeanConj
  adicCyclotomicChar_inertia_le_ker adicCyclotomicChar_isArithFrobAt
  adicCyclotomicChar_continuous_odd_frobenius
)

export PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction (
  ResidueFieldAt LocalRingAt natCast_mem_prime_iff_dvd charP_residueFieldAt
  natCast_ne_zero_in_residueFieldAt isMaximal_of_liesOver_prime fieldResidueFieldAt
  isAlgClosed_residueFieldAt localRingAtToAlgClosure injective_localRingAtToAlgClosure Y1CoordRing
  Y1FunctionField residueField_natCast_ne_zero_of_isUnit isAffine_yOne_of_isUnit
  smooth_yOne_of_isUnit smooth_and_isAffine_yOne_over_away smooth_y1CoordRing_of_isUnit
  flat_y1CoordRing_of_isUnit pushBaseObj pushBaseHom hom_yOne_Unique exists_hom_yOne_of_point
  yOnePushHom pointsPullback_yOnePushHom yOneBaseMap yOnePushHom_base yOneBaseMap_structureMap
  yOneBaseMap_id yOneBaseMap_comp isPullback_yOneBaseMap y1CoordRingMap y1CoordRingMap_apply
  y1CoordRingMap_algebraMap y1CoordRingMap_id y1CoordRingMap_comp y1CoordRingBaseChangeEquiv
  y1CoordRingBaseChangeEquiv_tmul y1CoordRingQuotientEquiv y1CoordRingQuotientEquiv_mk
)

export PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover (
  yOneClassifyingPair yOneClassifyingPair_spec yOneToUniversalTateBase y1ToUniversalTateRingHom
  y1CoordA y1CoordB y1JInvariant y1JInvariant_eq_curve_j y1JInvariant_eq_map_universalTate_j
  isUnit_tateNormalForm_y1Coord_Δ y1JInvariant_eq_tateNormalForm_j isUnit_y1CoordB
  y1CoordRingMap_comp_y1ToUniversalTateRingHom y1CoordRingMap_y1CoordA y1CoordRingMap_y1CoordB
  y1CoordRingMap_y1JInvariant adjoin_range_y1ToUniversalTateRingHom y1CoordRing_algHom_ext
  isOfNaiveExactOrder_tateNormalForm_zero_iff appTop_y1Coord_of_hom_tateNormalForm
  existsUnique_y1CoordRing_algHom_of_tateNormalFormExactOrder
  eval_y1Coord_mem_tateNormalFormExactOrder y1CoordRingAlgHomEquivTateNormalForm y1ComplexPoint
  y1ComplexPoint_y1CoordA y1ComplexPoint_y1CoordB eq_zero_of_forall_y1ComplexPoint_eq_zero
  mdifferentiable_y1ComplexPoint isDomain_y1CoordRing_complex
  isDomain_y1CoordRing_of_ringHom_complex isDomain_y1CoordRing_algClosure isDomain_y1CoordRing_rat
)

/-- Compatibility alias for `y1JInvariant_eq_curve_j`. -/
theorem y1JInvariant_eq_j (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    y1JInvariant R L = EllipticCurveGeom.j (EllObj.yOne (Spec (.of R)) L).curve :=
  y1JInvariant_eq_curve_j R L

/-- For any field `K` and Tate normal form `(a, b)` of exact order `L ≥ 4`, constructs the
classifying morphism `X ⟶ EllObj.yOne (Spec K) L` pulling `yOnePoint` back to `(0, 0)` and
evaluating `(y1CoordA, y1CoordB)` to `(a, b)`. -/
theorem exists_hom_yOne_and_eval_of_tateNormalFormExactOrder (K : Type u) [Field K]
    [DecidableEq K] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) {a b : K} (hb : b ≠ 0)
    [(WeierstrassCurve.tateNormalForm a b).IsElliptic]
    (hord : addOrderOf (TauCeti.PointedWeierstrassCurve.tateNormalForm a hb).point = L) :
    let W := WeierstrassCurve.tateNormalForm a b
    let X : EllObj (Spec (.of K)) :=
      { base := Spec (.of K), structureMap := 𝟙 _, curve := W.toEllipticCurveGeom }
    let h0 := WeierstrassCurve.equation_tateNormalForm_zero a b
    let sec : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk X.curve.structureMap :=
      Over.homMk (W.projModelAffinePoint h0 ≫ W.toEllipticCurveGeomIso.inv) (by
        simp [X, ← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver])
    ∃ k : X ⟶ EllObj.yOne (Spec (.of K)) L,
      EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
        (EllObj.yOnePoint (B := Spec (.of K)) (N := L)) = sec ∧
      ((Scheme.ΓSpecIso (.of K)).hom.hom).comp (k.base.appTop).hom (y1CoordA K L h4) = a ∧
      ((Scheme.ΓSpecIso (.of K)).hom.hom).comp (k.base.appTop).hom (y1CoordB K L h4) = b := by
  intro W X h0 P
  have hEll : W.IsElliptic := inferInstance
  let X' : EllObj (Spec (.of K)) :=
    { base := Spec (.of K)
      structureMap := Spec.map (CommRingCat.ofHom (algebraMap K K))
      curve := W.toEllipticCurveGeom }
  have hnaive : X'.curve.IsOfNaiveExactOrder P L :=
    (isOfNaiveExactOrder_tateNormalForm_zero_iff L h4 hb).mpr hord
  obtain ⟨k', hk'⟩ := exists_hom_yOne_of_point h4 (X := X') hnaive
  have hAB := appTop_y1Coord_of_hom_tateNormalForm (R := K) (A := K) (hEll := hEll) L h4 k' hk'
  let k : X ⟶ EllObj.yOne (Spec (.of K)) L :=
    { base := k'.base
      base_structureMap := by
        simpa [X, X', show algebraMap K K = RingHom.id K from rfl] using k'.base_structureMap
      total := k'.total
      isPullback := k'.isPullback
      zero_total := k'.zero_total }
  exact ⟨k, hk', hAB.1, hAB.2⟩

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
