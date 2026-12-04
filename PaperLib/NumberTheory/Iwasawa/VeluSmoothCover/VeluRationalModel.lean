/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.VeluQuotientMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Eval
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Neg
import TauCeti.FieldTheory.FunctionField.AffineModel.SInteger

/-!
# Generic-Fiber Rational Presentation of Velu $p$-Isogenies

For any elliptic curve `W` over a field `F`, any finite subgroup `Φ ≤ W(F)` of prime order `p`
(including `p = 2`), and any change of variables `V` with `V • (veluCurve W Φ) = W₂`, this module
constructs the explicit denominator polynomial

`F_Φ(X) = u² ∏_{Q ∈ Φ \ {0}} (X - x(Q))`

and numerator polynomials `N_x, N_{y,1}, N_{y,0} ∈ F[X]` with `N_x` monic of degree `p` and
`deg N_{y,1}, deg N_{y,0} < 2 p`, satisfying
`F_Φ(x) · x₂ = N_x(x)` and `F_Φ(x)² · y₂ = N_{y,1}(x) · y + N_{y,0}(x)` in `F(W)`, together with
exact pointwise evaluation at every affine point outside `Φ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Polynomial TauCeti WeierstrassCurve WeierstrassCurve.Affine
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

open scoped BigOperators WithZero

namespace PaperLib.NumberTheory.Iwasawa.VeluSmoothCover

section GenericFiberPresentation

/-- Canonical denominator polynomial `u² ∏_{Q ∈ Φ \ {0}} (X - x(Q))` for the Velu quotient by a
finite subgroup `Φ` followed by a change of variables `V`. -/
@[expose]
noncomputable def veluDenomPoly {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point) [Finite Φ] (V : VariableChange F) : F[X] :=
  let _ : Fintype Φ := Fintype.ofFinite Φ
  Polynomial.C ((V.u : F) ^ 2) *
    ∏ Q : {Q : Φ // Q.1 ≠ 0}, (Polynomial.X - Polynomial.C Q.1.1.xCoord)

/-- Definitional expansion of `veluDenomPoly` as a scaled product of linear factors over the
nonzero points of `Φ`. -/
theorem veluDenomPoly_def {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point) [Finite Φ] (V : VariableChange F) :
    let _ : Fintype Φ := Fintype.ofFinite Φ
    veluDenomPoly W Φ V = Polynomial.C ((V.u : F) ^ 2) *
      ∏ Q : {Q : Φ // Q.1 ≠ 0}, (Polynomial.X - Polynomial.C Q.1.1.xCoord) := rfl

theorem veluDenomPoly_natDegree {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point) [Finite Φ]
    (V : VariableChange F) :
    (veluDenomPoly W Φ V).natDegree = Nat.card Φ - 1 := by
  classical
  let _ : Fintype Φ := Fintype.ofFinite Φ
  let P_Φ : F[X] := ∏ Q : {Q : Φ // Q.1 ≠ 0}, (Polynomial.X - Polynomial.C Q.1.1.xCoord)
  have hP_deg : P_Φ.natDegree = Fintype.card {Q : Φ // Q.1 ≠ 0} := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have heq_sub : {Q : Φ // Q.1 ≠ 0} ≃ {Q : Φ // Q ≠ (0 : Φ)} :=
    Equiv.subtypeEquivRight fun Q ↦
      ⟨fun h h0 ↦ h (congrArg Subtype.val h0), fun h h0 ↦ h (Subtype.ext h0)⟩
  have hcard : Fintype.card {Q : Φ // Q.1 ≠ 0} = Nat.card Φ - 1 := by
    rw [Fintype.card_congr heq_sub, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq (0 : Φ), Nat.card_eq_fintype_card]
  have hu2 : ((V.u : F) ^ 2) ≠ 0 := pow_ne_zero 2 V.u.ne_zero
  change (Polynomial.C ((V.u : F) ^ 2) * P_Φ).natDegree = _
  rw [Polynomial.natDegree_C_mul hu2, hP_deg, hcard]

theorem veluDenomPoly_leadingCoeff {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point) [Finite Φ]
    (V : VariableChange F) :
    (veluDenomPoly W Φ V).leadingCoeff = (V.u : F) ^ 2 := by
  classical
  let _ : Fintype Φ := Fintype.ofFinite Φ
  let P_Φ : F[X] := ∏ Q : {Q : Φ // Q.1 ≠ 0}, (Polynomial.X - Polynomial.C Q.1.1.xCoord)
  have hP_mon : P_Φ.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  change (Polynomial.C ((V.u : F) ^ 2) * P_Φ).leadingCoeff = _
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hP_mon.leadingCoeff, mul_one]

theorem veluDenomPoly_ne_zero {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point) [Finite Φ]
    (V : VariableChange F) :
    veluDenomPoly W Φ V ≠ 0 := fun h0 ↦
  pow_ne_zero 2 V.u.ne_zero <| by
    rw [← veluDenomPoly_leadingCoeff W Φ V, h0, Polynomial.leadingCoeff_zero]

private theorem two_le_ord_veluDenomPoly_at_kernel {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] (Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point)
    [Finite Φ] (V : VariableChange F) (Q : Φ) (hQ0 : Q.1 ≠ 0) :
    (2 : ℤ) ≤ (WeierstrassCurve.Affine.translation W.toAffine Q.1 • Place.infinity W.toAffine).ord
      (Polynomial.aeval (genericX W.toAffine) (veluDenomPoly W Φ V)) := by
  classical
  let _ : Fintype Φ := Fintype.ofFinite Φ
  let eSelf := Point.equivBaseChangeSelf W.toAffine
  let Q₀ : W.toAffine.Point := eSelf.symm Q.1
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦ hQ0 (by
    have := congrArg eSelf h0; simpa [Q₀] using this)
  have hnegQ₀_ne : -Q₀ ≠ 0 := neg_ne_zero.mpr hQ₀_ne
  obtain ⟨x₀, y₀, hns, hnegQ_eq⟩ := Point.exists_eq_some_of_ne_zero hnegQ₀_ne
  have hQ₀_x : Q.1.xCoord = x₀ := by
    have h1 : Q.1.xCoord = Q₀.xCoord := by
      have : Q.1 = eSelf Q₀ := (eSelf.apply_symm_apply Q.1).symm
      rw [this, Point.xCoord_equivBaseChangeSelf]
    rw [h1, ← Point.xCoord_neg, hnegQ_eq, Point.xCoord_some]
  have hv_eq : WeierstrassCurve.Affine.translation W.toAffine Q.1 • Place.infinity W.toAffine =
      (pointEquivDegreeOnePlace W.toAffine (-Q₀)).1 := by
    have hQ1 : Q.1 = eSelf Q₀ := (eSelf.apply_symm_apply Q.1).symm
    rw [hQ1, ← coe_pointEquivDegreeOnePlace_zero W.toAffine, ← Point.zero_def,
      translation_smul_pointEquivDegreeOnePlace, zero_sub]
  set pl := WeierstrassCurve.Affine.translation W.toAffine Q.1 • Place.infinity W.toAffine
  have hpl_prime : pl = Place.ofPrime F W.toAffine.FunctionField
      (CoordinateRing.pointPlace hns.left) := by
    rw [hv_eq, hnegQ_eq, coe_pointEquivDegreeOnePlace_some]
  have hpl_ne_inf : pl ≠ Place.infinity W.toAffine := by
    rw [hpl_prime]
    exact (Place.infinity_ne_ofPrime _).symm
  have hord_nonneg_of_le_one : ∀ {z : W.toAffine.FunctionField}, z ≠ 0 → pl.valuation z ≤ 1 →
      0 ≤ pl.ord z := fun {z} hz hle ↦ by
    rw [pl.valuation_eq_exp_neg_ord hz, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
    omega
  have hord_pos_of_lt_one : ∀ {z : W.toAffine.FunctionField}, z ≠ 0 → pl.valuation z < 1 →
      1 ≤ pl.ord z := fun {z} hz hlt ↦ by
    rw [pl.valuation_eq_exp_neg_ord hz, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
    omega
  have hfactor_nonneg : ∀ R : {R : Φ // R.1 ≠ 0},
      0 ≤ pl.ord (genericX W.toAffine - algebraMap F W.toAffine.FunctionField R.1.1.xCoord) := by
    intro R
    have hne : genericX W.toAffine - algebraMap F W.toAffine.FunctionField R.1.1.xCoord ≠ 0 :=
      sub_ne_zero.mpr (genericX_ne_algebraMap W.toAffine R.1.1.xCoord)
    refine hord_nonneg_of_le_one hne (pl.valuation.map_sub_le ?_
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _))
    rw [genericX_eq_algebraMap, IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing]
    exact Place.valuation_algebraMap_le_one_of_ne_infinity hpl_ne_inf _
  have hXsub_pos : (1 : ℤ) ≤ pl.ord (genericX W.toAffine -
      algebraMap F W.toAffine.FunctionField x₀) := by
    have hne : genericX W.toAffine - algebraMap F W.toAffine.FunctionField x₀ ≠ 0 :=
      sub_ne_zero.mpr (genericX_ne_algebraMap W.toAffine x₀)
    have hmem : CoordinateRing.mk W.toAffine (Polynomial.C (Polynomial.X - Polynomial.C x₀)) ∈
        (CoordinateRing.pointPlace hns.left).asIdeal := by
      rw [CoordinateRing.pointPlace_asIdeal, CoordinateRing.mk_mem_XYIdeal_iff hns.left]
      simp
    have hlt : pl.valuation (genericX W.toAffine -
        algebraMap F W.toAffine.FunctionField x₀) < 1 := by
      rw [hpl_prime, Place.valuation_ofPrime]
      have hval : genericX W.toAffine - algebraMap F W.toAffine.FunctionField x₀ =
          algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            (CoordinateRing.mk W.toAffine (Polynomial.C (Polynomial.X - Polynomial.C x₀))) := by
        rw [CoordinateRing.mk_C_eq_algebraMap, ← IsScalarTower.algebraMap_apply F[X]
          W.toAffine.CoordinateRing W.toAffine.FunctionField, map_sub,
          ← genericX_eq_algebraMap, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField]
      rw [hval]
      exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mpr hmem
    exact hord_pos_of_lt_one hne hlt
  have hprod_ord : pl.ord (Polynomial.aeval (genericX W.toAffine) (veluDenomPoly W Φ V)) =
      ∑ R : {R : Φ // R.1 ≠ 0},
        pl.ord (genericX W.toAffine - algebraMap F W.toAffine.FunctionField R.1.1.xCoord) := by
    dsimp only [veluDenomPoly]
    rw [map_mul, Polynomial.aeval_C, map_prod]
    have hu_nz : algebraMap F W.toAffine.FunctionField ((V.u : F) ^ 2) ≠ 0 :=
      (_root_.map_ne_zero _).mpr (pow_ne_zero 2 V.u.ne_zero)
    have hprod_nz : (∏ R : {R : Φ // R.1 ≠ 0},
        Polynomial.aeval (genericX W.toAffine) (Polynomial.X - Polynomial.C R.1.1.xCoord)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun R _ ↦ by
        simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        exact sub_ne_zero.mpr (genericX_ne_algebraMap W.toAffine _)
    have hord_u : pl.ord (algebraMap F W.toAffine.FunctionField ((V.u : F) ^ 2)) = 0 := by
      rw [pl.ord_eq_iff_valuation_eq_exp_neg hu_nz, neg_zero, WithZero.exp_zero]
      have h1 : pl.valuation (algebraMap F W.toAffine.FunctionField ((V.u : F) ^ 2)) ≤ 1 :=
        Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _
      have h2 : pl.valuation (algebraMap F W.toAffine.FunctionField (((V.u : F) ^ 2)⁻¹)) ≤ 1 :=
        Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _
      have h3 : pl.valuation (algebraMap F W.toAffine.FunctionField ((V.u : F) ^ 2)) *
          pl.valuation (algebraMap F W.toAffine.FunctionField (((V.u : F) ^ 2)⁻¹)) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 V.u.ne_zero), map_one, map_one]
      refine le_antisymm h1 ?_
      calc (1 : ℤᵐ⁰)
          = pl.valuation (algebraMap F W.toAffine.FunctionField ((V.u : F) ^ 2)) *
              pl.valuation (algebraMap F W.toAffine.FunctionField (((V.u : F) ^ 2)⁻¹)) := h3.symm
        _ ≤ pl.valuation (algebraMap F W.toAffine.FunctionField ((V.u : F) ^ 2)) * 1 :=
              mul_le_mul' le_rfl h2
        _ = pl.valuation (algebraMap F W.toAffine.FunctionField ((V.u : F) ^ 2)) := mul_one _
    rw [pl.ord_mul hu_nz hprod_nz, hord_u, zero_add, pl.ord_prod]
    · refine Finset.sum_congr rfl fun R _ ↦ ?_
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    · intro R _
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      exact sub_ne_zero.mpr (genericX_ne_algebraMap W.toAffine _)
  rw [hprod_ord]
  by_cases hneg : -Q = Q
  · have h2y : 2 * y₀ + W.a₁ * x₀ + W.a₃ = 0 := by
      have hneg_pt : -(-Q₀) = -Q₀ := by
        apply eSelf.injective
        have h1 : (-Q).1 = -Q.1 := rfl
        have h2 : Q.1 = -Q.1 := by rw [← h1, hneg]
        simpa [Q₀] using h2
      rw [hnegQ_eq] at hneg_pt
      have hy_eq : W.toAffine.negY x₀ y₀ = y₀ := by
        simpa [Point.neg_some] using hneg_pt
      rw [WeierstrassCurve.Affine.negY] at hy_eq
      linear_combination -hy_eq
    have hXsub_ge2 : (2 : ℤ) ≤ pl.ord (genericX W.toAffine -
        algebraMap F W.toAffine.FunctionField x₀) := by
      let dx : W.toAffine.FunctionField := genericX W.toAffine -
        algebraMap F W.toAffine.FunctionField x₀
      let dy : W.toAffine.FunctionField := genericY W.toAffine -
        algebraMap F W.toAffine.FunctionField y₀
      let c : W.toAffine.FunctionField :=
        genericX W.toAffine ^ 2 +
          algebraMap F W.toAffine.FunctionField (x₀ + W.a₂) * genericX W.toAffine +
          algebraMap F W.toAffine.FunctionField (x₀ ^ 2 + W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)
      have hweq_xy : genericY W.toAffine ^ 2 +
          algebraMap F W.toAffine.FunctionField W.a₁ * genericX W.toAffine * genericY W.toAffine +
          algebraMap F W.toAffine.FunctionField W.a₃ * genericY W.toAffine =
          genericX W.toAffine ^ 3 +
          algebraMap F W.toAffine.FunctionField W.a₂ * genericX W.toAffine ^ 2 +
          algebraMap F W.toAffine.FunctionField W.a₄ * genericX W.toAffine +
          algebraMap F W.toAffine.FunctionField W.a₆ := by
        have h := (equation_baseChange_iff W.toAffine _ _).mp
          (equation_genericX_genericY W.toAffine)
        simpa [WeierstrassCurve.Affine.equation_iff] using h
      have hweq_pt : y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀ =
          x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ := by
        simpa [WeierstrassCurve.Affine.equation_iff] using hns.left
      have hrel : dy ^ 2 + algebraMap F W.toAffine.FunctionField W.a₁ * dx * dy = dx * c := by
        have hptF := congrArg (algebraMap F W.toAffine.FunctionField) hweq_pt
        have h2yF := congrArg (algebraMap F W.toAffine.FunctionField) h2y
        simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at hptF h2yF
        dsimp only [dx, dy, c]
        simp only [map_add, map_sub, map_mul, map_pow]
        linear_combination hweq_xy - hptF - (genericY W.toAffine -
          algebraMap F W.toAffine.FunctionField y₀) * h2yF
      have hdy_v : pl.valuation dy ≤ WithZero.exp (-1 : ℤ) := by
        by_cases hdy0 : dy = 0
        · simp [hdy0]
        · have hmemY :
              CoordinateRing.mk W.toAffine (Polynomial.X - Polynomial.C (Polynomial.C y₀)) ∈
              (CoordinateRing.pointPlace hns.left).asIdeal := by
            rw [CoordinateRing.pointPlace_asIdeal, CoordinateRing.mk_mem_XYIdeal_iff hns.left]
            simp
          have hltY : pl.valuation dy < 1 := by
            rw [hpl_prime, Place.valuation_ofPrime]
            have hval : dy = algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
                (CoordinateRing.mk W.toAffine (Polynomial.X - Polynomial.C (Polynomial.C y₀))) := by
              rw [map_sub, map_sub, CoordinateRing.mk_C_eq_algebraMap,
                ← IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing
                  W.toAffine.FunctionField, ← Polynomial.algebraMap_eq,
                ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField]
              dsimp only [dy]; rw [genericY_def]
            rw [hval]
            exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mpr hmemY
          have hpos := hord_pos_of_lt_one hdy0 hltY
          rw [pl.valuation_eq_exp_neg_ord hdy0, WithZero.exp_le_exp]
          omega
      have hc_val : pl.valuation c = 1 := by
        have hc_ev : 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀ ≠ 0 := by
          have hns' := (W.toAffine.nonsingular_iff' x₀ y₀).mp hns
          rcases hns'.2 with hx_ne | hy_ne
          · intro h0; apply hx_ne; linear_combination -h0
          · exact absurd h2y hy_ne
        let cR : W.toAffine.CoordinateRing :=
          algebraMap F[X] W.toAffine.CoordinateRing
            (Polynomial.X ^ 2 + Polynomial.C (x₀ + W.a₂) * Polynomial.X +
              Polynomial.C (x₀ ^ 2 + W.a₂ * x₀ + W.a₄ - W.a₁ * y₀))
        have hc_eq : c = algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField cR := by
          dsimp only [c, cR]
          rw [← IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing
            W.toAffine.FunctionField]
          simp only [map_add, map_mul, map_pow, ← genericX_eq_algebraMap,
            ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F F[X]
              W.toAffine.FunctionField]
        have hc_notMem : cR ∉ (CoordinateRing.pointPlace hns.left).asIdeal := by
          dsimp only [cR]
          rw [CoordinateRing.pointPlace_asIdeal, ← CoordinateRing.mk_C_eq_algebraMap,
            CoordinateRing.mk_mem_XYIdeal_iff hns.left]
          simp only [Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
          intro h0; apply hc_ev; linear_combination h0
        rw [hpl_prime, Place.valuation_ofPrime, hc_eq]
        exact (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr hc_notMem
      have hdx_ne : dx ≠ 0 := sub_ne_zero.mpr (genericX_ne_algebraMap W.toAffine x₀)
      have hdx_ord1 : (1 : ℤ) ≤ pl.ord dx := hXsub_pos
      have hval_lhs : pl.valuation (dx * c) ≤ WithZero.exp (-2 : ℤ) := by
        rw [← hrel]
        refine pl.valuation.map_add_le ?_ ?_
        · rw [map_pow]
          calc pl.valuation dy ^ 2 ≤ WithZero.exp (-1 : ℤ) ^ 2 := pow_le_pow_left' hdy_v 2
            _ = WithZero.exp (-2 : ℤ) := by rw [← WithZero.exp_nsmul]; norm_num
        · rw [map_mul, map_mul]
          have ha1 : pl.valuation (algebraMap F W.toAffine.FunctionField W.a₁) ≤ 1 :=
            Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _
          have hdx_v : pl.valuation dx ≤ WithZero.exp (-1 : ℤ) := by
            rw [pl.valuation_eq_exp_neg_ord hdx_ne, WithZero.exp_le_exp]; omega
          calc pl.valuation (algebraMap F W.toAffine.FunctionField W.a₁) *
                pl.valuation dx * pl.valuation dy
              ≤ 1 * WithZero.exp (-1 : ℤ) * WithZero.exp (-1 : ℤ) :=
                mul_le_mul' (mul_le_mul' ha1 hdx_v) hdy_v
            _ = WithZero.exp (-2 : ℤ) := by rw [one_mul, ← WithZero.exp_add]; norm_num
      rw [map_mul, hc_val, mul_one, pl.valuation_eq_exp_neg_ord hdx_ne,
        WithZero.exp_le_exp] at hval_lhs
      change (2 : ℤ) ≤ pl.ord dx
      omega
    have hsingle := Finset.single_le_sum (f := fun R : {R : Φ // R.1 ≠ 0} ↦
        pl.ord (genericX W.toAffine - algebraMap F W.toAffine.FunctionField R.1.1.xCoord))
      (fun R _ ↦ hfactor_nonneg R) (Finset.mem_univ (⟨Q, hQ0⟩ : {R : Φ // R.1 ≠ 0}))
    exact hXsub_ge2.trans (by simpa [hQ₀_x] using hsingle)
  · have hnegQ_nz : (-Q).1 ≠ 0 := by
      change -Q.1 ≠ 0
      exact neg_ne_zero.mpr hQ0
    let a : {R : Φ // R.1 ≠ 0} := ⟨Q, hQ0⟩
    let b : {R : Φ // R.1 ≠ 0} := ⟨-Q, hnegQ_nz⟩
    have hab : a ≠ b := fun h ↦ hneg (congrArg Subtype.val h).symm
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, b} : Finset _))
      fun R _ _ ↦ hfactor_nonneg R
    rw [Finset.sum_pair hab] at hle
    have hb_x : b.1.1.xCoord = x₀ := by
      change (-Q.1).xCoord = x₀
      rw [Point.xCoord_neg, hQ₀_x]
    rw [show a.1.1.xCoord = x₀ from hQ₀_x, hb_x] at hle
    omega

/-- **Generic-fiber rational presentation of a Velu $p$-isogeny**: for an elliptic curve `W` over a
field `F`, a finite subgroup `Φ` of order `p`, and a change of variables `V` with
`V • (veluCurve W Φ) = W₂`, the coordinate pullbacks `(x₂, y₂)` of
`φ = variableChangeIsogeny V ∘ veluIsogeny W Φ` admit polynomials `N_x, N_{y,1}, N_{y,0} ∈ F[X]`
with `N_x` monic of degree `p`, `deg N_{y,1}, deg N_{y,0} < 2 p`, such that
`F_Φ(x) · x₂ = N_x(x)` and `F_Φ(x)² · y₂ = N_{y,1}(x) · y + N_{y,0}(x)` in `F(W)`. -/
theorem veluRationalPresentation {F : Type*} [Field F] [DecidableEq F]
    (W W₂ : WeierstrassCurve F) [W.IsElliptic]
    (Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point) [Finite Φ]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card Φ = p)
    (V : VariableChange F) (hV : V • (veluCurve W.toAffine Φ) = W₂) :
    let F_Φ := veluDenomPoly W Φ V
    let hVaff : V • (veluCurve W.toAffine Φ).toAffine = W₂.toAffine :=
      congrArg WeierstrassCurve.toAffine hV
    let φ : TauCeti.Isogeny W.toAffine W₂.toAffine :=
      (TauCeti.Isogeny.variableChangeIsogeny V hVaff).comp (veluIsogeny W.toAffine Φ)
    let x₂ := φ.fieldPullback W₂.toAffine.genericX
    let y₂ := φ.fieldPullback W₂.toAffine.genericY
    ∃ (N_x N_y1 N_y0 : F[X]),
      N_x.Monic ∧
      N_x.natDegree = p ∧
      N_y1.natDegree < 2 * p ∧
      N_y0.natDegree < 2 * p ∧
      Polynomial.aeval (genericX W.toAffine) F_Φ * x₂ =
        Polynomial.aeval (genericX W.toAffine) N_x ∧
      Polynomial.aeval (genericX W.toAffine) (F_Φ ^ 2) * y₂ =
        Polynomial.aeval (genericX W.toAffine) N_y1 * genericY W.toAffine +
          Polynomial.aeval (genericX W.toAffine) N_y0 := by
  classical
  intro F_Φ hVaff φ x₂ y₂
  have hVu_inv : (V⁻¹.u : F) = (V.u : F)⁻¹ := Units.val_inv_eq_inv_val V.u
  have hx₂_eq : x₂ = algebraMap F W.toAffine.FunctionField ((V.u : F)⁻¹ ^ 2) * veluX W.toAffine Φ +
      algebraMap F W.toAffine.FunctionField V⁻¹.r := by
    have hvc : (TauCeti.Isogeny.variableChangeIsogeny V hVaff).fieldPullback W₂.toAffine.genericX =
        algebraMap F (veluCurve W.toAffine Φ).toAffine.FunctionField ((V.u : F)⁻¹ ^ 2) *
          (veluCurve W.toAffine Φ).toAffine.genericX +
          algebraMap F (veluCurve W.toAffine Φ).toAffine.FunctionField V⁻¹.r := by
      rw [genericX_def, TauCeti.Isogeny.fieldPullback_algebraMap,
        TauCeti.Isogeny.variableChangeIsogeny_pullback,
        TauCeti.Isogeny.variableChangePullback_apply]
      change algebraMap _ _ ((CoordinateRing.variableChangeEquiv V hVaff).symm
        (AdjoinRoot.of W₂.toAffine.polynomial Polynomial.X)) = _
      rw [CoordinateRing.variableChangeEquiv_symm_of_X, map_add, map_mul, map_pow,
        ← IsScalarTower.algebraMap_apply F (veluCurve W.toAffine Φ).toAffine.CoordinateRing,
        ← IsScalarTower.algebraMap_apply F (veluCurve W.toAffine Φ).toAffine.CoordinateRing,
        hVu_inv, map_pow]
      congr 2
      rw [← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply F[X]
        (veluCurve W.toAffine Φ).toAffine.CoordinateRing, ← genericX_eq_algebraMap]
    dsimp only [x₂, φ]
    rw [TauCeti.Isogeny.comp_fieldPullback, AlgHom.comp_apply, hvc, map_add, map_mul,
      AlgHom.commutes, AlgHom.commutes, fieldPullback_veluIsogeny_genericX]
  have hy₂_eq : y₂ = algebraMap F W.toAffine.FunctionField ((V.u : F)⁻¹ ^ 3) * veluY W.toAffine Φ +
      algebraMap F W.toAffine.FunctionField ((V.u : F)⁻¹ ^ 2 * V⁻¹.s) * veluX W.toAffine Φ +
      algebraMap F W.toAffine.FunctionField V⁻¹.t := by
    have hvc : (TauCeti.Isogeny.variableChangeIsogeny V hVaff).fieldPullback W₂.toAffine.genericY =
        algebraMap F (veluCurve W.toAffine Φ).toAffine.FunctionField ((V.u : F)⁻¹ ^ 3) *
          (veluCurve W.toAffine Φ).toAffine.genericY +
        algebraMap F (veluCurve W.toAffine Φ).toAffine.FunctionField ((V.u : F)⁻¹ ^ 2 * V⁻¹.s) *
          (veluCurve W.toAffine Φ).toAffine.genericX +
        algebraMap F (veluCurve W.toAffine Φ).toAffine.FunctionField V⁻¹.t := by
      rw [genericY_def, TauCeti.Isogeny.fieldPullback_algebraMap,
        TauCeti.Isogeny.variableChangeIsogeny_pullback,
        TauCeti.Isogeny.variableChangePullback_apply]
      change algebraMap _ _ ((CoordinateRing.variableChangeEquiv V hVaff).symm
        (AdjoinRoot.root W₂.toAffine.polynomial)) = _
      rw [CoordinateRing.variableChangeEquiv_symm_root]
      simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply F, hVu_inv]
      have hX_eq : algebraMap (veluCurve W.toAffine Φ).toAffine.CoordinateRing
          (veluCurve W.toAffine Φ).toAffine.FunctionField
            (AdjoinRoot.of (veluCurve W.toAffine Φ).toAffine.polynomial Polynomial.X) =
          (veluCurve W.toAffine Φ).toAffine.genericX := by
        rw [← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply F[X]
          (veluCurve W.toAffine Φ).toAffine.CoordinateRing, ← genericX_eq_algebraMap]
      rw [hX_eq, genericY_def]
      rfl
    dsimp only [y₂, φ]
    rw [TauCeti.Isogeny.comp_fieldPullback, AlgHom.comp_apply, hvc, map_add, map_add, map_mul,
      map_mul, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
      fieldPullback_veluIsogeny_genericX, fieldPullback_veluIsogeny_genericY]
  have hmem_coord : ∀ z : W.toAffine.FunctionField,
      (∀ pl : Place F W.toAffine.FunctionField, pl ≠ Place.infinity W.toAffine →
        pl.valuation z ≤ 1) →
      ∃ r : W.toAffine.CoordinateRing,
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField r = z := by
    intro z hz
    rw [← Set.mem_integer_empty_iff (R := W.toAffine.CoordinateRing)
        (K := W.toAffine.FunctionField),
      Set.mem_integer_iff_forall_mem_integers F]
    intro v _
    rw [Place.mem_integers_iff]
    exact hz (Place.ofPrime F W.toAffine.FunctionField v) (Place.infinity_ne_ofPrime v).symm
  have hF_le : ∀ pl : Place F W.toAffine.FunctionField, pl ≠ Place.infinity W.toAffine →
      pl.valuation (Polynomial.aeval (genericX W.toAffine) F_Φ) ≤ 1 := fun pl hpl ↦ by
    rw [← algebraMap_eq_aeval_genericX,
      IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
    exact Place.valuation_algebraMap_le_one_of_ne_infinity hpl _
  have hFx_reg : ∀ pl : Place F W.toAffine.FunctionField, pl ≠ Place.infinity W.toAffine →
      pl.valuation (Polynomial.aeval (genericX W.toAffine) F_Φ * x₂) ≤ 1 := by
    intro pl hpl
    by_cases horb : ∃ Q : Φ,
        pl = WeierstrassCurve.Affine.translation W.toAffine Q.1 • Place.infinity W.toAffine
    · rcases horb with ⟨Q, rfl⟩
      have hQ0 : Q.1 ≠ 0 := fun h0 ↦ hpl (by simp [h0])
      have hordF := two_le_ord_veluDenomPoly_at_kernel W Φ V Q hQ0
      have hF_ne : Polynomial.aeval (genericX W.toAffine) F_Φ ≠ 0 := by
        rw [← algebraMap_eq_aeval_genericX]
        intro h0
        exact veluDenomPoly_ne_zero W Φ V
          ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F[X]
            W.toAffine.FunctionField)).mp h0)
      have hF_val : (WeierstrassCurve.Affine.translation W.toAffine Q.1 •
          Place.infinity W.toAffine).valuation (Polynomial.aeval (genericX W.toAffine) F_Φ) ≤
          WithZero.exp (-2 : ℤ) := by
        rw [Place.valuation_eq_exp_neg_ord _ hF_ne, WithZero.exp_le_exp]
        dsimp only [F_Φ]
        omega
      have hvX : (WeierstrassCurve.Affine.translation W.toAffine Q.1 •
          Place.infinity W.toAffine).valuation (veluX W.toAffine Φ) = WithZero.exp (2 : ℤ) := by
        rw [Place.valuation_eq_exp_neg_ord _ (veluX_ne_zero W.toAffine Φ),
          ord_translation_infinity_veluX]; norm_num
      have hx2_val : (WeierstrassCurve.Affine.translation W.toAffine Q.1 •
          Place.infinity W.toAffine).valuation x₂ ≤ WithZero.exp (2 : ℤ) := by
        rw [hx₂_eq]
        refine Valuation.map_add_le _ ?_ ?_
        · rw [map_mul]
          exact (mul_le_of_le_one_left'
            (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)).trans
            hvX.le
        · exact (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _).trans
            (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num)
      rw [map_mul]
      calc _ ≤ WithZero.exp (-2 : ℤ) * WithZero.exp (2 : ℤ) := mul_le_mul' hF_val hx2_val
        _ = 1 := by rw [← WithZero.exp_add]; norm_num
    · have hx2_le : pl.valuation x₂ ≤ 1 := by
        rw [hx₂_eq]
        refine pl.valuation.map_add_le ?_ (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)
        rw [map_mul]
        exact mul_le_one' (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)
          (valuation_veluX_le_one W.toAffine Φ pl fun Q hQ ↦ horb ⟨Q, hQ⟩)
      rw [map_mul]
      exact mul_le_one' (hF_le pl hpl) hx2_le
  have hFy_reg : ∀ pl : Place F W.toAffine.FunctionField, pl ≠ Place.infinity W.toAffine →
      pl.valuation (Polynomial.aeval (genericX W.toAffine) (F_Φ ^ 2) * y₂) ≤ 1 := by
    intro pl hpl
    rw [map_pow]
    by_cases horb : ∃ Q : Φ,
        pl = WeierstrassCurve.Affine.translation W.toAffine Q.1 • Place.infinity W.toAffine
    · rcases horb with ⟨Q, rfl⟩
      have hQ0 : Q.1 ≠ 0 := fun h0 ↦ hpl (by simp [h0])
      have hordF := two_le_ord_veluDenomPoly_at_kernel W Φ V Q hQ0
      have hF_ne : Polynomial.aeval (genericX W.toAffine) F_Φ ≠ 0 := by
        rw [← algebraMap_eq_aeval_genericX]
        intro h0
        exact veluDenomPoly_ne_zero W Φ V
          ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F[X]
            W.toAffine.FunctionField)).mp h0)
      have hF_val : (WeierstrassCurve.Affine.translation W.toAffine Q.1 •
          Place.infinity W.toAffine).valuation (Polynomial.aeval (genericX W.toAffine) F_Φ) ≤
          WithZero.exp (-2 : ℤ) := by
        rw [Place.valuation_eq_exp_neg_ord _ hF_ne, WithZero.exp_le_exp]
        dsimp only [F_Φ]
        omega
      have hF2_val : (WeierstrassCurve.Affine.translation W.toAffine Q.1 •
          Place.infinity W.toAffine).valuation (Polynomial.aeval (genericX W.toAffine) F_Φ ^ 2) ≤
          WithZero.exp (-4 : ℤ) := by
        rw [map_pow]
        calc _ ≤ WithZero.exp (-2 : ℤ) ^ 2 := pow_le_pow_left' hF_val 2
          _ = WithZero.exp (-4 : ℤ) := by rw [← WithZero.exp_nsmul]; norm_num
      have hvX : (WeierstrassCurve.Affine.translation W.toAffine Q.1 •
          Place.infinity W.toAffine).valuation (veluX W.toAffine Φ) = WithZero.exp (2 : ℤ) := by
        rw [Place.valuation_eq_exp_neg_ord _ (veluX_ne_zero W.toAffine Φ),
          ord_translation_infinity_veluX]; norm_num
      have hvY : (WeierstrassCurve.Affine.translation W.toAffine Q.1 •
          Place.infinity W.toAffine).valuation (veluY W.toAffine Φ) = WithZero.exp (3 : ℤ) := by
        rw [Place.valuation_eq_exp_neg_ord _ (veluY_ne_zero W.toAffine Φ),
          ord_translation_infinity_veluY]; norm_num
      have h13 : (1 : ℤᵐ⁰) ≤ WithZero.exp (3 : ℤ) := by
        rw [← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num
      have h23 : WithZero.exp (2 : ℤ) ≤ WithZero.exp (3 : ℤ) := by
        rw [WithZero.exp_le_exp]; norm_num
      have hy2_val : (WeierstrassCurve.Affine.translation W.toAffine Q.1 •
          Place.infinity W.toAffine).valuation y₂ ≤ WithZero.exp (3 : ℤ) := by
        rw [hy₂_eq]
        refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_)
          ((Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _).trans h13)
        · rw [map_mul]
          exact (mul_le_of_le_one_left'
            (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)).trans
            hvY.le
        · rw [map_mul]
          exact (mul_le_of_le_one_left'
            (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)).trans
            (hvX.le.trans h23)
      rw [map_mul]
      calc _ ≤ WithZero.exp (-4 : ℤ) * WithZero.exp (3 : ℤ) := mul_le_mul' hF2_val hy2_val
        _ = WithZero.exp (-1 : ℤ) := by rw [← WithZero.exp_add]; norm_num
        _ ≤ 1 := by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num
    · have hy2_le : pl.valuation y₂ ≤ 1 := by
        rw [hy₂_eq]
        refine pl.valuation.map_add_le (pl.valuation.map_add_le ?_ ?_)
          (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)
        · rw [map_mul]
          exact mul_le_one' (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)
            (valuation_veluY_le_one W.toAffine Φ pl fun Q hQ ↦ horb ⟨Q, hQ⟩)
        · rw [map_mul]
          exact mul_le_one' (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)
            (valuation_veluX_le_one W.toAffine Φ pl fun Q hQ ↦ horb ⟨Q, hQ⟩)
      rw [map_mul, map_pow]
      exact mul_le_one' (pow_le_one' (hF_le pl hpl) 2) hy2_le
  obtain ⟨rX, hrX⟩ := hmem_coord _ hFx_reg
  obtain ⟨rY, hrY⟩ := hmem_coord _ hFy_reg
  obtain ⟨N_x, Q_x, hrX_eq⟩ := CoordinateRing.exists_smul_basis_eq rX
  obtain ⟨N_y0, N_y1, hrY_eq⟩ := CoordinateRing.exists_smul_basis_eq rY
  have hQx0 : Q_x = 0 := by
    have hneg_velu : (TauCeti.Isogeny.negIsogeny W.toAffine).fieldPullback (veluX W.toAffine Φ) =
        veluX W.toAffine Φ := by
      have hcomm : (veluIsogeny W.toAffine Φ).comp (TauCeti.Isogeny.negIsogeny W.toAffine) =
          (TauCeti.Isogeny.negIsogeny (veluCurve W.toAffine Φ).toAffine).comp
            (veluIsogeny W.toAffine Φ) := by
        apply TauCeti.Isogeny.Hom.ofIsogeny_injective
        conv_lhs => rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny]
        conv_rhs => rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny]
        rw [TauCeti.Isogeny.Hom.ofIsogeny_negIsogeny, TauCeti.Isogeny.Hom.ofIsogeny_negIsogeny,
          TauCeti.Isogeny.Hom.comp_neg, TauCeti.Isogeny.Hom.neg_comp,
          TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.comp_id,
          TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.id_comp]
      have h1 := congrArg (fun f : TauCeti.Isogeny W.toAffine (veluCurve W.toAffine Φ).toAffine ↦
        f.fieldPullback (veluCurve W.toAffine Φ).toAffine.genericX) hcomm
      simp only [TauCeti.Isogeny.comp_fieldPullback, AlgHom.comp_apply,
        fieldPullback_veluIsogeny_genericX, TauCeti.Isogeny.fieldPullback_negIsogeny_genericX] at h1
      exact h1
    have hneg_x2 : (TauCeti.Isogeny.negIsogeny W.toAffine).fieldPullback x₂ = x₂ := by
      rw [hx₂_eq, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hneg_velu]
    have hneg_F : (TauCeti.Isogeny.negIsogeny W.toAffine).fieldPullback
        (Polynomial.aeval (genericX W.toAffine) F_Φ) =
        Polynomial.aeval (genericX W.toAffine) F_Φ := by
      rw [← algebraMap_eq_aeval_genericX,
        IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing W.toAffine.FunctionField,
        TauCeti.Isogeny.fieldPullback_algebraMap, TauCeti.Isogeny.negIsogeny_pullback,
        TauCeti.Isogeny.negPullback_apply]
      congr 1
      change CoordinateRing.conj W.toAffine (AdjoinRoot.of W.toAffine.polynomial F_Φ) = _
      rw [CoordinateRing.conj_mk_C, CoordinateRing.mk_C_eq_algebraMap]
    have hconj_rX : CoordinateRing.conj W.toAffine rX = rX := by
      apply IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField
      rw [← TauCeti.Isogeny.negPullback_apply, ← TauCeti.Isogeny.negIsogeny_pullback,
        ← TauCeti.Isogeny.fieldPullback_algebraMap, hrX, map_mul, hneg_F, hneg_x2]
    rw [← hrX_eq, CoordinateRing.conj_smul_basis] at hconj_rX
    have hdiff : Q_x • (CoordinateRing.mk W.toAffine W.toAffine.negPolynomial -
        CoordinateRing.mk W.toAffine Polynomial.X) = 0 := by
      have h2 : CoordinateRing.mk W.toAffine
          (Polynomial.C N_x + Polynomial.C Q_x * W.toAffine.negPolynomial) =
          N_x • (1 : W.toAffine.CoordinateRing) +
            Q_x • CoordinateRing.mk W.toAffine W.toAffine.negPolynomial := by
        rw [map_add, map_mul, CoordinateRing.mk_C_eq_algebraMap, CoordinateRing.mk_C_eq_algebraMap,
          Algebra.smul_def, mul_one, Algebra.smul_def]
      rw [h2] at hconj_rX
      have h3 := add_left_cancel hconj_rX
      rw [smul_sub, sub_eq_zero]
      exact h3
    have hneg_sub : CoordinateRing.mk W.toAffine W.toAffine.negPolynomial -
        CoordinateRing.mk W.toAffine Polynomial.X =
        (-(Polynomial.C W.a₁ * Polynomial.X + Polynomial.C W.a₃)) •
          (1 : W.toAffine.CoordinateRing) +
          (-2 : F[X]) • CoordinateRing.mk W.toAffine Polynomial.X := by
      rw [Algebra.smul_def, mul_one, Algebra.smul_def, ← CoordinateRing.mk_C_eq_algebraMap,
        ← CoordinateRing.mk_C_eq_algebraMap, ← map_mul, ← map_add, ← map_sub]
      congr 1
      simp only [WeierstrassCurve.Affine.negPolynomial, map_neg, map_add, map_mul, map_ofNat]
      ring
    have hbasis_zero : (Q_x * (-(Polynomial.C W.a₁ * Polynomial.X + Polynomial.C W.a₃))) •
          (1 : W.toAffine.CoordinateRing) +
        (Q_x * (-2 : F[X])) • CoordinateRing.mk W.toAffine Polynomial.X = 0 := by
      rw [hneg_sub, smul_add, smul_smul, smul_smul] at hdiff
      exact hdiff
    obtain ⟨h0, h1⟩ := CoordinateRing.smul_basis_eq_zero hbasis_zero
    by_contra hQx_ne
    have h2zero : (-2 : F[X]) = 0 := (mul_eq_zero.mp h1).resolve_left hQx_ne
    have hs_zero : -(Polynomial.C W.a₁ * Polynomial.X + Polynomial.C W.a₃) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hQx_ne
    have h2F : (2 : F) = 0 := by
      have := congrArg (fun q : F[X] ↦ q.coeff 0) h2zero
      simpa using this
    have ha1 : W.a₁ = 0 := by
      have := congrArg (fun q : F[X] ↦ q.coeff 1) hs_zero
      simpa using this
    have ha3 : W.a₃ = 0 := by
      have := congrArg (fun q : F[X] ↦ q.coeff 0) hs_zero
      simpa using this
    have hΔ0 : W.Δ = 0 := by
      have h4F : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, h2F, zero_mul]
      have h8F : (8 : F) = 0 := by rw [show (8 : F) = 2 * 4 by norm_num, h2F, zero_mul]
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha1, ha3, h2F, h4F, h8F]
    exact W.isUnit_Δ.ne_zero hΔ0
  have hFx_eq : Polynomial.aeval (genericX W.toAffine) F_Φ * x₂ =
      Polynomial.aeval (genericX W.toAffine) N_x := by
    rw [← hrX, ← hrX_eq, hQx0, zero_smul, add_zero, Algebra.smul_def, mul_one,
      ← IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing W.toAffine.FunctionField,
      algebraMap_eq_aeval_genericX]
  have hFy_eq : Polynomial.aeval (genericX W.toAffine) (F_Φ ^ 2) * y₂ =
      Polynomial.aeval (genericX W.toAffine) N_y1 * genericY W.toAffine +
        Polynomial.aeval (genericX W.toAffine) N_y0 := by
    rw [← hrY, ← hrY_eq, map_add, Algebra.smul_def, mul_one, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing W.toAffine.FunctionField,
      ← IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing W.toAffine.FunctionField,
      algebraMap_eq_aeval_genericX, algebraMap_eq_aeval_genericX, ← genericY_def, add_comm]
  have hinf_poly : ∀ q : F[X], q ≠ 0 →
      W.toAffine.infinityPlace (Polynomial.aeval (genericX W.toAffine) q) =
        WithZero.exp (2 * (q.natDegree : ℤ)) := fun q hq ↦ by
    rw [Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
        (v := W.toAffine.infinityPlace) _ (by
          rw [infinityPlace_genericX, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num) hq,
      infinityPlace_genericX, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_comm]
  have hF_deg : F_Φ.natDegree = p - 1 := by rw [veluDenomPoly_natDegree, hcard]
  have hF_lc : F_Φ.leadingCoeff = (V.u : F) ^ 2 := veluDenomPoly_leadingCoeff W Φ V
  have hXx_inf : W.toAffine.infinityPlace (veluX W.toAffine Φ - genericX W.toAffine) ≤ 1 := by
    rw [veluX_def, genericX_def]
    let _ : Fintype Φ := Fintype.ofFinite Φ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Φ)), AddSubgroup.coe_zero,
      translation_zero, AlgEquiv.one_apply,
      show ∀ a b s : W.toAffine.FunctionField, a + s - b - a = s - b from fun _ _ _ ↦ by ring]
    refine W.toAffine.infinityPlace.map_sub_le (W.toAffine.infinityPlace.map_sum_le fun Q hQ ↦ ?_)
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)
    exact valuation_translation_le_one W.toAffine
      (fun h ↦ (Finset.mem_erase.mp hQ).1 (Subtype.ext h)) _
  have hdiff_lt : W.toAffine.infinityPlace
      (Polynomial.aeval (genericX W.toAffine) (N_x - Polynomial.X ^ p)) <
        WithZero.exp (2 * (p : ℤ)) := by
    have hF_sub : F_Φ = Polynomial.C ((V.u : F) ^ 2) * Polynomial.X ^ (p - 1) +
        (F_Φ - Polynomial.C ((V.u : F) ^ 2) * Polynomial.X ^ (p - 1)) := by ring
    set R_F := F_Φ - Polynomial.C ((V.u : F) ^ 2) * Polynomial.X ^ (p - 1)
    have hRF_le : W.toAffine.infinityPlace (Polynomial.aeval (genericX W.toAffine) R_F) ≤
        WithZero.exp (2 * ((p - 1 : ℕ) : ℤ) - 1) := by
      by_cases hRF0 : R_F = 0
      · simp [hRF0]
      · rw [hinf_poly R_F hRF0, WithZero.exp_le_exp]
        have hdeg_lt : R_F.natDegree < p - 1 := by
          have hle : R_F.natDegree ≤ p - 1 :=
            (Polynomial.natDegree_sub_le _ _).trans
              (max_le hF_deg.le ((Polynomial.natDegree_C_mul_le _ _).trans
                (Polynomial.natDegree_X_pow_le _)))
          refine lt_of_le_of_ne hle fun heq ↦ ?_
          have hlc0 : R_F.coeff (p - 1) = 0 := by
            simp only [R_F, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow_self, mul_one, ← hF_deg, Polynomial.coeff_natDegree, hF_lc,
              sub_self]
          exact Polynomial.leadingCoeff_ne_zero.mpr hRF0 (by
            rw [Polynomial.leadingCoeff, heq]; exact hlc0)
        omega
    have hx2_sub : x₂ - algebraMap F W.toAffine.FunctionField ((V.u : F)⁻¹ ^ 2) *
        genericX W.toAffine =
        algebraMap F W.toAffine.FunctionField ((V.u : F)⁻¹ ^ 2) *
          (veluX W.toAffine Φ - genericX W.toAffine) +
        algebraMap F W.toAffine.FunctionField V⁻¹.r := by
      rw [hx₂_eq]; ring
    have hx2_sub_le : W.toAffine.infinityPlace
        (x₂ - algebraMap F W.toAffine.FunctionField ((V.u : F)⁻¹ ^ 2) *
          genericX W.toAffine) ≤ 1 := by
      rw [hx2_sub]
      refine W.toAffine.infinityPlace.map_add_le ?_
        (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)
      rw [map_mul]
      exact mul_le_one' (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _) hXx_inf
    have hdecomp : Polynomial.aeval (genericX W.toAffine) (N_x - Polynomial.X ^ p) =
        Polynomial.aeval (genericX W.toAffine) F_Φ *
          (x₂ - algebraMap F W.toAffine.FunctionField ((V.u : F)⁻¹ ^ 2) * genericX W.toAffine) +
        Polynomial.aeval (genericX W.toAffine) R_F *
          (algebraMap F W.toAffine.FunctionField ((V.u : F)⁻¹ ^ 2) * genericX W.toAffine) := by
      rw [map_sub, ← hFx_eq, map_pow, Polynomial.aeval_X]
      have hmul_u : algebraMap F W.toAffine.FunctionField ((V.u : F) ^ 2) *
          algebraMap F W.toAffine.FunctionField ((V.u : F)⁻¹ ^ 2) = 1 := by
        rw [← map_mul, ← mul_pow, mul_inv_cancel₀ V.u.ne_zero, one_pow, map_one]
      have hpow_p : genericX W.toAffine ^ (p - 1) * genericX W.toAffine =
          genericX W.toAffine ^ p := by
        rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
      have hF_ev : Polynomial.aeval (genericX W.toAffine) F_Φ =
          algebraMap F W.toAffine.FunctionField ((V.u : F) ^ 2) * genericX W.toAffine ^ (p - 1) +
            Polynomial.aeval (genericX W.toAffine) R_F := by
        conv_lhs => rw [hF_sub]
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      calc Polynomial.aeval (genericX W.toAffine) F_Φ * x₂ - genericX W.toAffine ^ p
          = Polynomial.aeval (genericX W.toAffine) F_Φ *
              (x₂ - algebraMap F W.toAffine.FunctionField ((V.u : F)⁻¹ ^ 2) * genericX W.toAffine) +
            (Polynomial.aeval (genericX W.toAffine) F_Φ *
              (algebraMap F W.toAffine.FunctionField ((V.u : F)⁻¹ ^ 2) * genericX W.toAffine) -
              genericX W.toAffine ^ p) := by ring
        _ = _ := by
            congr 1; rw [hF_ev]
            linear_combination genericX W.toAffine ^ p * hmul_u +
              (algebraMap F W.toAffine.FunctionField ((V.u : F) ^ 2) *
                algebraMap F W.toAffine.FunctionField ((V.u : F)⁻¹ ^ 2)) * hpow_p
    rw [hdecomp]
    refine W.toAffine.infinityPlace.map_add_lt ?_ ?_
    · rw [map_mul, hinf_poly F_Φ (veluDenomPoly_ne_zero W Φ V), hF_deg]
      refine (mul_le_of_le_one_right' hx2_sub_le).trans_lt ?_
      rw [WithZero.exp_lt_exp]
      have hp1 : 1 ≤ p := hp.one_le
      omega
    · rw [map_mul, map_mul, infinityPlace_genericX]
      have hle2 : W.toAffine.infinityPlace
          (algebraMap F W.toAffine.FunctionField ((V.u : F)⁻¹ ^ 2)) * WithZero.exp (2 : ℤ) ≤
          WithZero.exp (2 : ℤ) :=
        mul_le_of_le_one_left' (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)
      calc W.toAffine.infinityPlace (Polynomial.aeval (genericX W.toAffine) R_F) *
            (W.toAffine.infinityPlace (algebraMap F W.toAffine.FunctionField ((V.u : F)⁻¹ ^ 2)) *
              WithZero.exp (2 : ℤ))
          ≤ WithZero.exp (2 * ((p - 1 : ℕ) : ℤ) - 1) * WithZero.exp (2 : ℤ) :=
              mul_le_mul' hRF_le hle2
        _ = WithZero.exp (2 * (p : ℤ) - 1) := by
              rw [← WithZero.exp_add]; congr 1
              have hp1 : 1 ≤ p := hp.one_le
              omega
        _ < WithZero.exp (2 * (p : ℤ)) := by rw [WithZero.exp_lt_exp]; omega
  have hNx_sub_deg : (N_x - Polynomial.X ^ p).degree < (Polynomial.X ^ p : F[X]).degree := by
    rw [Polynomial.degree_X_pow]
    by_cases h0 : N_x - Polynomial.X ^ p = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe p
    · rw [Polynomial.degree_eq_natDegree h0]
      refine WithBot.coe_lt_coe.mpr ?_
      rw [hinf_poly _ h0, WithZero.exp_lt_exp] at hdiff_lt
      exact_mod_cast (by omega : ((N_x - Polynomial.X ^ p).natDegree : ℤ) < (p : ℤ))
  have hNx_monic : N_x.Monic := by
    have heq : N_x = Polynomial.X ^ p + (N_x - Polynomial.X ^ p) := by ring
    rw [heq]
    exact (Polynomial.monic_X_pow p).add_of_left hNx_sub_deg
  have hNx_deg : N_x.natDegree = p := by
    have heq : N_x = Polynomial.X ^ p + (N_x - Polynomial.X ^ p) := by ring
    rw [heq, Polynomial.natDegree_eq_of_degree_eq_some
      ((Polynomial.degree_add_eq_left_of_degree_lt hNx_sub_deg).trans (Polynomial.degree_X_pow p))]
  have hFy_inf : W.toAffine.infinityPlace
      (Polynomial.aeval (genericX W.toAffine) (F_Φ ^ 2) * y₂) ≤ WithZero.exp (4 * (p : ℤ) - 1) := by
    rw [map_mul, map_pow, map_pow, hinf_poly F_Φ (veluDenomPoly_ne_zero W Φ V), hF_deg,
      ← WithZero.exp_nsmul]
    have h13 : (1 : ℤᵐ⁰) ≤ WithZero.exp (3 : ℤ) := by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num
    have h23 : WithZero.exp (2 : ℤ) ≤ WithZero.exp (3 : ℤ) := by
      rw [WithZero.exp_le_exp]; norm_num
    have hy2_inf : W.toAffine.infinityPlace y₂ ≤ WithZero.exp (3 : ℤ) := by
      rw [hy₂_eq]
      refine W.toAffine.infinityPlace.map_add_le (W.toAffine.infinityPlace.map_add_le ?_ ?_)
        ((Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _).trans h13)
      · rw [map_mul]
        exact (mul_le_of_le_one_left' (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)).trans
          (infinityPlace_veluY W.toAffine Φ).le
      · rw [map_mul]
        exact (mul_le_of_le_one_left' (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _)).trans
          ((infinityPlace_veluX W.toAffine Φ).le.trans h23)
    calc _ ≤ WithZero.exp (2 • (2 * ((p - 1 : ℕ) : ℤ))) * WithZero.exp (3 : ℤ) :=
          mul_le_mul' le_rfl hy2_inf
      _ = WithZero.exp (4 * (p : ℤ) - 1) := by
          rw [← WithZero.exp_add, nsmul_eq_mul]; congr 1
          have hp1 : 1 ≤ p := hp.one_le
          omega
  have hNy_degs : N_y1.natDegree < 2 * p ∧ N_y0.natDegree < 2 * p := by
    rw [hFy_eq] at hFy_inf
    by_cases h1 : N_y1 = 0
    · refine ⟨by rw [h1, Polynomial.natDegree_zero]; exact Nat.mul_pos two_pos hp.pos, ?_⟩
      rw [h1, map_zero, zero_mul, zero_add] at hFy_inf
      by_cases h0 : N_y0 = 0
      · rw [h0, Polynomial.natDegree_zero]; exact Nat.mul_pos two_pos hp.pos
      · rw [hinf_poly N_y0 h0, WithZero.exp_le_exp] at hFy_inf; omega
    · by_cases h0 : N_y0 = 0
      · refine ⟨?_, by rw [h0, Polynomial.natDegree_zero]; exact Nat.mul_pos two_pos hp.pos⟩
        rw [h0, map_zero, add_zero, map_mul, hinf_poly N_y1 h1, infinityPlace_genericY,
          ← WithZero.exp_add, WithZero.exp_le_exp] at hFy_inf
        omega
      · have hne_val : W.toAffine.infinityPlace
            (Polynomial.aeval (genericX W.toAffine) N_y1 * genericY W.toAffine) ≠
            W.toAffine.infinityPlace (Polynomial.aeval (genericX W.toAffine) N_y0) := by
          rw [map_mul, hinf_poly N_y1 h1, infinityPlace_genericY, ← WithZero.exp_add,
            hinf_poly N_y0 h0, Ne, WithZero.exp_inj]
          omega
        rw [Valuation.map_add_of_distinct_val _ hne_val, max_le_iff] at hFy_inf
        rw [map_mul, hinf_poly N_y1 h1, infinityPlace_genericY, ← WithZero.exp_add,
          WithZero.exp_le_exp] at hFy_inf
        rw [hinf_poly N_y0 h0, WithZero.exp_le_exp] at hFy_inf
        omega
  exact ⟨N_x, N_y1, N_y0, hNx_monic, hNx_deg, hNy_degs.1, hNy_degs.2, hFx_eq, hFy_eq⟩

/-- **Pointwise evaluation of the rational presentation**: for any affine point `R = .some x y h`
of `W` outside `Φ`, evaluating the rational presentation `(F_Φ, N_x, N_{y,1}, N_{y,0})` at `(x, y)`
computes the coordinates of `φ.toPointHom R`. -/
theorem veluRationalPresentation_eval {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F]
    (W W₂ : WeierstrassCurve F) [W.IsElliptic] [W₂.IsElliptic]
    (Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point) [Finite Φ]
    (V : VariableChange F) (hV : V • (veluCurve W.toAffine Φ) = W₂)
    (N_x N_y1 N_y0 : F[X])
    (hFx :
      let hVaff : V • (veluCurve W.toAffine Φ).toAffine = W₂.toAffine :=
        congrArg WeierstrassCurve.toAffine hV
      let φ : TauCeti.Isogeny W.toAffine W₂.toAffine :=
        (TauCeti.Isogeny.variableChangeIsogeny V hVaff).comp (veluIsogeny W.toAffine Φ)
      Polynomial.aeval (genericX W.toAffine) (veluDenomPoly W Φ V) *
          φ.fieldPullback W₂.toAffine.genericX =
        Polynomial.aeval (genericX W.toAffine) N_x)
    (hFy :
      let hVaff : V • (veluCurve W.toAffine Φ).toAffine = W₂.toAffine :=
        congrArg WeierstrassCurve.toAffine hV
      let φ : TauCeti.Isogeny W.toAffine W₂.toAffine :=
        (TauCeti.Isogeny.variableChangeIsogeny V hVaff).comp (veluIsogeny W.toAffine Φ)
      Polynomial.aeval (genericX W.toAffine) (veluDenomPoly W Φ V ^ 2) *
          φ.fieldPullback W₂.toAffine.genericY =
        Polynomial.aeval (genericX W.toAffine) N_y1 * genericY W.toAffine +
          Polynomial.aeval (genericX W.toAffine) N_y0)
    {x y : F} (hns : W.toAffine.Nonsingular x y)
    (hnot : Point.equivBaseChangeSelf W.toAffine (.some x y hns) ∉ Φ) :
    let hVaff : V • (veluCurve W.toAffine Φ).toAffine = W₂.toAffine :=
      congrArg WeierstrassCurve.toAffine hV
    let φ : TauCeti.Isogeny W.toAffine W₂.toAffine :=
      (TauCeti.Isogeny.variableChangeIsogeny V hVaff).comp (veluIsogeny W.toAffine Φ)
    (veluDenomPoly W Φ V).eval x * (φ.toPointHom (.some x y hns)).xCoord = N_x.eval x ∧
    (veluDenomPoly W Φ V).eval x ^ 2 * (φ.toPointHom (.some x y hns)).yCoord =
      N_y1.eval x * y + N_y0.eval x := by
  classical
  intro hVaff φ
  let _ : Fintype Φ := Fintype.ofFinite Φ
  let F_Φ := veluDenomPoly W Φ V
  have hFx_ne : ∀ Q : {Q : Φ // Q.1 ≠ 0}, x - Q.1.1.xCoord ≠ 0 := by
    intro Q h0
    have hxq : x = Q.1.1.xCoord := sub_eq_zero.mp h0
    let Q₀ := (Point.equivBaseChangeSelf W.toAffine).symm Q.1.1
    have hQ₀_ne : Q₀ ≠ 0 := fun hz ↦ Q.2 <| by
      have := congrArg (Point.equivBaseChangeSelf W.toAffine) hz
      simpa [Q₀] using this
    obtain ⟨qx, qy, hqns, hQ₀_eq⟩ := Point.exists_eq_some_of_ne_zero hQ₀_ne
    have hqx_eq : qx = Q.1.1.xCoord := by
      have : Q.1.1 = Point.equivBaseChangeSelf W.toAffine Q₀ :=
        ((Point.equivBaseChangeSelf W.toAffine).apply_symm_apply Q.1.1).symm
      rw [this, Point.xCoord_equivBaseChangeSelf, hQ₀_eq, Point.xCoord_some]
    have hxx : x = qx := hxq.trans hqx_eq.symm
    have heq_y : y = qy ∨ y = W.toAffine.negY qx qy := by
      have h1 := (W.toAffine.equation_iff x y).mp hns.left
      have h2 := (W.toAffine.equation_iff qx qy).mp hqns.left
      rw [hxx] at h1
      have hfac : (y - qy) * (y + qy + W.a₁ * qx + W.a₃) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.mp hfac with hy1 | hy2
      · left; exact sub_eq_zero.mp hy1
      · right; rw [WeierstrassCurve.Affine.negY]; linear_combination hy2
    rcases heq_y with rfl | hyneg
    · apply hnot
      have hpt : (Point.some x y hns : W.toAffine.Point) = Q₀ := by
        rw [hQ₀_eq]; simp [hxx]
      rw [hpt, show Point.equivBaseChangeSelf W.toAffine Q₀ = Q.1.1 from
        (Point.equivBaseChangeSelf W.toAffine).apply_symm_apply Q.1.1]
      exact Q.1.2
    · apply hnot
      have hpt : (Point.some x y hns : W.toAffine.Point) = -Q₀ := by
        rw [hQ₀_eq, Point.neg_some]; simp [hxx, hyneg]
      rw [hpt, map_neg, show Point.equivBaseChangeSelf W.toAffine Q₀ = Q.1.1 from
        (Point.equivBaseChangeSelf W.toAffine).apply_symm_apply Q.1.1]
      exact Φ.neg_mem Q.1.2
  have hF_ev_ne : F_Φ.eval x ≠ 0 := by
    dsimp only [F_Φ, veluDenomPoly]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    exact mul_ne_zero (pow_ne_zero 2 V.u.ne_zero) <|
      Finset.prod_ne_zero_iff.mpr fun Q _ ↦ by
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact hFx_ne Q
  have hns_bc : (W.toAffine⁄F).toAffine.Equation x y := by
    simpa [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_id] using hns.left
  let ev : W.toAffine.CoordinateRing →ₐ[F] F :=
    CoordinateRing.evalAlgHom (W := W.toAffine) (A := F) hns_bc
  have hev_poly (q : F[X]) : ev (algebraMap F[X] W.toAffine.CoordinateRing q) = q.eval x := by
    have hcomp : ev.comp (IsScalarTower.toAlgHom F F[X] W.toAffine.CoordinateRing) =
        Polynomial.aeval x := by
      apply Polynomial.algHom_ext
      simp [ev]
    have h1 := AlgHom.congr_fun hcomp q
    simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using h1
  let sF : W.toAffine.CoordinateRing := algebraMap F[X] W.toAffine.CoordinateRing F_Φ
  have hsF_u : IsUnit (ev sF) := isUnit_iff_ne_zero.mpr (by rw [hev_poly]; exact hF_ev_ne)
  let evLoc : Localization.Away sF →+* F := IsLocalization.Away.lift sF (g := ev.toRingHom) hsF_u
  have hevLoc_alg (r : W.toAffine.CoordinateRing) :
      evLoc (algebraMap W.toAffine.CoordinateRing (Localization.Away sF) r) = ev r :=
    IsLocalization.Away.lift_eq sF hsF_u r
  have hsF_nz : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField sF ≠ 0 := by
    dsimp only [sF]
    rw [← IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
    intro h0
    exact veluDenomPoly_ne_zero W Φ V
      ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F[X] W.toAffine.FunctionField)).mp h0)
  let emb : Localization.Away sF →+* W.toAffine.FunctionField :=
    IsLocalization.Away.lift sF (g := algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField)
      (IsUnit.mk0 _ hsF_nz)
  have hemb_alg (r : W.toAffine.CoordinateRing) :
      emb (algebraMap W.toAffine.CoordinateRing (Localization.Away sF) r) =
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField r :=
    IsLocalization.Away.lift_eq sF (IsUnit.mk0 _ hsF_nz) r
  have hloc_inj : Function.Injective emb := by
    intro u v huv
    obtain ⟨⟨a₁, ⟨_, m₁, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers sF) u
    obtain ⟨⟨a₂, ⟨_, m₂, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers sF) v
    let t₁ : Submonoid.powers sF := ⟨sF ^ m₁, m₁, rfl⟩
    let t₂ : Submonoid.powers sF := ⟨sF ^ m₂, m₂, rfl⟩
    have h1 : emb (IsLocalization.mk' (Localization.Away sF) a₁ t₁) *
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField t₁.1 =
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a₁ := by
      have hsp := congrArg emb (IsLocalization.mk'_spec (S := Localization.Away sF) a₁ t₁)
      rw [map_mul, hemb_alg, hemb_alg] at hsp
      exact hsp
    have h2 : emb (IsLocalization.mk' (Localization.Away sF) a₂ t₂) *
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField t₂.1 =
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a₂ := by
      have hsp := congrArg emb (IsLocalization.mk'_spec (S := Localization.Away sF) a₂ t₂)
      rw [map_mul, hemb_alg, hemb_alg] at hsp
      exact hsp
    have hmul : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField (t₂.1 * a₁) =
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField (t₁.1 * a₂) := by
      rw [map_mul, map_mul, mul_comm (algebraMap _ _ t₂.1), ← h1,
        mul_comm (algebraMap _ _ t₁.1), ← h2, huv]
      ring
    exact (IsLocalization.mk'_eq_iff_eq (M := Submonoid.powers sF)
      (S := Localization.Away sF)).mpr
      (congrArg (algebraMap W.toAffine.CoordinateRing (Localization.Away sF))
        (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField hmul))
  have hofX_emb : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (AdjoinRoot.of W.toAffine.polynomial Polynomial.X) = genericX W.toAffine := by
    rw [← AdjoinRoot.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing W.toAffine.FunctionField,
      ← genericX_eq_algebraMap]
  have hroot_emb : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (AdjoinRoot.root W.toAffine.polynomial) = genericY W.toAffine := by
    rw [genericY_def]; rfl
  have hQ_lift : ∀ Q : Φ, ∃ (lx ly : Localization.Away sF),
      emb lx = WeierstrassCurve.Affine.translation W.toAffine Q.1 (genericX W.toAffine) ∧
      emb ly = WeierstrassCurve.Affine.translation W.toAffine Q.1 (genericY W.toAffine) ∧
      evLoc lx = (Point.some x y hns + (Point.equivBaseChangeSelf W.toAffine).symm Q.1).xCoord ∧
      evLoc ly = (Point.some x y hns + (Point.equivBaseChangeSelf W.toAffine).symm Q.1).yCoord := by
    intro Q
    by_cases hQ0 : Q.1 = 0
    · refine ⟨algebraMap W.toAffine.CoordinateRing _
          (AdjoinRoot.of W.toAffine.polynomial Polynomial.X),
        algebraMap W.toAffine.CoordinateRing _
          (AdjoinRoot.root W.toAffine.polynomial), ?_, ?_, ?_, ?_⟩
      · rw [hemb_alg, hQ0, translation_zero, AlgEquiv.one_apply, hofX_emb]
      · rw [hemb_alg, hQ0, translation_zero, AlgEquiv.one_apply, hroot_emb]
      · rw [hevLoc_alg, CoordinateRing.evalAlgHom_of_X, hQ0, map_zero, add_zero, Point.xCoord_some]
      · rw [hevLoc_alg, CoordinateRing.evalAlgHom_root, hQ0, map_zero, add_zero, Point.yCoord_some]
    · let Q₀ := (Point.equivBaseChangeSelf W.toAffine).symm Q.1
      have hQ₀_ne : Q₀ ≠ 0 := fun hz ↦ hQ0 <| by
        have := congrArg (Point.equivBaseChangeSelf W.toAffine) hz
        simpa [Q₀] using this
      obtain ⟨qx, qy, hqns, hQ₀_eq⟩ := Point.exists_eq_some_of_ne_zero hQ₀_ne
      have hQ1_ns : (W.toAffine⁄F).toAffine.Nonsingular qx qy := by
        simpa [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
          WeierstrassCurve.map_id] using hqns
      have hQ1_eq : Q.1 = Point.some qx qy hQ1_ns := by
        have : Q.1 = Point.equivBaseChangeSelf W.toAffine Q₀ :=
          ((Point.equivBaseChangeSelf W.toAffine).apply_symm_apply Q.1).symm
        rw [this, hQ₀_eq, Point.equivBaseChangeSelf_some]
      have hQ_x : Q.1.xCoord = qx := by rw [hQ1_eq, Point.xCoord_some]
      have hxdiff_ne : x - qx ≠ 0 := by rw [← hQ_x]; exact hFx_ne ⟨Q, hQ0⟩
      have hdvd : (Polynomial.X - Polynomial.C qx) ∣ F_Φ := by
        dsimp only [F_Φ, veluDenomPoly]
        refine dvd_mul_of_dvd_right ?_ _
        rw [← hQ_x]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨Q, hQ0⟩ : {R : Φ // R.1 ≠ 0}))
      obtain ⟨qRest, hqRest⟩ := hdvd
      let dR : W.toAffine.CoordinateRing :=
        algebraMap F[X] W.toAffine.CoordinateRing (Polynomial.X - Polynomial.C qx)
      have hdR_u : IsUnit (algebraMap W.toAffine.CoordinateRing (Localization.Away sF) dR) := by
        have hmul : dR * algebraMap F[X] W.toAffine.CoordinateRing qRest = sF := by
          dsimp only [dR, sF]; rw [← map_mul, ← hqRest]
        have hu_sF : IsUnit (algebraMap W.toAffine.CoordinateRing (Localization.Away sF)
            (dR * algebraMap F[X] W.toAffine.CoordinateRing qRest)) := by
          rw [hmul]; exact IsLocalization.Away.algebraMap_isUnit sF
        rw [map_mul] at hu_sF
        exact isUnit_of_mul_isUnit_left hu_sF
      let invD : Localization.Away sF := (hdR_u.unit⁻¹ : (Localization.Away sF)ˣ)
      have hinvD_emb : emb invD = (genericX W.toAffine -
          algebraMap F W.toAffine.FunctionField qx)⁻¹ := by
        have hne : genericX W.toAffine - algebraMap F W.toAffine.FunctionField qx ≠ 0 :=
          sub_ne_zero.mpr (genericX_ne_algebraMap W.toAffine qx)
        apply mul_left_cancel₀ hne
        have hdR_emb : emb (algebraMap W.toAffine.CoordinateRing (Localization.Away sF) dR) =
            genericX W.toAffine - algebraMap F W.toAffine.FunctionField qx := by
          rw [hemb_alg]
          dsimp only [dR]
          rw [← IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing
            W.toAffine.FunctionField, map_sub, ← genericX_eq_algebraMap,
            ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F F[X]]
        dsimp only [invD]
        rw [mul_inv_cancel₀ hne, ← hdR_emb, ← map_mul, hdR_u.mul_val_inv, map_one]
      have hinvD_ev : evLoc invD = (x - qx)⁻¹ := by
        apply mul_left_cancel₀ hxdiff_ne
        have hdR_ev : evLoc (algebraMap W.toAffine.CoordinateRing (Localization.Away sF) dR) =
            x - qx := by
          rw [hevLoc_alg]
          dsimp only [dR]
          rw [hev_poly, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        dsimp only [invD]
        rw [mul_inv_cancel₀ hxdiff_ne, ← hdR_ev, ← map_mul, hdR_u.mul_val_inv, map_one]
      let xL : Localization.Away sF :=
        algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of W.toAffine.polynomial Polynomial.X)
      let yL : Localization.Away sF :=
        algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.root W.toAffine.polynomial)
      let cL (a : F) : Localization.Away sF :=
        algebraMap W.toAffine.CoordinateRing _ (algebraMap F W.toAffine.CoordinateRing a)
      let lamL : Localization.Away sF := (yL - cL qy) * invD
      let lx : Localization.Away sF := lamL ^ 2 + cL W.a₁ * lamL - cL W.a₂ - xL - cL qx
      let ly : Localization.Away sF := -lamL * (lx - xL) - yL - cL W.a₁ * lx - cL W.a₃
      have hxL_emb : emb xL = genericX W.toAffine := (hemb_alg _).trans hofX_emb
      have hyL_emb : emb yL = genericY W.toAffine := (hemb_alg _).trans hroot_emb
      have hcL_emb (a : F) : emb (cL a) = algebraMap F W.toAffine.FunctionField a := by
        rw [hemb_alg, ← IsScalarTower.algebraMap_apply F W.toAffine.CoordinateRing]
      have hxL_ev : evLoc xL = x := (hevLoc_alg _).trans (CoordinateRing.evalAlgHom_of_X _)
      have hyL_ev : evLoc yL = y := (hevLoc_alg _).trans (CoordinateRing.evalAlgHom_root _)
      have hcL_ev (a : F) : evLoc (cL a) = a := by rw [hevLoc_alg, AlgHom.commutes]; rfl
      have hlam_emb : emb lamL = (W.toAffine⁄W.toAffine.FunctionField).toAffine.slope
          (genericX W.toAffine) (algebraMap F W.toAffine.FunctionField qx)
          (genericY W.toAffine) (algebraMap F W.toAffine.FunctionField qy) := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne (genericX_ne_algebraMap W.toAffine qx)]
        dsimp only [lamL]
        rw [map_mul, map_sub, hyL_emb, hcL_emb, hinvD_emb, div_eq_mul_inv]
      have hlam_ev : evLoc lamL = W.toAffine.slope x qx y qy := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne (sub_ne_zero.mp hxdiff_ne)]
        dsimp only [lamL]
        rw [map_mul, map_sub, hyL_ev, hcL_ev, hinvD_ev, div_eq_mul_inv]
      have hne_pair : ¬ (x = qx ∧ y = W.toAffine.negY qx qy) := fun h ↦
        hxdiff_ne (sub_eq_zero.mpr h.1)
      have hlx_emb : emb lx = (W.toAffine⁄W.toAffine.FunctionField).toAffine.addX
          (genericX W.toAffine) (algebraMap F W.toAffine.FunctionField qx)
          ((W.toAffine⁄W.toAffine.FunctionField).toAffine.slope
            (genericX W.toAffine) (algebraMap F W.toAffine.FunctionField qx)
            (genericY W.toAffine) (algebraMap F W.toAffine.FunctionField qy)) := by
        simp only [lx, WeierstrassCurve.Affine.addX, map_sub, map_add, map_pow, map_mul,
          hlam_emb, hxL_emb, hcL_emb, WeierstrassCurve.Affine.baseChange,
          WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂]
      have hlx_ev : evLoc lx = W.toAffine.addX x qx (W.toAffine.slope x qx y qy) := by
        simp only [lx, WeierstrassCurve.Affine.addX, map_sub, map_add, map_pow, map_mul,
          hlam_ev, hxL_ev, hcL_ev]
      refine ⟨lx, ly, ?_, ?_, ?_, ?_⟩
      · rw [hQ1_eq, translation_apply_genericX_some]; exact hlx_emb
      · rw [hQ1_eq, translation_apply_genericY_some]
        simp only [ly, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
          WeierstrassCurve.Affine.negY, map_sub, map_mul, map_neg, hlam_emb, hlx_emb,
          hxL_emb, hyL_emb, hcL_emb, WeierstrassCurve.Affine.baseChange,
          WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
        ring
      · change evLoc lx = (Point.some x y hns + Q₀).xCoord
        rw [hQ₀_eq, Point.add_some hne_pair, Point.xCoord_some]
        exact hlx_ev
      · change evLoc ly = (Point.some x y hns + Q₀).yCoord
        rw [hQ₀_eq, Point.add_some hne_pair, Point.yCoord_some]
        simp only [ly, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
          WeierstrassCurve.Affine.negY, map_sub, map_mul, map_neg, hlam_ev, hlx_ev,
          hxL_ev, hyL_ev, hcL_ev]
        ring
  choose lx ly hlx_emb hly_emb hlx_ev hly_ev using hQ_lift
  let cL (a : F) : Localization.Away sF :=
    algebraMap W.toAffine.CoordinateRing _ (algebraMap F W.toAffine.CoordinateRing a)
  have hcL_emb (a : F) : emb (cL a) = algebraMap F W.toAffine.FunctionField a := by
    rw [hemb_alg, ← IsScalarTower.algebraMap_apply F W.toAffine.CoordinateRing]
  have hcL_ev (a : F) : evLoc (cL a) = a := by rw [hevLoc_alg, AlgHom.commutes]; rfl
  let vxL : Localization.Away sF := ∑ Q : Φ, (lx Q - cL Q.1.xCoord)
  let vyL : Localization.Away sF := ∑ Q : Φ, (ly Q - cL Q.1.yCoord)
  have hvx_emb : emb vxL = veluX W.toAffine Φ := by
    dsimp only [vxL]
    rw [veluX_def, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Q _ ↦ by rw [map_sub, hlx_emb, hcL_emb]
  have hvy_emb : emb vyL = veluY W.toAffine Φ := by
    dsimp only [vyL]
    rw [veluY_def, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Q _ ↦ by rw [map_sub, hly_emb, hcL_emb]
  have hvx_ev : evLoc vxL = veluImageX W.toAffine Φ (.some x y hns) := by
    rw [veluImageX_def, map_sum]
    refine Finset.sum_congr rfl fun Q _ ↦ by rw [map_sub, hlx_ev, hcL_ev]
  have hvy_ev : evLoc vyL = veluImageY W.toAffine Φ (.some x y hns) := by
    rw [veluImageY_def, map_sum]
    refine Finset.sum_congr rfl fun Q _ ↦ by rw [map_sub, hly_ev, hcL_ev]
  have hVu_inv : (V⁻¹.u : F) = (V.u : F)⁻¹ := Units.val_inv_eq_inv_val V.u
  let x2L : Localization.Away sF := cL ((V.u : F)⁻¹ ^ 2) * vxL + cL V⁻¹.r
  let y2L : Localization.Away sF :=
    cL ((V.u : F)⁻¹ ^ 3) * vyL + cL ((V.u : F)⁻¹ ^ 2 * V⁻¹.s) * vxL + cL V⁻¹.t
  have hx2_emb : emb x2L = φ.fieldPullback W₂.toAffine.genericX := by
    dsimp only [x2L, φ]
    rw [map_add, map_mul, hcL_emb, hcL_emb, hvx_emb, TauCeti.Isogeny.comp_fieldPullback,
      AlgHom.comp_apply]
    have hvc : (TauCeti.Isogeny.variableChangeIsogeny V hVaff).fieldPullback W₂.toAffine.genericX =
        algebraMap F (veluCurve W.toAffine Φ).toAffine.FunctionField ((V.u : F)⁻¹ ^ 2) *
          (veluCurve W.toAffine Φ).toAffine.genericX +
          algebraMap F (veluCurve W.toAffine Φ).toAffine.FunctionField V⁻¹.r := by
      rw [genericX_def, TauCeti.Isogeny.fieldPullback_algebraMap,
        TauCeti.Isogeny.variableChangeIsogeny_pullback,
        TauCeti.Isogeny.variableChangePullback_apply]
      change algebraMap _ _ ((CoordinateRing.variableChangeEquiv V hVaff).symm
        (AdjoinRoot.of W₂.toAffine.polynomial Polynomial.X)) = _
      rw [CoordinateRing.variableChangeEquiv_symm_of_X]
      simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply F, hVu_inv]
      have hX_eq : algebraMap (veluCurve W.toAffine Φ).toAffine.CoordinateRing
          (veluCurve W.toAffine Φ).toAffine.FunctionField
            (AdjoinRoot.of (veluCurve W.toAffine Φ).toAffine.polynomial Polynomial.X) =
          (veluCurve W.toAffine Φ).toAffine.genericX := by
        rw [← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply F[X]
          (veluCurve W.toAffine Φ).toAffine.CoordinateRing, ← genericX_eq_algebraMap]
      rw [hX_eq]
    rw [hvc, map_add, map_mul, AlgHom.commutes, AlgHom.commutes,
      fieldPullback_veluIsogeny_genericX]
  have hy2_emb : emb y2L = φ.fieldPullback W₂.toAffine.genericY := by
    dsimp only [y2L, φ]
    rw [map_add, map_add, map_mul, map_mul, hcL_emb, hcL_emb, hcL_emb, hvx_emb, hvy_emb,
      TauCeti.Isogeny.comp_fieldPullback, AlgHom.comp_apply]
    have hvc : (TauCeti.Isogeny.variableChangeIsogeny V hVaff).fieldPullback W₂.toAffine.genericY =
        algebraMap F (veluCurve W.toAffine Φ).toAffine.FunctionField ((V.u : F)⁻¹ ^ 3) *
          (veluCurve W.toAffine Φ).toAffine.genericY +
        algebraMap F (veluCurve W.toAffine Φ).toAffine.FunctionField ((V.u : F)⁻¹ ^ 2 * V⁻¹.s) *
          (veluCurve W.toAffine Φ).toAffine.genericX +
        algebraMap F (veluCurve W.toAffine Φ).toAffine.FunctionField V⁻¹.t := by
      rw [genericY_def, TauCeti.Isogeny.fieldPullback_algebraMap,
        TauCeti.Isogeny.variableChangeIsogeny_pullback,
        TauCeti.Isogeny.variableChangePullback_apply]
      change algebraMap _ _ ((CoordinateRing.variableChangeEquiv V hVaff).symm
        (AdjoinRoot.root W₂.toAffine.polynomial)) = _
      rw [CoordinateRing.variableChangeEquiv_symm_root]
      simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply F, hVu_inv]
      have hX_eq : algebraMap (veluCurve W.toAffine Φ).toAffine.CoordinateRing
          (veluCurve W.toAffine Φ).toAffine.FunctionField
            (AdjoinRoot.of (veluCurve W.toAffine Φ).toAffine.polynomial Polynomial.X) =
          (veluCurve W.toAffine Φ).toAffine.genericX := by
        rw [← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply F[X]
          (veluCurve W.toAffine Φ).toAffine.CoordinateRing, ← genericX_eq_algebraMap]
      rw [hX_eq, genericY_def]
      rfl
    simp only [hvc, map_add, map_mul, AlgHom.commutes,
      fieldPullback_veluIsogeny_genericX, fieldPullback_veluIsogeny_genericY]
  have hpt_coords : (φ.toPointHom (.some x y hns)).xCoord = evLoc x2L ∧
      (φ.toPointHom (.some x y hns)).yCoord = evLoc y2L := by
    have hvc_ins : (TauCeti.Isogeny.variableChangeIsogeny V hVaff).inseparableDegree = 1 := by
      have hmul :=
        (TauCeti.Isogeny.variableChangeIsogeny V hVaff).separableDegree_mul_inseparableDegree
      rw [TauCeti.Isogeny.degree_variableChangeIsogeny] at hmul
      exact Nat.eq_one_of_mul_eq_one_left hmul
    have _ : Algebra.IsSeparable
        (TauCeti.Isogeny.variableChangeIsogeny V hVaff).fieldPullback.fieldRange
        (veluCurve W.toAffine Φ).toAffine.FunctionField :=
      (TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable _).mp hvc_ins
    have hvelu_ins : (veluIsogeny W.toAffine Φ).inseparableDegree = 1 :=
      (TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable _).mpr inferInstance
    have _ : Algebra.IsSeparable φ.fieldPullback.fieldRange W.toAffine.FunctionField := by
      rw [← TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable]
      dsimp only [φ]
      rw [TauCeti.Isogeny.inseparableDegree_comp, hvc_ins, hvelu_ins, one_mul]
    have h1 : φ.toPointHom (.some x y hns) =
        (TauCeti.Isogeny.variableChangeIsogeny V hVaff).toPointHom
          ((veluIsogeny W.toAffine Φ).toPointHom (.some x y hns)) := by
      dsimp only [φ]
      rw [← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
        ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.comp_pointMap,
        TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
        TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom]
    rw [h1, veluIsogeny_toPointHom_some W.toAffine Φ hns hnot]
    have hvc_pt := pointMap_variableChangeIsogeny V hV
      (.some (veluImageX W.toAffine Φ (.some x y hns))
        (veluImageY W.toAffine Φ (.some x y hns))
        (nonsingular_veluImage W.toAffine Φ hns hnot))
    rw [TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom] at hvc_pt
    have hpt_eq : (TauCeti.Isogeny.variableChangeIsogeny V hVaff).toPointHom
          (.some (veluImageX W.toAffine Φ (.some x y hns))
            (veluImageY W.toAffine Φ (.some x y hns))
            (nonsingular_veluImage W.toAffine Φ hns hnot)) =
        Equiv.cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) hV)
          ((Point.equivVariableChange (veluCurve W.toAffine Φ).toAffine V).symm
            (.some (veluImageX W.toAffine Φ (.some x y hns))
              (veluImageY W.toAffine Φ (.some x y hns))
              (nonsingular_veluImage W.toAffine Φ hns hnot))) := hvc_pt
    have hx_cast : ∀ {E₁ E₂ : WeierstrassCurve F} (hE : E₁ = E₂) (P : E₁.toAffine.Point),
        (Equiv.cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) hE) P).xCoord =
          P.xCoord := fun hE P ↦ by subst hE; rfl
    have hy_cast : ∀ {E₁ E₂ : WeierstrassCurve F} (hE : E₁ = E₂) (P : E₁.toAffine.Point),
        (Equiv.cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) hE) P).yCoord =
          P.yCoord := fun hE P ↦ by subst hE; rfl
    rw [hpt_eq, hx_cast hV, hy_cast hV, Point.equivVariableChange_symm_some,
      Point.xCoord_some, Point.yCoord_some]
    constructor
    · dsimp only [x2L]
      rw [map_add, map_mul, hcL_ev, hcL_ev, hvx_ev, ← hVu_inv]
    · dsimp only [y2L]
      rw [map_add, map_add, map_mul, map_mul, hcL_ev, hcL_ev, hcL_ev, hvx_ev, hvy_ev, ← hVu_inv]
  have hlocX : algebraMap W.toAffine.CoordinateRing (Localization.Away sF) sF * x2L =
      algebraMap W.toAffine.CoordinateRing (Localization.Away sF)
        (algebraMap F[X] W.toAffine.CoordinateRing N_x) := by
    apply hloc_inj
    rw [map_mul, hemb_alg, hemb_alg, hx2_emb]
    dsimp only [sF]
    rw [← IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing W.toAffine.FunctionField,
      ← IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing W.toAffine.FunctionField,
      algebraMap_eq_aeval_genericX, algebraMap_eq_aeval_genericX]
    exact hFx
  have hlocY : algebraMap W.toAffine.CoordinateRing (Localization.Away sF) sF ^ 2 * y2L =
      algebraMap W.toAffine.CoordinateRing (Localization.Away sF)
        (algebraMap F[X] W.toAffine.CoordinateRing N_y1) *
        algebraMap W.toAffine.CoordinateRing (Localization.Away sF)
          (AdjoinRoot.root W.toAffine.polynomial) +
      algebraMap W.toAffine.CoordinateRing (Localization.Away sF)
        (algebraMap F[X] W.toAffine.CoordinateRing N_y0) := by
    apply hloc_inj
    conv_lhs => rw [map_mul, map_pow, hemb_alg, hy2_emb]
    conv_rhs => rw [map_add, map_mul, hemb_alg, hemb_alg, hemb_alg]
    dsimp only [sF]
    rw [← IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing W.toAffine.FunctionField,
      ← IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing W.toAffine.FunctionField,
      ← IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing W.toAffine.FunctionField,
      algebraMap_eq_aeval_genericX, algebraMap_eq_aeval_genericX, algebraMap_eq_aeval_genericX,
      hroot_emb, ← map_pow]
    exact hFy
  constructor
  · rw [hpt_coords.1]
    have h1 := congrArg evLoc hlocX
    rw [map_mul, hevLoc_alg, hevLoc_alg] at h1
    dsimp only [sF] at h1
    rw [hev_poly, hev_poly] at h1
    exact h1
  · rw [hpt_coords.2]
    have h1 := congrArg evLoc hlocY
    conv_lhs at h1 => rw [map_mul, map_pow, hevLoc_alg]
    conv_rhs at h1 => rw [map_add, map_mul, hevLoc_alg, hevLoc_alg, hevLoc_alg]
    dsimp only [sF] at h1
    rw [hev_poly, hev_poly, hev_poly, CoordinateRing.evalAlgHom_root] at h1
    exact h1

end GenericFiberPresentation

end PaperLib.NumberTheory.Iwasawa.VeluSmoothCover
