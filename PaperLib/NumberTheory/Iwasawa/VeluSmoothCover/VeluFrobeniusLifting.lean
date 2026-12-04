/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.CanonicalSubgroupReduction
public import PaperLib.NumberTheory.Iwasawa.VeluSmoothCover.VeluNoncanonicalReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Surjective
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Roots

/-!
# Frobenius Lifting and Characteristic-`p` Verschiebung Matching

Helper lifting theorems for the canonical characteristic-`p` branch of an integral Velu `p`-isogeny:
1. `velu_canonical_poly_from_point_frob`: deducing valuation-ring integrality and Frobenius
   congruences for `(F_C, N_x, N_{y,1}, N_{y,0})` from pointwise Frobenius reduction.
2. `velu_canonical_point_frob_from_dual_red`: lifting pointwise Verschiebung reduction of the dual
   isogeny to pointwise Frobenius reduction of `φ` using `p`-divisibility on `W_K(K)`.
3. `velu_canonical_match_verschiebung`: identifying a separable char-`p` Velu quotient of degree `p`
   preserving the marked torsion point with Verschiebung over an abstract char-`p` field.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

open IsLocalRing Polynomial TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

open scoped BigOperators WeierstrassCurve

namespace PaperLib.NumberTheory.Iwasawa.VeluSmoothCover

/-! ### Section 1: Canonical Characteristic-`p` Frobenius Branch Integrality -/

section FrobeniusLifting

private lemma eval_coordRing_pow_decomp {F : Type*} [Field F] (W : WeierstrassCurve F)
    {n : ℕ} {A B : F[X]}
    (hY : AdjoinRoot.root W.toAffine.polynomial ^ n =
      algebraMap F[X] W.toAffine.CoordinateRing A * AdjoinRoot.root W.toAffine.polynomial +
        algebraMap F[X] W.toAffine.CoordinateRing B)
    {x y : F} (heq : W.toAffine.Equation x y) :
    y ^ n = A.eval x * y + B.eval x := by
  have hpoly : Polynomial.eval₂ (Polynomial.evalRingHom x) y W.toAffine.polynomial = 0 := by
    rw [WeierstrassCurve.Affine.polynomial]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.coe_evalRingHom,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    have h := (W.toAffine.equation_iff x y).mp heq
    linear_combination h
  have h1 := congrArg (AdjoinRoot.lift (Polynomial.evalRingHom x) y hpoly) hY
  simpa only [map_pow, map_add, map_mul, AdjoinRoot.lift_root, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.lift_of, Polynomial.coe_evalRingHom] using h1

private lemma addSubgroup_eq_of_le_of_natCard_eq {G : Type*} [AddGroup G]
    {H₁ H₂ : AddSubgroup G} [Finite H₁] [Finite H₂] (hle : H₁ ≤ H₂)
    (hcard : Nat.card H₁ = Nat.card H₂) : H₁ = H₂ := by
  classical
  let _ : Fintype H₁ := Fintype.ofFinite H₁
  let _ : Fintype H₂ := Fintype.ofFinite H₂
  let f : H₁ → H₂ := fun x ↦ ⟨x.1, hle x.2⟩
  have hinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : H₂ → G) h)
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]⟩).2
  exact le_antisymm hle fun x hx ↦ by obtain ⟨⟨y, hy⟩, hyx⟩ := hsurj ⟨x, hx⟩; cases hyx; exact hy

private lemma cast_point_zero' {F : Type*} [Field F] {E₁ E₂ : WeierstrassCurve F} (hE : E₁ = E₂) :
    cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) hE) (0 : E₁.toAffine.Point) =
      0 := by
  subst hE; rfl

private lemma cast_point_nsmul' {F : Type*} [Field F] [DecidableEq F]
    {E₁ E₂ : WeierstrassCurve F} (hE : E₁ = E₂) (n : ℕ) (P : E₁.toAffine.Point) :
    cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) hE) (n • P) =
      n • cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) hE) P := by
  subst hE; rfl

private lemma cast_point_add' {F : Type*} [Field F] [DecidableEq F]
    {E₁ E₂ : WeierstrassCurve F} (hE : E₁ = E₂) (P Q : E₁.toAffine.Point) :
    cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) hE) (P + Q) =
      cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) hE) P +
        cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) hE) Q := by
  subst hE; rfl

private lemma cast_point_some' {F : Type*} [Field F] {E₁ E₂ : WeierstrassCurve F}
    (hE : E₁ = E₂) {x y : F} (h₁ : E₁.toAffine.Nonsingular x y)
    (h₂ : E₂.toAffine.Nonsingular x y) :
    cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) hE) (.some x y h₁) =
      .some x y h₂ := by
  subst hE; rfl

private theorem pointMap_relativeFrobeniusIsogeny_eq {F : Type*} [Field F] [DecidableEq F]
    (p : ℕ) [ExpChar F p] (W : WeierstrassCurve.Affine F) [W.IsElliptic] (P : W.Point) :
    (TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.relativeFrobeniusIsogeny p W)).pointMap P =
      WeierstrassCurve.Affine.Point.mapAlong (frobenius F p) (frobenius F p).injective P := by
  rcases P with _ | ⟨a, b, h⟩
  · exact (TauCeti.Isogeny.Hom.pointMap_zero _).trans
      (WeierstrassCurve.Affine.Point.mapAlong_zero _ _).symm
  have _ := expChar_of_injective_algebraMap (algebraMap F W.FunctionField).injective p
  rw [TauCeti.Isogeny.Hom.pointMap_eq_iff, TauCeti.Isogeny.Hom.tautologicalPoint_ofIsogeny,
    ← WeierstrassCurve.Affine.Point.some_coords
      (TauCeti.CoordinatePullback.tautologicalPoint_ne_zero _),
    WeierstrassCurve.Affine.Point.mapAlong_some,
    WeierstrassCurve.Affine.Point.equivBaseChangeSelf_some,
    WeierstrassCurve.Affine.some_sub_baseChange_mem_polePoints_iff,
    WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_some,
    TauCeti.Isogeny.xCoord_tautologicalPoint_relativeFrobeniusIsogeny,
    TauCeti.Isogeny.yCoord_tautologicalPoint_relativeFrobeniusIsogeny,
    frobenius_def, frobenius_def, map_pow, map_pow, ← sub_pow_expChar, ← sub_pow_expChar,
    map_pow, map_pow]
  have hp : p ≠ 0 := expChar_ne_zero F p
  exact ⟨pow_lt_one₀ zero_le
      (WeierstrassCurve.Affine.valuation_pointPlace_genericX_sub_lt_one W h.1) hp,
    pow_lt_one₀ zero_le
      (WeierstrassCurve.Affine.valuation_pointPlace_genericY_sub_lt_one W h.1) hp⟩

theorem reductionHom_some_zero {K Γ₀ : Type*} [Field K] [DecidableEq K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    [DecidableEq (ResidueField v.valuationSubring)]
    (aO bO : v.valuationSubring) (hWO : (WeierstrassCurve.tateNormalForm aO bO).IsElliptic)
    (hbO : IsUnit bO) :
    let O := v.valuationSubring
    let π := residue O
    let W_O := WeierstrassCurve.tateNormalForm aO bO
    let W_K := W_O.baseChange K
    have _ : WeierstrassCurve.IsIntegral O W_K.toAffine := ⟨W_O, rfl⟩
    have hmod : integralModel O W_K.toAffine = W_O :=
      integralModel_baseChange_self (R := O) (K := K) W_O
    have _ : (integralModel O W_K.toAffine).IsElliptic := hmod.symm ▸ hWO
    let W_k := (integralModel O W_K.toAffine).map π
    have hbK : (bO : K) ≠ 0 := (hbO.map (algebraMap O K)).ne_zero
    have hbπ : π bO ≠ 0 := (hbO.map π).ne_zero
    have hWK_tate : W_K = WeierstrassCurve.tateNormalForm (aO : K) (bO : K) :=
      WeierstrassCurve.map_tateNormalForm aO bO (algebraMap O K)
    have hWk_tate : W_k = WeierstrassCurve.tateNormalForm (π aO) (π bO) := by
      rw [show W_k = W_O.map π from congrArg (·.map π) hmod, WeierstrassCurve.map_tateNormalForm]
    integralReductionHom v W_O
        (.some 0 0 (by rw [show W_O.baseChange K = W_K from rfl, hWK_tate]
                       exact WeierstrassCurve.nonsingular_tateNormalForm_zero (aO : K) hbK)) =
      .some 0 0 (by rw [show (integralModel O W_K.toAffine).map π = W_k from rfl, hWk_tate]
                    exact WeierstrassCurve.nonsingular_tateNormalForm_zero (π aO) hbπ) := by
  intro O π W_O W_K _ hmod _ W_k hbK hbπ hWK_tate hWk_tate
  have hns0 : W_K.toAffine.Nonsingular 0 0 :=
    hWK_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (aO : K) hbK
  have hns0_k : W_k.toAffine.Nonsingular 0 0 :=
    hWk_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (π aO) hbπ
  have h0 : π (⟨0, by simp⟩ : O) = 0 := map_zero π
  have hred := WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one v
    (W := W_K.toAffine) hns0 (by simp) (by
      change W_k.toAffine.Nonsingular (π ⟨0, by simp⟩) (π ⟨0, by simp⟩)
      rw [h0]; exact hns0_k)
  change WeierstrassCurve.Affine.Point.reductionHom v (.some 0 0 hns0) = _
  rw [hred]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨map_zero π, map_zero π⟩

private lemma isSeparable_comp_of_inseparableDegree_one {F : Type*} [Field F]
    {E₁ E₂ E₃ : WeierstrassCurve.Affine F}
    (φ : TauCeti.Isogeny E₁ E₂) (ψ : TauCeti.Isogeny E₂ E₃)
    (hφ : φ.inseparableDegree = 1) (hψ : ψ.inseparableDegree = 1) :
    Algebra.IsSeparable (ψ.comp φ).fieldPullback.fieldRange E₁.FunctionField := by
  rw [← TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable,
    TauCeti.Isogeny.inseparableDegree_comp, hψ, hφ, one_mul]

private lemma inseparableDegree_variableChangeIsogeny_eq_one {F : Type*} [Field F]
    {E₁ E₂ : WeierstrassCurve.Affine F}
    (V : VariableChange F) (hV : V • E₁ = E₂) :
    (TauCeti.Isogeny.variableChangeIsogeny V hV).inseparableDegree = 1 := by
  have hmul := (TauCeti.Isogeny.variableChangeIsogeny V hV).separableDegree_mul_inseparableDegree
  rw [TauCeti.Isogeny.degree_variableChangeIsogeny] at hmul
  exact Nat.eq_one_of_mul_eq_one_left hmul

private lemma isSeparable_variableChangeIsogeny {F : Type*} [Field F]
    {E₁ E₂ : WeierstrassCurve.Affine F} (V : VariableChange F) (hV : V • E₁ = E₂) :
    Algebra.IsSeparable (TauCeti.Isogeny.variableChangeIsogeny V hV).fieldPullback.fieldRange
      E₁.FunctionField :=
  (TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable _).mp
    (inseparableDegree_variableChangeIsogeny_eq_one V hV)

theorem velu_canonical_poly_from_point_frob {K Γ₀ : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    [DecidableEq (ResidueField v.valuationSubring)]
    [IsAlgClosed (ResidueField v.valuationSubring)]
    {p : ℕ} [hp : Fact p.Prime] [CharP (ResidueField v.valuationSubring) p]
    (W_O E₀_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic] [E₀_O.IsElliptic]
    [WeierstrassCurve.IsIntegral v.valuationSubring (W_O.baseChange K).toAffine]
    [WeierstrassCurve.IsIntegral v.valuationSubring (E₀_O.baseChange K).toAffine]
    [(integralModel v.valuationSubring (W_O.baseChange K).toAffine).IsElliptic]
    [(integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).IsElliptic]
    (hE₀k_eq_frob :
      (integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).map
        (residue v.valuationSubring) =
      ((integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
        (residue v.valuationSubring)).map (frobenius (ResidueField v.valuationSubring) p))
    (C : AddSubgroup ((W_O.baseChange K).toAffine⁄K).toAffine.Point) [Finite C]
    (hC_can : ∀ Q ∈ C,
      integralReductionHom v W_O
        ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          (W_O.baseChange K).toAffine).symm Q) = 0)
    (V_K : VariableChange K)
    (hV_curve : V_K • WeierstrassCurve.Affine.veluCurve (W_O.baseChange K).toAffine C =
      E₀_O.baseChange K)
    (hred_φ :
      let W_k' := (integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
        (residue v.valuationSubring)
      let φ : TauCeti.Isogeny (W_O.baseChange K).toAffine (E₀_O.baseChange K).toAffine :=
        (TauCeti.Isogeny.variableChangeIsogeny V_K
          (congrArg WeierstrassCurve.toAffine hV_curve)).comp
          (WeierstrassCurve.Affine.veluIsogeny (W_O.baseChange K).toAffine C)
      ∀ R : (W_O.baseChange K).toAffine.Point,
        cast (congrArg (fun E : WeierstrassCurve (ResidueField v.valuationSubring) ↦
          E.toAffine.Point) hE₀k_eq_frob) (integralReductionHom v E₀_O (φ.toPointHom R)) =
        (TauCeti.Isogeny.Hom.ofIsogeny
          (TauCeti.Isogeny.relativeFrobeniusIsogeny p W_k'.toAffine)).pointMap
          (integralReductionHom v W_O R))
    (N_x N_y1 N_y0 : K[X])
    (hNx_monic : N_x.Monic) (hNx_deg : N_x.natDegree = p)
    (hNy1_deg : N_y1.natDegree < 2 * p) (hNy0_deg : N_y0.natDegree < 2 * p)
    (hPres : VeluRationalPres (W_O.baseChange K) (E₀_O.baseChange K) C V_K hV_curve
      (veluDenomPoly (W_O.baseChange K) C V_K) N_x N_y1 N_y0) :
    let O := v.valuationSubring
    let π := residue O
    let ι := algebraMap O K
    let W_k := W_O.map π
    ∃ (F_O N_xO N_y1O N_y0O : Polynomial O),
      F_O.map ι = veluDenomPoly (W_O.baseChange K) C V_K ∧
      IsUnit (F_O.eval 0) ∧
      N_xO.map ι = N_x ∧
      N_y1O.map ι = N_y1 ∧
      N_y0O.map ι = N_y0 ∧
      F_O.map π = 1 ∧
      N_xO.map π = Polynomial.X ^ p ∧
      algebraMap (ResidueField O)[X] W_k.toAffine.CoordinateRing (N_y1O.map π) *
          AdjoinRoot.root W_k.toAffine.polynomial +
        algebraMap (ResidueField O)[X] W_k.toAffine.CoordinateRing (N_y0O.map π) =
          AdjoinRoot.root W_k.toAffine.polynomial ^ p := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  intro O π ι W_k
  let k := ResidueField O
  let W_K := W_O.baseChange K
  let E₀_K := E₀_O.baseChange K
  let W_k' := (integralModel O W_K.toAffine).map π
  let E₀_k' := (integralModel O E₀_K.toAffine).map π
  let eW := WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_K.toAffine
  let φ : TauCeti.Isogeny W_K.toAffine E₀_K.toAffine :=
    (TauCeti.Isogeny.variableChangeIsogeny V_K (congrArg WeierstrassCurve.toAffine hV_curve)).comp
      (WeierstrassCurve.Affine.veluIsogeny W_K.toAffine C)
  have hQ_inv : ∀ Q : {Q : C // Q.1 ≠ 0}, ∃ tQ : O, (tQ : K) = Q.1.1.xCoord⁻¹ ∧ π tQ = 0 := by
    intro Q
    have hQred0 : integralReductionHom v W_O (eW.symm Q.1.1) = 0 := hC_can Q.1.1 Q.1.2
    have hor := (WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff v (eW.symm Q.1.1)).mp hQred0
    have hne : eW.symm Q.1.1 ≠ 0 := fun h0 ↦ Q.2 <| by
      have := congrArg eW h0; simpa using this
    have hgt1 : 1 < v Q.1.1.xCoord := by
      have h1 : 1 < v (eW.symm Q.1.1).xCoord := hor.resolve_left hne
      have hx := WeierstrassCurve.Affine.Point.xCoord_equivBaseChangeSelf W_K.toAffine
        (eW.symm Q.1.1)
      rw [eW.apply_symm_apply] at hx
      rwa [← hx] at h1
    have hlt1 : v Q.1.1.xCoord⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt1
    refine ⟨⟨Q.1.1.xCoord⁻¹, (v.mem_valuationSubring_iff _).mpr hlt1.le⟩, rfl, ?_⟩
    exact (residue_eq_zero_iff _).mpr ((v.mem_maximalIdeal_iff _).mpr hlt1)
  choose tQ htQ_K htQ_π using hQ_inv
  let G_O : Polynomial O :=
    ∏ Q : {Q : C // Q.1 ≠ 0}, (1 - Polynomial.C (tQ Q) * Polynomial.X)
  have hG_π : G_O.map π = 1 := by
    dsimp only [G_O]
    rw [Polynomial.map_prod]
    refine Finset.prod_eq_one fun Q _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, htQ_π Q, map_zero, zero_mul, sub_zero]
  have hG_ev0 : G_O.eval 0 = 1 := by
    dsimp only [G_O]; rw [Polynomial.eval_prod]
    exact Finset.prod_eq_one fun Q _ ↦ by simp
  let F_K : K[X] := veluDenomPoly W_K C V_K
  let c₀ : K := F_K.eval 0
  have hqx_ne : ∀ Q : {Q : C // Q.1 ≠ 0}, Q.1.1.xCoord ≠ 0 := fun Q h0 ↦ by
    have hQred0 : integralReductionHom v W_O (eW.symm Q.1.1) = 0 := hC_can Q.1.1 Q.1.2
    have hne : eW.symm Q.1.1 ≠ 0 := fun hz ↦ Q.2 (by have := congrArg eW hz; simpa using this)
    have hgt1 : 1 < v (eW.symm Q.1.1).xCoord :=
      ((WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff v _).mp hQred0).resolve_left hne
    have hx := WeierstrassCurve.Affine.Point.xCoord_equivBaseChangeSelf W_K.toAffine (eW.symm Q.1.1)
    rw [eW.apply_symm_apply] at hx
    rw [← hx, h0, map_zero] at hgt1; exact not_lt_zero hgt1
  have hc₀_ne : c₀ ≠ 0 := by
    dsimp only [c₀, F_K]
    rw [veluDenomPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    refine mul_ne_zero (pow_ne_zero 2 V_K.u.ne_zero) (Finset.prod_ne_zero_iff.mpr fun Q _ ↦ ?_)
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_ne_zero]
    exact hqx_ne Q
  have hFK_fac : F_K = Polynomial.C c₀ * G_O.map ι := by
    dsimp only [c₀, F_K, G_O]
    rw [veluDenomPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.map_prod, map_mul, mul_assoc]
    congr 1
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun Q _ ↦ ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    change Polynomial.X - Polynomial.C Q.1.1.xCoord =
      Polynomial.C (-Q.1.1.xCoord) * (1 - Polynomial.C (tQ Q : K) * Polynomial.X)
    rw [htQ_K Q, mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, mul_inv_cancel₀ (hqx_ne Q),
      map_neg, map_neg, map_one]
    ring
  let M_x : K[X] := Polynomial.C c₀⁻¹ * N_x
  let M_y1 : K[X] := Polynomial.C (c₀⁻¹ ^ 2) * N_y1
  let M_y0 : K[X] := Polynomial.C (c₀⁻¹ ^ 2) * N_y0
  obtain ⟨xs, y₁, y₂, hxs_inj, -, hy₁_eq, hy₂_def, hdiff_u⟩ :=
    exists_paired_lifts_of_valuationSubring v W_O ∅ (2 * p)
  obtain ⟨A_p, B_p, hAp_deg, hBp_deg, hYp_eq⟩ := exists_coordRing_pow_decomp W_k p hp.out.one_le
  have hp_pos : 0 < p := hp.out.pos
  have hpair_eval : ∀ (i : Fin (2 * p)),
      (∃ vx : O, (vx : K) = M_x.eval (xs i : K) ∧ π vx = π (xs i) ^ p) ∧
      (∃ vy1 : O, (vy1 : K) = M_y1.eval (xs i : K) ∧ π vy1 = A_p.eval (π (xs i))) ∧
      (∃ vy0 : O, (vy0 : K) = M_y0.eval (xs i : K) ∧ π vy0 = B_p.eval (π (xs i))) := fun i ↦ by
    have hpt_val : ∀ (yO : O), W_O.toAffine.Equation (xs i) yO →
        ∃ (zx zy : O),
          (zx : K) = M_x.eval (xs i : K) ∧
          (zy : K) = M_y1.eval (xs i : K) * (yO : K) + M_y0.eval (xs i : K) ∧
          π zx = π (xs i) ^ p ∧
          π zy = π yO ^ p := fun yO hyO ↦ by
      have heqK : W_K.toAffine.Equation (xs i : K) (yO : K) := by
        have hm := hyO.map ι
        rw [WeierstrassCurve.Affine.equation_iff] at hm ⊢
        simpa [W_K, WeierstrassCurve.baseChange, ι] using hm
      have hnsK : W_K.toAffine.Nonsingular (xs i : K) (yO : K) :=
        (W_K.toAffine.equation_iff_nonsingular_of_Δ_ne_zero W_K.isUnit_Δ.ne_zero).mp heqK
      have hvx : v (xs i : K) ≤ 1 := (v.mem_valuationSubring_iff _).mp (xs i).2
      have hns_k' : W_k'.toAffine.Nonsingular (π (xs i)) (π yO) :=
        (WeierstrassCurve.Affine.some_mem_nonsingularReduction_iff v hnsK hvx).mp (by simp)
      have hred_R : integralReductionHom v W_O (.some (xs i : K) (yO : K) hnsK) =
          .some (π (xs i)) (π yO) hns_k' :=
        WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one v hnsK hvx hns_k'
      have hnotC : eW (.some (xs i : K) (yO : K) hnsK) ∉ C := fun hmem ↦ by
        have h0 := hC_can _ hmem
        rw [eW.symm_apply_apply, hred_R] at h0
        cases h0
      have hred_φR := hred_φ (.some (xs i : K) (yO : K) hnsK)
      rw [hred_R, pointMap_relativeFrobeniusIsogeny_eq p W_k'.toAffine,
        WeierstrassCurve.Affine.Point.mapAlong_some] at hred_φR
      have hφR_red_ne : integralReductionHom v E₀_O (φ.toPointHom (.some (xs i : K) (yO : K)
          hnsK)) ≠ 0 := fun h0 ↦ by
        rw [h0, cast_point_zero' hE₀k_eq_frob] at hred_φR
        cases hred_φR
      have hnot_zero :=
        (WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff v _).not.mp hφR_red_ne
      push Not at hnot_zero
      obtain ⟨x2, y2, hns2, hφReq⟩ :=
        WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hnot_zero.1
      have hvx2 : v x2 ≤ 1 := by
        simpa [hφReq, WeierstrassCurve.Affine.Point.xCoord_some] using hnot_zero.2
      have hvy2 : v y2 ≤ 1 :=
        WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one v hns2.1 hvx2
      let x2O : O := ⟨x2, (v.mem_valuationSubring_iff _).mpr hvx2⟩
      let y2O : O := ⟨y2, (v.mem_valuationSubring_iff _).mpr hvy2⟩
      have hns2k : E₀_k'.toAffine.Nonsingular (π x2O) (π y2O) :=
        (WeierstrassCurve.Affine.some_mem_nonsingularReduction_iff v hns2 hvx2).mp (by simp)
      have hred2 : integralReductionHom v E₀_O (φ.toPointHom (.some (xs i : K) (yO : K) hnsK)) =
          .some (π x2O) (π y2O) hns2k := by
        rw [hφReq]
        exact WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one v hns2 hvx2 hns2k
      have hπ2 : π x2O = π (xs i) ^ p ∧ π y2O = π yO ^ p := by
        rw [hred2] at hred_φR
        have hns_cast : (W_k'.map (frobenius k p)).toAffine.Nonsingular (π x2O) (π y2O) :=
          hE₀k_eq_frob ▸ hns2k
        rw [cast_point_some' hE₀k_eq_frob hns2k hns_cast] at hred_φR
        simp only [WeierstrassCurve.Affine.Point.some.injEq, frobenius_def] at hred_φR
        exact hred_φR
      have hev := veluRationalPresentation_eval W_K E₀_K C V_K hV_curve N_x N_y1 N_y0
        hPres.1 hPres.2 hnsK hnotC
      have hGx : ι (G_O.eval (xs i)) = c₀⁻¹ * F_K.eval (xs i : K) := by
        have h1 := congrArg (Polynomial.eval (xs i : K)) hFK_fac
        rw [Polynomial.eval_mul, Polynomial.eval_C] at h1
        change _ = c₀ * ((G_O.map ι).eval (ι (xs i))) at h1
        rw [Polynomial.eval_map_apply] at h1
        change F_K.eval (xs i : K) = c₀ * ι (G_O.eval (xs i)) at h1
        rw [h1, inv_mul_cancel_left₀ hc₀_ne]
      refine ⟨G_O.eval (xs i) * x2O, G_O.eval (xs i) ^ 2 * y2O, ?_, ?_, ?_, ?_⟩
      · change ι (G_O.eval (xs i)) * (x2O : K) = _
        have hx2_eq : (x2O : K) = (φ.toPointHom (.some (xs i : K) (yO : K) hnsK)).xCoord := by
          rw [hφReq, WeierstrassCurve.Affine.Point.xCoord_some]
        rw [hGx, hx2_eq, mul_assoc, hev.1]; simp [M_x]
      · change ι (G_O.eval (xs i)) ^ 2 * (y2O : K) = _
        have hy2_eq : (y2O : K) = (φ.toPointHom (.some (xs i : K) (yO : K) hnsK)).yCoord := by
          rw [hφReq, WeierstrassCurve.Affine.Point.yCoord_some]
        rw [hGx, hy2_eq, mul_pow, mul_assoc, hev.2]
        simp only [M_y1, M_y0, Polynomial.eval_mul, Polynomial.eval_C]; ring
      · rw [map_mul, ← Polynomial.eval_map_apply, hG_π, Polynomial.eval_one, one_mul, hπ2.1]
      · rw [map_mul, map_pow, ← Polynomial.eval_map_apply, hG_π, Polynomial.eval_one, one_pow,
          one_mul, hπ2.2]
    obtain ⟨zx, zy1, hzx, hzy1, hzxπ, hzy1π⟩ := hpt_val (y₁ i) (hy₁_eq i)
    have hy₂_eq : W_O.toAffine.Equation (xs i) (y₂ i) := by
      rw [hy₂_def i]; exact (W_O.toAffine.equation_neg (xs i) (y₁ i)).mpr (hy₁_eq i)
    obtain ⟨_, zy2, _, hzy2, _, hzy2π⟩ := hpt_val (y₂ i) hy₂_eq
    have heqk1 : W_k.toAffine.Equation (π (xs i)) (π (y₁ i)) := by
      simpa [W_k] using (hy₁_eq i).map π
    have heqk2 : W_k.toAffine.Equation (π (xs i)) (π (y₂ i)) := by
      simpa [W_k] using hy₂_eq.map π
    have hpow1 : π (y₁ i) ^ p = A_p.eval (π (xs i)) * π (y₁ i) + B_p.eval (π (xs i)) :=
      eval_coordRing_pow_decomp W_k hYp_eq heqk1
    have hpow2 : π (y₂ i) ^ p = A_p.eval (π (xs i)) * π (y₂ i) + B_p.eval (π (xs i)) :=
      eval_coordRing_pow_decomp W_k hYp_eq heqk2
    obtain ⟨u, hu⟩ := hdiff_u i
    have hinv : ((u⁻¹ : Oˣ) : O) * (y₁ i - y₂ i) = 1 := by rw [← hu]; exact u.inv_mul
    let vy1 : O := (zy1 - zy2) * (u⁻¹ : Oˣ)
    have hvy1 : (vy1 : K) = M_y1.eval (xs i : K) := by
      have hdiff_ne : (y₁ i : K) - (y₂ i : K) ≠ 0 := by
        have h1 : ι (y₁ i - y₂ i) ≠ 0 := by rw [← hu]; exact (u.isUnit.map ι).ne_zero
        rwa [map_sub] at h1
      apply mul_right_cancel₀ hdiff_ne
      have hsub : ι (zy1 - zy2) = M_y1.eval (xs i : K) * ((y₁ i : K) - (y₂ i : K)) := by
        rw [map_sub]; change (zy1 : K) - (zy2 : K) = _; rw [hzy1, hzy2]; ring
      rw [← hsub]
      change ι ((zy1 - zy2) * (u⁻¹ : Oˣ)) * (ι (y₁ i) - ι (y₂ i)) = ι (zy1 - zy2)
      rw [map_mul, mul_assoc, ← map_sub ι, ← map_mul, hinv, map_one, mul_one]
    have hvy1π : π vy1 = A_p.eval (π (xs i)) := by
      have hdiff_ne : π (y₁ i) - π (y₂ i) ≠ 0 := by
        have h1 : π (y₁ i - y₂ i) ≠ 0 := by rw [← hu]; exact (u.isUnit.map π).ne_zero
        rwa [map_sub] at h1
      apply mul_right_cancel₀ hdiff_ne
      have hsub : π (zy1 - zy2) = A_p.eval (π (xs i)) * (π (y₁ i) - π (y₂ i)) := by
        rw [map_sub, hzy1π, hzy2π, hpow1, hpow2]; ring
      dsimp only [vy1]
      rw [← hsub, map_mul, mul_assoc, ← map_sub π, ← map_mul, hinv, map_one, mul_one]
    let vy0 : O := zy1 - vy1 * y₁ i
    have hvy0 : (vy0 : K) = M_y0.eval (xs i : K) := by
      change (zy1 : K) - (vy1 : K) * (y₁ i : K) = _; rw [hzy1, hvy1]; ring
    have hvy0π : π vy0 = B_p.eval (π (xs i)) := by
      dsimp only [vy0]; rw [map_sub, map_mul, hzy1π, hvy1π, hpow1]; ring
    exact ⟨⟨zx, hzx, hzxπ⟩, ⟨vy1, hvy1, hvy1π⟩, ⟨vy0, hvy0, hvy0π⟩⟩
  have hMx_deg : M_x.natDegree < 2 * p :=
    (Polynomial.natDegree_C_mul_le _ _).trans_lt (by omega)
  have hMy1_deg : M_y1.natDegree < 2 * p :=
    (Polynomial.natDegree_C_mul_le _ _).trans_lt hNy1_deg
  have hMy0_deg : M_y0.natDegree < 2 * p :=
    (Polynomial.natDegree_C_mul_le _ _).trans_lt hNy0_deg
  obtain ⟨M_xO, hMxO, hMxO_deg, hMxO_ev⟩ := exists_poly_valuationSubring_of_vandermonde v xs hxs_inj
    M_x hMx_deg fun i ↦ ⟨(hpair_eval i).1.choose, (hpair_eval i).1.choose_spec.1⟩
  obtain ⟨M_y1O, hMy1O, hMy1O_deg, hMy1O_ev⟩ := exists_poly_valuationSubring_of_vandermonde v xs
    hxs_inj M_y1 hMy1_deg fun i ↦ ⟨(hpair_eval i).2.1.choose, (hpair_eval i).2.1.choose_spec.1⟩
  obtain ⟨M_y0O, hMy0O, hMy0O_deg, hMy0O_ev⟩ := exists_poly_valuationSubring_of_vandermonde v xs
    hxs_inj M_y0 hMy0_deg fun i ↦ ⟨(hpair_eval i).2.2.choose, (hpair_eval i).2.2.choose_spec.1⟩
  have hMx_π : M_xO.map π = Polynomial.X ^ p :=
    poly_eq_of_eval_eq_on_fin (fun i ↦ π (xs i)) hxs_inj
      (lt_of_le_of_lt Polynomial.natDegree_map_le hMxO_deg)
      (by rw [Polynomial.natDegree_X_pow]; omega) fun i ↦ by
      rw [Polynomial.eval_map_apply, Polynomial.eval_pow, Polynomial.eval_X,
        ← (hpair_eval i).1.choose_spec.2]
      exact congrArg π (Subtype.ext ((hMxO_ev i).trans (hpair_eval i).1.choose_spec.1.symm))
  have hMy1_π : M_y1O.map π = A_p :=
    poly_eq_of_eval_eq_on_fin (fun i ↦ π (xs i)) hxs_inj
      (lt_of_le_of_lt Polynomial.natDegree_map_le hMy1O_deg) (by omega) fun i ↦ by
      rw [Polynomial.eval_map_apply, ← (hpair_eval i).2.1.choose_spec.2]
      exact congrArg π (Subtype.ext ((hMy1O_ev i).trans (hpair_eval i).2.1.choose_spec.1.symm))
  have hMy0_π : M_y0O.map π = B_p :=
    poly_eq_of_eval_eq_on_fin (fun i ↦ π (xs i)) hxs_inj
      (lt_of_le_of_lt Polynomial.natDegree_map_le hMy0O_deg) (by omega) fun i ↦ by
      rw [Polynomial.eval_map_apply, ← (hpair_eval i).2.2.choose_spec.2]
      exact congrArg π (Subtype.ext ((hMy0O_ev i).trans (hpair_eval i).2.2.choose_spec.1.symm))
  have hMxO_cp_π : π (M_xO.coeff p) = 1 := by
    have h := congrArg (fun q : k[X] ↦ q.coeff p) hMx_π
    simpa [Polynomial.coeff_map, Polynomial.coeff_X_pow_self] using h
  have hMxO_cp_u : IsUnit (M_xO.coeff p) := notMem_maximalIdeal.mp fun hmI ↦
    one_ne_zero (hMxO_cp_π.symm.trans ((residue_eq_zero_iff _).mpr hmI))
  obtain ⟨u₀, hu₀⟩ := hMxO_cp_u
  let c₀O : O := (u₀⁻¹ : Oˣ)
  have hc₀O_val : ι c₀O = c₀ := by
    have h1 : (M_xO.coeff p : K) = c₀⁻¹ := by
      have h := congrArg (fun q : K[X] ↦ q.coeff p) hMxO
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, ← hNx_deg,
        Polynomial.coeff_natDegree, hNx_monic.leadingCoeff, mul_one, hNx_deg] at h
      exact h
    apply mul_left_cancel₀ (inv_ne_zero hc₀_ne)
    rw [inv_mul_cancel₀ hc₀_ne, ← h1, ← hu₀]
    change ι (u₀ : O) * ι (u₀⁻¹ : Oˣ) = 1
    rw [← map_mul, u₀.mul_inv, map_one]
  have hc₀O_π : π c₀O = 1 := by
    have h1 : π (u₀ : O) * π c₀O = 1 := by
      rw [← map_mul]; change π ((u₀ : O) * (u₀⁻¹ : Oˣ)) = 1; rw [u₀.mul_inv, map_one]
    rw [hu₀, hMxO_cp_π, one_mul] at h1; exact h1
  let F_O : Polynomial O := Polynomial.C c₀O * G_O
  let N_xO : Polynomial O := Polynomial.C c₀O * M_xO
  let N_y1O : Polynomial O := Polynomial.C (c₀O ^ 2) * M_y1O
  let N_y0O : Polynomial O := Polynomial.C (c₀O ^ 2) * M_y0O
  refine ⟨F_O, N_xO, N_y1O, N_y0O, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [F_O]; rw [Polynomial.map_mul, Polynomial.map_C, hc₀O_val, ← hFK_fac]
  · dsimp only [F_O]
    rw [Polynomial.eval_mul, Polynomial.eval_C, hG_ev0, mul_one]
    exact u₀⁻¹.isUnit
  · dsimp only [N_xO]
    rw [Polynomial.map_mul, Polynomial.map_C, hMxO, hc₀O_val]
    dsimp only [M_x]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc₀_ne, map_one, one_mul]
  · dsimp only [N_y1O]
    rw [Polynomial.map_mul, Polynomial.map_C, hMy1O, map_pow, hc₀O_val]
    dsimp only [M_y1]
    rw [← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel₀ hc₀_ne, one_pow, map_one, one_mul]
  · dsimp only [N_y0O]
    rw [Polynomial.map_mul, Polynomial.map_C, hMy0O, map_pow, hc₀O_val]
    dsimp only [M_y0]
    rw [← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel₀ hc₀_ne, one_pow, map_one, one_mul]
  · dsimp only [F_O]
    rw [Polynomial.map_mul, Polynomial.map_C, hc₀O_π, map_one, one_mul, hG_π]
  · dsimp only [N_xO]
    rw [Polynomial.map_mul, Polynomial.map_C, hc₀O_π, map_one, one_mul, hMx_π]
  · have h1 : N_y1O.map π = A_p := by
      dsimp only [N_y1O]
      rw [Polynomial.map_mul, Polynomial.map_C, map_pow, hc₀O_π, one_pow, map_one, one_mul, hMy1_π]
    have h0 : N_y0O.map π = B_p := by
      dsimp only [N_y0O]
      rw [Polynomial.map_mul, Polynomial.map_C, map_pow, hc₀O_π, one_pow, map_one, one_mul, hMy0_π]
    rw [h1, h0, hYp_eq]

private lemma velu_canonical_dual_red_out {K Γ₀ : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [DecidableEq K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    [DecidableEq (ResidueField v.valuationSubring)]
    [IsAlgClosed (ResidueField v.valuationSubring)]
    (W_O E₀_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic] [E₀_O.IsElliptic]
    [WeierstrassCurve.IsIntegral v.valuationSubring (W_O.baseChange K).toAffine]
    [WeierstrassCurve.IsIntegral v.valuationSubring (E₀_O.baseChange K).toAffine]
    [(integralModel v.valuationSubring (W_O.baseChange K).toAffine).IsElliptic]
    [(integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).IsElliptic]
    (ψ : TauCeti.Isogeny (E₀_O.baseChange K).toAffine (W_O.baseChange K).toAffine)
    [Finite ψ.ker]
    (U_O : VariableChange v.valuationSubring)
    (hU_curve : (U_O.map (algebraMap v.valuationSubring K)) •
      WeierstrassCurve.Affine.veluCurve (E₀_O.baseChange K).toAffine ψ.ker =
      W_O.baseChange K)
    (hU_comp : (TauCeti.Isogeny.variableChangeIsogeny (U_O.map (algebraMap v.valuationSubring K))
        (congrArg WeierstrassCurve.toAffine hU_curve)).comp
        (WeierstrassCurve.Affine.veluIsogeny (E₀_O.baseChange K).toAffine ψ.ker) = ψ)
    (C_k : AddSubgroup (((integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).map
      (residue v.valuationSubring)).toAffine⁄(ResidueField v.valuationSubring)).toAffine.Point)
    [Finite C_k]
    (hψ_bij' :
      Set.BijOn (integralReductionHom v E₀_O)
        ((ψ.ker.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          (E₀_O.baseChange K).toAffine).toAddMonoidHom : AddSubgroup _) : Set _)
        ((C_k.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          ((integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).map
            (residue v.valuationSubring)).toAffine).toAddMonoidHom : AddSubgroup _) : Set _))
    (hUk_curve : (U_O.map (residue v.valuationSubring)) •
      WeierstrassCurve.Affine.veluCurve
        ((integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).map
          (residue v.valuationSubring)).toAffine C_k =
      (integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
        (residue v.valuationSubring))
    (hψk_ker :
      ((TauCeti.Isogeny.variableChangeIsogeny (U_O.map (residue v.valuationSubring))
          (congrArg WeierstrassCurve.toAffine hUk_curve)).comp
        (WeierstrassCurve.Affine.veluIsogeny
          ((integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).map
            (residue v.valuationSubring)).toAffine C_k)).ker = C_k)
    (Q : (E₀_O.baseChange K).toAffine.Point)
    (hQnot : (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
      ((integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).map
        (residue v.valuationSubring)).toAffine) (integralReductionHom v E₀_O Q) ∉ C_k) :
    let ψ_k := (TauCeti.Isogeny.variableChangeIsogeny (U_O.map (residue v.valuationSubring))
        (congrArg WeierstrassCurve.toAffine hUk_curve)).comp
      (WeierstrassCurve.Affine.veluIsogeny
        ((integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).map
          (residue v.valuationSubring)).toAffine C_k)
    integralReductionHom v W_O ((TauCeti.Isogeny.Hom.ofIsogeny ψ).pointMap Q) =
      (TauCeti.Isogeny.Hom.ofIsogeny ψ_k).pointMap (integralReductionHom v E₀_O Q) := by
  classical
  let O := v.valuationSubring; let π := residue O; let ι := algebraMap O K
  let k := ResidueField O; let W_K := W_O.baseChange K; let E₀_K := E₀_O.baseChange K
  let W_k' := (integralModel O W_K.toAffine).map π
  let E₀_k' := (integralModel O E₀_K.toAffine).map π
  let eE₀ := WeierstrassCurve.Affine.Point.equivBaseChangeSelf E₀_K.toAffine
  let U := U_O.map ι
  let U_k := U_O.map π
  let _ : Fintype ψ.ker := Fintype.ofFinite ψ.ker
  let _ : Fintype C_k := Fintype.ofFinite C_k
  intro ψ_k
  have _ : CharZero E₀_K.toAffine.FunctionField :=
    charZero_of_injective_algebraMap (algebraMap K E₀_K.toAffine.FunctionField).injective
  have _ : Algebra.IsSeparable ψ.fieldPullback.fieldRange E₀_K.toAffine.FunctionField :=
    inferInstance
  have _ : Algebra.IsSeparable ((TauCeti.Isogeny.variableChangeIsogeny U
      (congrArg WeierstrassCurve.toAffine hU_curve)).comp
      (WeierstrassCurve.Affine.veluIsogeny E₀_K.toAffine ψ.ker)).fieldPullback.fieldRange
      E₀_K.toAffine.FunctionField := inferInstance
  have _ : Algebra.IsSeparable ψ_k.fieldPullback.fieldRange E₀_k'.toAffine.FunctionField :=
    isSeparable_comp_of_inseparableDegree_one _ _
      ((TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable _).mpr inferInstance)
      (inseparableDegree_variableChangeIsogeny_eq_one U_k _)
  rw [TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom ψ,
    TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom ψ_k]
  have hQ_notK : eE₀ Q ∉ ψ.ker := fun hm ↦ hQnot (hψ_bij'.mapsTo hm)
  have hQred_ne : integralReductionHom v E₀_O Q ≠ 0 := fun h0 ↦ hQnot (by
    rw [h0, map_zero]; exact C_k.zero_mem)
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hQred_ne (by rw [h0, map_zero])
  obtain ⟨qx, qy, hnsQ, hQeq⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hQ_ne
  obtain ⟨qkx, qky, hnsQk, hQkeq⟩ :=
    WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hQred_ne
  obtain ⟨vxO, vyO, hvxK, hvyK, hvxπ, hvyπ⟩ :=
    veluImage_noncanonical_reduction v E₀_O ψ.ker C_k hψ_bij' Q hQnot
  let x2O : O := ((U_O⁻¹.u : O) ^ 2) * vxO + U_O⁻¹.r
  let y2O : O := ((U_O⁻¹.u : O) ^ 3) * vyO + ((U_O⁻¹.u : O) ^ 2) * U_O⁻¹.s * vxO + U_O⁻¹.t
  have hψQ_eq : ψ.toPointHom Q = ((TauCeti.Isogeny.variableChangeIsogeny U
      (congrArg WeierstrassCurve.toAffine hU_curve)).comp
      (WeierstrassCurve.Affine.veluIsogeny E₀_K.toAffine ψ.ker)).toPointHom Q := by
    have h := congrArg (fun f : TauCeti.Isogeny E₀_K.toAffine W_K.toAffine ↦
      (TauCeti.Isogeny.Hom.ofIsogeny f).pointMap Q) hU_comp
    simpa only [TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom] using h.symm
  have hcoordsK := velu_variableChange_toPointHom_coords ψ.ker U hU_curve hnsQ (hQeq ▸ hQ_notK)
  have hcoordsk := velu_variableChange_toPointHom_coords C_k U_k hUk_curve hnsQk
    (hQkeq ▸ hQnot)
  have hψQ_ne : ψ.toPointHom Q ≠ 0 := fun h0 ↦ hQ_notK <| by
    exact (TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero ψ Q).mpr h0
  obtain ⟨rx, ry, hnsR, hReq⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hψQ_ne
  have hrx : rx = (x2O : K) := by
    have h := hcoordsK.1
    have hUinv : U⁻¹ = U_O⁻¹.map ι := (_root_.map_inv (VariableChange.mapHom ι) U_O).symm
    rw [← hQeq, ← hψQ_eq, hReq, WeierstrassCurve.Affine.Point.xCoord_some, ← hvxK, hUinv] at h
    have hu : ((U_O⁻¹.map ι).u : K) = ((U_O⁻¹.u : O) : K) := rfl
    have hr : (U_O⁻¹.map ι).r = (U_O⁻¹.r : K) := rfl
    rw [hu, hr] at h
    exact h.trans (by
      change _ = ι x2O
      simp only [x2O, map_add, map_mul, map_pow]; rfl)
  have hry : ry = (y2O : K) := by
    have h := hcoordsK.2
    have hUinv : U⁻¹ = U_O⁻¹.map ι := (_root_.map_inv (VariableChange.mapHom ι) U_O).symm
    rw [← hQeq, ← hψQ_eq, hReq, WeierstrassCurve.Affine.Point.yCoord_some, ← hvxK, ← hvyK,
      hUinv] at h
    have hu : ((U_O⁻¹.map ι).u : K) = ((U_O⁻¹.u : O) : K) := rfl
    have hs : (U_O⁻¹.map ι).s = (U_O⁻¹.s : K) := rfl
    have ht : (U_O⁻¹.map ι).t = (U_O⁻¹.t : K) := rfl
    rw [hu, hs, ht] at h
    exact h.trans (by
      change _ = ι y2O
      simp only [y2O, map_add, map_mul, map_pow]; rfl)
  have hvx : v rx ≤ 1 := hrx ▸ (v.mem_valuationSubring_iff _).mp x2O.2
  have hns_rk : W_k'.toAffine.Nonsingular (π ⟨rx, (v.mem_valuationSubring_iff _).mpr hvx⟩)
      (π ⟨ry, (v.mem_valuationSubring_iff _).mpr
        (WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one v hnsR.1 hvx)⟩) := by
    refine (W_k'.toAffine.equation_iff_nonsingular_of_Δ_ne_zero W_k'.isUnit_Δ.ne_zero).mp ?_
    have hmodW : integralModel O W_K.toAffine = W_O :=
      integralModel_baseChange_self (R := O) (K := K) W_O
    have h1 : W_O.toAffine.Equation ⟨rx, (v.mem_valuationSubring_iff _).mpr hvx⟩
        ⟨ry, (v.mem_valuationSubring_iff _).mpr
          (WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one v hnsR.1 hvx)⟩ := by
      have hK := hnsR.1
      rw [WeierstrassCurve.Affine.equation_iff] at hK ⊢
      exact FaithfulSMul.algebraMap_injective O K (by
        simp only [map_add, map_mul, map_pow]
        exact hK)
    rw [show W_k' = W_O.map π from congrArg (·.map π) hmodW]
    exact h1.map π
  have hredR : integralReductionHom v W_O (ψ.toPointHom Q) =
      .some (π x2O) (π y2O) (by
        have h1 : (⟨rx, (v.mem_valuationSubring_iff _).mpr hvx⟩ : O) = x2O := Subtype.ext hrx
        have h2 : (⟨ry, (v.mem_valuationSubring_iff _).mpr
            (WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one v hnsR.1 hvx)⟩ :
            O) = y2O := Subtype.ext hry
        rwa [← h1, ← h2]) := by
    rw [hReq]
    change WeierstrassCurve.Affine.Point.reductionHom v (.some rx ry hnsR) = _
    rw [WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one v hnsR hvx hns_rk]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨congrArg π (Subtype.ext hrx), congrArg π (Subtype.ext hry)⟩
  have hψk_ne : ψ_k.toPointHom (integralReductionHom v E₀_O Q) ≠ 0 := fun h0 ↦ hQnot <| by
    rw [← hψk_ker]; exact (TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero ψ_k _).mpr h0
  obtain ⟨skx, sky, hnsSk, hSkeq⟩ :=
    WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hψk_ne
  have hskx : skx = π x2O := by
    have h := hcoordsk.1
    have hUkinv : U_k⁻¹ = U_O⁻¹.map π := (_root_.map_inv (VariableChange.mapHom π) U_O).symm
    rw [← hQkeq, hSkeq, WeierstrassCurve.Affine.Point.xCoord_some, ← hvxπ, hUkinv] at h
    have hu : ((U_O⁻¹.map π).u : k) = π (U_O⁻¹.u : O) := rfl
    have hr : (U_O⁻¹.map π).r = π U_O⁻¹.r := rfl
    rw [hu, hr] at h
    simpa only [x2O, map_add, map_mul, map_pow] using h
  have hsky : sky = π y2O := by
    have h := hcoordsk.2
    have hUkinv : U_k⁻¹ = U_O⁻¹.map π := (_root_.map_inv (VariableChange.mapHom π) U_O).symm
    rw [← hQkeq, hSkeq, WeierstrassCurve.Affine.Point.yCoord_some, ← hvxπ, ← hvyπ, hUkinv] at h
    have hu : ((U_O⁻¹.map π).u : k) = π (U_O⁻¹.u : O) := rfl
    have hs : (U_O⁻¹.map π).s = π U_O⁻¹.s := rfl
    have ht : (U_O⁻¹.map π).t = π U_O⁻¹.t := rfl
    rw [hu, hs, ht] at h
    simpa only [y2O, map_add, map_mul, map_pow] using h
  rw [hredR, hSkeq]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hskx.symm, hsky.symm⟩

/-- Pointwise reduction of a canonical `p`-isogeny `φ` to relative Frobenius `F_p`, deduced from
the non-canonical reduction of its dual `ψ = φ.dual` to Verschiebung `V_p` and `p`-divisibility of
`W_K(K)`. -/
theorem velu_canonical_point_frob_from_dual_red {K Γ₀ : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [DecidableEq K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    [DecidableEq (ResidueField v.valuationSubring)]
    [IsAlgClosed (ResidueField v.valuationSubring)]
    {p : ℕ} [hp : Fact p.Prime] [CharP (ResidueField v.valuationSubring) p]
    (W_O E₀_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic] [E₀_O.IsElliptic]
    [WeierstrassCurve.IsIntegral v.valuationSubring (W_O.baseChange K).toAffine]
    [WeierstrassCurve.IsIntegral v.valuationSubring (E₀_O.baseChange K).toAffine]
    [(integralModel v.valuationSubring (W_O.baseChange K).toAffine).IsElliptic]
    [(integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).IsElliptic]
    (hE₀k_eq_frob :
      (integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).map
        (residue v.valuationSubring) =
      ((integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
        (residue v.valuationSubring)).map (frobenius (ResidueField v.valuationSubring) p))
    (φ : TauCeti.Isogeny (W_O.baseChange K).toAffine (E₀_O.baseChange K).toAffine)
    (hφ_deg : φ.degree = p) [Finite φ.dual.ker]
    (U_O : VariableChange v.valuationSubring)
    (hU_curve : (U_O.map (algebraMap v.valuationSubring K)) •
      WeierstrassCurve.Affine.veluCurve (E₀_O.baseChange K).toAffine φ.dual.ker =
      W_O.baseChange K)
    (hU_comp : (TauCeti.Isogeny.variableChangeIsogeny (U_O.map (algebraMap v.valuationSubring K))
        (congrArg WeierstrassCurve.toAffine hU_curve)).comp
        (WeierstrassCurve.Affine.veluIsogeny (E₀_O.baseChange K).toAffine φ.dual.ker) = φ.dual)
    (C_k : AddSubgroup (((integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).map
      (residue v.valuationSubring)).toAffine⁄(ResidueField v.valuationSubring)).toAffine.Point)
    [Finite C_k]
    (hCk_comap : C_k.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
      ((integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).map
        (residue v.valuationSubring)).toAffine).toAddMonoidHom =
      AddSubgroup.torsionBy ((integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).map
        (residue v.valuationSubring)).toAffine.Point (p : ℤ))
    (hψ_bij' :
      Set.BijOn (integralReductionHom v E₀_O)
        ((φ.dual.ker.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          (E₀_O.baseChange K).toAffine).toAddMonoidHom : AddSubgroup _) : Set _)
        ((C_k.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          ((integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).map
            (residue v.valuationSubring)).toAffine).toAddMonoidHom : AddSubgroup _) : Set _))
    (hUk_curve : (U_O.map (residue v.valuationSubring)) •
      WeierstrassCurve.Affine.veluCurve
        ((integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).map
          (residue v.valuationSubring)).toAffine C_k =
      (integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
        (residue v.valuationSubring))
    (hψk_ker :
      ((TauCeti.Isogeny.variableChangeIsogeny (U_O.map (residue v.valuationSubring))
          (congrArg WeierstrassCurve.toAffine hUk_curve)).comp
        (WeierstrassCurve.Affine.veluIsogeny
          ((integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).map
            (residue v.valuationSubring)).toAffine C_k)).ker = C_k)
    (hψk_eq_Vp' :
      let W_k' := (integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
        (residue v.valuationSubring)
      let E₀_k' := (integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).map
        (residue v.valuationSubring)
      let vc1 : TauCeti.Isogeny E₀_k'.toAffine
          (W_k'.map (frobenius (ResidueField v.valuationSubring) p)).toAffine :=
        TauCeti.Isogeny.variableChangeIsogeny 1 (by
          rw [one_smul]; exact congrArg WeierstrassCurve.toAffine hE₀k_eq_frob)
      ∀ Q : E₀_k'.toAffine.Point,
        (TauCeti.Isogeny.Hom.ofIsogeny ((TauCeti.Isogeny.variableChangeIsogeny
            (U_O.map (residue v.valuationSubring))
            (congrArg WeierstrassCurve.toAffine hUk_curve)).comp
          (WeierstrassCurve.Affine.veluIsogeny E₀_k'.toAffine C_k))).pointMap Q =
        (TauCeti.Isogeny.Hom.ofIsogeny
          ((TauCeti.Isogeny.verschiebungIsogeny p W_k'.toAffine).comp vc1)).pointMap Q)
    (hVp'_ker :
      let W_k' := (integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
        (residue v.valuationSubring)
      let E₀_k' := (integralModel v.valuationSubring (E₀_O.baseChange K).toAffine).map
        (residue v.valuationSubring)
      let vc1 : TauCeti.Isogeny E₀_k'.toAffine
          (W_k'.map (frobenius (ResidueField v.valuationSubring) p)).toAffine :=
        TauCeti.Isogeny.variableChangeIsogeny 1 (by
          rw [one_smul]; exact congrArg WeierstrassCurve.toAffine hE₀k_eq_frob)
      ((TauCeti.Isogeny.verschiebungIsogeny p W_k'.toAffine).comp vc1).ker = C_k)
    (hWk'_ord : ((integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
      (residue v.valuationSubring)).IsOrdinary p) :
    ∀ R : (W_O.baseChange K).toAffine.Point,
      cast (congrArg (fun E : WeierstrassCurve (ResidueField v.valuationSubring) ↦
        E.toAffine.Point) hE₀k_eq_frob) (integralReductionHom v E₀_O (φ.toPointHom R)) =
      (TauCeti.Isogeny.Hom.ofIsogeny
        (TauCeti.Isogeny.relativeFrobeniusIsogeny p
          ((integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
            (residue v.valuationSubring)).toAffine)).pointMap
        (integralReductionHom v W_O R) := by
  classical
  let O := v.valuationSubring; let π := residue O; let ι := algebraMap O K
  let k := ResidueField O; let W_K := W_O.baseChange K; let E₀_K := E₀_O.baseChange K
  let W_k' := (integralModel O W_K.toAffine).map π
  let E₀_k' := (integralModel O E₀_K.toAffine).map π
  let eE₀ := WeierstrassCurve.Affine.Point.equivBaseChangeSelf E₀_K.toAffine
  let eE₀k := WeierstrassCurve.Affine.Point.equivBaseChangeSelf E₀_k'.toAffine
  let _ : Fintype C_k := Fintype.ofFinite C_k
  let U := U_O.map ι
  let U_k := U_O.map π
  let ψ := φ.dual
  let _ : Fintype ψ.ker := Fintype.ofFinite ψ.ker
  have _ : CharZero W_K.toAffine.FunctionField :=
    charZero_of_injective_algebraMap (algebraMap K W_K.toAffine.FunctionField).injective
  have _ : CharZero E₀_K.toAffine.FunctionField :=
    charZero_of_injective_algebraMap (algebraMap K E₀_K.toAffine.FunctionField).injective
  have _ : Algebra.IsSeparable φ.fieldPullback.fieldRange W_K.toAffine.FunctionField :=
    inferInstance
  have _ : Algebra.IsSeparable ψ.fieldPullback.fieldRange E₀_K.toAffine.FunctionField :=
    inferInstance
  have _ : Algebra.IsSeparable ((TauCeti.Isogeny.variableChangeIsogeny U
      (congrArg WeierstrassCurve.toAffine hU_curve)).comp
      (WeierstrassCurve.Affine.veluIsogeny E₀_K.toAffine ψ.ker)).fieldPullback.fieldRange
      E₀_K.toAffine.FunctionField := inferInstance
  let ψ_k : TauCeti.Isogeny E₀_k'.toAffine W_k'.toAffine :=
    (TauCeti.Isogeny.variableChangeIsogeny U_k (congrArg WeierstrassCurve.toAffine hUk_curve)).comp
      (WeierstrassCurve.Affine.veluIsogeny E₀_k'.toAffine C_k)
  let V_p : TauCeti.Isogeny (W_k'.map (frobenius k p)).toAffine W_k'.toAffine :=
    TauCeti.Isogeny.verschiebungIsogeny p W_k'.toAffine
  let F_p : TauCeti.Isogeny W_k'.toAffine (W_k'.map (frobenius k p)).toAffine :=
    TauCeti.Isogeny.relativeFrobeniusIsogeny p W_k'.toAffine
  have h1_eq : (1 : VariableChange k) • E₀_k'.toAffine = (W_k'.map (frobenius k p)).toAffine := by
    rw [one_smul]; exact congrArg WeierstrassCurve.toAffine hE₀k_eq_frob
  let vc1 : TauCeti.Isogeny E₀_k'.toAffine (W_k'.map (frobenius k p)).toAffine :=
    TauCeti.Isogeny.variableChangeIsogeny 1 h1_eq
  let V_p' : TauCeti.Isogeny E₀_k'.toAffine W_k'.toAffine := V_p.comp vc1
  have hVp_sep : Algebra.IsSeparable V_p.fieldPullback.fieldRange
      (W_k'.map (frobenius k p)).toAffine.FunctionField :=
    (W_k'.isOrdinary_iff_isSeparable_verschiebungIsogeny p hp.out).mp hWk'_ord
  have _ : Algebra.IsSeparable V_p'.fieldPullback.fieldRange E₀_k'.toAffine.FunctionField :=
    isSeparable_comp_of_inseparableDegree_one vc1 V_p
      (inseparableDegree_variableChangeIsogeny_eq_one 1 h1_eq)
      ((TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable V_p).mpr hVp_sep)
  have _ : Algebra.IsSeparable ψ_k.fieldPullback.fieldRange E₀_k'.toAffine.FunctionField :=
    isSeparable_comp_of_inseparableDegree_one _ _
      ((TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable _).mpr inferInstance)
      (inseparableDegree_variableChangeIsogeny_eq_one U_k _)
  have hvc1_pt : ∀ Q : E₀_k'.toAffine.Point,
      (TauCeti.Isogeny.Hom.ofIsogeny vc1).pointMap Q =
        cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point) hE₀k_eq_frob) Q := fun Q ↦ by
    rw [pointMap_variableChangeIsogeny (1 : VariableChange k)
      (by rw [one_smul]; exact hE₀k_eq_frob)]
    have h1 : (WeierstrassCurve.Affine.Point.equivVariableChange E₀_k'.toAffine 1).symm Q =
        cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point)
          (one_smul _ E₀_k').symm) Q := by
      apply (WeierstrassCurve.Affine.Point.equivVariableChange E₀_k'.toAffine 1).injective
      rw [Equiv.apply_symm_apply, WeierstrassCurve.Affine.Point.equivVariableChange_one, cast_cast]
      rfl
    rw [h1, cast_cast]
  have hred_ψ_out : ∀ Q : E₀_K.toAffine.Point, eE₀k (integralReductionHom v E₀_O Q) ∉ C_k →
      integralReductionHom v W_O (ψ.toPointHom Q) =
        V_p'.toPointHom (integralReductionHom v E₀_O Q) := fun Q hQnot ↦ by
    rw [← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom ψ,
      ← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom V_p', ← hψk_eq_Vp']
    exact velu_canonical_dual_red_out v W_O E₀_O ψ U_O hU_curve hU_comp C_k hψ_bij' hUk_curve
      hψk_ker Q hQnot
  have hred_ψ : ∀ Q : E₀_K.toAffine.Point,
      integralReductionHom v W_O (ψ.toPointHom Q) =
        V_p'.toPointHom (integralReductionHom v E₀_O Q) := fun Q ↦ by
    let Qk := integralReductionHom v E₀_O Q
    let bad : Finset k := (Finset.univ.image fun T : C_k ↦ T.1.xCoord) ∪
      (Finset.univ.image fun T : C_k ↦ (eE₀k.symm T.1 - Qk).xCoord)
    obtain ⟨xs, y₁, _, _, hxs_notBad, hy₁_eq, -, -⟩ :=
      exists_paired_lifts_of_valuationSubring v E₀_O bad 1
    have heqA : E₀_K.toAffine.Equation (xs 0 : K) (y₁ 0 : K) := (hy₁_eq 0).map ι
    have hnsA : E₀_K.toAffine.Nonsingular (xs 0 : K) (y₁ 0 : K) :=
      (E₀_K.toAffine.equation_iff_nonsingular_of_Δ_ne_zero E₀_K.isUnit_Δ.ne_zero).mp heqA
    let A : E₀_K.toAffine.Point := .some (xs 0 : K) (y₁ 0 : K) hnsA
    have hvxA : v (xs 0 : K) ≤ 1 := (v.mem_valuationSubring_iff _).mp (xs 0).2
    have hnsAk : E₀_k'.toAffine.Nonsingular (π (xs 0)) (π (y₁ 0)) := by
      refine (E₀_k'.toAffine.equation_iff_nonsingular_of_Δ_ne_zero E₀_k'.isUnit_Δ.ne_zero).mp ?_
      have hmodE : integralModel O E₀_K.toAffine = E₀_O :=
        integralModel_baseChange_self (R := O) (K := K) E₀_O
      rw [show E₀_k' = E₀_O.map π from congrArg (·.map π) hmodE]
      exact (hy₁_eq 0).map π
    have hredA : integralReductionHom v E₀_O A = .some (π (xs 0)) (π (y₁ 0)) hnsAk :=
      WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one v hnsA hvxA hnsAk
    have hA_not : eE₀k (integralReductionHom v E₀_O A) ∉ C_k := fun hmem ↦ hxs_notBad 0 <|
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨eE₀k (integralReductionHom v E₀_O A), hmem⟩,
        Finset.mem_univ _, by
        rw [WeierstrassCurve.Affine.Point.xCoord_equivBaseChangeSelf, hredA,
          WeierstrassCurve.Affine.Point.xCoord_some]⟩)
    have hAQ_not : eE₀k (integralReductionHom v E₀_O (A + Q)) ∉ C_k := fun hmem ↦ hxs_notBad 0 <|
      Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨⟨eE₀k (integralReductionHom v E₀_O (A + Q)), hmem⟩, Finset.mem_univ _, by
        have hsub : eE₀k.symm (eE₀k (integralReductionHom v E₀_O (A + Q))) - Qk =
            integralReductionHom v E₀_O A := by
          rw [eE₀k.symm_apply_apply, map_add]; abel
        rw [hsub, hredA, WeierstrassCurve.Affine.Point.xCoord_some]⟩)
    have h1 := hred_ψ_out (A + Q) hAQ_not
    have h2 := hred_ψ_out A hA_not
    have hsub1 : ψ.toPointHom Q = ψ.toPointHom (A + Q) - ψ.toPointHom A := by rw [map_add]; abel
    rw [hsub1, map_sub, h1, h2, ← map_sub, ← map_sub]; congr 2; abel
  have hp_kill : ∀ R : W_K.toAffine.Point,
      p • (integralReductionHom v E₀_O (φ.toPointHom R) -
        cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point) hE₀k_eq_frob.symm)
          ((TauCeti.Isogeny.Hom.ofIsogeny F_p).pointMap (integralReductionHom v W_O R))) = 0 :=
    fun R ↦ by
    have hVp_eq : V_p'.toPointHom (integralReductionHom v E₀_O (φ.toPointHom R)) =
        V_p'.toPointHom (cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point)
          hE₀k_eq_frob.symm)
          ((TauCeti.Isogeny.Hom.ofIsogeny F_p).pointMap (integralReductionHom v W_O R))) := by
      rw [← hred_ψ (φ.toPointHom R)]
      have hψφ : ψ.toPointHom (φ.toPointHom R) = p • R := by
        rw [← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom ψ,
          ← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom φ,
          TauCeti.Isogeny.pointMap_dual_pointMap, hφ_deg]
      rw [hψφ, map_nsmul, ← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom V_p']
      dsimp only [V_p']
      rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.comp_pointMap,
        hvc1_pt, cast_cast, cast_eq,
        TauCeti.Isogeny.pointMap_verschiebungIsogeny_pointMap_relativeFrobeniusIsogeny p
          W_k'.toAffine]
    have hker : eE₀k (integralReductionHom v E₀_O (φ.toPointHom R) -
        cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point) hE₀k_eq_frob.symm)
          ((TauCeti.Isogeny.Hom.ofIsogeny F_p).pointMap (integralReductionHom v W_O R))) ∈
        C_k := by
      rw [← hVp'_ker, TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero, map_sub, hVp_eq, sub_self]
    exact AddSubgroup.torsionBy.nsmul_iff.mp (hCk_comap ▸ hker)
  intro R
  obtain ⟨S, rfl⟩ :=
    W_K.toAffine.nsmul_surjective (n := p) (Nat.cast_ne_zero.mpr hp.out.ne_zero) R
  have hdiff0 := hp_kill S
  have hF_nsmul : (TauCeti.Isogeny.Hom.ofIsogeny F_p).pointMap
      (integralReductionHom v W_O (p • S)) =
      p • (TauCeti.Isogeny.Hom.ofIsogeny F_p).pointMap (integralReductionHom v W_O S) := by
    rw [map_nsmul, pointMap_relativeFrobeniusIsogeny_eq, pointMap_relativeFrobeniusIsogeny_eq,
      ← natCast_zsmul, WeierstrassCurve.Affine.Point.mapAlong_zsmul, natCast_zsmul]
  have hsub0 : integralReductionHom v E₀_O (φ.toPointHom (p • S)) -
      cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point) hE₀k_eq_frob.symm)
        ((TauCeti.Isogeny.Hom.ofIsogeny F_p).pointMap (integralReductionHom v W_O (p • S))) =
      0 := by
    rw [map_nsmul, map_nsmul, hF_nsmul, cast_point_nsmul' hE₀k_eq_frob.symm, ← nsmul_sub]
    exact hdiff0
  have heq := sub_eq_zero.mp hsub0
  rw [heq, cast_cast, cast_eq]

/-- Pure field-level identification over an abstract char-`p` field `k`: a separable Velu quotient
`ψ_k = U_k ∘ veluIsogeny : E₀_k → W_k` with kernel `E₀_k[p]` mapping `m • (0, 0) ↦ (0, 0)`
(`m * p ≡ 1 [MOD L]`) agrees pointwise with Verschiebung `V_p' : E₀_k → W_k`. -/
theorem velu_canonical_match_verschiebung {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k]
    {L p m : ℕ} [hp : Fact p.Prime] [CharP k p] (hm : m * p ≡ 1 [MOD L])
    {a b a₀ b₀ : k} (hb : b ≠ 0) (hb₀ : b₀ ≠ 0)
    (W_k E₀_k : WeierstrassCurve k) [W_k.IsElliptic] [E₀_k.IsElliptic]
    (hWk_tate : W_k = WeierstrassCurve.tateNormalForm a b)
    (hE₀k_tate : E₀_k = WeierstrassCurve.tateNormalForm a₀ b₀)
    (hE₀k_eq_frob : E₀_k = W_k.map (frobenius k p))
    (hWk_ord : W_k.IsOrdinary p)
    (hPk_ord : addOrderOf (WeierstrassCurve.Affine.Point.some (W' := W_k.toAffine) 0 0
      (by rw [hWk_tate]; exact WeierstrassCurve.nonsingular_tateNormalForm_zero a hb)) = L)
    (C_k : AddSubgroup (E₀_k.toAffine⁄k).toAffine.Point) [Finite C_k]
    (hCk_comap : C_k.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
      E₀_k.toAffine).toAddMonoidHom = AddSubgroup.torsionBy E₀_k.toAffine.Point (p : ℤ))
    (hCk_card : Nat.card C_k = p)
    (U_k : VariableChange k)
    (hUk_curve : U_k • WeierstrassCurve.Affine.veluCurve E₀_k.toAffine C_k = W_k)
    (hUk_mP : U_k • (⟨WeierstrassCurve.Affine.veluCurve E₀_k.toAffine C_k,
      (WeierstrassCurve.Affine.veluIsogeny E₀_k.toAffine C_k).toPointHom
        (m • WeierstrassCurve.Affine.Point.some (W' := E₀_k.toAffine) 0 0
          (by rw [hE₀k_tate]; exact WeierstrassCurve.nonsingular_tateNormalForm_zero a₀ hb₀))⟩ :
        PointedWeierstrassCurve k) =
      ⟨W_k, .some 0 0 (by
        rw [hWk_tate]; exact WeierstrassCurve.nonsingular_tateNormalForm_zero a hb)⟩) :
    let ψ_k : TauCeti.Isogeny E₀_k.toAffine W_k.toAffine :=
      (TauCeti.Isogeny.variableChangeIsogeny U_k
        (congrArg WeierstrassCurve.toAffine hUk_curve)).comp
        (WeierstrassCurve.Affine.veluIsogeny E₀_k.toAffine C_k)
    let vc1 : TauCeti.Isogeny E₀_k.toAffine (W_k.map (frobenius k p)).toAffine :=
      TauCeti.Isogeny.variableChangeIsogeny 1 (by
        rw [one_smul]; exact congrArg WeierstrassCurve.toAffine hE₀k_eq_frob)
    let V_p' : TauCeti.Isogeny E₀_k.toAffine W_k.toAffine :=
      (TauCeti.Isogeny.verschiebungIsogeny p W_k.toAffine).comp vc1
    ψ_k.ker = C_k ∧ V_p'.ker = C_k ∧
      ∀ Q : E₀_k.toAffine.Point,
        (TauCeti.Isogeny.Hom.ofIsogeny ψ_k).pointMap Q =
          (TauCeti.Isogeny.Hom.ofIsogeny V_p').pointMap Q := by
  classical
  intro ψ_k vc1 V_p'
  let eE₀k := WeierstrassCurve.Affine.Point.equivBaseChangeSelf E₀_k.toAffine
  let P_k : W_k.toAffine.Point := .some 0 0 (by
    rw [hWk_tate]; exact WeierstrassCurve.nonsingular_tateNormalForm_zero a hb)
  let P₀_k : E₀_k.toAffine.Point := .some 0 0 (by
    rw [hE₀k_tate]; exact WeierstrassCurve.nonsingular_tateNormalForm_zero a₀ hb₀)
  have _ : Algebra.IsSeparable ψ_k.fieldPullback.fieldRange E₀_k.toAffine.FunctionField :=
    isSeparable_comp_of_inseparableDegree_one _ _
      ((TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable _).mpr inferInstance)
      (inseparableDegree_variableChangeIsogeny_eq_one U_k _)
  have hψk_ker : ψ_k.ker = C_k := by
    have hdeg : ψ_k.degree = p := by
      rw [TauCeti.Isogeny.degree_comp, TauCeti.Isogeny.degree_variableChangeIsogeny, one_mul,
        WeierstrassCurve.Affine.degree_veluIsogeny, hCk_card]
    have hcard : Nat.card ψ_k.ker = p := by rw [ψ_k.card_ker_eq_degree, hdeg]
    have _ : Finite ψ_k.ker := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.out.ne_zero)
    have hle : ψ_k.ker ≤ C_k := by
      intro Q hQ
      have _ : Algebra.IsSeparable (TauCeti.Isogeny.variableChangeIsogeny U_k
          (congrArg WeierstrassCurve.toAffine hUk_curve)).fieldPullback.fieldRange
          (WeierstrassCurve.Affine.veluCurve E₀_k.toAffine C_k).toAffine.FunctionField :=
        isSeparable_variableChangeIsogeny U_k (congrArg WeierstrassCurve.toAffine hUk_curve)
      have h1 : (TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.variableChangeIsogeny U_k
            (congrArg WeierstrassCurve.toAffine hUk_curve))).pointMap
          ((WeierstrassCurve.Affine.veluIsogeny E₀_k.toAffine C_k).toPointHom
            (eE₀k.symm Q)) = 0 := by
        have hcomp : ψ_k.toPointHom (eE₀k.symm Q) =
            (TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.variableChangeIsogeny U_k
                (congrArg WeierstrassCurve.toAffine hUk_curve))).pointMap
              ((WeierstrassCurve.Affine.veluIsogeny E₀_k.toAffine C_k).toPointHom
                (eE₀k.symm Q)) := by
          dsimp only [ψ_k]
          rw [← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom ψ_k,
            ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.comp_pointMap,
            TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom
              (WeierstrassCurve.Affine.veluIsogeny E₀_k.toAffine C_k)]
        rw [← hcomp]
        have hQ' : eE₀k (eE₀k.symm Q) = Q := eE₀k.apply_symm_apply Q
        exact (TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero ψ_k _).mp (by rwa [hQ'])
      have h2 : (WeierstrassCurve.Affine.veluIsogeny E₀_k.toAffine C_k).toPointHom (eE₀k.symm Q) =
          0 := by
        rw [pointMap_variableChangeIsogeny U_k hUk_curve, ← cast_point_zero' hUk_curve] at h1
        have h3 := (Equiv.cast _).injective h1
        have h4 := congrArg (WeierstrassCurve.Affine.Point.equivVariableChange
          (WeierstrassCurve.Affine.veluCurve E₀_k.toAffine C_k) U_k) h3
        rw [Equiv.apply_symm_apply, WeierstrassCurve.Affine.Point.equivVariableChange_zero] at h4
        exact h4
      have hmem : eE₀k (eE₀k.symm Q) ∈
          (WeierstrassCurve.Affine.veluIsogeny E₀_k.toAffine C_k).ker :=
        (TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero _ _).mpr h2
      rwa [eE₀k.apply_symm_apply, WeierstrassCurve.Affine.ker_veluIsogeny] at hmem
    exact addSubgroup_eq_of_le_of_natCard_eq hle (hcard.trans hCk_card.symm)
  let V_p : TauCeti.Isogeny (W_k.map (frobenius k p)).toAffine W_k.toAffine :=
    TauCeti.Isogeny.verschiebungIsogeny p W_k.toAffine
  let F_p : TauCeti.Isogeny W_k.toAffine (W_k.map (frobenius k p)).toAffine :=
    TauCeti.Isogeny.relativeFrobeniusIsogeny p W_k.toAffine
  have h1_eq : (1 : VariableChange k) • E₀_k.toAffine = (W_k.map (frobenius k p)).toAffine := by
    rw [one_smul]; exact congrArg WeierstrassCurve.toAffine hE₀k_eq_frob
  have hVp_sep : Algebra.IsSeparable V_p.fieldPullback.fieldRange
      (W_k.map (frobenius k p)).toAffine.FunctionField :=
    (W_k.isOrdinary_iff_isSeparable_verschiebungIsogeny p hp.out).mp hWk_ord
  have _ : Algebra.IsSeparable V_p'.fieldPullback.fieldRange E₀_k.toAffine.FunctionField :=
    isSeparable_comp_of_inseparableDegree_one vc1 V_p
      (inseparableDegree_variableChangeIsogeny_eq_one 1 h1_eq)
      ((TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable V_p).mpr hVp_sep)
  have hvc1_pt : ∀ Q : E₀_k.toAffine.Point,
      (TauCeti.Isogeny.Hom.ofIsogeny vc1).pointMap Q =
        cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point) hE₀k_eq_frob) Q := fun Q ↦ by
    rw [pointMap_variableChangeIsogeny (1 : VariableChange k)
      (by rw [one_smul]; exact hE₀k_eq_frob)]
    have h1 : (WeierstrassCurve.Affine.Point.equivVariableChange E₀_k.toAffine 1).symm Q =
        cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point)
          (one_smul _ E₀_k).symm) Q := by
      apply (WeierstrassCurve.Affine.Point.equivVariableChange E₀_k.toAffine 1).injective
      rw [Equiv.apply_symm_apply, WeierstrassCurve.Affine.Point.equivVariableChange_one, cast_cast]
      rfl
    rw [h1, cast_cast]
  have hVp'_ker : V_p'.ker = C_k := by
    have hdeg : V_p'.degree = p := by
      rw [TauCeti.Isogeny.degree_comp, TauCeti.Isogeny.degree_verschiebungIsogeny,
        TauCeti.Isogeny.degree_variableChangeIsogeny, mul_one]
    have hcard : Nat.card V_p'.ker = p := by rw [V_p'.card_ker_eq_degree, hdeg]
    have _ : Finite V_p'.ker := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.out.ne_zero)
    have hle : V_p'.ker ≤ C_k := fun Q hQ ↦ by
      have hQ0 : (TauCeti.Isogeny.Hom.ofIsogeny V_p').pointMap (eE₀k.symm Q) = 0 := by
        rw [TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom]
        exact (TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero V_p' _).mp
          (by change eE₀k (eE₀k.symm Q) ∈ V_p'.ker; rw [eE₀k.apply_symm_apply]; exact hQ)
      have hFV : (TauCeti.Isogeny.Hom.ofIsogeny F_p).pointMap
          ((TauCeti.Isogeny.Hom.ofIsogeny V_p').pointMap (eE₀k.symm Q)) =
          p • (TauCeti.Isogeny.Hom.ofIsogeny vc1).pointMap (eE₀k.symm Q) := by
        dsimp only [V_p']
        rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.comp_pointMap]
        exact TauCeti.Isogeny.pointMap_relativeFrobeniusIsogeny_pointMap_verschiebungIsogeny p
          W_k.toAffine _
      rw [hQ0, TauCeti.Isogeny.Hom.pointMap_zero, hvc1_pt, ← cast_point_nsmul' hE₀k_eq_frob,
        ← cast_point_zero' hE₀k_eq_frob] at hFV
      have hpQ : p • eE₀k.symm Q = 0 := (Equiv.cast _).injective hFV.symm
      rw [← eE₀k.apply_symm_apply Q]
      change eE₀k.symm Q ∈ C_k.comap eE₀k.toAddMonoidHom
      rw [hCk_comap]
      exact AddSubgroup.torsionBy.nsmul_iff.mpr hpQ
    exact addSubgroup_eq_of_le_of_natCard_eq hle (hcard.trans hCk_card.symm)
  obtain ⟨C_vc, ⟨hC_vc, hC_comp⟩, -⟩ :=
    TauCeti.Isogeny.existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq
      (φ := V_p') (ψ := ψ_k)
      (by rw [V_p'.card_ker_eq_degree]) (by rw [ψ_k.card_ker_eq_degree])
      (hVp'_ker.trans hψk_ker.symm)
  have hFp_Pk : (TauCeti.Isogeny.Hom.ofIsogeny F_p).pointMap P_k =
      cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point) hE₀k_eq_frob) P₀_k := by
    rw [pointMap_relativeFrobeniusIsogeny_eq p W_k.toAffine P_k,
      WeierstrassCurve.Affine.Point.mapAlong_some]
    have hns0 : (W_k.map (frobenius k p)).toAffine.Nonsingular 0 0 := by
      rw [← hE₀k_eq_frob, hE₀k_tate]
      exact WeierstrassCurve.nonsingular_tateNormalForm_zero a₀ hb₀
    rw [cast_point_some' hE₀k_eq_frob _ hns0]
    simp only [map_zero]
  have hVp'_mP : (TauCeti.Isogeny.Hom.ofIsogeny V_p').pointMap (m • P₀_k) = P_k := by
    rw [TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom, map_nsmul,
      ← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom]
    dsimp only [V_p']
    rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.comp_pointMap,
      hvc1_pt, ← hFp_Pk,
      TauCeti.Isogeny.pointMap_verschiebungIsogeny_pointMap_relativeFrobeniusIsogeny p
        W_k.toAffine,
      smul_smul]
    obtain ⟨q, hq⟩ := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hm.symm)
    push_cast at hq
    have heq : ((m * p : ℕ) : ℤ) = 1 + (L : ℤ) * q := by push_cast; linarith
    have hLP : L • P_k = 0 := by rw [← hPk_ord]; exact addOrderOf_nsmul_eq_zero _
    rw [← natCast_zsmul, heq, add_zsmul, one_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hLP,
      zsmul_zero, add_zero]
  have hψk_mP : (TauCeti.Isogeny.Hom.ofIsogeny ψ_k).pointMap (m • P₀_k) = P_k := by
    dsimp only [ψ_k]
    rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.comp_pointMap,
      pointMap_variableChangeIsogeny U_k hUk_curve,
      TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom]
    have hcast : ∀ {X₁ X₂ : PointedWeierstrassCurve k} (h : X₁ = X₂),
        cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point)
          (congrArg PointedWeierstrassCurve.curve h)) X₁.point = X₂.point := by
      rintro _ _ rfl; rfl
    exact hcast hUk_mP
  have hCvc_one : C_vc = 1 := by
    have h1 := congrArg (fun f : TauCeti.Isogeny E₀_k.toAffine W_k.toAffine ↦
      (TauCeti.Isogeny.Hom.ofIsogeny f).pointMap (m • P₀_k)) hC_comp
    rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.comp_pointMap,
      pointMap_variableChangeIsogeny C_vc hC_vc, hVp'_mP, hψk_mP] at h1
    have hsmul : C_vc • PointedWeierstrassCurve.tateNormalForm a hb =
        PointedWeierstrassCurve.tateNormalForm a hb := by
      have hWk_pt : (⟨W_k, P_k⟩ : PointedWeierstrassCurve k) =
          PointedWeierstrassCurve.tateNormalForm a hb := by
        rw [PointedWeierstrassCurve.tateNormalForm_def]
        exact PointedWeierstrassCurve.ext_cast hWk_tate (cast_point_some' hWk_tate _ _)
      rw [← hWk_pt]
      exact PointedWeierstrassCurve.ext_cast hC_vc h1
    exact ((PointedWeierstrassCurve.smul_tateNormalForm_eq_iff hb hb).mp hsmul).1
  refine ⟨hψk_ker, hVp'_ker, fun Q ↦ ?_⟩
  have h1 := congrArg (fun f : TauCeti.Isogeny E₀_k.toAffine W_k.toAffine ↦
    (TauCeti.Isogeny.Hom.ofIsogeny f).pointMap Q) hC_comp
  rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.comp_pointMap,
    pointMap_variableChangeIsogeny C_vc hC_vc] at h1
  rw [← h1]
  have h2 : ∀ (C : VariableChange k) (hC : C • W_k = W_k) (R : W_k.toAffine.Point),
      C = 1 → cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point) hC)
        ((WeierstrassCurve.Affine.Point.equivVariableChange W_k.toAffine C).symm R) = R := by
    rintro C hC R rfl
    have h3 : (WeierstrassCurve.Affine.Point.equivVariableChange W_k.toAffine 1).symm R =
        cast (congrArg (fun E : WeierstrassCurve k ↦ E.toAffine.Point)
          (one_smul _ W_k).symm) R := by
      apply (WeierstrassCurve.Affine.Point.equivVariableChange W_k.toAffine 1).injective
      rw [Equiv.apply_symm_apply, WeierstrassCurve.Affine.Point.equivVariableChange_one, cast_cast]
      rfl
    rw [h3, cast_cast]
    rfl
  exact h2 C_vc hC_vc ((TauCeti.Isogeny.Hom.ofIsogeny V_p').pointMap Q) hCvc_one


end FrobeniusLifting

end PaperLib.NumberTheory.Iwasawa.VeluSmoothCover
