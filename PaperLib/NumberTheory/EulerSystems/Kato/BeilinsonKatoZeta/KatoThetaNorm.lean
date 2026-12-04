/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta.KatoThetaFunction
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.VeluQuotientMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Invariant
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Commute
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Galois
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.PointPlace
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.DivisorPullback

import Mathlib.Algebra.BigOperators.Field
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.DivisionPolynomialSeparable
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.FieldTheory.FunctionField.Divisor.Automorphism
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# Universal Separable-Isogeny and Multiplication-by-$m$ Norm Laws for Kato's Theta Function

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module proves the
unconditional algebraic norm-distribution law for Kato's theta function ${}_c\theta_W$ on an
arbitrary elliptic curve $W$ over an algebraically closed field $F$ ($6 c \ne 0$ in $F$,
$\gcd(c, 6 \deg \varphi) = 1$, $\varphi$ separable), following K. Kato (*Astérisque* **295**,
2004, Proposition 1.3 (2)):

1. **Function-Field Theta Function and Divisor** (`katoThetaFunctionField`,
   `principal_psiFunctionField_of_odd`): defines ${}_c\theta_W \in F(W)^\times$ and proves
   $\mathrm{div}(\psi_c) = \sum_{T \in W[c]\setminus\{O\}} (T) - (c^2 - 1)(O)$ for odd
   $c \in F^\times$.
2. **Exact Isogeny Norm Normalization** (`katoThetaFunctionField_separableIsogeny_norm`):
   determines the constant multiplier $\lambda \in F^\times$ via exact $2$-torsion and $3$-torsion
   elliptic-divisibility-sequence evaluations, the $\Psi_2^2 / \Psi_3$ resultant identity, and
   commutation with $[2]$ and $[3]$ ($\lambda^3 = \lambda^8 = 1 \Rightarrow \lambda = 1$).
3. **Pointwise Vélu and $[m]$ Norm Laws** (`katoTheta_veluIsogeny_norm`,
   `katoTheta_mulByInt_norm`): evaluates the function-field identity at affine points outside the
   kernel to prove $\prod_{Q \in \Phi} {}_c\theta_W(P + Q) = {}_c\theta_{W/\Phi}(\varphi_\Phi(P))$
   and $\prod_{Q \in W[m]} {}_c\theta_W(P + Q) = {}_c\theta_W(m \cdot P)$ in $F^\times$.
-/

public section

noncomputable section

open Polynomial TauCeti TauCeti.AlgebraicGeometry TauCeti.Isogeny WeierstrassCurve
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
open scoped BigOperators RatFunc WeierstrassCurve WithZero

namespace PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

/-! ### 1. Universal Isogeny and Multiplication-by-$m$ Norm Law for `katoTheta` -/

section KatoThetaIsogenyNorm

/-- **Kato's Algebraic Theta Function in the Function Field `F(W)ˣ`**:
`katoThetaFunctionField W c = (-1)^((c - 1)/2) · Δ^((c² - 1)/12) · ψ_c⁻¹ ∈ W.FunctionFieldˣ`. -/
@[expose] def katoThetaFunctionField {F : Type*} [Field F] (W : WeierstrassCurve F)
    [W.IsElliptic] (c : ℕ) (hcF : (c : F) ≠ 0) : W.toAffine.FunctionFieldˣ :=
  katoThetaSignUnit W.toAffine.FunctionField c *
    (Units.map (algebraMap F W.toAffine.FunctionField : F →* W.toAffine.FunctionField)
      W.isUnit_Δ.unit) ^ ((c ^ 2 - 1) / 12) *
    (Units.mk0 (psiFunctionField W.toAffine (c : ℤ))
      (psiFunctionField_ne_zero W.toAffine (by exact_mod_cast hcF)))⁻¹

private lemma psiFF_eq_preΨ {F : Type*} [Field F] (W : WeierstrassCurve F) {c : ℕ}
    (hodd : ¬Even (c : ℤ)) :
    psiFunctionField W.toAffine (c : ℤ) =
      algebraMap F[X] W.toAffine.FunctionField (W.preΨ (c : ℤ)) := by
  rw [psiFunctionField_def, Affine.CoordinateRing.mk_ψ, WeierstrassCurve.Ψ, ite_eq_right hodd,
    mul_one, Affine.CoordinateRing.mk_C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]

private lemma algMap_poly_eq_aeval {F : Type*} [Field F] (W : WeierstrassCurve F) (p : F[X]) :
    algebraMap F[X] W.toAffine.FunctionField p = Polynomial.aeval W.toAffine.genericX p :=
  AlgHom.congr_fun (Polynomial.algHom_ext (by simp [Affine.genericX_eq_algebraMap]) :
    IsScalarTower.toAlgHom F F[X] W.toAffine.FunctionField =
      Polynomial.aeval W.toAffine.genericX) p

private lemma card_torsion_erase_zero {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F]
    (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ} (hnF : (n : F) ≠ 0) :
    let hψ := psiFunctionField_ne_zero W.toAffine (by exact_mod_cast hnF : ((n : ℤ) : F) ≠ 0)
    ((finite_setOf_zsmul_eq W hψ 0).toFinset.erase 0).card = n ^ 2 - 1 := by
  classical
  intro hψ; rw [Finset.card_erase_of_mem ((Set.Finite.mem_toFinset _).mpr (smul_zero _)),
    ← Nat.card_eq_card_finite_toFinset,
    W.toAffine.natCard_setOf_zsmul_eq_zero (by exact_mod_cast hnF : ((n : ℤ) : F) ≠ 0),
    Int.natAbs_natCast]

/-- **Exact Principal Divisor of `psiFunctionField W c`** over a separably closed field, for odd
`c` invertible in `F`: `div(ψ_c) = ∑_{T ∈ W[c] \ {O}} (T) - (c² - 1)(O)`. -/
theorem principal_psiFunctionField_of_odd {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F]
    (W : WeierstrassCurve F) [W.IsElliptic] {c : ℕ} (hodd : ¬Even (c : ℤ)) (hcF : (c : F) ≠ 0) :
    let hψ := psiFunctionField_ne_zero W.toAffine (by exact_mod_cast hcF : ((c : ℤ) : F) ≠ 0)
    Divisor.principal W.toAffine.isFunctionField (Units.mk0 _ hψ) =
      (∑ T ∈ (finite_setOf_zsmul_eq W hψ 0).toFinset.erase 0,
        WeilDivisor.ofPoint (Affine.pointEquivDegreeOnePlace W.toAffine T).1) -
      ((c ^ 2 - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infinity W.toAffine) := by
  classical
  intro hψ; have hcZ : ((c : ℤ) : F) ≠ 0 := by exact_mod_cast hcF
  set u : W.toAffine.FunctionFieldˣ := Units.mk0 _ hψ
  set pt := fun T ↦ (Affine.pointEquivDegreeOnePlace W.toAffine T).1
  have hord : (Place.infinity W.toAffine).ord (u : W.toAffine.FunctionField) =
      -(((c ^ 2 - 1 : ℕ) : ℤ)) := by
    have hev : 2 * ((c ^ 2 - 1) / 2) = c ^ 2 - 1 := Nat.mul_div_cancel'
      (Nat.Odd.sub_odd (Nat.not_even_iff_odd.mp fun h ↦ hodd (by exact_mod_cast h)).pow
        odd_one).two_dvd
    dsimp only [u]; rw [Units.val_mk0, (Place.infinity W.toAffine).ord_eq_iff_valuation_eq_exp_neg
      hψ, psiFF_eq_preΨ W hodd, Place.valuation_infinity,
      IsScalarTower.algebraMap_apply F[X] (RatFunc F) W.toAffine.FunctionField,
      Affine.infinityPlace_algebraMap_ratFunc W.toAffine
        (RatFunc.algebraMap_ne_zero (W.preΨ_ne_zero hcZ)),
      RatFunc.intDegree_polynomial, W.natDegree_preΨ hcZ, ite_eq_right hodd, Int.natAbs_natCast,
      neg_neg]; congr 1; exact_mod_cast hev
  have hpoles : Divisor.poles W.toAffine.isFunctionField u =
      ((c ^ 2 - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infinity W.toAffine) :=
    Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg W.toAffine.isFunctionField hord
      fun Q hQ ↦ by
        rw [← Q.mem_integers_iff_ord_nonneg, Q.mem_integers_iff]
        change Q.valuation (psiFunctionField W.toAffine (c : ℤ)) ≤ 1
        rw [psiFunctionField_def]; exact Place.valuation_algebraMap_le_one_of_ne_infinity hQ _
  set sT := (finite_setOf_zsmul_eq W hψ 0).toFinset.erase 0
  set S : Finset (Place F W.toAffine.FunctionField) :=
    sT.map ⟨pt, Subtype.val_injective.comp (Affine.pointEquivDegreeOnePlace W.toAffine).injective⟩
  have hsumS : ∑ T ∈ sT, WeilDivisor.ofPoint (pt T) = WeilDivisor.ofFinset S := by
    rw [WeilDivisor.ofFinset_eq_sum, Finset.sum_map]; rfl
  have hdegS : Divisor.degree (WeilDivisor.ofFinset S) = ((c ^ 2 - 1 : ℕ) : ℤ) := by
    rw [← hsumS, map_sum, Finset.sum_congr rfl fun T _ ↦ by
        rw [Divisor.degree_ofPoint, (Affine.pointEquivDegreeOnePlace W.toAffine T).2, Nat.cast_one],
      Finset.sum_const, nsmul_eq_mul, mul_one, card_torsion_erase_zero W hcF]
  have hle : WeilDivisor.ofFinset S ≤ Divisor.zeros W.toAffine.isFunctionField u := fun v ↦ by
    change (WeilDivisor.ofFinset S).coeff v ≤ (Divisor.zeros W.toAffine.isFunctionField u).coeff v
    rw [WeilDivisor.coeff_ofFinset, Divisor.coeff_zeros]; split_ifs with hv
    · obtain ⟨T, hTsT, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨hT0, hTmem⟩ := Finset.mem_erase.mp hTsT
      rcases T with _ | ⟨x, y, hns⟩; · exact absurd rfl hT0
      have hlt : (pt (.some x y hns)).valuation (u : W.toAffine.FunctionField) < 1 := by
        dsimp only [pt, u]; rw [Affine.coe_pointEquivDegreeOnePlace_some, Place.valuation_ofPrime,
          Units.val_mk0, psiFF_eq_preΨ W hodd,
          IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing W.toAffine.FunctionField,
          ← Affine.CoordinateRing.mk_C_eq_algebraMap]
        refine (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mpr ?_
        rw [Affine.CoordinateRing.pointPlace_asIdeal,
          Affine.CoordinateRing.mk_mem_XYIdeal_iff hns.left]
        simpa only [Polynomial.evalEval_C] using
          (eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd W hodd hns).mpr
            (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr ((Set.Finite.mem_toFinset _).mp hTmem))
      have hv0 := ((pt (.some x y hns)).ord_eq_iff_valuation_eq_exp_neg u.ne_zero).mp rfl
      rw [hv0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
      change 1 ≤ (pt (.some x y hns)).ord (u : W.toAffine.FunctionField) ⊔ 0; omega
    · exact le_sup_right
  have hdegZ : Divisor.degree (Divisor.zeros W.toAffine.isFunctionField u) =
      ((c ^ 2 - 1 : ℕ) : ℤ) := by
    have h0 := Divisor.degree_principal W.toAffine.isFunctionField u
    rw [← Divisor.zeros_sub_poles W.toAffine.isFunctionField u, map_sub, hpoles,
      Divisor.degree_zsmul, Divisor.degree_ofPoint, Place.degree_infinity, Nat.cast_one,
      mul_one] at h0; linarith
  have hZeq := sub_eq_zero.mp ((Divisor.degree_eq_zero_iff W.toAffine.isFunctionField
    (sub_nonneg.mpr hle)).mp (by rw [map_sub, hdegZ, hdegS, sub_self]))
  rw [← Divisor.zeros_sub_poles W.toAffine.isFunctionField u, hZeq, hpoles, hsumS]

private theorem exists_const_prod_translation_katoThetaFunctionField
    {F : Type*} [Field F] [DecidableEq F] [IsAlgClosed F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) [Fintype φ.ker]
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    {c : ℕ} (hc : Nat.Coprime c (6 * φ.degree)) (hcF : (c : F) ≠ 0) :
    ∃ lam : Fˣ,
      (∏ Q : φ.ker, Units.map (Affine.translation W₁.toAffine Q.1 :
          W₁.toAffine.FunctionField →* W₁.toAffine.FunctionField)
        (katoThetaFunctionField W₁ c hcF)) =
        Units.map (algebraMap F W₁.toAffine.FunctionField : F →* W₁.toAffine.FunctionField) lam *
          Units.map (φ.fieldPullback : W₂.toAffine.FunctionField →* W₁.toAffine.FunctionField)
            (katoThetaFunctionField W₂ c hcF) := by
  classical
  have hodd := not_even_of_coprime_six (hc.coprime_dvd_right (dvd_mul_right 6 φ.degree))
  have hcZ : ((c : ℤ) : F) ≠ 0 := by exact_mod_cast hcF
  have hψ₁ := psiFunctionField_ne_zero W₁.toAffine hcZ
  have hψ₂ := psiFunctionField_ne_zero W₂.toAffine hcZ
  set e₁ := Affine.Point.equivBaseChangeSelf W₁.toAffine
  set pt₁ := fun P ↦ (Affine.pointEquivDegreeOnePlace W₁.toAffine P).1
  set K₁ := W₁.toAffine.FunctionField; set K₂ := W₂.toAffine.FunctionField
  set u₁ := katoThetaFunctionField W₁ c hcF; set u₂ := katoThetaFunctionField W₂ c hcF
  set lhs := ∏ Q : φ.ker, Units.map (Affine.translation W₁.toAffine Q.1 : K₁ →* K₁) u₁
  set rhs := Units.map (φ.fieldPullback : K₂ →* K₁) u₂
  have hdiv_u : ∀ (W : WeierstrassCurve F) [W.IsElliptic]
      (hψ : psiFunctionField W.toAffine (c : ℤ) ≠ 0),
      Divisor.principal W.toAffine.isFunctionField (katoThetaFunctionField W c hcF) =
        -((∑ T ∈ (finite_setOf_zsmul_eq W hψ 0).toFinset.erase 0,
            WeilDivisor.ofPoint (Affine.pointEquivDegreeOnePlace W.toAffine T).1) -
          ((c ^ 2 - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infinity W.toAffine)) := by
    intro W _ hψ
    rw [katoThetaFunctionField, Divisor.principal_mul, Divisor.principal_mul,
      Divisor.principal_inv, ← zpow_natCast, Divisor.principal_zpow,
      Divisor.principal_eq_zero_of_isAlgebraic W.toAffine.isFunctionField
        (show IsAlgebraic F (katoThetaSignUnit W.toAffine.FunctionField c :
          W.toAffine.FunctionField) by
          simpa using isAlgebraic_algebraMap (R := F) (A := W.toAffine.FunctionField)
            (katoThetaSignUnit F c : F)),
      Divisor.principal_eq_zero_of_isAlgebraic W.toAffine.isFunctionField
        (isAlgebraic_algebraMap _),
      smul_zero, zero_add, zero_add, principal_psiFunctionField_of_odd W hodd hcF]
  have hdiv_lhs : Divisor.principal W₁.toAffine.isFunctionField lhs =
      -∑ Q : φ.ker, ((∑ T ∈ (finite_setOf_zsmul_eq W₁ hψ₁ 0).toFinset.erase 0,
          WeilDivisor.ofPoint (pt₁ (T - e₁.symm Q.1))) -
        ((c ^ 2 - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint (pt₁ (-e₁.symm Q.1))) := by
    have hpp : ∀ (s : Finset φ.ker) (f : φ.ker → K₁ˣ),
        Divisor.principal W₁.toAffine.isFunctionField (∏ i ∈ s, f i) =
          ∑ i ∈ s, Divisor.principal W₁.toAffine.isFunctionField (f i) := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha,
          Divisor.principal_mul, ih]
    dsimp only [lhs]; rw [hpp, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    have hQeq : Q.1 = e₁ (e₁.symm Q.1) := (e₁.apply_symm_apply Q.1).symm
    rw [Divisor.principal_smul, hdiv_u W₁ hψ₁, smul_neg, smul_sub, Finset.smul_sum, smul_comm]
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun T _ ↦ by
        rw [WeilDivisor.smul_ofPoint, hQeq, Affine.translation_smul_pointEquivDegreeOnePlace,
          AddEquiv.symm_apply_apply]
    · congr 1; rw [← Affine.coe_pointEquivDegreeOnePlace_zero, WeilDivisor.smul_ofPoint, hQeq,
        Affine.translation_smul_pointEquivDegreeOnePlace, ← Affine.Point.zero_def, zero_sub,
        AddEquiv.symm_apply_apply]
  let _ : Algebra K₂ K₁ := φ.fieldPullback.toRingHom.toAlgebra
  have hker : ∀ P, φ.toPointHom P = 0 ↔ e₁ P ∈ φ.ker :=
    fun P ↦ (φ.mem_ker_iff_toPointHom_eq_zero P).symm
  have hkill : ∀ P, (c : ℤ) • P = 0 → φ.toPointHom P = 0 → P = 0 := fun P hPc hPφ ↦ by
    have hPdeg : (φ.degree : ℤ) • P = 0 := by
      rw [← φ.card_ker_eq_degree, natCast_zsmul]
      refine e₁.injective ?_
      have h := congrArg Subtype.val
        (card_nsmul_eq_zero' (G := φ.ker) (x := ⟨e₁ P, (hker P).mp hPφ⟩))
      simpa [map_nsmul] using h
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr (hc.coprime_dvd_right (dvd_mul_left _ 6))
    simpa [one_zsmul] using show (1 : ℤ) • P = 0 by
      rw [← huv, add_smul, mul_smul, hPc, smul_zero, zero_add, mul_smul, hPdeg, smul_zero]
  have hdiv_rhs : Divisor.principal W₁.toAffine.isFunctionField rhs =
      φ.divisorPullback (fun _ ↦ rfl) (Divisor.principal W₂.toAffine.isFunctionField u₂) :=
    (divisorPullback_principal φ (fun _ ↦ rfl) u₂).symm
  have hdiv_eq : Divisor.principal W₁.toAffine.isFunctionField lhs =
      Divisor.principal W₁.toAffine.isFunctionField rhs := by
    rw [hdiv_lhs, hdiv_rhs, hdiv_u W₂ hψ₂, map_neg, map_sub, map_sum, map_zsmul]
    congr 1; rw [Finset.sum_sub_distrib]; congr 1
    · set s₁ := (finite_setOf_zsmul_eq W₁ hψ₁ 0).toFinset.erase 0
      set s₂ := (finite_setOf_zsmul_eq W₂ hψ₂ 0).toFinset.erase 0
      have hinj : Set.InjOn φ.toPointHom (s₁ : Set W₁.toAffine.Point) := fun P₁ h₁ P₂ h₂ h ↦
        sub_eq_zero.mp (hkill (P₁ - P₂) (by rw [smul_sub, (Set.Finite.mem_toFinset _).mp
          (Finset.mem_erase.mp h₁).2, (Set.Finite.mem_toFinset _).mp (Finset.mem_erase.mp h₂).2,
          sub_self]) (by rw [map_sub, h, sub_self]))
      have hmaps : Set.MapsTo φ.toPointHom (s₁ : Set W₁.toAffine.Point)
          (s₂ : Set W₂.toAffine.Point) := fun P hP ↦ by
        obtain ⟨hP0, hPc⟩ := Finset.mem_erase.mp hP
        have hPc' : (c : ℤ) • P = 0 := (Set.Finite.mem_toFinset _).mp hPc
        exact Finset.mem_erase.mpr ⟨fun h0 ↦ hP0 (hkill P hPc' h0), (Set.Finite.mem_toFinset _).mpr
          (by rw [Set.mem_ofPred_eq, ← map_zsmul, hPc', map_zero])⟩
      have hsurj := Finset.surjOn_of_injOn_of_card_le φ.toPointHom hmaps hinj
        (by rw [card_torsion_erase_zero W₁ hcF, card_torsion_erase_zero W₂ hcF])
      rw [Finset.sum_comm]
      refine Finset.sum_bij (fun T _ ↦ φ.toPointHom T) (fun T hT ↦ hmaps hT)
        (fun _ h₁ _ h₂ h ↦ hinj h₁ h₂ h)
        (fun T' hT' ↦ by obtain ⟨T, hT, rfl⟩ := hsurj hT'; exact ⟨T, hT, rfl⟩) fun T _ ↦ ?_
      rw [divisorPullback_ofPoint_eq_sum φ (φ.toPointHom T)]
      refine Finset.sum_bij (fun (Q : φ.ker) _ ↦ T - e₁.symm Q.1)
        (fun Q _ ↦ (Set.Finite.mem_toFinset _).mpr (by
          change φ.toPointHom (T - e₁.symm Q.1) = φ.toPointHom T
          rw [map_sub, (hker (e₁.symm Q.1)).mpr (by simp), sub_zero]))
        (fun _ _ _ _ h ↦ Subtype.ext (e₁.symm.injective (sub_right_injective h)))
        (fun P hP ↦ ⟨⟨_, (hker (T - P)).mp (by
          rw [map_sub, (Set.Finite.mem_toFinset _).mp hP, sub_self])⟩, Finset.mem_univ _, by simp⟩)
        (fun _ _ ↦ rfl)
    · rw [← Finset.smul_sum, ← Affine.coe_pointEquivDegreeOnePlace_zero, ← Affine.Point.zero_def,
        divisorPullback_ofPoint_eq_sum φ 0]; congr 1
      refine Finset.sum_bij (fun (Q : φ.ker) _ ↦ -e₁.symm Q.1)
        (fun Q _ ↦ (Set.Finite.mem_toFinset _).mpr (by
          change φ.toPointHom (-e₁.symm Q.1) = 0
          rw [map_neg, (hker (e₁.symm Q.1)).mpr (by simp), neg_zero]))
        (fun _ _ _ _ h ↦ Subtype.ext (e₁.symm.injective (neg_injective h)))
        (fun P hP ↦ ⟨⟨_, (hker (-P)).mp (by
          rw [map_neg, (Set.Finite.mem_toFinset _).mp hP, neg_zero])⟩, Finset.mem_univ _, by simp⟩)
        (fun _ _ ↦ rfl)
  obtain ⟨lam, hlam⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq_of_isAlgClosed
    W₁.toAffine.isFunctionField hdiv_eq
  exact ⟨lam, Units.ext hlam⟩

private lemma neg_one_pow_eq_of_mod_two {R : Type*} [Ring R] {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

private theorem normEDS_zero_left_odd {R : Type*} [CommRing R] (C D : R) (m : ℕ) :
    normEDS (0 : R) C D (2 * (m : ℤ) + 1) =
      (-1 : R) ^ (m * (m - 1) / 2) * C ^ (m * (m + 1) / 2) := by
  have hev : ∀ k : ℤ, normEDS (0 : R) C D (2 * k) = 0 :=
    fun k ↦ by rw [normEDS, ite_eq_left (even_two_mul k), mul_zero]
  have hdp : ∀ k : ℕ, 2 * (k * (k - 1) / 2) = k * (k - 1) :=
    fun k ↦ Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have hds : ∀ k : ℕ, 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    fun k ↦ Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m'
    · simp [normEDS_one]
    · simp [normEDS_three]
    · set n : ℕ := m' + 2; rw [normEDS_odd]
      rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hj1 : 1 ≤ j := by omega
        rw [show (n : ℤ) + 2 = 2 * ((j + 1 : ℕ) : ℤ) by omega,
          show (n : ℤ) - 1 = 2 * ((j - 1 : ℕ) : ℤ) + 1 by omega,
          show (n : ℤ) + 1 = 2 * (j : ℤ) + 1 by omega, show (n : ℤ) = 2 * (j : ℤ) by omega,
          hev, hev, zero_pow (by norm_num), mul_zero, zero_sub, ih (j - 1) (by omega),
          ih j (by omega), mul_pow, ← pow_mul, ← pow_mul,
          show -((-1 : R) ^ ((j - 1) * (j - 1 - 1) / 2) * C ^ ((j - 1) * (j - 1 + 1) / 2) *
            ((-1 : R) ^ (j * (j - 1) / 2 * 3) * C ^ (j * (j + 1) / 2 * 3))) =
            (-1 : R) ^ (1 + (j - 1) * (j - 1 - 1) / 2 + j * (j - 1) / 2 * 3) *
              C ^ ((j - 1) * (j - 1 + 1) / 2 + j * (j + 1) / 2 * 3) by
            rw [pow_add, pow_add, pow_add, pow_one]; ring,
          show (j - 1) * (j - 1 + 1) / 2 + j * (j + 1) / 2 * 3 = n * (n + 1) / 2 by
            have := hds (j - 1); have := hds j; have := hds n
            have : (j - 1) * (j - 1 + 1) + j * (j + 1) * 3 = n * (n + 1) := by
              zify [hj1]; rw [show (n : ℤ) = 2 * (j : ℤ) by omega]; ring
            omega,
          neg_one_pow_eq_of_mod_two (b := n * (n - 1) / 2) (by
            have := hdp (j - 1); have := hdp j; have := hdp n
            have : 2 + (j - 1) * (j - 1 - 1) + 3 * (j * (j - 1)) + 4 * (j - 1) = n * (n - 1) := by
              rcases j with _ | _ | r
              · omega
              · rw [show n = 2 by omega]
              · rw [show n = 2 * r + 4 by omega, show r + 1 + 1 - 1 = r + 1 by omega,
                  show r + 1 - 1 = r by omega, show 2 * r + 4 - 1 = 2 * r + 3 by omega]; ring
            omega)]
      · rw [show (n : ℤ) + 2 = 2 * ((j + 1 : ℕ) : ℤ) + 1 by omega,
          show (n : ℤ) - 1 = 2 * (j : ℤ) by omega,
          show (n : ℤ) + 1 = 2 * ((j + 1 : ℕ) : ℤ) by omega,
          show (n : ℤ) = 2 * (j : ℤ) + 1 by omega,
          hev, hev, zero_pow (by norm_num), mul_zero, sub_zero, ih (j + 1) (by omega),
          ih j (by omega), mul_pow, ← pow_mul, ← pow_mul,
          show (-1 : R) ^ ((j + 1) * (j + 1 - 1) / 2) * C ^ ((j + 1) * (j + 1 + 1) / 2) *
            ((-1 : R) ^ (j * (j - 1) / 2 * 3) * C ^ (j * (j + 1) / 2 * 3)) =
            (-1 : R) ^ ((j + 1) * j / 2 + j * (j - 1) / 2 * 3) *
              C ^ ((j + 1) * (j + 2) / 2 + j * (j + 1) / 2 * 3) by
            simp only [Nat.add_sub_cancel]; rw [pow_add, pow_add]; ring,
          show (j + 1) * (j + 2) / 2 + j * (j + 1) / 2 * 3 = n * (n + 1) / 2 by
            have := hds (j + 1); have := hds j; have := hds n
            have : (j + 1) * (j + 2) + j * (j + 1) * 3 = n * (n + 1) := by rw [hj]; ring
            omega,
          neg_one_pow_eq_of_mod_two (b := n * (n - 1) / 2) (by
            have : 2 * ((j + 1) * j / 2) = (j + 1) * j := by rw [mul_comm (j + 1) j]; exact hds j
            have := hdp j; have := hdp n
            have : (j + 1) * j + 3 * (j * (j - 1)) + 4 * j = n * (n - 1) := by
              rcases j with _ | r
              · rw [show n = 1 by omega]
              · rw [show n = 2 * r + 3 by omega, show r + 1 - 1 = r by omega,
                  show 2 * r + 3 - 1 = 2 * r + 2 by omega]; ring
            omega)]

private def chi3 (n : ℤ) : ℤ :=
  if n % 6 = 1 ∨ n % 6 = 2 then 1 else if n % 6 = 4 ∨ n % 6 = 5 then -1 else 0

private lemma chi3_mul_sub (a b : ℤ) : chi3 (a + b) * chi3 (a - b) = chi3 a ^ 2 - chi3 b ^ 2 := by
  have h : ∀ x : ℤ, chi3 x = chi3 (x % 6) := fun x ↦ by simp [chi3]
  rw [h (a + b), h (a - b), h a, h b, Int.add_emod, Int.sub_emod]
  have := Int.emod_nonneg a (by norm_num : (6 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 6)
  have := Int.emod_nonneg b (by norm_num : (6 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos b (by norm_num : (0 : ℤ) < 6)
  generalize a % 6 = r at *; generalize b % 6 = s at *
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) with
      rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem normEDS_threeTorsion {R : Type*} [CommRing R] (b : R) {n : ℕ} (hn : n % 3 ≠ 0) :
    normEDS b 0 (-b ^ 4) (n : ℤ) = (-1 : R) ^ (n / 3) * b ^ ((n ^ 2 - 1) / 3) := by
  let V : ℤ → ℤ[X] := fun k ↦ (chi3 k : ℤ[X]) * X ^ ((k.natAbs ^ 2 - 1) / 3)
  have hV_seq : IsEllipticSequence V := fun p q r ↦ by
    simp only [IsEllipticNet.rel, add_zero]
    set E : ℕ := (2 * (p.natAbs ^ 2 + q.natAbs ^ 2 + r.natAbs ^ 2) - 4) / 3
    have hnd : ∀ t : ℤ, chi3 t ≠ 0 → 3 * ((t.natAbs ^ 2 - 1) / 3) = t.natAbs ^ 2 - 1 ∧
        1 ≤ t.natAbs ^ 2 := fun t ht ↦ by
      have h3 : t.natAbs % 3 = 1 ∨ t.natAbs % 3 = 2 := by
        unfold chi3 at ht; split_ifs at ht <;> omega
      have hsq : t.natAbs ^ 2 % 3 = 1 := by rw [Nat.pow_mod]; rcases h3 with h | h <;> simp [h]
      have : 1 ≤ t.natAbs := by omega
      exact ⟨by omega, by nlinarith⟩
    have hterm : ∀ x y z : ℤ,
        x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 = p.natAbs ^ 2 + q.natAbs ^ 2 + r.natAbs ^ 2 →
        V (x + y) * V (x - y) * V z * V z =
          ((chi3 (x + y) * chi3 (x - y) * chi3 z ^ 2 : ℤ) : ℤ[X]) * X ^ E := fun x y z hxyz ↦ by
      by_cases hc : chi3 (x + y) * chi3 (x - y) * chi3 z ^ 2 = 0
      · rw [show V (x + y) * V (x - y) * V z * V z =
            ((chi3 (x + y) * chi3 (x - y) * chi3 z ^ 2 : ℤ) : ℤ[X]) *
              X ^ (((x + y).natAbs ^ 2 - 1) / 3 + ((x - y).natAbs ^ 2 - 1) / 3 +
                2 * ((z.natAbs ^ 2 - 1) / 3)) by dsimp only [V]; push_cast; ring,
          hc, Int.cast_zero, zero_mul, zero_mul]
      · obtain ⟨h1, hp1⟩ := hnd (x + y) fun h ↦ hc (by simp [h])
        obtain ⟨h2, hp2⟩ := hnd (x - y) fun h ↦ hc (by simp [h])
        obtain ⟨h3, hp3⟩ := hnd z fun h ↦ hc (by simp [h])
        have hsumN : (x + y).natAbs ^ 2 + (x - y).natAbs ^ 2 = 2 * (x.natAbs ^ 2 + y.natAbs ^ 2) :=
          by exact_mod_cast (by simp only [Int.natAbs_sq]; ring :
            ((x + y).natAbs ^ 2 : ℤ) + ((x - y).natAbs ^ 2 : ℤ) =
              2 * ((x.natAbs ^ 2 : ℤ) + (y.natAbs ^ 2 : ℤ)))
        dsimp only [V]; rw [show E = ((x + y).natAbs ^ 2 - 1) / 3 + ((x - y).natAbs ^ 2 - 1) / 3 +
          2 * ((z.natAbs ^ 2 - 1) / 3) by omega]; push_cast; ring
    rw [hterm p q r rfl, hterm p r q (by ring), hterm q r p (by ring), ← sub_mul, ← add_mul]
    have hcoeff : chi3 (p + q) * chi3 (p - q) * chi3 r ^ 2 -
        chi3 (p + r) * chi3 (p - r) * chi3 q ^ 2 +
        chi3 (q + r) * chi3 (q - r) * chi3 p ^ 2 = 0 := by
      rw [chi3_mul_sub, chi3_mul_sub, chi3_mul_sub]; ring
    rw [show ((chi3 (p + q) * chi3 (p - q) * chi3 r ^ 2 : ℤ) : ℤ[X]) -
        ((chi3 (p + r) * chi3 (p - r) * chi3 q ^ 2 : ℤ) : ℤ[X]) +
        ((chi3 (q + r) * chi3 (q - r) * chi3 p ^ 2 : ℤ) : ℤ[X]) = 0 by exact_mod_cast hcoeff,
      zero_mul]
  have hEq : normEDS (X : ℤ[X]) 0 (-X ^ 4) = V :=
    (IsEllipticSequence.normEDS (X : ℤ[X]) 0 (-X ^ 4)).ext hV_seq
      (by simp [normEDS_one]) (by simp [normEDS_two, mem_nonZeroDivisors_of_ne_zero X_ne_zero])
      (by simp [V, chi3]) (by simp [V, chi3]) (by simp [V, chi3])
      (by simp only [V, normEDS_four, chi3]; norm_num; ring)
  have hchi : chi3 (n : ℤ) = (-1 : ℤ) ^ (n / 3) := by
    unfold chi3
    rcases (by omega : n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 4 ∨ n % 6 = 5) with h | h | h | h
    · rw [show (n : ℤ) % 6 = 1 by omega, neg_one_pow_eq_of_mod_two (b := 0) (by omega)]; norm_num
    · rw [show (n : ℤ) % 6 = 2 by omega, neg_one_pow_eq_of_mod_two (b := 0) (by omega)]; norm_num
    · rw [show (n : ℤ) % 6 = 4 by omega, neg_one_pow_eq_of_mod_two (b := 1) (by omega)]; norm_num
    · rw [show (n : ℤ) % 6 = 5 by omega, neg_one_pow_eq_of_mod_two (b := 1) (by omega)]; norm_num
  simpa only [V, hchi, Int.natAbs_natCast, map_normEDS, map_neg, map_pow, map_zero, map_mul,
    map_one, map_intCast, Int.cast_pow, Int.cast_neg, Int.cast_one, Polynomial.aeval_X] using
    congrArg (Polynomial.aeval b) (congrFun hEq (n : ℤ))

private theorem prod_eval_Ψ₃_roots_Ψ₂Sq {F : Type*} [Field F] [IsAlgClosed F]
    (W : WeierstrassCurve F) [W.IsElliptic] (h2 : (2 : F) ≠ 0) :
    ∃ e₁ e₂ e₃ : F, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      W.Ψ₂Sq = Polynomial.C 4 * (X - Polynomial.C e₁) * (X - Polynomial.C e₂) *
        (X - Polynomial.C e₃) ∧
      256 * (W.Ψ₃.eval e₁ * W.Ψ₃.eval e₂ * W.Ψ₃.eval e₃) = -W.Δ ^ 2 := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hsplit := IsAlgClosed.splits W.Ψ₂Sq
  obtain ⟨e₁, e₂, e₃, hroots⟩ := Multiset.card_eq_three.mp
    (by rw [← W.natDegree_Ψ₂Sq h4]; exact (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm)
  have hnd := Polynomial.nodup_roots (W.separable_Ψ₂Sq (by exact_mod_cast h2))
  rw [hroots, Multiset.insert_eq_cons, Multiset.insert_eq_cons] at hnd
  simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or] at hnd
  have hfac : W.Ψ₂Sq = Polynomial.C 4 * (X - Polynomial.C e₁) * (X - Polynomial.C e₂) *
      (X - Polynomial.C e₃) := by
    have hprod := hsplit.eq_prod_roots
    rw [W.leadingCoeff_Ψ₂Sq h4, hroots, Multiset.insert_eq_cons, Multiset.insert_eq_cons] at hprod
    simpa only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, mul_assoc] using hprod
  refine ⟨e₁, e₂, e₃, hnd.1.1, hnd.1.2, hnd.2.1, hfac, ?_⟩
  have hexp : W.Ψ₂Sq = C 4 * X ^ 3 + C (-4 * (e₁ + e₂ + e₃)) * X ^ 2 +
      C (4 * (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) * X + C (-4 * (e₁ * e₂ * e₃)) := by
    rw [hfac]; simp only [map_neg, map_mul, map_add, map_ofNat]; ring
  have hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃) := by
    have hc := congrArg (fun p : F[X] ↦ p.coeff 2) hexp
    simp only [WeierstrassCurve.Ψ₂Sq, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
    norm_num at hc; linear_combination hc
  have hb4 : W.b₄ = 2 * (e₁ * e₂ + e₂ * e₃ + e₃ * e₁) := by
    have hc := congrArg (fun p : F[X] ↦ p.coeff 1) hexp
    simp only [WeierstrassCurve.Ψ₂Sq, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
    norm_num at hc; apply mul_left_cancel₀ h2; linear_combination hc
  have hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃) := by
    have hc := congrArg (fun p : F[X] ↦ p.coeff 0) hexp
    simp only [WeierstrassCurve.Ψ₂Sq, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
    norm_num at hc; linear_combination hc
  have hΨ3_r : ∀ r s t : F, e₁ + e₂ + e₃ = r + s + t →
      e₁ * e₂ + e₂ * e₃ + e₃ * e₁ = r * s + s * t + t * r → W.Ψ₂Sq.eval r = 0 →
      W.Ψ₃.eval r = -((r - s) * (r - t)) ^ 2 := fun r s t hsum hpr hr ↦ by
    have hid : (6 * r ^ 2 + W.b₂ * r + W.b₄) ^ 2 =
        (12 * r + W.b₂) * W.Ψ₂Sq.eval r - 4 * W.Ψ₃.eval r := by
      simp only [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.Ψ₃, eval_add, eval_mul, eval_pow, eval_C,
        eval_X, eval_ofNat]; linear_combination W.b_relation
    rw [hr, mul_zero, zero_sub, hb2, hb4, hsum, hpr] at hid
    apply mul_left_cancel₀ h4; linear_combination hid
  have hΔ : W.Δ = 16 * ((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2 := by
    have h4Δ : 4 * W.Δ = -W.b₂ ^ 2 * (W.b₂ * W.b₆ - W.b₄ ^ 2) - 32 * W.b₄ ^ 3 - 108 * W.b₆ ^ 2 +
        36 * W.b₂ * W.b₄ * W.b₆ := by rw [← W.b_relation]; simp only [WeierstrassCurve.Δ]; ring
    rw [hb2, hb4, hb6] at h4Δ; apply mul_left_cancel₀ h4; linear_combination h4Δ
  rw [hΨ3_r e₁ e₂ e₃ rfl rfl (by rw [hfac]; simp),
    hΨ3_r e₂ e₁ e₃ (by ring) (by ring) (by rw [hfac]; simp),
    hΨ3_r e₃ e₁ e₂ (by ring) (by ring) (by rw [hfac]; simp), hΔ]; ring

private theorem prod_evalEval_ψ_twoTorsion {F : Type*} [Field F] [DecidableEq F] [IsAlgClosed F]
    (W : WeierstrassCurve F) [W.IsElliptic] (h2 : (2 : F) ≠ 0) {c : ℕ} (hc6 : Nat.Coprime c 6) :
    let hψ2 := psiFunctionField_ne_zero W.toAffine (by exact_mod_cast h2 : ((2 : ℤ) : F) ≠ 0)
    (2 : F) ^ (c ^ 2 - 1) *
        (∏ Q ∈ (finite_setOf_zsmul_eq W hψ2 0).toFinset.erase 0,
          (W.ψ (c : ℤ)).evalEval (Affine.Point.xCoord Q) (Affine.Point.yCoord Q)) =
      ((-1 : F) ^ ((c - 1) / 2)) ^ (2 ^ 2 - 1) * W.Δ ^ ((2 ^ 2 - 1) * ((c ^ 2 - 1) / 12)) := by
  classical
  intro hψ2
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hfac, hprod3⟩ := prod_eval_Ψ₃_roots_Ψ₂Sq W h2
  obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp fun he ↦
    not_even_of_coprime_six hc6 (by exact_mod_cast he)
  have h12_div := twelve_mul_div_twelve_of_coprime_six hc6
  have hm_sq : (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) := by
    have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega
  have h2m_div : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  set s2 := (finite_setOf_zsmul_eq W hψ2 0).toFinset.erase 0
  have hcards2 : s2.card = 3 := card_torsion_erase_zero W h2
  have hx_mem : ∀ Q ∈ s2, Affine.Point.xCoord Q ∈ ({e₁, e₂, e₃} : Finset F) := fun Q hQ ↦ by
    obtain ⟨hQ0, hQ2⟩ := Finset.mem_erase.mp hQ; rcases Q with _ | ⟨x, y, hns⟩
    · exact absurd rfl hQ0
    · have hrt : W.Ψ₂Sq.eval x = 0 := by
        rw [← WeierstrassCurve.ΨSq_two]
        exact (eval_ΨSq_eq_zero_iff_zsmul_eq_zero W hns 2).mpr
          (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr ((Set.Finite.mem_toFinset _).mp hQ2))
      rw [hfac] at hrt
      simp only [eval_mul, eval_C, eval_sub, eval_X, mul_eq_zero, sub_eq_zero] at hrt
      have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
      rcases hrt with ((h40 | rfl) | rfl) | rfl; · exact absurd h40 h4
      all_goals simp
  have hx_inj : Set.InjOn Affine.Point.xCoord (s2 : Set W.toAffine.Point) := fun P hP Q hQ hPQ ↦ by
    rcases P with _ | ⟨xP, yP, hnsP⟩; · exact absurd rfl (Finset.mem_erase.mp hP).1
    rcases Q with _ | ⟨xQ, yQ, hnsQ⟩; · exact absurd rfl (Finset.mem_erase.mp hQ).1
    simp only [Affine.Point.xCoord_some] at hPQ; subst hPQ
    rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (by simp [Affine.Point.xRep_some] :
        (Affine.Point.some xP yP hnsP).xRep = (Affine.Point.some xP yQ hnsQ).xRep) with h | h
    · exact h
    · rw [h, neg_eq_iff_add_eq_zero, ← two_zsmul]
      exact (Set.Finite.mem_toFinset _).mp (Finset.mem_erase.mp hQ).2
  have hval_Q : ∀ Q ∈ s2,
      (W.ψ ((2 * m + 1 : ℕ) : ℤ)).evalEval (Affine.Point.xCoord Q) (Affine.Point.yCoord Q) =
        (-1 : F) ^ (m * (m - 1) / 2) * (W.Ψ₃.eval (Affine.Point.xCoord Q)) ^ (m * (m + 1) / 2) := by
    intro Q hQ; rcases Q with _ | ⟨x, y, hns⟩; · exact absurd rfl (Finset.mem_erase.mp hQ).1
    have hψ20 : W.ψ₂.evalEval x y = 0 := by
      simpa [WeierstrassCurve.ψ_two] using evalEval_ψ_eq_zero_of_zsmul_eq_zero W hns 2
        (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr
          ((Set.Finite.mem_toFinset _).mp (Finset.mem_erase.mp hQ).2))
    have heds : (W.ψ ((2 * m + 1 : ℕ) : ℤ)).evalEval x y =
        normEDS (0 : F) (W.Ψ₃.eval x) (W.preΨ₄.eval x) (2 * (m : ℤ) + 1) := by
      change Polynomial.evalEvalRingHom x y (W.ψ _) = _; rw [WeierstrassCurve.ψ, map_normEDS]
      change normEDS (W.ψ₂.evalEval x y) ((Polynomial.C W.Ψ₃).evalEval x y)
        ((Polynomial.C W.preΨ₄).evalEval x y) _ = _
      simp only [Polynomial.evalEval_C, hψ20, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]
    simpa only [Affine.Point.xCoord_some, Affine.Point.yCoord_some, heds] using
      normEDS_zero_left_odd (W.Ψ₃.eval x) (W.preΨ₄.eval x) m
  have hcard_e : ({e₁, e₂, e₃} : Finset F).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hbij : ∏ Q ∈ s2, W.Ψ₃.eval (Affine.Point.xCoord Q) ^ (m * (m + 1) / 2) =
      (W.Ψ₃.eval e₁ * W.Ψ₃.eval e₂ * W.Ψ₃.eval e₃) ^ (m * (m + 1) / 2) := by
    rw [Finset.prod_pow]; congr 1
    have hp : ∏ Q ∈ s2, W.Ψ₃.eval (Affine.Point.xCoord Q) =
        ∏ e ∈ ({e₁, e₂, e₃} : Finset F), W.Ψ₃.eval e :=
      Finset.prod_bij (fun Q _ ↦ Affine.Point.xCoord Q) hx_mem (fun _ h₁ _ h₂ h ↦ hx_inj h₁ h₂ h)
        (fun e he ↦ by obtain ⟨Q, hQ, rfl⟩ :=
          Finset.surjOn_of_injOn_of_card_le _ hx_mem hx_inj (by omega) he; exact ⟨Q, hQ, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hp, Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
      Finset.prod_singleton, mul_assoc]
  rw [Finset.prod_congr rfl hval_Q, Finset.prod_mul_distrib, Finset.prod_const, hcards2, hbij,
    show (2 : F) ^ ((2 * m + 1) ^ 2 - 1) = (256 : F) ^ (m * (m + 1) / 2) by
      rw [hm_sq, show (256 : F) = (2 : F) ^ 8 by norm_num, ← pow_mul,
        show 8 * (m * (m + 1) / 2) = 4 * (2 * (m * (m + 1) / 2)) by ring, h2m_div],
    ← mul_assoc, mul_comm ((256 : F) ^ _), mul_assoc, ← mul_pow, hprod3,
    show -W.Δ ^ 2 = (-1 : F) * W.Δ ^ 2 by ring, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    ← mul_assoc, ← pow_add, h2m_div,
    show (2 ^ 2 - 1) * (((2 * m + 1) ^ 2 - 1) / 12) = m * (m + 1) by omega,
    show (2 * m + 1 - 1) / 2 * (2 ^ 2 - 1) = 3 * m by omega]
  congr 1; exact neg_one_pow_eq_of_mod_two (by
    have := Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have : 3 * (m * (m - 1)) + m * (m + 1) + 8 * m = 2 * (3 * m) + 4 * m ^ 2 := by
      rcases m with _ | r; · norm_num
      · rw [show r + 1 - 1 = r by omega]; ring
    omega)

private theorem prod_evalEval_ψ_threeTorsion {F : Type*} [Field F] [DecidableEq F] [IsAlgClosed F]
    (W : WeierstrassCurve F) [W.IsElliptic] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {c : ℕ} (hc6 : Nat.Coprime c 6) :
    let hψ3 := psiFunctionField_ne_zero W.toAffine (by exact_mod_cast h3 : ((3 : ℤ) : F) ≠ 0)
    (3 : F) ^ (c ^ 2 - 1) *
        (∏ Q ∈ (finite_setOf_zsmul_eq W hψ3 0).toFinset.erase 0,
          (W.ψ (c : ℤ)).evalEval (Affine.Point.xCoord Q) (Affine.Point.yCoord Q)) =
      ((-1 : F) ^ ((c - 1) / 2)) ^ (3 ^ 2 - 1) * W.Δ ^ ((3 ^ 2 - 1) * ((c ^ 2 - 1) / 12)) := by
  classical
  intro hψ3; have h3Z : ((3 : ℤ) : F) ≠ 0 := by exact_mod_cast h3
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hfac2, hprod2⟩ := prod_eval_Ψ₃_roots_Ψ₂Sq W h2
  have hsep3 : W.Ψ₃.Separable := by
    have := W.separable_preΨ (n := 3) h3Z; rwa [WeierstrassCurve.preΨ_three] at this
  have hsplit3 := IsAlgClosed.splits W.Ψ₃
  have hnd3 : W.Ψ₃.roots.Nodup := Polynomial.nodup_roots hsep3
  set R3 : Finset F := W.Ψ₃.roots.toFinset
  have hR3_card : R3.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup hnd3, ← (Polynomial.Splits.natDegree_eq_card_roots hsplit3),
      W.natDegree_Ψ₃ h3]
  have hfac3 : W.Ψ₃ = Polynomial.C 3 * ∏ r ∈ R3, (X - Polynomial.C r) := by
    have hprod := hsplit3.eq_prod_roots
    rw [W.leadingCoeff_Ψ₃ h3] at hprod
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd3]
    exact hprod
  have hres : (27 : F) * ∏ r ∈ R3, W.Ψ₂Sq.eval r = -W.Δ ^ 2 := by
    set E2 : Finset F := {e₁, e₂, e₃}
    have hE2_card : E2.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hfac2' : W.Ψ₂Sq = Polynomial.C 4 * ∏ e ∈ E2, (X - Polynomial.C e) := by
      rw [hfac2, Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
        Finset.prod_singleton]; ring
    have hev2 : ∀ r ∈ R3, W.Ψ₂Sq.eval r = 4 * ∏ e ∈ E2, (r - e) := fun r _ ↦ by
      rw [hfac2']; simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    have hev3 : ∀ e ∈ E2, W.Ψ₃.eval e = 3 * ∏ r ∈ R3, (e - r) := fun e _ ↦ by
      rw [hfac3]; simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    have hswap : ∏ r ∈ R3, ∏ e ∈ E2, (r - e) = ∏ e ∈ E2, ∏ r ∈ R3, (e - r) := by
      rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [Finset.prod_congr rfl fun r _ ↦ show r - e = (-1 : F) * (e - r) by ring,
        Finset.prod_mul_distrib, Finset.prod_const, hR3_card]; norm_num
    have hL : (27 : F) * ∏ r ∈ R3, W.Ψ₂Sq.eval r =
        (27 : F) * (4 : F) ^ 4 * ∏ r ∈ R3, ∏ e ∈ E2, (r - e) := by
      rw [Finset.prod_congr rfl hev2, Finset.prod_mul_distrib, Finset.prod_const, hR3_card]; ring
    have hR : W.Ψ₃.eval e₁ * W.Ψ₃.eval e₂ * W.Ψ₃.eval e₃ =
        (3 : F) ^ 3 * ∏ e ∈ E2, ∏ r ∈ R3, (e - r) := by
      rw [show W.Ψ₃.eval e₁ * W.Ψ₃.eval e₂ * W.Ψ₃.eval e₃ = ∏ e ∈ E2, W.Ψ₃.eval e by
          rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
            Finset.prod_singleton]; ring,
        Finset.prod_congr rfl hev3, Finset.prod_mul_distrib, Finset.prod_const, hE2_card]
    rw [hL, hswap, ← hprod2, hR]; ring
  set s3 := (finite_setOf_zsmul_eq W hψ3 0).toFinset.erase 0
  have hcards3 : s3.card = 8 := card_torsion_erase_zero W h3
  have hc3 : c % 3 ≠ 0 := fun h0 ↦ by
    have hd : 3 ∣ Nat.gcd c 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by norm_num)
    rw [hc6.gcd_eq_one] at hd; omega
  have h12_div := twelve_mul_div_twelve_of_coprime_six hc6
  have hev_div3 : Even ((c ^ 2 - 1) / 3) := ⟨2 * ((c ^ 2 - 1) / 12), by omega⟩
  have hΨ3_zero : ∀ {x y : F} (hns : W.toAffine.Nonsingular x y),
      (3 : ℤ) • Affine.Point.some x y hns = 0 → W.Ψ₃.eval x = 0 := fun hns h3P ↦ by
    have h := (eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd W (n := 3)
      (by intro ⟨k, hk⟩; omega) hns).mpr (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr h3P)
    rwa [WeierstrassCurve.preΨ_three] at h
  have hval_Q : ∀ Q ∈ s3,
      (W.ψ (c : ℤ)).evalEval (Affine.Point.xCoord Q) (Affine.Point.yCoord Q) =
        (-1 : F) ^ (c / 3) * (W.Ψ₂Sq.eval (Affine.Point.xCoord Q)) ^ (((c ^ 2 - 1) / 3) / 2) := by
    intro Q hQ; rcases Q with _ | ⟨x, y, hns⟩; · exact absurd rfl (Finset.mem_erase.mp hQ).1
    have hΨ30 := hΨ3_zero hns ((Set.Finite.mem_toFinset _).mp (Finset.mem_erase.mp hQ).2)
    have hψ2sq : W.ψ₂.evalEval x y ^ 2 = W.Ψ₂Sq.eval x := W.evalEval_ψ₂_sq hns.left
    have hpre4 : W.preΨ₄.eval x = -(W.ψ₂.evalEval x y) ^ 4 := by
      have h := congrArg (Polynomial.eval x) W.preΨ₄_add_Ψ₂Sq_sq
      simp only [eval_add, eval_pow, eval_mul, hΨ30, mul_zero] at h
      rw [← hψ2sq, ← pow_mul] at h; linear_combination h
    have heds : (W.ψ (c : ℤ)).evalEval x y =
        normEDS (W.ψ₂.evalEval x y) 0 (-(W.ψ₂.evalEval x y) ^ 4) (c : ℤ) := by
      change Polynomial.evalEvalRingHom x y (W.ψ (c : ℤ)) = _
      rw [WeierstrassCurve.ψ, map_normEDS]
      change normEDS (W.ψ₂.evalEval x y) ((Polynomial.C W.Ψ₃).evalEval x y)
        ((Polynomial.C W.preΨ₄).evalEval x y) _ = _
      simp only [Polynomial.evalEval_C, hΨ30, hpre4]
    simp only [Affine.Point.xCoord_some, Affine.Point.yCoord_some, heds,
      normEDS_threeTorsion _ hc3, ← hψ2sq, ← pow_mul, Nat.mul_div_cancel' hev_div3.two_dvd]
  have hmaps_R3 : ∀ Q ∈ s3, Affine.Point.xCoord Q ∈ R3 := fun Q hQ ↦ by
    rcases Q with _ | ⟨x, y, hns⟩; · exact absurd rfl (Finset.mem_erase.mp hQ).1
    simp only [Affine.Point.xCoord_some, R3, Multiset.mem_toFinset,
      Polynomial.mem_roots (W.Ψ₃_ne_zero h3), IsRoot.def]
    exact hΨ3_zero hns ((Set.Finite.mem_toFinset _).mp (Finset.mem_erase.mp hQ).2)
  have hfiber : ∀ r ∈ R3, ({Q ∈ s3 | Affine.Point.xCoord Q = r}).card = 2 := by
    refine (Finset.sum_eq_sum_iff_of_le fun r _ ↦ ?_).mp (by
      rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem hmaps_R3, hcards3,
        Finset.sum_const, hR3_card]; norm_num)
    by_cases hne : ({Q ∈ s3 | Affine.Point.xCoord Q = r}).Nonempty
    · obtain ⟨P, hP⟩ := hne
      refine (Finset.card_le_card (t := {P, -P}) fun Q hQ ↦ ?_).trans Finset.card_le_two
      obtain ⟨hPs, hPx⟩ := Finset.mem_filter.mp hP; obtain ⟨hQs, hQx⟩ := Finset.mem_filter.mp hQ
      rcases P with _ | ⟨xP, yP, hnsP⟩; · exact absurd rfl (Finset.mem_erase.mp hPs).1
      rcases Q with _ | ⟨xQ, yQ, hnsQ⟩; · exact absurd rfl (Finset.mem_erase.mp hQs).1
      simp only [Affine.Point.xCoord_some] at hPx hQx
      rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (by
          rw [Affine.Point.xRep_some, Affine.Point.xRep_some, hQx, hPx] :
          (Affine.Point.some xQ yQ hnsQ).xRep = (Affine.Point.some xP yP hnsP).xRep) with h | h <;>
        simp [h]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  rw [Finset.prod_congr rfl hval_Q, Finset.prod_mul_distrib, Finset.prod_const, hcards3,
    show ((-1 : F) ^ (c / 3)) ^ 8 = 1 by
      rw [← pow_mul, show c / 3 * 8 = 2 * (c / 3 * 4) by ring, pow_mul]; norm_num,
    one_mul, ← Finset.prod_fiberwise_of_maps_to hmaps_R3,
    Finset.prod_congr rfl fun r hr ↦ by
      rw [Finset.prod_congr rfl fun Q hQ ↦ by rw [(Finset.mem_filter.mp hQ).2],
        Finset.prod_const, hfiber r hr, ← pow_mul, mul_comm, Nat.mul_div_cancel' hev_div3.two_dvd],
    Finset.prod_pow, show (3 : F) ^ (c ^ 2 - 1) = (27 : F) ^ ((c ^ 2 - 1) / 3) by
      rw [show (27 : F) = (3 : F) ^ 3 by norm_num, ← pow_mul,
        show 3 * ((c ^ 2 - 1) / 3) = c ^ 2 - 1 by omega],
    ← mul_pow, hres, hev_div3.neg_pow, ← pow_mul,
    show ((-1 : F) ^ ((c - 1) / 2)) ^ (3 ^ 2 - 1) = 1 by
      rw [← pow_mul, show (c - 1) / 2 * (3 ^ 2 - 1) = 2 * ((c - 1) / 2 * 4) by ring, pow_mul]
      norm_num,
    one_mul, show (3 ^ 2 - 1) * ((c ^ 2 - 1) / 12) = 2 * ((c ^ 2 - 1) / 3) by omega]

section ValHelpers

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  (v : Valuation K ℤᵐ⁰) (hvF : ∀ r : F, v (algebraMap F K r) ≤ 1)
include hvF

private lemma val_algMap_eq_one {r : F} (hr : r ≠ 0) : v (algebraMap F K r) = 1 :=
  le_antisymm (hvF r) <| by
    calc (1 : ℤᵐ⁰) = v (algebraMap F K r) * v (algebraMap F K r⁻¹) := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ hr, map_one, map_one]
      _ ≤ v (algebraMap F K r) * 1 := mul_le_mul' le_rfl (hvF r⁻¹)
      _ = v (algebraMap F K r) := mul_one _

private lemma val_eq_one_of_sub_lt_one {x : K} {r : F} (hr : r ≠ 0)
    (hx : v (x - algebraMap F K r) < 1) : v x = 1 := by
  refine le_antisymm (by
    rw [show x = (x - algebraMap F K r) + algebraMap F K r by ring]
    exact (v.map_add _ _).trans (max_le hx.le (hvF r))) ?_
  by_contra hlt; push Not at hlt
  have hsub := v.map_sub x (x - algebraMap F K r)
  rw [sub_sub_cancel, val_algMap_eq_one v hvF hr] at hsub
  exact (not_lt.mpr hsub) (max_lt hlt hx)

private lemma val_eq_of_val_sub_lt_one {a b : K} {r s : F} (hab : a = b)
    (ha : v (a - algebraMap F K r) < 1) (hb : v (b - algebraMap F K s) < 1) : r = s := by
  by_contra hne
  have hlt : v (algebraMap F K (r - s)) < 1 := by
    rw [map_sub, show algebraMap F K r - algebraMap F K s =
      (b - algebraMap F K s) - (a - algebraMap F K r) by rw [hab]; ring]
    exact (v.map_sub _ _).trans_lt (max_lt hb ha)
  exact lt_irrefl 1 ((val_algMap_eq_one v hvF (sub_ne_zero.mpr hne)) ▸ hlt)

private lemma val_sub_mul_lt_one {x₁ x₂ : K} {r₁ r₂ : F}
    (h₁ : v (x₁ - algebraMap F K r₁) < 1) (h₂ : v (x₂ - algebraMap F K r₂) < 1) :
    v (x₁ * x₂ - algebraMap F K (r₁ * r₂)) < 1 := by
  have hx₁ : v x₁ ≤ 1 := by
    rw [show x₁ = (x₁ - algebraMap F K r₁) + algebraMap F K r₁ by ring]
    exact (v.map_add _ _).trans (max_le h₁.le (hvF r₁))
  rw [map_mul, show x₁ * x₂ - algebraMap F K r₁ * algebraMap F K r₂ =
    x₁ * (x₂ - algebraMap F K r₂) + (x₁ - algebraMap F K r₁) * algebraMap F K r₂ by ring]
  refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul]; exact (mul_le_mul' hx₁ le_rfl).trans_lt (by rwa [one_mul])
  · rw [map_mul]; exact (mul_le_mul' le_rfl (hvF r₂)).trans_lt (by rwa [mul_one])

private lemma val_sub_div_lt_one {x₁ x₂ : K} {r₁ r₂ : F} (hr₂ : r₂ ≠ 0)
    (h₁ : v (x₁ - algebraMap F K r₁) < 1) (h₂ : v (x₂ - algebraMap F K r₂) < 1) :
    v (x₁ / x₂ - algebraMap F K (r₁ / r₂)) < 1 := by
  have hvx₂ := val_eq_one_of_sub_lt_one v hvF hr₂ h₂
  have hx₂0 : x₂ ≠ 0 := fun h0 ↦ by simp [h0] at hvx₂
  have hr₂K : algebraMap F K r₂ ≠ 0 := (map_ne_zero_iff _ (algebraMap F K).injective).mpr hr₂
  rw [map_div₀, show x₁ / x₂ - algebraMap F K r₁ / algebraMap F K r₂ =
    ((x₁ - algebraMap F K r₁) * algebraMap F K r₂ -
      algebraMap F K r₁ * (x₂ - algebraMap F K r₂)) / (x₂ * algebraMap F K r₂) by
      field_simp [hx₂0, hr₂K]; ring,
    map_div₀, map_mul, hvx₂, val_algMap_eq_one v hvF hr₂, mul_one, div_one]
  refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul, val_algMap_eq_one v hvF hr₂, mul_one]; exact h₁
  · rw [map_mul]; exact (mul_le_mul' (hvF r₁) le_rfl).trans_lt (by rwa [one_mul])

private lemma val_finset_prod_sub_lt_one {ι : Type*} (s : Finset ι) (f : ι → K) (g : ι → F)
    (h : ∀ i ∈ s, v (f i - algebraMap F K (g i)) < 1) :
    v (∏ i ∈ s, f i - algebraMap F K (∏ i ∈ s, g i)) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact val_sub_mul_lt_one v hvF (h a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma val_aeval_sub_lt_one {x : K} {r : F} (hx : v (x - algebraMap F K r) < 1) (p : F[X]) :
    v (Polynomial.aeval x p - algebraMap F K (p.eval r)) < 1 := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (show (p - C (p.eval r)).IsRoot r by simp)
  have hxe : v x ≤ 1 := by
    rw [show x = (x - algebraMap F K r) + algebraMap F K r by ring]
    exact (v.map_add _ _).trans (max_le hx.le (hvF r))
  have hqle : v (Polynomial.aeval x q) ≤ 1 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    exact v.map_sum_le fun k _ ↦ by
      rw [map_mul, map_pow]; exact mul_le_one' (hvF _) (pow_le_one' hxe k)
  rw [show Polynomial.aeval x p - algebraMap F K (p.eval r) =
    (x - algebraMap F K r) * Polynomial.aeval x q by simpa using congrArg (Polynomial.aeval x) hq,
    map_mul]
  exact (mul_le_mul' le_rfl hqle).trans_lt (by rwa [mul_one])

private lemma val_aeval_div_pow_sub_lc_lt_one {y : K} (hy0 : y ≠ 0) (hyinv : v y⁻¹ < 1) (p : F[X]) :
    v (Polynomial.aeval y p / y ^ p.natDegree - algebraMap F K p.leadingCoeff) < 1 := by
  set d := p.natDegree
  have hsum : Polynomial.aeval y p / y ^ d - algebraMap F K p.leadingCoeff =
      ∑ k ∈ Finset.range d, algebraMap F K (p.coeff k) * (y⁻¹) ^ (d - k) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_div,
      ← Polynomial.leadingCoeff, mul_div_cancel_right₀ _ (pow_ne_zero d hy0), add_sub_cancel_right,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := (Finset.mem_range.mp hk).le
    rw [mul_div_assoc, inv_pow, ← one_div]; congr 1
    rw [div_eq_div_iff (pow_ne_zero d hy0) (pow_ne_zero _ hy0), one_mul, mul_comm (y ^ k),
      ← pow_add, Nat.sub_add_cancel hkd]
  rw [hsum]
  have hlt : ∀ s : Finset ℕ, (∀ k ∈ s, k < d) →
      v (∑ k ∈ s, algebraMap F K (p.coeff k) * (y⁻¹) ^ (d - k)) < 1 := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a t ha ih =>
      intro hs; rw [Finset.sum_insert ha]
      refine (v.map_add _ _).trans_lt (max_lt ?_ (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)))
      rw [map_mul, map_pow]
      exact (mul_le_mul' (hvF _) le_rfl).trans_lt (by
        rw [one_mul]
        exact pow_lt_one₀ zero_le hyinv
          (Nat.sub_ne_zero_of_lt (hs a (Finset.mem_insert_self a t))))
  exact hlt _ fun k hk ↦ Finset.mem_range.mp hk

end ValHelpers

private lemma val_translation_psi_sub_lt_one {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] {c : ℕ} (hodd : ¬Even (c : ℤ))
    (P : W.toAffine.Point) (Q : (W⁄F).toAffine.Point)
    (hne : P + (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q ≠ 0) :
    (Affine.pointEquivDegreeOnePlace W.toAffine P).1.valuation
      (Affine.translation W.toAffine Q (psiFunctionField W.toAffine (c : ℤ)) -
        algebraMap F W.toAffine.FunctionField ((W.ψ (c : ℤ)).evalEval
          (Affine.Point.xCoord (P + (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q))
          (Affine.Point.yCoord (P + (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q)))) <
      1 := by
  set Q₀ := (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q
  obtain ⟨xQ, yQ, hQ, hPQ⟩ := Affine.Point.exists_eq_some_of_ne_zero hne
  have hQeq : Q = Affine.Point.equivBaseChangeSelf W.toAffine Q₀ :=
    ((Affine.Point.equivBaseChangeSelf W.toAffine).apply_symm_apply Q).symm
  have hsmul : Affine.translation W.toAffine Q •
      (Affine.pointEquivDegreeOnePlace W.toAffine (.some xQ yQ hQ)).1 =
      (Affine.pointEquivDegreeOnePlace W.toAffine P).1 := by
    rw [hQeq, Affine.translation_smul_pointEquivDegreeOnePlace, ← hPQ, add_sub_cancel_right]
  rw [hPQ, Affine.Point.xCoord_some, Affine.Point.yCoord_some,
    evalEval_ψ_eq_evalEval_Ψ W hQ.left (c : ℤ), evalEval_Ψ_odd W (c : ℤ) hodd,
    ← (Affine.translation W.toAffine Q).commutes _, ← map_sub, ← hsmul,
    Place.valuation_smul_apply, Affine.coe_pointEquivDegreeOnePlace_some,
    psiFF_eq_preΨ W hodd, algMap_poly_eq_aeval]
  exact val_aeval_sub_lt_one _ (fun r ↦ by
    rw [Place.valuation_ofPrime,
      IsScalarTower.algebraMap_apply F W.toAffine.CoordinateRing W.toAffine.FunctionField,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _)
    (Affine.valuation_pointPlace_genericX_sub_lt_one W.toAffine hQ.left) _

private theorem katoThetaFunctionField_mulByInt_norm_of_torsionProd
    {F : Type*} [Field F] [DecidableEq F] [IsAlgClosed F]
    (W : WeierstrassCurve F) [W.IsElliptic] {a c : ℕ}
    (haF : (a : F) ≠ 0) (hc6 : Nat.Coprime c 6) (hca : Nat.Coprime c a) (hcF : (c : F) ≠ 0)
    (htors :
      let hψa := psiFunctionField_ne_zero W.toAffine (by exact_mod_cast haF : ((a : ℤ) : F) ≠ 0)
      (a : F) ^ (c ^ 2 - 1) *
          (∏ Q ∈ (finite_setOf_zsmul_eq W hψa 0).toFinset.erase 0,
            (W.ψ (c : ℤ)).evalEval (Affine.Point.xCoord Q) (Affine.Point.yCoord Q)) =
        ((-1 : F) ^ ((c - 1) / 2)) ^ (a ^ 2 - 1) * W.Δ ^ ((a ^ 2 - 1) * ((c ^ 2 - 1) / 12))) :
    let hψa := psiFunctionField_ne_zero W.toAffine (by exact_mod_cast haF : ((a : ℤ) : F) ≠ 0)
    let φ := mulByIntIsogeny W.toAffine hψa
    ∀ [Fintype φ.ker],
    (∏ Q : φ.ker, Units.map (Affine.translation W.toAffine Q.1 :
        W.toAffine.FunctionField →* W.toAffine.FunctionField)
      (katoThetaFunctionField W c hcF)) =
      Units.map (φ.fieldPullback : W.toAffine.FunctionField →* W.toAffine.FunctionField)
        (katoThetaFunctionField W c hcF) := by
  classical
  intro hψa φ _; have haZ : ((a : ℤ) : F) ≠ 0 := by exact_mod_cast haF
  have hcZ : ((c : ℤ) : F) ≠ 0 := by exact_mod_cast hcF
  have hodd := not_even_of_coprime_six hc6
  have _ : Algebra.IsSeparable φ.fieldPullback.fieldRange W.toAffine.FunctionField :=
    (isSeparable_mulByIntIsogeny_iff W.toAffine hψa).mpr haZ
  have hdegφ : φ.degree = a ^ 2 := by rw [degree_mulByIntIsogeny, Int.natAbs_natCast]
  obtain ⟨lam, hlam⟩ := exists_const_prod_translation_katoThetaFunctionField φ
    (by rw [hdegφ]; exact hc6.mul_right (hca.pow_right 2)) hcF
  suffices hlam1 : lam = 1 by rw [hlam, hlam1, map_one, one_mul]
  have hcard_ker : Fintype.card φ.ker = a ^ 2 := by
    rw [← Nat.card_eq_fintype_card, φ.card_ker_eq_degree, hdegφ]
  have hasq_ge : 1 ≤ a ^ 2 := by
    have : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ haF (by simp [h0]); nlinarith
  have h12 := twelve_mul_div_twelve_of_coprime_six hc6
  have h2_div : 2 * ((c ^ 2 - 1) / 2) = c ^ 2 - 1 := by omega
  set K := W.toAffine.FunctionField; set ι := algebraMap F K
  set ψc := psiFunctionField W.toAffine (c : ℤ); set tr := Affine.translation W.toAffine
  set eW := Affine.Point.equivBaseChangeSelf W.toAffine
  set constF : F := ((-1 : F) ^ ((c - 1) / 2)) ^ (a ^ 2 - 1) *
    W.Δ ^ ((a ^ 2 - 1) * ((c ^ 2 - 1) / 12))
  have hψc_ne : ψc ≠ 0 := psiFunctionField_ne_zero W.toAffine hcZ
  have hratio : ι constF * (φ.fieldPullback ψc / ψc) =
      ι (lam : F) * ∏ Q ∈ Finset.univ.erase (0 : φ.ker), tr Q.1 ψc := by
    have hval := congrArg (Units.coeHom K) hlam
    simp only [map_prod, Units.coeHom_apply, katoThetaFunctionField, Units.val_inv_eq_inv_val,
      Units.coe_map, MonoidHom.coe_ofClass, coe_katoThetaSignUnit, Units.val_mk0, map_mul,
      map_pow, map_inv₀, map_neg, map_one, AlgEquiv.commutes, AlgHom.commutes,
      IsUnit.unit_spec] at hval
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, hcard_ker, Finset.prod_inv_distrib,
      show ((-1 : K) ^ ((c - 1) / 2)) ^ (a ^ 2) =
        ((-1 : K) ^ ((c - 1) / 2)) ^ (a ^ 2 - 1) * (-1 : K) ^ ((c - 1) / 2) by
        conv_lhs => rw [show a ^ 2 = (a ^ 2 - 1) + 1 by omega]; rw [pow_succ],
      show (ι W.Δ ^ ((c ^ 2 - 1) / 12)) ^ (a ^ 2) =
        ι W.Δ ^ ((a ^ 2 - 1) * ((c ^ 2 - 1) / 12)) * ι W.Δ ^ ((c ^ 2 - 1) / 12) by
        conv_lhs => rw [show a ^ 2 = (a ^ 2 - 1) + 1 by omega]
        rw [pow_succ, ← pow_mul, mul_comm ((c ^ 2 - 1) / 12)]] at hval
    have hprod_ne : ∏ Q : φ.ker, tr Q.1 ψc ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q _ ↦
      (map_ne_zero_iff (tr Q.1) (tr Q.1).injective).mpr hψc_ne
    have hφψ_ne : φ.fieldPullback ψc ≠ 0 :=
      (map_ne_zero_iff φ.fieldPullback φ.fieldPullback.injective).mpr hψc_ne
    have hcancel : ι constF * (∏ Q : φ.ker, tr Q.1 ψc)⁻¹ =
        ι (lam : F) * (φ.fieldPullback ψc)⁻¹ := by
      apply mul_right_cancel₀ (b := (-1 : K) ^ ((c - 1) / 2) * ι W.Δ ^ ((c ^ 2 - 1) / 12))
        (mul_ne_zero (pow_ne_zero _ (by norm_num))
          (pow_ne_zero _ ((map_ne_zero_iff ι ι.injective).mpr W.isUnit_Δ.ne_zero)))
      simp only [constF, map_mul, map_pow, map_neg, map_one]; linear_combination hval
    have hsplit : ∏ Q : φ.ker, tr Q.1 ψc =
        ψc * ∏ Q ∈ Finset.univ.erase (0 : φ.ker), tr Q.1 ψc := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : φ.ker))]
      congr 1; change Affine.translation W.toAffine 0 ψc = ψc; rw [Affine.translation_zero]; rfl
    have hm := congrArg (· * (∏ Q : φ.ker, tr Q.1 ψc) * φ.fieldPullback ψc) hcancel
    field_simp [hprod_ne, hφψ_ne, hψc_ne] at hm ⊢; rw [hsplit] at hm; linear_combination hm
  set v := W.toAffine.infinityPlace
  have hvF : ∀ r : F, v (ι r) ≤ 1 := fun r ↦ by
    dsimp only [v, ι]; rw [← Place.valuation_infinity]
    exact Valuation.IsTrivialOn.valuation_algebraMap_le_one _ r
  have hv_lhs_ratio : v (φ.fieldPullback ψc / ψc - ι ((a : F) ^ (c ^ 2 - 1))⁻¹) < 1 := by
    set xG := W.toAffine.genericX; set yG := mulByIntX W.toAffine (a : ℤ)
    have hvx : v xG = WithZero.exp (2 : ℤ) := by
      dsimp only [v, xG]
      rw [Affine.genericX_eq_algebraMap, IsScalarTower.algebraMap_apply F[X] (RatFunc F) K,
        Affine.infinityPlace_algebraMap_ratFunc W.toAffine (RatFunc.algebraMap_ne_zero X_ne_zero),
        RatFunc.intDegree_polynomial, natDegree_X]; congr 1
    have hxG0 : xG ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hvx; exact WithZero.zero_ne_coe hvx
    have hvx_inv : v xG⁻¹ < 1 := by
      rw [map_inv₀, hvx, ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
    have hA_lt := val_aeval_div_pow_sub_lc_lt_one v hvF hxG0 hvx_inv (W.Φ (a : ℤ))
    have hB_lt := val_aeval_div_pow_sub_lc_lt_one v hvF hxG0 hvx_inv (W.ΨSq (a : ℤ))
    rw [W.natDegree_Φ, Int.natAbs_natCast, W.leadingCoeff_Φ] at hA_lt
    rw [W.natDegree_ΨSq haZ, Int.natAbs_natCast, W.leadingCoeff_ΨSq haZ, Int.cast_natCast] at hB_lt
    have hy_div_x : yG / xG =
        (Polynomial.aeval xG (W.Φ (a : ℤ)) / xG ^ (a ^ 2)) /
          (Polynomial.aeval xG (W.ΨSq (a : ℤ)) / xG ^ (a ^ 2 - 1)) := by
      have hmx : yG = Polynomial.aeval xG (W.Φ (a : ℤ)) / Polynomial.aeval xG (W.ΨSq (a : ℤ)) := by
        dsimp only [yG]; rw [← algMap_poly_eq_aeval, ← algMap_poly_eq_aeval, mulByIntX_def,
          phiFunctionField_def, Affine.CoordinateRing.mk_φ, psiFunctionField_sq,
          Affine.CoordinateRing.mk_C_eq_algebraMap, Affine.CoordinateRing.mk_C_eq_algebraMap,
          ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      have hB0 : Polynomial.aeval xG (W.ΨSq (a : ℤ)) ≠ 0 := by
        rw [← algMap_poly_eq_aeval, show algebraMap F[X] K (W.ΨSq (a : ℤ)) =
          psiFunctionField W.toAffine (a : ℤ) ^ 2 by rw [psiFunctionField_sq,
            Affine.CoordinateRing.mk_C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]]
        exact pow_ne_zero 2 hψa
      rw [hmx]; field_simp [hxG0, hB0]; rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hasq_ge]
    have hvy_x : v (yG / xG - ι ((a : F) ^ 2)⁻¹) < 1 := by
      rw [hy_div_x, ← one_div]; exact val_sub_div_lt_one v hvF (pow_ne_zero 2 haF) hA_lt hB_lt
    have hv_yx1 := val_eq_one_of_sub_lt_one v hvF (inv_ne_zero (pow_ne_zero 2 haF)) hvy_x
    have hyG0 : yG ≠ 0 := fun h0 ↦ by simp [h0] at hv_yx1
    have hvy_inv : v yG⁻¹ < 1 := by
      rw [show yG⁻¹ = (yG / xG)⁻¹ * xG⁻¹ by field_simp [hxG0, hyG0], map_mul, map_inv₀, hv_yx1,
        inv_one, one_mul]; exact hvx_inv
    set p := W.preΨ (c : ℤ); set d := (c ^ 2 - 1) / 2
    have hpY := val_aeval_div_pow_sub_lc_lt_one v hvF hyG0 hvy_inv p
    have hpX := val_aeval_div_pow_sub_lc_lt_one v hvF hxG0 hvx_inv p
    rw [W.natDegree_preΨ hcZ, ite_eq_right hodd, Int.natAbs_natCast, W.leadingCoeff_preΨ hcZ,
      ite_eq_right hodd, Int.cast_natCast] at hpY hpX
    have hpow : v ((yG / xG) ^ d - ι (((a : F) ^ 2)⁻¹ ^ d)) < 1 := by
      have h := val_finset_prod_sub_lt_one v hvF (Finset.range d) (fun _ ↦ yG / xG)
        (fun _ ↦ ((a : F) ^ 2)⁻¹) fun _ _ ↦ hvy_x
      rwa [Finset.prod_const, Finset.prod_const, Finset.card_range] at h
    have hratio_eq : φ.fieldPullback ψc / ψc =
        ((Polynomial.aeval yG p / yG ^ d) / (Polynomial.aeval xG p / xG ^ d)) * (yG / xG) ^ d := by
      have hφp : φ.fieldPullback ψc = Polynomial.aeval yG p := by
        dsimp only [ψc, yG]
        rw [psiFF_eq_preΨ W hodd, algMap_poly_eq_aeval,
          ← Polynomial.aeval_algHom_apply φ.fieldPullback W.toAffine.genericX p,
          fieldPullback_mulByIntIsogeny_genericX]
      have hψeq : ψc = Polynomial.aeval xG p := by
        dsimp only [ψc, xG, p]; rw [psiFF_eq_preΨ W hodd, algMap_poly_eq_aeval]
      rw [hφp, hψeq, div_pow]; field_simp [hxG0, hyG0, (hψeq ▸ hψc_ne : Polynomial.aeval xG p ≠ 0)]
    rw [hratio_eq, show ((a : F) ^ (c ^ 2 - 1))⁻¹ = ((c : F) / (c : F)) * (((a : F) ^ 2)⁻¹) ^ d by
      rw [div_self hcF, one_mul, inv_pow, ← pow_mul, h2_div]]
    exact val_sub_mul_lt_one v hvF (val_sub_div_lt_one v hvF hcF hpY hpX) hpow
  have hprod_ker : ∏ Q ∈ Finset.univ.erase (0 : φ.ker),
        (W.ψ (c : ℤ)).evalEval (Affine.Point.xCoord (eW.symm Q.1))
          (Affine.Point.yCoord (eW.symm Q.1)) =
      ∏ P ∈ (finite_setOf_zsmul_eq W hψa 0).toFinset.erase 0,
        (W.ψ (c : ℤ)).evalEval (Affine.Point.xCoord P) (Affine.Point.yCoord P) :=
    Finset.prod_bij (fun Q _ ↦ eW.symm Q.1)
      (fun Q hQ ↦ Finset.mem_erase.mpr ⟨fun h0 ↦ (Finset.mem_erase.mp hQ).1 (Subtype.ext
        (eW.symm.injective (by simpa using h0))),
        (Set.Finite.mem_toFinset _).mpr (eW.injective (by
          simpa [map_zsmul] using (mem_ker_mulByIntIsogeny_iff W.toAffine hψa).mp Q.2))⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (eW.symm.injective h))
      (fun P hP ↦ ⟨⟨eW P, (mem_ker_mulByIntIsogeny_iff W.toAffine hψa).mpr (by
          rw [← map_zsmul, (Set.Finite.mem_toFinset _).mp (Finset.mem_erase.mp hP).2, map_zero])⟩,
        Finset.mem_erase.mpr ⟨fun h0 ↦ (Finset.mem_erase.mp hP).1 (eW.injective (by
          simpa using congrArg Subtype.val h0)), Finset.mem_univ _⟩, by simp⟩) (fun _ _ ↦ rfl)
  have hv_Q : ∀ Q ∈ Finset.univ.erase (0 : φ.ker),
      v (tr Q.1 ψc - ι ((W.ψ (c : ℤ)).evalEval (Affine.Point.xCoord (eW.symm Q.1))
        (Affine.Point.yCoord (eW.symm Q.1)))) < 1 := fun Q hQ ↦ by
    have h := val_translation_psi_sub_lt_one W hodd 0 Q.1 (by
      rw [zero_add]; intro h0
      exact (Finset.mem_erase.mp hQ).1 (Subtype.ext (eW.symm.injective (by simpa using h0))))
    rwa [zero_add, Affine.Point.zero_def, Affine.coe_pointEquivDegreeOnePlace_zero,
      Place.valuation_infinity] at h
  have heq := val_eq_of_val_sub_lt_one v hvF hratio
    (val_sub_mul_lt_one v hvF (show v (ι constF - ι constF) < 1 by simp) hv_lhs_ratio)
    (val_sub_mul_lt_one v hvF (show v (ι (lam : F) - ι (lam : F)) < 1 by simp)
      (val_finset_prod_sub_lt_one v hvF _ _ _ hv_Q))
  rw [hprod_ker] at heq
  refine Units.ext (mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))
    (pow_ne_zero _ W.isUnit_Δ.ne_zero) : constF ≠ 0) ?_)
  have hmul := congrArg (· * (a : F) ^ (c ^ 2 - 1)) heq
  rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ haF), mul_one, mul_assoc,
    mul_comm (∏ P ∈ _, _), htors] at hmul
  rw [Units.val_one, one_mul]; exact hmul.symm

private theorem prod_translation_comp_ker
    {F : Type*} [Field F] [DecidableEq F] [IsAlgClosed F]
    {W₁ W₂ W₃ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
    (α : Isogeny W₁.toAffine W₂.toAffine) (β : Isogeny W₂.toAffine W₃.toAffine)
    [Fintype α.ker] [Fintype β.ker] [Fintype (β.comp α).ker]
    [Algebra.IsSeparable α.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    [Algebra.IsSeparable β.fieldPullback.fieldRange W₂.toAffine.FunctionField]
    (u : W₁.toAffine.FunctionFieldˣ) (v : W₂.toAffine.FunctionFieldˣ) (c : Fˣ)
    (hα : (∏ R : α.ker, Units.map (Affine.translation W₁.toAffine R.1 :
          W₁.toAffine.FunctionField →* W₁.toAffine.FunctionField) u) =
        Units.map (algebraMap F W₁.toAffine.FunctionField : F →* W₁.toAffine.FunctionField) c *
          Units.map (α.fieldPullback : W₂.toAffine.FunctionField →* W₁.toAffine.FunctionField) v) :
    (∏ T : (β.comp α).ker, Units.map (Affine.translation W₁.toAffine T.1 :
        W₁.toAffine.FunctionField →* W₁.toAffine.FunctionField) u) =
      Units.map (algebraMap F W₁.toAffine.FunctionField : F →* W₁.toAffine.FunctionField)
        (c ^ β.degree) *
      Units.map (α.fieldPullback : W₂.toAffine.FunctionField →* W₁.toAffine.FunctionField)
        (∏ S : β.ker, Units.map (Affine.translation W₂.toAffine S.1 :
          W₂.toAffine.FunctionField →* W₂.toAffine.FunctionField) v) := by
  classical
  set e₁ := Affine.Point.equivBaseChangeSelf W₁.toAffine
  set e₂ := Affine.Point.equivBaseChangeSelf W₂.toAffine
  have hmem_comp : ∀ P, e₁ P ∈ (β.comp α).ker ↔ e₂ (α.toPointHom P) ∈ β.ker := fun P ↦ by
    simp only [Isogeny.mem_ker_iff, Isogeny.comp_fieldPullback, AlgHom.mem_fieldRange,
      forall_exists_index, forall_apply_eq_imp_iff, AlgHom.comp_apply]
    exact ⟨fun h z ↦ α.fieldPullback.injective ((translation_fieldPullback α P _).symm.trans (h z)),
      fun h z ↦ (translation_fieldPullback α P _).trans (congrArg α.fieldPullback (h z))⟩
  choose sec hsec using fun S : β.ker ↦ α.toPointHom_surjective (e₂.symm S.1)
  let e : β.ker × α.ker → (β.comp α).ker := fun p ↦ ⟨e₁ (sec p.1) + p.2.1, by
    have hp2 : p.2.1 = e₁ (e₁.symm p.2.1) := (e₁.apply_symm_apply p.2.1).symm
    rw [hp2, ← map_add, hmem_comp, map_add, hsec, (α.mem_ker_iff_toPointHom_eq_zero _).mp
      (hp2 ▸ p.2.2), add_zero]; exact (e₂.apply_symm_apply p.1.1).symm ▸ p.1.2⟩
  have he_bij : Function.Bijective e := ⟨fun ⟨S₁, R₁⟩ ⟨S₂, R₂⟩ h ↦ by
      have hval := congrArg Subtype.val h
      have hP : sec S₁ + e₁.symm R₁.1 = sec S₂ + e₁.symm R₂.1 :=
        e₁.injective (by simpa [e] using hval)
      have hS : S₁ = S₂ := Subtype.ext (e₂.symm.injective (by
        have := congrArg α.toPointHom hP
        rwa [map_add, map_add, hsec, hsec,
          (α.mem_ker_iff_toPointHom_eq_zero _).mp (by rw [AddEquiv.apply_symm_apply]; exact R₁.2),
          (α.mem_ker_iff_toPointHom_eq_zero _).mp (by rw [AddEquiv.apply_symm_apply]; exact R₂.2),
          add_zero, add_zero] at this))
      subst hS; exact Prod.ext rfl (Subtype.ext (add_left_cancel hval)),
    fun T ↦ by
      have hP : T.1 = e₁ (e₁.symm T.1) := (e₁.apply_symm_apply T.1).symm
      let S : β.ker := ⟨e₂ (α.toPointHom (e₁.symm T.1)), (hmem_comp _).mp (hP ▸ T.2)⟩
      let R : α.ker := ⟨e₁ (e₁.symm T.1 - sec S), (α.mem_ker_iff_toPointHom_eq_zero _).mpr
        (by rw [map_sub, hsec, AddEquiv.symm_apply_apply, sub_self])⟩
      exact ⟨(S, R), Subtype.ext (by
        change e₁ (sec S) + e₁ (e₁.symm T.1 - sec S) = T.1
        rw [← map_add, add_sub_cancel, AddEquiv.apply_symm_apply])⟩⟩
  have hsplit : (∏ T : (β.comp α).ker, Units.map (Affine.translation W₁.toAffine T.1 :
        W₁.toAffine.FunctionField →* W₁.toAffine.FunctionField) u) =
      ∏ S : β.ker, Units.map (Affine.translation W₁.toAffine (e₁ (sec S)) :
          W₁.toAffine.FunctionField →* W₁.toAffine.FunctionField)
        (∏ R : α.ker, Units.map (Affine.translation W₁.toAffine R.1 :
          W₁.toAffine.FunctionField →* W₁.toAffine.FunctionField) u) := by
    rw [← (Equiv.ofBijective e he_bij).prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun S _ ↦ by
      rw [map_prod]; refine Finset.prod_congr rfl fun R _ ↦ Units.ext ?_
      simp only [Equiv.ofBijective_apply, e, Units.coe_map, MonoidHom.coe_ofClass]
      rw [add_comm, Affine.translation_add]; exact AlgEquiv.trans_apply _ _ _
  rw [hsplit, hα]; simp_rw [map_mul, Finset.prod_mul_distrib]; congr 1
  · rw [Finset.prod_congr (g := fun _ ↦ Units.map (algebraMap F W₁.toAffine.FunctionField :
        F →* W₁.toAffine.FunctionField) c) rfl fun _ _ ↦ Units.ext (by simp [AlgEquiv.commutes]),
      Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, β.card_ker_eq_degree,
      map_pow]
  · rw [map_prod]; refine Finset.prod_congr rfl fun S _ ↦ Units.ext ?_
    simp only [Units.coe_map, MonoidHom.coe_ofClass]
    have htr := translation_fieldPullback α (sec S) (v : W₂.toAffine.FunctionField)
    rwa [hsec, AddEquiv.apply_symm_apply] at htr

/-- **Universal Function-Field Isogeny Norm Law for Kato's Theta Function** (Kato, Prop. 1.3 (2))
over an algebraically closed field (`6 c ≠ 0`, `gcd(c, 6 · deg φ) = 1`): for every separable
isogeny `φ : W₁ → W₂`, `∏_{Q ∈ ker φ} τ_Q^*({}_c θ_{W₁}) = φ^*({}_c θ_{W₂})`. -/
theorem katoThetaFunctionField_separableIsogeny_norm
    {F : Type*} [Field F] [DecidableEq F] [IsAlgClosed F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) [Fintype φ.ker]
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    (h6 : (6 : F) ≠ 0) {c : ℕ} (hc : Nat.Coprime c (6 * φ.degree)) (hcF : (c : F) ≠ 0) :
    (∏ Q : φ.ker, Units.map (Affine.translation W₁.toAffine Q.1 :
        W₁.toAffine.FunctionField →* W₁.toAffine.FunctionField)
      (katoThetaFunctionField W₁ c hcF)) =
      Units.map (φ.fieldPullback : W₂.toAffine.FunctionField →* W₁.toAffine.FunctionField)
        (katoThetaFunctionField W₂ c hcF) := by
  classical
  have h2 : (2 : F) ≠ 0 := fun h0 ↦ h6 (by rw [show (6 : F) = 2 * 3 by norm_num, h0, zero_mul])
  have h3 : (3 : F) ≠ 0 := fun h0 ↦ h6 (by rw [show (6 : F) = 2 * 3 by norm_num, h0, mul_zero])
  have hc6 : Nat.Coprime c 6 := hc.coprime_dvd_right (dvd_mul_right 6 φ.degree)
  obtain ⟨lam, hlam⟩ := exists_const_prod_translation_katoThetaFunctionField φ hc hcF
  suffices hlam1 : lam = 1 by rw [hlam, hlam1, map_one, one_mul]
  set K₁ := W₁.toAffine.FunctionField; set K₂ := W₂.toAffine.FunctionField
  have hpow : ∀ (a : ℕ) (haF : (a : F) ≠ 0)
      (_ : ∀ (W : WeierstrassCurve F) [W.IsElliptic],
        let hψa := psiFunctionField_ne_zero W.toAffine (by exact_mod_cast haF : ((a : ℤ) : F) ≠ 0)
        let ψa := mulByIntIsogeny W.toAffine hψa
        ∀ [Fintype ψa.ker],
        (∏ Q : ψa.ker, Units.map (Affine.translation W.toAffine Q.1 :
            W.toAffine.FunctionField →* W.toAffine.FunctionField)
          (katoThetaFunctionField W c hcF)) =
          Units.map (ψa.fieldPullback : W.toAffine.FunctionField →* W.toAffine.FunctionField)
            (katoThetaFunctionField W c hcF)),
      lam ^ (a ^ 2) = lam := fun a haF hmul ↦ by
    have haZ : ((a : ℤ) : F) ≠ 0 := by exact_mod_cast haF
    set ψa₁ := mulByIntIsogeny W₁.toAffine (psiFunctionField_ne_zero W₁.toAffine haZ)
    set ψa₂ := mulByIntIsogeny W₂.toAffine (psiFunctionField_ne_zero W₂.toAffine haZ)
    have _ : Algebra.IsSeparable ψa₁.fieldPullback.fieldRange K₁ :=
      (isSeparable_mulByIntIsogeny_iff W₁.toAffine _).mpr haZ
    have _ : Algebra.IsSeparable ψa₂.fieldPullback.fieldRange K₂ :=
      (isSeparable_mulByIntIsogeny_iff W₂.toAffine _).mpr haZ
    let _ : Fintype ψa₁.ker := Fintype.ofFinite _; let _ : Fintype ψa₂.ker := Fintype.ofFinite _
    let _ : Fintype (φ.comp ψa₁).ker := Fintype.ofFinite _
    let _ : Fintype (ψa₂.comp φ).ker := Fintype.ofFinite _
    have hcomm : φ.comp ψa₁ = ψa₂.comp φ := by
      simpa [ψa₁, ψa₂, mulByIntIsogenyOfNeZero] using
        comp_mulByIntIsogenyOfNeZero φ (fun h0 ↦ haZ (by simp [h0]))
    have hway1 := prod_translation_comp_ker ψa₁ φ (katoThetaFunctionField W₁ c hcF)
      (katoThetaFunctionField W₁ c hcF) 1 (by simpa using hmul W₁)
    rw [one_pow, map_one, one_mul, hlam, map_mul] at hway1
    have hway2 := prod_translation_comp_ker φ ψa₂ (katoThetaFunctionField W₁ c hcF)
      (katoThetaFunctionField W₂ c hcF) lam hlam
    rw [hmul W₂, show ψa₂.degree = a ^ 2 by rw [degree_mulByIntIsogeny, Int.natAbs_natCast]]
      at hway2
    have hcomp_eq : (∏ T : (φ.comp ψa₁).ker, Units.map (Affine.translation W₁.toAffine T.1 :
          K₁ →* K₁) (katoThetaFunctionField W₁ c hcF)) =
        (∏ T : (ψa₂.comp φ).ker, Units.map (Affine.translation W₁.toAffine T.1 :
          K₁ →* K₁) (katoThetaFunctionField W₁ c hcF)) :=
      Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ ↦ by rw [congrArg Isogeny.ker hcomm]) _ _
        fun _ ↦ rfl
    have hpb_eq : Units.map (ψa₁.fieldPullback : K₁ →* K₁)
        (Units.map (φ.fieldPullback : K₂ →* K₁) (katoThetaFunctionField W₂ c hcF)) =
        Units.map (φ.fieldPullback : K₂ →* K₁)
          (Units.map (ψa₂.fieldPullback : K₂ →* K₂) (katoThetaFunctionField W₂ c hcF)) :=
      Units.ext (by
        simp only [Units.coe_map, MonoidHom.coe_ofClass]
        exact AlgHom.congr_fun (by rw [← Isogeny.comp_fieldPullback, ← Isogeny.comp_fieldPullback,
          hcomm] : ψa₁.fieldPullback.comp φ.fieldPullback =
            φ.fieldPullback.comp ψa₂.fieldPullback) _)
    have hlam_alg : Units.map (ψa₁.fieldPullback : K₁ →* K₁)
        (Units.map (algebraMap F K₁ : F →* K₁) lam) =
        Units.map (algebraMap F K₁ : F →* K₁) lam :=
      Units.ext (ψa₁.fieldPullback.commutes _)
    rw [hway1, hway2, hlam_alg, hpb_eq] at hcomp_eq
    exact Units.ext ((algebraMap F K₁).injective (by
      simpa using congrArg Units.val (mul_right_cancel hcomp_eq).symm))
  have h4 := hpow 2 h2 fun W _ ↦ katoThetaFunctionField_mulByInt_norm_of_torsionProd W h2 hc6
    (hc6.coprime_dvd_right (by norm_num : 2 ∣ 6)) hcF (prod_evalEval_ψ_twoTorsion W h2 hc6)
  have h9 := hpow 3 h3 fun W _ ↦ katoThetaFunctionField_mulByInt_norm_of_torsionProd W h3 hc6
    (hc6.coprime_dvd_right (by norm_num : 3 ∣ 6)) hcF (prod_evalEval_ψ_threeTorsion W h2 h3 hc6)
  have h3_eq : lam ^ 3 = 1 := mul_right_cancel (by
    rw [← pow_succ, one_mul]; simpa only [show (2 ^ 2 : ℕ) = 4 by norm_num] using h4)
  have h8_eq : lam ^ 8 = 1 := mul_right_cancel (by
    rw [← pow_succ, one_mul]; simpa only [show (3 ^ 2 : ℕ) = 9 by norm_num] using h9)
  calc lam = lam * lam ^ 8 := by rw [h8_eq, mul_one]
    _ = (lam ^ 3) ^ 3 := by rw [← pow_succ', ← pow_mul]
    _ = 1 := by rw [h3_eq, one_pow]

private theorem katoTheta_separableIsogeny_pointwise_norm {F : Type*} [Field F] [DecidableEq F]
    [IsAlgClosed F] {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) [Fintype φ.ker]
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    (h6 : (6 : F) ≠ 0) {c : ℕ} (hc : Nat.Coprime c (6 * φ.degree)) (hcF : (c : F) ≠ 0)
    {x y x' y' : F} (hns : W₁.toAffine.Nonsingular x y) (hns' : W₂.toAffine.Nonsingular x' y')
    (hnot : Affine.Point.equivBaseChangeSelf W₁.toAffine (.some x y hns) ∉ φ.ker)
    (hvX : (Affine.CoordinateRing.pointPlace hns.left).valuation W₁.toAffine.FunctionField
      (φ.fieldPullback W₂.toAffine.genericX - algebraMap F W₁.toAffine.FunctionField x') < 1)
    (hψ_Q : ∀ Q : φ.ker, IsUnit ((W₁.ψ (c : ℕ)).evalEval
      (Affine.Point.xCoord (.some x y hns +
        (Affine.Point.equivBaseChangeSelf W₁.toAffine).symm Q.1))
      (Affine.Point.yCoord (.some x y hns +
        (Affine.Point.equivBaseChangeSelf W₁.toAffine).symm Q.1))))
    (hψ' : IsUnit ((W₂.ψ (c : ℕ)).evalEval x' y')) :
    (∏ Q : φ.ker, katoTheta W₁ c
      (Affine.Point.xCoord (.some x y hns +
        (Affine.Point.equivBaseChangeSelf W₁.toAffine).symm Q.1))
      (Affine.Point.yCoord (.some x y hns +
        (Affine.Point.equivBaseChangeSelf W₁.toAffine).symm Q.1))
      W₁.isUnit_Δ (hψ_Q Q)) = katoTheta W₂ c x' y' W₂.isUnit_Δ hψ' := by
  classical
  have hodd := not_even_of_coprime_six (hc.coprime_dvd_right (dvd_mul_right 6 φ.degree))
  set K₁ := W₁.toAffine.FunctionField; set ι := algebraMap F K₁
  set ψ₁ := psiFunctionField W₁.toAffine (c : ℤ); set ψ₂ := psiFunctionField W₂.toAffine (c : ℤ)
  set tr := Affine.translation W₁.toAffine; set e₁ := Affine.Point.equivBaseChangeSelf W₁.toAffine
  have hff := congrArg (Units.coeHom K₁) (katoThetaFunctionField_separableIsogeny_norm φ h6 hc hcF)
  simp only [map_prod, Units.coeHom_apply, katoThetaFunctionField, Units.val_inv_eq_inv_val,
    Units.coe_map, MonoidHom.coe_ofClass, coe_katoThetaSignUnit, Units.val_mk0, IsUnit.unit_spec,
    map_mul, map_pow, map_inv₀, map_neg, map_one, AlgEquiv.commutes, AlgHom.commutes] at hff
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.prod_inv_distrib] at hff
  set v := (Affine.CoordinateRing.pointPlace hns.left).valuation K₁
  have hvF : ∀ r : F, v (ι r) ≤ 1 := fun r ↦ by
    rw [IsScalarTower.algebraMap_apply F W₁.toAffine.CoordinateRing K₁,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
  have hv_pb : v (φ.fieldPullback ψ₂ - ι ((W₂.ψ (c : ℤ)).evalEval x' y')) < 1 := by
    have hpb : φ.fieldPullback ψ₂ = Polynomial.aeval (φ.fieldPullback W₂.toAffine.genericX)
        (W₂.preΨ (c : ℤ)) := by
      dsimp only [ψ₂]
      rw [psiFF_eq_preΨ _ hodd, algMap_poly_eq_aeval, Polynomial.aeval_algHom_apply]
    rw [hpb, evalEval_ψ_eq_evalEval_Ψ _ hns'.left (c : ℤ), evalEval_Ψ_odd _ (c : ℤ) hodd]
    exact val_aeval_sub_lt_one v hvF hvX _
  have hv_Q : ∀ Q ∈ (Finset.univ : Finset φ.ker),
      v (tr Q.1 ψ₁ - ι ((W₁.ψ (c : ℤ)).evalEval (Affine.Point.xCoord (.some x y hns + e₁.symm Q.1))
        (Affine.Point.yCoord (.some x y hns + e₁.symm Q.1)))) < 1 := fun Q _ ↦ by
    have hne : (.some x y hns : W₁.toAffine.Point) + e₁.symm Q.1 ≠ 0 := fun h0 ↦ hnot (by
      rw [eq_neg_of_add_eq_zero_left h0, map_neg, AddEquiv.apply_symm_apply]
      exact φ.ker.neg_mem Q.2)
    simpa [v, ι, ψ₁, tr, e₁, Affine.coe_pointEquivDegreeOnePlace_some, Place.valuation_ofPrime]
      using val_translation_psi_sub_lt_one W₁ hodd (.some x y hns) Q.1 hne
  set c₁ : F := ((-1 : F) ^ ((c - 1) / 2)) ^ Fintype.card φ.ker *
    (W₁.Δ ^ ((c ^ 2 - 1) / 12)) ^ Fintype.card φ.ker
  set c₂ : F := (-1 : F) ^ ((c - 1) / 2) * W₂.Δ ^ ((c ^ 2 - 1) / 12)
  have hcleared : ι c₁ * φ.fieldPullback ψ₂ = ι c₂ * ∏ Q : φ.ker, tr Q.1 ψ₁ := by
    have hprod_ne : ∏ Q : φ.ker, tr Q.1 ψ₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q _ ↦
      (map_ne_zero_iff (tr Q.1) (tr Q.1).injective).mpr
        (psiFunctionField_ne_zero W₁.toAffine (by exact_mod_cast hcF))
    have hpb_ne : φ.fieldPullback ψ₂ ≠ 0 := (map_ne_zero_iff _ φ.fieldPullback.injective).mpr
      (psiFunctionField_ne_zero W₂.toAffine (by exact_mod_cast hcF))
    change ((-1 : K₁) ^ ((c - 1) / 2)) ^ Fintype.card φ.ker *
        (ι W₁.Δ ^ ((c ^ 2 - 1) / 12)) ^ Fintype.card φ.ker * (∏ Q : φ.ker, tr Q.1 ψ₁)⁻¹ =
      (-1 : K₁) ^ ((c - 1) / 2) * ι W₂.Δ ^ ((c ^ 2 - 1) / 12) * (φ.fieldPullback ψ₂)⁻¹ at hff
    have hm := congrArg (· * (∏ Q : φ.ker, tr Q.1 ψ₁) * φ.fieldPullback ψ₂) hff
    simp only [c₁, c₂, map_mul, map_pow, map_neg, map_one]; field_simp [hprod_ne, hpb_ne] at hm
    linear_combination hm
  have heqF := val_eq_of_val_sub_lt_one v hvF hcleared
    (val_sub_mul_lt_one v hvF (show v (ι c₁ - ι c₁) < 1 by simp) hv_pb)
    (val_sub_mul_lt_one v hvF (show v (ι c₂ - ι c₂) < 1 by simp)
      (val_finset_prod_sub_lt_one v hvF Finset.univ _ _ hv_Q))
  have hprodψ_ne : ∏ Q : φ.ker, (W₁.ψ (c : ℤ)).evalEval
      (Affine.Point.xCoord (.some x y hns + e₁.symm Q.1))
      (Affine.Point.yCoord (.some x y hns + e₁.symm Q.1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun Q _ ↦ (hψ_Q Q).ne_zero
  dsimp only [c₁, c₂, e₁] at heqF hprodψ_ne
  refine Units.ext ?_
  rw [← Units.coeHom_apply, ← Units.coeHom_apply]
  simp only [map_prod, Units.coeHom_apply, katoTheta_def, Units.val_mul, Units.val_pow_eq_pow_val,
    coe_katoThetaSignUnit, Units.val_inv_eq_inv_val, IsUnit.unit_spec]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.prod_inv_distrib]
  field_simp [hprodψ_ne, hψ'.ne_zero]; linear_combination heqF

/-- **Universal Pointwise Vélu Isogeny Norm Law for `katoTheta`** (Kato, Prop. 1.3 (2)):
over any algebraically closed field `F` with `6 c ≠ 0`, for any elliptic curve `W / F`, finite
subgroup `Φ ≤ W(F)` with `gcd(c, 6 · |Φ|) = 1`, and affine point `P = (x, y) ∉ Φ`,
`∏_{Q ∈ Φ} {}_c θ_W(P + Q) = {}_c θ_{W/Φ}(veluImagePoint W Φ P)` in `Fˣ`. -/
theorem katoTheta_veluIsogeny_norm {F : Type*} [Field F] [DecidableEq F] [IsAlgClosed F]
    (W : WeierstrassCurve F) [W.IsElliptic] (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ]
    (h6 : (6 : F) ≠ 0) {c : ℕ} (hc : Nat.Coprime c (6 * Nat.card Φ)) (hcF : (c : F) ≠ 0)
    {x y : F} (hns : W.toAffine.Nonsingular x y)
    (hnot : Affine.Point.equivBaseChangeSelf W.toAffine (.some x y hns) ∉ Φ)
    (hψ_Q : ∀ Q : Φ, IsUnit ((W.ψ (c : ℕ)).evalEval
      (Affine.Point.xCoord (.some x y hns +
        (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q.1))
      (Affine.Point.yCoord (.some x y hns +
        (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q.1))))
    (hψ' : IsUnit (((Affine.veluCurve W.toAffine Φ).ψ (c : ℕ)).evalEval
      (veluImageX W.toAffine Φ (.some x y hns)) (veluImageY W.toAffine Φ (.some x y hns)))) :
    (∏ Q : Φ, katoTheta W c
      (Affine.Point.xCoord (.some x y hns +
        (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q.1))
      (Affine.Point.yCoord (.some x y hns +
        (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q.1))
      W.isUnit_Δ (hψ_Q Q)) =
    katoTheta (Affine.veluCurve W.toAffine Φ) c
      (veluImageX W.toAffine Φ (.some x y hns)) (veluImageY W.toAffine Φ (.some x y hns))
      (Affine.veluCurve W.toAffine Φ).isUnit_Δ hψ' := by
  classical
  let φ := Affine.veluIsogeny W.toAffine Φ; let _ : Fintype φ.ker := Fintype.ofFinite _
  have hker := Affine.ker_veluIsogeny W.toAffine Φ
  have hvX := veluX_sub_veluImageX_lt_one W.toAffine Φ hns hnot
  rw [← Affine.fieldPullback_veluIsogeny_genericX] at hvX
  rw [← katoTheta_separableIsogeny_pointwise_norm φ h6
    (by simpa [φ, Affine.degree_veluIsogeny] using hc) hcF hns
    (nonsingular_veluImage W.toAffine Φ hns hnot) (by rwa [hker]) hvX
    (fun Q ↦ hψ_Q ⟨Q.1, (SetLike.ext_iff.mp hker Q.1).mp Q.2⟩) hψ']
  exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ ↦ by rw [hker]) _ _ fun _ ↦ rfl

/-- **Universal Pointwise Multiplication-by-`m` Norm Law for `katoTheta`** (Kato, Prop. 1.3 (2)):
over an algebraically closed field `F` with `6 m c ≠ 0` and `gcd(c, 6 m) = 1`, for every elliptic
curve `W / F`, finite set `S` of all `m`-torsion points `W[m]`, and affine point `P = (x, y)` with
`m • P = (xm, ym)` affine, `∏_{Q ∈ W[m]} {}_c θ_W(P + Q) = {}_c θ_W(m • P)` in `Fˣ`. -/
theorem katoTheta_mulByInt_norm {F : Type*} [Field F] [DecidableEq F] [IsAlgClosed F]
    (W : WeierstrassCurve F) [W.IsElliptic] {m c : ℕ}
    (h6 : (6 : F) ≠ 0) (hmF : (m : F) ≠ 0) (hc : Nat.Coprime c (6 * m)) (hcF : (c : F) ≠ 0)
    (S : Finset W.toAffine.Point) (hS : ∀ Q : W.toAffine.Point, Q ∈ S ↔ (m : ℤ) • Q = 0)
    {x y xm ym : F} (hns : W.toAffine.Nonsingular x y) (hnsm : W.toAffine.Nonsingular xm ym)
    (hmP : (m : ℤ) • Affine.Point.some (W' := W.toAffine) x y hns = Affine.Point.some xm ym hnsm)
    (hψ_Q : ∀ Q ∈ S, IsUnit ((W.ψ (c : ℕ)).evalEval
      (Affine.Point.xCoord (.some x y hns + Q)) (Affine.Point.yCoord (.some x y hns + Q))))
    (hψm : IsUnit ((W.ψ (c : ℕ)).evalEval xm ym)) :
    (∏ Q : S, katoTheta W c
      (Affine.Point.xCoord (.some x y hns + Q.1)) (Affine.Point.yCoord (.some x y hns + Q.1))
      W.isUnit_Δ (hψ_Q Q.1 Q.2)) = katoTheta W c xm ym W.isUnit_Δ hψm := by
  classical
  have hmZ : ((m : ℤ) : F) ≠ 0 := by exact_mod_cast hmF
  have hψm_ne := psiFunctionField_ne_zero W.toAffine hmZ
  let φ := mulByIntIsogeny W.toAffine hψm_ne; let _ : Fintype φ.ker := Fintype.ofFinite _
  have _ : Algebra.IsSeparable φ.fieldPullback.fieldRange W.toAffine.FunctionField :=
    (isSeparable_mulByIntIsogeny_iff W.toAffine hψm_ne).mpr hmZ
  have hcφ : Nat.Coprime c (6 * φ.degree) := by
    rw [degree_mulByIntIsogeny, Int.natAbs_natCast]
    exact (hc.coprime_dvd_right (dvd_mul_right 6 m)).mul_right
      ((hc.coprime_dvd_right (dvd_mul_left m 6)).pow_right 2)
  have hnot : Affine.Point.equivBaseChangeSelf W.toAffine (.some x y hns) ∉ φ.ker := fun hmem ↦ by
    have h0 : (m : ℤ) • Affine.Point.some x y hns = 0 :=
      (Affine.Point.equivBaseChangeSelf W.toAffine).injective (by
        simpa [map_zsmul] using (mem_ker_mulByIntIsogeny_iff W.toAffine hψm_ne).mp hmem)
    rw [hmP] at h0; exact (by simp : (Affine.Point.some xm ym hnsm : W.toAffine.Point) ≠ 0) h0
  have hvX : (Affine.CoordinateRing.pointPlace hns.left).valuation W.toAffine.FunctionField
      (φ.fieldPullback W.toAffine.genericX - algebraMap F W.toAffine.FunctionField xm) < 1 := by
    have heq := (isEquiv_comap_pointPlace_iff W hns hψm_ne hnsm).mpr hmP
    have hlt := Affine.valuation_pointPlace_genericX_sub_lt_one W.toAffine hnsm.left
    rw [Place.valuation_ofPrime] at hlt
    simpa [φ, Valuation.comap_apply, map_sub, AlgHom.commutes,
      fieldPullback_mulByIntIsogeny_genericX] using
      (Valuation.isEquiv_iff_val_lt_one.mp heq).mpr hlt
  rw [← katoTheta_separableIsogeny_pointwise_norm φ h6 hcφ hcF hns hnsm hnot hvX
    (fun Q ↦ hψ_Q _ ((hS _).mpr ((Affine.Point.equivBaseChangeSelf W.toAffine).injective (by
      simpa [map_zsmul] using (mem_ker_mulByIntIsogeny_iff W.toAffine hψm_ne).mp Q.2)))) hψm]
  let eT : S ≃ φ.ker :=
    { toFun := fun Q ↦ ⟨Affine.Point.equivBaseChangeSelf W.toAffine Q.1,
        (mem_ker_mulByIntIsogeny_iff W.toAffine hψm_ne).mpr
          (by rw [← map_zsmul, (hS Q.1).mp Q.2, map_zero])⟩
      invFun := fun Q ↦ ⟨(Affine.Point.equivBaseChangeSelf W.toAffine).symm Q.1,
        (hS _).mpr ((Affine.Point.equivBaseChangeSelf W.toAffine).injective (by
          simpa [map_zsmul] using (mem_ker_mulByIntIsogeny_iff W.toAffine hψm_ne).mp Q.2))⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  exact Fintype.prod_equiv eT _ _ fun _ ↦ by simp [eT]

end KatoThetaIsogenyNorm

end PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

end
