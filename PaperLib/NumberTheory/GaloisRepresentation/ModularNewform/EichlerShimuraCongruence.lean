/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CanonicalSubgroupReduction
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.GaussDivisorReduction
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveDescent
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.SpanDivisorAction

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveDescent
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import TauCeti.FieldTheory.FunctionField.Place.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.PurelyInseparable

/-!
# Eichler–Shimura and Igusa–Kronecker Congruences in `CorrZero` and on `Pic⁰[n]`

This module proves the characteristic-`ℓ` Eichler–Shimura congruence in the Weil–Deuring
correspondence ring `CorrZero hF hex` and deduces the Igusa–Kronecker Frobenius congruence on
prime-to-`ℓ` torsion subgroups `Pic⁰[n]` of algebraic curves over `ℚ` under standard Lean axioms:

1. **Explicit Frobenius, Verschiebung, and Automorphism Divisor Actions**:
   * `frobPlace`: the canonical place bijection on `GeomFunctionField (ZMod ℓ) F hF hex` induced
     by the purely inseparable relative `ℓ`-power Frobenius `geomRelFrobeniusAlgHom hF hex`,
     raising `ZMod ℓ`-rational coordinates to their `ℓ`-th powers (`placeEval_frobPlace_eq_pow`).
   * `spanDivEnd_verschiebung_ofPoint` and `spanDivEnd_frob_ofPoint`: explicit point-divisor
     formulas `Ver(P) = [frobPlace P]` and `Frob(P) = ℓ • [frobPlace⁻¹ P]`, together with their
     exact actions on `Pic⁰` differences (`corrZeroToEnd_frob_add_verschiebung_aut_ptDiff`).
   * `cofinite_ordinary_places_of_nonconstant_jInvariant`: for any nonconstant `j`-invariant
     function on a curve over `AlgebraicClosure (ZMod ℓ)`, all but finitely many places are
     finite and ordinary (combining `OrdinaryTorsionReduction.finite_supersingular_jInvariant`
     with finiteness of supports of principal divisors).
2. **Eichler–Shimura Congruence in `CorrZero`**:
   * `eichlerShimura_corrZero_of_cofinite_ptDiff` and `eichlerShimura_corrZero_of_redDiv`:
     via weak-approximation constant-divisor vanishing
     (`SpanDivisorAction.picZeroEnd_eq_zero_of_cofinite_const`), agreement with
     `[frobPlace (autPlace σ P)] + ℓ • [frobPlace⁻¹ P]` at cofinitely many ordinary places
     forces the exact correspondence identity
     `T_red = frobCorr hF hex + verschiebungCorr hF hex * autCorr hF hex σ` in `CorrZero hF hex`.
   * `eichlerShimura_quadratic_frobCorr`, `eichlerShimura_quadratic_frobCorr_modCurve`, and
     `eichlerShimura_quadratic_verschiebungAut`: multiplying by `frobCorr` (or by
     `verschiebungCorr * autCorr σ`) using `verschiebungCorr_mul_frobCorr` and
     `autCorr_comm_frobCorr` yields the exact quadratic congruences
     `frobCorr ^ 2 - T_red * frobCorr + ⟨ℓ⟩ * ℓ = 0` (as required by `CastelnuovoHeckeCutout`)
     and `(verschiebungCorr * ⟨ℓ⟩) ^ 2 - T_red * (verschiebungCorr * ⟨ℓ⟩) + ⟨ℓ⟩ * ℓ = 0`.
3. **Igusa–Kronecker Congruence on `Pic⁰[n]`**:
   * `inertia_le_ker_galoisActionPicZeroTorsion_of_redPic_injective`: injectivity of `redPic` on
     `Pic⁰[n]` plus trivial inertia reduction implies `Q.inertia ≤ ker(galoisActionPicZeroTorsion)`.
   * `redPicZero_intertwines_autPicZeroEquiv_of_divisor_compat`: divisor-level compatibility lifts
     to `redPicZero`-intertwining on all of `Pic⁰`.
   * `igusaKronecker_torsion_of_corrZero_quadratic`, `igusaKronecker_of_eichlerShimura_frob`,
     `igusaKronecker_of_eichlerShimura_verschiebungAut`, and
     `cyclotomicDiamondTwistedGaloisAction`: deduce the exact Igusa–Kronecker identity
     `σ(σ(t)) - T_ℓ(σ(t)) + ℓ • ⟨ℓ⟩(t) = 0` on `Pic⁰(F_Q)[n]` (matching
     `ModularCurveDescent.HasAlgModelAndIgusa`).

## References

* M. Eichler, *Quaternäre quadratische Formen und die Riemannsche Vermutung für die
  Kongruenzzetafunktion*, Arch. Math. **5** (1954), 355–366.
* G. Shimura, *Correspondances modulaires et les fonctions ζ de courbes algébriques*,
  J. Math. Soc. Japan **10** (1958), 1–28.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publ. Math. Soc.
  Japan **11**, Princeton Univ. Press (1971), Chapter 7.
* J.-I. Igusa, *Kroneckerian model of fields of elliptic modular functions*, Amer. J. Math. **81**
  (1959), 561–577.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  **254**, Springer (2009), Chapters I and III.
-/

public section

open IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ConstantExtensionPlaces
open PaperLib.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
open PaperLib.GaloisRepresentation.ModularNewform.GaussDivisorReduction
open PaperLib.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveDescent
open PaperLib.GaloisRepresentation.ModularNewform.OrdinaryTorsionReduction
open PaperLib.GaloisRepresentation.ModularNewform.SpanDivisorAction
open scoped BigOperators IntermediateField NumberField TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.EichlerShimuraCongruence

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

universe u v

/-! ### 1. Point-Difference Classes, Relative Frobenius on Places, and Divisor Actions -/

section PointDiffAndFrobenius

/-- Degree-zero Picard class `[P - P_base] ∈ Pic⁰(F / k)` over an algebraically closed field `k`. -/
noncomputable def ptDiff {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P P_base : Place k F) : (Divisor.degreeClass hF).ker :=
  ⟨(Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P - WeilDivisor.ofPoint P_base), by
    simp [Divisor.degree_ofPoint, Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hF]⟩

@[simp]
theorem coe_ptDiff {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P P_base : Place k F) :
    (ptDiff hF P P_base : (Place.orderSystem hF).ClassGroup) =
      (Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P - WeilDivisor.ofPoint P_base) := by
  rfl

@[simp]
theorem ptDiff_self {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) : ptDiff hF P P = 0 := by
  apply Subtype.ext; change (Place.orderSystem hF).divisorClass _ = 0; rw [sub_self, map_zero]

theorem ptDiff_sub_ptDiff {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P Q R : Place k F) :
    ptDiff hF P R - ptDiff hF Q R = ptDiff hF P Q := by
  apply Subtype.ext
  change (Place.orderSystem hF).divisorClass _ - (Place.orderSystem hF).divisorClass _ =
    (Place.orderSystem hF).divisorClass _
  rw [← map_sub]; congr 1; abel

private theorem placeEquivOfAlgEquiv_id_fieldRange {k F : Type*} [Field k] [Field F] [Algebra k F]
    (R : Place k F) :
    let _ := finiteDimensional_id_fieldRange k F
    let eId : F ≃ₐ[k] (AlgHom.id k F).fieldRange := AlgEquiv.ofInjectiveField (AlgHom.id k F)
    (placeEquivOfAlgEquiv eId).symm (R.restrict k (AlgHom.id k F).fieldRange) = R := by
  intro _ eId
  refine Place.eq_of_integers_le fun x hx ↦ ?_
  rw [Place.mem_integers_iff, placeEquivOfAlgEquiv_valuation_symm, ← Place.mem_integers_iff,
    Place.mem_integers_restrict_iff] at hx
  exact hx

private theorem restrict_eq_placeEquiv_id_iff {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P R : Place k F) :
    let _ := finiteDimensional_id_fieldRange k F
    let eId : F ≃ₐ[k] (AlgHom.id k F).fieldRange := AlgEquiv.ofInjectiveField (AlgHom.id k F)
    R.restrict k (AlgHom.id k F).fieldRange = placeEquivOfAlgEquiv eId P ↔ R = P := by
  intro _ eId
  constructor
  · intro h
    have h' := congrArg (placeEquivOfAlgEquiv eId).symm h
    rw [Equiv.symm_apply_apply, placeEquivOfAlgEquiv_id_fieldRange] at h'
    exact h'
  · rintro rfl
    exact (Equiv.symm_apply_eq _).mp (placeEquivOfAlgEquiv_id_fieldRange R)

private theorem ramificationIdx_id_fieldRange {k F : Type*} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (R : Place k F) :
    let _ := finiteDimensional_id_fieldRange k F
    Place.ramificationIdx (AlgHom.id k F).fieldRange R = 1 := by
  intro _
  have hfin : Module.finrank (AlgHom.id k F).fieldRange F = 1 :=
    finrank_algEquiv_fieldRange (AlgEquiv.refl : F ≃ₐ[k] F)
  have _ : IsPurelyInseparable (AlgHom.id k F).fieldRange F :=
    isPurelyInseparable_algEquiv_fieldRange (AlgEquiv.refl : F ≃ₐ[k] F)
  have hF_ran : IsFunctionField k (AlgHom.id k F).fieldRange := hF.of_isAlgebraic_top
  have hmul := Place.ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable
    k (AlgHom.id k F).fieldRange hF_ran R
  rw [CorrSpanFunctoriality.relativeDegree_eq_one_of_isAlgClosed hF_ran hF R, mul_one, hfin] at hmul
  exact hmul

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {F : Type v} [Field F] [Algebra (ZMod ℓ) F]
  (hF : IsFunctionField (ZMod ℓ) F) (hex : IsIntegrallyClosedIn (ZMod ℓ) F)

/-- Canonical place bijection on `GeomFunctionField (ZMod ℓ) F hF hex` induced by the purely
inseparable relative `ℓ`-power Frobenius `geomRelFrobeniusAlgHom hF hex`. On `ZMod ℓ`-rational
coordinates, `frobPlace` raises evaluations to their `ℓ`-th power (`placeEval_frobPlace_eq_pow`). -/
noncomputable def frobPlace :
    Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex) ≃
      Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex) :=
  let φ := geomRelFrobeniusAlgHom hF hex
  let hdata := finrank_and_purelyInseparable_geomRelFrobenius hF hex
  let _ := hdata.1
  let _ := hdata.2.1
  let eφ : GeomFunctionField (ZMod ℓ) F hF hex ≃ₐ[AlgebraicClosure (ZMod ℓ)] φ.fieldRange :=
    AlgEquiv.ofInjectiveField φ
  let eqφ := placeEquivOfAlgEquiv eφ
  let resφ := Equiv.ofBijective
    (fun R : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex) ↦
      R.restrict (AlgebraicClosure (ZMod ℓ)) φ.fieldRange)
    (Place.restrict_bijective_of_isPurelyInseparable (AlgebraicClosure (ZMod ℓ)) φ.fieldRange
      (isFunctionField_geomFunctionField hF hex))
  resφ.trans eqφ.symm

theorem frobPlace_mem_integers_iff
    (P : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
    (z : GeomFunctionField (ZMod ℓ) F hF hex) :
    z ∈ (frobPlace hF hex P).integers ↔ geomRelFrobeniusAlgHom hF hex z ∈ P.integers := by
  let φ := geomRelFrobeniusAlgHom hF hex
  let _ := (finrank_and_purelyInseparable_geomRelFrobenius hF hex).1
  let eφ : GeomFunctionField (ZMod ℓ) F hF hex ≃ₐ[AlgebraicClosure (ZMod ℓ)] φ.fieldRange :=
    AlgEquiv.ofInjectiveField φ
  dsimp only [frobPlace, Equiv.trans_apply, Equiv.ofBijective_apply]
  rw [Place.mem_integers_iff, placeEquivOfAlgEquiv_valuation_symm eφ, ← Place.mem_integers_iff,
    Place.mem_integers_restrict_iff]
  rfl

theorem frobPlace_valuation_lt_one_iff
    (P : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
    (z : GeomFunctionField (ZMod ℓ) F hF hex) :
    (frobPlace hF hex P).valuation z < 1 ↔
      P.valuation (geomRelFrobeniusAlgHom hF hex z) < 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hφz : geomRelFrobeniusAlgHom hF hex z ≠ 0 := (_root_.map_ne_zero _).mpr hz
    have hv1 : 0 < (frobPlace hF hex P).valuation z :=
      zero_lt_iff.mpr (mt (Valuation.zero_iff _).mp hz)
    have hv2 : 0 < P.valuation (geomRelFrobeniusAlgHom hF hex z) :=
      zero_lt_iff.mpr (mt (Valuation.zero_iff _).mp hφz)
    rw [← not_le, ← inv_le_one₀ hv1, ← map_inv₀, ← Place.mem_integers_iff,
      frobPlace_mem_integers_iff, map_inv₀, Place.mem_integers_iff, map_inv₀, inv_le_one₀ hv2,
      not_le]

theorem frobPlace_symm_mem_integers_iff
    (P : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
    (z : GeomFunctionField (ZMod ℓ) F hF hex) :
    geomRelFrobeniusAlgHom hF hex z ∈ ((frobPlace hF hex).symm P).integers ↔ z ∈ P.integers := by
  rw [← frobPlace_mem_integers_iff hF hex ((frobPlace hF hex).symm P) z, Equiv.apply_symm_apply]

theorem frobPlace_restrict_eq
    (P : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex)) :
    let φ := geomRelFrobeniusAlgHom hF hex
    let _ := (finrank_and_purelyInseparable_geomRelFrobenius hF hex).1
    let eφ : GeomFunctionField (ZMod ℓ) F hF hex ≃ₐ[AlgebraicClosure (ZMod ℓ)] φ.fieldRange :=
      AlgEquiv.ofInjectiveField φ
    P.restrict (AlgebraicClosure (ZMod ℓ)) φ.fieldRange =
      placeEquivOfAlgEquiv eφ (frobPlace hF hex P) := by
  intro φ _ eφ
  dsimp only [frobPlace, Equiv.trans_apply, Equiv.ofBijective_apply]
  rw [Equiv.apply_symm_apply]

/-- For any function `z` fixed by the relative `ℓ`-power Frobenius up to `ℓ`-th power
(`geomRelFrobeniusAlgHom z = z ^ ℓ`, in particular every `ZMod ℓ`-rational function from `F`),
`frobPlace` raises its evaluation at `P` to the `ℓ`-th power. -/
theorem placeEval_frobPlace_eq_pow
    (P : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
    {z : GeomFunctionField (ZMod ℓ) F hF hex}
    (hz_frob : geomRelFrobeniusAlgHom hF hex z = z ^ ℓ) (hz : z ∈ P.integers) :
    ∃ hz' : z ∈ (frobPlace hF hex P).integers,
      placeEval (isFunctionField_geomFunctionField hF hex) (frobPlace hF hex P) ⟨z, hz'⟩ =
        (placeEval (isFunctionField_geomFunctionField hF hex) P ⟨z, hz⟩) ^ ℓ := by
  let kbar := AlgebraicClosure (ZMod ℓ)
  let Fbar := GeomFunctionField (ZMod ℓ) F hF hex
  let hFbar := isFunctionField_geomFunctionField hF hex
  have _ : CharP Fbar ℓ :=
    charP_of_injective_algebraMap (algebraMap (ZMod ℓ) Fbar).injective ℓ
  have _ : ExpChar Fbar ℓ := ExpChar.prime hℓ.out
  have hz' : z ∈ (frobPlace hF hex P).integers := by
    rw [frobPlace_mem_integers_iff, hz_frob]
    exact P.integers.pow_mem hz ℓ
  refine ⟨hz', ?_⟩
  let c : kbar := placeEval hFbar P ⟨z, hz⟩
  have hc_mem : ⟨z, hz⟩ - algebraMap kbar P.integers c ∈ maximalIdeal P.integers := by
    rw [← placeEval_eq_zero_iff hFbar P, map_sub, AlgHom.commutes]; exact sub_self c
  have hc_lt : P.valuation (z - algebraMap kbar Fbar c) < 1 := by
    have h1 := P.mem_maximalIdeal_iff_valuation_lt_one.mp hc_mem
    change P.valuation (P.integers.subtype (⟨z, hz⟩ - algebraMap kbar P.integers c)) < 1 at h1
    rwa [map_sub] at h1
  have hdiff_lt : (frobPlace hF hex P).valuation (z - algebraMap kbar Fbar (c ^ ℓ)) < 1 := by
    rw [frobPlace_valuation_lt_one_iff, map_sub, AlgHom.commutes, hz_frob, map_pow,
      ← sub_pow_expChar, map_pow]
    exact pow_lt_one₀ zero_le hc_lt hℓ.out.ne_zero
  have hdiff_mem :
      ⟨z, hz'⟩ - algebraMap kbar (frobPlace hF hex P).integers (c ^ ℓ) ∈
        maximalIdeal (frobPlace hF hex P).integers := by
    refine (frobPlace hF hex P).mem_maximalIdeal_iff_valuation_lt_one.mpr ?_
    change (frobPlace hF hex P).valuation ((frobPlace hF hex P).integers.subtype
      (⟨z, hz'⟩ - algebraMap kbar (frobPlace hF hex P).integers (c ^ ℓ))) < 1
    rwa [map_sub]
  have heval0 := (placeEval_eq_zero_iff hFbar (frobPlace hF hex P) _).mpr hdiff_mem
  rw [map_sub, AlgHom.commutes] at heval0
  exact sub_eq_zero.mp heval0

/-- Companion evaluation identity for `(frobPlace hF hex).symm`: the `ℓ`-th power of evaluation at
`frobPlace⁻¹ P` recovers evaluation at `P`. -/
theorem placeEval_frobPlace_symm_pow_eq
    (P : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
    {z : GeomFunctionField (ZMod ℓ) F hF hex}
    (hz_frob : geomRelFrobeniusAlgHom hF hex z = z ^ ℓ) (hz : z ∈ P.integers) :
    ∃ hz' : z ∈ ((frobPlace hF hex).symm P).integers,
      (placeEval (isFunctionField_geomFunctionField hF hex) ((frobPlace hF hex).symm P)
        ⟨z, hz'⟩) ^ ℓ = placeEval (isFunctionField_geomFunctionField hF hex) P ⟨z, hz⟩ := by
  have hz' : z ∈ ((frobPlace hF hex).symm P).integers := by
    rw [Place.mem_integers_iff]
    by_contra hgt
    have h1 : 1 < (((frobPlace hF hex).symm P).valuation z) ^ ℓ :=
      one_lt_pow₀ (not_le.mp hgt) hℓ.out.ne_zero
    rw [← map_pow, ← hz_frob] at h1
    have hmem : geomRelFrobeniusAlgHom hF hex z ∈ ((frobPlace hF hex).symm P).integers :=
      (frobPlace_symm_mem_integers_iff hF hex P z).mpr hz
    exact h1.not_ge (((frobPlace hF hex).symm P).mem_integers_iff.mp hmem)
  obtain ⟨hz'', hpow⟩ := placeEval_frobPlace_eq_pow hF hex ((frobPlace hF hex).symm P) hz_frob hz'
  have hcast : ∀ (Q : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
      (_ : Q = P) (hzQ : z ∈ Q.integers),
      placeEval (isFunctionField_geomFunctionField hF hex) Q ⟨z, hzQ⟩ =
        placeEval (isFunctionField_geomFunctionField hF hex) P ⟨z, hz⟩ := by
    rintro Q rfl hzQ; rfl
  exact ⟨hz', hpow.symm.trans (hcast _ (Equiv.apply_symm_apply _ P) hz'')⟩

/-- Point-divisor formula for Verschiebung:
`spanDivEnd id φ (ofPoint P) = ofPoint (frobPlace P)`. -/
theorem spanDivEnd_verschiebung_ofPoint
    (P : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex)) :
    let _ := (finrank_and_purelyInseparable_geomRelFrobenius hF hex).1
    let _ := finiteDimensional_id_fieldRange (AlgebraicClosure (ZMod ℓ))
      (GeomFunctionField (ZMod ℓ) F hF hex)
    spanDivEnd (AlgHom.id (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
      (geomRelFrobeniusAlgHom hF hex) (WeilDivisor.ofPoint P) =
      WeilDivisor.ofPoint (frobPlace hF hex P) := by
  classical
  intro _ _
  let _φ := geomRelFrobeniusAlgHom hF hex
  let hdata := finrank_and_purelyInseparable_geomRelFrobenius hF hex
  let _ := hdata.1; let _ := hdata.2.1
  let hFbar := isFunctionField_geomFunctionField hF hex
  let eId : GeomFunctionField (ZMod ℓ) F hF hex ≃ₐ[AlgebraicClosure (ZMod ℓ)]
      (AlgHom.id (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex)).fieldRange :=
    AlgEquiv.ofInjectiveField (AlgHom.id _ _)
  rw [spanDivEnd_ofPoint_of_isAlgClosed hFbar]
  have hfib : (Place.finite_setOf_restrict_eq (k' := AlgebraicClosure (ZMod ℓ))
      (F' := GeomFunctionField (ZMod ℓ) F hF hex) (AlgebraicClosure (ZMod ℓ))
      (AlgHom.id _ _).fieldRange (placeEquivOfAlgEquiv eId P)).toFinset = {P} := by
    ext R; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    exact restrict_eq_placeEquiv_id_iff P R
  rw [hfib, Finset.sum_singleton, ramificationIdx_id_fieldRange hFbar P, Nat.cast_one, one_zsmul]
  rfl

/-- Point-divisor formula for Frobenius:
`spanDivEnd φ id (ofPoint P) = (ℓ : ℤ) • ofPoint ((frobPlace hF hex).symm P)`. -/
theorem spanDivEnd_frob_ofPoint
    (P : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex)) :
    let _ := (finrank_and_purelyInseparable_geomRelFrobenius hF hex).1
    let _ := finiteDimensional_id_fieldRange (AlgebraicClosure (ZMod ℓ))
      (GeomFunctionField (ZMod ℓ) F hF hex)
    spanDivEnd (geomRelFrobeniusAlgHom hF hex)
      (AlgHom.id (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
      (WeilDivisor.ofPoint P) =
      (ℓ : ℤ) • WeilDivisor.ofPoint ((frobPlace hF hex).symm P) := by
  classical
  intro _ _
  let φ := geomRelFrobeniusAlgHom hF hex
  let hdata := finrank_and_purelyInseparable_geomRelFrobenius hF hex
  let _ := hdata.1; let _ := hdata.2.1
  let hFbar := isFunctionField_geomFunctionField hF hex
  let eφ : GeomFunctionField (ZMod ℓ) F hF hex ≃ₐ[AlgebraicClosure (ZMod ℓ)] φ.fieldRange :=
    AlgEquiv.ofInjectiveField φ
  rw [spanDivEnd_ofPoint_of_isAlgClosed hFbar]
  have hfib : (Place.finite_setOf_restrict_eq (k' := AlgebraicClosure (ZMod ℓ))
      (F' := GeomFunctionField (ZMod ℓ) F hF hex) (AlgebraicClosure (ZMod ℓ)) φ.fieldRange
      (placeEquivOfAlgEquiv eφ P)).toFinset = {(frobPlace hF hex).symm P} := by
    ext R; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    constructor
    · intro h
      have h1 : frobPlace hF hex R = P := by
        dsimp only [frobPlace, Equiv.trans_apply, Equiv.ofBijective_apply]
        rw [h, Equiv.symm_apply_apply]
      exact (Equiv.eq_symm_apply _).mpr h1
    · rintro rfl
      rw [frobPlace_restrict_eq hF hex ((frobPlace hF hex).symm P), Equiv.apply_symm_apply]
  have hFφ : IsFunctionField (AlgebraicClosure (ZMod ℓ)) φ.fieldRange := hFbar.of_isAlgebraic_top
  have hram : Place.ramificationIdx φ.fieldRange ((frobPlace hF hex).symm P) = ℓ := by
    have hmul := Place.ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable
      (AlgebraicClosure (ZMod ℓ)) φ.fieldRange hFφ ((frobPlace hF hex).symm P)
    rw [CorrSpanFunctoriality.relativeDegree_eq_one_of_isAlgClosed hFφ hFbar _, mul_one,
      hdata.2.2] at hmul
    exact hmul
  rw [hfib, Finset.sum_singleton, hram, placeEquivOfAlgEquiv_id_fieldRange]

/-- Action of `verschiebungCorr` on point differences `[P - P_base]`. -/
theorem corrZeroToEnd_verschiebungCorr_ptDiff
    (P P_base : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex)) :
    corrZeroToEnd hF hex (verschiebungCorr hF hex)
        (ptDiff (isFunctionField_geomFunctionField hF hex) P P_base) =
      ptDiff (isFunctionField_geomFunctionField hF hex)
        (frobPlace hF hex P) (frobPlace hF hex P_base) := by
  let _ := (finrank_and_purelyInseparable_geomRelFrobenius hF hex).1
  let _ := finiteDimensional_id_fieldRange (AlgebraicClosure (ZMod ℓ))
    (GeomFunctionField (ZMod ℓ) F hF hex)
  let hFbar := isFunctionField_geomFunctionField hF hex
  apply Subtype.ext
  change (spanPicZeroEnd hFbar hFbar (AlgHom.id _ _) (geomRelFrobeniusAlgHom hF hex)
      ⟨(Place.orderSystem hFbar).divisorClass (WeilDivisor.ofPoint P - WeilDivisor.ofPoint P_base),
        _⟩ : (Place.orderSystem hFbar).ClassGroup) = _
  rw [spanPicZeroEnd_divisorClass hFbar hFbar _ _
      (WeilDivisor.ofPoint P - WeilDivisor.ofPoint P_base)
      (by simp [Divisor.degree_ofPoint,
        Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hFbar]),
    map_sub, spanDivEnd_verschiebung_ofPoint hF hex P,
    spanDivEnd_verschiebung_ofPoint hF hex P_base]
  rfl

/-- Action of `frobCorr` on point differences `[P - P_base]`. -/
theorem corrZeroToEnd_frobCorr_ptDiff
    (P P_base : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex)) :
    corrZeroToEnd hF hex (frobCorr hF hex)
        (ptDiff (isFunctionField_geomFunctionField hF hex) P P_base) =
      (ℓ : ℤ) • ptDiff (isFunctionField_geomFunctionField hF hex)
        ((frobPlace hF hex).symm P) ((frobPlace hF hex).symm P_base) := by
  let _ := (finrank_and_purelyInseparable_geomRelFrobenius hF hex).1
  let _ := finiteDimensional_id_fieldRange (AlgebraicClosure (ZMod ℓ))
    (GeomFunctionField (ZMod ℓ) F hF hex)
  let hFbar := isFunctionField_geomFunctionField hF hex
  apply Subtype.ext
  change (spanPicZeroEnd hFbar hFbar (geomRelFrobeniusAlgHom hF hex) (AlgHom.id _ _)
      ⟨(Place.orderSystem hFbar).divisorClass (WeilDivisor.ofPoint P - WeilDivisor.ofPoint P_base),
        _⟩ : (Place.orderSystem hFbar).ClassGroup) = _
  rw [spanPicZeroEnd_divisorClass hFbar hFbar _ _
      (WeilDivisor.ofPoint P - WeilDivisor.ofPoint P_base)
      (by simp [Divisor.degree_ofPoint,
        Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hFbar]),
    map_sub, spanDivEnd_frob_ofPoint hF hex P, spanDivEnd_frob_ofPoint hF hex P_base, ← smul_sub,
    map_zsmul]
  rfl

/-- Action of `autCorr hF hex σ` on point differences `[P - P_base]`. -/
theorem corrZeroToEnd_autCorr_ptDiff (σ : F ≃ₐ[ZMod ℓ] F)
    (P P_base : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex)) :
    corrZeroToEnd hF hex (autCorr hF hex σ)
        (ptDiff (isFunctionField_geomFunctionField hF hex) P P_base) =
      ptDiff (isFunctionField_geomFunctionField hF hex)
        (placeEquivOfAlgEquiv (geomBaseChangeAut hF hex σ) P)
        (placeEquivOfAlgEquiv (geomBaseChangeAut hF hex σ) P_base) := by
  let hFbar := isFunctionField_geomFunctionField hF hex
  let e := geomBaseChangeAut hF hex σ
  apply Subtype.ext
  rw [corrZeroToEnd_autCorr hF hex σ]
  exact ((Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply (RingEquiv.refl _) e.toRingEquiv
      (fun c ↦ e.commutes c) hFbar hFbar (ptDiff hFbar P P_base)).trans <|
    (Divisor.classGroupEquivOfRingEquiv_divisorClass (RingEquiv.refl _) e.toRingEquiv
      (fun c ↦ e.commutes c) hFbar hFbar
      (WeilDivisor.ofPoint P - WeilDivisor.ofPoint P_base))).trans <| by
    rw [map_sub]
    change (Place.orderSystem hFbar).divisorClass
        (Finsupp.domCongr (placeEquivOfAlgEquiv e) (WeilDivisor.ofPoint P) -
          Finsupp.domCongr (placeEquivOfAlgEquiv e) (WeilDivisor.ofPoint P_base)) = _
    rw [WeilDivisor.domCongr_ofPoint, WeilDivisor.domCongr_ofPoint]
    rfl

/-- Combined point-difference formula for `frobCorr + verschiebungCorr * autCorr σ`. -/
theorem corrZeroToEnd_frob_add_verschiebung_aut_ptDiff (σ : F ≃ₐ[ZMod ℓ] F)
    (P P_base : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex)) :
    corrZeroToEnd hF hex (frobCorr hF hex + verschiebungCorr hF hex * autCorr hF hex σ)
        (ptDiff (isFunctionField_geomFunctionField hF hex) P P_base) =
      ptDiff (isFunctionField_geomFunctionField hF hex)
        (frobPlace hF hex (placeEquivOfAlgEquiv (geomBaseChangeAut hF hex σ) P))
        (frobPlace hF hex (placeEquivOfAlgEquiv (geomBaseChangeAut hF hex σ) P_base)) +
      (ℓ : ℤ) • ptDiff (isFunctionField_geomFunctionField hF hex)
        ((frobPlace hF hex).symm P) ((frobPlace hF hex).symm P_base) := by
  rw [map_add, map_mul]
  change corrZeroToEnd hF hex (frobCorr hF hex) _ +
      corrZeroToEnd hF hex (verschiebungCorr hF hex)
        (corrZeroToEnd hF hex (autCorr hF hex σ) _) = _
  rw [corrZeroToEnd_frobCorr_ptDiff, corrZeroToEnd_autCorr_ptDiff,
    corrZeroToEnd_verschiebungCorr_ptDiff, add_comm]

/-- **Cofiniteness of the ordinary locus**: on any curve `F / k` over an algebraically closed
field `k` of prime characteristic `ℓ` equipped with a nonconstant `j`-invariant function `j ∈ F`,
all but finitely many places `P` satisfy `j ∈ P.integers` and have ordinary residue `j(P)`. -/
theorem cofinite_ordinary_places_of_nonconstant_jInvariant {k E : Type*} [Field k] [IsAlgClosed k]
    [CharP k ℓ] [Field E] [Algebra k E] (hE : IsFunctionField k E) (j : E)
    (hnc : ∀ c : k, j ≠ algebraMap k E c) :
    ∀ᶠ P : Place k E in Filter.cofinite,
      ∃ hj : j ∈ P.integers,
        ∀ (W : WeierstrassCurve k) [W.IsElliptic],
          W.j = placeEval hE P ⟨j, hj⟩ → W.IsOrdinary ℓ := by
  classical
  have hj0 : j ≠ 0 := by simpa [map_zero] using hnc 0
  let S_pole : Set (Place k E) := (Divisor.principal hE (Units.mk0 j hj0)).support
  have hS_pole_fin : S_pole.Finite := Finset.finite_toSet _
  let S_ss : Set k := {c : k | ∃ (W : WeierstrassCurve k) (_ : W.IsElliptic),
    W.IsSupersingular ℓ ∧ W.j = c}
  have hS_ss_fin : S_ss.Finite := finite_supersingular_jInvariant k ℓ
  let S_bad : Set (Place k E) := S_pole ∪ ⋃ c ∈ S_ss,
    ((Divisor.principal hE (Units.mk0 (j - algebraMap k E c)
      (sub_ne_zero.mpr (hnc c)))).support : Set (Place k E))
  have hS_bad_fin : S_bad.Finite :=
    hS_pole_fin.union (hS_ss_fin.biUnion fun c _ ↦ Finset.finite_toSet _)
  rw [Filter.eventually_cofinite]
  refine hS_bad_fin.subset fun P hP ↦ ?_
  by_contra hnot
  apply hP
  have hj_int : j ∈ P.integers := by
    rw [Place.mem_integers_iff_ord_nonneg]
    have hord0 : P.ord j = 0 := by
      by_contra hne
      exact hnot (Or.inl ((Divisor.mem_support_principal_iff hE).mpr hne))
    omega
  refine ⟨hj_int, fun W _ hWj ↦ ?_⟩
  by_contra hnot_ord
  have _ : ExpChar k ℓ := ExpChar.prime hℓ.out
  have hss : W.IsSupersingular ℓ := WeierstrassCurve.not_isOrdinary.mp hnot_ord
  have hc_ss : placeEval hE P ⟨j, hj_int⟩ ∈ S_ss := ⟨W, inferInstance, hss, hWj⟩
  let c := placeEval hE P ⟨j, hj_int⟩
  have hmem_m : ⟨j, hj_int⟩ - algebraMap k P.integers c ∈ IsLocalRing.maximalIdeal P.integers := by
    rw [← placeEval_eq_zero_iff hE P, map_sub, AlgHom.commutes]; exact sub_self c
  have hlt : P.valuation (j - algebraMap k E c) < 1 := by
    have h1 := P.mem_maximalIdeal_iff_valuation_lt_one.mp hmem_m
    change P.valuation (P.integers.subtype (⟨j, hj_int⟩ - algebraMap k P.integers c)) < 1 at h1
    rwa [map_sub] at h1
  have hord_pos : 0 < P.ord (j - algebraMap k E c) :=
    (P.valuation_lt_one_iff_ord_pos (sub_ne_zero.mpr (hnc c))).mp hlt
  exact hnot (Or.inr (Set.mem_biUnion hc_ss
    ((Divisor.mem_support_principal_iff hE).mpr hord_pos.ne')))

end PointDiffAndFrobenius

/-! ### 2. Eichler–Shimura Congruence and Quadratic Identities in `CorrZero` -/

section EichlerShimuraInCorrZero

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {F : Type v} [Field F] [Algebra (ZMod ℓ) F]
  (hF : IsFunctionField (ZMod ℓ) F) (hex : IsIntegrallyClosedIn (ZMod ℓ) F)

/-- **Eichler–Shimura Congruence in `CorrZero` from Cofinite Point-Difference Agreement**:
if `T_red : CorrZero hF hex` agrees up to a fixed class `c₀` with
`[frobPlace (autPlace σ P) - P_base] + ℓ • [frobPlace⁻¹ P - P_base]` on `[P - P_base]` for
cofinitely many places `P`, then
`T_red = frobCorr hF hex + verschiebungCorr hF hex * autCorr hF hex σ` in `CorrZero hF hex`. -/
theorem eichlerShimura_corrZero_of_cofinite_ptDiff (T_red : CorrZero hF hex) (σ : F ≃ₐ[ZMod ℓ] F)
    (P_base : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
    (c₀ : GeomPicZero hF hex)
    (hcof : ∀ᶠ P : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex)
      in Filter.cofinite,
      corrZeroToEnd hF hex T_red (ptDiff (isFunctionField_geomFunctionField hF hex) P P_base) =
        ptDiff (isFunctionField_geomFunctionField hF hex)
          (frobPlace hF hex (placeEquivOfAlgEquiv (geomBaseChangeAut hF hex σ) P)) P_base +
        (ℓ : ℤ) • ptDiff (isFunctionField_geomFunctionField hF hex)
          ((frobPlace hF hex).symm P) P_base + c₀) :
    T_red = frobCorr hF hex + verschiebungCorr hF hex * autCorr hF hex σ := by
  let hFbar := isFunctionField_geomFunctionField hF hex
  let RHS : CorrZero hF hex := frobCorr hF hex + verschiebungCorr hF hex * autCorr hF hex σ
  let c₁ : GeomPicZero hF hex := c₀ +
    ptDiff hFbar (frobPlace hF hex (placeEquivOfAlgEquiv (geomBaseChangeAut hF hex σ) P_base))
      P_base +
    (ℓ : ℤ) • ptDiff hFbar ((frobPlace hF hex).symm P_base) P_base
  have hzero : corrZeroToEnd hF hex (T_red - RHS) = 0 := by
    refine picZeroEnd_eq_zero_of_cofinite_const hFbar (corrZeroToEnd hF hex (T_red - RHS)) P_base c₁
      (hcof.mono fun P hP ↦ ?_)
    change corrZeroToEnd hF hex (T_red - RHS) (ptDiff hFbar P P_base) = c₁
    rw [map_sub]
    change corrZeroToEnd hF hex T_red (ptDiff hFbar P P_base) -
      corrZeroToEnd hF hex RHS (ptDiff hFbar P P_base) = c₁
    rw [hP, corrZeroToEnd_frob_add_verschiebung_aut_ptDiff hF hex σ P P_base]
    have h1 : ptDiff hFbar
        (frobPlace hF hex (placeEquivOfAlgEquiv (geomBaseChangeAut hF hex σ) P))
        (frobPlace hF hex (placeEquivOfAlgEquiv (geomBaseChangeAut hF hex σ) P_base)) =
      ptDiff hFbar (frobPlace hF hex (placeEquivOfAlgEquiv (geomBaseChangeAut hF hex σ) P))
        P_base -
      ptDiff hFbar (frobPlace hF hex (placeEquivOfAlgEquiv (geomBaseChangeAut hF hex σ) P_base))
        P_base := (ptDiff_sub_ptDiff hFbar _ _ P_base).symm
    have h2 : ptDiff hFbar ((frobPlace hF hex).symm P) ((frobPlace hF hex).symm P_base) =
      ptDiff hFbar ((frobPlace hF hex).symm P) P_base -
      ptDiff hFbar ((frobPlace hF hex).symm P_base) P_base :=
        (ptDiff_sub_ptDiff hFbar _ _ P_base).symm
    rw [h1, h2, zsmul_sub]
    dsimp only [c₁]
    abel
  exact sub_eq_zero.mp (corrZeroToEnd_injective hF hex (hzero.trans (map_zero _).symm))

/-- **Eichler–Shimura Congruence in `CorrZero` from Good-Reduction Divisor Specialization**:
given a degree-preserving divisor specialization `red_div` sending principal divisors to principal
divisors, a characteristic-`0` Hecke divisor endomorphism `T_div` (lifting an endomorphism `T_K`
of `Pic⁰(F_K)` compatible with `T_red` via `redPicZero`), and a cofinite locus of places `P`
lifting to degree-`1` places `P̃` on which
`red_div (T_div (ofPoint P̃)) = ofPoint (frobPlace (autPlace σ P)) + ℓ • ofPoint (frobPlace⁻¹ P)`,
we have `T_red = frobCorr hF hex + verschiebungCorr hF hex * autCorr hF hex σ` in `CorrZero`. -/
theorem eichlerShimura_corrZero_of_redDiv {K F_K : Type*} [Field K] [IsAlgClosed K] [Field F_K]
    [Algebra K F_K] (hFK : IsFunctionField K F_K)
    (red_div : Divisor K F_K →+
      Divisor (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
    (hdeg : ∀ D : Divisor K F_K, Divisor.degree (red_div D) = Divisor.degree D)
    (hprin : ∀ H : F_Kˣ, ∃ H' : (GeomFunctionField (ZMod ℓ) F hF hex)ˣ,
      Divisor.principal (isFunctionField_geomFunctionField hF hex) H' =
        red_div (Divisor.principal hFK H))
    (T_div : Divisor K F_K →+ Divisor K F_K)
    (T_K : AddMonoid.End (Divisor.degreeClass hFK).ker)
    (hTK_div : ∀ (D : Divisor K F_K) (hD : Divisor.degree D = 0),
      (T_K ⟨(Place.orderSystem hFK).divisorClass D, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩ :
        (Place.orderSystem hFK).ClassGroup) = (Place.orderSystem hFK).divisorClass (T_div D))
    (T_red : CorrZero hF hex)
    (hcompat : ∀ x, redPicZero hFK (isFunctionField_geomFunctionField hF hex) red_div hdeg hprin
        (T_K x) =
      corrZeroToEnd hF hex T_red
        (redPicZero hFK (isFunctionField_geomFunctionField hF hex) red_div hdeg hprin x))
    (σ : F ≃ₐ[ZMod ℓ] F)
    (P_base : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
    (P_lift_base : Place K F_K) (hbase_red : red_div (WeilDivisor.ofPoint P_lift_base) =
      WeilDivisor.ofPoint P_base)
    (hcof : ∀ᶠ P : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex)
      in Filter.cofinite,
      ∃ P_lift : Place K F_K,
        red_div (WeilDivisor.ofPoint P_lift) = WeilDivisor.ofPoint P ∧
        red_div (T_div (WeilDivisor.ofPoint P_lift)) =
          WeilDivisor.ofPoint
            (frobPlace hF hex (placeEquivOfAlgEquiv (geomBaseChangeAut hF hex σ) P)) +
          (ℓ : ℤ) • WeilDivisor.ofPoint ((frobPlace hF hex).symm P)) :
    T_red = frobCorr hF hex + verschiebungCorr hF hex * autCorr hF hex σ := by
  let hFbar := isFunctionField_geomFunctionField hF hex
  let redP := redPicZero hFK hFbar red_div hdeg hprin
  have hdeg_Tbase : Divisor.degree (red_div (T_div (WeilDivisor.ofPoint P_lift_base))) = ℓ + 1 := by
    have hgood_ne : ({P : Place _ _ | P.degree = 1} \
        {P : Place _ _ | ¬ ∃ P_lift : Place K F_K,
          red_div (WeilDivisor.ofPoint P_lift) = WeilDivisor.ofPoint P ∧
          red_div (T_div (WeilDivisor.ofPoint P_lift)) =
            WeilDivisor.ofPoint
              (frobPlace hF hex (placeEquivOfAlgEquiv (geomBaseChangeAut hF hex σ) P)) +
            (ℓ : ℤ) • WeilDivisor.ofPoint ((frobPlace hF hex).symm P)}).Nonempty :=
      ((Place.infinite_setOf_degree_eq_one hFbar).sdiff
        (Filter.eventually_cofinite.mp hcof)).nonempty
    obtain ⟨P₁, -, hP₁_not⟩ := hgood_ne
    obtain ⟨P_lift₁, _, hT₁⟩ := not_not.mp hP₁_not
    have hdeg_diff :
        Divisor.degree (T_div (WeilDivisor.ofPoint P_lift₁ - WeilDivisor.ofPoint P_lift_base)) =
          0 := by
      have h0 : Divisor.degree (WeilDivisor.ofPoint P_lift₁ - WeilDivisor.ofPoint P_lift_base) =
          0 := by
        simp [Divisor.degree_ofPoint, Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hFK]
      have h1 := hTK_div _ h0
      have h2 := (T_K ⟨(Place.orderSystem hFK).divisorClass _, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact h0⟩).2
      rw [AddMonoidHom.mem_ker, h1, Divisor.degreeClass_divisorClass] at h2
      exact h2
    have hred_diff : Divisor.degree (red_div (T_div (WeilDivisor.ofPoint P_lift₁))) -
        Divisor.degree (red_div (T_div (WeilDivisor.ofPoint P_lift_base))) = 0 := by
      rw [← map_sub, ← map_sub, ← map_sub, hdeg, hdeg_diff]
    have hdeg₁ : Divisor.degree (red_div (T_div (WeilDivisor.ofPoint P_lift₁))) = ℓ + 1 := by
      rw [hT₁, Divisor.degree_add, Divisor.degree_zsmul, Divisor.degree_ofPoint,
        Divisor.degree_ofPoint, Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hFbar,
        Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hFbar]
      omega
    linarith
  let c₀ : GeomPicZero hF hex :=
    ⟨(Place.orderSystem hFbar).divisorClass
      (((ℓ + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P_base -
        red_div (T_div (WeilDivisor.ofPoint P_lift_base))), by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, Divisor.degree_sub,
        Divisor.degree_zsmul, Divisor.degree_ofPoint,
        Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hFbar, hdeg_Tbase]
      push_cast; ring⟩
  refine eichlerShimura_corrZero_of_cofinite_ptDiff hF hex T_red σ P_base c₀
    (hcof.mono fun P hP ↦ ?_)
  rcases hP with ⟨P_lift, hP_lift_red, hP_lift_T⟩
  have hdeg_P : Divisor.degree (WeilDivisor.ofPoint P_lift - WeilDivisor.ofPoint P_lift_base) =
      0 := by
    simp [Divisor.degree_ofPoint, Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hFK]
  have hred_pt : redP (ptDiff hFK P_lift P_lift_base) = ptDiff hFbar P P_base := by
    apply Subtype.ext
    dsimp only [redP, ptDiff]
    rw [coe_redPicZero_divisorClass hFK hFbar red_div hdeg hprin _ hdeg_P, map_sub, hP_lift_red,
      hbase_red]
  apply Subtype.ext
  rw [← hred_pt, ← hcompat (ptDiff hFK P_lift P_lift_base)]
  have hT_deg :
      Divisor.degree (T_div (WeilDivisor.ofPoint P_lift - WeilDivisor.ofPoint P_lift_base)) =
        0 := by
    have h2 := (T_K (ptDiff hFK P_lift P_lift_base)).2
    dsimp only [ptDiff] at h2
    rw [AddMonoidHom.mem_ker, hTK_div _ hdeg_P, Divisor.degreeClass_divisorClass] at h2
    exact h2
  have hTK_eq : T_K (ptDiff hFK P_lift P_lift_base) =
      ⟨(Place.orderSystem hFK).divisorClass
        (T_div (WeilDivisor.ofPoint P_lift - WeilDivisor.ofPoint P_lift_base)), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hT_deg⟩ :=
    Subtype.ext (hTK_div _ hdeg_P)
  rw [hTK_eq, coe_redPicZero_divisorClass hFK hFbar red_div hdeg hprin _ hT_deg, map_sub, map_sub,
    hP_lift_T]
  change (Place.orderSystem hFbar).divisorClass _ =
    (Place.orderSystem hFbar).divisorClass _ +
      (ℓ : ℤ) • (Place.orderSystem hFbar).divisorClass _ +
      (Place.orderSystem hFbar).divisorClass _
  rw [← map_zsmul, ← map_add, ← map_add]
  congr 1
  rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul, smul_sub]
  abel

/-- **Eichler–Shimura Quadratic Polynomial for `frobCorr` in `CorrZero`**: from
`T_red = frobCorr + verschiebungCorr * autCorr σ`, multiplying on the right by `frobCorr` yields
`frobCorr ^ 2 - T_red * frobCorr + autCorr σ * ℓ = 0`. -/
theorem eichlerShimura_quadratic_frobCorr (T_red : CorrZero hF hex) (σ : F ≃ₐ[ZMod ℓ] F)
    (hES : T_red = frobCorr hF hex + verschiebungCorr hF hex * autCorr hF hex σ) :
    frobCorr hF hex ^ 2 - T_red * frobCorr hF hex +
      autCorr hF hex σ * (ℓ : CorrZero hF hex) = 0 := by
  rw [hES, add_mul, sq, mul_assoc, autCorr_comm_frobCorr hF hex σ, ← mul_assoc,
    (verschiebungCorr_mul_frobCorr hF hex).1, Nat.cast_comm]
  abel

/-- **Modular Curve Specialization (`CastelnuovoHeckeCutout` `hes` Identity)**: exact quadratic
Eichler–Shimura congruence on `ModCurveFunctionField M ℓ` with `modCurveDiamondCorr`. -/
theorem eichlerShimura_quadratic_frobCorr_modCurve (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    [IsDomain (ModCurveCoordRing M ℓ)]
    (hFM : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hexM : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (u : (ZMod M)ˣ) (T_red : CorrZero hFM hexM)
    (hES : T_red = frobCorr hFM hexM +
      verschiebungCorr hFM hexM * modCurveDiamondCorr M ℓ h4 hFM hexM u) :
    frobCorr hFM hexM ^ 2 - T_red * frobCorr hFM hexM +
      modCurveDiamondCorr M ℓ h4 hFM hexM u * (ℓ : CorrZero hFM hexM) = 0 := by
  rw [hES, add_mul, sq, mul_assoc, modCurveDiamondCorr_comm_frobCorr M ℓ h4 hFM hexM u,
    ← mul_assoc, (verschiebungCorr_mul_frobCorr hFM hexM).1, Nat.cast_comm]
  abel

/-- **Companion Eichler–Shimura Quadratic Polynomial for `verschiebungCorr * autCorr σ`**: from
`T_red = frobCorr + verschiebungCorr * autCorr σ`, setting `Vσ := verschiebungCorr * autCorr σ`
yields `Vσ ^ 2 - T_red * Vσ + autCorr σ * ℓ = 0`. -/
theorem eichlerShimura_quadratic_verschiebungAut (T_red : CorrZero hF hex) (σ : F ≃ₐ[ZMod ℓ] F)
    (hES : T_red = frobCorr hF hex + verschiebungCorr hF hex * autCorr hF hex σ) :
    (verschiebungCorr hF hex * autCorr hF hex σ) ^ 2 -
      T_red * (verschiebungCorr hF hex * autCorr hF hex σ) +
      autCorr hF hex σ * (ℓ : CorrZero hF hex) = 0 := by
  rw [hES, add_mul, sq, ← mul_assoc (frobCorr hF hex), (verschiebungCorr_mul_frobCorr hF hex).2,
    Nat.cast_comm]
  abel

/-- **Bridge into `GaussDivisorReduction.redCorrRingHom`**: if `T_ξ ∈ R₀` has Eichler–Shimura
divisor specialization at cofinitely many places, then `redCorrRingHom` maps `T_ξ` to
`frobCorr + verschiebungCorr * autCorr σ` and satisfies the quadratic Frobenius congruence. -/
theorem eichlerShimura_redCorrRingHom {kK FK : Type*} [Field kK] [PerfectField kK] [Field FK]
    [Algebra kK FK] (hFK : IsFunctionField kK FK) (hexK : IsIntegrallyClosedIn kK FK)
    (redPic : GeomPicZero hFK hexK →+ GeomPicZero hF hex) (hsurj : Function.Surjective redPic)
    (R₀ : Subring (CorrZero hFK hexK))
    (hlift : ∀ ξ ∈ R₀, ∃ ζ : CorrZero hF hex,
      ∀ x, redPic (corrZeroToEnd hFK hexK ξ x) = corrZeroToEnd hF hex ζ (redPic x))
    (T_ξ : R₀) (σ : F ≃ₐ[ZMod ℓ] F)
    (hT_compat : ∀ x, redPic (corrZeroToEnd hFK hexK T_ξ.1 x) =
      corrZeroToEnd hF hex (frobCorr hF hex + verschiebungCorr hF hex * autCorr hF hex σ)
        (redPic x)) :
    let red := redCorrRingHom hFK hexK hF hex redPic hsurj R₀ hlift
    red T_ξ = frobCorr hF hex + verschiebungCorr hF hex * autCorr hF hex σ ∧
      frobCorr hF hex ^ 2 - red T_ξ * frobCorr hF hex +
        autCorr hF hex σ * (ℓ : CorrZero hF hex) = 0 := by
  have hEq : redCorrRingHom hFK hexK hF hex redPic hsurj R₀ hlift T_ξ =
      frobCorr hF hex + verschiebungCorr hF hex * autCorr hF hex σ :=
    redCorrRingHom_eq_of_compat hFK hexK hF hex redPic hsurj R₀ hlift T_ξ _ hT_compat
  exact ⟨hEq, eichlerShimura_quadratic_frobCorr hF hex _ σ hEq⟩

end EichlerShimuraInCorrZero

/-! ### 3. Igusa–Kronecker Congruence on `Pic⁰[n]` (`HasAlgModelAndIgusa`) -/

/-- The geometric Picard group `Pic⁰(Frac(F₀ ⊗_ℚ ℚ̄))` for a function field `F₀ / ℚ` with exact
constants. -/
noncomputable abbrev AlgClosurePicZero {F₀ : Type u} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) :=
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker

/-- The `n`-torsion subgroup `Pic⁰(Frac(F₀ ⊗_ℚ ℚ̄))[n]` for a function field `F₀ / ℚ` with exact
constants. -/
noncomputable abbrev AlgClosurePicZeroTorsion {F₀ : Type u} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) (n : ℕ) :=
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  AddSubgroup.torsionBy
    (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ)

private theorem coe_autPicZeroEquiv_divisorClass {k K F : Type*} [Field k] [Field K] [Algebra k K]
    [Field F] [Algebra k F] [IsDomain (F ⊗[k] K)] (hF : IsFunctionField k F) (σ : K ≃ₐ[k] K)
    (D : Divisor K (FractionRing (F ⊗[k] K)))
    (hc : (Place.orderSystem (isFunctionFieldConstExt (K := K) hF)).divisorClass D ∈
      (Divisor.degreeClass (isFunctionFieldConstExt (K := K) hF)).ker) :
    (autPicZeroEquiv (K := K) hF σ
      ⟨(Place.orderSystem (isFunctionFieldConstExt (K := K) hF)).divisorClass D, hc⟩ :
      (Place.orderSystem (isFunctionFieldConstExt (K := K) hF)).ClassGroup) =
      (Place.orderSystem (isFunctionFieldConstExt (K := K) hF)).divisorClass
        (Finsupp.domCongr (autPlace (F := F) σ) D) :=
  (Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply σ.toRingEquiv
    (autConstExt (F := F) σ).toRingEquiv (autConstExt_algebraMap_const (F := F) σ)
    (isFunctionFieldConstExt (K := K) hF) (isFunctionFieldConstExt (K := K) hF) _).trans
    (Divisor.classGroupEquivOfRingEquiv_divisorClass _ _ _ _ _ D)

section IgusaKroneckerOnTorsion

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {F : Type v} [Field F] [Algebra (ZMod ℓ) F]
  (hF : IsFunctionField (ZMod ℓ) F) (hex : IsIntegrallyClosedIn (ZMod ℓ) F)
  {F₀ : Type u} [Field F₀] [Algebra ℚ F₀] (hF₀ : IsFunctionField ℚ F₀)
  (hex₀ : IsIntegrallyClosedIn ℚ F₀)

/-- **Inertia Triviality on `Pic⁰[n]` from Injective Good Reduction**: if `redPic` is injective on
`Pic⁰(F₀ ⊗_ℚ ℚ̄)[n]` and every element of `Q.inertia` acts trivially after applying `redPic`, then
`Q.inertia ≤ (galoisActionPicZeroTorsion hF₀ hex₀ n).ker`. -/
theorem inertia_le_ker_galoisActionPicZeroTorsion_of_redPic_injective (n : ℕ)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    (redPic : AlgClosurePicZero hF₀ hex₀ →+ GeomPicZero hF hex)
    (hinj : ∀ t₁ t₂ : AlgClosurePicZeroTorsion hF₀ hex₀ n, redPic t₁.1 = redPic t₂.1 → t₁ = t₂)
    (hinertia :
      let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
      ∀ g ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
        ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
          redPic (autPicZeroEquiv (K := AlgebraicClosure ℚ) hF₀ g t.1) = redPic t.1) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤
      (galoisActionPicZeroTorsion hF₀ hex₀ n).ker := by
  intro _ g hg
  rw [MonoidHom.mem_ker]
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  intro t
  exact hinj _ _ (hinertia g hg t)

/-- **Divisor-Level Intertwining Criterion for `autPicZeroEquiv`**: if a divisor specialization
`red_div` intertwines `autPlace σ` on every place `P_lift` with `spanDivEnd ι₁ ι₂`, then
`redPicZero` intertwines `autPicZeroEquiv hF₀ σ` with
`corrZeroToEnd hF hex (mkSpanCorr hF hex hE ι₁ ι₂)` on all of `Pic⁰(F₀ ⊗_ℚ ℚ̄)`. -/
theorem redPicZero_intertwines_autPicZeroEquiv_of_divisor_compat
    (red_div :
      let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
      Divisor (AlgebraicClosure ℚ) (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)) →+
        Divisor (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
    (hdeg :
      let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
      ∀ D, Divisor.degree (red_div D) = Divisor.degree D)
    (hprin :
      let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
      ∀ H : (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ))ˣ,
        ∃ H' : (GeomFunctionField (ZMod ℓ) F hF hex)ˣ,
          Divisor.principal (isFunctionField_geomFunctionField hF hex) H' =
            red_div (Divisor.principal (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀) H))
    {E : Type v} [Field E] [Algebra (AlgebraicClosure (ZMod ℓ)) E]
    (hE : IsFunctionField (AlgebraicClosure (ZMod ℓ)) E)
    (ι₁ ι₂ : GeomFunctionField (ZMod ℓ) F hF hex →ₐ[AlgebraicClosure (ZMod ℓ)] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hpt :
      let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
      ∀ P_lift : Place (AlgebraicClosure ℚ) (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)),
        red_div (WeilDivisor.ofPoint (autPlace (F := F₀) σ P_lift)) =
          spanDivEnd ι₁ ι₂ (red_div (WeilDivisor.ofPoint P_lift))) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    let hFQ := isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀
    let hFbar := isFunctionField_geomFunctionField hF hex
    ∀ x : (Divisor.degreeClass hFQ).ker,
      redPicZero hFQ hFbar red_div hdeg hprin (autPicZeroEquiv (K := AlgebraicClosure ℚ) hF₀ σ x) =
        corrZeroToEnd hF hex (mkSpanCorr hF hex hE ι₁ ι₂)
          (redPicZero hFQ hFbar red_div hdeg hprin x) := by
  intro _ hFQ hFbar
  have hdiv : ∀ D : Divisor (AlgebraicClosure ℚ) (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)),
      red_div (Finsupp.domCongr (autPlace (F := F₀) σ) D) = spanDivEnd ι₁ ι₂ (red_div D) := by
    intro D
    induction D using Finsupp.induction_linear with
    | zero => simp
    | add D₁ D₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | single P_lift c =>
      have hs : Finsupp.single P_lift c = c • WeilDivisor.ofPoint P_lift := by
        refine WeilDivisor.ext fun R ↦ ?_
        rw [WeilDivisor.coeff_zsmul]
        by_cases hR : R = P_lift
        · subst hR; rw [WeilDivisor.coeff_ofPoint_self, mul_one]; exact Finsupp.single_eq_same
        · rw [WeilDivisor.coeff_ofPoint_of_ne hR, mul_zero]
          exact Finsupp.single_eq_of_ne hR
      rw [hs, map_zsmul, map_zsmul, map_zsmul, map_zsmul, WeilDivisor.domCongr_ofPoint,
        hpt P_lift]
  rintro ⟨c, hc⟩
  obtain ⟨D, rfl⟩ := (Place.orderSystem hFQ).divisorClass_surjective c
  have hD : Divisor.degree D = 0 := by
    rwa [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
  have hD' : Divisor.degree (Finsupp.domCongr (autPlace (F := F₀) σ) D) = 0 := by
    have h1 := (autPicZeroEquiv (K := AlgebraicClosure ℚ) hF₀ σ
      ⟨(Place.orderSystem hFQ).divisorClass D, hc⟩).2
    rw [AddMonoidHom.mem_ker, coe_autPicZeroEquiv_divisorClass hF₀ σ D hc,
      Divisor.degreeClass_divisorClass] at h1
    exact h1
  have haut_eq : autPicZeroEquiv (K := AlgebraicClosure ℚ) hF₀ σ
      ⟨(Place.orderSystem hFQ).divisorClass D, hc⟩ =
      ⟨(Place.orderSystem hFQ).divisorClass (Finsupp.domCongr (autPlace (F := F₀) σ) D), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD'⟩ :=
    Subtype.ext (coe_autPicZeroEquiv_divisorClass hF₀ σ D hc)
  have hred_eq : redPicZero hFQ hFbar red_div hdeg hprin
      ⟨(Place.orderSystem hFQ).divisorClass D, hc⟩ =
      ⟨(Place.orderSystem hFbar).divisorClass (red_div D), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hdeg D, hD]⟩ :=
    Subtype.ext (coe_redPicZero_divisorClass hFQ hFbar red_div hdeg hprin D hD)
  apply Subtype.ext
  rw [haut_eq, coe_redPicZero_divisorClass hFQ hFbar red_div hdeg hprin _ hD', hred_eq]
  change (Place.orderSystem hFbar).divisorClass
      (red_div (Finsupp.domCongr (autPlace (F := F₀) σ) D)) =
    (spanPicZeroEnd hFbar hE ι₁ ι₂ _ : (Place.orderSystem hFbar).ClassGroup)
  rw [spanPicZeroEnd_divisorClass hFbar hE ι₁ ι₂ (red_div D) (by rw [hdeg D, hD]), hdiv D]

private theorem corrZero_quadratic_apply_eq_zero (ξ_F T_red D_red : CorrZero hF hex)
    (hquad : ξ_F ^ 2 - T_red * ξ_F + D_red * (ℓ : CorrZero hF hex) = 0)
    (y : GeomPicZero hF hex) :
    corrZeroToEnd hF hex ξ_F (corrZeroToEnd hF hex ξ_F y) -
      corrZeroToEnd hF hex T_red (corrZeroToEnd hF hex ξ_F y) +
      ℓ • corrZeroToEnd hF hex D_red y = 0 := by
  have hnat : ∀ m : ℕ, ((m : AddMonoid.End (GeomPicZero hF hex)) y) = m • y := fun m ↦ by
    induction m with
    | zero => rw [Nat.cast_zero, zero_smul]; rfl
    | succ k ih =>
      rw [Nat.cast_succ, add_smul, one_smul]
      change (k : AddMonoid.End (GeomPicZero hF hex)) y + y = k • y + y
      rw [ih]
  have hact : corrZeroToEnd hF hex (ξ_F ^ 2 - T_red * ξ_F + D_red * (ℓ : CorrZero hF hex)) y =
      0 := by rw [hquad, map_zero]; rfl
  rw [map_add, map_sub, sq, map_mul, map_mul, map_mul, map_natCast] at hact
  change corrZeroToEnd hF hex ξ_F (corrZeroToEnd hF hex ξ_F y) -
      corrZeroToEnd hF hex T_red (corrZeroToEnd hF hex ξ_F y) +
      corrZeroToEnd hF hex D_red ((ℓ : AddMonoid.End (GeomPicZero hF hex)) y) = 0 at hact
  rwa [hnat ℓ, map_nsmul] at hact

private theorem torsion_eq_zero_of_redPic_injective {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (redPic : G →+ H) {n : ℕ}
    (hinj : ∀ t₁ t₂ : AddSubgroup.torsionBy G (n : ℤ), redPic t₁.1 = redPic t₂.1 → t₁ = t₂)
    (m : ℕ) (a b c : AddSubgroup.torsionBy G (n : ℤ)) {va vb vc : H}
    (ha : redPic a.1 = va) (hb : redPic b.1 = vb) (hc : redPic c.1 = vc)
    (h : va - vb + m • vc = 0) : a - b + m • c = 0 := by
  apply hinj
  rw [AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_nsmul, AddSubgroup.coe_zero,
    map_add, map_sub, map_nsmul, map_zero, ha, hb, hc]
  exact h

/-- **Igusa–Kronecker Congruence on `Pic⁰[n]` from a Quadratic Congruence in `CorrZero`**:
given `redPic` injective on `Pic⁰(F₀ ⊗_ℚ ℚ̄)[n]` intertwining `σ` with `ξ_F`, the Hecke span
`(E₀, ι₁, ι₂)` with `T_red`, and the diamond automorphism `δ_ℓ` with `D_red`, the quadratic
relation `ξ_F ^ 2 - T_red * ξ_F + D_red * ℓ = 0` in `CorrZero hF hex` yields the exact
Igusa–Kronecker equation `σ(σ(t)) - T_ℓ(σ(t)) + ℓ • δ_ℓ(t) = 0` on `Pic⁰(F₀ ⊗_ℚ ℚ̄)[n]`. -/
theorem igusaKronecker_torsion_of_corrZero_quadratic {E₀ : Type u} [Field E₀] [Algebra ℚ E₀]
    (hE₀ : IsFunctionField ℚ E₀) (hexE₀ : IsIntegrallyClosedIn ℚ E₀) (n : ℕ)
    (ι₁ ι₂ : F₀ →ₐ[ℚ] E₀) [FiniteDimensional ι₁.fieldRange E₀]
    [FiniteDimensional ι₂.fieldRange E₀] (δ_ℓ : F₀ ≃ₐ[ℚ] F₀)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (ξ_F T_red D_red : CorrZero hF hex)
    (hquad : ξ_F ^ 2 - T_red * ξ_F + D_red * (ℓ : CorrZero hF hex) = 0)
    (redPic : AlgClosurePicZero hF₀ hex₀ →+ GeomPicZero hF hex)
    (hinj : ∀ t₁ t₂ : AlgClosurePicZeroTorsion hF₀ hex₀ n, redPic t₁.1 = redPic t₂.1 → t₁ = t₂)
    (hσ_compat : ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
      redPic (Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n σ) t).1 =
        corrZeroToEnd hF hex ξ_F (redPic t.1))
    (hT_compat : ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
      redPic (algSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂ t).1 =
        corrZeroToEnd hF hex T_red (redPic t.1))
    (hD_compat : ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
      redPic (algAutPicZeroTorsionEnd hF₀ hex₀ n δ_ℓ t).1 =
        corrZeroToEnd hF hex D_red (redPic t.1)) :
    ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
      Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n σ)
          (Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n σ) t) -
        algSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂
          (Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n σ) t) +
        ℓ • algAutPicZeroTorsionEnd hF₀ hex₀ n δ_ℓ t = 0 := by
  intro t
  exact torsion_eq_zero_of_redPic_injective redPic hinj ℓ _ _ _
    ((hσ_compat _).trans (congrArg _ (hσ_compat t)))
    ((hT_compat _).trans (congrArg _ (hσ_compat t)))
    (hD_compat t)
    (corrZero_quadratic_apply_eq_zero hF hex ξ_F T_red D_red hquad (redPic t.1))

/-- **Direct `HasAlgModelAndIgusa` Assembly (Frobenius Orientation)**: combines inertia triviality,
Eichler–Shimura `T_red = frobCorr + verschiebungCorr * autCorr σ_mod`, and arithmetic Frobenius
reducing to `frobCorr` to deliver the exact lines 1366–1374 target of `HasAlgModelAndIgusa`. -/
theorem igusaKronecker_of_eichlerShimura_frob {E₀ : Type u} [Field E₀] [Algebra ℚ E₀]
    (hE₀ : IsFunctionField ℚ E₀) (hexE₀ : IsIntegrallyClosedIn ℚ E₀) (n : ℕ)
    (ι₁ ι₂ : F₀ →ₐ[ℚ] E₀) [FiniteDimensional ι₁.fieldRange E₀]
    [FiniteDimensional ι₂.fieldRange E₀] (δ_ℓ : F₀ ≃ₐ[ℚ] F₀) (δ_mod : F ≃ₐ[ZMod ℓ] F)
    (T_red : CorrZero hF hex)
    (hES : T_red = frobCorr hF hex + verschiebungCorr hF hex * autCorr hF hex δ_mod)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    (redPic : AlgClosurePicZero hF₀ hex₀ →+ GeomPicZero hF hex)
    (hinj : ∀ t₁ t₂ : AlgClosurePicZeroTorsion hF₀ hex₀ n, redPic t₁.1 = redPic t₂.1 → t₁ = t₂)
    (hinertia :
      let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
      ∀ g ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
        ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
          redPic (autPicZeroEquiv (K := AlgebraicClosure ℚ) hF₀ g t.1) = redPic t.1)
    (hfrob_compat : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
      ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
        redPic (Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n σ) t).1 =
          corrZeroToEnd hF hex (frobCorr hF hex) (redPic t.1))
    (hT_compat : ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
      redPic (algSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂ t).1 =
        corrZeroToEnd hF hex T_red (redPic t.1))
    (hD_compat : ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
      redPic (algAutPicZeroTorsionEnd hF₀ hex₀ n δ_ℓ t).1 =
        corrZeroToEnd hF hex (autCorr hF hex δ_mod) (redPic t.1)) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤
        (galoisActionPicZeroTorsion hF₀ hex₀ n).ker ∧
      ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
        ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
          Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n σ)
              (Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n σ) t) -
            algSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂
              (Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n σ) t) +
            ℓ • algAutPicZeroTorsionEnd hF₀ hex₀ n δ_ℓ t = 0 :=
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  ⟨inertia_le_ker_galoisActionPicZeroTorsion_of_redPic_injective hF hex hF₀ hex₀ n Q redPic hinj
      hinertia,
    fun σ hσ ↦ igusaKronecker_torsion_of_corrZero_quadratic hF hex hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂ δ_ℓ
      σ (frobCorr hF hex) T_red (autCorr hF hex δ_mod)
      (eichlerShimura_quadratic_frobCorr hF hex T_red δ_mod hES) redPic hinj
      (hfrob_compat σ hσ) hT_compat hD_compat⟩

/-- **Direct `HasAlgModelAndIgusa` Assembly (Shimura `μ_L`-Model Orientation)**: the companion
assembly when arithmetic Frobenius reduces mod `Q` to `verschiebungCorr * autCorr δ_mod`. -/
theorem igusaKronecker_of_eichlerShimura_verschiebungAut {E₀ : Type u} [Field E₀] [Algebra ℚ E₀]
    (hE₀ : IsFunctionField ℚ E₀) (hexE₀ : IsIntegrallyClosedIn ℚ E₀) (n : ℕ)
    (ι₁ ι₂ : F₀ →ₐ[ℚ] E₀) [FiniteDimensional ι₁.fieldRange E₀]
    [FiniteDimensional ι₂.fieldRange E₀] (δ_ℓ : F₀ ≃ₐ[ℚ] F₀) (δ_mod : F ≃ₐ[ZMod ℓ] F)
    (T_red : CorrZero hF hex)
    (hES : T_red = frobCorr hF hex + verschiebungCorr hF hex * autCorr hF hex δ_mod)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    (redPic : AlgClosurePicZero hF₀ hex₀ →+ GeomPicZero hF hex)
    (hinj : ∀ t₁ t₂ : AlgClosurePicZeroTorsion hF₀ hex₀ n, redPic t₁.1 = redPic t₂.1 → t₁ = t₂)
    (hinertia :
      let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
      ∀ g ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
        ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
          redPic (autPicZeroEquiv (K := AlgebraicClosure ℚ) hF₀ g t.1) = redPic t.1)
    (hfrob_compat : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
      ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
        redPic (Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n σ) t).1 =
          corrZeroToEnd hF hex (verschiebungCorr hF hex * autCorr hF hex δ_mod) (redPic t.1))
    (hT_compat : ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
      redPic (algSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂ t).1 =
        corrZeroToEnd hF hex T_red (redPic t.1))
    (hD_compat : ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
      redPic (algAutPicZeroTorsionEnd hF₀ hex₀ n δ_ℓ t).1 =
        corrZeroToEnd hF hex (autCorr hF hex δ_mod) (redPic t.1)) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤
        (galoisActionPicZeroTorsion hF₀ hex₀ n).ker ∧
      ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
        ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
          Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n σ)
              (Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n σ) t) -
            algSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂
              (Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n σ) t) +
            ℓ • algAutPicZeroTorsionEnd hF₀ hex₀ n δ_ℓ t = 0 :=
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  ⟨inertia_le_ker_galoisActionPicZeroTorsion_of_redPic_injective hF hex hF₀ hex₀ n Q redPic hinj
      hinertia,
    fun σ hσ ↦ igusaKronecker_torsion_of_corrZero_quadratic hF hex hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂ δ_ℓ
      σ (verschiebungCorr hF hex * autCorr hF hex δ_mod) T_red (autCorr hF hex δ_mod)
      (eichlerShimura_quadratic_verschiebungAut hF hex T_red δ_mod hES) redPic hinj
      (hfrob_compat σ hσ) hT_compat hD_compat⟩

end IgusaKroneckerOnTorsion

/-! ### 4. Shimura `μ_L`-Model Cyclotomic-Diamond Galois Twist -/

section CyclotomicDiamondTwist

private theorem constExtAlgHom_eq_of_tensor {F₀ : Type u} [Field F₀] [Algebra ℚ F₀]
    (f g : FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) →ₐ[AlgebraicClosure ℚ]
      FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ))
    (h : ∀ (a : F₀) (c : AlgebraicClosure ℚ),
      f (algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) _ (a ⊗ₜ[ℚ] c)) =
        g (algebraMap (F₀ ⊗[ℚ] AlgebraicClosure ℚ) _ (a ⊗ₜ[ℚ] c))) : f = g := by
  have hon : ∀ u : F₀ ⊗[ℚ] AlgebraicClosure ℚ, f (algebraMap _ _ u) = g (algebraMap _ _ u) :=
    fun u ↦ TensorProduct.inductionOn u h (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  ext z
  exact hon z

private theorem constExtAlgHom_id_eq {F₀ : Type u} [Field F₀] [Algebra ℚ F₀]
    [IsDomain (F₀ ⊗[ℚ] AlgebraicClosure ℚ)] :
    constExtAlgHom (K := AlgebraicClosure ℚ) (AlgHom.id ℚ F₀) =
      AlgHom.id (AlgebraicClosure ℚ) (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)) :=
  constExtAlgHom_eq_of_tensor _ _ fun a c ↦ by rw [constExtAlgHom_algebraMap_tensor]; rfl

private theorem constExtAlgHom_comp_eq {F₀ : Type u} [Field F₀] [Algebra ℚ F₀]
    [IsDomain (F₀ ⊗[ℚ] AlgebraicClosure ℚ)] (ι₁ ι₂ : F₀ →ₐ[ℚ] F₀) :
    constExtAlgHom (K := AlgebraicClosure ℚ) (ι₁.comp ι₂) =
      (constExtAlgHom (K := AlgebraicClosure ℚ) ι₁).comp
        (constExtAlgHom (K := AlgebraicClosure ℚ) ι₂) :=
  constExtAlgHom_eq_of_tensor _ _ fun a c ↦ by
    simp only [AlgHom.comp_apply, constExtAlgHom_algebraMap_tensor]

private noncomputable def constExtAlgEquiv {F₀ : Type u} [Field F₀] [Algebra ℚ F₀]
    [IsDomain (F₀ ⊗[ℚ] AlgebraicClosure ℚ)] (δ : F₀ ≃ₐ[ℚ] F₀) :
    FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) ≃ₐ[AlgebraicClosure ℚ]
      FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ) :=
  AlgEquiv.ofAlgHom (constExtAlgHom (K := AlgebraicClosure ℚ) δ.toAlgHom)
    (constExtAlgHom (K := AlgebraicClosure ℚ) δ.symm.toAlgHom)
    (by
      rw [← constExtAlgHom_comp_eq,
        show δ.toAlgHom.comp δ.symm.toAlgHom = AlgHom.id ℚ F₀ from
          AlgHom.ext fun x ↦ δ.apply_symm_apply x,
        constExtAlgHom_id_eq])
    (by
      rw [← constExtAlgHom_comp_eq,
        show δ.symm.toAlgHom.comp δ.toAlgHom = AlgHom.id ℚ F₀ from
          AlgHom.ext fun x ↦ δ.symm_apply_apply x,
        constExtAlgHom_id_eq])

/-- Additive automorphism of `Pic⁰(F₀ ⊗_ℚ ℚ̄)[n]` induced by a `ℚ`-automorphism
`δ : F₀ ≃ₐ[ℚ] F₀`. -/
noncomputable def algAutPicZeroTorsionAut {F₀ : Type u} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) (n : ℕ) (δ : F₀ ≃ₐ[ℚ] F₀) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    AddAut (AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ)) :=
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let hFQ := isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀
  restrictPicZeroEquivToTorsion hFQ hFQ n
    (degreeZeroClassGroupEquivOfAlgEquiv hFQ hFQ (constExtAlgEquiv δ))

private theorem constExtAlgEquiv_toAlgHom {F₀ : Type u} [Field F₀] [Algebra ℚ F₀]
    [IsDomain (F₀ ⊗[ℚ] AlgebraicClosure ℚ)] (δ : F₀ ≃ₐ[ℚ] F₀) :
    (constExtAlgEquiv δ).toAlgHom = constExtAlgHom (K := AlgebraicClosure ℚ) δ.toAlgHom := by
  ext z; rfl

private theorem coe_algAutPicZeroTorsionAut_aux {F₀ : Type u} [Field F₀] [Algebra ℚ F₀]
    [IsDomain (F₀ ⊗[ℚ] AlgebraicClosure ℚ)] (hF₀ : IsFunctionField ℚ F₀) (n : ℕ)
    (δ : F₀ ≃ₐ[ℚ] F₀)
    (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ)) :
    let hFQ := isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀
    let _ := finiteDimensional_algEquiv_fieldRange δ
    let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ) δ.toAlgHom
    (restrictPicZeroEquivToTorsion hFQ hFQ n
      (degreeZeroClassGroupEquivOfAlgEquiv hFQ hFQ (constExtAlgEquiv δ)) t).1 =
      algHomConormPicZero hFQ hFQ (constExtAlgHom (K := AlgebraicClosure ℚ) δ.toAlgHom) t.1 := by
  intro hFQ _ _
  let _ := finiteDimensional_algEquiv_fieldRange (constExtAlgEquiv δ)
  rw [coe_restrictPicZeroEquivToTorsion_apply]
  exact ((DFunLike.congr_fun
    (algHomConormPicZero_algEquiv hFQ hFQ (constExtAlgEquiv δ)) t.1).symm).trans
    (DFunLike.congr_fun (algHomConormPicZero_congr hFQ hFQ (constExtAlgEquiv_toAlgHom δ)) t.1)

theorem algAutPicZeroTorsionAut_apply {F₀ : Type u} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) (n : ℕ) (δ : F₀ ≃ₐ[ℚ] F₀)
    (t : let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
      AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ)) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    algAutPicZeroTorsionAut hF₀ hex₀ n δ t = algAutPicZeroTorsionEnd hF₀ hex₀ n δ t := by
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let hFQ := isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀
  let _ := finiteDimensional_algEquiv_fieldRange δ
  let _ := finiteDimensional_id_fieldRange ℚ F₀
  let _ := finiteDimensional_id_fieldRange (AlgebraicClosure ℚ)
    (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ))
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ) δ.toAlgHom
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ) (AlgHom.id ℚ F₀)
  apply Subtype.ext
  change (restrictPicZeroEquivToTorsion hFQ hFQ n
      (degreeZeroClassGroupEquivOfAlgEquiv hFQ hFQ (constExtAlgEquiv δ)) t).1 =
    spanPicZeroEnd hFQ hFQ (constExtAlgHom (K := AlgebraicClosure ℚ) δ.toAlgHom)
      (constExtAlgHom (K := AlgebraicClosure ℚ) (AlgHom.id ℚ F₀)) t.1
  rw [coe_algAutPicZeroTorsionAut_aux hF₀ n δ t, ModularCurveDescent.spanPicZeroEnd_apply,
    algHomNormPicZero_congr hFQ hFQ constExtAlgHom_id_eq, algHomNormPicZero_id,
    AddMonoidHom.id_apply]

private theorem restrictPicZeroEquivToTorsion_mul_general {K F : Type*} [Field K] [Field F]
    [Algebra K F] (hF : IsFunctionField K F) (n : ℕ) (e₁ e₂ e₁₂ : F ≃ₐ[K] F)
    (he : e₁₂.toAlgHom = e₁.toAlgHom.comp e₂.toAlgHom)
    (t : AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ)) :
    restrictPicZeroEquivToTorsion hF hF n (degreeZeroClassGroupEquivOfAlgEquiv hF hF e₁₂) t =
      restrictPicZeroEquivToTorsion hF hF n (degreeZeroClassGroupEquivOfAlgEquiv hF hF e₁)
        (restrictPicZeroEquivToTorsion hF hF n (degreeZeroClassGroupEquivOfAlgEquiv hF hF e₂)
          t) := by
  let _ := finiteDimensional_algEquiv_fieldRange e₁
  let _ := finiteDimensional_algEquiv_fieldRange e₂
  let _ := finiteDimensional_algEquiv_fieldRange e₁₂
  have _ : FiniteDimensional (e₁.toAlgHom.comp e₂.toAlgHom).fieldRange F := by
    rw [← he]; exact finiteDimensional_algEquiv_fieldRange e₁₂
  apply Subtype.ext
  rw [coe_restrictPicZeroEquivToTorsion_apply, coe_restrictPicZeroEquivToTorsion_apply,
    coe_restrictPicZeroEquivToTorsion_apply]
  have h12 : degreeZeroClassGroupEquivOfAlgEquiv hF hF e₁₂ t.1 =
      algHomConormPicZero hF hF e₁₂.toAlgHom t.1 :=
    (DFunLike.congr_fun (algHomConormPicZero_algEquiv hF hF e₁₂) t.1).symm
  have h1 : degreeZeroClassGroupEquivOfAlgEquiv hF hF e₁
        (degreeZeroClassGroupEquivOfAlgEquiv hF hF e₂ t.1) =
      algHomConormPicZero hF hF e₁.toAlgHom
        (degreeZeroClassGroupEquivOfAlgEquiv hF hF e₂ t.1) :=
    (DFunLike.congr_fun (algHomConormPicZero_algEquiv hF hF e₁) _).symm
  have h2 : degreeZeroClassGroupEquivOfAlgEquiv hF hF e₂ t.1 =
      algHomConormPicZero hF hF e₂.toAlgHom t.1 :=
    (DFunLike.congr_fun (algHomConormPicZero_algEquiv hF hF e₂) t.1).symm
  have hcomp := DFunLike.congr_fun (algHomConormPicZero_comp hF hF hF e₂.toAlgHom e₁.toAlgHom) t.1
  rw [AddMonoidHom.comp_apply] at hcomp
  rw [h12, h1, h2]
  exact (DFunLike.congr_fun (algHomConormPicZero_congr hF hF he) t.1).trans hcomp

private theorem algAutPicZeroTorsionAut_mul_aux {F₀ : Type u} [Field F₀] [Algebra ℚ F₀]
    [IsDomain (F₀ ⊗[ℚ] AlgebraicClosure ℚ)] (hF₀ : IsFunctionField ℚ F₀) (n : ℕ)
    (δ₁ δ₂ : F₀ ≃ₐ[ℚ] F₀)
    (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ)) :
    let hFQ := isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀
    let f := fun δ : F₀ ≃ₐ[ℚ] F₀ ↦ restrictPicZeroEquivToTorsion hFQ hFQ n
      (degreeZeroClassGroupEquivOfAlgEquiv hFQ hFQ (constExtAlgEquiv δ))
    f (δ₁ * δ₂) t = f δ₁ (f δ₂ t) := by
  intro hFQ _
  refine restrictPicZeroEquivToTorsion_mul_general hFQ n
    (constExtAlgEquiv δ₁) (constExtAlgEquiv δ₂) (constExtAlgEquiv (δ₁ * δ₂)) ?_ t
  rw [constExtAlgEquiv_toAlgHom, constExtAlgEquiv_toAlgHom, constExtAlgEquiv_toAlgHom,
    ← constExtAlgHom_comp_eq]
  exact congrArg (constExtAlgHom (K := AlgebraicClosure ℚ)) (AlgHom.ext fun _ ↦ rfl)

private theorem algAutPicZeroTorsionAut_one_aux {F₀ : Type u} [Field F₀] [Algebra ℚ F₀]
    [IsDomain (F₀ ⊗[ℚ] AlgebraicClosure ℚ)] (hF₀ : IsFunctionField ℚ F₀) (n : ℕ)
    (t : AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker (n : ℤ)) :
    let hFQ := isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀
    restrictPicZeroEquivToTorsion hFQ hFQ n
      (degreeZeroClassGroupEquivOfAlgEquiv hFQ hFQ (constExtAlgEquiv (1 : F₀ ≃ₐ[ℚ] F₀))) t =
      t := by
  intro hFQ
  let _ := finiteDimensional_algEquiv_fieldRange (1 : F₀ ≃ₐ[ℚ] F₀)
  let _ := finiteDimensional_id_fieldRange (AlgebraicClosure ℚ)
    (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ))
  let _ := finiteDimensional_constExtAlgHom_fieldRange (K := AlgebraicClosure ℚ)
    (1 : F₀ ≃ₐ[ℚ] F₀).toAlgHom
  have hid_eq : constExtAlgHom (K := AlgebraicClosure ℚ) (1 : F₀ ≃ₐ[ℚ] F₀).toAlgHom =
      AlgHom.id (AlgebraicClosure ℚ) (FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ)) :=
    (congrArg (constExtAlgHom (K := AlgebraicClosure ℚ))
      (AlgHom.ext fun _ ↦ rfl)).trans constExtAlgHom_id_eq
  apply Subtype.ext
  rw [coe_algAutPicZeroTorsionAut_aux hF₀ n 1 t]
  exact (DFunLike.congr_fun (algHomConormPicZero_congr hFQ hFQ hid_eq) t.1).trans
    (DFunLike.congr_fun (algHomConormPicZero_id hFQ) t.1)

private def twistedAddAutAction {G M N : Type*} [Group M] [Group N] [AddCommGroup G]
    (ρ₀ : M →* Multiplicative (AddAut G)) (α : N → AddAut G) (χ : M →* N)
    (h1 : ∀ x : G, α 1 x = x)
    (hmul : ∀ (n₁ n₂ : N) (x : G), α (n₁ * n₂) x = α n₁ (α n₂ x))
    (hcomm : ∀ (m : M) (n : N) (x : G),
      Multiplicative.toAdd (ρ₀ m) (α n x) = α n (Multiplicative.toAdd (ρ₀ m) x)) :
    M →* Multiplicative (AddAut G) where
  toFun g := Multiplicative.ofAdd ((α (χ g)).trans (Multiplicative.toAdd (ρ₀ g)))
  map_one' := by
    apply Multiplicative.toAdd.injective; apply AddEquiv.ext; intro t
    simp only [toAdd_ofAdd, map_one, AddEquiv.trans_apply, toAdd_one, AddAut.zero_apply]
    exact h1 t
  map_mul' g₁ g₂ := by
    apply Multiplicative.toAdd.injective; apply AddEquiv.ext; intro t
    simp only [toAdd_mul, toAdd_ofAdd, AddAut.add_apply, AddEquiv.trans_apply, map_mul]
    rw [hmul, hcomm]

private theorem twistedAddAutAction_apply {G M N : Type*} [Group M] [Group N] [AddCommGroup G]
    (ρ₀ : M →* Multiplicative (AddAut G)) (α : N → AddAut G) (χ : M →* N)
    (h1 : ∀ x : G, α 1 x = x) (hmul : ∀ n₁ n₂ x, α (n₁ * n₂) x = α n₁ (α n₂ x))
    (hcomm : ∀ m n x, Multiplicative.toAdd (ρ₀ m) (α n x) = α n (Multiplicative.toAdd (ρ₀ m) x))
    (g : M) (x : G) :
    Multiplicative.toAdd (twistedAddAutAction ρ₀ α χ h1 hmul hcomm g) x =
      Multiplicative.toAdd (ρ₀ g) (α (χ g) x) := rfl

private theorem twistedAddAutAction_inertia_le_ker {G M N : Type*} [Group M] [Group N]
    [AddCommGroup G] (ρ₀ : M →* Multiplicative (AddAut G)) (α : N → AddAut G) (χ : M →* N)
    (h1 : ∀ x : G, α 1 x = x) (hmul : ∀ n₁ n₂ x, α (n₁ * n₂) x = α n₁ (α n₂ x))
    (hcomm : ∀ m n x, Multiplicative.toAdd (ρ₀ m) (α n x) = α n (Multiplicative.toAdd (ρ₀ m) x))
    (H : Subgroup M) (hHρ : H ≤ ρ₀.ker) (hHχ : H ≤ χ.ker) :
    H ≤ (twistedAddAutAction ρ₀ α χ h1 hmul hcomm).ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  apply Multiplicative.toAdd.injective; apply AddEquiv.ext; intro t
  change Multiplicative.toAdd (ρ₀ g) (α (χ g) t) = t
  have hχg : χ g = 1 := hHχ hg
  have hgg : ρ₀ g = 1 := hHρ hg
  rw [hχg, h1, hgg]; rfl

/-- **Cyclotomic-Diamond Twisted Galois Action on `Pic⁰(F₀ ⊗_ℚ ℚ̄)[n]`**: twisting
`galoisActionPicZeroTorsion` by a diamond-character composite `g ↦ diamondAut (χ g)` produces a
group homomorphism `Gal(ℚ̄/ℚ) →* Multiplicative (AddAut Pic⁰[n])` reflecting Shimura's `μ_L`-model
Galois descent. -/
noncomputable def cyclotomicDiamondTwistedGaloisAction {L : ℕ} {F₀ : Type u} [Field F₀]
    [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) (n : ℕ)
    (diamondAut : (ZMod L)ˣ →* (F₀ ≃ₐ[ℚ] F₀))
    (χ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (ZMod L)ˣ) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* Multiplicative (AddAut
      (AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker
          (n : ℤ))) :=
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  twistedAddAutAction (galoisActionPicZeroTorsion hF₀ hex₀ n)
    (fun u ↦ algAutPicZeroTorsionAut hF₀ hex₀ n (diamondAut u)) χ
    (fun t ↦ (congrArg (fun δ ↦ algAutPicZeroTorsionAut hF₀ hex₀ n δ t)
      (map_one diamondAut)).trans (algAutPicZeroTorsionAut_one_aux hF₀ n t))
    (fun u₁ u₂ t ↦ (congrArg (fun δ ↦ algAutPicZeroTorsionAut hF₀ hex₀ n δ t)
      (map_mul diamondAut u₁ u₂)).trans
      (algAutPicZeroTorsionAut_mul_aux hF₀ n (diamondAut u₁) (diamondAut u₂) t))
    (fun g u t ↦
      (congrArg (fun x ↦ Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n g) x)
        (algAutPicZeroTorsionAut_apply hF₀ hex₀ n (diamondAut u) t)).trans <|
      (galoisActionPicZeroTorsion_comm_aut hF₀ hex₀ n (diamondAut u) g t).trans
        (algAutPicZeroTorsionAut_apply hF₀ hex₀ n (diamondAut u) _).symm)

/-- **Inertia Triviality and Igusa–Kronecker Congruence for the Cyclotomic-Diamond Twist**:
if `Q.inertia ≤ χ.ker`, `χ σ = u_ℓ`, `galoisActionPicZeroTorsion σ` reduces to `verschiebungCorr`,
and `diamondAut u_ℓ` reduces to `autCorr δ_mod`, then the twisted action
`ρ := cyclotomicDiamondTwistedGaloisAction hF₀ hex₀ n diamondAut χ` is unramified at `Q` and
satisfies `ρ(σ)² - T_ℓ ∘ ρ(σ) + ℓ • ⟨ℓ⟩ = 0` on `Pic⁰(F₀ ⊗_ℚ ℚ̄)[n]`. -/
theorem cyclotomicDiamondTwistedGaloisAction_igusa {L : ℕ} {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type v} [Field F] [Algebra (ZMod ℓ) F]
    (hF : IsFunctionField (ZMod ℓ) F) (hex : IsIntegrallyClosedIn (ZMod ℓ) F)
    {F₀ E₀ : Type u} [Field F₀] [Field E₀] [Algebra ℚ F₀] [Algebra ℚ E₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    (hE₀ : IsFunctionField ℚ E₀) (hexE₀ : IsIntegrallyClosedIn ℚ E₀) (n : ℕ)
    (ι₁ ι₂ : F₀ →ₐ[ℚ] E₀) [FiniteDimensional ι₁.fieldRange E₀]
    [FiniteDimensional ι₂.fieldRange E₀]
    (diamondAut : (ZMod L)ˣ →* (F₀ ≃ₐ[ℚ] F₀))
    (χ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (ZMod L)ˣ)
    (u_ℓ : (ZMod L)ˣ) (δ_mod : F ≃ₐ[ZMod ℓ] F) (T_red : CorrZero hF hex)
    (hES : T_red = frobCorr hF hex + verschiebungCorr hF hex * autCorr hF hex δ_mod)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    (hχ_in : Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ χ.ker)
    (hχ_frob : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      IsArithFrobAt ℤ σ Q → χ σ = u_ℓ)
    (redPic : AlgClosurePicZero hF₀ hex₀ →+ GeomPicZero hF hex)
    (hinj : ∀ t₁ t₂ : AlgClosurePicZeroTorsion hF₀ hex₀ n, redPic t₁.1 = redPic t₂.1 → t₁ = t₂)
    (hinertia :
      let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
      ∀ g ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
        ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
          redPic (autPicZeroEquiv (K := AlgebraicClosure ℚ) hF₀ g t.1) = redPic t.1)
    (hver_compat : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
      ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
        redPic (Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n σ) t).1 =
          corrZeroToEnd hF hex (verschiebungCorr hF hex) (redPic t.1))
    (hT_compat : ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
      redPic (algSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂ t).1 =
        corrZeroToEnd hF hex T_red (redPic t.1))
    (hD_compat : ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
      redPic (algAutPicZeroTorsionEnd hF₀ hex₀ n (diamondAut u_ℓ) t).1 =
        corrZeroToEnd hF hex (autCorr hF hex δ_mod) (redPic t.1)) :
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    let ρ := cyclotomicDiamondTwistedGaloisAction hF₀ hex₀ n diamondAut χ
    Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
      ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
        ∀ t : AlgClosurePicZeroTorsion hF₀ hex₀ n,
          Multiplicative.toAdd (ρ σ) (Multiplicative.toAdd (ρ σ) t) -
            algSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂ (Multiplicative.toAdd (ρ σ) t) +
            ℓ • algAutPicZeroTorsionEnd hF₀ hex₀ n (diamondAut u_ℓ) t = 0 := by
  intro _ ρ
  have hker0 := inertia_le_ker_galoisActionPicZeroTorsion_of_redPic_injective hF hex hF₀ hex₀ n Q
    redPic hinj hinertia
  refine ⟨twistedAddAutAction_inertia_le_ker _ _ _ _ _ _ _ hker0 hχ_in, fun σ hσ t ↦ ?_⟩
  have hρσ : ∀ s, redPic (Multiplicative.toAdd (ρ σ) s).1 =
      corrZeroToEnd hF hex (verschiebungCorr hF hex * autCorr hF hex δ_mod) (redPic s.1) := by
    intro s
    have h1 : redPic (Multiplicative.toAdd (ρ σ) s).1 =
        redPic (Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n σ)
          (algAutPicZeroTorsionEnd hF₀ hex₀ n (diamondAut u_ℓ) s)).1 :=
      (congrArg (fun x ↦ redPic x.1) (twistedAddAutAction_apply _ _ _ _ _ _ σ s)).trans <|
        congrArg
          (fun x ↦ redPic (Multiplicative.toAdd (galoisActionPicZeroTorsion hF₀ hex₀ n σ) x).1) <|
          (congrArg (fun u ↦ algAutPicZeroTorsionAut hF₀ hex₀ n (diamondAut u) s)
            (hχ_frob σ hσ)).trans (algAutPicZeroTorsionAut_apply hF₀ hex₀ n (diamondAut u_ℓ) s)
    exact h1.trans <| (hver_compat σ hσ _).trans <|
      (congrArg (corrZeroToEnd hF hex (verschiebungCorr hF hex)) (hD_compat s)).trans <| by
        rw [map_mul]; rfl
  have hquad := eichlerShimura_quadratic_verschiebungAut hF hex T_red δ_mod hES
  exact torsion_eq_zero_of_redPic_injective redPic hinj ℓ _ _ _
    ((hρσ _).trans (congrArg _ (hρσ t)))
    ((hT_compat _).trans (congrArg _ (hρσ t)))
    (hD_compat t)
    (corrZero_quadratic_apply_eq_zero hF hex _ T_red _ hquad (redPic t.1))

end CyclotomicDiamondTwist

end PaperLib.GaloisRepresentation.ModularNewform.EichlerShimuraCongruence
