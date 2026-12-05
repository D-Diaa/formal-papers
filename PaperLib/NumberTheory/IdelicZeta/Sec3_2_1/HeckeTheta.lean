/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassTheta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_2_1.HeckeRootNumber
public import PaperLib.NumberTheory.IdelicZeta.Sec3_2_1.LocalEuler
public import Mathlib.NumberTheory.NumberField.DedekindZeta

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
import TauCeti.NumberTheory.LFunctions.Theta.Surface.Invariance
import TauCeti.NumberTheory.LFunctions.Theta.Surface.Volume
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.UnitAction
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact

/-!
# Global Hecke Theta Transformation, Mellin Kernel, and `WeakFEPair`

For an arbitrary number field `F` and an arbitrary normalized unitary Hecke character
`χ : HeckeCharacter F` (`χ.shift = 0`, `heckeAvgImShift χ = 0`), this module establishes:
1. Scaling constants `heckeScaleConst`, archimedean phase `heckeArchPhase`, complex-place shift
   `heckeTwoShiftFactor`, and norm-one idele class volume `ideleClassNormOneVol`.
2. Harmonic ideal theta series `heckeIdealTheta`, unit-scaling invariance, and Hecke Poisson
   transformation (`heckeIdealTheta_inv`).
3. Summed Mellin kernel `heckeKernel`, constant term `heckeKernelConst`, continuity, rapid decay,
   modular inversion (`heckeKernel_inv`), and `heckeFEPair : WeakFEPair ℂ`.
4. Character-inversion symmetry, global functional equation (`heckeFEPair_functional_equation`),
   and unfolding on `Re s > 1` (`heckeFEPair_Λ_eq_on_re_gt_one`).

## Main declarations

* `IdelicZeta.heckeScaleConst`, `IdelicZeta.heckeArchPhase`, `IdelicZeta.heckeTwoShiftFactor`,
  `IdelicZeta.ideleClassNormOneVol`
* `IdelicZeta.heckeIdealTheta`, `IdelicZeta.heckeIdealTheta_inv`
* `IdelicZeta.heckeKernel`, `IdelicZeta.heckeKernelConst`, `IdelicZeta.heckeKernel_inv`
* `IdelicZeta.heckeFEPair`, `IdelicZeta.heckeFEPair_symm_Λ`,
  `IdelicZeta.heckeFEPair_functional_equation`, `IdelicZeta.heckeFEPair_Λ_eq_on_re_gt_one`

## Source correspondence

Global Hecke ideal theta series, Poisson inversion, Mellin kernels, and weak functional-equation
pairs for Hecke `L`-functions.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units Set
  Submodule TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.LFunctions TauCeti.NumberField.mixedEmbedding
open scoped BigOperators ComplexConjugate NumberField Pointwise Real Topology nonZeroDivisors

namespace IdelicZeta

attribute [local instance] Classical.propDecidable

/-- Volume `2^{r₁} R h / w` of the norm-one idele class group `C_F¹`. -/
def ideleClassNormOneVol (F : Type*) [Field F] [NumberField F] : ℝ :=
  (2 : ℝ) ^ nrRealPlaces F * regulator F * classNumber F / torsionOrder F

/-- Definitional expansion of `ideleClassNormOneVol`. -/
theorem ideleClassNormOneVol_def (F : Type*) [Field F] [NumberField F] :
    ideleClassNormOneVol F =
      (2 : ℝ) ^ nrRealPlaces F * regulator F * classNumber F / torsionOrder F := (rfl)

/-- Positivity of `ideleClassNormOneVol F`. -/
theorem ideleClassNormOneVol_pos (F : Type*) [Field F] [NumberField F] :
    0 < ideleClassNormOneVol F := by
  have := regulator_pos F; have := classNumber_pos F; have := torsionOrder_pos F
  rw [ideleClassNormOneVol]; positivity

/-- Nonvanishing of `ideleClassNormOneVol F`. -/
theorem ideleClassNormOneVol_ne_zero (F : Type*) [Field F] [NumberField F] :
    ideleClassNormOneVol F ≠ 0 := (ideleClassNormOneVol_pos F).ne'

/-- Comparison between `NumberField.dedekindZeta_residue F` and `ideleClassNormOneVol F`. -/
theorem dedekindZeta_residue_eq_mul_ideleClassNormOneVol (F : Type*) [Field F] [NumberField F] :
    NumberField.dedekindZeta_residue F = (2 * Real.pi) ^ nrComplexPlaces F /
      Real.sqrt |(NumberField.discr F : ℝ)| * ideleClassNormOneVol F := by
  rw [NumberField.dedekindZeta_residue_def, ideleClassNormOneVol]; ring

variable {F : Type*} [Field F] [NumberField F]

/-! ### 1. Scaling constants, archimedean phase, and norm-one idele class volume -/

/-- Radial scaling constant `c_𝔞 = 4^{r₂} / (|d_F| N(𝔣) N(𝔞)²) = N(𝔣) / covol(σ(𝔞𝔣))²`
attached to a Hecke character `χ` and a nonzero integral ideal `𝔞`. -/
def heckeScaleConst (χ : HeckeCharacter F) (𝔞 : (Ideal (𝓞 F))⁰) : ℝ :=
  (4 : ℝ) ^ nrComplexPlaces F /
    ((NumberField.discr F).natAbs * Ideal.absNorm χ.finiteConductor *
      (Ideal.absNorm (𝔞 : Ideal (𝓞 F))) ^ 2)

/-- Definitional expansion of `heckeScaleConst`. -/
theorem heckeScaleConst_def (χ : HeckeCharacter F) (𝔞 : (Ideal (𝓞 F))⁰) :
    heckeScaleConst χ 𝔞 = (4 : ℝ) ^ nrComplexPlaces F /
      ((NumberField.discr F).natAbs * Ideal.absNorm χ.finiteConductor *
        (Ideal.absNorm (𝔞 : Ideal (𝓞 F))) ^ 2) := (rfl)

private abbrev condIdeal0 (χ : HeckeCharacter F) : (Ideal (𝓞 F))⁰ :=
  ⟨χ.finiteConductor, mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩

@[simp] theorem heckeScaleConst_inv (χ : HeckeCharacter F) (𝔞 : (Ideal (𝓞 F))⁰) :
    heckeScaleConst χ⁻¹ 𝔞 = heckeScaleConst χ 𝔞 := by
  simp [heckeScaleConst, HeckeCharacter.finiteConductor_inv]

/-- Positivity of the radial scaling constant `heckeScaleConst χ 𝔞`. -/
theorem heckeScaleConst_pos (χ : HeckeCharacter F) (𝔞 : (Ideal (𝓞 F))⁰) :
    0 < heckeScaleConst χ 𝔞 := by
  have := Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  have := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr χ.finiteConductor_ne_bot)
  have := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero 𝔞))
  rw [heckeScaleConst]; positivity

private theorem heckeScaleConst_eq_absNorm_div_covolume_sq (χ : HeckeCharacter F)
    (𝔞 : (Ideal (𝓞 F))⁰) :
    heckeScaleConst χ 𝔞 = (Ideal.absNorm χ.finiteConductor : ℝ) /
      ZLattice.covolume (idealLattice F (FractionalIdeal.mk0 F (𝔞 * condIdeal0 χ))) ^ 2 := by
  rw [covolume_idealLattice, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm,
    Submonoid.coe_mul, map_mul, Nat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast,
    mul_pow, mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), ← Int.cast_abs, ← Int.cast_natCast,
    Int.abs_eq_natAbs, show ((2 : ℝ)⁻¹ ^ nrComplexPlaces F) ^ 2 = ((4 : ℝ) ^ nrComplexPlaces F)⁻¹ by
      rw [← pow_mul, mul_comm, pow_mul, inv_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, inv_pow],
    heckeScaleConst]
  have : ((NumberField.discr F).natAbs : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F))
  have : (Ideal.absNorm χ.finiteConductor : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr χ.finiteConductor_ne_bot)
  have : (Ideal.absNorm (𝔞 : Ideal (𝓞 F)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero 𝔞))
  change (4 : ℝ) ^ nrComplexPlaces F / (((NumberField.discr F).natAbs : ℝ) *
      (Ideal.absNorm χ.finiteConductor : ℝ) * (Ideal.absNorm (𝔞 : Ideal (𝓞 F)) : ℝ) ^ 2) =
    (Ideal.absNorm χ.finiteConductor : ℝ) / ((Ideal.absNorm (𝔞 : Ideal (𝓞 F)) : ℝ) ^ 2 *
      (Ideal.absNorm χ.finiteConductor : ℝ) ^ 2 * ((4 : ℝ) ^ nrComplexPlaces F)⁻¹ *
      ((NumberField.discr F).natAbs : ℝ)); field_simp

/-- The unit-modulus archimedean phase `2 ^ (-2 i ∑_{w complex} v_w)` arising from the factor `2`
in `traceToEuclidean` at complex places. -/
def heckeArchPhase (χ : HeckeCharacter F) : ℂ :=
  (2 : ℂ) ^ (-2 * Complex.I *
    ∑ w : {w : InfinitePlace F // w.IsComplex}, (TauCeti.LFunctions.heckeImagExp χ w.1 : ℂ))

/-- Definitional expansion of `heckeArchPhase`. -/
theorem heckeArchPhase_def (χ : HeckeCharacter F) :
    heckeArchPhase χ = (2 : ℂ) ^ (-2 * Complex.I *
      ∑ w : {w : InfinitePlace F // w.IsComplex}, (TauCeti.LFunctions.heckeImagExp χ w.1 : ℂ)) :=
  (rfl)

@[simp] theorem norm_heckeArchPhase (χ : HeckeCharacter F) : ‖heckeArchPhase χ‖ = 1 := by
  rw [show heckeArchPhase χ = ((2 : ℝ) : ℂ) ^ (-2 * Complex.I *
      ∑ w : {w : InfinitePlace F // w.IsComplex}, (heckeImagExp χ w.1 : ℂ)) by
      rw [heckeArchPhase, Complex.ofReal_ofNat],
    Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two,
    show (-2 * Complex.I * ∑ w : {w : InfinitePlace F // w.IsComplex},
      (heckeImagExp χ w.1 : ℂ)).re = 0 by rw [← Complex.ofReal_sum]; simp [Complex.mul_re],
    Real.rpow_zero]

/-- Nonvanishing of `heckeArchPhase χ`. -/
theorem heckeArchPhase_ne_zero (χ : HeckeCharacter F) : heckeArchPhase χ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_heckeArchPhase]; exact one_ne_zero)

@[simp] theorem heckeArchPhase_one : heckeArchPhase (1 : HeckeCharacter F) = 1 := by
  simp [heckeArchPhase]

@[simp] theorem heckeArchPhase_inv (χ : HeckeCharacter F) :
    heckeArchPhase χ⁻¹ = (heckeArchPhase χ)⁻¹ := by
  rw [heckeArchPhase, heckeArchPhase, ← Complex.cpow_neg]; congr 1
  simp only [heckeImagExp_inv, Pi.neg_apply, Complex.ofReal_neg, Finset.sum_neg_distrib]; ring

/-- Product of `heckeArchPhase χ` and `heckeArchPhase χ⁻¹` is `1`. -/
theorem heckeArchPhase_mul_inv (χ : HeckeCharacter F) :
    heckeArchPhase χ * heckeArchPhase χ⁻¹ = 1 := by
  rw [heckeArchPhase_inv, mul_inv_cancel₀ (heckeArchPhase_ne_zero χ)]

@[simp] theorem conj_heckeArchPhase (χ : HeckeCharacter F) :
    starRingEnd ℂ (heckeArchPhase χ) = heckeArchPhase χ⁻¹ := by
  rw [heckeArchPhase_inv, (Complex.inv_eq_conj (norm_heckeArchPhase χ)).symm]

/-- The complex-place constant power-of-`2` shift relating `gammaFactorF χ s` and
`2 ^ (-r₂ s) * heckeGammaFactor p m v s`. -/
def heckeTwoShiftFactor (χ : HeckeCharacter F) : ℂ :=
  (2 : ℂ) ^ (-∑ w : {w : InfinitePlace F // w.IsComplex},
    (Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
      ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2))

/-- Definitional expansion of `heckeTwoShiftFactor`. -/
theorem heckeTwoShiftFactor_def (χ : HeckeCharacter F) :
    heckeTwoShiftFactor χ = (2 : ℂ) ^ (-∑ w : {w : InfinitePlace F // w.IsComplex},
      (Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
        ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2)) := (rfl)

@[simp] theorem heckeTwoShiftFactor_one : heckeTwoShiftFactor (1 : HeckeCharacter F) = 1 := by
  simp [heckeTwoShiftFactor, HeckeCharacter.infinityType_one]

/-- Nonvanishing of `heckeTwoShiftFactor χ`. -/
theorem heckeTwoShiftFactor_ne_zero (χ : HeckeCharacter F) : heckeTwoShiftFactor χ ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)

/-- Multiplying `heckeTwoShiftFactor χ` by `heckeArchPhase χ` produces `heckeTwoShiftFactor χ⁻¹`
when `heckeAvgImShift χ = 0`. -/
theorem heckeTwoShiftFactor_mul_heckeArchPhase {χ : HeckeCharacter F}
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) :
    heckeTwoShiftFactor χ * heckeArchPhase χ = heckeTwoShiftFactor χ⁻¹ := by
  rw [heckeTwoShiftFactor, heckeArchPhase, heckeTwoShiftFactor, ← Complex.cpow_add _ _ two_ne_zero]
  have hv (w : {w : InfinitePlace F // w.IsComplex}) :
      (heckeImagExp χ w.1 : ℂ) = -((χ.infinityType.complexExponent w).im / 2 : ℝ) := by
    rw [heckeImagExp_def, havg, zero_sub, heckeRawIm_def,
      dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr w.2)]; push_cast; rfl
  congr 1; simp only [hv, HeckeCharacter.infinityType_inv, mul_neg, neg_mul, neg_neg,
    Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  change -(Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
      ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2) +
      2 * Complex.I * (((χ.infinityType.complexExponent w).im / 2 : ℝ) : ℂ) =
    -(Complex.I * (((-(χ.infinityType.complexExponent w)).im : ℝ) / 2) +
      ((-(χ.infinityType.complexAngularFrequency w)).natAbs : ℂ) / 2)
  simp only [Complex.neg_im, Int.natAbs_neg]; push_cast; ring

/-- Ratio of `heckeTwoShiftFactor` under character inversion equals `heckeArchPhase χ`. -/
theorem heckeTwoShiftFactor_inv_div {χ : HeckeCharacter F}
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) :
    heckeTwoShiftFactor χ⁻¹ / heckeTwoShiftFactor χ = heckeArchPhase χ := by
  rw [← heckeTwoShiftFactor_mul_heckeArchPhase havg,
    mul_div_cancel_left₀ _ (heckeTwoShiftFactor_ne_zero χ)]

private theorem surfaceHaar_unitFundamentalDomain_toReal :
    (surfaceHaar F (Subtype.val ⁻¹' unitFundamentalDomain F)).toReal =
      (2 : ℝ) ^ nrRealPlaces F * regulator F / 2 := by
  rw [surfaceHaar_of_isUnitFundamentalDomain isUnitFundamentalDomain_unitFundamentalDomain,
    ENNReal.toReal_ofReal (by have := (regulator_pos F).le; positivity)]
  have hpow : (2 : ℝ) * (2 : ℝ) ^ (nrRealPlaces F + nrComplexPlaces F - 1) =
      (2 : ℝ) ^ nrRealPlaces F * (2 : ℝ) ^ nrComplexPlaces F := by
    rw [← pow_succ', Nat.sub_add_cancel
      (by rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]; exact Fintype.card_pos), pow_add]
  field_simp [pow_ne_zero (nrComplexPlaces F) (two_ne_zero : (2 : ℝ) ≠ 0)]
  linarith [congrArg (· * regulator F) hpow]

/-! ### 2. Harmonic ideal theta series, unit invariance, and Poisson transformation -/

/-- The weighted harmonic ideal theta series `Θ_χ(𝔞, y)` attached to a Hecke character `χ` and
a nonzero integral ideal `𝔞`. -/
def heckeIdealTheta (χ : HeckeCharacter F) (𝔞 : (Ideal (𝓞 F))⁰) (y : realSpace F) : ℂ :=
  weightedLatticeTheta (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
    (idealLattice F (FractionalIdeal.mk0 F 𝔞)) (finiteCondLatticeWeight χ 𝔞) y

/-- Definitional expansion of `heckeIdealTheta`. -/
theorem heckeIdealTheta_def (χ : HeckeCharacter F) (𝔞 : (Ideal (𝓞 F))⁰) (y : realSpace F) :
    heckeIdealTheta χ 𝔞 y =
      weightedLatticeTheta (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (idealLattice F (FractionalIdeal.mk0 F 𝔞)) (finiteCondLatticeWeight χ 𝔞) y := (rfl)

omit [NumberField F] in
private theorem harmonicPlaceDeg_neg (p : {w : InfinitePlace F // w.IsReal} → Bool)
    (m : {w : InfinitePlace F // w.IsComplex} → ℤ) (w : InfinitePlace F) :
    harmonicPlaceDeg p (-m) w = harmonicPlaceDeg p m w := by
  by_cases hw : w.IsReal
  · rw [harmonicPlaceDeg_isReal p (-m) ⟨w, hw⟩, harmonicPlaceDeg_isReal p m ⟨w, hw⟩]
  · rw [harmonicPlaceDeg_isComplex p (-m) ⟨w, not_isReal_iff_isComplex.mp hw⟩,
      harmonicPlaceDeg_isComplex p m ⟨w, not_isReal_iff_isComplex.mp hw⟩, Pi.neg_apply,
      Int.natAbs_neg]

private theorem harmonicPoly_traceToEuclidean (p : {w : InfinitePlace F // w.IsReal} → Bool)
    (m : {w : InfinitePlace F // w.IsComplex} → ℤ) (x : mixedSpace F) :
    harmonicPoly p m (traceToEuclidean F x) =
      (∏ w : InfinitePlace F, (mult w : ℂ) ^ harmonicPlaceDeg p m w) * harmonicPoly p (-m) x := by
  rw [harmonicPoly_def, harmonicPoly_def, InfinitePlace.prod_eq_prod_mul_prod,
    Finset.prod_eq_one (f := fun w : {w : InfinitePlace F // w.IsReal} ↦
      (mult w.1 : ℂ) ^ harmonicPlaceDeg p m w.1)
      (fun w _ ↦ by rw [mult_isReal w, Nat.cast_one, one_pow]), one_mul,
    Finset.prod_congr rfl fun w _ ↦ by rw [traceToEuclidean_apply_isReal], mul_left_comm,
    ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [traceToEuclidean_apply_isComplex, mult_isComplex w, harmonicPlaceDeg_isComplex,
    Pi.neg_apply, Int.natAbs_neg, Nat.cast_ofNat]
  rcases lt_trichotomy (m w) 0 with hlt | heq | hgt
  · rw [ite_eq_right (not_le.mpr hlt), ite_eq_left (by omega : 0 ≤ -(m w)), map_mul, map_ofNat,
      Complex.conj_conj, mul_pow]
  · simp [heq]
  · rw [ite_eq_left hgt.le, ite_eq_right (by omega : ¬ (0 ≤ -(m w))), mul_pow]

private theorem harmonicPoly_mul_neg (p : {w : InfinitePlace F // w.IsReal} → Bool)
    (m : {w : InfinitePlace F // w.IsComplex} → ℤ) (x : mixedSpace F) :
    harmonicPoly p m x * harmonicPoly p (-m) x =
      ∏ w : InfinitePlace F, (normAtPlace w x : ℂ) ^ (2 * harmonicPlaceDeg p m w) := by
  rw [harmonicPoly_def, harmonicPoly_def, InfinitePlace.prod_eq_prod_mul_prod, mul_mul_mul_comm,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]; congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [harmonicPlaceDeg_isReal, normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs]
    cases p w <;> simp [← sq, ← Complex.ofReal_pow, sq_abs]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [harmonicPlaceDeg_isComplex, normAtPlace_apply_of_isComplex w.2, Pi.neg_apply,
      Int.natAbs_neg, pow_mul, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj]
    rcases lt_trichotomy (m w) 0 with hlt | heq | hgt
    · rw [ite_eq_right (not_le.mpr hlt), ite_eq_left (by omega : 0 ≤ -(m w)), ← mul_pow, mul_comm]
    · simp [heq]
    · rw [ite_eq_left hgt.le, ite_eq_right (by omega : ¬ (0 ≤ -(m w))), ← mul_pow]

private theorem archGaussian_traceToEuclidean_mul (z₀ : Fˣ) (b : 𝓞 F) (y : realSpace F) :
    archGaussian y⁻¹ (traceToEuclidean F (mixedEmbedding F (algebraMap (𝓞 F) F b * (z₀ : F)))) =
      archGaussian (dualPlaceMultiplier z₀ * y⁻¹) (mixedEmbedding F (algebraMap (𝓞 F) F b)) := by
  rw [archGaussian_apply, archGaussian_apply]; congr 3
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [normAtPlace_traceToEuclidean, normAtPlace_apply, normAtPlace_apply, map_mul w, Pi.mul_apply,
    dualPlaceMultiplier_apply]; ring

private theorem archWeight_dual_traceToEuclidean (χ : HeckeCharacter F) (z₀ : Fˣ)
    {y : realSpace F} (hy : ∀ w, 0 < y w) :
    archWeight (heckeRealParity χ) (heckeComplexFreq χ) (-heckeImagExp χ) y⁻¹ *
        (∏ w : InfinitePlace F,
          (mult w : ℂ) ^ harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w) *
        harmonicPoly (heckeRealParity χ) (-heckeComplexFreq χ) (mixedEmbedding F (z₀ : F)) =
      heckeArchPhase χ * (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding F (z₀ : F)))⁻¹ *
        archWeight (heckeRealParity χ⁻¹) (heckeComplexFreq χ⁻¹) (heckeImagExp χ⁻¹)
          (dualPlaceMultiplier z₀ * y⁻¹) := by
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  set xz := mixedEmbedding F (z₀ : F)
  have hz_norm : mixedEmbedding.norm xz ≠ 0 := mixedEmbedding.norm_ne_zero_iff.mpr fun w ↦ by
    rw [normAtPlace_apply]; exact (map_ne_zero w).mpr z₀.ne_zero
  have hchar_ne : archChar p m v xz ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_archChar p m v hz_norm]; exact one_ne_zero)
  have hw_eq : archWeight (heckeRealParity χ⁻¹) (heckeComplexFreq χ⁻¹) (heckeImagExp χ⁻¹)
      (dualPlaceMultiplier z₀ * y⁻¹) =
      archWeight p m (-v) (dualPlaceMultiplier z₀) * archWeight p m (-v) y⁻¹ := by
    rw [heckeRealParity_inv, heckeComplexFreq_inv, heckeImagExp_inv,
      archWeight_mul p (-m) (-v) (dualPlaceMultiplier_pos z₀) (y₂ := y⁻¹)
        (fun w ↦ inv_pos.mpr (hy w))]
    congr 1 <;> exact (archWeight_def _ _ _ _).trans ((Finset.prod_congr rfl fun w _ ↦ by
      rw [harmonicPlaceDeg_neg]).trans (archWeight_def _ _ _ _).symm)
  have hmult_phase : (∏ w : InfinitePlace F,
      (mult w : ℂ) ^ (Complex.I * (mult w : ℂ) * (v w : ℂ))) = (heckeArchPhase χ)⁻¹ := by
    rw [InfinitePlace.prod_eq_prod_mul_prod, heckeArchPhase, ← Complex.cpow_neg,
      Finset.prod_eq_one (f := fun w : {w : InfinitePlace F // w.IsReal} ↦
        (mult w.1 : ℂ) ^ (Complex.I * (mult w.1 : ℂ) * (v w.1 : ℂ)))
        (fun w _ ↦ by rw [mult_isReal w, Nat.cast_one, Complex.one_cpow]), one_mul]
    have hcplx : ∀ S : Finset {w : InfinitePlace F // w.IsComplex},
        (∏ w ∈ S, (mult w.1 : ℂ) ^ (Complex.I * (mult w.1 : ℂ) * (v w.1 : ℂ))) =
          (2 : ℂ) ^ (2 * Complex.I * ∑ w ∈ S, (v w.1 : ℂ)) := fun S ↦ by
      induction S using Finset.induction with
      | empty => simp
      | @insert w T hw ih =>
        rw [Finset.prod_insert hw, Finset.sum_insert hw, ih, mult_isComplex w, Nat.cast_ofNat,
          ← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring
    rw [hcplx Finset.univ]; congr 1; ring
  have hchar_poly : archChar p m v xz * harmonicPoly p (-m) xz =
      ∏ w : InfinitePlace F, (normAtPlace w xz : ℂ) ^
        ((harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ)) := by
    rw [archChar_def, mul_right_comm, harmonicPoly_mul_neg, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr
      (mixedEmbedding.norm_ne_zero_iff.mp hz_norm w))]; congr 1; push_cast; ring
  have hdm_val : archWeight p m (-v) (dualPlaceMultiplier z₀) =
      (heckeArchPhase χ)⁻¹ * (∏ w : InfinitePlace F, (mult w : ℂ) ^ harmonicPlaceDeg p m w) *
        (archChar p m v xz * harmonicPoly p (-m) xz) := by
    rw [hchar_poly, ← hmult_phase, archWeight_def, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hm_pos : (0 : ℝ) < mult w := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mult_ne_zero (w := w)))
    have hz_pos : 0 < w (z₀ : F) := (apply_nonneg w _).lt_of_ne' ((map_ne_zero w).mpr z₀.ne_zero)
    rw [dualPlaceMultiplier_apply, Complex.ofReal_pow,
      TauCeti.ofReal_pow_cpow (mul_nonneg hm_pos.le hz_pos.le), Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hm_pos.le hz_pos.le,
      show normAtPlace w xz = w (z₀ : F) by rw [normAtPlace_apply],
      ← Complex.cpow_natCast (mult w : ℂ),
      ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (mult_ne_zero (w := w))),
      Pi.neg_apply, Complex.ofReal_neg]
    congr 1 <;> (congr 1; push_cast; ring)
  rw [hw_eq, hdm_val]; field_simp [heckeArchPhase_ne_zero χ, hchar_ne]

private theorem finiteCondLatticeWeight_unit_eq {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (𝔞 : (Ideal (𝓞 F))⁰) (u : (𝓞 F)ˣ)
    (x : idealLattice F (FractionalIdeal.mk0 F 𝔞)) :
    finiteCondLatticeWeight χ 𝔞 x * (archChar (heckeRealParity χ) (heckeComplexFreq χ)
          (heckeImagExp χ) (mixedEmbedding F (u : F)))⁻¹ =
      finiteCondLatticeWeight χ 𝔞 ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 F 𝔞)) x) := by
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  have hchar_u : archChar p m v (mixedEmbedding F (u : F)) ≠ 0 := norm_ne_zero_iff.mp <| by
    rw [norm_archChar p m v (by rw [mixedEmbedding.norm_unit]; exact one_ne_zero)]; norm_num
  by_cases hx0 : x = 0
  · subst hx0
    rw [show (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 F 𝔞)) 0 = 0 from
      Subtype.ext (by rw [Units.unitSMulIdealLatticeEquiv_apply]; simp)]
    by_cases h𝔣 : χ.finiteConductor = ⊤
    · let uK : Fˣ := Units.mk0 ((u : 𝓞 F) : F) (by exact_mod_cast u.ne_zero)
      have hprin : toPrincipalIdeal (𝓞 F) F uK = 1 := Units.ext <| by
        rw [Units.val_one, coe_toPrincipalIdeal]
        change FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F (u : 𝓞 F)) = 1
        rw [← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr u.isUnit,
          FractionalIdeal.coeIdeal_top]
      have hu_mem : toPrincipalIdeal (𝓞 F) F uK ∈ idealsPrimeTo (finiteConductorModulus χ) :=
        hprin.symm ▸ Subgroup.one_mem _
      have hprod : finiteCondWeightRing χ (u : 𝓞 F) *
          archChar p m v (mixedEmbedding F (uK : F)) = 1 := by
        rw [finiteCondWeightRing_apply_of_ne_zero χ u.ne_zero
            (fun w _ hm ↦ w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm u.isUnit)),
          ← prod_infiniteComponent_inv_eq_archChar hχ havg uK, ← Units.val_mul,
          ← idealCharacter_apply_toPrincipalIdeal_general χ uK hu_mem,
          show (⟨toPrincipalIdeal (𝓞 F) F uK, hu_mem⟩ :
            idealsPrimeTo (finiteConductorModulus χ)) = 1 from Subtype.ext hprin,
          map_one, Units.val_one]
      rw [finiteCondWeightRing_eq_one_of_finiteConductor_eq_top h𝔣, one_mul] at hprod
      rw [show mixedEmbedding F (u : F) = mixedEmbedding F (uK : F) from rfl, hprod, inv_one,
        mul_one]
    · obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal χ.finiteConductor h𝔣
      let w₀ : HeightOneSpectrum (𝓞 F) :=
        ⟨𝔪, h𝔪_max.isPrime, fun hb ↦ χ.finiteConductor_ne_bot (le_bot_iff.mp (hb ▸ hle))⟩
      rw [finiteCondLatticeWeight_eq χ 𝔞 0 (a := 0) (by simp),
        finiteCondWeightRing_apply_of_not_coprime χ (fun h ↦ h w₀
          ((mem_support_finiteConductorModulus_iff χ w₀).mpr (Ideal.dvd_iff_le.mpr hle))
          w₀.asIdeal.zero_mem), zero_mul]
  · have hx_norm : mixedEmbedding.norm (x : mixedSpace F) ≠ 0 := by
      obtain ⟨_, _, hbx⟩ := (mem_idealLattice F (FractionalIdeal.mk0 F 𝔞)).mp x.2
      rw [← hbx, mixedEmbedding.norm_eq_norm]
      exact Rat.cast_ne_zero.mpr (abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr fun h ↦
        hx0 (Subtype.ext (by rw [← hbx, h, map_zero]; rfl))))
    have hchar_x : archChar p m v (x : mixedSpace F) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_archChar p m v hx_norm]; exact one_ne_zero)
    have hcompat := finiteCondLatticeWeight_unit_compat hχ havg 𝔞 u x
    rw [unitSMul_smul, archChar_mul] at hcompat
    have hc_rel : finiteCondLatticeWeight χ 𝔞
          ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 F 𝔞)) x) *
          archChar p m v (mixedEmbedding F (u : F)) = finiteCondLatticeWeight χ 𝔞 x :=
      mul_right_cancel₀ hchar_x (by dsimp only [p, m, v]; linear_combination hcompat)
    rw [← hc_rel, mul_inv_cancel_right₀ hchar_u]

/-- Unit-scaling invariance of `heckeIdealTheta χ 𝔞` for normalized unitary `χ`. -/
theorem heckeIdealTheta_unitScale {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (𝔞 : (Ideal (𝓞 F))⁰) (u : (𝓞 F)ˣ)
    {y : realSpace F} (hy : ∀ w, 0 < y w) :
    heckeIdealTheta χ 𝔞 (unitScale u y) = heckeIdealTheta χ 𝔞 y := by
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  let e := u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 F 𝔞)
  rw [heckeIdealTheta, heckeIdealTheta, weightedLatticeTheta_def, weightedLatticeTheta_def,
    ← tsum_mul_left, ← tsum_mul_left]; conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  have h1 := archWeight_unitScale_mul_archGaussianHarmonic p m v u hy (x : mixedSpace F)
  have h2 := finiteCondLatticeWeight_unit_eq hχ havg 𝔞 u x
  have h3 : ((e x : idealLattice F (FractionalIdeal.mk0 F 𝔞)) : mixedSpace F) =
      u • (x : mixedSpace F) := Units.unitSMulIdealLatticeEquiv_apply u _ x
  rw [← h2, h3]; linear_combination finiteCondLatticeWeight χ 𝔞 x * h1

private def idealLatticeEquiv (𝔞 : (Ideal (𝓞 F))⁰) :
    (𝔞 : Ideal (𝓞 F)) ≃ idealLattice F (FractionalIdeal.mk0 F 𝔞) :=
  Equiv.ofBijective
    (fun b ↦ ⟨mixedEmbedding F (algebraMap (𝓞 F) F (b : 𝓞 F)),
      (mem_idealLattice F (FractionalIdeal.mk0 F 𝔞)).mpr
        ⟨algebraMap (𝓞 F) F b.1, (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨b.1, b.2, rfl⟩, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (IsFractionRing.injective (𝓞 F) F
        (mixedEmbedding_injective F (congrArg Subtype.val h))),
     fun v ↦ by
       obtain ⟨_, hz, hzv⟩ := (mem_idealLattice F (FractionalIdeal.mk0 F 𝔞)).mp v.2
       obtain ⟨b, hb, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hz
       exact ⟨⟨b, hb⟩, Subtype.ext hzv⟩⟩

private def idealCosetEquiv {𝔞 𝔣 : (Ideal (𝓞 F))⁰}
    (hcop : (𝔞 : Ideal (𝓞 F)) ⊔ (𝔣 : Ideal (𝓞 F)) = ⊤) {α : 𝓞 F}
    (hα_mem : α ∈ (𝔞 : Ideal (𝓞 F))) (hα_sub : α - 1 ∈ (𝔣 : Ideal (𝓞 F))) :
    (𝓞 F ⧸ (𝔣 : Ideal (𝓞 F))) × idealLattice F (FractionalIdeal.mk0 F (𝔞 * 𝔣)) ≃
      (𝔞 : Ideal (𝓞 F)) := by
  have hmul_inf := Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hcop)
  have hα_mk : Ideal.Quotient.mk (𝔣 : Ideal (𝓞 F)) α = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hα_sub
  refine Equiv.ofBijective
    (fun p ↦ ⟨α * p.1.out + idealLatticePreimage (𝔞 * 𝔣) p.2,
      (𝔞 : Ideal (𝓞 F)).add_mem ((𝔞 : Ideal (𝓞 F)).mul_mem_right _ hα_mem)
        (Ideal.mul_le_left (idealLatticePreimage_spec (𝔞 * 𝔣) p.2).1)⟩) ⟨?_, ?_⟩
  · rintro ⟨q₁, v₁⟩ ⟨q₂, v₂⟩ heq; have hval := congrArg Subtype.val heq
    have hq : q₁ = q₂ := by
      have hv (v : idealLattice F (FractionalIdeal.mk0 F (𝔞 * 𝔣))) :
          Ideal.Quotient.mk (𝔣 : Ideal (𝓞 F)) (idealLatticePreimage (𝔞 * 𝔣) v) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le_right (idealLatticePreimage_spec _ v).1)
      simpa only [map_add, map_mul, hα_mk, one_mul, hv, add_zero, Ideal.Quotient.mk_out] using
        congrArg (Ideal.Quotient.mk (𝔣 : Ideal (𝓞 F))) hval
    subst hq; refine Prod.ext rfl (Subtype.ext ?_)
    rw [← (idealLatticePreimage_spec (𝔞 * 𝔣) v₁).2, ← (idealLatticePreimage_spec (𝔞 * 𝔣) v₂).2,
      add_left_cancel hval]
  · intro a; let q : 𝓞 F ⧸ (𝔣 : Ideal (𝓞 F)) := Ideal.Quotient.mk _ (a : 𝓞 F)
    have hdiff_af : (a : 𝓞 F) - α * q.out ∈ ((𝔞 * 𝔣 : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F)) := by
      rw [Submonoid.coe_mul, hmul_inf]
      exact ⟨(𝔞 : Ideal (𝓞 F)).sub_mem a.2 ((𝔞 : Ideal (𝓞 F)).mul_mem_right _ hα_mem),
        Ideal.Quotient.eq_zero_iff_mem.mp (by
          rw [map_sub, map_mul, hα_mk, one_mul, Ideal.Quotient.mk_out, sub_self])⟩
    let v := idealLatticeEquiv (𝔞 * 𝔣) ⟨(a : 𝓞 F) - α * q.out, hdiff_af⟩
    refine ⟨(q, v), Subtype.ext ?_⟩
    change α * q.out + idealLatticePreimage (𝔞 * 𝔣) v = (a : 𝓞 F)
    rw [idealLatticePreimage_eq_of_eq (𝔞 * 𝔣) v rfl, add_sub_cancel]

private theorem dual_ideal_eq_and_param {χ : HeckeCharacter F} {𝔞 𝔞' : (Ideal (𝓞 F))⁰} (z₀ : Fˣ)
    (hz₀ : FractionalIdeal.spanSingleton (𝓞 F)⁰ (z₀ : F) *
        ((𝔞 : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) *
        ((𝔞' : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) *
        (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F) *
        (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) = 1)
    {x : realSpace F} {u : ℝ} (hu : 0 < u) :
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ (z₀ : F) *
        ((𝔞' : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.dual ℤ ℚ ((FractionalIdeal.mk0 F (𝔞 * condIdeal0 χ) :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) ∧
    dualPlaceMultiplier z₀ * (surfaceScale x (heckeScaleConst χ 𝔞 * u⁻¹))⁻¹ =
      surfaceScale (surfacePart (dualPlaceMultiplier z₀) * x⁻¹) (heckeScaleConst χ⁻¹ 𝔞' * u) := by
  let FI := FractionalIdeal (𝓞 F)⁰ F; let sp : F →*₀ FI := FractionalIdeal.spanSingleton _
  let I_𝔞f := FractionalIdeal.mk0 F (𝔞 * condIdeal0 χ); constructor
  · rw [FractionalIdeal.dual_eq_mul_inv ℤ ℚ]
    have hD_inv : FractionalIdeal.dual ℤ ℚ (1 : FI) * (differentIdeal ℤ (𝓞 F) : FI) = 1 := by
      rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F),
        mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)]
    have hI_val : (I_𝔞f : FI) = ((𝔞 : Ideal (𝓞 F)) : FI) * (χ.finiteConductor : FI) := by
      simp [I_𝔞f]
    refine mul_right_cancel₀ I_𝔞f.ne_zero (mul_right_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr
      (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))) ?_)
    calc _ = sp (z₀ : F) * ((𝔞 : Ideal (𝓞 F)) : FI) * ((𝔞' : Ideal (𝓞 F)) : FI) *
            (χ.finiteConductor : FI) * (differentIdeal ℤ (𝓞 F) : FI) := by rw [hI_val]; ring
      _ = 1 := hz₀
      _ = (FractionalIdeal.dual ℤ ℚ (1 : FI) * (differentIdeal ℤ (𝓞 F) : FI)) *
            ((I_𝔞f : FI)⁻¹ * (I_𝔞f : FI)) := by rw [hD_inv, inv_mul_cancel₀ I_𝔞f.ne_zero, mul_one]
      _ = _ := by ring
  · have hc_pos := heckeScaleConst_pos χ 𝔞
    have hnorm_z₀ : |(Algebra.norm ℚ (z₀ : F) : ℝ)| = ((Ideal.absNorm (𝔞 : Ideal (𝓞 F)) : ℝ) *
        Ideal.absNorm (𝔞' : Ideal (𝓞 F)) * Ideal.absNorm χ.finiteConductor *
        (NumberField.discr F).natAbs)⁻¹ := by
      have h1 := congrArg (fun I : FI ↦ (FractionalIdeal.absNorm I : ℝ)) hz₀
      simp only [map_mul, FractionalIdeal.absNorm_one, FractionalIdeal.coeIdeal_absNorm,
        NumberField.absNorm_differentIdeal F (𝓞 F), Rat.cast_mul, Rat.cast_one, Rat.cast_natCast,
        FractionalIdeal.absNorm_span_singleton, Rat.cast_abs] at h1
      exact eq_inv_of_mul_eq_one_left (by linear_combination h1)
    have hnorm_prod : archNorm (dualPlaceMultiplier z₀) * (heckeScaleConst χ 𝔞)⁻¹ =
        heckeScaleConst χ⁻¹ 𝔞' := by
      rw [archNorm_dualPlaceMultiplier, hnorm_z₀, heckeScaleConst_inv, heckeScaleConst,
        heckeScaleConst, show (16 : ℝ) ^ nrComplexPlaces F =
          (4 : ℝ) ^ nrComplexPlaces F * (4 : ℝ) ^ nrComplexPlaces F by rw [← mul_pow]; norm_num]
      have : ((NumberField.discr F).natAbs : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F))
      have : (Ideal.absNorm χ.finiteConductor : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr χ.finiteConductor_ne_bot)
      have : (Ideal.absNorm (𝔞 : Ideal (𝓞 F)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero 𝔞))
      have : (Ideal.absNorm (𝔞' : Ideal (𝓞 F)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero 𝔞'))
      field_simp
    conv_lhs => rw [← surfaceScale_surfacePart (dualPlaceMultiplier_pos z₀),
      show (surfaceScale x (heckeScaleConst χ 𝔞 * u⁻¹))⁻¹ =
          surfaceScale x⁻¹ ((heckeScaleConst χ 𝔞)⁻¹ * u) by
        ext w; simp only [Pi.inv_apply, surfaceScale_apply, mul_inv]
        rw [← Real.inv_rpow (mul_nonneg hc_pos.le (inv_nonneg.mpr hu.le)), mul_inv, inv_inv]]
    ext w; simp only [Pi.mul_apply, surfaceScale_apply]
    rw [← hnorm_prod, mul_assoc (archNorm (dualPlaceMultiplier z₀)),
      Real.mul_rpow (archNorm_pos (dualPlaceMultiplier_pos z₀)).le
        (mul_nonneg (inv_nonneg.mpr hc_pos.le) hu.le)]; ring

private theorem heckeIdealTheta_poisson_split {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    {𝔞 : (Ideal (𝓞 F))⁰} (h𝔞 : (finiteConductorModulus χ).IsCoprimeTo (𝔞 : Ideal (𝓞 F)))
    {α : 𝓞 F} (hα_mem : α ∈ (𝔞 : Ideal (𝓞 F))) (hα_sub : α - 1 ∈ χ.finiteConductor)
    {y : realSpace F} (hy_pos : ∀ w, 0 < y w) [Fintype (𝓞 F ⧸ χ.finiteConductor)] :
    let L := idealLattice F (FractionalIdeal.mk0 F (𝔞 * condIdeal0 χ))
    heckeIdealTheta χ 𝔞 y = (ZLattice.covolume L : ℂ)⁻¹ *
        (-Complex.I) ^ harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) *
        (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
        archWeight (heckeRealParity χ) (heckeComplexFreq χ) (-heckeImagExp χ) y⁻¹ *
        ∑' ξ : mixedDual F L, (∑ q : 𝓞 F ⧸ χ.finiteConductor, heckeFiniteMulChar χ q *
            Complex.exp (2 * Real.pi * Complex.I * (mixedInner F
              (mixedEmbedding F (algebraMap (𝓞 F) F (α * q.out))) (ξ : mixedSpace F) : ℂ))) *
          archGaussianHarmonic (heckeRealParity χ) (heckeComplexFreq χ) y⁻¹ (ξ : mixedSpace F) := by
  intro L; set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  let shift (q : 𝓞 F ⧸ χ.finiteConductor) := mixedEmbedding F (algebraMap (𝓞 F) F (α * q.out))
  let ph (q : 𝓞 F ⧸ χ.finiteConductor) (ξ : mixedSpace F) :=
    Complex.exp (2 * Real.pi * Complex.I * (mixedInner F (shift q) ξ : ℂ))
  let eCoset : (𝓞 F ⧸ χ.finiteConductor) × L ≃ idealLattice F (FractionalIdeal.mk0 F 𝔞) :=
    (idealCosetEquiv (𝔞 := 𝔞) (𝔣 := condIdeal0 χ)
      (Modulus.isCoprimeTo_iff_sup_eq_top.mp h𝔞).2 hα_mem hα_sub).trans (idealLatticeEquiv 𝔞)
  have he_emb (q : 𝓞 F ⧸ χ.finiteConductor) (ℓ : L) :
      ((eCoset (q, ℓ) : idealLattice F (FractionalIdeal.mk0 F 𝔞)) : mixedSpace F) =
        shift q + (ℓ : mixedSpace F) := by
    change mixedEmbedding F (algebraMap (𝓞 F) F (α * q.out +
      idealLatticePreimage (𝔞 * condIdeal0 χ) ℓ)) = _
    rw [map_add, map_add, (idealLatticePreimage_spec (𝔞 * condIdeal0 χ) ℓ).2]
  have he_wt (q : 𝓞 F ⧸ χ.finiteConductor) (ℓ : L) :
      finiteCondLatticeWeight χ 𝔞 (eCoset (q, ℓ)) = heckeFiniteMulChar χ q := by
    rw [finiteCondLatticeWeight_eq χ 𝔞 (eCoset (q, ℓ))
      (a := α * q.out + idealLatticePreimage (𝔞 * condIdeal0 χ) ℓ) rfl]
    conv_rhs => rw [← Ideal.Quotient.mk_out q, heckeFiniteMulChar_mk]
    refine finiteCondWeightRing_eq_of_sub_mem χ ?_
    rw [show α * q.out + idealLatticePreimage (𝔞 * condIdeal0 χ) ℓ - q.out =
      (α - 1) * q.out + idealLatticePreimage (𝔞 * condIdeal0 χ) ℓ by ring]
    exact χ.finiteConductor.add_mem (χ.finiteConductor.mul_mem_right _ hα_sub)
      (Ideal.mul_le_right (idealLatticePreimage_spec (𝔞 * condIdeal0 χ) ℓ).1)
  have hW : archWeight p m v y ≠ 0 := (archWeight_def p m v y).symm ▸
    Finset.prod_ne_zero_iff.mpr fun w _ ↦
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (hy_pos w).ne'))
  have hsum_QL : Summable fun c : (𝓞 F ⧸ χ.finiteConductor) × L ↦
      finiteCondLatticeWeight χ 𝔞 (eCoset c) *
        archGaussianHarmonic p m y ((eCoset c : idealLattice F _).1) := by
    exact eCoset.summable_iff.mpr (((summable_weighted_archGaussianHarmonic p m v _
      (norm_finiteCondLatticeWeight_le_one hχ 𝔞) hy_pos).mul_left (archWeight p m v y)⁻¹).congr
      fun _ ↦ by rw [← mul_assoc, mul_comm _ (finiteCondLatticeWeight _ _ _), mul_assoc,
        inv_mul_cancel_left₀ hW])
  set C₀ : ℂ := (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
    (∏ w : InfinitePlace F, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
    (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))
  have hpois (q : 𝓞 F ⧸ χ.finiteConductor) :
      (∑' ℓ : L, archGaussianHarmonic p m y (shift q + (ℓ : mixedSpace F))) =
        C₀ * ∑' ξ : mixedDual F L, ph q (ξ : mixedSpace F) *
          archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace F) := by
    have h1 := tsum_eq_tsum_mixedDual_mixedFourier F L (archGaussianHarmonicSchwartz p m y hy_pos)
      (shift q)
    simp only [archGaussianHarmonicSchwartz_apply] at h1
    rw [h1, show ⇑(archGaussianHarmonicSchwartz p m y hy_pos) = archGaussianHarmonic p m y from
      funext fun z ↦ archGaussianHarmonicSchwartz_apply p m y hy_pos z, ← tsum_mul_left,
      ← tsum_mul_left]
    exact tsum_congr fun ξ ↦ by
      rw [mixedFourier_archGaussianHarmonic p m y hy_pos]; dsimp only [C₀, ph]; ring
  have hsum_dual (q : 𝓞 F ⧸ χ.finiteConductor) :
      Summable fun ξ : mixedDual F L ↦ heckeFiniteMulChar χ q *
        (ph q (ξ : mixedSpace F) * archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace F)) :=
    Summable.of_norm_bounded ((summable_archGaussianHarmonic p m (mixedDual F L) (y := y⁻¹)
      (fun w ↦ inv_pos.mpr (hy_pos w))).norm.mul_left ‖heckeFiniteMulChar χ q‖) fun ξ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_exp,
        show (2 * Real.pi * Complex.I * (mixedInner F (shift q) (ξ : mixedSpace F) : ℂ)).re = 0 by
          simp [Complex.mul_re], Real.exp_zero, one_mul]
  rw [heckeIdealTheta, weightedLatticeTheta_def, ← eCoset.tsum_eq]
  change archWeight p m v y * (∑' c : (𝓞 F ⧸ χ.finiteConductor) × L,
      finiteCondLatticeWeight χ 𝔞 (eCoset c) *
        archGaussianHarmonic p m y ((eCoset c : idealLattice F _).1)) = _
  rw [Summable.tsum_prod' hsum_QL (fun q ↦ hsum_QL.comp_injective fun _ _ h ↦ by simpa using h),
    tsum_fintype]
  have h1 (q : 𝓞 F ⧸ χ.finiteConductor) : (∑' ℓ : L, finiteCondLatticeWeight χ 𝔞 (eCoset (q, ℓ)) *
        archGaussianHarmonic p m y ((eCoset (q, ℓ) : idealLattice F _).1)) =
      C₀ * ∑' ξ : mixedDual F L, heckeFiniteMulChar χ q *
        (ph q (ξ : mixedSpace F) * archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace F)) := by
    simp_rw [he_wt, he_emb]; rw [tsum_mul_left, hpois q, tsum_mul_left]; ring
  simp_rw [h1, ← Finset.mul_sum, ← Summable.tsum_finsetSum (fun q _ ↦ hsum_dual q)]
  rw [show (∑' ξ : mixedDual F L, ∑ q : 𝓞 F ⧸ χ.finiteConductor, heckeFiniteMulChar χ q *
        (ph q (ξ : mixedSpace F) * archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace F))) =
      ∑' ξ : mixedDual F L, (∑ q : 𝓞 F ⧸ χ.finiteConductor, heckeFiniteMulChar χ q *
        ph q (ξ : mixedSpace F)) * archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace F) from
      tsum_congr fun _ ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    ← archWeight_mul_inv_pow p m v hy_pos]
  dsimp only [C₀, ph, shift]; ring

/-- **Hecke Poisson transformation law for general unitary Hecke characters**: for normalized
unitary `χ` (`χ.shift = 0`, `heckeAvgImShift χ = 0`), prime-to ideals `𝔞, 𝔞'`, and `z₀ ∈ Fˣ` with
`(z₀) * 𝔞 * 𝔞' * 𝔣 * 𝔇 = 1`,
`χ(𝔞)⁻¹ Θ_χ(𝔞, surfaceScale x (c_𝔞 u⁻¹)) = √u * (W(χ) * heckeArchPhase χ) * χ⁻¹(𝔞')⁻¹ *
Θ_{χ⁻¹}(𝔞', surfaceScale (surfacePart (dualPlaceMultiplier z₀) * x⁻¹) (c_{𝔞'} u))`. -/
theorem heckeIdealTheta_inv {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) {𝔞 𝔞' : (Ideal (𝓞 F))⁰}
    (h𝔞 : (finiteConductorModulus χ).IsCoprimeTo (𝔞 : Ideal (𝓞 F)))
    (h𝔞' : (finiteConductorModulus χ).IsCoprimeTo (𝔞' : Ideal (𝓞 F))) (z₀ : Fˣ)
    (hz₀ : FractionalIdeal.spanSingleton (𝓞 F)⁰ (z₀ : F) *
        ((𝔞 : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) *
        ((𝔞' : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) *
        (χ.finiteConductor : FractionalIdeal (𝓞 F)⁰ F) *
        (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) = 1)
    {x : realSpace F} (hx : x ∈ normOneSurface F) {u : ℝ} (hu : 0 < u) :
    (heckeMultiplicativeWeight χ (𝔞 : Ideal (𝓞 F)))⁻¹ *
        heckeIdealTheta χ 𝔞 (surfaceScale x (heckeScaleConst χ 𝔞 * u⁻¹)) =
      (Real.sqrt u : ℂ) * (heckeRootNumber χ * heckeArchPhase χ) *
        (heckeMultiplicativeWeight χ⁻¹ (𝔞' : Ideal (𝓞 F)))⁻¹ *
        heckeIdealTheta χ⁻¹ 𝔞' (surfaceScale (surfacePart (dualPlaceMultiplier z₀) * x⁻¹)
          (heckeScaleConst χ⁻¹ 𝔞' * u)) := by
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  let 𝔣 := χ.finiteConductor; let FI := FractionalIdeal (𝓞 F)⁰ F
  let sp : F →*₀ FI := FractionalIdeal.spanSingleton (𝓞 F)⁰
  have h𝔞_sup := Modulus.isCoprimeTo_iff_sup_eq_top.mp h𝔞
  have h𝔞'_sup := Modulus.isCoprimeTo_iff_sup_eq_top.mp h𝔞'
  obtain ⟨α, hα_ne, hα_mem, hα_sub⟩ := exists_ne_zero_mem_and_sub_one_mem h𝔞_sup.1 h𝔞_sup.2
  let _ : Finite (𝓞 F ⧸ 𝔣) := Ring.HasFiniteQuotients.finiteQuotient χ.finiteConductor_ne_bot
  let _ : Fintype (𝓞 F ⧸ 𝔣) := Fintype.ofFinite _
  let L := idealLattice F (FractionalIdeal.mk0 F (𝔞 * condIdeal0 χ))
  let y := surfaceScale x (heckeScaleConst χ 𝔞 * u⁻¹); have hc_pos := heckeScaleConst_pos χ 𝔞
  have hy_pos : ∀ w, 0 < y w :=
    surfaceScale_pos (mem_normOneSurface.mp hx).1 (mul_pos hc_pos (inv_pos.mpr hu))
  have hy_norm : archNorm y = heckeScaleConst χ 𝔞 * u⁻¹ := by
    dsimp only [y]; rw [archNorm_surfaceScale x (mul_pos hc_pos (inv_pos.mpr hu)).le,
      (mem_normOneSurface.mp hx).2, one_mul]
  obtain ⟨hJ_dual_eq, hparam⟩ := dual_ideal_eq_and_param (χ := χ) z₀ hz₀ (x := x) hu
  let J_dual : (FI)ˣ := Units.mk0 (sp (z₀ : F) * ((𝔞' : Ideal (𝓞 F)) : FI))
    (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr z₀.ne_zero)
      (FractionalIdeal.coeIdeal_ne_zero.mpr h𝔞'_sup.1))
  have hJ_dual : (J_dual : FI) = FractionalIdeal.dual ℤ ℚ
      ((FractionalIdeal.mk0 F (𝔞 * condIdeal0 χ) : (FI)ˣ) : FI) := hJ_dual_eq
  have hmem_Jdual (b : (𝔞' : Ideal (𝓞 F))) :
      algebraMap (𝓞 F) F (b : 𝓞 F) * (z₀ : F) ∈ (J_dual : FI) := by
    change _ ∈ sp (z₀ : F) * ((𝔞' : Ideal (𝓞 F)) : FI)
    rw [mul_comm (algebraMap (𝓞 F) F (b : 𝓞 F))]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
      ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨b.1, b.2, rfl⟩)
  let eDual : (𝔞' : Ideal (𝓞 F)) ≃ mixedDual F L :=
    Equiv.ofBijective
      (fun b ↦ ⟨traceToEuclidean F (mixedEmbedding F (algebraMap (𝓞 F) F (b : 𝓞 F) * (z₀ : F))), by
        rw [mixedDual_idealLattice hJ_dual, Submodule.mem_map]
        exact ⟨_, (mem_idealLattice F J_dual).mpr ⟨_, hmem_Jdual b, rfl⟩, rfl⟩⟩)
      ⟨fun _ _ h ↦ Subtype.ext (IsFractionRing.injective (𝓞 F) F (mul_right_cancel₀ z₀.ne_zero
          (mixedEmbedding_injective F ((traceToEuclidean F).injective (congrArg Subtype.val h))))),
      fun ⟨ξv, hξ⟩ ↦ by
        rw [mixedDual_idealLattice hJ_dual, Submodule.mem_map] at hξ
        obtain ⟨_, hw, hw_eq⟩ := hξ; obtain ⟨x₀, hx₀, rfl⟩ := (mem_idealLattice F J_dual).mp hw
        have hx₀' : x₀ * (z₀ : F)⁻¹ ∈ ((𝔞' : Ideal (𝓞 F)) : FI) := by
          rw [← FractionalIdeal.spanSingleton_le_iff_mem, map_mul sp]
          have hinv : sp (z₀ : F) * sp (z₀ : F)⁻¹ = 1 := by
            rw [← map_mul sp, mul_inv_cancel₀ z₀.ne_zero, map_one]
          exact (mul_le_mul_left (FractionalIdeal.spanSingleton_le_iff_mem.mpr hx₀) _).trans_eq <|
            by change sp (z₀ : F) * ((𝔞' : Ideal (𝓞 F)) : FI) * sp (z₀ : F)⁻¹ = _
               rw [mul_right_comm, hinv, one_mul]
        obtain ⟨b, hb, hbx⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hx₀'
        exact ⟨⟨b, hb⟩, Subtype.ext <| by
          change traceToEuclidean F (mixedEmbedding F (algebraMap (𝓞 F) F b * (z₀ : F))) = ξv
          rw [hbx, inv_mul_cancel_right₀ z₀.ne_zero]; exact hw_eq⟩⟩
  have hcovol : (ZLattice.covolume L : ℂ)⁻¹ * (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) =
      (Real.sqrt u : ℂ) / (Real.sqrt (Ideal.absNorm 𝔣 : ℝ) : ℂ) := by
    have hcov_pos := ZLattice.covolume_pos L volume
    have hf_pos : (0 : ℝ) < Ideal.absNorm 𝔣 := Nat.cast_pos.mpr
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr χ.finiteConductor_ne_bot))
    have hpos : 0 < archNorm y := hy_norm ▸ mul_pos hc_pos (inv_pos.mpr hu)
    rw [show (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) = ((archNorm y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) by
        rw [Complex.ofReal_cpow hpos.le]; congr 1; push_cast; rfl,
      show (archNorm y) ^ (-(1 / 2 : ℝ)) =
          ZLattice.covolume L * Real.sqrt u / Real.sqrt (Ideal.absNorm 𝔣 : ℝ) by
        rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, hy_norm,
          heckeScaleConst_eq_absNorm_div_covolume_sq χ 𝔞,
          Real.sqrt_mul (div_nonneg hf_pos.le (sq_nonneg _)), Real.sqrt_div hf_pos.le,
          Real.sqrt_sq hcov_pos.le, Real.sqrt_inv]; field_simp]
    push_cast; field_simp [hcov_pos.ne']
  let ab (b : (𝔞' : Ideal (𝓞 F))) : F :=
    algebraMap (𝓞 F) F α * (algebraMap (𝓞 F) F (b : 𝓞 F) * (z₀ : F))
  have habz_mem (b : (𝔞' : Ideal (𝓞 F))) : ab b ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FI) := by
    have h1 := hmem_Jdual b
    rw [hJ_dual, FractionalIdeal.dual_eq_mul_inv ℤ ℚ, FractionalIdeal.coe_mk0, Submonoid.coe_mul,
      FractionalIdeal.coeIdeal_mul, mul_inv] at h1
    rw [FractionalIdeal.dual_eq_mul_inv ℤ ℚ]
    have hmul := FractionalIdeal.mul_mem_mul
      ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨α, hα_mem, rfl⟩) h1
    rwa [show ((𝔞 : Ideal (𝓞 F)) : FI) * (FractionalIdeal.dual ℤ ℚ 1 *
          (((𝔞 : Ideal (𝓞 F)) : FI)⁻¹ * (𝔣 : FI)⁻¹)) = FractionalIdeal.dual ℤ ℚ 1 * (𝔣 : FI)⁻¹ by
      rw [mul_left_comm (FractionalIdeal.dual ℤ ℚ 1), mul_left_comm ((𝔞 : Ideal (𝓞 F)) : FI),
        inv_mul_cancel_left₀ (FractionalIdeal.coeIdeal_ne_zero.mpr h𝔞_sup.1)]] at hmul
  let eM' := idealLatticeEquiv 𝔞'
  change (heckeMultiplicativeWeight χ (𝔞 : Ideal (𝓞 F)))⁻¹ * heckeIdealTheta χ 𝔞 y = _
  rw [heckeIdealTheta_poisson_split hχ h𝔞 hα_mem hα_sub hy_pos, heckeIdealTheta,
    weightedLatticeTheta_def, ← hparam, ← eDual.tsum_eq, ← eM'.tsum_eq, ← tsum_mul_left,
    ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  have hgs_eq : (∑ q : 𝓞 F ⧸ 𝔣, heckeFiniteMulChar χ q * Complex.exp (2 * Real.pi * Complex.I *
      (mixedInner F (mixedEmbedding F (algebraMap (𝓞 F) F (α * q.out)))
        (eDual b : mixedSpace F) : ℂ))) = heckeGaussSum χ (ab b) (habz_mem b) := by
    rw [heckeGaussSum_eq_gaussSum, gaussSum]; refine Finset.sum_congr rfl fun q _ ↦ ?_; congr 1
    change Complex.exp (2 * Real.pi * Complex.I * (mixedInner F
      (mixedEmbedding F (algebraMap (𝓞 F) F (α * q.out)))
      (traceToEuclidean F (mixedEmbedding F (algebraMap (𝓞 F) F (b : 𝓞 F) * (z₀ : F)))) : ℂ)) = _
    rw [mixedInner_mixedEmbedding_traceToEuclidean, map_mul (algebraMap (𝓞 F) F),
      show algebraMap (𝓞 F) F α * algebraMap (𝓞 F) F q.out *
          (algebraMap (𝓞 F) F (b : 𝓞 F) * (z₀ : F)) = algebraMap (𝓞 F) F q.out * ab b by
        dsimp only [ab]; ring]
    conv_rhs => rw [← Ideal.Quotient.mk_out q, traceAddChar_mk]
    simp only [Complex.ofReal_ratCast]
  have hpoly : harmonicPoly p m (eDual b : mixedSpace F) =
      (∏ w : InfinitePlace F, (mult w : ℂ) ^ harmonicPlaceDeg p m w) *
      harmonicPoly p (-m) (mixedEmbedding F (z₀ : F)) *
      harmonicPoly (heckeRealParity χ⁻¹) (heckeComplexFreq χ⁻¹) (eM' b : mixedSpace F) := by
    change harmonicPoly p m
      (traceToEuclidean F (mixedEmbedding F (algebraMap (𝓞 F) F b.1 * z₀.1))) = _
    rw [harmonicPoly_traceToEuclidean, map_mul, harmonicPoly_mul, heckeRealParity_inv,
      heckeComplexFreq_inv]
    change _ * (harmonicPoly _ _ (eM' b : mixedSpace F) * _) = _; ring
  have hgauss : archGaussian y⁻¹ (eDual b : mixedSpace F) =
      archGaussian (dualPlaceMultiplier z₀ * y⁻¹) (eM' b : mixedSpace F) :=
    archGaussian_traceToEuclidean_mul z₀ b.1 y
  have hfw : finiteCondLatticeWeight χ⁻¹ 𝔞' (eM' b) = finiteCondWeightRing χ⁻¹ b.1 :=
    finiteCondLatticeWeight_eq χ⁻¹ 𝔞' (eM' b) rfl
  rw [archGaussianHarmonic_apply, archGaussianHarmonic_apply, hgs_eq, hpoly, hgauss, hfw]
  have hgauss_id := dual_heckeGaussSum_identity hχ havg
    ⟨(𝔞 : Ideal (𝓞 F)), Modulus.mem_integralIdealsPrimeTo.mpr h𝔞⟩
    ⟨(𝔞' : Ideal (𝓞 F)), Modulus.mem_integralIdealsPrimeTo.mpr h𝔞'⟩
    z₀ hz₀ hα_ne hα_mem hα_sub b.2 (habz_mem b)
  set G := heckeGaussSum χ (ab b) (habz_mem b)
  set H := harmonicPoly (heckeRealParity χ⁻¹) (heckeComplexFreq χ⁻¹) (eM' b : mixedSpace F) *
    archGaussian (dualPlaceMultiplier z₀ * y⁻¹) (eM' b : mixedSpace F)
  calc _ = ((ZLattice.covolume L : ℂ)⁻¹ * (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))) *
            (heckeMultiplicativeWeight χ (𝔞 : Ideal (𝓞 F)))⁻¹ * (-Complex.I) ^ harmonicDeg p m *
            G * (archWeight p m (-v) y⁻¹ *
              (∏ w : InfinitePlace F, (mult w : ℂ) ^ harmonicPlaceDeg p m w) *
              harmonicPoly p (-m) (mixedEmbedding F (z₀ : F))) * H := by dsimp only [H]; ring
    _ = _ := by
          rw [hcovol, archWeight_dual_traceToEuclidean χ z₀ hy_pos]
          linear_combination (Real.sqrt u : ℂ) * heckeArchPhase χ *
            archWeight (heckeRealParity χ⁻¹) (heckeComplexFreq χ⁻¹) (heckeImagExp χ⁻¹)
              (dualPlaceMultiplier z₀ * y⁻¹) * H * hgauss_id

/-! ### 3. Summed Hecke Mellin kernel, modular inversion, and constant term -/

private theorem exists_ideal_coprime_classGroup (𝔣 : Ideal (𝓞 F)) (h𝔣 : 𝔣 ≠ ⊥)
    (c : ClassGroup (𝓞 F)) :
    ∃ J : (Ideal (𝓞 F))⁰, (J : Ideal (𝓞 F)) ⊔ 𝔣 = ⊤ ∧ ClassGroup.mk0 J = c⁻¹ := by
  let 𝔪 : Modulus F := ⟨𝔣, h𝔣, ∅⟩
  obtain ⟨r, hr⟩ := rayClassToClassGroup_surjective 𝔪 c⁻¹
  obtain ⟨J, rfl⟩ := idealClass_surjective 𝔪 r
  have hsup := Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp J.2)
  refine ⟨⟨J.1, mem_nonZeroDivisors_of_ne_zero hsup.1⟩, hsup.2, ?_⟩
  rw [← hr, idealClass_apply, rayClassToClassGroup_rayClassMk, ← ClassGroup.mk_mk0 (K := F)]
  congr 1; exact Units.ext (NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support J).symm

/-- Canonical integral ideal representative coprime to `𝔣` representing the inverse ideal class
`c⁻¹` (depending only on the ideal `𝔣`, hence identical for `χ` and `χ⁻¹`). -/
def heckeClassRep (𝔣 : Ideal (𝓞 F)) (c : ClassGroup (𝓞 F)) : (Ideal (𝓞 F))⁰ :=
  if h𝔣 : 𝔣 ≠ ⊥ then (exists_ideal_coprime_classGroup 𝔣 h𝔣 c).choose else 1

/-- For any nonzero ideal `𝔣`, `heckeClassRep 𝔣 c` is coprime to `𝔣`. -/
theorem heckeClassRep_sup_eq_top {𝔣 : Ideal (𝓞 F)} (h𝔣 : 𝔣 ≠ ⊥) (c : ClassGroup (𝓞 F)) :
    (heckeClassRep 𝔣 c : Ideal (𝓞 F)) ⊔ 𝔣 = ⊤ := by
  rw [heckeClassRep, dite_eq_left h𝔣]
  exact (exists_ideal_coprime_classGroup 𝔣 h𝔣 c).choose_spec.1

/-- For any nonzero ideal `𝔣`, the ideal class of `heckeClassRep 𝔣 c` is `c⁻¹`. -/
theorem heckeClassRep_class_of_ne_bot {𝔣 : Ideal (𝓞 F)} (h𝔣 : 𝔣 ≠ ⊥) (c : ClassGroup (𝓞 F)) :
    ClassGroup.mk0 (heckeClassRep 𝔣 c) = c⁻¹ := by
  rw [heckeClassRep, dite_eq_left h𝔣]
  exact (exists_ideal_coprime_classGroup 𝔣 h𝔣 c).choose_spec.2

/-- At the zero ideal `⊥`, `heckeClassRep ⊥ c = 1`. -/
@[simp] theorem heckeClassRep_bot (c : ClassGroup (𝓞 F)) :
    heckeClassRep (⊥ : Ideal (𝓞 F)) c = 1 := by
  simp [heckeClassRep]

/-- `heckeClassRep χ.finiteConductor c` is coprime to `finiteConductorModulus χ`. -/
theorem heckeClassRep_isCoprimeTo (χ : HeckeCharacter F) (c : ClassGroup (𝓞 F)) :
    (finiteConductorModulus χ).IsCoprimeTo (heckeClassRep χ.finiteConductor c : Ideal (𝓞 F)) := by
  rw [heckeClassRep, dite_eq_left χ.finiteConductor_ne_bot]
  exact Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨nonZeroDivisors.coe_ne_zero _,
    (exists_ideal_coprime_classGroup χ.finiteConductor χ.finiteConductor_ne_bot c).choose_spec.1⟩

/-- The ideal class of `heckeClassRep χ.finiteConductor c` is `c⁻¹`. -/
theorem heckeClassRep_class (χ : HeckeCharacter F) (c : ClassGroup (𝓞 F)) :
    ClassGroup.mk0 (heckeClassRep χ.finiteConductor c) = c⁻¹ := by
  rw [heckeClassRep, dite_eq_left χ.finiteConductor_ne_bot]
  exact (exists_ideal_coprime_classGroup χ.finiteConductor χ.finiteConductor_ne_bot c).choose_spec.2

/-- `heckeClassRep` is invariant under character inversion. -/
theorem heckeClassRep_inv (χ : HeckeCharacter F) (c : ClassGroup (𝓞 F)) :
    heckeClassRep χ⁻¹.finiteConductor c = heckeClassRep χ.finiteConductor c := by
  rw [HeckeCharacter.finiteConductor_inv]

private abbrev heckeUnscaledDiff (χ : HeckeCharacter F) (c : ClassGroup (𝓞 F)) (u : ℝ) : ℂ :=
  let J := heckeClassRep χ.finiteConductor c
  weightedMellinKernel (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
      (unitFundamentalDomain F) (idealLattice F (FractionalIdeal.mk0 F J))
      (finiteCondLatticeWeight χ J) u -
    weightedMellinConst (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
      (unitFundamentalDomain F) (idealLattice F (FractionalIdeal.mk0 F J))
      (finiteCondLatticeWeight χ J)

private def heckeClassKernel (χ : HeckeCharacter F) (c : ClassGroup (𝓞 F)) (u : ℝ) : ℂ :=
  let J := heckeClassRep χ.finiteConductor c
  (heckeMultiplicativeWeight χ (J : Ideal (𝓞 F)))⁻¹ *
    weightedMellinKernel (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
      (unitFundamentalDomain F) (idealLattice F (FractionalIdeal.mk0 F J))
      (finiteCondLatticeWeight χ J) (heckeScaleConst χ J * u)

private def heckeClassConst (χ : HeckeCharacter F) (c : ClassGroup (𝓞 F)) : ℂ :=
  let J := heckeClassRep χ.finiteConductor c
  (heckeMultiplicativeWeight χ (J : Ideal (𝓞 F)))⁻¹ *
    weightedMellinConst (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
      (unitFundamentalDomain F) (idealLattice F (FractionalIdeal.mk0 F J))
      (finiteCondLatticeWeight χ J)

/-- The summed Hecke Mellin kernel `K_χ(u)` obtained by summing the scaled ideal-lattice Mellin
kernels over all ideal classes of `F`. -/
def heckeKernel (χ : HeckeCharacter F) (u : ℝ) : ℂ :=
  (torsionOrder F : ℂ)⁻¹ * ∑ c : ClassGroup (𝓞 F), heckeClassKernel χ c u

/-- Definitional expansion of `heckeKernel`. -/
theorem heckeKernel_def (χ : HeckeCharacter F) (u : ℝ) :
    heckeKernel χ u =
      (torsionOrder F : ℂ)⁻¹ * ∑ c : ClassGroup (𝓞 F),
        (heckeMultiplicativeWeight χ (heckeClassRep χ.finiteConductor c : Ideal (𝓞 F)))⁻¹ *
          weightedMellinKernel (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
            (unitFundamentalDomain F)
            (idealLattice F (FractionalIdeal.mk0 F (heckeClassRep χ.finiteConductor c)))
            (finiteCondLatticeWeight χ (heckeClassRep χ.finiteConductor c))
            (heckeScaleConst χ (heckeClassRep χ.finiteConductor c) * u) :=
  (rfl)

/-- Constant term of `heckeKernel χ` at `∞`: `ideleClassNormOneVol F / 2` when `χ = 1`, and `0`
otherwise. -/
def heckeKernelConst (χ : HeckeCharacter F) : ℂ :=
  if χ = 1 then ((ideleClassNormOneVol F / 2 : ℝ) : ℂ) else 0

/-- Definitional expansion of `heckeKernelConst`. -/
theorem heckeKernelConst_def (χ : HeckeCharacter F) :
    heckeKernelConst χ = if χ = 1 then ((ideleClassNormOneVol F / 2 : ℝ) : ℂ) else 0 := (rfl)

@[simp] theorem heckeKernelConst_one :
    heckeKernelConst (1 : HeckeCharacter F) = ((ideleClassNormOneVol F / 2 : ℝ) : ℂ) := by
  simp [heckeKernelConst]

@[simp] theorem heckeKernelConst_of_ne_one {χ : HeckeCharacter F} (hχ : χ ≠ 1) :
    heckeKernelConst χ = 0 := by simp [heckeKernelConst, hχ]

@[simp] theorem heckeKernelConst_inv (χ : HeckeCharacter F) :
    heckeKernelConst χ⁻¹ = heckeKernelConst χ := by simp [heckeKernelConst, inv_eq_one]

private def rawHeckeKernelConst (χ : HeckeCharacter F) : ℂ :=
  (torsionOrder F : ℂ)⁻¹ * ∑ c : ClassGroup (𝓞 F), heckeClassConst χ c

private theorem continuousOn_heckeClassKernel {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (c : ClassGroup (𝓞 F)) : ContinuousOn (heckeClassKernel χ c) (Ioi 0) :=
  have hD := isUnitFundamentalDomain_unitFundamentalDomain (K := F)
  continuousOn_const.mul <|
    (continuousOn_weightedMellinKernel (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
      hD.measurableSet hD.isBounded _ zero_le_one
      (norm_finiteCondLatticeWeight_le_one hχ _)).comp
      (continuousOn_const.mul continuousOn_id) fun _ hu ↦ mul_pos (heckeScaleConst_pos χ _) hu

/-- Continuity of `heckeKernel χ` on `(0, ∞)` for any unitary Hecke character `χ`. -/
theorem continuousOn_heckeKernel {χ : HeckeCharacter F} (hχ : χ.shift = 0) :
    ContinuousOn (heckeKernel χ) (Ioi 0) :=
  continuousOn_const.mul (continuousOn_finsetSum _ fun c _ ↦ continuousOn_heckeClassKernel hχ c)

private theorem isBigO_heckeClassKernel_sub_const {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (c : ClassGroup (𝓞 F)) (r : ℝ) :
    (fun u ↦ heckeClassKernel χ c u - heckeClassConst χ c) =O[atTop] fun u ↦ u ^ r := by
  have hD := isUnitFundamentalDomain_unitFundamentalDomain (K := F)
  set J := heckeClassRep χ.finiteConductor c; have hc_pos := heckeScaleConst_pos χ J
  rw [show (fun u ↦ heckeClassKernel χ c u - heckeClassConst χ c) =
      fun u ↦ (heckeMultiplicativeWeight χ (J : Ideal (𝓞 F)))⁻¹ *
        heckeUnscaledDiff χ c (heckeScaleConst χ J * u) from funext fun _ ↦ (mul_sub _ _ _).symm]
  refine Asymptotics.IsBigO.const_mul_left ?_ _
  have hbase := isBigO_weightedMellinKernel_sub_const (heckeRealParity χ) (heckeComplexFreq χ)
    (heckeImagExp χ) (sum_mult_heckeImagExp_eq_zero χ) hD.measurableSet hD.isBounded hD.subset
    (idealLattice F (FractionalIdeal.mk0 F J)) zero_le_one
    (norm_finiteCondLatticeWeight_le_one hχ J) r
  refine (hbase.comp_tendsto (Tendsto.const_mul_atTop hc_pos tendsto_id)).trans
    (Asymptotics.IsBigO.of_bound ((heckeScaleConst χ J) ^ r) ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  simp only [Function.comp_apply, id_eq, Real.mul_rpow hc_pos.le hu.le, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hc_pos r), le_refl]

private theorem isBigO_heckeKernel_sub_rawConst {χ : HeckeCharacter F} (hχ : χ.shift = 0) (r : ℝ) :
    (fun u ↦ heckeKernel χ u - rawHeckeKernelConst χ) =O[atTop] fun u ↦ u ^ r := by
  rw [show (fun u ↦ heckeKernel χ u - rawHeckeKernelConst χ) = fun u ↦ (torsionOrder F : ℂ)⁻¹ *
      (∑ c : ClassGroup (𝓞 F), fun t ↦ heckeClassKernel χ c t - heckeClassConst χ c) u from
    funext fun _ ↦ by
      rw [heckeKernel, rawHeckeKernelConst, ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_apply]]
  exact (Asymptotics.IsBigO.sum fun c _ ↦ isBigO_heckeClassKernel_sub_const hχ c r).const_mul_left _

private def dualClassEquiv (χ : HeckeCharacter F) : ClassGroup (𝓞 F) ≃ ClassGroup (𝓞 F) :=
  (Equiv.inv _).trans (Equiv.mulRight (ClassGroup.mk0 (condIdeal0 χ *
    ⟨differentIdeal ℤ (𝓞 F), mem_nonZeroDivisors_of_ne_zero (differentIdeal_ne_bot (A := ℤ))⟩)))

private theorem heckeClassKernel_inv {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (c : ClassGroup (𝓞 F)) {u : ℝ} (hu : 0 < u) :
    heckeClassKernel χ c (1 / u) =
      (heckeRootNumber χ * heckeArchPhase χ) * ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        heckeClassKernel χ⁻¹ (dualClassEquiv χ c) u := by
  let 𝔣 := χ.finiteConductor; let D := unitFundamentalDomain F
  let FI := FractionalIdeal (𝓞 F)⁰ F; let sp : F →*₀ FI := FractionalIdeal.spanSingleton (𝓞 F)⁰
  have hD : IsUnitFundamentalDomain F D := isUnitFundamentalDomain_unitFundamentalDomain
  let 𝔣𝔇0 : (Ideal (𝓞 F))⁰ := condIdeal0 χ *
    ⟨differentIdeal ℤ (𝓞 F), mem_nonZeroDivisors_of_ne_zero (differentIdeal_ne_bot (A := ℤ))⟩
  let 𝔞 := heckeClassRep 𝔣 c; let 𝔞' := heckeClassRep 𝔣 (dualClassEquiv χ c)
  have hχ' : χ⁻¹.shift = 0 := by simp [hχ]
  have havg' : heckeAvgImShift χ⁻¹ = 0 := by simp [havg]
  have hprod_one : ClassGroup.mk0 (𝔞 * 𝔞' * 𝔣𝔇0) = 1 := by
    rw [map_mul, map_mul, heckeClassRep_class χ c, heckeClassRep_class χ (dualClassEquiv χ c)]
    change c⁻¹ * (c⁻¹ * ClassGroup.mk0 𝔣𝔇0)⁻¹ * ClassGroup.mk0 𝔣𝔇0 = 1
    rw [mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel]
  obtain ⟨d, hd⟩ := (ClassGroup.mk0_eq_one_iff (𝔞 * 𝔞' * 𝔣𝔇0).2).mp hprod_one
  have hdF : algebraMap (𝓞 F) F d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr fun h0 ↦
      nonZeroDivisors.coe_ne_zero (𝔞 * 𝔞' * 𝔣𝔇0)
        (by simpa [h0, Submodule.span_singleton_eq_bot] using hd)
  let z₀ : Fˣ := (Units.mk0 (algebraMap (𝓞 F) F d) hdF)⁻¹
  have hz₀ : sp (z₀ : F) * ((𝔞 : Ideal (𝓞 F)) : FI) * ((𝔞' : Ideal (𝓞 F)) : FI) *
      (𝔣 : FI) * (differentIdeal ℤ (𝓞 F) : FI) = 1 := by
    have hsp_d : sp (algebraMap (𝓞 F) F d) = ((𝔞 : Ideal (𝓞 F)) : FI) *
        ((𝔞' : Ideal (𝓞 F)) : FI) * (𝔣 : FI) * (differentIdeal ℤ (𝓞 F) : FI) := by
      rw [← FractionalIdeal.coeIdeal_span_singleton, show Ideal.span {d} = (𝓞 F ∙ d) from rfl,
        ← hd, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul,
        FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul]
      ring
    calc _ = sp (z₀ : F) * (((𝔞 : Ideal (𝓞 F)) : FI) * ((𝔞' : Ideal (𝓞 F)) : FI) * (𝔣 : FI) *
            (differentIdeal ℤ (𝓞 F) : FI)) := by ring
      _ = sp ((z₀ : F) * algebraMap (𝓞 F) F d) := by rw [← hsp_d, map_mul sp]
      _ = 1 := by rw [show (z₀ : F) * algebraMap (𝓞 F) F d = 1 from inv_mul_cancel₀ hdF, map_one]
  let tm : normOneSurface F := ⟨surfacePart (dualPlaceMultiplier z₀),
    surfacePart_mem_normOneSurface (dualPlaceMultiplier_pos z₀)⟩
  let D' : Set (realSpace F) := (fun x ↦ tm.1 * x) '' D⁻¹
  have hpre : ((surfaceMul tm : normOneSurface F → normOneSurface F) ∘
        (surfaceInv F : normOneSurface F → normOneSurface F)) '' (Subtype.val ⁻¹' D) =
      Subtype.val ⁻¹' D' := by
    ext y; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inv, Function.comp_apply, D']
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x.1⁻¹, by simpa using hx,
        h ▸ by rw [surfaceMul_apply, surfaceInv_apply]⟩,
      fun ⟨z, hz, hy⟩ ↦ ⟨⟨z⁻¹, hD.subset hz⟩, hz, Subtype.ext <| by
        rw [surfaceMul_apply, surfaceInv_apply, inv_inv, hy]⟩⟩
  let g (y : normOneSurface F) :=
    heckeIdealTheta χ⁻¹ 𝔞' (surfaceScale (y : realSpace F) (heckeScaleConst χ⁻¹ 𝔞' * u))
  have hch := ((measurePreserving_surfaceMul tm).comp
    measurePreserving_surfaceInv).setIntegral_image_emb
    ((surfaceMul tm).toMeasurableEquiv.measurableEmbedding.comp
      (surfaceInv F).toMeasurableEquiv.measurableEmbedding) g (Subtype.val ⁻¹' D)
  rw [hpre] at hch
  have hdom := setIntegral_eq_of_isUnitFundamentalDomain (hD.inv.mul tm.2) hD (F := g) fun v y ↦ by
    dsimp only [g]
    rw [show surfaceScale (unitScale v (y : realSpace F)) (heckeScaleConst χ⁻¹ 𝔞' * u) =
        unitScale v (surfaceScale (y : realSpace F) (heckeScaleConst χ⁻¹ 𝔞' * u)) by
      ext w; simp [surfaceScale_apply, unitScale_apply]; ring,
      heckeIdealTheta_unitScale hχ' havg' 𝔞' v (surfaceScale_pos (mem_normOneSurface.mp y.2).1
        (mul_pos (heckeScaleConst_pos χ⁻¹ 𝔞') hu))]
  rw [heckeClassKernel, heckeClassKernel, heckeClassRep_inv, weightedMellinKernel_def,
    weightedMellinKernel_def, one_div]
  change (heckeMultiplicativeWeight χ (𝔞 : Ideal (𝓞 F)))⁻¹ * ∫ x in Subtype.val ⁻¹' D,
      heckeIdealTheta χ 𝔞 (surfaceScale (x : realSpace F) (heckeScaleConst χ 𝔞 * u⁻¹))
        ∂surfaceHaar F =
    (heckeRootNumber χ * heckeArchPhase χ) * ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      ((heckeMultiplicativeWeight χ⁻¹ (𝔞' : Ideal (𝓞 F)))⁻¹ * ∫ y in Subtype.val ⁻¹' D,
        g y ∂surfaceHaar F)
  rw [← hdom, hch, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun (measurable_subtype_coe hD.measurableSet) fun x _ ↦ ?_
  have hpt := heckeIdealTheta_inv hχ havg (heckeClassRep_isCoprimeTo χ c)
    (heckeClassRep_isCoprimeTo χ (dualClassEquiv χ c)) z₀ hz₀ x.2 hu
  dsimp only [g]; rw [Function.comp_apply, surfaceMul_apply, surfaceInv_apply, ← Real.sqrt_eq_rpow]
  linear_combination hpt

/-- **Modular inversion law for `heckeKernel`**: for normalized unitary `χ` and `u > 0`,
`heckeKernel χ (1 / u) = (heckeRootNumber χ * heckeArchPhase χ) * u ^ (1 / 2) * heckeKernel χ⁻¹ u`.
-/
theorem heckeKernel_inv {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) {u : ℝ} (hu : 0 < u) :
    heckeKernel χ (1 / u) =
      (heckeRootNumber χ * heckeArchPhase χ) * ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        heckeKernel χ⁻¹ u := by
  rw [heckeKernel, heckeKernel,
    show ∑ c : ClassGroup (𝓞 F), heckeClassKernel χ c (1 / u) =
        (heckeRootNumber χ * heckeArchPhase χ) * ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ∑ c : ClassGroup (𝓞 F), heckeClassKernel χ⁻¹ c u by
      refine (Finset.sum_congr rfl fun c _ ↦ heckeClassKernel_inv hχ havg c hu).trans ?_
      rw [← Finset.mul_sum]; congr 1; exact Fintype.sum_equiv (dualClassEquiv χ) _ _ fun _ ↦ rfl]
  ring

private def rawHeckeFEPair (χ : HeckeCharacter F) (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) : WeakFEPair ℂ where
  f := heckeKernel χ; g := heckeKernel χ⁻¹; k := 1 / 2; ε := heckeRootNumber χ * heckeArchPhase χ
  f₀ := rawHeckeKernelConst χ; g₀ := rawHeckeKernelConst χ⁻¹
  hf_int := (continuousOn_heckeKernel hχ).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_heckeKernel (by simp [hχ])).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := mul_ne_zero (heckeRootNumber_ne_zero hχ havg) (heckeArchPhase_ne_zero χ)
  h_feq := fun _ hu ↦ by rw [smul_eq_mul]; exact heckeKernel_inv hχ havg hu
  hf_top := isBigO_heckeKernel_sub_rawConst hχ
  hg_top := isBigO_heckeKernel_sub_rawConst (by simp [hχ])

/-! ### 4. Unfolding on `Re s > 1`, constant term identification, and `heckeFEPair` -/

private theorem hasMellin_finset_sum {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℂ) (z : ℂ)
    (hg : ∀ i ∈ S, MellinConvergent (g i) z) :
    HasMellin (fun t ↦ ∑ i ∈ S, g i t) z (∑ i ∈ S, mellin (g i) z) := by
  induction S using Finset.induction with
  | empty => exact ⟨by simp [MellinConvergent], by simp [mellin]⟩
  | @insert a T ha ih =>
    have hT := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hadd := hasMellin_add (hg a (Finset.mem_insert_self a T)) hT.1
    rw [hT.2] at hadd; simpa only [Finset.sum_insert ha] using hadd

private theorem finiteHeckeLSeries_eq_LSeries {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) : finiteHeckeLSeries χ hχ s =
      LSeries (normCoeff F (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
  have hsum : Summable (idealTerm F (unitaryHeckeWeight χ hχ).1.toIdealArithmeticFunction s) := by
    rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs
  have h2 := (unitaryHeckeWeight χ hχ).1.hasProd_eulerFactor hsum
  rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    show (fun v : HeightOneSpectrum (𝓞 F) ↦
        (1 - (unitaryHeckeWeight χ hχ).1 v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s)⁻¹) =
      fun v ↦ (1 - unramifiedPrimeVal χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ from
    funext fun v ↦ by
      rw [← unramifiedPrimeVal_eq_unitaryHeckeWeight hχ v, Complex.cpow_neg, div_eq_mul_inv]] at h2
  have hsupp : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 F) ↦
      (1 - unramifiedPrimeVal χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) ⊆
      {v : HeightOneSpectrum (𝓞 F) | v ∉ ramifiedFinitePlaces χ} := fun v hv hmem ↦ by
    simp [Function.mem_mulSupport, unramifiedPrimeVal_of_mem hmem] at hv
  exact (hasProd_finiteHeckeEulerFactor hχ hs).unique
    ((hasProd_subtype_iff_of_mulSupport_subset hsupp).mpr h2)

private theorem heckeScaleConst_cpow_neg_div_two (χ : HeckeCharacter F) (𝔞 : (Ideal (𝓞 F))⁰)
    (s : ℂ) : (heckeScaleConst χ 𝔞 : ℂ) ^ (-(s / 2)) =
      (2 : ℂ) ^ (-(nrComplexPlaces F : ℂ) * s) *
        (((NumberField.discr F).natAbs * Ideal.absNorm χ.finiteConductor : ℕ) : ℂ) ^ (s / 2) *
        (Ideal.absNorm (𝔞 : Ideal (𝓞 F)) : ℂ) ^ s := by
  let N : ℕ := (NumberField.discr F).natAbs * Ideal.absNorm χ.finiteConductor
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (mul_pos
    (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr χ.finiteConductor_ne_bot)))
  have ha_pos : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 F)) : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.coe_ne_zero 𝔞)))
  have h4pow : ((4 : ℝ) ^ nrComplexPlaces F : ℂ) ^ (-(s / 2)) =
      (2 : ℂ) ^ (-(nrComplexPlaces F : ℂ) * s) := by
    rw [show ((4 : ℝ) ^ nrComplexPlaces F : ℂ) = ((2 : ℝ) : ℂ) ^ (2 * nrComplexPlaces F) by
        rw [pow_mul]; norm_num,
      TauCeti.ofReal_pow_cpow zero_le_two (2 * nrComplexPlaces F) (-(s / 2)), Complex.ofReal_ofNat]
    congr 1; push_cast; ring
  rw [show heckeScaleConst χ 𝔞 = (4 : ℝ) ^ nrComplexPlaces F /
        ((N : ℝ) * (Ideal.absNorm (𝔞 : Ideal (𝓞 F)) : ℝ) ^ 2) by
      dsimp only [N]; rw [heckeScaleConst]; push_cast; ring,
    Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (by positivity) (by positivity),
    div_eq_mul_inv, ← Complex.cpow_neg, neg_neg, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hN_pos.le (sq_nonneg _),
    Complex.ofReal_pow (Ideal.absNorm (𝔞 : Ideal (𝓞 F)) : ℝ) 2,
    Complex.ofReal_pow (4 : ℝ) (nrComplexPlaces F), h4pow,
    TauCeti.ofReal_pow_cpow ha_pos.le 2 (s / 2)]
  simp only [Complex.ofReal_natCast, Nat.cast_ofNat]; rw [mul_div_cancel₀ _ two_ne_zero]; ring

private theorem class_unfold_mellin {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (c : ClassGroup (𝓞 F)) {s : ℂ} (hs : 1 < s.re) :
    (heckeMultiplicativeWeight χ (heckeClassRep χ.finiteConductor c : Ideal (𝓞 F)))⁻¹ *
        (Ideal.absNorm (heckeClassRep χ.finiteConductor c : Ideal (𝓞 F)) : ℂ) ^ s *
        mellin (heckeUnscaledDiff χ c) (s / 2) =
      (torsionOrder F : ℂ) *
        heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) s *
        ∑' 𝔟 : {𝔟 : (Ideal (𝓞 F))⁰ // ClassGroup.mk0 𝔟 = c},
          (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 F)) *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 F)) : ℂ) ^ (-s) := by
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  set J := heckeClassRep χ.finiteConductor c
  rw [mellin_weightedMellinKernel_sub_const p m v (sum_mult_heckeImagExp_eq_zero χ)
      isUnitFundamentalDomain_unitFundamentalDomain J zero_le_one
      (norm_finiteCondLatticeWeight_le_one hχ J) (finiteCondLatticeWeight_unit_compat hχ havg J) hs]
  have ha_val (a : idealSet F J) : finiteCondLatticeWeight χ J ⟨a.1, a.2.2⟩ * archChar p m v a.1 =
      (unitaryHeckeWeight χ hχ).1 ((idealSetEquivPrincipal F J a).1 : Ideal (𝓞 F)) := by
    set x0 : 𝓞 F := idealLatticePreimage J ⟨a.1, a.2.2⟩
    have hx0 := idealLatticePreimage_spec J ⟨a.1, a.2.2⟩
    have hI_eq : ((idealSetEquivPrincipal F J a).1 : Ideal (𝓞 F)) = Ideal.span {x0} :=
      idealSetEquivPrincipal_apply_fst a hx0.2
    have hx0_ne : x0 ≠ 0 := fun h0 ↦
      nonZeroDivisors.coe_ne_zero (idealSetEquivPrincipal F J a).1.1 (by simp [hI_eq, h0])
    rw [finiteCondLatticeWeight_eq χ J ⟨a.1, a.2.2⟩ hx0.2, hI_eq]
    have hcop_iff : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 F))) ↔
        ∀ w ∈ (finiteConductorModulus χ).support, x0 ∉ w.asIdeal := by
      rw [Modulus.isCoprimeTo_iff]
      exact ⟨fun h w hw hm ↦ h.2 w hw (Ideal.dvd_iff_le.mpr
          ((Ideal.span_singleton_le_iff_mem w.asIdeal).mpr hm)),
        fun h ↦ ⟨by simpa [Ideal.span_singleton_eq_bot] using hx0_ne, fun w hw hdvd ↦
          h w hw ((Ideal.span_singleton_le_iff_mem w.asIdeal).mp (Ideal.le_of_dvd hdvd))⟩⟩
    by_cases hcop : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 F)))
    · let xF : Fˣ := Units.mk0 (x0 : F) (by exact_mod_cast hx0_ne)
      have hprin : toPrincipalIdeal (𝓞 F) F xF = FractionalIdeal.mk0 F ⟨Ideal.span {x0},
          mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩ :=
        Units.ext (by rw [coe_toPrincipalIdeal]; simp [xF])
      have hxF_mem := hprin.symm ▸ coe_mk0_mem_idealsPrimeTo hcop
      rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop,
        finiteCondWeightRing_apply_of_ne_zero χ hx0_ne (hcop_iff.mp hcop), ← hx0.2]
      change _ * archChar p m v (mixedEmbedding F (xF : F)) = _
      rw [← prod_infiniteComponent_inv_eq_archChar hχ havg xF, ← Units.val_mul,
        ← idealCharacter_apply_toPrincipalIdeal_general χ xF hxF_mem]
      congr 2; exact Subtype.ext hprin
    · rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ hcop,
        finiteCondWeightRing_apply_of_not_coprime χ (fun h ↦ hcop (hcop_iff.mpr h)), zero_mul]
  let F_I : {I : (Ideal (𝓞 F))⁰ // (J : Ideal (𝓞 F)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 F))} → ℂ :=
    fun I ↦ (unitaryHeckeWeight χ hχ).1 (I : Ideal (𝓞 F)) *
      (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ (-s)
  have hFn : Summable fun I ↦ ‖F_I I‖ :=
    (((summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs).norm).subtype
      _).congr fun _ ↦ by
        simp only [Function.comp_apply, F_I, idealTerm_def, Complex.cpow_neg, div_eq_mul_inv,
          UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
  let e_dvd : {𝔟 : (Ideal (𝓞 F))⁰ // ClassGroup.mk0 𝔟 = c} ≃
      {I : (Ideal (𝓞 F))⁰ // (J : Ideal (𝓞 F)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 F))} :=
    (Equiv.subtypeEquivRight fun 𝔟 ↦ by
      rw [show (ClassGroup.mk0 𝔟 = c ↔ ClassGroup.mk0 (𝔟 * J) = 1) by
        rw [map_mul, heckeClassRep_class χ c, mul_inv_eq_one], ClassGroup.mk0_eq_one_iff]).trans <|
      ((Equiv.dvd J).subtypeEquiv (q := fun I ↦ IsPrincipal (I.1 : Ideal (𝓞 F)))
        fun _ ↦ by rw [Equiv.dvd_apply, mul_comm]).trans <|
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun I ↦ J ∣ I)
        fun I : (Ideal (𝓞 F))⁰ ↦ IsPrincipal (I : Ideal (𝓞 F))).trans <|
      Equiv.subtypeEquivRight fun _ ↦ by rw [nonZeroDivisors_dvd_iff_dvd_coe]
  rw [tsum_congr fun a ↦ show finiteCondLatticeWeight χ J ⟨a.1, a.2.2⟩ * archChar p m v a.1 *
        ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s) = F_I (idealSetEquivPrincipal F J a).1 * 1 by
      rw [ha_val a, ← absNorm_idealSetEquivPrincipal_fst a, Complex.ofReal_natCast, mul_one],
    (idealSetEquivPrincipal F J).tsum_eq (fun q ↦ F_I q.1 * (1 : ℂ)),
    ← tsum_mul_tsum_of_summable_norm hFn
      (Summable.of_finite (f := fun _ : torsion F ↦ ‖(1 : ℂ)‖)),
    tsum_const, ← torsionOrder, nsmul_eq_mul, mul_one, mul_comm, ← e_dvd.tsum_eq,
    tsum_congr fun 𝔟 ↦ show F_I (e_dvd 𝔟) = ((unitaryHeckeWeight χ hχ).1 (J : Ideal (𝓞 F)) *
        (Ideal.absNorm (J : Ideal (𝓞 F)) : ℂ) ^ (-s)) *
        ((unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 F)) *
          (Ideal.absNorm (𝔟 : Ideal (𝓞 F)) : ℂ) ^ (-s)) by
      have : ((e_dvd 𝔟).1 : Ideal (𝓞 F)) = (J : Ideal (𝓞 F)) * (𝔟 : Ideal (𝓞 F)) := rfl
      simp only [F_I, this, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]; ring,
    tsum_mul_left]
  have hcoeff_mul : (heckeMultiplicativeWeight χ (J : Ideal (𝓞 F)))⁻¹ *
      (unitaryHeckeWeight χ hχ).1 (J : Ideal (𝓞 F)) = 1 := by
    rw [val_unitaryHeckeWeight, inv_mul_cancel₀ (by
      rw [heckeMultiplicativeWeight_apply_of_isCoprimeTo χ (heckeClassRep_isCoprimeTo χ c)]
      exact Units.ne_zero _)]
  have hN_mul : (Ideal.absNorm (J : Ideal (𝓞 F)) : ℂ) ^ s *
      (Ideal.absNorm (J : Ideal (𝓞 F)) : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
      (nonZeroDivisors.coe_ne_zero J))), add_neg_cancel, Complex.cpow_zero]
  set S := (torsionOrder F : ℂ) * heckeGammaFactor p m v s *
    ∑' 𝔟 : {𝔟 : (Ideal (𝓞 F))⁰ // ClassGroup.mk0 𝔟 = c},
      (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 F)) *
        (Ideal.absNorm (𝔟 : Ideal (𝓞 F)) : ℂ) ^ (-s)
  linear_combination (Ideal.absNorm (J : Ideal (𝓞 F)) : ℂ) ^ s *
    (Ideal.absNorm (J : Ideal (𝓞 F)) : ℂ) ^ (-s) * S * hcoeff_mul + S * hN_mul

private theorem rawHeckeFEPair_Λ_eq_on_re_gt_one {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) {s : ℂ} (hs : 1 < s.re) :
    (rawHeckeFEPair χ hχ havg).Λ (s / 2) =
      (((NumberField.discr F).natAbs * Ideal.absNorm χ.finiteConductor : ℕ) : ℂ) ^ (s / 2) *
        (heckeTwoShiftFactor χ)⁻¹ * gammaFactorF χ s * finiteHeckeLSeries χ hχ s := by
  have hhalf : (1 / 2 : ℝ) < (s / 2).re := by rw [Complex.div_ofNat_re]; linarith
  have hconv (c : ClassGroup (𝓞 F)) :
      MellinConvergent (fun u ↦ heckeClassKernel χ c u - heckeClassConst χ c) (s / 2) :=
    (WeakFEPair.mk (heckeClassKernel χ c) (heckeClassKernel χ⁻¹ (dualClassEquiv χ c)) (1 / 2)
      (heckeRootNumber χ * heckeArchPhase χ) (heckeClassConst χ c)
      (heckeClassConst χ⁻¹ (dualClassEquiv χ c))
      ((continuousOn_heckeClassKernel hχ c).locallyIntegrableOn measurableSet_Ioi)
      ((continuousOn_heckeClassKernel (by simp [hχ]) _).locallyIntegrableOn measurableSet_Ioi)
      (by norm_num) (mul_ne_zero (heckeRootNumber_ne_zero hχ havg) (heckeArchPhase_ne_zero χ))
      (fun _ hu ↦ by rw [smul_eq_mul]; exact heckeClassKernel_inv hχ havg c hu)
      (isBigO_heckeClassKernel_sub_const hχ c)
      (isBigO_heckeClassKernel_sub_const (by simp [hχ]) (dualClassEquiv χ c)) |>.hasMellin hhalf).1
  rw [((rawHeckeFEPair χ hχ havg).hasMellin hhalf).2.symm,
    show (fun u ↦ (rawHeckeFEPair χ hχ havg).f u - (rawHeckeFEPair χ hχ havg).f₀) =
        fun u ↦ (torsionOrder F : ℂ)⁻¹ • ∑ c : ClassGroup (𝓞 F),
          (heckeClassKernel χ c u - heckeClassConst χ c) from
      funext fun _ ↦ by
        change heckeKernel χ _ - rawHeckeKernelConst χ = _
        rw [heckeKernel, rawHeckeKernelConst, ← mul_sub, ← Finset.sum_sub_distrib, smul_eq_mul],
    mellin_const_smul, smul_eq_mul,
    (hasMellin_finset_sum Finset.univ _ (s / 2) fun c _ ↦ hconv c).2]
  have hL_eq : finiteHeckeLSeries χ hχ s =
      ∑ c : ClassGroup (𝓞 F), ∑' 𝔟 : {𝔟 : (Ideal (𝓞 F))⁰ // ClassGroup.mk0 𝔟 = c},
        (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 F)) *
          (Ideal.absNorm (𝔟 : Ideal (𝓞 F)) : ℂ) ^ (-s) := by
    have hsum_all := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs
    let e_fib := Equiv.sigmaFiberEquiv (ClassGroup.mk0 (R := 𝓞 F))
    rw [finiteHeckeLSeries_eq_LSeries hχ hs, LSeries_normCoeff F hsum_all, ← e_fib.tsum_eq]
    have hsum_sig := e_fib.summable_iff.mpr hsum_all
    change (∑' q, (idealTerm F (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction s ∘ e_fib) q) = _
    rw [Summable.tsum_sigma' (fun _ ↦ hsum_sig.comp_injective sigma_mk_injective) hsum_sig,
      tsum_fintype]
    exact Finset.sum_congr rfl fun _ _ ↦ tsum_congr fun _ ↦ by
      simp [e_fib, idealTerm_def, Complex.cpow_neg, div_eq_mul_inv]
  have hgam : (2 : ℂ) ^ (-(nrComplexPlaces F : ℂ) * s) *
        heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) s =
      (heckeTwoShiftFactor χ)⁻¹ * gammaFactorF χ s := by
    rw [gammaFactorF_eq_pow_two_mul_heckeGammaFactor havg s,
      show (2 : ℂ) ^ (-(nrComplexPlaces F : ℂ) * s -
          ∑ w : {w : InfinitePlace F // w.IsComplex},
            (Complex.I * ((χ.infinityType.complexExponent w).im / 2) +
              ((χ.infinityType.complexAngularFrequency w).natAbs : ℂ) / 2)) =
        (2 : ℂ) ^ (-(nrComplexPlaces F : ℂ) * s) * heckeTwoShiftFactor χ by
        rw [heckeTwoShiftFactor, ← Complex.cpow_add _ _ two_ne_zero, sub_eq_add_neg]]
    field_simp [heckeTwoShiftFactor_ne_zero χ]
  have hsum_term : ∑ c : ClassGroup (𝓞 F),
        mellin (fun u ↦ heckeClassKernel χ c u - heckeClassConst χ c) (s / 2) =
      (torsionOrder F : ℂ) *
        (((NumberField.discr F).natAbs * Ideal.absNorm χ.finiteConductor : ℕ) : ℂ) ^ (s / 2) *
        ((2 : ℂ) ^ (-(nrComplexPlaces F : ℂ) * s) *
          heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) s) *
        finiteHeckeLSeries χ hχ s := by
    rw [hL_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [show (fun u ↦ heckeClassKernel χ c u - heckeClassConst χ c) =
          fun u ↦ (heckeMultiplicativeWeight χ
              (heckeClassRep χ.finiteConductor c : Ideal (𝓞 F)))⁻¹ •
            heckeUnscaledDiff χ c (heckeScaleConst χ (heckeClassRep χ.finiteConductor c) * u) from
        funext fun _ ↦ by
          rw [heckeClassKernel, heckeClassConst, heckeUnscaledDiff, smul_eq_mul, ← mul_sub],
      mellin_const_smul, smul_eq_mul,
      mellin_comp_mul_left (heckeUnscaledDiff χ c) (s / 2) (heckeScaleConst_pos χ _), smul_eq_mul,
      heckeScaleConst_cpow_neg_div_two]
    linear_combination (2 : ℂ) ^ (-(nrComplexPlaces F : ℂ) * s) *
      (((NumberField.discr F).natAbs * Ideal.absNorm χ.finiteConductor : ℕ) : ℂ) ^ (s / 2) *
      class_unfold_mellin hχ havg c hs
  rw [hsum_term, hgam]; field_simp [Nat.cast_ne_zero.mpr (torsionOrder_ne_zero F)]

private theorem rawHeckeKernelConst_eq_heckeKernelConst {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) : rawHeckeKernelConst χ = heckeKernelConst χ := by
  by_cases hχ1 : χ = 1
  · subst hχ1
    have hfw1 (c : ClassGroup (𝓞 F)) : finiteCondLatticeWeight (1 : HeckeCharacter F)
        (heckeClassRep (1 : HeckeCharacter F).finiteConductor c) 0 = 1 := by
      rw [finiteCondLatticeWeight_eq (1 : HeckeCharacter F) _ 0 (a := 0) (by simp)]
      exact finiteCondWeightRing_eq_one_of_finiteConductor_eq_top
        HeckeCharacter.finiteConductor_one 0
    have hm1 (c : ClassGroup (𝓞 F)) : (heckeMultiplicativeWeight (1 : HeckeCharacter F)
        (heckeClassRep (1 : HeckeCharacter F).finiteConductor c : Ideal (𝓞 F)))⁻¹ = 1 := by
      have h1 := congrArg (fun w : UnitaryIdealWeight F ↦
          w.1 (heckeClassRep (1 : HeckeCharacter F).finiteConductor c : Ideal (𝓞 F)))
        (unitaryHeckeWeight_one (K := F))
      simp only [val_unitaryHeckeWeight] at h1
      have hne : (heckeClassRep ⊤ c : Ideal (𝓞 F)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero _
      rw [h1]; change ((1 : MultiplicativeIdealWeight F) _)⁻¹ = 1
      simp [HeckeCharacter.finiteConductor_one, hne]
    rw [rawHeckeKernelConst, heckeKernelConst_one, ideleClassNormOneVol, NumberField.classNumber]
    simp only [heckeClassConst, weightedMellinConst_def, harmonicDeg_hecke_one, ↓reduceIte, hfw1,
      hm1, one_mul]
    simp only [heckeRealParity_one, heckeComplexFreq_one, heckeImagExp_one, archWeight_zero_params,
      setIntegral_const, Measure.real, Complex.real_smul, mul_one,
      surfaceHaar_unitFundamentalDomain_toReal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast; ring
  · rw [heckeKernelConst_of_ne_one hχ1]
    have hχ' : χ⁻¹.shift = 0 := by simp [hχ]
    have havg' : heckeAvgImShift χ⁻¹ = 0 := by simp [havg]
    let P := rawHeckeFEPair χ⁻¹ hχ' havg'
    have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
      simpa using (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
    have hres_lim : Tendsto (fun t : ℝ ↦ ((t : ℂ) - 1) * P.Λ ((t : ℂ) / 2)) (𝓝[>] 1)
        (𝓝 (2 * (P.ε * rawHeckeKernelConst χ))) := by
      have htend : Tendsto (fun t : ℝ ↦ (t : ℂ) / 2) (𝓝[>] 1) (𝓝[≠] (P.k : ℂ)) := by
        rw [show (P.k : ℂ) = 1 / 2 by change ((1 / 2 : ℝ) : ℂ) = 1 / 2; push_cast; rfl,
          tendsto_nhdsWithin_iff]; refine ⟨h1.div_const 2, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t) h
        have hre := congrArg Complex.re h
        simp only [Complex.div_ofNat_re, Complex.ofReal_re, Complex.one_re] at hre; linarith
      have hres := ((P.Λ_residue_k.comp htend).const_mul (2 : ℂ))
      rw [show P.g₀ = rawHeckeKernelConst χ by change rawHeckeKernelConst χ⁻¹⁻¹ = _; rw [inv_inv],
        smul_eq_mul] at hres
      exact hres.congr fun t ↦ by
        change 2 * (((t : ℂ) / 2 - (1 / 2 : ℝ)) • P.Λ ((t : ℂ) / 2)) = _
        rw [smul_eq_mul]; push_cast; ring
    obtain ⟨G, hG_an, hG_eq, hG_zero⟩ :=
      exists_analyticOnNhd_sub_one_mul_LSeries_normalized hχ' havg'
    have hzero_lim : Tendsto (fun t : ℝ ↦ ((t : ℂ) - 1) * P.Λ ((t : ℂ) / 2)) (𝓝[>] 1) (𝓝 0) := by
      set N : ℕ := (NumberField.discr F).natAbs * Ideal.absNorm χ⁻¹.finiteConductor
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (mul_pos
        (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))
        (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr χ⁻¹.finiteConductor_ne_bot)))
      have hcont_c : ContinuousAt (fun z : ℂ ↦
          (N : ℂ) ^ (z / 2) * (heckeTwoShiftFactor χ⁻¹)⁻¹ * gammaFactorF χ⁻¹ z * G z) 1 :=
        (((continuousAt_const.cpow (continuousAt_id.div_const 2)
            (Or.inl (by simpa using hN_pos))).mul continuousAt_const).mul
          ((analyticOnNhd_gammaFactorF_re_pos χ⁻¹ 1 (by norm_num)).continuousAt)).mul
          ((hG_an 1 (by norm_num)).continuousAt)
      refine (show Tendsto (fun t : ℝ ↦ (N : ℂ) ^ ((t : ℂ) / 2) * (heckeTwoShiftFactor χ⁻¹)⁻¹ *
          gammaFactorF χ⁻¹ (t : ℂ) * G (t : ℂ)) (𝓝[>] 1) (𝓝 0) by
        simpa [Function.comp_def, hG_zero (mt inv_eq_one.mp hχ1)] using
          hcont_c.tendsto.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      have hs : 1 < ((t : ℂ)).re := by simpa using ht
      rw [rawHeckeFEPair_Λ_eq_on_re_gt_one hχ' havg' hs, finiteHeckeLSeries_eq_LSeries hχ' hs,
        hG_eq (t : ℂ) hs]; ring
    exact (mul_eq_zero.mp ((mul_eq_zero.mp
      (tendsto_nhds_unique hres_lim hzero_lim)).resolve_left two_ne_zero)).resolve_left P.hε

/-- Rapid decay of `heckeKernel χ - heckeKernelConst χ` at `+∞` for any normalized unitary `χ`. -/
theorem isBigO_heckeKernel_sub_const {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (r : ℝ) :
    (fun u ↦ heckeKernel χ u - heckeKernelConst χ) =O[atTop] fun u ↦ u ^ r := by
  rw [← rawHeckeKernelConst_eq_heckeKernelConst hχ havg]
  exact isBigO_heckeKernel_sub_rawConst hχ r

private theorem weakFEPair_eq {P Q : WeakFEPair ℂ} (hf : P.f = Q.f) (hg : P.g = Q.g)
    (hk : P.k = Q.k) (hε : P.ε = Q.ε) (hf₀ : P.f₀ = Q.f₀) (hg₀ : P.g₀ = Q.g₀) : P = Q := by
  cases P; cases Q; simp only at hf hg hk hε hf₀ hg₀
  subst hf; subst hg; subst hk; subst hε; subst hf₀; subst hg₀; rfl

/-- The `WeakFEPair ℂ` of weight `1 / 2` and root number `heckeRootNumber χ * heckeArchPhase χ`
attached to a normalized unitary Hecke character `χ`. -/
def heckeFEPair (χ : HeckeCharacter F) (hχ : χ.shift = 0)
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) : WeakFEPair ℂ where
  f := heckeKernel χ; g := heckeKernel χ⁻¹; k := 1 / 2; ε := heckeRootNumber χ * heckeArchPhase χ
  f₀ := heckeKernelConst χ; g₀ := heckeKernelConst χ⁻¹
  hf_int := (continuousOn_heckeKernel hχ).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_heckeKernel (by simp [hχ])).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := mul_ne_zero (heckeRootNumber_ne_zero hχ havg) (heckeArchPhase_ne_zero χ)
  h_feq := fun _ hu ↦ by rw [smul_eq_mul]; exact heckeKernel_inv hχ havg hu
  hf_top := isBigO_heckeKernel_sub_const hχ havg
  hg_top := isBigO_heckeKernel_sub_const (by simp [hχ]) (by simp [havg])

@[simp] theorem heckeFEPair_f (χ : HeckeCharacter F) (hχ : χ.shift = 0)
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) :
    (heckeFEPair χ hχ havg).f = heckeKernel χ := by rfl

@[simp] theorem heckeFEPair_g (χ : HeckeCharacter F) (hχ : χ.shift = 0)
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) :
    (heckeFEPair χ hχ havg).g = heckeKernel χ⁻¹ := by rfl

@[simp] theorem heckeFEPair_k (χ : HeckeCharacter F) (hχ : χ.shift = 0)
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) : (heckeFEPair χ hχ havg).k = 1 / 2 := by rfl

@[simp] theorem heckeFEPair_ε (χ : HeckeCharacter F) (hχ : χ.shift = 0)
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) :
    (heckeFEPair χ hχ havg).ε = heckeRootNumber χ * heckeArchPhase χ := by rfl

@[simp] theorem heckeFEPair_f₀ (χ : HeckeCharacter F) (hχ : χ.shift = 0)
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) :
    (heckeFEPair χ hχ havg).f₀ = heckeKernelConst χ := by rfl

@[simp] theorem heckeFEPair_g₀ (χ : HeckeCharacter F) (hχ : χ.shift = 0)
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) :
    (heckeFEPair χ hχ havg).g₀ = heckeKernelConst χ⁻¹ := by rfl

/-- For any nontrivial normalized unitary Hecke character `χ ≠ 1`, `heckeFEPair χ hχ havg` is a
strong FE-pair (so its completed Mellin transform `Λ` is entire). -/
theorem isStrongFEPair_heckeFEPair_of_ne_one {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) (hne : χ ≠ 1) :
    IsStrongFEPair (heckeFEPair χ hχ havg) where
  hf₀ := by rw [heckeFEPair_f₀, heckeKernelConst_of_ne_one hne]
  hg₀ := by rw [heckeFEPair_g₀, heckeKernelConst_inv, heckeKernelConst_of_ne_one hne]

/-- Dualizing `heckeFEPair χ hχ havg` yields `heckeFEPair χ⁻¹`. -/
theorem heckeFEPair_symm (χ : HeckeCharacter F) (hχ : χ.shift = 0)
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) :
    (heckeFEPair χ hχ havg).symm = heckeFEPair χ⁻¹ (by simp [hχ]) (by simp [havg]) :=
  weakFEPair_eq rfl (by change heckeKernel χ = heckeKernel χ⁻¹⁻¹; rw [inv_inv]) rfl
    (by rw [WeakFEPair.symm_ε, heckeFEPair_ε, heckeFEPair_ε, mul_inv,
      inv_heckeRootNumber hχ havg, heckeArchPhase_inv])
    rfl (by change heckeKernelConst χ = heckeKernelConst χ⁻¹⁻¹; rw [inv_inv])

private theorem heckeFEPair_inv_symm {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) :
    (heckeFEPair χ⁻¹ (by simp [hχ]) (by simp [havg])).symm = heckeFEPair χ hχ havg := by
  rw [heckeFEPair_symm]
  exact weakFEPair_eq (by simp [heckeFEPair]) (by simp [heckeFEPair]) rfl
    (by simp [heckeFEPair]) (by simp [heckeFEPair]) (by simp [heckeFEPair])

/-- Symmetry of the entire part `Λ₀` under character inversion. -/
theorem heckeFEPair_symm_Λ₀ (χ : HeckeCharacter F) (hχ : χ.shift = 0)
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) (z : ℂ) :
    (heckeFEPair χ hχ havg).symm.Λ₀ z = (heckeFEPair χ⁻¹ (by simp [hχ]) (by simp [havg])).Λ₀ z := by
  rw [heckeFEPair_symm]

/-- Symmetry of the completed Mellin transform `Λ` under character inversion. -/
theorem heckeFEPair_symm_Λ (χ : HeckeCharacter F) (hχ : χ.shift = 0)
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) (z : ℂ) :
    (heckeFEPair χ hχ havg).symm.Λ z = (heckeFEPair χ⁻¹ (by simp [hχ]) (by simp [havg])).Λ z := by
  rw [heckeFEPair_symm]

/-- Functional equation for the entire part `Λ₀` of `heckeFEPair`. -/
theorem heckeFEPair_functional_equation₀ {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) (s : ℂ) :
    (heckeFEPair χ⁻¹ (by simp [hχ]) (by simp [havg])).Λ₀ ((1 - s) / 2) =
      (heckeRootNumber χ⁻¹ * heckeArchPhase χ⁻¹) * (heckeFEPair χ hχ havg).Λ₀ (s / 2) := by
  have hfe := (heckeFEPair χ⁻¹ (by simp [hχ]) (by simp [havg])).functional_equation₀ (s / 2)
  rw [show ((heckeFEPair χ⁻¹ (by simp [hχ]) (by simp [havg])).k : ℂ) - s / 2 = (1 - s) / 2 by
      rw [heckeFEPair_k]; push_cast; ring,
    heckeFEPair_ε, smul_eq_mul, heckeFEPair_inv_symm hχ havg] at hfe; exact hfe

/-- **Global functional equation** for `(heckeFEPair χ).Λ`:
`(heckeFEPair χ⁻¹).Λ ((1 - s) / 2) = (heckeRootNumber χ⁻¹ * heckeArchPhase χ⁻¹) *
(heckeFEPair χ).Λ (s / 2)`. -/
theorem heckeFEPair_functional_equation {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) (s : ℂ) :
    (heckeFEPair χ⁻¹ (by simp [hχ]) (by simp [havg])).Λ ((1 - s) / 2) =
      (heckeRootNumber χ⁻¹ * heckeArchPhase χ⁻¹) * (heckeFEPair χ hχ havg).Λ (s / 2) := by
  have hfe := (heckeFEPair χ⁻¹ (by simp [hχ]) (by simp [havg])).functional_equation (s / 2)
  rw [show ((heckeFEPair χ⁻¹ (by simp [hχ]) (by simp [havg])).k : ℂ) - s / 2 = (1 - s) / 2 by
      rw [heckeFEPair_k]; push_cast; ring,
    heckeFEPair_ε, smul_eq_mul, heckeFEPair_inv_symm hχ havg] at hfe; exact hfe

/-- Inverted form of the global functional equation:
`(heckeFEPair χ).Λ (s / 2) = (heckeRootNumber χ * heckeArchPhase χ) *
(heckeFEPair χ⁻¹).Λ ((1 - s) / 2)`. -/
theorem heckeFEPair_functional_equation_symm {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) (s : ℂ) :
    (heckeFEPair χ hχ havg).Λ (s / 2) =
      (heckeRootNumber χ * heckeArchPhase χ) *
        (heckeFEPair χ⁻¹ (by simp [hχ]) (by simp [havg])).Λ ((1 - s) / 2) := by
  rw [heckeFEPair_functional_equation hχ havg s, ← mul_assoc, mul_mul_mul_comm,
    heckeRootNumber_mul_inv hχ havg, heckeArchPhase_mul_inv, one_mul, one_mul]

/-- **Unfolding of `(heckeFEPair χ).Λ (s / 2)` on `Re s > 1`**: for any normalized unitary Hecke
character `χ` and any `s` with `1 < Re s`,
`(heckeFEPair χ hχ havg).Λ (s / 2) = (|d_F| * N(𝔣)) ^ (s / 2) * (heckeTwoShiftFactor χ)⁻¹ *
gammaFactorF χ s * finiteHeckeLSeries χ hχ s`. -/
theorem heckeFEPair_Λ_eq_on_re_gt_one {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (havg : TauCeti.LFunctions.heckeAvgImShift χ = 0) {s : ℂ} (hs : 1 < s.re) :
    (heckeFEPair χ hχ havg).Λ (s / 2) =
      (((NumberField.discr F).natAbs * Ideal.absNorm χ.finiteConductor : ℕ) : ℂ) ^ (s / 2) *
        (heckeTwoShiftFactor χ)⁻¹ * gammaFactorF χ s * finiteHeckeLSeries χ hχ s := by
  rw [weakFEPair_eq rfl rfl rfl rfl (rawHeckeKernelConst_eq_heckeKernelConst hχ havg).symm
    (rawHeckeKernelConst_eq_heckeKernelConst (by simp [hχ]) (by simp [havg])).symm
    (P := heckeFEPair χ hχ havg) (Q := rawHeckeFEPair χ hχ havg)]
  exact rawHeckeFEPair_Λ_eq_on_re_gt_one hχ havg hs

end IdelicZeta
