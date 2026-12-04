/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.PeriodicInterop.TorusSobolevEquiv
public import PaperLib.Analysis.Fourier.PeriodicSobolev.NegativeOrder
public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic
public import PaperLib.Analysis.BourgainSpace.PeriodicSobolev
public import TauCeti.Analysis.Sobolev.Circle.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.MeanInequalities

/-!
# Periodic Sobolev Negative-Order Duality, Interpolation, and Multiplier Transfer

This module establishes cross-stack duality, interpolation, and Fourier-multiplier boundedness
transfer across the periodic Sobolev Hilbert spaces formalized in `PaperLib` and `TauCeti`:
`PeriodicBox.PeriodicBoxSobolev`, `UnitAddTorus.PeriodicNegSobolev`, `UnitAddTorus.TorusSobolev`,
`UnitAddTorus.PeriodicSobolev`, `TauCeti.CircleSobolev`, and `MeasureTheory.PeriodicSobolev`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.Fourier.PeriodicInterop.periodicBoxRieszShift`: Riesz order-shift isometry
  `H^s ≃ₗᵢ[ℂ] H^t`.
* `PaperLib.Analysis.Fourier.PeriodicInterop.posNegSobolevDualPairing`: canonical sesquilinear
  duality pairing `H^s × H^{-s} → ℂ`.
* `PaperLib.Analysis.Fourier.PeriodicInterop.periodicBoxDualSesquilinearEquiv`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.periodicBoxDualLinearEquiv`: isometric Riesz
  identifications `H^{-s} ≃ₗᵢ⋆[ℂ] StrongDual ℂ H^s` and `H^{-s} ≃ₗᵢ[ℂ] StrongDual ℂ H^s`.
* `PaperLib.Analysis.Fourier.PeriodicInterop.periodicNegSobolevToBox`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.torusSobolevNegBoxDualPairing`: real negative-order
  Sobolev isometric embedding into `PeriodicBoxSobolev` and torus-to-negative-box pairing.
* `PaperLib.Analysis.Fourier.PeriodicInterop.periodicBoxMultiplier`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.torusSobolevMultiplier`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.periodicSobolevMultiplier`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.circleSobolevMultiplier`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.bourgainPeriodicSobolevMultiplier`: bounded
  Fourier-multiplier operators across all bridged periodic Sobolev carriers.

## Main results

* `PaperLib.Analysis.Fourier.PeriodicInterop.posNegSobolevDualPairing_sharp`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.norm_posNegSobolevDualPairing_le`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.posNegSobolevDualPairing_periodicNegSobolev`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.norm_torusSobolevNegBoxDualPairing_le`: sharp
  Cauchy–Schwarz bounds and consistency of real and complex duality pairings.
* `PaperLib.Analysis.Fourier.PeriodicInterop.periodicBox_sobolev_interpolation`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.periodicBox_sobolev_interpolation_symm`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.torusSobolev_interpolation`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.periodicSobolev_interpolation`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.periodicNegSobolev_interpolation`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.circleSobolev_interpolation`: log-convex Sobolev
  interpolation inequalities across all bridged periodic Sobolev carriers.
* `PaperLib.Analysis.Fourier.PeriodicInterop.norm_periodicBoxMultiplier_le`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.opNorm_periodicBoxMultiplier_le`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.norm_torusSobolevMultiplier_le`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.norm_periodicSobolevMultiplier_le`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.norm_circleSobolevMultiplier_le`,
  `PaperLib.Analysis.Fourier.PeriodicInterop.norm_bourgainPeriodicSobolevMultiplier_le`:
  operator and pointwise norm bounds for Fourier multipliers across all bridged carriers.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Grundlehren der
  mathematischen Wissenschaften, Vol. 223, Springer, 1976, `doi:10.1007/978-3-642-66451-9`.
* L. Hörmander, *Estimates for translation invariant operators in $L^p$ spaces*, Acta Math.
  **104** (1960), 93–140, `doi:10.1007/bf02547187`.
* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*,
  Comm. Pure Appl. Math. **41** (1988), no. 7, 891–907, `doi:10.1002/cpa.3160410704`.
-/

public section

noncomputable section

open Complex UnitAddTorus UnitAddTorus.PeriodicInterop
open scoped ENNReal InnerProductSpace

namespace PaperLib.Analysis.Fourier.PeriodicInterop

/-! ### 0. Private Weight and Sequence Helpers -/

private theorem one_add_freqSq_pos {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℤ) :
    0 < 1 + PeriodicBox.freqSq L k := by
  linarith [PeriodicBox.freqSq_nonneg L k]

private theorem normWeight_inv_mul_normWeight {d : ℕ} (L : Fin d → ℝ) (s t : ℝ)
    (k : Fin d → ℤ) :
    (PeriodicBox.normWeight L t k)⁻¹ * PeriodicBox.normWeight L s k =
      (1 + PeriodicBox.freqSq L k) ^ ((s - t) / 2) := by
  have hV : Real.sqrt (PeriodicBox.boxVol L) ≠ 0 :=
    (Real.sqrt_pos.mpr (PeriodicBox.boxVol_pos L)).ne'
  rw [PeriodicBox.normWeight_def, PeriodicBox.normWeight_def,
    PeriodicBox.sobolevWeight_def, PeriodicBox.sobolevWeight_def, mul_inv]
  have hdiv : (1 + PeriodicBox.freqSq L k) ^ (s / 2) *
      ((1 + PeriodicBox.freqSq L k) ^ (t / 2))⁻¹ =
      (1 + PeriodicBox.freqSq L k) ^ ((s - t) / 2) := by
    rw [← div_eq_mul_inv, ← Real.rpow_sub (one_add_freqSq_pos L k)]; congr 1; ring
  calc
    _ = ((Real.sqrt (PeriodicBox.boxVol L))⁻¹ * Real.sqrt (PeriodicBox.boxVol L)) *
        ((1 + PeriodicBox.freqSq L k) ^ (s / 2) * ((1 + PeriodicBox.freqSq L k) ^ (t / 2))⁻¹) := by
      ring
    _ = (1 + PeriodicBox.freqSq L k) ^ ((s - t) / 2) := by
      rw [inv_mul_cancel₀ hV, one_mul, hdiv]

private theorem boxVol_const_of_pos {d : ℕ} {L : ℝ} (hL : 0 < L) :
    PeriodicBox.boxVol (fun _ : Fin d ↦ L) = L ^ d := by
  rw [PeriodicBox.boxVol_eq_prod (fun _ ↦ hL)]; simp

private theorem freqSq_const_of_pos {d : ℕ} {L : ℝ} (hL : 0 < L) (k : Fin d → ℤ) :
    PeriodicBox.freqSq (fun _ : Fin d ↦ L) k = periodicFreqSq L k := by
  rw [PeriodicBox.freqSq_def, periodicFreqSq_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [PeriodicBox.freq_of_pos hL]

private theorem normWeight_const_nat {d : ℕ} {L : ℝ} (hL : 0 < L) (m : ℕ) (k : Fin d → ℤ) :
    PeriodicBox.normWeight (fun _ : Fin d ↦ L) (m : ℝ) k = PeriodicSobolev.modeScale d L m k := by
  have hsq : PeriodicBox.normWeight (fun _ : Fin d ↦ L) (m : ℝ) k ^ 2 =
      PeriodicSobolev.modeScale d L m k ^ 2 := by
    rw [PeriodicBox.normWeight_sq, boxVol_const_of_pos hL, freqSq_const_of_pos hL,
      Real.rpow_natCast, PeriodicSobolev.modeScale_def,
      Real.sq_sqrt (mul_nonneg (pow_nonneg hL.le d)
        (pow_nonneg (zero_le_one.trans (one_le_one_add_periodicFreqSq L k)) m))]
  nlinarith [PeriodicBox.normWeight_nonneg (fun _ : Fin d ↦ L) (m : ℝ) k,
    PeriodicSobolev.modeScale_nonneg d L m k]

private theorem memℓp_diagMul {ι : Type*} (m : ι → ℂ) {C : ℝ}
    (hm : ∀ i, ‖m i‖ ≤ C) (x : lp (fun _ : ι ↦ ℂ) 2) :
    Memℓp (fun i ↦ m i * x i) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hx := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) (hx.mul_left (C ^ 2))
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2) (sq_nonneg _)

private def lpDiagMultiplier {ι : Type*} (m : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, ‖m i‖ ≤ C) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ m i * x i, memℓp_diagMul m hm x⟩
      map_add' := fun x y ↦ by
        ext i; exact mul_add (m i) (x i) (y i)
      map_smul' := fun c x ↦ by
        ext i; exact mul_left_comm (m i) c (x i) }
    C fun x ↦ by
      let y : lp (fun _ : ι ↦ ℂ) 2 := ⟨fun i ↦ m i * x i, memℓp_diagMul m hm x⟩
      change ‖y‖ ≤ C * ‖x‖
      have hy := lp.hasSum_norm (p := 2) (by norm_num) y
      have hx := lp.hasSum_norm (p := 2) (by norm_num) x
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hy hx
      have hle : ‖y‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
        rw [mul_pow, ← hy.tsum_eq, ← hx.tsum_eq, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun i ↦ ?_) hy.summable (hx.summable.mul_left (C ^ 2))
        change ‖m i * x i‖ ^ 2 ≤ C ^ 2 * ‖x i‖ ^ 2
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2) (sq_nonneg _)
      nlinarith [norm_nonneg y, mul_nonneg hC (norm_nonneg x)]

private theorem lpDiagMultiplier_apply {ι : Type*} (m : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, ‖m i‖ ≤ C) (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    lpDiagMultiplier m hC hm x i = m i * x i := rfl

private theorem norm_lpDiagMultiplier_le {ι : Type*} (m : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, ‖m i‖ ≤ C) (x : lp (fun _ : ι ↦ ℂ) 2) :
    ‖lpDiagMultiplier m hC hm x‖ ≤ C * ‖x‖ :=
  (ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hC _) (norm_nonneg x))

private def conjLpDiagMultiplier {ι H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (e₁ : H₁ ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (e₂ : H₂ ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (m : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C) :
    H₁ →L[ℂ] H₂ :=
  (e₂.symm.toLinearIsometry.toContinuousLinearMap).comp
    ((lpDiagMultiplier m hC hm).comp e₁.toLinearIsometry.toContinuousLinearMap)

private theorem norm_conjLpDiagMultiplier_le {ι H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (e₁ : H₁ ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (e₂ : H₂ ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (m : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C) (x : H₁) :
    ‖conjLpDiagMultiplier e₁ e₂ m hC hm x‖ ≤ C * ‖x‖ := by
  change ‖e₂.symm (lpDiagMultiplier m hC hm (e₁ x))‖ ≤ _
  rw [e₂.symm.norm_map]
  exact (norm_lpDiagMultiplier_le m hC hm (e₁ x)).trans_eq (by rw [e₁.norm_map])

/-! ### 1. Riesz Order-Shift Isometry, Sesquilinear Duality Pairing, and Riesz Identification -/

section RieszDuality

/-- **Riesz order-shift isometry** `H^s(𝕋_L^d) ≃ₗᵢ[ℂ] H^t(𝕋_L^d)` multiplying each Fourier
coefficient `u.coeff k` by `(1 + freqSq L k) ^ ((s - t) / 2)`. -/
def periodicBoxRieszShift {d : ℕ} (L : Fin d → ℝ) (s t : ℝ) :
    PeriodicBox.PeriodicBoxSobolev L s ≃ₗᵢ[ℂ] PeriodicBox.PeriodicBoxSobolev L t :=
  (PeriodicBox.toℓ2ₗᵢ (L := L) (s := s)).trans (PeriodicBox.toℓ2ₗᵢ (L := L) (s := t)).symm

/-- Fourier coefficients of `periodicBoxRieszShift L s t u`. -/
@[simp] theorem coeff_periodicBoxRieszShift {d : ℕ} (L : Fin d → ℝ) (s t : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (periodicBoxRieszShift L s t u).coeff k =
      (((1 + PeriodicBox.freqSq L k) ^ ((s - t) / 2) : ℝ) : ℂ) * u.coeff k := by
  change ((PeriodicBox.toℓ2ₗᵢ (L := L) (s := t)).symm (PeriodicBox.toℓ2ₗᵢ u)).coeff k = _
  rw [PeriodicBox.toℓ2ₗᵢ_symm_apply, PeriodicBox.toℓ2ₗᵢ_apply, PeriodicBox.ofℓ2_coeff,
    PeriodicBox.toℓ2_apply, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    normWeight_inv_mul_normWeight]

/-- Fourier coefficients of `(periodicBoxRieszShift L s t).symm v`. -/
@[simp] theorem coeff_periodicBoxRieszShift_symm {d : ℕ} (L : Fin d → ℝ) (s t : ℝ)
    (v : PeriodicBox.PeriodicBoxSobolev L t) (k : Fin d → ℤ) :
    ((periodicBoxRieszShift L s t).symm v).coeff k =
      (((1 + PeriodicBox.freqSq L k) ^ ((t - s) / 2) : ℝ) : ℂ) * v.coeff k := by
  change ((PeriodicBox.toℓ2ₗᵢ (L := L) (s := s)).symm (PeriodicBox.toℓ2ₗᵢ v)).coeff k = _
  rw [PeriodicBox.toℓ2ₗᵢ_symm_apply, PeriodicBox.toℓ2ₗᵢ_apply, PeriodicBox.ofℓ2_coeff,
    PeriodicBox.toℓ2_apply, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    normWeight_inv_mul_normWeight]

/-- The Riesz order shift of order `0` is the identity map. -/
theorem periodicBoxRieszShift_refl {d : ℕ} (L : Fin d → ℝ) (s : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev L s) :
    periodicBoxRieszShift L s s u = u := by
  apply PeriodicBox.coeff_injective
  ext k
  simp

/-- Composition law for Riesz order shifts: shifting `s → t` then `t → r` equals shifting
`s → r`. -/
theorem periodicBoxRieszShift_trans {d : ℕ} (L : Fin d → ℝ) (s t r : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev L s) :
    periodicBoxRieszShift L t r (periodicBoxRieszShift L s t u) =
      periodicBoxRieszShift L s r u := by
  apply PeriodicBox.coeff_injective
  ext k
  simp only [coeff_periodicBoxRieszShift, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [← Real.rpow_add (one_add_freqSq_pos L k)]
  congr 1
  ring

/-- Canonical sesquilinear **duality pairing** `H^s(𝕋_L^d) × H^{-s}(𝕋_L^d) → ℂ`, defined by
`⟪u, periodicBoxRieszShift L (-s) s v⟫_ℂ` (conjugate-linear in `u` and `ℂ`-linear in `v`). -/
def posNegSobolevDualPairing {d : ℕ} {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBox.PeriodicBoxSobolev L s) (v : PeriodicBox.PeriodicBoxSobolev L (-s)) : ℂ :=
  ⟪u, periodicBoxRieszShift L (-s) s v⟫_ℂ

/-- Inner-product expression for `posNegSobolevDualPairing`. -/
theorem posNegSobolevDualPairing_eq_inner {d : ℕ} {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBox.PeriodicBoxSobolev L s) (v : PeriodicBox.PeriodicBoxSobolev L (-s)) :
    posNegSobolevDualPairing u v = ⟪u, periodicBoxRieszShift L (-s) s v⟫_ℂ := by rfl

/-- Unconditional Fourier series expansion of `posNegSobolevDualPairing u v`. -/
theorem hasSum_posNegSobolevDualPairing {d : ℕ} {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBox.PeriodicBoxSobolev L s) (v : PeriodicBox.PeriodicBoxSobolev L (-s)) :
    HasSum
      (fun k : Fin d → ℤ ↦ (PeriodicBox.boxVol L : ℂ) * starRingEnd ℂ (u.coeff k) * v.coeff k)
      (posNegSobolevDualPairing u v) := by
  rw [posNegSobolevDualPairing_eq_inner]
  refine (PeriodicBox.hasSum_inner u (periodicBoxRieszShift L (-s) s v)).congr_fun fun k ↦ ?_
  rw [coeff_periodicBoxRieszShift]
  have hpow : (1 + PeriodicBox.freqSq L k) ^ s *
      (1 + PeriodicBox.freqSq L k) ^ ((-s - s) / 2) = 1 := by
    rw [← Real.rpow_add (one_add_freqSq_pos L k), show s + (-s - s) / 2 = 0 by ring,
      Real.rpow_zero]
  have hpowC : (((1 + PeriodicBox.freqSq L k) ^ s : ℝ) : ℂ) *
      (((1 + PeriodicBox.freqSq L k) ^ ((-s - s) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hpow, Complex.ofReal_one]
  symm
  push_cast
  linear_combination
    (PeriodicBox.boxVol L : ℂ) * starRingEnd ℂ (u.coeff k) * v.coeff k * hpowC

/-- Infinite-series formula for `posNegSobolevDualPairing u v`. -/
theorem posNegSobolevDualPairing_eq_tsum {d : ℕ} {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBox.PeriodicBoxSobolev L s) (v : PeriodicBox.PeriodicBoxSobolev L (-s)) :
    posNegSobolevDualPairing u v =
      ∑' k : Fin d → ℤ, (PeriodicBox.boxVol L : ℂ) * starRingEnd ℂ (u.coeff k) * v.coeff k :=
  (hasSum_posNegSobolevDualPairing u v).tsum_eq.symm

/-- Conjugate-symmetry of the `H^s × H^{-s}` duality pairing. -/
theorem posNegSobolevDualPairing_conj_symm {d : ℕ} {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBox.PeriodicBoxSobolev L s) (v : PeriodicBox.PeriodicBoxSobolev L (-s)) :
    starRingEnd ℂ (posNegSobolevDualPairing u v) =
      posNegSobolevDualPairing v (periodicBoxRieszShift L s (-(-s)) u) := by
  rw [posNegSobolevDualPairing_eq_inner, posNegSobolevDualPairing_eq_inner, inner_conj_symm]
  have hinner := (periodicBoxRieszShift L (-s) s).inner_map_map v
    (periodicBoxRieszShift L (-(-s)) (-s) (periodicBoxRieszShift L s (-(-s)) u))
  rw [periodicBoxRieszShift_trans, periodicBoxRieszShift_trans,
    periodicBoxRieszShift_refl] at hinner
  exact hinner

/-- Left zero law for `posNegSobolevDualPairing`. -/
@[simp] theorem posNegSobolevDualPairing_zero_left {d : ℕ} {L : Fin d → ℝ} {s : ℝ}
    (v : PeriodicBox.PeriodicBoxSobolev L (-s)) :
    posNegSobolevDualPairing (0 : PeriodicBox.PeriodicBoxSobolev L s) v = 0 := by
  rw [posNegSobolevDualPairing_eq_inner, inner_zero_left]

/-- Right zero law for `posNegSobolevDualPairing`. -/
@[simp] theorem posNegSobolevDualPairing_zero_right {d : ℕ} {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBox.PeriodicBoxSobolev L s) :
    posNegSobolevDualPairing u (0 : PeriodicBox.PeriodicBoxSobolev L (-s)) = 0 := by
  rw [posNegSobolevDualPairing_eq_inner, map_zero, inner_zero_right]

/-- Left additivity of `posNegSobolevDualPairing`. -/
theorem posNegSobolevDualPairing_add_left {d : ℕ} {L : Fin d → ℝ} {s : ℝ}
    (u₁ u₂ : PeriodicBox.PeriodicBoxSobolev L s) (v : PeriodicBox.PeriodicBoxSobolev L (-s)) :
    posNegSobolevDualPairing (u₁ + u₂) v =
      posNegSobolevDualPairing u₁ v + posNegSobolevDualPairing u₂ v := by
  rw [posNegSobolevDualPairing_eq_inner, inner_add_left]; rfl

/-- Right additivity of `posNegSobolevDualPairing`. -/
theorem posNegSobolevDualPairing_add_right {d : ℕ} {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBox.PeriodicBoxSobolev L s) (v₁ v₂ : PeriodicBox.PeriodicBoxSobolev L (-s)) :
    posNegSobolevDualPairing u (v₁ + v₂) =
      posNegSobolevDualPairing u v₁ + posNegSobolevDualPairing u v₂ := by
  rw [posNegSobolevDualPairing_eq_inner, map_add, inner_add_right]; rfl

/-- Left conjugate-homogeneity of `posNegSobolevDualPairing`. -/
theorem posNegSobolevDualPairing_smul_left {d : ℕ} {L : Fin d → ℝ} {s : ℝ}
    (c : ℂ) (u : PeriodicBox.PeriodicBoxSobolev L s)
    (v : PeriodicBox.PeriodicBoxSobolev L (-s)) :
    posNegSobolevDualPairing (c • u) v = starRingEnd ℂ c * posNegSobolevDualPairing u v := by
  rw [posNegSobolevDualPairing_eq_inner, inner_smul_left]; rfl

/-- Right `ℂ`-homogeneity of `posNegSobolevDualPairing`. -/
theorem posNegSobolevDualPairing_smul_right {d : ℕ} {L : Fin d → ℝ} {s : ℝ}
    (c : ℂ) (u : PeriodicBox.PeriodicBoxSobolev L s)
    (v : PeriodicBox.PeriodicBoxSobolev L (-s)) :
    posNegSobolevDualPairing u (c • v) = c * posNegSobolevDualPairing u v := by
  rw [posNegSobolevDualPairing_eq_inner, map_smul, inner_smul_right]; rfl

/-- **Sharp Cauchy–Schwarz bound** for the `H^s × H^{-s}` duality pairing:
`‖posNegSobolevDualPairing u v‖ ≤ ‖u‖ * ‖v‖`. -/
theorem norm_posNegSobolevDualPairing_le {d : ℕ} {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBox.PeriodicBoxSobolev L s) (v : PeriodicBox.PeriodicBoxSobolev L (-s)) :
    ‖posNegSobolevDualPairing u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [posNegSobolevDualPairing_eq_inner]
  exact (norm_inner_le_norm u (periodicBoxRieszShift L (-s) s v)).trans_eq
    (by rw [(periodicBoxRieszShift L (-s) s).norm_map])

/-- **Sharpness of the duality pairing**: pairing `u ∈ H^s` with its Riesz dual
`periodicBoxRieszShift L s (-s) u ∈ H^{-s}` recovers `‖u‖²`. -/
theorem posNegSobolevDualPairing_sharp {d : ℕ} {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBox.PeriodicBoxSobolev L s) :
    posNegSobolevDualPairing u (periodicBoxRieszShift L s (-s) u) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [posNegSobolevDualPairing_eq_inner, periodicBoxRieszShift_trans, periodicBoxRieszShift_refl,
    inner_self_eq_norm_sq_to_K]
  simp

/-- Conjugate-linear isometric Riesz identification
`H^{-s}(𝕋_L^d) ≃ₗᵢ⋆[ℂ] StrongDual ℂ (H^s(𝕋_L^d))`, mapping `v` to
`u ↦ ⟪periodicBoxRieszShift L (-s) s v, u⟫_ℂ = starRingEnd ℂ (posNegSobolevDualPairing u v)`. -/
def periodicBoxDualSesquilinearEquiv {d : ℕ} (L : Fin d → ℝ) (s : ℝ) :
    PeriodicBox.PeriodicBoxSobolev L (-s) ≃ₗᵢ⋆[ℂ]
      StrongDual ℂ (PeriodicBox.PeriodicBoxSobolev L s) :=
  (periodicBoxRieszShift L (-s) s).trans
    (InnerProductSpace.toDual ℂ (PeriodicBox.PeriodicBoxSobolev L s))

/-- Evaluation formula for `periodicBoxDualSesquilinearEquiv`. -/
@[simp] theorem periodicBoxDualSesquilinearEquiv_apply {d : ℕ} (L : Fin d → ℝ) (s : ℝ)
    (v : PeriodicBox.PeriodicBoxSobolev L (-s)) (u : PeriodicBox.PeriodicBoxSobolev L s) :
    periodicBoxDualSesquilinearEquiv L s v u = starRingEnd ℂ (posNegSobolevDualPairing u v) := by
  change (InnerProductSpace.toDual ℂ (PeriodicBox.PeriodicBoxSobolev L s)
    (periodicBoxRieszShift L (-s) s v)) u = _
  rw [InnerProductSpace.toDual_apply_apply, posNegSobolevDualPairing_eq_inner, inner_conj_symm]

private def periodicBoxConjEquiv {d : ℕ} (L : Fin d → ℝ) (s : ℝ) :
    PeriodicBox.PeriodicBoxSobolev L s ≃ₗᵢ⋆[ℂ] PeriodicBox.PeriodicBoxSobolev L s where
  toFun := PeriodicBox.conj
  map_add' := PeriodicBox.conj_add
  map_smul' := PeriodicBox.conj_smul
  invFun := PeriodicBox.conj
  left_inv := PeriodicBox.conj_conj
  right_inv := PeriodicBox.conj_conj
  norm_map' := PeriodicBox.norm_conj

/-- `ℂ`-linear isometric Riesz identification
`H^{-s}(𝕋_L^d) ≃ₗᵢ[ℂ] StrongDual ℂ (H^s(𝕋_L^d))`, obtained by composing complex conjugation
`PeriodicBox.conj` with `periodicBoxDualSesquilinearEquiv`. -/
def periodicBoxDualLinearEquiv {d : ℕ} (L : Fin d → ℝ) (s : ℝ) :
    PeriodicBox.PeriodicBoxSobolev L (-s) ≃ₗᵢ[ℂ]
      StrongDual ℂ (PeriodicBox.PeriodicBoxSobolev L s) :=
  (periodicBoxConjEquiv L (-s)).trans (periodicBoxDualSesquilinearEquiv L s)

/-- Evaluation formula for `periodicBoxDualLinearEquiv`. -/
@[simp] theorem periodicBoxDualLinearEquiv_apply {d : ℕ} (L : Fin d → ℝ) (s : ℝ)
    (v : PeriodicBox.PeriodicBoxSobolev L (-s)) (u : PeriodicBox.PeriodicBoxSobolev L s) :
    periodicBoxDualLinearEquiv L s v u =
      starRingEnd ℂ (posNegSobolevDualPairing u (PeriodicBox.conj v)) := by
  change periodicBoxDualSesquilinearEquiv L s (PeriodicBox.conj v) u = _
  rw [periodicBoxDualSesquilinearEquiv_apply]

end RieszDuality

/-! ### 2. Real `PeriodicNegSobolev` Embedding and Cross-Stack Pairing Consistency -/

section NegEmbedding

private theorem memℓp_periodicNegSobolevToBox {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] (s : ℝ)
    (u : PeriodicNegSobolev d L s) :
    Memℓp (fun k : Fin d → ℤ ↦
      PeriodicBox.normWeight (fun _ : Fin d ↦ L) (-s) k •
        (⟨u.cosCoeff k, u.sinCoeff k⟩ : ℂ)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine (u.hasSum_norm_sq.summable).congr fun k ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (PeriodicBox.normWeight_nonneg _ _ _), mul_pow,
    PeriodicBox.normWeight_sq, boxVol_const_of_pos hL.out, freqSq_const_of_pos hL.out,
    Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem normWeight_cancel_complex {d : ℕ} (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ)
    (z : ℂ) :
    ((PeriodicBox.normWeight L s k : ℂ)⁻¹) *
      (PeriodicBox.normWeight L s k • z) = z := by
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (PeriodicBox.normWeight_pos L s k).ne', Complex.ofReal_one, one_mul]

/-- Canonical `ℝ`-linear isometric embedding of the real zero-mean negative-order Sobolev space
`PeriodicNegSobolev d L s` ($\dot{H}^{-s}_{\mathrm{per}}(\mathbb{T}_L^d; \mathbb{R})$) into the
complex periodic-box Sobolev space `PeriodicBox.PeriodicBoxSobolev (fun _ ↦ L) (-s)`, sending
`u` to the Fourier coefficient sequence `k ↦ ⟨u.cosCoeff k, u.sinCoeff k⟩`. -/
def periodicNegSobolevToBox (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (s : ℝ) :
    PeriodicNegSobolev d L s →ₗᵢ[ℝ] PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) (-s) where
  toFun u := PeriodicBox.ofℓ2 ⟨fun k ↦
    PeriodicBox.normWeight (fun _ : Fin d ↦ L) (-s) k • (⟨u.cosCoeff k, u.sinCoeff k⟩ : ℂ),
    memℓp_periodicNegSobolevToBox s u⟩
  map_add' u v := by
    apply PeriodicBox.coeff_injective
    ext k
    simp only [PeriodicBox.add_coeff, PeriodicBox.ofℓ2_coeff]
    rw [normWeight_cancel_complex, normWeight_cancel_complex, normWeight_cancel_complex]
    exact Complex.ext (PeriodicNegSobolev.add_cosCoeff u v k)
      (PeriodicNegSobolev.add_sinCoeff u v k)
  map_smul' c u := by
    apply PeriodicBox.coeff_injective
    ext k
    simp only [RingHom.id_apply, PeriodicBox.real_smul_coeff, PeriodicBox.ofℓ2_coeff]
    rw [normWeight_cancel_complex, normWeight_cancel_complex]
    exact Complex.ext (by simp [PeriodicNegSobolev.smul_cosCoeff])
      (by simp [PeriodicNegSobolev.smul_sinCoeff])
  norm_map' u := by
    let w : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) (-s) :=
      PeriodicBox.ofℓ2 ⟨fun k ↦
        PeriodicBox.normWeight (fun _ : Fin d ↦ L) (-s) k • (⟨u.cosCoeff k, u.sinCoeff k⟩ : ℂ),
        memℓp_periodicNegSobolevToBox s u⟩
    have hsq : ‖w‖ ^ 2 = ‖u‖ ^ 2 := by
      refine (PeriodicBox.hasSum_norm_sq w).unique (u.hasSum_norm_sq.congr_fun fun k ↦ ?_)
      have hw : w.coeff k = ⟨u.cosCoeff k, u.sinCoeff k⟩ := by
        dsimp only [w]
        rw [PeriodicBox.ofℓ2_coeff]
        exact normWeight_cancel_complex _ _ _ _
      rw [hw, boxVol_const_of_pos hL.out, freqSq_const_of_pos hL.out,
        Complex.sq_norm, Complex.normSq_apply]
      ring
    change ‖w‖ = ‖u‖
    nlinarith [norm_nonneg u, norm_nonneg w]

/-- Fourier coefficient formula for `periodicNegSobolevToBox`. -/
@[simp] theorem coeff_periodicNegSobolevToBox {d : ℕ} {L : ℝ} [Fact (0 < L)] (s : ℝ)
    (u : PeriodicNegSobolev d L s) (k : Fin d → ℤ) :
    (periodicNegSobolevToBox d L s u).coeff k = (⟨u.cosCoeff k, u.sinCoeff k⟩ : ℂ) := by
  change (PeriodicBox.ofℓ2 (L := fun _ : Fin d ↦ L) (s := -s) _).coeff k = _
  rw [PeriodicBox.ofℓ2_coeff]
  exact normWeight_cancel_complex _ _ _ _

/-- Norm preservation of `periodicNegSobolevToBox`. -/
theorem norm_periodicNegSobolevToBox {d : ℕ} {L : ℝ} [Fact (0 < L)] (s : ℝ)
    (u : PeriodicNegSobolev d L s) :
    ‖periodicNegSobolevToBox d L s u‖ = ‖u‖ :=
  (periodicNegSobolevToBox d L s).norm_map u

/-- **Consistency of real and complex duality pairings**: on real zero-mean distributions
`u ∈ PeriodicNegSobolev d L s` and `v ∈ PeriodicNegSobolev d L (-s)`, the complex sesquilinear
pairing `posNegSobolevDualPairing` agrees with the real pairing
`PeriodicNegSobolev.dualPairing u v`. -/
theorem posNegSobolevDualPairing_periodicNegSobolev {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}
    (u : PeriodicNegSobolev d L s) (v : PeriodicNegSobolev d L (-s)) :
    posNegSobolevDualPairing (periodicNegSobolevToBox d L s u)
      (periodicNegSobolevToBox d L (-s) v) =
      (PeriodicNegSobolev.dualPairing u v : ℂ) := by
  let z := posNegSobolevDualPairing (periodicNegSobolevToBox d L s u)
    (periodicNegSobolevToBox d L (-s) v)
  have hsumC := hasSum_posNegSobolevDualPairing (periodicNegSobolevToBox d L s u)
    (periodicNegSobolevToBox d L (-s) v)
  have hsumRe : HasSum
      (fun k : Fin d → ℤ ↦ L ^ d * (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k))
      z.re := (Complex.reCLM.hasSum hsumC).congr_fun fun k ↦ by
    simp only [Complex.reCLM_apply, coeff_periodicNegSobolevToBox, boxVol_const_of_pos hL.out,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hsumIm : HasSum
      (fun k : Fin d → ℤ ↦ L ^ d * (u.cosCoeff k * v.sinCoeff k - u.sinCoeff k * v.cosCoeff k))
      z.im := (Complex.imCLM.hasSum hsumC).congr_fun fun k ↦ by
    simp only [Complex.imCLM_apply, coeff_periodicNegSobolevToBox, boxVol_const_of_pos hL.out,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hImNeg : HasSum
      (fun k : Fin d → ℤ ↦ -(L ^ d * (u.cosCoeff k * v.sinCoeff k - u.sinCoeff k * v.cosCoeff k)))
      z.im := ((Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr hsumIm).congr_fun fun k ↦ by
    simp only [Function.comp_apply, Equiv.neg_apply, PeriodicNegSobolev.cosCoeff_neg,
      PeriodicNegSobolev.sinCoeff_neg]
    ring
  exact Complex.ext (hsumRe.unique (PeriodicNegSobolev.hasSum_dualPairing u v))
    (by have := hsumIm.neg.unique hImNeg; simp only [Complex.ofReal_im]; linarith)

private def torusSobolevToBoxAux (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    TorusSobolev d L m ≃ₗᵢ[ℂ] PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) (m : ℝ) :=
  (torusSobolevToWeightedL2 d L m).trans
    (PeriodicBox.toℓ2ₗᵢ (L := fun _ : Fin d ↦ L) (s := (m : ℝ))).symm

private theorem coeff_torusSobolevToBoxAux {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (u : TorusSobolev d L m) (k : Fin d → ℤ) :
    (torusSobolevToBoxAux d L m u).coeff k = mFourierCoeff u.val k := by
  change ((PeriodicBox.toℓ2ₗᵢ (L := fun _ : Fin d ↦ L) (s := (m : ℝ))).symm
    (torusSobolevToWeightedL2 d L m u)).coeff k = _
  rw [PeriodicBox.toℓ2ₗᵢ_symm_apply, PeriodicBox.ofℓ2_coeff, torusSobolevToWeightedL2_apply,
    ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, normWeight_const_nat hL.out m k,
    inv_mul_cancel₀ (PeriodicSobolev.modeScale_pos hL.out m k).ne', Complex.ofReal_one, one_mul]

private theorem mFourierCoeff_torusSobolevToBoxAux_symm {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {m : ℕ} (v : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) (m : ℝ)) (k : Fin d → ℤ) :
    mFourierCoeff ((torusSobolevToBoxAux d L m).symm v).val k = v.coeff k := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (coeff_torusSobolevToBoxAux ((torusSobolevToBoxAux d L m).symm v) k).symm

/-- Canonical sesquilinear **duality pairing** between `u : TorusSobolev d L m`
($H^m(\mathbb{T}_L^d; \mathbb{C})$) and a negative-order distribution
`v : PeriodicBox.PeriodicBoxSobolev (fun _ ↦ L) (-m)`. -/
def torusSobolevNegBoxDualPairing {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : TorusSobolev d L m)
    (v : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) (-(m : ℝ))) : ℂ :=
  posNegSobolevDualPairing (torusSobolevToBoxAux d L m u) v

/-- Unconditional Fourier series expansion of `torusSobolevNegBoxDualPairing u v`. -/
theorem hasSum_torusSobolevNegBoxDualPairing {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (u : TorusSobolev d L m)
    (v : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) (-(m : ℝ))) :
    HasSum
      (fun k : Fin d → ℤ ↦
        (L ^ d : ℂ) * starRingEnd ℂ (mFourierCoeff u.val k) * v.coeff k)
      (torusSobolevNegBoxDualPairing u v) := by
  refine (hasSum_posNegSobolevDualPairing (torusSobolevToBoxAux d L m u) v).congr_fun fun k ↦ ?_
  rw [boxVol_const_of_pos hL.out, coeff_torusSobolevToBoxAux]
  simp

/-- Sharp Cauchy–Schwarz bound for `torusSobolevNegBoxDualPairing`:
`‖torusSobolevNegBoxDualPairing u v‖ ≤ ‖u‖ * ‖v‖`. -/
theorem norm_torusSobolevNegBoxDualPairing_le {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : TorusSobolev d L m)
    (v : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin d ↦ L) (-(m : ℝ))) :
    ‖torusSobolevNegBoxDualPairing u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [torusSobolevNegBoxDualPairing]
  exact (norm_posNegSobolevDualPairing_le (torusSobolevToBoxAux d L m u) v).trans_eq
    (by rw [(torusSobolevToBoxAux d L m).norm_map])

end NegEmbedding

/-! ### 3. Sobolev Interpolation Inequalities Across All Bridged Carriers -/

section Interpolation

/-- **Sobolev interpolation inequality** on `PeriodicBox.PeriodicBoxSobolev`: for
`s = θ s₀ + (1 - θ) s₁` with `θ ∈ [0, 1]` and `s₀ ≤ s₁`,
`‖u‖_{H^s} ≤ ‖u‖_{H^{s₀}}^θ * ‖u‖_{H^{s₁}}^{1 - θ}`. -/
theorem periodicBox_sobolev_interpolation {d : ℕ} {L : Fin d → ℝ} {s₀ s s₁ θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs : s = θ * s₀ + (1 - θ) * s₁) (hs₀ : s₀ ≤ s₁)
    (u : PeriodicBox.PeriodicBoxSobolev L s₁) :
    ‖PeriodicBox.inclusion (by nlinarith : s ≤ s₁) u‖ ≤
      ‖PeriodicBox.inclusion hs₀ u‖ ^ θ * ‖u‖ ^ (1 - θ) := by
  have h := PeriodicBox.norm_interpolation (r := s₀) (t := s) (s := s₁) (θ := 1 - θ)
    (by linarith) (by linarith) (by linarith) u hs₀ (by nlinarith)
  simpa only [sub_sub_cancel] using h

/-- **Symmetric Sobolev interpolation inequality** on `PeriodicBox.PeriodicBoxSobolev`: for
arbitrary `s₀, s₁ : ℝ` and `s = θ s₀ + (1 - θ) s₁` with `θ ∈ [0, 1]`,
`‖u‖_{H^s} ≤ ‖u‖_{H^{s₀}}^θ * ‖u‖_{H^{s₁}}^{1 - θ}` for all `u ∈ H^{\max(s₀, s₁)}`. -/
theorem periodicBox_sobolev_interpolation_symm {d : ℕ} {L : Fin d → ℝ} {s₀ s s₁ θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs : s = θ * s₀ + (1 - θ) * s₁)
    (u : PeriodicBox.PeriodicBoxSobolev L (max s₀ s₁)) :
    ‖PeriodicBox.inclusion (by
        have h0 : s₀ ≤ max s₀ s₁ := le_max_left s₀ s₁
        have h1 : s₁ ≤ max s₀ s₁ := le_max_right s₀ s₁
        nlinarith : s ≤ max s₀ s₁) u‖ ≤
      ‖PeriodicBox.inclusion (le_max_left s₀ s₁) u‖ ^ θ *
        ‖PeriodicBox.inclusion (le_max_right s₀ s₁) u‖ ^ (1 - θ) := by
  rcases le_total s₀ s₁ with h | h
  · let v : PeriodicBox.PeriodicBoxSobolev L s₁ :=
      PeriodicBox.inclusion (le_of_eq (max_eq_right h).symm) u
    have hv := periodicBox_sobolev_interpolation hθ0 hθ1 hs h v
    simpa only [v, PeriodicBox.inclusion_comp] using hv
  · let v : PeriodicBox.PeriodicBoxSobolev L s₀ :=
      PeriodicBox.inclusion (le_of_eq (max_eq_left h).symm) u
    have hv := periodicBox_sobolev_interpolation (s₀ := s₁) (s := s) (s₁ := s₀) (θ := 1 - θ)
      (by linarith) (by linarith) (by linarith) h v
    simpa only [v, PeriodicBox.inclusion_comp, sub_sub_cancel, mul_comm] using hv

/-- **Sobolev interpolation inequality** on `TorusSobolev d L m`
($H^m(\mathbb{T}_L^d; \mathbb{C})$): for `m = θ m₀ + (1 - θ) m₁` with `θ ∈ [0, 1]` and
`m₀ ≤ m₁`, `‖u‖_{H^m} ≤ ‖u‖_{H^{m₀}}^θ * ‖u‖_{H^{m₁}}^{1 - θ}`. -/
theorem torusSobolev_interpolation {d : ℕ} {L : ℝ} [Fact (0 < L)] {m₀ m m₁ : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hm : (m : ℝ) = θ * (m₀ : ℝ) + (1 - θ) * (m₁ : ℝ))
    (hm₀ : m₀ ≤ m₁) (hm₁ : m ≤ m₁) (u : TorusSobolev d L m₁) :
    ‖TorusSobolev.toLower hm₁ u‖ ≤ ‖TorusSobolev.toLower hm₀ u‖ ^ θ * ‖u‖ ^ (1 - θ) := by
  have hcomm : ∀ {k : ℕ} (hk : k ≤ m₁),
      torusSobolevToBoxAux d L k (TorusSobolev.toLower hk u) =
        PeriodicBox.inclusion (Nat.cast_le.mpr hk) (torusSobolevToBoxAux d L m₁ u) := by
    intro k hk
    apply PeriodicBox.coeff_injective
    ext ξ
    rw [coeff_torusSobolevToBoxAux, PeriodicBox.inclusion_coeff, coeff_torusSobolevToBoxAux,
      TorusSobolev.val_toLower]
  have hbox := periodicBox_sobolev_interpolation hθ0 hθ1 hm (Nat.cast_le.mpr hm₀)
    (torusSobolevToBoxAux d L m₁ u)
  rw [← (torusSobolevToBoxAux d L m).norm_map, hcomm hm₁,
    ← (torusSobolevToBoxAux d L m₀).norm_map, hcomm hm₀,
    ← (torusSobolevToBoxAux d L m₁).norm_map]
  exact hbox

/-- **Sobolev interpolation inequality** on real `PeriodicSobolev d L m`
($H^m(\mathbb{T}_L^d; \mathbb{R})$): for `m = θ m₀ + (1 - θ) m₁` with `θ ∈ [0, 1]` and
`m₀ ≤ m₁`, `‖u‖_{H^m} ≤ ‖u‖_{H^{m₀}}^θ * ‖u‖_{H^{m₁}}^{1 - θ}`. -/
theorem periodicSobolev_interpolation {d : ℕ} {L : ℝ} [Fact (0 < L)] {m₀ m m₁ : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hm : (m : ℝ) = θ * (m₀ : ℝ) + (1 - θ) * (m₁ : ℝ))
    (hm₀ : m₀ ≤ m₁) (hm₁ : m ≤ m₁) (u : PeriodicSobolev d L m₁) :
    ‖PeriodicSobolev.toLower hm₁ u‖ ≤ ‖PeriodicSobolev.toLower hm₀ u‖ ^ θ * ‖u‖ ^ (1 - θ) := by
  have h := torusSobolev_interpolation hθ0 hθ1 hm hm₀ hm₁ (periodicSobolevToTorus d L m₁ u)
  rw [periodicSobolevToTorus_toLower, periodicSobolevToTorus_toLower,
    (periodicSobolevToTorus d L m).norm_map, (periodicSobolevToTorus d L m₀).norm_map,
    (periodicSobolevToTorus d L m₁).norm_map] at h
  exact h

/-- **Sobolev interpolation inequality** on `PeriodicNegSobolev d L s`
($\dot{H}^{-s}_{\mathrm{per}}(\mathbb{T}_L^d; \mathbb{R})$): for `s = θ s₀ + (1 - θ) s₁` with
`θ ∈ [0, 1]` and `s₀ ≤ s₁`,
`‖u‖_{\dot{H}^{-s}} ≤ ‖u‖_{\dot{H}^{-s₀}}^θ * ‖u‖_{\dot{H}^{-s₁}}^{1 - θ}`. -/
theorem periodicNegSobolev_interpolation {d : ℕ} {L : ℝ} [Fact (0 < L)] {s₀ s s₁ θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs : s = θ * s₀ + (1 - θ) * s₁) (hs₀ : s₀ ≤ s₁)
    (u : PeriodicNegSobolev d L s₀) :
    ‖PeriodicNegSobolev.toLower (by nlinarith : s₀ ≤ s) u‖ ≤
      ‖u‖ ^ θ * ‖PeriodicNegSobolev.toLower hs₀ u‖ ^ (1 - θ) := by
  have hcomm : ∀ {r : ℝ} (hr : s₀ ≤ r),
      periodicNegSobolevToBox d L r (PeriodicNegSobolev.toLower hr u) =
        PeriodicBox.inclusion (neg_le_neg hr) (periodicNegSobolevToBox d L s₀ u) := by
    intro r hr
    apply PeriodicBox.coeff_injective
    ext k
    rw [coeff_periodicNegSobolevToBox, PeriodicBox.inclusion_coeff, coeff_periodicNegSobolevToBox,
      PeriodicNegSobolev.toLower_cosCoeff, PeriodicNegSobolev.toLower_sinCoeff]
  have hbox := periodicBox_sobolev_interpolation (s₀ := -s₁) (s := -s) (s₁ := -s₀) (θ := 1 - θ)
    (by linarith) (by linarith) (by linarith) (neg_le_neg hs₀)
    (periodicNegSobolevToBox d L s₀ u)
  rw [← (periodicNegSobolevToBox d L s).norm_map, hcomm (by nlinarith : s₀ ≤ s),
    ← (periodicNegSobolevToBox d L s₀).norm_map,
    ← (periodicNegSobolevToBox d L s₁).norm_map, hcomm hs₀]
  simpa only [sub_sub_cancel] using hbox.trans_eq (mul_comm _ _)

/-- **Sobolev interpolation inequality** on `TauCeti.CircleSobolev s ℂ`: for
`s = θ s₀ + (1 - θ) s₁` with `θ ∈ [0, 1]` and `s₀ ≤ s₁`,
`‖a‖_{H^s} ≤ ‖a‖_{H^{s₀}}^θ * ‖a‖_{H^{s₁}}^{1 - θ}`. -/
theorem circleSobolev_interpolation {s₀ s s₁ θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs : s = θ * s₀ + (1 - θ) * s₁) (hs₀ : s₀ ≤ s₁)
    (a : TauCeti.CircleSobolev s₁ ℂ) :
    ‖TauCeti.CircleSobolev.inclusion (by nlinarith : s ≤ s₁) a‖ ≤
      ‖TauCeti.CircleSobolev.inclusion hs₀ a‖ ^ θ * ‖a‖ ^ (1 - θ) := by
  -- Step 1: handle endpoint interpolation weights `θ = 0` and `θ = 1`.
  have hsle : s ≤ s₁ := by nlinarith
  rcases eq_or_lt_of_le hθ0 with rfl | hθ0'
  · have hseq : s = s₁ := by linarith
    subst hseq
    have hEq : TauCeti.CircleSobolev.inclusion hsle a = a := by
      apply TauCeti.CircleSobolev.coeff_injective; ext n; simp
    rw [hEq, Real.rpow_zero, one_mul, sub_zero, Real.rpow_one]
  rcases eq_or_lt_of_le hθ1 with rfl | hθ1'
  · have hseq : s = s₀ := by linarith
    subst hseq
    rw [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
  -- Step 2: factor the mode-wise energy `w s n` as `(w s₀ n) ^ θ * (w s₁ n) ^ (1 - θ)`.
  have hpq : θ⁻¹.HolderConjugate (1 - θ)⁻¹ :=
    Real.holderConjugate_iff.2 ⟨one_lt_inv_iff₀.2 ⟨hθ0', hθ1'⟩, by
      rw [inv_inv, inv_inv]; ring⟩
  let w (q : ℝ) (n : ℤ) : ℝ := TauCeti.CircleSobolev.weight (2 * q) n * ‖a.coeff n‖ ^ 2
  have hw_nn (q : ℝ) (n : ℤ) : 0 ≤ w q n :=
    mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (sq_nonneg _)
  have hf_pow (n : ℤ) : (w s₀ n ^ θ) ^ θ⁻¹ = w s₀ n := by
    rw [← Real.rpow_mul (hw_nn s₀ n), mul_inv_cancel₀ hθ0'.ne', Real.rpow_one]
  have hg_pow (n : ℤ) : (w s₁ n ^ (1 - θ)) ^ (1 - θ)⁻¹ = w s₁ n := by
    rw [← Real.rpow_mul (hw_nn s₁ n), mul_inv_cancel₀ (by linarith), Real.rpow_one]
  have hfg (n : ℤ) : w s₀ n ^ θ * w s₁ n ^ (1 - θ) = w s n := by
    have hbase : 0 < 1 + |(n : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
    have hcn : 0 ≤ ‖a.coeff n‖ ^ 2 := sq_nonneg _
    have hcpow : (‖a.coeff n‖ ^ 2) ^ θ * (‖a.coeff n‖ ^ 2) ^ (1 - θ) = ‖a.coeff n‖ ^ 2 := by
      rcases eq_or_lt_of_le hcn with h0 | hpos
      · rw [← h0, Real.zero_rpow hθ0'.ne', zero_mul]
      · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
    dsimp only [w]
    rw [Real.mul_rpow (TauCeti.CircleSobolev.weight_nonneg _ _) hcn,
      Real.mul_rpow (TauCeti.CircleSobolev.weight_nonneg _ _) hcn,
      TauCeti.CircleSobolev.weight_def, TauCeti.CircleSobolev.weight_def,
      TauCeti.CircleSobolev.weight_def,
      ← Real.rpow_mul hbase.le, ← Real.rpow_mul hbase.le]
    calc
      (1 + |(n : ℝ)|) ^ (2 * s₀ * θ) * (‖a.coeff n‖ ^ 2) ^ θ *
          ((1 + |(n : ℝ)|) ^ (2 * s₁ * (1 - θ)) * (‖a.coeff n‖ ^ 2) ^ (1 - θ))
        = ((1 + |(n : ℝ)|) ^ (2 * s₀ * θ) * (1 + |(n : ℝ)|) ^ (2 * s₁ * (1 - θ))) *
            ((‖a.coeff n‖ ^ 2) ^ θ * (‖a.coeff n‖ ^ 2) ^ (1 - θ)) := by ring
      _ = (1 + |(n : ℝ)|) ^ (2 * s) * ‖a.coeff n‖ ^ 2 := by
            rw [hcpow, ← Real.rpow_add hbase, hs]; congr 2; ring
  -- Step 3: apply Hölder's inequality for infinite sums and take square roots.
  have hsum₀ : HasSum (fun n : ℤ ↦ (w s₀ n ^ θ) ^ θ⁻¹)
      (‖TauCeti.CircleSobolev.inclusion hs₀ a‖ ^ 2) := by
    simpa only [hf_pow, w, TauCeti.CircleSobolev.coeff_inclusion] using
      TauCeti.CircleSobolev.hasSum_norm_sq (TauCeti.CircleSobolev.inclusion hs₀ a)
  have hsum₁ : HasSum (fun n : ℤ ↦ (w s₁ n ^ (1 - θ)) ^ (1 - θ)⁻¹) (‖a‖ ^ 2) := by
    simpa only [hg_pow, w] using TauCeti.CircleSobolev.hasSum_norm_sq a
  have hsums : HasSum (fun n : ℤ ↦ w s₀ n ^ θ * w s₁ n ^ (1 - θ))
      (‖TauCeti.CircleSobolev.inclusion hsle a‖ ^ 2) := by
    simpa only [hfg, w, TauCeti.CircleSobolev.coeff_inclusion] using
      TauCeti.CircleSobolev.hasSum_norm_sq (TauCeti.CircleSobolev.inclusion hsle a)
  have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
    (fun n ↦ Real.rpow_nonneg (hw_nn s₀ n) _)
    (fun n ↦ Real.rpow_nonneg (hw_nn s₁ n) _)
    hsum₀.summable hsum₁.summable
  rw [hsums.tsum_eq, hsum₀.tsum_eq, hsum₁.tsum_eq, one_div, inv_inv, one_div, inv_inv] at hholder
  have hsq : ‖TauCeti.CircleSobolev.inclusion hsle a‖ ^ 2 ≤
      (‖TauCeti.CircleSobolev.inclusion hs₀ a‖ ^ θ * ‖a‖ ^ (1 - θ)) ^ 2 := by
    refine hholder.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ‖TauCeti.CircleSobolev.inclusion hs₀ a‖ 2,
      ← Real.rpow_natCast ‖a‖ 2, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast (‖TauCeti.CircleSobolev.inclusion hs₀ a‖ ^ θ) 2,
      ← Real.rpow_natCast (‖a‖ ^ (1 - θ)) 2, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_mul (norm_nonneg _)]
    simp [mul_comm]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end Interpolation

/-! ### 4. Fourier-Multiplier Boundedness Transfer Across All Bridged Carriers -/

section Multipliers

private theorem periodicBoxMultiplier_symbol_bound {d : ℕ} (L : Fin d → ℝ) (s t : ℝ)
    (μ : (Fin d → ℤ) → ℂ) {C : ℝ}
    (hμ : ∀ k, ‖μ k‖ ≤ C * (1 + PeriodicBox.freqSq L k) ^ ((s - t) / 2)) (k : Fin d → ℤ) :
    ‖μ k * (((1 + PeriodicBox.freqSq L k) ^ ((t - s) / 2) : ℝ) : ℂ)‖ ≤ C := by
  have hF : 0 < 1 + PeriodicBox.freqSq L k := one_add_freqSq_pos L k
  have hpos : 0 ≤ (1 + PeriodicBox.freqSq L k) ^ ((t - s) / 2) := Real.rpow_nonneg hF.le _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
  refine (mul_le_mul_of_nonneg_right (hμ k) hpos).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hF, show (s - t) / 2 + (t - s) / 2 = 0 by ring,
    Real.rpow_zero, mul_one]

/-- Bounded **Fourier multiplier operator** on `PeriodicBox.PeriodicBoxSobolev`: if
`‖μ k‖ ≤ C (1 + freqSq L k) ^ ((s - t) / 2)` for all `k`, then pointwise multiplication by `μ`
defines a bounded `ℂ`-linear operator `H^s(𝕋_L^d) →L[ℂ] H^t(𝕋_L^d)` of norm at most `C`. -/
def periodicBoxMultiplier {d : ℕ} (L : Fin d → ℝ) (s t : ℝ) (μ : (Fin d → ℤ) → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ k, ‖μ k‖ ≤ C * (1 + PeriodicBox.freqSq L k) ^ ((s - t) / 2)) :
    PeriodicBox.PeriodicBoxSobolev L s →L[ℂ] PeriodicBox.PeriodicBoxSobolev L t :=
  conjLpDiagMultiplier
    (PeriodicBox.toℓ2ₗᵢ (L := L) (s := s)) (PeriodicBox.toℓ2ₗᵢ (L := L) (s := t))
    (fun k ↦ μ k * (((1 + PeriodicBox.freqSq L k) ^ ((t - s) / 2) : ℝ) : ℂ))
    hC (periodicBoxMultiplier_symbol_bound L s t μ hμ)

/-- Fourier coefficients of `periodicBoxMultiplier L s t μ hC hμ u`. -/
@[simp] theorem coeff_periodicBoxMultiplier {d : ℕ} (L : Fin d → ℝ) (s t : ℝ)
    (μ : (Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ k, ‖μ k‖ ≤ C * (1 + PeriodicBox.freqSq L k) ^ ((s - t) / 2))
    (u : PeriodicBox.PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (periodicBoxMultiplier L s t μ hC hμ u).coeff k = μ k * u.coeff k := by
  change ((PeriodicBox.toℓ2ₗᵢ (L := L) (s := t)).symm
    (lpDiagMultiplier _ hC (periodicBoxMultiplier_symbol_bound L s t μ hμ)
      (PeriodicBox.toℓ2ₗᵢ u))).coeff k = _
  rw [PeriodicBox.toℓ2ₗᵢ_symm_apply, PeriodicBox.ofℓ2_coeff, lpDiagMultiplier_apply,
    PeriodicBox.toℓ2ₗᵢ_apply, PeriodicBox.toℓ2_apply, ← Complex.ofReal_inv]
  have hw : (((PeriodicBox.normWeight L t k)⁻¹ : ℝ) : ℂ) *
      ((PeriodicBox.normWeight L s k : ℝ) : ℂ) *
      (((1 + PeriodicBox.freqSq L k) ^ ((t - s) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, normWeight_inv_mul_normWeight,
      ← Real.rpow_add (one_add_freqSq_pos L k), show (s - t) / 2 + (t - s) / 2 = 0 by ring,
      Real.rpow_zero, Complex.ofReal_one]
  linear_combination μ k * u.coeff k * hw

/-- Pointwise norm bound for `periodicBoxMultiplier`. -/
theorem norm_periodicBoxMultiplier_le {d : ℕ} (L : Fin d → ℝ) (s t : ℝ) (μ : (Fin d → ℤ) → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ k, ‖μ k‖ ≤ C * (1 + PeriodicBox.freqSq L k) ^ ((s - t) / 2))
    (u : PeriodicBox.PeriodicBoxSobolev L s) :
    ‖periodicBoxMultiplier L s t μ hC hμ u‖ ≤ C * ‖u‖ :=
  norm_conjLpDiagMultiplier_le
    (PeriodicBox.toℓ2ₗᵢ (L := L) (s := s)) (PeriodicBox.toℓ2ₗᵢ (L := L) (s := t))
    _ hC (periodicBoxMultiplier_symbol_bound L s t μ hμ) u

/-- Operator norm bound for `periodicBoxMultiplier`. -/
theorem opNorm_periodicBoxMultiplier_le {d : ℕ} (L : Fin d → ℝ) (s t : ℝ) (μ : (Fin d → ℤ) → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ k, ‖μ k‖ ≤ C * (1 + PeriodicBox.freqSq L k) ^ ((s - t) / 2)) :
    ‖periodicBoxMultiplier L s t μ hC hμ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (norm_periodicBoxMultiplier_le L s t μ hC hμ)

private theorem torusSobolevMultiplier_box_bound {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {m₁ m₂ : ℕ} (μ : (Fin d → ℤ) → ℂ) {C : ℝ}
    (hμ : ∀ k, ‖μ k‖ ≤ C * (1 + periodicFreqSq L k) ^ (((m₁ : ℝ) - (m₂ : ℝ)) / 2))
    (k : Fin d → ℤ) :
    ‖μ k‖ ≤ C * (1 + PeriodicBox.freqSq (fun _ : Fin d ↦ L) k) ^ (((m₁ : ℝ) - (m₂ : ℝ)) / 2) := by
  rw [freqSq_const_of_pos hL.out]
  exact hμ k

/-- Bounded **Fourier multiplier operator** on `TorusSobolev`: if
`‖μ k‖ ≤ C (1 + periodicFreqSq L k) ^ ((m₁ - m₂) / 2)` for all `k`, then pointwise Fourier
multiplication by `μ` defines a bounded `ℂ`-linear operator
`TorusSobolev d L m₁ →L[ℂ] TorusSobolev d L m₂`. -/
def torusSobolevMultiplier (d : ℕ) (L : ℝ) [Fact (0 < L)] (m₁ m₂ : ℕ)
    (μ : (Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ k, ‖μ k‖ ≤ C * (1 + periodicFreqSq L k) ^ (((m₁ : ℝ) - (m₂ : ℝ)) / 2)) :
    TorusSobolev d L m₁ →L[ℂ] TorusSobolev d L m₂ :=
  ((torusSobolevToBoxAux d L m₂).symm.toLinearIsometry.toContinuousLinearMap).comp
    ((periodicBoxMultiplier (fun _ : Fin d ↦ L) (m₁ : ℝ) (m₂ : ℝ) μ hC
        (torusSobolevMultiplier_box_bound μ hμ)).comp
      (torusSobolevToBoxAux d L m₁).toLinearIsometry.toContinuousLinearMap)

/-- Fourier coefficients of `torusSobolevMultiplier`. -/
@[simp] theorem mFourierCoeff_torusSobolevMultiplier {d : ℕ} {L : ℝ} [Fact (0 < L)] {m₁ m₂ : ℕ}
    (μ : (Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ k, ‖μ k‖ ≤ C * (1 + periodicFreqSq L k) ^ (((m₁ : ℝ) - (m₂ : ℝ)) / 2))
    (u : TorusSobolev d L m₁) (k : Fin d → ℤ) :
    mFourierCoeff (torusSobolevMultiplier d L m₁ m₂ μ hC hμ u).val k =
      μ k * mFourierCoeff u.val k := by
  change mFourierCoeff ((torusSobolevToBoxAux d L m₂).symm
    (periodicBoxMultiplier _ _ _ μ hC (torusSobolevMultiplier_box_bound μ hμ)
      (torusSobolevToBoxAux d L m₁ u))).val k = _
  rw [mFourierCoeff_torusSobolevToBoxAux_symm, coeff_periodicBoxMultiplier,
    coeff_torusSobolevToBoxAux]

/-- Pointwise norm bound for `torusSobolevMultiplier`. -/
theorem norm_torusSobolevMultiplier_le {d : ℕ} {L : ℝ} [Fact (0 < L)] {m₁ m₂ : ℕ}
    (μ : (Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ k, ‖μ k‖ ≤ C * (1 + periodicFreqSq L k) ^ (((m₁ : ℝ) - (m₂ : ℝ)) / 2))
    (u : TorusSobolev d L m₁) :
    ‖torusSobolevMultiplier d L m₁ m₂ μ hC hμ u‖ ≤ C * ‖u‖ := by
  change ‖(torusSobolevToBoxAux d L m₂).symm
    (periodicBoxMultiplier _ _ _ μ hC (torusSobolevMultiplier_box_bound μ hμ)
      (torusSobolevToBoxAux d L m₁ u))‖ ≤ _
  rw [(torusSobolevToBoxAux d L m₂).symm.norm_map]
  exact (norm_periodicBoxMultiplier_le _ _ _ μ hC _ _).trans_eq
    (by rw [(torusSobolevToBoxAux d L m₁).norm_map])

private theorem torusSobolevMultiplier_mem_realSubspace {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {m₁ m₂ : ℕ} (μ : (Fin d → ℤ) → ℂ) (hherm : ∀ k, μ (-k) = star (μ k))
    {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ k, ‖μ k‖ ≤ C * (1 + periodicFreqSq L k) ^ (((m₁ : ℝ) - (m₂ : ℝ)) / 2))
    (u : PeriodicSobolev d L m₁) :
    torusSobolevMultiplier d L m₁ m₂ μ hC hμ (periodicSobolevToTorus d L m₁ u) ∈
      realTorusSobolevSubspace d L m₂ := by
  rw [mem_realTorusSobolevSubspace_iff_hermitian]
  intro k
  rw [mFourierCoeff_torusSobolevMultiplier, mFourierCoeff_torusSobolevMultiplier, hherm k,
    val_periodicSobolevToTorus, mFourierCoeff_ofRealPeriodicL2_neg hL.out, star_mul']

/-- Bounded **Fourier multiplier operator** on real `PeriodicSobolev`: if `μ` satisfies Hermitian
symmetry `μ (-k) = star (μ k)` and the order `(m₁ - m₂)` symbol bound
`‖μ k‖ ≤ C (1 + periodicFreqSq L k) ^ ((m₁ - m₂) / 2)`, then `μ` preserves real-valued functions
and defines a bounded `ℝ`-linear operator `PeriodicSobolev d L m₁ →L[ℝ] PeriodicSobolev d L m₂`. -/
def periodicSobolevMultiplier (d : ℕ) (L : ℝ) [Fact (0 < L)] (m₁ m₂ : ℕ)
    (μ : (Fin d → ℤ) → ℂ) (hherm : ∀ k, μ (-k) = star (μ k)) {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ k, ‖μ k‖ ≤ C * (1 + periodicFreqSq L k) ^ (((m₁ : ℝ) - (m₂ : ℝ)) / 2)) :
    PeriodicSobolev d L m₁ →L[ℝ] PeriodicSobolev d L m₂ :=
  LinearMap.mkContinuous
    ((torusSobolevRe d L m₂).toLinearMap.comp
      (((torusSobolevMultiplier d L m₁ m₂ μ hC hμ).restrictScalars ℝ).toLinearMap.comp
        (periodicSobolevToTorus d L m₁).toLinearMap))
    C fun u ↦ by
      set w := torusSobolevMultiplier d L m₁ m₂ μ hC hμ (periodicSobolevToTorus d L m₁ u)
      have him : imPeriodicL2 d L w.val = 0 :=
        (mem_realTorusSobolevSubspace_iff w).1
          (torusSobolevMultiplier_mem_realSubspace μ hherm hC hμ u)
      have him0 : torusSobolevIm d L m₂ w = 0 :=
        PeriodicSobolev.val_injective (by rw [val_torusSobolevIm, him]; rfl)
      have hpyth := norm_sq_torusSobolev_eq_re_add_im w
      rw [him0, norm_zero, zero_pow two_ne_zero, add_zero] at hpyth
      have hnorm : ‖torusSobolevRe d L m₂ w‖ = ‖w‖ := by
        nlinarith [norm_nonneg (torusSobolevRe d L m₂ w), norm_nonneg w]
      change ‖torusSobolevRe d L m₂ w‖ ≤ C * ‖u‖
      rw [hnorm]
      exact (norm_torusSobolevMultiplier_le μ hC hμ _).trans_eq
        (by rw [(periodicSobolevToTorus d L m₁).norm_map])

/-- Compatibility of `periodicSobolevMultiplier` with complexification `periodicSobolevToTorus`. -/
theorem periodicSobolevToTorus_periodicSobolevMultiplier {d : ℕ} {L : ℝ} [Fact (0 < L)]
    {m₁ m₂ : ℕ} (μ : (Fin d → ℤ) → ℂ) (hherm : ∀ k, μ (-k) = star (μ k)) {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ k, ‖μ k‖ ≤ C * (1 + periodicFreqSq L k) ^ (((m₁ : ℝ) - (m₂ : ℝ)) / 2))
    (u : PeriodicSobolev d L m₁) :
    periodicSobolevToTorus d L m₂ (periodicSobolevMultiplier d L m₁ m₂ μ hherm hC hμ u) =
      torusSobolevMultiplier d L m₁ m₂ μ hC hμ (periodicSobolevToTorus d L m₁ u) := by
  set w := torusSobolevMultiplier d L m₁ m₂ μ hC hμ (periodicSobolevToTorus d L m₁ u)
  apply TorusSobolev.val_injective
  rw [val_periodicSobolevToTorus]
  change ofRealPeriodicL2 d L (torusSobolevRe d L m₂ w).val = w.val
  rw [val_torusSobolevRe]
  have him : imPeriodicL2 d L w.val = 0 :=
    (mem_realTorusSobolevSubspace_iff w).1
      (torusSobolevMultiplier_mem_realSubspace μ hherm hC hμ u)
  simpa only [him, map_zero, smul_zero, add_zero] using ofRealPeriodicL2_re_add_I_im w.val

/-- Pointwise norm bound for `periodicSobolevMultiplier`. -/
theorem norm_periodicSobolevMultiplier_le {d : ℕ} {L : ℝ} [Fact (0 < L)] {m₁ m₂ : ℕ}
    (μ : (Fin d → ℤ) → ℂ) (hherm : ∀ k, μ (-k) = star (μ k)) {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ k, ‖μ k‖ ≤ C * (1 + periodicFreqSq L k) ^ (((m₁ : ℝ) - (m₂ : ℝ)) / 2))
    (u : PeriodicSobolev d L m₁) :
    ‖periodicSobolevMultiplier d L m₁ m₂ μ hherm hC hμ u‖ ≤ C * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hC _) (norm_nonneg u))

private theorem circleSobolevMultiplier_symbol_bound (s t : ℝ) (μ : ℤ → ℂ) {C : ℝ}
    (hμ : ∀ n, ‖μ n‖ ≤ C * TauCeti.CircleSobolev.weight (s - t) n) (n : ℤ) :
    ‖μ n * ((TauCeti.CircleSobolev.weight (t - s) n : ℝ) : ℂ)‖ ≤ C := by
  have hw := TauCeti.CircleSobolev.weight_nonneg (t - s) n
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_right (hμ n) hw).trans_eq ?_
  rw [mul_assoc, ← TauCeti.CircleSobolev.weight_add, show (s - t) + (t - s) = 0 by ring,
    TauCeti.CircleSobolev.weight_zero_left, mul_one]

/-- Bounded **Fourier multiplier operator** on `TauCeti.CircleSobolev`: if
`‖μ n‖ ≤ C * weight (s - t) n` for all `n : ℤ`, then pointwise Fourier multiplication by `μ`
defines a bounded `ℂ`-linear operator
`TauCeti.CircleSobolev s ℂ →L[ℂ] TauCeti.CircleSobolev t ℂ`. -/
def circleSobolevMultiplier (s t : ℝ) (μ : ℤ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ n, ‖μ n‖ ≤ C * TauCeti.CircleSobolev.weight (s - t) n) :
    TauCeti.CircleSobolev s ℂ →L[ℂ] TauCeti.CircleSobolev t ℂ :=
  conjLpDiagMultiplier
    (TauCeti.CircleSobolev.toℓ2ₗᵢ (s := s) (E := ℂ))
    (TauCeti.CircleSobolev.toℓ2ₗᵢ (s := t) (E := ℂ))
    (fun n ↦ μ n * ((TauCeti.CircleSobolev.weight (t - s) n : ℝ) : ℂ))
    hC (circleSobolevMultiplier_symbol_bound s t μ hμ)

/-- Fourier coefficients of `circleSobolevMultiplier`. -/
@[simp] theorem coeff_circleSobolevMultiplier (s t : ℝ) (μ : ℤ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ n, ‖μ n‖ ≤ C * TauCeti.CircleSobolev.weight (s - t) n)
    (a : TauCeti.CircleSobolev s ℂ) (n : ℤ) :
    (circleSobolevMultiplier s t μ hC hμ a).coeff n = μ n * a.coeff n := by
  change ((TauCeti.CircleSobolev.toℓ2ₗᵢ (s := t) (E := ℂ)).symm
    (lpDiagMultiplier _ hC (circleSobolevMultiplier_symbol_bound s t μ hμ)
      (TauCeti.CircleSobolev.toℓ2ₗᵢ a))).coeff n = _
  rw [TauCeti.CircleSobolev.coe_toℓ2ₗᵢ_symm, TauCeti.CircleSobolev.toℓ2_symm_apply,
    TauCeti.CircleSobolev.coeff_ofℓ2, lpDiagMultiplier_apply,
    TauCeti.CircleSobolev.coe_toℓ2ₗᵢ, TauCeti.CircleSobolev.toℓ2_apply,
    Complex.real_smul, Complex.real_smul]
  have hw : ((TauCeti.CircleSobolev.weight (-t) n : ℝ) : ℂ) *
      ((TauCeti.CircleSobolev.weight (t - s) n : ℝ) : ℂ) *
      ((TauCeti.CircleSobolev.weight s n : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← TauCeti.CircleSobolev.weight_add,
      ← TauCeti.CircleSobolev.weight_add, show -t + (t - s) + s = 0 by ring,
      TauCeti.CircleSobolev.weight_zero_left, Complex.ofReal_one]
  linear_combination μ n * a.coeff n * hw

/-- Pointwise norm bound for `circleSobolevMultiplier`. -/
theorem norm_circleSobolevMultiplier_le (s t : ℝ) (μ : ℤ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ n, ‖μ n‖ ≤ C * TauCeti.CircleSobolev.weight (s - t) n)
    (a : TauCeti.CircleSobolev s ℂ) :
    ‖circleSobolevMultiplier s t μ hC hμ a‖ ≤ C * ‖a‖ :=
  norm_conjLpDiagMultiplier_le
    (TauCeti.CircleSobolev.toℓ2ₗᵢ (s := s) (E := ℂ))
    (TauCeti.CircleSobolev.toℓ2ₗᵢ (s := t) (E := ℂ))
    _ hC (circleSobolevMultiplier_symbol_bound s t μ hμ) a

private def bourgainToℓ2Equiv (L s : ℝ) :
    MeasureTheory.PeriodicSobolev L s ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  { MeasureTheory.PeriodicSobolev.toℓ2 with
    norm_map' := MeasureTheory.PeriodicSobolev.norm_toℓ2 }

private theorem bourgainPeriodicSobolevMultiplier_symbol_bound (L s t : ℝ) (μ : ℤ → ℂ) {C : ℝ}
    (hμ : ∀ k, ‖μ k‖ ≤ C * MeasureTheory.scaledFreqWeight L (s - t) k) (k : ℤ) :
    ‖μ k * ((MeasureTheory.scaledFreqWeight L (t - s) k : ℝ) : ℂ)‖ ≤ C := by
  have hw := MeasureTheory.scaledFreqWeight_nonneg L (t - s) k
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_right (hμ k) hw).trans_eq ?_
  rw [mul_assoc, ← MeasureTheory.scaledFreqWeight_add_exp, show (s - t) + (t - s) = 0 by ring,
    MeasureTheory.scaledFreqWeight_zero_right, mul_one]

/-- Bounded **Fourier multiplier operator** on `MeasureTheory.PeriodicSobolev L s`: if
`‖μ k‖ ≤ C * scaledFreqWeight L (s - t) k` for all `k : ℤ`, then pointwise Fourier
multiplication by `μ` defines a bounded `ℂ`-linear operator
`MeasureTheory.PeriodicSobolev L s →L[ℂ] MeasureTheory.PeriodicSobolev L t`. -/
def bourgainPeriodicSobolevMultiplier (L s t : ℝ) (μ : ℤ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ k, ‖μ k‖ ≤ C * MeasureTheory.scaledFreqWeight L (s - t) k) :
    MeasureTheory.PeriodicSobolev L s →L[ℂ] MeasureTheory.PeriodicSobolev L t :=
  conjLpDiagMultiplier
    (bourgainToℓ2Equiv L s) (bourgainToℓ2Equiv L t)
    (fun k ↦ μ k * ((MeasureTheory.scaledFreqWeight L (t - s) k : ℝ) : ℂ))
    hC (bourgainPeriodicSobolevMultiplier_symbol_bound L s t μ hμ)

/-- Fourier coefficients of `bourgainPeriodicSobolevMultiplier`. -/
@[simp] theorem coeff_bourgainPeriodicSobolevMultiplier (L s t : ℝ) (μ : ℤ → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ k, ‖μ k‖ ≤ C * MeasureTheory.scaledFreqWeight L (s - t) k)
    (f : MeasureTheory.PeriodicSobolev L s) (k : ℤ) :
    (bourgainPeriodicSobolevMultiplier L s t μ hC hμ f).coeff k = μ k * f.coeff k := by
  let g := bourgainPeriodicSobolevMultiplier L s t μ hC hμ f
  have hℓ2 : MeasureTheory.PeriodicSobolev.toℓ2 g k =
      μ k * ((MeasureTheory.scaledFreqWeight L (t - s) k : ℝ) : ℂ) *
        MeasureTheory.PeriodicSobolev.toℓ2 f k :=
    congrArg (fun x : lp (fun _ : ℤ ↦ ℂ) 2 ↦ x k)
      ((bourgainToℓ2Equiv L t).apply_symm_apply _)
  rw [MeasureTheory.PeriodicSobolev.toℓ2_apply, MeasureTheory.PeriodicSobolev.toℓ2_apply,
    Complex.real_smul, Complex.real_smul] at hℓ2
  have hwt_pos : 0 < (2 * Real.pi * MeasureTheory.posScale L) ^ (-(1 / 2 : ℝ)) *
      MeasureTheory.scaledFreqWeight L t k :=
    mul_pos (Real.rpow_pos_of_pos
      (mul_pos (mul_pos two_pos Real.pi_pos) (MeasureTheory.posScale_pos L)) _)
      (MeasureTheory.scaledFreqWeight_pos L t k)
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hwt_pos.ne')
  rw [hℓ2]
  have hwmul : ((MeasureTheory.scaledFreqWeight L (t - s) k : ℝ) : ℂ) *
      ((MeasureTheory.scaledFreqWeight L s k : ℝ) : ℂ) =
      ((MeasureTheory.scaledFreqWeight L t k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← MeasureTheory.scaledFreqWeight_add_exp, sub_add_cancel]
  push_cast
  linear_combination (((2 * Real.pi * MeasureTheory.posScale L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    μ k * f.coeff k * hwmul

/-- Pointwise norm bound for `bourgainPeriodicSobolevMultiplier`. -/
theorem norm_bourgainPeriodicSobolevMultiplier_le (L s t : ℝ) (μ : ℤ → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ k, ‖μ k‖ ≤ C * MeasureTheory.scaledFreqWeight L (s - t) k)
    (f : MeasureTheory.PeriodicSobolev L s) :
    ‖bourgainPeriodicSobolevMultiplier L s t μ hC hμ f‖ ≤ C * ‖f‖ :=
  norm_conjLpDiagMultiplier_le
    (bourgainToℓ2Equiv L s) (bourgainToℓ2Equiv L t)
    _ hC (bourgainPeriodicSobolevMultiplier_symbol_bound L s t μ hμ) f

private theorem exists_nontrivial_negativeDualityTransfer_witness :
    let L : Fin 1 → ℝ := fun _ ↦ 2
    ∃ (u : PeriodicBox.PeriodicBoxSobolev L 1)
      (v : PeriodicBox.PeriodicBoxSobolev L (-1))
      (T : PeriodicBox.PeriodicBoxSobolev L 1 →L[ℂ] PeriodicBox.PeriodicBoxSobolev L 0),
      ‖u‖ ^ 2 = 2 * (1 + Real.pi ^ 2) ∧
      posNegSobolevDualPairing u v = ((2 * (1 + Real.pi ^ 2) : ℝ) : ℂ) ∧
      ‖periodicBoxDualLinearEquiv L 1 v‖ = Real.sqrt (2 * (1 + Real.pi ^ 2)) ∧
      0 < ‖T u‖ ∧
      ‖T u‖ = ‖u‖ := by
  intro L
  let k₁ : Fin 1 → ℤ := fun _ ↦ 1
  let u : PeriodicBox.PeriodicBoxSobolev L 1 := PeriodicBox.single L 1 k₁ 1
  let v : PeriodicBox.PeriodicBoxSobolev L (-1) := periodicBoxRieszShift L 1 (-1) u
  let μ : (Fin 1 → ℤ) → ℂ := fun k ↦
    (((1 + PeriodicBox.freqSq L k) ^ ((1 - 0 : ℝ) / 2) : ℝ) : ℂ)
  have hμ : ∀ k, ‖μ k‖ ≤ 1 * (1 + PeriodicBox.freqSq L k) ^ ((1 - 0 : ℝ) / 2) := fun k ↦ by
    dsimp only [μ]
    rw [one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (one_add_freqSq_pos L k).le _)]
  let T : PeriodicBox.PeriodicBoxSobolev L 1 →L[ℂ] PeriodicBox.PeriodicBoxSobolev L 0 :=
    periodicBoxMultiplier L 1 0 μ zero_le_one hμ
  have hfreq : PeriodicBox.freqSq L k₁ = Real.pi ^ 2 := by
    rw [PeriodicBox.freqSq_def, Fin.sum_univ_one,
      PeriodicBox.freq_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [k₁, Int.cast_one, mul_one]
    ring
  have hvol : PeriodicBox.boxVol L = 2 := by
    rw [PeriodicBox.boxVol_eq_prod (fun _ ↦ by norm_num : ∀ j : Fin 1, (0 : ℝ) < L j)]
    simp [L]
  have hu_sq : ‖u‖ ^ 2 = 2 * (1 + Real.pi ^ 2) := by
    rw [PeriodicBox.norm_single, norm_one, mul_one, PeriodicBox.normWeight_sq, hvol, hfreq,
      Real.rpow_one]
  have hu_pos : 0 < ‖u‖ := by
    nlinarith [norm_nonneg u, sq_nonneg Real.pi]
  have hTu : T u = periodicBoxRieszShift L 1 0 u := by
    apply PeriodicBox.coeff_injective
    ext k
    rw [coeff_periodicBoxMultiplier, coeff_periodicBoxRieszShift]
  refine ⟨u, v, T, hu_sq, ?_, ?_, ?_, ?_⟩
  · rw [posNegSobolevDualPairing_sharp, hu_sq]
  · rw [(periodicBoxDualLinearEquiv L 1).norm_map,
      (periodicBoxRieszShift L 1 (-1)).norm_map, ← hu_sq, Real.sqrt_sq (norm_nonneg u)]
  · rw [hTu, (periodicBoxRieszShift L 1 0).norm_map]
    exact hu_pos
  · rw [hTu, (periodicBoxRieszShift L 1 0).norm_map]

end Multipliers

end PaperLib.Analysis.Fourier.PeriodicInterop

end
