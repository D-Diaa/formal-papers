/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.PopulationCovariance
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.HermitianSignature.Basic
public import TauCeti.Analysis.Matrix.Resolvent.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Finite-Dimensional Secular Theory for Spiked Covariance Matrices

This file contains the exact finite-dimensional matrix algebra and spectral perturbation identities
for spiked sample covariance matrices `Q = S^{1/2} W S^{1/2}` where
`S = I_p + V diag(θ) Vᴴ` (`Vᴴ V = I_r`, `θ_j > -1`) and `W` is Hermitian.

## Main definitions

* `Matrix.multiSpikedSqrt` — explicit square root `I_p + V diag(√(1 + θ_j) - 1) Vᴴ` of `S`.
* `Matrix.multiSpikedInvSqrt` — explicit inverse square root `I_p + V diag((√(1 + θ_j))⁻¹ - 1) Vᴴ`.
* `ProbabilityTheory.bbpSecularMatrix` — the `r × r` BBP secular matrix
  `diag(θ_j⁻¹ + 1) + z • Vᴴ (W - z I_p)⁻¹ V`.

## Main results

* Explicit formulas for `CFC.sqrt S`, `(CFC.sqrt S)⁻¹`, `S⁻¹`, isospectrality of
  `S^{1/2} W S^{1/2}` with `W^{1/2} S W^{1/2}`, Loewner monotonicity, and rank-`r` interlacing.
* Exact Sylvester-inertia eigenvalue counting above `λ_max(W)` via `bbpSecularMatrix` and Loewner
  monotonicity of `bbpSecularMatrix` on `(λ_max(W), ∞)`.
* Exact finite-sample outlier eigenvector alignment identities.
* Spectral Poisson-kernel lower bound and exact Woodbury resolvent identity on `ℂ \ ℝ`.
-/

public section

noncomputable section

open Finset
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

/-! ### Part 1: Explicit square root, inverse, isospectrality, and rank interlacing -/

namespace Matrix

variable {p r n : ℕ}

/-- Explicit square root `I_p + V diag(√(1 + θ_j) - 1) Vᴴ` of `multiSpikedCovariance 1 θ V`. -/
def multiSpikedSqrt (θ : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  1 + V * diagonal (fun j ↦ ((Real.sqrt (1 + θ j) - 1 : ℝ) : ℂ)) * Vᴴ

/-- Definitional expansion of `Matrix.multiSpikedSqrt`. -/
theorem multiSpikedSqrt_def (θ : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℂ) :
    multiSpikedSqrt θ V =
      1 + V * diagonal (fun j ↦ ((Real.sqrt (1 + θ j) - 1 : ℝ) : ℂ)) * Vᴴ := by rfl

/-- Explicit inverse square root `I_p + V diag((√(1 + θ_j))⁻¹ - 1) Vᴴ` of
`multiSpikedCovariance 1 θ V`. -/
def multiSpikedInvSqrt (θ : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  1 + V * diagonal (fun j ↦ (((Real.sqrt (1 + θ j))⁻¹ - 1 : ℝ) : ℂ)) * Vᴴ

/-- Definitional expansion of `Matrix.multiSpikedInvSqrt`. -/
theorem multiSpikedInvSqrt_def (θ : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℂ) :
    multiSpikedInvSqrt θ V =
      1 + V * diagonal (fun j ↦ (((Real.sqrt (1 + θ j))⁻¹ - 1 : ℝ) : ℂ)) * Vᴴ := by rfl

private lemma isHermitian_one_add_diag_ofReal (d : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℂ) :
    (1 + V * diagonal (fun j ↦ (d j : ℂ)) * Vᴴ).IsHermitian :=
  isHermitian_one.add (isHermitian_mul_mul_conjTranspose V
    (isHermitian_diagonal_of_self_adjoint _ (by ext j; simp)))

private lemma one_add_diag_mul_one_add_diag {V : Matrix (Fin p) (Fin r) ℂ} (hV : Vᴴ * V = 1)
    (d₁ d₂ : Fin r → ℂ) :
    (1 + V * diagonal d₁ * Vᴴ) * (1 + V * diagonal d₂ * Vᴴ) =
      1 + V * diagonal (fun j ↦ d₁ j + d₂ j + d₁ j * d₂ j) * Vᴴ := by
  have hcross : (V * diagonal d₁ * Vᴴ) * (V * diagonal d₂ * Vᴴ) =
      V * diagonal (fun j ↦ d₁ j * d₂ j) * Vᴴ := by
    calc (V * diagonal d₁ * Vᴴ) * (V * diagonal d₂ * Vᴴ)
        = V * diagonal d₁ * (Vᴴ * V) * diagonal d₂ * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (diagonal d₁ * diagonal d₂) * Vᴴ := by
          rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * diagonal (fun j ↦ d₁ j * d₂ j) * Vᴴ := by rw [diagonal_mul_diagonal]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hcross]
  have hdiag : diagonal (fun j ↦ d₁ j + d₂ j + d₁ j * d₂ j) =
      diagonal d₁ + diagonal d₂ + diagonal (fun j ↦ d₁ j * d₂ j) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul]; abel

private lemma proj_conjTranspose_mul_self {V : Matrix (Fin p) (Fin r) ℂ} (hV : Vᴴ * V = 1) :
    (1 - V * Vᴴ)ᴴ * (1 - V * Vᴴ) = 1 - V * Vᴴ := by
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  have hidem : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
    calc (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hV, Matrix.mul_one]
  rw [hidem]; abel

private lemma posDef_one_add_diag_ofReal {V : Matrix (Fin p) (Fin r) ℂ} (hV : Vᴴ * V = 1)
    {d : Fin r → ℝ} (hd : ∀ j, -1 < d j) :
    (1 + V * diagonal (fun j ↦ (d j : ℂ)) * Vᴴ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_one_add_diag_ofReal d V) fun x hx ↦ ?_
  have hsplit : 1 + V * diagonal (fun j ↦ (d j : ℂ)) * Vᴴ =
      (1 - V * Vᴴ) + V * diagonal (fun j ↦ ((1 + d j : ℝ) : ℂ)) * Vᴴ := by
    have hdiag : diagonal (fun j ↦ ((1 + d j : ℝ) : ℂ)) = 1 + diagonal (fun j ↦ (d j : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hdiag, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]; abel
  rw [hsplit, Matrix.add_mulVec, dotProduct_add]
  have hP_psd : (1 - V * Vᴴ).PosSemidef := by
    rw [← proj_conjTranspose_mul_self hV]; exact posSemidef_conjTranspose_mul_self _
  have hD_psd : (diagonal (fun j ↦ ((1 + d j : ℝ) : ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun j ↦ by exact_mod_cast (by linarith [hd j] : (0 : ℝ) ≤ 1 + d j)
  have h1 := hP_psd.dotProduct_mulVec_nonneg x
  have h2 := (hD_psd.mul_mul_conjTranspose_same V).dotProduct_mulVec_nonneg x
  refine (add_nonneg h1 h2).lt_of_ne' fun hzero ↦ hx ?_
  have h1_eq : star x ⬝ᵥ (1 - V * Vᴴ) *ᵥ x = 0 :=
    le_antisymm (by rw [← hzero]; exact le_add_of_nonneg_right h2) h1
  have h2_eq : star x ⬝ᵥ (V * diagonal (fun j ↦ ((1 + d j : ℝ) : ℂ)) * Vᴴ) *ᵥ x = 0 :=
    le_antisymm (by rw [← hzero]; exact le_add_of_nonneg_left h1) h2
  have hPx : (1 - V * Vᴴ) *ᵥ x = 0 := by
    have hsq : star ((1 - V * Vᴴ) *ᵥ x) ⬝ᵥ ((1 - V * Vᴴ) *ᵥ x) = 0 := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec, proj_conjTranspose_mul_self hV, h1_eq]
    have hsum : ∑ i, ‖((1 - V * Vᴴ) *ᵥ x) i‖ ^ 2 = 0 := by
      have hterm (i : Fin p) : (star (((1 - V * Vᴴ) *ᵥ x) i) * ((1 - V * Vᴴ) *ᵥ x) i).re =
          ‖((1 - V * Vᴴ) *ᵥ x) i‖ ^ 2 := by
        rw [Complex.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, Complex.ofReal_re]
      simpa only [dotProduct, Pi.star_apply, Complex.re_sum, hterm, Complex.zero_re] using
        congrArg Complex.re hsq
    ext i
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)))
  have hVx : Vᴴ *ᵥ x = 0 := by
    set y := Vᴴ *ᵥ x
    have hy : star y ⬝ᵥ diagonal (fun j ↦ ((1 + d j : ℝ) : ℂ)) *ᵥ y = 0 := by
      have hsy : star y = star x ᵥ* V := by
        ext j; simp [y, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
      rw [hsy, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h2_eq]
    have hsum : ∑ j, (1 + d j) * ‖y j‖ ^ 2 = 0 := by
      have hterm (j : Fin r) : (star (y j) * (((1 + d j : ℝ) : ℂ) * y j)).re =
          (1 + d j) * ‖y j‖ ^ 2 := by
        rw [mul_left_comm, Complex.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      simpa only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum, hterm,
        Complex.zero_re] using congrArg Complex.re hy
    ext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (by linarith [hd k]) (sq_nonneg _)).mp hsum j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hj).resolve_left (by linarith [hd j] : (0 : ℝ) < 1 + d j).ne'))
  have hsub : x - V *ᵥ (Vᴴ *ᵥ x) = 0 := by
    simpa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec] using hPx
  rwa [hVx, Matrix.mulVec_zero, sub_zero] at hsub

/-- `multiSpikedSqrt θ V` is Hermitian. -/
theorem isHermitian_multiSpikedSqrt (θ : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℂ) :
    (multiSpikedSqrt θ V).IsHermitian := isHermitian_one_add_diag_ofReal _ V

/-- The conjugate transpose of `multiSpikedSqrt θ V` equals itself. -/
@[simp] theorem multiSpikedSqrt_conjTranspose (θ : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℂ) :
    (multiSpikedSqrt θ V)ᴴ = multiSpikedSqrt θ V :=
  (isHermitian_multiSpikedSqrt θ V).eq

/-- `multiSpikedInvSqrt θ V` is Hermitian. -/
theorem isHermitian_multiSpikedInvSqrt (θ : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℂ) :
    (multiSpikedInvSqrt θ V).IsHermitian := isHermitian_one_add_diag_ofReal _ V

/-- The conjugate transpose of `multiSpikedInvSqrt θ V` equals itself. -/
@[simp] theorem multiSpikedInvSqrt_conjTranspose (θ : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℂ) :
    (multiSpikedInvSqrt θ V)ᴴ = multiSpikedInvSqrt θ V :=
  (isHermitian_multiSpikedInvSqrt θ V).eq

/-- For `Vᴴ * V = 1` and `θ j > -1`, `multiSpikedCovariance 1 θ V` is positive definite. -/
theorem posDef_multiSpikedCovariance {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) (hθ : ∀ j, -1 < θ j) : (multiSpikedCovariance 1 θ V).PosDef := by
  simpa [multiSpikedCovariance_def] using posDef_one_add_diag_ofReal hV hθ

/-- For `Vᴴ * V = 1` and `θ j > -1`, `multiSpikedSqrt θ V` is positive definite. -/
theorem posDef_multiSpikedSqrt {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) (hθ : ∀ j, -1 < θ j) : (multiSpikedSqrt θ V).PosDef :=
  posDef_one_add_diag_ofReal hV fun j ↦ by
    linarith [Real.sqrt_pos.mpr (by linarith [hθ j] : 0 < 1 + θ j)]

/-- For `Vᴴ * V = 1` and `θ j > -1`, `multiSpikedInvSqrt θ V` is positive definite. -/
theorem posDef_multiSpikedInvSqrt {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) (hθ : ∀ j, -1 < θ j) : (multiSpikedInvSqrt θ V).PosDef :=
  posDef_one_add_diag_ofReal hV fun j ↦ by
    linarith [inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [hθ j] : 0 < 1 + θ j))]

/-- Squaring `multiSpikedSqrt θ V` recovers `multiSpikedCovariance 1 θ V`. -/
theorem multiSpikedSqrt_mul_self {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) (hθ : ∀ j, -1 ≤ θ j) :
    multiSpikedSqrt θ V * multiSpikedSqrt θ V = multiSpikedCovariance 1 θ V := by
  rw [multiSpikedSqrt_def, multiSpikedCovariance_def, RCLike.ofReal_one, one_smul,
    one_add_diag_mul_one_add_diag hV]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  congr 2; congr 1; congr 1; funext j
  have hsq : Real.sqrt (1 + θ j) ^ 2 = 1 + θ j := Real.sq_sqrt (by linarith [hθ j])
  exact_mod_cast (by nlinarith : (Real.sqrt (1 + θ j) - 1) + (Real.sqrt (1 + θ j) - 1) +
    (Real.sqrt (1 + θ j) - 1) * (Real.sqrt (1 + θ j) - 1) = θ j)

/-- Exact closed form for `CFC.sqrt (multiSpikedCovariance 1 θ V)`. -/
theorem cfc_sqrt_multiSpikedCovariance {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) (hθ : ∀ j, -1 < θ j) :
    CFC.sqrt (multiSpikedCovariance 1 θ V) = multiSpikedSqrt θ V :=
  CFC.sqrt_unique (multiSpikedSqrt_mul_self hV fun j ↦ (hθ j).le)
    (posDef_multiSpikedSqrt hV hθ).posSemidef.nonneg

/-- `multiSpikedSqrt θ V * multiSpikedInvSqrt θ V = 1`. -/
theorem multiSpikedSqrt_mul_invSqrt {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) (hθ : ∀ j, -1 < θ j) :
    multiSpikedSqrt θ V * multiSpikedInvSqrt θ V = 1 := by
  rw [multiSpikedSqrt_def, multiSpikedInvSqrt_def, one_add_diag_mul_one_add_diag hV]
  have hzero : (fun j : Fin r ↦
      ((Real.sqrt (1 + θ j) - 1 : ℝ) : ℂ) + (((Real.sqrt (1 + θ j))⁻¹ - 1 : ℝ) : ℂ) +
      ((Real.sqrt (1 + θ j) - 1 : ℝ) : ℂ) * (((Real.sqrt (1 + θ j))⁻¹ - 1 : ℝ) : ℂ)) =
      fun _ ↦ 0 := by
    funext j
    have hpos : Real.sqrt (1 + θ j) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hθ j])).ne'
    exact_mod_cast (by field_simp [hpos]; ring :
      (Real.sqrt (1 + θ j) - 1) + ((Real.sqrt (1 + θ j))⁻¹ - 1) +
      (Real.sqrt (1 + θ j) - 1) * ((Real.sqrt (1 + θ j))⁻¹ - 1) = 0)
  rw [hzero, diagonal_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- `multiSpikedInvSqrt θ V * multiSpikedSqrt θ V = 1`. -/
theorem multiSpikedInvSqrt_mul_sqrt {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) (hθ : ∀ j, -1 < θ j) :
    multiSpikedInvSqrt θ V * multiSpikedSqrt θ V = 1 :=
  mul_eq_one_comm.mp (multiSpikedSqrt_mul_invSqrt hV hθ)

/-- Exact inverse of `multiSpikedSqrt θ V`. -/
theorem inv_multiSpikedSqrt {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) (hθ : ∀ j, -1 < θ j) :
    (multiSpikedSqrt θ V)⁻¹ = multiSpikedInvSqrt θ V :=
  inv_eq_right_inv (multiSpikedSqrt_mul_invSqrt hV hθ)

/-- Exact inverse of `CFC.sqrt (multiSpikedCovariance 1 θ V)`. -/
theorem inv_cfc_sqrt_multiSpikedCovariance {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) (hθ : ∀ j, -1 < θ j) :
    (CFC.sqrt (multiSpikedCovariance 1 θ V))⁻¹ = multiSpikedInvSqrt θ V := by
  rw [cfc_sqrt_multiSpikedCovariance hV hθ, inv_multiSpikedSqrt hV hθ]

/-- Exact Woodbury inverse: `(multiSpikedCovariance 1 θ V)⁻¹ = 1 - V diag(θ_j / (1 + θ_j)) Vᴴ`. -/
theorem inv_multiSpikedCovariance {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) (hθ : ∀ j, -1 < θ j) :
    (multiSpikedCovariance 1 θ V)⁻¹ =
      1 - V * diagonal (fun j ↦ ((θ j / (1 + θ j) : ℝ) : ℂ)) * Vᴴ := by
  refine inv_eq_right_inv ?_
  have hrhs : (1 : Matrix (Fin p) (Fin p) ℂ) -
      V * diagonal (fun j ↦ ((θ j / (1 + θ j) : ℝ) : ℂ)) * Vᴴ =
      1 + V * diagonal (fun j ↦ ((-(θ j / (1 + θ j)) : ℝ) : ℂ)) * Vᴴ := by
    have : diagonal (fun j ↦ ((-(θ j / (1 + θ j)) : ℝ) : ℂ)) =
        -diagonal (fun j ↦ ((θ j / (1 + θ j) : ℝ) : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [this, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
  rw [multiSpikedCovariance_def, RCLike.ofReal_one, one_smul, hrhs,
    one_add_diag_mul_one_add_diag hV]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  have hzero : (fun j : Fin r ↦ (θ j : ℂ) + ((-(θ j / (1 + θ j)) : ℝ) : ℂ) +
      (θ j : ℂ) * ((-(θ j / (1 + θ j)) : ℝ) : ℂ)) = fun _ ↦ 0 := by
    funext j
    have hpos : (1 + θ j : ℝ) ≠ 0 := (by linarith [hθ j] : (0 : ℝ) < 1 + θ j).ne'
    exact_mod_cast (by field_simp [hpos]; ring :
      θ j + -(θ j / (1 + θ j)) + θ j * -(θ j / (1 + θ j)) = 0)
  rw [hzero, diagonal_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]

private lemma conjTranspose_mul_one_add_diag {V : Matrix (Fin p) (Fin r) ℂ} (hV : Vᴴ * V = 1)
    (d : Fin r → ℂ) :
    Vᴴ * (1 + V * diagonal d * Vᴴ) = diagonal (fun j ↦ 1 + d j) * Vᴴ := by
  have hdiag : diagonal (fun j ↦ 1 + d j) = 1 + diagonal d := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul,
    hdiag, Matrix.add_mul, Matrix.one_mul]

private lemma one_add_diag_mul {V : Matrix (Fin p) (Fin r) ℂ} (hV : Vᴴ * V = 1) (d : Fin r → ℂ) :
    (1 + V * diagonal d * Vᴴ) * V = V * diagonal (fun j ↦ 1 + d j) := by
  have hdiag : diagonal (fun j ↦ 1 + d j) = 1 + diagonal d := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one,
    hdiag, Matrix.mul_add, Matrix.mul_one]

/-- `Vᴴ * multiSpikedSqrt θ V = diag(√(1 + θ_j)) * Vᴴ`. -/
theorem conjTranspose_mul_multiSpikedSqrt {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) :
    Vᴴ * multiSpikedSqrt θ V = diagonal (fun j ↦ (Real.sqrt (1 + θ j) : ℂ)) * Vᴴ := by
  rw [multiSpikedSqrt_def, conjTranspose_mul_one_add_diag hV]; congr 2; ext j; push_cast; ring

/-- `multiSpikedSqrt θ V * V = V * diag(√(1 + θ_j))`. -/
theorem multiSpikedSqrt_mul {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ} (hV : Vᴴ * V = 1) :
    multiSpikedSqrt θ V * V = V * diagonal (fun j ↦ (Real.sqrt (1 + θ j) : ℂ)) := by
  rw [multiSpikedSqrt_def, one_add_diag_mul hV]; congr 2; ext j; push_cast; ring

/-- `Vᴴ * multiSpikedInvSqrt θ V = diag((√(1 + θ_j))⁻¹) * Vᴴ`. -/
theorem conjTranspose_mul_multiSpikedInvSqrt {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    (hV : Vᴴ * V = 1) :
    Vᴴ * multiSpikedInvSqrt θ V = diagonal (fun j ↦ ((Real.sqrt (1 + θ j))⁻¹ : ℂ)) * Vᴴ := by
  rw [multiSpikedInvSqrt_def, conjTranspose_mul_one_add_diag hV]; congr 2; ext j; push_cast; ring

/-- `multiSpikedInvSqrt θ V * V = V * diag((√(1 + θ_j))⁻¹)`. -/
theorem multiSpikedInvSqrt_mul {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ} (hV : Vᴴ * V = 1) :
    multiSpikedInvSqrt θ V * V = V * diagonal (fun j ↦ ((Real.sqrt (1 + θ j))⁻¹ : ℂ)) := by
  rw [multiSpikedInvSqrt_def, one_add_diag_mul hV]; congr 2; ext j; push_cast; ring

private lemma antitone_eq_of_map_eq {m : ℕ} {f g : Fin m → ℝ} (hf : Antitone f) (hg : Antitone g)
    (hmap : Finset.univ.val.map f = Finset.univ.val.map g) : f = g := by
  have hcard (t : ℝ) : #{i | t < f i} = #{i | t < g i} := by
    have h := congrArg (Multiset.countP (fun x : ℝ ↦ t < x)) hmap
    rw [Multiset.countP_map, Multiset.countP_map] at h
    simpa only [Multiset.countP_eq_card_filter, Finset.card_def, Finset.filter_val,
      Function.comp_def] using h
  funext k; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := (Tuple.lt_card_gt_iff_apply_gt_of_antitone hg).mpr hlt
    rw [← hcard] at h1
    exact lt_irrefl _ ((Tuple.lt_card_gt_iff_apply_gt_of_antitone hf).mp h1)
  · have h1 := (Tuple.lt_card_gt_iff_apply_gt_of_antitone hf).mpr hgt
    rw [hcard] at h1
    exact lt_irrefl _ ((Tuple.lt_card_gt_iff_apply_gt_of_antitone hg).mp h1)

private lemma map_eigenvalues₀_eq_map_eigenvalues {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) :
    Finset.univ.val.map hA.eigenvalues₀ = Finset.univ.val.map hA.eigenvalues := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have he_val : Finset.univ.val.map e = Finset.univ.val := by
    simpa only [Finset.map_val, Equiv.coe_toEmbedding] using
      congrArg Finset.val (Finset.map_univ_equiv e)
  rw [← show Finset.univ.val.map (hA.eigenvalues ∘ e) = Finset.univ.val.map hA.eigenvalues by
    rw [← Multiset.map_map, he_val]]
  exact Multiset.map_congr rfl fun i _ ↦ (hA.eigenvalues_apply_equivOfCardEq i).symm

/-- Two Hermitian matrices with the same characteristic polynomial have identical sorted
eigenvalues. -/
theorem IsHermitian.bbp_eigs0_eq_of_charpoly_eq {A B : Matrix (Fin p) (Fin p) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hcp : A.charpoly = B.charpoly) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  have hmult : Finset.univ.val.map hA.eigenvalues = Finset.univ.val.map hB.eigenvalues := by
    simpa using hA.map_eigenvalues_of_charpoly_eq_X_pow_mul hB (k := 0) (by simpa using hcp)
  exact antitone_eq_of_map_eq hA.eigenvalues₀_antitone hB.eigenvalues₀_antitone
    (by rw [map_eigenvalues₀_eq_map_eigenvalues hA, map_eigenvalues₀_eq_map_eigenvalues hB, hmult])

/-- Isospectrality of `S^{1/2} W S^{1/2}` and `W^{1/2} S W^{1/2}` for PSD `S` and `W`. -/
theorem eigenvalues₀_sqrt_mul_mul_sqrt_eq {S W : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (hW : W.PosSemidef) :
    (isHermitian_sqrt_mul_mul_sqrt S hW.isHermitian).eigenvalues₀ =
      (isHermitian_sqrt_mul_mul_sqrt W hS.isHermitian).eigenvalues₀ := by
  refine IsHermitian.bbp_eigs0_eq_of_charpoly_eq _ _ ?_
  calc (CFC.sqrt S * W * CFC.sqrt S).charpoly
      = (CFC.sqrt S * (W * CFC.sqrt S)).charpoly := by rw [Matrix.mul_assoc]
    _ = ((W * CFC.sqrt S) * CFC.sqrt S).charpoly := charpoly_mul_comm _ _
    _ = (W * S).charpoly := by rw [Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self S hS.nonneg]
    _ = (S * W).charpoly := charpoly_mul_comm _ _
    _ = ((S * CFC.sqrt W) * CFC.sqrt W).charpoly := by
        rw [Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self W hW.nonneg]
    _ = (CFC.sqrt W * (S * CFC.sqrt W)).charpoly := charpoly_mul_comm _ _
    _ = (CFC.sqrt W * S * CFC.sqrt W).charpoly := by rw [Matrix.mul_assoc]

/-- Loewner monotonicity of sorted eigenvalues: `(B - A).PosSemidef → λ_k(A) ≤ λ_k(B)`. -/
theorem IsHermitian.eigenvalues₀_le_of_posSemidef_sub {A B : Matrix (Fin p) (Fin p) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosSemidef)
    (k : Fin (Fintype.card (Fin p))) : hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  have hcard : 0 < Fintype.card (Fin p) := Nat.zero_lt_of_lt k.isLt
  have hweyl := hA.le_eigenvalues₀_add hBA.isHermitian
    (i := k) (j := ⟨Fintype.card (Fin p) - 1, by omega⟩) (k := k) (by dsimp; omega)
  have hB_eq : (hA.add hBA.isHermitian).eigenvalues₀ k = hB.eigenvalues₀ k :=
    congrFun (IsHermitian.bbp_eigs0_eq_of_charpoly_eq _ _ (by rw [add_sub_cancel])) k
  linarith [hBA.eigenvalues₀_nonneg ⟨Fintype.card (Fin p) - 1, by omega⟩]

/-- Loewner monotonicity of `S^{1/2} W S^{1/2}` in the population covariance `S`. -/
theorem eigenvalues₀_sqrt_mul_mul_sqrt_mono {S₁ S₂ W : Matrix (Fin p) (Fin p) ℂ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (hW : W.PosSemidef)
    (hle : (S₂ - S₁).PosSemidef) (k : Fin (Fintype.card (Fin p))) :
    (isHermitian_sqrt_mul_mul_sqrt S₁ hW.isHermitian).eigenvalues₀ k ≤
      (isHermitian_sqrt_mul_mul_sqrt S₂ hW.isHermitian).eigenvalues₀ k := by
  rw [eigenvalues₀_sqrt_mul_mul_sqrt_eq hS₁ hW, eigenvalues₀_sqrt_mul_mul_sqrt_eq hS₂ hW]
  refine IsHermitian.eigenvalues₀_le_of_posSemidef_sub _ _ ?_ k
  have hsub : CFC.sqrt W * S₂ * CFC.sqrt W - CFC.sqrt W * S₁ * CFC.sqrt W =
      CFC.sqrt W * (S₂ - S₁) * (CFC.sqrt W)ᴴ := by
    rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.eq, Matrix.mul_sub,
      Matrix.sub_mul]
  rw [hsub]; exact hle.mul_mul_conjTranspose_same (CFC.sqrt W)

private lemma rank_sqrt_mul_multiSpiked_sub_le (θ : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℂ)
    {W : Matrix (Fin p) (Fin p) ℂ} (hW : W.PosSemidef) :
    (CFC.sqrt W * multiSpikedCovariance 1 θ V * CFC.sqrt W - W).rank ≤ r := by
  have hsub : CFC.sqrt W * multiSpikedCovariance 1 θ V * CFC.sqrt W - W =
      CFC.sqrt W * V * diagonal (fun j ↦ (θ j : ℂ)) * Vᴴ * CFC.sqrt W := by
    rw [multiSpikedCovariance_def, RCLike.ofReal_one, one_smul, Matrix.mul_add, Matrix.mul_one,
      Matrix.add_mul, CFC.sqrt_mul_sqrt_self W hW.nonneg]
    simp only [Matrix.mul_assoc]; abel
  rw [hsub]
  calc (CFC.sqrt W * V * diagonal (fun j ↦ (θ j : ℂ)) * Vᴴ * CFC.sqrt W).rank
      ≤ (CFC.sqrt W * V).rank :=
        ((rank_mul_le_left _ _).trans (rank_mul_le_left _ _)).trans (rank_mul_le_left _ _)
    _ ≤ Fintype.card (Fin r) := rank_le_card_width _
    _ = r := Fintype.card_fin r

/-- Rank-`r` lower interlacing: `λ_{i + r}(W) ≤ λ_i(S^{1/2} W S^{1/2})`. -/
theorem eigenvalues₀_le_multiSpiked_of_add_le {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    {W : Matrix (Fin p) (Fin p) ℂ} (hS : (multiSpikedCovariance 1 θ V).PosSemidef)
    (hW : W.PosSemidef) {i k : Fin (Fintype.card (Fin p))} (hk : (i : ℕ) + r ≤ k) :
    hW.isHermitian.eigenvalues₀ k ≤
      (isHermitian_sqrt_mul_mul_sqrt (multiSpikedCovariance 1 θ V)
        hW.isHermitian).eigenvalues₀ i := by
  rw [eigenvalues₀_sqrt_mul_mul_sqrt_eq hS hW]
  refine hW.isHermitian.eigenvalues₀_le_of_rank_sub_le
    (isHermitian_sqrt_mul_mul_sqrt W hS.isHermitian) ?_ hk
  rw [← neg_sub, Matrix.rank_neg]; exact rank_sqrt_mul_multiSpiked_sub_le θ V hW

/-- Rank-`r` upper interlacing: `λ_{i + r}(S^{1/2} W S^{1/2}) ≤ λ_i(W)`. -/
theorem eigenvalues₀_multiSpiked_le_of_add_le {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    {W : Matrix (Fin p) (Fin p) ℂ} (hS : (multiSpikedCovariance 1 θ V).PosSemidef)
    (hW : W.PosSemidef) {i k : Fin (Fintype.card (Fin p))} (hk : (i : ℕ) + r ≤ k) :
    (isHermitian_sqrt_mul_mul_sqrt (multiSpikedCovariance 1 θ V) hW.isHermitian).eigenvalues₀ k ≤
      hW.isHermitian.eigenvalues₀ i := by
  rw [eigenvalues₀_sqrt_mul_mul_sqrt_eq hS hW]
  exact (isHermitian_sqrt_mul_mul_sqrt W hS.isHermitian).eigenvalues₀_le_of_rank_sub_le
    hW.isHermitian (rank_sqrt_mul_multiSpiked_sub_le θ V hW) hk

end Matrix

/-! ### Part 2: Secular matrix, Sylvester inertia counting, and Loewner monotonicity -/

namespace ProbabilityTheory

variable {p r n : ℕ}

/-- The `r × r` BBP secular matrix `diag(θ_j⁻¹ + 1) + z • Vᴴ * (W - z • 1)⁻¹ * V`. -/
def bbpSecularMatrix (θ : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℂ)
    (W : Matrix (Fin p) (Fin p) ℂ) (z : ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal (fun j ↦ (((θ j)⁻¹ + 1 : ℝ) : ℂ)) + z • (Vᴴ * (W - z • 1)⁻¹ * V)

/-- Definitional expansion of `ProbabilityTheory.bbpSecularMatrix`. -/
theorem bbpSecularMatrix_def (θ : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℂ)
    (W : Matrix (Fin p) (Fin p) ℂ) (z : ℂ) :
    bbpSecularMatrix θ V W z =
      Matrix.diagonal (fun j ↦ (((θ j)⁻¹ + 1 : ℝ) : ℂ)) + z • (Vᴴ * (W - z • 1)⁻¹ * V) := by rfl

/-- At `z = 0`, the BBP secular matrix reduces to `diag(θ_j⁻¹ + 1)`. -/
@[simp] theorem bbpSecularMatrix_zero (θ : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℂ)
    (W : Matrix (Fin p) (Fin p) ℂ) :
    bbpSecularMatrix θ V W 0 = Matrix.diagonal (fun j ↦ (((θ j)⁻¹ + 1 : ℝ) : ℂ)) := by
  simp [bbpSecularMatrix_def]

/-- At any real `E`, `bbpSecularMatrix θ V W E` is Hermitian whenever `W` is. -/
theorem isHermitian_bbpSecularMatrix (θ : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℂ)
    {W : Matrix (Fin p) (Fin p) ℂ} (hW : W.IsHermitian) (E : ℝ) :
    (bbpSecularMatrix θ V W (E : ℂ)).IsHermitian := by
  rw [bbpSecularMatrix_def]
  have hd : (Matrix.diagonal (fun j ↦ (((θ j)⁻¹ + 1 : ℝ) : ℂ))).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext j; simp)
  have hinv : (W - (E : ℂ) • 1)⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, hW.conjTranspose_inv_sub_smul_one, Complex.conj_ofReal]
  exact hd.add ((Matrix.isHermitian_conjTranspose_mul_mul V hinv).smul (Complex.conj_ofReal E))

/-- A real scalar strictly exceeding every eigenvalue of `W` lies outside `spectrum ℂ W`. -/
theorem notMem_spectrum_of_forall_eigenvalues_lt {W : Matrix (Fin p) (Fin p) ℂ}
    (hW : W.IsHermitian) {E : ℝ} (hE : ∀ i, hW.eigenvalues i < E) : (E : ℂ) ∉ spectrum ℂ W := by
  rw [hW.spectrum_eq_image_range]; rintro ⟨_, ⟨i, rfl⟩, hi⟩
  exact (hE i).ne (Complex.ofReal_injective (by simpa using hi))

/-- If `∀ i, hW.eigenvalues i < E`, then `W - E • 1` is invertible. -/
theorem isUnit_sub_ofReal_smul_one_of_forall_eigenvalues_lt {W : Matrix (Fin p) (Fin p) ℂ}
    (hW : W.IsHermitian) {E : ℝ} (hE : ∀ i, hW.eigenvalues i < E) : IsUnit (W - (E : ℂ) • 1) := by
  simpa [Algebra.algebraMap_eq_smul_one] using
    (spectrum.notMem_iff.mp (notMem_spectrum_of_forall_eigenvalues_lt hW hE)).neg

private lemma rank_fromBlocks_zero {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  classical
  have hM := hA.fromBlocks Matrix.conjTranspose_zero hB
  rw [hM.rank_eq_card_non_zero_eigs, hA.rank_eq_card_non_zero_eigs,
    hB.rank_eq_card_non_zero_eigs]
  have hroots : Multiset.map hM.eigenvalues Finset.univ.val =
      Multiset.map hA.eigenvalues Finset.univ.val +
        Multiset.map hB.eigenvalues Finset.univ.val := by
    apply Multiset.map_injective (RCLike.ofReal_injective (K := ℂ))
    rw [Multiset.map_add, Multiset.map_map, Multiset.map_map, Multiset.map_map,
      ← hM.roots_charpoly_eq_eigenvalues, ← hA.roots_charpoly_eq_eigenvalues,
      ← hB.roots_charpoly_eq_eigenvalues, Matrix.charpoly_fromBlocks_zero₁₂,
      Polynomial.roots_mul (mul_ne_zero A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero)]
  have hcount := congrArg (Multiset.countP (fun x : ℝ ↦ x ≠ 0)) hroots
  rw [Multiset.countP_add, Multiset.countP_map, Multiset.countP_map, Multiset.countP_map] at hcount
  simp only [Fintype.card_subtype, Finset.card_def]
  simpa [Multiset.countP_eq_card_filter, Finset.filter_val] using hcount

private lemma signature_ofReal_smul_of_neg {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) {c : ℝ} (hc : c < 0) :
    (hA.smul (Complex.conj_ofReal c)).signature = -hA.signature := by
  set P : Matrix (Fin m) (Fin m) ℂ := ((Real.sqrt (-c) : ℝ) : ℂ) • 1
  have hP_det : IsUnit P.det := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, isUnit_iff_ne_zero]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hc)).ne')
  have hcongr : P * (-A) * Pᴴ = (c : ℂ) • A := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, smul_neg, ← neg_smul]
    congr 1
    exact_mod_cast (by linarith [Real.mul_self_sqrt (neg_pos.mpr hc).le] :
      -(Real.sqrt (-c) * Real.sqrt (-c)) = c)
  have hsig : ∀ {B : Matrix (Fin m) (Fin m) ℂ} (hB : B.IsHermitian),
      B = (c : ℂ) • A → hB.signature = (hA.smul (Complex.conj_ofReal c)).signature := by
    rintro B hB rfl; rfl
  rw [← hsig (Matrix.isHermitian_mul_mul_conjTranspose P hA.neg) hcongr,
    hA.neg.signature_congr hP_det, hA.signature_neg]

/-- Counting eigenvalues satisfying `P` gives the same count for sorted (`eigenvalues₀`) and
unsorted (`eigenvalues`) orderings. -/
theorem card_filter_eigenvalues₀_eq {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (P : ℝ → Prop) [DecidablePred P] :
    #{i : Fin (Fintype.card (Fin m)) | P (hH.eigenvalues₀ i)} =
      #{i : Fin m | P (hH.eigenvalues i)} := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rwa [hH.eigenvalues_apply_equivOfCardEq]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have h := hH.eigenvalues_apply_equivOfCardEq (e.symm j); rw [e.apply_symm_apply] at h
    rwa [← h]

private lemma card_eigenvalues₀_pos_and_neg_from_rank_sig {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) :
    2 * (#{i : Fin (Fintype.card (Fin m)) | 0 < hH.eigenvalues₀ i} : ℤ) =
      (H.rank : ℤ) + hH.signature ∧
    2 * (#{i : Fin (Fintype.card (Fin m)) | hH.eigenvalues₀ i < 0} : ℤ) =
      (H.rank : ℤ) - hH.signature := by
  rw [card_filter_eigenvalues₀_eq hH (0 < ·), card_filter_eigenvalues₀_eq hH (· < 0)]
  have hrank : H.rank = #{i : Fin m | 0 < hH.eigenvalues i} +
      #{i : Fin m | hH.eigenvalues i < 0} := by
    rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
      ← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ne_iff_lt_or_gt.trans or_comm
  have hsig : hH.signature = (#{i : Fin m | 0 < hH.eigenvalues i} : ℤ) -
      (#{i : Fin m | hH.eigenvalues i < 0} : ℤ) := by
    rw [hH.signature_def]
    have hsplit (i : Fin m) :
        (if 0 < hH.eigenvalues i then (1 : ℤ) else if hH.eigenvalues i < 0 then -1 else 0) =
        (if 0 < hH.eigenvalues i then (1 : ℤ) else 0) -
          (if hH.eigenvalues i < 0 then (1 : ℤ) else 0) := by
      split_ifs with h1 h2; · exact absurd h2 (not_lt_of_gt h1)
      all_goals ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_boole]
  rw [hrank, hsig]; push_cast; constructor <;> omega

/-- Shifting a Hermitian matrix by `-E • 1` shifts every sorted eigenvalue by `-E`. -/
theorem eigenvalues₀_sub_ofReal_smul_one {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℂ}
    (hQ : Q.IsHermitian) (E : ℝ) :
    (hQ.sub ((Matrix.isHermitian_one (α := ℂ) (n := Fin m)).smul
      (Complex.conj_ofReal E))).eigenvalues₀ = fun i ↦ hQ.eigenvalues₀ i - E := by
  set hQE := hQ.sub ((Matrix.isHermitian_one (α := ℂ) (n := Fin m)).smul (Complex.conj_ofReal E))
  have hmult : Finset.univ.val.map hQE.eigenvalues =
      Finset.univ.val.map (fun i : Fin (Fintype.card (Fin m)) ↦ hQ.eigenvalues₀ i - E) := by
    apply Multiset.map_injective (RCLike.ofReal_injective (K := ℂ))
    rw [Multiset.map_map, ← hQE.roots_charpoly_eq_eigenvalues,
      hQ.sub_smul_one_eq_conjStarAlgAut_diagonal (E : ℂ), Unitary.conjStarAlgAut_apply,
      Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.star_mul_self_of_mem hQ.eigenvectorUnitary.2, Matrix.one_mul,
      Matrix.charpoly_diagonal]
    have hroots := Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map fun i : Fin m ↦ ((hQ.eigenvalues i : ℂ) - (E : ℂ)))
    simp only [RCLike.ofReal_eq_complex_ofReal]
    rw [show (∏ i : Fin m, (Polynomial.X - Polynomial.C ((hQ.eigenvalues i : ℂ) - (E : ℂ)))) =
        (Multiset.map (fun a : ℂ ↦ Polynomial.X - Polynomial.C a)
          (Finset.univ.val.map fun i : Fin m ↦ ((hQ.eigenvalues i : ℂ) - (E : ℂ)))).prod by
      rw [Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl, hroots]
    have hsub := congrArg (Multiset.map fun x : ℝ ↦ ((x - E : ℝ) : ℂ))
      (Matrix.map_eigenvalues₀_eq_map_eigenvalues hQ)
    simpa [Multiset.map_map, Function.comp_def, Complex.ofReal_sub] using hsub.symm
  exact Matrix.antitone_eq_of_map_eq hQE.eigenvalues₀_antitone
    (fun _ _ hij ↦ sub_le_sub_right (hQ.eigenvalues₀_antitone hij) E)
    (by rw [Matrix.map_eigenvalues₀_eq_map_eigenvalues hQE, hmult])

private lemma card_neg_add_card_pos_eq {θ : Fin r → ℝ} (hθ_ne : ∀ j, θ j ≠ 0) :
    #{j : Fin r | θ j < 0} + #{j : Fin r | 0 < θ j} = r := by
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
  have hunion : (Finset.univ.filter fun j : Fin r ↦ θ j < 0) ∪
      (Finset.univ.filter fun j : Fin r ↦ 0 < θ j) = Finset.univ := by
    ext j; simp [ne_iff_lt_or_gt.mp (hθ_ne j)]
  rw [hunion, Finset.card_univ, Fintype.card_fin]

private lemma rank_eq_card_of_isUnit_hermitian {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (hAu : IsUnit A) : A.rank = m := by
  rw [hA.rank_eq_card_non_zero_eigs]
  have hne (i : Fin m) : hA.eigenvalues i ≠ 0 := fun hi ↦ by
    have hmem : (0 : ℂ) ∈ spectrum ℂ A :=
      hA.spectrum_eq_image_range ▸ ⟨hA.eigenvalues i, ⟨i, rfl⟩, by simp [hi]⟩
    exact spectrum.notMem_iff.mpr (by simpa using hAu.neg) hmem
  simp [hne]

private lemma block_congruence_identities {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    {W : Matrix (Fin p) (Fin p) ℂ} (hV : Vᴴ * V = 1) (hθ_gt : ∀ j, -1 < θ j)
    (hθ_ne : ∀ j, θ j ≠ 0) (hW : W.IsHermitian) {E : ℝ} (hE_pos : 0 < E)
    (hE_gt : ∀ i, hW.eigenvalues i < E) :
    let Q := CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V) * W *
      CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V)
    let Sec := bbpSecularMatrix θ V W (E : ℂ)
    let hQ := Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ V) hW
    let hQE := hQ.sub ((Matrix.isHermitian_one (α := ℂ) (n := Fin p)).smul (Complex.conj_ofReal E))
    let hSec := isHermitian_bbpSecularMatrix θ V hW E
    ((Q - (E : ℂ) • 1).det = 0 ↔ Sec.det = 0) ∧
    (Q - (E : ℂ) • 1).rank + r = p + Sec.rank ∧
    hQE.signature + ((#{j : Fin r | θ j < 0} : ℤ) - (#{j : Fin r | 0 < θ j} : ℤ)) =
      -(p : ℤ) - hSec.signature := by
  intro Q Sec hQ hQE hSec
  set A : Matrix (Fin p) (Fin p) ℂ := W - (E : ℂ) • 1
  set c : Fin r → ℝ := fun j ↦ -((1 + θ j) / (E * θ j))
  set C : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun j ↦ (c j : ℂ))
  set M : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℂ := Matrix.fromBlocks A V Vᴴ C
  have hA : A.IsHermitian :=
    hW.sub ((Matrix.isHermitian_one (α := ℂ) (n := Fin p)).smul (Complex.conj_ofReal E))
  have hA_unit : IsUnit A := isUnit_sub_ofReal_smul_one_of_forall_eigenvalues_lt hW hE_gt
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
  have hAinv_H : A⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, hW.conjTranspose_inv_sub_smul_one, Complex.conj_ofReal]
  have hC : C.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext j; simp)
  have hC_det : IsUnit C.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ Complex.ofReal_ne_zero.mpr ?_
    exact neg_ne_zero.mpr (div_ne_zero (by linarith [hθ_gt j] : (0 : ℝ) < 1 + θ j).ne'
      (mul_ne_zero hE_pos.ne' (hθ_ne j)))
  have hCinv : C⁻¹ = Matrix.diagonal (fun j ↦ ((-(E * θ j / (1 + θ j)) : ℝ) : ℂ)) := by
    refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, c]
      have h1 : (1 + θ i : ℝ) ≠ 0 := (by linarith [hθ_gt i] : (0 : ℝ) < 1 + θ i).ne'
      exact_mod_cast (by field_simp [h1, hE_pos.ne', hθ_ne i] :
        -((1 + θ i) / (E * θ i)) * -(E * θ i / (1 + θ i)) = 1)
    · simp [h]
  have hCinv_H : C⁻¹.IsHermitian := by
    rw [hCinv]; exact Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext j; simp)
  have hM : M.IsHermitian := hA.fromBlocks rfl hC
  set P₁ : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℂ := Matrix.fromBlocks 1 0 (-(Vᴴ * A⁻¹)) 1
  have hP₁_det : IsUnit P₁.det := by simp [P₁]
  have hS₁ : C - Vᴴ * A⁻¹ * V = ((-E⁻¹ : ℝ) : ℂ) • Sec := by
    dsimp only [Sec]
    rw [bbpSecularMatrix_def, smul_add, smul_smul, Complex.ofReal_neg, Complex.ofReal_inv,
      neg_mul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hE_pos.ne'), neg_one_smul,
      ← sub_eq_add_neg]
    congr 1; ext i j; by_cases h : i = j
    · subst h; simp only [C, c, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      exact_mod_cast (by field_simp [hE_pos.ne', hθ_ne i] :
        -((1 + θ i) / (E * θ i)) = -E⁻¹ * ((θ i)⁻¹ + 1))
    · simp [C, h]
  have hcongr₁ : P₁ * M * P₁ᴴ = Matrix.fromBlocks A 0 0 (((-E⁻¹ : ℝ) : ℂ) • Sec) := by
    have hP₁H : P₁ᴴ = Matrix.fromBlocks 1 (-(A⁻¹ * V)) 0 1 := by
      simp [P₁, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_mul, hAinv_H.eq]
    rw [hP₁H, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have h12 : A * -(A⁻¹ * V) + V = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA_det, Matrix.one_mul,
        neg_add_cancel]
    have h21 : -(Vᴴ * A⁻¹) * A + Vᴴ = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA_det, Matrix.mul_one,
        neg_add_cancel]
    have h22 : -(Vᴴ * A⁻¹) * V + C = ((-E⁻¹ : ℝ) : ℂ) • Sec := by
      rw [Matrix.neg_mul, add_comm, ← sub_eq_add_neg, hS₁]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, h12,
      h21, zero_add]
    exact congrArg (Matrix.fromBlocks A 0 0) h22
  set S := Matrix.multiSpikedSqrt θ V
  have hS_eq : CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V) = S :=
    Matrix.cfc_sqrt_multiSpikedCovariance hV hθ_gt
  have hS_H : Sᴴ = S := (Matrix.isHermitian_multiSpikedSqrt θ V).eq
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (Matrix.posDef_multiSpikedSqrt hV hθ_gt).isUnit
  set P₂ : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℂ :=
    Matrix.fromBlocks S (-(S * (V * C⁻¹))) 0 1
  have hP₂_det : IsUnit P₂.det := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]; exact hS_det
  have hS₂ : S * (A - V * C⁻¹ * Vᴴ) * S = Q - (E : ℂ) • 1 := by
    have hAC : A - V * C⁻¹ * Vᴴ = W - (E : ℂ) • (Matrix.multiSpikedCovariance 1 θ V)⁻¹ := by
      rw [Matrix.inv_multiSpikedCovariance hV hθ_gt, smul_sub, hCinv]
      have hdiag : V * Matrix.diagonal (fun j ↦ ((-(E * θ j / (1 + θ j)) : ℝ) : ℂ)) * Vᴴ =
          -((E : ℂ) • (V * Matrix.diagonal (fun j ↦ ((θ j / (1 + θ j) : ℝ) : ℂ)) * Vᴴ)) := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.neg_mul, ← Matrix.mul_neg]
        congr 2; ext i j; by_cases h : i = j
        · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.neg_apply, Matrix.smul_apply,
            smul_eq_mul]; push_cast; ring
        · simp [h]
      rw [hdiag, sub_neg_eq_add]; dsimp only [A]; abel
    rw [hAC, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hSinvS : S * (Matrix.multiSpikedCovariance 1 θ V)⁻¹ * S = 1 := by
      rw [← Matrix.multiSpikedSqrt_mul_self hV fun j ↦ (hθ_gt j).le, Matrix.mul_inv_rev]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv S hS_det, Matrix.one_mul, Matrix.nonsing_inv_mul S hS_det]
    rw [hSinvS]; simp only [Q, hS_eq]
  have hcongr₂ : P₂ * M * P₂ᴴ = Matrix.fromBlocks (Q - (E : ℂ) • 1) 0 0 C := by
    have hP₂H : P₂ᴴ = Matrix.fromBlocks S 0 (-(C⁻¹ * Vᴴ * S)) 1 := by
      simp [P₂, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_mul, hS_H, hCinv_H.eq,
        Matrix.mul_assoc]
    rw [hP₂H, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have h12 : S * V + -(S * (V * C⁻¹)) * C = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul C hC_det,
        Matrix.mul_one, add_neg_cancel]
    have h21 : Vᴴ * S + C * -(C⁻¹ * Vᴴ * S) = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv C hC_det,
        Matrix.one_mul, add_neg_cancel]
    have h11 : (S * A + -(S * (V * C⁻¹)) * Vᴴ) * S = Q - (E : ℂ) • 1 := by
      rw [← hS₂]; congr 1
      calc S * A + -(S * (V * C⁻¹)) * Vᴴ
          = S * A - S * (V * C⁻¹ * Vᴴ) := by
              rw [sub_eq_add_neg]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = S * (A - V * C⁻¹ * Vᴴ) := (Matrix.mul_sub S _ _).symm
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, h12, h21, h11]
  have hdet_iff : (Q - (E : ℂ) • 1).det = 0 ↔ Sec.det = 0 := by
    have hd1 := congrArg Matrix.det hcongr₁
    have hd2 := congrArg Matrix.det hcongr₂
    simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul,
      Matrix.det_conjTranspose, Fintype.card_fin] at hd1 hd2
    have hc_pow : (((-E⁻¹ : ℝ) : ℂ) ^ r) ≠ 0 :=
      pow_ne_zero r (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hE_pos.ne')))
    constructor
    · intro h0; rw [h0, zero_mul] at hd2
      have hM0 : M.det = 0 := ((mul_eq_zero.mp hd2).resolve_right
        (star_ne_zero.mpr hP₂_det.ne_zero) |> mul_eq_zero.mp).resolve_left hP₂_det.ne_zero
      rw [hM0, mul_zero, zero_mul] at hd1
      exact ((mul_eq_zero.mp hd1.symm).resolve_left hA_det.ne_zero |>
        mul_eq_zero.mp).resolve_left hc_pow
    · intro h0; rw [h0, mul_zero, mul_zero] at hd1
      have hM0 : M.det = 0 := ((mul_eq_zero.mp hd1).resolve_right
        (star_ne_zero.mpr hP₁_det.ne_zero) |> mul_eq_zero.mp).resolve_left hP₁_det.ne_zero
      rw [hM0, mul_zero, zero_mul] at hd2
      exact (mul_eq_zero.mp hd2.symm).resolve_right hC_det.ne_zero
  have hrank_eq : (Q - (E : ℂ) • 1).rank + r = p + Sec.rank := by
    have hP₁H_det : IsUnit P₁ᴴ.det := by rw [Matrix.det_conjTranspose]; exact hP₁_det.star
    have hP₂H_det : IsUnit P₂ᴴ.det := by rw [Matrix.det_conjTranspose]; exact hP₂_det.star
    have hr1 : M.rank = A.rank + (((-E⁻¹ : ℝ) : ℂ) • Sec).rank := by
      rw [← Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP₁_det,
        ← Matrix.rank_mul_eq_left_of_isUnit_det _ _ hP₁H_det, hcongr₁,
        rank_fromBlocks_zero hA (hSec.smul (Complex.conj_ofReal (-E⁻¹)))]
    have hr2 : M.rank = (Q - (E : ℂ) • 1).rank + C.rank := by
      rw [← Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP₂_det,
        ← Matrix.rank_mul_eq_left_of_isUnit_det _ _ hP₂H_det, hcongr₂,
        rank_fromBlocks_zero hQE hC]
    have hrA := rank_eq_card_of_isUnit_hermitian hA hA_unit
    have hrC := rank_eq_card_of_isUnit_hermitian hC ((Matrix.isUnit_iff_isUnit_det C).mpr hC_det)
    have hrSec : (((-E⁻¹ : ℝ) : ℂ) • Sec).rank = Sec.rank :=
      Matrix.rank_smul_of_mem_nonZeroDivisors Sec (mem_nonZeroDivisors_of_ne_zero
        (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hE_pos.ne'))))
    omega
  have hsig_eq : hQE.signature + ((#{j : Fin r | θ j < 0} : ℤ) - (#{j : Fin r | 0 < θ j} : ℤ)) =
      -(p : ℤ) - hSec.signature := by
    have hsig_eq_of_eq : ∀ {X Y : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℂ}
        (hX : X.IsHermitian) (hY : Y.IsHermitian), X = Y → hX.signature = hY.signature := by
      rintro X Y hX hY rfl; rfl
    have hSecScaled := hSec.smul (Complex.conj_ofReal (-E⁻¹))
    have hs1 : hM.signature = hA.signature - hSec.signature := by
      rw [← hM.signature_congr hP₁_det,
        hsig_eq_of_eq (Matrix.isHermitian_mul_mul_conjTranspose P₁ hM)
          (hA.fromBlocks Matrix.conjTranspose_zero hSecScaled) hcongr₁,
        Matrix.IsHermitian.signature_fromBlocks_zero hA hSecScaled,
        signature_ofReal_smul_of_neg hSec (neg_neg_of_pos (inv_pos.mpr hE_pos))]; ring
    have hs2 : hM.signature = hQE.signature + hC.signature := by
      rw [← hM.signature_congr hP₂_det,
        hsig_eq_of_eq (Matrix.isHermitian_mul_mul_conjTranspose P₂ hM)
          (hQE.fromBlocks Matrix.conjTranspose_zero hC) hcongr₂,
        Matrix.IsHermitian.signature_fromBlocks_zero hQE hC]
    have hsA : hA.signature = -(p : ℤ) := by
      have hneg_all (i : Fin p) : hA.eigenvalues i < 0 := by
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
        have hi : hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) := by
          rw [← hA.eigenvalues_apply_equivOfCardEq (e.symm i), e.apply_symm_apply]
        rw [hi, eigenvalues₀_sub_ofReal_smul_one hW E]
        have hlt := hE_gt (e (e.symm i)); rw [hW.eigenvalues_apply_equivOfCardEq] at hlt; linarith
      rw [hA.signature_def]
      have hterm (i : Fin p) :
          (if 0 < hA.eigenvalues i then (1 : ℤ)
            else if hA.eigenvalues i < 0 then -1 else 0) = -1 := by
        simp [hneg_all i, not_lt_of_gt (hneg_all i)]
      simp [hterm]
    have hsC : hC.signature = (#{j : Fin r | θ j < 0} : ℤ) - (#{j : Fin r | 0 < θ j} : ℤ) := by
      rw [show hC.signature = _ from Matrix.IsHermitian.signature_diagonal (𝕜 := ℂ) (d := c)]
      have hterm (j : Fin r) :
          (if 0 < c j then (1 : ℤ) else if c j < 0 then -1 else 0) =
          (if θ j < 0 then (1 : ℤ) else 0) - (if 0 < θ j then (1 : ℤ) else 0) := by
        have h1 : 0 < 1 + θ j := by linarith [hθ_gt j]
        rcases lt_or_gt_of_ne (hθ_ne j) with hlt | hgt
        · have hcpos : 0 < c j :=
            neg_pos.mpr (div_neg_of_pos_of_neg h1 (mul_neg_of_pos_of_neg hE_pos hlt))
          simp [hcpos, hlt, not_lt_of_gt hlt]
        · have hcneg : c j < 0 := neg_neg_of_pos (div_pos h1 (mul_pos hE_pos hgt))
          simp [hcneg, not_lt_of_gt hcneg, hgt, not_lt_of_gt hgt]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole]
    omega
  exact ⟨hdet_iff, hrank_eq, hsig_eq⟩

/-- **Secular determinant characterization**: for `E > 0` strictly above `spectrum W`, `E` is an
eigenvalue of `Q = S^{1/2} W S^{1/2}` iff `det (bbpSecularMatrix θ V W E) = 0`. -/
theorem det_sub_ofReal_eq_zero_iff_det_bbpSecularMatrix_eq_zero
    {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ} {W : Matrix (Fin p) (Fin p) ℂ}
    (hV : Vᴴ * V = 1) (hθ_gt : ∀ j, -1 < θ j) (hθ_ne : ∀ j, θ j ≠ 0)
    (hW : W.IsHermitian) {E : ℝ} (hE_pos : 0 < E) (hE_gt : ∀ i, hW.eigenvalues i < E) :
    (CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V) * W *
        CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V) - (E : ℂ) • 1).det = 0 ↔
      (bbpSecularMatrix θ V W (E : ℂ)).det = 0 :=
  (block_congruence_identities hV hθ_gt hθ_ne hW hE_pos hE_gt).1

/-- **Sylvester inertia eigenvalue counting (`>` version)**:
`#{i | E < λ_i(Q)} + #{j | θ_j < 0} = #{j | λ_j(Sec(E)) < 0}`. -/
theorem card_eigenvalues₀_gt_add_card_neg_eq_card_secular_lt
    {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ} {W : Matrix (Fin p) (Fin p) ℂ}
    (hV : Vᴴ * V = 1) (hθ_gt : ∀ j, -1 < θ j) (hθ_ne : ∀ j, θ j ≠ 0)
    (hW : W.IsHermitian) {E : ℝ} (hE_pos : 0 < E) (hE_gt : ∀ i, hW.eigenvalues i < E) :
    #{i : Fin (Fintype.card (Fin p)) |
        E < (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ V)
          hW).eigenvalues₀ i} + #{j : Fin r | θ j < 0} =
      #{j : Fin (Fintype.card (Fin r)) |
        (isHermitian_bbpSecularMatrix θ V hW E).eigenvalues₀ j < 0} := by
  obtain ⟨-, hrank, hsig⟩ := block_congruence_identities hV hθ_gt hθ_ne hW hE_pos hE_gt
  set hQ := Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ V) hW
  set hQE := hQ.sub ((Matrix.isHermitian_one (α := ℂ) (n := Fin p)).smul (Complex.conj_ofReal E))
  have hQ_cnt := (card_eigenvalues₀_pos_and_neg_from_rank_sig hQE).1
  have hSec_cnt := (card_eigenvalues₀_pos_and_neg_from_rank_sig
    (isHermitian_bbpSecularMatrix θ V hW E)).2
  have hshift : #{i : Fin (Fintype.card (Fin p)) | 0 < hQE.eigenvalues₀ i} =
      #{i : Fin (Fintype.card (Fin p)) | E < hQ.eigenvalues₀ i} := by
    congr 1; ext i; simp [eigenvalues₀_sub_ofReal_smul_one hQ E]
  have hr_split := card_neg_add_card_pos_eq hθ_ne
  omega

/-- **Sylvester inertia eigenvalue counting (`≥` version)**:
`#{i | E ≤ λ_i(Q)} + #{j | θ_j < 0} = #{j | λ_j(Sec(E)) ≤ 0}`. -/
theorem card_eigenvalues₀_ge_add_card_neg_eq_card_secular_le
    {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ} {W : Matrix (Fin p) (Fin p) ℂ}
    (hV : Vᴴ * V = 1) (hθ_gt : ∀ j, -1 < θ j) (hθ_ne : ∀ j, θ j ≠ 0)
    (hW : W.IsHermitian) {E : ℝ} (hE_pos : 0 < E) (hE_gt : ∀ i, hW.eigenvalues i < E) :
    #{i : Fin (Fintype.card (Fin p)) |
        E ≤ (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ V)
          hW).eigenvalues₀ i} + #{j : Fin r | θ j < 0} =
      #{j : Fin (Fintype.card (Fin r)) |
        (isHermitian_bbpSecularMatrix θ V hW E).eigenvalues₀ j ≤ 0} := by
  obtain ⟨-, hrank, hsig⟩ := block_congruence_identities hV hθ_gt hθ_ne hW hE_pos hE_gt
  set hQ := Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ V) hW
  set hQE := hQ.sub ((Matrix.isHermitian_one (α := ℂ) (n := Fin p)).smul (Complex.conj_ofReal E))
  set hSec := isHermitian_bbpSecularMatrix θ V hW E
  have hQ_neg := (card_eigenvalues₀_pos_and_neg_from_rank_sig hQE).2
  have hSec_pos := (card_eigenvalues₀_pos_and_neg_from_rank_sig hSec).1
  have hQ_comp : #{i : Fin (Fintype.card (Fin p)) | E ≤ hQ.eigenvalues₀ i} +
      #{i : Fin (Fintype.card (Fin p)) | hQE.eigenvalues₀ i < 0} = p := by
    have hshift : #{i : Fin (Fintype.card (Fin p)) | hQE.eigenvalues₀ i < 0} =
        #{i : Fin (Fintype.card (Fin p)) | ¬ E ≤ hQ.eigenvalues₀ i} := by
      congr 1; ext i; simp [eigenvalues₀_sub_ofReal_smul_one hQ E, not_le]
    rw [hshift, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin]
  have hSec_comp : #{j : Fin (Fintype.card (Fin r)) | hSec.eigenvalues₀ j ≤ 0} +
      #{j : Fin (Fintype.card (Fin r)) | 0 < hSec.eigenvalues₀ j} = r := by
    have hshift : #{j : Fin (Fintype.card (Fin r)) | 0 < hSec.eigenvalues₀ j} =
        #{j : Fin (Fintype.card (Fin r)) | ¬ hSec.eigenvalues₀ j ≤ 0} := by
      congr 1; ext j; simp [not_le]
    rw [hshift, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin]
  have hr_split := card_neg_add_card_pos_eq hθ_ne
  omega

/-- **Loewner monotonicity of the BBP secular matrix** on `(λ_max(W), ∞)`. -/
theorem posSemidef_bbpSecularMatrix_sub (θ : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℂ)
    {W : Matrix (Fin p) (Fin p) ℂ} (hW : W.PosSemidef) {E₁ E₂ : ℝ}
    (hE₁ : ∀ i, hW.isHermitian.eigenvalues i < E₁) (hle : E₁ ≤ E₂) :
    (bbpSecularMatrix θ V W (E₂ : ℂ) - bbpSecularMatrix θ V W (E₁ : ℂ)).PosSemidef := by
  have hE₂ : ∀ i, hW.isHermitian.eigenvalues i < E₂ := fun i ↦ (hE₁ i).trans_le hle
  have hsub : bbpSecularMatrix θ V W (E₂ : ℂ) - bbpSecularMatrix θ V W (E₁ : ℂ) =
      Vᴴ * ((E₂ : ℂ) • (W - (E₂ : ℂ) • 1)⁻¹ - (E₁ : ℂ) • (W - (E₁ : ℂ) • 1)⁻¹) * V := by
    rw [bbpSecularMatrix_def, bbpSecularMatrix_def, add_sub_add_left_eq_sub, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hsub]
  refine Matrix.PosSemidef.conjTranspose_mul_mul_same ?_ V
  rw [hW.isHermitian.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
        (notMem_spectrum_of_forall_eigenvalues_lt hW.isHermitian hE₂),
      hW.isHermitian.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
        (notMem_spectrum_of_forall_eigenvalues_lt hW.isHermitian hE₁),
      ← map_smul, ← map_smul, ← map_sub, Unitary.conjStarAlgAut_apply,
      Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  rw [show (E₂ : ℂ) • Matrix.diagonal (fun j ↦ ((hW.isHermitian.eigenvalues j : ℂ) - E₂)⁻¹) -
        (E₁ : ℂ) • Matrix.diagonal (fun j ↦ ((hW.isHermitian.eigenvalues j : ℂ) - E₁)⁻¹) =
      Matrix.diagonal (fun j ↦ (E₂ : ℂ) * ((hW.isHermitian.eigenvalues j : ℂ) - E₂)⁻¹ -
        (E₁ : ℂ) * ((hW.isHermitian.eigenvalues j : ℂ) - E₁)⁻¹) by
    ext i j; by_cases h : i = j <;> simp [h], Matrix.posSemidef_diagonal_iff]
  intro i; set t := hW.isHermitian.eigenvalues i
  have hd1 : 0 < E₁ - t := sub_pos.mpr (hE₁ i)
  have hd2 : 0 < E₂ - t := sub_pos.mpr (hE₂ i)
  have hreal : (E₂ : ℂ) * ((t : ℂ) - E₂)⁻¹ - (E₁ : ℂ) * ((t : ℂ) - E₁)⁻¹ =
      ((t * (E₂ - E₁) / ((E₂ - t) * (E₁ - t)) : ℝ) : ℂ) := by
    have h1 : (t : ℂ) - E₁ ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr (hE₁ i).ne)
    have h2 : (t : ℂ) - E₂ ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr (hE₂ i).ne)
    have h1' : (E₁ : ℂ) - t ≠ 0 := by exact_mod_cast hd1.ne'
    have h2' : (E₂ : ℂ) - t ≠ 0 := by exact_mod_cast hd2.ne'
    push_cast; field_simp [h1, h2, h1', h2']; ring
  rw [hreal]
  exact RCLike.ofReal_nonneg.mpr
    (div_nonneg (mul_nonneg (hW.eigenvalues_nonneg i) (sub_nonneg.mpr hle)) (mul_pos hd2 hd1).le)

/-- For strictly positive spikes, PSD secular matrix at `E > λ_max(W)` forces `λ_k(Q) ≤ E`. -/
theorem eigenvalues₀_le_of_posSemidef_bbpSecularMatrix
    {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ} {W : Matrix (Fin p) (Fin p) ℂ}
    (hV : Vᴴ * V = 1) (hθ_pos : ∀ j, 0 < θ j) (hW : W.IsHermitian) {E : ℝ}
    (hE_pos : 0 < E) (hE_gt : ∀ i, hW.eigenvalues i < E)
    (hSec_psd : (bbpSecularMatrix θ V W (E : ℂ)).PosSemidef)
    (k : Fin (Fintype.card (Fin p))) :
    (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ V)
      hW).eigenvalues₀ k ≤ E := by
  have hcnt := card_eigenvalues₀_gt_add_card_neg_eq_card_secular_lt hV
    (fun j ↦ by linarith [hθ_pos j]) (fun j ↦ (hθ_pos j).ne') hW hE_pos hE_gt
  have hzero : #{j : Fin (Fintype.card (Fin r)) |
      (isHermitian_bbpSecularMatrix θ V hW E).eigenvalues₀ j < 0} = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ↦
      not_lt.mpr (hSec_psd.eigenvalues₀_nonneg j))
  have hQ0 : #{i : Fin (Fintype.card (Fin p)) |
      E < (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ V)
        hW).eigenvalues₀ i} = 0 := by omega
  exact not_lt.mp ((Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hQ0)) (Finset.mem_univ k))

/-- For strictly positive spikes, positive-definite secular matrix at `E > λ_max(W)` forces
`λ_k(Q) < E`. -/
theorem eigenvalues₀_lt_of_posDef_bbpSecularMatrix
    {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ} {W : Matrix (Fin p) (Fin p) ℂ}
    (hV : Vᴴ * V = 1) (hθ_pos : ∀ j, 0 < θ j) (hW : W.IsHermitian) {E : ℝ}
    (hE_pos : 0 < E) (hE_gt : ∀ i, hW.eigenvalues i < E)
    (hSec_pd : (bbpSecularMatrix θ V W (E : ℂ)).PosDef)
    (k : Fin (Fintype.card (Fin p))) :
    (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ V)
      hW).eigenvalues₀ k < E := by
  have hcnt := card_eigenvalues₀_ge_add_card_neg_eq_card_secular_le hV
    (fun j ↦ by linarith [hθ_pos j]) (fun j ↦ (hθ_pos j).ne') hW hE_pos hE_gt
  have hzero : #{j : Fin (Fintype.card (Fin r)) |
      (isHermitian_bbpSecularMatrix θ V hW E).eigenvalues₀ j ≤ 0} = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ↦ not_le.mpr ?_)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))
    rw [← (isHermitian_bbpSecularMatrix θ V hW E).eigenvalues_apply_equivOfCardEq]
    exact hSec_pd.eigenvalues_pos (e j)
  have hQ0 : #{i : Fin (Fintype.card (Fin p)) |
      E ≤ (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ V)
        hW).eigenvalues₀ i} = 0 := by omega
  exact not_le.mp ((Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hQ0)) (Finset.mem_univ k))

/-! ### Part 3: Exact finite-sample outlier eigenvector alignment identities -/

/-- **Exact finite-sample outlier eigenvector identity**: for an eigenvector `u ≠ 0` of
`Q = S^{1/2} W S^{1/2}` with eigenvalue `lam > 0` strictly above `spectrum W`, the spike-space
vector `a = diag(θ) *ᵥ Vᴴ *ᵥ W *ᵥ S^{1/2} *ᵥ u` is nonzero, lies in
`ker (bbpSecularMatrix θ V W lam)`, determines `Vᴴ *ᵥ u` diagonally, and satisfies the exact
quadratic normalization identity for `‖u‖²`. -/
theorem eigenvector_alignment_identities
    {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ} {W : Matrix (Fin p) (Fin p) ℂ}
    (hV : Vᴴ * V = 1) (hθ_gt : ∀ j, -1 < θ j) (hθ_ne : ∀ j, θ j ≠ 0)
    (hW : W.IsHermitian) {lam : ℝ} (hlam_pos : 0 < lam) (hlam_gt : ∀ i, hW.eigenvalues i < lam)
    {u : EuclideanSpace ℂ (Fin p)} (hu_ne : u ≠ 0)
    (hu_eig : (CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V) * W *
      CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V)) *ᵥ u.ofLp = (lam : ℂ) • u.ofLp) :
    let S := CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V)
    let a : Fin r → ℂ :=
      Matrix.diagonal (fun j ↦ (θ j : ℂ)) *ᵥ (Vᴴ *ᵥ (W *ᵥ (S *ᵥ u.ofLp)))
    a ≠ 0 ∧
    Vᴴ *ᵥ u.ofLp = (lam : ℂ)⁻¹ •
      (Matrix.diagonal (fun k ↦ ((Real.sqrt (1 + θ k) / θ k : ℝ) : ℂ)) *ᵥ a) ∧
    bbpSecularMatrix θ V W (lam : ℂ) *ᵥ a = 0 ∧
    ‖u‖ ^ 2 = (star a ⬝ᵥ
      ((Vᴴ * (W - (lam : ℂ) • 1)⁻¹ * (W - (lam : ℂ) • 1)⁻¹ * V) *ᵥ a)).re -
      lam⁻¹ ^ 2 * ∑ k : Fin r, (1 + θ k) / θ k * ‖a k‖ ^ 2 := by
  intro S a
  have hS_eq : S = Matrix.multiSpikedSqrt θ V := Matrix.cfc_sqrt_multiSpikedCovariance hV hθ_gt
  have hS_H : S.IsHermitian := hS_eq ▸ Matrix.isHermitian_multiSpikedSqrt θ V
  have hS_sq : S * S = Matrix.multiSpikedCovariance 1 θ V :=
    hS_eq ▸ Matrix.multiSpikedSqrt_mul_self hV fun j ↦ (hθ_gt j).le
  set A : Matrix (Fin p) (Fin p) ℂ := W - (lam : ℂ) • 1
  have hA_det : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp
      (isUnit_sub_ofReal_smul_one_of_forall_eigenvalues_lt hW hlam_gt)
  have hAinv_H : A⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, hW.conjTranspose_inv_sub_smul_one, Complex.conj_ofReal]
  have hSW : W *ᵥ (S *ᵥ u.ofLp) + V *ᵥ a = (lam : ℂ) • (S *ᵥ u.ofLp) := by
    have hmul := congrArg (S *ᵥ ·) hu_eig
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec] at hmul
    rw [show S * (S * W * S) = (S * S) * W * S by simp only [Matrix.mul_assoc],
      hS_sq, Matrix.multiSpikedCovariance_def, RCLike.ofReal_one, one_smul] at hmul
    simp only [RCLike.ofReal_eq_complex_ofReal, Matrix.add_mul, Matrix.one_mul,
      Matrix.add_mulVec] at hmul
    simpa only [a, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hmul
  have hASu : A *ᵥ (S *ᵥ u.ofLp) = -(V *ᵥ a) := by
    dsimp only [A]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, hSW, sub_self])
  have hSu : S *ᵥ u.ofLp = -((A⁻¹ * V) *ᵥ a) := by
    have h := congrArg (A⁻¹ *ᵥ ·) hASu
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_det, Matrix.one_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec] at h
    exact h
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, Matrix.mulVec_zero, neg_zero] at hSu
    have hSinv := congrArg (Matrix.multiSpikedInvSqrt θ V *ᵥ ·) hSu
    rw [Matrix.mulVec_mulVec, hS_eq, Matrix.multiSpikedInvSqrt_mul_sqrt hV hθ_gt,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hSinv
    exact hu_ne (WithLp.ofLp_injective 2 hSinv)
  have hV_coord : ∀ k : Fin r,
      (((θ k)⁻¹ + 1 : ℝ) : ℂ) * a k = (lam : ℂ) * (Vᴴ *ᵥ (S *ᵥ u.ofLp)) k := by
    have h := congrArg (Vᴴ *ᵥ ·) hSW
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec a Vᴴ V, hV, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h
    intro k
    have hk := congrFun h k
    have hak : a k = (θ k : ℂ) * (Vᴴ *ᵥ (W *ᵥ (S *ᵥ u.ofLp))) k := by
      dsimp only [a]; rw [Matrix.mulVec_diagonal]
    have hvw : (Vᴴ *ᵥ (W *ᵥ (S *ᵥ u.ofLp))) k = ((θ k)⁻¹ : ℂ) * a k := by
      rw [hak, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (hθ_ne k), Complex.ofReal_one, one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvw] at hk
    push_cast; linear_combination hk
  have hVu : Vᴴ *ᵥ u.ofLp = (lam : ℂ)⁻¹ •
      (Matrix.diagonal (fun k ↦ ((Real.sqrt (1 + θ k) / θ k : ℝ) : ℂ)) *ᵥ a) := by
    ext k
    have hk := hV_coord k
    have hVS : (Vᴴ *ᵥ (S *ᵥ u.ofLp)) k = (Real.sqrt (1 + θ k) : ℂ) * (Vᴴ *ᵥ u.ofLp) k := by
      rw [Matrix.mulVec_mulVec, hS_eq, Matrix.conjTranspose_mul_multiSpikedSqrt hV,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    rw [hVS] at hk
    have hsq : Real.sqrt (1 + θ k) ^ 2 = 1 + θ k := Real.sq_sqrt (by linarith [hθ_gt k])
    have hsr_ne : (Real.sqrt (1 + θ k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith [hθ_gt k])).ne'
    have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
    apply mul_left_cancel₀ (mul_ne_zero hlam_ne hsr_ne)
    rw [mul_assoc, ← hk]
    have hreal : ((θ k)⁻¹ + 1 : ℝ) =
        lam * Real.sqrt (1 + θ k) * (lam⁻¹ * (Real.sqrt (1 + θ k) / θ k)) := by
      field_simp [hlam_pos.ne', hθ_ne k]; nlinarith
    have hc : (((θ k)⁻¹ + 1 : ℝ) : ℂ) =
        (lam : ℂ) * (Real.sqrt (1 + θ k) : ℂ) *
          ((lam : ℂ)⁻¹ * ((Real.sqrt (1 + θ k) / θ k : ℝ) : ℂ)) := by exact_mod_cast hreal
    rw [hc]; ring
  have hSec : bbpSecularMatrix θ V W (lam : ℂ) *ᵥ a = 0 := by
    ext k
    rw [bbpSecularMatrix_def, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hV_coord k, hSu]
    simp only [Matrix.mulVec_neg, Pi.neg_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, mul_neg,
      Pi.zero_apply, A, neg_add_cancel]
  have hnorm : ‖u‖ ^ 2 = (star a ⬝ᵥ ((Vᴴ * A⁻¹ * A⁻¹ * V) *ᵥ a)).re -
      lam⁻¹ ^ 2 * ∑ k : Fin r, (1 + θ k) / θ k * ‖a k‖ ^ 2 := by
    have h1 : star (S *ᵥ u.ofLp) ⬝ᵥ (S *ᵥ u.ofLp) = star a ⬝ᵥ ((Vᴴ * A⁻¹ * A⁻¹ * V) *ᵥ a) := by
      rw [hSu, star_neg, neg_dotProduct, dotProduct_neg, neg_neg, Matrix.star_mulVec,
        Matrix.conjTranspose_mul, hAinv_H.eq, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec]
      simp only [Matrix.mul_assoc]
    have h2 : star (S *ᵥ u.ofLp) ⬝ᵥ (S *ᵥ u.ofLp) =
        star u.ofLp ⬝ᵥ u.ofLp +
          star (Vᴴ *ᵥ u.ofLp) ⬝ᵥ (Matrix.diagonal (fun j ↦ (θ j : ℂ)) *ᵥ (Vᴴ *ᵥ u.ofLp)) := by
      have hlhs : star (S *ᵥ u.ofLp) ⬝ᵥ (S *ᵥ u.ofLp) =
          star u.ofLp ⬝ᵥ (Matrix.multiSpikedCovariance 1 θ V *ᵥ u.ofLp) := by
        rw [Matrix.star_mulVec, hS_H.eq, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          ← Matrix.dotProduct_mulVec, hS_sq]
      rw [hlhs, Matrix.multiSpikedCovariance_def, RCLike.ofReal_one, one_smul]
      simp only [RCLike.ofReal_eq_complex_ofReal, Matrix.add_mulVec, Matrix.one_mulVec,
        dotProduct_add]
      congr 1
      have hsy : star (Vᴴ *ᵥ u.ofLp) = star u.ofLp ᵥ* V := by
        ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
      rw [hsy, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hre := congrArg Complex.re (h1.symm.trans h2)
    rw [Complex.add_re] at hre
    have hu_sq : (star u.ofLp ⬝ᵥ u.ofLp).re = ‖u‖ ^ 2 := by
      have h := EuclideanSpace.inner_eq_star_dotProduct u u
      rw [dotProduct_comm] at h
      have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
      rw [h] at h2
      simpa [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] using congrArg Complex.re h2
    have htail : (star (Vᴴ *ᵥ u.ofLp) ⬝ᵥ
        (Matrix.diagonal (fun j ↦ (θ j : ℂ)) *ᵥ (Vᴴ *ᵥ u.ofLp))).re =
        lam⁻¹ ^ 2 * ∑ k : Fin r, (1 + θ k) / θ k * ‖a k‖ ^ 2 := by
      have hterm (k : Fin r) : (star ((Vᴴ *ᵥ u.ofLp) k) * ((θ k : ℂ) * (Vᴴ *ᵥ u.ofLp) k)).re =
          lam⁻¹ ^ 2 * ((1 + θ k) / θ k * ‖a k‖ ^ 2) := by
        rw [mul_left_comm, Complex.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, hVu]
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, norm_mul, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, div_pow,
          Real.sq_sqrt (by linarith [hθ_gt k] : 0 ≤ 1 + θ k)]
        field_simp [hθ_ne k]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum, hterm,
        ← Finset.mul_sum]
    linarith
  exact ⟨ha_ne, hVu, hSec, hnorm⟩

/-- Exact spike-alignment norm formula from `eigenvector_alignment_identities`. -/
theorem norm_inner_sq_spike_eq_of_eigenvector
    {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ} {W : Matrix (Fin p) (Fin p) ℂ}
    (hV : Vᴴ * V = 1) (hθ_gt : ∀ j, -1 < θ j) (hθ_ne : ∀ j, θ j ≠ 0)
    (hW : W.IsHermitian) {lam : ℝ} (hlam_pos : 0 < lam) (hlam_gt : ∀ i, hW.eigenvalues i < lam)
    {u : EuclideanSpace ℂ (Fin p)} (hu_ne : u ≠ 0)
    (hu_eig : (CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V) * W *
      CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V)) *ᵥ u.ofLp = (lam : ℂ) • u.ofLp)
    (k : Fin r) :
    let a := Matrix.diagonal (fun j ↦ (θ j : ℂ)) *ᵥ
      (Vᴴ *ᵥ (W *ᵥ (CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V) *ᵥ u.ofLp)))
    ‖⟪u, WithLp.toLp 2 (fun i ↦ V i k)⟫_ℂ‖ ^ 2 =
      ((1 + θ k) / (lam ^ 2 * θ k ^ 2)) * ‖a k‖ ^ 2 := by
  intro a
  obtain ⟨_, hVu, _, _⟩ :=
    eigenvector_alignment_identities hV hθ_gt hθ_ne hW hlam_pos hlam_gt hu_ne hu_eig
  have hinn : ‖⟪u, WithLp.toLp 2 (fun i ↦ V i k)⟫_ℂ‖ = ‖(Vᴴ *ᵥ u.ofLp) k‖ := by
    rw [norm_inner_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  rw [hinn, hVu]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, div_pow,
    Real.sq_sqrt (by linarith [hθ_gt k] : 0 ≤ 1 + θ k)]
  have hak : ‖a k‖ ^ 2 = θ k ^ 2 * ‖(Vᴴ *ᵥ (W *ᵥ
      (CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V) *ᵥ u.ofLp))) k‖ ^ 2 := by
    simp only [a, Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs]
  rw [hak]; field_simp [hlam_pos.ne', hθ_ne k]

/-! ### Part 4: Spectral resolvent expansion, Poisson lower bound & Woodbury identity -/

/-- Spectral expansion of a Hermitian resolvent bilinear form `star v₁ ⬝ᵥ (Q - z • 1)⁻¹ *ᵥ v₂`. -/
theorem quadratic_form_inv_sub_eq_sum {Q : Matrix (Fin p) (Fin p) ℂ} (hQ : Q.IsHermitian)
    {z : ℂ} (hz : z ∉ spectrum ℂ Q) (v₁ v₂ : Fin p → ℂ) :
    let U : Matrix (Fin p) (Fin p) ℂ := hQ.eigenvectorUnitary.val
    star v₁ ⬝ᵥ ((Q - z • 1)⁻¹ *ᵥ v₂) =
      ∑ k : Fin p, star ((Uᴴ *ᵥ v₁) k) * (((hQ.eigenvalues k : ℂ) - z)⁻¹ * (Uᴴ *ᵥ v₂) k) := by
  intro U
  rw [hQ.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hz, Unitary.conjStarAlgAut_apply]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  have hsw : star (Uᴴ *ᵥ v₁) = star v₁ ᵥ* U := by
    ext k; simp [U, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  calc star v₁ ⬝ᵥ
        ((U * Matrix.diagonal (fun k ↦ ((hQ.eigenvalues k : ℂ) - z)⁻¹) * Uᴴ) *ᵥ v₂)
      = (star v₁ ᵥ* U) ⬝ᵥ
          (Matrix.diagonal (fun k ↦ ((hQ.eigenvalues k : ℂ) - z)⁻¹) *ᵥ (Uᴴ *ᵥ v₂)) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.mul_assoc]
    _ = ∑ k : Fin p,
          star ((Uᴴ *ᵥ v₁) k) * (((hQ.eigenvalues k : ℂ) - z)⁻¹ * (Uᴴ *ᵥ v₂) k) := by
          rw [← hsw]; simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]

/-- Spectral Poisson-kernel expansion of `Im (star v ⬝ᵥ (Q - (E + i η) • 1)⁻¹ *ᵥ v)`. -/
theorem im_quadratic_form_inv_sub_eq_sum {Q : Matrix (Fin p) (Fin p) ℂ} (hQ : Q.IsHermitian)
    {E η : ℝ} (hη : 0 < η) (v : Fin p → ℂ) :
    let U : Matrix (Fin p) (Fin p) ℂ := hQ.eigenvectorUnitary.val
    (star v ⬝ᵥ ((Q - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ *ᵥ v)).im =
      ∑ k : Fin p, (η / ((hQ.eigenvalues k - E) ^ 2 + η ^ 2)) * ‖(Uᴴ *ᵥ v) k‖ ^ 2 := by
  intro U
  set z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  have hz_not : z ∉ spectrum ℂ Q := by
    rw [hQ.spectrum_eq_image_range]; rintro ⟨_, ⟨k, rfl⟩, hk⟩
    have := congrArg Complex.im hk; simp [z] at this; exact hη.ne' this.symm
  rw [quadratic_form_inv_sub_eq_sum hQ hz_not v v, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : star ((Uᴴ *ᵥ v) k) * (((hQ.eigenvalues k : ℂ) - z)⁻¹ * (Uᴴ *ᵥ v) k) =
      ((hQ.eigenvalues k : ℂ) - z)⁻¹ * ((‖(Uᴴ *ᵥ v) k‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, Complex.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow]
  have him : (((hQ.eigenvalues k : ℂ) - z)⁻¹).im = η / ((hQ.eigenvalues k - E) ^ 2 + η ^ 2) := by
    rw [Complex.inv_im, Complex.normSq_apply]; simp [z, sq]
  rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, him]

/-- **Spectral Poisson-kernel lower bound**: for any unit eigenvector `u` of `Q` with eigenvalue
`lam`, any vector `v`, and `z = E + i η` (`η > 0`),
`‖⟪u, v⟫‖² * η / ((lam - E)² + η²) ≤ Im (star v ⬝ᵥ (Q - z • 1)⁻¹ *ᵥ v)`. -/
theorem norm_inner_sq_mul_le_im_resolvent {Q : Matrix (Fin p) (Fin p) ℂ} (hQ : Q.IsHermitian)
    {lam E η : ℝ} (hη : 0 < η) {u : EuclideanSpace ℂ (Fin p)} (hu_norm : ‖u‖ = 1)
    (hu_eig : Q *ᵥ u.ofLp = (lam : ℂ) • u.ofLp) (v : EuclideanSpace ℂ (Fin p)) :
    ‖⟪u, v⟫_ℂ‖ ^ 2 * (η / ((lam - E) ^ 2 + η ^ 2)) ≤
      (star v.ofLp ⬝ᵥ ((Q - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ *ᵥ v.ofLp)).im := by
  set b := hQ.eigenvectorBasis
  set U : Matrix (Fin p) (Fin p) ℂ := hQ.eigenvectorUnitary.val
  have hQ_res : (star v.ofLp ⬝ᵥ ((Q - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ *ᵥ v.ofLp)).im =
      ∑ k : Fin p, (η / ((hQ.eigenvalues k - E) ^ 2 + η ^ 2)) * ‖⟪b k, v⟫_ℂ‖ ^ 2 := by
    rw [im_quadratic_form_inv_sub_eq_sum hQ hη v.ofLp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  set S_lam : Finset (Fin p) := Finset.univ.filter fun k ↦ hQ.eigenvalues k = lam
  have hzero_off (k : Fin p) (hk : k ∉ S_lam) : ⟪b k, u⟫_ℂ = 0 := by
    have hne : hQ.eigenvalues k ≠ lam := by simpa [S_lam] using hk
    have h1 : ⟪b k, Q.toEuclideanLin u⟫_ℂ = (lam : ℂ) * ⟪b k, u⟫_ℂ := by
      have : Q.toEuclideanLin u = (lam : ℂ) • u := by
        apply WithLp.ofLp_injective 2; simpa [Matrix.toLpLin_apply] using hu_eig
      rw [this, inner_smul_right]
    have h2 : ⟪b k, Q.toEuclideanLin u⟫_ℂ = (hQ.eigenvalues k : ℂ) * ⟪b k, u⟫_ℂ := by
      rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ) (b k) u,
        hQ.toEuclideanLin_eigenvectorBasis k, inner_smul_left, RCLike.conj_ofReal]
      simp only [RCLike.ofReal_eq_complex_ofReal]; rfl
    have hdiff : ((hQ.eigenvalues k - lam : ℝ) : ℂ) * ⟪b k, u⟫_ℂ = 0 := by
      push_cast; linear_combination h2.symm.trans h1
    exact (mul_eq_zero.mp hdiff).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
  have hu_exp : u = ∑ k ∈ S_lam, ⟪b k, u⟫_ℂ • b k := by
    conv_lhs => rw [← b.sum_repr' u]
    exact (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by simp [hzero_off k hk]).symm
  have hsum_u : ∑ k ∈ S_lam, ‖⟪b k, u⟫_ℂ‖ ^ 2 = 1 := by
    have h := b.sum_sq_norm_inner_right u; rw [hu_norm, one_pow] at h
    rw [← h]
    exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by simp [hzero_off k hk]
  have hcs : ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ ∑ k ∈ S_lam, ‖⟪b k, v⟫_ℂ‖ ^ 2 := by
    have hexp : ⟪u, v⟫_ℂ = ∑ k ∈ S_lam, star ⟪b k, u⟫_ℂ * ⟪b k, v⟫_ℂ := by
      conv_lhs => rw [hu_exp]
      simp only [sum_inner, inner_smul_left, Complex.star_def]
    have htri : ‖⟪u, v⟫_ℂ‖ ≤ ∑ k ∈ S_lam, ‖⟪b k, u⟫_ℂ‖ * ‖⟪b k, v⟫_ℂ‖ := by
      rw [hexp]
      exact (norm_sum_le _ _).trans_eq
        (Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_star])
    calc ‖⟪u, v⟫_ℂ‖ ^ 2
        ≤ (∑ k ∈ S_lam, ‖⟪b k, u⟫_ℂ‖ * ‖⟪b k, v⟫_ℂ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ k ∈ S_lam, ‖⟪b k, u⟫_ℂ‖ ^ 2) * (∑ k ∈ S_lam, ‖⟪b k, v⟫_ℂ‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq S_lam _ _
      _ = ∑ k ∈ S_lam, ‖⟪b k, v⟫_ℂ‖ ^ 2 := by rw [hsum_u, one_mul]
  rw [hQ_res]
  calc ‖⟪u, v⟫_ℂ‖ ^ 2 * (η / ((lam - E) ^ 2 + η ^ 2))
      ≤ (∑ k ∈ S_lam, ‖⟪b k, v⟫_ℂ‖ ^ 2) * (η / ((lam - E) ^ 2 + η ^ 2)) :=
        mul_le_mul_of_nonneg_right hcs (div_nonneg hη.le (by positivity))
    _ = ∑ k ∈ S_lam, (η / ((hQ.eigenvalues k - E) ^ 2 + η ^ 2)) * ‖⟪b k, v⟫_ℂ‖ ^ 2 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [(Finset.mem_filter.mp hk).2, mul_comm]
    _ ≤ ∑ k : Fin p, (η / ((hQ.eigenvalues k - E) ^ 2 + η ^ 2)) * ‖⟪b k, v⟫_ℂ‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun k ↦
          mul_nonneg (div_nonneg hη.le (by positivity)) (sq_nonneg _)

private lemma isUnit_one_add_mul_comm {X : Matrix (Fin p) (Fin r) ℂ} {Y : Matrix (Fin r) (Fin p) ℂ}
    (h : IsUnit (1 + X * Y)) : IsUnit (1 + Y * X) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h
  have hmul : (1 + Y * X) * (1 - Y * (1 + X * Y)⁻¹ * X) = 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul]
    have hfact : Y * (1 + X * Y)⁻¹ * X + Y * X * (Y * (1 + X * Y)⁻¹ * X) = Y * X := by
      calc Y * (1 + X * Y)⁻¹ * X + Y * X * (Y * (1 + X * Y)⁻¹ * X)
          = Y * ((1 + X * Y) * (1 + X * Y)⁻¹) * X := by
              rw [Matrix.add_mul, Matrix.one_mul]
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = Y * X := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    have hsub : 1 + Y * X - (Y * (1 + X * Y)⁻¹ * X + Y * X * (Y * (1 + X * Y)⁻¹ * X)) = 1 := by
      rw [hfact, add_sub_cancel_right]
    simpa only [Matrix.add_mul, Matrix.one_mul, sub_eq_add_neg, add_assoc] using hsub
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one
      (by rw [← Matrix.det_mul, hmul, Matrix.det_one])))

private lemma isUnit_sub_smul_one_of_im_ne_zero {M : Matrix (Fin p) (Fin p) ℂ}
    (hM : M.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) : IsUnit (M - z • 1) := by
  have hnot : z ∉ spectrum ℂ M := by
    rw [hM.spectrum_eq_image_range]; rintro ⟨_, ⟨i, rfl⟩, hi⟩
    have := congrArg Complex.im hi; simp at this; exact hz this.symm
  simpa [Algebra.algebraMap_eq_smul_one] using (spectrum.notMem_iff.mp hnot).neg

private lemma woodbury_B_eq {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    {W : Matrix (Fin p) (Fin p) ℂ} (hV : Vᴴ * V = 1) (hθ : ∀ j, -1 < θ j) (z : ℂ) :
    let S := Matrix.multiSpikedSqrt θ V
    let Q := CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V) * W *
      CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V)
    let Dr := Matrix.diagonal (fun j ↦ ((θ j / (1 + θ j) : ℝ) : ℂ))
    (W - z • 1) + V * (z • Dr) * Vᴴ = S⁻¹ * (Q - z • 1) * S⁻¹ := by
  intro S Q Dr
  have hS_eq : CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V) = S :=
    Matrix.cfc_sqrt_multiSpikedCovariance hV hθ
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (Matrix.posDef_multiSpikedSqrt hV hθ).isUnit
  have hSinv2 : S⁻¹ * S⁻¹ = (Matrix.multiSpikedCovariance 1 θ V)⁻¹ := by
    rw [← Matrix.multiSpikedSqrt_mul_self hV fun j ↦ (hθ j).le, Matrix.mul_inv_rev]
  have hSinvQSinv : S⁻¹ * Q * S⁻¹ = W := by
    dsimp only [Q]; rw [hS_eq]
    calc S⁻¹ * (S * W * S) * S⁻¹
        = (S⁻¹ * S) * W * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = W := by rw [Matrix.nonsing_inv_mul S hS_det, Matrix.mul_nonsing_inv S hS_det,
            Matrix.one_mul, Matrix.mul_one]
  have hmid : S⁻¹ * (z • (1 : Matrix (Fin p) (Fin p) ℂ)) * S⁻¹ =
      z • (Matrix.multiSpikedCovariance 1 θ V)⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSinv2]
  rw [Matrix.mul_sub, Matrix.sub_mul, hSinvQSinv, hmid, Matrix.inv_multiSpikedCovariance hV hθ,
    smul_sub, Matrix.mul_smul, Matrix.smul_mul]
  abel

/-- Invertibility of the Woodbury denominator `1 + z • diag(θ_j / (1 + θ_j)) * Vᴴ (W - z I)⁻¹ V`
whenever `z.im ≠ 0`, `Vᴴ * V = 1`, and `∀ j, -1 < θ j`. -/
theorem isUnit_woodbury_denom {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    {W : Matrix (Fin p) (Fin p) ℂ} (hV : Vᴴ * V = 1) (hθ : ∀ j, -1 < θ j)
    (hW : W.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (1 + z • (Matrix.diagonal (fun j ↦ ((θ j / (1 + θ j) : ℝ) : ℂ)) *
      (Vᴴ * (W - z • 1)⁻¹ * V))) := by
  set S := Matrix.multiSpikedSqrt θ V
  set Q := CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V) * W *
    CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V)
  set Dr := Matrix.diagonal (fun j ↦ ((θ j / (1 + θ j) : ℝ) : ℂ))
  have hS_unit : IsUnit S := (Matrix.posDef_multiSpikedSqrt hV hθ).isUnit
  have hA_unit : IsUnit (W - z • 1) := isUnit_sub_smul_one_of_im_ne_zero hW hz
  have hQ_unit : IsUnit (Q - z • 1) :=
    isUnit_sub_smul_one_of_im_ne_zero
      (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ V) hW) hz
  have hB_unit : IsUnit ((W - z • 1) + V * (z • Dr) * Vᴴ) := by
    rw [woodbury_B_eq hV hθ z]
    have hSinv_unit : IsUnit S⁻¹ :=
      (Matrix.isUnit_iff_isUnit_det _).mpr
        (Matrix.isUnit_nonsing_inv_det S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit))
    exact (hSinv_unit.mul hQ_unit).mul hSinv_unit
  have hAinv_unit : IsUnit (W - z • 1)⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_nonsing_inv_det _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit))
  have h1XY : IsUnit (1 + ((W - z • 1)⁻¹ * V) * ((z • Dr) * Vᴴ)) := by
    have hfact : 1 + ((W - z • 1)⁻¹ * V) * ((z • Dr) * Vᴴ) =
        (W - z • 1)⁻¹ * ((W - z • 1) + V * (z • Dr) * Vᴴ) := by
      rw [Matrix.mul_add, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit)]
      simp only [Matrix.mul_assoc]
    rw [hfact]; exact hAinv_unit.mul hB_unit
  simpa only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] using
    isUnit_one_add_mul_comm h1XY

/-- **Exact Woodbury resolvent identity** for spiked sample covariance matrices on `ℂ \ ℝ`:
`Vᴴ (Q - z I)⁻¹ V = A_inv * R * (1 + z • D_ratio * R)⁻¹ * A_inv`. -/
theorem woodbury_spiked_resolvent {θ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℂ}
    {W : Matrix (Fin p) (Fin p) ℂ} (hV : Vᴴ * V = 1) (hθ : ∀ j, -1 < θ j)
    (hW : W.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    let Q := CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V) * W *
      CFC.sqrt (Matrix.multiSpikedCovariance 1 θ V)
    let R := Vᴴ * (W - z • 1)⁻¹ * V
    let Ainv := Matrix.diagonal (fun j ↦ ((Real.sqrt (1 + θ j))⁻¹ : ℂ))
    let Dr := Matrix.diagonal (fun j ↦ ((θ j / (1 + θ j) : ℝ) : ℂ))
    Vᴴ * (Q - z • 1)⁻¹ * V = Ainv * R * (1 + z • (Dr * R))⁻¹ * Ainv := by
  intro Q R Ainv Dr
  set S := Matrix.multiSpikedSqrt θ V
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (Matrix.posDef_multiSpikedSqrt hV hθ).isUnit
  have hA_det : IsUnit (W - z • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sub_smul_one_of_im_ne_zero hW hz)
  have hQ_det : IsUnit (Q - z • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sub_smul_one_of_im_ne_zero
      (Matrix.isHermitian_sqrt_mul_mul_sqrt (Matrix.multiSpikedCovariance 1 θ V) hW) hz)
  set B := (W - z • 1) + V * (z • Dr) * Vᴴ
  have hB_eq : B = S⁻¹ * (Q - z • 1) * S⁻¹ := woodbury_B_eq hV hθ z
  have hB_det : IsUnit B.det := by
    rw [hB_eq, Matrix.det_mul, Matrix.det_mul]
    exact ((Matrix.isUnit_nonsing_inv_det S hS_det).mul hQ_det).mul
      (Matrix.isUnit_nonsing_inv_det S hS_det)
  have hQinv : (Q - z • 1)⁻¹ = S⁻¹ * B⁻¹ * S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    have hQB : Q - z • 1 = S * B * S := by
      rw [hB_eq]
      calc Q - z • 1 = (S * S⁻¹) * (Q - z • 1) * (S⁻¹ * S) := by
              rw [Matrix.mul_nonsing_inv S hS_det, Matrix.nonsing_inv_mul S hS_det, Matrix.one_mul,
                Matrix.mul_one]
        _ = S * (S⁻¹ * (Q - z • 1) * S⁻¹) * S := by simp only [Matrix.mul_assoc]
    rw [hQB]
    calc S * B * S * (S⁻¹ * B⁻¹ * S⁻¹)
        = S * (B * ((S * S⁻¹) * B⁻¹)) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv S hS_det, Matrix.one_mul, Matrix.mul_nonsing_inv B hB_det,
            Matrix.mul_one, Matrix.mul_nonsing_inv S hS_det]
  have hR_eq : (Vᴴ * B⁻¹ * V) * (1 + z • (Dr * R)) = R := by
    have hinv_id : (W - z • 1)⁻¹ = B⁻¹ + B⁻¹ * V * (z • Dr) * Vᴴ * (W - z • 1)⁻¹ := by
      calc (W - z • 1)⁻¹ = B⁻¹ * B * (W - z • 1)⁻¹ := by
              rw [Matrix.nonsing_inv_mul B hB_det, Matrix.one_mul]
        _ = B⁻¹ * (W - z • 1) * (W - z • 1)⁻¹ +
              B⁻¹ * (V * (z • Dr) * Vᴴ) * (W - z • 1)⁻¹ := by
              dsimp only [B]; rw [Matrix.mul_add, Matrix.add_mul]
        _ = B⁻¹ + B⁻¹ * V * (z • Dr) * Vᴴ * (W - z • 1)⁻¹ := by
              rw [Matrix.mul_assoc B⁻¹, Matrix.mul_nonsing_inv _ hA_det, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    calc (Vᴴ * B⁻¹ * V) * (1 + z • (Dr * R))
        = Vᴴ * B⁻¹ * V + Vᴴ * (B⁻¹ * V * (z • Dr) * Vᴴ * (W - z • 1)⁻¹) * V := by
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
            simp only [R, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = Vᴴ * (B⁻¹ + B⁻¹ * V * (z • Dr) * Vᴴ * (W - z • 1)⁻¹) * V := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = R := by rw [← hinv_id]
  have hD_det : IsUnit (1 + z • (Dr * R)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_woodbury_denom hV hθ hW hz)
  have hBinv_V : Vᴴ * B⁻¹ * V = R * (1 + z • (Dr * R))⁻¹ := by
    calc Vᴴ * B⁻¹ * V
        = (Vᴴ * B⁻¹ * V) * ((1 + z • (Dr * R)) * (1 + z • (Dr * R))⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hD_det, Matrix.mul_one]
      _ = ((Vᴴ * B⁻¹ * V) * (1 + z • (Dr * R))) * (1 + z • (Dr * R))⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = R * (1 + z • (Dr * R))⁻¹ := by rw [hR_eq]
  calc Vᴴ * (Q - z • 1)⁻¹ * V
      = (Vᴴ * S⁻¹) * B⁻¹ * (S⁻¹ * V) := by rw [hQinv]; simp only [Matrix.mul_assoc]
    _ = (Ainv * Vᴴ) * B⁻¹ * (V * Ainv) := by
        rw [Matrix.inv_multiSpikedSqrt hV hθ, Matrix.conjTranspose_mul_multiSpikedInvSqrt hV,
          Matrix.multiSpikedInvSqrt_mul hV]
    _ = Ainv * (Vᴴ * B⁻¹ * V) * Ainv := by simp only [Matrix.mul_assoc]
    _ = Ainv * R * (1 + z • (Dr * R))⁻¹ * Ainv := by rw [hBinv_V]; simp only [Matrix.mul_assoc]

end ProbabilityTheory
