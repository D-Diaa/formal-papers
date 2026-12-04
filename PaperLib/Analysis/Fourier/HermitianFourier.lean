/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.HermitianFrobenius
public import PaperLib.Probability.RandomMatrixUniversality.ComplexHCIZ
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Topology.UniformSpace.Matrix

/-!
# Fourier Transform, Inversion, and HCIZ Orbital Reduction on Hermitian Matrices

Harmonic analysis on `selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)` built on
`PaperLib.Analysis.Fourier.HermitianFrobenius` and
`PaperLib.Probability.RandomMatrixUniversality.ComplexHCIZ`.

## Main declarations

* `HermitianMatrix.hermitianFourier`, `HermitianMatrix.hermitianFourier_def`: Fourier
  transform `∫ A, exp(-i Tr(AB)) f(A) dμ_N(A)` with respect to `hermitianLebesgue N`.
* `HermitianMatrix.fourier_eq_hermitianFourier`,
  `HermitianMatrix.hermitianFourier_eq_fourier`: exact `2 ^ (N * (N - 1) / 2)` and `2π`
  normalization bridge to Mathlib's Euclidean `𝓕 f`.
* `HermitianMatrix.hermitianFourier_inversion`,
  `HermitianMatrix.integrable_hermitianFourier_schwartz`,
  `HermitianMatrix.hermitianFourier_inversion_schwartz`: Fourier inversion with prefactor
  `(2 ^ N * π ^ (N ^ 2))⁻¹` for integrable and Schwartz functions.
* `HermitianMatrix.hermitianFourier_hermitianConj`,
  `HermitianMatrix.integral_unitaryInvariant_mul_exp_trace_eq_hciz`,
  `HermitianMatrix.hermitianFourier_diag_eq_hciz`: unitary conjugation invariance and HCIZ
  orbital reduction of unitary-invariant Fourier inversion.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Matrix Module ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal FourierTransform HermitianMatrix.Frobenius
open scoped Matrix RealInnerProductSpace Topology

namespace HermitianMatrix

private lemma isHermitian_coe {N : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    (A : Matrix (Fin N) (Fin N) ℂ).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2

private lemma cVol_pos (N : ℕ) : 0 < Real.rpow 2 ((N : ℝ) * ((N : ℝ) - 1) / 2) :=
  Real.rpow_pos_of_pos two_pos _

private lemma cVol_sq_mul_inv_pow (N : ℕ) :
    ((Real.rpow 2 ((N : ℝ) * ((N : ℝ) - 1) / 2) : ℂ) ^ 2) *
        (((2 * Real.pi) ^ (N ^ 2) : ℝ) : ℂ)⁻¹ =
      ((2 : ℂ) ^ N * (Real.pi : ℂ) ^ (N ^ 2))⁻¹ := by
  have h : Real.rpow 2 ((N : ℝ) * ((N : ℝ) - 1) / 2) ^ 2 * ((2 * Real.pi) ^ (N ^ 2))⁻¹ =
      ((2 : ℝ) ^ N * Real.pi ^ (N ^ 2))⁻¹ := by
    have hle : N ≤ N * N := by nlinarith
    have hc2 : Real.rpow 2 ((N : ℝ) * ((N : ℝ) - 1) / 2) ^ 2 = (2 : ℝ) ^ (N * N - N) := by
      rw [sq, show Real.rpow 2 ((N : ℝ) * ((N : ℝ) - 1) / 2) =
          (2 : ℝ) ^ ((N : ℝ) * ((N : ℝ) - 1) / 2) from rfl, ← Real.rpow_add two_pos,
        show (N : ℝ) * ((N : ℝ) - 1) / 2 + (N : ℝ) * ((N : ℝ) - 1) / 2 =
            ((N * N - N : ℕ) : ℝ) by rw [Nat.cast_sub hle, Nat.cast_mul]; ring,
        Real.rpow_natCast]
    have hpow : (2 : ℝ) ^ (N * N) = (2 : ℝ) ^ (N * N - N) * (2 : ℝ) ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hc2, mul_pow, mul_inv, ← mul_assoc, sq, hpow, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul, mul_inv]
  exact_mod_cast h

/-- Fourier transform on `N × N` complex Hermitian matrices. -/
@[expose]
def hermitianFourier {N : ℕ}
    (f : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ)
    (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) : ℂ :=
  ∫ A, Complex.exp (-Complex.I * ((A : Matrix (Fin N) (Fin N) ℂ) *
      (B : Matrix (Fin N) (Fin N) ℂ)).trace) * f A ∂hermitianLebesgue N

/-- Definitional expansion of `HermitianMatrix.hermitianFourier`. -/
theorem hermitianFourier_def {N : ℕ}
    (f : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ)
    (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    hermitianFourier f B =
      ∫ A, Complex.exp (-Complex.I * ((A : Matrix (Fin N) (Fin N) ℂ) *
          (B : Matrix (Fin N) (Fin N) ℂ)).trace) *
        f A ∂hermitianLebesgue N := rfl

/-- Relation between Mathlib's Euclidean Fourier transform `𝓕 f` and
`hermitianFourier f`. -/
theorem fourier_eq_hermitianFourier {N : ℕ}
    (f : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ)
    (ξ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    𝓕 f ξ = (Real.rpow 2 ((N : ℝ) * ((N : ℝ) - 1) / 2) : ℂ) *
      hermitianFourier f ((2 * Real.pi) • ξ) := by
  rw [Real.fourier_eq, volume_hermitianMatrix_eq_smul_hermitianLebesgue,
    integral_smul_measure, ENNReal.toReal_ofReal (cVol_pos N).le, Complex.real_smul,
    hermitianFourier_def]
  congr 1; refine integral_congr_ae (ae_of_all _ fun A ↦ ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]; congr 2
  rw [SetLike.val_smul, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
    selfAdjoint.hermitian_trace_mul_eq_ofReal_inner]
  push_cast; ring

/-- Expression of `hermitianFourier f` in terms of Mathlib's Euclidean Fourier transform
`𝓕 f`. -/
theorem hermitianFourier_eq_fourier {N : ℕ}
    (f : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ)
    (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    hermitianFourier f B = (Real.rpow 2 ((N : ℝ) * ((N : ℝ) - 1) / 2) : ℂ)⁻¹ *
      𝓕 f ((2 * Real.pi)⁻¹ • B) := by
  have h := fourier_eq_hermitianFourier f ((2 * Real.pi)⁻¹ • B)
  rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul] at h
  have hc : (Real.rpow 2 ((N : ℝ) * ((N : ℝ) - 1) / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (cVol_pos N).ne'
  rw [h, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Fourier inversion on `N × N` complex Hermitian matrices. -/
theorem hermitianFourier_inversion {N : ℕ}
    {f : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f (hermitianLebesgue N))
    (hFf_int : Integrable (hermitianFourier f) (hermitianLebesgue N))
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    f A = ((2 : ℂ) ^ N * (Real.pi : ℂ) ^ (N ^ 2))⁻¹ *
      ∫ B, hermitianFourier f B *
        Complex.exp (Complex.I * ((A : Matrix (Fin N) (Fin N) ℂ) *
          (B : Matrix (Fin N) (Fin N) ℂ)).trace) ∂hermitianLebesgue N := by
  let cV : ℝ := Real.rpow 2 ((N : ℝ) * ((N : ℝ) - 1) / 2)
  have hc_top : ENNReal.ofReal cV ≠ ⊤ := ENNReal.ofReal_ne_top
  have hf_vol : Integrable f
      (volume : Measure (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ))) := by
    rw [volume_hermitianMatrix_eq_smul_hermitianLebesgue]; exact hf_int.smul_measure hc_top
  have hFf_vol : Integrable (𝓕 f)
      (volume : Measure (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ))) := by
    have hcomp := (integrable_comp_smul_iff (hermitianLebesgue N) (hermitianFourier f)
      (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mpr hFf_int
    rw [show 𝓕 f = fun ξ ↦ (cV : ℂ) * hermitianFourier f ((2 * Real.pi) • ξ) from
        funext (fourier_eq_hermitianFourier f),
      volume_hermitianMatrix_eq_smul_hermitianLebesgue]
    exact (hcomp.const_mul (cV : ℂ)).smul_measure hc_top
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_vol hFf_vol) A
  rw [Real.fourierInv_eq'] at hinv
  have hrew : (∫ ξ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ),
        Complex.exp (2 * Real.pi * inner ℝ ξ A * Complex.I) • 𝓕 f ξ) =
      (cV : ℂ) ^ 2 * ∫ ξ, (hermitianFourier f ((2 * Real.pi) • ξ) *
        Complex.exp (Complex.I * ((A : Matrix (Fin N) (Fin N) ℂ) *
          (((2 * Real.pi) • ξ :
            selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ)).trace)) ∂hermitianLebesgue N := by
    rw [volume_hermitianMatrix_eq_smul_hermitianLebesgue, integral_smul_measure,
      ENNReal.toReal_ofReal (cVol_pos N).le, Complex.real_smul,
      show (∫ ξ, Complex.exp (2 * Real.pi * inner ℝ ξ A * Complex.I) •
          𝓕 f ξ ∂hermitianLebesgue N) =
        (cV : ℂ) * ∫ ξ, (hermitianFourier f ((2 * Real.pi) • ξ) *
          Complex.exp (Complex.I * ((A : Matrix (Fin N) (Fin N) ℂ) *
            (((2 * Real.pi) • ξ :
              selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ)).trace)) ∂hermitianLebesgue N from by
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        dsimp only [cV]
        rw [smul_eq_mul, fourier_eq_hermitianFourier, SetLike.val_smul, Matrix.mul_smul,
          Matrix.trace_smul, Complex.real_smul,
          selfAdjoint.hermitian_trace_mul_eq_ofReal_inner, real_inner_comm]
        push_cast
        have hexp : 2 * (Real.pi : ℂ) * (⟪A, ξ⟫ : ℂ) * Complex.I =
            Complex.I * (2 * (Real.pi : ℂ) * (⟪A, ξ⟫ : ℂ)) := by ring
        rw [hexp]; ring]
    rw [← mul_assoc, ← sq]
  rw [← hinv,
    show (∫ v : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ),
        Complex.exp (↑(2 * Real.pi * inner ℝ v A) * Complex.I) • 𝓕 f v) =
      ∫ ξ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ),
        Complex.exp (2 * Real.pi * inner ℝ ξ A * Complex.I) • 𝓕 f ξ by push_cast; rfl,
    hrew]
  let G (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) : ℂ :=
    hermitianFourier f B * Complex.exp (Complex.I * ((A : Matrix (Fin N) (Fin N) ℂ) *
      (B : Matrix (Fin N) (Fin N) ℂ)).trace)
  have hscale := Measure.integral_comp_smul (hermitianLebesgue N) G (2 * Real.pi)
  rw [finrank_hermitianMatrix, abs_inv, abs_of_pos (by positivity),
    Complex.real_smul] at hscale
  change ((cV : ℂ) ^ 2 * ∫ ξ, G ((2 * Real.pi) • ξ) ∂hermitianLebesgue N) = _
  rw [hscale, ← mul_assoc]; congr 1; simpa [cV] using cVol_sq_mul_inv_pow N

/-- `hermitianFourier f` is integrable against `hermitianLebesgue N` for every Schwartz
function `f`. -/
theorem integrable_hermitianFourier_schwartz {N : ℕ}
    (f : SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ) :
    Integrable (hermitianFourier ⇑f) (hermitianLebesgue N) := by
  have h2pi : (2 * Real.pi : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  let Ff : SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ := 𝓕 f
  have heq : hermitianFourier ⇑f = fun B ↦
      (Real.rpow 2 ((N : ℝ) * ((N : ℝ) - 1) / 2) : ℂ)⁻¹ * Ff ((2 * Real.pi)⁻¹ • B) := by
    ext B; rw [hermitianFourier_eq_fourier, ← SchwartzMap.fourier_coe]
  rw [heq]
  exact (((integrable_comp_smul_iff (hermitianLebesgue N) ⇑Ff h2pi).mpr
    (Ff.integrable (μ := hermitianLebesgue N))).const_mul _)

/-- Fourier inversion for complex-valued Schwartz functions on `N × N` Hermitian
matrices. -/
theorem hermitianFourier_inversion_schwartz {N : ℕ}
    (f : SchwartzMap (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) ℂ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    f A = ((2 : ℂ) ^ N * (Real.pi : ℂ) ^ (N ^ 2))⁻¹ *
      ∫ B, hermitianFourier f B *
        Complex.exp (Complex.I * ((A : Matrix (Fin N) (Fin N) ℂ) *
          (B : Matrix (Fin N) (Fin N) ℂ)).trace) ∂hermitianLebesgue N :=
  hermitianFourier_inversion f.continuous (f.integrable (μ := hermitianLebesgue N))
    (integrable_hermitianFourier_schwartz f) A

/-- Unitary invariance of `f` passes to `hermitianFourier f`. -/
theorem hermitianFourier_hermitianConj {N : ℕ}
    {f : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ}
    (hinv : ∀ U M, f (hermitianConjLinearIsometry U M) = f M)
    (U : Matrix.unitaryGroup (Fin N) ℂ)
    (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
    hermitianFourier f (hermitianConjLinearIsometry U B) = hermitianFourier f B := by
  let g : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ := fun A ↦
    Complex.exp (-Complex.I * ((A : Matrix (Fin N) (Fin N) ℂ) *
      ((hermitianConjLinearIsometry U B :
        selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) :
        Matrix (Fin N) (Fin N) ℂ)).trace) * f A
  rw [hermitianFourier_def, hermitianFourier_def]
  change ∫ A, g A ∂hermitianLebesgue N = _
  rw [← (measurePreserving_hermitianConj U).integral_comp
    (hermitianConjLinearIsometry U).toHomeomorph.measurableEmbedding g]
  refine integral_congr_ae (ae_of_all _ fun A ↦ ?_)
  simp only [g, hinv U A, coe_hermitianConjLinearIsometry]
  have hU : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have htr : ((U : Matrix (Fin N) (Fin N) ℂ) * (A : Matrix (Fin N) (Fin N) ℂ) *
      (U : Matrix (Fin N) (Fin N) ℂ)ᴴ *
      ((U : Matrix (Fin N) (Fin N) ℂ) * (B : Matrix (Fin N) (Fin N) ℂ) *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)).trace =
      ((A : Matrix (Fin N) (Fin N) ℂ) * (B : Matrix (Fin N) (Fin N) ℂ)).trace := by
    let UM : Matrix (Fin N) (Fin N) ℂ := U
    change (UM * (A : Matrix (Fin N) (Fin N) ℂ) * UMᴴ *
      (UM * (B : Matrix (Fin N) (Fin N) ℂ) * UMᴴ)).trace = _
    have hU' : UMᴴ * UM = 1 := hU
    calc (UM * (A : Matrix (Fin N) (Fin N) ℂ) * UMᴴ *
            (UM * (B : Matrix (Fin N) (Fin N) ℂ) * UMᴴ)).trace
        = ((UM * ((A : Matrix (Fin N) (Fin N) ℂ) *
            ((UMᴴ * UM) * (B : Matrix (Fin N) (Fin N) ℂ)))) * UMᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((UM * ((A : Matrix (Fin N) (Fin N) ℂ) *
            (B : Matrix (Fin N) (Fin N) ℂ))) * UMᴴ).trace := by
            rw [hU', Matrix.one_mul]
      _ = ((UMᴴ * UM) * ((A : Matrix (Fin N) (Fin N) ℂ) *
            (B : Matrix (Fin N) (Fin N) ℂ))).trace := by
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = _ := by rw [hU', Matrix.one_mul]
  rw [htr]

/-- Unitary orbital averaging turns `∫ g(B) exp(i Tr(diag(a) B))` into an HCIZ integral
when `g` is unitary invariant. -/
theorem integral_unitaryInvariant_mul_exp_trace_eq_hciz {N : ℕ}
    {g : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ}
    (hg_int : Integrable g (hermitianLebesgue N))
    (hg_inv : ∀ U B, g (hermitianConjLinearIsometry U B) = g B) (a : Fin N → ℝ) :
    ∫ B, g B * Complex.exp (Complex.I * ((hermitianDiag a : Matrix (Fin N) (Fin N) ℂ) *
          (B : Matrix (Fin N) (Fin N) ℂ)).trace) ∂hermitianLebesgue N =
      ∫ B, g B * complexHCIZIntegral Complex.I a
        (fun i ↦ (Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i)) ∂hermitianLebesgue N := by
  let μU := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)
  have hU_step (U : Matrix.unitaryGroup (Fin N) ℂ) :
      ∫ B, g B * Complex.exp (Complex.I * ((hermitianDiag a : Matrix (Fin N) (Fin N) ℂ) *
            (B : Matrix (Fin N) (Fin N) ℂ)).trace) ∂hermitianLebesgue N =
        ∫ B, g B * Complex.exp (Complex.I * ((U : Matrix (Fin N) (Fin N) ℂ) *
            (hermitianDiag a : Matrix (Fin N) (Fin N) ℂ) *
            (U : Matrix (Fin N) (Fin N) ℂ)ᴴ *
            (B : Matrix (Fin N) (Fin N) ℂ)).trace) ∂hermitianLebesgue N := by
    let hfun : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ := fun B ↦
      g B * Complex.exp (Complex.I * ((hermitianDiag a : Matrix (Fin N) (Fin N) ℂ) *
        (B : Matrix (Fin N) (Fin N) ℂ)).trace)
    change ∫ B, hfun B ∂hermitianLebesgue N = _
    rw [← (measurePreserving_hermitianConj U⁻¹).integral_comp
      (hermitianConjLinearIsometry U⁻¹).toHomeomorph.measurableEmbedding hfun]
    refine integral_congr_ae (ae_of_all _ fun B ↦ ?_)
    simp only [hfun, hg_inv U⁻¹ B, coe_hermitianConjLinearIsometry]
    have hUinv : ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := rfl
    rw [hUinv, Matrix.conjTranspose_conjTranspose]
    have htr : ((hermitianDiag a : Matrix (Fin N) (Fin N) ℂ) *
          ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (B : Matrix (Fin N) (Fin N) ℂ) *
            (U : Matrix (Fin N) (Fin N) ℂ))).trace =
        ((U : Matrix (Fin N) (Fin N) ℂ) * (hermitianDiag a : Matrix (Fin N) (Fin N) ℂ) *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (B : Matrix (Fin N) (Fin N) ℂ)).trace := by
      calc ((hermitianDiag a : Matrix (Fin N) (Fin N) ℂ) *
              ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (B : Matrix (Fin N) (Fin N) ℂ) *
                (U : Matrix (Fin N) (Fin N) ℂ))).trace
          = ((((hermitianDiag a : Matrix (Fin N) (Fin N) ℂ) *
                (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (B : Matrix (Fin N) (Fin N) ℂ)) *
              (U : Matrix (Fin N) (Fin N) ℂ))).trace := by
              simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [Matrix.trace_mul_comm _ (U : Matrix (Fin N) (Fin N) ℂ)]
            simp only [Matrix.mul_assoc]
    rw [htr]
  have havg :
      ∫ B, g B * Complex.exp (Complex.I * ((hermitianDiag a : Matrix (Fin N) (Fin N) ℂ) *
            (B : Matrix (Fin N) (Fin N) ℂ)).trace) ∂hermitianLebesgue N =
        ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          ∫ B, g B * Complex.exp (Complex.I * ((U : Matrix (Fin N) (Fin N) ℂ) *
              (hermitianDiag a : Matrix (Fin N) (Fin N) ℂ) *
              (U : Matrix (Fin N) (Fin N) ℂ)ᴴ *
              (B : Matrix (Fin N) (Fin N) ℂ)).trace) ∂hermitianLebesgue N ∂μU := by
    simp_rw [← hU_step]; simp [μU]
  rw [havg]
  let F (U : Matrix.unitaryGroup (Fin N) ℂ)
      (B : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)) : ℂ :=
    g B * Complex.exp (Complex.I * ((U : Matrix (Fin N) (Fin N) ℂ) *
      (hermitianDiag a : Matrix (Fin N) (Fin N) ℂ) *
      (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (B : Matrix (Fin N) (Fin N) ℂ)).trace)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      (μU.prod (hermitianLebesgue N)) := by
    refine (hg_int.aestronglyMeasurable.comp_snd (μ := μU)).mul
      (Continuous.aestronglyMeasurable ?_)
    have hUfst : Continuous (fun p : Matrix.unitaryGroup (Fin N) ℂ ×
          selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
        (p.1 : Matrix (Fin N) (Fin N) ℂ)) :=
      continuous_subtype_val.comp continuous_fst
    have hBsnd : Continuous (fun p : Matrix.unitaryGroup (Fin N) ℂ ×
          selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
        (p.2 : Matrix (Fin N) (Fin N) ℂ)) :=
      continuous_subtype_val.comp continuous_snd
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Continuous.matrix_trace
        (((hUfst.mul continuous_const).mul hUfst.matrix_conjTranspose).mul hBsnd)))
  have hF_int : Integrable (Function.uncurry F) (μU.prod (hermitianLebesgue N)) := by
    refine (hg_int.norm.comp_snd μU).mono' hF_meas (ae_of_all _ fun ⟨U, B⟩ ↦ ?_)
    obtain ⟨r, hr⟩ : ∃ r : ℝ, ((U : Matrix (Fin N) (Fin N) ℂ) *
        (hermitianDiag a : Matrix (Fin N) (Fin N) ℂ) *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (B : Matrix (Fin N) (Fin N) ℂ)).trace = (r : ℂ) :=
      ⟨_, (ofReal_trace_hermitian_mul_re
        (isHermitian_coe (hermitianConjLinearIsometry U (hermitianDiag a)))
        (isHermitian_coe B)).symm⟩
    simp only [Function.uncurry, F, norm_mul]
    rw [hr, mul_comm Complex.I (r : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [integral_integral_swap hF_int]
  refine integral_congr_ae (ae_of_all _ fun B ↦ ?_)
  simp only [F, integral_const_mul, coe_hermitianDiag]; congr 1
  rw [integral_complex_exp_smul_trace_unitaryGroup_eq_complexHCIZIntegral Complex.I
    (isHermitian_diag_ofReal a) (isHermitian_coe B)]
  obtain ⟨σ, hσ⟩ := exists_perm_eigenvalues₀_diagonal a
  have hσ' : (fun j : Fin N ↦ (isHermitian_diag_ofReal a).eigenvalues₀
      (finCongr (Fintype.card_fin N).symm j)) = a ∘ σ := hσ
  rw [hσ']
  exact complexHCIZIntegral_comp_perm_left Complex.I σ a
    (fun i ↦ (isHermitian_coe B).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))

/-- **HCIZ orbital reduction of unitary-invariant Fourier inversion**. -/
theorem hermitianFourier_diag_eq_hciz {N : ℕ}
    {f : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f (hermitianLebesgue N))
    (hFf_int : Integrable (hermitianFourier f) (hermitianLebesgue N))
    (hinv : ∀ U M, f (hermitianConjLinearIsometry U M) = f M) (a : Fin N → ℝ) :
    f (hermitianDiag a) = ((2 : ℂ) ^ N * (Real.pi : ℂ) ^ (N ^ 2))⁻¹ *
      ∫ B, hermitianFourier f B * complexHCIZIntegral Complex.I a
        (fun i ↦ (Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i)) ∂hermitianLebesgue N := by
  rw [hermitianFourier_inversion hf_cont hf_int hFf_int (hermitianDiag a)]
  congr 1
  exact integral_unitaryInvariant_mul_exp_trace_eq_hciz hFf_int
    (fun U B ↦ hermitianFourier_hermitianConj hinv U B) a

end HermitianMatrix
