/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multivariate Spectral Density Matrices and Hermitian Quadratic-Trace Duality

Foundational matrix-analytic and measure-theoretic building blocks for multivariate spectral
density estimation on $\mathbb{R}^2$:

1. **Hermitian quadratic forms and rank-one trace duality**: `Matrix.starQuadForm`, nonnegativity
   and reality on positive semidefinite matrices (`Matrix.PosSemidef.starQuadForm_re_nonneg`,
   `Matrix.PosSemidef.starQuadForm_im_eq_zero`), rank-one trace representation
   `(Matrix.vecMulVec (star u) v * M).trace = v ⬝ᵥ (M *ᵥ star u)`, and Hermitian invertible
   congruence identities (`Matrix.hermitian_congr_vecMulVec`,
   `Matrix.eq_of_isUnit_mul_left_right`).
2. **Loewner complementary slackness trace inequalities**:
   `Matrix.PosSemidef.re_trace_mul_nonneg_complex` and
   `Matrix.PosSemidef.re_trace_mul_sub_nonneg_of_trace_eq_zero` for positive semidefinite matrices
   in the Loewner order.
3. **2D multivariate spectral density matrices**: `ProbabilityTheory.IsSpectralDensity2D` and
   `ProbabilityTheory.IsPosDefSpectralDensity2D` for integrable, measurable, pointwise
   positive-semidefinite (respectively positive-definite) $N \times N$ complex matrix functions on
   $\mathbb{R} \times \mathbb{R}$.

## Main declarations

- `Matrix.starQuadForm`, `Matrix.PosSemidef.starQuadForm_re_nonneg`,
  `Matrix.PosSemidef.starQuadForm_im_eq_zero`, `Matrix.trace_vecMulVec_star_mul`,
  `Matrix.hermitian_congr_vecMulVec`, `Matrix.eq_of_isUnit_mul_left_right`.
- `Matrix.PosSemidef.re_trace_mul_nonneg_complex`, `Matrix.PosSemidef.im_trace_mul_eq_zero`,
  `Matrix.PosSemidef.re_trace_mul_sub_nonneg_of_trace_eq_zero`,
  `Matrix.PosSemidef.re_trace_mul_sub_nonneg_of_upper_trace_eq_zero`.
- `ProbabilityTheory.IsSpectralDensity2D`, `ProbabilityTheory.IsPosDefSpectralDensity2D`.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate ComplexOrder Matrix

namespace Matrix

section QuadFormAndOuter

variable {n : Type*} [Fintype n]

/-- Complex quadratic form `u ⬝ᵥ (M *ᵥ star u)` associated with a square matrix `M`. -/
def starQuadForm (M : Matrix n n ℂ) (u : n → ℂ) : ℂ :=
  u ⬝ᵥ (M *ᵥ star u)

/-- Definitional unfolding of `Matrix.starQuadForm`. -/
lemma starQuadForm_def (M : Matrix n n ℂ) (u : n → ℂ) :
    M.starQuadForm u = u ⬝ᵥ (M *ᵥ star u) := rfl

/-- Entrywise expansion of `Matrix.starQuadForm`. -/
@[simp, grind =] lemma starQuadForm_apply (M : Matrix n n ℂ) (u : n → ℂ) :
    M.starQuadForm u = ∑ i, u i * ∑ j, M i j * star (u j) := by
  simp [starQuadForm, dotProduct, mulVec]

/-- Additivity of `Matrix.starQuadForm` in the matrix argument. -/
lemma starQuadForm_add (M₁ M₂ : Matrix n n ℂ) (u : n → ℂ) :
    (M₁ + M₂).starQuadForm u = M₁.starQuadForm u + M₂.starQuadForm u := by
  simp [starQuadForm, add_mulVec, dotProduct_add]

/-- Negation of `Matrix.starQuadForm` in the matrix argument. -/
lemma starQuadForm_neg (M : Matrix n n ℂ) (u : n → ℂ) :
    (-M).starQuadForm u = -M.starQuadForm u := by
  simp [starQuadForm, neg_mulVec]

/-- Subtraction of `Matrix.starQuadForm` in the matrix argument. -/
lemma starQuadForm_sub (M₁ M₂ : Matrix n n ℂ) (u : n → ℂ) :
    (M₁ - M₂).starQuadForm u = M₁.starQuadForm u - M₂.starQuadForm u := by
  simp [starQuadForm, sub_mulVec, dotProduct_sub]

/-- Scalar multiplication of `Matrix.starQuadForm` in the matrix argument. -/
lemma starQuadForm_smul (c : ℂ) (M : Matrix n n ℂ) (u : n → ℂ) :
    (c • M).starQuadForm u = c * M.starQuadForm u := by
  simp only [starQuadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- For a positive semidefinite matrix `M`, `M.starQuadForm u` has nonnegative real part. -/
lemma PosSemidef.starQuadForm_re_nonneg {M : Matrix n n ℂ} (hM : M.PosSemidef) (u : n → ℂ) :
    0 ≤ (M.starQuadForm u).re := by
  have h := hM.dotProduct_mulVec_nonneg (star u)
  rw [star_star] at h
  exact (Complex.nonneg_iff.mp h).1

/-- For a positive semidefinite matrix `M`, `M.starQuadForm u` has zero imaginary part. -/
lemma PosSemidef.starQuadForm_im_eq_zero {M : Matrix n n ℂ} (hM : M.PosSemidef) (u : n → ℂ) :
    (M.starQuadForm u).im = 0 := by
  have h := hM.dotProduct_mulVec_nonneg (star u)
  rw [star_star] at h
  exact (Complex.nonneg_iff.mp h).2.symm

/-- Trace duality between rank-one outer products `vecMulVec (star u) v` and `starQuadForm`. -/
lemma trace_vecMulVec_star_mul (u v : n → ℂ) (M : Matrix n n ℂ) :
    (vecMulVec (star u) v * M).trace = v ⬝ᵥ (M *ᵥ star u) := by
  calc
    (vecMulVec (star u) v * M).trace
      = ∑ i, (vecMulVec (star u) v * M) i i := rfl
    _ = ∑ i, ∑ j, star (u i) * v j * M j i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.vecMulVec_apply, Pi.star_apply]
    _ = ∑ j, v j * ∑ i, M j i * star (u i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    _ = v ⬝ᵥ (M *ᵥ star u) := rfl

variable [DecidableEq n]

/-- For an invertible Hermitian matrix `H` and `u = (H⁻¹)ᵀ *ᵥ w`, `H *ᵥ star u = star w`. -/
lemma hermitian_mulVec_star_inv_transpose {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hdet : IsUnit H.det) (w : n → ℂ) :
    H *ᵥ star ((H⁻¹)ᵀ *ᵥ w) = star w := by
  have h1 : Hᵀ *ᵥ ((H⁻¹)ᵀ *ᵥ w) = w := by
    rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul H hdet, transpose_one, one_mulVec]
  ext i
  have h1i := congrArg (fun v ↦ star (v i)) h1
  simp_rw [mulVec, dotProduct, transpose_apply, Pi.star_apply, star_sum, star_mul'] at h1i ⊢
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h1i
  have hij : H i j = star (H j i) := by
    simpa [conjTranspose_apply] using (congr_fun (congr_fun hH.eq i) j).symm
  rw [hij]

/-- Hermitian invertible congruence identity for rank-one outer products:
`H * vecMulVec (star u) u * H = vecMulVec (star w) w` when `u = (H⁻¹)ᵀ *ᵥ w`. -/
lemma hermitian_congr_vecMulVec {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hdet : IsUnit H.det) (w : n → ℂ) :
    H * vecMulVec (star ((H⁻¹)ᵀ *ᵥ w)) ((H⁻¹)ᵀ *ᵥ w) * H = vecMulVec (star w) w := by
  set u := (H⁻¹)ᵀ *ᵥ w
  have huL : H *ᵥ star u = star w := hermitian_mulVec_star_inv_transpose hH hdet w
  have huR : u ᵥ* H = w := by
    have h1 : Hᵀ *ᵥ u = w := by
      rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul H hdet, transpose_one, one_mulVec]
    simpa [mulVec_transpose] using h1
  rw [mul_assoc, vecMulVec_mul, huR, mul_vecMulVec, huL]

/-- Cancellation on both sides by an invertible matrix `H`. -/
lemma eq_of_isUnit_mul_left_right {H A B : Matrix n n ℂ} (hdet : IsUnit H.det)
    (h : H * A * H = H * B * H) : A = B := by
  have h1 := congrArg (fun M ↦ H⁻¹ * M * H⁻¹) h
  have hL : H⁻¹ * (H * A * H) * H⁻¹ = A := by
    rw [← mul_assoc, ← mul_assoc, nonsing_inv_mul H hdet, one_mul, mul_assoc,
      mul_nonsing_inv H hdet, mul_one]
  have hR : H⁻¹ * (H * B * H) * H⁻¹ = B := by
    rw [← mul_assoc, ← mul_assoc, nonsing_inv_mul H hdet, one_mul, mul_assoc,
      mul_nonsing_inv H hdet, mul_one]
  rw [hL, hR] at h1
  exact h1

end QuadFormAndOuter

section LoewnerSlackness

variable {n : Type*} [Fintype n]

/-- For two positive semidefinite complex matrices `A, B`, `(A * B).trace` has nonnegative real
part. -/
lemma PosSemidef.re_trace_mul_nonneg_complex {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  rw [← Matrix.hermTraceInner_def]
  exact Matrix.PosSemidef.hermTraceInner_nonneg hA hB

/-- For two positive semidefinite matrices `A, B`, `(A * B).trace` has zero imaginary part. -/
lemma PosSemidef.im_trace_mul_eq_zero {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A * B).trace.im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.isHermitian.eq, hB.isHermitian.eq,
      trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

/-- Complementary slackness inequality for a lower Loewner bound `V ≤ F`:
if `-Γ` and `F - V` are positive semidefinite and `(Γ * (F₀ - V)).trace = 0`, then
`(Γ * (F - F₀)).trace.re ≤ 0`. -/
lemma PosSemidef.re_trace_mul_sub_nonneg_of_trace_eq_zero {Γ F F₀ V : Matrix n n ℂ}
    (hΓ : (-Γ).PosSemidef) (hFV : (F - V).PosSemidef) (hCS : (Γ * (F₀ - V)).trace = 0) :
    (Γ * (F - F₀)).trace.re ≤ 0 := by
  have hsplit : Γ * (F - F₀) = -((-Γ) * (F - V)) - Γ * (F₀ - V) := by
    simp only [neg_mul, mul_sub]
    abel
  rw [hsplit, trace_sub, trace_neg, Complex.sub_re, Complex.neg_re, hCS, Complex.zero_re, sub_zero]
  exact neg_nonpos.mpr (PosSemidef.re_trace_mul_nonneg_complex hΓ hFV)

/-- Complementary slackness inequality for an upper Loewner bound `F ≤ U`:
if `Γ₂` and `U - F` are positive semidefinite and `(Γ₂ * (U - F₀)).trace = 0`, then
`(Γ₂ * (F - F₀)).trace.re ≤ 0`. -/
lemma PosSemidef.re_trace_mul_sub_nonneg_of_upper_trace_eq_zero {Γ₂ F F₀ U : Matrix n n ℂ}
    (hΓ₂ : Γ₂.PosSemidef) (hUF : (U - F).PosSemidef) (hCS : (Γ₂ * (U - F₀)).trace = 0) :
    (Γ₂ * (F - F₀)).trace.re ≤ 0 := by
  have hsplit : Γ₂ * (F - F₀) = Γ₂ * (U - F₀) - Γ₂ * (U - F) := by
    simp only [mul_sub]
    abel
  rw [hsplit, trace_sub, hCS, Complex.sub_re, Complex.zero_re, zero_sub]
  exact neg_nonpos.mpr (PosSemidef.re_trace_mul_nonneg_complex hΓ₂ hUF)

/-- When `D` is strictly positive definite and `A` is positive semidefinite with
`(A * D).trace = 0`, `A = 0`. -/
lemma PosSemidef.eq_zero_of_trace_mul_posDef_eq_zero {A D : Matrix n n ℂ}
    (hA : A.PosSemidef) (hD : D.PosDef) (hTr : (A * D).trace = 0) : A = 0 := by
  classical
  have h0 : Matrix.hermTraceInner A D = 0 := by
    rw [Matrix.hermTraceInner_def, hTr, Complex.zero_re]
  have hmul : A * D = 0 :=
    (Matrix.PosSemidef.hermTraceInner_eq_zero_iff_mul_eq_zero hA hD.posSemidef).1 h0
  have hunit : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have h1 := congrArg (fun M ↦ M * D⁻¹) hmul
  simpa [mul_assoc, mul_nonsing_inv D hunit] using h1

end LoewnerSlackness

end Matrix

namespace ProbabilityTheory

section SpectralDensity2D

variable {N : ℕ}

/-- A 2D multivariate spectral density matrix `F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ`:
measurable, pointwise Hermitian positive semidefinite, and Lebesgue integrable entrywise on
`ℝ × ℝ`. -/
def IsSpectralDensity2D (F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  AEStronglyMeasurable F volume ∧
    (∀ p, (F p).PosSemidef) ∧
    ∀ i j : Fin N, Integrable (fun p : ℝ × ℝ ↦ F p i j) volume

/-- Definitional unfolding of `ProbabilityTheory.IsSpectralDensity2D`. -/
lemma isSpectralDensity2D_def (F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) :
    IsSpectralDensity2D F ↔
      AEStronglyMeasurable F volume ∧
        (∀ p, (F p).PosSemidef) ∧
        ∀ i j : Fin N, Integrable (fun p : ℝ × ℝ ↦ F p i j) volume :=
  Iff.rfl

/-- Pointwise positive semidefiniteness of a 2D spectral density. -/
lemma IsSpectralDensity2D.posSemidef {F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hF : IsSpectralDensity2D F) (p : ℝ × ℝ) : (F p).PosSemidef :=
  hF.2.1 p

/-- Pointwise Hermitian symmetry of a 2D spectral density. -/
lemma IsSpectralDensity2D.isHermitian {F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hF : IsSpectralDensity2D F) (p : ℝ × ℝ) : (F p).IsHermitian :=
  (hF.2.1 p).isHermitian

/-- Entrywise integrability of a 2D spectral density. -/
lemma IsSpectralDensity2D.integrable_apply {F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hF : IsSpectralDensity2D F) (i j : Fin N) :
    Integrable (fun p : ℝ × ℝ ↦ F p i j) volume :=
  hF.2.2 i j

/-- Trace integrability of a 2D spectral density. -/
lemma IsSpectralDensity2D.integrable_trace_re {F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hF : IsSpectralDensity2D F) :
    Integrable (fun p : ℝ × ℝ ↦ (F p).trace.re) volume := by
  have htr : (fun p : ℝ × ℝ ↦ (F p).trace.re) = fun p : ℝ × ℝ ↦ ∑ i : Fin N, (F p i i).re := by
    ext p
    simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  rw [htr]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hF.integrable_apply i i).re

/-- Sum of two 2D spectral densities is a 2D spectral density. -/
lemma IsSpectralDensity2D.add {F G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hF : IsSpectralDensity2D F) (hG : IsSpectralDensity2D G) :
    IsSpectralDensity2D (F + G) :=
  ⟨hF.1.add hG.1, fun p ↦ (hF.2.1 p).add (hG.2.1 p),
    fun i j ↦ (hF.2.2 i j).add (hG.2.2 i j)⟩

/-- Pointwise strictly positive-definite 2D spectral density matrix. -/
def IsPosDefSpectralDensity2D (Φ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  IsSpectralDensity2D Φ ∧ ∀ p, (Φ p).PosDef

/-- Definitional unfolding of `ProbabilityTheory.IsPosDefSpectralDensity2D`. -/
lemma isPosDefSpectralDensity2D_def (Φ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) :
    IsPosDefSpectralDensity2D Φ ↔ IsSpectralDensity2D Φ ∧ ∀ p, (Φ p).PosDef :=
  Iff.rfl

/-- Pointwise positive definiteness of `IsPosDefSpectralDensity2D`. -/
lemma IsPosDefSpectralDensity2D.posDef {Φ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hΦ : IsPosDefSpectralDensity2D Φ) (p : ℝ × ℝ) : (Φ p).PosDef :=
  hΦ.2 p

/-- Pointwise unit determinant of `IsPosDefSpectralDensity2D`. -/
lemma IsPosDefSpectralDensity2D.isUnit_det {Φ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hΦ : IsPosDefSpectralDensity2D Φ) (p : ℝ × ℝ) : IsUnit (Φ p).det :=
  (Matrix.isUnit_iff_isUnit_det (Φ p)).mp (hΦ.2 p).isUnit

end SpectralDensity2D

end ProbabilityTheory
