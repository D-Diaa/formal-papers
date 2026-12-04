/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Exact $2 \times 2$ Hermitian Spectral Gaps, Avoided Crossings, and $O(\theta^2)$ Stability

This module develops exact $2 \times 2$ Hermitian eigenvalue formulas, avoided-crossing eigenbasis
alignment, inverse-gap $1 / \theta$ perturbation scaling, two-dimensional subspace compressions,
and $O(\theta^2)$ perturbative spectral-gap stability for $n \times n$ Hermitian matrices.

## Main definitions

- `PaperLib.Matrix.hermitianTwoByTwo`: canonical $2 \times 2$ complex Hermitian matrix with real
  diagonal entries and off-diagonal coupling.
- `PaperLib.Matrix.hermitianTwoByTwoTopEigval`, `PaperLib.Matrix.hermitianTwoByTwoBotEigval`:
  exact top and bottom eigenvalues of `PaperLib.Matrix.hermitianTwoByTwo`.
- `PaperLib.Matrix.avoidedCrossingEigvecPos`, `PaperLib.Matrix.avoidedCrossingEigvecNeg`:
  aligned orthonormal eigenvectors for equal-diagonal $2 \times 2$ avoided crossings.
- `PaperLib.Matrix.pairFrameMatrix`: $n \times 2$ isometric frame matrix formed from an
  orthonormal pair of vectors.

## Main results

- `PaperLib.Matrix.hermitianTwoByTwo_def`, `PaperLib.Matrix.hermitianTwoByTwo_apply`,
  `PaperLib.Matrix.isHermitian_hermitianTwoByTwo`, `PaperLib.Matrix.hermitianTwoByTwo_charpoly`,
  `PaperLib.Matrix.hermitianTwoByTwo_eigenvalues₀`,
  `PaperLib.Matrix.hermitianTwoByTwo_eigenvalues_gap`,
  `PaperLib.Matrix.hermitianTwoByTwo_eigenvalues_gap_of_diag_eq`: exact $2 \times 2$ Hermiticity,
  characteristic polynomial, eigenvalues, and spectral gaps.
- `PaperLib.Matrix.avoidedCrossingTwoByTwo_gap`,
  `PaperLib.Matrix.avoidedCrossingTwoByTwo_gap_of_diag_eq`,
  `PaperLib.Matrix.orthonormal_avoidedCrossingEigvec`,
  `PaperLib.Matrix.inner_avoidedCrossingEigvec_breaking_eq_zero`,
  `PaperLib.Matrix.inner_avoidedCrossingEigvec_diagonal`,
  `PaperLib.Matrix.avoidedCrossing_perturbation_ratio_eq`,
  `PaperLib.Matrix.avoidedCrossing_perturbation_ratio_eq_of_pos`:
  avoided-crossing gap, explicit aligned eigenbasis, vanishing symmetry-breaking matrix element,
  and exact $1 / \theta$ inverse-gap scaling.
- `PaperLib.Matrix.twoByTwoCompression_eq`, `PaperLib.Matrix.twoByTwoCompression_gap`,
  `PaperLib.Matrix.twoByTwoCompression_gap_eq_two_mul_iff`,
  `PaperLib.Matrix.blockPerturbedTwoByTwo_eigenvalues_gap_bound`,
  `PaperLib.Matrix.twoByTwoAvoidedCrossing_o_sq_gap_bound`: general $n \times n$ two-dimensional
  restriction and $O(\theta^2)$ perturbative gap stability.
- `PaperLib.Matrix.avoidedCrossing_equalDiag_witness_finTwo`,
  `PaperLib.Matrix.avoidedCrossing_unequalDiag_witness_finTwo`: concrete `Fin 2` equal- and
  unequal-diagonal witnesses.

## References

- Tosio Kato, *Perturbation Theory for Linear Operators*, Springer, 1995.
  DOI `10.1007/978-3-642-66282-9`.
- Beresford N. Parlett, *The Symmetric Eigenvalue Problem*, SIAM, 1998.
  DOI `10.1137/1.9781611971163`.
- Lynn C. Rogers, *Derivatives of eigenvalues and eigenvectors*, AIAA Journal, 1970.
  DOI `10.2514/3.5795`.
- Durbha V. Murthy and Raphael T. Haftka, *Derivatives of eigenvalues and eigenvectors of a
  general complex matrix*, International Journal for Numerical Methods in Engineering, 1988.
  DOI `10.1002/nme.1620260202`.
-/

public section

noncomputable section

open Finset Matrix Polynomial
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace PaperLib.Matrix

/-! ### Canonical 2 × 2 Hermitian Matrix and Exact Eigenvalue Gap -/

section CanonicalTwoByTwo

/-- Canonical `2 × 2` complex Hermitian matrix with real diagonal entries `d₁, d₂` and
`(1, 0)`-entry `β` (so `(0, 1)`-entry `star β`). -/
def hermitianTwoByTwo (d₁ d₂ : ℝ) (β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(d₁ : ℂ), star β], ![β, (d₂ : ℂ)]]

/-- Definitional expansion of `PaperLib.Matrix.hermitianTwoByTwo`. -/
theorem hermitianTwoByTwo_def (d₁ d₂ : ℝ) (β : ℂ) :
    hermitianTwoByTwo d₁ d₂ β = Matrix.of ![![(d₁ : ℂ), star β], ![β, (d₂ : ℂ)]] := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.hermitianTwoByTwo`. -/
@[simp, grind =]
theorem hermitianTwoByTwo_apply (d₁ d₂ : ℝ) (β : ℂ) (i j : Fin 2) :
    hermitianTwoByTwo d₁ d₂ β i j = ![![(d₁ : ℂ), star β], ![β, (d₂ : ℂ)]] i j := by rfl

/-- `PaperLib.Matrix.hermitianTwoByTwo d₁ d₂ β` is Hermitian for all `d₁, d₂ : ℝ` and `β : ℂ`. -/
theorem isHermitian_hermitianTwoByTwo (d₁ d₂ : ℝ) (β : ℂ) :
    (hermitianTwoByTwo d₁ d₂ β).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Characteristic polynomial of `PaperLib.Matrix.hermitianTwoByTwo d₁ d₂ β`:
`X ^ 2 - C (d₁ + d₂ : ℂ) * X + C ((d₁ * d₂ - ‖β‖ ^ 2 : ℝ) : ℂ)`. -/
theorem hermitianTwoByTwo_charpoly (d₁ d₂ : ℝ) (β : ℂ) :
    (hermitianTwoByTwo d₁ d₂ β).charpoly =
      X ^ 2 - C ((d₁ + d₂ : ℝ) : ℂ) * X + C ((d₁ * d₂ - ‖β‖ ^ 2 : ℝ) : ℂ) := by
  rw [charpoly_fin_two]
  have htr : (hermitianTwoByTwo d₁ d₂ β).trace = ((d₁ + d₂ : ℝ) : ℂ) := by
    rw [trace_fin_two]; simp
  have hdet : (hermitianTwoByTwo d₁ d₂ β).det = ((d₁ * d₂ - ‖β‖ ^ 2 : ℝ) : ℂ) := by
    rw [det_fin_two]
    simp only [hermitianTwoByTwo_apply, cons_val_zero, cons_val_one, Complex.star_def]
    rw [Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [htr, hdet]

/-- Top eigenvalue `(d₁ + d₂ + √((d₁ - d₂)² + 4‖β‖²)) / 2` of
`PaperLib.Matrix.hermitianTwoByTwo`. -/
def hermitianTwoByTwoTopEigval (d₁ d₂ : ℝ) (β : ℂ) : ℝ :=
  (d₁ + d₂ + Real.sqrt ((d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2)) / 2

/-- Bottom eigenvalue `(d₁ + d₂ - √((d₁ - d₂)² + 4‖β‖²)) / 2` of
`PaperLib.Matrix.hermitianTwoByTwo`. -/
def hermitianTwoByTwoBotEigval (d₁ d₂ : ℝ) (β : ℂ) : ℝ :=
  (d₁ + d₂ - Real.sqrt ((d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2)) / 2

/-- Definitional expansion of `PaperLib.Matrix.hermitianTwoByTwoTopEigval`. -/
theorem hermitianTwoByTwoTopEigval_def (d₁ d₂ : ℝ) (β : ℂ) :
    hermitianTwoByTwoTopEigval d₁ d₂ β =
      (d₁ + d₂ + Real.sqrt ((d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2)) / 2 := by rfl

/-- Definitional expansion of `PaperLib.Matrix.hermitianTwoByTwoBotEigval`. -/
theorem hermitianTwoByTwoBotEigval_def (d₁ d₂ : ℝ) (β : ℂ) :
    hermitianTwoByTwoBotEigval d₁ d₂ β =
      (d₁ + d₂ - Real.sqrt ((d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2)) / 2 := by rfl

private lemma eigenvalues₀_fin_two_eq_of_charpoly {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.IsHermitian) {μ₀ μ₁ : ℝ} (hanti : μ₁ ≤ μ₀)
    (hchar : M.charpoly = (X - C (μ₀ : ℂ)) * (X - C (μ₁ : ℂ))) :
    hM.eigenvalues₀ 0 = μ₀ ∧ hM.eigenvalues₀ 1 = μ₁ := by
  have hroots : M.charpoly.roots = {(μ₀ : ℂ), (μ₁ : ℂ)} := by
    rw [hchar, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))]
    simp [Polynomial.roots_X_sub_C]
  have hlist : List.ofFn hM.eigenvalues₀ = [μ₀, μ₁] := by
    rw [← hM.sort_roots_charpoly_eq_eigenvalues₀, hroots]
    change ([μ₀, μ₁] : Multiset ℝ).sort (· ≥ ·) = [μ₀, μ₁]
    rw [Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by simp [hanti])
  have h0 : hM.eigenvalues₀ ⟨0, by simp⟩ = μ₀ := by
    have := congrArg (fun l : List ℝ ↦ l[0]?) hlist
    rw [List.getElem?_ofFn] at this
    simpa using this
  have h1 : hM.eigenvalues₀ ⟨1, by simp⟩ = μ₁ := by
    have := congrArg (fun l : List ℝ ↦ l[1]?) hlist
    rw [List.getElem?_ofFn] at this
    simpa [show 1 < Fintype.card (Fin 2) by simp] using this
  exact ⟨by rwa [show (0 : Fin (Fintype.card (Fin 2))) = ⟨0, by simp⟩ from rfl],
    by rwa [show (1 : Fin (Fintype.card (Fin 2))) = ⟨1, by simp⟩ from Fin.ext (by simp)]⟩

/-- Exact sorted eigenvalues `hH.eigenvalues₀ 0` and `hH.eigenvalues₀ 1` of
`PaperLib.Matrix.hermitianTwoByTwo d₁ d₂ β`. -/
theorem hermitianTwoByTwo_eigenvalues₀ (d₁ d₂ : ℝ) (β : ℂ)
    (hH : (hermitianTwoByTwo d₁ d₂ β).IsHermitian := isHermitian_hermitianTwoByTwo d₁ d₂ β) :
    hH.eigenvalues₀ 0 = hermitianTwoByTwoTopEigval d₁ d₂ β ∧
      hH.eigenvalues₀ 1 = hermitianTwoByTwoBotEigval d₁ d₂ β := by
  have hdisc : 0 ≤ (d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2 := by positivity
  have hsqrt : Real.sqrt ((d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2) ^ 2 = (d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2 :=
    Real.sq_sqrt hdisc
  have hanti : hermitianTwoByTwoBotEigval d₁ d₂ β ≤ hermitianTwoByTwoTopEigval d₁ d₂ β := by
    rw [hermitianTwoByTwoBotEigval_def, hermitianTwoByTwoTopEigval_def]
    linarith [Real.sqrt_nonneg ((d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2)]
  refine eigenvalues₀_fin_two_eq_of_charpoly hH hanti ?_
  rw [hermitianTwoByTwo_charpoly, hermitianTwoByTwoTopEigval_def, hermitianTwoByTwoBotEigval_def]
  have hsum : ((d₁ + d₂ + Real.sqrt ((d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2)) / 2 : ℝ) +
      (d₁ + d₂ - Real.sqrt ((d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2)) / 2 = d₁ + d₂ := by ring
  have hmul : ((d₁ + d₂ + Real.sqrt ((d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2)) / 2 : ℝ) *
      ((d₁ + d₂ - Real.sqrt ((d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2)) / 2) = d₁ * d₂ - ‖β‖ ^ 2 := by
    linear_combination -hsqrt / 4
  have hsumC : ((d₁ + d₂ : ℝ) : ℂ) =
      (((d₁ + d₂ + Real.sqrt ((d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2)) / 2 : ℝ) : ℂ) +
        (((d₁ + d₂ - Real.sqrt ((d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2)) / 2 : ℝ) : ℂ) := by
    exact_mod_cast hsum.symm
  have hmulC : ((d₁ * d₂ - ‖β‖ ^ 2 : ℝ) : ℂ) =
      (((d₁ + d₂ + Real.sqrt ((d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2)) / 2 : ℝ) : ℂ) *
        (((d₁ + d₂ - Real.sqrt ((d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2)) / 2 : ℝ) : ℂ) := by
    exact_mod_cast hmul.symm
  rw [hsumC, hmulC]
  simp only [Polynomial.C_add, Polynomial.C_mul]
  ring

/-- Exact spectral gap of `PaperLib.Matrix.hermitianTwoByTwo d₁ d₂ β`. -/
theorem hermitianTwoByTwo_eigenvalues_gap (d₁ d₂ : ℝ) (β : ℂ)
    (hH : (hermitianTwoByTwo d₁ d₂ β).IsHermitian := isHermitian_hermitianTwoByTwo d₁ d₂ β) :
    hH.eigenvalues₀ 0 - hH.eigenvalues₀ 1 = Real.sqrt ((d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2) := by
  obtain ⟨h0, h1⟩ := hermitianTwoByTwo_eigenvalues₀ d₁ d₂ β hH
  rw [h0, h1, hermitianTwoByTwoTopEigval_def, hermitianTwoByTwoBotEigval_def]
  ring

/-- When the diagonal entries are equal (`d₁ = d₂`), the spectral gap of
`PaperLib.Matrix.hermitianTwoByTwo d₁ d₂ β` equals `2 * ‖β‖`. -/
theorem hermitianTwoByTwo_eigenvalues_gap_of_diag_eq {d₁ d₂ : ℝ} (hd : d₁ = d₂) (β : ℂ)
    (hH : (hermitianTwoByTwo d₁ d₂ β).IsHermitian := isHermitian_hermitianTwoByTwo d₁ d₂ β) :
    hH.eigenvalues₀ 0 - hH.eigenvalues₀ 1 = 2 * ‖β‖ := by
  rw [hermitianTwoByTwo_eigenvalues_gap d₁ d₂ β hH, hd, sub_self, zero_pow two_ne_zero, zero_add]
  rw [show 4 * ‖β‖ ^ 2 = (2 * ‖β‖) ^ 2 by ring, Real.sqrt_sq (by positivity)]

end CanonicalTwoByTwo

/-! ### Avoided-Crossing Family, Eigenbasis Alignment, and Inverse-Gap Scaling -/

section AvoidedCrossing

/-- The avoided-crossing family `(lam₀ : ℂ) • 1 + (θ : ℂ) • hermitianTwoByTwo d₁ d₂ β` equals
`PaperLib.Matrix.hermitianTwoByTwo (lam₀ + θ * d₁) (lam₀ + θ * d₂) ((θ : ℂ) * β)`. -/
theorem avoidedCrossingTwoByTwo_eq (lam₀ θ d₁ d₂ : ℝ) (β : ℂ) :
    (lam₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (θ : ℂ) • hermitianTwoByTwo d₁ d₂ β =
      hermitianTwoByTwo (lam₀ + θ * d₁) (lam₀ + θ * d₂) ((θ : ℂ) * β) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Hermiticity of the avoided-crossing family
`(lam₀ : ℂ) • 1 + (θ : ℂ) • hermitianTwoByTwo d₁ d₂ β`. -/
theorem isHermitian_avoidedCrossingTwoByTwo (lam₀ θ d₁ d₂ : ℝ) (β : ℂ) :
    ((lam₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (θ : ℂ) • hermitianTwoByTwo d₁ d₂ β).IsHermitian := by
  rw [avoidedCrossingTwoByTwo_eq]
  exact isHermitian_hermitianTwoByTwo _ _ _

/-- Exact eigenvalue separation of `(lam₀ : ℂ) • 1 + (θ : ℂ) • hermitianTwoByTwo d₁ d₂ β`:
`hM.eigenvalues₀ 0 - hM.eigenvalues₀ 1 = |θ| * √((d₁ - d₂)² + 4‖β‖²)`. -/
theorem avoidedCrossingTwoByTwo_gap (lam₀ θ d₁ d₂ : ℝ) (β : ℂ)
    (hM : ((lam₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (θ : ℂ) • hermitianTwoByTwo d₁ d₂ β).IsHermitian :=
        isHermitian_avoidedCrossingTwoByTwo lam₀ θ d₁ d₂ β) :
    hM.eigenvalues₀ 0 - hM.eigenvalues₀ 1 = |θ| * Real.sqrt ((d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2) := by
  have hcongr : hM.eigenvalues₀ =
      (isHermitian_hermitianTwoByTwo
        (lam₀ + θ * d₁) (lam₀ + θ * d₂) ((θ : ℂ) * β)).eigenvalues₀ := by
    congr 1
    exact avoidedCrossingTwoByTwo_eq lam₀ θ d₁ d₂ β
  rw [hcongr, hermitianTwoByTwo_eigenvalues_gap]
  have hsq : ((lam₀ + θ * d₁) - (lam₀ + θ * d₂)) ^ 2 + 4 * ‖(θ : ℂ) * β‖ ^ 2 =
      θ ^ 2 * ((d₁ - d₂) ^ 2 + 4 * ‖β‖ ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq_eq_abs]

/-- When `d₁ = d₂`, the avoided-crossing spectral gap reduces to `2 * |θ| * ‖β‖`. -/
theorem avoidedCrossingTwoByTwo_gap_of_diag_eq (lam₀ θ : ℝ) {d₁ d₂ : ℝ} (hd : d₁ = d₂) (β : ℂ)
    (hM : ((lam₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (θ : ℂ) • hermitianTwoByTwo d₁ d₂ β).IsHermitian :=
        isHermitian_avoidedCrossingTwoByTwo lam₀ θ d₁ d₂ β) :
    hM.eigenvalues₀ 0 - hM.eigenvalues₀ 1 = 2 * |θ| * ‖β‖ := by
  rw [avoidedCrossingTwoByTwo_gap lam₀ θ d₁ d₂ β hM, hd, sub_self, zero_pow two_ne_zero, zero_add,
    show 4 * ‖β‖ ^ 2 = (2 * ‖β‖) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  ring

/-- Upper aligned eigenvector `(1 / √2) • (e₀ + (β / ‖β‖) • e₁)` for the equal-diagonal
`2 × 2` avoided crossing with off-diagonal coupling `β`. -/
def avoidedCrossingEigvecPos (β : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
      (β / (‖β‖ : ℂ)) • EuclideanSpace.single (1 : Fin 2) (1 : ℂ))

/-- Lower aligned eigenvector `(1 / √2) • (e₀ - (β / ‖β‖) • e₁)` for the equal-diagonal
`2 × 2` avoided crossing with off-diagonal coupling `β`. -/
def avoidedCrossingEigvecNeg (β : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) -
      (β / (‖β‖ : ℂ)) • EuclideanSpace.single (1 : Fin 2) (1 : ℂ))

/-- Definitional expansion of `PaperLib.Matrix.avoidedCrossingEigvecPos`. -/
theorem avoidedCrossingEigvecPos_def (β : ℂ) :
    avoidedCrossingEigvecPos β =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
          (β / (‖β‖ : ℂ)) • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) := by rfl

/-- Definitional expansion of `PaperLib.Matrix.avoidedCrossingEigvecNeg`. -/
theorem avoidedCrossingEigvecNeg_def (β : ℂ) :
    avoidedCrossingEigvecNeg β =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) -
          (β / (‖β‖ : ℂ)) • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) := by rfl

/-- Coordinate evaluation of `PaperLib.Matrix.avoidedCrossingEigvecPos`. -/
@[simp, grind =]
theorem avoidedCrossingEigvecPos_apply (β : ℂ) (i : Fin 2) :
    avoidedCrossingEigvecPos β i = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ![1, β / (‖β‖ : ℂ)] i := by
  fin_cases i <;> simp [avoidedCrossingEigvecPos, EuclideanSpace.single]

/-- Coordinate evaluation of `PaperLib.Matrix.avoidedCrossingEigvecNeg`. -/
@[simp, grind =]
theorem avoidedCrossingEigvecNeg_apply (β : ℂ) (i : Fin 2) :
    avoidedCrossingEigvecNeg β i = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ![1, -(β / (‖β‖ : ℂ))] i := by
  fin_cases i <;> simp [avoidedCrossingEigvecNeg, EuclideanSpace.single]

private lemma star_unitPhase_mul_self {β : ℂ} (hβ : β ≠ 0) :
    star (β / (‖β‖ : ℂ)) * (β / (‖β‖ : ℂ)) = 1 := by
  have hn : (‖β‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ)
  rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm, Complex.conj_mul',
    sq, div_self (mul_ne_zero hn hn)]

private lemma inv_sqrt_two_mul_self :
    (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) : ℂ) = 1 / 2 := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt zero_le_two
  push_cast
  rw [one_div, ← mul_inv, h]
  norm_num

private lemma inner_fin_two (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, y⟫_ℂ = star (x 0) * y 0 + star (x 1) * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply, Complex.star_def]
  rw [mul_comm (y.ofLp 0), mul_comm (y.ofLp 1)]

private lemma toEuclideanLin_fin_two_apply (M : Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    M.toEuclideanLin x i = M i 0 * x 0 + M i 1 * x 1 := by
  change (M *ᵥ x.ofLp) i = M i 0 * x 0 + M i 1 * x 1
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- For `β ≠ 0`, `PaperLib.Matrix.avoidedCrossingEigvecPos β` and
`PaperLib.Matrix.avoidedCrossingEigvecNeg β` form an orthonormal pair in
`EuclideanSpace ℂ (Fin 2)`. -/
theorem orthonormal_avoidedCrossingEigvec {β : ℂ} (hβ : β ≠ 0) :
    Orthonormal ℂ ![avoidedCrossingEigvecPos β, avoidedCrossingEigvecNeg β] := by
  rw [orthonormal_iff_ite]
  have hphase := star_unitPhase_mul_self hβ
  have hhalf := inv_sqrt_two_mul_self
  have hcs : star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  intro i j
  refine Fin.cases ?_ (Fin.cases ?_ fun k ↦ Fin.elim0 k) i <;>
    refine Fin.cases ?_ (Fin.cases ?_ fun k ↦ Fin.elim0 k) j
  all_goals
    simp only [Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
    rw [inner_fin_two]
    simp only [avoidedCrossingEigvecPos_apply, avoidedCrossingEigvecNeg_apply, cons_val_zero,
      cons_val_one, star_mul, star_neg, hcs, mul_one]
  · linear_combination hhalf + (1 / 2 : ℂ) * hphase +
      star (β / (‖β‖ : ℂ)) * (β / (‖β‖ : ℂ)) * hhalf
  · linear_combination hhalf - (1 / 2 : ℂ) * hphase -
      star (β / (‖β‖ : ℂ)) * (β / (‖β‖ : ℂ)) * hhalf
  · linear_combination hhalf - (1 / 2 : ℂ) * hphase -
      star (β / (‖β‖ : ℂ)) * (β / (‖β‖ : ℂ)) * hhalf
  · linear_combination hhalf + (1 / 2 : ℂ) * hphase +
      star (β / (‖β‖ : ℂ)) * (β / (‖β‖ : ℂ)) * hhalf

/-- `PaperLib.Matrix.avoidedCrossingEigvecPos β` is an eigenvector of
`PaperLib.Matrix.hermitianTwoByTwo d₀ d₀ β` with eigenvalue `d₀ + ‖β‖`. -/
theorem hermitianTwoByTwo_toEuclideanLin_avoidedCrossingEigvecPos (d₀ : ℝ) (β : ℂ) :
    (hermitianTwoByTwo d₀ d₀ β).toEuclideanLin (avoidedCrossingEigvecPos β) =
      ((d₀ + ‖β‖ : ℝ) : ℂ) • avoidedCrossingEigvecPos β := by
  have hsb : star β * (β / (‖β‖ : ℂ)) = (‖β‖ : ℂ) := by
    by_cases hβ : β = 0
    · simp [hβ]
    · have hn : (‖β‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ)
      rw [Complex.star_def, mul_div_assoc', mul_comm (starRingEnd ℂ β) β, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hn]
  ext i
  change (hermitianTwoByTwo d₀ d₀ β).toEuclideanLin (avoidedCrossingEigvecPos β) i =
    ((d₀ + ‖β‖ : ℝ) : ℂ) * avoidedCrossingEigvecPos β i
  rw [toEuclideanLin_fin_two_apply]
  refine Fin.cases ?_ (Fin.cases ?_ fun k ↦ Fin.elim0 k) i
  · simp only [hermitianTwoByTwo_apply, cons_val_zero, cons_val_one, avoidedCrossingEigvecPos_apply,
      Complex.ofReal_add]
    linear_combination ((1 / Real.sqrt 2 : ℝ) : ℂ) * hsb
  · simp only [Fin.succ_zero_eq_one, hermitianTwoByTwo_apply, cons_val_zero, cons_val_one,
      avoidedCrossingEigvecPos_apply, Complex.ofReal_add]
    by_cases hβ : β = 0
    · simp [hβ]
    · have hn : (‖β‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ)
      field_simp [hn]; ring

/-- `PaperLib.Matrix.avoidedCrossingEigvecNeg β` is an eigenvector of
`PaperLib.Matrix.hermitianTwoByTwo d₀ d₀ β` with eigenvalue `d₀ - ‖β‖`. -/
theorem hermitianTwoByTwo_toEuclideanLin_avoidedCrossingEigvecNeg (d₀ : ℝ) (β : ℂ) :
    (hermitianTwoByTwo d₀ d₀ β).toEuclideanLin (avoidedCrossingEigvecNeg β) =
      ((d₀ - ‖β‖ : ℝ) : ℂ) • avoidedCrossingEigvecNeg β := by
  have hsb : star β * (-(β / (‖β‖ : ℂ))) = -(‖β‖ : ℂ) := by
    by_cases hβ : β = 0
    · simp [hβ]
    · have hn : (‖β‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ)
      rw [mul_neg, Complex.star_def, mul_div_assoc', mul_comm (starRingEnd ℂ β) β,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
        mul_div_cancel_right₀ _ hn]
  ext i
  change (hermitianTwoByTwo d₀ d₀ β).toEuclideanLin (avoidedCrossingEigvecNeg β) i =
    ((d₀ - ‖β‖ : ℝ) : ℂ) * avoidedCrossingEigvecNeg β i
  rw [toEuclideanLin_fin_two_apply]
  refine Fin.cases ?_ (Fin.cases ?_ fun k ↦ Fin.elim0 k) i
  · simp only [hermitianTwoByTwo_apply, cons_val_zero, cons_val_one, avoidedCrossingEigvecNeg_apply,
      Complex.ofReal_sub]
    linear_combination ((1 / Real.sqrt 2 : ℝ) : ℂ) * hsb
  · simp only [Fin.succ_zero_eq_one, hermitianTwoByTwo_apply, cons_val_zero, cons_val_one,
      avoidedCrossingEigvecNeg_apply, Complex.ofReal_sub]
    by_cases hβ : β = 0
    · simp [hβ]
    · have hn : (‖β‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ)
      field_simp [hn]; ring

/-- Eigenpair equation of `PaperLib.Matrix.avoidedCrossingEigvecPos β` for the avoided-crossing
family `(lam₀ : ℂ) • 1 + (θ : ℂ) • hermitianTwoByTwo d₀ d₀ β`. -/
theorem avoidedCrossingTwoByTwo_toEuclideanLin_avoidedCrossingEigvecPos
    (lam₀ θ d₀ : ℝ) (β : ℂ) :
    ((lam₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (θ : ℂ) • hermitianTwoByTwo d₀ d₀ β).toEuclideanLin (avoidedCrossingEigvecPos β) =
      ((lam₀ + θ * (d₀ + ‖β‖) : ℝ) : ℂ) • avoidedCrossingEigvecPos β := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, toEuclideanLin,
    toLpLin_one, LinearMap.id_apply]
  rw [show ((toLpLin 2 2) (hermitianTwoByTwo d₀ d₀ β)) (avoidedCrossingEigvecPos β) =
      (hermitianTwoByTwo d₀ d₀ β).toEuclideanLin (avoidedCrossingEigvecPos β) from rfl,
    hermitianTwoByTwo_toEuclideanLin_avoidedCrossingEigvecPos, smul_smul, ← add_smul]
  push_cast; rfl

/-- Eigenpair equation of `PaperLib.Matrix.avoidedCrossingEigvecNeg β` for the avoided-crossing
family `(lam₀ : ℂ) • 1 + (θ : ℂ) • hermitianTwoByTwo d₀ d₀ β`. -/
theorem avoidedCrossingTwoByTwo_toEuclideanLin_avoidedCrossingEigvecNeg
    (lam₀ θ d₀ : ℝ) (β : ℂ) :
    ((lam₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (θ : ℂ) • hermitianTwoByTwo d₀ d₀ β).toEuclideanLin (avoidedCrossingEigvecNeg β) =
      ((lam₀ + θ * (d₀ - ‖β‖) : ℝ) : ℂ) • avoidedCrossingEigvecNeg β := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, toEuclideanLin,
    toLpLin_one, LinearMap.id_apply]
  rw [show ((toLpLin 2 2) (hermitianTwoByTwo d₀ d₀ β)) (avoidedCrossingEigvecNeg β) =
      (hermitianTwoByTwo d₀ d₀ β).toEuclideanLin (avoidedCrossingEigvecNeg β) from rfl,
    hermitianTwoByTwo_toEuclideanLin_avoidedCrossingEigvecNeg, smul_smul, ← add_smul]
  push_cast; rfl

/-- At an avoided crossing (`β ≠ 0`, equal diagonals `d₀`), the symmetry-breaking perturbation
matrix element between the aligned eigenvectors `v₋` and `v₊` vanishes identically. -/
theorem inner_avoidedCrossingEigvec_breaking_eq_zero (d₀ : ℝ) {β : ℂ} (hβ : β ≠ 0) :
    ⟪avoidedCrossingEigvecNeg β,
      (hermitianTwoByTwo d₀ d₀ β).toEuclideanLin (avoidedCrossingEigvecPos β)⟫_ℂ = 0 := by
  rw [hermitianTwoByTwo_toEuclideanLin_avoidedCrossingEigvecPos, inner_smul_right]
  have horth : ⟪avoidedCrossingEigvecNeg β, avoidedCrossingEigvecPos β⟫_ℂ = 0 := by
    simpa using
      (orthonormal_avoidedCrossingEigvec hβ).inner_eq_zero (show (1 : Fin 2) ≠ 0 by decide)
  rw [horth, mul_zero]

/-- Exact off-diagonal matrix element of a diagonal perturbation `O₁ = diag(μ₁, μ₂)` between the
aligned avoided-crossing eigenvectors `v₋` and `v₊`: `⟪v₋, O₁ v₊⟫_ℂ = ((μ₁ - μ₂) / 2 : ℝ)`. -/
theorem inner_avoidedCrossingEigvec_diagonal_eq (μ₁ μ₂ : ℝ) {β : ℂ} (hβ : β ≠ 0) :
    ⟪avoidedCrossingEigvecNeg β,
      (Matrix.diagonal ![(μ₁ : ℂ), (μ₂ : ℂ)]).toEuclideanLin (avoidedCrossingEigvecPos β)⟫_ℂ =
      (((μ₁ - μ₂) / 2 : ℝ) : ℂ) := by
  have hphase := star_unitPhase_mul_self hβ
  have hhalf := inv_sqrt_two_mul_self
  have hcs : star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [inner_fin_two, toEuclideanLin_fin_two_apply, toEuclideanLin_fin_two_apply]
  simp only [diagonal_apply_eq, diagonal_apply_ne _ (show (0 : Fin 2) ≠ 1 by decide),
    diagonal_apply_ne _ (show (1 : Fin 2) ≠ 0 by decide), zero_mul, add_zero, zero_add,
    cons_val_zero, cons_val_one, avoidedCrossingEigvecPos_apply, avoidedCrossingEigvecNeg_apply,
    star_mul, star_neg, hcs, mul_one]
  rw [show (((μ₁ - μ₂) / 2 : ℝ) : ℂ) = ((μ₁ : ℂ) - μ₂) * (1 / 2 : ℂ) by push_cast; ring]
  linear_combination (μ₁ : ℂ) * hhalf - (μ₂ : ℂ) * ((1 / 2 : ℂ) * hphase +
    star (β / (‖β‖ : ℂ)) * (β / (‖β‖ : ℂ)) * hhalf)

/-- Modulus of the off-diagonal matrix element of a diagonal operator `O₁ = diag(μ₁, μ₂)` between
the aligned avoided-crossing eigenvectors: `‖⟪v₋, O₁ v₊⟫_ℂ‖ = |μ₁ - μ₂| / 2`. -/
theorem inner_avoidedCrossingEigvec_diagonal (μ₁ μ₂ : ℝ) {β : ℂ} (hβ : β ≠ 0) :
    ‖⟪avoidedCrossingEigvecNeg β,
      (Matrix.diagonal ![(μ₁ : ℂ), (μ₂ : ℂ)]).toEuclideanLin (avoidedCrossingEigvecPos β)⟫_ℂ‖ =
      |μ₁ - μ₂| / 2 := by
  rw [inner_avoidedCrossingEigvec_diagonal_eq μ₁ μ₂ hβ, Complex.norm_real, Real.norm_eq_abs,
    abs_div]
  norm_num

/-- Exact `1 / θ` scaling of the `(+, -)` first-order eigenvector perturbation ratio for a
diagonal sweep perturbation `O₁ = diag(μ₁, μ₂)` at an avoided crossing (`θ ≠ 0`, `β ≠ 0`). -/
theorem avoidedCrossing_perturbation_ratio_eq (A : Matrix (Fin 2) (Fin 2) ℂ)
    (lam₀ d₀ μ₁ μ₂ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) {β : ℂ} (hβ : β ≠ 0) :
    2 * (⟪avoidedCrossingEigvecPos β, A.toEuclideanLin (avoidedCrossingEigvecNeg β)⟫_ℂ *
        ⟪avoidedCrossingEigvecNeg β,
          (Matrix.diagonal ![(μ₁ : ℂ), (μ₂ : ℂ)]).toEuclideanLin
            (avoidedCrossingEigvecPos β)⟫_ℂ).re /
        ((lam₀ + θ * (d₀ + ‖β‖)) - (lam₀ + θ * (d₀ - ‖β‖))) =
      ((⟪avoidedCrossingEigvecPos β, A.toEuclideanLin (avoidedCrossingEigvecNeg β)⟫_ℂ).re *
        (μ₁ - μ₂) / (2 * ‖β‖)) / θ := by
  rw [inner_avoidedCrossingEigvec_diagonal_eq μ₁ μ₂ hβ]
  have hre : (⟪avoidedCrossingEigvecPos β, A.toEuclideanLin (avoidedCrossingEigvecNeg β)⟫_ℂ *
      (((μ₁ - μ₂) / 2 : ℝ) : ℂ)).re =
      (⟪avoidedCrossingEigvecPos β, A.toEuclideanLin (avoidedCrossingEigvecNeg β)⟫_ℂ).re *
        ((μ₁ - μ₂) / 2) := by
    simp
  have hgap : (lam₀ + θ * (d₀ + ‖β‖)) - (lam₀ + θ * (d₀ - ‖β‖)) = 2 * θ * ‖β‖ := by ring
  have hbn : ‖β‖ ≠ 0 := norm_ne_zero_iff.mpr hβ
  rw [hre, hgap]
  field_simp [hθ, hbn]

/-- Spectral-gap form of `PaperLib.Matrix.avoidedCrossing_perturbation_ratio_eq` for `0 < θ`,
expressing the denominator directly as `hM.eigenvalues₀ 0 - hM.eigenvalues₀ 1` for
`M = (lam₀ : ℂ) • 1 + (θ : ℂ) • hermitianTwoByTwo d₀ d₀ β`. -/
theorem avoidedCrossing_perturbation_ratio_eq_of_pos (A : Matrix (Fin 2) (Fin 2) ℂ)
    (lam₀ d₀ μ₁ μ₂ : ℝ) {θ : ℝ} (hθ : 0 < θ) {β : ℂ} (hβ : β ≠ 0)
    (hM : ((lam₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (θ : ℂ) • hermitianTwoByTwo d₀ d₀ β).IsHermitian :=
        isHermitian_avoidedCrossingTwoByTwo lam₀ θ d₀ d₀ β) :
    2 * (⟪avoidedCrossingEigvecPos β, A.toEuclideanLin (avoidedCrossingEigvecNeg β)⟫_ℂ *
        ⟪avoidedCrossingEigvecNeg β,
          (Matrix.diagonal ![(μ₁ : ℂ), (μ₂ : ℂ)]).toEuclideanLin
            (avoidedCrossingEigvecPos β)⟫_ℂ).re /
        (hM.eigenvalues₀ 0 - hM.eigenvalues₀ 1) =
      ((⟪avoidedCrossingEigvecPos β, A.toEuclideanLin (avoidedCrossingEigvecNeg β)⟫_ℂ).re *
        (μ₁ - μ₂) / (2 * ‖β‖)) / θ := by
  rw [avoidedCrossingTwoByTwo_gap_of_diag_eq lam₀ θ rfl β hM, abs_of_pos hθ]
  have hgap : 2 * θ * ‖β‖ = (lam₀ + θ * (d₀ + ‖β‖)) - (lam₀ + θ * (d₀ - ‖β‖)) := by ring
  rw [hgap]
  exact avoidedCrossing_perturbation_ratio_eq A lam₀ d₀ μ₁ μ₂ hθ.ne' hβ

end AvoidedCrossing

/-! ### General n × n Two-Dimensional Compression and O(θ²) Stability -/

section SubspaceCompressionAndStability

/-- The `n × 2` frame matrix with columns `v₁` and `v₂`. -/
def pairFrameMatrix {n : Type*} (v₁ v₂ : EuclideanSpace ℂ n) : Matrix n (Fin 2) ℂ :=
  Matrix.of fun i j ↦ ![v₁, v₂] j i

/-- Definitional expansion of `PaperLib.Matrix.pairFrameMatrix`. -/
theorem pairFrameMatrix_def {n : Type*} (v₁ v₂ : EuclideanSpace ℂ n) :
    pairFrameMatrix v₁ v₂ = Matrix.of fun i j ↦ ![v₁, v₂] j i := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.pairFrameMatrix`. -/
@[simp, grind =]
theorem pairFrameMatrix_apply {n : Type*} (v₁ v₂ : EuclideanSpace ℂ n) (i : n) (j : Fin 2) :
    pairFrameMatrix v₁ v₂ i j = ![v₁, v₂] j i := by rfl

private lemma pairFrameMatrix_conjTranspose_mul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (v₁ v₂ : EuclideanSpace ℂ n) (j k : Fin 2) :
    ((pairFrameMatrix v₁ v₂)ᴴ * M * pairFrameMatrix v₁ v₂) j k =
      ⟪![v₁, v₂] j, M.toEuclideanLin (![v₁, v₂] k)⟫_ℂ := by
  simp only [Matrix.mul_apply, conjTranspose_apply, pairFrameMatrix_apply, PiLp.inner_apply,
    RCLike.inner_apply, Complex.star_def, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  change star ((![v₁, v₂] j).ofLp b) * M b a * (![v₁, v₂] k).ofLp a =
    M b a * (![v₁, v₂] k).ofLp a * (starRingEnd ℂ) ((![v₁, v₂] j).ofLp b)
  rw [Complex.star_def]
  ring

/-- For an orthonormal pair `![v₁, v₂]`, `pairFrameMatrix v₁ v₂` is isometric: `Uᴴ * U = 1`. -/
theorem conjTranspose_mul_pairFrameMatrix_eq_one {n : Type*} [Fintype n]
    {v₁ v₂ : EuclideanSpace ℂ n} (hv : Orthonormal ℂ ![v₁, v₂]) :
    (pairFrameMatrix v₁ v₂)ᴴ * pairFrameMatrix v₁ v₂ = 1 := by
  classical
  ext j k
  have h1 := pairFrameMatrix_conjTranspose_mul_apply (1 : Matrix n n ℂ) v₁ v₂ j k
  rw [Matrix.mul_one] at h1
  rw [h1, toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.one_apply]
  exact (orthonormal_iff_ite.mp hv) j k

/-- Exact `2 × 2` compression of `M₀ + (θ : ℂ) • B` onto an orthonormal eigenspace pair
`v₁, v₂` of `M₀` with common eigenvalue `lam₀`. -/
theorem twoByTwoCompression_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ B : Matrix n n ℂ} (hB : B.IsHermitian) {v₁ v₂ : EuclideanSpace ℂ n}
    (hv : Orthonormal ℂ ![v₁, v₂]) {lam₀ : ℝ}
    (hv₁ : M₀.toEuclideanLin v₁ = (lam₀ : ℂ) • v₁)
    (hv₂ : M₀.toEuclideanLin v₂ = (lam₀ : ℂ) • v₂) (θ : ℝ) :
    (pairFrameMatrix v₁ v₂)ᴴ * (M₀ + (θ : ℂ) • B) * pairFrameMatrix v₁ v₂ =
      (lam₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (θ : ℂ) • hermitianTwoByTwo
          (⟪v₁, B.toEuclideanLin v₁⟫_ℂ).re
          (⟪v₂, B.toEuclideanLin v₂⟫_ℂ).re
          ⟪v₂, B.toEuclideanLin v₁⟫_ℂ := by
  have hsymB := isSymmetric_toEuclideanLin_iff.mpr hB
  have hb11 : ((⟪v₁, B.toEuclideanLin v₁⟫_ℂ).re : ℂ) = ⟪v₁, B.toEuclideanLin v₁⟫_ℂ :=
    Complex.ext rfl (by simpa using (hsymB.im_inner_self_apply v₁).symm)
  have hb22 : ((⟪v₂, B.toEuclideanLin v₂⟫_ℂ).re : ℂ) = ⟪v₂, B.toEuclideanLin v₂⟫_ℂ :=
    Complex.ext rfl (by simpa using (hsymB.im_inner_self_apply v₂).symm)
  have hb12 : star ⟪v₂, B.toEuclideanLin v₁⟫_ℂ = ⟪v₁, B.toEuclideanLin v₂⟫_ℂ := by
    rw [Complex.star_def, inner_conj_symm]
    exact hsymB v₁ v₂
  have horth := orthonormal_iff_ite.mp hv
  ext j k
  rw [pairFrameMatrix_conjTranspose_mul_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, inner_add_right, inner_smul_right, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply]
  refine Fin.cases ?_ (Fin.cases ?_ fun r ↦ Fin.elim0 r) j <;>
    refine Fin.cases ?_ (Fin.cases ?_ fun r ↦ Fin.elim0 r) k <;>
    simp only [Fin.succ_zero_eq_one, cons_val_zero, cons_val_one, hv₁, hv₂, inner_smul_right,
      one_apply_eq, hermitianTwoByTwo_apply, hb11, hb22, hb12]
  · simpa using congrArg ((lam₀ : ℂ) * ·) (horth 0 0)
  · simpa using congrArg ((lam₀ : ℂ) * ·) (horth 0 1)
  · simpa using congrArg ((lam₀ : ℂ) * ·) (horth 1 0)
  · simpa using congrArg ((lam₀ : ℂ) * ·) (horth 1 1)

/-- Hermiticity of the `2 × 2` compression `(pairFrameMatrix v₁ v₂)ᴴ * (M₀ + (θ : ℂ) • B) *
pairFrameMatrix v₁ v₂`. -/
theorem isHermitian_twoByTwoCompression {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ B : Matrix n n ℂ} (hB : B.IsHermitian) {v₁ v₂ : EuclideanSpace ℂ n}
    (hv : Orthonormal ℂ ![v₁, v₂]) {lam₀ : ℝ}
    (hv₁ : M₀.toEuclideanLin v₁ = (lam₀ : ℂ) • v₁)
    (hv₂ : M₀.toEuclideanLin v₂ = (lam₀ : ℂ) • v₂) (θ : ℝ) :
    ((pairFrameMatrix v₁ v₂)ᴴ * (M₀ + (θ : ℂ) • B) * pairFrameMatrix v₁ v₂).IsHermitian := by
  rw [twoByTwoCompression_eq hB hv hv₁ hv₂ θ]
  exact isHermitian_avoidedCrossingTwoByTwo _ _ _ _ _

/-- Exact eigenvalue separation of the `2 × 2` compression
`Uᴴ * (M₀ + (θ : ℂ) • B) * U` on an orthonormal `lam₀`-eigenspace pair `v₁, v₂`. -/
theorem twoByTwoCompression_gap {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ B : Matrix n n ℂ} (hB : B.IsHermitian) {v₁ v₂ : EuclideanSpace ℂ n}
    (hv : Orthonormal ℂ ![v₁, v₂]) {lam₀ : ℝ}
    (hv₁ : M₀.toEuclideanLin v₁ = (lam₀ : ℂ) • v₁)
    (hv₂ : M₀.toEuclideanLin v₂ = (lam₀ : ℂ) • v₂) (θ : ℝ)
    (hC : ((pairFrameMatrix v₁ v₂)ᴴ * (M₀ + (θ : ℂ) • B) * pairFrameMatrix v₁ v₂).IsHermitian :=
      isHermitian_twoByTwoCompression hB hv hv₁ hv₂ θ) :
    hC.eigenvalues₀ 0 - hC.eigenvalues₀ 1 =
      |θ| * Real.sqrt (((⟪v₁, B.toEuclideanLin v₁⟫_ℂ).re -
          (⟪v₂, B.toEuclideanLin v₂⟫_ℂ).re) ^ 2 + 4 * ‖⟪v₂, B.toEuclideanLin v₁⟫_ℂ‖ ^ 2) := by
  have hcongr : hC.eigenvalues₀ =
      (isHermitian_avoidedCrossingTwoByTwo lam₀ θ
        (⟪v₁, B.toEuclideanLin v₁⟫_ℂ).re
        (⟪v₂, B.toEuclideanLin v₂⟫_ℂ).re
        ⟪v₂, B.toEuclideanLin v₁⟫_ℂ).eigenvalues₀ := by
    congr 1
    exact twoByTwoCompression_eq hB hv hv₁ hv₂ θ
  rw [hcongr, avoidedCrossingTwoByTwo_gap]

/-- For `θ ≠ 0`, the `2 × 2` compression gap equals the equal-diagonal formula
`2 * |θ| * ‖⟪v₂, B v₁⟫_ℂ‖` if and only if the two diagonal perturbation elements coincide. -/
theorem twoByTwoCompression_gap_eq_two_mul_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ B : Matrix n n ℂ} (hB : B.IsHermitian) {v₁ v₂ : EuclideanSpace ℂ n}
    (hv : Orthonormal ℂ ![v₁, v₂]) {lam₀ : ℝ}
    (hv₁ : M₀.toEuclideanLin v₁ = (lam₀ : ℂ) • v₁)
    (hv₂ : M₀.toEuclideanLin v₂ = (lam₀ : ℂ) • v₂) {θ : ℝ} (hθ : θ ≠ 0)
    (hC : ((pairFrameMatrix v₁ v₂)ᴴ * (M₀ + (θ : ℂ) • B) * pairFrameMatrix v₁ v₂).IsHermitian :=
      isHermitian_twoByTwoCompression hB hv hv₁ hv₂ θ) :
    hC.eigenvalues₀ 0 - hC.eigenvalues₀ 1 = 2 * |θ| * ‖⟪v₂, B.toEuclideanLin v₁⟫_ℂ‖ ↔
      (⟪v₁, B.toEuclideanLin v₁⟫_ℂ).re = (⟪v₂, B.toEuclideanLin v₂⟫_ℂ).re := by
  rw [twoByTwoCompression_gap hB hv hv₁ hv₂ θ hC]
  set b₁₁ := (⟪v₁, B.toEuclideanLin v₁⟫_ℂ).re
  set b₂₂ := (⟪v₂, B.toEuclideanLin v₂⟫_ℂ).re
  set β := ⟪v₂, B.toEuclideanLin v₁⟫_ℂ
  have htabs : 0 < |θ| := abs_pos.mpr hθ
  rw [show 2 * |θ| * ‖β‖ = |θ| * (2 * ‖β‖) by ring, mul_right_inj' htabs.ne']
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  constructor
  · intro h
    have hsq : (b₁₁ - b₂₂) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    rw [h, sub_self, zero_pow two_ne_zero, zero_add]
    ring

private lemma isHermitian_smul_real {n : Type*} {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (θ : ℝ) : ((θ : ℂ) • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

private lemma card_eq_of_isometric_pair {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {Q : Matrix n k ℂ} (hQQ' : Qᴴ * Q = 1) (hQQ : Q * Qᴴ = 1) :
    Fintype.card n = Fintype.card k := by
  have htr : Matrix.trace (Q * Qᴴ) = Matrix.trace (Qᴴ * Q) := Matrix.trace_mul_comm Q Qᴴ
  rw [hQQ, hQQ', Matrix.trace_one, Matrix.trace_one] at htr
  exact Nat.cast_injective htr

private lemma eigenvalues₀_conjTranspose_mul_mul_of_unitary {n k : Type*} [Fintype n]
    [DecidableEq n] [Fintype k] [DecidableEq k] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {Q : Matrix n k ℂ} (hQQ' : Qᴴ * Q = 1) (hQQ : Q * Qᴴ = 1) (i : Fin (Fintype.card n)) :
    hA.eigenvalues₀ i =
      (isHermitian_conjTranspose_mul_mul Q hA).eigenvalues₀
        (Fin.cast (card_eq_of_isometric_pair hQQ' hQQ) i) := by
  have hcard := card_eq_of_isometric_pair hQQ' hQQ
  have hchar : (Qᴴ * A * Q).charpoly = A.charpoly := by
    rw [Matrix.mul_assoc, charpoly_mul_comm_of_le Qᴴ (A * Q) hcard.le, ← hcard, Nat.sub_self,
      pow_zero, one_mul, Matrix.mul_assoc, hQQ, Matrix.mul_one]
  have hlist : List.ofFn (isHermitian_conjTranspose_mul_mul Q hA).eigenvalues₀ =
      List.ofFn hA.eigenvalues₀ := by
    rw [← (isHermitian_conjTranspose_mul_mul Q hA).sort_roots_charpoly_eq_eigenvalues₀,
      ← hA.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  have hik : i.1 < Fintype.card k := hcard ▸ i.isLt
  have hget := congrArg (fun l : List ℝ ↦ l[i.1]?) hlist
  rw [List.getElem?_ofFn, List.getElem?_ofFn] at hget
  simp only [i.isLt, hik, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.symm

private lemma eigenvalues₀_fromBlocks_zero {m : Type*} [Fintype m] [DecidableEq m]
    {C₂ : Matrix (Fin 2) (Fin 2) ℂ} (hC₂ : C₂.IsHermitian)
    {D : Matrix m m ℂ} (hD : D.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card m)
    (hk_hi : ∀ h : 0 < k, hC₂.eigenvalues₀ 0 ≤ hD.eigenvalues₀ ⟨k - 1, by omega⟩)
    (hk_lo : ∀ h : k < Fintype.card m, hD.eigenvalues₀ ⟨k, h⟩ ≤ hC₂.eigenvalues₀ 1) :
    let hB := IsHermitian.fromBlocks hC₂ conjTranspose_zero hD
    hB.eigenvalues₀ ⟨k, by simp [Fintype.card_sum]; omega⟩ = hC₂.eigenvalues₀ 0 ∧
      hB.eigenvalues₀ ⟨k + 1, by simp [Fintype.card_sum]; omega⟩ = hC₂.eigenvalues₀ 1 := by
  intro hB
  set lD : List ℝ := List.ofFn hD.eigenvalues₀
  set lC : List ℝ := [hC₂.eigenvalues₀ 0, hC₂.eigenvalues₀ 1]
  set l : List ℝ := lD.take k ++ lC ++ lD.drop k
  have hlD_len : lD.length = Fintype.card m := by simp [lD]
  have hlD_sorted : lD.SortedGE := hD.eigenvalues₀_antitone.sortedGE_ofFn
  have hlC_sorted : lC.SortedGE := by
    rw [List.sortedGE_iff_pairwise]
    simp [lC, hC₂.eigenvalues₀_antitone (show (0 : Fin (Fintype.card (Fin 2))) ≤ 1 by decide)]
  have htake_C : ∀ x ∈ lD.take k, ∀ y ∈ lC, x ≥ y := by
    intro x hx y hy
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    have hk_idx : idx < k := (Nat.lt_min.mp (by simpa using hidx)).1
    have hx_ge : hD.eigenvalues₀ ⟨k - 1, by omega⟩ ≤ (lD.take k)[idx] := by
      simp only [List.getElem_take, List.getElem_ofFn, lD]
      exact hD.eigenvalues₀_antitone (by simp only [Fin.le_def]; omega)
    have hy_le : y ≤ hC₂.eigenvalues₀ 0 := by
      simp only [lC, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact le_rfl
      · exact hC₂.eigenvalues₀_antitone (show (0 : Fin (Fintype.card (Fin 2))) ≤ 1 by decide)
    exact (hy_le.trans (hk_hi (by omega))).trans hx_ge
  have hC_drop : ∀ x ∈ lC, ∀ y ∈ lD.drop k, x ≥ y := by
    intro x hx y hy
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy
    have hlen : idx < lD.length - k := by simpa using hidx
    have hk_lt : k < Fintype.card m := by omega
    have hy_le : (lD.drop k)[idx] ≤ hD.eigenvalues₀ ⟨k, hk_lt⟩ := by
      simp only [List.getElem_drop, List.getElem_ofFn, lD]
      exact hD.eigenvalues₀_antitone (by simp only [Fin.le_def]; omega)
    have hx_ge : hC₂.eigenvalues₀ 1 ≤ x := by
      simp only [lC, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hC₂.eigenvalues₀_antitone (show (0 : Fin (Fintype.card (Fin 2))) ≤ 1 by decide)
      · exact le_rfl
    exact hy_le.trans ((hk_lo hk_lt).trans hx_ge)
  have htake_drop : ∀ x ∈ lD.take k, ∀ y ∈ lD.drop k, x ≥ y := by
    have hsplit : lD.take k ++ lD.drop k = lD := List.take_append_drop k lD
    have hp := hlD_sorted.pairwise
    rw [← hsplit, List.pairwise_append] at hp
    exact hp.2.2
  have hl_sorted : l.SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hlD_sorted.pairwise.take, hlC_sorted.pairwise, htake_C⟩,
      hlD_sorted.pairwise.drop, ?_⟩
    intro x hx y hy
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact htake_drop x hx1 y hy
    · exact hC_drop x hx2 y hy
  have hlC_perm : List.ofFn hC₂.eigenvalues₀ = lC := by
    apply List.ext_getElem (by simp [lC])
    intro i hi1 hi2
    rcases i with _ | _ | _
    · exact congrArg hC₂.eigenvalues₀ rfl
    · exact congrArg hC₂.eigenvalues₀ (Fin.ext (by simp))
    · simp [lC] at hi2
  have hperm_roots :
      ((fromBlocks C₂ 0 0 D).charpoly.roots.map RCLike.re) = (l : Multiset ℝ) := by
    rw [charpoly_fromBlocks_zero₁₂, Polynomial.roots_mul
      (mul_ne_zero C₂.charpoly_monic.ne_zero D.charpoly_monic.ne_zero), Multiset.map_add]
    have hsortC : (C₂.charpoly.roots.map RCLike.re : Multiset ℝ) = lC := by
      rw [← (C₂.charpoly.roots.map RCLike.re).sort_eq (· ≥ ·),
        hC₂.sort_roots_charpoly_eq_eigenvalues₀, hlC_perm]
    have hsortD : (D.charpoly.roots.map RCLike.re : Multiset ℝ) = lD := by
      rw [← (D.charpoly.roots.map RCLike.re).sort_eq (· ≥ ·),
        hD.sort_roots_charpoly_eq_eigenvalues₀]
    rw [hsortC, hsortD]
    have hperm : (lC ++ lD).Perm l := by
      simpa only [l, List.append_assoc, List.take_append_drop] using
        (List.perm_append_comm (l₁ := lC) (l₂ := lD.take k)).append_right (lD.drop k)
    exact Multiset.coe_eq_coe.mpr hperm
  have hlist : List.ofFn hB.eigenvalues₀ = l := by
    rw [← hB.sort_roots_charpoly_eq_eigenvalues₀, hperm_roots, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by simpa only [decide_eq_true_eq] using hl_sorted.pairwise)
  have hlen_take : (lD.take k).length = k := by simp [hlD_len, hk]
  have h0 : l[k]? = some (hC₂.eigenvalues₀ 0) := by simp [l, hlen_take, lC]
  have h1 : l[k + 1]? = some (hC₂.eigenvalues₀ 1) := by simp [l, hlen_take, lC]
  rw [← hlist, List.getElem?_ofFn] at h0 h1
  simp only [show k < Fintype.card (Fin 2 ⊕ m) by simp [Fintype.card_sum]; omega,
    show k + 1 < Fintype.card (Fin 2 ⊕ m) by simp [Fintype.card_sum]; omega, ↓reduceDIte,
    Option.some.injEq] at h0 h1
  exact ⟨by convert h0, by convert h1⟩

/-- **Invariant-block perturbative $O(\theta^2)$ gap stability**: if `A` is unitarily
block-diagonalized by `Q` into a `2 × 2` Hermitian block `C₂` and a complement `D` whose sorted
eigenvalues sit outside `(λ₋(C₂), λ₊(C₂))` (with `k` eigenvalues above and `|m| - k` below),
and `‖M - A‖ ≤ C * θ ^ 2`, then the `(k, k + 1)`-gap of `M` differs from the `2 × 2` gap of
`C₂` by at most `2 * C * θ ^ 2`. -/
theorem blockPerturbedTwoByTwo_eigenvalues_gap_bound {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {Q : Matrix n (Fin 2 ⊕ m) ℂ}
    (hQQ' : Qᴴ * Q = 1) (hQQ : Q * Qᴴ = 1) {A M : Matrix n n ℂ}
    (hA : A.IsHermitian) (hM : M.IsHermitian) {C₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hC₂ : C₂.IsHermitian) {D : Matrix m m ℂ} (hD : D.IsHermitian)
    (hblk : Qᴴ * A * Q = Matrix.fromBlocks C₂ 0 0 D) {k : ℕ} (hk : k ≤ Fintype.card m)
    (hk_hi : ∀ h : 0 < k, hC₂.eigenvalues₀ 0 ≤ hD.eigenvalues₀ ⟨k - 1, by omega⟩)
    (hk_lo : ∀ h : k < Fintype.card m, hD.eigenvalues₀ ⟨k, h⟩ ≤ hC₂.eigenvalues₀ 1)
    {i j : Fin (Fintype.card n)} (hi : i.1 = k) (hj : j.1 = k + 1)
    {C θ : ℝ} (hR : ‖M - A‖ ≤ C * θ ^ 2) :
    |(hM.eigenvalues₀ i - hM.eigenvalues₀ j) - (hC₂.eigenvalues₀ 0 - hC₂.eigenvalues₀ 1)| ≤
      2 * C * θ ^ 2 := by
  have hA_blk := isHermitian_conjTranspose_mul_mul Q hA
  obtain ⟨h0, h1⟩ := eigenvalues₀_fromBlocks_zero hC₂ hD hk hk_hi hk_lo
  have hcard := card_eq_of_isometric_pair hQQ' hQQ
  have hAi : hA.eigenvalues₀ i = hC₂.eigenvalues₀ 0 := by
    rw [eigenvalues₀_conjTranspose_mul_mul_of_unitary hA hQQ' hQQ i]
    have hcongr : hA_blk.eigenvalues₀ =
        (IsHermitian.fromBlocks hC₂ conjTranspose_zero hD).eigenvalues₀ := by congr 1
    rw [hcongr, show Fin.cast hcard i = ⟨k, by simp [Fintype.card_sum]; omega⟩ from Fin.ext hi]
    exact h0
  have hAj : hA.eigenvalues₀ j = hC₂.eigenvalues₀ 1 := by
    rw [eigenvalues₀_conjTranspose_mul_mul_of_unitary hA hQQ' hQQ j]
    have hcongr : hA_blk.eigenvalues₀ =
        (IsHermitian.fromBlocks hC₂ conjTranspose_zero hD).eigenvalues₀ := by congr 1
    rw [hcongr, show Fin.cast hcard j = ⟨k + 1, by simp [Fintype.card_sum]; omega⟩ from
      Fin.ext hj]
    exact h1
  have hwi := (hM.abs_eigenvalues₀_sub_le_norm hA i).trans hR
  have hwj := (hM.abs_eigenvalues₀_sub_le_norm hA j).trans hR
  rw [← hAi, ← hAj]
  have htri : |(hM.eigenvalues₀ i - hM.eigenvalues₀ j) -
      (hA.eigenvalues₀ i - hA.eigenvalues₀ j)| ≤
      |hM.eigenvalues₀ i - hA.eigenvalues₀ i| + |hM.eigenvalues₀ j - hA.eigenvalues₀ j| := by
    rw [show (hM.eigenvalues₀ i - hM.eigenvalues₀ j) - (hA.eigenvalues₀ i - hA.eigenvalues₀ j) =
      (hM.eigenvalues₀ i - hA.eigenvalues₀ i) - (hM.eigenvalues₀ j - hA.eigenvalues₀ j) by ring]
    exact abs_sub _ _
  linarith

private lemma l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one {n k : Type*} [Fintype n]
    [Fintype k] [DecidableEq k] {U : Matrix n k ℂ} (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self U, hU]
    exact l2_opNorm_one_le
  nlinarith [norm_nonneg U]

private lemma l2_opNorm_conjTranspose_mul_mul_le {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {U : Matrix n k ℂ} (hU : Uᴴ * U = 1) (B : Matrix n n ℂ) :
    ‖Uᴴ * B * U‖ ≤ ‖B‖ := by
  have hUn : ‖U‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hU
  have hUhn : ‖Uᴴ‖ ≤ 1 := by simpa [l2_opNorm_conjTranspose] using hUn
  calc ‖Uᴴ * B * U‖ ≤ ‖Uᴴ * B‖ * ‖U‖ := l2_opNorm_mul _ _
    _ ≤ (‖Uᴴ‖ * ‖B‖) * ‖U‖ := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ (1 * ‖B‖) * 1 := by gcongr
    _ = ‖B‖ := by ring

private lemma l2_opNorm_fromBlocks_sub_le {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (M : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℂ) :
    ‖M.toBlocks₁₁‖ ≤ ‖M‖ ∧ ‖M.toBlocks₁₂‖ ≤ ‖M‖ ∧ ‖M.toBlocks₂₂‖ ≤ ‖M‖ := by
  let I₁ : Matrix (m₁ ⊕ m₂) m₁ ℂ :=
    Matrix.of fun s i ↦ Sum.elim (fun a ↦ if a = i then 1 else 0) (fun _ ↦ 0) s
  let I₂ : Matrix (m₁ ⊕ m₂) m₂ ℂ :=
    Matrix.of fun s j ↦ Sum.elim (fun _ ↦ 0) (fun b ↦ if b = j then 1 else 0) s
  have hI₁ : I₁ᴴ * I₁ = 1 := by
    ext i j; simp [I₁, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, eq_comm]
  have hI₂ : I₂ᴴ * I₂ = 1 := by
    ext i j; simp [I₂, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, eq_comm]
  have h11 : M.toBlocks₁₁ = I₁ᴴ * M * I₁ := by
    ext i j; simp [I₁, Matrix.mul_apply, Fintype.sum_sum_type, toBlocks₁₁]
  have h12 : M.toBlocks₁₂ = I₁ᴴ * M * I₂ := by
    ext i j; simp [I₁, I₂, Matrix.mul_apply, Fintype.sum_sum_type, toBlocks₁₂]
  have h22 : M.toBlocks₂₂ = I₂ᴴ * M * I₂ := by
    ext i j; simp [I₂, Matrix.mul_apply, Fintype.sum_sum_type, toBlocks₂₂]
  have hn1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hI₁
  have hn2 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hI₂
  have hn1h : ‖I₁ᴴ‖ ≤ 1 := by simpa [l2_opNorm_conjTranspose] using hn1
  refine ⟨h11 ▸ l2_opNorm_conjTranspose_mul_mul_le hI₁ M, ?_,
    h22 ▸ l2_opNorm_conjTranspose_mul_mul_le hI₂ M⟩
  rw [h12]
  calc ‖I₁ᴴ * M * I₂‖ ≤ ‖I₁ᴴ * M‖ * ‖I₂‖ := l2_opNorm_mul _ _
    _ ≤ (‖I₁ᴴ‖ * ‖M‖) * ‖I₂‖ := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ (1 * ‖M‖) * 1 := by gcongr
    _ = ‖M‖ := by ring

private lemma l2_opNorm_offDiagBlock_le {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (X : Matrix m₁ m₂ ℂ) :
    ‖Matrix.fromBlocks 0 X (-Xᴴ) 0‖ ≤ ‖X‖ := by
  let K := Matrix.fromBlocks (0 : Matrix m₁ m₁ ℂ) X (-Xᴴ) 0
  have hKK : Kᴴ * K = Matrix.fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X) := by
    rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_neg,
      conjTranspose_conjTranspose, fromBlocks_multiply]
    simp
  rw [← sq_le_sq₀ (norm_nonneg K) (norm_nonneg X), pow_two, pow_two,
    ← l2_opNorm_conjTranspose_mul_self K, hKK, ← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let v₁ : EuclideanSpace ℂ m₁ := WithLp.toLp 2 (v.ofLp ∘ Sum.inl)
  let v₂ : EuclideanSpace ℂ m₂ := WithLp.toLp 2 (v.ofLp ∘ Sum.inr)
  have hv_sq : ‖v‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, v₁, v₂]; rfl
  have hmul1 : ‖WithLp.toLp 2 ((X * Xᴴ) *ᵥ v₁.ofLp)‖ ≤ ‖X‖ ^ 2 * ‖v₁‖ := by
    have hn : ‖X * Xᴴ‖ ≤ ‖X‖ ^ 2 :=
      (l2_opNorm_mul _ _).trans_eq (by rw [l2_opNorm_conjTranspose, sq])
    exact ((X * Xᴴ).l2_opNorm_mulVec v₁).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hmul2 : ‖WithLp.toLp 2 ((Xᴴ * X) *ᵥ v₂.ofLp)‖ ≤ ‖X‖ ^ 2 * ‖v₂‖ := by
    have hn : ‖Xᴴ * X‖ ≤ ‖X‖ ^ 2 := by rw [l2_opNorm_conjTranspose_mul_self, sq]
    exact ((Xᴴ * X).l2_opNorm_mulVec v₂).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hdecomp : ‖toEuclideanCLM (n := m₁ ⊕ m₂) (𝕜 := ℂ)
      (Matrix.fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X)) v‖ ^ 2 =
      ‖WithLp.toLp 2 ((X * Xᴴ) *ᵥ v₁.ofLp)‖ ^ 2 +
        ‖WithLp.toLp 2 ((Xᴴ * X) *ᵥ v₂.ofLp)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ofLp_toEuclideanCLM,
      mulVec, dotProduct]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [v₁]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [v₂]
  have hKv_sq : ‖toEuclideanCLM (n := m₁ ⊕ m₂) (𝕜 := ℂ)
      (Matrix.fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X)) v‖ ^ 2 ≤ (‖X‖ ^ 2 * ‖v‖) ^ 2 := by
    rw [hdecomp]
    calc ‖WithLp.toLp 2 ((X * Xᴴ) *ᵥ v₁.ofLp)‖ ^ 2 +
          ‖WithLp.toLp 2 ((Xᴴ * X) *ᵥ v₂.ofLp)‖ ^ 2
        ≤ (‖X‖ ^ 2 * ‖v₁‖) ^ 2 + (‖X‖ ^ 2 * ‖v₂‖) ^ 2 := by gcongr
      _ = (‖X‖ ^ 2) ^ 2 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by ring
      _ = (‖X‖ ^ 2 * ‖v‖) ^ 2 := by rw [← hv_sq]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by simpa [sq] using hKv_sq)

private lemma exists_inv_sub_scalar_of_hermitian {m : Type*} [Fintype m] [DecidableEq m]
    {D₀ : Matrix m m ℂ} (hD₀ : D₀.IsHermitian) {lam₀ δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ j : m, δ ≤ |hD₀.eigenvalues j - lam₀|) :
    ∃ J : Matrix m m ℂ,
      J * (D₀ - (lam₀ : ℂ) • 1) = 1 ∧ (D₀ - (lam₀ : ℂ) • 1) * J = 1 ∧ ‖J‖ ≤ δ⁻¹ := by
  let U : Matrix m m ℂ := (hD₀.eigenvectorUnitary : Matrix m m ℂ)
  have hUU' : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hD₀.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hD₀.eigenvectorUnitary
  let d : m → ℂ := fun j ↦ ((hD₀.eigenvalues j - lam₀ : ℝ) : ℂ)
  let di : m → ℂ := fun j ↦ (((hD₀.eigenvalues j - lam₀)⁻¹ : ℝ) : ℂ)
  have hD_eq : D₀ - (lam₀ : ℂ) • 1 = U * diagonal d * Uᴴ := by
    have h0 : D₀ = U * diagonal (RCLike.ofReal ∘ hD₀.eigenvalues) * Uᴴ := by
      simpa [U, star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hD₀.spectral_theorem
    have hlam : (lam₀ : ℂ) • (1 : Matrix m m ℂ) = U * diagonal (fun _ ↦ (lam₀ : ℂ)) * Uᴴ := by
      rw [show diagonal (fun _ : m ↦ (lam₀ : ℂ)) = (lam₀ : ℂ) • 1 by
        ext a b; by_cases hab : a = b <;> simp [hab]]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    rw [h0, hlam, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext a b; by_cases hab : a = b <;> simp [hab, d]
  have hddi : ∀ j, d j * di j = 1 := fun j ↦ by
    have hne : hD₀.eigenvalues j - lam₀ ≠ 0 := abs_pos.mp (hδ.trans_le (hsep j))
    dsimp [d, di]; norm_cast; exact mul_inv_cancel₀ hne
  let J := U * diagonal di * Uᴴ
  refine ⟨J, ?_, ?_, ?_⟩
  · calc J * (D₀ - (lam₀ : ℂ) • 1)
        = U * diagonal di * (Uᴴ * U) * diagonal d * Uᴴ := by
          rw [hD_eq]; simp only [J, Matrix.mul_assoc]
      _ = U * (diagonal di * diagonal d) * Uᴴ := by
          rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
          congr 2; ext a b
          by_cases hab : a = b
          · subst hab; simp [mul_comm (di a), hddi]
          · simp [hab]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  · calc (D₀ - (lam₀ : ℂ) • 1) * J
        = U * diagonal d * (Uᴴ * U) * diagonal di * Uᴴ := by
          rw [hD_eq]; simp only [J, Matrix.mul_assoc]
      _ = U * (diagonal d * diagonal di) * Uᴴ := by
          rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
          congr 2; ext a b
          by_cases hab : a = b
          · subst hab; simp [hddi]
          · simp [hab]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  · calc ‖J‖ = ‖(hD₀.eigenvectorUnitary : Matrix m m ℂ) * diagonal di *
          star (hD₀.eigenvectorUnitary : Matrix m m ℂ)‖ := rfl
      _ = ‖diagonal di‖ := by
          rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
      _ = ‖di‖ := l2_opNorm_diagonal di
      _ ≤ δ⁻¹ := (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hδ.le)).mpr fun j ↦ by
          have hdj : ‖di j‖ = |hD₀.eigenvalues j - lam₀|⁻¹ := by
            dsimp [di]; rw [Complex.norm_real, Real.norm_eq_abs, abs_inv]
          exact hdj ▸ inv_anti₀ hδ (hsep j)

private lemma cayley_skew_inv_norm_le {N : Type*} [Fintype N] [DecidableEq N]
    {T : Matrix N N ℂ} (hT : Tᴴ = -T) : (1 - T).det ≠ 0 ∧ ‖(1 - T)⁻¹‖ ≤ 1 := by
  have hnorm_lower : ∀ x : EuclideanSpace ℂ N, ‖x‖ ≤ ‖(1 - T).toEuclideanLin x‖ := by
    intro x
    have hre : ‖x‖ ^ 2 = (⟪x, (1 - T).toEuclideanLin x⟫_ℂ).re := by
      have hsym : ⟪x, T.toEuclideanLin x⟫_ℂ = -⟪T.toEuclideanLin x, x⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hT,
          map_neg, LinearMap.neg_apply, inner_neg_left]
      have hre_T : (⟪x, T.toEuclideanLin x⟫_ℂ).re = 0 := by
        have hsum : (⟪x, T.toEuclideanLin x⟫_ℂ).re + (⟪T.toEuclideanLin x, x⟫_ℂ).re = 0 := by
          simpa using congrArg Complex.re (add_eq_zero_iff_eq_neg.mpr hsym)
        have hconj : (⟪T.toEuclideanLin x, x⟫_ℂ).re = (⟪x, T.toEuclideanLin x⟫_ℂ).re := by
          simpa using (inner_re_symm (𝕜 := ℂ) (T.toEuclideanLin x) x)
        linarith
      rw [map_sub, toEuclideanLin, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply,
        inner_sub_right, Complex.sub_re, hre_T, sub_zero, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hcs : ‖x‖ * ‖x‖ ≤ ‖x‖ * ‖(1 - T).toEuclideanLin x‖ := by
      rw [← pow_two, hre]
      exact (RCLike.re_le_norm (⟪x, (1 - T).toEuclideanLin x⟫_ℂ)).trans (norm_inner_le_norm _ _)
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · exact le_of_mul_le_mul_left hcs (norm_pos_iff.mpr hx0)
  have hdet : (1 - T).det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv0, hMv⟩ := exists_mulVec_eq_zero_iff.mpr hdet0
    let x : EuclideanSpace ℂ N := WithLp.toLp 2 v
    have hTx : (1 - T).toEuclideanLin x = 0 := by
      apply WithLp.ofLp_injective 2
      change (1 - T) *ᵥ v = 0
      exact hMv
    have hxle := hnorm_lower x
    rw [hTx, norm_zero, norm_le_zero_iff] at hxle
    exact hv0 (congrArg WithLp.ofLp hxle)
  refine ⟨hdet, ?_⟩
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  let x := ((1 - T)⁻¹).toEuclideanLin y
  have hTx : (1 - T).toEuclideanLin x = y :=
    toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet y
  simpa [x, one_mul] using (hnorm_lower x).trans_eq (congrArg norm hTx)

private lemma cayley_unitary_decoupling {N : Type*} [Fintype N] [DecidableEq N]
    {S : Matrix N N ℂ} (hS : Sᴴ = -S) (A₀ B₀ : Matrix N N ℂ) :
    ∃ V ∈ Matrix.unitaryGroup N ℂ,
      ‖(V : Matrix N N ℂ)ᴴ * (A₀ + B₀) * (V : Matrix N N ℂ) -
          (A₀ + B₀ + (2 : ℂ) • (A₀ * S - S * A₀))‖ ≤
        8 * ‖S‖ ^ 2 * ‖A₀‖ + 4 * ‖S‖ * ‖B₀‖ := by
  have hSneg : (-S)ᴴ = -(-S) := by rw [conjTranspose_neg, hS]
  obtain ⟨hdet_sub, h_inv_sub⟩ := cayley_skew_inv_norm_le hS
  obtain ⟨hdet_add_neg, h_inv_add_neg⟩ := cayley_skew_inv_norm_le hSneg
  have hdet_add : (1 + S).det ≠ 0 := by simpa [sub_neg_eq_add] using hdet_add_neg
  have h_inv_add : ‖(1 + S)⁻¹‖ ≤ 1 := by simpa [sub_neg_eq_add] using h_inv_add_neg
  have hmul1 : (1 - S) * (1 - S)⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_sub)
  have hmul2 : (1 - S)⁻¹ * (1 - S) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_sub)
  have hmul4 : (1 + S)⁻¹ * (1 + S) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_add)
  have hcomm : (1 - S) * (1 + S) = (1 + S) * (1 - S) := by noncomm_ring
  have hinv_conj : ((1 - S)⁻¹)ᴴ = (1 + S)⁻¹ := by
    have hmul : (1 + S) * ((1 - S)⁻¹)ᴴ = 1 := by
      have h1 : (1 - S)ᴴ = 1 + S := by rw [conjTranspose_sub, conjTranspose_one, hS, sub_neg_eq_add]
      rw [← h1, ← conjTranspose_mul, hmul2, conjTranspose_one]
    calc ((1 - S)⁻¹)ᴴ = (1 + S)⁻¹ * (1 + S) * ((1 - S)⁻¹)ᴴ := by rw [hmul4, Matrix.one_mul]
      _ = (1 + S)⁻¹ * ((1 + S) * ((1 - S)⁻¹)ᴴ) := by rw [Matrix.mul_assoc]
      _ = (1 + S)⁻¹ := by rw [hmul, Matrix.mul_one]
  let V : Matrix N N ℂ := (1 + S) * (1 - S)⁻¹
  have hVh : Vᴴ = (1 + S)⁻¹ * (1 - S) := by
    rw [conjTranspose_mul, hinv_conj, conjTranspose_add, conjTranspose_one, hS,
      ← sub_eq_add_neg]
  have hV_mem : V ∈ Matrix.unitaryGroup N ℂ := by
    rw [mem_unitaryGroup_iff']
    calc Vᴴ * V = (1 + S)⁻¹ * ((1 - S) * (1 + S)) * (1 - S)⁻¹ := by
          rw [hVh]; simp only [V, Matrix.mul_assoc]
      _ = ((1 + S)⁻¹ * (1 + S)) * ((1 - S) * (1 - S)⁻¹) := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hmul4, hmul1, Matrix.one_mul]
  have hV_norm : ‖V‖ ≤ 1 := by
    have hsq : ‖V‖ * ‖V‖ ≤ 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self V,
        show Vᴴ * V = 1 from mem_unitaryGroup_iff'.mp hV_mem]
      exact l2_opNorm_one_le
    nlinarith [norm_nonneg V]
  have h2S_eq : (1 + S) - (1 - S) = (2 : ℂ) • S := by ext a b; simp; ring
  have hn2S_eq : (1 - S) - (1 + S) = -((2 : ℂ) • S) := by ext a b; simp; ring
  have hV_sub_1 : V - 1 = (2 : ℂ) • (S * (1 - S)⁻¹) := by
    calc V - 1 = (1 + S) * (1 - S)⁻¹ - (1 - S) * (1 - S)⁻¹ := by rw [hmul1]
      _ = ((1 + S) - (1 - S)) * (1 - S)⁻¹ := by rw [← Matrix.sub_mul]
      _ = (2 : ℂ) • (S * (1 - S)⁻¹) := by rw [h2S_eq, Matrix.smul_mul]
  have hV_sub_2S : V - 1 - (2 : ℂ) • S = (2 : ℂ) • (S * (S * (1 - S)⁻¹)) := by
    have hinv_expand : (1 - S)⁻¹ - 1 = S * (1 - S)⁻¹ := by
      calc (1 - S)⁻¹ - 1 = (1 - (1 - S)) * (1 - S)⁻¹ := by
            rw [Matrix.sub_mul, Matrix.one_mul, hmul1]
        _ = S * (1 - S)⁻¹ := by rw [sub_sub_cancel]
    calc V - 1 - (2 : ℂ) • S = (2 : ℂ) • (S * ((1 - S)⁻¹ - 1)) := by
          rw [hV_sub_1, Matrix.mul_sub, Matrix.mul_one, smul_sub]
      _ = (2 : ℂ) • (S * (S * (1 - S)⁻¹)) := by rw [hinv_expand]
  have hVh_sub_1 : Vᴴ - 1 = -((2 : ℂ) • ((1 + S)⁻¹ * S)) := by
    calc Vᴴ - 1 = (1 + S)⁻¹ * (1 - S) - (1 + S)⁻¹ * (1 + S) := by rw [hVh, hmul4]
      _ = (1 + S)⁻¹ * ((1 - S) - (1 + S)) := by rw [← Matrix.mul_sub]
      _ = -((2 : ℂ) • ((1 + S)⁻¹ * S)) := by rw [hn2S_eq, Matrix.mul_neg, Matrix.mul_smul]
  have hVh_add_2S : Vᴴ - 1 + (2 : ℂ) • S = (2 : ℂ) • ((1 + S)⁻¹ * S * S) := by
    have hinv_expand : (1 + S)⁻¹ - 1 = -((1 + S)⁻¹ * S) := by
      calc (1 + S)⁻¹ - 1 = (1 + S)⁻¹ * (1 - (1 + S)) := by
            rw [Matrix.mul_sub, Matrix.mul_one, hmul4]
        _ = -((1 + S)⁻¹ * S) := by rw [show 1 - (1 + S) = -S by abel, Matrix.mul_neg]
    have hfactor : Vᴴ - 1 + (2 : ℂ) • S = -((2 : ℂ) • (((1 + S)⁻¹ - 1) * S)) := by
      rw [hVh_sub_1, Matrix.sub_mul, Matrix.one_mul]
      ext a b; simp; ring
    rw [hfactor, hinv_expand, Matrix.neg_mul, smul_neg, neg_neg]
  have h_id : Vᴴ * (A₀ + B₀) * V - (A₀ + B₀ + (2 : ℂ) • (A₀ * S - S * A₀)) =
      (Vᴴ - 1) * A₀ * (V - 1) + (Vᴴ - 1 + (2 : ℂ) • S) * A₀ + A₀ * (V - 1 - (2 : ℂ) • S) +
        (Vᴴ - 1) * B₀ * V + B₀ * (V - 1) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, smul_sub, Matrix.mul_smul, Matrix.smul_mul]
    abel
  have hn_V1 : ‖V - 1‖ ≤ 2 * ‖S‖ := by
    rw [hV_sub_1, norm_smul, Complex.norm_ofNat]
    calc 2 * ‖S * (1 - S)⁻¹‖ ≤ 2 * (‖S‖ * ‖(1 - S)⁻¹‖) := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ 2 * (‖S‖ * 1) := by gcongr
      _ = 2 * ‖S‖ := by ring
  have hn_Vh1 : ‖Vᴴ - 1‖ ≤ 2 * ‖S‖ := by
    rw [hVh_sub_1, norm_neg, norm_smul, Complex.norm_ofNat]
    calc 2 * ‖(1 + S)⁻¹ * S‖ ≤ 2 * (‖(1 + S)⁻¹‖ * ‖S‖) := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ 2 * (1 * ‖S‖) := by gcongr
      _ = 2 * ‖S‖ := by ring
  have hn_V2 : ‖V - 1 - (2 : ℂ) • S‖ ≤ 2 * ‖S‖ ^ 2 := by
    rw [hV_sub_2S, norm_smul, Complex.norm_ofNat]
    calc 2 * ‖S * (S * (1 - S)⁻¹)‖ ≤ 2 * (‖S‖ * ‖S * (1 - S)⁻¹‖) := by
          gcongr; exact l2_opNorm_mul _ _
      _ ≤ 2 * (‖S‖ * (‖S‖ * ‖(1 - S)⁻¹‖)) := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ 2 * (‖S‖ * (‖S‖ * 1)) := by gcongr
      _ = 2 * ‖S‖ ^ 2 := by ring
  have hn_Vh2 : ‖Vᴴ - 1 + (2 : ℂ) • S‖ ≤ 2 * ‖S‖ ^ 2 := by
    rw [hVh_add_2S, norm_smul, Complex.norm_ofNat]
    calc 2 * ‖(1 + S)⁻¹ * S * S‖ ≤ 2 * (‖(1 + S)⁻¹ * S‖ * ‖S‖) := by
          gcongr; exact l2_opNorm_mul _ _
      _ ≤ 2 * (‖(1 + S)⁻¹‖ * ‖S‖ * ‖S‖) := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ 2 * (1 * ‖S‖ * ‖S‖) := by gcongr
      _ = 2 * ‖S‖ ^ 2 := by ring
  refine ⟨V, hV_mem, ?_⟩
  rw [h_id]
  have h1 : ‖(Vᴴ - 1) * A₀ * (V - 1)‖ ≤ 4 * ‖S‖ ^ 2 * ‖A₀‖ := by
    calc ‖(Vᴴ - 1) * A₀ * (V - 1)‖ ≤ ‖Vᴴ - 1‖ * ‖A₀‖ * ‖V - 1‖ :=
          (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (2 * ‖S‖) * ‖A₀‖ * (2 * ‖S‖) := by gcongr
      _ = 4 * ‖S‖ ^ 2 * ‖A₀‖ := by ring
  have h2 : ‖(Vᴴ - 1 + (2 : ℂ) • S) * A₀‖ ≤ 2 * ‖S‖ ^ 2 * ‖A₀‖ :=
    (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hn_Vh2 (norm_nonneg _))
  have h3 : ‖A₀ * (V - 1 - (2 : ℂ) • S)‖ ≤ 2 * ‖S‖ ^ 2 * ‖A₀‖ :=
    (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_left hn_V2 (norm_nonneg _)).trans_eq (by ring))
  have h4 : ‖(Vᴴ - 1) * B₀ * V‖ ≤ 2 * ‖S‖ * ‖B₀‖ := by
    calc ‖(Vᴴ - 1) * B₀ * V‖ ≤ ‖Vᴴ - 1‖ * ‖B₀‖ * ‖V‖ :=
          (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (2 * ‖S‖) * ‖B₀‖ * 1 := by gcongr
      _ = 2 * ‖S‖ * ‖B₀‖ := by ring
  have h5 : ‖B₀ * (V - 1)‖ ≤ 2 * ‖S‖ * ‖B₀‖ :=
    (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_left hn_V1 (norm_nonneg _)).trans_eq (by ring))
  calc ‖(Vᴴ - 1) * A₀ * (V - 1) + (Vᴴ - 1 + (2 : ℂ) • S) * A₀ + A₀ * (V - 1 - (2 : ℂ) • S) +
        (Vᴴ - 1) * B₀ * V + B₀ * (V - 1)‖
      ≤ ‖(Vᴴ - 1) * A₀ * (V - 1) + (Vᴴ - 1 + (2 : ℂ) • S) * A₀ + A₀ * (V - 1 - (2 : ℂ) • S) +
          (Vᴴ - 1) * B₀ * V‖ + ‖B₀ * (V - 1)‖ := norm_add_le _ _
    _ ≤ ‖(Vᴴ - 1) * A₀ * (V - 1) + (Vᴴ - 1 + (2 : ℂ) • S) * A₀ + A₀ * (V - 1 - (2 : ℂ) • S)‖ +
          ‖(Vᴴ - 1) * B₀ * V‖ + ‖B₀ * (V - 1)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖(Vᴴ - 1) * A₀ * (V - 1) + (Vᴴ - 1 + (2 : ℂ) • S) * A₀‖ +
          ‖A₀ * (V - 1 - (2 : ℂ) • S)‖ + ‖(Vᴴ - 1) * B₀ * V‖ + ‖B₀ * (V - 1)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (‖(Vᴴ - 1) * A₀ * (V - 1)‖ + ‖(Vᴴ - 1 + (2 : ℂ) • S) * A₀‖) +
          ‖A₀ * (V - 1 - (2 : ℂ) • S)‖ + ‖(Vᴴ - 1) * B₀ * V‖ + ‖B₀ * (V - 1)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ 8 * ‖S‖ ^ 2 * ‖A₀‖ + 4 * ‖S‖ * ‖B₀‖ :=
        (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5).trans_eq (by ring)

private lemma cayley_block_offDiag_decoupling {m : Type*} [Fintype m] [DecidableEq m]
    {M₀b Bb : Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ m) ℂ} (hBb : Bb.IsHermitian)
    {lam₀ δ θ : ℝ} (hδ : 0 < δ) {D₀ : Matrix m m ℂ} (hD₀ : D₀.IsHermitian)
    (hM₀_blk : M₀b = Matrix.fromBlocks ((lam₀ : ℂ) • 1) 0 0 D₀)
    (hsep : ∀ j : m, δ ≤ |hD₀.eigenvalues j - lam₀|)
    {normM₀ normB : ℝ} (hnM₀ : ‖M₀b‖ ≤ normM₀) (hnB : ‖Bb‖ ≤ normB)
    (hnb0 : 0 ≤ normB) :
    ∃ V ∈ Matrix.unitaryGroup (Fin 2 ⊕ m) ℂ,
      ‖(V : Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ m) ℂ)ᴴ * (M₀b + (θ : ℂ) • Bb) * V -
          Matrix.fromBlocks ((lam₀ : ℂ) • 1 + (θ : ℂ) • Bb.toBlocks₁₁) 0 0
            (D₀ + (θ : ℂ) • Bb.toBlocks₂₂)‖ ≤
        2 * (normM₀ * (normB / δ) ^ 2 + normB ^ 2 / δ) * θ ^ 2 := by
  obtain ⟨J, hJD, _, hJnorm⟩ := exists_inv_sub_scalar_of_hermitian hD₀ hδ hsep
  set B₁₁ := Bb.toBlocks₁₁; set B₁₂ := Bb.toBlocks₁₂
  set B₂₁ := Bb.toBlocks₂₁; set B₂₂ := Bb.toBlocks₂₂
  have hB_blocks : Bb = Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := (fromBlocks_toBlocks Bb).symm
  have hB_blk_herm := isHermitian_fromBlocks_iff.mp (hB_blocks ▸ hBb)
  have hB₁₂_conj : B₁₂ᴴ = B₂₁ := hB_blk_herm.2.1
  obtain ⟨_, hnB12, _⟩ := l2_opNorm_fromBlocks_sub_le Bb
  set X : Matrix (Fin 2) m ℂ := B₁₂ * J
  have hnX : ‖X‖ ≤ normB / δ :=
    (l2_opNorm_mul _ _).trans ((mul_le_mul (hnB12.trans hnB) hJnorm (norm_nonneg _)
      hnb0).trans_eq (div_eq_mul_inv _ _).symm)
  set K : Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ m) ℂ := Matrix.fromBlocks 0 X (-Xᴴ) 0
  have hK_skew : Kᴴ = -K := by
    rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_neg,
      conjTranspose_conjTranspose]
    ext a b; rcases a with a | a <;> rcases b with b | b <;> simp [K]
  have hnK : ‖K‖ ≤ normB / δ := (l2_opNorm_offDiagBlock_le X).trans hnX
  set S : Matrix (Fin 2 ⊕ m) (Fin 2 ⊕ m) ℂ := ((θ / 2 : ℝ) : ℂ) • K
  have hS_skew : Sᴴ = -S := by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hK_skew, smul_neg]
  have hS_norm : ‖S‖ ≤ |θ| / 2 * (normB / δ) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hnK (by positivity)
  have hXJ : X * (D₀ - (lam₀ : ℂ) • 1) = B₁₂ := by
    rw [Matrix.mul_assoc, hJD, Matrix.mul_one]
  have h12 : (lam₀ : ℂ) • X - X * D₀ = -B₁₂ := by
    rw [← hXJ, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]; abel
  have h21 : D₀ * (-Xᴴ) - (-Xᴴ) * ((lam₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = -B₂₁ := by
    have hct := congrArg conjTranspose h12
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, Complex.star_def,
      Complex.conj_ofReal, hD₀.eq, conjTranspose_neg, hB₁₂_conj] at hct
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_one, sub_neg_eq_add,
      add_comm, ← sub_eq_add_neg]
    exact hct
  have hcomm_K : M₀b * K - K * M₀b = -Matrix.fromBlocks 0 B₁₂ B₂₁ 0 := by
    rw [hM₀_blk]
    simp only [K, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · simp
    · simpa [Matrix.smul_mul, Matrix.one_mul] using congrFun (congrFun h12 a) b
    · simpa using congrFun (congrFun h21 a) b
    · simp
  have hA_eff : M₀b + (θ : ℂ) • Bb + (2 : ℂ) • (M₀b * S - S * M₀b) =
      Matrix.fromBlocks ((lam₀ : ℂ) • 1 + (θ : ℂ) • B₁₁) 0 0 (D₀ + (θ : ℂ) • B₂₂) := by
    have h2S : (2 : ℂ) • (M₀b * S - S * M₀b) = -((θ : ℂ) • Matrix.fromBlocks 0 B₁₂ B₂₁ 0) := by
      simp only [S, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, hcomm_K]
      rw [show (2 : ℂ) * ((θ / 2 : ℝ) : ℂ) = (θ : ℂ) by push_cast; ring, smul_neg]
    rw [h2S, hM₀_blk, hB_blocks]
    ext a b; rcases a with a | a <;> rcases b with b | b <;> simp
  obtain ⟨V, hV_mem, hV_err⟩ := cayley_unitary_decoupling hS_skew M₀b ((θ : ℂ) • Bb)
  refine ⟨V, hV_mem, (hA_eff ▸ hV_err).trans ?_⟩
  have h1 : 8 * ‖S‖ ^ 2 * ‖M₀b‖ ≤ 2 * normM₀ * (normB / δ) ^ 2 * θ ^ 2 := by
    have hs : ‖S‖ ^ 2 ≤ (|θ| / 2 * (normB / δ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hS_norm 2
    calc 8 * ‖S‖ ^ 2 * ‖M₀b‖ ≤ 8 * ((|θ| / 2 * (normB / δ)) ^ 2) * normM₀ := by gcongr
      _ = 2 * normM₀ * (normB / δ) ^ 2 * θ ^ 2 := by rw [mul_pow, div_pow, sq_abs]; ring
  have h2 : 4 * ‖S‖ * ‖(θ : ℂ) • Bb‖ ≤ 2 * (normB ^ 2 / δ) * θ ^ 2 := by
    have hBb_norm : ‖(θ : ℂ) • Bb‖ ≤ |θ| * normB := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hnB (abs_nonneg _)
    calc 4 * ‖S‖ * ‖(θ : ℂ) • Bb‖ ≤ 4 * (|θ| / 2 * (normB / δ)) * (|θ| * normB) := by gcongr
      _ = 2 * (normB ^ 2 / δ) * θ ^ 2 := by rw [← sq_abs θ]; ring
  linarith

private lemma eigenvalues₀_fromBlocks_gap_sep {m : Type*} [Fintype m] [DecidableEq m]
    {D₀ : Matrix m m ℂ} (hD₀ : D₀.IsHermitian) {B₁₁ : Matrix (Fin 2) (Fin 2) ℂ}
    (hB₁₁ : B₁₁.IsHermitian) {B₂₂ : Matrix m m ℂ} (hB₂₂ : B₂₂.IsHermitian)
    {lam₀ δ θ normB : ℝ} (hθ_small : |θ| * normB < δ / 2)
    (hnB11 : ‖B₁₁‖ ≤ normB) (hnB22 : ‖B₂₂‖ ≤ normB)
    (hsep : ∀ j : m, δ ≤ |hD₀.eigenvalues j - lam₀|) :
    let C₂ : Matrix (Fin 2) (Fin 2) ℂ := (lam₀ : ℂ) • 1 + (θ : ℂ) • B₁₁
    let Dθ : Matrix m m ℂ := D₀ + (θ : ℂ) • B₂₂
    let hC₂ : C₂.IsHermitian :=
      (isHermitian_smul_real isHermitian_one lam₀).add (isHermitian_smul_real hB₁₁ θ)
    let hDθ : Dθ.IsHermitian := hD₀.add (isHermitian_smul_real hB₂₂ θ)
    let k := #{r : Fin (Fintype.card m) | lam₀ < hD₀.eigenvalues₀ r}
    (∀ h : 0 < k, hC₂.eigenvalues₀ 0 ≤ hDθ.eigenvalues₀ ⟨k - 1, by
      have hk_le : k ≤ Fintype.card m := by
        simpa [k] using Finset.card_filter_le (Finset.univ : Finset (Fin (Fintype.card m))) _
      omega⟩) ∧
      (∀ h : k < Fintype.card m, hDθ.eigenvalues₀ ⟨k, h⟩ ≤ hC₂.eigenvalues₀ 1) := by
  intro C₂ Dθ hC₂ hDθ k
  have hC₂_bounds :
      ∀ r : Fin (Fintype.card (Fin 2)), |hC₂.eigenvalues₀ r - lam₀| ≤ |θ| * normB := by
    have hlam_herm : ((lam₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian :=
      isHermitian_smul_real isHermitian_one lam₀
    have hlam_eig : ∀ r : Fin (Fintype.card (Fin 2)), hlam_herm.eigenvalues₀ r = lam₀ := by
      have hcongr : ((lam₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          hermitianTwoByTwo lam₀ lam₀ 0 := by ext a b; fin_cases a <;> fin_cases b <;> simp
      have hcongr_eig : hlam_herm.eigenvalues₀ =
          (isHermitian_hermitianTwoByTwo lam₀ lam₀ 0).eigenvalues₀ := by congr 1
      have h01 := hermitianTwoByTwo_eigenvalues₀ lam₀ lam₀ 0
      intro r; rcases r with ⟨_ | _ | _, hr⟩
      · change hlam_herm.eigenvalues₀ 0 = lam₀
        rw [hcongr_eig, h01.1]; simp [hermitianTwoByTwoTopEigval_def]
      · change hlam_herm.eigenvalues₀ 1 = lam₀
        rw [hcongr_eig, h01.2]; simp [hermitianTwoByTwoBotEigval_def]
      · simp at hr
    intro r
    have hw := hC₂.abs_eigenvalues₀_sub_le_norm hlam_herm r
    rw [hlam_eig r, show C₂ - (lam₀ : ℂ) • 1 = (θ : ℂ) • B₁₁ by simp [C₂], norm_smul,
      Complex.norm_real, Real.norm_eq_abs] at hw
    exact hw.trans (mul_le_mul_of_nonneg_left hnB11 (abs_nonneg _))
  have hC₂_top : hC₂.eigenvalues₀ 0 < lam₀ + δ / 2 := by
    linarith [(abs_le.mp (hC₂_bounds 0)).2, hθ_small]
  have hC₂_bot : lam₀ - δ / 2 < hC₂.eigenvalues₀ 1 := by
    linarith [(abs_le.mp (hC₂_bounds 1)).1, hθ_small]
  have hDθ_weyl : ∀ r : Fin (Fintype.card m), |hDθ.eigenvalues₀ r - hD₀.eigenvalues₀ r| ≤
      |θ| * normB := by
    intro r
    have hw := hDθ.abs_eigenvalues₀_sub_le_norm hD₀ r
    rw [show Dθ - D₀ = (θ : ℂ) • B₂₂ by simp [Dθ], norm_smul, Complex.norm_real,
      Real.norm_eq_abs] at hw
    exact hw.trans (mul_le_mul_of_nonneg_left hnB22 (abs_nonneg _))
  have hD₀_sep : ∀ r : Fin (Fintype.card m),
      (r.1 < k → lam₀ + δ ≤ hD₀.eigenvalues₀ r) ∧
      (k ≤ r.1 → hD₀.eigenvalues₀ r ≤ lam₀ - δ) := by
    have hcard_flt : ∀ r : Fin (Fintype.card m), (lam₀ < hD₀.eigenvalues₀ r) ↔ r.1 < k := fun r ↦ by
      simpa [k] using (Tuple.lt_card_gt_iff_apply_gt_of_antitone hD₀.eigenvalues₀_antitone
        (j := r) (a := lam₀)).symm
    intro r
    have hsep_r : δ ≤ |hD₀.eigenvalues₀ r - lam₀| := by
      rw [← hD₀.eigenvalues_apply_equivOfCardEq]; exact hsep _
    rcases lt_or_ge lam₀ (hD₀.eigenvalues₀ r) with hgt | hle
    · refine ⟨fun _ ↦ ?_, fun hrk ↦ absurd ((hcard_flt r).mp hgt) (not_lt.mpr hrk)⟩
      rw [abs_of_pos (sub_pos.mpr hgt)] at hsep_r; linarith
    · refine ⟨fun hrk ↦ absurd ((hcard_flt r).mpr hrk) (not_lt.mpr hle), fun _ ↦ ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hsep_r; linarith
  refine ⟨fun hk0 ↦ ?_, fun hkm ↦ ?_⟩
  · have hk_le : k ≤ Fintype.card m := by
      simpa [k] using Finset.card_filter_le (Finset.univ : Finset (Fin (Fintype.card m))) _
    let idx : Fin (Fintype.card m) := ⟨k - 1, by omega⟩
    have hlt : idx.1 < k := by dsimp [idx]; omega
    have h1 := (hD₀_sep idx).1 hlt
    have h2 := abs_le.mp (hDθ_weyl idx)
    linarith
  · have h1 := (hD₀_sep ⟨k, hkm⟩).2 le_rfl
    have h2 := abs_le.mp (hDθ_weyl ⟨k, hkm⟩)
    linarith

/-- **Avoided-crossing $O(\theta^2)$ perturbative gap stability**: suppose `M₀` is unitarily
block-diagonalized by `Q` into a `lam₀`-degenerate `2 × 2` subspace and an external Hermitian block
`D₀` whose spectrum is separated from `lam₀` by `δ > 0`. For any Hermitian perturbation
`M = M₀ + (θ : ℂ) • B + R` with `|θ| * ‖B‖ < δ / 2`, the gap between the two perturbed eigenvalues
tracking `lam₀` agrees with the exact `2 × 2` avoided-crossing gap within `O(θ² + ‖R‖)`. -/
theorem twoByTwoAvoidedCrossing_o_sq_gap_bound {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {M₀ B R : Matrix n n ℂ}
    (hM₀ : M₀.IsHermitian) (hB : B.IsHermitian) (hR_herm : R.IsHermitian)
    {Q : Matrix n (Fin 2 ⊕ m) ℂ} (hQQ' : Qᴴ * Q = 1) (hQQ : Q * Qᴴ = 1)
    {lam₀ δ : ℝ} (hδ : 0 < δ) {D₀ : Matrix m m ℂ} (hD₀ : D₀.IsHermitian)
    (hM₀_blk : Qᴴ * M₀ * Q = Matrix.fromBlocks ((lam₀ : ℂ) • 1) 0 0 D₀)
    (hsep : ∀ j : m, δ ≤ |hD₀.eigenvalues j - lam₀|)
    {θ C_R : ℝ} (hθ_small : |θ| * ‖B‖ < δ / 2) (hR : ‖R‖ ≤ C_R * θ ^ 2)
    {i j : Fin (Fintype.card n)}
    (hi : i.1 = #{r : Fin (Fintype.card m) | lam₀ < hD₀.eigenvalues₀ r})
    (hj : j.1 = i.1 + 1) :
    let hM : (M₀ + (θ : ℂ) • B + R).IsHermitian :=
      (hM₀.add (by
        rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hB.eq])).add
        hR_herm
    let b₁₁ := ((Qᴴ * B * Q) (Sum.inl 0) (Sum.inl 0)).re
    let b₂₂ := ((Qᴴ * B * Q) (Sum.inl 1) (Sum.inl 1)).re
    let β := (Qᴴ * B * Q) (Sum.inl 1) (Sum.inl 0)
    |(hM.eigenvalues₀ i - hM.eigenvalues₀ j) -
        |θ| * Real.sqrt ((b₁₁ - b₂₂) ^ 2 + 4 * ‖β‖ ^ 2)| ≤
      2 * (2 * (‖M₀‖ * (‖B‖ / δ) ^ 2 + ‖B‖ ^ 2 / δ) + C_R) * θ ^ 2 := by
  intro hM b₁₁ b₂₂ β
  set k := #{r : Fin (Fintype.card m) | lam₀ < hD₀.eigenvalues₀ r}
  have hk_le : k ≤ Fintype.card m := by
    simpa [k] using Finset.card_filter_le (Finset.univ : Finset (Fin (Fintype.card m))) _
  set M₀b := Qᴴ * M₀ * Q
  set Bb := Qᴴ * B * Q
  have hBb_herm : Bb.IsHermitian := isHermitian_conjTranspose_mul_mul Q hB
  have hB_blk_herm := isHermitian_fromBlocks_iff.mp ((fromBlocks_toBlocks Bb).symm ▸ hBb_herm)
  have hB₁₁_herm : Bb.toBlocks₁₁.IsHermitian := hB_blk_herm.1
  have hB₂₂_herm : Bb.toBlocks₂₂.IsHermitian := hB_blk_herm.2.2.2
  have hnM₀b : ‖M₀b‖ ≤ ‖M₀‖ := l2_opNorm_conjTranspose_mul_mul_le hQQ' M₀
  have hnBb : ‖Bb‖ ≤ ‖B‖ := l2_opNorm_conjTranspose_mul_mul_le hQQ' B
  obtain ⟨hnB11, _, hnB22⟩ := l2_opNorm_fromBlocks_sub_le Bb
  obtain ⟨V, hV_mem, hV_err'⟩ := cayley_block_offDiag_decoupling hBb_herm hδ hD₀ hM₀_blk hsep
    hnM₀b hnBb (norm_nonneg _)
  set C₂ : Matrix (Fin 2) (Fin 2) ℂ := (lam₀ : ℂ) • 1 + (θ : ℂ) • Bb.toBlocks₁₁
  set Dθ : Matrix m m ℂ := D₀ + (θ : ℂ) • Bb.toBlocks₂₂
  have hC₂_herm : C₂.IsHermitian :=
    (isHermitian_smul_real isHermitian_one lam₀).add (isHermitian_smul_real hB₁₁_herm θ)
  have hDθ_herm : Dθ.IsHermitian := hD₀.add (isHermitian_smul_real hB₂₂_herm θ)
  have hB₁₁_eq : Bb.toBlocks₁₁ = hermitianTwoByTwo b₁₁ b₂₂ β := by
    have him00 : (Bb.toBlocks₁₁ 0 0).im = 0 := by
      have := congrArg Complex.im (hB₁₁_herm.apply 0 0)
      simp only [Complex.star_def, Complex.conj_im] at this; linarith
    have him11 : (Bb.toBlocks₁₁ 1 1).im = 0 := by
      have := congrArg Complex.im (hB₁₁_herm.apply 1 1)
      simp only [Complex.star_def, Complex.conj_im] at this; linarith
    have h00 : Bb.toBlocks₁₁ 0 0 = (b₁₁ : ℂ) := Complex.ext rfl (by simpa using him00)
    have h11 : Bb.toBlocks₁₁ 1 1 = (b₂₂ : ℂ) := Complex.ext rfl (by simpa using him11)
    have h01 : Bb.toBlocks₁₁ 0 1 = star β := (hB₁₁_herm.apply 0 1).symm
    have h10 : Bb.toBlocks₁₁ 1 0 = β := rfl
    ext a b
    refine Fin.cases ?_ (Fin.cases ?_ fun r ↦ Fin.elim0 r) a <;>
      refine Fin.cases ?_ (Fin.cases ?_ fun r ↦ Fin.elim0 r) b <;>
      simp [hermitianTwoByTwo_apply, h00, h11, h01, h10]
  have hC₂_gap : hC₂_herm.eigenvalues₀ 0 - hC₂_herm.eigenvalues₀ 1 =
      |θ| * Real.sqrt ((b₁₁ - b₂₂) ^ 2 + 4 * ‖β‖ ^ 2) := by
    have hcongr : hC₂_herm.eigenvalues₀ =
        (isHermitian_avoidedCrossingTwoByTwo lam₀ θ b₁₁ b₂₂ β).eigenvalues₀ := by
      congr 1; simp [C₂, hB₁₁_eq]
    rw [hcongr, avoidedCrossingTwoByTwo_gap]
  obtain ⟨hk_hi, hk_lo⟩ := eigenvalues₀_fromBlocks_gap_sep hD₀ hB₁₁_herm hB₂₂_herm hθ_small
    (hnB11.trans hnBb) (hnB22.trans hnBb) hsep
  let Q₁ : Matrix n (Fin 2 ⊕ m) ℂ := Q * V
  have hQ₁' : Q₁ᴴ * Q₁ = 1 := by
    simp only [Q₁, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᴴ Q V, hQQ', Matrix.one_mul]
    exact mem_unitaryGroup_iff'.mp hV_mem
  have hQ₁ : Q₁ * Q₁ᴴ = 1 := by
    simp only [Q₁, conjTranspose_mul]
    rw [Matrix.mul_assoc Q V (Vᴴ * Qᴴ), ← Matrix.mul_assoc V Vᴴ Qᴴ, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff.mp hV_mem, Matrix.one_mul, hQQ]
  let A_eff : Matrix n n ℂ := Q₁ * Matrix.fromBlocks C₂ 0 0 Dθ * Q₁ᴴ
  have hA_eff_herm : A_eff.IsHermitian := by
    have hblk := IsHermitian.fromBlocks hC₂_herm conjTranspose_zero hDθ_herm
    simpa [A_eff, conjTranspose_conjTranspose] using isHermitian_conjTranspose_mul_mul Q₁ᴴ hblk
  have hA_eff_blk : Q₁ᴴ * A_eff * Q₁ = Matrix.fromBlocks C₂ 0 0 Dθ := by
    calc Q₁ᴴ * (Q₁ * Matrix.fromBlocks C₂ 0 0 Dθ * Q₁ᴴ) * Q₁
        = (Q₁ᴴ * Q₁) * Matrix.fromBlocks C₂ 0 0 Dθ * (Q₁ᴴ * Q₁) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.fromBlocks C₂ 0 0 Dθ := by rw [hQ₁', Matrix.one_mul, Matrix.mul_one]
  have hdiff_norm : ‖(M₀ + (θ : ℂ) • B + R) - A_eff‖ ≤
      (2 * (‖M₀‖ * (‖B‖ / δ) ^ 2 + ‖B‖ ^ 2 / δ) + C_R) * θ ^ 2 := by
    have hlin_diff : (M₀ + (θ : ℂ) • B) - A_eff =
        Q₁ * (Vᴴ * (M₀b + (θ : ℂ) • Bb) * V - Matrix.fromBlocks C₂ 0 0 Dθ) * Q₁ᴴ := by
      have hQ₁_conj : Q₁ᴴ * (M₀ + (θ : ℂ) • B) * Q₁ = Vᴴ * (M₀b + (θ : ℂ) • Bb) * V := by
        simp only [Q₁, M₀b, Bb, conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_assoc]
      calc (M₀ + (θ : ℂ) • B) - A_eff
          = (Q₁ * Q₁ᴴ) * (M₀ + (θ : ℂ) • B) * (Q₁ * Q₁ᴴ) -
              Q₁ * Matrix.fromBlocks C₂ 0 0 Dθ * Q₁ᴴ := by
            rw [hQ₁, Matrix.one_mul, Matrix.mul_one]
        _ = Q₁ * (Q₁ᴴ * (M₀ + (θ : ℂ) • B) * Q₁ - Matrix.fromBlocks C₂ 0 0 Dθ) * Q₁ᴴ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = _ := by rw [hQ₁_conj]
    have hQ₁n : ‖Q₁‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hQ₁'
    have hQ₁hn : ‖Q₁ᴴ‖ ≤ 1 := by simpa [l2_opNorm_conjTranspose] using hQ₁n
    have hlin_norm : ‖(M₀ + (θ : ℂ) • B) - A_eff‖ ≤
        2 * (‖M₀‖ * (‖B‖ / δ) ^ 2 + ‖B‖ ^ 2 / δ) * θ ^ 2 := by
      rw [hlin_diff]
      calc ‖Q₁ * _ * Q₁ᴴ‖ ≤ ‖Q₁‖ * ‖_‖ * ‖Q₁ᴴ‖ :=
            (l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ 1 * (2 * (‖M₀‖ * (‖B‖ / δ) ^ 2 + ‖B‖ ^ 2 / δ) * θ ^ 2) * 1 := by gcongr
        _ = 2 * (‖M₀‖ * (‖B‖ / δ) ^ 2 + ‖B‖ ^ 2 / δ) * θ ^ 2 := by ring
    calc ‖(M₀ + (θ : ℂ) • B + R) - A_eff‖
        = ‖((M₀ + (θ : ℂ) • B) - A_eff) + R‖ := by congr 1; abel
      _ ≤ ‖(M₀ + (θ : ℂ) • B) - A_eff‖ + ‖R‖ := norm_add_le _ _
      _ ≤ 2 * (‖M₀‖ * (‖B‖ / δ) ^ 2 + ‖B‖ ^ 2 / δ) * θ ^ 2 + C_R * θ ^ 2 :=
          add_le_add hlin_norm hR
      _ = _ := by ring
  rw [← hC₂_gap]
  exact blockPerturbedTwoByTwo_eigenvalues_gap_bound hQ₁' hQ₁ hA_eff_herm hM hC₂_herm hDθ_herm
    hA_eff_blk hk_le hk_hi hk_lo hi (hi ▸ hj) hdiff_norm

end SubspaceCompressionAndStability

/-! ### Concrete Fin 2 Equal- and Unequal-Diagonal Witnesses -/

section Witnesses

/-- Equal-diagonal `Fin 2` witness `H = [[0, 1], [1, 0]]`: the family `lam₀ • 1 + θ • H` has
exact gap `2 * |θ|`, and for `θ ≠ 0` the aligned eigenbasis has vanishing `⟪v₋, H v₊⟫_ℂ`. -/
theorem avoidedCrossing_equalDiag_witness_finTwo (lam₀ θ : ℝ) :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
    let M : Matrix (Fin 2) (Fin 2) ℂ := (lam₀ : ℂ) • 1 + (θ : ℂ) • H
    ∃ (hM : M.IsHermitian),
      hM.eigenvalues₀ 0 - hM.eigenvalues₀ 1 = 2 * |θ| ∧
        ⟪avoidedCrossingEigvecNeg (1 : ℂ), H.toEuclideanLin (avoidedCrossingEigvecPos 1)⟫_ℂ =
          0 := by
  have hH_eq : Matrix.of ![![(0 : ℂ), 1], ![1, 0]] = hermitianTwoByTwo 0 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨by rw [hH_eq]; exact isHermitian_avoidedCrossingTwoByTwo lam₀ θ 0 0 1, ?_, ?_⟩
  · have hcongr : (by rw [hH_eq]; exact isHermitian_avoidedCrossingTwoByTwo lam₀ θ 0 0 1 :
        ((lam₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (θ : ℂ) • Matrix.of ![![0, 1], ![1, 0]]).IsHermitian).eigenvalues₀ =
        (isHermitian_avoidedCrossingTwoByTwo lam₀ θ 0 0 1).eigenvalues₀ := by
      congr 1; rw [hH_eq]
    rw [hcongr, avoidedCrossingTwoByTwo_gap_of_diag_eq lam₀ θ rfl 1]
    simp
  · rw [hH_eq]
    exact inner_avoidedCrossingEigvec_breaking_eq_zero 0 one_ne_zero

/-- Unequal-diagonal `Fin 2` witness `H = [[1, 1], [1, -1]]`: the family `lam₀ • 1 + θ • H` has
exact gap `2 * √2 * |θ|`, strictly larger than `2 * |θ|` for every `θ ≠ 0`. -/
theorem avoidedCrossing_unequalDiag_witness_finTwo (lam₀ θ : ℝ) :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, -1]]
    let M : Matrix (Fin 2) (Fin 2) ℂ := (lam₀ : ℂ) • 1 + (θ : ℂ) • H
    ∃ (hM : M.IsHermitian),
      hM.eigenvalues₀ 0 - hM.eigenvalues₀ 1 = 2 * Real.sqrt 2 * |θ| ∧
        (θ ≠ 0 → hM.eigenvalues₀ 0 - hM.eigenvalues₀ 1 ≠ 2 * |θ|) := by
  have hH_eq : Matrix.of ![![(1 : ℂ), 1], ![1, -1]] = hermitianTwoByTwo 1 (-1) 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hgap : (isHermitian_avoidedCrossingTwoByTwo lam₀ θ 1 (-1) 1).eigenvalues₀ 0 -
      (isHermitian_avoidedCrossingTwoByTwo lam₀ θ 1 (-1) 1).eigenvalues₀ 1 =
      2 * Real.sqrt 2 * |θ| := by
    rw [avoidedCrossingTwoByTwo_gap]
    have hsq : (1 - (-1 : ℝ)) ^ 2 + 4 * ‖(1 : ℂ)‖ ^ 2 = 2 ^ 2 * 2 := by norm_num
    rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  refine ⟨by rw [hH_eq]; exact isHermitian_avoidedCrossingTwoByTwo lam₀ θ 1 (-1) 1, ?_, ?_⟩
  · have hcongr : (by rw [hH_eq]; exact isHermitian_avoidedCrossingTwoByTwo lam₀ θ 1 (-1) 1 :
        ((lam₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (θ : ℂ) • Matrix.of ![![1, 1], ![1, -1]]).IsHermitian).eigenvalues₀ =
        (isHermitian_avoidedCrossingTwoByTwo lam₀ θ 1 (-1) 1).eigenvalues₀ := by
      congr 1; rw [hH_eq]
    rw [hcongr]
    exact hgap
  · intro hθ heq
    have hcongr : (by rw [hH_eq]; exact isHermitian_avoidedCrossingTwoByTwo lam₀ θ 1 (-1) 1 :
        ((lam₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (θ : ℂ) • Matrix.of ![![1, 1], ![1, -1]]).IsHermitian).eigenvalues₀ =
        (isHermitian_avoidedCrossingTwoByTwo lam₀ θ 1 (-1) 1).eigenvalues₀ := by
      congr 1; rw [hH_eq]
    rw [hcongr, hgap] at heq
    have htabs : 0 < |θ| := abs_pos.mpr hθ
    have hsqrt2 : Real.sqrt 2 = 1 := by nlinarith
    have : (2 : ℝ) = 1 := by nlinarith [Real.sq_sqrt zero_le_two, hsqrt2]
    norm_num at this

end Witnesses

end PaperLib.Matrix

end
