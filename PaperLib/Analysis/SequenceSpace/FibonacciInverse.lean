/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.FibonacciMatrix

/-!
# Closed-Form Triangular Inverse and Shifted-Row Kernel of the Fibonacci Difference Matrix

This module constructs the explicit lower-triangular inverse
`PaperLib.SequenceSpace.fibDiffInvMatrix` ($\widehat{F}^{-1}$) of `SequenceSpace.fibDiffMatrix`
($\widehat{F}$) over any division ring `𝕜`, given by
\[
  (\widehat{F}^{-1})_{n,k} =
  \begin{cases}
    f_{n + 1}^2 / (f_k f_{k + 1}) & \text{if } k \le n, \\
    0 & \text{if } k > n.
  \end{cases}
\]
Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), when `CharZero 𝕜` we
prove two-sided transform inversion $\widehat{F}(\widehat{F}^{-1} y) = y$ and
$\widehat{F}^{-1}(\widehat{F} x) = x$, identify `fibDiffInvMatrix 𝕜` with Wilansky's recursive
inverse `triMatrixInv (fibDiffMatrix 𝕜)`, bundle `fibDiffTransformLinearEquiv` over any Hausdorff
topological field of characteristic zero, and characterize the shifted-row kernel
$x_k = f_{k + 1}^2 c$ annihilated on all rows $n + 1$.

## Main definitions

* `PaperLib.SequenceSpace.fibDiffInvMatrix`: explicit closed-form triangular inverse
  $\widehat{F}^{-1}$.
* `PaperLib.SequenceSpace.fibDiffTransformLinearEquiv`: bundled linear automorphism
  `(ℕ → 𝕜) ≃ₗ[𝕜] (ℕ → 𝕜)` induced by `fibDiffMatrix 𝕜` and `fibDiffInvMatrix 𝕜`.

## Main results

* `PaperLib.SequenceSpace.fibDiffInvMatrix_diag`,
  `PaperLib.SequenceSpace.isLowerTriangularMatrix_fibDiffInvMatrix`,
  `PaperLib.SequenceSpace.isTriangleMatrix_fibDiffInvMatrix`,
  `PaperLib.SequenceSpace.matrixTransform_fibDiffInvMatrix_apply`: entrywise and triangular
  properties.
* `PaperLib.SequenceSpace.fibDiffTransform_fibDiffInvTransform`,
  `PaperLib.SequenceSpace.fibDiffInvTransform_fibDiffTransform`,
  `PaperLib.SequenceSpace.fibDiffInvMatrix_eq_triMatrixInv`: two-sided inversion and Wilansky
  uniqueness.
* `PaperLib.SequenceSpace.fibDiffShiftKernel`, `PaperLib.SequenceSpace.fibDiffShiftKernel_zero`,
  `PaperLib.SequenceSpace.eq_fibDiffShiftKernel_of_matrixTransform_succ_eq_zero`,
  `PaperLib.SequenceSpace.fibDiffShiftKernel_eq_smul_unitSeq`,
  `PaperLib.SequenceSpace.memFinSeq_fibDiffShiftKernel`,
  `PaperLib.SequenceSpace.not_memLInftySeq_fibDiffShiftKernel`: shifted-row kernel
  characterization and unboundedness.

## References

* E. E. Kara and M. İlkhan, *Some properties of generalized Fibonacci sequence spaces*,
  Linear Multilinear Algebra 64 (2016), doi:10.1080/03081087.2016.1145626.
* S. Demiriz and E. E. Kara, *Some new paranormed difference sequence spaces derived by Fibonacci
  numbers*, Miskolc Math. Notes 16 (2015), doi:10.18514/mmn.2015.1227.
* A. Wilansky, *Summability through Functional Analysis*, North-Holland / Elsevier, 1984,
  doi:10.1016/s0304-0208(08)x7133-6.
* J. Banaś and M. Mursaleen, *Sequence Spaces and Measures of Noncompactness with Applications to
  Differential and Integral Equations*, Springer India, 2014, doi:10.1007/978-81-322-1886-9.
-/

public section

namespace PaperLib.SequenceSpace

open Filter Topology
open _root_.SequenceSpace

/-! ### Explicit triangular inverse and two-sided inversion -/

section FibDiffInverse

/-- Explicit closed-form triangular inverse `F̂⁻¹` of `fibDiffMatrix 𝕜`, given by
`(F̂⁻¹)_{n,k} = f_{n + 1}^2 / (f_k f_{k + 1})` for `k ≤ n` and `0` for `k > n`. -/
@[expose]
def fibDiffInvMatrix (𝕜 : Type*) [DivisionRing 𝕜] (n k : ℕ) : 𝕜 :=
  if k ≤ n then ((fibOne (n + 1) : 𝕜) ^ 2) / ((fibOne k : 𝕜) * (fibOne (k + 1) : 𝕜)) else 0

/-- Definitional unfolding of `PaperLib.SequenceSpace.fibDiffInvMatrix`. -/
theorem fibDiffInvMatrix_def (𝕜 : Type*) [DivisionRing 𝕜] (n k : ℕ) :
    fibDiffInvMatrix 𝕜 n k =
      if k ≤ n then ((fibOne (n + 1) : 𝕜) ^ 2) / ((fibOne k : 𝕜) * (fibOne (k + 1) : 𝕜))
      else 0 := rfl

/-- Evaluation of `PaperLib.SequenceSpace.fibDiffInvMatrix` on and below the diagonal (`k ≤ n`). -/
@[simp]
theorem fibDiffInvMatrix_of_le (𝕜 : Type*) [DivisionRing 𝕜] {n k : ℕ} (h : k ≤ n) :
    fibDiffInvMatrix 𝕜 n k =
      ((fibOne (n + 1) : 𝕜) ^ 2) / ((fibOne k : 𝕜) * (fibOne (k + 1) : 𝕜)) := by
  rw [fibDiffInvMatrix_def, ite_eq_left h]

/-- Evaluation of `PaperLib.SequenceSpace.fibDiffInvMatrix` strictly above the diagonal (`n < k`).
-/
@[simp]
theorem fibDiffInvMatrix_of_lt (𝕜 : Type*) [DivisionRing 𝕜] {n k : ℕ} (h : n < k) :
    fibDiffInvMatrix 𝕜 n k = 0 := by
  rw [fibDiffInvMatrix_def, ite_eq_right (not_le.2 h)]

/-- Diagonal entry of `fibDiffInvMatrix`: `(F̂⁻¹)_{n,n} = f_{n + 1} / f_n`. -/
theorem fibDiffInvMatrix_diag (𝕜 : Type*) [DivisionRing 𝕜] (n : ℕ) :
    fibDiffInvMatrix 𝕜 n n = (fibOne (n + 1) : 𝕜) / (fibOne n : 𝕜) := by
  rw [fibDiffInvMatrix_of_le 𝕜 le_rfl]
  by_cases h : (fibOne (n + 1) : 𝕜) = 0
  · simp [h]
  · rw [sq, mul_div_mul_right _ _ h]

/-- `fibDiffInvMatrix 𝕜` is lower-triangular. -/
theorem isLowerTriangularMatrix_fibDiffInvMatrix (𝕜 : Type*) [DivisionRing 𝕜] :
    IsLowerTriangularMatrix (fibDiffInvMatrix 𝕜) := by
  rw [isLowerTriangularMatrix_def]
  intro n k hnk
  exact fibDiffInvMatrix_of_lt 𝕜 hnk

/-- `fibDiffInvMatrix 𝕜` is a triangle matrix over any characteristic-zero division ring `𝕜`. -/
theorem isTriangleMatrix_fibDiffInvMatrix (𝕜 : Type*) [DivisionRing 𝕜] [CharZero 𝕜] :
    IsTriangleMatrix (fibDiffInvMatrix 𝕜) := by
  rw [isTriangleMatrix_def]
  refine ⟨isLowerTriangularMatrix_fibDiffInvMatrix 𝕜, fun n ↦ ?_⟩
  rw [fibDiffInvMatrix_diag]
  exact div_ne_zero (fibOne_cast_ne_zero (n + 1)) (fibOne_cast_ne_zero n)

/-- Coordinate evaluation of the inverse Fibonacci difference transform:
`(F̂⁻¹ y)_n = ∑ k ≤ n, (f_{n + 1}^2 / (f_k f_{k + 1})) y_k`. -/
theorem matrixTransform_fibDiffInvMatrix_apply {𝕜 : Type*} [DivisionRing 𝕜]
    [TopologicalSpace 𝕜] [T2Space 𝕜] (y : ℕ → 𝕜) (n : ℕ) :
    matrixTransform (fibDiffInvMatrix 𝕜) y n =
      ∑ k ∈ Finset.range (n + 1),
        (((fibOne (n + 1) : 𝕜) ^ 2) / ((fibOne k : 𝕜) * (fibOne (k + 1) : 𝕜))) * y k := by
  rw [(isLowerTriangularMatrix_fibDiffInvMatrix 𝕜).matrixTransform_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [fibDiffInvMatrix_of_le 𝕜 (Nat.le_of_lt_succ (Finset.mem_range.1 hk))]

private lemma fibDiffInvTransform_succ_rel {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [T2Space 𝕜] (y : ℕ → 𝕜) (n : ℕ) :
    matrixTransform (fibDiffInvMatrix 𝕜) y (n + 1) =
      ((fibOne (n + 2) : 𝕜) ^ 2 / (fibOne (n + 1) : 𝕜) ^ 2) *
          matrixTransform (fibDiffInvMatrix 𝕜) y n +
        ((fibOne (n + 2) : 𝕜) / fibOne (n + 1)) * y (n + 1) := by
  rw [matrixTransform_fibDiffInvMatrix_apply, Finset.sum_range_succ,
    matrixTransform_fibDiffInvMatrix_apply, Finset.mul_sum]
  have hpow : ((fibOne (n + 1) : 𝕜) ^ 2) ≠ 0 := pow_ne_zero 2 (fibOne_cast_ne_zero (n + 1))
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, div_mul_div_cancel₀ hpow]
  · rw [← fibDiffInvMatrix_of_le 𝕜 le_rfl, fibDiffInvMatrix_diag]

/-- Right-inverse identity `F̂ (F̂⁻¹ y) = y` for every sequence `y : ℕ → 𝕜`. -/
theorem fibDiffTransform_fibDiffInvTransform {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [T2Space 𝕜] (y : ℕ → 𝕜) :
    matrixTransform (fibDiffMatrix 𝕜) (matrixTransform (fibDiffInvMatrix 𝕜) y) = y := by
  ext n
  cases n with
  | zero =>
    rw [fibDiffTransform_zero, matrixTransform_fibDiffInvMatrix_apply]
    simp
  | succ n =>
    rw [fibDiffTransform_succ, fibDiffInvTransform_succ_rel, mul_add, ← mul_assoc,
      ← mul_assoc ((fibOne (n + 1) : 𝕜) / fibOne (n + 2))]
    have ha : (fibOne (n + 1) : 𝕜) ≠ 0 := fibOne_cast_ne_zero (n + 1)
    have hb : (fibOne (n + 2) : 𝕜) ≠ 0 := fibOne_cast_ne_zero (n + 2)
    have hcoeff1 : ((fibOne (n + 1) : 𝕜) / fibOne (n + 2)) *
        ((fibOne (n + 2) : 𝕜) ^ 2 / (fibOne (n + 1) : 𝕜) ^ 2) =
          (fibOne (n + 2) : 𝕜) / fibOne (n + 1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sq, sq, mul_inv_rev]
      calc
        ((fibOne (n + 1) : 𝕜) * (fibOne (n + 2) : 𝕜)⁻¹) *
            (((fibOne (n + 2) : 𝕜) * (fibOne (n + 2) : 𝕜)) *
              ((fibOne (n + 1) : 𝕜)⁻¹ * (fibOne (n + 1) : 𝕜)⁻¹))
            = ((fibOne (n + 1) : 𝕜) * ((fibOne (n + 2) : 𝕜)⁻¹ * (fibOne (n + 2) : 𝕜))) *
                ((fibOne (n + 2) : 𝕜) * (fibOne (n + 1) : 𝕜)⁻¹) * (fibOne (n + 1) : 𝕜)⁻¹ := by
              simp only [mul_assoc]
        _ = ((fibOne (n + 1) : 𝕜) * (fibOne (n + 2) : 𝕜)) *
              (fibOne (n + 1) : 𝕜)⁻¹ * (fibOne (n + 1) : 𝕜)⁻¹ := by
              rw [inv_mul_cancel₀ hb, mul_one]
              simp only [mul_assoc]
        _ = (fibOne (n + 2) : 𝕜) * ((fibOne (n + 1) : 𝕜) * (fibOne (n + 1) : 𝕜)⁻¹) *
              (fibOne (n + 1) : 𝕜)⁻¹ := by
              rw [← Nat.cast_mul, Nat.mul_comm (fibOne (n + 1)) (fibOne (n + 2)), Nat.cast_mul]
              simp only [mul_assoc]
        _ = (fibOne (n + 2) : 𝕜) * (fibOne (n + 1) : 𝕜)⁻¹ := by
              rw [mul_inv_cancel₀ ha, mul_one]
    have hcoeff2 : ((fibOne (n + 1) : 𝕜) / fibOne (n + 2)) *
        ((fibOne (n + 2) : 𝕜) / fibOne (n + 1)) = 1 := by
      rw [div_mul_div_cancel₀ hb, div_self ha]
    rw [hcoeff1, hcoeff2, one_mul, add_sub_cancel_left]

private lemma sum_inv_fibOne_mul_fibDiffTransform {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [T2Space 𝕜] (x : ℕ → 𝕜) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((fibOne k : 𝕜) * (fibOne (k + 1) : 𝕜))⁻¹ * matrixTransform (fibDiffMatrix 𝕜) x k =
      ((fibOne (n + 1) : 𝕜) ^ 2)⁻¹ * x n := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, fibDiffTransform_zero]
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, fibDiffTransform_succ, mul_sub, ← mul_assoc, ← mul_assoc]
    have ha : (fibOne (n + 1) : 𝕜) ≠ 0 := fibOne_cast_ne_zero (n + 1)
    have hb : (fibOne (n + 2) : 𝕜) ≠ 0 := fibOne_cast_ne_zero (n + 2)
    have h1 : ((fibOne (n + 1) : 𝕜) * (fibOne (n + 2) : 𝕜))⁻¹ *
        ((fibOne (n + 1) : 𝕜) / fibOne (n + 2)) = ((fibOne (n + 2) : 𝕜) ^ 2)⁻¹ := by
      rw [mul_inv_rev, div_eq_mul_inv, sq, mul_inv_rev]
      calc
        ((fibOne (n + 2) : 𝕜)⁻¹ * (fibOne (n + 1) : 𝕜)⁻¹) *
            ((fibOne (n + 1) : 𝕜) * (fibOne (n + 2) : 𝕜)⁻¹)
            = (fibOne (n + 2) : 𝕜)⁻¹ * ((fibOne (n + 1) : 𝕜)⁻¹ * (fibOne (n + 1) : 𝕜)) *
                (fibOne (n + 2) : 𝕜)⁻¹ := by
              simp only [mul_assoc]
        _ = (fibOne (n + 2) : 𝕜)⁻¹ * (fibOne (n + 2) : 𝕜)⁻¹ := by
              rw [inv_mul_cancel₀ ha, mul_one]
    have h2 : ((fibOne (n + 1) : 𝕜) * (fibOne (n + 2) : 𝕜))⁻¹ *
        ((fibOne (n + 2) : 𝕜) / fibOne (n + 1)) = ((fibOne (n + 1) : 𝕜) ^ 2)⁻¹ := by
      rw [← Nat.cast_mul, Nat.mul_comm (fibOne (n + 1)) (fibOne (n + 2)), Nat.cast_mul,
        mul_inv_rev, div_eq_mul_inv, sq, mul_inv_rev]
      calc
        ((fibOne (n + 1) : 𝕜)⁻¹ * (fibOne (n + 2) : 𝕜)⁻¹) *
            ((fibOne (n + 2) : 𝕜) * (fibOne (n + 1) : 𝕜)⁻¹)
            = (fibOne (n + 1) : 𝕜)⁻¹ * ((fibOne (n + 2) : 𝕜)⁻¹ * (fibOne (n + 2) : 𝕜)) *
                (fibOne (n + 1) : 𝕜)⁻¹ := by
              simp only [mul_assoc]
        _ = (fibOne (n + 1) : 𝕜)⁻¹ * (fibOne (n + 1) : 𝕜)⁻¹ := by
              rw [inv_mul_cancel₀ hb, mul_one]
    rw [h1, h2, add_sub_cancel]

/-- Left-inverse identity `F̂⁻¹ (F̂ x) = x` for every sequence `x : ℕ → 𝕜`. -/
theorem fibDiffInvTransform_fibDiffTransform {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [T2Space 𝕜] (x : ℕ → 𝕜) :
    matrixTransform (fibDiffInvMatrix 𝕜) (matrixTransform (fibDiffMatrix 𝕜) x) = x := by
  ext n
  rw [matrixTransform_fibDiffInvMatrix_apply]
  have hfac : ∑ k ∈ Finset.range (n + 1),
      (((fibOne (n + 1) : 𝕜) ^ 2) / ((fibOne k : 𝕜) * (fibOne (k + 1) : 𝕜))) *
        matrixTransform (fibDiffMatrix 𝕜) x k =
      ((fibOne (n + 1) : 𝕜) ^ 2) * ∑ k ∈ Finset.range (n + 1),
        ((fibOne k : 𝕜) * (fibOne (k + 1) : 𝕜))⁻¹ *
          matrixTransform (fibDiffMatrix 𝕜) x k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_eq_mul_inv, mul_assoc]
  rw [hfac, sum_inv_fibOne_mul_fibDiffTransform, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 (fibOne_cast_ne_zero (n + 1))), one_mul]

/-- `fibDiffInvMatrix 𝕜` coincides with Wilansky's recursive triangular inverse
`triMatrixInv (fibDiffMatrix 𝕜)`. -/
theorem fibDiffInvMatrix_eq_triMatrixInv (𝕜 : Type*) [DivisionRing 𝕜] [CharZero 𝕜] :
    fibDiffInvMatrix 𝕜 = triMatrixInv (fibDiffMatrix 𝕜) := by
  let top : TopologicalSpace 𝕜 := ⊥
  have disc : DiscreteTopology 𝕜 := ⟨rfl⟩
  exact (isTriangleMatrix_fibDiffMatrix 𝕜).eq_triMatrixInv_of_matrixTransform_right
    fibDiffTransform_fibDiffInvTransform

/-- The Fibonacci difference transform as a bundled linear equivalence `(ℕ → 𝕜) ≃ₗ[𝕜] (ℕ → 𝕜)`
over any Hausdorff topological field `𝕜` of characteristic zero. -/
@[expose]
noncomputable def fibDiffTransformLinearEquiv (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [T2Space 𝕜] :
    (ℕ → 𝕜) ≃ₗ[𝕜] (ℕ → 𝕜) where
  toFun := matrixTransform (fibDiffMatrix 𝕜)
  invFun := matrixTransform (fibDiffInvMatrix 𝕜)
  map_add' := fibDiffTransform_add
  map_smul' := fibDiffTransform_smul
  left_inv := fibDiffInvTransform_fibDiffTransform
  right_inv := fibDiffTransform_fibDiffInvTransform

/-- Forward evaluation of `PaperLib.SequenceSpace.fibDiffTransformLinearEquiv`. -/
@[simp]
theorem fibDiffTransformLinearEquiv_apply (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [T2Space 𝕜] (x : ℕ → 𝕜) :
    fibDiffTransformLinearEquiv 𝕜 x = matrixTransform (fibDiffMatrix 𝕜) x := rfl

/-- Inverse evaluation of `PaperLib.SequenceSpace.fibDiffTransformLinearEquiv`. -/
@[simp]
theorem fibDiffTransformLinearEquiv_symm_apply (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [T2Space 𝕜] (y : ℕ → 𝕜) :
    (fibDiffTransformLinearEquiv 𝕜).symm y = matrixTransform (fibDiffInvMatrix 𝕜) y := rfl

/-! ### Shifted-row kernel characterization and unboundedness -/

/-- **Shifted-row kernel**: every scalar multiple `x k = (fibOne (k + 1) : 𝕜) ^ 2 * c` is
annihilated on all rows `n + 1` (`n : ℕ`) by `fibDiffMatrix 𝕜`. -/
theorem fibDiffShiftKernel {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [T2Space 𝕜] (c : 𝕜) (n : ℕ) :
    matrixTransform (fibDiffMatrix 𝕜) (fun k ↦ (fibOne (k + 1) : 𝕜) ^ 2 * c) (n + 1) = 0 := by
  rw [fibDiffTransform_succ]
  have ha : (fibOne (n + 1) : 𝕜) ≠ 0 := fibOne_cast_ne_zero (n + 1)
  have hb : (fibOne (n + 2) : 𝕜) ≠ 0 := fibOne_cast_ne_zero (n + 2)
  have ht1 : ((fibOne (n + 1) : 𝕜) / fibOne (n + 2)) * ((fibOne (n + 2) : 𝕜) ^ 2 * c) =
      ((fibOne (n + 1) : 𝕜) * (fibOne (n + 2) : 𝕜)) * c := by
    rw [← mul_assoc, div_eq_mul_inv, sq, ← mul_assoc, mul_assoc (fibOne (n + 1) : 𝕜),
      inv_mul_cancel₀ hb, mul_one]
  have ht2 : ((fibOne (n + 2) : 𝕜) / fibOne (n + 1)) * ((fibOne (n + 1) : 𝕜) ^ 2 * c) =
      ((fibOne (n + 1) : 𝕜) * (fibOne (n + 2) : 𝕜)) * c := by
    rw [← mul_assoc, div_eq_mul_inv, sq, ← mul_assoc, mul_assoc (fibOne (n + 2) : 𝕜),
      inv_mul_cancel₀ ha, mul_one, ← Nat.cast_mul, Nat.mul_comm (fibOne (n + 2)) (fibOne (n + 1)),
      Nat.cast_mul]
  rw [ht1, ht2, sub_self]

/-- Zeroth entry of the Fibonacci difference transform on the shifted-row kernel:
`F̂ (k ↦ f_{k + 1}^2 c) 0 = c`. -/
theorem fibDiffShiftKernel_zero {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [T2Space 𝕜] (c : 𝕜) :
    matrixTransform (fibDiffMatrix 𝕜) (fun k ↦ (fibOne (k + 1) : 𝕜) ^ 2 * c) 0 = c := by
  rw [fibDiffTransform_zero]
  simp

/-- Uniqueness of the shifted-row kernel: any sequence `x` annihilated by `fibDiffMatrix 𝕜` on all
rows `n + 1` equals `k ↦ (fibOne (k + 1) : 𝕜) ^ 2 * x 0`. -/
theorem eq_fibDiffShiftKernel_of_matrixTransform_succ_eq_zero {𝕜 : Type*} [DivisionRing 𝕜]
    [CharZero 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜] {x : ℕ → 𝕜}
    (hx : ∀ n, matrixTransform (fibDiffMatrix 𝕜) x (n + 1) = 0) (k : ℕ) :
    x k = (fibOne (k + 1) : 𝕜) ^ 2 * x 0 := by
  have hinv := congrFun (fibDiffInvTransform_fibDiffTransform x) k
  rw [matrixTransform_fibDiffInvMatrix_apply, Finset.sum_eq_single 0] at hinv
  · rw [fibDiffTransform_zero] at hinv
    simp only [zero_add, fibOne_zero, fibOne_one, Nat.cast_one, mul_one, div_one] at hinv
    exact hinv.symm
  · intro j _ hj0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [hx m, mul_zero]
  · intro h0
    exact (h0 (Finset.mem_range.2 (Nat.succ_pos k))).elim

/-- The Fibonacci difference transform of the shifted-row kernel sequence
`k ↦ (fibOne (k + 1) : 𝕜) ^ 2 * c` equals `c • unitSeq 0`. -/
theorem fibDiffShiftKernel_eq_smul_unitSeq {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [T2Space 𝕜] (c : 𝕜) :
    matrixTransform (fibDiffMatrix 𝕜) (fun k ↦ (fibOne (k + 1) : 𝕜) ^ 2 * c) =
      c • (unitSeq 0 : ℕ → 𝕜) := by
  ext k
  cases k with
  | zero =>
    rw [fibDiffShiftKernel_zero]
    simp
  | succ n =>
    rw [fibDiffShiftKernel]
    simp

/-- The Fibonacci difference transform of `k ↦ (fibOne (k + 1) : 𝕜) ^ 2 * c` lies in the finite
sequence space `φ`. -/
theorem memFinSeq_fibDiffShiftKernel {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [T2Space 𝕜] (c : 𝕜) :
    MemFinSeq (matrixTransform (fibDiffMatrix 𝕜) (fun k ↦ (fibOne (k + 1) : 𝕜) ^ 2 * c)) := by
  rw [fibDiffShiftKernel_eq_smul_unitSeq, memFinSeq_def]
  refine (Set.finite_singleton 0).subset fun k hk ↦ ?_
  by_contra hk0
  apply hk
  simp [unitSeq_ne hk0]

/-- Over `[RCLike 𝕜]`, every nonzero multiple `k ↦ (fibOne (k + 1) : 𝕜) ^ 2 * c` (`c ≠ 0`) of the
shifted-row kernel is unbounded (`∉ ℓ_∞`). -/
theorem not_memLInftySeq_fibDiffShiftKernel {𝕜 : Type*} [RCLike 𝕜] {c : 𝕜} (hc : c ≠ 0) :
    ¬ MemLInftySeq (fun k ↦ (fibOne (k + 1) : 𝕜) ^ 2 * c) := by
  rw [memLInftySeq_def]
  rintro ⟨M, hM⟩
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ‖c‖)
  have hle : ‖(fibOne (N + 1) : 𝕜) ^ 2 * c‖ ≤ M := hM ⟨N, rfl⟩
  rw [norm_mul, norm_pow, RCLike.norm_natCast] at hle
  have h1 : (N + 1 : ℝ) ≤ fibOne (N + 1) := by exact_mod_cast succ_le_fibOne_succ N
  have h2 : (N : ℝ) < (fibOne (N + 1) : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have h3 : M / ‖c‖ * ‖c‖ < (fibOne (N + 1) : ℝ) ^ 2 * ‖c‖ :=
    mul_lt_mul_of_pos_right (hN.trans h2) hcpos
  rw [div_mul_cancel₀ M hcpos.ne'] at h3
  linarith

end FibDiffInverse

/-! ### Benchmark witnesses -/

section Witnesses

/-- Positive benchmark witness: exact entries of `fibDiffMatrix ℚ` and `fibDiffInvMatrix ℚ` on the
leading `3 × 3` block (`0 ≤ n, k ≤ 2`), triangular product identity `(F̂ F̂⁻¹)_{n,k} = δ_{n,k}` on
`0 ≤ n, k ≤ 2`, and the action of `fibDiffTransformLinearEquiv ℚ` on `(1, 1, 2, 3, …)`. -/
private theorem fibDiffMatrix_fin_three_witness :
    fibDiffMatrix ℚ 0 0 = 1 ∧
      fibDiffMatrix ℚ 1 0 = -2 ∧
      fibDiffMatrix ℚ 1 1 = 1 / 2 ∧
      fibDiffMatrix ℚ 2 0 = 0 ∧
      fibDiffMatrix ℚ 2 1 = -(3 / 2) ∧
      fibDiffMatrix ℚ 2 2 = 2 / 3 ∧
      fibDiffInvMatrix ℚ 0 0 = 1 ∧
      fibDiffInvMatrix ℚ 1 0 = 4 ∧
      fibDiffInvMatrix ℚ 1 1 = 2 ∧
      fibDiffInvMatrix ℚ 2 0 = 9 ∧
      fibDiffInvMatrix ℚ 2 1 = 9 / 2 ∧
      fibDiffInvMatrix ℚ 2 2 = 3 / 2 ∧
      (∀ n < 3, ∀ k < 3, triMatrixMul (fibDiffMatrix ℚ) (fibDiffInvMatrix ℚ) n k =
        idMatrix n k) ∧
      fibDiffTransformLinearEquiv ℚ (fun k ↦ (fibOne k : ℚ)) 0 = 1 ∧
      fibDiffTransformLinearEquiv ℚ (fun k ↦ (fibOne k : ℚ)) 1 = -3 / 2 ∧
      fibDiffTransformLinearEquiv ℚ (fun k ↦ (fibOne k : ℚ)) 2 = -1 / 6 := by
  have hf0 : fibOne 0 = 1 := rfl
  have hf1 : fibOne 1 = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hf0, hf1]
  · simp [hf1]
  · simp [hf1]
  · simp
  · simp
  · simp
  · simp [hf0, hf1]
  · simp [hf0, hf1]; norm_num
  · simp [hf1]; norm_num
  · simp [hf0, hf1]; norm_num
  · simp [hf1]; norm_num
  · simp; norm_num
  · intro n hn k hk
    rw [triMatrixMul_apply, idMatrix_apply]
    interval_cases n <;> interval_cases k <;>
      simp [Finset.sum_range_succ, fibDiffMatrix_def, fibDiffInvMatrix_def,
        hf0, hf1] <;> norm_num
  · rw [fibDiffTransformLinearEquiv_apply, fibDiffTransform_zero]
    simp [hf0]
  · rw [fibDiffTransformLinearEquiv_apply, fibDiffTransform_succ]
    simp [hf0, hf1]
    norm_num
  · rw [fibDiffTransformLinearEquiv_apply, fibDiffTransform_succ]
    simp [hf1]
    norm_num

/-- Negative benchmark witness: the sequence `x k = (fibOne (k + 1) : ℝ) ^ 2` lies in the kernel
of all shifted rows `n + 1` of `fibDiffMatrix ℝ` (and satisfies `F̂ x ∈ φ`, finitely supported at
index `0`), yet `matrixTransform (fibDiffMatrix ℝ) x 0 = 1 ≠ 0` and `x ∉ ℓ_∞`. -/
private theorem fibDiffTransform_shiftKernel_witness :
    let x : ℕ → ℝ := fun k ↦ (fibOne (k + 1) : ℝ) ^ 2
    (∀ n, matrixTransform (fibDiffMatrix ℝ) x (n + 1) = 0) ∧
      matrixTransform (fibDiffMatrix ℝ) x 0 = 1 ∧
      matrixTransform (fibDiffMatrix ℝ) x ≠ 0 ∧
      MemFinSeq (matrixTransform (fibDiffMatrix ℝ) x) ∧
      ¬ MemLInftySeq x := by
  intro x
  have hx : x = fun k ↦ (fibOne (k + 1) : ℝ) ^ 2 * (1 : ℝ) := by
    ext k; simp [x]
  refine ⟨fun n ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hx] using fibDiffShiftKernel (1 : ℝ) n
  · simpa only [hx] using fibDiffShiftKernel_zero (1 : ℝ)
  · intro hzero
    have h0 : matrixTransform (fibDiffMatrix ℝ) x 0 = 0 := congrFun hzero 0
    have h1 : matrixTransform (fibDiffMatrix ℝ) x 0 = 1 := by
      simpa only [hx] using fibDiffShiftKernel_zero (1 : ℝ)
    linarith
  · simpa only [hx] using memFinSeq_fibDiffShiftKernel (1 : ℝ)
  · simpa only [hx] using not_memLInftySeq_fibDiffShiftKernel (one_ne_zero (α := ℝ))

end Witnesses

end PaperLib.SequenceSpace
