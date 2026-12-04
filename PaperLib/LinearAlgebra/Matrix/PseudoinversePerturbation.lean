/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import PaperLib.LinearAlgebra.Matrix.MoorePenrose
import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
import PaperLib.NumericalAnalysis.PseudoinverseConditioning

/-!
# Wedin's Pseudoinverse Perturbation Theory and Truncated SVD Bounds

This module develops Wedin's perturbation theory for the Moore–Penrose pseudoinverse of matrices
inside `namespace PaperLib.Matrix`. All results are proved unconditionally under standard Lean
axioms:

1. **Wedin's algebraic pseudoinverse identity**: over any `*`-ring `R`, two matrices `A, B` with
   Moore–Penrose inverses `G_A, G_B` satisfy
   `G_A - G_B = -G_A * (A - B) * G_B + G_A * G_Aᴴ * (A - B)ᴴ * (1 - B * G_B) +`
   `(1 - G_A * A) * (A - B)ᴴ * G_Bᴴ * G_B`
   (`PaperLib.Matrix.IsMoorePenroseInverse.sub_eq`), specializing over star-ordered fields to
   `PaperLib.Matrix.pinv_sub_pinv`.
2. **Hermitian idempotent spectral norms**: every real Hermitian idempotent `P` satisfies
   `spectralNorm P ≤ 1` (`PaperLib.Matrix.IsHermitian.spectralNorm_idempotent_le_one`) and
   `spectralNorm (1 - P) ≤ 1`
   (`PaperLib.Matrix.IsHermitian.spectralNorm_one_sub_idempotent_le_one`), yielding unit spectral
   norm bounds on the Penrose projectors `A * A.pinv`, `1 - A * A.pinv`, `A.pinv * A`, and
   `1 - A.pinv * A`.
3. **Wedin's norm bounds and truncated SVD stability**: for all `A, B : Matrix m n ℝ` without any
   rank hypothesis,
   `spectralNorm (A.pinv - B.pinv) ≤ spectralNorm (A - B) *`
   `(spectralNorm A.pinv * spectralNorm B.pinv + spectralNorm A.pinv ^ 2 + spectralNorm B.pinv ^ 2)`
   (`PaperLib.Matrix.spectralNorm_pinv_sub_le`). Combined with the exact formula
   `spectralNorm B.pinv = (B.singularValue (B.rank - 1))⁻¹`
   (`PaperLib.Matrix.spectralNorm_pinv_eq_inv_singularValue`), singular-value computation for
   truncated SVD without any spectral-gap hypothesis
   (`PaperLib.Matrix.singularValue_truncatedSVD`,
   `PaperLib.Matrix.spectralNorm_truncatedSVD_pinv_le`), and Eckart–Young / Weyl tail control, this
   yields Wedin's truncated SVD pseudoinverse perturbation bound
   (`PaperLib.Matrix.spectralNorm_truncatedSVD_pinv_sub_le`), complemented by the sharp rank-change
   discontinuity theorem `PaperLib.Matrix.pinv_rank_change_discontinuity_fin_two`.

## Main results

- `PaperLib.Matrix.IsMoorePenroseInverse.sub_eq`, `PaperLib.Matrix.pinv_sub_pinv`
- `PaperLib.Matrix.IsHermitian.spectralNorm_idempotent_le_one`,
  `PaperLib.Matrix.IsHermitian.spectralNorm_one_sub_idempotent_le_one`,
  `PaperLib.Matrix.spectralNorm_mul_pinv_le_one`,
  `PaperLib.Matrix.spectralNorm_one_sub_mul_pinv_le_one`,
  `PaperLib.Matrix.spectralNorm_pinv_mul_le_one`,
  `PaperLib.Matrix.spectralNorm_one_sub_pinv_mul_le_one`
- `PaperLib.Matrix.spectralNorm_pinv_sub_le`,
  `PaperLib.Matrix.spectralNorm_pinv_eq_inv_singularValue`,
  `PaperLib.Matrix.spectralNorm_pinv_le_inv_singularValue_of_rank_le`,
  `PaperLib.Matrix.singularValue_truncatedSVD`,
  `PaperLib.Matrix.spectralNorm_truncatedSVD_pinv_le`,
  `PaperLib.Matrix.spectralNorm_truncatedSVD_pinv_sub_le`
- `PaperLib.Matrix.pinv_rank_change_discontinuity_fin_two`

## References

- P.-Å. Wedin, *Perturbation theory for pseudo-inverses*, BIT Numerical Mathematics **13** (1973),
  217–232.
- G. W. Stewart and J.-G. Sun, *Matrix Perturbation Theory*, Academic Press, 1990, Chapter III.
- A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, Chapters 1 and 5, ISBN 978-0-387-00293-4.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Sections 2.6, 5.6, and 7.3, ISBN 978-0-521-54823-6.

## Tags

Moore-Penrose pseudoinverse, Wedin perturbation bound, truncated SVD, spectral norm, matrix rank
-/

public section

open Matrix
open scoped ComplexOrder

namespace PaperLib.Matrix

/-! ### 1. Wedin's Algebraic Pseudoinverse Perturbation Identity -/

section AlgebraicIdentity

/-- **Wedin's algebraic pseudoinverse identity.** Over any `*`-ring `R`, if `G_A` and `G_B` are
Moore–Penrose inverses of `A` and `B`, then `G_A - G_B` decomposes as
`-G_A * (A - B) * G_B + G_A * G_Aᴴ * (A - B)ᴴ * (1 - B * G_B) +`
`(1 - G_A * A) * (A - B)ᴴ * G_Bᴴ * G_B`. -/
theorem IsMoorePenroseInverse.sub_eq {R m n : Type*} [Ring R] [StarRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A B : Matrix m n R} {G_A G_B : Matrix n m R}
    (hA : IsMoorePenroseInverse A G_A) (hB : IsMoorePenroseInverse B G_B) :
    G_A - G_B =
      -G_A * (A - B) * G_B + G_A * G_Aᴴ * (A - B)ᴴ * (1 - B * G_B) +
        (1 - G_A * A) * (A - B)ᴴ * G_Bᴴ * G_B := by
  have hGA : G_A * G_Aᴴ * Aᴴ = G_A := calc
    G_A * G_Aᴴ * Aᴴ = G_A * (G_Aᴴ * Aᴴ) := Matrix.mul_assoc _ _ _
    _ = G_A * (A * G_A)ᴴ := by rw [Matrix.conjTranspose_mul]
    _ = G_A * (A * G_A) := by rw [hA.isHermitian_mul_left.eq]
    _ = G_A * A * G_A := (Matrix.mul_assoc _ _ _).symm
    _ = G_A := hA.isOuterInverse.mul_mul_eq_right
  have hGB : Bᴴ * G_Bᴴ * G_B = G_B := calc
    Bᴴ * G_Bᴴ * G_B = (G_B * B)ᴴ * G_B := by rw [Matrix.conjTranspose_mul]
    _ = G_B * B * G_B := by rw [hB.isHermitian_mul_right.eq]
    _ = G_B := hB.isOuterInverse.mul_mul_eq_right
  have hB0 : Bᴴ * (1 - B * G_B) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hB.isLeastSquaresInverse.conjTranspose_mul_self_mul, sub_self]
  have hA0 : (1 - G_A * A) * Aᴴ = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hA.isMinNormInverse.mul_mul_conjTranspose_eq, sub_self]
  have h1 : -G_A * (A - B) * G_B = -(G_A * A * G_B) + G_A * B * G_B := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, neg_sub,
      sub_eq_add_neg, add_comm]
  have h2 : G_A * G_Aᴴ * (A - B)ᴴ * (1 - B * G_B) = G_A - G_A * B * G_B := by
    calc G_A * G_Aᴴ * (A - B)ᴴ * (1 - B * G_B)
        = (G_A * G_Aᴴ * Aᴴ - G_A * G_Aᴴ * Bᴴ) * (1 - B * G_B) := by
          rw [conjTranspose_sub, Matrix.mul_sub (G_A * G_Aᴴ) Aᴴ Bᴴ]
      _ = G_A * G_Aᴴ * Aᴴ * (1 - B * G_B) -
            G_A * G_Aᴴ * (Bᴴ * (1 - B * G_B)) := by
          rw [Matrix.sub_mul, Matrix.mul_assoc (G_A * G_Aᴴ) Bᴴ (1 - B * G_B)]
      _ = G_A * (1 - B * G_B) := by rw [hGA, hB0, Matrix.mul_zero, sub_zero]
      _ = G_A - G_A * B * G_B := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  have h3 : (1 - G_A * A) * (A - B)ᴴ * G_Bᴴ * G_B = -G_B + G_A * A * G_B := by
    calc (1 - G_A * A) * (A - B)ᴴ * G_Bᴴ * G_B
        = ((1 - G_A * A) * Aᴴ - (1 - G_A * A) * Bᴴ) * G_Bᴴ * G_B := by
          rw [conjTranspose_sub, Matrix.mul_sub (1 - G_A * A) Aᴴ Bᴴ]
      _ = (1 - G_A * A) * Aᴴ * G_Bᴴ * G_B - (1 - G_A * A) * (Bᴴ * G_Bᴴ * G_B) := by
          rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc (1 - G_A * A) Bᴴ G_Bᴴ,
            Matrix.mul_assoc (1 - G_A * A) (Bᴴ * G_Bᴴ) G_B]
      _ = -(G_B - G_A * A * G_B) := by
          rw [hA0, Matrix.zero_mul, Matrix.zero_mul, zero_sub, hGB, Matrix.sub_mul,
            Matrix.one_mul]
      _ = -G_B + G_A * A * G_B := by rw [neg_sub, sub_eq_add_neg, add_comm]
  rw [h1, h2, h3]
  abel

/-- **Wedin's algebraic identity for `Matrix.pinv`.** Over any star-ordered field `R`, the
difference `A.pinv - B.pinv` decomposes into the three-term Wedin identity. -/
theorem pinv_sub_pinv {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A B : Matrix m n R) :
    A.pinv - B.pinv =
      -A.pinv * (A - B) * B.pinv + A.pinv * A.pinvᴴ * (A - B)ᴴ * (1 - B * B.pinv) +
        (1 - A.pinv * A) * (A - B)ᴴ * B.pinvᴴ * B.pinv :=
  IsMoorePenroseInverse.sub_eq (isMoorePenroseInverse_pinv A) (isMoorePenroseInverse_pinv B)

end AlgebraicIdentity

/-! ### 2. Spectral Norm of Hermitian Idempotents and Penrose Projectors -/

section HermitianIdempotents

/-- Every real Hermitian idempotent matrix `P` has spectral norm at most `1`. -/
theorem IsHermitian.spectralNorm_idempotent_le_one {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℝ} (hP : P.IsHermitian) (hidem : P * P = P) :
    spectralNorm P ≤ 1 := by
  have hPT : Pᵀ = P := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hP
  have hsq : spectralNorm P ^ 2 = spectralNorm P := by
    rw [← spectralNorm_transpose_mul_self, hPT, hidem]
  have hnn : 0 ≤ spectralNorm P := spectralNorm_nonneg P
  by_contra! hgt
  nlinarith

/-- If `P` is a real Hermitian idempotent matrix, its complementary projector `1 - P` also has
spectral norm at most `1`. -/
theorem IsHermitian.spectralNorm_one_sub_idempotent_le_one {m : Type*} [Fintype m]
    [DecidableEq m] {P : Matrix m m ℝ} (hP : P.IsHermitian) (hidem : P * P = P) :
    spectralNorm (1 - P) ≤ 1 := by
  refine IsHermitian.spectralNorm_idempotent_le_one (isHermitian_one.sub hP) ?_
  calc (1 - P) * (1 - P) = (1 - P) - (1 - P) * P := by rw [Matrix.mul_sub, Matrix.mul_one]
    _ = 1 - P - (P - P * P) := by rw [Matrix.sub_mul, Matrix.one_mul]
    _ = 1 - P := by rw [hidem, sub_self, sub_zero]

/-- The orthogonal range projector `A * A.pinv` has spectral norm at most `1`. -/
theorem spectralNorm_mul_pinv_le_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℝ) :
    spectralNorm (A * A.pinv) ≤ 1 :=
  IsHermitian.spectralNorm_idempotent_le_one (isHermitian_mul_pinv A)
    (isMoorePenroseInverse_pinv A).isInnerInverse.isIdempotentElem_mul_left

/-- The complementary range projector `1 - A * A.pinv` has spectral norm at most `1`. -/
theorem spectralNorm_one_sub_mul_pinv_le_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℝ) :
    spectralNorm (1 - A * A.pinv) ≤ 1 :=
  IsHermitian.spectralNorm_one_sub_idempotent_le_one (isHermitian_mul_pinv A)
    (isMoorePenroseInverse_pinv A).isInnerInverse.isIdempotentElem_mul_left

/-- The orthogonal row-space projector `A.pinv * A` has spectral norm at most `1`. -/
theorem spectralNorm_pinv_mul_le_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    spectralNorm (A.pinv * A) ≤ 1 :=
  IsHermitian.spectralNorm_idempotent_le_one (isHermitian_pinv_mul A)
    (isMoorePenroseInverse_pinv A).isInnerInverse.isIdempotentElem_mul_right

/-- The complementary row-space projector `1 - A.pinv * A` has spectral norm at most `1`. -/
theorem spectralNorm_one_sub_pinv_mul_le_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    spectralNorm (1 - A.pinv * A) ≤ 1 :=
  IsHermitian.spectralNorm_one_sub_idempotent_le_one (isHermitian_pinv_mul A)
    (isMoorePenroseInverse_pinv A).isInnerInverse.isIdempotentElem_mul_right

end HermitianIdempotents

/-! ### 3. Wedin's Pseudoinverse Norm Bounds and Truncated SVD Stability -/

section WedinBounds

private lemma spectralNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) :
    spectralNorm Mᴴ = spectralNorm M := by
  rw [conjTranspose_eq_transpose_of_trivial, spectralNorm_transpose]

private lemma spectralNorm_wedin_terms_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (D : Matrix m n ℝ) (G_A G_B : Matrix n m ℝ)
    (P_B : Matrix m m ℝ) (P_A : Matrix n n ℝ)
    (hPB : spectralNorm P_B ≤ 1) (hPA : spectralNorm P_A ≤ 1) :
    spectralNorm (-G_A * D * G_B + G_A * G_Aᴴ * Dᴴ * P_B + P_A * Dᴴ * G_Bᴴ * G_B) ≤
      spectralNorm D *
        (spectralNorm G_A * spectralNorm G_B + spectralNorm G_A ^ 2 + spectralNorm G_B ^ 2) := by
  have ht1 : spectralNorm (-G_A * D * G_B) ≤
      spectralNorm G_A * spectralNorm D * spectralNorm G_B := by
    rw [Matrix.neg_mul, Matrix.neg_mul, spectralNorm_neg]
    exact (spectralNorm_mul_le (G_A * D) G_B).trans
      (mul_le_mul_of_nonneg_right (spectralNorm_mul_le G_A D) (spectralNorm_nonneg G_B))
  have ht2 : spectralNorm (G_A * G_Aᴴ * Dᴴ * P_B) ≤
      spectralNorm G_A ^ 2 * spectralNorm D := by
    have h1 := spectralNorm_mul_le (G_A * G_Aᴴ * Dᴴ) P_B
    have h2 : spectralNorm (G_A * G_Aᴴ * Dᴴ) * spectralNorm P_B ≤
        spectralNorm (G_A * G_Aᴴ * Dᴴ) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hPB (spectralNorm_nonneg (G_A * G_Aᴴ * Dᴴ))
    have h3 := (spectralNorm_mul_le (G_A * G_Aᴴ) Dᴴ).trans
      (mul_le_mul_of_nonneg_right (spectralNorm_mul_le G_A G_Aᴴ) (spectralNorm_nonneg Dᴴ))
    rw [spectralNorm_conjTranspose, spectralNorm_conjTranspose, ← sq] at h3
    exact h1.trans (h2.trans h3)
  have ht3 : spectralNorm (P_A * Dᴴ * G_Bᴴ * G_B) ≤
      spectralNorm D * spectralNorm G_B ^ 2 := by
    have h1 := spectralNorm_mul_le (P_A * Dᴴ * G_Bᴴ) G_B
    have h2 := mul_le_mul_of_nonneg_right (spectralNorm_mul_le (P_A * Dᴴ) G_Bᴴ)
      (spectralNorm_nonneg G_B)
    have h3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (spectralNorm_mul_le P_A Dᴴ) (spectralNorm_nonneg G_Bᴴ))
      (spectralNorm_nonneg G_B)
    have h4 : spectralNorm P_A * spectralNorm Dᴴ * spectralNorm G_Bᴴ * spectralNorm G_B ≤
        spectralNorm Dᴴ * spectralNorm G_Bᴴ * spectralNorm G_B := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (spectralNorm_nonneg G_Bᴴ)) (spectralNorm_nonneg G_B)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hPA (spectralNorm_nonneg Dᴴ)
    have h5 : spectralNorm Dᴴ * spectralNorm G_Bᴴ * spectralNorm G_B =
        spectralNorm D * spectralNorm G_B ^ 2 := by
      rw [spectralNorm_conjTranspose, spectralNorm_conjTranspose, mul_assoc, sq]
    exact h1.trans (h2.trans (h3.trans (h4.trans_eq h5)))
  have h1 := spectralNorm_add_le (-G_A * D * G_B + G_A * G_Aᴴ * Dᴴ * P_B)
    (P_A * Dᴴ * G_Bᴴ * G_B)
  have h2 := spectralNorm_add_le (-G_A * D * G_B) (G_A * G_Aᴴ * Dᴴ * P_B)
  have halg (d a b : ℝ) : a * d * b + a ^ 2 * d + d * b ^ 2 = d * (a * b + a ^ 2 + b ^ 2) := by
    ring
  linarith [halg (spectralNorm D) (spectralNorm G_A) (spectralNorm G_B)]

/-- **Wedin's unrestricted pseudoinverse perturbation bound.** For any real matrices `A` and `B`
of the same dimensions (with no rank assumption), `spectralNorm (A.pinv - B.pinv)` is at most
`spectralNorm (A - B) * (spectralNorm A.pinv * spectralNorm B.pinv +`
`spectralNorm A.pinv ^ 2 + spectralNorm B.pinv ^ 2)`. -/
theorem spectralNorm_pinv_sub_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A B : Matrix m n ℝ) :
    spectralNorm (A.pinv - B.pinv) ≤
      spectralNorm (A - B) *
        (spectralNorm A.pinv * spectralNorm B.pinv +
          spectralNorm A.pinv ^ 2 + spectralNorm B.pinv ^ 2) := by
  rw [pinv_sub_pinv]
  exact spectralNorm_wedin_terms_le (A - B) A.pinv B.pinv (1 - B * B.pinv) (1 - A.pinv * A)
    (spectralNorm_one_sub_mul_pinv_le_one B) (spectralNorm_one_sub_pinv_mul_le_one A)

/-- Exact Euclidean spectral norm of `B.pinv` in terms of the smallest nonzero singular value
`B.singularValue (B.rank - 1)` (yielding `0⁻¹ = 0` when `B = 0`). -/
theorem spectralNorm_pinv_eq_inv_singularValue {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℝ) :
    spectralNorm B.pinv = (B.singularValue (B.rank - 1))⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_eq_l2OpNorm, l2_opNorm_pinv, minPosSingularValue_def, singularValue_def]

/-- If `1 ≤ k`, `B.rank ≤ k`, and `0 < B.singularValue (k - 1)` (which forces `B.rank = k`), then
`spectralNorm B.pinv ≤ (B.singularValue (k - 1))⁻¹`. -/
theorem spectralNorm_pinv_le_inv_singularValue_of_rank_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {B : Matrix m n ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hrank : B.rank ≤ k) (hpos : 0 < B.singularValue (k - 1)) :
    spectralNorm B.pinv ≤ (B.singularValue (k - 1))⁻¹ := by
  have hlt : k - 1 < B.rank := (B.singularValue_pos_iff (k - 1)).mp hpos
  have heq : B.rank = k := by omega
  rw [spectralNorm_pinv_eq_inv_singularValue, heq]

/-- Singular values of the rank-`k` truncated SVD `A.truncatedSVD k` agree with those of `A` for
`i < k` and vanish for `k ≤ i` (requiring no spectral-gap hypothesis). -/
theorem singularValue_truncatedSVD {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (k i : ℕ) :
    (A.truncatedSVD k).singularValue i = if i < k then A.singularValue i else 0 := by
  classical
  -- Step 1: Express `T = (A.truncatedSVD k).toEuclideanLin` as `L ∘ₗ P` and diagonalize `Tᴴ T`
  -- on the right singular basis `v` of `L`.
  let L := A.toEuclideanLin
  let v := L.rightSingularBasis
  let V := v.spanIndices {j | (j : ℕ) < k}
  let P : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n := V.starProjection.toLinearMap
  let T := (A.truncatedSVD k).toEuclideanLin
  have hT : T = L ∘ₗ P := by
    rw [show T = (A.truncatedSVD k).toEuclideanLin from rfl, truncatedSVD_def,
      Matrix.toEuclideanLin.apply_symm_apply]
  let μ : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) → ℝ := fun j ↦
    if (j : ℕ) < k then L.singularValues j ^ 2 else 0
  have hμ : Antitone μ := fun a b hab ↦ by
    dsimp only [μ]
    by_cases hb : (b : ℕ) < k
    · have ha : (a : ℕ) < k := lt_of_le_of_lt hab hb
      simp only [ha, hb, ↓reduceIte]
      exact L.sq_singularValues_antitone hab
    · simp only [hb, ↓reduceIte]
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  have heig : ∀ j, (LinearMap.adjoint T ∘ₗ T) (v j) = μ j • v j := fun j ↦ by
    by_cases hj : (j : ℕ) < k
    · have hmem : v j ∈ V := v.mem_spanIndices_of_mem hj
      have hPv : P (v j) = v j := Submodule.starProjection_eq_self_iff.mpr hmem
      refine ext_inner_left ℝ fun x ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, hT, LinearMap.comp_apply,
        LinearMap.comp_apply, hPv, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
        L.adjoint_comp_self_rightSingularBasis j, real_inner_smul_right, real_inner_smul_right]
      have hPx : inner ℝ (P x) (v j) = inner ℝ x (v j) := by
        have horth : x - P x ∈ Vᗮ := V.sub_starProjection_mem_orthogonal x
        have h0 : inner ℝ (x - P x) (v j) = 0 := Submodule.inner_left_of_mem_orthogonal hmem horth
        rw [inner_sub_left] at h0
        linarith
      rw [hPx]
      dsimp only [μ]
      simp only [hj, ↓reduceIte, RCLike.ofReal_real_eq_id, id_eq]
    · have horth : v j ∈ Vᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hj
      have hPv : P (v j) = 0 := (Submodule.starProjection_apply_eq_zero_iff V).mpr horth
      rw [LinearMap.comp_apply, hT, LinearMap.comp_apply, hPv, map_zero, map_zero]
      dsimp only [μ]
      simp only [hj, ↓reduceIte, zero_smul]
  -- Step 2: Recover `T.singularValues j` on `Fin (finrank ℝ (EuclideanSpace ℝ n))`.
  have hfin : ∀ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
      T.singularValues j = if (j : ℕ) < k then L.singularValues j else 0 := fun j ↦ by
    have hsq := T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis v hμ heig j
    dsimp only [μ] at hsq
    by_cases hj : (j : ℕ) < k
    · simp only [hj, ↓reduceIte] at hsq ⊢
      exact (sq_eq_sq₀ (T.singularValues_nonneg _) (L.singularValues_nonneg _)).mp hsq
    · simp only [hj, ↓reduceIte, sq_eq_zero_iff] at hsq ⊢
      exact hsq
  -- Step 3: Extend to all `i : ℕ` via zero-padding above `finrank`.
  rw [singularValue_def, singularValue_def]
  change T.singularValues i = if i < k then L.singularValues i else 0
  by_cases hi : i < Module.finrank ℝ (EuclideanSpace ℝ n)
  · exact hfin ⟨i, hi⟩
  · have hge : Module.finrank ℝ (EuclideanSpace ℝ n) ≤ i := not_lt.mp hi
    rw [T.singularValues_of_finrank_le hge, L.singularValues_of_finrank_le hge, ite_self]

/-- Without any spectral-gap assumption on `A`, if `1 ≤ k` and `0 < A.singularValue (k - 1)`, then
`spectralNorm ((A.truncatedSVD k).pinv) ≤ (A.singularValue (k - 1))⁻¹`. -/
theorem spectralNorm_truncatedSVD_pinv_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hpos : 0 < A.singularValue (k - 1)) :
    spectralNorm ((A.truncatedSVD k).pinv) ≤ (A.singularValue (k - 1))⁻¹ := by
  have hk_lt : k - 1 < k := Nat.sub_lt hk Nat.one_pos
  have hsv : (A.truncatedSVD k).singularValue (k - 1) = A.singularValue (k - 1) := by
    rw [singularValue_truncatedSVD]
    simp only [hk_lt, ↓reduceIte]
  have hpos' : 0 < (A.truncatedSVD k).singularValue (k - 1) := hsv ▸ hpos
  exact (spectralNorm_pinv_le_inv_singularValue_of_rank_le hk
    (rank_truncatedSVD_le A k) hpos').trans_eq (by rw [hsv])

private lemma wedin_quad_le {x y a b : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hxa : x ≤ a) (hyb : y ≤ b) :
    x * y + x ^ 2 + y ^ 2 ≤ a ^ 2 + b ^ 2 + a * b := by
  have h1 : x * y ≤ a * b := mul_le_mul hxa hyb hy0 (le_trans hx0 hxa)
  have h2 : x ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hx0 hxa 2
  have h3 : y ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hy0 hyb 2
  linarith

/-- **Wedin's truncated SVD pseudoinverse perturbation bound.** If `1 ≤ k`,
`0 < A.singularValue (k - 1)`, `B.rank ≤ k`, and `0 < B.singularValue (k - 1)`, then
`spectralNorm ((A.truncatedSVD k).pinv - B.pinv) ≤ 2 * spectralNorm (A - B) *`
`((A.singularValue (k - 1))⁻¹ ^ 2 + (B.singularValue (k - 1))⁻¹ ^ 2 +`
`(A.singularValue (k - 1) * B.singularValue (k - 1))⁻¹)`. -/
theorem spectralNorm_truncatedSVD_pinv_sub_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A B : Matrix m n ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hA : 0 < A.singularValue (k - 1))
    (hrank : B.rank ≤ k) (hB : 0 < B.singularValue (k - 1)) :
    spectralNorm ((A.truncatedSVD k).pinv - B.pinv) ≤
      2 * spectralNorm (A - B) *
        ((A.singularValue (k - 1))⁻¹ ^ 2 + (B.singularValue (k - 1))⁻¹ ^ 2 +
          (A.singularValue (k - 1) * B.singularValue (k - 1))⁻¹) := by
  have hpA : spectralNorm (A.truncatedSVD k).pinv ≤ (A.singularValue (k - 1))⁻¹ :=
    spectralNorm_truncatedSVD_pinv_le A hk hA
  have hpB : spectralNorm B.pinv ≤ (B.singularValue (k - 1))⁻¹ :=
    spectralNorm_pinv_le_inv_singularValue_of_rank_le hk hrank hB
  have htail : spectralNorm (A - A.truncatedSVD k) = A.singularValue k := by
    open scoped Matrix.Norms.L2Operator in
    rw [spectralNorm_eq_l2OpNorm, l2_opNorm_sub_truncatedSVD, singularValue_def]
  have hBk : B.singularValue k = 0 := singularValue_eq_zero_of_rank_le hrank
  have hσk : A.singularValue k ≤ spectralNorm (A - B) := by
    have hw := abs_singularValue_sub_le A B k
    rw [hBk, sub_zero, abs_of_nonneg (A.singularValue_nonneg k)] at hw
    exact hw
  have hdiff : spectralNorm (A.truncatedSVD k - B) ≤ 2 * spectralNorm (A - B) := by
    have h1 : spectralNorm (A.truncatedSVD k - B) ≤
        spectralNorm (A.truncatedSVD k - A) + spectralNorm (A - B) := by
      simpa only [sub_add_sub_cancel] using
        spectralNorm_add_le (A.truncatedSVD k - A) (A - B)
    have h2 : spectralNorm (A.truncatedSVD k - A) ≤ spectralNorm (A - B) := by
      rw [spectralNorm_sub_rev]
      exact htail.le.trans hσk
    linarith
  have hquad :
      spectralNorm (A.truncatedSVD k).pinv * spectralNorm B.pinv +
          spectralNorm (A.truncatedSVD k).pinv ^ 2 + spectralNorm B.pinv ^ 2 ≤
        (A.singularValue (k - 1))⁻¹ ^ 2 + (B.singularValue (k - 1))⁻¹ ^ 2 +
          (A.singularValue (k - 1) * B.singularValue (k - 1))⁻¹ := by
    rw [mul_inv]
    exact wedin_quad_le (spectralNorm_nonneg _) (spectralNorm_nonneg _) hpA hpB
  have hq_nn : 0 ≤ spectralNorm (A.truncatedSVD k).pinv * spectralNorm B.pinv +
      spectralNorm (A.truncatedSVD k).pinv ^ 2 + spectralNorm B.pinv ^ 2 := by
    have hA_nn := spectralNorm_nonneg (A.truncatedSVD k).pinv
    have hB_nn := spectralNorm_nonneg B.pinv
    positivity
  exact (spectralNorm_pinv_sub_le (A.truncatedSVD k) B).trans
    (mul_le_mul hdiff hquad hq_nn (mul_nonneg zero_le_two (spectralNorm_nonneg (A - B))))

end WedinBounds

/-! ### 4. Rank-Change Discontinuity and Non-Vacuity Examples (`Fin 2 × Fin 2`) -/

section Examples

private lemma pinv_diagonal_real {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    (diagonal d).pinv = diagonal (fun i ↦ (d i)⁻¹) := by
  rw [pinv_eq_iff_isMoorePenroseInverse, isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp only [diagonal_mul_diagonal, diagonal_apply_eq]
      by_cases hi : d i = 0
      · simp [hi]
      · simp
    · simp [hij]
  · ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp only [diagonal_mul_diagonal, diagonal_apply_eq]
      by_cases hi : d i = 0
      · simp [hi]
      · simp [inv_mul_cancel₀ hi]
    · simp [hij]
  · rw [diagonal_mul_diagonal]
    exact isHermitian_diagonal _
  · rw [diagonal_mul_diagonal]
    exact isHermitian_diagonal _

private lemma norm_euclideanSpace_single_fin_two (i : Fin 2) (c : ℝ) :
    ‖EuclideanSpace.single i c‖ = |c| := by
  rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

private lemma spectralNorm_diagonal_fin_two (a b : ℝ) :
    spectralNorm (diagonal (![a, b] : Fin 2 → ℝ)) = max |a| |b| := by
  set D : Matrix (Fin 2) (Fin 2) ℝ := diagonal (![a, b] : Fin 2 → ℝ)
  have hm : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  refine le_antisymm ((spectralNorm_le_iff hm).mpr fun x ↦ ?_) ?_
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg _))).mp ?_
    have hD : ‖D.toEuclideanLin x‖ ^ 2 = (a * x.ofLp 0) ^ 2 + (b * x.ofLp 1) ^ 2 := by
      simp [D, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, toLpLin_apply,
        Matrix.mulVec_diagonal, Real.norm_eq_abs, mul_pow, sq_abs]
    have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have ha : |a| ≤ max |a| |b| := le_max_left _ _
    have hb : |b| ≤ max |a| |b| := le_max_right _ _
    have ha2 : a ^ 2 ≤ max |a| |b| ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) ha 2
    have hb2 : b ^ 2 ≤ max |a| |b| ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hb 2
    have hmax : (max |a| |b| * ‖x‖) ^ 2 = max |a| |b| ^ 2 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
      rw [mul_pow, hx]
    rw [hD, hmax]
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  · have hnorm (i : Fin 2) :
        ‖D.toEuclideanLin (EuclideanSpace.single i 1)‖ = |![a, b] i| := by
      have hvec : D.toEuclideanLin (EuclideanSpace.single i 1) =
          EuclideanSpace.single i (![a, b] i) := by
        ext j
        fin_cases i <;> fin_cases j <;> simp [D, toLpLin_apply]
      rw [hvec, norm_euclideanSpace_single_fin_two]
    refine max_le ?_ ?_
    · simpa [hnorm 0, norm_euclideanSpace_single_fin_two] using
        norm_toEuclideanLin_le_spectralNorm D (EuclideanSpace.single 0 1)
    · simpa [hnorm 1, norm_euclideanSpace_single_fin_two] using
        norm_toEuclideanLin_le_spectralNorm D (EuclideanSpace.single 1 1)

private lemma singularValue_diagonal_fin_two (d : Fin 2 → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (diagonal d).singularValue 0 = max (d 0) (d 1) ∧
      (diagonal d).singularValue 1 = min (d 0) (d 1) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hsv (σ : Fin 2 ≃ Fin 2) (hanti : Antitone fun k : Fin 2 ↦ d (σ k)) (k : Fin 2) :
      (diagonal d).singularValue k = d (σ k) := by
    simpa only [singularValue_def, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Real.norm_eq_abs, abs_of_nonneg (hd _)] using
      Matrix.singularValues_toLin_diagonal e d σ
        (by simpa only [Real.norm_eq_abs, abs_of_nonneg (hd _)] using hanti) k
  rcases le_total (d 1) (d 0) with hle | hle
  · have hanti : Antitone fun k : Fin 2 ↦ d (Equiv.refl (Fin 2) k) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    exact ⟨(hsv (Equiv.refl _) hanti 0).trans (max_eq_left hle).symm,
      (hsv (Equiv.refl _) hanti 1).trans (min_eq_right hle).symm⟩
  · let sw : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
    have hanti : Antitone fun k : Fin 2 ↦ d (sw k) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [sw]
    exact ⟨(hsv sw hanti 0).trans (by simp [sw, max_eq_right hle]),
      (hsv sw hanti 1).trans (by simp [sw, min_eq_left hle])⟩

private lemma rank_fin_two_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h0 : 0 < M.singularValue 0) (h1 : M.singularValue 1 = 0) : M.rank = 1 := by
  have hpos : 0 < M.rank := (M.singularValue_pos_iff 0).mp h0
  have hle : M.rank ≤ 1 := (M.singularValue_eq_zero_iff 1).mp h1
  omega

private lemma rank_fin_two_eq_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h1 : 0 < M.singularValue 1) : M.rank = 2 := by
  have hgt : 1 < M.rank := (M.singularValue_pos_iff 1).mp h1
  have hle : M.rank ≤ 2 := M.rank_le_card_height.trans_eq (Fintype.card_fin 2)
  omega

/-- Sharp rank-change discontinuity theorem: as `ε → 0⁺`, `A = diag(1, 0)` and
`B = diag(1, ε)` satisfy `spectralNorm (A - B) = ε` while `spectralNorm (A.pinv - B.pinv) = ε⁻¹`
diverges. -/
theorem pinv_rank_change_discontinuity_fin_two {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, ε]
    A.rank = 1 ∧ B.rank = 2 ∧ spectralNorm (A - B) = ε ∧
      spectralNorm (A.pinv - B.pinv) = ε⁻¹ := by
  intro A B
  obtain ⟨hA0, hA1⟩ := singularValue_diagonal_fin_two (![1, 0] : Fin 2 → ℝ)
    (fun i ↦ by fin_cases i <;> norm_num)
  obtain ⟨hB0, hB1⟩ := singularValue_diagonal_fin_two (![1, ε] : Fin 2 → ℝ)
    (Fin.cases (by norm_num) (fun _ ↦ by simpa using hε0.le))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hA0 hA1 hB1
  norm_num at hA0 hA1
  rw [min_eq_right hε1] at hB1
  have hrA : A.rank = 1 := rank_fin_two_eq_one (by linarith) hA1
  have hrB : B.rank = 2 := rank_fin_two_eq_two (by linarith)
  have hAp : A.pinv = diagonal ![1, 0] := by
    rw [pinv_diagonal_real]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hBp : B.pinv = diagonal ![1, ε⁻¹] := by
    rw [pinv_diagonal_real]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hAB : A - B = diagonal ![0, -ε] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B]
  have hpinv_diff : A.pinv - B.pinv = diagonal ![0, -ε⁻¹] := by
    rw [hAp, hBp]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨hrA, hrB, ?_, ?_⟩
  · rw [hAB, spectralNorm_diagonal_fin_two]
    simp [abs_of_pos hε0, hε0.le]
  · rw [hpinv_diff, spectralNorm_diagonal_fin_two]
    simp [abs_of_pos (inv_pos.mpr hε0), (inv_pos.mpr hε0).le]

-- Non-vacuity example for `PaperLib.Matrix.spectralNorm_pinv_sub_le` on unequal-rank `2 × 2`
-- diagonal matrices `A = diag(1, 0)` and `B = diag(1, 1 / 2)`.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1 / 2]
    A.rank = 1 ∧ B.rank = 2 ∧ spectralNorm (A - B) = 1 / 2 ∧
      spectralNorm A.pinv = 1 ∧ spectralNorm B.pinv = 2 ∧
      spectralNorm (A.pinv - B.pinv) = 2 ∧
      spectralNorm (A.pinv - B.pinv) ≤
        spectralNorm (A - B) *
          (spectralNorm A.pinv * spectralNorm B.pinv +
            spectralNorm A.pinv ^ 2 + spectralNorm B.pinv ^ 2) := by
  intro A B
  obtain ⟨hA0, hA1⟩ := singularValue_diagonal_fin_two (![1, 0] : Fin 2 → ℝ)
    (fun i ↦ by fin_cases i <;> norm_num)
  obtain ⟨hB0, hB1⟩ := singularValue_diagonal_fin_two (![1, 1 / 2] : Fin 2 → ℝ)
    (fun i ↦ by fin_cases i <;> norm_num)
  norm_num at hA0 hA1 hB0 hB1
  have hrA : A.rank = 1 := rank_fin_two_eq_one (by linarith) hA1
  have hrB : B.rank = 2 := rank_fin_two_eq_two (by linarith)
  have hAp : A.pinv = diagonal ![1, 0] := by
    rw [pinv_diagonal_real]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hBp : B.pinv = diagonal ![1, 2] := by
    rw [pinv_diagonal_real]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hAB : A - B = diagonal ![0, -(1 / 2)] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B]
  have hpinv_diff : A.pinv - B.pinv = diagonal ![0, -2] := by
    rw [hAp, hBp]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨hrA, hrB, ?_, ?_, ?_, ?_, spectralNorm_pinv_sub_le A B⟩
  · rw [hAB, spectralNorm_diagonal_fin_two]; norm_num
  · rw [hAp, spectralNorm_diagonal_fin_two]; norm_num
  · rw [hBp, spectralNorm_diagonal_fin_two]; norm_num
  · rw [hpinv_diff, spectralNorm_diagonal_fin_two]; norm_num

-- Degenerate multiplicity example for `PaperLib.Matrix.spectralNorm_truncatedSVD_pinv_le`:
-- for `A = 1` (`σ₀ = σ₁ = 1`, zero spectral gap) and `k = 1`, `(A.truncatedSVD 1).rank = 1` and
-- `spectralNorm ((A.truncatedSVD 1).pinv) = 1 ≤ (A.singularValue 0)⁻¹`.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    A.singularValue 0 = 1 ∧ A.singularValue 1 = 1 ∧
      (A.truncatedSVD 1).rank = 1 ∧
      spectralNorm ((A.truncatedSVD 1).pinv) = 1 ∧
      spectralNorm ((A.truncatedSVD 1).pinv) ≤ (A.singularValue (1 - 1))⁻¹ := by
  intro A
  have hA_diag : A = diagonal ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  obtain ⟨h0, h1⟩ := singularValue_diagonal_fin_two (![1, 1] : Fin 2 → ℝ)
    (fun i ↦ by fin_cases i <;> norm_num)
  rw [← hA_diag] at h0 h1
  norm_num at h0 h1
  have hsv0 : (A.truncatedSVD 1).singularValue 0 = 1 := by
    rw [singularValue_truncatedSVD]
    simp only [Nat.one_pos, ↓reduceIte]
    exact h0
  have hrk : (A.truncatedSVD 1).rank = 1 := by
    have hpos : 0 < (A.truncatedSVD 1).rank :=
      ((A.truncatedSVD 1).singularValue_pos_iff 0).mp (by linarith)
    have hle : (A.truncatedSVD 1).rank ≤ 1 := rank_truncatedSVD_le A 1
    omega
  have hsp : spectralNorm ((A.truncatedSVD 1).pinv) = 1 := by
    rw [spectralNorm_pinv_eq_inv_singularValue, hrk, Nat.sub_self, hsv0, inv_one]
  refine ⟨h0, h1, hrk, hsp, ?_⟩
  exact spectralNorm_truncatedSVD_pinv_le A le_rfl (by linarith)

-- Joint non-vacuity and exact arithmetic example for
-- `PaperLib.Matrix.spectralNorm_truncatedSVD_pinv_sub_le` on `A = diag(2, 1 / 4)`,
-- `B = diag(3, 0)`, and `k = 1`.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1 / 4]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 0]
    A.singularValue 0 = 2 ∧ B.rank = 1 ∧ B.singularValue 0 = 3 ∧
      spectralNorm (A - B) = 1 ∧
      spectralNorm ((A.truncatedSVD 1).pinv - B.pinv) = 1 / 6 ∧
      spectralNorm ((A.truncatedSVD 1).pinv - B.pinv) ≤
        2 * spectralNorm (A - B) *
          ((A.singularValue (1 - 1))⁻¹ ^ 2 + (B.singularValue (1 - 1))⁻¹ ^ 2 +
            (A.singularValue (1 - 1) * B.singularValue (1 - 1))⁻¹) := by
  intro A B
  obtain ⟨hA0, hA1⟩ := singularValue_diagonal_fin_two (![2, 1 / 4] : Fin 2 → ℝ)
    (fun i ↦ by fin_cases i <;> norm_num)
  obtain ⟨hB0, hB1⟩ := singularValue_diagonal_fin_two (![3, 0] : Fin 2 → ℝ)
    (fun i ↦ by fin_cases i <;> norm_num)
  norm_num at hA0 hA1 hB0 hB1
  have hrB : B.rank = 1 := rank_fin_two_eq_one (by linarith) hB1
  have htr : A.truncatedSVD 1 = diagonal ![2, 0] := by
    have htol := truncSvdTol_eq_truncatedSVD A (tol := 1) (k := 1)
      (fun i hi ↦ by
        obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
        simpa [singularValue_def] using show (1 : ℝ) ≤ A.singularValue 0 by linarith)
      (by simpa [singularValue_def] using show A.singularValue 1 < 1 by linarith)
    have hd := truncSvdTol_diagonal_ofReal (𝕜 := ℝ) (d := ![2, 1 / 4])
      (fun i ↦ by fin_cases i <;> norm_num) 1
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hd
    rw [← htol, show A = diagonal ![2, 1 / 4] from rfl, hd]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have htr_pinv : (A.truncatedSVD 1).pinv = diagonal ![2⁻¹, 0] := by
    rw [htr, pinv_diagonal_real]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hBp : B.pinv = diagonal ![3⁻¹, 0] := by
    rw [pinv_diagonal_real]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hAB : A - B = diagonal ![-1, 1 / 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B]
  have hdiff : (A.truncatedSVD 1).pinv - B.pinv = diagonal ![1 / 6, 0] := by
    rw [htr_pinv, hBp]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨hA0, hrB, hB0, ?_, ?_,
    spectralNorm_truncatedSVD_pinv_sub_le A B le_rfl (by linarith) hrB.le (by linarith)⟩
  · rw [hAB, spectralNorm_diagonal_fin_two]; norm_num
  · rw [hdiff, spectralNorm_diagonal_fin_two]; norm_num

end Examples

end PaperLib.Matrix
