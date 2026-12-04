/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Real.Sign

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Linear System Conditioning, Bauer–Fike Eigenvalue Perturbation, and Householder QR

This module develops spectral-norm matrix conditioning, Neumann-series resolvent expansions,
the Gastinel–Kahan–Eckart–Young reciprocal distance to singularity, simultaneous `(ΔA, Δb)`
linear-system forward sensitivity, the Bauer–Fike eigenvalue perturbation theorem (including
the Hermitian unitary-diagonalization specialization), and constructive Householder reflections
and full rectangular QR factorization over `RCLike` fields (`ℝ` and `ℂ`), all in
`namespace PaperLib.NumericalAnalysis.LinearAlgebra` and proved unconditionally under standard
Lean axioms.

## Main definitions

* `matrixCondNum`: the spectral-norm ($\ell_2$ operator norm) condition number
  $\kappa_2(A) = \|A\|_2 \|A^{-1}\|_2$ on `Matrix n n 𝕜`.
* `distToSingular`: the spectral-norm distance $\inf\{\|E\|_2 : \det(A + E) = 0\}$ from
  `A : Matrix n n 𝕜` to singular matrices.
* `householderReflector`: the unitary Hermitian Householder reflector
  $H(v) = I - \frac{2}{\|v\|_2^2} v v^*$ on `EuclideanSpace 𝕜 I`.
* `householderQR`: constructive recursive Householder QR factorization of rectangular matrices
  `A : Matrix (Fin m) (Fin n) 𝕜`.

## Main results

* `matrixCondNum_eq_one_iff`, `matrixCondNum_unitary_mul_mul`: unitary invariance and
  characterization of perfectly conditioned matrices as positive scalar multiples of unitaries.
* `neumann_series_inv_add`, `norm_inv_add_sub_inv_le`: Neumann-series convergence and resolvent
  perturbation bounds when `‖A⁻¹‖ * ‖ΔA‖ < 1`.
* `isLeast_distToSingular`, `eckart_young_gastinel_distToSingular`,
  `distToSingular_div_norm_eq_inv_matrixCondNum`, `exists_rank_le_one_distToSingular`: exact
  rank-one attainment and reciprocal condition-number identity for the distance to singularity.
* `linearSystem_perturbation_bound`, `linearSystem_perturbation_existsUnique`,
  `linearSystem_perturbation_rhs_only`: simultaneous `(ΔA, Δb)` and right-hand-side linear-system
  forward perturbation bounds.
* `bauer_fike_eigenvalue`, `bauer_fike_eigenvalue_exists`,
  `bauer_fike_eigenvalue_exists_of_mulVec`, `bauer_fike_eigenvalue_of_isHermitian`: Bauer–Fike
  eigenvalue perturbation bounds for diagonalizable and Hermitian matrices.
* `householderReflector_elim_toEuclideanLin`, `householderReflector_real_target`,
  `householderQR_Q_mem_unitaryGroup`, `householderQR_R_isUpperTrapezoidal`,
  `householderQR_R_diag_nonneg`, `householderQR_mul_eq`, `householderQR_matrixCondNum_R`:
  Householder coordinate elimination, full constructive QR factorization, and condition-number
  preservation.

## References

* F. L. Bauer and C. T. Fike, "Norms and exclusion theorems", *Numer. Math.* **2** (1960),
  137–141, `doi:10.1007/bf01386217`.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, Philadelphia, PA, 1997,
  `doi:10.1137/1.9781611971446`.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, ISBN 978-1-4214-0794-4, `doi:10.56021/9781421407944`.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, Philadelphia, PA,
  2002, `doi:10.1137/1.9780898718027`.
* L. N. Trefethen and D. Bau III, *Numerical Linear Algebra*, SIAM, Philadelphia, PA, 1997,
  ISBN 978-0-89871-361-9, `doi:10.1137/1.9780898719574`.

## Tags

condition number, Neumann series, distance to singularity, Bauer–Fike, Householder reflection,
QR factorization
-/

public section

namespace PaperLib.NumericalAnalysis.LinearAlgebra

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

/-! ### Spectral-norm matrix condition number -/

section MatrixCondNum

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The spectral-norm ($\ell_2$ operator norm) condition number $\kappa_2(A) = \|A\|_2 \|A^{-1}\|_2$
of a square matrix `A : Matrix n n 𝕜` over `ℝ` or `ℂ`, defined via `Matrix.l2CondNumber`. -/
noncomputable def matrixCondNum (A : Matrix n n 𝕜) : ℝ :=
  A.l2CondNumber

/-- Definitional identity `matrixCondNum A = ‖A‖ * ‖A⁻¹‖` under the `ℓ₂` operator norm. -/
theorem matrixCondNum_def (A : Matrix n n 𝕜) : matrixCondNum A = ‖A‖ * ‖A⁻¹‖ :=
  A.l2CondNumber_def

/-- Canonical carrier bridge `matrixCondNum A = A.l2CondNumber`. -/
theorem matrixCondNum_eq_l2CondNumber (A : Matrix n n 𝕜) : matrixCondNum A = A.l2CondNumber := by
  rfl

/-- The zero matrix has condition number `0`. -/
@[simp, grind =] theorem matrixCondNum_zero : matrixCondNum (0 : Matrix n n 𝕜) = 0 :=
  Matrix.l2CondNumber_zero

/-- On a nonempty index type, the identity matrix has condition number `1`. -/
@[simp, grind =] theorem matrixCondNum_one [Nonempty n] :
    matrixCondNum (1 : Matrix n n 𝕜) = 1 :=
  Matrix.l2CondNumber_one

/-- Inversion invariance of `matrixCondNum`. -/
@[simp, grind =] theorem matrixCondNum_inv (A : Matrix n n 𝕜) :
    matrixCondNum A⁻¹ = matrixCondNum A :=
  Matrix.l2CondNumber_inv A

/-- Conjugate-transpose invariance of `matrixCondNum`. -/
@[simp, grind =] theorem matrixCondNum_conjTranspose (A : Matrix n n 𝕜) :
    matrixCondNum Aᴴ = matrixCondNum A :=
  Matrix.l2CondNumber_conjTranspose A

/-- Nonnegativity of `matrixCondNum`. -/
theorem matrixCondNum_nonneg (A : Matrix n n 𝕜) : 0 ≤ matrixCondNum A :=
  Matrix.l2CondNumber_nonneg A

/-- Every singular matrix satisfies `matrixCondNum A = 0` under Mathlib's totalized inverse. -/
theorem matrixCondNum_eq_zero_of_det_eq_zero {A : Matrix n n 𝕜} (hA : A.det = 0) :
    matrixCondNum A = 0 :=
  Matrix.l2CondNumber_eq_zero_of_det_eq_zero hA

/-- On a nonempty index type, every nonsingular matrix satisfies `1 ≤ matrixCondNum A`. -/
theorem one_le_matrixCondNum [Nonempty n] {A : Matrix n n 𝕜} (hA : IsUnit A) :
    1 ≤ matrixCondNum A :=
  Matrix.one_le_l2CondNumber hA

/-- Scaling invariance of `matrixCondNum` under nonzero scalars. -/
theorem matrixCondNum_smul_of_ne_zero (A : Matrix n n 𝕜) {c : 𝕜} (hc : c ≠ 0) :
    matrixCondNum (c • A) = matrixCondNum A :=
  Matrix.l2CondNumber_smul_of_ne_zero A hc

/-- Every nonzero scalar multiple of a unitary matrix has condition number `1`. -/
theorem matrixCondNum_smul_unitary [Nonempty n] {c : 𝕜} (hc : c ≠ 0) {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) : matrixCondNum (c • U) = 1 := by
  rw [matrixCondNum_smul_of_ne_zero U hc, matrixCondNum_eq_l2CondNumber]
  exact Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup hU

/-- Submultiplicativity `matrixCondNum (A * B) ≤ matrixCondNum A * matrixCondNum B`. -/
theorem matrixCondNum_mul_le (A B : Matrix n n 𝕜) :
    matrixCondNum (A * B) ≤ matrixCondNum A * matrixCondNum B :=
  Matrix.l2CondNumber_mul_le A B

/-- Left and right unitary invariance of `matrixCondNum`. -/
theorem matrixCondNum_unitary_mul_mul (A : Matrix n n 𝕜) {U₁ U₂ : Matrix n n 𝕜}
    (hU₁ : U₁ ∈ unitaryGroup n 𝕜) (hU₂ : U₂ ∈ unitaryGroup n 𝕜) :
    matrixCondNum (U₁ * A * U₂) = matrixCondNum A :=
  Matrix.l2CondNumber_unitary_mul_mul A hU₁ hU₂

private lemma norm_toEuclideanLin_le_opNorm_mul (M : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  have h := M.l2_opNorm_mulVec x
  have heq : (EuclideanSpace.equiv n 𝕜).symm (M *ᵥ x.ofLp) = M.toEuclideanLin x := rfl
  rwa [heq] at h

private lemma inv_toEuclideanLin_comp_self {A : Matrix n n 𝕜} (hA : IsUnit A)
    (x : EuclideanSpace 𝕜 n) : A⁻¹.toEuclideanLin (A.toEuclideanLin x) = x := by
  apply WithLp.ofLp_injective 2
  change A⁻¹ *ᵥ (A *ᵥ x.ofLp) = x.ofLp
  rw [mulVec_mulVec, nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]

private lemma mem_unitaryGroup_of_norm_toEuclideanLin_eq {U : Matrix n n 𝕜}
    (hiso : ∀ x : EuclideanSpace 𝕜 n, ‖U.toEuclideanLin x‖ = ‖x‖) :
    U ∈ unitaryGroup n 𝕜 := by
  let f : EuclideanSpace 𝕜 n →ₗᵢ[𝕜] EuclideanSpace 𝕜 n :=
    { toLinearMap := U.toEuclideanLin
      norm_map' := hiso }
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  have hinner : ⟪f (EuclideanSpace.single i 1), f (EuclideanSpace.single j 1)⟫_𝕜 =
      ⟪EuclideanSpace.single i (1 : 𝕜), EuclideanSpace.single j 1⟫_𝕜 :=
    f.inner_map_map _ _
  have hmul (k : n) : (f (EuclideanSpace.single k 1)).ofLp = fun r ↦ U r k := by
    ext r
    change (U *ᵥ (EuclideanSpace.single k (1 : 𝕜)).ofLp) r = U r k
    simp [mulVec, dotProduct, PiLp.single_apply]
  have hlhs : ⟪f (EuclideanSpace.single i 1), f (EuclideanSpace.single j 1)⟫_𝕜 =
      (Uᴴ * U) i j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, hmul i, hmul j]
    simp [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
  have hrhs : ⟪EuclideanSpace.single i (1 : 𝕜), EuclideanSpace.single j 1⟫_𝕜 =
      (1 : Matrix n n 𝕜) i j := by
    rw [EuclideanSpace.inner_single_right]
    simp [PiLp.single_apply, Matrix.one_apply, eq_comm]
  have hij : (Uᴴ * U) i j = (1 : Matrix n n 𝕜) i j := by
    rw [← hlhs, ← hrhs]
    exact hinner
  simpa [star_eq_conjTranspose] using hij

/-- **Characterization of perfectly conditioned matrices**: on a nonempty index type, a nonsingular
matrix `A : Matrix n n 𝕜` satisfies `matrixCondNum A = 1` if and only if `A` is a positive real
scalar multiple of a unitary matrix. -/
theorem matrixCondNum_eq_one_iff [Nonempty n] {A : Matrix n n 𝕜} (hA : IsUnit A) :
    matrixCondNum A = 1 ↔ ∃ c : ℝ, 0 < c ∧ ∃ U ∈ unitaryGroup n 𝕜, A = (c : 𝕜) • U := by
  constructor
  · intro hcond
    -- Step 1: Extract positivity of `‖A‖` and normalize `U := ‖A‖⁻¹ • A`.
    have hprod : ‖A‖ * ‖A⁻¹‖ = 1 := by rwa [matrixCondNum_def] at hcond
    have hA_pos : 0 < ‖A‖ := by
      by_contra hle
      rw [le_antisymm (not_lt.mp hle) (norm_nonneg A), zero_mul] at hprod
      linarith
    have hA_ne : ‖A‖ ≠ 0 := hA_pos.ne'
    have hAinv_eq : ‖A⁻¹‖ = ‖A‖⁻¹ := by
      field_simp at hprod ⊢
      linarith
    let U : Matrix n n 𝕜 := ((‖A‖⁻¹ : ℝ) : 𝕜) • A
    have hU_eq : A = ((‖A‖ : ℝ) : 𝕜) • U := by
      simp only [U, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hA_ne, RCLike.ofReal_one,
        one_smul]
    -- Step 2: Verify `‖U‖ = 1` and `‖U⁻¹‖ = 1`, forcing `U` to be an isometry.
    have hU_norm : ‖U‖ = 1 := by
      change ‖((‖A‖⁻¹ : ℝ) : 𝕜) • A‖ = 1
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hA_pos), inv_mul_cancel₀ hA_ne]
    have hU_unit : IsUnit U := by
      have hc : (((‖A‖⁻¹ : ℝ) : 𝕜)) ≠ 0 := by exact_mod_cast (inv_ne_zero hA_ne)
      rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢
      rw [Matrix.det_smul]
      exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hc)).mul hA
    have hU_inv : U⁻¹ = ((‖A‖ : ℝ) : 𝕜) • A⁻¹ := by
      have hmul : (((‖A‖ : ℝ) : 𝕜) • A⁻¹) * U = 1 := by
        simp only [U, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← RCLike.ofReal_mul,
          inv_mul_cancel₀ hA_ne, RCLike.ofReal_one, one_smul,
          nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)]
      exact Matrix.inv_eq_left_inv hmul
    have hUinv_norm : ‖U⁻¹‖ = 1 := by
      rw [hU_inv, norm_smul, RCLike.norm_ofReal, abs_of_pos hA_pos, hAinv_eq,
        mul_inv_cancel₀ hA_ne]
    have hU_mem : U ∈ unitaryGroup n 𝕜 := by
      refine mem_unitaryGroup_of_norm_toEuclideanLin_eq fun x ↦ le_antisymm ?_ ?_
      · simpa [hU_norm] using norm_toEuclideanLin_le_opNorm_mul U x
      · have hle := norm_toEuclideanLin_le_opNorm_mul U⁻¹ (U.toEuclideanLin x)
        rw [inv_toEuclideanLin_comp_self hU_unit x, hUinv_norm, one_mul] at hle
        exact hle
    exact ⟨‖A‖, hA_pos, U, hU_mem, hU_eq⟩
  · rintro ⟨c, hc, U, hU, rfl⟩
    exact matrixCondNum_smul_unitary (by exact_mod_cast hc.ne') hU

end MatrixCondNum

/-! ### Neumann-series invertibility and resolvent perturbation -/

section NeumannSeries

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma inv_add_sub_inv_eq {A ΔA : Matrix n n 𝕜} (hA : IsUnit A)
    (hadd : IsUnit (A + ΔA)) :
    (A + ΔA)⁻¹ - A⁻¹ = -(A⁻¹ * ΔA * (A + ΔA)⁻¹) := by
  have hA_det : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hadd_det : IsUnit (A + ΔA).det := (A + ΔA).isUnit_iff_isUnit_det.mp hadd
  calc
    (A + ΔA)⁻¹ - A⁻¹ = A⁻¹ * (A * (A + ΔA)⁻¹ - 1) := by
      rw [mul_sub, ← Matrix.mul_assoc, nonsing_inv_mul A hA_det, Matrix.one_mul, Matrix.mul_one]
    _ = A⁻¹ * ((A + ΔA - ΔA) * (A + ΔA)⁻¹ - 1) := by simp
    _ = A⁻¹ * (-ΔA * (A + ΔA)⁻¹) := by
      rw [sub_mul, mul_nonsing_inv (A + ΔA) hadd_det, sub_sub_cancel_left, neg_mul]
    _ = -(A⁻¹ * ΔA * (A + ΔA)⁻¹) := by simp [Matrix.mul_assoc]

private lemma neumann_partial_sum_identity {A ΔA : Matrix n n 𝕜} (hA : IsUnit A)
    (hadd : IsUnit (A + ΔA)) (N : ℕ) :
    ∑ k ∈ Finset.range N, (-(A⁻¹ * ΔA)) ^ k * A⁻¹ =
      (A + ΔA)⁻¹ - (A + ΔA)⁻¹ * A * (-(A⁻¹ * ΔA)) ^ N * A⁻¹ := by
  set B : Matrix n n 𝕜 := -(A⁻¹ * ΔA)
  have hA_det : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hadd_det : IsUnit (A + ΔA).det := (A + ΔA).isUnit_iff_isUnit_det.mp hadd
  have hAB : A * (1 - B) = A + ΔA := by
    simp only [B, sub_neg_eq_add, mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      mul_nonsing_inv A hA_det, Matrix.one_mul]
  have hgeom : (1 - B) * (∑ k ∈ Finset.range N, B ^ k) = 1 - B ^ N := by
    have hcomm : (1 - B) * (∑ k ∈ Finset.range N, B ^ k) =
        (∑ k ∈ Finset.range N, B ^ k) * (1 - B) := by
      rw [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul,
        Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_succ', ← pow_succ]
    rw [hcomm, geom_sum_mul_neg B N]
  have hmul : (A + ΔA) * (∑ k ∈ Finset.range N, B ^ k * A⁻¹) =
      1 - A * B ^ N * A⁻¹ := by
    rw [← Finset.sum_mul, ← hAB, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - B), hgeom,
      Matrix.mul_assoc, sub_mul, Matrix.one_mul, mul_sub, mul_nonsing_inv A hA_det,
      ← Matrix.mul_assoc]
  calc
    ∑ k ∈ Finset.range N, B ^ k * A⁻¹ =
        (A + ΔA)⁻¹ * ((A + ΔA) * (∑ k ∈ Finset.range N, B ^ k * A⁻¹)) := by
      rw [← Matrix.mul_assoc, nonsing_inv_mul (A + ΔA) hadd_det, Matrix.one_mul]
    _ = (A + ΔA)⁻¹ * (1 - A * B ^ N * A⁻¹) := by rw [hmul]
    _ = (A + ΔA)⁻¹ - (A + ΔA)⁻¹ * A * B ^ N * A⁻¹ := by
      rw [mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- **Neumann-series invertibility and norm bound**: if `A` is nonsingular and
`‖A⁻¹‖ * ‖ΔA‖ < 1`, then `A + ΔA` is nonsingular, its inverse is given by the convergent
Neumann series `∑' k, (-(A⁻¹ * ΔA)) ^ k * A⁻¹`, and
`‖(A + ΔA)⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖ΔA‖)`. -/
theorem neumann_series_inv_add {A ΔA : Matrix n n 𝕜} (hA : IsUnit A)
    (hΔA : ‖A⁻¹‖ * ‖ΔA‖ < 1) :
    IsUnit (A + ΔA) ∧
      HasSum (fun k : ℕ ↦ (-(A⁻¹ * ΔA)) ^ k * A⁻¹) (A + ΔA)⁻¹ ∧
      ‖(A + ΔA)⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖ΔA‖) := by
  obtain ⟨hadd, hnorm_inv⟩ := Matrix.isUnit_add_and_l2_opNorm_inv_le hA hΔA
  refine ⟨hadd, ?_, hnorm_inv⟩
  -- Step 1: Establish geometric summability of `(-A⁻¹ ΔA)^k A⁻¹`.
  set B : Matrix n n 𝕜 := -(A⁻¹ * ΔA)
  have hB_lt : ‖B‖ < 1 := by
    rw [norm_neg]
    exact (norm_mul_le A⁻¹ ΔA).trans_lt hΔA
  have hsumm : Summable (fun k : ℕ ↦ B ^ k * A⁻¹) := by
    have hgeom : Summable (fun k : ℕ ↦ ‖B‖ ^ k * ‖A⁻¹‖) :=
      (summable_geometric_of_lt_one (norm_nonneg B) hB_lt).mul_right ‖A⁻¹‖
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ ‖B‖ ^ k * ‖A⁻¹‖) hgeom fun k ↦ ?_
    calc
      ‖B ^ k * A⁻¹‖ ≤ ‖B ^ k‖ * ‖A⁻¹‖ := norm_mul_le _ _
      _ ≤ ‖B‖ ^ k * ‖A⁻¹‖ := by
        gcongr
        rcases k with _ | k
        · simpa using (Matrix.l2_opNorm_one_le (n := n) (𝕜 := 𝕜))
        · exact norm_pow_le' B (Nat.succ_pos k)
  -- Step 2: Show the partial-sum remainder vanishes and identify the limit with `(A + ΔA)⁻¹`.
  have htend_rem : Filter.Tendsto (fun N : ℕ ↦ (A + ΔA)⁻¹ * A * B ^ N * A⁻¹)
      Filter.atTop (nhds 0) := by
    have hBN : Filter.Tendsto (fun N : ℕ ↦ B ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hB_lt
    have hmul := (hBN.const_mul ((A + ΔA)⁻¹ * A)).mul_const A⁻¹
    simpa [Matrix.mul_assoc] using hmul
  have htend_part : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, B ^ k * A⁻¹)
      Filter.atTop (nhds (A + ΔA)⁻¹) := by
    have hsub : Filter.Tendsto
        (fun N : ℕ ↦ (A + ΔA)⁻¹ - (A + ΔA)⁻¹ * A * B ^ N * A⁻¹)
        Filter.atTop (nhds ((A + ΔA)⁻¹ - 0)) :=
      tendsto_const_nhds.sub htend_rem
    have hsub' : Filter.Tendsto
        (fun N : ℕ ↦ (A + ΔA)⁻¹ - (A + ΔA)⁻¹ * A * B ^ N * A⁻¹)
        Filter.atTop (nhds (A + ΔA)⁻¹) := by
      simpa using hsub
    refine hsub'.congr fun N ↦ ?_
    exact (neumann_partial_sum_identity hA hadd N).symm
  have heq : (∑' k : ℕ, B ^ k * A⁻¹) = (A + ΔA)⁻¹ :=
    tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat htend_part
  exact heq ▸ hsumm.hasSum

/-- **Resolvent perturbation bound**: if `A` is nonsingular and `‖A⁻¹‖ * ‖ΔA‖ < 1`, then
`‖(A + ΔA)⁻¹ - A⁻¹‖ ≤ ‖A⁻¹‖ ^ 2 * ‖ΔA‖ / (1 - ‖A⁻¹‖ * ‖ΔA‖)`. -/
theorem norm_inv_add_sub_inv_le {A ΔA : Matrix n n 𝕜} (hA : IsUnit A)
    (hΔA : ‖A⁻¹‖ * ‖ΔA‖ < 1) :
    ‖(A + ΔA)⁻¹ - A⁻¹‖ ≤ ‖A⁻¹‖ ^ 2 * ‖ΔA‖ / (1 - ‖A⁻¹‖ * ‖ΔA‖) := by
  obtain ⟨hadd, -, hnorm_inv⟩ := neumann_series_inv_add hA hΔA
  rw [inv_add_sub_inv_eq hA hadd, norm_neg]
  calc
    ‖A⁻¹ * ΔA * (A + ΔA)⁻¹‖ ≤ ‖A⁻¹ * ΔA‖ * ‖(A + ΔA)⁻¹‖ := norm_mul_le _ _
    _ ≤ (‖A⁻¹‖ * ‖ΔA‖) * ‖(A + ΔA)⁻¹‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (‖A⁻¹‖ * ‖ΔA‖) * (‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖ΔA‖)) :=
      mul_le_mul_of_nonneg_left hnorm_inv (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖A⁻¹‖ ^ 2 * ‖ΔA‖ / (1 - ‖A⁻¹‖ * ‖ΔA‖) := by ring

end NeumannSeries

/-! ### Gastinel–Kahan–Eckart–Young distance to singularity -/

section DistToSingular

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The spectral-norm distance from `A : Matrix n n 𝕜` to the set of singular matrices:
`inf { ‖E‖₂ : det (A + E) = 0 }`. -/
noncomputable def distToSingular (A : Matrix n n 𝕜) : ℝ :=
  sInf ((fun E : Matrix n n 𝕜 ↦ ‖E‖) '' {E : Matrix n n 𝕜 | (A + E).det = 0})

/-- Definitional expansion of `distToSingular`. -/
theorem distToSingular_def (A : Matrix n n 𝕜) :
    distToSingular A =
      sInf ((fun E : Matrix n n 𝕜 ↦ ‖E‖) '' {E : Matrix n n 𝕜 | (A + E).det = 0}) := by
  rfl

/-- Nonnegativity of `distToSingular`. -/
theorem distToSingular_nonneg (A : Matrix n n 𝕜) : 0 ≤ distToSingular A := by
  rw [distToSingular_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, hE⟩ ↦ hE ▸ norm_nonneg _

/-- Every singular matrix has zero distance to singularity. -/
theorem distToSingular_eq_zero_of_det_eq_zero {A : Matrix n n 𝕜} (hA : A.det = 0) :
    distToSingular A = 0 := by
  refine le_antisymm ?_ (distToSingular_nonneg A)
  rw [distToSingular_def]
  refine csInf_le ⟨0, fun _ ⟨_, _, hE⟩ ↦ hE ▸ norm_nonneg _⟩ ?_
  exact ⟨0, by simpa using hA, norm_zero⟩

/-- On a nonempty index type, the set of perturbation norms making `A + E` singular has least
element `‖A⁻¹‖⁻¹`. -/
theorem isLeast_distToSingular [Nonempty n] {A : Matrix n n 𝕜} (hA : IsUnit A) :
    IsLeast ((fun E : Matrix n n 𝕜 ↦ ‖E‖) '' {E : Matrix n n 𝕜 | (A + E).det = 0}) ‖A⁻¹‖⁻¹ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨E, -, hdet, hnorm, -⟩ :=
      Matrix.exists_rank_le_one_det_add_eq_zero_and_l2_opNorm_eq hA
    exact ⟨E, hdet, hnorm⟩
  · rintro _ ⟨E, hdet, rfl⟩
    exact Matrix.inv_l2_opNorm_inv_le_of_det_add_eq_zero hA hdet

/-- **Gastinel–Kahan–Eckart–Young theorem**: for nonsingular `A : Matrix n n 𝕜` on a nonempty
index type, `distToSingular A = ‖A⁻¹‖⁻¹`. -/
theorem eckart_young_gastinel_distToSingular [Nonempty n] {A : Matrix n n 𝕜} (hA : IsUnit A) :
    distToSingular A = ‖A⁻¹‖⁻¹ :=
  (isLeast_distToSingular hA).csInf_eq

/-- **Reciprocal condition number characterization**: for nonsingular `A : Matrix n n 𝕜` on a
nonempty index type, the relative distance to singularity equals `(matrixCondNum A)⁻¹`. -/
theorem distToSingular_div_norm_eq_inv_matrixCondNum [Nonempty n] {A : Matrix n n 𝕜}
    (hA : IsUnit A) : distToSingular A / ‖A‖ = (matrixCondNum A)⁻¹ := by
  rw [eckart_young_gastinel_distToSingular hA, matrixCondNum_def, div_eq_mul_inv, mul_inv,
    mul_comm]

/-- **Rank-at-most-one attainment of distance to singularity**: for nonsingular `A : Matrix n n 𝕜`
on a nonempty index type, there exists `E` of rank at most `1` with `(A + E).det = 0` and
`‖E‖ = distToSingular A`. -/
theorem exists_rank_le_one_distToSingular [Nonempty n] {A : Matrix n n 𝕜} (hA : IsUnit A) :
    ∃ E : Matrix n n 𝕜, E.rank ≤ 1 ∧ (A + E).det = 0 ∧ ‖E‖ = distToSingular A := by
  obtain ⟨E, hrank, hdet, hnorm, -⟩ :=
    Matrix.exists_rank_le_one_det_add_eq_zero_and_l2_opNorm_eq hA
  exact ⟨E, hrank, hdet, hnorm.trans (eckart_young_gastinel_distToSingular hA).symm⟩

end DistToSingular

/-! ### Simultaneous `(ΔA, Δb)` linear-system forward perturbation bounds -/

section LinearSystemPerturbation

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma norm_pos_of_isUnit [Nonempty n] {A : Matrix n n 𝕜} (hA : IsUnit A) : 0 < ‖A‖ := by
  have h1le : 1 ≤ ‖A‖ * ‖A⁻¹‖ := A.l2CondNumber_def ▸ Matrix.one_le_l2CondNumber hA
  by_contra hle
  rw [le_antisymm (not_lt.mp hle) (norm_nonneg A), zero_mul] at h1le
  linarith

private lemma l2CondNumber_mul_lt_norm_of_cond_lt [Nonempty n] {A ΔA : Matrix n n 𝕜}
    (hA : IsUnit A) (hcond : matrixCondNum A * (‖ΔA‖ / ‖A‖) < 1) :
    A.l2CondNumber * ‖ΔA‖ < ‖A‖ := by
  have hA_pos : 0 < ‖A‖ := norm_pos_of_isUnit hA
  rw [matrixCondNum_eq_l2CondNumber, mul_div_assoc', div_lt_one hA_pos] at hcond
  exact hcond

/-- **Simultaneous `(ΔA, Δb)` linear-system forward perturbation bound**: if `A` is nonsingular,
`A x = b ≠ 0`, `matrixCondNum A * (‖ΔA‖ / ‖A‖) < 1`, and `(A + ΔA) (x + Δx) = b + Δb`, then
`‖Δx‖ / ‖x‖ ≤ (matrixCondNum A / (1 - matrixCondNum A * (‖ΔA‖ / ‖A‖))) *`
`(‖ΔA‖ / ‖A‖ + ‖Δb‖ / ‖b‖)`. -/
theorem linearSystem_perturbation_bound [Nonempty n] {A ΔA : Matrix n n 𝕜} (hA : IsUnit A)
    {x b Δx Δb : EuclideanSpace 𝕜 n} (hAx : A.toEuclideanLin x = b) (hb : b ≠ 0)
    (hcond : matrixCondNum A * (‖ΔA‖ / ‖A‖) < 1)
    (hpert : (A + ΔA).toEuclideanLin (x + Δx) = b + Δb) :
    ‖Δx‖ / ‖x‖ ≤
      (matrixCondNum A / (1 - matrixCondNum A * (‖ΔA‖ / ‖A‖))) *
        (‖ΔA‖ / ‖A‖ + ‖Δb‖ / ‖b‖) := by
  have hcond_lt := l2CondNumber_mul_lt_norm_of_cond_lt hA hcond
  simpa only [matrixCondNum_eq_l2CondNumber] using
    (Matrix.div_norm_perturbation_le_l2CondNumber hA hAx hb hcond_lt hpert).2

/-- **Existence, uniqueness, and forward sensitivity bound for perturbed linear systems**:
under `matrixCondNum A * (‖ΔA‖ / ‖A‖) < 1`, the perturbed system `(A + ΔA)(x + Δx) = b + Δb`
is nonsingular and admits a unique solution perturbation `Δx` obeying the relative bound. -/
theorem linearSystem_perturbation_existsUnique [Nonempty n] {A ΔA : Matrix n n 𝕜} (hA : IsUnit A)
    {x b : EuclideanSpace 𝕜 n} (hAx : A.toEuclideanLin x = b) (hb : b ≠ 0)
    (hcond : matrixCondNum A * (‖ΔA‖ / ‖A‖) < 1) (Δb : EuclideanSpace 𝕜 n) :
    IsUnit (A + ΔA) ∧
      ∃! Δx : EuclideanSpace 𝕜 n,
        (A + ΔA).toEuclideanLin (x + Δx) = b + Δb ∧
          ‖Δx‖ / ‖x‖ ≤
            (matrixCondNum A / (1 - matrixCondNum A * (‖ΔA‖ / ‖A‖))) *
              (‖ΔA‖ / ‖A‖ + ‖Δb‖ / ‖b‖) := by
  have hcond_lt := l2CondNumber_mul_lt_norm_of_cond_lt hA hcond
  obtain ⟨hunit, -, huniq⟩ :=
    Matrix.existsUnique_add_perturbation_and_div_norm_le_l2CondNumber hA hAx hb hcond_lt Δb
  exact ⟨hunit, by simpa only [matrixCondNum_eq_l2CondNumber] using huniq⟩

/-- **Right-hand-side linear-system perturbation bound (`ΔA = 0`)**: if `A` is nonsingular,
`A x = b ≠ 0`, and `A (x + Δx) = b + Δb`, then `‖Δx‖ / ‖x‖ ≤ matrixCondNum A * (‖Δb‖ / ‖b‖)`. -/
theorem linearSystem_perturbation_rhs_only [Nonempty n] {A : Matrix n n 𝕜} (hA : IsUnit A)
    {x b Δx Δb : EuclideanSpace 𝕜 n} (hAx : A.toEuclideanLin x = b) (hb : b ≠ 0)
    (hpert : A.toEuclideanLin (x + Δx) = b + Δb) :
    ‖Δx‖ / ‖x‖ ≤ matrixCondNum A * (‖Δb‖ / ‖b‖) := by
  have hbound := linearSystem_perturbation_bound (ΔA := (0 : Matrix n n 𝕜)) hA hAx hb
    (by simp) (by simpa using hpert)
  simpa using hbound

end LinearSystemPerturbation

/-! ### Bauer–Fike eigenvalue perturbation theorem -/

section BauerFike

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Bauer–Fike eigenvalue perturbation theorem (`HasEigenvalue` existential form)**: if
`A = V * diagonal d * V⁻¹` with `IsUnit V` and `μ` is an eigenvalue of `A + E`, then there
exists `i : n` with `‖μ - d i‖ ≤ matrixCondNum V * ‖E‖`. -/
theorem bauer_fike_eigenvalue_exists {A V E : Matrix n n 𝕜} {d : n → 𝕜} (hV : IsUnit V)
    (hA : A = V * Matrix.diagonal d * V⁻¹) {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A + E)) μ) :
    ∃ i : n, ‖μ - d i‖ ≤ matrixCondNum V * ‖E‖ :=
  Matrix.exists_norm_sub_le_l2CondNumber_mul_of_hasEigenvalue hV hA hμ

/-- **Bauer–Fike eigenvalue perturbation theorem (`mulVec` eigenvector form)**: if
`A = V * diagonal d * V⁻¹` with `IsUnit V` and `(A + E) *ᵥ x = μ • x` with `x ≠ 0`, then there
exists `i : n` with `‖μ - d i‖ ≤ matrixCondNum V * ‖E‖`. -/
theorem bauer_fike_eigenvalue_exists_of_mulVec {A V E : Matrix n n 𝕜} {d : n → 𝕜} (hV : IsUnit V)
    (hA : A = V * Matrix.diagonal d * V⁻¹) {x : n → 𝕜} {μ : 𝕜}
    (hEx : (A + E) *ᵥ x = μ • x) (hx : x ≠ 0) :
    ∃ i : n, ‖μ - d i‖ ≤ matrixCondNum V * ‖E‖ :=
  Matrix.exists_norm_sub_le_l2CondNumber_mul_of_mulVec_eq_smul hV hA hEx hx

/-- **Bauer–Fike eigenvalue perturbation theorem (minimum distance form)**: for any nonempty
index type, if `A = V * diagonal d * V⁻¹` with `IsUnit V` and `μ` is an eigenvalue of `A + E`,
then `min_i ‖μ - d i‖ ≤ matrixCondNum V * ‖E‖`. -/
theorem bauer_fike_eigenvalue [Nonempty n] {A V E : Matrix n n 𝕜} {d : n → 𝕜} (hV : IsUnit V)
    (hA : A = V * Matrix.diagonal d * V⁻¹) {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A + E)) μ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i : n ↦ ‖μ - d i‖) ≤
      matrixCondNum V * ‖E‖ := by
  obtain ⟨i, hi⟩ := bauer_fike_eigenvalue_exists hV hA hμ
  exact (Finset.inf'_le (f := fun j : n ↦ ‖μ - d j‖) (Finset.mem_univ i)).trans hi

/-- **Bauer–Fike specialization for Hermitian matrices**: if `A : Matrix n n 𝕜` is Hermitian and
`μ` is an eigenvalue of `A + E`, then the distance from `μ` to the spectrum of `A` is bounded by
`‖E‖`. -/
theorem bauer_fike_eigenvalue_of_isHermitian [Nonempty n] {A E : Matrix n n 𝕜}
    (hA : A.IsHermitian) {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A + E)) μ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i : n ↦ ‖μ - (hA.eigenvalues i : 𝕜)‖) ≤ ‖E‖ := by
  let U : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜)
  have hU_mem : U ∈ unitaryGroup n 𝕜 := hA.eigenvectorUnitary.2
  have hU_inv : U⁻¹ = star U := Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp hU_mem)
  have hspec : A = U * Matrix.diagonal (fun i : n ↦ (hA.eigenvalues i : 𝕜)) * U⁻¹ := by
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, hU_inv, Function.comp_def] using hs
  obtain ⟨i, hi⟩ :=
    Matrix.exists_norm_sub_le_l2_opNorm_of_mem_unitaryGroup_of_hasEigenvalue hU_mem hspec hμ
  exact (Finset.inf'_le (f := fun j : n ↦ ‖μ - (hA.eigenvalues j : 𝕜)‖)
    (Finset.mem_univ i)).trans hi

end BauerFike

/-! ### Householder reflectors and constructive Householder QR factorization -/

section HouseholderReflector

variable {I 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]

/-- The Householder reflector $H(v) = I - \frac{2}{\|v\|_2^2} v v^*$ for $v \neq 0$, and $I$ for
$v = 0$, defined via `Matrix.householder`. -/
noncomputable def householderReflector (v : EuclideanSpace 𝕜 I) : Matrix I I 𝕜 :=
  Matrix.householder v

/-- Definitional expansion of `householderReflector`. -/
theorem householderReflector_def (v : EuclideanSpace 𝕜 I) :
    householderReflector v =
      if v = 0 then 1 else 1 - (2 / ‖v‖ ^ 2 : ℝ) • Matrix.vecMulVec v.ofLp (star v.ofLp) :=
  Matrix.householder_def v

/-- Canonical carrier bridge `householderReflector v = Matrix.householder v`. -/
theorem householderReflector_eq_householder (v : EuclideanSpace 𝕜 I) :
    householderReflector v = Matrix.householder v := by
  rfl

/-- At `v = 0`, the Householder reflector is the identity matrix. -/
@[simp, grind =] theorem householderReflector_zero :
    householderReflector (0 : EuclideanSpace 𝕜 I) = 1 :=
  Matrix.householder_zero

/-- Formula for `householderReflector v` when `v ≠ 0`. -/
theorem householderReflector_of_ne_zero {v : EuclideanSpace 𝕜 I} (hv : v ≠ 0) :
    householderReflector v = 1 - (2 / ‖v‖ ^ 2 : ℝ) • Matrix.vecMulVec v.ofLp (star v.ofLp) :=
  Matrix.householder_of_ne_zero hv

/-- Every Householder reflector is Hermitian. -/
theorem householderReflector_isHermitian (v : EuclideanSpace 𝕜 I) :
    (householderReflector v).IsHermitian :=
  Matrix.isHermitian_householder v

/-- Every Householder reflector equals its conjugate transpose. -/
@[simp, grind =] theorem householderReflector_conjTranspose (v : EuclideanSpace 𝕜 I) :
    (householderReflector v)ᴴ = householderReflector v :=
  Matrix.conjTranspose_householder v

/-- Every Householder reflector belongs to the unitary group. -/
theorem householderReflector_mem_unitaryGroup (v : EuclideanSpace 𝕜 I) :
    householderReflector v ∈ unitaryGroup I 𝕜 :=
  Matrix.householder_mem_unitaryGroup v

/-- Every Householder reflector is involutive (`H * H = 1`). -/
@[simp, grind =] theorem householderReflector_involutive (v : EuclideanSpace 𝕜 I) :
    householderReflector v * householderReflector v = 1 :=
  Matrix.householder_mul_self v

/-- On a nonempty index type, every Householder reflector has spectral condition number `1`. -/
@[simp, grind =] theorem householderReflector_matrixCondNum [Nonempty I]
    (v : EuclideanSpace 𝕜 I) : matrixCondNum (householderReflector v) = 1 := by
  rw [matrixCondNum_eq_l2CondNumber]
  exact Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup (householderReflector_mem_unitaryGroup v)

/-- **Householder elimination action over `RCLike 𝕜`**: applying `householderReflector` formed
from `Matrix.householderElimVec k x` sends `x` to `Matrix.householderTarget k x • e_k`. -/
theorem householderReflector_elim_toEuclideanLin (k : I) (x : EuclideanSpace 𝕜 I) :
    (householderReflector (Matrix.householderElimVec k x)).toEuclideanLin x =
      Matrix.householderTarget k x • EuclideanSpace.single k 1 :=
  Matrix.householder_householderElimVec_toEuclideanLin k x

end HouseholderReflector

section RealHouseholderTarget

/-- **Real Householder reflection to the first coordinate axis**: for
`x : EuclideanSpace ℝ (Fin (m + 1))`, taking `s = 1` if `0 ≤ x₀` and `s = -1` otherwise, and
`v = x + (s * ‖x‖) • e₀`, the reflector `householderReflector v` maps `x` to
`(-s * ‖x‖) • e₀`, and when `x₀ ≠ 0` we have `s = Real.sign x₀`. -/
theorem householderReflector_real_target {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    let s : ℝ := if 0 ≤ x.ofLp 0 then 1 else -1
    let v : EuclideanSpace ℝ (Fin (m + 1)) := x + (s * ‖x‖) • EuclideanSpace.single 0 1
    (householderReflector v).toEuclideanLin x = (-s * ‖x‖) • EuclideanSpace.single 0 1 ∧
      (x.ofLp 0 ≠ 0 → s = Real.sign (x.ofLp 0)) := by
  dsimp only
  set s : ℝ := if 0 ≤ x.ofLp 0 then 1 else -1
  have hs_phase : Matrix.householderPhase (x.ofLp 0) = s := by
    rw [Matrix.householderPhase_def]
    by_cases h0 : x.ofLp 0 = 0
    · simp [s, h0]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · have hnot : ¬ 0 ≤ x.ofLp 0 := not_le.mpr hlt
        rw [show s = -1 from ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, abs_of_neg hlt]
        field_simp [h0]
      · rw [show s = 1 from ite_eq_left_iff.mpr fun h ↦ absurd hgt.le h]
        simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, abs_of_pos hgt]
        field_simp [h0]
  have htarget : Matrix.householderTarget 0 x = -s * ‖x‖ := by
    rw [Matrix.householderTarget_def, hs_phase]
    simp
  have helim : Matrix.householderElimVec 0 x =
      x + (s * ‖x‖) • EuclideanSpace.single 0 1 := by
    rw [Matrix.householderElimVec_def, htarget, neg_mul, neg_smul, sub_neg_eq_add]
  refine ⟨?_, ?_⟩
  · rw [← helim, ← htarget]
    exact householderReflector_elim_toEuclideanLin 0 x
  · intro h0
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · rw [Real.sign_of_neg hlt]
      simp [s, not_le.mpr hlt]
    · rw [Real.sign_of_pos hgt]
      simp [s, hgt.le]

end RealHouseholderTarget

section ConstructiveHouseholderQR

variable {𝕜 : Type*} [RCLike 𝕜]

private def liftBlockUnitary {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U i' j') j) i

@[simp] private lemma liftBlockUnitary_zero_zero {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜) :
    liftBlockUnitary U 0 0 = 1 := rfl

@[simp] private lemma liftBlockUnitary_zero_succ {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜)
    (j : Fin m) : liftBlockUnitary U 0 j.succ = 0 := rfl

@[simp] private lemma liftBlockUnitary_succ_zero {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜)
    (i : Fin m) : liftBlockUnitary U i.succ 0 = 0 := rfl

@[simp] private lemma liftBlockUnitary_succ_succ {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜)
    (i j : Fin m) : liftBlockUnitary U i.succ j.succ = U i j := rfl

private lemma liftBlockUnitary_conjTranspose {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜) :
    (liftBlockUnitary U)ᴴ = liftBlockUnitary Uᴴ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

private lemma liftBlockUnitary_mul {m : ℕ} (U V : Matrix (Fin m) (Fin m) 𝕜) :
    liftBlockUnitary U * liftBlockUnitary V = liftBlockUnitary (U * V) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]

private lemma liftBlockUnitary_one {m : ℕ} :
    liftBlockUnitary (1 : Matrix (Fin m) (Fin m) 𝕜) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma liftBlockUnitary_mem_unitaryGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) 𝕜}
    (hU : U ∈ unitaryGroup (Fin m) 𝕜) :
    liftBlockUnitary U ∈ unitaryGroup (Fin (m + 1)) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, liftBlockUnitary_conjTranspose,
    liftBlockUnitary_mul, ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU,
    liftBlockUnitary_one]

private noncomputable def householderStepUnitary {m : ℕ} (x : Fin (m + 1) → 𝕜) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  let xL : EuclideanSpace 𝕜 (Fin (m + 1)) := WithLp.toLp 2 x
  let H := householderReflector (Matrix.householderElimVec 0 xL)
  let ω := -Matrix.householderPhase (x 0)
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := Matrix.diagonal (Fin.cases ω (fun _ ↦ 1))
  H * D

private lemma star_neg_householderPhase_mul_self (z : 𝕜) :
    (starRingEnd 𝕜) (-Matrix.householderPhase z) * (-Matrix.householderPhase z) = 1 := by
  have hnorm : ‖-Matrix.householderPhase z‖ = 1 := by simp
  rw [RCLike.conj_mul]
  exact_mod_cast (show ‖-Matrix.householderPhase z‖ ^ 2 = 1 by rw [hnorm, one_pow])

private lemma householderStepUnitary_mem_unitaryGroup {m : ℕ} (x : Fin (m + 1) → 𝕜) :
    householderStepUnitary x ∈ unitaryGroup (Fin (m + 1)) 𝕜 := by
  unfold householderStepUnitary
  dsimp only
  let ω : 𝕜 := -Matrix.householderPhase (x 0)
  have hω_unit : (starRingEnd 𝕜) ω * ω = 1 := star_neg_householderPhase_mul_self (x 0)
  have hD_mem : Matrix.diagonal (Fin.cases ω (fun _ ↦ (1 : 𝕜))) ∈
      unitaryGroup (Fin (m + 1)) 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin (m + 1)) (α := 𝕜) with i
    cases i using Fin.cases <;> simp [hω_unit]
  exact Submonoid.mul_mem _ (householderReflector_mem_unitaryGroup _) hD_mem

private lemma householderStepUnitary_conjTranspose_mulVec {m : ℕ} (x : Fin (m + 1) → 𝕜) :
    (householderStepUnitary x)ᴴ *ᵥ x = (‖WithLp.toLp 2 x‖ : 𝕜) • Pi.single 0 1 := by
  unfold householderStepUnitary
  dsimp only
  let xL : EuclideanSpace 𝕜 (Fin (m + 1)) := WithLp.toLp 2 x
  let H := householderReflector (Matrix.householderElimVec 0 xL)
  let ω : 𝕜 := -Matrix.householderPhase (x 0)
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := Matrix.diagonal (Fin.cases ω (fun _ ↦ 1))
  have hω_unit : (starRingEnd 𝕜) ω * ω = 1 := star_neg_householderPhase_mul_self (x 0)
  change (H * D)ᴴ *ᵥ x = (‖xL‖ : 𝕜) • Pi.single 0 1
  rw [Matrix.conjTranspose_mul, householderReflector_conjTranspose, ← Matrix.mulVec_mulVec]
  have hHx : H *ᵥ x = (ω * (‖xL‖ : 𝕜)) • Pi.single 0 1 := by
    have h0 := congrArg WithLp.ofLp (householderReflector_elim_toEuclideanLin 0 xL)
    simpa [H, xL, ω, Matrix.toLpLin_apply, Matrix.householderTarget_def] using h0
  rw [hHx]
  ext i
  cases i using Fin.cases
  · simp only [D, Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal, Pi.star_apply,
      Fin.cases_zero, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, RCLike.star_def,
      ← mul_assoc, hω_unit, one_mul]
  · simp [D, Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal]

/-- **Constructive Householder QR factorization**: recursively builds `(Q, R)` for any
`A : Matrix (Fin m) (Fin n) 𝕜` by applying a Householder reflector and phase diagonal to each
leading column so that `Q ∈ unitaryGroup (Fin m) 𝕜`, `R` is upper trapezoidal with nonnegative
real diagonal entries, and `A = Q * R`. -/
noncomputable def householderQR :
    {m n : ℕ} → Matrix (Fin m) (Fin n) 𝕜 →
      Matrix (Fin m) (Fin m) 𝕜 × Matrix (Fin m) (Fin n) 𝕜
  | _, 0, A => (1, A)
  | 0, _ + 1, A => (1, A)
  | _ + 1, _ + 1, A =>
    let U₀ := householderStepUnitary (fun i ↦ A i 0)
    let M := U₀ᴴ * A
    let B₁ := Matrix.of fun i j ↦ M i.succ j.succ
    let qr₁ := householderQR B₁
    let Q := U₀ * liftBlockUnitary qr₁.1
    (Q, Qᴴ * A)

private lemma householderQR_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    (householderQR A).1 ∈ unitaryGroup (Fin m) 𝕜 ∧
      (householderQR A).2.IsUpperTrapezoidal ∧
      (∀ i : Fin m, ∀ j : Fin n, (i : ℕ) = (j : ℕ) → 0 ≤ (householderQR A).2 i j) ∧
      A = (householderQR A).1 * (householderQR A).2 := by
  induction n generalizing m with
  | zero =>
    refine ⟨by simp [householderQR], ?_, ?_, ?_⟩
    · rw [Matrix.isUpperTrapezoidal_iff]; intro _ j; exact Fin.elim0 j
    · intro _ j; exact Fin.elim0 j
    · simp [householderQR]
  | succ n ih =>
    cases m with
    | zero =>
      refine ⟨by simp [householderQR], ?_, ?_, ?_⟩
      · rw [Matrix.isUpperTrapezoidal_iff]; intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
      · simp [householderQR]
    | succ m =>
      -- Step 1: Form leading step `U₀`, trailing block `B₁`, and recursive QR `(Q₁, R₁)`.
      let U₀ := householderStepUnitary (fun i ↦ A i 0)
      let M := U₀ᴴ * A
      let B₁ : Matrix (Fin m) (Fin n) 𝕜 := Matrix.of fun i j ↦ M i.succ j.succ
      let Q₁ : Matrix (Fin m) (Fin m) 𝕜 := (householderQR B₁).1
      let R₁ : Matrix (Fin m) (Fin n) 𝕜 := (householderQR B₁).2
      obtain ⟨hQ₁, hR₁_trap, hR₁_diag, hB₁⟩ := ih B₁
      change Q₁ ∈ unitaryGroup (Fin m) 𝕜 at hQ₁
      change R₁.IsUpperTrapezoidal at hR₁_trap
      change ∀ i : Fin m, ∀ j : Fin n, (i : ℕ) = (j : ℕ) → 0 ≤ R₁ i j at hR₁_diag
      change B₁ = Q₁ * R₁ at hB₁
      -- Step 2: Assemble `Q = U₀ * diag(1, Q₁)` and `R = Qᴴ * A` and compute block entries of `R`.
      let Q := U₀ * liftBlockUnitary Q₁
      let R := Qᴴ * A
      have hqr_eq : householderQR A = (Q, R) := rfl
      have hU₀ : U₀ ∈ unitaryGroup (Fin (m + 1)) 𝕜 :=
        householderStepUnitary_mem_unitaryGroup (fun i ↦ A i 0)
      have hQ : Q ∈ unitaryGroup (Fin (m + 1)) 𝕜 :=
        Submonoid.mul_mem _ hU₀ (liftBlockUnitary_mem_unitaryGroup hQ₁)
      have hR_eq : R = (liftBlockUnitary Q₁)ᴴ * M := by
        simp [R, Q, M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have hU₀_col := householderStepUnitary_conjTranspose_mulVec (fun i ↦ A i 0)
      have hM_col0 : ∀ i : Fin (m + 1), M i 0 =
          ((‖WithLp.toLp 2 (fun k ↦ A k 0)‖ : 𝕜) • Pi.single (0 : Fin (m + 1)) (1 : 𝕜)) i :=
        fun i ↦ by simpa [M, mulVec, dotProduct, Matrix.mul_apply] using congrFun hU₀_col i
      have hR_00 : R 0 0 = (‖WithLp.toLp 2 (fun k ↦ A k 0)‖ : 𝕜) := by
        rw [hR_eq, liftBlockUnitary_conjTranspose, Matrix.mul_apply, Fin.sum_univ_succ]
        simp [hM_col0]
      have hR_succ_0 : ∀ i : Fin m, R i.succ 0 = 0 := fun i ↦ by
        rw [hR_eq, liftBlockUnitary_conjTranspose, Matrix.mul_apply, Fin.sum_univ_succ]
        simp [hM_col0]
      have hR_succ_succ : ∀ (i : Fin m) (j : Fin n), R i.succ j.succ = R₁ i j := fun i j ↦ by
        have hQ₁R₁ : Q₁ᴴ * B₁ = R₁ := by
          rw [hB₁, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
            Matrix.mem_unitaryGroup_iff'.mp hQ₁, Matrix.one_mul]
        rw [← hQ₁R₁, hR_eq, liftBlockUnitary_conjTranspose, Matrix.mul_apply, Fin.sum_univ_succ]
        simp [B₁, Matrix.mul_apply]
      -- Step 3: Verify upper-trapezoidal form, nonnegative diagonal, and `A = Q * R`.
      rw [hqr_eq]
      dsimp only
      refine ⟨hQ, ?_, ?_, ?_⟩
      · rw [Matrix.isUpperTrapezoidal_iff]
        intro i j hji
        cases i using Fin.cases with
        | zero => simp at hji
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact hR_succ_0 i'
          | succ j' =>
            rw [hR_succ_succ]
            exact Matrix.isUpperTrapezoidal_iff.mp hR₁_trap i' j' (Nat.succ_lt_succ_iff.mp hji)
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero =>
            rw [hR_00]
            exact RCLike.ofReal_nonneg.mpr (norm_nonneg _)
          | succ _ => simp at hij
        | succ i' =>
          cases j using Fin.cases with
          | zero => simp at hij
          | succ j' =>
            rw [hR_succ_succ]
            exact hR₁_diag i' j' (Nat.succ.inj hij)
      · dsimp only [R]
        rw [← Matrix.mul_assoc, ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hQ,
          Matrix.one_mul]

/-- The `Q` factor produced by `householderQR` belongs to `unitaryGroup (Fin m) 𝕜`. -/
theorem householderQR_Q_mem_unitaryGroup {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    (householderQR A).1 ∈ unitaryGroup (Fin m) 𝕜 :=
  (householderQR_spec A).1

/-- The `R` factor produced by `householderQR` is upper trapezoidal. -/
theorem householderQR_R_isUpperTrapezoidal {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    (householderQR A).2.IsUpperTrapezoidal :=
  (householderQR_spec A).2.1

/-- Every diagonal entry of the `R` factor produced by `householderQR` is a nonnegative real
number. -/
theorem householderQR_R_diag_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜)
    (i : Fin m) (j : Fin n) (hij : (i : ℕ) = (j : ℕ)) :
    0 ≤ (householderQR A).2 i j :=
  (householderQR_spec A).2.2.1 i j hij

/-- Factorization identity `A = (householderQR A).1 * (householderQR A).2`. -/
theorem householderQR_mul_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    A = (householderQR A).1 * (householderQR A).2 :=
  (householderQR_spec A).2.2.2

/-- For any square matrix `A : Matrix (Fin n) (Fin n) 𝕜`, the triangular factor `R` of
`householderQR A` has the same spectral condition number as `A`. -/
theorem householderQR_matrixCondNum_R {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    matrixCondNum (householderQR A).2 = matrixCondNum A := by
  have hQ : (householderQR A).1 ∈ unitaryGroup (Fin n) 𝕜 := householderQR_Q_mem_unitaryGroup A
  have hmul : A = (householderQR A).1 * (householderQR A).2 := householderQR_mul_eq A
  calc
    matrixCondNum (householderQR A).2 =
        matrixCondNum ((householderQR A).1 * (householderQR A).2 * 1) := by
      exact (matrixCondNum_unitary_mul_mul (householderQR A).2 hQ (Submonoid.one_mem _)).symm
    _ = matrixCondNum A := by rw [Matrix.mul_one, ← hmul]

end ConstructiveHouseholderQR

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma witness_diag_cond_qr_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit A ∧ 1 < matrixCondNum A ∧ matrixCondNum A = 2 ∧
        distToSingular A = 1 ∧ distToSingular A / ‖A‖ = 1 / 2 ∧
        (householderQR A).1 ∈ unitaryGroup (Fin 2) ℝ ∧
        (householderQR A).2.IsUpperTrapezoidal ∧
        A = (householderQR A).1 * (householderQR A).2 ∧
        matrixCondNum (householderQR A).2 = matrixCondNum A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 1]
  have hA_det : A.det = 2 := by simp [A, Fin.prod_univ_two]
  have hA_unit : IsUnit A :=
    A.isUnit_iff_isUnit_det.mpr (by rw [hA_det]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hA_inv : A⁻¹ = Matrix.diagonal ![(2 : ℝ)⁻¹, 1] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin 2) (α := ℝ) with i
    fin_cases i <;> norm_num
  have hA_norm : ‖A‖ = 2 := by
    rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
    norm_num [Fin.univ_succ]
  have hAinv_norm : ‖A⁻¹‖ = 1 := by
    rw [hA_inv, Matrix.l2_opNorm_diagonal, Pi.norm_def]
    norm_num [Fin.univ_succ]
  have hcond : matrixCondNum A = 2 := by
    rw [matrixCondNum_def, hA_norm, hAinv_norm, mul_one]
  have hdist : distToSingular A = 1 := by
    rw [eckart_young_gastinel_distToSingular hA_unit, hAinv_norm, inv_one]
  exact ⟨A, hA_unit, by linarith, hcond, hdist, by rw [hdist, hA_norm],
    householderQR_Q_mem_unitaryGroup A, householderQR_R_isUpperTrapezoidal A,
    householderQR_mul_eq A, householderQR_matrixCondNum_R A⟩

private lemma witness_householder_real_fin_two :
    ∃ x v : EuclideanSpace ℝ (Fin 2),
      v ≠ 0 ∧ householderReflector v ≠ 1 ∧
        matrixCondNum (householderReflector v) = 1 ∧
        (householderReflector v).toEuclideanLin x = (-5 : ℝ) • EuclideanSpace.single 0 1 := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 4]
  have hx_norm : ‖x‖ = 5 := by
    rw [EuclideanSpace.norm_eq]
    simp only [x, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hx0 : 0 ≤ x.ofLp 0 := by simp [x]
  let v : EuclideanSpace ℝ (Fin 2) := x + ((1 : ℝ) * ‖x‖) • EuclideanSpace.single 0 1
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) hv0
    simp [v, x, hx_norm] at h0
    linarith
  have hact : (householderReflector v).toEuclideanLin x =
      (-5 : ℝ) • EuclideanSpace.single 0 1 := by
    have hrt := (householderReflector_real_target x).1
    simpa [v, hx0, hx_norm] using hrt
  have hH_ne : householderReflector v ≠ 1 := by
    intro h1
    rw [h1] at hact
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) hact
    simp [x] at h0
    linarith
  exact ⟨x, v, hv_ne, hH_ne, householderReflector_matrixCondNum v, hact⟩

private lemma witness_smul_unitary_fin_two :
    ∃ (c : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ),
      c ≠ 0 ∧ U ∈ unitaryGroup (Fin 2) ℂ ∧ matrixCondNum (c • U) = 1 := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), Complex.I]
  have hU : U ∈ unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin 2) (α := ℂ) with i
    fin_cases i <;> simp
  exact ⟨(2 : ℂ), U, by norm_num, hU, matrixCondNum_smul_unitary (by norm_num) hU⟩

private lemma witness_bauer_fike_sharp_fin_two :
    ∃ (A V E : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ) (μ : ℂ),
      IsUnit V ∧ A = V * Matrix.diagonal d * V⁻¹ ∧ E ≠ 0 ∧
        Module.End.HasEigenvalue (Matrix.toLin' (A + E)) μ ∧
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 ↦ ‖μ - d i‖) = ‖E‖ ∧
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 ↦ ‖μ - d i‖) ≤
          matrixCondNum V * ‖E‖ := by
  let d : Fin 2 → ℂ := ![(1 : ℂ), 3]
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal d
  let V : Matrix (Fin 2) (Fin 2) ℂ := 1
  let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 / 2 : ℂ), 0]
  let μ : ℂ := (3 / 2 : ℂ)
  have hV : IsUnit V := isUnit_one
  have hA_eq : A = V * Matrix.diagonal d * V⁻¹ := by simp [A, V]
  have hE_ne : E ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
    norm_num [E] at h00
  have hE_norm : ‖E‖ = 1 / 2 := by
    rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
    norm_num [Fin.univ_succ]
  have hμ : Module.End.HasEigenvalue (Matrix.toLin' (A + E)) μ := by
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    let e0 : Fin 2 → ℂ := Pi.single 0 1
    have he0_mem : e0 ∈ Module.End.eigenspace (Matrix.toLin' (A + E)) μ := by
      rw [Module.End.mem_eigenspace_iff]
      ext i
      fin_cases i
      · simp only [A, E, d, μ, e0, Matrix.toLin'_apply, Matrix.add_apply, Matrix.diagonal_apply,
          mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.single_apply, Pi.smul_apply,
          smul_eq_mul, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero]
        norm_num
      · simp [A, E, d, μ, e0, Matrix.toLin'_apply, mulVec, dotProduct]
    rw [hbot, Submodule.mem_bot] at he0_mem
    have h0 := congrFun he0_mem 0
    simp [e0] at h0
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 ↦ ‖μ - d i‖) = ‖E‖ := by
    rw [hE_norm]
    have h0 : ‖μ - d 0‖ = 1 / 2 := by
      have : μ - d 0 = ((1 / 2 : ℝ) : ℂ) := by norm_num [μ, d]
      rw [this, Complex.norm_real]
      norm_num
    have h1 : ‖μ - d 1‖ = 3 / 2 := by
      have : μ - d 1 = ((-3 / 2 : ℝ) : ℂ) := by norm_num [μ, d]
      rw [this, Complex.norm_real]
      norm_num
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le (f := fun i : Fin 2 ↦ ‖μ - d i‖) (Finset.mem_univ 0)).trans_eq h0
    · refine Finset.le_inf' Finset.univ_nonempty (fun i : Fin 2 ↦ ‖μ - d i‖) fun i _ ↦ ?_
      fin_cases i
      · change 1 / 2 ≤ ‖μ - d 0‖; rw [h0]
      · change 1 / 2 ≤ ‖μ - d 1‖; rw [h1]; norm_num
  exact ⟨A, V, E, d, μ, hV, hA_eq, hE_ne, hμ, hinf, bauer_fike_eigenvalue hV hA_eq hμ⟩

/-- Concrete `Fin 2` non-vacuity and sharpness witness over `ℝ` and `ℂ`:
- `A = diag(2, 1)` over `ℝ` is nonsingular with `matrixCondNum A = 2 > 1`, `distToSingular A = 1`,
  and relative singularity distance `distToSingular A / ‖A‖ = 1 / 2`;
- for `x = (3, 4) ∈ ℝ²`, the real Householder reflector `H(v)` is nontrivial (`H(v) ≠ 1`),
  unitary with `matrixCondNum (H(v)) = 1`, and maps `x` to `(-5, 0)`;
- `householderQR A` produces a unitary `Q` and upper trapezoidal `R` with `A = Q * R` and
  `matrixCondNum R = 2`;
- over `ℂ`, `c • U` with `c = 2` and `U = diag(1, i)` satisfies `matrixCondNum (c • U) = 1`,
  and perturbing `diag(1, 3)` by `diag(1/2, 0)` realizes an eigenvalue within exact distance
  `‖E‖ ≤ matrixCondNum V * ‖E‖`. -/
private theorem exists_conditioning_bauerFike_householder_witness_fin_two :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit A ∧ 1 < matrixCondNum A ∧ matrixCondNum A = 2 ∧
        distToSingular A = 1 ∧ distToSingular A / ‖A‖ = 1 / 2 ∧
        (householderQR A).1 ∈ unitaryGroup (Fin 2) ℝ ∧
        (householderQR A).2.IsUpperTrapezoidal ∧
        A = (householderQR A).1 * (householderQR A).2 ∧
        matrixCondNum (householderQR A).2 = matrixCondNum A) ∧
    (∃ x v : EuclideanSpace ℝ (Fin 2),
      v ≠ 0 ∧ householderReflector v ≠ 1 ∧
        matrixCondNum (householderReflector v) = 1 ∧
        (householderReflector v).toEuclideanLin x = (-5 : ℝ) • EuclideanSpace.single 0 1) ∧
    (∃ (c : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ),
      c ≠ 0 ∧ U ∈ unitaryGroup (Fin 2) ℂ ∧ matrixCondNum (c • U) = 1) ∧
    (∃ (A V E : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ) (μ : ℂ),
      IsUnit V ∧ A = V * Matrix.diagonal d * V⁻¹ ∧ E ≠ 0 ∧
        Module.End.HasEigenvalue (Matrix.toLin' (A + E)) μ ∧
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 ↦ ‖μ - d i‖) = ‖E‖ ∧
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 ↦ ‖μ - d i‖) ≤
          matrixCondNum V * ‖E‖) :=
  ⟨witness_diag_cond_qr_fin_two, witness_householder_real_fin_two,
    witness_smul_unitary_fin_two, witness_bauer_fike_sharp_fin_two⟩

end Witnesses

end PaperLib.NumericalAnalysis.LinearAlgebra
