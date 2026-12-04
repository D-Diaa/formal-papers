/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Perturbed Truncated Singular Value Regularization

This module develops the perturbation and regularization theory of rank-`k` (`Matrix.truncatedSVD`)
and tolerance-`ε` (`Matrix.truncSvdTol`, `Matrix.truncSvdPinv`) truncated singular value
decomposition (TSVD) solvers for linear systems `A x ≈ b` over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`) and
arbitrary finite index types `m` and `n` (with no aspect-ratio restriction between `Fintype.card m`
and `Fintype.card n`):

1. **Orthogonal tail annihilation, exact pseudoinverse spectral norm, and unperturbed TSVD**:
   singular-vector representation of `(B.truncatedSVD k).pinv`, two-sided orthogonal tail
   annihilation `(B.truncatedSVD k).pinv * (B - B.truncatedSVD k) = 0` and
   `(B - B.truncatedSVD k) * (B.truncatedSVD k).pinv = 0`, exact spectral norm
   `‖(B.truncatedSVD k).pinv‖ = ((toEuclideanLin B).singularValues (k - 1))⁻¹` when `1 ≤ k` and
   `0 < (toEuclideanLin B).singularValues (k - 1)`, and consistent-system least-squares optimality,
   minimum-norm shrinkage `‖(A.truncatedSVD k).pinv.toEuclideanLin b‖ ≤ ‖x‖`, exact residual
   identity `b - A (A_k⁺ b) = (A - A_k) x`, and tail bound `‖A (A_k⁺ b) - b‖ ≤ σ_k(A) * ‖x‖`.
2. **Perturbed rank-`k` TSVD regularization (sharp parametric and threshold-bracketed bounds)**:
   for `A.toEuclideanLin x = b` and `x_hat = ((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)`,
   sharp gap-free parametric bounds in terms of `σ̂_{k - 1} = σ_{k - 1}(A + E)` and
   `σ̂_k = σ_k(A + E)`, together with threshold-bracketed corollaries under `σ̂_k ≤ ε ≤ σ̂_{k - 1}`
   and `‖E‖ ≤ ε / 2` yielding both the sharp constants `((ε / 2) * ‖x‖ + ‖e‖) / σ̂_{k - 1} + ‖x‖`
   and `(9 / 4) * ε * ‖x‖ + (3 / 2) * ‖e‖` and the classical constants
   `(2 * ε * ‖x‖ + ‖e‖) / σ̂_{k - 1} + ‖x‖` and `5 * ε * ‖x‖ + (3 / 2) * ‖e‖`.
3. **Gap-free perturbed tolerance-TSVD (`Matrix.truncSvdPinv`) regularization**:
   two-sided orthogonal tail annihilation for `(B.truncSvdTol ε, B.truncSvdPinv ε)` and
   perturbation bounds for `x_tol = ((A + E).truncSvdPinv ε).toEuclideanLin (b + e)` valid for
   every `0 < ε` with zero spectral-gap or rank-index assumption:
   `‖x_tol‖ ≤ ‖x‖ + (‖E‖ * ‖x‖ + ‖e‖) / ε` (hence `≤ (3 / 2) * ‖x‖ + ‖e‖ / ε` when
   `‖E‖ ≤ ε / 2`) and `‖A x_tol - b‖ ≤ (9 / 4) * ε * ‖x‖ + (3 / 2) * ‖e‖` when `‖E‖ ≤ ε / 2`.
4. **Concrete `Fin 2` non-vacuity and unregularized blow-up sharpness witnesses**:
   an active ill-conditioned `2 × 2` system over `ℝ` with `b ≠ 0`, `E ≠ 0`, `e ≠ 0`, and a
   family of `2 × 2` witnesses showing that for every `M > 0` and `0 < ε`, unregularized
   pseudoinversion satisfies `‖(A + E).pinv (b + e)‖ > M` under `‖e‖ ≤ ε` and `E = 0` while the
   rank-`1` TSVD solution maintains `‖((A + E).truncatedSVD 1).pinv (b + e)‖ ≤ 2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `Matrix.toEuclideanLin_truncatedSVD_pinv_apply`, `Matrix.truncatedSVD_pinv_mul_sub_self`,
  `Matrix.sub_truncatedSVD_mul_pinv`, `Matrix.truncatedSVD_pinv_mul_self`,
  `Matrix.mul_truncatedSVD_pinv`, `Matrix.mul_truncatedSVD_pinv_mul_self`,
  `Matrix.truncatedSVD_conjTranspose_mul_sub_self`, `Matrix.sub_truncatedSVD_mul_conjTranspose`,
  `Matrix.l2_opNorm_truncatedSVD_pinv_eq`, `Matrix.l2_opNorm_truncatedSVD_pinv_le`,
  `Matrix.norm_truncatedSVD_pinv_toEuclideanLin_le_inv_mul`,
  `Matrix.isLeastSquaresSol_truncatedSVD_of_toEuclideanLin_eq`,
  `Matrix.norm_truncatedSVD_pinv_toEuclideanLin_le`,
  `Matrix.toEuclideanLin_truncatedSVD_pinv_sub_eq`,
  `Matrix.norm_toEuclideanLin_truncatedSVD_pinv_sub_le`: singular-vector representation, tail
  annihilation, spectral norm, and unperturbed rank-`k` TSVD bounds.
- `Matrix.norm_add_toEuclideanLin_truncatedSVD_pinv_add_sub_le`,
  `Matrix.norm_truncatedSVD_pinv_add_le`, `Matrix.norm_toEuclideanLin_truncatedSVD_pinv_add_sub_le`,
  `Matrix.norm_truncatedSVD_pinv_add_le_of_l2_opNorm_le_half`,
  `Matrix.norm_truncatedSVD_pinv_add_le_two_mul`,
  `Matrix.norm_toEuclideanLin_truncatedSVD_pinv_add_sub_le_nine_fourths`,
  `Matrix.norm_toEuclideanLin_truncatedSVD_pinv_add_sub_le_five`,
  `Matrix.perturbed_truncatedSVD_sharp_bounds`, `Matrix.perturbed_truncatedSVD_bounds`: parametric
  and threshold-bracketed perturbed rank-`k` TSVD regularization bounds.
- `Matrix.truncSvdPinv_mul_sub_truncSvdTol`, `Matrix.sub_truncSvdTol_mul_truncSvdPinv`,
  `Matrix.mul_truncSvdPinv_eq_truncSvdTol_mul`, `Matrix.norm_truncSvdPinv_add_le`,
  `Matrix.norm_toEuclideanLin_truncSvdPinv_add_sub_le`,
  `Matrix.norm_truncSvdPinv_add_le_of_l2_opNorm_le_half`,
  `Matrix.norm_toEuclideanLin_truncSvdPinv_add_sub_le_nine_fourths`,
  `Matrix.norm_toEuclideanLin_truncSvdPinv_add_sub_le_five`, `Matrix.perturbed_truncSvdPinv_bounds`:
  gap-free tolerance-TSVD annihilation and perturbation bounds.
- `Matrix.exists_perturbed_truncatedSVD_active_witness_fin_two`,
  `Matrix.exists_pinv_gt_and_truncatedSVD_le_two_fin_two`: concrete `Fin 2` non-vacuity and
  blow-up sharpness witnesses.

## References

- Å. Björck, *Numerical Methods for Least Squares Problems*, SIAM, Philadelphia, 1996,
  doi:10.1137/1.9781611971484.
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, 2013, doi:10.56021/9781421407944.
- P. C. Hansen, *Rank-Deficient and Discrete Ill-Posed Problems*, SIAM, Philadelphia, 1998,
  doi:10.1137/1.9780898719697.

## Tags

numerical linear algebra, truncated SVD, pseudoinverse, regularization, perturbation bounds
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace

namespace Matrix

/-! ### 1. Orthogonal tail annihilation, spectral norm, and unperturbed rank-`k` TSVD -/

section ProjectorHelpers

variable {𝕜 q : Type*} [RCLike 𝕜] [Fintype q] [DecidableEq q]

private lemma isHermitian_of_inner_toEuclideanLin {M : Matrix q q 𝕜}
    (h : ∀ x y : EuclideanSpace 𝕜 q, ⟪M.toEuclideanLin x, y⟫_𝕜 = ⟪x, M.toEuclideanLin y⟫_𝕜) :
    M.IsHermitian := by
  rw [IsHermitian, ← toEuclideanLin.injective.eq_iff, toEuclideanLin_conjTranspose_eq_adjoint]
  refine LinearMap.ext fun x ↦ ext_inner_right 𝕜 fun y ↦ ?_
  rw [LinearMap.adjoint_inner_left, (h x y).symm]

private lemma isHermitian_of_toEuclideanLin_eq_sum_proj {r : Type*} [Fintype r] {M : Matrix q q 𝕜}
    (w : r → EuclideanSpace 𝕜 q) (p : r → Prop) [DecidablePred p]
    (hrepr : ∀ z : EuclideanSpace 𝕜 q,
      M.toEuclideanLin z = ∑ i : r, (if p i then (1 : 𝕜) else 0) • ⟪w i, z⟫_𝕜 • w i) :
    M.IsHermitian := by
  refine isHermitian_of_inner_toEuclideanLin fun x y ↦ ?_
  rw [hrepr x, hrepr y, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : p i
  · simp only [hi, ↓reduceIte, one_smul, inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  · simp [hi]

private lemma norm_toEuclideanLin_le_of_isHermitian_idempotent {P : Matrix q q 𝕜}
    (hH : P.IsHermitian) (hI : P * P = P) (x : EuclideanSpace 𝕜 q) :
    ‖P.toEuclideanLin x‖ ≤ ‖x‖ := by
  let y := P.toEuclideanLin x
  have hquad := P.inner_toEuclideanLin_toEuclideanLin 1 x
  have hP : Pᴴ * 1 * P = P := by rw [Matrix.mul_one, hH.eq, hI]
  rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply, hP] at hquad
  have hre : ‖y‖ ^ 2 = RCLike.re ⟪x, y⟫_𝕜 := by
    have h1 := congrArg RCLike.re hquad
    rwa [inner_self_eq_norm_sq (𝕜 := 𝕜)] at h1
  have hcs : RCLike.re ⟪x, y⟫_𝕜 ≤ ‖x‖ * ‖y‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm x y)
  have hsq : ‖y‖ ^ 2 ≤ ‖x‖ * ‖y‖ := hre.trans_le hcs
  by_contra! hlt
  nlinarith [hsq, norm_nonneg x]

private lemma norm_one_sub_toEuclideanLin_le_of_isHermitian_idempotent {P : Matrix q q 𝕜}
    (hH : P.IsHermitian) (hI : P * P = P) (x : EuclideanSpace 𝕜 q) :
    ‖(1 - P).toEuclideanLin x‖ ≤ ‖x‖ := by
  have hH' : (1 - P).IsHermitian := isHermitian_one.sub hH
  have hI' : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hI, sub_self, sub_zero]
  exact norm_toEuclideanLin_le_of_isHermitian_idempotent hH' hI' x

end ProjectorHelpers

section SingularRepresentationAux

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

private noncomputable def truncatedSVDPinvLin (B : Matrix m n 𝕜) (k : ℕ) :
    EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 n :=
  let L := toEuclideanLin B
  ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
    (if (i : ℕ) < k then ((L.singularValues i : ℝ) : 𝕜)⁻¹ else 0) •
      (InnerProductSpace.rankOne 𝕜 (L.rightSingularBasis i) (L.leftSingularVector i)).toLinearMap

private lemma truncatedSVDPinvLin_apply (B : Matrix m n 𝕜) (k : ℕ) (y : EuclideanSpace 𝕜 m) :
    truncatedSVDPinvLin B k y =
      ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
        (if (i : ℕ) < k then (((toEuclideanLin B).singularValues i : ℝ) : 𝕜)⁻¹ else 0) •
          ⟪(toEuclideanLin B).leftSingularVector i, y⟫_𝕜 •
            (toEuclideanLin B).rightSingularBasis i := by
  simp only [truncatedSVDPinvLin, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < k <;> simp [hi]

private lemma toEuclideanLin_truncatedSVD_rightSingularBasis (B : Matrix m n 𝕜) (k : ℕ)
    (j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
    toEuclideanLin (B.truncatedSVD k) ((toEuclideanLin B).rightSingularBasis j) =
      if (j : ℕ) < k then
        (((toEuclideanLin B).singularValues j : ℝ) : 𝕜) • (toEuclideanLin B).leftSingularVector j
      else 0 := by
  let L := toEuclideanLin B
  let v := L.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < k}
  rw [truncatedSVD_def, toEuclideanLin.apply_symm_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]
  by_cases hj : (j : ℕ) < k
  · have hmem : v j ∈ V := v.mem_spanIndices_of_mem (s := {i | (i : ℕ) < k}) hj
    simp only [hj, ↓reduceIte]
    rw [Submodule.starProjection_eq_self_iff.mpr hmem, L.apply_rightSingularBasis]
  · have horth : v j ∈ Vᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hj
    simp only [hj, ↓reduceIte]
    rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr horth, map_zero]

private lemma toEuclideanLin_sub_truncatedSVD_rightSingularBasis (B : Matrix m n 𝕜) (k : ℕ)
    (j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
    toEuclideanLin (B - B.truncatedSVD k) ((toEuclideanLin B).rightSingularBasis j) =
      if (j : ℕ) < k then 0
      else (((toEuclideanLin B).singularValues j : ℝ) : 𝕜) •
        (toEuclideanLin B).leftSingularVector j := by
  rw [map_sub, LinearMap.sub_apply, (toEuclideanLin B).apply_rightSingularBasis,
    toEuclideanLin_truncatedSVD_rightSingularBasis]
  split_ifs <;> simp

private lemma truncatedSVDPinvLin_leftSingularVector (B : Matrix m n 𝕜) (k : ℕ)
    (j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
    truncatedSVDPinvLin B k ((toEuclideanLin B).leftSingularVector j) =
      (if (j : ℕ) < k then (((toEuclideanLin B).singularValues j : ℝ) : 𝕜)⁻¹ else 0) •
        (toEuclideanLin B).rightSingularBasis j := by
  rw [truncatedSVDPinvLin_apply, Finset.sum_eq_single j]
  · rw [(toEuclideanLin B).inner_leftSingularVector j j]
    by_cases hσ : (toEuclideanLin B).singularValues j = 0 <;> simp [hσ]
  · intro i _ hij
    rw [(toEuclideanLin B).inner_leftSingularVector i j]
    simp [hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma truncatedSVDPinvLin_comp_truncatedSVD_rightSingularBasis (B : Matrix m n 𝕜) (k : ℕ)
    (j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
    (truncatedSVDPinvLin B k ∘ₗ toEuclideanLin (B.truncatedSVD k))
        ((toEuclideanLin B).rightSingularBasis j) =
      (if (j : ℕ) < k ∧ (toEuclideanLin B).singularValues j ≠ 0 then (1 : 𝕜) else 0) •
        (toEuclideanLin B).rightSingularBasis j := by
  rw [LinearMap.comp_apply, toEuclideanLin_truncatedSVD_rightSingularBasis]
  by_cases hj : (j : ℕ) < k
  · simp only [hj, ↓reduceIte, map_smul, truncatedSVDPinvLin_leftSingularVector, smul_smul,
      true_and]
    by_cases hσ : (toEuclideanLin B).singularValues j = 0
    · simp [hσ]
    · have hσ' : (((toEuclideanLin B).singularValues j : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hσ
      simp only [ne_eq, hσ, not_false_eq_true, ↓reduceIte]
      rw [mul_inv_cancel₀ hσ']
  · simp [hj]

end SingularRepresentationAux

section SingularRepresentation

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma isMoorePenroseInverse_truncatedSVD_symm (B : Matrix m n 𝕜) (k : ℕ) :
    (B.truncatedSVD k).IsMoorePenroseInverse (toEuclideanLin.symm (truncatedSVDPinvLin B k)) := by
  let v := (toEuclideanLin B).rightSingularBasis
  let u := (toEuclideanLin B).leftSingularVector
  let B_k := B.truncatedSVD k
  let G : Matrix n m 𝕜 := toEuclideanLin.symm (truncatedSVDPinvLin B k)
  have hG : toEuclideanLin G = truncatedSVDPinvLin B k := toEuclideanLin.apply_symm_apply _
  have hBG : toEuclideanLin (B_k * G) = toEuclideanLin B_k ∘ₗ truncatedSVDPinvLin B k := by
    rw [← hG]; exact toLpLin_mul_same 2 B_k G
  have hGB : toEuclideanLin (G * B_k) = truncatedSVDPinvLin B k ∘ₗ toEuclideanLin B_k := by
    rw [← hG]; exact toLpLin_mul_same 2 G B_k
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  -- Step 1: Verify the first Penrose equation `B_k * G * B_k = B_k` on `v`.
  · refine toEuclideanLin.injective (v.toBasis.ext fun j ↦ ?_)
    simp only [OrthonormalBasis.coe_toBasis]
    have hmul : toEuclideanLin (B_k * G * B_k) =
        toEuclideanLin B_k ∘ₗ (truncatedSVDPinvLin B k ∘ₗ toEuclideanLin B_k) := by
      rw [Matrix.mul_assoc, toLpLin_mul_same 2 B_k (G * B_k), hGB]
    rw [hmul, LinearMap.comp_apply, truncatedSVDPinvLin_comp_truncatedSVD_rightSingularBasis,
      map_smul, toEuclideanLin_truncatedSVD_rightSingularBasis]
    by_cases hj : (j : ℕ) < k
    · by_cases hσ : (toEuclideanLin B).singularValues j = 0 <;> simp [hj, hσ]
    · simp [hj]
  -- Step 2: Verify the second Penrose equation `G * B_k * G = G`.
  · refine toEuclideanLin.injective (LinearMap.ext fun y ↦ ?_)
    have hmul : toEuclideanLin (G * B_k * G) =
        (truncatedSVDPinvLin B k ∘ₗ toEuclideanLin B_k) ∘ₗ truncatedSVDPinvLin B k := by
      rw [toLpLin_mul_same 2 (G * B_k) G, hGB, hG]
    rw [hmul, hG, LinearMap.comp_apply, truncatedSVDPinvLin_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, truncatedSVDPinvLin_comp_truncatedSVD_rightSingularBasis]
    by_cases hi : (i : ℕ) < k
    · by_cases hσ : (toEuclideanLin B).singularValues i = 0 <;> simp [hi, hσ]
    · simp [hi]
  -- Step 3: Verify `(B_k * G).IsHermitian` by expanding onto `u`.
  · refine isHermitian_of_toEuclideanLin_eq_sum_proj u
      (fun i ↦ (i : ℕ) < k ∧ (toEuclideanLin B).singularValues i ≠ 0) fun z ↦ ?_
    rw [hBG, LinearMap.comp_apply, truncatedSVDPinvLin_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, toEuclideanLin_truncatedSVD_rightSingularBasis]
    by_cases hi : (i : ℕ) < k
    · by_cases hσ : (toEuclideanLin B).singularValues i = 0
      · simp [hi, hσ]
      · have hσ' : (((toEuclideanLin B).singularValues i : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hσ
        simp only [hi, ne_eq, hσ, not_false_eq_true, and_self, ↓reduceIte, one_smul]
        rw [smul_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ hσ', one_mul]
    · simp [hi]
  -- Step 4: Verify `(G * B_k).IsHermitian` by expanding onto `v`.
  · refine isHermitian_of_toEuclideanLin_eq_sum_proj v
      (fun i ↦ (i : ℕ) < k ∧ (toEuclideanLin B).singularValues i ≠ 0) fun z ↦ ?_
    conv_lhs => rw [← v.sum_repr' z]
    rw [hGB, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, truncatedSVDPinvLin_comp_truncatedSVD_rightSingularBasis, smul_comm]

private lemma toEuclideanLin_truncatedSVD_pinv_eq (B : Matrix m n 𝕜) (k : ℕ) :
    toEuclideanLin (B.truncatedSVD k).pinv = truncatedSVDPinvLin B k := by
  rw [← (isMoorePenroseInverse_truncatedSVD_symm B k).eq_pinv, toEuclideanLin.apply_symm_apply]

/-- **Singular-vector expansion of `(B.truncatedSVD k).pinv`.** For every `B : Matrix m n 𝕜`,
`k : ℕ`, and `y : EuclideanSpace 𝕜 m`, `(B.truncatedSVD k).pinv.toEuclideanLin y` expands over the
first `k` singular pairs `(u_i, v_i)` of `toEuclideanLin B` with weights `σ_i(B)⁻¹`. -/
theorem toEuclideanLin_truncatedSVD_pinv_apply (B : Matrix m n 𝕜) (k : ℕ)
    (y : EuclideanSpace 𝕜 m) :
    (B.truncatedSVD k).pinv.toEuclideanLin y =
      ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
        (if (i : ℕ) < k then (((toEuclideanLin B).singularValues i : ℝ) : 𝕜)⁻¹ else 0) •
          ⟪(toEuclideanLin B).leftSingularVector i, y⟫_𝕜 •
            (toEuclideanLin B).rightSingularBasis i := by
  rw [toEuclideanLin_truncatedSVD_pinv_eq, truncatedSVDPinvLin_apply]

end SingularRepresentation

section OrthogonalAnnihilation

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Left orthogonal tail annihilation for rank-`k` TSVD.** The pseudoinverse of `B.truncatedSVD k`
annihilates the singular tail `B - B.truncatedSVD k` on the left:
`(B.truncatedSVD k).pinv * (B - B.truncatedSVD k) = 0`. -/
@[simp, grind =]
theorem truncatedSVD_pinv_mul_sub_self (B : Matrix m n 𝕜) (k : ℕ) :
    (B.truncatedSVD k).pinv * (B - B.truncatedSVD k) = 0 := by
  classical
  refine toEuclideanLin.injective ((toEuclideanLin B).rightSingularBasis.toBasis.ext fun j ↦ ?_)
  simp only [OrthonormalBasis.coe_toBasis, map_zero, LinearMap.zero_apply]
  have hmul : toEuclideanLin ((B.truncatedSVD k).pinv * (B - B.truncatedSVD k)) =
      truncatedSVDPinvLin B k ∘ₗ toEuclideanLin (B - B.truncatedSVD k) := by
    rw [← toEuclideanLin_truncatedSVD_pinv_eq]
    exact toLpLin_mul_same 2 (B.truncatedSVD k).pinv (B - B.truncatedSVD k)
  rw [hmul, LinearMap.comp_apply, toEuclideanLin_sub_truncatedSVD_rightSingularBasis]
  by_cases hj : (j : ℕ) < k
  · simp [hj]
  · simp only [hj, ↓reduceIte, map_smul, truncatedSVDPinvLin_leftSingularVector, zero_smul,
      smul_zero]

/-- **Right orthogonal tail annihilation for rank-`k` TSVD.** The singular tail
`B - B.truncatedSVD k` annihilates `(B.truncatedSVD k).pinv` on the right:
`(B - B.truncatedSVD k) * (B.truncatedSVD k).pinv = 0`. -/
@[simp, grind =]
theorem sub_truncatedSVD_mul_pinv (B : Matrix m n 𝕜) (k : ℕ) :
    (B - B.truncatedSVD k) * (B.truncatedSVD k).pinv = 0 := by
  classical
  refine toEuclideanLin.injective (LinearMap.ext fun y ↦ ?_)
  simp only [map_zero, LinearMap.zero_apply]
  have hmul : toEuclideanLin ((B - B.truncatedSVD k) * (B.truncatedSVD k).pinv) =
      toEuclideanLin (B - B.truncatedSVD k) ∘ₗ truncatedSVDPinvLin B k := by
    rw [← toEuclideanLin_truncatedSVD_pinv_eq]
    exact toLpLin_mul_same 2 (B - B.truncatedSVD k) (B.truncatedSVD k).pinv
  rw [hmul, LinearMap.comp_apply, truncatedSVDPinvLin_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, map_smul, toEuclideanLin_sub_truncatedSVD_rightSingularBasis]
  by_cases hi : (i : ℕ) < k <;> simp [hi]

/-- Left multiplication of `B` by `(B.truncatedSVD k).pinv` agrees with
`(B.truncatedSVD k).pinv * B.truncatedSVD k`. -/
theorem truncatedSVD_pinv_mul_self (B : Matrix m n 𝕜) (k : ℕ) :
    (B.truncatedSVD k).pinv * B = (B.truncatedSVD k).pinv * B.truncatedSVD k :=
  sub_eq_zero.mp <| by rw [← Matrix.mul_sub, truncatedSVD_pinv_mul_sub_self]

/-- Right multiplication of `B` by `(B.truncatedSVD k).pinv` agrees with
`B.truncatedSVD k * (B.truncatedSVD k).pinv`. -/
theorem mul_truncatedSVD_pinv (B : Matrix m n 𝕜) (k : ℕ) :
    B * (B.truncatedSVD k).pinv = B.truncatedSVD k * (B.truncatedSVD k).pinv :=
  sub_eq_zero.mp <| by rw [← Matrix.sub_mul, sub_truncatedSVD_mul_pinv]

/-- Sandwiching `(B.truncatedSVD k).pinv` on both sides by `B` recovers `B.truncatedSVD k`. -/
@[simp, grind =]
theorem mul_truncatedSVD_pinv_mul_self (B : Matrix m n 𝕜) (k : ℕ) :
    B * (B.truncatedSVD k).pinv * B = B.truncatedSVD k := by
  rw [mul_truncatedSVD_pinv, Matrix.mul_assoc, truncatedSVD_pinv_mul_self,
    ← Matrix.mul_assoc, mul_pinv_mul_self]

/-- Conjugate-transpose left tail annihilation:
`(B.truncatedSVD k)ᴴ * (B - B.truncatedSVD k) = 0`. -/
@[simp, grind =]
theorem truncatedSVD_conjTranspose_mul_sub_self (B : Matrix m n 𝕜) (k : ℕ) :
    (B.truncatedSVD k)ᴴ * (B - B.truncatedSVD k) = 0 := by
  calc (B.truncatedSVD k)ᴴ * (B - B.truncatedSVD k)
      = ((B.truncatedSVD k)ᴴ * B.truncatedSVD k * (B.truncatedSVD k).pinv) *
          (B - B.truncatedSVD k) := by rw [conjTranspose_mul_self_mul_pinv]
    _ = ((B.truncatedSVD k)ᴴ * B.truncatedSVD k) *
          ((B.truncatedSVD k).pinv * (B - B.truncatedSVD k)) := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [truncatedSVD_pinv_mul_sub_self, Matrix.mul_zero]

/-- Conjugate-transpose right tail annihilation:
`(B - B.truncatedSVD k) * (B.truncatedSVD k)ᴴ = 0`. -/
@[simp, grind =]
theorem sub_truncatedSVD_mul_conjTranspose (B : Matrix m n 𝕜) (k : ℕ) :
    (B - B.truncatedSVD k) * (B.truncatedSVD k)ᴴ = 0 := by
  have hpinv : (B.truncatedSVD k)ᴴ =
      (B.truncatedSVD k).pinv * B.truncatedSVD k * (B.truncatedSVD k)ᴴ := by
    calc (B.truncatedSVD k)ᴴ
        = (B.truncatedSVD k * (B.truncatedSVD k).pinv * B.truncatedSVD k)ᴴ := by
            rw [mul_pinv_mul_self]
      _ = (B.truncatedSVD k * ((B.truncatedSVD k).pinv * B.truncatedSVD k))ᴴ := by
            rw [Matrix.mul_assoc]
      _ = ((B.truncatedSVD k).pinv * B.truncatedSVD k)ᴴ * (B.truncatedSVD k)ᴴ := by
            rw [conjTranspose_mul]
      _ = (B.truncatedSVD k).pinv * B.truncatedSVD k * (B.truncatedSVD k)ᴴ := by
            rw [(isHermitian_pinv_mul _).eq]
  rw [hpinv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sub_truncatedSVD_mul_pinv,
    Matrix.zero_mul, Matrix.zero_mul]

/-- **Consistent-system least-squares optimality of rank-`k` TSVD.** If `A.toEuclideanLin x = b`,
then `x` is a Euclidean least-squares minimizer for `(A.truncatedSVD k, b)`. -/
theorem isLeastSquaresSol_truncatedSVD_of_toEuclideanLin_eq {A : Matrix m n 𝕜}
    {b : EuclideanSpace 𝕜 m} {x : EuclideanSpace 𝕜 n} (hx : A.toEuclideanLin x = b) (k : ℕ) :
    (A.truncatedSVD k).IsLeastSquaresSol b x := by
  classical
  rw [isLeastSquaresSol_iff_normal_eq, ← hx]
  have hgram : (A.truncatedSVD k)ᴴ * A.truncatedSVD k = (A.truncatedSVD k)ᴴ * A :=
    (sub_eq_zero.mp <| by rw [← Matrix.mul_sub, truncatedSVD_conjTranspose_mul_sub_self]).symm
  rw [hgram, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

end OrthogonalAnnihilation

section UnperturbedBounds

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Minimum-norm shrinkage of unperturbed rank-`k` TSVD.** If `A.toEuclideanLin x = b`, then
`‖(A.truncatedSVD k).pinv.toEuclideanLin b‖ ≤ ‖x‖` for every `k : ℕ`. -/
theorem norm_truncatedSVD_pinv_toEuclideanLin_le {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} (hx : A.toEuclideanLin x = b) (k : ℕ) :
    ‖(A.truncatedSVD k).pinv.toEuclideanLin b‖ ≤ ‖x‖ :=
  norm_pinv_toEuclideanLin_le (isLeastSquaresSol_truncatedSVD_of_toEuclideanLin_eq hx k)

/-- **Exact residual identity for unperturbed rank-`k` TSVD.** If `A.toEuclideanLin x = b`, then
`b - A.toEuclideanLin ((A.truncatedSVD k).pinv.toEuclideanLin b) =
  (A - A.truncatedSVD k).toEuclideanLin x`. -/
theorem toEuclideanLin_truncatedSVD_pinv_sub_eq {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} (hx : A.toEuclideanLin x = b) (k : ℕ) :
    b - A.toEuclideanLin ((A.truncatedSVD k).pinv.toEuclideanLin b) =
      (A - A.truncatedSVD k).toEuclideanLin x := by
  subst hx
  have hcomp : A.toEuclideanLin ((A.truncatedSVD k).pinv.toEuclideanLin (A.toEuclideanLin x)) =
      (A * (A.truncatedSVD k).pinv * A).toEuclideanLin x := by
    rw [Matrix.mul_assoc, toEuclideanLin, toLpLin_mul_same, toLpLin_mul_same,
      LinearMap.comp_apply, LinearMap.comp_apply]
  rw [hcomp, mul_truncatedSVD_pinv_mul_self, map_sub, LinearMap.sub_apply]

open scoped Matrix.Norms.L2Operator in
private lemma norm_toEuclideanLin_le_l2_opNorm_mul {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (M : Matrix p q 𝕜) (v : EuclideanSpace 𝕜 q) :
    ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ :=
  M.l2_opNorm_mulVec v

/-- **Unperturbed rank-`k` TSVD residual bound.** If `A.toEuclideanLin x = b`, then
`‖A.toEuclideanLin ((A.truncatedSVD k).pinv.toEuclideanLin b) - b‖ ≤
  (toEuclideanLin A).singularValues k * ‖x‖`. -/
theorem norm_toEuclideanLin_truncatedSVD_pinv_sub_le {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} (hx : A.toEuclideanLin x = b) (k : ℕ) :
    ‖A.toEuclideanLin ((A.truncatedSVD k).pinv.toEuclideanLin b) - b‖ ≤
      (toEuclideanLin A).singularValues k * ‖x‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [norm_sub_rev, toEuclideanLin_truncatedSVD_pinv_sub_eq hx k]
  calc ‖(A - A.truncatedSVD k).toEuclideanLin x‖
      ≤ ‖A - A.truncatedSVD k‖ * ‖x‖ := norm_toEuclideanLin_le_l2_opNorm_mul _ x
    _ = (toEuclideanLin A).singularValues k * ‖x‖ := by rw [A.l2_opNorm_sub_truncatedSVD k]

open scoped Matrix.Norms.L2Operator in
/-- **Spectral-norm stability bound for `(B.truncatedSVD k).pinv`.** Whenever `1 ≤ k` and
`0 < (toEuclideanLin B).singularValues (k - 1)`,
`‖(B.truncatedSVD k).pinv‖ ≤ ((toEuclideanLin B).singularValues (k - 1))⁻¹`. -/
theorem l2_opNorm_truncatedSVD_pinv_le (B : Matrix m n 𝕜) {k : ℕ} (hk : 1 ≤ k)
    (hσ : 0 < (toEuclideanLin B).singularValues (k - 1)) :
    ‖(B.truncatedSVD k).pinv‖ ≤ ((toEuclideanLin B).singularValues (k - 1))⁻¹ := by
  let L := toEuclideanLin B
  let v := L.rightSingularBasis
  let u := L.leftSingularVector
  let c := (L.singularValues (k - 1))⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr hσ.le
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun y ↦ ?_
  change ‖(B.truncatedSVD k).pinv.toEuclideanLin y‖ ≤ c * ‖y‖
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg y))).mp ?_
  -- Step 1: Express each coordinate of `v.repr ((B.truncatedSVD k).pinv.toEuclideanLin y)` via `u`.
  have hrepr (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
      v.repr ((B.truncatedSVD k).pinv.toEuclideanLin y) i =
        (if (i : ℕ) < k then ((L.singularValues i : ℝ) : 𝕜)⁻¹ else 0) * ⟪u i, y⟫_𝕜 := by
    rw [OrthonormalBasis.repr_apply_apply, toEuclideanLin_truncatedSVD_pinv_apply, inner_sum]
    rw [Finset.sum_eq_single i]
    · by_cases hi : (i : ℕ) < k
      · simp only [hi, ↓reduceIte, inner_smul_right]
        have hself : ⟪v i, (toEuclideanLin B).rightSingularBasis i⟫_𝕜 = 1 := by simp [v, L]
        rw [hself, mul_one]
      · simp [hi]
    · intro j _ hji
      by_cases hj : (j : ℕ) < k
      · simp only [hj, ↓reduceIte, inner_smul_right]
        have horth : ⟪v i, (toEuclideanLin B).rightSingularBasis j⟫_𝕜 = 0 :=
          v.orthonormal.2 hji.symm
        rw [horth, mul_zero, mul_zero]
      · simp [hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  -- Step 2: Bound the `ℓ²` norm squared via singular-value antitonicity and Bessel's inequality.
  have hnorm : ‖(B.truncatedSVD k).pinv.toEuclideanLin y‖ ^ 2 =
      ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
        ‖(if (i : ℕ) < k then ((L.singularValues i : ℝ) : 𝕜)⁻¹ else 0) * ⟪u i, y⟫_𝕜‖ ^ 2 := by
    rw [← v.repr.norm_map ((B.truncatedSVD k).pinv.toEuclideanLin y), EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hrepr i]
  rw [hnorm, mul_pow]
  calc ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
        ‖(if (i : ℕ) < k then ((L.singularValues i : ℝ) : 𝕜)⁻¹ else 0) * ⟪u i, y⟫_𝕜‖ ^ 2
      ≤ ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)), c ^ 2 * ‖⟪u i, y⟫_𝕜‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : (i : ℕ) < k
        · have hle : L.singularValues (k - 1) ≤ L.singularValues i :=
            L.singularValues_antitone (by omega)
          have hpos : 0 < L.singularValues i := hσ.trans_le hle
          have hinv : (L.singularValues i)⁻¹ ≤ c := inv_anti₀ hσ hle
          simp only [hi, ↓reduceIte, norm_mul, mul_pow, norm_inv, RCLike.norm_ofReal,
            abs_of_pos hpos]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hinv 2) (sq_nonneg _)
        · simp only [hi, ↓reduceIte, zero_mul, norm_zero, zero_pow two_ne_zero]
          positivity
    _ = c ^ 2 * ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)), ‖⟪u i, y⟫_𝕜‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ c ^ 2 * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (L.sum_norm_inner_leftSingularVector_sq_le y) (sq_nonneg c)

open scoped Matrix.Norms.L2Operator in
/-- **Exact spectral norm of `(B.truncatedSVD k).pinv`.** Whenever `1 ≤ k` and
`0 < (toEuclideanLin B).singularValues (k - 1)`,
`‖(B.truncatedSVD k).pinv‖ = ((toEuclideanLin B).singularValues (k - 1))⁻¹`. -/
theorem l2_opNorm_truncatedSVD_pinv_eq (B : Matrix m n 𝕜) {k : ℕ} (hk : 1 ≤ k)
    (hσ : 0 < (toEuclideanLin B).singularValues (k - 1)) :
    ‖(B.truncatedSVD k).pinv‖ = ((toEuclideanLin B).singularValues (k - 1))⁻¹ := by
  refine le_antisymm (l2_opNorm_truncatedSVD_pinv_le B hk hσ) ?_
  let L := toEuclideanLin B
  have hk_lt : k - 1 < Module.finrank 𝕜 (EuclideanSpace 𝕜 n) :=
    lt_of_not_ge fun hge ↦ hσ.ne' (L.singularValues_of_finrank_le hge)
  let idx : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) := ⟨k - 1, hk_lt⟩
  let y₀ := L.leftSingularVector idx
  have hy₀ : ‖y₀‖ = 1 := L.orthonormal_leftSingularVector.1 ⟨idx, hσ.ne'⟩
  have happly : (B.truncatedSVD k).pinv.toEuclideanLin y₀ =
      (((L.singularValues (k - 1) : ℝ) : 𝕜)⁻¹) • L.rightSingularBasis idx := by
    rw [toEuclideanLin_truncatedSVD_pinv_eq, truncatedSVDPinvLin_leftSingularVector]
    have hidx : (idx : ℕ) < k := by change k - 1 < k; omega
    simp only [hidx, ↓reduceIte]
    rfl
  have hnorm_y₀ : ‖(B.truncatedSVD k).pinv.toEuclideanLin y₀‖ =
      (L.singularValues (k - 1))⁻¹ := by
    rw [happly, norm_smul, L.rightSingularBasis.norm_eq_one, mul_one, norm_inv,
      RCLike.norm_ofReal, abs_of_pos hσ]
  have hmul := norm_toEuclideanLin_le_l2_opNorm_mul (B.truncatedSVD k).pinv y₀
  rwa [hnorm_y₀, hy₀, mul_one] at hmul

/-- Vector-norm stability bound for `(B.truncatedSVD k).pinv`: when `1 ≤ k` and
`0 < (toEuclideanLin B).singularValues (k - 1)`,
`‖(B.truncatedSVD k).pinv.toEuclideanLin y‖ ≤
  ((toEuclideanLin B).singularValues (k - 1))⁻¹ * ‖y‖`. -/
theorem norm_truncatedSVD_pinv_toEuclideanLin_le_inv_mul (B : Matrix m n 𝕜)
    (y : EuclideanSpace 𝕜 m) {k : ℕ} (hk : 1 ≤ k)
    (hσ : 0 < (toEuclideanLin B).singularValues (k - 1)) :
    ‖(B.truncatedSVD k).pinv.toEuclideanLin y‖ ≤
      ((toEuclideanLin B).singularValues (k - 1))⁻¹ * ‖y‖ := by
  open scoped Matrix.Norms.L2Operator in
  exact (norm_toEuclideanLin_le_l2_opNorm_mul (B.truncatedSVD k).pinv y).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_truncatedSVD_pinv_le B hk hσ) (norm_nonneg y))

end UnperturbedBounds

/-! ### 2. Abstract orthogonal-filter perturbation engine & perturbed rank-`k` TSVD bounds -/

section AbstractOrthogonalFilter

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
private lemma norm_orthogonal_filter_sol_le {A E B_reg : Matrix m n 𝕜} {G_reg : Matrix n m 𝕜}
    {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m}
    (hMP : B_reg.IsMoorePenroseInverse G_reg)
    (hL : G_reg * (A + E - B_reg) = 0)
    (hx : A.toEuclideanLin x = b) :
    ‖G_reg.toEuclideanLin (b + e)‖ ≤ ‖x‖ + ‖G_reg‖ * (‖E‖ * ‖x‖ + ‖e‖) := by
  have hGB : G_reg * (A + E) = G_reg * B_reg :=
    sub_eq_zero.mp <| by rw [← Matrix.mul_sub, hL]
  have hsplit : b + e = (A + E).toEuclideanLin x + (e - E.toEuclideanLin x) := by
    rw [← hx, map_add, LinearMap.add_apply]
    abel
  have hsol : G_reg.toEuclideanLin (b + e) =
      (G_reg * B_reg).toEuclideanLin x + G_reg.toEuclideanLin (e - E.toEuclideanLin x) := by
    rw [hsplit, map_add, ← hGB, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  have hproj : ‖(G_reg * B_reg).toEuclideanLin x‖ ≤ ‖x‖ :=
    norm_toEuclideanLin_le_of_isHermitian_idempotent hMP.isHermitian_mul_right
      hMP.isInnerInverse.isIdempotentElem_mul_right x
  have herr : ‖e - E.toEuclideanLin x‖ ≤ ‖E‖ * ‖x‖ + ‖e‖ := by
    calc ‖e - E.toEuclideanLin x‖
        ≤ ‖e‖ + ‖E.toEuclideanLin x‖ := norm_sub_le e (E.toEuclideanLin x)
      _ ≤ ‖e‖ + ‖E‖ * ‖x‖ := add_le_add_right (norm_toEuclideanLin_le_l2_opNorm_mul E x) ‖e‖
      _ = ‖E‖ * ‖x‖ + ‖e‖ := add_comm _ _
  rw [hsol]
  calc ‖(G_reg * B_reg).toEuclideanLin x + G_reg.toEuclideanLin (e - E.toEuclideanLin x)‖
      ≤ ‖(G_reg * B_reg).toEuclideanLin x‖ + ‖G_reg.toEuclideanLin (e - E.toEuclideanLin x)‖ :=
        norm_add_le _ _
    _ ≤ ‖x‖ + ‖G_reg‖ * ‖e - E.toEuclideanLin x‖ :=
        add_le_add hproj (norm_toEuclideanLin_le_l2_opNorm_mul G_reg _)
    _ ≤ ‖x‖ + ‖G_reg‖ * (‖E‖ * ‖x‖ + ‖e‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_left herr (norm_nonneg G_reg)) ‖x‖

open scoped Matrix.Norms.L2Operator in
private lemma norm_orthogonal_filter_perturbed_res_le {A E B_reg : Matrix m n 𝕜}
    {G_reg : Matrix n m 𝕜} {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m}
    (hMP : B_reg.IsMoorePenroseInverse G_reg)
    (hR : (A + E - B_reg) * G_reg = 0)
    (hx : A.toEuclideanLin x = b) :
    ‖(A + E).toEuclideanLin (G_reg.toEuclideanLin (b + e)) - b‖ ≤
      (‖A + E - B_reg‖ + ‖E‖) * ‖x‖ + ‖e‖ := by
  let P := B_reg * G_reg
  have hBG : (A + E) * G_reg = P :=
    sub_eq_zero.mp <| by rw [← Matrix.sub_mul, hR]
  have hPH : P.IsHermitian := hMP.isHermitian_mul_left
  have hPI : P * P = P := hMP.isInnerInverse.isIdempotentElem_mul_left
  have h1PB : (1 - P) * B_reg = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hMP.1, sub_self]
  -- Step 1: Decompose `b` using `A x = b` and project with `1 - P` to annihilate `B_reg x`.
  have hb_split : b = B_reg.toEuclideanLin x +
      ((A + E - B_reg).toEuclideanLin x - E.toEuclideanLin x) := by
    rw [← hx, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    abel
  have h1Pb : (1 - P).toEuclideanLin b =
      (1 - P).toEuclideanLin ((A + E - B_reg).toEuclideanLin x - E.toEuclideanLin x) := by
    conv_lhs => rw [hb_split]
    have hzero : (1 - P).toEuclideanLin (B_reg.toEuclideanLin x) = 0 := by
      rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, h1PB, map_zero,
        LinearMap.zero_apply]
    rw [map_add, hzero, zero_add]
  have hres : (A + E).toEuclideanLin (G_reg.toEuclideanLin (b + e)) - b =
      P.toEuclideanLin e - (1 - P).toEuclideanLin b := by
    have hcomp : (A + E).toEuclideanLin (G_reg.toEuclideanLin (b + e)) =
        P.toEuclideanLin (b + e) := by
      rw [← hBG, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp, map_add, map_sub, LinearMap.sub_apply, toEuclideanLin, toLpLin_one,
      LinearMap.id_apply]
    abel
  -- Step 2: Bound the orthogonal projections `P e` and `(1 - P) ((A + E - B_reg) x - E x)`.
  rw [hres, h1Pb]
  have hPe : ‖P.toEuclideanLin e‖ ≤ ‖e‖ :=
    norm_toEuclideanLin_le_of_isHermitian_idempotent hPH hPI e
  have h1P_norm : ‖(1 - P).toEuclideanLin ((A + E - B_reg).toEuclideanLin x -
      E.toEuclideanLin x)‖ ≤ (‖A + E - B_reg‖ + ‖E‖) * ‖x‖ := by
    calc ‖(1 - P).toEuclideanLin ((A + E - B_reg).toEuclideanLin x - E.toEuclideanLin x)‖
        ≤ ‖(A + E - B_reg).toEuclideanLin x - E.toEuclideanLin x‖ :=
          norm_one_sub_toEuclideanLin_le_of_isHermitian_idempotent hPH hPI _
      _ ≤ ‖(A + E - B_reg).toEuclideanLin x‖ + ‖E.toEuclideanLin x‖ := norm_sub_le _ _
      _ ≤ ‖A + E - B_reg‖ * ‖x‖ + ‖E‖ * ‖x‖ :=
          add_le_add (norm_toEuclideanLin_le_l2_opNorm_mul (A + E - B_reg) x)
            (norm_toEuclideanLin_le_l2_opNorm_mul E x)
      _ = (‖A + E - B_reg‖ + ‖E‖) * ‖x‖ := (add_mul _ _ _).symm
  calc ‖P.toEuclideanLin e -
        (1 - P).toEuclideanLin ((A + E - B_reg).toEuclideanLin x - E.toEuclideanLin x)‖
      ≤ ‖P.toEuclideanLin e‖ +
          ‖(1 - P).toEuclideanLin ((A + E - B_reg).toEuclideanLin x - E.toEuclideanLin x)‖ :=
        norm_sub_le _ _
    _ ≤ ‖e‖ + (‖A + E - B_reg‖ + ‖E‖) * ‖x‖ := add_le_add hPe h1P_norm
    _ = (‖A + E - B_reg‖ + ‖E‖) * ‖x‖ + ‖e‖ := add_comm _ _

open scoped Matrix.Norms.L2Operator in
private lemma norm_orthogonal_filter_true_res_le {A E B_reg : Matrix m n 𝕜}
    {G_reg : Matrix n m 𝕜} {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m} {σ_tail γ : ℝ}
    (hMP : B_reg.IsMoorePenroseInverse G_reg)
    (hL : G_reg * (A + E - B_reg) = 0)
    (hR : (A + E - B_reg) * G_reg = 0)
    (hx : A.toEuclideanLin x = b)
    (htail : ‖A + E - B_reg‖ ≤ σ_tail)
    (hγ_pos : 0 < γ)
    (hG : ‖G_reg‖ ≤ γ⁻¹) :
    ‖A.toEuclideanLin (G_reg.toEuclideanLin (b + e)) - b‖ ≤
      (σ_tail + 2 * ‖E‖ + ‖E‖ ^ 2 / γ) * ‖x‖ + (1 + ‖E‖ / γ) * ‖e‖ := by
  let x_reg := G_reg.toEuclideanLin (b + e)
  have hsol : ‖x_reg‖ ≤ ‖x‖ + (‖E‖ * ‖x‖ + ‖e‖) / γ := by
    calc ‖x_reg‖
        ≤ ‖x‖ + ‖G_reg‖ * (‖E‖ * ‖x‖ + ‖e‖) := norm_orthogonal_filter_sol_le hMP hL hx
      _ ≤ ‖x‖ + γ⁻¹ * (‖E‖ * ‖x‖ + ‖e‖) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hG (by positivity)) ‖x‖
      _ = ‖x‖ + (‖E‖ * ‖x‖ + ‖e‖) / γ := by rw [div_eq_inv_mul]
  have hpres : ‖(A + E).toEuclideanLin x_reg - b‖ ≤ (σ_tail + ‖E‖) * ‖x‖ + ‖e‖ := by
    calc ‖(A + E).toEuclideanLin x_reg - b‖
        ≤ (‖A + E - B_reg‖ + ‖E‖) * ‖x‖ + ‖e‖ := norm_orthogonal_filter_perturbed_res_le hMP hR hx
      _ ≤ (σ_tail + ‖E‖) * ‖x‖ + ‖e‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_right (add_le_add_left htail ‖E‖) (norm_nonneg x)) _
  have hsplit : A.toEuclideanLin x_reg - b =
      ((A + E).toEuclideanLin x_reg - b) - E.toEuclideanLin x_reg := by
    rw [map_add, LinearMap.add_apply]
    abel
  have hEx : ‖E.toEuclideanLin x_reg‖ ≤ ‖E‖ * (‖x‖ + (‖E‖ * ‖x‖ + ‖e‖) / γ) :=
    (norm_toEuclideanLin_le_l2_opNorm_mul E x_reg).trans
      (mul_le_mul_of_nonneg_left hsol (norm_nonneg E))
  rw [hsplit]
  calc ‖((A + E).toEuclideanLin x_reg - b) - E.toEuclideanLin x_reg‖
      ≤ ‖(A + E).toEuclideanLin x_reg - b‖ + ‖E.toEuclideanLin x_reg‖ := norm_sub_le _ _
    _ ≤ ((σ_tail + ‖E‖) * ‖x‖ + ‖e‖) + ‖E‖ * (‖x‖ + (‖E‖ * ‖x‖ + ‖e‖) / γ) :=
        add_le_add hpres hEx
    _ = (σ_tail + 2 * ‖E‖ + ‖E‖ ^ 2 / γ) * ‖x‖ + (1 + ‖E‖ / γ) * ‖e‖ := by
        field_simp [hγ_pos.ne']
        ring

private lemma nine_fourths_linear_bound_of_halves {σ_hi ε γ nE nx ne : ℝ}
    (hγ : 0 < γ) (hε_le : ε ≤ γ) (hσ_hi : σ_hi ≤ ε)
    (hnE : 0 ≤ nE) (hE : nE ≤ ε / 2) (hnx : 0 ≤ nx) (hne : 0 ≤ ne) :
    (σ_hi + 2 * nE + nE ^ 2 / γ) * nx + (1 + nE / γ) * ne ≤
      (9 / 4) * ε * nx + (3 / 2) * ne := by
  have hE_div : nE / γ ≤ 1 / 2 := (div_le_iff₀ hγ).mpr (by linarith)
  have hE2_div : nE ^ 2 / γ ≤ ε / 4 := by
    have hsq : nE ^ 2 ≤ (ε / 2) ^ 2 := pow_le_pow_left₀ hnE hE 2
    exact (div_le_iff₀ hγ).mpr (by nlinarith)
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hnx)
    (mul_le_mul_of_nonneg_right (by linarith) hne)

end AbstractOrthogonalFilter

section PerturbedRankTSVD

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- **Perturbed-operator residual bound for rank-`k` TSVD.** For every `k : ℕ`, if
`A.toEuclideanLin x = b` and `x_hat = ((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)`, then
`‖(A + E).toEuclideanLin x_hat - b‖ ≤
  ((toEuclideanLin (A + E)).singularValues k + ‖E‖) * ‖x‖ + ‖e‖`. -/
theorem norm_add_toEuclideanLin_truncatedSVD_pinv_add_sub_le
    {A E : Matrix m n 𝕜} {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m}
    (hx : A.toEuclideanLin x = b) (k : ℕ) :
    ‖(A + E).toEuclideanLin (((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)) - b‖ ≤
      ((toEuclideanLin (A + E)).singularValues k + ‖E‖) * ‖x‖ + ‖e‖ := by
  have h := norm_orthogonal_filter_perturbed_res_le (e := e)
    (isMoorePenroseInverse_pinv ((A + E).truncatedSVD k))
    (sub_truncatedSVD_mul_pinv (A + E) k) hx
  rwa [(A + E).l2_opNorm_sub_truncatedSVD k] at h

open scoped Matrix.Norms.L2Operator in
/-- **Sharp parametric solution-norm bound for perturbed rank-`k` TSVD.** If
`A.toEuclideanLin x = b`, `1 ≤ k`, and `0 < (toEuclideanLin (A + E)).singularValues (k - 1)`, then
`‖((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)‖ ≤
  ‖x‖ + (‖E‖ * ‖x‖ + ‖e‖) / (toEuclideanLin (A + E)).singularValues (k - 1)`. -/
theorem norm_truncatedSVD_pinv_add_le
    {A E : Matrix m n 𝕜} {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m}
    (hx : A.toEuclideanLin x = b) {k : ℕ} (hk : 1 ≤ k)
    (hσ : 0 < (toEuclideanLin (A + E)).singularValues (k - 1)) :
    ‖((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)‖ ≤
      ‖x‖ + (‖E‖ * ‖x‖ + ‖e‖) / (toEuclideanLin (A + E)).singularValues (k - 1) := by
  have h := norm_orthogonal_filter_sol_le (e := e)
    (isMoorePenroseInverse_pinv ((A + E).truncatedSVD k))
    (truncatedSVD_pinv_mul_sub_self (A + E) k) hx
  rwa [l2_opNorm_truncatedSVD_pinv_eq (A + E) hk hσ, ← div_eq_inv_mul] at h

open scoped Matrix.Norms.L2Operator in
/-- **Sharp parametric residual bound for perturbed rank-`k` TSVD.** If `A.toEuclideanLin x = b`,
`1 ≤ k`, and `0 < (toEuclideanLin (A + E)).singularValues (k - 1)`, then setting
`x_hat := ((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)` and
`σ̂_j := (toEuclideanLin (A + E)).singularValues j` yields
`‖A.toEuclideanLin x_hat - b‖ ≤
  (σ̂_k + 2 * ‖E‖ + ‖E‖ ^ 2 / σ̂_{k - 1}) * ‖x‖ + (1 + ‖E‖ / σ̂_{k - 1}) * ‖e‖`. -/
theorem norm_toEuclideanLin_truncatedSVD_pinv_add_sub_le
    {A E : Matrix m n 𝕜} {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m}
    (hx : A.toEuclideanLin x = b) {k : ℕ} (hk : 1 ≤ k)
    (hσ : 0 < (toEuclideanLin (A + E)).singularValues (k - 1)) :
    ‖A.toEuclideanLin (((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)) - b‖ ≤
      ((toEuclideanLin (A + E)).singularValues k + 2 * ‖E‖ +
          ‖E‖ ^ 2 / (toEuclideanLin (A + E)).singularValues (k - 1)) * ‖x‖ +
        (1 + ‖E‖ / (toEuclideanLin (A + E)).singularValues (k - 1)) * ‖e‖ :=
  norm_orthogonal_filter_true_res_le
    (isMoorePenroseInverse_pinv ((A + E).truncatedSVD k))
    (truncatedSVD_pinv_mul_sub_self (A + E) k)
    (sub_truncatedSVD_mul_pinv (A + E) k)
    hx ((A + E).l2_opNorm_sub_truncatedSVD k).le hσ
    (l2_opNorm_truncatedSVD_pinv_le (A + E) hk hσ)

open scoped Matrix.Norms.L2Operator in
/-- **Sharp threshold-bracketed solution bound for perturbed rank-`k` TSVD.** If
`A.toEuclideanLin x = b`, `1 ≤ k`, `‖E‖ ≤ ε / 2`, and
`0 < (toEuclideanLin (A + E)).singularValues (k - 1)`, then
`‖((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)‖ ≤
  ((ε / 2) * ‖x‖ + ‖e‖) / (toEuclideanLin (A + E)).singularValues (k - 1) + ‖x‖`. -/
theorem norm_truncatedSVD_pinv_add_le_of_l2_opNorm_le_half
    {A E : Matrix m n 𝕜} {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m}
    (hx : A.toEuclideanLin x = b) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hσ : 0 < (toEuclideanLin (A + E)).singularValues (k - 1)) (hE : ‖E‖ ≤ ε / 2) :
    ‖((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)‖ ≤
      ((ε / 2) * ‖x‖ + ‖e‖) / (toEuclideanLin (A + E)).singularValues (k - 1) + ‖x‖ := by
  calc ‖((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)‖
      ≤ ‖x‖ + (‖E‖ * ‖x‖ + ‖e‖) / (toEuclideanLin (A + E)).singularValues (k - 1) :=
        norm_truncatedSVD_pinv_add_le hx hk hσ
    _ ≤ ‖x‖ + ((ε / 2) * ‖x‖ + ‖e‖) / (toEuclideanLin (A + E)).singularValues (k - 1) := by
        refine add_le_add_right (div_le_div_of_nonneg_right ?_ hσ.le) ‖x‖
        exact add_le_add_left (mul_le_mul_of_nonneg_right hE (norm_nonneg x)) ‖e‖
    _ = ((ε / 2) * ‖x‖ + ‖e‖) / (toEuclideanLin (A + E)).singularValues (k - 1) + ‖x‖ :=
        add_comm _ _

open scoped Matrix.Norms.L2Operator in
/-- **Threshold-bracketed solution bound for perturbed rank-`k` TSVD (`2 * ε` form).** If
`A.toEuclideanLin x = b`, `1 ≤ k`, `0 < ε`, `ε ≤ (toEuclideanLin (A + E)).singularValues (k - 1)`,
and `‖E‖ ≤ ε / 2`, then
`‖((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)‖ ≤
  (2 * ε * ‖x‖ + ‖e‖) / (toEuclideanLin (A + E)).singularValues (k - 1) + ‖x‖`. -/
theorem norm_truncatedSVD_pinv_add_le_two_mul
    {A E : Matrix m n 𝕜} {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m}
    (hx : A.toEuclideanLin x = b) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hσ_lo : ε ≤ (toEuclideanLin (A + E)).singularValues (k - 1)) (hE : ‖E‖ ≤ ε / 2) :
    ‖((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)‖ ≤
      (2 * ε * ‖x‖ + ‖e‖) / (toEuclideanLin (A + E)).singularValues (k - 1) + ‖x‖ := by
  have hσ_pos : 0 < (toEuclideanLin (A + E)).singularValues (k - 1) := hε.trans_le hσ_lo
  refine (norm_truncatedSVD_pinv_add_le_of_l2_opNorm_le_half hx hk hσ_pos hE).trans ?_
  refine add_le_add_left (div_le_div_of_nonneg_right ?_ hσ_pos.le) ‖x‖
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)) ‖e‖

open scoped Matrix.Norms.L2Operator in
/-- **Sharp `(9 / 4) * ε` residual bound for perturbed rank-`k` TSVD.** If
`A.toEuclideanLin x = b`, `1 ≤ k`, `0 < ε`, `(toEuclideanLin (A + E)).singularValues k ≤ ε`,
`ε ≤ (toEuclideanLin (A + E)).singularValues (k - 1)`, and `‖E‖ ≤ ε / 2`, then
`‖A.toEuclideanLin (((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)) - b‖ ≤
  (9 / 4) * ε * ‖x‖ + (3 / 2) * ‖e‖`. -/
theorem norm_toEuclideanLin_truncatedSVD_pinv_add_sub_le_nine_fourths
    {A E : Matrix m n 𝕜} {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m}
    (hx : A.toEuclideanLin x = b) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hσ_hi : (toEuclideanLin (A + E)).singularValues k ≤ ε)
    (hσ_lo : ε ≤ (toEuclideanLin (A + E)).singularValues (k - 1))
    (hE : ‖E‖ ≤ ε / 2) :
    ‖A.toEuclideanLin (((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)) - b‖ ≤
      (9 / 4) * ε * ‖x‖ + (3 / 2) * ‖e‖ := by
  have hσ_pos : 0 < (toEuclideanLin (A + E)).singularValues (k - 1) := hε.trans_le hσ_lo
  exact (norm_toEuclideanLin_truncatedSVD_pinv_add_sub_le (e := e) hx hk hσ_pos).trans
    (nine_fourths_linear_bound_of_halves hσ_pos hσ_lo hσ_hi (norm_nonneg E) hE
      (norm_nonneg x) (norm_nonneg e))

open scoped Matrix.Norms.L2Operator in
/-- **Classical `5 * ε` residual bound for perturbed rank-`k` TSVD.** If `A.toEuclideanLin x = b`,
`1 ≤ k`, `0 < ε`, `(toEuclideanLin (A + E)).singularValues k ≤ ε`,
`ε ≤ (toEuclideanLin (A + E)).singularValues (k - 1)`, and `‖E‖ ≤ ε / 2`, then
`‖A.toEuclideanLin (((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)) - b‖ ≤
  5 * ε * ‖x‖ + (3 / 2) * ‖e‖`. -/
theorem norm_toEuclideanLin_truncatedSVD_pinv_add_sub_le_five
    {A E : Matrix m n 𝕜} {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m}
    (hx : A.toEuclideanLin x = b) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hσ_hi : (toEuclideanLin (A + E)).singularValues k ≤ ε)
    (hσ_lo : ε ≤ (toEuclideanLin (A + E)).singularValues (k - 1))
    (hE : ‖E‖ ≤ ε / 2) :
    ‖A.toEuclideanLin (((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)) - b‖ ≤
      5 * ε * ‖x‖ + (3 / 2) * ‖e‖ :=
  (norm_toEuclideanLin_truncatedSVD_pinv_add_sub_le_nine_fourths hx hk hε hσ_hi hσ_lo hE).trans <|
    add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)) _

open scoped Matrix.Norms.L2Operator in
/-- **Joint sharp perturbed rank-`k` TSVD regularization theorem.** Under `A.toEuclideanLin x = b`,
`1 ≤ k`, `0 < ε`, `(toEuclideanLin (A + E)).singularValues k ≤ ε`,
`ε ≤ (toEuclideanLin (A + E)).singularValues (k - 1)`, and `‖E‖ ≤ ε / 2`, the regularized solution
`x_hat = ((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)` satisfies both
`‖x_hat‖ ≤ ((ε / 2) * ‖x‖ + ‖e‖) / σ_{k - 1}(A + E) + ‖x‖` and
`‖A.toEuclideanLin x_hat - b‖ ≤ (9 / 4) * ε * ‖x‖ + (3 / 2) * ‖e‖`. -/
theorem perturbed_truncatedSVD_sharp_bounds
    {A E : Matrix m n 𝕜} {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m}
    (hx : A.toEuclideanLin x = b) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hσ_hi : (toEuclideanLin (A + E)).singularValues k ≤ ε)
    (hσ_lo : ε ≤ (toEuclideanLin (A + E)).singularValues (k - 1))
    (hE : ‖E‖ ≤ ε / 2) :
    let x_hat := ((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)
    ‖x_hat‖ ≤ ((ε / 2) * ‖x‖ + ‖e‖) / (toEuclideanLin (A + E)).singularValues (k - 1) + ‖x‖ ∧
      ‖A.toEuclideanLin x_hat - b‖ ≤ (9 / 4) * ε * ‖x‖ + (3 / 2) * ‖e‖ :=
  ⟨norm_truncatedSVD_pinv_add_le_of_l2_opNorm_le_half hx hk (hε.trans_le hσ_lo) hE,
    norm_toEuclideanLin_truncatedSVD_pinv_add_sub_le_nine_fourths hx hk hε hσ_hi hσ_lo hE⟩

open scoped Matrix.Norms.L2Operator in
/-- **Joint perturbed rank-`k` TSVD regularization theorem (classical `2 * ε` and `5 * ε`
constants).** Under `A.toEuclideanLin x = b`, `1 ≤ k`, `0 < ε`,
`(toEuclideanLin (A + E)).singularValues k ≤ ε`,
`ε ≤ (toEuclideanLin (A + E)).singularValues (k - 1)`, and `‖E‖ ≤ ε / 2`, the regularized solution
`x_hat = ((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)` satisfies both
`‖x_hat‖ ≤ (2 * ε * ‖x‖ + ‖e‖) / σ_{k - 1}(A + E) + ‖x‖` and
`‖A.toEuclideanLin x_hat - b‖ ≤ 5 * ε * ‖x‖ + (3 / 2) * ‖e‖`. -/
theorem perturbed_truncatedSVD_bounds
    {A E : Matrix m n 𝕜} {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m}
    (hx : A.toEuclideanLin x = b) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hσ_hi : (toEuclideanLin (A + E)).singularValues k ≤ ε)
    (hσ_lo : ε ≤ (toEuclideanLin (A + E)).singularValues (k - 1))
    (hE : ‖E‖ ≤ ε / 2) :
    let x_hat := ((A + E).truncatedSVD k).pinv.toEuclideanLin (b + e)
    ‖x_hat‖ ≤ (2 * ε * ‖x‖ + ‖e‖) / (toEuclideanLin (A + E)).singularValues (k - 1) + ‖x‖ ∧
      ‖A.toEuclideanLin x_hat - b‖ ≤ 5 * ε * ‖x‖ + (3 / 2) * ‖e‖ :=
  ⟨norm_truncatedSVD_pinv_add_le_two_mul hx hk hε hσ_lo hE,
    norm_toEuclideanLin_truncatedSVD_pinv_add_sub_le_five hx hk hε hσ_hi hσ_lo hE⟩

end PerturbedRankTSVD

/-! ### 3. Gap-free perturbed tolerance-TSVD (`Matrix.truncSvdPinv`) regularization -/

section ToleranceTSVDAnnihilation

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Left orthogonal tail annihilation for tolerance-TSVD.** For every `B : Matrix m n 𝕜` and
`tol : ℝ`, `B.truncSvdPinv tol * (B - B.truncSvdTol tol) = 0`. -/
@[simp, grind =]
theorem truncSvdPinv_mul_sub_truncSvdTol (B : Matrix m n 𝕜) (tol : ℝ) :
    B.truncSvdPinv tol * (B - B.truncSvdTol tol) = 0 := by
  rw [Matrix.mul_sub, truncSvdPinv_mul_self, truncSvdPinv_mul_truncSvdTol, sub_self]

/-- **Right orthogonal tail annihilation for tolerance-TSVD.** For every `B : Matrix m n 𝕜` and
`tol : ℝ`, `(B - B.truncSvdTol tol) * B.truncSvdPinv tol = 0`. -/
@[simp, grind =]
theorem sub_truncSvdTol_mul_truncSvdPinv (B : Matrix m n 𝕜) (tol : ℝ) :
    (B - B.truncSvdTol tol) * B.truncSvdPinv tol = 0 := by
  have hproj_pinv : B.truncSvdProj tol * B.truncSvdPinv tol = B.truncSvdPinv tol := by
    rw [← truncSvdPinv_mul_truncSvdTol]
    exact (isMoorePenroseInverse_truncSvdTol_truncSvdPinv B tol).2.1
  calc (B - B.truncSvdTol tol) * B.truncSvdPinv tol
      = B * B.truncSvdPinv tol - B * (B.truncSvdProj tol * B.truncSvdPinv tol) := by
          rw [truncSvdTol_def, Matrix.sub_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hproj_pinv, sub_self]

/-- Right multiplication of `B` by `B.truncSvdPinv tol` equals
`B.truncSvdTol tol * B.truncSvdPinv tol`. -/
theorem mul_truncSvdPinv_eq_truncSvdTol_mul (B : Matrix m n 𝕜) (tol : ℝ) :
    B * B.truncSvdPinv tol = B.truncSvdTol tol * B.truncSvdPinv tol :=
  sub_eq_zero.mp <| by rw [← Matrix.sub_mul, sub_truncSvdTol_mul_truncSvdPinv]

end ToleranceTSVDAnnihilation

section PerturbedToleranceTSVD

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- **Unrestricted gap-free solution bound for perturbed tolerance-TSVD.** For every `0 < ε` and
arbitrary perturbation `E : Matrix m n 𝕜` (with zero spectral-gap assumption), if
`A.toEuclideanLin x = b`, then
`‖((A + E).truncSvdPinv ε).toEuclideanLin (b + e)‖ ≤ ‖x‖ + (‖E‖ * ‖x‖ + ‖e‖) / ε`. -/
theorem norm_truncSvdPinv_add_le
    {A E : Matrix m n 𝕜} {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m}
    (hx : A.toEuclideanLin x = b) {ε : ℝ} (hε : 0 < ε) :
    ‖((A + E).truncSvdPinv ε).toEuclideanLin (b + e)‖ ≤ ‖x‖ + (‖E‖ * ‖x‖ + ‖e‖) / ε := by
  calc ‖((A + E).truncSvdPinv ε).toEuclideanLin (b + e)‖
      ≤ ‖x‖ + ‖(A + E).truncSvdPinv ε‖ * (‖E‖ * ‖x‖ + ‖e‖) :=
        norm_orthogonal_filter_sol_le
          (isMoorePenroseInverse_truncSvdTol_truncSvdPinv (A + E) ε)
          (truncSvdPinv_mul_sub_truncSvdTol (A + E) ε) hx
    _ ≤ ‖x‖ + ε⁻¹ * (‖E‖ * ‖x‖ + ‖e‖) :=
        add_le_add_right
          (mul_le_mul_of_nonneg_right (l2_opNorm_truncSvdPinv_le (A + E) hε) (by positivity)) ‖x‖
    _ = ‖x‖ + (‖E‖ * ‖x‖ + ‖e‖) / ε := by rw [div_eq_inv_mul]

open scoped Matrix.Norms.L2Operator in
/-- **Unrestricted gap-free residual bound for perturbed tolerance-TSVD.** For every `0 < ε` and
arbitrary perturbation `E : Matrix m n 𝕜` (with zero spectral-gap assumption), if
`A.toEuclideanLin x = b` and `x_tol = ((A + E).truncSvdPinv ε).toEuclideanLin (b + e)`, then
`‖A.toEuclideanLin x_tol - b‖ ≤ (ε + 2 * ‖E‖ + ‖E‖ ^ 2 / ε) * ‖x‖ + (1 + ‖E‖ / ε) * ‖e‖`. -/
theorem norm_toEuclideanLin_truncSvdPinv_add_sub_le
    {A E : Matrix m n 𝕜} {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m}
    (hx : A.toEuclideanLin x = b) {ε : ℝ} (hε : 0 < ε) :
    ‖A.toEuclideanLin (((A + E).truncSvdPinv ε).toEuclideanLin (b + e)) - b‖ ≤
      (ε + 2 * ‖E‖ + ‖E‖ ^ 2 / ε) * ‖x‖ + (1 + ‖E‖ / ε) * ‖e‖ := by
  have htail : ‖A + E - (A + E).truncSvdTol ε‖ ≤ ε :=
    (l2_opNorm_sub_truncSvdTol_le (A + E) ε).trans_eq (max_eq_left hε.le)
  exact norm_orthogonal_filter_true_res_le
    (isMoorePenroseInverse_truncSvdTol_truncSvdPinv (A + E) ε)
    (truncSvdPinv_mul_sub_truncSvdTol (A + E) ε)
    (sub_truncSvdTol_mul_truncSvdPinv (A + E) ε)
    hx htail hε (l2_opNorm_truncSvdPinv_le (A + E) hε)

open scoped Matrix.Norms.L2Operator in
/-- **Gap-free `(3 / 2) * ‖x‖ + ‖e‖ / ε` solution bound for tolerance-TSVD.** For every `0 < ε` and
`‖E‖ ≤ ε / 2` (with zero spectral-gap or rank-`k` hypothesis), if `A.toEuclideanLin x = b`, then
`‖((A + E).truncSvdPinv ε).toEuclideanLin (b + e)‖ ≤ (3 / 2) * ‖x‖ + ‖e‖ / ε`. -/
theorem norm_truncSvdPinv_add_le_of_l2_opNorm_le_half
    {A E : Matrix m n 𝕜} {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m}
    (hx : A.toEuclideanLin x = b) {ε : ℝ} (hε : 0 < ε) (hE : ‖E‖ ≤ ε / 2) :
    ‖((A + E).truncSvdPinv ε).toEuclideanLin (b + e)‖ ≤ (3 / 2) * ‖x‖ + ‖e‖ / ε := by
  calc ‖((A + E).truncSvdPinv ε).toEuclideanLin (b + e)‖
      ≤ ‖x‖ + (‖E‖ * ‖x‖ + ‖e‖) / ε := norm_truncSvdPinv_add_le hx hε
    _ ≤ ‖x‖ + ((ε / 2) * ‖x‖ + ‖e‖) / ε :=
        add_le_add_right
          (div_le_div_of_nonneg_right
            (add_le_add_left (mul_le_mul_of_nonneg_right hE (norm_nonneg x)) ‖e‖) hε.le) ‖x‖
    _ = (3 / 2) * ‖x‖ + ‖e‖ / ε := by
        field_simp [hε.ne']
        ring

open scoped Matrix.Norms.L2Operator in
/-- **Gap-free `(9 / 4) * ε` residual bound for tolerance-TSVD.** For every `0 < ε` and
`‖E‖ ≤ ε / 2` (with zero spectral-gap or rank-`k` hypothesis), if `A.toEuclideanLin x = b`, then
`‖A.toEuclideanLin (((A + E).truncSvdPinv ε).toEuclideanLin (b + e)) - b‖ ≤
  (9 / 4) * ε * ‖x‖ + (3 / 2) * ‖e‖`. -/
theorem norm_toEuclideanLin_truncSvdPinv_add_sub_le_nine_fourths
    {A E : Matrix m n 𝕜} {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m}
    (hx : A.toEuclideanLin x = b) {ε : ℝ} (hε : 0 < ε) (hE : ‖E‖ ≤ ε / 2) :
    ‖A.toEuclideanLin (((A + E).truncSvdPinv ε).toEuclideanLin (b + e)) - b‖ ≤
      (9 / 4) * ε * ‖x‖ + (3 / 2) * ‖e‖ :=
  (norm_toEuclideanLin_truncSvdPinv_add_sub_le (e := e) hx hε).trans
    (nine_fourths_linear_bound_of_halves hε le_rfl le_rfl (norm_nonneg E) hE
      (norm_nonneg x) (norm_nonneg e))

open scoped Matrix.Norms.L2Operator in
/-- **Gap-free `5 * ε` residual bound for tolerance-TSVD.** For every `0 < ε` and `‖E‖ ≤ ε / 2`
(with zero spectral-gap or rank-`k` hypothesis), if `A.toEuclideanLin x = b`, then
`‖A.toEuclideanLin (((A + E).truncSvdPinv ε).toEuclideanLin (b + e)) - b‖ ≤
  5 * ε * ‖x‖ + (3 / 2) * ‖e‖`. -/
theorem norm_toEuclideanLin_truncSvdPinv_add_sub_le_five
    {A E : Matrix m n 𝕜} {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m}
    (hx : A.toEuclideanLin x = b) {ε : ℝ} (hε : 0 < ε) (hE : ‖E‖ ≤ ε / 2) :
    ‖A.toEuclideanLin (((A + E).truncSvdPinv ε).toEuclideanLin (b + e)) - b‖ ≤
      5 * ε * ‖x‖ + (3 / 2) * ‖e‖ :=
  (norm_toEuclideanLin_truncSvdPinv_add_sub_le_nine_fourths hx hε hE).trans <|
    add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)) _

open scoped Matrix.Norms.L2Operator in
/-- **Joint gap-free tolerance-TSVD perturbation theorem.** For every `0 < ε` and `‖E‖ ≤ ε / 2`
(with zero spectral-gap or rank-`k` hypothesis), if `A.toEuclideanLin x = b` and
`x_tol = ((A + E).truncSvdPinv ε).toEuclideanLin (b + e)`, then
`‖x_tol‖ ≤ (3 / 2) * ‖x‖ + ‖e‖ / ε` and
`‖A.toEuclideanLin x_tol - b‖ ≤ (9 / 4) * ε * ‖x‖ + (3 / 2) * ‖e‖ ≤ 5 * ε * ‖x‖ + (3 / 2) * ‖e‖`. -/
theorem perturbed_truncSvdPinv_bounds
    {A E : Matrix m n 𝕜} {x : EuclideanSpace 𝕜 n} {b e : EuclideanSpace 𝕜 m}
    (hx : A.toEuclideanLin x = b) {ε : ℝ} (hε : 0 < ε) (hE : ‖E‖ ≤ ε / 2) :
    let x_tol := ((A + E).truncSvdPinv ε).toEuclideanLin (b + e)
    ‖x_tol‖ ≤ (3 / 2) * ‖x‖ + ‖e‖ / ε ∧
      ‖A.toEuclideanLin x_tol - b‖ ≤ (9 / 4) * ε * ‖x‖ + (3 / 2) * ‖e‖ ∧
      ‖A.toEuclideanLin x_tol - b‖ ≤ 5 * ε * ‖x‖ + (3 / 2) * ‖e‖ :=
  ⟨norm_truncSvdPinv_add_le_of_l2_opNorm_le_half hx hε hE,
    norm_toEuclideanLin_truncSvdPinv_add_sub_le_nine_fourths hx hε hE,
    norm_toEuclideanLin_truncSvdPinv_add_sub_le_five hx hε hE⟩

end PerturbedToleranceTSVD

/-! ### 4. Concrete `Fin 2` non-vacuity and unregularized blow-up sharpness witnesses -/

section Witnesses

private lemma singularValues_diagonal_fin_two {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    (toEuclideanLin (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ)).singularValues 0 = a ∧
      (toEuclideanLin (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ)).singularValues 1 = b := by
  have hd : ∀ i : Fin 2, 0 ≤ (![a, b] i) := fun i ↦ by
    fin_cases i
    · exact hb.trans hab
    · exact hb
  have hanti : Antitone ![a, b] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hab
    · simp at hij
    · exact le_rfl
  have hfac : (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 : unitaryGroup (Fin 2) ℝ) *
        diagonal (fun i : Fin 2 ↦ ((![a, b] i : ℝ) : ℝ)) * (1 : unitaryGroup (Fin 2) ℝ) := by
    simp
  have h0 := singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ) ![a, b] hd hanti 1 1 hfac 0
  have h1 := singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ) ![a, b] hd hanti 1 1 hfac 1
  exact ⟨by simpa using h0, by simpa using h1⟩

open scoped Matrix.Norms.L2Operator in
/-- **Active ill-conditioned `Fin 2` witness for perturbed rank-`1` TSVD regularization.** Over
`ℝ` on `Fin 2`, `A = diag(2, 1 / 8)` and `E = diag(0, 1 / 8)` with `x = (1, 1)`, `b = A x ≠ 0`,
`e = (0, 1 / 8) ≠ 0`, and `ε = 1 / 2` satisfy all hypotheses of the perturbed rank-`1` TSVD
theorem with strict perturbation margin `‖E‖ < ε / 2`. -/
theorem exists_perturbed_truncatedSVD_active_witness_fin_two :
    ∃ (A E : Matrix (Fin 2) (Fin 2) ℝ) (x b e : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      0 < ε ∧ A.toEuclideanLin x = b ∧ b ≠ 0 ∧ E ≠ 0 ∧ e ≠ 0 ∧
        (toEuclideanLin (A + E)).singularValues 1 ≤ ε ∧
        ε ≤ (toEuclideanLin (A + E)).singularValues 0 ∧
        ‖E‖ < ε / 2 ∧
        let x_hat := ((A + E).truncatedSVD 1).pinv.toEuclideanLin (b + e)
        ‖x_hat‖ ≤ (2 * ε * ‖x‖ + ‖e‖) / (toEuclideanLin (A + E)).singularValues 0 + ‖x‖ ∧
          ‖A.toEuclideanLin x_hat - b‖ ≤ (9 / 4) * ε * ‖x‖ + (3 / 2) * ‖e‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 1 / 8]
  let E : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(0 : ℝ), 1 / 8]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  let b : EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin x
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1 / 8]
  have hAE : A + E = diagonal ![(2 : ℝ), 1 / 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, E]
  have hσ : (toEuclideanLin (A + E)).singularValues 0 = 2 ∧
      (toEuclideanLin (A + E)).singularValues 1 = 1 / 4 := by
    rw [hAE]
    exact singularValues_diagonal_fin_two (by norm_num) (by norm_num)
  have hE_norm : ‖E‖ ≤ 1 / 8 := by
    dsimp [E]
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
    fin_cases i <;> norm_num
  have hb0 : b ≠ 0 := fun hb ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hb
    norm_num [b, A, x, toLpLin_apply, mulVec_diagonal] at h
  have hE0 : E ≠ 0 := fun hE' ↦ by
    have h := congr_fun₂ hE' 1 1
    norm_num [E] at h
  have he0 : e ≠ 0 := fun he' ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) he'
    norm_num [e] at h
  have hE_lt : ‖E‖ < (1 / 2 : ℝ) / 2 := by linarith
  have hσ0_ge : (1 / 2 : ℝ) ≤ (toEuclideanLin (A + E)).singularValues (1 - 1) := by
    simpa using (by linarith [hσ.1] : (1 / 2 : ℝ) ≤ (toEuclideanLin (A + E)).singularValues 0)
  refine ⟨A, E, x, b, e, 1 / 2, by norm_num, rfl, hb0, hE0, he0, by linarith [hσ.2],
    by linarith [hσ.1], hE_lt, ?_, ?_⟩
  · exact norm_truncatedSVD_pinv_add_le_two_mul rfl (le_rfl : 1 ≤ 1) (by norm_num) hσ0_ge hE_lt.le
  · exact norm_toEuclideanLin_truncatedSVD_pinv_add_sub_le_nine_fourths rfl (le_rfl : 1 ≤ 1)
      (by norm_num) (by linarith [hσ.2]) hσ0_ge hE_lt.le

open scoped Matrix.Norms.L2Operator in
/-- **Unregularized blow-up sharpness witness on `Fin 2` over `ℝ`.** For every threshold `M > 0`
and noise level `0 < ε`, there exist `A E : Matrix (Fin 2) (Fin 2) ℝ` and
`x b e : EuclideanSpace ℝ (Fin 2)` with `A.toEuclideanLin x = b`, `‖x‖ = 1`, `‖E‖ = 0 < ε / 2`,
and `‖e‖ ≤ ε` such that the unregularized Moore–Penrose solution satisfies
`‖(A + E).pinv.toEuclideanLin (b + e)‖ > M` while the rank-`1` TSVD solution maintains norm at
most `2`. -/
theorem exists_pinv_gt_and_truncatedSVD_le_two_fin_two {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ (A E : Matrix (Fin 2) (Fin 2) ℝ) (x b e : EuclideanSpace ℝ (Fin 2)),
      A.toEuclideanLin x = b ∧ ‖x‖ = 1 ∧ ‖E‖ = 0 ∧ ‖E‖ < ε / 2 ∧ ‖e‖ ≤ ε ∧
        M < ‖(A + E).pinv.toEuclideanLin (b + e)‖ ∧
        ‖((A + E).truncatedSVD 1).pinv.toEuclideanLin (b + e)‖ ≤ 2 := by
  let σ₀ : ℝ := 1 + ε
  let δ : ℝ := ε / (M + 2)
  have hσ₀_pos : 0 < σ₀ := by positivity
  have hM2_pos : 0 < M + 2 := by linarith
  have hδ_pos : 0 < δ := div_pos hε hM2_pos
  have hδ_le : δ ≤ σ₀ := by
    have h1 : δ ≤ ε := div_le_self hε.le (by linarith)
    linarith
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![σ₀, δ]
  let E : Matrix (Fin 2) (Fin 2) ℝ := 0
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let b : EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin x
  let e : EuclideanSpace ℝ (Fin 2) := ε • EuclideanSpace.single 1 1
  have hx_norm : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
  have he_norm : ‖e‖ = ε := by simp [e, norm_smul, PiLp.norm_single, abs_of_pos hε]
  have hpinv : A.pinv = diagonal ![σ₀⁻¹, δ⁻¹] := by
    refine (pinv_eq_iff_isMoorePenroseInverse).mpr ?_
    have hmul1 : A * diagonal ![σ₀⁻¹, δ⁻¹] = 1 := by
      dsimp [A]
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; fin_cases i <;> simp [mul_inv_cancel₀ hσ₀_pos.ne',
        mul_inv_cancel₀ hδ_pos.ne']
    have hmul2 : diagonal ![σ₀⁻¹, δ⁻¹] * A = 1 := by
      dsimp [A]
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; fin_cases i <;> simp [inv_mul_cancel₀ hσ₀_pos.ne',
        inv_mul_cancel₀ hδ_pos.ne']
    rw [isMoorePenroseInverse_iff, hmul1, hmul2, Matrix.one_mul, Matrix.one_mul]
    exact ⟨rfl, rfl, isHermitian_one, isHermitian_one⟩
  have hcoord1 : (A.pinv.toEuclideanLin (b + e)) 1 = M + 2 := by
    have hb1 : b 1 = 0 := by
      simp [b, A, x, toLpLin_apply, EuclideanSpace.single]
    have he1 : e 1 = ε := by
      simp [e, EuclideanSpace.single]
    have happly : (A.pinv.toEuclideanLin (b + e)) 1 = δ⁻¹ * (b 1 + e 1) := by
      rw [hpinv]
      simp [toLpLin_apply, mulVec_diagonal]
    rw [happly, hb1, he1, zero_add]
    dsimp [δ]
    field_simp [hε.ne', hM2_pos.ne']
  have hblowup : M < ‖(A + E).pinv.toEuclideanLin (b + e)‖ := by
    rw [add_zero]
    have hle := PiLp.norm_apply_le (A.pinv.toEuclideanLin (b + e)) 1
    rw [hcoord1, Real.norm_of_nonneg hM2_pos.le] at hle
    linarith
  have hσ_A : (toEuclideanLin A).singularValues 0 = σ₀ :=
    (singularValues_diagonal_fin_two hδ_pos.le hδ_le).1
  have htsvd : ‖((A + E).truncatedSVD 1).pinv.toEuclideanLin (b + e)‖ ≤ 2 := by
    rw [add_zero]
    have hbound := norm_truncatedSVD_pinv_add_le (E := 0) (e := e) (b := b) (A := A) (x := x)
      rfl (le_rfl : 1 ≤ 1) (by simpa [hσ_A] using hσ₀_pos)
    simp only [add_zero, norm_zero, zero_mul, zero_add, hx_norm, he_norm, Nat.sub_self, hσ_A]
      at hbound
    have hdiv : ε / σ₀ ≤ 1 := (div_le_one hσ₀_pos).mpr (by dsimp [σ₀]; linarith)
    linarith
  exact ⟨A, E, x, b, e, rfl, hx_norm, norm_zero, by rw [norm_zero]; positivity, he_norm.le,
    hblowup, htsvd⟩

end Witnesses

end Matrix
