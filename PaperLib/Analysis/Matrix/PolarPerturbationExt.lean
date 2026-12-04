module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Polar

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Li (1995) Polar Factor Perturbation Bound in Frobenius Norm

This module formalizes Ren-Cang Li's (1995) Frobenius-norm perturbation bound for the orthogonal
factor of the left polar decomposition `A = H * Q` of real square matrices, where `H` is positive
definite and `Q ∈ unitaryGroup (Fin r) ℝ` is orthogonal.

## Main declarations

* `Matrix.singularValue_min_pos_of_posDef_mul_unitary`: for `1 ≤ r`, `H.PosDef`, and
  `Q ∈ unitaryGroup (Fin r) ℝ`, the smallest singular value `(H * Q).singularValue (r - 1)` is
  strictly positive.
* `Matrix.eigenvalues_ge_singularValue_of_posDef_mul_unitary`: every eigenvalue of `H` dominates
  `(H * Q).singularValue (r - 1)`.
* `Matrix.frobeniusNorm_polar_unitary_sub_mul_sum_singularValue_le`: Li's sharp symmetric bound
  `((H * Q).singularValue (r - 1) + (H' * Q').singularValue (r - 1)) * ‖Q' - Q‖ ≤
  2 * ‖H' * Q' - H * Q‖`.
* `Matrix.frobeniusNorm_polar_unitary_sub_mul_le` and `Matrix.frobeniusNorm_polar_unitary_sub_le`:
  one-sided multiplicative and division forms
  `‖Q' - Q‖ ≤ (2 / (H * Q).singularValue (r - 1)) * ‖H' * Q' - H * Q‖`.
* `Matrix.GeneralLinearGroup.frobeniusNorm_polarUnitary_sub_le`: specialization to
  `Units.polarUnitary` on `GL (Fin r) ℝ`.
* `Matrix.polarPerturbation_sharp_witness_fin_two` and
  `Matrix.polarPerturbation_rotation_witness_fin_two`: concrete `Fin 2` non-vacuity, sharpness,
  and non-commuting rotation witnesses.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Matrix

section PrivateHelpers

private lemma mul_transpose_self_eq_one {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ unitaryGroup (Fin r) ℝ) : Q * Qᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff.mp hQ

private lemma transpose_mul_self_eq_one {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ unitaryGroup (Fin r) ℝ) : Qᵀ * Q = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff'.mp hQ

private lemma transpose_mem_unitaryGroup {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ unitaryGroup (Fin r) ℝ) : Qᵀ ∈ unitaryGroup (Fin r) ℝ := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.star_mem hQ

private lemma posDef_transpose_eq {r : ℕ} {H : Matrix (Fin r) (Fin r) ℝ} (hH : H.PosDef) :
    Hᵀ = H := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq

private lemma mul_toEuclideanLin_apply {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma frobenius_norm_sq_eq_sum_sq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin r, ∑ j : Fin r, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma frobenius_norm_unitary_mul_real {r : ℕ} (U : unitaryGroup (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin r) ℝ) : ‖(U : Matrix (Fin r) (Fin r) ℝ) * A‖ = ‖A‖ :=
  frobenius_norm_unitary_mul U A

private lemma frobenius_norm_mul_unitary_real {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (U : unitaryGroup (Fin r) ℝ) : ‖A * (U : Matrix (Fin r) (Fin r) ℝ)‖ = ‖A‖ :=
  frobenius_norm_mul_unitary A U

private lemma sylvester_polar_diff_eq {r : ℕ} {H H' Q Q' : Matrix (Fin r) (Fin r) ℝ}
    (hH : H.PosDef) (hH' : H'.PosDef) (hQ : Q ∈ unitaryGroup (Fin r) ℝ)
    (hQ' : Q' ∈ unitaryGroup (Fin r) ℝ) :
    H' * (Q' * Qᵀ - 1) + (Q' * Qᵀ - 1) * H =
      (H' * Q' - H * Q) * Qᵀ - Q' * (H' * Q' - H * Q)ᵀ := by
  have hQQ : Q * Qᵀ = 1 := mul_transpose_self_eq_one hQ
  have hQ'Q' : Q' * Q'ᵀ = 1 := mul_transpose_self_eq_one hQ'
  have hHt : Hᵀ = H := posDef_transpose_eq hH
  have hH't : H'ᵀ = H' := posDef_transpose_eq hH'
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.sub_mul, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    hHt, hH't, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q' Q'ᵀ H', hQQ, hQ'Q', Matrix.mul_one, Matrix.one_mul]
  abel

end PrivateHelpers

/-! ### 1. Eigenvalue–Singular-Value Lower Bound for Polar Factors -/

section EigenvalueSingularValue

/-- For `1 ≤ r`, `H.PosDef`, and orthogonal `Q ∈ unitaryGroup (Fin r) ℝ`, the matrix `H * Q` is
invertible and its smallest singular value `(H * Q).singularValue (r - 1)` is strictly positive. -/
theorem singularValue_min_pos_of_posDef_mul_unitary {r : ℕ} (hr : 1 ≤ r)
    {H Q : Matrix (Fin r) (Fin r) ℝ} (hH : H.PosDef) (hQ : Q ∈ unitaryGroup (Fin r) ℝ) :
    0 < (H * Q).singularValue (r - 1) := by
  have hunitH : IsUnit H := hH.isUnit
  have hunitQ : IsUnit Q := ⟨⟨Q, Qᵀ, mul_transpose_self_eq_one hQ, transpose_mul_self_eq_one hQ⟩,
    rfl⟩
  have hunit : IsUnit (H * Q) := hunitH.mul hunitQ
  have hdet : (H * Q).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det (H * Q)).mp hunit |>.ne_zero
  have hrank : (H * Q).rank = r := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  exact singularValue_pos_of_lt_rank (by omega)

/-- For `1 ≤ r`, `H.PosDef`, and orthogonal `Q ∈ unitaryGroup (Fin r) ℝ`, every eigenvalue of `H`
is at least `(H * Q).singularValue (r - 1)`. -/
theorem eigenvalues_ge_singularValue_of_posDef_mul_unitary {r : ℕ} (hr : 1 ≤ r)
    {H Q : Matrix (Fin r) (Fin r) ℝ} (hH : H.PosDef) (hQ : Q ∈ unitaryGroup (Fin r) ℝ)
    (j : Fin r) :
    (H * Q).singularValue (r - 1) ≤ hH.isHermitian.eigenvalues j := by
  let v : EuclideanSpace ℝ (Fin r) := hH.isHermitian.eigenvectorBasis j
  let w : EuclideanSpace ℝ (Fin r) := Qᵀ.toEuclideanLin v
  have hv_norm : ‖v‖ = 1 := hH.isHermitian.eigenvectorBasis.orthonormal.1 j
  have hw_norm : ‖w‖ = 1 := by
    have hQt : Qᵀ ∈ unitaryGroup (Fin r) ℝ := transpose_mem_unitaryGroup hQ
    have hnorm := ContinuousLinearMap.norm_map_of_mem_unitary
      (Unitary.map_mem (toEuclideanCLM (n := Fin r) (𝕜 := ℝ)) hQt) v
    simpa only [w, toEuclideanCLM_apply, hv_norm] using hnorm
  have hHQw : (H * Q).toEuclideanLin w = hH.isHermitian.eigenvalues j • v := by
    calc
      (H * Q).toEuclideanLin (Qᵀ.toEuclideanLin v)
          = (H * Q * Qᵀ).toEuclideanLin v := by rw [← mul_toEuclideanLin_apply]
      _ = H.toEuclideanLin v := by
          rw [Matrix.mul_assoc, mul_transpose_self_eq_one hQ, Matrix.mul_one]
      _ = hH.isHermitian.eigenvalues j • v := by
          ext i
          have hmv := congrFun (hH.isHermitian.mulVec_eigenvectorBasis j) i
          simpa [v, toLpLin_apply] using hmv
  have hlow := singularValue_min_mul_norm_le_norm_apply hr (H * Q) w
  rw [hw_norm, mul_one, hHQw, norm_smul, hv_norm, mul_one, Real.norm_eq_abs,
    abs_of_pos (hH.eigenvalues_pos j)] at hlow
  exact hlow

end EigenvalueSingularValue

/-! ### 2. Li (1995) Frobenius-Norm Polar Perturbation Theorems -/

section PolarPerturbation

/-- **Li (1995) symmetric polar perturbation bound (multiplicative form)**: for `H, H'` positive
definite and `Q, Q' ∈ unitaryGroup (Fin r) ℝ`,
`((H * Q).singularValue (r - 1) + (H' * Q').singularValue (r - 1)) * ‖Q' - Q‖ ≤
2 * ‖H' * Q' - H * Q‖`. -/
theorem frobeniusNorm_polar_unitary_sub_mul_sum_singularValue_le {r : ℕ}
    {H H' Q Q' : Matrix (Fin r) (Fin r) ℝ} (hH : H.PosDef) (hH' : H'.PosDef)
    (hQ : Q ∈ unitaryGroup (Fin r) ℝ) (hQ' : Q' ∈ unitaryGroup (Fin r) ℝ) :
    ((H * Q).singularValue (r - 1) + (H' * Q').singularValue (r - 1)) * ‖Q' - Q‖ ≤
      2 * ‖H' * Q' - H * Q‖ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hQeq : Q' = Q := Subsingleton.elim Q' Q
    simp only [hQeq, sub_self, norm_zero, mul_zero]
    positivity
  · set σ : ℝ := (H * Q).singularValue (r - 1)
    set σ' : ℝ := (H' * Q').singularValue (r - 1)
    set W : Matrix (Fin r) (Fin r) ℝ := Q' * Qᵀ
    set E : Matrix (Fin r) (Fin r) ℝ := H' * Q' - H * Q
    let U₁ : unitaryGroup (Fin r) ℝ := hH'.isHermitian.eigenvectorUnitary
    let U₂ : unitaryGroup (Fin r) ℝ := hH.isHermitian.eigenvectorUnitary
    let lam' : Fin r → ℝ := hH'.isHermitian.eigenvalues
    let lam : Fin r → ℝ := hH.isHermitian.eigenvalues
    have hU₁_diag : (U₁ : Matrix (Fin r) (Fin r) ℝ)ᵀ * H' * (U₁ : Matrix (Fin r) (Fin r) ℝ) =
        diagonal lam' := by
      have hspec := hH'.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
      simpa only [U₁, lam', Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
        star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose,
        RCLike.ofReal_real_eq_id, Function.id_comp] using hspec
    have hU₂_diag : (U₂ : Matrix (Fin r) (Fin r) ℝ)ᵀ * H * (U₂ : Matrix (Fin r) (Fin r) ℝ) =
        diagonal lam := by
      have hspec := hH.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
      simpa only [U₂, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
        star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose,
        RCLike.ofReal_real_eq_id, Function.id_comp] using hspec
    have hU₁_mul : (U₁ : Matrix (Fin r) (Fin r) ℝ) * (U₁ : Matrix (Fin r) (Fin r) ℝ)ᵀ = 1 :=
      mul_transpose_self_eq_one U₁.2
    have hU₂_mul : (U₂ : Matrix (Fin r) (Fin r) ℝ) * (U₂ : Matrix (Fin r) (Fin r) ℝ)ᵀ = 1 :=
      mul_transpose_self_eq_one U₂.2
    let X : Matrix (Fin r) (Fin r) ℝ :=
      (U₁ : Matrix (Fin r) (Fin r) ℝ)ᵀ * (W - 1) * (U₂ : Matrix (Fin r) (Fin r) ℝ)
    let Y : Matrix (Fin r) (Fin r) ℝ :=
      (U₁ : Matrix (Fin r) (Fin r) ℝ)ᵀ * (E * Qᵀ - Q' * Eᵀ) * (U₂ : Matrix (Fin r) (Fin r) ℝ)
    have hXY : diagonal lam' * X + X * diagonal lam = Y := by
      have hsyl := sylvester_polar_diff_eq hH hH' hQ hQ'
      calc
        diagonal lam' * X + X * diagonal lam
            = ((U₁ : Matrix (Fin r) (Fin r) ℝ)ᵀ * H' * (U₁ : Matrix (Fin r) (Fin r) ℝ)) * X +
                X * ((U₂ : Matrix (Fin r) (Fin r) ℝ)ᵀ * H * (U₂ : Matrix (Fin r) (Fin r) ℝ)) := by
              rw [hU₁_diag, hU₂_diag]
        _ = (U₁ : Matrix (Fin r) (Fin r) ℝ)ᵀ * H' *
                ((U₁ : Matrix (Fin r) (Fin r) ℝ) * (U₁ : Matrix (Fin r) (Fin r) ℝ)ᵀ) *
                (W - 1) * (U₂ : Matrix (Fin r) (Fin r) ℝ) +
              (U₁ : Matrix (Fin r) (Fin r) ℝ)ᵀ * (W - 1) *
                ((U₂ : Matrix (Fin r) (Fin r) ℝ) * (U₂ : Matrix (Fin r) (Fin r) ℝ)ᵀ) *
                H * (U₂ : Matrix (Fin r) (Fin r) ℝ) := by
              simp only [X, Matrix.mul_assoc]
        _ = (U₁ : Matrix (Fin r) (Fin r) ℝ)ᵀ * (H' * (W - 1) + (W - 1) * H) *
              (U₂ : Matrix (Fin r) (Fin r) ℝ) := by
              rw [hU₁_mul, hU₂_mul]
              simp only [Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = Y := by rw [hsyl]
    have hX_norm : ‖X‖ = ‖Q' - Q‖ := by
      have hW : W - 1 = (Q' - Q) * Qᵀ := by
        rw [Matrix.sub_mul, mul_transpose_self_eq_one hQ]
      rw [show X = ((star U₁ : unitaryGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
          (W - 1) * (U₂ : Matrix (Fin r) (Fin r) ℝ) from rfl,
        frobenius_norm_mul_unitary_real, frobenius_norm_unitary_mul_real, hW]
      exact frobenius_norm_mul_unitary_real (Q' - Q) ⟨Qᵀ, transpose_mem_unitaryGroup hQ⟩
    have hY_norm : ‖Y‖ ≤ 2 * ‖E‖ := by
      have hYeq : ‖Y‖ = ‖E * Qᵀ - Q' * Eᵀ‖ := by
        rw [show Y = ((star U₁ : unitaryGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
            (E * Qᵀ - Q' * Eᵀ) * (U₂ : Matrix (Fin r) (Fin r) ℝ) from rfl,
          frobenius_norm_mul_unitary_real, frobenius_norm_unitary_mul_real]
      have htri : ‖E * Qᵀ - Q' * Eᵀ‖ ≤ ‖E * Qᵀ‖ + ‖Q' * Eᵀ‖ := norm_sub_le _ _
      have hEQ : ‖E * Qᵀ‖ = ‖E‖ :=
        frobenius_norm_mul_unitary_real E ⟨Qᵀ, transpose_mem_unitaryGroup hQ⟩
      have hQE : ‖Q' * Eᵀ‖ = ‖E‖ := by
        rw [frobenius_norm_unitary_mul_real ⟨Q', hQ'⟩ Eᵀ, Matrix.frobenius_norm_transpose]
      rw [hYeq]
      linarith
    have hσ_nonneg : 0 ≤ σ + σ' :=
      add_nonneg ((H * Q).singularValue_nonneg _) ((H' * Q').singularValue_nonneg _)
    have hsq_le : ((σ + σ') * ‖Q' - Q‖) ^ 2 ≤ (2 * ‖E‖) ^ 2 := by
      rw [mul_pow, ← hX_norm, frobenius_norm_sq_eq_sum_sq X, Finset.mul_sum]
      calc
        ∑ i : Fin r, (σ + σ') ^ 2 * ∑ j : Fin r, (X i j) ^ 2
            ≤ ∑ i : Fin r, ∑ j : Fin r, (Y i j) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hle_eig : σ + σ' ≤ lam' i + lam j := by
                have h1 := eigenvalues_ge_singularValue_of_posDef_mul_unitary hr hH hQ j
                have h2 := eigenvalues_ge_singularValue_of_posDef_mul_unitary hr hH' hQ' i
                linarith
              have hsq_coeff : (σ + σ') ^ 2 ≤ (lam' i + lam j) ^ 2 :=
                pow_le_pow_left₀ hσ_nonneg hle_eig 2
              have hentry : (lam' i + lam j) * X i j = Y i j := by
                have h := congr_fun (congr_fun hXY i) j
                simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
                linarith
              calc
                (σ + σ') ^ 2 * (X i j) ^ 2
                    ≤ (lam' i + lam j) ^ 2 * (X i j) ^ 2 :=
                      mul_le_mul_of_nonneg_right hsq_coeff (sq_nonneg _)
                _ = ((lam' i + lam j) * X i j) ^ 2 := by ring
                _ = (Y i j) ^ 2 := by rw [hentry]
        _ = ‖Y‖ ^ 2 := (frobenius_norm_sq_eq_sum_sq Y).symm
        _ ≤ (2 * ‖E‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg Y) hY_norm 2
    exact (sq_le_sq₀ (mul_nonneg hσ_nonneg (norm_nonneg _))
      (mul_nonneg (by norm_num) (norm_nonneg _))).mp hsq_le

/-- **Li (1995) polar factor perturbation bound (multiplicative form)**: for `H, H'` positive
definite and `Q, Q' ∈ unitaryGroup (Fin r) ℝ`,
`(H * Q).singularValue (r - 1) * ‖Q' - Q‖ ≤ 2 * ‖H' * Q' - H * Q‖`. -/
theorem frobeniusNorm_polar_unitary_sub_mul_le {r : ℕ}
    {H H' Q Q' : Matrix (Fin r) (Fin r) ℝ} (hH : H.PosDef) (hH' : H'.PosDef)
    (hQ : Q ∈ unitaryGroup (Fin r) ℝ) (hQ' : Q' ∈ unitaryGroup (Fin r) ℝ) :
    (H * Q).singularValue (r - 1) * ‖Q' - Q‖ ≤ 2 * ‖H' * Q' - H * Q‖ := by
  have h1 := frobeniusNorm_polar_unitary_sub_mul_sum_singularValue_le hH hH' hQ hQ'
  have h2 : (H * Q).singularValue (r - 1) * ‖Q' - Q‖ ≤
      ((H * Q).singularValue (r - 1) + (H' * Q').singularValue (r - 1)) * ‖Q' - Q‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact le_add_of_nonneg_right ((H' * Q').singularValue_nonneg _)
  exact h2.trans h1

/-- **Li (1995) symmetric polar perturbation bound (division form)**: for `1 ≤ r`, `H, H'`
positive definite, and `Q, Q' ∈ unitaryGroup (Fin r) ℝ`,
`‖Q' - Q‖ ≤ (2 / ((H * Q).singularValue (r - 1) + (H' * Q').singularValue (r - 1))) *
‖H' * Q' - H * Q‖`. -/
theorem frobeniusNorm_polar_unitary_sub_le_div_sum {r : ℕ} (hr : 1 ≤ r)
    {H H' Q Q' : Matrix (Fin r) (Fin r) ℝ} (hH : H.PosDef) (hH' : H'.PosDef)
    (hQ : Q ∈ unitaryGroup (Fin r) ℝ) (hQ' : Q' ∈ unitaryGroup (Fin r) ℝ) :
    ‖Q' - Q‖ ≤
      (2 / ((H * Q).singularValue (r - 1) + (H' * Q').singularValue (r - 1))) *
        ‖H' * Q' - H * Q‖ := by
  have hpos : 0 < (H * Q).singularValue (r - 1) + (H' * Q').singularValue (r - 1) :=
    add_pos (singularValue_min_pos_of_posDef_mul_unitary hr hH hQ)
      (singularValue_min_pos_of_posDef_mul_unitary hr hH' hQ')
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
  exact frobeniusNorm_polar_unitary_sub_mul_sum_singularValue_le hH hH' hQ hQ'

/-- **Li (1995) polar factor perturbation bound (division form)**: for `1 ≤ r`, `H, H'` positive
definite, and `Q, Q' ∈ unitaryGroup (Fin r) ℝ`,
`‖Q' - Q‖ ≤ (2 / (H * Q).singularValue (r - 1)) * ‖H' * Q' - H * Q‖`. -/
theorem frobeniusNorm_polar_unitary_sub_le {r : ℕ} (hr : 1 ≤ r)
    {H H' Q Q' : Matrix (Fin r) (Fin r) ℝ} (hH : H.PosDef) (hH' : H'.PosDef)
    (hQ : Q ∈ unitaryGroup (Fin r) ℝ) (hQ' : Q' ∈ unitaryGroup (Fin r) ℝ) :
    ‖Q' - Q‖ ≤ (2 / (H * Q).singularValue (r - 1)) * ‖H' * Q' - H * Q‖ := by
  have hpos : 0 < (H * Q).singularValue (r - 1) :=
    singularValue_min_pos_of_posDef_mul_unitary hr hH hQ
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
  exact frobeniusNorm_polar_unitary_sub_mul_le hH hH' hQ hQ'

end PolarPerturbation

/-! ### 3. General Linear Group Specialization -/

namespace GeneralLinearGroup

/-- **Li (1995) symmetric polar perturbation bound on `GL (Fin r) ℝ` (multiplicative form)**:
`((A : Matrix _ _ ℝ).singularValue (r - 1) + (B : Matrix _ _ ℝ).singularValue (r - 1)) *
‖(Units.polarUnitary B : Matrix _ _ ℝ) - (Units.polarUnitary A : Matrix _ _ ℝ)‖ ≤
2 * ‖(B : Matrix _ _ ℝ) - (A : Matrix _ _ ℝ)‖`. -/
theorem frobeniusNorm_polarUnitary_sub_mul_sum_singularValue_le {r : ℕ} (A B : GL (Fin r) ℝ) :
    ((A : Matrix (Fin r) (Fin r) ℝ).singularValue (r - 1) +
        (B : Matrix (Fin r) (Fin r) ℝ).singularValue (r - 1)) *
      ‖(Units.polarUnitary B : Matrix (Fin r) (Fin r) ℝ) -
        (Units.polarUnitary A : Matrix (Fin r) (Fin r) ℝ)‖ ≤
      2 * ‖(B : Matrix (Fin r) (Fin r) ℝ) - (A : Matrix (Fin r) (Fin r) ℝ)‖ := by
  have hA := Units.sqrt_mul_star_mul_polarUnitary A
  have hB := Units.sqrt_mul_star_mul_polarUnitary B
  simpa only [hA, hB] using Matrix.frobeniusNorm_polar_unitary_sub_mul_sum_singularValue_le
    (posDef_sqrt_mul_star A) (posDef_sqrt_mul_star B)
    (Units.polarUnitary A).2 (Units.polarUnitary B).2

private lemma singularValue_min_pos_of_gl {r : ℕ} (hr : 1 ≤ r) (A : GL (Fin r) ℝ) :
    0 < (A : Matrix (Fin r) (Fin r) ℝ).singularValue (r - 1) := by
  simpa only [Units.sqrt_mul_star_mul_polarUnitary A] using
    Matrix.singularValue_min_pos_of_posDef_mul_unitary hr
      (posDef_sqrt_mul_star A) (Units.polarUnitary A).2

/-- **Li (1995) symmetric polar perturbation bound on `GL (Fin r) ℝ` (division form)**: for
`1 ≤ r`, `‖U_B - U_A‖ ≤ (2 / (σ_min(A) + σ_min(B))) * ‖B - A‖`. -/
theorem frobeniusNorm_polarUnitary_sub_le_div_sum {r : ℕ} (hr : 1 ≤ r) (A B : GL (Fin r) ℝ) :
    ‖(Units.polarUnitary B : Matrix (Fin r) (Fin r) ℝ) -
        (Units.polarUnitary A : Matrix (Fin r) (Fin r) ℝ)‖ ≤
      (2 / ((A : Matrix (Fin r) (Fin r) ℝ).singularValue (r - 1) +
          (B : Matrix (Fin r) (Fin r) ℝ).singularValue (r - 1))) *
        ‖(B : Matrix (Fin r) (Fin r) ℝ) - (A : Matrix (Fin r) (Fin r) ℝ)‖ := by
  have hpos : 0 < (A : Matrix (Fin r) (Fin r) ℝ).singularValue (r - 1) +
      (B : Matrix (Fin r) (Fin r) ℝ).singularValue (r - 1) :=
    add_pos (singularValue_min_pos_of_gl hr A) (singularValue_min_pos_of_gl hr B)
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
  exact frobeniusNorm_polarUnitary_sub_mul_sum_singularValue_le A B

/-- **Li (1995) polar factor perturbation bound on `GL (Fin r) ℝ`**: for `1 ≤ r` and invertible
real matrices `A, B : GL (Fin r) ℝ`,
`‖(Units.polarUnitary B : Matrix _ _ ℝ) - (Units.polarUnitary A : Matrix _ _ ℝ)‖ ≤
(2 / (A : Matrix _ _ ℝ).singularValue (r - 1)) *
‖(B : Matrix _ _ ℝ) - (A : Matrix _ _ ℝ)‖`. -/
theorem frobeniusNorm_polarUnitary_sub_le {r : ℕ} (hr : 1 ≤ r) (A B : GL (Fin r) ℝ) :
    ‖(Units.polarUnitary B : Matrix (Fin r) (Fin r) ℝ) -
        (Units.polarUnitary A : Matrix (Fin r) (Fin r) ℝ)‖ ≤
      (2 / (A : Matrix (Fin r) (Fin r) ℝ).singularValue (r - 1)) *
        ‖(B : Matrix (Fin r) (Fin r) ℝ) - (A : Matrix (Fin r) (Fin r) ℝ)‖ := by
  have hA := singularValue_min_pos_of_gl hr A
  have hB : 0 ≤ (B : Matrix (Fin r) (Fin r) ℝ).singularValue (r - 1) :=
    Matrix.singularValue_nonneg _ _
  refine (frobeniusNorm_polarUnitary_sub_le_div_sum hr A B).trans ?_
  gcongr
  linarith

end GeneralLinearGroup

/-! ### 4. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section FinTwoWitnesses

private lemma posDef_diagonal_fin_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [posDef_diagonal_iff]
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb

private lemma singularValue_one_diagonal_fin_two {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ).singularValue 1 = b := by
  rw [singularValue_def]
  have hd : ∀ i : Fin 2, 0 ≤ (![a, b] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> simp [hb, hb.trans hba]
  have hanti : Antitone (![a, b] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have h := Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (diagonal ![a, b]) ![a, b] hd hanti 1 1 (by simp) 1
  simpa using h

/-- Concrete `Fin 2` sharpness witness for Li's symmetric polar perturbation bound:
taking `H = H' = diagonal ![5, 2]`, `Q = 1`, and `Q' = diagonal ![1, -1]`, we have `Q' ≠ Q`,
`(H * Q).singularValue 1 = 2`, `(H' * Q').singularValue 1 = 2`, `‖Q' - Q‖ = 2`,
`‖H' * Q' - H * Q‖ = 4`, exact equality
`((H * Q).singularValue 1 + (H' * Q').singularValue 1) * ‖Q' - Q‖ = 2 * ‖H' * Q' - H * Q‖`,
and strict inequality in the one-sided `2 / σ_min` bound. -/
theorem polarPerturbation_sharp_witness_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![5, 2]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q' : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
    H.PosDef ∧ Q ∈ unitaryGroup (Fin 2) ℝ ∧ Q' ∈ unitaryGroup (Fin 2) ℝ ∧ Q' ≠ Q ∧
      (H * Q).singularValue 1 = 2 ∧ (H * Q').singularValue 1 = 2 ∧
      ‖Q' - Q‖ = 2 ∧ ‖H * Q' - H * Q‖ = 4 ∧
      ((H * Q).singularValue 1 + (H * Q').singularValue 1) * ‖Q' - Q‖ =
        2 * ‖H * Q' - H * Q‖ ∧
      ‖Q' - Q‖ < (2 / (H * Q).singularValue 1) * ‖H * Q' - H * Q‖ := by
  intro H Q Q'
  have hH : H.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
  have hQ : Q ∈ unitaryGroup (Fin 2) ℝ := one_mem _
  have hQ' : Q' ∈ unitaryGroup (Fin 2) ℝ := by
    rw [mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q']
  have hne : Q' ≠ Q := by
    intro h
    have h11 := congr_fun (congr_fun h 1) 1
    norm_num [Q', Q] at h11
  have hsv1 : (H * Q).singularValue 1 = 2 := by
    rw [Matrix.mul_one]
    exact singularValue_one_diagonal_fin_two (by norm_num) (by norm_num)
  have hsv2 : (H * Q').singularValue 1 = 2 := by
    rw [singularValue_def]
    have hd : ∀ i : Fin 2, 0 ≤ (![5, 2] : Fin 2 → ℝ) i := by
      intro i; fin_cases i <;> norm_num
    have hanti : Antitone (![5, 2] : Fin 2 → ℝ) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
      norm_num
    have h := Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (H * Q') ![5, 2] hd hanti 1 ⟨Q', hQ'⟩ (by simp [H]) 1
    simpa using h
  have hQdiff : ‖Q' - Q‖ = 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [frobenius_norm_sq_eq_sum_sq]
    simp [Q', Q, Fin.sum_univ_two]
    norm_num
  have hAdiff : ‖H * Q' - H * Q‖ = 4 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [frobenius_norm_sq_eq_sum_sq]
    simp [H, Q', Q, Fin.sum_univ_two]
    norm_num
  refine ⟨hH, hQ, hQ', hne, hsv1, hsv2, hQdiff, hAdiff, ?_, ?_⟩
  · rw [hsv1, hsv2, hQdiff, hAdiff]
    norm_num
  · rw [hsv1, hQdiff, hAdiff]
    norm_num

/-- Concrete `Fin 2` non-commuting rotation witness for the polar perturbation bound:
with `H = diagonal ![3, 1]`, `H' = diagonal ![4, 2]`, `Q = 1`, and the `π/2`-rotation
`Q' = !![0, -1; 1, 0]`, we have `Q' ≠ Q`, `(H * Q).singularValue 1 = 1`, `‖Q' - Q‖ = 2`,
`‖H' * Q' - H * Q‖ = √30`, and the bound `‖Q' - Q‖ ≤ (2 / (H * Q).singularValue 1) *
‖H' * Q' - H * Q‖` holds strictly and nontrivially. -/
theorem polarPerturbation_rotation_witness_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 1]
    let H' : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 2]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q' : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    H.PosDef ∧ H'.PosDef ∧ Q ∈ unitaryGroup (Fin 2) ℝ ∧ Q' ∈ unitaryGroup (Fin 2) ℝ ∧
      Q' ≠ Q ∧ (H * Q).singularValue 1 = 1 ∧ ‖Q' - Q‖ = 2 ∧
      ‖H' * Q' - H * Q‖ = Real.sqrt 30 ∧
      0 < ‖Q' - Q‖ ∧ ‖Q' - Q‖ < (2 / (H * Q).singularValue 1) * ‖H' * Q' - H * Q‖ := by
  intro H H' Q Q'
  have hH : H.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
  have hH' : H'.PosDef := posDef_diagonal_fin_two (by norm_num) (by norm_num)
  have hQ : Q ∈ unitaryGroup (Fin 2) ℝ := one_mem _
  have hQ' : Q' ∈ unitaryGroup (Fin 2) ℝ := by
    rw [mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q', Matrix.mul_apply, Fin.sum_univ_two]
  have hne : Q' ≠ Q := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [Q', Q] at h00
  have hsv : (H * Q).singularValue 1 = 1 := by
    rw [Matrix.mul_one]
    exact singularValue_one_diagonal_fin_two (by norm_num) (by norm_num)
  have hQdiff : ‖Q' - Q‖ = 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [frobenius_norm_sq_eq_sum_sq]
    simp [Q', Q, Fin.sum_univ_two]
    norm_num
  have hAdiff : ‖H' * Q' - H * Q‖ = Real.sqrt 30 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_sum_sq, Real.sq_sqrt (by norm_num)]
    simp [H, H', Q', Q, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  refine ⟨hH, hH', hQ, hQ', hne, hsv, hQdiff, hAdiff, ?_, ?_⟩
  · rw [hQdiff]; norm_num
  · rw [hsv, hQdiff, hAdiff]
    have hsqrt : (1 : ℝ) < Real.sqrt 30 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

end FinTwoWitnesses

end Matrix
