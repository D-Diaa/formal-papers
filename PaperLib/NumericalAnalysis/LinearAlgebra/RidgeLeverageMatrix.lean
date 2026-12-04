module

public import PaperLib.Analysis.Matrix.SpectralOperators
public import PaperLib.Probability.Concentration.RidgeLeverage

import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# PSD Ridge Leverage Scores, Effective Dimension, and Tail Eigenvalue Bounds

For finite positive semidefinite matrices `A : Matrix n n 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`) and
regularization `lam > 0`, this module develops the matrix-theoretic ridge leverage and effective
dimension API inside `namespace Matrix`:

1. **PSD ridge leverage scores (`psdRidgeLeverage`)**: diagonal entries
   `RCLike.re ((A * (shiftDiag A (lam : 𝕜))⁻¹) i i)`, real specialization, zero/diagonal
   evaluation, `[0, 1)` bounds, joint scale invariance, and equality with
   `Matrix.ridgeLeverageScore` for real Gram matrices `X * Xᵀ` and `Xᵀ * X`.
2. **PSD effective dimension (`psdEffectiveDim`)**: trace and eigenvalue formulas
   `∑ λ_j / (λ_j + lam)`, zero characterization, rank/dimension bounds, regularization
   antitonicity, Loewner monotonicity, and Cauchy interlacing bounds for principal submatrices
   and top-`b` spectral truncations `hA.spectralTrunc b`.
3. **Maximal degrees of freedom, tail condition number, and approximate scores**:
   `psdMaxDegFreedom`, `tailCondition` (including the shifted bound `≤ 2`), and
   `IsApproxRidgeLeverage` with exact and uniform constructions.
4. **Frangella–Tropp–Udell tail eigenvalue and tail sum bounds**: bounds on tail eigenvalues
   `eigenvalues₀ j ≤ lam`, tail sums `∑_{j ≥ k} λ_j ≤ k * lam`, and
   `2 * λ_r + r⁻¹ * ∑_{j ≥ r} λ_j ≤ (2 / 3) * rho` when `4 * psdEffectiveDim A rho ≤ r`.
5. **Concrete finite-dimensional witnesses**: `Fin 3` diagonal verification and `Fin 2`
   sharpness counterexamples.

## Main declarations

- `Matrix.psdRidgeLeverage`, `Matrix.psdRidgeLeverage_mul_transpose_eq_ridgeLeverageScore`,
  `Matrix.psdRidgeLeverage_nonneg`, `Matrix.psdRidgeLeverage_lt_one`,
  `Matrix.psdRidgeLeverage_smul_eq`.
- `Matrix.psdEffectiveDim`, `Matrix.psdEffectiveDim_eq_sum_eigenvalues₀`,
  `Matrix.psdEffectiveDim_mul_transpose_eq_statDim`, `Matrix.psdEffectiveDim_le_rank`,
  `Matrix.psdEffectiveDim_antitone_lam`, `Matrix.psdEffectiveDim_mono`,
  `Matrix.psdEffectiveDim_submatrix_le`, `Matrix.psdEffectiveDim_submatrix_le_spectralTrunc`,
  `Matrix.psdEffectiveDim_spectralTrunc_le`.
- `Matrix.psdMaxDegFreedom`, `Matrix.tailCondition`, `Matrix.tailCondition_shiftDiag_bound`,
  `Matrix.IsApproxRidgeLeverage`, `Matrix.isApproxRidgeLeverage_exact`,
  `Matrix.isApproxRidgeLeverage_uniform`.
- `Matrix.eigenvalues₀_le_of_two_mul_psdEffectiveDim_le`,
  `Matrix.tail_sum_eigenvalues₀_le_of_psdEffectiveDim_le`,
  `Matrix.two_mul_eigenvalue_add_inv_mul_tail_le_of_four_mul_psdEffectiveDim_le`.
- `Matrix.exists_psdRidgeLeverage_tailCondition_witness_fin_three`,
  `Matrix.exists_tail_eigenvalue_sharpness_fin_two`.
-/

public section

open scoped ComplexOrder Matrix MatrixOrder

namespace Matrix

/-! ### 1. PSD Ridge Leverage Scores -/

section PsdRidgeLeverage

/-- The `i`-th `lam`-ridge leverage score `RCLike.re ((A * (shiftDiag A lam)⁻¹) i i)` of a
square matrix `A : Matrix n n 𝕜`. -/
noncomputable def psdRidgeLeverage {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (lam : ℝ) (i : n) : ℝ :=
  RCLike.re ((A * (shiftDiag A (lam : 𝕜))⁻¹) i i)

/-- Definitional formula for `Matrix.psdRidgeLeverage`. -/
theorem psdRidgeLeverage_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (lam : ℝ) (i : n) :
    psdRidgeLeverage A lam i = RCLike.re ((A * (shiftDiag A (lam : 𝕜))⁻¹) i i) := by rfl

/-- Specialization of `Matrix.psdRidgeLeverage` to real matrices. -/
theorem psdRidgeLeverage_real {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (lam : ℝ) (i : n) :
    psdRidgeLeverage A lam i = (A * (shiftDiag A lam)⁻¹) i i := by
  rw [psdRidgeLeverage_def, RCLike.re_to_real, RCLike.ofReal_real_eq_id, id_eq]

/-- Every ridge leverage score of the zero matrix vanishes. -/
@[simp]
theorem psdRidgeLeverage_zero {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (lam : ℝ) (i : n) : psdRidgeLeverage (0 : Matrix n n 𝕜) lam i = 0 := by
  simp [psdRidgeLeverage_def]

/-- Exact ridge leverage score of a real diagonal matrix when every shifted diagonal entry is
nonzero. -/
theorem psdRidgeLeverage_diagonal {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {d : n → ℝ} {lam : ℝ} (hd : ∀ j : n, d j + lam ≠ 0) (i : n) :
    psdRidgeLeverage (diagonal fun j : n ↦ (d j : 𝕜)) lam i = d i / (d i + lam) := by
  let D : Matrix n n 𝕜 := diagonal fun j : n ↦ (d j : 𝕜)
  have hshift : shiftDiag D (lam : 𝕜) = diagonal fun j : n ↦ ((d j + lam : ℝ) : 𝕜) := by
    ext a b; by_cases hab : a = b <;> simp [D, shiftDiag_apply, hab, RCLike.ofReal_add]
  have hinv : (shiftDiag D (lam : 𝕜))⁻¹ =
      diagonal fun j : n ↦ (((d j + lam : ℝ) : 𝕜))⁻¹ := by
    rw [hshift]; refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun a ↦ mul_inv_cancel₀ (by exact_mod_cast hd a))
  have hmul : D * (shiftDiag D (lam : 𝕜))⁻¹ =
      diagonal fun j : n ↦ ((d j / (d j + lam) : ℝ) : 𝕜) := by
    rw [hinv, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun a ↦ by simp [div_eq_mul_inv, RCLike.ofReal_mul])
  rw [psdRidgeLeverage_def, hmul, diagonal_apply_eq, RCLike.ofReal_re]

private lemma cfc_sqrt_comm_shiftDiag_inv {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    let H := CFC.sqrt A
    let S := shiftDiag A (lam : 𝕜)
    H.IsHermitian ∧ H * H = A ∧ S.PosDef ∧ H * S⁻¹ = S⁻¹ * H ∧
      A * S⁻¹ = H * S⁻¹ * H ∧ A * S⁻¹ = 1 - (lam : 𝕜) • S⁻¹ := by
  intro H S
  have hH_herm : H.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hHH : H * H = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hS : S.PosDef := hA.shiftDiag_posDef hlam
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hHS : H * S = S * H := by
    have hHA : H * A = A * H := by rw [← hHH, Matrix.mul_assoc]
    simp only [S, shiftDiag_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hHA]
  have hH_inv : H * S⁻¹ = S⁻¹ * H := by
    calc H * S⁻¹ = (S⁻¹ * S) * (H * S⁻¹) := by rw [nonsing_inv_mul S hS_det, Matrix.one_mul]
      _ = S⁻¹ * (S * H) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (H * S) * S⁻¹ := by rw [hHS]
      _ = S⁻¹ * H * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * H := by rw [mul_nonsing_inv S hS_det, Matrix.mul_one]
  have hAS : A * S⁻¹ = H * S⁻¹ * H := by
    calc A * S⁻¹ = H * (H * S⁻¹) := by rw [← hHH, Matrix.mul_assoc]
      _ = H * (S⁻¹ * H) := by rw [hH_inv]
      _ = H * S⁻¹ * H := (Matrix.mul_assoc H S⁻¹ H).symm
  have hsub : A * S⁻¹ = 1 - (lam : 𝕜) • S⁻¹ := by
    have hA_eq : A = S - (lam : 𝕜) • (1 : Matrix n n 𝕜) := by
      simp only [S, shiftDiag_def, add_sub_cancel_right]
    rw [hA_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, mul_nonsing_inv S hS_det]
  exact ⟨hH_herm, hHH, hS, hH_inv, hAS, hsub⟩

private lemma posSemidef_mul_inv_shiftDiag {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (A * (shiftDiag A (lam : 𝕜))⁻¹).PosSemidef := by
  obtain ⟨hH_herm, _, hS, _, hAS, _⟩ := cfc_sqrt_comm_shiftDiag_inv hA hlam
  rw [hAS]
  nth_rewrite 2 [← hH_herm.eq]
  exact hS.inv.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt A)

/-- For a positive semidefinite matrix `A` and `0 < lam`, every ridge leverage score is
nonnegative. -/
theorem psdRidgeLeverage_nonneg {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (i : n) :
    0 ≤ psdRidgeLeverage A lam i := by
  have hq := (posSemidef_mul_inv_shiftDiag hA hlam).dotProduct_mulVec_nonneg
    (Pi.single i (1 : 𝕜))
  have hdiag : (star (Pi.single i (1 : 𝕜)) ⬝ᵥ
      ((A * (shiftDiag A (lam : 𝕜))⁻¹) *ᵥ Pi.single i (1 : 𝕜))) =
      (A * (shiftDiag A (lam : 𝕜))⁻¹) i i := by simp [dotProduct, mulVec, Pi.single_apply]
  rw [hdiag] at hq
  rw [psdRidgeLeverage_def]
  exact (RCLike.nonneg_iff.mp hq).1

/-- For a positive semidefinite matrix `A` and `0 < lam`, every ridge leverage score is strictly
less than `1`. -/
theorem psdRidgeLeverage_lt_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (i : n) :
    psdRidgeLeverage A lam i < 1 := by
  obtain ⟨_, _, hS, _, _, hsub⟩ := cfc_sqrt_comm_shiftDiag_inv hA hlam
  have hne : (Pi.single i (1 : 𝕜) : n → 𝕜) ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 i; simp at h
  have hpos := hS.inv.dotProduct_mulVec_pos hne
  have hdiag : (star (Pi.single i (1 : 𝕜)) ⬝ᵥ
      ((shiftDiag A (lam : 𝕜))⁻¹ *ᵥ Pi.single i (1 : 𝕜))) =
      (shiftDiag A (lam : 𝕜))⁻¹ i i := by simp [dotProduct, mulVec, Pi.single_apply]
  rw [hdiag] at hpos
  have hre_pos : 0 < RCLike.re ((shiftDiag A (lam : 𝕜))⁻¹ i i) := (RCLike.pos_iff.mp hpos).1
  rw [psdRidgeLeverage_def, hsub]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
    map_sub, RCLike.one_re, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
  linarith [mul_pos hlam hre_pos]

/-- For a positive semidefinite matrix `A` and `0 < lam`, every ridge leverage score is at most
`1`. -/
theorem psdRidgeLeverage_le_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (i : n) :
    psdRidgeLeverage A lam i ≤ 1 :=
  (psdRidgeLeverage_lt_one hA hlam i).le

/-- Joint positive scaling leaves ridge leverage scores invariant:
`psdRidgeLeverage ((c : 𝕜) • A) (c * lam) i = psdRidgeLeverage A lam i` for `0 < c`. -/
theorem psdRidgeLeverage_smul_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (lam : ℝ) {c : ℝ} (hc : 0 < c) (i : n) :
    psdRidgeLeverage ((c : 𝕜) • A) (c * lam) i = psdRidgeLeverage A lam i := by
  have hc0 : (c : 𝕜) ≠ 0 := by exact_mod_cast hc.ne'
  have hshift : shiftDiag ((c : 𝕜) • A) ((c * lam : ℝ) : 𝕜) =
      (c : 𝕜) • shiftDiag A (lam : 𝕜) := by
    simp only [shiftDiag_def, RCLike.ofReal_mul, smul_add, smul_smul]
  have hinv : ((c : 𝕜) • shiftDiag A (lam : 𝕜))⁻¹ =
      (c : 𝕜)⁻¹ • (shiftDiag A (lam : 𝕜))⁻¹ := by
    by_cases hunit : IsUnit (shiftDiag A (lam : 𝕜)).det
    · refine inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul,
        mul_nonsing_inv _ hunit]
    · have hnot : ¬ IsUnit ((c : 𝕜) • shiftDiag A (lam : 𝕜)).det := fun h ↦ hunit (by
        rw [det_smul, isUnit_iff_ne_zero] at h
        exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h))
      rw [nonsing_inv_apply_not_isUnit _ hnot, nonsing_inv_apply_not_isUnit _ hunit, smul_zero]
  rw [psdRidgeLeverage_def, psdRidgeLeverage_def, hshift, hinv, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_inv_cancel₀ hc0, one_smul]

/-- Rescaling regularization `lam > 0` to `1` preserves ridge leverage scores. -/
theorem psdRidgeLeverage_div_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) {lam : ℝ} (hlam : 0 < lam) (i : n) :
    psdRidgeLeverage ((lam⁻¹ : 𝕜) • A) 1 i = psdRidgeLeverage A lam i := by
  have h := psdRidgeLeverage_smul_eq A lam (inv_pos.mpr hlam) i
  rwa [RCLike.ofReal_inv, inv_mul_cancel₀ hlam.ne'] at h

/-- For any real matrix `X : Matrix n d ℝ` and `0 < lam`, the ridge leverage score of `X * Xᵀ`
at row `i : n` equals `Matrix.ridgeLeverageScore X lam i`. -/
theorem psdRidgeLeverage_mul_transpose_eq_ridgeLeverageScore {n d : Type*} [Fintype n]
    [DecidableEq n] [Fintype d] [DecidableEq d] (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam)
    (i : n) :
    psdRidgeLeverage (X * Xᵀ) lam i = ridgeLeverageScore X lam i := by
  have hXX : (X * Xᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose X
  have hGn_det : IsUnit (shiftDiag (X * Xᵀ) lam).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hXX.shiftDiag_posDef hlam).isUnit
  have hGd_det : IsUnit (ridgeGram X lam).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_ridgeGram X hlam).isUnit
  have hinter : X * ridgeGram X lam = shiftDiag (X * Xᵀ) lam * X := by
    simp only [ridgeGram_def, shiftDiag_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have hconj : (shiftDiag (X * Xᵀ) lam)⁻¹ * X = X * (ridgeGram X lam)⁻¹ := by
    calc (shiftDiag (X * Xᵀ) lam)⁻¹ * X
        = (shiftDiag (X * Xᵀ) lam)⁻¹ * (X * ridgeGram X lam) * (ridgeGram X lam)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hGd_det, Matrix.mul_one]
      _ = ((shiftDiag (X * Xᵀ) lam)⁻¹ * shiftDiag (X * Xᵀ) lam) * X * (ridgeGram X lam)⁻¹ := by
            rw [hinter]; simp only [Matrix.mul_assoc]
      _ = X * (ridgeGram X lam)⁻¹ := by rw [nonsing_inv_mul _ hGn_det, Matrix.one_mul]
  have hcomm : (X * Xᵀ) * (shiftDiag (X * Xᵀ) lam)⁻¹ =
      (shiftDiag (X * Xᵀ) lam)⁻¹ * (X * Xᵀ) := by
    have hsub : X * Xᵀ = shiftDiag (X * Xᵀ) lam - lam • (1 : Matrix n n ℝ) := by
      simp only [shiftDiag_def, add_sub_cancel_right]
    calc (X * Xᵀ) * (shiftDiag (X * Xᵀ) lam)⁻¹
        = (shiftDiag (X * Xᵀ) lam - lam • 1) * (shiftDiag (X * Xᵀ) lam)⁻¹ := by rw [← hsub]
      _ = 1 - lam • (shiftDiag (X * Xᵀ) lam)⁻¹ := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, mul_nonsing_inv _ hGn_det]
      _ = (shiftDiag (X * Xᵀ) lam)⁻¹ * (shiftDiag (X * Xᵀ) lam - lam • 1) := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, nonsing_inv_mul _ hGn_det]
      _ = (shiftDiag (X * Xᵀ) lam)⁻¹ * (X * Xᵀ) := by rw [← hsub]
  have hmat : (X * Xᵀ) * (shiftDiag (X * Xᵀ) lam)⁻¹ = X * (ridgeGram X lam)⁻¹ * Xᵀ := by
    rw [hcomm, ← Matrix.mul_assoc, hconj]
  have hsym : ∀ j k : d, (ridgeGram X lam)⁻¹ j k = (ridgeGram X lam)⁻¹ k j := fun j k ↦ by
    have hT : (ridgeGram X lam)⁻¹ᵀ = (ridgeGram X lam)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, (isSymm_ridgeGram X lam).eq]
    exact congrArg (fun M : Matrix d d ℝ ↦ M k j) hT
  rw [psdRidgeLeverage_real, hmat, ridgeLeverageScore_def]
  simp only [Matrix.mul_apply, dotProduct, mulVec, transpose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hsym j k]; ring

/-- For `X : Matrix d n ℝ` and `0 < lam`, the ridge leverage score of `Xᵀ * X` at `i : n`
equals `Matrix.ridgeLeverageScore Xᵀ lam i`. -/
theorem psdRidgeLeverage_transpose_mul_self_eq {d n : Type*} [Fintype d] [Fintype n]
    [DecidableEq n] [DecidableEq d] (X : Matrix d n ℝ) {lam : ℝ} (hlam : 0 < lam) (i : n) :
    psdRidgeLeverage (Xᵀ * X) lam i = ridgeLeverageScore Xᵀ lam i := by
  simpa only [transpose_transpose] using
    psdRidgeLeverage_mul_transpose_eq_ridgeLeverageScore Xᵀ hlam i

end PsdRidgeLeverage

/-! ### 2. PSD Effective Dimension -/

section PsdEffectiveDim

/-- The `lam`-effective dimension `∑ i : n, psdRidgeLeverage A lam i` of a square matrix
`A : Matrix n n 𝕜`. -/
noncomputable def psdEffectiveDim {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (lam : ℝ) : ℝ :=
  ∑ i : n, psdRidgeLeverage A lam i

/-- Definitional formula for `Matrix.psdEffectiveDim`. -/
theorem psdEffectiveDim_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (lam : ℝ) :
    psdEffectiveDim A lam = ∑ i : n, psdRidgeLeverage A lam i := by rfl

/-- The effective dimension of the zero matrix is `0`. -/
@[simp]
theorem psdEffectiveDim_zero {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (lam : ℝ) :
    psdEffectiveDim (0 : Matrix n n 𝕜) lam = 0 := by
  simp [psdEffectiveDim_def]

/-- Exact effective dimension of a real diagonal matrix when every shifted diagonal entry is
nonzero. -/
theorem psdEffectiveDim_diagonal {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {d : n → ℝ} {lam : ℝ} (hd : ∀ j : n, d j + lam ≠ 0) :
    psdEffectiveDim (diagonal fun j : n ↦ (d j : 𝕜)) lam = ∑ i : n, d i / (d i + lam) := by
  rw [psdEffectiveDim_def]
  exact Finset.sum_congr rfl fun i _ ↦ psdRidgeLeverage_diagonal hd i

/-- Trace formula `psdEffectiveDim A lam = RCLike.re (A * (shiftDiag A lam)⁻¹).trace`. -/
theorem psdEffectiveDim_eq_re_trace {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (lam : ℝ) :
    psdEffectiveDim A lam = RCLike.re (A * (shiftDiag A (lam : 𝕜))⁻¹).trace := by
  simp [psdEffectiveDim_def, psdRidgeLeverage_def, Matrix.trace, Matrix.diag, map_sum]

/-- Real trace formula `psdEffectiveDim A lam = (A * (shiftDiag A lam)⁻¹).trace`. -/
theorem psdEffectiveDim_eq_trace {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (lam : ℝ) :
    psdEffectiveDim A lam = (A * (shiftDiag A lam)⁻¹).trace := by
  rw [psdEffectiveDim_eq_re_trace, RCLike.re_to_real, RCLike.ofReal_real_eq_id, id_eq]

/-- For a real matrix `X : Matrix n d ℝ` and `0 < lam`, `psdEffectiveDim (X * Xᵀ) lam =
statDim X lam`. -/
theorem psdEffectiveDim_mul_transpose_eq_statDim {n d : Type*} [Fintype n] [DecidableEq n]
    [Fintype d] [DecidableEq d] (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) :
    psdEffectiveDim (X * Xᵀ) lam = statDim X lam := by
  rw [psdEffectiveDim_def, statDim_def]
  exact Finset.sum_congr rfl fun i _ ↦
    psdRidgeLeverage_mul_transpose_eq_ridgeLeverageScore X hlam i

/-- For a real matrix `X : Matrix n d ℝ` and any `lam : ℝ`, `psdEffectiveDim (Xᵀ * X) lam =
statDim X lam`. -/
theorem psdEffectiveDim_transpose_mul_self_eq_statDim {n d : Type*} [Fintype n] [Fintype d]
    [DecidableEq d] (X : Matrix n d ℝ) (lam : ℝ) :
    psdEffectiveDim (Xᵀ * X) lam = statDim X lam := by
  rw [psdEffectiveDim_eq_trace, sum_ridgeLeverageScore_eq_trace, Matrix.trace_mul_comm,
    shiftDiag_def, ← ridgeGram_def]

/-- Resolvent-trace identity for PSD effective dimension:
`psdEffectiveDim A lam = Fintype.card n - lam * RCLike.re (shiftDiag A lam)⁻¹.trace`. -/
theorem psdEffectiveDim_eq_card_sub_lam_mul_trace_inv {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    psdEffectiveDim A lam =
      (Fintype.card n : ℝ) - lam * RCLike.re (shiftDiag A (lam : 𝕜))⁻¹.trace := by
  obtain ⟨_, _, _, _, _, hsub⟩ := cfc_sqrt_comm_shiftDiag_inv hA hlam
  rw [psdEffectiveDim_eq_re_trace, hsub, trace_sub, trace_one, trace_smul, smul_eq_mul,
    map_sub, show (Fintype.card n : 𝕜) = ((Fintype.card n : ℝ) : 𝕜) by norm_cast,
    RCLike.ofReal_re, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]

/-- Eigenvalue representation of `psdEffectiveDim` in terms of decreasing eigenvalues
`eigenvalues₀`. -/
theorem psdEffectiveDim_eq_sum_eigenvalues₀ {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    psdEffectiveDim A lam =
      ∑ j : Fin (Fintype.card n),
        hA.isHermitian.eigenvalues₀ j / (hA.isHermitian.eigenvalues₀ j + lam) := by
  let S := shiftDiag A (lam : 𝕜)
  have hS : S.PosDef := hA.shiftDiag_posDef hlam
  have htr : RCLike.re S⁻¹.trace =
      ∑ j : Fin (Fintype.card n), (hA.isHermitian.eigenvalues₀ j + lam)⁻¹ := by
    rw [hS.inv.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    simp_rw [RCLike.ofReal_re]
    rw [← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))),
      ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hS.inv.isHermitian.eigenvalues_apply_equivOfCardEq, hS.eigenvalues₀_inv]
    simp only [Fin.revPerm_apply, IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀,
      hA.isHermitian.eigenvalues₀_shiftDiag]
  rw [psdEffectiveDim_eq_card_sub_lam_mul_trace_inv hA hlam, htr, Finset.mul_sum,
    show (Fintype.card n : ℝ) = ∑ _ : Fin (Fintype.card n), (1 : ℝ) by simp,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hden : 0 < hA.isHermitian.eigenvalues₀ j + lam :=
    add_pos_of_nonneg_of_pos (hA.eigenvalues₀_nonneg j) hlam
  field_simp [hden.ne']
  ring

/-- Eigenvalue representation of `psdEffectiveDim` in terms of `n`-indexed eigenvalues. -/
theorem psdEffectiveDim_eq_sum_eigenvalues {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    psdEffectiveDim A lam =
      ∑ i : n, hA.isHermitian.eigenvalues i / (hA.isHermitian.eigenvalues i + lam) := by
  rw [psdEffectiveDim_eq_sum_eigenvalues₀ hA hlam]
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hA.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm i), e.apply_symm_apply]

/-- Effective dimension is nonnegative for PSD `A` and `0 < lam`. -/
theorem psdEffectiveDim_nonneg {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ psdEffectiveDim A lam :=
  Finset.sum_nonneg fun i _ ↦ psdRidgeLeverage_nonneg hA hlam i

/-- For PSD `A` and `0 < lam`, `0 < psdEffectiveDim A lam ↔ A ≠ 0`. -/
theorem psdEffectiveDim_pos_iff {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    0 < psdEffectiveDim A lam ↔ A ≠ 0 := by
  rw [psdEffectiveDim_eq_sum_eigenvalues hA hlam, Finset.sum_pos_iff_of_nonneg fun i _ ↦
    div_nonneg (hA.eigenvalues_nonneg i)
      (add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hlam).le]
  constructor
  · rintro ⟨i, -, hpos⟩ h0
    have hz : hA.isHermitian.eigenvalues i = 0 := by
      rw [hA.isHermitian.eigenvalues_eq_zero_iff.mpr h0]; rfl
    simp [hz] at hpos
  · intro hne
    by_contra! hall
    refine hne (hA.isHermitian.eigenvalues_eq_zero_iff.mp (funext fun i ↦ ?_))
    have hi_nn := hA.eigenvalues_nonneg i
    by_contra hi_nz
    have hi_pos : 0 < hA.isHermitian.eigenvalues i := lt_of_le_of_ne hi_nn (Ne.symm hi_nz)
    linarith [hall i (Finset.mem_univ i), div_pos hi_pos (add_pos hi_pos hlam)]

/-- Effective dimension is at most `Fintype.card n`. -/
theorem psdEffectiveDim_le_card {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    psdEffectiveDim A lam ≤ (Fintype.card n : ℝ) := by
  rw [psdEffectiveDim_def]
  exact (Finset.sum_le_sum fun i _ ↦ psdRidgeLeverage_le_one hA hlam i).trans_eq (by simp)

/-- On a nonempty index type, `psdEffectiveDim A lam < Fintype.card n`. -/
theorem psdEffectiveDim_lt_card {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    psdEffectiveDim A lam < (Fintype.card n : ℝ) := by
  rw [psdEffectiveDim_def]
  exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
    psdRidgeLeverage_lt_one hA hlam i).trans_eq (by simp)

/-- Effective dimension is at most the matrix rank `A.rank`. -/
theorem psdEffectiveDim_le_rank {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    psdEffectiveDim A lam ≤ (A.rank : ℝ) := by
  rw [psdEffectiveDim_eq_sum_eigenvalues₀ hA hlam,
    hA.isHermitian.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
  let s := Finset.univ.filter fun j : Fin (Fintype.card n) ↦ hA.isHermitian.eigenvalues₀ j ≠ 0
  rw [← Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; simp [hj]]
  exact (Finset.sum_le_sum fun j _ ↦
    (div_le_one (add_pos_of_nonneg_of_pos (hA.eigenvalues₀_nonneg j) hlam)).mpr
      (by linarith [hA.eigenvalues₀_nonneg j])).trans_eq (by simp [s])

private lemma div_add_mono_left {lam x y : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / (x + lam) ≤ y / (y + lam) := by
  rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos hx hlam)
    (add_pos_of_nonneg_of_pos (hx.trans hxy) hlam)]
  nlinarith

private lemma eigenvalues₀_congr {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

/-- Effective dimension is antitone in the regularization parameter `lam > 0`. -/
theorem psdEffectiveDim_antitone_lam {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hle : lam₁ ≤ lam₂) :
    psdEffectiveDim A lam₂ ≤ psdEffectiveDim A lam₁ := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hle
  rw [psdEffectiveDim_eq_sum_eigenvalues₀ hA hlam₂, psdEffectiveDim_eq_sum_eigenvalues₀ hA hlam₁]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj := hA.eigenvalues₀_nonneg j
  rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos hj hlam₂) (add_pos_of_nonneg_of_pos hj hlam₁)]
  nlinarith

/-- Effective dimension is monotone in the Loewner partial order on PSD matrices. -/
theorem psdEffectiveDim_mono {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B)
    {lam : ℝ} (hlam : 0 < lam) :
    psdEffectiveDim A lam ≤ psdEffectiveDim B lam := by
  rw [psdEffectiveDim_eq_sum_eigenvalues₀ hA hlam, psdEffectiveDim_eq_sum_eigenvalues₀ hB hlam]
  refine Finset.sum_le_sum fun j _ ↦ div_add_mono_left hlam (hA.eigenvalues₀_nonneg j) ?_
  have hsub : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hC : (B - A).IsHermitian := hsub.isHermitian
  let lastIdx : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt j.pos Nat.one_pos⟩
  have hweyl := hA.isHermitian.le_eigenvalues₀_add hC (show (j : ℕ) + Fintype.card n ≤
    (j : ℕ) + (lastIdx : ℕ) + 1 by dsimp [lastIdx]; omega)
  have hcongr : (hA.isHermitian.add hC).eigenvalues₀ j = hB.isHermitian.eigenvalues₀ j :=
    congrFun (eigenvalues₀_congr (add_sub_cancel A B) (hA.isHermitian.add hC) hB.isHermitian) j
  linarith [hsub.eigenvalues₀_nonneg lastIdx]

/-- **Cauchy interlacing effective-dimension bound**: for any embedding `f : m ↪ n`, the
effective dimension of the principal submatrix `A.submatrix f f` is bounded by the sum of
`λ_j / (λ_j + lam)` over the top `|m|` eigenvalues of `A`. -/
theorem psdEffectiveDim_submatrix_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) (f : m ↪ n)
    {lam : ℝ} (hlam : 0 < lam) :
    psdEffectiveDim (A.submatrix f f) lam ≤
      ∑ j : Fin (Fintype.card m),
        hA.isHermitian.eigenvalues₀ (Fin.castLE (Fintype.card_le_of_embedding f) j) /
          (hA.isHermitian.eigenvalues₀
            (Fin.castLE (Fintype.card_le_of_embedding f) j) + lam) := by
  have hsub : (A.submatrix f f).PosSemidef := hA.submatrix f
  rw [psdEffectiveDim_eq_sum_eigenvalues₀ hsub hlam]
  refine Finset.sum_le_sum fun j _ ↦ div_add_mono_left hlam (hsub.eigenvalues₀_nonneg j) ?_
  have hle := (Interlaces.submatrix hA.isHermitian f).eigenvaluesInc_le j.rev
  have hcard : Fintype.card m ≤ Fintype.card n := Fintype.card_le_of_embedding f
  have hrev : (⟨j.rev.1 + (Fintype.card n - Fintype.card m), by
      have := j.rev.2; omega⟩ : Fin (Fintype.card n)) = (Fin.castLE hcard j).rev := by
    apply Fin.ext; simp only [Fin.val_rev, Fin.val_castLE]; have := j.2; omega
  rw [IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] at hle
  rw [hrev, IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] at hle
  exact hle

/-- Effective dimension of the top-`b` spectral truncation `hA.spectralTrunc b` for
`b ≤ Fintype.card n`. -/
theorem psdEffectiveDim_spectralTrunc_eq_sum {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) {b : ℕ} (hb : b ≤ Fintype.card n)
    {lam : ℝ} (hlam : 0 < lam) :
    psdEffectiveDim (hA.spectralTrunc b) lam =
      ∑ j : Fin b,
        hA.isHermitian.eigenvalues₀ (Fin.castLE hb j) /
          (hA.isHermitian.eigenvalues₀ (Fin.castLE hb j) + lam) := by
  rw [psdEffectiveDim_eq_sum_eigenvalues₀ (hA.spectralTrunc_posSemidef b) hlam]
  let s := Finset.univ.filter fun j : Fin (Fintype.card n) ↦ (j : ℕ) < b
  rw [← Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    have heig := hA.eigenvalues₀_spectralTrunc b j
    rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hj)] at heig; simp [heig]]
  refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun i _ ↦ ⟨Fin.castLE hb i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩,
      Fin.ext rfl⟩) fun j hj ↦ ?_
  have hj_lt : (j : ℕ) < b := (Finset.mem_filter.mp hj).2
  have heig := hA.eigenvalues₀_spectralTrunc b j
  rw [ite_eq_left_iff.mpr fun hge ↦ absurd hj_lt hge] at heig
  rw [show Fin.castLE hb ⟨j.1, hj_lt⟩ = j from Fin.ext rfl, heig]

/-- Effective dimension of a principal submatrix along `f : m ↪ n` is bounded above by the
effective dimension of the top-`|m|` spectral truncation of `A`. -/
theorem psdEffectiveDim_submatrix_le_spectralTrunc {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (f : m ↪ n) {lam : ℝ} (hlam : 0 < lam) :
    psdEffectiveDim (A.submatrix f f) lam ≤
      psdEffectiveDim (hA.spectralTrunc (Fintype.card m)) lam :=
  (psdEffectiveDim_submatrix_le hA f hlam).trans_eq
    (psdEffectiveDim_spectralTrunc_eq_sum hA (Fintype.card_le_of_embedding f) hlam).symm

/-- Spectral truncation does not increase the effective dimension:
`psdEffectiveDim (hA.spectralTrunc b) lam ≤ psdEffectiveDim A lam`. -/
theorem psdEffectiveDim_spectralTrunc_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    psdEffectiveDim (hA.spectralTrunc b) lam ≤ psdEffectiveDim A lam :=
  psdEffectiveDim_mono (hA.spectralTrunc_posSemidef b) hA (hA.spectralTrunc_le b) hlam

end PsdEffectiveDim

private lemma card_filter_lt_eq {N k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ i.1 < k).card = k := by
  simpa using Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    fun j _ ↦ ⟨Fin.castLE hk j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩

/-! ### 3. Maximal Degrees of Freedom, Tail Condition Number, and Approximate Scores -/

section MaxDegFreedomAndTailCondition

/-- The `lam`-maximal degrees of freedom `d_max^lam(A) = |n| * max_i psdRidgeLeverage A lam i`
(defaulting to `0` when `n` is empty). -/
noncomputable def psdMaxDegFreedom {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (lam : ℝ) : ℝ :=
  if h : (Finset.univ : Finset n).Nonempty then
    (Fintype.card n : ℝ) * Finset.univ.sup' h (fun i ↦ psdRidgeLeverage A lam i)
  else 0

/-- Definitional formula for `Matrix.psdMaxDegFreedom`. -/
theorem psdMaxDegFreedom_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (lam : ℝ) :
    psdMaxDegFreedom A lam =
      if h : (Finset.univ : Finset n).Nonempty then
        (Fintype.card n : ℝ) * Finset.univ.sup' h (fun i ↦ psdRidgeLeverage A lam i)
      else 0 := by rfl

/-- On the zero matrix, `psdMaxDegFreedom` vanishes. -/
@[simp]
theorem psdMaxDegFreedom_zero {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (lam : ℝ) :
    psdMaxDegFreedom (0 : Matrix n n 𝕜) lam = 0 := by
  rw [psdMaxDegFreedom_def]
  split_ifs with h <;> simp

/-- Unfolding `psdMaxDegFreedom` on a nonempty finite index type. -/
theorem psdMaxDegFreedom_eq_of_nonempty {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix n n 𝕜) (lam : ℝ) :
    psdMaxDegFreedom A lam =
      (Fintype.card n : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ psdRidgeLeverage A lam i) := by
  rw [psdMaxDegFreedom_def]; split_ifs with h
  · rfl
  · exact absurd Finset.univ_nonempty h

/-- For PSD `A` and `0 < lam`, `0 ≤ psdMaxDegFreedom A lam`. -/
theorem psdMaxDegFreedom_nonneg {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ psdMaxDegFreedom A lam := by
  rw [psdMaxDegFreedom_def]; split_ifs with h
  · obtain ⟨i₀, hi₀⟩ := h
    exact mul_nonneg (Nat.cast_nonneg _)
      ((psdRidgeLeverage_nonneg hA hlam i₀).trans
        (Finset.le_sup' (fun i ↦ psdRidgeLeverage A lam i) hi₀))
  · exact le_rfl

/-- Effective dimension is bounded above by `psdMaxDegFreedom`. -/
theorem psdEffectiveDim_le_psdMaxDegFreedom {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (lam : ℝ) :
    psdEffectiveDim A lam ≤ psdMaxDegFreedom A lam := by
  by_cases hne : Nonempty n
  · rw [psdEffectiveDim_def, psdMaxDegFreedom_eq_of_nonempty]
    let M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ psdRidgeLeverage A lam i)
    exact (Finset.sum_le_sum (g := fun _ ↦ M) fun i _ ↦
      Finset.le_sup' _ (Finset.mem_univ i)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  · rw [not_nonempty_iff] at hne
    have hemp : ¬ (Finset.univ : Finset n).Nonempty := by simp
    rw [psdEffectiveDim_def, psdMaxDegFreedom_def, dite_eq_right_iff.mpr fun h ↦ absurd h hemp,
      Finset.univ_eq_empty, Finset.sum_empty]

/-- Entrywise bound `(Fintype.card n : ℝ) * psdRidgeLeverage A lam i ≤ psdMaxDegFreedom A lam`. -/
theorem mul_psdRidgeLeverage_le_psdMaxDegFreedom {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (A : Matrix n n 𝕜) (lam : ℝ) (i : n) :
    (Fintype.card n : ℝ) * psdRidgeLeverage A lam i ≤ psdMaxDegFreedom A lam := by
  have hne : Nonempty n := ⟨i⟩
  rw [psdMaxDegFreedom_eq_of_nonempty]
  exact mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun j ↦ psdRidgeLeverage A lam j) (Finset.mem_univ i))
    (Nat.cast_nonneg _)

/-- For PSD `A` and `0 < lam`, `psdMaxDegFreedom A lam ≤ Fintype.card n`. -/
theorem psdMaxDegFreedom_le_card {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    psdMaxDegFreedom A lam ≤ (Fintype.card n : ℝ) := by
  rw [psdMaxDegFreedom_def]; split_ifs with h
  · exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (Finset.sup'_le h _ fun i _ ↦ psdRidgeLeverage_le_one hA hlam i)
  · exact Nat.cast_nonneg _

/-- The `(k, r)`-tail condition number `((r - k)⁻¹ * ∑_{j ≥ k} λ_j(A)) / λ_min^+(A)` of a
Hermitian matrix `A`, defaulting to `0` when `r ≤ k` or `hA.posMinEigenvalue = 0`. -/
noncomputable def tailCondition {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (hA : A.IsHermitian) (k r : ℕ) : ℝ :=
  if r ≤ k ∨ hA.posMinEigenvalue = 0 then 0
  else ((r - k : ℕ) : ℝ)⁻¹ * (∑ j : Fin (Fintype.card n) with k ≤ j.1, hA.eigenvalues₀ j) /
    hA.posMinEigenvalue

/-- Definitional formula for `Matrix.tailCondition`. -/
theorem tailCondition_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (hA : A.IsHermitian) (k r : ℕ) :
    tailCondition A hA k r =
      if r ≤ k ∨ hA.posMinEigenvalue = 0 then 0
      else ((r - k : ℕ) : ℝ)⁻¹ *
          (∑ j : Fin (Fintype.card n) with k ≤ j.1, hA.eigenvalues₀ j) /
        hA.posMinEigenvalue := by rfl

/-- `tailCondition` depends only on the matrix `A`, not on the Hermiticity proof. -/
theorem tailCondition_congr {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) (k r : ℕ) :
    tailCondition A hA k r = tailCondition B hB k r := by
  subst h; rfl

/-- `tailCondition` is nonnegative for every PSD matrix. -/
theorem tailCondition_nonneg {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (k r : ℕ) :
    0 ≤ tailCondition A hA.isHermitian k r := by
  rw [tailCondition_def]; split_ifs
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun j _ ↦ hA.eigenvalues₀_nonneg j))
      hA.isHermitian.posMinEigenvalue_nonneg

/-- For a positive definite matrix on a nonempty index type and `k < r`, `tailCondition` replaces
`posMinEigenvalue` by `minEigenvalue`. -/
theorem tailCondition_eq_posDef {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n 𝕜} (hA : A.PosDef) {k r : ℕ} (hkr : k < r) :
    tailCondition A hA.isHermitian k r =
      ((r - k : ℕ) : ℝ)⁻¹ *
          (∑ j : Fin (Fintype.card n) with k ≤ j.1, hA.isHermitian.eigenvalues₀ j) /
        hA.isHermitian.minEigenvalue := by
  have hpos := hA.minEigenvalue_pos
  rw [tailCondition_def, hA.posMinEigenvalue_eq_minEigenvalue]
  split_ifs with h
  · rcases h with hle | h0 <;> [omega; exact absurd h0 hpos.ne']
  · rfl

/-- **Shifted tail condition bound**: if `A.PosSemidef`, `0 < lam`, and every eigenvalue
`eigenvalues₀ j` with `k ≤ j.1` is at most `lam`, then
`tailCondition (shiftDiag A lam) _ k (Fintype.card n) ≤ 2`. -/
theorem tailCondition_shiftDiag_bound {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) {k : ℕ}
    (hle : ∀ j : Fin (Fintype.card n), k ≤ j.1 → hA.isHermitian.eigenvalues₀ j ≤ lam) :
    tailCondition (shiftDiag A (lam : 𝕜)) (hA.isHermitian.shiftDiag_real lam) k
      (Fintype.card n) ≤ 2 := by
  by_cases hkn : Fintype.card n ≤ k
  · rw [tailCondition_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hkn) h]; norm_num
  · have hlt : k < Fintype.card n := Nat.lt_of_not_le hkn
    have hne : Nonempty n := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le k) hlt)
    let B := shiftDiag A (lam : 𝕜)
    have hB_pd : B.PosDef := hA.shiftDiag_posDef hlam
    have hB_eq : hB_pd.isHermitian = hA.isHermitian.shiftDiag_real lam := rfl
    rw [tailCondition_congr rfl (hA.isHermitian.shiftDiag_real lam) hB_pd.isHermitian,
      tailCondition_eq_posDef hB_pd hlt]
    have hmin_ge : lam ≤ hB_pd.isHermitian.minEigenvalue := by
      rw [hB_pd.isHermitian.minEigenvalue_eq_eigenvalues₀_last, hB_eq,
        hA.isHermitian.eigenvalues₀_shiftDiag]
      linarith [hA.eigenvalues₀_nonneg
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩]
    let s₁ := Finset.univ.filter fun j : Fin (Fintype.card n) ↦ j.1 < k
    let s₂ := Finset.univ.filter fun j : Fin (Fintype.card n) ↦ k ≤ j.1
    have hdisj : Disjoint s₁ s₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : s₁ ∪ s₂ = Finset.univ := by ext j; simp [s₁, s₂, Nat.lt_or_ge]
    have hcard_s : s₂.card = Fintype.card n - k := by
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, card_filter_lt_eq hlt.le] at htot; omega
    have hsum_le : ∑ j ∈ s₂, hB_pd.isHermitian.eigenvalues₀ j ≤
        ((Fintype.card n - k : ℕ) : ℝ) * (2 * lam) :=
      (Finset.sum_le_sum (g := fun _ ↦ 2 * lam) fun j hj ↦ by
        rw [hB_eq, hA.isHermitian.eigenvalues₀_shiftDiag]
        linarith [hle j (Finset.mem_filter.mp hj).2]).trans_eq
        (by rw [Finset.sum_const, hcard_s, nsmul_eq_mul])
    have hdiff_pos : (0 : ℝ) < ((Fintype.card n - k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
    have havg_le : ((Fintype.card n - k : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ s₂, hB_pd.isHermitian.eigenvalues₀ j ≤ 2 * lam :=
      (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hdiff_pos.le)).trans_eq
        (by field_simp [hdiff_pos.ne'])
    exact (div_le_div₀ (by positivity) havg_le hlam hmin_ge).trans_eq (by field_simp [hlam.ne'])

/-- Predicate stating that `lTilde : n → ℝ` gives `c`-approximate ridge leverage scores of `A`
at regularization `lam`: `1 ≤ c`, `psdRidgeLeverage A lam i ≤ lTilde i` for all `i`, and
`∑ i, lTilde i ≤ c * psdEffectiveDim A lam`. -/
def IsApproxRidgeLeverage {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (lam c : ℝ) (lTilde : n → ℝ) : Prop :=
  1 ≤ c ∧ (∀ i : n, psdRidgeLeverage A lam i ≤ lTilde i) ∧
    ∑ i : n, lTilde i ≤ c * psdEffectiveDim A lam

/-- Characterization of `Matrix.IsApproxRidgeLeverage`. -/
@[simp, grind =]
theorem isApproxRidgeLeverage_iff {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (lam c : ℝ) (lTilde : n → ℝ) :
    IsApproxRidgeLeverage A lam c lTilde ↔
      1 ≤ c ∧ (∀ i : n, psdRidgeLeverage A lam i ≤ lTilde i) ∧
        ∑ i : n, lTilde i ≤ c * psdEffectiveDim A lam := Iff.rfl

/-- Lower bound `1 ≤ c` extracted from `IsApproxRidgeLeverage`. -/
theorem IsApproxRidgeLeverage.one_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} {lam c : ℝ} {lTilde : n → ℝ}
    (h : IsApproxRidgeLeverage A lam c lTilde) : 1 ≤ c := h.1

/-- Pointwise upper domination `psdRidgeLeverage A lam i ≤ lTilde i`. -/
theorem IsApproxRidgeLeverage.le_apply {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} {lam c : ℝ} {lTilde : n → ℝ}
    (h : IsApproxRidgeLeverage A lam c lTilde) (i : n) :
    psdRidgeLeverage A lam i ≤ lTilde i := h.2.1 i

/-- Total sum bound `∑ i, lTilde i ≤ c * psdEffectiveDim A lam`. -/
theorem IsApproxRidgeLeverage.sum_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} {lam c : ℝ} {lTilde : n → ℝ}
    (h : IsApproxRidgeLeverage A lam c lTilde) :
    ∑ i : n, lTilde i ≤ c * psdEffectiveDim A lam := h.2.2

/-- Nonnegativity of approximate ridge leverage scores for PSD `A` and `0 < lam`. -/
theorem IsApproxRidgeLeverage.nonneg {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam c : ℝ} (hlam : 0 < lam) {lTilde : n → ℝ}
    (h : IsApproxRidgeLeverage A lam c lTilde) (i : n) : 0 ≤ lTilde i :=
  (psdRidgeLeverage_nonneg hA hlam i).trans (h.le_apply i)

/-- The exact ridge leverage scores are `1`-approximate ridge leverage scores. -/
theorem isApproxRidgeLeverage_exact {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (lam : ℝ) :
    IsApproxRidgeLeverage A lam 1 (psdRidgeLeverage A lam) := by
  refine ⟨le_rfl, fun _ ↦ le_rfl, ?_⟩; rw [one_mul, ← psdEffectiveDim_def]

/-- Uniform upper bounds `fun _ ↦ psdMaxDegFreedom A lam / Fintype.card n` form a
`(psdMaxDegFreedom A lam / psdEffectiveDim A lam)`-approximate ridge leverage family when
`A.PosSemidef`, `A ≠ 0`, `0 < lam`, and `[Nonempty n]`. -/
theorem isApproxRidgeLeverage_uniform {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hAne : A ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) :
    IsApproxRidgeLeverage A lam (psdMaxDegFreedom A lam / psdEffectiveDim A lam)
      (fun _ : n ↦ psdMaxDegFreedom A lam / (Fintype.card n : ℝ)) := by
  have hdim_pos : 0 < psdEffectiveDim A lam := (psdEffectiveDim_pos_iff hA hlam).mpr hAne
  have hcard_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨(one_le_div hdim_pos).mpr (psdEffectiveDim_le_psdMaxDegFreedom A lam),
    fun i ↦ (le_div_iff₀ hcard_pos).mpr ?_, ?_⟩
  · simpa only [mul_comm] using mul_psdRidgeLeverage_le_psdMaxDegFreedom A lam i
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hcard_pos.ne', div_mul_cancel₀ _ hdim_pos.ne']

end MaxDegFreedomAndTailCondition

/-! ### 4. Frangella–Tropp–Udell Tail Eigenvalue and Tail Sum Bounds -/

section TailEigenvalueBounds

private lemma psdEffectiveDim_split_lower_bound {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    {k : ℕ} (hk : k < Fintype.card n) :
    let α := hA.isHermitian.eigenvalues₀ ⟨k, hk⟩
    (k : ℝ) * (α / (α + lam)) +
      (α + lam)⁻¹ * ∑ j : Fin (Fintype.card n) with k ≤ j.1, hA.isHermitian.eigenvalues₀ j ≤
      psdEffectiveDim A lam := by
  intro α
  let s₁ := Finset.univ.filter fun i : Fin (Fintype.card n) ↦ i.1 < k
  let s₂ := Finset.univ.filter fun j : Fin (Fintype.card n) ↦ k ≤ j.1
  have hα : 0 ≤ α := hA.eigenvalues₀_nonneg ⟨k, hk⟩
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : s₁ ∪ s₂ = Finset.univ := by ext i; simp [s₁, s₂, Nat.lt_or_ge]
  let g : Fin (Fintype.card n) → ℝ :=
    fun j ↦ hA.isHermitian.eigenvalues₀ j / (hA.isHermitian.eigenvalues₀ j + lam)
  have hsplit : psdEffectiveDim A lam = ∑ i ∈ s₁, g i + ∑ j ∈ s₂, g j := by
    rw [psdEffectiveDim_eq_sum_eigenvalues₀ hA hlam, ← hunion, Finset.sum_union hdisj]
  have h1 : (k : ℝ) * (α / (α + lam)) ≤ ∑ i ∈ s₁, g i := by
    calc (k : ℝ) * (α / (α + lam)) = (s₁.card : ℝ) * (α / (α + lam)) := by
          rw [card_filter_lt_eq hk.le]
      _ = ∑ _ ∈ s₁, (α / (α + lam)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ s₁, g i := Finset.sum_le_sum fun i hi ↦ div_add_mono_left hlam hα
          (hA.isHermitian.eigenvalues₀_antitone
            (Fin.le_def.mpr (Finset.mem_filter.mp hi).2.le))
  have h2 : (α + lam)⁻¹ * ∑ j ∈ s₂, hA.isHermitian.eigenvalues₀ j ≤ ∑ j ∈ s₂, g j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le_α : hA.isHermitian.eigenvalues₀ j ≤ α :=
      hA.isHermitian.eigenvalues₀_antitone (Fin.le_def.mpr (Finset.mem_filter.mp hj).2)
    have hj_nn : 0 ≤ hA.isHermitian.eigenvalues₀ j := hA.eigenvalues₀_nonneg j
    have hj_den : 0 < hA.isHermitian.eigenvalues₀ j + lam := add_pos_of_nonneg_of_pos hj_nn hlam
    dsimp only [g]; rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hj_den (by linarith)) hj_nn
  rw [hsplit]; exact add_le_add h1 h2

/-- **Tail eigenvalue threshold**: if `2 * psdEffectiveDim A lam ≤ j + 1`, then
`hA.isHermitian.eigenvalues₀ j ≤ lam`. -/
theorem eigenvalues₀_le_of_two_mul_psdEffectiveDim_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (j : Fin (Fintype.card n)) (h2 : 2 * psdEffectiveDim A lam ≤ (j.1 : ℝ) + 1) :
    hA.isHermitian.eigenvalues₀ j ≤ lam := by
  let α := hA.isHermitian.eigenvalues₀ j
  have hα : 0 ≤ α := hA.eigenvalues₀_nonneg j
  have hαlam : 0 < α + lam := add_pos_of_nonneg_of_pos hα hlam
  let s := Finset.univ.filter fun i : Fin (Fintype.card n) ↦ i.1 < j.1 + 1
  have hcard : s.card = j.1 + 1 := card_filter_lt_eq j.isLt
  have hlow : ((j.1 : ℝ) + 1) * (α / (α + lam)) ≤ psdEffectiveDim A lam := by
    rw [psdEffectiveDim_eq_sum_eigenvalues₀ hA hlam]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ ↦
      div_nonneg (hA.eigenvalues₀_nonneg i)
        (add_pos_of_nonneg_of_pos (hA.eigenvalues₀_nonneg i) hlam).le
    refine le_trans ?_ hsub
    calc ((j.1 : ℝ) + 1) * (α / (α + lam)) = (s.card : ℝ) * (α / (α + lam)) := by
          rw [hcard, Nat.cast_add, Nat.cast_one]
      _ = ∑ _ ∈ s, (α / (α + lam)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, hA.isHermitian.eigenvalues₀ i / (hA.isHermitian.eigenvalues₀ i + lam) :=
          Finset.sum_le_sum fun i hi ↦ div_add_mono_left hlam hα
            (hA.isHermitian.eigenvalues₀_antitone
              (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hi).2)))
  have hjpos : (0 : ℝ) < (j.1 : ℝ) + 1 := by positivity
  have hhalf : 2 * (α / (α + lam)) ≤ 1 := by nlinarith
  have hdiv : 2 * α ≤ α + lam := by
    have := mul_le_mul_of_nonneg_right hhalf hαlam.le
    calc 2 * α = 2 * (α / (α + lam)) * (α + lam) := by field_simp [hαlam.ne']
      _ ≤ 1 * (α + lam) := this
      _ = α + lam := one_mul _
  linarith

/-- **Index-tail eigenvalue threshold**: if `2 * psdEffectiveDim A lam ≤ k`, then every
eigenvalue `eigenvalues₀ j` with `k ≤ j.1` satisfies `hA.isHermitian.eigenvalues₀ j ≤ lam`. -/
theorem eigenvalues₀_le_of_le_and_two_mul_psdEffectiveDim_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (k : ℕ) (h2 : 2 * psdEffectiveDim A lam ≤ (k : ℝ)) (j : Fin (Fintype.card n))
    (hj : k ≤ j.1) :
    hA.isHermitian.eigenvalues₀ j ≤ lam :=
  eigenvalues₀_le_of_two_mul_psdEffectiveDim_le hA hlam j
    (h2.trans (by exact_mod_cast Nat.le_succ_of_le hj))

/-- **Tail eigenvalue sum bound**: if `psdEffectiveDim A lam ≤ k`, then
`∑ j with k ≤ j.1, hA.isHermitian.eigenvalues₀ j ≤ k * lam`. -/
theorem tail_sum_eigenvalues₀_le_of_psdEffectiveDim_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (k : ℕ) (hk : psdEffectiveDim A lam ≤ (k : ℝ)) :
    ∑ j : Fin (Fintype.card n) with k ≤ j.1, hA.isHermitian.eigenvalues₀ j ≤ (k : ℝ) * lam := by
  by_cases hkn : k < Fintype.card n
  · set α := hA.isHermitian.eigenvalues₀ ⟨k, hkn⟩
    set S := ∑ j : Fin (Fintype.card n) with k ≤ j.1, hA.isHermitian.eigenvalues₀ j
    have hαlam : 0 < α + lam := add_pos_of_nonneg_of_pos (hA.eigenvalues₀_nonneg ⟨k, hkn⟩) hlam
    have hmul := mul_le_mul_of_nonneg_right
      ((psdEffectiveDim_split_lower_bound hA hlam hkn).trans hk) hαlam.le
    have hlhs : ((k : ℝ) * (α / (α + lam)) + (α + lam)⁻¹ * S) * (α + lam) = (k : ℝ) * α + S := by
      field_simp [hαlam.ne']
    rw [hlhs] at hmul; linarith
  · have hemp : Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ k ≤ j.1) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hemp, Finset.sum_empty]; positivity

/-- **Average tail eigenvalue bound**: if `0 < k` and `psdEffectiveDim A lam ≤ k`, then
`k⁻¹ * ∑ j with k ≤ j.1, hA.isHermitian.eigenvalues₀ j ≤ lam`. -/
theorem inv_mul_tail_eigenvalues₀_le_of_psdEffectiveDim_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    {k : ℕ} (hk0 : 0 < k) (hk : psdEffectiveDim A lam ≤ (k : ℝ)) :
    (k : ℝ)⁻¹ * ∑ j : Fin (Fintype.card n) with k ≤ j.1, hA.isHermitian.eigenvalues₀ j ≤ lam := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  calc (k : ℝ)⁻¹ * ∑ j : Fin (Fintype.card n) with k ≤ j.1, hA.isHermitian.eigenvalues₀ j
      ≤ (k : ℝ)⁻¹ * ((k : ℝ) * lam) :=
        mul_le_mul_of_nonneg_left (tail_sum_eigenvalues₀_le_of_psdEffectiveDim_le hA hlam k hk)
          (inv_nonneg.mpr hk_pos.le)
    _ = lam := by field_simp [hk_pos.ne']

/-- **Frangella–Tropp–Udell combined eigenvalue-and-tail bound**: if `0 < r`, `0 < rho`, and
`4 * psdEffectiveDim A rho ≤ r`, then
`2 * λ_r(A) + r⁻¹ * ∑_{j ≥ r} λ_j(A) ≤ (2 / 3) * rho`. -/
theorem two_mul_eigenvalue_add_inv_mul_tail_le_of_four_mul_psdEffectiveDim_le {𝕜 n : Type*}
    [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {rho : ℝ} (hrho : 0 < rho) {r : ℕ} (hr : 0 < r) (h4 : 4 * psdEffectiveDim A rho ≤ (r : ℝ)) :
    2 * (if hrn : r < Fintype.card n then hA.isHermitian.eigenvalues₀ ⟨r, hrn⟩ else 0) +
      (r : ℝ)⁻¹ * ∑ j : Fin (Fintype.card n) with r ≤ j.1, hA.isHermitian.eigenvalues₀ j ≤
      (2 / 3 : ℝ) * rho := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  by_cases hrn : r < Fintype.card n
  · have hdite : (if h : r < Fintype.card n then hA.isHermitian.eigenvalues₀ ⟨r, h⟩ else 0) =
        hA.isHermitian.eigenvalues₀ ⟨r, hrn⟩ := by split_ifs; rfl
    rw [hdite]
    set α := hA.isHermitian.eigenvalues₀ ⟨r, hrn⟩
    set S := ∑ j : Fin (Fintype.card n) with r ≤ j.1, hA.isHermitian.eigenvalues₀ j
    have hαrho : 0 < α + rho := add_pos_of_nonneg_of_pos (hA.eigenvalues₀_nonneg ⟨r, hrn⟩) hrho
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hA.eigenvalues₀_nonneg j
    have hlow : (r : ℝ) * (α / (α + rho)) + (α + rho)⁻¹ * S ≤ (r : ℝ) / 4 :=
      (psdEffectiveDim_split_lower_bound hA hrho hrn).trans (by linarith)
    have hα_frac : (r : ℝ) * (α / (α + rho)) ≤ (r : ℝ) / 4 := by
      linarith [mul_nonneg (inv_nonneg.mpr hαrho.le) hS_nn]
    have hα_div : α / (α + rho) ≤ 1 / 4 := by nlinarith
    have hα_rho : 3 * α ≤ rho := by
      have hmul := mul_le_mul_of_nonneg_right hα_div hαrho.le
      have heq : α / (α + rho) * (α + rho) = α := by field_simp [hαrho.ne']
      linarith
    have hS_mul := mul_le_mul_of_nonneg_right hlow hαrho.le
    rw [show ((r : ℝ) * (α / (α + rho)) + (α + rho)⁻¹ * S) * (α + rho) =
      (r : ℝ) * α + S by field_simp [hαrho.ne']] at hS_mul
    have hS_div : α + (r : ℝ)⁻¹ * S ≤ (1 / 4 : ℝ) * (α + rho) := by
      have hmul' := mul_le_mul_of_nonneg_left hS_mul (inv_nonneg.mpr hr_pos.le)
      rw [show (r : ℝ)⁻¹ * ((r : ℝ) * α + S) = α + (r : ℝ)⁻¹ * S by field_simp [hr_pos.ne'],
        show (r : ℝ)⁻¹ * ((r : ℝ) / 4 * (α + rho)) = (1 / 4 : ℝ) * (α + rho) by
          field_simp [hr_pos.ne']] at hmul'
      exact hmul'
    linarith
  · have hdite : (if h : r < Fintype.card n then hA.isHermitian.eigenvalues₀ ⟨r, h⟩ else 0) =
        0 := by split_ifs; rfl
    have hemp : Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ r ≤ j.1) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hdite, hemp, Finset.sum_empty]; simp only [mul_zero, add_zero]; positivity

/-- Weakened `≤ rho` version of
`two_mul_eigenvalue_add_inv_mul_tail_le_of_four_mul_psdEffectiveDim_le`. -/
theorem two_mul_eigenvalue_add_inv_mul_tail_le_of_four_mul_psdEffectiveDim_le' {𝕜 n : Type*}
    [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {rho : ℝ} (hrho : 0 < rho) {r : ℕ} (hr : 0 < r) (h4 : 4 * psdEffectiveDim A rho ≤ (r : ℝ)) :
    2 * (if hrn : r < Fintype.card n then hA.isHermitian.eigenvalues₀ ⟨r, hrn⟩ else 0) +
      (r : ℝ)⁻¹ * ∑ j : Fin (Fintype.card n) with r ≤ j.1, hA.isHermitian.eigenvalues₀ j ≤
      rho :=
  (two_mul_eigenvalue_add_inv_mul_tail_le_of_four_mul_psdEffectiveDim_le hA hrho hr h4).trans
    (by linarith)

end TailEigenvalueBounds

/-! ### 5. Concrete Finite-Dimensional Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma eigenvalues₀_diagonal_antitone {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {d : Fin k → ℝ}
    (hd : Antitone d) (hD : (diagonal fun i : Fin k ↦ (d i : 𝕜)).IsHermitian)
    (j : Fin (Fintype.card (Fin k))) :
    hD.eigenvalues₀ j = d (Fin.cast (Fintype.card_fin k) j) := by
  let D : Matrix (Fin k) (Fin k) 𝕜 := diagonal fun i ↦ (d i : 𝕜)
  let D' : Matrix (Fin k) (Fin k) 𝕜 := diagonal fun i ↦ (d i.rev : 𝕜)
  have hD' : D'.IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [D']
    · simp [D', hij, Ne.symm hij]
  have hd_mono : Monotone fun i : Fin k ↦ d i.rev := fun _ _ hi ↦ hd (Fin.rev_le_rev.mpr hi)
  have hreidx : D'.reindex Fin.revPerm Fin.revPerm = D := by
    ext i j
    by_cases hij : i = j <;> simp [reindex_apply, submatrix_apply, D', D, hij, Fin.rev_inj]
  have heig : hD.eigenvaluesInc j.rev = hD'.eigenvaluesInc j.rev := by
    have hstep := congrFun
      (IsHermitian.eigenvaluesInc_congr hreidx (hD'.reindex Fin.revPerm) hD).symm j.rev
    refine hstep.trans ?_
    rw [hD'.eigenvaluesInc_reindex Fin.revPerm j.rev]
    exact congrArg hD'.eigenvaluesInc (Fin.ext (by simp))
  rw [← hD.eigenvaluesInc_rev_eq_eigenvalues₀ j, heig,
    IsHermitian.eigenvaluesInc_diagonal hd_mono hD' j.rev]
  exact congrArg d (Fin.ext (by
    have hj : (j : ℕ) < k := by simpa only [Fintype.card_fin] using j.isLt
    simp only [Fin.val_rev, Fin.val_cast, Fintype.card_fin]; omega))

/-- **Positive `Fin 3` witness**: for `A = diagonal ![3, 1, 1]` and `lam = 9`, verifies exact
ridge leverage scores `(1/4, 1/10, 1/10)`, `psdEffectiveDim A 9 = 9 / 20`,
`psdMaxDegFreedom A 9 = 3 / 4`, `tailCondition A _ 1 3 = 1`,
`tailCondition (shiftDiag A 9) _ 1 3 ≤ 2`, and the Frangella–Tropp–Udell tail bounds. -/
theorem exists_psdRidgeLeverage_tailCondition_witness_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.PosSemidef),
      psdRidgeLeverage A 9 0 = 1 / 4 ∧ psdRidgeLeverage A 9 1 = 1 / 10 ∧
      psdRidgeLeverage A 9 2 = 1 / 10 ∧ psdEffectiveDim A 9 = 9 / 20 ∧
      psdMaxDegFreedom A 9 = 3 / 4 ∧ tailCondition A hA.isHermitian 1 3 = 1 ∧
      tailCondition (shiftDiag A 9) (hA.isHermitian.shiftDiag_real 9) 1 3 ≤ 2 ∧
      (2 * psdEffectiveDim A 9 ≤ 1 ∧ hA.isHermitian.eigenvalues₀ 1 ≤ 9) ∧
      (4 * psdEffectiveDim A 9 ≤ 2 ∧
        2 * hA.isHermitian.eigenvalues₀ 2 +
          (2 : ℝ)⁻¹ * ∑ j : Fin (Fintype.card (Fin 3)) with 2 ≤ j.1,
            hA.isHermitian.eigenvalues₀ j ≤ (2 / 3 : ℝ) * 9) := by
  let d : Fin 3 → ℝ := ![3, 1, 1]
  let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal d
  have hd_nn : ∀ i : Fin 3, 0 ≤ d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hd_nz : ∀ i : Fin 3, d i + 9 ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [d]
  have hd_ant : Antitone d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | exact absurd hij (by decide) | norm_num [d]
  have hA : A.PosSemidef := PosSemidef.diagonal hd_nn
  have hlev (i : Fin 3) : psdRidgeLeverage A 9 i = d i / (d i + 9) :=
    psdRidgeLeverage_diagonal (𝕜 := ℝ) hd_nz i
  have hlev0 : psdRidgeLeverage A 9 0 = 1 / 4 := by rw [hlev 0]; norm_num [d]
  have hlev1 : psdRidgeLeverage A 9 1 = 1 / 10 := by rw [hlev 1]; norm_num [d]
  have hlev2 : psdRidgeLeverage A 9 2 = 1 / 10 := by rw [hlev 2]; norm_num [d]
  have hdim : psdEffectiveDim A 9 = 9 / 20 := by
    rw [psdEffectiveDim_def, Fin.sum_univ_three, hlev0, hlev1, hlev2]; norm_num
  have hmax : psdMaxDegFreedom A 9 = 3 / 4 := by
    rw [psdMaxDegFreedom_eq_of_nonempty, Fintype.card_fin]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ psdRidgeLeverage A 9 i) =
        1 / 4 := le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
        rw [hlev i]; fin_cases i <;> norm_num [d])
      (hlev0 ▸ Finset.le_sup' (fun i ↦ psdRidgeLeverage A 9 i) (Finset.mem_univ 0))
    rw [hsup]; norm_num
  have heig (j : Fin (Fintype.card (Fin 3))) :
      hA.isHermitian.eigenvalues₀ j = d (Fin.cast (Fintype.card_fin 3) j) :=
    eigenvalues₀_diagonal_antitone hd_ant hA.isHermitian j
  have hsum_eq (k : ℕ) : (∑ j : Fin (Fintype.card (Fin 3)) with k ≤ j.1,
      hA.isHermitian.eigenvalues₀ j) = ∑ j : Fin 3 with k ≤ j.1, d j := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Fintype.sum_equiv (finCongr (Fintype.card_fin 3)) _ _ fun j ↦ by rw [heig j]; simp
  have hpmin : hA.isHermitian.posMinEigenvalue = 1 := by
    have hmem : (1 : Fin 3) ∈ Finset.univ.filter (fun i : Fin 3 ↦ 0 < d i) := by norm_num [d]
    rw [hA.isHermitian.posMinEigenvalue_diagonal d]; split_ifs with h
    · exact le_antisymm ((Finset.inf'_le d hmem).trans_eq (by norm_num [d]))
        (Finset.le_inf' h d fun i _ ↦ by fin_cases i <;> norm_num [d])
    · exact absurd ⟨1, hmem⟩ h
  have htail : tailCondition A hA.isHermitian 1 3 = 1 := by
    rw [tailCondition_def, hpmin]; split_ifs with h
    · exfalso; rcases h with h | h <;> norm_num at h
    · rw [hsum_eq 1, Finset.sum_filter, Fin.sum_univ_three]; norm_num [d]
  have hd_le9 : ∀ i : Fin 3, d i ≤ 9 := fun i ↦ by fin_cases i <;> norm_num [d]
  have hshift_tail :
      tailCondition (shiftDiag A 9) (hA.isHermitian.shiftDiag_real 9) 1 3 ≤ 2 := by
    simpa only [Fintype.card_fin, RCLike.ofReal_real_eq_id, id_eq] using
      tailCondition_shiftDiag_bound hA (by norm_num : (0 : ℝ) < 9) fun j _ ↦
        (heig j).symm ▸ hd_le9 (Fin.cast (Fintype.card_fin 3) j)
  have heig1 : hA.isHermitian.eigenvalues₀ 1 = 1 := by
    rw [heig 1, show Fin.cast (Fintype.card_fin 3) 1 = 1 from Fin.ext (by simp)]; norm_num [d]
  have heig2 : hA.isHermitian.eigenvalues₀ 2 = 1 := by
    rw [heig 2, show Fin.cast (Fintype.card_fin 3) 2 = 2 from Fin.ext (by simp)]; norm_num [d]
  exact ⟨A, hA, hlev0, hlev1, hlev2, hdim, hmax, htail, hshift_tail,
    ⟨by rw [hdim]; norm_num, by rw [heig1]; norm_num⟩,
    ⟨by rw [hdim]; norm_num, by
      rw [heig2, hsum_eq 2, Finset.sum_filter, Fin.sum_univ_three]; norm_num [d]⟩⟩

/-- **Sharpness counterexample on `Fin 2`**: for `A = diagonal ![2, 2]` and `lam = 1`,
`psdEffectiveDim A 1 = 4 / 3`, demonstrating sharpness of both Frangella–Tropp–Udell thresholds:
1. `(3 / 4) * psdEffectiveDim A 1 ≤ 1` (with `k = 1 < psdEffectiveDim A 1`), yet
   `1⁻¹ * ∑_{j ≥ 1} λ_j(A) = 2 > 1 = lam`.
2. `(3 / 2) * psdEffectiveDim A 1 ≤ 1 + 1` (with `2 * psdEffectiveDim A 1 = 8 / 3 > 2`),
   yet `λ_1(A) = 2 > 1 = lam`. -/
theorem exists_tail_eigenvalue_sharpness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosSemidef),
      psdEffectiveDim A 1 = 4 / 3 ∧
      ((3 / 4 : ℝ) * psdEffectiveDim A 1 ≤ (1 : ℕ) ∧
        1 < (1 : ℝ)⁻¹ * ∑ j : Fin (Fintype.card (Fin 2)) with 1 ≤ j.1,
          hA.isHermitian.eigenvalues₀ j) ∧
      ((3 / 2 : ℝ) * psdEffectiveDim A 1 ≤ (1 : ℝ) + 1 ∧
        1 < hA.isHermitian.eigenvalues₀ 1) := by
  let d : Fin 2 → ℝ := ![2, 2]
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
  have hd_nn : ∀ i : Fin 2, 0 ≤ d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hd_nz : ∀ i : Fin 2, d i + 1 ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [d]
  have hd_ant : Antitone d := fun i j _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [d]
  have hA : A.PosSemidef := PosSemidef.diagonal hd_nn
  have hdim : psdEffectiveDim A 1 = 4 / 3 := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (psdEffectiveDim_diagonal (𝕜 := ℝ) hd_nz).trans (by rw [Fin.sum_univ_two]; norm_num [d])
  have heig (j : Fin (Fintype.card (Fin 2))) :
      hA.isHermitian.eigenvalues₀ j = d (Fin.cast (Fintype.card_fin 2) j) :=
    eigenvalues₀_diagonal_antitone hd_ant hA.isHermitian j
  have htail : ∑ j : Fin (Fintype.card (Fin 2)) with 1 ≤ j.1,
      hA.isHermitian.eigenvalues₀ j = 2 := by
    rw [Finset.sum_filter, Fintype.sum_equiv (finCongr (Fintype.card_fin 2)) _
      (fun j : Fin 2 ↦ if 1 ≤ j.1 then d j else 0) fun j ↦ by rw [heig j]; simp,
      Fin.sum_univ_two]
    norm_num [d]
  have heig1 : hA.isHermitian.eigenvalues₀ 1 = 2 := by
    rw [heig 1, show Fin.cast (Fintype.card_fin 2) 1 = 1 from Fin.ext (by simp)]; norm_num [d]
  exact ⟨A, hA, hdim, ⟨by rw [hdim]; norm_num, by rw [htail]; norm_num⟩,
    ⟨by rw [hdim]; norm_num, by rw [heig1]; norm_num⟩⟩

end Witnesses

end Matrix

end
