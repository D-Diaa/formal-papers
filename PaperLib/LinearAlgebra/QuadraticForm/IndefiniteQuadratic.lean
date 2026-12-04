module

public import Mathlib.Analysis.Matrix.Order
public import PaperLib.Analysis.Matrix.DetHyperbolaProjection

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Spectral Characterization of Indefinite Quadratic Forms and Constrained Mahalanobis Projections

This module provides:
1. Hermitian and quadratic-form bridges for `Matrix.symmPart A = (1 / 2 : ℝ) • (A + Aᵀ)` and the
   exact spectral convex-hull characterization of nontrivial isotropic vectors:
   `(∃ μ ≠ 0, μ ⬝ᵥ (A *ᵥ μ) = 0) ↔ (0 : ℝ) ∈ convexHull ℝ (Set.range hH.eigenvalues)`.
2. Explicit first-order, whitened-pencil, whitened constraint, whitened objective, and minimum-norm
   quadratic level-set identities for minimizing a Mahalanobis quadratic form
   `(μ_hat - μ)ᵀ S⁻¹ (μ_hat - μ)` subject to a homogeneous quadratic constraint `μᵀ H μ = 0`.

## Main declarations

* `Matrix.symmPart_isHermitian`, `Matrix.dotProduct_mulVec_symmPart`.
* `Matrix.exists_ne_zero_dotProduct_mulVec_eq_zero_iff_zero_mem_convexHull_spectrum`: spectral
  convex-hull characterization of isotropic vectors for real quadratic forms.
* `Matrix.eq_zero_of_dotProduct_mulVec_eq_zero_of_zero_notMem_convexHull_spectrum`: uniqueness of
  the trivial solution when `0` lies outside the convex hull of the spectrum of `H`.
* `Matrix.mahalanobisQuadSolution`, `Matrix.whitenedSymmMatrix`,
  `Matrix.isHermitian_whitenedSymmMatrix`, `Matrix.mahalanobisQuadSolution_foc`,
  `Matrix.mahalanobisQuadSolution_whitened_eq`,
  `Matrix.mahalanobisQuadSolution_quad_eq_whitened`,
  `Matrix.sub_mahalanobisQuadSolution_quad_eq_whitened`,
  `Matrix.dotProduct_sub_mahalanobis_quad_eq`, and `Matrix.quadratic_level_boundary_eq`.
-/

public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Matrix

section SpectralNullVector

/-- The symmetric part of any real matrix is symmetric (`IsHermitian`). -/
theorem symmPart_isHermitian {ι : Type*} (A : Matrix ι ι ℝ) : (symmPart A).IsHermitian := by
  ext i j
  simp [add_comm]

/-- A real quadratic form depends only on the symmetric part of its matrix:
`x ⬝ᵥ (symmPart A *ᵥ x) = x ⬝ᵥ (A *ᵥ x)`. -/
@[simp, grind =]
theorem dotProduct_mulVec_symmPart {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (symmPart A *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
  have hsym : x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hadd : (1 / 2 : ℝ) • (A *ᵥ x + Aᵀ *ᵥ x) =
      (1 / 2 : ℝ) • (A *ᵥ x) + (1 / 2 : ℝ) • (Aᵀ *ᵥ x) :=
    smul_add _ _ _
  rw [symmPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, hadd, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hsym]
  ring

private lemma dotProduct_ofLp {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫ := by
  simp [PiLp.inner_apply, conj_trivial, dotProduct, mul_comm]

private lemma inner_self_orthonormal {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (i : ι) :
    ⟪b i, b i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]

private lemma ofLp_repr {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (x : ι → ℝ) :
    x = ∑ i : ι, ⟪b i, WithLp.toLp 2 x⟫ • (b i).ofLp := by
  ext j
  have hr := congrArg (fun v : EuclideanSpace ℝ ι => v j) (b.sum_repr' (WithLp.toLp 2 x)).symm
  simpa using hr

private lemma dotProduct_mulVec_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ (H *ᵥ x) =
      ∑ i : ι, hH.eigenvalues i * (⟪hH.eigenvectorBasis i, WithLp.toLp 2 x⟫) ^ 2 := by
  let b := hH.eigenvectorBasis
  let xE : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hx : x = ∑ i : ι, ⟪b i, xE⟫ • (b i).ofLp := ofLp_repr b x
  have hHx : H *ᵥ x = ∑ i : ι, (⟪b i, xE⟫ * hH.eigenvalues i) • (b i).ofLp := by
    calc
      H *ᵥ x = H *ᵥ ∑ i : ι, ⟪b i, xE⟫ • (b i).ofLp := by conv_lhs => rw [hx]
      _ = ∑ i : ι, ⟪b i, xE⟫ • (H *ᵥ (b i).ofLp) := by
            simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
      _ = ∑ i : ι, (⟪b i, xE⟫ * hH.eigenvalues i) • (b i).ofLp := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hH.mulVec_eigenvectorBasis i, smul_smul]
  calc
    x ⬝ᵥ (H *ᵥ x)
        = (∑ i : ι, ⟪b i, xE⟫ • (b i).ofLp) ⬝ᵥ
            ∑ j : ι, (⟪b j, xE⟫ * hH.eigenvalues j) • (b j).ofLp := by
            rw [hHx]
            conv_lhs => rw [hx]
    _ = ∑ i : ι, ∑ j : ι,
          (⟪b i, xE⟫ • (b i).ofLp) ⬝ᵥ ((⟪b j, xE⟫ * hH.eigenvalues j) • (b j).ofLp) := by
          rw [sum_dotProduct]
          refine Finset.sum_congr rfl fun i _ => dotProduct_sum _ _ _
    _ = ∑ i : ι, hH.eigenvalues i * ⟪b i, xE⟫ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
            rw [dotProduct_ofLp (b i) (b i), inner_self_orthonormal b i]
            ring
          · intro j _ hji
            simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
            rw [dotProduct_ofLp (b i) (b j), b.orthonormal.inner_eq_zero hji.symm]
            ring
          · intro hi
            exact False.elim (hi (Finset.mem_univ i))

private lemma sum_sq_eigenvector_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (x : ι → ℝ) :
    ∑ i : ι, (⟪hH.eigenvectorBasis i, WithLp.toLp 2 x⟫) ^ 2 = ∑ i : ι, x i ^ 2 := by
  let b := hH.eigenvectorBasis
  let xE : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have h1 : ∑ i : ι, ‖⟪b i, xE⟫‖ ^ 2 = ‖xE‖ ^ 2 := b.sum_sq_norm_inner_right xE
  have h2 : ‖xE‖ ^ 2 = ∑ i : ι, x i ^ 2 := by
    simpa [xE, Real.norm_eq_abs, sq_abs] using EuclideanSpace.real_norm_sq_eq xE
  simpa [Real.norm_eq_abs, sq_abs] using h1.trans h2

/-- **Spectral Convex-Hull Characterization of Isotropic Vectors**: for any square real matrix
`A : Matrix ι ι ℝ` with symmetric part `H = symmPart A`, there exists a nonzero vector `μ` with
`μ ⬝ᵥ (A *ᵥ μ) = 0` if and only if `0` belongs to the convex hull of the spectrum (eigenvalue
range) of `H`. -/
theorem exists_ne_zero_dotProduct_mulVec_eq_zero_iff_zero_mem_convexHull_spectrum
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (∃ μ : ι → ℝ, μ ≠ 0 ∧ μ ⬝ᵥ (A *ᵥ μ) = 0) ↔
      (0 : ℝ) ∈ convexHull ℝ (Set.range (symmPart_isHermitian A).eigenvalues) := by
  classical
  let H := symmPart A
  let hH := symmPart_isHermitian A
  let b := hH.eigenvectorBasis
  constructor
  · rintro ⟨μ, hμ_ne, hμ_eq⟩
    let c : ι → ℝ := fun i => ⟪b i, WithLp.toLp 2 μ⟫
    let S : ℝ := ∑ i : ι, c i ^ 2
    have hS_pos : 0 < S := by
      change 0 < ∑ i : ι, c i ^ 2
      rw [sum_sq_eigenvector_coeff hH μ]
      have hex : ∃ i, μ i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hμ_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.sum_pos' (fun i _ => sq_nonneg (μ i))
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    let w : ι → ℝ := fun i => c i ^ 2 / S
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i :=
      fun i _ => div_nonneg (sq_nonneg _) hS_pos.le
    have hw_sum : ∑ i ∈ (Finset.univ : Finset ι), w i = 1 := by
      simp only [w, ← Finset.sum_div]
      exact div_self hS_pos.ne'
    have hw_eval : ∑ i ∈ (Finset.univ : Finset ι), w i • hH.eigenvalues i = 0 := by
      simp only [w, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]
      have hquad : ∑ i : ι, c i ^ 2 * hH.eigenvalues i = 0 := by
        have hq := dotProduct_mulVec_eigenvector hH μ
        rw [dotProduct_mulVec_symmPart] at hq
        simpa [c, mul_comm, hq] using hμ_eq
      rw [hquad, zero_div]
    have hmem : Finset.univ.centerMass w hH.eigenvalues ∈
        convexHull ℝ (Set.range hH.eigenvalues) :=
      Finset.centerMass_mem_convexHull Finset.univ hw_nonneg (by rw [hw_sum]; exact zero_lt_one)
        fun i _ => Set.mem_range_self i
    rw [Finset.centerMass, hw_sum, inv_one, one_smul] at hmem
    have hzero : ∑ x : ι, w x • hH.eigenvalues x = 0 := hw_eval
    rwa [hzero] at hmem
  · intro h0
    have hne_range : (Set.range hH.eigenvalues).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, convexHull_empty] at h0
      exact h0
    obtain ⟨_, i₀, _⟩ := hne_range
    have hne_ι : Nonempty ι := ⟨i₀⟩
    obtain ⟨imin, -, himin_spec⟩ :=
      Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
    obtain ⟨imax, -, himax_spec⟩ :=
      Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
    have hbounds : hH.eigenvalues imin ≤ 0 ∧ 0 ≤ hH.eigenvalues imax := by
      have hsub : Set.range hH.eigenvalues ⊆
          Set.Icc (hH.eigenvalues imin) (hH.eigenvalues imax) := by
        rintro _ ⟨i, rfl⟩
        exact ⟨himin_spec i (Finset.mem_univ i), himax_spec i (Finset.mem_univ i)⟩
      have hconv : convexHull ℝ (Set.range hH.eigenvalues) ⊆
          Set.Icc (hH.eigenvalues imin) (hH.eigenvalues imax) :=
        convexHull_min hsub (convex_Icc _ _)
      exact hconv h0
    rcases hbounds with ⟨hmin_le, hmax_ge⟩
    by_cases hgap : hH.eigenvalues imax - hH.eigenvalues imin = 0
    · have hlam0 : hH.eigenvalues imin = 0 := by linarith
      refine ⟨(b imin).ofLp, fun h0 => ?_, ?_⟩
      · have hn : ‖b imin‖ = 1 := b.orthonormal.norm_eq_one imin
        have hz : b imin = 0 := WithLp.ofLp_injective 2 h0
        rw [hz, norm_zero] at hn
        norm_num at hn
      · rw [← dotProduct_mulVec_symmPart A (b imin).ofLp, hH.mulVec_eigenvectorBasis imin,
          hlam0, zero_smul, dotProduct_zero]
    · have hgap_pos : 0 < hH.eigenvalues imax - hH.eigenvalues imin :=
        lt_of_le_of_ne (sub_nonneg.mpr (hmin_le.trans hmax_ge)) (Ne.symm hgap)
      have hne_idx : imin ≠ imax := fun h => hgap (by simp [h])
      let α : ℝ := Real.sqrt (hH.eigenvalues imax / (hH.eigenvalues imax - hH.eigenvalues imin))
      let β : ℝ := Real.sqrt (-hH.eigenvalues imin / (hH.eigenvalues imax - hH.eigenvalues imin))
      have hα_sq : α ^ 2 = hH.eigenvalues imax / (hH.eigenvalues imax - hH.eigenvalues imin) :=
        Real.sq_sqrt (div_nonneg hmax_ge hgap_pos.le)
      have hβ_sq : β ^ 2 = -hH.eigenvalues imin / (hH.eigenvalues imax - hH.eigenvalues imin) :=
        Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hmin_le) hgap_pos.le)
      let vE : EuclideanSpace ℝ ι := α • b imin + β • b imax
      have hv_norm : ‖vE‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, b.orthonormal.norm_eq_one imin,
          b.orthonormal.norm_eq_one imax, inner_smul_left, inner_smul_right,
          b.orthonormal.inner_eq_zero hne_idx]
        simp only [one_pow, mul_one, mul_zero, add_zero]
        rw [hα_sq, hβ_sq, ← add_div, ← sub_eq_add_neg, div_self hgap_pos.ne']
      refine ⟨vE.ofLp, fun h0 => ?_, ?_⟩
      · have hz : vE = 0 := WithLp.ofLp_injective 2 h0
        rw [hz, norm_zero, zero_pow two_ne_zero] at hv_norm
        norm_num at hv_norm
      · rw [← dotProduct_mulVec_symmPart A vE.ofLp]
        have hv_eq : vE.ofLp = α • (b imin).ofLp + β • (b imax).ofLp := rfl
        have hHv_eq : (symmPart A) *ᵥ vE.ofLp =
            (α * hH.eigenvalues imin) • (b imin).ofLp +
              (β * hH.eigenvalues imax) • (b imax).ofLp := by
          rw [hv_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            hH.mulVec_eigenvectorBasis imin, hH.mulVec_eigenvectorBasis imax, smul_smul, smul_smul]
        calc
          vE.ofLp ⬝ᵥ ((symmPart A) *ᵥ vE.ofLp)
              = (α • (b imin).ofLp + β • (b imax).ofLp) ⬝ᵥ
                  ((α * hH.eigenvalues imin) • (b imin).ofLp +
                    (β * hH.eigenvalues imax) • (b imax).ofLp) := by
                  rw [← hv_eq, hHv_eq]
          _ = α ^ 2 * hH.eigenvalues imin + β ^ 2 * hH.eigenvalues imax := by
                simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
                  smul_eq_mul, dotProduct_ofLp (b imin) (b imin),
                  dotProduct_ofLp (b imin) (b imax), dotProduct_ofLp (b imax) (b imin),
                  dotProduct_ofLp (b imax) (b imax), inner_self_orthonormal,
                  b.orthonormal.inner_eq_zero hne_idx, b.orthonormal.inner_eq_zero hne_idx.symm]
                ring
          _ = 0 := by
                rw [hα_sq, hβ_sq]
                field_simp [hgap_pos.ne']
                ring

/-- When `0` does not lie in the convex hull of the spectrum of `symmPart A`, the only solution
to `μ ⬝ᵥ (A *ᵥ μ) = 0` is `μ = 0`. -/
theorem eq_zero_of_dotProduct_mulVec_eq_zero_of_zero_notMem_convexHull_spectrum
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h0 : (0 : ℝ) ∉ convexHull ℝ (Set.range (symmPart_isHermitian A).eigenvalues))
    {μ : ι → ℝ} (hμ : μ ⬝ᵥ (A *ᵥ μ) = 0) : μ = 0 := by
  by_contra hne
  exact h0 ((exists_ne_zero_dotProduct_mulVec_eq_zero_iff_zero_mem_convexHull_spectrum A).1
    ⟨μ, hne, hμ⟩)

end SpectralNullVector

section ConstrainedMahalanobis

/-- Stationary-point candidate `(S⁻¹ + κ • H)⁻¹ *ᵥ (S⁻¹ *ᵥ μ_hat)` for minimizing a
Mahalanobis quadratic form subject to `μ ⬝ᵥ (H *ᵥ μ) = 0`. -/
noncomputable def mahalanobisQuadSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S H : Matrix ι ι ℝ) (κ : ℝ) (μ_hat : ι → ℝ) : ι → ℝ :=
  (S⁻¹ + κ • H)⁻¹ *ᵥ (S⁻¹ *ᵥ μ_hat)

/-- Definitional equality for `Matrix.mahalanobisQuadSolution`. -/
lemma mahalanobisQuadSolution_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S H : Matrix ι ι ℝ) (κ : ℝ) (μ_hat : ι → ℝ) :
    mahalanobisQuadSolution S H κ μ_hat = (S⁻¹ + κ • H)⁻¹ *ᵥ (S⁻¹ *ᵥ μ_hat) := by rfl

/-- Whitened symmetric matrix `CFC.sqrt S * H * CFC.sqrt S` associated with `H` and covariance
`S`. -/
noncomputable def whitenedSymmMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt S * H * CFC.sqrt S

/-- Definitional equality for `Matrix.whitenedSymmMatrix`. -/
lemma whitenedSymmMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S H : Matrix ι ι ℝ) :
    whitenedSymmMatrix S H = CFC.sqrt S * H * CFC.sqrt S := by rfl

/-- When `H` is symmetric, `whitenedSymmMatrix S H` is symmetric. -/
theorem isHermitian_whitenedSymmMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    (whitenedSymmMatrix S H).IsHermitian := by
  have hRT : (CFC.sqrt S)ᵀ = CFC.sqrt S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hHT : Hᵀ = H := hH.eq
  have hsym : (CFC.sqrt S * H * CFC.sqrt S)ᵀ = CFC.sqrt S * H * CFC.sqrt S := by
    simp only [Matrix.transpose_mul, hRT, hHT, Matrix.mul_assoc]
  rw [whitenedSymmMatrix_def, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial, hsym]

/-- First-order optimality equation `(S⁻¹ + κ • H) *ᵥ μ_tilde = S⁻¹ *ᵥ μ_hat` when
`S⁻¹ + κ • H` is invertible. -/
theorem mahalanobisQuadSolution_foc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S H : Matrix ι ι ℝ) (κ : ℝ) (μ_hat : ι → ℝ)
    (hinv : IsUnit (S⁻¹ + κ • H).det) :
    (S⁻¹ + κ • H) *ᵥ mahalanobisQuadSolution S H κ μ_hat = S⁻¹ *ᵥ μ_hat := by
  rw [mahalanobisQuadSolution_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hinv,
    Matrix.one_mulVec]

/-- Whitened factorization of `mahalanobisQuadSolution`:
`mahalanobisQuadSolution S H κ μ_hat =
  CFC.sqrt S *ᵥ ((1 + κ • whitenedSymmMatrix S H)⁻¹ *ᵥ ((CFC.sqrt S)⁻¹ *ᵥ μ_hat))`. -/
theorem mahalanobisQuadSolution_whitened_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (H : Matrix ι ι ℝ) (κ : ℝ) (μ_hat : ι → ℝ)
    (hunit : IsUnit (1 + κ • whitenedSymmMatrix S H).det) :
    mahalanobisQuadSolution S H κ μ_hat =
      CFC.sqrt S *ᵥ
        ((1 + κ • whitenedSymmMatrix S H)⁻¹ *ᵥ ((CFC.sqrt S)⁻¹ *ᵥ μ_hat)) := by
  let R := CFC.sqrt S
  let Hbar := whitenedSymmMatrix S H
  have hR_unit : IsUnit R := hS.isStrictlyPositive.isUnit_cfcSqrt S
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hR_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_det
  have hR_inv' : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_det
  have hconj : S⁻¹ + κ • H = R⁻¹ * (1 + κ • Hbar) * R⁻¹ := by
    have hsub := hS.inv_sub_smul_eq_conjugate H (-κ)
    simp only [neg_smul, sub_neg_eq_add] at hsub
    dsimp only [R, Hbar, whitenedSymmMatrix_def]
    exact hsub
  have hinv_eq : (S⁻¹ + κ • H)⁻¹ = R * (1 + κ • Hbar)⁻¹ * R := by
    rw [hconj]
    refine Matrix.inv_eq_right_inv ?_
    calc
      (R⁻¹ * (1 + κ • Hbar) * R⁻¹) * (R * (1 + κ • Hbar)⁻¹ * R)
          = R⁻¹ * (1 + κ • Hbar) * ((R⁻¹ * R) * (1 + κ • Hbar)⁻¹) * R := by
              simp only [Matrix.mul_assoc]
      _ = R⁻¹ * ((1 + κ • Hbar) * (1 + κ • Hbar)⁻¹) * R := by
            rw [hR_inv', Matrix.one_mul]
            simp only [Matrix.mul_assoc]
      _ = R⁻¹ * R := by rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
      _ = 1 := hR_inv'
  have hRR : R⁻¹ * R⁻¹ = S⁻¹ := by
    have h0 := hS.inv_sub_smul_eq_conjugate 0 0
    simp only [zero_smul, sub_zero, Matrix.mul_one] at h0
    exact h0.symm
  rw [mahalanobisQuadSolution_def, hinv_eq, ← hRR]
  simp only [Matrix.mulVec_mulVec]
  dsimp only [R, Hbar]
  congr 1
  calc
    R * (1 + κ • Hbar)⁻¹ * R * (R⁻¹ * R⁻¹)
        = R * ((1 + κ • Hbar)⁻¹ * ((R * R⁻¹) * R⁻¹)) := by simp only [Matrix.mul_assoc]
    _ = R * ((1 + κ • Hbar)⁻¹ * R⁻¹) := by rw [hR_inv, Matrix.one_mul]

/-- Whitened scalar constraint expression for `mahalanobisQuadSolution`:
for positive-definite `S` and symmetric `H`,
`μ_tilde ⬝ᵥ (H *ᵥ μ_tilde) = z ⬝ᵥ (((1 + κ • Hbar)⁻¹ * Hbar * (1 + κ • Hbar)⁻¹) *ᵥ z)`
where `Hbar = whitenedSymmMatrix S H` and `z = (CFC.sqrt S)⁻¹ *ᵥ μ_hat`. -/
theorem mahalanobisQuadSolution_quad_eq_whitened {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S H : Matrix ι ι ℝ} (hS : S.PosDef) (hH : H.IsHermitian) (κ : ℝ) (μ_hat : ι → ℝ)
    (hunit : IsUnit (1 + κ • whitenedSymmMatrix S H).det) :
    let Hbar := whitenedSymmMatrix S H
    let z := (CFC.sqrt S)⁻¹ *ᵥ μ_hat
    mahalanobisQuadSolution S H κ μ_hat ⬝ᵥ (H *ᵥ mahalanobisQuadSolution S H κ μ_hat) =
      z ⬝ᵥ (((1 + κ • Hbar)⁻¹ * Hbar * (1 + κ • Hbar)⁻¹) *ᵥ z) := by
  intro Hbar z
  let R := CFC.sqrt S
  let M := (1 + κ • Hbar)⁻¹
  have hRT : Rᵀ = R :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hHbar_herm : Hbar.IsHermitian := isHermitian_whitenedSymmMatrix S hH
  have hHbarT : Hbarᵀ = Hbar := hHbar_herm.eq
  have hMH_sym : (1 + κ • Hbar).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hHbarT]
  have hMT : Mᵀ = M := (Matrix.IsSymm.inv hMH_sym).eq
  rw [mahalanobisQuadSolution_whitened_eq hS H κ μ_hat hunit]
  change (R *ᵥ (M *ᵥ z)) ⬝ᵥ (H *ᵥ (R *ᵥ (M *ᵥ z))) = z ⬝ᵥ ((M * Hbar * M) *ᵥ z)
  calc
    (R *ᵥ (M *ᵥ z)) ⬝ᵥ (H *ᵥ (R *ᵥ (M *ᵥ z)))
        = (((M *ᵥ z) ᵥ* Rᵀ) ᵥ* H) ⬝ᵥ (R *ᵥ (M *ᵥ z)) := by
          rw [← Matrix.vecMul_transpose R (M *ᵥ z), Matrix.dotProduct_mulVec]
    _ = (M *ᵥ z) ⬝ᵥ ((Rᵀ * H * R) *ᵥ (M *ᵥ z)) := by
          rw [Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec (M *ᵥ z) (Rᵀ * H) R]
    _ = (M *ᵥ z) ⬝ᵥ (Hbar *ᵥ (M *ᵥ z)) := by
          rw [hRT, ← whitenedSymmMatrix_def]
    _ = ((z ᵥ* Mᵀ) ᵥ* Hbar) ⬝ᵥ (M *ᵥ z) := by
          rw [← Matrix.vecMul_transpose M z, Matrix.dotProduct_mulVec]
    _ = z ⬝ᵥ ((Mᵀ * Hbar * M) *ᵥ z) := by
          rw [Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec z (Mᵀ * Hbar) M]
    _ = z ⬝ᵥ ((M * Hbar * M) *ᵥ z) := by rw [hMT]

/-- Whitened squared Mahalanobis objective identity:
for positive-definite `S` and symmetric `H`, when `1 + κ • Hbar` is invertible,
`(μ_hat - μ_tilde) ⬝ᵥ (S⁻¹ *ᵥ (μ_hat - μ_tilde)) =
  κ ^ 2 * (z ⬝ᵥ ((Hbar * ((1 + κ • Hbar)⁻¹ * (1 + κ • Hbar)⁻¹) * Hbar) *ᵥ z))`. -/
theorem sub_mahalanobisQuadSolution_quad_eq_whitened {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S H : Matrix ι ι ℝ} (hS : S.PosDef) (hH : H.IsHermitian) (κ : ℝ) (μ_hat : ι → ℝ)
    (hunit : IsUnit (1 + κ • whitenedSymmMatrix S H).det) :
    let Hbar := whitenedSymmMatrix S H
    let z := (CFC.sqrt S)⁻¹ *ᵥ μ_hat
    (μ_hat - mahalanobisQuadSolution S H κ μ_hat) ⬝ᵥ
        (S⁻¹ *ᵥ (μ_hat - mahalanobisQuadSolution S H κ μ_hat)) =
      κ ^ 2 * (z ⬝ᵥ ((Hbar * ((1 + κ • Hbar)⁻¹ * (1 + κ • Hbar)⁻¹) * Hbar) *ᵥ z)) := by
  intro Hbar z
  let R := CFC.sqrt S
  let M := (1 + κ • Hbar)⁻¹
  have hR_unit : IsUnit R := hS.isStrictlyPositive.isUnit_cfcSqrt S
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hR_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_det
  have hRT : Rᵀ = R :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hRR : R⁻¹ * R⁻¹ = S⁻¹ := by
    have h0 := hS.inv_sub_smul_eq_conjugate 0 0
    simp only [zero_smul, sub_zero, Matrix.mul_one] at h0
    exact h0.symm
  have hHbar_herm : Hbar.IsHermitian := isHermitian_whitenedSymmMatrix S hH
  have hHbarT : Hbarᵀ = Hbar := hHbar_herm.eq
  have hMH_sym : (1 + κ • Hbar).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hHbarT]
  have hMT : Mᵀ = M := (Matrix.IsSymm.inv hMH_sym).eq
  have hcomm : (1 + κ • Hbar) * Hbar = Hbar * (1 + κ • Hbar) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
  have hM_comm : M * Hbar = Hbar * M := by
    have hinv_l : M * (1 + κ • Hbar) = 1 := Matrix.nonsing_inv_mul _ hunit
    have hinv_r : (1 + κ • Hbar) * M = 1 := Matrix.mul_nonsing_inv _ hunit
    calc
      M * Hbar = M * Hbar * ((1 + κ • Hbar) * M) := by rw [hinv_r, Matrix.mul_one]
      _ = M * ((Hbar * (1 + κ • Hbar)) * M) := by simp only [Matrix.mul_assoc]
      _ = M * (((1 + κ • Hbar) * Hbar) * M) := by rw [hcomm]
      _ = (M * (1 + κ • Hbar)) * (Hbar * M) := by simp only [Matrix.mul_assoc]
      _ = Hbar * M := by rw [hinv_l, Matrix.one_mul]
  have hdiff_mat : (1 : Matrix ι ι ℝ) - M = κ • (M * Hbar) := by
    have hinv_l : M * (1 + κ • Hbar) = 1 := Matrix.nonsing_inv_mul _ hunit
    have hadd : M + κ • (M * Hbar) = 1 := by
      simpa only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] using hinv_l
    exact eq_sub_of_add_eq' hadd |>.symm
  have hmu_eq : μ_hat = R *ᵥ z := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, hR_inv, Matrix.one_mulVec]
  have hdiff : μ_hat - mahalanobisQuadSolution S H κ μ_hat =
      R *ᵥ (κ • ((M * Hbar) *ᵥ z)) := by
    rw [mahalanobisQuadSolution_whitened_eq hS H κ μ_hat hunit]
    nth_rewrite 1 [hmu_eq]
    rw [← Matrix.mulVec_sub]
    congr 1
    calc
      z - M *ᵥ z = ((1 : Matrix ι ι ℝ) - M) *ᵥ z := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      _ = (κ • (M * Hbar)) *ᵥ z := by rw [hdiff_mat]
      _ = κ • ((M * Hbar) *ᵥ z) := Matrix.smul_mulVec κ (M * Hbar) z
  have hRSR : Rᵀ * S⁻¹ * R = 1 := by
    have hRinv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_det
    rw [hRT, ← hRR]
    calc
      R * (R⁻¹ * R⁻¹) * R = (R * R⁻¹) * (R⁻¹ * R) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hR_inv, hRinv_mul, Matrix.mul_one]
  rw [hdiff]
  let w : ι → ℝ := κ • ((M * Hbar) *ᵥ z)
  calc
    (R *ᵥ w) ⬝ᵥ (S⁻¹ *ᵥ (R *ᵥ w))
        = ((w ᵥ* Rᵀ) ᵥ* S⁻¹) ⬝ᵥ (R *ᵥ w) := by
          rw [← Matrix.vecMul_transpose R w, Matrix.dotProduct_mulVec]
    _ = w ⬝ᵥ ((Rᵀ * S⁻¹ * R) *ᵥ w) := by
          rw [Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec w (Rᵀ * S⁻¹) R]
    _ = κ ^ 2 * (((M * Hbar) *ᵥ z) ⬝ᵥ ((M * Hbar) *ᵥ z)) := by
          rw [hRSR, Matrix.one_mulVec]
          dsimp [w]
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          ring
    _ = κ ^ 2 * (z ⬝ᵥ ((Hbar * (M * M) * Hbar) *ᵥ z)) := by
          congr 1
          calc
            ((M * Hbar) *ᵥ z) ⬝ᵥ ((M * Hbar) *ᵥ z)
                = (z ᵥ* (M * Hbar)ᵀ) ⬝ᵥ ((M * Hbar) *ᵥ z) := by
                  rw [← Matrix.vecMul_transpose]
            _ = z ⬝ᵥ ((M * Hbar)ᵀ *ᵥ ((M * Hbar) *ᵥ z)) :=
                  (Matrix.dotProduct_mulVec z (M * Hbar)ᵀ ((M * Hbar) *ᵥ z)).symm
            _ = z ⬝ᵥ (((Hbar * M) * (M * Hbar)) *ᵥ z) := by
                  rw [Matrix.mulVec_mulVec, Matrix.transpose_mul, hHbarT, hMT]
            _ = z ⬝ᵥ ((Hbar * (M * M) * Hbar) *ᵥ z) := by
                  simp only [Matrix.mul_assoc]

/-- Expansion of the Mahalanobis quadratic form along a ray `μ_hat - η • μ_tilde`. -/
theorem dotProduct_sub_mahalanobis_quad_eq {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (μ_hat μ_tilde : ι → ℝ) (η : ℝ) :
    (μ_hat - η • μ_tilde) ⬝ᵥ (M *ᵥ (μ_hat - η • μ_tilde)) =
      (μ_tilde ⬝ᵥ (M *ᵥ μ_tilde)) * η ^ 2 -
        2 * (μ_tilde ⬝ᵥ (M *ᵥ μ_hat)) * η +
        (μ_hat ⬝ᵥ (M *ᵥ μ_hat)) := by
  have hMT : Mᵀ = M := hM.eq
  have hsym : μ_hat ⬝ᵥ (M *ᵥ μ_tilde) = μ_tilde ⬝ᵥ (M *ᵥ μ_hat) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMT, dotProduct_comm]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
  ring

/-- Smaller real root formula for the quadratic boundary equation
`a * η ^ 2 - 2 * b * η + d = c`. -/
theorem quadratic_level_boundary_eq {a b d c : ℝ} (ha : 0 < a)
    (hdisc : 0 ≤ (b / a) ^ 2 - (d - c) / a) :
    let η := b / a - Real.sqrt ((b / a) ^ 2 - (d - c) / a)
    a * η ^ 2 - 2 * b * η + d = c := by
  intro η
  have hsq : Real.sqrt ((b / a) ^ 2 - (d - c) / a) ^ 2 = (b / a) ^ 2 - (d - c) / a :=
    Real.sq_sqrt hdisc
  calc
    a * η ^ 2 - 2 * b * η + d
        = a * Real.sqrt ((b / a) ^ 2 - (d - c) / a) ^ 2 - b ^ 2 / a + d := by
            dsimp [η]
            field_simp [ha.ne']
            ring
    _ = a * ((b / a) ^ 2 - (d - c) / a) - b ^ 2 / a + d := by rw [hsq]
    _ = c := by
          field_simp [ha.ne']
          ring

end ConstrainedMahalanobis

end Matrix
