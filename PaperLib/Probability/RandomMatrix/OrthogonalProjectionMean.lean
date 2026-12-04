/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Orthogonal Complement Projections and Right-Unitary-Invariant Expectation

Deterministic algebraic, positivity, norm, and measurability properties of the orthogonal
complement projection `Matrix.orthogonalComplementProj R = 1 - Rᴴ * (R * Rᴴ)⁻¹ * R` for
`R : Matrix (Fin N) (Fin M) ℂ`, together with its Bochner expectation for right-unitary-invariant
random matrices and standard complex Gaussian matrices
(`ProbabilityTheory.stdComplexGaussianMatrix`).

## Main declarations

* `Matrix.orthogonalComplementProj`, `Matrix.orthogonalComplementProj_def`
* `Matrix.orthogonalComplementProj_isHermitian`, `Matrix.orthogonalComplementProj_mul_self`,
  `Matrix.posSemidef_orthogonalComplementProj`, `Matrix.mul_orthogonalComplementProj_eq_zero`,
  `Matrix.trace_orthogonalComplementProj_eq`, `Matrix.orthogonalComplementProj_mul_unitary`,
  `Matrix.norm_orthogonalComplementProj_apply_le_one`, `Matrix.measurable_orthogonalComplementProj`
* `ProbabilityTheory.integrable_orthogonalComplementProj`,
  `ProbabilityTheory.integral_orthogonalComplementProj_of_rightUnitaryInvariant`
* `ProbabilityTheory.map_conjTranspose_stdComplexGaussianMatrix`,
  `ProbabilityTheory.ae_isUnit_det_mul_conjTranspose_stdComplexGaussianMatrix`,
  `ProbabilityTheory.integrable_orthogonalComplementProj_stdComplexGaussianMatrix`,
  `ProbabilityTheory.integral_orthogonalComplementProj_stdComplexGaussianMatrix`,
  `ProbabilityTheory.exists_orthogonalComplementProj_mean_witness`
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix Matrix.Norms.L2Operator

namespace Matrix

/-- The orthogonal complement projection matrix `I_M - Rᴴ (R Rᴴ)⁻¹ R` associated with an
`N × M` complex matrix `R`. When `R * Rᴴ` is nonsingular, this is the Hermitian orthogonal
projection onto the kernel of `R`. -/
noncomputable def orthogonalComplementProj {N M : ℕ} (R : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  1 - Rᴴ * (R * Rᴴ)⁻¹ * R

/-- Definitional unfolding of `Matrix.orthogonalComplementProj`. -/
theorem orthogonalComplementProj_def {N M : ℕ} (R : Matrix (Fin N) (Fin M) ℂ) :
    orthogonalComplementProj R = 1 - Rᴴ * (R * Rᴴ)⁻¹ * R := by
  rfl

/-- `orthogonalComplementProj R` is always Hermitian. -/
theorem orthogonalComplementProj_isHermitian {N M : ℕ} (R : Matrix (Fin N) (Fin M) ℂ) :
    (orthogonalComplementProj R).IsHermitian := by
  rw [Matrix.IsHermitian, orthogonalComplementProj_def]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv, Matrix.mul_assoc]

/-- When `R * Rᴴ` is nonsingular, `orthogonalComplementProj R` is idempotent. -/
theorem orthogonalComplementProj_mul_self {N M : ℕ} {R : Matrix (Fin N) (Fin M) ℂ}
    (hdet : IsUnit (R * Rᴴ).det) :
    orthogonalComplementProj R * orthogonalComplementProj R = orthogonalComplementProj R := by
  rw [orthogonalComplementProj_def]
  set P : Matrix (Fin M) (Fin M) ℂ := Rᴴ * (R * Rᴴ)⁻¹ * R
  have hPP : P * P = P := by
    calc
      P * P = Rᴴ * ((R * Rᴴ)⁻¹ * (R * Rᴴ)) * (R * Rᴴ)⁻¹ * R := by
        simp only [P, Matrix.mul_assoc]
      _ = Rᴴ * (1 : Matrix (Fin N) (Fin N) ℂ) * (R * Rᴴ)⁻¹ * R := by
        rw [Matrix.nonsing_inv_mul _ hdet]
      _ = P := by
        simp only [P, Matrix.mul_one]
  calc
    (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
    _ = 1 - P := by rw [hPP]; abel

/-- When `R * Rᴴ` is nonsingular, `orthogonalComplementProj R` is positive semidefinite. -/
theorem posSemidef_orthogonalComplementProj {N M : ℕ} {R : Matrix (Fin N) (Fin M) ℂ}
    (hdet : IsUnit (R * Rᴴ).det) :
    (orthogonalComplementProj R).PosSemidef := by
  have hself : (orthogonalComplementProj R)ᴴ * orthogonalComplementProj R =
      orthogonalComplementProj R := by
    rw [(orthogonalComplementProj_isHermitian R).eq, orthogonalComplementProj_mul_self hdet]
  rw [← hself]
  exact Matrix.posSemidef_conjTranspose_mul_self (orthogonalComplementProj R)

/-- When `R * Rᴴ` is nonsingular, `R` annihilates `orthogonalComplementProj R` on the left. -/
theorem mul_orthogonalComplementProj_eq_zero {N M : ℕ} {R : Matrix (Fin N) (Fin M) ℂ}
    (hdet : IsUnit (R * Rᴴ).det) :
    R * orthogonalComplementProj R = 0 := by
  rw [orthogonalComplementProj_def, Matrix.mul_sub, Matrix.mul_one]
  have hterm : R * (Rᴴ * (R * Rᴴ)⁻¹ * R) = R := by
    calc
      R * (Rᴴ * (R * Rᴴ)⁻¹ * R) = (R * Rᴴ) * (R * Rᴴ)⁻¹ * R := by
        simp only [Matrix.mul_assoc]
      _ = (1 : Matrix (Fin N) (Fin N) ℂ) * R := by rw [Matrix.mul_nonsing_inv _ hdet]
      _ = R := Matrix.one_mul R
  rw [hterm, sub_self]

/-- When `R * Rᴴ` is nonsingular, the trace of `orthogonalComplementProj R` equals `M - N`. -/
theorem trace_orthogonalComplementProj_eq {N M : ℕ} {R : Matrix (Fin N) (Fin M) ℂ}
    (hdet : IsUnit (R * Rᴴ).det) :
    (orthogonalComplementProj R).trace = (M : ℂ) - (N : ℂ) := by
  rw [orthogonalComplementProj_def, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  have htr : (Rᴴ * (R * Rᴴ)⁻¹ * R).trace = (N : ℂ) := by
    calc
      (Rᴴ * (R * Rᴴ)⁻¹ * R).trace = (Rᴴ * ((R * Rᴴ)⁻¹ * R)).trace := by
        rw [Matrix.mul_assoc]
      _ = (((R * Rᴴ)⁻¹ * R) * Rᴴ).trace := Matrix.trace_mul_comm _ _
      _ = ((R * Rᴴ)⁻¹ * (R * Rᴴ)).trace := by rw [Matrix.mul_assoc]
      _ = (1 : Matrix (Fin N) (Fin N) ℂ).trace := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (N : ℂ) := by rw [Matrix.trace_one, Fintype.card_fin]
  rw [htr]

/-- Right multiplication of `R` by a unitary matrix `U` conjugates `orthogonalComplementProj R`
by `U`. -/
theorem orthogonalComplementProj_mul_unitary {N M : ℕ} (R : Matrix (Fin N) (Fin M) ℂ)
    {U : Matrix (Fin M) (Fin M) ℂ} (hU : U * Uᴴ = 1) :
    orthogonalComplementProj (R * U) = Uᴴ * orthogonalComplementProj R * U := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have hgram : (R * U) * (R * U)ᴴ = R * Rᴴ := by
    calc
      (R * U) * (R * U)ᴴ = R * (U * Uᴴ) * Rᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = R * (1 : Matrix (Fin M) (Fin M) ℂ) * Rᴴ := by rw [hU]
      _ = R * Rᴴ := by rw [Matrix.mul_one]
  rw [orthogonalComplementProj_def, orthogonalComplementProj_def, hgram,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU', Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- When `R * Rᴴ` is nonsingular, every entry of `orthogonalComplementProj R` has norm at most
`1`. -/
theorem norm_orthogonalComplementProj_apply_le_one {N M : ℕ} {R : Matrix (Fin N) (Fin M) ℂ}
    (hdet : IsUnit (R * Rᴴ).det) (i j : Fin M) :
    ‖orthogonalComplementProj R i j‖ ≤ 1 := by
  set B : Matrix (Fin M) (Fin M) ℂ := orthogonalComplementProj R
  have hBh : Bᴴ = B := (orthogonalComplementProj_isHermitian R).eq
  have hBB : B * B = B := orthogonalComplementProj_mul_self hdet
  have h1B_herm : (1 - B)ᴴ = 1 - B := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hBh]
  have h1B_idem : (1 - B) * (1 - B) = 1 - B := by
    calc
      (1 - B) * (1 - B) = 1 - B - B + B * B := by noncomm_ring
      _ = 1 - B := by rw [hBB]; abel
  have h1B_psd : (1 - B).PosSemidef := by
    have hself : (1 - B)ᴴ * (1 - B) = 1 - B := by rw [h1B_herm, h1B_idem]
    rw [← hself]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - B)
  have hdiag_le : (B j j).re ≤ 1 := by
    have hnn : 0 ≤ ((1 - B) j j).re := (RCLike.nonneg_iff.mp (h1B_psd.diag_nonneg (i := j))).1
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at hnn
    linarith
  have hB_diag : (B j j).re = ∑ k : Fin M, ‖B k j‖ ^ 2 := by
    have hmul : B j j = (Bᴴ * B) j j := by rw [hBh, hBB]
    rw [hmul, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hsq : ‖B i j‖ ^ 2 ≤ 1 ^ 2 := by
    have hle : ‖B i j‖ ^ 2 ≤ ∑ k : Fin M, ‖B k j‖ ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin M ↦ ‖B k j‖ ^ 2) (fun k _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    linarith
  exact (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖B i j‖]) (by norm_num)).2

private lemma measurable_matrix_mul_pair {a b c : Type*} [Fintype b] :
    Measurable (fun p : Matrix a b ℂ × Matrix b c ℂ ↦ p.1 * p.2) :=
  Measurable.of_eval_matrix _ fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (Matrix.measurable_apply.comp measurable_fst).mul
        (Matrix.measurable_apply.comp measurable_snd)

private lemma measurable_conjTranspose_matrix {a b : Type*} :
    Measurable (Matrix.conjTranspose : Matrix a b ℂ → Matrix b a ℂ) :=
  Measurable.of_eval_matrix _ fun _ _ ↦
    continuous_star.measurable.comp Matrix.measurable_apply

/-- The map `R ↦ orthogonalComplementProj R` is Borel measurable. -/
theorem measurable_orthogonalComplementProj {N M : ℕ} :
    Measurable (orthogonalComplementProj (N := N) (M := M)) := by
  have hinv : Measurable (fun W : Matrix (Fin N) (Fin N) ℂ ↦ W⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  have hgram : Measurable (fun R : Matrix (Fin N) (Fin M) ℂ ↦ R * Rᴴ) :=
    measurable_matrix_mul_pair.comp (measurable_id.prodMk measurable_conjTranspose_matrix)
  have hproj : Measurable (fun R : Matrix (Fin N) (Fin M) ℂ ↦ Rᴴ * (R * Rᴴ)⁻¹ * R) :=
    measurable_matrix_mul_pair.comp
      ((measurable_matrix_mul_pair.comp
        (measurable_conjTranspose_matrix.prodMk (hinv.comp hgram))).prodMk measurable_id)
  have heq : (orthogonalComplementProj (N := N) (M := M)) =
      fun R ↦ 1 - Rᴴ * (R * Rᴴ)⁻¹ * R :=
    funext orthogonalComplementProj_def
  rw [heq]
  exact measurable_const.sub hproj

end Matrix

namespace ProbabilityTheory

private lemma matrix_eq_sum_single {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (A : Matrix a b ℂ) :
    A = ∑ i : a, ∑ j : b, (A i j) • Matrix.single i j (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ite_and]
  simp [Finset.sum_ite_eq']

private lemma integrable_matrix_of_apply {Ω a b : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype a] [Fintype b] [DecidableEq b] (F : Ω → Matrix a b ℂ)
    (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ) : Integrable F μ := by
  classical
  rw [show F = fun ω ↦ ∑ i : a, ∑ j : b, (F ω i j) • Matrix.single i j (1 : ℂ) from
    funext fun ω ↦ matrix_eq_sum_single (F ω)]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _

private lemma integral_matrix_eq {Ω a b : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype a] [Fintype b] [DecidableEq b] (F : Ω → Matrix a b ℂ)
    (A : Matrix a b ℂ) (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ)
    (hA : ∀ i j, ∫ ω, F ω i j ∂μ = A i j) : ∫ ω, F ω ∂μ = A := by
  classical
  have hdec : F = fun ω ↦ ∑ i : a, ∑ j : b, (F ω i j) • Matrix.single i j (1 : ℂ) :=
    funext fun ω ↦ matrix_eq_sum_single (F ω)
  rw [hdec, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (matrix_eq_sum_single A).symm
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_smul_const, hA i j]

private lemma integrable_orthogonalComplementProj_apply {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N M : ℕ} {R : Ω → Matrix (Fin N) (Fin M) ℂ}
    (hR : AEMeasurable R P) (hdet : ∀ᵐ ω ∂P, IsUnit (R ω * (R ω)ᴴ).det) (i j : Fin M) :
    Integrable (fun ω ↦ Matrix.orthogonalComplementProj (R ω) i j) P := by
  refine Integrable.of_bound
    ((Matrix.measurable_apply.comp Matrix.measurable_orthogonalComplementProj).comp_aemeasurable
      hR).aestronglyMeasurable 1 ?_
  filter_upwards [hdet] with ω hω
  exact Matrix.norm_orthogonalComplementProj_apply_le_one hω i j

/-- If `R` is an a.e.-measurable random `N × M` complex matrix on a probability space such that
`R * Rᴴ` is almost surely nonsingular, then `ω ↦ Matrix.orthogonalComplementProj (R ω)` is
Bochner integrable. -/
theorem integrable_orthogonalComplementProj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N M : ℕ} {R : Ω → Matrix (Fin N) (Fin M) ℂ}
    (hR : AEMeasurable R P) (hdet : ∀ᵐ ω ∂P, IsUnit (R ω * (R ω)ᴴ).det) :
    Integrable (fun ω ↦ Matrix.orthogonalComplementProj (R ω)) P :=
  integrable_matrix_of_apply _ (integrable_orthogonalComplementProj_apply hR hdet)

/-- Expectation of the orthogonal complement projection for a right-unitary-invariant random
`N × M` complex matrix `R` with `R * Rᴴ` almost surely nonsingular and `0 < M`:
`𝔼[I_M - Rᴴ (R Rᴴ)⁻¹ R] = ((M - N) / M) • I_M`. -/
theorem integral_orthogonalComplementProj_of_rightUnitaryInvariant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N M : ℕ} {R : Ω → Matrix (Fin N) (Fin M) ℂ}
    (hR : AEMeasurable R P) (hM : 0 < M)
    (hdet : ∀ᵐ ω ∂P, IsUnit (R ω * (R ω)ᴴ).det)
    (hinv : ∀ U : Matrix (Fin M) (Fin M) ℂ, Uᴴ * U = 1 →
      P.map (fun ω ↦ R ω * U) = P.map R) :
    ∫ ω, Matrix.orthogonalComplementProj (R ω) ∂P =
      (((M : ℂ) - (N : ℂ)) / (M : ℂ)) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  have hint_entry : ∀ i j : Fin M,
      Integrable (fun ω ↦ Matrix.orthogonalComplementProj (R ω) i j) P :=
    integrable_orthogonalComplementProj_apply hR hdet
  have hconj : ∀ (U : Matrix (Fin M) (Fin M) ℂ), Uᴴ * U = 1 → ∀ i j : Fin M,
      ∫ ω, (Uᴴ * Matrix.orthogonalComplementProj (R ω) * U) i j ∂P =
        ∫ ω, Matrix.orthogonalComplementProj (R ω) i j ∂P := by
    intro U hU i j
    have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mpr hU
    let g : Matrix (Fin N) (Fin M) ℂ → ℂ := fun A ↦ Matrix.orthogonalComplementProj A i j
    have hg : Measurable g :=
      Matrix.measurable_apply.comp Matrix.measurable_orthogonalComplementProj
    have hmul_meas : Measurable (fun A : Matrix (Fin N) (Fin M) ℂ ↦ A * U) :=
      Measurable.of_eval_matrix _ fun r c ↦ by
        simp only [Matrix.mul_apply]
        exact Finset.measurable_sum Finset.univ fun k _ ↦ Matrix.measurable_apply.mul_const _
    have hmap_U : ∫ y, g y ∂P.map (fun ω ↦ R ω * U) = ∫ ω, g (R ω * U) ∂P :=
      integral_map (hmul_meas.comp_aemeasurable hR) hg.aestronglyMeasurable
    have hmap_R := integral_map hR hg.aestronglyMeasurable
    have heq : ∫ ω, g (R ω * U) ∂P = ∫ ω, g (R ω) ∂P := by
      rw [← hmap_U, hinv U hU, hmap_R]
    simpa only [g, Matrix.orthogonalComplementProj_mul_unitary _ hU'] using heq
  have hoff : ∀ i j : Fin M, i ≠ j →
      ∫ ω, Matrix.orthogonalComplementProj (R ω) i j ∂P = 0 := by
    intro i j hij
    let d : Fin M → ℂ := fun k ↦ if k = i then -1 else 1
    let U : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal d
    have hUh : Uᴴ = U := by
      dsimp [U]
      rw [Matrix.diagonal_conjTranspose]
      congr 1; funext k; by_cases hki : k = i <;> simp [d, hki]
    have hUU : Uᴴ * U = 1 := by
      rw [hUh, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext k; by_cases hki : k = i <;> simp [d, hki]
    have hstep := hconj U hUU i j
    have hneg : (fun ω ↦ (Uᴴ * Matrix.orthogonalComplementProj (R ω) * U) i j) =
        fun ω ↦ -(Matrix.orthogonalComplementProj (R ω) i j) := by
      funext ω
      rw [hUh]
      simp [U, d, Matrix.mul_diagonal, Matrix.diagonal_mul, Ne.symm hij]
    rw [hneg, integral_neg] at hstep
    exact CharZero.eq_neg_self_iff.mp hstep.symm
  have hdiag_eq : ∀ i j : Fin M,
      ∫ ω, Matrix.orthogonalComplementProj (R ω) i i ∂P =
        ∫ ω, Matrix.orthogonalComplementProj (R ω) j j ∂P := by
    intro i j
    let U : Matrix (Fin M) (Fin M) ℂ := Matrix.swap ℂ i j
    have hUh : Uᴴ = U := Matrix.conjTranspose_swap i j
    have hUU : Uᴴ * U = 1 := by rw [hUh]; exact Matrix.swap_mul_self i j
    have hstep := hconj U hUU j j
    have hswap : (fun ω ↦ (Uᴴ * Matrix.orthogonalComplementProj (R ω) * U) j j) =
        fun ω ↦ Matrix.orthogonalComplementProj (R ω) i i := by
      funext ω
      dsimp [U]
      rw [Matrix.conjTranspose_swap, Matrix.mul_swap_apply_right, Matrix.swap_mul_apply_right]
    rw [hswap] at hstep
    exact hstep
  have hdiag_val : ∀ i : Fin M,
      ∫ ω, Matrix.orthogonalComplementProj (R ω) i i ∂P = ((M : ℂ) - (N : ℂ)) / (M : ℂ) := by
    intro i
    have hsum : ∑ k : Fin M, ∫ ω, Matrix.orthogonalComplementProj (R ω) k k ∂P =
        (M : ℂ) * ∫ ω, Matrix.orthogonalComplementProj (R ω) i i ∂P := by
      calc
        ∑ k : Fin M, ∫ ω, Matrix.orthogonalComplementProj (R ω) k k ∂P
            = ∑ _k : Fin M, ∫ ω, Matrix.orthogonalComplementProj (R ω) i i ∂P :=
          Finset.sum_congr rfl fun k _ ↦ hdiag_eq k i
        _ = (M : ℂ) * ∫ ω, Matrix.orthogonalComplementProj (R ω) i i ∂P := by
          simp
    have htrace : ∑ k : Fin M, ∫ ω, Matrix.orthogonalComplementProj (R ω) k k ∂P =
        (M : ℂ) - (N : ℂ) := by
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_entry k k]
      have hae : (fun ω ↦ ∑ k : Fin M, Matrix.orthogonalComplementProj (R ω) k k) =ᵐ[P]
          fun _ ↦ (M : ℂ) - (N : ℂ) := by
        filter_upwards [hdet] with ω hω
        simpa [Matrix.trace, Matrix.diag] using Matrix.trace_orthogonalComplementProj_eq hω
      rw [integral_congr_ae hae, integral_const]
      simp
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    rw [eq_div_iff hM_ne, mul_comm, ← hsum, htrace]
  refine integral_matrix_eq _ _ hint_entry fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact hdiag_val i
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
    exact hoff i j hij

private lemma map_injective_of_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) {μ ν : Measure α} (h : μ.map e = ν.map e) : μ = ν := by
  rw [← Measure.map_id (μ := μ), ← Measure.map_id (μ := ν)]
  have hid : (e.symm ∘ e) = id := funext e.left_inv
  rw [← hid, ← Measure.map_map e.symm.measurable e.measurable,
    ← Measure.map_map e.symm.measurable e.measurable, h]

private noncomputable def vecConjEquiv (M K : ℕ) :
    Matrix (Fin M) (Fin K) ℂ ≃ᵐ ((Fin M × Fin K) → ℂ) where
  toFun X := (Xᴴ).vec
  invFun v := Matrix.of fun r c ↦ star (v (r, c))
  left_inv X := by ext r c; simp
  right_inv v := by ext ⟨r, c⟩; simp
  measurable_toFun := Measurable.of_eval fun ⟨_, _⟩ ↦
    continuous_star.measurable.comp Matrix.measurable_apply
  measurable_invFun := Measurable.of_eval_matrix _ fun r c ↦
    continuous_star.measurable.comp (measurable_pi_apply (r, c))

private lemma map_star_properComplexGaussianMeasure_zero_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] :
    (properComplexGaussianMeasure (0 : ι → ℂ) 1).map (fun z : ι → ℂ ↦ star z) =
      properComplexGaussianMeasure (0 : ι → ℂ) 1 := by
  let d : ι ⊕ ι → ℝ := Sum.elim (fun _ : ι ↦ (1 : ℝ)) (fun _ : ι ↦ (-1 : ℝ))
  let D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.diagonal d
  have hDmap (z : ι → ℂ) : complexToRealEuclidean ι (star z) =
      D.toEuclideanLin (complexToRealEuclidean ι z) := by
    ext k
    rcases k with i | i <;> simp [D, d, Matrix.mulVec_diagonal]
  have hDcov : D * complexGaussianRealCovariance (1 : Matrix ι ι ℂ) * D.transpose =
      complexGaussianRealCovariance (1 : Matrix ι ι ℂ) := by
    ext a b
    rw [show D.transpose = Matrix.diagonal d from Matrix.diagonal_transpose d,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [d, Sum.elim_inl, Sum.elim_inr, complexGaussianRealCovariance_inl_inl,
        complexGaussianRealCovariance_inl_inr, complexGaussianRealCovariance_inr_inl,
        complexGaussianRealCovariance_inr_inr, one_mul, mul_one, neg_mul, mul_neg, neg_neg]
    all_goals
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hmap := map_affine_multivariateGaussian (complexToRealEuclidean ι (0 : ι → ℂ))
    ((posSemidef_complexGaussianRealCovariance_iff (1 : Matrix ι ι ℂ)).2
      Matrix.PosDef.one.posSemidef) D 0
  rw [add_zero, hDcov] at hmap
  apply map_injective_of_equiv (complexToRealEuclidean ι).toHomeomorph.toMeasurableEquiv
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph]
  have hstar_meas : Measurable (fun z : ι → ℂ ↦ star z) :=
    Measurable.of_eval fun i ↦ continuous_star.measurable.comp (measurable_pi_apply i)
  rw [Measure.map_map (complexToRealEuclidean ι).continuous.measurable hstar_meas]
  have hcomp : (complexToRealEuclidean ι ∘ fun z : ι → ℂ ↦ star z) =
      D.toEuclideanLin ∘ complexToRealEuclidean ι := funext hDmap
  rw [hcomp, ← Measure.map_map (by fun_prop)
    (complexToRealEuclidean ι).continuous.measurable,
    map_complexToRealEuclidean_properComplexGaussianMeasure]
  simpa only [map_zero, add_zero] using hmap

/-- The conjugate transpose of a standard `N × M` proper complex Gaussian matrix has the standard
`M × N` proper complex Gaussian matrix law. -/
@[simp] theorem map_conjTranspose_stdComplexGaussianMatrix (N M : ℕ) :
    (stdComplexGaussianMatrix N M).map Matrix.conjTranspose =
      stdComplexGaussianMatrix M N := by
  apply map_injective_of_equiv (vecConjEquiv M N)
  have hcoe : (vecConjEquiv M N : Matrix (Fin M) (Fin N) ℂ → (Fin M × Fin N → ℂ)) =
      fun Y ↦ (Yᴴ).vec := rfl
  have hconj_meas : Measurable (Matrix.conjTranspose :
      Matrix (Fin N) (Fin M) ℂ → Matrix (Fin M) (Fin N) ℂ) :=
    Measurable.of_eval_matrix _ fun i j ↦ continuous_star.measurable.comp Matrix.measurable_apply
  have hvec_meas_MN : Measurable (fun Y : Matrix (Fin M) (Fin N) ℂ ↦ (Yᴴ).vec) :=
    (vecConjEquiv M N).measurable
  have hvec_meas_NM : Measurable (fun X : Matrix (Fin N) (Fin M) ℂ ↦ (Xᴴ).vec) :=
    (vecConjEquiv N M).measurable
  have hswap_meas : Measurable (fun z : Fin N × Fin M → ℂ ↦ z ∘ Prod.swap) :=
    Measurable.of_eval fun p ↦ measurable_pi_apply p.swap
  have hstar_meas : Measurable (fun w : Fin M × Fin N → ℂ ↦ star w) :=
    Measurable.of_eval fun p ↦ continuous_star.measurable.comp (measurable_pi_apply p)
  rw [hcoe, map_vec_conjTranspose_stdComplexGaussianMatrix M N,
    Measure.map_map hvec_meas_MN hconj_meas]
  have hcomp : ((fun Y : Matrix (Fin M) (Fin N) ℂ ↦ (Yᴴ).vec) ∘ Matrix.conjTranspose) =
      (fun w : Fin M × Fin N → ℂ ↦ star w) ∘
        ((fun z : Fin N × Fin M → ℂ ↦ z ∘ Prod.swap) ∘
          fun X : Matrix (Fin N) (Fin M) ℂ ↦ (Xᴴ).vec) := by
    funext X
    ext ⟨c, r⟩
    simp
  rw [hcomp, ← Measure.map_map hstar_meas (hswap_meas.comp hvec_meas_NM),
    ← Measure.map_map hswap_meas hvec_meas_NM,
    map_vec_conjTranspose_stdComplexGaussianMatrix N M]
  have hswap_law := map_comp_properComplexGaussianMeasure (0 : Fin N × Fin M → ℂ)
    Matrix.PosDef.one.posSemidef (Prod.swap : Fin M × Fin N → Fin N × Fin M)
  have hsub : (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ).submatrix Prod.swap Prod.swap = 1 := by
    ext ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
    simp [Matrix.one_apply, Prod.ext_iff, and_comm]
  have hzero : ((0 : Fin N × Fin M → ℂ) ∘ Prod.swap) = 0 := rfl
  rw [hswap_law, hzero, hsub]
  exact map_star_properComplexGaussianMeasure_zero_one

/-- For `N ≤ M`, the left Gram matrix `R * Rᴴ` of a standard `N × M` proper complex Gaussian
matrix is almost surely nonsingular. -/
theorem ae_isUnit_det_mul_conjTranspose_stdComplexGaussianMatrix {N M : ℕ} (hNM : N ≤ M) :
    ∀ᵐ R ∂stdComplexGaussianMatrix N M, IsUnit (R * Rᴴ).det := by
  have hZ := ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix (M := M) (K := N) hNM
  rw [← map_conjTranspose_stdComplexGaussianMatrix N M] at hZ
  have hgram_meas : Measurable (fun Z : Matrix (Fin M) (Fin N) ℂ ↦ Zᴴ * Z) :=
    Measurable.of_eval_matrix _ fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Finset.measurable_sum Finset.univ fun r _ ↦
        (continuous_star.measurable.comp Matrix.measurable_apply).mul Matrix.measurable_apply
  have hset : MeasurableSet {Z : Matrix (Fin M) (Fin N) ℂ | IsUnit (Zᴴ * Z).det} := by
    have heq : {Z : Matrix (Fin M) (Fin N) ℂ | IsUnit (Zᴴ * Z).det} =
        (fun Z : Matrix (Fin M) (Fin N) ℂ ↦ (Zᴴ * Z).det) ⁻¹' ({0}ᶜ) := by
      ext Z
      simp [isUnit_iff_ne_zero]
    rw [heq]
    exact (continuous_id.matrix_det.measurable.comp hgram_meas)
      (measurableSet_singleton 0).compl
  have hconj_meas : Measurable (Matrix.conjTranspose :
      Matrix (Fin N) (Fin M) ℂ → Matrix (Fin M) (Fin N) ℂ) :=
    Measurable.of_eval_matrix _ fun i j ↦ continuous_star.measurable.comp Matrix.measurable_apply
  have hpull := (ae_map_iff hconj_meas.aemeasurable hset).mp hZ
  filter_upwards [hpull] with R hR
  simpa only [Matrix.conjTranspose_conjTranspose] using hR

/-- For `N ≤ M`, `R ↦ Matrix.orthogonalComplementProj R` is integrable under
`stdComplexGaussianMatrix N M`. -/
theorem integrable_orthogonalComplementProj_stdComplexGaussianMatrix {N M : ℕ} (hNM : N ≤ M) :
    Integrable (fun R : Matrix (Fin N) (Fin M) ℂ ↦ Matrix.orthogonalComplementProj R)
      (stdComplexGaussianMatrix N M) :=
  integrable_orthogonalComplementProj aemeasurable_id
    (ae_isUnit_det_mul_conjTranspose_stdComplexGaussianMatrix hNM)

/-- Expected orthogonal complement projection of a standard `N × M` proper complex Gaussian matrix
for `N ≤ M` and `0 < M`: `𝔼[I_M - Rᴴ (R Rᴴ)⁻¹ R] = ((M - N) / M) • I_M`. -/
theorem integral_orthogonalComplementProj_stdComplexGaussianMatrix {N M : ℕ}
    (hNM : N ≤ M) (hM : 0 < M) :
    ∫ R : Matrix (Fin N) (Fin M) ℂ, Matrix.orthogonalComplementProj R
        ∂stdComplexGaussianMatrix N M =
      (((M : ℂ) - (N : ℂ)) / (M : ℂ)) • (1 : Matrix (Fin M) (Fin M) ℂ) :=
  integral_orthogonalComplementProj_of_rightUnitaryInvariant aemeasurable_id hM
    (ae_isUnit_det_mul_conjTranspose_stdComplexGaussianMatrix hNM) fun U hU ↦ by
      rw [Measure.map_id']
      exact map_mul_right_stdComplexGaussianMatrix N M hU

/-- Non-vacuity witness at `N = 1, M = 3`: `stdComplexGaussianMatrix 1 3` is a probability measure
under which `R * Rᴴ` is almost surely nonsingular and
`𝔼[I₃ - Rᴴ (R Rᴴ)⁻¹ R] = (2 / 3) • I₃`. -/
theorem exists_orthogonalComplementProj_mean_witness :
    IsProbabilityMeasure (stdComplexGaussianMatrix 1 3) ∧
    (∀ᵐ R ∂stdComplexGaussianMatrix 1 3, IsUnit (R * Rᴴ).det) ∧
    (∫ R : Matrix (Fin 1) (Fin 3) ℂ, Matrix.orthogonalComplementProj R
        ∂stdComplexGaussianMatrix 1 3 =
      ((2 : ℂ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  refine ⟨inferInstance,
    ae_isUnit_det_mul_conjTranspose_stdComplexGaussianMatrix (by decide), ?_⟩
  rw [integral_orthogonalComplementProj_stdComplexGaussianMatrix (by decide) (by decide)]
  norm_num

end ProbabilityTheory
