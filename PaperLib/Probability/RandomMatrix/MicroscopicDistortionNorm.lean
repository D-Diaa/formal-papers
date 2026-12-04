/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.Analysis.Matrix.SingularValues

import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Logarithmic Spectral Distortion Norm and Singular-Value Inversion Duality

This module develops the deterministic matrix-analytic foundation for microscopic singular-value
and spectral distortion bounds on real matrices:

1. **Logarithmic spectral distortion norm (`Matrix.spectralDistortionNorm`, $\|M\|_\ast$)**:
   definitional API, nonnegativity, exact squared expansion, zero/negation/scaling rules,
   vanishing characterization, two-sided Frobenius comparisons, and leading-singular-value lower
   bound.
2. **Continuity and Borel measurability**:
   continuity and measurability of singular values (`Matrix.continuous_singularValues_apply`,
   `Matrix.measurable_singularValues_apply`), matrix inversion (`Matrix.measurable_inv`),
   $\ell_2$ operator norm (`Matrix.measurable_l2_opNorm`), and `Matrix.spectralDistortionNorm`.
3. **Singular-value reversal under matrix inversion**:
   `Matrix.singularValues_inv_apply`, showing $\sigma_i(A^{-1}) = (\sigma_{n-1-i}(A))^{-1}$ for
   invertible $A \in \mathbb{R}^{n \times n}$, together with `Matrix.singularValues_le_l2_opNorm`.

## Main declarations

* `Matrix.spectralDistortionNorm`, `Matrix.spectralDistortionNorm_def`,
  `Matrix.spectralDistortionNorm_nonneg`, `Matrix.sq_spectralDistortionNorm`,
  `Matrix.spectralDistortionNorm_zero`, `Matrix.spectralDistortionNorm_zero_cols`,
  `Matrix.spectralDistortionNorm_neg`, `Matrix.spectralDistortionNorm_smul`,
  `Matrix.spectralDistortionNorm_eq_zero_iff`.
* `Matrix.log_two_mul_frobenius_le_spectralDistortionNorm`,
  `Matrix.spectralDistortionNorm_le_log_mul_frobenius`,
  `Matrix.log_two_mul_singularValues_zero_le_spectralDistortionNorm`.
* `Matrix.singularValues_le_l2_opNorm`, `Matrix.continuous_singularValues_apply`,
  `Matrix.measurable_singularValues_apply`, `Matrix.continuous_spectralDistortionNorm`,
  `Matrix.measurable_spectralDistortionNorm`, `Matrix.measurable_inv`,
  `Matrix.measurable_l2_opNorm`, `Matrix.singularValues_inv_apply`.
-/

public section
noncomputable section

open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Matrix

section SpectralDistortionNorm

/-- Logarithmic spectral distortion norm
$\|M\|_\ast = \bigl(\sum_{i=0}^{n-1} \sigma_i(M)^2 (\log(i + 2))^2\bigr)^{1/2}$ of an $m \times n$
real matrix $M$, matching $(\sum_{k=1}^n \sigma_k(M)^2 (\log(1 + k))^2)^{1/2}$ in $1$-indexed
singular-value notation. -/
@[expose] def spectralDistortionNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n,
    (M.toEuclideanLin.singularValues i) ^ 2 * (Real.log ((i.val + 2 : ℕ) : ℝ)) ^ 2)

/-- Definitional unfolding of `Matrix.spectralDistortionNorm`. -/
theorem spectralDistortionNorm_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    M.spectralDistortionNorm = Real.sqrt (∑ i : Fin n,
      (M.toEuclideanLin.singularValues i) ^ 2 * (Real.log ((i.val + 2 : ℕ) : ℝ)) ^ 2) := by rfl

/-- Nonnegativity of `Matrix.spectralDistortionNorm`. -/
theorem spectralDistortionNorm_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ M.spectralDistortionNorm := Real.sqrt_nonneg _

/-- Exact squared expansion of `Matrix.spectralDistortionNorm`. -/
theorem sq_spectralDistortionNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    M.spectralDistortionNorm ^ 2 = ∑ i : Fin n,
      (M.toEuclideanLin.singularValues i) ^ 2 * (Real.log ((i.val + 2 : ℕ) : ℝ)) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- `Matrix.spectralDistortionNorm` of the zero matrix vanishes. -/
@[simp, grind =]
theorem spectralDistortionNorm_zero {m n : ℕ} :
    (0 : Matrix (Fin m) (Fin n) ℝ).spectralDistortionNorm = 0 := by
  simp [spectralDistortionNorm_def]

/-- `Matrix.spectralDistortionNorm` of a matrix with zero columns vanishes. -/
@[simp, grind =]
theorem spectralDistortionNorm_zero_cols {m : ℕ} (M : Matrix (Fin m) (Fin 0) ℝ) :
    M.spectralDistortionNorm = 0 := by simp [spectralDistortionNorm_def]

/-- Symmetry of `Matrix.spectralDistortionNorm` under negation. -/
@[simp, grind =]
theorem spectralDistortionNorm_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (-M).spectralDistortionNorm = M.spectralDistortionNorm := by
  have hsv : (-M).toEuclideanLin.singularValues = M.toEuclideanLin.singularValues :=
    LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ by simp
  rw [spectralDistortionNorm_def, spectralDistortionNorm_def, hsv]

/-- Positive homogeneity of `Matrix.spectralDistortionNorm` under real scalar multiplication. -/
theorem spectralDistortionNorm_smul {m n : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    (c • M).spectralDistortionNorm = |c| * M.spectralDistortionNorm := by
  have hsv (i : Fin n) :
      (c • M).toEuclideanLin.singularValues i = |c| * M.toEuclideanLin.singularValues i := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have h1 : (c • M).toEuclideanLin.singularValues i ≤ |c| * M.toEuclideanLin.singularValues i :=
        LinearMap.singularValues_le_mul_of_norm_apply_le
          (fun x ↦ by simp [norm_smul, Real.norm_eq_abs]) i
      have h2 : M.toEuclideanLin.singularValues i ≤ |c⁻¹| * (c • M).toEuclideanLin.singularValues i
        := LinearMap.singularValues_le_mul_of_norm_apply_le (fun x ↦ by
          rw [show M.toEuclideanLin x = c⁻¹ • (c • M).toEuclideanLin x by
            simp [smul_smul, inv_mul_cancel₀ hc], norm_smul, Real.norm_eq_abs]) i
      rw [abs_inv] at h2; linarith [(le_inv_mul_iff₀ (abs_pos.mpr hc)).mp h2]
  rw [spectralDistortionNorm_def, spectralDistortionNorm_def, ← Real.sqrt_sq (abs_nonneg c),
    ← Real.sqrt_mul (sq_nonneg |c|), Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hsv i]; ring

private lemma sq_singularValues_eq_gram_eigenvalues₀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin n) :
    (M.toEuclideanLin.singularValues i) ^ 2 =
      (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm i) := by
  let j : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm i
  rw [show (i : ℕ) = (j : ℕ) from rfl, LinearMap.sq_singularValues_fin _ finrank_euclideanSpace j]
  simp only [Matrix.IsHermitian.eigenvalues₀]
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr
    (by rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        exact (Matrix.toLpLin_mul_same 2 Mᴴ M).symm) _ _ _) j

private lemma sum_sq_singularValues_eq_sum_sq_entries {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i : Fin n, (M.toEuclideanLin.singularValues i) ^ 2 =
      ∑ a : Fin m, ∑ b : Fin n, M a b ^ 2 := by
  have h1 : ∑ i : Fin n, (M.toEuclideanLin.singularValues i) ^ 2 =
      ∑ i : Fin (Fintype.card (Fin n)),
        (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues₀ i :=
    Finset.sum_bij (fun i _ ↦ Fin.cast (Fintype.card_fin n).symm i)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
      (fun j _ ↦ ⟨Fin.cast (Fintype.card_fin n) j, Finset.mem_univ _, by simp⟩)
      (fun i _ ↦ sq_singularValues_eq_gram_eigenvalues₀ M i)
  have h2 : ∑ i : Fin (Fintype.card (Fin n)),
      (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues₀ i = (Mᴴ * M).trace := by
    rw [(Matrix.isHermitian_conjTranspose_mul_self M).trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq, Matrix.IsHermitian.eigenvalues]
    exact (Equiv.sum_comp _ (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues₀).symm
  rw [h1, h2, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

/-- Vanishing characterization: `M.spectralDistortionNorm = 0` if and only if `M = 0`. -/
@[simp, grind =]
theorem spectralDistortionNorm_eq_zero_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} :
    M.spectralDistortionNorm = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ spectralDistortionNorm_zero⟩
  have hsq : M.spectralDistortionNorm ^ 2 = 0 := by rw [h, zero_pow two_ne_zero]
  rw [sq_spectralDistortionNorm, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hsq
  have hsv0 (i : Fin n) : (M.toEuclideanLin.singularValues i) ^ 2 = 0 := by
    have hlp : 0 < Real.log ((i.val + 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < i.val + 2))
    exact (mul_eq_zero.mp (hsq i (Finset.mem_univ i))).resolve_right
      fun h2 ↦ hlp.ne' (sq_eq_zero_iff.mp h2)
  have hent : ∑ a : Fin m, ∑ b : Fin n, M a b ^ 2 = 0 := by
    rw [← sum_sq_singularValues_eq_sum_sq_entries]; exact Finset.sum_eq_zero fun i _ ↦ hsv0 i
  ext a b
  have ha := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hent a (Finset.mem_univ a)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp ha b
    (Finset.mem_univ b))

/-- Lower comparison of `Matrix.spectralDistortionNorm` with the Frobenius norm:
$\log 2 \cdot \|M\|_F \le \|M\|_\ast$. -/
theorem log_two_mul_frobenius_le_spectralDistortionNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Real.log 2 * Real.sqrt (∑ a : Fin m, ∑ b : Fin n, M a b ^ 2) ≤ M.spectralDistortionNorm := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [← Real.sqrt_sq hlog2, ← Real.sqrt_mul (sq_nonneg _),
    ← sum_sq_singularValues_eq_sum_sq_entries, Finset.mul_sum, spectralDistortionNorm_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [mul_comm (Real.log 2 ^ 2)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hlog2 (Real.log_le_log two_pos (by exact_mod_cast (by omega : 2 ≤ i.val + 2)))
      2) (sq_nonneg _)

/-- Upper comparison of `Matrix.spectralDistortionNorm` with the Frobenius norm:
$\|M\|_\ast \le \log(n + 1) \cdot \|M\|_F$. -/
theorem spectralDistortionNorm_le_log_mul_frobenius {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    M.spectralDistortionNorm ≤
      Real.log ((n + 1 : ℕ) : ℝ) * Real.sqrt (∑ a : Fin m, ∑ b : Fin n, M a b ^ 2) := by
  have hlogn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1))
  rw [← Real.sqrt_sq hlogn, ← Real.sqrt_mul (sq_nonneg _),
    ← sum_sq_singularValues_eq_sum_sq_entries, Finset.mul_sum, spectralDistortionNorm_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [mul_comm (Real.log ((n + 1 : ℕ) : ℝ) ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ i.val + 2)))
    (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : i.val + 2 ≤ n + 1))) 2)
    (sq_nonneg _)

/-- Lower bound by the leading singular value: $\log 2 \cdot \sigma_0(M) \le \|M\|_\ast$ for
$n \ge 1$. -/
theorem log_two_mul_singularValues_zero_le_spectralDistortionNorm {m n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    Real.log 2 * M.toEuclideanLin.singularValues 0 ≤ M.spectralDistortionNorm := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hnn : 0 ≤ Real.log 2 * M.toEuclideanLin.singularValues 0 :=
    mul_nonneg (Real.log_nonneg (by norm_num)) (M.toEuclideanLin.singularValues_nonneg 0)
  rw [← Real.sqrt_sq hnn, spectralDistortionNorm_def]
  let f : Fin n → ℝ := fun i ↦
    (M.toEuclideanLin.singularValues i) ^ 2 * (Real.log ((i.val + 2 : ℕ) : ℝ)) ^ 2
  refine Real.sqrt_le_sqrt ?_
  rw [show (Real.log 2 * M.toEuclideanLin.singularValues 0) ^ 2 = f i₀ by
    dsimp only [f, i₀]; norm_num; ring]
  exact Finset.single_le_sum (f := f) (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (Finset.mem_univ i₀)

/-- Every singular value of a square real matrix is bounded by its $\ell_2$ operator norm. -/
theorem singularValues_le_l2_opNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    M.toEuclideanLin.singularValues i ≤ ‖M‖ := by
  obtain ⟨U, V, hUV⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary M
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hUV
  have hnorm : ‖M‖ = ‖fun j : Fin n ↦ M.toEuclideanLin.singularValues j‖ := by
    conv_lhs => rw [hUV]
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  rw [hnorm]
  exact (Real.norm_of_nonneg (M.toEuclideanLin.singularValues_nonneg i)).symm.trans_le
    (norm_le_pi_norm (fun j : Fin n ↦ M.toEuclideanLin.singularValues j) i)

private lemma continuous_sum_fin {α : Type*} [TopologicalSpace α] {k : ℕ}
    (g : Fin k → α → ℝ) (hg : ∀ i, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i : Fin k, g i x) := by
  suffices ∀ s : Finset (Fin k), Continuous (fun x ↦ ∑ i ∈ s, g i x) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    rw [show (fun x ↦ ∑ j ∈ insert i s, g j x) = fun x ↦ g i x + ∑ j ∈ s, g j x from
      funext fun x ↦ Finset.sum_insert hi]
    exact (hg i).add ih

/-- Continuity of singular values `M ↦ M.toEuclideanLin.singularValues i` on real matrices. -/
@[fun_prop]
theorem continuous_singularValues_apply {m n : ℕ} (i : Fin n) :
    Continuous (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.toEuclideanLin.singularValues i) := by
  have hEq : (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.toEuclideanLin.singularValues i) = fun M ↦
      Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm i)) := by
    ext M; rw [← sq_singularValues_eq_gram_eigenvalues₀,
      Real.sqrt_sq (M.toEuclideanLin.singularValues_nonneg i)]
  rw [hEq]
  have hgram : Continuous (fun M : Matrix (Fin m) (Fin n) ℝ ↦
      (⟨Mᴴ * M, Matrix.isHermitian_conjTranspose_mul_self M⟩ :
        {B : Matrix (Fin n) (Fin n) ℝ // B.IsHermitian})) :=
    (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).subtype_mk _
  exact Real.continuous_sqrt.comp ((continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
    hgram))

/-- Measurability of `M ↦ M.toEuclideanLin.singularValues k` for every index `k : ℕ`. -/
@[fun_prop]
theorem measurable_singularValues_apply {m n : ℕ} (k : ℕ) :
    Measurable (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.toEuclideanLin.singularValues k) := by
  by_cases hk : k < n
  · exact (continuous_singularValues_apply (m := m) (n := n) ⟨k, hk⟩).measurable
  · have heq : (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.toEuclideanLin.singularValues k) = 0 := by
      ext M; refine M.toEuclideanLin.singularValues_of_finrank_le ?_
      rw [finrank_euclideanSpace_fin]; omega
    rw [heq]; exact measurable_const

/-- Continuity of `Matrix.spectralDistortionNorm` on `Matrix (Fin m) (Fin n) ℝ`. -/
@[fun_prop]
theorem continuous_spectralDistortionNorm {m n : ℕ} :
    Continuous (spectralDistortionNorm : Matrix (Fin m) (Fin n) ℝ → ℝ) :=
  Real.continuous_sqrt.comp (continuous_sum_fin _ fun i ↦
    ((continuous_singularValues_apply i).pow 2).mul continuous_const)

/-- Measurability of `Matrix.spectralDistortionNorm` for the entrywise Borel $\sigma$-algebra. -/
@[fun_prop]
theorem measurable_spectralDistortionNorm {m n : ℕ} :
    Measurable (spectralDistortionNorm : Matrix (Fin m) (Fin n) ℝ → ℝ) :=
  continuous_spectralDistortionNorm.measurable

/-- Borel measurability of matrix inversion `M ↦ M⁻¹` on `Matrix (Fin n) (Fin n) ℝ`. -/
@[fun_prop]
theorem measurable_inv {n : ℕ} :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M⁻¹) := by
  have hdet : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.det) :=
    continuous_id.matrix_det.measurable
  have hadj : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.adjugate) :=
    continuous_id.matrix_adjugate.measurable
  rw [show (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate from
    funext fun M ↦ by ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact hdet.inv.smul hadj

/-- Borel measurability of the $\ell_2$ operator norm `M ↦ ‖M‖` on `Matrix (Fin n) (Fin n) ℝ`. -/
@[fun_prop]
theorem measurable_l2_opNorm {n : ℕ} :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ‖M‖) := by
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun M ↦ (Matrix.toEuclideanLin M).toContinuousLinearMap
      map_add' := fun X Y ↦ by ext x i; simp [Matrix.toEuclideanLin]
      map_smul' := fun c X ↦ by ext x i; simp [Matrix.toEuclideanLin] }
  have heq : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ‖M‖) = fun M ↦ ‖L M‖ := by
    ext M; rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]; rfl
  rw [heq]; exact (LinearMap.continuous_of_finiteDimensional L).norm.measurable

end SpectralDistortionNorm

section InverseSingularValues

private def permMat {n : ℕ} (e : Fin n ≃ Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ if a = e b then 1 else 0

private lemma permMat_mem_unitaryGroup {n : ℕ} (e : Fin n ≃ Fin n) :
    permMat e ∈ Matrix.unitaryGroup (Fin n) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext a b
  simp only [permMat, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm b)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
  · intro k _ hk; simp [show b ≠ e k from fun h ↦ hk (e.symm_apply_eq.mpr h).symm]
  · intro hb; exact absurd (Finset.mem_univ _) hb

private lemma permMat_conj_diagonal {n : ℕ} (e : Fin n ≃ Fin n) (f : Fin n → ℝ) :
    permMat e * Matrix.diagonal (fun j ↦ f (e j)) * star (permMat e) = Matrix.diagonal f := by
  ext a b
  rw [show permMat e * Matrix.diagonal (fun j ↦ f (e j)) =
      Matrix.of fun i k ↦ permMat e i k * f (e k) by ext i k; simp [Matrix.mul_diagonal]]
  simp only [permMat, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (e.symm b)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]; by_cases hab : a = b <;> simp [hab]
  · intro k _ hk; simp [show b ≠ e k from fun h ↦ hk (e.symm_apply_eq.mpr h).symm]
  · intro hb; exact absurd (Finset.mem_univ _) hb

/-- **Singular-value reversal under matrix inversion**: for any invertible $n \times n$ real matrix
$A$ and any $i \in \mathrm{Fin}\,n$, $\sigma_i(A^{-1}) = (\sigma_{n - 1 - i}(A))^{-1}$. -/
theorem singularValues_inv_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (i : Fin n) :
    (A⁻¹).toEuclideanLin.singularValues i = (A.toEuclideanLin.singularValues i.rev)⁻¹ := by
  obtain ⟨U, V, hUV⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hUV
  let d : Fin n → ℝ := fun j ↦ A.toEuclideanLin.singularValues j
  have hd_pos (j : Fin n) : 0 < d j := by
    refine (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos _).mp (fun x y hxy ↦ ?_) j
      (by rw [finrank_euclideanSpace_fin]; exact j.isLt)
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hm : A⁻¹ *ᵥ (A *ᵥ x.ofLp) = A⁻¹ *ᵥ (A *ᵥ y.ofLp) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ A⁻¹ *ᵥ v.ofLp) hxy
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec] at hm
    exact WithLp.ofLp_injective 2 hm
  let P : Matrix.unitaryGroup (Fin n) ℝ := ⟨permMat Fin.revPerm, permMat_mem_unitaryGroup _⟩
  let U' : Matrix.unitaryGroup (Fin n) ℝ := star V * P
  let V' : Matrix.unitaryGroup (Fin n) ℝ := star P * star U
  have hP_diag : (P : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun j ↦ (d j.rev)⁻¹) *
      star (P : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun j ↦ (d j)⁻¹) :=
    permMat_conj_diagonal Fin.revPerm (fun j ↦ (d j)⁻¹)
  have hinv_eq : A⁻¹ = (U' : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun j : Fin n ↦ (d j.rev)⁻¹) * (V' : Matrix (Fin n) (Fin n) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    have hD1 : Matrix.diagonal d * Matrix.diagonal (fun j ↦ (d j)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one using 2
      ext j; exact mul_inv_cancel₀ (hd_pos j).ne'
    have hM_d : (U' : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun j ↦ (d j.rev)⁻¹) *
        (V' : Matrix (Fin n) (Fin n) ℝ) = star (V : Matrix (Fin n) (Fin n) ℝ) *
          Matrix.diagonal (fun j ↦ (d j)⁻¹) * star (U : Matrix (Fin n) (Fin n) ℝ) := by
      rw [← hP_diag]; dsimp only [U', V']
      simp only [Submonoid.coe_mul, Unitary.coe_star, mul_assoc]
    have hA_d : A = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d *
        (V : Matrix (Fin n) (Fin n) ℝ) := hUV
    have hU1 : (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Unitary.coe_mul_star_self U
    have hV1 : (V : Matrix (Fin n) (Fin n) ℝ) * star (V : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Unitary.coe_mul_star_self V
    rw [hA_d, hM_d]
    calc (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d * (V : Matrix (Fin n) (Fin n) ℝ) *
            (star (V : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun j ↦ (d j)⁻¹) *
              star (U : Matrix (Fin n) (Fin n) ℝ))
        = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d *
            ((V : Matrix (Fin n) (Fin n) ℝ) * star (V : Matrix (Fin n) (Fin n) ℝ)) *
            Matrix.diagonal (fun j ↦ (d j)⁻¹) * star (U : Matrix (Fin n) (Fin n) ℝ) := by
              simp only [mul_assoc]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * (Matrix.diagonal d * Matrix.diagonal (fun j ↦ (d j)⁻¹)) *
            star (U : Matrix (Fin n) (Fin n) ℝ) := by rw [hV1, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hD1, mul_one, hU1]
  have hanti : Antitone (fun j : Fin n ↦ (d j.rev)⁻¹) := fun _ _ hj ↦
    inv_anti₀ (hd_pos _) (A.toEuclideanLin.singularValues_antitone (Fin.rev_anti hj))
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using
    Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A⁻¹
      (fun j ↦ (d j.rev)⁻¹) (fun j ↦ inv_nonneg.mpr (hd_pos j.rev).le) hanti U' V' hinv_eq i

end InverseSingularValues

end Matrix
