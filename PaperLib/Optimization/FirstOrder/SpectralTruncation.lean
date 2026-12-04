/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.NumericalAnalysis.LinearAlgebra.OrthogonalDiagonal
import PaperLib.Probability.PointProcess.DeterminantalPointProcess.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Spectral Magnitude Clamping, Truncated Inverses, and Subspace Preconditioning

Reusable matrix-theoretic infrastructure for spectral magnitude clamping, truncated spectral
inversion, Frobenius non-expansiveness, and orthogonal subspace preconditioning on real finite
matrices `Matrix ι ι ℝ`:

1. **Scalar magnitude clamping (`Matrix.absClamp`)**: clamping `|x|` into `[ω, Ω]` via
   `min (max |x| ω) Ω`, symmetry, interval bounds, positivity, and the contraction inequality
   `|absClamp ω Ω x - h| ≤ |x - h|` for `0 ≤ ω ≤ h ≤ Ω`.
2. **Real Frobenius entrywise sum-of-squares expansion**:
   `Matrix.frobenius_norm_sq_eq_sum_sq_real` (combined with real orthogonal Frobenius invariance
   from `PaperLib.NumericalAnalysis.LinearAlgebra.OrthogonalDiagonal`).
3. **Spectral magnitude clamping and truncated inverse (`Matrix.spectralAbsClamp`,
   `Matrix.spectralAbsClampInv`)**: continuous functional calculus realizations, eigenvector-unitary
   and orthogonal-eigendecomposition formulas, Hermiticity, positive definiteness, inverse duality,
   sharp Loewner and `L2Operator` norm bounds, and Frobenius non-expansiveness
   `Matrix.frobenius_norm_spectralAbsClamp_sub_le` onto `{H | ω • 1 ≤ H ∧ H ≤ Ω • 1}`.
4. **Subspace truncated inverse operator (`Matrix.subspaceTruncatedInv`)**:
   `V * spectralAbsClampInv ω Ω S * Vᵀ + ρ • (1 - V * Vᵀ)` for isometric `Vᵀ * V = 1`,
   Hermiticity, real congruence positivity (combined with complementary projector positivity from
   `PaperLib.Probability.PointProcess.DeterminantalPointProcess.Basic`), sharp general Loewner
   bounds `min Ω⁻¹ ρ • 1 ≤ T ≤ max ω⁻¹ ρ • 1` and specialized bounds (`Ω⁻¹ • 1 ≤ T`,
   `T ≤ ω⁻¹ • 1`, `T ≤ (2 / ω) • 1`), positive definiteness, and orthogonal subspace action
   decomposition.
5. **Concrete `Fin 2` witnesses**: positive witnesses on indefinite diagonal and rank-1 subspace
   matrices together with a `0`-matrix sharpness counterexample showing `ω • 1 ≤ H` cannot be
   omitted from Frobenius non-expansiveness.

## Main declarations

- **Scalar magnitude clamping**: `Matrix.absClamp`, `Matrix.absClamp_def`,
  `Matrix.absClamp_neg`, `Matrix.absClamp_abs`, `Matrix.absClamp_of_mem_Icc`,
  `Matrix.absClamp_of_le`, `Matrix.absClamp_of_ge`, `Matrix.le_absClamp`, `Matrix.absClamp_le`,
  `Matrix.absClamp_mem_Icc`, `Matrix.absClamp_nonneg`, `Matrix.absClamp_pos`,
  `Matrix.absClamp_ne_zero`, `Matrix.abs_absClamp_sub_le`.
- **Real Frobenius entrywise expansion**: `Matrix.frobenius_norm_sq_eq_sum_sq_real`.
- **Spectral magnitude clamping & truncated inverse**: `Matrix.spectralAbsClamp`,
  `Matrix.spectralAbsClampInv`, `Matrix.spectralAbsClamp_def`, `Matrix.spectralAbsClampInv_def`,
  `Matrix.spectralAbsClamp_diagonal`, `Matrix.spectralAbsClampInv_diagonal`,
  `Matrix.spectralAbsClamp_neg`, `Matrix.spectralAbsClampInv_neg`,
  `Matrix.spectralAbsClamp_eq_eigenvectorUnitary`,
  `Matrix.spectralAbsClampInv_eq_eigenvectorUnitary`, `Matrix.spectralAbsClamp_eq_of_eigendecomp`,
  `Matrix.spectralAbsClampInv_eq_of_eigendecomp`, `Matrix.isHermitian_spectralAbsClamp`,
  `Matrix.isHermitian_spectralAbsClampInv`, `Matrix.spectralAbsClamp_mul_spectralAbsClampInv`,
  `Matrix.spectralAbsClampInv_mul_spectralAbsClamp`, `Matrix.spectralAbsClampInv_eq_inv`,
  `Matrix.inv_spectralAbsClampInv`, `Matrix.posDef_spectralAbsClamp`,
  `Matrix.posDef_spectralAbsClampInv`, `Matrix.smul_one_le_spectralAbsClamp`,
  `Matrix.spectralAbsClamp_le_smul_one`, `Matrix.inv_smul_one_le_spectralAbsClampInv`,
  `Matrix.spectralAbsClampInv_le_inv_smul_one`, `Matrix.l2_opNorm_spectralAbsClamp_le`,
  `Matrix.l2_opNorm_spectralAbsClampInv_le`, `Matrix.frobenius_norm_spectralAbsClamp_sub_le`.
- **Subspace truncated inverse**: `Matrix.subspaceTruncatedInv`,
  `Matrix.subspaceTruncatedInv_def`, `Matrix.isHermitian_subspaceTruncatedInv`,
  `Matrix.posSemidef_mul_mul_transpose_of_posSemidef`,
  `Matrix.min_inv_smul_one_le_subspaceTruncatedInv`,
  `Matrix.subspaceTruncatedInv_le_max_inv_smul_one`,
  `Matrix.inv_smul_one_le_subspaceTruncatedInv`, `Matrix.subspaceTruncatedInv_le_inv_smul_one`,
  `Matrix.subspaceTruncatedInv_le_two_div_smul_one`, `Matrix.posDef_subspaceTruncatedInv`,
  `Matrix.subspaceTruncatedInv_mulVec_decomp`.
- **Concrete `Fin 2` witnesses**: `Matrix.spectralAbsClamp_fin_two_witness`,
  `Matrix.spectralAbsClamp_indefinite_fin_two_witness`,
  `Matrix.subspaceTruncatedInv_fin_two_witness`,
  `Matrix.spectralAbsClamp_frobenius_sharpness_fin_two`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Scalar Magnitude Clamping -/

section AbsClamp

/-- Scalar magnitude clamping of `x : ℝ` to the interval `[ω, Ω]`: `min (max |x| ω) Ω`. -/
def absClamp (ω Ω x : ℝ) : ℝ :=
  min (max |x| ω) Ω

/-- Definitional unfolding of `Matrix.absClamp`. -/
theorem absClamp_def (ω Ω x : ℝ) : absClamp ω Ω x = min (max |x| ω) Ω := rfl

@[simp, grind =]
theorem absClamp_neg (ω Ω x : ℝ) : absClamp ω Ω (-x) = absClamp ω Ω x := by
  simp only [absClamp_def, abs_neg]

@[simp, grind =]
theorem absClamp_abs (ω Ω x : ℝ) : absClamp ω Ω |x| = absClamp ω Ω x := by
  simp only [absClamp_def, abs_abs]

@[simp, grind =]
theorem absClamp_of_mem_Icc {ω Ω x : ℝ} (hx : |x| ∈ Set.Icc ω Ω) :
    absClamp ω Ω x = |x| := by
  rw [absClamp_def, max_eq_left hx.1, min_eq_left hx.2]

/-- If `ω ≤ Ω` and `|x| ≤ ω`, then `absClamp ω Ω x = ω`. -/
theorem absClamp_of_le {ω Ω x : ℝ} (hωΩ : ω ≤ Ω) (hx : |x| ≤ ω) :
    absClamp ω Ω x = ω := by
  rw [absClamp_def, max_eq_right hx, min_eq_left hωΩ]

/-- If `ω ≤ Ω` and `Ω ≤ |x|`, then `absClamp ω Ω x = Ω`. -/
theorem absClamp_of_ge {ω Ω x : ℝ} (hωΩ : ω ≤ Ω) (hx : Ω ≤ |x|) :
    absClamp ω Ω x = Ω := by
  rw [absClamp_def, max_eq_left (hωΩ.trans hx), min_eq_right hx]

/-- Lower bound `ω ≤ absClamp ω Ω x` whenever `ω ≤ Ω`. -/
theorem le_absClamp {ω Ω x : ℝ} (hωΩ : ω ≤ Ω) : ω ≤ absClamp ω Ω x :=
  le_min (le_max_right |x| ω) hωΩ

/-- Upper bound `absClamp ω Ω x ≤ Ω`. -/
theorem absClamp_le (ω Ω x : ℝ) : absClamp ω Ω x ≤ Ω :=
  min_le_right _ _

/-- Interval membership `absClamp ω Ω x ∈ Set.Icc ω Ω` whenever `ω ≤ Ω`. -/
theorem absClamp_mem_Icc {ω Ω x : ℝ} (hωΩ : ω ≤ Ω) :
    absClamp ω Ω x ∈ Set.Icc ω Ω :=
  ⟨le_absClamp hωΩ, absClamp_le ω Ω x⟩

/-- Nonnegativity `0 ≤ absClamp ω Ω x` whenever `0 ≤ Ω`. -/
theorem absClamp_nonneg {ω Ω x : ℝ} (hΩ : 0 ≤ Ω) : 0 ≤ absClamp ω Ω x :=
  le_min (le_max_of_le_left (abs_nonneg x)) hΩ

/-- Strict positivity `0 < absClamp ω Ω x` whenever `0 < ω` and `ω ≤ Ω`. -/
theorem absClamp_pos {ω Ω x : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω) :
    0 < absClamp ω Ω x :=
  hω.trans_le (le_absClamp hωΩ)

/-- Nonvanishing `absClamp ω Ω x ≠ 0` whenever `0 < ω` and `ω ≤ Ω`. -/
theorem absClamp_ne_zero {ω Ω x : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω) :
    absClamp ω Ω x ≠ 0 :=
  (absClamp_pos hω hωΩ).ne'

/-- Scalar contraction of magnitude clamping toward any target `h ∈ [ω, Ω]` with `0 ≤ ω`:
`|absClamp ω Ω x - h| ≤ |x - h|`. -/
theorem abs_absClamp_sub_le {ω Ω x h : ℝ} (hω : 0 ≤ ω) (hωh : ω ≤ h) (hhΩ : h ≤ Ω) :
    |absClamp ω Ω x - h| ≤ |x - h| := by
  have hωΩ : ω ≤ Ω := hωh.trans hhΩ
  have hh0 : 0 ≤ h := hω.trans hωh
  have hclamp : |absClamp ω Ω x - h| ≤ |(|x|) - h| := by
    rw [absClamp_def]
    rcases le_total |x| ω with hxω | hωx
    · rw [max_eq_right hxω, min_eq_left hωΩ, abs_of_nonpos (sub_nonpos.mpr hωh),
        abs_of_nonpos (sub_nonpos.mpr (hxω.trans hωh))]
      linarith
    · rcases le_total |x| Ω with hxΩ | hΩx
      · rw [max_eq_left hωx, min_eq_left hxΩ]
      · rw [max_eq_left hωx, min_eq_right hΩx, abs_of_nonneg (sub_nonneg.mpr hhΩ),
          abs_of_nonneg (sub_nonneg.mpr (hhΩ.trans hΩx))]
        linarith
  have habs : |(|x|) - h| ≤ |x - h| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, abs_of_nonpos (sub_nonpos.mpr (hx.trans hh0)), abs_le]
      constructor <;> linarith
  exact hclamp.trans habs

end AbsClamp

/-! ### 2. Real Frobenius Entrywise Sum-of-Squares Expansion -/

section OrthogonalFrobenius

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius norm of a real matrix as the entrywise sum of squares. -/
theorem frobenius_norm_sq_eq_sum_sq_real {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq]

end OrthogonalFrobenius

/-! ### 3. Spectral Magnitude Clamping and Truncated Inverse -/

section SpectralAbsClamp

private lemma isHermitian_diagonal_real {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    (diagonal d).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma cfc_diagonal_real (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal d) = diagonal (fun i ↦ f (d i)) := by
  refine toEuclideanLin.injective ((EuclideanSpace.basisFun ι ℝ).toBasis.ext fun k ↦ ?_)
  have heig : toEuclideanLin (diagonal d) (EuclideanSpace.basisFun ι ℝ k) =
      d k • EuclideanSpace.basisFun ι ℝ k := by
    ext j
    simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hjk : j = k <;> simp [hjk]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [(isHermitian_diagonal_real d).toEuclideanLin_cfc_apply_of_apply_eq_smul f heig]
  ext j
  simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

private lemma cfc_conj_orthogonal_diagonal {V : Matrix ι ι ℝ}
    (hV : V ∈ Matrix.unitaryGroup ι ℝ) (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (V * diagonal d * Vᵀ) = V * diagonal (fun i ↦ f (d i)) * Vᵀ := by
  have hD : (diagonal d).IsHermitian := isHermitian_diagonal_real d
  have hM : (V * diagonal d * Vᵀ).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_mul_conjTranspose V hD
  have hVtV : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' ι ℝ).mp hV
  have hVVt : V * Vᵀ = 1 := (mem_orthogonalGroup_iff ι ℝ).mp hV
  have hMV : (V * diagonal d * Vᵀ) * V = V * diagonal d := by
    rw [Matrix.mul_assoc V (diagonal d) Vᵀ, Matrix.mul_assoc V (diagonal d * Vᵀ) V,
      Matrix.mul_assoc (diagonal d) Vᵀ V, hVtV, Matrix.mul_one]
  calc
    cfc f (V * diagonal d * Vᵀ)
        = (cfc f (V * diagonal d * Vᵀ)) * (V * Vᵀ) := by rw [hVVt, Matrix.mul_one]
    _ = (cfc f (V * diagonal d * Vᵀ) * V) * Vᵀ := by rw [← Matrix.mul_assoc]
    _ = (V * cfc f (diagonal d)) * Vᵀ := by rw [hM.cfc_mul_eq_mul_cfc hD hMV f]
    _ = V * diagonal (fun i ↦ f (d i)) * Vᵀ := by rw [cfc_diagonal_real]

/-- Spectral magnitude clamping of a real matrix `B` to `[ω, Ω]`, defined via continuous
functional calculus as `cfc (absClamp ω Ω) B`. -/
noncomputable def spectralAbsClamp (ω Ω : ℝ) (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  cfc (absClamp ω Ω) B

/-- Truncated inverse of a real matrix `B` with spectral magnitudes clamped to `[ω, Ω]`, defined
via continuous functional calculus as `cfc (fun x ↦ (absClamp ω Ω x)⁻¹) B`. -/
noncomputable def spectralAbsClampInv (ω Ω : ℝ) (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  cfc (fun x ↦ (absClamp ω Ω x)⁻¹) B

/-- Definitional unfolding of `Matrix.spectralAbsClamp`. -/
theorem spectralAbsClamp_def (ω Ω : ℝ) (B : Matrix ι ι ℝ) :
    spectralAbsClamp ω Ω B = cfc (absClamp ω Ω) B := rfl

/-- Definitional unfolding of `Matrix.spectralAbsClampInv`. -/
theorem spectralAbsClampInv_def (ω Ω : ℝ) (B : Matrix ι ι ℝ) :
    spectralAbsClampInv ω Ω B = cfc (fun x ↦ (absClamp ω Ω x)⁻¹) B := rfl

@[simp, grind =]
theorem spectralAbsClamp_diagonal (ω Ω : ℝ) (d : ι → ℝ) :
    spectralAbsClamp ω Ω (diagonal d) = diagonal (fun i ↦ absClamp ω Ω (d i)) := by
  rw [spectralAbsClamp_def, cfc_diagonal_real]

@[simp, grind =]
theorem spectralAbsClampInv_diagonal (ω Ω : ℝ) (d : ι → ℝ) :
    spectralAbsClampInv ω Ω (diagonal d) = diagonal (fun i ↦ (absClamp ω Ω (d i))⁻¹) := by
  rw [spectralAbsClampInv_def, cfc_diagonal_real]

@[simp, grind =]
theorem spectralAbsClamp_neg (ω Ω : ℝ) (B : Matrix ι ι ℝ) :
    spectralAbsClamp ω Ω (-B) = spectralAbsClamp ω Ω B := by
  by_cases hB : B.IsHermitian
  · rw [spectralAbsClamp_def, spectralAbsClamp_def,
      ← cfc_comp_neg (absClamp ω Ω) B (B.finite_real_spectrum.image _ |>.continuousOn _)
        hB.isSelfAdjoint]
    exact cfc_congr fun x _ ↦ absClamp_neg ω Ω x
  · have hneg : ¬ (-B).IsHermitian := fun h ↦ hB (by simpa using h.neg)
    have hB' : ¬ IsSelfAdjoint B := by rwa [← isHermitian_iff_isSelfAdjoint]
    have hneg' : ¬ IsSelfAdjoint (-B) := by rwa [← isHermitian_iff_isSelfAdjoint]
    rw [spectralAbsClamp_def, spectralAbsClamp_def, cfc_apply_of_not_predicate (-B) hneg',
      cfc_apply_of_not_predicate B hB']

@[simp, grind =]
theorem spectralAbsClampInv_neg (ω Ω : ℝ) (B : Matrix ι ι ℝ) :
    spectralAbsClampInv ω Ω (-B) = spectralAbsClampInv ω Ω B := by
  by_cases hB : B.IsHermitian
  · rw [spectralAbsClampInv_def, spectralAbsClampInv_def,
      ← cfc_comp_neg (fun x ↦ (absClamp ω Ω x)⁻¹) B
        (B.finite_real_spectrum.image _ |>.continuousOn _) hB.isSelfAdjoint]
    exact cfc_congr fun x _ ↦ by simp only [absClamp_neg]
  · have hneg : ¬ (-B).IsHermitian := fun h ↦ hB (by simpa using h.neg)
    have hB' : ¬ IsSelfAdjoint B := by rwa [← isHermitian_iff_isSelfAdjoint]
    have hneg' : ¬ IsSelfAdjoint (-B) := by rwa [← isHermitian_iff_isSelfAdjoint]
    rw [spectralAbsClampInv_def, spectralAbsClampInv_def, cfc_apply_of_not_predicate (-B) hneg',
      cfc_apply_of_not_predicate B hB']

/-- Eigenvector-unitary representation of `Matrix.spectralAbsClamp` for a Hermitian matrix. -/
theorem spectralAbsClamp_eq_eigenvectorUnitary (ω Ω : ℝ) {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) :
    spectralAbsClamp ω Ω B =
      (hB.eigenvectorUnitary : Matrix ι ι ℝ) *
        diagonal (fun i ↦ absClamp ω Ω (hB.eigenvalues i)) *
        (hB.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  rw [spectralAbsClamp_def, hB.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- Eigenvector-unitary representation of `Matrix.spectralAbsClampInv` for a Hermitian matrix. -/
theorem spectralAbsClampInv_eq_eigenvectorUnitary (ω Ω : ℝ) {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) :
    spectralAbsClampInv ω Ω B =
      (hB.eigenvectorUnitary : Matrix ι ι ℝ) *
        diagonal (fun i ↦ (absClamp ω Ω (hB.eigenvalues i))⁻¹) *
        (hB.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  rw [spectralAbsClampInv_def, hB.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- Spectral clamping of any real orthogonal eigendecomposition `B = V * diagonal d * Vᵀ`. -/
theorem spectralAbsClamp_eq_of_eigendecomp (ω Ω : ℝ) {B V : Matrix ι ι ℝ}
    (hV : V ∈ Matrix.unitaryGroup ι ℝ) (d : ι → ℝ) (hBd : B = V * diagonal d * Vᵀ) :
    spectralAbsClamp ω Ω B = V * diagonal (fun i ↦ absClamp ω Ω (d i)) * Vᵀ := by
  rw [spectralAbsClamp_def, hBd, cfc_conj_orthogonal_diagonal hV d (absClamp ω Ω)]

/-- Truncated inverse of any real orthogonal eigendecomposition `B = V * diagonal d * Vᵀ`. -/
theorem spectralAbsClampInv_eq_of_eigendecomp (ω Ω : ℝ) {B V : Matrix ι ι ℝ}
    (hV : V ∈ Matrix.unitaryGroup ι ℝ) (d : ι → ℝ) (hBd : B = V * diagonal d * Vᵀ) :
    spectralAbsClampInv ω Ω B = V * diagonal (fun i ↦ (absClamp ω Ω (d i))⁻¹) * Vᵀ := by
  rw [spectralAbsClampInv_def, hBd,
    cfc_conj_orthogonal_diagonal hV d (fun x ↦ (absClamp ω Ω x)⁻¹)]

/-- `Matrix.spectralAbsClamp ω Ω B` is Hermitian for every `B`. -/
theorem isHermitian_spectralAbsClamp (ω Ω : ℝ) (B : Matrix ι ι ℝ) :
    (spectralAbsClamp ω Ω B).IsHermitian := by
  rw [spectralAbsClamp_def]
  exact IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc

/-- `Matrix.spectralAbsClampInv ω Ω B` is Hermitian for every `B`. -/
theorem isHermitian_spectralAbsClampInv (ω Ω : ℝ) (B : Matrix ι ι ℝ) :
    (spectralAbsClampInv ω Ω B).IsHermitian := by
  rw [spectralAbsClampInv_def]
  exact IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc

/-- Right inverse identity `spectralAbsClamp ω Ω B * spectralAbsClampInv ω Ω B = 1`. -/
theorem spectralAbsClamp_mul_spectralAbsClampInv {ω Ω : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω)
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    spectralAbsClamp ω Ω B * spectralAbsClampInv ω Ω B = 1 := by
  rw [spectralAbsClamp_def, spectralAbsClampInv_def,
    ← cfc_mul (absClamp ω Ω) (fun x ↦ (absClamp ω Ω x)⁻¹) B
      (B.finite_real_spectrum.continuousOn _) (B.finite_real_spectrum.continuousOn _),
    cfc_congr (g := fun _ ↦ (1 : ℝ)) fun x _ ↦
      mul_inv_cancel₀ (absClamp_ne_zero hω hωΩ),
    cfc_const_one ℝ B hB.isSelfAdjoint]

/-- Left inverse identity `spectralAbsClampInv ω Ω B * spectralAbsClamp ω Ω B = 1`. -/
theorem spectralAbsClampInv_mul_spectralAbsClamp {ω Ω : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω)
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    spectralAbsClampInv ω Ω B * spectralAbsClamp ω Ω B = 1 := by
  rw [spectralAbsClamp_def, spectralAbsClampInv_def,
    ← cfc_mul (fun x ↦ (absClamp ω Ω x)⁻¹) (absClamp ω Ω) B
      (B.finite_real_spectrum.continuousOn _) (B.finite_real_spectrum.continuousOn _),
    cfc_congr (g := fun _ ↦ (1 : ℝ)) fun x _ ↦
      inv_mul_cancel₀ (absClamp_ne_zero hω hωΩ),
    cfc_const_one ℝ B hB.isSelfAdjoint]

/-- Matrix inverse duality: `spectralAbsClampInv ω Ω B = (spectralAbsClamp ω Ω B)⁻¹`. -/
theorem spectralAbsClampInv_eq_inv {ω Ω : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω)
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    spectralAbsClampInv ω Ω B = (spectralAbsClamp ω Ω B)⁻¹ :=
  (Matrix.inv_eq_left_inv (spectralAbsClampInv_mul_spectralAbsClamp hω hωΩ hB)).symm

/-- Matrix inverse duality: `(spectralAbsClampInv ω Ω B)⁻¹ = spectralAbsClamp ω Ω B`. -/
theorem inv_spectralAbsClampInv {ω Ω : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω)
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    (spectralAbsClampInv ω Ω B)⁻¹ = spectralAbsClamp ω Ω B :=
  Matrix.inv_eq_left_inv (spectralAbsClamp_mul_spectralAbsClampInv hω hωΩ hB)

section LoewnerBounds

open scoped MatrixOrder

/-- Lower Loewner bound `ω • 1 ≤ spectralAbsClamp ω Ω B` for `ω ≤ Ω` and Hermitian `B`. -/
theorem smul_one_le_spectralAbsClamp {ω Ω : ℝ} (hωΩ : ω ≤ Ω)
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    ω • (1 : Matrix ι ι ℝ) ≤ spectralAbsClamp ω Ω B := by
  rw [spectralAbsClamp_def, ← Algebra.algebraMap_eq_smul_one]
  exact algebraMap_le_cfc (absClamp ω Ω) ω B (fun _ _ ↦ le_absClamp hωΩ)
    (B.finite_real_spectrum.continuousOn _) hB.isSelfAdjoint

/-- Upper Loewner bound `spectralAbsClamp ω Ω B ≤ Ω • 1` for Hermitian `B`. -/
theorem spectralAbsClamp_le_smul_one (ω Ω : ℝ) {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    spectralAbsClamp ω Ω B ≤ Ω • (1 : Matrix ι ι ℝ) := by
  rw [spectralAbsClamp_def, ← Algebra.algebraMap_eq_smul_one]
  exact cfc_le_algebraMap (absClamp ω Ω) Ω B (fun _ _ ↦ absClamp_le ω Ω _)
    (B.finite_real_spectrum.continuousOn _) hB.isSelfAdjoint

/-- Lower Loewner bound `Ω⁻¹ • 1 ≤ spectralAbsClampInv ω Ω B` for `0 < ω ≤ Ω` and Hermitian `B`. -/
theorem inv_smul_one_le_spectralAbsClampInv {ω Ω : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω)
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    Ω⁻¹ • (1 : Matrix ι ι ℝ) ≤ spectralAbsClampInv ω Ω B := by
  rw [spectralAbsClampInv_def, ← Algebra.algebraMap_eq_smul_one]
  exact algebraMap_le_cfc (fun x ↦ (absClamp ω Ω x)⁻¹) Ω⁻¹ B
    (fun _ _ ↦ inv_anti₀ (absClamp_pos hω hωΩ) (absClamp_le ω Ω _))
    (B.finite_real_spectrum.continuousOn _) hB.isSelfAdjoint

/-- Upper Loewner bound `spectralAbsClampInv ω Ω B ≤ ω⁻¹ • 1` for `0 < ω ≤ Ω` and Hermitian `B`. -/
theorem spectralAbsClampInv_le_inv_smul_one {ω Ω : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω)
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    spectralAbsClampInv ω Ω B ≤ ω⁻¹ • (1 : Matrix ι ι ℝ) := by
  rw [spectralAbsClampInv_def, ← Algebra.algebraMap_eq_smul_one]
  exact cfc_le_algebraMap (fun x ↦ (absClamp ω Ω x)⁻¹) ω⁻¹ B
    (fun _ _ ↦ inv_anti₀ hω (le_absClamp hωΩ))
    (B.finite_real_spectrum.continuousOn _) hB.isSelfAdjoint

/-- Positive definiteness of `Matrix.spectralAbsClamp` for `0 < ω ≤ Ω` and Hermitian `B`. -/
theorem posDef_spectralAbsClamp {ω Ω : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω)
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    (spectralAbsClamp ω Ω B).PosDef := by
  have hlow := smul_one_le_spectralAbsClamp hωΩ hB
  simpa only [add_sub_cancel] using
    (Matrix.PosDef.one.smul hω).add_posSemidef (Matrix.le_iff.mp hlow)

/-- Positive definiteness of `Matrix.spectralAbsClampInv` for `0 < ω ≤ Ω` and Hermitian `B`. -/
theorem posDef_spectralAbsClampInv {ω Ω : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω)
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    (spectralAbsClampInv ω Ω B).PosDef := by
  have hlow := inv_smul_one_le_spectralAbsClampInv hω hωΩ hB
  have hpos : 0 < Ω⁻¹ := inv_pos.mpr (hω.trans_le hωΩ)
  simpa only [add_sub_cancel] using
    (Matrix.PosDef.one.smul hpos).add_posSemidef (Matrix.le_iff.mp hlow)

end LoewnerBounds

section L2OpBounds

open scoped Matrix.Norms.L2Operator

/-- Euclidean operator-norm upper bound `‖spectralAbsClamp ω Ω B‖ ≤ Ω` whenever `0 ≤ Ω`. -/
theorem l2_opNorm_spectralAbsClamp_le {ω Ω : ℝ} (hΩ : 0 ≤ Ω) (B : Matrix ι ι ℝ) :
    ‖spectralAbsClamp ω Ω B‖ ≤ Ω := by
  rw [spectralAbsClamp_def]
  refine norm_cfc_le hΩ fun x _ ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (absClamp_nonneg hΩ)]
  exact absClamp_le ω Ω x

/-- Euclidean operator-norm upper bound `‖spectralAbsClampInv ω Ω B‖ ≤ ω⁻¹` for `0 < ω ≤ Ω`. -/
theorem l2_opNorm_spectralAbsClampInv_le {ω Ω : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω)
    (B : Matrix ι ι ℝ) :
    ‖spectralAbsClampInv ω Ω B‖ ≤ ω⁻¹ := by
  rw [spectralAbsClampInv_def]
  refine norm_cfc_le (inv_nonneg.mpr hω.le) fun x _ ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (absClamp_nonneg (hω.le.trans hωΩ)))]
  exact inv_anti₀ hω (le_absClamp hωΩ)

end L2OpBounds

section FrobeniusNonexpansive

open scoped MatrixOrder Matrix.Norms.Frobenius

/-- **Frobenius non-expansiveness of spectral magnitude clamping**: for `0 ≤ ω`, Hermitian `B`,
and any `H` in the Loewner box `ω • 1 ≤ H ≤ Ω • 1` (note `H.IsHermitian`, and `ω ≤ Ω` when
`Nonempty ι`, follow from `ω • 1 ≤ H ≤ Ω • 1`), clamping eigenvalues to `[ω, Ω]` cannot increase
the Frobenius distance to `H`: `‖spectralAbsClamp ω Ω B - H‖ ≤ ‖B - H‖`. -/
theorem frobenius_norm_spectralAbsClamp_sub_le {ω Ω : ℝ} (hω : 0 ≤ ω) {B H : Matrix ι ι ℝ}
    (hB : B.IsHermitian) (hωH : ω • (1 : Matrix ι ι ℝ) ≤ H)
    (hHΩ : H ≤ Ω • (1 : Matrix ι ι ℝ)) :
    ‖spectralAbsClamp ω Ω B - H‖ ≤ ‖B - H‖ := by
  let U : Matrix ι ι ℝ := (hB.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU : U ∈ Matrix.unitaryGroup ι ℝ := hB.eigenvectorUnitary.2
  have hUU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' ι ℝ).mp hU
  let Htilde : Matrix ι ι ℝ := Uᵀ * H * U
  have hdiag_low : ∀ i : ι, ω ≤ Htilde i i := fun i ↦ by
    have hpsd : (Uᵀ * (H - ω • 1) * U).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (Matrix.le_iff.mp hωH).conjTranspose_mul_mul_same U
    have heq : Uᵀ * (H - ω • (1 : Matrix ι ι ℝ)) * U = Htilde - ω • 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    rw [heq] at hpsd
    have hi : 0 ≤ (Htilde - ω • (1 : Matrix ι ι ℝ)) i i := hpsd.diag_nonneg
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at hi
    linarith
  have hdiag_high : ∀ i : ι, Htilde i i ≤ Ω := fun i ↦ by
    have hpsd : (Uᵀ * (Ω • 1 - H) * U).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (Matrix.le_iff.mp hHΩ).conjTranspose_mul_mul_same U
    have heq : Uᵀ * (Ω • (1 : Matrix ι ι ℝ) - H) * U = Ω • 1 - Htilde := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    rw [heq] at hpsd
    have hi : 0 ≤ (Ω • (1 : Matrix ι ι ℝ) - Htilde) i i := hpsd.diag_nonneg
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at hi
    linarith
  have hB_diag : Uᵀ * B * U = diagonal hB.eigenvalues := by
    conv_lhs => rw [hB.spectral_theorem, Unitary.conjStarAlgAut_apply]
    change Uᵀ * (U * diagonal (RCLike.ofReal ∘ hB.eigenvalues) * Uᵀ) * U = diagonal hB.eigenvalues
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUU, Matrix.one_mul, Matrix.mul_assoc, hUU,
      Matrix.mul_one]
    rfl
  have hC_diag :
      Uᵀ * spectralAbsClamp ω Ω B * U = diagonal (fun i ↦ absClamp ω Ω (hB.eigenvalues i)) := by
    rw [spectralAbsClamp_eq_eigenvectorUnitary ω Ω hB]
    change Uᵀ * (U * diagonal (fun i ↦ absClamp ω Ω (hB.eigenvalues i)) * Uᵀ) * U = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUU, Matrix.one_mul, Matrix.mul_assoc, hUU,
      Matrix.mul_one]
  have hnorm_lhs :
      ‖spectralAbsClamp ω Ω B - H‖ =
        ‖diagonal (fun i ↦ absClamp ω Ω (hB.eigenvalues i)) - Htilde‖ := by
    rw [← frobenius_norm_transpose_mul_mul hU (spectralAbsClamp ω Ω B - H), Matrix.mul_sub,
      Matrix.sub_mul, hC_diag]
  have hnorm_rhs : ‖B - H‖ = ‖diagonal hB.eigenvalues - Htilde‖ := by
    rw [← frobenius_norm_transpose_mul_mul hU (B - H), Matrix.mul_sub, Matrix.sub_mul, hB_diag]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hnorm_lhs, hnorm_rhs, frobenius_norm_sq_eq_sum_sq_real, frobenius_norm_sq_eq_sum_sq_real]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
    exact sq_le_sq.mpr (abs_absClamp_sub_le hω (hdiag_low i) (hdiag_high i))
  · simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, le_rfl]

end FrobeniusNonexpansive

end SpectralAbsClamp

/-! ### 4. Subspace Truncated Inverse Operator -/

section SubspaceTruncatedInv

section SubspaceDef

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Subspace truncated inverse preconditioner
`V * spectralAbsClampInv ω Ω S * Vᵀ + ρ • (1 - V * Vᵀ)` combining the clamped inverse on a
subspace spanned by orthonormal columns `V` with scalar damping `ρ` on the orthogonal complement. -/
noncomputable def subspaceTruncatedInv (V : Matrix ι κ ℝ) (S : Matrix κ κ ℝ) (ω Ω ρ : ℝ) :
    Matrix ι ι ℝ :=
  V * spectralAbsClampInv ω Ω S * Vᵀ + ρ • (1 - V * Vᵀ)

/-- Definitional unfolding of `Matrix.subspaceTruncatedInv`. -/
theorem subspaceTruncatedInv_def (V : Matrix ι κ ℝ) (S : Matrix κ κ ℝ) (ω Ω ρ : ℝ) :
    subspaceTruncatedInv V S ω Ω ρ =
      V * spectralAbsClampInv ω Ω S * Vᵀ + ρ • (1 - V * Vᵀ) := rfl

/-- `Matrix.subspaceTruncatedInv V S ω Ω ρ` is Hermitian for any `V`, `S`, `ω`, `Ω`, `ρ`. -/
theorem isHermitian_subspaceTruncatedInv (V : Matrix ι κ ℝ) (S : Matrix κ κ ℝ) (ω Ω ρ : ℝ) :
    (subspaceTruncatedInv V S ω Ω ρ).IsHermitian := by
  rw [subspaceTruncatedInv_def]
  have h1 : (V * spectralAbsClampInv ω Ω S * Vᵀ).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_mul_mul_conjTranspose V (isHermitian_spectralAbsClampInv ω Ω S)
  have h2 : (ρ • (1 - V * Vᵀ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_sub,
      transpose_one, transpose_mul, transpose_transpose]
  exact h1.add h2

end SubspaceDef

section SubspacePosSemidef

/-- Real congruence `V * M * Vᵀ` preserves positive semidefiniteness. -/
theorem posSemidef_mul_mul_transpose_of_posSemidef {ι κ : Type*} [Fintype κ]
    (V : Matrix ι κ ℝ) {M : Matrix κ κ ℝ} (hM : M.PosSemidef) :
    (V * M * Vᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hM.mul_mul_conjTranspose_same V

end SubspacePosSemidef

section SubspaceLoewnerBounds

open scoped MatrixOrder

private lemma smul_one_eq_mul_transpose_add_one_sub {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {V : Matrix ι κ ℝ} (c : ℝ) :
    c • (1 : Matrix ι ι ℝ) = V * (c • (1 : Matrix κ κ ℝ)) * Vᵀ + c • (1 - V * Vᵀ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_sub, add_sub_cancel]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Sharp lower Loewner bound `(min Ω⁻¹ ρ) • 1 ≤ subspaceTruncatedInv V S ω Ω ρ`. -/
theorem min_inv_smul_one_le_subspaceTruncatedInv {V : Matrix ι κ ℝ} (hV : Vᵀ * V = 1)
    {S : Matrix κ κ ℝ} (hS : S.IsHermitian) {ω Ω : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω) (ρ : ℝ) :
    min Ω⁻¹ ρ • (1 : Matrix ι ι ℝ) ≤ subspaceTruncatedInv V S ω Ω ρ := by
  let c : ℝ := min Ω⁻¹ ρ
  have hcΩ : c ≤ Ω⁻¹ := min_le_left _ _
  have hcρ : c ≤ ρ := min_le_right _ _
  have hS_low : c • (1 : Matrix κ κ ℝ) ≤ spectralAbsClampInv ω Ω S := by
    have hdiff : ((Ω⁻¹ - c) • (1 : Matrix κ κ ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sub_nonneg.mpr hcΩ)
    have hc_le : c • (1 : Matrix κ κ ℝ) ≤ Ω⁻¹ • (1 : Matrix κ κ ℝ) := by
      rw [Matrix.le_iff, ← sub_smul]
      exact hdiff
    exact hc_le.trans (inv_smul_one_le_spectralAbsClampInv hω hωΩ hS)
  have h1 : (V * (spectralAbsClampInv ω Ω S - c • 1) * Vᵀ).PosSemidef :=
    posSemidef_mul_mul_transpose_of_posSemidef V (Matrix.le_iff.mp hS_low)
  have h2 : ((ρ - c) • (1 - V * Vᵀ)).PosSemidef :=
    (PaperLib.Matrix.posSemidef_one_sub_mul_transpose hV).smul (sub_nonneg.mpr hcρ)
  have hdiff_eq :
      subspaceTruncatedInv V S ω Ω ρ - c • (1 : Matrix ι ι ℝ) =
        V * (spectralAbsClampInv ω Ω S - c • 1) * Vᵀ + (ρ - c) • (1 - V * Vᵀ) := by
    rw [subspaceTruncatedInv_def, smul_one_eq_mul_transpose_add_one_sub (V := V) c,
      Matrix.mul_sub, Matrix.sub_mul, sub_smul]
    abel
  rw [Matrix.le_iff, hdiff_eq]
  exact h1.add h2

/-- Sharp upper Loewner bound `subspaceTruncatedInv V S ω Ω ρ ≤ (max ω⁻¹ ρ) • 1`. -/
theorem subspaceTruncatedInv_le_max_inv_smul_one {V : Matrix ι κ ℝ} (hV : Vᵀ * V = 1)
    {S : Matrix κ κ ℝ} (hS : S.IsHermitian) {ω Ω : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω) (ρ : ℝ) :
    subspaceTruncatedInv V S ω Ω ρ ≤ max ω⁻¹ ρ • (1 : Matrix ι ι ℝ) := by
  let c : ℝ := max ω⁻¹ ρ
  have hωc : ω⁻¹ ≤ c := le_max_left _ _
  have hρc : ρ ≤ c := le_max_right _ _
  have hS_high : spectralAbsClampInv ω Ω S ≤ c • (1 : Matrix κ κ ℝ) := by
    have hdiff : ((c - ω⁻¹) • (1 : Matrix κ κ ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sub_nonneg.mpr hωc)
    have hle_c : ω⁻¹ • (1 : Matrix κ κ ℝ) ≤ c • (1 : Matrix κ κ ℝ) := by
      rw [Matrix.le_iff, ← sub_smul]
      exact hdiff
    exact (spectralAbsClampInv_le_inv_smul_one hω hωΩ hS).trans hle_c
  have h1 : (V * (c • 1 - spectralAbsClampInv ω Ω S) * Vᵀ).PosSemidef :=
    posSemidef_mul_mul_transpose_of_posSemidef V (Matrix.le_iff.mp hS_high)
  have h2 : ((c - ρ) • (1 - V * Vᵀ)).PosSemidef :=
    (PaperLib.Matrix.posSemidef_one_sub_mul_transpose hV).smul (sub_nonneg.mpr hρc)
  have hdiff_eq :
      c • (1 : Matrix ι ι ℝ) - subspaceTruncatedInv V S ω Ω ρ =
        V * (c • 1 - spectralAbsClampInv ω Ω S) * Vᵀ + (c - ρ) • (1 - V * Vᵀ) := by
    rw [subspaceTruncatedInv_def, smul_one_eq_mul_transpose_add_one_sub (V := V) c,
      Matrix.mul_sub, Matrix.sub_mul, sub_smul]
    abel
  rw [Matrix.le_iff, hdiff_eq]
  exact h1.add h2

/-- Lower Loewner bound `Ω⁻¹ • 1 ≤ subspaceTruncatedInv V S ω Ω ρ` when `Ω⁻¹ ≤ ρ`. -/
theorem inv_smul_one_le_subspaceTruncatedInv {V : Matrix ι κ ℝ} (hV : Vᵀ * V = 1)
    {S : Matrix κ κ ℝ} (hS : S.IsHermitian) {ω Ω ρ : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω)
    (hρ : Ω⁻¹ ≤ ρ) :
    Ω⁻¹ • (1 : Matrix ι ι ℝ) ≤ subspaceTruncatedInv V S ω Ω ρ := by
  simpa only [min_eq_left hρ] using
    min_inv_smul_one_le_subspaceTruncatedInv hV hS hω hωΩ ρ

/-- Upper Loewner bound `subspaceTruncatedInv V S ω Ω ρ ≤ ω⁻¹ • 1` when `ρ ≤ ω⁻¹`. -/
theorem subspaceTruncatedInv_le_inv_smul_one {V : Matrix ι κ ℝ} (hV : Vᵀ * V = 1)
    {S : Matrix κ κ ℝ} (hS : S.IsHermitian) {ω Ω ρ : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω)
    (hρ : ρ ≤ ω⁻¹) :
    subspaceTruncatedInv V S ω Ω ρ ≤ ω⁻¹ • (1 : Matrix ι ι ℝ) := by
  simpa only [max_eq_left hρ] using
    subspaceTruncatedInv_le_max_inv_smul_one hV hS hω hωΩ ρ

/-- Upper Loewner bound `subspaceTruncatedInv V S ω Ω ρ ≤ (2 / ω) • 1` when `ρ ≤ ω⁻¹`. -/
theorem subspaceTruncatedInv_le_two_div_smul_one {V : Matrix ι κ ℝ} (hV : Vᵀ * V = 1)
    {S : Matrix κ κ ℝ} (hS : S.IsHermitian) {ω Ω ρ : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω)
    (hρ : ρ ≤ ω⁻¹) :
    subspaceTruncatedInv V S ω Ω ρ ≤ (2 / ω) • (1 : Matrix ι ι ℝ) := by
  have hgap : ((2 / ω - ω⁻¹) • (1 : Matrix ι ι ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.one.smul ?_
    rw [div_eq_mul_inv, show 2 * ω⁻¹ - ω⁻¹ = ω⁻¹ by ring]
    exact inv_nonneg.mpr hω.le
  have hle : ω⁻¹ • (1 : Matrix ι ι ℝ) ≤ (2 / ω) • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.le_iff, ← sub_smul]
    exact hgap
  exact (subspaceTruncatedInv_le_inv_smul_one hV hS hω hωΩ hρ).trans hle

/-- Positive definiteness of `Matrix.subspaceTruncatedInv` for `0 < ω ≤ Ω` and `0 < ρ`. -/
theorem posDef_subspaceTruncatedInv {V : Matrix ι κ ℝ} (hV : Vᵀ * V = 1)
    {S : Matrix κ κ ℝ} (hS : S.IsHermitian) {ω Ω ρ : ℝ} (hω : 0 < ω) (hωΩ : ω ≤ Ω)
    (hρ : 0 < ρ) :
    (subspaceTruncatedInv V S ω Ω ρ).PosDef := by
  have hmin : 0 < min Ω⁻¹ ρ := lt_min (inv_pos.mpr (hω.trans_le hωΩ)) hρ
  have hlow := min_inv_smul_one_le_subspaceTruncatedInv hV hS hω hωΩ ρ
  simpa only [add_sub_cancel] using
    (Matrix.PosDef.one.smul hmin).add_posSemidef (Matrix.le_iff.mp hlow)

/-- Orthogonal subspace action decomposition of `Matrix.subspaceTruncatedInv`:
`(subspaceTruncatedInv V S ω Ω ρ) *ᵥ g =
  (V * spectralAbsClampInv ω Ω S * Vᵀ) *ᵥ ((V * Vᵀ) *ᵥ g) + ρ • ((1 - V * Vᵀ) *ᵥ g)`. -/
theorem subspaceTruncatedInv_mulVec_decomp {V : Matrix ι κ ℝ} (hV : Vᵀ * V = 1)
    (S : Matrix κ κ ℝ) (ω Ω ρ : ℝ) (g : ι → ℝ) :
    subspaceTruncatedInv V S ω Ω ρ *ᵥ g =
      (V * spectralAbsClampInv ω Ω S * Vᵀ) *ᵥ ((V * Vᵀ) *ᵥ g) +
        ρ • ((1 - V * Vᵀ) *ᵥ g) := by
  have hproj : (V * spectralAbsClampInv ω Ω S * Vᵀ) * (V * Vᵀ) =
      V * spectralAbsClampInv ω Ω S * Vᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V Vᵀ, hV, Matrix.one_mul]
  calc
    subspaceTruncatedInv V S ω Ω ρ *ᵥ g
        = (V * spectralAbsClampInv ω Ω S * Vᵀ) *ᵥ g + ρ • ((1 - V * Vᵀ) *ᵥ g) := by
          rw [subspaceTruncatedInv_def, add_mulVec, smul_mulVec]
    _ = ((V * spectralAbsClampInv ω Ω S * Vᵀ) * (V * Vᵀ)) *ᵥ g + ρ • ((1 - V * Vᵀ) *ᵥ g) := by
          rw [hproj]
    _ = (V * spectralAbsClampInv ω Ω S * Vᵀ) *ᵥ ((V * Vᵀ) *ᵥ g) + ρ • ((1 - V * Vᵀ) *ᵥ g) := by
          rw [mulVec_mulVec]

end SubspaceLoewnerBounds

end SubspaceTruncatedInv

/-! ### 5. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open scoped MatrixOrder Matrix.Norms.Frobenius

private lemma isHermitian_diagonal_fin_two (d : Fin 2 → ℝ) :
    (diagonal d).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]

private lemma smul_one_le_diagonal_fin_two {c : ℝ} {d : Fin 2 → ℝ} (hc : ∀ i, c ≤ d i) :
    c • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ diagonal d := by
  have heq : diagonal d - c • (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal (fun i ↦ d i - c) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [Matrix.le_iff, heq, posSemidef_diagonal_iff]
  exact fun i ↦ sub_nonneg.mpr (hc i)

private lemma diagonal_le_smul_one_fin_two {c : ℝ} {d : Fin 2 → ℝ} (hc : ∀ i, d i ≤ c) :
    diagonal d ≤ c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have heq : c • (1 : Matrix (Fin 2) (Fin 2) ℝ) - diagonal d = diagonal (fun i ↦ c - d i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [Matrix.le_iff, heq, posSemidef_diagonal_iff]
  exact fun i ↦ sub_nonneg.mpr (hc i)

/-- Concrete `Fin 2` positive witness exercising both lower and upper spectral magnitude clamps
on the indefinite matrix `B = diag(-1/2, 5)` with `ω = 1`, `Ω = 4`, and `H = diag(2, 3)`. -/
theorem spectralAbsClamp_fin_two_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(-1 / 2 : ℝ), 5]
    let H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 3]
    B.IsHermitian ∧ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ H ∧
      H ≤ (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      spectralAbsClamp 1 4 B = diagonal ![(1 : ℝ), 4] ∧
      spectralAbsClampInv 1 4 B = diagonal ![(1 : ℝ), 4⁻¹] ∧
      ‖spectralAbsClamp 1 4 B - H‖ ≤ ‖B - H‖ := by
  intro B H
  have hB : B.IsHermitian := isHermitian_diagonal_fin_two _
  have hωH : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ H :=
    smul_one_le_diagonal_fin_two fun i ↦ by fin_cases i <;> norm_num
  have hHΩ : H ≤ (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    diagonal_le_smul_one_fin_two fun i ↦ by fin_cases i <;> norm_num
  have hclamp : spectralAbsClamp 1 4 B = diagonal ![(1 : ℝ), 4] := by
    rw [show B = diagonal ![(-1 / 2 : ℝ), 5] from rfl, spectralAbsClamp_diagonal]
    congr 1; funext i; fin_cases i <;> norm_num [absClamp_def]
  have hclampInv : spectralAbsClampInv 1 4 B = diagonal ![(1 : ℝ), 4⁻¹] := by
    rw [show B = diagonal ![(-1 / 2 : ℝ), 5] from rfl, spectralAbsClampInv_diagonal]
    congr 1; funext i; fin_cases i <;> norm_num [absClamp_def]
  exact ⟨hB, hωH, hHΩ, hclamp, hclampInv,
    frobenius_norm_spectralAbsClamp_sub_le zero_le_one hB hωH hHΩ⟩

/-- Concrete `Fin 2` positive witness on `B = diag(-3, 5)` with `ω = 1`, `Ω = 4`, and
`H = diag(2, 3)`, showing interior sign-flipping `-3 ↦ 3` together with upper clamping `5 ↦ 4`
and Frobenius contraction `‖spectralAbsClamp 1 4 B - H‖ ≤ ‖B - H‖`. -/
theorem spectralAbsClamp_indefinite_fin_two_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(-3 : ℝ), 5]
    let H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 3]
    B.IsHermitian ∧ spectralAbsClamp 1 4 B = diagonal ![(3 : ℝ), 4] ∧
      spectralAbsClampInv 1 4 B = diagonal ![(3⁻¹ : ℝ), 4⁻¹] ∧
      ‖spectralAbsClamp 1 4 B - H‖ ≤ ‖B - H‖ := by
  intro B H
  have hB : B.IsHermitian := isHermitian_diagonal_fin_two _
  have hωH : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ H :=
    smul_one_le_diagonal_fin_two fun i ↦ by fin_cases i <;> norm_num
  have hHΩ : H ≤ (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    diagonal_le_smul_one_fin_two fun i ↦ by fin_cases i <;> norm_num
  have hclamp : spectralAbsClamp 1 4 B = diagonal ![(3 : ℝ), 4] := by
    rw [show B = diagonal ![(-3 : ℝ), 5] from rfl, spectralAbsClamp_diagonal]
    congr 1; funext i; fin_cases i <;> norm_num [absClamp_def]
  have hclampInv : spectralAbsClampInv 1 4 B = diagonal ![(3⁻¹ : ℝ), 4⁻¹] := by
    rw [show B = diagonal ![(-3 : ℝ), 5] from rfl, spectralAbsClampInv_diagonal]
    congr 1; funext i; fin_cases i <;> norm_num [absClamp_def]
  exact ⟨hB, hclamp, hclampInv,
    frobenius_norm_spectralAbsClamp_sub_le zero_le_one hB hωH hHΩ⟩

/-- Concrete `Fin 2` subspace truncated inverse witness with 1D orthonormal basis `V = [1; 0]`,
`S = diag(-1/2)`, `ω = 1`, `Ω = 4`, and `ρ = 1 / 2`, yielding `diag(1, 1 / 2)`, positive
definiteness, and the sharp Loewner bounds `(1 / 4) • 1 ≤ T ≤ 1 • 1`. -/
theorem subspaceTruncatedInv_fin_two_witness :
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let S : Matrix (Fin 1) (Fin 1) ℝ := diagonal ![(-1 / 2 : ℝ)]
    Vᵀ * V = 1 ∧
      subspaceTruncatedInv V S 1 4 (1 / 2) = diagonal ![(1 : ℝ), 1 / 2] ∧
      (subspaceTruncatedInv V S 1 4 (1 / 2)).PosDef ∧
      (4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ subspaceTruncatedInv V S 1 4 (1 / 2) ∧
      subspaceTruncatedInv V S 1 4 (1 / 2) ≤ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro V S
  have hV : Vᵀ * V = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [V, Matrix.mul_apply]
  have hS : S.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have hT : subspaceTruncatedInv V S 1 4 (1 / 2) = diagonal ![(1 : ℝ), 1 / 2] := by
    have hSinv : spectralAbsClampInv 1 4 S = diagonal ![(1 : ℝ)] := by
      rw [show S = diagonal ![(-1 / 2 : ℝ)] from rfl, spectralAbsClampInv_diagonal]
      congr 1; funext i; fin_cases i; norm_num [absClamp_def]
    rw [subspaceTruncatedInv_def, hSinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply]
  have hpd : (subspaceTruncatedInv V S 1 4 (1 / 2)).PosDef :=
    posDef_subspaceTruncatedInv hV hS zero_lt_one (by norm_num) (by norm_num)
  have hlow : (4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ subspaceTruncatedInv V S 1 4 (1 / 2) :=
    inv_smul_one_le_subspaceTruncatedInv hV hS zero_lt_one (by norm_num) (by norm_num)
  have hhigh : subspaceTruncatedInv V S 1 4 (1 / 2) ≤ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa only [inv_one] using
      subspaceTruncatedInv_le_inv_smul_one hV hS zero_lt_one (by norm_num) (by norm_num)
  exact ⟨hV, hT, hpd, hlow, hhigh⟩

/-- Sharpness counterexample on `Fin 2` showing `ω • 1 ≤ H` cannot be omitted from
`Matrix.frobenius_norm_spectralAbsClamp_sub_le`: taking `B = 0`, `H = 0`, `ω = 1`, `Ω = 2`
satisfies `H ≤ Ω • 1`, yet `‖spectralAbsClamp 1 2 B - H‖ = √2 > 0 = ‖B - H‖`. -/
theorem spectralAbsClamp_frobenius_sharpness_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 0
    let H : Matrix (Fin 2) (Fin 2) ℝ := 0
    B.IsHermitian ∧ H.IsHermitian ∧ H ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ‖spectralAbsClamp 1 2 B - H‖ = Real.sqrt 2 ∧
      ‖B - H‖ = 0 ∧
      ‖B - H‖ < ‖spectralAbsClamp 1 2 B - H‖ ∧
      ¬ (‖spectralAbsClamp 1 2 B - H‖ ≤ ‖B - H‖) := by
  intro B H
  have hHΩ : H ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.le_iff, sub_zero]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  have hclamp : spectralAbsClamp 1 2 B = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show B = diagonal (fun _ : Fin 2 ↦ (0 : ℝ)) from diagonal_zero.symm,
      spectralAbsClamp_diagonal, ← diagonal_one]
    congr 1; funext i; norm_num [absClamp_def]
  have hnorm : ‖spectralAbsClamp 1 2 B - H‖ = Real.sqrt 2 := by
    rw [hclamp, sub_zero]
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_sum_sq_real, Real.sq_sqrt (by norm_num)]
    simp only [Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true]
    norm_num
  have hzero : ‖B - H‖ = 0 := by simp [B, H]
  have hlt : ‖B - H‖ < ‖spectralAbsClamp 1 2 B - H‖ := by
    rw [hzero, hnorm]
    exact Real.sqrt_pos.mpr (by norm_num)
  exact ⟨isHermitian_zero, isHermitian_zero, hHΩ, hnorm, hzero, hlt, not_le_of_gt hlt⟩

end Witnesses

end Matrix
