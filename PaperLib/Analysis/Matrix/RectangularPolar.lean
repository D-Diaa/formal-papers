/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.BhatiaDavis
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Analysis.Matrix.SqrtLipschitz
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar

import TauCeti.Analysis.InnerProductSpace.Sylvester
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Polar

/-!
# Rectangular Polar Decomposition and Sylvester Square-Root Perturbation

For finite real matrices, this module develops:

1. **Rayleigh-infimum smallest eigenvalue, Loewner bridges, and Sylvester square-root bounds**:
   `Matrix.minRayleighQuotient` (matching `Matrix.IsHermitian.minEigenvalue`), Loewner order
   transfer along `Matrix.toEuclideanCLM` (`Matrix.toEuclideanCLM_le_toEuclideanCLM_iff`),
   Sylvester coercivity `(a + b) * ‖A - B‖ ≤ ‖A * A - B * B‖`, and operator-norm / Frobenius-norm
   `CFC.sqrt` perturbation bounds allowing one singular endpoint (`0 ≤ a`, `0 ≤ b`, `0 < a + b`).
2. **Rectangular polar decomposition (`Matrix.rectPolar`)**:
   unconditional factorization `M = rectPolar M * CFC.sqrt (Mᵀ * M)` with `‖rectPolar M‖ ≤ 1`,
   `(Mᵀ * rectPolar M).trace = nuclearNorm M`, `(rectPolar M)ᵀ * rectPolar M = 1` when
   `Fintype.card k ≤ Fintype.card d`, `rectPolar M * (rectPolar M)ᵀ = 1` when
   `Fintype.card d ≤ Fintype.card k`, explicit inverse formula when `(Mᵀ * M).PosDef`,
   uniqueness, left/right orthogonal equivariance, coincidence with `Units.polarUnitary`, and
   explicit `Fin 3 × Fin 2` and `Fin 2` witnesses.

## Main declarations

* `Matrix.minRayleighQuotient`, `Matrix.minRayleighQuotient_eq_isHermitian_minEigenvalue`,
  `Matrix.IsHermitian.le_minEigenvalue_of_smul_one_le`,
  `Matrix.toEuclideanCLM_le_toEuclideanCLM_iff`,
  `Matrix.l2_opNorm_sub_le_div_add_minEigenvalue`,
  `Matrix.PosSemidef.l2_opNorm_cfcSqrt_sub_le_of_bounds`,
  `Matrix.PosSemidef.frobenius_norm_cfcSqrt_sub_le_of_bounds`.
* `Matrix.rectPolar`, `Matrix.rectPolar_mul_cfcSqrt`,
  `Matrix.transpose_rectPolar_mul_self_of_card_le`,
  `Matrix.rectPolar_mul_transpose_self_of_card_le`,
  `Matrix.l2_opNorm_rectPolar_le_one`, `Matrix.trace_transpose_mul_rectPolar`,
  `Matrix.card_le_of_posDef_transpose_mul_self`, `Matrix.rectPolar_eq_mul_cfcSqrt_inv`,
  `Matrix.eq_rectPolar_and_eq_cfcSqrt_of_mul_eq`, `Matrix.rectPolar_eq_polarUnitary`.
* `Matrix.rectPolar_finThreeTwo_witness`, `Matrix.sylvester_minEigenvalue_sharp_witness_finTwo`.
-/

public section

noncomputable section

open scoped InnerProductSpace MatrixOrder

namespace Matrix

section CommonHelpers

private lemma isHermitian_transpose_mul_self {m n : Type*} [Fintype m] (M : Matrix m n ℝ) :
    (Mᵀ * M).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self M

private lemma dotProduct_self_pos {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  have hx' : WithLp.toLp 2 x ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  simpa only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, dotProduct] using sq_pos_of_pos (norm_pos_iff.mpr hx')

private lemma posDef_transpose_mul_self_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) : (Mᵀ * M).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_transpose_mul_self M, fun x hx ↦ ?_⟩
  have hMx : M *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    have h1 : (M⁻¹ * M) *ᵥ x = 0 := by rw [← mulVec_mulVec, h0, mulVec_zero]
    simpa [nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)] using h1
  simpa only [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] using
    dotProduct_self_pos hMx

private lemma spectral_orth_diag {k : Type*} [Fintype k] [DecidableEq k] {A : Matrix k k ℝ}
    (hA : A.IsHermitian) :
    ∃ (U : Matrix k k ℝ) (d : k → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * diagonal d * Uᵀ ∧
      (∀ {a : ℝ}, a • (1 : Matrix k k ℝ) ≤ A → ∀ i, a ≤ d i) ∧
      (A.PosDef → ∀ i, 0 < d i) := by
  let U : Matrix k k ℝ := hA.eigenvectorUnitary
  let d : k → ℝ := hA.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  refine ⟨U, d, hUtU, mul_eq_one_comm.mp hUtU, ?_, fun ha i ↦ ?_, fun hpd i ↦ hpd.eigenvalues_pos i⟩
  · simpa only [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.mul_assoc] using hA.spectral_theorem
  · exact (hA.smul_one_le_iff_le_spectrum _).mp ha (d i)
      (by rw [hA.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩)

private lemma orth_conj_sq_diag {k : Type*} [Fintype k] [DecidableEq k] {U : Matrix k k ℝ}
    (hU : Uᵀ * U = 1) (d : k → ℝ) :
    (U * diagonal d * Uᵀ) * (U * diagonal d * Uᵀ) = U * diagonal (fun i ↦ d i ^ 2) * Uᵀ := by
  calc U * diagonal d * Uᵀ * (U * diagonal d * Uᵀ)
      = U * (diagonal d * (Uᵀ * U) * diagonal d) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i ↦ d i ^ 2) * Uᵀ := by
        rw [hU, Matrix.mul_one, diagonal_mul_diagonal]
        congr 3; funext i; exact (sq _).symm

end CommonHelpers

/-! ### 1. Rayleigh-Infimum Eigenvalue, Loewner Bridges, and Sylvester Square-Root Bounds -/

section MinRayleighAndSylvester

section MinRayleigh

open scoped Matrix.Norms.L2Operator

private lemma sphere_euclideanSpace_nonempty {k : Type*} [Fintype k] [Nonempty k] :
    (Metric.sphere (0 : EuclideanSpace ℝ k) 1).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty k›
  exact ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp⟩

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The infimum of `⟪v, A.toEuclideanLin v⟫_ℝ` over unit vectors `‖v‖ = 1`. -/
def minRayleighQuotient (A : Matrix k k ℝ) : ℝ :=
  sInf ((fun v : EuclideanSpace ℝ k ↦ ⟪v, A.toEuclideanLin v⟫_ℝ) '' Metric.sphere 0 1)

/-- Definitional expansion of `Matrix.minRayleighQuotient`. -/
theorem minRayleighQuotient_def (A : Matrix k k ℝ) :
    A.minRayleighQuotient =
      sInf ((fun v : EuclideanSpace ℝ k ↦ ⟪v, A.toEuclideanLin v⟫_ℝ) '' Metric.sphere 0 1) := by
  rfl

private lemma bddBelow_rayleighSphere (A : Matrix k k ℝ) :
    BddBelow ((fun v : EuclideanSpace ℝ k ↦ ⟪v, A.toEuclideanLin v⟫_ℝ) '' Metric.sphere 0 1) := by
  refine ⟨-‖A‖, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  have h1 : |⟪v, A.toEuclideanLin v⟫_ℝ| ≤ ‖A‖ := by
    calc |⟪v, A.toEuclideanLin v⟫_ℝ| = ‖⟪v, A.toEuclideanLin v⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖v‖ * ‖A.toEuclideanLin v‖ := norm_inner_le_norm _ _
      _ = ‖toEuclideanCLM (𝕜 := ℝ) A v‖ := by rw [hv1, one_mul, toEuclideanCLM_apply]
      _ ≤ ‖A‖ * ‖v‖ := by
          simpa only [← l2_opNorm_toEuclideanCLM] using (toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v
      _ = ‖A‖ := by rw [hv1, mul_one]
  exact (abs_le.mp h1).1

/-- For any unit vector `v` (`‖v‖ = 1`), `A.minRayleighQuotient ≤ ⟪v, A.toEuclideanLin v⟫_ℝ`. -/
theorem minRayleighQuotient_le_inner (A : Matrix k k ℝ) {v : EuclideanSpace ℝ k}
    (hv : ‖v‖ = 1) : A.minRayleighQuotient ≤ ⟪v, A.toEuclideanLin v⟫_ℝ :=
  csInf_le (bddBelow_rayleighSphere A) ⟨v, mem_sphere_zero_iff_norm.mpr hv, rfl⟩

/-- Quadratic-form lower bound: `A.minRayleighQuotient * ‖x‖ ^ 2 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ`. -/
theorem minRayleighQuotient_mul_norm_sq_le_inner (A : Matrix k k ℝ)
    (x : EuclideanSpace ℝ k) : A.minRayleighQuotient * ‖x‖ ^ 2 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hpos.ne']
    have hle := minRayleighQuotient_le_inner A hu
    rw [show ⟪‖x‖⁻¹ • x, A.toEuclideanLin (‖x‖⁻¹ • x)⟫_ℝ =
        ‖x‖⁻¹ * (‖x‖⁻¹ * ⟪x, A.toEuclideanLin x⟫_ℝ) by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]] at hle
    calc A.minRayleighQuotient * ‖x‖ ^ 2
        ≤ ‖x‖⁻¹ * (‖x‖⁻¹ * ⟪x, A.toEuclideanLin x⟫_ℝ) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)
      _ = ⟪x, A.toEuclideanLin x⟫_ℝ := by field_simp

/-- For a real symmetric matrix, `Matrix.minRayleighQuotient = IsHermitian.minEigenvalue`. -/
theorem minRayleighQuotient_eq_isHermitian_minEigenvalue [Nonempty k] {A : Matrix k k ℝ}
    (hA : A.IsHermitian) : A.minRayleighQuotient = hA.minEigenvalue := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
    let v := hA.eigenvectorBasis i
    have hv : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
    have heig : A.toEuclideanLin v = hA.eigenvalues i • v := by
      apply WithLp.ofLp_injective 2; simpa [v] using hA.mulVec_eigenvectorBasis i
    have hinner : ⟪v, A.toEuclideanLin v⟫_ℝ = hA.minEigenvalue := by
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one, hi]
    exact hinner ▸ minRayleighQuotient_le_inner A hv
  · refine le_csInf (sphere_euclideanSpace_nonempty.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    simpa [mem_sphere_zero_iff_norm.mp hv] using hA.minEigenvalue_mul_norm_sq_le_re_inner v

/-- Loewner lower bound: `A.minRayleighQuotient • 1 ≤ A`. -/
theorem IsHermitian.minRayleighQuotient_smul_one_le [Nonempty k] {A : Matrix k k ℝ}
    (hA : A.IsHermitian) : A.minRayleighQuotient • (1 : Matrix k k ℝ) ≤ A := by
  rw [minRayleighQuotient_eq_isHermitian_minEigenvalue hA]
  exact hA.minEigenvalue_smul_one_le

/-- Scalar Loewner lower bound implies lower bound on `IsHermitian.minEigenvalue`. -/
theorem IsHermitian.le_minEigenvalue_of_smul_one_le [Nonempty k] {A : Matrix k k ℝ}
    (hA : A.IsHermitian) {a : ℝ} (ha : a • (1 : Matrix k k ℝ) ≤ A) :
    a ≤ hA.minEigenvalue := by
  obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  rw [← hi]
  exact (hA.smul_one_le_iff_le_spectrum a).mp ha (hA.eigenvalues i)
    (by rw [hA.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩)

/-- For a positive-semidefinite real matrix, `0 ≤ A.minRayleighQuotient`. -/
theorem PosSemidef.minRayleighQuotient_nonneg [Nonempty k] {A : Matrix k k ℝ}
    (hA : A.PosSemidef) : 0 ≤ A.minRayleighQuotient := by
  rw [minRayleighQuotient_eq_isHermitian_minEigenvalue hA.isHermitian]
  exact hA.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hA

/-- For a positive-definite real matrix, `0 < A.minRayleighQuotient`. -/
theorem PosDef.minRayleighQuotient_pos [Nonempty k] {A : Matrix k k ℝ} (hA : A.PosDef) :
    0 < A.minRayleighQuotient := by
  rw [minRayleighQuotient_eq_isHermitian_minEigenvalue hA.isHermitian]
  exact hA.minEigenvalue_pos

end MinRayleigh

section LoewnerBridge

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- `Matrix.toEuclideanCLM` preserves nonnegativity from matrices (`PosSemidef`) to operators. -/
private theorem toEuclideanCLM_nonneg_iff {A : Matrix k k ℝ} :
    (0 : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ k) ≤ toEuclideanCLM (𝕜 := ℝ) A ↔ 0 ≤ A := by
  rw [Matrix.nonneg_iff_posSemidef, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_def', Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hsa, hpos⟩
    refine ⟨?_, fun x ↦ ?_⟩
    · exact (toEuclideanCLM (𝕜 := ℝ)).injective <| by
        simpa [ContinuousLinearMap.star_eq_adjoint, adjoint_toEuclideanCLM] using hsa.star_eq
    · have hvx := hpos (WithLp.toLp 2 x)
      simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real] at hvx
      rw [real_inner_comm, inner_toEuclideanCLM] at hvx
      simpa only [star_trivial] using hvx
  · rintro ⟨hherm, hpos⟩
    refine ⟨?_, fun vx ↦ ?_⟩
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_toEuclideanCLM, hherm.eq]
    · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
      rw [real_inner_comm, inner_toEuclideanCLM]
      simpa only [star_trivial] using hpos vx.ofLp

/-- `Matrix.toEuclideanCLM` is an order embedding for the Loewner partial orders. -/
theorem toEuclideanCLM_le_toEuclideanCLM_iff {A B : Matrix k k ℝ} :
    toEuclideanCLM (𝕜 := ℝ) A ≤ toEuclideanCLM (𝕜 := ℝ) B ↔ A ≤ B := by
  rw [← sub_nonneg, ← map_sub, toEuclideanCLM_nonneg_iff, sub_nonneg]

private lemma smul_one_le_toEuclideanCLM_iff {A : Matrix k k ℝ} {a : ℝ} :
    a • (1 : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ k) ≤ toEuclideanCLM (𝕜 := ℝ) A ↔
      a • (1 : Matrix k k ℝ) ≤ A := by
  rw [← map_one (toEuclideanCLM (𝕜 := ℝ)), ← map_smul, toEuclideanCLM_le_toEuclideanCLM_iff]

end LoewnerBridge

section SylvesterOpNormBounds

open scoped Matrix.Norms.L2Operator

variable {k : Type*} [Fintype k] [DecidableEq k]

private lemma toEuclideanCLM_sq_sub_sq (A B : Matrix k k ℝ) :
    toEuclideanCLM (𝕜 := ℝ) A ∘L (toEuclideanCLM (𝕜 := ℝ) A - toEuclideanCLM (𝕜 := ℝ) B) +
        (toEuclideanCLM (𝕜 := ℝ) A - toEuclideanCLM (𝕜 := ℝ) B) ∘L toEuclideanCLM (𝕜 := ℝ) B =
      toEuclideanCLM (𝕜 := ℝ) (A * A - B * B) := by
  simp only [← ContinuousLinearMap.mul_def, ← map_sub, ← map_mul, ← map_add]
  congr 1; noncomm_ring

private lemma re_inner_toEuclideanCLM_ge_of_smul_one_le {A : Matrix k k ℝ} {a : ℝ}
    (hA : A.IsHermitian) (ha : a • (1 : Matrix k k ℝ) ≤ A) (x : EuclideanSpace ℝ k) :
    a * ‖x‖ ^ 2 ≤ RCLike.re ⟪toEuclideanCLM (𝕜 := ℝ) A x, x⟫_ℝ := by
  have hAdj : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℝ) A) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_toEuclideanCLM, hA.eq]
  exact (ContinuousLinearMap.lowerFormBoundOn_iff _ ⊤ _).mp
    ((ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn hAdj).mp
      (smul_one_le_toEuclideanCLM_iff.mpr ha)) x Submodule.mem_top

/-- **Multiplicative Sylvester perturbation inequality** in the `ℓ²` operator norm. -/
theorem IsHermitian.mul_l2_opNorm_sub_le_l2_opNorm_sq_sub_sq {A B : Matrix k k ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {a b : ℝ}
    (ha : a • (1 : Matrix k k ℝ) ≤ A) (hb : b • (1 : Matrix k k ℝ) ≤ B) :
    (a + b) * ‖A - B‖ ≤ ‖A * A - B * B‖ := by
  have hsylv := ContinuousLinearMap.add_mul_norm_le_norm_comp_add_comp
    (re_inner_toEuclideanCLM_ge_of_smul_one_le hA ha)
    (re_inner_toEuclideanCLM_ge_of_smul_one_le hB hb)
    (toEuclideanCLM (𝕜 := ℝ) A - toEuclideanCLM (𝕜 := ℝ) B)
  rwa [toEuclideanCLM_sq_sub_sq, ← map_sub, l2_opNorm_toEuclideanCLM,
    l2_opNorm_toEuclideanCLM] at hsylv

/-- **Divisive Sylvester perturbation inequality** in the `ℓ²` operator norm. -/
theorem IsHermitian.l2_opNorm_sub_le_div_add_of_bounds {A B : Matrix k k ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {a b : ℝ}
    (ha : a • (1 : Matrix k k ℝ) ≤ A) (hb : b • (1 : Matrix k k ℝ) ≤ B) (hab : 0 < a + b) :
    ‖A - B‖ ≤ ‖A * A - B * B‖ / (a + b) := by
  rw [le_div_iff₀ hab, mul_comm]
  exact hA.mul_l2_opNorm_sub_le_l2_opNorm_sq_sub_sq hB ha hb

/-- **Sylvester perturbation bound via `IsHermitian.minEigenvalue`**. -/
theorem l2_opNorm_sub_le_div_add_minEigenvalue [Nonempty k] {A B : Matrix k k ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hab : 0 < hA.isHermitian.minEigenvalue + hB.isHermitian.minEigenvalue) :
    ‖A - B‖ ≤ ‖A * A - B * B‖ / (hA.isHermitian.minEigenvalue + hB.isHermitian.minEigenvalue) :=
  hA.isHermitian.l2_opNorm_sub_le_div_add_of_bounds hB.isHermitian
    hA.isHermitian.minEigenvalue_smul_one_le hB.isHermitian.minEigenvalue_smul_one_le hab

/-- **Sylvester perturbation bound via `Matrix.minRayleighQuotient`**. -/
theorem l2_opNorm_sub_le_div_add_minRayleighQuotient [Nonempty k] {A B : Matrix k k ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hab : 0 < A.minRayleighQuotient + B.minRayleighQuotient) :
    ‖A - B‖ ≤ ‖A * A - B * B‖ / (A.minRayleighQuotient + B.minRayleighQuotient) := by
  rw [minRayleighQuotient_eq_isHermitian_minEigenvalue hA.isHermitian,
    minRayleighQuotient_eq_isHermitian_minEigenvalue hB.isHermitian] at hab ⊢
  exact l2_opNorm_sub_le_div_add_minEigenvalue hA hB hab

/-- `Matrix.toEuclideanCLM` commutes unconditionally with `CFC.sqrt` on real square matrices. -/
theorem toEuclideanCLM_cfcSqrt_eq (A : Matrix k k ℝ) :
    toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) = CFC.sqrt (toEuclideanCLM (𝕜 := ℝ) A) := by
  by_cases hA : 0 ≤ A
  · exact toEuclideanCLM_cfcSqrt (Matrix.nonneg_iff_posSemidef.mp hA)
  · have hAc : ¬ (0 : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ k) ≤ toEuclideanCLM (𝕜 := ℝ) A :=
      fun h ↦ hA (toEuclideanCLM_nonneg_iff.mp h)
    rw [CFC.sqrt_of_not_nonneg hA, map_zero, CFC.sqrt_of_not_nonneg hAc]

/-- Lower Loewner bound passes to `CFC.sqrt`: if `a • 1 ≤ A`, then `√a • 1 ≤ CFC.sqrt A`. -/
theorem smul_one_le_cfcSqrt {A : Matrix k k ℝ} {a : ℝ} (ha : a • (1 : Matrix k k ℝ) ≤ A) :
    Real.sqrt a • (1 : Matrix k k ℝ) ≤ CFC.sqrt A := by
  rw [← smul_one_le_toEuclideanCLM_iff, toEuclideanCLM_cfcSqrt_eq]
  exact ContinuousLinearMap.sqrt_smul_one_le_cfcSqrt (smul_one_le_toEuclideanCLM_iff.mpr ha)

/-- **Multiplicative `CFC.sqrt` Sylvester perturbation bound** in the `ℓ²` operator norm. -/
theorem PosSemidef.mul_l2_opNorm_cfcSqrt_sub_le {A B : Matrix k k ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {a b : ℝ}
    (ha : a • (1 : Matrix k k ℝ) ≤ A) (hb : b • (1 : Matrix k k ℝ) ≤ B) :
    (Real.sqrt a + Real.sqrt b) * ‖CFC.sqrt A - CFC.sqrt B‖ ≤ ‖A - B‖ := by
  have hSA := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hSB := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have h := hSA.isHermitian.mul_l2_opNorm_sub_le_l2_opNorm_sq_sub_sq hSB.isHermitian
    (smul_one_le_cfcSqrt ha) (smul_one_le_cfcSqrt hb)
  rwa [CFC.sqrt_mul_sqrt_self A hA.nonneg, CFC.sqrt_mul_sqrt_self B hB.nonneg] at h

private lemma sqrt_add_sqrt_pos {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : 0 < a + b) :
    0 < Real.sqrt a + Real.sqrt b := by
  have hsq : 0 < (Real.sqrt a + Real.sqrt b) ^ 2 := by
    nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- **Divisive `CFC.sqrt` Sylvester perturbation bound** (`0 ≤ a, b` and `0 < a + b`). -/
theorem PosSemidef.l2_opNorm_cfcSqrt_sub_le_of_bounds {A B : Matrix k k ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {a b : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : 0 < a + b)
    (ha : a • (1 : Matrix k k ℝ) ≤ A) (hb : b • (1 : Matrix k k ℝ) ≤ B) :
    ‖CFC.sqrt A - CFC.sqrt B‖ ≤ ‖A - B‖ / (Real.sqrt a + Real.sqrt b) := by
  rw [le_div_iff₀ (sqrt_add_sqrt_pos ha0 hb0 hab), mul_comm]
  exact hA.mul_l2_opNorm_cfcSqrt_sub_le hB ha hb

/-- **Operator-norm `CFC.sqrt` Sylvester perturbation bound (strictly positive lower bounds)**. -/
theorem l2_opNorm_cfcSqrt_sub_le_of_pos_bounds {A B : Matrix k k ℝ} {a b : ℝ}
    (ha0 : 0 < a) (hb0 : 0 < b) (ha : a • (1 : Matrix k k ℝ) ≤ A)
    (hb : b • (1 : Matrix k k ℝ) ≤ B) :
    ‖CFC.sqrt A - CFC.sqrt B‖ ≤ ‖A - B‖ / (Real.sqrt a + Real.sqrt b) :=
  (Matrix.nonneg_iff_posSemidef.mp
    (((PosSemidef.one.smul ha0.le).nonneg).trans ha)).l2_opNorm_cfcSqrt_sub_le_of_bounds
    (Matrix.nonneg_iff_posSemidef.mp (((PosSemidef.one.smul hb0.le).nonneg).trans hb))
    ha0.le hb0.le (add_pos ha0 hb0) ha hb

/-- **Operator-norm `CFC.sqrt` Sylvester perturbation bound via `IsHermitian.minEigenvalue`**. -/
theorem PosSemidef.l2_opNorm_cfcSqrt_sub_le_div_add_sqrt_minEigenvalue [Nonempty k]
    {A B : Matrix k k ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hab : 0 < hA.isHermitian.minEigenvalue + hB.isHermitian.minEigenvalue) :
    ‖CFC.sqrt A - CFC.sqrt B‖ ≤
      ‖A - B‖ / (Real.sqrt hA.isHermitian.minEigenvalue +
        Real.sqrt hB.isHermitian.minEigenvalue) :=
  hA.l2_opNorm_cfcSqrt_sub_le_of_bounds hB
    (hA.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hA)
    (hB.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hB)
    hab hA.isHermitian.minEigenvalue_smul_one_le hB.isHermitian.minEigenvalue_smul_one_le

end SylvesterOpNormBounds

section SylvesterFrobeniusBounds

open scoped Matrix.Norms.Frobenius

/-- Left multiplication by a matrix with orthonormal columns preserves squared Frobenius norm. -/
theorem frobenius_norm_sq_orthogonal_mul {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {U : Matrix m r ℝ} (hU : Uᵀ * U = 1) (A : Matrix r n ℝ) :
    ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, frobenius_norm_sq_eq_trace_transpose_mul_self,
    transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U A, hU, Matrix.one_mul]

/-- Right multiplication by a square orthogonal matrix preserves squared Frobenius norm. -/
theorem frobenius_norm_sq_mul_orthogonal {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {V : Matrix n n ℝ} (hV : Vᵀ * V = 1) :
    ‖A * V‖ ^ 2 = ‖A‖ ^ 2 := by
  have hVt := mul_eq_one_comm.mp hV
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, frobenius_norm_sq_eq_trace_transpose_mul_self,
    transpose_mul]
  calc (Vᵀ * Aᵀ * (A * V)).trace = (Vᵀ * ((Aᵀ * A) * V)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Aᵀ * A) * V * Vᵀ).trace := by rw [trace_mul_comm, Matrix.mul_assoc]
    _ = (Aᵀ * A).trace := by rw [Matrix.mul_assoc (Aᵀ * A) V Vᵀ, hVt, Matrix.mul_one]

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- **Multiplicative Sylvester perturbation inequality** in the Frobenius norm. -/
theorem IsHermitian.mul_frobenius_norm_sub_le_sq_sub_sq {A B : Matrix k k ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {a b : ℝ} (hab0 : 0 ≤ a + b)
    (ha : a • (1 : Matrix k k ℝ) ≤ A) (hb : b • (1 : Matrix k k ℝ) ≤ B) :
    (a + b) * ‖A - B‖ ≤ ‖A * A - B * B‖ := by
  obtain ⟨U, lam, hUtU, hUUt, hA_spec, hlam_le, _⟩ := spectral_orth_diag hA
  obtain ⟨V, mu, hVtV, _, hB_spec, hmu_le, _⟩ := spectral_orth_diag hB
  have hAA := hA_spec ▸ orth_conj_sq_diag hUtU lam
  have hBB := hB_spec ▸ orth_conj_sq_diag hVtV mu
  have hUtt : (Uᵀ)ᵀ * Uᵀ = 1 := by simpa only [transpose_transpose] using hUUt
  let D := Uᵀ * (A - B) * V
  let E := Uᵀ * (A * A - B * B) * V
  have hD_norm : ‖D‖ ^ 2 = ‖A - B‖ ^ 2 := by
    rw [frobenius_norm_sq_mul_orthogonal _ hVtV, frobenius_norm_sq_orthogonal_mul hUtt]
  have hE_norm : ‖E‖ ^ 2 = ‖A * A - B * B‖ ^ 2 := by
    rw [frobenius_norm_sq_mul_orthogonal _ hVtV, frobenius_norm_sq_orthogonal_mul hUtt]
  have hD_mat : D = diagonal lam * (Uᵀ * V) - (Uᵀ * V) * diagonal mu := by
    simp only [D, Matrix.mul_sub, Matrix.sub_mul, hA_spec, hB_spec, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul, hVtV, Matrix.mul_one]
  have hE_mat : E = diagonal (fun r ↦ lam r ^ 2) * (Uᵀ * V) -
      (Uᵀ * V) * diagonal (fun r ↦ mu r ^ 2) := by
    simp only [E, Matrix.mul_sub, Matrix.sub_mul, hAA, hBB, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul, hVtV, Matrix.mul_one]
  have hsq : ((a + b) * ‖A - B‖) ^ 2 ≤ ‖A * A - B * B‖ ^ 2 := by
    rw [mul_pow, ← hD_norm, ← hE_norm, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : D i j = (lam i - mu j) * (Uᵀ * V) i j := by
      rw [hD_mat, Matrix.sub_apply, diagonal_mul, mul_diagonal]; ring
    have h2 : E i j = (lam i ^ 2 - mu j ^ 2) * (Uᵀ * V) i j := by
      rw [hE_mat, Matrix.sub_apply, diagonal_mul, mul_diagonal]; ring
    rw [show E i j = (lam i + mu j) * D i j by rw [h2, h1]; ring, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hab0 (add_le_add (hlam_le ha i) (hmu_le hb j)) 2) (sq_nonneg _)
  exact (sq_le_sq₀ (mul_nonneg hab0 (norm_nonneg _)) (norm_nonneg _)).mp hsq

/-- **Divisive Frobenius `CFC.sqrt` Sylvester perturbation bound** (`0 ≤ a, b`, `0 < a + b`). -/
theorem PosSemidef.frobenius_norm_cfcSqrt_sub_le_of_bounds {A B : Matrix k k ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {a b : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : 0 < a + b)
    (ha : a • (1 : Matrix k k ℝ) ≤ A) (hb : b • (1 : Matrix k k ℝ) ≤ B) :
    ‖CFC.sqrt A - CFC.sqrt B‖ ≤ ‖A - B‖ / (Real.sqrt a + Real.sqrt b) := by
  have hSA := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hSB := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hden := sqrt_add_sqrt_pos ha0 hb0 hab
  have hmul := hSA.isHermitian.mul_frobenius_norm_sub_le_sq_sub_sq hSB.isHermitian hden.le
    (smul_one_le_cfcSqrt ha) (smul_one_le_cfcSqrt hb)
  rw [CFC.sqrt_mul_sqrt_self A hA.nonneg, CFC.sqrt_mul_sqrt_self B hB.nonneg] at hmul
  rw [le_div_iff₀ hden, mul_comm]; exact hmul

end SylvesterFrobeniusBounds

end MinRayleighAndSylvester

/-! ### 2. Rectangular Polar Decomposition and Uniqueness -/

section RectangularPolar

section FinCore

private def rectJ (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

private def rectPolarFin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (canonicalFullSVD M).U * rectJ m n * (canonicalFullSVD M).Vᵀ

private lemma rect_diag_mul_self {m n : ℕ} (w : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ i : Fin m, ∀ j : Fin n, A i j = if (i : ℕ) = (j : ℕ) then w j else 0) :
    Aᵀ * A = diagonal (fun j : Fin n ↦ if (j : ℕ) < m then w j ^ 2 else 0) := by
  ext a b; rw [Matrix.mul_apply, diagonal_apply]
  rcases eq_or_ne a b with rfl | hab
  · simp only [↓reduceIte, transpose_apply, hA]
    by_cases ha : (a : ℕ) < m
    · simp only [ha, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨a.1, ha⟩]
      · simp [sq]
      · intro i _ hi; simp [show (i : ℕ) ≠ a.1 from fun h ↦ hi (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [ha, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp [show (i : ℕ) ≠ a.1 from fun h ↦ ha (h ▸ i.2)]
  · simp only [hab, ↓reduceIte, transpose_apply, hA]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : (i : ℕ) = (a : ℕ)
    · have h2 : (a : ℕ) ≠ (b : ℕ) := fun h2 ↦ hab (Fin.ext h2)
      simp [h1, h2]
    · simp [h1]

private lemma rectJ_transpose_mul_self (m n : ℕ) :
    (rectJ m n)ᵀ * rectJ m n = diagonal fun j : Fin n ↦ if (j : ℕ) < m then 1 else 0 := by
  simpa [one_pow] using rect_diag_mul_self (fun _ ↦ 1) (rectJ m n) fun _ _ ↦ rfl

private lemma rectJ_mul_transpose_self (m n : ℕ) :
    rectJ m n * (rectJ m n)ᵀ = diagonal fun i : Fin m ↦ if (i : ℕ) < n then 1 else 0 := by
  have htr : (rectJ n m)ᵀ = rectJ m n := by ext i j; simp [rectJ, eq_comm]
  rw [← htr, transpose_transpose]; exact rectJ_transpose_mul_self n m

private lemma rectJ_mul_diagonal_eq_sigmaMatrix {m n : ℕ} (D : FullSVD m n) :
    rectJ m n * diagonal (fun j : Fin n ↦
      if h : (j : ℕ) < m then D.s ⟨j.1, Nat.lt_min.mpr ⟨h, j.2⟩⟩ else 0) = D.sigmaMatrix := by
  ext i j; rw [mul_diagonal, rectJ, Matrix.of_apply, FullSVD.sigmaMatrix_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · simp only [hij, ↓reduceDIte, ↓reduceIte, one_mul, show (j : ℕ) < m from hij ▸ i.2]
  · simp [hij]

private lemma sigmaMatrix_transpose_mul_self {m n : ℕ} (D : FullSVD m n) :
    D.sigmaMatrixᵀ * D.sigmaMatrix = diagonal (fun j : Fin n ↦
      (if h : (j : ℕ) < m then D.s ⟨j.1, Nat.lt_min.mpr ⟨h, j.2⟩⟩ else 0) ^ 2) := by
  have h := rect_diag_mul_self
    (fun j : Fin n ↦ if h : (j : ℕ) < m then D.s ⟨j.1, Nat.lt_min.mpr ⟨h, j.2⟩⟩ else 0)
    D.sigmaMatrix fun i j ↦ by
      rw [FullSVD.sigmaMatrix_apply]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · simp [hij, show (j : ℕ) < m from hij ▸ i.2]
      · simp [hij]
  rw [h]; congr 1; funext j; split_ifs with hj <;> simp

private lemma rectPolarFin_mul_cfcSqrt {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    rectPolarFin M * CFC.sqrt (Mᵀ * M) = M := by
  set D := canonicalFullSVD M
  have hD : D.IsFullSVD M := isFullSVD_canonicalFullSVD M
  have hU : D.Uᵀ * D.U = 1 := (mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1
  have hV : D.Vᵀ * D.V = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1
  let d : Fin n → ℝ := fun j ↦
    if h : (j : ℕ) < m then D.s ⟨j.1, Nat.lt_min.mpr ⟨h, j.2⟩⟩ else 0
  have hd_nn : ∀ j, 0 ≤ d j := fun j ↦ by
    dsimp only [d]
    split_ifs with h
    · exact hD.2.2.1 _
    · exact le_rfl
  have hS_nn : 0 ≤ D.V * diagonal d * D.Vᵀ := by
    rw [Matrix.nonneg_iff_posSemidef]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (PosSemidef.diagonal hd_nn).mul_mul_conjTranspose_same D.V
  have hM_eq : M = D.U * D.sigmaMatrix * D.Vᵀ := by rw [hD.2.2.2.2, FullSVD.eval_def]
  have hMtM : Mᵀ * M = D.V * diagonal (fun j ↦ d j ^ 2) * D.Vᵀ := by
    calc Mᵀ * M = (D.U * D.sigmaMatrix * D.Vᵀ)ᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) := by
          rw [← hM_eq]
      _ = D.V * (D.sigmaMatrixᵀ * (D.Uᵀ * D.U) * D.sigmaMatrix) * D.Vᵀ := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = D.V * diagonal (fun j ↦ d j ^ 2) * D.Vᵀ := by
          rw [hU, Matrix.mul_one, sigmaMatrix_transpose_mul_self D]
  calc rectPolarFin M * CFC.sqrt (Mᵀ * M)
      = (D.U * rectJ m n * D.Vᵀ) * (D.V * diagonal d * D.Vᵀ) := by
          rw [rectPolarFin, CFC.sqrt_unique (hMtM ▸ orth_conj_sq_diag hV d) hS_nn]
    _ = D.U * (rectJ m n * (D.Vᵀ * D.V) * diagonal d) * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = M := by
          rw [hV, Matrix.mul_one, rectJ_mul_diagonal_eq_sigmaMatrix D, ← hM_eq]

private lemma transpose_rectPolarFin_mul_self_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (rectPolarFin M)ᵀ * rectPolarFin M =
      (canonicalFullSVD M).V * (diagonal fun j : Fin n ↦ if (j : ℕ) < m then 1 else 0) *
        (canonicalFullSVD M).Vᵀ := by
  set D := canonicalFullSVD M
  have hU : D.Uᵀ * D.U = 1 :=
    (mem_orthogonalGroup_iff' (Fin m) ℝ).mp (isFullSVD_canonicalFullSVD M).1
  calc (rectPolarFin M)ᵀ * rectPolarFin M
      = D.V * ((rectJ m n)ᵀ * (D.Uᵀ * D.U) * rectJ m n) * D.Vᵀ := by
          simp only [rectPolarFin, D, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = D.V * (diagonal fun j : Fin n ↦ if (j : ℕ) < m then 1 else 0) * D.Vᵀ := by
          rw [hU, Matrix.mul_one, rectJ_transpose_mul_self]

private lemma rectPolarFin_mul_transpose_self_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    rectPolarFin M * (rectPolarFin M)ᵀ =
      (canonicalFullSVD M).U * (diagonal fun i : Fin m ↦ if (i : ℕ) < n then 1 else 0) *
        (canonicalFullSVD M).Uᵀ := by
  set D := canonicalFullSVD M
  have hV : D.Vᵀ * D.V = 1 :=
    (mem_orthogonalGroup_iff' (Fin n) ℝ).mp (isFullSVD_canonicalFullSVD M).2.1
  calc rectPolarFin M * (rectPolarFin M)ᵀ
      = D.U * (rectJ m n * (D.Vᵀ * D.V) * (rectJ m n)ᵀ) * D.Uᵀ := by
          simp only [rectPolarFin, D, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = D.U * (diagonal fun i : Fin m ↦ if (i : ℕ) < n then 1 else 0) * D.Uᵀ := by
          rw [hV, Matrix.mul_one, rectJ_mul_transpose_self]

private lemma one_sub_transpose_rectPolarFin_posSemidef {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (1 - (rectPolarFin M)ᵀ * rectPolarFin M).PosSemidef := by
  let D := canonicalFullSVD M
  have hV' := (mem_orthogonalGroup_iff (Fin n) ℝ).mp (isFullSVD_canonicalFullSVD M).2.1
  let d1 : Fin n → ℝ := fun j ↦ if (j : ℕ) < m then 1 else 0
  let d0 : Fin n → ℝ := fun j ↦ if (j : ℕ) < m then 0 else 1
  have hd0 : ∀ j, 0 ≤ d0 j := fun j ↦ by simp only [d0]; split_ifs <;> norm_num
  have hsub : 1 - (rectPolarFin M)ᵀ * rectPolarFin M = D.V * diagonal d0 * D.Vᵀ := by
    rw [transpose_rectPolarFin_mul_self_eq]
    calc (1 : Matrix _ _ ℝ) - D.V * diagonal d1 * D.Vᵀ
        = D.V * ((1 : Matrix _ _ ℝ) - diagonal d1) * D.Vᵀ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV']
      _ = D.V * diagonal d0 * D.Vᵀ := by
          congr 2; ext i j
          rcases eq_or_ne i j with rfl | hij
          · simp only [d1, d0, Matrix.sub_apply, Matrix.one_apply_eq, diagonal_apply_eq]
            split_ifs <;> norm_num
          · simp [d1, d0, hij, Matrix.one_apply_ne]
  rw [hsub]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (PosSemidef.diagonal hd0).mul_mul_conjTranspose_same D.V

private lemma trace_transpose_mul_rectPolarFin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (Mᵀ * rectPolarFin M).trace = nuclearNorm M := by
  set D := canonicalFullSVD M
  have hD : D.IsFullSVD M := isFullSVD_canonicalFullSVD M
  have hU : D.Uᵀ * D.U = 1 := (mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1
  have hV : D.Vᵀ * D.V = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1
  let d : Fin n → ℝ := fun j ↦
    if h : (j : ℕ) < m then D.s ⟨j.1, Nat.lt_min.mpr ⟨h, j.2⟩⟩ else 0
  have hdiag : D.sigmaMatrixᵀ * rectJ m n = diagonal d := by
    have htr : D.sigmaMatrixᵀ = diagonal d * (rectJ m n)ᵀ := by
      simpa only [d, transpose_mul, diagonal_transpose] using
        (congrArg transpose (rectJ_mul_diagonal_eq_sigmaMatrix D)).symm
    rw [htr, Matrix.mul_assoc, rectJ_transpose_mul_self, diagonal_mul_diagonal]
    congr 1; funext j; simp only [d]; split_ifs with h <;> simp
  have hsum : (diagonal d).trace = ∑ i : Fin (min m n), D.s i := by
    rw [trace_diagonal, ← Finset.sum_subset
      (s₁ := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m) (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun j hj ↦ ⟨j.1, Nat.lt_min.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨Fin.castLE (min_le_right m n) i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, lt_of_lt_of_le i.2 (min_le_left m n)⟩, Fin.ext rfl⟩)
        (fun j hj ↦ by simp [d, (Finset.mem_filter.mp hj).2])
    · intro j _ hj; simp [d, show ¬ (j : ℕ) < m by simpa using hj]
  have hM_eq : M = D.U * D.sigmaMatrix * D.Vᵀ := by rw [hD.2.2.2.2, FullSVD.eval_def]
  have htr : (Mᵀ * rectPolarFin M).trace = ∑ i : Fin (min m n), D.s i := by
    calc (Mᵀ * rectPolarFin M).trace
        = ((D.U * D.sigmaMatrix * D.Vᵀ)ᵀ * (D.U * rectJ m n * D.Vᵀ)).trace := by
            rw [rectPolarFin]; congr 2; rw [hM_eq]
      _ = (D.V * (D.sigmaMatrixᵀ * (D.Uᵀ * D.U) * rectJ m n) * D.Vᵀ).trace := by
            simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = ((D.Vᵀ * D.V) * (D.sigmaMatrixᵀ * rectJ m n)).trace := by
            rw [hU, Matrix.mul_one, trace_mul_cycle, Matrix.mul_assoc]
      _ = ∑ i, D.s i := by rw [hV, Matrix.one_mul, hdiag, hsum]
  rw [htr, hD.toOrderedThinSVD.1.nuclearNorm_eq]; rfl

end FinCore

section GeneralPolar

variable {d k : Type*} [Fintype d] [Fintype k]

/-- The **rectangular polar factor** `rectPolar M : Matrix d k ℝ` of an arbitrary finite real
matrix `M : Matrix d k ℝ`. -/
def rectPolar (M : Matrix d k ℝ) : Matrix d k ℝ :=
  let ed := Fintype.equivFin d
  let ek := Fintype.equivFin k
  let D := canonicalFullSVD (M.submatrix ed.symm ek.symm)
  let J : Matrix (Fin (Fintype.card d)) (Fin (Fintype.card k)) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  (D.U * J * D.Vᵀ).submatrix ed ek

/-- Definitional expansion of `Matrix.rectPolar`. -/
theorem rectPolar_def (M : Matrix d k ℝ) :
    rectPolar M =
      let ed := Fintype.equivFin d
      let ek := Fintype.equivFin k
      let D := canonicalFullSVD (M.submatrix ed.symm ek.symm)
      let J : Matrix (Fin (Fintype.card d)) (Fin (Fintype.card k)) ℝ :=
        Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
      (D.U * J * D.Vᵀ).submatrix ed ek := by
  rfl

private lemma rectPolar_eq_submatrix_fin (M : Matrix d k ℝ) :
    rectPolar M =
      (rectPolarFin (M.submatrix (Fintype.equivFin d).symm (Fintype.equivFin k).symm)).submatrix
        (Fintype.equivFin d) (Fintype.equivFin k) := rfl

private lemma submatrix_equiv_mul {a b c a' b' c' : Type*} [Fintype b] [Fintype b']
    (A : Matrix a b ℝ) (B : Matrix b c ℝ) (ea : a' ≃ a) (eb : b' ≃ b) (ec : c' ≃ c) :
    (A * B).submatrix ea ec = A.submatrix ea eb * B.submatrix eb ec := by
  ext i j; simp only [submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv eb _ (fun x ↦ A (ea i) x * B x (ec j)) fun _ ↦ rfl).symm

private lemma submatrix_transpose_mul_self {m n m' n' : Type*} [Fintype m] [Fintype m']
    (M : Matrix m n ℝ) (em : m' ≃ m) (en : n' ≃ n) :
    (M.submatrix em en)ᵀ * M.submatrix em en = (Mᵀ * M).submatrix en en :=
  (submatrix_equiv_mul Mᵀ M en em en).symm

private lemma submatrix_equiv_one {n n' : Type*} [DecidableEq n] [DecidableEq n'] (e : n' ≃ n) :
    (1 : Matrix n n ℝ).submatrix e e = (1 : Matrix n' n' ℝ) := by
  ext i j; simp [Matrix.one_apply, e.injective.eq_iff]

section ClassicalCFC

attribute [local instance] Classical.decEq

private lemma submatrix_equiv_cfcSqrt {n n' : Type*} [Fintype n] [Fintype n']
    (G : Matrix n n ℝ) (hG : G.PosSemidef) (e : n' ≃ n) :
    CFC.sqrt (G.submatrix e e) = (CFC.sqrt G).submatrix e e := by
  have hS := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  refine CFC.sqrt_unique ?_ (hS.submatrix e).nonneg
  rw [← submatrix_equiv_mul _ _ e e e, CFC.sqrt_mul_sqrt_self G hG.nonneg]

/-- **Polar factorization identity** (unconditional): `rectPolar M * CFC.sqrt (Mᵀ * M) = M`. -/
@[simp]
theorem rectPolar_mul_cfcSqrt (M : Matrix d k ℝ) :
    rectPolar M * CFC.sqrt (Mᵀ * M) = M := by
  let ed := Fintype.equivFin d
  let ek := Fintype.equivFin k
  let M' := M.submatrix ed.symm ek.symm
  have hM'eq : Mᵀ * M = (M'ᵀ * M').submatrix ek ek := by
    have h := submatrix_transpose_mul_self M ed.symm ek.symm
    change M'ᵀ * M' = (Mᵀ * M).submatrix ek.symm ek.symm at h
    ext i j
    have hij := congrFun (congrFun h (ek i)) (ek j)
    simp only [submatrix_apply, Equiv.symm_apply_apply] at hij
    exact hij.symm
  have hsqrt : CFC.sqrt (Mᵀ * M) = (CFC.sqrt (M'ᵀ * M')).submatrix ek ek := by
    rw [hM'eq]
    exact submatrix_equiv_cfcSqrt (M'ᵀ * M') (posSemidef_transpose_mul_self M') ek
  rw [rectPolar_eq_submatrix_fin, hsqrt, ← submatrix_equiv_mul _ _ ed ek ek,
    rectPolarFin_mul_cfcSqrt]
  ext i j; simp only [submatrix_apply, ed, ek, Equiv.symm_apply_apply]

end ClassicalCFC

/-- For tall or square matrices (`card k ≤ card d`), `(rectPolar M)ᵀ * rectPolar M = 1`. -/
theorem transpose_rectPolar_mul_self_of_card_le [DecidableEq k]
    (hkd : Fintype.card k ≤ Fintype.card d) (M : Matrix d k ℝ) :
    (rectPolar M)ᵀ * rectPolar M = 1 := by
  let ed := Fintype.equivFin d
  let ek := Fintype.equivFin k
  let M' := M.submatrix ed.symm ek.symm
  have hV : (canonicalFullSVD M').V * (canonicalFullSVD M').Vᵀ = 1 :=
    (mem_orthogonalGroup_iff (Fin (Fintype.card k)) ℝ).mp (isFullSVD_canonicalFullSVD M').2.1
  have hdiag : (diagonal fun j : Fin (Fintype.card k) ↦
      if (j : ℕ) < Fintype.card d then (1 : ℝ) else 0) = 1 := by
    rw [← diagonal_one]
    congr 1; funext j; simp [lt_of_lt_of_le j.2 hkd]
  rw [rectPolar_eq_submatrix_fin, submatrix_transpose_mul_self _ ed ek,
    transpose_rectPolarFin_mul_self_eq, hdiag, Matrix.mul_one, hV, submatrix_equiv_one ek]

/-- For wide or square matrices (`card d ≤ card k`), `rectPolar M * (rectPolar M)ᵀ = 1`. -/
theorem rectPolar_mul_transpose_self_of_card_le [DecidableEq d]
    (hdk : Fintype.card d ≤ Fintype.card k) (M : Matrix d k ℝ) :
    rectPolar M * (rectPolar M)ᵀ = 1 := by
  let ed := Fintype.equivFin d
  let ek := Fintype.equivFin k
  let M' := M.submatrix ed.symm ek.symm
  have hU := (mem_orthogonalGroup_iff (Fin (Fintype.card d)) ℝ).mp (isFullSVD_canonicalFullSVD M').1
  have hdiag : (diagonal fun i : Fin (Fintype.card d) ↦
      if (i : ℕ) < Fintype.card k then (1 : ℝ) else 0) = 1 := by
    rw [← diagonal_one]
    congr 1; funext i; simp [lt_of_lt_of_le i.2 hdk]
  rw [rectPolar_eq_submatrix_fin, transpose_submatrix, ← submatrix_equiv_mul _ _ ed ek ed,
    rectPolarFin_mul_transpose_self_eq, hdiag, Matrix.mul_one, hU, submatrix_equiv_one ed]

open scoped Matrix.Norms.L2Operator in
/-- Unconditionally in all dimensions and ranks, `‖rectPolar M‖ ≤ 1`. -/
theorem l2_opNorm_rectPolar_le_one [DecidableEq k] (M : Matrix d k ℝ) : ‖rectPolar M‖ ≤ 1 := by
  let ed := Fintype.equivFin d
  let ek := Fintype.equivFin k
  let M' := M.submatrix ed.symm ek.symm
  rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
    conjTranspose_eq_transpose_of_trivial, rectPolar_eq_submatrix_fin,
    submatrix_transpose_mul_self _ ed ek, ← submatrix_equiv_one ek]
  have hsub : (1 : Matrix (Fin (Fintype.card k)) _ ℝ).submatrix ek ek -
      ((rectPolarFin M')ᵀ * rectPolarFin M').submatrix ek ek =
      (1 - (rectPolarFin M')ᵀ * rectPolarFin M').submatrix ek ek := by
    ext i j; simp [Matrix.one_apply, ek.injective.eq_iff]
  rw [hsub, posSemidef_submatrix_equiv]
  exact one_sub_transpose_rectPolarFin_posSemidef M'

/-- Unconditional nuclear-norm trace attainment: `(Mᵀ * rectPolar M).trace = nuclearNorm M`. -/
theorem trace_transpose_mul_rectPolar [DecidableEq k] (M : Matrix d k ℝ) :
    (Mᵀ * rectPolar M).trace = nuclearNorm M := by
  let ed := Fintype.equivFin d
  let ek := Fintype.equivFin k
  let M' := M.submatrix ed.symm ek.symm
  have hM' : M = M'.submatrix ed ek := by ext i j; simp [M']
  have hM'_idem : (M'.submatrix ed ek).submatrix ed.symm ek.symm = M' := by ext i j; simp
  have htr_lhs : (Mᵀ * rectPolar M).trace = (M'ᵀ * rectPolarFin M').trace := by
    rw [rectPolar_eq_submatrix_fin]; conv_lhs => rw [hM']
    rw [hM'_idem, transpose_submatrix, ← submatrix_equiv_mul _ _ ek ed ek]
    simp only [trace, diag_apply, submatrix_apply]
    exact Fintype.sum_equiv ek _ (fun j ↦ (M'ᵀ * rectPolarFin M') j j) fun _ ↦ rfl
  have htr_nuc : nuclearNorm M = nuclearNorm M' := by
    rw [nuclearNorm_eq_trace_sqrt_transpose_mul_self, nuclearNorm_eq_trace_sqrt_transpose_mul_self]
    have hG : Mᵀ * M = (M'ᵀ * M').submatrix ek ek := by
      conv_lhs => rw [hM']
      exact submatrix_transpose_mul_self M' ed ek
    rw [hG, submatrix_equiv_cfcSqrt _ (posSemidef_transpose_mul_self M') ek]
    simp only [trace, diag_apply, submatrix_apply]
    exact Fintype.sum_equiv ek _ (fun j ↦ CFC.sqrt (M'ᵀ * M') j j) fun _ ↦ rfl
  rw [htr_lhs, htr_nuc]
  exact trace_transpose_mul_rectPolarFin M'

section NonSingularPolar

/-- If `Mᵀ * M` is positive definite, then `Fintype.card k ≤ Fintype.card d`. -/
theorem card_le_of_posDef_transpose_mul_self {M : Matrix d k ℝ} (hM : (Mᵀ * M).PosDef) :
    Fintype.card k ≤ Fintype.card d := by
  classical
  have hinj : Function.Injective M.toEuclideanLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx; by_contra hne
    have hpos : 0 < x.ofLp ⬝ᵥ (Mᵀ * M) *ᵥ x.ofLp := by
      simpa only [star_trivial] using
        hM.dotProduct_mulVec_pos (fun h0 ↦ hne (WithLp.ofLp_injective 2 h0))
    have hMx : M *ᵥ x.ofLp = 0 := by simpa [toLpLin_apply] using congrArg WithLp.ofLp hx
    have hzero : x.ofLp ⬝ᵥ (Mᵀ * M) *ᵥ x.ofLp = 0 := by
      rw [← mulVec_mulVec, hMx, mulVec_zero, dotProduct_zero]
    linarith
  simpa only [finrank_euclideanSpace] using M.toEuclideanLin.finrank_le_finrank_of_injective hinj

/-- Equivalence between `(Mᵀ * M).PosDef` and linear independence of the columns of `M`. -/
theorem posDef_transpose_mul_self_iff_linearIndependent {d' k' : Type*} [Fintype d'] [Finite k']
    (M : Matrix d' k' ℝ) :
    (Mᵀ * M).PosDef ↔ LinearIndependent ℝ (fun j : k' ↦ fun i : d' ↦ M i j) := by
  have := Fintype.ofFinite k'
  rw [Fintype.linearIndependent_iff]
  have hquad (x : k' → ℝ) : x ⬝ᵥ (Mᵀ * M) *ᵥ x = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hsum_eq (x : k' → ℝ) : (∑ j, x j • fun i ↦ M i j) = M *ᵥ x := by
    ext i; simp [mulVec, dotProduct, mul_comm]
  rw [posDef_iff_dotProduct_mulVec]
  simp only [isHermitian_transpose_mul_self M, true_and, star_trivial, hquad, hsum_eq]
  exact ⟨fun h x hx ↦ by_contra fun hne ↦ by
    have hpos := h (fun h0 ↦ hne (fun i ↦ congrFun h0 i)); simp [hx] at hpos,
    fun h x hx ↦ dotProduct_self_pos (fun h0 ↦ hx (funext (h x h0)))⟩

section ClassicalNonSingular

attribute [local instance] Classical.decEq

/-- If `Mᵀ * M` is positive definite, then `CFC.sqrt (Mᵀ * M)` is also positive definite. -/
theorem posDef_cfcSqrt_transpose_mul_self {M : Matrix d k ℝ}
    (hM : (Mᵀ * M).PosDef) : (CFC.sqrt (Mᵀ * M)).PosDef := by
  have hS := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Mᵀ * M))
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hS.isHermitian, fun x hx ↦ ?_⟩
  by_contra hle
  have hSx : CFC.sqrt (Mᵀ * M) *ᵥ x = 0 :=
    hS.dotProduct_mulVec_zero_iff.mp (le_antisymm (not_lt.mp hle) (hS.dotProduct_mulVec_nonneg x))
  have hMMx : (Mᵀ * M) *ᵥ x = 0 := by
    rw [← CFC.sqrt_mul_sqrt_self (Mᵀ * M) hM.posSemidef.nonneg, ← mulVec_mulVec, hSx, mulVec_zero]
  have hpos := hM.dotProduct_mulVec_pos hx
  rw [hMMx, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

end ClassicalNonSingular

/-- Whenever `Mᵀ * M` is positive definite, `(rectPolar M)ᵀ * rectPolar M = 1`. -/
theorem transpose_rectPolar_mul_self_of_posDef [DecidableEq k] {M : Matrix d k ℝ}
    (hM : (Mᵀ * M).PosDef) : (rectPolar M)ᵀ * rectPolar M = 1 :=
  transpose_rectPolar_mul_self_of_card_le (card_le_of_posDef_transpose_mul_self hM) M

/-- Explicit formula when `(Mᵀ * M).PosDef`: `rectPolar M = M * (CFC.sqrt (Mᵀ * M))⁻¹`. -/
theorem rectPolar_eq_mul_cfcSqrt_inv [DecidableEq k] {M : Matrix d k ℝ} (hM : (Mᵀ * M).PosDef) :
    rectPolar M = M * (CFC.sqrt (Mᵀ * M))⁻¹ := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_cfcSqrt_transpose_mul_self hM).isUnit
  calc rectPolar M = rectPolar M * (CFC.sqrt (Mᵀ * M) * (CFC.sqrt (Mᵀ * M))⁻¹) := by
        rw [mul_nonsing_inv _ hunit, Matrix.mul_one]
    _ = M * (CFC.sqrt (Mᵀ * M))⁻¹ := by rw [← Matrix.mul_assoc, rectPolar_mul_cfcSqrt]

section ClassicalUniq

attribute [local instance] Classical.decEq

/-- **Right-factor uniqueness**: if `(Mᵀ * M).PosDef` and `W * CFC.sqrt (Mᵀ * M) = M`, then
`W = rectPolar M`. -/
theorem eq_rectPolar_of_mul_cfcSqrt_eq {M W : Matrix d k ℝ} (hM : (Mᵀ * M).PosDef)
    (hW : W * CFC.sqrt (Mᵀ * M) = M) : W = rectPolar M := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_cfcSqrt_transpose_mul_self hM).isUnit
  calc W = W * (CFC.sqrt (Mᵀ * M) * (CFC.sqrt (Mᵀ * M))⁻¹) := by
        rw [mul_nonsing_inv _ hunit, Matrix.mul_one]
    _ = rectPolar M := by rw [← Matrix.mul_assoc, hW, ← rectPolar_eq_mul_cfcSqrt_inv hM]

end ClassicalUniq

/-- **Full polar uniqueness** when `(Mᵀ * M).PosDef`. -/
theorem eq_rectPolar_and_eq_cfcSqrt_of_mul_eq [DecidableEq k] {M W : Matrix d k ℝ}
    {P : Matrix k k ℝ} (hM : (Mᵀ * M).PosDef) (hW : Wᵀ * W = 1) (hP : P.PosSemidef)
    (hWP : W * P = M) : W = rectPolar M ∧ P = CFC.sqrt (Mᵀ * M) := by
  have hPt : Pᵀ = P := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have hPP : P * P = Mᵀ * M := by
    calc P * P = Pᵀ * (Wᵀ * W) * P := by rw [hPt, hW, Matrix.mul_one]
      _ = (W * P)ᵀ * (W * P) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Mᵀ * M := by rw [hWP]
  have hPeq := (CFC.sqrt_unique hPP hP.nonneg).symm
  exact ⟨eq_rectPolar_of_mul_cfcSqrt_eq hM (hPeq ▸ hWP), hPeq⟩

/-- Any matrix with orthonormal columns is its own rectangular polar factor. -/
theorem rectPolar_eq_self_of_transpose_mul_self_eq_one [DecidableEq k] {W : Matrix d k ℝ}
    (hW : Wᵀ * W = 1) : rectPolar W = W :=
  (eq_rectPolar_of_mul_cfcSqrt_eq (by rw [hW]; exact PosDef.one)
    (by rw [hW, CFC.sqrt_one, Matrix.mul_one])).symm

/-- Right orthogonal equivariance of `rectPolar` when `(Mᵀ * M).PosDef`. -/
theorem rectPolar_mul_orthogonal [DecidableEq k] {M : Matrix d k ℝ} (hM : (Mᵀ * M).PosDef)
    {Q : Matrix k k ℝ} (hQ : Qᵀ * Q = 1) : rectPolar (M * Q) = rectPolar M * Q := by
  have hQt := mul_eq_one_comm.mp hQ
  have hMQ : ((M * Q)ᵀ * (M * Q)).PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_transpose_mul_self (M * Q), fun x hx ↦ ?_⟩
    have hQx : Q *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      have h1 := congrArg (Qᵀ *ᵥ ·) h0
      rwa [mulVec_mulVec, hQ, one_mulVec, mulVec_zero] at h1
    simpa only [star_trivial, transpose_mul, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose] using hM.dotProduct_mulVec_pos hQx
  have hW_orth : (rectPolar M * Q)ᵀ * (rectPolar M * Q) = 1 := by
    calc (rectPolar M * Q)ᵀ * (rectPolar M * Q) = Qᵀ * ((rectPolar M)ᵀ * rectPolar M) * Q := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [transpose_rectPolar_mul_self_of_posDef hM, Matrix.mul_one, hQ]
  have hP_psd : (Qᵀ * CFC.sqrt (Mᵀ * M) * Q).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Mᵀ * M))).conjTranspose_mul_mul_same Q
  have hmul : (rectPolar M * Q) * (Qᵀ * CFC.sqrt (Mᵀ * M) * Q) = M * Q := by
    calc (rectPolar M * Q) * (Qᵀ * CFC.sqrt (Mᵀ * M) * Q)
        = (rectPolar M * ((Q * Qᵀ) * CFC.sqrt (Mᵀ * M))) * Q := by simp only [Matrix.mul_assoc]
      _ = M * Q := by rw [hQt, Matrix.one_mul, rectPolar_mul_cfcSqrt]
  exact (eq_rectPolar_and_eq_cfcSqrt_of_mul_eq hMQ hW_orth hP_psd hmul).1.symm

/-- Left orthogonal equivariance of `rectPolar` when `(Mᵀ * M).PosDef`. -/
theorem orthogonal_mul_rectPolar [DecidableEq d] {M : Matrix d k ℝ}
    (hM : (Mᵀ * M).PosDef) {U : Matrix d d ℝ} (hU : Uᵀ * U = 1) :
    rectPolar (U * M) = U * rectPolar M := by
  classical
  have hUM : (U * M)ᵀ * (U * M) = Mᵀ * M := by
    calc (U * M)ᵀ * (U * M) = Mᵀ * (Uᵀ * U) * M := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Mᵀ * M := by rw [hU, Matrix.mul_one]
  refine (eq_rectPolar_of_mul_cfcSqrt_eq (by rwa [hUM]) ?_).symm
  rw [hUM, Matrix.mul_assoc, rectPolar_mul_cfcSqrt]

/-- For square invertible `M`, `rectPolar M` coincides with `Units.polarUnitary hM.unit`. -/
theorem rectPolar_eq_polarUnitary [DecidableEq k] {M : Matrix k k ℝ} (hM : IsUnit M) :
    rectPolar M = (hM.unit.polarUnitary : Matrix k k ℝ) := by
  have hU_orth : ((hM.unit.polarUnitary : Matrix k k ℝ)ᵀ *
      (hM.unit.polarUnitary : Matrix k k ℝ)) = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.star_mul_self_of_mem hM.unit.polarUnitary.2
  have hmul : (hM.unit.polarUnitary : Matrix k k ℝ) * CFC.sqrt (Mᵀ * M) = M := by
    simpa only [IsUnit.unit_spec, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hM.unit.polarUnitary_mul_sqrt_star_mul
  exact (eq_rectPolar_and_eq_cfcSqrt_of_mul_eq (posDef_transpose_mul_self_of_isUnit hM)
    hU_orth (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Mᵀ * M))) hmul).1.symm

end NonSingularPolar

end GeneralPolar

end RectangularPolar

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def finThreeTwoW₀ : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![(3 : ℝ) / 5, 0], ![(4 : ℝ) / 5, 0], ![0, 1]]

private lemma finThreeTwoW₀_ortho : finThreeTwoW₀ᵀ * finThreeTwoW₀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [finThreeTwoW₀, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

private lemma finTwo_bisymm_H₀ :
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
    H₀.PosDef ∧ H₀ᵀ = H₀ ∧ H₀.trace = 4 := by
  dsimp only
  let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
  have hS : H₀.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H₀]
  have htr : H₀.trace = 4 := by norm_num [H₀, trace_fin_two]
  have hdet : H₀.det = 3 := by norm_num [H₀, det_fin_two]
  exact ⟨(isHermitian_iff_isSymm.mpr hS).posDef_fin_two_iff_trace_pos_and_det_pos.mpr
    (by rw [htr, hdet]; norm_num), hS.eq, htr⟩

/-- **Non-square `3 × 2` rectangular polar witness**. -/
theorem rectPolar_finThreeTwo_witness :
    let W₀ : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![(3 : ℝ) / 5, 0], ![(4 : ℝ) / 5, 0], ![0, 1]]
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
    let M₀ := W₀ * H₀
    rectPolar M₀ = W₀ ∧ CFC.sqrt (M₀ᵀ * M₀) = H₀ ∧ (rectPolar M₀)ᵀ * rectPolar M₀ = 1 ∧
      @Norm.norm (Matrix (Fin 3) (Fin 2) ℝ) frobeniusSeminormedAddCommGroup.toNorm
        (M₀ - rectPolar M₀) ^ 2 = 4 ∧ nuclearNorm M₀ = 4 := by
  dsimp only
  let W₀ : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of ![![(3 : ℝ) / 5, 0], ![(4 : ℝ) / 5, 0], ![0, 1]]
  let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
  let M₀ := W₀ * H₀
  obtain ⟨hH₀_pd, hH₀_symm, hH₀_tr⟩ := finTwo_bisymm_H₀
  have hW₀ : W₀ᵀ * W₀ = 1 := finThreeTwoW₀_ortho
  have hMtM : M₀ᵀ * M₀ = H₀ᵀ * H₀ := by
    simp only [M₀, transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W₀ᵀ, hW₀, Matrix.one_mul]
  obtain ⟨hW_eq, hP_eq⟩ := eq_rectPolar_and_eq_cfcSqrt_of_mul_eq
    (hMtM ▸ posDef_transpose_mul_self_of_isUnit hH₀_pd.isUnit) hW₀ hH₀_pd.posSemidef rfl
  have hFrob : @Norm.norm (Matrix (Fin 3) (Fin 2) ℝ) frobeniusSeminormedAddCommGroup.toNorm
      (M₀ - rectPolar M₀) ^ 2 = 4 := by
    open scoped Matrix.Norms.Frobenius in
    rw [← hW_eq, frobenius_norm_sq_eq_trace_transpose_mul_self,
      show (M₀ - W₀)ᵀ * (M₀ - W₀) = (H₀ - 1) * (H₀ - 1) by
        rw [show M₀ - W₀ = W₀ * (H₀ - 1) by simp [M₀, Matrix.mul_sub], transpose_mul,
          transpose_sub, transpose_one, hH₀_symm, Matrix.mul_assoc, ← Matrix.mul_assoc W₀ᵀ,
          hW₀, Matrix.one_mul]]
    norm_num [H₀, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply]
  exact ⟨hW_eq.symm, hP_eq.symm, hW_eq ▸ hW₀, hFrob,
    by rw [nuclearNorm_eq_trace_sqrt_transpose_mul_self, ← hP_eq, hH₀_tr]⟩

private lemma finTwo_l2_diag_norm {a : ℝ} (ha : 0 ≤ a) :
    @Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) instL2OpNormedAddCommGroup.toNorm
      (diagonal ![a, 0]) = a := by
  open scoped Matrix.Norms.L2Operator in rw [l2_opNorm_diagonal]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg ha).mpr fun i ↦ by
    fin_cases i <;> simp [Real.norm_eq_abs, abs_of_nonneg ha, ha])
    (by simpa [Real.norm_eq_abs, abs_of_nonneg ha] using norm_le_pi_norm (![a, (0 : ℝ)]) 0)

/-- **Sharpness witness for Sylvester `minEigenvalue` and `CFC.sqrt` bounds** on `Fin 2`. -/
theorem sylvester_minEigenvalue_sharp_witness_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 5]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 5]
    ∃ (hA : A.PosSemidef) (hB : B.PosSemidef),
      hA.isHermitian.minEigenvalue = 2 ∧ hB.isHermitian.minEigenvalue = 1 ∧
      @Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) instL2OpNormedAddCommGroup.toNorm (A - B) =
        @Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) instL2OpNormedAddCommGroup.toNorm (A * A - B * B) /
          (hA.isHermitian.minEigenvalue + hB.isHermitian.minEigenvalue) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 5]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 5]
  have hA : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have min_diag (c : ℝ) (hc : c ≤ 5) {M : Matrix (Fin 2) (Fin 2) ℝ}
      (hMeq : M = diagonal ![c, 5]) (hM : M.PosSemidef) : hM.isHermitian.minEigenvalue = c := by
    rw [← minRayleighQuotient_eq_isHermitian_minEigenvalue hM.isHermitian]
    refine le_antisymm ?_ ?_
    · simpa [hMeq, toLpLin_apply, Matrix.mulVec_diagonal, PiLp.inner_apply, Fin.sum_univ_two] using
        minRayleighQuotient_le_inner M (v := EuclideanSpace.single (0 : Fin 2) 1) (by simp)
    · refine le_csInf (sphere_euclideanSpace_nonempty.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      have hvsq : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
        have := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp hv)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      rw [show ⟪v, M.toEuclideanLin v⟫_ℝ = c * v.ofLp 0 ^ 2 + 5 * v.ofLp 1 ^ 2 by
        simp [hMeq, PiLp.inner_apply, toLpLin_apply, Matrix.mulVec_diagonal, Fin.sum_univ_two]
        ring]
      nlinarith [sq_nonneg (v.ofLp 1)]
  have hAmin := min_diag 2 (by norm_num) rfl hA
  have hBmin := min_diag 1 (by norm_num) rfl hB
  have hsub : @Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) instL2OpNormedAddCommGroup.toNorm
      (A - B) = 1 := by
    rw [show A - B = diagonal ![1, 0] by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B, diagonal_apply]]
    exact finTwo_l2_diag_norm zero_le_one
  have hsq : @Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) instL2OpNormedAddCommGroup.toNorm
      (A * A - B * B) = 3 := by
    rw [show A * A - B * B = diagonal ![3, 0] by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B, diagonal_mul_diagonal]]
    exact finTwo_l2_diag_norm (by norm_num)
  exact ⟨hA, hB, hAmin, hBmin, by rw [hsub, hsq, hAmin, hBmin]; norm_num⟩

end Witnesses

end Matrix
