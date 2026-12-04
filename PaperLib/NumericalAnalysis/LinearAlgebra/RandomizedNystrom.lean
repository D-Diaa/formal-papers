module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.GeneralizedNystrom
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.BlockPerturbation
import PaperLib.Analysis.Matrix.LogMajorization
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Randomized Nyström Approximation and Spectral Error Bounds

This module develops deterministic positive-semidefinite Nyström algebra, Loewner sandwich and
shifted preconditioner comparison bounds, tail stable rank, and non-asymptotic Gaussian
spectral-norm expectation bounds inside `namespace Matrix`:

1. **Symmetric and positive-semidefinite Nyström algebra**: reduction of
   `Matrix.genNystromApprox A Ω Ω` for symmetric `A` to `(A * Ω) * (Ωᵀ * A * Ω)⁺ * (A * Ω)ᵀ` and
   `Matrix.sketchNystromApprox Ω (A * Ω)`, congruence equivariance under arbitrary rectangular
   factors `U * D * Uᵀ`, and square-root orthogonal range-projector factorizations
   `genNystromApprox A Ω Ω = A^{1/2} P_{A^{1/2} Ω} A^{1/2}` and
   `A - genNystromApprox A Ω Ω = A^{1/2} (1 - P_{A^{1/2} Ω}) A^{1/2}`.
2. **Loewner sandwich, squared range-finder identity, and shifted preconditioner bounds**:
   positive semidefiniteness of `genNystromApprox A Ω Ω` and `A - genNystromApprox A Ω Ω`, the
   two-sided Loewner sandwich `0 ≤ genNystromApprox A Ω Ω ≤ A`, the squared range-finder identity
   `spectralNorm (A - genNystromApprox A Ω Ω) = spectralNorm ((A^{1/2} Ω).complRangeProjector *
   A^{1/2}) ^ 2 ≤ spectralNorm A`, the isotropic residual bound `R ≤ η • 1` from
   `spectralNorm R ≤ η`, and the shifted Loewner sandwiches bounding
   `genNystromApprox A Ω Ω - (2 * η) • 1` between `A - (3 * η) • 1` and `A - η • 1` (and
   `genNystromApprox A Ω Ω - η • 1` between `A - (2 * η) • 1` and `A - η • 1`).
3. **Tail eigenvalue sum and tail stable rank**: `Matrix.PosSemidef.tailEigenvalueSum` and
   `Matrix.PosSemidef.stableRankAt`, nonnegativity, `1 ≤ stableRankAt` when `0 < λ_idx`, exact
   product cancellation `stableRankAt * λ_idx = tailEigenvalueSum`, and rank-cutoff vanishing when
   `λ_idx = 0`.
4. **Gaussian Nyström spectral-norm expectation bounds**: Borel measurability and unconditional
   integrability of `spectralNorm (A - genNystromApprox A Ω Ω)` under
   `TauCeti.Probability.stdGaussianMatrix`, the general `(k, p)` Gaussian Nyström expectation bound
   for all `p ≥ 2` and `k < n` (Halko–Martinsson–Tropp / Tropp–Yurtsever–Udell–Cevher /
   Martinsson–Tropp §14), and the Frangella–Tropp–Udell `2 * p - 1` expectation bounds in both
   additive tail-trace and unconditional tail-stable-rank forms.
5. **Concrete finite-dimensional witnesses**: an explicit non-diagonal `3 × 3` positive-semidefinite
   matrix (`p = 2`, `2 * p - 1 = 3`) and a strictly rectangular `4 × 3` witness (`n = 4`, `p = 2`).

## Main declarations

- `Matrix.IsSymm.genNystromApprox_self_eq`,
  `Matrix.IsSymm.genNystromApprox_self_eq_sketchNystromApprox`,
  `Matrix.IsSymm.isSymm_genNystromApprox`, `Matrix.genNystromApprox_mul_mul_transpose_self`,
  `Matrix.IsSymm.genNystromApprox_mul_self_eq_mul_rangeProjector_mul`,
  `Matrix.IsSymm.mul_self_sub_genNystromApprox_eq_mul_complRangeProjector_mul`,
  `Matrix.PosSemidef.genNystromApprox_eq_sqrt_rangeProjector_sqrt`,
  `Matrix.PosSemidef.sub_genNystromApprox_eq_sqrt_complRangeProjector_sqrt`.
- `Matrix.PosSemidef.posSemidef_genNystromApprox`, `Matrix.PosSemidef.isSymm_genNystromApprox`,
  `Matrix.PosSemidef.posSemidef_sub_genNystromApprox`,
  `Matrix.PosSemidef.nonneg_and_genNystromApprox_le`,
  `Matrix.PosSemidef.spectralNorm_sub_genNystromApprox_eq_sq`,
  `Matrix.PosSemidef.spectralNorm_sub_genNystromApprox_le`,
  `Matrix.PosSemidef.le_smul_one_of_spectralNorm_le`,
  `Matrix.PosSemidef.sub_genNystromApprox_le_smul_one`,
  `Matrix.PosSemidef.shifted_genNystromApprox_loewner_bounds`,
  `Matrix.PosSemidef.shifted_genNystromApprox_two_loewner_bounds`.
- `Matrix.PosSemidef.tailEigenvalueSum`, `Matrix.PosSemidef.tailEigenvalueSum_def`,
  `Matrix.PosSemidef.tailEigenvalueSum_nonneg`,
  `Matrix.PosSemidef.eigenvalues₀_le_tailEigenvalueSum`,
  `Matrix.PosSemidef.tailEigenvalueSum_eq_zero_of_eigenvalues₀_eq_zero`,
  `Matrix.PosSemidef.tailEigenvalueSum_eq_zero_iff`, `Matrix.PosSemidef.stableRankAt`,
  `Matrix.PosSemidef.stableRankAt_def`, `Matrix.PosSemidef.stableRankAt_nonneg`,
  `Matrix.PosSemidef.stableRankAt_eq_zero_of_eigenvalues₀_eq_zero`,
  `Matrix.PosSemidef.one_le_stableRankAt`, `Matrix.PosSemidef.stableRankAt_mul_eigenvalues₀_eq`.
- `Matrix.measurable_genNystromApprox_self`,
  `Matrix.measurable_spectralNorm_sub_genNystromApprox`,
  `Matrix.PosSemidef.integrable_spectralNorm_sub_genNystromApprox`,
  `Matrix.PosSemidef.integral_spectralNorm_sub_genNystromApprox_le`,
  `Matrix.PosSemidef.integral_spectralNorm_sub_genNystromApprox_two_mul_sub_one_le`,
  `Matrix.PosSemidef.integral_spectralNorm_sub_genNystromApprox_le_stableRankAt`.
- `Matrix.exists_randomizedNystrom_witness_fin_three`,
  `Matrix.exists_randomizedNystrom_witness_fin_four`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators Matrix MatrixOrder

namespace Matrix

/-! ### 1. Symmetric and Positive-Semidefinite Nyström Algebra & Loewner Domination -/

section SymmetricNystrom

variable {m k r : Type*} [Fintype m] [Fintype k] [Fintype r]

/-- For a real symmetric matrix `A : Matrix m m ℝ` and sketch `Ω : Matrix m r ℝ`, the symmetric
generalized Nyström approximation `genNystromApprox A Ω Ω` equals
`(A * Ω) * (Ωᵀ * A * Ω).pinv * (A * Ω)ᵀ`. -/
theorem IsSymm.genNystromApprox_self_eq {A : Matrix m m ℝ} (hA : A.IsSymm) (Ω : Matrix m r ℝ) :
    genNystromApprox A Ω Ω = (A * Ω) * (Ωᵀ * A * Ω).pinv * (A * Ω)ᵀ := by
  rw [genNystromApprox_def, conjTranspose_eq_transpose_of_trivial, transpose_mul, hA.eq]

/-- For a real symmetric matrix `A : Matrix m m ℝ` and sketch `Ω : Matrix m r ℝ`,
`genNystromApprox A Ω Ω` coincides with `sketchNystromApprox Ω (A * Ω)`. -/
theorem IsSymm.genNystromApprox_self_eq_sketchNystromApprox {A : Matrix m m ℝ} (hA : A.IsSymm)
    (Ω : Matrix m r ℝ) :
    genNystromApprox A Ω Ω = sketchNystromApprox Ω (A * Ω) := by
  rw [hA.genNystromApprox_self_eq, sketchNystromApprox_def, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc Ωᵀ A Ω]

/-- If `A : Matrix m m ℝ` is symmetric, then `genNystromApprox A Ω Ω` is symmetric for every sketch
`Ω : Matrix m r ℝ`. -/
theorem IsSymm.isSymm_genNystromApprox {A : Matrix m m ℝ} (hA : A.IsSymm) (Ω : Matrix m r ℝ) :
    (genNystromApprox A Ω Ω).IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, genNystromApprox_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, hA.eq]

/-- Two-sided congruence equivariance of symmetric Nyström approximation: for arbitrary real
matrices `U : Matrix m k ℝ`, `D : Matrix k k ℝ`, and `Ω : Matrix m r ℝ`,
`genNystromApprox (U * D * Uᵀ) Ω Ω = U * genNystromApprox D (Uᵀ * Ω) (Uᵀ * Ω) * Uᵀ`. -/
theorem genNystromApprox_mul_mul_transpose_self (U : Matrix m k ℝ) (D : Matrix k k ℝ)
    (Ω : Matrix m r ℝ) :
    genNystromApprox (U * D * Uᵀ) Ω Ω =
      U * genNystromApprox D (Uᵀ * Ω) (Uᵀ * Ω) * Uᵀ := by
  have h1 : (U * D * Uᵀ) * Ω = U * (D * (Uᵀ * Ω)) := by simp only [Matrix.mul_assoc]
  have h2 : Ωᴴ * (U * D * Uᵀ) * Ω = (Uᵀ * Ω)ᴴ * D * (Uᵀ * Ω) := by
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      Matrix.mul_assoc]
  have h3 : Ωᴴ * (U * D * Uᵀ) = ((Uᵀ * Ω)ᴴ * D) * Uᵀ := by
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      Matrix.mul_assoc]
  rw [genNystromApprox_def, genNystromApprox_def, h1, h2, h3]
  simp only [Matrix.mul_assoc]

/-- For any symmetric factor `S : Matrix m m ℝ` (`Sᵀ = S`) and sketch `Ω : Matrix m r ℝ`,
`genNystromApprox (S * S) Ω Ω = S * (S * Ω).rangeProjector * S`. -/
theorem IsSymm.genNystromApprox_mul_self_eq_mul_rangeProjector_mul {S : Matrix m m ℝ}
    (hS : S.IsSymm) (Ω : Matrix m r ℝ) :
    genNystromApprox (S * S) Ω Ω = S * (S * Ω).rangeProjector * S := by
  have hSS : (S * S).IsSymm := by rw [IsSymm, transpose_mul, hS.eq]
  set Z : Matrix m r ℝ := S * Ω
  have hSZ : (S * S) * Ω = S * Z := Matrix.mul_assoc S S Ω
  have hSZt : (S * Z)ᵀ = Zᴴ * S := by
    rw [transpose_mul, hS.eq, conjTranspose_eq_transpose_of_trivial]
  have hcore : Ωᵀ * (S * S) * Ω = Zᴴ * Z := by
    calc Ωᵀ * (S * S) * Ω = (Ωᵀ * Sᵀ) * (S * Ω) := by
          rw [hS.eq]; simp only [Matrix.mul_assoc]
      _ = Zᴴ * Z := by rw [← transpose_mul, conjTranspose_eq_transpose_of_trivial]
  calc genNystromApprox (S * S) Ω Ω
      = (S * Z) * (Zᴴ * Z).pinv * (Zᴴ * S) := by
          rw [hSS.genNystromApprox_self_eq, hSZ, hcore, hSZt]
    _ = S * (Z * (Zᴴ * Z).pinv * Zᴴ) * S := by simp only [Matrix.mul_assoc]
    _ = S * Z.rangeProjector * S := by
          rw [mul_pinv_conjTranspose_mul_self_mul_conjTranspose, rangeProjector_def]

/-- For any symmetric factor `S : Matrix m m ℝ` (`Sᵀ = S`) and sketch `Ω : Matrix m r ℝ`,
`S * S - genNystromApprox (S * S) Ω Ω = S * (S * Ω).complRangeProjector * S`. -/
theorem IsSymm.mul_self_sub_genNystromApprox_eq_mul_complRangeProjector_mul [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsSymm) (Ω : Matrix m r ℝ) :
    S * S - genNystromApprox (S * S) Ω Ω = S * (S * Ω).complRangeProjector * S := by
  rw [hS.genNystromApprox_mul_self_eq_mul_rangeProjector_mul, complRangeProjector_eq_one_sub,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]

end SymmetricNystrom

section PSDNystrom

attribute [local instance 10] Classical.propDecidable

variable {m r : Type*} [Fintype m] [Fintype r]

private lemma cfcSqrt_isSymm_real (A : Matrix m m ℝ) : (CFC.sqrt A).IsSymm :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.isSymm

/-- **Square-root range-projector factorization of PSD Nyström approximation**: for positive
semidefinite `A : Matrix m m ℝ` and any sketch `Ω : Matrix m r ℝ`,
`genNystromApprox A Ω Ω = CFC.sqrt A * (CFC.sqrt A * Ω).rangeProjector * CFC.sqrt A`. -/
theorem PosSemidef.genNystromApprox_eq_sqrt_rangeProjector_sqrt
    {A : Matrix m m ℝ} (hA : A.PosSemidef) (Ω : Matrix m r ℝ) :
    genNystromApprox A Ω Ω = CFC.sqrt A * (CFC.sqrt A * Ω).rangeProjector * CFC.sqrt A := by
  conv_lhs => rw [← CFC.sqrt_mul_sqrt_self A hA.nonneg]
  exact (cfcSqrt_isSymm_real A).genNystromApprox_mul_self_eq_mul_rangeProjector_mul Ω

/-- **Square-root complementary-projector residual formula**: for positive semidefinite
`A : Matrix m m ℝ` and any sketch `Ω : Matrix m r ℝ`,
`A - genNystromApprox A Ω Ω = CFC.sqrt A * (CFC.sqrt A * Ω).complRangeProjector * CFC.sqrt A`. -/
theorem PosSemidef.sub_genNystromApprox_eq_sqrt_complRangeProjector_sqrt [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosSemidef) (Ω : Matrix m r ℝ) :
    A - genNystromApprox A Ω Ω =
      CFC.sqrt A * (CFC.sqrt A * Ω).complRangeProjector * CFC.sqrt A := by
  conv_lhs => rw [← CFC.sqrt_mul_sqrt_self A hA.nonneg]
  exact (cfcSqrt_isSymm_real A).mul_self_sub_genNystromApprox_eq_mul_complRangeProjector_mul Ω

/-- For positive semidefinite `A : Matrix m m ℝ`, `genNystromApprox A Ω Ω` is positive
semidefinite for every sketch `Ω : Matrix m r ℝ`. -/
theorem PosSemidef.posSemidef_genNystromApprox {A : Matrix m m ℝ} (hA : A.PosSemidef)
    (Ω : Matrix m r ℝ) : (genNystromApprox A Ω Ω).PosSemidef := by
  classical
  rw [hA.genNystromApprox_eq_sqrt_rangeProjector_sqrt Ω]
  have hS : (CFC.sqrt A)ᴴ = CFC.sqrt A := by
    rw [conjTranspose_eq_transpose_of_trivial, (cfcSqrt_isSymm_real A).eq]
  simpa only [hS] using
    (posSemidef_rangeProjector (CFC.sqrt A * Ω)).mul_mul_conjTranspose_same (CFC.sqrt A)

/-- For positive semidefinite `A : Matrix m m ℝ`, `genNystromApprox A Ω Ω` is symmetric. -/
theorem PosSemidef.isSymm_genNystromApprox {A : Matrix m m ℝ} (hA : A.PosSemidef)
    (Ω : Matrix m r ℝ) : (genNystromApprox A Ω Ω).IsSymm :=
  hA.isHermitian.isSymm.isSymm_genNystromApprox Ω

/-- For positive semidefinite `A : Matrix m m ℝ`, the Nyström approximation residual
`A - genNystromApprox A Ω Ω` is positive semidefinite for every sketch `Ω : Matrix m r ℝ`. -/
theorem PosSemidef.posSemidef_sub_genNystromApprox {A : Matrix m m ℝ} (hA : A.PosSemidef)
    (Ω : Matrix m r ℝ) : (A - genNystromApprox A Ω Ω).PosSemidef := by
  classical
  rw [hA.sub_genNystromApprox_eq_sqrt_complRangeProjector_sqrt Ω]
  have hS : (CFC.sqrt A)ᴴ = CFC.sqrt A := by
    rw [conjTranspose_eq_transpose_of_trivial, (cfcSqrt_isSymm_real A).eq]
  simpa only [hS] using
    (posSemidef_complRangeProjector (CFC.sqrt A * Ω)).mul_mul_conjTranspose_same (CFC.sqrt A)

/-- **Two-sided Loewner sandwich for PSD Nyström approximation**: for positive semidefinite
`A : Matrix m m ℝ` and any `Ω : Matrix m r ℝ`,
`0 ≤ genNystromApprox A Ω Ω ∧ genNystromApprox A Ω Ω ≤ A`. -/
theorem PosSemidef.nonneg_and_genNystromApprox_le {A : Matrix m m ℝ} (hA : A.PosSemidef)
    (Ω : Matrix m r ℝ) :
    0 ≤ genNystromApprox A Ω Ω ∧ genNystromApprox A Ω Ω ≤ A :=
  ⟨(hA.posSemidef_genNystromApprox Ω).nonneg,
    Matrix.le_iff.mpr (hA.posSemidef_sub_genNystromApprox Ω)⟩

/-- **Squared range-finder spectral-norm identity**: for positive semidefinite `A : Matrix m m ℝ`
and any sketch `Ω : Matrix m r ℝ`,
`spectralNorm (A - genNystromApprox A Ω Ω) =
  spectralNorm ((CFC.sqrt A * Ω).complRangeProjector * CFC.sqrt A) ^ 2`. -/
theorem PosSemidef.spectralNorm_sub_genNystromApprox_eq_sq [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosSemidef) (Ω : Matrix m r ℝ) :
    spectralNorm (A - genNystromApprox A Ω Ω) =
      spectralNorm ((CFC.sqrt A * Ω).complRangeProjector * CFC.sqrt A) ^ 2 := by
  let S : Matrix m m ℝ := CFC.sqrt A
  let Q : Matrix m m ℝ := (S * Ω).complRangeProjector
  have hgram : (Q * S)ᵀ * (Q * S) = S * Q * S := by
    calc (Q * S)ᵀ * (Q * S)
        = Sᵀ * Qᵀ * (Q * S) := by rw [transpose_mul]
      _ = S * (Q * Q) * S := by
            dsimp only [S, Q]
            rw [transpose_complRangeProjector, (cfcSqrt_isSymm_real A).eq]
            simp only [Matrix.mul_assoc]
      _ = S * Q * S := by dsimp only [Q]; rw [complRangeProjector_mul_self]
  change spectralNorm (A - genNystromApprox A Ω Ω) = spectralNorm (Q * S) ^ 2
  rw [hA.sub_genNystromApprox_eq_sqrt_complRangeProjector_sqrt Ω,
    show CFC.sqrt A * (CFC.sqrt A * Ω).complRangeProjector * CFC.sqrt A = S * Q * S from rfl,
    ← hgram, spectralNorm_transpose_mul_self]

/-- **Deterministic spectral-norm contraction**: for positive semidefinite `A : Matrix m m ℝ` and
every sketch `Ω : Matrix m r ℝ`, `spectralNorm (A - genNystromApprox A Ω Ω) ≤ spectralNorm A`. -/
theorem PosSemidef.spectralNorm_sub_genNystromApprox_le [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosSemidef) (Ω : Matrix m r ℝ) :
    spectralNorm (A - genNystromApprox A Ω Ω) ≤ spectralNorm A := by
  have hR : (A - genNystromApprox A Ω Ω).PosSemidef := hA.posSemidef_sub_genNystromApprox Ω
  have hle : A - genNystromApprox A Ω Ω ≤ A := by
    rw [Matrix.le_iff, sub_sub_cancel]
    exact hA.posSemidef_genNystromApprox Ω
  rw [spectralNorm_def, spectralNorm_def, ← hR.maxEigenvalue_eq_l2_opNorm,
    ← hA.maxEigenvalue_eq_l2_opNorm]
  exact hR.isHermitian.isSymm.maxEigenvalue_le_of_le hA.isHermitian.isSymm hle

omit [Fintype r] in
/-- For any real positive-semidefinite matrix `R : Matrix m m ℝ`, `spectralNorm R ≤ η` implies
`R ≤ η • 1` in the Loewner order. -/
theorem PosSemidef.le_smul_one_of_spectralNorm_le [DecidableEq m] {R : Matrix m m ℝ}
    (hR : R.PosSemidef) {η : ℝ} (hη : spectralNorm R ≤ η) :
    R ≤ η • (1 : Matrix m m ℝ) := by
  rw [Matrix.le_iff]
  have hH : (η • (1 : Matrix m m ℝ) - R).IsHermitian := by
    rw [isHermitian_iff_isSymm]
    exact (isSymm_one.smul η).sub hR.isHermitian.isSymm
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  by_cases hne : Nonempty m
  · calc dotProduct x (R *ᵥ x)
        ≤ hR.isHermitian.isSymm.maxEigenvalue * dotProduct x x :=
            hR.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul x
      _ = spectralNorm R * dotProduct x x := by
            rw [hR.maxEigenvalue_eq_l2_opNorm, ← spectralNorm_def]
      _ ≤ η * dotProduct x x :=
            mul_le_mul_of_nonneg_right hη
              (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
  · have _ : IsEmpty m := not_nonempty_iff.mp hne
    simp [Subsingleton.elim x 0]

/-- Isotropic Loewner residual bound for PSD Nyström approximation: if
`spectralNorm (A - genNystromApprox A Ω Ω) ≤ η`, then `A - genNystromApprox A Ω Ω ≤ η • 1`. -/
theorem PosSemidef.sub_genNystromApprox_le_smul_one [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.PosSemidef) (Ω : Matrix m r ℝ) {η : ℝ}
    (hη : spectralNorm (A - genNystromApprox A Ω Ω) ≤ η) :
    A - genNystromApprox A Ω Ω ≤ η • (1 : Matrix m m ℝ) :=
  (hA.posSemidef_sub_genNystromApprox Ω).le_smul_one_of_spectralNorm_le hη

/-- **Shifted preconditioner Loewner sandwich (`3η / 2η / η` form)**: if `A` is positive
semidefinite and `spectralNorm (A - genNystromApprox A Ω Ω) ≤ η`, then
`A - (3 * η) • 1 ≤ genNystromApprox A Ω Ω - (2 * η) • 1` and
`genNystromApprox A Ω Ω - (2 * η) • 1 ≤ A - η • 1`. -/
theorem PosSemidef.shifted_genNystromApprox_loewner_bounds [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.PosSemidef) (Ω : Matrix m r ℝ) {η : ℝ}
    (hη : spectralNorm (A - genNystromApprox A Ω Ω) ≤ η) :
    A - (3 * η) • (1 : Matrix m m ℝ) ≤
        genNystromApprox A Ω Ω - (2 * η) • (1 : Matrix m m ℝ) ∧
      genNystromApprox A Ω Ω - (2 * η) • (1 : Matrix m m ℝ) ≤
        A - η • (1 : Matrix m m ℝ) := by
  have hη_nn : 0 ≤ η := (spectralNorm_nonneg _).trans hη
  have hres_le : (η • (1 : Matrix m m ℝ) - (A - genNystromApprox A Ω Ω)).PosSemidef :=
    Matrix.le_iff.mp (hA.sub_genNystromApprox_le_smul_one Ω hη)
  have hres_psd : (A - genNystromApprox A Ω Ω).PosSemidef := hA.posSemidef_sub_genNystromApprox Ω
  constructor
  · rw [Matrix.le_iff]
    have heq : (genNystromApprox A Ω Ω - (2 * η) • (1 : Matrix m m ℝ)) -
        (A - (3 * η) • (1 : Matrix m m ℝ)) =
        η • (1 : Matrix m m ℝ) - (A - genNystromApprox A Ω Ω) := by
      ext i j; simp; ring
    rw [heq]
    exact hres_le
  · rw [Matrix.le_iff]
    have heq : (A - η • (1 : Matrix m m ℝ)) -
        (genNystromApprox A Ω Ω - (2 * η) • (1 : Matrix m m ℝ)) =
        (A - genNystromApprox A Ω Ω) + η • (1 : Matrix m m ℝ) := by
      ext i j; simp; ring
    rw [heq]
    exact hres_psd.add (PosSemidef.one.smul hη_nn)

/-- **Shifted preconditioner Loewner sandwich (`2η / η / η` form)**: if `A` is positive
semidefinite and `spectralNorm (A - genNystromApprox A Ω Ω) ≤ η`, then
`A - (2 * η) • 1 ≤ genNystromApprox A Ω Ω - η • 1` and
`genNystromApprox A Ω Ω - η • 1 ≤ A - η • 1`. -/
theorem PosSemidef.shifted_genNystromApprox_two_loewner_bounds [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.PosSemidef) (Ω : Matrix m r ℝ) {η : ℝ}
    (hη : spectralNorm (A - genNystromApprox A Ω Ω) ≤ η) :
    A - (2 * η) • (1 : Matrix m m ℝ) ≤
        genNystromApprox A Ω Ω - η • (1 : Matrix m m ℝ) ∧
      genNystromApprox A Ω Ω - η • (1 : Matrix m m ℝ) ≤
        A - η • (1 : Matrix m m ℝ) := by
  have hres_le : (η • (1 : Matrix m m ℝ) - (A - genNystromApprox A Ω Ω)).PosSemidef :=
    Matrix.le_iff.mp (hA.sub_genNystromApprox_le_smul_one Ω hη)
  have hres_psd : (A - genNystromApprox A Ω Ω).PosSemidef := hA.posSemidef_sub_genNystromApprox Ω
  constructor
  · rw [Matrix.le_iff]
    have heq : (genNystromApprox A Ω Ω - η • (1 : Matrix m m ℝ)) -
        (A - (2 * η) • (1 : Matrix m m ℝ)) =
        η • (1 : Matrix m m ℝ) - (A - genNystromApprox A Ω Ω) := by
      ext i j; simp; ring
    rw [heq]
    exact hres_le
  · rw [Matrix.le_iff]
    have heq : (A - η • (1 : Matrix m m ℝ)) -
        (genNystromApprox A Ω Ω - η • (1 : Matrix m m ℝ)) =
        A - genNystromApprox A Ω Ω := by
      ext i j; simp
    rw [heq]
    exact hres_psd

end PSDNystrom

/-! ### 2. Tail Eigenvalue Sum and Tail Stable Rank -/

section TailStableRank

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The **tail eigenvalue sum** `∑_{j ≥ idx} λ_j(A)` of a real positive-semidefinite matrix
`A : Matrix m m ℝ` starting at index `idx : Fin (Fintype.card m)` in the nonincreasing eigenvalue
enumeration `hA.isHermitian.eigenvalues₀`. -/
noncomputable def PosSemidef.tailEigenvalueSum {A : Matrix m m ℝ} (hA : A.PosSemidef)
    (idx : Fin (Fintype.card m)) : ℝ :=
  ∑ j : Fin (Fintype.card m), if idx ≤ j then hA.isHermitian.eigenvalues₀ j else 0

/-- Definitional expansion of `Matrix.PosSemidef.tailEigenvalueSum`. -/
theorem PosSemidef.tailEigenvalueSum_def {A : Matrix m m ℝ} (hA : A.PosSemidef)
    (idx : Fin (Fintype.card m)) :
    hA.tailEigenvalueSum idx =
      ∑ j : Fin (Fintype.card m), if idx ≤ j then hA.isHermitian.eigenvalues₀ j else 0 := rfl

/-- `Matrix.PosSemidef.tailEigenvalueSum` is nonnegative. -/
@[simp]
theorem PosSemidef.tailEigenvalueSum_nonneg {A : Matrix m m ℝ} (hA : A.PosSemidef)
    (idx : Fin (Fintype.card m)) : 0 ≤ hA.tailEigenvalueSum idx := by
  rw [PosSemidef.tailEigenvalueSum_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact hA.eigenvalues₀_nonneg j
  · exact le_rfl

/-- `Matrix.PosSemidef.tailEigenvalueSum` dominates its leading eigenvalue `λ_{idx}(A)`. -/
theorem PosSemidef.eigenvalues₀_le_tailEigenvalueSum {A : Matrix m m ℝ} (hA : A.PosSemidef)
    (idx : Fin (Fintype.card m)) :
    hA.isHermitian.eigenvalues₀ idx ≤ hA.tailEigenvalueSum idx := by
  rw [PosSemidef.tailEigenvalueSum_def]
  have hle := Finset.single_le_sum
    (f := fun j : Fin (Fintype.card m) ↦ if idx ≤ j then hA.isHermitian.eigenvalues₀ j else 0)
    (fun j _ ↦ by split_ifs; exacts [hA.eigenvalues₀_nonneg j, le_rfl])
    (Finset.mem_univ idx)
  simpa using hle

/-- If `hA.isHermitian.eigenvalues₀ idx = 0`, then `hA.tailEigenvalueSum idx = 0`. -/
theorem PosSemidef.tailEigenvalueSum_eq_zero_of_eigenvalues₀_eq_zero {A : Matrix m m ℝ}
    (hA : A.PosSemidef) {idx : Fin (Fintype.card m)}
    (h0 : hA.isHermitian.eigenvalues₀ idx = 0) :
    hA.tailEigenvalueSum idx = 0 := by
  rw [PosSemidef.tailEigenvalueSum_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hle
  · exact le_antisymm
      ((hA.isHermitian.eigenvalues₀_antitone hle).trans_eq h0) (hA.eigenvalues₀_nonneg j)
  · rfl

/-- `hA.tailEigenvalueSum idx = 0` if and only if `hA.isHermitian.eigenvalues₀ idx = 0`. -/
@[grind =]
theorem PosSemidef.tailEigenvalueSum_eq_zero_iff {A : Matrix m m ℝ} (hA : A.PosSemidef)
    (idx : Fin (Fintype.card m)) :
    hA.tailEigenvalueSum idx = 0 ↔ hA.isHermitian.eigenvalues₀ idx = 0 :=
  ⟨fun h ↦ le_antisymm ((hA.eigenvalues₀_le_tailEigenvalueSum idx).trans_eq h)
    (hA.eigenvalues₀_nonneg idx), hA.tailEigenvalueSum_eq_zero_of_eigenvalues₀_eq_zero⟩

/-- The **tail stable rank** `(λ_{idx}(A))⁻¹ * ∑_{j ≥ idx} λ_j(A)` of a real positive-semidefinite
matrix `A : Matrix m m ℝ` at index `idx : Fin (Fintype.card m)` (taking value `0` when
`λ_{idx}(A) = 0`). -/
noncomputable def PosSemidef.stableRankAt {A : Matrix m m ℝ} (hA : A.PosSemidef)
    (idx : Fin (Fintype.card m)) : ℝ :=
  (hA.isHermitian.eigenvalues₀ idx)⁻¹ * hA.tailEigenvalueSum idx

/-- Definitional expansion of `Matrix.PosSemidef.stableRankAt`. -/
theorem PosSemidef.stableRankAt_def {A : Matrix m m ℝ} (hA : A.PosSemidef)
    (idx : Fin (Fintype.card m)) :
    hA.stableRankAt idx =
      (hA.isHermitian.eigenvalues₀ idx)⁻¹ * hA.tailEigenvalueSum idx := rfl

/-- `Matrix.PosSemidef.stableRankAt` is nonnegative. -/
@[simp]
theorem PosSemidef.stableRankAt_nonneg {A : Matrix m m ℝ} (hA : A.PosSemidef)
    (idx : Fin (Fintype.card m)) : 0 ≤ hA.stableRankAt idx :=
  mul_nonneg (inv_nonneg.mpr (hA.eigenvalues₀_nonneg idx)) (hA.tailEigenvalueSum_nonneg idx)

/-- When `hA.isHermitian.eigenvalues₀ idx = 0`, `hA.stableRankAt idx = 0`. -/
theorem PosSemidef.stableRankAt_eq_zero_of_eigenvalues₀_eq_zero {A : Matrix m m ℝ}
    (hA : A.PosSemidef) {idx : Fin (Fintype.card m)}
    (h0 : hA.isHermitian.eigenvalues₀ idx = 0) :
    hA.stableRankAt idx = 0 := by
  rw [PosSemidef.stableRankAt_def, h0]
  simp

/-- When `0 < hA.isHermitian.eigenvalues₀ idx`, the tail stable rank is at least `1`. -/
theorem PosSemidef.one_le_stableRankAt {A : Matrix m m ℝ} (hA : A.PosSemidef)
    {idx : Fin (Fintype.card m)} (hpos : 0 < hA.isHermitian.eigenvalues₀ idx) :
    1 ≤ hA.stableRankAt idx := by
  rw [PosSemidef.stableRankAt_def]
  calc (1 : ℝ)
      = (hA.isHermitian.eigenvalues₀ idx)⁻¹ * hA.isHermitian.eigenvalues₀ idx :=
          (inv_mul_cancel₀ hpos.ne').symm
    _ ≤ (hA.isHermitian.eigenvalues₀ idx)⁻¹ * hA.tailEigenvalueSum idx :=
          mul_le_mul_of_nonneg_left (hA.eigenvalues₀_le_tailEigenvalueSum idx)
            (inv_nonneg.mpr hpos.le)

/-- Product cancellation `hA.stableRankAt idx * λ_{idx}(A) = hA.tailEigenvalueSum idx` whenever
`0 < λ_{idx}(A)`. -/
theorem PosSemidef.stableRankAt_mul_eigenvalues₀_eq {A : Matrix m m ℝ} (hA : A.PosSemidef)
    {idx : Fin (Fintype.card m)} (hpos : 0 < hA.isHermitian.eigenvalues₀ idx) :
    hA.stableRankAt idx * hA.isHermitian.eigenvalues₀ idx = hA.tailEigenvalueSum idx := by
  rw [PosSemidef.stableRankAt_def, mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul]

end TailStableRank

/-! ### 3. Gaussian Nyström Spectral-Norm Expectation Bounds -/

section GaussianNystromBounds

private lemma continuous_spectralNorm_fin (n : ℕ) :
    Continuous (spectralNorm : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  let φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)

/-- Borel measurability of the symmetric Nyström map
`Ω ↦ genNystromApprox A Ω Ω` on `Matrix (Fin n) (Fin l) ℝ`. -/
@[fun_prop]
theorem measurable_genNystromApprox_self {n l : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ genNystromApprox A Ω Ω) := by
  have htr : Measurable (Matrix.transpose :
      Matrix (Fin n) (Fin l) ℝ → Matrix (Fin l) (Fin n) ℝ) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
  have hAΩ : Measurable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ A * Ω) :=
    (continuous_const.matrix_mul continuous_id).measurable
  have hΩtA : Measurable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ Ωᵀ * A) :=
    TauCeti.measurable_matrix_mul.comp (htr.prodMk measurable_const)
  have hcore : Measurable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ Ωᵀ * A * Ω) :=
    TauCeti.measurable_matrix_mul.comp (hΩtA.prodMk measurable_id)
  have hpinv : Measurable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ (Ωᵀ * A * Ω).pinv) :=
    Matrix.measurable_pinv.comp hcore
  have hleft : Measurable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ (A * Ω) * (Ωᵀ * A * Ω).pinv) :=
    TauCeti.measurable_matrix_mul.comp (hAΩ.prodMk hpinv)
  have hfn : (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ genNystromApprox A Ω Ω) =
      fun Ω ↦ ((A * Ω) * (Ωᵀ * A * Ω).pinv) * (Ωᵀ * A) := by
    funext Ω; simp [genNystromApprox_def, conjTranspose_eq_transpose_of_trivial]
  rw [hfn]
  exact TauCeti.measurable_matrix_mul.comp (hleft.prodMk hΩtA)

/-- Borel measurability of `Ω ↦ spectralNorm (A - genNystromApprox A Ω Ω)` on
`Matrix (Fin n) (Fin l) ℝ`. -/
@[fun_prop]
theorem measurable_spectralNorm_sub_genNystromApprox {n l : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ spectralNorm (A - genNystromApprox A Ω Ω)) := by
  have hsub : Measurable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ A - genNystromApprox A Ω Ω) :=
    Measurable.of_eval_matrix _ fun _ _ ↦
      measurable_const.sub (Matrix.measurable_apply.comp (measurable_genNystromApprox_self A))
  exact (continuous_spectralNorm_fin n).measurable.comp hsub

/-- **Unconditional integrability of the PSD Gaussian Nyström spectral error**: for every
positive-semidefinite `A : Matrix (Fin n) (Fin n) ℝ` and all dimensions `n, l : ℕ`,
`Ω ↦ spectralNorm (A - genNystromApprox A Ω Ω)` is integrable under `stdGaussianMatrix n l`. -/
theorem PosSemidef.integrable_spectralNorm_sub_genNystromApprox {n l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ spectralNorm (A - genNystromApprox A Ω Ω))
      (stdGaussianMatrix n l) := by
  refine (integrable_const (spectralNorm A)).mono'
    (measurable_spectralNorm_sub_genNystromApprox A).aestronglyMeasurable
    (ae_of_all _ fun Ω ↦ ?_)
  rw [Real.norm_of_nonneg (spectralNorm_nonneg _)]
  exact hA.spectralNorm_sub_genNystromApprox_le Ω

private lemma exists_orthogonal_diagonal_antitone {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    let d : Fin n → ℝ :=
      fun j ↦ hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)
    (∀ j, 0 ≤ d j) ∧ Antitone d ∧
      ∃ U : Matrix (Fin n) (Fin n) ℝ, Uᵀ * U = 1 ∧ A = U * diagonal d * Uᵀ := by
  intro d
  refine ⟨fun j ↦ hA.eigenvalues₀_nonneg _,
    fun i j hij ↦ hA.isHermitian.eigenvalues₀_antitone hij, ?_⟩
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let σ : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans e
  let U₀ : Matrix (Fin n) (Fin n) ℝ :=
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let U : Matrix (Fin n) (Fin n) ℝ := U₀.submatrix id σ
  have hU₀_orth : U₀ᵀ * U₀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hU_orth : Uᵀ * U = 1 := by
    ext i j
    have hmul : (Uᵀ * U) i j = (U₀ᵀ * U₀) (σ i) (σ j) := by
      simp [U, Matrix.mul_apply]
    rw [hmul, hU₀_orth]
    simp [Matrix.one_apply, σ.injective.eq_iff]
  have hd_eq : ∀ j : Fin n, d j = hA.isHermitian.eigenvalues (σ j) := fun j ↦
    (hA.isHermitian.eigenvalues_apply_equivOfCardEq
      (Fin.cast (Fintype.card_fin n).symm j)).symm
  have hspec : A = U₀ * diagonal hA.isHermitian.eigenvalues * U₀ᵀ := by
    have h := hA.isHermitian.spectral_theorem
    simpa [U₀, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using h
  refine ⟨U, hU_orth, ?_⟩
  rw [hspec]
  ext a b
  have hL : (U₀ * diagonal hA.isHermitian.eigenvalues * U₀ᵀ) a b =
      ∑ x : Fin n, U₀ a x * hA.isHermitian.eigenvalues x * U₀ b x := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.mul_diagonal, transpose_apply]
  have hR : (U * diagonal d * Uᵀ) a b =
      ∑ j : Fin n, U₀ a (σ j) * hA.isHermitian.eigenvalues (σ j) * U₀ b (σ j) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_diagonal, transpose_apply]
    simp only [U, submatrix_apply, id_eq, hd_eq]
  rw [hL, hR]
  exact (Equiv.sum_comp σ
    (fun x ↦ U₀ a x * hA.isHermitian.eigenvalues x * U₀ b x)).symm

private lemma spectralNorm_diagonal_of_nonneg_antitone {r : ℕ} (hr : 1 ≤ r) {v : Fin r → ℝ}
    (hv_nn : ∀ j, 0 ≤ v j) (hv_anti : Antitone v) :
    spectralNorm (diagonal v) = v ⟨0, hr⟩ := by
  have hc_nn : 0 ≤ v ⟨0, hr⟩ := hv_nn ⟨0, hr⟩
  refine le_antisymm ?_ ?_
  · refine (spectralNorm_le_iff hc_nn).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc_nn (norm_nonneg x))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj_le : v j ≤ v ⟨0, hr⟩ := hv_anti (show (⟨0, hr⟩ : Fin r) ≤ j from Nat.zero_le j.1)
    have hcoord : ((diagonal v).toEuclideanLin x).ofLp j = v j * x.ofLp j := by
      simp [Matrix.toLpLin_apply, mulVec_diagonal]
    rw [hcoord, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hv_nn j) hj_le 2) (sq_nonneg _)
  · let e₀ : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single ⟨0, hr⟩ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have happ : (diagonal v).toEuclideanLin e₀ = v ⟨0, hr⟩ • e₀ := by
      ext j
      have hlhs : ((diagonal v).toEuclideanLin e₀).ofLp j = v j * e₀.ofLp j := by
        simp [Matrix.toLpLin_apply, mulVec_diagonal]
      have hrhs : (v ⟨0, hr⟩ • e₀).ofLp j = v ⟨0, hr⟩ * e₀.ofLp j := rfl
      change ((diagonal v).toEuclideanLin e₀).ofLp j = (v ⟨0, hr⟩ • e₀).ofLp j
      rw [hlhs, hrhs]
      by_cases hj : j = ⟨0, hr⟩
      · subst hj; rfl
      · have h0 : e₀.ofLp j = 0 := by simp [e₀, hj]
        rw [h0, mul_zero, mul_zero]
    have hle := norm_toEuclideanLin_le_spectralNorm (diagonal v) e₀
    rw [happ, norm_smul, Real.norm_of_nonneg hc_nn, he₀_norm, mul_one, mul_one] at hle
    exact hle

private lemma diagonal_sub_genNystromApprox_eq_zero_of_tail_zero {k r p : ℕ}
    {d : Fin (k + r) → ℝ} (hd_nn : ∀ a, 0 ≤ d a) (hd_tail : ∀ j : Fin r, d (Fin.natAdd k j) = 0)
    {Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ}
    (hΩ₁ : (Ω.submatrix (Fin.castAdd r) id * (Ω.submatrix (Fin.castAdd r) id)ᵀ).PosDef) :
    diagonal d - genNystromApprox (diagonal d) Ω Ω = 0 := by
  let s : Fin (k + r) → ℝ := fun a ↦ Real.sqrt (d a)
  let S : Matrix (Fin (k + r)) (Fin (k + r)) ℝ := diagonal s
  have hS_symm : S.IsSymm := isSymm_diagonal s
  have hSS : S * S = diagonal d := by
    rw [diagonal_mul_diagonal]
    congr 1; funext a; exact Real.mul_self_sqrt (hd_nn a)
  have hs_ge : ∀ a : Fin (k + r), k ≤ a.1 → s a = 0 := fun a ha ↦ by
    have ha_eq : a = Fin.natAdd k ⟨a.1 - k, by omega⟩ := Fin.ext (by simp; omega)
    dsimp only [s]
    rw [ha_eq, hd_tail, Real.sqrt_zero]
  let B : Matrix (Fin k) (Fin (k + r)) ℝ :=
    (1 : Matrix (Fin (k + r)) (Fin (k + r)) ℝ).submatrix (Fin.castAdd r) id
  set Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ := Ω.submatrix (Fin.castAdd r) id
  have hBΩ : B * Ω = Ω₁ := by
    ext i col; simp [B, Ω₁, Matrix.mul_apply, Matrix.one_apply]
  have hSBB : S * (Bᵀ * B) = S := by
    change diagonal s * (Bᵀ * B) = diagonal s
    ext a b
    rw [Matrix.diagonal_mul]
    by_cases hab : a = b
    · subst hab
      rw [diagonal_apply_eq]
      by_cases hlt : a.1 < k
      · have hbb : (Bᵀ * B) a a = 1 := by
          simp only [B, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
            mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single ⟨a.1, hlt⟩]
          · simp
          · intro x _ hx; simp [Fin.ext_iff, Fin.val_ne_of_ne hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hbb, mul_one]
      · rw [hs_ge a (not_lt.mp hlt), zero_mul]
    · rw [diagonal_apply_ne _ hab]
      have hbb : (Bᵀ * B) a b = 0 := by
        simp only [B, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
          mul_ite, mul_one, mul_zero]
        exact Finset.sum_eq_zero fun x _ ↦ by
          split_ifs with hxb hxa
          · exact absurd (hxa.symm.trans hxb) hab
          · rfl
          · rfl
      rw [hbb, mul_zero]
  have hSΩ_eq : S * Ω = S * Bᵀ * Ω₁ := by
    rw [← hBΩ, ← Matrix.mul_assoc (S * Bᵀ) B Ω, Matrix.mul_assoc S Bᵀ B, hSBB]
  have hright : Ω₁ * Ω₁.pinv = 1 := (pinv_eq_of_posDef_mul_transpose hΩ₁).2.2.1
  have hmul_S : (S * Ω) * (Ω₁.pinv * B) = S := by
    calc (S * Ω) * (Ω₁.pinv * B)
        = S * Bᵀ * (Ω₁ * Ω₁.pinv) * B := by rw [hSΩ_eq]; simp only [Matrix.mul_assoc]
      _ = S * (Bᵀ * B) := by rw [hright, Matrix.mul_one, Matrix.mul_assoc]
      _ = S := hSBB
  have hproj_le : (S * Ω).complRangeProjector ≤ S.complRangeProjector := by
    simpa only [hmul_S] using complRangeProjector_le_complRangeProjector_mul (S * Ω) (Ω₁.pinv * B)
  have hS_conj : S * (S * Ω).complRangeProjector * S ≤ S * S.complRangeProjector * S := by
    rw [Matrix.le_iff]
    have hdiff : S * S.complRangeProjector * S - S * (S * Ω).complRangeProjector * S =
        S * (S.complRangeProjector - (S * Ω).complRangeProjector) * Sᴴ := by
      rw [conjTranspose_eq_transpose_of_trivial, hS_symm.eq, Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff]
    exact (Matrix.le_iff.mp hproj_le).mul_mul_conjTranspose_same S
  have hS_ann : S * S.complRangeProjector * S = 0 := by
    have h0 : S * S.complRangeProjector = 0 := by
      simpa only [hS_symm.eq] using transpose_mul_complRangeProjector S
    rw [h0, Matrix.zero_mul]
  rw [hS_ann] at hS_conj
  have hres_eq : diagonal d - genNystromApprox (diagonal d) Ω Ω =
      S * (S * Ω).complRangeProjector * S := by
    rw [← hSS]
    exact hS_symm.mul_self_sub_genNystromApprox_eq_mul_complRangeProjector_mul Ω
  have hpsd : 0 ≤ diagonal d - genNystromApprox (diagonal d) Ω Ω :=
    ((PosSemidef.diagonal hd_nn).posSemidef_sub_genNystromApprox Ω).nonneg
  exact le_antisymm (hres_eq ▸ hS_conj) hpsd

private lemma spectralNorm_diagonal_sub_genNystromApprox_le_of_pos {k r p : ℕ} (hr : 1 ≤ r)
    {d : Fin (k + r) → ℝ} (hd_nn : ∀ a, 0 ≤ d a) (hd_anti : Antitone d)
    (hdk_pos : 0 < d (Fin.natAdd k ⟨0, hr⟩))
    {Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ}
    (hΩ₁ : (Ω.submatrix (Fin.castAdd r) id * (Ω.submatrix (Fin.castAdd r) id)ᵀ).PosDef) :
    spectralNorm (diagonal d - genNystromApprox (diagonal d) Ω Ω) ≤
      d (Fin.natAdd k ⟨0, hr⟩) +
        ‖(diagonal (fun j : Fin r ↦ Real.sqrt (d (Fin.natAdd k j))) *
            Ω.submatrix (Fin.natAdd k) id *
            (Ω.submatrix (Fin.castAdd r) id).pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
  let s₁ : Fin k → ℝ := fun i ↦ Real.sqrt (d (Fin.castAdd r i))
  let s₂ : Fin r → ℝ := fun j ↦ Real.sqrt (d (Fin.natAdd k j))
  let S₁ : Matrix (Fin k) (Fin k) ℝ := diagonal s₁
  let S₂ : Matrix (Fin r) (Fin r) ℝ := diagonal s₂
  have hs₁_ne : ∀ i : Fin k, s₁ i ≠ 0 := fun i ↦ by
    have hi_le : Fin.castAdd r i ≤ Fin.natAdd k ⟨0, hr⟩ := by simp [Fin.le_def]
    exact (Real.sqrt_pos.mpr (lt_of_lt_of_le hdk_pos (hd_anti hi_le))).ne'
  have hS₁_inv : S₁ * S₁⁻¹ = 1 := by
    rw [inv_diagonal_eq_diagonal_inv hs₁_ne, diagonal_mul_diagonal]
    have h1 : (fun i : Fin k ↦ s₁ i * (s₁ i)⁻¹) = fun _ ↦ 1 :=
      funext fun i ↦ mul_inv_cancel₀ (hs₁_ne i)
    rw [h1, diagonal_one]
  have hS₁_inv_left : S₁⁻¹ * S₁ = 1 := mul_eq_one_comm.mp hS₁_inv
  let e : Fin k ⊕ Fin r ≃ Fin (k + r) := finSumFinEquiv
  let P_e : Matrix (Fin (k + r)) (Fin k ⊕ Fin r) ℝ :=
    (1 : Matrix (Fin (k + r)) (Fin (k + r)) ℝ).submatrix id e
  have hPe_orth : P_e.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]
    ext x y
    simp [P_e, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff]
  let S_sum : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ := fromBlocks S₁ 0 0 S₂
  have hS_sum_symm : S_sum.IsSymm := by
    rw [IsSymm]
    dsimp only [S_sum, S₁, S₂]
    rw [fromBlocks_transpose, diagonal_transpose, diagonal_transpose, transpose_zero,
      transpose_zero]
  have hdiag_eq : diagonal d = P_e * (S_sum * S_sum) * P_eᵀ := by
    have hSS_sum : S_sum * S_sum =
        fromBlocks (diagonal fun i ↦ d (Fin.castAdd r i)) 0 0
          (diagonal fun j ↦ d (Fin.natAdd k j)) := by
      simp only [S_sum, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        S₁, S₂, diagonal_mul_diagonal]
      congr 2 <;> funext x <;> exact Real.mul_self_sqrt (hd_nn _)
    rw [hSS_sum]
    ext a b
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    have hmul : (P_e * fromBlocks (diagonal fun i ↦ d (Fin.castAdd r i)) 0 0
        (diagonal fun j ↦ d (Fin.natAdd k j)) * P_eᵀ) (e x) (e y) =
        fromBlocks (diagonal fun i ↦ d (Fin.castAdd r i)) 0 0
          (diagonal fun j ↦ d (Fin.natAdd k j)) x y := by
      simp [P_e, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff]
    rw [hmul]
    rcases x with i | j <;> rcases y with i' | j'
    · simp [e, diagonal_apply]
    · rw [fromBlocks_apply₁₂, Matrix.zero_apply,
        diagonal_apply_ne _ (e.injective.ne Sum.inl_ne_inr)]
    · rw [fromBlocks_apply₂₁, Matrix.zero_apply,
        diagonal_apply_ne _ (e.injective.ne Sum.inr_ne_inl)]
    · simp [e, diagonal_apply]
  set Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ := Ω.submatrix (Fin.castAdd r) id
  set Ω₂ : Matrix (Fin r) (Fin (k + p)) ℝ := Ω.submatrix (Fin.natAdd k) id
  have hPe_Ω : P_eᵀ * Ω = fromRows Ω₁ Ω₂ := by
    ext (i | j) col
    · simp only [P_e, Ω₁, e, fromRows_apply_inl, Matrix.mul_apply, transpose_apply,
        submatrix_apply, id_eq, Matrix.one_apply, finSumFinEquiv_apply_left]
      rw [Finset.sum_eq_single (Fin.castAdd r i)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [P_e, Ω₂, e, fromRows_apply_inr, Matrix.mul_apply, transpose_apply,
        submatrix_apply, id_eq, Matrix.one_apply, finSumFinEquiv_apply_right]
      rw [Finset.sum_eq_single (Fin.natAdd k j)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hnorm_eq : spectralNorm (diagonal d - genNystromApprox (diagonal d) Ω Ω) =
      spectralNorm (S_sum * (S_sum * fromRows Ω₁ Ω₂).complRangeProjector * S_sum) := by
    have hsub : diagonal d - genNystromApprox (diagonal d) Ω Ω =
        P_e * (S_sum * S_sum - genNystromApprox (S_sum * S_sum) (fromRows Ω₁ Ω₂)
          (fromRows Ω₁ Ω₂)) * P_eᵀ := by
      conv_lhs => rw [hdiag_eq]
      rw [genNystromApprox_mul_mul_transpose_self, hPe_Ω, ← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [hsub, Matrix.mul_assoc P_e, hPe_orth.spectralNorm_mul_left,
      hPe_orth.spectralNorm_mul_transpose_right,
      hS_sum_symm.mul_self_sub_genNystromApprox_eq_mul_complRangeProjector_mul]
  rw [hnorm_eq]
  set Z : Matrix (Fin k ⊕ Fin r) (Fin (k + p)) ℝ := S_sum * fromRows Ω₁ Ω₂
  have hZ_eq : Z = fromRows (S₁ * Ω₁) (S₂ * Ω₂) := by
    ext (i | j) col <;> simp [Z, S_sum, Matrix.mul_apply]
  have hΩ₁_right : Ω₁ * Ω₁.pinv = 1 := (pinv_eq_of_posDef_mul_transpose hΩ₁).2.2.1
  let G : Matrix (Fin r) (Fin k) ℝ := S₂ * Ω₂ * Ω₁.pinv
  let F : Matrix (Fin r) (Fin k) ℝ := G * S₁⁻¹
  have hZ_mul : Z * (Ω₁.pinv * S₁⁻¹) = fromRows (1 : Matrix (Fin k) (Fin k) ℝ) F := by
    rw [hZ_eq, fromRows_mul]
    congr 1
    · calc (S₁ * Ω₁) * (Ω₁.pinv * S₁⁻¹)
          = S₁ * (Ω₁ * Ω₁.pinv) * S₁⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hΩ₁_right, Matrix.mul_one, hS₁_inv]
    · simp only [F, G, Matrix.mul_assoc]
  have hZ_proj_le : Z.complRangeProjector ≤
      fromBlocks (Fᵀ * F) (-Fᵀ) (-F) (1 : Matrix (Fin r) (Fin r) ℝ) :=
    (complRangeProjector_le_complRangeProjector_mul Z (Ω₁.pinv * S₁⁻¹)).trans
      (hZ_mul ▸ complRangeProjector_fromRows_one_le F)
  have hFS₁ : F * S₁ = G := by
    dsimp only [F]; rw [Matrix.mul_assoc, hS₁_inv_left, Matrix.mul_one]
  set M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ :=
    fromBlocks (Gᵀ * G) (-Gᵀ * S₂) (-Gᵀ * S₂)ᵀ (S₂ * S₂)
  have hconj_eq :
      S_sum * fromBlocks (Fᵀ * F) (-Fᵀ) (-F) (1 : Matrix (Fin r) (Fin r) ℝ) * S_sum = M := by
    have hS₁_symm : S₁ᵀ = S₁ := diagonal_transpose s₁
    have hS₂_symm : S₂ᵀ = S₂ := diagonal_transpose s₂
    have h11 : S₁ * (Fᵀ * F) * S₁ = Gᵀ * G := by
      calc S₁ * (Fᵀ * F) * S₁
          = (F * S₁)ᵀ * (F * S₁) := by
              rw [transpose_mul F S₁, hS₁_symm]; simp only [Matrix.mul_assoc]
        _ = Gᵀ * G := by rw [hFS₁]
    have h12 : S₁ * (-Fᵀ) * S₂ = -Gᵀ * S₂ := by
      calc S₁ * (-Fᵀ) * S₂
          = -(F * S₁)ᵀ * S₂ := by
              rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, transpose_mul F S₁, hS₁_symm]
        _ = -Gᵀ * S₂ := by rw [hFS₁]
    have h21 : S₂ * (-F) * S₁ = (-Gᵀ * S₂)ᵀ := by
      calc S₂ * (-F) * S₁
          = -S₂ * (F * S₁) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = (-Gᵀ * S₂)ᵀ := by
              rw [hFS₁, transpose_mul, transpose_neg, transpose_transpose, hS₂_symm,
                Matrix.mul_neg, Matrix.neg_mul]
    simp only [S_sum, M, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one, h11, h12, h21]
  have hR_le_M : S_sum * Z.complRangeProjector * S_sum ≤ M := by
    rw [← hconj_eq, Matrix.le_iff]
    have hdiff : S_sum * fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 * S_sum -
          S_sum * Z.complRangeProjector * S_sum =
        S_sum * (fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 - Z.complRangeProjector) * S_sumᴴ := by
      rw [conjTranspose_eq_transpose_of_trivial, hS_sum_symm.eq, Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff]
    exact (Matrix.le_iff.mp hZ_proj_le).mul_mul_conjTranspose_same S_sum
  have hR_psd : (S_sum * Z.complRangeProjector * S_sum).PosSemidef := by
    have hS_conj : S_sumᴴ = S_sum := by rw [conjTranspose_eq_transpose_of_trivial, hS_sum_symm.eq]
    simpa only [hS_conj] using (posSemidef_complRangeProjector Z).mul_mul_conjTranspose_same S_sum
  have hM_psd : M.PosSemidef := by
    have hfac : M = fromRows (-Gᵀ) S₂ * (fromRows (-Gᵀ) S₂)ᴴ := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_fromRows, fromRows_mul_fromCols]
      simp [M, S₂, diagonal_transpose]
    rw [hfac]
    exact posSemidef_self_mul_conjTranspose _
  obtain ⟨_, _, hM_max_le⟩ := hM_psd.maxEigenvalue_fromBlocks_le_add
  have hspec_le :
      spectralNorm (S_sum * Z.complRangeProjector * S_sum) ≤
        spectralNorm (Gᵀ * G) + spectralNorm (S₂ * S₂) := by
    rw [spectralNorm_def, ← hR_psd.maxEigenvalue_eq_l2_opNorm]
    refine (hR_psd.isHermitian.isSymm.maxEigenvalue_le_of_le hM_psd.isHermitian.isSymm
      hR_le_M).trans ?_
    refine hM_max_le.trans_eq ?_
    change (hM_psd.submatrix Sum.inl).isHermitian.isSymm.maxEigenvalue +
        (hM_psd.submatrix Sum.inr).isHermitian.isSymm.maxEigenvalue = _
    rw [(hM_psd.submatrix Sum.inl).maxEigenvalue_eq_l2_opNorm,
      (hM_psd.submatrix Sum.inr).maxEigenvalue_eq_l2_opNorm]
    rfl
  have hS₂sq_eq : S₂ * S₂ = diagonal (fun j : Fin r ↦ d (Fin.natAdd k j)) := by
    rw [diagonal_mul_diagonal]
    congr 1; funext j; exact Real.mul_self_sqrt (hd_nn _)
  have hS₂sq_norm : spectralNorm (S₂ * S₂) = d (Fin.natAdd k ⟨0, hr⟩) := by
    rw [hS₂sq_eq]
    exact spectralNorm_diagonal_of_nonneg_antitone hr (fun j ↦ hd_nn _)
      (fun a b hab ↦ hd_anti (Nat.add_le_add_left hab k))
  rw [spectralNorm_transpose_mul_self, hS₂sq_norm] at hspec_le
  have hG_eq : spectralNorm G =
      ‖(diagonal (fun j : Fin r ↦ Real.sqrt (d (Fin.natAdd k j))) *
          Ω₂ * Ω₁.pinv).toEuclideanLin.toContinuousLinearMap‖ := rfl
  linarith [hG_eq ▸ hspec_le]

/-- **General `(k, p)` Gaussian Nyström spectral-norm expectation bound**
(Halko–Martinsson–Tropp / Tropp–Yurtsever–Udell–Cevher / Martinsson–Tropp §14): for any real
positive-semidefinite matrix `A : Matrix (Fin n) (Fin n) ℝ`, `2 ≤ p`, `hk : k < n`, and
`Ω ~ stdGaussianMatrix n (k + p)`,
`𝔼[spectralNorm (A - genNystromApprox A Ω Ω)] ≤ λ_k(A) +
  (√(k / (p - 1)) * √(λ_k(A)) + (e * √(k + p) / p) * √(∑_{j ≥ k} λ_j(A))) ^ 2`. -/
theorem PosSemidef.integral_spectralNorm_sub_genNystromApprox_le {n k p : ℕ} (hp : 2 ≤ p)
    (hk : k < n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ, spectralNorm (A - genNystromApprox A Ω Ω)
        ∂(stdGaussianMatrix n (k + p)) ≤
      hA.isHermitian.eigenvalues₀ ⟨k, (Fintype.card_fin n).symm ▸ hk⟩ +
        (Real.sqrt ((k : ℝ) / ((p : ℝ) - 1)) *
            Real.sqrt (hA.isHermitian.eigenvalues₀ ⟨k, (Fintype.card_fin n).symm ▸ hk⟩) +
          (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / (p : ℝ)) *
            Real.sqrt (hA.tailEigenvalueSum ⟨k, (Fintype.card_fin n).symm ▸ hk⟩)) ^ 2 := by
  obtain ⟨r, hr, rfl⟩ : ∃ r, 1 ≤ r ∧ n = k + r := ⟨n - k, by omega, by omega⟩
  let d : Fin (k + r) → ℝ :=
    fun j ↦ hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin (k + r)).symm j)
  obtain ⟨hd_nn, hd_anti, U, hU_orth, hA_diag⟩ := exists_orthogonal_diagonal_antitone hA
  have hU_col : U.IsOrthonormalCols := isOrthonormalCols_iff.mpr hU_orth
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.mp hU_orth
  have hmp := measurePreserving_mul_left_stdGaussianMatrix (n := k + p) (Q := Uᵀ)
    (by simpa only [transpose_transpose] using hUU)
  have hint_diag :
      ∫ Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ, spectralNorm (A - genNystromApprox A Ω Ω)
          ∂(stdGaussianMatrix (k + r) (k + p)) =
        ∫ Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ,
          spectralNorm (diagonal d - genNystromApprox (diagonal d) Ω Ω)
          ∂(stdGaussianMatrix (k + r) (k + p)) := by
    have hpt : ∀ Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ,
        spectralNorm (A - genNystromApprox A Ω Ω) =
          spectralNorm (diagonal d - genNystromApprox (diagonal d) (Uᵀ * Ω) (Uᵀ * Ω)) := fun Ω ↦ by
      have hsub : A - genNystromApprox A Ω Ω =
          U * (diagonal d - genNystromApprox (diagonal d) (Uᵀ * Ω) (Uᵀ * Ω)) * Uᵀ := by
        conv_lhs => rw [hA_diag]
        change U * diagonal d * Uᵀ - genNystromApprox (U * diagonal d * Uᵀ) Ω Ω = _
        rw [genNystromApprox_mul_mul_transpose_self, ← Matrix.sub_mul, ← Matrix.mul_sub]
      rw [hsub, Matrix.mul_assoc U, hU_col.spectralNorm_mul_left,
        hU_col.spectralNorm_mul_transpose_right]
    simp_rw [hpt]
    have him := integral_map (μ := stdGaussianMatrix (k + r) (k + p))
      hmp.measurable.aemeasurable
      (measurable_spectralNorm_sub_genNystromApprox (diagonal d)).aestronglyMeasurable
    rw [hmp.map_eq] at him
    exact him.symm
  rw [hint_diag]
  have hdk_eq : d (Fin.natAdd k ⟨0, hr⟩) =
      hA.isHermitian.eigenvalues₀ ⟨k, (Fintype.card_fin (k + r)).symm ▸ hk⟩ := rfl
  have htail_eq : (∑ j : Fin r, d (Fin.natAdd k j)) =
      hA.tailEigenvalueSum ⟨k, (Fintype.card_fin (k + r)).symm ▸ hk⟩ := by
    rw [PosSemidef.tailEigenvalueSum_def]
    have h1 := (Fintype.sum_equiv (finCongr (Fintype.card_fin (k + r)).symm)
      (fun a : Fin (k + r) ↦ if k ≤ a.1 then d a else 0)
      (fun x : Fin (Fintype.card (Fin (k + r))) ↦
        if (⟨k, (Fintype.card_fin (k + r)).symm ▸ hk⟩ :
          Fin (Fintype.card (Fin (k + r)))) ≤ x
        then hA.isHermitian.eigenvalues₀ x else 0)
      (fun a ↦ by simp [d, Fin.le_def])).symm
    rw [h1, ← Fintype.sum_equiv finSumFinEquiv
      (fun s : Fin k ⊕ Fin r ↦ if k ≤ (finSumFinEquiv s).1 then d (finSumFinEquiv s) else 0)
      (fun a : Fin (k + r) ↦ if k ≤ a.1 then d a else 0) (fun _ ↦ rfl), Fintype.sum_sum_type]
    have hleft0 : (∑ x : Fin k,
        if k ≤ (finSumFinEquiv (Sum.inl x : Fin k ⊕ Fin r)).1 then
          d (finSumFinEquiv (Sum.inl x : Fin k ⊕ Fin r)) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [Nat.not_le.mpr x.2]
    have hright : (∑ j : Fin r,
        if k ≤ (finSumFinEquiv (Sum.inr j : Fin k ⊕ Fin r)).1 then
          d (finSumFinEquiv (Sum.inr j : Fin k ⊕ Fin r)) else 0) =
        ∑ j : Fin r, d (Fin.natAdd k j) :=
      Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hleft0, zero_add, hright]
  have hae_pd : ∀ᵐ Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ
      ∂(stdGaussianMatrix (k + r) (k + p)),
      (Ω.submatrix (Fin.castAdd r) id * (Ω.submatrix (Fin.castAdd r) id)ᵀ).PosDef := by
    have hmp_fst := measurePreserving_fst.comp
      (measurePreserving_splitRows_stdGaussianMatrix k r (k + p))
    exact hmp_fst.quasiMeasurePreserving.ae
      (ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := k + p) (Nat.le_add_right k p))
  rcases eq_or_lt_of_le (hd_nn (Fin.natAdd k ⟨0, hr⟩)) with hdk0 | hdk_pos
  · have hd_tail : ∀ j : Fin r, d (Fin.natAdd k j) = 0 := fun j ↦
      le_antisymm ((hd_anti (by simp [Fin.le_def])).trans_eq hdk0.symm) (hd_nn _)
    have hae_zero : ∀ᵐ Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ
        ∂(stdGaussianMatrix (k + r) (k + p)),
        spectralNorm (diagonal d - genNystromApprox (diagonal d) Ω Ω) = 0 := by
      filter_upwards [hae_pd] with Ω hΩ₁
      rw [diagonal_sub_genNystromApprox_eq_zero_of_tail_zero hd_nn hd_tail hΩ₁, spectralNorm_zero]
    rw [integral_eq_zero_of_ae hae_zero]
    exact add_nonneg (hA.eigenvalues₀_nonneg _) (sq_nonneg _)
  · let S₂ : Matrix (Fin r) (Fin r) ℝ :=
      diagonal fun j : Fin r ↦ Real.sqrt (d (Fin.natAdd k j))
    have hint_lhs := (PosSemidef.diagonal hd_nn).integrable_spectralNorm_sub_genNystromApprox
      (l := k + p)
    have hint_sq := integrable_opNorm_mul_mul_pinv_sq_splitRows (k := k) hp S₂
    have hint_rhs : Integrable (fun Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ ↦
        d (Fin.natAdd k ⟨0, hr⟩) +
          ‖(S₂ * Ω.submatrix (Fin.natAdd k) id *
            (Ω.submatrix (Fin.castAdd r) id).pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2)
        (stdGaussianMatrix (k + r) (k + p)) :=
      (integrable_const _).add hint_sq
    have hae_le : ∀ᵐ Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ
        ∂(stdGaussianMatrix (k + r) (k + p)),
        spectralNorm (diagonal d - genNystromApprox (diagonal d) Ω Ω) ≤
          d (Fin.natAdd k ⟨0, hr⟩) +
            ‖(S₂ * Ω.submatrix (Fin.natAdd k) id *
              (Ω.submatrix (Fin.castAdd r) id).pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
      filter_upwards [hae_pd] with Ω hΩ₁
      exact spectralNorm_diagonal_sub_genNystromApprox_le_of_pos hr hd_nn hd_anti hdk_pos hΩ₁
    have hS₂_op : ‖S₂.toEuclideanLin.toContinuousLinearMap‖ =
        Real.sqrt (d (Fin.natAdd k ⟨0, hr⟩)) := by
      rw [← spectralNorm_def]
      exact spectralNorm_diagonal_of_nonneg_antitone hr (fun _ ↦ Real.sqrt_nonneg _)
        (fun a b hab ↦ Real.sqrt_le_sqrt (hd_anti (Nat.add_le_add_left hab k)))
    have hS₂_tr : (S₂ᵀ * S₂).trace = ∑ j : Fin r, d (Fin.natAdd k j) := by
      rw [diagonal_transpose, diagonal_mul_diagonal, trace_diagonal]
      exact Finset.sum_congr rfl fun j _ ↦ Real.mul_self_sqrt (hd_nn _)
    calc ∫ Ω, spectralNorm (diagonal d - genNystromApprox (diagonal d) Ω Ω)
            ∂(stdGaussianMatrix (k + r) (k + p))
        ≤ ∫ Ω, (d (Fin.natAdd k ⟨0, hr⟩) +
            ‖(S₂ * Ω.submatrix (Fin.natAdd k) id *
              (Ω.submatrix (Fin.castAdd r) id).pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2)
            ∂(stdGaussianMatrix (k + r) (k + p)) :=
          integral_mono_ae hint_lhs hint_rhs hae_le
      _ = d (Fin.natAdd k ⟨0, hr⟩) +
            ∫ Ω, ‖(S₂ * Ω.submatrix (Fin.natAdd k) id *
              (Ω.submatrix (Fin.castAdd r) id).pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2
              ∂(stdGaussianMatrix (k + r) (k + p)) := by
          rw [integral_add (integrable_const _) hint_sq, integral_const, probReal_univ, one_smul]
      _ ≤ hA.isHermitian.eigenvalues₀ ⟨k, (Fintype.card_fin (k + r)).symm ▸ hk⟩ +
            (Real.sqrt ((k : ℝ) / ((p : ℝ) - 1)) *
                Real.sqrt (hA.isHermitian.eigenvalues₀
                  ⟨k, (Fintype.card_fin (k + r)).symm ▸ hk⟩) +
              (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / (p : ℝ)) *
                Real.sqrt (hA.tailEigenvalueSum
                  ⟨k, (Fintype.card_fin (k + r)).symm ▸ hk⟩)) ^ 2 := by
          have hhmt := integral_opNorm_mul_mul_pinv_sq_splitRows_le (k := k) hp S₂
          rw [hS₂_op, hS₂_tr, hdk_eq, htail_eq] at hhmt
          linarith [hdk_eq]

/-- **Frangella–Tropp–Udell Corollary 2.3 (additive tail-trace form)**: for any real
positive-semidefinite matrix `A : Matrix (Fin n) (Fin n) ℝ`, `2 ≤ p`, `p ≤ n`, and Gaussian sketch
`Ω ~ stdGaussianMatrix n (2 * p - 1)`,
`𝔼[spectralNorm (A - genNystromApprox A Ω Ω)] ≤
  3 * λ_{p-1}(A) + (4 * e^2 / p) * ∑_{j ≥ p-1} λ_j(A)`. -/
theorem PosSemidef.integral_spectralNorm_sub_genNystromApprox_two_mul_sub_one_le {n p : ℕ}
    (hp : 2 ≤ p) (hp_le : p ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∫ Ω : Matrix (Fin n) (Fin (2 * p - 1)) ℝ, spectralNorm (A - genNystromApprox A Ω Ω)
        ∂(stdGaussianMatrix n (2 * p - 1)) ≤
      3 * hA.isHermitian.eigenvalues₀ ⟨p - 1, by rw [Fintype.card_fin]; omega⟩ +
        (4 * Real.exp 1 ^ 2 / (p : ℝ)) *
          hA.tailEigenvalueSum ⟨p - 1, by rw [Fintype.card_fin]; omega⟩ := by
  have hk_lt : p - 1 < n := by omega
  have hkp : 2 * p - 1 = (p - 1) + p := by omega
  rw [hkp]
  set idx : Fin (Fintype.card (Fin n)) := ⟨p - 1, (Fintype.card_fin n).symm ▸ hk_lt⟩
  set lam := hA.isHermitian.eigenvalues₀ idx
  set tau := hA.tailEigenvalueSum idx
  have hlam_nn : 0 ≤ lam := hA.eigenvalues₀_nonneg idx
  have htau_nn : 0 ≤ tau := hA.tailEigenvalueSum_nonneg idx
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_pos : (0 : ℝ) < p := by linarith
  have hkR : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
  have hgen := hA.integral_spectralNorm_sub_genNystromApprox_le hp hk_lt
  refine hgen.trans ?_
  change lam + (Real.sqrt (((p - 1 : ℕ) : ℝ) / ((p : ℝ) - 1)) * Real.sqrt lam +
      (Real.exp 1 * Real.sqrt (((p - 1 : ℕ) : ℝ) + p) / (p : ℝ)) * Real.sqrt tau) ^ 2 ≤
    3 * lam + (4 * Real.exp 1 ^ 2 / (p : ℝ)) * tau
  rw [hkR, div_self hp1_pos.ne', Real.sqrt_one, one_mul]
  set b : ℝ := (Real.exp 1 * Real.sqrt ((p : ℝ) - 1 + p) / (p : ℝ)) * Real.sqrt tau
  have hsq2 : (Real.sqrt lam + b) ^ 2 ≤ 2 * (Real.sqrt lam) ^ 2 + 2 * b ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt lam - b)]
  have hb_sq : 2 * b ^ 2 ≤ (4 * Real.exp 1 ^ 2 / (p : ℝ)) * tau := by
    have h2p_nn : 0 ≤ (p : ℝ) - 1 + p := by linarith
    have hb_eq : 2 * b ^ 2 =
        (2 * Real.exp 1 ^ 2 * ((p : ℝ) - 1 + p) / (p : ℝ) ^ 2) * tau := by
      simp only [b, mul_pow, div_pow]
      rw [Real.sq_sqrt h2p_nn, Real.sq_sqrt htau_nn]
      ring
    have hcoeff_le :
        2 * Real.exp 1 ^ 2 * ((p : ℝ) - 1 + p) / (p : ℝ) ^ 2 ≤
          4 * Real.exp 1 ^ 2 / (p : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hp_pos 2) hp_pos]
      nlinarith [sq_nonneg (Real.exp 1)]
    rw [hb_eq]
    exact mul_le_mul_of_nonneg_right hcoeff_le htau_nn
  rw [Real.sq_sqrt hlam_nn] at hsq2
  linarith

/-- **Frangella–Tropp–Udell Corollary 2.3 (tail-stable-rank form)**: unconditionally for every real
positive-semidefinite matrix `A : Matrix (Fin n) (Fin n) ℝ`, `2 ≤ p`, `p ≤ n`, and
`Ω ~ stdGaussianMatrix n (2 * p - 1)`,
`𝔼[spectralNorm (A - genNystromApprox A Ω Ω)] ≤
  (3 + (4 * e^2 / p) * hA.stableRankAt (p - 1)) * λ_{p-1}(A)`. -/
theorem PosSemidef.integral_spectralNorm_sub_genNystromApprox_le_stableRankAt {n p : ℕ}
    (hp : 2 ≤ p) (hp_le : p ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∫ Ω : Matrix (Fin n) (Fin (2 * p - 1)) ℝ, spectralNorm (A - genNystromApprox A Ω Ω)
        ∂(stdGaussianMatrix n (2 * p - 1)) ≤
      (3 + (4 * Real.exp 1 ^ 2 / (p : ℝ)) *
          hA.stableRankAt ⟨p - 1, by rw [Fintype.card_fin]; omega⟩) *
        hA.isHermitian.eigenvalues₀ ⟨p - 1, by rw [Fintype.card_fin]; omega⟩ := by
  set idx : Fin (Fintype.card (Fin n)) := ⟨p - 1, by rw [Fintype.card_fin]; omega⟩
  have hadd := hA.integral_spectralNorm_sub_genNystromApprox_two_mul_sub_one_le hp hp_le
  rcases eq_or_lt_of_le (hA.eigenvalues₀_nonneg idx) with h0 | hpos
  · have htau0 : hA.tailEigenvalueSum idx = 0 :=
      hA.tailEigenvalueSum_eq_zero_of_eigenvalues₀_eq_zero h0.symm
    refine hadd.trans ?_
    change 3 * hA.isHermitian.eigenvalues₀ idx +
        (4 * Real.exp 1 ^ 2 / (p : ℝ)) * hA.tailEigenvalueSum idx ≤ _
    rw [← h0, htau0]
    simp
  · refine hadd.trans_eq ?_
    change 3 * hA.isHermitian.eigenvalues₀ idx +
        (4 * Real.exp 1 ^ 2 / (p : ℝ)) * hA.tailEigenvalueSum idx = _
    rw [add_mul, mul_assoc, hA.stableRankAt_mul_eigenvalues₀_eq hpos]

end GaussianNystromBounds

/-! ### 4. Concrete Non-Vacuity Witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- **Concrete non-diagonal `3 × 3` positive-semidefinite Nyström witness (`p = 2`)**: on the
non-diagonal symmetric positive-semidefinite matrix `A = Q * diag(4, 2, 1) * Qᵀ` with
`A 0 1 = 24 / 25 ≠ 0`:
1. `λ_1(A) = 2`, `tailEigenvalueSum A 1 = 3`, and `stableRankAt A 1 = 3 / 2 > 1`;
2. for the rank-`1` sketch `Ω₀ = (3/5, 4/5, 0)ᵀ`, `genNystromApprox A Ω₀ Ω₀ ≠ 0`,
   `genNystromApprox A Ω₀ Ω₀ ≠ A`, `0 ≤ genNystromApprox A Ω₀ Ω₀ ≤ A`, and the shifted Loewner
   sandwich holds at `η = spectralNorm (A - genNystromApprox A Ω₀ Ω₀)`;
3. for `Ω ~ stdGaussianMatrix 3 3` (`p = 2`, `2 * p - 1 = 3`),
   `𝔼[spectralNorm (A - genNystromApprox A Ω Ω)] ≤ 6 + 6 * e^2`. -/
theorem exists_randomizedNystrom_witness_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.PosSemidef) (Ω₀ : Matrix (Fin 3) (Fin 1) ℝ),
      A 0 1 ≠ 0 ∧
      hA.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 2 ∧
      hA.tailEigenvalueSum ⟨1, by decide⟩ = 3 ∧
      hA.stableRankAt ⟨1, by decide⟩ = 3 / 2 ∧
      1 < hA.stableRankAt ⟨1, by decide⟩ ∧
      genNystromApprox A Ω₀ Ω₀ ≠ 0 ∧
      genNystromApprox A Ω₀ Ω₀ ≠ A ∧
      (0 ≤ genNystromApprox A Ω₀ Ω₀ ∧ genNystromApprox A Ω₀ Ω₀ ≤ A) ∧
      (A - (3 * spectralNorm (A - genNystromApprox A Ω₀ Ω₀)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤
          genNystromApprox A Ω₀ Ω₀ -
            (2 * spectralNorm (A - genNystromApprox A Ω₀ Ω₀)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
        genNystromApprox A Ω₀ Ω₀ -
            (2 * spectralNorm (A - genNystromApprox A Ω₀ Ω₀)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤
          A - spectralNorm (A - genNystromApprox A Ω₀ Ω₀) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      (∫ Ω : Matrix (Fin 3) (Fin 3) ℝ, spectralNorm (A - genNystromApprox A Ω Ω)
          ∂(stdGaussianMatrix 3 3) ≤ 6 + 6 * Real.exp 1 ^ 2) := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3 / 5
    | 0, 1 => -4 / 5
    | 1, 0 => 4 / 5
    | 1, 1 => 3 / 5
    | 2, 2 => 1
    | _, _ => 0
  let d : Fin 3 → ℝ := ![4, 2, 1]
  let D : Matrix (Fin 3) (Fin 3) ℝ := diagonal d
  let A : Matrix (Fin 3) (Fin 3) ℝ := Q * D * Qᵀ
  let Ω₀ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦
    match i with
    | 0 => 3 / 5
    | 1 => 4 / 5
    | 2 => 0
  have hQQ : Q * Qᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;> norm_num
  have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQQ
  have hD_psd : D.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num [d]
  have hA : A.PosSemidef := by
    have hconj : A = Q * D * Qᴴ := by rw [conjTranspose_eq_transpose_of_trivial]
    rw [hconj]
    exact hD_psd.mul_mul_conjTranspose_same Q
  have hA01 : A 0 1 ≠ 0 := by
    simp [A, Q, D, d, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]; norm_num
  have hd_anti : Antitone d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢; norm_num
  have hchar : A.charpoly = D.charpoly := by
    calc A.charpoly = (Q * (D * Qᵀ)).charpoly := by simp only [A, Matrix.mul_assoc]
      _ = (D * Qᵀ * Q).charpoly := by rw [Matrix.charpoly_mul_comm, Matrix.mul_assoc]
      _ = D.charpoly := by rw [Matrix.mul_assoc, hQtQ, Matrix.mul_one]
  have heig_eq : hA.isHermitian.eigenvalues₀ = hD_psd.isHermitian.eigenvalues₀ :=
    hA.isHermitian.eigenvalues₀_eq_of_charpoly_eq hD_psd.isHermitian hchar
  have heig_val : ∀ idx : Fin (Fintype.card (Fin 3)),
      hA.isHermitian.eigenvalues₀ idx = d (Fin.cast (Fintype.card_fin 3) idx) := fun idx ↦ by
    rw [heig_eq]
    exact IsHermitian.eigenvalues₀_diagonal_of_antitone (𝕜 := ℝ) hd_anti idx
  have heig1 : hA.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 2 := by
    rw [heig_val]; rfl
  have htail1 : hA.tailEigenvalueSum ⟨1, by decide⟩ = 3 := by
    rw [PosSemidef.tailEigenvalueSum_def]
    simp_rw [heig_val]
    have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    rw [← Fin.sum_congr' _ hcard.symm, Fin.sum_univ_three]
    simp [d, Fin.le_def]; norm_num
  have hsr1 : hA.stableRankAt ⟨1, by decide⟩ = 3 / 2 := by
    rw [PosSemidef.stableRankAt_def, heig1, htail1]; norm_num
  have hQtΩ₀ : Qᵀ * Ω₀ = Matrix.of (fun i _ ↦ if i = 0 then (1 : ℝ) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Ω₀, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;> norm_num
  let E₁ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  have hcore_pinv : (E₁ᴴ * D * E₁).pinv = Matrix.of (fun _ _ : Fin 1 ↦ (4⁻¹ : ℝ)) := by
    have hcore : E₁ᴴ * D * E₁ = Matrix.of (fun _ _ : Fin 1 ↦ (4 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j
      simp [E₁, D, d, Matrix.mul_apply, Function.swap]
    rw [hcore, pinv_unique]
    ext i j; fin_cases i; fin_cases j; simp
  have hD_nystrom : genNystromApprox D E₁ E₁ =
      Matrix.of (fun i j : Fin 3 ↦ if i = 0 ∧ j = 0 then (4 : ℝ) else 0) := by
    rw [genNystromApprox_def, hcore_pinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E₁, D, d, Matrix.mul_apply, Function.swap]
  have hA_nystrom : genNystromApprox A Ω₀ Ω₀ =
      Q * Matrix.of (fun i j : Fin 3 ↦ if i = 0 ∧ j = 0 then (4 : ℝ) else 0) * Qᵀ := by
    dsimp only [A]
    rw [genNystromApprox_mul_mul_transpose_self, show Qᵀ * Ω₀ = E₁ from hQtΩ₀, hD_nystrom]
  have hnystrom_ne0 : genNystromApprox A Ω₀ Ω₀ ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    rw [hA_nystrom] at h00
    simp [Q, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] at h00
  have hnystrom_neA : genNystromApprox A Ω₀ Ω₀ ≠ A := fun heq ↦ by
    have h22 := congrFun (congrFun heq 2) 2
    rw [hA_nystrom] at h22
    simp [A, Q, D, d, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] at h22
  have hint_bound : ∫ Ω : Matrix (Fin 3) (Fin 3) ℝ, spectralNorm (A - genNystromApprox A Ω Ω)
      ∂(stdGaussianMatrix 3 3) ≤ 6 + 6 * Real.exp 1 ^ 2 := by
    have hftu := hA.integral_spectralNorm_sub_genNystromApprox_le_stableRankAt
      (p := 2) (by decide) (by decide)
    have hidx : (⟨2 - 1, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin 3))) =
        ⟨1, by decide⟩ := rfl
    rw [hidx, hsr1, heig1] at hftu
    refine hftu.trans_eq ?_
    push_cast; ring
  exact ⟨A, hA, Ω₀, hA01, heig1, htail1, hsr1, by linarith, hnystrom_ne0, hnystrom_neA,
    hA.nonneg_and_genNystromApprox_le Ω₀,
    hA.shifted_genNystromApprox_loewner_bounds Ω₀ le_rfl, hint_bound⟩

/-- **Strictly rectangular `4 × 3` positive-semidefinite Nyström witness (`n = 4, p = 2`)**: for
`A = diag(8, 4, 2, 1) : Matrix (Fin 4) (Fin 4) ℝ`, `λ_1(A) = 4`, `tailEigenvalueSum A 1 = 7`,
`stableRankAt A 1 = 7 / 4`, and for the rectangular Gaussian sketch
`Ω ~ stdGaussianMatrix 4 3` (`2 * p - 1 = 3 < 4`),
`𝔼[spectralNorm (A - genNystromApprox A Ω Ω)] ≤ 12 + 14 * e^2`. -/
theorem exists_randomizedNystrom_witness_fin_four :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.PosSemidef),
      hA.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 4 ∧
      hA.tailEigenvalueSum ⟨1, by decide⟩ = 7 ∧
      hA.stableRankAt ⟨1, by decide⟩ = 7 / 4 ∧
      (∫ Ω : Matrix (Fin 4) (Fin 3) ℝ, spectralNorm (A - genNystromApprox A Ω Ω)
          ∂(stdGaussianMatrix 4 3) ≤ 12 + 14 * Real.exp 1 ^ 2) := by
  let d : Fin 4 → ℝ := ![8, 4, 2, 1]
  let A : Matrix (Fin 4) (Fin 4) ℝ := diagonal d
  have hA : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num [d]
  have hd_anti : Antitone d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢ <;> norm_num
  have heig_val : ∀ idx : Fin (Fintype.card (Fin 4)),
      hA.isHermitian.eigenvalues₀ idx = d (Fin.cast (Fintype.card_fin 4) idx) :=
    IsHermitian.eigenvalues₀_diagonal_of_antitone (𝕜 := ℝ) hd_anti
  have heig1 : hA.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 4 := by
    rw [heig_val]; rfl
  have htail1 : hA.tailEigenvalueSum ⟨1, by decide⟩ = 7 := by
    rw [PosSemidef.tailEigenvalueSum_def]
    simp_rw [heig_val]
    have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
    rw [← Fin.sum_congr' _ hcard.symm, Fin.sum_univ_four]
    simp [d, Fin.le_def]; norm_num
  have hsr1 : hA.stableRankAt ⟨1, by decide⟩ = 7 / 4 := by
    rw [PosSemidef.stableRankAt_def, heig1, htail1]; norm_num
  have hint_bound : ∫ Ω : Matrix (Fin 4) (Fin 3) ℝ, spectralNorm (A - genNystromApprox A Ω Ω)
      ∂(stdGaussianMatrix 4 3) ≤ 12 + 14 * Real.exp 1 ^ 2 := by
    have hftu := hA.integral_spectralNorm_sub_genNystromApprox_le_stableRankAt
      (p := 2) (by decide) (by decide)
    have hidx : (⟨2 - 1, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin 4))) =
        ⟨1, by decide⟩ := rfl
    rw [hidx, hsr1, heig1] at hftu
    refine hftu.trans_eq ?_
    push_cast; ring
  exact ⟨A, hA, heig1, htail1, hsr1, hint_bound⟩

end Witnesses

end Matrix

