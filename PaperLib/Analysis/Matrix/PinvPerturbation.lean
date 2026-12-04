module

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Topology.Instances.Matrix

/-!
# Moore–Penrose Pseudoinverse Bridges, Frobenius Least Squares, and Stewart Continuity

Analytic, operator-theoretic, variational, and perturbation theory of the rectangular Moore–Penrose
pseudoinverse `Matrix.pinv`, connecting `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse` with
`PaperLib.Analysis.Matrix.SpectralPseudoinverse` and
`TauCeti.Analysis.Matrix.CovariancePseudoInverse`:

1. **Star-ordered field scaling, normal-equation, and transpose-Gram formulas**: scalar
   homogeneity `(c • A).pinv = c⁻¹ • A.pinv`, transpose equivariance under `[TrivialStar R]`,
   normal-equation identities `A.pinv * A * Aᴴ = Aᴴ`, `A * Aᴴ * A.pinvᴴ = A`, and
   `A.pinvᴴ * Aᴴ * A = A`, and the Hermitian Gram reductions `A.pinv = Aᴴ * (A * Aᴴ).pinv` and
   `A.pinv = (Aᴴ * A).pinv * Aᴴ` (with `[TrivialStar R]` specializations).
2. **Spectral, Euclidean-operator, orthogonal-projector, covariance, and trace bridges** over
   `[RCLike 𝕜]`: identification of `A.pinv.toEuclideanLin` with
   `A.toEuclideanLin.moorePenroseInverse`, of `(A * A.pinv).toEuclideanLin` and
   `(A.pinv * A).toEuclideanLin` with `Submodule.starProjection`, of `A.pinv` with
   `A.hermitianPseudoInverse` for Hermitian `A` and `A.covariancePseudoInverse` for real
   positive-semidefinite `A`, and `(A * A.pinv).trace = (A.pinv * A).trace = (A.rank : 𝕜)`.
3. **Rectangular Frobenius least-squares and minimum-Frobenius-norm optimality** (`open scoped
   Matrix.Norms.Frobenius`): Pythagorean residual and solution splittings and unique
   minimum-Frobenius-norm least-squares characterizations of `B * A.pinv` and `A.pinv * B`.
4. **Rank lower semicontinuity, Borel measurability, and Stewart's (1969) constant-rank continuity
   theorem**: neighborhood lower semicontinuity of `Matrix.rank`, openness of `{A | r ≤ A.rank}` and
   closedness of `{A | A.rank ≤ r}`, global Borel measurability `Matrix.measurable_pinv_rclike`, and
   `Tendsto (fun k ↦ (A k).pinv) l (𝓝 A₀.pinv) ↔ ∀ᶠ k in l, (A k).rank = A₀.rank` whenever
   `Tendsto A l (𝓝 A₀)`.
5. **Concrete `2 × 2` positive and rank-drop sharpness witnesses** over `ℝ`.

## Main declarations

- `Matrix.pinv_smul_eq_inv_smul`, `Matrix.pinv_neg_eq_neg_pinv`,
  `Matrix.pinv_transpose_eq_transpose_pinv`, `Matrix.pinv_mul_self_mul_conjTranspose_eq`,
  `Matrix.self_mul_conjTranspose_mul_pinv_conjTranspose`,
  `Matrix.pinv_conjTranspose_mul_conjTranspose_mul_self`,
  `Matrix.pinv_eq_transpose_mul_pinv_mul_transpose`,
  `Matrix.pinv_eq_pinv_transpose_mul_self_mul_transpose`,
  `Matrix.mul_pinv_eq_mul_conjTranspose_mul_pinv`,
  `Matrix.pinv_mul_eq_pinv_conjTranspose_mul_self_mul`.
- `Matrix.toEuclideanLin_pinv_isMoorePenroseInverse`,
  `Matrix.toEuclideanLin_pinv_eq_moorePenroseInverse`,
  `Matrix.toEuclideanLin_mul_pinv`, `Matrix.toEuclideanLin_pinv_mul`,
  `Matrix.IsHermitian.pinv_eq_hermitianPseudoInverse_rclike`,
  `Matrix.IsHermitian.mul_pinv_eq_hermitianRangeProj`,
  `Matrix.PosSemidef.pinv_eq_covariancePseudoInverse`,
  `Matrix.trace_mul_pinv`, `Matrix.trace_pinv_mul`.
- `Matrix.frobenius_sub_mul_sq_eq_add`, `Matrix.frobenius_sub_mul_pinv_mul_le`,
  `Matrix.frobenius_sub_mul_eq_iff`, `Matrix.frobenius_mul_pinv_sq_add_of_mul_eq`,
  `Matrix.frobenius_mul_pinv_le_of_mul_eq`,
  `Matrix.eq_mul_pinv_iff_frobenius_least_squares_min_norm`,
  `Matrix.frobenius_sub_mul_left_sq_eq_add`, `Matrix.frobenius_sub_mul_pinv_mul_left_le`,
  `Matrix.frobenius_sub_mul_left_eq_iff`, `Matrix.frobenius_pinv_mul_sq_add_of_mul_eq`,
  `Matrix.eq_pinv_mul_iff_frobenius_least_squares_min_norm`.
- `Matrix.eventually_rank_le_nhds`, `Filter.Tendsto.eventually_rank_le`, `Matrix.isOpen_le_rank`,
  `Matrix.isClosed_setOf_rank_le`, `Matrix.IsHermitian.tendsto_pinv_of_eventually_rank_eq`,
  `Matrix.tendsto_pinv_of_eventually_rank_eq`, `Matrix.tendsto_pinv_of_eventually_rank_le`,
  `Matrix.tendsto_pinv_iff_eventually_rank_eq`, `Matrix.measurable_pinv_rclike`.
- `Matrix.tendsto_pinv_fin_two_const_rank`, `Matrix.exists_tendsto_pinv_const_rank_fin_two`,
  `Matrix.not_tendsto_pinv_fin_two_rank_drop`, `Matrix.exists_not_tendsto_pinv_rank_drop_fin_two`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Star-Ordered Field Scaling, Normal Equations, and Transpose-Gram Identities -/

private lemma mul_conjTranspose_self_eq_zero_iff {R m n : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype n] (X : Matrix m n R) :
    X * Xᴴ = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h' : (Xᴴ)ᴴ * Xᴴ = 0 := by simpa only [conjTranspose_conjTranspose] using h
  exact conjTranspose_injective (by simpa using conjTranspose_mul_self_eq_zero.mp h')

section StarOrderedField

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- Over a star-ordered field `R`, scaling a matrix by `c : R` scales its Moore–Penrose
pseudoinverse by `c⁻¹` (without conjugating `c`, including `c = 0` via `0⁻¹ = 0`). -/
@[simp, grind =]
theorem pinv_smul_eq_inv_smul (c : R) (A : Matrix m n R) : (c • A).pinv = c⁻¹ • A.pinv := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    rw [isMoorePenroseInverse_iff]
    have hcc' : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
    have hc'c : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_pinv_mul_self, hc'c, mul_one]
    · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pinv_mul_self_mul_pinv, hcc', mul_one]
    · simpa only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc'c, one_smul] using
        isHermitian_mul_pinv A
    · simpa only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc', one_smul] using
        isHermitian_pinv_mul A

/-- Negation commutes with the Moore–Penrose pseudoinverse over a star-ordered field. -/
@[simp, grind =]
theorem pinv_neg_eq_neg_pinv (A : Matrix m n R) : (-A).pinv = -A.pinv := by
  simpa only [neg_one_smul, inv_neg, inv_one] using pinv_smul_eq_inv_smul (-1 : R) A

/-- When `R` carries the trivial star involution (e.g. `ℚ` or `ℝ`), transposition commutes with the
Moore–Penrose pseudoinverse: `Aᵀ.pinv = A.pinvᵀ`. -/
@[simp, grind =]
theorem pinv_transpose_eq_transpose_pinv [TrivialStar R] (A : Matrix m n R) :
    Aᵀ.pinv = A.pinvᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_conjTranspose A

/-- Dual normal-equation matrix identity `A.pinv * A * Aᴴ = Aᴴ`. -/
@[simp]
theorem pinv_mul_self_mul_conjTranspose_eq (A : Matrix m n R) : A.pinv * A * Aᴴ = Aᴴ :=
  calc A.pinv * A * Aᴴ
      = (A.pinv * A)ᴴ * Aᴴ := by rw [(isHermitian_pinv_mul A).eq]
    _ = (A * (A.pinv * A))ᴴ := (conjTranspose_mul A (A.pinv * A)).symm
    _ = (A * A.pinv * A)ᴴ := by rw [Matrix.mul_assoc]
    _ = Aᴴ := by rw [mul_pinv_mul_self]

/-- Conjugate-transposed normal-equation identity `A * Aᴴ * A.pinvᴴ = A`. -/
@[simp]
theorem self_mul_conjTranspose_mul_pinv_conjTranspose (A : Matrix m n R) :
    A * Aᴴ * A.pinvᴴ = A := by
  simpa only [conjTranspose_conjTranspose, pinv_conjTranspose] using
    conjTranspose_mul_self_mul_pinv Aᴴ

/-- Left normal-equation identity `A.pinvᴴ * Aᴴ * A = A`. -/
@[simp]
theorem pinv_conjTranspose_mul_conjTranspose_mul_self (A : Matrix m n R) :
    A.pinvᴴ * Aᴴ * A = A := by
  have h := congrArg conjTranspose (conjTranspose_mul_self_mul_pinv A)
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using h

private lemma self_mul_conjTranspose_mul_pinv_mul_self (A : Matrix m n R) :
    (A * Aᴴ) * (A * Aᴴ).pinv * A = A := by
  set M : Matrix m m R := A * Aᴴ
  set E : Matrix m n R := M * M.pinv * A - A
  have hEA : E * Aᴴ = 0 := by
    calc E * Aᴴ = M * M.pinv * (A * Aᴴ) - A * Aᴴ := by rw [Matrix.sub_mul, Matrix.mul_assoc]
      _ = M * M.pinv * M - M := rfl
      _ = 0 := by rw [mul_pinv_mul_self, sub_self]
  have hMM : (M * M.pinv)ᴴ = M * M.pinv := (isHermitian_mul_pinv M).eq
  have hEE : E * Eᴴ = 0 := by
    calc E * Eᴴ = E * (Aᴴ * (M * M.pinv)ᴴ - Aᴴ) := by
            rw [conjTranspose_sub, conjTranspose_mul]
      _ = (E * Aᴴ) * (M * M.pinv) - E * Aᴴ := by
            rw [hMM, Matrix.mul_sub, ← Matrix.mul_assoc E Aᴴ]
      _ = 0 := by rw [hEA, Matrix.zero_mul, sub_self]
  exact sub_eq_zero.mp ((mul_conjTranspose_self_eq_zero_iff E).mp hEE)

private lemma pinv_eq_conjTranspose_mul_pinv_mul_conjTranspose (A : Matrix m n R) :
    A.pinv = Aᴴ * (A * Aᴴ).pinv := by
  set M : Matrix m m R := A * Aᴴ
  have hM : M.IsHermitian := isHermitian_mul_conjTranspose_self A
  have hMpinv : M.pinv.IsHermitian := by rw [IsHermitian, ← pinv_conjTranspose, hM.eq]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [M, Matrix.mul_assoc] using self_mul_conjTranspose_mul_pinv_mul_self A
  · calc (Aᴴ * M.pinv) * A * (Aᴴ * M.pinv)
        = Aᴴ * (M.pinv * M * M.pinv) := by simp only [M, Matrix.mul_assoc]
      _ = Aᴴ * M.pinv := by rw [pinv_mul_self_mul_pinv]
  · simpa only [M, ← Matrix.mul_assoc] using isHermitian_mul_pinv M
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hMpinv.eq, Matrix.mul_assoc]

private lemma pinv_eq_pinv_conjTranspose_mul_self_mul_conjTranspose (A : Matrix m n R) :
    A.pinv = (Aᴴ * A).pinv * Aᴴ := by
  have h := congrArg conjTranspose (pinv_eq_conjTranspose_mul_pinv_mul_conjTranspose Aᴴ)
  have hN : (Aᴴ * A).IsHermitian := isHermitian_conjTranspose_mul_self A
  simpa only [← pinv_conjTranspose, conjTranspose_conjTranspose, conjTranspose_mul, hN.eq] using h

/-- Real / `[TrivialStar R]` right transpose-Gram pseudoinverse formula:
`A.pinv = Aᵀ * (A * Aᵀ).pinv`. -/
theorem pinv_eq_transpose_mul_pinv_mul_transpose [TrivialStar R] (A : Matrix m n R) :
    A.pinv = Aᵀ * (A * Aᵀ).pinv := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    pinv_eq_conjTranspose_mul_pinv_mul_conjTranspose A

/-- Real / `[TrivialStar R]` left transpose-Gram pseudoinverse formula:
`A.pinv = (Aᵀ * A).pinv * Aᵀ`. -/
theorem pinv_eq_pinv_transpose_mul_self_mul_transpose [TrivialStar R] (A : Matrix m n R) :
    A.pinv = (Aᵀ * A).pinv * Aᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    pinv_eq_pinv_conjTranspose_mul_self_mul_conjTranspose A

/-- The column-space projector `A * A.pinv` coincides with `(A * Aᴴ) * (A * Aᴴ).pinv`. -/
theorem mul_pinv_eq_mul_conjTranspose_mul_pinv (A : Matrix m n R) :
    A * A.pinv = (A * Aᴴ) * (A * Aᴴ).pinv := by
  conv_lhs => rw [pinv_eq_conjTranspose_mul_pinv_mul_conjTranspose]
  rw [Matrix.mul_assoc]

/-- The row-space projector `A.pinv * A` coincides with `(Aᴴ * A).pinv * (Aᴴ * A)`. -/
theorem pinv_mul_eq_pinv_conjTranspose_mul_self_mul (A : Matrix m n R) :
    A.pinv * A = (Aᴴ * A).pinv * (Aᴴ * A) := by
  conv_lhs => rw [pinv_eq_pinv_conjTranspose_mul_self_mul_conjTranspose]
  rw [Matrix.mul_assoc]

end StarOrderedField

/-! ### 2. Spectral, Operator, Orthogonal-Projector, Covariance, and Trace Bridges -/

section EuclideanLinBridges

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Over an `RCLike` field `𝕜`, `A.pinv.toEuclideanLin` satisfies the four operator Moore–Penrose
conditions for `A.toEuclideanLin`. -/
theorem toEuclideanLin_pinv_isMoorePenroseInverse (A : Matrix m n 𝕜) :
    A.toEuclideanLin.IsMoorePenroseInverse A.pinv.toEuclideanLin :=
  isMoorePenroseInverse_toEuclideanLin_of_penrose (mul_pinv_mul_self A)
    (pinv_mul_self_mul_pinv A) (isHermitian_mul_pinv A) (isHermitian_pinv_mul A)

/-- Over an `RCLike` field `𝕜`, the Euclidean linear operator of `A.pinv` coincides with the
singular-system Moore–Penrose operator inverse `A.toEuclideanLin.moorePenroseInverse`. -/
@[simp]
theorem toEuclideanLin_pinv_eq_moorePenroseInverse (A : Matrix m n 𝕜) :
    A.pinv.toEuclideanLin = A.toEuclideanLin.moorePenroseInverse :=
  (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp
    (toEuclideanLin_pinv_isMoorePenroseInverse A)

/-- Over an `RCLike` field `𝕜`, `(A * A.pinv).toEuclideanLin` is the orthogonal projection
`Submodule.starProjection` onto `LinearMap.range A.toEuclideanLin`. -/
theorem toEuclideanLin_mul_pinv (A : Matrix m n 𝕜) :
    (A * A.pinv).toEuclideanLin = A.toEuclideanLin.range.starProjection := by
  let f := A.toEuclideanLin
  let g := A.pinv.toEuclideanLin
  have h := toEuclideanLin_pinv_isMoorePenroseInverse A
  have hp : (f ∘ₗ g).IsSymmetricProjection :=
    ⟨LinearMap.ext fun x ↦ h.apply_apply_apply (g x), h.isSymmetric_comp⟩
  have hr : LinearMap.range (f ∘ₗ g) = f.range :=
    le_antisymm (LinearMap.range_comp_le_range _ _) fun _ ⟨x, hx⟩ ↦
      ⟨f x, hx ▸ h.apply_apply_apply x⟩
  rw [toEuclideanLin, toLpLin_mul_same]
  exact hp.ext (Submodule.isSymmetricProjection_starProjection f.range) (by simpa using hr)

/-- Over an `RCLike` field `𝕜`, `(A.pinv * A).toEuclideanLin` is the orthogonal projection
`Submodule.starProjection` onto `LinearMap.range A.pinv.toEuclideanLin`. -/
theorem toEuclideanLin_pinv_mul (A : Matrix m n 𝕜) :
    (A.pinv * A).toEuclideanLin = A.pinv.toEuclideanLin.range.starProjection := by
  simpa only [pinv_pinv] using toEuclideanLin_mul_pinv A.pinv

end EuclideanLinBridges

section SpectralBridges

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For a Hermitian matrix `A` over an `RCLike` field `𝕜`, `A.pinv` coincides with the continuous
functional calculus pseudoinverse `A.hermitianPseudoInverse`. -/
theorem IsHermitian.pinv_eq_hermitianPseudoInverse_rclike {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    A.pinv = A.hermitianPseudoInverse :=
  eq_hermitianPseudoInverse_of_penrose hA (mul_pinv_mul_self A) (pinv_mul_self_mul_pinv A)
    (isHermitian_mul_pinv A) (isHermitian_pinv_mul A)

/-- For a Hermitian matrix `A` over an `RCLike` field `𝕜`, the Moore–Penrose projector
`A * A.pinv` coincides with the spectral range projector `A.hermitianRangeProj`. -/
theorem IsHermitian.mul_pinv_eq_hermitianRangeProj {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A * A.pinv = A.hermitianRangeProj := by
  rw [hA.pinv_eq_hermitianPseudoInverse_rclike, hermitianRangeProj_def]

end SpectralBridges

section CovarianceBridge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a real positive-semidefinite matrix `A`, `A.pinv` coincides with
`A.covariancePseudoInverse`. -/
theorem PosSemidef.pinv_eq_covariancePseudoInverse {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    A.pinv = A.covariancePseudoInverse :=
  eq_covariancePseudoInverse_of_penrose hA (mul_pinv_mul_self A) (pinv_mul_self_mul_pinv A)
    (isHermitian_mul_pinv A) (isHermitian_pinv_mul A)

end CovarianceBridge

section TraceRank

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Over an `RCLike` field `𝕜`, the trace of the orthogonal range projector `A * A.pinv` equals
`(A.rank : 𝕜)`. -/
@[simp]
theorem trace_mul_pinv (A : Matrix m n 𝕜) : (A * A.pinv).trace = (A.rank : 𝕜) := by
  classical
  set P : Matrix m m 𝕜 := A * A.pinv
  have hP : P.IsHermitian := isHermitian_mul_pinv A
  have hP_idem : P * P = P := (isReflexiveInverse_pinv A).isInnerInverse.isIdempotentElem_mul_left
  have hP_rank : P.rank = A.rank := (isReflexiveInverse_pinv A).isInnerInverse.rank_mul_left
  have heig_idem (i : m) : hP.eigenvalues i = if hP.eigenvalues i ≠ 0 then 1 else 0 := by
    set w : m → 𝕜 := (hP.eigenvectorBasis i).ofLp
    have hw_ne : w ≠ 0 := (WithLp.ofLp_injective 2).ne (hP.eigenvectorBasis.orthonormal.ne_zero i)
    have hw_eig : P *ᵥ w = (hP.eigenvalues i : 𝕜) • w := by
      rw [hP.mulVec_eigenvectorBasis i]
      ext j
      simp [Algebra.smul_def, w]
    have hw_sq : P *ᵥ (P *ᵥ w) = P *ᵥ w := by rw [mulVec_mulVec, hP_idem]
    rw [hw_eig, mulVec_smul, hw_eig, smul_smul] at hw_sq
    have hscalar : (hP.eigenvalues i : 𝕜) * (hP.eigenvalues i : 𝕜) = (hP.eigenvalues i : 𝕜) :=
      smul_left_injective 𝕜 hw_ne hw_sq
    have hreal : hP.eigenvalues i * hP.eigenvalues i = hP.eigenvalues i := by exact_mod_cast hscalar
    by_cases h0 : hP.eigenvalues i = 0
    · simp [h0]
    · have h1 : hP.eigenvalues i = 1 := mul_left_cancel₀ h0 (by linarith)
      simp [h1]
  have htrace : P.trace = ∑ i : m, (hP.eigenvalues i : 𝕜) := by
    have hcfc : cfc (fun x : ℝ ↦ x) P = P := cfc_id' ℝ P hP.isSelfAdjoint
    simpa only [hcfc] using hP.trace_cfc (fun x : ℝ ↦ x)
  rw [htrace]
  calc ∑ i : m, (hP.eigenvalues i : 𝕜)
      = ∑ i : m, ((if hP.eigenvalues i ≠ 0 then (1 : ℝ) else 0 : ℝ) : 𝕜) :=
          Finset.sum_congr rfl fun i _ ↦ congrArg RCLike.ofReal (heig_idem i)
    _ = ∑ i : m, (if hP.eigenvalues i ≠ 0 then (1 : 𝕜) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    _ = ((Finset.univ.filter fun i : m ↦ hP.eigenvalues i ≠ 0).card : 𝕜) := by
          rw [Finset.sum_boole]
    _ = (Fintype.card {i : m // hP.eigenvalues i ≠ 0} : 𝕜) := by rw [Fintype.card_subtype]
    _ = (P.rank : 𝕜) := by rw [hP.rank_eq_card_non_zero_eigs]
    _ = (A.rank : 𝕜) := by rw [hP_rank]

/-- Over an `RCLike` field `𝕜`, the trace of the row-space projector `A.pinv * A` equals
`(A.rank : 𝕜)`. -/
@[simp]
theorem trace_pinv_mul (A : Matrix m n 𝕜) : (A.pinv * A).trace = (A.rank : 𝕜) := by
  rw [Matrix.trace_mul_comm, trace_mul_pinv]

end TraceRank

/-! ### 3. Rectangular Frobenius Least-Squares and Minimum-Frobenius-Norm Optimality -/

section FrobeniusLeastSquares

open scoped Matrix.Norms.Frobenius

variable {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n]

/-- **Right Frobenius Pythagorean residual identity.** Under `Matrix.Norms.Frobenius`, for all
`B : Matrix l n 𝕜`, `A : Matrix m n 𝕜`, and `K : Matrix l m 𝕜`,
`‖B - K * A‖ ^ 2 = ‖B - B * A.pinv * A‖ ^ 2 + ‖(B * A.pinv - K) * A‖ ^ 2`. -/
theorem frobenius_sub_mul_sq_eq_add (B : Matrix l n 𝕜) (A : Matrix m n 𝕜) (K : Matrix l m 𝕜) :
    ‖B - K * A‖ ^ 2 = ‖B - B * A.pinv * A‖ ^ 2 + ‖(B * A.pinv - K) * A‖ ^ 2 := by
  set R : Matrix l n 𝕜 := B - B * A.pinv * A
  set D : Matrix l n 𝕜 := (B * A.pinv - K) * A
  have hsplit : B - K * A = R + D := by
    dsimp [R, D]; rw [Matrix.sub_mul, sub_add_sub_cancel]
  have hRA : R * Aᴴ = 0 := by
    dsimp [R]
    rw [Matrix.sub_mul, Matrix.mul_assoc B A.pinv A, Matrix.mul_assoc B (A.pinv * A) Aᴴ,
      pinv_mul_self_mul_conjTranspose_eq, sub_self]
  have horth : ⟪R, D⟫_𝕜 = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul]
    dsimp [D]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (Rᴴ * (B * A.pinv - K)) A,
      ← Matrix.mul_assoc A Rᴴ]
    have hAR : A * Rᴴ = 0 := by
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using
        congrArg conjTranspose hRA
    rw [hAR, Matrix.zero_mul, trace_zero]
  rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) R D horth,
    ← sq, ← sq]

/-- `B * A.pinv` minimizes the Frobenius residual `‖B - K * A‖` over all `K : Matrix l m 𝕜`. -/
theorem frobenius_sub_mul_pinv_mul_le (B : Matrix l n 𝕜) (A : Matrix m n 𝕜) (K : Matrix l m 𝕜) :
    ‖B - B * A.pinv * A‖ ≤ ‖B - K * A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_sub_mul_sq_eq_add B A K]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Under `Matrix.Norms.Frobenius`, a candidate `K : Matrix l m 𝕜` attains the minimal Frobenius
residual `‖B - B * A.pinv * A‖` if and only if `K * A = B * A.pinv * A`. -/
theorem frobenius_sub_mul_eq_iff (B : Matrix l n 𝕜) (A : Matrix m n 𝕜) (K : Matrix l m 𝕜) :
    ‖B - K * A‖ = ‖B - B * A.pinv * A‖ ↔ K * A = B * A.pinv * A := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq := frobenius_sub_mul_sq_eq_add B A K
  rw [h] at hsq
  have hsub : B * A.pinv * A - K * A = 0 := by
    rw [← Matrix.sub_mul]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  exact (sub_eq_zero.mp hsub).symm

/-- **Right Frobenius Pythagorean minimum-norm identity.** Whenever `K * A = B * A.pinv * A`,
`‖B * A.pinv‖ ^ 2 + ‖K - B * A.pinv‖ ^ 2 = ‖K‖ ^ 2` in `Matrix.Norms.Frobenius`. -/
theorem frobenius_mul_pinv_sq_add_of_mul_eq (B : Matrix l n 𝕜) (A : Matrix m n 𝕜)
    {K : Matrix l m 𝕜} (hK : K * A = B * A.pinv * A) :
    ‖B * A.pinv‖ ^ 2 + ‖K - B * A.pinv‖ ^ 2 = ‖K‖ ^ 2 := by
  have hBA : B * A.pinv = K * (A * A.pinv) :=
    calc B * A.pinv = B * (A.pinv * A * A.pinv) := by rw [pinv_mul_self_mul_pinv]
      _ = (B * A.pinv * A) * A.pinv := by simp only [Matrix.mul_assoc]
      _ = K * (A * A.pinv) := by rw [← hK, Matrix.mul_assoc]
  have horth : ⟪B * A.pinv, K - B * A.pinv⟫_𝕜 = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, Matrix.trace_mul_comm]
    have hconj : (B * A.pinv)ᴴ = (A * A.pinv) * Kᴴ := by
      rw [hBA, conjTranspose_mul, (isHermitian_mul_pinv A).eq]
    have hP_idem : (A * A.pinv) * (A * A.pinv) = A * A.pinv :=
      (isReflexiveInverse_pinv A).isInnerInverse.isIdempotentElem_mul_left
    have hann : (K - B * A.pinv) * (A * A.pinv) = 0 := by
      rw [hBA, Matrix.sub_mul, Matrix.mul_assoc K (A * A.pinv) (A * A.pinv), hP_idem, sub_self]
    rw [hconj, ← Matrix.mul_assoc, hann, Matrix.zero_mul, trace_zero]
  calc ‖B * A.pinv‖ ^ 2 + ‖K - B * A.pinv‖ ^ 2
      = ‖B * A.pinv + (K - B * A.pinv)‖ ^ 2 := by
          simp only [sq]
          exact (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth).symm
    _ = ‖K‖ ^ 2 := by rw [add_sub_cancel]

/-- Whenever `K * A = B * A.pinv * A`, `‖B * A.pinv‖ ≤ ‖K‖` in `Matrix.Norms.Frobenius`. -/
theorem frobenius_mul_pinv_le_of_mul_eq (B : Matrix l n 𝕜) (A : Matrix m n 𝕜)
    {K : Matrix l m 𝕜} (hK : K * A = B * A.pinv * A) :
    ‖B * A.pinv‖ ≤ ‖K‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← frobenius_mul_pinv_sq_add_of_mul_eq B A hK]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Variational characterization of `B * A.pinv`**: under `Matrix.Norms.Frobenius`,
`K = B * A.pinv` if and only if `K` minimizes `‖B - K' * A‖` over all `K'` and has minimal
Frobenius norm among all such Frobenius least-squares minimizers. -/
theorem eq_mul_pinv_iff_frobenius_least_squares_min_norm (B : Matrix l n 𝕜) (A : Matrix m n 𝕜)
    (K : Matrix l m 𝕜) :
    K = B * A.pinv ↔
      (∀ K', ‖B - K * A‖ ≤ ‖B - K' * A‖) ∧
        ∀ K', (∀ K'', ‖B - K' * A‖ ≤ ‖B - K'' * A‖) → ‖K‖ ≤ ‖K'‖ := by
  refine ⟨?_, fun ⟨hLS, hMin⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨frobenius_sub_mul_pinv_mul_le B A, fun K' hK' ↦ ?_⟩
    have heq : ‖B - K' * A‖ = ‖B - B * A.pinv * A‖ :=
      le_antisymm (hK' (B * A.pinv)) (frobenius_sub_mul_pinv_mul_le B A K')
    exact frobenius_mul_pinv_le_of_mul_eq B A ((frobenius_sub_mul_eq_iff B A K').mp heq)
  · have heq : ‖B - K * A‖ = ‖B - B * A.pinv * A‖ :=
      le_antisymm (hLS (B * A.pinv)) (frobenius_sub_mul_pinv_mul_le B A K)
    have hKA : K * A = B * A.pinv * A := (frobenius_sub_mul_eq_iff B A K).mp heq
    have hle_sq : ‖K‖ ^ 2 ≤ ‖B * A.pinv‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hMin (B * A.pinv) (frobenius_sub_mul_pinv_mul_le B A)) 2
    have hpyth := frobenius_mul_pinv_sq_add_of_mul_eq B A hKA
    exact sub_eq_zero.mp <| norm_eq_zero.mp <|
      sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))

/-- **Left Frobenius Pythagorean residual identity.** Under `Matrix.Norms.Frobenius`, for all
`B : Matrix m l 𝕜`, `A : Matrix m n 𝕜`, and `X : Matrix n l 𝕜`,
`‖B - A * X‖ ^ 2 = ‖B - A * (A.pinv * B)‖ ^ 2 + ‖A * (A.pinv * B - X)‖ ^ 2`. -/
theorem frobenius_sub_mul_left_sq_eq_add (B : Matrix m l 𝕜) (A : Matrix m n 𝕜)
    (X : Matrix n l 𝕜) :
    ‖B - A * X‖ ^ 2 = ‖B - A * (A.pinv * B)‖ ^ 2 + ‖A * (A.pinv * B - X)‖ ^ 2 := by
  have h := frobenius_sub_mul_sq_eq_add Bᴴ Aᴴ Xᴴ
  have h1 : ‖Bᴴ - Xᴴ * Aᴴ‖ = ‖B - A * X‖ := by
    rw [← frobenius_norm_conjTranspose (B - A * X), conjTranspose_sub, conjTranspose_mul]
  have h2 : ‖Bᴴ - Bᴴ * Aᴴ.pinv * Aᴴ‖ = ‖B - A * (A.pinv * B)‖ := by
    rw [← frobenius_norm_conjTranspose (B - A * (A.pinv * B)), conjTranspose_sub,
      conjTranspose_mul, conjTranspose_mul, pinv_conjTranspose, Matrix.mul_assoc]
  have h3 : ‖(Bᴴ * Aᴴ.pinv - Xᴴ) * Aᴴ‖ = ‖A * (A.pinv * B - X)‖ := by
    rw [← frobenius_norm_conjTranspose (A * (A.pinv * B - X)), conjTranspose_mul,
      conjTranspose_sub, conjTranspose_mul, pinv_conjTranspose]
  rwa [h1, h2, h3] at h

/-- `A.pinv * B` minimizes the Frobenius residual `‖B - A * X‖` over all `X : Matrix n l 𝕜`. -/
theorem frobenius_sub_mul_pinv_mul_left_le (B : Matrix m l 𝕜) (A : Matrix m n 𝕜)
    (X : Matrix n l 𝕜) :
    ‖B - A * (A.pinv * B)‖ ≤ ‖B - A * X‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_sub_mul_left_sq_eq_add B A X]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Under `Matrix.Norms.Frobenius`, `‖B - A * X‖ = ‖B - A * (A.pinv * B)‖` if and only if
`A * X = A * (A.pinv * B)`. -/
theorem frobenius_sub_mul_left_eq_iff (B : Matrix m l 𝕜) (A : Matrix m n 𝕜)
    (X : Matrix n l 𝕜) :
    ‖B - A * X‖ = ‖B - A * (A.pinv * B)‖ ↔ A * X = A * (A.pinv * B) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq := frobenius_sub_mul_left_sq_eq_add B A X
  rw [h] at hsq
  have hzero : A * (A.pinv * B - X) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  rw [Matrix.mul_sub] at hzero
  exact (sub_eq_zero.mp hzero).symm

/-- **Left Frobenius Pythagorean minimum-norm identity.** Whenever `A * X = A * (A.pinv * B)`,
`‖A.pinv * B‖ ^ 2 + ‖X - A.pinv * B‖ ^ 2 = ‖X‖ ^ 2` in `Matrix.Norms.Frobenius`. -/
theorem frobenius_pinv_mul_sq_add_of_mul_eq (B : Matrix m l 𝕜) (A : Matrix m n 𝕜)
    {X : Matrix n l 𝕜} (hX : A * X = A * (A.pinv * B)) :
    ‖A.pinv * B‖ ^ 2 + ‖X - A.pinv * B‖ ^ 2 = ‖X‖ ^ 2 := by
  have hXh : Xᴴ * Aᴴ = Bᴴ * Aᴴ.pinv * Aᴴ := by
    simpa only [conjTranspose_mul, pinv_conjTranspose, Matrix.mul_assoc] using
      congrArg conjTranspose hX
  have h := frobenius_mul_pinv_sq_add_of_mul_eq Bᴴ Aᴴ hXh
  have h1 : ‖Bᴴ * Aᴴ.pinv‖ = ‖A.pinv * B‖ := by
    rw [← frobenius_norm_conjTranspose (A.pinv * B), conjTranspose_mul, pinv_conjTranspose]
  have h2 : ‖Xᴴ - Bᴴ * Aᴴ.pinv‖ = ‖X - A.pinv * B‖ := by
    rw [← frobenius_norm_conjTranspose (X - A.pinv * B), conjTranspose_sub, conjTranspose_mul,
      pinv_conjTranspose]
  rwa [h1, h2, frobenius_norm_conjTranspose] at h

/-- **Variational characterization of `A.pinv * B`**: under `Matrix.Norms.Frobenius`,
`X = A.pinv * B` if and only if `X` minimizes `‖B - A * X'‖` over all `X'` and has minimal
Frobenius norm among all such Frobenius least-squares minimizers. -/
theorem eq_pinv_mul_iff_frobenius_least_squares_min_norm (B : Matrix m l 𝕜) (A : Matrix m n 𝕜)
    (X : Matrix n l 𝕜) :
    X = A.pinv * B ↔
      (∀ X', ‖B - A * X‖ ≤ ‖B - A * X'‖) ∧
        ∀ X', (∀ X'', ‖B - A * X'‖ ≤ ‖B - A * X''‖) → ‖X‖ ≤ ‖X'‖ := by
  have hnorm (Y : Matrix n l 𝕜) : ‖Bᴴ - Yᴴ * Aᴴ‖ = ‖B - A * Y‖ := by
    rw [← frobenius_norm_conjTranspose (B - A * Y), conjTranspose_sub, conjTranspose_mul]
  have hiff := eq_mul_pinv_iff_frobenius_least_squares_min_norm Bᴴ Aᴴ Xᴴ
  have hlhs : (Xᴴ = Bᴴ * Aᴴ.pinv) ↔ (X = A.pinv * B) := by
    rw [← conjTranspose_inj (A := X) (B := A.pinv * B), conjTranspose_mul, pinv_conjTranspose]
  rw [← hlhs, hiff]
  refine and_congr ?_ ?_
  · refine ⟨fun h X' ↦ by simpa only [hnorm] using h X'ᴴ, fun h K' ↦ ?_⟩
    simpa only [← hnorm X, ← hnorm K'ᴴ, conjTranspose_conjTranspose] using h K'ᴴ
  · refine ⟨fun h X' hX' ↦ ?_, fun h K' hK' ↦ ?_⟩
    · have hK' : ∀ K'', ‖Bᴴ - X'ᴴ * Aᴴ‖ ≤ ‖Bᴴ - K'' * Aᴴ‖ := fun K'' ↦ by
        simpa only [← hnorm X', ← hnorm K''ᴴ, conjTranspose_conjTranspose] using hX' K''ᴴ
      simpa only [frobenius_norm_conjTranspose] using h X'ᴴ hK'
    · have hX' : ∀ X'', ‖B - A * K'ᴴ‖ ≤ ‖B - A * X''‖ := fun X'' ↦ by
        simpa only [← hnorm K'ᴴ, ← hnorm X'', conjTranspose_conjTranspose] using hK' X''ᴴ
      simpa only [frobenius_norm_conjTranspose, conjTranspose_conjTranspose] using h K'ᴴ hX'

end FrobeniusLeastSquares

/-! ### 4. Rank Lower Semicontinuity, Measurability, and Stewart's Constant-Rank Continuity -/

section RankLowerSemicontinuity

variable {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Fintype n]

/-- **Lower semicontinuity of matrix rank.** For every `A₀ : Matrix m n 𝕜` over an `RCLike` field
`𝕜`, `A₀.rank ≤ A.rank` holds for all `A` in a neighborhood of `A₀`. -/
theorem eventually_rank_le_nhds (A₀ : Matrix m n 𝕜) :
    ∀ᶠ A in 𝓝 A₀, A₀.rank ≤ A.rank := by
  obtain ⟨r, c, hdet⟩ := (le_rank_iff_exists_det_submatrix_ne_zero (A := A₀)).mp le_rfl
  have hcont : Continuous (fun A : Matrix m n 𝕜 ↦ (A.submatrix r c).det) :=
    (continuous_matrix fun i j ↦ continuous_apply_apply (r i) (c j)).matrix_det
  filter_upwards [hcont.continuousAt.eventually_ne hdet] with A hA
  exact le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r, c, hA⟩

/-- Along any converging filter family `Tendsto A l (𝓝 A₀)` in `Matrix m n 𝕜`, eventually
`A₀.rank ≤ (A k).rank`. -/
theorem _root_.Filter.Tendsto.eventually_rank_le {ι : Type*} {l : Filter ι}
    {A : ι → Matrix m n 𝕜} {A₀ : Matrix m n 𝕜} (hA : Tendsto A l (𝓝 A₀)) :
    ∀ᶠ k in l, A₀.rank ≤ (A k).rank :=
  hA.eventually (eventually_rank_le_nhds A₀)

/-- For every `r : ℕ`, the set `{A : Matrix m n 𝕜 | r ≤ A.rank}` of matrices of rank at least `r`
is open in the entrywise topology. -/
theorem isOpen_le_rank (r : ℕ) : IsOpen {A : Matrix m n 𝕜 | r ≤ A.rank} := by
  rw [isOpen_iff_mem_nhds]
  intro A₀ hA₀
  filter_upwards [eventually_rank_le_nhds A₀] with A hA using le_trans hA₀ hA

/-- For every `r : ℕ`, the set `{A : Matrix m n 𝕜 | A.rank ≤ r}` of matrices of rank at most `r`
is closed in the entrywise topology. -/
theorem isClosed_setOf_rank_le (r : ℕ) : IsClosed {A : Matrix m n 𝕜 | A.rank ≤ r} := by
  have hcompl : {A : Matrix m n 𝕜 | A.rank ≤ r} = {A : Matrix m n 𝕜 | r + 1 ≤ A.rank}ᶜ := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    omega
  rw [hcompl]
  exact (isOpen_le_rank (r + 1)).isClosed_compl

end RankLowerSemicontinuity

section StewartContinuity

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private lemma rank_eq_zero_iff_eq_zero {p q : Type*} [Fintype q] (M : Matrix p q 𝕜) :
    M.rank = 0 ↔ M = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hker : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  ext i j
  have hv : M.mulVecLin (Pi.single j 1) = 0 :=
    (Submodule.mem_bot 𝕜).mp (hker ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
  simpa only [mulVecLin_apply, mulVec_single_one, col_apply, Pi.zero_apply, Matrix.zero_apply] using
    congrFun hv i

private lemma continuous_cutoffInv {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun x : ℝ ↦ x / max (δ ^ 2) (x ^ 2)) :=
  continuous_id.div (continuous_const.max (continuous_id.pow 2)) fun _ ↦
    ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hδ) (le_max_left _ _))

private lemma cutoffInv_eq_inv_of_zero_or_le_abs {δ x : ℝ} (hδ : 0 < δ)
    (hx : x = 0 ∨ δ ≤ |x|) :
    x / max (δ ^ 2) (x ^ 2) = x⁻¹ := by
  rcases hx with rfl | hle
  · simp
  · have hx0 : x ≠ 0 := fun h ↦ by simp [h, hδ.not_ge] at hle
    have hsq : δ ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ hδ.le hle 2
    rw [max_eq_right hsq, sq, div_mul_eq_div_div, div_self hx0, one_div]

private lemma spectrum_subset_zero_or_le_abs_of_rank_eq [DecidableEq n]
    {B H₀ : Matrix n n 𝕜} (hB : B.IsHermitian) (hH₀ : H₀.IsHermitian) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i : Fin (Fintype.card n), hH₀.eigenvalues₀ i ≠ 0 → 2 * δ ≤ |hH₀.eigenvalues₀ i|)
    (hpert : ∀ i : Fin (Fintype.card n), |hB.eigenvalues₀ i - hH₀.eigenvalues₀ i| < δ)
    (hrank : B.rank = H₀.rank) :
    ∀ x ∈ spectrum ℝ B, x = 0 ∨ δ ≤ |x| := by
  let S₀ : Finset (Fin (Fintype.card n)) := Finset.univ.filter fun i ↦ hH₀.eigenvalues₀ i ≠ 0
  let S_B : Finset (Fin (Fintype.card n)) := Finset.univ.filter fun i ↦ hB.eigenvalues₀ i ≠ 0
  have hsub : S₀ ⊆ S_B := fun i hi ↦ by
    have h2 := hgap i (Finset.mem_filter.mp hi).2
    have hp := abs_lt.mp (hpert i)
    have habs : δ < |hB.eigenvalues₀ i| := by
      rcases le_or_gt 0 (hH₀.eigenvalues₀ i) with hpos | hneg
      · rw [abs_of_nonneg hpos] at h2; exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · rw [abs_of_neg hneg] at h2; exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h0 ↦ by simp [h0, hδ.not_gt] at habs⟩
  have hcard : S_B.card ≤ S₀.card := by
    have hc₀ : S₀.card = H₀.rank := by
      rw [hH₀.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
    have hcB : S_B.card = B.rank := by
      rw [hB.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
    omega
  have hSeq : S_B = S₀ := (Finset.eq_of_subset_of_card_le hsub hcard).symm
  intro x hx
  rw [hB.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hj : hB.eigenvalues j = hB.eigenvalues₀ (e.symm j) := by
    rw [← e.apply_symm_apply j, hB.eigenvalues_apply_equivOfCardEq, e.symm_apply_apply]
  rw [hj]
  by_cases hmem : e.symm j ∈ S_B
  · right
    have hmem₀ : e.symm j ∈ S₀ := hSeq ▸ hmem
    have h2 := hgap (e.symm j) (Finset.mem_filter.mp hmem₀).2
    have hp := abs_lt.mp (hpert (e.symm j))
    rcases le_or_gt 0 (hH₀.eigenvalues₀ (e.symm j)) with hpos | hneg
    · rw [abs_of_nonneg hpos] at h2; exact le_trans (by linarith) (le_abs_self _)
    · rw [abs_of_neg hneg] at h2; exact le_trans (by linarith) (neg_le_abs _)
  · left
    by_contra hne
    exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)

/-- **Hermitian constant-rank pseudoinverse continuity.** If a filter family `H` of (eventually)
Hermitian matrices in `Matrix n n 𝕜` converges to a Hermitian matrix `H₀` and eventually satisfies
`(H k).rank = H₀.rank`, then `(H k).pinv` converges to `H₀.pinv`. -/
theorem IsHermitian.tendsto_pinv_of_eventually_rank_eq {ι : Type*} {l : Filter ι}
    {H : ι → Matrix n n 𝕜} {H₀ : Matrix n n 𝕜} (hH₀ : H₀.IsHermitian)
    (hH : ∀ᶠ k in l, (H k).IsHermitian) (htend : Tendsto H l (𝓝 H₀))
    (hrank : ∀ᶠ k in l, (H k).rank = H₀.rank) :
    Tendsto (fun k ↦ (H k).pinv) l (𝓝 H₀.pinv) := by
  classical
  by_cases hzero : H₀ = 0
  · subst hzero
    have hev0 : ∀ᶠ k in l, (H k).pinv = (0 : Matrix n n 𝕜).pinv := by
      filter_upwards [hrank] with k hk
      rw [Matrix.rank_zero] at hk
      rw [(rank_eq_zero_iff_eq_zero (H k)).mp hk]
    exact tendsto_const_nhds.congr' (hev0.mono fun _ hk ↦ hk.symm)
  · let S₀ : Finset (Fin (Fintype.card n)) := Finset.univ.filter fun i ↦ hH₀.eigenvalues₀ i ≠ 0
    have hcard_pos : 0 < S₀.card := by
      have hc₀ : S₀.card = H₀.rank := by
        rw [hH₀.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
      rw [hc₀]
      exact Nat.pos_of_ne_zero fun hr0 ↦ hzero ((rank_eq_zero_iff_eq_zero H₀).mp hr0)
    have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp hcard_pos
    let μ_min : ℝ := S₀.inf' hS₀_ne fun i ↦ |hH₀.eigenvalues₀ i|
    have hμ_pos : 0 < μ_min :=
      (Finset.lt_inf'_iff hS₀_ne).mpr fun i hi ↦ abs_pos.mpr (Finset.mem_filter.mp hi).2
    let δ : ℝ := μ_min / 2
    have hδ : 0 < δ := half_pos hμ_pos
    have hgap : ∀ i : Fin (Fintype.card n), hH₀.eigenvalues₀ i ≠ 0 →
        2 * δ ≤ |hH₀.eigenvalues₀ i| := fun i hi ↦ by
      have hle : μ_min ≤ |hH₀.eigenvalues₀ i| :=
        Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      dsimp [δ]; linarith
    let ε : ℝ := δ / ((Fintype.card n : ℝ) + 1)
    have hε : 0 < ε := div_pos hδ (by positivity)
    have hcard_ε : (Fintype.card n : ℝ) * ε < δ := by
      dsimp [ε]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
    let ψ : ℝ → ℝ := fun x ↦ x / max (δ ^ 2) (x ^ 2)
    have hH₀_cfc : cfc ψ H₀ = H₀.pinv := by
      rw [hH₀.pinv_eq_hermitianPseudoInverse_rclike, hermitianPseudoInverse_def]
      refine cfc_congr fun x hx ↦ cutoffInv_eq_inv_of_zero_or_le_abs hδ ?_
      exact spectrum_subset_zero_or_le_abs_of_rank_eq hH₀ hH₀ hδ hgap
        (fun _ ↦ by simp [hδ]) rfl x hx
    have hev_entry : ∀ᶠ k in l, ∀ p q : n, ‖H k p q - H₀ p q‖ ≤ ε := by
      refine eventually_all.mpr fun p ↦ eventually_all.mpr fun q ↦ ?_
      have hpq : Tendsto (fun k ↦ H k p q) l (𝓝 (H₀ p q)) :=
        (continuous_apply_apply p q).continuousAt.tendsto.comp htend
      filter_upwards [tendsto_iff_norm_sub_tendsto_zero.mp hpq (gt_mem_nhds hε)] with _ hk
      exact le_of_lt hk
    have hev_cfc : ∀ᶠ k in l, cfc ψ (H k) = (H k).pinv := by
      filter_upwards [hH, hrank, hev_entry] with k hkH hkr hkentry
      rw [hkH.pinv_eq_hermitianPseudoInverse_rclike, hermitianPseudoInverse_def]
      refine cfc_congr fun x hx ↦ cutoffInv_eq_inv_of_zero_or_le_abs hδ ?_
      exact spectrum_subset_zero_or_le_abs_of_rank_eq hkH hH₀ hδ hgap
        (fun i ↦ (hkH.abs_eigenvalues₀_sub_le_of_entry_le hH₀ hkentry i).trans_lt hcard_ε)
        hkr x hx
    have htend_cfc : Tendsto (fun k ↦ cfc ψ (H k)) l (𝓝 (cfc ψ H₀)) :=
      ((TauCeti.continuousOn_matrix_cfc (continuous_cutoffInv hδ)).continuousWithinAt
        hH₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨htend, hH⟩)
    rw [← hH₀_cfc]
    exact htend_cfc.congr' hev_cfc

private lemma tendsto_matrix_mul_aux {ι p q r : Type*} [Fintype q] {l : Filter ι}
    {X : ι → Matrix p q 𝕜} {Y : ι → Matrix q r 𝕜} {X₀ : Matrix p q 𝕜} {Y₀ : Matrix q r 𝕜}
    (hX : Tendsto X l (𝓝 X₀)) (hY : Tendsto Y l (𝓝 Y₀)) :
    Tendsto (fun k ↦ X k * Y k) l (𝓝 (X₀ * Y₀)) :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp (hX.prodMk_nhds hY)

/-- **Stewart's constant-rank pseudoinverse continuity theorem** (sufficiency of eventual rank
equality): if `Tendsto A l (𝓝 A₀)` in `Matrix m n 𝕜` and eventually `(A k).rank = A₀.rank`, then
`Tendsto (fun k ↦ (A k).pinv) l (𝓝 A₀.pinv)`. -/
theorem tendsto_pinv_of_eventually_rank_eq {ι : Type*} {l : Filter ι}
    {A : ι → Matrix m n 𝕜} {A₀ : Matrix m n 𝕜} (hA : Tendsto A l (𝓝 A₀))
    (hrank : ∀ᶠ k in l, (A k).rank = A₀.rank) :
    Tendsto (fun k ↦ (A k).pinv) l (𝓝 A₀.pinv) := by
  have hAh : Tendsto (fun k ↦ (A k)ᴴ) l (𝓝 A₀ᴴ) :=
    continuous_id.matrix_conjTranspose.continuousAt.tendsto.comp hA
  have hgram : Tendsto (fun k ↦ (A k)ᴴ * A k) l (𝓝 (A₀ᴴ * A₀)) := tendsto_matrix_mul_aux hAh hA
  have hgram_pinv : Tendsto (fun k ↦ ((A k)ᴴ * A k).pinv) l (𝓝 (A₀ᴴ * A₀).pinv) :=
    (isHermitian_conjTranspose_mul_self A₀).tendsto_pinv_of_eventually_rank_eq
      (Eventually.of_forall fun k ↦ isHermitian_conjTranspose_mul_self (A k)) hgram
      (hrank.mono fun k hk ↦ by rw [rank_conjTranspose_mul_self, rank_conjTranspose_mul_self, hk])
  simpa only [← pinv_eq_pinv_conjTranspose_mul_self_mul_conjTranspose] using
    tendsto_matrix_mul_aux hgram_pinv hAh

/-- **Stewart's constant-rank pseudoinverse continuity theorem** (eventual upper rank bound form):
if `Tendsto A l (𝓝 A₀)` in `Matrix m n 𝕜` and eventually `(A k).rank ≤ A₀.rank`, then
`Tendsto (fun k ↦ (A k).pinv) l (𝓝 A₀.pinv)`. -/
theorem tendsto_pinv_of_eventually_rank_le {ι : Type*} {l : Filter ι}
    {A : ι → Matrix m n 𝕜} {A₀ : Matrix m n 𝕜} (hA : Tendsto A l (𝓝 A₀))
    (hrank : ∀ᶠ k in l, (A k).rank ≤ A₀.rank) :
    Tendsto (fun k ↦ (A k).pinv) l (𝓝 A₀.pinv) :=
  tendsto_pinv_of_eventually_rank_eq hA
    ((hrank.and hA.eventually_rank_le).mono fun _ ⟨h1, h2⟩ ↦ le_antisymm h1 h2)

/-- **Stewart's (1969) constant-rank pseudoinverse continuity equivalence**: for any converging
filter family `Tendsto A l (𝓝 A₀)` in `Matrix m n 𝕜`, `Tendsto (fun k ↦ (A k).pinv) l (𝓝 A₀.pinv)`
holds if and only if eventually `(A k).rank = A₀.rank`. -/
theorem tendsto_pinv_iff_eventually_rank_eq {ι : Type*} {l : Filter ι}
    {A : ι → Matrix m n 𝕜} {A₀ : Matrix m n 𝕜} (hA : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun k ↦ (A k).pinv) l (𝓝 A₀.pinv) ↔ ∀ᶠ k in l, (A k).rank = A₀.rank := by
  refine ⟨fun hpinv ↦ ?_, tendsto_pinv_of_eventually_rank_eq hA⟩
  classical
  have hproj : Tendsto (fun k ↦ A k * (A k).pinv) l (𝓝 (A₀ * A₀.pinv)) :=
    tendsto_matrix_mul_aux hA hpinv
  have hcont_trace : Continuous (Matrix.trace : Matrix m m 𝕜 → 𝕜) := by
    have hsum : ∀ s : Finset m, Continuous (fun M : Matrix m m 𝕜 ↦ ∑ i ∈ s, M i i) := fun s ↦
      Finset.induction_on s continuous_const fun i t hit ht ↦ by
        rw [show (fun M : Matrix m m 𝕜 ↦ ∑ j ∈ insert i t, M j j) =
            fun M ↦ M i i + ∑ j ∈ t, M j j from funext fun _ ↦ Finset.sum_insert hit]
        exact (continuous_id.matrix_elem i i).add ht
    exact hsum Finset.univ
  have htr : Tendsto (fun k ↦ ((A k).rank : 𝕜)) l (𝓝 (A₀.rank : 𝕜)) := by
    simpa only [Function.comp_def, trace_mul_pinv] using hcont_trace.continuousAt.tendsto.comp hproj
  filter_upwards [tendsto_iff_norm_sub_tendsto_zero.mp htr (gt_mem_nhds zero_lt_one)] with k hk
  have hk' : ‖((A k).rank : 𝕜) - (A₀.rank : 𝕜)‖ < 1 := hk
  let d : ℤ := (A k).rank - A₀.rank
  have hcast : (((A k).rank : 𝕜) - (A₀.rank : 𝕜)) = ((d : ℝ) : 𝕜) := by simp [d]
  rw [hcast, RCLike.norm_ofReal, ← Int.cast_abs (R := ℝ)] at hk'
  have habs_lt : |d| < 1 := by exact_mod_cast hk'
  have habs_nonneg : 0 ≤ |d| := abs_nonneg d
  have hd0 : d = 0 := abs_eq_zero.mp (by omega)
  omega

/-- **Global Borel measurability of `Matrix.pinv`** over any `RCLike` field `𝕜` and arbitrary
finite index types `m` and `n`. -/
@[fun_prop]
theorem measurable_pinv_rclike :
    Measurable (Matrix.pinv : Matrix m n 𝕜 → Matrix n m 𝕜) := by
  classical
  have hfun : (Matrix.pinv : Matrix m n 𝕜 → Matrix n m 𝕜) =
      fun A ↦ (Aᴴ * A).hermitianPseudoInverse * Aᴴ := by
    ext1 A
    rw [pinv_eq_pinv_conjTranspose_mul_self_mul_conjTranspose,
      (isHermitian_conjTranspose_mul_self A).pinv_eq_hermitianPseudoInverse_rclike]
  rw [hfun]
  have hct : Measurable (conjTranspose : Matrix m n 𝕜 → Matrix n m 𝕜) :=
    continuous_id.matrix_conjTranspose.measurable
  have hgram : Measurable (fun A : Matrix m n 𝕜 ↦ Aᴴ * A) :=
    (continuous_fst.matrix_mul continuous_snd).measurable.comp (hct.prodMk measurable_id)
  exact (continuous_fst.matrix_mul continuous_snd).measurable.comp
    ((measurable_hermitianPseudoInverse.comp hgram).prodMk hct)

end StewartContinuity

/-! ### 5. Concrete `2 × 2` Constant-Rank Convergence and Rank-Drop Discontinuity Witnesses -/

section FinTwoWitnesses

private lemma rank_fin_two_top_row_one (c : ℝ) :
    (Matrix.of ![![(1 : ℝ), c], ![0, 0]]).rank = 1 := by
  refine le_antisymm ?_ ?_
  · rw [rank_le_iff_exists_eq_mul]
    refine ⟨Matrix.of ![![(1 : ℝ)], ![0]], Matrix.of ![![(1 : ℝ), c]], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · rw [le_rank_iff_exists_det_submatrix_ne_zero]
    let emb : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, Function.injective_of_subsingleton _⟩
    exact ⟨emb, emb, by simp [emb, det_unique]⟩

private lemma tendsto_inv_add_one_nat_real :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  have h : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [one_div] using h

private lemma tendsto_matrix_of_eval {m n : Type*} {B : ℕ → Matrix m n ℝ} {B₀ : Matrix m n ℝ}
    (h : ∀ i j, Tendsto (fun k ↦ B k i j) atTop (𝓝 (B₀ i j))) :
    Tendsto B atTop (𝓝 B₀) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j

/-- **Positive `2 × 2` constant-rank convergence witness**: the sequence
`A k = Matrix.of ![![1, ((k : ℝ) + 1)⁻¹], ![0, 0]]` in `Matrix (Fin 2) (Fin 2) ℝ` converges to
`A₀ = Matrix.of ![![1, 0], ![0, 0]]`, satisfies `(A k).rank = 1 = A₀.rank` for every `k : ℕ`, and
satisfies `Tendsto (fun k ↦ (A k).pinv) atTop (𝓝 A₀.pinv)`. -/
theorem tendsto_pinv_fin_two_const_rank :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ Matrix.of ![![1, ((k : ℝ) + 1)⁻¹], ![0, 0]]
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    Tendsto A atTop (𝓝 A₀) ∧ (∀ k, (A k).rank = 1) ∧ A₀.rank = 1 ∧
      Tendsto (fun k ↦ (A k).pinv) atTop (𝓝 A₀.pinv) := by
  intro A A₀
  have hA : Tendsto A atTop (𝓝 A₀) := tendsto_matrix_of_eval fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A, A₀, tendsto_inv_add_one_nat_real]
  have hrk : ∀ k, (A k).rank = 1 := fun k ↦ rank_fin_two_top_row_one (((k : ℝ) + 1)⁻¹)
  have hr₀ : A₀.rank = 1 := rank_fin_two_top_row_one 0
  refine ⟨hA, hrk, hr₀, tendsto_pinv_of_eventually_rank_eq hA ?_⟩
  exact Eventually.of_forall fun k ↦ by rw [hrk k, hr₀]

/-- Existential form of the `2 × 2` positive constant-rank pseudoinverse convergence witness. -/
theorem exists_tendsto_pinv_const_rank_fin_two :
    ∃ (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (A₀ : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ k, A k ≠ A₀) ∧ Tendsto A atTop (𝓝 A₀) ∧
        (∀ k, (A k).rank = 1) ∧ A₀.rank = 1 ∧
        Tendsto (fun k ↦ (A k).pinv) atTop (𝓝 A₀.pinv) := by
  obtain ⟨hA, hrk, hr₀, hpinv⟩ := tendsto_pinv_fin_two_const_rank
  refine ⟨_, _, fun k h ↦ ?_, hA, hrk, hr₀, hpinv⟩
  have h01 := congrFun (congrFun h 0) 1
  simp only [of_apply, cons_val_zero, cons_val_one, cons_val_fin_one] at h01
  exact inv_ne_zero (by positivity : (k : ℝ) + 1 ≠ 0) h01

/-- **Sharp `2 × 2` rank-drop discontinuity witness**: the diagonal sequence
`A k = Matrix.diagonal ![1, ((k : ℝ) + 1)⁻¹]` in `Matrix (Fin 2) (Fin 2) ℝ` converges to
`A₀ = Matrix.diagonal ![1, 0]`, has `(A k).rank = 2` for every `k : ℕ` while `A₀.rank = 1`, has
diverging `(1, 1)` pseudoinverse entry `(A k).pinv 1 1 = (k : ℝ) + 1` whereas `A₀.pinv 1 1 = 0`,
and satisfies `¬ Tendsto (fun k ↦ (A k).pinv) atTop (𝓝 A₀.pinv)`. -/
theorem not_tendsto_pinv_fin_two_rank_drop :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ Matrix.diagonal ![1, ((k : ℝ) + 1)⁻¹]
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    Tendsto A atTop (𝓝 A₀) ∧ (∀ k, (A k).rank = 2) ∧ A₀.rank = 1 ∧
      (∀ k, (A k).pinv 1 1 = (k : ℝ) + 1) ∧ A₀.pinv 1 1 = 0 ∧
      ¬ Tendsto (fun k ↦ (A k).pinv) atTop (𝓝 A₀.pinv) := by
  intro A A₀
  have hA : Tendsto A atTop (𝓝 A₀) := tendsto_matrix_of_eval fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A, A₀, tendsto_inv_add_one_nat_real]
  have hdet : ∀ k, (A k).det ≠ 0 := fun k ↦ by
    rw [det_diagonal, Fin.prod_univ_two]
    simp [inv_ne_zero (by positivity : (k : ℝ) + 1 ≠ 0)]
  have hrk : ∀ k, (A k).rank = 2 := fun k ↦ by simpa using rank_of_det_ne_zero (hdet k)
  have hA₀_eq : A₀ = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₀]
  have hr₀ : A₀.rank = 1 := hA₀_eq ▸ rank_fin_two_top_row_one 0
  have hpinv_k : ∀ k, (A k).pinv 1 1 = (k : ℝ) + 1 := fun k ↦ by
    have hu : IsUnit (A k) := (isUnit_iff_isUnit_det _).mpr (Ne.isUnit (hdet k))
    have hmul : A k * Matrix.diagonal ![1, (k : ℝ) + 1] = 1 := by
      rw [← diagonal_one]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, inv_mul_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0)]
    have hinv_eq : (A k)⁻¹ = Matrix.diagonal ![1, (k : ℝ) + 1] := inv_eq_right_inv hmul
    rw [IsUnit.pinv_eq_inv hu, hinv_eq]
    simp
  have hpinv_0 : A₀.pinv 1 1 = 0 := by rw [hA₀_eq, pinv_fin_two_proj]; simp
  refine ⟨hA, hrk, hr₀, hpinv_k, hpinv_0, fun hcont ↦ ?_⟩
  obtain ⟨k, hk⟩ := ((tendsto_pinv_iff_eventually_rank_eq hA).mp hcont).exists
  rw [hrk k, hr₀] at hk
  omega

/-- Existential form of the `2 × 2` rank-drop discontinuity witness for `Matrix.pinv`. -/
theorem exists_not_tendsto_pinv_rank_drop_fin_two :
    ∃ (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (A₀ : Matrix (Fin 2) (Fin 2) ℝ),
      Tendsto A atTop (𝓝 A₀) ∧ (∀ k, (A k).rank = 2) ∧ A₀.rank = 1 ∧
        ¬ Tendsto (fun k ↦ (A k).pinv) atTop (𝓝 A₀.pinv) := by
  obtain ⟨hA, hrk, hr₀, _, _, hnot⟩ := not_tendsto_pinv_fin_two_rank_drop
  exact ⟨_, _, hA, hrk, hr₀, hnot⟩

end FinTwoWitnesses

end Matrix
