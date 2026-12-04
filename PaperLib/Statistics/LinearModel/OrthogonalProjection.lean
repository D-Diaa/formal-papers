module

public import PaperLib.LinearAlgebra.Matrix.BorderedGram
public import PaperLib.LinearAlgebra.Matrix.OrthogonalProjectionMinor
public import PaperLib.Statistics.LinearModel.MultipleOLS

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthogonal Projection Matrices, Annihilators, and Euclidean Subspace Bridge

Statistical linear-model API for the canonical column-space orthogonal projection (hat) matrix
`Matrix.colProjMatrix X = X * (Matrix.colGram X)⁻¹ * Xᵀ` and orthogonal-complement (annihilator /
residual-maker) matrix `Matrix.orthProjMatrix X = 1 - Matrix.colProjMatrix X` (defined in
`PaperLib.LinearAlgebra.Matrix.BorderedGram`) for a real design matrix `X : Matrix ι κ ℝ` over
arbitrary finite observation and predictor index types `[Fintype ι]` and `[Fintype κ]`.

This leaf bridges `ProbabilityTheory.gramMatrix` / `ProbabilityTheory.multipleOlsEstimate` /
`ProbabilityTheory.multipleOlsResidual` / `ProbabilityTheory.olsObjective` to
`Matrix.colGram` / `Matrix.lsCoeffs` / `Matrix.colProjMatrix` / `Matrix.orthProjMatrix`, and
proves column-space annihilation, quadratic-form characterization of column-space membership,
range invariance, empty-predictor specialization, trace rank-nullity formulas, exact agreement with
`Submodule.starProjectionMatrix` on `EuclideanSpace ℝ ι`, and existence of an orthonormal-row
annihilator factor $C_X \in \mathbb{R}^{(|\iota| - |\kappa|) \times \iota}$ with
$C_X C_X^{\mathsf{T}} = I$, $C_X^{\mathsf{T}} C_X = M_X$, $C_X X = 0$, and
$\ker(C_X) = \mathrm{ran}(X)$.

## Main declarations

- `ProbabilityTheory.gramMatrix_eq_colGram`, `ProbabilityTheory.multipleOlsEstimate_eq_lsCoeffs`,
  `ProbabilityTheory.posDef_colGram_of_isUnit_det`: bridges between `MultipleOLS` and
  `BorderedGram`.
- `ProbabilityTheory.orthProjMatrix_mul_eq_zero`,
  `ProbabilityTheory.transpose_mul_orthProjMatrix_eq_zero`: full-rank column-space annihilation.
- `ProbabilityTheory.colProjMatrix_mulVec_eq_fitted`,
  `ProbabilityTheory.orthProjMatrix_mulVec_eq_residual`,
  `ProbabilityTheory.dotProduct_orthProjMatrix_mulVec_eq_sum_sq`,
  `ProbabilityTheory.dotProduct_orthProjMatrix_mulVec_eq_olsObjective`,
  `ProbabilityTheory.dotProduct_orthProjMatrix_mulVec_nonneg`,
  `ProbabilityTheory.dotProduct_orthProjMatrix_mulVec_eq_zero_iff`,
  `ProbabilityTheory.dotProduct_orthProjMatrix_mulVec_pos_iff`: action on response vectors and
  quadratic-form characterization of column-space membership.
- `ProbabilityTheory.orthProjMatrix_mul_eq_zero_iff`,
  `ProbabilityTheory.orthProjMatrix_eq_of_range_eq`, `ProbabilityTheory.orthProjMatrix_eq_iff`,
  `ProbabilityTheory.colProjMatrix_of_isEmpty`, `ProbabilityTheory.orthProjMatrix_of_isEmpty`,
  `ProbabilityTheory.trace_colProjMatrix`, `ProbabilityTheory.trace_orthProjMatrix`,
  `ProbabilityTheory.orthProjMatrix_ne_zero`: range invariance, empty-predictor specialization,
  and trace rank-nullity formulas.
- `ProbabilityTheory.colProjMatrix_eq_starProjectionMatrix`,
  `ProbabilityTheory.orthProjMatrix_eq_starProjectionMatrix_orthogonal`,
  `ProbabilityTheory.exists_orthonormal_annihilator`: agreement with
  `Submodule.starProjectionMatrix` on `EuclideanSpace ℝ ι` and existence of an orthonormal-row
  annihilator matrix $C_X$.
- `ProbabilityTheory.orthProjMatrix_fin_three_two_witness`,
  `ProbabilityTheory.orthProjMatrix_fin_two_empty_witness`: concrete full-rank and
  empty-predictor witnesses.
-/

public section

open scoped Matrix InnerProductSpace

namespace ProbabilityTheory

/-! ### `MultipleOLS`–`BorderedGram` Bridges and Column Annihilation -/

section BridgesAndAnnihilation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- `ProbabilityTheory.gramMatrix X` coincides with `Matrix.colGram X`. -/
theorem gramMatrix_eq_colGram (X : Matrix ι κ ℝ) :
    gramMatrix X = Matrix.colGram X := by
  rw [gramMatrix_def, Matrix.colGram_def]

/-- `ProbabilityTheory.multipleOlsEstimate X y` coincides with `Matrix.lsCoeffs X y`. -/
theorem multipleOlsEstimate_eq_lsCoeffs (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    multipleOlsEstimate X y = Matrix.lsCoeffs X y := by
  rw [multipleOlsEstimate_def, Matrix.lsCoeffs_def, gramMatrix_eq_colGram]

/-- Invertibility of `(gramMatrix X).det` implies positive definiteness of `Matrix.colGram X`. -/
theorem posDef_colGram_of_isUnit_det {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) :
    (Matrix.colGram X).PosDef := by
  rw [← gramMatrix_eq_colGram]
  exact (posDef_gramMatrix_iff_injective X).mpr ((isUnit_det_gramMatrix_iff_injective X).mp hX)

/-- Left-multiplication of `X` by `Matrix.orthProjMatrix X` vanishes when
`IsUnit (gramMatrix X).det`. -/
theorem orthProjMatrix_mul_eq_zero [DecidableEq ι] {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) :
    Matrix.orthProjMatrix X * X = 0 := by
  rw [Matrix.orthProjMatrix_def, Matrix.sub_mul, Matrix.one_mul,
    Matrix.colProjMatrix_mul (posDef_colGram_of_isUnit_det hX), sub_self]

/-- Right-multiplication of `Xᵀ` by `Matrix.orthProjMatrix X` vanishes when
`IsUnit (gramMatrix X).det`. -/
theorem transpose_mul_orthProjMatrix_eq_zero [DecidableEq ι] {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) :
    Xᵀ * Matrix.orthProjMatrix X = 0 := by
  have h := congrArg Matrix.transpose (orthProjMatrix_mul_eq_zero hX)
  simpa [Matrix.transpose_mul, Matrix.transpose_orthProjMatrix] using h

end BridgesAndAnnihilation

/-! ### OLS Residual Action and Quadratic Form Characterization -/

section QuadraticFormBridge

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Applying `Matrix.colProjMatrix X` to `y` yields the fitted vector
`X *ᵥ multipleOlsEstimate X y`. -/
theorem colProjMatrix_mulVec_eq_fitted (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    Matrix.colProjMatrix X *ᵥ y = X *ᵥ multipleOlsEstimate X y := by
  rw [Matrix.colProjMatrix_mulVec_eq, multipleOlsEstimate_eq_lsCoeffs]

/-- Applying `Matrix.orthProjMatrix X` to `y` yields the OLS residual vector
`multipleOlsResidual X y`. -/
theorem orthProjMatrix_mulVec_eq_residual [DecidableEq ι] (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    Matrix.orthProjMatrix X *ᵥ y = multipleOlsResidual X y := by
  rw [Matrix.orthProjMatrix_mulVec_eq, ← multipleOlsEstimate_eq_lsCoeffs, multipleOlsResidual_def]
  rfl

/-- Under full column rank, the quadratic form $y^{\mathsf{T}} M_X y$ equals the Euclidean sum of
squares of $M_X y$. -/
theorem dotProduct_orthProjMatrix_mulVec_eq_sum_sq [DecidableEq ι] {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) :
    y ⬝ᵥ (Matrix.orthProjMatrix X *ᵥ y) = ∑ i : ι, (Matrix.orthProjMatrix X *ᵥ y) i ^ 2 := by
  have hidem : (Matrix.orthProjMatrix X)ᵀ * Matrix.orthProjMatrix X = Matrix.orthProjMatrix X := by
    rw [Matrix.transpose_orthProjMatrix,
      Matrix.orthProjMatrix_mul_self (posDef_colGram_of_isUnit_det hX)]
  calc
    y ⬝ᵥ (Matrix.orthProjMatrix X *ᵥ y)
      = y ⬝ᵥ (((Matrix.orthProjMatrix X)ᵀ * Matrix.orthProjMatrix X) *ᵥ y) := by rw [hidem]
    _ = y ⬝ᵥ ((Matrix.orthProjMatrix X)ᵀ *ᵥ (Matrix.orthProjMatrix X *ᵥ y)) := by
          rw [Matrix.mulVec_mulVec]
    _ = (Matrix.orthProjMatrix X *ᵥ y) ⬝ᵥ (Matrix.orthProjMatrix X *ᵥ y) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = ∑ i : ι, (Matrix.orthProjMatrix X *ᵥ y) i ^ 2 := by
          simp [dotProduct, sq]

/-- Under full column rank, the quadratic form $y^{\mathsf{T}} M_X y$ equals the minimum OLS
sum-of-squared-errors objective `olsObjective X y (multipleOlsEstimate X y)`. -/
theorem dotProduct_orthProjMatrix_mulVec_eq_olsObjective [DecidableEq ι] {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) :
    y ⬝ᵥ (Matrix.orthProjMatrix X *ᵥ y) = olsObjective X y (multipleOlsEstimate X y) := by
  rw [dotProduct_orthProjMatrix_mulVec_eq_sum_sq hX y, orthProjMatrix_mulVec_eq_residual]
  rfl

/-- Nonnegativity of the residual projector quadratic form $0 \le y^{\mathsf{T}} M_X y$. -/
theorem dotProduct_orthProjMatrix_mulVec_nonneg [DecidableEq ι] {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) :
    0 ≤ y ⬝ᵥ (Matrix.orthProjMatrix X *ᵥ y) := by
  rw [dotProduct_orthProjMatrix_mulVec_eq_olsObjective hX y]
  exact olsObjective_nonneg X y _

/-- Under full column rank, $y^{\mathsf{T}} M_X y = 0$ holds if and only if $y$ lies in the
column space `LinearMap.range X.mulVecLin`. -/
theorem dotProduct_orthProjMatrix_mulVec_eq_zero_iff [DecidableEq ι] {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) :
    y ⬝ᵥ (Matrix.orthProjMatrix X *ᵥ y) = 0 ↔ y ∈ LinearMap.range X.mulVecLin := by
  refine ⟨fun h0 ↦ ?_, fun hy ↦ ?_⟩
  · rw [dotProduct_orthProjMatrix_mulVec_eq_sum_sq hX y,
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at h0
    refine ⟨multipleOlsEstimate X y, ?_⟩
    ext i
    have hi : (Matrix.orthProjMatrix X *ᵥ y) i = 0 :=
      sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i))
    rw [orthProjMatrix_mulVec_eq_residual, multipleOlsResidual_apply, sub_eq_zero] at hi
    exact hi.symm
  · rcases hy with ⟨β, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec β (Matrix.orthProjMatrix X) X,
      orthProjMatrix_mul_eq_zero hX, Matrix.zero_mulVec, dotProduct_zero]

/-- Under full column rank, $0 < y^{\mathsf{T}} M_X y$ holds if and only if $y$ lies outside the
column space `LinearMap.range X.mulVecLin`. -/
theorem dotProduct_orthProjMatrix_mulVec_pos_iff [DecidableEq ι] {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) :
    0 < y ⬝ᵥ (Matrix.orthProjMatrix X *ᵥ y) ↔ y ∉ LinearMap.range X.mulVecLin := by
  rw [lt_iff_le_and_ne, and_iff_right (dotProduct_orthProjMatrix_mulVec_nonneg hX y), ne_comm,
    not_iff_not, dotProduct_orthProjMatrix_mulVec_eq_zero_iff hX y]

end QuadraticFormBridge

/-! ### Range Characterization, Empty Predictors, and Trace Identities -/

section RangeAndTrace

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Under full column rank of `X`, `Matrix.orthProjMatrix X * A = 0` holds if and only if the
column space of `A` is contained in the column space of `X`. -/
theorem orthProjMatrix_mul_eq_zero_iff [DecidableEq ι] [Fintype μ] {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (A : Matrix ι μ ℝ) :
    Matrix.orthProjMatrix X * A = 0 ↔
      LinearMap.range A.mulVecLin ≤ LinearMap.range X.mulVecLin := by
  classical
  refine ⟨fun h0 y hy ↦ ?_, fun hle ↦ ?_⟩
  · rcases hy with ⟨v, rfl⟩
    rw [← dotProduct_orthProjMatrix_mulVec_eq_zero_iff hX, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec v (Matrix.orthProjMatrix X) A, h0, Matrix.zero_mulVec, dotProduct_zero]
  · ext i l
    have hmem : A.mulVecLin (Pi.single l 1) ∈ LinearMap.range X.mulVecLin :=
      hle ⟨Pi.single l 1, rfl⟩
    rcases hmem with ⟨β, hβ⟩
    have hmul : (Matrix.orthProjMatrix X * A) *ᵥ Pi.single l 1 = 0 := by
      rw [← Matrix.mulVec_mulVec, show A *ᵥ Pi.single l 1 = A.mulVecLin (Pi.single l 1) from rfl,
        ← hβ, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec β (Matrix.orthProjMatrix X) X,
        orthProjMatrix_mul_eq_zero hX, Matrix.zero_mulVec]
    have hi := congrFun hmul i
    simpa using hi

/-- Two full-column-rank design matrices with the same column space induce identical orthogonal
complement projection matrices. -/
theorem orthProjMatrix_eq_of_range_eq [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    {X₁ : Matrix ι κ ℝ} (hX₁ : IsUnit (gramMatrix X₁).det)
    {X₂ : Matrix ι μ ℝ} (hX₂ : IsUnit (gramMatrix X₂).det)
    (hrange : LinearMap.range X₁.mulVecLin = LinearMap.range X₂.mulVecLin) :
    Matrix.orthProjMatrix X₁ = Matrix.orthProjMatrix X₂ := by
  have h12 : Matrix.orthProjMatrix X₁ * X₂ = 0 :=
    (orthProjMatrix_mul_eq_zero_iff hX₁ X₂).mpr hrange.ge
  have h21 : Matrix.orthProjMatrix X₂ * X₁ = 0 :=
    (orthProjMatrix_mul_eq_zero_iff hX₂ X₁).mpr hrange.le
  have hp12 : Matrix.colProjMatrix X₁ * X₂ = X₂ := by
    rw [Matrix.orthProjMatrix_def, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h12
    exact h12.symm
  have hp21 : Matrix.colProjMatrix X₂ * X₁ = X₁ := by
    rw [Matrix.orthProjMatrix_def, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h21
    exact h21.symm
  have hpp1 : Matrix.colProjMatrix X₁ * Matrix.colProjMatrix X₂ = Matrix.colProjMatrix X₂ := by
    rw [Matrix.colProjMatrix_def X₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp12]
  have hpp2 : Matrix.colProjMatrix X₂ * Matrix.colProjMatrix X₁ = Matrix.colProjMatrix X₁ := by
    rw [Matrix.colProjMatrix_def X₁, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp21]
  have hsym : Matrix.colProjMatrix X₁ * Matrix.colProjMatrix X₂ =
      Matrix.colProjMatrix X₂ * Matrix.colProjMatrix X₁ := by
    have ht := congrArg Matrix.transpose hpp1
    rw [Matrix.transpose_mul, Matrix.transpose_colProjMatrix,
      Matrix.transpose_colProjMatrix] at ht
    rw [← ht, hpp2]
  have hp_eq : Matrix.colProjMatrix X₁ = Matrix.colProjMatrix X₂ := by
    rw [← hpp2, ← hsym, hpp1]
  rw [Matrix.orthProjMatrix_def, Matrix.orthProjMatrix_def, hp_eq]

/-- Two full-column-rank design matrices have equal orthogonal-complement projection matrices if
and only if they have the same column space. -/
theorem orthProjMatrix_eq_iff [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    {X₁ : Matrix ι κ ℝ} (hX₁ : IsUnit (gramMatrix X₁).det)
    {X₂ : Matrix ι μ ℝ} (hX₂ : IsUnit (gramMatrix X₂).det) :
    Matrix.orthProjMatrix X₁ = Matrix.orthProjMatrix X₂ ↔
      LinearMap.range X₁.mulVecLin = LinearMap.range X₂.mulVecLin := by
  refine ⟨fun heq ↦ le_antisymm ?_ ?_, orthProjMatrix_eq_of_range_eq hX₁ hX₂⟩
  · rw [← orthProjMatrix_mul_eq_zero_iff hX₂ X₁, ← heq]
    exact orthProjMatrix_mul_eq_zero hX₁
  · rw [← orthProjMatrix_mul_eq_zero_iff hX₁ X₂, heq]
    exact orthProjMatrix_mul_eq_zero hX₂

/-- When the predictor index type `κ` is empty, `Matrix.colProjMatrix X = 0`. -/
theorem colProjMatrix_of_isEmpty [IsEmpty κ] (X : Matrix ι κ ℝ) :
    Matrix.colProjMatrix X = 0 := by
  ext i j
  simp [Matrix.colProjMatrix_def, Matrix.mul_apply]

/-- When the predictor index type `κ` is empty, `Matrix.orthProjMatrix X = 1`. -/
theorem orthProjMatrix_of_isEmpty [DecidableEq ι] [IsEmpty κ] (X : Matrix ι κ ℝ) :
    Matrix.orthProjMatrix X = 1 := by
  rw [Matrix.orthProjMatrix_def, colProjMatrix_of_isEmpty, sub_zero]

/-- Under full column rank, the trace of `Matrix.colProjMatrix X` equals `Fintype.card κ`. -/
theorem trace_colProjMatrix {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) :
    (Matrix.colProjMatrix X).trace = (Fintype.card κ : ℝ) := by
  rw [Matrix.colProjMatrix_def, Matrix.trace_mul_comm (X * (Matrix.colGram X)⁻¹) Xᵀ,
    ← Matrix.mul_assoc, ← Matrix.colGram_def, ← gramMatrix_eq_colGram,
    Matrix.mul_nonsing_inv _ hX, Matrix.trace_one]

/-- Under full column rank, the trace of `Matrix.orthProjMatrix X` equals
`(Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)`. -/
theorem trace_orthProjMatrix [DecidableEq ι] {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) :
    (Matrix.orthProjMatrix X).trace = (Fintype.card ι : ℝ) - (Fintype.card κ : ℝ) := by
  rw [Matrix.orthProjMatrix_def, Matrix.trace_sub, Matrix.trace_one, trace_colProjMatrix hX]

/-- Under full column rank and strict dimension gap `Fintype.card κ < Fintype.card ι`,
`Matrix.orthProjMatrix X` is nonzero. -/
theorem orthProjMatrix_ne_zero [DecidableEq ι] {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (hcard : Fintype.card κ < Fintype.card ι) :
    Matrix.orthProjMatrix X ≠ 0 := by
  intro h0
  have htr := trace_orthProjMatrix hX
  rw [h0, Matrix.trace_zero] at htr
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) - (Fintype.card κ : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr hcard)
  linarith

end RangeAndTrace

/-! ### Euclidean Subspace Projection Bridge and Orthonormal Annihilator Factor -/

section EuclideanProjectionAndAnnihilator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Under full column rank, `Matrix.colProjMatrix X` coincides with `W.starProjectionMatrix` for
the column space `W = LinearMap.range (Matrix.toEuclideanLin X)` in `EuclideanSpace ℝ ι`. -/
theorem colProjMatrix_eq_starProjectionMatrix {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) :
    Matrix.colProjMatrix X = (LinearMap.range (Matrix.toEuclideanLin X)).starProjectionMatrix := by
  set W : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range (Matrix.toEuclideanLin X)
  apply Matrix.toEuclideanLin.injective
  ext x i
  have hw_mem : W.starProjection x ∈ W := Submodule.starProjection_apply_mem W x
  rcases hw_mem with ⟨u, hu⟩
  have hdiff_orth : x - W.starProjection x ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal x
  set β : κ → ℝ := multipleOlsEstimate X x.ofLp
  set δ : κ → ℝ := β - u.ofLp
  have horth_inner : ⟪x - W.starProjection x, Matrix.toEuclideanLin X (WithLp.toLp 2 δ)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' W _).mp hdiff_orth _
      ⟨WithLp.toLp 2 δ, rfl⟩
  have hres_orth : (X *ᵥ δ) ⬝ᵥ (x.ofLp - Matrix.colProjMatrix X *ᵥ x.ofLp) = 0 := by
    rw [colProjMatrix_mulVec_eq_fitted, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
    have hmul : Xᵀ *ᵥ (x.ofLp - X *ᵥ multipleOlsEstimate X x.ofLp) = 0 :=
      transpose_mulVec_multipleOlsResidual hX x.ofLp
    rw [hmul, dotProduct_zero]
  have hstar_vec : W.starProjectionMatrix *ᵥ x.ofLp = X *ᵥ u.ofLp := by
    rw [Submodule.starProjectionMatrix_mulVec, WithLp.toLp_ofLp, ← hu]
    rfl
  have hsub_eq :
      (x.ofLp - W.starProjectionMatrix *ᵥ x.ofLp) -
        (x.ofLp - Matrix.colProjMatrix X *ᵥ x.ofLp) = X *ᵥ δ := by
    ext j
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hstar_vec, colProjMatrix_mulVec_eq_fitted]
    simp only [δ, β, Matrix.mulVec_sub, Pi.sub_apply]
    ring
  have hdot1 : (X *ᵥ δ) ⬝ᵥ (x.ofLp - W.starProjectionMatrix *ᵥ x.ofLp) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth_inner
    have hcomm : (X *ᵥ δ) ⬝ᵥ (x.ofLp - W.starProjectionMatrix *ᵥ x.ofLp) =
        (x.ofLp - W.starProjectionMatrix *ᵥ x.ofLp) ⬝ᵥ (X *ᵥ δ) := dotProduct_comm _ _
    rw [hcomm]
    simpa [Submodule.starProjectionMatrix_mulVec, Matrix.toLpLin_apply, dotProduct, mul_comm] using
      horth_inner
  have hsq_sum : ∑ j : ι, (X *ᵥ δ) j ^ 2 = 0 := by
    have hdiff_dot :
        (X *ᵥ δ) ⬝ᵥ ((x.ofLp - W.starProjectionMatrix *ᵥ x.ofLp) -
          (x.ofLp - Matrix.colProjMatrix X *ᵥ x.ofLp)) = 0 := by
      rw [dotProduct_sub, hdot1, hres_orth, sub_zero]
    rw [hsub_eq] at hdiff_dot
    simpa [dotProduct, sq] using hdiff_dot
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)] at hsq_sum
  have hXδ : X *ᵥ δ = 0 := by
    ext j
    exact sq_eq_zero_iff.mp (hsq_sum j (Finset.mem_univ j))
  have hvec_eq : Matrix.colProjMatrix X *ᵥ x.ofLp = W.starProjectionMatrix *ᵥ x.ofLp := by
    have hzero : (Matrix.colProjMatrix X *ᵥ x.ofLp) - (W.starProjectionMatrix *ᵥ x.ofLp) = 0 := by
      have hid : (Matrix.colProjMatrix X *ᵥ x.ofLp) - (W.starProjectionMatrix *ᵥ x.ofLp) =
          (x.ofLp - W.starProjectionMatrix *ᵥ x.ofLp) -
            (x.ofLp - Matrix.colProjMatrix X *ᵥ x.ofLp) := by
        abel
      rw [hid, hsub_eq, hXδ]
    exact sub_eq_zero.mp hzero
  change (Matrix.colProjMatrix X *ᵥ x.ofLp) i = (W.starProjectionMatrix *ᵥ x.ofLp) i
  exact congrFun hvec_eq i

/-- Under full column rank, `Matrix.orthProjMatrix X` coincides with `Wᗮ.starProjectionMatrix` for
the column space `W = LinearMap.range (Matrix.toEuclideanLin X)` in `EuclideanSpace ℝ ι`. -/
theorem orthProjMatrix_eq_starProjectionMatrix_orthogonal {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) :
    Matrix.orthProjMatrix X =
      (LinearMap.range (Matrix.toEuclideanLin X))ᗮ.starProjectionMatrix := by
  rw [Submodule.starProjectionMatrix_orthogonal, ← colProjMatrix_eq_starProjectionMatrix hX,
    Matrix.orthProjMatrix_def]

/-- **Existence of an orthonormal-row annihilator factor $C_X$.** Whenever `X : Matrix ι κ ℝ` has
injective column map (`Function.Injective X.mulVec`), there exists a matrix
`C : Matrix (Fin (Fintype.card ι - Fintype.card κ)) ι ℝ` with orthonormal rows (`C * Cᵀ = 1`),
factoring `Matrix.orthProjMatrix X = Cᵀ * C`, annihilating `X` (`C * X = 0`), and satisfying
`LinearMap.ker C.mulVecLin = LinearMap.range X.mulVecLin`. -/
theorem exists_orthonormal_annihilator {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) :
    ∃ C : Matrix (Fin (Fintype.card ι - Fintype.card κ)) ι ℝ,
      C * Cᵀ = 1 ∧
      Cᵀ * C = Matrix.orthProjMatrix X ∧
      C * X = 0 ∧
      LinearMap.ker C.mulVecLin = LinearMap.range X.mulVecLin := by
  have hX_det : IsUnit (gramMatrix X).det :=
    (isUnit_det_gramMatrix_iff_injective X).mpr hX
  set W : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range (Matrix.toEuclideanLin X)
  have hinj_lin : Function.Injective (Matrix.toEuclideanLin X) := by
    intro u v huv
    have hof : X *ᵥ u.ofLp = X *ᵥ v.ofLp := by
      simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp huv
    exact WithLp.ofLp_injective 2 (hX hof)
  have hfin_W : Module.finrank ℝ W = Fintype.card κ := by
    rw [LinearMap.finrank_range_of_inj hinj_lin, finrank_euclideanSpace]
  have hfin_orth : Module.finrank ℝ Wᗮ = Fintype.card ι - Fintype.card κ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [hfin_W, finrank_euclideanSpace] at hsum
    omega
  let b : OrthonormalBasis (Fin (Fintype.card ι - Fintype.card κ)) ℝ Wᗮ :=
    (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hfin_orth)
  let C : Matrix (Fin (Fintype.card ι - Fintype.card κ)) ι ℝ :=
    Matrix.of fun r j ↦ star ((b r : EuclideanSpace ℝ ι) j)
  obtain ⟨hCCT, hW_orth⟩ :=
    Submodule.starProjectionMatrix_eq_conjTranspose_mul_of_orthonormalBasis Wᗮ b
  have hCCT' : C * Cᵀ = 1 := by
    simpa [C, Matrix.conjTranspose_eq_transpose_of_trivial] using hCCT
  have hCTC : Cᵀ * C = Matrix.orthProjMatrix X := by
    rw [orthProjMatrix_eq_starProjectionMatrix_orthogonal hX_det]
    simpa [C, Matrix.conjTranspose_eq_transpose_of_trivial] using hW_orth.symm
  have hCX : C * X = 0 := by
    ext r k
    have hbr_orth : (b r : EuclideanSpace ℝ ι) ∈ Wᗮ := (b r).2
    have hcol_mem : Matrix.toEuclideanLin X (WithLp.toLp 2 (Pi.single k 1)) ∈ W :=
      ⟨WithLp.toLp 2 (Pi.single k 1), rfl⟩
    have hinner :
        ⟪(b r : EuclideanSpace ℝ ι),
          Matrix.toEuclideanLin X (WithLp.toLp 2 (Pi.single k 1))⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' W _).mp hbr_orth _ hcol_mem
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [C, Matrix.mul_apply, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, mul_comm] using
      hinner
  have hker : LinearMap.ker C.mulVecLin = LinearMap.range X.mulVecLin := by
    ext y
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, LinearMap.mem_range]
    refine ⟨fun hCy ↦ ?_, ?_⟩
    · have horth_y : Matrix.orthProjMatrix X *ᵥ y = 0 := by
        rw [← hCTC, ← Matrix.mulVec_mulVec, hCy, Matrix.mulVec_zero]
      refine ⟨multipleOlsEstimate X y, ?_⟩
      rw [orthProjMatrix_mulVec_eq_residual, multipleOlsResidual_def] at horth_y
      exact (sub_eq_zero.mp horth_y).symm
    · rintro ⟨β, rfl⟩
      rw [Matrix.mulVec_mulVec β C X, hCX, Matrix.zero_mulVec]
  exact ⟨C, hCCT', hCTC, hCX, hker⟩

end EuclideanProjectionAndAnnihilator

/-! ### Concrete `[Nontrivial]` Witnesses -/

section OrthogonalProjectionWitnesses

/-- Concrete full-rank `Fin 3 × Fin 2` witness: for `X = designMatrixTwo ![1, 1, 1] ![0, 1, 2]`
and `y = ![2, 0, 1]`, `Matrix.orthProjMatrix X` is idempotent of trace `1`, nonzero, and has
strictly positive quadratic form `y ⬝ᵥ (Matrix.orthProjMatrix X *ᵥ y) = 3 / 2 > 0`. -/
theorem orthProjMatrix_fin_three_two_witness :
    let X : Matrix (Fin 3) (Fin 2) ℝ := designMatrixTwo ![1, 1, 1] ![0, 1, 2]
    let y : Fin 3 → ℝ := ![2, 0, 1]
    IsUnit (gramMatrix X).det ∧
      Matrix.orthProjMatrix X * Matrix.orthProjMatrix X = Matrix.orthProjMatrix X ∧
      (Matrix.orthProjMatrix X).trace = 1 ∧
      Matrix.orthProjMatrix X ≠ 0 ∧
      0 < y ⬝ᵥ (Matrix.orthProjMatrix X *ᵥ y) := by
  intro X y
  have hdet : gramDetTwo (![1, 1, 1] : Fin 3 → ℝ) ![0, 1, 2] = 6 := by
    rw [gramDetTwo_def, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num
  have hunit : IsUnit (gramMatrix X).det := by
    rw [det_gramMatrix_designMatrixTwo, hdet, isUnit_iff_ne_zero]
    norm_num
  have htr : (Matrix.orthProjMatrix X).trace = 1 := by
    rw [trace_orthProjMatrix hunit, Fintype.card_fin, Fintype.card_fin]
    norm_num
  have hne : Matrix.orthProjMatrix X ≠ 0 :=
    orthProjMatrix_ne_zero hunit (by decide)
  have hnot_mem : y ∉ LinearMap.range X.mulVecLin := by
    rintro ⟨β, hβ⟩
    have h0 := congrFun hβ 0
    have h1 := congrFun hβ 1
    have h2 := congrFun hβ 2
    simp only [Matrix.mulVecLin_apply, X, y, designMatrixTwo_mulVec, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h1 h2
    linarith
  have hpos : 0 < y ⬝ᵥ (Matrix.orthProjMatrix X *ᵥ y) :=
    (dotProduct_orthProjMatrix_mulVec_pos_iff hunit y).mpr hnot_mem
  exact ⟨hunit, Matrix.orthProjMatrix_mul_self (posDef_colGram_of_isUnit_det hunit), htr, hne,
    hpos⟩

/-- Concrete empty-predictor `Fin 2 × Fin 0` witness: for `X = 0 : Matrix (Fin 2) (Fin 0) ℝ`
and `y = ![3, -4]`, `Matrix.orthProjMatrix X = 1`, `(Matrix.orthProjMatrix X).trace = 2`, and
`y ⬝ᵥ (Matrix.orthProjMatrix X *ᵥ y) = 25 > 0`. -/
theorem orthProjMatrix_fin_two_empty_witness :
    let X : Matrix (Fin 2) (Fin 0) ℝ := 0
    let y : Fin 2 → ℝ := ![3, -4]
    IsUnit (gramMatrix X).det ∧
      Matrix.orthProjMatrix X = 1 ∧
      (Matrix.orthProjMatrix X).trace = 2 ∧
      y ⬝ᵥ (Matrix.orthProjMatrix X *ᵥ y) = 25 := by
  intro X y
  have hunit : IsUnit (gramMatrix X).det := by
    simp [Matrix.det_isEmpty]
  have horth : Matrix.orthProjMatrix X = 1 := orthProjMatrix_of_isEmpty X
  have htr : (Matrix.orthProjMatrix X).trace = 2 := by
    rw [horth, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hquad : y ⬝ᵥ (Matrix.orthProjMatrix X *ᵥ y) = 25 := by
    rw [horth, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
    norm_num [y]
  exact ⟨hunit, horth, htr, hquad⟩

end OrthogonalProjectionWitnesses

end ProbabilityTheory
