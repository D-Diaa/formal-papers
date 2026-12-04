module

public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.MatrixNormal.Measurability
public import TauCeti.Probability.Distributions.MatrixNormal.PDF

import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Topology.Instances.Matrix

/-!
# Row-Partitioned Matrix-Normal Marginals, Conditional Kernels, and Density Factorization

Row-block marginals, Moore–Penrose regression means, generalized Schur-complement conditional
covariances, regular conditional distributions, and pointwise density factorizations for the
matrix-variate normal distribution `TauCeti.Probability.matrixNormalMeasure` on `(ι₁ ⊕ ι₂) × κ`
(Gupta and Nagar, *Matrix Variate Distributions*, Chapter 2, Theorem 2.3.12).

For any positive-semidefinite row covariance `U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ` and column
covariance `V : Matrix κ κ ℝ` (allowing singular observed blocks `U₂₂` and empty index sets):
1. row-block submatrix projections `Z ↦ Z.submatrix Sum.inl id` and `Z ↦ Z.submatrix Sum.inr id`
   push `matrixNormalMeasure M U V` to the corresponding block matrix-normal marginals;
2. `matrixNormalCondMean M U Y` defines the affine regression mean using
   `Matrix.covariancePseudoInverse`, specializing to `(U.submatrix Sum.inr Sum.inr)⁻¹` when the
   observed row block is positive definite and remaining invariant under positive scalar rescalings
   `c • U` (`c > 0`);
3. `matrixNormalCondKernel M U V` packages the conditional law
   `Y ↦ matrixNormalMeasure (matrixNormalCondMean M U Y) U.gaussianCondCov V` as an
   `IsMarkovKernel`, accompanied by the symmetric Schur-complement identity
   `gaussianCondCov_eq_sub_transpose_of_isSymm` and sign-sharpness inequality
   `gaussianCondCov_ne_add_transpose_of_posDef`;
4. `HasLaw.indepFun_matrixNormalResidual`, `map_snd_fst_matrixNormalMeasure`, and
   `condDistrib_matrixNormalMeasure` prove residual independence, joint `⊗ₘ` disintegration, and
   almost-everywhere identification of `ProbabilityTheory.condDistrib`;
5. for positive-definite `U` and `V`, `trace_fromRows_inv_mul_fromRows_of_posDef`,
   `matrixNormalPDFReal_fromRows_eq_mul`, and `matrixNormalPDFReal_fromRows_div_eq` upgrade the
   disintegration to an *everywhere* pointwise factorization and conditional ratio of the real
   matrix-normal Lebesgue density.

## Main declarations

- `PaperLib.ProbabilityTheory.map_submatrix_inl_matrixNormalMeasure`,
  `PaperLib.ProbabilityTheory.map_submatrix_inr_matrixNormalMeasure`: row-block marginals.
- `PaperLib.ProbabilityTheory.matrixNormalCondMean`,
  `PaperLib.ProbabilityTheory.matrixNormalCondMean_def`,
  `PaperLib.ProbabilityTheory.matrixNormalCondMean_of_posDef`,
  `PaperLib.ProbabilityTheory.matrixNormalCondMean_smul_cov`:
  matrix-normal conditional regression mean and positive-scalar invariance.
- `PaperLib.ProbabilityTheory.matrixNormalCondKernel`,
  `PaperLib.ProbabilityTheory.matrixNormalCondKernel_apply`,
  `PaperLib.ProbabilityTheory.instIsMarkovKernelMatrixNormalCondKernel`,
  `PaperLib.ProbabilityTheory.matrixNormalCondKernel_smul_cov`:
  matrix-normal conditional Markov kernel.
- `PaperLib.Matrix.gaussianCondCov_eq_sub_transpose_of_isSymm`,
  `PaperLib.Matrix.gaussianCondCov_ne_add_transpose_of_posDef`:
  symmetric Schur-complement formula and sign-sharpness inequality.
- `PaperLib.ProbabilityTheory.HasLaw.indepFun_matrixNormalResidual`,
  `PaperLib.ProbabilityTheory.map_snd_fst_matrixNormalMeasure`,
  `PaperLib.ProbabilityTheory.condDistrib_matrixNormalMeasure`:
  regression residual independence, joint disintegration, and regular conditional distribution.
- `PaperLib.ProbabilityTheory.trace_fromRows_inv_mul_fromRows_of_posDef`,
  `PaperLib.ProbabilityTheory.matrixNormalPDFReal_fromRows_eq_mul`,
  `PaperLib.ProbabilityTheory.matrixNormalPDFReal_fromRows_div_eq`:
  everywhere Mahalanobis trace decomposition and pointwise conditional PDF factorization.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal Kronecker Matrix MatrixOrder

/-! ### Symmetric Schur complement and sign sharpness -/

namespace PaperLib.Matrix

section SchurComplementSign

variable {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]

/-- For a symmetric partitioned matrix `U` with positive-definite lower-right block
`U.submatrix Sum.inr Sum.inr`, the conditional covariance `U.gaussianCondCov` takes the classical
symmetric Schur-complement form `U₁₁ - U₁₂ * U₂₂⁻¹ * U₁₂ᵀ`. -/
theorem gaussianCondCov_eq_sub_transpose_of_isSymm
    {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hU : U.IsSymm)
    (hU₂₂ : (U.submatrix Sum.inr Sum.inr).PosDef) :
    U.gaussianCondCov =
      U.submatrix Sum.inl Sum.inl -
        U.submatrix Sum.inl Sum.inr * (U.submatrix Sum.inr Sum.inr)⁻¹ *
          (U.submatrix Sum.inl Sum.inr)ᵀ := by
  rw [U.gaussianCondCov_of_posDef hU₂₂]
  have h₂₁ : U.submatrix Sum.inr Sum.inl = (U.submatrix Sum.inl Sum.inr)ᵀ := by
    ext j i
    exact (hU.apply (Sum.inr j) (Sum.inl i)).symm
  rw [h₂₁]

/-- Finite matrices over a standard Borel space form a standard Borel space. -/
scoped instance instStandardBorelSpaceMatrix {m n α : Type*} [Countable m] [Countable n]
    [MeasurableSpace α] [StandardBorelSpace α] : StandardBorelSpace (Matrix m n α) :=
  inferInstanceAs (StandardBorelSpace (m → n → α))

/-- **Sign sharpness of the Schur complement**: when `U` is symmetric, the observed block
`U.submatrix Sum.inr Sum.inr` is positive definite, and the cross-covariance block
`U.submatrix Sum.inl Sum.inr` is nonzero, the Schur complement strictly differs from the
sign-flipped expression `U₁₁ + U₁₂ * U₂₂⁻¹ * U₁₂ᵀ`. -/
theorem gaussianCondCov_ne_add_transpose_of_posDef
    {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hU : U.IsSymm)
    (hU₂₂ : (U.submatrix Sum.inr Sum.inr).PosDef)
    (hU₁₂ : U.submatrix Sum.inl Sum.inr ≠ 0) :
    U.gaussianCondCov ≠
      U.submatrix Sum.inl Sum.inl +
        U.submatrix Sum.inl Sum.inr * (U.submatrix Sum.inr Sum.inr)⁻¹ *
          (U.submatrix Sum.inl Sum.inr)ᵀ := by
  rw [gaussianCondCov_eq_sub_transpose_of_isSymm hU hU₂₂]
  intro heq
  let U₁₂ := U.submatrix Sum.inl Sum.inr
  let W := U₁₂ * (U.submatrix Sum.inr Sum.inr)⁻¹ * U₁₂ᵀ
  have hW_zero : W = 0 := by
    ext i k
    have hik := congrFun (congrFun heq i) k
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply] at hik ⊢
    change W i k = 0
    dsimp only [W, U₁₂]
    linarith
  have hexists : ∃ i : ι₁, ∃ j : ι₂, U₁₂ i j ≠ 0 := by
    by_contra! hall
    exact hU₁₂ (Matrix.ext hall)
  rcases hexists with ⟨i, j, hij⟩
  have hv_ne : U₁₂ i ≠ 0 := fun hv ↦ hij (congrFun hv j)
  have hpos : 0 < star (U₁₂ i) ⬝ᵥ ((U.submatrix Sum.inr Sum.inr)⁻¹ *ᵥ U₁₂ i) :=
    hU₂₂.inv.dotProduct_mulVec_pos hv_ne
  have hWii : W i i = star (U₁₂ i) ⬝ᵥ ((U.submatrix Sum.inr Sum.inr)⁻¹ *ᵥ U₁₂ i) := by
    simp only [W, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      star_trivial, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [← hWii, hW_zero, Matrix.zero_apply] at hpos
  exact lt_irrefl 0 hpos

end SchurComplementSign

end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory

open scoped PaperLib.Matrix

/-! ### Row-block marginals of a partitioned matrix normal law -/

section Marginals

variable {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ]

/-- **Upper row-block marginal of a matrix normal law**: for positive-semidefinite `U` and `V`,
extracting the `ι₁`-rows via `Z ↦ Z.submatrix Sum.inl id` pushes `matrixNormalMeasure M U V` to
`matrixNormalMeasure (M.submatrix Sum.inl id) (U.submatrix Sum.inl Sum.inl) V`. -/
theorem map_submatrix_inl_matrixNormalMeasure
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef) :
    (matrixNormalMeasure M U V).map (fun Z ↦ Z.submatrix Sum.inl id) =
      matrixNormalMeasure (M.submatrix Sum.inl id) (U.submatrix Sum.inl Sum.inl) V := by
  let P₁ : Matrix ι₁ (ι₁ ⊕ ι₂) ℝ := Matrix.fromCols 1 0
  let Iκ : Matrix κ κ ℝ := 1
  have hP₁ (Z : Matrix (ι₁ ⊕ ι₂) κ ℝ) : P₁ * Z * Iκ + 0 = Z.submatrix Sum.inl id := by
    have hZ : Matrix.fromRows (Z.submatrix Sum.inl id) (Z.submatrix Sum.inr id) = Z := by
      ext (a | a) b <;> rfl
    conv_lhs => rw [← hZ]
    simp [P₁, Iκ, Matrix.fromCols_mul_fromRows]
  have hU₁₁ : P₁ * U * P₁ᵀ = U.submatrix Sum.inl Sum.inl := by
    have hUb : Matrix.fromBlocks (U.submatrix Sum.inl Sum.inl) (U.submatrix Sum.inl Sum.inr)
        (U.submatrix Sum.inr Sum.inl) (U.submatrix Sum.inr Sum.inr) = U := by
      ext (a | a) (b | b) <;> rfl
    conv_lhs => rw [← hUb]
    simp [P₁, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows]
  have hmap := map_mul_mul_add_matrixNormalMeasure M hU hV P₁ Iκ 0
  have hV' : Iκᵀ * V * Iκ = V := by simp [Iκ]
  simpa only [hP₁, hU₁₁, hV'] using hmap

/-- **Lower row-block marginal of a matrix normal law**: for positive-semidefinite `U` and `V`,
extracting the `ι₂`-rows via `Z ↦ Z.submatrix Sum.inr id` pushes `matrixNormalMeasure M U V` to
`matrixNormalMeasure (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V`. -/
theorem map_submatrix_inr_matrixNormalMeasure
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef) :
    (matrixNormalMeasure M U V).map (fun Z ↦ Z.submatrix Sum.inr id) =
      matrixNormalMeasure (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V := by
  let P₂ : Matrix ι₂ (ι₁ ⊕ ι₂) ℝ := Matrix.fromCols 0 1
  let Iκ : Matrix κ κ ℝ := 1
  have hP₂ (Z : Matrix (ι₁ ⊕ ι₂) κ ℝ) : P₂ * Z * Iκ + 0 = Z.submatrix Sum.inr id := by
    have hZ : Matrix.fromRows (Z.submatrix Sum.inl id) (Z.submatrix Sum.inr id) = Z := by
      ext (a | a) b <;> rfl
    conv_lhs => rw [← hZ]
    simp [P₂, Iκ, Matrix.fromCols_mul_fromRows]
  have hU₂₂ : P₂ * U * P₂ᵀ = U.submatrix Sum.inr Sum.inr := by
    have hUb : Matrix.fromBlocks (U.submatrix Sum.inl Sum.inl) (U.submatrix Sum.inl Sum.inr)
        (U.submatrix Sum.inr Sum.inl) (U.submatrix Sum.inr Sum.inr) = U := by
      ext (a | a) (b | b) <;> rfl
    conv_lhs => rw [← hUb]
    simp [P₂, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows]
  have hmap := map_mul_mul_add_matrixNormalMeasure M hU hV P₂ Iκ 0
  have hV' : Iκᵀ * V * Iκ = V := by simp [Iκ]
  simpa only [hP₂, hU₂₂, hV'] using hmap

end Marginals

/-! ### Matrix-normal conditional mean and Markov kernel -/

section CondMeanAndKernel

variable {ι₁ ι₂ κ : Type*}

/-- The affine conditional mean of the `ι₁`-rows of a `(ι₁ ⊕ ι₂) × κ` matrix-normal random matrix
given observed `ι₂`-rows `Y`, defined via `Matrix.covariancePseudoInverse` so singular observed row
covariances are included. -/
def matrixNormalCondMean [Fintype ι₂] [DecidableEq ι₂]
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (Y : Matrix ι₂ κ ℝ) : Matrix ι₁ κ ℝ :=
  M.submatrix Sum.inl id +
    U.submatrix Sum.inl Sum.inr * (U.submatrix Sum.inr Sum.inr).covariancePseudoInverse *
      (Y - M.submatrix Sum.inr id)

/-- Defining equation for `matrixNormalCondMean`. -/
theorem matrixNormalCondMean_def [Fintype ι₂] [DecidableEq ι₂]
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (Y : Matrix ι₂ κ ℝ) :
    matrixNormalCondMean M U Y =
      M.submatrix Sum.inl id +
        U.submatrix Sum.inl Sum.inr * (U.submatrix Sum.inr Sum.inr).covariancePseudoInverse *
          (Y - M.submatrix Sum.inr id) := by
  rfl

/-- At the observed block mean `Y = M.submatrix Sum.inr id`, the conditional mean equals the prior
upper-block mean `M.submatrix Sum.inl id`. -/
@[simp, grind =]
theorem matrixNormalCondMean_self [Fintype ι₂] [DecidableEq ι₂]
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) :
    matrixNormalCondMean M U (M.submatrix Sum.inr id) = M.submatrix Sum.inl id := by
  simp [matrixNormalCondMean_def]

/-- When the observed row-covariance block `U.submatrix Sum.inr Sum.inr` is positive definite,
`matrixNormalCondMean` reduces to the ordinary inverse formula
`M₁ + U₁₂ * U₂₂⁻¹ * (Y - M₂)`. -/
theorem matrixNormalCondMean_of_posDef [Fintype ι₂] [DecidableEq ι₂]
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ}
    (hU₂₂ : (U.submatrix Sum.inr Sum.inr).PosDef) (Y : Matrix ι₂ κ ℝ) :
    matrixNormalCondMean M U Y =
      M.submatrix Sum.inl id +
        U.submatrix Sum.inl Sum.inr * (U.submatrix Sum.inr Sum.inr)⁻¹ *
          (Y - M.submatrix Sum.inr id) := by
  rw [matrixNormalCondMean_def, Matrix.covariancePseudoInverse_of_posDef hU₂₂]

/-- **Positive-scalar invariance of the conditional regression mean**: rescaling the joint row
covariance `U` by any `c > 0` leaves `matrixNormalCondMean` unchanged, because the cross-covariance
gain `U₁₂ * U₂₂⁺` is homogeneous of degree `0`. -/
theorem matrixNormalCondMean_smul_cov [Fintype ι₂] [DecidableEq ι₂]
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    {c : ℝ} (hc : 0 < c) (Y : Matrix ι₂ κ ℝ) :
    matrixNormalCondMean M (c • U) Y = matrixNormalCondMean M U Y := by
  rw [matrixNormalCondMean_def, matrixNormalCondMean_def]
  have hsub₁₂ : (c • U).submatrix Sum.inl Sum.inr = c • U.submatrix Sum.inl Sum.inr := rfl
  have hsub₂₂ : (c • U).submatrix Sum.inr Sum.inr = c • U.submatrix Sum.inr Sum.inr := rfl
  rw [hsub₁₂, hsub₂₂, Matrix.covariancePseudoInverse_smul _ hc.le]
  simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc.ne']

/-- When the observed row-covariance block vanishes, `matrixNormalCondMean` returns the
unconditional mean `M.submatrix Sum.inl id` at every `Y`. -/
@[simp]
theorem matrixNormalCondMean_of_submatrix_eq_zero [Fintype ι₂] [DecidableEq ι₂]
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ}
    (hU₂₂ : U.submatrix Sum.inr Sum.inr = 0) (Y : Matrix ι₂ κ ℝ) :
    matrixNormalCondMean M U Y = M.submatrix Sum.inl id := by
  simp [matrixNormalCondMean_def, hU₂₂]

variable [Fintype ι₁] [Fintype ι₂] [Fintype κ] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ]

/-- The **matrix-normal conditional Markov kernel** sending an observed lower row block
`Y : Matrix ι₂ κ ℝ` to `matrixNormalMeasure (matrixNormalCondMean M U Y) U.gaussianCondCov V`. -/
def matrixNormalCondKernel (M : Matrix (ι₁ ⊕ ι₂) κ ℝ)
    (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) (V : Matrix κ κ ℝ) :
    Kernel (Matrix ι₂ κ ℝ) (Matrix ι₁ κ ℝ) where
  toFun Y := matrixNormalMeasure (matrixNormalCondMean M U Y) U.gaussianCondCov V
  measurable' := by
    have hmean : Continuous fun Y : Matrix ι₂ κ ℝ ↦ matrixNormalCondMean M U Y := by
      rw [funext fun Y ↦ matrixNormalCondMean_def M U Y]
      exact continuous_const.add
        (continuous_const.matrix_mul (continuous_id.sub continuous_const))
    have hparams : Measurable fun Y : Matrix ι₂ κ ℝ ↦
        ((fun i j ↦ matrixNormalCondMean M U Y i j),
          ((fun i j ↦ U.gaussianCondCov i j), (fun i j ↦ V i j))) :=
      hmean.measurable.prodMk (measurable_const.prodMk measurable_const)
    have hcomp := measurable_matrixNormalMeasure.comp hparams
    have heq : ((fun p : (ι₁ → κ → ℝ) × (ι₁ → ι₁ → ℝ) × (κ → κ → ℝ) ↦
          matrixNormalMeasure (Matrix.of p.1) (Matrix.of p.2.1) (Matrix.of p.2.2)) ∘
        fun Y : Matrix ι₂ κ ℝ ↦
          ((fun i j ↦ matrixNormalCondMean M U Y i j),
            ((fun i j ↦ U.gaussianCondCov i j), (fun i j ↦ V i j)))) =
        fun Y ↦ matrixNormalMeasure (matrixNormalCondMean M U Y) U.gaussianCondCov V :=
      funext fun _ ↦ rfl
    exact heq ▸ hcomp

/-- Pointwise evaluation of `matrixNormalCondKernel`. -/
@[simp, grind =]
theorem matrixNormalCondKernel_apply (M : Matrix (ι₁ ⊕ ι₂) κ ℝ)
    (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) (V : Matrix κ κ ℝ) (Y : Matrix ι₂ κ ℝ) :
    matrixNormalCondKernel M U V Y =
      matrixNormalMeasure (matrixNormalCondMean M U Y) U.gaussianCondCov V := by
  rfl

/-- `matrixNormalCondKernel M U V` is a Markov kernel for all matrix parameters `M`, `U`, `V`. -/
instance instIsMarkovKernelMatrixNormalCondKernel (M : Matrix (ι₁ ⊕ ι₂) κ ℝ)
    (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) (V : Matrix κ κ ℝ) :
    IsMarkovKernel (matrixNormalCondKernel M U V) where
  isProbabilityMeasure Y := by
    rw [matrixNormalCondKernel_apply]
    infer_instance

/-- Rescaling `U` by `c > 0` leaves the conditional mean invariant and scales the conditional row
covariance by `c`. -/
theorem matrixNormalCondKernel_smul_cov (M : Matrix (ι₁ ⊕ ι₂) κ ℝ)
    (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) (V : Matrix κ κ ℝ) {c : ℝ} (hc : 0 < c)
    (Y : Matrix ι₂ κ ℝ) :
    matrixNormalCondKernel M (c • U) V Y =
      matrixNormalMeasure (matrixNormalCondMean M U Y) (c • U.gaussianCondCov) V := by
  rw [matrixNormalCondKernel_apply, matrixNormalCondMean_smul_cov M U hc Y]
  congr 2
  rw [Matrix.gaussianCondCov_def, Matrix.gaussianCondCov_def]
  have hsub₁₁ : (c • U).submatrix Sum.inl Sum.inl = c • U.submatrix Sum.inl Sum.inl := rfl
  have hsub₁₂ : (c • U).submatrix Sum.inl Sum.inr = c • U.submatrix Sum.inl Sum.inr := rfl
  have hsub₂₁ : (c • U).submatrix Sum.inr Sum.inl = c • U.submatrix Sum.inr Sum.inl := rfl
  have hsub₂₂ : (c • U).submatrix Sum.inr Sum.inr = c • U.submatrix Sum.inr Sum.inr := rfl
  rw [hsub₁₁, hsub₁₂, hsub₂₁, hsub₂₂, Matrix.covariancePseudoInverse_smul _ hc.le]
  have hc_mul : c * (c⁻¹ * c) = c := by rw [inv_mul_cancel₀ hc.ne', mul_one]
  simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, hc_mul]

end CondMeanAndKernel

/-! ### Residual independence, disintegration, and regular conditional distribution -/

section Disintegration

private def matrixNormalGain {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) : Matrix ι₁ ι₂ ℝ :=
  U.submatrix Sum.inl Sum.inr * (U.submatrix Sum.inr Sum.inr).covariancePseudoInverse

private def matrixNormalResidualLeft {ι₁ ι₂ : Type*} [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) :
    Matrix ι₁ (ι₁ ⊕ ι₂) ℝ :=
  Matrix.fromCols 1 (-matrixNormalGain U)

private def matrixNormalObsLeft {ι₁ ι₂ : Type*} [DecidableEq ι₂] :
    Matrix ι₂ (ι₁ ⊕ ι₂) ℝ :=
  Matrix.fromCols 0 1

private lemma matrixNormalGain_mul_block22 {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hU : U.PosSemidef) :
    matrixNormalGain U * U.submatrix Sum.inr Sum.inr = U.submatrix Sum.inl Sum.inr := by
  simpa only [matrixNormalGain, Matrix.toBlocks₁₂_eq_submatrix,
    Matrix.toBlocks₂₂_eq_submatrix] using hU.toBlocks₁₂_mul_covariancePseudoInverse_mul

private lemma matrixNormalObsLeft_mul {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (Z : Matrix (ι₁ ⊕ ι₂) κ ℝ) :
    (matrixNormalObsLeft (ι₁ := ι₁) (ι₂ := ι₂)) * Z = Z.submatrix Sum.inr id := by
  have hZ : Matrix.fromRows (Z.submatrix Sum.inl id) (Z.submatrix Sum.inr id) = Z := by
    ext (a | a) b <;> rfl
  conv_lhs => rw [← hZ]
  simp [matrixNormalObsLeft, Matrix.fromCols_mul_fromRows]

private lemma matrixNormalResidualLeft_mul {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (Z : Matrix (ι₁ ⊕ ι₂) κ ℝ) :
    matrixNormalResidualLeft U * Z =
      Z.submatrix Sum.inl id - matrixNormalGain U * Z.submatrix Sum.inr id := by
  have hZ : Matrix.fromRows (Z.submatrix Sum.inl id) (Z.submatrix Sum.inr id) = Z := by
    ext (a | a) b <;> rfl
  conv_lhs => rw [← hZ]
  simp [matrixNormalResidualLeft, Matrix.fromCols_mul_fromRows, sub_eq_add_neg]

private lemma matrixNormalResidualLeft_mul_cov_mul_transpose
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hU : U.PosSemidef) :
    matrixNormalResidualLeft U * U * (matrixNormalResidualLeft U)ᵀ = U.gaussianCondCov := by
  let U₁₁ := U.submatrix Sum.inl Sum.inl
  let U₁₂ := U.submatrix Sum.inl Sum.inr
  let U₂₁ := U.submatrix Sum.inr Sum.inl
  let U₂₂ := U.submatrix Sum.inr Sum.inr
  let A := matrixNormalGain U
  have hblocks : Matrix.fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ = U := by
    ext (i | i) (j | j) <;> rfl
  have hAU₂₂ : A * U₂₂ = U₁₂ := matrixNormalGain_mul_block22 hU
  change Matrix.fromCols 1 (-A) * U * (Matrix.fromCols 1 (-A))ᵀ = U.gaussianCondCov
  calc
    Matrix.fromCols 1 (-A) * U * (Matrix.fromCols 1 (-A))ᵀ
        = Matrix.fromCols 1 (-A) * Matrix.fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ *
            (Matrix.fromCols 1 (-A))ᵀ := by rw [← hblocks]
    _ = (U₁₁ - A * U₂₁) * (1 : Matrix ι₁ ι₁ ℝ) + (U₁₂ - A * U₂₂) * (-A)ᵀ := by
      simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
        Matrix.fromCols_mul_fromRows, sub_eq_add_neg]
    _ = U₁₁ - A * U₂₁ := by
      rw [hAU₂₂, sub_self]
      simp
    _ = U.gaussianCondCov := by
      simp [Matrix.gaussianCondCov_def, U₁₁, U₂₁, A, matrixNormalGain, Matrix.mul_assoc]

private lemma matrixNormalResidualLeft_mul_cov_mul_obs_transpose
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hU : U.PosSemidef) :
    matrixNormalResidualLeft U * U *
      (matrixNormalObsLeft (ι₁ := ι₁) (ι₂ := ι₂))ᵀ = (0 : Matrix ι₁ ι₂ ℝ) := by
  let U₁₁ := U.submatrix Sum.inl Sum.inl
  let U₁₂ := U.submatrix Sum.inl Sum.inr
  let U₂₁ := U.submatrix Sum.inr Sum.inl
  let U₂₂ := U.submatrix Sum.inr Sum.inr
  let A := matrixNormalGain U
  have hblocks : Matrix.fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ = U := by
    ext (i | i) (j | j) <;> rfl
  have hAU₂₂ : A * U₂₂ = U₁₂ := matrixNormalGain_mul_block22 hU
  let Lobs : Matrix ι₂ (ι₁ ⊕ ι₂) ℝ := Matrix.fromCols 0 1
  change Matrix.fromCols 1 (-A) * U * Lobsᵀ = (0 : Matrix ι₁ ι₂ ℝ)
  calc
    Matrix.fromCols 1 (-A) * U * Lobsᵀ
        = Matrix.fromCols 1 (-A) * Matrix.fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ * Lobsᵀ := by
          rw [← hblocks]
    _ = (U₁₁ - A * U₂₁) * (0 : Matrix ι₁ ι₂ ℝ) + (U₁₂ - A * U₂₂) * (1 : Matrix ι₂ ι₂ ℝ) := by
          simp [Lobs, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
            Matrix.fromCols_mul_fromRows, sub_eq_add_neg]
    _ = 0 := by
          rw [hAU₂₂, sub_self]
          simp

variable {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ]

private lemma matrixNormalObs_hasLaw (M : Matrix (ι₁ ⊕ ι₂) κ ℝ)
    {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef) :
    HasLaw (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id)
      (matrixNormalMeasure (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V)
      (matrixNormalMeasure M U V) :=
  ⟨(continuous_id.matrix_submatrix _ _).measurable.aemeasurable,
    map_submatrix_inr_matrixNormalMeasure M hU hV⟩

private lemma matrixNormalResidual_hasLaw (M : Matrix (ι₁ ⊕ ι₂) κ ℝ)
    {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef) :
    HasLaw (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ matrixNormalResidualLeft U * Z)
      (matrixNormalMeasure (matrixNormalResidualLeft U * M) U.gaussianCondCov V)
      (matrixNormalMeasure M U V) := by
  have hmeas : Measurable fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ matrixNormalResidualLeft U * Z :=
    (continuous_const.matrix_mul continuous_id).measurable
  refine ⟨hmeas.aemeasurable, ?_⟩
  let Iκ : Matrix κ κ ℝ := 1
  have hmap := map_mul_mul_add_matrixNormalMeasure M hU hV (matrixNormalResidualLeft U) Iκ 0
  rw [matrixNormalResidualLeft_mul_cov_mul_transpose hU] at hmap
  have hV' : Iκᵀ * V * Iκ = V := by simp [Iκ]
  simpa only [Iκ, Matrix.mul_one, add_zero, hV'] using hmap

private lemma indepFun_obs_residual_matrixNormalMeasure (M : Matrix (ι₁ ⊕ ι₂) κ ℝ)
    {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef) :
    IndepFun (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ Z.submatrix Sum.inr id)
      (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ matrixNormalResidualLeft U * Z)
      (matrixNormalMeasure M U V) := by
  let A : Matrix (κ × ι₂) (κ × (ι₁ ⊕ ι₂)) ℝ :=
    (1 : Matrix κ κ ℝ) ⊗ₖ matrixNormalObsLeft (ι₁ := ι₁) (ι₂ := ι₂)
  let B : Matrix (κ × ι₁) (κ × (ι₁ ⊕ ι₂)) ℝ :=
    (1 : Matrix κ κ ℝ) ⊗ₖ matrixNormalResidualLeft U
  have hvec_meas : Measurable fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ WithLp.toLp 2 Z.vec := by
    simpa only [funext (TauCeti.matrixVecMeasurableEquiv_apply 2)] using
      (TauCeti.matrixVecMeasurableEquiv (m := ι₁ ⊕ ι₂) (n := κ) (α := ℝ) 2).measurable
  have hvec : HasLaw (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ WithLp.toLp 2 Z.vec)
      (multivariateGaussian (WithLp.toLp 2 M.vec) (V ⊗ₖ U))
      (matrixNormalMeasure M U V) :=
    ⟨hvec_meas.aemeasurable, map_vec_matrixNormalMeasure M hU hV⟩
  have hcross : A * (V ⊗ₖ U) * Bᵀ = 0 := by
    have hUO : matrixNormalObsLeft (ι₁ := ι₁) (ι₂ := ι₂) * U *
        (matrixNormalResidualLeft U)ᵀ = 0 := by
      have h0 := congrArg Matrix.transpose (matrixNormalResidualLeft_mul_cov_mul_obs_transpose hU)
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
        hU.isHermitian.isSymm.eq, Matrix.transpose_zero, Matrix.mul_assoc] using h0
    calc
      A * (V ⊗ₖ U) * Bᵀ
          = ((1 : Matrix κ κ ℝ) ⊗ₖ matrixNormalObsLeft (ι₁ := ι₁) (ι₂ := ι₂)) * (V ⊗ₖ U) *
              ((1 : Matrix κ κ ℝ)ᵀ ⊗ₖ (matrixNormalResidualLeft U)ᵀ) := by
            simp only [A, B, Matrix.kroneckerMap_transpose]
      _ = ((1 * V * 1ᵀ) ⊗ₖ (matrixNormalObsLeft (ι₁ := ι₁) (ι₂ := ι₂) * U *
              (matrixNormalResidualLeft U)ᵀ)) := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      _ = V ⊗ₖ 0 := by simp [hUO]
      _ = 0 := Matrix.kronecker_zero V
  have hind_vec : IndepFun
      (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ A.toEuclideanLin (WithLp.toLp 2 Z.vec))
      (fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ B.toEuclideanLin (WithLp.toLp 2 Z.vec))
      (matrixNormalMeasure M U V) :=
    (indepFun_matrix_of_hasLaw_multivariateGaussian_iff (hV.kronecker hU) hvec A B).mpr hcross
  have hA_read (Z : Matrix (ι₁ ⊕ ι₂) κ ℝ) :
      (TauCeti.matrixVecMeasurableEquiv 2).symm (A.toEuclideanLin (WithLp.toLp 2 Z.vec)) =
        Z.submatrix Sum.inr id := by
    apply (TauCeti.matrixVecMeasurableEquiv 2).injective
    rw [MeasurableEquiv.apply_symm_apply, TauCeti.matrixVecMeasurableEquiv_apply,
      ← matrixNormalObsLeft_mul Z]
    ext ⟨j, i⟩
    have hmul : (1 : Matrix κ κ ℝ) ⊗ₖ matrixNormalObsLeft (ι₁ := ι₁) (ι₂ := ι₂) *ᵥ Z.vec =
        (matrixNormalObsLeft (ι₁ := ι₁) (ι₂ := ι₂) * Z).vec := by
      simpa using Matrix.kronecker_mulVec_vec
        (matrixNormalObsLeft (ι₁ := ι₁) (ι₂ := ι₂)) Z (1 : Matrix κ κ ℝ)
    simpa [A, Matrix.toLpLin_apply] using congrFun hmul (j, i)
  have hB_read (Z : Matrix (ι₁ ⊕ ι₂) κ ℝ) :
      (TauCeti.matrixVecMeasurableEquiv 2).symm (B.toEuclideanLin (WithLp.toLp 2 Z.vec)) =
        matrixNormalResidualLeft U * Z := by
    apply (TauCeti.matrixVecMeasurableEquiv 2).injective
    rw [MeasurableEquiv.apply_symm_apply, TauCeti.matrixVecMeasurableEquiv_apply]
    ext ⟨j, i⟩
    have hmul : (1 : Matrix κ κ ℝ) ⊗ₖ matrixNormalResidualLeft U *ᵥ Z.vec =
        (matrixNormalResidualLeft U * Z).vec := by
      simpa using Matrix.kronecker_mulVec_vec (matrixNormalResidualLeft U) Z (1 : Matrix κ κ ℝ)
    simpa [B, Matrix.toLpLin_apply] using congrFun hmul (j, i)
  have hind_mat := hind_vec.comp (TauCeti.matrixVecMeasurableEquiv 2).symm.measurable
    (TauCeti.matrixVecMeasurableEquiv 2).symm.measurable
  simpa only [Function.comp_def, hA_read, hB_read] using hind_mat

private lemma matrixNormalCondKernel_eq_map_residual
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef) (Y : Matrix ι₂ κ ℝ) :
    matrixNormalCondKernel M U V Y =
      (matrixNormalMeasure (matrixNormalResidualLeft U * M) U.gaussianCondCov V).map
        (fun R ↦ R + matrixNormalGain U * Y) := by
  rw [matrixNormalCondKernel_apply]
  symm
  let I₁ : Matrix ι₁ ι₁ ℝ := 1
  let Iκ : Matrix κ κ ℝ := 1
  have hfun : (fun R : Matrix ι₁ κ ℝ ↦ R + matrixNormalGain U * Y) =
      fun R ↦ I₁ * R * Iκ + matrixNormalGain U * Y := by
    funext R
    simp [I₁, Iκ]
  rw [hfun, map_mul_mul_add_matrixNormalMeasure _ hU.gaussianCondCov hV I₁ Iκ]
  congr 1
  · rw [matrixNormalCondMean_def, matrixNormalResidualLeft_mul]
    simp only [I₁, Iκ, Matrix.one_mul, Matrix.mul_one, matrixNormalGain, Matrix.mul_sub]
    abel
  · simp [I₁]
  · simp [Iκ]

private lemma compProd_matrixNormalCondKernel_eq_map_prod
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef) :
    matrixNormalMeasure (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V ⊗ₘ
        matrixNormalCondKernel M U V =
      ((matrixNormalMeasure (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V).prod
          (matrixNormalMeasure (matrixNormalResidualLeft U * M) U.gaussianCondCov V)).map
        (fun p : Matrix ι₂ κ ℝ × Matrix ι₁ κ ℝ ↦ (p.1, p.2 + matrixNormalGain U * p.1)) := by
  have hshear : Measurable fun p : Matrix ι₂ κ ℝ × Matrix ι₁ κ ℝ ↦
      (p.1, p.2 + matrixNormalGain U * p.1) :=
    (continuous_fst.prodMk
      (continuous_snd.add (continuous_const.matrix_mul continuous_fst))).measurable
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hshear hs,
    Measure.prod_apply (hs.preimage hshear)]
  congr with Y
  have hadd : Measurable fun R : Matrix ι₁ κ ℝ ↦ R + matrixNormalGain U * Y :=
    (continuous_id.add continuous_const).measurable
  rw [matrixNormalCondKernel_eq_map_residual M hU hV Y,
    Measure.map_apply hadd (measurable_prodMk_left hs)]
  rfl

/-- **Joint disintegration of a row-partitioned matrix normal law**: for positive-semidefinite
covariances `U` and `V`, pushing `matrixNormalMeasure M U V` forward by
`Z ↦ (Z.submatrix Sum.inr id, Z.submatrix Sum.inl id)` factors as the composition-product of the
observed `ι₂`-block marginal and `matrixNormalCondKernel M U V`. -/
theorem map_snd_fst_matrixNormalMeasure
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef) :
    (matrixNormalMeasure M U V).map
        (fun Z ↦ (Z.submatrix Sum.inr id, Z.submatrix Sum.inl id)) =
      matrixNormalMeasure (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V ⊗ₘ
        matrixNormalCondKernel M U V := by
  have hprod := (indepFun_obs_residual_matrixNormalMeasure M hU hV).hasLaw_prod
    (matrixNormalObs_hasLaw M hU hV) (matrixNormalResidual_hasLaw M hU hV)
  have hshear : Measurable fun p : Matrix ι₂ κ ℝ × Matrix ι₁ κ ℝ ↦
      (p.1, p.2 + matrixNormalGain U * p.1) :=
    (continuous_fst.prodMk
      (continuous_snd.add (continuous_const.matrix_mul continuous_fst))).measurable
  have hpair : Measurable fun Z : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦
      (Z.submatrix Sum.inr id, matrixNormalResidualLeft U * Z) :=
    ((continuous_id.matrix_submatrix _ _).prodMk
      (continuous_const.matrix_mul continuous_id)).measurable
  rw [compProd_matrixNormalCondKernel_eq_map_prod M hU hV, ← hprod.map_eq,
    Measure.map_map hshear hpair]
  congr 1
  funext Z
  simp [Function.comp_apply, matrixNormalResidualLeft_mul]

/-- **Independence of the centered matrix-normal regression residual and observed row block**:
if `Z : Ω → Matrix (ι₁ ⊕ ι₂) κ ℝ` has law `matrixNormalMeasure M U V` (for any parameters, including
singular covariances and the Dirac fallback), then `Z₁ - matrixNormalCondMean M U Z₂` is independent
of `Z₂`. -/
theorem HasLaw.indepFun_matrixNormalResidual
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Matrix (ι₁ ⊕ ι₂) κ ℝ} {M : Matrix (ι₁ ⊕ ι₂) κ ℝ}
    {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {V : Matrix κ κ ℝ}
    (hZ : HasLaw Z (matrixNormalMeasure M U V) P) :
    IndepFun (fun ω ↦ (Z ω).submatrix Sum.inl id -
        matrixNormalCondMean M U ((Z ω).submatrix Sum.inr id))
      (fun ω ↦ (Z ω).submatrix Sum.inr id) P := by
  classical
  by_cases h : U.PosSemidef ∧ V.PosSemidef
  · let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
    have hprod := ((indepFun_obs_residual_matrixNormalMeasure M h.1 h.2).hasLaw_prod
      (matrixNormalObs_hasLaw M h.1 h.2) (matrixNormalResidual_hasLaw M h.1 h.2)).comp hZ
    have hindep := (indepFun_iff_hasLaw_prodMk_prod
      ((matrixNormalObs_hasLaw M h.1 h.2).comp hZ)
      ((matrixNormalResidual_hasLaw M h.1 h.2).comp hZ)).mpr hprod
    have hshift : Measurable fun R : Matrix ι₁ κ ℝ ↦ R - matrixNormalResidualLeft U * M :=
      (continuous_id.sub continuous_const).measurable
    have hcenter := hindep.symm.comp hshift measurable_id
    convert hcenter using 1
    · funext ω
      simp only [Function.comp_apply, matrixNormalCondMean_def, matrixNormalResidualLeft_mul,
        matrixNormalGain, Matrix.mul_sub]
      abel
    · rfl
  · rw [matrixNormalMeasure_of_not_posSemidef M h] at hZ
    let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
    have hae := hZ.ae_eq_of_dirac
    refine (indepFun_const_left (μ := P) (0 : Matrix ι₁ κ ℝ) _).congr ?_ Filter.EventuallyEq.rfl
    filter_upwards [hae] with ω hω
    simp [hω]

/-- **Regular conditional distribution of a row-partitioned matrix normal random matrix**
(Gupta and Nagar, Theorem 2.3.12, generalized to positive-semidefinite covariances):
the regular conditional distribution of `Z.submatrix Sum.inl id` given `Z.submatrix Sum.inr id`
agrees `(P.map Z₂)`-almost everywhere with `matrixNormalCondKernel M U V`. -/
theorem condDistrib_matrixNormalMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (Z : Ω → Matrix (ι₁ ⊕ ι₂) κ ℝ) (M : Matrix (ι₁ ⊕ ι₂) κ ℝ)
    {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {V : Matrix κ κ ℝ}
    (hZ : HasLaw Z (matrixNormalMeasure M U V) P)
    (hU : U.PosSemidef) (hV : V.PosSemidef) :
    condDistrib (fun ω ↦ (Z ω).submatrix Sum.inl id)
        (fun ω ↦ (Z ω).submatrix Sum.inr id) P =ᵐ[
      P.map (fun ω ↦ (Z ω).submatrix Sum.inr id)] matrixNormalCondKernel M U V := by
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hZ₁_meas : Measurable (fun W : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ W.submatrix Sum.inl id) :=
    (continuous_id.matrix_submatrix _ _).measurable
  have hZ₂_meas : Measurable (fun W : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦ W.submatrix Sum.inr id) :=
    (continuous_id.matrix_submatrix _ _).measurable
  have hZ₂ := (matrixNormalObs_hasLaw M hU hV).comp hZ
  refine condDistrib_ae_eq_of_measure_eq_compProd (hZ₂_meas.comp_aemeasurable hZ.aemeasurable)
    (hZ₁_meas.comp_aemeasurable hZ.aemeasurable) ?_
  have hpair_meas : Measurable fun W : Matrix (ι₁ ⊕ ι₂) κ ℝ ↦
      (W.submatrix Sum.inr id, W.submatrix Sum.inl id) := hZ₂_meas.prodMk hZ₁_meas
  rw [hZ₂.map_eq, ← map_snd_fst_matrixNormalMeasure M hU hV, ← hZ.map_eq,
    AEMeasurable.map_map_of_aemeasurable hpair_meas.aemeasurable hZ.aemeasurable]
  rfl

end Disintegration

/-! ### Block Cholesky trace identity and pointwise conditional PDF factorization -/

section ConditionalPDF

variable {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ]

private lemma upperCongruence_gaussianCondCov
    {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hU : U.PosDef) :
    let A : Matrix ι₁ ι₂ ℝ := U.submatrix Sum.inl Sum.inr * (U.submatrix Sum.inr Sum.inr)⁻¹
    let P : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := Matrix.fromBlocks 1 A 0 1
    P * Matrix.fromBlocks U.gaussianCondCov 0 0 (U.submatrix Sum.inr Sum.inr) * Pᵀ = U := by
  intro A P
  let U₁₁ := U.submatrix Sum.inl Sum.inl
  let U₁₂ := U.submatrix Sum.inl Sum.inr
  let U₂₁ := U.submatrix Sum.inr Sum.inl
  let U₂₂ := U.submatrix Sum.inr Sum.inr
  have hU₂₂ : U₂₂.PosDef := hU.submatrix Sum.inr_injective
  have hUsymm : U.IsSymm := hU.isHermitian.isSymm
  have hU₂₁ : U₂₁ = U₁₂ᵀ := by
    ext j i
    exact (hUsymm.apply (Sum.inr j) (Sum.inl i)).symm
  have hU₂₂_unit : IsUnit U₂₂.det := hU₂₂.det_pos.ne'.isUnit
  have hAU₂₂ : A * U₂₂ = U₁₂ := by
    change U₁₂ * U₂₂⁻¹ * U₂₂ = U₁₂
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU₂₂_unit, Matrix.mul_one]
  have hU₂₂AT : U₂₂ * Aᵀ = U₂₁ := by
    rw [hU₂₁]
    change U₂₂ * (U₁₂ * U₂₂⁻¹)ᵀ = U₁₂ᵀ
    rw [Matrix.transpose_mul, hU₂₂.isHermitian.isSymm.inv.eq, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hU₂₂_unit, Matrix.one_mul]
  have hS_add : U.gaussianCondCov + A * U₂₂ * Aᵀ = U₁₁ := by
    rw [hAU₂₂, PaperLib.Matrix.gaussianCondCov_eq_sub_transpose_of_isSymm hUsymm hU₂₂]
    change U₁₁ - U₁₂ * U₂₂⁻¹ * U₁₂ᵀ + U₁₂ * (U₁₂ * U₂₂⁻¹)ᵀ = U₁₁
    rw [Matrix.transpose_mul, hU₂₂.isHermitian.isSymm.inv.eq, ← Matrix.mul_assoc]
    abel
  have hUb : Matrix.fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ = U := by
    ext (i | i) (j | j) <;> rfl
  calc
    P * Matrix.fromBlocks U.gaussianCondCov 0 0 U₂₂ * Pᵀ
        = Matrix.fromBlocks (U.gaussianCondCov + A * U₂₂ * Aᵀ) (A * U₂₂) (U₂₂ * Aᵀ) U₂₂ := by
          simp [P, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_assoc]
    _ = Matrix.fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ := by rw [hS_add, hAU₂₂, hU₂₂AT]
    _ = U := hUb

/-- **Mahalanobis trace decomposition under row partitioning**: for positive-definite `U` (and any
`V`), the quadratic trace `(V⁻¹ * (fromRows X Y - M)ᵀ * U⁻¹ * (fromRows X Y - M)).trace` splits into
the marginal trace on `Y` and the conditional Schur-complement trace on
`X - matrixNormalCondMean M U Y`. -/
theorem trace_fromRows_inv_mul_fromRows_of_posDef
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ}
    (V : Matrix κ κ ℝ) (hU : U.PosDef) (X : Matrix ι₁ κ ℝ) (Y : Matrix ι₂ κ ℝ) :
    (V⁻¹ * (Matrix.fromRows X Y - M)ᵀ * U⁻¹ * (Matrix.fromRows X Y - M)).trace =
      (V⁻¹ * (Y - M.submatrix Sum.inr id)ᵀ * (U.submatrix Sum.inr Sum.inr)⁻¹ *
          (Y - M.submatrix Sum.inr id)).trace +
        (V⁻¹ * (X - matrixNormalCondMean M U Y)ᵀ * U.gaussianCondCov⁻¹ *
          (X - matrixNormalCondMean M U Y)).trace := by
  let U₂₂ := U.submatrix Sum.inr Sum.inr
  have hU₂₂ : U₂₂.PosDef := hU.submatrix Sum.inr_injective
  have hS : U.gaussianCondCov.PosDef := hU.gaussianCondCov
  let A : Matrix ι₁ ι₂ ℝ := U.submatrix Sum.inl Sum.inr * U₂₂⁻¹
  let S : Matrix ι₁ ι₁ ℝ := U.gaussianCondCov
  let P : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := Matrix.fromBlocks 1 A 0 1
  let Q : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := Matrix.fromBlocks 1 (-A) 0 1
  have hPQ : P * Q = 1 := by
    simp [P, Q, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hQP : Q * P = 1 := by
    simp [P, Q, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hU_congr : P * Matrix.fromBlocks S 0 0 U₂₂ * Pᵀ = U :=
    upperCongruence_gaussianCondCov hU
  have hS_unit : IsUnit S.det := hS.det_pos.ne'.isUnit
  have hU₂₂_unit : IsUnit U₂₂.det := hU₂₂.det_pos.ne'.isUnit
  have hD_mul_inv : Matrix.fromBlocks S 0 0 U₂₂ * Matrix.fromBlocks S⁻¹ 0 0 U₂₂⁻¹ = 1 := by
    simp [Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ hS_unit,
      Matrix.mul_nonsing_inv _ hU₂₂_unit]
  have hU_inv : U⁻¹ = Qᵀ * Matrix.fromBlocks S⁻¹ 0 0 U₂₂⁻¹ * Q := by
    apply Matrix.inv_eq_right_inv
    have hPTQT : Pᵀ * Qᵀ = 1 := by
      rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
    calc
      U * (Qᵀ * Matrix.fromBlocks S⁻¹ 0 0 U₂₂⁻¹ * Q)
          = P * Matrix.fromBlocks S 0 0 U₂₂ * (Pᵀ * Qᵀ) *
              Matrix.fromBlocks S⁻¹ 0 0 U₂₂⁻¹ * Q := by
            rw [← hU_congr]
            simp only [Matrix.mul_assoc]
      _ = P * (Matrix.fromBlocks S 0 0 U₂₂ * Matrix.fromBlocks S⁻¹ 0 0 U₂₂⁻¹) * Q := by
            rw [hPTQT, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = P * Q := by rw [hD_mul_inv, Matrix.mul_one]
      _ = 1 := hPQ
  let dX : Matrix ι₁ κ ℝ := X - M.submatrix Sum.inl id
  let dY : Matrix ι₂ κ ℝ := Y - M.submatrix Sum.inr id
  let R : Matrix ι₁ κ ℝ := X - matrixNormalCondMean M U Y
  have hR : dX - A * dY = R := by
    simp only [dX, dY, R, A, U₂₂, matrixNormalCondMean_of_posDef M hU₂₂ Y, Matrix.mul_assoc]
    abel
  have hdiff : Matrix.fromRows X Y - M = Matrix.fromRows dX dY := by
    ext (i | i) j <;> rfl
  have hQ_diff : Q * (Matrix.fromRows X Y - M) = Matrix.fromRows R dY := by
    rw [hdiff]
    simp only [Q, Matrix.fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.neg_mul,
      Matrix.zero_mul, zero_add, ← sub_eq_add_neg, hR]
  have hquad : (Matrix.fromRows X Y - M)ᵀ * U⁻¹ * (Matrix.fromRows X Y - M) =
      dYᵀ * U₂₂⁻¹ * dY + Rᵀ * S⁻¹ * R := by
    calc
      (Matrix.fromRows X Y - M)ᵀ * U⁻¹ * (Matrix.fromRows X Y - M)
          = (Q * (Matrix.fromRows X Y - M))ᵀ * Matrix.fromBlocks S⁻¹ 0 0 U₂₂⁻¹ *
              (Q * (Matrix.fromRows X Y - M)) := by
            rw [hU_inv, Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
      _ = (Matrix.fromRows R dY)ᵀ * Matrix.fromBlocks S⁻¹ 0 0 U₂₂⁻¹ * Matrix.fromRows R dY := by
            rw [hQ_diff]
      _ = Rᵀ * S⁻¹ * R + dYᵀ * U₂₂⁻¹ * dY := by
            rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromBlocks]
            simp [Matrix.fromCols_mul_fromRows, Matrix.mul_assoc]
      _ = dYᵀ * U₂₂⁻¹ * dY + Rᵀ * S⁻¹ * R := add_comm _ _
  calc
    (V⁻¹ * (Matrix.fromRows X Y - M)ᵀ * U⁻¹ * (Matrix.fromRows X Y - M)).trace
        = (V⁻¹ * ((Matrix.fromRows X Y - M)ᵀ * U⁻¹ * (Matrix.fromRows X Y - M))).trace := by
          simp only [Matrix.mul_assoc]
    _ = (V⁻¹ * (dYᵀ * U₂₂⁻¹ * dY + Rᵀ * S⁻¹ * R)).trace := by rw [hquad]
    _ = (V⁻¹ * dYᵀ * U₂₂⁻¹ * dY).trace + (V⁻¹ * Rᵀ * S⁻¹ * R).trace := by
          rw [Matrix.mul_add, Matrix.trace_add]
          simp only [Matrix.mul_assoc]

/-- **Pointwise factorization of the matrix-normal Lebesgue density** (Gupta and Nagar,
Theorem 2.3.12): for positive-definite `U` and `V` and *every* `X : Matrix ι₁ κ ℝ` and
`Y : Matrix ι₂ κ ℝ`, the joint density at `Matrix.fromRows X Y` equals the marginal density of `Y`
times the conditional density of `X` given `Y`. -/
theorem matrixNormalPDFReal_fromRows_eq_mul
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosDef) (hV : V.PosDef) (X : Matrix ι₁ κ ℝ) (Y : Matrix ι₂ κ ℝ) :
    matrixNormalPDFReal M U V (Matrix.fromRows X Y) =
      matrixNormalPDFReal (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V Y *
        matrixNormalPDFReal (matrixNormalCondMean M U Y) U.gaussianCondCov V X := by
  have hU₂₂ : (U.submatrix Sum.inr Sum.inr).PosDef := hU.submatrix Sum.inr_injective
  have hS : U.gaussianCondCov.PosDef := hU.gaussianCondCov
  have hdetU : U.det = U.gaussianCondCov.det * (U.submatrix Sum.inr Sum.inr).det := by
    let A : Matrix ι₁ ι₂ ℝ := U.submatrix Sum.inl Sum.inr * (U.submatrix Sum.inr Sum.inr)⁻¹
    let P : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := Matrix.fromBlocks 1 A 0 1
    have hU_congr : P * Matrix.fromBlocks U.gaussianCondCov 0 0 (U.submatrix Sum.inr Sum.inr) *
        Pᵀ = U :=
      upperCongruence_gaussianCondCov hU
    have hdetP : P.det = 1 := by simp [P]
    calc
      U.det = (P * Matrix.fromBlocks U.gaussianCondCov 0 0
          (U.submatrix Sum.inr Sum.inr) * Pᵀ).det :=
        congrArg Matrix.det hU_congr.symm
      _ = U.gaussianCondCov.det * (U.submatrix Sum.inr Sum.inr).det := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetP,
          Matrix.det_fromBlocks_zero₂₁, one_mul, mul_one]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdetS_pos : 0 < U.gaussianCondCov.det := hS.det_pos
  have hdetU₂₂_pos : 0 < (U.submatrix Sum.inr Sum.inr).det := hU₂₂.det_pos
  have hdetV_pos : 0 < V.det := hV.det_pos
  rw [matrixNormalPDFReal_of_posDef M (Matrix.fromRows X Y) hU hV,
    matrixNormalPDFReal_of_posDef (M.submatrix Sum.inr id) Y hU₂₂ hV,
    matrixNormalPDFReal_of_posDef (matrixNormalCondMean M U Y) X hS hV,
    trace_fromRows_inv_mul_fromRows_of_posDef M V hU X Y,
    hdetU, Real.mul_rpow hdetS_pos.le hdetU₂₂_pos.le]
  simp only [Fintype.card_sum, Nat.cast_add]
  have h2pi_split :
      (2 * Real.pi) ^ (-(((Fintype.card ι₁ : ℝ) + Fintype.card ι₂) * Fintype.card κ) / 2) =
        (2 * Real.pi) ^ (-((Fintype.card ι₂ : ℝ) * Fintype.card κ) / 2) *
          (2 * Real.pi) ^ (-((Fintype.card ι₁ : ℝ) * Fintype.card κ) / 2) := by
    rw [← Real.rpow_add h2pi_pos]
    congr 1
    ring
  have hV_split :
      V.det ^ (-((Fintype.card ι₁ : ℝ) + Fintype.card ι₂) / 2) =
        V.det ^ (-(Fintype.card ι₂ : ℝ) / 2) * V.det ^ (-(Fintype.card ι₁ : ℝ) / 2) := by
    rw [← Real.rpow_add hdetV_pos]
    congr 1
    ring
  have hexp_split :
      Real.exp (-((V⁻¹ * (Y - M.submatrix Sum.inr id)ᵀ * (U.submatrix Sum.inr Sum.inr)⁻¹ *
            (Y - M.submatrix Sum.inr id)).trace +
          (V⁻¹ * (X - matrixNormalCondMean M U Y)ᵀ * U.gaussianCondCov⁻¹ *
            (X - matrixNormalCondMean M U Y)).trace) / 2) =
        Real.exp (-(V⁻¹ * (Y - M.submatrix Sum.inr id)ᵀ * (U.submatrix Sum.inr Sum.inr)⁻¹ *
            (Y - M.submatrix Sum.inr id)).trace / 2) *
          Real.exp (-(V⁻¹ * (X - matrixNormalCondMean M U Y)ᵀ * U.gaussianCondCov⁻¹ *
            (X - matrixNormalCondMean M U Y)).trace / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2pi_split, hV_split, hexp_split]
  ring

/-- **Pointwise conditional density ratio for a nondegenerate matrix normal law**: dividing the
joint density at `Matrix.fromRows X Y` by the strictly positive marginal density of `Y` yields the
conditional matrix-normal density
`matrixNormalPDFReal (matrixNormalCondMean M U Y) U.gaussianCondCov V X` at every `(X, Y)`. -/
theorem matrixNormalPDFReal_fromRows_div_eq
    (M : Matrix (ι₁ ⊕ ι₂) κ ℝ) {U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {V : Matrix κ κ ℝ}
    (hU : U.PosDef) (hV : V.PosDef) (X : Matrix ι₁ κ ℝ) (Y : Matrix ι₂ κ ℝ) :
    matrixNormalPDFReal M U V (Matrix.fromRows X Y) /
        matrixNormalPDFReal (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V Y =
      matrixNormalPDFReal (matrixNormalCondMean M U Y) U.gaussianCondCov V X := by
  have hpos : 0 < matrixNormalPDFReal (M.submatrix Sum.inr id) (U.submatrix Sum.inr Sum.inr) V Y :=
    matrixNormalPDFReal_pos _ Y (hU.submatrix Sum.inr_injective) hV
  rw [matrixNormalPDFReal_fromRows_eq_mul M hU hV X Y, mul_div_cancel_left₀ _ hpos.ne']

end ConditionalPDF

end PaperLib.ProbabilityTheory
