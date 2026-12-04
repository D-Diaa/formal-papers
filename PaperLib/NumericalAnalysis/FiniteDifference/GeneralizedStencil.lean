module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Generalized Finite-Difference Stencils and Point-Based Taylor Reconstruction

Linear-algebraic, variational, and approximation-theoretic foundations of first-order Generalized
Finite-Difference (GFD) stencils and local point-based Taylor trial spaces on arbitrary finite
support clouds in `EuclideanSpace ℝ (Fin d)`.

Given a central node `x₀ : EuclideanSpace ℝ (Fin d)` and `m` neighboring support nodes
`xSup : Fin m → EuclideanSpace ℝ (Fin d)` with local nodal vector `uE : Fin (m + 1) → ℝ` (`0` for
`x₀`, `i.succ` for `xSup i`), this module develops:

1. **Displacement, difference, and weighted Taylor residual operators**:
   `gfdDispMatrix`, `gfdNegOnesCol`, `gfdDiffMatrix`, `gfdWeightedObjective`, and `gfdObjective`,
   directional inner-product action, block column decomposition
   `gfdDiffMatrix_eq_fromCols_negOnes_one`, and vanishing on constant vectors.
2. **Weighted Gram matrices, GFD gradient matrices, and quadratic optimality**:
   `gfdGramMatrix`, `gfdUnweightedGram`, `gfdWeightedGradMatrix`, and `gfdGradMatrix`, establishing
   constant-weight scale invariance (`gfdWeightedGradMatrix_const`), symmetry, positive
   semidefiniteness, equivalence of `PosDef` with injectivity of `mulVec` and spanning of the
   support displacements, Rayleigh coercivity, normal equations, exact quadratic excess
   decomposition (`gfdWeightedObjective_eq_min_add_quad`), global optimality
   (`isLeast_gfdWeightedObjective`), and strict uniqueness (`gfdWeightedObjective_eq_min_iff`).
3. **Linear Taylor shape rows, polynomial consistency, Fréchet derivative, and error bounds**:
   `gfdWeightedShapeRow`, `gfdShapeRow`, `gfdWeightedTrialEval`, and `gfdTrialEval`, proving
   dot-product representation, Kronecker evaluation at `x₀`, constant nullspace, partition of unity
   (`sum_gfdShapeRow`), exact affine polynomial and coordinate reproduction, exact Fréchet
   differentiability (`hasFDerivAt_gfdTrialEval`, `fderiv_gfdTrialEval`), and `O(h)` gradient error
   estimates under quadratic Taylor remainders (`norm_gfdGrad_sub_le_of_taylor_remainder`,
   `norm_gfdGrad_sub_le_mul_radius`).
4. **Cellwise constant-gradient point stiffness matrices**:
   `gfdPointStiffnessTensor` and `gfdPointStiffnessScalar`, broken weak bilinear integral form,
   constant-tensor and isotropic scalar integral factorization under finite cell measure
   (`μ E₀ ≠ ⊤`), symmetry, positive semidefiniteness, quadratic energy identity, and constant
   nullspace.
5. **Concrete irregular witnesses and collinear sharpness counterexample**:
   closed-form nonuniform 1D (`d = 1, m = 2`) and irregular non-orthogonal 2D (`d = 2, m = 3`)
   stencils with positive definite Gram matrices, plus a collinear 2D stencil (`d = 2, m = 2`)
   where `det(Aᵀ A) = 0`, least-squares minimizers are non-unique, and orthogonal affine gradient
   recovery fails.

## Main declarations

* `NumericalAnalysis.gfdDispMatrix`, `NumericalAnalysis.gfdNegOnesCol`,
  `NumericalAnalysis.gfdDiffMatrix`, `NumericalAnalysis.gfdDiffMatrix_eq_fromCols_negOnes_one`,
  `NumericalAnalysis.gfdWeightedObjective`, `NumericalAnalysis.gfdObjective`.
* `NumericalAnalysis.gfdGramMatrix`, `NumericalAnalysis.gfdUnweightedGram`,
  `NumericalAnalysis.gfdWeightedGradMatrix`, `NumericalAnalysis.gfdGradMatrix`,
  `NumericalAnalysis.gfdWeightedGradMatrix_const`, `NumericalAnalysis.isSymm_gfdGramMatrix`,
  `NumericalAnalysis.posSemidef_gfdGramMatrix`,
  `NumericalAnalysis.posDef_gfdGramMatrix_iff_injective`,
  `NumericalAnalysis.posDef_gfdGramMatrix_iff_span_eq_top`,
  `NumericalAnalysis.isUnit_gfdGramMatrix_of_posDef`,
  `NumericalAnalysis.gfdWeightedObjective_eq_min_add_quad`,
  `NumericalAnalysis.isLeast_gfdWeightedObjective`,
  `NumericalAnalysis.gfdWeightedObjective_eq_min_iff`.
* `NumericalAnalysis.gfdWeightedShapeRow`, `NumericalAnalysis.gfdShapeRow`,
  `NumericalAnalysis.gfdWeightedTrialEval`, `NumericalAnalysis.gfdTrialEval`,
  `NumericalAnalysis.gfdTrialEval_eq_dotProduct_shapeRow`, `NumericalAnalysis.gfdShapeRow_self`,
  `NumericalAnalysis.gfdTrialEval_self`, `NumericalAnalysis.gfdWeightedGradMatrix_mulVec_const`,
  `NumericalAnalysis.gfdGradMatrix_mulVec_const`, `NumericalAnalysis.sum_gfdShapeRow`,
  `NumericalAnalysis.gfdTrialEval_const`, `NumericalAnalysis.gfdWeightedGradMatrix_mulVec_affine`,
  `NumericalAnalysis.gfdGradMatrix_mulVec_affine`, `NumericalAnalysis.gfdTrialEval_affine`,
  `NumericalAnalysis.hasFDerivAt_gfdTrialEval`, `NumericalAnalysis.fderiv_gfdTrialEval`,
  `NumericalAnalysis.norm_gfdWeightedGrad_sub_le_of_taylor_remainder`,
  `NumericalAnalysis.norm_gfdGrad_sub_le_of_taylor_remainder`,
  `NumericalAnalysis.norm_gfdGrad_sub_le_mul_radius`.
* `NumericalAnalysis.gfdPointStiffnessTensor`, `NumericalAnalysis.gfdPointStiffnessScalar`,
  `NumericalAnalysis.dotProduct_gfdPointStiffnessTensor_mulVec`,
  `NumericalAnalysis.gfdPointStiffnessTensor_const_integrable_and_eq`,
  `NumericalAnalysis.gfdPointStiffnessTensor_const`,
  `NumericalAnalysis.gfdPointStiffnessTensor_scalar`,
  `NumericalAnalysis.isSymm_gfdPointStiffnessScalar`,
  `NumericalAnalysis.posSemidef_gfdPointStiffnessScalar`,
  `NumericalAnalysis.dotProduct_gfdPointStiffnessScalar_mulVec`,
  `NumericalAnalysis.gfdPointStiffnessScalar_mulVec_const`.
* `NumericalAnalysis.posDef_gfdUnweightedGram_witness1D`,
  `NumericalAnalysis.gfdGradMatrix_witness1D`,
  `NumericalAnalysis.posDef_gfdUnweightedGram_witness2D`,
  `NumericalAnalysis.gfdGradMatrix_witness2D`,
  `NumericalAnalysis.det_gfdUnweightedGram_collinear2D`,
  `NumericalAnalysis.gfdObjective_collinear2D_nonunique`,
  `NumericalAnalysis.gfdGradMatrix_collinear2D_not_recover_orth`,
  `NumericalAnalysis.not_exists_linear_recover_collinear2D`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix ENNReal

namespace NumericalAnalysis

/-! ### 1. Displacement Matrix, Difference Matrix, and Taylor Residual Functionals -/

section StencilMatrices

variable {d m : ℕ}

/-- Displacement matrix `A(x₀, xSup) ∈ ℝ^{m × d}` with `(i, k)`-entry `xSup i k - x₀ k`. -/
def gfdDispMatrix (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i k ↦ xSup i k - x₀ k

/-- Definitional characterization of `NumericalAnalysis.gfdDispMatrix`. -/
theorem gfdDispMatrix_def (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) :
    gfdDispMatrix x₀ xSup = Matrix.of fun i k ↦ xSup i k - x₀ k := rfl

@[simp, grind =]
theorem gfdDispMatrix_apply (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) (k : Fin d) :
    gfdDispMatrix x₀ xSup i k = xSup i k - x₀ k := rfl

/-- Applying `gfdDispMatrix x₀ xSup` to `g.ofLp` computes `⟪xSup i - x₀, g⟫_ℝ`. -/
@[simp, grind =]
theorem gfdDispMatrix_mulVec_apply (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    (gfdDispMatrix x₀ xSup *ᵥ g.ofLp) i = ⟪xSup i - x₀, g⟫_ℝ := by
  rw [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

/-- Translation invariance of `gfdDispMatrix` under simultaneous shifts of all stencil nodes. -/
@[simp]
theorem gfdDispMatrix_translate (x₀ z : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) :
    gfdDispMatrix (x₀ + z) (fun i ↦ xSup i + z) = gfdDispMatrix x₀ xSup := by
  ext i k; simp

/-- Homogeneous scaling of `gfdDispMatrix` under uniform dilation of the stencil cloud. -/
theorem gfdDispMatrix_smul (s : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) :
    gfdDispMatrix (s • x₀) (fun i ↦ s • xSup i) = s • gfdDispMatrix x₀ xSup := by
  ext i k; simp [mul_sub]

/-- Single-column matrix `-1_m ∈ ℝ^{m × 1}` with constant entry `-1`. -/
def gfdNegOnesCol (m : ℕ) : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1

/-- Definitional characterization of `NumericalAnalysis.gfdNegOnesCol`. -/
theorem gfdNegOnesCol_def (m : ℕ) : gfdNegOnesCol m = Matrix.of fun _ _ ↦ -1 := rfl

@[simp, grind =]
theorem gfdNegOnesCol_apply (m : ℕ) (i : Fin m) (j : Fin 1) : gfdNegOnesCol m i j = -1 := rfl

/-- Augmented local difference matrix `D_m = [-1_m | I_m] ∈ ℝ^{m × (m + 1)}`, sending a local
nodal vector `uE : Fin (m + 1) → ℝ` to the neighbor differences `uE i.succ - uE 0`. -/
def gfdDiffMatrix (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.cases (-1) (fun j ↦ if i = j then 1 else 0)

/-- Definitional characterization of `NumericalAnalysis.gfdDiffMatrix`. -/
theorem gfdDiffMatrix_def (m : ℕ) :
    gfdDiffMatrix m = Matrix.of fun i ↦ Fin.cases (-1) (fun j ↦ if i = j then 1 else 0) := rfl

@[simp, grind =]
theorem gfdDiffMatrix_apply_zero (m : ℕ) (i : Fin m) : gfdDiffMatrix m i 0 = -1 := rfl

@[simp, grind =]
theorem gfdDiffMatrix_apply_succ (m : ℕ) (i j : Fin m) :
    gfdDiffMatrix m i j.succ = if i = j then 1 else 0 := rfl

/-- Explicit index-value formula for entries of `gfdDiffMatrix m`. -/
theorem gfdDiffMatrix_apply (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    gfdDiffMatrix m i j = if j.val = 0 then -1 else if i.val + 1 = j.val then 1 else 0 := by
  cases j using Fin.cases with
  | zero => simp
  | succ k => simp [Fin.ext_iff]

/-- Block column decomposition `D_m = [-1_m | I_m]` identifying `gfdDiffMatrix m` with
`Matrix.fromCols (gfdNegOnesCol m) 1` along `Fin.cases (Sum.inl 0) Sum.inr`. -/
theorem gfdDiffMatrix_eq_fromCols_negOnes_one (m : ℕ) :
    gfdDiffMatrix m =
      (Matrix.fromCols (gfdNegOnesCol m) (1 : Matrix (Fin m) (Fin m) ℝ)).submatrix id
        (Fin.cases (Sum.inl 0) Sum.inr) := by
  ext i j; cases j using Fin.cases with | zero => rfl | succ j => simp [Matrix.one_apply]

/-- Row-wise action `(D_m *ᵥ uE)_i = uE (i.succ) - uE 0` of `gfdDiffMatrix`. -/
@[simp, grind =]
theorem gfdDiffMatrix_mulVec_apply (uE : Fin (m + 1) → ℝ) (i : Fin m) :
    (gfdDiffMatrix m *ᵥ uE) i = uE i.succ - uE 0 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; simp [sub_eq_add_neg, add_comm]

/-- Every constant nodal vector lies in the kernel of `gfdDiffMatrix m`. -/
@[simp]
theorem gfdDiffMatrix_mulVec_const (m : ℕ) (c : ℝ) :
    gfdDiffMatrix m *ᵥ (fun _ ↦ c) = 0 := by ext i; simp

/-- Weighted discrete `ℓ²` Taylor residual functional
`J_w(g; uE) = ∑ i, w i * (⟪xSup i - x₀, g⟫_ℝ - (uE i.succ - uE 0)) ^ 2`. -/
noncomputable def gfdWeightedObjective (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (uE : Fin (m + 1) → ℝ) (g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin m, w i * (⟪xSup i - x₀, g⟫_ℝ - (uE i.succ - uE 0)) ^ 2

/-- Definitional characterization of `NumericalAnalysis.gfdWeightedObjective`. -/
theorem gfdWeightedObjective_def (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (uE : Fin (m + 1) → ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    gfdWeightedObjective x₀ xSup w uE g =
      ∑ i : Fin m, w i * (⟪xSup i - x₀, g⟫_ℝ - (uE i.succ - uE 0)) ^ 2 := rfl

/-- Unweighted discrete `ℓ²` Taylor residual functional `J(g; uE) = J_{1}(g; uE)`. -/
noncomputable def gfdObjective (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (uE : Fin (m + 1) → ℝ) (g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gfdWeightedObjective x₀ xSup (fun _ ↦ 1) uE g

/-- Definitional characterization of `NumericalAnalysis.gfdObjective`. -/
theorem gfdObjective_def (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (uE : Fin (m + 1) → ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    gfdObjective x₀ xSup uE g = gfdWeightedObjective x₀ xSup (fun _ ↦ 1) uE g := rfl

@[simp, grind =]
theorem gfdWeightedObjective_ones (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (uE : Fin (m + 1) → ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    gfdWeightedObjective x₀ xSup (fun _ ↦ 1) uE g = gfdObjective x₀ xSup uE g := rfl

/-- Explicit sum expansion of the unweighted residual `gfdObjective`. -/
theorem gfdObjective_eq_sum (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (uE : Fin (m + 1) → ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    gfdObjective x₀ xSup uE g =
      ∑ i : Fin m, (⟪xSup i - x₀, g⟫_ℝ - (uE i.succ - uE 0)) ^ 2 := by
  simp [gfdObjective_def, gfdWeightedObjective_def]

/-- Scaling the weight vector to a constant `c` scales `gfdWeightedObjective` by `c`. -/
theorem gfdWeightedObjective_const (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (uE : Fin (m + 1) → ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    gfdWeightedObjective x₀ xSup (fun _ ↦ c) uE g = c * gfdObjective x₀ xSup uE g := by
  rw [gfdWeightedObjective_def, gfdObjective_eq_sum, Finset.mul_sum]

/-- Matrix-vector quadratic factorization `J_w(g; uE) = (A g - D_m uE)ᵀ diag(w) (A g - D_m uE)`. -/
theorem gfdWeightedObjective_eq_dotProduct (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (uE : Fin (m + 1) → ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    gfdWeightedObjective x₀ xSup w uE g =
      (gfdDispMatrix x₀ xSup *ᵥ g.ofLp - gfdDiffMatrix m *ᵥ uE) ⬝ᵥ
        (Matrix.diagonal w *ᵥ (gfdDispMatrix x₀ xSup *ᵥ g.ofLp - gfdDiffMatrix m *ᵥ uE)) := by
  rw [gfdWeightedObjective_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.sub_apply, Matrix.mulVec_diagonal, gfdDispMatrix_mulVec_apply,
    gfdDiffMatrix_mulVec_apply]; ring

/-- Nonnegativity of `gfdWeightedObjective` under nonnegative weights `w i ≥ 0`. -/
theorem gfdWeightedObjective_nonneg (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (uE : Fin (m + 1) → ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gfdWeightedObjective x₀ xSup w uE g :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- Nonnegativity of the unweighted residual `gfdObjective`. -/
theorem gfdObjective_nonneg (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (uE : Fin (m + 1) → ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gfdObjective x₀ xSup uE g :=
  gfdWeightedObjective_nonneg x₀ xSup (fun _ ↦ zero_le_one) uE g

end StencilMatrices

/-! ### 2. Weighted Gram Matrices, GFD Gradient Matrices, and Quadratic Optimality -/

section LeastSquares

variable {d m : ℕ}

/-- Weighted Gram matrix `G_w = Aᵀ * diag(w) * A ∈ ℝ^{d × d}` of a GFD stencil. -/
def gfdGramMatrix (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (gfdDispMatrix x₀ xSup)ᵀ * Matrix.diagonal w * gfdDispMatrix x₀ xSup

/-- Definitional characterization of `NumericalAnalysis.gfdGramMatrix`. -/
theorem gfdGramMatrix_def (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) :
    gfdGramMatrix x₀ xSup w =
      (gfdDispMatrix x₀ xSup)ᵀ * Matrix.diagonal w * gfdDispMatrix x₀ xSup := rfl

/-- Unweighted Gram matrix `G = Aᵀ * A ∈ ℝ^{d × d}` of a GFD stencil. -/
def gfdUnweightedGram (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (gfdDispMatrix x₀ xSup)ᵀ * gfdDispMatrix x₀ xSup

/-- Definitional characterization of `NumericalAnalysis.gfdUnweightedGram`. -/
theorem gfdUnweightedGram_def (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) :
    gfdUnweightedGram x₀ xSup = (gfdDispMatrix x₀ xSup)ᵀ * gfdDispMatrix x₀ xSup := rfl

@[simp, grind =]
theorem gfdGramMatrix_ones (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) :
    gfdGramMatrix x₀ xSup (fun _ ↦ 1) = gfdUnweightedGram x₀ xSup := by
  simp [gfdGramMatrix_def, gfdUnweightedGram_def]

/-- Scaling the weight vector to a constant `c` scales the Gram matrix by `c`. -/
theorem gfdGramMatrix_const (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    gfdGramMatrix x₀ xSup (fun _ ↦ c) = c • gfdUnweightedGram x₀ xSup := by
  have hdiag : Matrix.diagonal (fun _ : Fin m ↦ c) = c • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [gfdGramMatrix_def, hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    gfdUnweightedGram_def]

/-- Quadratic form evaluation `vᵀ G_w v = ∑ i, w i * ⟪xSup i - x₀, v⟫_ℝ ^ 2`. -/
theorem dotProduct_gfdGramMatrix_mulVec (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    v.ofLp ⬝ᵥ (gfdGramMatrix x₀ xSup w *ᵥ v.ofLp) =
      ∑ i : Fin m, w i * ⟪xSup i - x₀, v⟫_ℝ ^ 2 := by
  rw [gfdGramMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec_diagonal, gfdDispMatrix_mulVec_apply]; ring

/-- Weighted GFD gradient matrix `B_w = G_w⁻¹ * Aᵀ * diag(w) * D_m ∈ ℝ^{d × (m + 1)}`. -/
noncomputable def gfdWeightedGradMatrix (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) :
    Matrix (Fin d) (Fin (m + 1)) ℝ :=
  (gfdGramMatrix x₀ xSup w)⁻¹ * (gfdDispMatrix x₀ xSup)ᵀ * Matrix.diagonal w * gfdDiffMatrix m

/-- Definitional characterization of `NumericalAnalysis.gfdWeightedGradMatrix`. -/
theorem gfdWeightedGradMatrix_def (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) :
    gfdWeightedGradMatrix x₀ xSup w =
      (gfdGramMatrix x₀ xSup w)⁻¹ * (gfdDispMatrix x₀ xSup)ᵀ *
        Matrix.diagonal w * gfdDiffMatrix m := rfl

/-- Unweighted GFD gradient matrix `B = (Aᵀ A)⁻¹ * Aᵀ * D_m ∈ ℝ^{d × (m + 1)}`. -/
noncomputable def gfdGradMatrix (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin (m + 1)) ℝ :=
  (gfdUnweightedGram x₀ xSup)⁻¹ * (gfdDispMatrix x₀ xSup)ᵀ * gfdDiffMatrix m

/-- Definitional characterization of `NumericalAnalysis.gfdGradMatrix`. -/
theorem gfdGradMatrix_def (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) :
    gfdGradMatrix x₀ xSup =
      (gfdUnweightedGram x₀ xSup)⁻¹ * (gfdDispMatrix x₀ xSup)ᵀ * gfdDiffMatrix m := rfl

@[simp, grind =]
theorem gfdWeightedGradMatrix_ones (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) :
    gfdWeightedGradMatrix x₀ xSup (fun _ ↦ 1) = gfdGradMatrix x₀ xSup := by
  simp [gfdWeightedGradMatrix_def, gfdGradMatrix_def]

/-- Scale invariance of the GFD gradient operator for any nonzero constant weight `c ≠ 0`. -/
theorem gfdWeightedGradMatrix_const (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : c ≠ 0) :
    gfdWeightedGradMatrix x₀ xSup (fun _ ↦ c) = gfdGradMatrix x₀ xSup := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · ext k _; exact Fin.elim0 k
  · have hdiag : Matrix.diagonal (fun _ : Fin m ↦ c) = c • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    let G := gfdUnweightedGram x₀ xSup
    rw [gfdWeightedGradMatrix_def, gfdGradMatrix_def, gfdGramMatrix_const, hdiag]
    by_cases hG : IsUnit G.det
    · have hcG : IsUnit (c • G).det := by
        rw [Matrix.det_smul, Fintype.card_fin]; exact (IsUnit.mk0 c hc).pow d |>.mul hG
      have hinv : (c • G)⁻¹ = c⁻¹ • G⁻¹ := by
        have hmul : (c • G) * (c⁻¹ • G⁻¹) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
            Matrix.mul_nonsing_inv G hG]
        calc
          (c • G)⁻¹ = (c • G)⁻¹ * ((c • G) * (c⁻¹ • G⁻¹)) := by rw [hmul, Matrix.mul_one]
          _ = ((c • G)⁻¹ * (c • G)) * (c⁻¹ • G⁻¹) := by rw [Matrix.mul_assoc]
          _ = c⁻¹ • G⁻¹ := by rw [Matrix.nonsing_inv_mul (c • G) hcG, Matrix.one_mul]
      rw [hinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc,
        one_smul]
    · have hcG : ¬ IsUnit (c • G).det := by
        rw [Matrix.det_smul, Fintype.card_fin, isUnit_iff_ne_zero, mul_ne_zero_iff, not_and_or]
        exact Or.inr (by rwa [isUnit_iff_ne_zero] at hG)
      rw [Matrix.nonsing_inv_apply_not_isUnit (c • G) hcG,
        Matrix.nonsing_inv_apply_not_isUnit G hG]; simp

/-- Symmetry of the weighted Gram matrix `gfdGramMatrix x₀ xSup w` for any weight vector `w`. -/
theorem isSymm_gfdGramMatrix (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) :
    (gfdGramMatrix x₀ xSup w).IsSymm := by
  rw [Matrix.IsSymm, gfdGramMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Symmetry of the unweighted Gram matrix `gfdUnweightedGram x₀ xSup`. -/
theorem isSymm_gfdUnweightedGram (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) :
    (gfdUnweightedGram x₀ xSup).IsSymm := by
  rw [← gfdGramMatrix_ones]; exact isSymm_gfdGramMatrix x₀ xSup _

/-- Positive semidefiniteness of `gfdGramMatrix x₀ xSup w` whenever `w i ≥ 0` for all `i`. -/
theorem posSemidef_gfdGramMatrix (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (gfdGramMatrix x₀ xSup w).PosSemidef := by
  rw [gfdGramMatrix_def]
  simpa using (Matrix.PosSemidef.diagonal hw).conjTranspose_mul_mul_same (gfdDispMatrix x₀ xSup)

/-- Positive semidefiniteness of the unweighted Gram matrix `gfdUnweightedGram x₀ xSup`. -/
theorem posSemidef_gfdUnweightedGram (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) :
    (gfdUnweightedGram x₀ xSup).PosSemidef := by
  rw [← gfdGramMatrix_ones]; exact posSemidef_gfdGramMatrix x₀ xSup (fun _ ↦ zero_le_one)

/-- Under strictly positive weights `w i > 0`, `gfdGramMatrix x₀ xSup w` is positive definite if
and only if `(gfdDispMatrix x₀ xSup).mulVec` is injective. -/
theorem posDef_gfdGramMatrix_iff_injective (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    (gfdGramMatrix x₀ xSup w).PosDef ↔ Function.Injective (gfdDispMatrix x₀ xSup).mulVec := by
  refine ⟨fun hPD u v huv ↦ ?_, fun hInj ↦ ?_⟩
  · by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hAz : gfdDispMatrix x₀ xSup *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hGz : gfdGramMatrix x₀ xSup w *ᵥ (u - v) = 0 := by
      rw [gfdGramMatrix_def, ← Matrix.mulVec_mulVec, hAz, Matrix.mulVec_zero]
    have hpos := hPD.dotProduct_mulVec_pos hsub
    rw [hGz, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  · rw [gfdGramMatrix_def]
    simpa using (Matrix.PosDef.diagonal hw).conjTranspose_mul_mul_same hInj

/-- `gfdUnweightedGram x₀ xSup` is positive definite iff `(gfdDispMatrix x₀ xSup).mulVec` is
injective. -/
theorem posDef_gfdUnweightedGram_iff_injective (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) :
    (gfdUnweightedGram x₀ xSup).PosDef ↔ Function.Injective (gfdDispMatrix x₀ xSup).mulVec := by
  rw [← gfdGramMatrix_ones]; exact posDef_gfdGramMatrix_iff_injective x₀ xSup (fun _ ↦ zero_lt_one)

/-- Geometric characterization of injectivity of `(gfdDispMatrix x₀ xSup).mulVec` via spanning of
the support displacements `xSup i - x₀` in `EuclideanSpace ℝ (Fin d)`. -/
theorem injective_gfdDispMatrix_mulVec_iff_span_eq_top
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d)) :
    Function.Injective (gfdDispMatrix x₀ xSup).mulVec ↔
      Submodule.span ℝ (Set.range fun i : Fin m ↦ xSup i - x₀) = ⊤ := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range fun i : Fin m ↦ xSup i - x₀)
  rw [← S.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  refine ⟨fun hInj g hg ↦ ?_, fun hOrth u v huv ↦ ?_⟩
  · have hAz : gfdDispMatrix x₀ xSup *ᵥ g.ofLp = 0 := by
      ext i; rw [Pi.zero_apply, gfdDispMatrix_mulVec_apply, real_inner_comm]
      exact (Submodule.mem_orthogonal' S g).mp hg _ (Submodule.subset_span (Set.mem_range_self i))
    have h0 : g.ofLp = (0 : Fin d → ℝ) := hInj (by rw [hAz, Matrix.mulVec_zero])
    exact WithLp.ofLp_injective 2 h0
  · let g : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (u - v)
    have hg : g ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal']
      intro y hy
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hy
      rintro _ ⟨i, rfl⟩
      have hsub : (gfdDispMatrix x₀ xSup *ᵥ g.ofLp) i = 0 := by
        change (gfdDispMatrix x₀ xSup *ᵥ (u - v)) i = 0
        rw [Matrix.mulVec_sub, Pi.sub_apply, congr_fun huv i, sub_self]
      rw [gfdDispMatrix_mulVec_apply, real_inner_comm] at hsub
      exact hsub
    exact sub_eq_zero.mp (congr_arg WithLp.ofLp (hOrth g hg))

/-- Under strictly positive weights `w i > 0`, `gfdGramMatrix x₀ xSup w` is positive definite iff
the displacement vectors `xSup i - x₀` span `EuclideanSpace ℝ (Fin d)`. -/
theorem posDef_gfdGramMatrix_iff_span_eq_top (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    (gfdGramMatrix x₀ xSup w).PosDef ↔
      Submodule.span ℝ (Set.range fun i : Fin m ↦ xSup i - x₀) = ⊤ :=
  (posDef_gfdGramMatrix_iff_injective x₀ xSup hw).trans
    (injective_gfdDispMatrix_mulVec_iff_span_eq_top x₀ xSup)

/-- Every positive definite `gfdGramMatrix` is invertible (`IsUnit`). -/
theorem isUnit_gfdGramMatrix_of_posDef {x₀ : EuclideanSpace ℝ (Fin d)}
    {xSup : Fin m → EuclideanSpace ℝ (Fin d)} {w : Fin m → ℝ}
    (hG : (gfdGramMatrix x₀ xSup w).PosDef) : IsUnit (gfdGramMatrix x₀ xSup w) := hG.isUnit

/-- Every positive definite `gfdUnweightedGram` is invertible (`IsUnit`). -/
theorem isUnit_gfdUnweightedGram_of_posDef {x₀ : EuclideanSpace ℝ (Fin d)}
    {xSup : Fin m → EuclideanSpace ℝ (Fin d)}
    (hG : (gfdUnweightedGram x₀ xSup).PosDef) : IsUnit (gfdUnweightedGram x₀ xSup) := hG.isUnit

/-- Compactness-based Rayleigh coercivity of a positive definite `gfdGramMatrix`. -/
theorem exists_pos_coercive_of_posDef_gfdGramMatrix
    {x₀ : EuclideanSpace ℝ (Fin d)} {xSup : Fin m → EuclideanSpace ℝ (Fin d)} {w : Fin m → ℝ}
    (hG : (gfdGramMatrix x₀ xSup w).PosDef) :
    ∃ α > 0, ∀ v : EuclideanSpace ℝ (Fin d),
      α * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (gfdGramMatrix x₀ xSup w *ᵥ v.ofLp) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    obtain rfl : v = 0 := Subsingleton.elim v 0; simp
  · let q : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun u ↦ u.ofLp ⬝ᵥ (gfdGramMatrix x₀ xSup w *ᵥ u.ofLp)
    have hq_cont : Continuous q := by
      simp only [q, dotProduct_gfdGramMatrix_mulVec]
      exact continuous_finsetSum _ fun i _ ↦
        continuous_const.mul ((continuous_const.inner continuous_id).pow 2)
    let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp [S]⟩
    obtain ⟨u₀, hu₀S, hu₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn hS_ne hq_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀S
    have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
      have : u₀ = 0 := WithLp.ofLp_injective 2 h0; simp [this] at hu₀_norm
    refine ⟨q u₀, by simpa [q] using hG.dotProduct_mulVec_pos hu₀_ne, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
      have huS : u ∈ S := by simp [S, u, norm_smul, inv_mul_cancel₀ hvn.ne']
      have hmin : q u₀ ≤ q u := hu₀_min huS
      have hq_scale : q u = ‖v‖⁻¹ ^ 2 * q v := by
        change (‖v‖⁻¹ • v.ofLp) ⬝ᵥ (gfdGramMatrix x₀ xSup w *ᵥ (‖v‖⁻¹ • v.ofLp)) =
          ‖v‖⁻¹ ^ 2 * (v.ofLp ⬝ᵥ (gfdGramMatrix x₀ xSup w *ᵥ v.ofLp))
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
      rw [hq_scale] at hmin
      calc
        q u₀ * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ ^ 2 * q v * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖)
        _ = (‖v‖⁻¹ * ‖v‖) ^ 2 * q v := by ring
        _ = q v := by rw [inv_mul_cancel₀ hvn.ne', one_pow, one_mul]

/-- Normal-equation matrix identity `G_w * B_w = Aᵀ * diag(w) * D_m` when `G_w` is invertible. -/
theorem gfdGramMatrix_mul_gfdWeightedGradMatrix
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (w : Fin m → ℝ) (hG : IsUnit (gfdGramMatrix x₀ xSup w)) :
    gfdGramMatrix x₀ xSup w * gfdWeightedGradMatrix x₀ xSup w =
      (gfdDispMatrix x₀ xSup)ᵀ * Matrix.diagonal w * gfdDiffMatrix m := by
  have hdet : IsUnit (gfdGramMatrix x₀ xSup w).det := (Matrix.isUnit_iff_isUnit_det _).mp hG
  simp only [gfdWeightedGradMatrix_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Normal-equation matrix identity `G * B = Aᵀ * D_m` when `G` is invertible. -/
theorem gfdUnweightedGram_mul_gfdGradMatrix
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (hG : IsUnit (gfdUnweightedGram x₀ xSup)) :
    gfdUnweightedGram x₀ xSup * gfdGradMatrix x₀ xSup =
      (gfdDispMatrix x₀ xSup)ᵀ * gfdDiffMatrix m := by
  simpa using gfdGramMatrix_mul_gfdWeightedGradMatrix x₀ xSup (fun _ ↦ 1) (by simpa using hG)

/-- Exact quadratic excess decomposition of `gfdWeightedObjective` around `B_w *ᵥ uE` whenever
`gfdGramMatrix x₀ xSup w` is invertible. -/
theorem gfdWeightedObjective_eq_min_add_quad
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (w : Fin m → ℝ) (hG : IsUnit (gfdGramMatrix x₀ xSup w))
    (uE : Fin (m + 1) → ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    gfdWeightedObjective x₀ xSup w uE g =
      gfdWeightedObjective x₀ xSup w uE
        (WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSup w *ᵥ uE)) +
      (g.ofLp - gfdWeightedGradMatrix x₀ xSup w *ᵥ uE) ⬝ᵥ
        (gfdGramMatrix x₀ xSup w *ᵥ (g.ofLp - gfdWeightedGradMatrix x₀ xSup w *ᵥ uE)) := by
  let A := gfdDispMatrix x₀ xSup
  let W := Matrix.diagonal w
  let gStar : Fin d → ℝ := gfdWeightedGradMatrix x₀ xSup w *ᵥ uE
  let r₀ : Fin m → ℝ := A *ᵥ gStar - gfdDiffMatrix m *ᵥ uE
  let δ : Fin d → ℝ := g.ofLp - gStar
  have hnorm : (Aᵀ * W) *ᵥ r₀ = 0 := by
    dsimp [r₀, gStar]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← gfdGramMatrix_def,
      Matrix.mulVec_mulVec, gfdGramMatrix_mul_gfdWeightedGradMatrix x₀ xSup w hG,
      ← Matrix.mulVec_mulVec, sub_self]
  have horth₁ : (A *ᵥ δ) ⬝ᵥ (W *ᵥ r₀) = 0 := by
    calc
      (A *ᵥ δ) ⬝ᵥ (W *ᵥ r₀) = (W *ᵥ r₀) ⬝ᵥ (A *ᵥ δ) := dotProduct_comm _ _
      _ = ((W *ᵥ r₀) ᵥ* A) ⬝ᵥ δ := Matrix.dotProduct_mulVec _ _ _
      _ = (Aᵀ *ᵥ (W *ᵥ r₀)) ⬝ᵥ δ := by rw [← Matrix.mulVec_transpose]
      _ = ((Aᵀ * W) *ᵥ r₀) ⬝ᵥ δ := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hnorm, zero_dotProduct]
  have horth₂ : r₀ ⬝ᵥ (W *ᵥ (A *ᵥ δ)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.diagonal_transpose,
      dotProduct_comm, horth₁]
  have hr : A *ᵥ g.ofLp - gfdDiffMatrix m *ᵥ uE = r₀ + A *ᵥ δ := by
    dsimp [r₀, δ]; rw [Matrix.mulVec_sub]; abel
  have hquad : (A *ᵥ δ) ⬝ᵥ (W *ᵥ (A *ᵥ δ)) = δ ⬝ᵥ (gfdGramMatrix x₀ xSup w *ᵥ δ) := by
    calc
      (A *ᵥ δ) ⬝ᵥ (W *ᵥ (A *ᵥ δ)) = (W *ᵥ (A *ᵥ δ)) ⬝ᵥ (A *ᵥ δ) := dotProduct_comm _ _
      _ = ((W *ᵥ (A *ᵥ δ)) ᵥ* A) ⬝ᵥ δ := Matrix.dotProduct_mulVec _ _ _
      _ = (Aᵀ *ᵥ (W *ᵥ (A *ᵥ δ))) ⬝ᵥ δ := by rw [← Matrix.mulVec_transpose]
      _ = (gfdGramMatrix x₀ xSup w *ᵥ δ) ⬝ᵥ δ := by
        rw [gfdGramMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = δ ⬝ᵥ (gfdGramMatrix x₀ xSup w *ᵥ δ) := dotProduct_comm _ _
  rw [gfdWeightedObjective_eq_dotProduct, gfdWeightedObjective_eq_dotProduct]
  change (A *ᵥ g.ofLp - gfdDiffMatrix m *ᵥ uE) ⬝ᵥ (W *ᵥ (A *ᵥ g.ofLp - gfdDiffMatrix m *ᵥ uE)) =
    r₀ ⬝ᵥ (W *ᵥ r₀) + δ ⬝ᵥ (gfdGramMatrix x₀ xSup w *ᵥ δ)
  rw [hr, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, horth₁, horth₂,
    add_zero, zero_add, hquad]

/-- Unweighted quadratic excess decomposition around `B *ᵥ uE`. -/
theorem gfdObjective_eq_min_add_quad
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (hG : IsUnit (gfdUnweightedGram x₀ xSup))
    (uE : Fin (m + 1) → ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    gfdObjective x₀ xSup uE g =
      gfdObjective x₀ xSup uE (WithLp.toLp 2 (gfdGradMatrix x₀ xSup *ᵥ uE)) +
      (g.ofLp - gfdGradMatrix x₀ xSup *ᵥ uE) ⬝ᵥ
        (gfdUnweightedGram x₀ xSup *ᵥ (g.ofLp - gfdGradMatrix x₀ xSup *ᵥ uE)) := by
  simpa using gfdWeightedObjective_eq_min_add_quad x₀ xSup (fun _ ↦ 1) (by simpa using hG) uE g

/-- Global least-squares optimality of `gfdWeightedGradMatrix x₀ xSup w *ᵥ uE` when `w i ≥ 0`
and `gfdGramMatrix x₀ xSup w` is invertible. -/
theorem isLeast_gfdWeightedObjective
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (hG : IsUnit (gfdGramMatrix x₀ xSup w))
    (uE : Fin (m + 1) → ℝ) :
    IsLeast (Set.range (gfdWeightedObjective x₀ xSup w uE))
      (gfdWeightedObjective x₀ xSup w uE
        (WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSup w *ᵥ uE))) := by
  refine ⟨⟨WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSup w *ᵥ uE), rfl⟩, ?_⟩
  rintro _ ⟨g, rfl⟩
  rw [gfdWeightedObjective_eq_min_add_quad x₀ xSup w hG uE g]
  have hpsd := (posSemidef_gfdGramMatrix x₀ xSup hw).dotProduct_mulVec_nonneg
    (g.ofLp - gfdWeightedGradMatrix x₀ xSup w *ᵥ uE)
  rw [star_trivial] at hpsd; linarith

/-- Global least-squares optimality of `gfdGradMatrix x₀ xSup *ᵥ uE` for `gfdObjective`. -/
theorem isLeast_gfdObjective
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (hG : IsUnit (gfdUnweightedGram x₀ xSup)) (uE : Fin (m + 1) → ℝ) :
    IsLeast (Set.range (gfdObjective x₀ xSup uE))
      (gfdObjective x₀ xSup uE (WithLp.toLp 2 (gfdGradMatrix x₀ xSup *ᵥ uE))) := by
  have hfun : gfdObjective x₀ xSup uE = gfdWeightedObjective x₀ xSup (fun _ ↦ 1) uE := rfl
  rw [hfun, ← gfdWeightedGradMatrix_ones]
  exact isLeast_gfdWeightedObjective x₀ xSup (fun _ ↦ zero_le_one) (by simpa using hG) uE

/-- Strict uniqueness of the weighted GFD least-squares minimizer under `PosDef`. -/
theorem gfdWeightedObjective_eq_min_iff
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    {w : Fin m → ℝ} (hG : (gfdGramMatrix x₀ xSup w).PosDef)
    (uE : Fin (m + 1) → ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    gfdWeightedObjective x₀ xSup w uE g =
      gfdWeightedObjective x₀ xSup w uE
        (WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSup w *ᵥ uE)) ↔
      g = WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSup w *ᵥ uE) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [gfdWeightedObjective_eq_min_add_quad x₀ xSup w hG.isUnit uE g] at heq
  have hquad0 :
      (g.ofLp - gfdWeightedGradMatrix x₀ xSup w *ᵥ uE) ⬝ᵥ
        (gfdGramMatrix x₀ xSup w *ᵥ (g.ofLp - gfdWeightedGradMatrix x₀ xSup w *ᵥ uE)) = 0 := by
    linarith
  by_contra hne
  have hsub : g.ofLp - gfdWeightedGradMatrix x₀ xSup w *ᵥ uE ≠ 0 := fun h0 ↦
    hne (WithLp.ofLp_injective 2 (sub_eq_zero.mp h0))
  have hpos := hG.dotProduct_mulVec_pos hsub
  rw [star_trivial, hquad0] at hpos; exact lt_irrefl 0 hpos

/-- Strict uniqueness of the unweighted GFD least-squares minimizer under `PosDef`. -/
theorem gfdObjective_eq_min_iff
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (hG : (gfdUnweightedGram x₀ xSup).PosDef)
    (uE : Fin (m + 1) → ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    gfdObjective x₀ xSup uE g =
      gfdObjective x₀ xSup uE (WithLp.toLp 2 (gfdGradMatrix x₀ xSup *ᵥ uE)) ↔
      g = WithLp.toLp 2 (gfdGradMatrix x₀ xSup *ᵥ uE) := by
  simpa using gfdWeightedObjective_eq_min_iff x₀ xSup (w := fun _ ↦ 1) (by simpa using hG) uE g

end LeastSquares

/-! ### 3. Linear Taylor Shape Rows, Polynomial Consistency, Derivative, and Error Bound -/

section ShapeAndConsistency

variable {d m : ℕ}

/-- Weighted linear Taylor shape vector `N_w(x) = (x - x₀)ᵀ B_w + e₀ᵀ : Fin (m + 1) → ℝ`. -/
noncomputable def gfdWeightedShapeRow (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin (m + 1) → ℝ :=
  ((x - x₀).ofLp ᵥ* gfdWeightedGradMatrix x₀ xSup w) + Fin.cases 1 (fun _ ↦ 0)

/-- Definitional characterization of `NumericalAnalysis.gfdWeightedShapeRow`. -/
theorem gfdWeightedShapeRow_def (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gfdWeightedShapeRow x₀ xSup w x =
      ((x - x₀).ofLp ᵥ* gfdWeightedGradMatrix x₀ xSup w) + Fin.cases 1 (fun _ ↦ 0) := rfl

/-- Unweighted linear Taylor shape vector `N(x) = (x - x₀)ᵀ B + e₀ᵀ : Fin (m + 1) → ℝ`. -/
noncomputable def gfdShapeRow (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Fin (m + 1) → ℝ :=
  ((x - x₀).ofLp ᵥ* gfdGradMatrix x₀ xSup) + Fin.cases 1 (fun _ ↦ 0)

/-- Definitional characterization of `NumericalAnalysis.gfdShapeRow`. -/
theorem gfdShapeRow_def (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    gfdShapeRow x₀ xSup x =
      ((x - x₀).ofLp ᵥ* gfdGradMatrix x₀ xSup) + Fin.cases 1 (fun _ ↦ 0) := rfl

@[simp, grind =]
theorem gfdWeightedShapeRow_ones (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    gfdWeightedShapeRow x₀ xSup (fun _ ↦ 1) x = gfdShapeRow x₀ xSup x := by
  simp [gfdWeightedShapeRow_def, gfdShapeRow_def]

/-- Scale invariance of `gfdWeightedShapeRow` for nonzero constant weights `c ≠ 0`. -/
theorem gfdWeightedShapeRow_const (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : c ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    gfdWeightedShapeRow x₀ xSup (fun _ ↦ c) x = gfdShapeRow x₀ xSup x := by
  rw [gfdWeightedShapeRow_def, gfdWeightedGradMatrix_const x₀ xSup hc, gfdShapeRow_def]

/-- Weighted point-based linear Taylor trial evaluation `u_{h,w}(x) = uE 0 + ⟪x - x₀, B_w uE⟫_ℝ`. -/
noncomputable def gfdWeightedTrialEval (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (uE : Fin (m + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  uE 0 + ⟪x - x₀, WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSup w *ᵥ uE)⟫_ℝ

/-- Definitional characterization of `NumericalAnalysis.gfdWeightedTrialEval`. -/
theorem gfdWeightedTrialEval_def (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (uE : Fin (m + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gfdWeightedTrialEval x₀ xSup w uE x =
      uE 0 + ⟪x - x₀, WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSup w *ᵥ uE)⟫_ℝ := rfl

/-- Unweighted point-based linear Taylor trial evaluation `u_h(x) = uE 0 + ⟪x - x₀, B uE⟫_ℝ`. -/
noncomputable def gfdTrialEval (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (uE : Fin (m + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  uE 0 + ⟪x - x₀, WithLp.toLp 2 (gfdGradMatrix x₀ xSup *ᵥ uE)⟫_ℝ

/-- Definitional characterization of `NumericalAnalysis.gfdTrialEval`. -/
theorem gfdTrialEval_def (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (uE : Fin (m + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gfdTrialEval x₀ xSup uE x =
      uE 0 + ⟪x - x₀, WithLp.toLp 2 (gfdGradMatrix x₀ xSup *ᵥ uE)⟫_ℝ := rfl

@[simp, grind =]
theorem gfdWeightedTrialEval_ones (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (uE : Fin (m + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gfdWeightedTrialEval x₀ xSup (fun _ ↦ 1) uE x = gfdTrialEval x₀ xSup uE x := by
  simp [gfdWeightedTrialEval_def, gfdTrialEval_def]

/-- Scale invariance of `gfdWeightedTrialEval` for nonzero constant weights `c ≠ 0`. -/
theorem gfdWeightedTrialEval_const_weight (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : c ≠ 0)
    (uE : Fin (m + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gfdWeightedTrialEval x₀ xSup (fun _ ↦ c) uE x = gfdTrialEval x₀ xSup uE x := by
  rw [gfdWeightedTrialEval_def, gfdWeightedGradMatrix_const x₀ xSup hc, gfdTrialEval_def]

/-- Shape-row dot-product representation `u_{h,w}(x) = N_w(x) ⬝ᵥ uE`. -/
theorem gfdWeightedTrialEval_eq_dotProduct_shapeRow
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (w : Fin m → ℝ) (uE : Fin (m + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gfdWeightedTrialEval x₀ xSup w uE x = gfdWeightedShapeRow x₀ xSup w x ⬝ᵥ uE := by
  have he₀ : (Fin.cases (1 : ℝ) (fun _ : Fin m ↦ (0 : ℝ))) ⬝ᵥ uE = uE 0 := by
    rw [dotProduct, Fin.sum_univ_succ]; simp
  rw [gfdWeightedShapeRow_def, add_dotProduct, ← Matrix.dotProduct_mulVec, he₀,
    gfdWeightedTrialEval_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm, add_comm]

/-- Shape-row dot-product representation `u_h(x) = N(x) ⬝ᵥ uE`. -/
theorem gfdTrialEval_eq_dotProduct_shapeRow
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (uE : Fin (m + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gfdTrialEval x₀ xSup uE x = gfdShapeRow x₀ xSup x ⬝ᵥ uE := by
  simpa using gfdWeightedTrialEval_eq_dotProduct_shapeRow x₀ xSup (fun _ ↦ 1) uE x

/-- Kronecker evaluation of `gfdWeightedShapeRow` at `x₀`: `N_w(x₀) = e₀`. -/
@[simp, grind =]
theorem gfdWeightedShapeRow_self (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) :
    gfdWeightedShapeRow x₀ xSup w x₀ = Fin.cases 1 (fun _ ↦ 0) := by
  simp [gfdWeightedShapeRow_def]

/-- Kronecker evaluation of `gfdShapeRow` at `x₀`: `N(x₀) = e₀`. -/
@[simp, grind =]
theorem gfdShapeRow_self (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) :
    gfdShapeRow x₀ xSup x₀ = Fin.cases 1 (fun _ ↦ 0) := by simp [gfdShapeRow_def]

/-- Nodal exactness at the central point `x₀`: `u_{h,w}(x₀) = uE 0`. -/
@[simp, grind =]
theorem gfdWeightedTrialEval_self (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) (uE : Fin (m + 1) → ℝ) :
    gfdWeightedTrialEval x₀ xSup w uE x₀ = uE 0 := by simp [gfdWeightedTrialEval_def]

/-- Nodal exactness at the central point `x₀`: `u_h(x₀) = uE 0`. -/
@[simp, grind =]
theorem gfdTrialEval_self (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (uE : Fin (m + 1) → ℝ) :
    gfdTrialEval x₀ xSup uE x₀ = uE 0 := by simp [gfdTrialEval_def]

/-- Constant-vector nullspace property `B_w *ᵥ (c • 1) = 0` for arbitrary stencils and weights. -/
@[simp]
theorem gfdWeightedGradMatrix_mulVec_const (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) (c : ℝ) :
    gfdWeightedGradMatrix x₀ xSup w *ᵥ (fun _ ↦ c) = 0 := by
  rw [gfdWeightedGradMatrix_def, ← Matrix.mulVec_mulVec, gfdDiffMatrix_mulVec_const,
    Matrix.mulVec_zero]

/-- Constant-vector nullspace property `B *ᵥ (c • 1) = 0` for arbitrary stencils. -/
@[simp]
theorem gfdGradMatrix_mulVec_const (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    gfdGradMatrix x₀ xSup *ᵥ (fun _ ↦ c) = 0 := by
  rw [gfdGradMatrix_def, ← Matrix.mulVec_mulVec, gfdDiffMatrix_mulVec_const, Matrix.mulVec_zero]

/-- Partition of unity `∑ j, N_{w,j}(x) = 1` for `gfdWeightedShapeRow` at every point `x`. -/
@[simp, grind =]
theorem sum_gfdWeightedShapeRow (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin (m + 1), gfdWeightedShapeRow x₀ xSup w x j = 1 := by
  have hdot : ∑ j : Fin (m + 1), gfdWeightedShapeRow x₀ xSup w x j =
      gfdWeightedShapeRow x₀ xSup w x ⬝ᵥ (fun _ ↦ 1) := by simp [dotProduct]
  rw [hdot, ← gfdWeightedTrialEval_eq_dotProduct_shapeRow, gfdWeightedTrialEval_def,
    gfdWeightedGradMatrix_mulVec_const, WithLp.toLp_zero, inner_zero_right, add_zero]

/-- Partition of unity `∑ j, N_j(x) = 1` for `gfdShapeRow` at every point `x`. -/
@[simp, grind =]
theorem sum_gfdShapeRow (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin (m + 1), gfdShapeRow x₀ xSup x j = 1 := by
  rw [← gfdWeightedShapeRow_ones]; exact sum_gfdWeightedShapeRow x₀ xSup _ x

/-- Constant field reproduction `u_{h,w}(x) = c` on constant nodal vectors. -/
@[simp]
theorem gfdWeightedTrialEval_const (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gfdWeightedTrialEval x₀ xSup w (fun _ ↦ c) x = c := by simp [gfdWeightedTrialEval_def]

/-- Constant field reproduction `u_h(x) = c` on constant nodal vectors. -/
@[simp]
theorem gfdTrialEval_const (x₀ : EuclideanSpace ℝ (Fin d))
    (xSup : Fin m → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gfdTrialEval x₀ xSup (fun _ ↦ c) x = c := by simp [gfdTrialEval_def]

/-- Exact affine gradient reproduction for `gfdWeightedGradMatrix` on arbitrary nodal vectors `uE`
agreeing with `y ↦ c + ⟪y, g⟫_ℝ` at `x₀` and `xSup`. -/
theorem gfdWeightedGradMatrix_mulVec_of_affine
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (w : Fin m → ℝ) (hG : IsUnit (gfdGramMatrix x₀ xSup w))
    {uE : Fin (m + 1) → ℝ} {c : ℝ} {g : EuclideanSpace ℝ (Fin d)}
    (hu₀ : uE 0 = c + ⟪x₀, g⟫_ℝ) (hu : ∀ i : Fin m, uE i.succ = c + ⟪xSup i, g⟫_ℝ) :
    gfdWeightedGradMatrix x₀ xSup w *ᵥ uE = g.ofLp := by
  have hdiff : gfdDiffMatrix m *ᵥ uE = gfdDispMatrix x₀ xSup *ᵥ g.ofLp := by
    ext i; rw [gfdDiffMatrix_mulVec_apply, hu i, hu₀, gfdDispMatrix_mulVec_apply, inner_sub_left]
    ring
  have hdet : IsUnit (gfdGramMatrix x₀ xSup w).det := (Matrix.isUnit_iff_isUnit_det _).mp hG
  rw [gfdWeightedGradMatrix_def, ← Matrix.mulVec_mulVec, hdiff, Matrix.mulVec_mulVec,
    Matrix.mul_assoc ((gfdGramMatrix x₀ xSup w)⁻¹ * (gfdDispMatrix x₀ xSup)ᵀ),
    Matrix.mul_assoc (gfdGramMatrix x₀ xSup w)⁻¹, ← Matrix.mul_assoc (gfdDispMatrix x₀ xSup)ᵀ,
    ← gfdGramMatrix_def, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Exact affine gradient reproduction for `gfdWeightedGradMatrix`. -/
theorem gfdWeightedGradMatrix_mulVec_affine
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (w : Fin m → ℝ) (hG : IsUnit (gfdGramMatrix x₀ xSup w))
    (c : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    gfdWeightedGradMatrix x₀ xSup w *ᵥ
      Fin.cases (c + ⟪x₀, g⟫_ℝ) (fun i ↦ c + ⟪xSup i, g⟫_ℝ) = g.ofLp :=
  gfdWeightedGradMatrix_mulVec_of_affine x₀ xSup w hG rfl (fun _ ↦ rfl)

/-- Exact affine gradient reproduction for `gfdGradMatrix`. -/
theorem gfdGradMatrix_mulVec_affine
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (hG : IsUnit (gfdUnweightedGram x₀ xSup))
    (c : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    gfdGradMatrix x₀ xSup *ᵥ
      Fin.cases (c + ⟪x₀, g⟫_ℝ) (fun i ↦ c + ⟪xSup i, g⟫_ℝ) = g.ofLp := by
  simpa using gfdWeightedGradMatrix_mulVec_affine x₀ xSup (fun _ ↦ 1) (by simpa using hG) c g

/-- Exact affine polynomial reproduction for `gfdWeightedTrialEval` when `G_w` is invertible. -/
theorem gfdWeightedTrialEval_affine
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (w : Fin m → ℝ) (hG : IsUnit (gfdGramMatrix x₀ xSup w))
    (c : ℝ) (g x : EuclideanSpace ℝ (Fin d)) :
    gfdWeightedTrialEval x₀ xSup w
      (Fin.cases (c + ⟪x₀, g⟫_ℝ) (fun i ↦ c + ⟪xSup i, g⟫_ℝ)) x = c + ⟪x, g⟫_ℝ := by
  rw [gfdWeightedTrialEval_def, gfdWeightedGradMatrix_mulVec_affine x₀ xSup w hG c g]
  change (c + ⟪x₀, g⟫_ℝ) + ⟪x - x₀, g⟫_ℝ = c + ⟪x, g⟫_ℝ
  rw [inner_sub_left]; ring

/-- Exact affine polynomial reproduction for `gfdTrialEval` when `G` is invertible. -/
theorem gfdTrialEval_affine
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (hG : IsUnit (gfdUnweightedGram x₀ xSup))
    (c : ℝ) (g x : EuclideanSpace ℝ (Fin d)) :
    gfdTrialEval x₀ xSup
      (Fin.cases (c + ⟪x₀, g⟫_ℝ) (fun i ↦ c + ⟪xSup i, g⟫_ℝ)) x = c + ⟪x, g⟫_ℝ := by
  simpa using gfdWeightedTrialEval_affine x₀ xSup (fun _ ↦ 1) (by simpa using hG) c g x

/-- Coordinate moment consistency `∑ j, N_j(x) * (y_j)_k = x_k` of `gfdShapeRow`. -/
theorem gfdShapeRow_dotProduct_coord
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (hG : IsUnit (gfdUnweightedGram x₀ xSup))
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    gfdShapeRow x₀ xSup x ⬝ᵥ Fin.cases (x₀ k) (fun i ↦ xSup i k) = x k := by
  let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  have hvec : (Fin.cases (x₀ k) (fun i ↦ xSup i k) : Fin (m + 1) → ℝ) =
      Fin.cases ((0 : ℝ) + ⟪x₀, ek⟫_ℝ) (fun i ↦ (0 : ℝ) + ⟪xSup i, ek⟫_ℝ) := by
    ext j; cases j using Fin.cases <;> simp [ek, EuclideanSpace.inner_single_right]
  rw [hvec, ← gfdTrialEval_eq_dotProduct_shapeRow, gfdTrialEval_affine x₀ xSup hG 0 ek x]
  simp [ek, EuclideanSpace.inner_single_right]

/-- Exact Fréchet differentiability of `gfdWeightedTrialEval x₀ xSup w uE` at every `x`, with
continuous linear derivative `v ↦ ⟪B_w uE, v⟫_ℝ` represented by `innerSL ℝ`. -/
theorem hasFDerivAt_gfdWeightedTrialEval
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (w : Fin m → ℝ) (uE : Fin (m + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gfdWeightedTrialEval x₀ xSup w uE)
      (innerSL ℝ (WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSup w *ᵥ uE))) x := by
  let q : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSup w *ᵥ uE)
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := (hasFDerivAt_id x).sub_const x₀
  have hinner := (innerSL ℝ q).hasFDerivAt.comp x hsub
  rw [ContinuousLinearMap.comp_id] at hinner
  have h0add : HasFDerivAt
      ((fun _ : EuclideanSpace ℝ (Fin d) ↦ uE 0) +
        ((innerSL ℝ q : EuclideanSpace ℝ (Fin d) → ℝ) ∘ fun y ↦ y - x₀))
      (innerSL ℝ q) x := by
    simpa only [zero_add] using (hasFDerivAt_const (uE 0) x).add hinner
  exact h0add.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    simp [gfdWeightedTrialEval_def, q, real_inner_comm])

/-- Exact Fréchet differentiability of `gfdTrialEval x₀ xSup uE` at every `x`, with derivative
`innerSL ℝ (WithLp.toLp 2 (gfdGradMatrix x₀ xSup *ᵥ uE))`. -/
theorem hasFDerivAt_gfdTrialEval
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (uE : Fin (m + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gfdTrialEval x₀ xSup uE)
      (innerSL ℝ (WithLp.toLp 2 (gfdGradMatrix x₀ xSup *ᵥ uE))) x := by
  have hfun : gfdTrialEval x₀ xSup uE = gfdWeightedTrialEval x₀ xSup (fun _ ↦ 1) uE :=
    funext fun y ↦ (gfdWeightedTrialEval_ones x₀ xSup uE y).symm
  rw [hfun, ← gfdWeightedGradMatrix_ones]
  exact hasFDerivAt_gfdWeightedTrialEval x₀ xSup (fun _ ↦ 1) uE x

/-- Fréchet derivative formula for `gfdWeightedTrialEval`. -/
theorem fderiv_gfdWeightedTrialEval
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (w : Fin m → ℝ) (uE : Fin (m + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (gfdWeightedTrialEval x₀ xSup w uE) x =
      innerSL ℝ (WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSup w *ᵥ uE)) :=
  (hasFDerivAt_gfdWeightedTrialEval x₀ xSup w uE x).fderiv

/-- Fréchet derivative formula `fderiv ℝ (gfdTrialEval x₀ xSup uE) x = innerSL ℝ (B uE)`. -/
theorem fderiv_gfdTrialEval
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (uE : Fin (m + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (gfdTrialEval x₀ xSup uE) x =
      innerSL ℝ (WithLp.toLp 2 (gfdGradMatrix x₀ xSup *ᵥ uE)) :=
  (hasFDerivAt_gfdTrialEval x₀ xSup uE x).fderiv

@[simp, grind =]
theorem fderiv_gfdTrialEval_apply
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (uE : Fin (m + 1) → ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (gfdTrialEval x₀ xSup uE) x v =
      ⟪WithLp.toLp 2 (gfdGradMatrix x₀ xSup *ᵥ uE), v⟫_ℝ := by
  rw [fderiv_gfdTrialEval]; rfl

/-- Weighted first-order GFD gradient error bound under Rayleigh coercivity
`α * ‖v‖ ^ 2 ≤ vᵀ G_w v` (`α > 0`) and quadratic Taylor remainder bounds. -/
theorem norm_gfdWeightedGrad_sub_le_of_taylor_remainder
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) {α M : ℝ} (hα : 0 < α)
    (hCoer : ∀ v : EuclideanSpace ℝ (Fin d),
      α * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (gfdGramMatrix x₀ xSup w *ᵥ v.ofLp))
    (uE : Fin (m + 1) → ℝ) (g : EuclideanSpace ℝ (Fin d))
    (hRem : ∀ i : Fin m,
      |uE i.succ - uE 0 - ⟪xSup i - x₀, g⟫_ℝ| ≤ (M / 2) * ‖xSup i - x₀‖ ^ 2) :
    ‖WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSup w *ᵥ uE) - g‖ ≤
      (M / (2 * α)) * ∑ i : Fin m, w i * ‖xSup i - x₀‖ ^ 3 := by
  let G := gfdGramMatrix x₀ xSup w
  have hInjG : Function.Injective G.mulVec := by
    intro u v huv
    have hsub : G *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    let z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (u - v)
    have hle : α * ‖z‖ ^ 2 ≤ 0 := by
      have hc := hCoer z
      change α * ‖z‖ ^ 2 ≤ (u - v) ⬝ᵥ (G *ᵥ (u - v)) at hc
      rwa [hsub, dotProduct_zero] at hc
    have hz0 : ‖z‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hα) (sq_nonneg _))
    exact sub_eq_zero.mp (congr_arg WithLp.ofLp (norm_eq_zero.mp hz0))
  have hdet : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hInjG)
  let ρ : Fin m → ℝ := fun i ↦ uE i.succ - uE 0 - ⟪xSup i - x₀, g⟫_ℝ
  have hDu : gfdDiffMatrix m *ᵥ uE = gfdDispMatrix x₀ xSup *ᵥ g.ofLp + ρ := by ext i; simp [ρ]
  let e : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (gfdWeightedGradMatrix x₀ xSup w *ᵥ uE) - g
  have he_ofLp : e.ofLp = (G⁻¹ * (gfdDispMatrix x₀ xSup)ᵀ * Matrix.diagonal w) *ᵥ ρ := by
    change gfdWeightedGradMatrix x₀ xSup w *ᵥ uE - g.ofLp = _
    rw [gfdWeightedGradMatrix_def, ← Matrix.mulVec_mulVec, hDu, Matrix.mulVec_add,
      Matrix.mulVec_mulVec,
      Matrix.mul_assoc (G⁻¹ * (gfdDispMatrix x₀ xSup)ᵀ) (Matrix.diagonal w),
      Matrix.mul_assoc G⁻¹, ← Matrix.mul_assoc (gfdDispMatrix x₀ xSup)ᵀ, ← gfdGramMatrix_def,
      show gfdGramMatrix x₀ xSup w = G from rfl,
      Matrix.nonsing_inv_mul G hdet, Matrix.one_mulVec, add_sub_cancel_left]
  have hGe : G *ᵥ e.ofLp = ((gfdDispMatrix x₀ xSup)ᵀ * Matrix.diagonal w) *ᵥ ρ := by
    rw [he_ofLp, Matrix.mulVec_mulVec]
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hdet, Matrix.one_mul]
  have hquad : α * ‖e‖ ^ 2 ≤ (‖e‖ * (M / 2)) * ∑ i : Fin m, w i * ‖xSup i - x₀‖ ^ 3 := by
    calc
      α * ‖e‖ ^ 2 ≤ e.ofLp ⬝ᵥ (G *ᵥ e.ofLp) := hCoer e
      _ = (gfdDispMatrix x₀ xSup *ᵥ e.ofLp) ⬝ᵥ (Matrix.diagonal w *ᵥ ρ) := by
        rw [hGe, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = ∑ i : Fin m, ⟪xSup i - x₀, e⟫_ℝ * (w i * ρ i) := by
        simp [dotProduct, Matrix.mulVec_diagonal]
      _ ≤ ∑ i : Fin m, (‖e‖ * (M / 2)) * (w i * ‖xSup i - x₀‖ ^ 3) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : ⟪xSup i - x₀, e⟫_ℝ * (w i * ρ i) ≤
            |⟪xSup i - x₀, e⟫_ℝ| * (w i * |ρ i|) := by
          calc
            ⟪xSup i - x₀, e⟫_ℝ * (w i * ρ i)
                ≤ |⟪xSup i - x₀, e⟫_ℝ * (w i * ρ i)| := le_abs_self _
            _ = |⟪xSup i - x₀, e⟫_ℝ| * (w i * |ρ i|) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hw i)]
        have h2 : |⟪xSup i - x₀, e⟫_ℝ| * (w i * |ρ i|) ≤
            (‖xSup i - x₀‖ * ‖e‖) * (w i * ((M / 2) * ‖xSup i - x₀‖ ^ 2)) :=
          mul_le_mul (abs_real_inner_le_norm _ _)
            (mul_le_mul_of_nonneg_left (hRem i) (hw i))
            (mul_nonneg (hw i) (abs_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        exact (h1.trans h2).trans_eq (by ring)
      _ = (‖e‖ * (M / 2)) * ∑ i : Fin m, w i * ‖xSup i - x₀‖ ^ 3 := by rw [Finset.mul_sum]
  by_cases he0 : ‖e‖ = 0
  · rw [he0]
    have hsum_nonneg : 0 ≤ ∑ i : Fin m, w i * ((M / 2) * ‖xSup i - x₀‖ ^ 3) := by
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) ?_
      have hri : 0 ≤ (M / 2) * ‖xSup i - x₀‖ ^ 2 := (abs_nonneg (ρ i)).trans (hRem i)
      exact (mul_nonneg hri (norm_nonneg _)).trans_eq (by ring)
    have hrhs : (M / (2 * α)) * ∑ i : Fin m, w i * ‖xSup i - x₀‖ ^ 3 =
        α⁻¹ * ∑ i : Fin m, w i * ((M / 2) * ‖xSup i - x₀‖ ^ 3) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hα.ne']
    rw [hrhs]; exact mul_nonneg (inv_nonneg.mpr hα.le) hsum_nonneg
  · have he_pos : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg e) (Ne.symm he0)
    have hdiv : α * ‖e‖ ≤ (M / 2) * ∑ i : Fin m, w i * ‖xSup i - x₀‖ ^ 3 := by
      apply le_of_mul_le_mul_left _ he_pos
      calc
        ‖e‖ * (α * ‖e‖) = α * ‖e‖ ^ 2 := by ring
        _ ≤ (‖e‖ * (M / 2)) * ∑ i : Fin m, w i * ‖xSup i - x₀‖ ^ 3 := hquad
        _ = ‖e‖ * ((M / 2) * ∑ i : Fin m, w i * ‖xSup i - x₀‖ ^ 3) := by ring
    exact (le_div_iff₀' hα |>.mpr hdiv).trans_eq (by field_simp [hα.ne'])

/-- Unweighted first-order GFD gradient error bound under Rayleigh coercivity
`α * ‖v‖ ^ 2 ≤ vᵀ G v` (`α > 0`) and quadratic Taylor remainder bounds. -/
theorem norm_gfdGrad_sub_le_of_taylor_remainder
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    {α M : ℝ} (hα : 0 < α)
    (hCoer : ∀ v : EuclideanSpace ℝ (Fin d),
      α * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (gfdUnweightedGram x₀ xSup *ᵥ v.ofLp))
    (uE : Fin (m + 1) → ℝ) (g : EuclideanSpace ℝ (Fin d))
    (hRem : ∀ i : Fin m,
      |uE i.succ - uE 0 - ⟪xSup i - x₀, g⟫_ℝ| ≤ (M / 2) * ‖xSup i - x₀‖ ^ 2) :
    ‖WithLp.toLp 2 (gfdGradMatrix x₀ xSup *ᵥ uE) - g‖ ≤
      (M / (2 * α)) * ∑ i : Fin m, ‖xSup i - x₀‖ ^ 3 := by
  simpa using norm_gfdWeightedGrad_sub_le_of_taylor_remainder x₀ xSup
    (w := fun _ ↦ 1) (fun _ ↦ zero_le_one) hα (by simpa using hCoer) uE g hRem

/-- Explicit `O(h)` mesh-size bound `‖B uE - g‖ ≤ (M * m / (2 * γ)) * h` on a shape-regular stencil
of radius `h > 0` satisfying `γ * h ^ 2 * ‖v‖ ^ 2 ≤ vᵀ G v` (`γ > 0`). -/
theorem norm_gfdGrad_sub_le_mul_radius
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    {γ h M : ℝ} (hγ : 0 < γ) (hh : 0 < h) (hM : 0 ≤ M)
    (hRad : ∀ i : Fin m, ‖xSup i - x₀‖ ≤ h)
    (hCoer : ∀ v : EuclideanSpace ℝ (Fin d),
      γ * h ^ 2 * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (gfdUnweightedGram x₀ xSup *ᵥ v.ofLp))
    (uE : Fin (m + 1) → ℝ) (g : EuclideanSpace ℝ (Fin d))
    (hRem : ∀ i : Fin m,
      |uE i.succ - uE 0 - ⟪xSup i - x₀, g⟫_ℝ| ≤ (M / 2) * ‖xSup i - x₀‖ ^ 2) :
    ‖WithLp.toLp 2 (gfdGradMatrix x₀ xSup *ᵥ uE) - g‖ ≤ (M * m / (2 * γ)) * h := by
  have hα : 0 < γ * h ^ 2 := mul_pos hγ (sq_pos_of_pos hh)
  have hbase := norm_gfdGrad_sub_le_of_taylor_remainder x₀ xSup hα hCoer uE g hRem
  have hsum : ∑ i : Fin m, ‖xSup i - x₀‖ ^ 3 ≤ (m : ℝ) * h ^ 3 := by
    calc
      ∑ i : Fin m, ‖xSup i - x₀‖ ^ 3 ≤ ∑ _ : Fin m, h ^ 3 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hRad i) 3
      _ = (m : ℝ) * h ^ 3 := by simp
  calc
    ‖WithLp.toLp 2 (gfdGradMatrix x₀ xSup *ᵥ uE) - g‖
        ≤ (M / (2 * (γ * h ^ 2))) * ∑ i : Fin m, ‖xSup i - x₀‖ ^ 3 := hbase
    _ ≤ (M / (2 * (γ * h ^ 2))) * ((m : ℝ) * h ^ 3) :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg hM (by positivity))
    _ = (M * m / (2 * γ)) * h := by field_simp [hγ.ne', hh.ne']

end ShapeAndConsistency

/-! ### 4. Cellwise Constant-Gradient Point Stiffness Matrices -/

section PointStiffness

variable {d m : ℕ}

/-- Cellwise tensor point stiffness matrix
`(K_P)_{a,b} = ∫ x in E₀, (Bᵀ * K x * B) a b ∂μ`. -/
noncomputable def gfdPointStiffnessTensor (B : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (E₀ : Set (EuclideanSpace ℝ (Fin d)))
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun a b ↦ ∫ x in E₀, (Bᵀ * K x * B) a b ∂μ

/-- Definitional characterization of `NumericalAnalysis.gfdPointStiffnessTensor`. -/
theorem gfdPointStiffnessTensor_def (B : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (E₀ : Set (EuclideanSpace ℝ (Fin d)))
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) :
    gfdPointStiffnessTensor B K E₀ μ =
      Matrix.of fun a b ↦ ∫ x in E₀, (Bᵀ * K x * B) a b ∂μ := rfl

@[simp, grind =]
theorem gfdPointStiffnessTensor_apply (B : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (E₀ : Set (EuclideanSpace ℝ (Fin d)))
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) (a b : Fin (m + 1)) :
    gfdPointStiffnessTensor B K E₀ μ a b = ∫ x in E₀, (Bᵀ * K x * B) a b ∂μ := rfl

/-- Scalar isotropic cellwise point stiffness matrix `K_P = (β * area) • (Bᵀ * B)`. -/
def gfdPointStiffnessScalar (B : Matrix (Fin d) (Fin (m + 1)) ℝ) (β area : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (β * area) • (Bᵀ * B)

/-- Definitional characterization of `NumericalAnalysis.gfdPointStiffnessScalar`. -/
theorem gfdPointStiffnessScalar_def (B : Matrix (Fin d) (Fin (m + 1)) ℝ) (β area : ℝ) :
    gfdPointStiffnessScalar B β area = (β * area) • (Bᵀ * B) := rfl

@[simp, grind =]
theorem gfdPointStiffnessScalar_apply (B : Matrix (Fin d) (Fin (m + 1)) ℝ) (β area : ℝ)
    (a b : Fin (m + 1)) :
    gfdPointStiffnessScalar B β area a b = (β * area) * (Bᵀ * B) a b := rfl

/-- Broken weak bilinear form identity
`u ⬝ᵥ (K_P *ᵥ v) = ∫ x in E₀, (B *ᵥ u) ⬝ᵥ (K x *ᵥ (B *ᵥ v)) ∂μ` under entrywise integrability. -/
theorem dotProduct_gfdPointStiffnessTensor_mulVec (B : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (E₀ : Set (EuclideanSpace ℝ (Fin d)))
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (hInt : ∀ a b, MeasureTheory.IntegrableOn (fun x ↦ (Bᵀ * K x * B) a b) E₀ μ)
    (u v : Fin (m + 1) → ℝ) :
    u ⬝ᵥ (gfdPointStiffnessTensor B K E₀ μ *ᵥ v) =
      ∫ x in E₀, (B *ᵥ u) ⬝ᵥ (K x *ᵥ (B *ᵥ v)) ∂μ := by
  have hquad : ∀ x, (B *ᵥ u) ⬝ᵥ (K x *ᵥ (B *ᵥ v)) =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), u a * (Bᵀ * K x * B) a b * v b := by
    intro x
    calc
      (B *ᵥ u) ⬝ᵥ (K x *ᵥ (B *ᵥ v)) = (K x *ᵥ (B *ᵥ v)) ⬝ᵥ (B *ᵥ u) := dotProduct_comm _ _
      _ = ((K x *ᵥ (B *ᵥ v)) ᵥ* B) ⬝ᵥ u := Matrix.dotProduct_mulVec _ _ _
      _ = (Bᵀ *ᵥ (K x *ᵥ (B *ᵥ v))) ⬝ᵥ u := by rw [← Matrix.mulVec_transpose]
      _ = u ⬝ᵥ ((Bᵀ * K x * B) *ᵥ v) := by
        rw [dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ∑ a, ∑ b, u a * (Bᵀ * K x * B) a b * v b := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  simp_rw [hquad]
  rw [MeasureTheory.integral_finsetSum _ fun a _ ↦
    MeasureTheory.integrable_finsetSum _ fun b _ ↦ ((hInt a b).const_mul (u a)).mul_const (v b)]
  rw [dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun b _ ↦ ((hInt a b).const_mul (u a)).mul_const (v b)]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, gfdPointStiffnessTensor_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]; ring

/-- Symmetry of `gfdPointStiffnessTensor` when `E₀` is measurable and `K x` is symmetric on `E₀`. -/
theorem isSymm_gfdPointStiffnessTensor (B : Matrix (Fin d) (Fin (m + 1)) ℝ)
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {E₀ : Set (EuclideanSpace ℝ (Fin d))} (hE₀ : MeasurableSet E₀)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (hSymm : ∀ x ∈ E₀, (K x).IsSymm) :
    (gfdPointStiffnessTensor B K E₀ μ).IsSymm := by
  refine Matrix.IsSymm.ext fun a b ↦ ?_
  simp only [gfdPointStiffnessTensor_apply]
  refine MeasureTheory.setIntegral_congr_fun hE₀ fun x hx ↦ ?_
  have hBT : (Bᵀ * K x * B).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, (hSymm x hx).eq,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  exact hBT.apply a b

/-- Positive semidefiniteness of `gfdPointStiffnessTensor` when `E₀` is measurable, `K x` is
positive semidefinite on `E₀`, and the integrand entries are integrable on `E₀`. -/
theorem posSemidef_gfdPointStiffnessTensor (B : Matrix (Fin d) (Fin (m + 1)) ℝ)
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {E₀ : Set (EuclideanSpace ℝ (Fin d))} (hE₀ : MeasurableSet E₀)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (hPSD : ∀ x ∈ E₀, (K x).PosSemidef)
    (hInt : ∀ a b, MeasureTheory.IntegrableOn (fun x ↦ (Bᵀ * K x * B) a b) E₀ μ) :
    (gfdPointStiffnessTensor B K E₀ μ).PosSemidef := by
  have hSymm := isSymm_gfdPointStiffnessTensor B hE₀ μ fun x hx ↦ (hPSD x hx).isHermitian.isSymm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun v ↦ ?_
  rw [star_trivial, dotProduct_gfdPointStiffnessTensor_mulVec B K E₀ μ hInt v v]
  exact MeasureTheory.setIntegral_nonneg hE₀ fun x hx ↦ by
    simpa using (hPSD x hx).dotProduct_mulVec_nonneg (B *ᵥ v)

/-- Under finite cell measure `μ E₀ ≠ ⊤`, every entry of a constant-tensor point stiffness
integrand is Bochner integrable on `E₀` and `K_P = μ.real E₀ • (Bᵀ * K₀ * B)`. -/
theorem gfdPointStiffnessTensor_const_integrable_and_eq
    (B : Matrix (Fin d) (Fin (m + 1)) ℝ) (K₀ : Matrix (Fin d) (Fin d) ℝ)
    {E₀ : Set (EuclideanSpace ℝ (Fin d))}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    (hE₀ : μ E₀ ≠ ⊤) :
    (∀ a b, MeasureTheory.IntegrableOn (fun _ ↦ (Bᵀ * K₀ * B) a b) E₀ μ) ∧
      gfdPointStiffnessTensor B (fun _ ↦ K₀) E₀ μ = μ.real E₀ • (Bᵀ * K₀ * B) := by
  refine ⟨fun a b ↦ MeasureTheory.integrableOn_const hE₀ eNorm_ne_top, ?_⟩
  ext a b; simp [gfdPointStiffnessTensor_apply]

/-- Constant-tensor factorization of `gfdPointStiffnessTensor`. -/
theorem gfdPointStiffnessTensor_const
    (B : Matrix (Fin d) (Fin (m + 1)) ℝ) (K₀ : Matrix (Fin d) (Fin d) ℝ)
    (E₀ : Set (EuclideanSpace ℝ (Fin d)))
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) :
    gfdPointStiffnessTensor B (fun _ ↦ K₀) E₀ μ = μ.real E₀ • (Bᵀ * K₀ * B) := by
  ext a b; simp [gfdPointStiffnessTensor_apply]

/-- Scalar isotropic reduction of `gfdPointStiffnessTensor` to `gfdPointStiffnessScalar`. -/
theorem gfdPointStiffnessTensor_scalar (B : Matrix (Fin d) (Fin (m + 1)) ℝ) (β : ℝ)
    (E₀ : Set (EuclideanSpace ℝ (Fin d)))
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) :
    gfdPointStiffnessTensor B (fun _ ↦ β • (1 : Matrix (Fin d) (Fin d) ℝ)) E₀ μ =
      gfdPointStiffnessScalar B β (μ.real E₀) := by
  rw [gfdPointStiffnessTensor_const, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    smul_smul, mul_comm (μ.real E₀) β, gfdPointStiffnessScalar_def]

/-- Symmetry of the scalar point stiffness matrix `gfdPointStiffnessScalar B β area`. -/
theorem isSymm_gfdPointStiffnessScalar (B : Matrix (Fin d) (Fin (m + 1)) ℝ) (β area : ℝ) :
    (gfdPointStiffnessScalar B β area).IsSymm := by
  rw [gfdPointStiffnessScalar_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Positive semidefiniteness of `gfdPointStiffnessScalar B β area` for `β ≥ 0` and `area ≥ 0`. -/
theorem posSemidef_gfdPointStiffnessScalar
    (B : Matrix (Fin d) (Fin (m + 1)) ℝ) {β area : ℝ} (hβ : 0 ≤ β) (harea : 0 ≤ area) :
    (gfdPointStiffnessScalar B β area).PosSemidef := by
  rw [gfdPointStiffnessScalar_def]
  have hBB : (Bᵀ * B).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self B
  exact hBB.smul (mul_nonneg hβ harea)

/-- Bilinear evaluation identity for `gfdPointStiffnessScalar`. -/
theorem dotProduct_mulVec_gfdPointStiffnessScalar
    (B : Matrix (Fin d) (Fin (m + 1)) ℝ) (β area : ℝ) (u v : Fin (m + 1) → ℝ) :
    u ⬝ᵥ (gfdPointStiffnessScalar B β area *ᵥ v) = (β * area) * ((B *ᵥ u) ⬝ᵥ (B *ᵥ v)) := by
  rw [gfdPointStiffnessScalar_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Quadratic energy identity `v ⬝ᵥ (K_P *ᵥ v) = β * area * ‖B v‖ ^ 2`. -/
theorem dotProduct_gfdPointStiffnessScalar_mulVec
    (B : Matrix (Fin d) (Fin (m + 1)) ℝ) (β area : ℝ) (v : Fin (m + 1) → ℝ) :
    v ⬝ᵥ (gfdPointStiffnessScalar B β area *ᵥ v) =
      β * area * ‖WithLp.toLp 2 (B *ᵥ v)‖ ^ 2 := by
  rw [dotProduct_mulVec_gfdPointStiffnessScalar, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- Constant-vector nullspace of `gfdPointStiffnessScalar`: if `B *ᵥ (fun _ ↦ c) = 0`, then
`gfdPointStiffnessScalar B β area *ᵥ (fun _ ↦ c) = 0`. -/
theorem gfdPointStiffnessScalar_mulVec_const
    {B : Matrix (Fin d) (Fin (m + 1)) ℝ} {c : ℝ}
    (hB : B *ᵥ (fun _ ↦ c) = 0) (β area : ℝ) :
    gfdPointStiffnessScalar B β area *ᵥ (fun _ ↦ c) = 0 := by
  rw [gfdPointStiffnessScalar_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hB,
    Matrix.mulVec_zero, smul_zero]

@[simp]
theorem gfdPointStiffnessScalar_gfdGradMatrix_mulVec_const
    (x₀ : EuclideanSpace ℝ (Fin d)) (xSup : Fin m → EuclideanSpace ℝ (Fin d))
    (β area c : ℝ) :
    gfdPointStiffnessScalar (gfdGradMatrix x₀ xSup) β area *ᵥ (fun _ ↦ c) = 0 :=
  gfdPointStiffnessScalar_mulVec_const (gfdGradMatrix_mulVec_const x₀ xSup c) β area

end PointStiffness

/-! ### 5. Concrete Irregular Stencil Witnesses and Collinear Degeneracy Counterexample -/

section Witnesses

/-- Central node `x₀ = (0)` of the nonuniform 1D witness stencil. -/
def gfdWitness1DCenter : EuclideanSpace ℝ (Fin 1) := !₂[0]

/-- Support nodes `x₁ = (-1), x₂ = (2)` of the nonuniform 1D witness stencil. -/
def gfdWitness1DSup : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[-1], !₂[2]]

/-- Definitional characterization of `NumericalAnalysis.gfdWitness1DCenter`. -/
theorem gfdWitness1DCenter_def : gfdWitness1DCenter = !₂[0] := rfl

/-- Definitional characterization of `NumericalAnalysis.gfdWitness1DSup`. -/
theorem gfdWitness1DSup_def : gfdWitness1DSup = ![!₂[-1], !₂[2]] := rfl

private theorem gfdUnweightedGram_witness1D_eq :
    gfdUnweightedGram gfdWitness1DCenter gfdWitness1DSup = Matrix.of fun _ _ ↦ 5 := by
  ext i j; fin_cases i; fin_cases j
  simp [gfdUnweightedGram_def, gfdWitness1DCenter_def, gfdWitness1DSup_def,
    Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- Positive definiteness of `gfdUnweightedGram` on the nonuniform 1D stencil `(0; -1, 2)`. -/
theorem posDef_gfdUnweightedGram_witness1D :
    (gfdUnweightedGram gfdWitness1DCenter gfdWitness1DSup).PosDef := by
  rw [gfdUnweightedGram_witness1D_eq]
  have hdiag : (Matrix.of fun _ _ : Fin 1 ↦ (5 : ℝ)) = Matrix.diagonal (fun _ ↦ 5) := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [hdiag]; exact Matrix.PosDef.diagonal fun _ ↦ by norm_num

/-- Closed-form GFD gradient matrix `B = [-1/5, -1/5, 2/5]` on the nonuniform 1D stencil. -/
theorem gfdGradMatrix_witness1D :
    gfdGradMatrix gfdWitness1DCenter gfdWitness1DSup =
      Matrix.of fun _ ↦ ![-1 / 5, -1 / 5, 2 / 5] := by
  have hinv : (gfdUnweightedGram gfdWitness1DCenter gfdWitness1DSup)⁻¹ =
      Matrix.of fun _ _ ↦ (1 / 5 : ℝ) := by
    rw [gfdUnweightedGram_witness1D_eq]; ext i j; fin_cases i; fin_cases j; simp
  rw [gfdGradMatrix_def, hinv]
  ext i j; fin_cases i; fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two, gfdDiffMatrix_apply,
        gfdWitness1DCenter_def, gfdWitness1DSup_def]; norm_num

/-- Central node `x₀ = (0, 0)` of the irregular non-orthogonal 2D witness stencil. -/
def gfdWitness2DCenter : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]

/-- Irregular non-orthogonal 2D support cloud `x₁ = (1, 0), x₂ = (1, 1), x₃ = (0, 2)`. -/
def gfdWitness2DSup : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[1, 1], !₂[0, 2]]

/-- Definitional characterization of `NumericalAnalysis.gfdWitness2DCenter`. -/
theorem gfdWitness2DCenter_def : gfdWitness2DCenter = !₂[0, 0] := rfl

/-- Definitional characterization of `NumericalAnalysis.gfdWitness2DSup`. -/
theorem gfdWitness2DSup_def : gfdWitness2DSup = ![!₂[1, 0], !₂[1, 1], !₂[0, 2]] := rfl

private theorem gfdUnweightedGram_witness2D_eq :
    gfdUnweightedGram gfdWitness2DCenter gfdWitness2DSup = Matrix.of ![![2, 1], ![1, 5]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [gfdUnweightedGram_def, gfdWitness2DCenter_def, gfdWitness2DSup_def,
      Matrix.mul_apply, Fin.sum_univ_three]

/-- Non-orthogonality of the 2D irregular stencil: the off-diagonal Gram entry `G_{0,1} = 1 ≠ 0`. -/
theorem gfdUnweightedGram_witness2D_offDiag_ne_zero :
    gfdUnweightedGram gfdWitness2DCenter gfdWitness2DSup 0 1 ≠ 0 := by
  rw [gfdUnweightedGram_witness2D_eq]; norm_num

/-- Determinant `det G = 9` of the 2D irregular non-orthogonal Gram matrix. -/
theorem det_gfdUnweightedGram_witness2D :
    (gfdUnweightedGram gfdWitness2DCenter gfdWitness2DSup).det = 9 := by
  rw [gfdUnweightedGram_witness2D_eq, Matrix.det_fin_two]; norm_num

/-- Positive definiteness of `gfdUnweightedGram` on the irregular non-orthogonal 2D stencil
`(0, 0; (1, 0), (1, 1), (0, 2))`. -/
theorem posDef_gfdUnweightedGram_witness2D :
    (gfdUnweightedGram gfdWitness2DCenter gfdWitness2DSup).PosDef := by
  rw [posDef_gfdUnweightedGram_iff_injective]
  intro u v huv
  have h0 : u 0 = v 0 := by
    simpa [gfdWitness2DCenter_def, gfdWitness2DSup_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] using congr_fun huv 0
  have h1 : u 0 + u 1 = v 0 + v 1 := by
    simpa [gfdWitness2DCenter_def, gfdWitness2DSup_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] using congr_fun huv 1
  ext k
  rcases k with ⟨_ | _ | k, hk⟩
  · exact h0
  · change u 1 = v 1; linarith
  · omega

/-- Closed-form `2 × 4` GFD gradient matrix on the irregular non-orthogonal 2D stencil:
`B = (1/9) * [[-7, 5, 4, -2], [-4, -1, 1, 4]]`. -/
theorem gfdGradMatrix_witness2D :
    gfdGradMatrix gfdWitness2DCenter gfdWitness2DSup =
      Matrix.of ![![-7 / 9, 5 / 9, 4 / 9, -2 / 9], ![-4 / 9, -1 / 9, 1 / 9, 4 / 9]] := by
  have hinv : (gfdUnweightedGram gfdWitness2DCenter gfdWitness2DSup)⁻¹ =
      Matrix.of ![![5 / 9, -1 / 9], ![-1 / 9, 2 / 9]] := by
    rw [gfdUnweightedGram_witness2D_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two]
  rw [gfdGradMatrix_def, hinv]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
      gfdDiffMatrix_apply, gfdWitness2DCenter_def, gfdWitness2DSup_def]

/-- Central node `x₀ = (0, 0)` of the collinear 2D counterexample stencil. -/
def gfdCollinear2DCenter : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]

/-- Collinear 2D support nodes `x₁ = (1, 0), x₂ = (2, 0)`. -/
def gfdCollinear2DSup : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[2, 0]]

/-- Definitional characterization of `NumericalAnalysis.gfdCollinear2DCenter`. -/
theorem gfdCollinear2DCenter_def : gfdCollinear2DCenter = !₂[0, 0] := rfl

/-- Definitional characterization of `NumericalAnalysis.gfdCollinear2DSup`. -/
theorem gfdCollinear2DSup_def : gfdCollinear2DSup = ![!₂[1, 0], !₂[2, 0]] := rfl

/-- On the collinear 2D stencil `(0, 0; (1, 0), (2, 0))`, `det(Aᵀ A) = 0`. -/
theorem det_gfdUnweightedGram_collinear2D :
    (gfdUnweightedGram gfdCollinear2DCenter gfdCollinear2DSup).det = 0 := by
  have hG : gfdUnweightedGram gfdCollinear2DCenter gfdCollinear2DSup =
      Matrix.of ![![5, 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [gfdUnweightedGram_def, gfdCollinear2DCenter_def, gfdCollinear2DSup_def,
        Matrix.mul_apply, Fin.sum_univ_two]
  rw [hG, Matrix.det_fin_two]; norm_num

/-- On the collinear 2D stencil, `Aᵀ A` fails to be positive definite. -/
theorem not_posDef_gfdUnweightedGram_collinear2D :
    ¬ (gfdUnweightedGram gfdCollinear2DCenter gfdCollinear2DSup).PosDef := by
  intro hPD
  have hdet := hPD.det_pos
  rw [det_gfdUnweightedGram_collinear2D] at hdet
  exact lt_irrefl 0 hdet

/-- Non-uniqueness of least-squares minimizers on the collinear 2D stencil: both `g = (0, 0)` and
`g = (0, 1) ≠ 0` achieve `gfdObjective = 0` for `uE = 0`. -/
theorem gfdObjective_collinear2D_nonunique :
    !₂[(0 : ℝ), 1] ≠ (0 : EuclideanSpace ℝ (Fin 2)) ∧
      gfdObjective gfdCollinear2DCenter gfdCollinear2DSup 0 0 = 0 ∧
      gfdObjective gfdCollinear2DCenter gfdCollinear2DSup 0 !₂[0, 1] = 0 := by
  refine ⟨fun h ↦ by have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h; simp at h1,
    by simp [gfdObjective_eq_sum], ?_⟩
  simp [gfdObjective_eq_sum, gfdCollinear2DCenter_def, gfdCollinear2DSup_def, Fin.sum_univ_two,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

private theorem collinear2D_orth_sample_eq_zero :
    let e₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    (Fin.cases ((0 : ℝ) + ⟪gfdCollinear2DCenter, e₂⟫_ℝ)
      (fun i ↦ (0 : ℝ) + ⟪gfdCollinear2DSup i, e₂⟫_ℝ) : Fin 3 → ℝ) = 0 := by
  intro e₂
  ext j
  cases j using Fin.cases with
  | zero =>
    simp [e₂, gfdCollinear2DCenter_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  | succ i =>
    rw [Fin.cases_succ]
    fin_cases i <;>
      simp [e₂, gfdCollinear2DSup_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]

/-- Sharpness counterexample for affine gradient recovery: on the collinear 2D stencil
`(0, 0; (1, 0), (2, 0))`, sampling `y ↦ ⟪y, (0, 1)⟫_ℝ` fails to recover `(0, 1)`. -/
theorem gfdGradMatrix_collinear2D_not_recover_orth :
    let e₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    gfdGradMatrix gfdCollinear2DCenter gfdCollinear2DSup *ᵥ
      Fin.cases ((0 : ℝ) + ⟪gfdCollinear2DCenter, e₂⟫_ℝ)
        (fun i ↦ (0 : ℝ) + ⟪gfdCollinear2DSup i, e₂⟫_ℝ) ≠ e₂.ofLp := by
  intro e₂ hrec
  rw [collinear2D_orth_sample_eq_zero, Matrix.mulVec_zero] at hrec
  have h1 := congr_fun hrec 1
  simp [e₂] at h1

/-- Convention-independent impossibility on the collinear 2D stencil: no linear operator
`L : Matrix (Fin 2) (Fin 3) ℝ` can recover `(0, 1)` from the nodal values of `y ↦ ⟪y, (0, 1)⟫_ℝ`. -/
theorem not_exists_linear_recover_collinear2D :
    let e₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    ¬ ∃ L : Matrix (Fin 2) (Fin 3) ℝ,
      L *ᵥ Fin.cases ((0 : ℝ) + ⟪gfdCollinear2DCenter, e₂⟫_ℝ)
        (fun i ↦ (0 : ℝ) + ⟪gfdCollinear2DSup i, e₂⟫_ℝ) = e₂.ofLp := by
  intro e₂ ⟨L, hL⟩
  rw [collinear2D_orth_sample_eq_zero, Matrix.mulVec_zero] at hL
  have h1 := congr_fun hL 1
  simp [e₂] at h1

end Witnesses

end NumericalAnalysis
