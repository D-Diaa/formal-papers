module

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Statistics.Sequential.Ville
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Matrix-Weighted Norms and Self-Normalized Vector Martingale Bounds

Formalizes matrix-weighted Euclidean norms, Loewner antitonicity of matrix inversion, the
multivariate Gaussian Laplace mixture identity, and the time-uniform self-normalized bound for
vector-valued martingales (Abbasi-Yadkori, Pál, and Szepesvári 2011, Theorem 1 and Lemmas 8–9;
Lattimore and Szepesvári 2020, Theorem 20.4) over `EuclideanSpace ℝ ι` for `[Fintype ι]` and
`[DecidableEq ι]`, under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.matrixNorm` and `ProbabilityTheory.inv_le_inv_of_posDef_le`: matrix-weighted
  norm `‖x‖_V = √(xᵀ V x)` extending `ProbabilityTheory.matrixQuadForm`, dual Cauchy–Schwarz,
  Loewner monotonicity and inverse antitonicity, and coercive operator lower bound.
* `ProbabilityTheory.vectorSelfNormMixture`,
  `ProbabilityTheory.integral_exp_multivariateGaussian_eq_vectorSelfNormMixture`, and
  `ProbabilityTheory.integral_exp_scaled_multivariateGaussian_eq`.
* `ProbabilityTheory.vectorMartingaleSum`, `ProbabilityTheory.vectorGramSum`,
  `ProbabilityTheory.vectorExpProcess`,
  `ProbabilityTheory.supermartingale_vectorExpProcess_of_hasCondSubgaussianMGF`, and
  `ProbabilityTheory.supermartingale_vectorExpProcess_of_indep_hasSubgaussianMGF`.
* `ProbabilityTheory.measureReal_exists_matrixNorm_inv_gt_le_of_supermartingale`,
  `ProbabilityTheory.measureReal_exists_matrixNorm_inv_gt_le_of_hasCondSubgaussianMGF`,
  `ProbabilityTheory.measureReal_exists_matrixNorm_inv_gt_le_of_indep_hasSubgaussianMGF` (with
  `ENNReal`, `1 - δ`, and ridge-regularized `λ • I + V̄_t` forms), plus `Fin 2` witnesses.
-/

public section

open Filter Finset Function Matrix MeasureTheory Real TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Matrix-Weighted Quadratic Forms, Norms, and Loewner Inverse Antitonicity -/

section MatrixNormAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Dot-product formula for the canonical matrix quadratic form `matrixQuadForm`. -/
theorem matrixQuadForm_eq_dotProduct_mulVec (V : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    matrixQuadForm V x = x.ofLp ⬝ᵥ (V *ᵥ x.ofLp) := by
  rw [matrixQuadForm_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    toLpLin_apply, dotProduct_comm]

/-- Scaling the matrix scales `matrixQuadForm` linearly. -/
@[simp, grind =] theorem matrixQuadForm_smul_matrix (c : ℝ) (V : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : matrixQuadForm (c • V) x = c * matrixQuadForm V x := by
  rw [matrixQuadForm_eq_dotProduct_mulVec, matrixQuadForm_eq_dotProduct_mulVec,
    smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Additivity of `matrixQuadForm` in the matrix argument. -/
theorem matrixQuadForm_add_matrix (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    matrixQuadForm (A + B) x = matrixQuadForm A x + matrixQuadForm B x := by
  simp [matrixQuadForm_eq_dotProduct_mulVec, add_mulVec, dotProduct_add]

/-- Subtraction of matrices in `matrixQuadForm`. -/
theorem matrixQuadForm_sub_matrix (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    matrixQuadForm (A - B) x = matrixQuadForm A x - matrixQuadForm B x := by
  simp [matrixQuadForm_eq_dotProduct_mulVec, sub_mulVec, dotProduct_sub]

/-- Finite additivity of `matrixQuadForm` over a sum of matrices. -/
theorem matrixQuadForm_sum_matrix {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    matrixQuadForm (∑ i ∈ s, f i) x = ∑ i ∈ s, matrixQuadForm (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, matrixQuadForm_add_matrix, ih, sum_insert ha]

/-- The quadratic form of a rank-one outer product `b bᵀ` at `x` equals `⟪b, x⟫_ℝ²`. -/
@[simp, grind =] theorem matrixQuadForm_vecMulVec (b x : EuclideanSpace ℝ ι) :
    matrixQuadForm (vecMulVec b.ofLp b.ofLp) x = ⟪b, x⟫_ℝ ^ 2 := by
  rw [matrixQuadForm_eq_dotProduct_mulVec, vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm b.ofLp, sq]

/-- Nonnegativity of `matrixQuadForm V x` for positive-semidefinite `V`. -/
theorem matrixQuadForm_nonneg {V : Matrix ι ι ℝ} (hV : V.PosSemidef) (x : EuclideanSpace ℝ ι) :
    0 ≤ matrixQuadForm V x := matrixQuadForm_nonneg_of_posSemidef hV x

/-- Strict positivity of `matrixQuadForm V x` for positive-definite `V` and `x ≠ 0`. -/
theorem matrixQuadForm_pos {V : Matrix ι ι ℝ} (hV : V.PosDef) {x : EuclideanSpace ℝ ι}
    (hx : x ≠ 0) : 0 < matrixQuadForm V x := by
  rw [matrixQuadForm_eq_dotProduct_mulVec]
  exact hV.dotProduct_mulVec_pos (fun h ↦ hx (WithLp.ofLp_injective 2 h))

/-- Loewner monotonicity of `matrixQuadForm`: `A ≤ B` implies `xᵀ A x ≤ xᵀ B x`. -/
theorem matrixQuadForm_mono_of_le {A B : Matrix ι ι ℝ} (hAB : A ≤ B) (x : EuclideanSpace ℝ ι) :
    matrixQuadForm A x ≤ matrixQuadForm B x := by
  have hsub := matrixQuadForm_nonneg (Matrix.le_iff.mp hAB) x
  linarith [matrixQuadForm_sub_matrix B A x]

/-- For positive-semidefinite `V`, `matrixQuadForm V x = ‖(CFC.sqrt V) x‖²`. -/
theorem matrixQuadForm_eq_norm_sqrt_toEuclideanLin_sq {V : Matrix ι ι ℝ} (hV : V.PosSemidef)
    (x : EuclideanSpace ℝ ι) : matrixQuadForm V x = ‖(CFC.sqrt V).toEuclideanLin x‖ ^ 2 := by
  have hsqrtH := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian
  have hfac : (CFC.sqrt V)ᴴ * (1 : Matrix ι ι ℝ) * CFC.sqrt V = V := by
    rw [Matrix.mul_one, hsqrtH.eq, CFC.sqrt_mul_sqrt_self V hV.nonneg]
  have hinner := inner_toEuclideanLin_toEuclideanLin (CFC.sqrt V) (1 : Matrix ι ι ℝ) x
  rw [hfac, toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq] at hinner
  rw [matrixQuadForm_def, ← hinner]

/-- The matrix-weighted norm `‖x‖_V = √(xᵀ V x)` on `EuclideanSpace ℝ ι`. -/
noncomputable def matrixNorm (V : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  sqrt (matrixQuadForm V x)

/-- Definitional unfolding of `matrixNorm`. -/
theorem matrixNorm_def (V : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    matrixNorm V x = sqrt (matrixQuadForm V x) := by rfl

/-- The matrix-weighted norm of the zero vector vanishes. -/
@[simp, grind =] theorem matrixNorm_zero (V : Matrix ι ι ℝ) : matrixNorm V 0 = 0 := by
  simp [matrixNorm]

/-- The matrix-weighted norm with respect to the zero matrix vanishes. -/
@[simp, grind =] theorem zero_matrixNorm (x : EuclideanSpace ℝ ι) : matrixNorm 0 x = 0 := by
  simp [matrixNorm]

/-- The matrix-weighted norm is always nonnegative. -/
theorem matrixNorm_nonneg (V : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : 0 ≤ matrixNorm V x :=
  sqrt_nonneg _

/-- For positive-semidefinite `V`, `‖x‖_V² = xᵀ V x`. -/
theorem sq_matrixNorm {V : Matrix ι ι ℝ} (hV : V.PosSemidef) (x : EuclideanSpace ℝ ι) :
    matrixNorm V x ^ 2 = matrixQuadForm V x := sq_sqrt (matrixQuadForm_nonneg hV x)

/-- For positive-semidefinite `V`, `‖x‖_V = ‖(CFC.sqrt V) x‖₂`. -/
theorem matrixNorm_eq_norm_sqrt_toEuclideanLin {V : Matrix ι ι ℝ} (hV : V.PosSemidef)
    (x : EuclideanSpace ℝ ι) : matrixNorm V x = ‖(CFC.sqrt V).toEuclideanLin x‖ := by
  rw [matrixNorm, matrixQuadForm_eq_norm_sqrt_toEuclideanLin_sq hV, sqrt_sq (norm_nonneg _)]

/-- Absolute homogeneity of `matrixNorm`: `‖c • x‖_V = |c| * ‖x‖_V`. -/
theorem matrixNorm_smul (V : Matrix ι ι ℝ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    matrixNorm V (c • x) = |c| * matrixNorm V x := by
  rw [matrixNorm, matrixQuadForm_smul, sqrt_mul (sq_nonneg c), sqrt_sq_eq_abs, ← matrixNorm]

/-- Negation invariance of `matrixNorm`: `‖-x‖_V = ‖x‖_V`. -/
@[simp, grind =] theorem matrixNorm_neg (V : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    matrixNorm V (-x) = matrixNorm V x := by simp [matrixNorm]

/-- Symmetry of distance under `matrixNorm`: `‖x - y‖_V = ‖y - x‖_V`. -/
theorem matrixNorm_sub_comm (V : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    matrixNorm V (x - y) = matrixNorm V (y - x) := by rw [← neg_sub y x, matrixNorm_neg]

/-- Triangle inequality for `matrixNorm` under positive-semidefinite `V`. -/
theorem matrixNorm_add_le {V : Matrix ι ι ℝ} (hV : V.PosSemidef) (x y : EuclideanSpace ℝ ι) :
    matrixNorm V (x + y) ≤ matrixNorm V x + matrixNorm V y := by
  rw [matrixNorm_eq_norm_sqrt_toEuclideanLin hV, matrixNorm_eq_norm_sqrt_toEuclideanLin hV,
    matrixNorm_eq_norm_sqrt_toEuclideanLin hV, map_add]
  exact norm_add_le _ _

/-- Triangle inequality for differences under `matrixNorm`. -/
theorem matrixNorm_sub_le {V : Matrix ι ι ℝ} (hV : V.PosSemidef) (x y z : EuclideanSpace ℝ ι) :
    matrixNorm V (x - z) ≤ matrixNorm V (x - y) + matrixNorm V (y - z) := by
  rw [← sub_add_sub_cancel x y z]; exact matrixNorm_add_le hV (x - y) (y - z)

/-- The matrix norm with respect to the identity matrix is the Euclidean norm. -/
@[simp, grind =] theorem matrixNorm_one (x : EuclideanSpace ℝ ι) :
    matrixNorm (1 : Matrix ι ι ℝ) x = ‖x‖ := by
  rw [matrixNorm, matrixQuadForm_one, sqrt_sq (norm_nonneg x)]

/-- For `0 ≤ lam`, `‖x‖_{lam • I} = √lam * ‖x‖`. -/
theorem matrixNorm_smul_one {lam : ℝ} (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ ι) :
    matrixNorm (lam • (1 : Matrix ι ι ℝ)) x = sqrt lam * ‖x‖ := by
  rw [matrixNorm, matrixQuadForm_smul_matrix, matrixQuadForm_one, sqrt_mul hlam,
    sqrt_sq (norm_nonneg x)]

/-- For `0 < lam`, `‖x‖_{(lam • I)⁻¹} = ‖x‖ / √lam`. -/
theorem matrixNorm_inv_smul_one {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ ι) :
    matrixNorm (lam • (1 : Matrix ι ι ℝ))⁻¹ x = ‖x‖ / sqrt lam := by
  let _ : Invertible lam := invertibleOfNonzero hlam.ne'
  have hinv : (lam • (1 : Matrix ι ι ℝ))⁻¹ = lam⁻¹ • (1 : Matrix ι ι ℝ) := by
    simpa [invOf_eq_inv] using inv_smul (A := (1 : Matrix ι ι ℝ)) lam (by simp)
  rw [hinv, matrixNorm_smul_one (inv_nonneg.mpr hlam.le), sqrt_inv, inv_mul_eq_div]

/-- Dual Cauchy–Schwarz inequality for `matrixNorm`: `|⟪x, y⟫_ℝ| ≤ ‖x‖_V ‖y‖_{V⁻¹}`. -/
theorem abs_inner_le_matrixNorm_mul_matrixNorm_inv {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (x y : EuclideanSpace ℝ ι) : |⟪x, y⟫_ℝ| ≤ matrixNorm V x * matrixNorm V⁻¹ y := by
  have hsqrtH := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian
  have hmul : CFC.sqrt V * CFC.sqrt V⁻¹ = 1 := by
    rw [← hV.posSemidef.inv_sqrt]
    exact mul_nonsing_inv (CFC.sqrt V)
      ((isUnit_iff_isUnit_det _).mp (hV.isStrictlyPositive.isUnit_cfcSqrt V))
  have hinner :
      ⟪(CFC.sqrt V).toEuclideanLin x, (CFC.sqrt V⁻¹).toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hsqrtH.eq,
      ← LinearMap.comp_apply, ← toLpLin_mul_same, hmul, toLpLin_one, LinearMap.id_apply]
  rw [← hinner, matrixNorm_eq_norm_sqrt_toEuclideanLin hV.posSemidef,
    matrixNorm_eq_norm_sqrt_toEuclideanLin hV.inv.posSemidef]
  exact abs_real_inner_le_norm _ _

/-- One-sided dual Cauchy–Schwarz inequality: `⟪x, y⟫_ℝ ≤ ‖x‖_V ‖y‖_{V⁻¹}`. -/
theorem inner_le_matrixNorm_mul_matrixNorm_inv {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫_ℝ ≤ matrixNorm V x * matrixNorm V⁻¹ y :=
  (le_abs_self _).trans (abs_inner_le_matrixNorm_mul_matrixNorm_inv hV x y)

/-- Loewner antitonicity of matrix inversion: `A.PosDef` and `A ≤ B` imply `B⁻¹ ≤ A⁻¹`. -/
theorem inv_le_inv_of_posDef_le {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hAB : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hB : B.PosDef := by simpa only [add_sub_cancel] using hA.add_posSemidef hBA
  have hAdet := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hBdet := (isUnit_iff_isUnit_det B).mp hB.isUnit
  let U : Matrix (ι ⊕ ι) ι ℝ := fromRows A⁻¹ 1
  let W : Matrix (ι ⊕ ι) ι ℝ := fromRows 0 1
  have hblkA : U * A * Uᴴ = fromBlocks A⁻¹ 1 (1 : Matrix ι ι ℝ)ᴴ A := by
    dsimp [U]; rw [fromRows_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromRows_mul_fromCols]
    simp [hA.inv.isHermitian.isSymm.eq, nonsing_inv_mul A hAdet, mul_nonsing_inv A hAdet]
  have hblkBA : W * (B - A) * Wᴴ = fromBlocks 0 0 0 (B - A) := by
    dsimp [W]; rw [fromRows_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromRows_mul_fromCols]; simp
  have hblkB : (fromBlocks A⁻¹ 1 (1 : Matrix ι ι ℝ)ᴴ B).PosSemidef := by
    rw [show fromBlocks A⁻¹ 1 (1 : Matrix ι ι ℝ)ᴴ B = U * A * Uᴴ + W * (B - A) * Wᴴ by
      rw [hblkA, hblkBA, fromBlocks_add]; simp]
    exact (hA.posSemidef.mul_mul_conjTranspose_same U).add (hBA.mul_mul_conjTranspose_same W)
  rw [Matrix.le_iff]
  simpa using hblkB.schur_complement₂₂ hB.inv.isHermitian (by rw [nonsing_inv_mul B hBdet, one_mul])

/-- Loewner monotonicity of `matrixNorm`: `A ≤ B` implies `‖x‖_A ≤ ‖x‖_B`. -/
theorem matrixNorm_mono_of_le {A B : Matrix ι ι ℝ} (hAB : A ≤ B) (x : EuclideanSpace ℝ ι) :
    matrixNorm A x ≤ matrixNorm B x := sqrt_le_sqrt (matrixQuadForm_mono_of_le hAB x)

/-- Loewner antitonicity of `matrixNorm` on inverses: `A.PosDef` and `A ≤ B` imply
`‖x‖_{B⁻¹} ≤ ‖x‖_{A⁻¹}`. -/
theorem matrixNorm_inv_anti_of_le {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hAB : A ≤ B)
    (x : EuclideanSpace ℝ ι) : matrixNorm B⁻¹ x ≤ matrixNorm A⁻¹ x :=
  matrixNorm_mono_of_le (inv_le_inv_of_posDef_le hA hAB) x

/-- If `0 < lam` and `lam • I ≤ V`, then `‖x‖_{V⁻¹} ≤ ‖x‖ / √lam`. -/
theorem matrixNorm_inv_le_of_smul_one_le {V : Matrix ι ι ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hV : lam • (1 : Matrix ι ι ℝ) ≤ V) (x : EuclideanSpace ℝ ι) :
    matrixNorm V⁻¹ x ≤ ‖x‖ / sqrt lam :=
  (matrixNorm_inv_anti_of_le (PosDef.one.smul hlam) hV x).trans_eq (matrixNorm_inv_smul_one hlam x)

/-- If `0 < lam` and `lam • I ≤ V`, then `‖lam • x‖_{V⁻¹} ≤ √lam * ‖x‖`. -/
theorem matrixNorm_inv_smul_le_of_smul_one_le {V : Matrix ι ι ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hV : lam • (1 : Matrix ι ι ℝ) ≤ V) (x : EuclideanSpace ℝ ι) :
    matrixNorm V⁻¹ (lam • x) ≤ sqrt lam * ‖x‖ := by
  rw [matrixNorm_smul, abs_of_pos hlam]
  calc lam * matrixNorm V⁻¹ x
      ≤ lam * (‖x‖ / sqrt lam) :=
        mul_le_mul_of_nonneg_left (matrixNorm_inv_le_of_smul_one_le hlam hV x) hlam.le
    _ = (sqrt lam * sqrt lam) * (‖x‖ / sqrt lam) := by rw [mul_self_sqrt hlam.le]
    _ = sqrt lam * ‖x‖ := by
        rw [mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (sqrt_pos.mpr hlam).ne']

/-- Coercive operator lower bound: `V.PosDef` and `c₁ • V ≤ M` imply `c₁ * ‖Δ‖_V ≤ ‖M Δ‖_{V⁻¹}`. -/
theorem mul_matrixNorm_le_matrixNorm_inv_mulVec {V M : Matrix ι ι ℝ} {c₁ : ℝ}
    (hV : V.PosDef) (hM : c₁ • V ≤ M) (Δ : EuclideanSpace ℝ ι) :
    c₁ * matrixNorm V Δ ≤ matrixNorm V⁻¹ (M.toEuclideanLin Δ) := by
  have hquad : c₁ * matrixNorm V Δ ^ 2 ≤ matrixNorm V Δ * matrixNorm V⁻¹ (M.toEuclideanLin Δ) :=
    calc c₁ * matrixNorm V Δ ^ 2
        = matrixQuadForm (c₁ • V) Δ := by
          rw [sq_matrixNorm hV.posSemidef, matrixQuadForm_smul_matrix]
      _ ≤ matrixQuadForm M Δ := matrixQuadForm_mono_of_le hM Δ
      _ = ⟪Δ, M.toEuclideanLin Δ⟫_ℝ := matrixQuadForm_def M Δ
      _ ≤ matrixNorm V Δ * matrixNorm V⁻¹ (M.toEuclideanLin Δ) :=
          inner_le_matrixNorm_mul_matrixNorm_inv hV Δ (M.toEuclideanLin Δ)
  by_cases hΔ : matrixNorm V Δ = 0
  · rw [hΔ, mul_zero]; exact matrixNorm_nonneg _ _
  · exact le_of_mul_le_mul_right (by linarith)
      (lt_of_le_of_ne (matrixNorm_nonneg V Δ) (Ne.symm hΔ))

end MatrixNormAPI

/-! ### 2. Multivariate Gaussian Laplace Mixture Identity -/

section GaussianMixture

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed-form Gaussian Laplace mixture
`√(det(V₀) / det(V₀ + Vbar)) * exp (Sᵀ (V₀ + Vbar)⁻¹ S / 2)`. -/
noncomputable def vectorSelfNormMixture (V₀ Vbar : Matrix ι ι ℝ) (S : EuclideanSpace ℝ ι) : ℝ :=
  sqrt (V₀.det / (V₀ + Vbar).det) * exp (matrixQuadForm (V₀ + Vbar)⁻¹ S / 2)

/-- Definitional unfolding of `vectorSelfNormMixture`. -/
theorem vectorSelfNormMixture_def (V₀ Vbar : Matrix ι ι ℝ) (S : EuclideanSpace ℝ ι) :
    vectorSelfNormMixture V₀ Vbar S =
      sqrt (V₀.det / (V₀ + Vbar).det) * exp (matrixQuadForm (V₀ + Vbar)⁻¹ S / 2) := by rfl

/-- `vectorSelfNormMixture` is always nonnegative. -/
theorem vectorSelfNormMixture_nonneg (V₀ Vbar : Matrix ι ι ℝ) (S : EuclideanSpace ℝ ι) :
    0 ≤ vectorSelfNormMixture V₀ Vbar S := by rw [vectorSelfNormMixture_def]; positivity

/-- `vectorSelfNormMixture` is strictly positive for `V₀.PosDef` and `Vbar.PosSemidef`. -/
theorem vectorSelfNormMixture_pos {V₀ Vbar : Matrix ι ι ℝ} (hV₀ : V₀.PosDef)
    (hVbar : Vbar.PosSemidef) (S : EuclideanSpace ℝ ι) : 0 < vectorSelfNormMixture V₀ Vbar S := by
  rw [vectorSelfNormMixture_def]
  have h1 := hV₀.det_pos; have h2 := (hV₀.add_posSemidef hVbar).det_pos; positivity

/-- At `S = 0`, `vectorSelfNormMixture` reduces to the square-root determinant ratio. -/
@[simp, grind =] theorem vectorSelfNormMixture_zero_vec (V₀ Vbar : Matrix ι ι ℝ) :
    vectorSelfNormMixture V₀ Vbar 0 = sqrt (V₀.det / (V₀ + Vbar).det) := by
  simp [vectorSelfNormMixture_def]

/-- **Multivariate Gaussian Laplace mixture identity**: integrating
`exp (⟪ξ, S⟫ - ξᵀ Vbar ξ / 2)` against `N(0, V₀⁻¹)` yields `vectorSelfNormMixture V₀ Vbar S`. -/
theorem integral_exp_multivariateGaussian_eq_vectorSelfNormMixture
    {V₀ Vbar : Matrix ι ι ℝ} (hV₀ : V₀.PosDef) (hVbar : Vbar.PosSemidef)
    (S : EuclideanSpace ℝ ι) :
    ∫ ξ, exp (⟪ξ, S⟫_ℝ - matrixQuadForm Vbar ξ / 2) ∂(multivariateGaussian 0 V₀⁻¹) =
      vectorSelfNormMixture V₀ Vbar S := by
  set V : Matrix ι ι ℝ := V₀ + Vbar
  have hV : V.PosDef := hV₀.add_posSemidef hVbar
  have hV₀_ii : (V₀⁻¹)⁻¹ = V₀ :=
    nonsing_inv_nonsing_inv V₀ ((isUnit_iff_isUnit_det V₀).mp hV₀.isUnit)
  have hV_u := (isUnit_iff_isUnit_det V).mp hV.isUnit
  have hV_ii : (V⁻¹)⁻¹ = V := nonsing_inv_nonsing_inv V hV_u
  set m : EuclideanSpace ℝ ι := V⁻¹.toEuclideanLin S
  have hVm : V.toEuclideanLin m = S := by
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, mul_nonsing_inv V hV_u, toLpLin_one,
      LinearMap.id_apply]
  have hdet_rpow : ∀ {A : Matrix ι ι ℝ}, A.PosDef → (A⁻¹).det ^ (-(1 : ℝ) / 2) = sqrt A.det :=
    fun {A} hA ↦ by
      have hp := hA.det_pos
      rw [det_nonsing_inv, Ring.inverse_eq_inv, inv_rpow hp.le, show (-(1 : ℝ) / 2) = -(1 / 2) by
        ring, rpow_neg hp.le, inv_inv, sqrt_eq_rpow]
  have hpref : (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (V₀⁻¹).det ^ (-(1 : ℝ) / 2) =
      sqrt (V₀.det / V.det) *
        ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (V⁻¹).det ^ (-(1 : ℝ) / 2)) := by
    rw [hdet_rpow hV₀, hdet_rpow hV, sqrt_div hV₀.det_pos.le]
    field_simp [(sqrt_pos.mpr hV.det_pos).ne']
  have hpt : ∀ ξ : EuclideanSpace ℝ ι,
      multivariateGaussianPDFReal 0 V₀⁻¹ ξ * exp (⟪ξ, S⟫_ℝ - matrixQuadForm Vbar ξ / 2) =
        vectorSelfNormMixture V₀ Vbar S * multivariateGaussianPDFReal m V⁻¹ ξ := fun ξ ↦ by
    have hmξ : ⟪m, V.toEuclideanLin ξ⟫_ℝ = ⟪ξ, S⟫_ℝ := by
      rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
        hV.isHermitian.eq, hVm, real_inner_comm]
    have hmm : ⟪m, S⟫_ℝ = matrixQuadForm V⁻¹ S := by rw [real_inner_comm, matrixQuadForm_def]
    have hquad_sq : ⟪ξ - m, V.toEuclideanLin (ξ - m)⟫_ℝ =
        matrixQuadForm V ξ - 2 * ⟪ξ, S⟫_ℝ + matrixQuadForm V⁻¹ S := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hmξ, hVm, hmm,
        ← matrixQuadForm_def V ξ]; ring
    have hexp : -⟪ξ - 0, V₀.toEuclideanLin (ξ - 0)⟫_ℝ / 2 + (⟪ξ, S⟫_ℝ - matrixQuadForm Vbar ξ / 2) =
        matrixQuadForm V⁻¹ S / 2 + (-⟪ξ - m, V.toEuclideanLin (ξ - m)⟫_ℝ / 2) := by
      have hsum : ⟪ξ, V₀.toEuclideanLin ξ⟫_ℝ + matrixQuadForm Vbar ξ = matrixQuadForm V ξ := by
        rw [← matrixQuadForm_def, ← matrixQuadForm_add_matrix]
      rw [sub_zero, hquad_sq]; linarith
    simp only [multivariateGaussianPDFReal_def, vectorSelfNormMixture_def, hV₀_ii, hV_ii]
    rw [mul_assoc, ← exp_add, hexp, exp_add, hpref]; ring
  have hint_one : ∫ ξ, multivariateGaussianPDFReal m V⁻¹ ξ = 1 := by
    have h1 := integral_withDensity_eq_integral_toReal_smul
      (μ := (volume : Measure (EuclideanSpace ℝ ι))) (measurable_multivariateGaussianPDF m V⁻¹)
      (Filter.Eventually.of_forall (fun ξ ↦ multivariateGaussianPDF_lt_top m V⁻¹ ξ))
      (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ))
    rw [← multivariateGaussian_eq_withDensity hV.inv m] at h1
    simpa [toReal_multivariateGaussianPDF] using h1.symm
  rw [multivariateGaussian_eq_withDensity hV₀.inv 0,
    integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF 0 V₀⁻¹)
      (Filter.Eventually.of_forall (fun ξ ↦ multivariateGaussianPDF_lt_top 0 V₀⁻¹ ξ))]
  simp_rw [toReal_multivariateGaussianPDF, smul_eq_mul, hpt]
  rw [integral_const_mul, hint_one, mul_one]

/-- Variance-scaled multivariate Gaussian Laplace mixture identity for any `0 < c`. -/
theorem integral_exp_scaled_multivariateGaussian_eq
    {c : ℝ} (hc : 0 < c) {V₀ Vbar : Matrix ι ι ℝ} (hV₀ : V₀.PosDef) (hVbar : Vbar.PosSemidef)
    (S : EuclideanSpace ℝ ι) :
    ∫ ξ, exp (⟪ξ, S⟫_ℝ - (c / 2) * matrixQuadForm Vbar ξ) ∂(multivariateGaussian 0 (c • V₀)⁻¹) =
      sqrt (V₀.det / (V₀ + Vbar).det) * exp (matrixQuadForm (V₀ + Vbar)⁻¹ S / (2 * c)) := by
  have hstep := integral_exp_multivariateGaussian_eq_vectorSelfNormMixture
    (hV₀.smul hc) (hVbar.smul hc.le) S
  have hlhs : (fun ξ ↦ exp (⟪ξ, S⟫_ℝ - matrixQuadForm (c • Vbar) ξ / 2)) =
      fun ξ ↦ exp (⟪ξ, S⟫_ℝ - (c / 2) * matrixQuadForm Vbar ξ) := by
    ext ξ; rw [matrixQuadForm_smul_matrix]; ring_nf
  rw [hlhs, vectorSelfNormMixture_def] at hstep; rw [hstep, ← smul_add]
  have hdet : (c • V₀).det / (c • (V₀ + Vbar)).det = V₀.det / (V₀ + Vbar).det := by
    rw [det_smul, det_smul, mul_div_mul_left _ _ (pow_ne_zero _ hc.ne')]
  let _ : Invertible c := invertibleOfNonzero hc.ne'
  have hinv : (c • (V₀ + Vbar))⁻¹ = c⁻¹ • (V₀ + Vbar)⁻¹ := by
    simpa [invOf_eq_inv] using inv_smul (A := V₀ + Vbar) c
      ((isUnit_iff_isUnit_det _).mp (hV₀.add_posSemidef hVbar).isUnit)
  rw [hdet, hinv, matrixQuadForm_smul_matrix]; congr 2; field_simp [hc.ne']

end GaussianMixture

/-! ### 3. Vector Exponential Supermartingale and Self-Normalized Martingale Bound -/

section VectorSums

variable {Ω ι : Type*}

/-- Vector-valued martingale sum `S_t(ω) = ∑_{s < t} η_s(ω) • X_s(ω)`. -/
def vectorMartingaleSum (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ ι := ∑ s ∈ range t, η s ω • X s ω

/-- Definitional unfolding of `vectorMartingaleSum`. -/
theorem vectorMartingaleSum_def (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    vectorMartingaleSum X η t ω = ∑ s ∈ range t, η s ω • X s ω := by rfl

/-- At `t = 0`, `vectorMartingaleSum` vanishes. -/
@[simp, grind =] theorem vectorMartingaleSum_zero (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (η : ℕ → Ω → ℝ) (ω : Ω) : vectorMartingaleSum X η 0 ω = 0 := by simp [vectorMartingaleSum]

/-- One-step recurrence for `vectorMartingaleSum`. -/
theorem vectorMartingaleSum_succ (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    vectorMartingaleSum X η (t + 1) ω = vectorMartingaleSum X η t ω + η t ω • X t ω := by
  simp [vectorMartingaleSum, sum_range_succ]

/-- Cumulative Gram matrix `Vbar_t(ω) = ∑_{s < t} X_s(ω) X_s(ω)ᵀ`. -/
def vectorGramSum (X : ℕ → Ω → EuclideanSpace ℝ ι) (t : ℕ) (ω : Ω) : Matrix ι ι ℝ :=
  ∑ s ∈ range t, vecMulVec (X s ω).ofLp (X s ω).ofLp

/-- Definitional unfolding of `vectorGramSum`. -/
theorem vectorGramSum_def (X : ℕ → Ω → EuclideanSpace ℝ ι) (t : ℕ) (ω : Ω) :
    vectorGramSum X t ω = ∑ s ∈ range t, vecMulVec (X s ω).ofLp (X s ω).ofLp := by rfl

/-- At `t = 0`, `vectorGramSum` vanishes. -/
@[simp, grind =] theorem vectorGramSum_zero (X : ℕ → Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    vectorGramSum X 0 ω = 0 := by simp [vectorGramSum]

/-- One-step recurrence for `vectorGramSum`. -/
theorem vectorGramSum_succ (X : ℕ → Ω → EuclideanSpace ℝ ι) (t : ℕ) (ω : Ω) :
    vectorGramSum X (t + 1) ω = vectorGramSum X t ω + vecMulVec (X t ω).ofLp (X t ω).ofLp := by
  simp [vectorGramSum, sum_range_succ]

/-- Every cumulative Gram matrix `vectorGramSum X t ω` is positive semidefinite. -/
theorem posSemidef_vectorGramSum (X : ℕ → Ω → EuclideanSpace ℝ ι) (t : ℕ) (ω : Ω) :
    (vectorGramSum X t ω).PosSemidef := by
  induction t with
  | zero => simp [PosSemidef.zero]
  | succ k ih =>
    rw [vectorGramSum_succ]
    exact ih.add (by simpa using posSemidef_vecMulVec_self_star (X k ω).ofLp)

/-- Adding `vectorGramSum X t ω` to a positive-definite `V₀` yields a positive-definite matrix. -/
theorem add_vectorGramSum_posDef {V₀ : Matrix ι ι ℝ} (hV₀ : V₀.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (t : ℕ) (ω : Ω) : (V₀ + vectorGramSum X t ω).PosDef :=
  hV₀.add_posSemidef (posSemidef_vectorGramSum X t ω)

end VectorSums

section VectorExpProcessDefs

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Vector exponential process
`M_t(ω, ξ) = exp (⟪ξ, S_t(ω)⟫ - (c / 2) * ξᵀ Vbar_t(ω) ξ)`. -/
noncomputable def vectorExpProcess (c : ℝ) (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) (ξ : EuclideanSpace ℝ ι) : ℝ :=
  exp (⟪ξ, vectorMartingaleSum X η t ω⟫_ℝ - (c / 2) * matrixQuadForm (vectorGramSum X t ω) ξ)

/-- Definitional unfolding of `vectorExpProcess`. -/
theorem vectorExpProcess_def (c : ℝ) (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) (ξ : EuclideanSpace ℝ ι) :
    vectorExpProcess c X η t ω ξ =
      exp (⟪ξ, vectorMartingaleSum X η t ω⟫_ℝ -
        (c / 2) * matrixQuadForm (vectorGramSum X t ω) ξ) := by rfl

/-- At `t = 0`, `vectorExpProcess` identically equals `1`. -/
@[simp, grind =] theorem vectorExpProcess_zero (c : ℝ) (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (η : ℕ → Ω → ℝ) (ω : Ω) (ξ : EuclideanSpace ℝ ι) : vectorExpProcess c X η 0 ω ξ = 1 := by
  simp [vectorExpProcess]

/-- Multiplicative one-step recurrence for `vectorExpProcess`. -/
theorem vectorExpProcess_succ (c : ℝ) (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) (ξ : EuclideanSpace ℝ ι) :
    vectorExpProcess c X η (t + 1) ω ξ =
      vectorExpProcess c X η t ω ξ * exp (⟪ξ, X t ω⟫_ℝ * η t ω - (c / 2) * ⟪ξ, X t ω⟫_ℝ ^ 2) := by
  simp only [vectorExpProcess_def, vectorMartingaleSum_succ, vectorGramSum_succ, inner_add_right,
    real_inner_smul_right, matrixQuadForm_add_matrix, matrixQuadForm_vecMulVec,
    real_inner_comm (X t ω) ξ, ← exp_add]
  congr 1; ring

/-- `vectorExpProcess` is strictly positive everywhere. -/
theorem vectorExpProcess_pos (c : ℝ) (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) (ξ : EuclideanSpace ℝ ι) : 0 < vectorExpProcess c X η t ω ξ := exp_pos _

/-- `vectorExpProcess` is nonnegative everywhere. -/
theorem vectorExpProcess_nonneg (c : ℝ) (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) (ξ : EuclideanSpace ℝ ι) : 0 ≤ vectorExpProcess c X η t ω ξ :=
  (vectorExpProcess_pos c X η t ω ξ).le

end VectorExpProcessDefs

section VectorSelfNormalizedBound

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma stronglyMeasurable_vectorMartingaleSum [Finite ι] {ℱ : Filtration ℕ m₀}
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {η : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable[ℱ t] (X t)) (hη : ∀ t, StronglyMeasurable[ℱ (t + 1)] (η t))
    (t : ℕ) : StronglyMeasurable[ℱ t] (vectorMartingaleSum X η t) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  induction t with
  | zero =>
    rw [show vectorMartingaleSum X η 0 = fun _ ↦ 0 from funext fun _ ↦ vectorMartingaleSum_zero ..]
    exact stronglyMeasurable_const
  | succ k ih =>
    rw [show vectorMartingaleSum X η (k + 1) =
      fun ω ↦ vectorMartingaleSum X η k ω + η k ω • X k ω from
      funext (vectorMartingaleSum_succ X η k)]
    exact (ih.mono (ℱ.mono (Nat.le_succ k))).add
      ((hη k).smul ((hX k).mono (ℱ.mono (Nat.le_succ k))))

private lemma measurable_uncurry_vectorExpProcess {ℱ : Filtration ℕ m₀} {c : ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {η : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable[ℱ t] (X t)) (hη : ∀ t, StronglyMeasurable[ℱ (t + 1)] (η t))
    (t : ℕ) : Measurable[(ℱ t).prod inferInstance] (uncurry (vectorExpProcess c X η t)) := by
  let _ : MeasurableSpace Ω := ℱ t
  have h1 : Measurable (fun p : Ω × EuclideanSpace ℝ ι ↦ ⟪p.2, vectorMartingaleSum X η t p.1⟫_ℝ) :=
    continuous_inner.measurable.comp
      (measurable_snd.prodMk ((stronglyMeasurable_vectorMartingaleSum hX hη t).measurable.comp
        measurable_fst))
  have h2 : Measurable (fun p : Ω × EuclideanSpace ℝ ι ↦
      matrixQuadForm (vectorGramSum X t p.1) p.2) := by
    rw [show (fun p : Ω × EuclideanSpace ℝ ι ↦ matrixQuadForm (vectorGramSum X t p.1) p.2) =
      fun p ↦ ∑ s ∈ range t, ⟪X s p.1, p.2⟫_ℝ ^ 2 from funext fun ⟨ω, ξ⟩ ↦ by
        rw [vectorGramSum_def, matrixQuadForm_sum_matrix]; simp_rw [matrixQuadForm_vecMulVec]]
    refine Finset.measurable_sum _ fun s hs ↦ (continuous_inner.measurable.comp
      ((((hX s).mono (ℱ.mono (mem_range.mp hs).le)).measurable.comp measurable_fst).prodMk
        measurable_snd)).pow_const 2
  exact continuous_exp.measurable.comp (h1.sub (measurable_const.mul h2))

private lemma stronglyMeasurable_vectorExpProcess {ℱ : Filtration ℕ m₀} {c : ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {η : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable[ℱ t] (X t)) (hη : ∀ t, StronglyMeasurable[ℱ (t + 1)] (η t))
    (t : ℕ) (ξ : EuclideanSpace ℝ ι) :
    StronglyMeasurable[ℱ t] (fun ω ↦ vectorExpProcess c X η t ω ξ) := by
  let _ : MeasurableSpace Ω := ℱ t
  exact ((measurable_uncurry_vectorExpProcess (c := c) hX hη t).comp
    (measurable_id.prodMk measurable_const)).stronglyMeasurable

private lemma lintegral_mul_exp_sub_le {μ : Measure Ω} {c : ℝ≥0} {f : Ω → ℝ} (a : ℝ≥0∞) (u : ℝ)
    (hf_meas : Measurable f) (hint : Integrable (fun ω ↦ exp (u * f ω)) μ)
    (hmgf : mgf f μ u ≤ exp ((c : ℝ) * u ^ 2 / 2)) :
    ∫⁻ ω, a * ENNReal.ofReal (exp (u * f ω - ((c : ℝ) / 2) * u ^ 2)) ∂μ ≤ a := by
  have hsplit : ∀ ω, a * ENNReal.ofReal (exp (u * f ω - ((c : ℝ) / 2) * u ^ 2)) =
      (a * ENNReal.ofReal (exp (-(((c : ℝ) / 2) * u ^ 2)))) * ENNReal.ofReal (exp (u * f ω)) :=
    fun ω ↦ by rw [mul_assoc, ← ENNReal.ofReal_mul (exp_nonneg _), ← exp_add]; congr 3; ring
  simp_rw [hsplit]
  rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ exp_nonneg _)]
  calc (a * ENNReal.ofReal (exp (-(((c : ℝ) / 2) * u ^ 2)))) *
          ENNReal.ofReal (∫ ω, exp (u * f ω) ∂μ)
      ≤ (a * ENNReal.ofReal (exp (-(((c : ℝ) / 2) * u ^ 2)))) *
          ENNReal.ofReal (exp ((c : ℝ) * u ^ 2 / 2)) := by gcongr; exact hmgf
    _ = a * ENNReal.ofReal (exp (-(((c : ℝ) / 2) * u ^ 2)) * exp ((c : ℝ) * u ^ 2 / 2)) := by
        rw [mul_assoc, ENNReal.ofReal_mul (exp_nonneg _)]
    _ = a := by
        rw [← exp_add, show -(((c : ℝ) / 2) * u ^ 2) + (c : ℝ) * u ^ 2 / 2 = 0 by ring,
          exp_zero, ENNReal.ofReal_one, mul_one]

private lemma measurable_prod_factor {m₁ m₂ : MeasurableSpace Ω} {a : Ω → ℝ≥0∞} {u f : Ω → ℝ}
    (c : ℝ) (ha : Measurable[m₁] a) (hu : Measurable[m₁] u) (hf : Measurable[m₂] f) :
    @Measurable (Ω × Ω) ℝ≥0∞ (m₁.prod m₂) inferInstance
      (fun p ↦ a p.1 * ENNReal.ofReal (exp (u p.1 * f p.2 - (c / 2) * u p.1 ^ 2))) := by
  have h1 : @Measurable (Ω × Ω) ℝ≥0∞ (m₁.prod m₂) inferInstance (fun p ↦ a p.1) :=
    ha.comp (@measurable_fst Ω Ω m₁ m₂)
  have h2 : @Measurable (Ω × Ω) ℝ (m₁.prod m₂) inferInstance (fun p ↦ u p.1) :=
    hu.comp (@measurable_fst Ω Ω m₁ m₂)
  have h3 : @Measurable (Ω × Ω) ℝ (m₁.prod m₂) inferInstance (fun p ↦ f p.2) :=
    hf.comp (@measurable_snd Ω Ω m₁ m₂)
  exact h1.mul ((continuous_exp.measurable.comp
    ((h2.mul h3).sub (measurable_const.mul (h2.pow_const 2)))).ennreal_ofReal)

private lemma measurable_diag_of_le {m₁ m₂ : MeasurableSpace Ω} (h : m₁ ≤ m₂) :
    @Measurable Ω (Ω × Ω) m₂ (m₁.prod m₂) Function.diag :=
  (@measurable_id'' Ω m₁ m₂ h).prodMk (@measurable_id Ω m₂)

private lemma supermartingale_vectorExpProcess_of_lintegral_succ_le
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} {c : ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {η : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable[ℱ t] (X t)) (hη : ∀ t, StronglyMeasurable[ℱ (t + 1)] (η t))
    (ξ : EuclideanSpace ℝ ι)
    (hstep : ∀ t (s : Set Ω), MeasurableSet[ℱ t] s →
      ∫⁻ ω in s, ENNReal.ofReal (vectorExpProcess c X η (t + 1) ω ξ) ∂P ≤
        ∫⁻ ω in s, ENNReal.ofReal (vectorExpProcess c X η t ω ξ) ∂P) :
    Supermartingale (fun t ω ↦ vectorExpProcess c X η t ω ξ) ℱ P := by
  have hadp : StronglyAdapted ℱ (fun t ω ↦ vectorExpProcess c X η t ω ξ) :=
    fun t ↦ stronglyMeasurable_vectorExpProcess hX hη t ξ
  have hlint : ∀ t, ∫⁻ ω, ENNReal.ofReal (vectorExpProcess c X η t ω ξ) ∂P ≤ 1 := fun t ↦ by
    induction t with
    | zero => simp
    | succ k ih => exact le_trans (by simpa using hstep k Set.univ MeasurableSet.univ) ih
  have hint : ∀ t, Integrable (fun ω ↦ vectorExpProcess c X η t ω ξ) P := fun t ↦ by
    refine ⟨((hadp t).mono (ℱ.le t)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun ω ↦ ‖vectorExpProcess c X η t ω ξ‖ₑ) =
      fun ω ↦ ENNReal.ofReal (vectorExpProcess c X η t ω ξ) from
      funext fun ω ↦ eNorm_eq_ofReal (vectorExpProcess_nonneg c X η t ω ξ)]
    exact lt_of_le_of_lt (hlint t) ENNReal.one_lt_top
  refine supermartingale_of_setIntegral_succ_le hadp hint fun t s hs ↦ ?_
  have h1 := ofReal_integral_eq_lintegral_ofReal ((hint (t + 1)).integrableOn (s := s))
    (Filter.Eventually.of_forall fun ω ↦ vectorExpProcess_nonneg c X η (t + 1) ω ξ)
  have h2 := ofReal_integral_eq_lintegral_ofReal ((hint t).integrableOn (s := s))
    (Filter.Eventually.of_forall fun ω ↦ vectorExpProcess_nonneg c X η t ω ξ)
  exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg (ℱ.le t _ hs)
    fun ω _ ↦ vectorExpProcess_nonneg c X η t ω ξ)).mp
      (h1.trans_le ((hstep t s hs).trans h2.symm.le))

variable {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀}
variable {X : ℕ → Ω → EuclideanSpace ℝ ι} {η : ℕ → Ω → ℝ}

/-- **Vector exponential supermartingale (conditional sub-Gaussian noise)**:
for predictable `X`, adapted `η` with `HasCondSubgaussianMGF`, and any `ξ ∈ ℝ^ι`,
`vectorExpProcess c X η · · ξ` is a `Supermartingale`. -/
theorem supermartingale_vectorExpProcess_of_hasCondSubgaussianMGF
    [StandardBorelSpace Ω] {c : ℝ≥0}
    (hX : ∀ t, StronglyMeasurable[ℱ t] (X t)) (hη_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (η t))
    (hη : ∀ t, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (η t) c P) (ξ : EuclideanSpace ℝ ι) :
    Supermartingale (fun t ω ↦ vectorExpProcess (c : ℝ) X η t ω ξ) ℱ P := by
  refine supermartingale_vectorExpProcess_of_lintegral_succ_le hX hη_meas ξ fun t s hs ↦ ?_
  let M : Ω → ℝ := fun ω ↦ vectorExpProcess (c : ℝ) X η t ω ξ
  let u : Ω → ℝ := fun ω ↦ ⟪ξ, X t ω⟫_ℝ
  let a : Ω → ℝ≥0∞ := s.indicator (fun ω' ↦ ENNReal.ofReal (M ω'))
  let G : Ω × Ω → ℝ≥0∞ := fun p ↦
    a p.1 * ENNReal.ofReal (exp (u p.1 * η t p.2 - ((c : ℝ) / 2) * u p.1 ^ 2))
  have hM_meas : Measurable[ℱ t] M :=
    (stronglyMeasurable_vectorExpProcess (c := (c : ℝ)) hX hη_meas t ξ).measurable
  have hu_meas : Measurable[ℱ t] u :=
    (continuous_inner.comp (continuous_const.prodMk continuous_id)).measurable.comp
      (hX t).measurable
  have hη_amb : Measurable[m₀] (η t) := ((hη_meas t).mono (ℱ.le (t + 1))).measurable
  have hG_meas := measurable_prod_factor (c : ℝ) ((hM_meas.ennreal_ofReal).indicator hs)
    hu_meas hη_amb
  have hG_diag : ∀ ω, G (Function.diag ω) =
      s.indicator (fun ω ↦ ENNReal.ofReal (vectorExpProcess (c : ℝ) X η (t + 1) ω ξ)) ω := by
    intro ω; by_cases hω : ω ∈ s
    · simp only [G, a, Function.diag, Set.indicator_of_mem hω, vectorExpProcess_succ, M, u,
        ← ENNReal.ofReal_mul (vectorExpProcess_nonneg (c : ℝ) X η t ω ξ)]
    · simp [G, a, Function.diag, Set.indicator_of_notMem hω]
  have hinner_le : ∀ᵐ ω' ∂(P.trim (ℱ.le t)),
      ∫⁻ ω, G (ω', ω) ∂condExpKernel P (ℱ t) ω' ≤ a ω' := by
    filter_upwards [(hη t).mgf_le, Kernel.HasSubgaussianMGF.ae_forall_integrable_exp_mul (hη t)]
      with ω' hmgf hint_exp
    exact lintegral_mul_exp_sub_le (a ω') (u ω') hη_amb (hint_exp (u ω')) (hmgf (u ω'))
  rw [← lintegral_indicator (ℱ.le t _ hs)]
  simp_rw [← hG_diag]
  rw [← @lintegral_map _ _ m₀ ((ℱ t).prod m₀) P _ _ hG_meas (measurable_diag_of_le (ℱ.le t)),
    ← compProd_trim_condExpKernel (ℱ.le t),
    @Measure.lintegral_compProd Ω Ω (ℱ t) m₀ (P.trim (ℱ.le t)) (condExpKernel P (ℱ t)) _ _ G
      hG_meas]
  calc ∫⁻ ω', (∫⁻ ω, G (ω', ω) ∂condExpKernel P (ℱ t) ω') ∂(P.trim (ℱ.le t))
      ≤ ∫⁻ ω', a ω' ∂(P.trim (ℱ.le t)) := lintegral_mono_ae hinner_le
    _ = ∫⁻ ω, a ω ∂P := lintegral_trim (ℱ.le t) ((hM_meas.ennreal_ofReal).indicator hs)
    _ = ∫⁻ ω in s, ENNReal.ofReal (M ω) ∂P :=
        lintegral_indicator (ℱ.le t _ hs) (fun ω ↦ ENNReal.ofReal (M ω))

/-- **Vector exponential supermartingale (independent sub-Gaussian noise)**:
for predictable `X`, adapted `η` independent of `ℱ t` with `HasSubgaussianMGF`, and any `ξ ∈ ℝ^ι`,
`vectorExpProcess c X η · · ξ` is a `Supermartingale`. No `StandardBorelSpace` is required. -/
theorem supermartingale_vectorExpProcess_of_indep_hasSubgaussianMGF {c : ℝ≥0}
    (hX : ∀ t, StronglyMeasurable[ℱ t] (X t)) (hη_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (η t))
    (hη_indep : ∀ t, Indep (MeasurableSpace.comap (η t) inferInstance) (ℱ t) P)
    (hη_subg : ∀ t, HasSubgaussianMGF (η t) c P) (ξ : EuclideanSpace ℝ ι) :
    Supermartingale (fun t ω ↦ vectorExpProcess (c : ℝ) X η t ω ξ) ℱ P := by
  refine supermartingale_vectorExpProcess_of_lintegral_succ_le hX hη_meas ξ fun t s hs ↦ ?_
  let M : Ω → ℝ := fun ω ↦ vectorExpProcess (c : ℝ) X η t ω ξ
  let u : Ω → ℝ := fun ω ↦ ⟪ξ, X t ω⟫_ℝ
  let Y : Ω → ℝ × ℝ := fun ω ↦ (s.indicator M ω, u ω)
  have hM_meas : Measurable[ℱ t] M :=
    (stronglyMeasurable_vectorExpProcess (c := (c : ℝ)) hX hη_meas t ξ).measurable
  have hu_meas : Measurable[ℱ t] u :=
    (continuous_inner.comp (continuous_const.prodMk continuous_id)).measurable.comp
      (hX t).measurable
  have hY_Ft : Measurable[ℱ t] Y := (hM_meas.indicator hs).prodMk hu_meas
  have hY_amb : Measurable Y := hY_Ft.mono (ℱ.le t) le_rfl
  have hη_amb : Measurable (η t) := ((hη_meas t).mono (ℱ.le (t + 1))).measurable
  have hindep : IndepFun Y (η t) P := by
    rw [IndepFun_iff_Indep]; exact indep_of_indep_of_le_left (hη_indep t).symm hY_Ft.comap_le
  let F : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal q.1.1 * ENNReal.ofReal (exp (q.1.2 * q.2 - ((c : ℝ) / 2) * q.1.2 ^ 2))
  have hF_meas : Measurable F := by fun_prop
  have hF_eval : ∀ ω, F (Y ω, η t ω) =
      s.indicator (fun ω ↦ ENNReal.ofReal (vectorExpProcess (c : ℝ) X η (t + 1) ω ξ)) ω := by
    intro ω; by_cases hω : ω ∈ s
    · simp only [F, Y, Set.indicator_of_mem hω, vectorExpProcess_succ, M, u,
        ← ENNReal.ofReal_mul (vectorExpProcess_nonneg (c : ℝ) X η t ω ξ)]
    · simp [F, Y, Set.indicator_of_notMem hω]
  have hinner : ∀ y : ℝ × ℝ, ∫⁻ z, F (y, z) ∂(P.map (η t)) ≤ ENNReal.ofReal y.1 := fun y ↦ by
    have hm : Measurable (fun z : ℝ ↦ F (y, z)) :=
      hF_meas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_map hm hη_amb]
    exact lintegral_mul_exp_sub_le (ENNReal.ofReal y.1) y.2 hη_amb
      ((hη_subg t).integrable_exp_mul y.2) ((hη_subg t).mgf_le y.2)
  rw [← lintegral_indicator (ℱ.le t _ hs)]
  simp_rw [← hF_eval]
  rw [← lintegral_map hF_meas (hY_amb.prodMk hη_amb),
    hindep.map_prod_eq_prod_map_map hY_amb.aemeasurable hη_amb.aemeasurable,
    lintegral_prod _ hF_meas.aemeasurable]
  calc ∫⁻ y, (∫⁻ z, F (y, z) ∂(P.map (η t))) ∂(P.map Y)
      ≤ ∫⁻ y, ENNReal.ofReal y.1 ∂(P.map Y) := lintegral_mono hinner
    _ = ∫⁻ ω, ENNReal.ofReal (s.indicator M ω) ∂P :=
        lintegral_map (measurable_fst.ennreal_ofReal) hY_amb
    _ = ∫⁻ ω in s, ENNReal.ofReal (M ω) ∂P := by
        rw [← lintegral_indicator (ℱ.le t _ hs)]; congr 1; ext ω; by_cases hω : ω ∈ s <;> simp [hω]

private lemma one_div_le_mixture_of_sqrt_lt_matrixNorm {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    {V₀ Vbar : Matrix ι ι ℝ} (hV₀ : V₀.PosDef) (hVbar : Vbar.PosSemidef) {S : EuclideanSpace ℝ ι}
    (hlt : sqrt c * sqrt (2 * log (1 / δ) + log ((V₀ + Vbar).det / V₀.det)) <
      matrixNorm (V₀ + Vbar)⁻¹ S) :
    1 / δ ≤ sqrt (V₀.det / (V₀ + Vbar).det) * exp (matrixQuadForm (V₀ + Vbar)⁻¹ S / (2 * c)) := by
  have hV := hV₀.add_posSemidef hVbar
  have hdet0 := hV₀.det_pos; have hdetV := hV.det_pos
  have hq_nn := matrixQuadForm_nonneg hV.inv.posSemidef S
  have hlog_sqrt : log (sqrt (V₀.det / (V₀ + Vbar).det)) =
      -(log ((V₀ + Vbar).det / V₀.det) / 2) := by
    rw [log_sqrt (div_nonneg hdet0.le hdetV.le), log_div hdet0.ne' hdetV.ne',
      log_div hdetV.ne' hdet0.ne']; ring
  have hlog_ineq : log (1 / δ) ≤
      log (sqrt (V₀.det / (V₀ + Vbar).det)) + matrixQuadForm (V₀ + Vbar)⁻¹ S / (2 * c) := by
    rw [hlog_sqrt]
    by_cases harg : 2 * log (1 / δ) + log ((V₀ + Vbar).det / V₀.det) ≤ 0
    · have : 0 ≤ matrixQuadForm (V₀ + Vbar)⁻¹ S / (2 * c) := by positivity
      linarith
    · push Not at harg
      have hsq := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)
      rw [mul_pow, sq_sqrt hc.le, sq_sqrt harg.le, sq_matrixNorm hV.inv.posSemidef] at hsq
      have hdiv : 2 * log (1 / δ) + log ((V₀ + Vbar).det / V₀.det) <
          matrixQuadForm (V₀ + Vbar)⁻¹ S / c := by rwa [lt_div_iff₀' hc]
      have : matrixQuadForm (V₀ + Vbar)⁻¹ S / (2 * c) =
          (matrixQuadForm (V₀ + Vbar)⁻¹ S / c) / 2 := by ring
      linarith
  have hexp := exp_le_exp.mpr hlog_ineq
  rw [exp_log (one_div_pos.mpr hδ), exp_add, exp_log (sqrt_pos.mpr (div_pos hdet0 hdetV))] at hexp
  exact hexp

private lemma measurable_det_of_entries {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, Measurable (fun ω ↦ M ω i j)) : Measurable (fun ω ↦ (M ω).det) := by
  rw [show (fun ω ↦ (M ω).det) =
    fun ω ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, M ω (σ i) i from
    funext fun ω ↦ by simp [det_apply, Units.smul_def, zsmul_eq_mul]]
  exact Finset.measurable_sum _ fun σ _ ↦
    measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ hM (σ i) i)

private lemma measurableSet_exists_matrixNorm_inv_gt
    (hX : ∀ t, StronglyMeasurable[ℱ t] (X t)) (hη : ∀ t, StronglyMeasurable[ℱ (t + 1)] (η t))
    (c δ : ℝ) (V₀ : Matrix ι ι ℝ) :
    MeasurableSet {ω | ∃ t : ℕ,
      sqrt c * sqrt (2 * log (1 / δ) + log ((V₀ + vectorGramSum X t ω).det / V₀.det)) <
        matrixNorm (V₀ + vectorGramSum X t ω)⁻¹ (vectorMartingaleSum X η t ω)} := by
  set A : ℕ → Set Ω := fun t ↦ {ω |
    sqrt c * sqrt (2 * log (1 / δ) + log ((V₀ + vectorGramSum X t ω).det / V₀.det)) <
      matrixNorm (V₀ + vectorGramSum X t ω)⁻¹ (vectorMartingaleSum X η t ω)}
  suffices MeasurableSet (⋃ t : ℕ, A t) by convert this using 1; ext; simp [A]
  refine MeasurableSet.iUnion fun t ↦ ?_
  let Vt : Ω → Matrix ι ι ℝ := fun ω ↦ V₀ + vectorGramSum X t ω
  have hVt : ∀ i j, Measurable (fun ω ↦ Vt ω i j) := fun i j ↦ by
    rw [show (fun ω ↦ Vt ω i j) =
      fun ω ↦ V₀ i j + ∑ s ∈ range t, (X s ω).ofLp i * (X s ω).ofLp j from
      funext fun ω ↦ by simp [Vt, vectorGramSum_def, Matrix.sum_apply, vecMulVec_apply]]
    refine measurable_const.add (Finset.measurable_sum _ fun s _ ↦ ?_)
    have hXs : Measurable (X s) := ((hX s).mono (ℱ.le s)).measurable
    exact ((PiLp.continuous_apply 2 _ i).measurable.comp hXs).mul
      ((PiLp.continuous_apply 2 _ j).measurable.comp hXs)
  have hdet := measurable_det_of_entries hVt
  have hinv : ∀ i j, Measurable (fun ω ↦ (Vt ω)⁻¹ i j) := fun i j ↦ by
    rw [show (fun ω ↦ (Vt ω)⁻¹ i j) =
      fun ω ↦ (Vt ω).det⁻¹ * ((Vt ω).updateRow j (Pi.single i 1)).det from
      funext fun ω ↦ by simp [Matrix.inv_def, Ring.inverse_eq_inv, adjugate_apply]]
    refine hdet.inv.mul (measurable_det_of_entries fun a b ↦ ?_)
    by_cases h : a = j
    · subst h; simp only [updateRow_self]; exact measurable_const
    · simp only [updateRow_ne h]; exact hVt a b
  have hSt : ∀ i, Measurable (fun ω ↦ (vectorMartingaleSum X η t ω).ofLp i) := fun i ↦
    (PiLp.continuous_apply 2 _ i).measurable.comp
      ((stronglyMeasurable_vectorMartingaleSum hX hη t).mono (ℱ.le t)).measurable
  have hquad : Measurable (fun ω ↦ matrixQuadForm (Vt ω)⁻¹ (vectorMartingaleSum X η t ω)) := by
    rw [show (fun ω ↦ matrixQuadForm (Vt ω)⁻¹ (vectorMartingaleSum X η t ω)) =
      fun ω ↦ ∑ i : ι, (vectorMartingaleSum X η t ω).ofLp i *
        ∑ j : ι, (Vt ω)⁻¹ i j * (vectorMartingaleSum X η t ω).ofLp j from
      funext fun ω ↦ by simp [matrixQuadForm_eq_dotProduct_mulVec, dotProduct, mulVec]]
    exact Finset.measurable_sum _ fun i _ ↦
      (hSt i).mul (Finset.measurable_sum _ fun j _ ↦ (hinv i j).mul (hSt j))
  exact measurableSet_lt
    (measurable_const.mul (continuous_sqrt.measurable.comp
      (measurable_const.add (measurable_log.comp (hdet.div_const _)))))
    (continuous_sqrt.measurable.comp hquad)

private lemma integrable_uncurry_of_integral_le_one {Θ : Type*} [MeasurableSpace Θ]
    {h : Measure Θ} [IsProbabilityMeasure h] {M : ℕ → Ω → Θ → ℝ} {n : ℕ}
    (hmeas : AEStronglyMeasurable (uncurry (M n)) (P.prod h)) (hnn : ∀ ω θ, 0 ≤ M n ω θ)
    (hint : ∀ᵐ θ ∂h, Integrable (fun ω ↦ M n ω θ) P)
    (hle : ∀ᵐ θ ∂h, ∫ ω, M n ω θ ∂P ≤ 1) :
    Integrable (uncurry (M n)) (P.prod h) := by
  rw [integrable_prod_iff' hmeas]
  refine ⟨hint, ?_⟩
  rw [show (fun θ ↦ ∫ ω, ‖uncurry (M n) (ω, θ)‖ ∂P) = fun θ ↦ ∫ ω, M n ω θ ∂P by
    ext θ; exact integral_congr_ae (ae_of_all _ fun ω ↦ Real.norm_of_nonneg (hnn ω θ))]
  refine (integrable_const (1 : ℝ)).mono' hmeas.prod_swap.integral_prod_right' ?_
  filter_upwards [hle] with θ hθ
  rwa [Real.norm_of_nonneg (integral_nonneg fun ω ↦ hnn ω θ)]

private lemma supermartingale_integral_mixture {Θ : Type*} [mΘ : MeasurableSpace Θ]
    {h : Measure Θ} [IsProbabilityMeasure h] {M : ℕ → Ω → Θ → ℝ}
    (hmeas : ∀ n, Measurable[(ℱ n).prod mΘ] (uncurry (M n)))
    (hnn : ∀ n ω θ, 0 ≤ M n ω θ)
    (hsm : ∀ θ, Supermartingale (fun n ω ↦ M n ω θ) ℱ P)
    (hinit : ∀ θ, ∫ ω, M 0 ω θ ∂P ≤ 1) :
    Supermartingale (fun n ω ↦ ∫ θ, M n ω θ ∂h) ℱ P := by
  have hadp : StronglyAdapted ℱ (fun n ω ↦ ∫ θ, M n ω θ ∂h) := fun n ↦ by
    let _ : MeasurableSpace Ω := ℱ n
    exact (hmeas n).stronglyMeasurable.integral_prod_right'
  have hprod : ∀ n, Integrable (uncurry (M n)) (P.prod h) := fun n ↦ by
    have hm_amb := (hmeas n).mono (MeasurableSpace.prod_mono (ℱ.le n) le_rfl) le_rfl
    have hle_n : ∀ᵐ θ ∂h, ∫ ω, M n ω θ ∂P ≤ 1 := Filter.Eventually.of_forall fun θ ↦ by
      have hstep := (hsm θ).setIntegral_le (Nat.zero_le n) MeasurableSet.univ
      rw [setIntegral_univ, setIntegral_univ] at hstep
      exact hstep.trans (hinit θ)
    exact integrable_uncurry_of_integral_le_one hm_amb.aestronglyMeasurable (hnn n)
      (Filter.Eventually.of_forall fun θ ↦ (hsm θ).integrable n) hle_n
  have hrest : ∀ n (s : Set Ω), Integrable (uncurry (M n)) ((P.restrict s).prod h) := fun n s ↦ by
    rw [← Measure.restrict_univ (μ := h), Measure.prod_restrict]; exact (hprod n).restrict
  rw [← neg_neg (fun n ω ↦ ∫ θ, M n ω θ ∂h)]
  refine Submartingale.neg
    (submartingale_of_setIntegral_le hadp.neg (fun n ↦ (hprod n).integral_prod_left.neg) ?_)
  intro i j hij s hs
  simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]
  rw [integral_integral_swap (hrest j s), integral_integral_swap (hrest i s)]
  exact integral_mono_ae (hrest j s).integral_prod_right (hrest i s).integral_prod_right
    (Filter.Eventually.of_forall fun θ ↦ (hsm θ).setIntegral_le hij hs)

section SupermartingaleTheorems

variable {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) {V₀ : Matrix ι ι ℝ} (hV₀ : V₀.PosDef)
variable (hX : ∀ t, StronglyMeasurable[ℱ t] (X t))
variable (hη_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (η t))
variable (hsm : ∀ ξ : EuclideanSpace ℝ ι,
  Supermartingale (fun t ω ↦ vectorExpProcess c X η t ω ξ) ℱ P)
include hc hδ hV₀ hX hη_meas hsm

/-- **Self-normalized bound for vector-valued martingales (supermartingale form)**. -/
theorem measureReal_exists_matrixNorm_inv_gt_le_of_supermartingale :
    P.real {ω | ∃ t : ℕ,
      sqrt c * sqrt (2 * log (1 / δ) + log ((V₀ + vectorGramSum X t ω).det / V₀.det)) <
        matrixNorm (V₀ + vectorGramSum X t ω)⁻¹ (vectorMartingaleSum X η t ω)} ≤ δ := by
  let h : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (c • V₀)⁻¹
  have hmeas : ∀ t, Measurable[(ℱ t).prod inferInstance] (uncurry (vectorExpProcess c X η t)) :=
    fun t ↦ measurable_uncurry_vectorExpProcess hX hη_meas t
  have hnn : ∀ t ω ξ, 0 ≤ vectorExpProcess c X η t ω ξ := vectorExpProcess_nonneg c X η
  have hinit : ∀ ξ, ∫ ω, vectorExpProcess c X η 0 ω ξ ∂P ≤ 1 := fun ξ ↦ by simp
  have hmix_sm := supermartingale_integral_mixture (h := h) hmeas hnn hsm hinit
  have hmix_nn : ∀ t, 0 ≤ᵐ[P] fun ω ↦ ∫ ξ, vectorExpProcess c X η t ω ξ ∂h :=
    fun t ↦ Filter.Eventually.of_forall fun ω ↦ integral_nonneg fun ξ ↦ hnn t ω ξ
  have hmix_init : ∫ ω, (∫ ξ, vectorExpProcess c X η 0 ω ξ ∂h) ∂P ≤ 1 := by
    have hprod0 : Integrable (uncurry (vectorExpProcess c X η 0)) (P.prod h) :=
      integrable_uncurry_of_integral_le_one
        ((hmeas 0).mono (MeasurableSpace.prod_mono (ℱ.le 0) le_rfl) le_rfl).aestronglyMeasurable
        (hnn 0) (Filter.Eventually.of_forall fun ξ ↦ (hsm ξ).integrable 0)
        (Filter.Eventually.of_forall hinit)
    rw [integral_integral_swap hprod0]
    exact (integral_mono_ae hprod0.integral_prod_right (integrable_const 1)
      (Filter.Eventually.of_forall hinit)).trans_eq (by simp)
  refine (measureReal_mono ?_).trans (hmix_sm.measureReal_exists_one_div_le_le hmix_nn hmix_init hδ)
  rintro ω ⟨t, ht⟩; refine ⟨t, ?_⟩
  rw [show (fun ξ ↦ vectorExpProcess c X η t ω ξ) =
    fun ξ ↦ exp (⟪ξ, vectorMartingaleSum X η t ω⟫_ℝ -
      (c / 2) * matrixQuadForm (vectorGramSum X t ω) ξ) from rfl,
    integral_exp_scaled_multivariateGaussian_eq hc hV₀ (posSemidef_vectorGramSum X t ω)
      (vectorMartingaleSum X η t ω)]
  exact one_div_le_mixture_of_sqrt_lt_matrixNorm hc hδ hV₀ (posSemidef_vectorGramSum X t ω) ht

/-- `ENNReal` form of `measureReal_exists_matrixNorm_inv_gt_le_of_supermartingale`. -/
theorem measure_exists_matrixNorm_inv_gt_le_of_supermartingale :
    P {ω | ∃ t : ℕ,
      sqrt c * sqrt (2 * log (1 / δ) + log ((V₀ + vectorGramSum X t ω).det / V₀.det)) <
        matrixNorm (V₀ + vectorGramSum X t ω)⁻¹ (vectorMartingaleSum X η t ω)} ≤
      ENNReal.ofReal δ := by
  have h := measureReal_exists_matrixNorm_inv_gt_le_of_supermartingale hc hδ hV₀ hX hη_meas hsm
  rw [MeasureTheory.measureReal_def] at h
  exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm.trans_le (ENNReal.ofReal_le_ofReal h)

/-- High-probability `1 - δ` form of
`measureReal_exists_matrixNorm_inv_gt_le_of_supermartingale`. -/
theorem one_sub_le_measureReal_forall_matrixNorm_inv_le_of_supermartingale :
    1 - δ ≤ P.real {ω | ∀ t : ℕ,
      matrixNorm (V₀ + vectorGramSum X t ω)⁻¹ (vectorMartingaleSum X η t ω) ≤
        sqrt c * sqrt (2 * log (1 / δ) + log ((V₀ + vectorGramSum X t ω).det / V₀.det))} := by
  set E : Set Ω := {ω | ∃ t : ℕ,
    sqrt c * sqrt (2 * log (1 / δ) + log ((V₀ + vectorGramSum X t ω).det / V₀.det)) <
      matrixNorm (V₀ + vectorGramSum X t ω)⁻¹ (vectorMartingaleSum X η t ω)}
  have hcompl : {ω | ∀ t : ℕ,
      matrixNorm (V₀ + vectorGramSum X t ω)⁻¹ (vectorMartingaleSum X η t ω) ≤
        sqrt c * sqrt (2 * log (1 / δ) + log ((V₀ + vectorGramSum X t ω).det / V₀.det))} = Eᶜ := by
    ext; simp [E]
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_exists_matrixNorm_inv_gt hX hη_meas c δ V₀)]
  linarith [measureReal_exists_matrixNorm_inv_gt_le_of_supermartingale hc hδ hV₀ hX hη_meas hsm]

end SupermartingaleTheorems

section SubgaussianCorollaries

variable {c : ℝ≥0} (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) {V₀ : Matrix ι ι ℝ} (hV₀ : V₀.PosDef)
variable (hX : ∀ t, StronglyMeasurable[ℱ t] (X t))
variable (hη_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (η t))
include hc hδ hV₀ hX hη_meas

/-- **Self-normalized bound (conditional sub-Gaussian, `P.real` form)**. -/
theorem measureReal_exists_matrixNorm_inv_gt_le_of_hasCondSubgaussianMGF
    [StandardBorelSpace Ω]
    (hη : ∀ t, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (η t) c P) :
    P.real {ω | ∃ t : ℕ,
      sqrt (c : ℝ) * sqrt (2 * log (1 / δ) + log ((V₀ + vectorGramSum X t ω).det / V₀.det)) <
        matrixNorm (V₀ + vectorGramSum X t ω)⁻¹ (vectorMartingaleSum X η t ω)} ≤ δ :=
  measureReal_exists_matrixNorm_inv_gt_le_of_supermartingale (NNReal.coe_pos.mpr hc) hδ hV₀ hX
    hη_meas (supermartingale_vectorExpProcess_of_hasCondSubgaussianMGF hX hη_meas hη)

/-- **Self-normalized bound (conditional sub-Gaussian, `ENNReal` form)**. -/
theorem measure_exists_matrixNorm_inv_gt_le_of_hasCondSubgaussianMGF
    [StandardBorelSpace Ω]
    (hη : ∀ t, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (η t) c P) :
    P {ω | ∃ t : ℕ,
      sqrt (c : ℝ) * sqrt (2 * log (1 / δ) + log ((V₀ + vectorGramSum X t ω).det / V₀.det)) <
        matrixNorm (V₀ + vectorGramSum X t ω)⁻¹ (vectorMartingaleSum X η t ω)} ≤
      ENNReal.ofReal δ :=
  measure_exists_matrixNorm_inv_gt_le_of_supermartingale (NNReal.coe_pos.mpr hc) hδ hV₀ hX hη_meas
    (supermartingale_vectorExpProcess_of_hasCondSubgaussianMGF hX hη_meas hη)

/-- **Self-normalized bound (conditional sub-Gaussian, `1 - δ` form)**. -/
theorem one_sub_le_measureReal_forall_matrixNorm_inv_le_of_hasCondSubgaussianMGF
    [StandardBorelSpace Ω]
    (hη : ∀ t, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (η t) c P) :
    1 - δ ≤ P.real {ω | ∀ t : ℕ,
      matrixNorm (V₀ + vectorGramSum X t ω)⁻¹ (vectorMartingaleSum X η t ω) ≤
        sqrt (c : ℝ) * sqrt (2 * log (1 / δ) + log ((V₀ + vectorGramSum X t ω).det / V₀.det))} :=
  one_sub_le_measureReal_forall_matrixNorm_inv_le_of_supermartingale (NNReal.coe_pos.mpr hc) hδ hV₀
    hX hη_meas (supermartingale_vectorExpProcess_of_hasCondSubgaussianMGF hX hη_meas hη)

/-- **Self-normalized bound (independent sub-Gaussian, `P.real` form)**. -/
theorem measureReal_exists_matrixNorm_inv_gt_le_of_indep_hasSubgaussianMGF
    (hη_indep : ∀ t, Indep (MeasurableSpace.comap (η t) inferInstance) (ℱ t) P)
    (hη_subg : ∀ t, HasSubgaussianMGF (η t) c P) :
    P.real {ω | ∃ t : ℕ,
      sqrt (c : ℝ) * sqrt (2 * log (1 / δ) + log ((V₀ + vectorGramSum X t ω).det / V₀.det)) <
        matrixNorm (V₀ + vectorGramSum X t ω)⁻¹ (vectorMartingaleSum X η t ω)} ≤ δ :=
  measureReal_exists_matrixNorm_inv_gt_le_of_supermartingale (NNReal.coe_pos.mpr hc) hδ hV₀ hX
    hη_meas
    (supermartingale_vectorExpProcess_of_indep_hasSubgaussianMGF hX hη_meas hη_indep hη_subg)

/-- **Self-normalized bound (independent sub-Gaussian, `ENNReal` form)**. -/
theorem measure_exists_matrixNorm_inv_gt_le_of_indep_hasSubgaussianMGF
    (hη_indep : ∀ t, Indep (MeasurableSpace.comap (η t) inferInstance) (ℱ t) P)
    (hη_subg : ∀ t, HasSubgaussianMGF (η t) c P) :
    P {ω | ∃ t : ℕ,
      sqrt (c : ℝ) * sqrt (2 * log (1 / δ) + log ((V₀ + vectorGramSum X t ω).det / V₀.det)) <
        matrixNorm (V₀ + vectorGramSum X t ω)⁻¹ (vectorMartingaleSum X η t ω)} ≤
      ENNReal.ofReal δ :=
  measure_exists_matrixNorm_inv_gt_le_of_supermartingale (NNReal.coe_pos.mpr hc) hδ hV₀ hX hη_meas
    (supermartingale_vectorExpProcess_of_indep_hasSubgaussianMGF hX hη_meas hη_indep hη_subg)

/-- **Self-normalized bound (independent sub-Gaussian, `1 - δ` form)**. -/
theorem one_sub_le_measureReal_forall_matrixNorm_inv_le_of_indep_hasSubgaussianMGF
    (hη_indep : ∀ t, Indep (MeasurableSpace.comap (η t) inferInstance) (ℱ t) P)
    (hη_subg : ∀ t, HasSubgaussianMGF (η t) c P) :
    1 - δ ≤ P.real {ω | ∀ t : ℕ,
      matrixNorm (V₀ + vectorGramSum X t ω)⁻¹ (vectorMartingaleSum X η t ω) ≤
        sqrt (c : ℝ) * sqrt (2 * log (1 / δ) + log ((V₀ + vectorGramSum X t ω).det / V₀.det))} :=
  one_sub_le_measureReal_forall_matrixNorm_inv_le_of_supermartingale (NNReal.coe_pos.mpr hc) hδ hV₀
    hX hη_meas
    (supermartingale_vectorExpProcess_of_indep_hasSubgaussianMGF hX hη_meas hη_indep hη_subg)

end SubgaussianCorollaries

section RidgeSpecialization

variable [StandardBorelSpace Ω] {c : ℝ≥0} (hc : 0 < c) {δ lam : ℝ} (hδ : 0 < δ)
variable (hlam : 0 < lam) (hX : ∀ t, StronglyMeasurable[ℱ t] (X t))
variable (hη_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (η t))
variable (hη : ∀ t, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (η t) c P)
include hc hδ hlam hX hη_meas hη

/-- Ridge-regularized specialization (`V₀ = lam • 1`) with precision matrix
`lam • 1 + vectorGramSum X t ω`. -/
theorem measureReal_exists_ridge_matrixNorm_inv_gt_le_of_hasCondSubgaussianMGF :
    P.real {ω | ∃ t : ℕ,
      sqrt (c : ℝ) * sqrt (2 * log (1 / δ) +
          log ((lam • (1 : Matrix ι ι ℝ) + vectorGramSum X t ω).det / lam ^ Fintype.card ι)) <
        matrixNorm (lam • (1 : Matrix ι ι ℝ) + vectorGramSum X t ω)⁻¹
          (vectorMartingaleSum X η t ω)} ≤ δ := by
  simpa only [det_smul, det_one, mul_one] using
    measureReal_exists_matrixNorm_inv_gt_le_of_hasCondSubgaussianMGF hc hδ (PosDef.one.smul hlam)
      hX hη_meas hη

/-- High-probability `1 - δ` ridge-regularized specialization (`V₀ = lam • 1`). -/
theorem one_sub_le_measureReal_forall_ridge_matrixNorm_inv_le_of_hasCondSubgaussianMGF :
    1 - δ ≤ P.real {ω | ∀ t : ℕ,
      matrixNorm (lam • (1 : Matrix ι ι ℝ) + vectorGramSum X t ω)⁻¹
          (vectorMartingaleSum X η t ω) ≤
        sqrt (c : ℝ) * sqrt (2 * log (1 / δ) +
          log ((lam • (1 : Matrix ι ι ℝ) + vectorGramSum X t ω).det /
            lam ^ Fintype.card ι))} := by
  simpa only [det_smul, det_one, mul_one] using
    one_sub_le_measureReal_forall_matrixNorm_inv_le_of_hasCondSubgaussianMGF hc hδ
      (PosDef.one.smul hlam) hX hη_meas hη

end RidgeSpecialization

end VectorSelfNormalizedBound

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `Fin 2`: for `V₀ = I₂`, `Vbar = e₀ e₀ᵀ`, and `S = e₀ + e₁`,
the Gaussian Laplace mixture evaluates explicitly to `√(1 / 2) * exp (3 / 4) > 0`. -/
theorem exists_vectorSelfNormMixture_nontrivial_witness :
    ∃ (V₀ Vbar : Matrix (Fin 2) (Fin 2) ℝ) (S : EuclideanSpace ℝ (Fin 2)),
      V₀.PosDef ∧ Vbar.PosSemidef ∧
        (∫ ξ, exp (⟪ξ, S⟫_ℝ - matrixQuadForm Vbar ξ / 2) ∂(multivariateGaussian 0 V₀⁻¹)) =
          sqrt (1 / 2) * exp (3 / 4) ∧
        0 < vectorSelfNormMixture V₀ Vbar S := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let V₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Vbar : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec e₀.ofLp e₀.ofLp
  let S : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  have hV₀ : V₀.PosDef := PosDef.one
  have hVbar : Vbar.PosSemidef := by simpa [Vbar] using posSemidef_vecMulVec_self_star e₀.ofLp
  have hVsum : V₀ + Vbar = diagonal ![(2 : ℝ), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V₀, Vbar, e₀, vecMulVec_apply]; norm_num
  have hdet : (V₀ + Vbar).det = 2 := by rw [hVsum, det_diagonal]; simp [Fin.prod_univ_two]
  have hinv : (V₀ + Vbar)⁻¹ = diagonal ![(2 : ℝ)⁻¹, 1] := by
    rw [hVsum]; refine inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hquad : matrixQuadForm (V₀ + Vbar)⁻¹ S = 3 / 2 := by
    rw [matrixQuadForm_eq_dotProduct_mulVec, hinv]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, S, e₀, e₁]; simp; norm_num
  refine ⟨V₀, Vbar, S, hV₀, hVbar, ?_, vectorSelfNormMixture_pos hV₀ hVbar S⟩
  rw [integral_exp_multivariateGaussian_eq_vectorSelfNormMixture hV₀ hVbar S,
    vectorSelfNormMixture_def, hdet, hquad]; simp [V₀]; norm_num

/-- Sharpness witness for `V₀.PosDef`: when `V₀ = 0` on `Fin 2`, `¬ V₀.PosDef` and the Gaussian
integral against `multivariateGaussian 0 V₀⁻¹` equals `1 ≠ 0 = vectorSelfNormMixture V₀ 1 0`. -/
theorem exists_vectorSelfNormMixture_not_posDef_sharp :
    ∃ (V₀ Vbar : Matrix (Fin 2) (Fin 2) ℝ) (S : EuclideanSpace ℝ (Fin 2)),
      ¬ V₀.PosDef ∧ Vbar.PosSemidef ∧
        (∫ ξ, exp (⟪ξ, S⟫_ℝ - matrixQuadForm Vbar ξ / 2) ∂(multivariateGaussian 0 V₀⁻¹)) ≠
          vectorSelfNormMixture V₀ Vbar S := by
  refine ⟨0, 1, 0, fun h ↦ by simpa using h.det_pos, PosSemidef.one, ?_⟩
  have hdirac :
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (0 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
        Measure.dirac 0 := by
    rw [show (0 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 0 from inv_zero]; simp [multivariateGaussian]
  rw [hdirac, integral_dirac, vectorSelfNormMixture_def]; simp

/-- Sharpness witness for `0 < δ`: at `δ = -1`, the tail bound `P.real S ≤ δ` fails on every
probability space since `0 ≤ P.real S`. -/
theorem exists_selfNormalized_bound_delta_pos_sharp :
    ∃ (δ : ℝ), ¬ (0 < δ) ∧
      ∀ (P : Measure Unit) [IsProbabilityMeasure P] (S : Set Unit), ¬ (P.real S ≤ δ) :=
  ⟨-1, by norm_num, fun P _ S h ↦ by linarith [measureReal_nonneg (μ := P) (s := S)]⟩

end Witnesses

end ProbabilityTheory
