/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.MultivariateNormalGamma
public import PaperLib.Statistics.Bayesian.SuperGaussianTangent
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Conjugate Variational Inference for Strongly Super-Gaussian Regression

Paper-independent, universe-polymorphic formalization of conjugate variational updates,
profile ELBOs, predictive second-moment updates, and EM coordinate-surrogate optimality for
Type I (heavy-tailed Normal-Gamma conjugate) and Type II (logistic Gaussian conjugate)
strongly super-Gaussian (SSG) regression models.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Design-matrix row regularity and EM coordinate surrogate -/

section SurrogateAndRegularity

variable {κ ι : Type*}

/-- A design matrix `X : Matrix κ ι ℝ` has nonzero rows if every row `X i` is nonzero. -/
def HasNonzeroRows (X : Matrix κ ι ℝ) : Prop := ∀ i : κ, X i ≠ 0

/-- Definitional unfolding of `ProbabilityTheory.HasNonzeroRows`. -/
theorem hasNonzeroRows_def :
    HasNonzeroRows (κ := κ) (ι := ι) = fun X ↦ ∀ i : κ, X i ≠ 0 := by rfl

/-- Characterization of `ProbabilityTheory.HasNonzeroRows`. -/
@[simp]
theorem hasNonzeroRows_iff (X : Matrix κ ι ℝ) :
    HasNonzeroRows X ↔ ∀ i : κ, X i ≠ 0 := by rfl

/-- The EM coordinate surrogate `q(κ; t) = A(t) κ + γ(t)` associated with a potential `h`. -/
noncomputable def emCoordinateSurrogate (h : ℝ → ℝ) (κval t : ℝ) : ℝ :=
  tangentSlope h t * κval + tangentIntercept h t

/-- Definitional unfolding of `ProbabilityTheory.emCoordinateSurrogate`. -/
theorem emCoordinateSurrogate_def (h : ℝ → ℝ) :
    emCoordinateSurrogate h = fun κval t ↦ tangentSlope h t * κval + tangentIntercept h t := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.emCoordinateSurrogate`. -/
@[simp]
theorem emCoordinateSurrogate_apply (h : ℝ → ℝ) (κval t : ℝ) :
    emCoordinateSurrogate h κval t = tangentSlope h t * κval + tangentIntercept h t := by rfl

/-- At `t = √κ`, the EM coordinate surrogate recovers `h(κ)` whenever `0 ≤ κ`. -/
theorem emCoordinateSurrogate_sqrt (h : ℝ → ℝ) {κval : ℝ} (hκ : 0 ≤ κval) :
    emCoordinateSurrogate h κval (Real.sqrt κval) = h κval := by
  rw [emCoordinateSurrogate_apply, ← Real.sq_sqrt hκ]
  simpa [Real.sq_sqrt hκ] using tangentMinorizer_log_self h (Real.sqrt κval)

/-- For a convex potential `h` on `[0, ∞)` differentiable at `t ^ 2` and `0 ≤ κ`, the EM
coordinate surrogate is maximized at `t = √κ`. -/
theorem emCoordinateSurrogate_le_sqrt {h : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) h)
    {κval t : ℝ} (hκ : 0 ≤ κval) (hdiff : DifferentiableAt ℝ h (t ^ 2)) :
    emCoordinateSurrogate h κval t ≤ emCoordinateSurrogate h κval (Real.sqrt κval) := by
  rw [emCoordinateSurrogate_sqrt h hκ, emCoordinateSurrogate_apply]
  have hle := tangentMinorizer_log_le hconv hdiff (Real.sqrt κval)
  rwa [Real.sq_sqrt hκ] at hle

/-- For a strictly convex potential `h` on `[0, ∞)` differentiable at `t ^ 2`, with `0 ≤ κ` and
`0 ≤ t`, the EM coordinate surrogate attains its maximum at `t` if and only if `t = √κ`. -/
theorem emCoordinateSurrogate_eq_sqrt_iff {h : ℝ → ℝ} (hconv : StrictConvexOn ℝ (Ici 0) h)
    {κval t : ℝ} (hκ : 0 ≤ κval) (ht : 0 ≤ t) (hdiff : DifferentiableAt ℝ h (t ^ 2)) :
    emCoordinateSurrogate h κval t = emCoordinateSurrogate h κval (Real.sqrt κval) ↔
      t = Real.sqrt κval := by
  rw [emCoordinateSurrogate_sqrt h hκ, emCoordinateSurrogate_apply]
  have hiff := tangentMinorizer_log_eq_iff hconv hdiff ht (Real.sqrt κval)
  rw [Real.sq_sqrt hκ, abs_of_nonneg (Real.sqrt_nonneg κval)] at hiff
  exact hiff.trans eq_comm

end SurrogateAndRegularity

/-! ### Private matrix and inner-product helper lemmas -/

section PrivateHelpers

private lemma toEuclideanLin_coord {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (u : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin u) i = ∑ j : n, A i j * u j := by
  change (A *ᵥ u.ofLp) i = ∑ j : n, A i j * u j
  simp [Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (u : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin u = A.toEuclideanLin (B.toEuclideanLin u) := by
  ext i
  simp only [toEuclideanLin_coord, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (u : EuclideanSpace ℝ n) : (1 : Matrix n n ℝ).toEuclideanLin u = u := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]; rfl

private lemma inner_toEuclideanLin_symm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (u v : EuclideanSpace ℝ n) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪v, A.toEuclideanLin u⟫_ℝ := by
  have hsym : ∀ i j : n, A i j = A j i := fun i j ↦ by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using congrFun (congrFun hA j) i
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_coord,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym i j]; ring

private lemma posDef_inv_sub_smul_transpose_mul_diagonal_mul {κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 ≤ α)
    (X : Matrix κ ι ℝ) {w : κ → ℝ} (hw : ∀ i, w i ≤ 0) :
    (S⁻¹ - (2 * α) • (Xᵀ * Matrix.diagonal w * X)).PosDef := by
  have hdiag : (Matrix.diagonal fun i ↦ -(2 * α * w i)).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    change 0 ≤ -(2 * α * w i)
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * α) (neg_nonneg.mpr (hw i))]
  have hgram : (Xᵀ * Matrix.diagonal (fun i ↦ -(2 * α * w i)) * X).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag.conjTranspose_mul_mul_same X
  have heq : S⁻¹ - (2 * α) • (Xᵀ * Matrix.diagonal w * X) =
      S⁻¹ + Xᵀ * Matrix.diagonal (fun i ↦ -(2 * α * w i)) * X := by
    ext j k
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply, smul_eq_mul]
    have hterm : ∀ r : κ,
        (∑ s : κ, X s j * if s = r then w s else 0) * X r k = X r j * w r * X r k := fun r ↦ by
      rw [Finset.sum_eq_single r (fun s _ hs ↦ by simp [hs]) (by simp)]; simp only [↓reduceIte]
    have hterm2 : ∀ r : κ,
        (∑ s : κ, X s j * if s = r then -(2 * α * w s) else 0) * X r k =
          -(2 * α * (X r j * w r * X r k)) := fun r ↦ by
      rw [Finset.sum_eq_single r (fun s _ hs ↦ by simp [hs]) (by simp)]
      simp only [↓reduceIte]; ring
    simp_rw [hterm, hterm2, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  rw [heq]; exact hS.inv.add_posSemidef hgram

private lemma posDef_inner_toEuclideanLin_pos {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.PosDef) {x : EuclideanSpace ℝ n} (hx : x ≠ 0) :
    0 < ⟪x, C.toEuclideanLin x⟫_ℝ := by
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  have hpos : 0 < x.ofLp ⬝ᵥ C.mulVec x.ofLp := by
    simpa [star_trivial] using hC.dotProduct_mulVec_pos hx'
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact (Matrix.inner_toEuclideanCLM C x x).symm ▸ hpos

private lemma inner_toLp_row_eq {κ ι : Type*} [Fintype ι]
    (X : Matrix κ ι ℝ) (i : κ) (β : EuclideanSpace ℝ ι) :
    ⟪WithLp.toLp 2 (X i), β⟫_ℝ = ∑ j : ι, X i j * β j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma inner_toLp_transpose_mulVec {κ ι : Type*} [Fintype κ] [Fintype ι]
    (X : Matrix κ ι ℝ) (u : κ → ℝ) (β : EuclideanSpace ℝ ι) :
    ⟪β, WithLp.toLp 2 (Xᵀ.mulVec u)⟫_ℝ = ∑ i : κ, u i * ⟪WithLp.toLp 2 (X i), β⟫_ℝ := by
  simp_rw [inner_toLp_row_eq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_transpose_mul_diagonal_mul {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (X : Matrix κ ι ℝ) (w : κ → ℝ)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, (Xᵀ * Matrix.diagonal w * X).toEuclideanLin v⟫_ℝ =
      ∑ i : κ, w i * ⟪WithLp.toLp 2 (X i), u⟫_ℝ * ⟪WithLp.toLp 2 (X i), v⟫_ℝ := by
  have hcoord : ∀ j : ι, ((Xᵀ * Matrix.diagonal w * X).toEuclideanLin v) j =
      ∑ i : κ, w i * X i j * ⟪WithLp.toLp 2 (X i), v⟫_ℝ := fun j ↦ by
    rw [toEuclideanLin_coord]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    have hterm : ∀ k : ι,
        (∑ i : κ, (∑ x : κ, X x j * if x = i then w x else 0) * X i k) * v k =
          ∑ i : κ, w i * X i j * (X i k * v k) := fun k ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [hx]) (by simp)]
      simp only [↓reduceIte]; ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_toLp_row_eq, Finset.mul_sum]
  rw [PiLp.inner_apply]
  have hcongr : (∑ x : ι,
      inner ℝ (u.ofLp x) (((Xᵀ * Matrix.diagonal w * X).toEuclideanLin v).ofLp x)) =
      ∑ x : ι, ∑ i : κ, w i * (X i x * u.ofLp x) * ⟪WithLp.toLp 2 (X i), v⟫_ℝ := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hcoord x, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcongr]
  simp_rw [inner_toLp_row_eq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

private lemma integral_inner_sq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {covMat : Matrix ι ι ℝ} (hcov : covMat.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, covMat.toEuclideanLin x⟫_ℝ + ⟪x, m⟫_ℝ ^ 2 =
      ∫ β, ⟪x, β⟫_ℝ ^ 2 ∂(multivariateGaussian m covMat) := by
  let P := multivariateGaussian m covMat
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ x
  have hmem : MemLp (fun β : EuclideanSpace ℝ ι ↦ ⟪x, β⟫_ℝ) 2 P :=
    _root_.ProbabilityTheory.IsGaussian.memLp_dual P L 2 (by norm_num)
  have hint_inner : ∫ β, ⟪x, β⟫_ℝ ∂P = ⟪x, m⟫_ℝ := by
    have h1 := L.integral_comp_id_comm (_root_.ProbabilityTheory.IsGaussian.integrable_id (μ := P))
    have h2 : ∫ β, β ∂P = m := integral_id_multivariateGaussian
    change ∫ β, L β ∂P = L m; rw [h1, h2]
  have hvar : Var[fun β : EuclideanSpace ℝ ι ↦ ⟪x, β⟫_ℝ; P] = ⟪x, covMat.toEuclideanLin x⟫_ℝ := by
    rw [← covariance_self hmem.aemeasurable,
      ← covarianceBilin_apply_eq_cov (_root_.ProbabilityTheory.IsGaussian.memLp_two_id (μ := P)),
      covarianceBilin_multivariateGaussian hcov x x, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact (Matrix.inner_toEuclideanCLM covMat x x).symm
  have hvar_eq : Var[fun β : EuclideanSpace ℝ ι ↦ ⟪x, β⟫_ℝ; P] =
      ∫ β, (⟪x, β⟫_ℝ - ⟪x, m⟫_ℝ) ^ 2 ∂P := by
    rw [variance_eq_integral hmem.aemeasurable, hint_inner]
  have hsq : (fun β : EuclideanSpace ℝ ι ↦ ⟪x, β⟫_ℝ ^ 2) =
      fun β ↦ (⟪x, β⟫_ℝ - ⟪x, m⟫_ℝ) ^ 2 + 2 * ⟪x, m⟫_ℝ * (⟪x, β⟫_ℝ - ⟪x, m⟫_ℝ) +
        ⟪x, m⟫_ℝ ^ 2 := by ext β; ring
  change ⟪x, covMat.toEuclideanLin x⟫_ℝ + ⟪x, m⟫_ℝ ^ 2 = ∫ β, ⟪x, β⟫_ℝ ^ 2 ∂P
  rw [hsq]
  have hint1 : Integrable (fun β : EuclideanSpace ℝ ι ↦ (⟪x, β⟫_ℝ - ⟪x, m⟫_ℝ) ^ 2) P :=
    (hmem.sub (memLp_const _)).integrable_sq
  have hint2 : Integrable (fun β : EuclideanSpace ℝ ι ↦ ⟪x, β⟫_ℝ - ⟪x, m⟫_ℝ) P :=
    (hmem.integrable one_le_two).sub (integrable_const _)
  have hint3 : Integrable (fun β : EuclideanSpace ℝ ι ↦
      2 * ⟪x, m⟫_ℝ * (⟪x, β⟫_ℝ - ⟪x, m⟫_ℝ)) P := hint2.const_mul _
  have hint13 : Integrable (fun β : EuclideanSpace ℝ ι ↦
      (⟪x, β⟫_ℝ - ⟪x, m⟫_ℝ) ^ 2 + 2 * ⟪x, m⟫_ℝ * (⟪x, β⟫_ℝ - ⟪x, m⟫_ℝ)) P :=
    hint1.add hint3
  rw [integral_add hint13 (integrable_const _), integral_add hint1 hint3, integral_const_mul,
    integral_sub (hmem.integrable one_le_two) (integrable_const _), hint_inner, integral_const,
    probReal_univ, one_smul, integral_const, probReal_univ, one_smul]
  rw [← hvar_eq, hvar]; ring

end PrivateHelpers

/-! ### 2. Type I Conjugate Fractional Variational Hyperparameters -/

section TypeIVarShapeSection

/-- Variational posterior Gamma shape parameter `a_α = a + |κ| * α`. -/
noncomputable def typeIVarShape (κ : Type*) [Fintype κ] (a α : ℝ) : ℝ :=
  a + (Fintype.card κ : ℝ) * α

/-- Definitional unfolding of `ProbabilityTheory.typeIVarShape`. -/
theorem typeIVarShape_def (κ : Type*) [Fintype κ] (a α : ℝ) :
    typeIVarShape κ a α = a + (Fintype.card κ : ℝ) * α := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.typeIVarShape`. -/
@[simp] theorem typeIVarShape_apply (κ : Type*) [Fintype κ] (a α : ℝ) :
    typeIVarShape κ a α = a + (Fintype.card κ : ℝ) * α := by rfl

/-- Positivity of the Type I variational posterior shape parameter `a_α`. -/
theorem typeIVarShape_pos (κ : Type*) [Fintype κ] {a α : ℝ} (ha : 0 < a) (hα : 0 ≤ α) :
    0 < typeIVarShape κ a α := by
  rw [typeIVarShape_def]; positivity

end TypeIVarShapeSection

section TypeIConjugate

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Variational posterior precision matrix for the Type I SSG model. -/
noncomputable def typeIVarPrecision (h : ℝ → ℝ) (S : Matrix ι ι ℝ) (α : ℝ)
    (X : Matrix κ ι ℝ) (ξ : κ → ℝ) : Matrix ι ι ℝ :=
  S⁻¹ - (2 * α) • (Xᵀ * Matrix.diagonal (fun i ↦ tangentSlope h (ξ i)) * X)

/-- Definitional unfolding of `ProbabilityTheory.typeIVarPrecision`. -/
theorem typeIVarPrecision_def (h : ℝ → ℝ) (S : Matrix ι ι ℝ) (α : ℝ) (X : Matrix κ ι ℝ)
    (ξ : κ → ℝ) : typeIVarPrecision h S α X ξ =
      S⁻¹ - (2 * α) • (Xᵀ * Matrix.diagonal (fun i ↦ tangentSlope h (ξ i)) * X) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.typeIVarPrecision`. -/
@[simp]
theorem typeIVarPrecision_apply (h : ℝ → ℝ) (S : Matrix ι ι ℝ) (α : ℝ) (X : Matrix κ ι ℝ)
    (ξ : κ → ℝ) : typeIVarPrecision h S α X ξ =
      S⁻¹ - (2 * α) • (Xᵀ * Matrix.diagonal (fun i ↦ tangentSlope h (ξ i)) * X) := by rfl

/-- Variational posterior covariance matrix `Σ_α = (typeIVarPrecision h S α X ξ)⁻¹`. -/
noncomputable def typeIVarCov (h : ℝ → ℝ) (S : Matrix ι ι ℝ) (α : ℝ)
    (X : Matrix κ ι ℝ) (ξ : κ → ℝ) : Matrix ι ι ℝ :=
  (typeIVarPrecision h S α X ξ)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.typeIVarCov`. -/
theorem typeIVarCov_def (h : ℝ → ℝ) (S : Matrix ι ι ℝ) (α : ℝ) (X : Matrix κ ι ℝ) (ξ : κ → ℝ) :
    typeIVarCov h S α X ξ = (typeIVarPrecision h S α X ξ)⁻¹ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.typeIVarCov`. -/
@[simp]
theorem typeIVarCov_apply (h : ℝ → ℝ) (S : Matrix ι ι ℝ) (α : ℝ) (X : Matrix κ ι ℝ)
    (ξ : κ → ℝ) :
    typeIVarCov h S α X ξ = (typeIVarPrecision h S α X ξ)⁻¹ := by rfl

/-- Variational posterior mean vector for the Type I SSG model. -/
noncomputable def typeIVarMean (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (α : ℝ) (X : Matrix κ ι ℝ) (y ξ : κ → ℝ) : EuclideanSpace ℝ ι :=
  (typeIVarCov h S α X ξ).toEuclideanLin
    (S⁻¹.toEuclideanLin μ -
      (2 * α) • WithLp.toLp 2 (Xᵀ.mulVec (fun i ↦ tangentSlope h (ξ i) * y i)))

/-- Definitional unfolding of `ProbabilityTheory.typeIVarMean`. -/
theorem typeIVarMean_def (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ)
    (X : Matrix κ ι ℝ) (y ξ : κ → ℝ) : typeIVarMean h μ S α X y ξ =
      (typeIVarCov h S α X ξ).toEuclideanLin (S⁻¹.toEuclideanLin μ -
        (2 * α) • WithLp.toLp 2 (Xᵀ.mulVec (fun i ↦ tangentSlope h (ξ i) * y i))) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.typeIVarMean`. -/
@[simp]
theorem typeIVarMean_apply (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ)
    (X : Matrix κ ι ℝ) (y ξ : κ → ℝ) : typeIVarMean h μ S α X y ξ =
      (typeIVarCov h S α X ξ).toEuclideanLin (S⁻¹.toEuclideanLin μ -
        (2 * α) • WithLp.toLp 2 (Xᵀ.mulVec (fun i ↦ tangentSlope h (ξ i) * y i))) := by rfl

/-- Variational posterior Gamma rate parameter `b_α`. -/
noncomputable def typeIVarRate (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (b α : ℝ) (X : Matrix κ ι ℝ) (y ξ : κ → ℝ) : ℝ :=
  b - 2 * α * ∑ i : κ, tangentSlope h (ξ i) * (y i) ^ 2 + ⟪μ, S⁻¹.toEuclideanLin μ⟫_ℝ -
    ⟪typeIVarMean h μ S α X y ξ,
      (typeIVarPrecision h S α X ξ).toEuclideanLin (typeIVarMean h μ S α X y ξ)⟫_ℝ

/-- Definitional unfolding of `ProbabilityTheory.typeIVarRate`. -/
theorem typeIVarRate_def (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (b α : ℝ)
    (X : Matrix κ ι ℝ) (y ξ : κ → ℝ) : typeIVarRate h μ S b α X y ξ =
      b - 2 * α * ∑ i : κ, tangentSlope h (ξ i) * (y i) ^ 2 + ⟪μ, S⁻¹.toEuclideanLin μ⟫_ℝ -
        ⟪typeIVarMean h μ S α X y ξ,
          (typeIVarPrecision h S α X ξ).toEuclideanLin (typeIVarMean h μ S α X y ξ)⟫_ℝ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.typeIVarRate`. -/
@[simp] theorem typeIVarRate_apply (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (b α : ℝ)
    (X : Matrix κ ι ℝ) (y ξ : κ → ℝ) : typeIVarRate h μ S b α X y ξ =
      b - 2 * α * ∑ i : κ, tangentSlope h (ξ i) * (y i) ^ 2 + ⟪μ, S⁻¹.toEuclideanLin μ⟫_ℝ -
        ⟪typeIVarMean h μ S α X y ξ,
          (typeIVarPrecision h S α X ξ).toEuclideanLin (typeIVarMean h μ S α X y ξ)⟫_ℝ := by rfl

/-- Conjugate Normal-Gamma variational posterior measure for the Type I SSG model. -/
noncomputable def typeIVarPosterior (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (a b α : ℝ) (X : Matrix κ ι ℝ) (y ξ : κ → ℝ) :
    Measure (EuclideanSpace ℝ ι × ℝ) :=
  normalGammaMeasure (typeIVarMean h μ S α X y ξ) (typeIVarCov h S α X ξ)
    (typeIVarShape κ a α) (typeIVarRate h μ S b α X y ξ)

/-- Definitional unfolding of `ProbabilityTheory.typeIVarPosterior`. -/
theorem typeIVarPosterior_def (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (a b α : ℝ) (X : Matrix κ ι ℝ) (y ξ : κ → ℝ) :
    typeIVarPosterior h μ S a b α X y ξ = normalGammaMeasure (typeIVarMean h μ S α X y ξ)
      (typeIVarCov h S α X ξ) (typeIVarShape κ a α) (typeIVarRate h μ S b α X y ξ) := by rfl

/-- Profile ELBO objective for the Type I SSG variational family up to prior constants. -/
noncomputable def typeIProfileELBO (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (a b α : ℝ) (X : Matrix κ ι ℝ) (y ξ : κ → ℝ) : ℝ :=
  -(typeIVarShape κ a α / 2) * Real.log (typeIVarRate h μ S b α X y ξ) +
    (1 / 2) * Real.log (typeIVarCov h S α X ξ).det + α * ∑ i : κ, tangentIntercept h (ξ i)

/-- Definitional unfolding of `ProbabilityTheory.typeIProfileELBO`. -/
theorem typeIProfileELBO_def (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (a b α : ℝ) (X : Matrix κ ι ℝ) (y ξ : κ → ℝ) :
    typeIProfileELBO h μ S a b α X y ξ =
      -(typeIVarShape κ a α / 2) * Real.log (typeIVarRate h μ S b α X y ξ) +
        (1 / 2) * Real.log (typeIVarCov h S α X ξ).det +
        α * ∑ i : κ, tangentIntercept h (ξ i) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.typeIProfileELBO`. -/
@[simp] theorem typeIProfileELBO_apply (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (a b α : ℝ) (X : Matrix κ ι ℝ) (y ξ : κ → ℝ) :
    typeIProfileELBO h μ S a b α X y ξ =
      -(typeIVarShape κ a α / 2) * Real.log (typeIVarRate h μ S b α X y ξ) +
        (1 / 2) * Real.log (typeIVarCov h S α X ξ).det +
        α * ∑ i : κ, tangentIntercept h (ξ i) := by rfl

/-- Expected predictive squared-residual second moment `κ_i` under the Type I variational
posterior. -/
noncomputable def typeIKappa (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (a b α : ℝ) (X : Matrix κ ι ℝ) (y ξ : κ → ℝ) (i : κ) : ℝ :=
  ⟪WithLp.toLp 2 (X i), (typeIVarCov h S α X ξ).toEuclideanLin (WithLp.toLp 2 (X i))⟫_ℝ +
    (typeIVarShape κ a α / typeIVarRate h μ S b α X y ξ) *
      (y i - ⟪WithLp.toLp 2 (X i), typeIVarMean h μ S α X y ξ⟫_ℝ) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.typeIKappa`. -/
theorem typeIKappa_def (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (a b α : ℝ) (X : Matrix κ ι ℝ) (y ξ : κ → ℝ) (i : κ) :
    typeIKappa h μ S a b α X y ξ i =
      ⟪WithLp.toLp 2 (X i), (typeIVarCov h S α X ξ).toEuclideanLin (WithLp.toLp 2 (X i))⟫_ℝ +
        (typeIVarShape κ a α / typeIVarRate h μ S b α X y ξ) *
          (y i - ⟪WithLp.toLp 2 (X i), typeIVarMean h μ S α X y ξ⟫_ℝ) ^ 2 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.typeIKappa`. -/
@[simp] theorem typeIKappa_apply (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (a b α : ℝ) (X : Matrix κ ι ℝ) (y ξ : κ → ℝ) (i : κ) :
    typeIKappa h μ S a b α X y ξ i =
      ⟪WithLp.toLp 2 (X i), (typeIVarCov h S α X ξ).toEuclideanLin (WithLp.toLp 2 (X i))⟫_ℝ +
        (typeIVarShape κ a α / typeIVarRate h μ S b α X y ξ) *
          (y i - ⟪WithLp.toLp 2 (X i), typeIVarMean h μ S α X y ξ⟫_ℝ) ^ 2 := by rfl

/-- EM auxiliary-parameter coordinate update `ξ_i^{new} = √(κ_i)` for the Type I SSG model. -/
noncomputable def typeIEmUpdate (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (a b α : ℝ) (X : Matrix κ ι ℝ) (y ξ : κ → ℝ) : κ → ℝ :=
  fun i ↦ Real.sqrt (typeIKappa h μ S a b α X y ξ i)

/-- Definitional unfolding of `ProbabilityTheory.typeIEmUpdate`. -/
theorem typeIEmUpdate_def (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (a b α : ℝ) (X : Matrix κ ι ℝ) (y ξ : κ → ℝ) :
    typeIEmUpdate h μ S a b α X y ξ = fun i ↦ Real.sqrt (typeIKappa h μ S a b α X y ξ i) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.typeIEmUpdate`. -/
@[simp] theorem typeIEmUpdate_apply (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (a b α : ℝ) (X : Matrix κ ι ℝ) (y ξ : κ → ℝ) (i : κ) :
    typeIEmUpdate h μ S a b α X y ξ i = Real.sqrt (typeIKappa h μ S a b α X y ξ i) := by rfl

/-- Positive definiteness of the Type I variational posterior precision matrix. -/
theorem posDef_typeIVarPrecision (h : ℝ → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : ℝ}
    (hα : 0 ≤ α) (X : Matrix κ ι ℝ) {ξ : κ → ℝ} (hA : ∀ i, tangentSlope h (ξ i) ≤ 0) :
    (typeIVarPrecision h S α X ξ).PosDef := by
  rw [typeIVarPrecision_def]; exact posDef_inv_sub_smul_transpose_mul_diagonal_mul hS hα X hA

/-- Positive definiteness of the Type I variational posterior covariance matrix. -/
theorem posDef_typeIVarCov (h : ℝ → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : ℝ}
    (hα : 0 ≤ α) (X : Matrix κ ι ℝ) {ξ : κ → ℝ} (hA : ∀ i, tangentSlope h (ξ i) ≤ 0) :
    (typeIVarCov h S α X ξ).PosDef := by
  rw [typeIVarCov_def]; exact (posDef_typeIVarPrecision h hS hα X hA).inv

private lemma typeIVarPrecision_toEuclideanLin_typeIVarMean (h : ℝ → ℝ)
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 ≤ α)
    (X : Matrix κ ι ℝ) (y : κ → ℝ) {ξ : κ → ℝ} (hA : ∀ i, tangentSlope h (ξ i) ≤ 0) :
    (typeIVarPrecision h S α X ξ).toEuclideanLin (typeIVarMean h μ S α X y ξ) =
      S⁻¹.toEuclideanLin μ -
        (2 * α) • WithLp.toLp 2 (Xᵀ.mulVec (fun i ↦ tangentSlope h (ξ i) * y i)) := by
  have hP := posDef_typeIVarPrecision h hS hα X hA
  rw [typeIVarMean_def, typeIVarCov_def, ← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv _ hP.det_pos.ne'.isUnit, toEuclideanLin_one_apply]

/-- Exact quadratic-completion identity decomposing `typeIVarRate` into `b` plus nonnegative
prior and data quadratic forms. -/
theorem typeIVarRate_eq_sum_sq (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (b : ℝ) {α : ℝ} (hα : 0 ≤ α) (X : Matrix κ ι ℝ) (y : κ → ℝ)
    {ξ : κ → ℝ} (hA : ∀ i, tangentSlope h (ξ i) ≤ 0) :
    typeIVarRate h μ S b α X y ξ =
      b + ⟪μ - typeIVarMean h μ S α X y ξ,
        S⁻¹.toEuclideanLin (μ - typeIVarMean h μ S α X y ξ)⟫_ℝ +
        ∑ i : κ, (-2 * α * tangentSlope h (ξ i)) *
          (y i - ⟪WithLp.toLp 2 (X i), typeIVarMean h μ S α X y ξ⟫_ℝ) ^ 2 := by
  set P := typeIVarPrecision h S α X ξ
  set m := typeIVarMean h μ S α X y ξ
  let A : κ → ℝ := fun i ↦ tangentSlope h (ξ i)
  have hPm := typeIVarPrecision_toEuclideanLin_typeIVarMean h μ hS hα X y hA
  have hP_quad : ⟪m, P.toEuclideanLin m⟫_ℝ =
      ⟪m, S⁻¹.toEuclideanLin m⟫_ℝ - 2 * α * ∑ i : κ, A i * ⟪WithLp.toLp 2 (X i), m⟫_ℝ ^ 2 := by
    have h1 : P.toEuclideanLin m = S⁻¹.toEuclideanLin m -
        (2 * α) • (Xᵀ * Matrix.diagonal A * X).toEuclideanLin m := by
      simp only [P, A, typeIVarPrecision_def, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply]
    rw [h1, inner_sub_right, inner_smul_right, inner_transpose_mul_diagonal_mul]
    exact congrArg (⟪m, S⁻¹.toEuclideanLin m⟫_ℝ - 2 * α * ·)
      (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hmPm : ⟪m, P.toEuclideanLin m⟫_ℝ =
      ⟪m, S⁻¹.toEuclideanLin μ⟫_ℝ - 2 * α * ∑ i : κ, A i * y i * ⟪WithLp.toLp 2 (X i), m⟫_ℝ := by
    rw [hPm, inner_sub_right, inner_smul_right, inner_toLp_transpose_mulVec]
  have hprior : ⟪μ - m, S⁻¹.toEuclideanLin (μ - m)⟫_ℝ =
      ⟪μ, S⁻¹.toEuclideanLin μ⟫_ℝ - 2 * ⟪m, S⁻¹.toEuclideanLin μ⟫_ℝ +
        ⟪m, S⁻¹.toEuclideanLin m⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_toEuclideanLin_symm hS.inv.isHermitian m μ]; ring
  have hdata : (∑ i : κ, (-2 * α * A i) * (y i - ⟪WithLp.toLp 2 (X i), m⟫_ℝ) ^ 2) =
      -2 * α * ∑ i : κ, A i * (y i) ^ 2 +
        4 * α * ∑ i : κ, A i * y i * ⟪WithLp.toLp 2 (X i), m⟫_ℝ -
        2 * α * ∑ i : κ, A i * ⟪WithLp.toLp 2 (X i), m⟫_ℝ ^ 2 := by
    have hterm : ∀ i : κ, (-2 * α * A i) * (y i - ⟪WithLp.toLp 2 (X i), m⟫_ℝ) ^ 2 =
        (-2 * α) * (A i * (y i) ^ 2) + (4 * α) * (A i * y i * ⟪WithLp.toLp 2 (X i), m⟫_ℝ) -
          (2 * α) * (A i * ⟪WithLp.toLp 2 (X i), m⟫_ℝ ^ 2) := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [typeIVarRate_def, hprior, hdata]
  change b - 2 * α * ∑ i : κ, A i * (y i) ^ 2 + ⟪μ, S⁻¹.toEuclideanLin μ⟫_ℝ -
      ⟪m, P.toEuclideanLin m⟫_ℝ = _
  linarith [hP_quad, hmPm]

/-- Lower bound `b ≤ typeIVarRate h μ S b α X y ξ`. -/
theorem le_typeIVarRate (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (b : ℝ) {α : ℝ} (hα : 0 ≤ α) (X : Matrix κ ι ℝ) (y : κ → ℝ) {ξ : κ → ℝ}
    (hA : ∀ i, tangentSlope h (ξ i) ≤ 0) : b ≤ typeIVarRate h μ S b α X y ξ := by
  rw [typeIVarRate_eq_sum_sq h μ hS b hα X y hA]
  have h1 : 0 ≤ ⟪μ - typeIVarMean h μ S α X y ξ,
      S⁻¹.toEuclideanLin (μ - typeIVarMean h μ S α X y ξ)⟫_ℝ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hS.inv.posSemidef).inner_nonneg_right _
  have h2 : 0 ≤ ∑ i : κ, (-2 * α * tangentSlope h (ξ i)) *
      (y i - ⟪WithLp.toLp 2 (X i), typeIVarMean h μ S α X y ξ⟫_ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (by linarith [mul_nonneg (by positivity : 0 ≤ 2 * α) (neg_nonneg.mpr (hA i))]) (sq_nonneg _)
  linarith

/-- Strict positivity of `typeIVarRate` whenever `0 < b`. -/
theorem typeIVarRate_pos (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {b α : ℝ} (hb : 0 < b) (hα : 0 ≤ α) (X : Matrix κ ι ℝ) (y : κ → ℝ) {ξ : κ → ℝ}
    (hA : ∀ i, tangentSlope h (ξ i) ≤ 0) : 0 < typeIVarRate h μ S b α X y ξ :=
  lt_of_lt_of_le hb (le_typeIVarRate h μ hS b hα X y hA)

/-- Probability-measure property of the Type I variational posterior `typeIVarPosterior`. -/
theorem isProbabilityMeasure_typeIVarPosterior (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 ≤ α)
    (X : Matrix κ ι ℝ) (y : κ → ℝ) {ξ : κ → ℝ} (hA : ∀ i, tangentSlope h (ξ i) ≤ 0) :
    IsProbabilityMeasure (typeIVarPosterior h μ S a b α X y ξ) := by
  rw [typeIVarPosterior_def]
  exact isProbabilityMeasure_normalGammaMeasure _ (posDef_typeIVarCov h hS hα X hA)
    (typeIVarShape_pos κ ha hα) (typeIVarRate_pos h μ hS hb hα X y hA)

/-- Exact expectation identity identifying `typeIKappa` with the predictive squared-error
second moment `𝔼[τ² (y_i - ⟨x_i, β⟩)²]` under the Type I variational posterior. -/
theorem typeIKappa_eq_integral (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 ≤ α) (X : Matrix κ ι ℝ)
    (y : κ → ℝ) {ξ : κ → ℝ} (hA : ∀ i, tangentSlope h (ξ i) ≤ 0) (i : κ) :
    typeIKappa h μ S a b α X y ξ i =
      ∫ θ, θ.2 * (y i - ⟪WithLp.toLp 2 (X i), θ.1⟫_ℝ) ^ 2 ∂
        (typeIVarPosterior h μ S a b α X y ξ) := by
  rw [typeIVarPosterior_def, typeIKappa_def]
  exact (integral_snd_mul_sq_sub_inner_normalGammaMeasure
    (typeIVarMean h μ S α X y ξ) (posDef_typeIVarCov h hS hα X hA)
    (typeIVarShape_pos κ ha hα) (typeIVarRate_pos h μ hS hb hα X y hA)
    (WithLp.toLp 2 (X i)) (y i)).symm

/-- Strict positivity of `typeIKappa` when row `X i` is nonzero. -/
theorem typeIKappa_pos (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 ≤ α) (X : Matrix κ ι ℝ) (y : κ → ℝ)
    {ξ : κ → ℝ} (hA : ∀ i, tangentSlope h (ξ i) ≤ 0) {i : κ} (hXi : X i ≠ 0) :
    0 < typeIKappa h μ S a b α X y ξ i := by
  rw [typeIKappa_def]
  have hrow : WithLp.toLp 2 (X i) ≠ 0 := fun h0 ↦ hXi (congrArg WithLp.ofLp h0)
  have h1 := posDef_inner_toEuclideanLin_pos (posDef_typeIVarCov h hS hα X hA) hrow
  have h2 : 0 ≤ (typeIVarShape κ a α / typeIVarRate h μ S b α X y ξ) *
      (y i - ⟪WithLp.toLp 2 (X i), typeIVarMean h μ S α X y ξ⟫_ℝ) ^ 2 :=
    mul_nonneg (div_nonneg (typeIVarShape_pos κ ha hα).le
      (typeIVarRate_pos h μ hS hb hα X y hA).le) (sq_nonneg _)
  linarith

/-- Strict positivity of `typeIEmUpdate` when row `X i` is nonzero. -/
theorem typeIEmUpdate_pos (h : ℝ → ℝ) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 ≤ α) (X : Matrix κ ι ℝ) (y : κ → ℝ)
    {ξ : κ → ℝ} (hA : ∀ i, tangentSlope h (ξ i) ≤ 0) {i : κ} (hXi : X i ≠ 0) :
    0 < typeIEmUpdate h μ S a b α X y ξ i := by
  rw [typeIEmUpdate_apply]; exact Real.sqrt_pos.mpr (typeIKappa_pos h μ hS ha hb hα X y hA hXi)

end TypeIConjugate

/-! ### 3. Type II Conjugate Fractional Variational Hyperparameters -/

section TypeIIConjugate

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Variational posterior precision matrix for the Type II (logistic) SSG model. -/
noncomputable def typeIIVarPrecision (S : Matrix ι ι ℝ) (α : ℝ)
    (X : Matrix κ ι ℝ) (bVec ξ : κ → ℝ) : Matrix ι ι ℝ :=
  S⁻¹ - (2 * α) •
    (Xᵀ * Matrix.diagonal (fun i ↦ tangentSlope logisticPotential (ξ i) * bVec i) * X)

/-- Definitional unfolding of `ProbabilityTheory.typeIIVarPrecision`. -/
theorem typeIIVarPrecision_def (S : Matrix ι ι ℝ) (α : ℝ) (X : Matrix κ ι ℝ) (bVec ξ : κ → ℝ) :
    typeIIVarPrecision S α X bVec ξ = S⁻¹ - (2 * α) •
      (Xᵀ * Matrix.diagonal (fun i ↦ tangentSlope logisticPotential (ξ i) * bVec i) * X) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.typeIIVarPrecision`. -/
@[simp]
theorem typeIIVarPrecision_apply (S : Matrix ι ι ℝ) (α : ℝ) (X : Matrix κ ι ℝ)
    (bVec ξ : κ → ℝ) : typeIIVarPrecision S α X bVec ξ = S⁻¹ - (2 * α) •
      (Xᵀ * Matrix.diagonal (fun i ↦ tangentSlope logisticPotential (ξ i) * bVec i) * X) := by
  rfl

/-- Variational posterior covariance matrix `Σ_α = (typeIIVarPrecision S α X bVec ξ)⁻¹`. -/
noncomputable def typeIIVarCov (S : Matrix ι ι ℝ) (α : ℝ)
    (X : Matrix κ ι ℝ) (bVec ξ : κ → ℝ) : Matrix ι ι ℝ :=
  (typeIIVarPrecision S α X bVec ξ)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.typeIIVarCov`. -/
theorem typeIIVarCov_def (S : Matrix ι ι ℝ) (α : ℝ) (X : Matrix κ ι ℝ) (bVec ξ : κ → ℝ) :
    typeIIVarCov S α X bVec ξ = (typeIIVarPrecision S α X bVec ξ)⁻¹ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.typeIIVarCov`. -/
@[simp]
theorem typeIIVarCov_apply (S : Matrix ι ι ℝ) (α : ℝ) (X : Matrix κ ι ℝ) (bVec ξ : κ → ℝ) :
    typeIIVarCov S α X bVec ξ = (typeIIVarPrecision S α X bVec ξ)⁻¹ := by rfl

/-- Variational posterior mean vector for the Type II (logistic) SSG model. -/
noncomputable def typeIIVarMean (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ)
    (X : Matrix κ ι ℝ) (aVec bVec ξ : κ → ℝ) : EuclideanSpace ℝ ι :=
  (typeIIVarCov S α X bVec ξ).toEuclideanLin
    (S⁻¹.toEuclideanLin μ + α • WithLp.toLp 2 (Xᵀ.mulVec (fun i ↦ aVec i - bVec i / 2)))

/-- Definitional unfolding of `ProbabilityTheory.typeIIVarMean`. -/
theorem typeIIVarMean_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ) (X : Matrix κ ι ℝ)
    (aVec bVec ξ : κ → ℝ) : typeIIVarMean μ S α X aVec bVec ξ =
      (typeIIVarCov S α X bVec ξ).toEuclideanLin (S⁻¹.toEuclideanLin μ +
        α • WithLp.toLp 2 (Xᵀ.mulVec (fun i ↦ aVec i - bVec i / 2))) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.typeIIVarMean`. -/
@[simp]
theorem typeIIVarMean_apply (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ)
    (X : Matrix κ ι ℝ) (aVec bVec ξ : κ → ℝ) : typeIIVarMean μ S α X aVec bVec ξ =
      (typeIIVarCov S α X bVec ξ).toEuclideanLin (S⁻¹.toEuclideanLin μ +
        α • WithLp.toLp 2 (Xᵀ.mulVec (fun i ↦ aVec i - bVec i / 2))) := by rfl

/-- Conjugate multivariate Gaussian variational posterior measure for the Type II SSG model. -/
noncomputable def typeIIVarPosterior (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ)
    (X : Matrix κ ι ℝ) (aVec bVec ξ : κ → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (typeIIVarMean μ S α X aVec bVec ξ) (typeIIVarCov S α X bVec ξ)

/-- Definitional unfolding of `ProbabilityTheory.typeIIVarPosterior`. -/
theorem typeIIVarPosterior_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ)
    (X : Matrix κ ι ℝ) (aVec bVec ξ : κ → ℝ) : typeIIVarPosterior μ S α X aVec bVec ξ =
      multivariateGaussian (typeIIVarMean μ S α X aVec bVec ξ) (typeIIVarCov S α X bVec ξ) := by
  rfl

/-- Profile ELBO objective for the Type II (logistic) SSG variational family up to prior
constants. -/
noncomputable def typeIIProfileELBO (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ)
    (X : Matrix κ ι ℝ) (aVec bVec ξ : κ → ℝ) : ℝ :=
  (1 / 2) * ⟪typeIIVarMean μ S α X aVec bVec ξ,
    (typeIIVarPrecision S α X bVec ξ).toEuclideanLin (typeIIVarMean μ S α X aVec bVec ξ)⟫_ℝ +
    (1 / 2) * Real.log (typeIIVarCov S α X bVec ξ).det +
    α * ∑ i : κ, bVec i * tangentIntercept logisticPotential (ξ i)

/-- Definitional unfolding of `ProbabilityTheory.typeIIProfileELBO`. -/
theorem typeIIProfileELBO_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ)
    (X : Matrix κ ι ℝ) (aVec bVec ξ : κ → ℝ) : typeIIProfileELBO μ S α X aVec bVec ξ =
      (1 / 2) * ⟪typeIIVarMean μ S α X aVec bVec ξ, (typeIIVarPrecision S α X bVec ξ).toEuclideanLin
        (typeIIVarMean μ S α X aVec bVec ξ)⟫_ℝ +
        (1 / 2) * Real.log (typeIIVarCov S α X bVec ξ).det +
        α * ∑ i : κ, bVec i * tangentIntercept logisticPotential (ξ i) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.typeIIProfileELBO`. -/
@[simp]
theorem typeIIProfileELBO_apply (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ)
    (X : Matrix κ ι ℝ) (aVec bVec ξ : κ → ℝ) : typeIIProfileELBO μ S α X aVec bVec ξ =
      (1 / 2) * ⟪typeIIVarMean μ S α X aVec bVec ξ, (typeIIVarPrecision S α X bVec ξ).toEuclideanLin
        (typeIIVarMean μ S α X aVec bVec ξ)⟫_ℝ +
        (1 / 2) * Real.log (typeIIVarCov S α X bVec ξ).det +
        α * ∑ i : κ, bVec i * tangentIntercept logisticPotential (ξ i) := by rfl

/-- Expected linear-predictor second moment `κ_i = 𝔼[⟨x_i, β⟩²]` under the Type II
variational posterior. -/
noncomputable def typeIIKappa (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ)
    (X : Matrix κ ι ℝ) (aVec bVec ξ : κ → ℝ) (i : κ) : ℝ :=
  ⟪WithLp.toLp 2 (X i), (typeIIVarCov S α X bVec ξ).toEuclideanLin (WithLp.toLp 2 (X i))⟫_ℝ +
    ⟪WithLp.toLp 2 (X i), typeIIVarMean μ S α X aVec bVec ξ⟫_ℝ ^ 2

/-- Definitional unfolding of `ProbabilityTheory.typeIIKappa`. -/
theorem typeIIKappa_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ) (X : Matrix κ ι ℝ)
    (aVec bVec ξ : κ → ℝ) (i : κ) : typeIIKappa μ S α X aVec bVec ξ i =
      ⟪WithLp.toLp 2 (X i), (typeIIVarCov S α X bVec ξ).toEuclideanLin (WithLp.toLp 2 (X i))⟫_ℝ +
        ⟪WithLp.toLp 2 (X i), typeIIVarMean μ S α X aVec bVec ξ⟫_ℝ ^ 2 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.typeIIKappa`. -/
@[simp]
theorem typeIIKappa_apply (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ) (X : Matrix κ ι ℝ)
    (aVec bVec ξ : κ → ℝ) (i : κ) : typeIIKappa μ S α X aVec bVec ξ i =
      ⟪WithLp.toLp 2 (X i), (typeIIVarCov S α X bVec ξ).toEuclideanLin (WithLp.toLp 2 (X i))⟫_ℝ +
        ⟪WithLp.toLp 2 (X i), typeIIVarMean μ S α X aVec bVec ξ⟫_ℝ ^ 2 := by rfl

/-- EM auxiliary-parameter coordinate update `ξ_i^{new} = √(κ_i)` for the Type II SSG model. -/
noncomputable def typeIIEmUpdate (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ)
    (X : Matrix κ ι ℝ) (aVec bVec ξ : κ → ℝ) : κ → ℝ :=
  fun i ↦ Real.sqrt (typeIIKappa μ S α X aVec bVec ξ i)

/-- Definitional unfolding of `ProbabilityTheory.typeIIEmUpdate`. -/
theorem typeIIEmUpdate_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ) (X : Matrix κ ι ℝ)
    (aVec bVec ξ : κ → ℝ) : typeIIEmUpdate μ S α X aVec bVec ξ =
      fun i ↦ Real.sqrt (typeIIKappa μ S α X aVec bVec ξ i) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.typeIIEmUpdate`. -/
@[simp]
theorem typeIIEmUpdate_apply (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (α : ℝ)
    (X : Matrix κ ι ℝ) (aVec bVec ξ : κ → ℝ) (i : κ) :
    typeIIEmUpdate μ S α X aVec bVec ξ i = Real.sqrt (typeIIKappa μ S α X aVec bVec ξ i) := by rfl

/-- Positive definiteness of the Type II variational posterior precision matrix. -/
theorem posDef_typeIIVarPrecision {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 ≤ α)
    (X : Matrix κ ι ℝ) {bVec ξ : κ → ℝ} (hb : ∀ i, 0 ≤ bVec i)
    (hA : ∀ i, tangentSlope logisticPotential (ξ i) ≤ 0) :
    (typeIIVarPrecision S α X bVec ξ).PosDef := by
  rw [typeIIVarPrecision_def]
  exact posDef_inv_sub_smul_transpose_mul_diagonal_mul hS hα X
    (fun i ↦ mul_nonpos_of_nonpos_of_nonneg (hA i) (hb i))

/-- Positive definiteness of the Type II variational posterior covariance matrix. -/
theorem posDef_typeIIVarCov {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 ≤ α)
    (X : Matrix κ ι ℝ) {bVec ξ : κ → ℝ} (hb : ∀ i, 0 ≤ bVec i)
    (hA : ∀ i, tangentSlope logisticPotential (ξ i) ≤ 0) :
    (typeIIVarCov S α X bVec ξ).PosDef := by
  rw [typeIIVarCov_def]
  exact (posDef_typeIIVarPrecision hS hα X hb hA).inv

/-- Probability-measure property of the Type II variational posterior `typeIIVarPosterior`. -/
theorem isProbabilityMeasure_typeIIVarPosterior (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 ≤ α) (X : Matrix κ ι ℝ)
    (aVec : κ → ℝ) {bVec ξ : κ → ℝ} (hb : ∀ i, 0 ≤ bVec i)
    (hA : ∀ i, tangentSlope logisticPotential (ξ i) ≤ 0) :
    IsProbabilityMeasure (typeIIVarPosterior μ S α X aVec bVec ξ) := by
  rw [typeIIVarPosterior_def]
  have hcov := (posDef_typeIIVarCov hS hα X hb hA).posSemidef
  infer_instance

/-- Exact expectation identity identifying `typeIIKappa` with `𝔼[⟨x_i, β⟩²]` under the
Type II variational posterior. -/
theorem typeIIKappa_eq_integral (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : ℝ} (hα : 0 ≤ α) (X : Matrix κ ι ℝ) (aVec : κ → ℝ) {bVec ξ : κ → ℝ}
    (hb : ∀ i, 0 ≤ bVec i) (hA : ∀ i, tangentSlope logisticPotential (ξ i) ≤ 0) (i : κ) :
    typeIIKappa μ S α X aVec bVec ξ i =
      ∫ β, ⟪WithLp.toLp 2 (X i), β⟫_ℝ ^ 2 ∂(typeIIVarPosterior μ S α X aVec bVec ξ) := by
  rw [typeIIVarPosterior_def, typeIIKappa_def]
  exact integral_inner_sq_multivariateGaussian (typeIIVarMean μ S α X aVec bVec ξ)
    (posDef_typeIIVarCov hS hα X hb hA).posSemidef (WithLp.toLp 2 (X i))

/-- Strict positivity of `typeIIKappa` when row `X i` is nonzero. -/
theorem typeIIKappa_pos (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : ℝ} (hα : 0 ≤ α) (X : Matrix κ ι ℝ) (aVec : κ → ℝ) {bVec ξ : κ → ℝ}
    (hb : ∀ i, 0 ≤ bVec i) (hA : ∀ i, tangentSlope logisticPotential (ξ i) ≤ 0)
    {i : κ} (hXi : X i ≠ 0) :
    0 < typeIIKappa μ S α X aVec bVec ξ i := by
  rw [typeIIKappa_def]
  have hrow : WithLp.toLp 2 (X i) ≠ 0 := fun h0 ↦ hXi (congrArg WithLp.ofLp h0)
  have h1 := posDef_inner_toEuclideanLin_pos (posDef_typeIIVarCov hS hα X hb hA) hrow
  linarith [sq_nonneg ⟪WithLp.toLp 2 (X i), typeIIVarMean μ S α X aVec bVec ξ⟫_ℝ]

/-- Strict positivity of `typeIIEmUpdate` when row `X i` is nonzero. -/
theorem typeIIEmUpdate_pos (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : ℝ} (hα : 0 ≤ α) (X : Matrix κ ι ℝ) (aVec : κ → ℝ) {bVec ξ : κ → ℝ}
    (hb : ∀ i, 0 ≤ bVec i) (hA : ∀ i, tangentSlope logisticPotential (ξ i) ≤ 0)
    {i : κ} (hXi : X i ≠ 0) :
    0 < typeIIEmUpdate μ S α X aVec bVec ξ i := by
  rw [typeIIEmUpdate_apply]
  exact Real.sqrt_pos.mpr (typeIIKappa_pos μ hS hα X aVec hb hA hXi)

end TypeIIConjugate

/-! ### 4. Non-degenerate Concrete Positive & Negative Witnesses -/

section Witnesses

/-- Concrete non-degenerate positive witness on `Fin 2` for the Type I Student-$t$ (`ν = 5`)
conjugate variational update. -/
theorem exists_typeI_conjugate_nontrivial_witness :
    ∃ (h : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ)
      (a b α : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) (y ξ : Fin 2 → ℝ),
      HasNonzeroRows X ∧ (typeIVarCov h S α X ξ).PosDef ∧
      0 < typeIVarRate h μ S b α X y ξ ∧
      IsProbabilityMeasure (typeIVarPosterior h μ S a b α X y ξ) ∧
      ∀ i : Fin 2, 0 < typeIEmUpdate h μ S a b α X y ξ i := by
  let h : ℝ → ℝ := studentTPotential 5
  let ξ : Fin 2 → ℝ := ![1, 1]
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have ha : (0 : ℝ) < 4 := by norm_num
  have hb : (0 : ℝ) < 2 := by norm_num
  have hα : (0 : ℝ) ≤ 1 := by norm_num
  have hrows : HasNonzeroRows (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun i h0 ↦ by
    have hii := congrArg (fun r ↦ r i) h0
    fin_cases i <;> simp at hii
  have hreg : IsRegularSuperGaussianPotential h := isRegularSuperGaussianPotential_studentT_five
  have hA : ∀ i : Fin 2, tangentSlope h (ξ i) ≤ 0 := fun i ↦ by
    refine tangentSlope_nonpos hreg.antitoneOn ?_
    have hxi : ξ i ^ 2 ∈ Ioi (0 : ℝ) := by fin_cases i <;> norm_num [ξ]
    exact ((hreg.contDiffOn (ξ i ^ 2) hxi).differentiableWithinAt (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hxi)
  exact ⟨h, 0, 1, 4, 2, 1, 1, ![1, 2], ξ, hrows,
    posDef_typeIVarCov h hS hα 1 hA, typeIVarRate_pos h 0 hS hb hα 1 ![1, 2] hA,
    isProbabilityMeasure_typeIVarPosterior h 0 hS ha hb hα 1 ![1, 2] hA,
    fun i ↦ typeIEmUpdate_pos h 0 hS ha hb hα 1 ![1, 2] hA (hrows i)⟩

/-- Negative witness: the `Fin 2 × Fin 2` zero matrix violates `HasNonzeroRows`. -/
theorem not_hasNonzeroRows_zero_matrix :
    ¬ HasNonzeroRows (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [hasNonzeroRows_iff]
  push Not
  exact ⟨0, rfl⟩

end Witnesses

end ProbabilityTheory

end
