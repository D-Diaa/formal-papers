/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Moments.Covariance

/-!
# Centered Quadratic Functions on Euclidean Space and Gaussian `L¹` Expectations

Centered quadratic functionals on `EuclideanSpace ℝ ι`, parameter uniqueness, Fréchet derivatives
and Hilbert-space gradients, exact characterizations of convexity and global nonnegativity via
positive-semidefiniteness and the Hermitian Moore–Penrose pseudoinverse, global minimizer affine
subspaces, and expectations and `L¹` seminorms under multivariate and isotropic Gaussian measures.

## Main declarations

* `PaperLib.Optimization.quadraticFun`, `PaperLib.Optimization.IsQuadraticFun`,
  `PaperLib.Optimization.isQuadraticFun_quadraticFun`,
  `PaperLib.Optimization.isQuadraticFun_iff_exists_quadraticFun`,
  `PaperLib.Optimization.quadraticFun_eq_iff`, `PaperLib.Optimization.eq_of_quadraticFun_eq`:
  centered quadratic functionals, equivalence with uncentered symmetric quadratic forms around any
  reference point `z₀`, and uniqueness of symmetric parameters `(A, g, c₀)`.
* `PaperLib.Optimization.hasFDerivAt_quadraticFun_symmPart`,
  `PaperLib.Optimization.hasFDerivAt_quadraticFun`,
  `PaperLib.Optimization.hasGradientAt_quadraticFun`,
  `PaperLib.Optimization.fderiv_quadraticFun`, `PaperLib.Optimization.gradient_quadraticFun`,
  `PaperLib.Optimization.fderiv_quadraticFun_self`,
  `PaperLib.Optimization.gradient_quadraticFun_self`:
  Fréchet derivatives and gradients on `EuclideanSpace ℝ ι` and evaluation at the center `z₀`.
* `PaperLib.Optimization.convexOn_univ_quadraticFun_iff`,
  `PaperLib.Optimization.quadraticFun_eq_completed_square`,
  `PaperLib.Optimization.isLeast_range_half_inner_sub_inner`,
  `PaperLib.Optimization.setOf_isMinOn_half_inner_sub_inner_eq`,
  `PaperLib.Optimization.forall_nonneg_quadraticFun_iff`,
  `PaperLib.Optimization.convexOn_univ_of_isQuadraticFun_of_nonneg`:
  convexity characterization, pseudoinverse completion of the square, global minimum value and
  minimizer affine subspace, and characterization of global nonnegativity.
* `PaperLib.Optimization.isotropicGaussian`,
  `PaperLib.Optimization.integrable_quadraticFun_multivariateGaussian`,
  `PaperLib.Optimization.integrable_quadraticFun_isotropicGaussian`,
  `PaperLib.Optimization.integral_quadraticFun_multivariateGaussian`,
  `PaperLib.Optimization.integral_quadraticFun_isotropicGaussian`,
  `PaperLib.Optimization.integral_abs_eq_of_quadraticFun_nonneg`,
  `PaperLib.Optimization.toReal_eLpNorm_one_eq_of_quadraticFun_nonneg`:
  isotropic Gaussian measure `𝓝(z₀, α² I)`, Bochner integrability, exact quadratic expectation,
  and `L¹` norm of nonnegative quadratics.
* `PaperLib.Optimization.two_mul_mul_le_sq_mul_add_div`,
  `PaperLib.Optimization.sq_mul_add_div_eq_two_mul_mul_iff`,
  `PaperLib.Optimization.setOf_isMinOn_Ioi_sq_mul_add_div_eq`:
  scalar trade-off `α² λ + r² / λ` on `(0, ∞)`.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Set WithLp
open scoped ENNReal Gradient InnerProductSpace MatrixOrder Topology

namespace PaperLib.Optimization

/-! ### Section 1: Centered quadratic functions, derivatives, convexity, and nonnegativity -/

section QuadraticFunctions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Centered quadratic functional on `EuclideanSpace ℝ ι` around `z₀` with curvature matrix `A`,
negative-gradient slope `g`, and center value `c₀`:
`z ↦ (1 / 2) * ⟪z - z₀, A (z - z₀)⟫_ℝ - ⟪g, z - z₀⟫_ℝ + c₀`. -/
def quadraticFun (A : Matrix ι ι ℝ) (z₀ g : EuclideanSpace ℝ ι) (c₀ : ℝ)
    (z : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪z - z₀, A.toEuclideanLin (z - z₀)⟫_ℝ - ⟪g, z - z₀⟫_ℝ + c₀

theorem quadraticFun_def (A : Matrix ι ι ℝ) (z₀ g : EuclideanSpace ℝ ι) (c₀ : ℝ) :
    quadraticFun A z₀ g c₀ =
      fun z ↦ (1 / 2 : ℝ) * ⟪z - z₀, A.toEuclideanLin (z - z₀)⟫_ℝ - ⟪g, z - z₀⟫_ℝ + c₀ := by
  rfl

@[simp, grind =]
theorem quadraticFun_apply (A : Matrix ι ι ℝ) (z₀ g : EuclideanSpace ℝ ι) (c₀ : ℝ)
    (z : EuclideanSpace ℝ ι) :
    quadraticFun A z₀ g c₀ z =
      (1 / 2 : ℝ) * ⟪z - z₀, A.toEuclideanLin (z - z₀)⟫_ℝ - ⟪g, z - z₀⟫_ℝ + c₀ := by
  rfl

@[grind =]
theorem quadraticFun_self (A : Matrix ι ι ℝ) (z₀ g : EuclideanSpace ℝ ι) (c₀ : ℝ) :
    quadraticFun A z₀ g c₀ z₀ = c₀ := by
  simp

theorem quadraticFun_add_right (A : Matrix ι ι ℝ) (z₀ g : EuclideanSpace ℝ ι) (c₀ : ℝ)
    (u : EuclideanSpace ℝ ι) :
    quadraticFun A z₀ g c₀ (z₀ + u) =
      (1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ - ⟪g, u⟫_ℝ + c₀ := by
  simp

/-- Predicate asserting that `q : EuclideanSpace ℝ ι → ℝ` is a quadratic function, i.e., admits a
symmetric matrix `A`, linear vector `b`, and constant `c` with
`q z = (1 / 2) * ⟪z, A z⟫_ℝ + ⟪b, z⟫_ℝ + c` for all `z`. -/
def IsQuadraticFun (q : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∃ (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ),
    A.IsSymm ∧ ∀ z, q z = (1 / 2 : ℝ) * ⟪z, A.toEuclideanLin z⟫_ℝ + ⟪b, z⟫_ℝ + c

theorem isQuadraticFun_def (q : EuclideanSpace ℝ ι → ℝ) :
    IsQuadraticFun q =
      ∃ (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ),
        A.IsSymm ∧ ∀ z, q z = (1 / 2 : ℝ) * ⟪z, A.toEuclideanLin z⟫_ℝ + ⟪b, z⟫_ℝ + c := by
  rfl

theorem isQuadraticFun_iff {q : EuclideanSpace ℝ ι → ℝ} :
    IsQuadraticFun q ↔
      ∃ (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ),
        A.IsSymm ∧ ∀ z, q z = (1 / 2 : ℝ) * ⟪z, A.toEuclideanLin z⟫_ℝ + ⟪b, z⟫_ℝ + c := Iff.rfl

private lemma inner_transpose_toEuclideanLin (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ = ⟪A.toEuclideanLin x, y⟫_ℝ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  rw [hadj, LinearMap.adjoint_inner_right]

private lemma isSymmetric_toEuclideanLin_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A.toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA)

private lemma inner_toEuclideanLin_comm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪y, A.toEuclideanLin x⟫_ℝ := by
  rw [← isSymmetric_toEuclideanLin_of_isSymm hA x y, real_inner_comm]

private lemma inner_toEuclideanLin_add_self {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x + y, A.toEuclideanLin (x + y)⟫_ℝ =
      ⟪x, A.toEuclideanLin x⟫_ℝ + 2 * ⟪x, A.toEuclideanLin y⟫_ℝ +
        ⟪y, A.toEuclideanLin y⟫_ℝ := by
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, inner_toEuclideanLin_comm hA y x]
  ring

private lemma inner_toEuclideanLin_sub_self {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ =
      ⟪x, A.toEuclideanLin x⟫_ℝ - 2 * ⟪x, A.toEuclideanLin y⟫_ℝ +
        ⟪y, A.toEuclideanLin y⟫_ℝ := by
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, inner_toEuclideanLin_comm hA y x]
  ring

private lemma inner_symmPart_toEuclideanLin_self (A : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    ⟪u, ((1 / 2 : ℝ) • (A + Aᵀ)).toEuclideanLin u⟫_ℝ = ⟪u, A.toEuclideanLin u⟫_ℝ := by
  rw [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_right,
    inner_add_right, inner_transpose_toEuclideanLin, real_inner_comm (A.toEuclideanLin u) u]
  ring

/-- Every centered functional `quadraticFun A z₀ g c₀` is a quadratic function (symmetrizing `A`
via `(1 / 2) • (A + Aᵀ)` when `A` is not already symmetric). -/
theorem isQuadraticFun_quadraticFun (A : Matrix ι ι ℝ) (z₀ g : EuclideanSpace ℝ ι) (c₀ : ℝ) :
    IsQuadraticFun (quadraticFun A z₀ g c₀) := by
  let S : Matrix ι ι ℝ := (1 / 2 : ℝ) • (A + Aᵀ)
  have hS : S.IsSymm := by
    simp only [S, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_transpose, add_comm]
  refine ⟨S, -S.toEuclideanLin z₀ - g,
    (1 / 2 : ℝ) * ⟪z₀, S.toEuclideanLin z₀⟫_ℝ + ⟪g, z₀⟫_ℝ + c₀, hS, fun z ↦ ?_⟩
  rw [quadraticFun_apply, ← inner_symmPart_toEuclideanLin_self A (z - z₀),
    inner_toEuclideanLin_sub_self hS z z₀, inner_sub_right g z z₀, inner_sub_left, inner_neg_left,
    real_inner_comm (S.toEuclideanLin z₀) z]
  ring

/-- Equivalence between `IsQuadraticFun q` and the centered representation `quadraticFun A z₀ g c₀`
around any reference point `z₀`. -/
theorem isQuadraticFun_iff_exists_quadraticFun (z₀ : EuclideanSpace ℝ ι)
    {q : EuclideanSpace ℝ ι → ℝ} :
    IsQuadraticFun q ↔
      ∃ (A : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) (c₀ : ℝ),
        A.IsSymm ∧ q = quadraticFun A z₀ g c₀ := by
  refine ⟨fun ⟨A, b, c, hA, hq⟩ ↦ ?_, fun ⟨A, g, c₀, _, hq⟩ ↦ hq ▸ isQuadraticFun_quadraticFun ..⟩
  refine ⟨A, -(A.toEuclideanLin z₀ + b),
    (1 / 2 : ℝ) * ⟪z₀, A.toEuclideanLin z₀⟫_ℝ + ⟪b, z₀⟫_ℝ + c, hA, funext fun z ↦ ?_⟩
  rw [hq z, quadraticFun_apply]
  have hz : z = (z - z₀) + z₀ := (sub_add_cancel z z₀).symm
  conv_lhs => rw [hz]
  rw [inner_toEuclideanLin_add_self hA (z - z₀) z₀, inner_add_right, inner_neg_left,
    inner_add_left, real_inner_comm (A.toEuclideanLin z₀) (z - z₀)]
  ring

/-- Uniqueness of symmetric centered quadratic parameters: two symmetric matrices, slope vectors,
and center offsets define the same `quadraticFun` around `z₀` if and only if all three coincide. -/
theorem quadraticFun_eq_iff {A₁ A₂ : Matrix ι ι ℝ} {z₀ g₁ g₂ : EuclideanSpace ℝ ι} {c₁ c₂ : ℝ}
    (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm) :
    quadraticFun A₁ z₀ g₁ c₁ = quadraticFun A₂ z₀ g₂ c₂ ↔ A₁ = A₂ ∧ g₁ = g₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl, rfl⟩ ↦ rfl⟩
  have hc : c₁ = c₂ := by
    simpa only [quadraticFun_self] using congrFun h z₀
  subst hc
  have hg : g₁ = g₂ := by
    refine ext_inner_right ℝ fun u ↦ ?_
    have hp := congrFun h (z₀ + u)
    have hm := congrFun h (z₀ + (-u))
    simp only [quadraticFun_add_right, map_neg, inner_neg_left, inner_neg_right, neg_neg] at hp hm
    linarith
  subst hg
  refine ⟨?_, rfl, rfl⟩
  have hq (u : EuclideanSpace ℝ ι) : ⟪u, (A₁ - A₂).toEuclideanLin u⟫_ℝ = 0 := by
    have hp := congrFun h (z₀ + u)
    simp only [quadraticFun_add_right] at hp
    rw [map_sub, LinearMap.sub_apply, inner_sub_right]
    linarith
  apply sub_eq_zero.mp
  apply Matrix.toEuclideanLin.injective
  rw [map_zero]
  refine LinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
  have hpol := hq (x + y)
  rw [inner_toEuclideanLin_add_self (hA₁.sub hA₂) x y, hq x, hq y] at hpol
  rw [LinearMap.zero_apply, inner_zero_right]
  linarith

/-- Parameter uniqueness for `quadraticFun` with symmetric curvature matrices. -/
theorem eq_of_quadraticFun_eq {A₁ A₂ : Matrix ι ι ℝ} {z₀ g₁ g₂ : EuclideanSpace ℝ ι} {c₁ c₂ : ℝ}
    (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (h : quadraticFun A₁ z₀ g₁ c₁ = quadraticFun A₂ z₀ g₂ c₂) :
    A₁ = A₂ ∧ g₁ = g₂ ∧ c₁ = c₂ :=
  (quadraticFun_eq_iff hA₁ hA₂).mp h

/-- Fréchet derivative of `quadraticFun A z₀ g c₀` at any `z` for arbitrary (not necessarily
symmetric) `A`, expressed via the symmetrized matrix `(1 / 2) • (A + Aᵀ)`. -/
theorem hasFDerivAt_quadraticFun_symmPart (A : Matrix ι ι ℝ) (z₀ g : EuclideanSpace ℝ ι) (c₀ : ℝ)
    (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (quadraticFun A z₀ g c₀)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        (((1 / 2 : ℝ) • (A + Aᵀ)).toEuclideanLin (z - z₀) - g)) z := by
  let S : Matrix ι ι ℝ := (1 / 2 : ℝ) • (A + Aᵀ)
  have hS : S.IsSymm := by
    simp only [S, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_transpose, add_comm]
  have hsym := isSymmetric_toEuclideanLin_of_isSymm hS
  have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ w - z₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) z :=
    (hasFDerivAt_id z).sub_const z₀
  have hSsub : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ S.toEuclideanLin (w - z₀))
      (toEuclideanCLM (𝕜 := ℝ) S) z := by
    have hc := (toEuclideanCLM (𝕜 := ℝ) S).hasFDerivAt.comp z hsub
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, toEuclideanCLM_apply] using hc
  have hquad : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ ⟪w - z₀, A.toEuclideanLin (w - z₀)⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        ((2 : ℝ) • S.toEuclideanLin (z - z₀))) z := by
    have heq : (fun w : EuclideanSpace ℝ ι ↦ ⟪w - z₀, A.toEuclideanLin (w - z₀)⟫_ℝ) =
        fun w ↦ ⟪w - z₀, S.toEuclideanLin (w - z₀)⟫_ℝ :=
      funext fun w ↦ (inner_symmPart_toEuclideanLin_self A (w - z₀)).symm
    rw [heq]
    refine (hsub.inner ℝ hSsub).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, toEuclideanCLM_apply,
      InnerProductSpace.toDual_apply_apply, inner_smul_left, conj_trivial]
    rw [(hsym (z - z₀) v).symm, real_inner_comm v (S.toEuclideanLin (z - z₀))]
    ring
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ ⟪g, w - z₀⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g) z := by
    have hc := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g).hasFDerivAt.comp z hsub
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id,
      InnerProductSpace.toDual_apply_apply] using hc
  refine (((hquad.const_mul (1 / 2 : ℝ)).sub hlin).add_const c₀).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_sub_left, inner_smul_left,
    conj_trivial]
  ring

/-- Fréchet derivative of `quadraticFun A z₀ g c₀` at `z` when `A` is symmetric. -/
theorem hasFDerivAt_quadraticFun {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (z₀ g : EuclideanSpace ℝ ι) (c₀ : ℝ) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (quadraticFun A z₀ g c₀)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (A.toEuclideanLin (z - z₀) - g)) z := by
  have hS : (1 / 2 : ℝ) • (A + Aᵀ) = A := by rw [hA.eq, ← two_smul ℝ A, smul_smul]; norm_num
  simpa only [hS] using hasFDerivAt_quadraticFun_symmPart A z₀ g c₀ z

/-- Hilbert-space gradient `HasGradientAt` of `quadraticFun A z₀ g c₀` at `z` when `A` is
symmetric. -/
theorem hasGradientAt_quadraticFun {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (z₀ g : EuclideanSpace ℝ ι) (c₀ : ℝ) (z : EuclideanSpace ℝ ι) :
    HasGradientAt (quadraticFun A z₀ g c₀) (A.toEuclideanLin (z - z₀) - g) z :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_quadraticFun hA z₀ g c₀ z)

/-- Formula for `fderiv ℝ (quadraticFun A z₀ g c₀) z` when `A` is symmetric. -/
theorem fderiv_quadraticFun {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (z₀ g : EuclideanSpace ℝ ι) (c₀ : ℝ) (z : EuclideanSpace ℝ ι) :
    fderiv ℝ (quadraticFun A z₀ g c₀) z =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (A.toEuclideanLin (z - z₀) - g) :=
  (hasFDerivAt_quadraticFun hA z₀ g c₀ z).fderiv

/-- Formula for `gradient (quadraticFun A z₀ g c₀) z` when `A` is symmetric. -/
theorem gradient_quadraticFun {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (z₀ g : EuclideanSpace ℝ ι) (c₀ : ℝ) (z : EuclideanSpace ℝ ι) :
    gradient (quadraticFun A z₀ g c₀) z = A.toEuclideanLin (z - z₀) - g :=
  (hasGradientAt_quadraticFun hA z₀ g c₀ z).gradient

/-- At the expansion center `z₀`, the Fréchet derivative of `quadraticFun A z₀ g c₀` equals the
Riesz dual of `-g` unconditionally for every matrix `A`. -/
@[simp, grind =]
theorem fderiv_quadraticFun_self (A : Matrix ι ι ℝ) (z₀ g : EuclideanSpace ℝ ι) (c₀ : ℝ) :
    fderiv ℝ (quadraticFun A z₀ g c₀) z₀ =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (-g) := by
  simpa only [sub_self, map_zero, zero_sub] using
    (hasFDerivAt_quadraticFun_symmPart A z₀ g c₀ z₀).fderiv

/-- At the expansion center `z₀`, the gradient of `quadraticFun A z₀ g c₀` equals `-g`
unconditionally for every matrix `A`. -/
@[simp, grind =]
theorem gradient_quadraticFun_self (A : Matrix ι ι ℝ) (z₀ g : EuclideanSpace ℝ ι) (c₀ : ℝ) :
    gradient (quadraticFun A z₀ g c₀) z₀ = -g := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective
  rw [toDual_gradient, fderiv_quadraticFun_self]

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec (A : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin u⟫_ℝ = star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, star_trivial, mul_comm]

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (u : EuclideanSpace ℝ ι) : 0 ≤ ⟪u, A.toEuclideanLin u⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]; exact hA.dotProduct_mulVec_nonneg u.ofLp

private lemma inner_toEuclideanLin_eq_zero_iff_mem_ker {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (u : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin u⟫_ℝ = 0 ↔ u ∈ LinearMap.ker A.toEuclideanLin := by
  have hsqrt_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hfac : A.toEuclideanLin u =
      (CFC.sqrt A).toEuclideanLin ((CFC.sqrt A).toEuclideanLin u) := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self A hA.nonneg]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hnorm : ⟪u, A.toEuclideanLin u⟫_ℝ = ‖(CFC.sqrt A).toEuclideanLin u‖ ^ 2 := by
    rw [hfac, ← hsqrt_sym u ((CFC.sqrt A).toEuclideanLin u), real_inner_self_eq_norm_sq]
  rw [hnorm, sq_eq_zero_iff, norm_eq_zero, LinearMap.mem_ker]
  refine ⟨fun h ↦ by rw [hfac, h, map_zero], fun h ↦ ?_⟩
  rw [← norm_eq_zero, ← sq_eq_zero_iff, ← hnorm, h, inner_zero_right]

/-- For a symmetric matrix `A`, `quadraticFun A z₀ g c₀` is convex on `Set.univ` if and only if
`A` is positive semidefinite. -/
theorem convexOn_univ_quadraticFun_iff {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {z₀ g : EuclideanSpace ℝ ι} {c₀ : ℝ} :
    ConvexOn ℝ Set.univ (quadraticFun A z₀ g c₀) ↔ A.PosSemidef := by
  have hident (x y : EuclideanSpace ℝ ι) (a b : ℝ) (hab : a + b = 1) :
      a * quadraticFun A z₀ g c₀ x + b * quadraticFun A z₀ g c₀ y -
          quadraticFun A z₀ g c₀ (a • x + b • y) =
        (1 / 2 : ℝ) * a * b * ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ := by
    set u := x - z₀; set v := y - z₀
    have hxy : x - y = u - v := by simp only [u, v]; abel
    have hcomb : a • x + b • y - z₀ = a • u + b • v := by
      calc a • x + b • y - z₀ = a • x + b • y - (a + b) • z₀ := by rw [hab, one_smul]
        _ = a • (x - z₀) + b • (y - z₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hb_eq : b = 1 - a := by linarith
    have h1 := inner_toEuclideanLin_add_self hA (a • u) (b • v)
    simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial] at h1
    have h2 := inner_toEuclideanLin_sub_self hA u v
    rw [quadraticFun_apply, quadraticFun_apply, quadraticFun_apply, hcomb, hxy]
    change a * ((1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ - ⟪g, u⟫_ℝ + c₀) +
        b * ((1 / 2 : ℝ) * ⟪v, A.toEuclideanLin v⟫_ℝ - ⟪g, v⟫_ℝ + c₀) -
        ((1 / 2 : ℝ) * ⟪a • u + b • v, A.toEuclideanLin (a • u + b • v)⟫_ℝ -
          ⟪g, a • u + b • v⟫_ℝ + c₀) =
      (1 / 2 : ℝ) * a * b * ⟪u - v, A.toEuclideanLin (u - v)⟫_ℝ
    rw [h1, h2, inner_add_right, inner_smul_right, inner_smul_right, hb_eq]; ring
  refine ⟨fun hconv ↦ ?_, fun hpsd ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hA) fun w ↦ ?_
    let uw : EuclideanSpace ℝ ι := toLp 2 w
    have hineq := hconv.2 (mem_univ (z₀ + uw)) (mem_univ z₀)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hineq
    have hid := hident (z₀ + uw) z₀ (1 / 2) (1 / 2) (by norm_num)
    rw [add_sub_cancel_left, inner_toEuclideanLin_eq_dotProduct_mulVec] at hid
    change 0 ≤ star uw.ofLp ⬝ᵥ (A *ᵥ uw.ofLp); linarith
  · have hid := hident x y a b hab
    have hnn : 0 ≤ (1 / 2 : ℝ) * a * b * ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hb)
        (inner_toEuclideanLin_nonneg_of_posSemidef hpsd (x - y))
    simp only [smul_eq_mul]; linarith

/-- Completion-of-the-square identity for `quadraticFun A z₀ g c₀` when `A` is symmetric and
`g ∈ LinearMap.range A.toEuclideanLin`. -/
theorem quadraticFun_eq_completed_square {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {g : EuclideanSpace ℝ ι} (hg : g ∈ LinearMap.range A.toEuclideanLin)
    (z₀ : EuclideanSpace ℝ ι) (c₀ : ℝ) (z : EuclideanSpace ℝ ι) :
    quadraticFun A z₀ g c₀ z =
      (1 / 2 : ℝ) *
          ⟪z - (z₀ + A.hermitianPseudoInverse.toEuclideanLin g),
            A.toEuclideanLin (z - (z₀ + A.hermitianPseudoInverse.toEuclideanLin g))⟫_ℝ +
        (c₀ - (1 / 2 : ℝ) * ⟪g, A.hermitianPseudoInverse.toEuclideanLin g⟫_ℝ) := by
  have hAh : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  set w := A.hermitianPseudoInverse.toEuclideanLin g; set d := z - (z₀ + w)
  have hAw : A.toEuclideanLin w = g := by
    have hproj := (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hAh g).mpr hg
    simpa only [Matrix.hermitianRangeProj_def, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply] using hproj
  rw [quadraticFun_apply, show z - z₀ = d + w by simp only [d]; abel,
    inner_toEuclideanLin_add_self hA d w, hAw, inner_add_right, real_inner_comm d g,
    real_inner_comm w g]; ring

private lemma half_inner_sub_inner_eq_completed_square {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {g : EuclideanSpace ℝ ι} (hg : g ∈ LinearMap.range A.toEuclideanLin)
    (z₀ z : EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * ⟪z - z₀, A.toEuclideanLin (z - z₀)⟫_ℝ - ⟪g, z⟫_ℝ =
      (1 / 2 : ℝ) *
          ⟪z - (z₀ + A.hermitianPseudoInverse.toEuclideanLin g),
            A.toEuclideanLin (z - (z₀ + A.hermitianPseudoInverse.toEuclideanLin g))⟫_ℝ -
        ((1 / 2 : ℝ) * ⟪g, A.hermitianPseudoInverse.toEuclideanLin g⟫_ℝ + ⟪z₀, g⟫_ℝ) := by
  have hq := quadraticFun_eq_completed_square hA hg z₀ (-⟪z₀, g⟫_ℝ) z
  rw [quadraticFun_apply] at hq
  have hz : ⟪g, z⟫_ℝ = ⟪g, z - z₀⟫_ℝ + ⟪z₀, g⟫_ℝ := by
    conv_lhs => rw [show z = (z - z₀) + z₀ by abel]
    rw [inner_add_right, real_inner_comm g z₀]
  linarith

/-- When `A` is positive semidefinite and `g ∈ LinearMap.range A.toEuclideanLin`, the global
minimum value of `z ↦ (1 / 2) * ⟪z - z₀, A (z - z₀)⟫_ℝ - ⟪g, z⟫_ℝ` is
`-((1 / 2) * ⟪g, A⁺ g⟫_ℝ + ⟪z₀, g⟫_ℝ)`. -/
theorem isLeast_range_half_inner_sub_inner {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {g : EuclideanSpace ℝ ι} (hg : g ∈ LinearMap.range A.toEuclideanLin)
    (z₀ : EuclideanSpace ℝ ι) :
    IsLeast
      (Set.range fun z : EuclideanSpace ℝ ι ↦
        (1 / 2 : ℝ) * ⟪z - z₀, A.toEuclideanLin (z - z₀)⟫_ℝ - ⟪g, z⟫_ℝ)
      (-((1 / 2 : ℝ) * ⟪g, A.hermitianPseudoInverse.toEuclideanLin g⟫_ℝ + ⟪z₀, g⟫_ℝ)) := by
  have hAs : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  refine ⟨⟨z₀ + A.hermitianPseudoInverse.toEuclideanLin g, ?_⟩, ?_⟩
  · dsimp only; rw [half_inner_sub_inner_eq_completed_square hAs hg]; simp
  · rintro _ ⟨z, rfl⟩; dsimp only; rw [half_inner_sub_inner_eq_completed_square hAs hg]
    linarith [inner_toEuclideanLin_nonneg_of_posSemidef hA
      (z - (z₀ + A.hermitianPseudoInverse.toEuclideanLin g))]

/-- When `A` is positive semidefinite and `g ∈ LinearMap.range A.toEuclideanLin`, the set of global
minimizers of `z ↦ (1 / 2) * ⟪z - z₀, A (z - z₀)⟫_ℝ - ⟪g, z⟫_ℝ` is the affine subspace
`{z₀ + A⁺ g + u | u ∈ LinearMap.ker A.toEuclideanLin}`. -/
theorem setOf_isMinOn_half_inner_sub_inner_eq {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {g : EuclideanSpace ℝ ι} (hg : g ∈ LinearMap.range A.toEuclideanLin)
    (z₀ : EuclideanSpace ℝ ι) :
    {z : EuclideanSpace ℝ ι |
        IsMinOn (fun w ↦ (1 / 2 : ℝ) * ⟪w - z₀, A.toEuclideanLin (w - z₀)⟫_ℝ - ⟪g, w⟫_ℝ)
          Set.univ z} =
      {z₀ + A.hermitianPseudoInverse.toEuclideanLin g + u |
        u ∈ LinearMap.ker A.toEuclideanLin} := by
  have hAs : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  set z_star := z₀ + A.hermitianPseudoInverse.toEuclideanLin g
  ext z
  simp only [Set.mem_ofPred_eq, IsMinOn, IsMinFilter, eventually_principal, mem_univ, true_implies]
  constructor
  · intro hmin
    have hm := hmin z_star
    rw [half_inner_sub_inner_eq_completed_square hAs hg z₀ z,
      half_inner_sub_inner_eq_completed_square hAs hg z₀ z_star] at hm
    simp only [z_star, sub_self, map_zero, inner_zero_right, mul_zero, zero_sub] at hm
    have hzero : ⟪z - z_star, A.toEuclideanLin (z - z_star)⟫_ℝ = 0 :=
      le_antisymm (by linarith) (inner_toEuclideanLin_nonneg_of_posSemidef hA (z - z_star))
    exact ⟨z - z_star, (inner_toEuclideanLin_eq_zero_iff_mem_ker hA _).mp hzero, by abel⟩
  · rintro ⟨u, hu, rfl⟩ w
    rw [half_inner_sub_inner_eq_completed_square hAs hg z₀ (z_star + u),
      half_inner_sub_inner_eq_completed_square hAs hg z₀ w, add_sub_cancel_left,
      LinearMap.mem_ker.mp hu, inner_zero_right]
    linarith [inner_toEuclideanLin_nonneg_of_posSemidef hA (w - z_star)]

/-- Exact characterization of global nonnegativity for a symmetric centered quadratic function:
`∀ z, 0 ≤ quadraticFun A z₀ g c₀ z` holds if and only if `A` is positive semidefinite,
`g ∈ LinearMap.range A.toEuclideanLin`, and `(1 / 2) * ⟪g, A⁺ g⟫_ℝ ≤ c₀`. -/
theorem forall_nonneg_quadraticFun_iff {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {z₀ g : EuclideanSpace ℝ ι} {c₀ : ℝ} :
    (∀ z, 0 ≤ quadraticFun A z₀ g c₀ z) ↔
      A.PosSemidef ∧ g ∈ LinearMap.range A.toEuclideanLin ∧
        (1 / 2 : ℝ) * ⟪g, A.hermitianPseudoInverse.toEuclideanLin g⟫_ℝ ≤ c₀ := by
  have hAh : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  refine ⟨fun hnn ↦ ?_, fun ⟨hpsd, hg, hc₀⟩ z ↦ ?_⟩
  · have hpsd : A.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hAh fun w ↦ ?_
      let uw : EuclideanSpace ℝ ι := toLp 2 w
      change 0 ≤ star uw.ofLp ⬝ᵥ (A *ᵥ uw.ofLp)
      rw [← inner_toEuclideanLin_eq_dotProduct_mulVec]
      by_contra! hneg
      set a := -⟪uw, A.toEuclideanLin uw⟫_ℝ
      have ha : 0 < a := by simp only [a]; linarith
      let t : ℝ := (2 * |c₀| + 1) / a + 1
      have ht1 : 1 ≤ t := by
        simp only [t]; linarith [div_nonneg (by positivity : 0 ≤ 2 * |c₀| + 1) ha.le]
      have hta : 2 * |c₀| + 1 < t * a := by
        have hdiv : ((2 * |c₀| + 1) / a) * a = 2 * |c₀| + 1 := div_mul_cancel₀ _ ha.ne'
        simp only [t, add_mul, one_mul]; linarith
      have hp := hnn (z₀ + t • uw)
      have hm := hnn (z₀ + (-t) • uw)
      rw [quadraticFun_add_right, map_smul, inner_smul_left, inner_smul_right, inner_smul_right]
        at hp hm
      simp only [conj_trivial, neg_mul, mul_neg, neg_neg] at hp hm
      have hsum : 0 ≤ -(t * (t * a)) + 2 * c₀ := by simp only [a]; linarith
      have hc_le : 2 * c₀ ≤ 2 * |c₀| := by linarith [le_abs_self c₀]
      have ht_sq : t * a ≤ t * (t * a) :=
        le_mul_of_one_le_left (mul_nonneg (by linarith) ha.le) ht1
      linarith
    have hg : g ∈ LinearMap.range A.toEuclideanLin := by
      set P := A.hermitianRangeProj; set p := g - P.toEuclideanLin g
      have hAp : A.toEuclideanLin p = 0 := by
        simp only [p, map_sub]
        have habs := congrArg (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin g)
          (Matrix.mul_hermitianRangeProj_eq hAh)
        simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          sub_eq_zero] using habs.symm
      have hgp : ⟪g, p⟫_ℝ = ‖p‖ ^ 2 := by
        have hPsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr
          (Matrix.isHermitian_hermitianRangeProj A)
        have hPid : P.toEuclideanLin (P.toEuclideanLin g) = P.toEuclideanLin g := by
          have := congrArg (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin g)
            (Matrix.hermitianRangeProj_mul_self A)
          simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
            using this
        rw [← real_inner_self_eq_norm_sq]
        simp only [p, inner_sub_left, inner_sub_right]
        rw [hPsym g (P.toEuclideanLin g), hPid, real_inner_comm g (P.toEuclideanLin g)]; ring
      have hp0 : p = 0 := by
        by_contra hp_ne
        have hp_pos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp_ne)
        have hval := hnn (z₀ + ((c₀ + 1) / ‖p‖ ^ 2) • p)
        rw [quadraticFun_add_right, map_smul, hAp, smul_zero, inner_zero_right,
          inner_smul_right, hgp, div_mul_cancel₀ (c₀ + 1) hp_pos.ne'] at hval
        linarith
      exact (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hAh g).mp
        (sub_eq_zero.mp hp0).symm
    have hc₀ : (1 / 2 : ℝ) * ⟪g, A.hermitianPseudoInverse.toEuclideanLin g⟫_ℝ ≤ c₀ := by
      have hval := hnn (z₀ + A.hermitianPseudoInverse.toEuclideanLin g)
      rw [quadraticFun_eq_completed_square hA hg] at hval
      simp only [sub_self, map_zero, inner_zero_right, mul_zero, zero_add] at hval; linarith
    exact ⟨hpsd, hg, hc₀⟩
  · rw [quadraticFun_eq_completed_square hA hg]
    linarith [inner_toEuclideanLin_nonneg_of_posSemidef hpsd
      (z - (z₀ + A.hermitianPseudoInverse.toEuclideanLin g))]

/-- Every globally nonnegative quadratic function on `EuclideanSpace ℝ ι` is automatically convex
on `Set.univ`. -/
theorem convexOn_univ_of_isQuadraticFun_of_nonneg {q : EuclideanSpace ℝ ι → ℝ}
    (hq : IsQuadraticFun q) (hnn : ∀ z, 0 ≤ q z) : ConvexOn ℝ Set.univ q := by
  obtain ⟨A, g, c₀, hA, rfl⟩ := (isQuadraticFun_iff_exists_quadraticFun 0).mp hq
  exact (convexOn_univ_quadraticFun_iff hA).mpr ((forall_nonneg_quadraticFun_iff hA).mp hnn).1

end QuadraticFunctions

/-! ### Section 2: Gaussian expectation and `L¹` norm of quadratic functions -/

section GaussianExpectation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Isotropic multivariate Gaussian distribution `𝓝(z₀, α² I)` on `EuclideanSpace ℝ ι` with mean
`z₀` and covariance matrix `α² • 1`. -/
def isotropicGaussian (z₀ : EuclideanSpace ℝ ι) (α : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian z₀ ((α ^ 2) • (1 : Matrix ι ι ℝ))

theorem isotropicGaussian_def (z₀ : EuclideanSpace ℝ ι) (α : ℝ) :
    isotropicGaussian z₀ α =
      ProbabilityTheory.multivariateGaussian z₀ ((α ^ 2) • (1 : Matrix ι ι ℝ)) := by
  rfl

instance instIsGaussianIsotropicGaussian (z₀ : EuclideanSpace ℝ ι) (α : ℝ) :
    IsGaussian (isotropicGaussian z₀ α) := by
  rw [isotropicGaussian_def]; infer_instance

instance instIsProbabilityMeasureIsotropicGaussian (z₀ : EuclideanSpace ℝ ι) (α : ℝ) :
    IsProbabilityMeasure (isotropicGaussian z₀ α) :=
  inferInstance

private lemma integrable_quad_and_lin_multivariateGaussian (A : Matrix ι ι ℝ)
    (z₀ g μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ ⟪z - z₀, A.toEuclideanLin (z - z₀)⟫_ℝ)
        (multivariateGaussian μ S) ∧
      Integrable (fun z : EuclideanSpace ℝ ι ↦ ⟪g, z - z₀⟫_ℝ) (multivariateGaussian μ S) ∧
      Integrable (fun z : EuclideanSpace ℝ ι ↦ z - z₀) (multivariateGaussian μ S) := by
  have hc : MemLp (fun z : EuclideanSpace ℝ ι ↦ z - z₀) 2 (multivariateGaussian μ S) :=
    IsGaussian.memLp_two_id.sub (memLp_const z₀)
  have hAc : MemLp (fun z : EuclideanSpace ℝ ι ↦ A.toEuclideanLin (z - z₀)) 2
      (multivariateGaussian μ S) := by
    simpa only [Function.comp_def, toEuclideanCLM_apply] using
      (toEuclideanCLM (𝕜 := ℝ) A).comp_memLp' hc
  refine ⟨(hc.norm.integrable_mul hAc.norm).mono'
    (hc.aestronglyMeasurable.inner hAc.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ by
      simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm _ _),
    (hc.integrable one_le_two).const_inner g, hc.integrable one_le_two⟩

/-- Every centered quadratic functional `quadraticFun A z₀ g c₀` is Bochner integrable under any
multivariate Gaussian distribution `multivariateGaussian μ S`. -/
theorem integrable_quadraticFun_multivariateGaussian (A : Matrix ι ι ℝ)
    (z₀ g μ : EuclideanSpace ℝ ι) (c₀ : ℝ) (S : Matrix ι ι ℝ) :
    Integrable (quadraticFun A z₀ g c₀) (multivariateGaussian μ S) := by
  obtain ⟨hq, hl, _⟩ := integrable_quad_and_lin_multivariateGaussian A z₀ g μ S
  exact ((hq.const_mul (1 / 2 : ℝ)).sub hl).add (integrable_const c₀)

/-- Every centered quadratic functional `quadraticFun A z₀ g c₀` is Bochner integrable under
`isotropicGaussian z₀ α`. -/
theorem integrable_quadraticFun_isotropicGaussian (A : Matrix ι ι ℝ)
    (z₀ g : EuclideanSpace ℝ ι) (c₀ α : ℝ) :
    Integrable (quadraticFun A z₀ g c₀) (isotropicGaussian z₀ α) := by
  rw [isotropicGaussian_def]
  exact integrable_quadraticFun_multivariateGaussian A z₀ g z₀ c₀ ((α ^ 2) • 1)

/-- Expectation of `quadraticFun A z₀ g c₀` under `multivariateGaussian z₀ S` for any
positive-semidefinite covariance matrix `S`: `(1 / 2) * (A * S).trace + c₀`. -/
theorem integral_quadraticFun_multivariateGaussian (A : Matrix ι ι ℝ)
    (z₀ g : EuclideanSpace ℝ ι) (c₀ : ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∫ z, quadraticFun A z₀ g c₀ z ∂(multivariateGaussian z₀ S) =
      (1 / 2 : ℝ) * (A * S).trace + c₀ := by
  set γ := multivariateGaussian z₀ S
  obtain ⟨hquad_int, hlin_int, hsub_int⟩ := integrable_quad_and_lin_multivariateGaussian A z₀ g z₀ S
  have hcov : TauCeti.covMatrix γ = S := by
    ext i j; rw [TauCeti.covMatrix_apply]; exact covariance_eval_multivariateGaussian hS i j
  have hquad_val : ∫ z, ⟪z - z₀, A.toEuclideanLin (z - z₀)⟫_ℝ ∂γ = (A * S).trace := by
    have h := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix γ
      IsGaussian.memLp_two_id A
    simp only [γ, integral_id_multivariateGaussian, hcov] at h
    simpa only [real_inner_comm] using h
  have hlin_val : ∫ z, ⟪g, z - z₀⟫_ℝ ∂γ = 0 := by
    have h0 : ∫ z, (z - z₀) ∂γ = 0 := by
      rw [integral_sub IsGaussian.integrable_fun_id (integrable_const z₀),
        integral_id_multivariateGaussian, integral_const, probReal_univ, one_smul, sub_self]
    rw [integral_inner hsub_int, h0, inner_zero_right]
  simp_rw [quadraticFun_apply]
  rw [integral_add (f := fun z ↦ (1 / 2 : ℝ) * ⟪z - z₀, A.toEuclideanLin (z - z₀)⟫_ℝ -
      ⟪g, z - z₀⟫_ℝ) ((hquad_int.const_mul (1 / 2 : ℝ)).sub hlin_int) (integrable_const c₀),
    integral_sub (f := fun z ↦ (1 / 2 : ℝ) * ⟪z - z₀, A.toEuclideanLin (z - z₀)⟫_ℝ)
      (hquad_int.const_mul (1 / 2 : ℝ)) hlin_int,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hquad_val, hlin_val,
    sub_zero]

/-- Exact expectation of `quadraticFun A z₀ g c₀` under `isotropicGaussian z₀ α`:
`∫ z, quadraticFun A z₀ g c₀ z ∂(isotropicGaussian z₀ α) = (1 / 2) * α ^ 2 * A.trace + c₀`. -/
theorem integral_quadraticFun_isotropicGaussian (A : Matrix ι ι ℝ)
    (z₀ g : EuclideanSpace ℝ ι) (c₀ α : ℝ) :
    ∫ z, quadraticFun A z₀ g c₀ z ∂(isotropicGaussian z₀ α) =
      (1 / 2 : ℝ) * α ^ 2 * A.trace + c₀ := by
  rw [isotropicGaussian_def,
    integral_quadraticFun_multivariateGaussian A z₀ g c₀ (Matrix.PosSemidef.one.smul (sq_nonneg α)),
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  ring

/-- When `q = quadraticFun A z₀ g c₀` is globally nonnegative, its `L¹` integral
`∫ z, |q z| ∂(isotropicGaussian z₀ α)` equals `(1 / 2) * α ^ 2 * A.trace + c₀`. -/
theorem integral_abs_eq_of_quadraticFun_nonneg {q : EuclideanSpace ℝ ι → ℝ}
    {A : Matrix ι ι ℝ} {z₀ g : EuclideanSpace ℝ ι} {c₀ : ℝ} (α : ℝ)
    (hnn : ∀ z, 0 ≤ q z) (hq : q = quadraticFun A z₀ g c₀) :
    ∫ z, |q z| ∂(isotropicGaussian z₀ α) = (1 / 2 : ℝ) * α ^ 2 * A.trace + c₀ := by
  have habs : (fun z ↦ |q z|) = q := funext fun z ↦ abs_of_nonneg (hnn z)
  rw [habs, hq, integral_quadraticFun_isotropicGaussian]

/-- When `q = quadraticFun A z₀ g c₀` is globally nonnegative, its real-valued `L¹` seminorm
`(eLpNorm q 1 (isotropicGaussian z₀ α)).toReal` equals `(1 / 2) * α ^ 2 * A.trace + c₀`. -/
theorem toReal_eLpNorm_one_eq_of_quadraticFun_nonneg {q : EuclideanSpace ℝ ι → ℝ}
    {A : Matrix ι ι ℝ} {z₀ g : EuclideanSpace ℝ ι} {c₀ : ℝ} (α : ℝ)
    (hnn : ∀ z, 0 ≤ q z) (hq : q = quadraticFun A z₀ g c₀) :
    (MeasureTheory.eLpNorm q 1 (isotropicGaussian z₀ α)).toReal =
      (1 / 2 : ℝ) * α ^ 2 * A.trace + c₀ := by
  have hint : Integrable q (isotropicGaussian z₀ α) :=
    hq ▸ integrable_quadraticFun_isotropicGaussian A z₀ g c₀ α
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]
  simpa only [Real.norm_eq_abs] using integral_abs_eq_of_quadraticFun_nonneg α hnn hq

/-- Concrete `[Nontrivial]` positive and negative witnesses for `IsQuadraticFun` on
`EuclideanSpace ℝ (Fin 2)`: `z ↦ (1 / 2) * ‖z‖ ^ 2 - z 0 + 1 / 2` is quadratic whereas `z ↦ ‖z‖`
is not. -/
private theorem exists_fin_two_isQuadraticFun_pos_neg_witnesses :
    ∃ q_pos q_neg : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsQuadraticFun q_pos ∧ ¬ IsQuadraticFun q_neg := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨quadraticFun (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 e₀ (1 / 2), norm,
    isQuadraticFun_quadraticFun .., ?_⟩
  rintro ⟨A, b, c, _, hq⟩
  have h0 := hq 0; have h1 := hq e₀; have h2 := hq (-e₀); have h3 := hq ((2 : ℝ) • e₀)
  simp only [norm_zero, map_zero, inner_zero_right, mul_zero, add_zero, zero_add, norm_neg,
    map_neg, inner_neg_left, inner_neg_right, neg_neg, norm_smul, Real.norm_ofNat, map_smul,
    inner_smul_left, inner_smul_right, conj_trivial, he₀, mul_one] at h0 h1 h2 h3
  linarith

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)` for the range condition in
`forall_nonneg_quadraticFun_iff`: when `A = e₀ e₀ᵀ` (which is PSD) and `g = e₁` is orthogonal to
`e₀`, no constant `c₀` makes `quadraticFun A 0 g c₀` globally nonnegative. -/
private theorem exists_fin_two_range_obstruction_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (g : EuclideanSpace ℝ (Fin 2)),
      A.PosSemidef ∧ ∀ c₀ : ℝ, ¬ ∀ z, 0 ≤ quadraticFun A 0 g c₀ z := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec e₀.ofLp e₀.ofLp
  have hAs : A.IsSymm := by ext i j; simp [A, Matrix.vecMulVec_apply, mul_comm]
  have hApsd : A.PosSemidef := by
    simpa only [A, star_trivial] using Matrix.posSemidef_vecMulVec_self_star e₀.ofLp
  refine ⟨A, e₁, hApsd, fun c₀ hnn ↦ ?_⟩
  obtain ⟨_, ⟨x, hx⟩, _⟩ := (forall_nonneg_quadraticFun_iff hAs).mp hnn
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx
  simp [A, e₀, e₁, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
    at hcoord

end GaussianExpectation

/-! ### Section 3: Scalar trace–inverse trade-off on `(0, ∞)` -/

section ScalarTraceInverse

/-- For any `α, r : ℝ` and `0 < lam`, `2 * α * r ≤ α ^ 2 * lam + r ^ 2 / lam`. -/
theorem two_mul_mul_le_sq_mul_add_div (α r : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    2 * α * r ≤ α ^ 2 * lam + r ^ 2 / lam := by
  have hdiff : α ^ 2 * lam + r ^ 2 / lam - 2 * α * r = (α * lam - r) ^ 2 / lam := by
    field_simp [hlam.ne']; ring
  linarith [div_nonneg (sq_nonneg (α * lam - r)) hlam.le]

/-- For `0 < α` and `0 < lam`, `α ^ 2 * lam + r ^ 2 / lam = 2 * α * r ↔ lam = r / α`. -/
theorem sq_mul_add_div_eq_two_mul_mul_iff {α r lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    α ^ 2 * lam + r ^ 2 / lam = 2 * α * r ↔ lam = r / α := by
  have hdiff : α ^ 2 * lam + r ^ 2 / lam - 2 * α * r = (α * lam - r) ^ 2 / lam := by
    field_simp [hlam.ne']; ring
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; field_simp [hα.ne']; ring⟩
  have h0 : (α * lam - r) ^ 2 / lam = 0 := by linarith
  have hsq : (α * lam - r) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right hlam.ne'
  exact eq_div_of_mul_eq hα.ne' (by linarith [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)])

/-- For `0 < α` and `0 < r`, `r / α` uniquely minimizes `t ↦ α ^ 2 * t + r ^ 2 / t` on `(0, ∞)`. -/
theorem setOf_isMinOn_Ioi_sq_mul_add_div_eq {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    {lam : ℝ | 0 < lam ∧ IsMinOn (fun t ↦ α ^ 2 * t + r ^ 2 / t) (Set.Ioi 0) lam} = {r / α} := by
  have hopt_pos : 0 < r / α := div_pos hr hα
  have hopt_val : α ^ 2 * (r / α) + r ^ 2 / (r / α) = 2 * α * r :=
    (sq_mul_add_div_eq_two_mul_mul_iff hα hopt_pos).mpr rfl
  ext lam
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, IsMinOn, IsMinFilter, eventually_principal,
    Set.mem_Ioi]
  refine ⟨fun ⟨hlam, hmin⟩ ↦ ?_, fun h ↦ h ▸
      ⟨hopt_pos, fun t ht ↦ hopt_val.trans_le (two_mul_mul_le_sq_mul_add_div α r ht)⟩⟩
  have hle : α ^ 2 * lam + r ^ 2 / lam ≤ 2 * α * r := by
    simpa only [hopt_val] using hmin (r / α) hopt_pos
  exact (sq_mul_add_div_eq_two_mul_mul_iff hα hlam).mp
    (le_antisymm hle (two_mul_mul_le_sq_mul_add_div α r hlam))

end ScalarTraceInverse

end PaperLib.Optimization
