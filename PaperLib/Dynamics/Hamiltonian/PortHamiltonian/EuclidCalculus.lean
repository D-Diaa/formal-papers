module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Calculus.Gradient

/-!
# Euclidean Matrix Calculus, Quadratic Hamiltonians, and Sum-Space Derivatives

This module establishes foundational matrix-vector calculus, quadratic energy gradients, and
direct-sum decomposition identities on finite-dimensional real Euclidean spaces
`EuclideanSpace ℝ n` under standard Lean axioms:

1. **Matrix-vector action (`euclidMulVec`, `euclidMulVecCLM`)**: lifts `Matrix.mulVec` to a
   continuous linear map between `EuclideanSpace ℝ m` and `EuclideanSpace ℝ n`, together with
   linearity, associativity, and continuity lemmas.
2. **Inner-product adjointness and matrix positivity**: identifies `⟪x, y⟫_ℝ` with the coordinate
   dot product `x.ofLp ⬝ᵥ y.ofLp`, proves adjointness
   `⟪x, euclidMulVec A u⟫_ℝ = ⟪euclidMulVec Aᵀ x, u⟫_ℝ`, skew-symmetric energy conservation
   `⟪x, euclidMulVec J x⟫_ℝ = 0`, positive semidefinite nonnegativity, symmetric-part quadratic
   identities, diagonal positive semidefiniteness characterizations
   (`posSemidef_diagonal_of_nonneg`, `posSemidef_diagonal_iff`), and block-diagonal /
   block-skew-symmetric assembly lemmas (`posSemidef_fromBlocks_zero`, `skewSymm_fromBlocks`).
3. **Weighted quadratic Hamiltonians (`weightedQuadraticHamiltonian`)**: defines diagonal energy
   functionals `H(x) = (1 / 2) * ∑ i, w i * (x i) ^ 2`, establishes `C^∞` and `C¹` smoothness,
   and computes exact Riesz gradients `∇ (weightedQuadraticHamiltonian w) x`.
4. **Block/sum-space and low-dimensional Euclidean calculus**: provides canonical projections
   `euclidSumFst`, `euclidSumSnd` and concatenation `euclidSumElim` on
   `EuclideanSpace ℝ (n₁ ⊕ n₂)`, orthogonal inner-product splitting, block matrix-vector
   multiplication, coordinatewise and blockwise `HasDerivAt` equivalences, separable-sum
   gradients, and `Fin 1` / `Fin 2` embeddings `euclidSingleton` and `euclidPair`.
-/

public section

open InnerProductSpace Matrix
open scoped Gradient Matrix

namespace PaperLib.Dynamics

section EuclidMatrixCalculus
variable {n m p : Type*}

/-- Action of a real `n × m` matrix `A` on `EuclideanSpace ℝ m`. -/
noncomputable def euclidMulVec [Fintype m] (A : Matrix n m ℝ)
    (u : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (A *ᵥ u.ofLp)

/-- Definitional unfolding of `euclidMulVec`. -/
theorem euclidMulVec_def [Fintype m] (A : Matrix n m ℝ) (u : EuclideanSpace ℝ m) :
    euclidMulVec A u = WithLp.toLp 2 (A *ᵥ u.ofLp) := by rfl

/-- Underlying coordinate function of `euclidMulVec A u`. -/
@[simp] theorem euclidMulVec_ofLp [Fintype m] (A : Matrix n m ℝ)
    (u : EuclideanSpace ℝ m) : (euclidMulVec A u).ofLp = A *ᵥ u.ofLp := by rfl

/-- Coordinatewise evaluation of `euclidMulVec A u`. -/
@[simp] theorem euclidMulVec_apply [Fintype m] (A : Matrix n m ℝ)
    (u : EuclideanSpace ℝ m) (i : n) : euclidMulVec A u i = (A *ᵥ u.ofLp) i := by rfl

/-- `euclidMulVec` maps zero to zero. -/
@[simp] theorem euclidMulVec_zero [Fintype m] (A : Matrix n m ℝ) :
    euclidMulVec A 0 = 0 := by ext i; simp [euclidMulVec]

/-- The zero matrix acts as zero on `EuclideanSpace ℝ m`. -/
@[simp] theorem euclidMulVec_zero_left [Fintype m] (u : EuclideanSpace ℝ m) :
    euclidMulVec (0 : Matrix n m ℝ) u = 0 := by ext i; simp [euclidMulVec]

/-- The identity matrix acts as the identity on `EuclideanSpace ℝ n`. -/
@[simp] theorem euclidMulVec_one [Fintype n] [DecidableEq n] (x : EuclideanSpace ℝ n) :
    euclidMulVec (1 : Matrix n n ℝ) x = x := by ext i; simp [euclidMulVec]

/-- `euclidMulVec A` preserves vector addition. -/
theorem euclidMulVec_add [Fintype m] (A : Matrix n m ℝ) (u v : EuclideanSpace ℝ m) :
    euclidMulVec A (u + v) = euclidMulVec A u + euclidMulVec A v := by
  ext i; simp [euclidMulVec, mulVec_add]

/-- Matrix addition distributes over `euclidMulVec`. -/
theorem euclidMulVec_add_left [Fintype m] (A B : Matrix n m ℝ) (u : EuclideanSpace ℝ m) :
    euclidMulVec (A + B) u = euclidMulVec A u + euclidMulVec B u := by
  ext i; simp [euclidMulVec, add_mulVec]

/-- `euclidMulVec A` preserves vector subtraction. -/
theorem euclidMulVec_sub [Fintype m] (A : Matrix n m ℝ) (u v : EuclideanSpace ℝ m) :
    euclidMulVec A (u - v) = euclidMulVec A u - euclidMulVec A v := by
  ext i; simp [euclidMulVec, mulVec_sub]

/-- Matrix subtraction distributes over `euclidMulVec`. -/
theorem euclidMulVec_sub_left [Fintype m] (A B : Matrix n m ℝ) (u : EuclideanSpace ℝ m) :
    euclidMulVec (A - B) u = euclidMulVec A u - euclidMulVec B u := by
  ext i; simp [euclidMulVec, sub_mulVec]

/-- `euclidMulVec A` commutes with vector negation. -/
@[simp] theorem euclidMulVec_neg [Fintype m] (A : Matrix n m ℝ) (u : EuclideanSpace ℝ m) :
    euclidMulVec A (-u) = -euclidMulVec A u := by ext i; simp [euclidMulVec, mulVec_neg]

/-- Matrix negation commutes with `euclidMulVec`. -/
@[simp] theorem euclidMulVec_neg_left [Fintype m] (A : Matrix n m ℝ)
    (u : EuclideanSpace ℝ m) : euclidMulVec (-A) u = -euclidMulVec A u := by
  ext i; simp [euclidMulVec, neg_mulVec]

/-- `euclidMulVec A` commutes with scalar multiplication. -/
theorem euclidMulVec_smul [Fintype m] (A : Matrix n m ℝ) (c : ℝ) (u : EuclideanSpace ℝ m) :
    euclidMulVec A (c • u) = c • euclidMulVec A u := by ext i; simp [euclidMulVec, mulVec_smul]

/-- Scalar multiplication of matrices commutes with `euclidMulVec`. -/
theorem euclidMulVec_smul_left [Fintype m] (c : ℝ) (A : Matrix n m ℝ) (u : EuclideanSpace ℝ m) :
    euclidMulVec (c • A) u = c • euclidMulVec A u := by ext i; simp [euclidMulVec, smul_mulVec]

/-- Associativity of `euclidMulVec` with matrix multiplication. -/
theorem euclidMulVec_mul [Fintype m] [Fintype p] (A : Matrix n m ℝ) (B : Matrix m p ℝ)
    (w : EuclideanSpace ℝ p) : euclidMulVec (A * B) w = euclidMulVec A (euclidMulVec B w) := by
  ext i; simp [euclidMulVec, mulVec_mulVec]

/-- Continuous linear map on Euclidean spaces induced by `euclidMulVec A`. -/
noncomputable def euclidMulVecCLM [Fintype n] [Fintype m]
    (A : Matrix n m ℝ) : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ n :=
  LinearMap.toContinuousLinearMap
    { toFun := euclidMulVec A
      map_add' := euclidMulVec_add A
      map_smul' := fun c u ↦ by simp only [euclidMulVec_smul, RingHom.id_apply] }

/-- Definitional unfolding of `euclidMulVecCLM`. -/
theorem euclidMulVecCLM_def [Fintype n] [Fintype m] (A : Matrix n m ℝ) :
    euclidMulVecCLM A = LinearMap.toContinuousLinearMap
      { toFun := euclidMulVec A
        map_add' := euclidMulVec_add A
        map_smul' := fun c u ↦ by simp only [euclidMulVec_smul, RingHom.id_apply] } := by rfl

/-- Evaluation of `euclidMulVecCLM A` coincides with `euclidMulVec A`. -/
@[simp] theorem euclidMulVecCLM_apply [Fintype n] [Fintype m]
    (A : Matrix n m ℝ) (u : EuclideanSpace ℝ m) : euclidMulVecCLM A u = euclidMulVec A u := by rfl

/-- Continuity of `euclidMulVec A` between finite-dimensional Euclidean spaces. -/
@[fun_prop] theorem continuous_euclidMulVec [Finite n] [Fintype m]
    (A : Matrix n m ℝ) : Continuous (euclidMulVec A) := by
  have := Fintype.ofFinite n; exact (euclidMulVecCLM A).continuous

/-- Real Euclidean inner product expressed as the coordinate dot product `x.ofLp ⬝ᵥ y.ofLp`. -/
theorem inner_eq_dotProduct_ofLp [Fintype n] (x y : EuclideanSpace ℝ n) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) (x i)

/-- Adjointness of `euclidMulVec A` and `euclidMulVec Aᵀ`. -/
theorem inner_euclidMulVec_right [Fintype n] [Fintype m]
    (A : Matrix n m ℝ) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    ⟪x, euclidMulVec A u⟫_ℝ = ⟪euclidMulVec Aᵀ x, u⟫_ℝ := by
  rw [inner_eq_dotProduct_ofLp, inner_eq_dotProduct_ofLp, euclidMulVec_ofLp, euclidMulVec_ofLp,
    dotProduct_mulVec, mulVec_transpose]

/-- Adjointness of `euclidMulVec A` in the left slot. -/
theorem inner_euclidMulVec_left [Fintype n] [Fintype m]
    (A : Matrix n m ℝ) (u : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    ⟪euclidMulVec A u, x⟫_ℝ = ⟪u, euclidMulVec Aᵀ x⟫_ℝ := by
  rw [real_inner_comm, inner_euclidMulVec_right, real_inner_comm]

/-- Skew-symmetric matrices generate conservative vector fields: `⟪x, euclidMulVec J x⟫_ℝ = 0`. -/
theorem inner_euclidMulVec_skewSymm_self [Fintype n] {J : Matrix n n ℝ}
    (hJ : Jᵀ = -J) (x : EuclideanSpace ℝ n) : ⟪x, euclidMulVec J x⟫_ℝ = 0 := by
  have h : ⟪x, euclidMulVec J x⟫_ℝ = -⟪x, euclidMulVec J x⟫_ℝ := by
    calc ⟪x, euclidMulVec J x⟫_ℝ = ⟪euclidMulVec Jᵀ x, x⟫_ℝ := inner_euclidMulVec_right J x x
      _ = ⟪euclidMulVec (-J) x, x⟫_ℝ := by rw [hJ]
      _ = -⟪x, euclidMulVec J x⟫_ℝ := by
        rw [euclidMulVec_neg_left, inner_neg_left, real_inner_comm]
  linarith

/-- Positive semidefinite matrices define nonnegative quadratic dissipation forms. -/
theorem inner_euclidMulVec_posSemidef_nonneg [Fintype n] {R : Matrix n n ℝ}
    (hR : R.PosSemidef) (x : EuclideanSpace ℝ n) : 0 ≤ ⟪x, euclidMulVec R x⟫_ℝ := by
  rw [inner_eq_dotProduct_ofLp, euclidMulVec_ofLp]
  simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg x.ofLp

/-- Quadratic form identity for the symmetric part `D + Dᵀ` of a matrix `D`. -/
theorem inner_euclidMulVec_symmPart [Fintype m] (D : Matrix m m ℝ) (u : EuclideanSpace ℝ m) :
    (1 / 2 : ℝ) * ⟪u, euclidMulVec (D + Dᵀ) u⟫_ℝ = ⟪euclidMulVec D u, u⟫_ℝ := by
  rw [euclidMulVec_add_left, inner_add_right, inner_euclidMulVec_right Dᵀ u u,
    transpose_transpose, real_inner_comm u (euclidMulVec D u)]
  ring

/-- A real diagonal matrix with nonnegative diagonal entries is positive semidefinite. -/
theorem posSemidef_diagonal_of_nonneg [DecidableEq n] {w : n → ℝ}
    (hw : ∀ i, 0 ≤ w i) : (Matrix.diagonal w).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr hw

/-- Characterization of positive semidefiniteness for real diagonal matrices. -/
theorem posSemidef_diagonal_iff [DecidableEq n] {w : n → ℝ} :
    (Matrix.diagonal w).PosSemidef ↔ ∀ i, 0 ≤ w i :=
  Matrix.posSemidef_diagonal_iff

/-- Block-diagonal assembly of two positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_fromBlocks_zero {n₁ n₂ : Type*} [Finite n₁] [Finite n₂]
    {R₁ : Matrix n₁ n₁ ℝ} {R₂ : Matrix n₂ n₂ ℝ}
    (hR₁ : R₁.PosSemidef) (hR₂ : R₂.PosSemidef) :
    (Matrix.fromBlocks R₁ 0 0 R₂).PosSemidef := by
  have := Fintype.ofFinite n₁; have := Fintype.ofFinite n₂
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
      transpose_zero, transpose_zero,
      show R₁ᵀ = R₁ by simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
        using hR₁.isHermitian,
      show R₂ᵀ = R₂ by simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
        using hR₂.isHermitian]
  · simp only [star_trivial]
    let x₁ : n₁ → ℝ := x ∘ Sum.inl
    let x₂ : n₂ → ℝ := x ∘ Sum.inr
    have hEq : x ⬝ᵥ (Matrix.fromBlocks R₁ 0 0 R₂ *ᵥ x) =
        x₁ ⬝ᵥ (R₁ *ᵥ x₁) + x₂ ⬝ᵥ (R₂ *ᵥ x₂) := by
      have hx : x = Sum.elim x₁ x₂ := by ext (i | j) <;> rfl
      conv_lhs => rw [hx, fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hEq]
    exact add_nonneg
      (by simpa only [star_trivial] using hR₁.dotProduct_mulVec_nonneg x₁)
      (by simpa only [star_trivial] using hR₂.dotProduct_mulVec_nonneg x₂)

/-- Skew-symmetry of a block interconnection matrix `fromBlocks J₁ K (-Kᵀ) J₂`. -/
theorem skewSymm_fromBlocks {n₁ n₂ : Type*} {J₁ : Matrix n₁ n₁ ℝ} {J₂ : Matrix n₂ n₂ ℝ}
    (K : Matrix n₁ n₂ ℝ) (hJ₁ : J₁ᵀ = -J₁) (hJ₂ : J₂ᵀ = -J₂) :
    (Matrix.fromBlocks J₁ K (-Kᵀ) J₂)ᵀ = -Matrix.fromBlocks J₁ K (-Kᵀ) J₂ := by
  rw [fromBlocks_transpose, fromBlocks_neg, hJ₁, hJ₂, transpose_neg, transpose_transpose, neg_neg]

end EuclidMatrixCalculus

section WeightedQuadraticHamiltonian
variable {n : Type*} [Fintype n]

/-- Diagonal weighted quadratic energy functional `H(x) = (1 / 2) * ∑ i, w i * (x i) ^ 2`. -/
noncomputable def weightedQuadraticHamiltonian (w : n → ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : n, w i * (x i) ^ 2

/-- Definitional unfolding of `weightedQuadraticHamiltonian`. -/
theorem weightedQuadraticHamiltonian_def (w : n → ℝ) (x : EuclideanSpace ℝ n) :
    weightedQuadraticHamiltonian w x = (1 / 2 : ℝ) * ∑ i : n, w i * (x i) ^ 2 := by rfl

/-- `weightedQuadraticHamiltonian w` vanishes at the origin. -/
@[simp] theorem weightedQuadraticHamiltonian_zero (w : n → ℝ) :
    weightedQuadraticHamiltonian w 0 = 0 := by simp [weightedQuadraticHamiltonian]

/-- Nonnegativity of `weightedQuadraticHamiltonian w` for nonnegative weights `0 ≤ w i`. -/
theorem weightedQuadraticHamiltonian_nonneg {w : n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : EuclideanSpace ℝ n) : 0 ≤ weightedQuadraticHamiltonian w x := by
  rw [weightedQuadraticHamiltonian_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg (x i)))

/-- Smoothness (`C^∞`) of `weightedQuadraticHamiltonian w`. -/
theorem contDiff_top_weightedQuadraticHamiltonian (w : n → ℝ) :
    ContDiff ℝ ⊤ (weightedQuadraticHamiltonian w) := by
  unfold weightedQuadraticHamiltonian
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ contDiff_const.mul ?_)
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2

/-- Continuous differentiability (`C¹`) of `weightedQuadraticHamiltonian w`. -/
theorem contDiff_weightedQuadraticHamiltonian (w : n → ℝ) :
    ContDiff ℝ 1 (weightedQuadraticHamiltonian w) :=
  (contDiff_top_weightedQuadraticHamiltonian w).of_le le_top

/-- Exact Riesz gradient of `weightedQuadraticHamiltonian w` at `x`. -/
theorem hasGradientAt_weightedQuadraticHamiltonian (w : n → ℝ) (x : EuclideanSpace ℝ n) :
    HasGradientAt (weightedQuadraticHamiltonian w) (WithLp.toLp 2 fun i ↦ w i * x i) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p : n → EuclideanSpace ℝ n →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  have hcoord : ∀ i : n, HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ w i * (y i) ^ 2)
      ((w i) • (x i • p i + x i • p i)) x := fun i ↦ by
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ y i) (p i) x := (p i).hasFDerivAt
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ (y i) ^ 2)
        (x i • p i + x i • p i) x := by simpa only [sq] using hp.fun_mul hp
    exact hsq.const_mul (w i)
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ ∑ i : n, w i * (y i) ^ 2)
      (∑ i : n, (w i) • (x i • p i + x i • p i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hcoord i
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext h
  simp only [smul_apply, sum_apply, add_apply, p, EuclideanSpace.coe_proj, smul_eq_mul,
    toDual_apply_apply, inner_eq_dotProduct_ofLp, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (1 / 2 : ℝ) * (w i * (x i * h i + x i * h i)) = w i * x i * h i
  ring

/-- Pointwise evaluation of `∇ (weightedQuadraticHamiltonian w) x`. -/
@[simp] theorem gradient_weightedQuadraticHamiltonian (w : n → ℝ)
    (x : EuclideanSpace ℝ n) :
    ∇ (weightedQuadraticHamiltonian w) x = WithLp.toLp 2 fun i ↦ w i * x i :=
  (hasGradientAt_weightedQuadraticHamiltonian w x).gradient

end WeightedQuadraticHamiltonian

section SumAndLowDimHelpers
variable {n₁ n₂ m₁ m₂ : Type*}

/-- First block projection `EuclideanSpace ℝ (n₁ ⊕ n₂) → EuclideanSpace ℝ n₁`. -/
def euclidSumFst (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) : EuclideanSpace ℝ n₁ :=
  WithLp.toLp 2 (x.ofLp ∘ Sum.inl)

/-- Definitional unfolding of `euclidSumFst`. -/
theorem euclidSumFst_def (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    euclidSumFst x = WithLp.toLp 2 (x.ofLp ∘ Sum.inl) := by rfl

/-- Underlying coordinate function of `euclidSumFst x`. -/
@[simp] theorem euclidSumFst_ofLp (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    (euclidSumFst x).ofLp = x.ofLp ∘ Sum.inl := by rfl

/-- Coordinatewise evaluation of `euclidSumFst x`. -/
@[simp] theorem euclidSumFst_apply (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) (i : n₁) :
    euclidSumFst x i = x (Sum.inl i) := by rfl

/-- Second block projection `EuclideanSpace ℝ (n₁ ⊕ n₂) → EuclideanSpace ℝ n₂`. -/
def euclidSumSnd (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) : EuclideanSpace ℝ n₂ :=
  WithLp.toLp 2 (x.ofLp ∘ Sum.inr)

/-- Definitional unfolding of `euclidSumSnd`. -/
theorem euclidSumSnd_def (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    euclidSumSnd x = WithLp.toLp 2 (x.ofLp ∘ Sum.inr) := by rfl

/-- Underlying coordinate function of `euclidSumSnd x`. -/
@[simp] theorem euclidSumSnd_ofLp (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    (euclidSumSnd x).ofLp = x.ofLp ∘ Sum.inr := by rfl

/-- Coordinatewise evaluation of `euclidSumSnd x`. -/
@[simp] theorem euclidSumSnd_apply (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) (j : n₂) :
    euclidSumSnd x j = x (Sum.inr j) := by rfl

/-- Block concatenation `EuclideanSpace ℝ n₁ → EuclideanSpace ℝ n₂ → EuclideanSpace ℝ (n₁ ⊕ n₂)`. -/
def euclidSumElim (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    EuclideanSpace ℝ (n₁ ⊕ n₂) :=
  WithLp.toLp 2 (Sum.elim x₁.ofLp x₂.ofLp)

/-- Definitional unfolding of `euclidSumElim`. -/
theorem euclidSumElim_def (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    euclidSumElim x₁ x₂ = WithLp.toLp 2 (Sum.elim x₁.ofLp x₂.ofLp) := by rfl

/-- Underlying coordinate function of `euclidSumElim x₁ x₂`. -/
@[simp] theorem euclidSumElim_ofLp (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    (euclidSumElim x₁ x₂).ofLp = Sum.elim x₁.ofLp x₂.ofLp := by rfl

/-- Evaluation of `euclidSumElim x₁ x₂` on `Sum.inl i`. -/
@[simp] theorem euclidSumElim_inl (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂)
    (i : n₁) : euclidSumElim x₁ x₂ (Sum.inl i) = x₁ i := by rfl

/-- Evaluation of `euclidSumElim x₁ x₂` on `Sum.inr j`. -/
@[simp] theorem euclidSumElim_inr (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂)
    (j : n₂) : euclidSumElim x₁ x₂ (Sum.inr j) = x₂ j := by rfl

/-- First projection of `euclidSumElim x₁ x₂` recovers `x₁`. -/
@[simp] theorem euclidSumFst_elim (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    euclidSumFst (euclidSumElim x₁ x₂) = x₁ := by ext i; rfl

/-- Second projection of `euclidSumElim x₁ x₂` recovers `x₂`. -/
@[simp] theorem euclidSumSnd_elim (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    euclidSumSnd (euclidSumElim x₁ x₂) = x₂ := by ext j; rfl

/-- Reassembling `(euclidSumFst x, euclidSumSnd x)` via `euclidSumElim` recovers `x`. -/
@[simp] theorem euclidSumElim_fst_snd (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    euclidSumElim (euclidSumFst x) (euclidSumSnd x) = x := by ext (i | j) <;> rfl

/-- Concatenating two zero vectors gives zero in `EuclideanSpace ℝ (n₁ ⊕ n₂)`. -/
@[simp] theorem euclidSumElim_zero :
    euclidSumElim (0 : EuclideanSpace ℝ n₁) (0 : EuclideanSpace ℝ n₂) = 0 := by
  ext (i | j) <;> rfl

/-- Componentwise addition under `euclidSumElim`. -/
theorem euclidSumElim_add (x₁ y₁ : EuclideanSpace ℝ n₁) (x₂ y₂ : EuclideanSpace ℝ n₂) :
    euclidSumElim (x₁ + y₁) (x₂ + y₂) = euclidSumElim x₁ x₂ + euclidSumElim y₁ y₂ := by
  ext (i | j) <;> rfl

/-- Componentwise subtraction under `euclidSumElim`. -/
theorem euclidSumElim_sub (x₁ y₁ : EuclideanSpace ℝ n₁) (x₂ y₂ : EuclideanSpace ℝ n₂) :
    euclidSumElim (x₁ - y₁) (x₂ - y₂) = euclidSumElim x₁ x₂ - euclidSumElim y₁ y₂ := by
  ext (i | j) <;> rfl

/-- Componentwise negation under `euclidSumElim`. -/
@[simp] theorem euclidSumElim_neg (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    euclidSumElim (-x₁) (-x₂) = -euclidSumElim x₁ x₂ := by ext (i | j) <;> rfl

/-- Componentwise scalar multiplication under `euclidSumElim`. -/
theorem euclidSumElim_smul (c : ℝ) (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    euclidSumElim (c • x₁) (c • x₂) = c • euclidSumElim x₁ x₂ := by ext (i | j) <;> rfl

/-- Orthogonal decomposition of the Euclidean inner product across `euclidSumElim`. -/
@[simp] theorem inner_euclidSumElim [Fintype n₁] [Fintype n₂]
    (x₁ y₁ : EuclideanSpace ℝ n₁) (x₂ y₂ : EuclideanSpace ℝ n₂) :
    ⟪euclidSumElim x₁ x₂, euclidSumElim y₁ y₂⟫_ℝ = ⟪x₁, y₁⟫_ℝ + ⟪x₂, y₂⟫_ℝ := by
  simp only [inner_eq_dotProduct_ofLp, euclidSumElim_ofLp, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]

/-- Block matrix-vector multiplication on `EuclideanSpace ℝ (m₁ ⊕ m₂)` via `fromBlocks`. -/
theorem euclidMulVec_fromBlocks [Fintype m₁] [Fintype m₂]
    (A₁₁ : Matrix n₁ m₁ ℝ) (A₁₂ : Matrix n₁ m₂ ℝ)
    (A₂₁ : Matrix n₂ m₁ ℝ) (A₂₂ : Matrix n₂ m₂ ℝ)
    (u₁ : EuclideanSpace ℝ m₁) (u₂ : EuclideanSpace ℝ m₂) :
    euclidMulVec (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) (euclidSumElim u₁ u₂) =
      euclidSumElim (euclidMulVec A₁₁ u₁ + euclidMulVec A₁₂ u₂)
        (euclidMulVec A₂₁ u₁ + euclidMulVec A₂₂ u₂) := by
  ext (i | j) <;> simp [euclidMulVec, euclidSumElim, fromBlocks_mulVec]

/-- Continuous linear map wrapping `euclidSumFst`. -/
noncomputable def euclidSumFstCLM [Fintype n₁] [Fintype n₂] :
    EuclideanSpace ℝ (n₁ ⊕ n₂) →L[ℝ] EuclideanSpace ℝ n₁ :=
  LinearMap.toContinuousLinearMap
    { toFun := euclidSumFst, map_add' := fun _ _ ↦ by ext i; rfl,
      map_smul' := fun _ _ ↦ by ext i; rfl }

/-- Evaluation of `euclidSumFstCLM`. -/
@[simp] theorem euclidSumFstCLM_apply [Fintype n₁] [Fintype n₂]
    (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) : euclidSumFstCLM x = euclidSumFst x := by rfl

/-- Continuous linear map wrapping `euclidSumSnd`. -/
noncomputable def euclidSumSndCLM [Fintype n₁] [Fintype n₂] :
    EuclideanSpace ℝ (n₁ ⊕ n₂) →L[ℝ] EuclideanSpace ℝ n₂ :=
  LinearMap.toContinuousLinearMap
    { toFun := euclidSumSnd, map_add' := fun _ _ ↦ by ext j; rfl,
      map_smul' := fun _ _ ↦ by ext j; rfl }

/-- Evaluation of `euclidSumSndCLM`. -/
@[simp] theorem euclidSumSndCLM_apply [Fintype n₁] [Fintype n₂]
    (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) : euclidSumSndCLM x = euclidSumSnd x := by rfl

/-- Coordinatewise characterization of time derivatives in `EuclideanSpace ℝ (Fin k)`. -/
theorem hasDerivAt_euclid_iff {k : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin k)}
    {v : EuclideanSpace ℝ (Fin k)} {t : ℝ} :
    HasDerivAt x v t ↔ ∀ i : Fin k, HasDerivAt (fun τ ↦ x τ i) (v i) t := by
  refine ⟨fun hx i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hx,
    fun hcoord ↦ ?_⟩
  let e := (EuclideanSpace.equiv (Fin k) ℝ).symm
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hcoord)

/-- Blockwise characterization of time derivatives across `euclidSumElim` on `Fin k₁ ⊕ Fin k₂`. -/
theorem hasDerivAt_euclidSumElim_iff {k₁ k₂ : ℕ}
    {x₁ : ℝ → EuclideanSpace ℝ (Fin k₁)} {x₂ : ℝ → EuclideanSpace ℝ (Fin k₂)}
    {v₁ : EuclideanSpace ℝ (Fin k₁)} {v₂ : EuclideanSpace ℝ (Fin k₂)} {t : ℝ} :
    HasDerivAt (fun τ ↦ euclidSumElim (x₁ τ) (x₂ τ)) (euclidSumElim v₁ v₂) t ↔
      HasDerivAt x₁ v₁ t ∧ HasDerivAt x₂ v₂ t := by
  constructor
  · intro h
    exact ⟨by simpa only [Function.comp_def, euclidSumFstCLM_apply, euclidSumFst_elim] using
        (euclidSumFstCLM (n₁ := Fin k₁) (n₂ := Fin k₂)).hasFDerivAt.comp_hasDerivAt t h,
      by simpa only [Function.comp_def, euclidSumSndCLM_apply, euclidSumSnd_elim] using
        (euclidSumSndCLM (n₁ := Fin k₁) (n₂ := Fin k₂)).hasFDerivAt.comp_hasDerivAt t h⟩
  · rintro ⟨h₁, h₂⟩
    let e := (EuclideanSpace.equiv (Fin k₁ ⊕ Fin k₂) ℝ).symm
    refine e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr ?_)
    rintro (i | j)
    · exact hasDerivAt_euclid_iff.mp h₁ i
    · exact hasDerivAt_euclid_iff.mp h₂ j

/-- Continuous differentiability (`C¹`) of a separable sum Hamiltonian. -/
theorem contDiff_add_sum [Fintype n₁] [Fintype n₂]
    {H₁ : EuclideanSpace ℝ n₁ → ℝ} {H₂ : EuclideanSpace ℝ n₂ → ℝ}
    (hH₁ : ContDiff ℝ 1 H₁) (hH₂ : ContDiff ℝ 1 H₂) :
    ContDiff ℝ 1 (fun x ↦ H₁ (euclidSumFst x) + H₂ (euclidSumSnd x)) := by
  exact (hH₁.comp (euclidSumFstCLM (n₁ := n₁) (n₂ := n₂)).contDiff).add
    (hH₂.comp (euclidSumSndCLM (n₁ := n₁) (n₂ := n₂)).contDiff)

/-- Gradient of a separable sum from pointwise `HasGradientAt` hypotheses. -/
theorem hasGradientAt_add_sum [Fintype n₁] [Fintype n₂]
    {H₁ : EuclideanSpace ℝ n₁ → ℝ} {H₂ : EuclideanSpace ℝ n₂ → ℝ}
    {g₁ : EuclideanSpace ℝ n₁} {g₂ : EuclideanSpace ℝ n₂} {x : EuclideanSpace ℝ (n₁ ⊕ n₂)}
    (h₁ : HasGradientAt H₁ g₁ (euclidSumFst x)) (h₂ : HasGradientAt H₂ g₂ (euclidSumSnd x)) :
    HasGradientAt (fun z ↦ H₁ (euclidSumFst z) + H₂ (euclidSumSnd z))
      (euclidSumElim g₁ g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at h₁ h₂ ⊢
  refine ((h₁.comp x (euclidSumFstCLM (n₁ := n₁) (n₂ := n₂)).hasFDerivAt).fun_add
    (h₂.comp x (euclidSumSndCLM (n₁ := n₁) (n₂ := n₂)).hasFDerivAt)).congr_fderiv ?_
  ext h
  simp only [add_apply, ContinuousLinearMap.comp_apply, euclidSumFstCLM_apply,
    euclidSumSndCLM_apply, toDual_apply_apply]
  conv_rhs => rw [← euclidSumElim_fst_snd h, inner_euclidSumElim]

/-- Gradient of a separable sum at a point of differentiability. -/
theorem gradient_add_sum_of_differentiableAt [Fintype n₁] [Fintype n₂]
    {H₁ : EuclideanSpace ℝ n₁ → ℝ} {H₂ : EuclideanSpace ℝ n₂ → ℝ}
    (x : EuclideanSpace ℝ (n₁ ⊕ n₂))
    (h₁ : DifferentiableAt ℝ H₁ (euclidSumFst x)) (h₂ : DifferentiableAt ℝ H₂ (euclidSumSnd x)) :
    ∇ (fun z ↦ H₁ (euclidSumFst z) + H₂ (euclidSumSnd z)) x =
      euclidSumElim (∇ H₁ (euclidSumFst x)) (∇ H₂ (euclidSumSnd x)) :=
  (hasGradientAt_add_sum h₁.hasGradientAt h₂.hasGradientAt).gradient

/-- Gradient of a separable sum of `C¹` Hamiltonians on `EuclideanSpace ℝ (n₁ ⊕ n₂)`. -/
theorem gradient_add_sum [Fintype n₁] [Fintype n₂]
    {H₁ : EuclideanSpace ℝ n₁ → ℝ} {H₂ : EuclideanSpace ℝ n₂ → ℝ}
    (hH₁ : ContDiff ℝ 1 H₁) (hH₂ : ContDiff ℝ 1 H₂) (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    ∇ (fun z ↦ H₁ (euclidSumFst z) + H₂ (euclidSumSnd z)) x =
      euclidSumElim (∇ H₁ (euclidSumFst x)) (∇ H₂ (euclidSumSnd x)) :=
  gradient_add_sum_of_differentiableAt x
    (hH₁.differentiable one_ne_zero (euclidSumFst x))
    (hH₂.differentiable one_ne_zero (euclidSumSnd x))

/-- Embedding a scalar `r : ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
def euclidSingleton (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ r

/-- Definitional unfolding of `euclidSingleton`. -/
theorem euclidSingleton_def (r : ℝ) : euclidSingleton r = WithLp.toLp 2 fun _ ↦ r := by rfl

/-- Underlying coordinate function of `euclidSingleton r`. -/
@[simp] theorem euclidSingleton_ofLp (r : ℝ) :
    (euclidSingleton r).ofLp = fun _ ↦ r := by rfl

/-- Evaluation of `euclidSingleton r` at any index `i : Fin 1`. -/
@[simp] theorem euclidSingleton_apply (r : ℝ) (i : Fin 1) : euclidSingleton r i = r := by rfl

/-- `euclidSingleton 0` is the zero vector in `EuclideanSpace ℝ (Fin 1)`. -/
@[simp] theorem euclidSingleton_zero : euclidSingleton 0 = 0 := by ext i; rfl

/-- Inner product of `euclidSingleton r` and `euclidSingleton s`. -/
@[simp] theorem inner_euclidSingleton (r s : ℝ) :
    ⟪euclidSingleton r, euclidSingleton s⟫_ℝ = r * s := by
  simp [inner_eq_dotProduct_ofLp, dotProduct]

/-- Equivalence between time derivatives of `t ↦ euclidSingleton (f t)` and `f`. -/
theorem hasDerivAt_euclidSingleton_iff {f : ℝ → ℝ} {f' t : ℝ} :
    HasDerivAt (fun τ ↦ euclidSingleton (f τ)) (euclidSingleton f') t ↔ HasDerivAt f f' t := by
  rw [hasDerivAt_euclid_iff]; exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩

/-- Embedding an ordered pair `(a, b)` into `EuclideanSpace ℝ (Fin 2)`. -/
def euclidPair (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

/-- Definitional unfolding of `euclidPair`. -/
theorem euclidPair_def (a b : ℝ) : euclidPair a b = WithLp.toLp 2 ![a, b] := by rfl

/-- Underlying coordinate function of `euclidPair a b`. -/
@[simp] theorem euclidPair_ofLp (a b : ℝ) : (euclidPair a b).ofLp = ![a, b] := by rfl

/-- First coordinate of `euclidPair a b`. -/
@[simp] theorem euclidPair_zero_idx (a b : ℝ) : euclidPair a b 0 = a := by rfl

/-- Second coordinate of `euclidPair a b`. -/
@[simp] theorem euclidPair_one_idx (a b : ℝ) : euclidPair a b 1 = b := by rfl

/-- Inner product of `euclidPair a₁ b₁` and `euclidPair a₂ b₂`. -/
@[simp] theorem inner_euclidPair (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪euclidPair a₁ b₁, euclidPair a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  simp [inner_eq_dotProduct_ofLp, dotProduct, Fin.sum_univ_two]

/-- Equivalence between time derivatives of `t ↦ euclidPair (f t) (g t)` and `(f, g)`. -/
theorem hasDerivAt_euclidPair_iff {f g : ℝ → ℝ} {f' g' t : ℝ} :
    HasDerivAt (fun τ ↦ euclidPair (f τ) (g τ)) (euclidPair f' g') t ↔
      HasDerivAt f f' t ∧ HasDerivAt g g' t := by
  rw [hasDerivAt_euclid_iff, Fin.forall_fin_two]; rfl

end SumAndLowDimHelpers

end PaperLib.Dynamics

end
