/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Basic.Real.Basic

import PaperLib.NumericalAnalysis.LinearAlgebra.SteinEquation.Basic
import PaperLib.NumericalAnalysis.LinearAlgebra.SteinEquation.SmithCayley

/-!
# Low-Rank Factored Matrix Algebra and Preconditioned CG Simulation

This module builds on `PaperLib.LinearAlgebra.Matrix.Kronecker` and
`PaperLib.NumericalAnalysis.LinearAlgebra.SteinEquation.Basic` to develop:

1. **Low-rank factored matrix algebra**: `PaperLib.Matrix.LowRankFactor` (`(U, V) ↦ U * Vᵀ`),
   rank bound `PaperLib.Matrix.LowRankFactor.rank_eval_le_card`, factored scaling (`lrScale`),
   negation (`lrNeg`), block-column addition (`lrSum`), shifted Stein operator multiplication
   (`lrSteinMult`), cyclic `r₁ × r₂` trace inner product (`lrTraceProd`), and exact evaluation and
   vectorization identities.
2. **Vector and Low-Rank Preconditioned Conjugate Gradient (`VectorPCG` / `LRPCG`)**:
   `PaperLib.Matrix.VectorPCGState`, `PaperLib.Matrix.vectorPcgInit`,
   `PaperLib.Matrix.vectorPcgStep`, `PaperLib.Matrix.vectorPcgIter`,
   `PaperLib.Matrix.LRPCGState`, `PaperLib.Matrix.lrpcgInit`, `PaperLib.Matrix.lrpcgStep`,
   `PaperLib.Matrix.lrpcgIter`, branch characterization lemmas, and the exact vectorization
   simulation theorems `PaperLib.Matrix.lrpcgStep_vec_eq_vectorPcgStep` and
   `PaperLib.Matrix.lrpcgIter_vec_eq_vectorPcgIter` showing that under any exact truncation
   operator and compatible low-rank preconditioner, `LRPCG` matches vector `PCG` for
   `A₁ ⊗ₖ A₂ + s² (1 ⊗ₖ 1)` at every iteration `k : ℕ`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.LowRankFactor`, `PaperLib.Matrix.LowRankFactor.eval`,
  `PaperLib.Matrix.LowRankFactor.lrScale`, `PaperLib.Matrix.LowRankFactor.lrNeg`,
  `PaperLib.Matrix.LowRankFactor.lrSum`, `PaperLib.Matrix.LowRankFactor.lrSteinMult`,
  `PaperLib.Matrix.LowRankFactor.lrTraceProd`.
* `PaperLib.Matrix.VectorPCGState`, `PaperLib.Matrix.vectorPcgInit`,
  `PaperLib.Matrix.vectorPcgStep`, `PaperLib.Matrix.vectorPcgIter`,
  `PaperLib.Matrix.LRPCGState`, `PaperLib.Matrix.lrpcgInit`, `PaperLib.Matrix.lrpcgStep`,
  `PaperLib.Matrix.lrpcgIter`, `PaperLib.Matrix.LRPCGState.toVectorPCGState`.

## Main results

* `PaperLib.Matrix.LowRankFactor.rank_eval_le_card`,
  `PaperLib.Matrix.LowRankFactor.eval_lrScale`, `PaperLib.Matrix.LowRankFactor.eval_lrNeg`,
  `PaperLib.Matrix.LowRankFactor.eval_lrSum`, `PaperLib.Matrix.LowRankFactor.eval_lrSteinMult`,
  `PaperLib.Matrix.LowRankFactor.vec_eval_lrSteinMult_of_isSymm`,
  `PaperLib.Matrix.LowRankFactor.lrTraceProd_eq_trace`,
  `PaperLib.Matrix.LowRankFactor.lrTraceProd_eq_dotProduct_vec`.
* `PaperLib.Matrix.vectorPcgStep_of_r_eq_zero`, `PaperLib.Matrix.vectorPcgStep_of_r_ne_zero`,
  `PaperLib.Matrix.lrpcgStep_of_lrTraceProd_eq_zero`,
  `PaperLib.Matrix.lrpcgStep_of_lrTraceProd_ne_zero`,
  `PaperLib.Matrix.lrpcgStep_vec_eq_vectorPcgStep`,
  `PaperLib.Matrix.lrpcgIter_vec_eq_vectorPcgIter`.

## References

* D. Kressner and C. Tobler, *Krylov Subspace Methods for Linear Systems with Tensor Product
  Structure*, SIAM J. Matrix Anal. Appl. 31(4):1688–1714, 2010, doi:10.1137/090756843.
* D. Kressner and C. Tobler, *Low-Rank Tensor Krylov Subspace Methods for Parametrized Linear
  Systems*, SIAM J. Matrix Anal. Appl. 32(4):1288–1309, 2011, doi:10.1137/100799010.
* D. Kressner, M. Plešinger, and C. Tobler, *A preconditioned low-rank CG method for
  parameter-dependent Lyapunov matrix equations*, Numer. Linear Algebra Appl. 21(5):666–687,
  2014, doi:10.1002/nla.1919.
* V. Simoncini, *Computational Methods for Linear Matrix Equations*, SIAM Rev. 58(3):377–441,
  2016, doi:10.1137/130912839.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
  ISBN 978-0-89871-534-7.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013, ISBN 978-1-4214-0794-4.
-/

public section

open _root_.Matrix
open scoped Kronecker MatrixOrder

namespace PaperLib.Matrix

/-! ### 1. Low-rank factored matrix algebra and Preconditioned Conjugate Gradients -/

/-- A **low-rank outer-product factor pair** `(U, V)` representing `U * Vᵀ` through inner index
type `r`. -/
@[ext]
structure LowRankFactor (m n r R : Type*) where
  /-- Left factor of shape `m × r`. -/
  U : Matrix m r R
  /-- Right factor of shape `n × r`. -/
  V : Matrix n r R

namespace LowRankFactor

variable {m n r r₁ r₂ R : Type*}

/-- Matrix evaluation `F.U * F.Vᵀ` of `F : LowRankFactor m n r R`. -/
@[expose]
def eval [Fintype r] [Mul R] [AddCommMonoid R] (F : LowRankFactor m n r R) : Matrix m n R :=
  F.U * F.Vᵀ

@[simp, grind =]
theorem eval_mk [Fintype r] [Mul R] [AddCommMonoid R] (U : Matrix m r R) (V : Matrix n r R) :
    (LowRankFactor.mk U V).eval = U * Vᵀ := rfl

/-- Over any field `K`, `(F.eval).rank ≤ Fintype.card r`. -/
theorem rank_eval_le_card {K : Type*} [Field K] [Fintype n] [Fintype r]
    (F : LowRankFactor m n r K) : F.eval.rank ≤ Fintype.card r :=
  (rank_mul_le_left F.U F.Vᵀ).trans (by simpa using F.U.rank_le_card_width)

/-- Scalar multiplication `(c • F.U, F.V)` on `LowRankFactor`. -/
@[expose]
def lrScale [SMul R R] (c : R) (F : LowRankFactor m n r R) : LowRankFactor m n r R :=
  ⟨c • F.U, F.V⟩

@[simp, grind =]
theorem eval_lrScale [Fintype r] [CommSemiring R] (c : R) (F : LowRankFactor m n r R) :
    (F.lrScale c).eval = c • F.eval := Matrix.smul_mul c F.U F.Vᵀ

/-- Negation `(-F.U, F.V)` on `LowRankFactor`. -/
@[expose]
def lrNeg [Neg R] (F : LowRankFactor m n r R) : LowRankFactor m n r R := ⟨-F.U, F.V⟩

@[simp, grind =]
theorem eval_lrNeg [Fintype r] [CommRing R] (F : LowRankFactor m n r R) :
    F.lrNeg.eval = -F.eval := Matrix.neg_mul F.U F.Vᵀ

/-- Factored sum `([F₁.U  F₂.U], [F₁.V  F₂.V])` via `Matrix.fromCols`. -/
@[expose]
def lrSum (F₁ : LowRankFactor m n r₁ R) (F₂ : LowRankFactor m n r₂ R) :
    LowRankFactor m n (r₁ ⊕ r₂) R := ⟨fromCols F₁.U F₂.U, fromCols F₁.V F₂.V⟩

@[simp, grind =]
theorem eval_lrSum [Fintype r₁] [Fintype r₂] [Semiring R]
    (F₁ : LowRankFactor m n r₁ R) (F₂ : LowRankFactor m n r₂ R) :
    (lrSum F₁ F₂).eval = F₁.eval + F₂.eval := by
  rw [lrSum, eval_mk, transpose_fromCols, fromCols_mul_fromRows]; rfl

/-- Factored shifted Stein operator apply `([s • F.U  A₂ * F.U], [s • F.V  A₁ * F.V])`. -/
@[expose]
def lrSteinMult [Fintype m] [Fintype n] [Semiring R]
    (A₁ : Matrix n n R) (A₂ : Matrix m m R) (s : R) (F : LowRankFactor m n r R) :
    LowRankFactor m n (r ⊕ r) R := ⟨fromCols (s • F.U) (A₂ * F.U), fromCols (s • F.V) (A₁ * F.V)⟩

@[simp, grind =]
theorem eval_lrSteinMult [Fintype m] [Fintype n] [Fintype r] [CommSemiring R]
    (A₁ : Matrix n n R) (A₂ : Matrix m m R) (s : R) (F : LowRankFactor m n r R) :
    (lrSteinMult A₁ A₂ s F).eval = (s ^ 2) • F.eval + A₂ * F.eval * A₁ᵀ := by
  rw [lrSteinMult, eval_mk, transpose_fromCols, fromCols_mul_fromRows, transpose_smul,
    transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  simp only [Matrix.mul_assoc, eval]

/-- When `A₁.IsSymm`, vectorizing `(lrSteinMult A₁ A₂ s F).eval` gives
`(A₁ ⊗ₖ A₂ + (s ^ 2) • (1 ⊗ₖ 1)) *ᵥ F.eval.vec`. -/
theorem vec_eval_lrSteinMult_of_isSymm [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype r] [CommSemiring R] {A₁ : Matrix n n R} (hA₁ : A₁.IsSymm)
    (A₂ : Matrix m m R) (s : R) (F : LowRankFactor m n r R) :
    (lrSteinMult A₁ A₂ s F).eval.vec =
      (A₁ ⊗ₖ A₂ + (s ^ 2) • ((1 : Matrix n n R) ⊗ₖ (1 : Matrix m m R))) *ᵥ F.eval.vec := by
  rw [eval_lrSteinMult, hA₁.eq, add_comm, ← steinShiftMap_apply,
    vec_steinShiftMap_of_isSymm A₂ hA₁ (s ^ 2) F.eval]

/-- Cyclic small-matrix trace inner product `((F₁.Uᵀ * F₂.U) * (F₂.Vᵀ * F₁.V)).trace`. -/
@[expose]
def lrTraceProd [Fintype m] [Fintype n] [Fintype r₁] [Fintype r₂] [Semiring R]
    (F₁ : LowRankFactor m n r₁ R) (F₂ : LowRankFactor m n r₂ R) : R :=
  ((F₁.Uᵀ * F₂.U) * (F₂.Vᵀ * F₁.V)).trace

/-- Cyclic trace identity: `lrTraceProd F₁ F₂ = (F₁.evalᵀ * F₂.eval).trace`. -/
theorem lrTraceProd_eq_trace [Fintype m] [Fintype n] [Fintype r₁] [Fintype r₂] [CommSemiring R]
    (F₁ : LowRankFactor m n r₁ R) (F₂ : LowRankFactor m n r₂ R) :
    lrTraceProd F₁ F₂ = (F₁.evalᵀ * F₂.eval).trace := by
  rw [lrTraceProd, eval, eval, transpose_mul, transpose_transpose]
  calc ((F₁.Uᵀ * F₂.U) * (F₂.Vᵀ * F₁.V)).trace
      = (((F₁.Uᵀ * F₂.U) * F₂.Vᵀ) * F₁.V).trace := by simp only [Matrix.mul_assoc]
    _ = (F₁.V * ((F₁.Uᵀ * F₂.U) * F₂.Vᵀ)).trace := trace_mul_comm _ F₁.V
    _ = ((F₁.V * F₁.Uᵀ) * (F₂.U * F₂.Vᵀ)).trace := by simp only [Matrix.mul_assoc]

/-- Over `ℝ`, `lrTraceProd F₁ F₂ = F₁.eval.vec ⬝ᵥ F₂.eval.vec`. -/
theorem lrTraceProd_eq_dotProduct_vec [Fintype m] [Fintype n] [Fintype r₁] [Fintype r₂]
    (F₁ : LowRankFactor m n r₁ ℝ) (F₂ : LowRankFactor m n r₂ ℝ) :
    lrTraceProd F₁ F₂ = dotProduct F₁.eval.vec F₂.eval.vec := by
  rw [lrTraceProd_eq_trace, trace, dotProduct, Fintype.sum_prod_type]
  simp only [diag_apply, Matrix.mul_apply, transpose_apply, Matrix.vec]

end LowRankFactor

section PCGAndLRPCG

/-- State quadruple `(x, r, z, p)` of Vector Preconditioned Conjugate Gradient on `ι → ℝ`. -/
@[ext]
structure VectorPCGState (ι : Type*) where
  /-- Approximate solution vector `x_k`. -/
  x : ι → ℝ
  /-- Residual vector `r_k`. -/
  r : ι → ℝ
  /-- Preconditioned residual vector `z_k`. -/
  z : ι → ℝ
  /-- Search direction vector `p_k`. -/
  p : ι → ℝ

/-- Initial state of Vector Preconditioned Conjugate Gradient for `A *ᵥ x = b` from `x₀`. -/
@[expose]
def vectorPcgInit {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (M_inv : (ι → ℝ) → (ι → ℝ))
    (b x₀ : ι → ℝ) : VectorPCGState ι :=
  let r₀ := b - A *ᵥ x₀
  ⟨x₀, r₀, M_inv r₀, M_inv r₀⟩

/-- Single step of Vector Preconditioned Conjugate Gradient on `ι → ℝ`, fixing the state when
`S.r = 0`. -/
noncomputable def vectorPcgStep {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (M_inv : (ι → ℝ) → (ι → ℝ)) (S : VectorPCGState ι) : VectorPCGState ι := by
  classical
  exact if S.r = 0 then S else
    let t := A *ᵥ S.p
    let γ := dotProduct S.r S.z
    let α := γ / dotProduct S.p t
    let r' := S.r - α • t
    let z' := M_inv r'
    ⟨S.x + α • S.p, r', z', z' + (dotProduct r' z' / γ) • S.p⟩

/-- Fixed-point characterization of `PaperLib.Matrix.vectorPcgStep` when `S.r = 0`. -/
@[simp]
theorem vectorPcgStep_of_r_eq_zero {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (M_inv : (ι → ℝ) → (ι → ℝ)) {S : VectorPCGState ι} (hr : S.r = 0) :
    vectorPcgStep A M_inv S = S := by classical simp [vectorPcgStep, hr]

/-- Explicit update formula for `PaperLib.Matrix.vectorPcgStep` when `S.r ≠ 0`. -/
theorem vectorPcgStep_of_r_ne_zero {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (M_inv : (ι → ℝ) → (ι → ℝ)) {S : VectorPCGState ι} (hr : S.r ≠ 0) :
    vectorPcgStep A M_inv S =
      let t := A *ᵥ S.p
      let γ := dotProduct S.r S.z
      let α := γ / dotProduct S.p t
      let r' := S.r - α • t
      let z' := M_inv r'
      ⟨S.x + α • S.p, r', z', z' + (dotProduct r' z' / γ) • S.p⟩ := by
  classical
  change (if S.r = 0 then S else _) = _
  rw [ite_eq_right (fun h ↦ (hr h).elim)]

/-- The `k`-th iterate of Vector Preconditioned Conjugate Gradient on `ι → ℝ`. -/
@[expose]
noncomputable def vectorPcgIter {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (M_inv : (ι → ℝ) → (ι → ℝ)) (b x₀ : ι → ℝ) : ℕ → VectorPCGState ι
  | 0 => vectorPcgInit A M_inv b x₀
  | k + 1 => vectorPcgStep A M_inv (vectorPcgIter A M_inv b x₀ k)

@[simp, grind =]
theorem vectorPcgIter_zero {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (M_inv : (ι → ℝ) → (ι → ℝ)) (b x₀ : ι → ℝ) :
    vectorPcgIter A M_inv b x₀ 0 = vectorPcgInit A M_inv b x₀ := rfl

@[simp, grind =]
theorem vectorPcgIter_succ {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (M_inv : (ι → ℝ) → (ι → ℝ)) (b x₀ : ι → ℝ) (k : ℕ) :
    vectorPcgIter A M_inv b x₀ (k + 1) =
      vectorPcgStep A M_inv (vectorPcgIter A M_inv b x₀ k) := rfl

/-- State quadruple `(X, R, Z, P)` of Low-Rank Preconditioned Conjugate Gradient (`LRPCG`) over
Sigma-bundled finite-rank factor pairs `Σ r : ℕ, LowRankFactor m n (Fin r) ℝ`. -/
@[ext]
structure LRPCGState (m n : Type*) where
  /-- Low-rank approximate solution factor pair `X_k`. -/
  X : Σ r : ℕ, LowRankFactor m n (Fin r) ℝ
  /-- Low-rank residual factor pair `R_k`. -/
  R : Σ r : ℕ, LowRankFactor m n (Fin r) ℝ
  /-- Low-rank preconditioned residual factor pair `Z_k`. -/
  Z : Σ r : ℕ, LowRankFactor m n (Fin r) ℝ
  /-- Low-rank search direction factor pair `P_k`. -/
  P : Σ r : ℕ, LowRankFactor m n (Fin r) ℝ

/-- Initial state of Low-Rank Preconditioned Conjugate Gradient (`LRPCG`). -/
@[expose]
def lrpcgInit {m n : Type*} [Fintype m] [Fintype n]
    (A₁ : Matrix n n ℝ) (A₂ : Matrix m m ℝ) (s : ℝ)
    (trunc : ∀ {r : Type}, [Fintype r] → LowRankFactor m n r ℝ →
      Σ k : ℕ, LowRankFactor m n (Fin k) ℝ)
    (precon : (Σ k : ℕ, LowRankFactor m n (Fin k) ℝ) → Σ k : ℕ, LowRankFactor m n (Fin k) ℝ)
    (B X₀ : Σ k : ℕ, LowRankFactor m n (Fin k) ℝ) : LRPCGState m n :=
  let Q₀ := trunc (LowRankFactor.lrSteinMult A₁ A₂ s X₀.2)
  let R₀ := trunc (LowRankFactor.lrSum B.2 Q₀.2.lrNeg)
  let Z₀ := precon R₀
  ⟨X₀, R₀, Z₀, Z₀⟩

/-- Single step of Low-Rank Preconditioned Conjugate Gradient (`LRPCG`). -/
noncomputable def lrpcgStep {m n : Type*} [Fintype m] [Fintype n]
    (A₁ : Matrix n n ℝ) (A₂ : Matrix m m ℝ) (s : ℝ)
    (trunc : ∀ {r : Type}, [Fintype r] → LowRankFactor m n r ℝ →
      Σ k : ℕ, LowRankFactor m n (Fin k) ℝ)
    (precon : (Σ k : ℕ, LowRankFactor m n (Fin k) ℝ) → Σ k : ℕ, LowRankFactor m n (Fin k) ℝ)
    (S : LRPCGState m n) : LRPCGState m n := by
  classical
  exact if LowRankFactor.lrTraceProd S.R.2 S.R.2 = 0 then S else
    let T := trunc (LowRankFactor.lrSteinMult A₁ A₂ s S.P.2)
    let γ := LowRankFactor.lrTraceProd S.R.2 S.Z.2
    let α := γ / LowRankFactor.lrTraceProd S.P.2 T.2
    let X' := trunc (LowRankFactor.lrSum S.X.2 (S.P.2.lrScale α))
    let R' := trunc (LowRankFactor.lrSum S.R.2 (T.2.lrScale (-α)))
    let Z' := precon R'
    ⟨X', R', Z', trunc (LowRankFactor.lrSum Z'.2 (S.P.2.lrScale
      (LowRankFactor.lrTraceProd R'.2 Z'.2 / γ)))⟩

/-- Fixed-point characterization of `PaperLib.Matrix.lrpcgStep` when `lrTraceProd S.R.2 S.R.2 = 0`.
-/
@[simp]
theorem lrpcgStep_of_lrTraceProd_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    (A₁ : Matrix n n ℝ) (A₂ : Matrix m m ℝ) (s : ℝ)
    (trunc : ∀ {r : Type}, [Fintype r] → LowRankFactor m n r ℝ →
      Σ k : ℕ, LowRankFactor m n (Fin k) ℝ)
    (precon : (Σ k : ℕ, LowRankFactor m n (Fin k) ℝ) → Σ k : ℕ, LowRankFactor m n (Fin k) ℝ)
    {S : LRPCGState m n} (htr : LowRankFactor.lrTraceProd S.R.2 S.R.2 = 0) :
    lrpcgStep A₁ A₂ s trunc precon S = S := by
  classical
  change (if LowRankFactor.lrTraceProd S.R.2 S.R.2 = 0 then S else _) = S
  split_ifs
  rfl

/-- Explicit update formula for `PaperLib.Matrix.lrpcgStep` when `lrTraceProd S.R.2 S.R.2 ≠ 0`. -/
theorem lrpcgStep_of_lrTraceProd_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    (A₁ : Matrix n n ℝ) (A₂ : Matrix m m ℝ) (s : ℝ)
    (trunc : ∀ {r : Type}, [Fintype r] → LowRankFactor m n r ℝ →
      Σ k : ℕ, LowRankFactor m n (Fin k) ℝ)
    (precon : (Σ k : ℕ, LowRankFactor m n (Fin k) ℝ) → Σ k : ℕ, LowRankFactor m n (Fin k) ℝ)
    {S : LRPCGState m n} (htr : LowRankFactor.lrTraceProd S.R.2 S.R.2 ≠ 0) :
    lrpcgStep A₁ A₂ s trunc precon S =
      let T := trunc (LowRankFactor.lrSteinMult A₁ A₂ s S.P.2)
      let γ := LowRankFactor.lrTraceProd S.R.2 S.Z.2
      let α := γ / LowRankFactor.lrTraceProd S.P.2 T.2
      let X' := trunc (LowRankFactor.lrSum S.X.2 (S.P.2.lrScale α))
      let R' := trunc (LowRankFactor.lrSum S.R.2 (T.2.lrScale (-α)))
      let Z' := precon R'
      ⟨X', R', Z', trunc (LowRankFactor.lrSum Z'.2 (S.P.2.lrScale
        (LowRankFactor.lrTraceProd R'.2 Z'.2 / γ)))⟩ := by
  classical
  change (if LowRankFactor.lrTraceProd S.R.2 S.R.2 = 0 then S else _) = _
  rw [ite_eq_right (fun h ↦ (htr h).elim)]

/-- The `k`-th iterate of Low-Rank Preconditioned Conjugate Gradient (`LRPCG`). -/
@[expose]
noncomputable def lrpcgIter {m n : Type*} [Fintype m] [Fintype n]
    (A₁ : Matrix n n ℝ) (A₂ : Matrix m m ℝ) (s : ℝ)
    (trunc : ∀ {r : Type}, [Fintype r] → LowRankFactor m n r ℝ →
      Σ k : ℕ, LowRankFactor m n (Fin k) ℝ)
    (precon : (Σ k : ℕ, LowRankFactor m n (Fin k) ℝ) → Σ k : ℕ, LowRankFactor m n (Fin k) ℝ)
    (B X₀ : Σ k : ℕ, LowRankFactor m n (Fin k) ℝ) : ℕ → LRPCGState m n
  | 0 => lrpcgInit A₁ A₂ s trunc precon B X₀
  | k + 1 => lrpcgStep A₁ A₂ s trunc precon (lrpcgIter A₁ A₂ s trunc precon B X₀ k)

@[simp, grind =]
theorem lrpcgIter_zero {m n : Type*} [Fintype m] [Fintype n]
    (A₁ : Matrix n n ℝ) (A₂ : Matrix m m ℝ) (s : ℝ)
    (trunc : ∀ {r : Type}, [Fintype r] → LowRankFactor m n r ℝ →
      Σ k : ℕ, LowRankFactor m n (Fin k) ℝ)
    (precon : (Σ k : ℕ, LowRankFactor m n (Fin k) ℝ) → Σ k : ℕ, LowRankFactor m n (Fin k) ℝ)
    (B X₀ : Σ k : ℕ, LowRankFactor m n (Fin k) ℝ) :
    lrpcgIter A₁ A₂ s trunc precon B X₀ 0 = lrpcgInit A₁ A₂ s trunc precon B X₀ := rfl

@[simp, grind =]
theorem lrpcgIter_succ {m n : Type*} [Fintype m] [Fintype n]
    (A₁ : Matrix n n ℝ) (A₂ : Matrix m m ℝ) (s : ℝ)
    (trunc : ∀ {r : Type}, [Fintype r] → LowRankFactor m n r ℝ →
      Σ k : ℕ, LowRankFactor m n (Fin k) ℝ)
    (precon : (Σ k : ℕ, LowRankFactor m n (Fin k) ℝ) → Σ k : ℕ, LowRankFactor m n (Fin k) ℝ)
    (B X₀ : Σ k : ℕ, LowRankFactor m n (Fin k) ℝ) (k : ℕ) :
    lrpcgIter A₁ A₂ s trunc precon B X₀ (k + 1) =
      lrpcgStep A₁ A₂ s trunc precon (lrpcgIter A₁ A₂ s trunc precon B X₀ k) := rfl

/-- Vectorization map sending an `LRPCGState m n` to `VectorPCGState (n × m)`. -/
@[expose]
def LRPCGState.toVectorPCGState {m n : Type*} (S : LRPCGState m n) : VectorPCGState (n × m) :=
  ⟨S.X.2.eval.vec, S.R.2.eval.vec, S.Z.2.eval.vec, S.P.2.eval.vec⟩

@[simp, grind =]
theorem LRPCGState.toVectorPCGState_mk {m n : Type*}
    (X R Z P : Σ r : ℕ, LowRankFactor m n (Fin r) ℝ) :
    (LRPCGState.mk X R Z P).toVectorPCGState =
      ⟨X.2.eval.vec, R.2.eval.vec, Z.2.eval.vec, P.2.eval.vec⟩ := rfl

/-- Single-step vectorization simulation between `PaperLib.Matrix.lrpcgStep` and
`PaperLib.Matrix.vectorPcgStep`. -/
theorem lrpcgStep_vec_eq_vectorPcgStep {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A₁ : Matrix n n ℝ} (hA₁ : A₁.IsSymm)
    (A₂ : Matrix m m ℝ) (s : ℝ)
    {trunc : ∀ {r : Type}, [Fintype r] → LowRankFactor m n r ℝ →
      Σ k : ℕ, LowRankFactor m n (Fin k) ℝ}
    (htrunc : ∀ {r : Type} [Fintype r] (F : LowRankFactor m n r ℝ), (trunc F).2.eval = F.eval)
    {precon : (Σ k : ℕ, LowRankFactor m n (Fin k) ℝ) → Σ k : ℕ, LowRankFactor m n (Fin k) ℝ}
    {M_inv : (n × m → ℝ) → (n × m → ℝ)}
    (hprecon : ∀ G : Σ k : ℕ, LowRankFactor m n (Fin k) ℝ,
      (precon G).2.eval.vec = M_inv G.2.eval.vec)
    (S : LRPCGState m n) :
    (lrpcgStep A₁ A₂ s trunc precon S).toVectorPCGState =
      vectorPcgStep (A₁ ⊗ₖ A₂ + (s ^ 2) • ((1 : Matrix n n ℝ) ⊗ₖ (1 : Matrix m m ℝ)))
        M_inv S.toVectorPCGState := by
  -- Step 1: Match the zero-residual stopping condition.
  have hr_zero_iff : LowRankFactor.lrTraceProd S.R.2 S.R.2 = 0 ↔ S.R.2.eval.vec = 0 := by
    rw [LowRankFactor.lrTraceProd_eq_dotProduct_vec]
    simpa only [star_trivial] using dotProduct_self_star_eq_zero (v := S.R.2.eval.vec)
  by_cases hr0 : S.R.2.eval.vec = 0
  · rw [lrpcgStep_of_lrTraceProd_eq_zero _ _ _ _ _ (hr_zero_iff.mpr hr0),
      vectorPcgStep_of_r_eq_zero _ _ hr0]
  -- Step 2: Vectorize the nonzero-residual step scalars and updated state components.
  · have htr_ne : LowRankFactor.lrTraceProd S.R.2 S.R.2 ≠ 0 := fun h ↦ hr0 (hr_zero_iff.mp h)
    rw [lrpcgStep_of_lrTraceProd_ne_zero _ _ _ _ _ htr_ne,
      vectorPcgStep_of_r_ne_zero _ _ hr0]
    dsimp only [LRPCGState.toVectorPCGState]
    set K := A₁ ⊗ₖ A₂ + (s ^ 2) • ((1 : Matrix n n ℝ) ⊗ₖ (1 : Matrix m m ℝ))
    let T := trunc (LowRankFactor.lrSteinMult A₁ A₂ s S.P.2)
    have hT_vec : T.2.eval.vec = K *ᵥ S.P.2.eval.vec := by
      dsimp [T, K]; rw [htrunc, LowRankFactor.vec_eval_lrSteinMult_of_isSymm hA₁ A₂ s S.P.2]
    have hγ := LowRankFactor.lrTraceProd_eq_dotProduct_vec S.R.2 S.Z.2
    have hPT : LowRankFactor.lrTraceProd S.P.2 T.2 =
        dotProduct S.P.2.eval.vec (K *ᵥ S.P.2.eval.vec) := by
      rw [LowRankFactor.lrTraceProd_eq_dotProduct_vec, hT_vec]
    set γ := dotProduct S.R.2.eval.vec S.Z.2.eval.vec
    set α := γ / dotProduct S.P.2.eval.vec (K *ᵥ S.P.2.eval.vec)
    let α_lr := LowRankFactor.lrTraceProd S.R.2 S.Z.2 / LowRankFactor.lrTraceProd S.P.2 T.2
    have hα : α_lr = α := by dsimp [α_lr]; rw [hγ, hPT]
    let X' := trunc (LowRankFactor.lrSum S.X.2 (S.P.2.lrScale α_lr))
    let R' := trunc (LowRankFactor.lrSum S.R.2 (T.2.lrScale (-α_lr)))
    let Z' := precon R'
    have hX'_vec : X'.2.eval.vec = S.X.2.eval.vec + α • S.P.2.eval.vec := by
      dsimp [X']; rw [htrunc, LowRankFactor.eval_lrSum, LowRankFactor.eval_lrScale, vec_add,
        vec_smul, hα]
    have hR'_vec : R'.2.eval.vec = S.R.2.eval.vec - α • (K *ᵥ S.P.2.eval.vec) := by
      dsimp [R']; rw [htrunc, LowRankFactor.eval_lrSum, LowRankFactor.eval_lrScale, hα, neg_smul,
        ← sub_eq_add_neg, vec_sub, vec_smul, hT_vec]
    have hZ'_vec : Z'.2.eval.vec = M_inv (S.R.2.eval.vec - α • (K *ᵥ S.P.2.eval.vec)) := by
      dsimp [Z']; rw [hprecon, hR'_vec]
    have hRZ' : LowRankFactor.lrTraceProd R'.2 Z'.2 =
        dotProduct (S.R.2.eval.vec - α • (K *ᵥ S.P.2.eval.vec))
          (M_inv (S.R.2.eval.vec - α • (K *ᵥ S.P.2.eval.vec))) := by
      rw [LowRankFactor.lrTraceProd_eq_dotProduct_vec, hR'_vec, hZ'_vec]
    let P' := trunc (LowRankFactor.lrSum Z'.2 (S.P.2.lrScale
      (LowRankFactor.lrTraceProd R'.2 Z'.2 / LowRankFactor.lrTraceProd S.R.2 S.Z.2)))
    have hP'_vec : P'.2.eval.vec =
        M_inv (S.R.2.eval.vec - α • (K *ᵥ S.P.2.eval.vec)) +
          (dotProduct (S.R.2.eval.vec - α • (K *ᵥ S.P.2.eval.vec))
            (M_inv (S.R.2.eval.vec - α • (K *ᵥ S.P.2.eval.vec))) / γ) • S.P.2.eval.vec := by
      dsimp [P']
      rw [htrunc, LowRankFactor.eval_lrSum, LowRankFactor.eval_lrScale, vec_add, vec_smul,
        hZ'_vec, hRZ', hγ]
    change VectorPCGState.mk X'.2.eval.vec R'.2.eval.vec Z'.2.eval.vec P'.2.eval.vec =
      VectorPCGState.mk (S.X.2.eval.vec + α • S.P.2.eval.vec)
        (S.R.2.eval.vec - α • (K *ᵥ S.P.2.eval.vec))
        (M_inv (S.R.2.eval.vec - α • (K *ᵥ S.P.2.eval.vec)))
        (M_inv (S.R.2.eval.vec - α • (K *ᵥ S.P.2.eval.vec)) +
          (dotProduct (S.R.2.eval.vec - α • (K *ᵥ S.P.2.eval.vec))
            (M_inv (S.R.2.eval.vec - α • (K *ᵥ S.P.2.eval.vec))) / γ) • S.P.2.eval.vec)
    rw [hX'_vec, hR'_vec, hZ'_vec, hP'_vec]

/-- **Exact Vectorization Simulation Theorem (`LRPCG` = `VectorPCG`)**: whenever `trunc` preserves
`eval` and `precon` simulates `M_inv` under vectorization, `lrpcgIter` vectorizes at every step
`k : ℕ` to `vectorPcgIter` on `K = A₁ ⊗ₖ A₂ + (s ^ 2) • (1 ⊗ₖ 1)`. -/
theorem lrpcgIter_vec_eq_vectorPcgIter {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A₁ : Matrix n n ℝ} (hA₁ : A₁.IsSymm)
    (A₂ : Matrix m m ℝ) (s : ℝ)
    {trunc : ∀ {r : Type}, [Fintype r] → LowRankFactor m n r ℝ →
      Σ k : ℕ, LowRankFactor m n (Fin k) ℝ}
    (htrunc : ∀ {r : Type} [Fintype r] (F : LowRankFactor m n r ℝ), (trunc F).2.eval = F.eval)
    {precon : (Σ k : ℕ, LowRankFactor m n (Fin k) ℝ) → Σ k : ℕ, LowRankFactor m n (Fin k) ℝ}
    {M_inv : (n × m → ℝ) → (n × m → ℝ)}
    (hprecon : ∀ G : Σ k : ℕ, LowRankFactor m n (Fin k) ℝ,
      (precon G).2.eval.vec = M_inv G.2.eval.vec)
    (B X₀ : Σ k : ℕ, LowRankFactor m n (Fin k) ℝ) (k : ℕ) :
    (lrpcgIter A₁ A₂ s trunc precon B X₀ k).toVectorPCGState =
      vectorPcgIter (A₁ ⊗ₖ A₂ + (s ^ 2) • ((1 : Matrix n n ℝ) ⊗ₖ (1 : Matrix m m ℝ)))
        M_inv B.2.eval.vec X₀.2.eval.vec k := by
  induction k with
  | zero =>
    rw [lrpcgIter_zero, vectorPcgIter_zero]
    dsimp only [lrpcgInit, vectorPcgInit, LRPCGState.toVectorPCGState]
    have hR₀ : (trunc (LowRankFactor.lrSum B.2
        (trunc (LowRankFactor.lrSteinMult A₁ A₂ s X₀.2)).2.lrNeg)).2.eval.vec =
        B.2.eval.vec -
          (A₁ ⊗ₖ A₂ + (s ^ 2) • ((1 : Matrix n n ℝ) ⊗ₖ (1 : Matrix m m ℝ))) *ᵥ X₀.2.eval.vec := by
      rw [htrunc, LowRankFactor.eval_lrSum, LowRankFactor.eval_lrNeg, htrunc, ← sub_eq_add_neg,
        vec_sub, LowRankFactor.vec_eval_lrSteinMult_of_isSymm hA₁ A₂ s X₀.2]
    ext <;> simp only [hprecon, hR₀]
  | succ k ih =>
    rw [lrpcgIter_succ, vectorPcgIter_succ,
      lrpcgStep_vec_eq_vectorPcgStep hA₁ A₂ s htrunc hprecon, ih]

end PCGAndLRPCG

/-! ### 2. Internal `Fin 2` non-vacuity and sharpness witnesses -/

section FinTwoWitnesses

private lemma eigenvalues_diagonal_fin_two {a b : ℝ} (hab : a ≤ b) :
    ∀ h : (diagonal ![a, b]).IsSymm, h.maxEigenvalue = b ∧ h.minEigenvalue = a := by
  intro h
  have hquad : ∀ c : Fin 2 → ℝ,
      dotProduct c (diagonal ![a, b] *ᵥ c) = a * c 0 ^ 2 + b * c 1 ^ 2 := fun c ↦ by
    simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
  constructor
  · refine le_antisymm
      (h.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
        rw [hquad c]; simp only [dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (c 0)]) ?_
    have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by have := congr_fun h0 1; norm_num at this
    have heig : diagonal ![a, b] *ᵥ ![0, 1] = b • ![0, 1] := by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    exact (h.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2
  · refine le_antisymm ?_
      (h.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
        rw [hquad c]; simp only [dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (c 1)])
    have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; norm_num at this
    have heig : diagonal ![a, b] *ᵥ ![1, 0] = a • ![1, 0] := by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    exact (h.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1

private theorem exists_stein_spectralCond_sharpness_fin_two :
    ∃ (A A₀ B : Matrix (Fin 2) (Fin 2) ℝ)
      (hA : A.PosSemidef) (hA₀ : A₀.PosSemidef) (hB : B.PosSemidef),
      A.PosDef ∧ ¬ A₀.PosDef ∧ B.PosDef ∧
      steinShiftMap A B 1 1 = diagonal ![2, 7] ∧
      (hA.posDef_kronecker_add_smul_one hB one_pos).spectralCond = 7 / 2 ∧
      1 + hB.isHermitian.isSymm.maxEigenvalue * hA.isHermitian.isSymm.maxEigenvalue / 1 = 7 ∧
      (hA₀.posDef_kronecker_add_smul_one hB one_pos).spectralCond = 7 ∧
      1 + hB.isHermitian.isSymm.maxEigenvalue * hA₀.isHermitian.isSymm.maxEigenvalue / 1 = 7 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 3]
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 3]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  have hA_pd : A.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hB_pd : B.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hA := hA_pd.posSemidef
  have hB := hB_pd.posSemidef
  have hA₀ : A₀.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hA₀_not_pd : ¬ A₀.PosDef := by rw [posDef_diagonal_iff]; push Not; exact ⟨0, by norm_num⟩
  have hshift : steinShiftMap A B 1 1 = diagonal ![2, 7] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, steinShiftMap_apply] <;> norm_num
  obtain ⟨hA_max, hA_min⟩ := eigenvalues_diagonal_fin_two (a := 1) (b := 3) (by norm_num)
    hA.isHermitian.isSymm
  obtain ⟨hA₀_max, hA₀_min⟩ := eigenvalues_diagonal_fin_two (a := 0) (b := 3) (by norm_num)
    hA₀.isHermitian.isSymm
  obtain ⟨hB_max, hB_min⟩ := eigenvalues_diagonal_fin_two (a := 1) (b := 2) (by norm_num)
    hB.isHermitian.isSymm
  refine ⟨A, A₀, B, hA, hA₀, hB, hA_pd, hA₀_not_pd, hB_pd, hshift, ?_, ?_, ?_, ?_⟩
  · rw [hA.spectralCond_kronecker_add_smul_one hB one_pos, hB_max, hA_max, hB_min, hA_min]; norm_num
  · rw [hB_max, hA_max]; norm_num
  · rw [hA₀.spectralCond_kronecker_add_smul_one hB one_pos, hB_max, hA₀_max, hB_min, hA₀_min]
    norm_num
  · rw [hB_max, hA₀_max]; norm_num

private noncomputable def reindexTrunc {m n : Type*} {r : Type} [Fintype r]
    (F : LowRankFactor m n r ℝ) : Σ k : ℕ, LowRankFactor m n (Fin k) ℝ :=
  let σ := (Fintype.equivFin r).symm
  ⟨Fintype.card r, ⟨F.U.submatrix id σ, F.V.submatrix id σ⟩⟩

private lemma eval_reindexTrunc {m n : Type*} {r : Type} [Fintype r]
    (F : LowRankFactor m n r ℝ) : (reindexTrunc F).2.eval = F.eval := by
  ext i j
  simp only [reindexTrunc, LowRankFactor.eval, Matrix.mul_apply, transpose_apply]
  exact Fintype.sum_equiv (Fintype.equivFin r).symm _ _ fun _ ↦ rfl

private theorem exists_smith_cayley_lrpcg_witness_fin_two :
    ∃ (A_s A : Matrix (Fin 2) (Fin 2) ℝ)
      (trunc : ∀ {r : Type}, [Fintype r] → LowRankFactor (Fin 2) (Fin 2) r ℝ →
        Σ k : ℕ, LowRankFactor (Fin 2) (Fin 2) (Fin k) ℝ)
      (B_lr X₀_lr : Σ k : ℕ, LowRankFactor (Fin 2) (Fin 2) (Fin k) ℝ),
      squaredSmithIter A_s A_s 1 2 = smithIter A_s A_s 1 3 ∧
      squaredSmithIter A_s A_s 1 2 = (85 / 64 : ℝ) • 1 ∧
      rectSteinSeries A_s A_s 1 = (4 / 3 : ℝ) • 1 ∧
      A.PosDef ∧ (cayleyLeft 1 A).IsSchurStable ∧
      cayleyLeft 1 A = diagonal ![0, -1 / 2] ∧
      (∀ X C : Matrix (Fin 2) (Fin 2) ℝ,
        A * X + X * A = C ↔
          steinSubMap (cayleyLeft 1 A) (cayleyRight 1 A) X =
            (2 : ℝ) • ((1 + A)⁻¹ * C * (1 + A)⁻¹)) ∧
      (vectorPcgInit (A ⊗ₖ A + ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ 1)) id
        B_lr.2.eval.vec X₀_lr.2.eval.vec).r ≠ 0 ∧
      (∀ k : ℕ,
        (lrpcgIter A A 1 trunc id B_lr X₀_lr k).toVectorPCGState =
          vectorPcgIter (A ⊗ₖ A + ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ 1)) id
            B_lr.2.eval.vec X₀_lr.2.eval.vec k) := by
  let A_s : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 3]
  have hA_pd : A.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hAs_schur : A_s.IsSchurStable := isSchurStable_smul_one (by norm_num)
  have hsq_val : squaredSmithIter A_s A_s 1 2 = (85 / 64 : ℝ) • 1 := by
    rw [squaredSmithIter_eq_sum]; ext i j
    fin_cases i <;> fin_cases j <;> simp [A_s, Finset.sum_range_succ, smul_pow] <;> norm_num
  have hser_val : rectSteinSeries A_s A_s 1 = (4 / 3 : ℝ) • 1 := by
    symm
    refine hAs_schur.eq_rectSteinSeries_of_steinSubMap_eq hAs_schur ?_
    ext i j
    fin_cases i <;> fin_cases j
    · simp [A_s, steinSubMap_apply]; norm_num
    · simp [A_s, steinSubMap_apply]
    · simp [A_s, steinSubMap_apply]
    · simp [A_s, steinSubMap_apply]; norm_num
  have hcay_val : cayleyLeft 1 A = diagonal ![0, -1 / 2] := by
    have hinv : ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A)⁻¹ = diagonal ![1 / 2, 1 / 4] := by
      refine inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]; all_goals norm_num
    rw [cayleyLeft_def, hinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]; norm_num
  have hcay_iff : ∀ X C : Matrix (Fin 2) (Fin 2) ℝ,
      A * X + X * A = C ↔ steinSubMap (cayleyLeft 1 A) (cayleyRight 1 A) X =
        (2 : ℝ) • ((1 + A)⁻¹ * C * (1 + A)⁻¹) := fun X C ↦ by
    simpa only [one_smul, mul_one] using sylvester_iff_steinSubMap_cayley two_ne_zero one_ne_zero
      (hA_pd.isUnit_smul_one_add one_pos) (hA_pd.isUnit_smul_one_add one_pos) X C
  let B_lr : Σ k : ℕ, LowRankFactor (Fin 2) (Fin 2) (Fin k) ℝ :=
    ⟨1, ⟨Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1⟩⟩
  let X₀_lr : Σ k : ℕ, LowRankFactor (Fin 2) (Fin 2) (Fin k) ℝ := ⟨1, ⟨0, 0⟩⟩
  have hr₀_ne : (vectorPcgInit (A ⊗ₖ A + ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ 1)) id
      B_lr.2.eval.vec X₀_lr.2.eval.vec).r ≠ 0 := by
    have hX0 : X₀_lr.2.eval.vec = 0 := by ext ⟨j, i⟩; simp [X₀_lr, LowRankFactor.eval]
    intro h0
    have h00 := congr_fun h0 (0, 0)
    simp only [vectorPcgInit, hX0, mulVec_zero, sub_zero, Pi.zero_apply] at h00
    simp [B_lr, LowRankFactor.eval, Matrix.mul_apply] at h00
  have hsim : ∀ k : ℕ,
      (lrpcgIter A A 1 (@reindexTrunc (Fin 2) (Fin 2)) id B_lr X₀_lr k).toVectorPCGState =
        vectorPcgIter (A ⊗ₖ A + ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ 1)) id
          B_lr.2.eval.vec X₀_lr.2.eval.vec k := fun k ↦ by
    simpa only [one_pow, one_smul] using
      lrpcgIter_vec_eq_vectorPcgIter hA_pd.isHermitian.isSymm A 1
        (@eval_reindexTrunc (Fin 2) (Fin 2)) (fun _ ↦ rfl) B_lr X₀_lr k
  exact ⟨A_s, A, @reindexTrunc (Fin 2) (Fin 2), B_lr, X₀_lr,
    squaredSmithIter_eq_smithIter A_s A_s 1 2, hsq_val, hser_val, hA_pd,
    hA_pd.isSchurStable_cayleyLeft one_pos, hcay_val, hcay_iff, hr₀_ne, hsim⟩

end FinTwoWitnesses

end PaperLib.Matrix
