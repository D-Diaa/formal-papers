module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Loewner-Monotone Matrix Norms and Uniformly Elliptic Matrix Classes

Paper-independent theory of real matrix double contraction, Loewner-monotone norms on finite
real square matrices, canonical Frobenius and spectral instances, quadratic-form domination, and
uniformly elliptic positive-semidefinite matrix classes inside `namespace Matrix`.

## Main declarations

* `Matrix.doubleContract`: entrywise double contraction `∑ i, ∑ j, A i j * B i j` of real
  matrices, with symmetry, bilinearity, positivity, trace representation, Cauchy–Schwarz bound,
  and rank-one outer product evaluation `Matrix.doubleContract_vecMulVec`.
* `Matrix.LoewnerMonotoneNorm`: norms on `Matrix n n ℝ` that are monotone with respect to the
  Loewner order on positive-semidefinite matrices, together with `CoeFun` coercion, norm axioms,
  and quadratic-form domination `Matrix.LoewnerMonotoneNorm.exists_quad_bound`.
* `Matrix.frobeniusLoewnerNorm`, `Matrix.spectralLoewnerNorm`: canonical Frobenius and spectral
  instances of `Matrix.LoewnerMonotoneNorm`, with sharp constant-one quadratic bounds
  `Matrix.quad_le_frobeniusLoewnerNorm` and `Matrix.quad_le_spectralLoewnerNorm`.
* `Matrix.EllipticMatrixSet`: the class of positive-semidefinite matrices `M : Matrix n n ℝ`
  satisfying `a * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (M *ᵥ ξ)` and `b * (ξ ⬝ᵥ (M *ᵥ ξ)) ≤ ‖ξ‖ ^ 2` for all
  `ξ : EuclideanSpace ℝ n`, together with membership characterizations, nonemptiness, convexity,
  closedness, and strict positive definiteness for `0 < a`.
* Non-degenerate `2 × 2` diagonal witnesses illustrating membership, non-membership, and exact
  Frobenius and spectral norms.

## Axioms

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Matrix Double Contraction -/

section DoubleContract

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Entrywise double contraction `∑ i, ∑ j, A i j * B i j` of two real matrices. -/
def doubleContract (A B : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

/-- Definitional expansion of `Matrix.doubleContract`. -/
theorem doubleContract_def (A B : Matrix m n ℝ) :
    doubleContract A B = ∑ i, ∑ j, A i j * B i j := by rfl

/-- Double contraction is symmetric. -/
theorem doubleContract_symm (A B : Matrix m n ℝ) :
    doubleContract A B = doubleContract B A := by
  simp only [doubleContract_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Double contraction with zero on the left vanishes. -/
@[simp] theorem doubleContract_zero_left (B : Matrix m n ℝ) :
    doubleContract (0 : Matrix m n ℝ) B = 0 := by
  simp [doubleContract_def]

/-- Double contraction with zero on the right vanishes. -/
@[simp] theorem doubleContract_zero_right (A : Matrix m n ℝ) :
    doubleContract A (0 : Matrix m n ℝ) = 0 := by
  simp [doubleContract_def]

/-- Double contraction is additive in the first argument. -/
theorem doubleContract_add_left (A B C : Matrix m n ℝ) :
    doubleContract (A + B) C = doubleContract A C + doubleContract B C := by
  simp only [doubleContract_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Double contraction is additive in the second argument. -/
theorem doubleContract_add_right (A B C : Matrix m n ℝ) :
    doubleContract A (B + C) = doubleContract A B + doubleContract A C := by
  rw [doubleContract_symm, doubleContract_add_left, doubleContract_symm B, doubleContract_symm C]

/-- Double contraction is homogeneous in the first argument. -/
theorem doubleContract_smul_left (c : ℝ) (A B : Matrix m n ℝ) :
    doubleContract (c • A) B = c * doubleContract A B := by
  simp only [doubleContract_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Double contraction is homogeneous in the second argument. -/
theorem doubleContract_smul_right (c : ℝ) (A B : Matrix m n ℝ) :
    doubleContract A (c • B) = c * doubleContract A B := by
  rw [doubleContract_symm, doubleContract_smul_left, doubleContract_symm]

/-- Double contraction negates under negation of the first argument. -/
@[simp] theorem doubleContract_neg_left (A B : Matrix m n ℝ) :
    doubleContract (-A) B = -doubleContract A B := by
  simpa using doubleContract_smul_left (-1) A B

/-- Double contraction negates under negation of the second argument. -/
@[simp] theorem doubleContract_neg_right (A B : Matrix m n ℝ) :
    doubleContract A (-B) = -doubleContract A B := by
  simpa using doubleContract_smul_right (-1) A B

/-- Double contraction distributes over subtraction in the first argument. -/
theorem doubleContract_sub_left (A B C : Matrix m n ℝ) :
    doubleContract (A - B) C = doubleContract A C - doubleContract B C := by
  rw [sub_eq_add_neg, doubleContract_add_left, doubleContract_neg_left, ← sub_eq_add_neg]

/-- Double contraction distributes over subtraction in the second argument. -/
theorem doubleContract_sub_right (A B C : Matrix m n ℝ) :
    doubleContract A (B - C) = doubleContract A B - doubleContract A C := by
  rw [sub_eq_add_neg, doubleContract_add_right, doubleContract_neg_right, ← sub_eq_add_neg]

/-- Self double contraction is nonnegative. -/
theorem doubleContract_self_nonneg (A : Matrix m n ℝ) :
    0 ≤ doubleContract A A := by
  rw [doubleContract_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)

/-- Self double contraction vanishes if and only if the matrix is zero. -/
@[simp] theorem doubleContract_self_eq_zero_iff (A : Matrix m n ℝ) :
    doubleContract A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [doubleContract_def] at h
    have hi : ∀ i ∈ (Finset.univ : Finset m), ∑ j : n, A i j * A i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)).mp h
    ext i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (A i k)).mp
      (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hj
  · rintro rfl
    exact doubleContract_zero_left 0

/-- Double contraction equals `trace (Aᵀ * B)`. -/
theorem doubleContract_eq_trace_transpose_mul (A B : Matrix m n ℝ) :
    doubleContract A B = (Aᵀ * B).trace := by
  rw [doubleContract_def, Finset.sum_comm]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- Double contraction equals `trace (A * Bᵀ)`. -/
theorem doubleContract_eq_trace_mul_transpose (A B : Matrix m n ℝ) :
    doubleContract A B = (A * Bᵀ).trace := by
  rw [doubleContract_def]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- Double contraction is invariant under transposing both matrices. -/
theorem doubleContract_transpose (A B : Matrix m n ℝ) :
    doubleContract Aᵀ Bᵀ = doubleContract A B := by
  rw [doubleContract_def, doubleContract_def, Finset.sum_comm]
  rfl

/-- Double contraction against a rank-one outer product `vecMulVec ξ ζ` evaluates the bilinear
form `ξ ⬝ᵥ (M *ᵥ ζ)`. -/
theorem doubleContract_vecMulVec (M : Matrix m n ℝ) (ξ : m → ℝ) (ζ : n → ℝ) :
    doubleContract M (Matrix.vecMulVec ξ ζ) = ξ ⬝ᵥ (M *ᵥ ζ) := by
  rw [doubleContract_def]
  simp only [Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Cauchy–Schwarz inequality for matrix double contraction. -/
theorem abs_doubleContract_le_mul_sqrt (A B : Matrix m n ℝ) :
    |doubleContract A B| ≤ Real.sqrt (doubleContract A A) * Real.sqrt (doubleContract B B) := by
  have hsq : (doubleContract A B) ^ 2 ≤ doubleContract A A * doubleContract B B := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (m × n)))
      (f := fun p ↦ A p.1 p.2) (g := fun p ↦ B p.1 p.2)
    simpa only [doubleContract_def, Fintype.sum_prod_type, sq] using hcs
  rw [← sq_abs] at hsq
  have hsqrt : |doubleContract A B| ≤ Real.sqrt (doubleContract A A * doubleContract B B) := by
    rw [← Real.sqrt_sq (abs_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (doubleContract_self_nonneg A)] at hsqrt

end DoubleContract

/-! ### 2. Loewner-Monotone Matrix Norms -/

section LoewnerNorm

/-- A norm on `Matrix n n ℝ` that is monotone with respect to the Loewner partial order on
positive-semidefinite matrices: whenever `A` and `B - A` are positive semidefinite,
`toFun A ≤ toFun B`. -/
@[ext]
structure LoewnerMonotoneNorm (n : Type*) [Fintype n] where
  /-- The underlying real-valued matrix norm. -/
  toFun : Matrix n n ℝ → ℝ
  /-- Nonnegativity on all matrices. -/
  nonneg : ∀ A, 0 ≤ toFun A
  /-- Definiteness: vanishing if and only if the matrix is zero. -/
  eq_zero_iff : ∀ A, toFun A = 0 ↔ A = 0
  /-- Absolute homogeneity under real scalar multiplication. -/
  smul : ∀ (c : ℝ) (A : Matrix n n ℝ), toFun (c • A) = |c| * toFun A
  /-- Subadditivity (triangle inequality). -/
  add_le : ∀ A B, toFun (A + B) ≤ toFun A + toFun B
  /-- Loewner monotonicity on the positive-semidefinite cone. -/
  mono_loewner : ∀ {A B : Matrix n n ℝ}, A.PosSemidef → (B - A).PosSemidef → toFun A ≤ toFun B

attribute [coe] LoewnerMonotoneNorm.toFun

instance instCoeFunLoewnerMonotoneNorm {n : Type*} [Fintype n] :
    CoeFun (LoewnerMonotoneNorm n) (fun _ ↦ Matrix n n ℝ → ℝ) where
  coe := LoewnerMonotoneNorm.toFun

namespace LoewnerMonotoneNorm

variable {n : Type*} [Fintype n]

/-- Evaluation of a constructed `LoewnerMonotoneNorm` equals its underlying function. -/
@[simp] theorem coe_mk (f : Matrix n n ℝ → ℝ)
    (h1 : ∀ A, 0 ≤ f A)
    (h2 : ∀ A, f A = 0 ↔ A = 0)
    (h3 : ∀ (c : ℝ) (A : Matrix n n ℝ), f (c • A) = |c| * f A)
    (h4 : ∀ A B, f (A + B) ≤ f A + f B)
    (h5 : ∀ {A B : Matrix n n ℝ}, A.PosSemidef → (B - A).PosSemidef → f A ≤ f B) :
    (LoewnerMonotoneNorm.mk f h1 h2 h3 h4 h5 : Matrix n n ℝ → ℝ) = f := by rfl

/-- Any Loewner-monotone norm vanishes at the zero matrix. -/
@[simp] theorem zero (N : LoewnerMonotoneNorm n) : N 0 = 0 :=
  (N.eq_zero_iff 0).mpr rfl

/-- Any Loewner-monotone norm is even: `N (-A) = N A`. -/
@[simp] theorem neg (N : LoewnerMonotoneNorm n) (A : Matrix n n ℝ) : N (-A) = N A := by
  simpa using N.smul (-1) A

/-- Triangle inequality for matrix differences. -/
theorem sub_le (N : LoewnerMonotoneNorm n) (A B : Matrix n n ℝ) :
    N (A - B) ≤ N A + N B := by
  rw [sub_eq_add_neg]
  exact (N.add_le A (-B)).trans_eq (by rw [N.neg])

/-- Reverse triangle inequality for any Loewner-monotone norm. -/
theorem abs_sub_le (N : LoewnerMonotoneNorm n) (A B : Matrix n n ℝ) :
    |N A - N B| ≤ N (A - B) := by
  rw [abs_le]
  constructor
  · have h := N.add_le A (B - A)
    rw [add_sub_cancel] at h
    have hrev : N (B - A) = N (A - B) := by
      rw [← N.neg (A - B), neg_sub]
    linarith
  · have h := N.add_le B (A - B)
    rw [add_sub_cancel] at h
    linarith

/-- Any Loewner-monotone norm is strictly positive on nonzero matrices. -/
theorem pos_of_ne_zero (N : LoewnerMonotoneNorm n) {A : Matrix n n ℝ} (hA : A ≠ 0) :
    0 < N A :=
  lt_of_le_of_ne (N.nonneg A) (Ne.symm ((N.eq_zero_iff A).not.mpr hA))

/-- On a nonempty index type, any Loewner-monotone norm is strictly positive at the identity
matrix. -/
theorem one_pos [DecidableEq n] [Nonempty n] (N : LoewnerMonotoneNorm n) :
    0 < N (1 : Matrix n n ℝ) :=
  N.pos_of_ne_zero one_ne_zero

end LoewnerMonotoneNorm

/-! ### 3. Canonical Frobenius and Spectral Loewner-Monotone Norms -/

private theorem doubleContract_posSemidef_mono {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hsub : (B - A).PosSemidef) :
    doubleContract A A ≤ doubleContract B B := by
  have hB : B.PosSemidef := by
    simpa [add_sub_cancel] using hA.add hsub
  have hAsymm : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hBsymm : Bᵀ = B := Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
  have hdiff : doubleContract B B - doubleContract A A = ((B - A) * (B + A)).trace := by
    rw [doubleContract_eq_trace_transpose_mul, doubleContract_eq_trace_transpose_mul,
      hAsymm, hBsymm, sub_mul, mul_add, mul_add, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_mul_comm B A]
    ring
  have htr : 0 ≤ ((B - A) * (B + A)).trace :=
    Matrix.PosSemidef.trace_mul_nonneg hsub (hB.add hA)
  linarith

/-- The Frobenius norm `A ↦ √(doubleContract A A)` as a `LoewnerMonotoneNorm`. -/
noncomputable def frobeniusLoewnerNorm (n : Type*) [Fintype n] : LoewnerMonotoneNorm n where
  toFun A := Real.sqrt (doubleContract A A)
  nonneg _ := Real.sqrt_nonneg _
  eq_zero_iff A := by
    rw [Real.sqrt_eq_zero (doubleContract_self_nonneg A), doubleContract_self_eq_zero_iff]
  smul c A := by
    rw [doubleContract_smul_left, doubleContract_smul_right, ← mul_assoc, ← sq,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  add_le A B := by
    have hnn : 0 ≤ Real.sqrt (doubleContract A A) + Real.sqrt (doubleContract B B) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    have hcs : doubleContract A B ≤
        Real.sqrt (doubleContract A A) * Real.sqrt (doubleContract B B) :=
      (le_abs_self _).trans (abs_doubleContract_le_mul_sqrt A B)
    have hexp : doubleContract (A + B) (A + B) =
        doubleContract A A + 2 * doubleContract A B + doubleContract B B := by
      rw [doubleContract_add_left, doubleContract_add_right, doubleContract_add_right,
        doubleContract_symm B A]
      ring
    rw [hexp, add_sq, Real.sq_sqrt (doubleContract_self_nonneg A),
      Real.sq_sqrt (doubleContract_self_nonneg B)]
    linarith
  mono_loewner hA hsub := Real.sqrt_le_sqrt (doubleContract_posSemidef_mono hA hsub)

/-- Evaluation formula for `Matrix.frobeniusLoewnerNorm`. -/
@[simp] theorem frobeniusLoewnerNorm_apply {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    frobeniusLoewnerNorm n A = Real.sqrt (doubleContract A A) := by rfl

/-- The squared Frobenius norm equals the self double contraction. -/
theorem frobeniusLoewnerNorm_sq {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    (frobeniusLoewnerNorm n A) ^ 2 = doubleContract A A :=
  Real.sq_sqrt (doubleContract_self_nonneg A)

/-- The Frobenius norm of the `n × n` identity matrix is `√(card n)`. -/
theorem frobeniusLoewnerNorm_one (n : Type*) [Fintype n] [DecidableEq n] :
    frobeniusLoewnerNorm n (1 : Matrix n n ℝ) = Real.sqrt (Fintype.card n) := by
  rw [frobeniusLoewnerNorm_apply, doubleContract_eq_trace_transpose_mul]
  simp [Matrix.trace]

/-- Sharp constant-one quadratic bound by the Frobenius norm. -/
theorem quad_le_frobeniusLoewnerNorm {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (ξ : EuclideanSpace ℝ n) :
    ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) ≤ frobeniusLoewnerNorm n M * ‖ξ‖ ^ 2 := by
  rw [← doubleContract_vecMulVec, frobeniusLoewnerNorm_apply]
  have hcs := (le_abs_self _).trans (abs_doubleContract_le_mul_sqrt M (vecMulVec ξ.ofLp ξ.ofLp))
  have houter : doubleContract (vecMulVec ξ.ofLp ξ.ofLp) (vecMulVec ξ.ofLp ξ.ofLp) =
      (‖ξ‖ ^ 2) ^ 2 := by
    rw [doubleContract_def, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : n, ∑ j : n, (ξ.ofLp i * ξ.ofLp j) * (ξ.ofLp i * ξ.ofLp j) =
        (∑ i : n, ‖ξ i‖ ^ 2) * (∑ j : n, ‖ξ j‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    simpa only [vecMulVec_apply, sq] using hsum
  rw [houter, Real.sqrt_sq (sq_nonneg ‖ξ‖)] at hcs
  exact hcs

private theorem inner_toEuclideanLin_eq_dot {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    ⟪x, M.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  exact dotProduct_comm (M *ᵥ x.ofLp) x.ofLp

open scoped MatrixOrder in
private theorem spectralNorm_mono_loewner {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hsub : (B - A).PosSemidef) :
    spectralNorm A ≤ spectralNorm B := by
  have hquad : ∀ y : EuclideanSpace ℝ n,
      ⟪y, A.toEuclideanLin y⟫_ℝ ≤ spectralNorm B * ‖y‖ ^ 2 := by
    intro y
    have hdiff : 0 ≤ y.ofLp ⬝ᵥ ((B - A) *ᵥ y.ofLp) := by
      simpa using hsub.dotProduct_mulVec_nonneg y.ofLp
    have hsub_dot : y.ofLp ⬝ᵥ ((B - A) *ᵥ y.ofLp) =
        y.ofLp ⬝ᵥ (B *ᵥ y.ofLp) - y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    have hleB : ⟪y, A.toEuclideanLin y⟫_ℝ ≤ ⟪y, B.toEuclideanLin y⟫_ℝ := by
      rw [inner_toEuclideanLin_eq_dot, inner_toEuclideanLin_eq_dot]
      linarith
    have hcs : ⟪y, B.toEuclideanLin y⟫_ℝ ≤ ‖y‖ * ‖B.toEuclideanLin y‖ :=
      real_inner_le_norm y (B.toEuclideanLin y)
    have hop : ‖B.toEuclideanLin y‖ ≤ spectralNorm B * ‖y‖ :=
      norm_toEuclideanLin_le_spectralNorm B y
    calc ⟪y, A.toEuclideanLin y⟫_ℝ
        ≤ ⟪y, B.toEuclideanLin y⟫_ℝ := hleB
      _ ≤ ‖y‖ * ‖B.toEuclideanLin y‖ := hcs
      _ ≤ ‖y‖ * (spectralNorm B * ‖y‖) := by gcongr
      _ = spectralNorm B * ‖y‖ ^ 2 := by ring
  rw [spectralNorm_le_iff (spectralNorm_nonneg B)]
  intro x
  set S : Matrix n n ℝ := CFC.sqrt A
  have hSpsd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hSherm : Sᴴ = S := hSpsd.isHermitian
  have hSsymm : Sᵀ = S := Matrix.isHermitian_iff_isSymm.mp hSherm
  have hSS : S * S = A := by
    have h := hA.sqrt_mul_transpose_sqrt
    change S * Sᵀ = A at h
    rwa [hSsymm] at h
  have hSA : S * A = A * S := by
    calc S * A = S * (S * S) := by rw [hSS]
      _ = (S * S) * S := by rw [Matrix.mul_assoc]
      _ = A * S := by rw [hSS]
  have hmul : ∀ (P Q : Matrix n n ℝ) (z : EuclideanSpace ℝ n),
      (P * Q).toEuclideanLin z = P.toEuclideanLin (Q.toEuclideanLin z) := by
    intro P Q z
    ext i
    exact (congrFun (Matrix.mulVec_mulVec z.ofLp P Q) i).symm
  have hSadj : ∀ y z : EuclideanSpace ℝ n,
      ⟪S.toEuclideanLin y, z⟫_ℝ = ⟪y, S.toEuclideanLin z⟫_ℝ := by
    intro y z
    have := LinearMap.adjoint_inner_right (A := S.toEuclideanLin) y z
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hSherm] at this
    exact this.symm
  have hAx_sq : ‖A.toEuclideanLin x‖ ^ 2 ≤
      (spectralNorm B * ‖x‖) * ‖A.toEuclideanLin x‖ := by
    have h1 : ‖A.toEuclideanLin x‖ ^ 2 =
        ⟪S.toEuclideanLin x, A.toEuclideanLin (S.toEuclideanLin x)⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      calc ⟪A.toEuclideanLin x, A.toEuclideanLin x⟫_ℝ
          = ⟪(S * S).toEuclideanLin x, A.toEuclideanLin x⟫_ℝ := by rw [hSS]
        _ = ⟪S.toEuclideanLin (S.toEuclideanLin x), A.toEuclideanLin x⟫_ℝ := by rw [hmul]
        _ = ⟪S.toEuclideanLin x, S.toEuclideanLin (A.toEuclideanLin x)⟫_ℝ := hSadj _ _
        _ = ⟪S.toEuclideanLin x, (S * A).toEuclideanLin x⟫_ℝ := by rw [← hmul]
        _ = ⟪S.toEuclideanLin x, (A * S).toEuclideanLin x⟫_ℝ := by rw [hSA]
        _ = ⟪S.toEuclideanLin x, A.toEuclideanLin (S.toEuclideanLin x)⟫_ℝ := by rw [hmul]
    have h2 : ‖S.toEuclideanLin x‖ ^ 2 = ⟪x, A.toEuclideanLin x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, hSadj, ← hmul, hSS]
    calc ‖A.toEuclideanLin x‖ ^ 2
        = ⟪S.toEuclideanLin x, A.toEuclideanLin (S.toEuclideanLin x)⟫_ℝ := h1
      _ ≤ spectralNorm B * ‖S.toEuclideanLin x‖ ^ 2 := hquad (S.toEuclideanLin x)
      _ = spectralNorm B * ⟪x, A.toEuclideanLin x⟫_ℝ := by rw [h2]
      _ ≤ spectralNorm B * (‖x‖ * ‖A.toEuclideanLin x‖) := by
          exact mul_le_mul_of_nonneg_left (real_inner_le_norm x _) (spectralNorm_nonneg B)
      _ = (spectralNorm B * ‖x‖) * ‖A.toEuclideanLin x‖ := by ring
  by_cases hzero : ‖A.toEuclideanLin x‖ = 0
  · rw [hzero]
    exact mul_nonneg (spectralNorm_nonneg B) (norm_nonneg x)
  · have hpos : 0 < ‖A.toEuclideanLin x‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    rw [sq] at hAx_sq
    exact le_of_mul_le_mul_right hAx_sq hpos

/-- The Euclidean spectral (operator) norm as a `LoewnerMonotoneNorm`. -/
noncomputable def spectralLoewnerNorm (n : Type*) [Fintype n] [DecidableEq n] :
    LoewnerMonotoneNorm n where
  toFun := spectralNorm
  nonneg := spectralNorm_nonneg
  eq_zero_iff := spectralNorm_eq_zero_iff
  smul := spectralNorm_smul
  add_le := spectralNorm_add_le
  mono_loewner := spectralNorm_mono_loewner

/-- Evaluation formula for `Matrix.spectralLoewnerNorm`. -/
@[simp] theorem spectralLoewnerNorm_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    spectralLoewnerNorm n A = spectralNorm A := by rfl

/-- The spectral norm of the identity matrix on a nonempty index type equals `1`. -/
theorem spectralLoewnerNorm_one (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    spectralLoewnerNorm n (1 : Matrix n n ℝ) = 1 := by
  rw [spectralLoewnerNorm_apply, spectralNorm_def]
  have hid : LinearMap.toContinuousLinearMap (1 : Matrix n n ℝ).toEuclideanLin =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) := by
    ext x i
    exact congrFun (Matrix.one_mulVec x.ofLp) i
  rw [hid, ContinuousLinearMap.norm_id]

/-- Sharp constant-one quadratic bound by the spectral norm. -/
theorem quad_le_spectralLoewnerNorm {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (ξ : EuclideanSpace ℝ n) :
    ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) ≤ spectralLoewnerNorm n M * ‖ξ‖ ^ 2 := by
  rw [← inner_toEuclideanLin_eq_dot, spectralLoewnerNorm_apply]
  calc ⟪ξ, M.toEuclideanLin ξ⟫_ℝ
      ≤ ‖ξ‖ * ‖M.toEuclideanLin ξ‖ := real_inner_le_norm ξ _
    _ ≤ ‖ξ‖ * (spectralNorm M * ‖ξ‖) := by
        exact mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_spectralNorm M ξ) (norm_nonneg ξ)
    _ = spectralNorm M * ‖ξ‖ ^ 2 := by ring

/-! ### 4. Quadratic-Form Domination by Arbitrary Loewner-Monotone Norms -/

open scoped Matrix.Norms.Frobenius in
private theorem frobeniusNorm_eq_frobeniusLoewnerNorm {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) : ‖A‖ = frobeniusLoewnerNorm n A := by
  have hsq : ‖A‖ ^ 2 = doubleContract A A := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, doubleContract_def]
  rw [frobeniusLoewnerNorm_apply, ← hsq, Real.sqrt_sq (norm_nonneg A)]

open scoped Matrix.Norms.Frobenius in
private theorem abs_entry_le_frobeniusNorm {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (i j : n) : |A i j| ≤ ‖A‖ := by
  have hsq : (A i j) ^ 2 ≤ doubleContract A A := by
    rw [doubleContract_def]
    have hinner : (A i j) ^ 2 ≤ ∑ k : n, A i k * A i k := by
      simpa [sq] using
        (Finset.single_le_sum (f := fun k : n ↦ A i k * A i k)
          (fun k _ ↦ mul_self_nonneg (A i k)) (Finset.mem_univ j))
    exact hinner.trans
      (Finset.single_le_sum (f := fun r : n ↦ ∑ k : n, A r k * A r k)
        (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (A r k)) (Finset.mem_univ i))
  rw [frobeniusNorm_eq_frobeniusLoewnerNorm, frobeniusLoewnerNorm_apply, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

private theorem eq_sum_smul_single_aux {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    A = ∑ i : n, ∑ j : n, A i j • Matrix.single i j (1 : ℝ) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ext r c
  simp [Matrix.single]

private theorem loewnerNorm_sum_le_aux {n : Type*} [Fintype n]
    (N : LoewnerMonotoneNorm n) (s : Finset n) (f : n → Matrix n n ℝ) :
    N (∑ k ∈ s, f k) ≤ ∑ k ∈ s, N (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (N.add_le _ _).trans (by gcongr)

private theorem loewnerNorm_le_sum_entries {n : Type*} [Fintype n] [DecidableEq n]
    (N : LoewnerMonotoneNorm n) (A : Matrix n n ℝ) :
    N A ≤ ∑ i : n, ∑ j : n, |A i j| * N (Matrix.single i j (1 : ℝ)) := by
  calc N A
      = N (∑ i : n, ∑ j : n, A i j • Matrix.single i j (1 : ℝ)) := by
          rw [← eq_sum_smul_single_aux A]
    _ ≤ ∑ i : n, N (∑ j : n, A i j • Matrix.single i j (1 : ℝ)) :=
          loewnerNorm_sum_le_aux N Finset.univ _
    _ ≤ ∑ i : n, ∑ j : n, N (A i j • Matrix.single i j (1 : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ loewnerNorm_sum_le_aux N Finset.univ _
    _ = ∑ i : n, ∑ j : n, |A i j| * N (Matrix.single i j (1 : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ N.smul _ _

open scoped Matrix.Norms.Frobenius in
private theorem continuous_loewnerNorm {n : Type*} [Fintype n]
    (N : LoewnerMonotoneNorm n) : Continuous (N : Matrix n n ℝ → ℝ) := by
  classical
  set L : ℝ := ∑ i : n, ∑ j : n, N (Matrix.single i j (1 : ℝ))
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ N.nonneg _
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun A B ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  calc |N A - N B|
      ≤ N (A - B) := N.abs_sub_le A B
    _ ≤ ∑ i : n, ∑ j : n, |(A - B) i j| * N (Matrix.single i j (1 : ℝ)) :=
        loewnerNorm_le_sum_entries N (A - B)
    _ ≤ ∑ i : n, ∑ j : n, ‖A - B‖ * N (Matrix.single i j (1 : ℝ)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (abs_entry_le_frobeniusNorm (A - B) i j) (N.nonneg _)
    _ = L * ‖A - B‖ := by
        simp only [L, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Every Loewner-monotone norm on `Matrix n n ℝ` controls quadratic forms of positive-semidefinite
matrices up to a positive constant depending only on the norm. -/
theorem LoewnerMonotoneNorm.exists_quad_bound {n : Type*} [Fintype n]
    (N : LoewnerMonotoneNorm n) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : Matrix n n ℝ, M.PosSemidef →
      ∀ ξ : EuclideanSpace ℝ n, ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) ≤ K * N M * ‖ξ‖ ^ 2 := by
  classical
  by_cases hne : Nonempty n
  · open scoped Matrix.Norms.Frobenius in
    have : Nonempty n := hne
    let i₀ : n := Classical.arbitrary n
    let S : Set (Matrix n n ℝ) := Metric.sphere (0 : Matrix n n ℝ) 1
    have hS_ne : S.Nonempty := by
      refine ⟨Matrix.single i₀ i₀ (1 : ℝ), ?_⟩
      change dist (Matrix.single i₀ i₀ (1 : ℝ)) 0 = 1
      rw [dist_zero_right, frobeniusNorm_eq_frobeniusLoewnerNorm, frobeniusLoewnerNorm_apply]
      have hdc :
          doubleContract (Matrix.single i₀ i₀ (1 : ℝ)) (Matrix.single i₀ i₀ (1 : ℝ)) = 1 := by
        rw [doubleContract_def]
        have hinner : ∀ i : n, ∑ j : n,
            Matrix.single i₀ i₀ (1 : ℝ) i j * Matrix.single i₀ i₀ (1 : ℝ) i j =
            if i = i₀ then 1 else 0 := by
          intro i
          by_cases hi : i = i₀
          · subst hi
            simp [Matrix.single]
          · simp [Matrix.single, Ne.symm hi, hi]
        simp [hinner]
      rw [hdc, Real.sqrt_one]
    have hS_compact : IsCompact S := isCompact_sphere (0 : Matrix n n ℝ) 1
    obtain ⟨A₀, hA₀S, hA₀min⟩ :=
      hS_compact.exists_isMinOn hS_ne (continuous_loewnerNorm N).continuousOn
    have hA₀_norm : ‖A₀‖ = 1 := by simpa [S, dist_zero_right] using hA₀S
    have hA₀_ne : A₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hA₀_norm
      norm_num at hA₀_norm
    have hm_pos : 0 < N A₀ := N.pos_of_ne_zero hA₀_ne
    refine ⟨(N A₀)⁻¹, inv_pos.mpr hm_pos, fun M _ ξ ↦ ?_⟩
    have hfrob_le : frobeniusLoewnerNorm n M ≤ (N A₀)⁻¹ * N M := by
      rw [← frobeniusNorm_eq_frobeniusLoewnerNorm]
      by_cases hM0 : M = 0
      · simp [hM0]
      · have hMn_pos : 0 < ‖M‖ := norm_pos_iff.mpr hM0
        have hunit : (‖M‖⁻¹ • M) ∈ S := by
          change dist (‖M‖⁻¹ • M) 0 = 1
          rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMn_pos),
            inv_mul_cancel₀ hMn_pos.ne']
        have hmin : N A₀ ≤ N (‖M‖⁻¹ • M) := hA₀min hunit
        rw [N.smul, abs_of_pos (inv_pos.mpr hMn_pos)] at hmin
        have hmul : ‖M‖ * N A₀ ≤ N M := by
          have := mul_le_mul_of_nonneg_left hmin hMn_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hMn_pos.ne', one_mul] at this
        have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hm_pos.le)
        rwa [← mul_assoc, mul_comm (N A₀)⁻¹ ‖M‖, mul_assoc, inv_mul_cancel₀ hm_pos.ne',
          mul_one] at this
    calc ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)
        ≤ frobeniusLoewnerNorm n M * ‖ξ‖ ^ 2 := quad_le_frobeniusLoewnerNorm M ξ
      _ ≤ ((N A₀)⁻¹ * N M) * ‖ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfrob_le (sq_nonneg ‖ξ‖)
  · have : IsEmpty n := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, fun M _ ξ ↦ ?_⟩
    have hdot : ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) = 0 := by simp [dotProduct]
    rw [hdot]
    exact mul_nonneg (mul_nonneg zero_le_one (N.nonneg M)) (sq_nonneg ‖ξ‖)

end LoewnerNorm

/-! ### 5. Uniformly Elliptic Positive-Semidefinite Matrix Classes -/

section EllipticMatrixSet

/-- The uniformly elliptic positive-semidefinite matrix class `𝓜_{a, b}` consisting of
positive-semidefinite real `n × n` matrices satisfying `a * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (M *ᵥ ξ)` and
`b * (ξ ⬝ᵥ (M *ᵥ ξ)) ≤ ‖ξ‖ ^ 2` for all `ξ : EuclideanSpace ℝ n`. -/
def EllipticMatrixSet (n : Type*) [Fintype n] (a b : ℝ) : Set (Matrix n n ℝ) :=
  { M | M.PosSemidef ∧ ∀ ξ : EuclideanSpace ℝ n,
      a * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) ∧
      b * (ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)) ≤ ‖ξ‖ ^ 2 }

/-- Definitional expansion of `Matrix.EllipticMatrixSet`. -/
theorem ellipticMatrixSet_def (n : Type*) [Fintype n] (a b : ℝ) :
    EllipticMatrixSet n a b =
      { M | M.PosSemidef ∧ ∀ ξ : EuclideanSpace ℝ n,
          a * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) ∧
          b * (ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)) ≤ ‖ξ‖ ^ 2 } := by rfl

/-- Membership characterization for `Matrix.EllipticMatrixSet`. -/
@[simp] theorem mem_ellipticMatrixSet_iff {n : Type*} [Fintype n] {a b : ℝ} {M : Matrix n n ℝ} :
    M ∈ EllipticMatrixSet n a b ↔
      M.PosSemidef ∧ ∀ ξ : EuclideanSpace ℝ n,
        a * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) ∧
        b * (ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)) ≤ ‖ξ‖ ^ 2 := by rfl

/-- When `b = 0`, the upper ellipticity inequality is vacuous. -/
theorem mem_ellipticMatrixSet_zero_right_iff {n : Type*} [Fintype n] {a : ℝ} {M : Matrix n n ℝ} :
    M ∈ EllipticMatrixSet n a 0 ↔
      M.PosSemidef ∧ ∀ ξ : EuclideanSpace ℝ n, a * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) := by
  simp [mem_ellipticMatrixSet_iff]

/-- When `0 < b`, the upper ellipticity inequality rewrites to `ξ ⬝ᵥ (M *ᵥ ξ) ≤ b⁻¹ * ‖ξ‖ ^ 2`. -/
theorem mem_ellipticMatrixSet_pos_right_iff {n : Type*} [Fintype n] {a b : ℝ} (hb : 0 < b)
    {M : Matrix n n ℝ} :
    M ∈ EllipticMatrixSet n a b ↔
      M.PosSemidef ∧ ∀ ξ : EuclideanSpace ℝ n,
        a * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) ∧
        ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) ≤ b⁻¹ * ‖ξ‖ ^ 2 := by
  rw [mem_ellipticMatrixSet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun ξ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hb.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul] at this
  · intro h
    have := mul_le_mul_of_nonneg_left h hb.le
    rwa [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul] at this

private theorem dot_self_eq_norm_sq {n : Type*} [Fintype n] (ξ : EuclideanSpace ℝ n) :
    ξ.ofLp ⬝ᵥ ξ.ofLp = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Scalar multiples of the identity belong to `EllipticMatrixSet n a b` on a nonempty index type
if and only if `0 ≤ c`, `a ≤ c`, and `b * c ≤ 1`. -/
theorem mem_ellipticMatrixSet_smul_one_iff {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {a b c : ℝ} :
    (c • (1 : Matrix n n ℝ)) ∈ EllipticMatrixSet n a b ↔ 0 ≤ c ∧ a ≤ c ∧ b * c ≤ 1 := by
  rw [mem_ellipticMatrixSet_iff]
  let i₀ : n := Classical.arbitrary n
  let e : EuclideanSpace ℝ n := EuclideanSpace.single i₀ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hquad : ∀ ξ : EuclideanSpace ℝ n,
      ξ.ofLp ⬝ᵥ ((c • (1 : Matrix n n ℝ)) *ᵥ ξ.ofLp) = c * ‖ξ‖ ^ 2 := by
    intro ξ
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dot_self_eq_norm_sq]
  constructor
  · rintro ⟨hpsd, hbounds⟩
    have hc0 : 0 ≤ c := by
      have h := hpsd.dotProduct_mulVec_nonneg e.ofLp
      simp only [star_trivial] at h
      rw [hquad e, he_norm] at h
      simpa using h
    obtain ⟨hlo, hhi⟩ := hbounds e
    rw [hquad e, he_norm] at hlo hhi
    exact ⟨hc0, by simpa using hlo, by simpa [mul_assoc] using hhi⟩
  · rintro ⟨hc0, hac, hbc⟩
    refine ⟨Matrix.PosSemidef.one.smul hc0, fun ξ ↦ ?_⟩
    rw [hquad ξ]
    constructor
    · exact mul_le_mul_of_nonneg_right hac (sq_nonneg ‖ξ‖)
    · calc b * (c * ‖ξ‖ ^ 2) = (b * c) * ‖ξ‖ ^ 2 := by ring
        _ ≤ 1 * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hbc (sq_nonneg ‖ξ‖)
        _ = ‖ξ‖ ^ 2 := one_mul _

/-- For `0 ≤ a` and `0 ≤ b` on a nonempty index type, `EllipticMatrixSet n a b` is nonempty if and
only if `a * b ≤ 1`. -/
theorem nonempty_ellipticMatrixSet_iff {n : Type*} [Fintype n] [Nonempty n] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (EllipticMatrixSet n a b).Nonempty ↔ a * b ≤ 1 := by
  classical
  constructor
  · rintro ⟨M, hM⟩
    let i₀ : n := Classical.arbitrary n
    let e : EuclideanSpace ℝ n := EuclideanSpace.single i₀ (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by simp [e]
    obtain ⟨hlo, hhi⟩ := (mem_ellipticMatrixSet_iff.mp hM).2 e
    rw [he_norm] at hlo hhi
    have hlo' : a ≤ e.ofLp ⬝ᵥ (M *ᵥ e.ofLp) := by simpa using hlo
    have hhi' : b * (e.ofLp ⬝ᵥ (M *ᵥ e.ofLp)) ≤ 1 := by simpa using hhi
    calc a * b = b * a := mul_comm a b
      _ ≤ b * (e.ofLp ⬝ᵥ (M *ᵥ e.ofLp)) := mul_le_mul_of_nonneg_left hlo' hb
      _ ≤ 1 := hhi'
  · intro hab
    refine ⟨a • (1 : Matrix n n ℝ), ?_⟩
    rw [mem_ellipticMatrixSet_smul_one_iff]
    exact ⟨ha, le_rfl, by rwa [mul_comm]⟩

/-- The uniformly elliptic matrix class `EllipticMatrixSet n a b` is convex. -/
theorem convex_ellipticMatrixSet (n : Type*) [Fintype n] (a b : ℝ) :
    Convex ℝ (EllipticMatrixSet n a b) := by
  intro M₁ hM₁ M₂ hM₂ t₁ t₂ ht₁ ht₂ ht12
  rw [mem_ellipticMatrixSet_iff] at hM₁ hM₂ ⊢
  refine ⟨(hM₁.1.smul ht₁).add (hM₂.1.smul ht₂), fun ξ ↦ ?_⟩
  have hlin : ξ.ofLp ⬝ᵥ ((t₁ • M₁ + t₂ • M₂) *ᵥ ξ.ofLp) =
      t₁ * (ξ.ofLp ⬝ᵥ (M₁ *ᵥ ξ.ofLp)) + t₂ * (ξ.ofLp ⬝ᵥ (M₂ *ᵥ ξ.ofLp)) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  obtain ⟨hlo₁, hhi₁⟩ := hM₁.2 ξ
  obtain ⟨hlo₂, hhi₂⟩ := hM₂.2 ξ
  rw [hlin]
  constructor
  · calc a * ‖ξ‖ ^ 2
        = t₁ * (a * ‖ξ‖ ^ 2) + t₂ * (a * ‖ξ‖ ^ 2) := by
            rw [← add_mul, ht12, one_mul]
      _ ≤ t₁ * (ξ.ofLp ⬝ᵥ (M₁ *ᵥ ξ.ofLp)) + t₂ * (ξ.ofLp ⬝ᵥ (M₂ *ᵥ ξ.ofLp)) :=
            add_le_add (mul_le_mul_of_nonneg_left hlo₁ ht₁) (mul_le_mul_of_nonneg_left hlo₂ ht₂)
  · calc b * (t₁ * (ξ.ofLp ⬝ᵥ (M₁ *ᵥ ξ.ofLp)) + t₂ * (ξ.ofLp ⬝ᵥ (M₂ *ᵥ ξ.ofLp)))
        = t₁ * (b * (ξ.ofLp ⬝ᵥ (M₁ *ᵥ ξ.ofLp))) + t₂ * (b * (ξ.ofLp ⬝ᵥ (M₂ *ᵥ ξ.ofLp))) := by
            ring
      _ ≤ t₁ * ‖ξ‖ ^ 2 + t₂ * ‖ξ‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hhi₁ ht₁) (mul_le_mul_of_nonneg_left hhi₂ ht₂)
      _ = ‖ξ‖ ^ 2 := by rw [← add_mul, ht12, one_mul]

private theorem continuous_sum_aux {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_quadForm {n : Type*} [Fintype n] (x : n → ℝ) :
    Continuous fun M : Matrix n n ℝ ↦ x ⬝ᵥ (M *ᵥ x) := by
  have heq : (fun M : Matrix n n ℝ ↦ x ⬝ᵥ (M *ᵥ x)) =
      fun M ↦ ∑ i : n, x i * ∑ j : n, M i j * x j := by
    ext M
    simp [dotProduct, Matrix.mulVec]
  rw [heq]
  refine continuous_sum_aux Finset.univ (fun i (M : Matrix n n ℝ) ↦ x i * ∑ j : n, M i j * x j)
    fun i _ ↦ continuous_const.mul ?_
  refine continuous_sum_aux Finset.univ (fun j (M : Matrix n n ℝ) ↦ M i j * x j) fun j _ ↦ ?_
  have hentry : Continuous fun M : Matrix n n ℝ ↦ M i j :=
    (continuous_apply j).comp (continuous_apply i)
  exact hentry.mul continuous_const

private theorem isClosed_posSemidef (n : Type*) [Finite n] :
    IsClosed { M : Matrix n n ℝ | M.PosSemidef } := by
  have := Fintype.ofFinite n
  have heq : { M : Matrix n n ℝ | M.PosSemidef } =
      (⋂ i : n, ⋂ j : n, { M : Matrix n n ℝ | M j i = M i j }) ∩
      (⋂ x : n → ℝ, { M : Matrix n n ℝ | 0 ≤ x ⬝ᵥ (M *ᵥ x) }) := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨hH, hquad⟩
      refine ⟨fun i j ↦ ?_, fun x ↦ by simpa using hquad x⟩
      have hsymm : Mᵀ = M := Matrix.isHermitian_iff_isSymm.mp hH
      exact congrFun (congrFun hsymm i) j
    · rintro ⟨hsymm, hquad⟩
      have hH : M.IsHermitian := by
        rw [Matrix.isHermitian_iff_isSymm]
        ext i j
        exact hsymm i j
      exact ⟨hH, fun x ↦ by simpa using hquad x⟩
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    exact isClosed_eq ((continuous_apply i).comp (continuous_apply j))
      ((continuous_apply j).comp (continuous_apply i))
  · refine isClosed_iInter fun x ↦ ?_
    exact isClosed_le continuous_const (continuous_quadForm x)

/-- The uniformly elliptic matrix class `EllipticMatrixSet n a b` is closed. -/
theorem isClosed_ellipticMatrixSet (n : Type*) [Fintype n] (a b : ℝ) :
    IsClosed (EllipticMatrixSet n a b) := by
  have heq : EllipticMatrixSet n a b =
      { M : Matrix n n ℝ | M.PosSemidef } ∩
      (⋂ ξ : EuclideanSpace ℝ n,
        { M : Matrix n n ℝ | a * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) } ∩
        { M : Matrix n n ℝ | b * (ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)) ≤ ‖ξ‖ ^ 2 }) := by
    ext M
    simp [mem_ellipticMatrixSet_iff]
  rw [heq]
  refine (isClosed_posSemidef n).inter (isClosed_iInter fun ξ ↦ IsClosed.inter ?_ ?_)
  · exact isClosed_le continuous_const (continuous_quadForm ξ.ofLp)
  · exact isClosed_le (continuous_const.mul (continuous_quadForm ξ.ofLp)) continuous_const

/-- Antitonicity of `EllipticMatrixSet` in both ellipticity parameters. -/
theorem EllipticMatrixSet.mono {n : Type*} [Fintype n] {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    EllipticMatrixSet n a₂ b₂ ⊆ EllipticMatrixSet n a₁ b₁ := by
  intro M hM
  rw [mem_ellipticMatrixSet_iff] at hM ⊢
  refine ⟨hM.1, fun ξ ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hM.2 ξ
  have hq : 0 ≤ ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) := by simpa using hM.1.dotProduct_mulVec_nonneg ξ.ofLp
  exact ⟨(mul_le_mul_of_nonneg_right ha (sq_nonneg ‖ξ‖)).trans hlo,
    (mul_le_mul_of_nonneg_right hb hq).trans hhi⟩

/-- Every matrix in `EllipticMatrixSet n a b` with `0 < a` is strictly positive definite. -/
theorem EllipticMatrixSet.posDef_of_pos {n : Type*} [Fintype n] {a b : ℝ} (ha : 0 < a)
    {M : Matrix n n ℝ} (hM : M ∈ EllipticMatrixSet n a b) : M.PosDef := by
  rw [mem_ellipticMatrixSet_iff] at hM
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hM.1.isHermitian, fun x hx ↦ ?_⟩
  let ξ : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hξ : ξ ≠ 0 := by
    intro h0
    apply hx
    ext i
    exact congrFun (congrArg WithLp.ofLp h0) i
  have hnorm_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
  have hlo := (hM.2 ξ).1
  simp only [star_trivial]
  exact lt_of_lt_of_le (mul_pos ha hnorm_pos) hlo

end EllipticMatrixSet

/-! ### 6. Non-Degenerate `2 × 2` Witnesses -/

section Witnesses

/-- Positive `2 × 2` witness: `diag(2, 3) ∈ EllipticMatrixSet (Fin 2) 1 (1 / 4)`. -/
theorem ellipticMatrixSet_fin_two_pos_witness :
    Matrix.diagonal (![(2 : ℝ), 3]) ∈ EllipticMatrixSet (Fin 2) 1 (1 / 4) := by
  rw [mem_ellipticMatrixSet_iff]
  have hpsd : (Matrix.diagonal (![(2 : ℝ), 3])).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  refine ⟨hpsd, fun ξ ↦ ?_⟩
  have hnorm : ‖ξ‖ ^ 2 = (ξ.ofLp 0) ^ 2 + (ξ.ofLp 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hquad : ξ.ofLp ⬝ᵥ (Matrix.diagonal (![(2 : ℝ), 3]) *ᵥ ξ.ofLp) =
      2 * (ξ.ofLp 0) ^ 2 + 3 * (ξ.ofLp 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    ring
  rw [hnorm, hquad]
  constructor <;> nlinarith [sq_nonneg (ξ.ofLp 0), sq_nonneg (ξ.ofLp 1)]

/-- Exact Frobenius norm of the positive `2 × 2` witness `diag(2, 3)`. -/
theorem frobeniusLoewnerNorm_fin_two_witness :
    frobeniusLoewnerNorm (Fin 2) (Matrix.diagonal (![(2 : ℝ), 3])) = Real.sqrt 13 := by
  rw [frobeniusLoewnerNorm_apply, doubleContract_def]
  simp [Fin.sum_univ_two, Matrix.diagonal]
  norm_num

/-- Exact spectral norm of the positive `2 × 2` witness `diag(2, 3)`. -/
theorem spectralLoewnerNorm_fin_two_witness :
    spectralLoewnerNorm (Fin 2) (Matrix.diagonal (![(2 : ℝ), 3])) = 3 := by
  rw [spectralLoewnerNorm_apply]
  have hcoord : ∀ (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      ((Matrix.diagonal (![(2 : ℝ), 3])).toEuclideanLin y).ofLp i =
      (Matrix.diagonal (![(2 : ℝ), 3]) *ᵥ y.ofLp) i := fun _ _ ↦ rfl
  apply le_antisymm
  · rw [spectralNorm_le_iff (by norm_num)]
    intro x
    have hnorm_x : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hnorm_Ax : ‖(Matrix.diagonal (![(2 : ℝ), 3])).toEuclideanLin x‖ ^ 2 =
        4 * (x.ofLp 0) ^ 2 + 9 * (x.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖((Matrix.diagonal (![(2 : ℝ), 3])).toEuclideanLin x).ofLp 0‖ ^ 2 +
          ‖((Matrix.diagonal (![(2 : ℝ), 3])).toEuclideanLin x).ofLp 1‖ ^ 2 = _
      rw [hcoord, hcoord]
      simp only [Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hsq : ‖(Matrix.diagonal (![(2 : ℝ), 3])).toEuclideanLin x‖ ^ 2 ≤ (3 * ‖x‖) ^ 2 := by
      rw [mul_pow, hnorm_Ax, hnorm_x]
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hle
  · let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have h1 := norm_toEuclideanLin_le_spectralNorm (Matrix.diagonal (![(2 : ℝ), 3])) e₁
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have he₁0 : e₁.ofLp 0 = 0 := by simp [e₁, EuclideanSpace.single]
    have he₁1 : e₁.ofLp 1 = 1 := by simp [e₁, EuclideanSpace.single]
    have hAe₁ : ‖(Matrix.diagonal (![(2 : ℝ), 3])).toEuclideanLin e₁‖ = 3 := by
      have hsq : ‖(Matrix.diagonal (![(2 : ℝ), 3])).toEuclideanLin e₁‖ ^ 2 = 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change ‖((Matrix.diagonal (![(2 : ℝ), 3])).toEuclideanLin e₁).ofLp 0‖ ^ 2 +
            ‖((Matrix.diagonal (![(2 : ℝ), 3])).toEuclideanLin e₁).ofLp 1‖ ^ 2 = 3 ^ 2
        rw [hcoord, hcoord]
        simp [Matrix.mulVec_diagonal, he₁0, he₁1]
      have := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at this
    rw [he₁, hAe₁, mul_one] at h1
    exact h1

/-- Negative `2 × 2` witness: `diag(1, 5) ∉ EllipticMatrixSet (Fin 2) 1 (1 / 4)`. -/
theorem ellipticMatrixSet_fin_two_neg_witness :
    Matrix.diagonal (![(1 : ℝ), 5]) ∉ EllipticMatrixSet (Fin 2) 1 (1 / 4) := by
  intro hmem
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hhi := ((mem_ellipticMatrixSet_iff.mp hmem).2 e₁).2
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₁0 : e₁.ofLp 0 = 0 := by simp [e₁, EuclideanSpace.single]
  have he₁1 : e₁.ofLp 1 = 1 := by simp [e₁, EuclideanSpace.single]
  have hquad : e₁.ofLp ⬝ᵥ (Matrix.diagonal (![(1 : ℝ), 5]) *ᵥ e₁.ofLp) = 5 := by
    simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, he₁0, he₁1]
  rw [he₁, hquad] at hhi
  norm_num at hhi

end Witnesses

end Matrix

end
