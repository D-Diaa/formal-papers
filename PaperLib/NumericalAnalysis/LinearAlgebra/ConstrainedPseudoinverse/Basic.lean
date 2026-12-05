module

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.LinearAlgebra.LinearMap.PseudoInverse
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Constrained Generalized Pseudoinverses

This module develops the algebraic, rank-theoretic, module-theoretic, and bounded Hilbert-space
operator theory of the **constrained generalized pseudoinverse**
$$A^\ddagger = A^\dagger (I - \tilde{B} \tilde{B}^\bullet) + \tilde{X} \tilde{B}^\bullet,$$
updating a baseline generalized inverse or approximation `A_dag` so that `A‡ * B_til = X_til` on
compatible pairs `(X_til, B_til)` with `A * X_til = B_til`, while preserving the Penrose inner
`{1}`-inverse property of `A_dag` and strictly enhancing the rank of annihilating approximations
`G` (`G * B_til = 0`).

## Main definitions

- `PaperLib.Matrix.constrainedPinv`: matrix constrained generalized pseudoinverse over a ring.
- `PaperLib.LinearMap.constrainedPinv`: module-theoretic constrained generalized pseudoinverse on
  `LinearMap`.
- `PaperLib.ContinuousLinearMap.constrainedPinv`: bounded-operator constrained generalized
  pseudoinverse on `ContinuousLinearMap`.

## Main results

- **Matrix**: `PaperLib.Matrix.constrainedPinv_def`, `PaperLib.Matrix.constrainedPinv_mulVec`,
  `PaperLib.Matrix.constrainedPinv_zero_*`, `PaperLib.Matrix.constrainedPinv_eq_self_of_mul`,
  `PaperLib.Matrix.mul_eq_one_of_isInnerInverse_of_mulVec_injective`,
  `PaperLib.Matrix.isOuterInverse_of_isInnerInverse_of_mulVec_injective`,
  `PaperLib.Matrix.isReflexiveInverse_of_isInnerInverse_of_mulVec_injective`,
  `PaperLib.Matrix.mul_eq_one_of_isInnerInverse_of_rank_eq`,
  `PaperLib.Matrix.isOuterInverse_mul_of_isInnerInverse`,
  `PaperLib.Matrix.not_isInnerInverse_mul_of_card_lt_rank`,
  `PaperLib.Matrix.mul_constrainedPinv`, `PaperLib.Matrix.isInnerInverse_constrainedPinv`,
  `PaperLib.Matrix.isLeastSquaresInverse_constrainedPinv`,
  `PaperLib.Matrix.mulVec_constrainedPinv_mulVec`,
  `PaperLib.Matrix.mulVec_constrainedPinv_eq_of_mem_range`,
  `PaperLib.Matrix.constrainedPinv_mul_eq_of_mul_eq_one`,
  `PaperLib.Matrix.constrainedPinv_mul_eq`, `PaperLib.Matrix.constrainedPinv_mulVec_mul_eq`,
  `PaperLib.Matrix.constrainedPinv_mulVec_col`, `PaperLib.Matrix.constrainedPinv_pinv`,
  `PaperLib.Matrix.rank_le_rank_constrainedPinv`,
  `PaperLib.Matrix.constrainedPinv_eq_add_of_mul_eq_zero`,
  `PaperLib.Matrix.constrainedPinv_mul_one_sub_eq_of_mul_eq_zero`,
  `PaperLib.Matrix.range_mulVecLin_constrainedPinv`,
  `PaperLib.Matrix.rank_constrainedPinv_eq_add`, `PaperLib.Matrix.rank_lt_rank_constrainedPinv`.
- **LinearMap**: `PaperLib.LinearMap.constrainedPinv_def`,
  `PaperLib.LinearMap.constrainedPinv_apply`, `PaperLib.LinearMap.constrainedPinv_zero_*`,
  `PaperLib.LinearMap.constrainedPinv_eq_self_of_comp`,
  `PaperLib.LinearMap.comp_constrainedPinv`, `PaperLib.LinearMap.isInnerInverse_constrainedPinv`,
  `PaperLib.LinearMap.isOuterInverse_comp_of_isInnerInverse`,
  `PaperLib.LinearMap.constrainedPinv_comp_eq_of_comp_eq_id`,
  `PaperLib.LinearMap.constrainedPinv_comp_eq`,
  `PaperLib.LinearMap.range_constrainedPinv_of_comp_eq_zero`.
- **ContinuousLinearMap**: `PaperLib.ContinuousLinearMap.constrainedPinv_def`,
  `PaperLib.ContinuousLinearMap.constrainedPinv_apply`,
  `PaperLib.ContinuousLinearMap.toLinearMap_constrainedPinv`,
  `PaperLib.ContinuousLinearMap.constrainedPinv_zero_*`,
  `PaperLib.ContinuousLinearMap.constrainedPinv_eq_self_of_comp`,
  `PaperLib.ContinuousLinearMap.comp_constrainedPinv`,
  `PaperLib.ContinuousLinearMap.isInnerInverse_constrainedPinv`,
  `PaperLib.ContinuousLinearMap.constrainedPinv_comp_eq_of_comp_eq_id`,
  `PaperLib.ContinuousLinearMap.constrainedPinv_comp_eq`,
  `PaperLib.ContinuousLinearMap.comp_constrainedPinv_moorePenrose`,
  `PaperLib.ContinuousLinearMap.constrainedPinv_moorePenrose_isLeastSquares`,
  `PaperLib.ContinuousLinearMap.constrainedPinv_moorePenrose`.
- **Concrete `Fin` separation and rank-enhancement examples**:
  `PaperLib.Matrix.isOuterInverse_mul_not_isInnerInverse_fin_two`,
  `PaperLib.Matrix.constrainedPinv_rank_enhancement_fin_two`.

## References

- A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  CMS Books in Mathematics, Springer, New York, 2003, `doi:10.1007/b97366`.
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, `doi:10.56021/9781421407944`.
- L. N. Trefethen and D. Bau III, *Numerical Linear Algebra*, SIAM, Philadelphia, PA, 1997,
  `doi:10.1137/1.9780898719574`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Matrix constrained generalized pseudoinverse: definition and basic identities -/

section MatrixDefs

variable {m n k R : Type*} [Ring R] [Fintype m] [Fintype k] [DecidableEq m]

/-- Over a ring `R`, the *constrained generalized pseudoinverse* updating a baseline matrix
`A_dag : Matrix n m R` to enforce `X_til` on `B_til` via `B_bul`, defined by
`A_dag * (1 - B_til * B_bul) + X_til * B_bul`. -/
def constrainedPinv (A_dag : Matrix n m R) (X_til : Matrix n k R) (B_til : Matrix m k R)
    (B_bul : Matrix k m R) : Matrix n m R :=
  A_dag * (1 - B_til * B_bul) + X_til * B_bul

/-- Definitional expansion of `Matrix.constrainedPinv`. -/
theorem constrainedPinv_def (A_dag : Matrix n m R) (X_til : Matrix n k R)
    (B_til : Matrix m k R) (B_bul : Matrix k m R) :
    constrainedPinv A_dag X_til B_til B_bul =
      A_dag * (1 - B_til * B_bul) + X_til * B_bul := by rfl

/-- When `A_dag = 0`, `constrainedPinv` reduces to `X_til * B_bul`. -/
@[simp, grind =]
theorem constrainedPinv_zero_left (X_til : Matrix n k R) (B_til : Matrix m k R)
    (B_bul : Matrix k m R) :
    constrainedPinv (0 : Matrix n m R) X_til B_til B_bul = X_til * B_bul := by
  simp [constrainedPinv_def]

/-- When `X_til = 0`, `constrainedPinv` reduces to `A_dag * (1 - B_til * B_bul)`. -/
@[simp, grind =]
theorem constrainedPinv_zero_mid (A_dag : Matrix n m R) (B_til : Matrix m k R)
    (B_bul : Matrix k m R) :
    constrainedPinv A_dag (0 : Matrix n k R) B_til B_bul = A_dag * (1 - B_til * B_bul) := by
  simp [constrainedPinv_def]

/-- When `B_til = 0`, `constrainedPinv` reduces to `A_dag + X_til * B_bul`. -/
@[simp, grind =]
theorem constrainedPinv_zero_rhs (A_dag : Matrix n m R) (X_til : Matrix n k R)
    (B_bul : Matrix k m R) :
    constrainedPinv A_dag X_til (0 : Matrix m k R) B_bul = A_dag + X_til * B_bul := by
  simp [constrainedPinv_def]

/-- When `B_bul = 0`, `constrainedPinv` reduces to the baseline `A_dag`. -/
@[simp, grind =]
theorem constrainedPinv_zero_right (A_dag : Matrix n m R) (X_til : Matrix n k R)
    (B_til : Matrix m k R) :
    constrainedPinv A_dag X_til B_til (0 : Matrix k m R) = A_dag := by
  simp [constrainedPinv_def]

/-- When `X_til = A_dag * B_til`, the constrained generalized pseudoinverse equals `A_dag`. -/
@[simp, grind =]
theorem constrainedPinv_eq_self_of_mul (A_dag : Matrix n m R) (B_til : Matrix m k R)
    (B_bul : Matrix k m R) :
    constrainedPinv A_dag (A_dag * B_til) B_til B_bul = A_dag := by
  rw [constrainedPinv_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc A_dag B_til B_bul,
    sub_add_cancel]

/-- Vector action of `Matrix.constrainedPinv` on `y : m → R`. -/
@[simp, grind =]
theorem constrainedPinv_mulVec (A_dag : Matrix n m R) (X_til : Matrix n k R)
    (B_til : Matrix m k R) (B_bul : Matrix k m R) (y : m → R) :
    constrainedPinv A_dag X_til B_til B_bul *ᵥ y =
      A_dag *ᵥ (y - B_til *ᵥ (B_bul *ᵥ y)) + X_til *ᵥ (B_bul *ᵥ y) := by
  rw [constrainedPinv_def, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec]

end MatrixDefs

/-! ### Left-inverse and outer-inverse criteria -/

section MatrixOuterInverse

/-- Over a semiring `R`, if `G` is an inner `{1}`-inverse of `B : Matrix m k R` and `B.mulVec` is
injective, then `G * B = 1`. -/
theorem mul_eq_one_of_isInnerInverse_of_mulVec_injective
    {m k R : Type*} [Semiring R] [Fintype m] [Fintype k] [DecidableEq k]
    {B : Matrix m k R} {G : Matrix k m R}
    (hB : B.IsInnerInverse G) (hinj : Function.Injective B.mulVec) : G * B = 1 := by
  ext i j
  have hcol : (G * B) *ᵥ Pi.single j (1 : R) = (1 : Matrix k k R) *ᵥ Pi.single j (1 : R) := by
    apply hinj; rw [mulVec_mulVec, ← Matrix.mul_assoc, hB.mul_mul_eq_self, one_mulVec]
  simpa only [mulVec_single, one_mulVec, col_apply, smul_eq_mul, Pi.smul_apply, op_smul_eq_mul,
    mul_one, Pi.single_apply, eq_comm, one_apply] using congrArg (fun v : k → R ↦ v i) hcol

/-- Over a semiring `R`, if `G` is an inner `{1}`-inverse of `B : Matrix m k R` and `B.mulVec` is
injective, then `G` is an outer `{2}`-inverse of `B`. -/
theorem isOuterInverse_of_isInnerInverse_of_mulVec_injective
    {m k R : Type*} [Semiring R] [Fintype m] [Fintype k] {B : Matrix m k R} {G : Matrix k m R}
    (hB : B.IsInnerInverse G) (hinj : Function.Injective B.mulVec) : B.IsOuterInverse G := by
  classical
  rw [isOuterInverse_iff, mul_eq_one_of_isInnerInverse_of_mulVec_injective hB hinj, Matrix.one_mul]

/-- Over a semiring `R`, if `G` is an inner `{1}`-inverse of `B : Matrix m k R` and `B.mulVec` is
injective, then `G` is a reflexive `{1,2}`-inverse of `B`. -/
theorem isReflexiveInverse_of_isInnerInverse_of_mulVec_injective
    {m k R : Type*} [Semiring R] [Fintype m] [Fintype k] {B : Matrix m k R} {G : Matrix k m R}
    (hB : B.IsInnerInverse G) (hinj : Function.Injective B.mulVec) : B.IsReflexiveInverse G :=
  ⟨hB, isOuterInverse_of_isInnerInverse_of_mulVec_injective hB hinj⟩

/-- Over a commutative semiring `R` with `OrzechProperty R` (in particular any field), if
`B : Matrix m k R` has full column rank `B.rank = Fintype.card k` and `B.IsInnerInverse G`, then
`G * B = 1`. -/
theorem mul_eq_one_of_isInnerInverse_of_rank_eq
    {m k R : Type*} [CommSemiring R] [OrzechProperty R] [Nontrivial R]
    [Fintype m] [Fintype k] [DecidableEq k] {B : Matrix m k R} {G : Matrix k m R}
    (hB : B.IsInnerInverse G) (hrank : B.rank = Fintype.card k) : G * B = 1 :=
  mul_eq_one_of_isInnerInverse_of_mulVec_injective hB
    ((rank_eq_card_iff_mulVec_injective (B := B)).mp hrank)

/-- If `A * X_til = B_til`, `B_bul` is an inner `{1}`-inverse of `B_til`, and `B_til.mulVec` is
injective, then `X_til * B_bul` is an outer `{2}`-inverse of `A`. -/
theorem isOuterInverse_mul_of_isInnerInverse
    {m n k R : Type*} [Semiring R] [Fintype m] [Fintype n] [Fintype k]
    {A : Matrix m n R} {X_til : Matrix n k R} {B_til : Matrix m k R} {B_bul : Matrix k m R}
    (hAX : A * X_til = B_til) (hB : B_til.IsInnerInverse B_bul)
    (hinj : Function.Injective B_til.mulVec) : A.IsOuterInverse (X_til * B_bul) := by
  classical
  have hBB : B_bul * B_til = 1 := mul_eq_one_of_isInnerInverse_of_mulVec_injective hB hinj
  rw [isOuterInverse_iff]
  calc (X_til * B_bul) * A * (X_til * B_bul)
      = X_til * (B_bul * (A * X_til)) * B_bul := by simp only [Matrix.mul_assoc]
    _ = X_til * B_bul := by rw [hAX, hBB, Matrix.mul_one]

/-- Over any commutative semiring `R` satisfying `StrongRankCondition R` (in particular any field),
if `Fintype.card k < A.rank`, then `X_til * B_bul` cannot be an inner `{1}`-inverse of `A`. -/
theorem not_isInnerInverse_mul_of_card_lt_rank
    {m n k R : Type*} [CommSemiring R] [StrongRankCondition R] [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n R) (X_til : Matrix n k R) (B_bul : Matrix k m R)
    (hcard : Fintype.card k < A.rank) : ¬ A.IsInnerInverse (X_til * B_bul) := fun h ↦
  (not_le_of_gt hcard)
    (h.rank_le.trans ((rank_mul_le_left X_til B_bul).trans X_til.rank_le_card_width))

end MatrixOuterInverse

/-! ### Inner-inverse preservation, solution reconstruction, and interpolation -/

section MatrixInnerInverse

variable {m n k R : Type*} [Ring R] [Fintype m] [Fintype n] [Fintype k] [DecidableEq m]

/-- Under `A.IsInnerInverse A_dag` and `A * X_til = B_til`, left multiplication by `A` cancels the
constraint update: `A * constrainedPinv A_dag X_til B_til B_bul = A * A_dag`. -/
theorem mul_constrainedPinv {A : Matrix m n R} {A_dag : Matrix n m R} {X_til : Matrix n k R}
    {B_til : Matrix m k R} (B_bul : Matrix k m R)
    (hA : A.IsInnerInverse A_dag) (hAX : A * X_til = B_til) :
    A * constrainedPinv A_dag X_til B_til B_bul = A * A_dag := by
  have hAA_B : A * A_dag * B_til = B_til := by
    calc A * A_dag * B_til = A * A_dag * (A * X_til) := by rw [hAX]
      _ = (A * A_dag * A) * X_til := by simp only [Matrix.mul_assoc]
      _ = B_til := by rw [hA.mul_mul_eq_self, hAX]
  calc A * constrainedPinv A_dag X_til B_til B_bul
      = (A * A_dag) * (1 - B_til * B_bul) + (A * X_til) * B_bul := by
          simp only [constrainedPinv_def, Matrix.mul_add, Matrix.mul_assoc]
    _ = A * A_dag - (A * A_dag * B_til) * B_bul + B_til * B_bul := by
          rw [Matrix.mul_sub, Matrix.mul_one, hAX, Matrix.mul_assoc (A * A_dag) B_til B_bul]
    _ = A * A_dag := by rw [hAA_B, sub_add_cancel]

/-- Over a ring `R`, if `A_dag` is an inner `{1}`-inverse of `A` and `A * X_til = B_til`, then
`constrainedPinv A_dag X_til B_til B_bul` is also an inner `{1}`-inverse of `A`. -/
theorem isInnerInverse_constrainedPinv {A : Matrix m n R} {A_dag : Matrix n m R}
    {X_til : Matrix n k R} {B_til : Matrix m k R} (B_bul : Matrix k m R)
    (hA : A.IsInnerInverse A_dag) (hAX : A * X_til = B_til) :
    A.IsInnerInverse (constrainedPinv A_dag X_til B_til B_bul) := by
  rw [isInnerInverse_iff, mul_constrainedPinv B_bul hA hAX, hA.mul_mul_eq_self]

/-- Over a star-ring `R`, if `A_dag` is a least-squares `{1,3}`-inverse of `A` and
`A * X_til = B_til`, then `constrainedPinv A_dag X_til B_til B_bul` remains a least-squares
`{1,3}`-inverse of `A`. -/
theorem isLeastSquaresInverse_constrainedPinv [StarRing R] {A : Matrix m n R}
    {A_dag : Matrix n m R} {X_til : Matrix n k R} {B_til : Matrix m k R} (B_bul : Matrix k m R)
    (hA : A.IsLeastSquaresInverse A_dag) (hAX : A * X_til = B_til) :
    A.IsLeastSquaresInverse (constrainedPinv A_dag X_til B_til B_bul) :=
  ⟨isInnerInverse_constrainedPinv B_bul hA.isInnerInverse hAX,
    by rw [mul_constrainedPinv B_bul hA.isInnerInverse hAX]; exact hA.isHermitian_mul_left⟩

/-- Exact solution reconstruction for `A *ᵥ x`: under `A.IsInnerInverse A_dag` and
`A * X_til = B_til`, `A *ᵥ (constrainedPinv A_dag X_til B_til B_bul *ᵥ (A *ᵥ x)) = A *ᵥ x`. -/
theorem mulVec_constrainedPinv_mulVec {A : Matrix m n R} {A_dag : Matrix n m R}
    {X_til : Matrix n k R} {B_til : Matrix m k R} (B_bul : Matrix k m R)
    (hA : A.IsInnerInverse A_dag) (hAX : A * X_til = B_til) (x : n → R) :
    A *ᵥ (constrainedPinv A_dag X_til B_til B_bul *ᵥ (A *ᵥ x)) = A *ᵥ x := by
  rw [mulVec_mulVec, mulVec_mulVec, (isInnerInverse_constrainedPinv B_bul hA hAX).mul_mul_eq_self]

end MatrixInnerInverse

/-- Exact solution reconstruction on `LinearMap.range A.mulVecLin` over a commutative ring `R`:
for any `b ∈ LinearMap.range A.mulVecLin`,
`A *ᵥ (constrainedPinv A_dag X_til B_til B_bul *ᵥ b) = b`. -/
theorem mulVec_constrainedPinv_eq_of_mem_range {m n k R : Type*} [CommRing R]
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq m]
    {A : Matrix m n R} {A_dag : Matrix n m R} {X_til : Matrix n k R} {B_til : Matrix m k R}
    (B_bul : Matrix k m R) (hA : A.IsInnerInverse A_dag) (hAX : A * X_til = B_til)
    {b : m → R} (hb : b ∈ LinearMap.range A.mulVecLin) :
    A *ᵥ (constrainedPinv A_dag X_til B_til B_bul *ᵥ b) = b := by
  obtain ⟨x, rfl⟩ := hb
  exact mulVec_constrainedPinv_mulVec B_bul hA hAX x

section MatrixInterpolation

variable {m n k R : Type*} [Ring R] [Fintype m] [Fintype k] [DecidableEq m]

/-- Exact constraint interpolation under a left inverse `B_bul * B_til = 1`:
`constrainedPinv A_dag X_til B_til B_bul * B_til = X_til`. -/
theorem constrainedPinv_mul_eq_of_mul_eq_one [DecidableEq k]
    (A_dag : Matrix n m R) (X_til : Matrix n k R) {B_til : Matrix m k R} {B_bul : Matrix k m R}
    (hB : B_bul * B_til = 1) : constrainedPinv A_dag X_til B_til B_bul * B_til = X_til := by
  calc constrainedPinv A_dag X_til B_til B_bul * B_til
      = A_dag * ((1 - B_til * B_bul) * B_til) + X_til * (B_bul * B_til) := by
          rw [constrainedPinv_def, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = A_dag * (B_til - B_til * (B_bul * B_til)) + X_til * (B_bul * B_til) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = X_til := by rw [hB, Matrix.mul_one, sub_self, Matrix.mul_zero, zero_add, Matrix.mul_one]

/-- Exact constraint interpolation: whenever `B_til.IsInnerInverse B_bul` and `B_til.mulVec` is
injective, `constrainedPinv A_dag X_til B_til B_bul * B_til = X_til`. -/
theorem constrainedPinv_mul_eq (A_dag : Matrix n m R) (X_til : Matrix n k R)
    {B_til : Matrix m k R} {B_bul : Matrix k m R}
    (hB : B_til.IsInnerInverse B_bul) (hinj : Function.Injective B_til.mulVec) :
    constrainedPinv A_dag X_til B_til B_bul * B_til = X_til := by
  classical
  exact constrainedPinv_mul_eq_of_mul_eq_one A_dag X_til
    (mul_eq_one_of_isInnerInverse_of_mulVec_injective hB hinj)

/-- Vector form of exact constraint interpolation under `B_bul * B_til = 1`. -/
theorem constrainedPinv_mulVec_mul_eq_of_mul_eq_one [DecidableEq k]
    (A_dag : Matrix n m R) (X_til : Matrix n k R) {B_til : Matrix m k R} {B_bul : Matrix k m R}
    (hB : B_bul * B_til = 1) (z : k → R) :
    constrainedPinv A_dag X_til B_til B_bul *ᵥ (B_til *ᵥ z) = X_til *ᵥ z := by
  rw [mulVec_mulVec, constrainedPinv_mul_eq_of_mul_eq_one A_dag X_til hB]

/-- Vector form of exact constraint interpolation: whenever `B_til.IsInnerInverse B_bul` and
`B_til.mulVec` is injective, `constrainedPinv A_dag X_til B_til B_bul *ᵥ (B_til *ᵥ z) = X_til *ᵥ z`
for all `z : k → R`. -/
theorem constrainedPinv_mulVec_mul_eq (A_dag : Matrix n m R) (X_til : Matrix n k R)
    {B_til : Matrix m k R} {B_bul : Matrix k m R}
    (hB : B_til.IsInnerInverse B_bul) (hinj : Function.Injective B_til.mulVec) (z : k → R) :
    constrainedPinv A_dag X_til B_til B_bul *ᵥ (B_til *ᵥ z) = X_til *ᵥ z := by
  rw [mulVec_mulVec, constrainedPinv_mul_eq A_dag X_til hB hinj]

/-- Columnwise exact constraint interpolation: each `B_til.col j` maps to `X_til.col j`. -/
theorem constrainedPinv_mulVec_col (A_dag : Matrix n m R) (X_til : Matrix n k R)
    {B_til : Matrix m k R} {B_bul : Matrix k m R}
    (hB : B_til.IsInnerInverse B_bul) (hinj : Function.Injective B_til.mulVec) (j : k) :
    constrainedPinv A_dag X_til B_til B_bul *ᵥ B_til.col j = X_til.col j := by
  classical
  have h := constrainedPinv_mulVec_mul_eq A_dag X_til hB hinj (Pi.single j (1 : R))
  simpa only [mulVec_single, MulOpposite.op_one, one_smul] using h

end MatrixInterpolation

section MatrixMoorePenrose

variable {m n k R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype k] [DecidableEq m]

/-- Over a star-ordered field `R`, choosing `A_dag = A.pinv` and `B_bul = B_til.pinv` under
`A * X_til = B_til` and injective `B_til.mulVec` yields a least-squares `{1,3}`-inverse
`C = constrainedPinv A.pinv X_til B_til B_til.pinv` with `A * C = A * A.pinv` and
`C * B_til = X_til`. -/
theorem constrainedPinv_pinv {A : Matrix m n R} {X_til : Matrix n k R} {B_til : Matrix m k R}
    (hAX : A * X_til = B_til) (hinj : Function.Injective B_til.mulVec) :
    let C := constrainedPinv A.pinv X_til B_til B_til.pinv
    A.IsLeastSquaresInverse C ∧ A * C = A * A.pinv ∧ C * B_til = X_til :=
  ⟨isLeastSquaresInverse_constrainedPinv B_til.pinv (isLeastSquaresInverse_pinv A) hAX,
    mul_constrainedPinv B_til.pinv (isMoorePenroseInverse_pinv A).isInnerInverse hAX,
    constrainedPinv_mul_eq A.pinv X_til (isMoorePenroseInverse_pinv B_til).isInnerInverse hinj⟩

end MatrixMoorePenrose

/-! ### Rank lower bound and rank-enhancement theorems -/

section MatrixRank

/-- Over any commutative ring `R` satisfying `StrongRankCondition R`, `A.IsInnerInverse A_dag` and
`A * X_til = B_til` imply `A.rank ≤ (constrainedPinv A_dag X_til B_til B_bul).rank`. -/
theorem rank_le_rank_constrainedPinv
    {m n k R : Type*} [CommRing R] [StrongRankCondition R]
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq m]
    {A : Matrix m n R} {A_dag : Matrix n m R} {X_til : Matrix n k R} {B_til : Matrix m k R}
    (B_bul : Matrix k m R) (hA : A.IsInnerInverse A_dag) (hAX : A * X_til = B_til) :
    A.rank ≤ (constrainedPinv A_dag X_til B_til B_bul).rank :=
  (isInnerInverse_constrainedPinv B_bul hA hAX).rank_le

/-- When `G : Matrix n m R` annihilates `B_til` (`G * B_til = 0`), the constrained update reduces
to `constrainedPinv G X_til B_til B_bul = G + X_til * B_bul`. -/
theorem constrainedPinv_eq_add_of_mul_eq_zero
    {m n k R : Type*} [Ring R] [Fintype m] [Fintype k] [DecidableEq m]
    {G : Matrix n m R} (X_til : Matrix n k R) {B_til : Matrix m k R} (B_bul : Matrix k m R)
    (hG : G * B_til = 0) : constrainedPinv G X_til B_til B_bul = G + X_til * B_bul := by
  rw [constrainedPinv_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hG,
    Matrix.zero_mul, sub_zero]

/-- When `G * B_til = 0` and `B_bul * B_til = 1`, right multiplication by `1 - B_til * B_bul`
recovers `G` from `constrainedPinv G X_til B_til B_bul`. -/
theorem constrainedPinv_mul_one_sub_eq_of_mul_eq_zero
    {m n k R : Type*} [Ring R] [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    {G : Matrix n m R} (X_til : Matrix n k R) {B_til : Matrix m k R} {B_bul : Matrix k m R}
    (hG : G * B_til = 0) (hB : B_bul * B_til = 1) :
    constrainedPinv G X_til B_til B_bul * (1 - B_til * B_bul) = G := by
  rw [constrainedPinv_eq_add_of_mul_eq_zero X_til B_bul hG, Matrix.add_mul, Matrix.mul_sub,
    Matrix.mul_one, ← Matrix.mul_assoc G B_til B_bul, hG, Matrix.zero_mul, sub_zero,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc X_til B_bul (B_til * B_bul),
    ← Matrix.mul_assoc B_bul B_til B_bul, hB, Matrix.one_mul, sub_self, add_zero]

/-- Over a commutative ring `R`, when `G * B_til = 0` and `B_bul * B_til = 1`, the range of
`constrainedPinv G X_til B_til B_bul` equals
`LinearMap.range G.mulVecLin ⊔ LinearMap.range X_til.mulVecLin`. -/
theorem range_mulVecLin_constrainedPinv
    {m n k R : Type*} [CommRing R] [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    {G : Matrix n m R} (X_til : Matrix n k R) {B_til : Matrix m k R} {B_bul : Matrix k m R}
    (hG : G * B_til = 0) (hB : B_bul * B_til = 1) :
    LinearMap.range (constrainedPinv G X_til B_til B_bul).mulVecLin =
      LinearMap.range G.mulVecLin ⊔ LinearMap.range X_til.mulVecLin := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨y, rfl⟩
    rw [mulVecLin_apply, constrainedPinv_eq_add_of_mul_eq_zero X_til B_bul hG, add_mulVec,
      ← mulVec_mulVec]
    exact Submodule.add_mem_sup ⟨y, rfl⟩ ⟨B_bul *ᵥ y, rfl⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨(1 - B_til * B_bul) *ᵥ y, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, constrainedPinv_mul_one_sub_eq_of_mul_eq_zero X_til hG hB]
    rfl
  · rintro _ ⟨z, rfl⟩
    refine ⟨B_til *ᵥ z, ?_⟩
    rw [mulVecLin_apply, constrainedPinv_mulVec_mul_eq_of_mul_eq_one G X_til hB z]; rfl

/-- **Additive rank enhancement.** Over a field `K`, if `G * B_til = 0`, `B_bul * B_til = 1`, and
the column ranges of `G` and `X_til` are disjoint, then
`(constrainedPinv G X_til B_til B_bul).rank = G.rank + X_til.rank`. -/
theorem rank_constrainedPinv_eq_add
    {m n k K : Type*} [Field K] [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    {G : Matrix n m K} {X_til : Matrix n k K} {B_til : Matrix m k K} {B_bul : Matrix k m K}
    (hG : G * B_til = 0) (hB : B_bul * B_til = 1)
    (hdisj : Disjoint (LinearMap.range G.mulVecLin) (LinearMap.range X_til.mulVecLin)) :
    (constrainedPinv G X_til B_til B_bul).rank = G.rank + X_til.rank := by
  rw [Matrix.rank, range_mulVecLin_constrainedPinv X_til hG hB]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range G.mulVecLin) (LinearMap.range X_til.mulVecLin)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum; exact hsum

/-- **Strict rank enhancement.** Under the hypotheses of `rank_constrainedPinv_eq_add`, if
`X_til ≠ 0`, then `G.rank < (constrainedPinv G X_til B_til B_bul).rank`. -/
theorem rank_lt_rank_constrainedPinv
    {m n k K : Type*} [Field K] [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    {G : Matrix n m K} {X_til : Matrix n k K} {B_til : Matrix m k K} {B_bul : Matrix k m K}
    (hG : G * B_til = 0) (hB : B_bul * B_til = 1)
    (hdisj : Disjoint (LinearMap.range G.mulVecLin) (LinearMap.range X_til.mulVecLin))
    (hX : X_til ≠ 0) : G.rank < (constrainedPinv G X_til B_til B_bul).rank := by
  rw [rank_constrainedPinv_eq_add hG hB hdisj]
  have hpos : 0 < X_til.rank := by
    by_contra hle
    have hbot : LinearMap.range X_til.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos hle)
    apply hX; ext i j
    have hmem : X_til *ᵥ Pi.single j (1 : K) ∈ LinearMap.range X_til.mulVecLin :=
      ⟨Pi.single j (1 : K), rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    simpa only [mulVec_single, MulOpposite.op_one, one_smul, col_apply, Pi.zero_apply,
      Matrix.zero_apply] using congrArg (fun v : n → K ↦ v i) hmem
  omega

end MatrixRank

end PaperLib.Matrix

/-! ### Module-theoretic constrained generalized pseudoinverses on `LinearMap` -/

namespace PaperLib.LinearMap

open _root_.LinearMap

section LinearMapConstrained

variable {R M N K : Type*} [Semiring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommMonoid K] [Module R K]

/-- Over a semiring `R`, the constrained generalized pseudoinverse
`A_dag ∘ₗ (LinearMap.id - B_til ∘ₗ B_bul) + X_til ∘ₗ B_bul : N →ₗ[R] M`. -/
def constrainedPinv (A_dag : N →ₗ[R] M) (X_til : K →ₗ[R] M) (B_til : K →ₗ[R] N)
    (B_bul : N →ₗ[R] K) : N →ₗ[R] M :=
  A_dag ∘ₗ (LinearMap.id - B_til ∘ₗ B_bul) + X_til ∘ₗ B_bul

/-- Definitional composition formula for `LinearMap.constrainedPinv`. -/
theorem constrainedPinv_def (A_dag : N →ₗ[R] M) (X_til : K →ₗ[R] M) (B_til : K →ₗ[R] N)
    (B_bul : N →ₗ[R] K) :
    constrainedPinv A_dag X_til B_til B_bul =
      A_dag ∘ₗ (LinearMap.id - B_til ∘ₗ B_bul) + X_til ∘ₗ B_bul := by rfl

/-- Pointwise evaluation of `LinearMap.constrainedPinv`. -/
@[simp, grind =]
theorem constrainedPinv_apply (A_dag : N →ₗ[R] M) (X_til : K →ₗ[R] M) (B_til : K →ₗ[R] N)
    (B_bul : N →ₗ[R] K) (y : N) :
    constrainedPinv A_dag X_til B_til B_bul y =
      A_dag (y - B_til (B_bul y)) + X_til (B_bul y) := by rfl

/-- When `A_dag = 0`, `LinearMap.constrainedPinv` reduces to `X_til ∘ₗ B_bul`. -/
@[simp, grind =]
theorem constrainedPinv_zero_left (X_til : K →ₗ[R] M) (B_til : K →ₗ[R] N) (B_bul : N →ₗ[R] K) :
    constrainedPinv (0 : N →ₗ[R] M) X_til B_til B_bul = X_til ∘ₗ B_bul := by ext y; simp

/-- When `X_til = 0`, `LinearMap.constrainedPinv` reduces to
`A_dag ∘ₗ (LinearMap.id - B_til ∘ₗ B_bul)`. -/
@[simp, grind =]
theorem constrainedPinv_zero_mid (A_dag : N →ₗ[R] M) (B_til : K →ₗ[R] N) (B_bul : N →ₗ[R] K) :
    constrainedPinv A_dag (0 : K →ₗ[R] M) B_til B_bul =
      A_dag ∘ₗ (LinearMap.id - B_til ∘ₗ B_bul) := by ext y; simp

/-- When `B_til = 0`, `LinearMap.constrainedPinv` reduces to `A_dag + X_til ∘ₗ B_bul`. -/
@[simp, grind =]
theorem constrainedPinv_zero_rhs (A_dag : N →ₗ[R] M) (X_til : K →ₗ[R] M) (B_bul : N →ₗ[R] K) :
    constrainedPinv A_dag X_til (0 : K →ₗ[R] N) B_bul = A_dag + X_til ∘ₗ B_bul := by ext y; simp

/-- When `B_bul = 0`, `LinearMap.constrainedPinv` reduces to `A_dag`. -/
@[simp, grind =]
theorem constrainedPinv_zero_right (A_dag : N →ₗ[R] M) (X_til : K →ₗ[R] M) (B_til : K →ₗ[R] N) :
    constrainedPinv A_dag X_til B_til (0 : N →ₗ[R] K) = A_dag := by ext y; simp

/-- When `X_til = A_dag ∘ₗ B_til`, `LinearMap.constrainedPinv` equals `A_dag`. -/
@[simp, grind =]
theorem constrainedPinv_eq_self_of_comp (A_dag : N →ₗ[R] M) (B_til : K →ₗ[R] N)
    (B_bul : N →ₗ[R] K) :
    constrainedPinv A_dag (A_dag ∘ₗ B_til) B_til B_bul = A_dag := by
  ext y; simp [map_sub, sub_add_cancel]

/-- Range-projector invariance: if `A.IsInnerInverse A_dag` and `A ∘ₗ X_til = B_til`, then
`A ∘ₗ constrainedPinv A_dag X_til B_til B_bul = A ∘ₗ A_dag`. -/
theorem comp_constrainedPinv {A : M →ₗ[R] N} {A_dag : N →ₗ[R] M} {X_til : K →ₗ[R] M}
    {B_til : K →ₗ[R] N} (B_bul : N →ₗ[R] K)
    (hA : A.IsInnerInverse A_dag) (hAX : A ∘ₗ X_til = B_til) :
    A ∘ₗ constrainedPinv A_dag X_til B_til B_bul = A ∘ₗ A_dag := by
  ext y
  have hAXy : A (X_til (B_bul y)) = B_til (B_bul y) := LinearMap.congr_fun hAX (B_bul y)
  have hAA_B : A (A_dag (B_til (B_bul y))) = B_til (B_bul y) := by
    rw [← hAXy, hA.apply_apply_apply]
  simp [map_add, map_sub, hAA_B, hAXy, sub_add_cancel]

/-- Inner-inverse preservation: if `A.IsInnerInverse A_dag` and `A ∘ₗ X_til = B_til`, then
`A.IsInnerInverse (constrainedPinv A_dag X_til B_til B_bul)`. -/
theorem isInnerInverse_constrainedPinv {A : M →ₗ[R] N} {A_dag : N →ₗ[R] M} {X_til : K →ₗ[R] M}
    {B_til : K →ₗ[R] N} (B_bul : N →ₗ[R] K)
    (hA : A.IsInnerInverse A_dag) (hAX : A ∘ₗ X_til = B_til) :
    A.IsInnerInverse (constrainedPinv A_dag X_til B_til B_bul) := by
  rw [isInnerInverse_iff, ← LinearMap.comp_assoc, comp_constrainedPinv B_bul hA hAX,
    LinearMap.comp_assoc, hA.comp_comp_eq_self]

/-- Outer-inverse criterion for `X_til ∘ₗ B_bul`: if `A ∘ₗ X_til = B_til`,
`B_til.IsInnerInverse B_bul`, and `B_til` is injective, then `(X_til ∘ₗ B_bul).IsInnerInverse A`
(meaning `(X_til ∘ₗ B_bul) ∘ₗ A ∘ₗ (X_til ∘ₗ B_bul) = X_til ∘ₗ B_bul`). -/
theorem isOuterInverse_comp_of_isInnerInverse {A : M →ₗ[R] N} {X_til : K →ₗ[R] M}
    {B_til : K →ₗ[R] N} {B_bul : N →ₗ[R] K}
    (hAX : A ∘ₗ X_til = B_til) (hB : B_til.IsInnerInverse B_bul)
    (hinj : Function.Injective B_til) : (X_til ∘ₗ B_bul).IsInnerInverse A := by
  have hBB : B_bul ∘ₗ B_til = LinearMap.id := hB.injective_iff.mp hinj
  rw [isInnerInverse_iff]; ext y
  have h1 : B_bul (A (X_til (B_bul y))) = B_bul y := by
    rw [← LinearMap.comp_apply (f := A) (g := X_til), hAX]
    exact LinearMap.congr_fun hBB (B_bul y)
  simp only [comp_apply, h1]

/-- Exact constraint interpolation under a left inverse `B_bul ∘ₗ B_til = LinearMap.id`. -/
theorem constrainedPinv_comp_eq_of_comp_eq_id (A_dag : N →ₗ[R] M) (X_til : K →ₗ[R] M)
    {B_til : K →ₗ[R] N} {B_bul : N →ₗ[R] K} (hB : B_bul ∘ₗ B_til = LinearMap.id) :
    constrainedPinv A_dag X_til B_til B_bul ∘ₗ B_til = X_til := by
  ext z; have hz : B_bul (B_til z) = z := LinearMap.congr_fun hB z; simp [hz]

/-- Exact constraint interpolation: whenever `B_til.IsInnerInverse B_bul` and `B_til` is
injective, `constrainedPinv A_dag X_til B_til B_bul ∘ₗ B_til = X_til`. -/
theorem constrainedPinv_comp_eq (A_dag : N →ₗ[R] M) (X_til : K →ₗ[R] M)
    {B_til : K →ₗ[R] N} {B_bul : N →ₗ[R] K}
    (hB : B_til.IsInnerInverse B_bul) (hinj : Function.Injective B_til) :
    constrainedPinv A_dag X_til B_til B_bul ∘ₗ B_til = X_til :=
  constrainedPinv_comp_eq_of_comp_eq_id A_dag X_til (hB.injective_iff.mp hinj)

end LinearMapConstrained

/-- For an annihilating linear map `G ∘ₗ B_til = 0` and left inverse `B_bul ∘ₗ B_til = id`, the
range of `constrainedPinv G X_til B_til B_bul` equals `range G ⊔ range X_til`. -/
theorem range_constrainedPinv_of_comp_eq_zero {R M N K : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup K] [Module R K]
    {G : N →ₗ[R] M} (X_til : K →ₗ[R] M) {B_til : K →ₗ[R] N} {B_bul : N →ₗ[R] K}
    (hG : G ∘ₗ B_til = 0) (hB : B_bul ∘ₗ B_til = LinearMap.id) :
    range (constrainedPinv G X_til B_til B_bul) = range G ⊔ range X_til := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨y, rfl⟩
    have hGB : G (B_til (B_bul y)) = 0 := LinearMap.congr_fun hG (B_bul y)
    rw [constrainedPinv_apply, map_sub, hGB, sub_zero]
    exact Submodule.add_mem_sup ⟨y, rfl⟩ ⟨B_bul y, rfl⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨y - B_til (B_bul y), ?_⟩
    have hBB : B_bul (y - B_til (B_bul y)) = 0 := by
      have hBz : B_bul (B_til (B_bul y)) = B_bul y := LinearMap.congr_fun hB (B_bul y)
      rw [map_sub, hBz, sub_self]
    have hGB : G (B_til (B_bul y)) = 0 := LinearMap.congr_fun hG (B_bul y)
    rw [constrainedPinv_apply, hBB, map_zero, map_zero, add_zero, sub_zero, map_sub, hGB, sub_zero]
  · rintro _ ⟨z, rfl⟩
    exact ⟨B_til z, LinearMap.congr_fun (constrainedPinv_comp_eq_of_comp_eq_id G X_til hB) z⟩

end PaperLib.LinearMap

/-! ### Bounded Hilbert-space operators on `ContinuousLinearMap` -/

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section TopologicalConstrained

variable {𝕜 H₁ H₂ K : Type*} [Ring 𝕜]
  [TopologicalSpace H₁] [AddCommGroup H₁] [Module 𝕜 H₁] [IsTopologicalAddGroup H₁]
  [TopologicalSpace H₂] [AddCommGroup H₂] [Module 𝕜 H₂] [IsTopologicalAddGroup H₂]
  [TopologicalSpace K] [AddCommMonoid K] [Module 𝕜 K]

/-- Over a topological ring `𝕜`, the bounded constrained generalized pseudoinverse
`A_dag.comp (id - B_til.comp B_bul) + X_til.comp B_bul : H₂ →L[𝕜] H₁`. -/
def constrainedPinv (A_dag : H₂ →L[𝕜] H₁) (X_til : K →L[𝕜] H₁) (B_til : K →L[𝕜] H₂)
    (B_bul : H₂ →L[𝕜] K) : H₂ →L[𝕜] H₁ :=
  A_dag.comp (ContinuousLinearMap.id 𝕜 H₂ - B_til.comp B_bul) + X_til.comp B_bul

/-- Definitional composition formula for `ContinuousLinearMap.constrainedPinv`. -/
theorem constrainedPinv_def (A_dag : H₂ →L[𝕜] H₁) (X_til : K →L[𝕜] H₁)
    (B_til : K →L[𝕜] H₂) (B_bul : H₂ →L[𝕜] K) :
    constrainedPinv A_dag X_til B_til B_bul =
      A_dag.comp (ContinuousLinearMap.id 𝕜 H₂ - B_til.comp B_bul) + X_til.comp B_bul := by rfl

/-- Pointwise evaluation of `ContinuousLinearMap.constrainedPinv`. -/
@[simp, grind =]
theorem constrainedPinv_apply (A_dag : H₂ →L[𝕜] H₁) (X_til : K →L[𝕜] H₁)
    (B_til : K →L[𝕜] H₂) (B_bul : H₂ →L[𝕜] K) (y : H₂) :
    constrainedPinv A_dag X_til B_til B_bul y =
      A_dag (y - B_til (B_bul y)) + X_til (B_bul y) := by rfl

/-- The underlying `LinearMap` of `ContinuousLinearMap.constrainedPinv` is
`LinearMap.constrainedPinv`. -/
@[simp]
theorem toLinearMap_constrainedPinv (A_dag : H₂ →L[𝕜] H₁) (X_til : K →L[𝕜] H₁)
    (B_til : K →L[𝕜] H₂) (B_bul : H₂ →L[𝕜] K) :
    (constrainedPinv A_dag X_til B_til B_bul : H₂ →ₗ[𝕜] H₁) =
      LinearMap.constrainedPinv (A_dag : H₂ →ₗ[𝕜] H₁) (X_til : K →ₗ[𝕜] H₁)
        (B_til : K →ₗ[𝕜] H₂) (B_bul : H₂ →ₗ[𝕜] K) := by ext y; rfl

/-- When `A_dag = 0`, `ContinuousLinearMap.constrainedPinv` reduces to `X_til.comp B_bul`. -/
@[simp, grind =]
theorem constrainedPinv_zero_left (X_til : K →L[𝕜] H₁) (B_til : K →L[𝕜] H₂)
    (B_bul : H₂ →L[𝕜] K) :
    constrainedPinv (0 : H₂ →L[𝕜] H₁) X_til B_til B_bul = X_til.comp B_bul := by ext y; simp

/-- When `X_til = 0`, `ContinuousLinearMap.constrainedPinv` reduces to
`A_dag.comp (id - B_til.comp B_bul)`. -/
@[simp, grind =]
theorem constrainedPinv_zero_mid (A_dag : H₂ →L[𝕜] H₁) (B_til : K →L[𝕜] H₂)
    (B_bul : H₂ →L[𝕜] K) :
    constrainedPinv A_dag (0 : K →L[𝕜] H₁) B_til B_bul =
      A_dag.comp (ContinuousLinearMap.id 𝕜 H₂ - B_til.comp B_bul) := by ext y; simp

/-- When `B_til = 0`, `ContinuousLinearMap.constrainedPinv` equals `A_dag + X_til.comp B_bul`. -/
@[simp, grind =]
theorem constrainedPinv_zero_rhs (A_dag : H₂ →L[𝕜] H₁) (X_til : K →L[𝕜] H₁)
    (B_bul : H₂ →L[𝕜] K) :
    constrainedPinv A_dag X_til (0 : K →L[𝕜] H₂) B_bul = A_dag + X_til.comp B_bul := by ext y; simp

/-- When `B_bul = 0`, `ContinuousLinearMap.constrainedPinv` reduces to `A_dag`. -/
@[simp, grind =]
theorem constrainedPinv_zero_right (A_dag : H₂ →L[𝕜] H₁) (X_til : K →L[𝕜] H₁)
    (B_til : K →L[𝕜] H₂) :
    constrainedPinv A_dag X_til B_til (0 : H₂ →L[𝕜] K) = A_dag := by ext y; simp

/-- When `X_til = A_dag.comp B_til`, `ContinuousLinearMap.constrainedPinv` equals `A_dag`. -/
@[simp, grind =]
theorem constrainedPinv_eq_self_of_comp (A_dag : H₂ →L[𝕜] H₁) (B_til : K →L[𝕜] H₂)
    (B_bul : H₂ →L[𝕜] K) :
    constrainedPinv A_dag (A_dag.comp B_til) B_til B_bul = A_dag := by
  apply coe_injective
  rw [toLinearMap_constrainedPinv, toLinearMap_comp]
  exact LinearMap.constrainedPinv_eq_self_of_comp _ _ _

/-- Range-projector invariance for bounded linear operators: if `A` and `A_dag` form a Penrose
`{1}`-inverse pair and `A.comp X_til = B_til`, then
`A.comp (constrainedPinv A_dag X_til B_til B_bul) = A.comp A_dag`. -/
theorem comp_constrainedPinv {A : H₁ →L[𝕜] H₂} {A_dag : H₂ →L[𝕜] H₁} {X_til : K →L[𝕜] H₁}
    {B_til : K →L[𝕜] H₂} (B_bul : H₂ →L[𝕜] K)
    (hA : LinearMap.IsInnerInverse (A : H₁ →ₗ[𝕜] H₂) (A_dag : H₂ →ₗ[𝕜] H₁))
    (hAX : A.comp X_til = B_til) :
    A.comp (constrainedPinv A_dag X_til B_til B_bul) = A.comp A_dag := by
  apply coe_injective
  rw [toLinearMap_comp, toLinearMap_constrainedPinv, toLinearMap_comp]
  exact LinearMap.comp_constrainedPinv (B_bul : H₂ →ₗ[𝕜] K) hA
    (by simpa only [toLinearMap_comp] using congrArg ContinuousLinearMap.toLinearMap hAX)

/-- Inner `{1}`-inverse preservation for bounded linear operators. -/
theorem isInnerInverse_constrainedPinv {A : H₁ →L[𝕜] H₂} {A_dag : H₂ →L[𝕜] H₁}
    {X_til : K →L[𝕜] H₁} {B_til : K →L[𝕜] H₂} (B_bul : H₂ →L[𝕜] K)
    (hA : LinearMap.IsInnerInverse (A : H₁ →ₗ[𝕜] H₂) (A_dag : H₂ →ₗ[𝕜] H₁))
    (hAX : A.comp X_til = B_til) :
    LinearMap.IsInnerInverse (A : H₁ →ₗ[𝕜] H₂)
      (constrainedPinv A_dag X_til B_til B_bul : H₂ →ₗ[𝕜] H₁) := by
  rw [toLinearMap_constrainedPinv]
  exact LinearMap.isInnerInverse_constrainedPinv (B_bul : H₂ →ₗ[𝕜] K) hA
    (by simpa only [toLinearMap_comp] using congrArg ContinuousLinearMap.toLinearMap hAX)

/-- Exact bounded-operator constraint interpolation under a left inverse
`B_bul.comp B_til = ContinuousLinearMap.id 𝕜 K`. -/
theorem constrainedPinv_comp_eq_of_comp_eq_id (A_dag : H₂ →L[𝕜] H₁) (X_til : K →L[𝕜] H₁)
    {B_til : K →L[𝕜] H₂} {B_bul : H₂ →L[𝕜] K}
    (hB : B_bul.comp B_til = ContinuousLinearMap.id 𝕜 K) :
    (constrainedPinv A_dag X_til B_til B_bul).comp B_til = X_til := by
  have hB' : (B_bul : H₂ →ₗ[𝕜] K) ∘ₗ (B_til : K →ₗ[𝕜] H₂) = LinearMap.id := by
    simpa only [toLinearMap_comp, coe_id] using congrArg ContinuousLinearMap.toLinearMap hB
  apply coe_injective
  rw [toLinearMap_comp, toLinearMap_constrainedPinv]
  exact LinearMap.constrainedPinv_comp_eq_of_comp_eq_id (A_dag : H₂ →ₗ[𝕜] H₁)
    (X_til : K →ₗ[𝕜] H₁) hB'

/-- Exact bounded-operator constraint interpolation: whenever `B_bul` is an inner `{1}`-inverse
of `B_til` and `B_til` is injective,
`(constrainedPinv A_dag X_til B_til B_bul).comp B_til = X_til`. -/
theorem constrainedPinv_comp_eq (A_dag : H₂ →L[𝕜] H₁) (X_til : K →L[𝕜] H₁)
    {B_til : K →L[𝕜] H₂} {B_bul : H₂ →L[𝕜] K}
    (hB : LinearMap.IsInnerInverse (B_til : K →ₗ[𝕜] H₂) (B_bul : H₂ →ₗ[𝕜] K))
    (hinj : Function.Injective B_til) :
    (constrainedPinv A_dag X_til B_til B_bul).comp B_til = X_til := by
  apply coe_injective
  rw [toLinearMap_comp, toLinearMap_constrainedPinv]
  exact LinearMap.constrainedPinv_comp_eq (A_dag : H₂ →ₗ[𝕜] H₁) (X_til : K →ₗ[𝕜] H₁) hB hinj

end TopologicalConstrained

section HilbertMoorePenrose

variable {𝕜 H₁ H₂ K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- For a closed-range Hilbert-space operator `A : H₁ →L[𝕜] H₂` and compatible bounded operators
`A.comp X_til = B_til`, postcomposing `constrainedPinv (A.moorePenrose hA) X_til B_til B_bul` with
`A` equals the orthogonal range projection `A.range.starProjection`. -/
theorem comp_constrainedPinv_moorePenrose
    [TopologicalSpace K] [AddCommMonoid K] [Module 𝕜 K]
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) [A.range.HasOrthogonalProjection]
    {X_til : K →L[𝕜] H₁} {B_til : K →L[𝕜] H₂} (B_bul : H₂ →L[𝕜] K)
    (hAX : A.comp X_til = B_til) :
    A.comp (constrainedPinv (A.moorePenrose hA) X_til B_til B_bul) = A.range.starProjection := by
  have h1 : LinearMap.IsInnerInverse (A : H₁ →ₗ[𝕜] H₂) (A.moorePenrose hA : H₂ →ₗ[𝕜] H₁) :=
    (A.isMoorePenroseInverse_moorePenrose hA).comp_comp_self
  rw [comp_constrainedPinv B_bul h1 hAX, A.comp_moorePenrose_eq_starProjection_range hA]

/-- Every output `constrainedPinv (A.moorePenrose hA) X_til B_til B_bul y` of the Moore–Penrose
constrained update under `A.comp X_til = B_til` is a least-squares minimizer of `z ↦ ‖A z - y‖`. -/
theorem constrainedPinv_moorePenrose_isLeastSquares
    [TopologicalSpace K] [AddCommMonoid K] [Module 𝕜 K]
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    {X_til : K →L[𝕜] H₁} {B_til : K →L[𝕜] H₂} (B_bul : H₂ →L[𝕜] K)
    (hAX : A.comp X_til = B_til) (y : H₂) (z : H₁) :
    ‖A (constrainedPinv (A.moorePenrose hA) X_til B_til B_bul y) - y‖ ≤ ‖A z - y‖ := by
  have hRng : CompleteSpace A.range := hA.completeSpace_coe
  have hproj : A (constrainedPinv (A.moorePenrose hA) X_til B_til B_bul y) =
      A.range.starProjection y :=
    DFunLike.congr_fun (comp_constrainedPinv_moorePenrose A hA B_bul hAX) y
  exact (A.norm_sub_le_iff_apply_eq_starProjection _ y).mpr hproj z

/-- **Hilbert-space Moore–Penrose constrained pseudoinverse.** Given closed-range operators
`A : H₁ →L[𝕜] H₂` and `B_til : K →L[𝕜] H₂` between complete Hilbert spaces with
`A.comp X_til = B_til` and `Function.Injective B_til`, setting
`C = constrainedPinv (A.moorePenrose hA) X_til B_til (B_til.moorePenrose hB)` satisfies Penrose
`{1}`, projects onto `A.range` via `A.comp C = A.range.starProjection`, and interpolates
`C.comp B_til = X_til`. -/
theorem constrainedPinv_moorePenrose
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) [A.range.HasOrthogonalProjection]
    {X_til : K →L[𝕜] H₁} {B_til : K →L[𝕜] H₂} (hB : IsClosed (B_til.range : Set H₂))
    (hAX : A.comp X_til = B_til) (hinj : Function.Injective B_til) :
    let C := constrainedPinv (A.moorePenrose hA) X_til B_til (B_til.moorePenrose hB)
    LinearMap.IsInnerInverse (A : H₁ →ₗ[𝕜] H₂) (C : H₂ →ₗ[𝕜] H₁) ∧
      A.comp C = A.range.starProjection ∧ C.comp B_til = X_til := by
  intro C
  have h1A : LinearMap.IsInnerInverse (A : H₁ →ₗ[𝕜] H₂) (A.moorePenrose hA : H₂ →ₗ[𝕜] H₁) :=
    (A.isMoorePenroseInverse_moorePenrose hA).comp_comp_self
  have h1B : LinearMap.IsInnerInverse (B_til : K →ₗ[𝕜] H₂)
      (B_til.moorePenrose hB : H₂ →ₗ[𝕜] K) :=
    (B_til.isMoorePenroseInverse_moorePenrose hB).comp_comp_self
  exact ⟨isInnerInverse_constrainedPinv (B_til.moorePenrose hB) h1A hAX,
    comp_constrainedPinv_moorePenrose A hA (B_til.moorePenrose hB) hAX,
    constrainedPinv_comp_eq (A.moorePenrose hA) X_til h1B hinj⟩

end HilbertMoorePenrose

end PaperLib.ContinuousLinearMap

/-! ### Concrete `Fin` separation and rank-enhancement witnesses -/

namespace PaperLib.Matrix

open _root_.Matrix

section Witnesses

private lemma finTwoThree_mul_A_dag :
    Matrix.of ![![(1 : ℝ), 0, 0], ![0, 0, 0]] * Matrix.of ![![(1 : ℝ), 1], ![0, 0], ![0, 0]] =
      Matrix.of ![![(1 : ℝ), 1], ![0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma finTwoThree_mul_X_til :
    Matrix.of ![![(1 : ℝ), 0, 0], ![0, 0, 0]] * Matrix.of ![![(1 : ℝ)], ![1], ![0]] =
      Matrix.of ![![(1 : ℝ)], ![0]] := by
  ext i j; fin_cases i <;> (fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_three])

private lemma finTwoThree_not_outer (C : Matrix (Fin 3) (Fin 2) ℝ)
    (h11 : (C * Matrix.of ![![(1 : ℝ), 0, 0], ![0, 0, 0]] * C) 1 1 ≠ C 1 1) :
    ¬ IsOuterInverse (Matrix.of ![![(1 : ℝ), 0, 0], ![0, 0, 0]]) C := fun h ↦
  h11 (congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 1 1) h.mul_mul_eq_right)

private lemma finTwoThree_not_minNorm (C : Matrix (Fin 3) (Fin 2) ℝ)
    (h10 : (C * Matrix.of ![![(1 : ℝ), 0, 0], ![0, 0, 0]]) 1 0 ≠
      star ((C * Matrix.of ![![(1 : ℝ), 0, 0], ![0, 0, 0]]) 0 1)) :
    ¬ IsMinNormInverse (Matrix.of ![![(1 : ℝ), 0, 0], ![0, 0, 0]]) C := fun h ↦
  h10 (h.isHermitian_mul_right.apply 1 0).symm

/-- Concrete `2 × 3` real witness where `C = constrainedPinv A_dag X_til B_til B_bul` satisfies
Penrose `{1}` and exact constraint interpolation `C * B_til = X_til` while failing Penrose
`{2}`, `{3}`, and `{4}` (so `C ≠ A.pinv`). -/
private theorem constrainedPinv_fin_two_three_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 0, 0]]
    let A_dag : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0], ![0, 0]]
    let X_til : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![1], ![0]]
    let B_til : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let B_bul : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let C := constrainedPinv A_dag X_til B_til B_bul
    A.IsInnerInverse A_dag ∧ A * X_til = B_til ∧ B_bul * B_til = 1 ∧
      A.IsInnerInverse C ∧ C * B_til = X_til ∧
      ¬ A.IsOuterInverse C ∧ ¬ A.IsLeastSquaresInverse C ∧
      ¬ A.IsMinNormInverse C ∧ C ≠ A.pinv := by
  intro A A_dag X_til B_til B_bul C
  have hInnerDag : A.IsInnerInverse A_dag := by
    rw [isInnerInverse_iff, finTwoThree_mul_A_dag]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hAX : A * X_til = B_til := finTwoThree_mul_X_til
  have hBB : B_bul * B_til = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [B_bul, B_til, Matrix.mul_apply, Fin.sum_univ_two]
  have hC_eq : C = Matrix.of ![![(1 : ℝ), 1], ![1, 0], ![0, 0]] := by
    ext i j; dsimp only [C]
    rw [constrainedPinv_def, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [A_dag, X_til, B_til, B_bul, Fin.sum_univ_two]
  have hNotOuter : ¬ A.IsOuterInverse C :=
    finTwoThree_not_outer C (by simp [hC_eq, Matrix.mul_apply, Fin.sum_univ_three])
  have hNotLS : ¬ A.IsLeastSquaresInverse C := fun h3 ↦ by
    have h01 := h3.isHermitian_mul_left.apply 0 1
    simp [hC_eq, A, Matrix.mul_apply, Fin.sum_univ_three] at h01
  have hNotMN : ¬ A.IsMinNormInverse C :=
    finTwoThree_not_minNorm C (by simp [hC_eq, Matrix.mul_apply, Fin.sum_univ_two])
  have hNePinv : C ≠ A.pinv := fun heq ↦ hNotLS (heq ▸ isLeastSquaresInverse_pinv A)
  exact ⟨hInnerDag, hAX, hBB, isInnerInverse_constrainedPinv B_bul hInnerDag hAX,
    constrainedPinv_mul_eq_of_mul_eq_one A_dag X_til hBB, hNotOuter, hNotLS, hNotMN, hNePinv⟩

/-- Companion `2 × 3` real witness starting from the true Moore–Penrose pseudoinverse `A.pinv`:
`constrainedPinv A.pinv X_til B_til B_bul` preserves Penrose `{1,3}` and exact interpolation while
failing `{2}` and `{4}` (so `C ≠ A.pinv`). -/
private theorem constrainedPinv_pinv_fin_two_three_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 0, 0]]
    let X_til : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![1], ![0]]
    let B_til : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let B_bul : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let C := constrainedPinv A.pinv X_til B_til B_bul
    A * X_til = B_til ∧ B_bul * B_til = 1 ∧
      A.IsLeastSquaresInverse C ∧ C * B_til = X_til ∧
      ¬ A.IsOuterInverse C ∧ ¬ A.IsMinNormInverse C ∧ C ≠ A.pinv := by
  intro A X_til B_til B_bul C
  have hAX : A * X_til = B_til := finTwoThree_mul_X_til
  have hBB : B_bul * B_til = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [B_bul, B_til, Matrix.mul_apply, Fin.sum_univ_two]
  have hPinv : A.pinv = Matrix.of ![![(1 : ℝ), 0], ![0, 0], ![0, 0]] := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
    · refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
    · refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hC_eq : C = Matrix.of ![![(1 : ℝ), 0], ![1, 1], ![0, 0]] := by
    ext i j; dsimp only [C]
    rw [constrainedPinv_def, hPinv, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [X_til, B_til, B_bul, Fin.sum_univ_two]
  have hNotOuter : ¬ A.IsOuterInverse C :=
    finTwoThree_not_outer C (by simp [hC_eq, Matrix.mul_apply, Fin.sum_univ_three])
  have hNotMN : ¬ A.IsMinNormInverse C :=
    finTwoThree_not_minNorm C (by simp [hC_eq, Matrix.mul_apply, Fin.sum_univ_two])
  have hNePinv : C ≠ A.pinv := fun heq ↦ hNotMN (heq ▸ isMinNormInverse_pinv A)
  exact ⟨hAX, hBB, isLeastSquaresInverse_constrainedPinv B_bul (isLeastSquaresInverse_pinv A) hAX,
    constrainedPinv_mul_eq_of_mul_eq_one A.pinv X_til hBB, hNotOuter, hNotMN, hNePinv⟩

/-- Concrete `2 × 2` witness with `k = Fin 1 < 2 = A.rank` where `X_til * B_bul` satisfies
Penrose `{2}` (`A.IsOuterInverse`) while failing Penrose `{1}` (`¬ A.IsInnerInverse`). -/
theorem isOuterInverse_mul_not_isInnerInverse_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X_til : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let B_til : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let B_bul : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    A * X_til = B_til ∧ B_til.IsInnerInverse B_bul ∧ Function.Injective B_til.mulVec ∧
      Fintype.card (Fin 1) < A.rank ∧
      A.IsOuterInverse (X_til * B_bul) ∧ ¬ A.IsInnerInverse (X_til * B_bul) := by
  intro A X_til B_til B_bul
  have hAX : A * X_til = B_til := Matrix.one_mul X_til
  have hB : B_til.IsInnerInverse B_bul := by
    rw [isInnerInverse_iff]
    ext i j; fin_cases i <;> (fin_cases j; simp [B_til, B_bul, Matrix.mul_apply, Fin.sum_univ_two])
  have hinj : Function.Injective B_til.mulVec := fun v w hvw ↦ by
    ext j; fin_cases j
    simpa [B_til, mulVec, dotProduct] using congrArg (fun u : Fin 2 → ℝ ↦ u 0) hvw
  have hcard : Fintype.card (Fin 1) < A.rank := by
    rw [Fintype.card_fin]; change 1 < (1 : Matrix (Fin 2) (Fin 2) ℝ).rank
    rw [Matrix.rank_one, Fintype.card_fin]; norm_num
  exact ⟨hAX, hB, hinj, hcard, isOuterInverse_mul_of_isInnerInverse hAX hB hinj,
    not_isInnerInverse_mul_of_card_lt_rank A X_til B_bul hcard⟩

/-- Concrete `2 × 2` rank-enhancement witness: `G` is a rank-`1` truncated inverse satisfying
`G * B_til = 0`, `B_bul * B_til = 1`, and disjoint range from `X_til`, and
`(constrainedPinv G X_til B_til B_bul).rank = 2 > 1 = G.rank`. -/
theorem constrainedPinv_rank_enhancement_fin_two :
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let X_til : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let B_til : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let B_bul : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    G * B_til = 0 ∧ B_bul * B_til = 1 ∧
      Disjoint (LinearMap.range G.mulVecLin) (LinearMap.range X_til.mulVecLin) ∧
      G.rank = 1 ∧ (constrainedPinv G X_til B_til B_bul).rank = 2 ∧
      G.rank < (constrainedPinv G X_til B_til B_bul).rank := by
  intro G X_til B_til B_bul
  have hGB : G * B_til = 0 := by
    ext i j; fin_cases i <;> (fin_cases j; simp [G, B_til, Matrix.mul_apply, Fin.sum_univ_two])
  have hBB : B_bul * B_til = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [B_bul, B_til, Matrix.mul_apply, Fin.sum_univ_two]
  have hdisj : Disjoint (LinearMap.range G.mulVecLin) (LinearMap.range X_til.mulVecLin) := by
    rw [Submodule.disjoint_def]
    rintro v ⟨u, rfl⟩ ⟨w, hw⟩
    have h0 : (G *ᵥ u) 0 = 0 := by
      simpa [X_til, mulVec, dotProduct] using (congrArg (fun vec : Fin 2 → ℝ ↦ vec 0) hw).symm
    have h1 : (G *ᵥ u) 1 = 0 := by simp [G, mulVec, dotProduct, Fin.sum_univ_two]
    ext i; fin_cases i <;> assumption
  have hGdiag : G = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  have hGrank : G.rank = 1 := by
    rw [hGdiag, Matrix.rank_diagonal]
    have hcard : Fintype.card { i : Fin 2 // (if i = 0 then (1 : ℝ) else 0) ≠ 0 } =
        Fintype.card { i : Fin 2 // i = 0 } :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by fin_cases i <;> simp)
    rw [hcard]; simp
  have hC_one : constrainedPinv G X_til B_til B_bul = 1 := by
    ext i j; rw [constrainedPinv_def, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [G, X_til, B_til, B_bul, Fin.sum_univ_two]
  have hCrank : (constrainedPinv G X_til B_til B_bul).rank = 2 := by
    rw [hC_one, Matrix.rank_one, Fintype.card_fin]
  exact ⟨hGB, hBB, hdisj, hGrank, hCrank, by rw [hGrank, hCrank]; norm_num⟩

end Witnesses

end PaperLib.Matrix
