module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# Coordinate Glue for Finite-Dimensional Real Euclidean Spaces

Provides a unified, universe-polymorphic API bridging `EuclideanSpace ℝ ι`, raw coordinate
functions `ι → ℝ`, real dot products, `Matrix.toEuclideanLin`, and Fréchet or one-dimensional
derivatives under standard Lean axioms:

1. **Coordinate norm-squared, distance, and low-dimensional expansions**: explicit coordinate-sum
   formulas for `‖x‖ ^ 2`, `‖x‖`, `dist x y ^ 2`, `‖x - y‖ ^ 2`, and `‖WithLp.toLp 2 x‖ ^ 2`,
   together with concrete `Fin 2` and `Fin 3` expansions for squared norms and inner products.
2. **Coordinate norm equivalence (`ℓ_∞ ≤ ℓ₂ ≤ √n ℓ_∞` and `ℓ₂ ≤ ℓ₁ ≤ √n ℓ₂`)**: sharp comparison
   inequalities between the Euclidean norm, individual coordinate magnitudes, the `Pi` supremum
   norm `‖WithLp.ofLp x‖`, explicit finite suprema `Finset.univ.sup'`, uniform coordinate bounds,
   and the `ℓ₁` coordinate sum `∑ i, |x i|`.
3. **Inner products, dot products, and `Matrix.toEuclideanLin` glue**: identification of the real
   Euclidean inner product with coordinate sums and `dotProduct`, positivity and nondegeneracy of
   `x ⬝ᵥ x`, coordinate and `mulVec` evaluation of `Matrix.toEuclideanLin`, multiplicativity,
   transpose and symmetric adjoint identities, quadratic-form conversion, and the Frobenius
   operator-norm bound.
4. **Coordinate projections and Fréchet / 1D differentiability glue**: `HasFDerivAt`, `fderiv`,
   and `DifferentiableAt` for coordinate projections, together with coordinatewise
   characterizations of `HasFDerivAt`, `DifferentiableAt`, and `HasDerivAt` into
   `EuclideanSpace ℝ ι`.
5. **Non-degenerate concrete witnesses**: explicit evaluations on `Fin 2`, `Fin 3`, and a
   non-diagonal symmetric `2 × 2` matrix constructed via `Matrix.of`.

## Main declarations

* `EuclideanGlue.norm_sq_eq_sum_coord_sq`, `EuclideanGlue.norm_eq_sqrt_sum_coord_sq`,
  `EuclideanGlue.dist_sq_eq_sum_coord_sub_sq`, `EuclideanGlue.norm_sub_sq_eq_sum_coord_sub_sq`,
  `EuclideanGlue.norm_sq_fin2`, `EuclideanGlue.norm_sq_fin3`, `EuclideanGlue.inner_fin2`,
  `EuclideanGlue.inner_fin3`, `EuclideanGlue.norm_toLp_sq`.
* `EuclideanGlue.abs_coord_le_norm`, `EuclideanGlue.coord_sq_le_norm_sq`,
  `EuclideanGlue.norm_ofLp_le_norm`, `EuclideanGlue.norm_le_sqrt_card_mul_norm_ofLp`,
  `EuclideanGlue.sup_coord_le_norm`, `EuclideanGlue.norm_le_sqrt_card_mul_sup_coord`,
  `EuclideanGlue.norm_le_sqrt_card_mul_of_forall_abs_le`, `EuclideanGlue.norm_le_sum_abs_coord`,
  `EuclideanGlue.sum_abs_coord_le_sqrt_card_mul_norm`.
* `EuclideanGlue.inner_eq_sum_coord_mul`, `EuclideanGlue.inner_eq_dotProduct_ofLp`,
  `EuclideanGlue.dotProduct_self_eq_norm_sq`, `EuclideanGlue.dotProduct_self_nonneg`,
  `EuclideanGlue.dotProduct_self_eq_zero_iff`, `EuclideanGlue.dotProduct_self_pos_iff`,
  `EuclideanGlue.toEuclideanLin_apply_coord`, `EuclideanGlue.toEuclideanLin_apply_ofLp`,
  `EuclideanGlue.toEuclideanLin_mul_apply`, `EuclideanGlue.inner_toEuclideanLin_transpose`,
  `EuclideanGlue.inner_toEuclideanLin_symm`, `EuclideanGlue.inner_toEuclideanLin_eq_dotProduct`,
  `EuclideanGlue.norm_toEuclideanLin_le_frobenius`.
* `EuclideanGlue.hasFDerivAt_coordProj`, `EuclideanGlue.fderiv_coordProj`,
  `EuclideanGlue.differentiableAt_coordProj`,
  `EuclideanGlue.hasFDerivAt_euclidean_iff_forall_coord`,
  `EuclideanGlue.differentiableAt_euclidean_iff_forall_coord`,
  `EuclideanGlue.hasDerivAt_euclidean_iff_forall_coord`.
* `EuclideanGlue.norm_fin2_three_four`, `EuclideanGlue.norm_fin3_one_neg_two_two`,
  `EuclideanGlue.witness_symm_twoByTwo_inner`, `EuclideanGlue.witness_dotProduct_self_pos_fin2`.
-/

public section

open scoped InnerProductSpace Matrix

namespace EuclideanGlue

/-! ### Coordinate norm-squared, distance, and low-dimensional expansions -/

section NormAndDistance

/-- The squared Euclidean norm of `x : EuclideanSpace ℝ ι` equals the sum of the squares of its
coordinates. -/
@[scoped simp]
theorem norm_sq_eq_sum_coord_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i, (x i) ^ 2 :=
  EuclideanSpace.real_norm_sq_eq x

/-- The Euclidean norm of `x : EuclideanSpace ℝ ι` equals the square root of the sum of the
squares of its coordinates. -/
theorem norm_eq_sqrt_sum_coord_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ = √(∑ i, (x i) ^ 2) := by
  rw [← norm_sq_eq_sum_coord_sq x, Real.sqrt_sq (norm_nonneg x)]

/-- The squared Euclidean distance between `x` and `y` in `EuclideanSpace ℝ ι` equals the sum of
the squared coordinate differences. -/
theorem dist_sq_eq_sum_coord_sub_sq {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    dist x y ^ 2 = ∑ i, (x i - y i) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq_sum_coord_sq]
  rfl

/-- The squared Euclidean norm of a difference `x - y` equals the sum of the squared coordinate
differences. -/
theorem norm_sub_sq_eq_sum_coord_sub_sq {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ‖x - y‖ ^ 2 = ∑ i, (x i - y i) ^ 2 := by
  rw [norm_sq_eq_sum_coord_sq]
  rfl

/-- Explicit squared-norm expansion for a vector in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [norm_sq_eq_sum_coord_sq, Fin.sum_univ_two]

/-- Explicit squared-norm expansion for a vector in `EuclideanSpace ℝ (Fin 3)`. -/
theorem norm_sq_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [norm_sq_eq_sum_coord_sq, Fin.sum_univ_three]

/-- Explicit inner-product expansion for two vectors in `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- Explicit inner-product expansion for two vectors in `EuclideanSpace ℝ (Fin 3)`. -/
theorem inner_fin3 (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [mul_comm]

/-- The squared Euclidean norm of `WithLp.toLp 2 x` for a coordinate function `x : ι → ℝ` equals
the sum of squares of the coordinates of `x`. -/
theorem norm_toLp_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ ^ 2 = ∑ i, (x i) ^ 2 := by
  rw [norm_sq_eq_sum_coord_sq]

end NormAndDistance

/-! ### Coordinate norm equivalence (`ℓ_∞ ≤ ℓ₂ ≤ √n ℓ_∞` and `ℓ₂ ≤ ℓ₁ ≤ √n ℓ₂`) -/

section NormEquivalence

/-- The square of each coordinate of `x : EuclideanSpace ℝ ι` is bounded above by `‖x‖ ^ 2`. -/
theorem coord_sq_le_norm_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (i : ι) :
    (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [norm_sq_eq_sum_coord_sq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)

/-- The absolute value of each coordinate of `x : EuclideanSpace ℝ ι` is bounded above by
`‖x‖`. -/
theorem abs_coord_le_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (i : ι) :
    |x i| ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg (x i)) (norm_nonneg x), sq_abs]
  exact coord_sq_le_norm_sq x i

/-- The `ℓ_∞` (`Pi`) norm of `WithLp.ofLp x` is bounded above by the Euclidean norm `‖x‖`. -/
theorem norm_ofLp_le_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖WithLp.ofLp x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  simpa only [Real.norm_eq_abs] using abs_coord_le_norm x i

/-- If every coordinate of `x : EuclideanSpace ℝ ι` has absolute value at most `M ≥ 0`, then
`‖x‖ ≤ √(Fintype.card ι) * M`. -/
theorem norm_le_sqrt_card_mul_of_forall_abs_le {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} {M : ℝ} (hM : 0 ≤ M) (hx : ∀ i, |x i| ≤ M) :
    ‖x‖ ≤ √(Fintype.card ι : ℝ) * M := by
  have h_rhs_nonneg : 0 ≤ √(Fintype.card ι : ℝ) * M :=
    mul_nonneg (Real.sqrt_nonneg _) hM
  rw [← sq_le_sq₀ (norm_nonneg x) h_rhs_nonneg, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg (Fintype.card ι)), norm_sq_eq_sum_coord_sq]
  calc
    ∑ i : ι, (x i) ^ 2 ≤ ∑ _i : ι, M ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← sq_abs (x i)]
      exact sq_le_sq₀ (abs_nonneg (x i)) hM |>.mpr (hx i)
    _ = (Fintype.card ι : ℝ) * M ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- The Euclidean norm `‖x‖` is bounded above by `√(Fintype.card ι)` times the `ℓ_∞` (`Pi`) norm
`‖WithLp.ofLp x‖`. -/
theorem norm_le_sqrt_card_mul_norm_ofLp {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ √(Fintype.card ι : ℝ) * ‖WithLp.ofLp x‖ := by
  refine norm_le_sqrt_card_mul_of_forall_abs_le (norm_nonneg (WithLp.ofLp x)) fun i ↦ ?_
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp x) i

/-- On a nonempty finite index type, the maximum coordinate magnitude of `x` is bounded above by
the Euclidean norm `‖x‖`. -/
theorem sup_coord_le_norm {ι : Type*} [Fintype ι] [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) ≤ ‖x‖ :=
  Finset.sup'_le _ _ fun i _ ↦ abs_coord_le_norm x i

/-- On a nonempty finite index type, the Euclidean norm `‖x‖` is bounded above by
`√(Fintype.card ι)` times the maximum coordinate magnitude of `x`. -/
theorem norm_le_sqrt_card_mul_sup_coord {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ √(Fintype.card ι : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hM : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) :=
    le_trans (abs_nonneg (x i₀)) (Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ i₀))
  exact norm_le_sqrt_card_mul_of_forall_abs_le hM fun i ↦
    Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)

/-- The Euclidean norm `‖x‖` is bounded above by the `ℓ₁` coordinate sum `∑ i, |x i|`. -/
theorem norm_le_sum_abs_coord {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ ∑ i, |x i| := by
  have h_sum_nonneg : 0 ≤ ∑ i : ι, |x i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)
  rw [← sq_le_sq₀ (norm_nonneg x) h_sum_nonneg, norm_sq_eq_sum_coord_sq]
  calc
    ∑ i : ι, (x i) ^ 2 = ∑ i : ι, |x i| ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ (sq_abs (x i)).symm
    _ ≤ (∑ i : ι, |x i|) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (x i)

/-- The `ℓ₁` coordinate sum `∑ i, |x i|` is bounded above by `√(Fintype.card ι) * ‖x‖`. -/
theorem sum_abs_coord_le_sqrt_card_mul_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ∑ i, |x i| ≤ √(Fintype.card ι : ℝ) * ‖x‖ := by
  have h_lhs_nonneg : 0 ≤ ∑ i : ι, |x i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)
  have h_rhs_nonneg : 0 ≤ √(Fintype.card ι : ℝ) * ‖x‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
  rw [← sq_le_sq₀ h_lhs_nonneg h_rhs_nonneg, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg (Fintype.card ι)), norm_sq_eq_sum_coord_sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ ↦ (1 : ℝ))
    (fun i ↦ |x i|)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] using hcs

end NormEquivalence

/-! ### Inner products, dot products, and `Matrix.toEuclideanLin` glue -/

section DotProductAndMatrix

/-- The real Euclidean inner product `⟪x, y⟫_ℝ` equals the sum of coordinate products
`∑ i, x i * y i`. -/
@[scoped simp]
theorem inner_eq_sum_coord_mul {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- The real Euclidean inner product `⟪x, y⟫_ℝ` equals the matrix dot product
`WithLp.ofLp x ⬝ᵥ WithLp.ofLp y`. -/
theorem inner_eq_dotProduct_ofLp {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  rw [inner_eq_sum_coord_mul, dotProduct]

/-- The self dot product of `WithLp.ofLp x` equals the squared Euclidean norm `‖x‖ ^ 2`. -/
theorem dotProduct_self_eq_norm_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    WithLp.ofLp x ⬝ᵥ WithLp.ofLp x = ‖x‖ ^ 2 := by
  rw [← inner_eq_dotProduct_ofLp, real_inner_self_eq_norm_sq]

/-- The self dot product `x ⬝ᵥ x` of any real coordinate vector `x : ι → ℝ` is nonnegative. -/
theorem dotProduct_self_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ x := by
  rw [dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

/-- The self dot product `x ⬝ᵥ x` of a real coordinate vector vanishes if and only if `x = 0`. -/
theorem dotProduct_self_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    x ⬝ᵥ x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have h_zero : ∀ i ∈ (Finset.univ : Finset ι), x i * x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (x i)).mp hx
    funext i
    exact mul_self_eq_zero.mp (h_zero i (Finset.mem_univ i))
  · rintro rfl
    simp [dotProduct]

/-- The self dot product `x ⬝ᵥ x` of a real coordinate vector is strictly positive if and only if
`x ≠ 0`. -/
@[scoped simp]
theorem dotProduct_self_pos_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 < x ⬝ᵥ x ↔ x ≠ 0 := by
  constructor
  · intro hpos hx
    rw [hx] at hpos
    simp [dotProduct] at hpos
  · intro hne
    refine lt_of_le_of_ne (dotProduct_self_nonneg x) ?_
    exact Ne.symm ((not_iff_not.mpr (dotProduct_self_eq_zero_iff x)).mpr hne)

/-- Coordinate evaluation of `Matrix.toEuclideanLin A x`: the `i`-th coordinate equals
`∑ j, A i j * x j`. -/
theorem toEuclideanLin_apply_coord {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    Matrix.toEuclideanLin A x i = ∑ j, A i j * x j := by
  rfl

/-- Applying `WithLp.ofLp` to `Matrix.toEuclideanLin A x` recovers the matrix-vector product
`A.mulVec (WithLp.ofLp x)`. -/
theorem toEuclideanLin_apply_ofLp {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    WithLp.ofLp (Matrix.toEuclideanLin A x) = A.mulVec (WithLp.ofLp x) := by
  rfl

/-- Matrix multiplication corresponds to composition of `Matrix.toEuclideanLin` maps on
`EuclideanSpace`. -/
theorem toEuclideanLin_mul_apply {m n l : Type*} [Fintype n] [DecidableEq n]
    [Fintype l] [DecidableEq l] (A : Matrix m n ℝ) (B : Matrix n l ℝ)
    (x : EuclideanSpace ℝ l) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  simp [Matrix.toEuclideanLin]

/-- Real transpose adjointness for `Matrix.toEuclideanLin`:
`⟪x, Matrix.toEuclideanLin A y⟫_ℝ = ⟪Matrix.toEuclideanLin Aᵀ x, y⟫_ℝ`. -/
theorem inner_toEuclideanLin_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ m)
    (y : EuclideanSpace ℝ n) :
    ⟪x, Matrix.toEuclideanLin A y⟫_ℝ = ⟪Matrix.toEuclideanLin Aᵀ x, y⟫_ℝ := by
  simp only [inner_eq_sum_coord_mul, toEuclideanLin_apply_coord, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Symmetry of a real square matrix `A` yields self-adjointness of `Matrix.toEuclideanLin A`
with respect to the real Euclidean inner product. -/
theorem inner_toEuclideanLin_symm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (x y : EuclideanSpace ℝ n) :
    ⟪x, Matrix.toEuclideanLin A y⟫_ℝ = ⟪Matrix.toEuclideanLin A x, y⟫_ℝ := by
  rw [inner_toEuclideanLin_transpose, hA.eq]

/-- Expresses the bilinear form `⟪x, Matrix.toEuclideanLin A y⟫_ℝ` directly as the matrix dot
product `WithLp.ofLp x ⬝ᵥ A.mulVec (WithLp.ofLp y)`. -/
theorem inner_toEuclideanLin_eq_dotProduct {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    ⟪x, Matrix.toEuclideanLin A y⟫_ℝ = WithLp.ofLp x ⬝ᵥ A.mulVec (WithLp.ofLp y) := by
  rw [inner_eq_dotProduct_ofLp, toEuclideanLin_apply_ofLp]

/-- The Frobenius norm bound for `Matrix.toEuclideanLin`:
`‖Matrix.toEuclideanLin A x‖ ≤ √(∑ i, ∑ j, (A i j) ^ 2) * ‖x‖`. -/
theorem norm_toEuclideanLin_le_frobenius {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin A x‖ ≤ √(∑ i, ∑ j, (A i j) ^ 2) * ‖x‖ := by
  have h_frob_nonneg : 0 ≤ ∑ i : m, ∑ j : n, (A i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)
  have h_rhs_nonneg : 0 ≤ √(∑ i : m, ∑ j : n, (A i j) ^ 2) * ‖x‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
  rw [← sq_le_sq₀ (norm_nonneg _) h_rhs_nonneg, mul_pow, Real.sq_sqrt h_frob_nonneg,
    norm_sq_eq_sum_coord_sq, norm_sq_eq_sum_coord_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [toEuclideanLin_apply_coord]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)

end DotProductAndMatrix

/-! ### Coordinate projections and Fréchet / 1D differentiability glue -/

section Differentiability

/-- The `i`-th coordinate projection on `EuclideanSpace ℝ ι` has Fréchet derivative
`EuclideanSpace.proj (𝕜 := ℝ) i` at every point `x`. -/
theorem hasFDerivAt_coordProj {ι : Type*} (i : ι) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun v : EuclideanSpace ℝ ι ↦ v i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

/-- The Fréchet derivative of the `i`-th coordinate projection on `EuclideanSpace ℝ ι` is
`EuclideanSpace.proj (𝕜 := ℝ) i`. -/
@[scoped simp]
theorem fderiv_coordProj {ι : Type*} [Finite ι] (i : ι) (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun v : EuclideanSpace ℝ ι ↦ v i) x = EuclideanSpace.proj (𝕜 := ℝ) i :=
  have := Fintype.ofFinite ι
  (hasFDerivAt_coordProj i x).fderiv

/-- The `i`-th coordinate projection on `EuclideanSpace ℝ ι` is Fréchet differentiable at every
point `x`. -/
@[scoped simp]
theorem differentiableAt_coordProj {ι : Type*} (i : ι) (x : EuclideanSpace ℝ ι) :
    DifferentiableAt ℝ (fun v : EuclideanSpace ℝ ι ↦ v i) x :=
  (hasFDerivAt_coordProj i x).differentiableAt

/-- A map `f : E → EuclideanSpace ℝ ι` has Fréchet derivative `f'` at `x` if and only if each
coordinate function `y ↦ f y i` has Fréchet derivative `(EuclideanSpace.proj i).comp f'` at `x`. -/
theorem hasFDerivAt_euclidean_iff_forall_coord {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {f : E → EuclideanSpace ℝ ι} {f' : E →L[ℝ] EuclideanSpace ℝ ι} {x : E} :
    HasFDerivAt f f' x ↔
      ∀ i : ι, HasFDerivAt (fun y ↦ f y i) ((EuclideanSpace.proj i).comp f') x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  simp only [hasFDerivWithinAt_univ]

/-- A map `f : E → EuclideanSpace ℝ ι` is Fréchet differentiable at `x` if and only if each
coordinate function `y ↦ f y i` is Fréchet differentiable at `x`. -/
theorem differentiableAt_euclidean_iff_forall_coord {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {f : E → EuclideanSpace ℝ ι} {x : E} :
    DifferentiableAt ℝ f x ↔ ∀ i : ι, DifferentiableAt ℝ (fun y ↦ f y i) x :=
  differentiableAt_piLp 2

/-- A curve `f : ℝ → EuclideanSpace ℝ ι` has derivative `v` at `t` if and only if each coordinate
curve `s ↦ f s i` has derivative `v i` at `t`. -/
theorem hasDerivAt_euclidean_iff_forall_coord {ι : Type*} [Finite ι]
    [ContinuousSMul ℝ (EuclideanSpace ℝ ι)]
    {f : ℝ → EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι} {t : ℝ} :
    HasDerivAt f v t ↔ ∀ i : ι, HasDerivAt (fun s ↦ f s i) (v i) t := by
  simp only [hasDerivAt_iff_hasFDerivAt]
  rw [hasFDerivAt_euclidean_iff_forall_coord]
  refine forall_congr' fun i ↦ ?_
  have hcomp :
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp
          (ContinuousLinearMap.toSpanSingleton ℝ v) =
        ContinuousLinearMap.toSpanSingleton ℝ (v i) := by
    ext
    simp
  rw [hcomp]

end Differentiability

/-! ### Non-degenerate concrete witnesses -/

section ConcreteWitnesses

/-- Concrete two-dimensional norm evaluation: the Euclidean norm of `(3, 4)` in
`EuclideanSpace ℝ (Fin 2)` equals `5`. -/
theorem norm_fin2_three_four :
    ‖(WithLp.toLp 2 ![(3 : ℝ), 4] : EuclideanSpace ℝ (Fin 2))‖ = 5 := by
  have hsq : ‖(WithLp.toLp 2 ![(3 : ℝ), 4] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 5 ^ 2 := by
    rw [norm_sq_fin2]
    norm_num
  have hnonneg : 0 ≤ ‖(WithLp.toLp 2 ![(3 : ℝ), 4] : EuclideanSpace ℝ (Fin 2))‖ := norm_nonneg _
  nlinarith

/-- Concrete three-dimensional norm evaluation: the Euclidean norm of `(1, -2, 2)` in
`EuclideanSpace ℝ (Fin 3)` equals `3`. -/
theorem norm_fin3_one_neg_two_two :
    ‖(WithLp.toLp 2 ![(1 : ℝ), -2, 2] : EuclideanSpace ℝ (Fin 3))‖ = 3 := by
  have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), -2, 2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 3 ^ 2 := by
    rw [norm_sq_fin3]
    norm_num
  have hnonneg : 0 ≤ ‖(WithLp.toLp 2 ![(1 : ℝ), -2, 2] : EuclideanSpace ℝ (Fin 3))‖ := norm_nonneg _
  nlinarith

/-- Concrete non-diagonal symmetric `2 × 2` matrix witness verifying `inner_toEuclideanLin_symm`
and evaluating the resulting bilinear form on two non-collinear vectors in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem witness_symm_twoByTwo_inner :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then (2 : ℝ) else 5) else 1
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), -1]
    A.IsSymm ∧ A 0 1 ≠ 0 ∧
      ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = ⟪Matrix.toEuclideanLin A u, v⟫_ℝ ∧
      ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = 1 := by
  intro A u v
  have hSymm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hOffDiag : A 0 1 ≠ 0 := by
    simp [A]
  have hAdj : ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = ⟪Matrix.toEuclideanLin A u, v⟫_ℝ :=
    inner_toEuclideanLin_symm hSymm u v
  have hVal : ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = 1 := by
    rw [inner_fin2, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [A, u, v]
    norm_num
  exact ⟨hSymm, hOffDiag, hAdj, hVal⟩

/-- Concrete strict positivity witness for `dotProduct_self_pos_iff`: the nonzero vector
`(3, 4) : Fin 2 → ℝ` has strictly positive self dot product equal to `25`. -/
theorem witness_dotProduct_self_pos_fin2 :
    let x : Fin 2 → ℝ := ![(3 : ℝ), 4]
    0 < x ⬝ᵥ x ∧ x ⬝ᵥ x = 25 := by
  intro x
  have hne : x ≠ 0 := by
    intro h0
    have h0' : x 0 = 0 := congrFun h0 0
    simp [x] at h0'
  refine ⟨(dotProduct_self_pos_iff x).mpr hne, ?_⟩
  rw [dotProduct, Fin.sum_univ_two]
  simp [x]
  norm_num

end ConcreteWitnesses

end EuclideanGlue
