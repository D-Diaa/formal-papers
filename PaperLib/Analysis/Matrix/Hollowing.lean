module

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.Probability.Concentration.HansonWright.Basic

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Hollowing, Slice Isolation, and Leave-One-Out Norm Bounds

Matrix hollowing (`Matrix.hollow`), single-row and single-column zeroing (`Matrix.zeroOutRow`,
`Matrix.zeroOutCol`) and isolation (`Matrix.singleRowMatrix`, `Matrix.singleColMatrix`) operators,
exact algebraic decompositions, and Euclidean spectral and row-norm bounds for leave-one-out
spectral perturbation analysis.

## Main declarations

- `Matrix.hollow`: diagonal-zeroing operator on square matrices, with unfolding API, algebraic
  identities (`hollow_eq_offDiagPart`, `hollow_eq_sub_diagPart`, `diagPart_add_hollow`,
  `trace_hollow`, `hollow_isSymm_iff`).
- `Matrix.spectralNorm_diagPart_le`, `Matrix.spectralNorm_hollow_le_card`,
  `Matrix.spectralNorm_hollow_le`, `Matrix.spectralNorm_hollow_sub_self`,
  `Matrix.spectralNorm_hollow_sub_self_le`, `Matrix.spectralNorm_diagPart_mul_transpose_eq`,
  `Matrix.spectralNorm_diagPart_mul_transpose_le`: spectral norm contraction for `diagPart`,
  the sharp `(2 - 2 / |n|)` and general `2` upper bounds for hollowing, and exact squared maximum
  row/column norm formulas for Gram diagonals.
- `Matrix.zeroOutRow`, `Matrix.zeroOutCol`, `Matrix.singleRowMatrix`, `Matrix.singleColMatrix`:
  slice zeroing and isolation operators with full unfolding, decomposition, transpose, spectral
  contraction, rank-1 spectral identity (`spectralNorm_singleRowMatrix_eq`,
  `spectralNorm_singleColMatrix_eq`), and row/column Euclidean norm bounds.
- `Matrix.zeroOutRow_mul_transpose_zeroOutRow_eq`, `Matrix.diagPart_zeroOutRow_mul_transpose`,
  `Matrix.spectralNorm_hollow_mul_transpose_sub_zeroOutRow_eq`,
  `Matrix.spectralNorm_hollow_mul_transpose_zeroOutRow_sub_le`: leave-one-out hollow Gram matrix
  identities and sharp perturbation bounds.
- `Matrix.exists_fin_three_spectralNorm_lt_spectralNorm_hollow`,
  `Matrix.exists_fin_six_spectralNorm_lt_spectralNorm_hollow`,
  `Matrix.exists_zeroOutRow_zeroOutCol_strict_contraction`: Householder sharpness witnesses and
  nontrivial leave-one-out contraction witness.
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

private theorem toEuclideanLin_coord {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

/-! ### 1. Matrix hollowing definition and algebraic API -/

section Hollow

section HollowZero

variable {n R : Type*} [Zero R] [DecidableEq n]

/-- Hollowing of a square matrix `A`: zeros the diagonal entries and preserves all off-diagonal
entries. -/
def hollow (A : Matrix n n R) : Matrix n n R :=
  Matrix.of fun i j ↦ if i = j then 0 else A i j

/-- Definitional expansion of `Matrix.hollow`. -/
theorem hollow_def (A : Matrix n n R) :
    A.hollow = Matrix.of fun i j ↦ if i = j then 0 else A i j := by rfl

/-- Entrywise evaluation of `Matrix.hollow`. -/
theorem hollow_apply (A : Matrix n n R) (i j : n) :
    A.hollow i j = if i = j then 0 else A i j := by rfl

/-- Diagonal entries of `A.hollow` vanish. -/
@[simp, grind =] theorem hollow_apply_diag (A : Matrix n n R) (i : n) :
    A.hollow i i = 0 := by simp [hollow_apply]

/-- Off-diagonal entries of `A.hollow` agree with those of `A`. -/
@[simp, grind =] theorem hollow_apply_of_ne (A : Matrix n n R) {i j : n} (hij : i ≠ j) :
    A.hollow i j = A i j := by simp [hollow_apply, hij]

/-- Hollowing the zero matrix yields the zero matrix. -/
@[simp] theorem hollow_zero : (0 : Matrix n n R).hollow = 0 := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Hollowing the identity matrix yields the zero matrix. -/
@[simp] theorem hollow_one [One R] : (1 : Matrix n n R).hollow = 0 := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Hollowing any diagonal matrix yields the zero matrix. -/
@[simp] theorem hollow_diagonal (d : n → R) : (diagonal d).hollow = 0 := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Hollowing is idempotent. -/
@[simp] theorem hollow_hollow (A : Matrix n n R) : A.hollow.hollow = A.hollow := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Hollowing commutes with transposition. -/
@[simp] theorem hollow_transpose (A : Matrix n n R) : Aᵀ.hollow = A.hollowᵀ := by
  ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]

/-- The diagonal part of a hollowed matrix is zero. -/
@[simp] theorem diagPart_hollow (A : Matrix n n R) : A.hollow.diagPart = 0 := by
  ext i j; by_cases hij : i = j <;> simp [hij, diagPart_apply_eq, diagPart_apply_ne]

/-- Hollowing the diagonal part of a matrix yields zero. -/
@[simp] theorem hollow_diagPart (A : Matrix n n R) : A.diagPart.hollow = 0 := by
  ext i j; by_cases hij : i = j <;> simp [hij, diagPart_apply_ne]

/-- Hollowing preserves matrix symmetry. -/
theorem IsSymm.hollow {A : Matrix n n R} (hA : A.IsSymm) : A.hollow.IsSymm := by
  rw [IsSymm, ← hollow_transpose, hA]

/-- `A.hollow` is symmetric iff all off-diagonal entries of `A` are symmetric. -/
theorem hollow_isSymm_iff (A : Matrix n n R) :
    A.hollow.IsSymm ↔ ∀ i j : n, i ≠ j → A j i = A i j := by
  constructor
  · intro h i j hij
    have heq := congrFun (congrFun h i) j
    simpa [transpose_apply, hij, Ne.symm hij] using heq
  · intro h
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [transpose_apply, hollow_apply_of_ne _ (Ne.symm hij), hollow_apply_of_ne _ hij,
        h i j hij]

end HollowZero

/-- Over `ℝ`, `Matrix.hollow` agrees with `Matrix.offDiagPart`. -/
theorem hollow_eq_offDiagPart {n : Type*} [DecidableEq n] (A : Matrix n n ℝ) :
    A.hollow = A.offDiagPart := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Over an additive monoid, `A.diagPart + A.hollow = A`. -/
theorem diagPart_add_hollow {n R : Type*} [AddMonoid R] [DecidableEq n] (A : Matrix n n R) :
    A.diagPart + A.hollow = A := by
  ext i j; by_cases hij : i = j <;> simp [hij, diagPart_apply_eq, diagPart_apply_ne]

/-- Over an additive monoid, `A.hollow + A.diagPart = A`. -/
theorem hollow_add_diagPart {n R : Type*} [AddMonoid R] [DecidableEq n] (A : Matrix n n R) :
    A.hollow + A.diagPart = A := by
  ext i j; by_cases hij : i = j <;> simp [hij, diagPart_apply_eq, diagPart_apply_ne]

/-- Over an additive group, `A.hollow = A - A.diagPart`. -/
theorem hollow_eq_sub_diagPart {n R : Type*} [AddGroup R] [DecidableEq n] (A : Matrix n n R) :
    A.hollow = A - A.diagPart := by
  ext i j; by_cases hij : i = j <;> simp [hij, diagPart_apply_eq, diagPart_apply_ne]

/-- Over an additive group, `A - A.hollow = A.diagPart`. -/
theorem sub_hollow_eq_diagPart {n R : Type*} [AddGroup R] [DecidableEq n] (A : Matrix n n R) :
    A - A.hollow = A.diagPart := by
  ext i j; by_cases hij : i = j <;> simp [hij, diagPart_apply_eq, diagPart_apply_ne]

/-- Hollowing distributes over matrix addition. -/
@[simp] theorem hollow_add {n R : Type*} [AddZeroClass R] [DecidableEq n]
    (A B : Matrix n n R) : (A + B).hollow = A.hollow + B.hollow := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Hollowing distributes over matrix subtraction. -/
@[simp] theorem hollow_sub {n R : Type*} [SubNegZeroMonoid R] [DecidableEq n]
    (A B : Matrix n n R) : (A - B).hollow = A.hollow - B.hollow := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Hollowing commutes with matrix negation. -/
@[simp] theorem hollow_neg {n R : Type*} [NegZeroClass R] [DecidableEq n] (A : Matrix n n R) :
    (-A).hollow = -A.hollow := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Hollowing commutes with scalar multiplication. -/
@[simp] theorem hollow_smul {n S R : Type*} [Zero R] [SMulZeroClass S R] [DecidableEq n]
    (c : S) (A : Matrix n n R) : (c • A).hollow = c • A.hollow := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Hollowing commutes with conjugate transposition. -/
@[simp] theorem hollow_conjTranspose {n R : Type*} [AddMonoid R] [StarAddMonoid R]
    [DecidableEq n] (A : Matrix n n R) : Aᴴ.hollow = A.hollowᴴ := by
  ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]

/-- The trace of a hollowed matrix vanishes. -/
@[simp] theorem trace_hollow {n R : Type*} [Fintype n] [AddCommMonoid R] [DecidableEq n]
    (A : Matrix n n R) : A.hollow.trace = 0 := by
  simp [Matrix.trace, Matrix.diag]

end Hollow

/-! ### 2. Spectral and row-norm bounds for `diagPart` and `hollow` -/

section HollowNorms

/-- The spectral norm of `A.diagPart` is bounded by `spectralNorm A`. -/
theorem spectralNorm_diagPart_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    spectralNorm A.diagPart ≤ spectralNorm A := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_eq_l2OpNorm, spectralNorm_eq_l2OpNorm, diagPart_def, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun i ↦ ?_
  exact Matrix.norm_apply_le_l2_opNorm A i i

/-- `spectralNorm (A.hollow - A) = spectralNorm A.diagPart`. -/
theorem spectralNorm_hollow_sub_self {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : spectralNorm (A.hollow - A) = spectralNorm A.diagPart := by
  rw [hollow_eq_sub_diagPart, sub_sub_cancel_left, spectralNorm_neg]

/-- `spectralNorm (A.hollow - A) ≤ spectralNorm A`. -/
theorem spectralNorm_hollow_sub_self_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : spectralNorm (A.hollow - A) ≤ spectralNorm A := by
  rw [spectralNorm_hollow_sub_self]; exact spectralNorm_diagPart_le A

/-- `spectralNorm (A - A.hollow) = spectralNorm A.diagPart`. -/
theorem spectralNorm_sub_hollow {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    spectralNorm (A - A.hollow) = spectralNorm A.diagPart := by
  rw [sub_hollow_eq_diagPart]

/-- `spectralNorm (A - A.hollow) ≤ spectralNorm A`. -/
theorem spectralNorm_sub_hollow_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    spectralNorm (A - A.hollow) ≤ spectralNorm A := by
  rw [spectralNorm_sub_hollow]; exact spectralNorm_diagPart_le A

/-- Sharp dimension-dependent Schur multiplier bound for hollowing on nonempty finite index sets:
`spectralNorm A.hollow ≤ (2 - 2 / |n|) * spectralNorm A`. -/
theorem spectralNorm_hollow_le_card {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ) :
    spectralNorm A.hollow ≤ (2 - 2 / (Fintype.card n : ℝ)) * spectralNorm A := by
  have hNpos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hNne : (Fintype.card n : ℝ) ≠ 0 := hNpos.ne'
  have h1le : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hfac_nn : 0 ≤ 1 - (Fintype.card n : ℝ)⁻¹ := by
    rw [sub_nonneg, inv_le_one_iff₀]
    exact Or.inr h1le
  have hc_nn : 0 ≤ (2 - 2 / (Fintype.card n : ℝ)) * spectralNorm A := by
    have h2 : 0 ≤ 2 - 2 / (Fintype.card n : ℝ) := by
      have hdiv : 2 / (Fintype.card n : ℝ) ≤ 2 := div_le_self zero_le_two h1le
      linarith
    exact mul_nonneg h2 (spectralNorm_nonneg A)
  refine (spectralNorm_le_iff hc_nn).mpr fun x ↦ ?_
  let y : EuclideanSpace ℝ n := A.hollow.toEuclideanLin x
  have hsum_delta (i j : n) :
      (∑ k : n, ((if k = i then (1 : ℝ) else 0) - (Fintype.card n : ℝ)⁻¹) *
        ((if k = j then (1 : ℝ) else 0) - (Fintype.card n : ℝ)⁻¹)) =
        if i = j then 1 - (Fintype.card n : ℝ)⁻¹ else -(Fintype.card n : ℝ)⁻¹ := by
    have hcard : (∑ _ : n, (Fintype.card n : ℝ)⁻¹ ^ 2) = (Fintype.card n : ℝ)⁻¹ := by
      simp [Finset.sum_const, nsmul_eq_mul, sq, hNne]
    simp_rw [sub_mul, mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ k : n, (if k = i then (1 : ℝ) else 0) * (if k = j then 1 else 0)) =
        if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, Finset.sum_eq_zero]; intro k _
        by_cases hki : k = i <;> simp [hki, hij]
    have h2 : (∑ k : n, (if k = i then (1 : ℝ) else 0) * (Fintype.card n : ℝ)⁻¹) =
        (Fintype.card n : ℝ)⁻¹ := by simp
    have h3 : (∑ k : n, (Fintype.card n : ℝ)⁻¹ * (if k = j then (1 : ℝ) else 0)) =
        (Fintype.card n : ℝ)⁻¹ := by simp
    have h4 : (∑ _ : n, (Fintype.card n : ℝ)⁻¹ * (Fintype.card n : ℝ)⁻¹) =
        (Fintype.card n : ℝ)⁻¹ := by
      simpa only [sq] using hcard
    rw [h1, h2, h3, h4]
    by_cases hij : i = j <;> simp [hij]
  let xk : n → EuclideanSpace ℝ n := fun k ↦
    WithLp.toLp 2 fun j ↦ ((if k = j then (1 : ℝ) else 0) - (Fintype.card n : ℝ)⁻¹) * x.ofLp j
  let yk : n → EuclideanSpace ℝ n := fun k ↦
    WithLp.toLp 2 fun i ↦ ((if k = i then (1 : ℝ) else 0) - (Fintype.card n : ℝ)⁻¹) * y.ofLp i
  have hinner : ⟪y, A.hollow.toEuclideanLin x⟫_ℝ =
      (1 - (Fintype.card n : ℝ)⁻¹) * ⟪y, A.toEuclideanLin x⟫_ℝ -
        ∑ k : n, ⟪yk k, A.toEuclideanLin (xk k)⟫_ℝ := by
    have hexpand (u v : EuclideanSpace ℝ n) (M : Matrix n n ℝ) :
        ⟪u, M.toEuclideanLin v⟫_ℝ = ∑ i : n, ∑ j : n, u.ofLp i * M i j * v.ofLp j := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, toEuclideanLin_coord]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_k : (∑ k : n, ⟪yk k, A.toEuclideanLin (xk k)⟫_ℝ) =
        ∑ i : n, ∑ j : n, ∑ k : n,
          ((if k = i then (1 : ℝ) else 0) - (Fintype.card n : ℝ)⁻¹) * y.ofLp i * A i j *
            (((if k = j then (1 : ℝ) else 0) - (Fintype.card n : ℝ)⁻¹) * x.ofLp j) := by
      have h1 : (∑ k : n, ⟪yk k, A.toEuclideanLin (xk k)⟫_ℝ) = ∑ k : n, ∑ i : n, ∑ j : n,
          ((if k = i then (1 : ℝ) else 0) - (Fintype.card n : ℝ)⁻¹) * y.ofLp i * A i j *
            (((if k = j then (1 : ℝ) else 0) - (Fintype.card n : ℝ)⁻¹) * x.ofLp j) :=
        Finset.sum_congr rfl fun k _ ↦ hexpand (yk k) (xk k) A
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hexpand y x A.hollow, hexpand y x A, hsum_k, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoeff : (∑ k : n, ((if k = i then (1 : ℝ) else 0) - (Fintype.card n : ℝ)⁻¹) *
        y.ofLp i * A i j *
        (((if k = j then (1 : ℝ) else 0) - (Fintype.card n : ℝ)⁻¹) * x.ofLp j)) =
        (if i = j then 1 - (Fintype.card n : ℝ)⁻¹ else -(Fintype.card n : ℝ)⁻¹) *
          (y.ofLp i * A i j * x.ofLp j) := by
      rw [← hsum_delta i j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcoeff]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]; ring
  have hsum_norm_sq (z : EuclideanSpace ℝ n) :
      ∑ k : n, ‖(WithLp.toLp 2 (fun i ↦
        ((if k = i then (1 : ℝ) else 0) - (Fintype.card n : ℝ)⁻¹) * z.ofLp i) :
          EuclideanSpace ℝ n)‖ ^ 2 =
        (1 - (Fintype.card n : ℝ)⁻¹) * ‖z‖ ^ 2 := by
    have hterm (k : n) :
        ‖(WithLp.toLp 2 (fun i ↦
          ((if k = i then (1 : ℝ) else 0) - (Fintype.card n : ℝ)⁻¹) * z.ofLp i) :
            EuclideanSpace ℝ n)‖ ^ 2 =
          ∑ i : n, ((if k = i then (1 : ℝ) else 0) - (Fintype.card n : ℝ)⁻¹) ^ 2 *
            z.ofLp i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs, mul_pow]
    simp_rw [hterm]
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul]
    have hsq : (∑ k : n, ((if k = i then (1 : ℝ) else 0) - (Fintype.card n : ℝ)⁻¹) ^ 2) =
        1 - (Fintype.card n : ℝ)⁻¹ := by
      simpa [sq] using hsum_delta i i
    rw [hsq]
    simp [Real.norm_eq_abs, sq_abs]
  have hbound : ‖y‖ ^ 2 ≤ (2 - 2 / (Fintype.card n : ℝ)) * spectralNorm A * ‖y‖ * ‖x‖ := by
    calc ‖y‖ ^ 2 = ⟪y, A.hollow.toEuclideanLin x⟫_ℝ := (real_inner_self_eq_norm_sq y).symm
      _ ≤ |⟪y, A.hollow.toEuclideanLin x⟫_ℝ| := le_abs_self _
      _ ≤ (1 - (Fintype.card n : ℝ)⁻¹) * |⟪y, A.toEuclideanLin x⟫_ℝ| +
            ∑ k : n, |⟪yk k, A.toEuclideanLin (xk k)⟫_ℝ| := by
          rw [hinner]
          exact (abs_sub _ _).trans (add_le_add
            (by rw [abs_mul, abs_of_nonneg hfac_nn])
            (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ (1 - (Fintype.card n : ℝ)⁻¹) * (‖y‖ * (spectralNorm A * ‖x‖)) +
            ∑ k : n, ‖yk k‖ * (spectralNorm A * ‖xk k‖) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ hfac_nn)
            (Finset.sum_le_sum fun k _ ↦ ?_)
          · exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_spectralNorm A x) (norm_nonneg _))
          · exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_spectralNorm A (xk k))
                (norm_nonneg _))
      _ ≤ (1 - (Fintype.card n : ℝ)⁻¹) * spectralNorm A * ‖y‖ * ‖x‖ +
            spectralNorm A * (Real.sqrt (∑ k : n, ‖yk k‖ ^ 2) *
              Real.sqrt (∑ k : n, ‖xk k‖ ^ 2)) := by
          refine add_le_add (le_of_eq (by ring)) ?_
          have hsum_eq : (∑ k : n, ‖yk k‖ * (spectralNorm A * ‖xk k‖)) =
              spectralNorm A * ∑ k : n, ‖yk k‖ * ‖xk k‖ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hsum_eq]
          refine mul_le_mul_of_nonneg_left ?_ (spectralNorm_nonneg A)
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
            (fun k ↦ ‖yk k‖) (fun k ↦ ‖xk k‖)
          exact (Real.le_sqrt_of_sq_le hcs).trans_eq
            (Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
      _ = (2 - 2 / (Fintype.card n : ℝ)) * spectralNorm A * ‖y‖ * ‖x‖ := by
          rw [hsum_norm_sq y, hsum_norm_sq x,
            Real.sqrt_mul hfac_nn, Real.sqrt_mul hfac_nn,
            Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq (norm_nonneg x)]
          have hsq : Real.sqrt (1 - (Fintype.card n : ℝ)⁻¹) *
              Real.sqrt (1 - (Fintype.card n : ℝ)⁻¹) = 1 - (Fintype.card n : ℝ)⁻¹ :=
            Real.mul_self_sqrt hfac_nn
          calc (1 - (Fintype.card n : ℝ)⁻¹) * spectralNorm A * ‖y‖ * ‖x‖ +
                spectralNorm A * (Real.sqrt (1 - (Fintype.card n : ℝ)⁻¹) * ‖y‖ *
                  (Real.sqrt (1 - (Fintype.card n : ℝ)⁻¹) * ‖x‖))
              = (1 - (Fintype.card n : ℝ)⁻¹) * spectralNorm A * ‖y‖ * ‖x‖ +
                  (Real.sqrt (1 - (Fintype.card n : ℝ)⁻¹) *
                    Real.sqrt (1 - (Fintype.card n : ℝ)⁻¹)) * spectralNorm A * ‖y‖ * ‖x‖ := by
                ring
            _ = (2 - 2 / (Fintype.card n : ℝ)) * spectralNorm A * ‖y‖ * ‖x‖ := by
                rw [hsq, ← one_div]; ring
  rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hypos
  · rw [← hy0]; positivity
  · nlinarith

/-- General spectral norm bound for matrix hollowing: `spectralNorm A.hollow ≤ 2 * spectralNorm A`.
-/
theorem spectralNorm_hollow_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    spectralNorm A.hollow ≤ 2 * spectralNorm A := by
  rw [hollow_eq_sub_diagPart]
  exact (spectralNorm_sub_le A A.diagPart).trans (by linarith [spectralNorm_diagPart_le A])

/-- Exact formula for the spectral norm of the diagonal part of the Gram matrix `A * Aᵀ`:
`spectralNorm (A * Aᵀ).diagPart = A.maxRowEuclideanNorm ^ 2`. -/
theorem spectralNorm_diagPart_mul_transpose_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n ℝ) :
    spectralNorm (A * Aᵀ).diagPart = A.maxRowEuclideanNorm ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_eq_l2OpNorm, diagPart_def, Matrix.l2_opNorm_diagonal]
  have hdiag (i : m) : ‖(A * Aᵀ).diag i‖ = A.rowL2Norm i ^ 2 := by
    have hnn : 0 ≤ (A * Aᵀ).diag i := by
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg hnn, rowL2Norm_sq]
    simp [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun i ↦ ?_
    rw [hdiag i]
    exact pow_le_pow_left₀ (A.rowL2Norm_nonneg i) (A.rowL2Norm_le_maxRowEuclideanNorm i) 2
  · rcases isEmpty_or_nonempty m with hm | ⟨⟨i₀⟩⟩
    · rw [@maxRowEuclideanNorm_of_isEmpty m n ℝ _ _ _ hm A, zero_pow two_ne_zero]
      exact norm_nonneg _
    · rw [maxRowEuclideanNorm_eq_sup_rowL2Norm]
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩
        (fun r : m ↦ Real.toNNReal (A.rowL2Norm r))
      rw [hi, Real.coe_toNNReal _ (A.rowL2Norm_nonneg i), ← hdiag i]
      exact norm_le_pi_norm (A * Aᵀ).diag i

/-- Upper bound `spectralNorm (A * Aᵀ).diagPart ≤ A.maxRowEuclideanNorm ^ 2`. -/
theorem spectralNorm_diagPart_mul_transpose_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n ℝ) :
    spectralNorm (A * Aᵀ).diagPart ≤ A.maxRowEuclideanNorm ^ 2 :=
  (spectralNorm_diagPart_mul_transpose_eq A).le

/-- Exact formula for the spectral norm of the diagonal part of `Aᵀ * A`:
`spectralNorm (Aᵀ * A).diagPart = A.maxColEuclideanNorm ^ 2`. -/
theorem spectralNorm_diagPart_transpose_mul_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    spectralNorm (Aᵀ * A).diagPart = A.maxColEuclideanNorm ^ 2 := by
  simpa only [transpose_transpose, maxRowEuclideanNorm_transpose] using
    spectralNorm_diagPart_mul_transpose_eq Aᵀ

/-- Upper bound `spectralNorm (Aᵀ * A).diagPart ≤ A.maxColEuclideanNorm ^ 2`. -/
theorem spectralNorm_diagPart_transpose_mul_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    spectralNorm (Aᵀ * A).diagPart ≤ A.maxColEuclideanNorm ^ 2 :=
  (spectralNorm_diagPart_transpose_mul_eq A).le

end HollowNorms

/-! ### 3. Row/column zeroing and single-slice isolation operators -/

section SliceOperators

section Defs

/-- Zero out row `r` of a matrix `A` while leaving all other rows unchanged. -/
def zeroOutRow {m n R : Type*} [DecidableEq m] [Zero R] (A : Matrix m n R) (r : m) :
    Matrix m n R :=
  Matrix.of fun i j ↦ if i = r then 0 else A i j

/-- Zero out column `c` of a matrix `A` while leaving all other columns unchanged. -/
def zeroOutCol {m n R : Type*} [DecidableEq n] [Zero R] (A : Matrix m n R) (c : n) :
    Matrix m n R :=
  Matrix.of fun i j ↦ if j = c then 0 else A i j

/-- Isolate row `r` of a matrix `A`, setting all other rows to zero. -/
def singleRowMatrix {m n R : Type*} [DecidableEq m] [Zero R] (A : Matrix m n R) (r : m) :
    Matrix m n R :=
  Matrix.of fun i j ↦ if i = r then A i j else 0

/-- Isolate column `c` of a matrix `A`, setting all other columns to zero. -/
def singleColMatrix {m n R : Type*} [DecidableEq n] [Zero R] (A : Matrix m n R) (c : n) :
    Matrix m n R :=
  Matrix.of fun i j ↦ if j = c then A i j else 0

/-- Definitional expansion of `Matrix.zeroOutRow`. -/
theorem zeroOutRow_def {m n R : Type*} [DecidableEq m] [Zero R] (A : Matrix m n R) (r : m) :
    A.zeroOutRow r = Matrix.of fun i j ↦ if i = r then 0 else A i j := by rfl

/-- Definitional expansion of `Matrix.zeroOutCol`. -/
theorem zeroOutCol_def {m n R : Type*} [DecidableEq n] [Zero R] (A : Matrix m n R) (c : n) :
    A.zeroOutCol c = Matrix.of fun i j ↦ if j = c then 0 else A i j := by rfl

/-- Definitional expansion of `Matrix.singleRowMatrix`. -/
theorem singleRowMatrix_def {m n R : Type*} [DecidableEq m] [Zero R] (A : Matrix m n R)
    (r : m) : A.singleRowMatrix r = Matrix.of fun i j ↦ if i = r then A i j else 0 := by rfl

/-- Definitional expansion of `Matrix.singleColMatrix`. -/
theorem singleColMatrix_def {m n R : Type*} [DecidableEq n] [Zero R] (A : Matrix m n R)
    (c : n) : A.singleColMatrix c = Matrix.of fun i j ↦ if j = c then A i j else 0 := by rfl

/-- Entrywise evaluation of `Matrix.zeroOutRow`. -/
theorem zeroOutRow_apply {m n R : Type*} [DecidableEq m] [Zero R] (A : Matrix m n R) (r : m)
    (i : m) (j : n) : A.zeroOutRow r i j = if i = r then 0 else A i j := by rfl

/-- Entrywise evaluation of `Matrix.zeroOutCol`. -/
theorem zeroOutCol_apply {m n R : Type*} [DecidableEq n] [Zero R] (A : Matrix m n R) (c : n)
    (i : m) (j : n) : A.zeroOutCol c i j = if j = c then 0 else A i j := by rfl

/-- Entrywise evaluation of `Matrix.singleRowMatrix`. -/
theorem singleRowMatrix_apply {m n R : Type*} [DecidableEq m] [Zero R] (A : Matrix m n R)
    (r : m) (i : m) (j : n) : A.singleRowMatrix r i j = if i = r then A i j else 0 := by rfl

/-- Entrywise evaluation of `Matrix.singleColMatrix`. -/
theorem singleColMatrix_apply {m n R : Type*} [DecidableEq n] [Zero R] (A : Matrix m n R)
    (c : n) (i : m) (j : n) : A.singleColMatrix c i j = if j = c then A i j else 0 := by rfl

@[simp, grind =] theorem zeroOutRow_apply_eq {m n R : Type*} [DecidableEq m] [Zero R]
    (A : Matrix m n R) (r : m) (j : n) : A.zeroOutRow r r j = 0 := by
  simp [zeroOutRow_apply]

@[simp, grind =] theorem zeroOutRow_apply_of_ne {m n R : Type*} [DecidableEq m] [Zero R]
    (A : Matrix m n R) (r : m) {i : m} (hir : i ≠ r) (j : n) :
    A.zeroOutRow r i j = A i j := by
  simp [zeroOutRow_apply, hir]

@[simp, grind =] theorem zeroOutCol_apply_eq {m n R : Type*} [DecidableEq n] [Zero R]
    (A : Matrix m n R) (c : n) (i : m) : A.zeroOutCol c i c = 0 := by
  simp [zeroOutCol_apply]

@[simp, grind =] theorem zeroOutCol_apply_of_ne {m n R : Type*} [DecidableEq n] [Zero R]
    (A : Matrix m n R) (c : n) (i : m) {j : n} (hjc : j ≠ c) :
    A.zeroOutCol c i j = A i j := by
  simp [zeroOutCol_apply, hjc]

@[simp, grind =] theorem singleRowMatrix_apply_eq {m n R : Type*} [DecidableEq m] [Zero R]
    (A : Matrix m n R) (r : m) (j : n) : A.singleRowMatrix r r j = A r j := by
  simp [singleRowMatrix_apply]

@[simp, grind =] theorem singleRowMatrix_apply_of_ne {m n R : Type*} [DecidableEq m] [Zero R]
    (A : Matrix m n R) (r : m) {i : m} (hir : i ≠ r) (j : n) :
    A.singleRowMatrix r i j = 0 := by
  simp [singleRowMatrix_apply, hir]

@[simp, grind =] theorem singleColMatrix_apply_eq {m n R : Type*} [DecidableEq n] [Zero R]
    (A : Matrix m n R) (c : n) (i : m) : A.singleColMatrix c i c = A i c := by
  simp [singleColMatrix_apply]

@[simp, grind =] theorem singleColMatrix_apply_of_ne {m n R : Type*} [DecidableEq n] [Zero R]
    (A : Matrix m n R) (c : n) (i : m) {j : n} (hjc : j ≠ c) :
    A.singleColMatrix c i j = 0 := by
  simp [singleColMatrix_apply, hjc]

end Defs

section SliceAlgebra

variable {m n S R : Type*}

@[simp] theorem zeroOutRow_zero [DecidableEq m] [Zero R] (r : m) :
    (0 : Matrix m n R).zeroOutRow r = 0 := by
  ext i j; by_cases hi : i = r <;> simp [hi]

@[simp] theorem zeroOutRow_add [DecidableEq m] [AddZeroClass R] (A B : Matrix m n R) (r : m) :
    (A + B).zeroOutRow r = A.zeroOutRow r + B.zeroOutRow r := by
  ext i j; by_cases hi : i = r <;> simp [hi]

@[simp] theorem zeroOutRow_sub [DecidableEq m] [SubNegZeroMonoid R] (A B : Matrix m n R)
    (r : m) : (A - B).zeroOutRow r = A.zeroOutRow r - B.zeroOutRow r := by
  ext i j; by_cases hi : i = r <;> simp [hi]

@[simp] theorem zeroOutRow_neg [DecidableEq m] [NegZeroClass R] (A : Matrix m n R) (r : m) :
    (-A).zeroOutRow r = -(A.zeroOutRow r) := by
  ext i j; by_cases hi : i = r <;> simp [hi]

@[simp] theorem zeroOutRow_smul [DecidableEq m] [Zero R] [SMulZeroClass S R] (s : S)
    (A : Matrix m n R) (r : m) : (s • A).zeroOutRow r = s • A.zeroOutRow r := by
  ext i j; by_cases hi : i = r <;> simp [hi]

@[simp] theorem zeroOutRow_zeroOutRow [DecidableEq m] [Zero R] (A : Matrix m n R) (r : m) :
    (A.zeroOutRow r).zeroOutRow r = A.zeroOutRow r := by
  ext i j; by_cases hi : i = r <;> simp [hi]

@[simp] theorem zeroOutCol_zero [DecidableEq n] [Zero R] (c : n) :
    (0 : Matrix m n R).zeroOutCol c = 0 := by
  ext i j; by_cases hj : j = c <;> simp [hj]

@[simp] theorem zeroOutCol_add [DecidableEq n] [AddZeroClass R] (A B : Matrix m n R) (c : n) :
    (A + B).zeroOutCol c = A.zeroOutCol c + B.zeroOutCol c := by
  ext i j; by_cases hj : j = c <;> simp [hj]

@[simp] theorem zeroOutCol_sub [DecidableEq n] [SubNegZeroMonoid R] (A B : Matrix m n R)
    (c : n) : (A - B).zeroOutCol c = A.zeroOutCol c - B.zeroOutCol c := by
  ext i j; by_cases hj : j = c <;> simp [hj]

@[simp] theorem zeroOutCol_neg [DecidableEq n] [NegZeroClass R] (A : Matrix m n R) (c : n) :
    (-A).zeroOutCol c = -(A.zeroOutCol c) := by
  ext i j; by_cases hj : j = c <;> simp [hj]

@[simp] theorem zeroOutCol_smul [DecidableEq n] [Zero R] [SMulZeroClass S R] (s : S)
    (A : Matrix m n R) (c : n) : (s • A).zeroOutCol c = s • A.zeroOutCol c := by
  ext i j; by_cases hj : j = c <;> simp [hj]

@[simp] theorem zeroOutCol_zeroOutCol [DecidableEq n] [Zero R] (A : Matrix m n R) (c : n) :
    (A.zeroOutCol c).zeroOutCol c = A.zeroOutCol c := by
  ext i j; by_cases hj : j = c <;> simp [hj]

@[simp] theorem singleRowMatrix_zero [DecidableEq m] [Zero R] (r : m) :
    (0 : Matrix m n R).singleRowMatrix r = 0 := by
  ext i j; by_cases hi : i = r <;> simp [hi]

@[simp] theorem singleRowMatrix_add [DecidableEq m] [AddZeroClass R] (A B : Matrix m n R)
    (r : m) : (A + B).singleRowMatrix r = A.singleRowMatrix r + B.singleRowMatrix r := by
  ext i j; by_cases hi : i = r <;> simp [hi]

@[simp] theorem singleRowMatrix_sub [DecidableEq m] [SubNegZeroMonoid R] (A B : Matrix m n R)
    (r : m) : (A - B).singleRowMatrix r = A.singleRowMatrix r - B.singleRowMatrix r := by
  ext i j; by_cases hi : i = r <;> simp [hi]

@[simp] theorem singleRowMatrix_neg [DecidableEq m] [NegZeroClass R] (A : Matrix m n R)
    (r : m) : (-A).singleRowMatrix r = -(A.singleRowMatrix r) := by
  ext i j; by_cases hi : i = r <;> simp [hi]

@[simp] theorem singleRowMatrix_smul [DecidableEq m] [Zero R] [SMulZeroClass S R] (s : S)
    (A : Matrix m n R) (r : m) : (s • A).singleRowMatrix r = s • A.singleRowMatrix r := by
  ext i j; by_cases hi : i = r <;> simp [hi]

@[simp] theorem singleRowMatrix_singleRowMatrix [DecidableEq m] [Zero R] (A : Matrix m n R)
    (r : m) : (A.singleRowMatrix r).singleRowMatrix r = A.singleRowMatrix r := by
  ext i j; by_cases hi : i = r <;> simp [hi]

@[simp] theorem singleColMatrix_zero [DecidableEq n] [Zero R] (c : n) :
    (0 : Matrix m n R).singleColMatrix c = 0 := by
  ext i j; by_cases hj : j = c <;> simp [hj]

@[simp] theorem singleColMatrix_add [DecidableEq n] [AddZeroClass R] (A B : Matrix m n R)
    (c : n) : (A + B).singleColMatrix c = A.singleColMatrix c + B.singleColMatrix c := by
  ext i j; by_cases hj : j = c <;> simp [hj]

@[simp] theorem singleColMatrix_sub [DecidableEq n] [SubNegZeroMonoid R] (A B : Matrix m n R)
    (c : n) : (A - B).singleColMatrix c = A.singleColMatrix c - B.singleColMatrix c := by
  ext i j; by_cases hj : j = c <;> simp [hj]

@[simp] theorem singleColMatrix_neg [DecidableEq n] [NegZeroClass R] (A : Matrix m n R)
    (c : n) : (-A).singleColMatrix c = -(A.singleColMatrix c) := by
  ext i j; by_cases hj : j = c <;> simp [hj]

@[simp] theorem singleColMatrix_smul [DecidableEq n] [Zero R] [SMulZeroClass S R] (s : S)
    (A : Matrix m n R) (c : n) : (s • A).singleColMatrix c = s • A.singleColMatrix c := by
  ext i j; by_cases hj : j = c <;> simp [hj]

@[simp] theorem singleColMatrix_singleColMatrix [DecidableEq n] [Zero R] (A : Matrix m n R)
    (c : n) : (A.singleColMatrix c).singleColMatrix c = A.singleColMatrix c := by
  ext i j; by_cases hj : j = c <;> simp [hj]

@[simp] theorem zeroOutRow_singleRowMatrix [DecidableEq m] [Zero R] (A : Matrix m n R)
    (r : m) : (A.singleRowMatrix r).zeroOutRow r = 0 := by
  ext i j; by_cases hi : i = r <;> simp [hi]

@[simp] theorem singleRowMatrix_zeroOutRow [DecidableEq m] [Zero R] (A : Matrix m n R)
    (r : m) : (A.zeroOutRow r).singleRowMatrix r = 0 := by
  ext i j; by_cases hi : i = r <;> simp [hi]

@[simp] theorem zeroOutCol_singleColMatrix [DecidableEq n] [Zero R] (A : Matrix m n R)
    (c : n) : (A.singleColMatrix c).zeroOutCol c = 0 := by
  ext i j; by_cases hj : j = c <;> simp [hj]

@[simp] theorem singleColMatrix_zeroOutCol [DecidableEq n] [Zero R] (A : Matrix m n R)
    (c : n) : (A.zeroOutCol c).singleColMatrix c = 0 := by
  ext i j; by_cases hj : j = c <;> simp [hj]

/-- Row zeroing and column zeroing commute. -/
theorem zeroOutRow_zeroOutCol_comm [DecidableEq m] [DecidableEq n] [Zero R] (A : Matrix m n R)
    (r : m) (c : n) : (A.zeroOutRow r).zeroOutCol c = (A.zeroOutCol c).zeroOutRow r := by
  ext i j; by_cases hi : i = r <;> by_cases hj : j = c <;> simp [hi, hj]

/-- Additive decomposition of a matrix by zeroing and isolating row `r`. -/
theorem zeroOutRow_add_singleRowMatrix [DecidableEq m] [AddZeroClass R] (A : Matrix m n R)
    (r : m) : A.zeroOutRow r + A.singleRowMatrix r = A := by
  ext i j; by_cases hi : i = r <;> simp [hi]

/-- `A - A.zeroOutRow r = A.singleRowMatrix r`. -/
theorem sub_zeroOutRow_eq_singleRowMatrix [DecidableEq m] [AddGroup R] (A : Matrix m n R)
    (r : m) : A - A.zeroOutRow r = A.singleRowMatrix r := by
  ext i j; by_cases hi : i = r <;> simp [hi]

/-- `A - A.singleRowMatrix r = A.zeroOutRow r`. -/
theorem sub_singleRowMatrix_eq_zeroOutRow [DecidableEq m] [AddGroup R] (A : Matrix m n R)
    (r : m) : A - A.singleRowMatrix r = A.zeroOutRow r := by
  ext i j; by_cases hi : i = r <;> simp [hi]

/-- Additive decomposition of a matrix by zeroing and isolating column `c`. -/
theorem zeroOutCol_add_singleColMatrix [DecidableEq n] [AddZeroClass R] (A : Matrix m n R)
    (c : n) : A.zeroOutCol c + A.singleColMatrix c = A := by
  ext i j; by_cases hj : j = c <;> simp [hj]

/-- `A - A.zeroOutCol c = A.singleColMatrix c`. -/
theorem sub_zeroOutCol_eq_singleColMatrix [DecidableEq n] [AddGroup R] (A : Matrix m n R)
    (c : n) : A - A.zeroOutCol c = A.singleColMatrix c := by
  ext i j; by_cases hj : j = c <;> simp [hj]

/-- `A - A.singleColMatrix c = A.zeroOutCol c`. -/
theorem sub_singleColMatrix_eq_zeroOutCol [DecidableEq n] [AddGroup R] (A : Matrix m n R)
    (c : n) : A - A.singleColMatrix c = A.zeroOutCol c := by
  ext i j; by_cases hj : j = c <;> simp [hj]

@[simp] theorem transpose_zeroOutRow [DecidableEq m] [Zero R] (A : Matrix m n R) (r : m) :
    (A.zeroOutRow r)ᵀ = Aᵀ.zeroOutCol r := by
  ext i j; by_cases hj : j = r <;> simp [hj]

@[simp] theorem transpose_zeroOutCol [DecidableEq n] [Zero R] (A : Matrix m n R) (c : n) :
    (A.zeroOutCol c)ᵀ = Aᵀ.zeroOutRow c := by
  ext i j; by_cases hi : i = c <;> simp [hi]

@[simp] theorem transpose_singleRowMatrix [DecidableEq m] [Zero R] (A : Matrix m n R)
    (r : m) : (A.singleRowMatrix r)ᵀ = Aᵀ.singleColMatrix r := by
  ext i j; by_cases hj : j = r <;> simp [hj]

@[simp] theorem transpose_singleColMatrix [DecidableEq n] [Zero R] (A : Matrix m n R)
    (c : n) : (A.singleColMatrix c)ᵀ = Aᵀ.singleRowMatrix c := by
  ext i j; by_cases hi : i = c <;> simp [hi]

@[simp] theorem conjTranspose_zeroOutRow [DecidableEq m] [AddMonoid R] [StarAddMonoid R]
    (A : Matrix m n R) (r : m) : (A.zeroOutRow r)ᴴ = Aᴴ.zeroOutCol r := by
  ext i j; by_cases hj : j = r <;> simp [hj]

@[simp] theorem conjTranspose_zeroOutCol [DecidableEq n] [AddMonoid R] [StarAddMonoid R]
    (A : Matrix m n R) (c : n) : (A.zeroOutCol c)ᴴ = Aᴴ.zeroOutRow c := by
  ext i j; by_cases hi : i = c <;> simp [hi]

@[simp] theorem conjTranspose_singleRowMatrix [DecidableEq m] [AddMonoid R] [StarAddMonoid R]
    (A : Matrix m n R) (r : m) : (A.singleRowMatrix r)ᴴ = Aᴴ.singleColMatrix r := by
  ext i j; by_cases hj : j = r <;> simp [hj]

@[simp] theorem conjTranspose_singleColMatrix [DecidableEq n] [AddMonoid R] [StarAddMonoid R]
    (A : Matrix m n R) (c : n) : (A.singleColMatrix c)ᴴ = Aᴴ.singleRowMatrix c := by
  ext i j; by_cases hi : i = c <;> simp [hi]

end SliceAlgebra

section SliceNorms

variable {m n : Type*}

/-- Zeroing a row contracts the spectral norm: `spectralNorm (A.zeroOutRow r) ≤ spectralNorm A`.
-/
theorem spectralNorm_zeroOutRow_le [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (r : m) : spectralNorm (A.zeroOutRow r) ≤ spectralNorm A := by
  let P : Matrix m m ℝ := diagonal fun i ↦ if i = r then 0 else 1
  have hPA : A.zeroOutRow r = P * A := by
    ext i j; by_cases hi : i = r <;> simp [P, Matrix.diagonal_mul, hi]
  have hP : spectralNorm P ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    rw [spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    by_cases hi : i = r <;> simp [hi]
  rw [hPA]
  exact (spectralNorm_mul_le P A).trans
    ((mul_le_mul_of_nonneg_right hP (spectralNorm_nonneg A)).trans_eq (one_mul _))

/-- Zeroing a column contracts the spectral norm:
`spectralNorm (A.zeroOutCol c) ≤ spectralNorm A`. -/
theorem spectralNorm_zeroOutCol_le [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (c : n) : spectralNorm (A.zeroOutCol c) ≤ spectralNorm A := by
  classical
  rw [← spectralNorm_transpose (A.zeroOutCol c), transpose_zeroOutCol, ← spectralNorm_transpose A]
  exact spectralNorm_zeroOutRow_le Aᵀ c

/-- The spectral norm of an isolated single-row matrix equals that row's Euclidean norm. -/
theorem spectralNorm_singleRowMatrix_eq [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (r : m) : spectralNorm (A.singleRowMatrix r) = A.rowL2Norm r := by
  refine le_antisymm ?_ ?_
  · refine (spectralNorm_le_iff (A.rowL2Norm_nonneg r)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (A.rowL2Norm_nonneg r) (norm_nonneg x))).mp ?_
    rw [mul_pow, rowL2Norm_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.sum_eq_single r]
    · simp only [toEuclideanLin_coord, Matrix.mulVec, dotProduct, singleRowMatrix_apply_eq,
        Real.norm_eq_abs, sq_abs]
      simpa only [Real.norm_eq_abs, sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) (fun j ↦ A r j)
          (fun j ↦ x.ofLp j)
    · intro i _ hir
      simp [toEuclideanLin_coord, Matrix.mulVec, dotProduct, hir]
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  · let v : EuclideanSpace ℝ n := WithLp.toLp 2 (A r)
    have hv : ‖v‖ = A.rowL2Norm r := (A.rowL2Norm_eq_norm_toLp r).symm
    have hnorm : ‖(A.singleRowMatrix r).toEuclideanLin v‖ = A.rowL2Norm r ^ 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single r]
      · simp only [toEuclideanLin_coord, Matrix.mulVec, dotProduct,
          singleRowMatrix_apply_eq, v, ← sq, Real.norm_eq_abs, sq_abs, ← rowL2Norm_sq]
      · intro i _ hir
        simp [toEuclideanLin_coord, Matrix.mulVec, dotProduct, hir]
      · exact fun h ↦ absurd (Finset.mem_univ r) h
    have hle := norm_toEuclideanLin_le_spectralNorm (A.singleRowMatrix r) v
    rw [hnorm, hv, sq] at hle
    rcases eq_or_lt_of_le (A.rowL2Norm_nonneg r) with h0 | hpos
    · rw [← h0]; exact spectralNorm_nonneg _
    · exact le_of_mul_le_mul_right hle hpos

/-- The spectral norm of an isolated single-column matrix equals that column's Euclidean norm. -/
theorem spectralNorm_singleColMatrix_eq [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (c : n) : spectralNorm (A.singleColMatrix c) = A.colL2Norm c := by
  classical
  rw [← spectralNorm_transpose (A.singleColMatrix c), transpose_singleColMatrix,
    spectralNorm_singleRowMatrix_eq, colL2Norm_def]

/-- The Euclidean norm of the zeroed row `r` vanishes. -/
@[simp] theorem rowL2Norm_zeroOutRow_eq_zero [DecidableEq m] [Fintype n] (A : Matrix m n ℝ)
    (r : m) : (A.zeroOutRow r).rowL2Norm r = 0 := by
  simp [rowL2Norm_def]

/-- Rows other than `r` retain their Euclidean norms under `zeroOutRow r`. -/
theorem rowL2Norm_zeroOutRow_of_ne [DecidableEq m] [Fintype n] (A : Matrix m n ℝ) (r : m)
    {i : m} (hir : i ≠ r) : (A.zeroOutRow r).rowL2Norm i = A.rowL2Norm i := by
  simp [rowL2Norm_def, hir]

/-- Zeroing row `r` does not increase any Euclidean row norm. -/
theorem rowL2Norm_zeroOutRow_le [DecidableEq m] [Fintype n] (A : Matrix m n ℝ) (r i : m) :
    (A.zeroOutRow r).rowL2Norm i ≤ A.rowL2Norm i := by
  by_cases hi : i = r
  · subst hi; simp [rowL2Norm_nonneg]
  · rw [rowL2Norm_zeroOutRow_of_ne A r hi]

/-- Zeroing column `c` does not increase any Euclidean row norm. -/
theorem rowL2Norm_zeroOutCol_le [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (c : n) (i : m) :
    (A.zeroOutCol c).rowL2Norm i ≤ A.rowL2Norm i := by
  rw [rowL2Norm_def, rowL2Norm_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hj : j = c
  · subst hj; simp [sq_nonneg]
  · simp [hj]

/-- The Euclidean norm of the zeroed column `c` vanishes. -/
@[simp] theorem colL2Norm_zeroOutCol_eq_zero [Fintype m] [DecidableEq n] (A : Matrix m n ℝ)
    (c : n) : (A.zeroOutCol c).colL2Norm c = 0 := by
  rw [colL2Norm_def, transpose_zeroOutCol]
  exact rowL2Norm_zeroOutRow_eq_zero Aᵀ c

/-- Columns other than `c` retain their Euclidean norms under `zeroOutCol c`. -/
theorem colL2Norm_zeroOutCol_of_ne [Fintype m] [DecidableEq n] (A : Matrix m n ℝ) (c : n)
    {j : n} (hjc : j ≠ c) : (A.zeroOutCol c).colL2Norm j = A.colL2Norm j := by
  rw [colL2Norm_def, colL2Norm_def, transpose_zeroOutCol]
  exact rowL2Norm_zeroOutRow_of_ne Aᵀ c hjc

/-- Zeroing column `c` does not increase any Euclidean column norm. -/
theorem colL2Norm_zeroOutCol_le [Fintype m] [DecidableEq n] (A : Matrix m n ℝ) (c j : n) :
    (A.zeroOutCol c).colL2Norm j ≤ A.colL2Norm j := by
  rw [colL2Norm_def, colL2Norm_def, transpose_zeroOutCol]
  exact Aᵀ.rowL2Norm_zeroOutRow_le c j

/-- Zeroing row `r` does not increase any Euclidean column norm. -/
theorem colL2Norm_zeroOutRow_le [Fintype m] [DecidableEq m] (A : Matrix m n ℝ) (r : m) (j : n) :
    (A.zeroOutRow r).colL2Norm j ≤ A.colL2Norm j := by
  rw [colL2Norm_def, colL2Norm_def, transpose_zeroOutRow]
  exact Aᵀ.rowL2Norm_zeroOutCol_le r j

/-- Zeroing a row does not increase `maxRowEuclideanNorm`. -/
theorem maxRowEuclideanNorm_zeroOutRow_le [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) (r : m) : (A.zeroOutRow r).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm :=
  (maxRowEuclideanNorm_le_iff_rowL2Norm _ A.maxRowEuclideanNorm_nonneg).mpr fun i ↦
    (A.rowL2Norm_zeroOutRow_le r i).trans (A.rowL2Norm_le_maxRowEuclideanNorm i)

/-- Zeroing a column does not increase `maxRowEuclideanNorm`. -/
theorem maxRowEuclideanNorm_zeroOutCol_le [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (c : n) : (A.zeroOutCol c).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm :=
  (maxRowEuclideanNorm_le_iff_rowL2Norm _ A.maxRowEuclideanNorm_nonneg).mpr fun i ↦
    (A.rowL2Norm_zeroOutCol_le c i).trans (A.rowL2Norm_le_maxRowEuclideanNorm i)

/-- Zeroing a row does not increase `maxColEuclideanNorm`. -/
theorem maxColEuclideanNorm_zeroOutRow_le [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) (r : m) : (A.zeroOutRow r).maxColEuclideanNorm ≤ A.maxColEuclideanNorm :=
  (maxColEuclideanNorm_le_iff_colL2Norm _ A.maxColEuclideanNorm_nonneg).mpr fun j ↦
    (A.colL2Norm_zeroOutRow_le r j).trans (A.colL2Norm_le_maxColEuclideanNorm j)

/-- Zeroing a column does not increase `maxColEuclideanNorm`. -/
theorem maxColEuclideanNorm_zeroOutCol_le [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (c : n) : (A.zeroOutCol c).maxColEuclideanNorm ≤ A.maxColEuclideanNorm :=
  (maxColEuclideanNorm_le_iff_colL2Norm _ A.maxColEuclideanNorm_nonneg).mpr fun j ↦
    (A.colL2Norm_zeroOutCol_le c j).trans (A.colL2Norm_le_maxColEuclideanNorm j)

end SliceNorms

end SliceOperators

/-! ### 4. Interaction between hollowing, Gram matrices, and leave-one-out slices -/

section HollowLeaveOneOut

section HollowSliceComm

variable {n R : Type*} [Zero R] [DecidableEq n]

/-- Hollowing commutes with zeroing row `r`. -/
theorem hollow_zeroOutRow (A : Matrix n n R) (r : n) :
    (A.zeroOutRow r).hollow = A.hollow.zeroOutRow r := by
  ext i j; simp only [hollow_apply, zeroOutRow_apply]; split_ifs <;> rfl

/-- Hollowing commutes with zeroing column `c`. -/
theorem hollow_zeroOutCol (A : Matrix n n R) (c : n) :
    (A.zeroOutCol c).hollow = A.hollow.zeroOutCol c := by
  ext i j; simp only [hollow_apply, zeroOutCol_apply]; split_ifs <;> rfl

/-- Hollowing commutes with isolating row `r`. -/
theorem hollow_singleRowMatrix (A : Matrix n n R) (r : n) :
    (A.singleRowMatrix r).hollow = A.hollow.singleRowMatrix r := by
  ext i j; simp only [hollow_apply, singleRowMatrix_apply]; split_ifs <;> rfl

/-- Hollowing commutes with isolating column `c`. -/
theorem hollow_singleColMatrix (A : Matrix n n R) (c : n) :
    (A.singleColMatrix c).hollow = A.hollow.singleColMatrix c := by
  ext i j; simp only [hollow_apply, singleColMatrix_apply]; split_ifs <;> rfl

/-- Taking the diagonal part commutes with zeroing row `r`. -/
theorem diagPart_zeroOutRow (A : Matrix n n R) (r : n) :
    (A.zeroOutRow r).diagPart = A.diagPart.zeroOutRow r := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rcases eq_or_ne i r with rfl | hir
    · simp
    · simp [hir]
  · rcases eq_or_ne i r with rfl | hir
    · simp [hij]
    · simp [hij, hir]

/-- Taking the diagonal part commutes with zeroing column `c`. -/
theorem diagPart_zeroOutCol (A : Matrix n n R) (c : n) :
    (A.zeroOutCol c).diagPart = A.diagPart.zeroOutCol c := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rcases eq_or_ne i c with rfl | hjc
    · simp
    · simp [hjc]
  · rcases eq_or_ne j c with rfl | hjc
    · simp [hij]
    · simp [hij, hjc]

end HollowSliceComm

section GramLeaveOneOut

variable {m n : Type*} [Fintype n]

/-- Leaving out row `r` in `A * Aᵀ` zeroes row `r` and column `r` of `A * Aᵀ`. -/
theorem zeroOutRow_mul_transpose_zeroOutRow_eq {R : Type*} [DecidableEq m]
    [NonUnitalNonAssocSemiring R] (A : Matrix m n R) (r : m) :
    A.zeroOutRow r * (A.zeroOutRow r)ᵀ = ((A * Aᵀ).zeroOutRow r).zeroOutCol r := by
  ext i j
  rcases eq_or_ne i r with rfl | hi
  · rcases eq_or_ne j i with rfl | hj
    · simp [Matrix.mul_apply]
    · simp [Matrix.mul_apply, hj]
  · rcases eq_or_ne j r with rfl | hj
    · simp [Matrix.mul_apply]
    · simp [Matrix.mul_apply, hi, hj]

/-- Diagonal part of the leave-one-out Gram matrix `A.zeroOutRow r * (A.zeroOutRow r)ᵀ`. -/
theorem diagPart_zeroOutRow_mul_transpose {R : Type*} [DecidableEq m]
    [NonUnitalNonAssocSemiring R] (A : Matrix m n R) (r : m) :
    (A.zeroOutRow r * (A.zeroOutRow r)ᵀ).diagPart = (A * Aᵀ).diagPart.zeroOutRow r := by
  rw [zeroOutRow_mul_transpose_zeroOutRow_eq, diagPart_zeroOutCol, diagPart_zeroOutRow]
  ext i j
  rcases eq_or_ne j r with rfl | hjr
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  · simp [hjr]

/-- Hollowing the leave-one-out Gram matrix `A.zeroOutRow r * (A.zeroOutRow r)ᵀ` zeroes row `r`
and column `r` of `(A * Aᵀ).hollow`. -/
theorem hollow_zeroOutRow_mul_transpose_eq {R : Type*} [DecidableEq m]
    [NonUnitalNonAssocSemiring R] (A : Matrix m n R) (r : m) :
    (A.zeroOutRow r * (A.zeroOutRow r)ᵀ).hollow = ((A * Aᵀ).hollow.zeroOutRow r).zeroOutCol r := by
  rw [zeroOutRow_mul_transpose_zeroOutRow_eq, hollow_zeroOutCol, hollow_zeroOutRow]

/-- Row `r` of `(A * Aᵀ).hollow` equals `A.singleRowMatrix r * (A.zeroOutRow r)ᵀ`. -/
theorem singleRowMatrix_hollow_mul_transpose_eq {R : Type*} [DecidableEq m]
    [NonUnitalNonAssocSemiring R] (A : Matrix m n R) (r : m) :
    (A * Aᵀ).hollow.singleRowMatrix r = A.singleRowMatrix r * (A.zeroOutRow r)ᵀ := by
  ext i j
  rcases eq_or_ne i r with rfl | hi
  · rcases eq_or_ne j i with rfl | hj
    · simp [Matrix.mul_apply]
    · simp [Matrix.mul_apply, hj, Ne.symm hj]
  · simp [Matrix.mul_apply, hi]

/-- Exact leave-one-out decomposition of the hollow Gram difference:
`(A * Aᵀ).hollow - (A.zeroOutRow r * (A.zeroOutRow r)ᵀ).hollow` isolates row `r` and column `r`
of `(A * Aᵀ).hollow`. -/
theorem hollow_mul_transpose_sub_zeroOutRow {R : Type*} [DecidableEq m] [Ring R]
    (A : Matrix m n R) (r : m) :
    (A * Aᵀ).hollow - (A.zeroOutRow r * (A.zeroOutRow r)ᵀ).hollow =
      (A * Aᵀ).hollow.singleRowMatrix r + (A * Aᵀ).hollow.singleColMatrix r := by
  rw [hollow_zeroOutRow_mul_transpose_eq]
  ext i j
  rcases eq_or_ne i r with rfl | hi
  · rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  · rcases eq_or_ne j r with rfl | hj
    · simp [hi]
    · simp [hi, hj]

end GramLeaveOneOut

private theorem spectralNorm_singleRow_add_singleCol_eq {m : Type*} [Fintype m] [DecidableEq m]
    {r : m} {M : Matrix m m ℝ} (hMsym : M.IsSymm) (hMrr : M r r = 0) :
    spectralNorm (M.singleRowMatrix r + M.singleColMatrix r) = M.rowL2Norm r := by
  let N : Matrix m m ℝ := M.singleRowMatrix r + M.singleColMatrix r
  have hN_apply (i j : m) :
      N i j = if i = r then M r j else if j = r then M r i else 0 := by
    by_cases hi : i = r <;> by_cases hj : j = r
    · subst hi; subst hj; simp [N, hMrr]
    · simp [N, hi, hj]
    · have hMir : M i r = M r i := (congrFun (congrFun hMsym i) r).symm
      simp [N, hi, hj, hMir]
    · simp [N, hi, hj]
  refine le_antisymm ?_ ?_
  · refine (spectralNorm_le_iff (M.rowL2Norm_nonneg r)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (M.rowL2Norm_nonneg r) (norm_nonneg x))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsplit : (∑ i : m, ‖(N.toEuclideanLin x).ofLp i‖ ^ 2) =
        ((N.toEuclideanLin x).ofLp r) ^ 2 +
          ∑ i ∈ Finset.univ.erase r, ((N.toEuclideanLin x).ofLp i) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      simp [Real.norm_eq_abs, sq_abs]
    have hxsplit : (∑ j : m, ‖x.ofLp j‖ ^ 2) =
        x.ofLp r ^ 2 + ∑ j ∈ Finset.univ.erase r, x.ofLp j ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      simp [Real.norm_eq_abs, sq_abs]
    have hrowr : (N.toEuclideanLin x).ofLp r =
        ∑ j ∈ Finset.univ.erase r, M r j * x.ofLp j := by
      simp only [toEuclideanLin_coord, Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      simp only [hN_apply, ↓reduceIte, hMrr, zero_mul, zero_add]
    have hrowi (i : m) (hi : i ∈ Finset.univ.erase r) :
        ((N.toEuclideanLin x).ofLp i) ^ 2 = M r i ^ 2 * x.ofLp r ^ 2 := by
      have hir : i ≠ r := (Finset.mem_erase.mp hi).1
      simp only [toEuclideanLin_coord, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single r]
      · simp [hN_apply, hir, mul_pow]
      · intro j _ hjr; simp [hN_apply, hir, hjr]
      · exact fun h ↦ absurd (Finset.mem_univ r) h
    have hMsq : (∑ j ∈ Finset.univ.erase r, M r j ^ 2) = M.rowL2Norm r ^ 2 := by
      rw [rowL2Norm_sq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), hMrr]
      ring
    have h1 : ((N.toEuclideanLin x).ofLp r) ^ 2 ≤
        M.rowL2Norm r ^ 2 * ∑ j ∈ Finset.univ.erase r, x.ofLp j ^ 2 := by
      rw [hrowr, ← hMsq]
      exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase r) (fun j ↦ M r j) (fun j ↦ x.ofLp j)
    have h2 : (∑ i ∈ Finset.univ.erase r, ((N.toEuclideanLin x).ofLp i) ^ 2) =
        M.rowL2Norm r ^ 2 * x.ofLp r ^ 2 := by
      rw [Finset.sum_congr rfl hrowi, ← Finset.sum_mul, hMsq]
    rw [hsplit, hxsplit]
    linarith
  · let e : EuclideanSpace ℝ m := WithLp.toLp 2 (Pi.single r (1 : ℝ))
    have he : ‖e‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e, Pi.single_apply]
    have hNe : ‖N.toEuclideanLin e‖ = M.rowL2Norm r := by
      refine (sq_eq_sq₀ (norm_nonneg _) (M.rowL2Norm_nonneg r)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, rowL2Norm_sq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [toEuclideanLin_coord, Matrix.mulVec, dotProduct, e, Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_eq_single r]
      · rw [Pi.single_eq_same, mul_one]
        by_cases hi : i = r
        · subst hi; simp [hN_apply, hMrr]
        · simp [hN_apply, hi]
      · intro j _ hjr; simp [hjr]
      · exact fun h ↦ absurd (Finset.mem_univ r) h
    simpa only [hNe, he, mul_one] using norm_toEuclideanLin_le_spectralNorm N e

/-- Exact spectral norm of the leave-one-out hollow Gram perturbation:
`spectralNorm ((A * Aᵀ).hollow - (A.zeroOutRow r * (A.zeroOutRow r)ᵀ).hollow)` equals
`(A * Aᵀ).hollow.rowL2Norm r`. -/
theorem spectralNorm_hollow_mul_transpose_sub_zeroOutRow_eq {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix m n ℝ) (r : m) :
    spectralNorm ((A * Aᵀ).hollow - (A.zeroOutRow r * (A.zeroOutRow r)ᵀ).hollow) =
      (A * Aᵀ).hollow.rowL2Norm r := by
  rw [hollow_mul_transpose_sub_zeroOutRow]
  have hsym : (A * Aᵀ).hollow.IsSymm := by
    apply IsSymm.hollow
    ext i j; simp [Matrix.mul_apply, mul_comm]
  exact spectralNorm_singleRow_add_singleCol_eq hsym (hollow_apply_diag _ r)

/-- Sharp leave-one-out hollow Gram perturbation bound in terms of `A.zeroOutRow r`:
`spectralNorm ((A.zeroOutRow r * (A.zeroOutRow r)ᵀ).hollow - (A * Aᵀ).hollow) ≤
A.rowL2Norm r * spectralNorm (A.zeroOutRow r)`. -/
theorem spectralNorm_hollow_mul_transpose_zeroOutRow_sub_le_zeroOutRow {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (r : m) :
    spectralNorm ((A.zeroOutRow r * (A.zeroOutRow r)ᵀ).hollow - (A * Aᵀ).hollow) ≤
      A.rowL2Norm r * spectralNorm (A.zeroOutRow r) := by
  rw [spectralNorm_sub_rev, spectralNorm_hollow_mul_transpose_sub_zeroOutRow_eq,
    ← spectralNorm_singleRowMatrix_eq _ r, singleRowMatrix_hollow_mul_transpose_eq]
  exact (spectralNorm_mul_le _ _).trans_eq <| by
    rw [spectralNorm_singleRowMatrix_eq, spectralNorm_transpose]

/-- Leave-one-out hollow Gram perturbation bound:
`spectralNorm ((A.zeroOutRow r * (A.zeroOutRow r)ᵀ).hollow - (A * Aᵀ).hollow) ≤
A.rowL2Norm r * spectralNorm A`. -/
theorem spectralNorm_hollow_mul_transpose_zeroOutRow_sub_le {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (r : m) :
    spectralNorm ((A.zeroOutRow r * (A.zeroOutRow r)ᵀ).hollow - (A * Aᵀ).hollow) ≤
      A.rowL2Norm r * spectralNorm A :=
  (spectralNorm_hollow_mul_transpose_zeroOutRow_sub_le_zeroOutRow A r).trans
    (mul_le_mul_of_nonneg_left (spectralNorm_zeroOutRow_le A r) (A.rowL2Norm_nonneg r))

end HollowLeaveOneOut

/-! ### 5. Householder sharpness and leave-one-out contraction witnesses -/

section Witnesses

private noncomputable def householderAllOnes (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  1 - ((2 : ℝ) / k) • Matrix.of fun _ _ ↦ 1

private theorem householderAllOnes_isSymm (k : ℕ) : (householderAllOnes k).IsSymm := by
  ext i j; simp [householderAllOnes, Matrix.one_apply, eq_comm]

private theorem allOnes_mul_allOnes (k : ℕ) :
    (Matrix.of fun (_ _ : Fin k) ↦ (1 : ℝ)) * (Matrix.of fun _ _ ↦ 1) =
      (k : ℝ) • Matrix.of fun _ _ ↦ 1 := by
  ext i j; simp [Matrix.mul_apply]

private theorem spectralNorm_householderAllOnes {k : ℕ} (hk : 1 ≤ k) :
    spectralNorm (householderAllOnes k) = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hsq : (householderAllOnes k)ᵀ * householderAllOnes k = 1 := by
    rw [householderAllOnes_isSymm k]
    simp only [householderAllOnes, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_smul, allOnes_mul_allOnes]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    field_simp [hk0]; ring
  have hn : spectralNorm (householderAllOnes k) ^ 2 = 1 := by
    rw [← spectralNorm_transpose_mul_self, hsq]
    let i0 : Fin k := ⟨0, hk⟩
    refine le_antisymm ?_ ?_
    · open scoped Matrix.Norms.L2Operator in
      rw [spectralNorm_eq_l2OpNorm]; exact Matrix.l2_opNorm_one_le
    · let e : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Pi.single i0 (1 : ℝ))
      have he : ‖e‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e, Pi.single_apply]
      have h1e : (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin e = e := by
        ext i; exact congrFun (Matrix.one_mulVec e.ofLp) i
      simpa only [h1e, he, mul_one] using
        norm_toEuclideanLin_le_spectralNorm (1 : Matrix (Fin k) (Fin k) ℝ) e
  have hpos : 0 ≤ spectralNorm (householderAllOnes k) := spectralNorm_nonneg _
  nlinarith

private theorem spectralNorm_hollow_householderAllOnes {k : ℕ} (hk : 2 ≤ k) :
    spectralNorm (householderAllOnes k).hollow = 2 - 2 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hbound : 2 / (k : ℝ) ≤ 2 - 2 / (k : ℝ) := by
    have : 2 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk2
    linarith
  have hP_nonneg : 0 ≤ 2 - 2 / (k : ℝ) := by linarith [div_pos zero_lt_two hk_pos]
  let J : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun _ _ ↦ 1
  let P : Matrix (Fin k) (Fin k) ℝ := (k : ℝ)⁻¹ • J
  let Q : Matrix (Fin k) (Fin k) ℝ := 1 - P
  have hhollow : (householderAllOnes k).hollow =
      (2 / (k : ℝ)) • Q - (2 - 2 / (k : ℝ)) • P := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [hollow_apply_diag, Matrix.sub_apply, Matrix.smul_apply, Q, P, J,
        Matrix.one_apply_eq, Matrix.of_apply, smul_eq_mul]
      field_simp [hk_ne]; ring
    · simp only [hollow_apply_of_ne _ hij, householderAllOnes, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply_ne hij, Q, P, J, Matrix.of_apply, smul_eq_mul]
      field_simp [hk_ne]; ring
  have hPT : Pᵀ = P := by ext i j; simp [P, J]
  have hQT : Qᵀ = Q := by ext i j; simp [Q, P, J, Matrix.one_apply, eq_comm]
  have hPP : P * P = P := by
    simp only [P, smul_mul_assoc, mul_smul_comm, smul_smul, allOnes_mul_allOnes, J]
    ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    field_simp [hk_ne]
  have hQP : Q * P = 0 := by simp [Q, sub_mul, one_mul, hPP]
  have hQQ : Q * Q = Q := by
    simp only [Q, mul_sub, sub_mul, one_mul, mul_one, hPP]
    ext i j; simp
  have horth (x : EuclideanSpace ℝ (Fin k)) :
      ⟪Q.toEuclideanLin x, P.toEuclideanLin x⟫_ℝ = 0 := by
    have hconj : Qᵀ = Qᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    have hmul : (Qᵀ * P).toEuclideanLin x = Qᵀ.toEuclideanLin (P.toEuclideanLin x) := by
      ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp Qᵀ P) i).symm
    have hadj : ⟪Q.toEuclideanLin x, P.toEuclideanLin x⟫_ℝ =
        ⟪x, Qᵀ.toEuclideanLin (P.toEuclideanLin x)⟫_ℝ := by
      rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    rw [hadj, ← hmul, hQT, hQP, map_zero, LinearMap.zero_apply, inner_zero_right]
  have hsplit_vec (x : EuclideanSpace ℝ (Fin k)) :
      Q.toEuclideanLin x + P.toEuclideanLin x = x := by
    rw [show Q = 1 - P from rfl, map_sub, LinearMap.sub_apply, sub_add_cancel]
    ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i
  have hx_sq (x : EuclideanSpace ℝ (Fin k)) :
      ‖x‖ ^ 2 = ‖Q.toEuclideanLin x‖ ^ 2 + ‖P.toEuclideanLin x‖ ^ 2 := by
    have horth' : ⟪P.toEuclideanLin x, Q.toEuclideanLin x⟫_ℝ = 0 := by
      rw [real_inner_comm, horth x]
    conv_lhs => rw [← hsplit_vec x]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      horth x, horth', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  refine le_antisymm ?_ ?_
  · refine (spectralNorm_le_iff hP_nonneg).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hP_nonneg (norm_nonneg x))).mp ?_
    have haction : (householderAllOnes k).hollow.toEuclideanLin x =
        (2 / (k : ℝ)) • Q.toEuclideanLin x - (2 - 2 / (k : ℝ)) • P.toEuclideanLin x := by
      rw [hhollow]; ext i; simp [toEuclideanLin_coord, Matrix.mulVec, dotProduct]
    have hnorm_sq : ‖(householderAllOnes k).hollow.toEuclideanLin x‖ ^ 2 =
        (2 / (k : ℝ)) ^ 2 * ‖Q.toEuclideanLin x‖ ^ 2 +
          (2 - 2 / (k : ℝ)) ^ 2 * ‖P.toEuclideanLin x‖ ^ 2 := by
      have horth' : ⟪P.toEuclideanLin x, Q.toEuclideanLin x⟫_ℝ = 0 := by
        rw [real_inner_comm, horth x]
      rw [haction, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        horth x, horth', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      ring
    have hcoeff_sq : (2 / (k : ℝ)) ^ 2 ≤ (2 - 2 / (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbound 2
    rw [hnorm_sq, mul_pow, hx_sq x]
    nlinarith [sq_nonneg ‖Q.toEuclideanLin x‖]
  · let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hu_sq : ‖u‖ ^ 2 = k := by
      rw [EuclideanSpace.norm_sq_eq]; simp [u]
    have hu_pos : 0 < ‖u‖ :=
      lt_of_le_of_ne (norm_nonneg u) (fun h ↦ by rw [← h, zero_pow two_ne_zero] at hu_sq; linarith)
    have hHu : (householderAllOnes k).hollow.toEuclideanLin u =
        -(2 - 2 / (k : ℝ)) • u := by
      ext i
      rw [PiLp.smul_apply, toEuclideanLin_coord, Matrix.mulVec, dotProduct]
      have hsum : (∑ j : Fin k, (householderAllOnes k).hollow i j * u.ofLp j) =
          ∑ j ∈ Finset.univ.erase i, (-(2 / (k : ℝ))) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [hollow_apply_diag, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [householderAllOnes, hij, u]
      rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k),
        Nat.cast_one]
      simp only [u, smul_eq_mul]
      field_simp [hk_ne]
    have hnorm : ‖(householderAllOnes k).hollow.toEuclideanLin u‖ =
        (2 - 2 / (k : ℝ)) * ‖u‖ := by
      rw [hHu, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hP_nonneg]
    have hle := norm_toEuclideanLin_le_spectralNorm (householderAllOnes k).hollow u
    rw [hnorm] at hle
    exact le_of_mul_le_mul_right hle hu_pos

/-- Sharp `Fin 3` Householder witness where `spectralNorm A = 1 < 4 / 3 = spectralNorm A.hollow`
(attaining the exact `3 × 3` ratio `2 - 2 / 3 = 4 / 3`). -/
theorem exists_fin_three_spectralNorm_lt_spectralNorm_hollow :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsSymm ∧ spectralNorm A = 1 ∧ spectralNorm A.hollow = 4 / 3 ∧
        spectralNorm A < spectralNorm A.hollow := by
  refine ⟨householderAllOnes 3, householderAllOnes_isSymm 3,
    spectralNorm_householderAllOnes (by decide), ?_, ?_⟩
  · rw [spectralNorm_hollow_householderAllOnes (by decide)]; norm_num
  · rw [spectralNorm_householderAllOnes (by decide),
      spectralNorm_hollow_householderAllOnes (by decide)]
    norm_num

/-- `Fin 6` Householder witness where `spectralNorm A = 1 < 5 / 3 = spectralNorm A.hollow`
(attaining the ratio `2 - 2 / 6 = 5 / 3`). -/
theorem exists_fin_six_spectralNorm_lt_spectralNorm_hollow :
    ∃ A : Matrix (Fin 6) (Fin 6) ℝ,
      A.IsSymm ∧ spectralNorm A = 1 ∧ spectralNorm A.hollow = 5 / 3 ∧
        spectralNorm A < spectralNorm A.hollow := by
  refine ⟨householderAllOnes 6, householderAllOnes_isSymm 6,
    spectralNorm_householderAllOnes (by decide), ?_, ?_⟩
  · rw [spectralNorm_hollow_householderAllOnes (by decide)]; norm_num
  · rw [spectralNorm_householderAllOnes (by decide),
      spectralNorm_hollow_householderAllOnes (by decide)]
    norm_num

/-- Nontrivial `Fin 2` witness demonstrating strict contraction under `zeroOutRow` and
`zeroOutCol` together with exact single-slice norm and nonzero leave-one-out hollow Gram
perturbation. -/
theorem exists_zeroOutRow_zeroOutCol_strict_contraction :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      spectralNorm A = 3 ∧
      spectralNorm (A.zeroOutRow 0) = Real.sqrt 5 ∧
      spectralNorm (A.zeroOutCol 0) = Real.sqrt 5 ∧
      0 < spectralNorm (A.zeroOutRow 0) ∧
      spectralNorm (A.zeroOutRow 0) < spectralNorm A ∧
      spectralNorm ((A * Aᵀ).hollow - (A.zeroOutRow 0 * (A.zeroOutRow 0)ᵀ).hollow) = 4 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1
  have hA : spectralNorm A = 3 := by
    refine le_antisymm ?_ ?_
    · refine (spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [toEuclideanLin_coord, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A,
        Matrix.of_apply, Real.norm_eq_abs, sq_abs]
      norm_num
      nlinarith [sq_nonneg (x.ofLp 0 - x.ofLp 1)]
    · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
      have hv : ‖v‖ = Real.sqrt 2 := by
        rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; norm_num [v]
      have hAv : ‖A.toEuclideanLin v‖ = 3 * Real.sqrt 2 := by
        refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num)]
        simp only [toEuclideanLin_coord, A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Real.norm_eq_abs, sq_abs]
        norm_num
      have hle := norm_toEuclideanLin_le_spectralNorm A v
      rw [hAv, hv] at hle
      exact le_of_mul_le_mul_right hle (Real.sqrt_pos.mpr (by norm_num))
  have hrow_eq : A.zeroOutRow 0 = A.singleRowMatrix 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hcol_eq : A.zeroOutCol 0 = A.singleColMatrix 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hrow1 : A.rowL2Norm 1 = Real.sqrt 5 := by
    rw [rowL2Norm_def, Fin.sum_univ_two]; norm_num [A]
  have hcol1 : A.colL2Norm 1 = Real.sqrt 5 := by
    rw [colL2Norm_def, rowL2Norm_def, Fin.sum_univ_two]; norm_num [A]
  have hzrow : spectralNorm (A.zeroOutRow 0) = Real.sqrt 5 := by
    rw [hrow_eq, spectralNorm_singleRowMatrix_eq, hrow1]
  have hzcol : spectralNorm (A.zeroOutCol 0) = Real.sqrt 5 := by
    rw [hcol_eq, spectralNorm_singleColMatrix_eq, hcol1]
  have hpos : 0 < spectralNorm (A.zeroOutRow 0) := by
    rw [hzrow]; exact Real.sqrt_pos.mpr (by norm_num)
  have hlt : spectralNorm (A.zeroOutRow 0) < spectralNorm A := by
    rw [hzrow, hA, Real.sqrt_lt' (by norm_num)]; norm_num
  have hgram :
      spectralNorm ((A * Aᵀ).hollow - (A.zeroOutRow 0 * (A.zeroOutRow 0)ᵀ).hollow) = 4 := by
    rw [spectralNorm_hollow_mul_transpose_sub_zeroOutRow_eq, rowL2Norm_def, Fin.sum_univ_two]
    have h00 : (A * Aᵀ).hollow 0 0 = 0 := hollow_apply_diag _ 0
    have h01 : (A * Aᵀ).hollow 0 1 = 4 := by
      rw [hollow_apply_of_ne _ (by decide), Matrix.mul_apply, Fin.sum_univ_two]
      norm_num [A]
    rw [h00, h01, show (0 : ℝ) ^ 2 + 4 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨A, hA, hzrow, hzcol, hpos, hlt, hgram⟩

end Witnesses

end Matrix
