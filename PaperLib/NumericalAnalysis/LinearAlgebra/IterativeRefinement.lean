module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

/-!
# Stationary and Mixed-Precision Iterative Refinement for Linear Systems

Algebraic, spectral, Euclidean-contraction, and three-precision perturbation theory of iterative
refinement (defect correction) for linear systems $A x = b$ with approximate solver $M$:

1. **Exact stationary iterative refinement**: residual `Matrix.iterRefineResidual` (bridged to
   `Matrix.linearResidual`), step `Matrix.iterRefineStep`, iterate `Matrix.iterRefineIter`,
   `Matrix.IsMatrixSplitting` / `Matrix.splittingStep` bridge, `Matrix.iterRefineErrorMat`
   ($I - M^{-1} A$) and $I - A M^{-1}$, intertwining, exact error/residual recurrences, one-step
   termination for $M = A$, and Schulz–Neumann zero-guess telescope sums.
2. **Euclidean contraction & spectral convergence**: norm contraction, automatic nonsingularity and
   inverse-norm bound under `IsUnit M` and $\|I - M^{-1} A\|_{2 \to 2} < 1$, geometric convergence,
   Wilkinson–Moler contraction under $\|A^{-1}\|_{2 \to 2} \|M - A\|_{2 \to 2} < 1 / 2$, and
   spectral-radius convergence equivalence over $\mathbb{C}$.
3. **Perturbed / three-precision iterative refinement**: `Matrix.perturbedIterRefineStep`,
   `Matrix.perturbedIterRefineIter`, and `Matrix.IsPerturbedIterRefineSeq` with perturbations
   $(\Delta r_k, \Delta h_k, \Delta x_k)$, Duhamel convolution formulas, $(1 - \rho^k) / (1 - \rho)$
   and $1 / (1 - \rho)$ accuracy bounds, three-precision stage bounds, and eventual accuracy entry.
4. **Dimension-$2$ witnesses**: contractive convergent vs. ill-preconditioned divergent $2 \times 2$
   real systems, `Matrix.IsPerturbedIterRefineSeq` witnesses, and sharp Duhamel plateau attainment.

## Main declarations

- `Matrix.iterRefineResidual`, `Matrix.iterRefineStep`, `Matrix.iterRefineIter`,
  `Matrix.iterRefineErrorMat`, `Matrix.isMatrixSplitting_sub_self`,
  `Matrix.iterRefineStep_eq_splittingStep`, `Matrix.iterRefineIter_eq_splittingStep_iterate`,
  `Matrix.mul_iterRefineErrorMat_pow`, `Matrix.iterRefineIter_sub_inv_mulVec`,
  `Matrix.sub_mulVec_iterRefineIter`, `Matrix.iterRefineIter_self_matrix`,
  `Matrix.iterRefineIter_zero_init_eq_sum_mulVec`, `Matrix.iterRefineIter_zero_init_eq_sum_mul_inv`,
  `Matrix.sum_iterRefineErrorMat_pow_mul_inv_mul`.
- `Matrix.norm_toLp_iterRefineIter_sub_inv_mulVec_le`,
  `Matrix.isUnit_of_isUnit_of_norm_iterRefineErrorMat_lt_one`,
  `Matrix.norm_inv_le_of_isUnit_of_norm_iterRefineErrorMat_lt_one`,
  `Matrix.tendsto_iterRefineIter_of_isUnit_left_of_norm_lt_one`,
  `Matrix.tendsto_iterRefineIter_of_isUnit_right_of_norm_lt_one`,
  `Matrix.isUnit_and_norm_iterRefineErrorMat_lt_one_of_norm_inv_mul_lt`,
  `Matrix.spectrum_iterRefineErrorMat_eq_one_sub_mul_inv`,
  `Matrix.spectralRadius_iterRefineErrorMat_eq_one_sub_mul_inv`,
  `Matrix.forall_tendsto_iterRefineIter_iff_spectralRadius_lt_one`.
- `Matrix.perturbedIterRefineStep`, `Matrix.perturbedIterRefineIter`,
  `Matrix.IsPerturbedIterRefineSeq`, `Matrix.perturbedIterRefineIter_succ_sub_inv_mulVec`,
  `Matrix.perturbedIterRefineIter_sub_inv_mulVec_eq_add_sum`,
  `Matrix.norm_toLp_perturbedIterRefineIter_sub_inv_mulVec_le`,
  `Matrix.norm_toLp_perturbedIterRefineIter_sub_inv_mulVec_le_div`,
  `Matrix.norm_toLp_perturbedIterRefineIter_sub_inv_mulVec_le_three_prec`,
  `Matrix.eventually_norm_toLp_perturbedIterRefineIter_sub_inv_mulVec_lt`.
- `Matrix.exists_norm_iterRefineErrorMat_lt_one_and_tendsto_fin_two`,
  `Matrix.exists_one_lt_norm_iterRefineErrorMat_and_not_tendsto_fin_two`,
  `Matrix.exists_isPerturbedIterRefineSeq_fin_two`,
  `Matrix.exists_not_isPerturbedIterRefineSeq_fin_two`,
  `Matrix.exists_perturbedIterRefineIter_norm_eq_fin_two`.
-/

public section
open Filter
open scoped Topology
namespace Matrix

/-! ### 1. Exact stationary defect-correction / iterative refinement -/

section ResidualAlgebraic
variable {m n R : Type*} [Fintype n] [Ring R]
/-- Algebraic linear-system residual `b - A *ᵥ x` of `x : n → R` for `A *ᵥ x = b`. -/
def iterRefineResidual (A : Matrix m n R) (b : m → R) (x : n → R) : m → R := b - A *ᵥ x

theorem iterRefineResidual_def (A : Matrix m n R) (b : m → R) (x : n → R) :
    A.iterRefineResidual b x = b - A *ᵥ x := by rfl

@[simp, grind =] theorem iterRefineResidual_apply (A : Matrix m n R) (b : m → R) (x : n → R)
    (i : m) : A.iterRefineResidual b x i = b i - (A *ᵥ x) i := by rfl

@[simp, grind =] theorem iterRefineResidual_zero_right (A : Matrix m n R) (b : m → R) :
    A.iterRefineResidual b 0 = b := by simp [iterRefineResidual_def]

@[simp, grind =] theorem iterRefineResidual_zero_matrix (b : m → R) (x : n → R) :
    (0 : Matrix m n R).iterRefineResidual b x = b := by simp [iterRefineResidual_def]

@[simp, grind =] theorem iterRefineResidual_self (A : Matrix m n R) (x : n → R) :
    A.iterRefineResidual (A *ᵥ x) x = 0 := by rw [iterRefineResidual_def, sub_self]

@[simp, grind =] theorem iterRefineResidual_eq_zero_iff {A : Matrix m n R} {b : m → R}
    {x : n → R} : A.iterRefineResidual b x = 0 ↔ A *ᵥ x = b := by
  rw [iterRefineResidual_def, sub_eq_zero, eq_comm]
end ResidualAlgebraic

section ResidualEuclideanBridge
variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
/-- Coordinate bridge from `Matrix.linearResidual` to `Matrix.iterRefineResidual`. -/
theorem ofLp_linearResidual_eq_iterRefineResidual (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) :
    (A.linearResidual b x).ofLp = A.iterRefineResidual b.ofLp x.ofLp := by
  rw [ofLp_linearResidual, iterRefineResidual_def]

/-- Embedding `Matrix.iterRefineResidual` into `EuclideanSpace` yields `Matrix.linearResidual`. -/
theorem toLp_iterRefineResidual (A : Matrix m n 𝕜) (b : m → 𝕜) (x : n → 𝕜) :
    WithLp.toLp 2 (A.iterRefineResidual b x) =
      A.linearResidual (WithLp.toLp 2 b) (WithLp.toLp 2 x) := by
  rw [linearResidual_toLp, iterRefineResidual_def]
end ResidualEuclideanBridge

section StationaryRefinement
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
/-- One step `x ↦ x + M⁻¹ *ᵥ (b - A *ᵥ x)` of stationary iterative refinement for `A *ᵥ x = b`. -/
noncomputable def iterRefineStep (A M : Matrix I I R) (b x : I → R) : I → R :=
  x + M⁻¹ *ᵥ (b - A *ᵥ x)

theorem iterRefineStep_def (A M : Matrix I I R) (b x : I → R) :
    iterRefineStep A M b x = x + M⁻¹ *ᵥ (b - A *ᵥ x) := by rfl

@[simp, grind =] theorem iterRefineStep_apply (A M : Matrix I I R) (b x : I → R) (i : I) :
    iterRefineStep A M b x i = x i + (M⁻¹ *ᵥ (b - A *ᵥ x)) i := by rfl

@[simp, grind =] theorem iterRefineStep_zero_right (A M : Matrix I I R) (b : I → R) :
    iterRefineStep A M b 0 = M⁻¹ *ᵥ b := by simp [iterRefineStep_def]

@[simp, grind =] theorem iterRefineStep_self (A M : Matrix I I R) (x : I → R) :
    iterRefineStep A M (A *ᵥ x) x = x := by simp [iterRefineStep_def]

/-- The `k`-th stationary iterative refinement iterate `(iterRefineStep A M b)^[k] x₀`. -/
noncomputable def iterRefineIter (A M : Matrix I I R) (b x₀ : I → R) (k : ℕ) : I → R :=
  (iterRefineStep A M b)^[k] x₀

theorem iterRefineIter_def (A M : Matrix I I R) (b x₀ : I → R) (k : ℕ) :
    iterRefineIter A M b x₀ k = (iterRefineStep A M b)^[k] x₀ := by rfl

@[simp, grind =] theorem iterRefineIter_zero (A M : Matrix I I R) (b x₀ : I → R) :
    iterRefineIter A M b x₀ 0 = x₀ := by rfl

@[simp, grind =] theorem iterRefineIter_succ_apply (A M : Matrix I I R) (b x₀ : I → R) (k : ℕ) :
    iterRefineIter A M b x₀ (k + 1) = iterRefineStep A M b (iterRefineIter A M b x₀ k) := by
  rw [iterRefineIter_def, Function.iterate_succ_apply', ← iterRefineIter_def]

@[simp, grind =] theorem iterRefineIter_self (A M : Matrix I I R) (x : I → R) (k : ℕ) :
    iterRefineIter A M (A *ᵥ x) x k = x :=
  Function.iterate_fixed (iterRefineStep_self A M x) k

/-- The error propagation matrix `1 - M⁻¹ * A` of stationary iterative refinement. -/
noncomputable def iterRefineErrorMat (A M : Matrix I I R) : Matrix I I R := 1 - M⁻¹ * A

theorem iterRefineErrorMat_def (A M : Matrix I I R) : iterRefineErrorMat A M = 1 - M⁻¹ * A := by rfl

@[simp, grind =] theorem iterRefineErrorMat_apply (A M : Matrix I I R) (i j : I) :
    iterRefineErrorMat A M i j = (1 : Matrix I I R) i j - (M⁻¹ * A) i j := by rfl

@[simp, grind =] theorem iterRefineErrorMat_zero_left (M : Matrix I I R) :
    iterRefineErrorMat 0 M = 1 := by simp [iterRefineErrorMat_def]

@[simp, grind =] theorem iterRefineErrorMat_one_right (A : Matrix I I R) :
    iterRefineErrorMat A 1 = 1 - A := by simp [iterRefineErrorMat_def]

/-- Whenever `M` is a unit, `(M, M - A)` is a nonsingular matrix splitting of `A`. -/
theorem isMatrixSplitting_sub_self (A : Matrix I I R) {M : Matrix I I R} (hM : IsUnit M) :
    A.IsMatrixSplitting M (M - A) := by
  rw [isMatrixSplitting_iff]; exact ⟨hM, (sub_sub_cancel M A).symm⟩

/-- Every nonsingular matrix splitting `(M, N)` of `A` has iteration matrix
`iterRefineErrorMat A M`. -/
theorem IsMatrixSplitting.splittingIterMatrix_eq_iterRefineErrorMat {A M N : Matrix I I R}
    (h : A.IsMatrixSplitting M N) : splittingIterMatrix M N = iterRefineErrorMat A M := by
  rw [iterRefineErrorMat_def, ← one_sub_splittingIterMatrix h, sub_sub_cancel]

/-- When `M` is a unit, `splittingIterMatrix M (M - A)` equals `iterRefineErrorMat A M`. -/
theorem splittingIterMatrix_sub_self (A : Matrix I I R) {M : Matrix I I R} (hM : IsUnit M) :
    splittingIterMatrix M (M - A) = iterRefineErrorMat A M :=
  (isMatrixSplitting_sub_self A hM).splittingIterMatrix_eq_iterRefineErrorMat

/-- **Exact bridge from `iterRefineStep` to `splittingStep`** under `IsUnit M`. -/
theorem iterRefineStep_eq_splittingStep (A : Matrix I I R) {M : Matrix I I R} (hM : IsUnit M)
    (b x : I → R) : iterRefineStep A M b x = splittingStep M (M - A) b x := by
  have hMx : M⁻¹ *ᵥ (M *ᵥ x) = x := by
    rw [mulVec_mulVec, nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM), one_mulVec]
  rw [iterRefineStep_def, splittingStep_def, sub_mulVec, mulVec_add, mulVec_sub, mulVec_sub, hMx]
  abel

/-- **Exact bridge from `iterRefineIter` to `splittingStep` iterates** under `IsUnit M`. -/
theorem iterRefineIter_eq_splittingStep_iterate (A : Matrix I I R) {M : Matrix I I R}
    (hM : IsUnit M) (b x₀ : I → R) (k : ℕ) :
    iterRefineIter A M b x₀ k = (splittingStep M (M - A) b)^[k] x₀ := by
  rw [iterRefineIter_def, show iterRefineStep A M b = splittingStep M (M - A) b from
    funext fun x ↦ iterRefineStep_eq_splittingStep A hM b x]

/-- When `M` is a unit, fixed points of `iterRefineStep A M b` coincide with `A *ᵥ x = b`. -/
theorem iterRefineStep_fixed_iff {A M : Matrix I I R} (hM : IsUnit M) (b x : I → R) :
    iterRefineStep A M b x = x ↔ A *ᵥ x = b := by
  rw [iterRefineStep_eq_splittingStep A hM,
    splittingStep_fixed_iff (isMatrixSplitting_sub_self A hM)]

/-- Unconditional affine form `iterRefineStep A M b x = iterRefineErrorMat A M *ᵥ x + M⁻¹ *ᵥ b`. -/
theorem iterRefineStep_eq_iterRefineErrorMat_mulVec_add (A M : Matrix I I R) (b x : I → R) :
    iterRefineStep A M b x = iterRefineErrorMat A M *ᵥ x + M⁻¹ *ᵥ b := by
  rw [iterRefineStep_def, iterRefineErrorMat_def, sub_mulVec, one_mulVec, mulVec_sub,
    mulVec_mulVec]; abel

/-- **One-step intertwining** between `iterRefineErrorMat A M` and `1 - A * M⁻¹`. -/
theorem mul_iterRefineErrorMat (A M : Matrix I I R) :
    A * iterRefineErrorMat A M = (1 - A * M⁻¹) * A := by
  rw [iterRefineErrorMat_def, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc]

/-- **Power intertwining** `A * (iterRefineErrorMat A M) ^ k = (1 - A * M⁻¹) ^ k * A`. -/
theorem mul_iterRefineErrorMat_pow (A M : Matrix I I R) (k : ℕ) :
    A * (iterRefineErrorMat A M) ^ k = (1 - A * M⁻¹) ^ k * A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, mul_iterRefineErrorMat,
      ← Matrix.mul_assoc, ← pow_succ]

/-- Dual power intertwining `M⁻¹ * (1 - A * M⁻¹) ^ k = (iterRefineErrorMat A M) ^ k * M⁻¹`. -/
theorem inv_mul_one_sub_mul_inv_pow (A M : Matrix I I R) (k : ℕ) :
    M⁻¹ * (1 - A * M⁻¹) ^ k = (iterRefineErrorMat A M) ^ k * M⁻¹ := by
  have h1 : M⁻¹ * (1 - A * M⁻¹) = iterRefineErrorMat A M * M⁻¹ := by
    rw [iterRefineErrorMat_def, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← pow_succ]

/-- When `A` is a unit, `A` conjugates `iterRefineErrorMat A M` to `1 - A * M⁻¹`. -/
theorem conj_iterRefineErrorMat_of_isUnit_left {A : Matrix I I R} (hA : IsUnit A)
    (M : Matrix I I R) : A * iterRefineErrorMat A M * A⁻¹ = 1 - A * M⁻¹ := by
  rw [mul_iterRefineErrorMat, Matrix.mul_assoc, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA),
    Matrix.mul_one]

/-- When `M` is a unit, `M` conjugates `iterRefineErrorMat A M` to `1 - A * M⁻¹`. -/
theorem conj_iterRefineErrorMat_of_isUnit_right (A : Matrix I I R) {M : Matrix I I R}
    (hM : IsUnit M) : M * iterRefineErrorMat A M * M⁻¹ = 1 - A * M⁻¹ := by
  rw [iterRefineErrorMat_def, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM), ← Matrix.mul_assoc,
    mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM), Matrix.one_mul]

private lemma iterRefineStep_sub_of_mulVec_eq {A : Matrix I I R} (M : Matrix I I R)
    {b xstar : I → R} (hx : A *ᵥ xstar = b) (x : I → R) :
    iterRefineStep A M b x - xstar = iterRefineErrorMat A M *ᵥ (x - xstar) := by
  rw [iterRefineStep_def, ← hx, ← mulVec_sub, mulVec_mulVec (xstar - x) M⁻¹ A,
    iterRefineErrorMat_def, sub_mulVec, one_mulVec, mulVec_sub, mulVec_sub]; abel

/-- **$k$-step exact error recurrence** against any solution `A *ᵥ xstar = b`. -/
theorem iterRefineIter_sub_of_mulVec_eq {A : Matrix I I R} (M : Matrix I I R) {b xstar : I → R}
    (hx : A *ᵥ xstar = b) (x₀ : I → R) (k : ℕ) :
    iterRefineIter A M b x₀ k - xstar = (iterRefineErrorMat A M) ^ k *ᵥ (x₀ - xstar) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterRefineIter_succ_apply, iterRefineStep_sub_of_mulVec_eq M hx, ih, mulVec_mulVec,
      ← pow_succ']

/-- **Exact $k$-step error recurrence**: when `A` is a unit,
`iterRefineIter A M b x₀ k - A⁻¹ *ᵥ b = (iterRefineErrorMat A M) ^ k *ᵥ (x₀ - A⁻¹ *ᵥ b)`. -/
theorem iterRefineIter_sub_inv_mulVec {A : Matrix I I R} (hA : IsUnit A) (M : Matrix I I R)
    (b x₀ : I → R) (k : ℕ) :
    iterRefineIter A M b x₀ k - A⁻¹ *ᵥ b = (iterRefineErrorMat A M) ^ k *ᵥ (x₀ - A⁻¹ *ᵥ b) :=
  iterRefineIter_sub_of_mulVec_eq M
    (by rw [mulVec_mulVec, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]) x₀ k

/-- **Exact $k$-step residual recurrence**: unconditionally for all `A`, `M`, `b`, `x₀`, and `k`,
`b - A *ᵥ iterRefineIter A M b x₀ k = (1 - A * M⁻¹) ^ k *ᵥ (b - A *ᵥ x₀)`. -/
theorem sub_mulVec_iterRefineIter (A M : Matrix I I R) (b x₀ : I → R) (k : ℕ) :
    b - A *ᵥ iterRefineIter A M b x₀ k = (1 - A * M⁻¹) ^ k *ᵥ (b - A *ᵥ x₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set y := iterRefineIter A M b x₀ k
    rw [iterRefineIter_succ_apply, iterRefineStep_def, mulVec_add, mulVec_mulVec,
      show b - (A *ᵥ y + (A * M⁻¹) *ᵥ (b - A *ᵥ y)) = (1 - A * M⁻¹) *ᵥ (b - A *ᵥ y) by
        rw [sub_mulVec, one_mulVec]; abel,
      ih, mulVec_mulVec, ← pow_succ']

/-- **One-step exact termination (`M = A`)**: when `A` is a unit, `iterRefineStep A A b x =
A⁻¹ *ᵥ b` for every starting vector `x`. -/
theorem iterRefineStep_self_matrix {A : Matrix I I R} (hA : IsUnit A) (b x : I → R) :
    iterRefineStep A A b x = A⁻¹ *ᵥ b := by
  rw [iterRefineStep_eq_iterRefineErrorMat_mulVec_add, iterRefineErrorMat_def,
    nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA), sub_self, zero_mulVec, zero_add]

/-- **Exact termination for `1 ≤ k` (`M = A`)**: when `A` is a unit and `1 ≤ k`,
`iterRefineIter A A b x₀ k = A⁻¹ *ᵥ b`. -/
theorem iterRefineIter_self_matrix {A : Matrix I I R} (hA : IsUnit A) (b x₀ : I → R) {k : ℕ}
    (hk : 1 ≤ k) : iterRefineIter A A b x₀ k = A⁻¹ *ᵥ b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iterRefineIter_succ_apply, iterRefineStep_self_matrix hA]

/-- Unrolled affine expansion of `iterRefineIter` from an arbitrary initial guess `x₀`. -/
theorem iterRefineIter_eq_pow_mulVec_add_sum (A M : Matrix I I R) (b x₀ : I → R) (k : ℕ) :
    iterRefineIter A M b x₀ k = (iterRefineErrorMat A M) ^ k *ᵥ x₀ +
      ∑ i ∈ Finset.range k, (iterRefineErrorMat A M) ^ i *ᵥ (M⁻¹ *ᵥ b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterRefineIter_succ_apply, iterRefineStep_eq_iterRefineErrorMat_mulVec_add, ih,
      mulVec_add, mulVec_mulVec x₀ _ _, ← pow_succ', mulVec_sum, Finset.sum_range_succ',
      pow_zero, one_mulVec]
    have hsum : ∑ i ∈ Finset.range k,
        iterRefineErrorMat A M *ᵥ ((iterRefineErrorMat A M) ^ i *ᵥ (M⁻¹ *ᵥ b)) =
        ∑ i ∈ Finset.range k, (iterRefineErrorMat A M) ^ (i + 1) *ᵥ (M⁻¹ *ᵥ b) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ', ← mulVec_mulVec (M⁻¹ *ᵥ b)]
    rw [hsum]; abel

/-- **Zero-initial-guess telescope expansion (vector form)**. -/
theorem iterRefineIter_zero_init_eq_sum_mulVec (A M : Matrix I I R) (b : I → R) (k : ℕ) :
    iterRefineIter A M b 0 k =
      ∑ i ∈ Finset.range k, (iterRefineErrorMat A M) ^ i *ᵥ (M⁻¹ *ᵥ b) := by
  rw [iterRefineIter_eq_pow_mulVec_add_sum, mulVec_zero, zero_add]

/-- **Zero-initial-guess telescope expansion (operator form)**. -/
theorem iterRefineIter_zero_init_eq_sum_mul_inv (A M : Matrix I I R) (b : I → R) (k : ℕ) :
    iterRefineIter A M b 0 k =
      ∑ i ∈ Finset.range k, ((iterRefineErrorMat A M) ^ i * M⁻¹) *ᵥ b := by
  rw [iterRefineIter_zero_init_eq_sum_mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ mulVec_mulVec b ((iterRefineErrorMat A M) ^ i) M⁻¹

/-- **Schulz–Neumann matrix telescope identity**. -/
theorem sum_iterRefineErrorMat_pow_mul_inv_mul (A M : Matrix I I R) (k : ℕ) :
    (∑ i ∈ Finset.range k, (iterRefineErrorMat A M) ^ i * M⁻¹) * A =
      1 - (iterRefineErrorMat A M) ^ k := by
  have hMA : M⁻¹ * A = 1 - iterRefineErrorMat A M := by rw [iterRefineErrorMat_def, sub_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Matrix.add_mul, ih, Matrix.mul_assoc, hMA, Matrix.mul_sub,
      Matrix.mul_one, ← pow_succ]; abel
end StationaryRefinement

/-! ### 2. Euclidean contraction, factorization stability, and spectral convergence -/

section EuclideanContraction
open scoped Matrix.Norms.L2Operator
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma norm_toLp_pow_mulVec_le (E : Matrix I I 𝕜) (v : I → 𝕜) (k : ℕ) :
    ‖WithLp.toLp 2 ((E ^ k) *ᵥ v)‖ ≤ ‖E‖ ^ k * ‖WithLp.toLp 2 v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, pow_succ']
    refine (E.l2_opNorm_mulVec (WithLp.toLp 2 ((E ^ k) *ᵥ v))).trans ?_
    exact (mul_le_mul_of_nonneg_left ih (norm_nonneg E)).trans_eq (mul_assoc _ _ _).symm

/-- **Euclidean error contraction bound** when `A` is a unit. -/
theorem norm_toLp_iterRefineIter_sub_inv_mulVec_le {A : Matrix I I 𝕜} (hA : IsUnit A)
    (M : Matrix I I 𝕜) (b x₀ : I → 𝕜) (k : ℕ) :
    ‖WithLp.toLp 2 (iterRefineIter A M b x₀ k - A⁻¹ *ᵥ b)‖ ≤
      ‖iterRefineErrorMat A M‖ ^ k * ‖WithLp.toLp 2 (x₀ - A⁻¹ *ᵥ b)‖ := by
  rw [iterRefineIter_sub_inv_mulVec hA]
  exact norm_toLp_pow_mulVec_le (iterRefineErrorMat A M) (x₀ - A⁻¹ *ᵥ b) k

/-- **Euclidean residual contraction bound** for `Matrix.linearResidual`. -/
theorem norm_linearResidual_iterRefineIter_le (A M : Matrix I I 𝕜) (b x₀ : I → 𝕜) (k : ℕ) :
    ‖A.linearResidual (WithLp.toLp 2 b) (WithLp.toLp 2 (iterRefineIter A M b x₀ k))‖ ≤
      ‖1 - A * M⁻¹‖ ^ k * ‖A.linearResidual (WithLp.toLp 2 b) (WithLp.toLp 2 x₀)‖ := by
  rw [linearResidual_toLp, linearResidual_toLp, sub_mulVec_iterRefineIter]
  exact norm_toLp_pow_mulVec_le (1 - A * M⁻¹) (b - A *ᵥ x₀) k

private lemma isUnit_sub_and_norm_inv_le_of_norm_lt_one {E : Matrix I I 𝕜} (hE : ‖E‖ < 1) :
    IsUnit (1 - E) ∧ ‖(1 - E)⁻¹‖ ≤ 1 / (1 - ‖E‖) := by
  have h1 : ‖(1 : Matrix I I 𝕜)⁻¹‖ ≤ 1 := by
    rw [inv_one, show (1 : Matrix I I 𝕜) = diagonal (fun _ : I ↦ (1 : 𝕜)) from
      (diagonal_one).symm, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  have hmul_le : ‖(1 : Matrix I I 𝕜)⁻¹‖ * ‖-E‖ ≤ ‖E‖ := by
    simpa [norm_neg] using mul_le_mul_of_nonneg_right h1 (norm_nonneg (-E))
  obtain ⟨hu, hle⟩ := isUnit_add_and_l2_opNorm_inv_le (isUnit_one : IsUnit (1 : Matrix I I 𝕜))
    (hmul_le.trans_lt hE)
  rw [sub_eq_add_neg]
  exact ⟨hu, hle.trans (div_le_div₀ zero_le_one h1 (sub_pos.mpr hE) (sub_le_sub_left hmul_le 1))⟩

/-- **Automatic nonsingularity of `A` under strict contraction** (`IsUnit M`, `‖E‖ < 1`). -/
theorem isUnit_of_isUnit_of_norm_iterRefineErrorMat_lt_one {A M : Matrix I I 𝕜} (hM : IsUnit M)
    (hρ : ‖iterRefineErrorMat A M‖ < 1) : IsUnit A := by
  obtain ⟨hMA_unit, -⟩ := isUnit_sub_and_norm_inv_le_of_norm_lt_one hρ
  rw [show 1 - iterRefineErrorMat A M = M⁻¹ * A by rw [iterRefineErrorMat_def, sub_sub_cancel]]
    at hMA_unit
  have hA_eq : A = M * (M⁻¹ * A) := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM), Matrix.one_mul]
  exact hA_eq ▸ hM.mul hMA_unit

/-- **Inverse operator-norm bound under strict contraction** (`IsUnit M`, `‖E‖ < 1`). -/
theorem norm_inv_le_of_isUnit_of_norm_iterRefineErrorMat_lt_one {A M : Matrix I I 𝕜}
    (hM : IsUnit M) (hρ : ‖iterRefineErrorMat A M‖ < 1) :
    ‖A⁻¹‖ ≤ ‖M⁻¹‖ / (1 - ‖iterRefineErrorMat A M‖) := by
  set E := iterRefineErrorMat A M
  obtain ⟨h1E_unit, h1E_le⟩ := isUnit_sub_and_norm_inv_le_of_norm_lt_one hρ
  have hA_eq : A = M * (1 - E) := by
    rw [show 1 - E = M⁻¹ * A by dsimp only [E]; rw [iterRefineErrorMat_def, sub_sub_cancel],
      ← Matrix.mul_assoc, mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM), Matrix.one_mul]
  have hinv_eq : A⁻¹ = (1 - E)⁻¹ * M⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [hA_eq, Matrix.mul_assoc M (1 - E) ((1 - E)⁻¹ * M⁻¹),
      ← Matrix.mul_assoc (1 - E) (1 - E)⁻¹ M⁻¹,
      mul_nonsing_inv (1 - E) ((1 - E).isUnit_iff_isUnit_det.mp h1E_unit), Matrix.one_mul,
      mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)]
  rw [hinv_eq]
  exact (l2_opNorm_mul _ _).trans
    ((mul_le_mul_of_nonneg_right h1E_le (norm_nonneg M⁻¹)).trans_eq (one_div_mul_eq_div _ _))

/-- **Geometric convergence of iterative refinement (`IsUnit A` form)**. -/
theorem tendsto_iterRefineIter_of_isUnit_left_of_norm_lt_one {A M : Matrix I I 𝕜} (hA : IsUnit A)
    (hρ : ‖iterRefineErrorMat A M‖ < 1) (b x₀ : I → 𝕜) :
    Tendsto (iterRefineIter A M b x₀) atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  have htoLp : Tendsto (fun k ↦ WithLp.toLp 2 (iterRefineIter A M b x₀ k)) atTop
      (𝓝 (WithLp.toLp 2 (A⁻¹ *ᵥ b))) := by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    have hrhs : Tendsto (fun k : ℕ ↦ ‖iterRefineErrorMat A M‖ ^ k *
        ‖WithLp.toLp 2 (x₀ - A⁻¹ *ᵥ b)‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hρ).mul_const
          ‖WithLp.toLp 2 (x₀ - A⁻¹ *ᵥ b)‖
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    simpa only [WithLp.toLp_sub] using norm_toLp_iterRefineIter_sub_inv_mulVec_le hA M b x₀ k
  have hcont : Continuous (WithLp.ofLp (p := 2) : EuclideanSpace 𝕜 I → (I → 𝕜)) :=
    PiLp.continuous_ofLp 2 fun _ : I ↦ 𝕜
  simpa only [Function.comp_def, WithLp.ofLp_toLp] using
    (hcont.tendsto (WithLp.toLp 2 (A⁻¹ *ᵥ b))).comp htoLp

/-- **Geometric convergence of iterative refinement (`IsUnit M` form)**. -/
theorem tendsto_iterRefineIter_of_isUnit_right_of_norm_lt_one {A M : Matrix I I 𝕜} (hM : IsUnit M)
    (hρ : ‖iterRefineErrorMat A M‖ < 1) (b x₀ : I → 𝕜) :
    Tendsto (iterRefineIter A M b x₀) atTop (𝓝 (A⁻¹ *ᵥ b)) :=
  tendsto_iterRefineIter_of_isUnit_left_of_norm_lt_one
    (isUnit_of_isUnit_of_norm_iterRefineErrorMat_lt_one hM hρ) hρ b x₀

/-- **Wilkinson–Moler approximate-factorization contraction**: if `IsUnit A` and
`‖A⁻¹‖ * ‖M - A‖ < 1 / 2`, then `IsUnit M` and `‖iterRefineErrorMat A M‖ < 1`. -/
theorem isUnit_and_norm_iterRefineErrorMat_lt_one_of_norm_inv_mul_lt {A M : Matrix I I 𝕜}
    (hA : IsUnit A) (hM_err : ‖A⁻¹‖ * ‖M - A‖ < 1 / 2) :
    IsUnit M ∧
      ‖iterRefineErrorMat A M‖ ≤ (‖A⁻¹‖ * ‖M - A‖) / (1 - ‖A⁻¹‖ * ‖M - A‖) ∧
      ‖iterRefineErrorMat A M‖ < 1 := by
  obtain ⟨hM_unit, hMinv_le⟩ := isUnit_add_and_l2_opNorm_inv_le hA
    (by linarith : ‖A⁻¹‖ * ‖M - A‖ < 1)
  rw [add_sub_cancel] at hM_unit hMinv_le
  have hE_le : ‖iterRefineErrorMat A M‖ ≤ (‖A⁻¹‖ * ‖M - A‖) / (1 - ‖A⁻¹‖ * ‖M - A‖) := by
    rw [← splittingIterMatrix_sub_self A hM_unit, splittingIterMatrix_def]
    exact (l2_opNorm_mul M⁻¹ (M - A)).trans ((mul_le_mul_of_nonneg_right hMinv_le
      (norm_nonneg (M - A))).trans_eq (div_mul_eq_mul_div _ _ _))
  exact ⟨hM_unit, hE_le, hE_le.trans_lt ((div_lt_one (by linarith)).mpr (by linarith))⟩
end EuclideanContraction

section ComplexSpectralConvergence
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma mem_spectrum_one_sub_iff {R : Type*} [CommRing R] (X : Matrix I I R) (μ : R) :
    μ ∈ spectrum R (1 - X) ↔ 1 - μ ∈ spectrum R X := by
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hneg : μ • (1 : Matrix I I R) - (1 - X) = -((1 - μ) • (1 : Matrix I I R) - X) := by
    ext i j; simp [sub_mul]; ring
  rw [hneg, IsUnit.neg_iff]

/-- Over any commutative ring `R`, `iterRefineErrorMat A M` and `1 - A * M⁻¹` share the same
spectrum. -/
theorem spectrum_iterRefineErrorMat_eq_one_sub_mul_inv {R : Type*} [CommRing R]
    (A M : Matrix I I R) : spectrum R (iterRefineErrorMat A M) = spectrum R (1 - A * M⁻¹) := by
  ext μ
  rw [iterRefineErrorMat_def, mem_spectrum_one_sub_iff, mem_spectrum_one_sub_iff]
  simp only [spectrum.mem_iff, isUnit_iff_isUnit_det, Algebra.algebraMap_eq_smul_one]
  have hscalar (B : Matrix I I R) : ((1 - μ) • (1 : Matrix I I R) - B).det =
      B.charpoly.eval (1 - μ) := by
    rw [eval_charpoly]; congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hscalar, hscalar, charpoly_mul_comm M⁻¹ A]

/-- Over `ℂ`, `iterRefineErrorMat A M` and `1 - A * M⁻¹` share the same spectral radius. -/
theorem spectralRadius_iterRefineErrorMat_eq_one_sub_mul_inv (A M : Matrix I I ℂ) :
    spectralRadius ℂ (iterRefineErrorMat A M) = spectralRadius ℂ (1 - A * M⁻¹) := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
    spectrum_iterRefineErrorMat_eq_one_sub_mul_inv]

/-- **Spectral-radius characterization of iterative refinement convergence over `ℂ`**. -/
theorem forall_tendsto_iterRefineIter_iff_spectralRadius_lt_one {A M : Matrix I I ℂ}
    (hA : IsUnit A) (hM : IsUnit M) :
    (∀ b x₀ : I → ℂ, Tendsto (iterRefineIter A M b x₀) atTop (𝓝 (A⁻¹ *ᵥ b))) ↔
      spectralRadius ℂ (iterRefineErrorMat A M) < 1 := by
  rw [← splittingIterMatrix_sub_self A hM,
    ← forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one
      (isMatrixSplitting_sub_self A hM) hA]
  simp_rw [← iterRefineIter_eq_splittingStep_iterate A hM]
end ComplexSpectralConvergence

/-! ### 3. Perturbed / Three-Precision Iterative Refinement (Wilkinson / Carson–Higham) -/

section PerturbedAlgebraic
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- One perturbed three-stage step `x + (M⁻¹ *ᵥ (b - A *ᵥ x + Δr) + Δh) + Δx`. -/
noncomputable def perturbedIterRefineStep (A M : Matrix I I R) (b x Δr Δh Δx : I → R) : I → R :=
  x + (M⁻¹ *ᵥ (b - A *ᵥ x + Δr) + Δh) + Δx

theorem perturbedIterRefineStep_def (A M : Matrix I I R) (b x Δr Δh Δx : I → R) :
    perturbedIterRefineStep A M b x Δr Δh Δx = x + (M⁻¹ *ᵥ (b - A *ᵥ x + Δr) + Δh) + Δx := by rfl

@[simp, grind =] theorem perturbedIterRefineStep_apply (A M : Matrix I I R)
    (b x Δr Δh Δx : I → R) (i : I) : perturbedIterRefineStep A M b x Δr Δh Δx i =
      x i + ((M⁻¹ *ᵥ (b - A *ᵥ x + Δr)) i + Δh i) + Δx i := by rfl

@[simp, grind =] theorem perturbedIterRefineStep_zero_pert (A M : Matrix I I R) (b x : I → R) :
    perturbedIterRefineStep A M b x 0 0 0 = iterRefineStep A M b x := by
  simp [perturbedIterRefineStep_def, iterRefineStep_def]

/-- Explicit perturbed iterative refinement trajectory from `x₀` and `(Δr, Δh, Δx)`. -/
noncomputable def perturbedIterRefineIter (A M : Matrix I I R) (b x₀ : I → R)
    (Δr Δh Δx : ℕ → I → R) : ℕ → I → R
  | 0 => x₀
  | k + 1 => perturbedIterRefineStep A M b
      (perturbedIterRefineIter A M b x₀ Δr Δh Δx k) (Δr k) (Δh k) (Δx k)

@[simp, grind =] theorem perturbedIterRefineIter_zero (A M : Matrix I I R) (b x₀ : I → R)
    (Δr Δh Δx : ℕ → I → R) : perturbedIterRefineIter A M b x₀ Δr Δh Δx 0 = x₀ := by rfl

@[simp, grind =] theorem perturbedIterRefineIter_succ (A M : Matrix I I R) (b x₀ : I → R)
    (Δr Δh Δx : ℕ → I → R) (k : ℕ) : perturbedIterRefineIter A M b x₀ Δr Δh Δx (k + 1) =
      perturbedIterRefineStep A M b
        (perturbedIterRefineIter A M b x₀ Δr Δh Δx k) (Δr k) (Δh k) (Δx k) := by rfl

@[simp, grind =] theorem perturbedIterRefineIter_zero_pert (A M : Matrix I I R) (b x₀ : I → R)
    (k : ℕ) : perturbedIterRefineIter A M b x₀ 0 0 0 k = iterRefineIter A M b x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [perturbedIterRefineIter_succ, ih, Pi.zero_apply, perturbedIterRefineStep_zero_pert,
      iterRefineIter_succ_apply]

/-- Sequence predicate for three-precision perturbed iterative refinement. -/
def IsPerturbedIterRefineSeq (A M : Matrix I I R) (b : I → R) (x Δr Δh Δx : ℕ → I → R) : Prop :=
  ∀ k : ℕ, x (k + 1) = perturbedIterRefineStep A M b (x k) (Δr k) (Δh k) (Δx k)

theorem isPerturbedIterRefineSeq_def (A M : Matrix I I R) (b : I → R) (x Δr Δh Δx : ℕ → I → R) :
    IsPerturbedIterRefineSeq A M b x Δr Δh Δx ↔
      ∀ k : ℕ, x (k + 1) = perturbedIterRefineStep A M b (x k) (Δr k) (Δh k) (Δx k) := by rfl

@[simp, grind =] theorem isPerturbedIterRefineSeq_iff {A M : Matrix I I R} {b : I → R}
    {x Δr Δh Δx : ℕ → I → R} : IsPerturbedIterRefineSeq A M b x Δr Δh Δx ↔
      ∀ k : ℕ, x (k + 1) = perturbedIterRefineStep A M b (x k) (Δr k) (Δh k) (Δx k) := by rfl

/-- Equivalence between `IsPerturbedIterRefineSeq` and equality with `perturbedIterRefineIter`. -/
theorem isPerturbedIterRefineSeq_iff_eq_perturbedIterRefineIter (A M : Matrix I I R) (b : I → R)
    (x Δr Δh Δx : ℕ → I → R) :
    IsPerturbedIterRefineSeq A M b x Δr Δh Δx ↔
      ∀ k : ℕ, x k = perturbedIterRefineIter A M b (x 0) Δr Δh Δx k := by
  refine ⟨fun hseq k ↦ ?_, fun heq k ↦ by rw [heq (k + 1), perturbedIterRefineIter_succ, ← heq k]⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [hseq k, ih, perturbedIterRefineIter_succ]

private lemma perturbedIterRefineStep_sub_of_mulVec_eq {A : Matrix I I R} (M : Matrix I I R)
    {b xstar : I → R} (hx : A *ᵥ xstar = b) (x Δr Δh Δx : I → R) :
    perturbedIterRefineStep A M b x Δr Δh Δx - xstar =
      iterRefineErrorMat A M *ᵥ (x - xstar) + M⁻¹ *ᵥ Δr + Δh + Δx := by
  rw [show perturbedIterRefineStep A M b x Δr Δh Δx - xstar =
      (iterRefineStep A M b x - xstar) + M⁻¹ *ᵥ Δr + Δh + Δx by
    rw [perturbedIterRefineStep_def, iterRefineStep_def, mulVec_add]; abel,
    iterRefineStep_sub_of_mulVec_eq M hx]

/-- **Exact perturbed error recurrence** for `perturbedIterRefineIter` when `IsUnit A`. -/
theorem perturbedIterRefineIter_succ_sub_inv_mulVec {A : Matrix I I R} (hA : IsUnit A)
    (M : Matrix I I R) (b x₀ : I → R) (Δr Δh Δx : ℕ → I → R) (k : ℕ) :
    perturbedIterRefineIter A M b x₀ Δr Δh Δx (k + 1) - A⁻¹ *ᵥ b =
      iterRefineErrorMat A M *ᵥ (perturbedIterRefineIter A M b x₀ Δr Δh Δx k - A⁻¹ *ᵥ b) +
        M⁻¹ *ᵥ Δr k + Δh k + Δx k := by
  rw [perturbedIterRefineIter_succ]; exact perturbedIterRefineStep_sub_of_mulVec_eq M
    (by rw [mulVec_mulVec, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec])
    _ (Δr k) (Δh k) (Δx k)

/-- **Exact perturbed error recurrence** for any sequence satisfying `IsPerturbedIterRefineSeq`. -/
theorem IsPerturbedIterRefineSeq.sub_inv_mulVec_succ {A M : Matrix I I R} {b : I → R}
    {x Δr Δh Δx : ℕ → I → R} (hseq : IsPerturbedIterRefineSeq A M b x Δr Δh Δx) (hA : IsUnit A)
    (k : ℕ) : x (k + 1) - A⁻¹ *ᵥ b =
      iterRefineErrorMat A M *ᵥ (x k - A⁻¹ *ᵥ b) + M⁻¹ *ᵥ Δr k + Δh k + Δx k := by
  have heq := (isPerturbedIterRefineSeq_iff_eq_perturbedIterRefineIter A M b x Δr Δh Δx).mp hseq
  rw [heq (k + 1), heq k]; exact perturbedIterRefineIter_succ_sub_inv_mulVec hA M b (x 0) Δr Δh Δx k

private lemma perturbedIterRefineIter_sub_of_mulVec_eq_add_sum {A : Matrix I I R} (M : Matrix I I R)
    {b xstar : I → R} (hx : A *ᵥ xstar = b) (x₀ : I → R) (Δr Δh Δx : ℕ → I → R) (k : ℕ) :
    perturbedIterRefineIter A M b x₀ Δr Δh Δx k - xstar = (iterRefineErrorMat A M) ^ k *ᵥ
      (x₀ - xstar) + ∑ j ∈ Finset.range k,
        (iterRefineErrorMat A M) ^ (k - 1 - j) *ᵥ (M⁻¹ *ᵥ Δr j + Δh j + Δx j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [perturbedIterRefineIter_succ, perturbedIterRefineStep_sub_of_mulVec_eq M hx, ih,
      mulVec_add, mulVec_mulVec, ← pow_succ', mulVec_sum]
    have hsum : ∑ j ∈ Finset.range (k + 1),
        (iterRefineErrorMat A M) ^ (k + 1 - 1 - j) *ᵥ (M⁻¹ *ᵥ Δr j + Δh j + Δx j) =
        (∑ j ∈ Finset.range k, iterRefineErrorMat A M *ᵥ
          ((iterRefineErrorMat A M) ^ (k - 1 - j) *ᵥ (M⁻¹ *ᵥ Δr j + Δh j + Δx j))) +
          (M⁻¹ *ᵥ Δr k + Δh k + Δx k) := by
      rw [Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mulVec]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      rw [mulVec_mulVec, ← pow_succ', show k - 1 - j + 1 = k - j by omega]
    rw [hsum]; abel

/-- **Unrolled $k$-step Duhamel discrete convolution error formula** when `A` is a unit. -/
theorem perturbedIterRefineIter_sub_inv_mulVec_eq_add_sum {A : Matrix I I R} (hA : IsUnit A)
    (M : Matrix I I R) (b x₀ : I → R) (Δr Δh Δx : ℕ → I → R) (k : ℕ) :
    perturbedIterRefineIter A M b x₀ Δr Δh Δx k - A⁻¹ *ᵥ b = (iterRefineErrorMat A M) ^ k *ᵥ
      (x₀ - A⁻¹ *ᵥ b) + ∑ j ∈ Finset.range k,
        (iterRefineErrorMat A M) ^ (k - 1 - j) *ᵥ (M⁻¹ *ᵥ Δr j + Δh j + Δx j) :=
  perturbedIterRefineIter_sub_of_mulVec_eq_add_sum M
    (by rw [mulVec_mulVec, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec])
    x₀ Δr Δh Δx k

/-- Unrolled $k$-step Duhamel error formula for any `IsPerturbedIterRefineSeq`. -/
theorem IsPerturbedIterRefineSeq.sub_inv_mulVec_eq_add_sum {A M : Matrix I I R} {b : I → R}
    {x Δr Δh Δx : ℕ → I → R} (hseq : IsPerturbedIterRefineSeq A M b x Δr Δh Δx) (hA : IsUnit A)
    (k : ℕ) : x k - A⁻¹ *ᵥ b = (iterRefineErrorMat A M) ^ k *ᵥ (x 0 - A⁻¹ *ᵥ b) +
      ∑ j ∈ Finset.range k,
        (iterRefineErrorMat A M) ^ (k - 1 - j) *ᵥ (M⁻¹ *ᵥ Δr j + Δh j + Δx j) := by
  have heq := (isPerturbedIterRefineSeq_iff_eq_perturbedIterRefineIter A M b x Δr Δh Δx).mp hseq
  rw [heq k]; exact perturbedIterRefineIter_sub_inv_mulVec_eq_add_sum hA M b (x 0) Δr Δh Δx k
end PerturbedAlgebraic

section PerturbedNormBounds
open scoped Matrix.Norms.L2Operator
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma sum_range_pow_reflect_eq_div {ρ : ℝ} (hρ : ρ < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) = (1 - ρ ^ k) / (1 - ρ) := by
  rw [Finset.sum_range_reflect (fun i ↦ ρ ^ i) k]
  have h1 : 1 - ρ ≠ 0 := (sub_pos.mpr hρ).ne'
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring

/-- **Sharp finite-step geometric contraction + perturbation bound** under `‖E‖ < 1`. -/
theorem norm_toLp_perturbedIterRefineIter_sub_inv_mulVec_le {A M : Matrix I I 𝕜} (hA : IsUnit A)
    (hρ : ‖iterRefineErrorMat A M‖ < 1) (b x₀ : I → 𝕜) (Δr Δh Δx : ℕ → I → 𝕜) (k : ℕ) {ε : ℝ}
    (hpert : ∀ j < k, ‖WithLp.toLp 2 (M⁻¹ *ᵥ Δr j + Δh j + Δx j)‖ ≤ ε) :
    ‖WithLp.toLp 2 (perturbedIterRefineIter A M b x₀ Δr Δh Δx k - A⁻¹ *ᵥ b)‖ ≤
      ‖iterRefineErrorMat A M‖ ^ k * ‖WithLp.toLp 2 (x₀ - A⁻¹ *ᵥ b)‖ +
        (1 - ‖iterRefineErrorMat A M‖ ^ k) / (1 - ‖iterRefineErrorMat A M‖) * ε := by
  set E := iterRefineErrorMat A M
  rw [perturbedIterRefineIter_sub_inv_mulVec_eq_add_sum hA, WithLp.toLp_add]
  refine (norm_add_le _ _).trans (add_le_add (norm_toLp_pow_mulVec_le E (x₀ - A⁻¹ *ᵥ b) k) ?_)
  have htoLp_sum : WithLp.toLp 2 (∑ j ∈ Finset.range k,
      E ^ (k - 1 - j) *ᵥ (M⁻¹ *ᵥ Δr j + Δh j + Δx j)) =
      ∑ j ∈ Finset.range k,
        WithLp.toLp 2 (E ^ (k - 1 - j) *ᵥ (M⁻¹ *ᵥ Δr j + Δh j + Δx j)) :=
    WithLp.ofLp_injective 2 (by simp)
  rw [htoLp_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range k, ‖WithLp.toLp 2 (E ^ (k - 1 - j) *ᵥ (M⁻¹ *ᵥ Δr j + Δh j + Δx j))‖
    _ ≤ ∑ j ∈ Finset.range k, ‖E‖ ^ (k - 1 - j) * ‖WithLp.toLp 2 (M⁻¹ *ᵥ Δr j + Δh j + Δx j)‖ :=
      Finset.sum_le_sum fun j _ ↦ norm_toLp_pow_mulVec_le E _ (k - 1 - j)
    _ ≤ ∑ j ∈ Finset.range k, ‖E‖ ^ (k - 1 - j) * ε :=
      Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hpert j (Finset.mem_range.mp hj))
        (pow_nonneg (norm_nonneg E) _)
    _ = (∑ j ∈ Finset.range k, ‖E‖ ^ (k - 1 - j)) * ε := (Finset.sum_mul _ _ _).symm
    _ = (1 - ‖E‖ ^ k) / (1 - ‖E‖) * ε := by rw [sum_range_pow_reflect_eq_div hρ k]

/-- **Uniform geometric contraction + limiting-accuracy bound (`ε / (1 - ρ)`)** when `0 ≤ ε`. -/
theorem norm_toLp_perturbedIterRefineIter_sub_inv_mulVec_le_div {A M : Matrix I I 𝕜}
    (hA : IsUnit A) (hρ : ‖iterRefineErrorMat A M‖ < 1) (b x₀ : I → 𝕜)
    (Δr Δh Δx : ℕ → I → 𝕜) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hpert : ∀ j < k, ‖WithLp.toLp 2 (M⁻¹ *ᵥ Δr j + Δh j + Δx j)‖ ≤ ε) :
    ‖WithLp.toLp 2 (perturbedIterRefineIter A M b x₀ Δr Δh Δx k - A⁻¹ *ᵥ b)‖ ≤
        ‖iterRefineErrorMat A M‖ ^ k * ‖WithLp.toLp 2 (x₀ - A⁻¹ *ᵥ b)‖ +
          (1 - ‖iterRefineErrorMat A M‖ ^ k) / (1 - ‖iterRefineErrorMat A M‖) * ε ∧
      ‖iterRefineErrorMat A M‖ ^ k * ‖WithLp.toLp 2 (x₀ - A⁻¹ *ᵥ b)‖ +
          (1 - ‖iterRefineErrorMat A M‖ ^ k) / (1 - ‖iterRefineErrorMat A M‖) * ε ≤
        ‖iterRefineErrorMat A M‖ ^ k * ‖WithLp.toLp 2 (x₀ - A⁻¹ *ᵥ b)‖ +
          ε / (1 - ‖iterRefineErrorMat A M‖) := by
  refine ⟨norm_toLp_perturbedIterRefineIter_sub_inv_mulVec_le hA hρ b x₀ Δr Δh Δx k hpert, ?_⟩
  have hden : 0 < 1 - ‖iterRefineErrorMat A M‖ := sub_pos.mpr hρ
  have hnum : 1 - ‖iterRefineErrorMat A M‖ ^ k ≤ 1 :=
    sub_le_self 1 (pow_nonneg (norm_nonneg _) k)
  have hmul : (1 - ‖iterRefineErrorMat A M‖ ^ k) / (1 - ‖iterRefineErrorMat A M‖) * ε ≤
      1 / (1 - ‖iterRefineErrorMat A M‖) * ε :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum hden.le) hε
  rw [one_div_mul_eq_div] at hmul; linarith

/-- Sequence-predicate form of `norm_toLp_perturbedIterRefineIter_sub_inv_mulVec_le_div`. -/
theorem IsPerturbedIterRefineSeq.norm_toLp_sub_inv_mulVec_le {A M : Matrix I I 𝕜} {b : I → 𝕜}
    {x Δr Δh Δx : ℕ → I → 𝕜} (hseq : IsPerturbedIterRefineSeq A M b x Δr Δh Δx) (hA : IsUnit A)
    (hρ : ‖iterRefineErrorMat A M‖ < 1) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hpert : ∀ j < k, ‖WithLp.toLp 2 (M⁻¹ *ᵥ Δr j + Δh j + Δx j)‖ ≤ ε) :
    ‖WithLp.toLp 2 (x k - A⁻¹ *ᵥ b)‖ ≤
      ‖iterRefineErrorMat A M‖ ^ k * ‖WithLp.toLp 2 (x 0 - A⁻¹ *ᵥ b)‖ +
        ε / (1 - ‖iterRefineErrorMat A M‖) := by
  have heq := (isPerturbedIterRefineSeq_iff_eq_perturbedIterRefineIter A M b x Δr Δh Δx).mp hseq
  rw [heq k]
  have hbnd := norm_toLp_perturbedIterRefineIter_sub_inv_mulVec_le_div hA hρ b (x 0) Δr Δh Δx k hε
    hpert
  exact hbnd.1.trans hbnd.2

/-- **Carson–Higham three-precision stage error bound** with `ε = ‖M⁻¹‖ * ε_r + ε_h + ε_x`. -/
theorem norm_toLp_perturbedIterRefineIter_sub_inv_mulVec_le_three_prec {A M : Matrix I I 𝕜}
    (hA : IsUnit A) (hρ : ‖iterRefineErrorMat A M‖ < 1) (b x₀ : I → 𝕜)
    (Δr Δh Δx : ℕ → I → 𝕜) (k : ℕ) {ε_r ε_h ε_x : ℝ} (hε_r : 0 ≤ ε_r) (hε_h : 0 ≤ ε_h)
    (hε_x : 0 ≤ ε_x) (hr : ∀ j < k, ‖WithLp.toLp 2 (Δr j)‖ ≤ ε_r)
    (hh : ∀ j < k, ‖WithLp.toLp 2 (Δh j)‖ ≤ ε_h) (hx : ∀ j < k, ‖WithLp.toLp 2 (Δx j)‖ ≤ ε_x) :
    ‖WithLp.toLp 2 (perturbedIterRefineIter A M b x₀ Δr Δh Δx k - A⁻¹ *ᵥ b)‖ ≤
      ‖iterRefineErrorMat A M‖ ^ k * ‖WithLp.toLp 2 (x₀ - A⁻¹ *ᵥ b)‖ +
        (‖M⁻¹‖ * ε_r + ε_h + ε_x) / (1 - ‖iterRefineErrorMat A M‖) := by
  have hcomb : ∀ j < k,
      ‖WithLp.toLp 2 (M⁻¹ *ᵥ Δr j + Δh j + Δx j)‖ ≤ ‖M⁻¹‖ * ε_r + ε_h + ε_x := fun j hj ↦ by
    rw [WithLp.toLp_add, WithLp.toLp_add]
    have h1 := norm_add_le (WithLp.toLp 2 (M⁻¹ *ᵥ Δr j) + WithLp.toLp 2 (Δh j))
      (WithLp.toLp 2 (Δx j))
    have h2 := norm_add_le (WithLp.toLp 2 (M⁻¹ *ᵥ Δr j)) (WithLp.toLp 2 (Δh j))
    have h3 : ‖WithLp.toLp 2 (M⁻¹ *ᵥ Δr j)‖ ≤ ‖M⁻¹‖ * ε_r :=
      (M⁻¹.l2_opNorm_mulVec (WithLp.toLp 2 (Δr j))).trans
        (mul_le_mul_of_nonneg_left (hr j hj) (norm_nonneg M⁻¹))
    linarith [hh j hj, hx j hj]
  have hbnd := norm_toLp_perturbedIterRefineIter_sub_inv_mulVec_le_div hA hρ b x₀ Δr Δh Δx k
    (by positivity) hcomb
  exact hbnd.1.trans hbnd.2

/-- **Asymptotic limiting-accuracy entry**: eventually `‖x_k - A⁻¹ *ᵥ b‖₂ < ε / (1 - ρ) + δ`. -/
theorem eventually_norm_toLp_perturbedIterRefineIter_sub_inv_mulVec_lt {A M : Matrix I I 𝕜}
    (hA : IsUnit A) (hρ : ‖iterRefineErrorMat A M‖ < 1) (b x₀ : I → 𝕜) (Δr Δh Δx : ℕ → I → 𝕜)
    {ε : ℝ} (hε : 0 ≤ ε) (hpert : ∀ j : ℕ, ‖WithLp.toLp 2 (M⁻¹ *ᵥ Δr j + Δh j + Δx j)‖ ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ k in atTop,
      ‖WithLp.toLp 2 (perturbedIterRefineIter A M b x₀ Δr Δh Δx k - A⁻¹ *ᵥ b)‖ <
        ε / (1 - ‖iterRefineErrorMat A M‖) + δ := by
  have hpow : Tendsto (fun k : ℕ ↦ ‖iterRefineErrorMat A M‖ ^ k *
      ‖WithLp.toLp 2 (x₀ - A⁻¹ *ᵥ b)‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      hρ).mul_const ‖WithLp.toLp 2 (x₀ - A⁻¹ *ᵥ b)‖
  filter_upwards [hpow.eventually (gt_mem_nhds hδ)] with k hk
  have hbnd := norm_toLp_perturbedIterRefineIter_sub_inv_mulVec_le_div hA hρ b x₀ Δr Δh Δx k hε
    (fun j _ ↦ hpert j)
  linarith [hbnd.1, hbnd.2]
end PerturbedNormBounds

/-! ### 4. Concrete `Fin 2` witnesses -/

section FinTwoWitnesses
open scoped Matrix.Norms.L2Operator

private lemma isUnit_and_inv_diagonal_two {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = diagonal ![a⁻¹, b⁻¹] := by
  have hmul : (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ) * diagonal ![a⁻¹, b⁻¹] = 1 := by
    rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb]
  exact ⟨isUnit_iff_exists_inv.mpr ⟨diagonal ![a⁻¹, b⁻¹], hmul⟩, Matrix.inv_eq_right_inv hmul⟩

private lemma iterRefineErrorMat_diagonal_two {a₁ a₂ m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    iterRefineErrorMat (diagonal ![a₁, a₂] : Matrix (Fin 2) (Fin 2) ℝ) (diagonal ![m₁, m₂]) =
      diagonal ![1 - m₁⁻¹ * a₁, 1 - m₂⁻¹ * a₂] := by
  rw [iterRefineErrorMat_def, (isUnit_and_inv_diagonal_two hm₁ hm₂).2, diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma l2_opNorm_diagonal_two (a b : ℝ) :
    ‖(diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ)‖ = max |a| |b| := by
  rw [l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg a))).mpr fun i ↦ ?_)
    (max_le (by simpa using norm_le_pi_norm ![a, b] 0) (by simpa using norm_le_pi_norm ![a, b] 1))
  fin_cases i <;> simp [Real.norm_eq_abs]

/-- **Positive `Fin 2` witness**: `A = diagonal ![3, 1]` and `M = diagonal ![4, 2]` (`A ≠ M`)
satisfy `‖iterRefineErrorMat A M‖ = 1 / 2 ∈ (0, 1)` and converge geometrically to `A⁻¹ *ᵥ b`. -/
theorem exists_norm_iterRefineErrorMat_lt_one_and_tendsto_fin_two :
    ∃ A M : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit A ∧ IsUnit M ∧ A ≠ M ∧
        0 < ‖iterRefineErrorMat A M‖ ∧ ‖iterRefineErrorMat A M‖ < 1 ∧
        ∃ b x₀ : Fin 2 → ℝ, x₀ ≠ A⁻¹ *ᵥ b ∧
          Tendsto (iterRefineIter A M b x₀) atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  obtain ⟨hA, hA_inv⟩ := isUnit_and_inv_diagonal_two (a := 3) (b := 1) (by norm_num) (by norm_num)
  obtain ⟨hM, -⟩ := isUnit_and_inv_diagonal_two (a := 4) (b := 2) (by norm_num) (by norm_num)
  have hAM_ne : (diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ) ≠ diagonal ![4, 2] := fun hEq ↦ by
    simpa using congr_fun (congr_fun hEq 0) 0
  have hnormE : ‖iterRefineErrorMat (diagonal ![(3 : ℝ), 1]) (diagonal ![4, 2])‖ = 1 / 2 := by
    rw [iterRefineErrorMat_diagonal_two (by norm_num) (by norm_num), l2_opNorm_diagonal_two]
    norm_num
  have hne : (0 : Fin 2 → ℝ) ≠ (diagonal ![(3 : ℝ), 1])⁻¹ *ᵥ ![3, 2] := fun h0 ↦ by
    have h0' := congr_fun h0 0; rw [hA_inv] at h0'; norm_num [mulVec_diagonal] at h0'
  exact ⟨diagonal ![3, 1], diagonal ![4, 2], hA, hM, hAM_ne, by linarith, by linarith, ![3, 2], 0,
    hne, tendsto_iterRefineIter_of_isUnit_left_of_norm_lt_one hA (by linarith) ![3, 2] 0⟩

/-- **Negative `Fin 2` witness**: `A = diagonal ![3, 1]` and `M = diagonal ![1, 2]` satisfy
`IsUnit A`, `IsUnit M`, `‖iterRefineErrorMat A M‖ = 2 > 1`, and diverge from `x₀ = 0`. -/
theorem exists_one_lt_norm_iterRefineErrorMat_and_not_tendsto_fin_two :
    ∃ A M : Matrix (Fin 2) (Fin 2) ℝ, IsUnit A ∧ IsUnit M ∧ 1 < ‖iterRefineErrorMat A M‖ ∧
      ∃ b x₀ : Fin 2 → ℝ, ¬ Tendsto (iterRefineIter A M b x₀) atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  obtain ⟨hA, hA_inv⟩ := isUnit_and_inv_diagonal_two (a := 3) (b := 1) (by norm_num) (by norm_num)
  obtain ⟨hM, -⟩ := isUnit_and_inv_diagonal_two (a := 1) (b := 2) (by norm_num) (by norm_num)
  have hE : iterRefineErrorMat (diagonal ![(3 : ℝ), 1]) (diagonal ![1, 2]) =
      diagonal ![(-2 : ℝ), 1 / 2] := by
    rw [iterRefineErrorMat_diagonal_two (by norm_num) (by norm_num)]
    congr 1; ext i; fin_cases i <;> norm_num
  have hnormE : ‖iterRefineErrorMat (diagonal ![(3 : ℝ), 1]) (diagonal ![1, 2])‖ = 2 := by
    rw [hE, l2_opNorm_diagonal_two]; norm_num
  refine ⟨diagonal ![3, 1], diagonal ![1, 2], hA, hM, by linarith, ![3, 0], 0, fun hconv ↦ ?_⟩
  have hAinv_b : (diagonal ![(3 : ℝ), 1])⁻¹ *ᵥ ![3, 0] = ![1, 0] := by
    rw [hA_inv]; ext i; fin_cases i <;> norm_num [mulVec_diagonal]
  have herr0 : ∀ k : ℕ, (iterRefineIter (diagonal ![(3 : ℝ), 1]) (diagonal ![1, 2]) ![3, 0] 0 k -
      (diagonal ![(3 : ℝ), 1])⁻¹ *ᵥ ![3, 0]) 0 = -((-2 : ℝ) ^ k) := fun k ↦ by
    have hk := congr_fun (iterRefineIter_sub_inv_mulVec hA (diagonal ![1, 2]) ![3, 0] 0 k) 0
    rw [Pi.sub_apply, hAinv_b]; rw [Pi.sub_apply, hE, diagonal_pow, hAinv_b] at hk
    simpa [mulVec_diagonal] using hk
  have hsub0 : Tendsto (fun k : ℕ ↦ (iterRefineIter (diagonal ![(3 : ℝ), 1]) (diagonal ![1, 2])
      ![3, 0] 0 k - (diagonal ![(3 : ℝ), 1])⁻¹ *ᵥ ![3, 0]) 0) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Pi.zero_apply] using
      ((continuous_apply 0).tendsto 0).comp (tendsto_sub_nhds_zero_iff.mpr hconv)
  simp_rw [herr0] at hsub0
  have hnorm_tendsto : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa [abs_pow] using hsub0.norm
  rcases (hnorm_tendsto.eventually (gt_mem_nhds zero_lt_one)).exists with ⟨k, hk⟩
  linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ k from one_le_pow₀ (by norm_num)]

/-- **Non-vacuity positive witness on `Fin 2`** for `Matrix.IsPerturbedIterRefineSeq`. -/
theorem exists_isPerturbedIterRefineSeq_fin_two {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (A M : Matrix (Fin 2) (Fin 2) R) (b : Fin 2 → R) (x Δr Δh Δx : ℕ → Fin 2 → R),
      Δx ≠ 0 ∧ IsPerturbedIterRefineSeq A M b x Δr Δh Δx := by
  let Δx : ℕ → Fin 2 → R := fun _ ↦ ![1, 0]
  have hΔx_ne : Δx ≠ 0 := fun h0 ↦ by simpa [Δx] using congr_fun (congr_fun h0 0) 0
  exact ⟨1, 1, 0, perturbedIterRefineIter 1 1 0 0 0 0 Δx, 0, 0, Δx, hΔx_ne, fun _ ↦ rfl⟩

/-- **Non-tautology negative witness on `Fin 2`** for `Matrix.IsPerturbedIterRefineSeq`. -/
theorem exists_not_isPerturbedIterRefineSeq_fin_two {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (A M : Matrix (Fin 2) (Fin 2) R) (b : Fin 2 → R) (x Δr Δh Δx : ℕ → Fin 2 → R),
      ¬ IsPerturbedIterRefineSeq A M b x Δr Δh Δx := by
  refine ⟨1, 1, 0, 0, 0, 0, fun _ ↦ ![1, 0], fun hseq ↦ ?_⟩
  have h0 := congr_fun (hseq 0) 0; simp at h0

/-- **Sharpness witness on `Fin 2` for perturbed iterative refinement** attaining
`((1 - ρ ^ k) / (1 - ρ)) * ε` at `ρ = 1 / 2` for every `k : ℕ`. -/
theorem exists_perturbedIterRefineIter_norm_eq_fin_two {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (A M : Matrix (Fin 2) (Fin 2) ℝ) (b x₀ : Fin 2 → ℝ) (Δr Δh Δx : ℕ → Fin 2 → ℝ),
      IsUnit A ∧ IsUnit M ∧ ‖iterRefineErrorMat A M‖ = 1 / 2 ∧
        (∀ j : ℕ, ‖WithLp.toLp 2 (M⁻¹ *ᵥ Δr j + Δh j + Δx j)‖ = ε) ∧
        (∀ k : ℕ, ‖WithLp.toLp 2 (perturbedIterRefineIter A M b x₀ Δr Δh Δx k - A⁻¹ *ᵥ b)‖ =
          (1 - ‖iterRefineErrorMat A M‖ ^ k) / (1 - ‖iterRefineErrorMat A M‖) * ε) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1]
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 2]
  have hA1 : A = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  obtain ⟨hM, -⟩ := isUnit_and_inv_diagonal_two (a := 2) (b := 2) (by norm_num) (by norm_num)
  have hE : iterRefineErrorMat A M = diagonal ![(1 / 2 : ℝ), 1 / 2] := by
    rw [iterRefineErrorMat_diagonal_two (by norm_num) (by norm_num)]
    congr 1; ext i; fin_cases i <;> norm_num
  have hnormE : ‖iterRefineErrorMat A M‖ = 1 / 2 := by rw [hE, l2_opNorm_diagonal_two]; norm_num
  have hvec_norm (c : ℝ) (hc : 0 ≤ c) :
      ‖(WithLp.toLp 2 ![c, 0] : EuclideanSpace ℝ (Fin 2))‖ = c := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simpa [Real.norm_eq_abs, sq_abs] using Real.sqrt_sq hc
  let Δx : ℕ → Fin 2 → ℝ := fun _ ↦ ![ε, 0]
  have hA_unit : IsUnit A := hA1 ▸ isUnit_one
  refine ⟨A, M, 0, 0, 0, 0, Δx, hA_unit, hM, hnormE, fun _ ↦ ?_, fun k ↦ ?_⟩
  · simpa [Δx] using hvec_norm ε hε
  · have herr := perturbedIterRefineIter_sub_inv_mulVec_eq_add_sum hA_unit M 0 0 0 0 Δx k
    simp only [mulVec_zero, sub_zero, Pi.zero_apply, zero_add, hE, Δx] at herr
    have hsum_eq : (∑ j ∈ Finset.range k,
        (diagonal ![(1 / 2 : ℝ), 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) ^ (k - 1 - j) *ᵥ ![ε, 0]) =
        ![((1 - (1 / 2 : ℝ) ^ k) / (1 - 1 / 2)) * ε, 0] := by
      ext i; fin_cases i
      · simp only [Finset.sum_apply, diagonal_pow, mulVec_diagonal, Fin.zero_eta, Pi.pow_apply,
          Matrix.cons_val_zero]
        rw [← Finset.sum_mul, sum_range_pow_reflect_eq_div (by norm_num : (1 / 2 : ℝ) < 1) k]
      · simp [Finset.sum_apply, diagonal_pow, mulVec_diagonal]
    have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [mulVec_zero, sub_zero, herr, hsum_eq, hnormE]
    exact hvec_norm _ (mul_nonneg (div_nonneg (by linarith) (by norm_num)) hε)
end FinTwoWitnesses
end Matrix
