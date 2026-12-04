module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Asymptotic Equivalence in Probability and Matrix Multiplication Stability

This module develops an elementary Frobenius norm interface for real matrices and the theory of
asymptotic equivalence in probability for sequences of random matrices with growing row dimension
$N(n)$:

1. **Elementary Frobenius norm (`MeasureTheory.matrixFrobeniusSq`,
   `MeasureTheory.matrixFrobeniusNorm`)**: defined directly on `Matrix m n ℝ` without
   activating scoped matrix norm typeclasses, avoiding diamond clashes with
   `Matrix.linftyOpNormedAddCommGroup`. Includes triangle inequality, submultiplicativity
   (`‖A * B‖_F ≤ ‖A‖_F ‖B‖_F`), matrix-vector Euclidean compatibility
   (`‖A *ᵥ u‖_2 ≤ ‖A‖_F ‖u‖_2`), submatrix monotonicity, and a scoped equality bridge
   `MeasureTheory.matrixFrobeniusNorm_eq_norm` under `Matrix.Norms.Frobenius`.
2. **Stochastic boundedness in norm (`MeasureTheory.IsStochBoundedNorm`,
   `MeasureTheory.IsStochBoundedFrobNorm`)**: $O_P(1)$ control in normed groups over arbitrary
   measures, closure under addition, scaling, convergence in measure, and the fundamental
   $O_P(1) \cdot o_P(1) = o_P(1)$ product principle.
3. **Asymptotic equivalence in probability (`MeasureTheory.ApproxEquivInProb`)**: convergence to
   zero in probability of $N(n)^{-1/2} \|X_n - Y_n\|_F$, with equivalence to the squared-mean
   criterion $N(n)^{-1} \|X_n - Y_n\|_F^2 \xrightarrow{P} 0$, equivalence-relation and linear-space
   closure, column slicing, and stability under matrix and matrix-vector multiplication
   when the appropriate stochastic boundedness hypotheses hold.
4. **Sharpness counterexamples**: explicit probability-space witnesses showing that matrix and
   matrix-vector multiplication stability fail when either normalized Frobenius boundedness of the
   left factor or Frobenius boundedness of the right factor is omitted.

## Main declarations

* `MeasureTheory.matrixFrobeniusSq`, `MeasureTheory.matrixFrobeniusNorm`,
  `MeasureTheory.matrixFrobeniusNorm_add_le`, `MeasureTheory.matrixFrobeniusNorm_mul_le`,
  `MeasureTheory.matrixFrobeniusNorm_mulVec_le`, `MeasureTheory.matrixFrobeniusNorm_eq_norm`:
  diamond-free Frobenius norm and algebraic/submatrix inequalities.
* `MeasureTheory.IsStochBoundedNorm`, `MeasureTheory.IsStochBoundedNorm.tendstoInMeasure_mul_zero`,
  `MeasureTheory.IsStochBoundedFrobNorm`: stochastic boundedness in normed groups and normalized
  Frobenius norm.
* `MeasureTheory.ApproxEquivInProb`, `MeasureTheory.approxEquivInProb_iff_sq`,
  `MeasureTheory.ApproxEquivInProb.refl`, `MeasureTheory.ApproxEquivInProb.symm`,
  `MeasureTheory.ApproxEquivInProb.trans`, `MeasureTheory.ApproxEquivInProb.add`,
  `MeasureTheory.ApproxEquivInProb.sub`, `MeasureTheory.ApproxEquivInProb.smul`,
  `MeasureTheory.ApproxEquivInProb.finset_sum`, `MeasureTheory.ApproxEquivInProb.submatrix_cols`,
  `MeasureTheory.ApproxEquivInProb.col_slice`: asymptotic equivalence in probability and closure
  properties.
* `MeasureTheory.ApproxEquivInProb.mul`, `MeasureTheory.ApproxEquivInProb.mul_tendsto_const`,
  `MeasureTheory.ApproxEquivInProb.mulVec`, `MeasureTheory.ApproxEquivInProb.mulVec_tendsto_const`:
  matrix and matrix-vector multiplication stability theorems.
* `MeasureTheory.exists_not_approxEquivInProb_mul_without_boundedness`,
  `MeasureTheory.exists_not_approxEquivInProb_mul_without_right_boundedness`,
  `MeasureTheory.exists_not_approxEquivInProb_mulVec_without_boundedness`: sharpness counterexamples
  without stochastic boundedness.
-/

public section

noncomputable section

open Filter Set

open scoped ENNReal Matrix NNReal Topology

namespace MeasureTheory

/-! ### 1. Elementary Frobenius Norm without Typeclass Diamonds -/

section Frobenius

variable {l m n m' n' : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype m'] [Fintype n']

/-- The squared Frobenius norm `∑ i, ∑ j, A i j ^ 2` of a real matrix `A : Matrix m n ℝ`,
defined directly on entries so it avoids norm instance diamonds on `Matrix`. -/
def matrixFrobeniusSq (A : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, A i j ^ 2

/-- Function-level unfolding of `MeasureTheory.matrixFrobeniusSq`. -/
theorem matrixFrobeniusSq_def (A : Matrix m n ℝ) :
    matrixFrobeniusSq A = ∑ i : m, ∑ j : n, A i j ^ 2 := by rfl

/-- `MeasureTheory.matrixFrobeniusSq` is always nonnegative. -/
theorem matrixFrobeniusSq_nonneg (A : Matrix m n ℝ) : 0 ≤ matrixFrobeniusSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Every squared entry is bounded by the squared Frobenius norm. -/
theorem sq_apply_le_matrixFrobeniusSq (A : Matrix m n ℝ) (i : m) (j : n) :
    A i j ^ 2 ≤ matrixFrobeniusSq A :=
  (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Squared Frobenius norm of the zero matrix is zero. -/
@[simp, grind =]
theorem matrixFrobeniusSq_zero : matrixFrobeniusSq (0 : Matrix m n ℝ) = 0 := by
  simp [matrixFrobeniusSq_def]

/-- Negation invariance of `MeasureTheory.matrixFrobeniusSq`. -/
@[simp, grind =]
theorem matrixFrobeniusSq_neg (A : Matrix m n ℝ) :
    matrixFrobeniusSq (-A) = matrixFrobeniusSq A := by
  simp [matrixFrobeniusSq_def]

/-- Scaling behavior of `MeasureTheory.matrixFrobeniusSq`. -/
@[simp, grind =]
theorem matrixFrobeniusSq_smul (c : ℝ) (A : Matrix m n ℝ) :
    matrixFrobeniusSq (c • A) = c ^ 2 * matrixFrobeniusSq A := by
  simp [matrixFrobeniusSq_def, mul_pow, Finset.mul_sum]

/-- Transpose invariance of `MeasureTheory.matrixFrobeniusSq`. -/
@[simp, grind =]
theorem matrixFrobeniusSq_transpose (A : Matrix m n ℝ) :
    matrixFrobeniusSq Aᵀ = matrixFrobeniusSq A := by
  rw [matrixFrobeniusSq_def, matrixFrobeniusSq_def, Finset.sum_comm]; simp

/-- Definiteness of `MeasureTheory.matrixFrobeniusSq`. -/
@[simp, grind =]
theorem matrixFrobeniusSq_eq_zero_iff (A : Matrix m n ℝ) :
    matrixFrobeniusSq A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ h ▸ matrixFrobeniusSq_zero⟩
  have hsq : A i j ^ 2 ≤ 0 := (sq_apply_le_matrixFrobeniusSq A i j).trans_eq h
  simpa only [Matrix.zero_apply] using sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))

/-- Symmetry of the squared Frobenius distance between two matrices. -/
theorem matrixFrobeniusSq_sub_comm (A B : Matrix m n ℝ) :
    matrixFrobeniusSq (A - B) = matrixFrobeniusSq (B - A) := by
  rw [← matrixFrobeniusSq_neg (A - B), neg_sub]

/-- Quadratic upper bound for the squared Frobenius norm of a sum. -/
theorem matrixFrobeniusSq_add_le (A B : Matrix m n ℝ) :
    matrixFrobeniusSq (A + B) ≤ 2 * matrixFrobeniusSq A + 2 * matrixFrobeniusSq B := by
  simp only [matrixFrobeniusSq_def, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
    nlinarith [sq_nonneg (A i j - B i j)]

/-- Quadratic upper bound for the squared Frobenius norm of a difference. -/
theorem matrixFrobeniusSq_sub_le (A B : Matrix m n ℝ) :
    matrixFrobeniusSq (A - B) ≤ 2 * matrixFrobeniusSq A + 2 * matrixFrobeniusSq B := by
  simpa only [sub_eq_add_neg, matrixFrobeniusSq_neg] using matrixFrobeniusSq_add_le A (-B)

/-- Extracting a submatrix along injective row and column maps does not increase
`MeasureTheory.matrixFrobeniusSq`. -/
theorem matrixFrobeniusSq_submatrix_le (A : Matrix m n ℝ) {f : m' → m} {g : n' → n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    matrixFrobeniusSq (A.submatrix f g) ≤ matrixFrobeniusSq A := by
  simp only [matrixFrobeniusSq_def, Matrix.submatrix_apply, ← Finset.sum_product']
  let φ : m' × n' ↪ m × n := ⟨Prod.map f g, hf.prodMap hg⟩
  calc
    ∑ p : m' × n', A (f p.1) (g p.2) ^ 2
        = ∑ q ∈ Finset.univ.map φ, A q.1 q.2 ^ 2 := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ q : m × n, A q.1 q.2 ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- Reindexing rows and columns by equivalences preserves `MeasureTheory.matrixFrobeniusSq`. -/
theorem matrixFrobeniusSq_submatrix_equiv (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    matrixFrobeniusSq (A.submatrix e₁ e₂) = matrixFrobeniusSq A := by
  simp only [matrixFrobeniusSq_def, Matrix.submatrix_apply]
  rw [Equiv.sum_comp e₁ (fun i ↦ ∑ j : n', A i (e₂ j) ^ 2)]
  exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp e₂ fun j ↦ A i j ^ 2

/-- Gram trace formula `(Aᵀ * A).trace = matrixFrobeniusSq A`. -/
theorem matrixFrobeniusSq_eq_trace_transpose_mul (A : Matrix m n ℝ) :
    matrixFrobeniusSq A = (Aᵀ * A).trace := by
  rw [matrixFrobeniusSq_def, Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply, sq]

/-- Gram trace formula `(A * Aᵀ).trace = matrixFrobeniusSq A`. -/
theorem matrixFrobeniusSq_eq_trace_mul_transpose (A : Matrix m n ℝ) :
    matrixFrobeniusSq A = (A * Aᵀ).trace := by
  simp [matrixFrobeniusSq_def, Matrix.trace, Matrix.mul_apply, sq]

open scoped Matrix.Norms.Frobenius InnerProductSpace in
/-- Scoped bridge expressing `MeasureTheory.matrixFrobeniusSq A` as the Frobenius inner
product `⟪A, A⟫_ℝ`. -/
theorem matrixFrobeniusSq_eq_inner (A : Matrix m n ℝ) :
    matrixFrobeniusSq A = ⟪A, A⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, matrixFrobeniusSq_def]; simp only [sq]

/-- The Frobenius norm `√(∑ i, ∑ j, A i j ^ 2)` of a real matrix `A : Matrix m n ℝ`, defined
directly without activating scoped matrix norm instances. -/
def matrixFrobeniusNorm (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (matrixFrobeniusSq A)

/-- Function-level unfolding of `MeasureTheory.matrixFrobeniusNorm`. -/
theorem matrixFrobeniusNorm_def (A : Matrix m n ℝ) :
    matrixFrobeniusNorm A = Real.sqrt (matrixFrobeniusSq A) := by rfl

/-- `MeasureTheory.matrixFrobeniusNorm` is always nonnegative. -/
theorem matrixFrobeniusNorm_nonneg (A : Matrix m n ℝ) : 0 ≤ matrixFrobeniusNorm A :=
  Real.sqrt_nonneg _

/-- Squaring `MeasureTheory.matrixFrobeniusNorm` recovers `MeasureTheory.matrixFrobeniusSq`. -/
@[simp, grind =]
theorem sq_matrixFrobeniusNorm (A : Matrix m n ℝ) :
    matrixFrobeniusNorm A ^ 2 = matrixFrobeniusSq A :=
  Real.sq_sqrt (matrixFrobeniusSq_nonneg A)

/-- Frobenius norm of the zero matrix is zero. -/
@[simp, grind =]
theorem matrixFrobeniusNorm_zero : matrixFrobeniusNorm (0 : Matrix m n ℝ) = 0 := by
  simp [matrixFrobeniusNorm_def]

/-- Negation invariance of `MeasureTheory.matrixFrobeniusNorm`. -/
@[simp, grind =]
theorem matrixFrobeniusNorm_neg (A : Matrix m n ℝ) :
    matrixFrobeniusNorm (-A) = matrixFrobeniusNorm A := by
  simp [matrixFrobeniusNorm_def]

/-- Absolute homogeneity of `MeasureTheory.matrixFrobeniusNorm`. -/
@[simp, grind =]
theorem matrixFrobeniusNorm_smul (c : ℝ) (A : Matrix m n ℝ) :
    matrixFrobeniusNorm (c • A) = |c| * matrixFrobeniusNorm A := by
  rw [matrixFrobeniusNorm_def, matrixFrobeniusSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, matrixFrobeniusNorm_def]

/-- Transpose invariance of `MeasureTheory.matrixFrobeniusNorm`. -/
@[simp, grind =]
theorem matrixFrobeniusNorm_transpose (A : Matrix m n ℝ) :
    matrixFrobeniusNorm Aᵀ = matrixFrobeniusNorm A := by
  simp [matrixFrobeniusNorm_def]

/-- Definiteness of `MeasureTheory.matrixFrobeniusNorm`. -/
@[simp, grind =]
theorem matrixFrobeniusNorm_eq_zero_iff (A : Matrix m n ℝ) :
    matrixFrobeniusNorm A = 0 ↔ A = 0 := by
  rw [matrixFrobeniusNorm_def, Real.sqrt_eq_zero (matrixFrobeniusSq_nonneg A),
    matrixFrobeniusSq_eq_zero_iff]

/-- Positivity characterization of `MeasureTheory.matrixFrobeniusNorm`. -/
theorem matrixFrobeniusNorm_pos_iff (A : Matrix m n ℝ) :
    0 < matrixFrobeniusNorm A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (matrixFrobeniusNorm_nonneg A), ne_comm, not_iff_not,
    matrixFrobeniusNorm_eq_zero_iff]

/-- Symmetry of the Frobenius distance between two matrices. -/
theorem matrixFrobeniusNorm_sub_comm (A B : Matrix m n ℝ) :
    matrixFrobeniusNorm (A - B) = matrixFrobeniusNorm (B - A) := by
  rw [matrixFrobeniusNorm_def, matrixFrobeniusSq_sub_comm, matrixFrobeniusNorm_def]

/-- Each entry is bounded in absolute value by the Frobenius norm. -/
theorem abs_apply_le_matrixFrobeniusNorm (A : Matrix m n ℝ) (i : m) (j : n) :
    |A i j| ≤ matrixFrobeniusNorm A := by
  rw [← Real.sqrt_sq_eq_abs, matrixFrobeniusNorm_def]
  exact Real.sqrt_le_sqrt (sq_apply_le_matrixFrobeniusSq A i j)

/-- Triangle inequality for `MeasureTheory.matrixFrobeniusNorm`, proved directly by
Cauchy–Schwarz on entries. -/
theorem matrixFrobeniusNorm_add_le (A B : Matrix m n ℝ) :
    matrixFrobeniusNorm (A + B) ≤ matrixFrobeniusNorm A + matrixFrobeniusNorm B := by
  rw [matrixFrobeniusNorm_def, Real.sqrt_le_iff]
  refine ⟨add_nonneg (matrixFrobeniusNorm_nonneg A) (matrixFrobeniusNorm_nonneg B), ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
    (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
  have hsumA : ∑ p : m × n, A p.1 p.2 ^ 2 = matrixFrobeniusSq A := by
    rw [Fintype.sum_prod_type, matrixFrobeniusSq_def]
  have hsumB : ∑ p : m × n, B p.1 p.2 ^ 2 = matrixFrobeniusSq B := by
    rw [Fintype.sum_prod_type, matrixFrobeniusSq_def]
  have hprod : ∑ p : m × n, A p.1 p.2 * B p.1 p.2 ≤
      matrixFrobeniusNorm A * matrixFrobeniusNorm B := by
    rw [hsumA, hsumB, ← sq_matrixFrobeniusNorm A, ← sq_matrixFrobeniusNorm B, ← mul_pow] at hcs
    exact (abs_le_of_sq_le_sq' hcs
      (mul_nonneg (matrixFrobeniusNorm_nonneg A) (matrixFrobeniusNorm_nonneg B))).2
  calc
    matrixFrobeniusSq (A + B)
        = ∑ p : m × n, (A p.1 p.2 + B p.1 p.2) ^ 2 := by
          rw [matrixFrobeniusSq_def, Fintype.sum_prod_type]; rfl
    _ = (∑ p : m × n, A p.1 p.2 ^ 2) + 2 * (∑ p : m × n, A p.1 p.2 * B p.1 p.2) +
          (∑ p : m × n, B p.1 p.2 ^ 2) := by
          simp_rw [add_sq, mul_assoc]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (matrixFrobeniusNorm A + matrixFrobeniusNorm B) ^ 2 := by
          rw [hsumA, hsumB, add_sq, sq_matrixFrobeniusNorm, sq_matrixFrobeniusNorm]; linarith

/-- Triangle inequality for the Frobenius norm of a difference. -/
theorem matrixFrobeniusNorm_sub_le (A B : Matrix m n ℝ) :
    matrixFrobeniusNorm (A - B) ≤ matrixFrobeniusNorm A + matrixFrobeniusNorm B := by
  simpa only [sub_eq_add_neg, matrixFrobeniusNorm_neg] using matrixFrobeniusNorm_add_le A (-B)

/-- Reverse triangle inequality for `MeasureTheory.matrixFrobeniusNorm`. -/
theorem abs_matrixFrobeniusNorm_sub_le (A B : Matrix m n ℝ) :
    |matrixFrobeniusNorm A - matrixFrobeniusNorm B| ≤ matrixFrobeniusNorm (A - B) := by
  rw [abs_sub_le_iff]
  exact ⟨by have h := matrixFrobeniusNorm_add_le (A - B) B; rw [sub_add_cancel] at h; linarith,
    by have h := matrixFrobeniusNorm_add_le (B - A) A
       rw [sub_add_cancel, matrixFrobeniusNorm_sub_comm] at h; linarith⟩

/-- Submultiplicativity of `MeasureTheory.matrixFrobeniusNorm`:
`‖A * B‖_F ≤ ‖A‖_F * ‖B‖_F`. -/
theorem matrixFrobeniusNorm_mul_le (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    matrixFrobeniusNorm (A * B) ≤ matrixFrobeniusNorm A * matrixFrobeniusNorm B := by
  rw [matrixFrobeniusNorm_def, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (matrixFrobeniusNorm_nonneg A) (matrixFrobeniusNorm_nonneg B), ?_⟩
  have hcs (i : l) (k : n) : (A * B) i k ^ 2 ≤ (∑ j : m, A i j ^ 2) * (∑ j : m, B j k ^ 2) := by
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ B j k)
  calc
    matrixFrobeniusSq (A * B)
        ≤ ∑ i : l, ∑ k : n, (∑ j : m, A i j ^ 2) * (∑ j : m, B j k ^ 2) := by
          rw [matrixFrobeniusSq_def]
          exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hcs i k
    _ = (∑ i : l, ∑ j : m, A i j ^ 2) * (∑ k : n, ∑ j : m, B j k ^ 2) := by
          rw [Finset.sum_mul_sum]
    _ = (matrixFrobeniusNorm A * matrixFrobeniusNorm B) ^ 2 := by
          rw [mul_pow, sq_matrixFrobeniusNorm, sq_matrixFrobeniusNorm, matrixFrobeniusSq_def,
            matrixFrobeniusSq_def,
            Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j k ↦ B j k ^ 2)]

/-- Matrix-vector Euclidean norm bound: `‖A *ᵥ u‖₂ ≤ ‖A‖_F * ‖u‖₂` for `u : EuclideanSpace ℝ n`.
-/
theorem matrixFrobeniusNorm_mulVec_le (A : Matrix m n ℝ) (u : EuclideanSpace ℝ n) :
    ‖WithLp.toLp 2 (A *ᵥ u)‖ ≤ matrixFrobeniusNorm A * ‖u‖ := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (matrixFrobeniusNorm_nonneg A) (norm_nonneg u), ?_⟩
  have hcs (i : m) : (A *ᵥ u) i ^ 2 ≤ (∑ j : n, A i j ^ 2) * ∑ j : n, u j ^ 2 := by
    simpa [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ u j)
  calc
    ∑ i : m, ‖(WithLp.toLp 2 (A *ᵥ u)) i‖ ^ 2
        ≤ ∑ i : m, (∑ j : n, A i j ^ 2) * ∑ j : n, u j ^ 2 := by
          simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcs i
    _ = (matrixFrobeniusNorm A * ‖u‖) ^ 2 := by
          rw [← Finset.sum_mul, mul_pow, sq_matrixFrobeniusNorm, matrixFrobeniusSq_def,
            PiLp.norm_sq_eq_of_L2]; simp

/-- Matrix-vector Euclidean norm bound for a raw vector `u : n → ℝ` wrapped in `WithLp.toLp 2`.
-/
theorem matrixFrobeniusNorm_mulVec_toLp_le (A : Matrix m n ℝ) (u : n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ u)‖ ≤ matrixFrobeniusNorm A * ‖WithLp.toLp 2 u‖ :=
  matrixFrobeniusNorm_mulVec_le A (WithLp.toLp 2 u)

/-- Frobenius norm of a matrix formed by replicating a column `u : m → ℝ` across `ι`. -/
theorem matrixFrobeniusNorm_replicateCol (ι : Type*) [Fintype ι] (u : m → ℝ) :
    matrixFrobeniusNorm (Matrix.replicateCol ι u) =
      Real.sqrt (Fintype.card ι : ℝ) * ‖WithLp.toLp 2 u‖ := by
  have hsq : matrixFrobeniusSq (Matrix.replicateCol ι u) =
      (Fintype.card ι : ℝ) * ‖WithLp.toLp 2 u‖ ^ 2 := by
    rw [matrixFrobeniusSq_def, PiLp.norm_sq_eq_of_L2]
    simp [Matrix.replicateCol_apply, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [matrixFrobeniusNorm_def, hsq, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Frobenius norm of a single-column matrix `Matrix.replicateCol (Fin 1) u` equals the Euclidean
norm `‖WithLp.toLp 2 u‖`. -/
@[simp, grind =]
theorem matrixFrobeniusNorm_replicateCol_fin_one (u : m → ℝ) :
    matrixFrobeniusNorm (Matrix.replicateCol (Fin 1) u) = ‖WithLp.toLp 2 u‖ := by
  simp [matrixFrobeniusNorm_replicateCol]

/-- Frobenius norm of a single-row matrix `Matrix.replicateRow (Fin 1) u` equals the Euclidean
norm `‖WithLp.toLp 2 u‖`. -/
@[simp, grind =]
theorem matrixFrobeniusNorm_replicateRow_fin_one (u : n → ℝ) :
    matrixFrobeniusNorm (Matrix.replicateRow (Fin 1) u) = ‖WithLp.toLp 2 u‖ := by
  rw [matrixFrobeniusNorm_def, matrixFrobeniusSq_def, PiLp.norm_eq_of_L2]
  simp [Matrix.replicateRow_apply]

/-- Extracting a submatrix along injective row and column maps does not increase
`MeasureTheory.matrixFrobeniusNorm`. -/
theorem matrixFrobeniusNorm_submatrix_le (A : Matrix m n ℝ) {f : m' → m} {g : n' → n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    matrixFrobeniusNorm (A.submatrix f g) ≤ matrixFrobeniusNorm A :=
  Real.sqrt_le_sqrt (matrixFrobeniusSq_submatrix_le A hf hg)

/-- Reindexing rows and columns by equivalences preserves `MeasureTheory.matrixFrobeniusNorm`. -/
theorem matrixFrobeniusNorm_submatrix_equiv (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    matrixFrobeniusNorm (A.submatrix e₁ e₂) = matrixFrobeniusNorm A := by
  rw [matrixFrobeniusNorm_def, matrixFrobeniusSq_submatrix_equiv, matrixFrobeniusNorm_def]

/-- The Euclidean norm of any column `j` of `A` is bounded by `MeasureTheory.matrixFrobeniusNorm A`.
-/
theorem norm_col_toLp_le_matrixFrobeniusNorm (A : Matrix m n ℝ) (j : n) :
    ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ≤ matrixFrobeniusNorm A := by
  rw [← matrixFrobeniusNorm_replicateCol_fin_one (fun i ↦ A i j)]
  exact matrixFrobeniusNorm_submatrix_le A Function.injective_id fun _ _ _ ↦ Subsingleton.elim _ _

open scoped Matrix.Norms.Frobenius in
/-- Scoped bridge identifying `MeasureTheory.matrixFrobeniusNorm A` with Mathlib's scoped
Frobenius norm `‖A‖`. -/
theorem matrixFrobeniusNorm_eq_norm (A : Matrix m n ℝ) :
    matrixFrobeniusNorm A = ‖A‖ := by
  rw [matrixFrobeniusNorm_def, matrixFrobeniusSq_def, Matrix.frobenius_norm_def,
    ← Real.sqrt_eq_rpow]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

end Frobenius

/-! ### 2. Stochastic Boundedness in Norm and `TendstoInMeasure` Calculus -/

section StochBounded

variable {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma tendstoInMeasure_zero_of_norm_le [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {f : ℕ → Ω → E} {g : ℕ → Ω → F} (hg : TendstoInMeasure P g atTop 0)
    (hle : ∀ᶠ n in atTop, ∀ ω, ‖f n ω‖ ≤ ‖g n ω‖) :
    TendstoInMeasure P f atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg ε hε)
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hle] with n hn
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
  exact hω.trans (hn ω)

private lemma tendstoInMeasure_zero_add [SeminormedAddCommGroup E] {f g : ℕ → Ω → E}
    (hf : TendstoInMeasure P f atTop 0) (hg : TendstoInMeasure P g atTop 0) :
    TendstoInMeasure P (fun n ω ↦ f n ω + g n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have hsum : Tendsto (fun n ↦ P {ω | ε / 2 ≤ ‖f n ω - 0‖} + P {ω | ε / 2 ≤ ‖g n ω - 0‖})
      atTop (𝓝 (0 + 0)) :=
    (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  rw [zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) fun n ↦ ?_
  have hsub : {ω | ε ≤ ‖f n ω + g n ω - 0‖} ⊆
      {ω | ε / 2 ≤ ‖f n ω - 0‖} ∪ {ω | ε / 2 ≤ ‖g n ω - 0‖} := fun ω hω ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero] at hω ⊢
    by_contra! hlt
    linarith [norm_add_le (f n ω) (g n ω), hlt.1, hlt.2]
  exact (measure_mono hsub).trans (measure_union_le _ _)

private lemma tendstoInMeasure_sq_zero_iff {f : ℕ → Ω → ℝ} :
    TendstoInMeasure P (fun n ω ↦ f n ω ^ 2) atTop 0 ↔ TendstoInMeasure P f atTop 0 := by
  simp only [tendstoInMeasure_iff_norm, Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_pow]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · convert h (ε ^ 2) (sq_pos_of_pos hε) using 3 with n; ext ω
    exact ⟨fun hle ↦ (sq_le_sq₀ hε.le (abs_nonneg _)).mpr hle,
      fun hle ↦ (sq_le_sq₀ hε.le (abs_nonneg _)).mp hle⟩
  · convert h (Real.sqrt ε) (Real.sqrt_pos.mpr hε) using 3 with n; ext ω
    exact (Real.sqrt_le_left (abs_nonneg _)).symm

private lemma tendstoInMeasure_matrixFrobeniusNorm_of_entrywise {m n : Type*} [Fintype m]
    [Fintype n] {A : ℕ → Ω → Matrix m n ℝ}
    (hA : ∀ i j, TendstoInMeasure P (fun k ω ↦ A k ω i j) atTop 0) :
    TendstoInMeasure P (fun k ω ↦ matrixFrobeniusNorm (A k ω)) atTop 0 := by
  classical
  have hsq : TendstoInMeasure P (fun k ω ↦ matrixFrobeniusSq (A k ω)) atTop 0 := by
    simp only [matrixFrobeniusSq_def]
    induction (Finset.univ : Finset m) using Finset.induction_on with
    | empty => rw [tendstoInMeasure_iff_norm]; intro ε hε; simp [hε.not_ge]
    | insert i _ hi ih =>
      simp only [Finset.sum_insert hi]
      refine tendstoInMeasure_zero_add ?_ ih
      induction (Finset.univ : Finset n) using Finset.induction_on with
      | empty => rw [tendstoInMeasure_iff_norm]; intro ε hε; simp [hε.not_ge]
      | insert j _ hj iht =>
        simp only [Finset.sum_insert hj]
        exact tendstoInMeasure_zero_add (tendstoInMeasure_sq_zero_iff.mpr (hA i j)) iht
  exact tendstoInMeasure_sq_zero_iff.mp (by simpa only [sq_matrixFrobeniusNorm] using hsq)

/-- A sequence `X : ℕ → Ω → E` in a normed group is stochastically bounded ($O_P(1)$) under `P`
if for every `ε > 0`, there exists `M > 0` such that `P {ω | M ≤ ‖X n ω‖} ≤ ENNReal.ofReal ε`
for all sufficiently large `n`. -/
def IsStochBoundedNorm (P : Measure Ω) {E : Type*} [NormedAddCommGroup E]
    (X : ℕ → Ω → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ᶠ n in atTop, P {ω | M ≤ ‖X n ω‖} ≤ ENNReal.ofReal ε

/-- Function-level unfolding of `MeasureTheory.IsStochBoundedNorm`. -/
theorem isStochBoundedNorm_def (P : Measure Ω) {E : Type*} [NormedAddCommGroup E]
    (X : ℕ → Ω → E) :
    IsStochBoundedNorm P X =
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
        ∀ᶠ n in atTop, P {ω | M ≤ ‖X n ω‖} ≤ ENNReal.ofReal ε := by rfl

/-- Characterization of `MeasureTheory.IsStochBoundedNorm`. -/
theorem isStochBoundedNorm_iff (P : Measure Ω) {E : Type*} [NormedAddCommGroup E]
    (X : ℕ → Ω → E) :
    IsStochBoundedNorm P X ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
        ∀ᶠ n in atTop, P {ω | M ≤ ‖X n ω‖} ≤ ENNReal.ofReal ε := by rfl

/-- Every constant sequence in a normed group is stochastically bounded under any measure. -/
theorem isStochBoundedNorm_const (P : Measure Ω) [NormedAddCommGroup E] (c : E) :
    IsStochBoundedNorm P (fun _ _ ↦ c) := by
  intro ε _
  refine ⟨‖c‖ + 1, by positivity, Eventually.of_forall fun _ ↦ ?_⟩
  have hempty : {ω : Ω | ‖c‖ + 1 ≤ ‖c‖} = ∅ := by ext ω; simp [not_le.mpr (lt_add_one ‖c‖)]
  rw [hempty]; simp

/-- Stochastic boundedness is preserved under eventual pointwise norm domination (up to a
constant factor). -/
theorem IsStochBoundedNorm.mono_norm [NormedAddCommGroup E] [NormedAddCommGroup F]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → F} (hX : IsStochBoundedNorm P X) {C : ℝ}
    (hle : ∀ᶠ n in atTop, ∀ ω, ‖Y n ω‖ ≤ C * ‖X n ω‖) :
    IsStochBoundedNorm P Y := by
  by_cases hC : C ≤ 0
  · intro ε _
    refine ⟨1, zero_lt_one, hle.mono fun n hn ↦ ?_⟩
    have hempty : {ω | (1 : ℝ) ≤ ‖Y n ω‖} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [(hn ω).trans (mul_nonpos_of_nonpos_of_nonneg hC (norm_nonneg _))]
    rw [hempty]; simp
  · push Not at hC
    intro ε hε
    obtain ⟨M, hM, hMX⟩ := hX ε hε
    refine ⟨C * M, mul_pos hC hM, (hle.and hMX).mono fun n ⟨hn_le, hnX⟩ ↦ ?_⟩
    refine (measure_mono fun ω hω ↦ ?_).trans hnX
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact le_of_mul_le_mul_left (hω.trans (hn_le ω)) hC

/-- Negation preserves stochastic boundedness. -/
theorem IsStochBoundedNorm.neg [NormedAddCommGroup E] {X : ℕ → Ω → E}
    (hX : IsStochBoundedNorm P X) :
    IsStochBoundedNorm P (fun n ω ↦ -X n ω) := by
  simpa only [isStochBoundedNorm_iff, norm_neg] using hX

/-- Private helper: union bound splitting `ε` into `ε / 2 + ε / 2`. -/
private lemma measure_mono_union_half {S A B : Set Ω} {ε : ℝ} (hε : 0 < ε) (hsub : S ⊆ A ∪ B)
    (hA : P A ≤ ENNReal.ofReal (ε / 2)) (hB : P B ≤ ENNReal.ofReal (ε / 2)) :
    P S ≤ ENNReal.ofReal ε := by
  calc
    P S ≤ P A + P B := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hA hB
    _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- The sum of two stochastically bounded sequences is stochastically bounded. -/
theorem IsStochBoundedNorm.add [NormedAddCommGroup E] {X Y : ℕ → Ω → E}
    (hX : IsStochBoundedNorm P X) (hY : IsStochBoundedNorm P Y) :
    IsStochBoundedNorm P (fun n ω ↦ X n ω + Y n ω) := by
  intro ε hε
  obtain ⟨MX, hMX_pos, hMX⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨MY, hMY_pos, hMY⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨MX + MY, add_pos hMX_pos hMY_pos, (hMX.and hMY).mono fun n ⟨hnX, hnY⟩ ↦
    measure_mono_union_half hε (fun ω hω ↦ ?_) hnX hnY⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  linarith [norm_add_le (X n ω) (Y n ω), hlt.1, hlt.2]

/-- The difference of two stochastically bounded sequences is stochastically bounded. -/
theorem IsStochBoundedNorm.sub [NormedAddCommGroup E] {X Y : ℕ → Ω → E}
    (hX : IsStochBoundedNorm P X) (hY : IsStochBoundedNorm P Y) :
    IsStochBoundedNorm P (fun n ω ↦ X n ω - Y n ω) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Constant scalar multiplication preserves stochastic boundedness. -/
theorem IsStochBoundedNorm.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {X : ℕ → Ω → E} (hX : IsStochBoundedNorm P X) (c : 𝕜) :
    IsStochBoundedNorm P (fun n ω ↦ c • X n ω) :=
  hX.mono_norm (C := ‖c‖) (Eventually.of_forall fun _ ω ↦ (norm_smul c (X _ ω)).le)

/-- Product of two stochastically bounded real-valued sequences is stochastically bounded. -/
theorem IsStochBoundedNorm.mul_real {X Y : ℕ → Ω → ℝ}
    (hX : IsStochBoundedNorm P X) (hY : IsStochBoundedNorm P Y) :
    IsStochBoundedNorm P (fun n ω ↦ X n ω * Y n ω) := by
  intro ε hε
  obtain ⟨MX, hMX_pos, hMX⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨MY, hMY_pos, hMY⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨MX * MY, mul_pos hMX_pos hMY_pos, (hMX.and hMY).mono fun n ⟨hnX, hnY⟩ ↦
    measure_mono_union_half hε (fun ω hω ↦ ?_) hnX hnY⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, norm_mul] at hω ⊢
  by_contra! hlt
  linarith [mul_lt_mul'' hlt.1 hlt.2 (norm_nonneg _) (norm_nonneg _)]

/-- Any sequence converging to zero in measure is stochastically bounded. -/
theorem IsStochBoundedNorm.of_tendstoInMeasure_zero [NormedAddCommGroup E] {X : ℕ → Ω → E}
    (hX : TendstoInMeasure P X atTop 0) :
    IsStochBoundedNorm P X := by
  rw [tendstoInMeasure_iff_norm] at hX
  intro ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp (hX 1 zero_lt_one)) (ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.mpr hε)
  exact eventually_atTop.mpr ⟨N, fun n hn ↦ by simpa only [Pi.zero_apply, sub_zero] using hN n hn⟩

/-- Any sequence converging in measure to a constant limit `c` is stochastically bounded. -/
theorem IsStochBoundedNorm.of_tendstoInMeasure_const [NormedAddCommGroup E] {X : ℕ → Ω → E}
    {c : E} (hX : TendstoInMeasure P X atTop (fun _ ↦ c)) :
    IsStochBoundedNorm P X := by
  have hdiff : TendstoInMeasure P (fun n ω ↦ X n ω - c) atTop 0 := by
    simpa only [tendstoInMeasure_iff_norm, Pi.zero_apply, sub_zero] using
      (tendstoInMeasure_iff_norm.mp hX)
  simpa only [sub_add_cancel] using
    (IsStochBoundedNorm.of_tendstoInMeasure_zero hdiff).add (isStochBoundedNorm_const P c)

/-- Transfer of stochastic boundedness across a difference converging to zero in measure. -/
theorem IsStochBoundedNorm.congr_of_tendstoInMeasure_sub [NormedAddCommGroup E]
    {X Y : ℕ → Ω → E} (hXY : TendstoInMeasure P (fun n ω ↦ X n ω - Y n ω) atTop 0)
    (hY : IsStochBoundedNorm P Y) :
    IsStochBoundedNorm P X := by
  simpa only [sub_add_cancel] using (IsStochBoundedNorm.of_tendstoInMeasure_zero hXY).add hY

/-- Symmetric characterization of stochastic boundedness across a difference converging to zero in
measure. -/
theorem isStochBoundedNorm_congr_of_tendstoInMeasure_sub [NormedAddCommGroup E]
    {X Y : ℕ → Ω → E} (hXY : TendstoInMeasure P (fun n ω ↦ X n ω - Y n ω) atTop 0) :
    IsStochBoundedNorm P X ↔ IsStochBoundedNorm P Y := by
  refine ⟨fun hX ↦ ?_, fun hY ↦ IsStochBoundedNorm.congr_of_tendstoInMeasure_sub hXY hY⟩
  have hYX : TendstoInMeasure P (fun n ω ↦ Y n ω - X n ω) atTop 0 :=
    tendstoInMeasure_zero_of_norm_le hXY (Eventually.of_forall fun n ω ↦ by rw [norm_sub_rev])
  exact IsStochBoundedNorm.congr_of_tendstoInMeasure_sub hYX hX

/-- Product principle $O_P(1) \cdot o_P(1) = o_P(1)$ for real-valued sequences under an arbitrary
measure. -/
theorem IsStochBoundedNorm.tendstoInMeasure_mul_zero {f g : ℕ → Ω → ℝ}
    (hf : IsStochBoundedNorm P f) (hg : TendstoInMeasure P g atTop 0) :
    TendstoInMeasure P (fun n ω ↦ f n ω * g n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hg ⊢
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  let r : ℝ := if δ = ⊤ then 1 else δ.toReal / 2
  have hr_pos : 0 < r := by
    by_cases htop : δ = ⊤ <;> simp [r, htop, ENNReal.toReal_pos, hδ.ne']
  have hr_le : ENNReal.ofReal r ≤ δ / 2 := by
    by_cases htop : δ = ⊤
    · have hr_eq : r = 1 := by simp [r, htop]
      rw [hr_eq, htop, ENNReal.top_div_of_lt_top (by simp)]; exact le_top
    · simp only [r, htop, ↓reduceIte]
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_toReal htop, ENNReal.ofReal_ofNat]
  obtain ⟨M, hM_pos, hMf⟩ := hf r hr_pos
  obtain ⟨N₂, hN₂⟩ := (ENNReal.tendsto_atTop_zero.mp (hg (ε / M) (div_pos hε hM_pos))) (δ / 2)
    (ENNReal.half_pos hδ.ne')
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hMf
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hsub : {ω | ε ≤ ‖f n ω * g n ω - 0‖} ⊆
      {ω | M ≤ ‖f n ω‖} ∪ {ω | ε / M ≤ ‖g n ω - 0‖} := fun ω hω ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero, norm_mul] at hω ⊢
    by_contra! hlt
    have hmul : ‖f n ω‖ * ‖g n ω‖ < M * (ε / M) :=
      mul_lt_mul'' hlt.1 hlt.2 (norm_nonneg _) (norm_nonneg _)
    rw [mul_div_cancel₀ _ hM_pos.ne'] at hmul
    linarith
  calc
    P {ω | ε ≤ ‖f n ω * g n ω - 0‖}
        ≤ P {ω | M ≤ ‖f n ω‖} + P {ω | ε / M ≤ ‖g n ω - 0‖} :=
          (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal r + δ / 2 :=
          add_le_add (hN₁ n (le_trans (le_max_left _ _) hn))
            (hN₂ n (le_trans (le_max_right _ _) hn))
    _ ≤ δ / 2 + δ / 2 := add_le_add hr_le le_rfl
    _ = δ := ENNReal.add_halves δ

/-- Scalar product principle $O_P(1) \cdot o_P(1) = o_P(1)$ for a real-valued stochastically
bounded multiplier acting on a normed-group sequence converging to zero in measure. -/
theorem IsStochBoundedNorm.tendstoInMeasure_smul_zero [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → Ω → ℝ} {X : ℕ → Ω → E} (hf : IsStochBoundedNorm P f)
    (hX : TendstoInMeasure P X atTop 0) :
    TendstoInMeasure P (fun n ω ↦ f n ω • X n ω) atTop 0 := by
  have hX_norm : TendstoInMeasure P (fun n ω ↦ ‖X n ω‖) atTop 0 :=
    tendstoInMeasure_zero_of_norm_le hX (Eventually.of_forall fun _ _ ↦ by simp)
  exact tendstoInMeasure_zero_of_norm_le (hf.tendstoInMeasure_mul_zero hX_norm)
    (Eventually.of_forall fun _ _ ↦ by simp only [norm_smul, Real.norm_eq_abs, norm_mul, abs_norm,
      le_refl])

open scoped Matrix.Norms.Frobenius in
/-- Scoped equivalence between stochastic boundedness of `MeasureTheory.matrixFrobeniusNorm` and
stochastic boundedness in `Matrix p q ℝ` under `Matrix.Norms.Frobenius`. -/
theorem isStochBoundedNorm_matrixFrobeniusNorm_iff {p q : Type*} [Fintype p] [Fintype q]
    (U : ℕ → Ω → Matrix p q ℝ) :
    IsStochBoundedNorm P (fun n ω ↦ matrixFrobeniusNorm (U n ω)) ↔ IsStochBoundedNorm P U := by
  simp only [isStochBoundedNorm_iff]
  refine forall₂_congr fun ε _ ↦ exists_congr fun M ↦ and_congr_right fun _ ↦
    eventually_congr (Eventually.of_forall fun n ↦ ?_)
  suffices hset : {ω | M ≤ ‖matrixFrobeniusNorm (U n ω)‖} = {ω | M ≤ ‖U n ω‖} by rw [hset]
  ext ω
  simp only [Set.mem_ofPred_eq, matrixFrobeniusNorm_eq_norm, Real.norm_eq_abs, abs_norm]

end StochBounded

/-- Private helper: norm monotonicity for nonnegative reals. -/
private lemma real_norm_le_norm_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : ‖a‖ ≤ ‖b‖ := by
  rw [Real.norm_of_nonneg ha, Real.norm_eq_abs]
  exact h.trans (le_abs_self b)

/-! ### 3. Normalized Frobenius Boundedness and `ApproxEquivInProb` -/

section ApproxEquiv

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Normalized Frobenius stochastic boundedness of a matrix sequence
`X : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ`: $(N(n))^{-1/2} \|X_n\|_F = O_P(1)$. -/
def IsStochBoundedFrobNorm (P : Measure Ω) {N : ℕ → ℕ} {p : Type*} [Fintype p]
    (X : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ᶠ n in atTop,
      P {ω | M ≤ (Real.sqrt (N n : ℝ))⁻¹ * matrixFrobeniusNorm (X n ω)} ≤ ENNReal.ofReal ε

/-- Two sequences of random matrices `X, Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ` are
asymptotically equivalent in probability under `P` if
$(N(n))^{-1/2} \|X_n - Y_n\|_F \xrightarrow{P} 0$ as $n \to \infty$. -/
def ApproxEquivInProb (P : Measure Ω) {N : ℕ → ℕ} {p : Type*} [Fintype p]
    (X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ) : Prop :=
  TendstoInMeasure P
    (fun n ω ↦ (Real.sqrt (N n : ℝ))⁻¹ * matrixFrobeniusNorm (X n ω - Y n ω)) atTop 0

variable {p q : Type*} [Fintype p] [Fintype q] {P : Measure Ω} {N : ℕ → ℕ}

private lemma norm_inv_sqrt_mul_frob_le {k : ℕ} {A : Matrix (Fin k) p ℝ} {b : ℝ}
    (h : (Real.sqrt (k : ℝ))⁻¹ * matrixFrobeniusNorm A ≤ b) :
    ‖(Real.sqrt (k : ℝ))⁻¹ * matrixFrobeniusNorm A‖ ≤ ‖b‖ :=
  real_norm_le_norm_of_nonneg
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (matrixFrobeniusNorm_nonneg _)) h

private lemma scaled_frob_add_le (k : ℕ) (A B : Matrix (Fin k) p ℝ) :
    (Real.sqrt (k : ℝ))⁻¹ * matrixFrobeniusNorm (A + B) ≤
      (Real.sqrt (k : ℝ))⁻¹ * matrixFrobeniusNorm A +
        (Real.sqrt (k : ℝ))⁻¹ * matrixFrobeniusNorm B := by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (matrixFrobeniusNorm_add_le A B)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Function-level unfolding of `MeasureTheory.IsStochBoundedFrobNorm`. -/
theorem isStochBoundedFrobNorm_def (P : Measure Ω)
    (X : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ) :
    IsStochBoundedFrobNorm P X =
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
        ∀ᶠ n in atTop,
          P {ω | M ≤ (Real.sqrt (N n : ℝ))⁻¹ * matrixFrobeniusNorm (X n ω)} ≤
            ENNReal.ofReal ε := by rfl

/-- Characterization of `MeasureTheory.IsStochBoundedFrobNorm`. -/
theorem isStochBoundedFrobNorm_iff (P : Measure Ω)
    (X : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ) :
    IsStochBoundedFrobNorm P X ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
        ∀ᶠ n in atTop,
          P {ω | M ≤ (Real.sqrt (N n : ℝ))⁻¹ * matrixFrobeniusNorm (X n ω)} ≤
            ENNReal.ofReal ε := by rfl

/-- `MeasureTheory.IsStochBoundedFrobNorm` coincides with `MeasureTheory.IsStochBoundedNorm` on the
normalized Frobenius norm sequence. -/
theorem isStochBoundedFrobNorm_iff_isStochBoundedNorm (P : Measure Ω)
    (X : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ) :
    IsStochBoundedFrobNorm P X ↔
      IsStochBoundedNorm P (fun n ω ↦ (Real.sqrt (N n : ℝ))⁻¹ * matrixFrobeniusNorm (X n ω)) := by
  simp only [isStochBoundedFrobNorm_iff, isStochBoundedNorm_iff]
  refine forall₂_congr fun ε _ ↦ exists_congr fun M ↦ and_congr_right fun _ ↦
    eventually_congr (Eventually.of_forall fun n ↦ ?_)
  suffices hset :
      {ω | M ≤ (Real.sqrt (N n : ℝ))⁻¹ * matrixFrobeniusNorm (X n ω)} =
        {ω | M ≤ ‖(Real.sqrt (N n : ℝ))⁻¹ * matrixFrobeniusNorm (X n ω)‖} by rw [hset]
  ext ω
  simp only [Set.mem_ofPred_eq, Real.norm_of_nonneg
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (matrixFrobeniusNorm_nonneg _))]

/-- Deterministic normalized Frobenius norm bound implies `MeasureTheory.IsStochBoundedFrobNorm`.
-/
theorem isStochBoundedFrobNorm_of_const_bound (P : Measure Ω)
    {X : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ} {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ ω, (Real.sqrt (N n : ℝ))⁻¹ * matrixFrobeniusNorm (X n ω) ≤ C) :
    IsStochBoundedFrobNorm P X := by
  intro ε _
  refine ⟨max C 0 + 1, by positivity, hC.mono fun n hn ↦ ?_⟩
  have hempty : {ω | max C 0 + 1 ≤ (Real.sqrt (N n : ℝ))⁻¹ * matrixFrobeniusNorm (X n ω)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact (hn ω).trans_lt (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
  rw [hempty]; simp

/-- Uniform entrywise boundedness `|X n ω i j| ≤ C` implies `MeasureTheory.IsStochBoundedFrobNorm`.
-/
theorem isStochBoundedFrobNorm_of_entry_abs_le (P : Measure Ω)
    {X : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ} {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ ω i j, |X n ω i j| ≤ C) :
    IsStochBoundedFrobNorm P X := by
  refine isStochBoundedFrobNorm_of_const_bound P (C := Real.sqrt (Fintype.card p : ℝ) * max C 0)
    (hC.mono fun n hn ω ↦ ?_)
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hsq : matrixFrobeniusSq (X n ω) ≤ (N n : ℝ) * (Fintype.card p : ℝ) * (max C 0) ^ 2 := by
    rw [matrixFrobeniusSq_def]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) hC0).mpr ((hn ω i j).trans (le_max_left _ _))).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hnorm : matrixFrobeniusNorm (X n ω) ≤
      Real.sqrt (N n : ℝ) * (Real.sqrt (Fintype.card p : ℝ) * max C 0) := by
    rw [matrixFrobeniusNorm_def]
    refine (Real.sqrt_le_sqrt (by simpa only [mul_assoc] using hsq)).trans_eq ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hC0]
  have hinv : (Real.sqrt (N n : ℝ))⁻¹ * Real.sqrt (N n : ℝ) ≤ 1 := by
    by_cases h0 : Real.sqrt (N n : ℝ) = 0 <;> simp [h0]
  exact ((mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq
    (by ring)).trans (mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) hC0) hinv)

/-- Negation preserves normalized Frobenius stochastic boundedness. -/
theorem IsStochBoundedFrobNorm.neg {X : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (hX : IsStochBoundedFrobNorm P X) :
    IsStochBoundedFrobNorm P (fun n ω ↦ -X n ω) := by
  simpa only [isStochBoundedFrobNorm_iff, matrixFrobeniusNorm_neg] using hX

/-- Addition preserves normalized Frobenius stochastic boundedness. -/
theorem IsStochBoundedFrobNorm.add {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (hX : IsStochBoundedFrobNorm P X) (hY : IsStochBoundedFrobNorm P Y) :
    IsStochBoundedFrobNorm P (fun n ω ↦ X n ω + Y n ω) := by
  rw [isStochBoundedFrobNorm_iff_isStochBoundedNorm] at hX hY ⊢
  refine (hX.add hY).mono_norm (C := 1) (Eventually.of_forall fun n ω ↦ ?_)
  rw [one_mul]; exact norm_inv_sqrt_mul_frob_le (scaled_frob_add_le (N n) (X n ω) (Y n ω))

/-- Subtraction preserves normalized Frobenius stochastic boundedness. -/
theorem IsStochBoundedFrobNorm.sub {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (hX : IsStochBoundedFrobNorm P X) (hY : IsStochBoundedFrobNorm P Y) :
    IsStochBoundedFrobNorm P (fun n ω ↦ X n ω - Y n ω) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Scalar multiplication preserves normalized Frobenius stochastic boundedness. -/
theorem IsStochBoundedFrobNorm.smul {X : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (hX : IsStochBoundedFrobNorm P X) (c : ℝ) :
    IsStochBoundedFrobNorm P (fun n ω ↦ c • X n ω) := by
  rw [isStochBoundedFrobNorm_iff_isStochBoundedNorm] at hX ⊢
  refine (hX.const_smul c).mono_norm (C := 1) (Eventually.of_forall fun n ω ↦ ?_)
  have hs : 0 ≤ (Real.sqrt (N n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  simp only [smul_eq_mul, Real.norm_eq_abs, one_mul, abs_mul, abs_abs, matrixFrobeniusNorm_smul,
    abs_of_nonneg hs, abs_of_nonneg (matrixFrobeniusNorm_nonneg _)]
  exact le_of_eq (by ring)

/-- Extracting injective column slices preserves normalized Frobenius stochastic boundedness. -/
theorem IsStochBoundedFrobNorm.submatrix_cols {X : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (hX : IsStochBoundedFrobNorm P X) {f : q → p} (hf : Function.Injective f) :
    IsStochBoundedFrobNorm P (fun n ω ↦ (X n ω).submatrix id f) := by
  rw [isStochBoundedFrobNorm_iff_isStochBoundedNorm] at hX ⊢
  refine hX.mono_norm (C := 1) (Eventually.of_forall fun n ω ↦ ?_)
  rw [one_mul]
  exact norm_inv_sqrt_mul_frob_le (mul_le_mul_of_nonneg_left
    (matrixFrobeniusNorm_submatrix_le _ Function.injective_id hf)
    (inv_nonneg.mpr (Real.sqrt_nonneg _)))

/-- Function-level unfolding of `MeasureTheory.ApproxEquivInProb`. -/
theorem approxEquivInProb_def (P : Measure Ω) (X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ) :
    ApproxEquivInProb P X Y =
      TendstoInMeasure P
        (fun n ω ↦ (Real.sqrt (N n : ℝ))⁻¹ * matrixFrobeniusNorm (X n ω - Y n ω))
        atTop 0 := by rfl

/-- `simp` / `grind` characterization of `MeasureTheory.ApproxEquivInProb`. -/
@[simp, grind =]
theorem approxEquivInProb_iff (P : Measure Ω) (X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ) :
    ApproxEquivInProb P X Y ↔
      TendstoInMeasure P
        (fun n ω ↦ (Real.sqrt (N n : ℝ))⁻¹ * matrixFrobeniusNorm (X n ω - Y n ω))
        atTop 0 := by rfl

/-- Equivalence between `MeasureTheory.ApproxEquivInProb` and convergence in probability of the
mean squared error `(N n : ℝ)⁻¹ * matrixFrobeniusSq (X n ω - Y n ω)`. -/
theorem approxEquivInProb_iff_sq (P : Measure Ω) (X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ) :
    ApproxEquivInProb P X Y ↔
      TendstoInMeasure P
        (fun n ω ↦ (N n : ℝ)⁻¹ * matrixFrobeniusSq (X n ω - Y n ω)) atTop 0 := by
  rw [approxEquivInProb_iff, ← tendstoInMeasure_sq_zero_iff]
  simp_rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_matrixFrobeniusNorm]

/-- Transfer of `MeasureTheory.IsStochBoundedFrobNorm` across `MeasureTheory.ApproxEquivInProb`. -/
theorem IsStochBoundedFrobNorm.of_approxEquivInProb
    {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (hXY : ApproxEquivInProb P X Y) (hY : IsStochBoundedFrobNorm P Y) :
    IsStochBoundedFrobNorm P X := by
  rw [isStochBoundedFrobNorm_iff_isStochBoundedNorm] at hY ⊢
  refine ((IsStochBoundedNorm.of_tendstoInMeasure_zero hXY).add hY).mono_norm (C := 1)
    (Eventually.of_forall fun n ω ↦ ?_)
  rw [one_mul]
  simpa only [sub_add_cancel] using
    norm_inv_sqrt_mul_frob_le (scaled_frob_add_le (N n) (X n ω - Y n ω) (Y n ω))

namespace ApproxEquivInProb

/-- Reflexivity of asymptotic equivalence in probability. -/
theorem refl (P : Measure Ω) (X : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ) :
    ApproxEquivInProb P X X := by
  rw [approxEquivInProb_iff, tendstoInMeasure_iff_norm]; intro ε hε; simp [hε.not_ge]

/-- Symmetry of asymptotic equivalence in probability. -/
theorem symm {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (h : ApproxEquivInProb P X Y) : ApproxEquivInProb P Y X := by
  rw [approxEquivInProb_iff] at h ⊢; simpa only [matrixFrobeniusNorm_sub_comm] using h

/-- Congruence of `MeasureTheory.IsStochBoundedFrobNorm` across
`MeasureTheory.ApproxEquivInProb`. -/
theorem isStochBoundedFrobNorm_congr {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (hXY : ApproxEquivInProb P X Y) :
    IsStochBoundedFrobNorm P X ↔ IsStochBoundedFrobNorm P Y :=
  ⟨fun hX ↦ hX.of_approxEquivInProb hXY.symm, fun hY ↦ hY.of_approxEquivInProb hXY⟩

/-- Transitivity of asymptotic equivalence in probability. -/
theorem trans {X Y Z : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (hXY : ApproxEquivInProb P X Y) (hYZ : ApproxEquivInProb P Y Z) :
    ApproxEquivInProb P X Z := by
  rw [approxEquivInProb_iff] at hXY hYZ ⊢
  refine tendstoInMeasure_zero_of_norm_le (tendstoInMeasure_zero_add hXY hYZ)
    (Eventually.of_forall fun n ω ↦ ?_)
  simpa only [sub_add_sub_cancel] using
    norm_inv_sqrt_mul_frob_le (scaled_frob_add_le (N n) (X n ω - Y n ω) (Y n ω - Z n ω))

/-- Almost-everywhere congruence preserves asymptotic equivalence in probability. -/
protected theorem congr' {X X' Y Y' : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (hX : ∀ᶠ n in atTop, X n =ᵐ[P] X' n) (hY : ∀ᶠ n in atTop, Y n =ᵐ[P] Y' n)
    (h : ApproxEquivInProb P X Y) : ApproxEquivInProb P X' Y' := by
  rw [approxEquivInProb_iff] at h ⊢
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [hX, hY] with n hnX hnY
  filter_upwards [hnX, hnY] with ω hωX hωY; rw [hωX, hωY]

/-- Negation preserves asymptotic equivalence in probability. -/
theorem neg {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (h : ApproxEquivInProb P X Y) :
    ApproxEquivInProb P (fun n ω ↦ -X n ω) (fun n ω ↦ -Y n ω) := by
  rw [approxEquivInProb_iff] at h ⊢
  simpa only [neg_sub_neg, matrixFrobeniusNorm_sub_comm] using h

/-- Addition preserves asymptotic equivalence in probability. -/
theorem add {X₁ Y₁ X₂ Y₂ : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (h₁ : ApproxEquivInProb P X₁ Y₁) (h₂ : ApproxEquivInProb P X₂ Y₂) :
    ApproxEquivInProb P (fun n ω ↦ X₁ n ω + X₂ n ω) (fun n ω ↦ Y₁ n ω + Y₂ n ω) := by
  rw [approxEquivInProb_iff] at h₁ h₂ ⊢
  refine tendstoInMeasure_zero_of_norm_le (tendstoInMeasure_zero_add h₁ h₂)
    (Eventually.of_forall fun n ω ↦ ?_)
  simpa only [add_sub_add_comm] using
    norm_inv_sqrt_mul_frob_le (scaled_frob_add_le (N n) (X₁ n ω - Y₁ n ω) (X₂ n ω - Y₂ n ω))

/-- Subtraction preserves asymptotic equivalence in probability. -/
theorem sub {X₁ Y₁ X₂ Y₂ : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (h₁ : ApproxEquivInProb P X₁ Y₁) (h₂ : ApproxEquivInProb P X₂ Y₂) :
    ApproxEquivInProb P (fun n ω ↦ X₁ n ω - X₂ n ω) (fun n ω ↦ Y₁ n ω - Y₂ n ω) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Random scalar multiplication by a stochastically bounded real sequence preserves asymptotic
equivalence in probability. -/
theorem smul_of_isStochBounded {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (h : ApproxEquivInProb P X Y) {c : ℕ → Ω → ℝ} (hc : IsStochBoundedNorm P c) :
    ApproxEquivInProb P (fun n ω ↦ c n ω • X n ω) (fun n ω ↦ c n ω • Y n ω) := by
  rw [approxEquivInProb_iff] at h ⊢
  refine tendstoInMeasure_zero_of_norm_le (hc.tendstoInMeasure_mul_zero h)
    (Eventually.of_forall fun n ω ↦ ?_)
  have hs : 0 ≤ (Real.sqrt (N n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  simp only [← smul_sub, matrixFrobeniusNorm_smul, Real.norm_eq_abs, abs_mul, abs_abs,
    abs_of_nonneg hs, abs_of_nonneg (matrixFrobeniusNorm_nonneg _)]
  exact le_of_eq (by ring)

/-- Constant real scalar multiplication preserves asymptotic equivalence in probability. -/
theorem smul {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (h : ApproxEquivInProb P X Y) (c : ℝ) :
    ApproxEquivInProb P (fun n ω ↦ c • X n ω) (fun n ω ↦ c • Y n ω) :=
  h.smul_of_isStochBounded (isStochBoundedNorm_const P c)

/-- Finite sums preserve asymptotic equivalence in probability. -/
theorem finset_sum {ι : Type*} (s : Finset ι)
    {X Y : ι → (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (h : ∀ i ∈ s, ApproxEquivInProb P (X i) (Y i)) :
    ApproxEquivInProb P (fun n ω ↦ ∑ i ∈ s, X i n ω) (fun n ω ↦ ∑ i ∈ s, Y i n ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using refl P (fun _ _ ↦ 0)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Injective column slicing preserves asymptotic equivalence in probability. -/
theorem submatrix_cols {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (h : ApproxEquivInProb P X Y) {f : q → p} (hf : Function.Injective f) :
    ApproxEquivInProb P (fun n ω ↦ (X n ω).submatrix id f)
      (fun n ω ↦ (Y n ω).submatrix id f) := by
  rw [approxEquivInProb_iff] at h ⊢
  refine tendstoInMeasure_zero_of_norm_le h (Eventually.of_forall fun n ω ↦
    norm_inv_sqrt_mul_frob_le ?_)
  exact mul_le_mul_of_nonneg_left
    (matrixFrobeniusNorm_submatrix_le (X n ω - Y n ω) Function.injective_id hf)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Single-column slicing preserves asymptotic equivalence in probability (as `Fin (N n) × Fin 1`
matrices). -/
theorem col_slice {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (h : ApproxEquivInProb P X Y) (j : p) :
    ApproxEquivInProb P (fun n ω ↦ (X n ω).submatrix id (fun _ : Fin 1 ↦ j))
      (fun n ω ↦ (Y n ω).submatrix id (fun _ : Fin 1 ↦ j)) :=
  h.submatrix_cols fun _ _ _ ↦ Subsingleton.elim _ _

/-- Single-column slicing gives Euclidean-norm asymptotic equivalence in probability for each column
`j : p`. -/
theorem col_vector {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (h : ApproxEquivInProb P X Y) (j : p) :
    TendstoInMeasure P
      (fun n ω ↦ (Real.sqrt (N n : ℝ))⁻¹ * ‖WithLp.toLp 2 (fun i ↦ X n ω i j - Y n ω i j)‖)
      atTop 0 := by
  have hslice := h.col_slice j
  rw [approxEquivInProb_iff] at hslice
  refine hslice.congr_left fun n ↦ Eventually.of_forall fun ω ↦ ?_
  have heq : (X n ω).submatrix id (fun _ : Fin 1 ↦ j) -
      (Y n ω).submatrix id (fun _ : Fin 1 ↦ j) =
      Matrix.replicateCol (Fin 1) (fun i ↦ X n ω i j - Y n ω i j) := rfl
  rw [heq, matrixFrobeniusNorm_replicateCol_fin_one]

/-! #### Matrix and Matrix-Vector Multiplication Stability -/

/-- **Matrix multiplication stability for asymptotic equivalence in probability** (using normalized
Frobenius boundedness of `X` and Frobenius boundedness of `V`): if `X ~_P Y`, `‖U - V‖_F →_P 0`,
$(N(n))^{-1/2} \|X_n\|_F = O_P(1)$, and $\|V_n\|_F = O_P(1)$, then `X * U ~_P Y * V`. -/
theorem mul {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {U V : (n : ℕ) → Ω → Matrix p q ℝ}
    (hXY : ApproxEquivInProb P X Y)
    (hUV : TendstoInMeasure P (fun n ω ↦ matrixFrobeniusNorm (U n ω - V n ω)) atTop 0)
    (hX : IsStochBoundedFrobNorm P X)
    (hV : IsStochBoundedNorm P (fun n ω ↦ matrixFrobeniusNorm (V n ω))) :
    ApproxEquivInProb P (fun n ω ↦ X n ω * U n ω) (fun n ω ↦ Y n ω * V n ω) := by
  rw [approxEquivInProb_iff] at hXY ⊢
  rw [isStochBoundedFrobNorm_iff_isStochBoundedNorm] at hX
  have hsum : TendstoInMeasure P
      (fun n ω ↦ matrixFrobeniusNorm (V n ω) *
          ((Real.sqrt (N n : ℝ))⁻¹ * matrixFrobeniusNorm (X n ω - Y n ω)) +
        ((Real.sqrt (N n : ℝ))⁻¹ * matrixFrobeniusNorm (X n ω)) *
          matrixFrobeniusNorm (U n ω - V n ω)) atTop 0 :=
    tendstoInMeasure_zero_add (hV.tendstoInMeasure_mul_zero hXY) (hX.tendstoInMeasure_mul_zero hUV)
  refine tendstoInMeasure_zero_of_norm_le hsum
    (Eventually.of_forall fun n ω ↦ norm_inv_sqrt_mul_frob_le ?_)
  have hsplit : X n ω * U n ω - Y n ω * V n ω =
      (X n ω - Y n ω) * V n ω + X n ω * (U n ω - V n ω) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  have hnorm : matrixFrobeniusNorm (X n ω * U n ω - Y n ω * V n ω) ≤
      matrixFrobeniusNorm (X n ω - Y n ω) * matrixFrobeniusNorm (V n ω) +
        matrixFrobeniusNorm (X n ω) * matrixFrobeniusNorm (U n ω - V n ω) := by
    rw [hsplit]
    exact (matrixFrobeniusNorm_add_le _ _).trans
      (add_le_add (matrixFrobeniusNorm_mul_le _ _) (matrixFrobeniusNorm_mul_le _ _))
  exact (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (by ring)

/-- Matrix multiplication stability when normalized Frobenius boundedness is given on `Y` and
Frobenius boundedness is given on `V`. -/
theorem mul_of_right_frob_bounded {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {U V : (n : ℕ) → Ω → Matrix p q ℝ}
    (hXY : ApproxEquivInProb P X Y)
    (hUV : TendstoInMeasure P (fun n ω ↦ matrixFrobeniusNorm (U n ω - V n ω)) atTop 0)
    (hY : IsStochBoundedFrobNorm P Y)
    (hV : IsStochBoundedNorm P (fun n ω ↦ matrixFrobeniusNorm (V n ω))) :
    ApproxEquivInProb P (fun n ω ↦ X n ω * U n ω) (fun n ω ↦ Y n ω * V n ω) :=
  hXY.mul hUV (hY.of_approxEquivInProb hXY) hV

/-- Matrix multiplication stability when normalized Frobenius boundedness is given on `X` and
Frobenius boundedness is given on `U`. -/
theorem mul_of_left_mat_bounded {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {U V : (n : ℕ) → Ω → Matrix p q ℝ}
    (hXY : ApproxEquivInProb P X Y)
    (hUV : TendstoInMeasure P (fun n ω ↦ matrixFrobeniusNorm (U n ω - V n ω)) atTop 0)
    (hX : IsStochBoundedFrobNorm P X)
    (hU : IsStochBoundedNorm P (fun n ω ↦ matrixFrobeniusNorm (U n ω))) :
    ApproxEquivInProb P (fun n ω ↦ X n ω * U n ω) (fun n ω ↦ Y n ω * V n ω) := by
  have hVU : TendstoInMeasure P (fun n ω ↦ matrixFrobeniusNorm (V n ω - U n ω)) atTop 0 := by
    simpa only [matrixFrobeniusNorm_sub_comm] using hUV
  have hV : IsStochBoundedNorm P (fun n ω ↦ matrixFrobeniusNorm (V n ω)) := by
    refine ((IsStochBoundedNorm.of_tendstoInMeasure_zero hVU).add hU).mono_norm (C := 1)
      (Eventually.of_forall fun n ω ↦ ?_)
    rw [one_mul]
    refine real_norm_le_norm_of_nonneg (matrixFrobeniusNorm_nonneg _) ?_
    simpa only [sub_add_cancel] using matrixFrobeniusNorm_add_le (V n ω - U n ω) (U n ω)
  exact hXY.mul hUV hX hV

/-- Matrix multiplication stability when boundedness is given on `Y` and `U`. -/
theorem mul_of_right_bounded {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {U V : (n : ℕ) → Ω → Matrix p q ℝ}
    (hXY : ApproxEquivInProb P X Y)
    (hUV : TendstoInMeasure P (fun n ω ↦ matrixFrobeniusNorm (U n ω - V n ω)) atTop 0)
    (hY : IsStochBoundedFrobNorm P Y)
    (hU : IsStochBoundedNorm P (fun n ω ↦ matrixFrobeniusNorm (U n ω))) :
    ApproxEquivInProb P (fun n ω ↦ X n ω * U n ω) (fun n ω ↦ Y n ω * V n ω) :=
  hXY.mul_of_left_mat_bounded hUV (hY.of_approxEquivInProb hXY) hU

/-- **Deterministic-limit specialization** of matrix multiplication stability: if `X ~_P Y`,
`U n →_P V₀` in Frobenius norm for a fixed matrix `V₀ : Matrix p q ℝ`, and `X` is stochastically
bounded in normalized Frobenius norm, then `X * U ~_P Y * V₀`. -/
theorem mul_tendsto_const {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {U : ℕ → Ω → Matrix p q ℝ} (V₀ : Matrix p q ℝ)
    (hXY : ApproxEquivInProb P X Y)
    (hUV : TendstoInMeasure P (fun n ω ↦ matrixFrobeniusNorm (U n ω - V₀)) atTop 0)
    (hX : IsStochBoundedFrobNorm P X) :
    ApproxEquivInProb P (fun n ω ↦ X n ω * U n ω) (fun n ω ↦ Y n ω * V₀) :=
  hXY.mul hUV hX (isStochBoundedNorm_const P (matrixFrobeniusNorm V₀))

/-- Deterministic-limit specialization of matrix multiplication stability using entrywise
convergence `U n i j →_P V₀ i j` and normalized Frobenius boundedness on `Y`. -/
theorem mul_tendsto_const_of_entrywise {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {U : ℕ → Ω → Matrix p q ℝ} (V₀ : Matrix p q ℝ)
    (hXY : ApproxEquivInProb P X Y)
    (hUV : ∀ i j, TendstoInMeasure P (fun n ω ↦ U n ω i j) atTop (fun _ ↦ V₀ i j))
    (hY : IsStochBoundedFrobNorm P Y) :
    ApproxEquivInProb P (fun n ω ↦ X n ω * U n ω) (fun n ω ↦ Y n ω * V₀) := by
  refine hXY.mul_tendsto_const V₀ (tendstoInMeasure_matrixFrobeniusNorm_of_entrywise fun i j ↦ ?_)
    (hY.of_approxEquivInProb hXY)
  simpa only [tendstoInMeasure_iff_norm, Matrix.sub_apply, Pi.zero_apply, sub_zero] using hUV i j

/-- Deterministic-limit specialization when `X` has uniformly bounded entries `|X n ω i j| ≤ C`. -/
theorem mul_tendsto_const_of_entry_abs_le {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {U : ℕ → Ω → Matrix p q ℝ} (V₀ : Matrix p q ℝ)
    (hXY : ApproxEquivInProb P X Y)
    (hUV : TendstoInMeasure P (fun n ω ↦ matrixFrobeniusNorm (U n ω - V₀)) atTop 0)
    {C : ℝ} (hC : ∀ᶠ n in atTop, ∀ ω i j, |X n ω i j| ≤ C) :
    ApproxEquivInProb P (fun n ω ↦ X n ω * U n ω) (fun n ω ↦ Y n ω * V₀) :=
  hXY.mul_tendsto_const V₀ hUV (isStochBoundedFrobNorm_of_entry_abs_le P hC)

/-- Right multiplication by a fixed deterministic matrix `V₀` preserves `ApproxEquivInProb`
unconditionally without boundedness assumptions. -/
theorem mul_const_right {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (hXY : ApproxEquivInProb P X Y) (V₀ : Matrix p q ℝ) :
    ApproxEquivInProb P (fun n ω ↦ X n ω * V₀) (fun n ω ↦ Y n ω * V₀) := by
  rw [approxEquivInProb_iff] at hXY ⊢
  refine tendstoInMeasure_zero_of_norm_le
    ((isStochBoundedNorm_const P (matrixFrobeniusNorm V₀)).tendstoInMeasure_mul_zero hXY)
    (Eventually.of_forall fun n ω ↦ norm_inv_sqrt_mul_frob_le ?_)
  rw [← Matrix.sub_mul]
  exact (mul_le_mul_of_nonneg_left (matrixFrobeniusNorm_mul_le _ _)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (by ring)

/-- **Matrix-vector multiplication stability for asymptotic equivalence in probability**:
if `X ~_P Y`, `u - v →_P 0` in `EuclideanSpace ℝ p`, $(N(n))^{-1/2} \|X_n\|_F = O_P(1)$, and
`v` is stochastically bounded in `EuclideanSpace ℝ p`, then
$(N(n))^{-1/2} \|X_n u_n - Y_n v_n\|_2 \xrightarrow{P} 0$. -/
theorem mulVec {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {u v : ℕ → Ω → EuclideanSpace ℝ p}
    (hXY : ApproxEquivInProb P X Y)
    (huv : TendstoInMeasure P (fun n ω ↦ u n ω - v n ω) atTop 0)
    (hX : IsStochBoundedFrobNorm P X) (hv : IsStochBoundedNorm P v) :
    TendstoInMeasure P
      (fun n ω ↦ (Real.sqrt (N n : ℝ))⁻¹ * ‖WithLp.toLp 2 (X n ω *ᵥ u n ω - Y n ω *ᵥ v n ω)‖)
      atTop 0 := by
  rw [approxEquivInProb_iff] at hXY
  rw [isStochBoundedFrobNorm_iff_isStochBoundedNorm] at hX
  have hv_norm : IsStochBoundedNorm P (fun n ω ↦ ‖v n ω‖) :=
    hv.mono_norm (C := 1) (Eventually.of_forall fun _ _ ↦ by simp)
  have huv_norm : TendstoInMeasure P (fun n ω ↦ ‖u n ω - v n ω‖) atTop 0 :=
    tendstoInMeasure_zero_of_norm_le huv (Eventually.of_forall fun _ _ ↦ by simp)
  have hsum : TendstoInMeasure P
      (fun n ω ↦ ‖v n ω‖ * ((Real.sqrt (N n : ℝ))⁻¹ * matrixFrobeniusNorm (X n ω - Y n ω)) +
        ((Real.sqrt (N n : ℝ))⁻¹ * matrixFrobeniusNorm (X n ω)) * ‖u n ω - v n ω‖) atTop 0 :=
    tendstoInMeasure_zero_add (hv_norm.tendstoInMeasure_mul_zero hXY)
      (hX.tendstoInMeasure_mul_zero huv_norm)
  refine tendstoInMeasure_zero_of_norm_le hsum (Eventually.of_forall fun n ω ↦ ?_)
  have hs : 0 ≤ (Real.sqrt (N n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine real_norm_le_norm_of_nonneg (mul_nonneg hs (norm_nonneg _)) ?_
  have hsplit : WithLp.toLp 2 (X n ω *ᵥ u n ω - Y n ω *ᵥ v n ω) =
      WithLp.toLp 2 ((X n ω - Y n ω) *ᵥ v n ω) +
        WithLp.toLp 2 (X n ω *ᵥ (u n ω - v n ω)) := by
    ext i; simp [Matrix.sub_mulVec, Matrix.mulVec_sub]
  have hnorm : ‖WithLp.toLp 2 (X n ω *ᵥ u n ω - Y n ω *ᵥ v n ω)‖ ≤
      matrixFrobeniusNorm (X n ω - Y n ω) * ‖v n ω‖ +
        matrixFrobeniusNorm (X n ω) * ‖u n ω - v n ω‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans
      (add_le_add (matrixFrobeniusNorm_mulVec_le _ _) (matrixFrobeniusNorm_mulVec_le _ _))
  exact (mul_le_mul_of_nonneg_left hnorm hs).trans_eq (by ring)

/-- Matrix-vector multiplication stability when normalized Frobenius boundedness is given on `Y`.
-/
theorem mulVec_of_right_frob_bounded {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {u v : ℕ → Ω → EuclideanSpace ℝ p}
    (hXY : ApproxEquivInProb P X Y)
    (huv : TendstoInMeasure P (fun n ω ↦ u n ω - v n ω) atTop 0)
    (hY : IsStochBoundedFrobNorm P Y) (hv : IsStochBoundedNorm P v) :
    TendstoInMeasure P
      (fun n ω ↦ (Real.sqrt (N n : ℝ))⁻¹ * ‖WithLp.toLp 2 (X n ω *ᵥ u n ω - Y n ω *ᵥ v n ω)‖)
      atTop 0 :=
  hXY.mulVec huv (hY.of_approxEquivInProb hXY) hv

/-- Deterministic-limit specialization of matrix-vector multiplication stability for
`u n →_P v₀` in `EuclideanSpace ℝ p`. -/
theorem mulVec_tendsto_const {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {u : ℕ → Ω → EuclideanSpace ℝ p} (v₀ : EuclideanSpace ℝ p)
    (hXY : ApproxEquivInProb P X Y)
    (hu : TendstoInMeasure P u atTop (fun _ ↦ v₀))
    (hX : IsStochBoundedFrobNorm P X) :
    TendstoInMeasure P
      (fun n ω ↦ (Real.sqrt (N n : ℝ))⁻¹ * ‖WithLp.toLp 2 (X n ω *ᵥ u n ω - Y n ω *ᵥ v₀)‖)
      atTop 0 := by
  refine hXY.mulVec ?_ hX (isStochBoundedNorm_const P v₀)
  simpa only [tendstoInMeasure_iff_norm, Pi.zero_apply, sub_zero] using
    (tendstoInMeasure_iff_norm.mp hu)

/-- Deterministic-limit specialization of matrix-vector multiplication stability with boundedness
on `Y` and `u n →_P v₀`. -/
theorem mulVec_tendsto_const_of_right {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {u : ℕ → Ω → EuclideanSpace ℝ p} (v₀ : EuclideanSpace ℝ p)
    (hXY : ApproxEquivInProb P X Y)
    (hu : TendstoInMeasure P u atTop (fun _ ↦ v₀))
    (hY : IsStochBoundedFrobNorm P Y) :
    TendstoInMeasure P
      (fun n ω ↦ (Real.sqrt (N n : ℝ))⁻¹ * ‖WithLp.toLp 2 (X n ω *ᵥ u n ω - Y n ω *ᵥ v₀)‖)
      atTop 0 :=
  hXY.mulVec_tendsto_const v₀ hu (hY.of_approxEquivInProb hXY)

/-- Right multiplication by a fixed deterministic vector `v₀ : EuclideanSpace ℝ p` preserves
asymptotic equivalence in probability unconditionally without boundedness assumptions. -/
theorem mulVec_const {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    (hXY : ApproxEquivInProb P X Y) (v₀ : EuclideanSpace ℝ p) :
    TendstoInMeasure P
      (fun n ω ↦ (Real.sqrt (N n : ℝ))⁻¹ * ‖WithLp.toLp 2 (X n ω *ᵥ v₀ - Y n ω *ᵥ v₀)‖)
      atTop 0 := by
  rw [approxEquivInProb_iff] at hXY
  refine tendstoInMeasure_zero_of_norm_le
    ((isStochBoundedNorm_const P ‖v₀‖).tendstoInMeasure_mul_zero hXY)
    (Eventually.of_forall fun n ω ↦ ?_)
  have hs : 0 ≤ (Real.sqrt (N n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine real_norm_le_norm_of_nonneg (mul_nonneg hs (norm_nonneg _)) ?_
  rw [← Matrix.sub_mulVec]
  exact (mul_le_mul_of_nonneg_left (matrixFrobeniusNorm_mulVec_le _ _) hs).trans_eq (by ring)

/-- Matrix-column phrasing of `MeasureTheory.ApproxEquivInProb.mulVec` via
`Matrix.replicateCol (Fin 1)`. -/
theorem mulVec_replicateCol {X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) p ℝ}
    {u v : ℕ → Ω → EuclideanSpace ℝ p}
    (hXY : ApproxEquivInProb P X Y)
    (huv : TendstoInMeasure P (fun n ω ↦ u n ω - v n ω) atTop 0)
    (hX : IsStochBoundedFrobNorm P X) (hv : IsStochBoundedNorm P v) :
    ApproxEquivInProb P
      (fun n ω ↦ Matrix.replicateCol (Fin 1) (X n ω *ᵥ u n ω))
      (fun n ω ↦ Matrix.replicateCol (Fin 1) (Y n ω *ᵥ v n ω)) := by
  rw [approxEquivInProb_iff]
  refine (hXY.mulVec huv hX hv).congr_left fun n ↦ Eventually.of_forall fun ω ↦ ?_
  have heq : Matrix.replicateCol (Fin 1) (X n ω *ᵥ u n ω) -
      Matrix.replicateCol (Fin 1) (Y n ω *ᵥ v n ω) =
      Matrix.replicateCol (Fin 1) (X n ω *ᵥ u n ω - Y n ω *ᵥ v n ω) := by ext i j; simp
  dsimp only; rw [heq, matrixFrobeniusNorm_replicateCol_fin_one]

end ApproxEquivInProb

end ApproxEquiv

/-! ### 4. Sharpness Counterexamples without Stochastic Boundedness -/

section Counterexamples

private lemma scaled_frob_norm_const_mat (n : ℕ) (c : ℝ) :
    (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
      matrixFrobeniusNorm (c • Matrix.of fun (_ : Fin (n + 1)) (_ : Fin 1) ↦ (1 : ℝ)) = |c| := by
  have h1 : matrixFrobeniusNorm (Matrix.of fun (_ : Fin (n + 1)) (_ : Fin 1) ↦ (1 : ℝ)) =
      Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    rw [matrixFrobeniusNorm_def, matrixFrobeniusSq_def]; simp
  rw [matrixFrobeniusNorm_smul, h1, mul_left_comm,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), mul_one]

private lemma matrixFrobeniusNorm_fin_one (c : ℝ) :
    matrixFrobeniusNorm (Matrix.of fun (_ _ : Fin 1) ↦ c) = |c| := by
  rw [matrixFrobeniusNorm_def, matrixFrobeniusSq_def]; simp [Real.sqrt_sq_eq_abs]

private lemma mul_const_mat_sub (n : ℕ) (a b c d : ℝ) :
    (Matrix.of fun (_ : Fin (n + 1)) (_ : Fin 1) ↦ a) * (Matrix.of fun (_ _ : Fin 1) ↦ b) -
      (Matrix.of fun (_ : Fin (n + 1)) (_ : Fin 1) ↦ c) * (Matrix.of fun (_ _ : Fin 1) ↦ d) =
      (a * b - c * d) • Matrix.of fun (_ : Fin (n + 1)) (_ : Fin 1) ↦ (1 : ℝ) := by
  ext i j; fin_cases j; simp [Matrix.mul_apply]

private lemma tendstoInMeasure_inv_nat_add_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f : ℕ → Ω → ℝ} (hf : ∀ n ω, ‖f n ω‖ = (n + 1 : ℝ)⁻¹) :
    TendstoInMeasure P f atTop 0 := by
  rw [tendstoInMeasure_iff_norm]; intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine tendsto_const_nhds.congr' (EventuallyEq.symm (eventually_atTop.mpr ⟨K, fun n hn ↦ ?_⟩))
  have h1 : (n + 1 : ℝ)⁻¹ ≤ ((K : ℝ) + 1)⁻¹ := by gcongr
  have hlt : (n + 1 : ℝ)⁻¹ < ε := by linarith [one_div ((K : ℝ) + 1)]
  have hempty : {ω : Ω | ε ≤ ‖f n ω - (0 : Ω → ℝ) ω‖} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, hf n ω, Set.mem_empty_iff_false,
      iff_false, not_le, hlt]
  dsimp only; rw [hempty]; simp

private lemma not_isStochBoundedNorm_nat_add_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} (hf : ∀ n ω, f n ω = (n + 1 : ℝ)) :
    ¬ IsStochBoundedNorm P f := by
  intro hbd
  obtain ⟨M, _, hM⟩ := hbd (1 / 2) (by norm_num)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hM
  obtain ⟨m, hm⟩ := exists_nat_gt M
  have hM_le : M ≤ ((max K m : ℕ) + 1 : ℝ) := by
    have : (m : ℝ) ≤ (max K m : ℕ) := by exact_mod_cast le_max_right K m
    linarith
  have hset : {ω | M ≤ ‖f (max K m) ω‖} = Set.univ := by
    ext ω; rw [Set.mem_ofPred_eq, hf, Real.norm_of_nonneg (by positivity)]; simpa using hM_le
  have hmeas := hK (max K m) (le_max_left K m)
  rw [hset, measure_univ] at hmeas
  exact not_lt.mpr hmeas (ENNReal.ofReal_lt_one.mpr (by norm_num))

private lemma not_approxEquivInProb_of_const_mat_diff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {c : ℝ} (hc : |c| = 1)
    {A B : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin 1) ℝ}
    (hdiff : ∀ n ω, A n ω - B n ω =
      c • Matrix.of fun (_ : Fin (n + 1)) (_ : Fin 1) ↦ (1 : ℝ)) :
    ¬ ApproxEquivInProb P A B := by
  intro hlim
  rw [approxEquivInProb_iff, tendstoInMeasure_iff_norm] at hlim
  have h1 := hlim 1 zero_lt_one
  have hnorm (n : ℕ) (ω : Ω) :
      ‖(Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * matrixFrobeniusNorm (A n ω - B n ω) -
        (0 : Ω → ℝ) ω‖ = 1 := by
    rw [Pi.zero_apply, sub_zero, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr
      (Real.sqrt_nonneg _)) (matrixFrobeniusNorm_nonneg _)), hdiff n ω,
      scaled_frob_norm_const_mat, hc]
  simp only [hnorm, le_refl, Set.ofPred_true, measure_univ] at h1
  exact one_ne_zero (tendsto_const_nhds_iff.mp h1)

/-- Deterministic matrix check showing `‖X * U - Y * V‖_F ≤ ‖X - Y‖_F * ‖U - V‖_F` fails in
general even for `1 × 1` matrices with `X ≠ Y` and `U ≠ V`. -/
theorem exists_matrixFrobeniusNorm_mul_sub_gt :
    ∃ (X Y U V : Matrix (Fin 1) (Fin 1) ℝ),
      matrixFrobeniusNorm (X - Y) * matrixFrobeniusNorm (U - V) <
        matrixFrobeniusNorm (X * U - Y * V) := by
  refine ⟨Matrix.of (fun _ _ ↦ 2), Matrix.of (fun _ _ ↦ 1),
    Matrix.of (fun _ _ ↦ 2), Matrix.of (fun _ _ ↦ 1), ?_⟩
  have h1 : matrixFrobeniusNorm (Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ)) -
      Matrix.of (fun _ _ ↦ (1 : ℝ))) = 1 := by
    rw [matrixFrobeniusNorm_def, matrixFrobeniusSq_def]; norm_num [Matrix.sub_apply]
  have h2 : matrixFrobeniusNorm (Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ)) *
      Matrix.of (fun _ _ ↦ (2 : ℝ)) - Matrix.of (fun _ _ ↦ (1 : ℝ)) *
      Matrix.of (fun _ _ ↦ (1 : ℝ))) = 3 := by
    rw [matrixFrobeniusNorm_def, matrixFrobeniusSq_def]; norm_num [Matrix.mul_apply]
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1, h2]; norm_num

/-- **Sharpness counterexample (omitting normalized Frobenius boundedness of `X`)**: on every
probability space `(Ω, P)`, there exist sequences with `ApproxEquivInProb P X Y`,
`‖U_n - V_n‖_F →_P 0`, and `‖V_n‖_F = O_P(1)`, yet `¬ IsStochBoundedFrobNorm P X` and
`¬ ApproxEquivInProb P (X * U) (Y * V)`. -/
theorem exists_not_approxEquivInProb_mul_without_boundedness
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ (N : ℕ → ℕ)
      (X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin 1) ℝ)
      (U V : (n : ℕ) → Ω → Matrix (Fin 1) (Fin 1) ℝ),
      ApproxEquivInProb P X Y ∧
        TendstoInMeasure P (fun n ω ↦ matrixFrobeniusNorm (U n ω - V n ω)) atTop 0 ∧
        IsStochBoundedNorm P (fun n ω ↦ matrixFrobeniusNorm (V n ω)) ∧
        ¬ IsStochBoundedFrobNorm P X ∧
        ¬ ApproxEquivInProb P (fun n ω ↦ X n ω * U n ω) (fun n ω ↦ Y n ω * V n ω) := by
  let N : ℕ → ℕ := fun n ↦ n + 1
  let X : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin 1) ℝ := fun n _ ↦ Matrix.of fun _ _ ↦ n + 1
  let U : (n : ℕ) → Ω → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ Matrix.of fun _ _ ↦ 1
  let V : (n : ℕ) → Ω → Matrix (Fin 1) (Fin 1) ℝ :=
    fun n _ ↦ Matrix.of fun _ _ ↦ 1 + (n + 1 : ℝ)⁻¹
  refine ⟨N, X, X, U, V, ApproxEquivInProb.refl P X, ?_, ?_, ?_, ?_⟩
  · refine tendstoInMeasure_inv_nat_add_one P fun n ω ↦ ?_
    have hUV : U n ω - V n ω = Matrix.of fun (_ _ : Fin 1) ↦ -(n + 1 : ℝ)⁻¹ := by
      ext i j; simp [U, V]
    rw [Real.norm_of_nonneg (matrixFrobeniusNorm_nonneg _), hUV, matrixFrobeniusNorm_fin_one,
      abs_neg, abs_of_nonneg (by positivity)]
  · refine fun _ _ ↦ ⟨3, by norm_num, Eventually.of_forall fun n ↦ ?_⟩
    have hempty : {ω : Ω | 3 ≤ ‖matrixFrobeniusNorm (V n ω)‖} = ∅ := by
      ext ω; rw [Set.mem_ofPred_eq, Real.norm_of_nonneg (matrixFrobeniusNorm_nonneg _),
        matrixFrobeniusNorm_fin_one, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + (n + 1 : ℝ)⁻¹)]
      have hinv : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
      simp only [Set.mem_empty_iff_false, iff_false, not_le]; linarith
    rw [hempty]; simp
  · rw [isStochBoundedFrobNorm_iff_isStochBoundedNorm]
    refine not_isStochBoundedNorm_nat_add_one P fun n ω ↦ ?_
    have hX_eq : X n ω = (n + 1 : ℝ) • Matrix.of (fun (_ : Fin (N n)) (_ : Fin 1) ↦ (1 : ℝ)) := by
      ext i j; simp [X]
    rw [hX_eq]
    simpa [N, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)] using
      scaled_frob_norm_const_mat n (n + 1 : ℝ)
  · refine not_approxEquivInProb_of_const_mat_diff P (c := -1) (by norm_num) fun n ω ↦ ?_
    dsimp only [X, U, V]; rw [mul_const_mat_sub]; congr 1
    have hne : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hne]; ring

/-- **Sharpness counterexample (omitting Frobenius boundedness of `V`)**: on every probability
space `(Ω, P)`, there exist sequences with `ApproxEquivInProb P X Y`, `‖U_n - V_n‖_F →_P 0`, and
`IsStochBoundedFrobNorm P X`, yet `¬ IsStochBoundedNorm P (fun n ω ↦ matrixFrobeniusNorm (V n ω))`
and `¬ ApproxEquivInProb P (X * U) (Y * V)`. -/
theorem exists_not_approxEquivInProb_mul_without_right_boundedness
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ (N : ℕ → ℕ)
      (X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin 1) ℝ)
      (U V : (n : ℕ) → Ω → Matrix (Fin 1) (Fin 1) ℝ),
      ApproxEquivInProb P X Y ∧
        TendstoInMeasure P (fun n ω ↦ matrixFrobeniusNorm (U n ω - V n ω)) atTop 0 ∧
        IsStochBoundedFrobNorm P X ∧
        ¬ IsStochBoundedNorm P (fun n ω ↦ matrixFrobeniusNorm (V n ω)) ∧
        ¬ ApproxEquivInProb P (fun n ω ↦ X n ω * U n ω) (fun n ω ↦ Y n ω * V n ω) := by
  let N : ℕ → ℕ := fun n ↦ n + 1
  let X : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin 1) ℝ :=
    fun n _ ↦ Matrix.of fun _ _ ↦ 1 + (n + 1 : ℝ)⁻¹
  let Y : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin 1) ℝ := fun _ _ ↦ Matrix.of fun _ _ ↦ 1
  let V : (n : ℕ) → Ω → Matrix (Fin 1) (Fin 1) ℝ := fun n _ ↦ Matrix.of fun _ _ ↦ n + 1
  refine ⟨N, X, Y, V, V, ?_, ?_, ?_, ?_, ?_⟩
  · rw [approxEquivInProb_iff]
    refine tendstoInMeasure_inv_nat_add_one P fun n ω ↦ ?_
    have hsub : X n ω - Y n ω =
        (n + 1 : ℝ)⁻¹ • Matrix.of (fun (_ : Fin (N n)) (_ : Fin 1) ↦ (1 : ℝ)) := by
      ext i j; simp [X, Y]
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (matrixFrobeniusNorm_nonneg _)), hsub]
    simpa [N, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹)] using
      scaled_frob_norm_const_mat n (n + 1 : ℝ)⁻¹
  · rw [tendstoInMeasure_iff_norm]; intro ε hε; simp [hε.not_ge]
  · refine isStochBoundedFrobNorm_of_entry_abs_le P (C := 2) (Eventually.of_forall fun n ω i j ↦ ?_)
    simp only [X, Matrix.of_apply, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + (n + 1 : ℝ)⁻¹)]
    have hinv : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
    linarith
  · refine not_isStochBoundedNorm_nat_add_one P fun n ω ↦ ?_
    simpa [V, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)] using
      matrixFrobeniusNorm_fin_one (n + 1 : ℝ)
  · refine not_approxEquivInProb_of_const_mat_diff P (c := 1) (by norm_num) fun n ω ↦ ?_
    dsimp only [X, Y, V]; rw [mul_const_mat_sub]; congr 1
    have hne : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hne]; ring

/-- **Sharpness counterexample for matrix-vector multiplication**: on every probability space
`(Ω, P)`, omitting `MeasureTheory.IsStochBoundedFrobNorm P X` breaks stability even when `X = Y`,
`u - v →_P 0`, and `v` is stochastically bounded. -/
theorem exists_not_approxEquivInProb_mulVec_without_boundedness
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ (N : ℕ → ℕ)
      (X Y : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin 1) ℝ)
      (u v : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      ApproxEquivInProb P X Y ∧
        TendstoInMeasure P (fun n ω ↦ u n ω - v n ω) atTop 0 ∧
        IsStochBoundedNorm P v ∧
        ¬ IsStochBoundedFrobNorm P X ∧
        ¬ TendstoInMeasure P
            (fun n ω ↦
              (Real.sqrt (N n : ℝ))⁻¹ * ‖WithLp.toLp 2 (X n ω *ᵥ u n ω - Y n ω *ᵥ v n ω)‖)
            atTop 0 := by
  obtain ⟨N, X, Y, U, V, hXY, hUV, hV, hnotX, hnotmul⟩ :=
    exists_not_approxEquivInProb_mul_without_boundedness P
  let u : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun n ω ↦ WithLp.toLp 2 (fun i ↦ U n ω i 0)
  let v : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun n ω ↦ WithLp.toLp 2 (fun i ↦ V n ω i 0)
  have hcol_norm (M : Matrix (Fin 1) (Fin 1) ℝ) :
      ‖WithLp.toLp 2 (fun i ↦ M i 0)‖ = matrixFrobeniusNorm M := by
    rw [PiLp.norm_eq_of_L2, matrixFrobeniusNorm_def, matrixFrobeniusSq_def]
    simp [Finset.univ_unique, Fin.default_eq_zero]
  refine ⟨N, X, Y, u, v, hXY, ?_, ?_, hnotX, ?_⟩
  · rw [tendstoInMeasure_iff_norm] at hUV ⊢; intro ε hε
    convert hUV ε hε using 3 with n; ext ω
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero,
      Real.norm_of_nonneg (matrixFrobeniusNorm_nonneg _)]
    have hsub : u n ω - v n ω = WithLp.toLp 2 (fun i ↦ (U n ω - V n ω) i 0) := by
      ext i; simp [u, v]
    rw [hsub, hcol_norm]
  · intro ε hε; obtain ⟨M, hM_pos, hM⟩ := hV ε hε
    exact ⟨M, hM_pos, hM.mono fun n hn ↦ by
      simpa only [v, hcol_norm, Real.norm_of_nonneg (matrixFrobeniusNorm_nonneg _)] using hn⟩
  · intro hmulVec; apply hnotmul; rw [approxEquivInProb_iff]
    refine hmulVec.congr_left fun n ↦ Eventually.of_forall fun ω ↦ ?_
    have heq : (X n ω * U n ω - Y n ω * V n ω) =
        Matrix.replicateCol (Fin 1) (X n ω *ᵥ u n ω - Y n ω *ᵥ v n ω) := by
      ext i j; fin_cases j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, u, v]
    dsimp only; rw [heq, matrixFrobeniusNorm_replicateCol_fin_one]

end Counterexamples

end MeasureTheory

end
