module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.Positivity

/-!
# Weighted Gaussian Elimination and Asymptotic Block Positive Definiteness

This module develops domain-agnostic weighted Gaussian (Schur) diagonalization for real symmetric
block matrices of the form `Matrix.fromBlocks A Q Qᵀ P` with positive weights `σ : Fin k → ℝ`
scaling the diagonal entries of `A` linearly, the off-diagonal entries of `A` bilinearly in
`σ i * σ j`, and the cross block `Q` either linearly in `σ i` or in `Real.sqrt (σ i) * η`.

Single-step Schur elimination completes the square on coordinate `0`, yielding an exact quadratic
form decomposition and an equivalence for positive definiteness. Iterating this step inductively on
the top-left block preserves symmetry, diagonal positivity, off-diagonal and cross-block weight
scalings, and coercivity of the bottom-right block once the weights (and cross parameter `η`) lie
below explicit elementary thresholds. In particular, the full symmetric block matrix is positive
definite (`Matrix.PosDef`).

## Main definitions

* `PaperLib.WeightedGauss.quadForm`: real quadratic form `dotProduct x (M.mulVec x)` of a square
  matrix.
* `PaperLib.WeightedGauss.schurComplement`: single-step Schur complement eliminating coordinate `0`.
* `PaperLib.WeightedGauss.schurStep`, `PaperLib.WeightedGauss.gaussElimState`,
  `PaperLib.WeightedGauss.gaussElimPivots`: single-step and iterated block Schur elimination on
  `Matrix.fromBlocks A Q Qᵀ P`.
* `PaperLib.WeightedGauss.gaussDiagThreshold`, `PaperLib.WeightedGauss.gaussCrossThreshold`,
  `PaperLib.WeightedGauss.gaussThreshold`: explicit positive smallness thresholds for weighted
  elimination.

## Main results

* `PaperLib.WeightedGauss.quadForm_eq_pivot_add_schurComplement`: exact completing-the-square
  decomposition of `quadForm M x` via `schurComplement M`.
* `PaperLib.WeightedGauss.posDef_iff_schurComplement`:
  `M.PosDef ↔ 0 < M 0 0 ∧ (schurComplement M).PosDef`.
* `PaperLib.WeightedGauss.weightedGaussElimination`,
  `PaperLib.WeightedGauss.weightedGaussElimination_sqrt`: inductive weighted Gaussian elimination
  preserving pivot lower bounds, off-diagonal and cross-block scaling bounds, and bottom-right
  coercivity under linear and square-root cross scalings.
* `PaperLib.WeightedGauss.weightedBlockMatrix_posDef`,
  `PaperLib.WeightedGauss.weightedBlockMatrix_posDef_sqrt`: asymptotic positive definiteness of
  weighted symmetric block matrices under linear and square-root cross bounds.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/CBO9781139020411.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2012, doi:10.56021/9781421407944.
-/

public section

noncomputable section

open scoped Matrix

namespace PaperLib.WeightedGauss

/-! ### Real quadratic forms -/

section QuadForm

variable {n : Type*} [Fintype n]

/-- The real quadratic form `xᵀ M x` associated to a square matrix `M : Matrix n n ℝ`. -/
@[expose] def quadForm (M : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  dotProduct x (M.mulVec x)

theorem quadForm_def (M : Matrix n n ℝ) (x : n → ℝ) :
    quadForm M x = dotProduct x (M.mulVec x) :=
  rfl

@[simp]
theorem quadForm_zero_vec (M : Matrix n n ℝ) : quadForm M 0 = 0 := by simp [quadForm]

@[simp]
theorem quadForm_zero_matrix (x : n → ℝ) : quadForm (0 : Matrix n n ℝ) x = 0 := by simp [quadForm]

@[simp]
theorem quadForm_smul_vec (M : Matrix n n ℝ) (c : ℝ) (x : n → ℝ) :
    quadForm M (c • x) = c ^ 2 * quadForm M x := by
  simp [quadForm, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]; ring

@[simp]
theorem quadForm_add_matrix (M N : Matrix n n ℝ) (x : n → ℝ) :
    quadForm (M + N) x = quadForm M x + quadForm N x := by
  simp [quadForm, Matrix.add_mulVec, dotProduct_add]

@[simp]
theorem quadForm_sub_matrix (M N : Matrix n n ℝ) (x : n → ℝ) :
    quadForm (M - N) x = quadForm M x - quadForm N x := by
  simp [quadForm, Matrix.sub_mulVec, dotProduct_sub]

/-- Coordinate sum expansion of `quadForm M x`. -/
theorem quadForm_eq_sum (M : Matrix n n ℝ) (x : n → ℝ) :
    quadForm M x = ∑ i : n, ∑ j : n, x i * M i j * x j := by
  simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem quadForm_smul_matrix (c : ℝ) (M : Matrix n n ℝ) (x : n → ℝ) :
    quadForm (c • M) x = c * quadForm M x := by
  rw [quadForm_eq_sum, quadForm_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- A finite real matrix is positive definite if and only if it is Hermitian (symmetric) and its
quadratic form is strictly positive on every nonzero vector. -/
theorem posDef_iff_quadForm_pos {M : Matrix n n ℝ} :
    M.PosDef ↔ M.IsHermitian ∧ ∀ x : n → ℝ, x ≠ 0 → 0 < quadForm M x := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; simp [quadForm]

/-- A real symmetric matrix whose quadratic form is `c`-coercive (`c > 0`) is positive definite. -/
theorem posDef_of_coercive {M : Matrix n n ℝ} {c : ℝ}
    (hM : M.IsHermitian) (hc : 0 < c)
    (hcoerc : ∀ x : n → ℝ, c * ∑ i : n, (x i) ^ 2 ≤ quadForm M x) :
    M.PosDef := by
  rw [posDef_iff_quadForm_pos]
  refine ⟨hM, fun x hx ↦ ?_⟩
  have hne : ∃ i : n, x i ≠ 0 := by by_contra hall; push Not at hall; exact hx (funext hall)
  obtain ⟨i, hi⟩ := hne
  have hsum : 0 < ∑ j : n, (x j) ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  exact lt_of_lt_of_le (mul_pos hc hsum) (hcoerc x)

end QuadForm

/-! ### Single-step Schur complement -/

section SchurComplement

/-- Single-step Schur complement obtained by eliminating coordinate `0` of an `(n + 1) × (n + 1)`
real matrix `M`. -/
@[expose] def schurComplement {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ M i.succ j.succ - (M 0 0)⁻¹ * M i.succ 0 * M 0 j.succ

theorem schurComplement_def {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    schurComplement M =
      Matrix.of fun i j ↦ M i.succ j.succ - (M 0 0)⁻¹ * M i.succ 0 * M 0 j.succ :=
  rfl

@[simp]
theorem schurComplement_apply {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin n) :
    schurComplement M i j = M i.succ j.succ - (M 0 0)⁻¹ * M i.succ 0 * M 0 j.succ :=
  rfl

/-- Symmetry (`IsHermitian`) is preserved by single-step Schur elimination. -/
theorem isHermitian_schurComplement {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : M.IsHermitian) :
    (schurComplement M).IsHermitian := by
  ext i j
  have hij : M j.succ i.succ = M i.succ j.succ := by
    simpa using congr_fun (congr_fun hM i.succ) j.succ
  have hi0 : M 0 i.succ = M i.succ 0 := by simpa using congr_fun (congr_fun hM i.succ) 0
  have hj0 : M j.succ 0 = M 0 j.succ := by simpa using congr_fun (congr_fun hM 0) j.succ
  simp only [Matrix.conjTranspose_apply, star_trivial, schurComplement_apply, hij, hi0, hj0]
  ring

/-- Exact completing-the-square identity decomposing the quadratic form of a real symmetric
matrix `M` with nonzero `(0, 0)` pivot into its pivot square and the quadratic form of
`schurComplement M`. -/
theorem quadForm_eq_pivot_add_schurComplement {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : M.IsHermitian) (h0 : M 0 0 ≠ 0) (x : Fin (n + 1) → ℝ) :
    quadForm M x =
      M 0 0 * (x 0 + (M 0 0)⁻¹ * ∑ j : Fin n, M 0 j.succ * x j.succ) ^ 2 +
        quadForm (schurComplement M) (fun j ↦ x j.succ) := by
  have hsym : ∀ i : Fin n, M i.succ 0 = M 0 i.succ := fun i ↦ by
    simpa using congr_fun (congr_fun hM 0) i.succ
  set s : ℝ := ∑ j : Fin n, M 0 j.succ * x j.succ with hs_def
  have hsum_split :
      quadForm M x =
        M 0 0 * (x 0) ^ 2 + 2 * x 0 * s +
          ∑ i : Fin n, ∑ j : Fin n, x i.succ * M i.succ j.succ * x j.succ := by
    rw [quadForm_eq_sum, Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, x i.succ * M i.succ 0 * x 0 = x 0 * s := by
      rw [hs_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hsym i]; ring
    have h2 : ∑ j : Fin n, x 0 * M 0 j.succ * x j.succ = x 0 * s := by
      rw [hs_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2]; ring
  have hschur :
      quadForm (schurComplement M) (fun j ↦ x j.succ) =
        (∑ i : Fin n, ∑ j : Fin n, x i.succ * M i.succ j.succ * x j.succ) -
          (M 0 0)⁻¹ * s ^ 2 := by
    rw [quadForm_eq_sum]
    have hexpand :
        ∀ i j : Fin n,
          x i.succ * schurComplement M i j * x j.succ =
            x i.succ * M i.succ j.succ * x j.succ -
              (M 0 0)⁻¹ * (M 0 i.succ * x i.succ) * (M 0 j.succ * x j.succ) := fun i j ↦ by
      simp only [schurComplement_apply, hsym i]; ring
    simp_rw [hexpand, Finset.sum_sub_distrib]; congr 1
    rw [sq, hs_def, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_split, hschur]; field_simp [h0]; ring

/-- A real symmetric `(n + 1) × (n + 1)` matrix is positive definite if and only if its leading
pivot `M 0 0` is strictly positive and its single-step Schur complement is positive definite. -/
theorem posDef_iff_schurComplement {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.IsHermitian) :
    M.PosDef ↔ 0 < M 0 0 ∧ (schurComplement M).PosDef := by
  constructor
  · intro hpos
    have h0 : 0 < M 0 0 := hpos.diag_pos
    refine ⟨h0, posDef_iff_quadForm_pos.mpr ⟨isHermitian_schurComplement hM, fun y hy ↦ ?_⟩⟩
    let x : Fin (n + 1) → ℝ := Fin.cases (-(M 0 0)⁻¹ * ∑ j : Fin n, M 0 j.succ * y j) y
    have hx : x ≠ 0 := fun hx0 ↦ hy (funext fun j ↦ by simpa [x] using congr_fun hx0 j.succ)
    have hqx := (posDef_iff_quadForm_pos.mp hpos).2 x hx
    rw [quadForm_eq_pivot_add_schurComplement hM h0.ne' x] at hqx
    have hzero : x 0 + (M 0 0)⁻¹ * ∑ j : Fin n, M 0 j.succ * x j.succ = 0 := by simp [x]
    simpa [x, hzero] using hqx
  · rintro ⟨h0, hS⟩
    refine posDef_iff_quadForm_pos.mpr ⟨hM, fun x hx ↦ ?_⟩
    rw [quadForm_eq_pivot_add_schurComplement hM h0.ne' x]
    let y : Fin n → ℝ := fun j ↦ x j.succ
    by_cases hy : y = 0
    · have hxsucc : ∀ j : Fin n, x j.succ = 0 := fun j ↦ congr_fun hy j
      have hx0 : x 0 ≠ 0 := fun h0x ↦ hx (funext fun i ↦ Fin.cases h0x hxsucc i)
      have hsum0 : ∑ j : Fin n, M 0 j.succ * x j.succ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hxsucc j, mul_zero]
      have hqy : quadForm (schurComplement M) y = 0 := by rw [hy, quadForm_zero_vec]
      change 0 < M 0 0 * (x 0 + (M 0 0)⁻¹ * ∑ j : Fin n, M 0 j.succ * x j.succ) ^ 2 +
        quadForm (schurComplement M) y
      have hrhs :
          M 0 0 * (x 0 + (M 0 0)⁻¹ * ∑ j : Fin n, M 0 j.succ * x j.succ) ^ 2 +
            quadForm (schurComplement M) y = M 0 0 * (x 0) ^ 2 := by rw [hsum0, hqy]; ring
      rw [hrhs]; exact mul_pos h0 (sq_pos_of_ne_zero hx0)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h0.le (sq_nonneg _))
        ((posDef_iff_quadForm_pos.mp hS).2 y hy)

end SchurComplement

/-! ### Block Schur step and iterated Gaussian elimination -/

section BlockSchur

/-- Updated cross block after one step of Schur elimination on row/column `0` of `A`. -/
@[expose] def schurStepQ {k m : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (Q : Matrix (Fin (k + 1)) (Fin m) ℝ) : Matrix (Fin k) (Fin m) ℝ :=
  Matrix.of fun i α ↦ Q i.succ α - (A 0 0)⁻¹ * A i.succ 0 * Q 0 α

theorem schurStepQ_def {k m : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (Q : Matrix (Fin (k + 1)) (Fin m) ℝ) :
    schurStepQ A Q = Matrix.of fun i α ↦ Q i.succ α - (A 0 0)⁻¹ * A i.succ 0 * Q 0 α :=
  rfl

@[simp]
theorem schurStepQ_apply {k m : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (Q : Matrix (Fin (k + 1)) (Fin m) ℝ) (i : Fin k) (α : Fin m) :
    schurStepQ A Q i α = Q i.succ α - (A 0 0)⁻¹ * A i.succ 0 * Q 0 α :=
  rfl

/-- Updated bottom-right block after one step of Schur elimination on row/column `0` of `A`. -/
@[expose] def schurStepP {k m : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (Q : Matrix (Fin (k + 1)) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun α β ↦ P α β - (A 0 0)⁻¹ * Q 0 α * Q 0 β

theorem schurStepP_def {k m : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (Q : Matrix (Fin (k + 1)) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ) :
    schurStepP A Q P = Matrix.of fun α β ↦ P α β - (A 0 0)⁻¹ * Q 0 α * Q 0 β :=
  rfl

@[simp]
theorem schurStepP_apply {k m : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (Q : Matrix (Fin (k + 1)) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ) (α β : Fin m) :
    schurStepP A Q P α β = P α β - (A 0 0)⁻¹ * Q 0 α * Q 0 β :=
  rfl

/-- Single-step block Schur complement of `Matrix.fromBlocks A Q Qᵀ P` eliminating row/column `0`
of the top-left block `A`. -/
@[expose] def schurStep {k m : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (Q : Matrix (Fin (k + 1)) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (schurComplement A) (schurStepQ A Q) (schurStepQ A Q)ᵀ (schurStepP A Q P)

theorem schurStep_def {k m : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (Q : Matrix (Fin (k + 1)) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ) :
    schurStep A Q P =
      Matrix.fromBlocks (schurComplement A) (schurStepQ A Q) (schurStepQ A Q)ᵀ
        (schurStepP A Q P) :=
  rfl

/-- The updated bottom-right block `schurStepP A Q P` remains symmetric. -/
theorem isHermitian_schurStepP {k m : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (Q : Matrix (Fin (k + 1)) (Fin m) ℝ) {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.IsHermitian) :
    (schurStepP A Q P).IsHermitian := by
  ext α β
  have hPαβ : P β α = P α β := by simpa using congr_fun (congr_fun hP α) β
  simp only [Matrix.conjTranspose_apply, star_trivial, schurStepP_apply, hPαβ]; ring

/-- A real block matrix `Matrix.fromBlocks A Q Qᵀ P` is Hermitian whenever `A` and `P` are. -/
theorem isHermitian_fromBlocks_symm {ι κ : Type*} {A : Matrix ι ι ℝ} {Q : Matrix ι κ ℝ}
    {P : Matrix κ κ ℝ} (hA : A.IsHermitian) (hP : P.IsHermitian) :
    (Matrix.fromBlocks A Q Qᵀ P).IsHermitian := by
  ext (i | α) (j | β)
  · simpa using congr_fun (congr_fun hA i) j
  · simp
  · simp
  · simpa using congr_fun (congr_fun hP α) β

/-- The single-step block Schur complement `schurStep A Q P` preserves symmetry. -/
theorem isHermitian_schurStep {k m : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (Q : Matrix (Fin (k + 1)) (Fin m) ℝ) {P : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (hP : P.IsHermitian) :
    (schurStep A Q P).IsHermitian :=
  isHermitian_fromBlocks_symm (isHermitian_schurComplement hA) (isHermitian_schurStepP Q hP)

/-- Exact rank-one update formula for the quadratic form of `schurStepP A Q P`. -/
theorem quadForm_schurStepP {k m : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (Q : Matrix (Fin (k + 1)) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) :
    quadForm (schurStepP A Q P) y =
      quadForm P y - (A 0 0)⁻¹ * (∑ α : Fin m, Q 0 α * y α) ^ 2 := by
  rw [quadForm_eq_sum, quadForm_eq_sum]
  have hexpand :
      ∀ α β : Fin m,
        y α * schurStepP A Q P α β * y β =
          y α * P α β * y β - (A 0 0)⁻¹ * (Q 0 α * y α) * (Q 0 β * y β) := fun α β ↦ by
    simp only [schurStepP_apply]; ring
  simp_rw [hexpand, Finset.sum_sub_distrib]; congr 1
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Expansion of the quadratic form of a symmetric block matrix `Matrix.fromBlocks A Q Qᵀ P`
on a split vector `Sum.elim x y`. -/
theorem quadForm_fromBlocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (Q : Matrix ι κ ℝ) (P : Matrix κ κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    quadForm (Matrix.fromBlocks A Q Qᵀ P) (Sum.elim x y) =
      quadForm A x + 2 * ∑ i : ι, ∑ α : κ, x i * Q i α * y α + quadForm P y := by
  rw [quadForm_eq_sum, quadForm_eq_sum, quadForm_eq_sum]
  simp_rw [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
    Finset.sum_add_distrib]
  have hcross :
      ∑ α : κ, ∑ i : ι, y α * Q i α * x i = ∑ i : ι, ∑ α : κ, x i * Q i α * y α := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcross]; ring

/-- Canonical index equivalence `(Fin (k + 1) ⊕ Fin m) ≃ Fin (1 + (k + m))` identifying coordinate
`0` of the top-left block with coordinate `0` of `Fin ((k + m) + 1)`. -/
private def blockSuccEquiv (k m : ℕ) : (Fin (k + 1) ⊕ Fin m) ≃ Fin ((k + m) + 1) :=
  let e1 : Fin (k + 1) ≃ (Unit ⊕ Fin k) :=
    { toFun := Fin.cases (Sum.inl ()) Sum.inr
      invFun := Sum.elim (fun _ ↦ 0) Fin.succ
      left_inv := fun i ↦ by refine Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun s ↦ by cases s <;> rfl }
  let e2 : (Unit ⊕ Fin (k + m)) ≃ Fin ((k + m) + 1) :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
      invFun := Fin.cases (Sum.inl ()) Sum.inr
      left_inv := fun s ↦ by cases s <;> simp
      right_inv := fun i ↦ by refine Fin.cases rfl (fun _ ↦ rfl) i }
  (((Equiv.sumCongr e1 (Equiv.refl (Fin m))).trans (Equiv.sumAssoc Unit (Fin k) (Fin m))).trans
    (Equiv.sumCongr (Equiv.refl Unit) finSumFinEquiv)).trans e2

private lemma blockSuccEquiv_symm_zero (k m : ℕ) :
    (blockSuccEquiv k m).symm 0 = Sum.inl 0 :=
  rfl

private lemma blockSuccEquiv_symm_succ (k m : ℕ) (j : Fin (k + m)) :
    (blockSuccEquiv k m).symm j.succ = Sum.map Fin.succ id (finSumFinEquiv.symm j) := by
  simp only [blockSuccEquiv, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk, Fin.cases_succ,
    Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply, Sum.map_inr]
  rcases finSumFinEquiv.symm j with i | α <;> rfl

private lemma schurStep_eq_submatrix_schurComplement {k m : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hA : A.IsHermitian)
    (Q : Matrix (Fin (k + 1)) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ) :
    schurStep A Q P =
      (schurComplement
        ((Matrix.fromBlocks A Q Qᵀ P).submatrix
          (blockSuccEquiv k m).symm (blockSuccEquiv k m).symm)).submatrix
        finSumFinEquiv finSumFinEquiv := by
  ext (i | α) (j | β)
  · simp [schurStep, schurComplement, blockSuccEquiv_symm_zero, blockSuccEquiv_symm_succ]
  · simp [schurStep, schurComplement, blockSuccEquiv_symm_zero, blockSuccEquiv_symm_succ]
  · have h0j : A j.succ 0 = A 0 j.succ := by simpa using congr_fun (congr_fun hA 0) j.succ
    simp only [schurStep, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, schurStepQ_apply,
      Matrix.submatrix_apply, schurComplement_apply, blockSuccEquiv_symm_zero,
      blockSuccEquiv_symm_succ, Equiv.symm_apply_apply, Sum.map_inr, id_eq, Sum.map_inl,
      Matrix.fromBlocks_apply₁₁, h0j]
    ring
  · simp [schurStep, schurComplement, blockSuccEquiv_symm_zero, blockSuccEquiv_symm_succ]

/-- Exact completing-the-square decomposition for one block Schur step on
`Matrix.fromBlocks A Q Qᵀ P`. -/
theorem quadForm_fromBlocks_eq_pivot_add_schurStep {k m : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {Q : Matrix (Fin (k + 1)) (Fin m) ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (h0 : A 0 0 ≠ 0) (x : Fin (k + 1) → ℝ) (y : Fin m → ℝ) :
    quadForm (Matrix.fromBlocks A Q Qᵀ P) (Sum.elim x y) =
      A 0 0 *
          (x 0 + (A 0 0)⁻¹ *
            ((∑ j : Fin k, A 0 j.succ * x j.succ) + ∑ α : Fin m, Q 0 α * y α)) ^ 2 +
        quadForm (schurStep A Q P) (Sum.elim (fun j ↦ x j.succ) y) := by
  have hsym : ∀ i : Fin k, A i.succ 0 = A 0 i.succ := fun i ↦ by
    simpa using congr_fun (congr_fun hA 0) i.succ
  set sA : ℝ := ∑ j : Fin k, A 0 j.succ * x j.succ with hsA_def
  set sQ : ℝ := ∑ α : Fin m, Q 0 α * y α with hsQ_def
  rw [quadForm_fromBlocks, quadForm_eq_pivot_add_schurComplement hA h0 x,
    schurStep_def, quadForm_fromBlocks, quadForm_schurStepP]
  have hcross_lhs :
      ∑ i : Fin (k + 1), ∑ α : Fin m, x i * Q i α * y α =
        x 0 * sQ + ∑ i : Fin k, ∑ α : Fin m, x i.succ * Q i.succ α * y α := by
    rw [Fin.sum_univ_succ]; congr 1
    rw [hsQ_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcross_rhs :
      ∑ i : Fin k, ∑ α : Fin m, x i.succ * schurStepQ A Q i α * y α =
        (∑ i : Fin k, ∑ α : Fin m, x i.succ * Q i.succ α * y α) - (A 0 0)⁻¹ * sA * sQ := by
    have hexpand :
        ∀ i : Fin k, ∀ α : Fin m,
          x i.succ * schurStepQ A Q i α * y α =
            x i.succ * Q i.succ α * y α -
              (A 0 0)⁻¹ * (A 0 i.succ * x i.succ) * (Q 0 α * y α) := fun i α ↦ by
      simp only [schurStepQ_apply, hsym i]; ring
    simp_rw [hexpand, Finset.sum_sub_distrib]; congr 1
    rw [hsA_def, hsQ_def, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcross_lhs, hcross_rhs]; field_simp [h0]; ring

/-- A symmetric `(k + 1) + m` block matrix is positive definite if and only if its leading pivot
`A 0 0` is strictly positive and its single-step block Schur complement `schurStep A Q P` is
positive definite. -/
theorem posDef_fromBlocks_iff_schurStep {k m : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {Q : Matrix (Fin (k + 1)) (Fin m) ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (hP : P.IsHermitian) :
    (Matrix.fromBlocks A Q Qᵀ P).PosDef ↔ 0 < A 0 0 ∧ (schurStep A Q P).PosDef := by
  let e := (blockSuccEquiv k m).symm
  let M' := (Matrix.fromBlocks A Q Qᵀ P).submatrix e e
  have hM' : M'.IsHermitian := (isHermitian_fromBlocks_symm hA hP).submatrix e
  have hequiv : (Matrix.fromBlocks A Q Qᵀ P).PosDef ↔ M'.PosDef := by
    constructor
    · exact fun h ↦ h.submatrix e.injective
    · intro h
      have hback : Matrix.fromBlocks A Q Qᵀ P = M'.submatrix e.symm e.symm := by
        ext i j; simp [M', e]
      rw [hback]; exact h.submatrix e.symm.injective
  have hS_equiv : (schurStep A Q P).PosDef ↔ (schurComplement M').PosDef := by
    rw [schurStep_eq_submatrix_schurComplement hA]
    constructor
    · intro h
      have hback : schurComplement M' =
          ((schurComplement M').submatrix finSumFinEquiv finSumFinEquiv).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm := by ext i j; simp
      rw [hback]; exact h.submatrix finSumFinEquiv.symm.injective
    · exact fun h ↦ h.submatrix finSumFinEquiv.injective
  have h0_eq : M' 0 0 = A 0 0 := by simp [M', e, blockSuccEquiv_symm_zero]
  rw [hequiv, posDef_iff_schurComplement hM', h0_eq, hS_equiv]

/-- A `0 + m` symmetric block matrix is positive definite if and only if its bottom-right block
`P` is positive definite. -/
theorem posDef_fromBlocks_zero_iff {m : ℕ}
    {A : Matrix (Fin 0) (Fin 0) ℝ} {Q : Matrix (Fin 0) (Fin m) ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ} :
    (Matrix.fromBlocks A Q Qᵀ P).PosDef ↔ P.PosDef := by
  let e : Fin m ≃ (Fin 0 ⊕ Fin m) :=
    { toFun := Sum.inr
      invFun := fun z ↦ z.rec Fin.elim0 id
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ by cases z with | inl i => exact Fin.elim0 i | inr _ => rfl }
  have hP : P = (Matrix.fromBlocks A Q Qᵀ P).submatrix e e := by ext; simp [e]
  constructor
  · intro h; rw [hP]; exact h.submatrix e.injective
  · intro h
    have hback : Matrix.fromBlocks A Q Qᵀ P = P.submatrix e.symm e.symm := by
      ext (i | _) (_ | _)
      · exact Fin.elim0 i
      · exact Fin.elim0 i
      · exact Fin.elim0 ‹Fin 0›
      · simp [e]
    rw [hback]; exact h.submatrix e.symm.injective

/-- State `(A_r, Q_r, P_r)` obtained after `r` successive steps of Schur elimination on the first
`r` rows and columns of a `(k + r) + m` symmetric block matrix. -/
@[expose] def gaussElimState :
    (r : ℕ) → {k m : ℕ} →
    Matrix (Fin (k + r)) (Fin (k + r)) ℝ →
    Matrix (Fin (k + r)) (Fin m) ℝ →
    Matrix (Fin m) (Fin m) ℝ →
    Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ
  | 0, _, _, A, Q, P => (A, Q, P)
  | r + 1, _, _, A, Q, P =>
      gaussElimState r (schurComplement A) (schurStepQ A Q) (schurStepP A Q P)

@[simp]
theorem gaussElimState_zero {k m : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin k) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ) :
    gaussElimState 0 A Q P = (A, Q, P) :=
  rfl

@[simp]
theorem gaussElimState_succ {r k m : ℕ} (A : Matrix (Fin (k + (r + 1))) (Fin (k + (r + 1))) ℝ)
    (Q : Matrix (Fin (k + (r + 1))) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ) :
    gaussElimState (r + 1) A Q P =
      gaussElimState r (schurComplement A) (schurStepQ A Q) (schurStepP A Q P) :=
  rfl

/-- Sequence of `r` pivots encountered during `r` steps of Schur elimination on a
`(k + r) × (k + r)` matrix `A`. -/
@[expose] def gaussElimPivots :
    (r : ℕ) → {k : ℕ} →
    Matrix (Fin (k + r)) (Fin (k + r)) ℝ → Fin r → ℝ
  | 0, _, _, s => Fin.elim0 s
  | r + 1, _, A, s => Fin.cases (A 0 0) (gaussElimPivots r (schurComplement A)) s

@[simp]
theorem gaussElimPivots_succ_zero {r k : ℕ}
    (A : Matrix (Fin (k + (r + 1))) (Fin (k + (r + 1))) ℝ) :
    gaussElimPivots (r + 1) A 0 = A 0 0 :=
  rfl

@[simp]
theorem gaussElimPivots_succ_succ {r k : ℕ}
    (A : Matrix (Fin (k + (r + 1))) (Fin (k + (r + 1))) ℝ) (s : Fin r) :
    gaussElimPivots (r + 1) A s.succ = gaussElimPivots r (schurComplement A) s :=
  rfl

/-- Positive definiteness of a `(k + r) + m` symmetric block matrix is equivalent to strict
positivity of all `r` elimination pivots together with positive definiteness of the reduced
`k + m` block matrix `gaussElimState r A Q P`. -/
theorem posDef_fromBlocks_iff_gaussElimState :
    ∀ (r : ℕ) {k m : ℕ}
      {A : Matrix (Fin (k + r)) (Fin (k + r)) ℝ}
      {Q : Matrix (Fin (k + r)) (Fin m) ℝ} {P : Matrix (Fin m) (Fin m) ℝ},
      A.IsHermitian → P.IsHermitian →
      ((Matrix.fromBlocks A Q Qᵀ P).PosDef ↔
        (∀ s : Fin r, 0 < gaussElimPivots r A s) ∧
          (Matrix.fromBlocks (gaussElimState r A Q P).1 (gaussElimState r A Q P).2.1
            (gaussElimState r A Q P).2.1ᵀ (gaussElimState r A Q P).2.2).PosDef)
  | 0, _, _, _, _, _, _, _ => by simp [gaussElimState]
  | r + 1, _, _, A, Q, P, hA, hP => by
    rw [posDef_fromBlocks_iff_schurStep hA hP, schurStep_def]
    rw [posDef_fromBlocks_iff_gaussElimState r
      (isHermitian_schurComplement hA) (isHermitian_schurStepP Q hP)]
    simp only [gaussElimState_succ]
    exact ⟨fun ⟨h0, hpiv, hrest⟩ ↦ ⟨fun s ↦ Fin.cases h0 hpiv s, hrest⟩,
      fun ⟨hpiv, hrest⟩ ↦ ⟨hpiv 0, fun s ↦ hpiv s.succ, hrest⟩⟩

end BlockSchur

/-! ### Explicit smallness thresholds for weighted Gaussian elimination -/

section Thresholds

/-- Explicit weight threshold controlling diagonal preservation and off-diagonal / cross-block
stability over `k` elimination steps. -/
@[expose] def gaussDiagThreshold (k : ℕ) (cDiag mOff : ℝ) : ℝ :=
  cDiag / (8 * (k + 1 : ℝ) * (mOff + 1))

theorem gaussDiagThreshold_def (k : ℕ) (cDiag mOff : ℝ) :
    gaussDiagThreshold k cDiag mOff = cDiag / (8 * (k + 1 : ℝ) * (mOff + 1)) :=
  rfl

/-- Explicit square-root cross-coupling threshold controlling bottom-right block coercivity over
`k` elimination steps with `m` remaining coordinates. -/
@[expose] def gaussCrossThreshold (k m : ℕ) (cDiag mCross cP : ℝ) : ℝ :=
  Real.sqrt (cDiag * cP / (16 * (k + 1 : ℝ) * (m + 1 : ℝ) * (mCross + 1) ^ 2))

theorem gaussCrossThreshold_def (k m : ℕ) (cDiag mCross cP : ℝ) :
    gaussCrossThreshold k m cDiag mCross cP =
      Real.sqrt (cDiag * cP / (16 * (k + 1 : ℝ) * (m + 1 : ℝ) * (mCross + 1) ^ 2)) :=
  rfl

/-- Explicit combined weight threshold for weighted Gaussian elimination under linear cross-block
scaling `|Q i α| ≤ mCross * σ i`. -/
@[expose] def gaussThreshold (k m : ℕ) (cDiag mOff mCross cP : ℝ) : ℝ :=
  min (gaussDiagThreshold k cDiag mOff)
    (cDiag * cP / (16 * (k + 1 : ℝ) * (m + 1 : ℝ) * (mCross + 1) ^ 2))

theorem gaussThreshold_def (k m : ℕ) (cDiag mOff mCross cP : ℝ) :
    gaussThreshold k m cDiag mOff mCross cP =
      min (gaussDiagThreshold k cDiag mOff)
        (cDiag * cP / (16 * (k + 1 : ℝ) * (m + 1 : ℝ) * (mCross + 1) ^ 2)) :=
  rfl

/-- The diagonal elimination threshold `gaussDiagThreshold k cDiag mOff` is strictly positive. -/
theorem gaussDiagThreshold_pos {k : ℕ} {cDiag mOff : ℝ}
    (hcDiag : 0 < cDiag) (hmOff : 0 ≤ mOff) :
    0 < gaussDiagThreshold k cDiag mOff := by
  rw [gaussDiagThreshold_def]; positivity

/-- The square-root cross-coupling threshold `gaussCrossThreshold k m cDiag mCross cP` is strictly
positive. -/
theorem gaussCrossThreshold_pos {k m : ℕ} {cDiag mCross cP : ℝ}
    (hcDiag : 0 < cDiag) (hmCross : 0 ≤ mCross) (hcP : 0 < cP) :
    0 < gaussCrossThreshold k m cDiag mCross cP := by
  rw [gaussCrossThreshold_def]; exact Real.sqrt_pos.mpr (by positivity)

/-- Square of the cross-coupling threshold `gaussCrossThreshold`. -/
theorem gaussCrossThreshold_sq {k m : ℕ} {cDiag mCross cP : ℝ}
    (hcDiag : 0 < cDiag) (hmCross : 0 ≤ mCross) (hcP : 0 < cP) :
    (gaussCrossThreshold k m cDiag mCross cP) ^ 2 =
      cDiag * cP / (16 * (k + 1 : ℝ) * (m + 1 : ℝ) * (mCross + 1) ^ 2) := by
  rw [gaussCrossThreshold_def]; exact Real.sq_sqrt (by positivity)

/-- The combined weight threshold `gaussThreshold k m cDiag mOff mCross cP` is strictly positive. -/
theorem gaussThreshold_pos {k m : ℕ} {cDiag mOff mCross cP : ℝ}
    (hcDiag : 0 < cDiag) (hmOff : 0 ≤ mOff) (hmCross : 0 ≤ mCross) (hcP : 0 < cP) :
    0 < gaussThreshold k m cDiag mOff mCross cP := by
  rw [gaussThreshold_def]; exact lt_min (gaussDiagThreshold_pos hcDiag hmOff) (by positivity)

/-- `gaussThreshold` is bounded above by `gaussDiagThreshold`. -/
theorem gaussThreshold_le_diag (k m : ℕ) (cDiag mOff mCross cP : ℝ) :
    gaussThreshold k m cDiag mOff mCross cP ≤ gaussDiagThreshold k cDiag mOff :=
  min_le_left _ _

/-- `Real.sqrt (gaussThreshold ...)` is bounded above by `gaussCrossThreshold`. -/
theorem sqrt_gaussThreshold_le_cross (k m : ℕ) (cDiag mOff mCross cP : ℝ) :
    Real.sqrt (gaussThreshold k m cDiag mOff mCross cP) ≤
      gaussCrossThreshold k m cDiag mCross cP :=
  Real.sqrt_le_sqrt (min_le_right _ _)

end Thresholds

/-! ### Single-step and inductive quantitative estimates -/

section WeightedGaussElimination

private lemma schurComplement_diag_ge {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {σ : Fin (n + 1) → ℝ}
    {c B δ : ℝ} (hA : A.IsHermitian) (hc : 0 < c)
    (hσ_pos : ∀ i, 0 < σ i) (hσ_le : ∀ i, σ i ≤ δ)
    (hdiag : ∀ i, c * σ i ≤ A i i)
    (hoff : ∀ i j, i ≠ j → |A i j| ≤ B * σ i * σ j) (i : Fin n) :
    (c - B ^ 2 / c * δ ^ 2) * σ i.succ ≤ schurComplement A i i := by
  have hsym : A 0 i.succ = A i.succ 0 := by simpa using congr_fun (congr_fun hA i.succ) 0
  have hAi0 : |A i.succ 0| ≤ B * σ i.succ * σ 0 := hoff i.succ 0 (Fin.succ_ne_zero i)
  have hsq : (A i.succ 0) ^ 2 ≤ (B * σ i.succ * σ 0) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hAi0 2
  have hσ0_pos := hσ_pos 0
  have hσi_pos := hσ_pos i.succ
  have hinv : (A 0 0)⁻¹ ≤ (c * σ 0)⁻¹ := inv_anti₀ (mul_pos hc hσ0_pos) (hdiag 0)
  have hδ : 0 ≤ δ := le_trans hσ0_pos.le (hσ_le 0)
  have hprod_δ : σ 0 * σ i.succ ≤ δ * δ :=
    mul_le_mul (hσ_le 0) (hσ_le i.succ) hσi_pos.le hδ
  have hterm : (A 0 0)⁻¹ * A i.succ 0 * A 0 i.succ ≤ (B ^ 2 / c * δ ^ 2) * σ i.succ := by
    have hrew : (A 0 0)⁻¹ * A i.succ 0 * A 0 i.succ = (A 0 0)⁻¹ * (A i.succ 0) ^ 2 := by
      rw [hsym]; ring
    rw [hrew]
    calc (A 0 0)⁻¹ * (A i.succ 0) ^ 2
        ≤ (c * σ 0)⁻¹ * (B * σ i.succ * σ 0) ^ 2 :=
          mul_le_mul hinv hsq (sq_nonneg _) (inv_nonneg.mpr (mul_pos hc hσ0_pos).le)
      _ = (B ^ 2 / c * σ i.succ) * (σ 0 * σ i.succ) := by field_simp [hc.ne', hσ0_pos.ne']
      _ ≤ (B ^ 2 / c * σ i.succ) * (δ * δ) := mul_le_mul_of_nonneg_left hprod_δ (by positivity)
      _ = (B ^ 2 / c * δ ^ 2) * σ i.succ := by ring
  simp only [schurComplement_apply]; linarith [hdiag i.succ]

private lemma schurComplement_off_abs_le {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {σ : Fin (n + 1) → ℝ}
    {c B δ : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hσ_pos : ∀ i, 0 < σ i) (hσ_le : ∀ i, σ i ≤ δ)
    (hdiag : ∀ i, c * σ i ≤ A i i)
    (hoff : ∀ i j, i ≠ j → |A i j| ≤ B * σ i * σ j)
    {i j : Fin n} (hij : i ≠ j) :
    |schurComplement A i j| ≤ (B + B ^ 2 / c * δ) * σ i.succ * σ j.succ := by
  have hσ0_pos := hσ_pos 0
  have hσi_pos := hσ_pos i.succ
  have hσj_pos := hσ_pos j.succ
  have hA0 : 0 < A 0 0 := lt_of_lt_of_le (mul_pos hc hσ0_pos) (hdiag 0)
  have hinv : (A 0 0)⁻¹ ≤ (c * σ 0)⁻¹ := inv_anti₀ (mul_pos hc hσ0_pos) (hdiag 0)
  have hAi0 := hoff i.succ 0 (Fin.succ_ne_zero i)
  have hA0j := hoff 0 j.succ (Fin.succ_ne_zero j).symm
  have hAij := hoff i.succ j.succ (fun h ↦ hij (Fin.succ_injective _ h))
  have hcorr : |(A 0 0)⁻¹ * A i.succ 0 * A 0 j.succ| ≤
      (B ^ 2 / c * δ) * σ i.succ * σ j.succ := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hA0)]
    calc (A 0 0)⁻¹ * |A i.succ 0| * |A 0 j.succ|
        ≤ (c * σ 0)⁻¹ * (B * σ i.succ * σ 0) * (B * σ 0 * σ j.succ) := by
          have h1 := mul_le_mul hinv hAi0 (abs_nonneg _) (inv_nonneg.mpr (mul_pos hc hσ0_pos).le)
          exact mul_le_mul h1 hA0j (abs_nonneg _) (by positivity)
      _ = (B ^ 2 / c * σ i.succ * σ j.succ) * σ 0 := by field_simp [hc.ne', hσ0_pos.ne']
      _ ≤ (B ^ 2 / c * σ i.succ * σ j.succ) * δ :=
          mul_le_mul_of_nonneg_left (hσ_le 0) (by positivity)
      _ = (B ^ 2 / c * δ) * σ i.succ * σ j.succ := by ring
  calc |schurComplement A i j|
      ≤ |A i.succ j.succ| + |(A 0 0)⁻¹ * A i.succ 0 * A 0 j.succ| := abs_sub _ _
    _ ≤ B * σ i.succ * σ j.succ + (B ^ 2 / c * δ) * σ i.succ * σ j.succ := add_le_add hAij hcorr
    _ = (B + B ^ 2 / c * δ) * σ i.succ * σ j.succ := by ring

private lemma schurStepQ_abs_le_gen {k m : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {Q : Matrix (Fin (k + 1)) (Fin m) ℝ}
    {σ φ : Fin (k + 1) → ℝ} {c B C δ : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hσ_pos : ∀ i, 0 < σ i)
    (hφ_prod : ∀ i : Fin k, σ i.succ * φ 0 ≤ δ * φ i.succ)
    (hdiag : ∀ i, c * σ i ≤ A i i)
    (hoff : ∀ i j, i ≠ j → |A i j| ≤ B * σ i * σ j)
    (hcross : ∀ i α, |Q i α| ≤ C * φ i) (i : Fin k) (α : Fin m) :
    |schurStepQ A Q i α| ≤ (C + B * C / c * δ) * φ i.succ := by
  have hσ0_pos := hσ_pos 0
  have hσi_pos := hσ_pos i.succ
  have hA0 : 0 < A 0 0 := lt_of_lt_of_le (mul_pos hc hσ0_pos) (hdiag 0)
  have hinv : (A 0 0)⁻¹ ≤ (c * σ 0)⁻¹ := inv_anti₀ (mul_pos hc hσ0_pos) (hdiag 0)
  have hAi0 := hoff i.succ 0 (Fin.succ_ne_zero i)
  have hcorr : |(A 0 0)⁻¹ * A i.succ 0 * Q 0 α| ≤ (B * C / c * δ) * φ i.succ := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hA0)]
    calc (A 0 0)⁻¹ * |A i.succ 0| * |Q 0 α|
        ≤ (c * σ 0)⁻¹ * (B * σ i.succ * σ 0) * (C * φ 0) := by
          have h1 := mul_le_mul hinv hAi0 (abs_nonneg _) (inv_nonneg.mpr (mul_pos hc hσ0_pos).le)
          exact mul_le_mul h1 (hcross 0 α) (abs_nonneg _) (by positivity)
      _ = (B * C / c) * (σ i.succ * φ 0) := by field_simp [hc.ne', hσ0_pos.ne']
      _ ≤ (B * C / c) * (δ * φ i.succ) :=
          mul_le_mul_of_nonneg_left (hφ_prod i) (by positivity)
      _ = (B * C / c * δ) * φ i.succ := by ring
  calc |schurStepQ A Q i α|
      ≤ |Q i.succ α| + |(A 0 0)⁻¹ * A i.succ 0 * Q 0 α| := abs_sub _ _
    _ ≤ C * φ i.succ + (B * C / c * δ) * φ i.succ := add_le_add (hcross i.succ α) hcorr
    _ = (C + B * C / c * δ) * φ i.succ := by ring

private lemma schurStepP_coercive_gen {k m : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {Q : Matrix (Fin (k + 1)) (Fin m) ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ} {σ φ : Fin (k + 1) → ℝ} {c C p τ : ℝ}
    (hc : 0 < c) (hσ_pos : ∀ i, 0 < σ i) (hφ_sq : (φ 0) ^ 2 ≤ σ 0 * τ)
    (hdiag : ∀ i, c * σ i ≤ A i i) (hcross : ∀ i α, |Q i α| ≤ C * φ i)
    (hcoerc : ∀ y : Fin m → ℝ, p * ∑ α : Fin m, (y α) ^ 2 ≤ quadForm P y) (y : Fin m → ℝ) :
    (p - (m : ℝ) * C ^ 2 / c * τ) * ∑ α : Fin m, (y α) ^ 2 ≤
      quadForm (schurStepP A Q P) y := by
  have hσ0_pos := hσ_pos 0
  have hinv : (A 0 0)⁻¹ ≤ (c * σ 0)⁻¹ := inv_anti₀ (mul_pos hc hσ0_pos) (hdiag 0)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun α ↦ Q 0 α) y
  have hQsum : ∑ α : Fin m, (Q 0 α) ^ 2 ≤ (m : ℝ) * C ^ 2 * (σ 0 * τ) := by
    calc ∑ α : Fin m, (Q 0 α) ^ 2
        ≤ ∑ _α : Fin m, (C * φ 0) ^ 2 := Finset.sum_le_sum fun α _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcross 0 α) 2
      _ = ((m : ℝ) * C ^ 2) * (φ 0) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ((m : ℝ) * C ^ 2) * (σ 0 * τ) := mul_le_mul_of_nonneg_left hφ_sq (by positivity)
      _ = (m : ℝ) * C ^ 2 * (σ 0 * τ) := by ring
  have hysum : 0 ≤ ∑ α : Fin m, (y α) ^ 2 := Finset.sum_nonneg fun α _ ↦ sq_nonneg _
  have hloss : (A 0 0)⁻¹ * (∑ α : Fin m, Q 0 α * y α) ^ 2 ≤
      ((m : ℝ) * C ^ 2 / c * τ) * ∑ α : Fin m, (y α) ^ 2 := by
    calc (A 0 0)⁻¹ * (∑ α : Fin m, Q 0 α * y α) ^ 2
        ≤ (c * σ 0)⁻¹ * ((m : ℝ) * C ^ 2 * (σ 0 * τ) * ∑ α : Fin m, (y α) ^ 2) :=
          mul_le_mul hinv (hcs.trans (mul_le_mul_of_nonneg_right hQsum hysum))
            (sq_nonneg _) (inv_nonneg.mpr (mul_pos hc hσ0_pos).le)
      _ = ((m : ℝ) * C ^ 2 / c * τ) * ∑ α : Fin m, (y α) ^ 2 := by
          field_simp [hc.ne', hσ0_pos.ne']
  rw [quadForm_schurStepP]; linarith [hcoerc y]

private lemma weightedGaussElimination_gen_aux :
    ∀ (r : ℕ) {k m : ℕ}
      {A : Matrix (Fin (k + r)) (Fin (k + r)) ℝ}
      {Q : Matrix (Fin (k + r)) (Fin m) ℝ} {P : Matrix (Fin m) (Fin m) ℝ}
      {σ φ : Fin (k + r) → ℝ}
      {cLow bHi cHi pLow Δc ΔB ΔC Δp δ τ c B C p : ℝ},
      A.IsHermitian → P.IsHermitian →
      0 < cLow → 0 ≤ bHi → 0 ≤ cHi → 0 < pLow →
      0 ≤ Δc → 0 ≤ ΔB → 0 ≤ ΔC → 0 ≤ Δp →
      0 ≤ δ → 0 ≤ τ → 0 ≤ B → 0 ≤ C →
      bHi ^ 2 / cLow * δ ^ 2 ≤ Δc →
      bHi ^ 2 / cLow * δ ≤ ΔB →
      bHi * cHi / cLow * δ ≤ ΔC →
      (m : ℝ) * cHi ^ 2 / cLow * τ ≤ Δp →
      cLow + (r : ℝ) * Δc ≤ c →
      B + (r : ℝ) * ΔB ≤ bHi →
      C + (r : ℝ) * ΔC ≤ cHi →
      pLow + (r : ℝ) * Δp ≤ p →
      (∀ i, 0 < σ i) → (∀ i, σ i ≤ δ) →
      (∀ i, 0 ≤ φ i) → (∀ i j, σ i * φ j ≤ δ * φ i) → (∀ i, (φ i) ^ 2 ≤ σ i * τ) →
      (∀ i, c * σ i ≤ A i i) →
      (∀ i j, i ≠ j → |A i j| ≤ B * σ i * σ j) →
      (∀ i α, |Q i α| ≤ C * φ i) →
      (∀ y : Fin m → ℝ, p * ∑ α : Fin m, (y α) ^ 2 ≤ quadForm P y) →
      let st := gaussElimState r A Q P
      st.1.IsHermitian ∧ st.2.2.IsHermitian ∧
        (∀ s : Fin r, cLow * σ (Fin.castLE (Nat.le_add_left r k) s) ≤ gaussElimPivots r A s) ∧
        (∀ i : Fin k, cLow * σ (Fin.addNat i r) ≤ st.1 i i) ∧
        (∀ i j : Fin k, i ≠ j →
          |st.1 i j| ≤ bHi * σ (Fin.addNat i r) * σ (Fin.addNat j r)) ∧
        (∀ i : Fin k, ∀ α : Fin m, |st.2.1 i α| ≤ cHi * φ (Fin.addNat i r)) ∧
        (∀ y : Fin m → ℝ, pLow * ∑ α : Fin m, (y α) ^ 2 ≤ quadForm st.2.2 y)
  | 0, k, m, A, Q, P, σ, φ, cLow, bHi, cHi, pLow, _, _, _, _, _, _, c, B, C, p,
      hA, hP, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hc_bud, hB_bud, hC_bud, hp_bud, hσ_pos, _, hφ_nonneg, _, _, hdiag, hoff, hcross, hcoerc => by
    simp only [Nat.cast_zero, zero_mul, add_zero] at hc_bud hB_bud hC_bud hp_bud
    refine ⟨hA, hP, fun s ↦ Fin.elim0 s, ?_, ?_, ?_, ?_⟩
    · intro i; have hi : Fin.addNat i 0 = i := by ext; simp
      rw [hi]; exact (mul_le_mul_of_nonneg_right hc_bud (hσ_pos i).le).trans (hdiag i)
    · intro i j hij
      have hi : Fin.addNat i 0 = i := by ext; simp
      have hj : Fin.addNat j 0 = j := by ext; simp
      rw [hi, hj]
      have hprod : 0 ≤ σ i * σ j := mul_nonneg (hσ_pos i).le (hσ_pos j).le
      exact (hoff i j hij).trans <| by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hB_bud hprod
    · intro i α; have hi : Fin.addNat i 0 = i := by ext; simp
      rw [hi]; exact (hcross i α).trans (mul_le_mul_of_nonneg_right hC_bud (hφ_nonneg i))
    · intro y
      have hysum : 0 ≤ ∑ α : Fin m, (y α) ^ 2 := Finset.sum_nonneg fun α _ ↦ sq_nonneg _
      exact (mul_le_mul_of_nonneg_right hp_bud hysum).trans (hcoerc y)
  | r + 1, k, m, A, Q, P, σ, φ, cLow, bHi, cHi, pLow, Δc, ΔB, ΔC, Δp, δ, τ, c, B, C, p,
      hA, hP, hcLow, hbHi, hcHi, hpLow, hΔc, hΔB, hΔC, hΔp, hδ, hτ, hB, hC,
      hstep_c, hstep_B, hstep_C, hstep_p,
      hc_bud, hB_bud, hC_bud, hp_bud, hσ_pos, hσ_le, hφ_nonneg, hφ_prod, hφ_sq,
      hdiag, hoff, hcross, hcoerc => by
    have hc_ge : cLow ≤ c := by nlinarith
    have hc_pos : 0 < c := lt_of_lt_of_le hcLow hc_ge
    have hB_le : B ≤ bHi := by nlinarith
    have hC_le : C ≤ cHi := by nlinarith
    have hinv_c : c⁻¹ ≤ cLow⁻¹ := inv_anti₀ hcLow hc_ge
    have hdiv_B2 : B ^ 2 / c ≤ bHi ^ 2 / cLow := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul (pow_le_pow_left₀ hB hB_le 2) hinv_c (inv_nonneg.mpr hc_pos.le) (sq_nonneg _)
    have hdiv_BC : B * C / c ≤ bHi * cHi / cLow := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul hB_le hC_le hC hbHi) hinv_c (inv_nonneg.mpr hc_pos.le)
        (mul_nonneg hbHi hcHi)
    have hdiv_C2 : (m : ℝ) * C ^ 2 / c ≤ (m : ℝ) * cHi ^ 2 / cLow := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC hC_le 2) (Nat.cast_nonneg m))
        hinv_c (inv_nonneg.mpr hc_pos.le) (by positivity)
    have hc'_bud : cLow + (r : ℝ) * Δc ≤ c - B ^ 2 / c * δ ^ 2 := by
      have := (mul_le_mul_of_nonneg_right hdiv_B2 (sq_nonneg δ)).trans hstep_c
      push_cast at hc_bud; linarith
    have hB'_bud : (B + B ^ 2 / c * δ) + (r : ℝ) * ΔB ≤ bHi := by
      have := (mul_le_mul_of_nonneg_right hdiv_B2 hδ).trans hstep_B
      push_cast at hB_bud; linarith
    have hC'_bud : (C + B * C / c * δ) + (r : ℝ) * ΔC ≤ cHi := by
      have := (mul_le_mul_of_nonneg_right hdiv_BC hδ).trans hstep_C
      push_cast at hC_bud; linarith
    have hp'_bud : pLow + (r : ℝ) * Δp ≤ p - (m : ℝ) * C ^ 2 / c * τ := by
      have := (mul_le_mul_of_nonneg_right hdiv_C2 hτ).trans hstep_p
      push_cast at hp_bud; linarith
    have ih := weightedGaussElimination_gen_aux r
      (A := schurComplement A) (Q := schurStepQ A Q) (P := schurStepP A Q P)
      (σ := fun i ↦ σ i.succ) (φ := fun i ↦ φ i.succ)
      (isHermitian_schurComplement hA) (isHermitian_schurStepP Q hP)
      hcLow hbHi hcHi hpLow hΔc hΔB hΔC hΔp hδ hτ (by positivity) (by positivity)
      hstep_c hstep_B hstep_C hstep_p hc'_bud hB'_bud hC'_bud hp'_bud
      (fun i ↦ hσ_pos i.succ) (fun i ↦ hσ_le i.succ) (fun i ↦ hφ_nonneg i.succ)
      (fun i j ↦ hφ_prod i.succ j.succ) (fun i ↦ hφ_sq i.succ)
      (fun i ↦ schurComplement_diag_ge hA hc_pos hσ_pos hσ_le hdiag hoff i)
      (fun _ _ hij ↦ schurComplement_off_abs_le hc_pos hB hσ_pos hσ_le hdiag hoff hij)
      (fun i α ↦ schurStepQ_abs_le_gen hc_pos hB hC hσ_pos
        (fun l ↦ hφ_prod l.succ 0) hdiag hoff hcross i α)
      (fun y ↦ schurStepP_coercive_gen hc_pos hσ_pos (hφ_sq 0) hdiag hcross hcoerc y)
    rcases ih with ⟨hA', hP', hpiv', hdiag', hoff', hcross', hcoerc'⟩
    refine ⟨hA', hP', fun s ↦ Fin.cases ?_ (fun t ↦ hpiv' t) s, hdiag', hoff', hcross', hcoerc'⟩
    exact (mul_le_mul_of_nonneg_right hc_ge (hσ_pos 0).le).trans (hdiag 0)

private lemma step_budget_ineqs {r : ℕ} {cDiag mOff mCross δ : ℝ}
    (hcDiag : 0 < cDiag) (hmOff : 0 ≤ mOff) (hmCross : 0 ≤ mCross)
    (hδ_nonneg : 0 ≤ δ) (hδ_diag : δ ≤ gaussDiagThreshold r cDiag mOff) :
    (2 * mOff) ^ 2 / (cDiag / 2) * δ ^ 2 ≤ cDiag / (2 * (r + 1 : ℝ)) ∧
      (2 * mOff) ^ 2 / (cDiag / 2) * δ ≤ mOff / (r + 1 : ℝ) ∧
      (2 * mOff) * (2 * mCross) / (cDiag / 2) * δ ≤ mCross / (r + 1 : ℝ) := by
  have hr1 : (0 : ℝ) < (r + 1 : ℝ) := by positivity
  have h8 : 8 * (r + 1 : ℝ) * (mOff + 1) * δ ≤ cDiag := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (r + 1 : ℝ) * (mOff + 1))).mp hδ_diag
    linarith
  have hfrac : 8 * (r + 1 : ℝ) * mOff * δ ≤ cDiag := by
    have : mOff ≤ mOff + 1 := by linarith
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (2 * mOff) ^ 2 / (cDiag / 2) * δ ^ 2 = 8 * (mOff * δ) ^ 2 / cDiag := by
      field_simp [hcDiag.ne']; ring
    rw [h1, div_le_div_iff₀ hcDiag (by positivity : (0 : ℝ) < 2 * (r + 1 : ℝ))]
    have hsq : (8 * (r + 1 : ℝ) * (mOff * δ)) ^ 2 ≤ cDiag ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith : 8 * (r + 1 : ℝ) * (mOff * δ) ≤ cDiag) 2
    have hrge : (1 : ℝ) ≤ (r + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
    nlinarith [sq_nonneg (mOff * δ), hrge]
  · have h1 : (2 * mOff) ^ 2 / (cDiag / 2) * δ = 8 * mOff ^ 2 * δ / cDiag := by
      field_simp [hcDiag.ne']; ring
    rw [h1, div_le_div_iff₀ hcDiag hr1]; nlinarith
  · have h1 : (2 * mOff) * (2 * mCross) / (cDiag / 2) * δ = 8 * mOff * mCross * δ / cDiag := by
      field_simp [hcDiag.ne']; ring
    rw [h1, div_le_div_iff₀ hcDiag hr1]; nlinarith

private lemma step_budget_coerc_ineq {r m : ℕ} {cDiag mCross cP t : ℝ}
    (hcDiag : 0 < cDiag) (hmCross : 0 ≤ mCross) (hcP : 0 < cP)
    (ht : t ≤ cDiag * cP / (16 * (r + 1 : ℝ) * (m + 1 : ℝ) * (mCross + 1) ^ 2)) :
    (m : ℝ) * (2 * mCross) ^ 2 / (cDiag / 2) * t ≤ cP / (2 * (r + 1 : ℝ)) := by
  have h16 : 16 * (r + 1 : ℝ) * (m + 1 : ℝ) * (mCross + 1) ^ 2 * t ≤ cDiag * cP := by
    have := (le_div_iff₀ (by positivity :
      (0 : ℝ) < 16 * (r + 1 : ℝ) * (m + 1 : ℝ) * (mCross + 1) ^ 2)).mp ht
    linarith
  have hmle : (m : ℝ) ≤ (m + 1 : ℝ) := by linarith
  have hCle : mCross ^ 2 ≤ (mCross + 1) ^ 2 := by nlinarith
  have h1 : (m : ℝ) * (2 * mCross) ^ 2 / (cDiag / 2) * t =
      8 * (m : ℝ) * mCross ^ 2 * t / cDiag := by field_simp [hcDiag.ne']; ring
  rw [h1, div_le_div_iff₀ hcDiag (by positivity : (0 : ℝ) < 2 * (r + 1 : ℝ))]
  have hprod : (m : ℝ) * mCross ^ 2 ≤ (m + 1 : ℝ) * (mCross + 1) ^ 2 :=
    mul_le_mul hmle hCle (sq_nonneg _) (by positivity)
  by_cases ht0 : 0 ≤ t
  · have hstep :
        16 * (r + 1 : ℝ) * ((m : ℝ) * mCross ^ 2) * t ≤
          16 * (r + 1 : ℝ) * ((m + 1 : ℝ) * (mCross + 1) ^ 2) * t := by gcongr
    linarith
  · push Not at ht0
    have hnonpos : 8 * (m : ℝ) * mCross ^ 2 * t * (2 * (r + 1 : ℝ)) ≤ 0 := by
      have : 0 ≤ 8 * (m : ℝ) * mCross ^ 2 * (2 * (r + 1 : ℝ)) := by positivity
      nlinarith
    linarith [mul_pos hcP hcDiag]

private lemma budget_half_le (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x / 2 + (r : ℝ) * (x / (2 * (r + 1 : ℝ))) ≤ x := by
  have hr : (0 : ℝ) < 2 * (r + 1 : ℝ) := by positivity
  have hsub : 0 ≤ x - (x / 2 + (r : ℝ) * (x / (2 * (r + 1 : ℝ)))) := by
    have heq : x - (x / 2 + (r : ℝ) * (x / (2 * (r + 1 : ℝ)))) = x / (2 * (r + 1 : ℝ)) := by
      field_simp [hr.ne']; ring
    rw [heq]; positivity
  linarith

private lemma budget_two_mul_ge (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x + (r : ℝ) * (x / (r + 1 : ℝ)) ≤ 2 * x := by
  have hr : (0 : ℝ) < (r + 1 : ℝ) := by positivity
  have hsub : 0 ≤ 2 * x - (x + (r : ℝ) * (x / (r + 1 : ℝ))) := by
    have heq : 2 * x - (x + (r : ℝ) * (x / (r + 1 : ℝ))) = x / (r + 1 : ℝ) := by
      field_simp [hr.ne']; ring
    rw [heq]; positivity
  linarith

/-- **Inductive weighted Gaussian elimination (linear cross scaling).**
Eliminating the first `r` rows and columns of a real symmetric `(k + r) + m` block matrix
`Matrix.fromBlocks A Q Qᵀ P` whose weights satisfy
`0 < σ i ≤ gaussThreshold r m cDiag mOff mCross cP` preserves symmetry, keeps every pivot bounded
below by `(cDiag / 2) * σ s`, keeps remaining diagonal entries bounded below by
`(cDiag / 2) * σ (i + r)`, preserves the `σ i * σ j` off-diagonal bound (with constant `2 * mOff`),
preserves the `σ i` cross-block bound (with constant `2 * mCross`), and keeps the reduced
bottom-right block `(cP / 2)`-coercive and positive definite. -/
theorem weightedGaussElimination {r k m : ℕ}
    {A : Matrix (Fin (k + r)) (Fin (k + r)) ℝ}
    {Q : Matrix (Fin (k + r)) (Fin m) ℝ} {P : Matrix (Fin m) (Fin m) ℝ}
    {σ : Fin (k + r) → ℝ} {cDiag mOff mCross cP : ℝ}
    (hA : A.IsHermitian) (hP : P.IsHermitian)
    (hcDiag : 0 < cDiag) (hmOff : 0 ≤ mOff) (hmCross : 0 ≤ mCross) (hcP : 0 < cP)
    (hσ_pos : ∀ i, 0 < σ i)
    (hσ_le : ∀ i, σ i ≤ gaussThreshold r m cDiag mOff mCross cP)
    (hdiag : ∀ i, cDiag * σ i ≤ A i i)
    (hoff : ∀ i j, i ≠ j → |A i j| ≤ mOff * σ i * σ j)
    (hcross : ∀ i α, |Q i α| ≤ mCross * σ i)
    (hcoerc : ∀ y : Fin m → ℝ, cP * ∑ α : Fin m, (y α) ^ 2 ≤ quadForm P y) :
    let st := gaussElimState r A Q P
    st.1.IsHermitian ∧ st.2.2.IsHermitian ∧
      (∀ s : Fin r,
        (cDiag / 2) * σ (Fin.castLE (Nat.le_add_left r k) s) ≤ gaussElimPivots r A s) ∧
      (∀ i : Fin k, (cDiag / 2) * σ (Fin.addNat i r) ≤ st.1 i i) ∧
      (∀ i j : Fin k, i ≠ j →
        |st.1 i j| ≤ (2 * mOff) * σ (Fin.addNat i r) * σ (Fin.addNat j r)) ∧
      (∀ i : Fin k, ∀ α : Fin m, |st.2.1 i α| ≤ (2 * mCross) * σ (Fin.addNat i r)) ∧
      (∀ y : Fin m → ℝ, (cP / 2) * ∑ α : Fin m, (y α) ^ 2 ≤ quadForm st.2.2 y) ∧
      st.2.2.PosDef := by
  set δ := gaussThreshold r m cDiag mOff mCross cP
  have hδ_pos : 0 < δ := gaussThreshold_pos hcDiag hmOff hmCross hcP
  have hbud := step_budget_ineqs (r := r) hcDiag hmOff hmCross hδ_pos.le
    (gaussThreshold_le_diag r m cDiag mOff mCross cP)
  have hcoerc_bud := step_budget_coerc_ineq (r := r) (m := m) hcDiag hmCross hcP
    (min_le_right _ _ : δ ≤ cDiag * cP / (16 * (r + 1 : ℝ) * (m + 1 : ℝ) * (mCross + 1) ^ 2))
  have haux := weightedGaussElimination_gen_aux r (φ := σ) (τ := δ)
    hA hP (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    hδ_pos.le hδ_pos.le hmOff hmCross
    hbud.1 hbud.2.1 hbud.2.2 hcoerc_bud
    (budget_half_le r hcDiag.le) (budget_two_mul_ge r hmOff)
    (budget_two_mul_ge r hmCross) (budget_half_le r hcP.le)
    hσ_pos hσ_le (fun i ↦ (hσ_pos i).le)
    (fun i j ↦ by
      calc σ i * σ j = σ j * σ i := mul_comm _ _
        _ ≤ δ * σ i := mul_le_mul_of_nonneg_right (hσ_le j) (hσ_pos i).le)
    (fun i ↦ by rw [sq]; exact mul_le_mul_of_nonneg_left (hσ_le i) (hσ_pos i).le)
    hdiag hoff hcross hcoerc
  rcases haux with ⟨hA', hP', hpiv, hdiag', hoff', hcross', hcoerc'⟩
  exact ⟨hA', hP', hpiv, hdiag', hoff', hcross', hcoerc',
    posDef_of_coercive hP' (by positivity) hcoerc'⟩

/-- **Inductive weighted Gaussian elimination (square-root cross scaling).**
Eliminating the first `r` rows and columns of a real symmetric `(k + r) + m` block matrix
`Matrix.fromBlocks A Q Qᵀ P` with `0 < σ i ≤ gaussDiagThreshold r cDiag mOff` and square-root
cross bound `|Q i α| ≤ mCross * Real.sqrt (σ i) * η`
(`0 ≤ η ≤ gaussCrossThreshold r m cDiag mCross cP`) preserves symmetry, pivot positivity
`≥ (cDiag / 2) * σ s`, off-diagonal `σ i * σ j` scaling, square-root cross scaling
`2 * mCross * Real.sqrt (σ (i + r)) * η`, and `(cP / 2)`-coercivity (hence positive definiteness)
of the reduced bottom-right block. -/
theorem weightedGaussElimination_sqrt {r k m : ℕ}
    {A : Matrix (Fin (k + r)) (Fin (k + r)) ℝ}
    {Q : Matrix (Fin (k + r)) (Fin m) ℝ} {P : Matrix (Fin m) (Fin m) ℝ}
    {σ : Fin (k + r) → ℝ} {cDiag mOff mCross cP η : ℝ}
    (hA : A.IsHermitian) (hP : P.IsHermitian)
    (hcDiag : 0 < cDiag) (hmOff : 0 ≤ mOff) (hmCross : 0 ≤ mCross) (hcP : 0 < cP)
    (hη_nonneg : 0 ≤ η) (hη_le : η ≤ gaussCrossThreshold r m cDiag mCross cP)
    (hσ_pos : ∀ i, 0 < σ i) (hσ_le : ∀ i, σ i ≤ gaussDiagThreshold r cDiag mOff)
    (hdiag : ∀ i, cDiag * σ i ≤ A i i)
    (hoff : ∀ i j, i ≠ j → |A i j| ≤ mOff * σ i * σ j)
    (hcross : ∀ i α, |Q i α| ≤ mCross * Real.sqrt (σ i) * η)
    (hcoerc : ∀ y : Fin m → ℝ, cP * ∑ α : Fin m, (y α) ^ 2 ≤ quadForm P y) :
    let st := gaussElimState r A Q P
    st.1.IsHermitian ∧ st.2.2.IsHermitian ∧
      (∀ s : Fin r,
        (cDiag / 2) * σ (Fin.castLE (Nat.le_add_left r k) s) ≤ gaussElimPivots r A s) ∧
      (∀ i : Fin k, (cDiag / 2) * σ (Fin.addNat i r) ≤ st.1 i i) ∧
      (∀ i j : Fin k, i ≠ j →
        |st.1 i j| ≤ (2 * mOff) * σ (Fin.addNat i r) * σ (Fin.addNat j r)) ∧
      (∀ i : Fin k, ∀ α : Fin m,
        |st.2.1 i α| ≤ (2 * mCross) * Real.sqrt (σ (Fin.addNat i r)) * η) ∧
      (∀ y : Fin m → ℝ, (cP / 2) * ∑ α : Fin m, (y α) ^ 2 ≤ quadForm st.2.2 y) ∧
      st.2.2.PosDef := by
  set δ := gaussDiagThreshold r cDiag mOff
  have hδ_pos : 0 < δ := gaussDiagThreshold_pos hcDiag hmOff
  have hbud := step_budget_ineqs (r := r) hcDiag hmOff hmCross hδ_pos.le le_rfl
  have hη2 : η ^ 2 ≤ cDiag * cP / (16 * (r + 1 : ℝ) * (m + 1 : ℝ) * (mCross + 1) ^ 2) := by
    rw [← gaussCrossThreshold_sq hcDiag hmCross hcP]
    exact pow_le_pow_left₀ hη_nonneg hη_le 2
  have hcoerc_bud := step_budget_coerc_ineq (r := r) (m := m) hcDiag hmCross hcP hη2
  have haux := weightedGaussElimination_gen_aux r
    (φ := fun i ↦ Real.sqrt (σ i) * η) (τ := η ^ 2)
    hA hP (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    hδ_pos.le (sq_nonneg η) hmOff hmCross
    hbud.1 hbud.2.1 hbud.2.2 hcoerc_bud
    (budget_half_le r hcDiag.le) (budget_two_mul_ge r hmOff)
    (budget_two_mul_ge r hmCross) (budget_half_le r hcP.le)
    hσ_pos hσ_le (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) hη_nonneg)
    (fun i j ↦ by
      have hsqi : σ i = (Real.sqrt (σ i)) ^ 2 := (Real.sq_sqrt (hσ_pos i).le).symm
      have hprod : Real.sqrt (σ i) * Real.sqrt (σ j) ≤ δ := by
        calc Real.sqrt (σ i) * Real.sqrt (σ j)
            ≤ Real.sqrt δ * Real.sqrt δ :=
              mul_le_mul (Real.sqrt_le_sqrt (hσ_le i)) (Real.sqrt_le_sqrt (hσ_le j))
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = δ := Real.mul_self_sqrt hδ_pos.le
      have halg : σ i * (Real.sqrt (σ j) * η) =
          (Real.sqrt (σ i) * Real.sqrt (σ j)) * (Real.sqrt (σ i) * η) := by
        conv_lhs => rw [hsqi]
        ring
      rw [halg]
      exact mul_le_mul_of_nonneg_right hprod (mul_nonneg (Real.sqrt_nonneg _) hη_nonneg))
    (fun i ↦ by
      have hsq : (Real.sqrt (σ i) * η) ^ 2 = σ i * η ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hσ_pos i).le]
      exact hsq.le)
    hdiag hoff (fun i α ↦ by simpa [mul_assoc] using hcross i α) hcoerc
  rcases haux with ⟨hA', hP', hpiv, hdiag', hoff', hcross', hcoerc'⟩
  refine ⟨hA', hP', hpiv, hdiag', hoff', fun i α ↦ ?_, hcoerc',
    posDef_of_coercive hP' (by positivity) hcoerc'⟩
  simpa [mul_assoc] using hcross' i α

end WeightedGaussElimination

/-! ### Asymptotic positive definiteness of weighted block matrices -/

section Positivity

/-- **Asymptotic positive definiteness (square-root cross scaling).**
A real symmetric block matrix `Matrix.fromBlocks A Q Qᵀ P` with positive weights
`σ i ≤ gaussDiagThreshold k cDiag mOff`, diagonal lower bound `A i i ≥ cDiag * σ i`, off-diagonal
bound `|A i j| ≤ mOff * σ i * σ j`, square-root cross bound
`|Q i α| ≤ mCross * Real.sqrt (σ i) * η` (`0 ≤ η ≤ gaussCrossThreshold k m cDiag mCross cP`),
and `cP`-coercive bottom-right block `P` is positive definite (`Matrix.PosDef`). -/
theorem weightedBlockMatrix_posDef_sqrt {k m : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} {Q : Matrix (Fin k) (Fin m) ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ} {σ : Fin k → ℝ}
    {cDiag mOff mCross cP η : ℝ}
    (hA : A.IsHermitian) (hP : P.IsHermitian)
    (hcDiag : 0 < cDiag) (hmOff : 0 ≤ mOff) (hmCross : 0 ≤ mCross) (hcP : 0 < cP)
    (hη_nonneg : 0 ≤ η) (hη_le : η ≤ gaussCrossThreshold k m cDiag mCross cP)
    (hσ_pos : ∀ i, 0 < σ i) (hσ_le : ∀ i, σ i ≤ gaussDiagThreshold k cDiag mOff)
    (hdiag : ∀ i, cDiag * σ i ≤ A i i)
    (hoff : ∀ i j, i ≠ j → |A i j| ≤ mOff * σ i * σ j)
    (hcross : ∀ i α, |Q i α| ≤ mCross * Real.sqrt (σ i) * η)
    (hcoerc : ∀ y : Fin m → ℝ, cP * ∑ α : Fin m, (y α) ^ 2 ≤ quadForm P y) :
    (Matrix.fromBlocks A Q Qᵀ P).PosDef := by
  let e : Fin (0 + k) ≃ Fin k := finCongr (Nat.zero_add k)
  let A₀ : Matrix (Fin (0 + k)) (Fin (0 + k)) ℝ := A.submatrix e e
  let Q₀ : Matrix (Fin (0 + k)) (Fin m) ℝ := Q.submatrix e id
  let σ₀ : Fin (0 + k) → ℝ := σ ∘ e
  have hA₀ : A₀.IsHermitian := hA.submatrix e
  have hgauss := weightedGaussElimination_sqrt (r := k) (k := 0) (m := m)
    (A := A₀) (Q := Q₀) (P := P) (σ := σ₀)
    hA₀ hP hcDiag hmOff hmCross hcP hη_nonneg hη_le
    (fun i ↦ hσ_pos (e i)) (fun i ↦ hσ_le (e i)) (fun i ↦ hdiag (e i))
    (fun i j hij ↦ hoff (e i) (e j) (fun h ↦ hij (e.injective h)))
    (fun i α ↦ hcross (e i) α) hcoerc
  rcases hgauss with ⟨_, _, hpiv, _, _, _, _, hP'⟩
  have hpos₀ : (Matrix.fromBlocks A₀ Q₀ Q₀ᵀ P).PosDef := by
    rw [posDef_fromBlocks_iff_gaussElimState k hA₀ hP]
    refine ⟨fun s ↦ ?_, posDef_fromBlocks_zero_iff.mpr hP'⟩
    exact lt_of_lt_of_le (mul_pos (by positivity)
      (hσ_pos (e (Fin.castLE (Nat.le_add_left k 0) s)))) (hpiv s)
  have hsub : Matrix.fromBlocks A Q Qᵀ P =
      (Matrix.fromBlocks A₀ Q₀ Q₀ᵀ P).submatrix
        (Equiv.sumCongr e.symm (Equiv.refl _)) (Equiv.sumCongr e.symm (Equiv.refl _)) := by
    ext (i | α) (j | β) <;> simp [A₀, Q₀]
  rw [hsub]; exact hpos₀.submatrix (Equiv.sumCongr e.symm (Equiv.refl _)).injective

/-- **Asymptotic positive definiteness (linear cross scaling).**
A real symmetric block matrix `Matrix.fromBlocks A Q Qᵀ P` with positive weights
`σ i ≤ gaussThreshold k m cDiag mOff mCross cP`, diagonal lower bound `A i i ≥ cDiag * σ i`,
off-diagonal bound `|A i j| ≤ mOff * σ i * σ j`, linear cross bound `|Q i α| ≤ mCross * σ i`,
and `cP`-coercive bottom-right block `P` is positive definite (`Matrix.PosDef`). -/
theorem weightedBlockMatrix_posDef {k m : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} {Q : Matrix (Fin k) (Fin m) ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ} {σ : Fin k → ℝ}
    {cDiag mOff mCross cP : ℝ}
    (hA : A.IsHermitian) (hP : P.IsHermitian)
    (hcDiag : 0 < cDiag) (hmOff : 0 ≤ mOff) (hmCross : 0 ≤ mCross) (hcP : 0 < cP)
    (hσ_pos : ∀ i, 0 < σ i)
    (hσ_le : ∀ i, σ i ≤ gaussThreshold k m cDiag mOff mCross cP)
    (hdiag : ∀ i, cDiag * σ i ≤ A i i)
    (hoff : ∀ i j, i ≠ j → |A i j| ≤ mOff * σ i * σ j)
    (hcross : ∀ i α, |Q i α| ≤ mCross * σ i)
    (hcoerc : ∀ y : Fin m → ℝ, cP * ∑ α : Fin m, (y α) ^ 2 ≤ quadForm P y) :
    (Matrix.fromBlocks A Q Qᵀ P).PosDef := by
  set δ := gaussThreshold k m cDiag mOff mCross cP
  have hcross_sqrt : ∀ i α, |Q i α| ≤ mCross * Real.sqrt (σ i) * Real.sqrt δ := fun i α ↦ by
    have hsq : Real.sqrt (σ i) * Real.sqrt (σ i) = σ i := Real.mul_self_sqrt (hσ_pos i).le
    have hle_sqrt : Real.sqrt (σ i) ≤ Real.sqrt δ := Real.sqrt_le_sqrt (hσ_le i)
    calc |Q i α| ≤ mCross * σ i := hcross i α
      _ = mCross * Real.sqrt (σ i) * Real.sqrt (σ i) := by rw [mul_assoc, hsq]
      _ ≤ mCross * Real.sqrt (σ i) * Real.sqrt δ :=
          mul_le_mul_of_nonneg_left hle_sqrt (mul_nonneg hmCross (Real.sqrt_nonneg _))
  exact weightedBlockMatrix_posDef_sqrt hA hP hcDiag hmOff hmCross hcP
    (Real.sqrt_nonneg δ) (sqrt_gaussThreshold_le_cross k m cDiag mOff mCross cP) hσ_pos
    (fun i ↦ (hσ_le i).trans (gaussThreshold_le_diag k m cDiag mOff mCross cP))
    hdiag hoff hcross_sqrt hcoerc

end Positivity

/-! ### Concrete `2 + 1` positive-definite witness and sharpness counterexample -/

section Witnesses

/-- Distinct positive weights `σ = (1/400, 1/500)` below `gaussThreshold 2 1 1 1 1 1 = 1/384`. -/
private def witnessSigma : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 400 : ℝ) else (1 / 500 : ℝ)

/-- Concrete `2 × 2` weighted top-left symmetric block with nonzero off-diagonal coupling. -/
private def witnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = j then witnessSigma i else (1 / 2 : ℝ) * witnessSigma i * witnessSigma j

/-- Concrete `2 × 1` nonzero weighted cross block. -/
private def witnessQ : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ (1 / 2 : ℝ) * witnessSigma i

/-- Concrete `1 × 1` identity bottom-right block. -/
private def witnessP : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Concrete `2 + 1` weighted symmetric block matrix witnessing `weightedBlockMatrix_posDef`. -/
private def witnessBlockMatrix : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks witnessA witnessQ witnessQᵀ witnessP

/-- The concrete `2 + 1` weighted block matrix `witnessBlockMatrix` is positive definite. -/
private theorem witnessBlockMatrix_posDef : witnessBlockMatrix.PosDef := by
  have hA : witnessA.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [witnessA, witnessSigma]
  have hP : witnessP.IsHermitian := by
    ext α β; fin_cases α; fin_cases β; simp [witnessP]
  have hσ_pos : ∀ i : Fin 2, 0 < witnessSigma i := fun i ↦ by
    fin_cases i <;> norm_num [witnessSigma]
  have hσ_le : ∀ i : Fin 2, witnessSigma i ≤ gaussThreshold 2 1 1 1 1 1 := fun i ↦ by
    fin_cases i <;> norm_num [witnessSigma, gaussThreshold, gaussDiagThreshold]
  have hdiag : ∀ i : Fin 2, 1 * witnessSigma i ≤ witnessA i i := fun i ↦ by simp [witnessA]
  have hoff : ∀ i j : Fin 2, i ≠ j → |witnessA i j| ≤ 1 * witnessSigma i * witnessSigma j := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · norm_num [witnessA, witnessSigma]
    · norm_num [witnessA, witnessSigma]
    · exact absurd rfl hij
  have hcross : ∀ i : Fin 2, ∀ α : Fin 1, |witnessQ i α| ≤ 1 * witnessSigma i := fun i α ↦ by
    fin_cases i <;> fin_cases α <;> norm_num [witnessQ, witnessSigma]
  have hcoerc : ∀ y : Fin 1 → ℝ, 1 * ∑ α : Fin 1, (y α) ^ 2 ≤ quadForm witnessP y := fun y ↦ by
    simp [quadForm_eq_sum, witnessP, sq]
  exact weightedBlockMatrix_posDef hA hP zero_lt_one zero_le_one zero_le_one zero_lt_one
    hσ_pos hσ_le hdiag hoff hcross hcoerc

/-- Large positive weights `σ = (2, 2)` exceeding `gaussThreshold 2 1 1 0 1 1 = 1/384`. -/
private def counterexampleSigma : Fin 2 → ℝ := fun _ ↦ 2

/-- Positive-definite diagonal `2 × 2` top-left block for the sharpness counterexample. -/
private def counterexampleA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 0

/-- Cross block saturating `|Q i α| ≤ 1 * σ i` at `σ i = 2`. -/
private def counterexampleQ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2

/-- Identity `1 × 1` bottom-right block for the sharpness counterexample. -/
private def counterexampleP : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Concrete `2 + 1` symmetric block matrix demonstrating sharpness of the smallness threshold. -/
private def counterexampleBlockMatrix : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks counterexampleA counterexampleQ counterexampleQᵀ counterexampleP

/-- The sharpness counterexample satisfies every hypothesis of `weightedBlockMatrix_posDef`
(with `cDiag = 1`, `mOff = 0`, `mCross = 1`, `cP = 1`, and even `counterexampleA.PosDef` and
`counterexampleP.PosDef`) except the weight smallness bound `σ i ≤ gaussThreshold`. -/
private theorem counterexample_satisfies_weighted_bounds :
    counterexampleA.IsHermitian ∧ counterexampleP.IsHermitian ∧
      counterexampleA.PosDef ∧ counterexampleP.PosDef ∧
      (∀ i : Fin 2, 0 < counterexampleSigma i) ∧
      (∀ i : Fin 2, gaussThreshold 2 1 1 0 1 1 < counterexampleSigma i) ∧
      (∀ i : Fin 2, 1 * counterexampleSigma i ≤ counterexampleA i i) ∧
      (∀ i j : Fin 2, i ≠ j →
        |counterexampleA i j| ≤ 0 * counterexampleSigma i * counterexampleSigma j) ∧
      (∀ i : Fin 2, ∀ α : Fin 1, |counterexampleQ i α| ≤ 1 * counterexampleSigma i) ∧
      (∀ y : Fin 1 → ℝ, 1 * ∑ α : Fin 1, (y α) ^ 2 ≤ quadForm counterexampleP y) := by
  have hA : counterexampleA.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [counterexampleA]
  have hP : counterexampleP.IsHermitian := by
    ext α β; fin_cases α; fin_cases β; simp [counterexampleP]
  have hA_pos : counterexampleA.PosDef := by
    refine posDef_of_coercive hA (by norm_num : (0 : ℝ) < 2) fun x ↦ ?_
    simp [quadForm_eq_sum, counterexampleA, Fin.sum_univ_two, sq]; linarith
  have hP_coerc : ∀ y : Fin 1 → ℝ, 1 * ∑ α : Fin 1, (y α) ^ 2 ≤ quadForm counterexampleP y := by
    intro y; simp [quadForm_eq_sum, counterexampleP, sq]
  refine ⟨hA, hP, hA_pos, posDef_of_coercive hP zero_lt_one hP_coerc, ?_, ?_, ?_, ?_, ?_, hP_coerc⟩
  · intro _; norm_num [counterexampleSigma]
  · intro _; norm_num [counterexampleSigma, gaussThreshold, gaussDiagThreshold]
  · intro _; norm_num [counterexampleA, counterexampleSigma]
  · intro i j hij; simp [counterexampleA, hij]
  · intro _ _; norm_num [counterexampleQ, counterexampleSigma]

/-- Once the weights exceed the smallness threshold, the symmetric `2 + 1` block matrix
`counterexampleBlockMatrix` fails to be positive definite, even though both diagonal blocks
`counterexampleA` and `counterexampleP` are positive definite. -/
private theorem counterexampleBlockMatrix_not_posDef : ¬ counterexampleBlockMatrix.PosDef := by
  intro hpos
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 0
  let y : Fin 1 → ℝ := fun _ ↦ 1
  have hne : Sum.elim x y ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun h0 (Sum.inr 0); simp [y] at h1
  have hq := (posDef_iff_quadForm_pos.mp hpos).2 (Sum.elim x y) hne
  have hval : quadForm counterexampleBlockMatrix (Sum.elim x y) = -1 := by
    rw [counterexampleBlockMatrix, quadForm_fromBlocks]
    simp only [quadForm_eq_sum, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num [counterexampleA, counterexampleQ, counterexampleP, x, y]
  linarith

end Witnesses

end PaperLib.WeightedGauss
