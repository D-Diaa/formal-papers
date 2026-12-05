module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.PSeries

/-!
# Discrete Laplacians, Backward Differences, and Weighted Hardy Factorizations

Foundational operator algebra and weighted first-order Hardy factorization theory on
$\mathbb{N}_0 = \{0, 1, 2, \dots\}$:

1. **Sequence operators**: `PaperLib.SequenceSpace.rightShift`, `PaperLib.SequenceSpace.leftShift`,
   `PaperLib.SequenceSpace.backwardDiff`, `PaperLib.SequenceSpace.backwardDiffLM`,
   `PaperLib.SequenceSpace.iteratedBackwardDiff`,
   `PaperLib.SequenceSpace.weightedDirichletLaplacian`,
   `PaperLib.SequenceSpace.weightedDirichletLaplacianLM`,
   `PaperLib.SequenceSpace.dirichletLaplacian`, and `PaperLib.SequenceSpace.dirichletLaplacianLM`,
   with finite-support and `Summable` APIs on `ℕ →₀ ℂ`.
2. **Binomial formulas, leading zeros, and commutation**: explicit binomial expansions for
   `iteratedBackwardDiff`, preservation of leading zeros, the boundary commutator for
   `dirichletLaplacian` and `backwardDiff`, and `(I - S^*)^α (I - S)^α = (-Δ)^α`.
3. **Weighted summation by parts and higher-order energies**: weighted summation by parts on
   `ℕ →₀ ℂ`, formal $\ell^2$ adjointness/symmetry, and general/even/odd energy identities.
4. **Weighted Hardy factorization and criticality**: `PaperLib.SequenceSpace.hardyWeight`,
   `PaperLib.SequenceSpace.hardyRemainder1`, finite-horizon and finitely supported identities,
   monotone and strict Hardy inequalities, the capacity criterion for
   `PaperLib.SequenceSpace.IsCriticalHardyWeight`, and concrete nontrivial witnesses.

## Main declarations

* `PaperLib.SequenceSpace.rightShift`, `PaperLib.SequenceSpace.leftShift`,
  `PaperLib.SequenceSpace.backwardDiff`, `PaperLib.SequenceSpace.backwardDiffLM`,
  `PaperLib.SequenceSpace.iteratedBackwardDiff`,
  `PaperLib.SequenceSpace.weightedDirichletLaplacian`,
  `PaperLib.SequenceSpace.weightedDirichletLaplacianLM`,
  `PaperLib.SequenceSpace.dirichletLaplacian`, `PaperLib.SequenceSpace.dirichletLaplacianLM`.
* `PaperLib.SequenceSpace.iteratedBackwardDiff_eq_sum`,
  `PaperLib.SequenceSpace.iteratedBackwardDiff_eq_sum_of_zero`,
  `PaperLib.SequenceSpace.backwardDiff_eq_zero_of_lt`,
  `PaperLib.SequenceSpace.iteratedBackwardDiff_eq_zero_of_lt`,
  `PaperLib.SequenceSpace.weightedDirichletLaplacian_eq_zero_of_lt`,
  `PaperLib.SequenceSpace.dirichletLaplacian_eq_zero_of_lt`,
  `PaperLib.SequenceSpace.dirichletLaplacian_iterate_eq_zero_of_lt`,
  `PaperLib.SequenceSpace.dirichletLaplacian_eq_backwardDiff_sub_leftShift`,
  `PaperLib.SequenceSpace.dirichletLaplacian_backwardDiff_comm_of_zero`.
* `PaperLib.SequenceSpace.tsum_weightedDirichletLaplacian_mul_conj`,
  `PaperLib.SequenceSpace.re_tsum_weightedDirichletLaplacian_mul_conj`,
  `PaperLib.SequenceSpace.tsum_norm_sq_iteratedBackwardDiff_eq_dirichletLaplacian`,
  `PaperLib.SequenceSpace.tsum_norm_sq_iteratedBackwardDiff_even`,
  `PaperLib.SequenceSpace.tsum_norm_sq_iteratedBackwardDiff_odd`.
* `PaperLib.SequenceSpace.hardyWeight`, `PaperLib.SequenceSpace.hardyRemainder1`,
  `PaperLib.SequenceSpace.IsCriticalHardyWeight`,
  `PaperLib.SequenceSpace.sum_hardyWeight_le_of_monotone`,
  `PaperLib.SequenceSpace.tsum_weighted_diff_sq_eq_hardyWeight_add_remainder`,
  `PaperLib.SequenceSpace.tsum_hardyWeight_le_of_finsupp`,
  `PaperLib.SequenceSpace.tsum_hardyWeight_lt_of_finsupp`,
  `PaperLib.SequenceSpace.isCriticalHardyWeight_of_tendsto_sum_inv`,
  `PaperLib.SequenceSpace.isCriticalHardyWeight_of_le_mul_nat`.
* `PaperLib.SequenceSpace.discreteRellich_witness_single_one`,
  `PaperLib.SequenceSpace.discreteRellich_witness_single_two`.
-/

public section

open Filter Finset
open scoped BigOperators

namespace PaperLib.SequenceSpace

/-! ### Section 1: Shifts, Backward Differences, and Weighted Discrete Dirichlet Laplacians -/

/-- The unilateral right shift operator `S` on `ℕ → ℂ`, sending `0 ↦ 0` and `n + 1 ↦ A n`. -/
def rightShift (A : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => A n

/-- Definitional characterization of `PaperLib.SequenceSpace.rightShift`. -/
theorem rightShift_def (A : ℕ → ℂ) :
    rightShift A = fun n ↦ match n with | 0 => 0 | k + 1 => A k := by ext n; cases n <;> rfl

@[simp] theorem rightShift_zero (A : ℕ → ℂ) : rightShift A 0 = 0 := by rfl

@[simp] theorem rightShift_succ (A : ℕ → ℂ) (n : ℕ) : rightShift A (n + 1) = A n := by rfl

@[simp] theorem rightShift_zero_seq : rightShift (0 : ℕ → ℂ) = 0 := by ext n; cases n <;> rfl

theorem rightShift_add (A B : ℕ → ℂ) : rightShift (A + B) = rightShift A + rightShift B := by
  ext n; cases n <;> simp

theorem rightShift_smul (c : ℂ) (A : ℕ → ℂ) : rightShift (c • A) = c • rightShift A := by
  ext n; cases n <;> simp

/-- The unilateral left shift operator `S^*` on `ℕ → ℂ`, sending `n ↦ A (n + 1)`. -/
def leftShift (A : ℕ → ℂ) (n : ℕ) : ℂ := A (n + 1)

/-- Definitional characterization of `PaperLib.SequenceSpace.leftShift`. -/
theorem leftShift_def (A : ℕ → ℂ) : leftShift A = fun n ↦ A (n + 1) := by rfl

@[simp] theorem leftShift_apply (A : ℕ → ℂ) (n : ℕ) : leftShift A n = A (n + 1) := by rfl

@[simp] theorem leftShift_zero_seq : leftShift (0 : ℕ → ℂ) = 0 := by rfl

@[simp] theorem leftShift_rightShift (A : ℕ → ℂ) : leftShift (rightShift A) = A := by ext n; simp

theorem leftShift_add (A B : ℕ → ℂ) : leftShift (A + B) = leftShift A + leftShift B := by rfl

theorem leftShift_smul (c : ℂ) (A : ℕ → ℂ) : leftShift (c • A) = c • leftShift A := by rfl

/-- The backward difference operator `∇ = I - S` on `ℕ → ℂ`. -/
def backwardDiff (A : ℕ → ℂ) : ℕ → ℂ
  | 0 => A 0
  | n + 1 => A (n + 1) - A n

/-- Definitional characterization of `PaperLib.SequenceSpace.backwardDiff`. -/
theorem backwardDiff_def (A : ℕ → ℂ) :
    backwardDiff A = fun n ↦ match n with | 0 => A 0 | k + 1 => A (k + 1) - A k := by
  ext n; cases n <;> rfl

@[simp] theorem backwardDiff_zero (A : ℕ → ℂ) : backwardDiff A 0 = A 0 := by rfl

@[simp] theorem backwardDiff_succ (A : ℕ → ℂ) (n : ℕ) :
    backwardDiff A (n + 1) = A (n + 1) - A n := by rfl

@[simp] theorem backwardDiff_zero_seq : backwardDiff (0 : ℕ → ℂ) = 0 := by ext n; cases n <;> simp

/-- Representation of `backwardDiff` as `I - rightShift`. -/
theorem backwardDiff_eq_sub_rightShift (A : ℕ → ℂ) : backwardDiff A = A - rightShift A := by
  ext n; cases n <;> simp

theorem backwardDiff_add (A B : ℕ → ℂ) :
    backwardDiff (A + B) = backwardDiff A + backwardDiff B := by ext n; cases n <;> simp; ring

theorem backwardDiff_smul (c : ℂ) (A : ℕ → ℂ) :
    backwardDiff (c • A) = c • backwardDiff A := by ext n; cases n <;> simp; ring

/-- The backward difference operator `backwardDiff` packaged as a `ℂ`-linear map. -/
def backwardDiffLM : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun := backwardDiff
  map_add' := backwardDiff_add
  map_smul' := backwardDiff_smul

@[simp] theorem backwardDiffLM_apply (A : ℕ → ℂ) : backwardDiffLM A = backwardDiff A := by rfl

/-- The `α`-th iterated backward difference `∇^α A = backwardDiff^[α] A`. -/
def iteratedBackwardDiff (α : ℕ) (A : ℕ → ℂ) : ℕ → ℂ := backwardDiff^[α] A

/-- Definitional characterization of `PaperLib.SequenceSpace.iteratedBackwardDiff`. -/
theorem iteratedBackwardDiff_def (α : ℕ) (A : ℕ → ℂ) :
    iteratedBackwardDiff α A = backwardDiff^[α] A := by rfl

@[simp] theorem iteratedBackwardDiff_zero (A : ℕ → ℂ) : iteratedBackwardDiff 0 A = A := by rfl

@[simp] theorem iteratedBackwardDiff_succ (α : ℕ) (A : ℕ → ℂ) :
    iteratedBackwardDiff (α + 1) A = backwardDiff (iteratedBackwardDiff α A) :=
  Function.iterate_succ_apply' backwardDiff α A

theorem iteratedBackwardDiff_succ_apply (α : ℕ) (A : ℕ → ℂ) :
    iteratedBackwardDiff (α + 1) A = iteratedBackwardDiff α (backwardDiff A) :=
  Function.iterate_succ_apply backwardDiff α A

theorem iteratedBackwardDiff_add (α β : ℕ) (A : ℕ → ℂ) :
    iteratedBackwardDiff (α + β) A = iteratedBackwardDiff α (iteratedBackwardDiff β A) :=
  Function.iterate_add_apply backwardDiff α β A

@[simp] theorem iteratedBackwardDiff_zero_seq (α : ℕ) :
    iteratedBackwardDiff α (0 : ℕ → ℂ) = 0 := by
  induction α with
  | zero => rfl
  | succ α ih => rw [iteratedBackwardDiff_succ, ih, backwardDiff_zero_seq]

/-- The weighted discrete Dirichlet Laplacian `-Δ_w` associated with weight `w : ℕ → ℝ`. -/
def weightedDirichletLaplacian (w : ℕ → ℝ) (A : ℕ → ℂ) : ℕ → ℂ
  | 0 => ((w 0 + w 1 : ℝ) : ℂ) * A 0 - (w 1 : ℂ) * A 1
  | n + 1 => ((w (n + 1) + w (n + 2) : ℝ) : ℂ) * A (n + 1) -
      (w (n + 1) : ℂ) * A n - (w (n + 2) : ℂ) * A (n + 2)

/-- Definitional characterization of `PaperLib.SequenceSpace.weightedDirichletLaplacian`. -/
theorem weightedDirichletLaplacian_def (w : ℕ → ℝ) (A : ℕ → ℂ) :
    weightedDirichletLaplacian w A = fun n ↦ match n with
      | 0 => ((w 0 + w 1 : ℝ) : ℂ) * A 0 - (w 1 : ℂ) * A 1
      | k + 1 => ((w (k + 1) + w (k + 2) : ℝ) : ℂ) * A (k + 1) -
          (w (k + 1) : ℂ) * A k - (w (k + 2) : ℂ) * A (k + 2) := by ext n; cases n <;> rfl

@[simp] theorem weightedDirichletLaplacian_zero (w : ℕ → ℝ) (A : ℕ → ℂ) :
    weightedDirichletLaplacian w A 0 = ((w 0 + w 1 : ℝ) : ℂ) * A 0 - (w 1 : ℂ) * A 1 := by rfl

@[simp] theorem weightedDirichletLaplacian_succ (w : ℕ → ℝ) (A : ℕ → ℂ) (n : ℕ) :
    weightedDirichletLaplacian w A (n + 1) =
      ((w (n + 1) + w (n + 2) : ℝ) : ℂ) * A (n + 1) -
        (w (n + 1) : ℂ) * A n - (w (n + 2) : ℂ) * A (n + 2) := by rfl

@[simp] theorem weightedDirichletLaplacian_zero_seq (w : ℕ → ℝ) :
    weightedDirichletLaplacian w (0 : ℕ → ℂ) = 0 := by ext n; cases n <;> simp

/-- Operator factorization `-Δ_w = (I - S^*) M_w (I - S)`. -/
theorem weightedDirichletLaplacian_eq_sub_leftShift (w : ℕ → ℝ) (A : ℕ → ℂ) :
    weightedDirichletLaplacian w A =
      (fun n ↦ (w n : ℂ) * backwardDiff A n) -
        leftShift (fun n ↦ (w n : ℂ) * backwardDiff A n) := by
  ext n; cases n <;> simp [Complex.ofReal_add] <;> ring

theorem weightedDirichletLaplacian_add (w : ℕ → ℝ) (A B : ℕ → ℂ) :
    weightedDirichletLaplacian w (A + B) =
      weightedDirichletLaplacian w A + weightedDirichletLaplacian w B := by
  ext n; cases n <;> simp <;> ring

theorem weightedDirichletLaplacian_smul (w : ℕ → ℝ) (c : ℂ) (A : ℕ → ℂ) :
    weightedDirichletLaplacian w (c • A) = c • weightedDirichletLaplacian w A := by
  ext n; cases n <;> simp <;> ring

/-- The weighted discrete Dirichlet Laplacian `weightedDirichletLaplacian w` as a `ℂ`-linear
map. -/
def weightedDirichletLaplacianLM (w : ℕ → ℝ) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun := weightedDirichletLaplacian w
  map_add' := weightedDirichletLaplacian_add w
  map_smul' := weightedDirichletLaplacian_smul w

@[simp] theorem weightedDirichletLaplacianLM_apply (w : ℕ → ℝ) (A : ℕ → ℂ) :
    weightedDirichletLaplacianLM w A = weightedDirichletLaplacian w A := by rfl

/-- The unweighted discrete Dirichlet Laplacian `-Δ = -Δ₁`. -/
def dirichletLaplacian (A : ℕ → ℂ) : ℕ → ℂ := weightedDirichletLaplacian (fun _ ↦ 1) A

/-- Definitional characterization of `PaperLib.SequenceSpace.dirichletLaplacian`. -/
theorem dirichletLaplacian_def (A : ℕ → ℂ) :
    dirichletLaplacian A = weightedDirichletLaplacian (fun _ ↦ 1) A := by rfl

@[simp] theorem dirichletLaplacian_zero (A : ℕ → ℂ) : dirichletLaplacian A 0 = 2 * A 0 - A 1 := by
  simp [dirichletLaplacian]; norm_num

@[simp] theorem dirichletLaplacian_succ (A : ℕ → ℂ) (n : ℕ) :
    dirichletLaplacian A (n + 1) = 2 * A (n + 1) - A n - A (n + 2) := by
  simp [dirichletLaplacian]; norm_num

@[simp] theorem dirichletLaplacian_zero_seq : dirichletLaplacian (0 : ℕ → ℂ) = 0 := by
  simp [dirichletLaplacian]

theorem dirichletLaplacian_add (A B : ℕ → ℂ) :
    dirichletLaplacian (A + B) = dirichletLaplacian A + dirichletLaplacian B :=
  weightedDirichletLaplacian_add (fun _ ↦ 1) A B

theorem dirichletLaplacian_smul (c : ℂ) (A : ℕ → ℂ) :
    dirichletLaplacian (c • A) = c • dirichletLaplacian A :=
  weightedDirichletLaplacian_smul (fun _ ↦ 1) c A

@[simp] theorem dirichletLaplacian_iterate_zero_seq (r : ℕ) :
    dirichletLaplacian^[r] (0 : ℕ → ℂ) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, dirichletLaplacian_zero_seq]

/-- The unweighted discrete Dirichlet Laplacian `dirichletLaplacian` as a `ℂ`-linear map. -/
def dirichletLaplacianLM : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun := dirichletLaplacian
  map_add' := dirichletLaplacian_add
  map_smul' := dirichletLaplacian_smul

@[simp] theorem dirichletLaplacianLM_apply (A : ℕ → ℂ) :
    dirichletLaplacianLM A = dirichletLaplacian A := by rfl

/-- Factorization `-Δ = (I - S^*)(I - S)` in terms of `backwardDiff` and `leftShift`. -/
theorem dirichletLaplacian_eq_backwardDiff_sub_leftShift (A : ℕ → ℂ) :
    dirichletLaplacian A = backwardDiff A - leftShift (backwardDiff A) := by
  simpa [dirichletLaplacian] using weightedDirichletLaplacian_eq_sub_leftShift (fun _ ↦ 1) A

/-! ### Section 2: Finite Support and Summability on `ℕ →₀ ℂ` -/

private lemma finsupp_eq_zero_of_sup_lt (A : ℕ →₀ ℂ) {n : ℕ} (hn : A.support.sup id < n) :
    A n = 0 := by
  by_contra hne
  have hle : n ≤ A.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
  omega

private lemma eq_zero_of_finite_sup_lt {f : ℕ → ℂ} (hf : (Function.support f).Finite) {n : ℕ}
    (hn : hf.toFinset.sup id < n) : f n = 0 := by
  by_contra hne
  have hle : n ≤ hf.toFinset.sup id := Finset.le_sup (f := id) (hf.mem_toFinset.mpr hne)
  omega

private lemma finite_support_of_gt_zero {f : ℕ → ℂ} {M : ℕ} (hf : ∀ n > M, f n = 0) :
    (Function.support f).Finite :=
  (Finset.range (M + 1)).finite_toSet.subset fun n hn ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hn (hf n (by omega))

private lemma summable_of_finite_support {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {f : ℕ → M} (hf : (Function.support f).Finite) : Summable f :=
  summable_of_ne_finset_zero (s := hf.toFinset) fun n hn ↦ by
    by_contra hne; exact hn (hf.mem_toFinset.mpr hne)

/-- If `A` vanishes for `n > N`, then `rightShift A` vanishes for `n > N + 1`. -/
theorem rightShift_eq_zero_of_gt {A : ℕ → ℂ} {N : ℕ} (hA : ∀ n > N, A n = 0)
    {n : ℕ} (hn : n > N + 1) : rightShift A n = 0 := by
  cases n with | zero => omega | succ m => exact hA m (by omega)

/-- If `A` vanishes for `n > N`, then `leftShift A` vanishes for `n ≥ N`. -/
theorem leftShift_eq_zero_of_ge {A : ℕ → ℂ} {N : ℕ} (hA : ∀ n > N, A n = 0)
    {n : ℕ} (hn : n ≥ N) : leftShift A n = 0 := hA (n + 1) (by omega)

/-- If `A` vanishes for `n > N`, then `backwardDiff A` vanishes for `n > N + 1`. -/
theorem backwardDiff_eq_zero_of_gt {A : ℕ → ℂ} {N : ℕ} (hA : ∀ n > N, A n = 0)
    {n : ℕ} (hn : n > N + 1) : backwardDiff A n = 0 := by
  cases n with | zero => omega | succ m => simp [hA (m + 1) (by omega), hA m (by omega)]

/-- If `A` vanishes for `n > N`, then `iteratedBackwardDiff α A` vanishes for `n > N + α`. -/
theorem iteratedBackwardDiff_eq_zero_of_gt (α : ℕ) {A : ℕ → ℂ} {N : ℕ} (hA : ∀ n > N, A n = 0)
    {n : ℕ} (hn : n > N + α) : iteratedBackwardDiff α A n = 0 := by
  induction α generalizing n with
  | zero => exact hA n hn
  | succ α ih =>
      rw [iteratedBackwardDiff_succ]
      exact backwardDiff_eq_zero_of_gt (N := N + α) (fun _ hk ↦ ih hk) (by omega)

/-- If `A` vanishes for `n > N`, then `weightedDirichletLaplacian w A` vanishes for `n > N + 1`. -/
theorem weightedDirichletLaplacian_eq_zero_of_gt (w : ℕ → ℝ) {A : ℕ → ℂ} {N : ℕ}
    (hA : ∀ n > N, A n = 0) {n : ℕ} (hn : n > N + 1) :
    weightedDirichletLaplacian w A n = 0 := by
  cases n with
  | zero => omega
  | succ m => simp [hA (m + 1) (by omega), hA m (by omega), hA (m + 2) (by omega)]

/-- If `A` vanishes for `n > N`, then `dirichletLaplacian A` vanishes for `n > N + 1`. -/
theorem dirichletLaplacian_eq_zero_of_gt {A : ℕ → ℂ} {N : ℕ} (hA : ∀ n > N, A n = 0)
    {n : ℕ} (hn : n > N + 1) : dirichletLaplacian A n = 0 :=
  weightedDirichletLaplacian_eq_zero_of_gt (fun _ ↦ 1) hA hn

/-- If `A` vanishes for `n > N`, then `dirichletLaplacian^[r] A` vanishes for `n > N + r`. -/
theorem dirichletLaplacian_iterate_eq_zero_of_gt (r : ℕ) {A : ℕ → ℂ} {N : ℕ}
    (hA : ∀ n > N, A n = 0) {n : ℕ} (hn : n > N + r) : dirichletLaplacian^[r] A n = 0 := by
  induction r generalizing n with
  | zero => exact hA n hn
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact dirichletLaplacian_eq_zero_of_gt (N := N + r) (fun _ hk ↦ ih hk) (by omega)

private lemma finite_support_backwardDiff {X : ℕ → ℂ} (hX : (Function.support X).Finite) :
    (Function.support (backwardDiff X)).Finite :=
  finite_support_of_gt_zero (M := hX.toFinset.sup id + 1) fun _ hn ↦
    backwardDiff_eq_zero_of_gt (fun _ hk ↦ eq_zero_of_finite_sup_lt hX hk) hn

private lemma finite_support_dirichletLaplacian {X : ℕ → ℂ} (hX : (Function.support X).Finite) :
    (Function.support (dirichletLaplacian X)).Finite :=
  finite_support_of_gt_zero (M := hX.toFinset.sup id + 1) fun _ hn ↦
    dirichletLaplacian_eq_zero_of_gt (fun _ hk ↦ eq_zero_of_finite_sup_lt hX hk) hn

private lemma finite_support_dirichletLaplacian_iterate (r : ℕ) {X : ℕ → ℂ}
    (hX : (Function.support X).Finite) : (Function.support (dirichletLaplacian^[r] X)).Finite :=
  finite_support_of_gt_zero (M := hX.toFinset.sup id + r) fun _ hn ↦
    dirichletLaplacian_iterate_eq_zero_of_gt r (fun _ hk ↦ eq_zero_of_finite_sup_lt hX hk) hn

private lemma finite_support_finsupp (A : ℕ →₀ ℂ) : (Function.support (A : ℕ → ℂ)).Finite :=
  A.support.finite_toSet.subset fun _ hn ↦ Finsupp.mem_support_iff.mpr hn

theorem finite_support_rightShift_of_finsupp (A : ℕ →₀ ℂ) :
    (Function.support (rightShift A)).Finite :=
  finite_support_of_gt_zero fun _ hn ↦
    rightShift_eq_zero_of_gt (fun _ hk ↦ finsupp_eq_zero_of_sup_lt A hk) hn

theorem finite_support_leftShift_of_finsupp (A : ℕ →₀ ℂ) :
    (Function.support (leftShift A)).Finite :=
  finite_support_of_gt_zero (M := A.support.sup id) fun _ hn ↦
    leftShift_eq_zero_of_ge (fun _ hk ↦ finsupp_eq_zero_of_sup_lt A hk) (by omega)

theorem finite_support_backwardDiff_of_finsupp (A : ℕ →₀ ℂ) :
    (Function.support (backwardDiff A)).Finite :=
  finite_support_backwardDiff (finite_support_finsupp A)

theorem finite_support_iteratedBackwardDiff_of_finsupp (α : ℕ) (A : ℕ →₀ ℂ) :
    (Function.support (iteratedBackwardDiff α A)).Finite :=
  finite_support_of_gt_zero (M := A.support.sup id + α) fun _ hn ↦
    iteratedBackwardDiff_eq_zero_of_gt α (fun _ hk ↦ finsupp_eq_zero_of_sup_lt A hk) hn

theorem finite_support_weightedDirichletLaplacian_of_finsupp (w : ℕ → ℝ) (A : ℕ →₀ ℂ) :
    (Function.support (weightedDirichletLaplacian w A)).Finite :=
  finite_support_of_gt_zero fun _ hn ↦
    weightedDirichletLaplacian_eq_zero_of_gt w (fun _ hk ↦ finsupp_eq_zero_of_sup_lt A hk) hn

theorem finite_support_dirichletLaplacian_of_finsupp (A : ℕ →₀ ℂ) :
    (Function.support (dirichletLaplacian A)).Finite :=
  finite_support_weightedDirichletLaplacian_of_finsupp (fun _ ↦ 1) A

theorem finite_support_dirichletLaplacian_iterate_of_finsupp (r : ℕ) (A : ℕ →₀ ℂ) :
    (Function.support (dirichletLaplacian^[r] A)).Finite :=
  finite_support_dirichletLaplacian_iterate r (finite_support_finsupp A)

theorem summable_weightedDirichletLaplacian_mul_conj (w : ℕ → ℝ) (A B : ℕ →₀ ℂ) :
    Summable fun n : ℕ ↦ weightedDirichletLaplacian w A (n + 1) * star (B (n + 1)) :=
  summable_of_ne_finset_zero (s := Finset.range (B.support.sup id + 1)) fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn; simp [finsupp_eq_zero_of_sup_lt B (by omega : _ < n + 1)]

theorem summable_weighted_norm_sq_sub_of_finsupp (w : ℕ → ℝ) (A : ℕ →₀ ℂ) :
    Summable fun n : ℕ ↦ w (n + 1) * ‖A (n + 1) - A n‖ ^ 2 :=
  summable_of_ne_finset_zero (s := Finset.range (A.support.sup id + 1)) fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    simp [finsupp_eq_zero_of_sup_lt A (by omega : _ < n + 1),
      finsupp_eq_zero_of_sup_lt A (by omega : _ < n)]

theorem summable_norm_sq_iteratedBackwardDiff_of_finsupp (α : ℕ) (A : ℕ →₀ ℂ) :
    Summable fun n : ℕ ↦ ‖iteratedBackwardDiff α A (n + α)‖ ^ 2 :=
  summable_of_ne_finset_zero (s := Finset.range (A.support.sup id + 1)) fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    simp [iteratedBackwardDiff_eq_zero_of_gt α (fun _ hk ↦ finsupp_eq_zero_of_sup_lt A hk)
      (by omega : n + α > A.support.sup id + α)]

theorem summable_dirichletLaplacian_iterate_mul_conj (r : ℕ) (A B : ℕ →₀ ℂ) :
    Summable fun n : ℕ ↦ dirichletLaplacian^[r] A (n + r) * star (B (n + r)) :=
  summable_of_ne_finset_zero (s := Finset.range (B.support.sup id + 1)) fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn; simp [finsupp_eq_zero_of_sup_lt B (by omega : _ < n + r)]

/-! ### Section 3: Binomial Formulas, Leading-Zero Propagation, and Commutation -/

private lemma Icc_zero_eq_range_succ (m : ℕ) : Finset.Icc 0 m = Finset.range (m + 1) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega

/-- Explicit binomial formula for `iteratedBackwardDiff α A n`. -/
theorem iteratedBackwardDiff_eq_sum (α : ℕ) (A : ℕ → ℂ) (n : ℕ) :
    iteratedBackwardDiff α A n =
      ∑ k ∈ Finset.Icc 0 (min α n), (-1 : ℂ) ^ k * (Nat.choose α k : ℂ) * A (n - k) := by
  induction α generalizing n with
  | zero => simp
  | succ α ih =>
      cases n with
      | zero =>
          simp only [iteratedBackwardDiff_succ, backwardDiff_zero, ih 0, Nat.min_zero,
            Finset.Icc_self, Finset.sum_singleton, pow_zero, Nat.choose_zero_right,
            Nat.cast_one, one_mul, Nat.sub_zero]
      | succ m =>
          let M : ℕ := min (α + 1) (m + 1)
          have h1 :
              ∑ k ∈ Finset.Icc 0 (min α (m + 1)),
                (-1 : ℂ) ^ k * (Nat.choose α k : ℂ) * A (m + 1 - k) =
              ∑ k ∈ Finset.range (M + 1),
                (-1 : ℂ) ^ k * (Nat.choose α k : ℂ) * A (m + 1 - k) := by
            rw [Icc_zero_eq_range_succ]
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hkn ↦ ?_
            rw [Finset.mem_range] at hk hkn; simp [Nat.choose_eq_zero_of_lt (by omega : α < k)]
          have h2 :
              ∑ j ∈ Finset.Icc 0 (min α m),
                (-1 : ℂ) ^ j * (Nat.choose α j : ℂ) * A (m - j) =
              ∑ k ∈ Finset.range (M + 1),
                if k = 0 then 0 else -((-1 : ℂ) ^ k * (Nat.choose α (k - 1) : ℂ) *
                  A (m + 1 - k)) := by
            rw [Icc_zero_eq_range_succ, show min α m + 1 = M by omega, Finset.sum_range_succ']
            simp only [↓reduceIte, add_zero]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
            rw [show m + 1 - (j + 1) = m - j by omega]; ring
          rw [iteratedBackwardDiff_succ, backwardDiff_succ, ih (m + 1), ih m, h1, h2,
            ← Finset.sum_sub_distrib, Icc_zero_eq_range_succ]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          cases k with
          | zero => simp
          | succ r =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sub_neg_eq_add,
                Nat.choose_succ_succ, Nat.cast_add]; ring

/-- Binomial expansion of `iteratedBackwardDiff α A n` when `A 0 = 0` and `1 ≤ n`. -/
theorem iteratedBackwardDiff_eq_sum_of_zero (α : ℕ) {A : ℕ → ℂ} (hA0 : A 0 = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    iteratedBackwardDiff α A n =
      ∑ k ∈ Finset.Icc 1 (min n (α + 1)),
        (-1 : ℂ) ^ (k + 1) * (Nat.choose α (k - 1) : ℂ) * A (n - k + 1) := by
  rw [iteratedBackwardDiff_eq_sum, Icc_zero_eq_range_succ]
  have hdrop :
      ∑ k ∈ Finset.range (min α n + 1), (-1 : ℂ) ^ k * (Nat.choose α k : ℂ) * A (n - k) =
      ∑ k ∈ Finset.range (min (n - 1) α + 1),
        (-1 : ℂ) ^ k * (Nat.choose α k : ℂ) * A (n - k) := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hkn ↦ ?_).symm
    rw [Finset.mem_range] at hk hkn; rw [show k = n by omega, Nat.sub_self, hA0, mul_zero]
  rw [hdrop]
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega,
      by rw [Finset.mem_Icc] at hj; omega⟩)
    (fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  rw [Nat.add_sub_cancel, show n - (k + 1) + 1 = n - k by omega,
    show (-1 : ℂ) ^ (k + 1 + 1) = (-1 : ℂ) ^ k by rw [add_assoc, pow_add]; simp]

/-- If `A` vanishes at all indices `< m`, so does `backwardDiff A`. -/
theorem backwardDiff_eq_zero_of_lt {A : ℕ → ℂ} {m : ℕ} (hA : ∀ k < m, A k = 0)
    {k : ℕ} (hk : k < m) : backwardDiff A k = 0 := by
  cases k with | zero => simp [hA 0 hk] | succ k => simp [hA (k + 1) hk, hA k (by omega)]

/-- If `A` vanishes at all indices `< m`, so does `iteratedBackwardDiff α A`. -/
theorem iteratedBackwardDiff_eq_zero_of_lt (α : ℕ) {A : ℕ → ℂ} {m : ℕ}
    (hA : ∀ k < m, A k = 0) {k : ℕ} (hk : k < m) : iteratedBackwardDiff α A k = 0 := by
  induction α generalizing k with
  | zero => exact hA k hk
  | succ α ih =>
      rw [iteratedBackwardDiff_succ]; exact backwardDiff_eq_zero_of_lt (fun _ hj ↦ ih hj) hk

/-- If `A` vanishes at all indices `< m`, then `weightedDirichletLaplacian w A` vanishes at
`k + 1 < m`. -/
theorem weightedDirichletLaplacian_eq_zero_of_lt (w : ℕ → ℝ) {A : ℕ → ℂ} {m : ℕ}
    (hA : ∀ k < m, A k = 0) {k : ℕ} (hk : k + 1 < m) :
    weightedDirichletLaplacian w A k = 0 := by
  cases k with
  | zero => simp [hA 0 (by omega), hA 1 (by omega)]
  | succ k => simp [hA (k + 1) (by omega), hA k (by omega), hA (k + 2) (by omega)]

/-- If `A` vanishes at all indices `< m`, then `dirichletLaplacian A` vanishes at `k + 1 < m`. -/
theorem dirichletLaplacian_eq_zero_of_lt {A : ℕ → ℂ} {m : ℕ} (hA : ∀ k < m, A k = 0)
    {k : ℕ} (hk : k + 1 < m) : dirichletLaplacian A k = 0 :=
  weightedDirichletLaplacian_eq_zero_of_lt (fun _ ↦ 1) hA hk

/-- If `A` vanishes below `m`, then `dirichletLaplacian^[r] A` vanishes at `k + r < m`. -/
theorem dirichletLaplacian_iterate_eq_zero_of_lt {A : ℕ → ℂ} {m r : ℕ} (hA : ∀ k < m, A k = 0)
    {k : ℕ} (hk : k + r < m) : dirichletLaplacian^[r] A k = 0 := by
  induction r generalizing k with
  | zero => exact hA k (by omega)
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact dirichletLaplacian_eq_zero_of_lt (m := k + 2) (fun _ hj ↦ ih (by omega)) (by omega)

/-- Exact boundary commutator `(-Δ)(∇ A) - ∇((-Δ) A) = A 0 • e⁽⁰⁾`. -/
theorem dirichletLaplacian_backwardDiff_sub (A : ℕ → ℂ) :
    dirichletLaplacian (backwardDiff A) - backwardDiff (dirichletLaplacian A) =
      Pi.single 0 (A 0) := by ext n; rcases n with _ | _ | n <;> simp <;> ring

/-- Under `A 0 = 0`, `dirichletLaplacian` and `backwardDiff` commute on `A`. -/
theorem dirichletLaplacian_backwardDiff_comm_of_zero {A : ℕ → ℂ} (hA0 : A 0 = 0) :
    dirichletLaplacian (backwardDiff A) = backwardDiff (dirichletLaplacian A) := by
  have h := dirichletLaplacian_backwardDiff_sub A
  rw [hA0, Pi.single_zero, sub_eq_zero] at h; exact h

/-- If `A` vanishes at all indices `< r`, then `dirichletLaplacian^[r]` commutes with
`backwardDiff` on `A`. -/
theorem dirichletLaplacian_iterate_backwardDiff_comm_of_lt (r : ℕ) {A : ℕ → ℂ}
    (hA : ∀ k < r, A k = 0) :
    dirichletLaplacian^[r] (backwardDiff A) = backwardDiff (dirichletLaplacian^[r] A) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      have hcomm := ih fun k hk ↦ hA k (by omega)
      have hzero : dirichletLaplacian^[r] A 0 = 0 :=
        dirichletLaplacian_iterate_eq_zero_of_lt hA (by omega : 0 + r < r + 1)
      rw [Function.iterate_succ_apply', hcomm, dirichletLaplacian_backwardDiff_comm_of_zero hzero,
        ← Function.iterate_succ_apply' dirichletLaplacian r A]

/-- Higher-order factorization `(I - S^*)^α (I - S)^α A = (-Δ)^α A` whenever `A k = 0` for
`k < α`. -/
theorem iterate_sub_leftShift_iteratedBackwardDiff_eq (α : ℕ) {A : ℕ → ℂ}
    (hA : ∀ k < α, A k = 0) :
    (fun B : ℕ → ℂ ↦ B - leftShift B)^[α] (iteratedBackwardDiff α A) =
      dirichletLaplacian^[α] A := by
  induction α generalizing A with
  | zero => rfl
  | succ α ih =>
      rw [Function.iterate_succ_apply', iteratedBackwardDiff_succ_apply,
        ih (fun k hk ↦ backwardDiff_eq_zero_of_lt hA (by omega : k < α + 1)),
        dirichletLaplacian_iterate_backwardDiff_comm_of_lt α (fun k hk ↦ hA k (by omega)),
        ← dirichletLaplacian_eq_backwardDiff_sub_leftShift,
        ← Function.iterate_succ_apply' dirichletLaplacian α A]

/-! ### Section 4: Weighted Summation by Parts and Higher-Order Energy Identities -/

private lemma sum_range_weightedDirichletLaplacian_mul_conj (w : ℕ → ℝ) {A B : ℕ → ℂ}
    (hB0 : B 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.range N, weightedDirichletLaplacian w A (n + 1) * star (B (n + 1)) =
      ∑ n ∈ Finset.range N,
          (w (n + 1) : ℂ) * (A (n + 1) - A n) * star (B (n + 1) - B n) -
        (w (N + 1) : ℂ) * (A (N + 1) - A N) * star (B N) := by
  induction N with
  | zero => simp [hB0]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp only [weightedDirichletLaplacian_succ, star_sub, Complex.ofReal_add]; ring

/-- Weighted first-order summation by parts on `ℕ →₀ ℂ` with `A 0 = 0` (complex form). -/
theorem tsum_weightedDirichletLaplacian_mul_conj (w : ℕ → ℝ) {A : ℕ →₀ ℂ} (hA0 : A 0 = 0) :
    ∑' n : ℕ, weightedDirichletLaplacian w A (n + 1) * star (A (n + 1)) =
      ∑' n : ℕ, (w (n + 1) : ℂ) * ((‖A (n + 1) - A n‖ ^ 2 : ℝ) : ℂ) := by
  let N : ℕ := A.support.sup id + 1
  have hvan : ∀ n ≥ N, A n = 0 := fun _ hn ↦ finsupp_eq_zero_of_sup_lt A (by omega)
  have hlhs :
      ∑' n : ℕ, weightedDirichletLaplacian w A (n + 1) * star (A (n + 1)) =
      ∑ n ∈ Finset.range N, weightedDirichletLaplacian w A (n + 1) * star (A (n + 1)) :=
    tsum_eq_sum fun n hn ↦ by rw [Finset.mem_range, not_lt] at hn; simp [hvan (n + 1) (by omega)]
  have hrhs :
      ∑' n : ℕ, (w (n + 1) : ℂ) * ((‖A (n + 1) - A n‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.range N, (w (n + 1) : ℂ) * ((‖A (n + 1) - A n‖ ^ 2 : ℝ) : ℂ) :=
    tsum_eq_sum fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn; simp [hvan (n + 1) (by omega), hvan n hn]
  rw [hlhs, hrhs, sum_range_weightedDirichletLaplacian_mul_conj w hA0 N, hvan N le_rfl]
  simp only [star_zero, mul_zero, sub_zero]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Weighted first-order summation by parts on `ℕ →₀ ℂ` with `A 0 = 0` (real part form). -/
theorem re_tsum_weightedDirichletLaplacian_mul_conj (w : ℕ → ℝ) {A : ℕ →₀ ℂ} (hA0 : A 0 = 0) :
    (∑' n : ℕ, weightedDirichletLaplacian w A (n + 1) * star (A (n + 1))).re =
      ∑' n : ℕ, w (n + 1) * ‖A (n + 1) - A n‖ ^ 2 := by
  rw [tsum_weightedDirichletLaplacian_mul_conj w hA0]
  let N : ℕ := A.support.sup id + 1
  have hvan : ∀ n ≥ N, A n = 0 := fun _ hn ↦ finsupp_eq_zero_of_sup_lt A (by omega)
  rw [tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn; simp [hvan (n + 1) (by omega), hvan n hn],
      tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn; simp [hvan (n + 1) (by omega), hvan n hn],
      Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- Formal `ℓ^2` adjointness of `rightShift` and `leftShift`. -/
theorem tsum_rightShift_mul_conj_eq (X Y : ℕ → ℂ) :
    ∑' n : ℕ, rightShift X n * star (Y n) = ∑' n : ℕ, X n * star (leftShift Y n) := by
  rw [← (add_left_injective 1).tsum_eq (f := fun n ↦ rightShift X n * star (Y n)) fun n hn ↦ by
    cases n with | zero => exact (hn (by simp)).elim | succ k => exact ⟨k, rfl⟩]
  rfl

private lemma tsum_mul_conj_sub_leftShift_eq {X Y : ℕ → ℂ}
    (hX : (Function.support X).Finite) (hY : (Function.support Y).Finite) :
    ∑' n : ℕ, X n * star (Y n - leftShift Y n) =
      ∑' n : ℕ, X n * star (Y n) - ∑' n : ℕ, X n * star (leftShift Y n) := by
  have hs1 : Summable fun n ↦ X n * star (Y n) :=
    summable_of_finite_support <| hY.subset fun _ hn ↦ by
      by_contra h0; exact hn (by simp [Function.notMem_support.mp h0])
  have hs2 : Summable fun n ↦ X n * star (leftShift Y n) :=
    summable_of_finite_support <| hX.subset fun _ hn ↦ by
      by_contra h0; exact hn (by simp [Function.notMem_support.mp h0])
  simp_rw [star_sub, mul_sub]; exact hs1.tsum_sub hs2

/-- Formal `ℓ^2` adjointness of `backwardDiff = I - S` and `I - S^*` on finitely supported
sequences. -/
theorem tsum_backwardDiff_mul_conj_eq {X Y : ℕ → ℂ}
    (hX : (Function.support X).Finite) (hY : (Function.support Y).Finite) :
    ∑' n : ℕ, backwardDiff X n * star (Y n) = ∑' n : ℕ, X n * star (Y n - leftShift Y n) := by
  have hs1 : Summable fun n ↦ X n * star (Y n) :=
    summable_of_finite_support <| hY.subset fun _ hn ↦ by
      by_contra h0; exact hn (by simp [Function.notMem_support.mp h0])
  have hs2 : Summable fun n ↦ rightShift X n * star (Y n) :=
    summable_of_finite_support <| hY.subset fun _ hn ↦ by
      by_contra h0; exact hn (by simp [Function.notMem_support.mp h0])
  have hdiff : (fun n ↦ backwardDiff X n * star (Y n)) =
      fun n ↦ X n * star (Y n) - rightShift X n * star (Y n) := by
    ext n; rw [backwardDiff_eq_sub_rightShift, Pi.sub_apply, sub_mul]
  rw [hdiff, hs1.tsum_sub hs2, tsum_rightShift_mul_conj_eq, tsum_mul_conj_sub_leftShift_eq hX hY]

private lemma tsum_sub_leftShift_mul_conj_eq {X Y : ℕ → ℂ}
    (hX : (Function.support X).Finite) (hY : (Function.support Y).Finite) :
    ∑' n : ℕ, (X n - leftShift X n) * star (Y n) = ∑' n : ℕ, X n * star (backwardDiff Y n) := by
  have h1 := tsum_backwardDiff_mul_conj_eq hY hX
  have hc1 : (∑' n : ℕ, backwardDiff Y n * star (X n)) =
      star (∑' n : ℕ, X n * star (backwardDiff Y n)) := by
    rw [tsum_star]; refine tsum_congr fun n ↦ by rw [star_mul, star_star, mul_comm]
  have hc2 : (∑' n : ℕ, Y n * star (X n - leftShift X n)) =
      star (∑' n : ℕ, (X n - leftShift X n) * star (Y n)) := by
    rw [tsum_star]; refine tsum_congr fun n ↦ by rw [star_mul, star_star, mul_comm]
  rw [hc1, hc2] at h1; exact (star_injective h1).symm

/-- Formal `ℓ^2` symmetry of `weightedDirichletLaplacian w` on finitely supported sequences. -/
theorem tsum_weightedDirichletLaplacian_mul_conj_symm (w : ℕ → ℝ) {X Y : ℕ → ℂ}
    (hX : (Function.support X).Finite) (hY : (Function.support Y).Finite) :
    ∑' n : ℕ, weightedDirichletLaplacian w X n * star (Y n) =
      ∑' n : ℕ, X n * star (weightedDirichletLaplacian w Y n) := by
  have hmX : (Function.support fun n ↦ (w n : ℂ) * backwardDiff X n).Finite :=
    (finite_support_backwardDiff hX).subset fun _ hn ↦ by
      by_contra h0; exact hn (by simp [Function.notMem_support.mp h0])
  have hmY : (Function.support fun n ↦ (w n : ℂ) * backwardDiff Y n).Finite :=
    (finite_support_backwardDiff hY).subset fun _ hn ↦ by
      by_contra h0; exact hn (by simp [Function.notMem_support.mp h0])
  simp_rw [weightedDirichletLaplacian_eq_sub_leftShift, Pi.sub_apply]
  change ∑' n : ℕ, ((w n : ℂ) * backwardDiff X n -
      leftShift (fun k ↦ (w k : ℂ) * backwardDiff X k) n) * star (Y n) =
    ∑' n : ℕ, X n * star ((w n : ℂ) * backwardDiff Y n -
      leftShift (fun k ↦ (w k : ℂ) * backwardDiff Y k) n)
  rw [tsum_sub_leftShift_mul_conj_eq hmX hY]
  have hmid :
      ∑' n : ℕ, ((w n : ℂ) * backwardDiff X n) * star (backwardDiff Y n) =
        ∑' n : ℕ, backwardDiff X n * star ((w n : ℂ) * backwardDiff Y n) := by
    refine tsum_congr fun n ↦ ?_; rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
  rw [hmid, tsum_backwardDiff_mul_conj_eq hX hmY]

/-- Formal `ℓ^2` symmetry of `dirichletLaplacian` on finitely supported sequences. -/
theorem tsum_dirichletLaplacian_mul_conj_symm {X Y : ℕ → ℂ}
    (hX : (Function.support X).Finite) (hY : (Function.support Y).Finite) :
    ∑' n : ℕ, dirichletLaplacian X n * star (Y n) =
      ∑' n : ℕ, X n * star (dirichletLaplacian Y n) :=
  tsum_weightedDirichletLaplacian_mul_conj_symm (fun _ ↦ 1) hX hY

/-- Formal `ℓ^2` symmetry of `dirichletLaplacian^[r]` on finitely supported sequences. -/
theorem tsum_dirichletLaplacian_iterate_mul_conj_symm (r : ℕ) {X Y : ℕ → ℂ}
    (hX : (Function.support X).Finite) (hY : (Function.support Y).Finite) :
    ∑' n : ℕ, dirichletLaplacian^[r] X n * star (Y n) =
      ∑' n : ℕ, X n * star (dirichletLaplacian^[r] Y n) := by
  induction r generalizing X with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply, ih (finite_support_dirichletLaplacian hX),
        tsum_dirichletLaplacian_mul_conj_symm hX (finite_support_dirichletLaplacian_iterate r hY)]
      simp_rw [← Function.iterate_succ_apply' dirichletLaplacian r Y]

private lemma tsum_shift_eq_of_lt_zero {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (m : ℕ) (f : ℕ → M) (hf : ∀ k < m, f k = 0) :
    ∑' n : ℕ, f (n + m) = ∑' n : ℕ, f n := by
  refine (add_left_injective m).tsum_eq fun k hk ↦ ?_
  by_cases hlt : k < m
  · exact absurd (hf k hlt) hk
  · exact ⟨k - m, Nat.sub_add_cancel (Nat.le_of_not_lt hlt)⟩

private lemma ofReal_tsum_norm_sq_eq_tsum_mul_conj {X : ℕ → ℂ}
    (hX : (Function.support X).Finite) :
    ((∑' n : ℕ, ‖X n‖ ^ 2 : ℝ) : ℂ) = ∑' n : ℕ, X n * star (X n) := by
  rw [tsum_eq_sum (s := hX.toFinset) fun n hn ↦ by
        by_contra hne; exact hn (hX.mem_toFinset.mpr (by simpa using hne)),
      tsum_eq_sum (s := hX.toFinset) fun n hn ↦ by
        by_contra hne; exact hn (hX.mem_toFinset.mpr (left_ne_zero_of_mul hne)),
      Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma tsum_iterate_sub_leftShift_mul_conj (k : ℕ) {X Y : ℕ → ℂ}
    (hX : (Function.support X).Finite) (hY : (Function.support Y).Finite) :
    ∑' n : ℕ, (fun B : ℕ → ℂ ↦ B - leftShift B)^[k] X n * star (Y n) =
      ∑' n : ℕ, X n * star (iteratedBackwardDiff k Y n) := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
      have hTX : (Function.support (X - leftShift X)).Finite :=
        finite_support_of_gt_zero (M := hX.toFinset.sup id) fun n hn ↦ by
          have h1 := eq_zero_of_finite_sup_lt hX hn
          have h2 := eq_zero_of_finite_sup_lt hX (by omega : hX.toFinset.sup id < n + 1)
          simp [h1, h2]
      rw [Function.iterate_succ_apply, ih hTX]
      simp_rw [Pi.sub_apply]
      rw [tsum_sub_leftShift_mul_conj_eq hX
        (finite_support_of_gt_zero (M := hY.toFinset.sup id + k) fun _ hn ↦
          iteratedBackwardDiff_eq_zero_of_gt k (fun _ hk ↦ eq_zero_of_finite_sup_lt hY hk) hn)]
      simp_rw [← iteratedBackwardDiff_succ]

/-- Higher-order discrete energy identity (complex form): for `A : ℕ →₀ ℂ` vanishing below `α`,
`∑' n, (-Δ)^α A (n + α) * star (A (n + α)) = ∑' n, ‖∇^α A (n + α)‖ ^ 2`. -/
theorem tsum_dirichletLaplacian_iterate_mul_conj_eq (α : ℕ) {A : ℕ →₀ ℂ}
    (hA : ∀ k < α, A k = 0) :
    ∑' n : ℕ, dirichletLaplacian^[α] A (n + α) * star (A (n + α)) =
      ((∑' n : ℕ, ‖iteratedBackwardDiff α A (n + α)‖ ^ 2 : ℝ) : ℂ) := by
  rw [tsum_shift_eq_of_lt_zero α (fun n ↦ dirichletLaplacian^[α] A n * star (A n))
        (fun k hk ↦ by simp [hA k hk]),
      tsum_shift_eq_of_lt_zero α (fun n ↦ ‖iteratedBackwardDiff α A n‖ ^ 2)
        (fun k hk ↦ by simp [iteratedBackwardDiff_eq_zero_of_lt α hA hk]),
      ofReal_tsum_norm_sq_eq_tsum_mul_conj (finite_support_iteratedBackwardDiff_of_finsupp α A),
      ← iterate_sub_leftShift_iteratedBackwardDiff_eq α hA]
  exact tsum_iterate_sub_leftShift_mul_conj α
    (finite_support_iteratedBackwardDiff_of_finsupp α A) (finite_support_finsupp A)

/-- Higher-order discrete energy identity: for `1 ≤ α` and `A : ℕ →₀ ℂ` vanishing below `α`,
`∑' n, ‖∇^α A (n + α)‖ ^ 2 = (∑' n, (-Δ)^α A (n + α) * star (A (n + α))).re`. -/
theorem tsum_norm_sq_iteratedBackwardDiff_eq_dirichletLaplacian {α : ℕ} (hα : 1 ≤ α)
    {A : ℕ →₀ ℂ} (hA : ∀ k < α, A k = 0) :
    ∑' n : ℕ, ‖iteratedBackwardDiff α A (n + α)‖ ^ 2 =
      (∑' n : ℕ, dirichletLaplacian^[α] A (n + α) * star (A (n + α))).re := by
  obtain ⟨k, rfl⟩ : ∃ k, α = k + 1 := ⟨α - 1, by omega⟩
  rw [tsum_dirichletLaplacian_iterate_mul_conj_eq (k + 1) hA, Complex.ofReal_re]

/-- Even-order form: for `1 ≤ m` and `A : ℕ →₀ ℂ` vanishing below `2 * m`,
`∑' n, ‖∇^(2 * m) A (n + 2 * m)‖ ^ 2 = ∑' n, ‖(-Δ)^m A (n + m)‖ ^ 2`. -/
theorem tsum_norm_sq_iteratedBackwardDiff_even {m : ℕ} (hm : 1 ≤ m) {A : ℕ →₀ ℂ}
    (hA : ∀ k < 2 * m, A k = 0) :
    ∑' n : ℕ, ‖iteratedBackwardDiff (2 * m) A (n + 2 * m)‖ ^ 2 =
      ∑' n : ℕ, ‖dirichletLaplacian^[m] A (n + m)‖ ^ 2 := by
  have hmul :
      ∑' n : ℕ, dirichletLaplacian^[2 * m] A (n + 2 * m) * star (A (n + 2 * m)) =
        ((∑' n : ℕ, ‖dirichletLaplacian^[m] A (n + m)‖ ^ 2 : ℝ) : ℂ) := by
    rw [tsum_shift_eq_of_lt_zero (2 * m) (fun n ↦ dirichletLaplacian^[2 * m] A n * star (A n))
          (fun k hk ↦ by simp [hA k hk]),
        tsum_shift_eq_of_lt_zero m (fun n ↦ ‖dirichletLaplacian^[m] A n‖ ^ 2) (fun k hk ↦ by
          simp [dirichletLaplacian_iterate_eq_zero_of_lt hA (by omega : k + m < 2 * m)]),
        ofReal_tsum_norm_sq_eq_tsum_mul_conj
          (finite_support_dirichletLaplacian_iterate_of_finsupp m A),
        two_mul, Function.iterate_add_apply]
    exact tsum_dirichletLaplacian_iterate_mul_conj_symm m
      (finite_support_dirichletLaplacian_iterate_of_finsupp m A) (finite_support_finsupp A)
  rw [tsum_norm_sq_iteratedBackwardDiff_eq_dirichletLaplacian (by omega : 1 ≤ 2 * m) hA,
    hmul, Complex.ofReal_re]

/-- Even-order pairing form: `∑' n, ‖(-Δ)^m A (n + m)‖ ^ 2` equals the real pairing
`(∑' n, (-Δ)^(2 * m) A (n + 2 * m) * star (A (n + 2 * m))).re`. -/
theorem tsum_norm_sq_dirichletLaplacian_iterate_eq {m : ℕ} (hm : 1 ≤ m) {A : ℕ →₀ ℂ}
    (hA : ∀ k < 2 * m, A k = 0) :
    ∑' n : ℕ, ‖dirichletLaplacian^[m] A (n + m)‖ ^ 2 =
      (∑' n : ℕ, dirichletLaplacian^[2 * m] A (n + 2 * m) * star (A (n + 2 * m))).re := by
  rw [← tsum_norm_sq_iteratedBackwardDiff_even hm hA,
    tsum_norm_sq_iteratedBackwardDiff_eq_dirichletLaplacian (by omega : 1 ≤ 2 * m) hA]

/-- Odd-order form: for `A : ℕ →₀ ℂ` vanishing below `2 * m + 1`,
`∑' n, ‖∇^(2 * m + 1) A (n + (2 * m + 1))‖ ^ 2 = ∑' n, ‖∇ ((-Δ)^m A) (n + (m + 1))‖ ^ 2`. -/
theorem tsum_norm_sq_iteratedBackwardDiff_odd (m : ℕ) {A : ℕ →₀ ℂ}
    (hA : ∀ k < 2 * m + 1, A k = 0) :
    ∑' n : ℕ, ‖iteratedBackwardDiff (2 * m + 1) A (n + (2 * m + 1))‖ ^ 2 =
      ∑' n : ℕ, ‖backwardDiff (dirichletLaplacian^[m] A) (n + (m + 1))‖ ^ 2 := by
  have hsupp_dmA := finite_support_dirichletLaplacian_iterate_of_finsupp m A
  have hsupp_bdmA := finite_support_backwardDiff hsupp_dmA
  have hmul :
      ∑' n : ℕ, dirichletLaplacian^[2 * m + 1] A (n + (2 * m + 1)) *
          star (A (n + (2 * m + 1))) =
        ((∑' n : ℕ, ‖backwardDiff (dirichletLaplacian^[m] A) (n + (m + 1))‖ ^ 2 : ℝ) : ℂ) := by
    rw [tsum_shift_eq_of_lt_zero (2 * m + 1)
          (fun n ↦ dirichletLaplacian^[2 * m + 1] A n * star (A n))
          (fun k hk ↦ by simp [hA k hk]),
        tsum_shift_eq_of_lt_zero (m + 1)
          (fun n ↦ ‖backwardDiff (dirichletLaplacian^[m] A) n‖ ^ 2) (fun k hk ↦ by
            simp [backwardDiff_eq_zero_of_lt (m := m + 1) (fun j hj ↦
              dirichletLaplacian_iterate_eq_zero_of_lt hA (by omega : j + m < 2 * m + 1)) hk]),
        ofReal_tsum_norm_sq_eq_tsum_mul_conj hsupp_bdmA]
    have hsplit : dirichletLaplacian^[2 * m + 1] A =
        dirichletLaplacian^[m] (dirichletLaplacian (dirichletLaplacian^[m] A)) := by
      rw [show 2 * m + 1 = m + 1 + m by omega, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_one]
    rw [hsplit, tsum_dirichletLaplacian_iterate_mul_conj_symm m
      (finite_support_dirichletLaplacian hsupp_dmA) (finite_support_finsupp A)]
    simp_rw [dirichletLaplacian_eq_backwardDiff_sub_leftShift, Pi.sub_apply]
    exact tsum_sub_leftShift_mul_conj_eq hsupp_bdmA hsupp_dmA
  rw [tsum_norm_sq_iteratedBackwardDiff_eq_dirichletLaplacian (by omega : 1 ≤ 2 * m + 1) hA,
    hmul, Complex.ofReal_re]

/-- Odd-order pairing form: `∑' n, ‖∇ ((-Δ)^m A) (n + (m + 1))‖ ^ 2` equals the real pairing
`(∑' n, (-Δ)^(2 * m + 1) A (n + (2 * m + 1)) * star (A (n + (2 * m + 1)))).re`. -/
theorem tsum_norm_sq_backwardDiff_dirichletLaplacian_iterate_eq (m : ℕ) {A : ℕ →₀ ℂ}
    (hA : ∀ k < 2 * m + 1, A k = 0) :
    ∑' n : ℕ, ‖backwardDiff (dirichletLaplacian^[m] A) (n + (m + 1))‖ ^ 2 =
      (∑' n : ℕ, dirichletLaplacian^[2 * m + 1] A (n + (2 * m + 1)) *
        star (A (n + (2 * m + 1)))).re := by
  rw [← tsum_norm_sq_iteratedBackwardDiff_odd m hA,
    tsum_norm_sq_iteratedBackwardDiff_eq_dirichletLaplacian (by omega : 1 ≤ 2 * m + 1) hA]

/-! ### Section 5: Weighted First-Order Hardy Factorization and Criticality -/

/-- The induced Hardy weight `σ_n(w, μ) = ((−Δ_w) μ)_n / μ_n`. -/
noncomputable def hardyWeight (w μ : ℕ → ℝ) (n : ℕ) : ℝ :=
  w n + w (n + 1) - w n * μ (n - 1) / μ n - w (n + 1) * μ (n + 1) / μ n

/-- Definitional characterization of `PaperLib.SequenceSpace.hardyWeight`. -/
theorem hardyWeight_def (w μ : ℕ → ℝ) (n : ℕ) :
    hardyWeight w μ n =
      w n + w (n + 1) - w n * μ (n - 1) / μ n - w (n + 1) * μ (n + 1) / μ n := by rfl

theorem hardyWeight_one_of_zero (w μ : ℕ → ℝ) (hμ0 : μ 0 = 0) :
    hardyWeight w μ 1 = w 1 + w 2 - w 2 * μ 2 / μ 1 := by simp [hardyWeight_def, hμ0]

theorem hardyWeight_eq_weightedDirichletLaplacian_div (w μ : ℕ → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (hμn : μ n ≠ 0) :
    ((hardyWeight w μ n : ℝ) : ℂ) =
      weightedDirichletLaplacian w (fun k ↦ (μ k : ℂ)) n / (μ n : ℂ) := by
  cases n with
  | zero => omega
  | succ m =>
      rw [hardyWeight_def, weightedDirichletLaplacian_succ]
      have hμ_ne : (μ (m + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμn
      simp only [Nat.add_sub_cancel]; push_cast; field_simp [hμ_ne]

/-- The weighted first-order remainder operator `(R_{w,μ}^{(1)} A)_n`. -/
noncomputable def hardyRemainder1 (w μ : ℕ → ℝ) (A : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((Real.sqrt (w (n + 1) * μ (n + 1) / μ n) : ℝ) : ℂ) * A n -
    ((Real.sqrt (w (n + 1) * μ n / μ (n + 1)) : ℝ) : ℂ) * A (n + 1)

/-- Definitional characterization of `PaperLib.SequenceSpace.hardyRemainder1`. -/
theorem hardyRemainder1_def (w μ : ℕ → ℝ) (A : ℕ → ℂ) (n : ℕ) :
    hardyRemainder1 w μ A n =
      ((Real.sqrt (w (n + 1) * μ (n + 1) / μ n) : ℝ) : ℂ) * A n -
        ((Real.sqrt (w (n + 1) * μ n / μ (n + 1)) : ℝ) : ℂ) * A (n + 1) := by rfl

@[simp] theorem hardyRemainder1_zero_seq (w μ : ℕ → ℝ) (n : ℕ) :
    hardyRemainder1 w μ (0 : ℕ → ℂ) n = 0 := by simp [hardyRemainder1]

/-- Action of `hardyRemainder1` on a rescaled profile `n ↦ ((γ n * μ n : ℝ) : ℂ)`. -/
theorem hardyRemainder1_mul (w μ γ : ℕ → ℝ) {n : ℕ} (hw : 0 ≤ w (n + 1))
    (hμn : 0 < μ n) (hμn1 : 0 < μ (n + 1)) :
    hardyRemainder1 w μ (fun k ↦ ((γ k * μ k : ℝ) : ℂ)) n =
      ((Real.sqrt (w (n + 1) * μ n * μ (n + 1)) * (γ n - γ (n + 1)) : ℝ) : ℂ) := by
  rw [hardyRemainder1_def]
  have h1 : Real.sqrt (w (n + 1) * μ (n + 1) / μ n) * μ n =
      Real.sqrt (w (n + 1) * μ n * μ (n + 1)) := by
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hμn.le), mul_pow,
      Real.sq_sqrt (by positivity)]
    congr 1; field_simp [hμn.ne']
  have h2 : Real.sqrt (w (n + 1) * μ n / μ (n + 1)) * μ (n + 1) =
      Real.sqrt (w (n + 1) * μ n * μ (n + 1)) := by
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hμn1.le), mul_pow,
      Real.sq_sqrt (by positivity)]
    congr 1; field_simp [hμn1.ne']
  calc
    (↑(Real.sqrt (w (n + 1) * μ (n + 1) / μ n)) : ℂ) * ↑(γ n * μ n) -
        (↑(Real.sqrt (w (n + 1) * μ n / μ (n + 1))) : ℂ) * ↑(γ (n + 1) * μ (n + 1))
      = ↑(Real.sqrt (w (n + 1) * μ (n + 1) / μ n) * μ n * γ n -
          Real.sqrt (w (n + 1) * μ n / μ (n + 1)) * μ (n + 1) * γ (n + 1)) := by push_cast; ring
    _ = ↑(Real.sqrt (w (n + 1) * μ n * μ (n + 1)) * (γ n - γ (n + 1))) := by rw [h1, h2]; ring_nf

theorem summable_hardyWeight_mul_norm_sq_of_finsupp (w μ : ℕ → ℝ) (A : ℕ →₀ ℂ) :
    Summable fun n : ℕ ↦ hardyWeight w μ (n + 1) * ‖A (n + 1)‖ ^ 2 :=
  summable_of_ne_finset_zero (s := Finset.range (A.support.sup id + 1)) fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn; simp [finsupp_eq_zero_of_sup_lt A (by omega : _ < n + 1)]

theorem summable_norm_sq_hardyRemainder1_of_finsupp (w μ : ℕ → ℝ) (A : ℕ →₀ ℂ) :
    Summable fun n : ℕ ↦ ‖hardyRemainder1 w μ A (n + 1)‖ ^ 2 :=
  summable_of_ne_finset_zero (s := Finset.range (A.support.sup id + 1)) fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    simp [hardyRemainder1_def, finsupp_eq_zero_of_sup_lt A (by omega : _ < n + 1),
      finsupp_eq_zero_of_sup_lt A (by omega : _ < n + 2)]

/-- Criticality of a real Hardy weight `V` with respect to the `w`-weighted Dirichlet energy. -/
def IsCriticalHardyWeight (w V : ℕ → ℝ) : Prop :=
  ∀ V' : ℕ → ℝ, (∀ n ≥ 1, V n ≤ V' n) →
    (∀ A : ℕ →₀ ℂ, A 0 = 0 →
      ∑' n : ℕ, V' (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
        ∑' n : ℕ, w (n + 1) * ‖A (n + 1) - A n‖ ^ 2) →
    ∀ n ≥ 1, V' n = V n

/-- Definitional characterization of `PaperLib.SequenceSpace.IsCriticalHardyWeight`. -/
theorem isCriticalHardyWeight_def (w V : ℕ → ℝ) :
    IsCriticalHardyWeight w V ↔
      ∀ V' : ℕ → ℝ, (∀ n ≥ 1, V n ≤ V' n) →
        (∀ A : ℕ →₀ ℂ, A 0 = 0 →
          ∑' n : ℕ, V' (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
            ∑' n : ℕ, w (n + 1) * ‖A (n + 1) - A n‖ ^ 2) →
        ∀ n ≥ 1, V' n = V n := by rfl

theorem isCriticalHardyWeight_iff (w V : ℕ → ℝ) :
    IsCriticalHardyWeight w V ↔
      ∀ V' : ℕ → ℝ, (∀ n ≥ 1, V n ≤ V' n) →
        (∀ A : ℕ →₀ ℂ, A 0 = 0 →
          ∑' n : ℕ, V' (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
            ∑' n : ℕ, w (n + 1) * ‖A (n + 1) - A n‖ ^ 2) →
        ∀ n ≥ 1, V' n = V n := by rfl

private lemma norm_sq_real_mul_sub (a b : ℝ) (z₁ z₂ : ℂ) :
    ‖(a : ℂ) * z₁ - (b : ℂ) * z₂‖ ^ 2 =
      a ^ 2 * ‖z₁‖ ^ 2 + b ^ 2 * ‖z₂‖ ^ 2 - 2 * (a * b) * (z₁ * star z₂).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_sq_hardyRemainder1 {w μ : ℕ → ℝ} (A : ℕ → ℂ) {n : ℕ}
    (hw : 0 ≤ w (n + 1)) (hμn : 0 < μ n) (hμn1 : 0 < μ (n + 1)) :
    ‖hardyRemainder1 w μ A n‖ ^ 2 =
      w (n + 1) * (μ (n + 1) / μ n) * ‖A n‖ ^ 2 +
        w (n + 1) * (μ n / μ (n + 1)) * ‖A (n + 1)‖ ^ 2 -
        2 * w (n + 1) * (A n * star (A (n + 1))).re := by
  have hab : Real.sqrt (w (n + 1) * μ (n + 1) / μ n) *
      Real.sqrt (w (n + 1) * μ n / μ (n + 1)) = w (n + 1) := by
    rw [← Real.sqrt_mul (by positivity), show (w (n + 1) * μ (n + 1) / μ n) *
        (w (n + 1) * μ n / μ (n + 1)) = w (n + 1) ^ 2 by
      field_simp [hμn.ne', hμn1.ne'], Real.sqrt_sq hw]
  rw [hardyRemainder1_def, norm_sq_real_mul_sub, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), hab, mul_div_assoc, mul_div_assoc]

/-- **Finite-horizon weighted first-order factorization identity** (`A 0 = 0`, `1 ≤ N`). -/
theorem sum_weighted_diff_sq_eq_hardyWeight_add_remainder {w μ : ℕ → ℝ}
    (hw : ∀ n ≥ 1, 0 ≤ w n) (hμ0 : μ 0 = 0) (hμ : ∀ n ≥ 1, 0 < μ n)
    {A : ℕ → ℂ} (hA0 : A 0 = 0) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, w n * ‖A n - A (n - 1)‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, hardyWeight w μ n * ‖A n‖ ^ 2 +
        ∑ n ∈ Finset.Icc 1 (N - 1), ‖hardyRemainder1 w μ A n‖ ^ 2 +
        w (N + 1) * (μ (N + 1) / μ N - 1) * ‖A N‖ ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  clear hN
  induction m with
  | zero =>
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
        show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, add_zero, hA0, sub_zero,
        hardyWeight_one_of_zero w μ hμ0]; ring
  | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1),
        show m + 1 + 1 - 1 = m + 1 from rfl, ih]
      simp only [Nat.add_sub_cancel]
      nth_rw 3 [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      rw [norm_sq_hardyRemainder1 A (hw (m + 2) (by omega)) (hμ (m + 1) (by omega))
          (hμ (m + 2) (by omega)), hardyWeight_def]
      have hsub : ‖A (m + 2) - A (m + 1)‖ ^ 2 =
          ‖A (m + 1)‖ ^ 2 + ‖A (m + 2)‖ ^ 2 - 2 * (A (m + 1) * star (A (m + 2))).re := by
        rw [norm_sub_rev]
        simpa only [Complex.ofReal_one, one_mul, one_pow, mul_one] using
          norm_sq_real_mul_sub 1 1 (A (m + 1)) (A (m + 2))
      rw [hsub]; simp only [Nat.add_sub_cancel]; ring

/-- **Finite-horizon weighted Hardy inequality** for nondecreasing `μ` and any `A : ℕ → ℂ` with
`A 0 = 0`. -/
theorem sum_hardyWeight_le_of_monotone {w μ : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 ≤ w n) (hμ0 : μ 0 = 0)
    (hμ : ∀ n ≥ 1, 0 < μ n) (hmono : Monotone μ) {A : ℕ → ℂ} (hA0 : A 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, hardyWeight w μ n * ‖A n‖ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, w n * ‖A n - A (n - 1)‖ ^ 2 := by
  cases N with
  | zero => simp
  | succ m =>
      rw [sum_weighted_diff_sq_eq_hardyWeight_add_remainder hw hμ0 hμ hA0 (by omega : 1 ≤ m + 1)]
      have hrem : 0 ≤ ∑ n ∈ Finset.Icc 1 (m + 1 - 1), ‖hardyRemainder1 w μ A n‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hbdry : 0 ≤ w (m + 1 + 1) * (μ (m + 1 + 1) / μ (m + 1) - 1) * ‖A (m + 1)‖ ^ 2 :=
        mul_nonneg (mul_nonneg (hw (m + 1 + 1) (by omega))
          (sub_nonneg.mpr ((one_le_div (hμ (m + 1) (by omega))).mpr (hmono (by omega)))))
          (sq_nonneg _)
      linarith

private lemma sum_Icc_one_eq_sum_range_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) :=
  (Finset.sum_bij (fun n _ ↦ n + 1)
    (fun _ hn ↦ by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun n hn ↦ ⟨n - 1, by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega,
      by rw [Finset.mem_Icc] at hn; omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma sum_range_hardyWeight_le_tsum {w μ : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 ≤ w n)
    (hμ0 : μ 0 = 0) (hμ : ∀ n ≥ 1, 0 < μ n) (hmono : Monotone μ) {A : ℕ → ℂ} (hA0 : A 0 = 0)
    (hsum : Summable fun n : ℕ ↦ w (n + 1) * ‖A (n + 1) - A n‖ ^ 2) (N : ℕ) :
    ∑ n ∈ Finset.range N, hardyWeight w μ (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, w (n + 1) * ‖A (n + 1) - A n‖ ^ 2 := by
  rw [← sum_Icc_one_eq_sum_range_succ (fun n ↦ hardyWeight w μ n * ‖A n‖ ^ 2) N]
  refine (sum_hardyWeight_le_of_monotone hw hμ0 hμ hmono hA0 N).trans ?_
  rw [sum_Icc_one_eq_sum_range_succ (fun n ↦ w n * ‖A n - A (n - 1)‖ ^ 2) N]
  exact hsum.sum_le_tsum (Finset.range N) fun n _ ↦ mul_nonneg (hw (n + 1) (by omega)) (sq_nonneg _)

/-- Summability of `n ↦ hardyWeight w μ (n + 1) * ‖A (n + 1)‖ ^ 2` for nondecreasing `μ`,
nonnegative `hardyWeight`, and summable weighted gradient energy. -/
theorem summable_hardyWeight_of_monotone {w μ : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 ≤ w n) (hμ0 : μ 0 = 0)
    (hμ : ∀ n ≥ 1, 0 < μ n) (hmono : Monotone μ) (hσ : ∀ n ≥ 1, 0 ≤ hardyWeight w μ n)
    {A : ℕ → ℂ} (hA0 : A 0 = 0)
    (hsum : Summable fun n : ℕ ↦ w (n + 1) * ‖A (n + 1) - A n‖ ^ 2) :
    Summable fun n : ℕ ↦ hardyWeight w μ (n + 1) * ‖A (n + 1)‖ ^ 2 :=
  summable_of_sum_range_le (c := ∑' n : ℕ, w (n + 1) * ‖A (n + 1) - A n‖ ^ 2)
    (fun n ↦ mul_nonneg (hσ (n + 1) (by omega)) (sq_nonneg _))
    (sum_range_hardyWeight_le_tsum hw hμ0 hμ hmono hA0 hsum)

/-- Infinite-series weighted Hardy inequality for nondecreasing `μ` under summable gradient
energy and nonnegative `hardyWeight`. -/
theorem tsum_hardyWeight_le_of_monotone {w μ : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 ≤ w n) (hμ0 : μ 0 = 0)
    (hμ : ∀ n ≥ 1, 0 < μ n) (hmono : Monotone μ) (hσ : ∀ n ≥ 1, 0 ≤ hardyWeight w μ n)
    {A : ℕ → ℂ} (hA0 : A 0 = 0)
    (hsum : Summable fun n : ℕ ↦ w (n + 1) * ‖A (n + 1) - A n‖ ^ 2) :
    ∑' n : ℕ, hardyWeight w μ (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, w (n + 1) * ‖A (n + 1) - A n‖ ^ 2 :=
  (summable_hardyWeight_of_monotone hw hμ0 hμ hmono hσ hA0 hsum).tsum_le_of_sum_range_le
    (sum_range_hardyWeight_le_tsum hw hμ0 hμ hmono hA0 hsum)

/-- **Finitely supported weighted first-order factorization identity** on `ℕ →₀ ℂ` (`A 0 = 0`). -/
theorem tsum_weighted_diff_sq_eq_hardyWeight_add_remainder {w μ : ℕ → ℝ}
    (hw : ∀ n ≥ 1, 0 ≤ w n) (hμ0 : μ 0 = 0) (hμ : ∀ n ≥ 1, 0 < μ n)
    {A : ℕ →₀ ℂ} (hA0 : A 0 = 0) :
    ∑' n : ℕ, w (n + 1) * ‖A (n + 1) - A n‖ ^ 2 =
      ∑' n : ℕ, hardyWeight w μ (n + 1) * ‖A (n + 1)‖ ^ 2 +
        ∑' n : ℕ, ‖hardyRemainder1 w μ A (n + 1)‖ ^ 2 := by
  let N : ℕ := A.support.sup id + 1
  have hvan : ∀ n ≥ N, A n = 0 := fun _ hn ↦ finsupp_eq_zero_of_sup_lt A (by omega)
  have hlhs : ∑' n : ℕ, w (n + 1) * ‖A (n + 1) - A n‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, w n * ‖A n - A (n - 1)‖ ^ 2 := by
    rw [sum_Icc_one_eq_sum_range_succ (fun n ↦ w n * ‖A n - A (n - 1)‖ ^ 2) N]
    exact tsum_eq_sum fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn; simp [hvan (n + 1) (by omega), hvan n hn]
  have hmid : ∑' n : ℕ, hardyWeight w μ (n + 1) * ‖A (n + 1)‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, hardyWeight w μ n * ‖A n‖ ^ 2 := by
    rw [sum_Icc_one_eq_sum_range_succ (fun n ↦ hardyWeight w μ n * ‖A n‖ ^ 2) N]
    exact tsum_eq_sum fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn; simp [hvan (n + 1) (by omega)]
  have hrem : ∑' n : ℕ, ‖hardyRemainder1 w μ A (n + 1)‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 (N - 1), ‖hardyRemainder1 w μ A n‖ ^ 2 := by
    rw [sum_Icc_one_eq_sum_range_succ (fun n ↦ ‖hardyRemainder1 w μ A n‖ ^ 2) (N - 1)]
    exact tsum_eq_sum fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      simp [hardyRemainder1_def, hvan (n + 1) (by omega), hvan (n + 2) (by omega)]
  rw [hlhs, hmid, hrem, sum_weighted_diff_sq_eq_hardyWeight_add_remainder hw hμ0 hμ hA0
    (by omega : 1 ≤ N), hvan N le_rfl]; simp

/-- **Weighted discrete Hardy inequality** on `ℕ →₀ ℂ` with `A 0 = 0`. -/
theorem tsum_hardyWeight_le_of_finsupp {w μ : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 ≤ w n) (hμ0 : μ 0 = 0)
    (hμ : ∀ n ≥ 1, 0 < μ n) {A : ℕ →₀ ℂ} (hA0 : A 0 = 0) :
    ∑' n : ℕ, hardyWeight w μ (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, w (n + 1) * ‖A (n + 1) - A n‖ ^ 2 := by
  rw [tsum_weighted_diff_sq_eq_hardyWeight_add_remainder hw hμ0 hμ hA0]
  exact le_add_of_nonneg_right (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- **Strict weighted discrete Hardy inequality** on `ℕ →₀ ℂ` when `A ≠ 0` and `w n > 0` for
`n ≥ 2`. -/
theorem tsum_hardyWeight_lt_of_finsupp {w μ : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 ≤ w n)
    (hw_pos : ∀ n ≥ 2, 0 < w n) (hμ0 : μ 0 = 0) (hμ : ∀ n ≥ 1, 0 < μ n)
    {A : ℕ →₀ ℂ} (hA0 : A 0 = 0) (hAne : A ≠ 0) :
    ∑' n : ℕ, hardyWeight w μ (n + 1) * ‖A (n + 1)‖ ^ 2 <
      ∑' n : ℕ, w (n + 1) * ‖A (n + 1) - A n‖ ^ 2 := by
  rw [tsum_weighted_diff_sq_eq_hardyWeight_add_remainder hw hμ0 hμ hA0]
  refine lt_add_of_pos_right _ ?_
  by_contra hle
  have hterm : ∀ n : ℕ, hardyRemainder1 w μ A (n + 1) = 0 := fun n ↦ by
    have h0 := (summable_norm_sq_hardyRemainder1_of_finsupp w μ A).le_tsum n fun _ _ ↦ sq_nonneg _
    have hsq : ‖hardyRemainder1 w μ A (n + 1)‖ ^ 2 = 0 :=
      le_antisymm (h0.trans (not_lt.mp hle)) (sq_nonneg _)
    rwa [sq_eq_zero_iff, norm_eq_zero] at hsq
  have hstep : ∀ k : ℕ, A (k + 1) = ((μ (k + 1) / μ 1 : ℝ) : ℂ) * A 1 := fun k ↦ by
    induction k with
    | zero => simp [div_self (hμ 1 le_rfl).ne']
    | succ k ih =>
        have hw_k : 0 < w (k + 2) := hw_pos (k + 2) (by omega)
        have hμk1 : 0 < μ (k + 1) := hμ (k + 1) (by omega)
        have hμk2 : 0 < μ (k + 2) := hμ (k + 2) (by omega)
        have heq : ((Real.sqrt (w (k + 2) * μ (k + 2) / μ (k + 1)) : ℝ) : ℂ) * A (k + 1) =
            ((Real.sqrt (w (k + 2) * μ (k + 1) / μ (k + 2)) : ℝ) : ℂ) * A (k + 2) :=
          sub_eq_zero.mp (hterm k)
        have hmul := congrArg (((Real.sqrt (w (k + 2) * μ (k + 2) / μ (k + 1)) : ℝ) : ℂ) * ·) heq
        have hL : Real.sqrt (w (k + 2) * μ (k + 2) / μ (k + 1)) *
              Real.sqrt (w (k + 2) * μ (k + 2) / μ (k + 1)) =
            w (k + 2) * (μ (k + 2) / μ (k + 1)) := by
          rw [← sq, Real.sq_sqrt (by positivity), mul_div_assoc]
        have hR : Real.sqrt (w (k + 2) * μ (k + 2) / μ (k + 1)) *
              Real.sqrt (w (k + 2) * μ (k + 1) / μ (k + 2)) = w (k + 2) := by
          rw [← Real.sqrt_mul (by positivity), show (w (k + 2) * μ (k + 2) / μ (k + 1)) *
              (w (k + 2) * μ (k + 1) / μ (k + 2)) = w (k + 2) ^ 2 by
            field_simp [hμk1.ne', hμk2.ne'], Real.sqrt_sq hw_k.le]
        have hmul' : ((w (k + 2) * (μ (k + 2) / μ (k + 1)) : ℝ) : ℂ) * A (k + 1) =
            (w (k + 2) : ℂ) * A (k + 2) := by
          simpa only [← mul_assoc, ← Complex.ofReal_mul, hL, hR] using hmul
        have hAk2 : A (k + 2) = ((μ (k + 2) / μ (k + 1) : ℝ) : ℂ) * A (k + 1) :=
          mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hw_k.ne')
            (by rw [← hmul', ← mul_assoc, ← Complex.ofReal_mul])
        rw [hAk2, ih, ← mul_assoc, ← Complex.ofReal_mul, div_mul_div_cancel₀ hμk1.ne']
  have hvan : A (A.support.sup id + 1) = 0 := finsupp_eq_zero_of_sup_lt A (Nat.lt_succ_self _)
  rw [hstep (A.support.sup id), mul_eq_zero] at hvan
  have hA1 : A 1 = 0 := hvan.resolve_left fun h0 ↦
    (div_pos (hμ _ (by omega)) (hμ 1 le_rfl)).ne' (Complex.ofReal_eq_zero.mp h0)
  apply hAne; ext n; cases n with | zero => exact hA0 | succ k => simp [hstep k, hA1]

private noncomputable def capacityRes (w μ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, 1 / (w (j + 1) * μ j * μ (j + 1))

private noncomputable def capacityCutoff (S : ℕ → ℝ) (N M n : ℕ) : ℝ :=
  if n ≤ N then 1 else if n ≤ M then (S M - S (n - 1)) / (S M - S N) else 0

private noncomputable def capacityCutoffSeq (w μ : ℕ → ℝ) (hμ0 : μ 0 = 0) {N M : ℕ}
    (hNM : N < M) : ℕ →₀ ℂ :=
  Finsupp.onFinset (Finset.Icc 1 M)
    (fun n ↦ ((capacityCutoff (capacityRes w μ) N M n * μ n : ℝ) : ℂ)) fun n hn ↦ by
      rw [Finset.mem_Icc]; by_contra hnot
      rcases (by omega : n = 0 ∨ M < n) with rfl | hgtM
      · exact hn (by simp [hμ0])
      · exact hn (by simp [capacityCutoff, show ¬ n ≤ N by omega, show ¬ n ≤ M by omega])

private lemma capacityCutoff_remainder_tsum {w μ : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 < w n)
    (hμ0 : μ 0 = 0) (hμ : ∀ n ≥ 1, 0 < μ n) {N M : ℕ} (hNM : N < M) :
    ∑' n : ℕ, ‖hardyRemainder1 w μ (capacityCutoffSeq w μ hμ0 hNM) (n + 1)‖ ^ 2 =
      1 / (capacityRes w μ M - capacityRes w μ N) := by
  let S := capacityRes w μ
  have hS_step : ∀ k : ℕ, S (k + 1) - S k = 1 / (w (k + 2) * μ (k + 1) * μ (k + 2)) := fun k ↦ by
    simp only [S, capacityRes, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]; ring
  have hS_strictMono : StrictMono S := strictMono_nat_of_lt_succ fun k ↦ by
    have hw_k : 0 < w (k + 2) := hw (k + 2) (by omega)
    have hμ1 : 0 < μ (k + 1) := hμ (k + 1) (by omega)
    have hμ2 : 0 < μ (k + 2) := hμ (k + 2) (by omega)
    linarith [hS_step k, one_div_pos.mpr (by positivity : 0 < w (k + 2) * μ (k + 1) * μ (k + 2))]
  have hSM_pos : 0 < S M - S N := sub_pos.mpr (hS_strictMono hNM)
  have hterm : ∀ k ∈ Finset.range M,
      ‖hardyRemainder1 w μ (capacityCutoffSeq w μ hμ0 hNM) (k + 1)‖ ^ 2 =
        if k < N then 0 else (S (k + 1) - S k) / (S M - S N) ^ 2 := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    have hw_pos : 0 < w (k + 2) := hw (k + 2) (by omega)
    have hμ1 : 0 < μ (k + 1) := hμ (k + 1) (by omega)
    have hμ2 : 0 < μ (k + 2) := hμ (k + 2) (by omega)
    have hAn : (capacityCutoffSeq w μ hμ0 hNM : ℕ → ℂ) =
        fun n ↦ ((capacityCutoff S N M n * μ n : ℝ) : ℂ) := rfl
    rw [hAn, hardyRemainder1_mul w μ (capacityCutoff S N M) hw_pos.le hμ1 hμ2,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
    by_cases hkN : k < N
    · have hγ1 : capacityCutoff S N M (k + 1) = 1 := by
        simp [capacityCutoff, show k + 1 ≤ N by omega]
      have hγ2 : capacityCutoff S N M (k + 2) = 1 := by
        by_cases hlt : k + 2 ≤ N
        · simp [capacityCutoff, hlt]
        · rw [show k + 2 = N + 1 by omega]
          simp [capacityCutoff, show ¬ N + 1 ≤ N by omega, show N + 1 ≤ M by omega, hSM_pos.ne']
      simp [hkN, hγ1, hγ2]
    · have hγ1 : capacityCutoff S N M (k + 1) = (S M - S k) / (S M - S N) := by
        simp [capacityCutoff, show ¬ k + 1 ≤ N by omega, show k + 1 ≤ M by omega]
      have hγ2 : capacityCutoff S N M (k + 2) = (S M - S (k + 1)) / (S M - S N) := by
        by_cases hle : k + 2 ≤ M
        · simp [capacityCutoff, show ¬ k + 2 ≤ N by omega, hle]
        · have hk_eq : M = k + 1 := by omega
          simp [capacityCutoff, hk_eq, show ¬ k + 2 ≤ N by omega]
      simp only [hkN, ↓reduceIte, hγ1, hγ2,
        show (S M - S k) / (S M - S N) - (S M - S (k + 1)) / (S M - S N) =
          (S (k + 1) - S k) / (S M - S N) by ring, hS_step k]
      have hden : w (k + 2) * μ (k + 1) * μ (k + 2) ≠ 0 := by positivity
      field_simp [hden, hSM_pos.ne']
  rw [tsum_eq_sum (s := Finset.range M) fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn
        have h1 : capacityCutoffSeq w μ hμ0 hNM (n + 1) = 0 := by
          simp [capacityCutoffSeq, capacityCutoff, show ¬ n + 1 ≤ N by omega,
            show ¬ n + 1 ≤ M by omega]
        have h2 : capacityCutoffSeq w μ hμ0 hNM (n + 2) = 0 := by
          simp [capacityCutoffSeq, capacityCutoff, show ¬ n + 2 ≤ N by omega,
            show ¬ n + 2 ≤ M by omega]
        simp [hardyRemainder1_def, h1, h2],
      Finset.sum_congr rfl hterm, ← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive (f := fun k ↦ if k < N then 0 else
        (S (k + 1) - S k) / (S M - S N) ^ 2) (Nat.zero_le N) hNM.le]
  have hzero : ∑ k ∈ Finset.Ico 0 N,
      (if k < N then (0 : ℝ) else (S (k + 1) - S k) / (S M - S N) ^ 2) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [Finset.mem_Ico] at hk; simp [hk.2]
  have hpos : ∑ k ∈ Finset.Ico N M,
      (if k < N then (0 : ℝ) else (S (k + 1) - S k) / (S M - S N) ^ 2) =
      (∑ k ∈ Finset.Ico N M, (S (k + 1) - S k)) / (S M - S N) ^ 2 := by
    calc
      ∑ k ∈ Finset.Ico N M, (if k < N then (0 : ℝ) else (S (k + 1) - S k) / (S M - S N) ^ 2)
        = ∑ k ∈ Finset.Ico N M, (S (k + 1) - S k) * ((S M - S N) ^ 2)⁻¹ :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [Finset.mem_Ico] at hk
            simp [show ¬ k < N by omega, div_eq_mul_inv]
      _ = (∑ k ∈ Finset.Ico N M, (S (k + 1) - S k)) / (S M - S N) ^ 2 := by
          rw [← Finset.sum_mul, div_eq_mul_inv]
  have hteles : ∑ k ∈ Finset.Ico N M, (S (k + 1) - S k) = S M - S N := by
    rw [Finset.sum_Ico_eq_sub _ hNM.le, Finset.sum_range_sub S M, Finset.sum_range_sub S N]; ring
  rw [hzero, zero_add, hpos, hteles, sq, div_mul_eq_div_div, div_self hSM_pos.ne']

/-- **Electrical-network capacity criterion for criticality**: if `w n > 0` and `μ n > 0` for
`n ≥ 1` (`μ 0 = 0`) and `∑_{j=1}^k 1 / (w (j + 1) * μ j * μ (j + 1)) → ∞`, then `hardyWeight w μ`
is critical. -/
theorem isCriticalHardyWeight_of_tendsto_sum_inv {w μ : ℕ → ℝ} (hw : ∀ n ≥ 1, 0 < w n)
    (hμ0 : μ 0 = 0) (hμ : ∀ n ≥ 1, 0 < μ n)
    (hdiv : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 k, 1 / (w (j + 1) * μ j * μ (j + 1)))
      atTop atTop) :
    IsCriticalHardyWeight w (hardyWeight w μ) := by
  intro V' hV'ge hV'ineq N hN
  have hdiff_le : V' N - hardyWeight w μ N ≤ 0 := by
    by_contra hgt
    rw [not_le] at hgt
    have hμN_pos : 0 < μ N := hμ N hN
    let ε : ℝ := (V' N - hardyWeight w μ N) * (μ N) ^ 2 / 2
    have hε : 0 < ε := by positivity
    obtain ⟨M₀, hM₀⟩ := (tendsto_atTop_atTop.mp hdiv) (capacityRes w μ N + 1 / ε)
    let M : ℕ := max M₀ (N + 1)
    have hNM : N < M := by omega
    have hSM : capacityRes w μ N + 1 / ε ≤ capacityRes w μ M := hM₀ M (le_max_left _ _)
    have hSM_pos : 0 < capacityRes w μ M - capacityRes w μ N := by
      have : 0 < 1 / ε := one_div_pos.mpr hε; linarith
    let A := capacityCutoffSeq w μ hμ0 hNM
    have hA0 : A 0 = 0 := by simp [A, capacityCutoffSeq, hμ0]
    have hAN : A N = (μ N : ℂ) := by simp [A, capacityCutoffSeq, capacityCutoff]
    have hineq := (hV'ineq A hA0).trans_eq
      (tsum_weighted_diff_sq_eq_hardyWeight_add_remainder (fun n hn ↦ (hw n hn).le) hμ0 hμ hA0)
    rw [capacityCutoff_remainder_tsum hw hμ0 hμ hNM] at hineq
    have hs1 : Summable fun n : ℕ ↦ V' (n + 1) * ‖A (n + 1)‖ ^ 2 :=
      summable_of_ne_finset_zero (s := Finset.range M) fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn
        simp [A, capacityCutoffSeq, capacityCutoff, show ¬ n + 1 ≤ N by omega,
          show ¬ n + 1 ≤ M by omega]
    have hs2 := summable_hardyWeight_mul_norm_sq_of_finsupp w μ A
    have hdiff_sum : ∑' n : ℕ, (V' (n + 1) - hardyWeight w μ (n + 1)) * ‖A (n + 1)‖ ^ 2 ≤
        1 / (capacityRes w μ M - capacityRes w μ N) := by
      have hsub : (fun n ↦ (V' (n + 1) - hardyWeight w μ (n + 1)) * ‖A (n + 1)‖ ^ 2) =
          fun n ↦ V' (n + 1) * ‖A (n + 1)‖ ^ 2 - hardyWeight w μ (n + 1) * ‖A (n + 1)‖ ^ 2 := by
        ext n; ring
      rw [hsub, hs1.tsum_sub hs2]; linarith
    have hsingle : (V' N - hardyWeight w μ N) * (μ N) ^ 2 ≤
        ∑' n : ℕ, (V' (n + 1) - hardyWeight w μ (n + 1)) * ‖A (n + 1)‖ ^ 2 := by
      have hle := (hs1.sub hs2).le_tsum (N - 1) fun n _ ↦ by
        rw [← sub_mul]; exact mul_nonneg (sub_nonneg.mpr (hV'ge (n + 1) (by omega))) (sq_nonneg _)
      simp_rw [← sub_mul] at hle
      rwa [Nat.sub_add_cancel hN, hAN, Complex.norm_real, Real.norm_of_nonneg hμN_pos.le] at hle
    have hcap_le : 1 / (capacityRes w μ M - capacityRes w μ N) ≤ ε :=
      (one_div_le hSM_pos hε).mpr (by linarith)
    linarith [hsingle, hdiff_sum, hcap_le, mul_pos hgt (sq_pos_of_pos hμN_pos),
      show ε = (V' N - hardyWeight w μ N) * (μ N) ^ 2 / 2 from rfl]
  exact le_antisymm (sub_nonpos.mp hdiff_le) (hV'ge N hN)

/-- Capacity criticality criterion from `w (n + 1) * μ n * μ (n + 1) ≤ C * (n + 1)`. -/
theorem isCriticalHardyWeight_of_le_mul_nat {w μ : ℕ → ℝ} (C : ℝ) (hw : ∀ n ≥ 1, 0 < w n)
    (hμ0 : μ 0 = 0) (hμ : ∀ n ≥ 1, 0 < μ n)
    (hle : ∀ n ≥ 1, w (n + 1) * μ n * μ (n + 1) ≤ C * ((n : ℝ) + 1)) :
    IsCriticalHardyWeight w (hardyWeight w μ) := by
  refine isCriticalHardyWeight_of_tendsto_sum_inv hw hμ0 hμ ?_
  have h1pos : 0 < w 2 * μ 1 * μ 2 := mul_pos (mul_pos (hw 2 (by omega)) (hμ 1 le_rfl))
    (hμ 2 (by omega))
  have hCpos : 0 < C := by have h1 := hle 1 le_rfl; norm_num at h1; linarith
  have hharm :
      Tendsto (fun k : ℕ ↦ C⁻¹ * ((∑ j ∈ Finset.range (k + 1), 1 / ((j : ℝ) + 1)) - 1))
        atTop atTop :=
    Tendsto.const_mul_atTop (inv_pos.mpr hCpos)
      ((Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
        (tendsto_add_atTop_nat 1)).atTop_add tendsto_const_nhds)
  refine tendsto_atTop_mono (fun k ↦ ?_) hharm
  have hIcc : ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / ((j : ℝ) + 1) =
      (∑ j ∈ Finset.range (k + 1), 1 / ((j : ℝ) + 1)) - 1 := by
    rw [Finset.sum_range_succ', ← sum_Icc_one_eq_sum_range_succ (fun j ↦ (1 : ℝ) / ((j : ℝ) + 1)) k]
    simp
  rw [← hIcc, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hjpos : 0 < w (j + 1) * μ j * μ (j + 1) :=
    mul_pos (mul_pos (hw (j + 1) (by omega)) (hμ j hj.1)) (hμ (j + 1) (by omega))
  refine le_trans ?_ (one_div_le_one_div_of_le hjpos (hle j hj.1))
  rw [one_div, one_div, mul_inv]

/-! ### Section 6: Concrete Nontrivial Witnesses -/

/-- Concrete nontrivial witness on `A = Finsupp.single 1 (1 : ℂ)` with `w ≡ 1` and
`μ n = Real.sqrt n`, verifying `(2 - √2) + √2 = 2` and criticality. -/
theorem discreteRellich_witness_single_one :
    let A : ℕ →₀ ℂ := Finsupp.single 1 (1 : ℂ)
    let w : ℕ → ℝ := fun _ ↦ 1
    let μ : ℕ → ℝ := fun n ↦ Real.sqrt n
    A 0 = 0 ∧
      ∑' n : ℕ, hardyWeight w μ (n + 1) * ‖A (n + 1)‖ ^ 2 = 2 - Real.sqrt 2 ∧
      ∑' n : ℕ, ‖hardyRemainder1 w μ A (n + 1)‖ ^ 2 = Real.sqrt 2 ∧
      ∑' n : ℕ, w (n + 1) * ‖A (n + 1) - A n‖ ^ 2 = 2 ∧
      IsCriticalHardyWeight w (hardyWeight w μ) := by
  intro A w μ
  have hge2 : ∀ n ≥ 2, A n = 0 := fun n hn ↦ Finsupp.single_eq_of_ne (by omega : n ≠ 1)
  have hA0 : A 0 = 0 := by simp [A]
  have hA1 : A 1 = 1 := by simp [A]
  have h_hardy : ∑' n : ℕ, hardyWeight w μ (n + 1) * ‖A (n + 1)‖ ^ 2 = 2 - Real.sqrt 2 := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hge2 (n + 1) (by omega)]]
    simp [w, μ, hardyWeight_def, hA1]; norm_num
  have h_rem : ∑' n : ℕ, ‖hardyRemainder1 w μ A (n + 1)‖ ^ 2 = Real.sqrt 2 := by
    rw [tsum_eq_single 0 fun n hn ↦ by
      simp [hardyRemainder1_def, hge2 (n + 1) (by omega), hge2 (n + 2) (by omega)]]
    simp only [zero_add, hardyRemainder1_def, hA1, hge2 2 le_rfl, mul_one, mul_zero, sub_zero,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by positivity)]; simp [w, μ]
  have h_grad : ∑' n : ℕ, w (n + 1) * ‖A (n + 1) - A n‖ ^ 2 = 2 := by
    rw [tsum_eq_sum (s := Finset.range 2) fun n hn ↦ by
          rw [Finset.mem_range, not_lt] at hn; simp [hge2 n hn, hge2 (n + 1) (by omega)],
        Finset.sum_range_succ, Finset.sum_range_one]
    simp [w, hA0, hA1, hge2 2 le_rfl]; norm_num
  have h_crit : IsCriticalHardyWeight w (hardyWeight w μ) := by
    refine isCriticalHardyWeight_of_le_mul_nat 1 (fun _ _ ↦ zero_lt_one) (by simp [μ])
      (fun n hn ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) fun n hn ↦ ?_
    have hle : μ n ≤ μ (n + 1) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
    have hsq : μ (n + 1) * μ (n + 1) = (n : ℝ) + 1 := by
      simp only [μ]; rw [Real.mul_self_sqrt (by positivity)]; push_cast; rfl
    have hw1 : w (n + 1) = 1 := rfl
    rw [hw1]; nlinarith [Real.sqrt_nonneg n, Real.sqrt_nonneg (n + 1), hle, hsq]
  exact ⟨hA0, h_hardy, h_rem, h_grad, h_crit⟩

/-- Concrete nontrivial second-order witness on `A = Finsupp.single 2 (1 : ℂ)`, verifying
`∀ k < 2, A k = 0` and the order-2 energy identity `6 = 6 = 6`. -/
theorem discreteRellich_witness_single_two :
    let A : ℕ →₀ ℂ := Finsupp.single 2 (1 : ℂ)
    (∀ k < 2, A k = 0) ∧
      ∑' n : ℕ, ‖iteratedBackwardDiff 2 A (n + 2)‖ ^ 2 = 6 ∧
      ∑' n : ℕ, ‖dirichletLaplacian A (n + 1)‖ ^ 2 = 6 ∧
      (∑' n : ℕ, dirichletLaplacian^[2] A (n + 2) * star (A (n + 2))).re = 6 := by
  intro A
  have hlt2 : ∀ k < 2, A k = 0 := fun k hk ↦ Finsupp.single_eq_of_ne (by omega : k ≠ 2)
  have hgt2 : ∀ k > 2, A k = 0 := fun k hk ↦ Finsupp.single_eq_of_ne (by omega : k ≠ 2)
  have hA2 : A 2 = 1 := by simp [A]
  have h_even := tsum_norm_sq_iteratedBackwardDiff_even (m := 1) le_rfl hlt2
  have h_pair := tsum_norm_sq_dirichletLaplacian_iterate_eq (m := 1) le_rfl hlt2
  have h_lap : ∑' n : ℕ, ‖dirichletLaplacian A (n + 1)‖ ^ 2 = 6 := by
    rw [tsum_eq_sum (s := Finset.range 3) fun n hn ↦ by
          rw [Finset.mem_range, not_lt] at hn
          simp [dirichletLaplacian_succ, hgt2 (n + 1) (by omega), hgt2 n (by omega),
            hgt2 (n + 2) (by omega)],
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [dirichletLaplacian_succ, hlt2 0 (by omega), hlt2 1 (by omega), hA2, hgt2 3 (by omega),
      hgt2 4 (by omega)]
    norm_num
  simp only [Function.iterate_one, Nat.mul_one] at h_even h_pair
  exact ⟨hlt2, h_even.trans h_lap, h_lap, h_pair.symm.trans h_lap⟩

/-- Sharpness counterexample showing `A 0 = 0` is essential for `dirichletLaplacian` and
`backwardDiff` to commute: at `A = Finsupp.single 0 (1 : ℂ)`, they differ at `0`. -/
theorem dirichletLaplacian_backwardDiff_ne_of_single_zero :
    let A : ℕ →₀ ℂ := Finsupp.single 0 (1 : ℂ)
    dirichletLaplacian (backwardDiff A) 0 ≠ backwardDiff (dirichletLaplacian A) 0 := by
  intro A
  have hsub := congrFun (dirichletLaplacian_backwardDiff_sub A) 0
  simp only [Pi.sub_apply, Pi.single_eq_same, Finsupp.single_eq_same, A] at hsub
  intro heq; rw [heq, sub_self] at hsub; exact zero_ne_one hsub

end PaperLib.SequenceSpace
