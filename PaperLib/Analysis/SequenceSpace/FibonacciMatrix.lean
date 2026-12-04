module

public import PaperLib.Analysis.SequenceSpace.Basic
public import Mathlib.Analysis.SpecificLimits.Fibonacci

import PaperLib.Data.Nat.Zeckendorf

/-!
# Shifted Fibonacci Sequence and Fibonacci Difference Infinite Matrix

This module develops the 1-indexed shifted Fibonacci sequence `SequenceSpace.fibOne`
(`fibOne n = Nat.fib (n + 1)`, so `f₀ = f₁ = 1` and `f_{n + 2} = f_n + f_{n + 1}`), its classical
asymptotic golden-ratio limits, finite partial-sum identity, reciprocal summability, and Cassini
identities, together with the Fibonacci difference infinite matrix `SequenceSpace.fibDiffMatrix`
($\widehat{F}$) over any characteristic-zero division ring `𝕜`:
\[
  \widehat{F}_{n,k} =
  \begin{cases}
    f_n / f_{n + 1} & \text{if } k = n, \\
    -f_{n + 1} / f_n & \text{if } k + 1 = n, \\
    0 & \text{otherwise.}
  \end{cases}
\]
We establish triangularity (`isLowerTriangularMatrix_fibDiffMatrix`,
`isTriangleMatrix_fibDiffMatrix`) and the coordinate recurrence and linearity laws for the
matrix transform `matrixTransform (fibDiffMatrix 𝕜)`.

## Main declarations

* `SequenceSpace.fibOne`, `SequenceSpace.fibOne_zero`, `SequenceSpace.fibOne_one`,
  `SequenceSpace.fibOne_add_two`, `SequenceSpace.fibOne_pos`, `SequenceSpace.fibOne_ne_zero`,
  `SequenceSpace.fibOne_cast_ne_zero`, `SequenceSpace.fibOne_mono`,
  `SequenceSpace.succ_le_fibOne_succ`.
* `SequenceSpace.tendsto_fibOne_succ_div_fibOne`, `SequenceSpace.tendsto_fibOne_div_fibOne_succ`,
  `SequenceSpace.sum_fibOne_range`, `SequenceSpace.summable_inv_fibOne`,
  `SequenceSpace.cassini_fibOne`, `SequenceSpace.cassini_fibOne_sq`.
* `SequenceSpace.fibDiffMatrix`, `SequenceSpace.fibDiffMatrix_diag`,
  `SequenceSpace.fibDiffMatrix_subdiag`, `SequenceSpace.fibDiffMatrix_eq_zero`,
  `SequenceSpace.isLowerTriangularMatrix_fibDiffMatrix`,
  `SequenceSpace.isTriangleMatrix_fibDiffMatrix`, `SequenceSpace.fibDiffTransform_zero`,
  `SequenceSpace.fibDiffTransform_succ`, `SequenceSpace.fibDiffTransform_add`,
  `SequenceSpace.fibDiffTransform_smul`.
-/

public section

open Filter Topology

namespace SequenceSpace

/-! ### The 1-indexed Fibonacci sequence and classical identities -/

section FibOne

/-- The 1-indexed shifted Fibonacci sequence `f_0 = f_1 = 1`, `f_{n + 2} = f_n + f_{n + 1}`,
defined by `Nat.fib (n + 1)`. -/
@[expose]
def fibOne (n : ℕ) : ℕ := Nat.fib (n + 1)

/-- Definitional unfolding of `fibOne`. -/
theorem fibOne_def (n : ℕ) : fibOne n = Nat.fib (n + 1) := rfl

@[simp]
theorem fibOne_zero : fibOne 0 = 1 := rfl

@[simp]
theorem fibOne_one : fibOne 1 = 1 := rfl

/-- Value `fibOne 2 = 2`. -/
theorem fibOne_two : fibOne 2 = 2 := rfl

@[simp]
theorem fibOne_add_two (n : ℕ) : fibOne (n + 2) = fibOne n + fibOne (n + 1) :=
  Nat.fib_add_two

@[simp]
theorem fibOne_pos (n : ℕ) : 0 < fibOne n :=
  Nat.fib_pos.2 (Nat.succ_pos n)

@[simp]
theorem fibOne_ne_zero (n : ℕ) : fibOne n ≠ 0 :=
  (fibOne_pos n).ne'

@[simp 1100]
theorem fibOne_cast_ne_zero {𝕜 : Type*} [Semiring 𝕜] [CharZero 𝕜] (n : ℕ) :
    (fibOne n : 𝕜) ≠ 0 :=
  Nat.cast_ne_zero.2 (fibOne_ne_zero n)

/-- Every value of `fibOne` is at least `1`. -/
theorem one_le_fibOne (n : ℕ) : 1 ≤ fibOne n :=
  fibOne_pos n

/-- `fibOne` is nondecreasing at consecutive indices. -/
theorem fibOne_le_fibOne_succ (n : ℕ) : fibOne n ≤ fibOne (n + 1) :=
  Nat.fib_le_fib_succ

/-- `fibOne` is monotone on `ℕ`. -/
theorem fibOne_mono : Monotone fibOne :=
  fun _ _ h ↦ Nat.fib_mono (Nat.add_le_add_right h 1)

/-- Linear lower bound `n + 1 ≤ fibOne (n + 1)` for all `n : ℕ`. -/
theorem succ_le_fibOne_succ (n : ℕ) : n + 1 ≤ fibOne (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih0 ih1 =>
    have h2 : 2 ≤ fibOne (k + 2) := by
      calc 2 = fibOne 2 := fibOne_two.symm
        _ ≤ fibOne (k + 2) := fibOne_mono (Nat.le_add_left 2 k)
    rw [show k + 2 + 1 = k + 1 + 2 by omega, fibOne_add_two]
    omega

/-- The consecutive ratio `fibOne (n + 1) / fibOne n` converges to the golden ratio. -/
theorem tendsto_fibOne_succ_div_fibOne :
    Tendsto (fun n ↦ (fibOne (n + 1) : ℝ) / fibOne n) atTop (𝓝 Real.goldenRatio) := by
  have h : Tendsto (fun n ↦ (Nat.fib (n + 2) : ℝ) / Nat.fib (n + 1)) atTop (𝓝 Real.goldenRatio) :=
    tendsto_fib_succ_div_fib_atTop.comp (tendsto_add_atTop_nat 1)
  simpa only [fibOne_def] using h

/-- The reciprocal consecutive ratio `fibOne n / fibOne (n + 1)` converges to `Real.goldenRatio⁻¹`.
-/
theorem tendsto_fibOne_div_fibOne_succ :
    Tendsto (fun n ↦ (fibOne n : ℝ) / fibOne (n + 1)) atTop (𝓝 Real.goldenRatio⁻¹) := by
  have h : Tendsto (fun n ↦ (Nat.fib (n + 1) : ℝ) / Nat.fib (n + 2)) atTop
      (𝓝 (-Real.goldenConj)) :=
    tendsto_fib_div_fib_succ_atTop.comp (tendsto_add_atTop_nat 1)
  simpa only [fibOne_def, Real.inv_goldenRatio] using h

/-- Partial sum identity `∑ k ∈ Finset.range (n + 1), fibOne k = fibOne (n + 2) - 1`. -/
theorem sum_fibOne_range (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), fibOne k = fibOne (n + 2) - 1 := by
  have h := Nat.fib_succ_eq_succ_sum (n + 2)
  rw [Finset.sum_range_succ', Nat.fib_zero, add_zero] at h
  simp only [fibOne_def]
  omega

/-- The reciprocal series `∑' n, (fibOne n : ℝ)⁻¹` converges in `ℝ`. -/
theorem summable_inv_fibOne : Summable (fun n ↦ (fibOne n : ℝ)⁻¹) := by
  refine summable_of_ratio_test_tendsto_lt_one (l := Real.goldenRatio⁻¹)
    (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)
    (Eventually.of_forall fun n ↦ inv_ne_zero (fibOne_cast_ne_zero n)) ?_
  refine tendsto_fibOne_div_fibOne_succ.congr fun n ↦ ?_
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    div_inv_eq_mul, div_eq_mul_inv, mul_comm]

/-- **Cassini's identity** for `fibOne` in `ℤ`: for `1 ≤ n`,
`f_{n - 1} f_{n + 1} - f_n^2 = (-1)^{n + 1}`. -/
theorem cassini_fibOne {n : ℕ} (hn : 1 ≤ n) :
    (fibOne (n - 1) : ℤ) * fibOne (n + 1) - (fibOne n : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := Nat.fib_add_two_mul_fib_sub_sq (k + 1)
  simpa only [fibOne_def, Nat.add_sub_cancel, add_assoc, mul_comm] using h

/-- **Quadratic form of Cassini's identity** for `fibOne` in `ℤ`: for `1 ≤ n`,
`f_{n - 1}^2 + f_n f_{n - 1} - f_n^2 = (-1)^{n + 1}`. -/
theorem cassini_fibOne_sq {n : ℕ} (hn : 1 ≤ n) :
    (fibOne (n - 1) : ℤ) ^ 2 + (fibOne n : ℤ) * fibOne (n - 1) - (fibOne n : ℤ) ^ 2 =
      (-1 : ℤ) ^ (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcas := cassini_fibOne (Nat.le_add_left 1 k)
  have hrec : (fibOne (k + 1 + 1) : ℤ) = (fibOne k : ℤ) + fibOne (k + 1) := by
    exact_mod_cast fibOne_add_two k
  rw [Nat.add_sub_cancel] at hcas ⊢
  rw [hrec] at hcas
  linarith

end FibOne

/-! ### The Fibonacci difference infinite matrix and its transform -/

section FibDiffMatrix

/-- The Fibonacci difference infinite matrix `F̂`, defined over any characteristic-zero
division ring `𝕜` by `F̂_{n,n} = f_n / f_{n + 1}`, `F̂_{n,n - 1} = -f_{n + 1} / f_n` (`n ≥ 1`),
and `0` elsewhere. -/
@[expose, nolint unusedArguments]
def fibDiffMatrix (𝕜 : Type*) [DivisionRing 𝕜] [CharZero 𝕜] (n k : ℕ) : 𝕜 :=
  if n = k then (fibOne n : 𝕜) / (fibOne (n + 1) : 𝕜)
  else if k + 1 = n then -((fibOne (n + 1) : 𝕜) / (fibOne n : 𝕜))
  else 0

/-- Definitional unfolding of `fibDiffMatrix`. -/
theorem fibDiffMatrix_def (𝕜 : Type*) [DivisionRing 𝕜] [CharZero 𝕜] (n k : ℕ) :
    fibDiffMatrix 𝕜 n k =
      if n = k then (fibOne n : 𝕜) / (fibOne (n + 1) : 𝕜)
      else if k + 1 = n then -((fibOne (n + 1) : 𝕜) / (fibOne n : 𝕜))
      else 0 := rfl

@[simp]
theorem fibDiffMatrix_diag (𝕜 : Type*) [DivisionRing 𝕜] [CharZero 𝕜] (n : ℕ) :
    fibDiffMatrix 𝕜 n n = (fibOne n : 𝕜) / (fibOne (n + 1) : 𝕜) := by
  rw [fibDiffMatrix_def, ite_eq_left rfl]

@[simp]
theorem fibDiffMatrix_subdiag (𝕜 : Type*) [DivisionRing 𝕜] [CharZero 𝕜] (n : ℕ) :
    fibDiffMatrix 𝕜 (n + 1) n = -((fibOne (n + 2) : 𝕜) / (fibOne (n + 1) : 𝕜)) := by
  rw [fibDiffMatrix_def, ite_eq_right (Nat.succ_ne_self n), ite_eq_left rfl]

@[simp]
theorem fibDiffMatrix_eq_zero (𝕜 : Type*) [DivisionRing 𝕜] [CharZero 𝕜]
    {n k : ℕ} (h₁ : n ≠ k) (h₂ : k + 1 ≠ n) : fibDiffMatrix 𝕜 n k = 0 := by
  rw [fibDiffMatrix_def, ite_eq_right h₁, ite_eq_right h₂]

@[simp]
theorem isLowerTriangularMatrix_fibDiffMatrix (𝕜 : Type*) [DivisionRing 𝕜] [CharZero 𝕜] :
    IsLowerTriangularMatrix (fibDiffMatrix 𝕜) := by
  rw [isLowerTriangularMatrix_def]
  intro n k hnk
  exact fibDiffMatrix_eq_zero 𝕜 hnk.ne (by omega)

@[simp]
theorem isTriangleMatrix_fibDiffMatrix (𝕜 : Type*) [DivisionRing 𝕜] [CharZero 𝕜] :
    IsTriangleMatrix (fibDiffMatrix 𝕜) := by
  rw [isTriangleMatrix_def]
  refine ⟨isLowerTriangularMatrix_fibDiffMatrix 𝕜, fun n ↦ ?_⟩
  rw [fibDiffMatrix_diag]
  exact div_ne_zero (fibOne_cast_ne_zero n) (fibOne_cast_ne_zero (n + 1))

/-- Zeroth coordinate evaluation of the Fibonacci difference transform: `(F̂ x)_0 = x_0`. -/
theorem fibDiffTransform_zero {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [T2Space 𝕜] (x : ℕ → 𝕜) :
    matrixTransform (fibDiffMatrix 𝕜) x 0 = x 0 := by
  rw [(isLowerTriangularMatrix_fibDiffMatrix 𝕜).matrixTransform_apply]
  simp

/-- Successor coordinate evaluation of the Fibonacci difference transform:
`(F̂ x)_{n + 1} = (f_{n + 1} / f_{n + 2}) x_{n + 1} - (f_{n + 2} / f_{n + 1}) x_n`. -/
theorem fibDiffTransform_succ {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [T2Space 𝕜] (x : ℕ → 𝕜) (n : ℕ) :
    matrixTransform (fibDiffMatrix 𝕜) x (n + 1) =
      ((fibOne (n + 1) : 𝕜) / fibOne (n + 2)) * x (n + 1) -
        ((fibOne (n + 2) : 𝕜) / fibOne (n + 1)) * x n := by
  rw [(isLowerTriangularMatrix_fibDiffMatrix 𝕜).matrixTransform_apply,
    Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.range n, fibDiffMatrix 𝕜 (n + 1) k * x k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.1 hk
    rw [fibDiffMatrix_eq_zero 𝕜 (by omega) (by omega), zero_mul]
  rw [hzero, zero_add, fibDiffMatrix_subdiag, fibDiffMatrix_diag, add_comm, neg_mul,
    ← sub_eq_add_neg]

/-- Additivity of the Fibonacci difference transform on `ℕ → 𝕜`. -/
theorem fibDiffTransform_add {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [T2Space 𝕜] (x y : ℕ → 𝕜) :
    matrixTransform (fibDiffMatrix 𝕜) (x + y) =
      matrixTransform (fibDiffMatrix 𝕜) x + matrixTransform (fibDiffMatrix 𝕜) y :=
  matrixTransform_add (fibDiffMatrix 𝕜)
    ((isLowerTriangularMatrix_fibDiffMatrix 𝕜).memCSSeq_mul x)
    ((isLowerTriangularMatrix_fibDiffMatrix 𝕜).memCSSeq_mul y)

/-- Scalar homogeneity of the Fibonacci difference transform on `ℕ → 𝕜`. -/
theorem fibDiffTransform_smul {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [ContinuousMul 𝕜] [T2Space 𝕜] (c : 𝕜) (x : ℕ → 𝕜) :
    matrixTransform (fibDiffMatrix 𝕜) (c • x) = c • matrixTransform (fibDiffMatrix 𝕜) x :=
  matrixTransform_smul (fibDiffMatrix 𝕜) c
    ((isLowerTriangularMatrix_fibDiffMatrix 𝕜).memCSSeq_mul x)

end FibDiffMatrix

end SequenceSpace
