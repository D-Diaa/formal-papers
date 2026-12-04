module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Abel Summation by Parts and Discrete Calculus

Foundational discrete calculus for sequences indexed by `ℕ`, centered on unit-step forward and
backward finite differences, discrete Leibniz product rules, iterated difference formulas
(including the Gregory--Newton expansion and annihilation of lower-degree monomials), Abel
summation by parts for rings and bilinear module actions, Abel's inequality for monotone
weights, and the Dirichlet and Abel convergence criteria for partial sums in Banach spaces.

All results are proved under standard Lean axioms.

## Main declarations

* `DiscreteCalculus.fwdDiff`, `DiscreteCalculus.bwdDiff`: unit-step forward and backward
  difference operators on sequences `ℕ → G`.
* `DiscreteCalculus.sum_range_fwdDiff`, `DiscreteCalculus.sum_Ico_fwdDiff`,
  `DiscreteCalculus.sum_Icc_bwdDiff`: discrete telescoping identities.
* `DiscreteCalculus.fwdDiff_mul`, `DiscreteCalculus.fwdDiff_mul_symm`,
  `DiscreteCalculus.bwdDiff_mul`, `DiscreteCalculus.fwdDiff_smul`,
  `DiscreteCalculus.fwdDiff_smul_symm`, `DiscreteCalculus.bwdDiff_smul`: discrete product rules.
* `DiscreteCalculus.fwdDiff_iterate_eq_sum`, `DiscreteCalculus.shift_eq_sum_fwdDiff_iterate`,
  `DiscreteCalculus.fwdDiff_iterate_pow_eq_zero_of_lt`,
  `DiscreteCalculus.fwdDiff_iterate_pow_eq_factorial`: iterated forward differences and
  Gregory--Newton expansion.
* `DiscreteCalculus.partialSum`: prefix sum `∑ k ∈ Finset.range n, b k`.
* `DiscreteCalculus.abel_sum_Ico_fwdDiff_smul`, `DiscreteCalculus.abel_sum_Ico_smul`,
  `DiscreteCalculus.abel_sum_Ico`, `DiscreteCalculus.abel_sum_Ico_tail_smul`,
  `DiscreteCalculus.abel_sum_Ico_tail`, `DiscreteCalculus.abel_sum_range_smul`,
  `DiscreteCalculus.abel_sum_range`, `DiscreteCalculus.abel_sum_range_succ_smul`,
  `DiscreteCalculus.abel_sum_range_succ`: Abel summation by parts identities.
* `DiscreteCalculus.dirichlet_bounded_partial_sum`,
  `DiscreteCalculus.dirichlet_bounded_partial_sum_of_range`,
  `DiscreteCalculus.abel_inequality_antitone`, `DiscreteCalculus.abel_inequality_monotone`:
  Abel's inequality for monotone and antitone real weights in real normed spaces.
* `DiscreteCalculus.dirichlet_test_cauchySeq`, `DiscreteCalculus.dirichlet_test_tendsto`,
  `DiscreteCalculus.abel_test_tendsto_of_antitone`,
  `DiscreteCalculus.abel_test_tendsto_of_monotone`: Dirichlet and Abel convergence tests in
  real Banach spaces.
* `DiscreteCalculus.alternating_harmonic_tendsto`,
  `DiscreteCalculus.fwdDiff_iterate_cube_witness`, `DiscreteCalculus.abel_sum_range_witness`:
  concrete non-vacuity witnesses.
-/

public section

open Filter Finset
open scoped Topology

namespace DiscreteCalculus

/-! ### 1. Sequence Forward and Backward Differences -/

section Differences

variable {G : Type*} [AddCommGroup G]

/-- Unit-step forward difference operator `(fwdDiff u) n = u (n + 1) - u n` on sequences
`ℕ → G`. -/
def fwdDiff (u : ℕ → G) (n : ℕ) : G :=
  u (n + 1) - u n

/-- Unit-step backward difference operator `(bwdDiff u) n = u n - u (n - 1)` on sequences
`ℕ → G`, with natural-number truncation giving `bwdDiff u 0 = 0`. -/
def bwdDiff (u : ℕ → G) (n : ℕ) : G :=
  u n - u (n - 1)

/-- Function-level definitional equation for `fwdDiff`. -/
theorem fwdDiff_def (u : ℕ → G) : fwdDiff u = fun n ↦ u (n + 1) - u n := by
  rfl

/-- Pointwise evaluation of `fwdDiff`. -/
@[simp, grind =]
theorem fwdDiff_apply (u : ℕ → G) (n : ℕ) : fwdDiff u n = u (n + 1) - u n := by
  rfl

/-- Bridge from `DiscreteCalculus.fwdDiff` to Mathlib's `_root_.fwdDiff (1 : ℕ)`. -/
theorem fwdDiff_eq_root_fwdDiff (u : ℕ → G) (n : ℕ) :
    fwdDiff u n = _root_.fwdDiff (1 : ℕ) u n := by
  rfl

/-- Function-level bridge from `DiscreteCalculus.fwdDiff` to `_root_.fwdDiff (1 : ℕ)`. -/
theorem fwdDiff_eq_root_fwdDiff_fun (u : ℕ → G) :
    fwdDiff u = _root_.fwdDiff (1 : ℕ) u := by
  rfl

/-- Function-level definitional equation for `bwdDiff`. -/
theorem bwdDiff_def (u : ℕ → G) : bwdDiff u = fun n ↦ u n - u (n - 1) := by
  rfl

/-- Pointwise evaluation of `bwdDiff`. -/
@[simp, grind =]
theorem bwdDiff_apply (u : ℕ → G) (n : ℕ) : bwdDiff u n = u n - u (n - 1) := by
  rfl

/-- Backward difference at `0` vanishes identically. -/
@[grind =]
theorem bwdDiff_zero (u : ℕ → G) : bwdDiff u 0 = 0 := by
  simp

/-- Backward difference at a successor index `n + 1`. -/
@[grind =]
theorem bwdDiff_succ (u : ℕ → G) (n : ℕ) : bwdDiff u (n + 1) = u (n + 1) - u n := by
  simp

/-- For `1 ≤ n`, the backward difference at `n` equals the forward difference at `n - 1`. -/
theorem bwdDiff_eq_fwdDiff_sub_one (u : ℕ → G) {n : ℕ} (hn : 1 ≤ n) :
    bwdDiff u n = fwdDiff u (n - 1) := by
  rw [bwdDiff_apply, fwdDiff_apply, Nat.sub_add_cancel hn]

/-- Forward difference of the zero sequence is zero. -/
@[simp]
theorem fwdDiff_zero : fwdDiff (0 : ℕ → G) = 0 := by
  ext n
  simp

/-- Forward difference of a constant sequence is zero. -/
@[simp]
theorem fwdDiff_const (c : G) : fwdDiff (fun _ ↦ c) = 0 := by
  ext n
  simp

/-- Additivity of `fwdDiff`. -/
theorem fwdDiff_add (u v : ℕ → G) : fwdDiff (u + v) = fwdDiff u + fwdDiff v := by
  ext n
  simp only [fwdDiff_apply, Pi.add_apply]
  abel

/-- Subtraction rule for `fwdDiff`. -/
theorem fwdDiff_sub (u v : ℕ → G) : fwdDiff (u - v) = fwdDiff u - fwdDiff v := by
  ext n
  simp only [fwdDiff_apply, Pi.sub_apply]
  abel

/-- Negation rule for `fwdDiff`. -/
theorem fwdDiff_neg (u : ℕ → G) : fwdDiff (-u) = -fwdDiff u := by
  ext n
  simp only [fwdDiff_apply, Pi.neg_apply]
  abel

/-- Constant scalar multiplication commutes with `fwdDiff`. -/
theorem fwdDiff_const_smul {R : Type*} [Monoid R] [DistribMulAction R G]
    (c : R) (u : ℕ → G) : fwdDiff (c • u) = c • fwdDiff u := by
  ext n
  simp [smul_sub]

/-- Finite-sum linearity of `fwdDiff`. -/
theorem fwdDiff_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℕ → G) :
    fwdDiff (∑ i ∈ s, f i) = ∑ i ∈ s, fwdDiff (f i) := by
  ext n
  simp only [fwdDiff_apply, Finset.sum_apply, Finset.sum_sub_distrib]

/-- Backward difference of the zero sequence is zero. -/
@[simp]
theorem bwdDiff_zero_fun : bwdDiff (0 : ℕ → G) = 0 := by
  ext n
  simp

/-- Backward difference of a constant sequence is zero. -/
@[simp]
theorem bwdDiff_const (c : G) : bwdDiff (fun _ ↦ c) = 0 := by
  ext n
  simp

/-- Additivity of `bwdDiff`. -/
theorem bwdDiff_add (u v : ℕ → G) : bwdDiff (u + v) = bwdDiff u + bwdDiff v := by
  ext n
  simp only [bwdDiff_apply, Pi.add_apply]
  abel

/-- Subtraction rule for `bwdDiff`. -/
theorem bwdDiff_sub (u v : ℕ → G) : bwdDiff (u - v) = bwdDiff u - bwdDiff v := by
  ext n
  simp only [bwdDiff_apply, Pi.sub_apply]
  abel

/-- Negation rule for `bwdDiff`. -/
theorem bwdDiff_neg (u : ℕ → G) : bwdDiff (-u) = -bwdDiff u := by
  ext n
  simp only [bwdDiff_apply, Pi.neg_apply]
  abel

/-- Constant scalar multiplication commutes with `bwdDiff`. -/
theorem bwdDiff_const_smul {R : Type*} [Monoid R] [DistribMulAction R G]
    (c : R) (u : ℕ → G) : bwdDiff (c • u) = c • bwdDiff u := by
  ext n
  simp [smul_sub]

/-- Finite-sum linearity of `bwdDiff`. -/
theorem bwdDiff_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℕ → G) :
    bwdDiff (∑ i ∈ s, f i) = ∑ i ∈ s, bwdDiff (f i) := by
  ext n
  simp only [bwdDiff_apply, Finset.sum_apply, Finset.sum_sub_distrib]

/-- Telescoping sum of forward differences over `Finset.range n`. -/
theorem sum_range_fwdDiff (u : ℕ → G) (n : ℕ) :
    ∑ k ∈ Finset.range n, fwdDiff u k = u n - u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, fwdDiff_apply]
    abel

/-- Telescoping sum of forward differences over `Finset.Ico m n` for `m ≤ n`. -/
theorem sum_Ico_fwdDiff (u : ℕ → G) {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, fwdDiff u k = u n - u m := by
  have hsplit := Finset.sum_range_add_sum_Ico (fwdDiff u) hmn
  rw [sum_range_fwdDiff, sum_range_fwdDiff] at hsplit
  have hsub : ∑ k ∈ Finset.Ico m n, fwdDiff u k = (u n - u 0) - (u m - u 0) :=
    eq_sub_of_add_eq' hsplit
  rw [hsub]
  abel

/-- Telescoping sum of backward differences over `Finset.Icc m n` for `1 ≤ m ≤ n`. -/
theorem sum_Icc_bwdDiff (u : ℕ → G) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n, bwdDiff u k = u n - u (m - 1) := by
  have hbij : ∑ k ∈ Finset.Icc m n, bwdDiff u k =
      ∑ k ∈ Finset.Ico (m - 1) n, fwdDiff u k := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Ico]
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨j + 1, ?_, by omega⟩
      rw [Finset.mem_Icc]
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact bwdDiff_eq_fwdDiff_sub_one u (le_trans hm hk.1)
  rw [hbij]
  exact sum_Ico_fwdDiff u (by omega)

end Differences

/-! ### 2. Discrete Product / Leibniz Rules -/

section ProductRules

variable {R : Type*} [Ring R]

/-- Forward discrete product rule (evaluation of the first factor at `n + 1`). -/
theorem fwdDiff_mul (f g : ℕ → R) (n : ℕ) :
    fwdDiff (f * g) n = f (n + 1) * fwdDiff g n + fwdDiff f n * g n := by
  simp only [fwdDiff_apply, Pi.mul_apply, mul_sub, sub_mul]
  abel

/-- Symmetric forward discrete product rule (evaluation of the second factor at `n + 1`). -/
theorem fwdDiff_mul_symm (f g : ℕ → R) (n : ℕ) :
    fwdDiff (f * g) n = f n * fwdDiff g n + fwdDiff f n * g (n + 1) := by
  simp only [fwdDiff_apply, Pi.mul_apply, mul_sub, sub_mul]
  abel

/-- Backward discrete product rule for `1 ≤ n`. -/
theorem bwdDiff_mul (f g : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    bwdDiff (f * g) n = f n * bwdDiff g n + bwdDiff f n * g (n - 1) := by
  rw [bwdDiff_eq_fwdDiff_sub_one (f * g) hn, fwdDiff_mul,
    Nat.sub_add_cancel hn, bwdDiff_eq_fwdDiff_sub_one g hn, bwdDiff_eq_fwdDiff_sub_one f hn]

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Forward discrete product rule for a module action (scalar evaluated at `n + 1`). -/
theorem fwdDiff_smul (f : ℕ → R) (g : ℕ → M) (n : ℕ) :
    fwdDiff (f • g) n = f (n + 1) • fwdDiff g n + fwdDiff f n • g n := by
  simp only [fwdDiff_apply, Pi.smul_apply', smul_sub, sub_smul]
  abel

/-- Symmetric forward discrete product rule for a module action (vector evaluated at `n + 1`). -/
theorem fwdDiff_smul_symm (f : ℕ → R) (g : ℕ → M) (n : ℕ) :
    fwdDiff (f • g) n = f n • fwdDiff g n + fwdDiff f n • g (n + 1) := by
  simp only [fwdDiff_apply, Pi.smul_apply', smul_sub, sub_smul]
  abel

/-- Backward discrete product rule for a module action with `1 ≤ n`. -/
theorem bwdDiff_smul (f : ℕ → R) (g : ℕ → M) {n : ℕ} (hn : 1 ≤ n) :
    bwdDiff (f • g) n = f n • bwdDiff g n + bwdDiff f n • g (n - 1) := by
  rw [bwdDiff_eq_fwdDiff_sub_one (f • g) hn, fwdDiff_smul,
    Nat.sub_add_cancel hn, bwdDiff_eq_fwdDiff_sub_one g hn, bwdDiff_eq_fwdDiff_sub_one f hn]

end ProductRules

/-! ### 3. Iterated Forward Differences -/

section IteratedDifferences

variable {G : Type*} [AddCommGroup G]

/-- Iterated `DiscreteCalculus.fwdDiff` coincides with iterated `_root_.fwdDiff (1 : ℕ)`. -/
theorem fwdDiff_iterate_eq_root (u : ℕ → G) (k n : ℕ) :
    fwdDiff^[k] u n = (_root_.fwdDiff (1 : ℕ))^[k] u n := by
  rfl

/-- Binomial expansion of the `k`-th iterated forward difference in terms of shifted values. -/
theorem fwdDiff_iterate_eq_sum (u : ℕ → G) (k n : ℕ) :
    fwdDiff^[k] u n =
      ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • u (n + j) := by
  rw [fwdDiff_iterate_eq_root, _root_.fwdDiff_iter_eq_sum_shift (1 : ℕ) u k n]
  simp only [smul_eq_mul, mul_one]

/-- Gregory--Newton expansion expressing a shifted value `u (n + k)` via iterated forward
differences at `n`. -/
theorem shift_eq_sum_fwdDiff_iterate (u : ℕ → G) (k n : ℕ) :
    u (n + k) = ∑ j ∈ Finset.range (k + 1), k.choose j • fwdDiff^[j] u n := by
  have h := _root_.shift_eq_sum_fwdDiff_iter (1 : ℕ) u k n
  simp only [smul_eq_mul, mul_one] at h
  exact h

/-- Additivity of the `k`-th iterated forward difference. -/
theorem fwdDiff_iterate_add (u v : ℕ → G) (k : ℕ) :
    fwdDiff^[k] (u + v) = fwdDiff^[k] u + fwdDiff^[k] v :=
  _root_.fwdDiff_iter_add (1 : ℕ) u v k

/-- Constant scalar multiplication commutes with the `k`-th iterated forward difference. -/
theorem fwdDiff_iterate_const_smul {R : Type*} [Monoid R] [DistribMulAction R G]
    (c : R) (u : ℕ → G) (k : ℕ) :
    fwdDiff^[k] (c • u) = c • fwdDiff^[k] u :=
  _root_.fwdDiff_iter_const_smul (1 : ℕ) c u k

/-- Finite-sum linearity of the `k`-th iterated forward difference. -/
theorem fwdDiff_iterate_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℕ → G) (k : ℕ) :
    fwdDiff^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, fwdDiff^[k] (f i) :=
  _root_.fwdDiff_iter_finsetSum (1 : ℕ) s f k

/-- First forward difference of the monomial `n ↦ (n : R) ^ d` over any ring `R`. -/
private theorem fwdDiff_natCast_pow {R : Type*} [Ring R] (d : ℕ) :
    fwdDiff (fun n : ℕ ↦ (n : R) ^ d) =
      ∑ i ∈ Finset.range d, d.choose i • (fun n : ℕ ↦ (n : R) ^ i) := by
  ext n
  simp only [fwdDiff_apply, Finset.sum_apply, Pi.smul_apply, Nat.cast_add, Nat.cast_one]
  rw [(Commute.one_right (n : R)).add_pow d, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_pow,
    add_sub_cancel_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nsmul_eq_mul']

/-- The `k`-th iterated forward difference annihilates `n ↦ (n : R) ^ d` whenever `d < k`,
valid over any (not necessarily commutative) ring `R`. -/
theorem fwdDiff_iterate_pow_eq_zero_of_lt {R : Type*} [Ring R] {d k : ℕ} (hdk : d < k) :
    fwdDiff^[k] (fun n : ℕ ↦ (n : R) ^ d) = 0 := by
  induction k generalizing d with
  | zero => exact (Nat.not_lt_zero d hdk).elim
  | succ k ih =>
    rw [Function.iterate_succ_apply, fwdDiff_natCast_pow, fwdDiff_iterate_finsetSum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [fwdDiff_iterate_const_smul, ih (by have := Finset.mem_range.1 hi; omega), nsmul_zero]

/-- The `k`-th iterated forward difference of `n ↦ (n : R) ^ k` is the constant sequence `k!`
over any (not necessarily commutative) ring `R`. -/
theorem fwdDiff_iterate_pow_eq_factorial {R : Type*} [Ring R] (k : ℕ) :
    fwdDiff^[k] (fun n : ℕ ↦ (n : R) ^ k) = fun _ ↦ (k.factorial : R) := by
  induction k with
  | zero =>
    ext n
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, fwdDiff_natCast_pow, fwdDiff_iterate_finsetSum,
      Finset.sum_range_succ]
    have hlow : ∑ i ∈ Finset.range k,
        fwdDiff^[k] ((k + 1).choose i • fun n : ℕ ↦ (n : R) ^ i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [fwdDiff_iterate_const_smul,
        fwdDiff_iterate_pow_eq_zero_of_lt (Finset.mem_range.1 hi), nsmul_zero]
    rw [hlow, zero_add, fwdDiff_iterate_const_smul, ih]
    ext n
    simp only [Pi.smul_apply, Nat.choose_succ_self_right, Nat.factorial_succ, Nat.cast_mul,
      nsmul_eq_mul]

end IteratedDifferences

/-! ### 4. Partial Sums and Abel Summation by Parts -/

section AbelSummation

/-- Prefix partial sum `partialSum b n = ∑ k ∈ Finset.range n, b k`. -/
def partialSum {M : Type*} [AddCommMonoid M] (b : ℕ → M) (n : ℕ) : M :=
  ∑ k ∈ Finset.range n, b k

/-- Function-level definitional equation for `partialSum`. -/
theorem partialSum_def {M : Type*} [AddCommMonoid M] (b : ℕ → M) :
    partialSum b = fun n ↦ ∑ k ∈ Finset.range n, b k := by
  rfl

/-- Pointwise evaluation of `partialSum`. -/
theorem partialSum_apply {M : Type*} [AddCommMonoid M] (b : ℕ → M) (n : ℕ) :
    partialSum b n = ∑ k ∈ Finset.range n, b k := by
  rfl

/-- The empty partial sum is zero. -/
@[simp, grind =]
theorem partialSum_zero {M : Type*} [AddCommMonoid M] (b : ℕ → M) :
    partialSum b 0 = 0 := by
  simp [partialSum_apply]

/-- Recurrence relation `partialSum b (n + 1) = partialSum b n + b n`. -/
@[simp, grind =]
theorem partialSum_succ {M : Type*} [AddCommMonoid M] (b : ℕ → M) (n : ℕ) :
    partialSum b (n + 1) = partialSum b n + b n := by
  simp [partialSum_apply, Finset.sum_range_succ]

/-- The forward difference of `partialSum b` recovers `b`. -/
@[grind =]
theorem fwdDiff_partialSum {G : Type*} [AddCommGroup G] (b : ℕ → G) (n : ℕ) :
    fwdDiff (partialSum b) n = b n := by
  simp [fwdDiff_apply, partialSum_succ]

/-- Difference of two partial sums over `Finset.Ico m n`. -/
theorem partialSum_sub_partialSum {G : Type*} [AddCommGroup G]
    (b : ℕ → G) {m n : ℕ} (hmn : m ≤ n) :
    partialSum b n - partialSum b m = ∑ k ∈ Finset.Ico m n, b k := by
  rw [partialSum_apply, partialSum_apply]
  exact (eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico b hmn)).symm

section Bilinear

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- General Abel summation by parts over `Finset.Ico m n` for an arbitrary discrete
antiderivative `B : ℕ → M`. -/
theorem abel_sum_Ico_fwdDiff_smul (a : ℕ → R) (B : ℕ → M) {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, a k • fwdDiff B k =
      a n • B n - a m • B m - ∑ k ∈ Finset.Ico m n, fwdDiff a k • B (k + 1) := by
  have hterm : ∀ k, a k • fwdDiff B k = fwdDiff (a • B) k - fwdDiff a k • B (k + 1) := fun k ↦ by
    have h := fwdDiff_smul_symm a B k
    exact eq_sub_of_add_eq h.symm
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [sum_Ico_fwdDiff (a • B) hmn]
  rfl

/-- Abel summation by parts over `Finset.Ico m n` for a bilinear module action. -/
theorem abel_sum_Ico_smul (a : ℕ → R) (b : ℕ → M) {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, a k • b k =
      a n • (∑ j ∈ Finset.range n, b j) - a m • (∑ j ∈ Finset.range m, b j) -
        ∑ k ∈ Finset.Ico m n, fwdDiff a k • (∑ j ∈ Finset.range (k + 1), b j) := by
  have h := abel_sum_Ico_fwdDiff_smul a (partialSum b) hmn
  simp_rw [fwdDiff_partialSum, partialSum_apply] at h
  exact h

/-- Tail form of Abel summation by parts over `Finset.Ico m n` (`m < n`) that evaluates `a` only
on `{m, ..., n - 1}` and uses tail partial sums starting at `m`. -/
theorem abel_sum_Ico_tail_smul (a : ℕ → R) (b : ℕ → M) {m n : ℕ} (hmn : m < n) :
    ∑ k ∈ Finset.Ico m n, a k • b k =
      a (n - 1) • (∑ j ∈ Finset.Ico m n, b j) -
        ∑ k ∈ Finset.Ico m (n - 1), fwdDiff a k • (∑ j ∈ Finset.Ico m (k + 1), b j) := by
  let B : ℕ → M := fun k ↦ ∑ j ∈ Finset.Ico m k, b j
  have hmn1 : m ≤ n - 1 := Nat.le_sub_one_of_lt hmn
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hfwd : ∀ k ∈ Finset.Ico m (n - 1), fwdDiff B k = b k := fun k hk ↦ by
    have hmk : m ≤ k := (Finset.mem_Ico.1 hk).1
    simp only [fwdDiff_apply, B, Finset.sum_Ico_succ_top hmk, add_sub_cancel_left]
  have hsplit : ∑ k ∈ Finset.Ico m n, a k • b k =
      (∑ k ∈ Finset.Ico m (n - 1), a k • b k) + a (n - 1) • b (n - 1) := by
    conv_lhs => rw [← hn]
    exact Finset.sum_Ico_succ_top hmn1 (fun k ↦ a k • b k)
  have hsum : ∑ k ∈ Finset.Ico m (n - 1), a k • b k =
      a (n - 1) • B (n - 1) - a m • B m -
        ∑ k ∈ Finset.Ico m (n - 1), fwdDiff a k • B (k + 1) := by
    rw [← abel_sum_Ico_fwdDiff_smul a B hmn1]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hfwd k hk]
  have hBm : B m = 0 := by simp [B]
  have hBn : B n = B (n - 1) + b (n - 1) := by
    dsimp only [B]
    conv_lhs => rw [← hn]
    exact Finset.sum_Ico_succ_top hmn1 b
  rw [hsplit, hsum, hBm, smul_zero, sub_zero]
  change a (n - 1) • B (n - 1) - (∑ k ∈ Finset.Ico m (n - 1), fwdDiff a k • B (k + 1)) +
      a (n - 1) • b (n - 1) =
    a (n - 1) • B n - ∑ k ∈ Finset.Ico m (n - 1), fwdDiff a k • B (k + 1)
  rw [hBn, smul_add]
  abel

/-- Abel summation by parts over `Finset.range n` for a bilinear module action. -/
theorem abel_sum_range_smul (a : ℕ → R) (b : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range n, a k • b k =
      a n • (∑ j ∈ Finset.range n, b j) -
        ∑ k ∈ Finset.range n, fwdDiff a k • (∑ j ∈ Finset.range (k + 1), b j) := by
  have h := abel_sum_Ico_smul a b (Nat.zero_le n)
  simpa [Nat.Ico_zero_eq_range] using h

/-- Abel summation by parts over `Finset.range (n + 1)` using only `a 0, ..., a n`. -/
theorem abel_sum_range_succ_smul (a : ℕ → R) (b : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), a k • b k =
      a n • (∑ j ∈ Finset.range (n + 1), b j) -
        ∑ k ∈ Finset.range n, fwdDiff a k • (∑ j ∈ Finset.range (k + 1), b j) := by
  have h := abel_sum_Ico_tail_smul a b (Nat.succ_pos n)
  simpa [Nat.Ico_zero_eq_range] using h

end Bilinear

section RingVersion

variable {R : Type*} [Ring R]

/-- Abel summation by parts over `Finset.Ico m n` in a ring `R`. -/
theorem abel_sum_Ico (a b : ℕ → R) {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, a k * b k =
      a n * (∑ j ∈ Finset.range n, b j) - a m * (∑ j ∈ Finset.range m, b j) -
        ∑ k ∈ Finset.Ico m n, fwdDiff a k * (∑ j ∈ Finset.range (k + 1), b j) :=
  abel_sum_Ico_smul a b hmn

/-- Tail form of Abel summation by parts over `Finset.Ico m n` (`m < n`) in a ring `R`. -/
theorem abel_sum_Ico_tail (a b : ℕ → R) {m n : ℕ} (hmn : m < n) :
    ∑ k ∈ Finset.Ico m n, a k * b k =
      a (n - 1) * (∑ j ∈ Finset.Ico m n, b j) -
        ∑ k ∈ Finset.Ico m (n - 1), fwdDiff a k * (∑ j ∈ Finset.Ico m (k + 1), b j) :=
  abel_sum_Ico_tail_smul a b hmn

/-- Abel summation by parts over `Finset.range n` in a ring `R`. -/
theorem abel_sum_range (a b : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range n, a k * b k =
      a n * (∑ j ∈ Finset.range n, b j) -
        ∑ k ∈ Finset.range n, fwdDiff a k * (∑ j ∈ Finset.range (k + 1), b j) :=
  abel_sum_range_smul a b n

/-- Abel summation by parts over `Finset.range (n + 1)` in a ring `R` using only
`a 0, ..., a n`. -/
theorem abel_sum_range_succ (a b : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), a k * b k =
      a n * (∑ j ∈ Finset.range (n + 1), b j) -
        ∑ k ∈ Finset.range n, fwdDiff a k * (∑ j ∈ Finset.range (k + 1), b j) :=
  abel_sum_range_succ_smul a b n

end RingVersion

end AbelSummation

/-! ### 5. Abel's Inequality for Monotone Weights -/

section AbelInequality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- General Abel inequality for a signed antitone real weight sequence `a : ℕ → ℝ` over a
nonempty block `Finset.Ico m n` (`m < n`). -/
theorem abel_inequality_antitone {a : ℕ → ℝ} {b : ℕ → E}
    (ha : Antitone a) {m n : ℕ} (hmn : m < n) {M : ℝ}
    (hb : ∀ k ∈ Finset.Icc m n, ‖∑ j ∈ Finset.Ico m k, b j‖ ≤ M) :
    ‖∑ k ∈ Finset.Ico m n, a k • b k‖ ≤ (|a (n - 1)| + (a m - a (n - 1))) * M := by
  rw [abel_sum_Ico_tail_smul a b hmn]
  have h1 : ‖a (n - 1) • (∑ j ∈ Finset.Ico m n, b j) -
      ∑ k ∈ Finset.Ico m (n - 1), fwdDiff a k • (∑ j ∈ Finset.Ico m (k + 1), b j)‖ ≤
      ‖a (n - 1) • (∑ j ∈ Finset.Ico m n, b j)‖ +
        ‖∑ k ∈ Finset.Ico m (n - 1), fwdDiff a k • (∑ j ∈ Finset.Ico m (k + 1), b j)‖ :=
    norm_sub_le _ _
  have h2 : ‖a (n - 1) • (∑ j ∈ Finset.Ico m n, b j)‖ ≤ |a (n - 1)| * M := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb n (Finset.mem_Icc.2 ⟨le_of_lt hmn, le_rfl⟩)) (abs_nonneg _)
  have h3 : ‖∑ k ∈ Finset.Ico m (n - 1), fwdDiff a k • (∑ j ∈ Finset.Ico m (k + 1), b j)‖ ≤
      ∑ k ∈ Finset.Ico m (n - 1), (a k - a (k + 1)) * M := by
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hdiff : fwdDiff a k ≤ 0 := by
      rw [fwdDiff_apply]
      exact sub_nonpos.2 (ha (Nat.le_succ k))
    have habs : |fwdDiff a k| = a k - a (k + 1) := by
      rw [abs_of_nonpos hdiff, fwdDiff_apply, neg_sub]
    rw [habs]
    have hk_mem : k + 1 ∈ Finset.Icc m n := by
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_Icc]
      omega
    exact mul_le_mul_of_nonneg_left (hb (k + 1) hk_mem) (sub_nonneg.2 (ha (Nat.le_succ k)))
  have htele : ∑ k ∈ Finset.Ico m (n - 1), (a k - a (k + 1)) = a m - a (n - 1) := by
    have hneg : ∀ k, a k - a (k + 1) = -fwdDiff a k := fun k ↦ by
      rw [fwdDiff_apply, neg_sub]
    simp_rw [hneg, Finset.sum_neg_distrib]
    rw [sum_Ico_fwdDiff a (Nat.le_sub_one_of_lt hmn), neg_sub]
  calc
    ‖a (n - 1) • (∑ j ∈ Finset.Ico m n, b j) -
        ∑ k ∈ Finset.Ico m (n - 1), fwdDiff a k • (∑ j ∈ Finset.Ico m (k + 1), b j)‖
      ≤ |a (n - 1)| * M + ∑ k ∈ Finset.Ico m (n - 1), (a k - a (k + 1)) * M := add_le_add h2 h3
        |>.trans' h1
    _ = |a (n - 1)| * M + (∑ k ∈ Finset.Ico m (n - 1), (a k - a (k + 1))) * M := by
        rw [Finset.sum_mul]
    _ = (|a (n - 1)| + (a m - a (n - 1))) * M := by
        rw [htele, add_mul]

/-- General Abel inequality for a signed monotone real weight sequence `a : ℕ → ℝ` over a
nonempty block `Finset.Ico m n` (`m < n`). -/
theorem abel_inequality_monotone {a : ℕ → ℝ} {b : ℕ → E}
    (ha : Monotone a) {m n : ℕ} (hmn : m < n) {M : ℝ}
    (hb : ∀ k ∈ Finset.Icc m n, ‖∑ j ∈ Finset.Ico m k, b j‖ ≤ M) :
    ‖∑ k ∈ Finset.Ico m n, a k • b k‖ ≤ (|a (n - 1)| + (a (n - 1) - a m)) * M := by
  have hneg_anti : Antitone (-a) := fun i j hij ↦ neg_le_neg (ha hij)
  have h := abel_inequality_antitone hneg_anti hmn hb
  have hsum_neg : ∑ k ∈ Finset.Ico m n, (-a) k • b k = -(∑ k ∈ Finset.Ico m n, a k • b k) := by
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  rw [hsum_neg, norm_neg] at h
  simpa only [Pi.neg_apply, abs_neg, neg_sub_neg] using h

/-- Abel's inequality for nonnegative antitone weights: if `a` is antitone and nonnegative and
the tail partial sums `∑ j ∈ Finset.Ico m k, b j` are bounded by `M` for `m ≤ k ≤ n`, then
`‖∑ k ∈ Finset.Ico m n, a k • b k‖ ≤ a m * M`. -/
theorem dirichlet_bounded_partial_sum {a : ℕ → ℝ} {b : ℕ → E}
    (ha : Antitone a) (ha0 : ∀ k, 0 ≤ a k) {m n : ℕ} (hmn : m ≤ n) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ k ∈ Finset.Icc m n, ‖∑ j ∈ Finset.Ico m k, b j‖ ≤ M) :
    ‖∑ k ∈ Finset.Ico m n, a k • b k‖ ≤ a m * M := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · simp only [Finset.Ico_self, Finset.sum_empty, norm_zero]
    exact mul_nonneg (ha0 m) hM
  · have h := abel_inequality_antitone ha hlt hb
    rw [abs_of_nonneg (ha0 (n - 1)), add_sub_cancel] at h
    exact h

/-- Corollary of Abel's inequality under a uniform bound on prefix partial sums
`‖∑ j ∈ Finset.range k, b j‖ ≤ M`. -/
theorem dirichlet_bounded_partial_sum_of_range {a : ℕ → ℝ} {b : ℕ → E}
    (ha : Antitone a) (ha0 : ∀ k, 0 ≤ a k) {m n : ℕ} (hmn : m ≤ n) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ k, ‖∑ j ∈ Finset.range k, b j‖ ≤ M) :
    ‖∑ k ∈ Finset.Ico m n, a k • b k‖ ≤ 2 * a m * M := by
  have htail : ∀ k ∈ Finset.Icc m n, ‖∑ j ∈ Finset.Ico m k, b j‖ ≤ 2 * M := fun k hk ↦ by
    have hmk : m ≤ k := (Finset.mem_Icc.1 hk).1
    rw [← partialSum_sub_partialSum b hmk]
    calc
      ‖partialSum b k - partialSum b m‖ ≤ ‖partialSum b k‖ + ‖partialSum b m‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hb k) (hb m)
      _ = 2 * M := by ring
  have h := dirichlet_bounded_partial_sum ha ha0 hmn (by linarith) htail
  linarith

end AbelInequality

/-! ### 6. Dirichlet and Abel Convergence Criteria in Banach Spaces -/

section ConvergenceTests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An antitone real sequence converging to `0` is everywhere nonnegative. -/
private theorem antitone_nonneg_of_tendsto_zero {a : ℕ → ℝ}
    (ha : Antitone a) (ha_lim : Tendsto a atTop (𝓝 0)) (k : ℕ) : 0 ≤ a k := by
  refine le_of_tendsto_of_tendsto ha_lim tendsto_const_nhds ?_
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  exact ha hn

/-- Dirichlet's test (Cauchy criterion): if `a : ℕ → ℝ` is antitone with limit `0` and the
partial sums of `b : ℕ → E` are uniformly bounded in norm, then the partial sums
`n ↦ ∑ k ∈ Finset.range n, a k • b k` form a Cauchy sequence. -/
theorem dirichlet_test_cauchySeq {a : ℕ → ℝ} {b : ℕ → E}
    (ha : Antitone a) (ha_lim : Tendsto a atTop (𝓝 0))
    (hb : ∃ M : ℝ, ∀ n, ‖∑ k ∈ Finset.range n, b k‖ ≤ M) :
    CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, a k • b k) := by
  have ha0 : ∀ k, 0 ≤ a k := antitone_nonneg_of_tendsto_zero ha ha_lim
  rcases hb with ⟨M, hM⟩
  set M' : ℝ := max M 0
  have hM'0 : 0 ≤ M' := le_max_right M 0
  have hM' : ∀ n, ‖∑ k ∈ Finset.range n, b k‖ ≤ M' := fun n ↦ le_trans (hM n) (le_max_left M 0)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hden : 0 < 2 * M' + 1 := by linarith
  have hδ : 0 < ε / (2 * M' + 1) := div_pos hε hden
  rw [Metric.tendsto_atTop] at ha_lim
  rcases ha_lim (ε / (2 * M' + 1)) hδ with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hbound : ∀ p q, N ≤ p → p ≤ q →
      dist (∑ k ∈ Finset.range p, a k • b k) (∑ k ∈ Finset.range q, a k • b k) < ε := by
    intro p q hp hpq
    rw [dist_comm, dist_eq_norm]
    have hsub : (∑ k ∈ Finset.range q, a k • b k) - (∑ k ∈ Finset.range p, a k • b k) =
        ∑ k ∈ Finset.Ico p q, a k • b k :=
      partialSum_sub_partialSum (fun k ↦ a k • b k) hpq
    rw [hsub]
    have h1 : ‖∑ k ∈ Finset.Ico p q, a k • b k‖ ≤ 2 * a p * M' :=
      dirichlet_bounded_partial_sum_of_range ha ha0 hpq hM'0 hM'
    have h2 : a p ≤ a N := ha hp
    have h3 : a N < ε / (2 * M' + 1) := by
      have hN' := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 N)] at hN'
      exact hN'
    have h4 : (2 * M' + 1) * a N < ε := by
      have := mul_lt_mul_of_pos_left h3 hden
      rwa [mul_div_cancel₀ _ (ne_of_gt hden)] at this
    have h5 : 2 * a p * M' ≤ 2 * a N * M' := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2))
        hM'0
      exact this
    nlinarith [ha0 N]
  rcases le_total m n with hmn | hnm
  · exact hbound m n hm hmn
  · rw [dist_comm]
    exact hbound n m hn hnm

omit [NormedSpace ℝ E] in
/-- A convergent sequence in a normed additive group is uniformly bounded in norm. -/
private theorem exists_norm_bound_of_tendsto {u : ℕ → E} {L : E}
    (hu : Tendsto u atTop (𝓝 L)) : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M := by
  rw [Metric.tendsto_atTop] at hu
  rcases hu 1 zero_lt_one with ⟨N, hN⟩
  let s : Finset ℝ := (Finset.range (N + 1)).image (fun k ↦ ‖u k‖)
  have hs : s.Nonempty :=
    Finset.image_nonempty.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
  refine ⟨max (‖L‖ + 1) (s.sup' hs id), fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · refine le_trans ?_ (le_max_right _ _)
    have hmem : ‖u n‖ ∈ s := Finset.mem_image.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_of_le hn), rfl⟩
    exact Finset.le_sup' id hmem
  · refine le_trans ?_ (le_max_left _ _)
    have hlt := hN n (by omega)
    rw [dist_eq_norm] at hlt
    have htri : ‖u n‖ ≤ ‖u n - L‖ + ‖L‖ := by
      simpa [sub_add_cancel] using norm_add_le (u n - L) L
    linarith

variable [CompleteSpace E]

/-- Dirichlet's convergence test in a real Banach space: if `a : ℕ → ℝ` is antitone with
`a n → 0` and the partial sums `∑ k ∈ Finset.range n, b k` are uniformly bounded in norm,
then the weighted partial sums `∑ k ∈ Finset.range n, a k • b k` converge to a limit in `E`. -/
theorem dirichlet_test_tendsto {a : ℕ → ℝ} {b : ℕ → E}
    (ha : Antitone a) (ha_lim : Tendsto a atTop (𝓝 0))
    (hb : ∃ M : ℝ, ∀ n, ‖∑ k ∈ Finset.range n, b k‖ ≤ M) :
    ∃ L : E, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k • b k) atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete (dirichlet_test_cauchySeq ha ha_lim hb)

/-- Abel's convergence test (antitone weights) in a real Banach space: if `a : ℕ → ℝ` is
antitone and bounded below and `∑ k ∈ Finset.range n, b k → L`, then the weighted partial
sums `∑ k ∈ Finset.range n, a k • b k` converge to a limit in `E`. -/
theorem abel_test_tendsto_of_antitone {a : ℕ → ℝ} {b : ℕ → E}
    (ha : Antitone a) (ha_bdd : BddBelow (Set.range a)) {L : E}
    (hb : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, b k) atTop (𝓝 L)) :
    ∃ S : E, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k • b k) atTop (𝓝 S) := by
  set c : ℝ := ⨅ n, a n
  have ha_c : Tendsto a atTop (𝓝 c) := tendsto_atTop_ciInf ha ha_bdd
  let a' : ℕ → ℝ := fun k ↦ a k - c
  have ha'_anti : Antitone a' := fun i j hij ↦ sub_le_sub_right (ha hij) c
  have ha'_lim : Tendsto a' atTop (𝓝 0) := by
    simpa only [a', sub_self] using ha_c.sub (tendsto_const_nhds (x := c))
  have hb_bdd : ∃ M : ℝ, ∀ n, ‖∑ k ∈ Finset.range n, b k‖ ≤ M :=
    exists_norm_bound_of_tendsto hb
  rcases dirichlet_test_tendsto ha'_anti ha'_lim hb_bdd with ⟨S', hS'⟩
  refine ⟨S' + c • L, ?_⟩
  have heq : (fun n ↦ ∑ k ∈ Finset.range n, a k • b k) =
      fun n ↦ (∑ k ∈ Finset.range n, a' k • b k) + c • (∑ k ∈ Finset.range n, b k) := by
    ext n
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [a', sub_smul, sub_add_cancel]
  rw [heq]
  exact hS'.add (hb.const_smul c)

/-- Abel's convergence test (monotone weights) in a real Banach space: if `a : ℕ → ℝ` is
monotone and bounded above and `∑ k ∈ Finset.range n, b k → L`, then the weighted partial
sums `∑ k ∈ Finset.range n, a k • b k` converge to a limit in `E`. -/
theorem abel_test_tendsto_of_monotone {a : ℕ → ℝ} {b : ℕ → E}
    (ha : Monotone a) (ha_bdd : BddAbove (Set.range a)) {L : E}
    (hb : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, b k) atTop (𝓝 L)) :
    ∃ S : E, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k • b k) atTop (𝓝 S) := by
  have hneg_anti : Antitone (-a) := fun i j hij ↦ neg_le_neg (ha hij)
  have hneg_bdd : BddBelow (Set.range (-a)) := by
    rcases ha_bdd with ⟨U, hU⟩
    refine ⟨-U, ?_⟩
    rintro y ⟨n, rfl⟩
    exact neg_le_neg (hU ⟨n, rfl⟩)
  rcases abel_test_tendsto_of_antitone hneg_anti hneg_bdd hb with ⟨S', hS'⟩
  refine ⟨-S', ?_⟩
  have heq : (fun n ↦ ∑ k ∈ Finset.range n, a k • b k) =
      fun n ↦ -(∑ k ∈ Finset.range n, (-a) k • b k) := by
    ext n
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, neg_neg]
  rw [heq]
  exact hS'.neg

end ConvergenceTests

/-! ### 7. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Partial sums of the alternating sign sequence `k ↦ (-1 : ℝ) ^ k` are bounded in norm by `1`. -/
private theorem norm_sum_range_neg_one_pow_le (n : ℕ) :
    ‖∑ k ∈ Finset.range n, (-1 : ℝ) ^ k‖ ≤ 1 := by
  have hval : ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k = if Even n then 0 else 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hn : Even n
      · have hnot : ¬ Even (n + 1) := by
          rcases hn with ⟨m, rfl⟩
          intro ⟨r, hr⟩
          omega
        simp [hn, hnot, hn.neg_one_pow]
      · have hev : Even (n + 1) := by
          rcases Nat.even_or_odd n with h | ⟨m, rfl⟩
          · exact (hn h).elim
          · exact ⟨m + 1, by omega⟩
        have hodd : Odd n := Nat.not_even_iff_odd.1 hn
        simp [hn, hev, hodd.neg_one_pow]
  rw [hval]
  split_ifs <;> norm_num

/-- Non-vacuity witness for Dirichlet's test: the partial sums of the alternating harmonic
series `∑ k < n, (k + 1)⁻¹ * (-1) ^ k` converge to a real limit. -/
theorem alternating_harmonic_tendsto :
    ∃ L : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ((k + 1 : ℝ)⁻¹) * (-1 : ℝ) ^ k)
      atTop (𝓝 L) := by
  have ha : Antitone (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) := by
    intro i j hij
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hle : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    exact inv_anti₀ hi hle
  have ha_lim : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hb : ∃ M : ℝ, ∀ n, ‖∑ k ∈ Finset.range n, (-1 : ℝ) ^ k‖ ≤ M :=
    ⟨1, norm_sum_range_neg_one_pow_le⟩
  simpa only [smul_eq_mul] using dirichlet_test_tendsto ha ha_lim hb

/-- Concrete non-vacuity witness for iterated forward differences: the third forward difference
of `n ↦ (n : ℤ) ^ 3` at `0` equals `6 = 3!`. -/
theorem fwdDiff_iterate_cube_witness :
    fwdDiff^[3] (fun n : ℕ ↦ (n : ℤ) ^ 3) 0 = 6 := by
  have h := congr_fun (fwdDiff_iterate_pow_eq_factorial (R := ℤ) 3) 0
  rw [h]
  rfl

/-- Concrete non-vacuity witness for `abel_sum_range` on `a k = (k + 1 : ℤ)` and
`b k = (-1 : ℤ) ^ k` at `n = 5`, verifying both sides equal `3`. -/
theorem abel_sum_range_witness :
    (∑ k ∈ Finset.range 5, ((k + 1 : ℤ) * (-1 : ℤ) ^ k) = 3) ∧
      ((5 + 1 : ℤ) * (∑ j ∈ Finset.range 5, (-1 : ℤ) ^ j) -
        ∑ k ∈ Finset.range 5,
          fwdDiff (fun m : ℕ ↦ (m + 1 : ℤ)) k * (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j) =
        3) := by
  have habel := abel_sum_range (fun m : ℕ ↦ (m + 1 : ℤ)) (fun m : ℕ ↦ (-1 : ℤ) ^ m) 5
  simp only [Nat.cast_ofNat] at habel
  have hlhs : ∑ k ∈ Finset.range 5, ((k + 1 : ℤ) * (-1 : ℤ) ^ k) = 3 := by
    decide
  exact ⟨hlhs, by rw [← habel]; exact hlhs⟩

end Witnesses

end DiscreteCalculus
