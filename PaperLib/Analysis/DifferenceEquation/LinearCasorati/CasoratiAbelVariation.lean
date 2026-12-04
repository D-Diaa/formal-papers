/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteDifference.DiscreteCalculus.AbelSummation
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Falling-Power Finite Calculus, Casorati–Abel Determinants, and Discrete Variation of Constants

This module develops the foundational falling-power finite-difference calculus and linear
nonautonomous difference-equation theory on `ℕ`, proved completely under standard Lean axioms and
built on Mathlib's canonical `fwdDiff` (`Mathlib.Algebra.Group.ForwardDiff`) and
`PaperLib.NumericalAnalysis.FiniteDifference.DiscreteCalculus.AbelSummation`:

1. **Falling factorial powers and Abel summation**:
   `PaperLib.Analysis.DifferenceCalculus.fallingPower` over an arbitrary ring `R`, its exact
   connection with `Nat.descFactorial`, the forward-difference power rule with respect to canonical
   `PaperLib.Analysis.DifferenceCalculus.forwardDiff` (`_root_.fwdDiff (1 : ℕ)`), iterated forward
   differences, closed-form finite summation, and ring-valued Abel summation by parts
   `PaperLib.Analysis.DifferenceCalculus.summationByParts_abel`.
2. **First-order nonautonomous matrix difference systems**:
   `x(n + 1) = A(n) x(n) + b(n)`, the state-transition cocycle
   `PaperLib.Analysis.DifferenceCalculus.stateTransition`, its cocycle and determinant product
   laws, fundamental matrix solutions, and the exact discrete variation-of-constants formula
   `PaperLib.Analysis.DifferenceCalculus.discreteVariationOfConstants_eq`.
3. **Order-`k` scalar linear difference equations and Casoratians**: companion-matrix reduction
   `PaperLib.Analysis.DifferenceCalculus.companionMatrix`, the Casoratian matrix
   `PaperLib.Analysis.DifferenceCalculus.casoratianMatrix` and determinant
   `PaperLib.Analysis.DifferenceCalculus.casoratian`, the Abel–Liouville step and product
   identities `PaperLib.Analysis.DifferenceCalculus.liouvilleAbel_casoratian_prod`, the
   linear-independence criterion for homogeneous solution families, and scalar variation of
   constants.
4. **Non-vacuity witnesses**: explicit verified order-`2` constant-coefficient,
   variable-coefficient, and forced matrix-system examples.
-/

public section

open scoped BigOperators Matrix
open Finset

namespace PaperLib.Analysis.DifferenceCalculus

/-! ### Canonical unit-step forward difference, falling factorial powers, and Abel summation -/

section FallingPower

/-- Unit-step forward difference on `ℕ`, defined as Mathlib's canonical `_root_.fwdDiff (1 : ℕ)`. -/
abbrev forwardDiff {G : Type*} [AddCommGroup G] (f : ℕ → G) : ℕ → G :=
  _root_.fwdDiff (1 : ℕ) f

/-- Falling factorial power `x^{\underline{k}} = x (x - 1) ⋯ (x - k + 1)` over a ring `R`. -/
def fallingPower {R : Type*} [Ring R] (x : R) : ℕ → R
  | 0 => 1
  | k + 1 => fallingPower x k * (x - (k : R))

@[simp]
theorem fallingPower_zero {R : Type*} [Ring R] (x : R) :
    fallingPower x 0 = 1 :=
  (rfl)

@[simp]
theorem fallingPower_succ {R : Type*} [Ring R] (x : R) (k : ℕ) :
    fallingPower x (k + 1) = fallingPower x k * (x - (k : R)) :=
  (rfl)

theorem fallingPower_one {R : Type*} [Ring R] (x : R) :
    fallingPower x 1 = x := by
  simp [fallingPower_succ]

theorem fallingPower_two {R : Type*} [Ring R] (x : R) :
    fallingPower x 2 = x * (x - 1) := by
  simp [fallingPower_succ]

/-- Product representation `x^{\underline{k}} = ∏_{j=0}^{k-1} (x - j)` over a commutative ring. -/
theorem fallingPower_eq_prod {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    fallingPower x k = ∏ j ∈ range k, (x - (j : R)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [fallingPower_succ, prod_range_succ, ih]

/-- Shift factor identity `(x + 1)^{\underline{k+1}} = (x + 1) · x^{\underline{k}}`. -/
theorem fallingPower_add_one_succ {R : Type*} [Ring R] (x : R) (k : ℕ) :
    fallingPower (x + 1) (k + 1) = (x + 1) * fallingPower x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fallingPower_succ, ih, fallingPower_succ, mul_assoc]
    congr 2
    push_cast
    abel

private theorem commute_self_fallingPower {R : Type*} [Ring R] (x : R) (m : ℕ) :
    x * fallingPower x m = fallingPower x m * x := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [fallingPower_succ, ← mul_assoc, ihm, mul_assoc, mul_assoc]
    congr 1
    rw [mul_sub, sub_mul, (Nat.cast_commute m x).eq]

/-- Ring-level finite-difference power rule:
`(x + 1)^{\underline{k+1}} - x^{\underline{k+1}} = (k + 1) · x^{\underline{k}}`. -/
theorem fallingPower_add_one_sub {R : Type*} [Ring R] (x : R) (k : ℕ) :
    fallingPower (x + 1) (k + 1) - fallingPower x (k + 1) =
      ((k + 1 : ℕ) : R) * fallingPower x k := by
  rw [fallingPower_add_one_succ, fallingPower_succ]
  have hcomm : fallingPower x k * (x - (k : R)) = (x - (k : R)) * fallingPower x k := by
    rw [mul_sub, sub_mul, commute_self_fallingPower x k, (Nat.cast_commute k (fallingPower x k)).eq]
  rw [hcomm, ← sub_mul]
  congr 1
  push_cast
  abel

/-- Forward difference of a shifted falling factorial power sequence. -/
theorem forwardDiff_fallingPower_shift {R : Type*} [Ring R] (x₀ : R) (k n : ℕ) :
    forwardDiff (fun m : ℕ ↦ fallingPower ((m : R) + x₀) (k + 1)) n =
      ((k + 1 : ℕ) : R) * fallingPower ((n : R) + x₀) k := by
  change fallingPower (((n + 1 : ℕ) : R) + x₀) (k + 1) - fallingPower ((n : R) + x₀) (k + 1) = _
  have h : ((n + 1 : ℕ) : R) + x₀ = ((n : R) + x₀) + 1 := by push_cast; abel
  rw [h, fallingPower_add_one_sub]

/-- Forward difference of the falling factorial power `n ↦ n^{\underline{k+1}}`. -/
theorem forwardDiff_fallingPower {R : Type*} [Ring R] (k n : ℕ) :
    forwardDiff (fun m : ℕ ↦ fallingPower (m : R) (k + 1)) n =
      ((k + 1 : ℕ) : R) * fallingPower (n : R) k := by
  simpa using forwardDiff_fallingPower_shift (R := R) 0 k n

/-- On natural-number arguments, `fallingPower (n : R) k` coincides with
`(n.descFactorial k : R)`. -/
theorem fallingPower_natCast_eq_descFactorial {R : Type*} [Ring R] (n k : ℕ) :
    fallingPower (n : R) k = (n.descFactorial k : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fallingPower_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases hkn : k ≤ n
    · rw [Nat.cast_sub hkn, (Nat.cast_commute (n.descFactorial k) ((n : R) - (k : R))).eq]
    · have hlt : n < k := Nat.lt_of_not_ge hkn
      have hzero : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      simp [hzero]

/-- Exact finite-calculus summation formula for falling factorial powers (ring form):
`(k + 1) ∑_{j=m}^{n-1} j^{\underline{k}} = n^{\underline{k+1}} - m^{\underline{k+1}}`. -/
theorem mul_sum_Ico_fallingPower {R : Type*} [Ring R] (k : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    ((k + 1 : ℕ) : R) * ∑ j ∈ Ico m n, fallingPower (j : R) k =
      fallingPower (n : R) (k + 1) - fallingPower (m : R) (k + 1) := by
  rw [mul_sum]
  have hcongr :
      ∑ j ∈ Ico m n, ((k + 1 : ℕ) : R) * fallingPower (j : R) k =
        ∑ j ∈ Ico m n, DiscreteCalculus.fwdDiff (fun r : ℕ ↦ fallingPower (r : R) (k + 1)) j :=
    sum_congr rfl fun j _ ↦ by
      rw [DiscreteCalculus.fwdDiff_eq_root_fwdDiff]
      exact (forwardDiff_fallingPower k j).symm
  rw [hcongr, DiscreteCalculus.sum_Ico_fwdDiff _ hmn]

/-- Exact finite-calculus summation formula for falling factorial powers over a field. -/
theorem sum_Ico_fallingPower {K : Type*} [Field K] (k : ℕ)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) {m n : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Ico m n, fallingPower (j : K) k =
      (fallingPower (n : K) (k + 1) - fallingPower (m : K) (k + 1)) / ((k + 1 : ℕ) : K) := by
  rw [eq_div_iff hk, mul_comm]
  exact mul_sum_Ico_fallingPower k hmn

/-- Iterated forward difference of `n ↦ n^{\underline{k}}` of order `m ≤ k`. -/
theorem iterForwardDiff_fallingPower_of_le {R : Type*} [Ring R] {m k : ℕ} (hmk : m ≤ k) (n : ℕ) :
    forwardDiff^[m] (fun r : ℕ ↦ fallingPower (r : R) k) n =
      (k.descFactorial m : R) * fallingPower (n : R) (k - m) := by
  induction m generalizing k n with
  | zero => simp
  | succ m ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hmk)
    have hmk' : m ≤ k' := Nat.succ_le_succ_iff.mp hmk
    rw [Function.iterate_succ_apply]
    have hfun : forwardDiff (fun r : ℕ ↦ fallingPower (r : R) (k' + 1)) =
        ((k' + 1 : ℕ) : R) • (fun r : ℕ ↦ fallingPower (r : R) k') := by
      ext r; exact forwardDiff_fallingPower k' r
    rw [hfun, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul, ih hmk' n, ← mul_assoc]
    have hsub : k' + 1 - (m + 1) = k' - m := by omega
    rw [hsub]
    congr 1
    rw [← Nat.cast_mul, Nat.succ_descFactorial_succ]

/-- The `k`-th iterated forward difference of `n ↦ n^{\underline{k}}` is `k!`. -/
theorem iterForwardDiff_fallingPower_self {R : Type*} [Ring R] (k n : ℕ) :
    forwardDiff^[k] (fun r : ℕ ↦ fallingPower (r : R) k) n = (k.factorial : R) := by
  rw [iterForwardDiff_fallingPower_of_le le_rfl n]
  simp [Nat.descFactorial_self]

/-- Every forward difference of order `m > k` annihilates `n ↦ n^{\underline{k}}`. -/
theorem iterForwardDiff_fallingPower_of_gt {R : Type*} [Ring R] {m k : ℕ} (hkm : k < m) (n : ℕ) :
    forwardDiff^[m] (fun r : ℕ ↦ fallingPower (r : R) k) n = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkm)
  clear hkm
  induction r generalizing n with
  | zero =>
    rw [Nat.add_zero, Function.iterate_succ_apply']
    change forwardDiff^[k] (fun r : ℕ ↦ fallingPower (r : R) k) (n + 1) -
      forwardDiff^[k] (fun r : ℕ ↦ fallingPower (r : R) k) n = 0
    rw [iterForwardDiff_fallingPower_self, iterForwardDiff_fallingPower_self, sub_self]
  | succ r ih =>
    have hsucc : k + 1 + (r + 1) = (k + 1 + r) + 1 := by omega
    rw [hsucc, Function.iterate_succ_apply']
    change forwardDiff^[k + 1 + r] (fun r : ℕ ↦ fallingPower (r : R) k) (n + 1) -
      forwardDiff^[k + 1 + r] (fun r : ℕ ↦ fallingPower (r : R) k) n = 0
    rw [ih (n + 1), ih n, sub_self]

/-- **Abel's summation by parts** on `Finset.Ico` (ring form with Mathlib's `fwdDiff`):
`∑_{k=m}^{n-1} f(k) Δg(k) = f(n) g(n) - f(m) g(m) - ∑_{k=m}^{n-1} Δf(k) g(k + 1)`. -/
theorem summationByParts_abel {R : Type*} [Ring R] (f g : ℕ → R)
    {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Ico m n, f k * forwardDiff g k =
      f n * g n - f m * g m - ∑ k ∈ Ico m n, forwardDiff f k * g (k + 1) := by
  simpa [forwardDiff, _root_.fwdDiff, smul_eq_mul, DiscreteCalculus.fwdDiff_apply] using
    DiscreteCalculus.abel_sum_Ico_fwdDiff_smul f g hmn

end FallingPower

/-! ### Nonautonomous matrix systems, state-transition cocycle, and variation of constants -/

section MatrixSystems

variable {ι R : Type*} [Fintype ι]

/-- Solution predicate for the first-order nonautonomous linear difference system
`x(n + 1) = A(n) x(n) + b(n)`. -/
def IsLinearDiffSystemSol [Ring R] (A : ℕ → Matrix ι ι R) (b : ℕ → ι → R)
    (x : ℕ → ι → R) : Prop :=
  ∀ n : ℕ, x (n + 1) = A n *ᵥ x n + b n

theorem isLinearDiffSystemSol_def [Ring R] (A : ℕ → Matrix ι ι R) (b : ℕ → ι → R)
    (x : ℕ → ι → R) :
    IsLinearDiffSystemSol A b x = ∀ n : ℕ, x (n + 1) = A n *ᵥ x n + b n :=
  (rfl)

theorem isLinearDiffSystemSol_iff [Ring R] {A : ℕ → Matrix ι ι R} {b : ℕ → ι → R}
    {x : ℕ → ι → R} :
    IsLinearDiffSystemSol A b x ↔ ∀ n : ℕ, x (n + 1) = A n *ᵥ x n + b n :=
  Iff.rfl

/-- Fundamental matrix predicate `X(n + 1) = A(n) X(n)` for a homogeneous matrix system. -/
def IsFundamentalMatrix [Ring R] (A : ℕ → Matrix ι ι R) (X : ℕ → Matrix ι ι R) : Prop :=
  ∀ n : ℕ, X (n + 1) = A n * X n

theorem isFundamentalMatrix_def [Ring R] (A : ℕ → Matrix ι ι R) (X : ℕ → Matrix ι ι R) :
    IsFundamentalMatrix A X = ∀ n : ℕ, X (n + 1) = A n * X n :=
  (rfl)

theorem isFundamentalMatrix_iff [Ring R] {A : ℕ → Matrix ι ι R} {X : ℕ → Matrix ι ι R} :
    IsFundamentalMatrix A X ↔ ∀ n : ℕ, X (n + 1) = A n * X n :=
  Iff.rfl

private def stateTransitionAux [DecidableEq ι] [Ring R]
    (A : ℕ → Matrix ι ι R) (m : ℕ) : ℕ → Matrix ι ι R
  | 0 => 1
  | d + 1 => A (m + d) * stateTransitionAux A m d

/-- The state-transition matrix `Φ(n, m) = A(n - 1) ⋯ A(m)` for `m ≤ n` (and `1` for `n ≤ m`). -/
def stateTransition [DecidableEq ι] [Ring R]
    (A : ℕ → Matrix ι ι R) (n m : ℕ) : Matrix ι ι R :=
  stateTransitionAux A m (n - m)

@[simp]
theorem stateTransition_self [DecidableEq ι] [Ring R] (A : ℕ → Matrix ι ι R) (m : ℕ) :
    stateTransition A m m = 1 := by
  simp [stateTransition, stateTransitionAux]

theorem stateTransition_of_le [DecidableEq ι] [Ring R] (A : ℕ → Matrix ι ι R)
    {n m : ℕ} (hnm : n ≤ m) :
    stateTransition A n m = 1 := by
  simp [stateTransition, Nat.sub_eq_zero_of_le hnm, stateTransitionAux]

/-- Forward step law: `Φ(n + 1, m) = A(n) Φ(n, m)` for `m ≤ n`. -/
theorem stateTransition_succ_left [DecidableEq ι] [Ring R] (A : ℕ → Matrix ι ι R)
    {m n : ℕ} (hmn : m ≤ n) :
    stateTransition A (n + 1) m = A n * stateTransition A n m := by
  unfold stateTransition
  have hsub : n + 1 - m = (n - m) + 1 := by omega
  have hadd : m + (n - m) = n := by omega
  rw [hsub, stateTransitionAux, hadd]

/-- Single-step identity: `Φ(m + 1, m) = A(m)`. -/
@[simp]
theorem stateTransition_succ_self [DecidableEq ι] [Ring R] (A : ℕ → Matrix ι ι R) (m : ℕ) :
    stateTransition A (m + 1) m = A m := by
  rw [stateTransition_succ_left A le_rfl, stateTransition_self, mul_one]

/-- **Cocycle property**: `Φ(n, k) Φ(k, m) = Φ(n, m)` for `m ≤ k ≤ n`. -/
theorem stateTransition_comp [DecidableEq ι] [Ring R] (A : ℕ → Matrix ι ι R)
    {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    stateTransition A n k * stateTransition A k m = stateTransition A n m := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    rw [stateTransition_succ_left A hkn, stateTransition_succ_left A (hmk.trans hkn),
      Matrix.mul_assoc, ih]

/-- Backward step law: `Φ(n, m) = Φ(n, m + 1) A(m)` for `m < n`. -/
theorem stateTransition_succ_right [DecidableEq ι] [Ring R] (A : ℕ → Matrix ι ι R)
    {m n : ℕ} (hmn : m < n) :
    stateTransition A n m = stateTransition A n (m + 1) * A m := by
  rw [← stateTransition_comp A (Nat.le_succ m) (Nat.succ_le_of_lt hmn),
    stateTransition_succ_self]

/-- For an autonomous matrix `A(k) = M`, `Φ(n, m) = M^{n - m}` for `m ≤ n`. -/
theorem stateTransition_const [DecidableEq ι] [Ring R] (M : Matrix ι ι R)
    {m n : ℕ} (hmn : m ≤ n) :
    stateTransition (fun _ ↦ M) n m = M ^ (n - m) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [stateTransition_succ_left _ hk, ih]
    have hsub : k + 1 - m = (k - m) + 1 := by omega
    rw [hsub, pow_succ']

/-- Determinant product law for the state-transition matrix:
`det Φ(n, m) = ∏_{j=m}^{n-1} det A(j)` for `m ≤ n`. -/
theorem det_stateTransition [DecidableEq ι] [CommRing R] (A : ℕ → Matrix ι ι R)
    {m n : ℕ} (hmn : m ≤ n) :
    (stateTransition A n m).det = ∏ j ∈ Ico m n, (A j).det := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [stateTransition_succ_left A hk, Matrix.det_mul, ih, prod_Ico_succ_top hk, mul_comm]

/-- Every fundamental matrix propagates via `X(n) = Φ(n, m) X(m)` for `m ≤ n`. -/
theorem fundamentalMatrix_eq_stateTransition_mul [DecidableEq ι] [Ring R]
    {A X : ℕ → Matrix ι ι R} (hX : IsFundamentalMatrix A X) {m n : ℕ} (hmn : m ≤ n) :
    X n = stateTransition A n m * X m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [hX k, ih, stateTransition_succ_left A hk, Matrix.mul_assoc]

/-- **Matrix Abel–Liouville identity**: for any fundamental matrix `X(n + 1) = A(n) X(n)` and
`m ≤ n`, `det X(n) = (∏_{j=m}^{n-1} det A(j)) det X(m)`. -/
theorem det_fundamentalMatrix_eq_prod [DecidableEq ι] [CommRing R]
    {A X : ℕ → Matrix ι ι R} (hX : IsFundamentalMatrix A X) {m n : ℕ} (hmn : m ≤ n) :
    (X n).det = (∏ j ∈ Ico m n, (A j).det) * (X m).det := by
  rw [fundamentalMatrix_eq_stateTransition_mul hX hmn, Matrix.det_mul, det_stateTransition A hmn]

/-- **Exact discrete variation-of-constants formula**: for any solution of
`x(k + 1) = A(k) x(k) + b(k)` and `n₀ ≤ n`,
`x(n) = Φ(n, n₀) x(n₀) + ∑_{j=n₀}^{n-1} Φ(n, j + 1) b(j)`. -/
theorem discreteVariationOfConstants_eq [DecidableEq ι] [Ring R]
    {A : ℕ → Matrix ι ι R} {b x : ℕ → ι → R}
    (hx : IsLinearDiffSystemSol A b x) {n₀ n : ℕ} (hn : n₀ ≤ n) :
    x n = stateTransition A n n₀ *ᵥ x n₀ +
      ∑ j ∈ Ico n₀ n, stateTransition A n (j + 1) *ᵥ b j := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [hx k, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← stateTransition_succ_left A hk, sum_Ico_succ_top hk, stateTransition_self,
      Matrix.one_mulVec, add_assoc]
    congr 1
    rw [Matrix.mulVec_sum]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (mem_Ico.mp hj).2
    rw [Matrix.mulVec_mulVec, ← stateTransition_succ_left A hjk]

/-- The variation-of-constants expression defines a solution of `x(n + 1) = A(n) x(n) + b(n)` with
initial condition `x(0) = x₀`. -/
theorem isLinearDiffSystemSol_variationOfConstants [DecidableEq ι] [Ring R]
    (A : ℕ → Matrix ι ι R) (b : ℕ → ι → R) (x₀ : ι → R) :
    IsLinearDiffSystemSol A b
      (fun n ↦ stateTransition A n 0 *ᵥ x₀ +
        ∑ j ∈ range n, stateTransition A n (j + 1) *ᵥ b j) := by
  intro n
  dsimp only
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← stateTransition_succ_left A (Nat.zero_le n),
    sum_range_succ, stateTransition_self, Matrix.one_mulVec, add_assoc]
  congr 1
  rw [Matrix.mulVec_sum]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j + 1 ≤ n := Nat.succ_le_of_lt (mem_range.mp hj)
  rw [Matrix.mulVec_mulVec, ← stateTransition_succ_left A hjn]

/-- Fundamental-matrix form of discrete variation of constants when `X(j)` is nonsingular for all
`j`: `x(n) = X(n) (X(n₀)⁻¹ x(n₀) + ∑_{j=n₀}^{n-1} X(j + 1)⁻¹ b(j))`. -/
theorem discreteVariationOfConstants_fundamentalMatrix [DecidableEq ι] [CommRing R]
    {A X : ℕ → Matrix ι ι R} {b x : ℕ → ι → R}
    (hX : IsFundamentalMatrix A X) (hunit : ∀ j, IsUnit (X j).det)
    (hx : IsLinearDiffSystemSol A b x) {n₀ n : ℕ} (hn : n₀ ≤ n) :
    x n = X n *ᵥ ((X n₀)⁻¹ *ᵥ x n₀ + ∑ j ∈ Ico n₀ n, (X (j + 1))⁻¹ *ᵥ b j) := by
  have hphi : ∀ {m k : ℕ}, m ≤ k → stateTransition A k m = X k * (X m)⁻¹ := by
    intro m k hmk
    have hmul : X k = stateTransition A k m * X m :=
      fundamentalMatrix_eq_stateTransition_mul hX hmk
    calc
      stateTransition A k m = stateTransition A k m * (X m * (X m)⁻¹) := by
        rw [Matrix.mul_nonsing_inv (X m) (hunit m), mul_one]
      _ = (stateTransition A k m * X m) * (X m)⁻¹ := by rw [Matrix.mul_assoc]
      _ = X k * (X m)⁻¹ := by rw [← hmul]
  rw [discreteVariationOfConstants_eq hx hn, hphi hn, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_sum]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j + 1 ≤ n := Nat.succ_le_of_lt (mem_Ico.mp hj).2
  rw [hphi hjn, Matrix.mulVec_mulVec]

end MatrixSystems

/-! ### Nonautonomous order-`k` scalar equations, companion matrices, and Casoratians -/

section ScalarAndCasoratian

/-- Solution predicate for the nonautonomous monic order-`k` scalar linear difference equation
`x(n + k) + ∑_{i=0}^{k-1} a_i(n) x(n + i) = g(n)`. -/
def IsScalarLinearDiffSol {R : Type*} [Ring R] {k : ℕ}
    (a : Fin k → ℕ → R) (g : ℕ → R) (x : ℕ → R) : Prop :=
  ∀ n : ℕ, x (n + k) + ∑ i : Fin k, a i n * x (n + i) = g n

theorem isScalarLinearDiffSol_def {R : Type*} [Ring R] {k : ℕ}
    (a : Fin k → ℕ → R) (g : ℕ → R) (x : ℕ → R) :
    IsScalarLinearDiffSol a g x = ∀ n : ℕ, x (n + k) + ∑ i : Fin k, a i n * x (n + i) = g n :=
  (rfl)

theorem isScalarLinearDiffSol_iff {R : Type*} [Ring R] {k : ℕ}
    {a : Fin k → ℕ → R} {g x : ℕ → R} :
    IsScalarLinearDiffSol a g x ↔ ∀ n : ℕ, x (n + k) + ∑ i : Fin k, a i n * x (n + i) = g n :=
  Iff.rfl

/-- Homogeneous order-`k` scalar linear difference equation
`x(n + k) + ∑_{i=0}^{k-1} a_i(n) x(n + i) = 0`. -/
def IsHomScalarDiffSol {R : Type*} [Ring R] {k : ℕ}
    (a : Fin k → ℕ → R) (x : ℕ → R) : Prop :=
  IsScalarLinearDiffSol a 0 x

theorem isHomScalarDiffSol_def {R : Type*} [Ring R] {k : ℕ}
    (a : Fin k → ℕ → R) (x : ℕ → R) :
    IsHomScalarDiffSol a x = ∀ n : ℕ, x (n + k) + ∑ i : Fin k, a i n * x (n + i) = 0 :=
  (rfl)

theorem isHomScalarDiffSol_iff {R : Type*} [Ring R] {k : ℕ}
    {a : Fin k → ℕ → R} {x : ℕ → R} :
    IsHomScalarDiffSol a x ↔ ∀ n : ℕ, x (n + k) + ∑ i : Fin k, a i n * x (n + i) = 0 :=
  Iff.rfl

theorem IsHomScalarDiffSol.next_eq {R : Type*} [Ring R] {k : ℕ}
    {a : Fin k → ℕ → R} {x : ℕ → R} (hx : IsHomScalarDiffSol a x) (n : ℕ) :
    x (n + k) = -∑ i : Fin k, a i n * x (n + i) :=
  eq_neg_of_add_eq_zero_left (hx n)

theorem IsHomScalarDiffSol.zero {R : Type*} [Ring R] {k : ℕ} (a : Fin k → ℕ → R) :
    IsHomScalarDiffSol a 0 := by
  intro n
  simp

theorem IsHomScalarDiffSol.add {R : Type*} [Ring R] {k : ℕ} {a : Fin k → ℕ → R}
    {x y : ℕ → R} (hx : IsHomScalarDiffSol a x) (hy : IsHomScalarDiffSol a y) :
    IsHomScalarDiffSol a (fun n ↦ x n + y n) := by
  intro n
  have hxn : x (n + k) + ∑ i : Fin k, a i n * x (n + i) = 0 := hx n
  have hyn : y (n + k) + ∑ i : Fin k, a i n * y (n + i) = 0 := hy n
  calc
    (x (n + k) + y (n + k)) + ∑ i : Fin k, a i n * (x (n + i) + y (n + i))
        = (x (n + k) + ∑ i : Fin k, a i n * x (n + i)) +
            (y (n + k) + ∑ i : Fin k, a i n * y (n + i)) := by
          simp_rw [mul_add, sum_add_distrib]
          abel
    _ = 0 := by rw [hxn, hyn, add_zero]

theorem IsHomScalarDiffSol.smul {R : Type*} [CommRing R] {k : ℕ} {a : Fin k → ℕ → R}
    (c : R) {x : ℕ → R} (hx : IsHomScalarDiffSol a x) :
    IsHomScalarDiffSol a (fun n ↦ c * x n) := by
  intro n
  have hxn : x (n + k) + ∑ i : Fin k, a i n * x (n + i) = 0 := hx n
  calc
    c * x (n + k) + ∑ i : Fin k, a i n * (c * x (n + i))
        = c * (x (n + k) + ∑ i : Fin k, a i n * x (n + i)) := by
          rw [mul_add, mul_sum]
          congr 1
          exact sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by rw [hxn, mul_zero]

theorem IsHomScalarDiffSol.sum {R ι : Type*} [CommRing R] {k : ℕ} {a : Fin k → ℕ → R}
    (s : Finset ι) (c : ι → R) {F : ι → ℕ → R} (hF : ∀ j ∈ s, IsHomScalarDiffSol a (F j)) :
    IsHomScalarDiffSol a (fun n ↦ ∑ j ∈ s, c j * F j n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n
    simp
  | insert j s hjs ih =>
    have hfun : (fun n ↦ ∑ l ∈ insert j s, c l * F l n) =
        fun n ↦ c j * F j n + ∑ l ∈ s, c l * F l n := by
      ext n
      exact sum_insert hjs
    rw [hfun]
    exact (hF j (mem_insert_self j s)).smul (c j) |>.add
      (ih fun l hl ↦ hF l (mem_insert_of_mem hl))

/-- The delay-coordinate state vector `(x(n), x(n + 1), …, x(n + k - 1))` of a scalar sequence. -/
def stateVec {α : Type*} (k : ℕ) (x : ℕ → α) (n : ℕ) : Fin k → α :=
  fun i ↦ x (n + i)

@[simp]
theorem stateVec_apply {α : Type*} (k : ℕ) (x : ℕ → α) (n : ℕ) (i : Fin k) :
    stateVec k x n i = x (n + i) :=
  (rfl)

/-- The time-dependent companion matrix associated with the monic order-`k` scalar linear
difference equation `x(n + k) + ∑_{i=0}^{k-1} a_i(n) x(n + i) = g(n)`. -/
def companionMatrix {R : Type*} [Ring R] {k : ℕ}
    (a : Fin k → ℕ → R) (n : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦
    if i.1 + 1 < k then
      if j.1 = i.1 + 1 then 1 else 0
    else
      -a j n

theorem companionMatrix_apply_of_lt {R : Type*} [Ring R] {k : ℕ}
    (a : Fin k → ℕ → R) (n : ℕ) {i : Fin k} (hi : i.1 + 1 < k) (j : Fin k) :
    companionMatrix a n i j = if j.1 = i.1 + 1 then 1 else 0 := by
  simp [companionMatrix, hi]

theorem companionMatrix_apply_last {R : Type*} [Ring R] {k : ℕ}
    (a : Fin k → ℕ → R) (n : ℕ) {i : Fin k} (hi : i.1 + 1 = k) (j : Fin k) :
    companionMatrix a n i j = -a j n := by
  have hnot : ¬ (i.1 + 1 < k) := by omega
  simp [companionMatrix, hnot]

/-- Companion-matrix reduction: a scalar sequence `x` solves the order-`k` difference equation
`x(n + k) + ∑ a_i(n) x(n + i) = g(n)` if and only if its delay state vector `stateVec k x` solves
the first-order companion matrix system. -/
theorem isScalarLinearDiffSol_iff_companionSystem {R : Type*} [Ring R] {k : ℕ} (hk : 1 ≤ k)
    (a : Fin k → ℕ → R) (g x : ℕ → R) :
    IsScalarLinearDiffSol a g x ↔
      IsLinearDiffSystemSol (companionMatrix a)
        (fun n ↦ Pi.single (⟨k - 1, by omega⟩ : Fin k) (g n)) (stateVec k x) := by
  constructor
  · intro hx n
    ext i
    simp only [stateVec_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
    by_cases hi : i.1 + 1 < k
    · have hne : i ≠ ⟨k - 1, by omega⟩ := by
        intro h
        have := congrArg Fin.val h
        dsimp at this
        omega
      rw [Pi.single_eq_of_ne hne, add_zero]
      let i' : Fin k := ⟨i.1 + 1, hi⟩
      rw [Finset.sum_eq_single i']
      · rw [companionMatrix_apply_of_lt a n hi i']
        simp only [i', ↓reduceIte, one_mul]
        congr 1
        omega
      · intro j _ hji'
        rw [companionMatrix_apply_of_lt a n hi j]
        have hne' : j.1 ≠ i.1 + 1 := fun h ↦ hji' (Fin.ext h)
        simp [hne']
      · intro h
        exact absurd (mem_univ i') h
    · have hilast : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hilast, Pi.single_eq_same]
      have hsum :
          ∑ j : Fin k, companionMatrix a n ⟨k - 1, by omega⟩ j * x (n + j) =
            -∑ j : Fin k, a j n * x (n + j) := by
        rw [← Finset.sum_neg_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [companionMatrix_apply_last a n (by dsimp; omega) j, neg_mul]
      rw [hsum]
      have heq := hx n
      have hidx : n + 1 + (k - 1) = n + k := by omega
      rw [hidx, ← heq]
      abel
  · intro hsys n
    have hlast := congrFun (hsys n) ⟨k - 1, by omega⟩
    simp only [stateVec_apply, Pi.add_apply, Pi.single_eq_same, Matrix.mulVec, dotProduct] at hlast
    have hsum :
        ∑ j : Fin k, companionMatrix a n ⟨k - 1, by omega⟩ j * x (n + j) =
          -∑ j : Fin k, a j n * x (n + j) := by
      rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [companionMatrix_apply_last a n (by dsimp; omega) j, neg_mul]
    rw [hsum] at hlast
    have hidx : n + 1 + (k - 1) = n + k := by omega
    rw [hidx] at hlast
    rw [hlast]
    abel

/-- Exact determinant of the companion matrix: `det C(n) = (-1)^k a_0(n)` for `1 ≤ k`. -/
theorem companionMatrix_det {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (a : Fin k → ℕ → R) (n : ℕ) :
    (companionMatrix a n).det = (-1 : R) ^ k * a ⟨0, by omega⟩ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero =>
    simp [companionMatrix]
  | succ m' =>
    rw [Matrix.det_succ_column_zero]
    have h0 : companionMatrix a n 0 0 = 0 := by
      have hlt : (0 : Fin (m' + 1 + 1)).1 + 1 < m' + 1 + 1 := by
        simp only [Fin.val_zero]
        omega
      rw [companionMatrix_apply_of_lt a n hlt 0]
      simp
    rw [Fin.sum_univ_succ, h0, mul_zero, zero_mul, zero_add]
    have hterm : ∀ i : Fin (m' + 1),
        (-1 : R) ^ (i.succ : ℕ) * companionMatrix a n i.succ 0 *
            ((companionMatrix a n).submatrix i.succ.succAbove Fin.succ).det =
          if i = Fin.last m' then
            (-1 : R) ^ (m' + 1 + 1) * a ⟨0, by omega⟩ n
          else 0 := by
      intro i
      by_cases hilast : i = Fin.last m'
      · subst hilast
        simp only [↓reduceIte]
        have hlast : ((Fin.last m').succ : Fin (m' + 1 + 1)).1 + 1 = m' + 1 + 1 := by
          simp [Fin.val_last]
        rw [companionMatrix_apply_last a n hlast 0]
        have hsub :
            (companionMatrix a n).submatrix (Fin.last m').succ.succAbove Fin.succ = 1 := by
          ext r c
          have hri : (Fin.last m').succ.succAbove r = r.castSucc := by
            apply Fin.succAbove_of_castSucc_lt
            rw [Fin.lt_def]
            have hr : r.1 < m' + 1 := r.2
            simp [Fin.val_last]
            omega
          rw [Matrix.submatrix_apply, hri,
            companionMatrix_apply_of_lt a n (by have hr := r.2; simp; omega)]
          by_cases hrc : r = c
          · subst hrc
            simp
          · have hne : c.1 ≠ r.1 := Fin.val_ne_of_ne (Ne.symm hrc)
            simp [hne, Matrix.one_apply_ne hrc]
        rw [hsub, Matrix.det_one, mul_one]
        have hval : ((Fin.last m').succ : ℕ) = m' + 1 := by simp [Fin.val_last]
        rw [hval, pow_succ]
        have h0fin : (0 : Fin (m' + 1 + 1)) = ⟨0, by omega⟩ := rfl
        rw [h0fin]
        ring
      · simp only [hilast, ↓reduceIte]
        have hi_lt : i.1 < m' := by
          have hi2 : i.1 < m' + 1 := i.2
          have hne : i.1 ≠ m' := fun h ↦ hilast (Fin.ext (by simp [Fin.val_last, h]))
          omega
        have hlt : (i.succ : Fin (m' + 1 + 1)).1 + 1 < m' + 1 + 1 := by
          simp only [Fin.val_succ]
          omega
        rw [companionMatrix_apply_of_lt a n hlt 0]
        simp
    calc
      ∑ i : Fin (m' + 1), (-1 : R) ^ (i.succ : ℕ) * companionMatrix a n i.succ 0 *
            ((companionMatrix a n).submatrix i.succ.succAbove Fin.succ).det
          = ∑ i : Fin (m' + 1),
              if i = Fin.last m' then (-1 : R) ^ (m' + 1 + 1) * a ⟨0, by omega⟩ n else 0 :=
            sum_congr rfl fun i _ ↦ hterm i
      _ = (-1 : R) ^ (m' + 1 + 1) * a ⟨0, by omega⟩ n := by
            simp

/-- The `k × k` Casoratian matrix of `k` sequences `F : Fin k → ℕ → R` evaluated at time `n`:
entry `(i, j)` is `F j (n + i)`. -/
def casoratianMatrix {R : Type*} {k : ℕ} (F : Fin k → ℕ → R) (n : ℕ) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun (i j : Fin k) ↦ F j (n + i)

theorem casoratianMatrix_def {R : Type*} {k : ℕ} (F : Fin k → ℕ → R) (n : ℕ) :
    casoratianMatrix F n = Matrix.of fun (i j : Fin k) ↦ F j (n + i) :=
  (rfl)

@[simp]
theorem casoratianMatrix_apply {R : Type*} {k : ℕ} (F : Fin k → ℕ → R) (n : ℕ)
    (i j : Fin k) :
    casoratianMatrix F n i j = F j (n + i) :=
  (rfl)

/-- The Casoratian determinant `W(F)(n) = det (casoratianMatrix F n)`. -/
def casoratian {R : Type*} [CommRing R] {k : ℕ} (F : Fin k → ℕ → R) (n : ℕ) : R :=
  (casoratianMatrix F n).det

theorem casoratian_def {R : Type*} [CommRing R] {k : ℕ} (F : Fin k → ℕ → R) (n : ℕ) :
    casoratian F n = (casoratianMatrix F n).det :=
  (rfl)

@[simp]
theorem casoratian_zero {R : Type*} [CommRing R] (F : Fin 0 → ℕ → R) (n : ℕ) :
    casoratian F n = 1 := by
  simp [casoratian]

@[simp]
theorem casoratian_one {R : Type*} [CommRing R] (F : Fin 1 → ℕ → R) (n : ℕ) :
    casoratian F n = F 0 n := by
  simp [casoratian, casoratianMatrix]

theorem casoratian_two {R : Type*} [CommRing R] (F : Fin 2 → ℕ → R) (n : ℕ) :
    casoratian F n = F 0 n * F 1 (n + 1) - F 1 n * F 0 (n + 1) := by
  simp [casoratian, Matrix.det_fin_two, casoratianMatrix]

/-- For a family of `k` homogeneous solutions of `x(n + k) + ∑ a_i(n) x(n + i) = 0`, the
Casoratian matrix satisfies the companion fundamental-matrix recurrence
`W_mat(n + 1) = C(n) W_mat(n)`. -/
theorem casoratianMatrix_succ_eq_companion_mul {R : Type*} [Ring R] {k : ℕ}
    {a : Fin k → ℕ → R} {F : Fin k → ℕ → R} (hF : ∀ j, IsHomScalarDiffSol a (F j)) (n : ℕ) :
    casoratianMatrix F (n + 1) = companionMatrix a n * casoratianMatrix F n := by
  ext i j
  rw [casoratianMatrix_apply, Matrix.mul_apply]
  by_cases hi : i.1 + 1 < k
  · let i' : Fin k := ⟨i.1 + 1, hi⟩
    rw [Finset.sum_eq_single i']
    · rw [companionMatrix_apply_of_lt a n hi i', casoratianMatrix_apply]
      simp only [i', ↓reduceIte, one_mul]
      congr 1
      omega
    · intro l _ hli'
      rw [companionMatrix_apply_of_lt a n hi l]
      have hne : l.1 ≠ i.1 + 1 := fun h ↦ hli' (Fin.ext h)
      simp [hne]
    · intro h
      exact absurd (mem_univ i') h
  · have hi_eq : i.1 + 1 = k := by omega
    have hidx : n + 1 + i.1 = n + k := by omega
    rw [hidx, (hF j).next_eq n, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [companionMatrix_apply_last a n hi_eq l, casoratianMatrix_apply, neg_mul]

/-- The Casoratian matrix of `k` homogeneous scalar solutions is a fundamental matrix of the
companion system. -/
theorem isFundamentalMatrix_casoratianMatrix {R : Type*} [Ring R] {k : ℕ}
    {a : Fin k → ℕ → R} {F : Fin k → ℕ → R} (hF : ∀ j, IsHomScalarDiffSol a (F j)) :
    IsFundamentalMatrix (companionMatrix a) (casoratianMatrix F) :=
  fun n ↦ casoratianMatrix_succ_eq_companion_mul hF n

/-- **Abel–Liouville step identity for Casoratians**:
`W(n + 1) = (-1)^k a_0(n) W(n)` for `1 ≤ k`. -/
theorem casoratian_succ_eq {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {a : Fin k → ℕ → R} {F : Fin k → ℕ → R} (hF : ∀ j, IsHomScalarDiffSol a (F j)) (n : ℕ) :
    casoratian F (n + 1) = (-1 : R) ^ k * a ⟨0, by omega⟩ n * casoratian F n := by
  rw [casoratian, casoratianMatrix_succ_eq_companion_mul hF n, Matrix.det_mul,
    companionMatrix_det hk a n, ← casoratian_def]

/-- **Abel–Liouville product identity for Casoratians**:
`W(n) = (∏_{j=n₀}^{n-1} (-1)^k a_0(j)) · W(n₀)` for `n₀ ≤ n` and `1 ≤ k`. -/
theorem liouvilleAbel_casoratian_prod {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {a : Fin k → ℕ → R} {F : Fin k → ℕ → R} (hF : ∀ j, IsHomScalarDiffSol a (F j))
    {n₀ n : ℕ} (hn : n₀ ≤ n) :
    casoratian F n =
      (∏ j ∈ Ico n₀ n, (-1 : R) ^ k * a ⟨0, by omega⟩ j) * casoratian F n₀ := by
  rw [casoratian, det_fundamentalMatrix_eq_prod (isFundamentalMatrix_casoratianMatrix hF) hn,
    ← casoratian_def]
  congr 1
  exact prod_congr rfl fun j _ ↦ companionMatrix_det hk a j

/-- Window-level linear-independence criterion: `W(n) ≠ 0` if and only if the `k` delay windows
`j ↦ (i ↦ F j (n + i))` are linearly independent over a field `K`. -/
theorem casoratian_ne_zero_iff_linearIndependent_window {K : Type*} [Field K] {k : ℕ}
    (F : Fin k → ℕ → K) (n : ℕ) :
    casoratian F n ≠ 0 ↔ LinearIndependent K (fun j (i : Fin k) ↦ F j (n + i)) := by
  constructor
  · intro hne
    exact Matrix.linearIndependent_cols_of_det_ne_zero (A := casoratianMatrix F n) hne
  · intro hli hzero
    have hdet : (casoratianMatrix F n).det = 0 := hzero
    obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [Fintype.linearIndependent_iff] at hli
    have hv : ∀ j, v j = 0 := hli v (funext fun i ↦ by
      have hi := congrFun hv0 i
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm, casoratianMatrix_apply]
        using hi)
    exact hvne (funext hv)

/-- Uniqueness of homogeneous scalar solutions from initial `k`-window values. -/
theorem IsHomScalarDiffSol.eq_zero_of_window_zero {R : Type*} [Ring R] {k : ℕ}
    {a : Fin k → ℕ → R} {x : ℕ → R} (hx : IsHomScalarDiffSol a x)
    (hinit : ∀ i : Fin k, x i = 0) :
    ∀ n : ℕ, x n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnk : n < k
    · exact hinit ⟨n, hnk⟩
    · have hk_le : k ≤ n := Nat.le_of_not_lt hnk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk_le
      rw [hx.next_eq m]
      have hzero : ∀ i : Fin k, a i m * x (m + i) = 0 := by
        intro i
        rw [ih (m + i) (by omega), mul_zero]
      simp [hzero]

/-- If `a_0(m) ≠ 0` for all `m`, then the Casoratian of `k` homogeneous solutions is nonzero at
some `n₀` if and only if it is nonzero at every `n : ℕ`. -/
theorem casoratian_ne_zero_iff_forall_ne_zero {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k)
    {a : Fin k → ℕ → K} (ha0 : ∀ m : ℕ, a ⟨0, by omega⟩ m ≠ 0)
    {F : Fin k → ℕ → K} (hF : ∀ j, IsHomScalarDiffSol a (F j)) (n₀ : ℕ) :
    casoratian F n₀ ≠ 0 ↔ ∀ n : ℕ, casoratian F n ≠ 0 := by
  have hprod_ne : ∀ {p q : ℕ},
      (∏ j ∈ Ico p q, (-1 : K) ^ k * a ⟨0, by omega⟩ j) ≠ 0 := by
    intro p q
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
      mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)) (ha0 j)
  constructor
  · intro h0 n
    by_cases hn : n₀ ≤ n
    · rw [liouvilleAbel_casoratian_prod hk hF hn]
      exact mul_ne_zero hprod_ne h0
    · have hle : n ≤ n₀ := Nat.le_of_not_ge hn
      intro hzero
      have h0' := liouvilleAbel_casoratian_prod hk hF hle
      rw [hzero, mul_zero] at h0'
      exact h0 h0'
  · intro hall
    exact hall n₀

/-- **Casoratian linear-independence criterion**: for `k` homogeneous solutions of an order-`k`
nonautonomous equation with `a_0(m) ≠ 0` for all `m`, the Casoratian `W(n)` is nonzero at any
point `n` if and only if the family `F : Fin k → ℕ → K` is linearly independent over `K`. -/
theorem casoratian_ne_zero_iff_linearIndependent {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k)
    {a : Fin k → ℕ → K} (ha0 : ∀ m : ℕ, a ⟨0, by omega⟩ m ≠ 0)
    {F : Fin k → ℕ → K} (hF : ∀ j, IsHomScalarDiffSol a (F j)) (n : ℕ) :
    casoratian F n ≠ 0 ↔ LinearIndependent K F := by
  rw [casoratian_ne_zero_iff_forall_ne_zero hk ha0 hF n]
  constructor
  · intro hall
    have h0 := (casoratian_ne_zero_iff_linearIndependent_window F 0).mp (hall 0)
    rw [Fintype.linearIndependent_iff] at h0 ⊢
    intro c hc
    apply h0 c
    ext i
    have hci := congrFun hc i.1
    simpa [Finset.sum_apply] using hci
  · intro hli
    have h0 : casoratian F 0 ≠ 0 := by
      rw [casoratian_ne_zero_iff_linearIndependent_window F 0, Fintype.linearIndependent_iff]
      intro c hc
      have hsol : IsHomScalarDiffSol a (fun m ↦ ∑ j : Fin k, c j * F j m) :=
        IsHomScalarDiffSol.sum univ c fun j _ ↦ hF j
      have hinit : ∀ i : Fin k, (∑ j : Fin k, c j * F j i) = 0 := by
        intro i
        have hci := congrFun hc i
        simpa [Finset.sum_apply] using hci
      have hall0 : ∀ m, (∑ j : Fin k, c j * F j m) = 0 :=
        hsol.eq_zero_of_window_zero hinit
      rw [Fintype.linearIndependent_iff] at hli
      exact hli c (funext fun m ↦ by simpa [Finset.sum_apply] using hall0 m)
    exact (casoratian_ne_zero_iff_forall_ne_zero hk ha0 hF 0).mp h0

/-- Exact scalar variation-of-constants formula for order-`k` nonautonomous equations via
companion-matrix state transitions. -/
theorem scalarVariationOfConstants_eq {R : Type*} [Ring R] {k : ℕ} (hk : 1 ≤ k)
    {a : Fin k → ℕ → R} {g x : ℕ → R} (hx : IsScalarLinearDiffSol a g x)
    {n₀ n : ℕ} (hn : n₀ ≤ n) :
    x n = (stateTransition (companionMatrix a) n n₀ *ᵥ stateVec k x n₀) ⟨0, by omega⟩ +
      ∑ j ∈ Ico n₀ n,
        stateTransition (companionMatrix a) n (j + 1) ⟨0, by omega⟩ ⟨k - 1, by omega⟩ * g j := by
  have hsys := (isScalarLinearDiffSol_iff_companionSystem hk a g x).mp hx
  have hvec := congrFun (discreteVariationOfConstants_eq hsys hn) ⟨0, by omega⟩
  simpa [stateVec_apply, Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply] using hvec

end ScalarAndCasoratian

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Concrete order-`2` homogeneous equation `x(n + 2) - 5 x(n + 1) + 6 x(n) = 0` with linearly
independent solutions `2^n` and `3^n` and exact Abel–Liouville Casoratian `W(n) = 6^n ≠ 0`. -/
private theorem witness_casoratian_abel_orderTwo :
    let a : Fin 2 → ℕ → ℚ := fun i _ ↦ if i = 0 then 6 else -5
    let F : Fin 2 → ℕ → ℚ := fun j n ↦ if j = 0 then (2 : ℚ) ^ n else (3 : ℚ) ^ n
    (∀ j, IsHomScalarDiffSol a (F j)) ∧
      (∀ n, casoratian F n = (6 : ℚ) ^ n) ∧
      LinearIndependent ℚ F := by
  intro a F
  have hF : ∀ j, IsHomScalarDiffSol a (F j) := by
    intro j n
    fin_cases j
    · change (2 : ℚ) ^ (n + 2) + ∑ i : Fin 2, a i n * (2 : ℚ) ^ (n + i) = 0
      rw [Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [a, ↓reduceIte, h10, Fin.val_zero, add_zero, Fin.val_one]
      ring
    · change (3 : ℚ) ^ (n + 2) + ∑ i : Fin 2, a i n * (3 : ℚ) ^ (n + i) = 0
      rw [Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [a, ↓reduceIte, h10, Fin.val_zero, add_zero, Fin.val_one]
      ring
  have hW : ∀ n, casoratian F n = (6 : ℚ) ^ n := by
    intro n
    have hprod := liouvilleAbel_casoratian_prod (k := 2) (by omega) hF (Nat.zero_le n)
    have h0 : casoratian F 0 = 1 := by
      rw [casoratian_two]
      norm_num [F]
    rw [h0, mul_one] at hprod
    rw [hprod]
    simp [a, Nat.Ico_zero_eq_range]
  have ha0 : ∀ m : ℕ, a ⟨0, by omega⟩ m ≠ 0 := by
    intro m
    norm_num [a]
  have hli : LinearIndependent ℚ F :=
    (casoratian_ne_zero_iff_linearIndependent (k := 2) (by omega) ha0 hF 0).mp
      (by rw [hW 0]; norm_num)
  exact ⟨hF, hW, hli⟩

/-- Concrete nonautonomous order-`2` witness `x(n + 2) + (n + 1) x(n) = 0` whose Casoratian grows
as `W(n) = n! · W(0)`. -/
private theorem witness_nonautonomous_casoratian_factorial :
    let a : Fin 2 → ℕ → ℚ := fun i n ↦ if i = 0 then ((n + 1 : ℕ) : ℚ) else 0
    ∀ (F : Fin 2 → ℕ → ℚ), (∀ j, IsHomScalarDiffSol a (F j)) →
      ∀ n : ℕ, casoratian F n = (n.factorial : ℚ) * casoratian F 0 := by
  intro a F hF n
  rw [liouvilleAbel_casoratian_prod (k := 2) (by omega) hF (Nat.zero_le n)]
  congr 1
  simp only [a, Fin.mk_zero, ↓reduceIte, neg_one_sq, one_mul, Nat.Ico_zero_eq_range]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

/-- Concrete forced `2 × 2` matrix system witness verifying `IsLinearDiffSystemSol` and
`discreteVariationOfConstants_eq`. -/
private theorem witness_forced_matrix_variationOfConstants :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℚ := fun _ ↦ !![2, 0; 0, 3]
    let b : ℕ → Fin 2 → ℚ := fun _ ↦ ![1, 2]
    let x : ℕ → Fin 2 → ℚ := fun n ↦ ![(2 : ℚ) ^ n - 1, (3 : ℚ) ^ n - 1]
    IsLinearDiffSystemSol A b x ∧
      ∀ n, x n = stateTransition A n 0 *ᵥ x 0 +
        ∑ j ∈ range n, stateTransition A n (j + 1) *ᵥ b j := by
  intro A b x
  have hsol : IsLinearDiffSystemSol A b x := by
    intro n
    ext i
    fin_cases i
    · change (2 : ℚ) ^ (n + 1) - 1 = (A n *ᵥ x n + b n) 0
      simp [A, b, x]
      ring
    · change (3 : ℚ) ^ (n + 1) - 1 = (A n *ᵥ x n + b n) 1
      simp [A, b, x]
      ring
  refine ⟨hsol, fun n ↦ ?_⟩
  simpa [Nat.Ico_zero_eq_range] using discreteVariationOfConstants_eq hsol (Nat.zero_le n)

end Witnesses

end PaperLib.Analysis.DifferenceCalculus

end
