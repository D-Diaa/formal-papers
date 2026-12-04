/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Clenshaw Recurrence and Bivariate Chebyshev Expansions

This module formalizes the one-dimensional backward Clenshaw recurrence over an arbitrary
commutative ring, its tensored two-dimensional extension for bivariate Chebyshev expansions, the
affine interval rescaling between `[a, b]` and `[-1, 1]` together with the exact Chebyshev
orthogonality weight change-of-variables integral identity for `a < b`, and concrete benchmark
and nondegeneracy evaluations. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Polynomial.Chebyshev.clenshawStep`, `Polynomial.Chebyshev.clenshawLoop`,
  `Polynomial.Chebyshev.clenshawState`, `Polynomial.Chebyshev.clenshawPair`,
  `Polynomial.Chebyshev.clenshawEval`: 1D backward Clenshaw recurrence and evaluation over
  `[CommRing R]`.
* `Polynomial.Chebyshev.clenshawInner`, `Polynomial.Chebyshev.clenshawEval2D`: 2D tensored
  Clenshaw evaluation for bivariate Chebyshev expansions.
* `Polynomial.Chebyshev.chebyshevScale`, `Polynomial.Chebyshev.chebyshevUnscale`: affine rescaling
  maps between `[a, b]` and `[-1, 1]`.

## Main results

* `Polynomial.Chebyshev.clenshawState_invariant`, `Polynomial.Chebyshev.clenshawEval_zero`,
  `Polynomial.Chebyshev.clenshawEval_one`, `Polynomial.Chebyshev.clenshawEval_eq_sum`:
  telescoping Chebyshev invariant and correctness of 1D Clenshaw evaluation.
* `Polynomial.Chebyshev.clenshawInner_eq_sum`, `Polynomial.Chebyshev.clenshawEval2D_zero_left`,
  `Polynomial.Chebyshev.clenshawEval2D_zero_right`, `Polynomial.Chebyshev.clenshawEval2D_zero_zero`,
  `Polynomial.Chebyshev.clenshawEval2D_eq_sum`: 2D tensored Clenshaw base cases and double-sum
  representation.
* `Polynomial.Chebyshev.chebyshevScale_left`, `Polynomial.Chebyshev.chebyshevScale_right`,
  `Polynomial.Chebyshev.chebyshevUnscale_neg_one`, `Polynomial.Chebyshev.chebyshevUnscale_one`,
  `Polynomial.Chebyshev.chebyshevScale_unscale`, `Polynomial.Chebyshev.chebyshevUnscale_scale`,
  `Polynomial.Chebyshev.mem_Icc_chebyshevScale_iff`,
  `Polynomial.Chebyshev.mapsTo_chebyshevScale_Icc`,
  `Polynomial.Chebyshev.mem_Icc_chebyshevUnscale_iff`,
  `Polynomial.Chebyshev.mapsTo_chebyshevUnscale_Icc`,
  `Polynomial.Chebyshev.integral_chebyshev_weight_affine`: endpoint/inversion API, interval
  mapping, and exact Chebyshev weight integral change-of-variables for `a < b`.

## References

* C. W. Clenshaw, *A note on the summation of Chebyshev series*, Math. Tables Aids Comput. **9**
  (1955), 118–120.
* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, Boca Raton, FL,
  2003, ISBN 978-0-8493-0355-5.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, Society for Industrial and
  Applied Mathematics (SIAM), Philadelphia, PA, 2013, Chapter 3, ISBN 978-1-61197-239-9.

## Tags

Clenshaw algorithm, Chebyshev polynomials, bivariate Chebyshev expansion, affine rescaling
-/

public section

namespace Polynomial.Chebyshev

open Polynomial

/-! ### 1D Clenshaw backward recurrence -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Single backward Clenshaw recurrence step mapping `(b_{k+1}, b_{k+2})` with coefficient `c`
at `x` to `(2 * x * b_{k+1} - b_{k+2} + c, b_{k+1})`. -/
@[expose]
def clenshawStep (x c : R) (p : R × R) : R × R :=
  (2 * x * p.1 - p.2 + c, p.1)

/-- Explicit formula for `Polynomial.Chebyshev.clenshawStep`. -/
theorem clenshawStep_def (x c : R) (p : R × R) :
    clenshawStep x c p = (2 * x * p.1 - p.2 + c, p.1) :=
  rfl

/-- Simp lemma expanding `Polynomial.Chebyshev.clenshawStep`. -/
@[simp]
theorem clenshawStep_apply (x c : R) (p : R × R) :
    clenshawStep x c p = (2 * x * p.1 - p.2 + c, p.1) :=
  rfl

/-- Auxiliary `m`-step backward Clenshaw iteration starting from `(0, 0)` at index `k + m`
down to index `k`. -/
@[expose]
def clenshawLoop (a : ℕ → R) (x : R) : ℕ → ℕ → R × R
  | 0, _ => (0, 0)
  | m + 1, k => clenshawStep x (a k) (clenshawLoop a x m (k + 1))

/-- Base case `m = 0` of `Polynomial.Chebyshev.clenshawLoop`. -/
@[simp]
theorem clenshawLoop_zero (a : ℕ → R) (x : R) (k : ℕ) :
    clenshawLoop a x 0 k = (0, 0) :=
  rfl

/-- Inductive step of `Polynomial.Chebyshev.clenshawLoop`. -/
@[simp]
theorem clenshawLoop_succ (a : ℕ → R) (x : R) (m k : ℕ) :
    clenshawLoop a x (m + 1) k = clenshawStep x (a k) (clenshawLoop a x m (k + 1)) :=
  rfl

private lemma clenshawLoop_shift (a : ℕ → R) (x : R) (m k : ℕ) :
    clenshawLoop a x m (k + 1) = clenshawLoop (fun j ↦ a (j + 1)) x m k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [clenshawLoop_succ, ih]

private lemma clenshawLoop_invariant (a : ℕ → R) (x : R) (m j : ℕ) :
    (clenshawLoop a x m (j + 1)).1 * (T R (j + 1)).eval x -
      (clenshawLoop a x m (j + 1)).2 * (T R j).eval x =
      ∑ i ∈ Finset.range m, a (j + 1 + i) * (T R (j + 1 + i)).eval x := by
  induction m generalizing j with
  | zero =>
    simp
  | succ m ih =>
    have hev := congrArg (Polynomial.eval x) (T_add_one R ((j : ℤ) + 1))
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, add_sub_cancel_right] at hev
    have ihm := ih (j + 1)
    push_cast at ihm
    have hstep :
        (clenshawLoop a x (m + 1) (j + 1)).1 * (T R ((j : ℤ) + 1)).eval x -
          (clenshawLoop a x (m + 1) (j + 1)).2 * (T R (j : ℤ)).eval x =
          ((clenshawLoop a x m (j + 1 + 1)).1 * (T R ((j : ℤ) + 1 + 1)).eval x -
            (clenshawLoop a x m (j + 1 + 1)).2 * (T R ((j : ℤ) + 1)).eval x) +
            a (j + 1) * (T R ((j : ℤ) + 1)).eval x := by
      simp only [clenshawLoop_succ, clenshawStep_apply]
      rw [hev]
      ring
    rw [hstep, ihm, Finset.sum_range_succ']
    push_cast
    simp only [add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : j + 1 + 1 + i = j + 1 + (i + 1) := by omega
    have hiZ : (j : ℤ) + 1 + 1 + (i : ℤ) = (j : ℤ) + 1 + ((i : ℤ) + 1) := by ring
    rw [hi, hiZ]

/-- Backward Clenshaw recurrence state `(b_k, b_{k+1})` for degree bound `N` at index `k`,
initialized with `(b_{N+1}, b_{N+2}) = (0, 0)` and stepping downward via
`b_k = 2 * x * b_{k+1} - b_{k+2} + a_k`. -/
@[expose]
def clenshawState (a : ℕ → R) (N k : ℕ) (x : R) : R × R :=
  clenshawLoop a x (N + 1 - k) k

/-- Boundary condition `(b_{N+1}, b_{N+2}) = (0, 0)` of `Polynomial.Chebyshev.clenshawState`. -/
@[simp]
theorem clenshawState_top (a : ℕ → R) (N : ℕ) (x : R) :
    clenshawState a N (N + 1) x = (0, 0) := by
  simp [clenshawState]

/-- Backward recurrence transition for `Polynomial.Chebyshev.clenshawState` when `k ≤ N`. -/
theorem clenshawState_step (a : ℕ → R) (N : ℕ) {k : ℕ} (hk : k ≤ N) (x : R) :
    clenshawState a N k x = clenshawStep x (a k) (clenshawState a N (k + 1) x) := by
  have hsub : N + 1 - k = (N - k) + 1 := by omega
  have hsub' : N - k = N + 1 - (k + 1) := by omega
  rw [clenshawState, hsub, clenshawLoop_succ, hsub', ← clenshawState]

/-- **Chebyshev telescoping invariant** for the backward Clenshaw recurrence: for every
`1 ≤ k ≤ N + 1`,
`b_k * T_k(x) - b_{k+1} * T_{k-1}(x) + ∑ j ∈ Finset.range k, a j * T_j(x)` equals
`∑ j ∈ Finset.range (N + 1), a j * T_j(x)`. -/
theorem clenshawState_invariant (a : ℕ → R) (N : ℕ) (x : R) {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N + 1) :
    (clenshawState a N k x).1 * (T R k).eval x -
      (clenshawState a N k x).2 * (T R (k - 1)).eval x +
      ∑ j ∈ Finset.range k, a j * (T R j).eval x =
      ∑ j ∈ Finset.range (N + 1), a j * (T R j).eval x := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
  have hinv := clenshawLoop_invariant a x (N + 1 - (j + 1)) j
  rw [← clenshawState] at hinv
  have hsplit := Finset.sum_range_add (fun r ↦ a r * (T R r).eval x)
    (j + 1) (N + 1 - (j + 1))
  have hlen : j + 1 + (N + 1 - (j + 1)) = N + 1 := by omega
  rw [hlen] at hsplit
  push_cast at hinv hsplit ⊢
  simp only [add_sub_cancel_right]
  rw [hinv, add_comm, hsplit]

/-- Terminal Clenshaw recurrence pair `(b_1, b_2)` for coefficients `a` and degree `N` at `x`. -/
@[expose]
def clenshawPair (a : ℕ → R) (N : ℕ) (x : R) : R × R :=
  clenshawState a N 1 x

/-- Explicit definition of `Polynomial.Chebyshev.clenshawPair` in terms of `clenshawState`. -/
theorem clenshawPair_def (a : ℕ → R) (N : ℕ) (x : R) :
    clenshawPair a N x = clenshawState a N 1 x :=
  rfl

/-- Degree-`0` base value `(0, 0)` of `Polynomial.Chebyshev.clenshawPair`. -/
@[simp]
theorem clenshawPair_zero (a : ℕ → R) (x : R) :
    clenshawPair a 0 x = (0, 0) :=
  rfl

/-- Degree-`1` base value `(a 1, 0)` of `Polynomial.Chebyshev.clenshawPair`. -/
@[simp]
theorem clenshawPair_one (a : ℕ → R) (x : R) :
    clenshawPair a 1 x = (a 1, 0) := by
  simp [clenshawPair, clenshawState]

/-- Recursive step relation for `Polynomial.Chebyshev.clenshawPair` under index shift. -/
theorem clenshawPair_succ (a : ℕ → R) (N : ℕ) (x : R) :
    clenshawPair a (N + 1) x =
      clenshawStep x (a 1) (clenshawPair (fun j ↦ a (j + 1)) N x) := by
  simp only [clenshawPair, clenshawState]
  rw [Nat.add_sub_cancel, clenshawLoop_succ, clenshawLoop_shift, Nat.add_sub_cancel]

/-- One-dimensional Clenshaw evaluation `x * b_1 - b_2 + a 0` of a degree-`N` Chebyshev
expansion with coefficients `a : ℕ → R` at `x : R`. -/
@[expose]
def clenshawEval (a : ℕ → R) (N : ℕ) (x : R) : R :=
  let p := clenshawPair a N x
  x * p.1 - p.2 + a 0

/-- Explicit formula for `Polynomial.Chebyshev.clenshawEval`. -/
theorem clenshawEval_def (a : ℕ → R) (N : ℕ) (x : R) :
    clenshawEval a N x = x * (clenshawPair a N x).1 - (clenshawPair a N x).2 + a 0 :=
  rfl

/-- Degree-`0` base case of `Polynomial.Chebyshev.clenshawEval`. -/
@[simp]
theorem clenshawEval_zero (a : ℕ → R) (x : R) :
    clenshawEval a 0 x = a 0 := by
  simp [clenshawEval_def]

/-- Degree-`1` base case of `Polynomial.Chebyshev.clenshawEval`. -/
@[simp]
theorem clenshawEval_one (a : ℕ → R) (x : R) :
    clenshawEval a 1 x = a 0 + a 1 * x := by
  simp only [clenshawEval_def, clenshawPair_one]
  ring

/-- **Correctness of 1D Clenshaw evaluation**: for any coefficient sequence `a : ℕ → R`,
degree `N : ℕ`, and `x : R`, `clenshawEval a N x` equals the Chebyshev expansion
`∑ k ∈ Finset.range (N + 1), a k * (T R k).eval x`. -/
theorem clenshawEval_eq_sum (a : ℕ → R) (N : ℕ) (x : R) :
    clenshawEval a N x = ∑ k ∈ Finset.range (N + 1), a k * (T R k).eval x := by
  have hinv := clenshawState_invariant a N x le_rfl (Nat.le_add_left 1 N)
  simp only [Nat.cast_one, T_one, eval_X, sub_self, Nat.cast_zero, T_zero, eval_one,
    mul_one, Finset.range_one, Finset.sum_singleton] at hinv
  rw [clenshawEval_def, clenshawPair_def, ← hinv]
  ring

/-! ### 2D tensored Clenshaw evaluation -/

/-- Inner 1D Clenshaw evaluation along `y` of degree `M` for the `n`-th column of a bivariate
Chebyshev coefficient array `c : ℕ → ℕ → R`. -/
@[expose]
def clenshawInner (c : ℕ → ℕ → R) (M : ℕ) (y : R) (n : ℕ) : R :=
  clenshawEval (fun m ↦ c m n) M y

/-- Explicit formula for `Polynomial.Chebyshev.clenshawInner`. -/
theorem clenshawInner_def (c : ℕ → ℕ → R) (M : ℕ) (y : R) (n : ℕ) :
    clenshawInner c M y n = clenshawEval (fun m ↦ c m n) M y :=
  rfl

/-- Simp lemma expanding `Polynomial.Chebyshev.clenshawInner`. -/
@[simp]
theorem clenshawInner_apply (c : ℕ → ℕ → R) (M : ℕ) (y : R) (n : ℕ) :
    clenshawInner c M y n = clenshawEval (fun m ↦ c m n) M y :=
  rfl

/-- Sum representation of `Polynomial.Chebyshev.clenshawInner`. -/
theorem clenshawInner_eq_sum (c : ℕ → ℕ → R) (M : ℕ) (y : R) (n : ℕ) :
    clenshawInner c M y n = ∑ m ∈ Finset.range (M + 1), c m n * (T R m).eval y :=
  clenshawEval_eq_sum (fun m ↦ c m n) M y

/-- Two-dimensional tensored Clenshaw evaluation of bidegree `(M, N)` at `(x, y)` for a bivariate
Chebyshev coefficient array `c : ℕ → ℕ → R`. -/
@[expose]
def clenshawEval2D (c : ℕ → ℕ → R) (M N : ℕ) (x y : R) : R :=
  clenshawEval (clenshawInner c M y) N x

/-- Explicit formula for `Polynomial.Chebyshev.clenshawEval2D`. -/
theorem clenshawEval2D_def (c : ℕ → ℕ → R) (M N : ℕ) (x y : R) :
    clenshawEval2D c M N x y =
      clenshawEval (fun n ↦ clenshawEval (fun m ↦ c m n) M y) N x :=
  rfl

/-- Reduction of `Polynomial.Chebyshev.clenshawEval2D` when the first degree bound is `0`. -/
@[simp]
theorem clenshawEval2D_zero_left (c : ℕ → ℕ → R) (N : ℕ) (x y : R) :
    clenshawEval2D c 0 N x y = clenshawEval (fun n ↦ c 0 n) N x := by
  simp [clenshawEval2D_def]

/-- Reduction of `Polynomial.Chebyshev.clenshawEval2D` when the second degree bound is `0`. -/
@[simp]
theorem clenshawEval2D_zero_right (c : ℕ → ℕ → R) (M : ℕ) (x y : R) :
    clenshawEval2D c M 0 x y = clenshawEval (fun m ↦ c m 0) M y := by
  simp [clenshawEval2D_def]

/-- Bidegree-`(0, 0)` base value of `Polynomial.Chebyshev.clenshawEval2D`. -/
theorem clenshawEval2D_zero_zero (c : ℕ → ℕ → R) (x y : R) :
    clenshawEval2D c 0 0 x y = c 0 0 := by
  simp

/-- **Correctness of 2D tensored Clenshaw evaluation**: for any bivariate array `c : ℕ → ℕ → R`,
bidegree `(M, N)`, and `(x, y) : R × R`, `clenshawEval2D c M N x y` equals the double Chebyshev sum
`∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1), c m n * (T R m).eval y * (T R n).eval x`.
-/
theorem clenshawEval2D_eq_sum (c : ℕ → ℕ → R) (M N : ℕ) (x y : R) :
    clenshawEval2D c M N x y =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        c m n * (T R m).eval y * (T R n).eval x := by
  rw [clenshawEval2D_def, clenshawEval_eq_sum]
  simp_rw [clenshawEval_eq_sum, Finset.sum_mul]
  exact Finset.sum_comm

end CommRing

/-! ### Affine interval rescaling and Chebyshev weight change-of-variables -/

/-- Affine rescaling map from `[a, b]` to `[-1, 1]`, sending `a ↦ -1` and `b ↦ 1`. -/
@[expose]
noncomputable def chebyshevScale (a b t : ℝ) : ℝ :=
  (2 * t - (b + a)) / (b - a)

/-- Inverse affine rescaling map from `[-1, 1]` to `[a, b]`, sending `-1 ↦ a` and `1 ↦ b`. -/
@[expose]
noncomputable def chebyshevUnscale (a b α : ℝ) : ℝ :=
  ((b - a) * α + (b + a)) / 2

/-- Explicit formula for `Polynomial.Chebyshev.chebyshevScale`. -/
theorem chebyshevScale_def (a b t : ℝ) :
    chebyshevScale a b t = (2 * t - (b + a)) / (b - a) :=
  rfl

/-- Explicit formula for `Polynomial.Chebyshev.chebyshevUnscale`. -/
theorem chebyshevUnscale_def (a b α : ℝ) :
    chebyshevUnscale a b α = ((b - a) * α + (b + a)) / 2 :=
  rfl

/-- Left-endpoint evaluation `chebyshevScale a b a = -1` for `a ≠ b`. -/
@[simp]
theorem chebyshevScale_left {a b : ℝ} (hab : a ≠ b) :
    chebyshevScale a b a = -1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [chebyshevScale_def]
  field_simp [hba]
  ring

/-- Right-endpoint evaluation `chebyshevScale a b b = 1` for `a ≠ b`. -/
@[simp]
theorem chebyshevScale_right {a b : ℝ} (hab : a ≠ b) :
    chebyshevScale a b b = 1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [chebyshevScale_def]
  field_simp [hba]
  ring

/-- Left-endpoint evaluation `chebyshevUnscale a b (-1) = a`. -/
@[simp]
theorem chebyshevUnscale_neg_one (a b : ℝ) :
    chebyshevUnscale a b (-1) = a := by
  rw [chebyshevUnscale_def]
  ring

/-- Right-endpoint evaluation `chebyshevUnscale a b 1 = b`. -/
@[simp]
theorem chebyshevUnscale_one (a b : ℝ) :
    chebyshevUnscale a b 1 = b := by
  rw [chebyshevUnscale_def]
  ring

/-- Left-inverse identity `chebyshevScale a b (chebyshevUnscale a b α) = α` for `a ≠ b`. -/
@[simp]
theorem chebyshevScale_unscale {a b : ℝ} (hab : a ≠ b) (α : ℝ) :
    chebyshevScale a b (chebyshevUnscale a b α) = α := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [chebyshevScale_def, chebyshevUnscale_def]
  field_simp [hba]
  ring

/-- Right-inverse identity `chebyshevUnscale a b (chebyshevScale a b t) = t` for `a ≠ b`. -/
@[simp]
theorem chebyshevUnscale_scale {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    chebyshevUnscale a b (chebyshevScale a b t) = t := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [chebyshevUnscale_def, chebyshevScale_def]
  field_simp [hba]
  ring

/-- For `a < b`, `chebyshevScale a b t` lies in `[-1, 1]` if and only if `t ∈ [a, b]`. -/
theorem mem_Icc_chebyshevScale_iff {a b t : ℝ} (hab : a < b) :
    chebyshevScale a b t ∈ Set.Icc (-1 : ℝ) 1 ↔ t ∈ Set.Icc a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [chebyshevScale_def, Set.mem_Icc, Set.mem_Icc, le_div_iff₀ hba, div_le_iff₀ hba]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- For `a < b`, `chebyshevScale a b` maps `[a, b]` into `[-1, 1]`. -/
theorem mapsTo_chebyshevScale_Icc {a b : ℝ} (hab : a < b) :
    Set.MapsTo (chebyshevScale a b) (Set.Icc a b) (Set.Icc (-1 : ℝ) 1) :=
  fun _ ht ↦ (mem_Icc_chebyshevScale_iff hab).mpr ht

/-- For `a < b`, `chebyshevUnscale a b α` lies in `[a, b]` if and only if `α ∈ [-1, 1]`. -/
theorem mem_Icc_chebyshevUnscale_iff {a b α : ℝ} (hab : a < b) :
    chebyshevUnscale a b α ∈ Set.Icc a b ↔ α ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [← mem_Icc_chebyshevScale_iff hab, chebyshevScale_unscale hab.ne]

/-- For `a ≤ b`, `chebyshevUnscale a b` maps `[-1, 1]` into `[a, b]`. -/
theorem mapsTo_chebyshevUnscale_Icc {a b : ℝ} (hab : a ≤ b) :
    Set.MapsTo (chebyshevUnscale a b) (Set.Icc (-1 : ℝ) 1) (Set.Icc a b) := by
  intro α hα
  rw [chebyshevUnscale_def, Set.mem_Icc]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h1 : -(b - a) ≤ (b - a) * α := by
    simpa [mul_neg, mul_one] using mul_le_mul_of_nonneg_left hα.1 hba
  have h2 : (b - a) * α ≤ b - a := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hα.2 hba
  constructor <;> linarith

/-- **Chebyshev weight change-of-variables identity**: for any `a < b`, `f : ℝ → ℝ`, and `m : ℕ`,
transforming `t = chebyshevUnscale a b α` equates the `[-1, 1]` Chebyshev-weighted integral of
`(f ∘ chebyshevUnscale a b) * T_m` with the `[a, b]` interval integral of
`f * (T_m ∘ chebyshevScale a b)` against `1 / √(t * (b + a) - t ^ 2 - a * b)`. -/
theorem integral_chebyshev_weight_affine {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (m : ℕ) :
    ∫ α in (-1 : ℝ)..1,
        f (chebyshevUnscale a b α) * (T ℝ m).eval α / Real.sqrt (1 - α ^ 2) =
      ∫ t in a..b,
        f t * (T ℝ m).eval (chebyshevScale a b t) /
          Real.sqrt (t * (b + a) - t ^ 2 - a * b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let g : ℝ → ℝ := fun t ↦
    f t * (T ℝ m).eval (chebyshevScale a b t) / Real.sqrt (t * (b + a) - t ^ 2 - a * b)
  have hpoint : ∀ α : ℝ,
      f (chebyshevUnscale a b α) * (T ℝ m).eval α / Real.sqrt (1 - α ^ 2) =
        ((b - a) / 2) * g (((b - a) / 2) * α + (b + a) / 2) := by
    intro α
    have hunsc : chebyshevUnscale a b α = ((b - a) / 2) * α + (b + a) / 2 := by
      rw [chebyshevUnscale_def]
      ring
    have hscale : chebyshevScale a b (((b - a) / 2) * α + (b + a) / 2) = α := by
      rw [← hunsc, chebyshevScale_unscale hab.ne]
    have hquad :
        1 - α ^ 2 =
          (2 / (b - a)) ^ 2 *
            ((((b - a) / 2) * α + (b + a) / 2) * (b + a) -
              (((b - a) / 2) * α + (b + a) / 2) ^ 2 - a * b) := by
      field_simp [hba.ne']
      ring
    have hsqrt :
        Real.sqrt (1 - α ^ 2) =
          (2 / (b - a)) *
            Real.sqrt ((((b - a) / 2) * α + (b + a) / 2) * (b + a) -
              (((b - a) / 2) * α + (b + a) / 2) ^ 2 - a * b) := by
      rw [hquad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    dsimp [g]
    rw [hunsc, hscale, hsqrt, div_eq_mul_inv, mul_inv_rev, inv_div, div_eq_mul_inv]
    ring
  simp_rw [hpoint, intervalIntegral.integral_const_mul, ← smul_eq_mul]
  have hcomp := intervalIntegral.smul_integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := g) ((b - a) / 2) ((b + a) / 2)
  have ha_eq : ((b - a) / 2) * (-1 : ℝ) + (b + a) / 2 = a := by ring
  have hb_eq : ((b - a) / 2) * 1 + (b + a) / 2 = b := by ring
  rwa [ha_eq, hb_eq] at hcomp

/-! ### Benchmark and nondegeneracy witnesses -/

/-- Positive algebraic benchmark witness: 2D Clenshaw evaluation of a degree-`(1, 1)` bivariate
Chebyshev expansion over an arbitrary commutative ring `R`. -/
theorem clenshawEval2D_degOne_witness {R : Type*} [CommRing R] (x y : R) :
    let c : ℕ → ℕ → R := fun m n ↦
      match m, n with
      | 0, 0 => 3
      | 0, 1 => 2
      | 1, 0 => -5
      | 1, 1 => 7
      | _, _ => 0
    clenshawEval2D c 1 1 x y = 3 + 2 * x - 5 * y + 7 * x * y := by
  intro c
  rw [clenshawEval2D_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, T_zero, eval_one, Nat.cast_one, T_one, eval_X, c]
  ring

/-- Concrete real benchmark witness for 2D Clenshaw evaluation at `(x, y) = (2, -1)`. -/
theorem clenshawEval2D_degOne_real_benchmark :
    let c : ℕ → ℕ → ℝ := fun m n ↦
      match m, n with
      | 0, 0 => 3
      | 0, 1 => 2
      | 1, 0 => -5
      | 1, 1 => 7
      | _, _ => 0
    clenshawEval2D c 1 1 2 (-1) = -2 := by
  intro c
  rw [clenshawEval2D_degOne_witness]
  norm_num

/-- Concrete interval-rescaling benchmark on `[1, 5]`. -/
theorem chebyshevScale_concrete_benchmark :
    chebyshevScale 1 5 1 = -1 ∧
      chebyshevScale 1 5 3 = 0 ∧
      chebyshevScale 1 5 5 = 1 ∧
      chebyshevUnscale 1 5 (1 / 2) = 4 := by
  refine ⟨chebyshevScale_left (by norm_num), ?_, chebyshevScale_right (by norm_num), ?_⟩
  · rw [chebyshevScale_def]
    norm_num
  · rw [chebyshevUnscale_def]
    norm_num

private lemma integral_one_div_sqrt_one_sub_sq :
    (∫ α in (-1 : ℝ)..1, (1 : ℝ) / Real.sqrt (1 - α ^ 2)) = Real.pi := by
  have hmeas := integral_eval_T_real_measureT_zero
  rw [integral_measureT] at hmeas
  simp only [T_zero, eval_one, one_mul, Real.sqrt_inv] at hmeas
  simpa only [one_div] using hmeas

/-- Positive integral normalization witness: for `a < b`, taking `m = 0` and `f = 1` in
`integral_chebyshev_weight_affine` evaluates to `Real.pi` (and is nonzero). -/
theorem integral_chebyshev_weight_affine_const_one {a b : ℝ} (hab : a < b) :
    (∫ t in a..b, (1 : ℝ) / Real.sqrt (t * (b + a) - t ^ 2 - a * b)) = Real.pi ∧
      (∫ t in a..b, (1 : ℝ) / Real.sqrt (t * (b + a) - t ^ 2 - a * b)) ≠ 0 := by
  have hcov := integral_chebyshev_weight_affine hab (fun _ : ℝ ↦ (1 : ℝ)) 0
  simp only [Nat.cast_zero, T_zero, eval_one, mul_one] at hcov
  have hint : (∫ t in a..b, (1 : ℝ) / Real.sqrt (t * (b + a) - t ^ 2 - a * b)) = Real.pi :=
    hcov.symm.trans integral_one_div_sqrt_one_sub_sq
  exact ⟨hint, hint ▸ Real.pi_ne_zero⟩

/-- Negative sharpness witness: on a degenerate interval `a = b`, the change-of-variables
identity fails (`Real.pi ≠ 0`), showing that `a < b` cannot be weakened to `a ≤ b`. -/
theorem integral_chebyshev_weight_affine_degenerate_ne (a : ℝ) :
    (∫ α in (-1 : ℝ)..1,
        (1 : ℝ) * (T ℝ 0).eval α / Real.sqrt (1 - α ^ 2)) ≠
      (∫ t in a..a,
        (1 : ℝ) * (T ℝ 0).eval (chebyshevScale a a t) /
          Real.sqrt (t * (a + a) - t ^ 2 - a * a)) := by
  simp only [T_zero, eval_one, mul_one, intervalIntegral.integral_same]
  rw [integral_one_div_sqrt_one_sub_sq]
  exact Real.pi_ne_zero

end Polynomial.Chebyshev

end
