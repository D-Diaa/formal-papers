module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Binomial
public import PaperLib.Analysis.SpecialFunctions.GammaBinomial

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Discrete Fractional Sums, Caputo-Like Differences, and Z-Transforms

This module develops the foundational theory of discrete fractional difference operators on
real vector spaces and sequences over $\mathbb{N}$:

* forward $h$-differences `forwardHDiff` and integer-order iterated forward differences
  `iterForwardDiff` compatible with Mathlib's `Δ_[1]^[m]` and `TauCeti`'s alternating formulas;
* the generalized fractional binomial kernel `fracBinom α n = (ascPochhammer ℝ n).eval α / n!`
  (equal to $\binom{n + \alpha - 1}{n} = (-1)^n \binom{-\alpha}{n}$ for all
  $\alpha \in \mathbb{R}$), together with its Gamma representation for $\alpha > 0$,
  $\ell^1(\mathbb{N})$ summability of `fracBinom (-α)` for $\alpha > 0$, and $c_0$ decay of
  `fracBinom (1 - α)` for $0 < \alpha < 1$;
* discrete causal convolution `discreteConv` and the Chu–Vandermonde semigroup law
  `discreteConv (fracBinom α) (fracBinom β) = fracBinom (α + β)`;
* the discrete fractional sum `fracSum`, the Caputo-like fractional difference `caputoFracDiff`,
  and the exact Caputo initial-value problem equivalence;
* the unilateral Z-transform `unilateralZTransform` with absolute convergence predicate
  `ZTransformConverges`, linearity, shift and convolution theorems, the generating identity
  `Z[fracBinom α](z) = (1 - z⁻¹)^{-α}` for $1 < \|z\|$, and the closed-unit-disk boundary
  binomial identity for `fracBinom (-α)` ($\alpha > 0$, $\|w\| \le 1$).

## Main declarations

* `PaperLib.FractionalDifference.forwardHDiff`, `PaperLib.FractionalDifference.forwardHDiff_def`,
  `PaperLib.FractionalDifference.forwardHDiff_apply`,
  `PaperLib.FractionalDifference.forwardHDiff_one`.
* `PaperLib.FractionalDifference.iterForwardDiff`,
  `PaperLib.FractionalDifference.iterForwardDiff_def`,
  `PaperLib.FractionalDifference.iterForwardDiff_zero`,
  `PaperLib.FractionalDifference.iterForwardDiff_one`,
  `PaperLib.FractionalDifference.iterForwardDiff_succ`,
  `PaperLib.FractionalDifference.iterForwardDiff_eq_fwdDiff_iter`.
* `PaperLib.FractionalDifference.fracBinom`, `PaperLib.FractionalDifference.fracBinom_def`,
  `PaperLib.FractionalDifference.fracBinom_zero`, `PaperLib.FractionalDifference.fracBinom_one`,
  `PaperLib.FractionalDifference.fracBinom_succ`,
  `PaperLib.FractionalDifference.fracBinom_one_order`,
  `PaperLib.FractionalDifference.fracBinom_zero_order`,
  `PaperLib.FractionalDifference.fracBinom_eq_neg_one_pow_choose`,
  `PaperLib.FractionalDifference.fracBinom_eq_gamma_div`,
  `PaperLib.FractionalDifference.fracBinom_eq_gammaChoose`,
  `PaperLib.FractionalDifference.fracBinom_pos_of_pos`,
  `PaperLib.FractionalDifference.summable_norm_fracBinom_neg`,
  `PaperLib.FractionalDifference.tendsto_fracBinom_one_sub_atTop`.
* `PaperLib.FractionalDifference.discreteConv`, `PaperLib.FractionalDifference.discreteConv_def`,
  `PaperLib.FractionalDifference.discreteConv_comm`,
  `PaperLib.FractionalDifference.discreteConv_assoc`,
  `PaperLib.FractionalDifference.discreteConv_delta_left`,
  `PaperLib.FractionalDifference.discreteConv_add_right`,
  `PaperLib.FractionalDifference.discreteConv_smul_right`,
  `PaperLib.FractionalDifference.ofReal_discreteConv`,
  `PaperLib.FractionalDifference.discreteConv_fracBinom`,
  `PaperLib.FractionalDifference.discreteConv_fracBinom_neg`,
  `PaperLib.FractionalDifference.discreteConv_fracBinom_one_sub`.
* `PaperLib.FractionalDifference.fracSum`, `PaperLib.FractionalDifference.fracSum_eq_discreteConv`,
  `PaperLib.FractionalDifference.caputoFracDiff`,
  `PaperLib.FractionalDifference.caputoFracDiff_eq_discreteConv`,
  `PaperLib.FractionalDifference.caputoFracDiff_eq_iff`,
  `PaperLib.FractionalDifference.caputoFracDiff_eq_iff_succ`,
  `PaperLib.FractionalDifference.caputoFracDiff_eq_iff_succ_of_eq`.
* `PaperLib.FractionalDifference.unilateralZTransform`,
  `PaperLib.FractionalDifference.ZTransformConverges`,
  `PaperLib.FractionalDifference.unilateralZTransform_add`,
  `PaperLib.FractionalDifference.unilateralZTransform_smul`,
  `PaperLib.FractionalDifference.unilateralZTransform_shift`,
  `PaperLib.FractionalDifference.unilateralZTransform_discreteConv`,
  `PaperLib.FractionalDifference.unilateralZTransform_fracBinom`,
  `PaperLib.FractionalDifference.hasSum_fracBinom_neg_mul_pow`.
-/

public section

open Filter Finset
open scoped fwdDiff Topology

namespace PaperLib.FractionalDifference

/-! ### Forward h-Difference and Integer-Order Iterated Difference -/

section ForwardDiff

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Forward $h$-difference operator on functions $\mathbb{R} \to E$:
$(\Delta_h x)(t) = h^{-1} (x(t + h) - x(t))$. At the degenerate step $h = 0$, Mathlib's
totalized division gives $1 / 0 = 0$, so `forwardHDiff 0 x t = 0`. -/
noncomputable def forwardHDiff (h : ℝ) (x : ℝ → E) (t : ℝ) : E :=
  (1 / h) • (x (t + h) - x t)

/-- Definitional unfolding of `PaperLib.FractionalDifference.forwardHDiff`. -/
theorem forwardHDiff_def (h : ℝ) (x : ℝ → E) (t : ℝ) :
    forwardHDiff h x t = (1 / h) • (x (t + h) - x t) := by
  rfl

/-- Pointwise evaluation of `PaperLib.FractionalDifference.forwardHDiff`. -/
@[simp, grind =]
theorem forwardHDiff_apply (h : ℝ) (x : ℝ → E) (t : ℝ) :
    forwardHDiff h x t = (1 / h) • (x (t + h) - x t) := by
  rfl

/-- At the degenerate step $h = 0$, `forwardHDiff` vanishes identically. -/
@[simp]
theorem forwardHDiff_zero_step (x : ℝ → E) : forwardHDiff (0 : ℝ) x = 0 := by
  ext t
  simp only [forwardHDiff_apply, div_zero, zero_smul, Pi.zero_apply]

/-- Pointwise relation to Mathlib's forward difference `Δ_[h]`. -/
theorem forwardHDiff_eq_smul_fwdDiff (h : ℝ) (x : ℝ → E) (t : ℝ) :
    forwardHDiff h x t = (1 / h) • Δ_[h] x t := by
  rfl

/-- Additivity of `PaperLib.FractionalDifference.forwardHDiff`. -/
@[simp]
theorem forwardHDiff_add (h : ℝ) (x y : ℝ → E) :
    forwardHDiff h (x + y) = forwardHDiff h x + forwardHDiff h y := by
  ext t
  simp only [forwardHDiff_apply, Pi.add_apply]
  rw [← smul_add]
  congr 1
  abel

/-- Subtraction preservation for `PaperLib.FractionalDifference.forwardHDiff`. -/
@[simp]
theorem forwardHDiff_sub (h : ℝ) (x y : ℝ → E) :
    forwardHDiff h (x - y) = forwardHDiff h x - forwardHDiff h y := by
  ext t
  simp only [forwardHDiff_apply, Pi.sub_apply]
  rw [← smul_sub]
  congr 1
  abel

/-- Negation preservation for `PaperLib.FractionalDifference.forwardHDiff`. -/
@[simp]
theorem forwardHDiff_neg (h : ℝ) (x : ℝ → E) :
    forwardHDiff h (-x) = -forwardHDiff h x := by
  ext t
  simp only [forwardHDiff_apply, Pi.neg_apply, ← smul_neg]
  congr 1
  abel

/-- Real scalar homogeneity of `PaperLib.FractionalDifference.forwardHDiff`. -/
@[simp]
theorem forwardHDiff_const_smul (h c : ℝ) (x : ℝ → E) :
    forwardHDiff h (c • x) = c • forwardHDiff h x := by
  ext t
  simp only [forwardHDiff_apply, Pi.smul_apply, ← smul_sub]
  exact smul_comm (1 / h) c (x (t + h) - x t)

/-- `PaperLib.FractionalDifference.forwardHDiff` annihilates constant functions. -/
@[simp]
theorem forwardHDiff_const (h : ℝ) (c : E) :
    forwardHDiff h (fun _ ↦ c) = 0 := by
  ext t
  simp only [forwardHDiff_apply, sub_self, smul_zero, Pi.zero_apply]

/-- Unit-step specialization $h = 1$ of `PaperLib.FractionalDifference.forwardHDiff`. -/
theorem forwardHDiff_one (x : ℝ → E) (t : ℝ) :
    forwardHDiff 1 x t = x (t + 1) - x t := by
  simp only [forwardHDiff_apply, div_one, one_smul]

/-- Unapplied unit-step specialization $h = 1$ matching `Δ_[1]`. -/
theorem forwardHDiff_one_eq_fwdDiff (x : ℝ → E) :
    forwardHDiff 1 x = Δ_[1] x := by
  ext t
  simp [fwdDiff]

end ForwardDiff

section IterForwardDiff

variable {E : Type*} [AddCommGroup E]

/-- Iterated integer-order forward difference of order $m \in \mathbb{N}$ on a sequence
$x : \mathbb{N} \to E$:
$(\Delta^m x)(t) = \sum_{k = 0}^m (-1)^{m - k} \binom{m}{k} x(t + k)$. -/
def iterForwardDiff (m : ℕ) (x : ℕ → E) (t : ℕ) : E :=
  ∑ k ∈ Finset.range (m + 1), ((-1 : ℤ) ^ (m - k) * m.choose k) • x (t + k)

/-- Definitional unfolding of `PaperLib.FractionalDifference.iterForwardDiff`. -/
theorem iterForwardDiff_def (m : ℕ) (x : ℕ → E) (t : ℕ) :
    iterForwardDiff m x t =
      ∑ k ∈ Finset.range (m + 1), ((-1 : ℤ) ^ (m - k) * m.choose k) • x (t + k) := by
  rfl

/-- Compatibility of `PaperLib.FractionalDifference.iterForwardDiff` with Mathlib's `Δ_[1]^[m]`. -/
theorem iterForwardDiff_eq_fwdDiff_iter (m : ℕ) (x : ℕ → E) (t : ℕ) :
    iterForwardDiff m x t = Δ_[1]^[m] x t := by
  rw [iterForwardDiff_def, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_eq_mul, mul_one]

/-- Zero-order iterated forward difference is the identity. -/
@[simp, grind =]
theorem iterForwardDiff_zero (x : ℕ → E) (t : ℕ) :
    iterForwardDiff 0 x t = x t := by
  simp [iterForwardDiff_def]

/-- First-order iterated forward difference is the unit forward difference. -/
@[simp, grind =]
theorem iterForwardDiff_one (x : ℕ → E) (t : ℕ) :
    iterForwardDiff 1 x t = x (t + 1) - x t := by
  rw [iterForwardDiff_eq_fwdDiff_iter, Function.iterate_one, fwdDiff]

/-- Successor recurrence for `PaperLib.FractionalDifference.iterForwardDiff`. -/
theorem iterForwardDiff_succ (m : ℕ) (x : ℕ → E) (t : ℕ) :
    iterForwardDiff (m + 1) x t = iterForwardDiff m x (t + 1) - iterForwardDiff m x t := by
  simp_rw [iterForwardDiff_eq_fwdDiff_iter, Function.iterate_succ_apply', fwdDiff]

/-- Inner-difference form of the successor step for
`PaperLib.FractionalDifference.iterForwardDiff`. -/
theorem iterForwardDiff_succ_inner (m : ℕ) (x : ℕ → E) (t : ℕ) :
    iterForwardDiff (m + 1) x t = iterForwardDiff m (fun s ↦ x (s + 1) - x s) t := by
  simp_rw [iterForwardDiff_eq_fwdDiff_iter, Function.iterate_succ_apply]
  rfl

/-- Additivity of `PaperLib.FractionalDifference.iterForwardDiff`. -/
theorem iterForwardDiff_add (m : ℕ) (x y : ℕ → E) (t : ℕ) :
    iterForwardDiff m (x + y) t = iterForwardDiff m x t + iterForwardDiff m y t := by
  simp_rw [iterForwardDiff_eq_fwdDiff_iter, fwdDiff_iter_add, Pi.add_apply]

/-- Subtraction preservation for `PaperLib.FractionalDifference.iterForwardDiff`. -/
theorem iterForwardDiff_sub (m : ℕ) (x y : ℕ → E) (t : ℕ) :
    iterForwardDiff m (x - y) t = iterForwardDiff m x t - iterForwardDiff m y t := by
  simp_rw [iterForwardDiff_def, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- Negation preservation for `PaperLib.FractionalDifference.iterForwardDiff`. -/
theorem iterForwardDiff_neg (m : ℕ) (x : ℕ → E) (t : ℕ) :
    iterForwardDiff m (-x) t = -iterForwardDiff m x t := by
  simp_rw [iterForwardDiff_def, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

/-- Scalar homogeneity of `PaperLib.FractionalDifference.iterForwardDiff`. -/
theorem iterForwardDiff_const_smul {R : Type*} [Monoid R] [DistribMulAction R E]
    (m : ℕ) (c : R) (x : ℕ → E) (t : ℕ) :
    iterForwardDiff m (c • x) t = c • iterForwardDiff m x t := by
  simp_rw [iterForwardDiff_eq_fwdDiff_iter, fwdDiff_iter_const_smul, Pi.smul_apply]

/-- Iterated forward differences of order $m \ge 1$ annihilate constant sequences. -/
theorem iterForwardDiff_const {m : ℕ} (hm : 1 ≤ m) (c : E) (t : ℕ) :
    iterForwardDiff m (fun _ ↦ c) t = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [iterForwardDiff_succ_inner]
  simp [iterForwardDiff_def]

/-- Alternating binomial expansion via
`TauCeti.neg_one_pow_smul_fwdDiff_iter_eq_alternating_sum`. -/
theorem neg_one_pow_smul_iterForwardDiff (m : ℕ) (x : ℕ → E) (t : ℕ) :
    (-1 : ℤ) ^ m • iterForwardDiff m x t =
      ∑ k ∈ Finset.range (m + 1), ((-1 : ℤ) ^ k * m.choose k) • x (t + k) := by
  rw [iterForwardDiff_eq_fwdDiff_iter]
  simpa only [smul_eq_mul, mul_one] using
    TauCeti.neg_one_pow_smul_fwdDiff_iter_eq_alternating_sum m x 1 t

end IterForwardDiff

/-! ### Fractional Binomial Kernel and Discrete Convolution -/

section FracBinom

/-- Generalized fractional binomial kernel
`fracBinom α n = (ascPochhammer ℝ n).eval α / n!`, equal to
$\binom{n + \alpha - 1}{n} = (-1)^n \binom{-\alpha}{n}$ for all $\alpha \in \mathbb{R}$ and
$n \in \mathbb{N}$. -/
noncomputable def fracBinom (α : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval α / (n.factorial : ℝ)

/-- Definitional unfolding of `PaperLib.FractionalDifference.fracBinom`. -/
theorem fracBinom_def (α : ℝ) (n : ℕ) :
    fracBinom α n = (ascPochhammer ℝ n).eval α / (n.factorial : ℝ) := by
  rfl

/-- Zero-index value: `fracBinom α 0 = 1` for all $\alpha \in \mathbb{R}$. -/
@[simp, grind =]
theorem fracBinom_zero (α : ℝ) : fracBinom α 0 = 1 := by
  simp [fracBinom_def]

/-- Index-one value: `fracBinom α 1 = α` for all $\alpha \in \mathbb{R}$. -/
@[simp, grind =]
theorem fracBinom_one (α : ℝ) : fracBinom α 1 = α := by
  simp [fracBinom_def]

/-- Successor recurrence for `PaperLib.FractionalDifference.fracBinom`. -/
theorem fracBinom_succ (α : ℝ) (n : ℕ) :
    fracBinom α (n + 1) = ((α + n) / (n + 1)) * fracBinom α n := by
  rw [fracBinom_def, fracBinom_def, ascPochhammer_succ_eval,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hfac, hn1]

/-- Order-$1$ evaluation: `fracBinom 1 n = 1` for every $n \in \mathbb{N}$. -/
theorem fracBinom_one_order (n : ℕ) : fracBinom 1 n = 1 := by
  rw [fracBinom_def, ascPochhammer_eval_one,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Order-$0$ evaluation: `fracBinom 0 n = if n = 0 then 1 else 0`. -/
theorem fracBinom_zero_order (n : ℕ) : fracBinom 0 n = if n = 0 then 1 else 0 := by
  rw [fracBinom_def, ascPochhammer_eval_zero]
  split_ifs with h <;> simp [h]

/-- Order-$(-1)$ evaluation: `fracBinom (-1) 0 = 1`, `fracBinom (-1) 1 = -1`, and $0$ for
$n \ge 2$. -/
theorem fracBinom_neg_one_order (n : ℕ) :
    fracBinom (-1) n = if n = 0 then 1 else if n = 1 then -1 else 0 := by
  match n with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    induction k with
    | zero =>
      rw [fracBinom_succ]
      norm_num
    | succ k ih =>
      rw [fracBinom_succ, ih]
      simp

/-- Order-shift recurrence for `PaperLib.FractionalDifference.fracBinom`:
`fracBinom (γ - 1) (n + 1) = fracBinom γ (n + 1) - fracBinom γ n`. -/
theorem fracBinom_sub_one_succ (γ : ℝ) (n : ℕ) :
    fracBinom (γ - 1) (n + 1) = fracBinom γ (n + 1) - fracBinom γ n := by
  have heval : (ascPochhammer ℝ (n + 1)).eval (γ - 1) =
      (γ - 1) * (ascPochhammer ℝ n).eval γ := by
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      sub_add_cancel]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [fracBinom_def, fracBinom_def, fracBinom_def, heval, ascPochhammer_succ_eval,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hfac, hn1]
  ring

/-- Identification with generalized binomial coefficients via `Ring.choose`:
`fracBinom α n = (-1) ^ n * Ring.choose (-α) n`. -/
theorem fracBinom_eq_neg_one_pow_choose (α : ℝ) (n : ℕ) :
    fracBinom α n = (-1 : ℝ) ^ n * Ring.choose (-α) n := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [fracBinom_def, div_eq_iff hfac]
  have h1 : (ascPochhammer ℝ n).eval α =
      (ascPochhammer ℕ n).smeval α := by
    rw [Polynomial.ascPochhammer_smeval_eq_eval]
  have h2 : (ascPochhammer ℕ n).smeval α =
      Int.negOnePow n • (descPochhammer ℤ n).smeval (-α) := by
    simpa only [neg_neg] using Polynomial.ascPochhammer_smeval_neg_eq_descPochhammer (-α) n
  have h3 : (descPochhammer ℤ n).smeval (-α) =
      (n.factorial : ℝ) * Ring.choose (-α) n := by
    rw [Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
  rw [h1, h2, h3, Units.smul_def, Int.negOnePow_def, zsmul_eq_mul, zpow_natCast,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  push_cast
  ring

/-- Shifted-input identification with `Ring.choose`:
`fracBinom α n = Ring.choose (α + n - 1) n`. -/
theorem fracBinom_eq_choose_add (α : ℝ) (n : ℕ) :
    fracBinom α n = Ring.choose (α + n - 1) n := by
  rw [fracBinom_eq_neg_one_pow_choose, Ring.choose_neg, Units.smul_def, Int.negOnePow_def,
    zsmul_eq_mul, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  push_cast
  rw [← mul_assoc, ← mul_pow]
  simp

/-- Gamma-function representation of `PaperLib.FractionalDifference.fracBinom` for positive order:
`fracBinom α n = Γ(n + α) / (Γ(α) * Γ(n + 1))`. -/
theorem fracBinom_eq_gamma_div {α : ℝ} (hα : 0 < α) (n : ℕ) :
    fracBinom α n = Real.Gamma (n + α) / (Real.Gamma α * Real.Gamma (n + 1)) := by
  have hne : ∀ k : ℕ, α ≠ -(k : ℝ) := fun k h ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [fracBinom_def, ← Real.Gamma_add_nat_div_Gamma_eq α hne, Real.Gamma_nat_eq_factorial,
    add_comm α n, div_div]

/-- Compatibility of `PaperLib.FractionalDifference.fracBinom` with `Real.gammaChoose` for
$\alpha > 0$. -/
theorem fracBinom_eq_gammaChoose {α : ℝ} (hα : 0 < α) (n : ℕ) :
    fracBinom α n = Real.gammaChoose (n + α - 1) n := by
  have harg : (n : ℝ) + α - 1 - n + 1 = α := by ring
  rw [fracBinom_eq_gamma_div hα, Real.gammaChoose_def, sub_add_cancel, harg,
    mul_comm (Real.Gamma ((n : ℝ) + 1))]

/-- Strict positivity of `PaperLib.FractionalDifference.fracBinom α n` for $\alpha > 0$. -/
theorem fracBinom_pos_of_pos {α : ℝ} (hα : 0 < α) (n : ℕ) : 0 < fracBinom α n :=
  div_pos (ascPochhammer_pos n α hα) (Nat.cast_pos.mpr (Nat.factorial_pos n))

/-- Nonnegativity of `PaperLib.FractionalDifference.fracBinom α n` for $\alpha \ge 0$. -/
theorem fracBinom_nonneg_of_nonneg {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : 0 ≤ fracBinom α n := by
  rcases hα.eq_or_lt with rfl | hpos
  · rw [fracBinom_zero_order]
    split_ifs <;> norm_num
  · exact (fracBinom_pos_of_pos hpos n).le

/-- Product formula for `fracBinom (1 - α) n`. -/
theorem fracBinom_one_sub_eq_prod (α : ℝ) (n : ℕ) :
    fracBinom (1 - α) n = ∏ k ∈ Finset.range n, (1 - α / ((k : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fracBinom_succ, ih, Finset.prod_range_succ, mul_comm]
    congr 1
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]
    ring

end FracBinom

section DiscreteConv

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Causal discrete convolution of a real kernel $\varphi : \mathbb{N} \to \mathbb{R}$ and a
vector sequence $x : \mathbb{N} \to E$:
$(\varphi * x)(n) = \sum_{s = 0}^n \varphi(n - s) \cdot x(s)$. -/
def discreteConv (φ : ℕ → ℝ) (x : ℕ → E) (n : ℕ) : E :=
  ∑ s ∈ Finset.range (n + 1), φ (n - s) • x s

/-- Definitional unfolding of `PaperLib.FractionalDifference.discreteConv`. -/
theorem discreteConv_def (φ : ℕ → ℝ) (x : ℕ → E) (n : ℕ) :
    discreteConv φ x n = ∑ s ∈ Finset.range (n + 1), φ (n - s) • x s := by
  rfl

/-- Evaluation of `PaperLib.FractionalDifference.discreteConv` at $n = 0$. -/
@[simp, grind =]
theorem discreteConv_zero (φ : ℕ → ℝ) (x : ℕ → E) :
    discreteConv φ x 0 = φ 0 • x 0 := by
  simp [discreteConv_def]

/-- Antidiagonal-sum representation of `PaperLib.FractionalDifference.discreteConv`. -/
theorem discreteConv_eq_sum_antidiagonal (φ : ℕ → ℝ) (x : ℕ → E) (n : ℕ) :
    discreteConv φ x n = ∑ ij ∈ Finset.antidiagonal n, φ ij.2 • x ij.1 := by
  rw [discreteConv_def, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ φ j • x i) n]

/-- Commutativity of scalar `PaperLib.FractionalDifference.discreteConv`. -/
theorem discreteConv_comm (φ ψ : ℕ → ℝ) (n : ℕ) :
    discreteConv φ ψ n = discreteConv ψ φ n := by
  rw [discreteConv_def, discreteConv_def,
    ← Finset.sum_range_reflect (fun s ↦ φ (n - s) • ψ s) (n + 1)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  simp only [Nat.add_succ_sub_one, add_zero, smul_eq_mul, mul_comm, Nat.sub_sub_self hsn]

/-- Associativity of `PaperLib.FractionalDifference.discreteConv` for real kernels acting on
$E$-valued sequences. -/
theorem discreteConv_assoc (φ ψ : ℕ → ℝ) (x : ℕ → E) (n : ℕ) :
    discreteConv (discreteConv φ ψ) x n = discreteConv φ (discreteConv ψ x) n := by
  simp only [discreteConv_def, Finset.sum_smul, Finset.smul_sum, smul_smul, smul_eq_mul]
  rw [Finset.sum_sigma' (s := Finset.range (n + 1))
    (t := fun s ↦ Finset.range (n - s + 1))
    (f := fun s i ↦ (φ (n - s - i) * ψ i) • x s),
    Finset.sum_sigma' (s := Finset.range (n + 1))
    (t := fun b ↦ Finset.range (b + 1))
    (f := fun b s ↦ (φ (n - b) * ψ (b - s)) • x s)]
  refine Finset.sum_bij'
    (fun p _ ↦ ⟨p.1 + p.2, p.1⟩)
    (fun q _ ↦ ⟨q.2, q.1 - q.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hp ⊢
    exact ⟨by omega, Nat.le_add_right s i⟩
  · rintro ⟨b, s⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hq ⊢
    exact ⟨hq.2.trans hq.1, Nat.sub_le_sub_right hq.1 s⟩
  · rintro ⟨s, i⟩ _
    simp
  · rintro ⟨b, s⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hq
    ext
    · exact Nat.add_sub_cancel' hq.2
    · rfl
  · rintro ⟨s, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hp
    rw [show n - (s + i) = n - s - i by omega, Nat.add_sub_cancel_left]

/-- Left identity of `PaperLib.FractionalDifference.discreteConv`: convolving with the
Kronecker delta sequence returns `x`. -/
@[simp]
theorem discreteConv_delta_left (x : ℕ → E) (n : ℕ) :
    discreteConv (fun k ↦ if k = 0 then (1 : ℝ) else 0) x n = x n := by
  rw [discreteConv_def, Finset.sum_eq_single n]
  · simp only [tsub_self, ↓reduceIte, one_smul]
  · intro s hs hsn
    have hlt : s < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hsn
    have hne : n - s ≠ 0 := by omega
    simp [hne]
  · intro hn
    exfalso
    exact hn (Finset.mem_range.mpr (Nat.lt_succ_self n))

/-- Right action of `PaperLib.FractionalDifference.discreteConv` on a Kronecker delta sequence. -/
@[simp]
theorem discreteConv_delta_right (φ : ℕ → ℝ) (v : E) (n : ℕ) :
    discreteConv φ (fun k ↦ if k = 0 then v else 0) n = φ n • v := by
  rw [discreteConv_def, Finset.sum_eq_single 0]
  · simp only [tsub_zero, ↓reduceIte]
  · intro s _ hs0
    simp [hs0]
  · intro h0
    exfalso
    exact h0 (Finset.mem_range.mpr (Nat.succ_pos n))

/-- Right additivity of `PaperLib.FractionalDifference.discreteConv`. -/
theorem discreteConv_add_right (φ : ℕ → ℝ) (x y : ℕ → E) (n : ℕ) :
    discreteConv φ (x + y) n = discreteConv φ x n + discreteConv φ y n := by
  simp only [discreteConv_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Left additivity of `PaperLib.FractionalDifference.discreteConv`. -/
theorem discreteConv_add_left (φ ψ : ℕ → ℝ) (x : ℕ → E) (n : ℕ) :
    discreteConv (φ + ψ) x n = discreteConv φ x n + discreteConv ψ x n := by
  simp only [discreteConv_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Right scalar homogeneity of `PaperLib.FractionalDifference.discreteConv`. -/
theorem discreteConv_smul_right (φ : ℕ → ℝ) (c : ℝ) (x : ℕ → E) (n : ℕ) :
    discreteConv φ (c • x) n = c • discreteConv φ x n := by
  simp only [discreteConv_def, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ smul_comm _ _ _

/-- Left scalar homogeneity of `PaperLib.FractionalDifference.discreteConv`. -/
theorem discreteConv_smul_left (c : ℝ) (φ : ℕ → ℝ) (x : ℕ → E) (n : ℕ) :
    discreteConv (c • φ) x n = c • discreteConv φ x n := by
  simp only [discreteConv_def, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- Congruence lemma for `PaperLib.FractionalDifference.discreteConv` on the finite prefix `≤ n`. -/
theorem discreteConv_congr {φ φ' : ℕ → ℝ} {x x' : ℕ → E} {n : ℕ}
    (hφ : ∀ k ≤ n, φ k = φ' k) (hx : ∀ k ≤ n, x k = x' k) :
    discreteConv φ x n = discreteConv φ' x' n := by
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [hφ (n - s) (Nat.sub_le n s), hx s hsn]

/-- Real-to-complex coercion commutes with `PaperLib.FractionalDifference.discreteConv`. -/
theorem ofReal_discreteConv (φ ψ : ℕ → ℝ) (n : ℕ) :
    (discreteConv (E := ℝ) φ ψ n : ℂ) = discreteConv φ (fun s ↦ (ψ s : ℂ)) n := by
  simp only [discreteConv_def, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.real_smul]

/-- **Binomial Convolution Semigroup Law** (Chu–Vandermonde identity):
`discreteConv (fracBinom α) (fracBinom β) n = fracBinom (α + β) n` for all
$\alpha, \beta \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem discreteConv_fracBinom (α β : ℝ) (n : ℕ) :
    discreteConv (fracBinom α) (fracBinom β) n = fracBinom (α + β) n := by
  rw [discreteConv_comm, discreteConv_eq_sum_antidiagonal]
  have hchoose :
      (∑ ij ∈ Finset.antidiagonal n, fracBinom β ij.2 • fracBinom α ij.1) =
        (-1 : ℝ) ^ n *
          ∑ ij ∈ Finset.antidiagonal n, Ring.choose (-α) ij.1 * Ring.choose (-β) ij.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_sum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    rw [smul_eq_mul, fracBinom_eq_neg_one_pow_choose α ij.1,
      fracBinom_eq_neg_one_pow_choose β ij.2, ← hij_sum, pow_add]
    ring
  rw [hchoose, ← Ring.add_choose_eq n (Commute.all (-α) (-β)), ← neg_add,
    ← fracBinom_eq_neg_one_pow_choose]

/-- Inverse convolution identity for `PaperLib.FractionalDifference.fracBinom`:
`discreteConv (fracBinom α) (fracBinom (-α)) n = if n = 0 then 1 else 0`. -/
theorem discreteConv_fracBinom_neg (α : ℝ) (n : ℕ) :
    discreteConv (fracBinom α) (fracBinom (-α)) n = if n = 0 then 1 else 0 := by
  rw [discreteConv_fracBinom, add_neg_cancel, fracBinom_zero_order]

/-- Unit-order complement convolution identity for `PaperLib.FractionalDifference.fracBinom`:
`discreteConv (fracBinom α) (fracBinom (1 - α)) n = 1`. -/
theorem discreteConv_fracBinom_one_sub (α : ℝ) (n : ℕ) :
    discreteConv (fracBinom α) (fracBinom (1 - α)) n = 1 := by
  rw [discreteConv_fracBinom, add_sub_cancel, fracBinom_one_order]

/-- Partial sum of `PaperLib.FractionalDifference.fracBinom`:
$\sum_{k = 0}^n \text{fracBinom}(\alpha, k) = \text{fracBinom}(\alpha + 1, n)$. -/
theorem sum_range_fracBinom (α : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), fracBinom α k = fracBinom (α + 1) n := by
  have h := discreteConv_fracBinom 1 α n
  rw [add_comm] at h
  refine Eq.trans ?_ h
  rw [discreteConv_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [fracBinom_one_order, one_smul]

end DiscreteConv

/-! ### Summability and Asymptotics of Fractional Binomial Kernels -/

section FracBinomAnalytic

private theorem fracBinom_neg_nonpos_of_pos_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ {n : ℕ}, 1 ≤ n → fracBinom (-α) n ≤ 0
  | 0, h => by omega
  | 1, _ => by simpa [fracBinom_one] using neg_nonpos.mpr hα0.le
  | k + 2, _ => by
    have ih := fracBinom_neg_nonpos_of_pos_le_one hα0 hα1 (show 1 ≤ k + 1 by omega)
    rw [fracBinom_succ]
    refine mul_nonpos_of_nonneg_of_nonpos ?_ ih
    have hnum : 0 ≤ -α + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    positivity

private theorem summable_norm_fracBinom_neg_of_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Summable (fun n : ℕ ↦ ‖fracBinom (-α) n‖) := by
  refine summable_of_sum_range_le (c := 2) (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  match m with
  | 0 => norm_num
  | n + 1 =>
    rw [Finset.sum_range_succ']
    have h0 : ‖fracBinom (-α) 0‖ = 1 := by simp
    have htail : ∑ k ∈ Finset.range n, ‖fracBinom (-α) (k + 1)‖ =
        -∑ k ∈ Finset.range n, fracBinom (-α) (k + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_of_nonpos (fracBinom_neg_nonpos_of_pos_le_one hα0 hα1 (Nat.succ_pos k))]
    have hsum : ∑ k ∈ Finset.range n, fracBinom (-α) (k + 1) =
        fracBinom (1 - α) n - 1 := by
      have htot := sum_range_fracBinom (-α) n
      rw [Finset.sum_range_succ', fracBinom_zero, neg_add_eq_sub] at htot
      linarith
    have hnonneg : 0 ≤ fracBinom (1 - α) n := fracBinom_nonneg_of_nonneg (by linarith) n
    linarith

/-- **$\ell^1(\mathbb{N})$ summability of negative-order fractional binomial kernels**:
for every $\alpha > 0$, $\sum_{n = 0}^\infty \|\mathrm{fracBinom}(-\alpha, n)\| < \infty$. -/
theorem summable_norm_fracBinom_neg {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ ↦ ‖fracBinom (-α) n‖) := by
  have step : ∀ {β : ℝ}, Summable (fun n : ℕ ↦ ‖fracBinom (-β) n‖) →
      Summable (fun n : ℕ ↦ ‖fracBinom (-(β + 1)) n‖) := by
    intro β hβ
    rw [← summable_nat_add_iff 1]
    have hbound : Summable (fun n : ℕ ↦ ‖fracBinom (-β) (n + 1)‖ + ‖fracBinom (-β) n‖) :=
      ((summable_nat_add_iff 1).mpr hβ).add hβ
    refine hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [show -(β + 1) = -β - 1 by ring, fracBinom_sub_one_succ (-β) n]
    exact norm_sub_le _ _
  have hceil_pos : 1 ≤ ⌈α⌉₊ := Nat.ceil_pos.mpr hα
  set k : ℕ := ⌈α⌉₊ - 1
  have hk_succ : k + 1 = ⌈α⌉₊ := Nat.sub_add_cancel hceil_pos
  have hk_lt : (k : ℝ) < α := by
    by_contra! hle
    have hceil_le : ⌈α⌉₊ ≤ k := Nat.ceil_le.mpr hle
    omega
  have hle_ceil : α ≤ (k : ℝ) + 1 := by
    have := Nat.le_ceil α
    rwa [← hk_succ, Nat.cast_add, Nat.cast_one] at this
  set β : ℝ := α - k
  have hβ0 : 0 < β := sub_pos.mpr hk_lt
  have hβ1 : β ≤ 1 := by dsimp [β]; linarith
  have hα_eq : α = β + k := by dsimp [β]; ring
  rw [hα_eq]
  clear hα hceil_pos hk_succ hk_lt hle_ceil hα_eq
  induction k with
  | zero => simpa using summable_norm_fracBinom_neg_of_le_one hβ0 hβ1
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact step ih

/-- **$c_0$ decay of `fracBinom (1 - α)`**: for $0 < \alpha < 1$,
$\lim_{n \to \infty} \mathrm{fracBinom}(1 - \alpha, n) = 0$. -/
theorem tendsto_fracBinom_one_sub_atTop {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ fracBinom (1 - α) n) atTop (𝓝 0) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ fracBinom (1 - α) n :=
    fun n ↦ fracBinom_nonneg_of_nonneg (by linarith) n
  have hle_exp : ∀ n : ℕ,
      fracBinom (1 - α) n ≤ Real.exp (-α * ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1))) := by
    intro n
    rw [fracBinom_one_sub_eq_prod, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv : α / ((k : ℝ) + 1) ≤ α := div_le_self hα0.le hk1
      linarith
    · have hadd := Real.add_one_le_exp (-α / ((k : ℝ) + 1))
      have heq1 : -α / ((k : ℝ) + 1) + 1 = 1 - α / ((k : ℝ) + 1) := by ring
      have heq2 : -α * (1 / ((k : ℝ) + 1)) = -α / ((k : ℝ) + 1) := by ring
      rw [heq2]
      linarith [hadd, heq1]
  have hharm : Tendsto (fun n : ℕ ↦ -α * ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1)))
      atTop atBot :=
    (Real.tendsto_sum_range_one_div_nat_succ_atTop).const_mul_atTop_of_neg (neg_lt_zero.mpr hα0)
  have hexp_lim : Tendsto (fun n : ℕ ↦
      Real.exp (-α * ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hharm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_lim hnonneg hle_exp

end FracBinomAnalytic

/-! ### Fractional Sum, Caputo-Like Difference, and IVP Equivalence -/

section Caputo

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Discrete fractional sum of order $\alpha$:
$(\Delta^{-\alpha} x)(\alpha + n) =
\frac{1}{\Gamma(\alpha)} \sum_{s = 0}^n \frac{\Gamma(\alpha + n - s)}{\Gamma(n - s + 1)} x(s)$.
At $\alpha = 0$ (or non-positive integers), Mathlib's totalized $\Gamma(0) = 0$ gives `0`. -/
noncomputable def fracSum (α : ℝ) (x : ℕ → E) (n : ℕ) : E :=
  (Real.Gamma α)⁻¹ •
    ∑ s ∈ Finset.range (n + 1),
      (Real.Gamma (α + (n - s : ℕ)) / Real.Gamma ((n - s : ℕ) + 1)) • x s

/-- Definitional unfolding of `PaperLib.FractionalDifference.fracSum`. -/
theorem fracSum_def (α : ℝ) (x : ℕ → E) (n : ℕ) :
    fracSum α x n = (Real.Gamma α)⁻¹ •
      ∑ s ∈ Finset.range (n + 1),
        (Real.Gamma (α + (n - s : ℕ)) / Real.Gamma ((n - s : ℕ) + 1)) • x s := by
  rfl

/-- For $\alpha > 0$, `PaperLib.FractionalDifference.fracSum` equals discrete convolution with
`PaperLib.FractionalDifference.fracBinom α`. -/
theorem fracSum_eq_discreteConv {α : ℝ} (hα : 0 < α) (x : ℕ → E) (n : ℕ) :
    fracSum α x n = discreteConv (fracBinom α) x n := by
  rw [fracSum_def, discreteConv_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_smul, fracBinom_eq_gamma_div hα (n - s), add_comm α ((n - s : ℕ) : ℝ)]
  ring_nf

/-- At order $\alpha = 0$, `PaperLib.FractionalDifference.fracSum` vanishes identically by
$\Gamma(0) = 0$. -/
@[simp, grind =]
theorem fracSum_zero_order (x : ℕ → E) (n : ℕ) : fracSum 0 x n = 0 := by
  simp only [fracSum_def, Real.Gamma_zero, inv_zero, zero_smul]

/-- At index $n = 0$ with $\alpha > 0$, `fracSum α x 0 = x 0`. -/
theorem fracSum_zero_of_pos {α : ℝ} (hα : 0 < α) (x : ℕ → E) :
    fracSum α x 0 = x 0 := by
  rw [fracSum_eq_discreteConv hα, discreteConv_zero, fracBinom_zero, one_smul]

/-- Additivity of `PaperLib.FractionalDifference.fracSum`. -/
theorem fracSum_add (α : ℝ) (x y : ℕ → E) (n : ℕ) :
    fracSum α (x + y) n = fracSum α x n + fracSum α y n := by
  simp only [fracSum_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `PaperLib.FractionalDifference.fracSum`. -/
theorem fracSum_const_smul (α c : ℝ) (x : ℕ → E) (n : ℕ) :
    fracSum α (c • x) n = c • fracSum α x n := by
  simp only [fracSum_def, Pi.smul_apply, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  ring

/-- Semigroup property of `PaperLib.FractionalDifference.fracSum` for positive orders
$\alpha, \beta > 0$:
`fracSum α (fracSum β x) n = fracSum (α + β) x n`. -/
theorem fracSum_fracSum {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℕ → E) (n : ℕ) :
    fracSum α (fracSum β x) n = fracSum (α + β) x n := by
  have h1 : fracSum α (fracSum β x) n =
      discreteConv (fracBinom α) (discreteConv (fracBinom β) x) n := by
    rw [fracSum_eq_discreteConv hα]
    exact discreteConv_congr (fun _ _ ↦ rfl) fun k _ ↦ fracSum_eq_discreteConv hβ x k
  rw [h1, ← discreteConv_assoc,
    discreteConv_congr (fun k _ ↦ discreteConv_fracBinom α β k) (fun _ _ ↦ rfl),
    fracSum_eq_discreteConv (add_pos hα hβ)]

end Caputo

section CaputoDiff

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Discrete Caputo-like fractional difference of order $\mu \in \mathbb{R}$:
`caputoFracDiff μ x n = fracSum ((Nat.ceil μ : ℝ) - μ) (iterForwardDiff (Nat.ceil μ) x) n`,
representing $(\Delta^\mu x)(\lceil \mu \rceil - \mu + n)$. At integer $\mu$,
`Nat.ceil μ - μ = 0` so the totalized formula gives `0`. -/
noncomputable def caputoFracDiff (μ : ℝ) (x : ℕ → E) (n : ℕ) : E :=
  fracSum ((Nat.ceil μ : ℝ) - μ) (iterForwardDiff (Nat.ceil μ) x) n

/-- Definitional unfolding of `PaperLib.FractionalDifference.caputoFracDiff`. -/
theorem caputoFracDiff_def (μ : ℝ) (x : ℕ → E) (n : ℕ) :
    caputoFracDiff μ x n =
      fracSum ((Nat.ceil μ : ℝ) - μ) (iterForwardDiff (Nat.ceil μ) x) n := by
  rfl

/-- For $0 < \alpha < 1$, `caputoFracDiff α x n` equals discrete convolution of
`fracBinom (1 - α)` with the forward increments $s \mapsto x(s + 1) - x(s)$. -/
theorem caputoFracDiff_eq_discreteConv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (x : ℕ → E) (n : ℕ) :
    caputoFracDiff α x n = discreteConv (fracBinom (1 - α)) (fun s ↦ x (s + 1) - x s) n := by
  have hceil : Nat.ceil α = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by simpa using hα1.le)) (Nat.ceil_pos.mpr hα0)
  rw [caputoFracDiff_def, hceil, Nat.cast_one, fracSum_eq_discreteConv (sub_pos.mpr hα1)]
  exact discreteConv_congr (fun _ _ ↦ rfl) fun s _ ↦ iterForwardDiff_one x s

private theorem discreteConv_one_sub_seq (x : ℕ → E) (t : ℕ) :
    discreteConv (fracBinom 1) (fun s ↦ x (s + 1) - x s) t = x (t + 1) - x 0 := by
  rw [discreteConv_def]
  have h1 : (∑ s ∈ Finset.range (t + 1), fracBinom 1 (t - s) • (x (s + 1) - x s)) =
      ∑ s ∈ Finset.range (t + 1), (x (s + 1) - x s) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [fracBinom_one_order, one_smul]
  rw [h1, Finset.sum_range_sub (fun s ↦ x s) (t + 1)]

/-- Alternate convolution form of `caputoFracDiff` for $0 < \alpha < 1$ using shifted values
$t \mapsto x(t + 1) - x(0)$ and the kernel `fracBinom (-α)`. -/
theorem caputoFracDiff_eq_discreteConv_sub_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (x : ℕ → E) (n : ℕ) :
    caputoFracDiff α x n = discreteConv (fracBinom (-α)) (fun t ↦ x (t + 1) - x 0) n := by
  rw [caputoFracDiff_eq_discreteConv hα0 hα1]
  have hker : ∀ k ≤ n, fracBinom (1 - α) k = discreteConv (fracBinom (-α)) (fracBinom 1) k := by
    intro k _
    rw [discreteConv_fracBinom, neg_add_eq_sub]
  rw [discreteConv_congr hker (fun _ _ ↦ rfl), discreteConv_assoc]
  exact discreteConv_congr (fun _ _ ↦ rfl) fun t _ ↦ discreteConv_one_sub_seq x t

/-- Additivity of `PaperLib.FractionalDifference.caputoFracDiff`. -/
theorem caputoFracDiff_add (μ : ℝ) (x y : ℕ → E) (n : ℕ) :
    caputoFracDiff μ (x + y) n = caputoFracDiff μ x n + caputoFracDiff μ y n := by
  rw [caputoFracDiff_def, caputoFracDiff_def, caputoFracDiff_def, ← fracSum_add]
  congr 1
  ext t
  exact iterForwardDiff_add (Nat.ceil μ) x y t

/-- Scalar homogeneity of `PaperLib.FractionalDifference.caputoFracDiff`. -/
theorem caputoFracDiff_const_smul (μ c : ℝ) (x : ℕ → E) (n : ℕ) :
    caputoFracDiff μ (c • x) n = c • caputoFracDiff μ x n := by
  rw [caputoFracDiff_def, caputoFracDiff_def, ← fracSum_const_smul]
  congr 1
  ext t
  exact iterForwardDiff_const_smul (Nat.ceil μ) c x t

/-- For any positive order $\mu > 0$, `PaperLib.FractionalDifference.caputoFracDiff` annihilates
constant sequences. -/
theorem caputoFracDiff_const {μ : ℝ} (hμ : 0 < μ) (c : E) (n : ℕ) :
    caputoFracDiff μ (fun _ ↦ c) n = 0 := by
  have hceil : 1 ≤ Nat.ceil μ := Nat.ceil_pos.mpr hμ
  rw [caputoFracDiff_def]
  have hzero : iterForwardDiff (Nat.ceil μ) (fun _ ↦ c) = 0 := by
    ext t
    exact iterForwardDiff_const hceil c t
  rw [hzero, fracSum_def]
  simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero]

/-- At integer order $\mu = 1$, `caputoFracDiff 1 x n = 0` under Mathlib's totalized
$\Gamma(0) = 0$. -/
theorem caputoFracDiff_one (x : ℕ → E) (n : ℕ) :
    caputoFracDiff 1 x n = 0 := by
  rw [caputoFracDiff_def, Nat.ceil_one, Nat.cast_one, sub_self, fracSum_zero_order]

/-- **Caputo IVP Equivalence (Convolution Form)** for $0 < \alpha < 1$:
a sequence $x : \mathbb{N} \to E$ satisfies $x(0) = x_0$ and $\Delta^\alpha x = g$ iff
$x(0) = x_0$ and $x(t + 1) = x_0 + (\mathrm{fracBinom}(\alpha) * g)(t)$ for all $t \in \mathbb{N}$.
-/
theorem caputoFracDiff_eq_iff_discreteConv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (x g : ℕ → E) (x₀ : E) :
    (x 0 = x₀ ∧ ∀ n : ℕ, caputoFracDiff α x n = g n) ↔
      (x 0 = x₀ ∧ ∀ t : ℕ, x (t + 1) = x₀ + discreteConv (fracBinom α) g t) := by
  constructor
  · rintro ⟨hx0, hcap⟩
    refine ⟨hx0, fun t ↦ ?_⟩
    have hinv : discreteConv (fracBinom α) (fun n ↦ caputoFracDiff α x n) t =
        x (t + 1) - x 0 := by
      have h1 : discreteConv (fracBinom α) (fun n ↦ caputoFracDiff α x n) t =
          discreteConv (fracBinom α)
            (discreteConv (fracBinom (-α)) (fun t ↦ x (t + 1) - x 0)) t :=
        discreteConv_congr (fun _ _ ↦ rfl)
          fun n _ ↦ caputoFracDiff_eq_discreteConv_sub_zero hα0 hα1 x n
      rw [h1, ← discreteConv_assoc,
        discreteConv_congr (fun k _ ↦ discreteConv_fracBinom_neg α k) (fun _ _ ↦ rfl),
        discreteConv_delta_left]
    have hg : discreteConv (fracBinom α) g t = x (t + 1) - x₀ := by
      rw [← hx0, ← hinv]
      exact discreteConv_congr (fun _ _ ↦ rfl) fun n _ ↦ (hcap n).symm
    rw [hg, add_sub_cancel]
  · rintro ⟨hx0, hxsucc⟩
    refine ⟨hx0, fun n ↦ ?_⟩
    rw [caputoFracDiff_eq_discreteConv_sub_zero hα0 hα1]
    have hsub : ∀ t ≤ n, x (t + 1) - x 0 = discreteConv (fracBinom α) g t := by
      intro t _
      rw [hxsucc t, hx0, add_sub_cancel_left]
    rw [discreteConv_congr (fun _ _ ↦ rfl) hsub, ← discreteConv_assoc]
    have hneg : ∀ k ≤ n, discreteConv (fracBinom (-α)) (fracBinom α) k =
        if k = 0 then 1 else 0 := by
      intro k _
      rw [discreteConv_comm, discreteConv_fracBinom_neg]
    rw [discreteConv_congr hneg (fun _ _ ↦ rfl), discreteConv_delta_left]

/-- **Caputo IVP Equivalence (Successor Gamma-Sum Form)** for $0 < \alpha < 1$:
$(x(0) = x_0 \wedge \forall n, \Delta^\alpha x(n) = g(n))$ holds iff $x(0) = x_0$ and
$x(t + 1) = x_0 + \sum_{j = 0}^t
\frac{\Gamma(t - j + \alpha)}{\Gamma(\alpha)\Gamma(t - j + 1)} g(j)$
for all $t \in \mathbb{N}$. -/
theorem caputoFracDiff_eq_iff_succ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (x g : ℕ → E) (x₀ : E) :
    (x 0 = x₀ ∧ ∀ n : ℕ, caputoFracDiff α x n = g n) ↔
      (x 0 = x₀ ∧ ∀ t : ℕ, x (t + 1) = x₀ + ∑ j ∈ Finset.range (t + 1),
        (Real.Gamma ((t - j : ℕ) + α) / (Real.Gamma α * Real.Gamma ((t - j : ℕ) + 1))) •
          g j) := by
  rw [caputoFracDiff_eq_iff_discreteConv hα0 hα1]
  constructor <;> rintro ⟨hx0, ht⟩ <;> refine ⟨hx0, fun t ↦ ?_⟩
  · simpa only [discreteConv_def, fracBinom_eq_gamma_div hα0] using ht t
  · simpa only [discreteConv_def, fracBinom_eq_gamma_div hα0] using ht t

/-- **Caputo IVP Equivalence (Successor Gamma-Sum Form with Initial Condition Hypothesis)**
for $0 < \alpha < 1$: given $x(0) = x_0$, $\Delta^\alpha x = g$ holds iff
$x(t + 1) = x_0 + \sum_{j = 0}^t
\frac{\Gamma(t - j + \alpha)}{\Gamma(\alpha)\Gamma(t - j + 1)} g(j)$
for all $t \in \mathbb{N}$. -/
theorem caputoFracDiff_eq_iff_succ_of_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : ℕ → E} {x₀ : E} (hx0 : x 0 = x₀) (g : ℕ → E) :
    (∀ n : ℕ, caputoFracDiff α x n = g n) ↔
      ∀ t : ℕ, x (t + 1) = x₀ + ∑ j ∈ Finset.range (t + 1),
        (Real.Gamma ((t - j : ℕ) + α) / (Real.Gamma α * Real.Gamma ((t - j : ℕ) + 1))) •
          g j := by
  have hiff := caputoFracDiff_eq_iff_succ hα0 hα1 x g x₀
  simpa [hx0] using hiff

private theorem gamma_succ_sub_ratio (α : ℝ) {m j : ℕ} (hjm : j ≤ m) :
    Real.Gamma (((m + 1 - j : ℕ) : ℝ) + α - 1) /
        (Real.Gamma α * Real.Gamma ((m + 1 - j : ℕ) : ℝ)) =
      Real.Gamma ((m - j : ℕ) + α) / (Real.Gamma α * Real.Gamma ((m - j : ℕ) + 1)) := by
  have hsub : m + 1 - j = (m - j) + 1 := by omega
  have hnum : ((m - j + 1 : ℕ) : ℝ) + α - 1 = (m - j : ℕ) + α := by push_cast; ring
  have hden : ((m - j + 1 : ℕ) : ℝ) = (m - j : ℕ) + 1 := by push_cast; ring
  rw [hsub, hnum, hden]

/-- **Caputo initial-value equivalence** for $0 < \alpha < 1$:
$(x(0) = x_0 \wedge \forall n, \Delta^\alpha x(n) = g(n))$ holds iff for all $t \in \mathbb{N}$,
$x(t) = x_0 + \sum_{j = 0}^{t - 1}
\frac{\Gamma(t - j + \alpha - 1)}{\Gamma(\alpha)\Gamma(t - j)} g(j)$.
-/
theorem caputoFracDiff_eq_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (x g : ℕ → E) (x₀ : E) :
    (x 0 = x₀ ∧ ∀ n : ℕ, caputoFracDiff α x n = g n) ↔
      ∀ t : ℕ, x t = x₀ + ∑ j ∈ Finset.range t,
        (Real.Gamma ((t - j : ℕ) + α - 1) / (Real.Gamma α * Real.Gamma (t - j : ℕ))) • g j := by
  rw [caputoFracDiff_eq_iff_succ hα0 hα1]
  constructor
  · rintro ⟨hx0, hsucc⟩ t
    match t with
    | 0 => simp [hx0]
    | m + 1 =>
      rw [hsucc m]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [gamma_succ_sub_ratio α (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  · intro ht
    refine ⟨by simpa using ht 0, fun m ↦ ?_⟩
    rw [ht (m + 1)]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [gamma_succ_sub_ratio α (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

end CaputoDiff

/-! ### Unilateral Z-Transform and Boundary Power Series -/

section ZTransform

/-- Unilateral Z-transform of a complex sequence $y : \mathbb{N} \to \mathbb{C}$ at
$z \in \mathbb{C}$: $Z[y](z) = \sum_{k = 0}^\infty y(k) z^{-k}$. Under Lean's totalized infinite
sum convention, `unilateralZTransform y z = 0` when the series fails to converge. -/
noncomputable def unilateralZTransform (y : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, y k * z ^ (-(k : ℤ))

/-- Absolute convergence predicate for the unilateral Z-transform of $y$ at $z$:
`ZTransformConverges y z` holds iff $\sum_{k = 0}^\infty \|y(k) z^{-k}\| < \infty$. -/
def ZTransformConverges (y : ℕ → ℂ) (z : ℂ) : Prop :=
  Summable (fun k : ℕ ↦ ‖y k * z ^ (-(k : ℤ))‖)

/-- Definitional unfolding of `PaperLib.FractionalDifference.unilateralZTransform`. -/
theorem unilateralZTransform_def (y : ℕ → ℂ) (z : ℂ) :
    unilateralZTransform y z = ∑' k : ℕ, y k * z ^ (-(k : ℤ)) := by
  rfl

/-- Characterization of `PaperLib.FractionalDifference.ZTransformConverges`. -/
@[simp, grind =]
theorem zTransformConverges_iff (y : ℕ → ℂ) (z : ℂ) :
    ZTransformConverges y z ↔ Summable (fun k : ℕ ↦ ‖y k * z ^ (-(k : ℤ))‖) :=
  Iff.rfl

/-- Absolute Z-transform convergence implies summability of the Z-transform series. -/
theorem ZTransformConverges.summable {y : ℕ → ℂ} {z : ℂ} (hy : ZTransformConverges y z) :
    Summable (fun k : ℕ ↦ y k * z ^ (-(k : ℤ))) :=
  hy.of_norm

/-- Absolute Z-transform convergence is preserved under addition. -/
theorem ZTransformConverges.add {y₁ y₂ : ℕ → ℂ} {z : ℂ}
    (h₁ : ZTransformConverges y₁ z) (h₂ : ZTransformConverges y₂ z) :
    ZTransformConverges (y₁ + y₂) z := by
  rw [zTransformConverges_iff] at h₁ h₂ ⊢
  refine (Summable.add h₁ h₂).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  simpa only [Pi.add_apply, add_mul] using norm_add_le _ _

/-- Absolute Z-transform convergence is preserved under complex scalar multiplication. -/
theorem ZTransformConverges.smul {y : ℕ → ℂ} {z : ℂ} (c : ℂ)
    (hy : ZTransformConverges y z) :
    ZTransformConverges (c • y) z := by
  rw [zTransformConverges_iff] at hy ⊢
  refine (hy.mul_left ‖c‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, norm_mul, le_rfl]

/-- Absolute Z-transform convergence is preserved under negation. -/
theorem ZTransformConverges.neg {y : ℕ → ℂ} {z : ℂ} (hy : ZTransformConverges y z) :
    ZTransformConverges (-y) z := by
  rw [zTransformConverges_iff] at hy ⊢
  simpa only [Pi.neg_apply, neg_mul, norm_neg] using hy

/-- Absolute Z-transform convergence is preserved under subtraction. -/
theorem ZTransformConverges.sub {y₁ y₂ : ℕ → ℂ} {z : ℂ}
    (h₁ : ZTransformConverges y₁ z) (h₂ : ZTransformConverges y₂ z) :
    ZTransformConverges (y₁ - y₂) z := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- For $z \ne 0$, absolute Z-transform convergence is invariant under index shifting. -/
theorem zTransformConverges_shift_iff {y : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0) :
    ZTransformConverges (fun k ↦ y (k + 1)) z ↔ ZTransformConverges y z := by
  simp only [zTransformConverges_iff]
  rw [← summable_nat_add_iff (f := fun k : ℕ ↦ ‖y k * z ^ (-(k : ℤ))‖) 1]
  have heq : (fun k : ℕ ↦ ‖y (k + 1) * z ^ (-(k : ℤ))‖) =
      fun k : ℕ ↦ ‖z‖ * ‖y (k + 1) * z ^ (-((k + 1 : ℕ) : ℤ))‖ := by
    ext k
    rw [← norm_mul]
    congr 1
    have hexp : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1) := by omega
    rw [hexp, zpow_add₀ hz, zpow_neg_one]
    field_simp [hz]
  rw [heq, summable_mul_left_iff (norm_ne_zero_iff.mpr hz)]

private theorem zpow_neg_mul_zpow_neg_sub (z : ℂ) {k n : ℕ} (hkn : k ≤ n) :
    z ^ (-(k : ℤ)) * z ^ (-((n - k : ℕ) : ℤ)) = z ^ (-(n : ℤ)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · by_cases hk0 : k = 0 <;> by_cases hnk0 : n - k = 0
    · have hn0 : n = 0 := by omega
      simp [hk0, hn0]
    · have hn0 : n ≠ 0 := by omega
      simp [hk0, hn0]
    · have hn0 : n ≠ 0 := by omega
      simp [hk0, hn0]
    · have hn0 : n ≠ 0 := by omega
      simp [hk0, hnk0, hn0]
  · rw [← zpow_add₀ hz]
    congr 1
    omega

private theorem mem_eball_zero_one_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) :
    u ∈ Metric.eball (0 : ℂ) 1 := by
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
  exact hu

/-- Absolute Z-transform convergence is preserved under discrete causal convolution. -/
theorem zTransformConverges_discreteConv {φ : ℕ → ℝ} {y : ℕ → ℂ} {z : ℂ}
    (hφ : ZTransformConverges (fun k ↦ (φ k : ℂ)) z) (hy : ZTransformConverges y z) :
    ZTransformConverges (discreteConv φ y) z := by
  rw [zTransformConverges_iff] at hφ hy ⊢
  have hprod := summable_norm_sum_mul_range_of_summable_norm hy hφ
  refine hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hterm : discreteConv φ y n * z ^ (-(n : ℤ)) =
      ∑ k ∈ Finset.range (n + 1),
        (y k * z ^ (-(k : ℤ))) * ((φ (n - k) : ℂ) * z ^ (-((n - k : ℕ) : ℤ))) := by
    rw [discreteConv_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Complex.real_smul, ← zpow_neg_mul_zpow_neg_sub z hkn]
    ring
  rw [hterm]

/-- Z-transform of the zero sequence is `0`. -/
@[simp]
theorem unilateralZTransform_zero_fun (z : ℂ) : unilateralZTransform (0 : ℕ → ℂ) z = 0 := by
  simp [unilateralZTransform_def]

/-- Additivity of `PaperLib.FractionalDifference.unilateralZTransform` under absolute
convergence. -/
theorem unilateralZTransform_add {y₁ y₂ : ℕ → ℂ} {z : ℂ}
    (h₁ : ZTransformConverges y₁ z) (h₂ : ZTransformConverges y₂ z) :
    unilateralZTransform (y₁ + y₂) z =
      unilateralZTransform y₁ z + unilateralZTransform y₂ z := by
  simp only [unilateralZTransform_def, Pi.add_apply, add_mul]
  exact h₁.summable.tsum_add h₂.summable

/-- Subtraction of `PaperLib.FractionalDifference.unilateralZTransform` under absolute
convergence. -/
theorem unilateralZTransform_sub {y₁ y₂ : ℕ → ℂ} {z : ℂ}
    (h₁ : ZTransformConverges y₁ z) (h₂ : ZTransformConverges y₂ z) :
    unilateralZTransform (y₁ - y₂) z =
      unilateralZTransform y₁ z - unilateralZTransform y₂ z := by
  simp only [unilateralZTransform_def, Pi.sub_apply, sub_mul]
  exact h₁.summable.tsum_sub h₂.summable

/-- Scalar homogeneity of `PaperLib.FractionalDifference.unilateralZTransform`. -/
theorem unilateralZTransform_smul (c : ℂ) (y : ℕ → ℂ) (z : ℂ) :
    unilateralZTransform (c • y) z = c * unilateralZTransform y z := by
  simp only [unilateralZTransform_def, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

/-- **Shift theorem** for `PaperLib.FractionalDifference.unilateralZTransform`: for $z \ne 0$
and convergent
$y$, $Z[k \mapsto y(k + 1)](z) = z \, Z[y](z) - z \, y(0)$. -/
theorem unilateralZTransform_shift {y : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hy : ZTransformConverges y z) :
    unilateralZTransform (fun k ↦ y (k + 1)) z = z * unilateralZTransform y z - z * y 0 := by
  have hsplit := hy.summable.tsum_eq_zero_add
  have h0 : y 0 * z ^ (-(0 : ℕ) : ℤ) = y 0 := by simp
  have htail : (∑' k : ℕ, y (k + 1) * z ^ (-((k + 1 : ℕ) : ℤ))) =
      z⁻¹ * unilateralZTransform (fun k ↦ y (k + 1)) z := by
    rw [unilateralZTransform_def, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hexp : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1) := by omega
    rw [hexp, zpow_add₀ hz, zpow_neg_one]
    ring
  nth_rw 2 [unilateralZTransform_def]
  rw [hsplit, h0, htail]
  field_simp [hz]
  ring

/-- **Convolution theorem** for `PaperLib.FractionalDifference.unilateralZTransform`:
$Z[\varphi * y](z) = Z[\varphi](z) \, Z[y](z)$ when both series converge absolutely. -/
theorem unilateralZTransform_discreteConv {φ : ℕ → ℝ} {y : ℕ → ℂ} {z : ℂ}
    (hφ : ZTransformConverges (fun k ↦ (φ k : ℂ)) z) (hy : ZTransformConverges y z) :
    unilateralZTransform (discreteConv φ y) z =
      unilateralZTransform (fun k ↦ (φ k : ℂ)) z * unilateralZTransform y z := by
  rw [unilateralZTransform_def, unilateralZTransform_def, unilateralZTransform_def,
    mul_comm (∑' k : ℕ, (φ k : ℂ) * z ^ (-(k : ℤ))),
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hy hφ]
  refine tsum_congr fun n ↦ ?_
  rw [discreteConv_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Complex.real_smul, ← zpow_neg_mul_zpow_neg_sub z hkn]
  ring

/-- Absolute convergence of the Z-transform of `PaperLib.FractionalDifference.fracBinom α` on the
exterior disk $1 < \|z\|$. -/
theorem zTransformConverges_fracBinom (α : ℝ) {z : ℂ} (hz : 1 < ‖z‖) :
    ZTransformConverges (fun n ↦ (fracBinom α n : ℂ)) z := by
  have hinv_norm : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hball : z⁻¹ ∈ Metric.eball (0 : ℂ) 1 := mem_eball_zero_one_of_norm_lt_one hinv_norm
  have hps := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (α : ℂ)
  have hsum := (FormalMultilinearSeries.ofScalars ℂ
    fun n ↦ Ring.choose ((α : ℂ) + n - 1) n).summable_norm_apply
    (x := z⁻¹) (lt_of_lt_of_le (by simpa using hball) hps.r_le)
  rw [zTransformConverges_iff]
  refine hsum.congr fun n ↦ ?_
  have hcoeff : Ring.choose ((α : ℂ) + n - 1) n = (fracBinom α n : ℂ) := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (fracBinom_eq_choose_add α n)
    rw [Complex.ofReal_choose] at h
    simpa [add_sub_assoc] using h.symm
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hcoeff, zpow_neg,
    zpow_natCast, inv_pow]

/-- **Generating Z-transform of `PaperLib.FractionalDifference.fracBinom`**: for all
$\alpha \in \mathbb{R}$
and $z \in \mathbb{C}$ with $1 < \|z\|$,
$Z[\mathrm{fracBinom}(\alpha)](z) = (1 - z^{-1})^{-\alpha}$. -/
theorem unilateralZTransform_fracBinom (α : ℝ) {z : ℂ} (hz : 1 < ‖z‖) :
    unilateralZTransform (fun n ↦ (fracBinom α n : ℂ)) z = (1 - z⁻¹) ^ (-(α : ℂ)) := by
  have hinv_norm : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hball : z⁻¹ ∈ Metric.eball (0 : ℂ) 1 := mem_eball_zero_one_of_norm_lt_one hinv_norm
  have hps := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (α : ℂ)
  have hhas := hps.hasSum_sub (y := z⁻¹) (by simpa using hball)
  simp only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_div,
    ← Complex.cpow_neg] at hhas
  have hcongr : (fun n : ℕ ↦ Ring.choose ((α : ℂ) + n - 1) n * z⁻¹ ^ n) =
      fun n : ℕ ↦ (fracBinom α n : ℂ) * z ^ (-(n : ℤ)) := by
    ext n
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (fracBinom_eq_choose_add α n)
    rw [Complex.ofReal_choose] at h
    have hcoeff : Ring.choose ((α : ℂ) + n - 1) n = (fracBinom α n : ℂ) := by
      simpa [add_sub_assoc] using h.symm
    rw [hcoeff, zpow_neg, zpow_natCast, inv_pow]
  rw [hcongr] at hhas
  exact hhas.tsum_eq

/-- **Boundary binomial series on the closed unit disk**: for $\alpha > 0$ and all
$w \in \mathbb{C}$ with $\|w\| \le 1$,
$\sum_{n = 0}^\infty \mathrm{fracBinom}(-\alpha, n)\, w^n = (1 - w)^\alpha$. -/
theorem hasSum_fracBinom_neg_mul_pow {α : ℝ} (hα : 0 < α) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ (fracBinom (-α) n : ℂ) * w ^ n) ((1 - w) ^ (α : ℂ)) := by
  have hball_eq : ∀ u : ℂ, ‖u‖ < 1 →
      (∑' n : ℕ, (fracBinom (-α) n : ℂ) * u ^ n) = (1 - u) ^ (α : ℂ) := by
    intro u hu
    have hps := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (α : ℂ))
    have hmem : -u ∈ Metric.eball (0 : ℂ) 1 :=
      mem_eball_zero_one_of_norm_lt_one (by simpa using hu)
    have hhas := hps.hasSum_sub (y := -u) (by simpa using hmem)
    simp only [sub_zero, binomialSeries_apply, List.ofFn_const, List.prod_replicate,
      smul_eq_mul, ← sub_eq_add_neg] at hhas
    have hcongr : (fun n : ℕ ↦ Ring.choose (α : ℂ) n * (-u) ^ n) =
        fun n : ℕ ↦ (fracBinom (-α) n : ℂ) * u ^ n := by
      ext n
      have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (fracBinom_eq_neg_one_pow_choose (-α) n)
      rw [neg_neg] at h
      push_cast at h
      rw [h, neg_eq_neg_one_mul u, mul_pow]
      ring
    rw [hcongr] at hhas
    exact hhas.tsum_eq
  have hsum_all : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      Summable (fun n : ℕ ↦ (fracBinom (-α) n : ℂ) * u ^ n) := by
    intro u hu
    have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    refine (summable_norm_fracBinom_neg hα).of_norm_bounded fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, norm_pow]
    calc
      ‖fracBinom (-α) n‖ * ‖u‖ ^ n ≤ ‖fracBinom (-α) n‖ * 1 ^ n := by
        gcongr
      _ = ‖fracBinom (-α) n‖ := by simp
  let g : ℂ → ℂ := fun u ↦ ∑' n : ℕ, (fracBinom (-α) n : ℂ) * u ^ n
  let f : ℂ → ℂ := fun u ↦ (1 - u) ^ (α : ℂ)
  have hg_cont : ContinuousOn g (Metric.closedBall (0 : ℂ) 1) := by
    refine continuousOn_tsum (fun n ↦ by fun_prop) (summable_norm_fracBinom_neg hα) ?_
    intro n u hu
    have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    rw [norm_mul, Complex.norm_real, norm_pow]
    calc
      ‖fracBinom (-α) n‖ * ‖u‖ ^ n ≤ ‖fracBinom (-α) n‖ * 1 ^ n := by gcongr
      _ = ‖fracBinom (-α) n‖ := by simp
  have hf_cont : ContinuousOn f (Metric.closedBall (0 : ℂ) 1) := by
    intro u hu
    have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hre : 0 ≤ (1 - u).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith [Complex.re_le_norm u]
    have hcpow := Complex.continuousAt_cpow_const_of_re_pos (z := 1 - u) (w := (α : ℂ))
      (Or.inl hre) (by simpa using hα)
    exact (hcpow.comp (by fun_prop)).continuousWithinAt
  have hrad : Tendsto (fun t : ℝ ↦ (t : ℂ) * w) (𝓝[<] (1 : ℝ))
      (𝓝[Metric.closedBall (0 : ℂ) 1] w) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) * w) :=
        Complex.continuous_ofReal.mul continuous_const
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le]
      calc
        t * ‖w‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hw ht.1.le
        _ ≤ 1 := by linarith [ht.2]
  have hev : (fun t : ℝ ↦ g ((t : ℂ) * w)) =ᶠ[𝓝[<] (1 : ℝ)] (fun t : ℝ ↦ f ((t : ℂ) * w)) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    apply hball_eq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    calc
      t * ‖w‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hw ht.1.le
      _ < 1 := by linarith [ht.2]
  have hw_mem : w ∈ Metric.closedBall (0 : ℂ) 1 := by simpa [Metric.mem_closedBall] using hw
  have hlim_g : Tendsto (fun t : ℝ ↦ g ((t : ℂ) * w)) (𝓝[<] (1 : ℝ)) (𝓝 (g w)) :=
    (hg_cont w hw_mem).tendsto.comp hrad
  have hlim_f : Tendsto (fun t : ℝ ↦ f ((t : ℂ) * w)) (𝓝[<] (1 : ℝ)) (𝓝 (f w)) :=
    (hf_cont w hw_mem).tendsto.comp hrad
  have heq : g w = f w := tendsto_nhds_unique (hlim_g.congr' hev) hlim_f
  change HasSum (fun n : ℕ ↦ (fracBinom (-α) n : ℂ) * w ^ n) (f w)
  rw [← heq]
  exact (hsum_all w hw_mem).hasSum

/-- Absolute convergence of the Z-transform of `fracBinom (-α)` on $1 \le \|z\|$ for
$\alpha > 0$. -/
theorem zTransformConverges_fracBinom_neg_of_one_le_norm {α : ℝ} (hα : 0 < α)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ZTransformConverges (fun n ↦ (fracBinom (-α) n : ℂ)) z := by
  have hinv_le : ‖z⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hz
  rw [zTransformConverges_iff]
  refine (summable_norm_fracBinom_neg hα).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow]
  calc
    ‖fracBinom (-α) n‖ * (‖z‖⁻¹) ^ n ≤ ‖fracBinom (-α) n‖ * 1 ^ n := by
      gcongr
      simpa [norm_inv] using hinv_le
    _ = ‖fracBinom (-α) n‖ := by simp

/-- Closed-exterior generating identity for `fracBinom (-α)` ($\alpha > 0$, $1 \le \|z\|$),
valid in particular on the unit circle $\|z\| = 1$. -/
theorem unilateralZTransform_fracBinom_neg_of_one_le_norm {α : ℝ} (hα : 0 < α)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    unilateralZTransform (fun n ↦ (fracBinom (-α) n : ℂ)) z = (1 - z⁻¹) ^ (α : ℂ) := by
  have hinv_le : ‖z⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hz
  have hhas := hasSum_fracBinom_neg_mul_pow hα hinv_le
  have hcongr : (fun n : ℕ ↦ (fracBinom (-α) n : ℂ) * z⁻¹ ^ n) =
      fun n : ℕ ↦ (fracBinom (-α) n : ℂ) * z ^ (-(n : ℤ)) := by
    ext n
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hcongr] at hhas
  exact hhas.tsum_eq

end ZTransform

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete evaluation $\mathrm{fracBinom}(1 / 2, 2) = 3 / 8$. -/
theorem fracBinom_half_two : fracBinom (1 / 2) 2 = 3 / 8 := by
  rw [fracBinom_succ, fracBinom_one]
  norm_num

/-- Concrete evaluation $\mathrm{fracBinom}(-1 / 2, 2) = -1 / 8$. -/
theorem fracBinom_neg_half_two : fracBinom (-1 / 2) 2 = -1 / 8 := by
  rw [fracBinom_succ, fracBinom_one]
  norm_num

/-- Sharpness witness for `PaperLib.FractionalDifference.fracBinom_pos_of_pos`: positivity fails at
$\alpha = 0$ since $\mathrm{fracBinom}(0, 1) = 0$. -/
theorem not_fracBinom_pos_zero : ¬ 0 < fracBinom 0 1 := by
  rw [fracBinom_one]
  exact lt_irrefl 0

/-- Sharpness witness for `PaperLib.FractionalDifference.tendsto_fracBinom_one_sub_atTop`: at
$\alpha = 0$,
`fracBinom (1 - 0) n = 1` does not tend to `0`. -/
theorem not_tendsto_fracBinom_one_sub_atTop_zero :
    ¬ Tendsto (fun n : ℕ ↦ fracBinom (1 - 0) n) atTop (𝓝 0) := by
  intro h
  have heq : (fun n : ℕ ↦ fracBinom (1 - 0) n) = fun _ ↦ (1 : ℝ) := by
    ext n
    rw [sub_zero, fracBinom_one_order]
  rw [heq] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- Sharpness witness for `PaperLib.FractionalDifference.summable_norm_fracBinom_neg`: at
$\alpha = -1$,
`‖fracBinom (-(-1)) n‖ = 1` is not summable. -/
theorem not_summable_norm_fracBinom_neg_neg_one :
    ¬ Summable (fun n : ℕ ↦ ‖fracBinom (-(-1)) n‖) := by
  intro h
  have heq : (fun n : ℕ ↦ ‖fracBinom (-(-1)) n‖) = fun _ ↦ (1 : ℝ) := by
    ext n
    rw [neg_neg, fracBinom_one_order, norm_one]
  rw [heq] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)

/-- Caputo-like fractional difference of a linear sequence $s \mapsto s \cdot v$ for
$0 < \alpha < 1$:
$\Delta^\alpha (s \mapsto s \cdot v)(n) = \mathrm{fracBinom}(2 - \alpha, n) \cdot v$. -/
theorem caputoFracDiff_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (v : E) (n : ℕ) :
    caputoFracDiff α (fun s : ℕ ↦ (s : ℝ) • v) n = fracBinom (2 - α) n • v := by
  rw [caputoFracDiff_eq_discreteConv hα0 hα1]
  have hinc : ∀ s ≤ n, ((s + 1 : ℕ) : ℝ) • v - (s : ℝ) • v = v := by
    intro s _
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_sub_cancel_left]
  rw [discreteConv_congr (fun _ _ ↦ rfl) hinc, discreteConv_def, ← Finset.sum_smul]
  have hsum : (∑ s ∈ Finset.range (n + 1), fracBinom (1 - α) (n - s)) = fracBinom (2 - α) n := by
    have hcomm := discreteConv_comm (fracBinom (1 - α)) (fun _ ↦ (1 : ℝ)) n
    rw [discreteConv_def, discreteConv_def] at hcomm
    simp only [smul_eq_mul, mul_one, one_mul] at hcomm
    rw [hcomm, sum_range_fracBinom, show 1 - α + 1 = 2 - α by ring]
  rw [hsum]

/-- Concrete scalar evaluation of `caputoFracDiff α (fun s ↦ (s : ℝ))` at $n = 0$ and $n = 1$.
-/
theorem caputoFracDiff_linear_eval {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    caputoFracDiff α (fun s : ℕ ↦ (s : ℝ)) 0 = 1 ∧
      caputoFracDiff α (fun s : ℕ ↦ (s : ℝ)) 1 = 2 - α := by
  refine ⟨?_, ?_⟩
  · simpa using caputoFracDiff_linear hα0 hα1 (1 : ℝ) 0
  · simpa using caputoFracDiff_linear hα0 hα1 (1 : ℝ) 1

/-- Concrete IVP witness: $x(t) = x_0 + t \cdot v$ solves
$\Delta^\alpha x(n) = \mathrm{fracBinom}(2 - \alpha, n) \cdot v$ with $x(0) = x_0$, verified via
`PaperLib.FractionalDifference.caputoFracDiff_eq_iff`. -/
private theorem caputoFracDiff_ivp_linear_witness {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x₀ v : E) :
    ∀ t : ℕ, x₀ + (t : ℝ) • v = x₀ + ∑ j ∈ Finset.range t,
      (Real.Gamma ((t - j : ℕ) + α - 1) / (Real.Gamma α * Real.Gamma (t - j : ℕ))) •
        (fracBinom (2 - α) j • v) := by
  have hivp := (caputoFracDiff_eq_iff hα0 hα1
    (fun t : ℕ ↦ x₀ + (t : ℝ) • v) (fun n ↦ fracBinom (2 - α) n • v) x₀).mp ?_
  · exact hivp
  refine ⟨by simp, fun n ↦ ?_⟩
  rw [caputoFracDiff_eq_discreteConv hα0 hα1]
  have h1 : ∀ s ≤ n, (x₀ + ((s + 1 : ℕ) : ℝ) • v) - (x₀ + (s : ℝ) • v) = v := by
    intro s _
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel
  rw [discreteConv_congr (fun _ _ ↦ rfl) h1]
  have hlin := caputoFracDiff_linear hα0 hα1 v n
  rw [caputoFracDiff_eq_discreteConv hα0 hα1] at hlin
  refine Eq.trans ?_ hlin
  refine discreteConv_congr (fun _ _ ↦ rfl) fun s _ ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_sub_cancel_left]

/-- Absolute Z-transform convergence of a constant sequence for $1 < \|z\|$. -/
theorem zTransformConverges_const (c : ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    ZTransformConverges (fun _ ↦ c) z := by
  have h := zTransformConverges_fracBinom 1 hz
  rw [zTransformConverges_iff] at h ⊢
  refine (h.mul_left ‖c‖).congr fun k ↦ ?_
  simp [fracBinom_one_order]

/-- Z-transform of a constant sequence $k \mapsto c$ on $1 < \|z\|$:
$Z[c](z) = \frac{c}{1 - z^{-1}}$. -/
theorem unilateralZTransform_const (c : ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    unilateralZTransform (fun _ ↦ c) z = c / (1 - z⁻¹) := by
  have h1 := unilateralZTransform_fracBinom 1 hz
  have heq : (fun n : ℕ ↦ (fracBinom 1 n : ℂ)) = fun _ ↦ (1 : ℂ) := by
    ext n
    simp [fracBinom_one_order]
  rw [heq] at h1
  have hsmul := unilateralZTransform_smul c (fun _ : ℕ ↦ (1 : ℂ)) z
  have heq2 : (c • fun _ : ℕ ↦ (1 : ℂ)) = fun _ ↦ c := by
    ext
    simp
  rw [heq2] at hsmul
  rw [hsmul, h1, Complex.ofReal_one, Complex.cpow_neg_one, ← div_eq_mul_inv]

/-- Z-transform of the constant unit sequence $k \mapsto 1$ on $1 < \|z\|$:
$Z[1](z) = \frac{1}{1 - z^{-1}}$. -/
theorem unilateralZTransform_const_one {z : ℂ} (hz : 1 < ‖z‖) :
    unilateralZTransform (fun _ ↦ (1 : ℂ)) z = 1 / (1 - z⁻¹) :=
  unilateralZTransform_const 1 hz

/-- Sharpness witness: at $z = 1$, the Z-transform of the unit constant sequence $k \mapsto 1$
fails to converge both in norm and unconditionally. -/
theorem not_zTransformConverges_const_one_at_one :
    ¬ ZTransformConverges (fun _ ↦ (1 : ℂ)) 1 := by
  rw [zTransformConverges_iff]
  intro h
  have heq : (fun k : ℕ ↦ ‖(1 : ℂ) * (1 : ℂ) ^ (-(k : ℤ))‖) = fun _ ↦ (1 : ℝ) := by
    ext k
    simp
  rw [heq] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)

/-- Unconditional divergence witness at $z = 1$ for the constant unit sequence. -/
theorem not_summable_const_one_zpow_at_one :
    ¬ Summable (fun k : ℕ ↦ (1 : ℂ) * (1 : ℂ) ^ (-(k : ℤ))) := by
  intro h
  have heq : (fun k : ℕ ↦ (1 : ℂ) * (1 : ℂ) ^ (-(k : ℤ))) = fun _ ↦ (1 : ℂ) := by
    ext k
    simp
  rw [heq] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)

end Witnesses

end PaperLib.FractionalDifference
