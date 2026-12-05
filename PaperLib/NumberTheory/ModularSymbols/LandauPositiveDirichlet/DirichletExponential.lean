/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.NumberTheory.LSeries.Positivity

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Formal and Analytic Dirichlet Exponential

Given an arithmetic sequence `b : ℕ → ℂ` vanishing at `0` and `1`, its iterated Dirichlet
convolutions `convPow b k = b^{⍟ k}` vanish at every index `n < 2 ^ k`. Consequently, at each fixed
integer `n ≥ 1`, the formal power series of the exponential in the Dirichlet convolution algebra
truncates to the finite polynomial sum

`dirichletExp b n = ∑ k ∈ Finset.range (n + 1), (k ! : ℂ)⁻¹ * convPow b k n`.

In analytic number theory (Montgomery and Vaughan 2007, Ch. 1, Tenenbaum 1995, Ch. II.1, and Iwaniec
1997, Ch. 5), this construction converts logarithmic L-series supported on prime powers into
Euler-product Dirichlet series. When `b` has nonnegative real coefficients, `dirichletExp b`
inherits nonnegativity, dominates the linear term `b`, satisfies the formal exponential law
`dirichletExp (b₁ + b₂) = dirichletExp b₁ ⍟ dirichletExp b₂`, and preserves the exact abscissa of
absolute convergence: `LSeries.abscissaOfAbsConv (dirichletExp b) = LSeries.abscissaOfAbsConv b`.

## Main declarations

* `ModularSymbols.LandauDirichlet.DirichletExp.convPow`: `k`-fold Dirichlet convolution power of
  `b : ℕ → ℂ`, initialized at `LSeries.delta`.
* `ModularSymbols.LandauDirichlet.DirichletExp.two_pow_le_of_convPow_ne_zero`: dyadic support
  bound `2 ^ k ≤ n` whenever `b 1 = 0` and `convPow b k n ≠ 0`.
* `ModularSymbols.LandauDirichlet.DirichletExp.LSeries_convPow` and
  `tsum_norm_term_convPow_le`: multiplicativity `L (convPow b k) s = (L b s) ^ k` and norm-series
  majorant `(∑' n, ‖LSeries.term b s n‖) ^ k`.
* `ModularSymbols.LandauDirichlet.DirichletExp.dirichletExp`: the formal Dirichlet exponential of
  `b : ℕ → ℂ`.
* `ModularSymbols.LandauDirichlet.DirichletExp.dirichletExp_add` and `convPow_dirichletExp`:
  formal convolution multiplicativity and convolution-power scaling law.
* `ModularSymbols.LandauDirichlet.DirichletExp.LSeries_dirichletExp`: analytic exponential
  identity `LSeries (dirichletExp b) s = Complex.exp (LSeries b s)` in the domain of absolute
  convergence of `b`.
* `ModularSymbols.LandauDirichlet.DirichletExp.abscissaOfAbsConv_dirichletExp_eq`: exact equality
  of abscissae of absolute convergence for nonnegative `b` with `b 0 = 0` and `b 1 = 0`.
* `ModularSymbols.LandauDirichlet.DirichletExp.logZetaCoeff` and `logDirichletCoeff`:
  prime-power logarithmic witnesses recovering `ArithmeticFunction.zeta` and Dirichlet characters.
* `ModularSymbols.LandauDirichlet.DirichletExp.singleTwoCoeff` and
  `unit_vanishing_sharp_at_delta`: dyadic-atom witness and sharpness of the hypothesis `b 1 = 0`.
-/

@[expose] public section

open scoped LSeries.notation ComplexOrder

namespace ModularSymbols.LandauDirichlet.DirichletExp

/-!
### 1. Iterated Dirichlet convolution and the `ArithmeticFunction` bridge
-/

/-- The `k`-fold iterated Dirichlet convolution power of `b : ℕ → ℂ`, with `0`-th power equal to
the Dirichlet multiplicative identity `LSeries.delta`. -/
noncomputable def convPow (b : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => LSeries.delta
  | k + 1 => convPow b k ⍟ b

/-- Zeroth iterated Dirichlet convolution equals `LSeries.delta`. -/
@[simp]
theorem convPow_zero (b : ℕ → ℂ) : convPow b 0 = LSeries.delta := rfl

/-- Successor step for iterated Dirichlet convolution. -/
@[simp]
theorem convPow_succ (b : ℕ → ℂ) (k : ℕ) : convPow b (k + 1) = convPow b k ⍟ b := rfl

private theorem convolution_apply (f g : ℕ → ℂ) (n : ℕ) :
    (f ⍟ g) n = ∑ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2 :=
  congrFun (LSeries.convolution_def f g) n

@[local simp] private theorem delta_apply_zero : LSeries.delta 0 = 0 := rfl

@[local simp] private theorem delta_apply_one : LSeries.delta 1 = 1 := rfl

private theorem delta_apply_of_ne_one {n : ℕ} (hn : n ≠ 1) : LSeries.delta n = 0 :=
  ite_eq_right hn

private theorem delta_nonneg : (0 : ℕ → ℂ) ≤ LSeries.delta := by
  intro n
  change (0 : ℂ) ≤ LSeries.delta n
  unfold LSeries.delta
  split_ifs
  · exact zero_le_one
  · exact le_rfl

@[local simp]
private theorem toArithmeticFunction_delta :
    toArithmeticFunction LSeries.delta = (1 : ArithmeticFunction ℂ) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn₀
  · simp [toArithmeticFunction]
  · rcases eq_or_ne n 1 with rfl | hn₁
    · simp [toArithmeticFunction]
    · simp [toArithmeticFunction, hn₀, LSeries.delta, hn₁]

@[local simp]
private theorem toArithmeticFunction_zero :
    toArithmeticFunction (0 : ℕ → ℂ) = (0 : ArithmeticFunction ℂ) := by
  ext n
  simp [toArithmeticFunction]

private theorem toArithmeticFunction_add (f g : ℕ → ℂ) :
    toArithmeticFunction (f + g) = toArithmeticFunction f + toArithmeticFunction g := by
  ext n
  change toArithmeticFunction (f + g) n = toArithmeticFunction f n + toArithmeticFunction g n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [toArithmeticFunction]
  · simp [toArithmeticFunction, hn]

private theorem coe_toArithmeticFunction_of_apply_zero {b : ℕ → ℂ} (hb₀ : b 0 = 0) :
    ⇑(toArithmeticFunction b) = b := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [toArithmeticFunction, hb₀]
  · simp [toArithmeticFunction, hn]

/-- Every iterated Dirichlet convolution power `convPow b k` agrees with the `k`-th power of
`toArithmeticFunction b` in the commutative ring `ArithmeticFunction ℂ`. -/
theorem convPow_eq_toArithmeticFunction_pow (b : ℕ → ℂ) (k : ℕ) :
    convPow b k = ⇑(toArithmeticFunction b ^ k) := by
  induction k with
  | zero =>
    ext n
    rcases eq_or_ne n 1 with rfl | hn
    · simp [LSeries.delta]
    · simp [LSeries.delta, hn]
  | succ k ih =>
    rw [convPow_succ, ih, LSeries.convolution, ArithmeticFunction.toArithmeticFunction_eq_self,
      pow_succ]

/-- Applying `toArithmeticFunction` to `convPow b k` yields `(toArithmeticFunction b) ^ k`. -/
@[simp]
theorem toArithmeticFunction_convPow (b : ℕ → ℂ) (k : ℕ) :
    toArithmeticFunction (convPow b k) = toArithmeticFunction b ^ k := by
  rw [convPow_eq_toArithmeticFunction_pow, ArithmeticFunction.toArithmeticFunction_eq_self]

/-- Every iterated Dirichlet convolution power vanishes at `0`. -/
@[simp]
theorem convPow_apply_zero (b : ℕ → ℂ) (k : ℕ) : convPow b k 0 = 0 := by
  rw [convPow_eq_toArithmeticFunction_pow]
  exact (toArithmeticFunction b ^ k).map_zero

/-- The zeroth convolution power takes value `1` at `1`. -/
@[simp]
theorem convPow_zero_apply_one (b : ℕ → ℂ) : convPow b 0 1 = 1 := rfl

@[local simp]
private theorem convolution_apply_one (f g : ℕ → ℂ) : (f ⍟ g) 1 = f 1 * g 1 := by
  rw [convolution_apply]
  simp

/-- Evaluation of `convPow b k` at `1` equals `(b 1) ^ k`. -/
theorem convPow_apply_one (b : ℕ → ℂ) (k : ℕ) : convPow b k 1 = b 1 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [convPow_succ, convolution_apply_one, ih, pow_succ]

/-- Whenever `b 1 = 0`, every positive convolution power `convPow b (k + 1)` vanishes at `1`. -/
theorem convPow_succ_apply_one {b : ℕ → ℂ} (hb₁ : b 1 = 0) (k : ℕ) :
    convPow b (k + 1) 1 = 0 := by
  rw [convPow_apply_one, hb₁, zero_pow (Nat.succ_ne_zero k)]

/-- At any nonzero index `n ≠ 0`, the first convolution power `convPow b 1 n` equals `b n`. -/
theorem convPow_one_apply_of_ne_zero (b : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    convPow b 1 n = b n := by
  rw [convPow_eq_toArithmeticFunction_pow, pow_one]
  simp [toArithmeticFunction, hn]

/-- When `b 0 = 0`, the first convolution power `convPow b 1` equals `b`. -/
theorem convPow_one {b : ℕ → ℂ} (hb₀ : b 0 = 0) : convPow b 1 = b := by
  rw [convPow_eq_toArithmeticFunction_pow, pow_one, coe_toArithmeticFunction_of_apply_zero hb₀]

/-- Addition law for exponents in iterated Dirichlet convolution. -/
theorem convPow_add (b : ℕ → ℂ) (j k : ℕ) :
    convPow b (j + k) = convPow b j ⍟ convPow b k := by
  rw [LSeries.convolution, toArithmeticFunction_convPow, toArithmeticFunction_convPow,
    ← pow_add, ← convPow_eq_toArithmeticFunction_pow]

/-- Left-convolution form of the successor step for `convPow`. -/
theorem convPow_succ_left (b : ℕ → ℂ) (k : ℕ) :
    convPow b (k + 1) = b ⍟ convPow b k := by
  rw [LSeries.convolution, toArithmeticFunction_convPow, ← pow_succ',
    ← convPow_eq_toArithmeticFunction_pow]

/-- Every positive convolution power of the zero sequence is identically zero. -/
theorem convPow_zero_seq_succ (k : ℕ) : convPow 0 (k + 1) = 0 := by
  rw [convPow_eq_toArithmeticFunction_pow, toArithmeticFunction_zero,
    zero_pow (Nat.succ_ne_zero k)]
  rfl

/-- Scalar homogeneity of iterated Dirichlet convolution. -/
theorem convPow_smul (c : ℂ) (b : ℕ → ℂ) (k : ℕ) :
    convPow (c • b) k = (c ^ k) • convPow b k := by
  induction k with
  | zero =>
    ext n
    simp
  | succ k ih =>
    ext n
    rw [convPow_succ, convPow_succ, ih, Pi.smul_apply, convolution_apply, convolution_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, pow_succ]
    ring

private theorem arithmeticFunction_sum_apply {ι : Type*} (S : Finset ι)
    (F : ι → ArithmeticFunction ℂ) (n : ℕ) :
    (∑ i ∈ S, F i) n = ∑ i ∈ S, F i n := by
  let ev : ArithmeticFunction ℂ →+ ℂ :=
    { toFun := fun f ↦ f n, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact map_sum ev F S

/-- Binomial theorem for iterated Dirichlet convolution of a sum `b₁ + b₂`. -/
theorem convPow_add_seq (b₁ b₂ : ℕ → ℂ) (k n : ℕ) :
    convPow (b₁ + b₂) k n =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℂ) * (convPow b₁ j ⍟ convPow b₂ (k - j)) n := by
  have hpow : toArithmeticFunction (b₁ + b₂) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j) • (toArithmeticFunction b₁ ^ j * toArithmeticFunction b₂ ^ (k - j)) := by
    rw [toArithmeticFunction_add, Commute.add_pow (Commute.all _ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [nsmul_eq_mul, mul_comm]
  rw [convPow_eq_toArithmeticFunction_pow, hpow, arithmeticFunction_sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconv : (convPow b₁ j ⍟ convPow b₂ (k - j)) n =
      (toArithmeticFunction b₁ ^ j * toArithmeticFunction b₂ ^ (k - j)) n := by
    rw [LSeries.convolution, toArithmeticFunction_convPow, toArithmeticFunction_convPow]
  rw [hconv]
  change ((k.choose j : ℕ) •
      (toArithmeticFunction b₁ ^ j * toArithmeticFunction b₂ ^ (k - j)) n) = _
  rw [nsmul_eq_mul]

/-!
### 2. Dyadic support bound, finite-support nilpotence, positivity, and iterated L-series
-/

/-- **Dyadic Support Bound**: if `b 1 = 0` and `convPow b k n ≠ 0`, then `2 ^ k ≤ n`. -/
theorem two_pow_le_of_convPow_ne_zero {b : ℕ → ℂ} (hb₁ : b 1 = 0) :
    ∀ {k n : ℕ}, convPow b k n ≠ 0 → 2 ^ k ≤ n
  | 0, n, h => by
    rw [convPow_zero] at h
    rcases eq_or_ne n 0 with rfl | hn₀
    · exact absurd rfl h
    · exact Nat.one_le_iff_ne_zero.mpr hn₀
  | k + 1, n, h => by
    rw [convPow_succ, convolution_apply] at h
    obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hp_prod : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp_mem).1
    have hp_nz : p.1 ≠ 0 ∧ p.2 ≠ 0 := Nat.ne_zero_of_mem_divisorsAntidiagonal hp_mem
    have hk_le : 2 ^ k ≤ p.1 := two_pow_le_of_convPow_ne_zero hb₁ (left_ne_zero_of_mul hp_ne)
    have hp₂_ne_one : p.2 ≠ 1 := fun hp₂_eq ↦
      right_ne_zero_of_mul hp_ne (hp₂_eq.symm ▸ hb₁)
    have hp₂_ge_two : 2 ≤ p.2 := by
      have hp₂_pos : 1 ≤ p.2 := Nat.one_le_iff_ne_zero.mpr hp_nz.2
      omega
    calc
      2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      _ ≤ p.1 * p.2 := Nat.mul_le_mul hk_le hp₂_ge_two
      _ = n := hp_prod

/-- If `b 1 = 0`, then `convPow b k n = 0` whenever `n < 2 ^ k`. -/
theorem convPow_eq_zero_of_lt_two_pow {b : ℕ → ℂ} (hb₁ : b 1 = 0) {k n : ℕ}
    (h : n < 2 ^ k) : convPow b k n = 0 := by
  by_contra hne
  exact (not_le_of_gt h) (two_pow_le_of_convPow_ne_zero hb₁ hne)

/-- Pointwise nilpotence at fixed `n`: if `b 1 = 0`, then `convPow b k n = 0` whenever `n < k`. -/
theorem convPow_eq_zero_of_lt {b : ℕ → ℂ} (hb₁ : b 1 = 0) {k n : ℕ}
    (h : n < k) : convPow b k n = 0 :=
  convPow_eq_zero_of_lt_two_pow hb₁ (lt_trans h k.lt_two_pow_self)

/-- Joint dyadic vanishing for a convolution `convPow b₁ i ⍟ convPow b₂ j` when `b₁ 1 = 0` and
`b₂ 1 = 0`: the `n`-th coefficient vanishes whenever `n < 2 ^ (i + j)`. -/
theorem convPow_convolution_eq_zero_of_lt_two_pow {b₁ b₂ : ℕ → ℂ}
    (hb₁ : b₁ 1 = 0) (hb₂ : b₂ 1 = 0) {i j n : ℕ} (h : n < 2 ^ (i + j)) :
    (convPow b₁ i ⍟ convPow b₂ j) n = 0 := by
  rw [convolution_apply]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  by_contra hp_ne
  have hp_prod : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
  have hi : 2 ^ i ≤ p.1 := two_pow_le_of_convPow_ne_zero hb₁ (left_ne_zero_of_mul hp_ne)
  have hj : 2 ^ j ≤ p.2 := two_pow_le_of_convPow_ne_zero hb₂ (right_ne_zero_of_mul hp_ne)
  have hle : 2 ^ (i + j) ≤ n := by
    calc
      2 ^ (i + j) = 2 ^ i * 2 ^ j := pow_add 2 i j
      _ ≤ p.1 * p.2 := Nat.mul_le_mul hi hj
      _ = n := hp_prod
  exact (not_le_of_gt h) hle

private theorem convolution_nonneg {f g : ℕ → ℂ} (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ f ⍟ g := by
  intro n
  change (0 : ℂ) ≤ (f ⍟ g) n
  rw [convolution_apply]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)

/-- Iterated Dirichlet convolution preserves pointwise nonnegativity in `ComplexOrder`. -/
theorem convPow_nonneg {b : ℕ → ℂ} (hb : 0 ≤ b) (k : ℕ) : 0 ≤ convPow b k := by
  induction k with
  | zero => exact delta_nonneg
  | succ k ih => exact convolution_nonneg ih hb

private theorem convolution_mono {f₁ f₂ g₁ g₂ : ℕ → ℂ}
    (hf₁ : 0 ≤ f₁) (hg₂ : 0 ≤ g₂) (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    f₁ ⍟ g₁ ≤ f₂ ⍟ g₂ := by
  intro n
  rw [convolution_apply, convolution_apply]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  calc
    f₁ p.1 * g₁ p.2 ≤ f₁ p.1 * g₂ p.2 := mul_le_mul_of_nonneg_left (hg p.2) (hf₁ p.1)
    _ ≤ f₂ p.1 * g₂ p.2 := mul_le_mul_of_nonneg_right (hf p.1) (hg₂ p.2)

/-- Monotonicity of `convPow` on the nonnegative cone in `ComplexOrder`. -/
theorem convPow_mono {b₁ b₂ : ℕ → ℂ} (hb₁ : 0 ≤ b₁) (h : b₁ ≤ b₂) (k : ℕ) :
    convPow b₁ k ≤ convPow b₂ k := by
  have hb₂ : 0 ≤ b₂ := le_trans hb₁ h
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact convolution_mono (convPow_nonneg hb₁ k) hb₂ ih h

private theorem LSeriesSummable_delta (s : ℂ) : LSeriesSummable LSeries.delta s := by
  rw [LSeriesSummable]
  have hterm : LSeries.term LSeries.delta s = fun n ↦ if n = 1 then (1 : ℂ) else 0 :=
    funext (LSeries.term_delta s)
  rw [hterm]
  exact summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ite_eq_right (by simpa using hn)

private theorem tsum_norm_term_delta (s : ℂ) :
    (∑' n : ℕ, ‖LSeries.term LSeries.delta s n‖) = 1 := by
  have hterm : (fun n : ℕ ↦ ‖LSeries.term LSeries.delta s n‖) =
      fun n : ℕ ↦ if n = 1 then (1 : ℝ) else 0 := by
    ext n
    rw [LSeries.term_delta]
    split_ifs
    · simp
    · simp
  rw [hterm, tsum_ite_eq]

private noncomputable def normSeq (f : ℕ → ℂ) (n : ℕ) : ℂ := (‖f n‖ : ℂ)

private theorem term_normSeq_eq (f : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    LSeries.term (normSeq f) (s.re : ℂ) n = (‖LSeries.term f s n‖ : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.norm_term_eq, ite_eq_right hn, normSeq,
      Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]

private theorem LSeriesSummable_normSeq_iff (f : ℕ → ℂ) (s : ℂ) :
    LSeriesSummable (normSeq f) (s.re : ℂ) ↔ LSeriesSummable f s := by
  rw [LSeriesSummable, funext (term_normSeq_eq f s), Complex.summable_ofReal, summable_norm_iff]
  rfl

private theorem LSeries_normSeq_eq (f : ℕ → ℂ) (s : ℂ) :
    LSeries (normSeq f) (s.re : ℂ) = ((∑' n : ℕ, ‖LSeries.term f s n‖ : ℝ) : ℂ) := by
  rw [LSeries, funext (term_normSeq_eq f s), Complex.ofReal_tsum]

private theorem tsum_norm_term_convolution_le {f g : ℕ → ℂ} {s : ℂ}
    (hf : LSeriesSummable f s) (hg : LSeriesSummable g s) :
    (∑' n : ℕ, ‖LSeries.term (f ⍟ g) s n‖) ≤
      (∑' n : ℕ, ‖LSeries.term f s n‖) * (∑' n : ℕ, ‖LSeries.term g s n‖) := by
  have hf_ns : LSeriesSummable (normSeq f) (s.re : ℂ) := (LSeriesSummable_normSeq_iff f s).mpr hf
  have hg_ns : LSeriesSummable (normSeq g) (s.re : ℂ) := (LSeriesSummable_normSeq_iff g s).mpr hg
  have hfg_ns : LSeriesSummable (normSeq f ⍟ normSeq g) (s.re : ℂ) := hf_ns.convolution hg_ns
  have hpointwise : ∀ n : ℕ,
      ‖LSeries.term (f ⍟ g) s n‖ ≤ ‖LSeries.term (normSeq f ⍟ normSeq g) (s.re : ℂ) n‖ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right hn, ite_eq_right hn]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) s.re)
      rw [convolution_apply, convolution_apply]
      have hcast : (∑ p ∈ n.divisorsAntidiagonal, normSeq f p.1 * normSeq g p.2) =
          ((∑ p ∈ n.divisorsAntidiagonal, ‖f p.1‖ * ‖g p.2‖ : ℝ) : ℂ) := by simp [normSeq]
      have hsum_nonneg : 0 ≤ ∑ p ∈ n.divisorsAntidiagonal, ‖f p.1‖ * ‖g p.2‖ :=
        Finset.sum_nonneg fun p _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [hcast, Complex.norm_of_nonneg hsum_nonneg]
      exact (norm_sum_le _ _).trans_eq
        (Finset.sum_congr rfl fun p _ ↦ norm_mul (f p.1) (g p.2))
  have hle := ((hf.convolution hg).norm).tsum_le_tsum hpointwise hfg_ns.norm
  have hconv_val :
      (∑' n : ℕ, ‖LSeries.term (normSeq f ⍟ normSeq g) (s.re : ℂ) n‖) =
        (∑' n : ℕ, ‖LSeries.term f s n‖) * (∑' n : ℕ, ‖LSeries.term g s n‖) := by
    have hnonneg : 0 ≤ normSeq f ⍟ normSeq g :=
      convolution_nonneg
        (fun n ↦ Complex.zero_le_real.mpr (norm_nonneg _))
        (fun n ↦ Complex.zero_le_real.mpr (norm_nonneg _))
    have hterm_eq : ∀ n : ℕ,
        (‖LSeries.term (normSeq f ⍟ normSeq g) (s.re : ℂ) n‖ : ℂ) =
          LSeries.term (normSeq f ⍟ normSeq g) (s.re : ℂ) n := by
      intro n
      have htn := LSeries.term_nonneg (hnonneg n) s.re
      rw [← Complex.re_eq_norm.mpr htn, ← Complex.eq_re_of_ofReal_le (r := 0) (by simpa using htn)]
    have htsum_c :
        ((∑' n : ℕ, ‖LSeries.term (normSeq f ⍟ normSeq g) (s.re : ℂ) n‖ : ℝ) : ℂ) =
          LSeries (normSeq f ⍟ normSeq g) (s.re : ℂ) := by
      rw [Complex.ofReal_tsum, LSeries]
      exact tsum_congr hterm_eq
    rw [LSeries_convolution' hf_ns hg_ns, LSeries_normSeq_eq, LSeries_normSeq_eq,
      ← Complex.ofReal_mul] at htsum_c
    exact Complex.ofReal_injective htsum_c
  exact hle.trans_eq hconv_val

/-- If `b` is `LSeriesSummable` at `s`, then every convolution power `convPow b k` is
`LSeriesSummable` at `s`. -/
theorem LSeriesSummable_convPow {b : ℕ → ℂ} {s : ℂ} (hb : LSeriesSummable b s) (k : ℕ) :
    LSeriesSummable (convPow b k) s := by
  induction k with
  | zero => exact LSeriesSummable_delta s
  | succ k ih => exact ih.convolution hb

/-- `LSeriesHasSum` for `convPow b k`: if `L b s` has sum `a`, then `L (convPow b k) s` has sum
`a ^ k`. -/
theorem LSeriesHasSum_convPow {b : ℕ → ℂ} {s a : ℂ} (hb : LSeriesHasSum b s a) (k : ℕ) :
    LSeriesHasSum (convPow b k) s (a ^ k) := by
  induction k with
  | zero =>
    rw [convPow_zero, pow_zero, LSeriesHasSum_iff]
    exact ⟨LSeriesSummable_delta s, congrFun LSeries_delta s⟩
  | succ k ih =>
    rw [convPow_succ, pow_succ]
    exact ih.convolution hb

/-- Multiplicativity of `LSeries` on iterated Dirichlet convolution powers:
`LSeries (convPow b k) s = (LSeries b s) ^ k` whenever `LSeriesSummable b s`. -/
theorem LSeries_convPow {b : ℕ → ℂ} {s : ℂ} (hb : LSeriesSummable b s) (k : ℕ) :
    LSeries (convPow b k) s = LSeries b s ^ k :=
  (LSeriesHasSum_convPow hb.LSeriesHasSum k).LSeries_eq

/-- Norm-series bound for iterated Dirichlet convolution powers:
`∑' n, ‖LSeries.term (convPow b k) s n‖ ≤ (∑' n, ‖LSeries.term b s n‖) ^ k`. -/
theorem tsum_norm_term_convPow_le {b : ℕ → ℂ} {s : ℂ} (hb : LSeriesSummable b s) (k : ℕ) :
    (∑' n : ℕ, ‖LSeries.term (convPow b k) s n‖) ≤
      (∑' n : ℕ, ‖LSeries.term b s n‖) ^ k := by
  induction k with
  | zero => rw [convPow_zero, pow_zero, tsum_norm_term_delta]
  | succ k ih =>
    rw [convPow_succ, pow_succ]
    have hstep := tsum_norm_term_convolution_le (LSeriesSummable_convPow hb k) hb
    exact hstep.trans (mul_le_mul_of_nonneg_right ih (tsum_nonneg fun _ ↦ norm_nonneg _))

/-!
### 3. The formal Dirichlet exponential `dirichletExp`
-/

/-- **The Formal Dirichlet Exponential**: for `b : ℕ → ℂ`, `dirichletExp b 0 = 0` and for `n ≥ 1`,
`dirichletExp b n = ∑ k ∈ Finset.range (n + 1), (k ! : ℂ)⁻¹ * convPow b k n`. When `b 1 = 0`, all
terms with `k > n` vanish identically, so this finite polynomial sum equals the full formal
exponential series at index `n`. -/
noncomputable def dirichletExp (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ∑ k ∈ Finset.range (n + 1), (k.factorial : ℂ)⁻¹ * convPow b k n

/-- Unfolded definition of `dirichletExp`. -/
theorem dirichletExp_def (b : ℕ → ℂ) (n : ℕ) :
    dirichletExp b n =
      if n = 0 then 0 else ∑ k ∈ Finset.range (n + 1), (k.factorial : ℂ)⁻¹ * convPow b k n :=
  rfl

/-- `dirichletExp b` vanishes at `0`. -/
@[simp]
theorem dirichletExp_apply_zero (b : ℕ → ℂ) : dirichletExp b 0 = 0 := rfl

/-- Explicit finite-sum formula for `dirichletExp b n` when `n ≠ 0`. -/
theorem dirichletExp_of_ne_zero (b : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    dirichletExp b n = ∑ k ∈ Finset.range (n + 1), (k.factorial : ℂ)⁻¹ * convPow b k n :=
  ite_eq_right hn

/-- Whenever `b 1 = 0`, the unit coefficient of `dirichletExp b` equals `1`. -/
theorem dirichletExp_apply_one {b : ℕ → ℂ} (hb₁ : b 1 = 0) : dirichletExp b 1 = 1 := by
  rw [dirichletExp_of_ne_zero b one_ne_zero, Finset.sum_range_succ, Finset.sum_range_one]
  rw [convPow_zero_apply_one, convPow_apply_one, hb₁]
  simp

/-- The formal Dirichlet exponential of the zero sequence is the multiplicative identity
`LSeries.delta`. -/
@[simp]
theorem dirichletExp_zero : dirichletExp 0 = LSeries.delta := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn₀
  · simp
  · rcases eq_or_ne n 1 with rfl | hn₁
    · rw [dirichletExp_apply_one rfl, delta_apply_one]
    · rw [dirichletExp_of_ne_zero 0 hn₀, delta_apply_of_ne_one hn₁]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      cases k with
      | zero => simp [delta_apply_of_ne_one hn₁]
      | succ k =>
        rw [convPow_zero_seq_succ]
        simp

/-- Upper-limit stability: when `b 1 = 0`, replacing `Finset.range (n + 1)` by
`Finset.range (N + 1)` for any `N ≥ n` leaves the sum unchanged (including at `n = 0`). -/
theorem dirichletExp_eq_sum_range_of_le {b : ℕ → ℂ} (hb₁ : b 1 = 0) {n N : ℕ} (hnN : n ≤ N) :
    dirichletExp b n = ∑ k ∈ Finset.range (N + 1), (k.factorial : ℂ)⁻¹ * convPow b k n := by
  rcases eq_or_ne n 0 with rfl | hn₀
  · simp
  · rw [dirichletExp_of_ne_zero b hn₀]
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hnN 1)) fun k _ hk_not ↦ ?_
    rw [Finset.mem_range, not_lt] at hk_not
    rw [convPow_eq_zero_of_lt hb₁ (Nat.lt_of_succ_le hk_not), mul_zero]

/-- When `b 1 = 0`, the infinite `k`-series `(k ! : ℂ)⁻¹ * convPow b k n` is finitely supported
and hence summable for every `n : ℕ`. -/
theorem summable_inv_factorial_mul_convPow {b : ℕ → ℂ} (hb₁ : b 1 = 0) (n : ℕ) :
    Summable fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * convPow b k n := by
  refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [convPow_eq_zero_of_lt hb₁ (Nat.lt_of_succ_le hk), mul_zero]

/-- When `b 1 = 0`, the finite polynomial definition `dirichletExp b n` agrees identically with the
infinite `tsum` over all `k : ℕ`. -/
theorem dirichletExp_eq_tsum {b : ℕ → ℂ} (hb₁ : b 1 = 0) (n : ℕ) :
    dirichletExp b n = ∑' k : ℕ, (k.factorial : ℂ)⁻¹ * convPow b k n := by
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · exact dirichletExp_eq_sum_range_of_le hb₁ le_rfl
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [convPow_eq_zero_of_lt hb₁ (Nat.lt_of_succ_le hk), mul_zero]

private theorem inv_factorial_complex_nonneg (k : ℕ) : (0 : ℂ) ≤ (k.factorial : ℂ)⁻¹ := by
  have hcast : ((k.factorial : ℂ)⁻¹) = (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [hcast, Complex.zero_le_real]
  positivity

/-- **Nonnegativity Preservation**: if `0 ≤ b` in `ComplexOrder`, then `0 ≤ dirichletExp b`. -/
theorem dirichletExp_nonneg {b : ℕ → ℂ} (hb : 0 ≤ b) : 0 ≤ dirichletExp b := by
  intro n
  change (0 : ℂ) ≤ dirichletExp b n
  unfold dirichletExp
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (inv_factorial_complex_nonneg k) (convPow_nonneg hb k n)

/-- Monotonicity of `dirichletExp` on the nonnegative cone in `ComplexOrder`. -/
theorem dirichletExp_mono {b₁ b₂ : ℕ → ℂ} (hb₁ : 0 ≤ b₁) (h : b₁ ≤ b₂) :
    dirichletExp b₁ ≤ dirichletExp b₂ := by
  intro n
  unfold dirichletExp
  split_ifs
  · exact le_rfl
  · exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (convPow_mono hb₁ h k n) (inv_factorial_complex_nonneg k)

private theorem single_le_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ j ∈ s, 0 ≤ f j) {i : ι} (hi : i ∈ s) :
    f i ≤ ∑ j ∈ s, f j := by
  classical
  rw [← Finset.add_sum_erase s f hi]
  have hrest : 0 ≤ ∑ j ∈ s.erase i, f j :=
    Finset.sum_nonneg fun j hj ↦ hf j (Finset.mem_of_mem_erase hj)
  simpa using add_le_add_left hrest (f i)

/-- Single-term lower bound in `ComplexOrder`: when `0 ≤ b` and `b 1 = 0`, for every `k ≥ 1` and
every `n : ℕ`, `(k ! : ℂ)⁻¹ * convPow b k n ≤ dirichletExp b n`. -/
theorem inv_factorial_mul_convPow_le_dirichletExp {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₁ : b 1 = 0)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (k.factorial : ℂ)⁻¹ * convPow b k n ≤ dirichletExp b n := by
  rcases eq_or_ne n 0 with rfl | hn₀
  · rw [convPow_eq_zero_of_lt hb₁ hk, mul_zero, dirichletExp_apply_zero]
  · rcases le_or_gt k n with hkn | hnk
    · rw [dirichletExp_of_ne_zero b hn₀]
      refine single_le_sum_complex (Finset.range (n + 1))
        (fun j ↦ (j.factorial : ℂ)⁻¹ * convPow b j n) (fun j _ ↦ ?_)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
      exact mul_nonneg (inv_factorial_complex_nonneg j) (convPow_nonneg hb j n)
    · rw [convPow_eq_zero_of_lt hb₁ hnk, mul_zero]
      exact dirichletExp_nonneg hb n

/-- Single-term real-part lower bound: when `0 ≤ b` and `b 1 = 0`, for every `k ≥ 1` and `n : ℕ`,
`(k ! : ℝ)⁻¹ * (convPow b k n).re ≤ (dirichletExp b n).re`. -/
theorem inv_factorial_mul_re_convPow_le_re_dirichletExp {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₁ : b 1 = 0)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (k.factorial : ℝ)⁻¹ * (convPow b k n).re ≤ (dirichletExp b n).re := by
  have hre := (Complex.le_def.mp (inv_factorial_mul_convPow_le_dirichletExp hb hb₁ hk n)).1
  have hcast : ((k.factorial : ℂ)⁻¹ * convPow b k n).re =
      (k.factorial : ℝ)⁻¹ * (convPow b k n).re := by
    have hinv : ((k.factorial : ℂ)⁻¹) = (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [hinv, Complex.re_ofReal_mul]
  rwa [hcast] at hre

/-- Linear dominated lower bound for `n ≥ 2` without boundary hypotheses on `b 0` or `b 1`:
if `0 ≤ b` and `2 ≤ n`, then `b n ≤ dirichletExp b n` in `ComplexOrder`. -/
theorem le_dirichletExp_of_two_le {b : ℕ → ℂ} (hb : 0 ≤ b) {n : ℕ} (hn : 2 ≤ n) :
    b n ≤ dirichletExp b n := by
  have hn₀ : n ≠ 0 := by omega
  rw [dirichletExp_of_ne_zero b hn₀]
  have hterm : ((1 : ℕ).factorial : ℂ)⁻¹ * convPow b 1 n = b n := by
    rw [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, convPow_one_apply_of_ne_zero b hn₀]
  rw [← hterm]
  refine single_le_sum_complex (Finset.range (n + 1))
    (fun j ↦ (j.factorial : ℂ)⁻¹ * convPow b j n) (fun j _ ↦ ?_)
    (Finset.mem_range.mpr (by omega))
  exact mul_nonneg (inv_factorial_complex_nonneg j) (convPow_nonneg hb j n)

/-- Real-part linear lower bound for `n ≥ 2`: if `0 ≤ b` and `2 ≤ n`, then
`(b n).re ≤ (dirichletExp b n).re`. -/
theorem re_le_re_dirichletExp_of_two_le {b : ℕ → ℂ} (hb : 0 ≤ b) {n : ℕ} (hn : 2 ≤ n) :
    (b n).re ≤ (dirichletExp b n).re :=
  (Complex.le_def.mp (le_dirichletExp_of_two_le hb hn)).1

/-- **Global Linear Dominated Lower Bound (`k = 1` term)**: when `0 ≤ b`, `b 0 = 0`, and `b 1 = 0`,
we have `b ≤ dirichletExp b` pointwise on all of `ℕ` in `ComplexOrder`. -/
theorem le_dirichletExp {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0) :
    b ≤ dirichletExp b := by
  intro n
  have h1 := inv_factorial_mul_convPow_le_dirichletExp hb hb₁ le_rfl n
  rwa [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, convPow_one hb₀] at h1

/-- Pointwise real-part linear lower bound: when `0 ≤ b`, `b 0 = 0`, and `b 1 = 0`,
`(b n).re ≤ (dirichletExp b n).re` for every `n : ℕ`. -/
theorem re_le_re_dirichletExp {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0) (n : ℕ) :
    (b n).re ≤ (dirichletExp b n).re :=
  (Complex.le_def.mp (le_dirichletExp hb hb₀ hb₁ n)).1

/-- Pointwise norm domination: when `0 ≤ b`, `b 0 = 0`, and `b 1 = 0`,
`‖b n‖ ≤ ‖dirichletExp b n‖` for every `n : ℕ`. -/
theorem norm_le_norm_dirichletExp {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0)
    (n : ℕ) : ‖b n‖ ≤ ‖dirichletExp b n‖ := by
  rw [← Complex.re_eq_norm.mpr (hb n), ← Complex.re_eq_norm.mpr (dirichletExp_nonneg hb n)]
  exact re_le_re_dirichletExp hb hb₀ hb₁ n

private theorem inv_factorial_mul_inv_factorial_eq (i j : ℕ) :
    ((i.factorial : ℂ)⁻¹) * ((j.factorial : ℂ)⁻¹) =
      (((i + j).factorial : ℂ)⁻¹) * ((i + j).choose i : ℂ) := by
  have hchoose : (i + j).choose i * i.factorial * j.factorial = (i + j).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rwa [Nat.add_sub_cancel_left] at h
  have hchoose_c :
      (((i + j).choose i : ℂ) * ((i.factorial : ℂ) * (j.factorial : ℂ))) =
        ((i + j).factorial : ℂ) := by
    rw [← mul_assoc]
    exact_mod_cast hchoose
  have hi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hij : ((i + j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + j))
  refine mul_right_cancel₀ (mul_ne_zero hi hj) ?_
  calc
    (i.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹ * ((i.factorial : ℂ) * (j.factorial : ℂ)) =
        ((i.factorial : ℂ)⁻¹ * (i.factorial : ℂ)) *
          ((j.factorial : ℂ)⁻¹ * (j.factorial : ℂ)) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hi, inv_mul_cancel₀ hj, mul_one]
    _ = ((i + j).factorial : ℂ)⁻¹ * ((i + j).factorial : ℂ) := (inv_mul_cancel₀ hij).symm
    _ = ((i + j).factorial : ℂ)⁻¹ *
          (((i + j).choose i : ℂ) * ((i.factorial : ℂ) * (j.factorial : ℂ))) := by
      rw [hchoose_c]
    _ = ((i + j).factorial : ℂ)⁻¹ * ((i + j).choose i : ℂ) *
          ((i.factorial : ℂ) * (j.factorial : ℂ)) := by ring

/-- **Convolution Multiplicativity (General Form)**: whenever `b₁ 1 = 0` and `b₂ 1 = 0`, the formal
Dirichlet exponential converts pointwise addition into Dirichlet convolution:
`dirichletExp (b₁ + b₂) = dirichletExp b₁ ⍟ dirichletExp b₂`. -/
theorem dirichletExp_add_of_apply_one_eq_zero {b₁ b₂ : ℕ → ℂ}
    (hb₁ : b₁ 1 = 0) (hb₂ : b₂ 1 = 0) :
    dirichletExp (b₁ + b₂) = dirichletExp b₁ ⍟ dirichletExp b₂ := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn₀
  · simp
  · rw [convolution_apply]
    have hrewrite :
        (∑ p ∈ n.divisorsAntidiagonal, dirichletExp b₁ p.1 * dirichletExp b₂ p.2) =
          ∑ p ∈ n.divisorsAntidiagonal,
            (∑ i ∈ Finset.range (n + 1), (i.factorial : ℂ)⁻¹ * convPow b₁ i p.1) *
              (∑ j ∈ Finset.range (n + 1), (j.factorial : ℂ)⁻¹ * convPow b₂ j p.2) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp₁_le : p.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn₀)
        (Nat.fst_mem_divisors_of_mem_antidiagonal hp |> Nat.dvd_of_mem_divisors)
      have hp₂_le : p.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn₀)
        (Nat.snd_mem_divisors_of_mem_antidiagonal hp |> Nat.dvd_of_mem_divisors)
      rw [dirichletExp_eq_sum_range_of_le hb₁ hp₁_le, dirichletExp_eq_sum_range_of_le hb₂ hp₂_le]
    rw [hrewrite]
    have hswap :
        (∑ p ∈ n.divisorsAntidiagonal,
          (∑ i ∈ Finset.range (n + 1), (i.factorial : ℂ)⁻¹ * convPow b₁ i p.1) *
            (∑ j ∈ Finset.range (n + 1), (j.factorial : ℂ)⁻¹ * convPow b₂ j p.2)) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (i.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹ * (convPow b₁ i ⍟ convPow b₂ j) n := by
      simp_rw [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [convolution_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hswap]
    let termIJ : ℕ → ℕ → ℂ := fun i j ↦
      (i.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹ * (convPow b₁ i ⍟ convPow b₂ j) n
    change _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), termIJ i j
    have htriangle :
        (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), termIJ i j) =
          ∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal k, termIJ p.1 p.2 := by
      rw [← Finset.sum_product']
      let S := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
      let T := (Finset.range (n + 1)).biUnion Finset.antidiagonal
      have hT_sub : T ⊆ S := by
        intro p hp
        rw [Finset.mem_biUnion] at hp
        obtain ⟨k, hk_mem, hpk⟩ := hp
        rw [Finset.mem_range] at hk_mem
        rw [Finset.mem_antidiagonal] at hpk
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
      have h_eq : (∑ p ∈ S, termIJ p.1 p.2) = ∑ p ∈ T, termIJ p.1 p.2 := by
        refine (Finset.sum_subset hT_sub fun p _ hp_not ↦ ?_).symm
        have hgt : n < p.1 + p.2 := by
          by_contra hle
          exact hp_not (Finset.mem_biUnion.mpr
            ⟨p.1 + p.2, Finset.mem_range.mpr (by omega), Finset.mem_antidiagonal.mpr rfl⟩)
        have hvan : (convPow b₁ p.1 ⍟ convPow b₂ p.2) n = 0 :=
          convPow_convolution_eq_zero_of_lt_two_pow hb₁ hb₂
            (lt_trans hgt (p.1 + p.2).lt_two_pow_self)
        simp [termIJ, hvan]
      rw [h_eq, Finset.sum_biUnion]
      intro k₁ _ k₂ _ hk_ne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hk_ne ?_
      rw [Finset.mem_antidiagonal] at hp₁ hp₂
      exact hp₁.symm.trans hp₂
    rw [htriangle, dirichletExp_of_ne_zero (b₁ + b₂) hn₀]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ termIJ i j) k]
    rw [convPow_add_seq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i + (k - i) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hfac := inv_factorial_mul_inv_factorial_eq i (k - i)
    rw [hik] at hfac
    dsimp [termIJ]
    rw [hfac]
    ring

/-- **Convolution Multiplicativity**: when `b₁` and `b₂` vanish at `0` and `1`, we have
`dirichletExp (b₁ + b₂) = dirichletExp b₁ ⍟ dirichletExp b₂`. -/
theorem dirichletExp_add {b₁ b₂ : ℕ → ℂ}
    (hb₁₀ : b₁ 0 = 0) (hb₁₁ : b₁ 1 = 0) (hb₂₀ : b₂ 0 = 0) (hb₂₁ : b₂ 1 = 0) :
    dirichletExp (b₁ + b₂) = dirichletExp b₁ ⍟ dirichletExp b₂ := by
  rw [← coe_toArithmeticFunction_of_apply_zero hb₁₀,
    ← coe_toArithmeticFunction_of_apply_zero hb₂₀]
  exact dirichletExp_add_of_apply_one_eq_zero (by simpa [toArithmeticFunction] using hb₁₁)
    (by simpa [toArithmeticFunction] using hb₂₁)

/-- Dirichlet convolution invertibility of `dirichletExp b`: when `b 1 = 0`, `dirichletExp (-b)` is
the convolution inverse of `dirichletExp b`. -/
theorem dirichletExp_convolution_neg {b : ℕ → ℂ} (hb₁ : b 1 = 0) :
    dirichletExp b ⍟ dirichletExp (-b) = LSeries.delta := by
  have hneg₁ : (-b) 1 = 0 := by simp [hb₁]
  rw [← dirichletExp_add_of_apply_one_eq_zero hb₁ hneg₁, add_neg_cancel, dirichletExp_zero]

/-- **Iterated Convolution Power Law for `dirichletExp`**: when `b 1 = 0`, the `m`-th Dirichlet
convolution power of `dirichletExp b` equals `dirichletExp ((m : ℂ) • b)`. -/
theorem convPow_dirichletExp {b : ℕ → ℂ} (hb₁ : b 1 = 0) (m : ℕ) :
    convPow (dirichletExp b) m = dirichletExp ((m : ℂ) • b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm₁ : ((m : ℂ) • b) 1 = 0 := by simp [hb₁]
    have hsmul : (((m + 1 : ℕ) : ℂ) • b) = (m : ℂ) • b + b := by
      ext n
      simp [Nat.cast_add, add_mul]
    rw [convPow_succ, ih, hsmul, dirichletExp_add_of_apply_one_eq_zero hm₁ hb₁]

/-- **Canonical `m`-th Dirichlet Convolution Root**: for `b 1 = 0` and `m ≠ 0`,
`dirichletExp (((m : ℂ)⁻¹) • b)` is an exact `m`-th Dirichlet convolution root of `dirichletExp b`,
inheriting nonnegativity whenever `0 ≤ b`. -/
theorem convPow_dirichletExp_inv_natCast {b : ℕ → ℂ} (hb₁ : b 1 = 0) {m : ℕ} (hm : m ≠ 0) :
    convPow (dirichletExp ((m : ℂ)⁻¹ • b)) m = dirichletExp b := by
  have hsmul₁ : (((m : ℂ)⁻¹) • b) 1 = 0 := by simp [hb₁]
  rw [convPow_dirichletExp hsmul₁ m, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm),
    one_smul]

/-- Finite-sum homomorphism into the `ArithmeticFunction ℂ` convolution ring: if `b i 1 = 0` for
every `i ∈ S`, then `toArithmeticFunction (dirichletExp (∑ i ∈ S, b i))` factors as the product of
`toArithmeticFunction (dirichletExp (b i))` over `i ∈ S`. -/
theorem toArithmeticFunction_dirichletExp_sum {ι : Type*} (S : Finset ι) (b : ι → ℕ → ℂ)
    (hb₁ : ∀ i ∈ S, b i 1 = 0) :
    toArithmeticFunction (dirichletExp (∑ i ∈ S, b i)) =
      ∏ i ∈ S, toArithmeticFunction (dirichletExp (b i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha₁ : b a 1 = 0 := hb₁ a (Finset.mem_insert_self a s)
    have hs₁ : ∀ i ∈ s, b i 1 = 0 := fun i hi ↦ hb₁ i (Finset.mem_insert_of_mem hi)
    have hsum₁ : (∑ i ∈ s, b i) 1 = 0 := by
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero hs₁
    rw [Finset.sum_insert ha, dirichletExp_add_of_apply_one_eq_zero ha₁ hsum₁,
      LSeries.convolution, ArithmeticFunction.toArithmeticFunction_eq_self, ih hs₁,
      Finset.prod_insert ha]

/-!
### 4. Analytic exponential identity and exact abscissa preservation
-/

/-- Termwise series decomposition: when `b 1 = 0`, the `n`-th Dirichlet series term of
`dirichletExp b` equals `∑' k, (k ! : ℂ)⁻¹ * LSeries.term (convPow b k) s n`. -/
theorem term_dirichletExp_eq_tsum {b : ℕ → ℂ} (hb₁ : b 1 = 0) (s : ℂ) (n : ℕ) :
    LSeries.term (dirichletExp b) s n =
      ∑' k : ℕ, (k.factorial : ℂ)⁻¹ * LSeries.term (convPow b k) s n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, dirichletExp_eq_tsum hb₁ n]
    have hsum := summable_inv_factorial_mul_convPow hb₁ n
    have hdiv :
        (∑' k : ℕ, (k.factorial : ℂ)⁻¹ * convPow b k n) / (n : ℂ) ^ s =
          ∑' k : ℕ, ((k.factorial : ℂ)⁻¹ * convPow b k n) / (n : ℂ) ^ s := by
      simp_rw [div_eq_mul_inv]
      exact (hsum.tsum_mul_right _).symm
    rw [hdiv]
    exact tsum_congr fun k ↦ by rw [LSeries.term_of_ne_zero hn, mul_div_assoc]

private theorem summable_uncurry_norm_expTerm {b : ℕ → ℂ} {s : ℂ} (hs : LSeriesSummable b s) :
    Summable
      (Function.uncurry fun k n : ℕ ↦
        ‖(k.factorial : ℂ)⁻¹ * LSeries.term (convPow b k) s n‖) := by
  let g : ℕ × ℕ → ℝ := fun p ↦ ‖(p.1.factorial : ℂ)⁻¹ * LSeries.term (convPow b p.1) s p.2‖
  change Summable g
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun k ↦ ((LSeriesSummable_convPow hs k).mul_left (k.factorial : ℂ)⁻¹).norm, ?_⟩
  let M : ℝ := ∑' n : ℕ, ‖LSeries.term b s n‖
  have hdom : Summable fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * M ^ k :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) M
  refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
  have hnorm_fac : ∀ n : ℕ,
      g (k, n) = (k.factorial : ℝ)⁻¹ * ‖LSeries.term (convPow b k) s n‖ := fun n ↦ by
    dsimp [g]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
  rw [tsum_congr hnorm_fac, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_norm_term_convPow_le hs k) (by positivity)

/-- **Analytic Summability of `dirichletExp`**: if `b 1 = 0` and `b` is `LSeriesSummable` at `s`,
then `dirichletExp b` is `LSeriesSummable` at `s`. -/
theorem LSeriesSummable_dirichletExp_of_apply_one_eq_zero {b : ℕ → ℂ} (hb₁ : b 1 = 0) {s : ℂ}
    (hs : LSeriesSummable b s) : LSeriesSummable (dirichletExp b) s := by
  let F : ℕ → ℕ → ℂ := fun k n ↦ (k.factorial : ℂ)⁻¹ * LSeries.term (convPow b k) s n
  have hF : Summable (Function.uncurry F) := Summable.of_norm (summable_uncurry_norm_expTerm hs)
  rw [LSeriesSummable]
  exact hF.prod_symm.prod.congr fun n ↦ (term_dirichletExp_eq_tsum hb₁ s n).symm

/-- **Analytic Summability of `dirichletExp`**: if `b 0 = 0`, `b 1 = 0`, and `LSeriesSummable b s`,
then `LSeriesSummable (dirichletExp b) s`. -/
theorem LSeriesSummable_dirichletExp {b : ℕ → ℂ} (hb₀ : b 0 = 0) (hb₁ : b 1 = 0) {s : ℂ}
    (hs : LSeriesSummable b s) : LSeriesSummable (dirichletExp b) s := by
  rw [← coe_toArithmeticFunction_of_apply_zero hb₀] at hs ⊢
  exact LSeriesSummable_dirichletExp_of_apply_one_eq_zero
    (by simpa [toArithmeticFunction] using hb₁) hs

/-- **Exponential Norm-Series Majorant**: if `b 0 = 0`, `b 1 = 0`, and `LSeriesSummable b s`, then
`∑' n, ‖LSeries.term (dirichletExp b) s n‖ ≤ Real.exp (∑' n, ‖LSeries.term b s n‖)`. -/
theorem tsum_norm_term_dirichletExp_le_exp {b : ℕ → ℂ} (hb₀ : b 0 = 0) (hb₁ : b 1 = 0) {s : ℂ}
    (hs : LSeriesSummable b s) :
    (∑' n : ℕ, ‖LSeries.term (dirichletExp b) s n‖) ≤
      Real.exp (∑' n : ℕ, ‖LSeries.term b s n‖) := by
  rw [← coe_toArithmeticFunction_of_apply_zero hb₀] at hs ⊢
  have hb₁' : toArithmeticFunction b 1 = 0 := by simpa [toArithmeticFunction] using hb₁
  let G : ℕ → ℕ → ℝ :=
    fun k n ↦ ‖(k.factorial : ℂ)⁻¹ * LSeries.term (convPow (toArithmeticFunction b) k) s n‖
  have hG : Summable (Function.uncurry G) := summable_uncurry_norm_expTerm hs
  have hterm_le :
      ∀ n : ℕ, ‖LSeries.term (dirichletExp (toArithmeticFunction b)) s n‖ ≤ ∑' k : ℕ, G k n :=
    fun n ↦ by
      rw [term_dirichletExp_eq_tsum hb₁' s n]
      exact norm_tsum_le_tsum_norm (hG.prod_symm.prod_factor n)
  have hstep1 :=
    ((LSeriesSummable_dirichletExp_of_apply_one_eq_zero hb₁' hs).norm).tsum_le_tsum
      hterm_le hG.prod_symm.prod
  rw [hG.tsum_comm] at hstep1
  let M : ℝ := ∑' n : ℕ, ‖LSeries.term (toArithmeticFunction b) s n‖
  have hexp_sum : Summable fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * M ^ k :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) M
  have hexp_eq : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ * M ^ k) = Real.exp M := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    rfl
  have hstep2 : (∑' k : ℕ, ∑' n : ℕ, G k n) ≤ ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * M ^ k := by
    refine hG.prod.tsum_le_tsum (fun k ↦ ?_) hexp_sum
    have hnorm_fac : ∀ n : ℕ,
        G k n = (k.factorial : ℝ)⁻¹ * ‖LSeries.term (convPow (toArithmeticFunction b) k) s n‖ :=
      fun n ↦ by
        dsimp [G]
        rw [norm_mul, norm_inv, Complex.norm_natCast]
    rw [tsum_congr hnorm_fac, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tsum_norm_term_convPow_le hs k) (by positivity)
  exact hstep1.trans (hstep2.trans_eq hexp_eq)

/-- **The Analytic Dirichlet Exponential Identity**: if `b 0 = 0`, `b 1 = 0`, and `b` is
`LSeriesSummable` at `s`, then `LSeries (dirichletExp b) s = Complex.exp (LSeries b s)`. -/
theorem LSeries_dirichletExp {b : ℕ → ℂ} (hb₀ : b 0 = 0) (hb₁ : b 1 = 0) {s : ℂ}
    (hs : LSeriesSummable b s) :
    LSeries (dirichletExp b) s = Complex.exp (LSeries b s) := by
  rw [← coe_toArithmeticFunction_of_apply_zero hb₀] at hs ⊢
  have hb₁' : toArithmeticFunction b 1 = 0 := by simpa [toArithmeticFunction] using hb₁
  let F : ℕ → ℕ → ℂ :=
    fun k n ↦ (k.factorial : ℂ)⁻¹ * LSeries.term (convPow (toArithmeticFunction b) k) s n
  have hF : Summable (Function.uncurry F) := Summable.of_norm (summable_uncurry_norm_expTerm hs)
  have hlhs : LSeries (dirichletExp (toArithmeticFunction b)) s = ∑' n : ℕ, ∑' k : ℕ, F k n := by
    rw [LSeries]
    exact tsum_congr fun n ↦ term_dirichletExp_eq_tsum hb₁' s n
  rw [hlhs, hF.tsum_comm]
  have hrow : ∀ k : ℕ,
      (∑' n : ℕ, F k n) = (k.factorial : ℂ)⁻¹ * LSeries (toArithmeticFunction b) s ^ k :=
    fun k ↦ by
      dsimp [F]
      rw [tsum_mul_left, ← LSeries, LSeries_convPow hs k]
  simp_rw [hrow]
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  rfl

/-- `LSeriesHasSum` formulation of the analytic Dirichlet exponential identity. -/
theorem LSeriesHasSum_dirichletExp {b : ℕ → ℂ} (hb₀ : b 0 = 0) (hb₁ : b 1 = 0) {s a : ℂ}
    (hs : LSeriesHasSum b s a) :
    LSeriesHasSum (dirichletExp b) s (Complex.exp a) := by
  rw [LSeriesHasSum_iff] at hs ⊢
  refine ⟨LSeriesSummable_dirichletExp hb₀ hb₁ hs.1, ?_⟩
  rw [LSeries_dirichletExp hb₀ hb₁ hs.1, hs.2]

/-- Zero-free property in the domain of absolute convergence: whenever `b 0 = 0`, `b 1 = 0`, and
`LSeriesSummable b s`, the exponential L-series `LSeries (dirichletExp b) s` is nonzero. -/
theorem LSeries_dirichletExp_ne_zero {b : ℕ → ℂ} (hb₀ : b 0 = 0) (hb₁ : b 1 = 0) {s : ℂ}
    (hs : LSeriesSummable b s) :
    LSeries (dirichletExp b) s ≠ 0 := by
  rw [LSeries_dirichletExp hb₀ hb₁ hs]
  exact Complex.exp_ne_zero _

/-- Upper bound on the abscissa of absolute convergence (valid without positivity of `b`):
`LSeries.abscissaOfAbsConv (dirichletExp b) ≤ LSeries.abscissaOfAbsConv b`. -/
theorem abscissaOfAbsConv_dirichletExp_le {b : ℕ → ℂ} (hb₀ : b 0 = 0) (hb₁ : b 1 = 0) :
    LSeries.abscissaOfAbsConv (dirichletExp b) ≤ LSeries.abscissaOfAbsConv b := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y hy ↦ ?_
  exact LSeriesSummable_dirichletExp hb₀ hb₁
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hy))

/-- Reverse summability transfer under nonnegativity: if `0 ≤ b`, `b 0 = 0`, `b 1 = 0`, and
`LSeriesSummable (dirichletExp b) s`, then `LSeriesSummable b s`. -/
theorem LSeriesSummable_of_dirichletExp {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0)
    {s : ℂ} (hs : LSeriesSummable (dirichletExp b) s) :
    LSeriesSummable b s := by
  rw [LSeriesSummable, ← summable_norm_iff] at hs ⊢
  exact hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
    LSeries.norm_term_le s (norm_le_norm_dirichletExp hb hb₀ hb₁ n)

/-- **Equivalence of Absolute Summability**: when `0 ≤ b`, `b 0 = 0`, and `b 1 = 0`,
`dirichletExp b` is `LSeriesSummable` at `s : ℂ` if and only if `b` is `LSeriesSummable` at `s`. -/
theorem LSeriesSummable_dirichletExp_iff {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0)
    (s : ℂ) : LSeriesSummable (dirichletExp b) s ↔ LSeriesSummable b s :=
  ⟨LSeriesSummable_of_dirichletExp hb hb₀ hb₁, LSeriesSummable_dirichletExp hb₀ hb₁⟩

/-- Real-argument specialization of `LSeriesSummable_dirichletExp_iff`: for every `x : ℝ`,
`LSeriesSummable (dirichletExp b) x ↔ LSeriesSummable b x`. -/
theorem LSeriesSummable_dirichletExp_real_iff {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₀ : b 0 = 0)
    (hb₁ : b 1 = 0) (x : ℝ) :
    LSeriesSummable (dirichletExp b) x ↔ LSeriesSummable b x :=
  LSeriesSummable_dirichletExp_iff hb hb₀ hb₁ (x : ℂ)

/-- **Exact Abscissa Preservation**: for any nonnegative sequence `b : ℕ → ℂ` with `b 0 = 0` and
`b 1 = 0`, `dirichletExp b` and `b` have the exact same abscissa of absolute convergence. -/
theorem abscissaOfAbsConv_dirichletExp_eq {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₀ : b 0 = 0)
    (hb₁ : b 1 = 0) :
    LSeries.abscissaOfAbsConv (dirichletExp b) = LSeries.abscissaOfAbsConv b := by
  unfold LSeries.abscissaOfAbsConv
  congr 2
  ext x
  exact LSeriesSummable_dirichletExp_real_iff hb hb₀ hb₁ x

private theorem LSeries_nonneg_of_nonneg {b : ℕ → ℂ} (hb : 0 ≤ b) (σ : ℝ) :
    0 ≤ LSeries b σ := by
  rw [LSeries]
  exact tsum_nonneg fun n ↦ LSeries.term_nonneg (hb n) σ

/-- On the real half-line `σ > LSeries.abscissaOfAbsConv b` for nonnegative `b`, the real part of
`LSeries (dirichletExp b) σ` equals `Real.exp (LSeries b σ).re`. -/
theorem re_LSeries_dirichletExp_eq_exp {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0)
    {σ : ℝ} (hσ : LSeries.abscissaOfAbsConv b < σ) :
    (LSeries (dirichletExp b) σ).re = Real.exp (LSeries b σ).re := by
  have hs : LSeriesSummable b σ :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hσ)
  have hreal : LSeries b σ = ((LSeries b σ).re : ℂ) :=
    Complex.eq_re_of_ofReal_le (r := 0) (by simpa using LSeries_nonneg_of_nonneg hb σ)
  rw [LSeries_dirichletExp hb₀ hb₁ hs]
  conv_lhs => rw [hreal]
  rw [← Complex.ofReal_exp, Complex.ofReal_re]

/-- **Real Lower Bound on `(LSeries (dirichletExp b) σ).re`**: when `0 ≤ b`, `b 0 = 0`, `b 1 = 0`,
and `LSeries.abscissaOfAbsConv b < σ`, we have `1 ≤ (LSeries (dirichletExp b) σ).re`. -/
theorem one_le_re_LSeries_dirichletExp {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0)
    {σ : ℝ} (hσ : LSeries.abscissaOfAbsConv b < σ) :
    1 ≤ (LSeries (dirichletExp b) σ).re := by
  rw [re_LSeries_dirichletExp_eq_exp hb hb₀ hb₁ hσ]
  exact Real.one_le_exp (Complex.nonneg_iff.mp (LSeries_nonneg_of_nonneg hb σ)).1

/-- **Norm Lower Bound on `LSeries (dirichletExp b) σ`**: when `0 ≤ b`, `b 0 = 0`, `b 1 = 0`, and
`LSeries.abscissaOfAbsConv b < σ`, we have `1 ≤ ‖LSeries (dirichletExp b) σ‖`. -/
theorem one_le_norm_LSeries_dirichletExp {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0)
    {σ : ℝ} (hσ : LSeries.abscissaOfAbsConv b < σ) :
    1 ≤ ‖LSeries (dirichletExp b) σ‖ :=
  (one_le_re_LSeries_dirichletExp hb hb₀ hb₁ hσ).trans (Complex.re_le_norm _)

/-!
### 5. Concrete arithmetic witnesses and sharpness of unit-term vanishing
-/

/-- **Prime-Power Logarithmic Zeta Sequence**: `logZetaCoeff n = Λ(n) / log n` (which vanishes at
`n = 0` and `n = 1` and equals `1 / k` on prime powers `p ^ k` with `k ≥ 1`). -/
noncomputable def logZetaCoeff (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)

/-- `logZetaCoeff` vanishes at `0`. -/
@[simp]
theorem logZetaCoeff_zero : logZetaCoeff 0 = 0 := by simp [logZetaCoeff]

/-- `logZetaCoeff` vanishes at `1`. -/
@[simp]
theorem logZetaCoeff_one : logZetaCoeff 1 = 0 := by simp [logZetaCoeff]

/-- `logZetaCoeff` is pointwise nonnegative in `ComplexOrder`. -/
theorem logZetaCoeff_nonneg : 0 ≤ logZetaCoeff := by
  intro n
  change (0 : ℂ) ≤ logZetaCoeff n
  have hcast : logZetaCoeff n = ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ) := by
    simp [logZetaCoeff]
  rw [hcast, Complex.zero_le_real]
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n)

/-- Every coefficient `logZetaCoeff n` has norm at most `1`. -/
theorem norm_logZetaCoeff_le_one (n : ℕ) : ‖logZetaCoeff n‖ ≤ 1 := by
  rcases n with _ | _ | m
  · simp
  · simp
  · have hlog_pos : 0 < Real.log (m + 2 : ℕ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m + 2))
    have hcast : logZetaCoeff (m + 2) =
        ((ArithmeticFunction.vonMangoldt (m + 2) / Real.log (m + 2 : ℕ) : ℝ) : ℂ) := by
      simp [logZetaCoeff]
    rw [hcast, Complex.norm_of_nonneg
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le), div_le_one hlog_pos]
    exact ArithmeticFunction.vonMangoldt_le_log

/-- `logZetaCoeff` is `LSeriesSummable` on the open half-plane `1 < s.re`. -/
theorem LSeriesSummable_logZetaCoeff {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable logZetaCoeff s :=
  LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ norm_logZetaCoeff_le_one n) hs

/-- On `1 < s.re`, the L-series of `dirichletExp logZetaCoeff` equals `riemannZeta s`. -/
theorem LSeries_dirichletExp_logZetaCoeff {s : ℂ} (hs : 1 < s.re) :
    LSeries (dirichletExp logZetaCoeff) s = riemannZeta s := by
  rw [LSeries_dirichletExp logZetaCoeff_zero logZetaCoeff_one (LSeriesSummable_logZetaCoeff hs)]
  exact riemannZeta_eq_exp_LSeries hs

/-- **Arithmetic Identification of `dirichletExp logZetaCoeff`**: exponentiating the prime-power
sequence `Λ(n) / log n` in the Dirichlet convolution algebra recovers `ArithmeticFunction.zeta`. -/
theorem dirichletExp_logZetaCoeff :
    dirichletExp logZetaCoeff = fun n : ℕ ↦ (ArithmeticFunction.zeta n : ℂ) := by
  have habs_exp : LSeries.abscissaOfAbsConv (dirichletExp logZetaCoeff) < ⊤ := by
    have hsum2 : LSeriesSummable (dirichletExp logZetaCoeff) (2 : ℂ) :=
      LSeriesSummable_dirichletExp logZetaCoeff_zero logZetaCoeff_one
        (LSeriesSummable_logZetaCoeff (by norm_num))
    exact lt_of_le_of_lt hsum2.abscissaOfAbsConv_le (by simp)
  have habs_zeta : LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (ArithmeticFunction.zeta n : ℂ)) < ⊤ := by
    rw [ArithmeticFunction.abscissaOfAbsConv_zeta]
    exact EReal.coe_lt_top 1
  have hev : (fun x : ℝ ↦ LSeries (dirichletExp logZetaCoeff) x) =ᶠ[Filter.atTop]
      fun x : ℝ ↦ LSeries (fun n : ℕ ↦ (ArithmeticFunction.zeta n : ℂ)) x := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_re : 1 < (x : ℂ).re := by simpa using hx
    rw [LSeries_dirichletExp_logZetaCoeff hx_re,
      ArithmeticFunction.LSeries_zeta_eq_riemannZeta hx_re]
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact LSeries.eq_of_LSeries_eventually_eq habs_exp habs_zeta hev hn

/-- Explicit evaluation of `dirichletExp logZetaCoeff` at positive integers:
`dirichletExp logZetaCoeff n = 1` for all `n ≠ 0`. -/
theorem dirichletExp_logZetaCoeff_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    dirichletExp logZetaCoeff n = 1 := by
  rw [dirichletExp_logZetaCoeff]
  simp [ArithmeticFunction.zeta_apply, hn]

/-- Exact abscissa of absolute convergence of the prime-power logarithmic zeta series:
`LSeries.abscissaOfAbsConv logZetaCoeff = 1`. -/
theorem abscissaOfAbsConv_logZetaCoeff :
    LSeries.abscissaOfAbsConv logZetaCoeff = 1 := by
  rw [← abscissaOfAbsConv_dirichletExp_eq logZetaCoeff_nonneg logZetaCoeff_zero logZetaCoeff_one,
    dirichletExp_logZetaCoeff, ArithmeticFunction.abscissaOfAbsConv_zeta]

/-- **Twisted Prime-Power Logarithmic Dirichlet L-Series Sequence**:
`logDirichletCoeff χ n = χ(n) Λ(n) / log n` for a Dirichlet character `χ` modulo `N`. -/
noncomputable def logDirichletCoeff {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)

/-- `logDirichletCoeff χ` vanishes at `0`. -/
@[simp]
theorem logDirichletCoeff_zero {N : ℕ} (χ : DirichletCharacter ℂ N) :
    logDirichletCoeff χ 0 = 0 := by simp [logDirichletCoeff]

/-- `logDirichletCoeff χ` vanishes at `1`. -/
@[simp]
theorem logDirichletCoeff_one {N : ℕ} (χ : DirichletCharacter ℂ N) :
    logDirichletCoeff χ 1 = 0 := by simp [logDirichletCoeff]

/-- Every coefficient `logDirichletCoeff χ n` has norm at most `1`. -/
theorem norm_logDirichletCoeff_le_one {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖logDirichletCoeff χ n‖ ≤ 1 := by
  have heq : logDirichletCoeff χ n = χ n * logZetaCoeff n := by
    simp [logDirichletCoeff, logZetaCoeff, mul_div_assoc]
  rw [heq, norm_mul]
  exact (mul_le_mul (χ.norm_le_one n) (norm_logZetaCoeff_le_one n)
    (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- `logDirichletCoeff χ` is `LSeriesSummable` on `1 < s.re`. -/
theorem LSeriesSummable_logDirichletCoeff {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (logDirichletCoeff χ) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ norm_logDirichletCoeff_le_one χ n) hs

/-- On `1 < s.re`, the L-series of `dirichletExp (logDirichletCoeff χ)` equals `LSeries ↗χ s`. -/
theorem LSeries_dirichletExp_logDirichletCoeff {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (dirichletExp (logDirichletCoeff χ)) s = LSeries (fun n : ℕ ↦ χ n) s := by
  rw [LSeries_dirichletExp (logDirichletCoeff_zero χ) (logDirichletCoeff_one χ)
    (LSeriesSummable_logDirichletCoeff χ hs)]
  exact DirichletCharacter.LSeries_eq_exp_LSeries χ hs

/-- **Euler-Product Coefficient Recovery for Dirichlet Characters**: for every `χ` modulo `N` and
every `n ≠ 0`, `dirichletExp (logDirichletCoeff χ) n = χ n`. -/
theorem dirichletExp_logDirichletCoeff_of_ne_zero {N : ℕ} (χ : DirichletCharacter ℂ N)
    {n : ℕ} (hn : n ≠ 0) :
    dirichletExp (logDirichletCoeff χ) n = χ n := by
  have habs_exp : LSeries.abscissaOfAbsConv (dirichletExp (logDirichletCoeff χ)) < ⊤ := by
    have hsum2 : LSeriesSummable (dirichletExp (logDirichletCoeff χ)) (2 : ℂ) :=
      LSeriesSummable_dirichletExp (logDirichletCoeff_zero χ) (logDirichletCoeff_one χ)
        (LSeriesSummable_logDirichletCoeff χ (by norm_num))
    exact lt_of_le_of_lt hsum2.abscissaOfAbsConv_le (by simp)
  have habs_chi : LSeries.abscissaOfAbsConv (fun m : ℕ ↦ χ m) < ⊤ := by
    have hsum2 : LSeriesSummable (fun m : ℕ ↦ χ m) (2 : ℂ) :=
      LSeriesSummable_of_bounded_of_one_lt_re (fun m _ ↦ χ.norm_le_one m) (by norm_num)
    exact lt_of_le_of_lt hsum2.abscissaOfAbsConv_le (by simp)
  have hev : (fun x : ℝ ↦ LSeries (dirichletExp (logDirichletCoeff χ)) x) =ᶠ[Filter.atTop]
      fun x : ℝ ↦ LSeries (fun m : ℕ ↦ χ m) x := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    exact LSeries_dirichletExp_logDirichletCoeff χ (by simpa using hx)
  exact LSeries.eq_of_LSeries_eventually_eq habs_exp habs_chi hev hn

/-- **Single-Prime Dyadic Atom**: `singleTwoCoeff = Pi.single 2 1`, supported solely at `n = 2`. -/
noncomputable def singleTwoCoeff : ℕ → ℂ := Pi.single 2 1

/-- `singleTwoCoeff` vanishes at `0`. -/
@[simp]
theorem singleTwoCoeff_zero : singleTwoCoeff 0 = 0 := Pi.single_eq_of_ne (by decide) 1

/-- `singleTwoCoeff` vanishes at `1`. -/
@[simp]
theorem singleTwoCoeff_one : singleTwoCoeff 1 = 0 := Pi.single_eq_of_ne (by decide) 1

/-- `singleTwoCoeff` equals `1` at `2`. -/
@[simp]
theorem singleTwoCoeff_two : singleTwoCoeff 2 = 1 := Pi.single_eq_same 2 1

/-- `singleTwoCoeff` is pointwise nonnegative in `ComplexOrder`. -/
theorem singleTwoCoeff_nonneg : 0 ≤ singleTwoCoeff := by
  intro n
  change (0 : ℂ) ≤ singleTwoCoeff n
  unfold singleTwoCoeff
  rcases eq_or_ne n 2 with rfl | hn
  · simp
  · rw [Pi.single_eq_of_ne hn]

/-- Iterated convolution powers of `singleTwoCoeff` concentrate at powers of `2`:
`convPow singleTwoCoeff k = Pi.single (2 ^ k) 1`. -/
theorem convPow_singleTwoCoeff (k : ℕ) :
    convPow singleTwoCoeff k = Pi.single (2 ^ k) (1 : ℂ) := by
  induction k with
  | zero =>
    ext n
    rcases eq_or_ne n 1 with rfl | hn
    · simp
    · simp [LSeries.delta, hn]
  | succ k ih =>
    ext n
    rw [convPow_succ, ih, convolution_apply]
    rcases eq_or_ne n (2 ^ (k + 1)) with rfl | hn
    · rw [Pi.single_eq_same]
      have hmem : (2 ^ k, 2) ∈ (2 ^ (k + 1)).divisorsAntidiagonal :=
        Nat.mem_divisorsAntidiagonal.mpr ⟨(pow_succ 2 k).symm, by positivity⟩
      rw [Finset.sum_eq_single (2 ^ k, 2)]
      · simp [singleTwoCoeff]
      · intro p hp hp_ne
        have hp_prod : p.1 * p.2 = 2 ^ (k + 1) := (Nat.mem_divisorsAntidiagonal.mp hp).1
        by_cases hp₂ : p.2 = 2
        · rw [hp₂, pow_succ] at hp_prod
          exact absurd (Prod.ext (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hp_prod) hp₂) hp_ne
        · simp [singleTwoCoeff, Pi.single_eq_of_ne hp₂]
      · intro hnot
        exact absurd hmem hnot
    · rw [Pi.single_eq_of_ne hn]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_prod : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
      by_cases hp₁ : p.1 = 2 ^ k
      · have hp₂ : p.2 ≠ 2 := fun h2 ↦ hn (by rw [← hp_prod, hp₁, h2, pow_succ])
        simp [singleTwoCoeff, Pi.single_eq_of_ne hp₂]
      · simp [Pi.single_eq_of_ne hp₁]

/-- Sharpness of the dyadic support bound `2 ^ k ≤ n`: for every `k : ℕ`,
`convPow singleTwoCoeff k (2 ^ k) = 1 ≠ 0`. -/
@[simp]
theorem convPow_singleTwoCoeff_two_pow (k : ℕ) :
    convPow singleTwoCoeff k (2 ^ k) = 1 := by
  rw [convPow_singleTwoCoeff, Pi.single_eq_same]

/-- Explicit values of `dirichletExp singleTwoCoeff` along powers of `2`:
`dirichletExp singleTwoCoeff (2 ^ k) = (k ! : ℂ)⁻¹`. -/
theorem dirichletExp_singleTwoCoeff_two_pow (k : ℕ) :
    dirichletExp singleTwoCoeff (2 ^ k) = (k.factorial : ℂ)⁻¹ := by
  rw [dirichletExp_eq_tsum singleTwoCoeff_one (2 ^ k), tsum_eq_single k]
  · rw [convPow_singleTwoCoeff_two_pow, mul_one]
  · intro j hj
    have hpow_ne : 2 ^ k ≠ 2 ^ j :=
      fun heq ↦ hj ((Nat.pow_right_inj (by decide : 1 < 2)).mp heq).symm
    rw [convPow_singleTwoCoeff, Pi.single_eq_of_ne hpow_ne, mul_zero]

/-- Outside powers of `2`, `dirichletExp singleTwoCoeff` vanishes identically. -/
theorem dirichletExp_singleTwoCoeff_of_forall_ne_two_pow {n : ℕ}
    (hn : ∀ k : ℕ, n ≠ 2 ^ k) : dirichletExp singleTwoCoeff n = 0 := by
  unfold dirichletExp
  split_ifs
  · rfl
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [convPow_singleTwoCoeff, Pi.single_eq_of_ne (hn k), mul_zero]

/-- `singleTwoCoeff` is `LSeriesSummable` on all of `ℂ`. -/
theorem LSeriesSummable_singleTwoCoeff (s : ℂ) : LSeriesSummable singleTwoCoeff s := by
  rw [LSeriesSummable]
  refine summable_of_ne_finset_zero (s := {2}) fun n hn ↦ ?_
  have hn₂ : n ≠ 2 := by simpa using hn
  rcases eq_or_ne n 0 with rfl | hn₀
  · simp
  · rw [LSeries.term_of_ne_zero hn₀, singleTwoCoeff, Pi.single_eq_of_ne hn₂, zero_div]

/-- Exact abscissa of absolute convergence of `singleTwoCoeff` and its Dirichlet exponential:
both equal `⊥` (`-∞`). -/
theorem abscissaOfAbsConv_dirichletExp_singleTwoCoeff :
    LSeries.abscissaOfAbsConv (dirichletExp singleTwoCoeff) = ⊥ := by
  rw [abscissaOfAbsConv_dirichletExp_eq singleTwoCoeff_nonneg
    singleTwoCoeff_zero singleTwoCoeff_one]
  exact le_bot_iff.mp (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable'
    fun y _ ↦ LSeriesSummable_singleTwoCoeff y)

/-- Closed-form L-series of `dirichletExp singleTwoCoeff` across all `s : ℂ`:
`LSeries (dirichletExp singleTwoCoeff) s = Complex.exp (1 / 2 ^ s)`. -/
theorem LSeries_dirichletExp_singleTwoCoeff (s : ℂ) :
    LSeries (dirichletExp singleTwoCoeff) s = Complex.exp (1 / (2 : ℂ) ^ s) := by
  rw [LSeries_dirichletExp singleTwoCoeff_zero singleTwoCoeff_one
    (LSeriesSummable_singleTwoCoeff s)]
  congr 1
  rw [LSeries, tsum_eq_single 2]
  · simp
  · intro n hn₂
    rcases eq_or_ne n 0 with rfl | hn₀
    · simp
    · rw [LSeries.term_of_ne_zero hn₀, singleTwoCoeff, Pi.single_eq_of_ne hn₂, zero_div]

/-- Every convolution power of `LSeries.delta` equals `LSeries.delta`. -/
@[simp]
theorem convPow_delta (k : ℕ) : convPow LSeries.delta k = LSeries.delta := by
  rw [convPow_eq_toArithmeticFunction_pow, toArithmeticFunction_delta, one_pow]
  ext n
  rcases eq_or_ne n 1 with rfl | hn
  · simp [LSeries.delta]
  · simp [LSeries.delta, hn]

/-- For `b = LSeries.delta` (where `b 1 = 1 ≠ 0`), `convPow LSeries.delta k 1 = 1` for every `k`. -/
@[simp]
theorem convPow_delta_apply_one (k : ℕ) : convPow LSeries.delta k 1 = 1 := by
  rw [convPow_delta, delta_apply_one]

/-- Truncating at `n = 1` gives `dirichletExp LSeries.delta 1 = 2`. -/
theorem dirichletExp_delta_apply_one : dirichletExp LSeries.delta 1 = 2 := by
  rw [dirichletExp_of_ne_zero LSeries.delta one_ne_zero, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num

/-- In contrast, the full infinite exponential series for `b = LSeries.delta` at `n = 1` sums to
`Complex.exp 1`. -/
theorem tsum_inv_factorial_mul_convPow_delta_one :
    (∑' k : ℕ, (k.factorial : ℂ)⁻¹ * convPow LSeries.delta k 1) = Complex.exp 1 := by
  simp_rw [convPow_delta_apply_one, mul_one]
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  simp [smul_eq_mul]

/-- **Sharpness of Unit-Term Vanishing (`b 1 = 0`)**: for `b = LSeries.delta` (which satisfies
`b 0 = 0` and `0 ≤ b` but violates `b 1 = 0`), nilpotence at `n = 1` fails for all `k : ℕ` and the
polynomial truncation `dirichletExp b 1` strictly disagrees with the infinite exponential series. -/
theorem unit_vanishing_sharp_at_delta :
    (∀ k : ℕ, convPow LSeries.delta k 1 = 1) ∧
      dirichletExp LSeries.delta 1 ≠
        ∑' k : ℕ, (k.factorial : ℂ)⁻¹ * convPow LSeries.delta k 1 := by
  refine ⟨convPow_delta_apply_one, ?_⟩
  rw [dirichletExp_delta_apply_one, tsum_inv_factorial_mul_convPow_delta_one]
  intro heq
  have hre : (2 : ℝ) = Real.exp 1 := by
    have h := congrArg Complex.re heq
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_re] at h
    simpa using h
  have hexp_gt : (5 : ℝ) / 2 ≤ Real.exp 1 := by
    have hsum : Summable fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ := by
      simpa [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℝ) (1 : ℝ)
    have htsum : (∑' k : ℕ, (k.factorial : ℝ)⁻¹) = Real.exp 1 := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      simp [smul_eq_mul]
    rw [← htsum]
    have hpart : (∑ k ∈ Finset.range 3, (k.factorial : ℝ)⁻¹) = 5 / 2 := by
      simp [Finset.sum_range_succ]
      norm_num
    rw [← hpart]
    exact hsum.sum_le_tsum (Finset.range 3) fun k _ ↦ by positivity
  linarith

end ModularSymbols.LandauDirichlet.DirichletExp
