/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PaperLib.Algebra.Lie.Zassenhaus.IteratedAdjoint

import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Exponential Conjugation, Duhamel Adjoint Integrals, and Weyl Splitting in Banach Algebras

This module develops standard Banach-algebra prerequisites for exponential conjugation, Duhamel
adjoint integrals, and two-step nilpotent exponential splitting in complete normed unital
associative real algebras `A` equipped with the commutator Lie bracket `⁅a, b⁆ = a * b - b * a`,
proved unconditionally under standard Lean axioms:
1. Submultiplicative norm bounds `‖adIter x n y‖ ≤ (2 * ‖x‖) ^ n * ‖y‖`, absolute norm-summability
   of the adjoint conjugation series `∑' n, ((-t) ^ n / n!) • adIter x n y` with norm sum bounded
   by `‖y‖ * Real.exp (2 * |t| * ‖x‖)`, uniform convergence on bounded subsets of `ℝ`, and
   norm-summability of the Duhamel adjoint series `∑' n, ((-1) ^ n / (n + 1)!) • adIter x n y`.
2. The exponential conjugation identity
   `exp (-t • x) * y * exp (t • x) = ∑' n, ((-t) ^ n / n!) • adIter x n y` and Duhamel's adjoint
   integral formula
   `∫ t in 0..1, exp (-t • x) * y * exp (t • x) = ∑' n, ((-1) ^ n / (n + 1)!) • adIter x n y`.
3. Differentiation of `s ↦ exp (f s)` along curves whose value and derivative commute, and the
   two-step nilpotent (Weyl) exponential factorization
   `exp (x + y) = exp x * exp y * exp (-(2⁻¹ : ℝ) • ⁅x, y⁆)` under `⁅x, ⁅x, y⁆⁆ = 0` and
   `⁅y, ⁅x, y⁆⁆ = 0`, proved via Banach-space ODE uniqueness on `[0, 1]`.

## Main results

* `PaperLib.LieRing.norm_adIter_le`, `PaperLib.LieRing.norm_adIter_smul_div_factorial_le`,
  `PaperLib.LieRing.summable_norm_adIter_smul_div_factorial`,
  `PaperLib.LieRing.tsum_norm_adIter_smul_div_factorial_le`,
  `PaperLib.LieRing.summable_adIter_smul_div_factorial`,
  `PaperLib.LieRing.norm_tsum_adIter_smul_div_factorial_le`,
  `PaperLib.LieRing.tendstoUniformlyOn_adIter_smul_div_factorial`,
  `PaperLib.LieRing.summable_norm_adIter_pow_div_factorial`,
  `PaperLib.LieRing.summable_adIter_pow_div_factorial`,
  `PaperLib.LieRing.summable_norm_adIter_div_factorial`,
  `PaperLib.LieRing.summable_adIter_div_factorial`: norm estimates, norm-summability, uniform
  convergence on bounded sets, and Duhamel-series summability for iterated adjoints.
* `PaperLib.NormedSpace.exp_neg_smul_mul_mul_exp_smul`,
  `PaperLib.NormedSpace.hasSum_adIter_smul_div_factorial`,
  `PaperLib.NormedSpace.continuous_exp_neg_smul_mul_mul_exp_smul`,
  `PaperLib.NormedSpace.intervalIntegrable_exp_neg_smul_mul_mul_exp_smul`,
  `PaperLib.NormedSpace.intervalIntegral_exp_neg_smul_mul_mul_exp_smul_zero_to`,
  `PaperLib.NormedSpace.intervalIntegral_exp_neg_smul_mul_mul_exp_smul`: exponential conjugation
  series and Duhamel's adjoint integral identity in complete normed real algebras.
* `PaperLib.NormedSpace.hasDerivAt_exp_comp_of_commute`,
  `PaperLib.NormedSpace.exp_add_eq_mul_exp_mul_exp_of_lie_eq_zero`: chain rule for `exp` along
  curves whose value and derivative commute, and the two-step nilpotent Weyl splitting.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Graduate Texts in
  Mathematics 222, Springer, Cham, 2015, `doi:10.1007/978-3-319-13467-3`.
* V. S. Varadarajan, *Lie Groups, Lie Algebras, and Their Representations*, Graduate Texts in
  Mathematics 102, Springer-Verlag, New York, 1984, `doi:10.1007/978-1-4612-1126-6`.
* W. Magnus, *On the exponential solution of differential equations for a linear operator*,
  Comm. Pure Appl. Math. **7** (1954), 649–673, `doi:10.1002/cpa.3160070404`.
* R. M. Wilcox, *Exponential Operators and Parameter Differentiation in Quantum Physics*,
  J. Math. Phys. **8** (1967), 962–982, `doi:10.1063/1.1705306`.
* S. Blanes, F. Casas, J. A. Oteo, and J. Ros, *The Magnus expansion and some of its
  applications*, Phys. Rep. **470** (2009), 151–238, `doi:10.1016/j.physrep.2008.11.001`.

## Tags

Banach algebra, exponential conjugation, Duhamel integral, iterated adjoint, Weyl splitting
-/

public section

open MeasureTheory
open LieRing (adIter adIter_associative_succ adIter_binomial_of_associative adIter_zero
  adIter_one adIter_succ)
open NormedSpace (exp exp_eq_tsum exp_zero exp_add_smul exp_add_of_commute
  expSeries_div_hasSum_exp expSeries_summable' norm_expSeries_summable')

namespace PaperLib

/-! ### Part 1: Iterated-Adjoint Norm Estimates and Series Summability -/

section SeminormedRing

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieRing

/-- In any seminormed associative ring equipped with the commutator Lie bracket, the `n`-fold
iterated adjoint satisfies `‖adIter x n y‖ ≤ (2 * ‖x‖) ^ n * ‖y‖`. -/
theorem norm_adIter_le {A : Type*} [SeminormedRing A] (x : A) (n : ℕ) (y : A) :
    ‖adIter x n y‖ ≤ (2 * ‖x‖) ^ n * ‖y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [adIter_associative_succ, pow_succ', mul_assoc]
    calc
      ‖x * adIter x n y - adIter x n y * x‖
          ≤ ‖x * adIter x n y‖ + ‖adIter x n y * x‖ := norm_sub_le _ _
      _ ≤ ‖x‖ * ‖adIter x n y‖ + ‖adIter x n y‖ * ‖x‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖x‖ * ‖adIter x n y‖ := by ring
      _ ≤ 2 * ‖x‖ * ((2 * ‖x‖) ^ n * ‖y‖) := by gcongr

end LieRing

end SeminormedRing

section NormedAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieRing

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Termwise norm bound for the adjoint conjugation series:
`‖((-t) ^ n / n!) • adIter x n y‖ ≤ ‖y‖ * ((2 * |t| * ‖x‖) ^ n / n!)`. -/
theorem norm_adIter_smul_div_factorial_le (x y : A) (t : ℝ) (n : ℕ) :
    ‖((-t) ^ n / (n.factorial : ℝ)) • adIter x n y‖ ≤
      ‖y‖ * ((2 * |t| * ‖x‖) ^ n / (n.factorial : ℝ)) := by
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, Nat.abs_cast]
  calc
    |t| ^ n / (n.factorial : ℝ) * ‖adIter x n y‖
        ≤ |t| ^ n / (n.factorial : ℝ) * ((2 * ‖x‖) ^ n * ‖y‖) := by
          gcongr
          exact norm_adIter_le x n y
    _ = ‖y‖ * ((2 * |t| * ‖x‖) ^ n / (n.factorial : ℝ)) := by
          have hmul : |t| * (2 * ‖x‖) = 2 * |t| * ‖x‖ := by ring
          rw [← hmul, mul_pow]
          ring

private lemma hasSum_mul_pow_div_factorial (c r : ℝ) :
    HasSum (fun n : ℕ ↦ c * (r ^ n / (n.factorial : ℝ))) (c * Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (expSeries_div_hasSum_exp (𝔸 := ℝ) r).mul_left c

/-- Absolute norm-summability of the adjoint conjugation series
`∑' n, ((-t) ^ n / n!) • adIter x n y` in any normed real algebra. -/
theorem summable_norm_adIter_smul_div_factorial (x y : A) (t : ℝ) :
    Summable fun n : ℕ ↦ ‖((-t) ^ n / (n.factorial : ℝ)) • adIter x n y‖ :=
  (hasSum_mul_pow_div_factorial ‖y‖ (2 * |t| * ‖x‖)).summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (norm_adIter_smul_div_factorial_le x y t)

/-- The sum of the norms of the adjoint conjugation series is bounded by
`‖y‖ * Real.exp (2 * |t| * ‖x‖)`. -/
theorem tsum_norm_adIter_smul_div_factorial_le (x y : A) (t : ℝ) :
    (∑' n : ℕ, ‖((-t) ^ n / (n.factorial : ℝ)) • adIter x n y‖) ≤
      ‖y‖ * Real.exp (2 * |t| * ‖x‖) := by
  have hdom := hasSum_mul_pow_div_factorial ‖y‖ (2 * |t| * ‖x‖)
  rw [← hdom.tsum_eq]
  exact (summable_norm_adIter_smul_div_factorial x y t).tsum_le_tsum
    (norm_adIter_smul_div_factorial_le x y t) hdom.summable

/-- The norm of the summed adjoint conjugation series is bounded by
`‖y‖ * Real.exp (2 * |t| * ‖x‖)`. -/
theorem norm_tsum_adIter_smul_div_factorial_le (x y : A) (t : ℝ) :
    ‖∑' n : ℕ, ((-t) ^ n / (n.factorial : ℝ)) • adIter x n y‖ ≤
      ‖y‖ * Real.exp (2 * |t| * ‖x‖) :=
  (norm_tsum_le_tsum_norm (summable_norm_adIter_smul_div_factorial x y t)).trans
    (tsum_norm_adIter_smul_div_factorial_le x y t)

/-- Norm-summability of the integrated Duhamel series
`∑' n, ((-1) ^ n * t ^ (n + 1) / (n + 1)!) • adIter x n y` for every `t : ℝ`. -/
theorem summable_norm_adIter_pow_div_factorial (x y : A) (t : ℝ) :
    Summable fun n : ℕ ↦
      ‖((-1 : ℝ) ^ n * t ^ (n + 1) / ((n + 1).factorial : ℝ)) • adIter x n y‖ := by
  refine ((summable_norm_adIter_smul_div_factorial x y t).mul_left |t|).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_pow, abs_neg, pow_succ',
    Nat.abs_cast, Nat.abs_cast]
  have hfac : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  calc
    (|t| * |t| ^ n) / ((n + 1).factorial : ℝ) * ‖adIter x n y‖
        ≤ (|t| * |t| ^ n) / (n.factorial : ℝ) * ‖adIter x n y‖ := by
          gcongr
    _ = |t| * (|t| ^ n / (n.factorial : ℝ) * ‖adIter x n y‖) := by ring

/-- Norm-summability of the Duhamel adjoint series
`∑' n, ((-1) ^ n / (n + 1)!) • adIter x n y` in any normed real algebra. -/
theorem summable_norm_adIter_div_factorial (x y : A) :
    Summable fun n : ℕ ↦ ‖((-1 : ℝ) ^ n / ((n + 1).factorial : ℝ)) • adIter x n y‖ := by
  simpa only [one_pow, mul_one] using summable_norm_adIter_pow_div_factorial x y 1

section CompleteSpace

variable [CompleteSpace A]

/-- Summability of the adjoint conjugation series `∑' n, ((-t) ^ n / n!) • adIter x n y` in a
complete normed real algebra. -/
theorem summable_adIter_smul_div_factorial (x y : A) (t : ℝ) :
    Summable fun n : ℕ ↦ ((-t) ^ n / (n.factorial : ℝ)) • adIter x n y :=
  (summable_norm_adIter_smul_div_factorial x y t).of_norm

/-- On any bounded subset `s ⊆ ℝ`, the partial sums of the adjoint conjugation series converge
uniformly to `t ↦ ∑' n, ((-t) ^ n / n!) • adIter x n y`. -/
theorem tendstoUniformlyOn_adIter_smul_div_factorial (x y : A) {s : Set ℝ}
    (hs : Bornology.IsBounded s) :
    TendstoUniformlyOn
      (fun N t ↦ ∑ n ∈ Finset.range N, ((-t) ^ n / (n.factorial : ℝ)) • adIter x n y)
      (fun t ↦ ∑' n : ℕ, ((-t) ^ n / (n.factorial : ℝ)) • adIter x n y)
      Filter.atTop s := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  let B : ℝ := max R 0
  refine tendstoUniformlyOn_tsum_nat
    (hasSum_mul_pow_div_factorial ‖y‖ (2 * B * ‖x‖)).summable fun n t ht ↦ ?_
  have htR : |t| ≤ B := by
    have hball : t ∈ Metric.closedBall (0 : ℝ) R := hR ht
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    exact hball.trans (le_max_left R 0)
  refine (norm_adIter_smul_div_factorial_le x y t n).trans ?_
  gcongr

/-- Summability of the integrated Duhamel series
`∑' n, ((-1) ^ n * t ^ (n + 1) / (n + 1)!) • adIter x n y` in a complete normed real algebra. -/
theorem summable_adIter_pow_div_factorial (x y : A) (t : ℝ) :
    Summable fun n : ℕ ↦
      ((-1 : ℝ) ^ n * t ^ (n + 1) / ((n + 1).factorial : ℝ)) • adIter x n y :=
  (summable_norm_adIter_pow_div_factorial x y t).of_norm

/-- Summability of the Duhamel adjoint series `∑' n, ((-1) ^ n / (n + 1)!) • adIter x n y` in a
complete normed real algebra. -/
theorem summable_adIter_div_factorial (x y : A) :
    Summable fun n : ℕ ↦ ((-1 : ℝ) ^ n / ((n + 1).factorial : ℝ)) • adIter x n y :=
  (summable_norm_adIter_div_factorial x y).of_norm

end CompleteSpace

end LieRing

end NormedAlgebra

/-! ### Part 2: Exponential Conjugation, Duhamel Integral, and Weyl Splitting -/

section BanachAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Exponential conjugation expansion in a complete normed real algebra:
`exp (-t • x) * y * exp (t • x) = ∑' n : ℕ, ((-t) ^ n / n!) • adIter x n y`. -/
theorem exp_neg_smul_mul_mul_exp_smul (x y : A) (t : ℝ) :
    exp (-t • x) * y * exp (t • x) =
      ∑' n : ℕ, ((-t) ^ n / (n.factorial : ℝ)) • adIter x n y := by
  have hsum_left_norm : Summable fun j : ℕ ↦ ‖((j.factorial⁻¹ : ℝ) • (-t • x) ^ j) * y‖ := by
    refine ((norm_expSeries_summable' (𝕂 := ℝ) (-t • x)).mul_right ‖y‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun j ↦ norm_mul_le _ _
  have hsum_right_norm : Summable fun k : ℕ ↦ ‖(k.factorial⁻¹ : ℝ) • (t • x) ^ k‖ :=
    norm_expSeries_summable' (𝕂 := ℝ) (t • x)
  have hleft :
      exp (-t • x) * y = ∑' j : ℕ, ((j.factorial⁻¹ : ℝ) • (-t • x) ^ j) * y := by
    rw [congr_fun (exp_eq_tsum ℝ) (-t • x),
      ← (expSeries_summable' (𝕂 := ℝ) (-t • x)).tsum_mul_right y]
  rw [hleft, congr_fun (exp_eq_tsum ℝ) (t • x),
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_left_norm hsum_right_norm]
  refine tsum_congr fun n ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, adIter_binomial_of_associative,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  dsimp only
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have htx : t • x = (-t) • (-x) := by rw [smul_neg, neg_smul, neg_neg]
  simp only [htx, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ]
  congr 1
  have hchoose :
      (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hnj_ne : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero
  have hchoose_ne : (n.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjn).ne'
  have hpow : (-t) ^ (n - j) * (-t) ^ j = (-t) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hjn]
  calc
    ((n - j).factorial : ℝ)⁻¹ * (-t) ^ (n - j) * ((j.factorial : ℝ)⁻¹ * (-t) ^ j)
        = ((-t) ^ (n - j) * (-t) ^ j) / ((j.factorial : ℝ) * ((n - j).factorial : ℝ)) := by
          field_simp
    _ = (-t) ^ n / (n.factorial : ℝ) * (n.choose j : ℝ) := by
          rw [hpow, ← hchoose]
          field_simp

/-- `HasSum` form of the exponential conjugation expansion in a complete normed real algebra. -/
theorem hasSum_adIter_smul_div_factorial (x y : A) (t : ℝ) :
    HasSum (fun n : ℕ ↦ ((-t) ^ n / (n.factorial : ℝ)) • adIter x n y)
      (exp (-t • x) * y * exp (t • x)) := by
  rw [exp_neg_smul_mul_mul_exp_smul]
  exact (LieRing.summable_adIter_smul_div_factorial x y t).hasSum

/-- Continuity of the exponential conjugation curve `t ↦ exp (-t • x) * y * exp (t • x)`. -/
theorem continuous_exp_neg_smul_mul_mul_exp_smul (x y : A) :
    Continuous fun t : ℝ ↦ exp (-t • x) * y * exp (t • x) := by
  fun_prop

/-- Interval integrability of `t ↦ exp (-t • x) * y * exp (t • x)` on any interval `a..b`. -/
theorem intervalIntegrable_exp_neg_smul_mul_mul_exp_smul (x y : A) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ exp (-t • x) * y * exp (t • x)) volume a b :=
  (continuous_exp_neg_smul_mul_mul_exp_smul x y).intervalIntegrable a b

/-- Duhamel's adjoint integral formula on `[0, t]` for arbitrary `t : ℝ`:
`∫ s in 0..t, exp (-s • x) * y * exp (s • x)`
`= ∑' n, ((-1) ^ n * t ^ (n + 1) / (n + 1)!) • adIter x n y`. -/
theorem intervalIntegral_exp_neg_smul_mul_mul_exp_smul_zero_to (x y : A) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, exp (-s • x) * y * exp (s • x) =
      ∑' n : ℕ, ((-1 : ℝ) ^ n * t ^ (n + 1) / ((n + 1).factorial : ℝ)) • adIter x n y := by
  -- Step 1: Bound the uniform norm of the continuous summands on `uIcc 0 t`.
  let f : ℕ → C(ℝ, A) := fun n ↦
    ⟨fun s ↦ ((-s) ^ n / (n.factorial : ℝ)) • adIter x n y, by fun_prop⟩
  let R : ℝ := |t|
  have hsum : Summable fun n : ℕ ↦
      ‖(f n).restrict (⟨Set.uIcc 0 t, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine (LieRing.summable_norm_adIter_smul_div_factorial x y R).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s ↦ ?_
    have hs_mem : (s : ℝ) ∈ Set.uIcc (0 : ℝ) t := s.property
    have hs_abs : |(s : ℝ)| ≤ |R| := by
      rw [abs_of_nonneg (abs_nonneg t)]
      rcases Set.mem_uIcc.mp hs_mem with ⟨_, hst⟩ | ⟨hst, _⟩
      · exact abs_le.mpr ⟨by linarith [abs_nonneg t], hst.trans (le_abs_self t)⟩
      · exact abs_le.mpr ⟨(neg_abs_le t).trans hst, by linarith [abs_nonneg t]⟩
    simp only [ContinuousMap.restrict_apply, f, ContinuousMap.coe_mk, norm_smul,
      Real.norm_eq_abs, abs_div, abs_pow, abs_neg, Nat.abs_cast]
    gcongr
  -- Step 2: Integrate each term `f n` over `0..t`.
  have hint (n : ℕ) :
      ∫ s in (0 : ℝ)..t, f n s =
        ((-1 : ℝ) ^ n * t ^ (n + 1) / ((n + 1).factorial : ℝ)) • adIter x n y := by
    have hfun : (fun s : ℝ ↦ f n s) =
        fun s : ℝ ↦ (((-1 : ℝ) ^ n / (n.factorial : ℝ)) * s ^ n) • adIter x n y := by
      ext s
      simp only [f, ContinuousMap.coe_mk]
      congr 1
      rw [show -s = (-1 : ℝ) * s by ring, mul_pow]
      ring
    rw [hfun, intervalIntegral.integral_smul_const]
    congr 1
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
      sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  -- Step 3: Swap the interval integral and infinite sum using uniform convergence.
  calc
    ∫ s in (0 : ℝ)..t, exp (-s • x) * y * exp (s • x)
        = ∫ s in (0 : ℝ)..t, ∑' n : ℕ, f n s := by
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            exact exp_neg_smul_mul_mul_exp_smul x y s
    _ = ∑' n : ℕ, ∫ s in (0 : ℝ)..t, f n s :=
          (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum).symm
    _ = ∑' n : ℕ, ((-1 : ℝ) ^ n * t ^ (n + 1) / ((n + 1).factorial : ℝ)) •
          adIter x n y :=
          tsum_congr hint

/-- **Duhamel's adjoint integral identity**: integrating `exp (-t • x) * y * exp (t • x)` over
`[0, 1]` yields `∑' n : ℕ, ((-1) ^ n / (n + 1)!) • adIter x n y`. -/
theorem intervalIntegral_exp_neg_smul_mul_mul_exp_smul (x y : A) :
    ∫ t in (0 : ℝ)..1, exp (-t • x) * y * exp (t • x) =
      ∑' n : ℕ, ((-1 : ℝ) ^ n / ((n + 1).factorial : ℝ)) • adIter x n y := by
  simpa only [one_pow, mul_one] using intervalIntegral_exp_neg_smul_mul_mul_exp_smul_zero_to x y 1

/-- Chain rule for `NormedSpace.exp` along a curve `f : ℝ → A` whose value `f t` commutes with its
derivative `f'`: `HasDerivAt (fun s ↦ exp (f s)) (f' * exp (f t)) t`. -/
theorem hasDerivAt_exp_comp_of_commute {f : ℝ → A} {f' : A} {t : ℝ}
    (hf : HasDerivAt f f' t) (hcomm : Commute (f t) f') :
    HasDerivAt (fun s ↦ exp (f s)) (f' * exp (f t)) t := by
  have hcomp : HasDerivAt (fun s ↦ exp (f s)) (TauCeti.expFDeriv ℝ (f t) f') t :=
    (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (f t)).comp_hasDerivAt t hf
  have hval : TauCeti.expFDeriv ℝ (f t) f' = f' * exp (f t) := by
    rw [TauCeti.expFDeriv_apply, congr_fun (exp_eq_tsum ℝ) (f t),
      ← (expSeries_summable' (𝕂 := ℝ) (f t)).tsum_mul_left f']
    refine tsum_congr fun n ↦ ?_
    rw [TauCeti.expFDerivTerm_apply]
    have hsum_eq :
        (∑ i ∈ Finset.range (n + 1), f t ^ (n - i) * f' * f t ^ i) =
          (n + 1 : ℝ) • (f' * f t ^ n) := by
      have hconst : ∀ i ∈ Finset.range (n + 1), f t ^ (n - i) * f' * f t ^ i = f' * f t ^ n := by
        intro i hi
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [(hcomm.pow_left (n - i)).eq, mul_assoc, ← pow_add, Nat.sub_add_cancel hin]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one]
    rw [hsum_eq, smul_smul, mul_smul_comm]
    congr 1
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  rwa [hval] at hcomp

/-- **Two-step nilpotent (Weyl) exponential splitting**: in a complete normed real algebra `A`
equipped with the commutator Lie bracket, if `⁅x, ⁅x, y⁆⁆ = 0` and `⁅y, ⁅x, y⁆⁆ = 0`, then
`exp (x + y) = exp x * exp y * exp (-(2⁻¹ : ℝ) • ⁅x, y⁆)`. -/
theorem exp_add_eq_mul_exp_mul_exp_of_lie_eq_zero {x y : A}
    (hx : ⁅x, ⁅x, y⁆⁆ = 0) (hy : ⁅y, ⁅x, y⁆⁆ = 0) :
    exp (x + y) = exp x * exp y * exp (-(2⁻¹ : ℝ) • ⁅x, y⁆) := by
  -- Step 1: Truncate the conjugation curve `exp (-t • x) * y * exp (t • x)` to `y - t • ⁅x, y⁆`.
  have had_ge_two : ∀ k : ℕ, adIter x (k + 2) y = 0 := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [adIter_succ, ih, lie_zero]
  let G : ℝ → A := fun t ↦ y - t • ⁅x, y⁆
  let I : ℝ → A := fun t ↦ t • y - (t ^ 2 / 2) • ⁅x, y⁆
  let L₁ : ℝ → A := fun t ↦ exp (-t • x) * exp (t • (x + y))
  let L₂ : ℝ → A := fun t ↦ exp (I t)
  have hconj : ∀ t : ℝ, exp (-t • x) * y * exp (t • x) = G t := fun t ↦ by
    rw [exp_neg_smul_mul_mul_exp_smul x y t, tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one, adIter_zero, adIter_one]
      have hc0 : (-t) ^ 0 / ((0 : ℕ).factorial : ℝ) = 1 := by norm_num
      have hc1 : (-t) ^ 1 / ((1 : ℕ).factorial : ℝ) = -t := by norm_num
      rw [hc0, one_smul, hc1, neg_smul, ← sub_eq_add_neg]
    · intro n hn
      have hn2 : 2 ≤ n := by
        simp only [Finset.mem_range, not_lt] at hn
        exact hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2
      rw [had_ge_two k, smul_zero]
  -- Step 2: Verify `I' = G` and that `I t` commutes with `G t`.
  have hcomm_y : Commute y ⁅x, y⁆ := sub_eq_zero.mp hy
  have hcomm : ∀ t : ℝ, Commute (I t) (G t) := fun t ↦ by
    refine Commute.sub_left ?_ ?_
    · exact Commute.sub_right ((Commute.refl y).smul_left t)
        ((hcomm_y.smul_left t).smul_right t)
    · exact Commute.sub_right (hcomm_y.symm.smul_left (t ^ 2 / 2))
        (((Commute.refl ⁅x, y⁆).smul_left (t ^ 2 / 2)).smul_right t)
  have hI_deriv : ∀ t : ℝ, HasDerivAt I (G t) t := fun t ↦ by
    have h₁ : HasDerivAt (fun s : ℝ ↦ s • y) y t :=
      ((hasDerivAt_id t).smul_const y).congr_deriv (one_smul ℝ y)
    have h₂ : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) • ⁅x, y⁆) (t • ⁅x, y⁆) t := by
      refine (((hasDerivAt_pow 2 t).div_const 2).smul_const ⁅x, y⁆).congr_deriv ?_
      congr 1
      ring
    exact h₁.sub h₂
  -- Step 3: Show both `L₁` and `L₂` solve `L'(t) = G(t) * L(t)` with `L(0) = 1`.
  have hL₁_deriv : ∀ t : ℝ, HasDerivAt L₁ (G t * L₁ t) t := fun t ↦ by
    have hleft : HasDerivAt (fun s : ℝ ↦ exp (-s • x)) (exp (-t • x) * (-x)) t := by
      have heq : (fun s : ℝ ↦ exp (-s • x)) = fun s : ℝ ↦ exp (s • (-x)) := by
        ext s; rw [smul_neg, neg_smul]
      rw [heq]
      simpa only [smul_neg, neg_smul] using hasDerivAt_exp_smul_const (-x) t
    have hright : HasDerivAt (fun s : ℝ ↦ exp (s • (x + y))) ((x + y) * exp (t • (x + y))) t :=
      hasDerivAt_exp_smul_const' (x + y) t
    have hcancel : exp (t • x) * exp (-t • x) = 1 := by
      rw [← exp_add_smul x t (-t), add_neg_cancel, zero_smul, exp_zero]
    refine (hleft.mul hright).congr_deriv ?_
    calc
      exp (-t • x) * (-x) * exp (t • (x + y)) + exp (-t • x) * ((x + y) * exp (t • (x + y)))
          = exp (-t • x) * y * exp (t • (x + y)) := by noncomm_ring
      _ = exp (-t • x) * y * (exp (t • x) * exp (-t • x)) * exp (t • (x + y)) := by
          rw [hcancel, mul_one]
      _ = (exp (-t • x) * y * exp (t • x)) * L₁ t := by simp only [L₁, mul_assoc]
      _ = G t * L₁ t := by rw [hconj t]
  have hL₂_deriv : ∀ t : ℝ, HasDerivAt L₂ (G t * L₂ t) t :=
    fun t ↦ hasDerivAt_exp_comp_of_commute (hI_deriv t) (hcomm t)
  -- Step 4: Apply ODE uniqueness on `[0, 1]` and evaluate at `t = 1`.
  let K : NNReal := ⟨‖y‖ + ‖⁅x, y⁆‖, by positivity⟩
  have hv_lip : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      LipschitzOnWith K (fun z : A ↦ G t * z) Set.univ := by
    intro t ht
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
    have hG_le : ‖G t‖ ≤ K := by
      calc
        ‖y - t • ⁅x, y⁆‖ ≤ ‖y‖ + ‖t • ⁅x, y⁆‖ := norm_sub_le _ _
        _ = ‖y‖ + |t| * ‖⁅x, y⁆‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖y‖ + 1 * ‖⁅x, y⁆‖ := by gcongr
        _ = K := by change _ = ‖y‖ + ‖⁅x, y⁆‖; ring
    refine (LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_).lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hG_le (norm_nonneg _))
  have hL₁_cont : ContinuousOn L₁ (Set.Icc 0 1) :=
    fun t _ ↦ (hL₁_deriv t).continuousAt.continuousWithinAt
  have hL₂_cont : ContinuousOn L₂ (Set.Icc 0 1) :=
    fun t _ ↦ (hL₂_deriv t).continuousAt.continuousWithinAt
  have hL_zero : L₁ 0 = L₂ 0 := by
    simp [L₁, L₂, I]
  have heq_on : Set.EqOn L₁ L₂ (Set.Icc 0 1) :=
    ODE_solution_unique_of_mem_Icc_right hv_lip hL₁_cont
      (fun t _ ↦ (hL₁_deriv t).hasDerivWithinAt) (fun _ _ ↦ trivial) hL₂_cont
      (fun t _ ↦ (hL₂_deriv t).hasDerivWithinAt) (fun _ _ ↦ trivial) hL_zero
  have h_one : L₁ 1 = L₂ 1 := heq_on ⟨zero_le_one, le_rfl⟩
  have hI_one : I 1 = y + (-(2⁻¹ : ℝ)) • ⁅x, y⁆ := by
    dsimp only [I]
    rw [one_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    norm_num
  simp only [L₁, L₂, neg_one_smul, one_smul] at h_one
  rw [hI_one, exp_add_of_commute (hcomm_y.smul_right _)] at h_one
  have hexp_cancel : exp x * exp (-x) = 1 := by
    rw [← exp_add_of_commute (Commute.refl x).neg_right, add_neg_cancel, exp_zero]
  calc
    exp (x + y) = 1 * exp (x + y) := (one_mul _).symm
    _ = (exp x * exp (-x)) * exp (x + y) := by rw [hexp_cancel]
    _ = exp x * (exp (-x) * exp (x + y)) := mul_assoc _ _ _
    _ = exp x * (exp y * exp (-(2⁻¹ : ℝ) • ⁅x, y⁆)) := by rw [h_one]
    _ = exp x * exp y * exp (-(2⁻¹ : ℝ) • ⁅x, y⁆) := (mul_assoc _ _ _).symm

end NormedSpace

end BanachAlgebra

end PaperLib
