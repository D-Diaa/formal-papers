module

public import PaperLib.NumberTheory.Probabilistic.Core.TuranKubiliusInequality
public import PaperLib.NumberTheory.Pretentious.Basic

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Basic

/-!
# Turán–Kubilius Inequalities, Hardy–Ramanujan Normal Order, Wintner–Delange, and Erdős–Kac

This module develops four central pillars of probabilistic and multiplicative analytic number
theory under standard Lean axioms, building on canonical `PaperLib` carriers
(`NumberTheory.TuranKubilius.*`, `ArithmeticFunction.cardDistinctFactors`,
`ArithmeticFunction.cardFactors`, `Pretentious.IsPretentious`):

1. **Turán–Kubilius Variance & Concentration**: unnormalized variance bound
   (`NumberTheory.KneserKubiliusChamper.turanKubilius_additiveFunction_varianceBound`), bundled
   `ArithmeticFunction.IsAdditive` and real-valued forms, strongly additive prime-only variance
   (`626 * x * ∑ p ≤ x, ‖f p‖ ^ 2 / p`), Chebyshev–Markov exceptional-set bounds, and `L¹`
   mean-deviation bounds in `namespace NumberTheory.TuranKubilius`.
2. **Hardy–Ramanujan Pointwise Normal Order `log log n`**: self-centered Chebyshev concentration,
   pointwise normal order for `ω(n)` and `Ω(n)`, the headline theorem
   `NumberTheory.KneserKubiliusChamper.hardyRamanujan_omegaNormalOrder_logLogN`, and `Ω(n) - ω(n)`
   exceptional-set negligibility.
3. **Wintner & Delange–Wintner Mean-Value Theory**: hyperbola identity, Wintner convolution mean
   value (`ArithmeticFunction.wintner_convolution_meanValue`), Möbius inversion mean value,
   prime-power evaluations (`ArithmeticFunction.moebius_mul_apply_prime_pow_succ`,
   `ArithmeticFunction.moebius_mul_apply_prime`), `1`-bounded multiplicative summability and
   headline theorem
   `NumberTheory.KneserKubiliusChamper.delangeHalasz_meanValue_boundedMultiplicative`, and
   `Pretentious.isPretentious_one_of_summable_one_sub_prime_div`.
4. **Erdős–Kac Truncated Moments & Witnesses**: uniform local moment bound
   (`ArithmeticFunction.abs_centeredPrimeMoment_le_one`), CRT period product sum
   (`ArithmeticFunction.erdosKac_crt_period_product_sum`), empirical `1`st, `2`nd, and `k`-th
   central moment bounds for truncated `ω_z(n)` (`erdosKac_truncatedOmega_firstMoment_bound`,
   `erdosKac_truncatedOmega_secondMoment_bound`, `erdosKac_truncatedOmega_kthMoment_decomposition`),
   evaluation witnesses, `ArithmeticFunction.twoPointKernel` (`twoPointKernel_def` untagged;
   `@[simp]` `twoPointKernel_apply`, `_one`, `_two`), and Delange/Pretentious parity witnesses.
-/

public section

open Complex Filter Finset
open scoped Asymptotics Topology ArithmeticFunction.omega ArithmeticFunction.Omega Nat

private lemma geom_inv_pow_Icc_le {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (p : ℝ) ^ k ≤ 2 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h1 : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (p : ℝ) ^ k =
      (p : ℝ)⁻¹ * ∑ j ∈ Finset.range K, ((p : ℝ)⁻¹) ^ j := by
    rw [show Finset.Icc 1 K = Finset.Ico 1 (K + 1) by ext; simp,
      Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [one_div, inv_pow, pow_add, pow_one, mul_inv]
  have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hgeom : ∑ j ∈ Finset.range K, ((p : ℝ)⁻¹) ^ j ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_pos.mpr hr1).le)
      (by linarith [pow_nonneg hr0 K])
  have hfrac : (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 / (p : ℝ) := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (sub_pos.mpr hr1) hp_pos, inv_mul_cancel₀ hp_pos.ne']
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hinv2 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  exact (h1.trans_le (mul_le_mul_of_nonneg_left hgeom hr0)).trans hfrac

/-! ### Section 1: General Turán–Kubilius Variance Inequality, Concentration, and `L¹` Bounds -/

section TuranKubiliusConcentration

namespace NumberTheory.KneserKubiliusChamper

/-- **Turán–Kubilius Variance Inequality (Unnormalized Sum Form)**: for complex-valued additive
`f` and `x ≥ 1`, `∑ n ∈ Icc 1 ⌊x⌋₊, ‖f n - primePowerMean f x‖ ^ 2 ≤ 156 * x * B²(x)`. -/
theorem turanKubilius_additiveFunction_varianceBound
    {f : ℕ → ℂ} (hf : NumberTheory.TuranKubilius.IsAdditiveArithFn f) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n - NumberTheory.TuranKubilius.primePowerMean f x‖ ^ 2 ≤
      156 * x * NumberTheory.TuranKubilius.primePowerVarianceSq f x := by
  linarith [(inv_mul_le_iff₀ (by linarith : 0 < x)).mp
    (NumberTheory.TuranKubilius.turanKubilius_variance_inequality hf hx)]

end NumberTheory.KneserKubiliusChamper

namespace NumberTheory.TuranKubilius

/-- **Turán–Kubilius Variance Inequality for `ArithmeticFunction.IsAdditive`**. -/
theorem turanKubilius_arithmeticFunction_varianceBound
    {f : ArithmeticFunction ℂ} (hf : f.IsAdditive) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n - primePowerMean (f : ℕ → ℂ) x‖ ^ 2 ≤
      156 * x * primePowerVarianceSq (f : ℕ → ℂ) x :=
  NumberTheory.KneserKubiliusChamper.turanKubilius_additiveFunction_varianceBound
    (isAdditiveArithFn_of_arithmeticFunction hf) hx

/-- **Real-Valued Turán–Kubilius Variance Inequality**: for real-valued additive `f` and `x ≥ 1`,
squared deviations sum to at most `156 * x * ∑ q ∈ primePowersLE x, (f q) ^ 2 / q`. -/
theorem turanKubilius_additiveFunction_varianceBound_real
    {f : ℕ → ℝ} (hf : IsAdditiveArithFn f) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (f n - ∑ q ∈ primePowersLE x, f q * primePowerDensity q) ^ 2 ≤
      156 * x * ∑ q ∈ primePowersLE x, (f q) ^ 2 / (q : ℝ) := by
  linarith [(inv_mul_le_iff₀ (by linarith : 0 < x)).mp
    (turanKubilius_variance_inequality_real hf hx)]

/-- **Strongly Additive Turán–Kubilius Variance Inequality**. -/
theorem turanKubilius_stronglyAdditive_varianceBound
    {f : ℕ → ℂ} (hf : IsStronglyAdditiveArithFn f) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n - primePowerMean f x‖ ^ 2 ≤
      156 * x * primePowerVarianceSq f x :=
  NumberTheory.KneserKubiliusChamper.turanKubilius_additiveFunction_varianceBound
    hf.isAdditiveArithFn hx

private lemma sum_primePowersLE_eq_sigma {M : Type*} [AddCommMonoid M] (g : ℕ → M) (x : ℝ) :
    ∑ q ∈ primePowersLE x, g q =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), g (p ^ k) := by
  let N : ℕ := ⌊x⌋₊
  have hbij : ∑ q ∈ primePowersLE x, g q =
      ∑ u ∈ (Nat.primesLE N).sigma fun p ↦ Finset.Icc 1 (Nat.log p N), g (u.1 ^ u.2) := by
    refine Finset.sum_nbij' (fun q ↦ ⟨q.minFac, q.factorization q.minFac⟩) (fun u ↦ u.1 ^ u.2)
      (fun q hq ↦ by
        rcases mem_primePowersLE.mp hq with ⟨hqN, hpp⟩
        have hp := Nat.minFac_prime hpp.ne_one
        exact Finset.mem_sigma.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.minFac_le hpp.pos).trans hqN, hp⟩,
          Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Nat.factorization_minFac_ne_zero hpp.one_lt),
            Nat.le_log_of_pow_le hp.one_lt (hpp.minFac_pow_factorization_eq.le.trans hqN)⟩⟩)
      (fun u hu ↦ by
        rcases Finset.mem_sigma.mp hu with ⟨hpN, hk⟩
        have hpr := (Nat.mem_primesLE.mp hpN).2
        have hN0 : N ≠ 0 := by have := hpr.two_le; have := (Nat.mem_primesLE.mp hpN).1; omega
        exact mem_primePowersLE.mpr
          ⟨(Nat.pow_le_pow_right hpr.pos (Finset.mem_Icc.mp hk).2).trans
            (Nat.pow_log_le_self u.1 hN0),
            hpr.isPrimePow.pow (by have := (Finset.mem_Icc.mp hk).1; omega)⟩)
      (fun q hq ↦ by rw [(mem_primePowersLE.mp hq).2.minFac_pow_factorization_eq])
      (fun u hu ↦ by
        rcases Finset.mem_sigma.mp hu with ⟨hpN, hk⟩
        have hpr := (Nat.mem_primesLE.mp hpN).2
        have hk0 : u.2 ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        ext <;> dsimp
        · exact hpr.pow_minFac hk0
        · rw [hpr.pow_minFac hk0, Nat.factorization_pow_self hpr])
      (fun q hq ↦ by rw [(mem_primePowersLE.mp hq).2.minFac_pow_factorization_eq])
  rw [hbij, Finset.sum_sigma']

/-- **Prime-Power Variance Upper Bound for Strongly Additive Functions**: when `f` is strongly
additive, `primePowerVarianceSq f x ≤ 2 * ∑ p ∈ Nat.primesLE ⌊x⌋₊, ‖f p‖ ^ 2 / p`. -/
theorem primePowerVarianceSq_stronglyAdditive_le
    {f : ℕ → ℂ} (hf : IsStronglyAdditiveArithFn f) (x : ℝ) :
    primePowerVarianceSq f x ≤ 2 * ∑ p ∈ Nat.primesLE ⌊x⌋₊, ‖f p‖ ^ 2 / (p : ℝ) := by
  rw [primePowerVarianceSq_def, sum_primePowersLE_eq_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
  have h2 : ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), ‖f (p ^ k)‖ ^ 2 / ((p ^ k : ℕ) : ℝ) =
      ‖f p‖ ^ 2 * ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), (1 : ℝ) / (p : ℝ) ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [hf.map_prime_pow hpr (Finset.mem_Icc.mp hk).1]; push_cast; ring
  rw [h2]
  exact (mul_le_mul_of_nonneg_left (geom_inv_pow_Icc_le hpr _) (sq_nonneg _)).trans_eq (by ring)

private lemma sum_Icc_primePowerDensity_eq {p : ℕ} (hp : p.Prime) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, primePowerDensity (p ^ k) =
      (1 : ℝ) / (p : ℝ) - (1 : ℝ) / (p : ℝ) ^ (K + 1) := by
  induction K, hK using Nat.le_induction with
  | base => simpa [pow_one] using primePowerDensity_prime_pow hp le_rfl
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤
      k + 1), ih, primePowerDensity_prime_pow hp (by omega)]
    ring

/-- **Prime-Mean Error Bound for Strongly Additive Functions**: for strongly additive `f : ℕ → ℂ`
and `1 ≤ x`, `‖primePowerMean f x - ∑ p ≤ x, f p / p‖ ^ 2 ≤ ∑ p ≤ x, ‖f p‖ ^ 2 / p`. -/
theorem norm_primePowerMean_stronglyAdditive_sub_primeSum_sq_le
    {f : ℕ → ℂ} (hf : IsStronglyAdditiveArithFn f) {x : ℝ} (hx : 1 ≤ x) :
    ‖primePowerMean f x - ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / (p : ℂ)‖ ^ 2 ≤
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ‖f p‖ ^ 2 / (p : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hfl : ⌊x⌋₊ ≠ 0 := (Nat.floor_pos.mpr hx).ne'
  have hmean : primePowerMean f x = ∑ p ∈ Nat.primesLE ⌊x⌋₊,
      f p * ((1 : ℝ) / (p : ℝ) - (1 : ℝ) / (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1) : ℝ) := by
    rw [primePowerMean_def, sum_primePowersLE_eq_sigma]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hlog_pos : 1 ≤ Nat.log p ⌊x⌋₊ :=
      (Nat.le_log_iff_pow_le hpr.one_lt hfl).mpr (by simpa using (Nat.mem_primesLE.mp hp).1)
    rw [show ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), f (p ^ k) * (primePowerDensity (p ^ k) : ℂ) =
        f p * ((∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), primePowerDensity (p ^ k) : ℝ) : ℂ) from by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hf.map_prime_pow hpr (Finset.mem_Icc.mp hk).1],
      sum_Icc_primePowerDensity_eq hpr hlog_pos]
  rw [hmean, ← Finset.sum_sub_distrib]
  have hdiff : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      f p * ((1 : ℝ) / (p : ℝ) - (1 : ℝ) / (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1) : ℝ) - f p / (p : ℂ) =
      -(f p * ((1 : ℝ) / (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1) : ℝ)) := fun p _ ↦ by push_cast; ring
  rw [Finset.sum_congr rfl hdiff, Finset.sum_neg_distrib, norm_neg]
  have htri : ‖∑ p ∈ Nat.primesLE ⌊x⌋₊,
        f p * ((1 : ℝ) / (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1) : ℝ)‖ ≤
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ‖f p‖ / x := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    have h1 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ ((p ^ (Nat.log p ⌊x⌋₊ + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (Nat.mem_primesLE.mp hp).2.one_lt ⌊x⌋₊
    have hlt : x < (p : ℝ) ^ (Nat.log p ⌊x⌋₊ + 1) := by
      push_cast at h1; linarith [Nat.lt_floor_add_one x]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hx_pos hlt.le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Nat.primesLE ⌊x⌋₊)
    (fun p ↦ ‖f p‖ / Real.sqrt (p : ℝ)) (fun p ↦ Real.sqrt (p : ℝ) / x)
  have hcs_lhs : (∑ p ∈ Nat.primesLE ⌊x⌋₊,
      (‖f p‖ / Real.sqrt (p : ℝ)) * (Real.sqrt (p : ℝ) / x)) =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ‖f p‖ / x := Finset.sum_congr rfl fun p hp ↦ by
    have hsq : Real.sqrt (p : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos)).ne'
    field_simp [hsq]
  have hcs_a : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (‖f p‖ / Real.sqrt (p : ℝ)) ^ 2 =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ‖f p‖ ^ 2 / (p : ℝ) :=
    Finset.sum_congr rfl fun p _ ↦ by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  rw [hcs_lhs, hcs_a] at hcs
  have hcs_b : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.sqrt (p : ℝ) / x) ^ 2 ≤ 1 := by
    calc _ = ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) / x ^ 2 :=
          Finset.sum_congr rfl fun p _ ↦ by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
      _ ≤ ∑ _p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / x := Finset.sum_le_sum fun p hp ↦ by
          have hp_le : (p : ℝ) ≤ x :=
            (Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).1).trans (Nat.floor_le (by linarith))
          rw [div_le_div_iff₀ (sq_pos_of_ne_zero hx_pos.ne') hx_pos]; nlinarith
      _ = ((Nat.primesLE ⌊x⌋₊).card : ℝ) * ((1 : ℝ) / x) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ x * ((1 : ℝ) / x) := mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr ((Finset.card_le_card fun p hp ↦ Finset.mem_Icc.mpr
            ⟨(Nat.mem_primesLE.mp hp).2.one_le, (Nat.mem_primesLE.mp hp).1⟩).trans
            (by simp))).trans (Nat.floor_le (by linarith))) (by positivity)
      _ = 1 := mul_one_div_cancel hx_pos.ne'
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (hcs.trans (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ ↦ by positivity) hcs_b))

/-- **Strongly Additive Prime-Only Turán–Kubilius Variance Inequality**: for strongly additive
`f : ℕ → ℂ` and `1 ≤ x`, `∑ n ≤ x, ‖f n - ∑ p ≤ x, f p / p‖ ^ 2 ≤ 626 * x * ∑ p ≤ x,
  ‖f p‖ ^ 2 / p`. -/
theorem turanKubilius_stronglyAdditive_primeMean_varianceBound
    {f : ℕ → ℂ} (hf : IsStronglyAdditiveArithFn f) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n - ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / (p : ℂ)‖ ^ 2 ≤
      626 * x * ∑ p ∈ Nat.primesLE ⌊x⌋₊, ‖f p‖ ^ 2 / (p : ℝ) := by
  let A := primePowerMean f x
  let Ap := ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / (p : ℂ)
  let Bp := ∑ p ∈ Nat.primesLE ⌊x⌋₊, ‖f p‖ ^ 2 / (p : ℝ)
  have h1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n - Ap‖ ^ 2 ≤
      2 * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n - A‖ ^ 2) +
        2 * (((Finset.Icc 1 ⌊x⌋₊).card : ℝ) * ‖A - Ap‖ ^ 2) := by
    calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (2 * ‖f n - A‖ ^ 2 + 2 * ‖A - Ap‖ ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ by
            have htri := norm_add_le (f n - A) (A - Ap)
            rw [show f n - A + (A - Ap) = f n - Ap by ring] at htri
            nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖f n - A‖ - ‖A - Ap‖)]
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  have hcard : ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) ≤ x := by
    simp only [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by linarith)
  have hterm1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n - A‖ ^ 2 ≤ 312 * x * Bp :=
    (turanKubilius_stronglyAdditive_varianceBound hf hx).trans
      ((mul_le_mul_of_nonneg_left (primePowerVarianceSq_stronglyAdditive_le hf x)
        (by positivity)).trans_eq (by ring))
  have hterm2 := mul_le_mul hcard (norm_primePowerMean_stronglyAdditive_sub_primeSum_sq_le hf hx)
    (sq_nonneg _) (by linarith)
  linarith

/-- **Chebyshev–Markov Exceptional-Set Bound (Complex)**: count of `n ≤ x` with
`‖f n - primePowerMean f x‖ ≥ δ` is at most `156 * x * primePowerVarianceSq f x / δ ^ 2`. -/
theorem turanKubilius_chebyshev_exceptionalCard_le
    {f : ℕ → ℂ} (hf : IsAdditiveArithFn f) {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ δ ≤ ‖f n - primePowerMean f x‖)).card : ℝ) ≤
      156 * x * primePowerVarianceSq f x / δ ^ 2 := by
  let S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ δ ≤ ‖f n - primePowerMean f x‖)
  rw [le_div_iff₀ (sq_pos_of_pos hδ)]
  calc (S.card : ℝ) * δ ^ 2 = ∑ _n ∈ S, δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ S, ‖f n - primePowerMean f x‖ ^ 2 :=
        Finset.sum_le_sum fun n hn ↦ pow_le_pow_left₀ hδ.le (Finset.mem_filter.mp hn).2 2
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n - primePowerMean f x‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    _ ≤ 156 * x * primePowerVarianceSq f x :=
        NumberTheory.KneserKubiliusChamper.turanKubilius_additiveFunction_varianceBound hf hx

private lemma isAdditive_ofReal_comp {f : ℕ → ℝ} (hf : IsAdditiveArithFn f) :
    IsAdditiveArithFn (fun n ↦ (f n : ℂ)) :=
  ⟨by simp [hf.map_one], fun _ _ hm hn hc ↦ by simp [hf.map_mul_of_coprime hm hn hc]⟩

private lemma primePowerMean_ofReal_comp (f : ℕ → ℝ) (x : ℝ) :
    primePowerMean (fun n ↦ (f n : ℂ)) x =
      ((∑ q ∈ primePowersLE x, f q * primePowerDensity q : ℝ) : ℂ) := by
  rw [primePowerMean_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma primePowerVarianceSq_ofReal_comp (f : ℕ → ℝ) (x : ℝ) :
    primePowerVarianceSq (fun n ↦ (f n : ℂ)) x =
      ∑ q ∈ primePowersLE x, (f q) ^ 2 / (q : ℝ) := by
  rw [primePowerVarianceSq_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Complex.norm_real, Real.norm_eq_abs]

/-- **Chebyshev–Markov Exceptional-Set Bound (Real)**: real-valued Turán–Kubilius concentration. -/
theorem turanKubilius_chebyshev_exceptionalCard_real_le
    {f : ℕ → ℝ} (hf : IsAdditiveArithFn f) {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        δ ≤ |f n - ∑ q ∈ primePowersLE x, f q * primePowerDensity q|)).card : ℝ) ≤
      156 * x * (∑ q ∈ primePowersLE x, (f q) ^ 2 / (q : ℝ)) / δ ^ 2 := by
  have h := turanKubilius_chebyshev_exceptionalCard_le (isAdditive_ofReal_comp hf) hx hδ
  rw [primePowerMean_ofReal_comp, primePowerVarianceSq_ofReal_comp] at h
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h

/-- **`L¹` Mean-Deviation Bound (Complex)**: by Cauchy–Schwarz and Turán–Kubilius,
`∑ n ≤ x, ‖f n - primePowerMean f x‖ ≤ Real.sqrt (156 * primePowerVarianceSq f x) * x`. -/
theorem turanKubilius_L1_meanDeviation_le
    {f : ℕ → ℂ} (hf : IsAdditiveArithFn f) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n - primePowerMean f x‖ ≤
      Real.sqrt (156 * primePowerVarianceSq f x) * x := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 ⌊x⌋₊)
    (fun _ ↦ (1 : ℝ)) (fun n ↦ ‖f n - primePowerMean f x‖)
  simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one] at hcs
  have hx_nn : 0 ≤ x := by linarith
  have hvar_nn := primePowerVarianceSq_nonneg f x
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n - primePowerMean f x‖) ^ 2
      ≤ (⌊x⌋₊ : ℝ) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n - primePowerMean f x‖ ^ 2 := hcs
    _ ≤ x * (156 * x * primePowerVarianceSq f x) :=
        mul_le_mul (Nat.floor_le hx_nn)
          (NumberTheory.KneserKubiliusChamper.turanKubilius_additiveFunction_varianceBound hf hx)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hx_nn
    _ = (Real.sqrt (156 * primePowerVarianceSq f x) * x) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

/-- **`L¹` Mean-Deviation Bound (Real)**: Cauchy–Schwarz `L¹` deviation bound for real-valued
additive functions. -/
theorem turanKubilius_L1_meanDeviation_real_le
    {f : ℕ → ℝ} (hf : IsAdditiveArithFn f) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |f n - ∑ q ∈ primePowersLE x, f q * primePowerDensity q| ≤
      Real.sqrt (156 * ∑ q ∈ primePowersLE x, (f q) ^ 2 / (q : ℝ)) * x := by
  have h := turanKubilius_L1_meanDeviation_le (isAdditive_ofReal_comp hf) hx
  rw [primePowerMean_ofReal_comp, primePowerVarianceSq_ofReal_comp] at h
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h

end NumberTheory.TuranKubilius

end TuranKubiliusConcentration

/-! ### Section 2: Hardy–Ramanujan Normal Order `log log n` for `ω(n)` and `Ω(n)` -/

section HardyRamanujanNormalOrder

namespace NumberTheory.TuranKubilius

private lemma log_log_pos_of_three_le_real {x : ℝ} (hx : 3 ≤ x) : 0 < Real.log (Real.log x) :=
  Real.log_pos (by simpa [Real.log_exp] using
    Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < x))

private lemma abs_log_log_sub_le_log_two {y x : ℝ} (hx16 : 16 ≤ x)
    (hy_low : Real.sqrt x ≤ y) (hy_high : y ≤ x) :
    |Real.log (Real.log x) - Real.log (Real.log y)| ≤ Real.log 2 := by
  have hx_pos : 0 < x := by linarith
  have hsqrt_ge4 : 4 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hlog_sqrt : 1 < Real.log (Real.sqrt x) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < Real.sqrt x)
  have hlog_x_pos : 0 < Real.log x := by linarith [Real.log_sqrt hx_pos.le]
  have hlog_y_ge : (1 / 2 : ℝ) * Real.log x ≤ Real.log y := by
    rw [show (1 / 2 : ℝ) * Real.log x = Real.log (Real.sqrt x) by
      rw [Real.log_sqrt hx_pos.le]; ring]
    exact Real.log_le_log (by positivity) hy_low
  have hll_le : Real.log (Real.log y) ≤ Real.log (Real.log x) :=
    Real.log_le_log (by linarith) (Real.log_le_log (by linarith) hy_high)
  have hll_ge : Real.log (Real.log x) - Real.log 2 ≤ Real.log (Real.log y) := by
    rw [show Real.log (Real.log x) - Real.log 2 = Real.log ((1 / 2 : ℝ) * Real.log x) by
      rw [Real.log_mul (by norm_num) hlog_x_pos.ne', one_div, Real.log_inv]; ring]
    exact Real.log_le_log (by positivity) hlog_y_ge
  rw [abs_of_nonneg (sub_nonneg.mpr hll_le)]; linarith

private lemma tendsto_sqrt_div_self : Tendsto (fun x : ℝ ↦ Real.sqrt x / x) atTop (𝓝 0) := by
  have heq : (fun x : ℝ ↦ Real.sqrt x / x) =ᶠ[atTop] (fun x : ℝ ↦ 1 / Real.sqrt x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_eq_div_iff hx.ne' (Real.sqrt_pos.mpr hx).ne', one_mul, Real.mul_self_sqrt hx.le]
  exact (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).congr' heq.symm

private lemma card_div_le_of_subset_union {α : Type*} [DecidableEq α]
    {S A B : Finset α} (hsub : S ⊆ A ∪ B) {x : ℝ} (hx : 0 < x) :
    (S.card : ℝ) / x ≤ (A.card : ℝ) / x + (B.card : ℝ) / x := by
  rw [← add_div]; exact div_le_div_of_nonneg_right
    (by exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le A B)) hx.le

private lemma card_div_le_sqrt_union {S T : Finset ℕ} {x : ℝ} (hx : 0 < x)
    (hsub : S ⊆ Finset.Icc 1 ⌊Real.sqrt x⌋₊ ∪ T) :
    (S.card : ℝ) / x ≤ Real.sqrt x / x + (T.card : ℝ) / x := by
  refine (card_div_le_of_subset_union hsub hx).trans (add_le_add ?_ le_rfl)
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact div_le_div_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg x)) hx.le

private lemma selfCentered_concentration_of_chebyshev {g : ℕ → ℝ}
    (hg : ∀ {ψ : ℝ → ℝ}, Tendsto ψ atTop atTop →
      Tendsto (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        |g n - Real.log (Real.log x)| >
          ψ x * Real.sqrt (Real.log (Real.log x)))).card : ℝ) / x) atTop (𝓝 0))
    {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) :
    Tendsto (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
      |g n - Real.log (Real.log (n : ℝ))| >
        ψ x * Real.sqrt (Real.log (Real.log x)))).card : ℝ) / x) atTop (𝓝 0) := by
  let ψ₂ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * ψ x
  have hψ₂ : Tendsto ψ₂ atTop atTop := Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hψ
  have hprod_tend : Tendsto (fun x : ℝ ↦ ψ₂ x * Real.sqrt (Real.log (Real.log x))) atTop atTop :=
    Tendsto.atTop_mul_atTop₀ hψ₂
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
  refine squeeze_zero' (Eventually.of_forall fun x ↦ ?_) ?_
    (by simpa using tendsto_sqrt_div_self.add (hg hψ₂))
  · by_cases hx0 : 0 ≤ x
    · exact div_nonneg (Nat.cast_nonneg _) hx0
    · simp [Nat.floor_of_nonpos (le_of_not_ge hx0)]
  · filter_upwards [eventually_ge_atTop (16 : ℝ),
      hprod_tend.eventually_ge_atTop (Real.log 2)] with x hx16 hgauge
    have hx_pos : 0 < x := by linarith
    refine card_div_le_sqrt_union hx_pos fun n hn ↦ ?_
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, hgt⟩
    by_cases hnM : n ≤ ⌊Real.sqrt x⌋₊
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnIcc).1, hnM⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnIcc, ?_⟩)
      have hlog_err :=
        abs_log_log_sub_le_log_two hx16 ((Nat.lt_floor_add_one (Real.sqrt x)).trans_le
        (by exact_mod_cast Nat.lt_of_not_ge hnM)).le
        ((Nat.cast_le.mpr (Finset.mem_Icc.mp hnIcc).2).trans (Nat.floor_le hx_pos.le))
      have htri := abs_sub_le (g n) (Real.log (Real.log x)) (Real.log (Real.log (n : ℝ)))
      dsimp [ψ₂] at hgauge ⊢; linarith

/-- **Self-Centered Hardy–Ramanujan Concentration for `ω(n)`** around `log (log n)`. -/
theorem hardyRamanujan_omega_selfCentered_chebyshevConcentration
    {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) :
    Tendsto (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        |(ω n : ℝ) - Real.log (Real.log (n : ℝ))| >
          ψ x * Real.sqrt (Real.log (Real.log x)))).card : ℝ) / x) atTop (𝓝 0) :=
  selfCentered_concentration_of_chebyshev (fun h ↦ hardyRamanujan_omega_normalOrder h) hψ

/-- **Self-Centered Hardy–Ramanujan Concentration for `Ω(n)`** around `log (log n)`. -/
theorem hardyRamanujan_bigOmega_selfCentered_chebyshevConcentration
    {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) :
    Tendsto (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        |(Ω n : ℝ) - Real.log (Real.log (n : ℝ))| >
          ψ x * Real.sqrt (Real.log (Real.log x)))).card : ℝ) / x) atTop (𝓝 0) :=
  selfCentered_concentration_of_chebyshev (fun h ↦ hardyRamanujan_bigOmega_normalOrder h) hψ

private lemma pointwise_normalOrder_log_log_of_eps {g : ℕ → ℝ}
    (heps : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        |g n - Real.log (Real.log x)| > ε * Real.log (Real.log x))).card : ℝ) / x)
        atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter (fun n ↦
        |g n - Real.log (Real.log (n : ℝ))| >
          ε * Real.log (Real.log (n : ℝ)))).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have heps_nat : Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter (fun n ↦
        |g n - Real.log (Real.log (N : ℝ))| >
          (ε / 2) * Real.log (Real.log (N : ℝ)))).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    refine ((heps (by positivity : 0 < ε / 2)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards with N; dsimp only [Function.comp_def]; rw [Nat.floor_natCast]
  have hll_nat : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun N ↦ by positivity) ?_
    (by simpa using (tendsto_sqrt_div_self.comp tendsto_natCast_atTop_atTop).add heps_nat)
  filter_upwards [eventually_ge_atTop 16,
    hll_nat.eventually_ge_atTop (4 * Real.log 2 / min 1 ε)] with N hN16 hll_ge
  have hNR_pos : (0 : ℝ) < N := by positivity
  have hNR16 : (16 : ℝ) ≤ N := by exact_mod_cast hN16
  have hmin_pos : 0 < min 1 ε := lt_min one_pos hε
  have hll_N_nn : 0 ≤ Real.log (Real.log (N : ℝ)) :=
    (log_log_pos_of_three_le_real (by linarith)).le
  have hlog2_le_eps : Real.log 2 ≤ (ε / 4) * Real.log (Real.log (N : ℝ)) := by
    have := (div_le_iff₀ hmin_pos).mp hll_ge
    linarith [mul_le_mul_of_nonneg_left (min_le_right 1 ε) hll_N_nn]
  refine card_div_le_sqrt_union hNR_pos fun n hn ↦ ?_
  rcases Finset.mem_filter.mp hn with ⟨hnIcc, hgt⟩
  by_cases hnM : n ≤ ⌊Real.sqrt (N : ℝ)⌋₊
  · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnIcc).1, hnM⟩)
  · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnIcc, ?_⟩)
    have hn_gt_sqrt : Real.sqrt (N : ℝ) < (n : ℝ) :=
      (Nat.lt_floor_add_one (Real.sqrt (N : ℝ))).trans_le (by exact_mod_cast Nat.lt_of_not_ge hnM)
    have hlog_err := abs_log_log_sub_le_log_two hNR16 hn_gt_sqrt.le
      (by exact_mod_cast (Finset.mem_Icc.mp hnIcc).2)
    have hlog2_le1 : Real.log 2 ≤ (1 / 4 : ℝ) * Real.log (Real.log (N : ℝ)) := by
      have := (div_le_iff₀ hmin_pos).mp hll_ge
      linarith [mul_le_mul_of_nonneg_left (min_le_left 1 ε) hll_N_nn]
    have hll_n_ge : (3 / 4 : ℝ) * Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (n : ℝ)) := by
      have := (abs_le.mp hlog_err).2; linarith
    have htri := abs_sub_le (g n) (Real.log (Real.log (N : ℝ))) (Real.log (Real.log (n : ℝ)))
    have h_eps_n : (3 * ε / 4) * Real.log (Real.log (N : ℝ)) ≤ ε * Real.log (Real.log (n : ℝ)) :=
      (show (3 * ε / 4) * Real.log (Real.log (N : ℝ)) =
        ε * ((3 / 4 : ℝ) * Real.log (Real.log (N : ℝ))) by ring).trans_le
        (mul_le_mul_of_nonneg_left hll_n_ge hε.le)
    linarith

/-- **Hardy–Ramanujan Pointwise Normal Order for `ω(n)`**. -/
theorem hardyRamanujan_omega_pointwiseNormalOrder {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter (fun n ↦
        |(ArithmeticFunction.cardDistinctFactors n : ℝ) - Real.log (Real.log (n : ℝ))| >
          ε * Real.log (Real.log (n : ℝ)))).card : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
  pointwise_normalOrder_log_log_of_eps (fun h ↦ hardyRamanujan_omega_normalOrder_eps h) hε

/-- **Hardy–Ramanujan Pointwise Normal Order for `Ω(n)`**. -/
theorem hardyRamanujan_bigOmega_pointwiseNormalOrder {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter (fun n ↦
        |(ArithmeticFunction.cardFactors n : ℝ) - Real.log (Real.log (n : ℝ))| >
          ε * Real.log (Real.log (n : ℝ)))).card : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
  pointwise_normalOrder_log_log_of_eps (fun h ↦ hardyRamanujan_bigOmega_normalOrder_eps h) hε

/-- **Exceptional-Set Negligibility of `Ω(n) - ω(n)`**: density `0` when `|Ω - ω| > ε log log`. -/
theorem bigOmega_sub_omega_exceptionalRatio_tendsto_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter (fun n ↦
        |(ArithmeticFunction.cardFactors n : ℝ) -
          (ArithmeticFunction.cardDistinctFactors n : ℝ)| >
          ε * Real.log (Real.log (n : ℝ)))).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have h1 := hardyRamanujan_bigOmega_pointwiseNormalOrder (by positivity : 0 < ε / 2)
  have h2 := hardyRamanujan_omega_pointwiseNormalOrder (by positivity : 0 < ε / 2)
  refine squeeze_zero' (Eventually.of_forall fun N ↦ by positivity) ?_ (by simpa using h1.add h2)
  filter_upwards [eventually_ge_atTop 1] with N hN1
  refine card_div_le_of_subset_union (fun n hn ↦ ?_) (Nat.cast_pos.mpr hN1)
  rcases Finset.mem_filter.mp hn with ⟨hnIcc, hgt⟩
  by_contra hnot; rw [Finset.mem_union, not_or] at hnot
  have hle1 : |(ArithmeticFunction.cardFactors n : ℝ) - Real.log (Real.log (n : ℝ))| ≤
      (ε / 2) * Real.log (Real.log (n : ℝ)) := by
    by_contra hlt; exact hnot.1 (Finset.mem_filter.mpr ⟨hnIcc, lt_of_not_ge hlt⟩)
  have hle2 : |(ArithmeticFunction.cardDistinctFactors n : ℝ) - Real.log (Real.log (n : ℝ))| ≤
      (ε / 2) * Real.log (Real.log (n : ℝ)) := by
    by_contra hlt; exact hnot.2 (Finset.mem_filter.mpr ⟨hnIcc, lt_of_not_ge hlt⟩)
  have htri := abs_sub_le (ArithmeticFunction.cardFactors n : ℝ) (Real.log (Real.log (n : ℝ)))
    (ArithmeticFunction.cardDistinctFactors n : ℝ)
  rw [abs_sub_comm (Real.log (Real.log (n : ℝ))) _] at htri; linarith

end NumberTheory.TuranKubilius

namespace NumberTheory.KneserKubiliusChamper

/-- **Hardy–Ramanujan Normal Order Theorem for `ω(n)` and `Ω(n)`**: both have pointwise
normal order `log (log n)`. -/
theorem hardyRamanujan_omegaNormalOrder_logLogN :
    (∀ ε > 0, Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter (fun n ↦
        |(ArithmeticFunction.cardDistinctFactors n : ℝ) - Real.log (Real.log (n : ℝ))| >
          ε * Real.log (Real.log (n : ℝ)))).card : ℝ) / (N : ℝ)) atTop (𝓝 0)) ∧
    (∀ ε > 0, Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter (fun n ↦
        |(ArithmeticFunction.cardFactors n : ℝ) - Real.log (Real.log (n : ℝ))| >
          ε * Real.log (Real.log (n : ℝ)))).card : ℝ) / (N : ℝ)) atTop (𝓝 0)) :=
  ⟨fun _ hε ↦ NumberTheory.TuranKubilius.hardyRamanujan_omega_pointwiseNormalOrder hε,
    fun _ hε ↦ NumberTheory.TuranKubilius.hardyRamanujan_bigOmega_pointwiseNormalOrder hε⟩

end NumberTheory.KneserKubiliusChamper

end HardyRamanujanNormalOrder

/-! ### Section 3: Wintner's Convolution Theorem and Delange–Wintner Mean-Value Theory -/

section WintnerAndDelangeHalasz

namespace ArithmeticFunction

private lemma card_filter_dvd_Icc_eq (N d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 N).filter (d ∣ ·)).card = N / d := by
  have hbij : (Finset.Icc 1 N).filter (d ∣ ·) = (Finset.Icc 1 (N / d)).image (fun k ↦ d * k) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    exact ⟨fun ⟨⟨hn1, hnN⟩, ⟨k, hk⟩⟩ ↦ ⟨k, ⟨Nat.pos_of_ne_zero fun h ↦ by simp [hk, h] at hn1,
        (Nat.le_div_iff_mul_le hd).mpr (mul_comm d k ▸ hk ▸ hnN)⟩, hk.symm⟩,
      fun ⟨k, ⟨hk1, hkN⟩, hk⟩ ↦ ⟨⟨hk ▸ Nat.mul_pos hd hk1,
        hk ▸ mul_comm d k ▸ (Nat.le_div_iff_mul_le hd).mp hkN⟩, ⟨k, hk.symm⟩⟩⟩
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.mul_left_cancel hd h)]; simp

/-- **Dirichlet Convolution Hyperbola Identity**: for any `g : ArithmeticFunction ℂ` and `N : ℕ`,
`∑ n ∈ Icc 1 N, (ζ * g) n = ∑ d ∈ Icc 1 N, g d * (N / d : ℕ)`. -/
theorem sum_Icc_zeta_mul_eq (g : ArithmeticFunction ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((zeta : ArithmeticFunction ℂ) * g) n =
      ∑ d ∈ Finset.Icc 1 N, g d * ((N / d : ℕ) : ℂ) := by
  simp_rw [coe_zeta_mul_apply]
  calc ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, g d
      = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ n then g d else 0 := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨fun ⟨hd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hn_pos,
            (Nat.le_of_dvd hn_pos hd).trans (Finset.mem_Icc.mp hn).2⟩, hd⟩,
          fun ⟨_, hd⟩ ↦ ⟨hd, hn_pos.ne'⟩⟩
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if d ∣ n then g d else 0 := Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 N, g d * ((N / d : ℕ) : ℂ) := Finset.sum_congr rfl fun d hd ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          card_filter_dvd_Icc_eq N d (Finset.mem_Icc.mp hd).1, mul_comm]

/-- **Wintner's Convolution Mean-Value Theorem**: if `f = ζ * g` on `ArithmeticFunction ℂ` and
`∑ ‖g n‖ / n < ∞`, then `(N : ℂ)⁻¹ * ∑_{1 ≤ n ≤ N} f n → ∑' d, g d / d` as `N → ∞`. -/
theorem wintner_convolution_meanValue
    {f g : ArithmeticFunction ℂ} (hf : f = (zeta : ArithmeticFunction ℂ) * g)
    (hsum : Summable (fun n : ℕ ↦ ‖g n‖ / (n : ℝ))) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n)
      atTop (𝓝 (∑' d : ℕ, g d / (d : ℂ))) := by
  have hsum_c : Summable (fun d : ℕ ↦ g d / (d : ℂ)) :=
    Summable.of_norm (hsum.congr fun d ↦ by rw [norm_div, Complex.norm_natCast])
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨D, hD⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hsum.tendsto_sum_tsum_nat) (ε / 3) (by positivity))
  have hD_tail : ∑' k : ℕ, ‖g (k + (D + 1))‖ / ((k + (D + 1) : ℕ) : ℝ) < ε / 3 := by
    have hsplit := hsum.sum_add_tsum_nat_add (D + 1)
    have hdist := hD (D + 1) (by omega); rw [Real.dist_eq, abs_sub_comm] at hdist
    rwa [show (∑' d : ℕ, ‖g d‖ / (d : ℝ)) - ∑ d ∈ Finset.range (D + 1), ‖g d‖ / (d : ℝ) =
        ∑' k : ℕ, ‖g (k + (D + 1))‖ / ((k + (D + 1) : ℕ) : ℝ) by linarith,
      abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hdist
  let B : ℝ := ∑ d ∈ Finset.Icc 1 D, ‖g d‖
  filter_upwards [eventually_ge_atTop (max D 1), (Metric.tendsto_nhds.mp
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun N : ℕ ↦ B / (N : ℝ)) atTop (𝓝 0))) (ε / 3) (by positivity)] with N hND hBN
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right D 1).trans hND)
  have hND' : D ≤ N := (le_max_left D 1).trans hND
  have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let S_head := ∑ d ∈ Finset.Icc 1 D, g d * (((N / d : ℕ) : ℂ) / (N : ℂ))
  let S_mid := ∑ d ∈ Finset.Ioc D N, g d * (((N / d : ℕ) : ℂ) / (N : ℂ))
  let L_head := ∑ d ∈ Finset.Icc 1 D, g d / (d : ℂ)
  let L_tail := ∑' k : ℕ, g (k + (D + 1)) / ((k + (D + 1) : ℕ) : ℂ)
  have hrewrite : (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n = S_head + S_mid := by
    have h1 : Finset.Icc 1 N = Finset.Icc 1 D ∪ Finset.Ioc D N := by ext d; simp; omega
    have h2 : Disjoint (Finset.Icc 1 D) (Finset.Ioc D N) := Finset.disjoint_left.mpr fun _ a b ↦ by
      rw [Finset.mem_Icc] at a; rw [Finset.mem_Ioc] at b; omega
    rw [hf, sum_Icc_zeta_mul_eq, Finset.mul_sum,
      Finset.sum_congr rfl fun d _ ↦ (by ring : (N : ℂ)⁻¹ * (g d * ((N / d : ℕ) : ℂ)) =
        g d * (((N / d : ℕ) : ℂ) / (N : ℂ))), h1, Finset.sum_union h2]
  have htsum_split : ∑' d : ℕ, g d / (d : ℂ) = L_head + L_tail := by
    have hs := (hsum_c.sum_add_tsum_nat_add (D + 1)).symm
    have hr : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by ext d; simp; omega
    rwa [hr, Finset.sum_insert (by simp), g.map_zero, zero_div, zero_add] at hs
  have hterm1 : ‖S_head - L_head‖ < ε / 3 := by
    have hle : ‖S_head - L_head‖ ≤ B / (N : ℝ) := by
      dsimp only [S_head, L_head, B]; rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hdR_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      rw [show g d * (((N / d : ℕ) : ℂ) / (N : ℂ)) - g d / (d : ℂ) =
          g d * ((((N / d : ℕ) : ℝ) / (N : ℝ) - 1 / (d : ℝ) : ℝ) : ℂ) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hdiv_le : ((N / d : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (d : ℝ) := by
        rw [div_le_div_iff₀ hNR_pos hdR_pos, one_mul]; exact_mod_cast Nat.div_mul_le_self N d
      have hdiv_ge : 1 / (d : ℝ) - ((N / d : ℕ) : ℝ) / (N : ℝ) ≤ (N : ℝ)⁻¹ := by
        have hr : (N : ℝ) ≤ (d : ℝ) * ((N / d : ℕ) + 1) := by
          exact_mod_cast (Nat.lt_mul_div_succ N hd_pos).le
        rw [← one_div, sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hdR_pos hNR_pos]; linarith
      rwa [abs_of_nonpos (sub_nonpos.mpr hdiv_le), neg_sub]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hBN; exact hle.trans_lt hBN
  have hterm2 : ‖S_mid‖ < ε / 3 := by
    have hIoc : Finset.Ioc D N = (Finset.range (N - D)).image (fun k ↦ k + (D + 1)) := by
      ext d; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨hd1, hd2⟩ ↦ ⟨d - (D + 1), by omega, by omega⟩,
        fun ⟨k, hk, h⟩ ↦ by subst h; omega⟩
    have hle : ‖S_mid‖ ≤
        ∑ k ∈ Finset.range (N - D), ‖g (k + (D + 1))‖ / ((k + (D + 1) : ℕ) : ℝ) := by
      refine (norm_sum_le _ _).trans ?_; rw [hIoc, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, div_eq_mul_inv (‖g _‖),
        inv_eq_one_div]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [div_le_div_iff₀ hNR_pos (by positivity : (0 : ℝ) < (k + (D + 1) : ℕ)), one_mul]
      exact_mod_cast Nat.div_mul_le_self N (k + (D + 1))
    exact (hle.trans (((summable_nat_add_iff (D + 1)).mpr hsum).sum_le_tsum
      (Finset.range (N - D)) fun _ _ ↦ by positivity)).trans_lt hD_tail
  have hterm3 : ‖L_tail‖ < ε / 3 :=
    ((norm_tsum_le_tsum_norm ((summable_nat_add_iff (D + 1)).mpr hsum_c).norm).trans_eq
      (tsum_congr fun k ↦ by rw [norm_div, Complex.norm_natCast])).trans_lt hD_tail
  rw [Complex.dist_eq, hrewrite, htsum_split,
    show S_head + S_mid - (L_head + L_tail) = (S_head - L_head) + S_mid + -L_tail by ring]
  have h2 := norm_add_le ((S_head - L_head) + S_mid) (-L_tail)
  rw [norm_neg] at h2; linarith [norm_add_le (S_head - L_head) S_mid]

/-- **Wintner's Mean-Value Theorem via Möbius Inversion**: for `f : ArithmeticFunction ℂ` with
`∑ ‖(μ * f) n‖ / n < ∞`, `(N : ℂ)⁻¹ * ∑_{1 ≤ n ≤ N} f n → ∑' d, (μ * f) d / d`. -/
theorem wintner_moebiusInversion_meanValue (f : ArithmeticFunction ℂ)
    (hsum : Summable (fun n : ℕ ↦ ‖((moebius : ArithmeticFunction ℂ) * f) n‖ / (n : ℝ))) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n)
      atTop (𝓝 (∑' d : ℕ, ((moebius : ArithmeticFunction ℂ) * f) d / (d : ℂ))) :=
  wintner_convolution_meanValue (by rw [← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]) hsum

/-- Multiplicativity is preserved under Möbius convolution `μ * f`. -/
theorem isMultiplicative_moebius_mul {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) :
    ((moebius : ArithmeticFunction ℂ) * f).IsMultiplicative :=
  (isMultiplicative_moebius.intCast).mul hf

/-- At a prime power `p ^ (m + 1)`, `(μ * f) (p ^ (m + 1)) = f (p ^ (m + 1)) - f (p ^ m)`. -/
theorem moebius_mul_apply_prime_pow_succ {f : ArithmeticFunction ℂ} {p : ℕ} (hp : p.Prime)
    (m : ℕ) :
    ((moebius : ArithmeticFunction ℂ) * f) (p ^ (m + 1)) = f (p ^ (m + 1)) - f (p ^ m) := by
  rw [_root_.ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (f := fun x y ↦ ((moebius : ArithmeticFunction ℂ) x) * f y),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  dsimp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h1 : p ^ (m + 1) / p ^ 1 = p ^ m := by rw [pow_one, pow_succ, Nat.mul_div_cancel _ hp.pos]
  have htail : ∑ j ∈ Finset.range m,
      ((moebius : ArithmeticFunction ℂ) (p ^ (j + 2))) * f (p ^ (m + 1) / p ^ (j + 2)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hm2 : moebius (p ^ (j + 2)) = 0 := by
        rw [moebius_apply_prime_pow hp (by omega)]; simp
      simp [hm2]
  rw [htail, zero_add, pow_zero, Nat.div_one, h1]; simp [moebius_apply_prime hp]; ring

/-- At any prime `p`, `(μ * f) p = f p - 1` when `f 1 = 1`. -/
theorem moebius_mul_apply_prime {f : ArithmeticFunction ℂ} (hf1 : f 1 = 1) {p : ℕ} (hp : p.Prime) :
    ((moebius : ArithmeticFunction ℂ) * f) p = f p - 1 := by
  simpa [hf1] using moebius_mul_apply_prime_pow_succ (f := f) hp 0

private lemma sum_filter_primeFactors_subset_le
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 ≤ h n) (hh1 : h 1 = 1)
    (hh_mul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → h (m * n) = h m * h n)
    (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n.primeFactors ⊆ P), h n ≤
      ∏ p ∈ P, (1 + ∑ k ∈ Finset.Icc 1 N, h (p ^ k)) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    have hset : (Finset.Icc 1 N).filter (fun n ↦ n.primeFactors ⊆ ∅) ⊆ {1} := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hsub⟩
      refine Finset.mem_singleton.mpr ?_; by_contra hne
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
      have : p ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.ne_of_gt (Finset.mem_Icc.mp hnIcc).1⟩
      rw [Finset.subset_empty.mp hsub] at this; simp at this
    exact (Finset.sum_le_sum_of_subset_of_nonneg hset fun _ _ _ ↦ hh0 _).trans_eq (by simp [hh1])
  | @insert p P hpP ih =>
    have hp_prime : p.Prime := hP p (Finset.mem_insert_self p P)
    have ih' := ih fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)
    let T := (Finset.Icc 1 N).filter (fun m ↦ m.primeFactors ⊆ P)
    have hsub : (Finset.Icc 1 N).filter (fun n ↦ n.primeFactors ⊆ insert p P) ⊆
        (Finset.range (N + 1) ×ˢ T).image (fun km ↦ p ^ km.1 * km.2) := by
      intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnIcc, hpf_sub⟩
      rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnN⟩
      let k : ℕ := n.factorization p; let m : ℕ := n / p ^ k
      have hk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hn_eq : p ^ k * m = n := Nat.mul_div_cancel' hk_dvd
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h ↦
        Nat.ne_of_gt hn1 (by rw [← hn_eq, h, mul_zero])
      have hk_lt : k < N + 1 := Nat.lt_succ_of_le
        (((Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))).trans
          (Nat.pow_le_pow_left hp_prime.two_le k)).trans ((Nat.le_of_dvd hn1 hk_dvd).trans hnN))
      have hm_not_dvd : ¬ p ∣ m := fun hdvd ↦ by
        have : k + 1 ≤ n.factorization p := (hp_prime.pow_dvd_iff_le_factorization
          (Nat.ne_of_gt hn1)).mp (by rw [pow_succ, ← hn_eq]; exact mul_dvd_mul_left (p ^ k) hdvd)
        omega
      have hm_pf : m.primeFactors ⊆ P := fun q hq ↦ by
        have hq_mem := Nat.mem_primeFactors.mp hq
        have hqn : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hq_mem.1, hq_mem.2.1.trans (Nat.div_dvd_of_dvd hk_dvd), Nat.ne_of_gt hn1⟩
        exact Or.elim (Finset.mem_insert.mp (hpf_sub hqn))
          (fun h ↦ absurd (h ▸ hq_mem.2.1) hm_not_dvd) id
      exact Finset.mem_image.mpr ⟨(k, m), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, (Nat.div_le_self _ _).trans hnN⟩,
          hm_pf⟩⟩, hn_eq⟩
    have hprod_split : ∑ km ∈ Finset.range (N + 1) ×ˢ T, h (p ^ km.1 * km.2) =
        (∑ k ∈ Finset.range (N + 1), h (p ^ k)) * ∑ m ∈ T, h m := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
      rcases Finset.mem_filter.mp hm with ⟨hmIcc, hm_pf⟩
      have hm_pos : m ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hmIcc).1
      exact hh_mul (pow_ne_zero k hp_prime.ne_zero) hm_pos
        (Nat.Coprime.pow_left k (hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
          hpP (hm_pf (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, hm_pos⟩))))
    have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by ext k; simp
    have hrange_eq : ∑ k ∈ Finset.range (N + 1), h (p ^ k) =
      1 + ∑ k ∈ Finset.Icc 1 N, h (p ^ k) := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1),
        pow_zero, hh1, hIco]
    rw [Finset.prod_insert hpP]
    calc _ ≤ ∑ km ∈ Finset.range (N + 1) ×ˢ T, h (p ^ km.1 * km.2) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hh0 _).trans
            (Finset.sum_image_le_of_nonneg fun _ _ ↦ hh0 _)
      _ = (1 + ∑ k ∈ Finset.Icc 1 N, h (p ^ k)) * ∑ m ∈ T, h m := by rw [hprod_split, hrange_eq]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih'
          (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ hh0 _))

private lemma geom_tail_two_le_four_div_sq {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 N, (2 : ℝ) / (p : ℝ) ^ k ≤ 4 / (p : ℝ) ^ 2 := by
  by_cases hN2 : N < 2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hIcc : Finset.Icc 2 N = Finset.Ico 2 (N + 1) := by ext k; simp
    have hIcc1 : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by ext k; simp; omega
    have hshift : ∑ k ∈ Finset.Icc 2 N, (2 : ℝ) / (p : ℝ) ^ k =
        (2 / (p : ℝ)) * ∑ j ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (p : ℝ) ^ j := by
      rw [hIcc, Finset.sum_Ico_eq_sum_range, hIcc1, Finset.sum_Ico_eq_sum_range,
        Finset.mul_sum, show N + 1 - 2 = N - 1 by omega]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add, pow_add, pow_two, pow_one]; ring
    rw [hshift]
    exact (mul_le_mul_of_nonneg_left (geom_inv_pow_Icc_le hp (N - 1))
      (by positivity)).trans_eq (by ring)

private lemma moebius_mul_factor_exp_le
    {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) (hf_bd : ∀ n, ‖f n‖ ≤ 1)
    {p M : ℕ} (hpr : p.Prime) (hp_le : p ≤ M) :
    1 + ∑ k ∈ Finset.Icc 1 M, ‖((moebius : ArithmeticFunction ℂ) * f) (p ^ k)‖ / ((p ^ k : ℕ) : ℝ) ≤
      Real.exp (‖1 - f p‖ / (p : ℝ) + 4 / (p : ℝ) ^ 2) := by
  have hM_pos : 1 ≤ M := hpr.one_le.trans hp_le
  have hIcc_split : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by ext k; simp; omega
  have hk1 : ‖((moebius : ArithmeticFunction ℂ) * f) (p ^ 1)‖ / ((p ^ 1 : ℕ) : ℝ) =
      ‖1 - f p‖ / (p : ℝ) := by
    rw [pow_one, moebius_mul_apply_prime hf.map_one hpr, norm_sub_rev]
  have htail : ∑ k ∈ Finset.Icc 2 M,
      ‖((moebius : ArithmeticFunction ℂ) * f) (p ^ k)‖ / ((p ^ k : ℕ) : ℝ) ≤ 4 / (p : ℝ) ^ 2 := by
    calc _ ≤ ∑ k ∈ Finset.Icc 2 M, (2 : ℝ) / (p : ℝ) ^ k := Finset.sum_le_sum fun k hk ↦ by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le'
            (by have := (Finset.mem_Icc.mp hk).1; omega : 1 ≤ k)
          rw [moebius_mul_apply_prime_pow_succ hpr m]
          have h2 : ‖f (p ^ (m + 1)) - f (p ^ m)‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by linarith [hf_bd (p ^ (m + 1)), hf_bd (p ^ m)])
          push_cast; exact div_le_div_of_nonneg_right h2 (by positivity)
      _ ≤ 4 / (p : ℝ) ^ 2 := geom_tail_two_le_four_div_sq hpr M
  rw [hIcc_split, Finset.sum_insert (by simp), hk1]
  exact (by linarith : 1 + (‖1 - f p‖ / (p : ℝ) + ∑ k ∈ Finset.Icc 2 M,
    ‖((moebius : ArithmeticFunction ℂ) * f) (p ^ k)‖ / ((p ^ k : ℕ) : ℝ)) ≤
    (‖1 - f p‖ / (p : ℝ) + 4 / (p : ℝ) ^ 2) + 1).trans (Real.add_one_le_exp _)

/-- **Delange–Wintner Summability of `‖(μ * f) n‖ / n`**: if `f : ArithmeticFunction ℂ` is
multiplicative, `1`-bounded, and `∑_p ‖1 - f p‖ / p < ∞`, then `∑_n ‖(μ * f) n‖ / n < ∞`. -/
theorem summable_moebius_mul_div_of_multiplicative
    {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) (hf_bd : ∀ n, ‖f n‖ ≤ 1)
    (hprime : Summable (fun p : ℕ ↦ if p.Prime then ‖1 - f p‖ / (p : ℝ) else 0)) :
    Summable (fun n : ℕ ↦ ‖((moebius : ArithmeticFunction ℂ) * f) n‖ / (n : ℝ)) := by
  let g : ArithmeticFunction ℂ := (moebius : ArithmeticFunction ℂ) * f
  let h : ℕ → ℝ := fun n ↦ ‖g n‖ / (n : ℝ)
  have hg_mult : g.IsMultiplicative := isMultiplicative_moebius_mul hf
  have hh0 : ∀ n, 0 ≤ h n := fun _ ↦ by positivity
  have hh_mul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → h (m * n) = h m * h n := fun _ _ hc ↦ by
    dsimp [h]; rw [hg_mult.map_mul_of_coprime hc, norm_mul, Nat.cast_mul, div_mul_div_comm]
  have hsq_summ : Summable (fun p : ℕ ↦ if p.Prime then 4 / (p : ℝ) ^ 2 else 0) :=
    (EulerProduct.summable_prime_one_div_sq.mul_left 4).congr fun p ↦ by split_ifs <;> ring
  let C : ℝ := (∑' p : ℕ, if p.Prime then ‖1 - f p‖ / (p : ℝ) else 0) +
    ∑' p : ℕ, if p.Prime then 4 / (p : ℝ) ^ 2 else 0
  refine summable_of_sum_range_le hh0 (c := Real.exp C) fun N ↦ ?_
  by_cases hN0 : N = 0; · subst hN0; simp only [Finset.range_zero, Finset.sum_empty]; positivity
  let M : ℕ := N - 1
  have hrange_eq : ∑ n ∈ Finset.range N, h n = ∑ n ∈ Finset.Icc 1 M, h n := by
    have hr : Finset.range N = insert 0 (Finset.Icc 1 M) := by ext n; simp; omega
    rw [hr, Finset.sum_insert (by simp), show h 0 = 0 by simp [h], zero_add]
  have hIcc_eq : Finset.Icc 1 M =
      (Finset.Icc 1 M).filter (fun n ↦ n.primeFactors ⊆ Nat.primesLE M) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, fun p hp ↦
      let hpm := Nat.mem_primeFactors.mp hp
      Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd h1 hpm.2.1).trans h2, hpm.1⟩⟩, And.left⟩
  have hprod_bound : ∑ n ∈ Finset.Icc 1 M, h n ≤
      ∏ p ∈ Nat.primesLE M, (1 + ∑ k ∈ Finset.Icc 1 M, h (p ^ k)) := by
    conv_lhs => rw [hIcc_eq]
    exact sum_filter_primeFactors_subset_le hh0 (by simp [h, hg_mult.map_one]) hh_mul M
      (Nat.primesLE M) fun _ hp ↦ (Nat.mem_primesLE.mp hp).2
  have hexp_bound : ∏ p ∈ Nat.primesLE M, (1 + ∑ k ∈ Finset.Icc 1 M, h (p ^ k)) ≤ Real.exp C := by
    calc _ ≤ ∏ p ∈ Nat.primesLE M, Real.exp (‖1 - f p‖ / (p : ℝ) + 4 / (p : ℝ) ^ 2) :=
          Finset.prod_le_prod₀
            (fun _ _ ↦ add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ hh0 _)) fun p hp ↦
            moebius_mul_factor_exp_le hf hf_bd (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hp).1
      _ = Real.exp (∑ p ∈ Nat.primesLE M, (‖1 - f p‖ / (p : ℝ) + 4 / (p : ℝ) ^ 2)) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp C := by
          refine Real.exp_le_exp.mpr ?_; rw [Finset.sum_add_distrib]; refine add_le_add ?_ ?_
          · rw [Finset.sum_congr rfl fun p hp ↦ (ite_eq_left_iff.mpr fun hnp ↦
              absurd (Nat.mem_primesLE.mp hp).2 hnp).symm]
            exact hprime.sum_le_tsum (Nat.primesLE M) fun _ _ ↦ by positivity
          · rw [Finset.sum_congr rfl fun p hp ↦ (ite_eq_left_iff.mpr fun hnp ↦
              absurd (Nat.mem_primesLE.mp hp).2 hnp).symm]
            exact hsq_summ.sum_le_tsum (Nat.primesLE M) fun _ _ ↦ by positivity
  exact hrange_eq.symm ▸ (hprod_bound.trans hexp_bound)

end ArithmeticFunction

namespace NumberTheory.KneserKubiliusChamper

/-- **Delange–Wintner Mean-Value Theorem for Bounded Multiplicative Functions**: for `1`-bounded
multiplicative `f` with `∑_p ‖1 - f p‖ / p < ∞`, `(μ * f) n / n` is summable and the Cesàro
mean converges to `∑' d, (μ * f) d / d`. -/
theorem delangeHalasz_meanValue_boundedMultiplicative
    {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) (hf_bd : ∀ n, ‖f n‖ ≤ 1)
    (hprime : Summable (fun p : ℕ ↦ if p.Prime then ‖1 - f p‖ / (p : ℝ) else 0)) :
    Summable (fun n : ℕ ↦
        ‖((ArithmeticFunction.moebius : ArithmeticFunction ℂ) * f) n‖ / (n : ℝ)) ∧
      Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n) atTop (𝓝 (∑' d : ℕ,
        ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) * f) d / (d : ℂ))) :=
  have hs := ArithmeticFunction.summable_moebius_mul_div_of_multiplicative hf hf_bd hprime
  ⟨hs, ArithmeticFunction.wintner_moebiusInversion_meanValue f hs⟩

end NumberTheory.KneserKubiliusChamper

namespace Pretentious

/-- **Pretentious Bridge for Delange–Wintner Hypotheses**: `‖f p‖ ≤ 1` on primes and
`∑_p ‖1 - f p‖ / p < ∞` imply `Pretentious.IsPretentious f 1`. -/
theorem isPretentious_one_of_summable_one_sub_prime_div
    {f : ℕ → ℂ} (hf_bd : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1)
    (hprime : Summable (fun p : ℕ ↦ if p.Prime then ‖1 - f p‖ / (p : ℝ) else 0)) :
    IsPretentious f (fun _ : ℕ ↦ (1 : ℂ)) := by
  rw [isPretentious_iff_summable_ite]
  refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) hprime
  · split_ifs with hp
    · exact div_nonneg (sub_nonneg.mpr (by
        simpa using (Complex.re_le_norm (f p)).trans (hf_bd p hp))) (Nat.cast_nonneg p)
    · exact le_rfl
  · split_ifs with hp
    · rw [show (1 - (f p * starRingEnd ℂ 1).re) = (1 - f p).re by simp]
      exact div_le_div_of_nonneg_right (Complex.re_le_norm (1 - f p)) (Nat.cast_nonneg p)
    · exact le_rfl

end Pretentious

end WintnerAndDelangeHalasz

/-! ### Section 4: Erdős–Kac Truncated Prime-Indicator Central Moments and Witnesses -/

section ErdosKacMomentsAndWitnesses

namespace ArithmeticFunction

private noncomputable def truncatedOmegaAux (z : ℝ) (n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ z)).card

private noncomputable def centeredIndAux (p n : ℕ) : ℝ :=
  (if p ∣ n then 1 else 0) - (p : ℝ)⁻¹

private lemma centeredIndAux_add_self (p n : ℕ) :
    centeredIndAux p (n + p) = centeredIndAux p n := by
  simp only [centeredIndAux, Nat.dvd_add_self_right]

private lemma abs_centeredIndAux_le_one {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    |centeredIndAux p n| ≤ 1 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hinv_le : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
  rw [centeredIndAux, abs_le]
  split_ifs <;> constructor <;> linarith [inv_nonneg.mpr hp_pos.le]

private noncomputable def localMomentAux (q k : ℕ) : ℝ :=
  (q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹) ^ k + (1 - (q : ℝ)⁻¹) * (-(q : ℝ)⁻¹) ^ k

private lemma localMomentAux_one (q : ℕ) : localMomentAux q 1 = 0 := by
  simp [localMomentAux]; ring

private lemma localMomentAux_two (q : ℕ) :
    localMomentAux q 2 = (q : ℝ)⁻¹ - (q : ℝ)⁻¹ ^ 2 := by
  simp only [localMomentAux]; ring

/-- Uniform bound `|(1/q)(1 - 1/q)^k + (1 - 1/q)(-1/q)^k| ≤ 1` for all `q ≥ 1`. -/
theorem abs_centeredPrimeMoment_le_one {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    |(q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹) ^ k + (1 - (q : ℝ)⁻¹) * (-(q : ℝ)⁻¹) ^ k| ≤ 1 := by
  have hinv_nn : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
  have hinv_le : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hq)
  have h1 : |1 - (q : ℝ)⁻¹| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h2 : |-(q : ℝ)⁻¹| ≤ 1 := by rw [abs_neg, abs_of_nonneg hinv_nn]; exact hinv_le
  calc _ ≤ (q : ℝ)⁻¹ * |1 - (q : ℝ)⁻¹| ^ k + (1 - (q : ℝ)⁻¹) * |-(q : ℝ)⁻¹| ^ k := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hinv_nn,
          abs_of_nonneg (sub_nonneg.mpr hinv_le)]
    _ ≤ (q : ℝ)⁻¹ * 1 + (1 - (q : ℝ)⁻¹) * 1 := by
        gcongr; exacts [pow_le_one₀ (abs_nonneg _) h1, pow_le_one₀ (abs_nonneg _) h2]
    _ = 1 := by ring

private lemma truncatedOmegaAux_sub_sum_inv_eq {z : ℝ} (hz : 0 ≤ z) {n : ℕ} (hn : 1 ≤ n) :
    (truncatedOmegaAux z n : ℝ) - ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹ =
      ∑ p ∈ Nat.primesLE ⌊z⌋₊, centeredIndAux p n := by
  have hfilter : (n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ z)) =
      (Nat.primesLE ⌊z⌋₊).filter (fun p ↦ p ∣ n) := by
    ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨hp, hdvd, _⟩, hpz⟩ ↦ ⟨⟨Nat.le_floor hpz, hp⟩, hdvd⟩,
      fun ⟨⟨hp_le, hp⟩, hdvd⟩ ↦
        ⟨⟨hp, hdvd, Nat.ne_of_gt hn⟩, (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hz)⟩⟩
  rw [truncatedOmegaAux, hfilter, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp only [Nat.cast_one, centeredIndAux, Finset.sum_sub_distrib]

private lemma periodic_add_mul {f : ℕ → ℝ} {p : ℕ} (hf : ∀ n, f (n + p) = f n) (n k : ℕ) :
    f (n + p * k) = f n := by
  induction k with | zero => simp | succ k ih => rw [mul_add, mul_one, ← add_assoc, hf, ih]

private lemma periodic_mod_eq {f : ℕ → ℝ} {p : ℕ}
    (hf : ∀ n, f (n + p) = f n) (n : ℕ) : f n = f (n % p) := by
  conv_lhs => rw [← Nat.mod_add_div n p]; exact periodic_add_mul hf (n % p) (n / p)

private lemma sum_range_prod_periodic_aux (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (g : ℕ → ℕ → ℝ) (hg : ∀ q ∈ S, ∀ n, g q (n + q) = g q n) :
    ∑ n ∈ Finset.range (∏ q ∈ S, q), ∏ q ∈ S, g q n = ∏ q ∈ S, ∑ r ∈ Finset.range q, g q r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hqS ih =>
    have hq_prime : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hgS : ∀ p ∈ S, ∀ n, g p (n + p) = g p n := fun p hp ↦ hg p (Finset.mem_insert_of_mem hp)
    let Q : ℕ := ∏ p ∈ S, p
    have hQ_pos : 0 < Q := Finset.prod_pos fun p hp ↦ (hS' p hp).pos
    have hcop : q.Coprime Q := Nat.Coprime.prod_right fun p hp ↦
      (Nat.coprime_primes hq_prime (hS' p hp)).mpr fun heq ↦ hqS (heq ▸ hp)
    have hprod_per : ∀ n, (∏ p ∈ S, g p n) = ∏ p ∈ S, g p (n % Q) := fun n ↦
      Finset.prod_congr rfl fun p hp ↦ by
        obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun x ↦ x) hp
        have hdiv : n % Q + p * (k * (n / Q)) = n := by
          calc n % Q + p * (k * (n / Q)) = n % Q + Q * (n / Q) := by
                dsimp [Q]; rw [← mul_assoc, ← hk]
            _ = n := Nat.mod_add_div n Q
        conv_lhs => rw [← hdiv]
        exact periodic_add_mul (hgS p hp) (n % Q) (k * (n / Q))
    rw [Finset.prod_insert hqS, Finset.prod_insert hqS, ← ih hS' hgS]
    simp_rw [Finset.prod_insert hqS]; conv_rhs => rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun n _ ↦ (n % q, n % Q))
      (fun n _ ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hq_prime.pos),
        Finset.mem_range.mpr (Nat.mod_lt n hQ_pos)⟩)
      (fun n₁ hn₁ n₂ hn₂ heq ↦ ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩).eq_of_lt_of_lt
        (Finset.mem_range.mp hn₁) (Finset.mem_range.mp hn₂))
      (fun rm hrm ↦ by
        rcases Finset.mem_product.mp hrm with ⟨hr, hm⟩
        obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop rm.1 rm.2
        refine ⟨k % (q * Q), Finset.mem_range.mpr (Nat.mod_lt k (mul_pos hq_prime.pos hQ_pos)),
          Prod.ext ?_ ?_⟩
        · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right q Q)]
          exact (show k % q = rm.1 % q from hk1).trans (Nat.mod_eq_of_lt (Finset.mem_range.mp hr))
        · rw [Nat.mod_mod_of_dvd _ (dvd_mul_left Q q)]
          exact (show k % Q = rm.2 % Q from hk2).trans (Nat.mod_eq_of_lt (Finset.mem_range.mp hm)))
      (fun n _ ↦ by rw [periodic_mod_eq (hg q (Finset.mem_insert_self q S)) n, hprod_per n])

private lemma sum_range_centeredIndAux_pow {q : ℕ} (hq : q.Prime) (k : ℕ) :
    ∑ r ∈ Finset.range q, centeredIndAux q r ^ k = (q : ℝ) * localMomentAux q k := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hr : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    have := hq.pos; ext r; simp; omega
  have heq : ∀ r ∈ Finset.Ico 1 q, centeredIndAux q r ^ k = (-(q : ℝ)⁻¹) ^ k := fun r hr' ↦ by
    simp [centeredIndAux,
      Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.mp hr').1 (Finset.mem_Ico.mp hr').2]
  rw [hr, Finset.sum_insert (by simp),
    show ∑ r ∈ Finset.Ico 1 q, centeredIndAux q r ^ k =
        ((q - 1 : ℕ) : ℝ) * (-(q : ℝ)⁻¹) ^ k by
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul],
    show centeredIndAux q 0 = 1 - (q : ℝ)⁻¹ by simp [centeredIndAux],
    localMomentAux, Nat.cast_sub hq.one_le, Nat.cast_one]
  field_simp [hq_ne]

/-- **Erdős–Kac Chinese Remainder Product Sum**: for finite primes `S` and `α : ℕ → ℕ`,
`∑ n < ∏ q ∈ S, q, ∏ q ∈ S, ((if q ∣ n then 1 else 0) - q⁻¹) ^ α q` equals
`(∏ q ∈ S, q) * ∏ q ∈ S, ((q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹) ^ α q +
  (1 - (q : ℝ)⁻¹) * (-(q : ℝ)⁻¹) ^ α q)`. -/
theorem erdosKac_crt_period_product_sum
    (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (α : ℕ → ℕ) :
    ∑ n ∈ Finset.range (∏ q ∈ S, q),
        ∏ q ∈ S, ((if q ∣ n then (1 : ℝ) else 0) - (q : ℝ)⁻¹) ^ α q =
      ((∏ q ∈ S, q : ℕ) : ℝ) * ∏ q ∈ S, ((q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹) ^ α q +
        (1 - (q : ℝ)⁻¹) * (-(q : ℝ)⁻¹) ^ α q) := by
  change ∑ n ∈ Finset.range (∏ q ∈ S, q), ∏ q ∈ S, centeredIndAux q n ^ α q =
    ((∏ q ∈ S, q : ℕ) : ℝ) * ∏ q ∈ S, localMomentAux q (α q)
  rw [sum_range_prod_periodic_aux S hS (fun q n ↦ centeredIndAux q n ^ α q)
      (fun q _ n ↦ by rw [centeredIndAux_add_self]),
    Finset.prod_congr rfl fun q hq ↦ sum_range_centeredIndAux_pow (hS q hq) (α q),
    Finset.prod_mul_distrib]
  push_cast; rfl

private lemma abs_sum_Icc_sub_mul_avg_le {Q : ℕ} (hQ : 0 < Q) {f : ℕ → ℝ}
    (hf_per : ∀ n, f (n + Q) = f n) (hf_bd : ∀ n, |f n| ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n - (Q : ℝ)⁻¹ * ∑ r ∈ Finset.range Q, f r| ≤
      2 * (Q : ℝ) / (N : ℝ) := by
  let m : ℕ := N / Q; let r : ℕ := N % Q
  have hN_eq : m * Q + r = N := by rw [mul_comm]; exact Nat.div_add_mod N Q
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  let μ : ℝ := (Q : ℝ)⁻¹ * ∑ r₀ ∈ Finset.range Q, f r₀
  have hμ_abs : |μ| ≤ 1 := by
    dsimp [μ]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hQ_pos.le)]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _ ↦ hf_bd x)) (inv_nonneg.mpr hQ_pos.le)).trans_eq
      (by simp [inv_mul_cancel₀ hQ_pos.ne'])
  have hIcc_Ico (M : ℕ) : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by ext n; simp
  have hblock_sum : ∑ n ∈ Finset.Icc 1 (m * Q), f n = (m : ℝ) * ∑ r₀ ∈ Finset.range Q, f r₀ := by
    induction m with
    | zero => simp
    | succ k ih =>
      have hk_le' : k * Q + 1 ≤ (k + 1) * Q := by rw [add_mul, one_mul]; omega
      have hk_lt' : k * Q < (k + 1) * Q := by rw [add_mul, one_mul]; omega
      have hlast : ∑ n ∈ Finset.Ico (k * Q + 1) ((k + 1) * Q + 1), f n =
          ∑ r₀ ∈ Finset.range Q, f r₀ := by
        have hswap : ∑ n ∈ Finset.Ico (k * Q + 1) ((k + 1) * Q + 1), f n =
            ∑ n ∈ Finset.Ico (k * Q) ((k + 1) * Q), f n := by
          conv_lhs => rw [Finset.sum_Ico_succ_top hk_le' f]
          conv_rhs => rw [Finset.sum_eq_sum_Ico_succ_bot hk_lt' f]
          rw [show (k + 1) * Q = k * Q + Q by ring, hf_per (k * Q), add_comm]
        rw [hswap, Finset.sum_Ico_eq_sum_range, add_mul, one_mul, Nat.add_sub_cancel_left]
        exact Finset.sum_congr rfl fun r₀ _ ↦ by
          rw [add_comm, mul_comm]; exact periodic_add_mul hf_per r₀ k
      rw [hIcc_Ico, ← Finset.sum_Ico_consecutive f (by omega : 1 ≤ k * Q + 1)
          (by rw [add_mul, one_mul]; omega : k * Q + 1 ≤ (k + 1) * Q + 1),
        ← hIcc_Ico, ih, hlast, Nat.cast_add, Nat.cast_one]; ring
  have hQ_mul : ∑ r₀ ∈ Finset.range Q, f r₀ = (Q : ℝ) * μ := by
    dsimp [μ]; rw [← mul_assoc, mul_inv_cancel₀ hQ_pos.ne', one_mul]
  have htail : |∑ n ∈ Finset.Ico (m * Q + 1) (N + 1), f n| ≤ (r : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ ↦ hf_bd n).trans_eq (by
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      exact_mod_cast (by omega : N + 1 - (m * Q + 1) = r)))
  have hscale : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n - μ =
      (N : ℝ)⁻¹ * ((∑ n ∈ Finset.Ico (m * Q + 1) (N + 1), f n) - (r : ℝ) * μ) := by
    rw [hIcc_Ico, ← Finset.sum_Ico_consecutive f (by omega : 1 ≤ m * Q + 1)
        (Nat.add_le_add_right (Nat.div_mul_le_self N Q) 1), ← hIcc_Ico, hblock_sum, hQ_mul]
    have hN_cast : (m : ℝ) * (Q : ℝ) + (r : ℝ) = (N : ℝ) := by exact_mod_cast hN_eq
    field_simp [hN_pos.ne']; rw [← hN_cast]; ring
  rw [hscale, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
  have hrmu : |(r : ℝ) * μ| ≤ (r : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg r) hμ_abs
  have hrQ : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Nat.mod_lt N hQ).le
  have hnum_le : |(∑ n ∈ Finset.Ico (m * Q + 1) (N + 1), f n) - (r : ℝ) * μ| ≤ 2 * (Q : ℝ) :=
    (abs_sub _ _).trans ((add_le_add htail hrmu).trans (by linarith))
  exact (mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hN_pos.le)).trans_eq (by ring)

private lemma erdosKac_productMoment_error_aux
    (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (α : ℕ → ℕ) {N : ℕ} (hN : 1 ≤ N) :
    |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ q ∈ S, centeredIndAux q n ^ α q -
      ∏ q ∈ S, localMomentAux q (α q)| ≤ 2 * ((∏ q ∈ S, q : ℕ) : ℝ) / (N : ℝ) := by
  let Q : ℕ := ∏ q ∈ S, q
  have hQ_pos : 0 < Q := Finset.prod_pos fun q hq ↦ (hS q hq).pos
  let f : ℕ → ℝ := fun n ↦ ∏ q ∈ S, centeredIndAux q n ^ α q
  have hf_per : ∀ n, f (n + Q) = f n := fun n ↦ Finset.prod_congr rfl fun q hq ↦ by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun x ↦ x) hq
    rw [show n + Q =
      n + q * k by dsimp [Q]; rw [hk], periodic_add_mul (centeredIndAux_add_self q) n k]
  have hf_bd : ∀ n, |f n| ≤ 1 := fun n ↦ by
    dsimp [f]; rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun q hq ↦ by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_centeredIndAux_le_one (hS q hq).one_le n)
  have havg : (Q : ℝ)⁻¹ * ∑ r ∈ Finset.range Q, f r = ∏ q ∈ S, localMomentAux q (α q) := by
    have hcrt : ∑ r ∈ Finset.range Q, f r = ((Q : ℕ) : ℝ) * ∏ q ∈ S, localMomentAux q (α q) :=
      erdosKac_crt_period_product_sum S hS α
    rw [hcrt]; dsimp [Q]; rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hQ_pos.ne'),
      one_mul]
  simpa only [f, havg] using abs_sum_Icc_sub_mul_avg_le hQ_pos hf_per hf_bd hN

/-- **Truncated Erdős–Kac First Central Moment Bound**: for `0 ≤ z` and `1 ≤ N`,
`|(N : ℝ)⁻¹ * ∑_{n ≤ N} (ω_z(n) - ∑_{p ≤ z} 1/p)| ≤ 2 * (∑_{p ≤ z} p) / N`. -/
theorem erdosKac_truncatedOmega_firstMoment_bound {z : ℝ} (hz : 0 ≤ z) {N : ℕ} (hN : 1 ≤ N) :
    |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        (((n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ z)).card : ℝ) -
          ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹)| ≤
      2 * (∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)) / (N : ℝ) := by
  change |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ((truncatedOmegaAux z n : ℝ) - ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹)| ≤
    2 * (∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)) / (N : ℝ)
  have heq : ∑ n ∈ Finset.Icc 1 N,
      ((truncatedOmegaAux z n : ℝ) - ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹) =
      ∑ p ∈ Nat.primesLE ⌊z⌋₊, ∑ n ∈ Finset.Icc 1 N, centeredIndAux p n := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n hn ↦
      truncatedOmegaAux_sub_sum_inv_eq hz (Finset.mem_Icc.mp hn).1
  rw [heq, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  simpa only [Finset.prod_singleton, pow_one, localMomentAux_one, sub_zero] using
    erdosKac_productMoment_error_aux {p}
      (fun q hq ↦ by simpa [Finset.mem_singleton.mp hq] using (Nat.mem_primesLE.mp hp).2)
      (fun _ ↦ 1) hN

/-- **Truncated Erdős–Kac Second Central Moment Bound**: empirical second central moment of
`ω_z(n)` approximates `∑_{p ≤ z} (p⁻¹ - p⁻¹ ^ 2)` within `2 * (∑_{p ≤ z} p) ^ 2 / N`. -/
theorem erdosKac_truncatedOmega_secondMoment_bound {z : ℝ} (hz : 0 ≤ z) {N : ℕ} (hN : 1 ≤ N) :
    |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        (((n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ z)).card : ℝ) -
          ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹) ^ 2 -
      ∑ p ∈ Nat.primesLE ⌊z⌋₊, ((p : ℝ)⁻¹ - (p : ℝ)⁻¹ ^ 2)| ≤
      2 * (∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)) ^ 2 / (N : ℝ) := by
  let P := Nat.primesLE ⌊z⌋₊
  change |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ((truncatedOmegaAux z n : ℝ) - ∑ p ∈ P, (p : ℝ)⁻¹) ^ 2 -
    ∑ p ∈ P, ((p : ℝ)⁻¹ - (p : ℝ)⁻¹ ^ 2)| ≤ 2 * (∑ p ∈ P, (p : ℝ)) ^ 2 / (N : ℝ)
  have hloc : ∑ p ∈ P, ((p : ℝ)⁻¹ - (p : ℝ)⁻¹ ^ 2) = ∑ p ∈ P, localMomentAux p 2 :=
    Finset.sum_congr rfl fun p _ ↦ (localMomentAux_two p).symm
  rw [hloc]
  have heq : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        ((truncatedOmegaAux z n : ℝ) - ∑ p ∈ P, (p : ℝ)⁻¹) ^ 2 - ∑ p ∈ P, localMomentAux p 2 =
      ∑ p ∈ P, ∑ q ∈ P, ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          centeredIndAux p n * centeredIndAux q n - if p = q then localMomentAux p 2 else 0) := by
    have hsq : ∑ n ∈ Finset.Icc 1 N, ((truncatedOmegaAux z n : ℝ) - ∑ p ∈ P, (p : ℝ)⁻¹) ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Finset.Icc 1 N, centeredIndAux p n * centeredIndAux q n := by
      rw [Finset.sum_congr rfl fun n hn ↦ by
        rw [truncatedOmegaAux_sub_sum_inv_eq hz (Finset.mem_Icc.mp hn).1, sq, Finset.sum_mul_sum],
        Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hsq, show ∑ p ∈ P, localMomentAux p 2 = ∑ p ∈ P, ∑ q ∈ P,
        if p = q then localMomentAux p 2 else 0 from Finset.sum_congr rfl fun p hp ↦ by simp [hp],
      Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [heq]
  have hpair_bd : ∀ p ∈ P, ∀ q ∈ P,
      |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, centeredIndAux p n * centeredIndAux q n -
        if p = q then localMomentAux p 2 else 0| ≤ 2 * ((p : ℝ) * (q : ℝ)) / (N : ℝ) := by
    intro p hp q hq
    have hp' : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hq' : q.Prime := (Nat.mem_primesLE.mp hq).2
    by_cases hpq : p = q
    · subst hpq; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hpm := erdosKac_productMoment_error_aux {p}
        (fun r hr ↦ by simpa [Finset.mem_singleton.mp hr] using hp') (fun _ ↦ 2) hN
      simp only [Finset.prod_singleton, sq] at hpm
      refine hpm.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N))
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_le
      nlinarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
      have hpm := erdosKac_productMoment_error_aux {p, q} (fun r hr ↦ Or.elim
        (Finset.mem_insert.mp hr) (fun h ↦ h ▸ hp') fun h ↦ (Finset.mem_singleton.mp h) ▸ hq')
        (fun _ ↦ 1) hN
      simpa only [Finset.prod_pair hpq, pow_one, localMomentAux_one, mul_zero,
        Nat.cast_mul] using hpm
  calc _ ≤ ∑ p ∈ P, |∑ q ∈ P, ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          centeredIndAux p n * centeredIndAux q n -
          if p = q then localMomentAux p 2 else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, 2 * ((p : ℝ) * (q : ℝ)) / (N : ℝ) := Finset.sum_le_sum fun p hp ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq ↦ hpair_bd p hp q hq)
    _ = 2 * (∑ p ∈ P, (p : ℝ)) ^ 2 / (N : ℝ) := by
        simp only [← Finset.sum_div, ← Finset.mul_sum]; rw [← Finset.sum_mul, sq]

private def tupleMultAux {k : ℕ} (p : Fin k → ℕ) (q : ℕ) : ℕ :=
  (Finset.univ.filter fun i ↦ p i = q).card

private lemma prod_comp_tuple {k : ℕ} (p : Fin k → ℕ) (f : ℕ → ℝ) :
    ∏ i : Fin k, f (p i) = ∏ q ∈ Finset.univ.image p, f q ^ tupleMultAux p q := by
  rw [← Finset.prod_fiberwise_of_maps_to (f := fun i : Fin k ↦ f (p i)) (g := p)
    (s := Finset.univ) (t := Finset.univ.image p)
    (fun i _ ↦ Finset.mem_image_of_mem p (Finset.mem_univ i))]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Finset.prod_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2], Finset.prod_const]; rfl

private lemma prod_image_le_prod_tuple {k : ℕ} (p : Fin k → ℕ) :
    ((∏ q ∈ Finset.univ.image p, q : ℕ) : ℝ) ≤ ∏ i : Fin k, (p i : ℝ) := by
  have h1 : ∏ q ∈ Finset.univ.image p, q ≤ ∏ i : Fin k, p i := by
    rw [← Finset.prod_fiberwise_of_maps_to (f := fun i : Fin k ↦ p i) (g := p)
      (s := Finset.univ) (t := Finset.univ.image p)
      (fun i _ ↦ Finset.mem_image_of_mem p (Finset.mem_univ i))]
    refine Finset.prod_le_prod fun q hq ↦ ?_; obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.prod_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2], Finset.prod_const]
    exact Nat.le_self_pow (Finset.card_ne_zero_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩ :
        i₀ ∈ Finset.univ.filter fun i ↦ p i = p i₀)) (p i₀)
  exact_mod_cast h1

/-- **General `k`-th Central Moment Decomposition for `ω_z(n)`**: for `0 ≤ z`, `1 ≤ N`, and
`k : ℕ`, the empirical central moment matches the local moment sum within
`2 * (∑ p ≤ z, p) ^ k / N`. -/
theorem erdosKac_truncatedOmega_kthMoment_decomposition
    {z : ℝ} (hz : 0 ≤ z) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        (((n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ z)).card : ℝ) -
          ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹) ^ k -
      ∑ p : Fin k → Nat.primesLE ⌊z⌋₊,
        ∏ q ∈ Finset.univ.image (fun i ↦ (p i : ℕ)),
          ((q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹) ^
              (Finset.univ.filter fun i : Fin k ↦ (p i : ℕ) = q).card +
            (1 - (q : ℝ)⁻¹) * (-(q : ℝ)⁻¹) ^
              (Finset.univ.filter fun i : Fin k ↦ (p i : ℕ) = q).card)| ≤
      2 * (∑ q ∈ Nat.primesLE ⌊z⌋₊, (q : ℝ)) ^ k / (N : ℝ) := by
  classical
  let P := Nat.primesLE ⌊z⌋₊
  change |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ((truncatedOmegaAux z n : ℝ) - ∑ p ∈ P, (p : ℝ)⁻¹) ^ k -
    ∑ p : Fin k → P, ∏ q ∈ Finset.univ.image (fun i ↦ (p i : ℕ)),
      localMomentAux q (tupleMultAux (fun i ↦ (p i : ℕ)) q)| ≤
    2 * (∑ q ∈ P, (q : ℝ)) ^ k / (N : ℝ)
  have heq : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        ((truncatedOmegaAux z n : ℝ) - ∑ p ∈ P, (p : ℝ)⁻¹) ^ k =
      ∑ p : Fin k → P, (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k,
        centeredIndAux (p i : ℕ) n := by
    calc _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ p : Fin k → P,
              ∏ i : Fin k, centeredIndAux (p i : ℕ) n := by
            congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [truncatedOmegaAux_sub_sum_inv_eq hz (Finset.mem_Icc.mp hn).1,
              ← Finset.sum_attach P (fun q ↦ centeredIndAux q n), ← Finset.univ_eq_attach]
            exact Fintype.sum_pow (fun q : P ↦ centeredIndAux (q : ℕ) n) k
      _ = _ := by rw [Finset.sum_comm, Finset.mul_sum]
  rw [heq, ← Finset.sum_sub_distrib]
  have hterm : ∀ p : Fin k → P,
      |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k, centeredIndAux (p i : ℕ) n -
        ∏ q ∈ Finset.univ.image (fun i ↦ (p i : ℕ)),
          localMomentAux q (tupleMultAux (fun i ↦ (p i : ℕ)) q)| ≤
        2 * (∏ i : Fin k, ((p i : ℕ) : ℝ)) / (N : ℝ) := fun p ↦ by
    let p' : Fin k → ℕ := fun i ↦ (p i : ℕ)
    have hS : ∀ q ∈ Finset.univ.image p', q.Prime := fun q hq ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact (Nat.mem_primesLE.mp (p i).2).2
    simp_rw [show ∀ n, ∏ i : Fin k, centeredIndAux (p i : ℕ) n =
      ∏ q ∈ Finset.univ.image p', centeredIndAux q n ^ tupleMultAux p' q from
      fun n ↦ prod_comp_tuple p' (fun q ↦ centeredIndAux q n)]
    exact (erdosKac_productMoment_error_aux _ hS (tupleMultAux p') hN).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (prod_image_le_prod_tuple p') (by norm_num)) (Nat.cast_nonneg N))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ ↦ hterm p).trans_eq ?_)
  rw [← Finset.sum_div, ← Finset.mul_sum]; congr 2
  rw [← Fintype.sum_pow (fun q : P ↦ ((q : ℕ) : ℝ)) k, Finset.univ_eq_attach,
    Finset.sum_attach P (fun q ↦ (q : ℝ))]

/-- Concrete evaluation witness: `Ω(12) = 3` (`12 = 2 ^ 2 * 3`). -/
theorem cardFactors_twelve_eq_three : cardFactors 12 = 3 := by
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
  have h4 : (2 ^ 2 : ℕ) ≠ 0 := by norm_num
  have h3 : (3 : ℕ) ≠ 0 := by norm_num
  rw [h12, cardFactors_mul h4 h3, cardFactors_apply_prime_pow Nat.prime_two,
    cardFactors_apply_prime Nat.prime_three]

/-- Concrete evaluation witness: `ω(12) = 2` (`12 = 2 ^ 2 * 3`). -/
theorem cardDistinctFactors_twelve_eq_two : cardDistinctFactors 12 = 2 := by
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
  have hcop : Nat.Coprime (2 ^ 2) 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by norm_num)).symm
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  rw [h12, cardDistinctFactors_mul hcop, cardDistinctFactors_apply_prime_pow Nat.prime_two h2,
    cardDistinctFactors_apply_prime Nat.prime_three]

/-- **Wintner Convolution Witness for `ζ`**: with `g = 1`, `ζ = ζ * 1`, yielding mean value `1`. -/
theorem wintner_zeta_meanValue_witness :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (zeta : ArithmeticFunction ℂ) n)
      atTop (𝓝 1) := by
  have hsum : Summable (fun n : ℕ ↦ ‖(1 : ArithmeticFunction ℂ) n‖ / (n : ℝ)) :=
    summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn; simp [hn]
  have htsum : (∑' d : ℕ, (1 : ArithmeticFunction ℂ) d / (d : ℂ)) = 1 := by
    rw [tsum_eq_single 1 fun d hd ↦ by simp [hd]]; simp
  simpa only [htsum] using wintner_convolution_meanValue (mul_one _).symm hsum

/-- Two-point Dirichlet convolution kernel `g(1) = 1`, `g(2) = c`, `g(n) = 0` for `n ∉ {1, 2}`. -/
@[expose] def twoPointKernel (c : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if n = 1 then 1 else if n = 2 then c else 0, by simp⟩

/-- Definitional unfolding of `twoPointKernel`. -/
theorem twoPointKernel_def (c : ℂ) :
    twoPointKernel c = ⟨fun n ↦ if n = 1 then 1 else if n = 2 then c else 0, by simp⟩ := rfl

/-- Evaluation of `twoPointKernel` at `n : ℕ`. -/
@[simp] theorem twoPointKernel_apply (c : ℂ) (n : ℕ) :
    twoPointKernel c n = if n = 1 then 1 else if n = 2 then c else 0 := rfl

/-- Value of `twoPointKernel` at `1`. -/
theorem twoPointKernel_one (c : ℂ) : twoPointKernel c 1 = 1 := by simp

/-- Value of `twoPointKernel` at `2`. -/
theorem twoPointKernel_two (c : ℂ) : twoPointKernel c 2 = c := by simp

/-- **Two-Point Wintner Convolution Witness**: `ζ * twoPointKernel c` has mean `1 + c / 2`. -/
theorem wintner_twoPointConvolution_meanValue_witness (c : ℂ) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        ((zeta : ArithmeticFunction ℂ) * twoPointKernel c) n)
      atTop (𝓝 (1 + c / 2)) := by
  have hsum : Summable (fun n : ℕ ↦ ‖twoPointKernel c n‖ / (n : ℝ)) :=
    summable_of_ne_finset_zero (s := {1, 2}) fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [hn.1, hn.2]
  have htsum : (∑' d : ℕ, twoPointKernel c d / (d : ℂ)) = 1 + c / 2 := by
    rw [tsum_eq_sum (s := {1, 2})]
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; norm_num
    · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      simp [hd.1, hd.2]
  simpa only [htsum] using wintner_convolution_meanValue rfl hsum

/-- **Delange–Wintner Concrete Bounded-Multiplicative Witness**: the parity indicator
`n ↦ if 2 ∣ n then 0 else 1` satisfies Delange's hypotheses and has mean value `1 / 2`. -/
theorem delangeHalasz_evenZero_meanValue_witness :
    let f : ArithmeticFunction ℂ := ⟨fun n ↦ if n = 0 then 0 else if 2 ∣ n then 0 else 1, by simp⟩
    f.IsMultiplicative ∧
      Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n) atTop (𝓝 (1 / 2 : ℂ)) := by
  intro f
  have hf_mult : f.IsMultiplicative := by
    refine ⟨by simp [f], fun {m n} hcop ↦ ?_⟩
    by_cases hm : m = 0; · subst hm; simp [f]
    by_cases hn : n = 0; · subst hn; simp [f]
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    dsimp [f]; simp only [hm, hn, hmn, ↓reduceIte, Nat.prime_two.dvd_mul]
    by_cases h2m : 2 ∣ m <;> by_cases h2n : 2 ∣ n <;> simp [h2m, h2n]
  have hf_bd : ∀ n, ‖f n‖ ≤ 1 := fun n ↦ by dsimp [f]; split_ifs <;> norm_num
  have hf_prime_eq : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ m : ℕ, f (p ^ m) = 1 := fun p hp hp2 m ↦ by
    have hndvd : ¬ 2 ∣ p ^ m := fun hdvd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd)).symm
    change (if p ^ m = 0 then 0 else if 2 ∣ p ^ m then 0 else (1 : ℂ)) = 1
    simp [hp.ne_zero, hndvd]
  have hprime : Summable (fun p : ℕ ↦ if p.Prime then ‖1 - f p‖ / (p : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {2}) fun p hp ↦ by
      simp only [Finset.mem_singleton] at hp; split_ifs with hpr
      · have := hf_prime_eq p hpr hp 1; rw [pow_one] at this; simp [this]
      · rfl
  have hmean := (NumberTheory.KneserKubiliusChamper.delangeHalasz_meanValue_boundedMultiplicative
    hf_mult hf_bd hprime).2
  have hf_eq : f = (zeta : ArithmeticFunction ℂ) * twoPointKernel (-1) := by
    ext n
    by_cases hn : n = 0; · subst hn; simp [f]
    rw [coe_zeta_mul_apply, ← Finset.sum_sdiff
      (Finset.inter_subset_left : n.divisors ∩ {1, 2} ⊆ n.divisors)]
    have hzero : ∑ d ∈ n.divisors \ (n.divisors ∩ {1, 2}), twoPointKernel (-1) d = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton, not_and, not_or] at hd
        have hd' := hd.2 hd.1; simp [hd'.1, hd'.2]
    rw [hzero, zero_add]
    by_cases h2n : 2 ∣ n
    · have hinter : n.divisors ∩ {1, 2} = {1, 2} := by
        ext d; simp only [Finset.mem_inter, Nat.mem_divisors, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.elim (fun h1 ↦ h1 ▸ one_dvd n) (fun h2 ↦ h2 ▸ h2n), hn⟩, h⟩⟩
      rw [hinter, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; simp [f, hn, h2n]
    · have hinter : n.divisors ∩ {1, 2} = {1} := by
        ext d; simp only [Finset.mem_inter, Nat.mem_divisors, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun ⟨⟨hdvd, _⟩, hd⟩ ↦ hd.elim id fun h ↦ absurd (h ▸ hdvd) h2n,
          fun h ↦ ⟨⟨h ▸ one_dvd n, hn⟩, Or.inl h⟩⟩
      rw [hinter, Finset.sum_singleton]; simp [f, hn, h2n]
  have hg_eq : (moebius : ArithmeticFunction ℂ) * f = twoPointKernel (-1) := by
    rw [hf_eq, ← mul_assoc, mul_comm (moebius : ArithmeticFunction ℂ) zeta,
      coe_zeta_mul_coe_moebius, one_mul]
  have htsum : (∑' d : ℕ, ((moebius : ArithmeticFunction ℂ) * f) d / (d : ℂ)) = 1 / 2 := by
    rw [hg_eq, tsum_eq_sum (s := ({1, 2} : Finset ℕ))]
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; norm_num
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd; simp [hd.1, hd.2]
  rw [htsum] at hmean; exact ⟨hf_mult, hmean⟩

end ArithmeticFunction

namespace Pretentious

/-- **Pretentious Witness for Parity Indicator**: the even-zero indicator
`n ↦ if 2 ∣ n then 0 else 1` satisfies Delange's summability condition and pretends to `1`. -/
theorem isPretentious_one_evenZero_witness :
    IsPretentious (fun n : ℕ ↦ if 2 ∣ n then (0 : ℂ) else 1) (fun _ : ℕ ↦ (1 : ℂ)) := by
  refine isPretentious_one_of_summable_one_sub_prime_div (fun p _ ↦ by split_ifs <;> norm_num)
    (summable_of_ne_finset_zero (s := {2}) fun p hp ↦ ?_)
  simp only [Finset.mem_singleton] at hp; split_ifs with hpr h2p
  · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2p).symm hp
  · simp
  · rfl

end Pretentious

end ErdosKacMomentsAndWitnesses
