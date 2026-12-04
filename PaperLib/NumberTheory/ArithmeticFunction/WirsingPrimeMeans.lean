module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev

/-!
# Prime Mean Estimates for Bounded Multiplicative Functions

This module develops Abel summation bounds for prime deviations and weighted von Mangoldt sums of
nonnegative bounded arithmetic functions satisfying
$\sum_{p \le x} f(p) = \xi \frac{x}{\log x} + O(x / (\log x)^r)$ ($\xi > 0$, $r > 1$),
proved under standard Lean axioms:

- `ArithmeticFunction.primeDeviation` and its Abel summation and measurability API;
- `ArithmeticFunction.integrableOn_inv_mul_log_rpow_neg` and
  `ArithmeticFunction.integral_Ioi_inv_mul_log_rpow_neg`;
- `ArithmeticFunction.exists_abs_sum_primesLE_sub_primeCounting_le`: conversion of prime-sum error
  bounds to unweighted prime-deviation bounds on exponent scale $r' = \min(r, 3/2)$;
- `ArithmeticFunction.tendsto_sum_primesLE_sub_div_integral` and
  `ArithmeticFunction.exists_tendsto_sum_primesLE_sub_div`: convergence and tail rate for
  $\sum_{p \le x} (f(p) - \xi) / p$;
- `ArithmeticFunction.exists_abs_sum_primesLE_sub_mul_log_div_le`: bound for
  $\sum_{p \le x} (f(p) - \xi) p^{-1} \log p$;
- `ArithmeticFunction.tendsto_inv_mul_sum_Icc_mul_vonMangoldt` and
  `ArithmeticFunction.exists_abs_sum_Icc_mul_vonMangoldt_div_sub_le`: transfer to weighted
  von Mangoldt sums.

## Main declarations

- `ArithmeticFunction.primeDeviation`, `ArithmeticFunction.primeDeviation_def`
- `ArithmeticFunction.measurable_primeDeviation`, `ArithmeticFunction.primeDeviation_abel_sum`
- `ArithmeticFunction.integrableOn_inv_mul_log_rpow_neg`,
  `ArithmeticFunction.integral_Ioi_inv_mul_log_rpow_neg`
- `ArithmeticFunction.exists_abs_sum_primesLE_sub_primeCounting_le`
- `ArithmeticFunction.tendsto_sum_primesLE_sub_div_integral`
- `ArithmeticFunction.exists_tendsto_sum_primesLE_sub_div`
- `ArithmeticFunction.exists_abs_sum_primesLE_sub_mul_log_div_le`
- `ArithmeticFunction.tendsto_inv_mul_sum_Icc_mul_vonMangoldt`
- `ArithmeticFunction.exists_abs_sum_Icc_mul_vonMangoldt_div_sub_le`
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped ArithmeticFunction Topology

namespace ArithmeticFunction

/-! ### Elementary Helpers for Prime Deviations and Integrals -/

/-- The prime-deviation summatory function `∑_{p ≤ t} (f p - ξ)`. -/
noncomputable def primeDeviation (f : ArithmeticFunction ℝ) (ξ t : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊t⌋₊, (f p - ξ)

/-- Defining equation for `ArithmeticFunction.primeDeviation`. -/
lemma primeDeviation_def (f : ArithmeticFunction ℝ) (ξ t : ℝ) :
    primeDeviation f ξ t = ∑ p ∈ Nat.primesLE ⌊t⌋₊, (f p - ξ) := rfl

private noncomputable def primeDevCoeff (f : ArithmeticFunction ℝ) (ξ : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then f n - ξ else 0

private lemma primeDevCoeff_zero (f : ArithmeticFunction ℝ) (ξ : ℝ) :
    primeDevCoeff f ξ 0 = 0 := by simp [primeDevCoeff, Nat.not_prime_zero]

private lemma primeDevCoeff_one (f : ArithmeticFunction ℝ) (ξ : ℝ) :
    primeDevCoeff f ξ 1 = 0 := by simp [primeDevCoeff, Nat.not_prime_one]

private lemma sum_Icc_primeDevCoeff (f : ArithmeticFunction ℝ) (ξ t : ℝ) :
    ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeDevCoeff f ξ k = primeDeviation f ξ t := by
  rw [primeDeviation, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
  rfl

/-- Measurability of the prime-deviation step function `primeDeviation f ξ`. -/
theorem measurable_primeDeviation (f : ArithmeticFunction ℝ) (ξ : ℝ) :
    Measurable (primeDeviation f ξ) :=
  (measurable_from_top (f := fun n : ℕ ↦ ∑ p ∈ Nat.primesLE n, (f p - ξ))).comp
    Nat.measurable_floor

/-- Abel summation identity for weighted prime-deviation sums. -/
theorem primeDeviation_abel_sum (f : ArithmeticFunction ℝ) (ξ x : ℝ)
    {φ φ' : ℝ → ℝ} (hderiv : ∀ t ∈ Set.Icc 2 x, HasDerivAt φ (φ' t) t)
    (hcont : ContinuousOn φ' (Set.Icc 2 x)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, φ p * (f p - ξ)) =
      φ x * primeDeviation f ξ x - ∫ t in Set.Ioc 2 x, φ' t * primeDeviation f ξ t := by
  let c : ℕ → ℝ := primeDevCoeff f ξ
  have h_int : IntegrableOn (deriv φ) (Set.Icc 2 x) :=
    hcont.integrableOn_Icc.congr_fun
      (fun t ht ↦ ((hderiv t ht).deriv).symm) measurableSet_Icc
  have hs := sum_mul_eq_sub_integral_mul₁ c (primeDevCoeff_zero f ξ) (primeDevCoeff_one f ξ) x
    (fun t ht ↦ (hderiv t ht).differentiableAt) h_int
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, φ k * c k =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, φ p * (f p - ξ) := by
    rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, primeDevCoeff]; split_ifs <;> ring
  have hrhs : ∫ t in Set.Ioc 2 x, deriv φ t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
      ∫ t in Set.Ioc 2 x, φ' t * primeDeviation f ξ t :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [(hderiv t (Set.Ioc_subset_Icc_self ht)).deriv, sum_Icc_primeDevCoeff]
  rw [hlhs, sum_Icc_primeDevCoeff, hrhs] at hs
  exact hs

private lemma intervalIntegrable_mul_primeDeviation (f : ArithmeticFunction ℝ) (ξ x : ℝ)
    (hx : 2 ≤ x)
    {φ' : ℝ → ℝ} (hcont : ContinuousOn φ' (Set.Icc 2 x)) :
    IntervalIntegrable (fun t : ℝ ↦ φ' t * primeDeviation f ξ t) volume 2 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
  refine ((integrableOn_mul_sum_Icc (primeDevCoeff f ξ) (m := 0) zero_le_two
    hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).congr_fun
    (fun t _ ↦ by dsimp only; rw [sum_Icc_primeDevCoeff]) measurableSet_Ioc

private lemma rpow_neg_le_const_on_compact {x a : ℝ} (hx2 : 2 ≤ x) (hx : x ≤ Real.exp 1) :
    (Real.log x) ^ (-a) ≤ max ((Real.log 2) ^ (-a)) 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlo : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx2
  have hhi : Real.log x ≤ 1 := by
    simpa only [Real.log_exp] using Real.log_le_log (by linarith) hx
  rcases le_or_gt (-a) 0 with h | h
  · exact (Real.rpow_le_rpow_of_nonpos hlog2 hlo h).trans (le_max_left _ _)
  · exact ((Real.rpow_le_rpow (hlog2.trans_le hlo).le hhi h.le).trans_eq
      (Real.one_rpow _)).trans (le_max_right _ _)

private lemma rpow_le_const_on_compact {x a : ℝ} (hx2 : 2 ≤ x) (hx : x ≤ Real.exp 1) :
    (Real.log x) ^ a ≤ max ((Real.log 2) ^ a) 1 := by
  simpa only [neg_neg] using rpow_neg_le_const_on_compact (a := -a) hx2 hx

private lemma hasDerivAt_log_rpow_div {e t : ℝ} (he : 1 - e ≠ 0) (ht : 2 ≤ t) :
    HasDerivAt (fun u : ℝ ↦ (Real.log u) ^ (1 - e) / (1 - e))
      (t⁻¹ * (Real.log t) ^ (-e)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hpow : HasDerivAt (fun u : ℝ ↦ (Real.log u) ^ (1 - e))
      (((1 - e) * (Real.log t) ^ ((1 - e) - 1)) * t⁻¹) t :=
    (Real.hasDerivAt_rpow_const (Or.inl hlog_pos.ne')).comp t (Real.hasDerivAt_log ht0)
  refine (hpow.div_const (1 - e)).congr_deriv ?_
  rw [show (1 - e) - 1 = -e by ring]
  field_simp [he]

private lemma tendsto_log_rpow_div_atTop {e : ℝ} (he : 1 < e) :
    Tendsto (fun u : ℝ ↦ (Real.log u) ^ (1 - e) / (1 - e)) atTop (𝓝 (0 / (1 - e))) := by
  refine Tendsto.div_const ?_ (1 - e)
  have hrw : (fun u : ℝ ↦ (Real.log u) ^ (1 - e)) =
      fun u : ℝ ↦ (Real.log u) ^ (-(e - 1)) := by ext u; congr 1; ring
  rw [hrw]
  exact (tendsto_rpow_neg_atTop (by linarith)).comp Real.tendsto_log_atTop

/-- Integrability of `t⁻¹ * (log t) ^ (-e)` on `(x, ∞)` for `e > 1` and `x ≥ 2`. -/
theorem integrableOn_inv_mul_log_rpow_neg {e x : ℝ} (he : 1 < e) (hx : 2 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ * (Real.log t) ^ (-e)) (Set.Ioi x) := by
  have hne : 1 - e ≠ 0 := by linarith
  refine integrableOn_Ioi_deriv_of_nonneg'
    (fun t ht ↦ hasDerivAt_log_rpow_div hne (hx.trans ht)) (fun t ht ↦ ?_)
    (tendsto_log_rpow_div_atTop he)
  have ht_pos : 0 < t := by linarith [hx.trans ht.le]
  have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [hx.trans ht.le])
  exact mul_nonneg (inv_nonneg.mpr ht_pos.le) (Real.rpow_nonneg hlog_pos.le _)

/-- Explicit improper integral `∫_{t > x} t⁻¹ (log t)^(-e) dt = (log x)^(1 - e) / (e - 1)`. -/
theorem integral_Ioi_inv_mul_log_rpow_neg {e x : ℝ} (he : 1 < e) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, t⁻¹ * (Real.log t) ^ (-e) = (Real.log x) ^ (1 - e) / (e - 1) := by
  have hne : 1 - e ≠ 0 := by linarith
  have hne' : e - 1 ≠ 0 := by linarith
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht ↦ hasDerivAt_log_rpow_div hne (hx.trans ht))
    (integrableOn_inv_mul_log_rpow_neg he hx) (tendsto_log_rpow_div_atTop he),
    zero_div, zero_sub]
  field_simp [hne, hne']; ring

/-! ### Prime Deviation and Abel Summation Bounds -/

/-- Prime deviation bound relative to `Nat.primeCounting`: if `∑ p ≤ x, f p` differs from
`ξ * x / log x` by `O(x / (log x) ^ r)`, then `∑ p ≤ x, (f p - ξ)` is
`O(x / (log x) ^ min r (3 / 2))` for `x ≥ 2`. -/
theorem exists_abs_sum_primesLE_sub_primeCounting_le
    {f : ArithmeticFunction ℝ} {ξ r : ℝ} (hξ : 0 < ξ)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r)) :
    ∃ C₁ > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ))| ≤ C₁ * (x / Real.log x ^ min r (3 / 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := hprime
  obtain ⟨C_π, hC_π_pos, hπ⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  set r' : ℝ := min r (3 / 2)
  have hr'1 : r' ≤ r := min_le_left _ _
  have hr'2 : r' ≤ 2 := (min_le_right _ _).trans (by norm_num)
  set A_small : ℝ :=
    (C * max ((Real.log 2) ^ (-r)) 1 + ξ * C_π / Real.log 2 ^ 2) * max ((Real.log 2) ^ r') 1
  set C₁ : ℝ := max (C + ξ * C_π) A_small
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C₁, hC₁_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hid : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) =
      ((∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)) -
        ξ * ((⌊x⌋₊.primeCounting : ℝ) - x / Real.log x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting]
    ring
  have htri : |∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ)| ≤
      C * (x / Real.log x ^ r) + ξ * (C_π * x / Real.log x ^ 2) := by
    rw [hid]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hξ]
    exact add_le_add (hC x hx) (mul_le_mul_of_nonneg_left (hπ x hx) hξ.le)
  rcases le_or_gt (Real.exp 1) x with hx_big | hx_small
  · have hlogx_ge1 : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx_big
    have hpow_r : (Real.log x) ^ r' ≤ (Real.log x) ^ r :=
      Real.rpow_le_rpow_of_exponent_le hlogx_ge1 hr'1
    have hpow_2 : (Real.log x) ^ r' ≤ (Real.log x) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast (Real.log x) 2]
      exact Real.rpow_le_rpow_of_exponent_le hlogx_ge1 (by norm_num; exact hr'2)
    have hpow_r'_pos : 0 < (Real.log x) ^ r' := Real.rpow_pos_of_pos hlogx_pos r'
    have h1 : x / Real.log x ^ r ≤ x / Real.log x ^ r' :=
      div_le_div_of_nonneg_left hx_pos.le hpow_r'_pos hpow_r
    have h2 : C_π * x / Real.log x ^ 2 ≤ C_π * (x / Real.log x ^ r') := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hx_pos.le hpow_r'_pos hpow_2) hC_π_pos.le
    calc |∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ)|
        ≤ C * (x / Real.log x ^ r') + ξ * (C_π * (x / Real.log x ^ r')) :=
          htri.trans (add_le_add (mul_le_mul_of_nonneg_left h1 hC_pos.le)
            (mul_le_mul_of_nonneg_left h2 hξ.le))
      _ = (C + ξ * C_π) * (x / Real.log x ^ r') := by ring
      _ ≤ C₁ * (x / Real.log x ^ r') := by gcongr; exact le_max_left _ _
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx
    have h_inv_r : (Real.log x ^ r)⁻¹ ≤ max ((Real.log 2) ^ (-r)) 1 := by
      rw [← Real.rpow_neg hlogx_pos.le]
      exact rpow_neg_le_const_on_compact hx hx_small.le
    have h_inv_2 : (Real.log x ^ 2)⁻¹ ≤ (Real.log 2 ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos hlog2_pos 2) (pow_le_pow_left₀ hlog2_pos.le hlog2_le 2)
    have h_r' : (Real.log x) ^ r' ≤ max ((Real.log 2) ^ r') 1 :=
      rpow_le_const_on_compact hx hx_small.le
    have hpow_r'_pos : 0 < (Real.log x) ^ r' := Real.rpow_pos_of_pos hlogx_pos r'
    have hterm1 : x / Real.log x ^ r ≤ max ((Real.log 2) ^ (-r)) 1 * x := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right h_inv_r hx_pos.le
    have hterm2 : C_π * x / Real.log x ^ 2 ≤ (C_π / Real.log 2 ^ 2) * x := by
      rw [div_eq_mul_inv, mul_assoc, mul_comm x, ← mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left h_inv_2 hC_π_pos.le) hx_pos.le
    have hx_le : x ≤ max ((Real.log 2) ^ r') 1 * (x / Real.log x ^ r') := by
      rw [← mul_div_assoc, le_div_iff₀ hpow_r'_pos, mul_comm x]
      exact mul_le_mul_of_nonneg_right h_r' hx_pos.le
    calc |∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ)|
        ≤ C * (max ((Real.log 2) ^ (-r)) 1 * x) + ξ * ((C_π / Real.log 2 ^ 2) * x) :=
          htri.trans (add_le_add (mul_le_mul_of_nonneg_left hterm1 hC_pos.le)
            (mul_le_mul_of_nonneg_left hterm2 hξ.le))
      _ = (C * max ((Real.log 2) ^ (-r)) 1 + ξ * C_π / Real.log 2 ^ 2) * x := by ring
      _ ≤ (C * max ((Real.log 2) ^ (-r)) 1 + ξ * C_π / Real.log 2 ^ 2) *
            (max ((Real.log 2) ^ r') 1 * (x / Real.log x ^ r')) :=
          mul_le_mul_of_nonneg_left hx_le (by positivity)
      _ = A_small * (x / Real.log x ^ r') := by dsimp only [A_small]; ring
      _ ≤ C₁ * (x / Real.log x ^ r') := by gcongr; exact le_max_right _ _

private lemma integrableOn_primeDeviation_div_sq
    {f : ArithmeticFunction ℝ} {ξ r : ℝ} (hξ : 0 < ξ) (hr : 1 < r)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r)) :
    IntegrableOn (fun t : ℝ ↦ primeDeviation f ξ t / t ^ 2) (Set.Ioi 2) := by
  obtain ⟨C₁, _, hE⟩ := exists_abs_sum_primesLE_sub_primeCounting_le hξ hprime
  have hr'_gt : 1 < min r (3 / 2) := lt_min hr (by norm_num)
  have hmaj := (integrableOn_inv_mul_log_rpow_neg hr'_gt le_rfl).const_mul C₁
  refine hmaj.mono'
    ((measurable_primeDeviation f ξ).div (measurable_id.pow_const 2)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 2 < t) ↦ ?_)
  have ht_pos : 0 < t := by linarith
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
  calc |primeDeviation f ξ t| / t ^ 2 ≤ (C₁ * (t / Real.log t ^ min r (3 / 2))) / t ^ 2 := by
        gcongr; exact hE t ht.le
    _ = C₁ * (t⁻¹ * Real.log t ^ (-min r (3 / 2))) := by
        rw [Real.rpow_neg hlogt_pos.le, div_eq_mul_inv, div_eq_mul_inv, sq]
        field_simp [ht_pos.ne']

/-- Convergence of `∑_{p ≤ x} (f p - ξ) / p` to the improper integral of `primeDeviation / t²`
with quantitative tail rate. -/
theorem tendsto_sum_primesLE_sub_div_integral
    {f : ArithmeticFunction ℝ} {ξ r : ℝ} (hξ : 0 < ξ) (hr : 1 < r)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r)) :
    ∃ C₂ > 0,
      Filter.Tendsto (fun x : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) / (p : ℝ))
        Filter.atTop (𝓝 (∫ t in Set.Ioi (2 : ℝ), primeDeviation f ξ t / t ^ 2)) ∧
      ∀ x : ℝ, 2 ≤ x →
        |(∫ t in Set.Ioi (2 : ℝ), primeDeviation f ξ t / t ^ 2) -
            ∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) / (p : ℝ)| ≤
          C₂ * Real.log x ^ (1 - min r (3 / 2)) := by
  obtain ⟨C₁, hC₁_pos, hE⟩ := exists_abs_sum_primesLE_sub_primeCounting_le hξ hprime
  set r' : ℝ := min r (3 / 2)
  have hr'_gt : 1 < r' := lt_min hr (by norm_num)
  let E : ℝ → ℝ := primeDeviation f ξ
  have hE_int := integrableOn_primeDeviation_div_sq hξ hr hprime
  have habel (y : ℝ) (hy : 2 ≤ y) :
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, (f p - ξ) / (p : ℝ) =
        y⁻¹ * E y + ∫ t in Set.Ioc 2 y, E t / t ^ 2 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Set.Icc 2 y) :=
      ((continuousOn_id.pow 2).inv₀ fun t ht ↦
        (sq_pos_of_pos (show (0 : ℝ) < t by linarith [ht.1])).ne').neg
    have hs := primeDeviation_abel_sum f ξ y
      (fun t ht ↦ hasDerivAt_inv (by linarith [ht.1] : t ≠ 0)) hcont
    have hlhs : ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹ * (f p - ξ) =
        ∑ p ∈ Nat.primesLE ⌊y⌋₊, (f p - ξ) / (p : ℝ) :=
      Finset.sum_congr rfl fun p _ ↦ by ring
    have hrhs : ∫ t in Set.Ioc 2 y, -(t ^ 2)⁻¹ * E t = -∫ t in Set.Ioc 2 y, E t / t ^ 2 := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
    rw [hlhs, hrhs, sub_neg_eq_add] at hs
    exact hs
  set L₁ : ℝ := ∫ t in Set.Ioi 2, E t / t ^ 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C₂ : ℝ := C₁ / Real.log 2 + C₁ / (r' - 1)
  have hC₂_pos : 0 < C₂ := by positivity
  have hbound : ∀ x : ℝ, 2 ≤ x →
      |L₁ - ∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) / (p : ℝ)| ≤ C₂ * Real.log x ^ (1 - r') := by
    intro x hx
    have hx_pos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx
    have hsplit : L₁ - ∫ t in Set.Ioc 2 x, E t / t ^ 2 = ∫ t in Set.Ioi x, E t / t ^ 2 := by
      have hU := Set.Ioc_union_Ioi_eq_Ioi hx
      have hL : L₁ = (∫ t in Set.Ioc 2 x, E t / t ^ 2) + ∫ t in Set.Ioi x, E t / t ^ 2 := by
        dsimp only [L₁]
        rw [← hU, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hE_int.mono_set Set.Ioc_subset_Ioi_self) (hE_int.mono_set (Set.Ioi_subset_Ioi hx))]
      linarith
    have hdiff : L₁ - ∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) / (p : ℝ) =
        -(x⁻¹ * E x) + ∫ t in Set.Ioi x, E t / t ^ 2 := by
      rw [habel x hx]; linarith [hsplit]
    have hterm1 : |-(x⁻¹ * E x)| ≤ (C₁ / Real.log 2) * Real.log x ^ (1 - r') := by
      rw [abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hx_pos)]
      calc x⁻¹ * |E x| ≤ x⁻¹ * (C₁ * (x / Real.log x ^ r')) :=
            mul_le_mul_of_nonneg_left (hE x hx) (inv_nonneg.mpr hx_pos.le)
        _ = C₁ * (Real.log x)⁻¹ * Real.log x ^ (1 - r') := by
            rw [show (1 - r' : ℝ) = 1 + (-r') by ring, Real.rpow_add hlogx_pos, Real.rpow_one,
              Real.rpow_neg hlogx_pos.le]
            field_simp [hx_pos.ne', hlogx_pos.ne']
        _ ≤ (C₁ / Real.log 2) * Real.log x ^ (1 - r') := by
            have : (Real.log x)⁻¹ ≤ (Real.log 2)⁻¹ := inv_anti₀ hlog2_pos hlog2_le
            rw [div_eq_mul_inv]; gcongr
    have hterm2 : |∫ t in Set.Ioi x, E t / t ^ 2| ≤ (C₁ / (r' - 1)) * Real.log x ^ (1 - r') := by
      have hmaj := (integrableOn_inv_mul_log_rpow_neg hr'_gt hx).const_mul C₁
      have hnorm := norm_integral_le_of_norm_le (f := fun t : ℝ ↦ E t / t ^ 2) hmaj
        ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : x < t) ↦ by
          have ht2 : 2 ≤ t := hx.trans ht.le
          have ht_pos : 0 < t := by linarith
          have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
          calc |E t| / t ^ 2 ≤ (C₁ * (t / Real.log t ^ r')) / t ^ 2 := by
                gcongr; exact hE t ht2
            _ = C₁ * (t⁻¹ * Real.log t ^ (-r')) := by
                rw [Real.rpow_neg hlogt_pos.le, div_eq_mul_inv, div_eq_mul_inv, sq]
                field_simp [ht_pos.ne'])
      rw [Real.norm_eq_abs, integral_const_mul,
        integral_Ioi_inv_mul_log_rpow_neg hr'_gt hx] at hnorm
      exact hnorm.trans_eq (by ring)
    rw [hdiff]
    calc |-(x⁻¹ * E x) + ∫ t in Set.Ioi x, E t / t ^ 2|
        ≤ |-(x⁻¹ * E x)| + |∫ t in Set.Ioi x, E t / t ^ 2| := abs_add_le _ _
      _ ≤ (C₁ / Real.log 2) * Real.log x ^ (1 - r') +
            (C₁ / (r' - 1)) * Real.log x ^ (1 - r') := add_le_add hterm1 hterm2
      _ = C₂ * Real.log x ^ (1 - r') := by dsimp only [C₂]; ring
  refine ⟨C₂, hC₂_pos, ?_, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun x : ℝ ↦ C₂ * Real.log x ^ (1 - r')) atTop (𝓝 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (by linarith : 0 < r' - 1)).comp
      Real.tendsto_log_atTop).const_mul C₂
    rw [mul_zero] at h0
    exact h0.congr fun x ↦ by dsimp only [Function.comp_apply]; congr 2; ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact hbound x hx

/-- Convergence and tail rate for `∑_{p ≤ x} (f p - ξ) / p` via Abel summation. -/
theorem exists_tendsto_sum_primesLE_sub_div
    {f : ArithmeticFunction ℝ} {ξ r : ℝ} (hξ : 0 < ξ) (hr : 1 < r)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r)) :
    ∃ L₁ : ℝ, ∃ C₂ > 0,
      Filter.Tendsto (fun x : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) / (p : ℝ))
        Filter.atTop (𝓝 L₁) ∧
      ∀ x : ℝ, 2 ≤ x →
        |L₁ - ∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) / (p : ℝ)| ≤
          C₂ * Real.log x ^ (1 - min r (3 / 2)) := by
  obtain ⟨C₂, hC₂_pos, hlim, hbd⟩ := tendsto_sum_primesLE_sub_div_integral hξ hr hprime
  exact ⟨∫ t in Set.Ioi (2 : ℝ), primeDeviation f ξ t / t ^ 2, C₂, hC₂_pos, hlim, hbd⟩

/-- Abel summation bound for `∑_{p ≤ x} (f p - ξ) * log p / p`. -/
theorem exists_abs_sum_primesLE_sub_mul_log_div_le
    {f : ArithmeticFunction ℝ} {ξ r : ℝ} (hξ : 0 < ξ)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r)) :
    ∃ C₃ > 0, ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) * Real.log (p : ℝ) / (p : ℝ)| ≤
        C₃ * Real.log x ^ (2 - min r (3 / 2)) := by
  obtain ⟨C₁, hC₁_pos, hE⟩ := exists_abs_sum_primesLE_sub_primeCounting_le hξ hprime
  set r' : ℝ := min r (3 / 2)
  have hr'_le : r' ≤ 3 / 2 := min_le_right _ _
  have h2r'_pos : 0 < 2 - r' := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let E : ℝ → ℝ := primeDeviation f ξ
  set K : ℝ := 1 + (Real.log 2)⁻¹
  set C₃ : ℝ := C₁ / Real.log 2 + C₁ * K / (2 - r')
  refine ⟨C₃, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx
  have hderiv : ∀ t ∈ Set.Icc 2 x,
      HasDerivAt (fun u : ℝ ↦ Real.log u / u) ((1 - Real.log t) / t ^ 2) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := by linarith [ht.1]
    refine ((Real.hasDerivAt_log ht0).fun_div (hasDerivAt_id t) ht0).congr_deriv ?_
    dsimp only [id_eq]; field_simp [ht0]
  have hd_cont : ContinuousOn (fun t : ℝ ↦ (1 - Real.log t) / t ^ 2) (Set.Icc 2 x) :=
    ContinuousOn.div (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht ↦
      (by linarith [ht.1] : (0 : ℝ) < t).ne'))
      (continuousOn_id.pow 2) fun t ht ↦ (sq_pos_of_pos (show (0 : ℝ) < t by linarith [ht.1])).ne'
  have hs := primeDeviation_abel_sum f ξ x hderiv hd_cont
  have hlhs : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log p / p) * (f p - ξ) =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) * Real.log (p : ℝ) / (p : ℝ) :=
    Finset.sum_congr rfl fun p _ ↦ by ring
  have hbd_int : IntervalIntegrable (fun t : ℝ ↦ (1 - Real.log t) / t ^ 2 * E t) volume 2 x :=
    intervalIntegrable_mul_primeDeviation f ξ x hx hd_cont
  have hint_one : IntervalIntegrable (fun t : ℝ ↦ t⁻¹ * Real.log t ^ (1 - r')) volume 2 x := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact ((continuousAt_inv₀ ht0).mul
      ((Real.continuousAt_log ht0).rpow_const (Or.inl hlogt))).continuousWithinAt
  have hpt : ∀ t ∈ Set.Icc 2 x,
      |((1 - Real.log t) / t ^ 2) * E t| ≤ (C₁ * K) * (t⁻¹ * Real.log t ^ (1 - r')) := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have h1_le : 1 ≤ (Real.log 2)⁻¹ * Real.log t := by
      rw [← inv_mul_cancel₀ hlog2_pos.ne']
      exact mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two ht.1)
        (inv_nonneg.mpr hlog2_pos.le)
    have habs_sub : |1 - Real.log t| ≤ K * Real.log t := by
      calc |1 - Real.log t| ≤ |1| + |Real.log t| := abs_sub _ _
        _ = 1 + Real.log t := by rw [abs_one, abs_of_pos hlogt_pos]
        _ ≤ (Real.log 2)⁻¹ * Real.log t + Real.log t := add_le_add h1_le le_rfl
        _ = K * Real.log t := by dsimp only [K]; ring
    rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
    calc (|1 - Real.log t| / t ^ 2) * |E t|
        ≤ (K * Real.log t / t ^ 2) * (C₁ * (t / Real.log t ^ r')) := by
          gcongr; exact hE t ht.1
      _ = (C₁ * K) * (t⁻¹ * Real.log t ^ (1 - r')) := by
          rw [show (1 - r' : ℝ) = 1 + (-r') by ring, Real.rpow_add hlogt_pos, Real.rpow_one,
            Real.rpow_neg hlogt_pos.le, sq]
          field_simp [ht_pos.ne', hlogt_pos.ne']
  have hint_val : ∫ t in (2 : ℝ)..x, t⁻¹ * Real.log t ^ (1 - r') =
      (Real.log x ^ (2 - r') - Real.log 2 ^ (2 - r')) / (2 - r') := by
    have hderiv_pow : ∀ t ∈ Set.uIcc 2 x,
        HasDerivAt (fun u : ℝ ↦ Real.log u ^ (2 - r') / (2 - r'))
          (t⁻¹ * Real.log t ^ (1 - r')) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hx] at ht
      have he : 1 - (r' - 1) ≠ 0 := by linarith
      simpa only [show 1 - (r' - 1) = 2 - r' by ring, show -(r' - 1) = 1 - r' by ring] using
        hasDerivAt_log_rpow_div he ht.1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_pow hint_one, sub_div]
  have hterm1 : |(Real.log x / x) * E x| ≤ (C₁ / Real.log 2) * Real.log x ^ (2 - r') := by
    rw [abs_mul, abs_of_pos (div_pos hlogx_pos hx_pos)]
    calc (Real.log x / x) * |E x|
        ≤ (Real.log x / x) * (C₁ * (x / Real.log x ^ r')) :=
          mul_le_mul_of_nonneg_left (hE x hx) (div_pos hlogx_pos hx_pos).le
      _ = C₁ * (Real.log x)⁻¹ * Real.log x ^ (2 - r') := by
          rw [show (2 - r' : ℝ) = 1 + (1 + (-r')) by ring, Real.rpow_add hlogx_pos,
            Real.rpow_one, Real.rpow_add hlogx_pos, Real.rpow_one, Real.rpow_neg hlogx_pos.le]
          field_simp [hx_pos.ne', hlogx_pos.ne']
      _ ≤ (C₁ / Real.log 2) * Real.log x ^ (2 - r') := by
          have : (Real.log x)⁻¹ ≤ (Real.log 2)⁻¹ := inv_anti₀ hlog2_pos hlog2_le
          rw [div_eq_mul_inv]; gcongr
  have hterm2 : |∫ t in (2 : ℝ)..x, ((1 - Real.log t) / t ^ 2) * E t| ≤
      (C₁ * K / (2 - r')) * Real.log x ^ (2 - r') := by
    calc |∫ t in (2 : ℝ)..x, ((1 - Real.log t) / t ^ 2) * E t|
        ≤ ∫ t in (2 : ℝ)..x, |((1 - Real.log t) / t ^ 2) * E t| :=
          intervalIntegral.abs_integral_le_integral_abs hx
      _ ≤ ∫ t in (2 : ℝ)..x, (C₁ * K) * (t⁻¹ * Real.log t ^ (1 - r')) :=
          intervalIntegral.integral_mono_on hx hbd_int.abs (hint_one.const_mul (C₁ * K)) hpt
      _ = (C₁ * K) * ((Real.log x ^ (2 - r') - Real.log 2 ^ (2 - r')) / (2 - r')) := by
          rw [intervalIntegral.integral_const_mul, hint_val]
      _ ≤ (C₁ * K) * (Real.log x ^ (2 - r') / (2 - r')) := by
          gcongr; linarith [Real.rpow_nonneg hlog2_pos.le (2 - r')]
      _ = (C₁ * K / (2 - r')) * Real.log x ^ (2 - r') := by ring
  rw [hlhs, ← intervalIntegral.integral_of_le hx] at hs
  rw [hs]
  calc |(Real.log x / x) * E x - ∫ t in (2 : ℝ)..x, ((1 - Real.log t) / t ^ 2) * E t|
      ≤ |(Real.log x / x) * E x| +
          |∫ t in (2 : ℝ)..x, ((1 - Real.log t) / t ^ 2) * E t| := abs_sub _ _
    _ ≤ (C₁ / Real.log 2) * Real.log x ^ (2 - r') +
          (C₁ * K / (2 - r')) * Real.log x ^ (2 - r') := add_le_add hterm1 hterm2
    _ = C₃ * Real.log x ^ (2 - r') := by dsimp only [C₃]; ring

/-! ### Transfer to Weighted von Mangoldt Sums -/

private lemma sum_Icc_mul_vonMangoldt_split (g : ℕ → ℝ) (x : ℝ) :
    ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, g m * Λ m =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, g p * Real.log (p : ℝ)) +
        ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun m ↦ ¬ m.Prime), g m * Λ m := by
  have hI : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := Finset.Icc_add_one_left_eq_Ioc 0 ⌊x⌋₊
  rw [hI, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊) Nat.Prime
    (fun m ↦ g m * Λ m)]
  congr 1
  rw [← Nat.primesLE_eq_filter_Ioc_zero]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)]

/-- Asymptotic prime number theorem transfer: `x⁻¹ * ∑_{m ≤ x} f(m) Λ(m) → ξ` as `x → ∞`. -/
theorem tendsto_inv_mul_sum_Icc_mul_vonMangoldt
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : 1 < r)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r)) :
    Filter.Tendsto
      (fun x : ℝ ↦ x⁻¹ * ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, f m * ArithmeticFunction.vonMangoldt m)
      Filter.atTop (𝓝 ξ) := by
  obtain ⟨C₁, hC₁_pos, hE⟩ := exists_abs_sum_primesLE_sub_primeCounting_le hξ hprime
  set r' : ℝ := min r (3 / 2)
  have hr'_gt : 1 < r' := lt_min hr (by norm_num)
  have hr'_pos : 0 < r' := zero_lt_one.trans hr'_gt
  let E : ℝ → ℝ := primeDeviation f ξ
  have hmain : Tendsto (fun x : ℝ ↦ ξ * (Chebyshev.theta x / x)) atTop (𝓝 ξ) := by
    simpa only [mul_one] using Chebyshev.tendsto_theta_div_self_atTop.const_mul ξ
  have hpp : Tendsto
      (fun x : ℝ ↦ x⁻¹ * ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun m ↦ ¬ m.Prime), f m * Λ m)
      atTop (𝓝 0) := by
    have hlog_sqrt : Tendsto (fun x : ℝ ↦ 2 * (Real.log x / Real.sqrt x)) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
      simpa only [mul_zero, Real.sqrt_eq_rpow] using (h.const_mul 2)
    refine squeeze_zero_norm' ?_ hlog_sqrt
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hsum_nn : 0 ≤ ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun m ↦ ¬ m.Prime), f m * Λ m :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (hf_nonneg m) vonMangoldt_nonneg
    have hsum_le : ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun m ↦ ¬ m.Prime), f m * Λ m ≤
        Chebyshev.psi x - Chebyshev.theta x := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
      exact Finset.sum_le_sum fun m _ ↦ mul_le_of_le_one_left vonMangoldt_nonneg (hf_le m)
    have hdiff_le : Chebyshev.psi x - Chebyshev.theta x ≤ 2 * Real.sqrt x * Real.log x :=
      (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hx_pos), abs_of_nonneg hsum_nn]
    calc x⁻¹ * ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun m ↦ ¬ m.Prime), f m * Λ m
        ≤ x⁻¹ * (2 * Real.sqrt x * Real.log x) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans hdiff_le) (inv_nonneg.mpr hx_pos.le)
      _ = 2 * (Real.log x / Real.sqrt x) := by
          have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
          have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
          field_simp [hne]; rw [hsq]
  have hdev : Tendsto
      (fun x : ℝ ↦ x⁻¹ * ∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) * Real.log (p : ℝ))
      atTop (𝓝 0) := by
    have hlim_d : Tendsto
        (fun x : ℝ ↦ C₁ * Real.log x ^ (1 - r') +
          C₁ * Real.log 2 ^ (-r') * (Real.sqrt x)⁻¹ +
          C₁ * (2 : ℝ) ^ r' * Real.log x ^ (-r'))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ C₁ * Real.log x ^ (1 - r')) atTop (𝓝 0) := by
        have h0 := ((tendsto_rpow_neg_atTop (by linarith : 0 < r' - 1)).comp
          Real.tendsto_log_atTop).const_mul C₁
        rw [mul_zero] at h0
        exact h0.congr fun x ↦ by dsimp only [Function.comp_apply]; congr 2; ring
      have h2 : Tendsto (fun x : ℝ ↦ C₁ * Real.log 2 ^ (-r') * (Real.sqrt x)⁻¹) atTop (𝓝 0) := by
        have h0 := (Real.tendsto_sqrt_atTop.inv_tendsto_atTop).const_mul (C₁ * Real.log 2 ^ (-r'))
        rw [mul_zero] at h0
        exact h0.congr fun _ ↦ rfl
      have h3 : Tendsto (fun x : ℝ ↦ C₁ * (2 : ℝ) ^ r' * Real.log x ^ (-r')) atTop (𝓝 0) := by
        have h0 := ((tendsto_rpow_neg_atTop hr'_pos).comp Real.tendsto_log_atTop).const_mul
          (C₁ * (2 : ℝ) ^ r')
        rw [mul_zero] at h0
        exact h0.congr fun _ ↦ rfl
      simpa only [add_zero] using (h1.add h2).add h3
    refine squeeze_zero_norm' ?_ hlim_d
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have hx2 : 2 ≤ x := by linarith
    have hx_pos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hd_cont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc 2 x) :=
      continuousOn_inv₀.mono fun t (ht : t ∈ Set.Icc 2 x) ↦
        Set.mem_compl_singleton_iff.mpr (by linarith [ht.1] : t ≠ 0)
    have hs := primeDeviation_abel_sum f ξ x
      (fun t ht ↦ Real.hasDerivAt_log (by linarith [ht.1])) hd_cont
    have hlhs : ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) * (f p - ξ) =
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) * Real.log (p : ℝ) :=
      Finset.sum_congr rfl fun p _ ↦ by ring
    have hbd_int : IntervalIntegrable (fun t : ℝ ↦ t⁻¹ * E t) volume 2 x :=
      intervalIntegrable_mul_primeDeviation f ξ x hx2 hd_cont
    have h2_sqrt : 2 ≤ Real.sqrt x := by
      have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
      rw [h4]; exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt_x : Real.sqrt x ≤ x := by
      calc Real.sqrt x ≤ Real.sqrt (x * x) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x := Real.sqrt_mul_self hx_pos.le
    have hint_log : ∀ {a b : ℝ}, 2 ≤ a → a ≤ b →
        IntervalIntegrable (fun t : ℝ ↦ C₁ * Real.log t ^ (-r')) volume a b := by
      intro a b ha hab
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact (continuousAt_const.mul
        ((Real.continuousAt_log ht0).rpow_const (Or.inl hlogt))).continuousWithinAt
    have hpt : ∀ t ∈ Set.Icc 2 x, |t⁻¹ * E t| ≤ C₁ * Real.log t ^ (-r') := fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
      calc t⁻¹ * |E t| ≤ t⁻¹ * (C₁ * (t / Real.log t ^ r')) :=
            mul_le_mul_of_nonneg_left (hE t ht.1) (inv_nonneg.mpr ht_pos.le)
        _ = C₁ * Real.log t ^ (-r') := by
            rw [Real.rpow_neg hlogt_pos.le, div_eq_mul_inv]; field_simp [ht_pos.ne']
    have hint1 : ∫ t in (2 : ℝ)..Real.sqrt x, C₁ * Real.log t ^ (-r') ≤
        C₁ * Real.log 2 ^ (-r') * Real.sqrt x := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hmono := intervalIntegral.integral_mono_on h2_sqrt (hint_log le_rfl h2_sqrt)
        intervalIntegrable_const
        (fun t ht ↦ show C₁ * Real.log t ^ (-r') ≤ C₁ * Real.log 2 ^ (-r') from
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlog2_pos
            (Real.log_le_log zero_lt_two ht.1) (by linarith)) hC₁_pos.le)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      refine hmono.trans ?_
      have hsub : Real.sqrt x - 2 ≤ Real.sqrt x := by linarith
      have hc_nn : 0 ≤ C₁ * Real.log 2 ^ (-r') :=
        mul_nonneg hC₁_pos.le (Real.rpow_nonneg hlog2_pos.le _)
      exact (mul_le_mul_of_nonneg_right hsub hc_nn).trans_eq (by ring)
    have hint2 : ∫ t in Real.sqrt x..x, C₁ * Real.log t ^ (-r') ≤
        C₁ * (2 : ℝ) ^ r' * Real.log x ^ (-r') * x := by
      have hlog_sq : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx_pos.le
      have hlog_sq_pos : 0 < Real.log (Real.sqrt x) := Real.log_pos (by linarith)
      have hmono := intervalIntegral.integral_mono_on hsqrt_x (hint_log h2_sqrt hsqrt_x)
        intervalIntegrable_const (fun t ht ↦ show C₁ * Real.log t ^ (-r') ≤
            C₁ * Real.log (Real.sqrt x) ^ (-r') from
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlog_sq_pos
            (Real.log_le_log (by linarith) ht.1) (by linarith)) hC₁_pos.le)
      have h2inv : (2 : ℝ)⁻¹ ^ (-r') = (2 : ℝ) ^ r' := by
        rw [Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
      rw [intervalIntegral.integral_const, smul_eq_mul, hlog_sq, div_eq_mul_inv,
        Real.mul_rpow hlogx_pos.le (by positivity), h2inv] at hmono
      refine hmono.trans ?_
      have hsub : x - Real.sqrt x ≤ x := by linarith [Real.sqrt_nonneg x]
      have hc_nn : 0 ≤ C₁ * (Real.log x ^ (-r') * (2 : ℝ) ^ r') :=
        mul_nonneg hC₁_pos.le (mul_nonneg (Real.rpow_nonneg hlogx_pos.le _) (by positivity))
      exact (mul_le_mul_of_nonneg_right hsub hc_nn).trans_eq (by ring)
    have hint_all : |∫ t in (2 : ℝ)..x, t⁻¹ * E t| ≤
        C₁ * Real.log 2 ^ (-r') * Real.sqrt x + C₁ * (2 : ℝ) ^ r' * Real.log x ^ (-r') * x := by
      calc |∫ t in (2 : ℝ)..x, t⁻¹ * E t|
          ≤ ∫ t in (2 : ℝ)..x, |t⁻¹ * E t| := intervalIntegral.abs_integral_le_integral_abs hx2
        _ ≤ ∫ t in (2 : ℝ)..x, C₁ * Real.log t ^ (-r') :=
            intervalIntegral.integral_mono_on hx2 hbd_int.abs (hint_log le_rfl hx2) hpt
        _ = (∫ t in (2 : ℝ)..Real.sqrt x, C₁ * Real.log t ^ (-r')) +
              ∫ t in Real.sqrt x..x, C₁ * Real.log t ^ (-r') :=
            (intervalIntegral.integral_add_adjacent_intervals
              (hint_log le_rfl h2_sqrt) (hint_log h2_sqrt hsqrt_x)).symm
        _ ≤ C₁ * Real.log 2 ^ (-r') * Real.sqrt x +
              C₁ * (2 : ℝ) ^ r' * Real.log x ^ (-r') * x := add_le_add hint1 hint2
    rw [hlhs, ← intervalIntegral.integral_of_le hx2] at hs
    rw [hs, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hx_pos)]
    have hbd1 : x⁻¹ * |Real.log x * E x| ≤ C₁ * Real.log x ^ (1 - r') := by
      rw [abs_mul, abs_of_pos hlogx_pos]
      calc x⁻¹ * (Real.log x * |E x|) ≤ x⁻¹ * (Real.log x * (C₁ * (x / Real.log x ^ r'))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hE x hx2) hlogx_pos.le)
              (inv_nonneg.mpr hx_pos.le)
        _ = C₁ * Real.log x ^ (1 - r') := by
            rw [show (1 - r' : ℝ) = 1 + (-r') by ring, Real.rpow_add hlogx_pos, Real.rpow_one,
              Real.rpow_neg hlogx_pos.le]
            field_simp [hx_pos.ne']
    have hbd2 : x⁻¹ * |∫ t in (2 : ℝ)..x, t⁻¹ * E t| ≤
        C₁ * Real.log 2 ^ (-r') * (Real.sqrt x)⁻¹ + C₁ * (2 : ℝ) ^ r' * Real.log x ^ (-r') := by
      calc x⁻¹ * |∫ t in (2 : ℝ)..x, t⁻¹ * E t|
          ≤ x⁻¹ * (C₁ * Real.log 2 ^ (-r') * Real.sqrt x +
              C₁ * (2 : ℝ) ^ r' * Real.log x ^ (-r') * x) :=
            mul_le_mul_of_nonneg_left hint_all (inv_nonneg.mpr hx_pos.le)
        _ = C₁ * Real.log 2 ^ (-r') * (Real.sqrt x)⁻¹ +
              C₁ * (2 : ℝ) ^ r' * Real.log x ^ (-r') := by
            have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
            have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
            have hx_eq : x⁻¹ * Real.sqrt x = (Real.sqrt x)⁻¹ := by
              field_simp [hx_pos.ne', hne]; linarith [hsq]
            rw [mul_add]; congr 1
            · calc x⁻¹ * (C₁ * Real.log 2 ^ (-r') * Real.sqrt x) =
                    C₁ * Real.log 2 ^ (-r') * (x⁻¹ * Real.sqrt x) := by ring
                _ = C₁ * Real.log 2 ^ (-r') * (Real.sqrt x)⁻¹ := by rw [hx_eq]
            · field_simp [hx_pos.ne']
    calc x⁻¹ * |Real.log x * E x - ∫ t in (2 : ℝ)..x, t⁻¹ * E t|
        ≤ x⁻¹ * (|Real.log x * E x| + |∫ t in (2 : ℝ)..x, t⁻¹ * E t|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (inv_nonneg.mpr hx_pos.le)
      _ = x⁻¹ * |Real.log x * E x| + x⁻¹ * |∫ t in (2 : ℝ)..x, t⁻¹ * E t| := mul_add _ _ _
      _ ≤ C₁ * Real.log x ^ (1 - r') +
            (C₁ * Real.log 2 ^ (-r') * (Real.sqrt x)⁻¹ +
              C₁ * (2 : ℝ) ^ r' * Real.log x ^ (-r')) := add_le_add hbd1 hbd2
      _ = C₁ * Real.log x ^ (1 - r') +
            C₁ * Real.log 2 ^ (-r') * (Real.sqrt x)⁻¹ +
            C₁ * (2 : ℝ) ^ r' * Real.log x ^ (-r') := by ring
  have hcomb : Tendsto (fun x : ℝ ↦
      ξ * (Chebyshev.theta x / x) +
      x⁻¹ * ∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) * Real.log (p : ℝ) +
      x⁻¹ * ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun m ↦ ¬ m.Prime), f m * Λ m)
      atTop (𝓝 ξ) := by
    simpa only [add_zero] using (hmain.add hdev).add hpp
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx_pos
  rw [sum_Icc_mul_vonMangoldt_split f x]
  have htheta : ∑ p ∈ Nat.primesLE ⌊x⌋₊, ξ * Real.log (p : ℝ) = ξ * Chebyshev.theta x := by
    rw [← Finset.mul_sum, Chebyshev.theta_eq_sum_primesLE]
  have hsplit_p : ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p * Real.log (p : ℝ) =
      ξ * Chebyshev.theta x + ∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) * Real.log (p : ℝ) := by
    rw [← htheta, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsplit_p]
  field_simp [hx_pos.ne']

private lemma exists_higher_prime_power_div_bound :
    ∃ K_pow : ℝ, 0 < K_pow ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun m ↦ ¬ m.Prime), Λ m / (m : ℝ) ≤ K_pow := by
  have hsum_rpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hgeom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  set S_rpow : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))
  have hS_pos : 0 < S_rpow := by
    have hle := hsum_rpow.sum_le_tsum ({1} : Finset ℕ) (fun _ _ ↦ by positivity)
    rw [Finset.sum_singleton, Nat.cast_one, Real.one_rpow] at hle
    linarith
  set K_pow : ℝ := 4 * S_rpow
  refine ⟨K_pow, by positivity, fun x hx ↦ ?_⟩
  have hx_nn : 0 ≤ x := by linarith
  have hsplit : ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun m ↦ ¬ m.Prime), Λ m / (m : ℝ) =
      ∑ k ∈ Finset.Icc 2 ⌊Real.log x / Real.log 2⌋₊,
        ∑ p ∈ Nat.primesLE ⌊x ^ ((1 : ℝ) / k)⌋₊, Real.log (p : ℝ) / (p : ℝ) ^ k := by
    have h1 : ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun m ↦ ¬ m.Prime), Λ m / (m : ℝ) =
        ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter IsPrimePow,
          if m.Prime then 0 else Λ m / (m : ℝ) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m.Prime
      · simp [hm]
      · by_cases hp : IsPrimePow m
        · simp [hm, hp]
        · simp [hm, hp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]
    rw [h1, Chebyshev.sum_PrimePow_eq_sum_sum _ hx_nn]
    have hN1 : 1 ≤ ⌊Real.log x / Real.log 2⌋₊ := by
      rw [Nat.one_le_floor_iff, le_div_iff₀ (Real.log_pos one_lt_two), one_mul]
      exact Real.log_le_log zero_lt_two hx
    have hI : Finset.Icc 2 ⌊Real.log x / Real.log 2⌋₊ =
        Finset.Ioc 1 ⌊Real.log x / Real.log 2⌋₊ := Finset.Icc_add_one_left_eq_Ioc 1 _
    rw [← Finset.add_sum_Ioc_eq_sum_Icc hN1, hI]
    have hk1 : ∑ p ∈ (Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / (1 : ℕ))⌋₊).filter Nat.Prime,
        (if (p ^ 1).Prime then 0 else Λ (p ^ 1) / ((p ^ 1 : ℕ) : ℝ)) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        rw [pow_one, ite_eq_left (Finset.mem_filter.mp hp).2]
    rw [hk1, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := by rw [Finset.mem_Ioc] at hk; omega
    rw [← Nat.primesLE_eq_filter_Ioc_zero]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primesLE hp
    have hnot : ¬ (p ^ k).Prime := fun hpk ↦ by
      have heq : p ^ k = p := by
        rcases (hpk.eq_one_or_self_of_dvd p (dvd_pow_self p (by omega))) with h1 | hself
        · exact absurd h1 hpp.ne_one
        · exact hself.symm
      have hgt : p ^ 1 < p ^ k := Nat.pow_lt_pow_right hpp.one_lt (by omega)
      rw [pow_one, heq] at hgt
      exact lt_irrefl p hgt
    rw [ite_eq_right hnot, Nat.cast_pow, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hpp]
  rw [hsplit]
  have hlog_le_sqrt (p : ℕ) (hp : p.Prime) : Real.log (p : ℝ) ≤ 2 * Real.sqrt p := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hsq_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    have h1 : Real.log (Real.sqrt p) ≤ Real.sqrt p :=
      (Real.log_le_sub_one_of_pos hsq_pos).trans (by linarith)
    have h2 : Real.log (p : ℝ) = 2 * Real.log (Real.sqrt p) := by
      calc Real.log (p : ℝ) = Real.log (Real.sqrt p * Real.sqrt p) := by
            rw [Real.mul_self_sqrt hp_pos.le]
        _ = Real.log (Real.sqrt p) + Real.log (Real.sqrt p) := Real.log_mul hsq_pos.ne' hsq_pos.ne'
        _ = 2 * Real.log (Real.sqrt p) := by ring
    linarith
  have hterm_le (k p : ℕ) (hk : 2 ≤ k) (hp : p.Prime) :
      Real.log (p : ℝ) / (p : ℝ) ^ k ≤
        2 * (1 / 2 : ℝ) ^ (k - 2) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    have hpow_ge : (p : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2) ≤ (p : ℝ) ^ k := by
      calc (p : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2) ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ (k - 2) := by gcongr
        _ = (p : ℝ) ^ (2 + (k - 2)) := (pow_add _ _ _).symm
        _ = (p : ℝ) ^ k := by congr 1; omega
    have hsq_eq : Real.sqrt p / (p : ℝ) ^ 2 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_sub hp_pos]
      congr 1; norm_num
    calc Real.log (p : ℝ) / (p : ℝ) ^ k
        ≤ (2 * Real.sqrt p) / ((p : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2)) :=
          div_le_div₀ (by positivity) (hlog_le_sqrt p hp) (by positivity) hpow_ge
      _ = 2 * ((2 : ℝ) ^ (k - 2))⁻¹ * (Real.sqrt p / (p : ℝ) ^ 2) := by ring
      _ = 2 * (1 / 2 : ℝ) ^ (k - 2) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [hsq_eq, one_div, inv_pow]
  have hinner (k : ℕ) (hk : 2 ≤ k) :
      (∑ p ∈ Nat.primesLE ⌊x ^ ((1 : ℝ) / k)⌋₊, Real.log (p : ℝ) / (p : ℝ) ^ k) ≤
        2 * (1 / 2 : ℝ) ^ (k - 2) * S_rpow := by
    calc (∑ p ∈ Nat.primesLE ⌊x ^ ((1 : ℝ) / k)⌋₊, Real.log (p : ℝ) / (p : ℝ) ^ k)
        ≤ ∑ p ∈ Nat.primesLE ⌊x ^ ((1 : ℝ) / k)⌋₊,
            2 * (1 / 2 : ℝ) ^ (k - 2) * (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Finset.sum_le_sum fun p hp ↦ hterm_le k p hk (Nat.prime_of_mem_primesLE hp)
      _ = 2 * (1 / 2 : ℝ) ^ (k - 2) *
            ∑ p ∈ Nat.primesLE ⌊x ^ ((1 : ℝ) / k)⌋₊, (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * (1 / 2 : ℝ) ^ (k - 2) * S_rpow := by
          gcongr; exact hsum_rpow.sum_le_tsum _ (fun _ _ ↦ by positivity)
  set N : ℕ := ⌊Real.log x / Real.log 2⌋₊
  have hgeom_sum : ∑ k ∈ Finset.Icc 2 N, (1 / 2 : ℝ) ^ (k - 2) ≤ 2 := by
    have hsub : Finset.Icc 2 N ⊆ (Finset.range N).image (· + 2) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      exact Finset.mem_image.mpr ⟨k - 2, Finset.mem_range.mpr (by omega), by omega⟩
    calc ∑ k ∈ Finset.Icc 2 N, (1 / 2 : ℝ) ^ (k - 2)
        ≤ ∑ k ∈ (Finset.range N).image (· + 2), (1 / 2 : ℝ) ^ (k - 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ = ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by
          rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
          exact Finset.sum_congr rfl fun j _ ↦ by simp
      _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j := hgeom.sum_le_tsum _ (fun _ _ ↦ by positivity)
      _ = 2 := by rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
  calc ∑ k ∈ Finset.Icc 2 N,
          ∑ p ∈ Nat.primesLE ⌊x ^ ((1 : ℝ) / k)⌋₊, Real.log (p : ℝ) / (p : ℝ) ^ k
      ≤ ∑ k ∈ Finset.Icc 2 N, 2 * (1 / 2 : ℝ) ^ (k - 2) * S_rpow :=
        Finset.sum_le_sum fun k hk ↦ hinner k (Finset.mem_Icc.mp hk).1
    _ = (2 * S_rpow) * ∑ k ∈ Finset.Icc 2 N, (1 / 2 : ℝ) ^ (k - 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ (2 * S_rpow) * 2 := mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
    _ = K_pow := by dsimp only [K_pow]; ring

/-- Quantitative Mertens-type bound for `∑_{m ≤ x} f(m) Λ(m) / m` on `x ≥ 1`. -/
theorem exists_abs_sum_Icc_mul_vonMangoldt_div_sub_le
    {f : ArithmeticFunction ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ 1)
    {ξ r : ℝ} (hξ : 0 < ξ)
    (hprime : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) - ξ * (x / Real.log x)| ≤ C * (x / Real.log x ^ r)) :
    ∃ C₄ > 0, ∀ x : ℝ, 1 ≤ x →
      |(∑ m ∈ Finset.Icc 1 ⌊x⌋₊, f m * ArithmeticFunction.vonMangoldt m / (m : ℝ)) -
          ξ * Real.log x| ≤
        C₄ * (Real.log x + 2) ^ (2 - min r (3 / 2)) := by
  obtain ⟨C₃, hC₃_pos, hprime_log⟩ := exists_abs_sum_primesLE_sub_mul_log_div_le hξ hprime
  obtain ⟨K_pow, hK_pos, hpp⟩ := exists_higher_prime_power_div_bound
  set r' : ℝ := min r (3 / 2)
  have hr'_le : r' ≤ 3 / 2 := min_le_right _ _
  have h2r'_pos : 0 < 2 - r' := by linarith
  set C₄ : ℝ := max (ξ * Real.log 2) (C₃ + K_pow + 7 * ξ)
  have hC₄_pos : 0 < C₄ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C₄, hC₄_pos, fun x hx ↦ ?_⟩
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hbase_ge1 : (1 : ℝ) ≤ (Real.log x + 2) ^ (2 - r') :=
    Real.one_le_rpow (by linarith) h2r'_pos.le
  rcases lt_or_ge x 2 with hx2 | hx2
  · have hfl : ⌊x⌋₊ = 1 :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by exact_mod_cast hx, by norm_num; exact hx2⟩
    rw [hfl, Finset.Icc_self, Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_one,
      mul_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hξ.le hlogx_nn)]
    have hlog_le : Real.log x ≤ Real.log 2 := Real.log_le_log (by linarith) hx2.le
    calc ξ * Real.log x ≤ ξ * Real.log 2 := mul_le_mul_of_nonneg_left hlog_le hξ.le
      _ ≤ C₄ := le_max_left _ _
      _ ≤ C₄ * (Real.log x + 2) ^ (2 - r') := le_mul_of_one_le_right hC₄_pos.le hbase_ge1
  · have hsplit : (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, f m * Λ m / (m : ℝ)) =
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, f p * Real.log (p : ℝ) / (p : ℝ)) +
          ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun m ↦ ¬ m.Prime), f m * Λ m / (m : ℝ) := by
      simpa only [div_mul_eq_mul_div] using
        sum_Icc_mul_vonMangoldt_split (fun m : ℕ ↦ f m / (m : ℝ)) x
    have hid : (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, f m * Λ m / (m : ℝ)) - ξ * Real.log x =
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) * Real.log (p : ℝ) / (p : ℝ)) +
          (∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun m ↦ ¬ m.Prime), f m * Λ m / (m : ℝ)) +
          ξ * ((∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x) := by
      rw [hsplit]
      have hsub : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) * Real.log (p : ℝ) / (p : ℝ) =
          (∑ p ∈ Nat.primesLE ⌊x⌋₊, f p * Real.log (p : ℝ) / (p : ℝ)) -
            ξ * ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      linarith
    have h1 : |∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) * Real.log (p : ℝ) / (p : ℝ)| ≤
        C₃ * (Real.log x + 2) ^ (2 - r') :=
      (hprime_log x hx2).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hlogx_nn (by linarith) h2r'_pos.le) hC₃_pos.le)
    have h2 : |∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun m ↦ ¬ m.Prime), f m * Λ m / (m : ℝ)| ≤
        K_pow * (Real.log x + 2) ^ (2 - r') := by
      have hnn : 0 ≤ ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun m ↦ ¬ m.Prime), f m * Λ m / (m : ℝ) :=
        Finset.sum_nonneg fun m _ ↦ div_nonneg (mul_nonneg (hf_nonneg m) vonMangoldt_nonneg)
          (Nat.cast_nonneg m)
      have hle : ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun m ↦ ¬ m.Prime), f m * Λ m / (m : ℝ) ≤
          ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun m ↦ ¬ m.Prime), Λ m / (m : ℝ) :=
        Finset.sum_le_sum fun m _ ↦ by
          simpa only [mul_div_assoc'] using
            mul_le_of_le_one_left (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg m)) (hf_le m)
      rw [abs_of_nonneg hnn]
      exact (hle.trans (hpp x hx2)).trans (le_mul_of_one_le_right hK_pos.le hbase_ge1)
    have h3 : |ξ * ((∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x)| ≤
        (7 * ξ) * (Real.log x + 2) ^ (2 - r') := by
      rw [abs_mul, abs_of_pos hξ]
      have hm := EulerProduct.abs_sum_primesLE_log_div_sub_log_le hx2
      calc ξ * |(∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x|
          ≤ ξ * 7 := mul_le_mul_of_nonneg_left hm hξ.le
        _ = 7 * ξ := by ring
        _ ≤ (7 * ξ) * (Real.log x + 2) ^ (2 - r') :=
            le_mul_of_one_le_right (by positivity) hbase_ge1
    rw [hid]
    calc |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) * Real.log (p : ℝ) / (p : ℝ)) +
            (∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun m ↦ ¬ m.Prime), f m * Λ m / (m : ℝ)) +
            ξ * ((∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x)|
        ≤ |∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p - ξ) * Real.log (p : ℝ) / (p : ℝ)| +
            |∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun m ↦ ¬ m.Prime), f m * Λ m / (m : ℝ)| +
            |ξ * ((∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (C₃ + K_pow + 7 * ξ) * (Real.log x + 2) ^ (2 - r') := by linarith
      _ ≤ C₄ * (Real.log x + 2) ^ (2 - r') := by gcongr; exact le_max_right _ _

end ArithmeticFunction
