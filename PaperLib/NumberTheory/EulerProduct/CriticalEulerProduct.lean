module

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import PaperLib.NumberTheory.LSeries.Conditional
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.Chebyshev
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import TauCeti.NumberTheory.LSeries.DirichletEulerLog
import TauCeti.NumberTheory.SumPrimePow
import TauCeti.Order.Filter.AtTopBot

/-!
# Satake-Parameterized Partial Euler Products, Central Tails, and Conrad's Identity

This module develops the analytic theory of Satake-parameterized partial Euler products for
`Re s > 0` and on `Re s ≥ 1 / 2`, following Conrad (2005) and Sheth (2025):
* prime-power Satake coefficient sums `EulerProduct.satakeCoeffSum`, truncated Euler products
  `EulerProduct.partialEulerProd`, and logarithmic partial Euler products
  `EulerProduct.partialEulerLog` with `partialEulerProd_eq_exp_partialEulerLog`;
* complex differentiation of `partialEulerLog` and exact prime-power splittings into the von
  Mangoldt prime-power sum, `EulerProduct.secondMomentTail` (`√x < p ≤ x`), and
  `EulerProduct.higherPowerEulerTail` (`k ≥ 3`), with the uniform `O(x ^ (-(1 / 6)))` bound
  `norm_higherPowerEulerTail_le_inv_rpow`;
* shift-to-center estimates along `s = 1 / 2 + 1 / x` for `partialEulerLog` and `secondMomentTail`;
* the bridge from central Euler-logarithm asymptotics to Satake `1 / √p` sums, and Conrad's
  unconditional identity `L₀ = √2 * L(1 / 2, χ)` for quadratic Dirichlet characters.

## Main declarations

- `EulerProduct.satakeCoeffSum`, `EulerProduct.partialEulerProd`, `EulerProduct.partialEulerLog`
- `EulerProduct.partialEulerProd_eq_exp_partialEulerLog`, `EulerProduct.hasDerivAt_partialEulerLog`
- `EulerProduct.secondMomentTail`, `EulerProduct.higherPowerEulerTail`,
  `EulerProduct.neg_sum_primesLE_log_mul_div_sub_eq`,
  `EulerProduct.partialEulerLog_eq_sum_add_secondMomentTail_add_higherPowerEulerTail`
- `EulerProduct.norm_higherPowerEulerTail_le_inv_rpow`,
  `EulerProduct.exists_norm_higherPowerEulerTail_le`
- `EulerProduct.tendsto_partialEulerLog_shift_half_inv_sub_half`,
  `EulerProduct.tendsto_secondMomentTail_half_of_mertens`,
  `EulerProduct.tendsto_secondMomentTail_shift_half_inv_of_mertens`
- `EulerProduct.tendsto_satake_sum_sqrt_of_partialEulerLog`,
  `EulerProduct.tendsto_prod_primesLE_quadraticChar_half_eq`
-/

@[expose] public section

open Filter Finset Complex
open scoped ArithmeticFunction Topology

namespace EulerProduct

/-! ### Satake Prime-Power Coefficients, Partial Euler Products, and Logarithms -/

section SatakeDefinitions

/-- The `m`-th prime-power Satake coefficient sum `a_α(m)`: equal to `∑ j : Fin n, α p j ^ k` when
`m = p ^ k` is a prime power (`p = m.minFac`, `k = m.factorization p`), and `0` otherwise. -/
noncomputable def satakeCoeffSum {n : ℕ} (α : ℕ → Fin n → ℂ) (m : ℕ) : ℂ :=
  have := Classical.propDecidable (IsPrimePow m)
  if IsPrimePow m then ∑ j : Fin n, α m.minFac j ^ (m.factorization m.minFac) else 0

/-- Function-level defining equation for `EulerProduct.satakeCoeffSum`. -/
lemma satakeCoeffSum_def {n : ℕ} (α : ℕ → Fin n → ℂ) (m : ℕ) :
    satakeCoeffSum α m =
      have := Classical.propDecidable (IsPrimePow m)
      if IsPrimePow m then ∑ j : Fin n, α m.minFac j ^ (m.factorization m.minFac) else 0 := rfl

/-- Evaluation of `EulerProduct.satakeCoeffSum` off prime powers: `satakeCoeffSum α m = 0`. -/
@[simp] lemma satakeCoeffSum_of_not_isPrimePow {n : ℕ} (α : ℕ → Fin n → ℂ) {m : ℕ}
    (hm : ¬ IsPrimePow m) : satakeCoeffSum α m = 0 := by
  classical rw [satakeCoeffSum_def]; exact ite_eq_right hm

/-- Evaluation of `EulerProduct.satakeCoeffSum` at `0`. -/
@[simp] lemma satakeCoeffSum_zero {n : ℕ} (α : ℕ → Fin n → ℂ) : satakeCoeffSum α 0 = 0 :=
  satakeCoeffSum_of_not_isPrimePow α not_isPrimePow_zero

/-- Evaluation of `EulerProduct.satakeCoeffSum` at `1`. -/
@[simp] lemma satakeCoeffSum_one {n : ℕ} (α : ℕ → Fin n → ℂ) : satakeCoeffSum α 1 = 0 :=
  satakeCoeffSum_of_not_isPrimePow α not_isPrimePow_one

/-- Evaluation of `EulerProduct.satakeCoeffSum` at a prime power `p ^ k` with `k ≠ 0`. -/
@[simp] lemma satakeCoeffSum_prime_pow {n : ℕ} (α : ℕ → Fin n → ℂ) {p k : ℕ}
    (hp : p.Prime) (hk : k ≠ 0) :
    satakeCoeffSum α (p ^ k) = ∑ j : Fin n, α p j ^ k := by
  classical rw [satakeCoeffSum_def, ite_eq_left (hp.isPrimePow.pow hk), hp.pow_minFac hk,
    hp.factorization_pow, Finsupp.single_eq_same]

/-- Evaluation of `EulerProduct.satakeCoeffSum` at a prime `p`. -/
@[simp] lemma satakeCoeffSum_prime {n : ℕ} (α : ℕ → Fin n → ℂ) {p : ℕ} (hp : p.Prime) :
    satakeCoeffSum α p = ∑ j : Fin n, α p j := by
  simpa using satakeCoeffSum_prime_pow α hp one_ne_zero

/-- The truncated Satake Euler product
`∏ p ∈ Nat.primesLE ⌊x⌋₊, (∏ j : Fin n, (1 - α p j * p ^ (-s)))⁻¹`. -/
noncomputable def partialEulerProd {n : ℕ} (α : ℕ → Fin n → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  ∏ p ∈ Nat.primesLE ⌊x⌋₊, (∏ j : Fin n, (1 - α p j * (p : ℂ) ^ (-s)))⁻¹

/-- Defining equation for `EulerProduct.partialEulerProd`. -/
lemma partialEulerProd_def {n : ℕ} (α : ℕ → Fin n → ℂ) (x : ℝ) (s : ℂ) :
    partialEulerProd α x s =
      ∏ p ∈ Nat.primesLE ⌊x⌋₊, (∏ j : Fin n, (1 - α p j * (p : ℂ) ^ (-s)))⁻¹ := rfl

/-- The truncated Satake Euler logarithm
`∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ j : Fin n, -Complex.log (1 - α p j * p ^ (-s))`. -/
noncomputable def partialEulerLog {n : ℕ} (α : ℕ → Fin n → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ j : Fin n, -Complex.log (1 - α p j * (p : ℂ) ^ (-s))

/-- Defining equation for `EulerProduct.partialEulerLog`. -/
lemma partialEulerLog_def {n : ℕ} (α : ℕ → Fin n → ℂ) (x : ℝ) (s : ℂ) :
    partialEulerLog α x s =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ j : Fin n, -Complex.log (1 - α p j * (p : ℂ) ^ (-s)) := rfl

private lemma primesLE_floor_eq_empty_of_lt_two {x : ℝ} (hx : x < 2) :
    Nat.primesLE ⌊x⌋₊ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
  have hp2 := Nat.two_le_of_mem_primesLE hp
  have hle := Nat.le_of_mem_primesLE hp
  by_cases hx0 : 0 ≤ x
  · have hlt : ⌊x⌋₊ < 2 := (Nat.floor_lt hx0).mpr (by exact_mod_cast hx); omega
  · rw [Nat.floor_of_nonpos (le_of_not_ge hx0)] at hle; omega

/-- Below `x = 2`, there are no primes at most `⌊x⌋₊`, so `partialEulerProd α x s = 1`. -/
@[simp] lemma partialEulerProd_of_lt_two {n : ℕ} (α : ℕ → Fin n → ℂ) {x : ℝ} (hx : x < 2) (s : ℂ) :
    partialEulerProd α x s = 1 := by
  rw [partialEulerProd_def, primesLE_floor_eq_empty_of_lt_two hx, prod_empty]

/-- Below `x = 2`, there are no primes at most `⌊x⌋₊`, so `partialEulerLog α x s = 0`. -/
@[simp] lemma partialEulerLog_of_lt_two {n : ℕ} (α : ℕ → Fin n → ℂ) {x : ℝ} (hx : x < 2) (s : ℂ) :
    partialEulerLog α x s = 0 := by
  rw [partialEulerLog_def, primesLE_floor_eq_empty_of_lt_two hx, sum_empty]

/-- At degree `n = 0`, `partialEulerProd α x s = 1`. -/
@[simp] lemma partialEulerProd_zero_deg (α : ℕ → Fin 0 → ℂ) (x : ℝ) (s : ℂ) :
    partialEulerProd α x s = 1 := by simp [partialEulerProd_def]

/-- At degree `n = 0`, `partialEulerLog α x s = 0`. -/
@[simp] lemma partialEulerLog_zero_deg (α : ℕ → Fin 0 → ℂ) (x : ℝ) (s : ℂ) :
    partialEulerLog α x s = 0 := by simp [partialEulerLog_def]

private lemma norm_satake_mul_cpow_le_rpow {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : ‖w‖ ≤ 1)
    (s : ℂ) : ‖w * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-s.re) := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
  exact mul_le_of_le_one_left (by positivity) hw

private lemma norm_satake_mul_cpow_lt_one {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : ‖w‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) : ‖w * (p : ℂ) ^ (-s)‖ < 1 :=
  (norm_satake_mul_cpow_le_rpow hp hw s).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hs))

private lemma one_sub_satake_mul_cpow_mem_slitPlane {p : ℕ} (hp : p.Prime) {w : ℂ}
    (hw : ‖w‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    1 - w * (p : ℂ) ^ (-s) ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]; refine Complex.mem_slitPlane_of_norm_lt_one ?_
  rw [norm_neg]; exact norm_satake_mul_cpow_lt_one hp hw hs

private lemma one_sub_satake_mul_cpow_ne_zero {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : ‖w‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) : 1 - w * (p : ℂ) ^ (-s) ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_satake_mul_cpow_mem_slitPlane hp hw hs)

/-- Whenever `‖α p j‖ ≤ 1` for every prime `p` and `0 < s.re` (in particular for `1 / 2 ≤ s.re`),
the partial Euler product `partialEulerProd α x s` is nonzero. -/
theorem partialEulerProd_ne_zero {n : ℕ} {α : ℕ → Fin n → ℂ}
    (hα : ∀ p j, p.Prime → ‖α p j‖ ≤ 1) (x : ℝ) {s : ℂ} (hs : 0 < s.re) :
    partialEulerProd α x s ≠ 0 := by
  rw [partialEulerProd_def]
  refine prod_ne_zero_iff.mpr fun p hp ↦ inv_ne_zero (prod_ne_zero_iff.mpr fun j _ ↦ ?_)
  have hpp := Nat.prime_of_mem_primesLE hp
  exact one_sub_satake_mul_cpow_ne_zero hpp (hα p j hpp) hs

/-- Whenever `‖α p j‖ ≤ 1` for every prime `p` and `0 < s.re` (in particular for `1 / 2 ≤ s.re`),
`partialEulerProd α x s = Complex.exp (partialEulerLog α x s)`. -/
theorem partialEulerProd_eq_exp_partialEulerLog {n : ℕ} {α : ℕ → Fin n → ℂ}
    (hα : ∀ p j, p.Prime → ‖α p j‖ ≤ 1) (x : ℝ) {s : ℂ} (hs : 0 < s.re) :
    partialEulerProd α x s = Complex.exp (partialEulerLog α x s) := by
  rw [partialEulerLog_def, Complex.exp_sum, partialEulerProd_def]
  refine prod_congr rfl fun p hp ↦ ?_; have hpp := Nat.prime_of_mem_primesLE hp
  rw [Complex.exp_sum, ← prod_inv_distrib]; refine prod_congr rfl fun j _ ↦ ?_
  rw [Complex.exp_neg, Complex.exp_log (one_sub_satake_mul_cpow_ne_zero hpp (hα p j hpp) hs)]

end SatakeDefinitions

/-! ### Logarithmic Derivative, Prime-Power Splitting, and Higher-Power Tail Bound -/

section LogDerivAndSplitting

private lemma hasDerivAt_neg_log_one_sub_mul_cpow {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : ‖w‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (fun z : ℂ ↦ -Complex.log (1 - w * (p : ℂ) ^ (-z)))
      (-((Real.log p : ℂ) * w / ((p : ℂ) ^ s - w))) s := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcpow : HasDerivAt (fun z : ℂ ↦ (p : ℂ) ^ (-z))
      ((p : ℂ) ^ (-s) * Complex.log (p : ℂ) * (-1)) s :=
    (hasDerivAt_id s).neg.const_cpow (Or.inl hp0)
  have hsub : HasDerivAt (fun z : ℂ ↦ 1 - w * (p : ℂ) ^ (-z))
      (-(w * ((p : ℂ) ^ (-s) * Complex.log (p : ℂ) * (-1)))) s := by
    simpa only [zero_sub] using (hasDerivAt_const s (1 : ℂ)).fun_sub (hcpow.const_mul w)
  refine (hsub.clog (one_sub_satake_mul_cpow_mem_slitPlane hp hw hs)).neg.congr_deriv ?_
  have hps0 : (p : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hp0)
  have hsub0 : 1 - w * (p : ℂ) ^ (-s) ≠ 0 := one_sub_satake_mul_cpow_ne_zero hp hw hs
  have hdiff0 : (p : ℂ) ^ s - w ≠ 0 := fun h ↦ hsub0 <| by
    rw [← sub_eq_zero.mp h, Complex.cpow_neg, mul_inv_cancel₀ hps0, sub_self]
  rw [Complex.natCast_log, Complex.cpow_neg]; field_simp

/-- Complex derivative of `s ↦ partialEulerLog α x s` on the half-plane `0 < s.re` (in
particular on `1 / 2 ≤ s.re`) when `∀ p j, p.Prime → ‖α p j‖ ≤ 1`. -/
theorem hasDerivAt_partialEulerLog {n : ℕ} {α : ℕ → Fin n → ℂ}
    (hα : ∀ p j, p.Prime → ‖α p j‖ ≤ 1) (x : ℝ) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (fun z : ℂ ↦ partialEulerLog α x z)
      (-∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ j : Fin n, (Real.log p : ℂ) * α p j / ((p : ℂ) ^ s - α p j))
      s := by
  have hsum : HasDerivAt (fun z : ℂ ↦ partialEulerLog α x z)
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ j : Fin n,
        -((Real.log p : ℂ) * α p j / ((p : ℂ) ^ s - α p j))) s :=
    HasDerivAt.fun_sum fun p hp ↦ HasDerivAt.fun_sum fun j _ ↦
      hasDerivAt_neg_log_one_sub_mul_cpow (Nat.prime_of_mem_primesLE hp)
        (hα p j (Nat.prime_of_mem_primesLE hp)) hs
  simpa only [Finset.sum_neg_distrib] using hsum

/-- The second-moment tail
`U_s(x) = ∑_{√x < p ≤ x} (∑ j : Fin n, α p j ^ 2) / (2 * p ^ (2 * s))`. -/
noncomputable def secondMomentTail {n : ℕ} (α : ℕ → Fin n → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)),
    (∑ j : Fin n, α p j ^ 2) / (2 * (p : ℂ) ^ (2 * s))

/-- Defining equation for `EulerProduct.secondMomentTail`. -/
lemma secondMomentTail_def {n : ℕ} (α : ℕ → Fin n → ℂ) (x : ℝ) (s : ℂ) :
    secondMomentTail α x s = ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)),
      (∑ j : Fin n, α p j ^ 2) / (2 * (p : ℂ) ^ (2 * s)) := rfl

/-- Below `x = 2`, `secondMomentTail α x s = 0`. -/
@[simp] lemma secondMomentTail_of_lt_two {n : ℕ} (α : ℕ → Fin n → ℂ) {x : ℝ} (hx : x < 2) (s : ℂ) :
    secondMomentTail α x s = 0 := by
  rw [secondMomentTail_def, primesLE_floor_eq_empty_of_lt_two hx, filter_empty, sum_empty]

/-- The higher-power Euler tail (exponent `k ≥ 3` and `p ^ k > x`) in `partialEulerLog α x s`,
written as the finite Taylor remainder at each prime `p ≤ x` beyond `max 2 (p.log ⌊x⌋₊)`. -/
noncomputable def higherPowerEulerTail {n : ℕ} (α : ℕ → Fin n → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ j : Fin n, (-Complex.log (1 - α p j * (p : ℂ) ^ (-s)) -
    ∑ k ∈ Finset.Icc 1 (max 2 (p.log ⌊x⌋₊)), (α p j * (p : ℂ) ^ (-s)) ^ k / k)

/-- Defining equation for `EulerProduct.higherPowerEulerTail`. -/
lemma higherPowerEulerTail_def {n : ℕ} (α : ℕ → Fin n → ℂ) (x : ℝ) (s : ℂ) :
    higherPowerEulerTail α x s = ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ j : Fin n,
      (-Complex.log (1 - α p j * (p : ℂ) ^ (-s)) -
        ∑ k ∈ Finset.Icc 1 (max 2 (p.log ⌊x⌋₊)), (α p j * (p : ℂ) ^ (-s)) ^ k / k) := rfl

/-- Below `x = 2`, `higherPowerEulerTail α x s = 0`. -/
@[simp] lemma higherPowerEulerTail_of_lt_two {n : ℕ} (α : ℕ → Fin n → ℂ) {x : ℝ} (hx : x < 2)
    (s : ℂ) : higherPowerEulerTail α x s = 0 := by
  rw [higherPowerEulerTail_def, primesLE_floor_eq_empty_of_lt_two hx, sum_empty]

private lemma pow_div_cpow_eq {p k : ℕ} (w s : ℂ) :
    (w * (p : ℂ) ^ (-s)) ^ k = w ^ k / (p : ℂ) ^ ((k : ℂ) * s) := by
  rw [mul_pow, ← Complex.cpow_nat_mul, show (k : ℂ) * (-s) = -((k : ℂ) * s) by ring,
    Complex.cpow_neg, div_eq_mul_inv]

private lemma log_lt_iff_rpow_inv_lt {x : ℝ} (hx : 0 ≤ x) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    p.log ⌊x⌋₊ < k ↔ x ^ (1 / (k : ℝ)) < (p : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h1 : p.log ⌊x⌋₊ < k ↔ ⌊x⌋₊ < p ^ k := by
    by_cases hfl : ⌊x⌋₊ = 0
    · rw [hfl, Nat.log_zero_right]; exact iff_of_true hk (Nat.pow_pos hp.pos)
    · exact Nat.log_lt_iff_lt_pow hp.one_lt hfl
  refine (h1.trans (Nat.floor_lt hx)).trans ?_
  rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k]
  constructor <;> intro hxp
  · have h := Real.rpow_lt_rpow hx hxp (one_div_pos.mpr hk_pos)
    rwa [← Real.rpow_mul hp0, mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h
  · have h := Real.rpow_lt_rpow (Real.rpow_nonneg hx _) hxp hk_pos
    rwa [← Real.rpow_mul hx, one_div_mul_cancel hk_pos.ne', Real.rpow_one] at h

private lemma log_lt_two_iff_sqrt_lt {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : p.Prime) :
    p.log ⌊x⌋₊ < 2 ↔ Real.sqrt x < (p : ℝ) := by
  simpa [Real.sqrt_eq_rpow] using log_lt_iff_rpow_inv_lt (k := 2) hx hp (by omega)

private lemma sum_Icc_floor_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) (g : ℕ → ℂ) (hg : g 1 = 0) :
    ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, g m = 0 := by
  refine sum_eq_zero fun m hm ↦ ?_
  have hm_le := (mem_Icc.mp hm).2; have hm1 := (mem_Icc.mp hm).1
  have hlt2 : m < 2 := by
    by_cases hx0 : 0 ≤ x
    · exact hm_le.trans_lt ((Nat.floor_lt hx0).mpr (by exact_mod_cast hx))
    · rw [Nat.floor_of_nonpos (le_of_not_ge hx0)] at hm_le; omega
  rw [show m = 1 by omega, hg]

private lemma sum_primesLE_max_two_split {x : ℝ} (hx : 0 ≤ x) (f : ℕ → ℕ → ℂ) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.Icc 1 (max 2 (p.log ⌊x⌋₊)), f p k =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.Icc 1 (p.log ⌊x⌋₊), f p k) +
        ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)), f p 2 := by
  rw [← sum_filter_add_sum_filter_not (Nat.primesLE ⌊x⌋₊) (fun p : ℕ ↦ Real.sqrt x < (p : ℝ))]
  have hleft : ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)),
        ∑ k ∈ Finset.Icc 1 (max 2 (p.log ⌊x⌋₊)), f p k =
      (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)),
          ∑ k ∈ Finset.Icc 1 (p.log ⌊x⌋₊), f p k) +
        ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)), f p 2 := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun p hp ↦ ?_
    have hmem := (mem_filter.mp hp).1
    have h1 := Nat.log_pos (Nat.one_lt_of_mem_primesLE hmem) (Nat.le_of_mem_primesLE hmem)
    have h2 := (log_lt_two_iff_sqrt_lt hx (Nat.prime_of_mem_primesLE hmem)).mpr (mem_filter.mp hp).2
    rw [show p.log ⌊x⌋₊ = 1 by omega]; simp [Finset.sum_Icc_succ_top]
  have hright : ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ Real.sqrt x < (p : ℝ)),
        ∑ k ∈ Finset.Icc 1 (max 2 (p.log ⌊x⌋₊)), f p k =
      ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ Real.sqrt x < (p : ℝ)),
        ∑ k ∈ Finset.Icc 1 (p.log ⌊x⌋₊), f p k :=
    sum_congr rfl fun p hp ↦ by
      have hpp := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
      rw [max_eq_right (not_lt.mp <| mt (log_lt_two_iff_sqrt_lt hx hpp).mp (mem_filter.mp hp).2)]
  rw [hleft, hright]
  linear_combination sum_filter_add_sum_filter_not (Nat.primesLE ⌊x⌋₊)
    (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)) (f := fun p ↦ ∑ k ∈ Finset.Icc 1 (p.log ⌊x⌋₊), f p k)

private lemma sum_Icc_satake_eq_sum_primesLE_sum_Icc_log {n : ℕ} (α : ℕ → Fin n → ℂ)
    (N : ℕ) (s : ℂ) (w : ℕ → ℂ) (hw : ∀ m, ¬ IsPrimePow m → w m = 0) :
    ∑ m ∈ Finset.Icc 1 N, w m * satakeCoeffSum α m * (m : ℂ) ^ (-s) =
      ∑ p ∈ Nat.primesLE N, ∑ k ∈ Finset.Icc 1 (p.log N),
        w (p ^ k) * (∑ j : Fin n, α p j ^ k) / (p : ℂ) ^ ((k : ℂ) * s) := by
  rw [Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log
    (f := fun m ↦ w m * satakeCoeffSum α m * (m : ℂ) ^ (-s))
    (fun m hm ↦ by simp [hw m hm, satakeCoeffSum_of_not_isPrimePow α hm]) N]
  refine sum_congr rfl fun p hp ↦ sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by rw [mem_Icc] at hk; omega
  rw [satakeCoeffSum_prime_pow α (Nat.prime_of_mem_primesLE hp) hk0, Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul, show (k : ℂ) * (-s) = -((k : ℂ) * s) by ring,
    Complex.cpow_neg, div_eq_mul_inv]

private lemma hasSum_higherPower_tail_deriv_fiber {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : ‖w‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) (K : ℕ) :
    HasSum (fun k : ℕ ↦ (Real.log p : ℂ) * w ^ (K + 1 + k) /
        (p : ℂ) ^ (((K + 1 + k : ℕ) : ℂ) * s))
      ((Real.log p : ℂ) * w / ((p : ℂ) ^ s - w) -
        ∑ k ∈ Finset.Icc 1 K, (Real.log p : ℂ) * w ^ k / (p : ℂ) ^ ((k : ℂ) * s)) := by
  let z : ℂ := w * (p : ℂ) ^ (-s)
  have hgeom := (hasSum_geometric_of_norm_lt_one (norm_satake_mul_cpow_lt_one hp hw hs)).mul_left
    ((Real.log p : ℂ) * z ^ (K + 1))
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hps0 : (p : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hp0)
  have h1z : 1 - z ≠ 0 := one_sub_satake_mul_cpow_ne_zero hp hw hs
  have hz_ne_one : z ≠ 1 := fun h ↦ h1z (by rw [h, sub_self])
  have hgeom_fin : ∑ k ∈ Finset.Icc 1 K, z ^ k = z * (1 - z ^ K) / (1 - z) := by
    have h1 : ∑ k ∈ Finset.Icc 1 K, z ^ k = ∑ k ∈ Finset.range (K + 1), z ^ k - 1 := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot K.succ_pos, pow_zero,
        Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]; ring
    rw [h1, geom_sum_eq hz_ne_one (K + 1), pow_succ']; field_simp [h1z]; ring
  have hpow_z : ∑ k ∈ Finset.Icc 1 K, (Real.log p : ℂ) * w ^ k / (p : ℂ) ^ ((k : ℂ) * s) =
      (Real.log p : ℂ) * ∑ k ∈ Finset.Icc 1 K, z ^ k := by
    rw [Finset.mul_sum]; refine sum_congr rfl fun k _ ↦ ?_; dsimp [z]; rw [pow_div_cpow_eq]; ring
  have hdiff0 : (p : ℂ) ^ s - w ≠ 0 := fun h ↦ h1z <| by
    dsimp [z]; rw [Complex.cpow_neg, ← sub_eq_zero.mp h, mul_inv_cancel₀ hps0, sub_self]
  have hz_frac : z / (1 - z) = w / ((p : ℂ) ^ s - w) := by
    dsimp [z]; rw [Complex.cpow_neg]; field_simp
  have hsum_eq : (Real.log p : ℂ) * z ^ (K + 1) * (1 - z)⁻¹ =
      (Real.log p : ℂ) * w / ((p : ℂ) ^ s - w) -
        ∑ k ∈ Finset.Icc 1 K, (Real.log p : ℂ) * w ^ k / (p : ℂ) ^ ((k : ℂ) * s) := by
    rw [hpow_z, hgeom_fin, mul_div_assoc (Real.log p : ℂ) w, ← hz_frac]; field_simp [h1z]; ring
  rw [← hsum_eq]; refine hgeom.congr_fun fun k ↦ ?_
  dsimp [z]; rw [mul_assoc (Real.log p : ℂ), ← pow_add, pow_div_cpow_eq]; ring

private lemma hasSum_higherPower_tail_log_fiber {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : ‖w‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) (K : ℕ) :
    HasSum (fun k : ℕ ↦ w ^ (K + 1 + k) /
        (((K + 1 + k : ℕ) : ℂ) * (p : ℂ) ^ (((K + 1 + k : ℕ) : ℂ) * s)))
      (-Complex.log (1 - w * (p : ℂ) ^ (-s)) -
        ∑ k ∈ Finset.Icc 1 K, (w * (p : ℂ) ^ (-s)) ^ k / k) := by
  have hsum_eq : ∑ k ∈ Finset.range K, (w * (p : ℂ) ^ (-s)) ^ (k + 1) / ((k : ℂ) + 1) =
      ∑ k ∈ Finset.Icc 1 K, (w * (p : ℂ) ^ (-s)) ^ k / k := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]; push_cast; ring
  have h := (hasSum_nat_add_iff' K).mpr (Complex.hasSum_taylorSeries_neg_log'
    (norm_satake_mul_cpow_lt_one hp hw hs))
  rw [hsum_eq] at h; refine h.congr_fun fun k ↦ ?_
  rw [show ((k + K : ℕ) : ℂ) + 1 = ((K + 1 + k : ℕ) : ℂ) by push_cast; ring,
    show k + K + 1 = K + 1 + k by omega, pow_div_cpow_eq]; ring

private lemma tsum_primesLE_filter_rpow_eq {x : ℝ} (hx : 0 ≤ x) (f : ℕ → ℕ → ℂ) (g : ℕ → ℂ)
    (hfib : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      HasSum (fun k : ℕ ↦ f p (max 2 (p.log ⌊x⌋₊) + 1 + k)) (g p)) :
    ∑' k : ℕ, ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter
        (fun p : ℕ ↦ x ^ (1 / ((k + 3 : ℕ) : ℝ)) < (p : ℝ)), f p (k + 3) =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, g p := by
  have hp_shifted (p : ℕ) (hp : p ∈ Nat.primesLE ⌊x⌋₊) :
      HasSum (fun k : ℕ ↦ if max 2 (p.log ⌊x⌋₊) + 1 ≤ k + 3 then f p (k + 3) else 0) (g p) := by
    let K₀ : ℕ := max 2 (p.log ⌊x⌋₊) - 2
    refine (hasSum_nat_add_iff' K₀).mp ?_
    have hzero : ∑ k ∈ range K₀,
        (if max 2 (p.log ⌊x⌋₊) + 1 ≤ k + 3 then f p (k + 3) else 0) = 0 :=
      sum_eq_zero fun k hk ↦ ite_eq_right (by rw [mem_range] at hk; omega)
    rw [hzero, sub_zero]; refine (hfib p hp).congr_fun fun k ↦ ?_
    rw [ite_eq_left (by omega), show k + K₀ + 3 = max 2 (p.log ⌊x⌋₊) + 1 + k by omega]
  have htot := hasSum_sum fun p hp ↦ hp_shifted p hp
  have htot_fun : (fun k : ℕ ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊,
        if max 2 (p.log ⌊x⌋₊) + 1 ≤ k + 3 then f p (k + 3) else 0) =
      fun k : ℕ ↦ ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter
        (fun p : ℕ ↦ x ^ (1 / ((k + 3 : ℕ) : ℝ)) < (p : ℝ)), f p (k + 3) := by
    ext k; rw [sum_filter]; refine sum_congr rfl fun p hp ↦ ?_; congr 1
    exact propext <| (by omega : max 2 (p.log ⌊x⌋₊) + 1 ≤ k + 3 ↔ p.log ⌊x⌋₊ < k + 3).trans
      (log_lt_iff_rpow_inv_lt hx (Nat.prime_of_mem_primesLE hp) (by omega))
  rw [htot_fun] at htot; exact htot.tsum_eq

/-- Exact prime-power splitting of the logarithmic derivative of `partialEulerLog α x s` for
`0 < s.re`: separating the truncated von Mangoldt sum
over `m ≤ x`, the `k = 2` sum over `√x < p ≤ x`, and the `k ≥ 3` sum over `x ^ (1 / k) < p ≤ x`. -/
theorem neg_sum_primesLE_log_mul_div_sub_eq {n : ℕ} {α : ℕ → Fin n → ℂ}
    (hα : ∀ p j, p.Prime → ‖α p j‖ ≤ 1) (x : ℝ) {s : ℂ} (hs : 0 < s.re) :
    (-∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ j : Fin n,
        (Real.log p : ℂ) * α p j / ((p : ℂ) ^ s - α p j)) =
      -(∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (Λ m : ℂ) * satakeCoeffSum α m * (m : ℂ) ^ (-s)) -
        (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)),
          (Real.log p : ℂ) * (∑ j : Fin n, α p j ^ 2) / (p : ℂ) ^ (2 * s)) -
        ∑' k : ℕ, ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter
          (fun p : ℕ ↦ x ^ (1 / ((k + 3 : ℕ) : ℝ)) < (p : ℝ)),
          (Real.log p : ℂ) * (∑ j : Fin n, α p j ^ (k + 3)) /
            (p : ℂ) ^ (((k + 3 : ℕ) : ℂ) * s) := by
  by_cases hx : x < 2
  · have hIcc := sum_Icc_floor_eq_zero_of_lt_two hx
      (fun m ↦ (Λ m : ℂ) * satakeCoeffSum α m * (m : ℂ) ^ (-s)) (by simp)
    simp [primesLE_floor_eq_empty_of_lt_two hx, hIcc]
  have hx0 : 0 ≤ x := by linarith [not_lt.mp hx]
  let f : ℕ → ℕ → ℂ :=
    fun p k ↦ (Real.log p : ℂ) * (∑ j : Fin n, α p j ^ k) / (p : ℂ) ^ ((k : ℂ) * s)
  have htsum := tsum_primesLE_filter_rpow_eq hx0 f
    (fun p ↦ (∑ j : Fin n, (Real.log p : ℂ) * α p j / ((p : ℂ) ^ s - α p j)) -
      ∑ k ∈ Finset.Icc 1 (max 2 (p.log ⌊x⌋₊)), f p k) fun p hp ↦ by
    have hpp := Nat.prime_of_mem_primesLE hp
    have hsum_j := hasSum_sum fun j (_ : j ∈ univ) ↦
      hasSum_higherPower_tail_deriv_fiber hpp (hα p j hpp) hs (max 2 (p.log ⌊x⌋₊))
    have hfun : (fun k : ℕ ↦ ∑ j : Fin n,
        (Real.log p : ℂ) * α p j ^ (max 2 (p.log ⌊x⌋₊) + 1 + k) /
          (p : ℂ) ^ (((max 2 (p.log ⌊x⌋₊) + 1 + k : ℕ) : ℂ) * s)) =
        fun k : ℕ ↦ f p (max 2 (p.log ⌊x⌋₊) + 1 + k) := by
      ext k; dsimp [f]; rw [Finset.mul_sum, Finset.sum_div]
    have hlim : (∑ j : Fin n, ((Real.log p : ℂ) * α p j / ((p : ℂ) ^ s - α p j) -
          ∑ k ∈ Finset.Icc 1 (max 2 (p.log ⌊x⌋₊)),
            (Real.log p : ℂ) * α p j ^ k / (p : ℂ) ^ ((k : ℂ) * s))) =
        (∑ j : Fin n, (Real.log p : ℂ) * α p j / ((p : ℂ) ^ s - α p j)) -
          ∑ k ∈ Finset.Icc 1 (max 2 (p.log ⌊x⌋₊)), f p k := by
      rw [sum_sub_distrib]; congr 1; rw [sum_comm]
      refine sum_congr rfl fun k _ ↦ ?_; dsimp [f]; rw [Finset.mul_sum, Finset.sum_div]
    rwa [hfun, hlim] at hsum_j
  rw [sum_sub_distrib, sum_primesLE_max_two_split hx0 f] at htsum
  have hfirst : (∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.Icc 1 (p.log ⌊x⌋₊), f p k) =
      ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (Λ m : ℂ) * satakeCoeffSum α m * (m : ℂ) ^ (-s) := by
    rw [sum_Icc_satake_eq_sum_primesLE_sum_Icc_log α ⌊x⌋₊ s (fun m ↦ (Λ m : ℂ))
      (fun m hm ↦ by rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hm, Complex.ofReal_zero])]
    refine sum_congr rfl fun p hp ↦ sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by rw [mem_Icc] at hk; omega
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
      ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)]
  have hsecond : (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)), f p 2) =
      ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)),
        (Real.log p : ℂ) * (∑ j : Fin n, α p j ^ 2) / (p : ℂ) ^ (2 * s) :=
    sum_congr rfl fun p _ ↦ by dsimp [f]
  rw [hfirst, hsecond] at htsum; dsimp only [f] at htsum; rw [htsum]; ring

/-- Exact prime-power splitting of `partialEulerLog α x s` into the truncated logarithmic-Euler
Dirichlet sum over `1 ≤ m ≤ ⌊x⌋₊`, `secondMomentTail α x s`, and `higherPowerEulerTail α x s`. -/
theorem partialEulerLog_eq_sum_add_secondMomentTail_add_higherPowerEulerTail
    {n : ℕ} (α : ℕ → Fin n → ℂ) (x : ℝ) (s : ℂ) :
    partialEulerLog α x s =
      (∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
          ((Λ m : ℂ) / (Real.log m : ℂ)) * satakeCoeffSum α m * (m : ℂ) ^ (-s)) +
        secondMomentTail α x s + higherPowerEulerTail α x s := by
  by_cases hx : x < 2
  · have hIcc := sum_Icc_floor_eq_zero_of_lt_two hx
      (fun m ↦ ((Λ m : ℂ) / (Real.log m : ℂ)) * satakeCoeffSum α m * (m : ℂ) ^ (-s)) (by simp)
    rw [partialEulerLog_of_lt_two _ hx, secondMomentTail_of_lt_two _ hx,
      higherPowerEulerTail_of_lt_two _ hx, hIcc, zero_add, zero_add]
  have hx0 : 0 ≤ x := by linarith [not_lt.mp hx]
  let f : ℕ → ℕ → ℂ := fun p k ↦ (∑ j : Fin n, α p j ^ k) / ((k : ℂ) * (p : ℂ) ^ ((k : ℂ) * s))
  have hlog_eq : partialEulerLog α x s =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.Icc 1 (max 2 (p.log ⌊x⌋₊)), f p k) +
        higherPowerEulerTail α x s := by
    rw [partialEulerLog_def, higherPowerEulerTail_def, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    have hsum : (∑ k ∈ Finset.Icc 1 (max 2 (p.log ⌊x⌋₊)), f p k) =
        ∑ j : Fin n, ∑ k ∈ Finset.Icc 1 (max 2 (p.log ⌊x⌋₊)), (α p j * (p : ℂ) ^ (-s)) ^ k / k := by
      rw [sum_comm]; refine sum_congr rfl fun k _ ↦ ?_
      dsimp [f]; simp only [Finset.sum_div, pow_div_cpow_eq, div_div, mul_comm (k : ℂ)]
    rw [hsum, ← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ by ring
  have hfirst : (∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.Icc 1 (p.log ⌊x⌋₊), f p k) =
      ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
        ((Λ m : ℂ) / (Real.log m : ℂ)) * satakeCoeffSum α m * (m : ℂ) ^ (-s) := by
    rw [sum_Icc_satake_eq_sum_primesLE_sum_Icc_log α ⌊x⌋₊ s
      (fun m ↦ (Λ m : ℂ) / (Real.log m : ℂ))
      (fun m hm ↦ by rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hm, Complex.ofReal_zero,
        zero_div])]
    refine sum_congr rfl fun p hp ↦ sum_congr rfl fun k hk ↦ ?_
    have hpp := Nat.prime_of_mem_primesLE hp
    have hk0 : k ≠ 0 := by rw [mem_Icc] at hk; omega
    have hlogp : (Real.log p : ℂ) ≠ 0 := mod_cast hpp.log_ne_zero
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
      ArithmeticFunction.vonMangoldt_apply_prime hpp, Nat.cast_pow, Real.log_pow,
      Complex.ofReal_mul, Complex.ofReal_natCast]; dsimp [f]; field_simp
  have hsecond :
      (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)), f p 2) =
        secondMomentTail α x s := sum_congr rfl fun p _ ↦ by dsimp [f]
  rw [hlog_eq, sum_primesLE_max_two_split hx0 f, hfirst, hsecond]

/-- Infinite-series representation of `higherPowerEulerTail α x s` for `0 < s.re` under
`‖α p j‖ ≤ 1`. -/
theorem higherPowerEulerTail_eq_tsum {n : ℕ} {α : ℕ → Fin n → ℂ}
    (hα : ∀ p j, p.Prime → ‖α p j‖ ≤ 1) (x : ℝ) {s : ℂ} (hs : 0 < s.re) :
    higherPowerEulerTail α x s =
      ∑' k : ℕ, ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter
          (fun p : ℕ ↦ x ^ (1 / ((k + 3 : ℕ) : ℝ)) < (p : ℝ)),
        (∑ j : Fin n, α p j ^ (k + 3)) /
          (((k + 3 : ℕ) : ℂ) * (p : ℂ) ^ (((k + 3 : ℕ) : ℂ) * s)) := by
  by_cases hx : x < 2
  · simp [hx, primesLE_floor_eq_empty_of_lt_two hx]
  have hx0 : 0 ≤ x := by linarith [not_lt.mp hx]
  let f : ℕ → ℕ → ℂ := fun p k ↦ (∑ j : Fin n, α p j ^ k) / ((k : ℂ) * (p : ℂ) ^ ((k : ℂ) * s))
  symm
  refine tsum_primesLE_filter_rpow_eq hx0 f
    (fun p ↦ ∑ j : Fin n, (-Complex.log (1 - α p j * (p : ℂ) ^ (-s)) -
      ∑ k ∈ Finset.Icc 1 (max 2 (p.log ⌊x⌋₊)), (α p j * (p : ℂ) ^ (-s)) ^ k / k)) fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primesLE hp
  have hsum_j := hasSum_sum fun j (_ : j ∈ univ) ↦
    hasSum_higherPower_tail_log_fiber hpp (hα p j hpp) hs (max 2 (p.log ⌊x⌋₊))
  refine hsum_j.congr_fun fun k ↦ ?_; dsimp [f]; simp only [Finset.sum_div]

private lemma inv_mul_sqrt_le_two_div_sqrt_sub {m : ℕ} (hm : 2 ≤ m) :
    1 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ 2 / Real.sqrt ((m : ℝ) - 1) - 2 / Real.sqrt (m : ℝ) := by
  set y : ℝ := (m : ℝ)
  have hy2 : (2 : ℝ) ≤ y := by dsimp [y]; exact_mod_cast hm
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y - 1 := by linarith
  have hkey : (2 * y + 1) * Real.sqrt (y - 1) ≤ 2 * y * Real.sqrt y := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hy1.le, Real.sq_sqrt hy0.le]; nlinarith
  have hrw : (2 / Real.sqrt (y - 1) - 2 / Real.sqrt y) - 1 / (y * Real.sqrt y) =
      (2 * y * Real.sqrt y - (2 * y + 1) * Real.sqrt (y - 1)) /
        (y * Real.sqrt y * Real.sqrt (y - 1)) := by
    have hsq0 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy0).ne'
    have hsq1 : Real.sqrt (y - 1) ≠ 0 := (Real.sqrt_pos.mpr hy1).ne'
    field_simp; ring
  linarith [show 0 ≤ (2 / Real.sqrt (y - 1) - 2 / Real.sqrt y) - 1 / (y * Real.sqrt y) from
    hrw ▸ div_nonneg (by linarith) (by positivity)]

private lemma sum_Ioc_inv_mul_sqrt_le {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ m ∈ Finset.Ioc M N, 1 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ 2 / Real.sqrt (M : ℝ) := by
  calc ∑ m ∈ Finset.Ioc M N, 1 / ((m : ℝ) * Real.sqrt (m : ℝ))
      ≤ ∑ m ∈ Finset.Ioc M N, (2 / Real.sqrt ((m : ℝ) - 1) - 2 / Real.sqrt (m : ℝ)) :=
        sum_le_sum fun m hm ↦ inv_mul_sqrt_le_two_div_sqrt_sub (by rw [mem_Ioc] at hm; omega)
    _ = 2 / Real.sqrt (M : ℝ) - 2 / Real.sqrt (N : ℝ) := by
        induction N, hMN using Nat.le_induction with
        | base => simp
        | succ k _ ih =>
          rw [sum_Ioc_succ_top ‹_›, ih, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; ring
    _ ≤ 2 / Real.sqrt (M : ℝ) := by linarith [show 0 ≤ 2 / Real.sqrt (N : ℝ) by positivity]

private lemma higherPower_local_bound {p K : ℕ} (hp : p.Prime) (hK : 2 ≤ K) {w : ℂ} (hw : ‖w‖ ≤ 1)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖-Complex.log (1 - w * (p : ℂ) ^ (-s)) -
        ∑ k ∈ Finset.Icc 1 K, (w * (p : ℂ) ^ (-s)) ^ k / k‖ ≤
      2 * (p : ℝ) ^ (-(((K + 1 : ℕ) : ℝ) / 2)) := by
  have hs0 : 0 < s.re := by linarith
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  let z : ℂ := w * (p : ℂ) ^ (-s)
  have hz_le : ‖z‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
    (norm_satake_mul_cpow_le_rpow hp hw s).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hsqrt2_gt : (4 / 3 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hinv_sqrt2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    rw [Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow]
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) hsqrt2_gt.le]
  have hz_le_two : ‖z‖ ≤ 3 / 4 :=
    hz_le.trans ((Real.rpow_le_rpow_of_nonpos two_pos hp2 (by norm_num)).trans hinv_sqrt2)
  have h1z : (1 - ‖z‖)⁻¹ ≤ 4 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hK3 : (3 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ K + 1)
  have hbd := Complex.norm_log_one_sub_inv_sub_sum_Icc_le K (by linarith : ‖z‖ < 1)
  rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi
    (one_sub_satake_mul_cpow_mem_slitPlane hp hw hs0))] at hbd
  have hpow_le : ‖z‖ ^ (K + 1) ≤ (p : ℝ) ^ (-(((K + 1 : ℕ) : ℝ) / 2)) := by
    calc ‖z‖ ^ (K + 1)
        ≤ ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (K + 1) := pow_le_pow_left₀ (norm_nonneg _) hz_le _
      _ = (p : ℝ) ^ (-(((K + 1 : ℕ) : ℝ) / 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; ring
  have hcoef : (1 - ‖z‖)⁻¹ / ((K + 1 : ℕ) : ℝ) ≤ 2 :=
    (div_le_div₀ (by norm_num) h1z (by norm_num) hK3).trans (by norm_num)
  refine hbd.trans ?_
  rw [show (K : ℝ) + 1 = ((K + 1 : ℕ) : ℝ) by push_cast; ring, mul_div_assoc]
  calc ‖z‖ ^ (K + 1) * ((1 - ‖z‖)⁻¹ / ((K + 1 : ℕ) : ℝ))
      ≤ (p : ℝ) ^ (-(((K + 1 : ℕ) : ℝ) / 2)) * 2 :=
        mul_le_mul hpow_le hcoef (div_nonneg (inv_nonneg.mpr (by linarith)) (by positivity))
          (by positivity)
    _ = 2 * (p : ℝ) ^ (-(((K + 1 : ℕ) : ℝ) / 2)) := by ring

private lemma sum_higherPower_small_log_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ p.log ⌊x⌋₊ ≤ 2),
        (p : ℝ) ^ (-(((max 2 (p.log ⌊x⌋₊) + 1 : ℕ) : ℝ) / 2)) ≤
      2 * Real.sqrt 2 / x ^ (1 / 6 : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hx13_gt1 : (1 : ℝ) < x ^ (1 / 3 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  let M : ℕ := ⌊x ^ (1 / 3 : ℝ)⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hx13_gt1.le)
  have hM_lower : x ^ (1 / 3 : ℝ) / 2 ≤ M := by
    have hM_real : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    linarith [Nat.lt_floor_add_one (x ^ (1 / 3 : ℝ))]
  let S₁ := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ p.log ⌊x⌋₊ ≤ 2)
  have hsub : S₁ ⊆ Finset.Ioc M ⌊x⌋₊ := fun p hp ↦ by
    rw [mem_filter] at hp; have hpp := Nat.prime_of_mem_primesLE hp.1
    have hlt3 : ⌊x⌋₊ < p ^ 3 :=
      (Nat.lt_pow_succ_log_self hpp.one_lt ⌊x⌋₊).trans_le (Nat.pow_le_pow_right hpp.pos (by omega))
    have hx_lt_p3 : x < (p : ℝ) ^ (3 : ℝ) := by exact_mod_cast (Nat.floor_lt hx0).mp hlt3
    have hx13_lt_p : x ^ (1 / 3 : ℝ) < (p : ℝ) := by
      have h := Real.rpow_lt_rpow hx0 hx_lt_p3 (by norm_num : (0 : ℝ) < 1 / 3)
      rwa [← Real.rpow_mul (Nat.cast_nonneg p), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
        Real.rpow_one] at h
    exact mem_Ioc.mpr ⟨by exact_mod_cast (Nat.floor_le (by positivity) :
      (M : ℝ) ≤ x ^ (1 / 3 : ℝ)).trans_lt hx13_lt_p, Nat.le_of_mem_primesLE hp.1⟩
  have hcongr : ∑ p ∈ S₁, (p : ℝ) ^ (-(((max 2 (p.log ⌊x⌋₊) + 1 : ℕ) : ℝ) / 2)) =
      ∑ p ∈ S₁, 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) :=
    sum_congr rfl fun p hp ↦ by
      have hp0 : (0 : ℝ) < p := by
        exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos
      rw [max_eq_left (mem_filter.mp hp).2,
        show -(((2 + 1 : ℕ) : ℝ) / 2) = -((1 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg hp0.le,
        Real.rpow_add hp0, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  have hMN : M ≤ ⌊x⌋₊ := Nat.le_floor ((Nat.floor_le (by positivity)).trans
    (Real.rpow_le_self_of_one_le (by linarith) (by norm_num)))
  have hsqrt_M : x ^ (1 / 6 : ℝ) / Real.sqrt 2 ≤ Real.sqrt (M : ℝ) := by
    have hx16 : Real.sqrt (x ^ (1 / 3 : ℝ)) = x ^ (1 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0]; norm_num
    rw [← hx16, ← Real.sqrt_div (by positivity : 0 ≤ x ^ (1 / 3 : ℝ)) 2]
    exact Real.sqrt_le_sqrt hM_lower
  rw [hcongr]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans
    ((sum_Ioc_inv_mul_sqrt_le hM1 hMN).trans ?_)
  exact (div_le_div_of_nonneg_left (by norm_num)
    (div_pos (Real.rpow_pos_of_pos hx_pos _) (Real.sqrt_pos.mpr two_pos)) hsqrt_M).trans_eq
    (div_div_eq_mul_div _ _ _)

private lemma sum_higherPower_large_log_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ p.log ⌊x⌋₊ ≤ 2),
        (p : ℝ) ^ (-(((max 2 (p.log ⌊x⌋₊) + 1 : ℕ) : ℝ) / 2)) ≤
      1 / x ^ (1 / 6 : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hfl2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  let M : ℕ := ⌊x ^ (1 / 3 : ℝ)⌋₊
  let S₂ := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ p.log ⌊x⌋₊ ≤ 2)
  have hsub : S₂ ⊆ Finset.Icc 1 M := fun p hp ↦ by
    rw [mem_filter] at hp; have hpp := Nat.prime_of_mem_primesLE hp.1
    have hp3_le : p ^ 3 ≤ ⌊x⌋₊ :=
      (Nat.pow_le_pow_right hpp.pos (by omega)).trans (Nat.pow_log_le_self p (by omega))
    have hp3_real : (p : ℝ) ^ (3 : ℝ) ≤ x :=
      (by norm_cast : (p : ℝ) ^ (3 : ℝ) = ((p ^ 3 : ℕ) : ℝ)).trans_le
        ((by exact_mod_cast hp3_le : ((p ^ 3 : ℕ) : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx0))
    have hp_le_x13 : (p : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hp3_real (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_mul (Nat.cast_nonneg p), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
        Real.rpow_one] at h
    exact mem_Icc.mpr ⟨hpp.pos, Nat.le_floor hp_le_x13⟩
  have hterm : ∀ p ∈ S₂,
      (p : ℝ) ^ (-(((max 2 (p.log ⌊x⌋₊) + 1 : ℕ) : ℝ) / 2)) ≤ x ^ (-(1 / 2 : ℝ)) := fun p hp ↦ by
    rw [mem_filter] at hp; have hpp := Nat.prime_of_mem_primesLE hp.1
    have hx_le_pow : x ≤ (p : ℝ) ^ (p.log ⌊x⌋₊ + 1) :=
      (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast Nat.lt_pow_succ_log_self hpp.one_lt ⌊x⌋₊)
    rw [max_eq_right (by omega : 2 ≤ p.log ⌊x⌋₊)]
    calc (p : ℝ) ^ (-(((p.log ⌊x⌋₊ + 1 : ℕ) : ℝ) / 2))
        = ((p : ℝ) ^ (p.log ⌊x⌋₊ + 1)) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]; congr 1; ring
      _ ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hx_pos hx_le_pow (by norm_num)
  have hM_le : (M : ℝ) ≤ x ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hcard : (S₂.card : ℝ) ≤ x ^ (1 / 3 : ℝ) :=
    (by exact_mod_cast (card_le_card hsub).trans (by simp : (Finset.Icc 1 M).card ≤ M) :
      (S₂.card : ℝ) ≤ M).trans hM_le
  calc ∑ p ∈ S₂, (p : ℝ) ^ (-(((max 2 (p.log ⌊x⌋₊) + 1 : ℕ) : ℝ) / 2))
      ≤ ∑ _p ∈ S₂, x ^ (-(1 / 2 : ℝ)) := sum_le_sum hterm
    _ = (S₂.card : ℝ) * x ^ (-(1 / 2 : ℝ)) := by simp
    _ ≤ x ^ (1 / 3 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by gcongr
    _ = 1 / x ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_add hx_pos, show (1 / 3 : ℝ) + -(1 / 2 : ℝ) = -(1 / 6 : ℝ) by norm_num,
          Real.rpow_neg hx0, ← one_div]

/-- Uniform inverse `x ^ (1 / 6)` bound for `higherPowerEulerTail α x s` across all `2 ≤ x`,
all `1 / 2 ≤ s.re`, and all Satake parameters `α` bounded by `1` at primes. -/
theorem norm_higherPowerEulerTail_le_inv_rpow {n : ℕ} {α : ℕ → Fin n → ℂ}
    (hα : ∀ p j, p.Prime → ‖α p j‖ ≤ 1) {x : ℝ} (hx : 2 ≤ x) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖higherPowerEulerTail α x s‖ ≤ 2 * (n : ℝ) * (2 * Real.sqrt 2 + 1) / x ^ (1 / 6 : ℝ) := by
  have hsum_bd : ‖higherPowerEulerTail α x s‖ ≤
      2 * (n : ℝ) * ∑ p ∈ Nat.primesLE ⌊x⌋₊,
        (p : ℝ) ^ (-(((max 2 (p.log ⌊x⌋₊) + 1 : ℕ) : ℝ) / 2)) := by
    rw [higherPowerEulerTail_def, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p hp ↦ ?_)
    have hpp := Nat.prime_of_mem_primesLE hp
    calc ‖∑ j : Fin n, (-Complex.log (1 - α p j * (p : ℂ) ^ (-s)) -
            ∑ k ∈ Finset.Icc 1 (max 2 (p.log ⌊x⌋₊)), (α p j * (p : ℂ) ^ (-s)) ^ k / k)‖
        ≤ ∑ _j : Fin n, 2 * (p : ℝ) ^ (-(((max 2 (p.log ⌊x⌋₊) + 1 : ℕ) : ℝ) / 2)) :=
          (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦
            higherPower_local_bound hpp (le_max_left _ _) (hα p j hpp) hs)
      _ = 2 * (n : ℝ) * (p : ℝ) ^ (-(((max 2 (p.log ⌊x⌋₊) + 1 : ℕ) : ℝ) / 2)) := by simp; ring
  have hpart := sum_filter_add_sum_filter_not (Nat.primesLE ⌊x⌋₊) (fun p : ℕ ↦ p.log ⌊x⌋₊ ≤ 2)
    (f := fun p : ℕ ↦ (p : ℝ) ^ (-(((max 2 (p.log ⌊x⌋₊) + 1 : ℕ) : ℝ) / 2)))
  calc ‖higherPowerEulerTail α x s‖
      ≤ 2 * (n : ℝ) * (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ p.log ⌊x⌋₊ ≤ 2), _ +
          ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ p.log ⌊x⌋₊ ≤ 2), _) :=
        hsum_bd.trans_eq (by rw [hpart])
    _ ≤ 2 * (n : ℝ) * (2 * Real.sqrt 2 / x ^ (1 / 6 : ℝ) + 1 / x ^ (1 / 6 : ℝ)) := by
        gcongr; exacts [sum_higherPower_small_log_le hx, sum_higherPower_large_log_le hx]
    _ = 2 * (n : ℝ) * (2 * Real.sqrt 2 + 1) / x ^ (1 / 6 : ℝ) := by ring

/-- Weakened `O((log x) / x ^ (1 / 6))` corollary of `norm_higherPowerEulerTail_le_inv_rpow`:
for each degree `n`, there exists `C ≥ 0` (independent of `α`, `x`, `s`) such that for every `α`
bounded by `1` on primes, every `x ≥ 2`, and every `1 / 2 ≤ s.re`,
`‖higherPowerEulerTail α x s‖ ≤ C * (Real.log x / x ^ (1 / 6 : ℝ))`. -/
theorem exists_norm_higherPowerEulerTail_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℕ → Fin n → ℂ) (x : ℝ) (s : ℂ),
      (∀ p j, p.Prime → ‖α p j‖ ≤ 1) → 2 ≤ x → 1 / 2 ≤ s.re →
      ‖higherPowerEulerTail α x s‖ ≤ C * (Real.log x / x ^ (1 / 6 : ℝ)) := by
  let C : ℝ := 2 * (n : ℝ) * (2 * Real.sqrt 2 + 1) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C, by positivity, fun α x s hα hx hs ↦ ?_⟩
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  have hx16 : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  refine (norm_higherPowerEulerTail_le_inv_rpow hα hx hs).trans ?_
  calc 2 * (n : ℝ) * (2 * Real.sqrt 2 + 1) / x ^ (1 / 6 : ℝ)
      = C * (Real.log 2 / x ^ (1 / 6 : ℝ)) := by dsimp [C]; field_simp [hlog2.ne']
    _ ≤ C * (Real.log x / x ^ (1 / 6 : ℝ)) := by gcongr

end LogDerivAndSplitting

/-! ### Shift-to-Center Lemmas at `s = 1 / 2 + 1 / x` -/

section ShiftToCenter

private lemma sum_primesLE_log_div_sqrt_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / Real.sqrt (p : ℝ) ≤
      (2 * Real.log 4 * Real.sqrt 2 / (Real.sqrt 2 - 1)) * Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have hfl2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  let K : ℕ := Nat.log 2 ⌊x⌋₊
  have hsub : Nat.primesLE ⌊x⌋₊ = (Finset.range (K + 1)).biUnion
      fun m ↦ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Nat.log 2 p = m) := by
    ext p; simp only [mem_biUnion, mem_range, mem_filter]
    exact ⟨fun hp ↦ ⟨Nat.log 2 p,
      Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_of_mem_primesLE hp)), hp, rfl⟩,
      fun ⟨_, _, hp, _⟩ ↦ hp⟩
  have hdisj : ((Finset.range (K + 1) : Set ℕ)).PairwiseDisjoint
      (fun m ↦ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Nat.log 2 p = m)) :=
    fun i _ j _ hij ↦ Finset.disjoint_filter.mpr fun p _ hi hj ↦ hij (hi.symm.trans hj)
  have hsqrt_pow2 (m : ℕ) : Real.sqrt ((2 ^ m : ℕ) : ℝ) = (Real.sqrt 2) ^ m := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_mul two_pos.le, mul_comm]
  have hstep (m : ℕ) :
      ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Nat.log 2 p = m),
        Real.log (p : ℝ) / Real.sqrt (p : ℝ) ≤ 2 * Real.log 4 * (Real.sqrt 2) ^ m := by
    have hsqrt_m : 0 < Real.sqrt ((2 ^ m : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    calc ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Nat.log 2 p = m),
          Real.log (p : ℝ) / Real.sqrt (p : ℝ)
        ≤ ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Nat.log 2 p = m),
            Real.log (p : ℝ) / Real.sqrt ((2 ^ m : ℕ) : ℝ) := by
          refine sum_le_sum fun p hp ↦ ?_; have hmf := mem_filter.mp hp
          have h2m : 2 ^ m ≤ p :=
            hmf.2 ▸ Nat.pow_log_le_self 2 (Nat.prime_of_mem_primesLE hmf.1).ne_zero
          have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
          gcongr
      _ = (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Nat.log 2 p = m),
            Real.log (p : ℝ)) / Real.sqrt ((2 ^ m : ℕ) : ℝ) := (Finset.sum_div _ _ _).symm
      _ ≤ Chebyshev.theta ((2 ^ (m + 1) : ℕ) : ℝ) / Real.sqrt ((2 ^ m : ℕ) : ℝ) := by
          gcongr; rw [Chebyshev.theta_eq_sum_Icc, ← Nat.primesLE_eq_filter_Icc_zero]
          refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
            (fun p _ _ ↦ Real.log_natCast_nonneg p)
          have hmf := mem_filter.mp hp
          have hlt : p < 2 ^ (m + 1) := hmf.2 ▸ Nat.lt_pow_succ_log_self one_lt_two p
          rw [Nat.floor_natCast]
          exact Nat.mem_primesLE.mpr ⟨hlt.le, Nat.prime_of_mem_primesLE hmf.1⟩
      _ ≤ (Real.log 4 * ((2 ^ (m + 1) : ℕ) : ℝ)) / Real.sqrt ((2 ^ m : ℕ) : ℝ) := by
          gcongr; exact Chebyshev.theta_le_log4_mul_x (by positivity)
      _ = 2 * Real.log 4 * (Real.sqrt 2) ^ m := by
          have h2m : ((2 ^ m : ℕ) : ℝ) = ((Real.sqrt 2) ^ m) ^ 2 := by
            rw [← hsqrt_pow2 m, Real.sq_sqrt (by positivity)]
          rw [hsqrt_pow2 m, Nat.cast_pow, pow_succ, ← Nat.cast_pow, h2m]
          have hne : (Real.sqrt 2) ^ m ≠ 0 := pow_ne_zero m (Real.sqrt_ne_zero'.mpr two_pos)
          field_simp; ring
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hgeom : ∑ m ∈ Finset.range (K + 1), (Real.sqrt 2) ^ m ≤
      Real.sqrt 2 * Real.sqrt x / (Real.sqrt 2 - 1) := by
    rw [geom_sum_eq hsqrt2_gt1.ne']
    have hK_le : (Real.sqrt 2) ^ K ≤ Real.sqrt x := by
      rw [← hsqrt_pow2 K]
      exact Real.sqrt_le_sqrt
        ((by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : ((2 ^ K : ℕ) : ℝ) ≤ ⌊x⌋₊).trans
          (Nat.floor_le hx0))
    have hpow_le : (Real.sqrt 2) ^ (K + 1) ≤ Real.sqrt 2 * Real.sqrt x := by rw [pow_succ']; gcongr
    exact div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hsqrt2_gt1.le)
  calc ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / Real.sqrt (p : ℝ)
      = ∑ m ∈ Finset.range (K + 1),
          ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Nat.log 2 p = m),
            Real.log (p : ℝ) / Real.sqrt (p : ℝ) := by
        conv_lhs => rw [hsub, Finset.sum_biUnion hdisj]
    _ ≤ ∑ m ∈ Finset.range (K + 1), (2 * Real.log 4 * (Real.sqrt 2) ^ m) :=
        sum_le_sum fun m _ ↦ hstep m
    _ = 2 * Real.log 4 * ∑ m ∈ Finset.range (K + 1), (Real.sqrt 2) ^ m :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * Real.log 4 * (Real.sqrt 2 * Real.sqrt x / (Real.sqrt 2 - 1)) := by gcongr
    _ = (2 * Real.log 4 * Real.sqrt 2 / (Real.sqrt 2 - 1)) * Real.sqrt x := by ring

private lemma norm_neg_log_shift_half_inv_sub_le {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : ‖w‖ ≤ 1)
    {x : ℝ} (hx_pos : 0 < x) :
    ‖(-Complex.log (1 - w * (p : ℂ) ^ (-(1 / 2 + 1 / (x : ℂ))))) -
        (-Complex.log (1 - w * (p : ℂ) ^ (-(1 / 2 : ℂ))))‖ ≤
      (4 * Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * (1 / x) := by
  let g : ℝ → ℂ := fun t ↦ -Complex.log (1 - w * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ))))
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsqrt2_gt : (4 / 3 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / x),
      HasDerivWithinAt g (-((Real.log p : ℂ) * w / ((p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ)) - w)))
        (Set.Icc (0 : ℝ) (1 / x)) t := fun t ht ↦ by
    have hre : 0 < ((1 / 2 : ℂ) + (t : ℂ)).re := by
      simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self', ofReal_re]
      linarith [ht.1]
    have hadd : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ)) (0 + 1) t :=
      (hasDerivAt_const t (1 / 2 : ℂ)).add Complex.ofRealCLM.hasDerivAt
    exact (((hasDerivAt_neg_log_one_sub_mul_cpow hp hw hre).comp t hadd).congr_deriv
      (by rw [zero_add, mul_one])).hasDerivWithinAt
  have hnorm_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / x),
      ‖-((Real.log p : ℂ) * w / ((p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ)) - w))‖ ≤
        4 * Real.log (p : ℝ) / Real.sqrt (p : ℝ) := fun t ht ↦ by
    have hre : 1 / 2 ≤ ((1 / 2 : ℂ) + (t : ℂ)).re := by
      simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self', ofReal_re]
      linarith [ht.1]
    have hps_norm : Real.sqrt p ≤ ‖(p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ))‖ := by
      rw [Complex.norm_natCast_cpow_of_pos hp.pos, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) hre
    have hsub_norm : Real.sqrt p / 4 ≤ ‖(p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ)) - w‖ := by
      have hsq2 : Real.sqrt 2 ≤ Real.sqrt p := Real.sqrt_le_sqrt (by exact_mod_cast hp.two_le)
      linarith [norm_sub_norm_le ((p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ))) w]
    rw [norm_neg, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_natCast_nonneg p)]
    exact (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hw (Real.log_natCast_nonneg p)) (by positivity)
      hsub_norm).trans_eq (by ring)
  have hmvt := (convex_Icc (0 : ℝ) (1 / x)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv hnorm_deriv (Set.left_mem_Icc.mpr (by positivity))
    (Set.right_mem_Icc.mpr (by positivity))
  have hdiff_eq : g (1 / x) - g 0 =
      (-Complex.log (1 - w * (p : ℂ) ^ (-(1 / 2 + 1 / (x : ℂ))))) -
        (-Complex.log (1 - w * (p : ℂ) ^ (-(1 / 2 : ℂ)))) := by dsimp [g]; simp
  rw [hdiff_eq, sub_zero, Real.norm_of_nonneg (one_div_nonneg.mpr hx_pos.le)] at hmvt; exact hmvt

/-- **Shift-to-center lemma for `partialEulerLog`**: under `‖α p j‖ ≤ 1` on primes,
`partialEulerLog α x (1 / 2 + 1 / x) - partialEulerLog α x (1 / 2) → 0` as `x → ∞`. -/
theorem tendsto_partialEulerLog_shift_half_inv_sub_half {n : ℕ} {α : ℕ → Fin n → ℂ}
    (hα : ∀ p j, p.Prime → ‖α p j‖ ≤ 1) :
    Tendsto (fun x : ℝ ↦
      partialEulerLog α x (1 / 2 + 1 / (x : ℂ)) - partialEulerLog α x (1 / 2)) atTop (𝓝 0) := by
  let K : ℝ := 4 * (n : ℝ) * (2 * Real.log 4 * Real.sqrt 2 / (Real.sqrt 2 - 1))
  have hsqrt2_gt : (4 / 3 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hK_nonneg : 0 ≤ K := by
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hsub : 0 < Real.sqrt 2 - 1 := by linarith
    positivity
  have hbound : ∀ᶠ x : ℝ in atTop,
      ‖partialEulerLog α x (1 / 2 + 1 / (x : ℂ)) - partialEulerLog α x (1 / 2)‖ ≤
        K / Real.sqrt x := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    rw [partialEulerLog_def, partialEulerLog_def, ← sum_sub_distrib]
    calc ‖∑ p ∈ Nat.primesLE ⌊x⌋₊,
          (∑ j : Fin n, -Complex.log (1 - α p j * (p : ℂ) ^ (-(1 / 2 + 1 / (x : ℂ)))) -
            ∑ j : Fin n, -Complex.log (1 - α p j * (p : ℂ) ^ (-(1 / 2 : ℂ))))‖
        ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ _j : Fin n,
            (4 * Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * (1 / x) :=
          (norm_sum_le _ _).trans (sum_le_sum fun p hp ↦ by
            rw [← sum_sub_distrib]
            exact (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦
              norm_neg_log_shift_half_inv_sub_le (Nat.prime_of_mem_primesLE hp)
                (hα p j (Nat.prime_of_mem_primesLE hp)) hx_pos))
      _ = 4 * (n : ℝ) * (1 / x) *
            ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / Real.sqrt (p : ℝ) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Finset.mul_sum]; refine sum_congr rfl fun p _ ↦ ?_; ring
      _ ≤ 4 * (n : ℝ) * (1 / x) *
            ((2 * Real.log 4 * Real.sqrt 2 / (Real.sqrt 2 - 1)) * Real.sqrt x) := by
          gcongr; exact sum_primesLE_log_div_sqrt_le hx
      _ = K / Real.sqrt x := by
          have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
          have hdiv : (1 / x) * Real.sqrt x = 1 / Real.sqrt x := by
            field_simp; exact Real.sq_sqrt hx_pos.le
          dsimp [K]
          calc 4 * (n : ℝ) * (1 / x) *
                ((2 * Real.log 4 * Real.sqrt 2 / (Real.sqrt 2 - 1)) * Real.sqrt x)
              = 4 * (n : ℝ) * (2 * Real.log 4 * Real.sqrt 2 / (Real.sqrt 2 - 1)) *
                  ((1 / x) * Real.sqrt x) := by ring
            _ = K / Real.sqrt x := by rw [hdiv]; ring
  exact squeeze_zero_norm' hbound
    (by simpa using tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)

/-- **Second-moment Mertens shift at `s = 1 / 2`**: if
`∑ p ≤ x, (∑ j, α p j ^ 2) / p - (-R * log (log x) + M) → 0`, then
`secondMomentTail α x (1 / 2) → -R * Real.log (Real.sqrt 2)` as `x → ∞`. -/
theorem tendsto_secondMomentTail_half_of_mertens {n : ℕ} {α : ℕ → Fin n → ℂ} {R M : ℂ}
    (hmertens : Tendsto (fun x : ℝ ↦
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (∑ j : Fin n, α p j ^ 2) / (p : ℂ)) -
        (-R * (Real.log (Real.log x) : ℂ) + M)) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ secondMomentTail α x (1 / 2)) atTop
      (𝓝 (-R * (Real.log (Real.sqrt 2) : ℂ))) := by
  let S : ℝ → ℂ := fun x ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (∑ j : Fin n, α p j ^ 2) / (p : ℂ)
  have hdiff : Tendsto (fun x : ℝ ↦
      (S x - S (Real.sqrt x)) -
        (-R * ((Real.log (Real.log x) : ℂ) - (Real.log (Real.log (Real.sqrt x)) : ℂ))))
      atTop (𝓝 0) := by
    have h := hmertens.sub (hmertens.comp Real.tendsto_sqrt_atTop)
    rw [sub_zero] at h; exact h.congr fun x ↦ by dsimp [S]; ring
  have hconst : Tendsto (fun x : ℝ ↦
      (Real.log (Real.log x) : ℂ) - (Real.log (Real.log (Real.sqrt x)) : ℂ))
      atTop (𝓝 (2 * (Real.log (Real.sqrt 2) : ℂ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    conv_rhs =>
      rw [Real.sqrt_eq_rpow, Real.log_rpow (zero_lt_one.trans hx1),
        Real.log_mul (by norm_num) hlogx.ne']
    have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hsq2 : Real.log 2 = 2 * Real.log (Real.sqrt 2) := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow two_pos]; ring
    push_cast [h2, hsq2]; ring
  have hS_diff : Tendsto (fun x : ℝ ↦ S x - S (Real.sqrt x)) atTop
      (𝓝 (-R * (2 * (Real.log (Real.sqrt 2) : ℂ)))) := by
    have h := hdiff.add (hconst.const_mul (-R))
    rw [zero_add] at h; exact h.congr fun x ↦ by ring
  have hhalf : (fun x : ℝ ↦ secondMomentTail α x (1 / 2)) =ᶠ[atTop]
      fun x : ℝ ↦ (1 / 2 : ℂ) * (S x - S (Real.sqrt x)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hsqrt_le : Real.sqrt x ≤ x :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_mul_self (by linarith))
    have hsub_primes : Nat.primesLE ⌊Real.sqrt x⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ := fun p hp ↦
      Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans (Nat.floor_mono hsqrt_le),
        Nat.prime_of_mem_primesLE hp⟩
    have hfilt : (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)) =
        Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊Real.sqrt x⌋₊ := by
      ext p; simp only [mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
      exact ⟨fun ⟨h1, hgt⟩ ↦ ⟨h1, fun ⟨hs, _⟩ ↦ by
        linarith [(Nat.cast_le.mpr hs).trans (Nat.floor_le (Real.sqrt_nonneg x))]⟩,
        fun ⟨h1, hnot⟩ ↦ ⟨h1, by by_contra! hle; exact hnot ⟨Nat.le_floor hle, h1.2⟩⟩⟩
    rw [secondMomentTail_def, hfilt, sum_sdiff_eq_sub hsub_primes]
    have hsum_eq (N : ℕ) :
        (∑ p ∈ Nat.primesLE N, (∑ j : Fin n, α p j ^ 2) / (2 * (p : ℂ) ^ (2 * (1 / 2 : ℂ)))) =
        (1 / 2 : ℂ) * ∑ p ∈ Nat.primesLE N, (∑ j : Fin n, α p j ^ 2) / (p : ℂ) := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun p _ ↦ ?_
      rw [show (2 : ℂ) * (1 / 2 : ℂ) = 1 by ring, Complex.cpow_one]; ring
    rw [hsum_eq, hsum_eq, ← mul_sub]
  have hmul := hS_diff.const_mul (1 / 2 : ℂ)
  rw [show (1 / 2 : ℂ) * (-R * (2 * (Real.log (Real.sqrt 2) : ℂ))) =
    -R * (Real.log (Real.sqrt 2) : ℂ) by ring] at hmul
  exact hmul.congr' hhalf.symm

/-- **Second-moment Mertens shift at `s = 1 / 2 + 1 / x`**: under `‖α p j‖ ≤ 1` on primes and
the second-moment Mertens asymptotic `∑ p ≤ x, (∑ j, α p j ^ 2) / p - (-R * log (log x) + M) → 0`,
`secondMomentTail α x (1 / 2 + 1 / x) → -R * Real.log (Real.sqrt 2)` as `x → ∞`. -/
theorem tendsto_secondMomentTail_shift_half_inv_of_mertens {n : ℕ} {α : ℕ → Fin n → ℂ}
    (hα : ∀ p j, p.Prime → ‖α p j‖ ≤ 1) {R M : ℂ}
    (hmertens : Tendsto (fun x : ℝ ↦
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (∑ j : Fin n, α p j ^ 2) / (p : ℂ)) -
        (-R * (Real.log (Real.log x) : ℂ) + M)) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ secondMomentTail α x (1 / 2 + 1 / (x : ℂ))) atTop
      (𝓝 (-R * (Real.log (Real.sqrt 2) : ℂ))) := by
  have hdiff : Tendsto (fun x : ℝ ↦
      secondMomentTail α x (1 / 2 + 1 / (x : ℂ)) - secondMomentTail α x (1 / 2)) atTop (𝓝 0) := by
    have hbound : ∀ᶠ x : ℝ in atTop,
        ‖secondMomentTail α x (1 / 2 + 1 / (x : ℂ)) - secondMomentTail α x (1 / 2)‖ ≤
          (n : ℝ) * (Real.log x + 7) / x := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      rw [secondMomentTail_def, secondMomentTail_def, ← sum_sub_distrib]
      have hterm (p : ℕ) (hp : p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ))) :
          ‖(∑ j : Fin n, α p j ^ 2) / (2 * (p : ℂ) ^ (2 * (1 / 2 + 1 / (x : ℂ)))) -
              (∑ j : Fin n, α p j ^ 2) / (2 * (p : ℂ) ^ (2 * (1 / 2 : ℂ)))‖ ≤
            (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) / x := by
        have hpp := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
        have hsum_α : ‖∑ j : Fin n, α p j ^ 2‖ ≤ n := by
          calc ‖∑ j : Fin n, α p j ^ 2‖ ≤ ∑ j : Fin n, ‖α p j ^ 2‖ := norm_sum_le _ _
            _ ≤ ∑ _j : Fin n, (1 : ℝ) := sum_le_sum fun j _ ↦ by
                rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hα p j hpp)
            _ = n := by simp
        have hrew : (∑ j : Fin n, α p j ^ 2) / (2 * (p : ℂ) ^ (2 * (1 / 2 + 1 / (x : ℂ)))) -
            (∑ j : Fin n, α p j ^ 2) / (2 * (p : ℂ) ^ (2 * (1 / 2 : ℂ))) =
            ((∑ j : Fin n, α p j ^ 2) / (2 * (p : ℂ))) * ((p : ℂ) ^ (-(2 / (x : ℂ))) - 1) := by
          rw [show 2 * (1 / 2 + 1 / (x : ℂ)) = 1 + 2 / (x : ℂ) by ring,
            show (2 : ℂ) * (1 / 2 : ℂ) = 1 by ring, Complex.cpow_one,
            Complex.cpow_add _ _ hp0, Complex.cpow_one, Complex.cpow_neg]; field_simp
        have hdiff_pow : ‖(p : ℂ) ^ (-(2 / (x : ℂ))) - 1‖ ≤ 2 * Real.log (p : ℝ) / x := by
          have hreal : (p : ℂ) ^ (-(2 / (x : ℂ))) = (((p : ℝ) ^ (-(2 / x)) : ℝ) : ℂ) := by
            rw [show -(2 / (x : ℂ)) = ((-(2 / x) : ℝ) : ℂ) by push_cast; rfl,
              ← Complex.ofReal_natCast p, ← Complex.ofReal_cpow hp_pos.le]
          rw [hreal, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, Real.rpow_def_of_pos hp_pos]
          have hu : 0 ≤ Real.log (p : ℝ) * (2 / x) :=
            mul_nonneg (Real.log_natCast_nonneg p) (by positivity)
          have hexp_le : Real.exp (-(Real.log (p : ℝ) * (2 / x))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith)
          rw [show Real.log (p : ℝ) * -(2 / x) = -(Real.log (p : ℝ) * (2 / x)) by ring,
            abs_of_nonpos (sub_nonpos.mpr hexp_le), neg_sub]
          linarith [Real.add_one_le_exp (-(Real.log (p : ℝ) * (2 / x))),
            show Real.log (p : ℝ) * (2 / x) = 2 * Real.log (p : ℝ) / x by ring]
        rw [hrew, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
        exact (mul_le_mul (div_le_div_of_nonneg_right hsum_α (by positivity)) hdiff_pow
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      calc ‖∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ)), _‖
          ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) / x :=
            ((norm_sum_le _ _).trans (sum_le_sum fun p hp ↦ hterm p hp)).trans
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity))
        _ = (n : ℝ) * (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) / x := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
        _ ≤ (n : ℝ) * (Real.log x + 7) / x := by
            have hm1 := (abs_le.mp (abs_sum_primesLE_log_div_sub_log_le hx)).2
            gcongr; linarith
    refine squeeze_zero_norm' hbound ?_
    have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h7 : Tendsto (fun x : ℝ ↦ (7 : ℝ) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h := (hlog_div.add h7).const_mul (n : ℝ)
    rw [add_zero, mul_zero] at h; exact h.congr fun x ↦ by ring
  simpa using hdiff.add (tendsto_secondMomentTail_half_of_mertens hmertens)

end ShiftToCenter

/-! ### Central Satake Sum Asymptotic and Conrad's Quadratic Dirichlet Identity -/

section CentralSumAndConrad

private lemma natCast_cpow_neg_half {p : ℕ} (hp : 0 < p) :
    (p : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_natCast p, ← Complex.ofReal_cpow hp_pos.le, ← Complex.ofReal_inv]
  congr 1; rw [Real.rpow_neg hp_pos.le, Real.sqrt_eq_rpow]

private lemma norm_neg_log_one_sub_sub_linear_quad_le {p : ℕ} (hp : p.Prime) {w : ℂ}
    (hw : ‖w‖ ≤ 1) :
    ‖-Complex.log (1 - w / (Real.sqrt p : ℂ)) - w / (Real.sqrt p : ℂ) -
        w ^ 2 / (2 * (p : ℂ))‖ ≤
      4 / 3 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  let z : ℂ := w / (Real.sqrt p : ℂ)
  have hz_eq : z = w * (p : ℂ) ^ (-(1 / 2 : ℂ)) := by
    dsimp [z]; rw [natCast_cpow_neg_half hp.pos, div_eq_mul_inv]
  have hz_le : ‖z‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp [z]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, Real.sqrt_eq_rpow,
      div_eq_mul_inv, ← Real.rpow_neg hp_pos.le]
    exact mul_le_of_le_one_left (by positivity) hw
  have hsqrt2_gt : (4 / 3 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h34 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    have h2 := Real.rpow_le_rpow_of_nonpos two_pos hp2 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow] at h2
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) hsqrt2_gt.le]
  have hz_lt1 : ‖z‖ < 1 := by linarith
  have h1z : (1 - ‖z‖)⁻¹ ≤ 4 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hslit : 1 - z ∈ Complex.slitPlane := by
    rw [hz_eq]; exact one_sub_satake_mul_cpow_mem_slitPlane hp hw (by norm_num)
  have hbd := Complex.norm_log_one_sub_inv_sub_sum_Icc_le 2 hz_lt1
  rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hslit)] at hbd
  have hsum2 : ∑ k ∈ Finset.Icc (1 : ℕ) 2, z ^ k / (k : ℂ) = z + w ^ 2 / (2 * (p : ℂ)) := by
    rw [Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton]
    dsimp [z]; rw [pow_one, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt hp_pos.le]; push_cast; ring
  rw [hsum2, show -Complex.log (1 - z) - (z + w ^ 2 / (2 * (p : ℂ))) =
      -Complex.log (1 - z) - z - w ^ 2 / (2 * (p : ℂ)) by ring] at hbd
  refine hbd.trans ?_
  have hpow3 : ‖z‖ ^ 3 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    calc ‖z‖ ^ 3 ≤ ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hz_le 3
      _ = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
  calc ‖z‖ ^ (2 + 1) * (1 - ‖z‖)⁻¹ / ((2 : ℝ) + 1)
      = ‖z‖ ^ 3 * (1 - ‖z‖)⁻¹ / 3 := by norm_num
    _ ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) * 4 / 3 := by gcongr
    _ = 4 / 3 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by ring

/-- **Central Euler product vs Satake `1 / √p` sum**: under `‖α p j‖ ≤ 1` on primes and the
second-moment Mertens asymptotic `∑ p ≤ x, (∑ j, α p j ^ 2) / p - (-R * log (log x) + M) → 0`,
if `partialEulerLog α x (1 / 2) + m * log (log x) → C`, then
`∑ p ≤ x, (∑ j, α p j) / √p - (R / 2 - m) * log (log x)` converges to
`C - M / 2 - ∑' p : Nat.Primes, ∑ j, (-log (1 - α p j / √p) - α p j / √p - α p j ^ 2 / (2p))`. -/
theorem tendsto_satake_sum_sqrt_of_partialEulerLog {n : ℕ} {α : ℕ → Fin n → ℂ}
    (hα : ∀ p j, p.Prime → ‖α p j‖ ≤ 1) {R M m C : ℂ}
    (hmertens : Tendsto (fun x : ℝ ↦
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (∑ j : Fin n, α p j ^ 2) / (p : ℂ)) -
        (-R * (Real.log (Real.log x) : ℂ) + M)) atTop (𝓝 0))
    (hlog : Tendsto (fun x : ℝ ↦
      partialEulerLog α x (1 / 2) + m * (Real.log (Real.log x) : ℂ)) atTop (𝓝 C)) :
    Tendsto (fun x : ℝ ↦
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (∑ j : Fin n, α p j) / (Real.sqrt (p : ℝ) : ℂ)) -
        (R / 2 - m) * (Real.log (Real.log x) : ℂ)) atTop
      (𝓝 (C - M / 2 - ∑' p : Nat.Primes, ∑ j : Fin n,
        (-Complex.log (1 - α p j / (Real.sqrt (p : ℝ) : ℂ)) -
          α p j / (Real.sqrt (p : ℝ) : ℂ) - α p j ^ 2 / (2 * (p : ℂ))))) := by
  let g : ℕ → ℂ := fun p ↦ ∑ j : Fin n, (-Complex.log (1 - α p j / (Real.sqrt (p : ℝ) : ℂ)) -
    α p j / (Real.sqrt (p : ℝ) : ℂ) - α p j ^ 2 / (2 * (p : ℂ)))
  let tail : ℕ → ℂ := fun p ↦ if p.Prime then g p else 0
  have hsummable_tail : Summable tail := by
    have hpseries : Summable fun p : ℕ ↦ (n : ℝ) * (4 / 3) * (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
      ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).congr
        fun p ↦ by rw [← Real.rpow_neg (Nat.cast_nonneg p)]).mul_left _
    refine hpseries.of_norm_bounded fun p ↦ ?_; dsimp [tail, g]; split_ifs with hp
    · calc ‖∑ j : Fin n, _‖
          ≤ ∑ _j : Fin n, (4 / 3 * (p : ℝ) ^ (-(3 / 2 : ℝ))) :=
            (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦
              norm_neg_log_one_sub_sub_linear_quad_le hp (hα p j hp))
        _ = (n : ℝ) * (4 / 3) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by simp; ring
    · simp only [norm_zero]; positivity
  have htsum_eq : ∑' p : ℕ, tail p = ∑' p : Nat.Primes, g p := by
    let e : Nat.Primes ≃ {p : ℕ | p.Prime} :=
      ⟨fun p ↦ ⟨p.1, p.2⟩, fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hind : tail = Set.indicator {p : ℕ | p.Prime} g := by ext p; simp [tail, Set.indicator]
    rw [hind, ← tsum_subtype {p : ℕ | p.Prime} g]
    exact (e.tsum_eq (fun p : {p : ℕ | p.Prime} ↦ g p.1)).symm
  have htail_tendsto : Tendsto (fun x : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊, tail p) atTop
      (𝓝 (∑' p : Nat.Primes, g p)) := by
    rw [← htsum_eq]
    refine (TauCeti.tendsto_comp_natFloor_iff
        (u := fun N : ℕ ↦ ∑ p ∈ Nat.primesLE N, tail p)).mpr <|
      (hsummable_tail.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
    rw [Function.comp_apply, Nat.primesLE_eq_filter_range, Finset.sum_filter]
    refine sum_congr rfl fun p _ ↦ ?_; dsimp [tail]; split_ifs <;> rfl
  have hmertens_half : Tendsto (fun x : ℝ ↦
      (1 / 2 : ℂ) * (∑ p ∈ Nat.primesLE ⌊x⌋₊, (∑ j : Fin n, α p j ^ 2) / (p : ℂ)) +
        (R / 2) * (Real.log (Real.log x) : ℂ)) atTop (𝓝 (M / 2)) := by
    have h := (hmertens.add_const M).const_mul (1 / 2 : ℂ)
    rw [zero_add, show (1 / 2 : ℂ) * M = M / 2 by ring] at h; exact h.congr fun x ↦ by ring
  have hsplit_log (x : ℝ) : partialEulerLog α x (1 / 2) =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (∑ j : Fin n, α p j) / (Real.sqrt (p : ℝ) : ℂ)) +
        (1 / 2 : ℂ) * (∑ p ∈ Nat.primesLE ⌊x⌋₊, (∑ j : Fin n, α p j ^ 2) / (p : ℂ)) +
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, tail p := by
    rw [partialEulerLog_def, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primesLE hp
    dsimp [tail]; rw [ite_eq_left hpp]; dsimp [g]
    rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [natCast_cpow_neg_half hpp.pos, ← div_eq_mul_inv]; ring
  exact ((hlog.sub hmertens_half).sub htail_tendsto).congr fun x ↦ by rw [hsplit_log x]; ring

private lemma primeFactors_subset_primesLE {N : ℕ} [NeZero N] {x : ℝ} (hx : (N : ℝ) ≤ x) :
    N.primeFactors ⊆ Nat.primesLE ⌊x⌋₊ := fun _ hp ↦
  Nat.mem_primesLE.mpr ⟨Nat.le_floor ((Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos N)
    (Nat.dvd_of_mem_primeFactors hp))).trans hx), Nat.prime_of_mem_primeFactors hp⟩

private lemma not_tendsto_prod_primesLE_half_inv_one {N : ℕ} [NeZero N] (L₀ : ℂ) :
    ¬ Tendsto (fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊x⌋₊,
      (1 - (1 : DirichletCharacter ℂ N) p * (p : ℂ) ^ (-(1 / 2 : ℂ)))⁻¹) atTop (𝓝 L₀) := by
  intro hlim
  have hreal : ∀ᶠ x : ℝ in atTop,
      (∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹)) *
          (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))⁻¹) ≤
        ‖∏ p ∈ Nat.primesLE ⌊x⌋₊,
          (1 - (1 : DirichletCharacter ℂ N) p * (p : ℂ) ^ (-(1 / 2 : ℂ)))⁻¹‖ := by
    filter_upwards [eventually_ge_atTop (N : ℝ)] with x hx
    have hsub := primeFactors_subset_primesLE (N := N) hx
    have hprod_eq : ∏ p ∈ Nat.primesLE ⌊x⌋₊,
          (1 - (1 : DirichletCharacter ℂ N) p * (p : ℂ) ^ (-(1 / 2 : ℂ)))⁻¹ =
        ((∏ p ∈ Nat.primesLE ⌊x⌋₊ \ N.primeFactors, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ : ℝ) :
          ℂ) := by
      rw [Complex.ofReal_prod, ← prod_sdiff hsub]
      have hdvd_one : ∏ p ∈ N.primeFactors,
          (1 - (1 : DirichletCharacter ℂ N) p * (p : ℂ) ^ (-(1 / 2 : ℂ)))⁻¹ = 1 :=
        prod_eq_one fun p hp ↦ by
          have hnd : ¬ IsUnit (p : ZMod N) := by
            rw [ZMod.isUnit_prime_iff_not_dvd (Nat.prime_of_mem_primeFactors hp), not_not]
            exact Nat.dvd_of_mem_primeFactors hp
          rw [MulChar.map_nonunit _ hnd, zero_mul, sub_zero, inv_one]
      rw [hdvd_one, mul_one]; refine prod_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_sdiff, Nat.mem_primeFactors] at hp
      have hpp := Nat.prime_of_mem_primesLE hp.1
      have hunit : IsUnit (p : ZMod N) :=
        (ZMod.isUnit_prime_iff_not_dvd hpp).mpr fun hdvd ↦ hp.2 ⟨hpp, hdvd, NeZero.ne N⟩
      rw [MulChar.one_apply hunit, one_mul, show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by
        push_cast; rfl, ← Complex.ofReal_natCast p, ← Complex.ofReal_cpow (Nat.cast_nonneg p)]
      push_cast; rfl
    have hnonneg : 0 ≤ ∏ p ∈ Nat.primesLE ⌊x⌋₊ \ N.primeFactors,
        (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
      prod_nonneg fun p hp ↦ inv_nonneg.mpr <| by
        have hp1 : (1 : ℝ) ≤ p := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).one_lt.le
        linarith [Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)]
    rw [hprod_eq, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    have hcomp : ∏ p ∈ Nat.primesLE ⌊x⌋₊ \ N.primeFactors, (1 - 1 / (p : ℝ))⁻¹ ≤
        ∏ p ∈ Nat.primesLE ⌊x⌋₊ \ N.primeFactors, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
      refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      · have hp2 : (2 : ℝ) ≤ p := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).two_le
        exact inv_nonneg.mpr (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)))
      · have hp1 : (1 : ℝ) < p := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).one_lt
        have hpos : 0 < 1 - (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
          linarith [Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num : (-(1 / 2 : ℝ)) < 0)]
        have hp_inv : 1 / (p : ℝ) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [one_div, ← Real.rpow_neg_one (p : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hp1.le (by norm_num)
        exact inv_anti₀ hpos (by linarith)
    have hfac : (∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹)) *
          (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))⁻¹) =
        ∏ p ∈ Nat.primesLE ⌊x⌋₊ \ N.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
      rw [← prod_sdiff hsub]
      have hinv_id : (∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹)) *
          (∏ p ∈ N.primeFactors, (1 - 1 / (p : ℝ))⁻¹) = 1 := by
        rw [← prod_mul_distrib]; refine prod_eq_one fun p hp ↦ ?_
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
        rw [one_div, mul_inv_cancel₀ (sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hp1).ne')]
      calc (∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹)) *
            ((∏ p ∈ Nat.primesLE ⌊x⌋₊ \ N.primeFactors, (1 - 1 / (p : ℝ))⁻¹) *
              ∏ p ∈ N.primeFactors, (1 - 1 / (p : ℝ))⁻¹)
          = (∏ p ∈ Nat.primesLE ⌊x⌋₊ \ N.primeFactors, (1 - 1 / (p : ℝ))⁻¹) *
              ((∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹)) *
                ∏ p ∈ N.primeFactors, (1 - 1 / (p : ℝ))⁻¹) := by ring
        _ = ∏ p ∈ Nat.primesLE ⌊x⌋₊ \ N.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
            rw [hinv_id, mul_one]
    exact hfac.le.trans hcomp
  have hconst_pos : 0 < ∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹) := prod_pos fun p hp ↦ by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    linarith [inv_lt_one_of_one_lt₀ hp1]
  have hprod_atTop : Tendsto (fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))⁻¹)
      atTop atTop := by
    simpa only [← Nat.primesLE_eq_filter_Icc_one] using tendsto_prod_floor_prime_one_sub_inv_atTop
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_atTop_mono' atTop hreal (hprod_atTop.const_mul_atTop hconst_pos)) ‖L₀‖ hlim.norm

private lemma quadraticChar_factorReal_pos {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsQuadratic) {p : ℕ} (hp : p.Prime) :
    0 < 1 - (χ p).re / Real.sqrt p ∧
      ((1 - (χ p).re / Real.sqrt p : ℝ) : ℂ) = 1 - χ p * (p : ℂ) ^ (-(1 / 2 : ℂ)) := by
  have hsqrt2 : 1 < Real.sqrt p := by rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast hp.one_lt
  have hcpow : (p : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt p : ℝ)⁻¹ : ℂ) := natCast_cpow_neg_half hp.pos
  rcases hχ p with h | h | h
  · exact ⟨by simp [h], by simp [h]⟩
  · refine ⟨by simp only [h, one_re]; linarith [one_div_lt_one_div_of_lt zero_lt_one hsqrt2], ?_⟩
    rw [hcpow]; simp [h, div_eq_mul_inv]
  · refine ⟨by simp only [h, neg_re, one_re, neg_div, sub_neg_eq_add]; positivity, ?_⟩
    rw [hcpow]; simp [h, div_eq_mul_inv]

/-- Unconditional second-moment Mertens asymptotic for any quadratic Dirichlet character `χ`
modulo `N` (`[NeZero N]`): `∑_{p ≤ ⌊x⌋₊} χ(p)^2 / p - (log (log x) + B - ∑_{p ∣ N} 1 / p) → 0`. -/
theorem tendsto_sum_primesLE_quadraticChar_sq_div_prime_sub_log_log {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsQuadratic) :
    Tendsto (fun x : ℝ ↦
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (∑ _j : Fin 1, χ p ^ 2) / (p : ℂ)) -
        (-((-1 : ℂ)) * (Real.log (Real.log x) : ℂ) +
          ((meisselMertensConstant : ℂ) - ∑ p ∈ N.primeFactors, (1 / (p : ℂ))))) atTop (𝓝 0) := by
  let C_N : ℂ := ∑ p ∈ N.primeFactors, (1 / (p : ℂ))
  have hMM : Tendsto (fun x : ℝ ↦ (mertensSecondSum x : ℂ) - (Real.log (Real.log x) : ℂ) -
      (meisselMertensConstant : ℂ)) atTop (𝓝 0) := by
    have h0 := tendsto_mertensSecondSum_sub_log_log.sub_const meisselMertensConstant
    rw [sub_self] at h0
    have h1 : Tendsto (fun x : ℝ ↦
        ((mertensSecondSum x - Real.log (Real.log x) - meisselMertensConstant : ℝ) : ℂ))
        atTop (𝓝 (0 : ℂ)) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h0
    exact h1.congr fun x ↦ by push_cast; ring
  refine hMM.congr' ?_
  filter_upwards [eventually_ge_atTop (N : ℝ)] with x hx
  have hsub := primeFactors_subset_primesLE (N := N) hx
  have hdiff_eq : ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ N.primeFactors, (∑ _j : Fin 1, χ p ^ 2) / (p : ℂ) =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ N.primeFactors, (1 / (p : ℂ)) := by
    refine sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_sdiff, Nat.mem_primeFactors] at hp
    have hpp := Nat.prime_of_mem_primesLE hp.1
    have hunit : IsUnit (p : ZMod N) :=
      (ZMod.isUnit_prime_iff_not_dvd hpp).mpr fun hdvd ↦ hp.2 ⟨hpp, hdvd, NeZero.ne N⟩
    have hsq1 : χ p ^ 2 = 1 := by
      rw [← MulChar.pow_apply' χ two_ne_zero, hχ.sq_eq_one, MulChar.one_apply hunit]
    simp [hsq1]
  have hdvd_zero : ∑ p ∈ N.primeFactors, (∑ _j : Fin 1, χ p ^ 2) / (p : ℂ) = 0 :=
    sum_eq_zero fun p hp ↦ by
      have hnd : ¬ IsUnit (p : ZMod N) := by
        rw [ZMod.isUnit_prime_iff_not_dvd (Nat.prime_of_mem_primeFactors hp), not_not]
        exact Nat.dvd_of_mem_primeFactors hp
      simp [MulChar.map_nonunit _ hnd]
  have hsum_sq : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (∑ _j : Fin 1, χ p ^ 2) / (p : ℂ) =
      (mertensSecondSum x : ℂ) - C_N := by
    rw [mertensSecondSum_eq, Complex.ofReal_sum, ← sum_sdiff hsub,
      ← sum_sdiff (s₁ := N.primeFactors) hsub, hdvd_zero, add_zero, hdiff_eq]
    simp only [C_N, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]; ring
  rw [hsum_sq]; ring

private lemma exp_orderedSum_eulerLogCoeff_eq_LFunction {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ₁ : χ ≠ 1)
    (hconv : TauCeti.LSeriesConverges χ.eulerLogCoeff (1 / 2)) :
    ∀ s : ℂ, (1 / 2 : ℝ) < s.re →
      Complex.exp (LSeries.orderedSum χ.eulerLogCoeff s) = χ.LFunction s := by
  have han_exp : AnalyticOnNhd ℂ (fun s ↦ Complex.exp (LSeries.orderedSum χ.eulerLogCoeff s))
      {s : ℂ | (1 / 2 : ℝ) < s.re} := by
    refine ((LSeries.analyticOnNhd_orderedSum χ.eulerLogCoeff).mono ?_).cexp
    intro s (hs : (1 / 2 : ℝ) < s.re)
    exact (by simpa using hconv.abscissaOfConv_le :
      TauCeti.LSeries.abscissaOfConv χ.eulerLogCoeff ≤ ((1 / 2 : ℝ) : EReal)).trans_lt
      (by exact_mod_cast hs)
  have heq_right : ∀ᶠ s in 𝓝 (2 : ℂ),
      Complex.exp (LSeries.orderedSum χ.eulerLogCoeff s) = χ.LFunction s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s (hs : (1 : ℝ) < s.re)
    rw [(χ.LSeriesSummable_eulerLogCoeff hs).orderedSum_eq_LSeries, χ.exp_LSeries_eulerLogCoeff hs]
  have han_L : AnalyticOnNhd ℂ χ.LFunction {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    (DirichletCharacter.differentiable_LFunction hχ₁).differentiableOn.analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)
  exact fun s hs ↦ han_exp.eqOn_of_preconnected_of_eventuallyEq han_L
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected (by norm_num) heq_right hs

private lemma tendsto_eulerLogCoeff_half_of_tendsto_prod {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsQuadratic) {L₀ : ℂ} (hL₀ : L₀ ≠ 0)
    (hlim : Tendsto (fun x : ℝ ↦
      ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - χ p * (p : ℂ) ^ (-(1 / 2 : ℂ)))⁻¹) atTop (𝓝 L₀)) :
    L₀.im = 0 ∧ 0 < L₀.re ∧
      Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, LSeries.term χ.eulerLogCoeff (1 / 2) m) atTop
        (𝓝 ((Real.log L₀.re : ℂ) - (Real.log (Real.sqrt 2) : ℂ))) := by
  let α : ℕ → Fin 1 → ℂ := fun p _ ↦ χ p
  have hα : ∀ p (j : Fin 1), p.Prime → ‖α p j‖ ≤ 1 := fun p _ _ ↦ χ.norm_le_one p
  let logReal (x : ℝ) : ℝ := ∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1 - (χ p).re / Real.sqrt p)
  have hlog_eq (x : ℝ) : partialEulerLog α x (1 / 2) = (logReal x : ℂ) := by
    rw [partialEulerLog_def, Complex.ofReal_sum]; refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpos, hcast⟩ := quadraticChar_factorReal_pos hχ (Nat.prime_of_mem_primesLE hp)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, α, ← hcast,
      Complex.ofReal_neg, Complex.ofReal_log hpos.le]
  have hexp_logReal (x : ℝ) : (Real.exp (logReal x) : ℂ) =
      ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - χ p * (p : ℂ) ^ (-(1 / 2 : ℂ)))⁻¹ := by
    have hprod_eq : partialEulerProd α x (1 / 2) =
        ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - χ p * (p : ℂ) ^ (-(1 / 2 : ℂ)))⁻¹ := by
      simp [partialEulerProd_def, α]
    rw [← hprod_eq, partialEulerProd_eq_exp_partialEulerLog hα x (by norm_num), hlog_eq x,
      Complex.ofReal_exp]
  have him : L₀.im = 0 := by
    have hlim_im := (continuous_im.tendsto L₀).comp hlim
    have hzero : (fun x : ℝ ↦ (∏ p ∈ Nat.primesLE ⌊x⌋₊,
        (1 - χ p * (p : ℂ) ^ (-(1 / 2 : ℂ)))⁻¹).im) = fun _ ↦ 0 := by
      ext x; rw [← hexp_logReal x, Complex.ofReal_im]
    rw [Function.comp_def, hzero] at hlim_im
    exact tendsto_nhds_unique hlim_im tendsto_const_nhds
  have hL₀_eq : L₀ = (L₀.re : ℂ) := Complex.ext rfl him
  have hL₀_re_pos : 0 < L₀.re := by
    have hnonneg : 0 ≤ L₀.re := ge_of_tendsto ((continuous_re.tendsto L₀).comp hlim)
      (.of_forall fun x ↦ by
        dsimp only [Function.comp_def]; rw [← hexp_logReal x, Complex.ofReal_re]
        exact (Real.exp_pos _).le)
    exact lt_of_le_of_ne hnonneg (Ne.symm fun h ↦ hL₀ (by rw [hL₀_eq, h, Complex.ofReal_zero]))
  have hlim_partialLog :
      Tendsto (fun x : ℝ ↦ partialEulerLog α x (1 / 2)) atTop (𝓝 (Real.log L₀.re : ℂ)) := by
    have hre : Tendsto (fun x : ℝ ↦ Real.exp (logReal x)) atTop (𝓝 L₀.re) :=
      ((continuous_re.tendsto L₀).comp hlim).congr fun x ↦ by
        dsimp only [Function.comp_def]; rw [← hexp_logReal x, Complex.ofReal_re]
    have hlim_logReal : Tendsto logReal atTop (𝓝 (Real.log L₀.re)) := by
      simpa [Function.comp_def, Real.log_exp] using
        (Real.continuousAt_log hL₀_re_pos.ne').tendsto.comp hre
    exact ((Complex.continuous_ofReal.tendsto (Real.log L₀.re)).comp hlim_logReal).congr fun x ↦
      (hlog_eq x).symm
  have hsecond := tendsto_secondMomentTail_half_of_mertens (α := α)
    (tendsto_sum_primesLE_quadraticChar_sq_div_prime_sub_log_log hχ)
  simp only [neg_neg, one_mul] at hsecond
  have hhigher : Tendsto (fun x : ℝ ↦ higherPowerEulerTail α x (1 / 2)) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun x : ℝ ↦ 2 * ((1 : ℕ) : ℝ) * (2 * Real.sqrt 2 + 1) / x ^ (1 / 6 : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6))
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact norm_higherPowerEulerTail_le_inv_rpow hα hx (by norm_num)
  have hdir_x : Tendsto (fun x : ℝ ↦
      ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, χ.eulerLogCoeff m * (m : ℂ) ^ (-(1 / 2 : ℂ))) atTop
      (𝓝 ((Real.log L₀.re : ℂ) - (Real.log (Real.sqrt 2) : ℂ))) := by
    have h := (hlim_partialLog.sub hsecond).sub hhigher
    rw [sub_zero] at h; refine h.congr fun x ↦ ?_
    rw [partialEulerLog_eq_sum_add_secondMomentTail_add_higherPowerEulerTail α x (1 / 2)]
    have hsum_eq : ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
        ((Λ m : ℂ) / (Real.log m : ℂ)) * satakeCoeffSum α m * (m : ℂ) ^ (-(1 / 2 : ℂ)) =
        ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, χ.eulerLogCoeff m * (m : ℂ) ^ (-(1 / 2 : ℂ)) := by
      refine sum_congr rfl fun m _ ↦ ?_; congr 1
      by_cases hmp : IsPrimePow m
      · obtain ⟨p, k, hp, hk, rfl⟩ := hmp
        rw [Nat.prime_iff.symm] at hp
        rw [satakeCoeffSum_prime_pow α hp hk.ne', χ.eulerLogCoeff_prime_pow hp]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, α]
        have hlogp : (Real.log p : ℂ) ≠ 0 := mod_cast hp.log_ne_zero
        have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
          ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow,
          Complex.ofReal_mul, Complex.ofReal_natCast]; field_simp
      · rw [satakeCoeffSum_of_not_isPrimePow α hmp, mul_zero,
          χ.eulerLogCoeff_eq_zero_of_not_isPrimePow hmp]
    rw [hsum_eq]; ring
  have hdir_nat : Tendsto (fun M : ℕ ↦
      ∑ m ∈ Finset.Icc 1 M, χ.eulerLogCoeff m * (m : ℂ) ^ (-(1 / 2 : ℂ))) atTop
      (𝓝 ((Real.log L₀.re : ℂ) - (Real.log (Real.sqrt 2) : ℂ))) :=
    (TauCeti.tendsto_comp_natFloor_iff (u := fun M : ℕ ↦
      ∑ m ∈ Finset.Icc 1 M, χ.eulerLogCoeff m * (m : ℂ) ^ (-(1 / 2 : ℂ)))).mp hdir_x
  refine ⟨him, hL₀_re_pos, (tendsto_add_atTop_iff_nat 1).mp <| hdir_nat.congr fun M ↦ ?_⟩
  rw [← LSeries.sum_Icc_one_term_eq_sum_range_succ]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [LSeries.term_of_ne_zero (by rw [mem_Icc] at hm; omega), Complex.cpow_neg, ← div_eq_mul_inv]

/-- **Conrad's unconditional quadratic Dirichlet Euler product identity**: for a
quadratic Dirichlet character `χ : DirichletCharacter ℂ N` (`[NeZero N]`), if the partial Euler
products `∏ p ≤ x, (1 - χ p * p ^ (-1 / 2))⁻¹` converge to a nonzero limit `L₀`, then
`L₀ = √2 * χ.LFunction (1 / 2)`. -/
theorem tendsto_prod_primesLE_quadraticChar_half_eq {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsQuadratic) {L₀ : ℂ} (hL₀ : L₀ ≠ 0)
    (hlim : Tendsto (fun x : ℝ ↦
      ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - χ p * (p : ℂ) ^ (-(1 / 2 : ℂ)))⁻¹) atTop (𝓝 L₀)) :
    L₀ = (Real.sqrt 2 : ℂ) * χ.LFunction (1 / 2) := by
  have hχ₁ : χ ≠ 1 := fun h ↦ by subst h; exact not_tendsto_prod_primesLE_half_inv_one L₀ hlim
  obtain ⟨him, hL₀_re_pos, hterm_sum⟩ := tendsto_eulerLogCoeff_half_of_tendsto_prod hχ hL₀ hlim
  have hL₀_eq : L₀ = (L₀.re : ℂ) := Complex.ext rfl him
  have hconv : TauCeti.LSeriesConverges χ.eulerLogCoeff (1 / 2) :=
    TauCeti.lSeriesConverges_iff.mpr ⟨_, hterm_sum⟩
  have hlim_lhs : Tendsto (fun t : ℝ ↦
      Complex.exp (LSeries.orderedSum χ.eulerLogCoeff ((1 / 2 : ℂ) + t))) (𝓝[>] 0)
      (𝓝 (L₀ / (Real.sqrt 2 : ℂ))) := by
    have hexp_lim : Complex.exp ((Real.log L₀.re : ℂ) - (Real.log (Real.sqrt 2) : ℂ)) =
        L₀ / (Real.sqrt 2 : ℂ) := by
      rw [Complex.exp_sub, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
        Real.exp_log hL₀_re_pos, Real.exp_log (Real.sqrt_pos.mpr two_pos), ← hL₀_eq]
    rw [← hexp_lim, ← LSeries.orderedSum_eq_of_tendsto hterm_sum]
    exact (Complex.continuous_exp.tendsto _).comp hconv.tendsto_orderedSum_add_ofReal_nhdsGT
  have hlim_rhs : Tendsto (fun t : ℝ ↦ χ.LFunction ((1 / 2 : ℂ) + t)) (𝓝[>] 0)
      (𝓝 (χ.LFunction (1 / 2))) := by
    have hcont : Continuous fun t : ℝ ↦ χ.LFunction ((1 / 2 : ℂ) + t) :=
      (DirichletCharacter.differentiable_LFunction hχ₁).continuous.comp
        (continuous_const.add Complex.continuous_ofReal)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev_eq : (fun t : ℝ ↦ Complex.exp (LSeries.orderedSum χ.eulerLogCoeff ((1 / 2 : ℂ) + t)))
      =ᶠ[𝓝[>] 0] fun t : ℝ ↦ χ.LFunction ((1 / 2 : ℂ) + t) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact exp_orderedSum_eulerLogCoeff_eq_LFunction hχ₁ hconv ((1 / 2 : ℂ) + t) (by
      simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self', ofReal_re]
      linarith)
  have hdiv_eq : L₀ / (Real.sqrt 2 : ℂ) = χ.LFunction (1 / 2) :=
    tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hlim_rhs
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  exact (div_eq_iff hsq2_ne).mp hdiv_eq |>.trans (mul_comm _ _)

end CentralSumAndConrad

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete positive prime-power witness for `EulerProduct.satakeCoeffSum`: at `m = 4 = 2 ^ 2`
for the constant degree-`2` Satake family `(_ , j) ↦ 3`, `satakeCoeffSum α 4 = 18`. -/
theorem satakeCoeffSum_const_four :
    satakeCoeffSum (fun (_ : ℕ) (_ : Fin 2) ↦ (3 : ℂ)) 4 = 18 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, satakeCoeffSum_prime_pow _ Nat.prime_two two_ne_zero]
  simp; norm_num

/-- Concrete composite non-prime-power witness for `EulerProduct.satakeCoeffSum`: at `m = 6`,
`satakeCoeffSum α 6 = 0`. -/
theorem satakeCoeffSum_const_six :
    satakeCoeffSum (fun (_ : ℕ) (_ : Fin 2) ↦ (3 : ℂ)) 6 = 0 :=
  satakeCoeffSum_of_not_isPrimePow _ (by decide)

/-- Concrete nontrivial evaluation witness for `EulerProduct.partialEulerProd`: at `x = 3`,
`s = 1`, and constant degree-`1` Satake parameter `1 / 2`,
`partialEulerProd α 3 1 = 8 / 5 ≠ 1`. -/
theorem partialEulerProd_const_half_three_one :
    partialEulerProd (fun (_ : ℕ) (_ : Fin 1) ↦ (1 / 2 : ℂ)) 3 1 = 8 / 5 := by
  rw [partialEulerProd_def, show ⌊(3 : ℝ)⌋₊ = 3 by norm_num,
    show Nat.primesLE 3 = {2, 3} by decide, Finset.prod_pair (by decide)]
  simp only [Fin.prod_univ_one, Complex.cpow_neg_one]; norm_num

end Witnesses

end EulerProduct
