module

public import PaperLib.NumberTheory.ArithmeticFunction.MoebiusLogSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Squarefree Reciprocal Density and Balazard's Identity

This module defines the unweighted Möbius and von Mangoldt reciprocal and logarithmic sums and
their main-term remainders, establishes explicit squarefree reciprocal and inverse-square-root
bounds via the $36$-periodic sieve majorant $\mathbf{1}_{4 \nmid n,\, 9 \nmid n}$, and proves
Balazard's second-order fractional-part identity together with sharp fractional-part integral
bounds. All results hold unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.ArithmeticFunction.moebiusReciprocalSum`: Möbius reciprocal sum
  $m(x) = \sum_{1 \le n \le \lfloor x \rfloor_+} \mu(n) / n$.
- `PaperLib.ArithmeticFunction.vonMangoldtReciprocalSum`: first-order von Mangoldt reciprocal sum
  $S_\Lambda(x) = \sum_{1 \le n \le \lfloor x \rfloor_+} \Lambda(n) / n$.
- `PaperLib.ArithmeticFunction.vonMangoldtLogSum`: second-order von Mangoldt logarithmic sum
  $L_2(x) = \sum_{1 \le n \le \lfloor x \rfloor_+} (\Lambda(n) / n) \log(x / n)$.
- `PaperLib.ArithmeticFunction.vonMangoldtErrorOne`: first-order remainder
  $E_1(x) = S_\Lambda(x) - \log x + \gamma$.
- `PaperLib.ArithmeticFunction.vonMangoldtErrorTwo`: second-order remainder
  $E_2(c, x) = L_2(x) - (\frac{1}{2} \log^2 x - \gamma \log x + c)$.

## Main results

- `PaperLib.ArithmeticFunction.sum_abs_moebius_div_le`,
  `PaperLib.ArithmeticFunction.sum_abs_moebius_div_sqrt_le`,
  `PaperLib.ArithmeticFunction.sum_Ioc_abs_moebius_div_le`: explicit upper bounds for
  $\sum |\mu(n)| / n$ and $\sum |\mu(n)| / \sqrt{n}$ via the $36$-periodic sieve majorant.
- `PaperLib.ArithmeticFunction.half_checkMoebiusSum_two_sub_log_add_gamma`,
  `PaperLib.ArithmeticFunction.abs_half_checkMoebiusSum_two_sub_log_add_gamma_le`,
  `PaperLib.ArithmeticFunction.integral_fract_div_sq_le_one_sub_gamma`,
  `PaperLib.ArithmeticFunction.integral_fract_div_sq_Icc_le`: Balazard's second-order
  fractional-part identity and sharp fractional-part integral bounds.

## References

- O. Ramaré, *Explicit estimates on several summatory functions involving the Moebius function*,
  Math. Comp. **84** (2015), no. 293, 1359–1387.
- M. Balazard, *Elementary remarks on Möbius' function*, Ann. Sci. Math. Québec **36** (2012),
  no. 1, 1–14.
-/

public section

open Filter MeasureTheory Set
open scoped ArithmeticFunction ArithmeticFunction.Moebius BigOperators Interval Topology

namespace PaperLib.ArithmeticFunction

/-! ### 1. Definitions and Basic API -/

/-- Möbius reciprocal sum $m(x) = \sum_{1 \le n \le \lfloor x \rfloor_+} \mu(n) / n$. -/
noncomputable def moebiusReciprocalSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / (n : ℝ)

/-- First-order von Mangoldt reciprocal sum
$S_\Lambda(x) = \sum_{1 \le n \le \lfloor x \rfloor_+} \Lambda(n) / n$. -/
noncomputable def vonMangoldtReciprocalSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ)

/-- Second-order von Mangoldt logarithmic sum
$L_2(x) = \sum_{1 \le n \le \lfloor x \rfloor_+} (\Lambda(n) / n) \log(x / n)$. -/
noncomputable def vonMangoldtLogSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ) * Real.log (x / (n : ℝ))

/-- First-order von Mangoldt remainder $E_1(x) = S_\Lambda(x) - \log x + \gamma$. -/
noncomputable def vonMangoldtErrorOne (x : ℝ) : ℝ :=
  vonMangoldtReciprocalSum x - Real.log x + Real.eulerMascheroniConstant

/-- Second-order von Mangoldt remainder
$E_2(c, x) = L_2(x) - (\frac{1}{2} \log^2 x - \gamma \log x + c)$. -/
noncomputable def vonMangoldtErrorTwo (c x : ℝ) : ℝ :=
  vonMangoldtLogSum x - (Real.log x ^ 2 / 2 - Real.eulerMascheroniConstant * Real.log x + c)

/-- Sum representation of `moebiusReciprocalSum`. -/
theorem moebiusReciprocalSum_eq_sum (x : ℝ) :
    moebiusReciprocalSum x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / (n : ℝ) := by rfl

/-- Sum representation of `vonMangoldtReciprocalSum`. -/
theorem vonMangoldtReciprocalSum_eq_sum (x : ℝ) :
    vonMangoldtReciprocalSum x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ) := by rfl

/-- Sum representation of `vonMangoldtLogSum`. -/
theorem vonMangoldtLogSum_eq_sum (x : ℝ) :
    vonMangoldtLogSum x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ) * Real.log (x / (n : ℝ)) := by rfl

/-- Expansion of `vonMangoldtErrorOne`. -/
theorem vonMangoldtErrorOne_eq (x : ℝ) :
    vonMangoldtErrorOne x =
      vonMangoldtReciprocalSum x - Real.log x + Real.eulerMascheroniConstant := by rfl

/-- Expansion of `vonMangoldtErrorTwo`. -/
theorem vonMangoldtErrorTwo_eq (c x : ℝ) :
    vonMangoldtErrorTwo c x =
      vonMangoldtLogSum x - (Real.log x ^ 2 / 2 - Real.eulerMascheroniConstant * Real.log x + c) :=
  by rfl

/-- For $x < 1$, the Möbius reciprocal sum $m(x)$ vanishes. -/
@[simp] theorem moebiusReciprocalSum_of_lt_one {x : ℝ} (hx : x < 1) :
    moebiusReciprocalSum x = 0 := by
  have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  simp [moebiusReciprocalSum, hfl]

/-- At $x = 1$, $m(1) = 1$. -/
@[simp] theorem moebiusReciprocalSum_one : moebiusReciprocalSum 1 = 1 := by
  simp [moebiusReciprocalSum]

/-- For $x < 1$, $S_\Lambda(x) = 0$. -/
@[simp] theorem vonMangoldtReciprocalSum_of_lt_one {x : ℝ} (hx : x < 1) :
    vonMangoldtReciprocalSum x = 0 := by
  have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  simp [vonMangoldtReciprocalSum, hfl]

/-- At $x = 1$, $S_\Lambda(1) = 0$. -/
@[simp] theorem vonMangoldtReciprocalSum_one : vonMangoldtReciprocalSum 1 = 0 := by
  simp [vonMangoldtReciprocalSum]

/-- The first-order von Mangoldt reciprocal sum $S_\Lambda$ is monotone. -/
@[gcongr] theorem vonMangoldtReciprocalSum_mono {a b : ℝ} (hab : a ≤ b) :
    vonMangoldtReciprocalSum a ≤ vonMangoldtReciprocalSum b := by
  unfold vonMangoldtReciprocalSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hab))
    fun n _ _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)

/-- For $x < 1$, $L_2(x) = 0$. -/
@[simp] theorem vonMangoldtLogSum_of_lt_one {x : ℝ} (hx : x < 1) :
    vonMangoldtLogSum x = 0 := by
  have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  simp [vonMangoldtLogSum, hfl]

/-- At $x = 1$, $L_2(1) = 0$. -/
@[simp] theorem vonMangoldtLogSum_one : vonMangoldtLogSum 1 = 0 := by
  simp [vonMangoldtLogSum]

/-- At $x = 1$, $E_1(1) = \gamma$. -/
@[simp] theorem vonMangoldtErrorOne_one :
    vonMangoldtErrorOne 1 = Real.eulerMascheroniConstant := by
  simp [vonMangoldtErrorOne]

/-- At $x = 1$, $E_2(c, 1) = -c$. -/
@[simp] theorem vonMangoldtErrorTwo_one (c : ℝ) : vonMangoldtErrorTwo c 1 = -c := by
  simp [vonMangoldtErrorTwo]

/-! ### 2. Explicit Squarefree Reciprocal Bounds via the 36-Periodic Majorant -/

private lemma sum_Icc_split {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 b, f n = ∑ n ∈ Finset.Icc 1 a, f n + ∑ n ∈ Finset.Ioc a b, f n := by
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
  have hunion : Finset.Icc 1 a ∪ Finset.Ioc a b = Finset.Icc 1 b := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [← Finset.sum_union hdisj, hunion]

private def chi36Nat (n : ℕ) : ℕ :=
  if n = 0 then 0 else if 4 ∣ n ∨ 9 ∣ n then 0 else 1

private def chi36 (n : ℕ) : ℝ := (chi36Nat n : ℝ)

private def sumChi36Nat (k : ℕ) : ℕ := ∑ n ∈ Finset.Icc 1 k, chi36Nat n

private lemma abs_moebius_le_chi36 (n : ℕ) : |(μ n : ℝ)| ≤ chi36 n := by
  by_cases hn0 : n = 0
  · subst hn0; simp [chi36, chi36Nat]
  · simp only [chi36, chi36Nat, hn0, ↓reduceIte]
    by_cases h49 : 4 ∣ n ∨ 9 ∣ n
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h49).elim, Nat.cast_zero,
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hsq ↦ by
          rcases h49 with h4 | h9
          · simpa using hsq 2 (by simpa using h4)
          · simpa using hsq 3 (by simpa using h9)]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (h49 h).elim, Nat.cast_one]
      by_cases hsq : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp

private lemma sumChi36Nat_36 : sumChi36Nat 36 = 24 := by decide

private lemma sumChi36Nat_add_36 (k : ℕ) : sumChi36Nat (k + 36) = sumChi36Nat k + 24 := by
  induction k with
  | zero => simpa [sumChi36Nat] using sumChi36Nat_36
  | succ k ih =>
    unfold sumChi36Nat at ih ⊢
    rw [show k + 1 + 36 = (k + 36) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ (k + 36) + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    have hper : chi36Nat (k + 36 + 1) = chi36Nat (k + 1) := by
      simp only [chi36Nat, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show 4 ∣ k + 36 + 1 ↔ 4 ∣ k + 1 by omega, show 9 ∣ k + 36 + 1 ↔ 9 ∣ k + 1 by omega]
    omega

private lemma sumChi36Nat_rem_bounds :
    ∀ r < 36, 2 * r ≤ 3 * sumChi36Nat r + 2 ∧ 3 * sumChi36Nat r ≤ 2 * r + 4 := by decide

private lemma sum_Icc_zero_chi36_eq (k : ℕ) :
    ∑ n ∈ Finset.Icc 0 k, chi36 n = (sumChi36Nat k : ℝ) := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le k), Finset.sum_cons,
    show chi36 0 = 0 by simp [chi36, chi36Nat], zero_add,
    show Finset.Ioc 0 k = Finset.Icc 1 k by ext n; simp [Finset.mem_Ioc, Finset.mem_Icc]; omega,
    sumChi36Nat, Nat.cast_sum]
  rfl

private lemma sum_Icc_chi36_floor_bounds {t : ℝ} (ht : 0 ≤ t) :
    (2 / 3 : ℝ) * t - 4 / 3 ≤ ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, chi36 n ∧
      ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, chi36 n ≤ (2 / 3 : ℝ) * t + 4 / 3 := by
  rw [sum_Icc_zero_chi36_eq]
  set k := ⌊t⌋₊; set q := k / 36; set r := k % 36
  have hmul : ∀ q' : ℕ, sumChi36Nat (36 * q' + r) = 24 * q' + sumChi36Nat r := fun q' ↦ by
    induction q' with
    | zero => simp
    | succ q' ih =>
      rw [show 36 * (q' + 1) + r = (36 * q' + r) + 36 by omega, sumChi36Nat_add_36, ih]; omega
  have ⟨hlo, hhi⟩ := sumChi36Nat_rem_bounds r (Nat.mod_lt k (by decide))
  have hlo' : (2 * r : ℝ) ≤ 3 * (sumChi36Nat r : ℝ) + 2 := by exact_mod_cast hlo
  have hhi' : (3 * (sumChi36Nat r : ℝ)) ≤ 2 * (r : ℝ) + 4 := by exact_mod_cast hhi
  have hk_cast : (k : ℝ) = 36 * (q : ℝ) + (r : ℝ) := by
    exact_mod_cast (show k = 36 * q + r by omega)
  have hsum_cast : (sumChi36Nat k : ℝ) = 24 * (q : ℝ) + (sumChi36Nat r : ℝ) := by
    exact_mod_cast (show sumChi36Nat k = 24 * q + sumChi36Nat r by
      rw [show k = 36 * q + r by omega, hmul])
  constructor <;> linarith [Nat.floor_le ht, Nat.lt_floor_add_one t]

private lemma sum_Ioc_chi36_div_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, chi36 n / (n : ℝ) ≤
      ((2 / 3 : ℝ) * b + 4 / 3) / b - (∑ n ∈ Finset.Icc 0 ⌊a⌋₊, chi36 n) / a +
        (2 / 3 : ℝ) * Real.log (b / a) + (4 / 3 : ℝ) * (1 / a - 1 / b) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hinv2_cont : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.Icc a b) :=
    ContinuousOn.inv₀ (continuousOn_pow 2) fun t ht ↦ (pow_pos (by linarith [ht.1] : 0 < t) 2).ne'
  have habel := sum_mul_eq_sub_sub_integral_mul chi36 (f := fun t : ℝ ↦ t⁻¹) ha0.le hab
    (fun t ht ↦ differentiableAt_inv (by linarith [ht.1]))
    (hinv2_cont.neg.integrableOn_Icc.congr_fun
      (fun t ht ↦ (hasDerivAt_inv (by linarith [ht.1])).deriv.symm) measurableSet_Icc)
  rw [show ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, chi36 n / (n : ℝ) =
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (k : ℝ)⁻¹ * chi36 k from
      Finset.sum_congr rfl fun k _ ↦ by ring, habel,
    show ∫ t in Set.Ioc a b, deriv (fun t : ℝ ↦ t⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, chi36 k =
      -(∫ t in a..b, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, chi36 k) / t ^ 2) by
      rw [intervalIntegral.integral_of_le hab, ← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [(hasDerivAt_inv (by linarith [ht.1])).deriv]; ring,
    sub_neg_eq_add]
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ ((2 / 3 : ℝ) * t + 4 / 3) / t ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hab]
      exact ContinuousOn.div (by fun_prop) (continuousOn_pow 2)
        fun t ht ↦ (pow_pos (by linarith [ht.1] : 0 < t) 2).ne')
  have hint_le : ∫ t in a..b, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, chi36 k) / t ^ 2 ≤
      ∫ t in a..b, ((2 / 3 : ℝ) * t + 4 / 3) / t ^ 2 :=
    intervalIntegral.integral_mono_on hab
      (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
          exact (integrableOn_mul_sum_Icc chi36 ha0.le hinv2_cont.integrableOn_Icc).congr_fun
            (fun t _ ↦ by ring) measurableSet_Icc)
      hint_rhs fun t ht ↦ div_le_div_of_nonneg_right
        (sum_Icc_chi36_floor_bounds (by linarith [ht.1])).2 (by positivity)
  have hint_eval : ∫ t in a..b, ((2 / 3 : ℝ) * t + 4 / 3) / t ^ 2 =
      (2 / 3 : ℝ) * Real.log (b / a) + (4 / 3 : ℝ) * (1 / a - 1 / b) := by
    have hd : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ ↦ (2 / 3 : ℝ) * Real.log x - (4 / 3 : ℝ) * x⁻¹)
          (((2 / 3 : ℝ) * t + 4 / 3) / t ^ 2) t := by
      intro t ht; rw [Set.uIcc_of_le hab] at ht; have ht0 : 0 < t := by linarith [ht.1]
      exact (((Real.hasDerivAt_log ht0.ne').const_mul (2 / 3 : ℝ)).sub
        ((hasDerivAt_inv ht0.ne').const_mul (4 / 3 : ℝ))).congr_deriv
        (by field_simp [ht0.ne']; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_rhs,
      Real.log_div hb0.ne' ha0.ne']; ring
  have hb_top : b⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊b⌋₊, chi36 k ≤ ((2 / 3 : ℝ) * b + 4 / 3) / b := by
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (sum_Icc_chi36_floor_bounds hb0.le).2 hb0.le
  linarith [show a⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊a⌋₊, chi36 k = (∑ k ∈ Finset.Icc 0 ⌊a⌋₊, chi36 k) / a
    by ring]

/-- Explicit bound on the tail sum $\sum_{\lfloor u \rfloor_+ < n \le \lfloor v \rfloor_+}
|\mu(n)| / n \le \frac{2}{3} \log(v / u) + \frac{8}{3 u}$ for $1 \le u \le v$. -/
theorem sum_Ioc_abs_moebius_div_le {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, |(μ n : ℝ)| / (n : ℝ) ≤
      (2 / 3 : ℝ) * Real.log (v / u) + 8 / (3 * u) := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have h1 : ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, |(μ n : ℝ)| / (n : ℝ) ≤
      ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, chi36 n / (n : ℝ) :=
    Finset.sum_le_sum fun n _ ↦
      div_le_div_of_nonneg_right (abs_moebius_le_chi36 n) (Nat.cast_nonneg n)
  have hlo_div : ((2 / 3 : ℝ) * u - 4 / 3) / u ≤ (∑ n ∈ Finset.Icc 0 ⌊u⌋₊, chi36 n) / u :=
    div_le_div_of_nonneg_right (sum_Icc_chi36_floor_bounds hu0.le).1 hu0.le
  have halg : ((2 / 3 : ℝ) * v + 4 / 3) / v - ((2 / 3 : ℝ) * u - 4 / 3) / u +
      (2 / 3 : ℝ) * Real.log (v / u) + (4 / 3 : ℝ) * (1 / u - 1 / v) =
      (2 / 3 : ℝ) * Real.log (v / u) + 8 / (3 * u) := by field_simp; ring
  linarith [sum_Ioc_chi36_div_le hu huv]

private lemma log_one_add_div_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log ((1 + t) / (1 - t)) ∧
      Real.log ((1 + t) / (1 - t)) ≤ 2 * t / (1 - t ^ 2) := by
  have hcont_mid : ContinuousOn (fun u : ℝ ↦ 2 / (1 - u ^ 2)) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht0]
    exact continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2)) fun u hu ↦ by
      have hu1 : u < 1 := hu.2.trans_lt ht1; nlinarith [hu.1]
  have hint_eq : Real.log ((1 + t) / (1 - t)) = ∫ u in (0 : ℝ)..t, 2 / (1 - u ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ Real.log ((1 + u) / (1 - u))) ?_ hcont_mid.intervalIntegrable]
    · simp
    · intro u hu; rw [Set.uIcc_of_le ht0, Set.mem_Icc] at hu
      have hu1 : u < 1 := hu.2.trans_lt ht1
      have h1p : 0 < 1 + u := by linarith [hu.1]
      have h1m : 0 < 1 - u := by linarith
      have hd_rat : HasDerivAt (fun x ↦ (1 + x) / (1 - x)) (2 / (1 - u) ^ 2) u :=
        (((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)).div
          ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)) h1m.ne').congr_deriv
          (by simp only [Pi.add_apply, Pi.sub_apply]; field_simp [h1m.ne']; ring)
      exact (hd_rat.log (div_pos h1p h1m).ne').congr_deriv
        (by have hden : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1]
            field_simp [h1p.ne', h1m.ne', hden]; ring)
  rw [hint_eq]
  refine ⟨?_, ?_⟩
  · have h2 : (∫ _ in (0 : ℝ)..t, (2 : ℝ)) = 2 * t := by simp [mul_comm]
    rw [← h2]
    exact intervalIntegral.integral_mono_on ht0 intervalIntegrable_const
      hcont_mid.intervalIntegrable fun u hu ↦ by
        have hu1 : u < 1 := hu.2.trans_lt ht1
        rw [le_div_iff₀ (by nlinarith [hu.1])]; nlinarith [sq_nonneg u]
  · have h2 : (∫ _ in (0 : ℝ)..t, 2 / (1 - t ^ 2)) = 2 * t / (1 - t ^ 2) := by
      simp [mul_div_assoc]; ring
    rw [← h2]
    exact intervalIntegral.integral_mono_on ht0 hcont_mid.intervalIntegrable
      intervalIntegrable_const fun u hu ↦ by
        have hu1 : u < 1 := hu.2.trans_lt ht1
        rw [div_le_div_iff₀ (by nlinarith [hu.1]) (by nlinarith)]; nlinarith [hu.1, hu.2]

private lemma log_succ_sub_log_eq {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) =
      Real.log ((1 + 1 / (2 * (m : ℝ) + 1)) / (1 - 1 / (2 * (m : ℝ) + 1))) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [← Real.log_div (by positivity) hm0.ne']; congr 1
  have h1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 1 - 1 / (2 * (m : ℝ) + 1) ≠ 0 := by
    have : 1 / (2 * (m : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  push_cast; field_simp [hm0.ne', h1, h2]; ring

private lemma log_nat_ge_sum_rat (k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ Finset.Ico 1 k, (2 : ℚ) / (2 * (j : ℚ) + 1) : ℚ) ≤ Real.log (k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hx1 : (1 : ℝ) / (2 * (m : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hstep : (2 : ℝ) / (2 * (m : ℝ) + 1) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      rw [log_succ_sub_log_eq hm,
        show (2 : ℝ) / (2 * (m : ℝ) + 1) = 2 * (1 / (2 * (m : ℝ) + 1)) by ring]
      exact (log_one_add_div_one_sub_bounds (by positivity) hx1).1
    rw [Finset.sum_Ico_succ_top hm, Rat.cast_add,
      show (((2 : ℚ) / (2 * (m : ℚ) + 1) : ℚ) : ℝ) = (2 : ℝ) / (2 * (m : ℝ) + 1) by push_cast; rfl]
    linarith

private def chi36HarmRat (k : ℕ) : ℚ := ∑ n ∈ Finset.Icc 1 k, (chi36Nat n : ℚ) / (n : ℚ)

private def logLoRat (k : ℕ) : ℚ := ∑ j ∈ Finset.Ico 1 k, (2 : ℚ) / (2 * (j : ℚ) + 1)

private lemma chi36HarmRat_le_small :
    ∀ k ∈ Finset.Icc 1 36, chi36HarmRat k ≤ (2 / 3 : ℚ) * logLoRat k + 6 / 5 := by decide +kernel

private lemma chi36HarmRat_36_bound :
    chi36HarmRat 36 - (2 / 3 : ℚ) * logLoRat 36 + 1 / 27 ≤ 6 / 5 := by decide +kernel

/-- Explicit bound $\sum_{1 \le n \le \lfloor v \rfloor_+} |\mu(n)| / n \le
\frac{2}{3} \log v + \frac{6}{5}$ for all $v \ge 1$. -/
theorem sum_abs_moebius_div_le {v : ℝ} (hv : 1 ≤ v) :
    ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, |(μ n : ℝ)| / (n : ℝ) ≤ (2 / 3 : ℝ) * Real.log v + 6 / 5 := by
  have h1 : ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, |(μ n : ℝ)| / (n : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, chi36 n / (n : ℝ) :=
    Finset.sum_le_sum fun n _ ↦
      div_le_div_of_nonneg_right (abs_moebius_le_chi36 n) (Nat.cast_nonneg n)
  have hrat_eq : ∀ k : ℕ, ∑ n ∈ Finset.Icc 1 k, chi36 n / (n : ℝ) = (chi36HarmRat k : ℝ) :=
    fun k ↦ by simp only [chi36HarmRat, chi36, Rat.cast_sum, Rat.cast_div, Rat.cast_natCast]
  by_cases hv36 : v < 36
  · have hfl_pos : 1 ≤ ⌊v⌋₊ := (Nat.one_le_floor_iff v).mpr hv
    have hfl_le : ⌊v⌋₊ ≤ 36 := by
      have : ⌊v⌋₊ < 36 := (Nat.floor_lt (by linarith)).mpr (by norm_cast); omega
    have hqR : (chi36HarmRat ⌊v⌋₊ : ℝ) ≤ (2 / 3 : ℝ) * (logLoRat ⌊v⌋₊ : ℝ) + 6 / 5 := by
      simpa using Rat.cast_le (K := ℝ).mpr
        (chi36HarmRat_le_small ⌊v⌋₊ (Finset.mem_Icc.mpr ⟨hfl_pos, hfl_le⟩))
    have hlog1 : (logLoRat ⌊v⌋₊ : ℝ) ≤ Real.log (⌊v⌋₊ : ℝ) := log_nat_ge_sum_rat ⌊v⌋₊ hfl_pos
    rw [hrat_eq] at h1
    linarith [Real.log_le_log (by exact_mod_cast hfl_pos)
      (Nat.floor_le (by linarith : (0 : ℝ) ≤ v))]
  · push Not at hv36
    have hsplit := sum_Icc_split (Nat.le_floor (by exact_mod_cast hv36)) (fun n ↦ chi36 n / (n : ℝ))
    have htail := sum_Ioc_chi36_div_le (a := (36 : ℝ)) (b := v) (by norm_num) hv36
    rw [show ⌊(36 : ℝ)⌋₊ = 36 by norm_num, sum_Icc_zero_chi36_eq, sumChi36Nat_36] at htail
    have htail_simp : ((2 / 3 : ℝ) * v + 4 / 3) / v - ((24 : ℕ) : ℝ) / 36 +
        (2 / 3 : ℝ) * Real.log (v / 36) + (4 / 3 : ℝ) * (1 / 36 - 1 / v) =
        (2 / 3 : ℝ) * Real.log v - (2 / 3 : ℝ) * Real.log 36 + 1 / 27 := by
      rw [Real.log_div (by linarith) (by norm_num)]; push_cast; field_simp; ring
    have hlog36 : (logLoRat 36 : ℝ) ≤ Real.log ((36 : ℕ) : ℝ) := log_nat_ge_sum_rat 36 (by decide)
    have h36R : (chi36HarmRat 36 : ℝ) - (2 / 3 : ℝ) * (logLoRat 36 : ℝ) + 1 / 27 ≤ 6 / 5 := by
      simpa using Rat.cast_le (K := ℝ).mpr chi36HarmRat_36_bound
    rw [hsplit, hrat_eq 36] at h1; norm_num at hlog36; linarith

private def sqrtInvUp (n : ℕ) : ℕ := Nat.sqrt ((1000000 + n - 1) / n - 1) + 1

private def chi36SqrtUpSum (k : ℕ) : ℕ := ∑ n ∈ Finset.Icc 1 k, chi36Nat n * sqrtInvUp n

private lemma chi36SqrtUpSum_small :
    ∀ k ∈ Finset.Icc 1 36, 9 * chi36SqrtUpSum k ^ 2 ≤ 16000000 * k := by decide +kernel

private lemma chi36SqrtUpSum_36_bound : 9 * chi36SqrtUpSum 36 ≤ 70000 := by decide +kernel

private lemma sum_Icc_chi36_div_sqrt_le_up (k : ℕ) :
    ∑ n ∈ Finset.Icc 1 k, chi36 n / Real.sqrt (n : ℝ) ≤ (chi36SqrtUpSum k : ℝ) / 1000 := by
  rw [chi36SqrtUpSum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsq : 1000000 ≤ sqrtInvUp n ^ 2 * n := by
    have hq : 1 ≤ (1000000 + n - 1) / n := by rw [Nat.le_div_iff_mul_le hn1]; omega
    have h1 : (1000000 + n - 1) / n ≤ sqrtInvUp n ^ 2 := by
      have hlt : (1000000 + n - 1) / n - 1 < sqrtInvUp n * sqrtInvUp n := Nat.lt_succ_sqrt _
      rw [sq]; omega
    have h2 : 1000000 ≤ ((1000000 + n - 1) / n) * n := by
      have := Nat.div_add_mod (1000000 + n - 1) n; have := Nat.mod_lt (1000000 + n - 1) hn1
      have := Nat.mul_comm n ((1000000 + n - 1) / n); omega
    exact h2.trans (Nat.mul_le_mul_right n h1)
  have hle : (1 : ℝ) / Real.sqrt (n : ℝ) ≤ (sqrtInvUp n : ℝ) / 1000 := by
    have hsqR : (1000 : ℝ) ^ 2 ≤ ((sqrtInvUp n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn0.le]; norm_num; exact_mod_cast hsq
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn0) (by norm_num)]
    nlinarith [show 0 ≤ (sqrtInvUp n : ℝ) * Real.sqrt (n : ℝ) by positivity]
  rw [chi36, Nat.cast_mul, mul_div_assoc,
    show (chi36Nat n : ℝ) / Real.sqrt (n : ℝ) = (chi36Nat n : ℝ) * (1 / Real.sqrt (n : ℝ)) by ring]
  exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)

/-- Explicit bound $\sum_{1 \le n \le \lfloor v \rfloor_+} |\mu(n)| / \sqrt{n} \le
\frac{4}{3} \sqrt{v}$ for all $v \ge 1$. -/
theorem sum_abs_moebius_div_sqrt_le {v : ℝ} (hv : 1 ≤ v) :
    ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, |(μ n : ℝ)| / Real.sqrt (n : ℝ) ≤ (4 / 3 : ℝ) * Real.sqrt v := by
  have h1 : ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, |(μ n : ℝ)| / Real.sqrt (n : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, chi36 n / Real.sqrt (n : ℝ) :=
    Finset.sum_le_sum fun n _ ↦
      div_le_div_of_nonneg_right (abs_moebius_le_chi36 n) (Real.sqrt_nonneg _)
  by_cases hv36 : v < 36
  · have hfl_pos : 1 ≤ ⌊v⌋₊ := (Nat.one_le_floor_iff v).mpr hv
    have hfl_le : ⌊v⌋₊ ≤ 36 := by
      have : ⌊v⌋₊ < 36 := (Nat.floor_lt (by linarith)).mpr (by norm_cast); omega
    have hsqR : (9 : ℝ) * (chi36SqrtUpSum ⌊v⌋₊ : ℝ) ^ 2 ≤ 16000000 * (⌊v⌋₊ : ℝ) := by
      exact_mod_cast chi36SqrtUpSum_small ⌊v⌋₊ (Finset.mem_Icc.mpr ⟨hfl_pos, hfl_le⟩)
    have hrhs_sq : ((4 / 3 : ℝ) * Real.sqrt (⌊v⌋₊ : ℝ)) ^ 2 = (16 / 9 : ℝ) * (⌊v⌋₊ : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    have hle_fl : (chi36SqrtUpSum ⌊v⌋₊ : ℝ) / 1000 ≤ (4 / 3 : ℝ) * Real.sqrt (⌊v⌋₊ : ℝ) := by
      nlinarith [Real.sqrt_nonneg (⌊v⌋₊ : ℝ), Nat.cast_nonneg (α := ℝ) (chi36SqrtUpSum ⌊v⌋₊)]
    linarith [sum_Icc_chi36_div_sqrt_le_up ⌊v⌋₊,
      Real.sqrt_le_sqrt (Nat.floor_le (by linarith : (0 : ℝ) ≤ v))]
  · push Not at hv36
    have hv0 : 0 < v := by linarith
    have hsplit := sum_Icc_split (Nat.le_floor (by exact_mod_cast hv36))
      (fun n ↦ chi36 n / Real.sqrt (n : ℝ))
    have hhead : ∑ n ∈ Finset.Icc 1 36, chi36 n / Real.sqrt (n : ℝ) ≤ 70 / 9 := by
      have h36 : (9 : ℝ) * (chi36SqrtUpSum 36 : ℝ) ≤ 70000 := by
        exact_mod_cast chi36SqrtUpSum_36_bound
      linarith [sum_Icc_chi36_div_sqrt_le_up 36]
    have hderiv_rpow : ∀ t ∈ Set.Icc (36 : ℝ) v,
        HasDerivAt (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) t := by
      intro t ht; have ht0 : 0 < t := by linarith [ht.1]
      convert Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht0.ne') using 1; norm_num
    have hrpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ))) (Set.Icc (36 : ℝ) v) :=
      ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (by linarith [ht.1])
    have habel := sum_mul_eq_sub_sub_integral_mul chi36 (f := fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))
      (a := 36) (b := v) (by norm_num) hv36 (fun t ht ↦ (hderiv_rpow t ht).differentiableAt)
      ((continuousOn_const.mul hrpow_cont).integrableOn_Icc.congr_fun
        (fun t ht ↦ (hderiv_rpow t ht).deriv.symm) measurableSet_Icc)
    have hsqrt36 : Real.sqrt (36 : ℝ) = 6 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show ∑ n ∈ Finset.Ioc 36 ⌊v⌋₊, chi36 n / Real.sqrt (n : ℝ) =
        ∑ k ∈ Finset.Ioc ⌊(36 : ℝ)⌋₊ ⌊v⌋₊, (k : ℝ) ^ (-(1 / 2 : ℝ)) * chi36 k by
        rw [show ⌊(36 : ℝ)⌋₊ = 36 by norm_num]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk0 : (0 : ℝ) < (k : ℝ) := by
          have := (Finset.mem_Ioc.mp hk).1; exact_mod_cast (by omega : 0 < k)
        rw [Real.rpow_neg hk0.le, ← Real.sqrt_eq_rpow]; ring,
      habel,
      show ∫ t in Set.Ioc (36 : ℝ) v,
          deriv (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, chi36 k =
        -((1 / 2 : ℝ) *
          ∫ t in (36 : ℝ)..v, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, chi36 k) * t ^ (-(3 / 2 : ℝ))) by
        rw [intervalIntegral.integral_of_le hv36, ← integral_const_mul, ← integral_neg]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
          rw [(hderiv_rpow t (Set.Ioc_subset_Icc_self ht)).deriv]; ring,
      sub_neg_eq_add,
      show v ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt v by
        rw [Real.rpow_neg hv0.le, ← Real.sqrt_eq_rpow, one_div],
      show (36 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 6 by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, hsqrt36, one_div],
      show ∑ k ∈ Finset.Icc 0 ⌊(36 : ℝ)⌋₊, chi36 k = 24 by
        rw [show ⌊(36 : ℝ)⌋₊ = 36 by norm_num, sum_Icc_zero_chi36_eq, sumChi36Nat_36]; norm_num]
      at hsplit
    have hint_le :
        ∫ t in (36 : ℝ)..v, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, chi36 k) * t ^ (-(3 / 2 : ℝ)) ≤
        ∫ t in (36 : ℝ)..v, ((2 / 3 : ℝ) * t + 4 / 3) * t ^ (-(3 / 2 : ℝ)) :=
      intervalIntegral.integral_mono_on hv36
        (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hv36]
            exact (integrableOn_mul_sum_Icc chi36 (by norm_num)
              hrpow_cont.integrableOn_Icc).congr_fun (fun t _ ↦ by ring) measurableSet_Icc)
        (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hv36]
                                             exact ContinuousOn.mul (by fun_prop) hrpow_cont))
        fun t ht ↦ mul_le_mul_of_nonneg_right (sum_Icc_chi36_floor_bounds (by linarith [ht.1])).2
          (Real.rpow_nonneg (by linarith [ht.1]) _)
    have hint_eval :
        (1 / 2 : ℝ) * ∫ t in (36 : ℝ)..v, ((2 / 3 : ℝ) * t + 4 / 3) * t ^ (-(3 / 2 : ℝ)) =
        (2 / 3 : ℝ) * (Real.sqrt v - 6) + (4 / 3 : ℝ) * (1 / 6 - 1 / Real.sqrt v) := by
      have hdF : ∀ t ∈ Set.uIcc (36 : ℝ) v,
          HasDerivAt (fun x : ℝ ↦ (4 / 3 : ℝ) * x ^ (1 / 2 : ℝ) - (8 / 3 : ℝ) * x ^ (-(1 / 2 : ℝ)))
            (((2 / 3 : ℝ) * t + 4 / 3) * t ^ (-(3 / 2 : ℝ))) t := by
        intro t ht; rw [Set.uIcc_of_le hv36] at ht; have ht0 : 0 < t := by linarith [ht.1]
        convert ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht0.ne')).const_mul
          (4 / 3 : ℝ)).sub ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
          (Or.inl ht0.ne')).const_mul (8 / 3 : ℝ)) using 1
        have hr1 : t * t ^ (-(3 / 2 : ℝ)) = t ^ (-(1 / 2 : ℝ)) := by
          rw [show t * t ^ (-(3 / 2 : ℝ)) = t ^ (1 : ℝ) * t ^ (-(3 / 2 : ℝ)) by rw [Real.rpow_one],
            ← Real.rpow_add ht0]; norm_num
        rw [add_mul, mul_assoc, hr1]; norm_num; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF
        (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hv36]
                                             exact ContinuousOn.mul (by fun_prop) hrpow_cont)),
        Real.rpow_neg hv0.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 36),
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hsqrt36]; ring
    have htop : 1 / Real.sqrt v * ∑ k ∈ Finset.Icc 0 ⌊v⌋₊, chi36 k ≤
        (2 / 3 : ℝ) * Real.sqrt v + (4 / 3 : ℝ) * (1 / Real.sqrt v) := by
      have hle := div_le_div_of_nonneg_right
        (sum_Icc_chi36_floor_bounds hv0.le).2 (Real.sqrt_nonneg v)
      have heq : ((2 / 3 : ℝ) * v + 4 / 3) / Real.sqrt v =
          (2 / 3 : ℝ) * Real.sqrt v + (4 / 3 : ℝ) * (1 / Real.sqrt v) := by
        have hsv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv0).ne'
        field_simp; rw [Real.sq_sqrt hv0.le]
      rw [one_div_mul_eq_div]; linarith
    linarith

/-! ### 3. Balazard's Second-Order Fractional-Part Identity -/

private lemma posLog_div_of_le {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    Real.posLog (a / b) = Real.log (a / b) :=
  Real.posLog_eq_log
    (by rw [abs_of_nonneg (div_nonneg (by linarith) hb.le)]; exact (one_le_div hb).mpr hba)

private lemma posLog_div_of_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) :
    Real.posLog (a / b) = 0 :=
  (Real.posLog_eq_zero_iff _).mpr
    (by rw [abs_of_nonneg (div_nonneg ha hb.le)]; exact (div_le_one hb).mpr hab)

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  have h := IntervalIntegrable.sum s hf
  have heq : (∑ i ∈ s, f i) = (fun x ↦ ∑ i ∈ s, f i x) := by ext x; exact Finset.sum_apply x s f
  rwa [← heq]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert his]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum_fun s hs), ih hs]

private lemma intervalIntegrable_fract_div_sq {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ ↦ (y - (⌊y⌋₊ : ℝ)) / y ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hfl_meas : Measurable (fun y : ℝ ↦ (⌊y⌋₊ : ℝ)) :=
    (measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).comp (measurable_id.nat_floor)
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ (y - (⌊y⌋₊ : ℝ)) / y ^ 2)
      (volume.restrict (Set.Icc a b)) :=
    ((measurable_id.sub hfl_meas).div (measurable_id.pow_const 2)).aestronglyMeasurable
  have hg : IntegrableOn (fun y : ℝ ↦ (1 : ℝ) / y ^ 2) (Set.Icc a b) :=
    ContinuousOn.integrableOn_Icc (continuousOn_const.div (continuousOn_pow 2)
      fun y hy ↦ (pow_pos (by linarith [hy.1] : 0 < y) 2).ne')
  refine hg.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have hy0 : 0 < y := by linarith [hy.1]
  have hfl_le := Nat.floor_le hy0.le
  have hy_lt := Nat.lt_floor_add_one y
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma harmonic_sub_log_sub_gamma_le_half_inv {k : ℕ} (hk : 1 ≤ k) :
    (harmonic k : ℝ) - Real.log (k : ℝ) - Real.eulerMascheroniConstant ≤ 1 / (2 * (k : ℝ)) := by
  set b : ℕ → ℝ := fun n ↦ (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) -
    1 / (2 * ((n + 1 : ℕ) : ℝ))
  have hb_mono : Monotone b := monotone_nat_of_le_succ fun n ↦ by
    set m : ℕ := n + 1; have hm1 : 1 ≤ m := by omega
    have hmR : (0 : ℝ) < (m : ℝ) := by positivity
    set t : ℝ := 1 / (2 * (m : ℝ) + 1)
    have ht1 : t < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hub := (log_one_add_div_one_sub_bounds (by positivity) ht1).2
    have hlog_eq := log_succ_sub_log_eq hm1
    have hrat : 1 / ((m + 1 : ℕ) : ℝ) - 1 / (2 * ((m + 1 : ℕ) : ℝ)) + 1 / (2 * (m : ℝ)) =
        2 * t / (1 - t ^ 2) := by
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2m1_ne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      have h1t2_eq : 1 - t ^ 2 = 4 * (m : ℝ) * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) ^ 2 := by
        dsimp only [t]; field_simp [h2m1_ne]; ring
      rw [h1t2_eq, Nat.cast_add, Nat.cast_one]; dsimp only [t]
      field_simp [hmR.ne', hm1_ne, h2m1_ne]; ring
    have hharm : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) := by
      rw [harmonic_succ]; push_cast; ring
    change (harmonic m : ℝ) - Real.log (m : ℝ) - 1 / (2 * (m : ℝ)) ≤
      (harmonic (m + 1) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) - 1 / (2 * ((m + 1 : ℕ) : ℝ))
    linarith
  have htend_b : Tendsto b atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop (by norm_num))
    simpa [b] using (Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)).sub h0
  have hb_le := ge_of_tendsto htend_b ((eventually_ge_atTop (k - 1)).mono fun _ hn ↦ hb_mono hn)
  simp only [b, show k - 1 + 1 = k by omega] at hb_le; linarith

private lemma sum_Ico_inv_succ_eq_harmonic_sub_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) = (harmonic k : ℝ) - 1 := by
  induction k, hk using Nat.le_induction with
  | base => simp [harmonic]
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih, harmonic_succ]; push_cast; ring

private lemma integral_fract_split {z : ℝ} (hz : 1 ≤ z) (f : ℝ → ℝ → ℝ)
    (hint : ∀ a b, 1 ≤ a → a ≤ b → b ≤ z →
      IntervalIntegrable (fun y ↦ f y (⌊y⌋₊ : ℝ)) volume a b) :
    (∫ y in (1 : ℝ)..z, f y (⌊y⌋₊ : ℝ)) =
      (∑ j ∈ Finset.Ico 1 ⌊z⌋₊, ∫ y in (j : ℝ)..((j + 1 : ℕ) : ℝ), f y (j : ℝ)) +
        ∫ y in (⌊z⌋₊ : ℝ)..z, f y (⌊z⌋₊ : ℝ) := by
  have hz0 : 0 < z := by linarith
  have hk1 : 1 ≤ ⌊z⌋₊ := (Nat.one_le_floor_iff z).mpr hz
  have hk_ge1 : (1 : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast hk1
  have hk_le : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le hz0.le
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint 1 (⌊z⌋₊ : ℝ) (le_refl 1) hk_ge1 hk_le) (hint (⌊z⌋₊ : ℝ) z hk_ge1 hk_le (le_refl z))]
  congr 1
  · have hsum : (∑ j ∈ Finset.Ico 1 ⌊z⌋₊,
          ∫ y in (j : ℝ)..((j + 1 : ℕ) : ℝ), f y (⌊y⌋₊ : ℝ)) =
        ∫ y in (1 : ℝ)..(⌊z⌋₊ : ℝ), f y (⌊y⌋₊ : ℝ) := by
      simpa using intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun j : ℕ ↦ (j : ℝ))
        (f := fun y : ℝ ↦ f y (⌊y⌋₊ : ℝ)) hk1
        (fun j hj ↦ hint (j : ℝ) ((j + 1 : ℕ) : ℝ) (by exact_mod_cast hj.1)
          (by exact_mod_cast Nat.le_succ j)
          ((by exact_mod_cast hj.2 : ((j + 1 : ℕ) : ℝ) ≤ (⌊z⌋₊ : ℝ)).trans hk_le))
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ y : ℝ ∂volume, y ≠ ((j + 1 : ℕ) : ℝ) := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hae] with y hne hy
    rw [Set.uIoc_of_le (by exact_mod_cast Nat.le_succ j)] at hy
    rw [Nat.floor_eq_on_Ico j y ⟨hy.1.le, by simpa using lt_of_le_of_ne hy.2 hne⟩]
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with y hy
    rw [Set.uIoc_of_le hk_le] at hy
    rw [Nat.floor_eq_on_Ico ⌊z⌋₊ y ⟨hy.1.le, hy.2.trans_lt (Nat.lt_floor_add_one z)⟩]

private lemma hasDerivAt_log_sub_const_add_div {c d z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ Real.log t - c + d / t) ((z - d) / z ^ 2) z := by
  have hfun : (fun t : ℝ ↦ Real.log t - c + d * t⁻¹) = (fun t : ℝ ↦ Real.log t - c + d / t) := by
    ext t; rw [div_eq_mul_inv]
  rw [← hfun]
  exact (((Real.hasDerivAt_log hz.ne').sub_const c).add
    ((hasDerivAt_inv hz.ne').const_mul d)).congr_deriv (by field_simp [hz.ne']; ring)

private lemma integral_sub_const_div_sq {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, (y - c) / y ^ 2) = Real.log b - Real.log a + c * (1 / b - 1 / a) := by
  have hd : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ Real.log t - 0 + c / t) ((y - c) / y ^ 2) y := by
    intro y hy; rw [Set.uIcc_of_le hab] at hy
    exact hasDerivAt_log_sub_const_add_div (by linarith [hy.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ContinuousOn.intervalIntegrable (by
    rw [Set.uIcc_of_le hab]
    exact ContinuousOn.div (by fun_prop) (continuousOn_pow 2)
      fun y hy ↦ (pow_pos (by linarith [hy.1] : 0 < y) 2).ne'))]; ring

private lemma integral_fract_div_sq_eq {z : ℝ} (hz : 1 ≤ z) :
    (∫ y in (1 : ℝ)..z, (y - (⌊y⌋₊ : ℝ)) / y ^ 2) =
      Real.log z - (harmonic ⌊z⌋₊ : ℝ) + (⌊z⌋₊ : ℝ) / z := by
  have hz0 : 0 < z := by linarith
  set k : ℕ := ⌊z⌋₊
  have hk1 : 1 ≤ k := (Nat.one_le_floor_iff z).mpr hz
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_le : (k : ℝ) ≤ z := Nat.floor_le hz0.le
  rw [integral_fract_split hz (fun y c ↦ (y - c) / y ^ 2)
    (fun _ _ ha hab _ ↦ intervalIntegrable_fract_div_sq ha hab)]
  have hterm : (∑ j ∈ Finset.Ico 1 k, ∫ y in (j : ℝ)..((j + 1 : ℕ) : ℝ), (y - (j : ℝ)) / y ^ 2) =
      ∑ j ∈ Finset.Ico 1 k,
        ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) - 1 / ((j + 1 : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      rw [integral_sub_const_div_sq hj0 (by exact_mod_cast Nat.le_succ j)]
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hj0.ne', hj1]; ring
  rw [hterm, Finset.sum_sub_distrib, Finset.sum_Ico_sub (fun j : ℕ ↦ Real.log (j : ℝ)) hk1,
    sum_Ico_inv_succ_eq_harmonic_sub_one hk1, integral_sub_const_div_sq hk0 hk_le]
  simp only [Nat.cast_one, Real.log_one]; field_simp [hk0.ne', hz0.ne']; ring

/-- Fractional-part integral upper bound $\int_1^b \frac{y - \lfloor y \rfloor_+}{y^2}\,dy \le
1 - \gamma$ for all $b \ge 1$. -/
theorem integral_fract_div_sq_le_one_sub_gamma {b : ℝ} (hb : 1 ≤ b) :
    (∫ y in (1 : ℝ)..b, (y - (⌊y⌋₊ : ℝ)) / y ^ 2) ≤ 1 - Real.eulerMascheroniConstant := by
  rw [integral_fract_div_sq_eq hb]
  set k : ℕ := ⌊b⌋₊
  have hk1 : 1 ≤ k := (Nat.one_le_floor_iff b).mpr hb
  have hb_lt : b < (k : ℝ) + 1 := Nat.lt_floor_add_one b
  set h : ℝ → ℝ := fun z ↦ Real.log z - (harmonic k : ℝ) + (k : ℝ) / z
  have hderiv : ∀ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), HasDerivAt h ((z - (k : ℝ)) / z ^ 2) z :=
    fun z hz ↦ hasDerivAt_log_sub_const_add_div
      (by linarith [hz.1, (by exact_mod_cast hk1 : (1 : ℝ) ≤ (k : ℝ))])
  have hle_top : h b ≤ h ((k : ℝ) + 1) :=
    (monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hderiv z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by rw [(hderiv z (interior_subset hz)).deriv]
                     exact div_nonneg (by linarith [(interior_subset hz).1]) (by positivity)))
      ⟨Nat.floor_le (by linarith), hb_lt.le⟩ ⟨by linarith, le_refl _⟩ hb_lt.le
  have htop_eq : h ((k : ℝ) + 1) = 1 + Real.log ((k + 1 : ℕ) : ℝ) - (harmonic (k + 1) : ℝ) := by
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [h, harmonic_succ, Nat.cast_add, Nat.cast_one]; push_cast; field_simp [hk1_ne]; ring
  have hgam :
      Real.eulerMascheroniConstant < (harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
    simpa [Real.eulerMascheroniSeq'] using
      Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (k + 1)
  change h b ≤ 1 - Real.eulerMascheroniConstant; linarith

/-- Fractional-part integral tail bound $\int_a^b \frac{y - \lfloor y \rfloor_+}{y^2}\,dy \le
\frac{1}{2 \lfloor a \rfloor_+}$ for all $1 \le a \le b$. -/
theorem integral_fract_div_sq_Icc_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ y in a..b, (y - (⌊y⌋₊ : ℝ)) / y ^ 2) ≤ 1 / (2 * (⌊a⌋₊ : ℝ)) := by
  set k : ℕ := ⌊a⌋₊
  have hk1 : 1 ≤ k := (Nat.one_le_floor_iff a).mpr ha
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_le_a : (k : ℝ) ≤ a := Nat.floor_le (by linarith)
  have hnonneg : 0 ≤ ∫ y in (k : ℝ)..a, (y - (⌊y⌋₊ : ℝ)) / y ^ 2 :=
    intervalIntegral.integral_nonneg hk_le_a fun y hy ↦
      div_nonneg (by linarith [Nat.floor_le (by linarith [hy.1] : 0 ≤ y)]) (by positivity)
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_fract_div_sq hk_ge1 hk_le_a) (intervalIntegrable_fract_div_sq ha hab)
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_fract_div_sq (le_refl 1) hk_ge1)
    (intervalIntegrable_fract_div_sq hk_ge1 (hk_le_a.trans hab))
  have h1k := integral_fract_div_sq_eq hk_ge1
  rw [Nat.floor_natCast k, div_self (by positivity : (k : ℝ) ≠ 0)] at h1k
  linarith [integral_fract_div_sq_le_one_sub_gamma (ha.trans hab),
    harmonic_sub_log_sub_gamma_le_half_inv hk1]

private noncomputable def balazardKernel (z : ℝ) : ℝ :=
  ∫ y in (1 : ℝ)..z, ((y - (⌊y⌋₊ : ℝ)) / y ^ 2) * Real.log (z / y)

private lemma intervalIntegrable_fract_div_sq_mul_log {z a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbz : b ≤ z) :
    IntervalIntegrable (fun y : ℝ ↦ ((y - (⌊y⌋₊ : ℝ)) / y ^ 2) * Real.log (z / y)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
    (intervalIntegrable_fract_div_sq ha hab)).mul_continuousOn
    (ContinuousOn.log (continuousOn_const.div continuousOn_id fun y hy ↦
      ne_of_gt (show 0 < y by linarith [hy.1]))
      fun y hy ↦ (div_pos (by linarith [hy.2]) (by linarith [hy.1])).ne') isCompact_Icc

private lemma integral_sub_const_div_sq_mul_log {z a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbz : b ≤ z) :
    (∫ y in a..b, ((y - c) / y ^ 2) * Real.log (z / y)) =
      (-(Real.log (z / b) ^ 2 / 2) + c * (Real.log (z / b) - 1) / b) -
        (-(Real.log (z / a) ^ 2 / 2) + c * (Real.log (z / a) - 1) / a) := by
  have hz0 : 0 < z := by linarith
  have hd : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ -(Real.log (z / t) ^ 2 / 2) + c * (Real.log (z / t) - 1) / t)
        (((y - c) / y ^ 2) * Real.log (z / y)) y := by
    intro y hy; rw [Set.uIcc_of_le hab] at hy; have hy0 : 0 < y := by linarith [hy.1]
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (z / t)) (-y⁻¹) y := by
      have hlog_eq :
          (fun t : ℝ ↦ Real.log (z / t)) =ᶠ[𝓝 y] (fun t : ℝ ↦ Real.log z - Real.log t) := by
        filter_upwards [lt_mem_nhds hy0] with t ht; rw [Real.log_div hz0.ne' ht.ne']
      exact (((hasDerivAt_const y (Real.log z)).sub
        (Real.hasDerivAt_log hy0.ne')).congr_of_eventuallyEq hlog_eq).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(Real.log (z / t) ^ 2 / 2)) (Real.log (z / y) / y) y :=
      (((hd_log.pow 2).div_const 2).neg).congr_deriv (by field_simp [hy0.ne']; ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ c * (Real.log (z / t) - 1) / t)
        (-(c * Real.log (z / y) / y ^ 2)) y :=
      (((hd_log.sub_const 1).const_mul c).div (hasDerivAt_id' y) hy0.ne').congr_deriv
        (by field_simp [hy0.ne']; ring)
    exact (hd1.add hd2).congr_deriv (by field_simp [hy0.ne']; ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ContinuousOn.intervalIntegrable (by
    rw [Set.uIcc_of_le hab]
    exact ContinuousOn.mul
      (ContinuousOn.div (by fun_prop) (continuousOn_pow 2)
        fun y hy ↦ (pow_pos (by linarith [hy.1] : 0 < y) 2).ne')
      (ContinuousOn.log (continuousOn_const.div continuousOn_id fun y hy ↦
        ne_of_gt (show 0 < y by linarith [hy.1]))
        fun y hy ↦ (div_pos hz0 (by linarith [hy.1])).ne')))

private lemma sum_Icc_eq_first_add_Ico_succ {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    f 1 + ∑ j ∈ Finset.Ico 1 k, f (j + 1) = ∑ j ∈ Finset.Icc 1 k, f j := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, Finset.sum_Icc_succ_top (by omega)]; linarith

private lemma balazardKernel_eq {z : ℝ} (hz : 1 ≤ z) :
    balazardKernel z =
      (1 / 2 : ℝ) * Real.log z ^ 2 -
        (∑ j ∈ Finset.Icc 1 ⌊z⌋₊, Real.log (z / (j : ℝ)) / (j : ℝ)) +
        (harmonic ⌊z⌋₊ : ℝ) - (⌊z⌋₊ : ℝ) / z := by
  have hz0 : 0 < z := by linarith
  set k : ℕ := ⌊z⌋₊
  have hk1 : 1 ≤ k := (Nat.one_le_floor_iff z).mpr hz
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_le : (k : ℝ) ≤ z := Nat.floor_le hz0.le
  rw [balazardKernel, integral_fract_split hz (fun y c ↦ ((y - c) / y ^ 2) * Real.log (z / y))
    (fun _ _ ha hab hbz ↦ intervalIntegrable_fract_div_sq_mul_log ha hab hbz)]
  have hterm : (∑ j ∈ Finset.Ico 1 k,
        ∫ y in (j : ℝ)..((j + 1 : ℕ) : ℝ), ((y - (j : ℝ)) / y ^ 2) * Real.log (z / y)) =
      ∑ j ∈ Finset.Ico 1 k,
        (((-(Real.log (z / ((j + 1 : ℕ) : ℝ)) ^ 2 / 2) - -(Real.log (z / (j : ℝ)) ^ 2 / 2)) +
          ((Real.log (z / ((j + 1 : ℕ) : ℝ)) - 1) - (Real.log (z / (j : ℝ)) - 1))) -
          (Real.log (z / ((j + 1 : ℕ) : ℝ)) / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      rw [integral_sub_const_div_sq_mul_log hj0 (by exact_mod_cast Nat.le_succ j)
        ((by exact_mod_cast (Finset.mem_Ico.mp hj).2 : ((j + 1 : ℕ) : ℝ) ≤ k).trans hk_le)]
      have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hj0.ne', hj1_ne]; ring
  rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_Ico_sub (fun j : ℕ ↦ -(Real.log (z / (j : ℝ)) ^ 2 / 2)) hk1,
    Finset.sum_Ico_sub (fun j : ℕ ↦ Real.log (z / (j : ℝ)) - 1) hk1,
    Finset.sum_sub_distrib, sum_Ico_inv_succ_eq_harmonic_sub_one hk1,
    integral_sub_const_div_sq_mul_log hk0 hk_le (le_refl z), div_self hz0.ne', Real.log_one]
  have hlog_sum := sum_Icc_eq_first_add_Ico_succ hk1 (fun j : ℕ ↦ Real.log (z / (j : ℝ)) / (j : ℝ))
  simp only [Nat.cast_one, div_one] at hlog_sum ⊢
  have htail_alg : (-(0 ^ 2 / 2) + (k : ℝ) * (0 - 1) / z) -
      (-(Real.log (z / (k : ℝ)) ^ 2 / 2) + (k : ℝ) * (Real.log (z / (k : ℝ)) - 1) / (k : ℝ)) =
      Real.log (z / (k : ℝ)) ^ 2 / 2 - Real.log (z / (k : ℝ)) + 1 - (k : ℝ) / z := by
    field_simp [hk0.ne', hz0.ne']; ring
  linarith

private lemma natFloor_div_natCast_eq {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    ⌊x / (n : ℝ)⌋₊ = ⌊x⌋₊ / n := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hn]
    exact Nat.le_floor (by
      exact_mod_cast (le_div_iff₀ hn0).mp (Nat.floor_le (div_nonneg hx hn0.le)))
  · rw [Nat.le_floor_iff (div_nonneg hx hn0.le), le_div_iff₀ hn0]
    exact (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ n : ((⌊x⌋₊ / n : ℕ) : ℝ) * n ≤ ⌊x⌋₊).trans
      (Nat.floor_le hx)

private lemma sum_Icc_div_mul_conv {x : ℝ} (hx : 0 ≤ x) (F : ℕ → ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ j ∈ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊, F n j) =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ∑ n ∈ k.divisors, F n (k / n) := by
  have h1 : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ j ∈ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊, F n j) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ j ∈ Finset.Icc 1 (⌊x⌋₊ / n), F n j :=
    Finset.sum_congr rfl fun n hn ↦ by rw [natFloor_div_natCast_eq hx (Finset.mem_Icc.mp hn).1]
  rw [h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.1 * p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1 / q.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    have hn1 : 1 ≤ p.1 := hp.1.1; have hj1 : 1 ≤ p.2 := hp.2.1
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (by positivity),
      by linarith [(Nat.le_div_iff_mul_le hn1).mp hp.2.2, Nat.mul_comm p.2 p.1]⟩,
      dvd_mul_right p.1 p.2, by positivity⟩
  · intro q hq; simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
    have hq2_pos : 1 ≤ q.2 := Nat.pos_of_dvd_of_pos hq.2.1 hq.1.1
    exact ⟨⟨hq2_pos, (Nat.le_of_dvd hq.1.1 hq.2.1).trans hq.1.2⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd hq.1.1 hq.2.1) hq2_pos, Nat.div_le_div_right hq.1.2⟩⟩
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left p.2 hp.1.1))
  · intro q hq; simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq
    exact Sigma.ext (Nat.mul_div_cancel' hq.2.1) (heq_of_eq rfl)
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    rw [Nat.mul_div_cancel_left p.2 hp.1.1]

private lemma sum_moebius_div_mul_sum_Icc {x : ℝ} (hx : 1 ≤ x) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (μ n : ℝ) / (n : ℝ) * ∑ j ∈ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊, f (n * j) / (j : ℝ)) = f 1 := by
  have hfl1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hrewrite :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (μ n : ℝ) / (n : ℝ) * ∑ j ∈ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊, f (n * j) / (j : ℝ)) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ∑ j ∈ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊, (μ n : ℝ) * (f (n * j) / ((n * j : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.cast_mul]; ring
  have hlhs :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (μ n : ℝ) / (n : ℝ) * ∑ j ∈ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊, f (n * j) / (j : ℝ)) =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (∑ n ∈ k.divisors, (μ n : ℝ)) * (f k / (k : ℝ)) := by
    rw [hrewrite, sum_Icc_div_mul_conv (by linarith)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hn).1]
  have hite :
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (∑ n ∈ k.divisors, (μ n : ℝ)) * (f k / (k : ℝ))) =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, if k = 1 then f k / (k : ℝ) else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      have h := congr_arg (fun F : ArithmeticFunction ℤ ↦ (F k : ℝ))
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [mul_comm, ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] at h
      have h' : (∑ n ∈ k.divisors, (μ n : ℝ)) = if k = 1 then 1 else 0 := by
        simpa [Int.cast_sum] using h
      rw [h']; split_ifs <;> simp
  rw [hlhs, hite, Finset.sum_ite_eq']; simp [Finset.mem_Icc, hfl1]

private lemma checkMoebiusSum_eq_sum {x : ℝ} {k : ℕ} :
    ArithmeticFunction.checkMoebiusSum 1 k x 1 =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / (n : ℝ) * Real.log (x / (n : ℝ)) ^ k := by
  rw [ArithmeticFunction.checkMoebiusSum_apply,
    show (Finset.Icc 1 ⌊x⌋₊).filter (Nat.Coprime · 1) = Finset.Icc 1 ⌊x⌋₊ by ext n; simp]
  exact Finset.sum_congr rfl fun n _ ↦ by simp

private lemma balazard_moebius_conv_identity {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / (n : ℝ) * balazardKernel (x / (n : ℝ))) =
      (1 / 2 : ℝ) * ArithmeticFunction.checkMoebiusSum 1 2 x 1 - Real.log x + 1 - 1 / x := by
  have hx0 : 0 < x := by linarith
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (μ n : ℝ) / (n : ℝ) * balazardKernel (x / (n : ℝ)) =
        (((1 / 2 : ℝ) * ((μ n : ℝ) / (n : ℝ) * Real.log (x / (n : ℝ)) ^ 2) -
          (μ n : ℝ) / (n : ℝ) *
            (∑ j ∈ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊, Real.log (x / ((n * j : ℕ) : ℝ)) / (j : ℝ))) +
          (μ n : ℝ) / (n : ℝ) * (∑ j ∈ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊, (1 : ℝ) / (j : ℝ))) -
          (1 / x) * ((μ n : ℝ) / (n : ℝ) *
            (∑ j ∈ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊, ((n * j : ℕ) : ℝ) / (j : ℝ))) := by
    intro n hn; set S := Finset.Icc 1 ⌊x / (n : ℝ)⌋₊
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn_le : (n : ℝ) ≤ x :=
      (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx0.le)
    have hlog_sum : (∑ j ∈ S, Real.log (x / (n : ℝ) / (j : ℝ)) / (j : ℝ)) =
        ∑ j ∈ S, Real.log (x / ((n * j : ℕ) : ℝ)) / (j : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [div_div, Nat.cast_mul]
    have hcard : (⌊x / (n : ℝ)⌋₊ : ℝ) / (x / (n : ℝ)) =
        (1 / x) * (∑ j ∈ S, ((n * j : ℕ) : ℝ) / (j : ℝ)) := by
      have hconst : (∑ j ∈ S, ((n * j : ℕ) : ℝ) / (j : ℝ)) = ∑ _ ∈ S, (n : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj0 : (j : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; positivity
          rw [Nat.cast_mul, mul_div_cancel_right₀ _ hj0]
      rw [hconst, Finset.sum_const, Nat.card_Icc]; simp; field_simp [hx0.ne', hn0.ne']
    have hharm : (harmonic ⌊x / (n : ℝ)⌋₊ : ℝ) = ∑ j ∈ S, (1 : ℝ) / (j : ℝ) := by
      rw [harmonic_eq_sum_Icc]; simp [S, one_div]
    rw [balazardKernel_eq ((one_le_div hn0).mpr hn_le), hlog_sum, hcard, hharm]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← checkMoebiusSum_eq_sum,
    sum_moebius_div_mul_sum_Icc hx (fun k ↦ Real.log (x / (k : ℝ))),
    sum_moebius_div_mul_sum_Icc hx (fun _ ↦ (1 : ℝ)),
    sum_moebius_div_mul_sum_Icc hx (fun k ↦ (k : ℝ))]
  simp only [Nat.cast_one, div_one, mul_one]

/-- Second-order Balazard fractional-part identity relating $\check{m}_1^{(2)}(x, 1)$ to
$\check{m}_1^{(1)}(x / y, 1)$. -/
theorem half_checkMoebiusSum_two_sub_log_add_gamma {x : ℝ} (hx : 1 ≤ x) :
    (1 / 2 : ℝ) * ArithmeticFunction.checkMoebiusSum 1 2 x 1 - Real.log x +
        Real.eulerMascheroniConstant =
      (Real.eulerMascheroniConstant - 1 + 1 / x +
          ∫ y in (1 : ℝ)..x, (y - (⌊y⌋₊ : ℝ)) / y ^ 2) +
        ∫ y in (1 : ℝ)..x,
          (ArithmeticFunction.checkMoebiusSum 1 1 (x / y) 1 - 1) *
            ((y - (⌊y⌋₊ : ℝ)) / y ^ 2) := by
  have hx0 : 0 < x := by linarith
  set w : ℝ → ℝ := fun y ↦ (y - (⌊y⌋₊ : ℝ)) / y ^ 2
  have hint_posLog : ∀ n : ℕ,
      IntervalIntegrable (fun y : ℝ ↦ Real.posLog (x / y / (n : ℝ)) * w y) volume 1 x := by
    intro n; rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp
      (intervalIntegrable_fract_div_sq (le_refl 1) hx)).continuousOn_mul
      (Real.continuous_posLog.comp_continuousOn ((continuousOn_const.div continuousOn_id fun y hy ↦
        ne_of_gt (show 0 < y by linarith [hy.1])).div_const _)) isCompact_Icc
  have hterm_int : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, IntervalIntegrable
      (fun y : ℝ ↦ ((μ n : ℝ) / (n : ℝ) * Real.posLog (x / y / (n : ℝ))) * w y) volume 1 x :=
    fun n _ ↦ by simpa [mul_assoc] using (hint_posLog n).const_mul ((μ n : ℝ) / (n : ℝ))
  have hcheck_eq : ∀ y ∈ Set.uIcc (1 : ℝ) x,
      ArithmeticFunction.checkMoebiusSum 1 1 (x / y) 1 * w y =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((μ n : ℝ) / (n : ℝ) * Real.posLog (x / y / (n : ℝ))) * w y := by
    intro y hy; rw [Set.uIcc_of_le hx] at hy
    rw [ArithmeticFunction.checkMoebiusSum_eq_sum_posLog 1 (le_refl 1)
      (div_pos hx0 (by linarith [hy.1])) (Nat.floor_mono (div_le_self hx0.le hy.1)) 1,
      show (Finset.Icc 1 ⌊x⌋₊).filter (Nat.Coprime · 1) = Finset.Icc 1 ⌊x⌋₊ by ext n; simp,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by simp
  have hmain_int : (∫ y in (1 : ℝ)..x, ArithmeticFunction.checkMoebiusSum 1 1 (x / y) 1 * w y) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / (n : ℝ) * balazardKernel (x / (n : ℝ)) := by
    rw [intervalIntegral.integral_congr hcheck_eq,
      intervalIntegral_finset_sum (Finset.Icc 1 ⌊x⌋₊) hterm_int]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hxn_ge1 : 1 ≤ x / (n : ℝ) := (one_le_div hn0).mpr
      ((by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx0.le))
    have hxn_le : x / (n : ℝ) ≤ x := div_le_self hx0.le (by exact_mod_cast hn1)
    rw [show (∫ y in (1 : ℝ)..x, ((μ n : ℝ) / (n : ℝ) * Real.posLog (x / y / (n : ℝ))) * w y) =
        (μ n : ℝ) / (n : ℝ) * ∫ y in (1 : ℝ)..x, Real.posLog (x / y / (n : ℝ)) * w y by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
    congr 1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hint_posLog n).mono_set (by rw [Set.uIcc_of_le hxn_ge1, Set.uIcc_of_le hx]
                                    exact Set.Icc_subset_Icc_right hxn_le))
      ((hint_posLog n).mono_set (by rw [Set.uIcc_of_le hxn_le, Set.uIcc_of_le hx]
                                    exact Set.Icc_subset_Icc_left hxn_ge1)),
      show (∫ y in (x / (n : ℝ))..x, Real.posLog (x / y / (n : ℝ)) * w y) = 0 by
        trans (∫ _ in (x / (n : ℝ))..x, (0 : ℝ))
        · refine intervalIntegral.integral_congr fun y hy ↦ ?_
          rw [Set.uIcc_of_le hxn_le] at hy; have hy0 : 0 < y := by linarith [hy.1]
          rw [posLog_div_of_ge (div_nonneg hx0.le hy0.le) hn0
            ((div_le_iff₀ hy0).mpr (by linarith [(div_le_iff₀ hn0).mp hy.1])), zero_mul]
        · simp, add_zero]
    unfold balazardKernel
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hxn_ge1] at hy; have hy0 : 0 < y := by linarith [hy.1]
    rw [posLog_div_of_le hn0 ((le_div_iff₀ hy0).mpr (by linarith [(le_div_iff₀ hn0).mp hy.2])),
      show x / y / (n : ℝ) = x / (n : ℝ) / y by ring]; ring
  have h1 : IntervalIntegrable
      (fun y : ℝ ↦ ArithmeticFunction.checkMoebiusSum 1 1 (x / y) 1 * w y) volume 1 x :=
    (intervalIntegrable_finset_sum_fun (Finset.Icc 1 ⌊x⌋₊) hterm_int).congr fun y hy ↦
      (hcheck_eq y (Set.uIoc_subset_uIcc hy)).symm
  have hrew : (fun y : ℝ ↦ (ArithmeticFunction.checkMoebiusSum 1 1 (x / y) 1 - 1) * w y) =
      (fun y : ℝ ↦ ArithmeticFunction.checkMoebiusSum 1 1 (x / y) 1 * w y - w y) := by
    ext y; ring
  rw [hrew, intervalIntegral.integral_sub h1 (intervalIntegrable_fract_div_sq (le_refl 1) hx),
    hmain_int, balazard_moebius_conv_identity hx]; ring

/-- Sharp bounds $0 \le \gamma - 1 + \frac{1}{x} + \int_1^x \frac{\{y\}}{y^2}\,dy \le \frac{1}{x}$
on the boundary scalar in Balazard's identity. -/
theorem abs_half_checkMoebiusSum_two_sub_log_add_gamma_le {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ Real.eulerMascheroniConstant - 1 + 1 / x +
        ∫ y in (1 : ℝ)..x, (y - (⌊y⌋₊ : ℝ)) / y ^ 2 ∧
      Real.eulerMascheroniConstant - 1 + 1 / x +
        ∫ y in (1 : ℝ)..x, (y - (⌊y⌋₊ : ℝ)) / y ^ 2 ≤ 1 / x := by
  refine ⟨?_, by linarith [integral_fract_div_sq_le_one_sub_gamma hx]⟩
  rw [integral_fract_div_sq_eq hx]
  set k : ℕ := ⌊x⌋₊
  have hk1 : 1 ≤ k := (Nat.one_le_floor_iff x).mpr hx
  have hx_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  set g : ℝ → ℝ := fun z ↦ Real.log z - (harmonic k : ℝ) + ((k : ℝ) + 1) / z
  have hderiv : ∀ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1),
      HasDerivAt g ((z - ((k : ℝ) + 1)) / z ^ 2) z :=
    fun z hz ↦ hasDerivAt_log_sub_const_add_div
      (by linarith [hz.1, (by exact_mod_cast hk1 : (1 : ℝ) ≤ (k : ℝ))])
  have hge_top : g ((k : ℝ) + 1) ≤ g x :=
    (antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hderiv z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by rw [(hderiv z (interior_subset hz)).deriv]
                     exact div_nonpos_of_nonpos_of_nonneg (by linarith [(interior_subset hz).2])
                       (by positivity)))
      ⟨Nat.floor_le (by linarith), hx_lt.le⟩ ⟨by linarith, le_refl _⟩ hx_lt.le
  have htop_eq : g ((k : ℝ) + 1) =
      1 + Real.log ((k + 1 : ℕ) : ℝ) - (harmonic (k + 1) : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) := by
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [g, harmonic_succ, Nat.cast_add, Nat.cast_one]; push_cast; field_simp [hk1_ne]; ring
  have hhalf_lt : 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hgx : g x = 1 / x + (Real.log x - (harmonic k : ℝ) + (k : ℝ) / x) := by simp only [g]; ring
  linarith [harmonic_sub_log_sub_gamma_le_half_inv (by omega : 1 ≤ k + 1)]

end PaperLib.ArithmeticFunction


