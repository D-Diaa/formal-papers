module

public import PaperLib.Analysis.SpecialFunctions.CentralBinom

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Central Binomial Logarithmic Series and Boundary Evaluation

This module develops the power series expansion of `Real.log 2 - Real.log (1 + √(1 - x))` on the
closed unit interval `[-1, 1]`, together with its boundary evaluation at `x = 1` yielding
`∑' k : ℕ, ((2 * (k + 1)).choose (k + 1) : ℝ) / (2 * (k + 1) * 4 ^ (k + 1)) = Real.log 2`, and a
sharpness witness showing divergence for `1 < |x|`.

## Main definitions

* `Real.centralBinomLogTerm`: the `n`-th term
  `centralBinomHalf (n + 1) / (2 * (n + 1)) * x ^ (n + 1)` of the Maclaurin series for
  `Real.log 2 - Real.log (1 + √(1 - x))`.

## Main results

* `Real.centralBinomLogTerm_def`, `Real.centralBinomLogTerm_at_zero`,
  `Real.centralBinomLogTerm_one`, `Real.centralBinomLogTerm_eq_choose`: definitional and
  evaluation formulas for `Real.centralBinomLogTerm`.
* `Real.abs_centralBinomLogTerm_le`, `Real.summable_centralBinomLog`,
  `Real.not_summable_centralBinomLog_of_one_lt_abs`: uniform `3/2` p-series majorant on `|x| ≤ 1`
  and divergence outside `[-1, 1]`.
* `Real.hasSum_centralBinomLog`, `Real.centralBinomLog_eq_tsum`: exact power-series representation
  `Real.log 2 - Real.log (1 + √(1 - x)) = ∑' n : ℕ, centralBinomLogTerm x n` for `|x| ≤ 1`.
* `Real.hasSum_centralBinomHalf_div_two_mul_succ`,
  `Real.hasSum_centralBinom_div_four_pow_mul_two_mul_succ`: boundary evaluation at `x = 1`
  summing to `Real.log 2`.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace Real

/-! ### Power-series terms for the central binomial logarithmic series -/

section CentralBinomLogTerm

/-- The `n`-th term of the Maclaurin series for `Real.log 2 - Real.log (1 + √(1 - x))`, namely
`centralBinomHalf (n + 1) / (2 * (n + 1)) * x ^ (n + 1)`. -/
def centralBinomLogTerm (x : ℝ) (n : ℕ) : ℝ :=
  centralBinomHalf (n + 1) / (2 * ((n : ℝ) + 1)) * x ^ (n + 1)

/-- Definitional formula for `Real.centralBinomLogTerm`. -/
theorem centralBinomLogTerm_def (x : ℝ) (n : ℕ) :
    centralBinomLogTerm x n = centralBinomHalf (n + 1) / (2 * ((n : ℝ) + 1)) * x ^ (n + 1) := by
  rw [centralBinomLogTerm]

/-- Value at `x = 0` is `0`. -/
@[simp, grind =]
theorem centralBinomLogTerm_at_zero (n : ℕ) : centralBinomLogTerm 0 n = 0 := by
  simp [centralBinomLogTerm]

/-- Unit evaluation
`Real.centralBinomLogTerm 1 n = centralBinomHalf (n + 1) / (2 * ((n : ℝ) + 1))`. -/
theorem centralBinomLogTerm_one (n : ℕ) :
    centralBinomLogTerm 1 n = centralBinomHalf (n + 1) / (2 * ((n : ℝ) + 1)) := by
  rw [centralBinomLogTerm_def, one_pow, mul_one]

/-- Explicit binomial-coefficient formula for `Real.centralBinomLogTerm`. -/
theorem centralBinomLogTerm_eq_choose (x : ℝ) (n : ℕ) :
    centralBinomLogTerm x n =
      ((2 * (n + 1)).choose (n + 1) : ℝ) / (2 * ((n : ℝ) + 1) * 4 ^ (n + 1)) * x ^ (n + 1) := by
  rw [centralBinomLogTerm_def, centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, div_div]
  congr 2
  ring

end CentralBinomLogTerm

/-! ### Uniform majorant convergence and sharpness -/

section Convergence

/-- Majorant bound on `|x| ≤ 1`:
`|centralBinomLogTerm x n| ≤ centralBinomHalf (n + 1) / (2 * ((n : ℝ) + 1))`. -/
theorem abs_centralBinomLogTerm_le {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    |centralBinomLogTerm x n| ≤ centralBinomHalf (n + 1) / (2 * ((n : ℝ) + 1)) := by
  rw [centralBinomLogTerm_def, abs_mul, abs_div, abs_centralBinomHalf,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1)), abs_pow]
  have hpow : |x| ^ (n + 1) ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  have hcoeff : 0 ≤ centralBinomHalf (n + 1) / (2 * ((n : ℝ) + 1)) :=
    div_nonneg (centralBinomHalf_pos (n + 1)).le (by positivity)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hcoeff

private lemma summable_centralBinomHalf_div_two_mul_succ :
    Summable (fun n : ℕ ↦ centralBinomHalf (n + 1) / (2 * ((n : ℝ) + 1))) := by
  have hp : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
      Nat.succ_injective
  refine Summable.of_nonneg_of_le
    (fun n ↦ div_nonneg (centralBinomHalf_pos (n + 1)).le (by positivity)) (fun n ↦ ?_) hp
  have hw := centralBinomHalf_le_inv_sqrt (n + 1)
  have ht_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsqrt_le : √((n : ℝ) + 1) ≤ √(2 * ((n + 1 : ℕ) : ℝ) + 1) := by
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) * √((n : ℝ) + 1) := by positivity
  have hrpow : (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) = ((n : ℝ) + 1) * √((n : ℝ) + 1) := by
    push_cast
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hrpow, ← one_div]
  calc
    centralBinomHalf (n + 1) / (2 * ((n : ℝ) + 1))
        ≤ (1 / √(2 * ((n + 1 : ℕ) : ℝ) + 1)) / (2 * ((n : ℝ) + 1)) :=
      div_le_div_of_nonneg_right hw (by positivity)
    _ = 1 / (2 * ((n : ℝ) + 1) * √(2 * ((n + 1 : ℕ) : ℝ) + 1)) := by
      rw [div_div, mul_comm (√_)]
    _ ≤ 1 / (((n : ℝ) + 1) * √((n : ℝ) + 1)) := by
      refine one_div_le_one_div_of_le hden_pos ?_
      calc
        ((n : ℝ) + 1) * √((n : ℝ) + 1)
            ≤ 2 * ((n : ℝ) + 1) * √((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ ≤ 2 * ((n : ℝ) + 1) * √(2 * ((n + 1 : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)

/-- On `|x| ≤ 1`, the central binomial logarithmic series `centralBinomLogTerm x` is summable. -/
theorem summable_centralBinomLog {x : ℝ} (hx : |x| ≤ 1) : Summable (centralBinomLogTerm x) :=
  Summable.of_norm_bounded summable_centralBinomHalf_div_two_mul_succ
    (fun n ↦ by simpa only [Real.norm_eq_abs] using abs_centralBinomLogTerm_le hx n)

/-- Outside the closed unit interval (`1 < |x|`), the central binomial logarithmic series diverges
because its general term fails to converge to zero. -/
theorem not_summable_centralBinomLog_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) :
    ¬ Summable (centralBinomLogTerm x) := by
  intro hsum
  have htend : Tendsto (fun n : ℕ ↦ |centralBinomLogTerm x n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hsum.tendsto_atTop_zero.abs
  have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 / |x| ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 hx
  have hsub : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 / |x| ^ (n + 1)) atTop (𝓝 0) :=
    hratio.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ |centralBinomLogTerm x n| := by
    filter_upwards [hsub.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with n hle
    have hwallis := inv_two_mul_sqrt_le_centralBinomHalf (by omega : 1 ≤ n + 1)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsqrt_le : √((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      have hsq : (√((n : ℝ) + 1)) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
        rw [Real.sq_sqrt hn1_pos.le]
        nlinarith
      nlinarith [Real.sqrt_nonneg ((n : ℝ) + 1)]
    have hpow_pos : (0 : ℝ) < |x| ^ (n + 1) := pow_pos (by linarith) _
    have hden_pos : (0 : ℝ) < 4 * ((n : ℝ) + 1) * √((n : ℝ) + 1) := by positivity
    have hsq_le : 4 * ((n : ℝ) + 1) ^ 2 ≤ |x| ^ (n + 1) := by
      have hle' : ((n : ℝ) + 1) ^ 2 / |x| ^ (n + 1) ≤ 1 / 4 := by
        simpa only [Nat.cast_add, Nat.cast_one] using hle
      have hdiv := (div_le_div_iff₀ hpow_pos (by norm_num : (0 : ℝ) < 4)).mp hle'
      linarith
    have h1 : 1 ≤ |x| ^ (n + 1) / (4 * ((n : ℝ) + 1) * √((n : ℝ) + 1)) := by
      rw [one_le_div hden_pos]
      calc
        4 * ((n : ℝ) + 1) * √((n : ℝ) + 1)
            ≤ 4 * ((n : ℝ) + 1) * ((n : ℝ) + 1) := by gcongr
        _ = 4 * ((n : ℝ) + 1) ^ 2 := by ring
        _ ≤ |x| ^ (n + 1) := hsq_le
    have hwallis' : 1 / (2 * √((n : ℝ) + 1)) ≤ centralBinomHalf (n + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hwallis
    calc
      (1 : ℝ) ≤ |x| ^ (n + 1) / (4 * ((n : ℝ) + 1) * √((n : ℝ) + 1)) := h1
      _ = (1 / (2 * √((n : ℝ) + 1))) / (2 * ((n : ℝ) + 1)) * |x| ^ (n + 1) := by
        have h1ne : (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
        have h2ne : 2 * √((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [h1ne, h2ne]
        norm_num
      _ ≤ centralBinomHalf (n + 1) / (2 * ((n : ℝ) + 1)) * |x| ^ (n + 1) := by gcongr
      _ = |centralBinomLogTerm x n| := by
        rw [centralBinomLogTerm_def, abs_mul, abs_div, abs_centralBinomHalf,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1)), abs_pow]
  have h1le0 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend hlarge
  linarith

end Convergence

/-! ### Exact Maclaurin expansion on `[-1, 1]` and `log 2` evaluation -/

section PowerSeries

private lemma hasDerivAt_centralBinomLog_open {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun z : ℝ ↦ ∑' n : ℕ, centralBinomLogTerm z n)
      (1 / (2 * √(1 - x) * (1 + √(1 - x)))) x := by
  obtain ⟨r, hxr, hr1⟩ : ∃ r : ℝ, |x| < r ∧ r < 1 := ⟨(|x| + 1) / 2, by linarith, by linarith⟩
  have hr_pos : 0 < r := (abs_nonneg x).trans_lt hxr
  have ht_mem : x ∈ Set.Ioo (-r) r := abs_lt.mp hxr
  have hg_deriv : ∀ n : ℕ, ∀ y ∈ Set.Ioo (-r) r,
      HasDerivAt (fun z : ℝ ↦ centralBinomLogTerm z n)
        (centralBinomHalf (n + 1) / 2 * y ^ n) y := by
    intro n y _
    have hp := (hasDerivAt_pow (n + 1) y).const_mul (centralBinomHalf (n + 1) / (2 * ((n : ℝ) + 1)))
    convert hp using 1
    · ext z
      exact centralBinomLogTerm_def z n
    · have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp [hne]
  have hu : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr_pos.le hr1
  have hg_bound : ∀ n : ℕ, ∀ y ∈ Set.Ioo (-r) r,
      ‖centralBinomHalf (n + 1) / 2 * y ^ n‖ ≤ r ^ n := by
    intro n y hy
    have hyr : |y| ≤ r := (abs_lt.mpr hy).le
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_centralBinomHalf,
      abs_of_pos (by positivity : (0 : ℝ) < 2), abs_pow]
    have hc_le : centralBinomHalf (n + 1) / 2 ≤ 1 := by
      linarith [centralBinomHalf_le_one (n + 1)]
    calc
      centralBinomHalf (n + 1) / 2 * |y| ^ n ≤ 1 * r ^ n := by gcongr
      _ = r ^ n := one_mul _
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg_deriv
    hg_bound ht_mem (summable_centralBinomLog ((abs_lt.mpr ht_mem).le.trans hr1.le)) ht_mem
  have hsum_val :
      (∑' n : ℕ, centralBinomHalf (n + 1) / 2 * x ^ n) =
        1 / (2 * √(1 - x) * (1 + √(1 - x))) := by
    by_cases hx0 : x = 0
    · subst hx0
      have hsingle : (∑' n : ℕ, centralBinomHalf (n + 1) / 2 * (0 : ℝ) ^ n) =
          centralBinomHalf 1 / 2 := by
        rw [tsum_eq_single (f := fun n : ℕ ↦ centralBinomHalf (n + 1) / 2 * (0 : ℝ) ^ n)
          (L := .unconditional ℕ) 0 (fun n hn ↦ by simp [zero_pow hn])]
        simp only [zero_add, pow_zero, mul_one]
      rw [hsingle, centralBinomHalf_one]
      norm_num
    · have hpow := hasSum_centralBinomHalf_mul_pow hx
      have hsplit := hpow.summable.tsum_eq_zero_add
      have heq := hpow.tsum_eq
      have hpos : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
      have hrpow : (1 - x) ^ (-1 / 2 : ℝ) = 1 / √(1 - x) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpos.le,
          ← Real.sqrt_eq_rpow, one_div]
      rw [heq, hrpow, pow_zero, mul_one, centralBinomHalf_zero] at hsplit
      have hshift :
          (2 * x) * (∑' n : ℕ, centralBinomHalf (n + 1) / 2 * x ^ n) = 1 / √(1 - x) - 1 := by
        rw [← tsum_mul_left]
        have hterm : (fun n : ℕ ↦ (2 * x) * (centralBinomHalf (n + 1) / 2 * x ^ n)) =
            (fun n : ℕ ↦ centralBinomHalf (n + 1) * x ^ (n + 1)) := by
          ext n
          rw [pow_succ']
          ring
        rw [hterm]
        linarith
      have hsqrt_ne : √(1 - x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have h1p_ne : 1 + √(1 - x) ≠ 0 :=
        (by linarith [Real.sqrt_nonneg (1 - x)] : (0 : ℝ) < 1 + √(1 - x)).ne'
      have hsq : √(1 - x) ^ 2 = 1 - x := Real.sq_sqrt hpos.le
      have hrhs : (2 * x) * (1 / (2 * √(1 - x) * (1 + √(1 - x)))) = 1 / √(1 - x) - 1 := by
        field_simp [hsqrt_ne, h1p_ne]
        linear_combination hsq
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hx0) (hshift.trans hrhs.symm)
  exact hsum_val ▸ hderiv

private lemma centralBinomLog_eq_tsum_open {x : ℝ} (hx : |x| < 1) :
    Real.log 2 - Real.log (1 + √(1 - x)) = ∑' n : ℕ, centralBinomLogTerm x n := by
  let g : ℝ → ℝ :=
    fun z ↦ (∑' n : ℕ, centralBinomLogTerm z n) - (Real.log 2 - Real.log (1 + √(1 - z)))
  have hg0 : g 0 = 0 := by
    simp only [g, centralBinomLogTerm_at_zero, tsum_zero, sub_zero]
    norm_num
  have hderiv : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g 0 z := fun z hz ↦ by
    have hz1 : 0 < 1 - z := by linarith [hz.2]
    have hsqrt_ne : 1 - z ≠ 0 := hz1.ne'
    have h1p_ne : 1 + √(1 - z) ≠ 0 :=
      (by linarith [Real.sqrt_nonneg (1 - z)] : (0 : ℝ) < 1 + √(1 - z)).ne'
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) z :=
      (hasDerivAt_id z).const_sub (1 : ℝ)
    have hsqrt : HasDerivAt (fun y : ℝ ↦ √(1 - y)) ((-1) / (2 * √(1 - z))) z :=
      hsub.sqrt hsqrt_ne
    have hadd : HasDerivAt (fun y : ℝ ↦ 1 + √(1 - y)) ((-1) / (2 * √(1 - z))) z :=
      hsqrt.const_add 1
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + √(1 - y)))
        (((-1) / (2 * √(1 - z))) / (1 + √(1 - z))) z :=
      hadd.log h1p_ne
    have hdiff_rhs : HasDerivAt (fun y : ℝ ↦ Real.log 2 - Real.log (1 + √(1 - y)))
        (1 / (2 * √(1 - z) * (1 + √(1 - z)))) z := by
      convert (hasDerivAt_const z (Real.log 2)).sub hlog using 1
      have hsq_ne : √(1 - z) ≠ 0 := (Real.sqrt_pos.mpr hz1).ne'
      field_simp [hsq_ne, h1p_ne]
      ring
    have h := (hasDerivAt_centralBinomLog_open (abs_lt.mpr hz)).sub hdiff_rhs
    rw [sub_self] at h
    exact h
  have hdiff : DifferentiableOn ℝ g (Set.Ioo (-1 : ℝ) 1) :=
    fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt
  have hder0 : (Set.Ioo (-1 : ℝ) 1).EqOn (deriv g) 0 :=
    fun z hz ↦ (hderiv z hz).deriv
  have hconst : g x = g 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    hdiff hder0 (abs_lt.mp hx) (by norm_num)
  linarith [hg0, hconst]

/-- **Central Binomial Logarithmic Series Theorem** (`HasSum` form): for every `x ∈ ℝ` with
`|x| ≤ 1`,
`HasSum (centralBinomLogTerm x) (Real.log 2 - Real.log (1 + √(1 - x)))`. -/
theorem hasSum_centralBinomLog {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (centralBinomLogTerm x) (Real.log 2 - Real.log (1 + √(1 - x))) := by
  suffices h : Real.log 2 - Real.log (1 + √(1 - x)) = ∑' n : ℕ, centralBinomLogTerm x n from
    h ▸ (summable_centralBinomLog hx).hasSum
  rcases eq_or_lt_of_le hx with hx1 | hxlt
  · have hAbel : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, centralBinomLogTerm x n * r ^ n) (𝓝[<] 1)
        (𝓝 (∑' n : ℕ, centralBinomLogTerm x n)) :=
      Real.tendsto_tsum_powerSeries_nhdsWithin_lt
        (summable_centralBinomLog hx).hasSum.tendsto_sum_nat
    have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 (1 : ℝ)) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hAbel_mul :
        Tendsto (fun r : ℝ ↦ r * ∑' n : ℕ, centralBinomLogTerm x n * r ^ n) (𝓝[<] 1)
          (𝓝 (∑' n : ℕ, centralBinomLogTerm x n)) := by
      simpa only [one_mul] using hid.mul hAbel
    have hagree :
        (fun r : ℝ ↦ r * ∑' n : ℕ, centralBinomLogTerm x n * r ^ n) =ᶠ[𝓝[<] 1]
          (fun r : ℝ ↦ Real.log 2 - Real.log (1 + √(1 - x * r))) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hxr : |x * r| < 1 := by
        rw [abs_mul, hx1, one_mul, abs_of_pos hr.1]
        exact hr.2
      have hopen := centralBinomLog_eq_tsum_open hxr
      have hterm : (fun n : ℕ ↦ r * (centralBinomLogTerm x n * r ^ n)) =
          (fun n : ℕ ↦ centralBinomLogTerm (x * r) n) := by
        ext n
        rw [centralBinomLogTerm_def, centralBinomLogTerm_def, mul_pow, pow_succ']
        ring
      rw [← tsum_mul_left, hterm, ← hopen]
    have hlim :
        Tendsto (fun r : ℝ ↦ Real.log 2 - Real.log (1 + √(1 - x * r))) (𝓝[<] 1)
          (𝓝 (Real.log 2 - Real.log (1 + √(1 - x)))) := by
      have hinner : Tendsto (fun r : ℝ ↦ 1 + √(1 - x * r)) (𝓝[<] 1) (𝓝 (1 + √(1 - x))) := by
        have hcont : Continuous (fun r : ℝ ↦ 1 + √(1 - x * r)) := by fun_prop
        have ht :
            Tendsto (fun r : ℝ ↦ 1 + √(1 - x * r)) (𝓝[<] 1) (𝓝 (1 + √(1 - x * 1))) :=
          (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
        rwa [mul_one] at ht
      have hne : 1 + √(1 - x) ≠ 0 :=
        (by linarith [Real.sqrt_nonneg (1 - x)] : (0 : ℝ) < 1 + √(1 - x)).ne'
      have hlog : Tendsto (fun r : ℝ ↦ Real.log (1 + √(1 - x * r))) (𝓝[<] 1)
          (𝓝 (Real.log (1 + √(1 - x)))) :=
        (Real.continuousAt_log hne).tendsto.comp hinner
      exact tendsto_const_nhds.sub hlog
    exact tendsto_nhds_unique hlim (hAbel_mul.congr' hagree)
  · exact centralBinomLog_eq_tsum_open hxlt

/-- **Central Binomial Logarithmic Series Theorem** (`tsum` equality): for every `x ∈ ℝ` with
`|x| ≤ 1`,
`Real.log 2 - Real.log (1 + √(1 - x)) = ∑' n : ℕ, centralBinomLogTerm x n`. -/
theorem centralBinomLog_eq_tsum {x : ℝ} (hx : |x| ≤ 1) :
    Real.log 2 - Real.log (1 + √(1 - x)) = ∑' n : ℕ, centralBinomLogTerm x n :=
  (hasSum_centralBinomLog hx).tsum_eq.symm

/-- Endpoint central binomial logarithmic series evaluation at `x = 1`:
`∑' k : ℕ, centralBinomHalf (k + 1) / (2 * ((k : ℝ) + 1)) = Real.log 2`. -/
theorem hasSum_centralBinomHalf_div_two_mul_succ :
    HasSum (fun k : ℕ ↦ centralBinomHalf (k + 1) / (2 * ((k : ℝ) + 1))) (Real.log 2) := by
  have h := hasSum_centralBinomLog (x := 1) (by norm_num)
  simp only [sub_self, Real.sqrt_zero, add_zero, Real.log_one, sub_zero] at h
  exact h.congr_fun fun k ↦ (centralBinomLogTerm_one k).symm

/-- Endpoint binomial-coefficient series evaluation for `Real.log 2`:
`∑' k : ℕ, ((2 * (k + 1)).choose (k + 1) : ℝ) / (2 * ((k : ℝ) + 1) * 4 ^ (k + 1)) = Real.log 2`. -/
theorem hasSum_centralBinom_div_four_pow_mul_two_mul_succ :
    HasSum
      (fun k : ℕ ↦
        ((2 * (k + 1)).choose (k + 1) : ℝ) / (2 * ((k : ℝ) + 1) * 4 ^ (k + 1)))
      (Real.log 2) := by
  have h := hasSum_centralBinomLog (x := 1) (by norm_num)
  simp only [sub_self, Real.sqrt_zero, add_zero, Real.log_one, sub_zero] at h
  refine h.congr_fun fun k ↦ ?_
  rw [centralBinomLogTerm_eq_choose, one_pow, mul_one]

end PowerSeries

end Real

end
