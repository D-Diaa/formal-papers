module

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Arcsine Power Series and Boundary Evaluations

This module develops the power series expansion of `Real.arcsin` on the closed unit interval
`[-1, 1]`, together with its boundary evaluations at `x = ±1`, the Catalan probability-mass sum
`∑' k : ℕ, (catalan k : ℝ) / (2 * 4 ^ k) = 1`, and a sharpness witness showing divergence outside
`[-1, 1]`.

## Main declarations

* `Real.arcsinSeriesTerm`, `Real.arcsinSeriesTerm_def`, `Real.arcsinSeriesTerm_zero`,
  `Real.arcsinSeriesTerm_eval`, `Real.arcsinSeriesTerm_eq_choose`: power-series terms
  `centralBinomHalf n * (x ^ (2 * n + 1) / (2 * n + 1))`.
* `Real.abs_arcsinSeriesTerm_le`, `Real.summable_arcsinSeries`: uniform summable majorant and
  convergence on `|x| ≤ 1`.
* `Real.hasSum_arcsin`, `Real.arcsin_eq_tsum`: exact power-series representation
  `arcsin x = ∑' n : ℕ, arcsinSeriesTerm x n` for all `x ∈ ℝ` with `|x| ≤ 1`.
* `Real.catalan_div_two_mul_four_pow_eq_sub`, `Real.hasSum_centralBinomHalf_div_two_mul_add_one`,
  `Real.hasSum_centralBinom_div_four_pow_mul_two_mul_add_one`,
  `Real.hasSum_catalan_div_two_mul_four_pow`: telescoping identity, boundary evaluations at
  `x = 1` (`= π / 2`), and the Catalan half-weight sum `= 1`.
* `Real.not_summable_arcsinSeries_of_one_lt_abs`: sharpness divergence when `1 < |x|`.
-/

public section

noncomputable section

open Filter Finset
open scoped Topology

namespace Real

/-! ### Power-series terms for `arcsin` -/

section ArcsinSeriesTerm

/-- The `n`-th term of the Maclaurin series for `Real.arcsin x`, namely
`((2 * n).choose n / 4 ^ n) * (x ^ (2 * n + 1) / (2 * n + 1))`. -/
def arcsinSeriesTerm (x : ℝ) (n : ℕ) : ℝ :=
  centralBinomHalf n * (x ^ (2 * n + 1) / (2 * (n : ℝ) + 1))

/-- Definitional formula for `Real.arcsinSeriesTerm`. -/
theorem arcsinSeriesTerm_def (x : ℝ) (n : ℕ) :
    arcsinSeriesTerm x n = centralBinomHalf n * (x ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) := by
  rw [arcsinSeriesTerm]

/-- Zeroth term `Real.arcsinSeriesTerm x 0 = x`. -/
@[simp, grind =]
theorem arcsinSeriesTerm_zero (x : ℝ) : arcsinSeriesTerm x 0 = x := by
  simp [arcsinSeriesTerm]

/-- Value at `x = 0` is `0`. -/
@[simp, grind =]
theorem arcsinSeriesTerm_at_zero (n : ℕ) : arcsinSeriesTerm 0 n = 0 := by
  simp [arcsinSeriesTerm]

/-- Negating the argument negates `Real.arcsinSeriesTerm`. -/
@[simp, grind =]
theorem arcsinSeriesTerm_neg (x : ℝ) (n : ℕ) :
    arcsinSeriesTerm (-x) n = -arcsinSeriesTerm x n := by
  rw [arcsinSeriesTerm_def, arcsinSeriesTerm_def, neg_eq_neg_one_mul x, mul_pow,
    (show Odd (2 * n + 1) from ⟨n, rfl⟩).neg_one_pow]
  ring

/-- Unit evaluation `Real.arcsinSeriesTerm 1 n = centralBinomHalf n / (2 * n + 1)`. -/
@[simp, grind =]
theorem arcsinSeriesTerm_one (n : ℕ) :
    arcsinSeriesTerm 1 n = centralBinomHalf n / (2 * (n : ℝ) + 1) := by
  rw [arcsinSeriesTerm_def, one_pow, one_div, div_eq_mul_inv]

/-- Explicit evaluation in terms of `Nat.centralBinom`. -/
theorem arcsinSeriesTerm_eval (x : ℝ) (n : ℕ) :
    arcsinSeriesTerm x n =
      (Nat.centralBinom n : ℝ) / 4 ^ n * (x ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) := by
  rw [arcsinSeriesTerm_def, centralBinomHalf_def]

/-- Explicit binomial-coefficient formula `((2 * n).choose n / 2 ^ (2 * n)) * x ^ (2 * n + 1) /
(2 * n + 1)`. -/
theorem arcsinSeriesTerm_eq_choose (x : ℝ) (n : ℕ) :
    arcsinSeriesTerm x n =
      ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * (x ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) := by
  rw [arcsinSeriesTerm_eval, Nat.centralBinom_eq_two_mul_choose,
    show (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) by rw [pow_mul]; norm_num]

end ArcsinSeriesTerm

/-! ### Telescoping Catalan sum and uniform majorant summability -/

section Convergence

/-- Telescoping Catalan identity:
`catalan k / (2 * 4 ^ k) = centralBinomHalf k - centralBinomHalf (k + 1)`. -/
theorem catalan_div_two_mul_four_pow_eq_sub (k : ℕ) :
    (catalan k : ℝ) / (2 * 4 ^ k) = centralBinomHalf k - centralBinomHalf (k + 1) := by
  have hc : (k + 1 : ℝ) * (catalan k : ℝ) = (Nat.centralBinom k : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  rw [centralBinomHalf_sub_succ, centralBinomHalf_def, ← hc]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk]

/-- The normalized Catalan half-weight series sums to `1`:
`∑' k : ℕ, (catalan k : ℝ) / (2 * 4 ^ k) = 1`. -/
theorem hasSum_catalan_div_two_mul_four_pow :
    HasSum (fun k : ℕ ↦ (catalan k : ℝ) / (2 * 4 ^ k)) 1 := by
  have hnonneg (k : ℕ) : 0 ≤ centralBinomHalf k - centralBinomHalf (k + 1) := by
    rw [centralBinomHalf_sub_succ]
    exact div_nonneg (centralBinomHalf_pos k).le (by positivity)
  have hpart (n : ℕ) :
      ∑ k ∈ range n, (centralBinomHalf k - centralBinomHalf (k + 1)) =
        1 - centralBinomHalf n := by
    rw [sum_range_sub', centralBinomHalf_zero]
  simp_rw [catalan_div_two_mul_four_pow_eq_sub]
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  simp_rw [hpart]
  simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_centralBinomHalf_atTop

/-- Majorant bound on `|x| ≤ 1`:
`|arcsinSeriesTerm x n| ≤ centralBinomHalf n / (2 * n + 1)`. -/
theorem abs_arcsinSeriesTerm_le {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    |arcsinSeriesTerm x n| ≤ centralBinomHalf n / (2 * (n : ℝ) + 1) := by
  rw [arcsinSeriesTerm_def, abs_mul, abs_centralBinomHalf, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1), abs_pow]
  have hpow : |x| ^ (2 * n + 1) ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  have hc : 0 ≤ centralBinomHalf n := (centralBinomHalf_pos n).le
  calc
    centralBinomHalf n * (|x| ^ (2 * n + 1) / (2 * (n : ℝ) + 1))
        ≤ centralBinomHalf n * (1 / (2 * (n : ℝ) + 1)) := by gcongr
    _ = centralBinomHalf n / (2 * (n : ℝ) + 1) := by ring

private lemma summable_centralBinomHalf_div_two_mul_add_one :
    Summable (fun n : ℕ ↦ centralBinomHalf n / (2 * (n : ℝ) + 1)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg (centralBinomHalf_pos n).le (by positivity))
    (fun n ↦ ?_) (Summable.mul_left 2 hasSum_catalan_div_two_mul_four_pow.summable)
  have hle : (2 * (n : ℝ) + 1) ≥ (n : ℝ) + 1 := by linarith
  have hc : (n + 1 : ℝ) * (catalan n : ℝ) = (Nat.centralBinom n : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have heq : 2 * ((catalan n : ℝ) / (2 * 4 ^ n)) = centralBinomHalf n / (n + 1 : ℝ) := by
    rw [centralBinomHalf_def, ← hc]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]
  rw [heq]
  exact div_le_div_of_nonneg_left (centralBinomHalf_pos n).le (by positivity) hle

/-- On `|x| ≤ 1`, the arcsine power series `arcsinSeriesTerm x` is summable. -/
theorem summable_arcsinSeries {x : ℝ} (hx : |x| ≤ 1) : Summable (arcsinSeriesTerm x) :=
  Summable.of_norm_bounded summable_centralBinomHalf_div_two_mul_add_one
    (fun n ↦ by simpa only [Real.norm_eq_abs] using abs_arcsinSeriesTerm_le hx n)

/-- Outside the closed unit interval (`1 < |x|`), the arcsine power series diverges because its
general term fails to converge to zero. -/
theorem not_summable_arcsinSeries_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) :
    ¬ Summable (arcsinSeriesTerm x) := by
  intro hsum
  have htend : Tendsto (fun n : ℕ ↦ |arcsinSeriesTerm x n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hsum.tendsto_atTop_zero.abs
  have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 / |x| ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 hx
  have hsub : Tendsto (fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℝ) ^ 2 / |x| ^ (2 * n + 1))
      atTop (𝓝 0) :=
    hratio.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ |arcsinSeriesTerm x n| := by
    filter_upwards [eventually_ge_atTop 1, hsub.eventually_le_const (by norm_num : (0 : ℝ) < 1)]
      with n hn hle
    have hwallis := inv_two_mul_sqrt_le_centralBinomHalf hn
    have hsqrt_le : 2 * √(n : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      have hsq : (2 * √(n : ℝ)) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        nlinarith
      nlinarith [Real.sqrt_nonneg n]
    have hpow_pos : (0 : ℝ) < |x| ^ (2 * n + 1) := pow_pos (by linarith) _
    have hden_pos : (0 : ℝ) < (2 * (n : ℝ) + 1) * (2 * √(n : ℝ)) := by
      have : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      positivity
    have hsq_le : (2 * (n : ℝ) + 1) ^ 2 ≤ |x| ^ (2 * n + 1) := by
      have hle' : (2 * (n : ℝ) + 1) ^ 2 / |x| ^ (2 * n + 1) ≤ 1 := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hle
      exact (div_le_one hpow_pos).mp hle'
    have h1 : 1 ≤ |x| ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (2 * √(n : ℝ))) := by
      rw [one_le_div hden_pos]
      calc
        (2 * (n : ℝ) + 1) * (2 * √(n : ℝ))
            ≤ (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by gcongr
        _ = (2 * (n : ℝ) + 1) ^ 2 := by ring
        _ ≤ |x| ^ (2 * n + 1) := hsq_le
    calc
      (1 : ℝ) ≤ |x| ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (2 * √(n : ℝ))) := h1
      _ = (1 / (2 * √(n : ℝ))) * (|x| ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) := by
        have h1ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        have h2ne : 2 * √(n : ℝ) ≠ 0 := by positivity
        field_simp [h1ne, h2ne]
      _ ≤ centralBinomHalf n * (|x| ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) := by gcongr
      _ = |arcsinSeriesTerm x n| := by
        rw [arcsinSeriesTerm_def, abs_mul, abs_centralBinomHalf, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1), abs_pow]
  have h1le0 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend hlarge
  linarith

end Convergence

/-! ### Exact Maclaurin expansion on `[-1, 1]` and boundary sums -/

section PowerSeries

private lemma hasDerivAt_arcsinSeries_open {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun z : ℝ ↦ ∑' n : ℕ, arcsinSeriesTerm z n) (1 / √(1 - x ^ 2)) x := by
  obtain ⟨r, hxr, hr1⟩ : ∃ r : ℝ, |x| < r ∧ r < 1 := ⟨(|x| + 1) / 2, by linarith, by linarith⟩
  have hr_pos : 0 < r := (abs_nonneg x).trans_lt hxr
  have hr_sq_lt : r ^ 2 < 1 := by nlinarith
  have ht_mem : x ∈ Set.Ioo (-r) r := abs_lt.mp hxr
  have hg_deriv : ∀ n : ℕ, ∀ y ∈ Set.Ioo (-r) r,
      HasDerivAt (fun z : ℝ ↦ arcsinSeriesTerm z n) (centralBinomHalf n * y ^ (2 * n)) y := by
    intro n y _
    have hp := (hasDerivAt_pow (2 * n + 1) y).div_const (2 * (n : ℝ) + 1)
    have hp' : HasDerivAt (fun z : ℝ ↦ z ^ (2 * n + 1) / (2 * (n : ℝ) + 1))
        (y ^ (2 * n)) y := by
      convert hp using 1
      have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hne]
    simpa only [arcsinSeriesTerm_def] using hp'.const_mul (centralBinomHalf n)
  have hu : Summable (fun n : ℕ ↦ centralBinomHalf n * (r ^ 2) ^ n) :=
    (hasSum_centralBinomHalf_mul_pow (by rw [abs_of_nonneg (sq_nonneg r)]; exact hr_sq_lt)).summable
  have hg_bound : ∀ n : ℕ, ∀ y ∈ Set.Ioo (-r) r,
      ‖centralBinomHalf n * y ^ (2 * n)‖ ≤ centralBinomHalf n * (r ^ 2) ^ n := by
    intro n y hy
    have hyr : |y| ≤ r := (abs_lt.mpr hy).le
    rw [Real.norm_eq_abs, abs_mul, abs_centralBinomHalf, abs_pow, pow_mul]
    have hsq : |y| ^ 2 ≤ r ^ 2 := by nlinarith [abs_nonneg y, hyr]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hsq n)
      (centralBinomHalf_pos n).le
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg_deriv
    hg_bound ht_mem (summable_arcsinSeries ((abs_lt.mpr ht_mem).le.trans hr1.le)) ht_mem
  have hx_sq_lt : x ^ 2 < 1 := by
    have hxb : -1 < x ∧ x < 1 := abs_lt.mp hx
    nlinarith [hxb.1, hxb.2]
  have hsum_val : (∑' n : ℕ, centralBinomHalf n * x ^ (2 * n)) = 1 / √(1 - x ^ 2) := by
    have hpow := hasSum_centralBinomHalf_mul_pow (r := x ^ 2)
      (by rw [abs_of_nonneg (sq_nonneg x)]; exact hx_sq_lt)
    have heq : (∑' n : ℕ, centralBinomHalf n * x ^ (2 * n)) = (1 - x ^ 2) ^ (-1 / 2 : ℝ) := by
      simpa only [pow_mul] using hpow.tsum_eq
    have hpos : 0 < 1 - x ^ 2 := by linarith
    rw [heq, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpos.le,
      ← Real.sqrt_eq_rpow, one_div]
  exact hsum_val ▸ hderiv

private lemma arcsin_eq_tsum_open {x : ℝ} (hx : |x| < 1) :
    arcsin x = ∑' n : ℕ, arcsinSeriesTerm x n := by
  let g : ℝ → ℝ := fun z ↦ (∑' n : ℕ, arcsinSeriesTerm z n) - arcsin z
  have hg0 : g 0 = 0 := by simp [g, arcsin_zero]
  have hderiv : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g 0 z := fun z hz ↦ by
    have hz1 : z ≠ -1 := ne_of_gt hz.1
    have hz2 : z ≠ 1 := ne_of_lt hz.2
    have h := (hasDerivAt_arcsinSeries_open (abs_lt.mpr hz)).sub (hasDerivAt_arcsin hz1 hz2)
    rw [sub_self] at h
    exact h
  have hdiff : DifferentiableOn ℝ g (Set.Ioo (-1 : ℝ) 1) :=
    fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt
  have hder0 : Set.Ioo (-1 : ℝ) 1 |>.EqOn (deriv g) 0 :=
    fun z hz ↦ (hderiv z hz).deriv
  have hconst : g x = g 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    hdiff hder0 (abs_lt.mp hx) (by norm_num)
  linarith [hg0, hconst]

/-- **Arcsine Power Series Theorem** (`HasSum` form): for every `x ∈ ℝ` with `|x| ≤ 1`,
`arcsin x = ∑' n : ℕ, (Nat.centralBinom n / 4 ^ n) * x ^ (2 * n + 1) / (2 * n + 1)`. -/
theorem hasSum_arcsin {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (arcsinSeriesTerm x) (arcsin x) := by
  suffices h : arcsin x = ∑' n : ℕ, arcsinSeriesTerm x n from h ▸ (summable_arcsinSeries hx).hasSum
  rcases eq_or_lt_of_le hx with hx1 | hxlt
  · have hAbel : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, arcsinSeriesTerm 1 n * r ^ n) (𝓝[<] 1)
        (𝓝 (∑' n : ℕ, arcsinSeriesTerm 1 n)) :=
      Real.tendsto_tsum_powerSeries_nhdsWithin_lt
        (summable_arcsinSeries (by norm_num : |(1 : ℝ)| ≤ 1)).hasSum.tendsto_sum_nat
    have hsqrt : Tendsto (fun t : ℝ ↦ arcsin t / t) (𝓝[<] 1) (𝓝 (arcsin 1)) := by
      have h1 : Tendsto (fun t : ℝ ↦ arcsin t) (𝓝[<] 1) (𝓝 (arcsin 1)) :=
        continuous_arcsin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 1) (𝓝 (1 : ℝ)) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hdiv : Tendsto (fun t : ℝ ↦ arcsin t / t) (𝓝[<] 1) (𝓝 (arcsin 1 / 1)) :=
        h1.div h2 one_ne_zero
      simpa only [div_one] using hdiv
    have hagree : (fun r : ℝ ↦ ∑' n : ℕ, arcsinSeriesTerm 1 n * r ^ n) =ᶠ[𝓝[<] 1]
        (fun r : ℝ ↦ arcsin √r / √r) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hsqr : |√r| < 1 := by
        rw [abs_of_nonneg (Real.sqrt_nonneg r), Real.sqrt_lt' zero_lt_one]
        nlinarith [hr.1, hr.2]
      have hopen := arcsin_eq_tsum_open hsqr
      have hsqrt_pos : 0 < √r := Real.sqrt_pos.mpr hr.1
      have hterm (n : ℕ) : arcsinSeriesTerm (√r) n / √r = arcsinSeriesTerm 1 n * r ^ n := by
        rw [arcsinSeriesTerm_def, arcsinSeriesTerm_one, pow_add, pow_one, pow_mul,
          Real.sq_sqrt hr.1.le]
        have hne1 : √r ≠ 0 := hsqrt_pos.ne'
        have hne2 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne1, hne2]
      rw [hopen, ← tsum_div_const]
      exact tsum_congr (fun n ↦ (hterm n).symm)
    have hsqrt_lim : Tendsto (fun r : ℝ ↦ arcsin √r / √r) (𝓝[<] 1) (𝓝 (arcsin 1)) := by
      refine hsqrt.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · simpa only [Real.sqrt_one] using
          (Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
            Tendsto Real.sqrt (𝓝[<] 1) (𝓝 √1))
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        change √r < 1
        rw [Real.sqrt_lt' zero_lt_one]
        nlinarith [hr.2]
    have h_at_one : arcsin 1 = ∑' n : ℕ, arcsinSeriesTerm 1 n :=
      tendsto_nhds_unique hsqrt_lim (hAbel.congr' hagree)
    rcases abs_eq zero_le_one |>.mp hx1 with rfl | rfl
    · exact h_at_one
    · have hterm_neg (n : ℕ) : arcsinSeriesTerm (-1) n = -arcsinSeriesTerm 1 n :=
        arcsinSeriesTerm_neg 1 n
      rw [arcsin_neg, h_at_one, tsum_congr hterm_neg, tsum_neg]
  · exact arcsin_eq_tsum_open hxlt

/-- **Arcsine Power Series Theorem** (`tsum` equality): for every `x ∈ ℝ` with `|x| ≤ 1`,
`arcsin x = ∑' n : ℕ, arcsinSeriesTerm x n`. -/
theorem arcsin_eq_tsum {x : ℝ} (hx : |x| ≤ 1) :
    arcsin x = ∑' n : ℕ, arcsinSeriesTerm x n :=
  (hasSum_arcsin hx).tsum_eq.symm

/-- Endpoint arcsine series evaluation:
`∑' k : ℕ, centralBinomHalf k / (2 * k + 1) = π / 2`. -/
theorem hasSum_centralBinomHalf_div_two_mul_add_one :
    HasSum (fun k : ℕ ↦ centralBinomHalf k / (2 * (k : ℝ) + 1)) (π / 2) := by
  have h := hasSum_arcsin (x := 1) (by norm_num)
  rw [arcsin_one] at h
  exact h.congr_fun fun k ↦ (arcsinSeriesTerm_one k).symm

/-- Endpoint binomial-coefficient series evaluation:
`∑' k : ℕ, ((2 * k).choose k : ℝ) / (4 ^ k * (2 * k + 1)) = π / 2`. -/
theorem hasSum_centralBinom_div_four_pow_mul_two_mul_add_one :
    HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 1))) (π / 2) := by
  refine hasSum_centralBinomHalf_div_two_mul_add_one.congr_fun fun k ↦ ?_
  rw [centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, div_div]

end PowerSeries

end Real

end
