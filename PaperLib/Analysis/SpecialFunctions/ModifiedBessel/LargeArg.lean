module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Large-Argument Asymptotics and Logarithmic Derivative of `Real.besselK`

Complete real-variable two-term large-argument asymptotic expansion, derivative and logarithmic
derivative asymptotics, and exact half-integer / sharpness witnesses for Macdonald's modified
Bessel function of the second kind `Real.besselK ν x`, valid across all real orders `ν : ℝ`:

1. **Two-term large-argument expansion** (`1 ≤ x`, all `ν : ℝ`): Laplace's method on Schläfli's
   integral yields
   `K_ν(x) = √(π / (2 * x)) * exp (-x) * (1 + (4 * ν ^ 2 - 1) / (8 * x))`
   up to `O(x ^ (-5 / 2) * exp (-x))`, together with the leading-order error bound
   `O(x ^ (-3 / 2) * exp (-x))` and the exact first- and second-order limits as `x → ∞`.
2. **Derivative and logarithmic derivative asymptotics** (`1 ≤ x`, all `ν : ℝ`): combining the
   two-term expansion with `K_ν'(x) = -(K_{ν - 1}(x) + K_{ν + 1}(x)) / 2` gives
   `K_ν'(x) = -√(π / (2 * x)) * exp (-x) * (1 + (4 * ν ^ 2 + 3) / (8 * x))`
   up to `O(x ^ (-5 / 2) * exp (-x))`, and the order-independent logarithmic derivative expansion
   `K_ν'(x) / K_ν(x) = -1 - 1 / (2 * x) + O(1 / x ^ 2)`.
3. **Half-integer exact identities and sharpness witnesses**: exact closed-form normalizations at
   `ν = 1 / 2` and `ν = 3 / 2`, the exact logarithmic derivative at `ν = 1 / 2`, and sharpness of
   the `O(x ^ (-3 / 2) * exp (-x))` leading-order remainder whenever `|ν| ≠ 1 / 2`.

## Main declarations

* `Real.exists_abs_besselK_sub_two_term_le`, `Real.exists_abs_besselK_sub_leading_le`,
  `Real.tendsto_sqrt_mul_exp_mul_besselK`,
  `Real.tendsto_mul_sqrt_mul_exp_mul_besselK_sub_one`: two-term and leading-order large-argument
  asymptotic bounds and limits for `Real.besselK ν x`.
* `Real.exists_abs_deriv_besselK_add_two_term_le`,
  `Real.exists_abs_deriv_div_besselK_add_one_add_inv_two_mul_le`,
  `Real.tendsto_neg_deriv_div_besselK`,
  `Real.tendsto_mul_neg_deriv_div_besselK_sub_one`: two-term derivative and logarithmic derivative
  asymptotic bounds and limits for `Real.besselK ν x`.
* `Real.sqrt_mul_exp_mul_besselK_one_half`, `Real.sqrt_mul_exp_mul_besselK_three_halves`,
  `Real.neg_deriv_div_besselK_one_half`,
  `Real.not_exists_abs_besselK_sub_leading_le_five_halves`: half-integer exact witnesses and
  sharpness of the leading-order error exponent.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Real

/-! ### Elementary Taylor bounds and Gaussian moments for Laplace's method -/

private lemma cosh_le_exp_abs' (u : ℝ) : cosh u ≤ exp |u| := by
  rw [cosh_eq]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    linarith [exp_le_exp.mpr (by linarith : -u ≤ u)]
  · rw [abs_of_neg hu]
    linarith [exp_le_exp.mpr (by linarith : u ≤ -u)]

private lemma cosh_sub_sum_nonneg_and_le (u : ℝ) (m : ℕ) :
    0 ≤ cosh u - ∑ n ∈ Finset.range m, u ^ (2 * n) / ((2 * n).factorial : ℝ) ∧
      cosh u - ∑ n ∈ Finset.range m, u ^ (2 * n) / ((2 * n).factorial : ℝ) ≤
        u ^ (2 * m) * cosh u := by
  have htail : HasSum (fun k : ℕ ↦ u ^ (2 * (k + m)) / ((2 * (k + m)).factorial : ℝ))
      (cosh u - ∑ n ∈ Finset.range m, u ^ (2 * n) / ((2 * n).factorial : ℝ)) :=
    (hasSum_nat_add_iff' m).mpr (hasSum_cosh u)
  have heven_nn : ∀ j : ℕ, 0 ≤ u ^ (2 * j) := fun j ↦ by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg u) j
  refine ⟨htail.nonneg fun k ↦ div_nonneg (heven_nn (k + m)) (by positivity), ?_⟩
  refine hasSum_le (fun k ↦ ?_) htail ((hasSum_cosh u).mul_left (u ^ (2 * m)))
  have hpow : u ^ (2 * (k + m)) = u ^ (2 * m) * u ^ (2 * k) := by
    rw [← pow_add]; congr 1; omega
  have hfac : ((2 * k).factorial : ℝ) ≤ ((2 * (k + m)).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  rw [hpow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (heven_nn k) (by positivity) hfac) (heven_nn m)

private lemma cosh_sub_one_bounds (u : ℝ) :
    0 ≤ cosh u - 1 ∧ cosh u - 1 ≤ u ^ 2 * cosh u := by
  simpa [Finset.sum_range_one] using cosh_sub_sum_nonneg_and_le u 1

private lemma cosh_sub_quad_bounds (u : ℝ) :
    0 ≤ cosh u - 1 - u ^ 2 / 2 ∧ cosh u - 1 - u ^ 2 / 2 ≤ u ^ 4 * cosh u := by
  have h := cosh_sub_sum_nonneg_and_le u 2
  have hsum : ∑ n ∈ Finset.range 2, u ^ (2 * n) / ((2 * n).factorial : ℝ) = 1 + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
  rw [hsum, show cosh u - (1 + u ^ 2 / 2) = cosh u - 1 - u ^ 2 / 2 by ring] at h
  exact h

private lemma cosh_sub_quartic_bounds (u : ℝ) :
    0 ≤ cosh u - 1 - u ^ 2 / 2 - u ^ 4 / 24 ∧
      cosh u - 1 - u ^ 2 / 2 - u ^ 4 / 24 ≤ u ^ 6 * cosh u := by
  have h := cosh_sub_sum_nonneg_and_le u 3
  have hsum : ∑ n ∈ Finset.range 3, u ^ (2 * n) / ((2 * n).factorial : ℝ) =
      1 + u ^ 2 / 2 + u ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, show cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24) =
    cosh u - 1 - u ^ 2 / 2 - u ^ 4 / 24 by ring] at h
  exact h

private lemma abs_exp_neg_sub_one_sub_le {u : ℝ} (hu : 0 ≤ u) :
    |exp (-u) - (1 - u)| ≤ u ^ 2 / 2 := by
  have hlo : 0 ≤ exp (-u) - (1 - u) := by linarith [add_one_le_exp (-u)]
  rw [abs_of_nonneg hlo]
  let h : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - exp (-t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt h (t - 1 + exp (-t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t := by
      have ha := (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hb := ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).congr_deriv (by ring)
      exact (ha.add hb).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ exp (-s)) (-exp (-t)) t :=
      (hasDerivAt_neg t).exp.congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn h (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [(hderiv t (interior_subset ht)).deriv]
    linarith [add_one_le_exp (-t)]
  have h0u := hmono self_mem_Ici hu hu
  simp only [h, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, exp_zero, sub_self] at h0u
  linarith

private lemma integrableOn_pow_even_mul_exp_neg_half_mul_sq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t ^ (2 * k) * exp (-(x / 2) * t ^ 2)) (Ioi 0) := by
  have hq : (-1 : ℝ) < ((2 * k : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (half_pos hx) hq
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [rpow_natCast]

private lemma integral_pow_even_mul_exp_neg_half_mul_sq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), t ^ (2 * k) * exp (-(x / 2) * t ^ 2) =
      (2 : ℝ) ^ (((2 * (k : ℝ)) - 1) / 2) * Gamma ((k : ℝ) + 1 / 2) *
        x ^ (-((2 * (k : ℝ) + 1) / 2)) := by
  have hq : (-1 : ℝ) < ((2 * k : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2 * k : ℕ) : ℝ)) (b := x / 2)
    two_pos hq (half_pos hx)
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ (2 * k) * exp (-(x / 2) * t ^ 2) =
      ∫ t in Ioi (0 : ℝ), t ^ ((2 * k : ℕ) : ℝ) * exp (-(x / 2) * t ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [rpow_natCast, rpow_two]
  rw [hcongr, h]
  have harg : (((2 * k : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
  have hexp : -(((2 * k : ℕ) : ℝ) + 1) / 2 = -((2 * (k : ℝ) + 1) / 2) := by push_cast; ring
  rw [harg, hexp, div_rpow hx.le zero_le_two, div_eq_mul_inv, ← rpow_neg zero_le_two, neg_neg]
  have h2 : (2 : ℝ) ^ ((2 * (k : ℝ) + 1) / 2) * (1 / 2) = (2 : ℝ) ^ ((2 * (k : ℝ) - 1) / 2) := by
    rw [one_div, ← rpow_neg_one (2 : ℝ), ← rpow_add two_pos]
    congr 1; ring
  linear_combination Gamma ((k : ℝ) + 1 / 2) * x ^ (-((2 * (k : ℝ) + 1) / 2)) * h2

private lemma integral_exp_neg_half_mul_sq {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), exp (-(x / 2) * t ^ 2) = sqrt (π / (2 * x)) := by
  have h := integral_pow_even_mul_exp_neg_half_mul_sq 0 hx
  simp only [mul_zero, pow_zero, one_mul, Nat.cast_zero, zero_sub, zero_add] at h
  rw [h, Gamma_one_half_eq, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
    rpow_neg zero_le_two, rpow_neg hx.le, ← sqrt_eq_rpow, ← sqrt_eq_rpow,
    sqrt_div pi_pos.le, sqrt_mul zero_le_two]
  field_simp [(sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr hx).ne']

private lemma integral_sq_mul_exp_neg_half_mul_sq {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), t ^ 2 * exp (-(x / 2) * t ^ 2) = sqrt (π / (2 * x)) / x := by
  have h := integral_pow_even_mul_exp_neg_half_mul_sq 1 hx
  simp only [mul_one, Nat.cast_one] at h
  have hG : Gamma ((1 : ℝ) + 1 / 2) = 1 / 2 * sqrt π := by
    rw [add_comm, Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Gamma_one_half_eq]
  have h2 : (2 : ℝ) ^ ((2 - 1 : ℝ) / 2) = sqrt 2 := by
    rw [show (2 - 1 : ℝ) / 2 = 1 / 2 by norm_num, ← sqrt_eq_rpow]
  have hxpow : x ^ (-((2 + 1 : ℝ) / 2)) = (sqrt x)⁻¹ * x⁻¹ := by
    rw [show -((2 + 1 : ℝ) / 2) = -(1 / 2 : ℝ) + (-1) by norm_num, rpow_add hx,
      rpow_neg hx.le, ← sqrt_eq_rpow, rpow_neg_one]
  rw [h, hG, h2, hxpow, sqrt_div pi_pos.le, sqrt_mul zero_le_two]
  field_simp [(sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr hx).ne', hx.ne']
  rw [sq_sqrt zero_le_two]

private lemma integral_pow_four_mul_exp_neg_half_mul_sq {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), t ^ 4 * exp (-(x / 2) * t ^ 2) = 3 * sqrt (π / (2 * x)) / x ^ 2 := by
  have h := integral_pow_even_mul_exp_neg_half_mul_sq 2 hx
  rw [show 2 * 2 = 4 by norm_num] at h
  have hG : Gamma (((2 : ℕ) : ℝ) + 1 / 2) = 3 / 4 * sqrt π := by
    rw [show ((2 : ℕ) : ℝ) + 1 / 2 = (3 / 2 : ℝ) + 1 by norm_num,
      Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0),
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Gamma_one_half_eq]
    ring
  have h2 : (2 : ℝ) ^ ((2 * ((2 : ℕ) : ℝ) - 1) / 2) = 2 * sqrt 2 := by
    rw [show (2 * ((2 : ℕ) : ℝ) - 1) / 2 = 1 + 1 / 2 by norm_num, rpow_add two_pos,
      rpow_one, ← sqrt_eq_rpow]
  have hxpow : x ^ (-((2 * ((2 : ℕ) : ℝ) + 1) / 2)) = (sqrt x)⁻¹ * (x ^ 2)⁻¹ := by
    rw [show -((2 * ((2 : ℕ) : ℝ) + 1) / 2) = -(1 / 2 : ℝ) + (-((2 : ℕ) : ℝ)) by norm_num,
      rpow_add hx, rpow_neg hx.le, rpow_neg hx.le, ← sqrt_eq_rpow, rpow_natCast]
  rw [h, hG, h2, hxpow, sqrt_div pi_pos.le, sqrt_mul zero_le_two]
  field_simp [(sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr hx).ne', hx.ne']
  rw [sq_sqrt zero_le_two]; ring

private lemma integral_poly_gaussian (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), (1 + ν ^ 2 / 2 * t ^ 2 - x / 24 * t ^ 4) * exp (-(x / 2) * t ^ 2) =
      sqrt (π / (2 * x)) * (1 + (4 * ν ^ 2 - 1) / (8 * x)) := by
  have hi0 : IntegrableOn (fun t : ℝ ↦ exp (-(x / 2) * t ^ 2)) (Ioi 0) := by
    simpa using integrableOn_pow_even_mul_exp_neg_half_mul_sq 0 hx
  have hi2 : IntegrableOn (fun t : ℝ ↦ ν ^ 2 / 2 * (t ^ 2 * exp (-(x / 2) * t ^ 2))) (Ioi 0) :=
    (integrableOn_pow_even_mul_exp_neg_half_mul_sq 1 hx).const_mul _
  have hi4 : IntegrableOn (fun t : ℝ ↦ x / 24 * (t ^ 4 * exp (-(x / 2) * t ^ 2))) (Ioi 0) :=
    (integrableOn_pow_even_mul_exp_neg_half_mul_sq 2 hx).const_mul _
  have hi02 : IntegrableOn
      (fun t : ℝ ↦ exp (-(x / 2) * t ^ 2) + ν ^ 2 / 2 * (t ^ 2 * exp (-(x / 2) * t ^ 2)))
      (Ioi 0) := hi0.add hi2
  have hcongr : (fun t : ℝ ↦ (1 + ν ^ 2 / 2 * t ^ 2 - x / 24 * t ^ 4) * exp (-(x / 2) * t ^ 2)) =
      fun t : ℝ ↦ (exp (-(x / 2) * t ^ 2) + ν ^ 2 / 2 * (t ^ 2 * exp (-(x / 2) * t ^ 2))) -
        x / 24 * (t ^ 4 * exp (-(x / 2) * t ^ 2)) := by
    ext t; ring
  rw [hcongr, integral_sub hi02 hi4, integral_add hi0 hi2,
    integral_const_mul, integral_const_mul,
    integral_exp_neg_half_mul_sq hx, integral_sq_mul_exp_neg_half_mul_sq hx,
    integral_pow_four_mul_exp_neg_half_mul_sq hx]
  field_simp [hx.ne']
  ring

private lemma sqrt_mul_sqrt_inv_eq_one {x : ℝ} (hx : 0 < x) :
    sqrt (2 * x / π) * sqrt (π / (2 * x)) = 1 := by
  rw [← sqrt_mul (by positivity : 0 ≤ 2 * x / π),
    show 2 * x / π * (π / (2 * x)) = 1 by field_simp [pi_ne_zero, hx.ne'], sqrt_one]

private lemma sqrt_mul_rpow_neg_five_halves {x : ℝ} (hx : 0 < x) :
    sqrt (2 * x / π) * x ^ (-(5 : ℝ) / 2) = sqrt (2 / π) / x ^ 2 := by
  rw [show 2 * x / π = 2 / π * x by ring, sqrt_mul (by positivity : 0 ≤ 2 / π),
    sqrt_eq_rpow x, mul_assoc, ← rpow_add hx,
    show (1 / 2 : ℝ) + -(5 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num,
    rpow_neg hx.le, rpow_natCast, ← div_eq_mul_inv]

private lemma sqrt_mul_rpow_neg_three_halves {x : ℝ} (hx : 0 < x) :
    sqrt (2 * x / π) * x ^ (-(3 : ℝ) / 2) = sqrt (2 / π) * x⁻¹ := by
  rw [show 2 * x / π = 2 / π * x by ring, sqrt_mul (by positivity : 0 ≤ 2 / π),
    sqrt_eq_rpow x, mul_assoc, ← rpow_add hx,
    show (1 / 2 : ℝ) + -(3 : ℝ) / 2 = -1 by norm_num, rpow_neg_one]

/-! ### Factored Laplace-method error bounds on `(0, 1]` and `(1, ∞)` -/

private lemma besselK_laplace_moment_scale {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), t ^ 4 * exp (-(x / 2) * t ^ 2) =
        ((2 : ℝ) ^ (3 / 2 : ℝ) * Gamma (5 / 2 : ℝ)) * x ^ (-(5 : ℝ) / 2)) ∧
      (x * ∫ t in Ioi (0 : ℝ), t ^ 6 * exp (-(x / 2) * t ^ 2) =
        ((2 : ℝ) ^ (5 / 2 : ℝ) * Gamma (7 / 2 : ℝ)) * x ^ (-(5 : ℝ) / 2)) ∧
      (x ^ 2 * ∫ t in Ioi (0 : ℝ), t ^ 8 * exp (-(x / 2) * t ^ 2) =
        ((2 : ℝ) ^ (7 / 2 : ℝ) * Gamma (9 / 2 : ℝ)) * x ^ (-(5 : ℝ) / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := integral_pow_even_mul_exp_neg_half_mul_sq 2 hx
    rw [show 2 * 2 = 4 by norm_num] at h
    convert h using 2 <;> norm_num
  · have h := integral_pow_even_mul_exp_neg_half_mul_sq 3 hx
    rw [show 2 * 3 = 6 by norm_num] at h
    have hpow : x * x ^ (-((2 * ((3 : ℕ) : ℝ) + 1) / 2)) = x ^ (-(5 : ℝ) / 2) := by
      nth_rw 1 [← rpow_one x]
      rw [← rpow_add hx]; congr 1; norm_num
    rw [h, show (2 * ((3 : ℕ) : ℝ) - 1) / 2 = 5 / 2 by norm_num,
      show ((3 : ℕ) : ℝ) + 1 / 2 = 7 / 2 by norm_num]
    linear_combination ((2 : ℝ) ^ (5 / 2 : ℝ) * Gamma (7 / 2 : ℝ)) * hpow
  · have h := integral_pow_even_mul_exp_neg_half_mul_sq 4 hx
    rw [show 2 * 4 = 8 by norm_num] at h
    have hpow : x ^ 2 * x ^ (-((2 * ((4 : ℕ) : ℝ) + 1) / 2)) = x ^ (-(5 : ℝ) / 2) := by
      rw [← rpow_two x, ← rpow_add hx]; congr 1; norm_num
    rw [h, show (2 * ((4 : ℕ) : ℝ) - 1) / 2 = 7 / 2 by norm_num,
      show ((4 : ℕ) : ℝ) + 1 / 2 = 9 / 2 by norm_num]
    linear_combination ((2 : ℝ) ^ (7 / 2 : ℝ) * Gamma (9 / 2 : ℝ)) * hpow

private lemma integrableOn_besselK_shifted (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ exp (-x * (cosh t - 1)) * cosh (ν * t)) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ ↦ exp x * (exp (-x * cosh t) * cosh (ν * t))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_cosh_mul_cosh ν hx).const_mul (exp x)
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [← mul_assoc, ← exp_add]; congr 2; ring

private lemma integrableOn_poly_gaussian (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn
      (fun t : ℝ ↦ (1 + ν ^ 2 / 2 * t ^ 2 - x / 24 * t ^ 4) * exp (-(x / 2) * t ^ 2)) (Ioi 0) := by
  have hi0 : IntegrableOn (fun t : ℝ ↦ exp (-(x / 2) * t ^ 2)) (Ioi 0) := by
    simpa using integrableOn_pow_even_mul_exp_neg_half_mul_sq 0 hx
  have hi2 := (integrableOn_pow_even_mul_exp_neg_half_mul_sq 1 hx).const_mul (ν ^ 2 / 2)
  have hi4 := (integrableOn_pow_even_mul_exp_neg_half_mul_sq 2 hx).const_mul (x / 24)
  have hsum : IntegrableOn
      (fun t : ℝ ↦ (exp (-(x / 2) * t ^ 2) + ν ^ 2 / 2 * (t ^ 2 * exp (-(x / 2) * t ^ 2))) -
        x / 24 * (t ^ 4 * exp (-(x / 2) * t ^ 2))) (Ioi 0) := (hi0.add hi2).sub hi4
  refine hsum.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only; ring

private lemma besselK_laplace_main_bound (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    |∫ t in Ioc (0 : ℝ) 1,
        (exp (-x * (cosh t - 1)) * cosh (ν * t) -
          (1 + ν ^ 2 / 2 * t ^ 2 - x / 24 * t ^ 4) * exp (-(x / 2) * t ^ 2))| ≤
      ((ν ^ 4 * exp |ν|) * ((2 : ℝ) ^ (3 / 2 : ℝ) * Gamma (5 / 2 : ℝ)) +
        ((exp 1 + ν ^ 2 / 24) * exp |ν|) * ((2 : ℝ) ^ (5 / 2 : ℝ) * Gamma (7 / 2 : ℝ)) +
        (exp 2 / 2 * exp |ν|) * ((2 : ℝ) ^ (7 / 2 : ℝ) * Gamma (9 / 2 : ℝ))) *
        x ^ (-(5 : ℝ) / 2) := by
  let f : ℝ → ℝ := fun t ↦ exp (-x * (cosh t - 1)) * cosh (ν * t)
  let p : ℝ → ℝ := fun t ↦ (1 + ν ^ 2 / 2 * t ^ 2 - x / 24 * t ^ 4) * exp (-(x / 2) * t ^ 2)
  have hf_int : IntegrableOn f (Ioi 0) := integrableOn_besselK_shifted ν hx
  have hp_int : IntegrableOn p (Ioi 0) := integrableOn_poly_gaussian ν hx
  let c4 : ℝ := ν ^ 4 * exp |ν|
  let c6 : ℝ := (exp 1 + ν ^ 2 / 24) * exp |ν|
  let c8 : ℝ := exp 2 / 2 * exp |ν|
  let maj : ℝ → ℝ := fun t ↦
    c4 * (t ^ 4 * exp (-(x / 2) * t ^ 2)) +
      (c6 * x) * (t ^ 6 * exp (-(x / 2) * t ^ 2)) +
      (c8 * x ^ 2) * (t ^ 8 * exp (-(x / 2) * t ^ 2))
  have hi4 : IntegrableOn (fun t : ℝ ↦ c4 * (t ^ 4 * exp (-(x / 2) * t ^ 2))) (Ioi 0) :=
    (integrableOn_pow_even_mul_exp_neg_half_mul_sq 2 hx).const_mul c4
  have hi6 : IntegrableOn (fun t : ℝ ↦ (c6 * x) * (t ^ 6 * exp (-(x / 2) * t ^ 2))) (Ioi 0) :=
    (integrableOn_pow_even_mul_exp_neg_half_mul_sq 3 hx).const_mul (c6 * x)
  have hi8 : IntegrableOn (fun t : ℝ ↦ (c8 * x ^ 2) * (t ^ 8 * exp (-(x / 2) * t ^ 2))) (Ioi 0) :=
    (integrableOn_pow_even_mul_exp_neg_half_mul_sq 4 hx).const_mul (c8 * x ^ 2)
  have hi46 : IntegrableOn
      (fun t : ℝ ↦ c4 * (t ^ 4 * exp (-(x / 2) * t ^ 2)) +
        (c6 * x) * (t ^ 6 * exp (-(x / 2) * t ^ 2))) (Ioi 0) := hi4.add hi6
  have hmaj_int : IntegrableOn maj (Ioi 0) := hi46.add hi8
  have hbd : ∀ t ∈ Ioc (0 : ℝ) 1, ‖f t - p t‖ ≤ maj t := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have hct : cosh t ≤ exp 1 :=
      (cosh_le_exp_abs' t).trans (exp_le_exp.mpr (by rw [abs_of_nonneg ht0]; exact ht1))
    have hcnt : cosh (ν * t) ≤ exp |ν| := by
      refine (cosh_le_exp_abs' (ν * t)).trans (exp_le_exp.mpr ?_)
      rw [abs_mul, abs_of_nonneg ht0]
      exact mul_le_of_le_one_right (abs_nonneg ν) ht1
    set g : ℝ := cosh t - 1 - t ^ 2 / 2
    have hg_bounds := cosh_sub_quad_bounds t
    have hg_le : g ≤ exp 1 * t ^ 4 := by
      calc g ≤ t ^ 4 * cosh t := hg_bounds.2
        _ ≤ t ^ 4 * exp 1 := mul_le_mul_of_nonneg_left hct (by positivity)
        _ = exp 1 * t ^ 4 := by ring
    have hg_quart := cosh_sub_quartic_bounds t
    have hg_diff_le : |g - t ^ 4 / 24| ≤ exp 1 * t ^ 6 := by
      rw [abs_of_nonneg hg_quart.1]
      calc g - t ^ 4 / 24 ≤ t ^ 6 * cosh t := hg_quart.2
        _ ≤ t ^ 6 * exp 1 := mul_le_mul_of_nonneg_left hct (by positivity)
        _ = exp 1 * t ^ 6 := by ring
    have hexp_split : exp (-x * (cosh t - 1)) = exp (-(x / 2) * t ^ 2) * exp (-x * g) := by
      rw [← exp_add]; congr 1; dsimp [g]; ring
    have hdiff_id : f t - p t = exp (-(x / 2) * t ^ 2) *
        ((exp (-x * g) - (1 - x * t ^ 4 / 24)) * cosh (ν * t) +
          (cosh (ν * t) - 1 - ν ^ 2 * t ^ 2 / 2) -
          (x / 24 * t ^ 4) * (cosh (ν * t) - 1)) := by
      dsimp only [f, p]; rw [hexp_split]; ring
    have hA : |(exp (-x * g) - (1 - x * t ^ 4 / 24)) * cosh (ν * t)| ≤
        (exp 2 / 2 * x ^ 2 * t ^ 8 + exp 1 * x * t ^ 6) * exp |ν| := by
      have h1 : |exp (-x * g) - (1 - x * g)| ≤ (x * g) ^ 2 / 2 := by
        simpa [neg_mul] using abs_exp_neg_sub_one_sub_le (mul_nonneg hx.le hg_bounds.1)
      have h2 : (x * g) ^ 2 / 2 ≤ exp 2 / 2 * x ^ 2 * t ^ 8 := by
        have hxg : x * g ≤ x * (exp 1 * t ^ 4) := mul_le_mul_of_nonneg_left hg_le hx.le
        have hsq : (x * g) ^ 2 ≤ (x * (exp 1 * t ^ 4)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hx.le hg_bounds.1) hxg 2
        have he2 : (exp 1) ^ 2 = exp 2 := by rw [sq, ← exp_add]; norm_num
        calc (x * g) ^ 2 / 2 ≤ (x * (exp 1 * t ^ 4)) ^ 2 / 2 := by linarith
          _ = (exp 1) ^ 2 / 2 * x ^ 2 * t ^ 8 := by ring
          _ = exp 2 / 2 * x ^ 2 * t ^ 8 := by rw [he2]
      have h3 : |exp (-x * g) - (1 - x * t ^ 4 / 24)| ≤
          exp 2 / 2 * x ^ 2 * t ^ 8 + exp 1 * x * t ^ 6 := by
        rw [show exp (-x * g) - (1 - x * t ^ 4 / 24) =
          (exp (-x * g) - (1 - x * g)) + (-x * (g - t ^ 4 / 24)) by ring]
        refine (abs_add_le _ _).trans (add_le_add (h1.trans h2) ?_)
        rw [abs_mul, abs_neg, abs_of_pos hx]
        calc x * |g - t ^ 4 / 24| ≤ x * (exp 1 * t ^ 6) :=
              mul_le_mul_of_nonneg_left hg_diff_le hx.le
          _ = exp 1 * x * t ^ 6 := by ring
      rw [abs_mul, abs_of_pos (cosh_pos _)]
      exact mul_le_mul h3 hcnt (cosh_pos _).le (by positivity)
    have hB : |cosh (ν * t) - 1 - ν ^ 2 * t ^ 2 / 2| ≤ ν ^ 4 * exp |ν| * t ^ 4 := by
      have hq := cosh_sub_quad_bounds (ν * t)
      rw [show (ν * t) ^ 2 / 2 = ν ^ 2 * t ^ 2 / 2 by ring] at hq
      rw [abs_of_nonneg hq.1]
      calc cosh (ν * t) - 1 - ν ^ 2 * t ^ 2 / 2
          ≤ (ν * t) ^ 4 * cosh (ν * t) := hq.2
        _ ≤ (ν * t) ^ 4 * exp |ν| := mul_le_mul_of_nonneg_left hcnt (by positivity)
        _ = ν ^ 4 * exp |ν| * t ^ 4 := by ring
    have hC_term : |(x / 24 * t ^ 4) * (cosh (ν * t) - 1)| ≤
        ν ^ 2 / 24 * exp |ν| * x * t ^ 6 := by
      have h1 := cosh_sub_one_bounds (ν * t)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x / 24 * t ^ 4), abs_of_nonneg h1.1]
      calc (x / 24 * t ^ 4) * (cosh (ν * t) - 1)
          ≤ (x / 24 * t ^ 4) * ((ν * t) ^ 2 * cosh (ν * t)) :=
            mul_le_mul_of_nonneg_left h1.2 (by positivity)
        _ ≤ (x / 24 * t ^ 4) * ((ν * t) ^ 2 * exp |ν|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcnt (by positivity))
              (by positivity)
        _ = ν ^ 2 / 24 * exp |ν| * x * t ^ 6 := by ring
    rw [norm_eq_abs, hdiff_id, abs_mul, abs_of_pos (exp_pos _)]
    have htri : |(exp (-x * g) - (1 - x * t ^ 4 / 24)) * cosh (ν * t) +
          (cosh (ν * t) - 1 - ν ^ 2 * t ^ 2 / 2) -
          (x / 24 * t ^ 4) * (cosh (ν * t) - 1)| ≤
        c4 * t ^ 4 + (c6 * x) * t ^ 6 + (c8 * x ^ 2) * t ^ 8 := by
      calc |(exp (-x * g) - (1 - x * t ^ 4 / 24)) * cosh (ν * t) +
              (cosh (ν * t) - 1 - ν ^ 2 * t ^ 2 / 2) -
              (x / 24 * t ^ 4) * (cosh (ν * t) - 1)|
          ≤ |(exp (-x * g) - (1 - x * t ^ 4 / 24)) * cosh (ν * t) +
              (cosh (ν * t) - 1 - ν ^ 2 * t ^ 2 / 2)| +
              |(x / 24 * t ^ 4) * (cosh (ν * t) - 1)| := abs_sub _ _
        _ ≤ |(exp (-x * g) - (1 - x * t ^ 4 / 24)) * cosh (ν * t)| +
              |cosh (ν * t) - 1 - ν ^ 2 * t ^ 2 / 2| +
              |(x / 24 * t ^ 4) * (cosh (ν * t) - 1)| := by gcongr; exact abs_add_le _ _
        _ ≤ (exp 2 / 2 * x ^ 2 * t ^ 8 + exp 1 * x * t ^ 6) * exp |ν| +
              ν ^ 4 * exp |ν| * t ^ 4 + ν ^ 2 / 24 * exp |ν| * x * t ^ 6 := by linarith
        _ = c4 * t ^ 4 + (c6 * x) * t ^ 6 + (c8 * x ^ 2) * t ^ 8 := by dsimp only [c4, c6, c8]; ring
    calc exp (-(x / 2) * t ^ 2) *
          |(exp (-x * g) - (1 - x * t ^ 4 / 24)) * cosh (ν * t) +
            (cosh (ν * t) - 1 - ν ^ 2 * t ^ 2 / 2) -
            (x / 24 * t ^ 4) * (cosh (ν * t) - 1)|
        ≤ exp (-(x / 2) * t ^ 2) * (c4 * t ^ 4 + (c6 * x) * t ^ 6 + (c8 * x ^ 2) * t ^ 8) :=
          mul_le_mul_of_nonneg_left htri (exp_pos _).le
      _ = maj t := by dsimp only [maj]; ring
  obtain ⟨hI4, hI6, hI8⟩ := besselK_laplace_moment_scale hx
  have hmaj_val : ∫ t in Ioi (0 : ℝ), maj t =
      (c4 * ((2 : ℝ) ^ (3 / 2 : ℝ) * Gamma (5 / 2 : ℝ)) +
        c6 * ((2 : ℝ) ^ (5 / 2 : ℝ) * Gamma (7 / 2 : ℝ)) +
        c8 * ((2 : ℝ) ^ (7 / 2 : ℝ) * Gamma (9 / 2 : ℝ))) * x ^ (-(5 : ℝ) / 2) := by
    dsimp only [maj]
    rw [integral_add hi46 hi8, integral_add hi4 hi6,
      integral_const_mul, integral_const_mul, integral_const_mul]
    linear_combination c4 * hI4 + c6 * hI6 + c8 * hI8
  have hdiff_int : IntegrableOn (fun t ↦ f t - p t) (Ioc 0 1) :=
    (hf_int.mono_set Ioc_subset_Ioi_self).sub (hp_int.mono_set Ioc_subset_Ioi_self)
  calc |∫ t in Ioc (0 : ℝ) 1, (f t - p t)|
      ≤ ∫ t in Ioc (0 : ℝ) 1, ‖f t - p t‖ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun t ↦ f t - p t) (μ := volume.restrict (Ioc 0 1))
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, maj t :=
        setIntegral_mono_on hdiff_int.norm (hmaj_int.mono_set Ioc_subset_Ioi_self)
          measurableSet_Ioc hbd
    _ ≤ ∫ t in Ioi (0 : ℝ), maj t := by
        refine setIntegral_mono_set hmaj_int ?_ Ioc_subset_Ioi_self.eventuallySubset
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        dsimp only [maj, c4, c6, c8]; positivity
    _ = _ := hmaj_val

private lemma besselK_laplace_tail_f_bound (ν : ℝ) {x : ℝ} (hx1 : 1 ≤ x) :
    |∫ t in Ioi (1 : ℝ), exp (-x * (cosh t - 1)) * cosh (ν * t)| ≤
      (48 * exp (3 / 4 : ℝ) * besselK ν (1 / 2)) * x ^ (-(5 : ℝ) / 2) := by
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  let f : ℝ → ℝ := fun t ↦ exp (-x * (cosh t - 1)) * cosh (ν * t)
  have hf_int : IntegrableOn f (Ioi 0) := integrableOn_besselK_shifted ν hx
  have hf_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), f t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ mul_nonneg (exp_pos _).le (cosh_pos _).le
  rw [abs_of_nonneg hf_nn]
  have hbd : ∀ t ∈ Ioi (1 : ℝ),
      f t ≤ (exp (3 / 4 : ℝ) * exp (-(x / 2))) * (exp (-(1 / 2 : ℝ) * cosh t) * cosh (ν * t)) := by
    intro t (ht : 1 < t)
    have ht2 : (1 : ℝ) ≤ t ^ 2 := by nlinarith
    have hct : 1 / 2 ≤ cosh t - 1 := by linarith [(cosh_sub_quad_bounds t).1]
    have hexp_le : exp (-x * (cosh t - 1)) ≤
        exp (3 / 4 : ℝ) * exp (-(x / 2)) * exp (-(1 / 2 : ℝ) * cosh t) := by
      rw [← exp_add, ← exp_add]
      exact exp_le_exp.mpr (by nlinarith)
    calc f t = exp (-x * (cosh t - 1)) * cosh (ν * t) := rfl
      _ ≤ (exp (3 / 4 : ℝ) * exp (-(x / 2)) * exp (-(1 / 2 : ℝ) * cosh t)) * cosh (ν * t) :=
          mul_le_mul_of_nonneg_right hexp_le (cosh_pos _).le
      _ = (exp (3 / 4 : ℝ) * exp (-(x / 2))) * (exp (-(1 / 2 : ℝ) * cosh t) * cosh (ν * t)) := by
          ring
  have hexp_decay : exp (-(x / 2)) ≤ 48 * x ^ (-(5 : ℝ) / 2) := by
    have hpow := Real.pow_div_factorial_le_exp (x / 2) (by positivity) 3
    have h3f : (3 : ℕ).factorial = 6 := by decide
    rw [h3f] at hpow
    have h1 : exp (-(x / 2)) ≤ 48 * (x ^ 3)⁻¹ := by
      rw [exp_neg]
      have hinv := inv_anti₀ (by positivity : 0 < (x / 2) ^ 3 / (6 : ℝ)) hpow
      calc (exp (x / 2))⁻¹ ≤ ((x / 2) ^ 3 / (6 : ℝ))⁻¹ := hinv
        _ = 48 * (x ^ 3)⁻¹ := by field_simp [hx.ne']; ring
    have h2 : (x ^ 3)⁻¹ ≤ x ^ (-(5 : ℝ) / 2) := by
      rw [show (x ^ 3)⁻¹ = x ^ (-(3 : ℝ)) by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_neg hx.le, rpow_natCast]]
      exact rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have hK_int : IntegrableOn (fun t : ℝ ↦ exp (-(1 / 2 : ℝ) * cosh t) * cosh (ν * t)) (Ioi 0) :=
    integrableOn_exp_neg_mul_cosh_mul_cosh ν (by norm_num)
  have hKpos : 0 < besselK ν (1 / 2) := besselK_pos ν (by norm_num)
  calc ∫ t in Ioi (1 : ℝ), f t
      ≤ ∫ t in Ioi (1 : ℝ),
          (exp (3 / 4 : ℝ) * exp (-(x / 2))) * (exp (-(1 / 2 : ℝ) * cosh t) * cosh (ν * t)) :=
        setIntegral_mono_on (hf_int.mono_set (Ioi_subset_Ioi zero_le_one))
          ((hK_int.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _) measurableSet_Ioi hbd
    _ = (exp (3 / 4 : ℝ) * exp (-(x / 2))) *
          ∫ t in Ioi (1 : ℝ), exp (-(1 / 2 : ℝ) * cosh t) * cosh (ν * t) := integral_const_mul _ _
    _ ≤ (exp (3 / 4 : ℝ) * exp (-(x / 2))) *
          ∫ t in Ioi (0 : ℝ), exp (-(1 / 2 : ℝ) * cosh t) * cosh (ν * t) := by
        refine mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hK_int ?_ (Ioi_subset_Ioi zero_le_one).eventuallySubset)
            (by positivity)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        exact mul_nonneg (exp_pos _).le (cosh_pos _).le
    _ = (exp (3 / 4 : ℝ) * besselK ν (1 / 2)) * exp (-(x / 2)) := by rw [← besselK_def]; ring
    _ ≤ (exp (3 / 4 : ℝ) * besselK ν (1 / 2)) * (48 * x ^ (-(5 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hexp_decay (by positivity)
    _ = (48 * exp (3 / 4 : ℝ) * besselK ν (1 / 2)) * x ^ (-(5 : ℝ) / 2) := by ring

private lemma besselK_laplace_tail_p_bound (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    |∫ t in Ioi (1 : ℝ), (1 + ν ^ 2 / 2 * t ^ 2 - x / 24 * t ^ 4) * exp (-(x / 2) * t ^ 2)| ≤
      ((1 + ν ^ 2 / 2) * ((2 : ℝ) ^ (3 / 2 : ℝ) * Gamma (5 / 2 : ℝ)) +
        (1 / 24) * ((2 : ℝ) ^ (5 / 2 : ℝ) * Gamma (7 / 2 : ℝ))) * x ^ (-(5 : ℝ) / 2) := by
  let p : ℝ → ℝ := fun t ↦ (1 + ν ^ 2 / 2 * t ^ 2 - x / 24 * t ^ 4) * exp (-(x / 2) * t ^ 2)
  have hp_int : IntegrableOn p (Ioi 0) := integrableOn_poly_gaussian ν hx
  let maj : ℝ → ℝ := fun t ↦
    (1 + ν ^ 2 / 2) * (t ^ 4 * exp (-(x / 2) * t ^ 2)) +
      (x / 24) * (t ^ 6 * exp (-(x / 2) * t ^ 2))
  have hi4 : IntegrableOn (fun t : ℝ ↦ (1 + ν ^ 2 / 2) * (t ^ 4 * exp (-(x / 2) * t ^ 2)))
      (Ioi 0) := (integrableOn_pow_even_mul_exp_neg_half_mul_sq 2 hx).const_mul _
  have hi6 : IntegrableOn (fun t : ℝ ↦ (x / 24) * (t ^ 6 * exp (-(x / 2) * t ^ 2)))
      (Ioi 0) := (integrableOn_pow_even_mul_exp_neg_half_mul_sq 3 hx).const_mul _
  have hmaj_int : IntegrableOn maj (Ioi 0) := hi4.add hi6
  have hbd : ∀ t ∈ Ioi (1 : ℝ), ‖p t‖ ≤ maj t := fun t (ht : 1 < t) ↦ by
    have ht1 : 1 ≤ t := ht.le
    have h1t4 : 1 ≤ t ^ 4 := one_le_pow₀ ht1
    have ht2t4 : t ^ 2 ≤ t ^ 4 := by nlinarith [sq_nonneg t]
    have ht4t6 : t ^ 4 ≤ t ^ 6 := by nlinarith [pow_nonneg (by linarith : 0 ≤ t) 4]
    rw [norm_eq_abs]
    dsimp only [p, maj]
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have hpoly : |1 + ν ^ 2 / 2 * t ^ 2 - x / 24 * t ^ 4| ≤
        (1 + ν ^ 2 / 2) * t ^ 4 + x / 24 * t ^ 6 := by
      calc |1 + ν ^ 2 / 2 * t ^ 2 - x / 24 * t ^ 4|
          ≤ |1 + ν ^ 2 / 2 * t ^ 2| + |x / 24 * t ^ 4| := abs_sub _ _
        _ = (1 + ν ^ 2 / 2 * t ^ 2) + x / 24 * t ^ 4 := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ ≤ (1 + ν ^ 2 / 2) * t ^ 4 + x / 24 * t ^ 6 := by nlinarith [sq_nonneg ν]
    calc |1 + ν ^ 2 / 2 * t ^ 2 - x / 24 * t ^ 4| * exp (-(x / 2) * t ^ 2)
        ≤ ((1 + ν ^ 2 / 2) * t ^ 4 + x / 24 * t ^ 6) * exp (-(x / 2) * t ^ 2) :=
          mul_le_mul_of_nonneg_right hpoly (exp_pos _).le
      _ = (1 + ν ^ 2 / 2) * (t ^ 4 * exp (-(x / 2) * t ^ 2)) +
            (x / 24) * (t ^ 6 * exp (-(x / 2) * t ^ 2)) := by ring
  obtain ⟨hI4, hI6, _⟩ := besselK_laplace_moment_scale hx
  have hmaj_val : ∫ t in Ioi (0 : ℝ), maj t =
      ((1 + ν ^ 2 / 2) * ((2 : ℝ) ^ (3 / 2 : ℝ) * Gamma (5 / 2 : ℝ)) +
        (1 / 24) * ((2 : ℝ) ^ (5 / 2 : ℝ) * Gamma (7 / 2 : ℝ))) * x ^ (-(5 : ℝ) / 2) := by
    dsimp only [maj]
    rw [integral_add hi4 hi6, integral_const_mul, integral_const_mul]
    linear_combination (1 + ν ^ 2 / 2) * hI4 + (1 / 24 : ℝ) * hI6
  calc |∫ t in Ioi (1 : ℝ), p t|
      ≤ ∫ t in Ioi (1 : ℝ), ‖p t‖ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          p (μ := volume.restrict (Ioi 1))
    _ ≤ ∫ t in Ioi (1 : ℝ), maj t :=
        setIntegral_mono_on (hp_int.mono_set (Ioi_subset_Ioi zero_le_one)).norm
          (hmaj_int.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi hbd
    _ ≤ ∫ t in Ioi (0 : ℝ), maj t := by
        refine setIntegral_mono_set hmaj_int ?_ (Ioi_subset_Ioi zero_le_one).eventuallySubset
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        dsimp only [maj]; positivity
    _ = _ := hmaj_val

/-! ### Two-term and leading-order large-argument expansion of `Real.besselK` -/

/-- **Two-term large-argument asymptotic expansion of `Real.besselK`**: for every real order
`ν : ℝ`, there exists a constant `C > 0` such that for all `x ≥ 1`,
`|K_ν(x) - √(π / (2 * x)) * exp (-x) * (1 + (4 * ν ^ 2 - 1) / (8 * x))|` is bounded by
`C * x ^ (-5 / 2) * exp (-x)`. -/
theorem exists_abs_besselK_sub_two_term_le (ν : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |besselK ν x - sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * ν ^ 2 - 1) / (8 * x))| ≤
        C * x ^ (-(5 : ℝ) / 2) * exp (-x) := by
  let M4 : ℝ := (2 : ℝ) ^ (3 / 2 : ℝ) * Gamma (5 / 2 : ℝ)
  let M6 : ℝ := (2 : ℝ) ^ (5 / 2 : ℝ) * Gamma (7 / 2 : ℝ)
  let M8 : ℝ := (2 : ℝ) ^ (7 / 2 : ℝ) * Gamma (9 / 2 : ℝ)
  have hM4 : 0 < M4 := mul_pos (rpow_pos_of_pos two_pos _) (Gamma_pos_of_pos (by norm_num))
  have hM6 : 0 < M6 := mul_pos (rpow_pos_of_pos two_pos _) (Gamma_pos_of_pos (by norm_num))
  have hM8 : 0 < M8 := mul_pos (rpow_pos_of_pos two_pos _) (Gamma_pos_of_pos (by norm_num))
  let C : ℝ :=
    ((ν ^ 4 * exp |ν|) * M4 + ((exp 1 + ν ^ 2 / 24) * exp |ν|) * M6 +
      (exp 2 / 2 * exp |ν|) * M8) +
    (48 * exp (3 / 4 : ℝ) * besselK ν (1 / 2)) +
    ((1 + ν ^ 2 / 2) * M4 + (1 / 24) * M6)
  have hKhalf : 0 < besselK ν (1 / 2) := besselK_pos ν (by norm_num)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun x hx1 ↦ ?_⟩
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  let f : ℝ → ℝ := fun t ↦ exp (-x * (cosh t - 1)) * cosh (ν * t)
  let p : ℝ → ℝ := fun t ↦ (1 + ν ^ 2 / 2 * t ^ 2 - x / 24 * t ^ 4) * exp (-(x / 2) * t ^ 2)
  have hf_int : IntegrableOn f (Ioi 0) := integrableOn_besselK_shifted ν hx
  have hf_eq : ∫ t in Ioi (0 : ℝ), f t = exp x * besselK ν x := by
    rw [besselK_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [f]; rw [← mul_assoc, ← exp_add]; congr 2; ring
  have hp_int : IntegrableOn p (Ioi 0) := integrableOn_poly_gaussian ν hx
  have hsplit : exp x * besselK ν x - sqrt (π / (2 * x)) * (1 + (4 * ν ^ 2 - 1) / (8 * x)) =
      (∫ t in Ioc (0 : ℝ) 1, (f t - p t)) + (∫ t in Ioi (1 : ℝ), f t) -
        ∫ t in Ioi (1 : ℝ), p t := by
    have hIoi : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hf1 : IntegrableOn f (Ioc 0 1) := hf_int.mono_set Ioc_subset_Ioi_self
    have hf2 : IntegrableOn f (Ioi 1) := hf_int.mono_set (Ioi_subset_Ioi zero_le_one)
    have hp1 : IntegrableOn p (Ioc 0 1) := hp_int.mono_set Ioc_subset_Ioi_self
    have hp2 : IntegrableOn p (Ioi 1) := hp_int.mono_set (Ioi_subset_Ioi zero_le_one)
    have hf_split : exp x * besselK ν x =
        (∫ t in Ioc (0 : ℝ) 1, f t) + ∫ t in Ioi (1 : ℝ), f t := by
      rw [← hf_eq, hIoi, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf1 hf2]
    have hp_split : sqrt (π / (2 * x)) * (1 + (4 * ν ^ 2 - 1) / (8 * x)) =
        (∫ t in Ioc (0 : ℝ) 1, p t) + ∫ t in Ioi (1 : ℝ), p t := by
      rw [← integral_poly_gaussian ν hx, hIoi,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hp1 hp2]
    rw [hf_split, hp_split, integral_sub hf1 hp1]; ring
  have hT1 := besselK_laplace_main_bound ν hx
  have hT2 := besselK_laplace_tail_f_bound ν hx1
  have hT3 := besselK_laplace_tail_p_bound ν hx
  have hscaled : |exp x * besselK ν x - sqrt (π / (2 * x)) * (1 + (4 * ν ^ 2 - 1) / (8 * x))| ≤
      C * x ^ (-(5 : ℝ) / 2) := by
    rw [hsplit]
    calc |(∫ t in Ioc (0 : ℝ) 1, (f t - p t)) + (∫ t in Ioi (1 : ℝ), f t) -
            ∫ t in Ioi (1 : ℝ), p t|
        ≤ |(∫ t in Ioc (0 : ℝ) 1, (f t - p t)) + ∫ t in Ioi (1 : ℝ), f t| +
            |∫ t in Ioi (1 : ℝ), p t| := abs_sub _ _
      _ ≤ |∫ t in Ioc (0 : ℝ) 1, (f t - p t)| + |∫ t in Ioi (1 : ℝ), f t| +
            |∫ t in Ioi (1 : ℝ), p t| := by gcongr; exact abs_add_le _ _
      _ ≤ C * x ^ (-(5 : ℝ) / 2) := by
          dsimp only [C, M4, M6, M8]
          linarith
  have hrew : besselK ν x - sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * ν ^ 2 - 1) / (8 * x)) =
      exp (-x) * (exp x * besselK ν x - sqrt (π / (2 * x)) * (1 + (4 * ν ^ 2 - 1) / (8 * x))) := by
    rw [mul_sub, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]; ring
  rw [hrew, abs_mul, abs_of_pos (exp_pos _)]
  calc exp (-x) * |exp x * besselK ν x - sqrt (π / (2 * x)) * (1 + (4 * ν ^ 2 - 1) / (8 * x))|
      ≤ exp (-x) * (C * x ^ (-(5 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hscaled (exp_pos _).le
    _ = C * x ^ (-(5 : ℝ) / 2) * exp (-x) := by ring

/-- **Leading-order large-argument asymptotic error bound for `Real.besselK`**: for every real
order `ν : ℝ`, there exists `C > 0` such that for all `x ≥ 1`,
`|K_ν(x) - √(π / (2 * x)) * exp (-x)| ≤ C * x ^ (-3 / 2) * exp (-x)`. -/
theorem exists_abs_besselK_sub_leading_le (ν : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |besselK ν x - sqrt (π / (2 * x)) * exp (-x)| ≤ C * x ^ (-(3 : ℝ) / 2) * exp (-x) := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_abs_besselK_sub_two_term_le ν
  refine ⟨C₁ + sqrt (π / 2) * |4 * ν ^ 2 - 1| / 8, by positivity, fun x hx1 ↦ ?_⟩
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hrew : besselK ν x - sqrt (π / (2 * x)) * exp (-x) =
      (besselK ν x - sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * ν ^ 2 - 1) / (8 * x))) +
        sqrt (π / (2 * x)) * exp (-x) * ((4 * ν ^ 2 - 1) / (8 * x)) := by ring
  have hpow : x ^ (-(5 : ℝ) / 2) ≤ x ^ (-(3 : ℝ) / 2) :=
    rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hsqrt_x : sqrt (π / (2 * x)) / x = sqrt (π / 2) * x ^ (-(3 : ℝ) / 2) := by
    rw [show π / (2 * x) = (π / 2) / x by ring, sqrt_div (by positivity : 0 ≤ π / 2),
      sqrt_eq_rpow x, div_div, ← rpow_add_one hx.ne', div_eq_mul_inv, ← rpow_neg hx.le]
    congr 2; norm_num
  rw [hrew]
  calc |(besselK ν x - sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * ν ^ 2 - 1) / (8 * x))) +
          sqrt (π / (2 * x)) * exp (-x) * ((4 * ν ^ 2 - 1) / (8 * x))|
      ≤ |besselK ν x - sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * ν ^ 2 - 1) / (8 * x))| +
          |sqrt (π / (2 * x)) * exp (-x) * ((4 * ν ^ 2 - 1) / (8 * x))| := abs_add_le _ _
    _ ≤ C₁ * x ^ (-(5 : ℝ) / 2) * exp (-x) +
          sqrt (π / (2 * x)) * exp (-x) * (|4 * ν ^ 2 - 1| / (8 * x)) := by
        refine add_le_add (hbd x hx1) ?_
        rw [abs_mul, abs_mul, abs_div, abs_of_pos (sqrt_pos.mpr (by positivity)),
          abs_of_pos (exp_pos _), abs_of_pos (by positivity : 0 < 8 * x)]
    _ ≤ C₁ * x ^ (-(3 : ℝ) / 2) * exp (-x) +
          (sqrt (π / 2) * |4 * ν ^ 2 - 1| / 8) * x ^ (-(3 : ℝ) / 2) * exp (-x) := by
        have h1 : C₁ * x ^ (-(5 : ℝ) / 2) * exp (-x) ≤ C₁ * x ^ (-(3 : ℝ) / 2) * exp (-x) := by
          gcongr
        have h2 : sqrt (π / (2 * x)) * exp (-x) * (|4 * ν ^ 2 - 1| / (8 * x)) =
            (sqrt (π / 2) * |4 * ν ^ 2 - 1| / 8) * x ^ (-(3 : ℝ) / 2) * exp (-x) := by
          rw [show sqrt (π / (2 * x)) * exp (-x) * (|4 * ν ^ 2 - 1| / (8 * x)) =
              (sqrt (π / (2 * x)) / x) * (|4 * ν ^ 2 - 1| / 8) * exp (-x) by ring, hsqrt_x]
          ring
        linarith
    _ = (C₁ + sqrt (π / 2) * |4 * ν ^ 2 - 1| / 8) * x ^ (-(3 : ℝ) / 2) * exp (-x) := by ring

/-- **Leading-order large-argument limit of `Real.besselK`**: for every real order `ν : ℝ`,
`√(2 * x / π) * exp x * K_ν(x) → 1` as `x → ∞`. -/
theorem tendsto_sqrt_mul_exp_mul_besselK (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ sqrt (2 * x / π) * exp x * besselK ν x) atTop (𝓝 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_besselK_sub_leading_le ν
  have hlim : Tendsto (fun x : ℝ ↦ C * sqrt (2 / π) * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (C * sqrt (2 / π))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hlead : sqrt (2 * x / π) * exp x * (sqrt (π / (2 * x)) * exp (-x)) = 1 := by
    rw [mul_mul_mul_comm, sqrt_mul_sqrt_inv_eq_one hx, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  rw [norm_eq_abs, ← hlead, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  calc sqrt (2 * x / π) * exp x * |besselK ν x - sqrt (π / (2 * x)) * exp (-x)|
      ≤ sqrt (2 * x / π) * exp x * (C * x ^ (-(3 : ℝ) / 2) * exp (-x)) :=
        mul_le_mul_of_nonneg_left (hbd x hx1) (by positivity)
    _ = C * (sqrt (2 * x / π) * x ^ (-(3 : ℝ) / 2)) * (exp x * exp (-x)) := by ring
    _ = C * sqrt (2 / π) * x⁻¹ := by
        rw [sqrt_mul_rpow_neg_three_halves hx, ← exp_add, add_neg_cancel, exp_zero, mul_one]; ring

/-- **Second-order large-argument limit of `Real.besselK`**: for every real order `ν : ℝ`,
`x * (√(2 * x / π) * exp x * K_ν(x) - 1) → (4 * ν ^ 2 - 1) / 8` as `x → ∞`. -/
theorem tendsto_mul_sqrt_mul_exp_mul_besselK_sub_one (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ x * (sqrt (2 * x / π) * exp x * besselK ν x - 1)) atTop
      (𝓝 ((4 * ν ^ 2 - 1) / 8)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_besselK_sub_two_term_le ν
  have hlim : Tendsto (fun x : ℝ ↦ C * sqrt (2 / π) * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (C * sqrt (2 / π))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hlead : sqrt (2 * x / π) * exp x * (sqrt (π / (2 * x)) * exp (-x)) = 1 := by
    rw [mul_mul_mul_comm, sqrt_mul_sqrt_inv_eq_one hx, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hrew : x * (sqrt (2 * x / π) * exp x * besselK ν x - 1) - (4 * ν ^ 2 - 1) / 8 =
      x * (sqrt (2 * x / π) * exp x) *
        (besselK ν x - sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * ν ^ 2 - 1) / (8 * x))) := by
    have h1 : x * (sqrt (2 * x / π) * exp x) *
        (sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * ν ^ 2 - 1) / (8 * x))) =
        x + (4 * ν ^ 2 - 1) / 8 := by
      have h2 : x * (sqrt (2 * x / π) * exp x) *
          (sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * ν ^ 2 - 1) / (8 * x))) =
          x * (sqrt (2 * x / π) * exp x * (sqrt (π / (2 * x)) * exp (-x))) *
            (1 + (4 * ν ^ 2 - 1) / (8 * x)) := by ring
      rw [h2, hlead, mul_one]
      field_simp [hx.ne']
    linear_combination h1
  rw [norm_eq_abs, hrew, abs_mul, abs_of_pos (by positivity)]
  calc x * (sqrt (2 * x / π) * exp x) *
        |besselK ν x - sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * ν ^ 2 - 1) / (8 * x))|
      ≤ x * (sqrt (2 * x / π) * exp x) * (C * x ^ (-(5 : ℝ) / 2) * exp (-x)) :=
        mul_le_mul_of_nonneg_left (hbd x hx1) (by positivity)
    _ = C * x * (sqrt (2 * x / π) * x ^ (-(5 : ℝ) / 2)) * (exp x * exp (-x)) := by ring
    _ = C * sqrt (2 / π) * x⁻¹ := by
        rw [sqrt_mul_rpow_neg_five_halves hx, ← exp_add, add_neg_cancel, exp_zero, mul_one]
        field_simp [hx.ne']

/-! ### Derivative and logarithmic derivative asymptotics -/

/-- **Two-term large-argument derivative asymptotic of `Real.besselK`**: for every real order
`ν : ℝ`, there exists `C > 0` such that for all `x ≥ 1`,
`|K_ν'(x) + √(π / (2 * x)) * exp (-x) * (1 + (4 * ν ^ 2 + 3) / (8 * x))|` is bounded by
`C * x ^ (-5 / 2) * exp (-x)`. -/
theorem exists_abs_deriv_besselK_add_two_term_le (ν : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |deriv (besselK ν) x + sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * ν ^ 2 + 3) / (8 * x))| ≤
        C * x ^ (-(5 : ℝ) / 2) * exp (-x) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_abs_besselK_sub_two_term_le (ν - 1)
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_abs_besselK_sub_two_term_le (ν + 1)
  refine ⟨(C₁ + C₂) / 2, by positivity, fun x hx1 ↦ ?_⟩
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  rw [deriv_besselK_eq_neg_add_div ν hx]
  have hrew : -(besselK (ν - 1) x + besselK (ν + 1) x) / 2 +
        sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * ν ^ 2 + 3) / (8 * x)) =
      -((besselK (ν - 1) x -
          sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * (ν - 1) ^ 2 - 1) / (8 * x))) +
        (besselK (ν + 1) x -
          sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * (ν + 1) ^ 2 - 1) / (8 * x)))) / 2 := by
    field_simp [hx.ne']; ring
  rw [hrew, abs_div, abs_neg, abs_two]
  calc |(besselK (ν - 1) x -
            sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * (ν - 1) ^ 2 - 1) / (8 * x))) +
          (besselK (ν + 1) x -
            sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * (ν + 1) ^ 2 - 1) / (8 * x)))| / 2
      ≤ (|besselK (ν - 1) x -
            sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * (ν - 1) ^ 2 - 1) / (8 * x))| +
          |besselK (ν + 1) x -
            sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * (ν + 1) ^ 2 - 1) / (8 * x))|) / 2 := by
        gcongr; exact abs_add_le _ _
    _ ≤ (C₁ * x ^ (-(5 : ℝ) / 2) * exp (-x) + C₂ * x ^ (-(5 : ℝ) / 2) * exp (-x)) / 2 :=
        div_le_div_of_nonneg_right (add_le_add (hbd₁ x hx1) (hbd₂ x hx1)) zero_le_two
    _ = (C₁ + C₂) / 2 * x ^ (-(5 : ℝ) / 2) * exp (-x) := by ring

/-- **Two-term logarithmic derivative asymptotic bound for `Real.besselK`**: for every real order
`ν : ℝ`, there exists `C > 0` such that for all `x ≥ 1`,
`|K_ν'(x) / K_ν(x) + 1 + 1 / (2 * x)| ≤ C / x ^ 2`. -/
theorem exists_abs_deriv_div_besselK_add_one_add_inv_two_mul_le (ν : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |deriv (besselK ν) x / besselK ν x + 1 + 1 / (2 * x)| ≤ C / x ^ 2 := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_abs_besselK_sub_two_term_le ν
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_abs_deriv_besselK_add_two_term_le ν
  have hev : ∀ᶠ x : ℝ in atTop, (1 / 2 : ℝ) < sqrt (2 * x / π) * exp x * besselK ν x :=
    (tendsto_sqrt_mul_exp_mul_besselK ν).eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
  let R : ℝ := max 1 R₀
  have hR_ge : 1 ≤ R := le_max_left 1 R₀
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge
  let m : ℝ := min (1 / 2) (sqrt (2 / π) * exp 1 * besselK ν R)
  have hm : 0 < m := lt_min (by norm_num) (mul_pos (mul_pos (sqrt_pos.mpr (by positivity))
    (exp_pos 1)) (besselK_pos ν hR_pos))
  let C : ℝ := ((|4 * ν ^ 2 - 1| / 16) + (C₂ + 3 / 2 * C₁) * sqrt (2 / π)) / m
  refine ⟨C, by positivity, fun x hx1 ↦ ?_⟩
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hKpos : 0 < besselK ν x := besselK_pos ν hx
  set a : ℝ := sqrt (2 * x / π) * exp x * besselK ν x
  set b : ℝ := sqrt (2 * x / π) * exp x * deriv (besselK ν) x
  have ha_ge : m ≤ a := by
    by_cases hxR : R ≤ x
    · exact (min_le_left _ _).trans (hR₀ x ((le_max_right 1 R₀).trans hxR)).le
    · push Not at hxR
      refine (min_le_right _ _).trans ?_
      have harg : 2 / π ≤ 2 * x / π := by
        rw [show 2 * x / π = 2 / π * x by ring]
        exact le_mul_of_one_le_right (by positivity) hx1
      have hs : sqrt (2 / π) ≤ sqrt (2 * x / π) := sqrt_le_sqrt harg
      have he : exp 1 ≤ exp x := exp_le_exp.mpr hx1
      have hk : besselK ν R ≤ besselK ν x := besselK_anti_right ν hx hxR.le
      exact mul_le_mul (mul_le_mul hs he (exp_pos 1).le (by positivity)) hk
        (besselK_pos ν hR_pos).le (by positivity)
  have ha_pos : 0 < a := hm.trans_le ha_ge
  have hlead : sqrt (2 * x / π) * exp x * (sqrt (π / (2 * x)) * exp (-x)) = 1 := by
    rw [mul_mul_mul_comm, sqrt_mul_sqrt_inv_eq_one hx, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hεa : |a - (1 + (4 * ν ^ 2 - 1) / (8 * x))| ≤ C₁ * sqrt (2 / π) / x ^ 2 := by
    have hrew : a - (1 + (4 * ν ^ 2 - 1) / (8 * x)) =
        sqrt (2 * x / π) * exp x *
          (besselK ν x - sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * ν ^ 2 - 1) / (8 * x))) := by
      dsimp only [a]; rw [mul_sub, ← mul_assoc, hlead, one_mul]
    rw [hrew, abs_mul, abs_of_pos (by positivity)]
    calc sqrt (2 * x / π) * exp x *
          |besselK ν x - sqrt (π / (2 * x)) * exp (-x) * (1 + (4 * ν ^ 2 - 1) / (8 * x))|
        ≤ sqrt (2 * x / π) * exp x * (C₁ * x ^ (-(5 : ℝ) / 2) * exp (-x)) :=
          mul_le_mul_of_nonneg_left (hbd₁ x hx1) (by positivity)
      _ = C₁ * (sqrt (2 * x / π) * x ^ (-(5 : ℝ) / 2)) * (exp x * exp (-x)) := by ring
      _ = C₁ * sqrt (2 / π) / x ^ 2 := by
          rw [sqrt_mul_rpow_neg_five_halves hx, ← exp_add, add_neg_cancel, exp_zero, mul_one]; ring
  have hεb : |b + (1 + (4 * ν ^ 2 + 3) / (8 * x))| ≤ C₂ * sqrt (2 / π) / x ^ 2 := by
    have hrew : b + (1 + (4 * ν ^ 2 + 3) / (8 * x)) =
        sqrt (2 * x / π) * exp x *
          (deriv (besselK ν) x + sqrt (π / (2 * x)) * exp (-x) *
            (1 + (4 * ν ^ 2 + 3) / (8 * x))) := by
      dsimp only [b]; rw [mul_add, ← mul_assoc, hlead, one_mul]
    rw [hrew, abs_mul, abs_of_pos (by positivity)]
    calc sqrt (2 * x / π) * exp x *
          |deriv (besselK ν) x + sqrt (π / (2 * x)) * exp (-x) *
            (1 + (4 * ν ^ 2 + 3) / (8 * x))|
        ≤ sqrt (2 * x / π) * exp x * (C₂ * x ^ (-(5 : ℝ) / 2) * exp (-x)) :=
          mul_le_mul_of_nonneg_left (hbd₂ x hx1) (by positivity)
      _ = C₂ * (sqrt (2 * x / π) * x ^ (-(5 : ℝ) / 2)) * (exp x * exp (-x)) := by ring
      _ = C₂ * sqrt (2 / π) / x ^ 2 := by
          rw [sqrt_mul_rpow_neg_five_halves hx, ← exp_add, add_neg_cancel, exp_zero, mul_one]; ring
  have hratio : deriv (besselK ν) x / besselK ν x + 1 + 1 / (2 * x) =
      (b + (1 + 1 / (2 * x)) * a) / a := by
    dsimp only [a, b]
    have hs_ne : sqrt (2 * x / π) * exp x ≠ 0 := by positivity
    field_simp [hKpos.ne', hs_ne, hx.ne']
    ring
  have hnum : |b + (1 + 1 / (2 * x)) * a| ≤
      ((|4 * ν ^ 2 - 1| / 16) + (C₂ + 3 / 2 * C₁) * sqrt (2 / π)) / x ^ 2 := by
    have hrew : b + (1 + 1 / (2 * x)) * a =
        (4 * ν ^ 2 - 1) / (16 * x ^ 2) +
          (b + (1 + (4 * ν ^ 2 + 3) / (8 * x))) +
          (1 + 1 / (2 * x)) * (a - (1 + (4 * ν ^ 2 - 1) / (8 * x))) := by
      field_simp [hx.ne']; ring
    have h12 : 1 + 1 / (2 * x) ≤ 3 / 2 := by
      have : 1 / (2 * x) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
      linarith
    rw [hrew]
    calc |(4 * ν ^ 2 - 1) / (16 * x ^ 2) + (b + (1 + (4 * ν ^ 2 + 3) / (8 * x))) +
            (1 + 1 / (2 * x)) * (a - (1 + (4 * ν ^ 2 - 1) / (8 * x)))|
        ≤ |(4 * ν ^ 2 - 1) / (16 * x ^ 2) + (b + (1 + (4 * ν ^ 2 + 3) / (8 * x)))| +
            |(1 + 1 / (2 * x)) * (a - (1 + (4 * ν ^ 2 - 1) / (8 * x)))| := abs_add_le _ _
      _ ≤ |(4 * ν ^ 2 - 1) / (16 * x ^ 2)| + |b + (1 + (4 * ν ^ 2 + 3) / (8 * x))| +
            (1 + 1 / (2 * x)) * |a - (1 + (4 * ν ^ 2 - 1) / (8 * x))| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + 1 / (2 * x))]
          gcongr; exact abs_add_le _ _
      _ ≤ |4 * ν ^ 2 - 1| / (16 * x ^ 2) + C₂ * sqrt (2 / π) / x ^ 2 +
            (3 / 2) * (C₁ * sqrt (2 / π) / x ^ 2) := by
          rw [abs_div, abs_of_pos (by positivity : 0 < 16 * x ^ 2)]
          gcongr
      _ = ((|4 * ν ^ 2 - 1| / 16) + (C₂ + 3 / 2 * C₁) * sqrt (2 / π)) / x ^ 2 := by ring
  rw [hratio, abs_div, abs_of_pos ha_pos]
  calc |b + (1 + 1 / (2 * x)) * a| / a
      ≤ (((|4 * ν ^ 2 - 1| / 16) + (C₂ + 3 / 2 * C₁) * sqrt (2 / π)) / x ^ 2) / m :=
        div_le_div₀ (by positivity) hnum hm ha_ge
    _ = C / x ^ 2 := by dsimp only [C]; ring

/-- **Leading-order logarithmic derivative limit of `Real.besselK`**: for every real order `ν : ℝ`,
`-K_ν'(x) / K_ν(x) → 1` as `x → ∞`. -/
theorem tendsto_neg_deriv_div_besselK (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ -deriv (besselK ν) x / besselK ν x) atTop (𝓝 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_deriv_div_besselK_add_one_add_inv_two_mul_le ν
  have hlim : Tendsto (fun x : ℝ ↦ (1 / 2 + C) * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (1 / 2 + C)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hrew : -deriv (besselK ν) x / besselK ν x - 1 =
      1 / (2 * x) - (deriv (besselK ν) x / besselK ν x + 1 + 1 / (2 * x)) := by ring
  rw [norm_eq_abs, hrew]
  calc |1 / (2 * x) - (deriv (besselK ν) x / besselK ν x + 1 + 1 / (2 * x))|
      ≤ |1 / (2 * x)| + |deriv (besselK ν) x / besselK ν x + 1 + 1 / (2 * x)| := abs_sub _ _
    _ ≤ 1 / (2 * x) + C / x ^ 2 := by
        rw [abs_of_pos (by positivity)]; gcongr; exact hbd x hx1
    _ ≤ (1 / 2 + C) * x⁻¹ := by
        have hsq : C / x ^ 2 ≤ C * x⁻¹ := by
          rw [div_eq_mul_inv, sq, mul_inv]
          have : x⁻¹ * x⁻¹ ≤ x⁻¹ := by
            simpa [one_mul] using mul_le_mul_of_nonneg_right
              (inv_le_one_of_one_le₀ hx1) (inv_nonneg.mpr hx.le)
          nlinarith
        have h1 : 1 / (2 * x) = 1 / 2 * x⁻¹ := by ring
        linarith

/-- **Second-order logarithmic derivative limit of `Real.besselK`**: for every real order `ν : ℝ`,
`x * (-K_ν'(x) / K_ν(x) - 1) → 1 / 2` as `x → ∞`. -/
theorem tendsto_mul_neg_deriv_div_besselK_sub_one (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ x * (-deriv (besselK ν) x / besselK ν x - 1)) atTop (𝓝 (1 / 2)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_deriv_div_besselK_add_one_add_inv_two_mul_le ν
  have hlim : Tendsto (fun x : ℝ ↦ C * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul C
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hrew : x * (-deriv (besselK ν) x / besselK ν x - 1) - 1 / 2 =
      -(x * (deriv (besselK ν) x / besselK ν x + 1 + 1 / (2 * x))) := by
    field_simp [hx.ne']; ring
  rw [norm_eq_abs, hrew, abs_neg, abs_mul, abs_of_pos hx]
  calc x * |deriv (besselK ν) x / besselK ν x + 1 + 1 / (2 * x)|
      ≤ x * (C / x ^ 2) := mul_le_mul_of_nonneg_left (hbd x hx1) hx.le
    _ = C * x⁻¹ := by field_simp [hx.ne']

/-! ### Half-integer exact identities and sharpness witnesses -/

/-- Exact asymptotic normalization witness at `ν = 1 / 2`:
`√(2 * x / π) * exp x * K_{1/2}(x) = 1` for `0 < x`. -/
theorem sqrt_mul_exp_mul_besselK_one_half {x : ℝ} (hx : 0 < x) :
    sqrt (2 * x / π) * exp x * besselK (1 / 2) x = 1 := by
  rw [besselK_one_half hx, mul_mul_mul_comm, sqrt_mul_sqrt_inv_eq_one hx,
    ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- Exact asymptotic normalization witness at `ν = 3 / 2`:
`√(2 * x / π) * exp x * K_{3/2}(x) = 1 + 1 / x` for `0 < x`. -/
theorem sqrt_mul_exp_mul_besselK_three_halves {x : ℝ} (hx : 0 < x) :
    sqrt (2 * x / π) * exp x * besselK (3 / 2) x = 1 + 1 / x := by
  rw [besselK_three_halves hx, ← mul_assoc, mul_mul_mul_comm, sqrt_mul_sqrt_inv_eq_one hx,
    ← exp_add, add_neg_cancel, exp_zero, mul_one, one_mul]

/-- Exact logarithmic derivative witness at `ν = 1 / 2`:
`-K_{1/2}'(x) / K_{1/2}(x) = 1 + 1 / (2 * x)` for `0 < x`. -/
theorem neg_deriv_div_besselK_one_half {x : ℝ} (hx : 0 < x) :
    -deriv (besselK (1 / 2)) x / besselK (1 / 2) x = 1 + 1 / (2 * x) := by
  rw [deriv_besselK (1 / 2) hx, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    besselK_one_half hx, besselK_three_halves hx]
  have hpos : sqrt (π / (2 * x)) * exp (-x) ≠ 0 := by positivity
  field_simp [hx.ne', hpos]
  ring

/-- Sharpness witness for the leading-order error exponent `-3 / 2`: whenever `|ν| ≠ 1 / 2`, no
constant `C : ℝ` satisfies `|K_ν(x) - √(π / (2 * x)) * exp (-x)| ≤ C * x ^ (-5 / 2) * exp (-x)`
for all `x ≥ 1`. -/
theorem not_exists_abs_besselK_sub_leading_le_five_halves {ν : ℝ} (hν : |ν| ≠ 1 / 2) :
    ¬ ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |besselK ν x - sqrt (π / (2 * x)) * exp (-x)| ≤ C * x ^ (-(5 : ℝ) / 2) * exp (-x) := by
  rintro ⟨C, hbd⟩
  have hlim_lhs : Tendsto (fun x : ℝ ↦ |x * (sqrt (2 * x / π) * exp x * besselK ν x - 1)|) atTop
      (𝓝 |(4 * ν ^ 2 - 1) / 8|) :=
    (tendsto_mul_sqrt_mul_exp_mul_besselK_sub_one ν).abs
  have hlim_rhs : Tendsto (fun x : ℝ ↦ C * sqrt (2 / π) * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (C * sqrt (2 / π))
  have hle_ev : ∀ᶠ x : ℝ in atTop,
      |x * (sqrt (2 * x / π) * exp x * besselK ν x - 1)| ≤ C * sqrt (2 / π) * x⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hlead : sqrt (2 * x / π) * exp x * (sqrt (π / (2 * x)) * exp (-x)) = 1 := by
      rw [mul_mul_mul_comm, sqrt_mul_sqrt_inv_eq_one hx, ← exp_add, add_neg_cancel, exp_zero,
        mul_one]
    have hrew : x * (sqrt (2 * x / π) * exp x * besselK ν x - 1) =
        x * (sqrt (2 * x / π) * exp x) * (besselK ν x - sqrt (π / (2 * x)) * exp (-x)) := by
      linear_combination x * hlead
    rw [hrew, abs_mul, abs_of_pos (by positivity)]
    calc x * (sqrt (2 * x / π) * exp x) * |besselK ν x - sqrt (π / (2 * x)) * exp (-x)|
        ≤ x * (sqrt (2 * x / π) * exp x) * (C * x ^ (-(5 : ℝ) / 2) * exp (-x)) :=
          mul_le_mul_of_nonneg_left (hbd x hx1) (by positivity)
      _ = C * x * (sqrt (2 * x / π) * x ^ (-(5 : ℝ) / 2)) * (exp x * exp (-x)) := by ring
      _ = C * sqrt (2 / π) * x⁻¹ := by
          rw [sqrt_mul_rpow_neg_five_halves hx, ← exp_add, add_neg_cancel, exp_zero, mul_one]
          field_simp [hx.ne']
  have hle : |(4 * ν ^ 2 - 1) / 8| ≤ 0 := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle_ev
  have hzero : (4 * ν ^ 2 - 1) / 8 = 0 := abs_nonpos_iff.mp hle
  have hsq : |ν| ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [sq_abs]; linarith
  exact hν ((sq_eq_sq₀ (abs_nonneg ν) (by norm_num)).mp hsq)

end Real

end
