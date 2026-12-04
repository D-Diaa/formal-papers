module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gautschi's Inequality for Ratios of Gamma Functions

This module establishes Gautschi's classical two-sided power inequalities for ratios of real
Gamma functions (Gautschi 1959): for every $x \ge 0$ and $y \in (x - 1, x)$,
$$
  x^{x - y} < \frac{\Gamma(x + 1)}{\Gamma(y + 1)} < (y + 1)^{x - y} < (x + 1)^{x - y},
$$
together with the non-strict inequalities on $y \in (x - 1, x]$, the standard unit-interval
parametrization $x^{1 - s} < \Gamma(x + 1) / \Gamma(x + s) < (x + 1)^{1 - s}$ for $s \in (0, 1)$,
a concrete evaluation witness at $(x, y) = (1/2, 0)$, and sharpness counterexamples outside the
parameter range.

The strict inequalities are deduced from the strict log-convexity of $\Gamma$ on $(0, \infty)$,
which follows from Bohr–Mollerup convexity (`Real.convexOn_log_Gamma`) together with the shift
identity $(\log \Gamma)'(t + 1) = (\log \Gamma)'(t) + t^{-1}$.

## Main declarations

* `Real.rpow_sub_lt_Gamma_add_one_div`, `Real.Gamma_add_one_div_lt_add_one_rpow`,
  `Real.Gamma_add_one_div_lt_rpow_add_one`, `Real.gautschi_inequality_strict`:
  strict Gautschi lower and upper bounds for $x \ge 0$ and $x - 1 < y < x$.
* `Real.rpow_sub_le_Gamma_add_one_div`, `Real.Gamma_add_one_div_le_add_one_rpow`,
  `Real.Gamma_add_one_div_le_rpow_add_one`, `Real.gautschi_inequality`:
  non-strict Gautschi lower and upper bounds for $x \ge 0$ and $x - 1 < y \le x$.
* `Real.gautschi_inequality_add`, `Real.gautschi_inequality_add_strict`:
  unit-interval parametrization $x^{1 - s} \le \Gamma(x + 1) / \Gamma(x + s) \le (x + 1)^{1 - s}$
  for $x \ge 0$ and $s \in (0, 1]$ (strict for $s \in (0, 1)$).
* `Real.gautschi_witness_half`, `Real.not_gautschi_lower_of_lt_sub_one`,
  `Real.not_gautschi_lower_of_gt`, `Real.not_gautschi_upper_of_gt`:
  concrete evaluation witness at $(1/2, 0)$ and sharpness witnesses outside $x - 1 < y \le x$.
-/

public section

open Filter Set
open scoped Topology

namespace Real

section LogGammaStrictConvexity

private lemma differentiableAt_log_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (log ∘ Gamma) x := by
  have hreg : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact (differentiableAt_Gamma hreg).log (Gamma_pos_of_pos hx).ne'

private lemma deriv_log_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    deriv (log ∘ Gamma) (x + 1) = x⁻¹ + deriv (log ∘ Gamma) x := by
  have hdiff_x : DifferentiableAt ℝ (log ∘ Gamma) x := differentiableAt_log_Gamma_of_pos hx
  have hdiff_x1 : DifferentiableAt ℝ (log ∘ Gamma) (x + 1) :=
    differentiableAt_log_Gamma_of_pos (by linarith)
  have hsum : HasDerivAt (fun t : ℝ ↦ log t + (log ∘ Gamma) t)
      (x⁻¹ + deriv (log ∘ Gamma) x) x :=
    (hasDerivAt_log hx.ne').add hdiff_x.hasDerivAt
  have heq : (fun t : ℝ ↦ (log ∘ Gamma) (t + 1)) =ᶠ[𝓝 x]
      (fun t : ℝ ↦ log t + (log ∘ Gamma) t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t (ht : 0 < t)
    simp only [Function.comp_apply]
    rw [Gamma_add_one ht.ne', log_mul ht.ne' (Gamma_pos_of_pos ht).ne']
  have hderiv1 : HasDerivAt (fun t : ℝ ↦ (log ∘ Gamma) (t + 1))
      (x⁻¹ + deriv (log ∘ Gamma) x) x := hsum.congr_of_eventuallyEq heq
  have hderiv2 : HasDerivAt (fun t : ℝ ↦ (log ∘ Gamma) (t + 1))
      (deriv (log ∘ Gamma) (x + 1)) x :=
    hdiff_x1.hasDerivAt.comp_add_const x 1
  exact hderiv2.unique hderiv1

private lemma strictMonoOn_deriv_log_Gamma :
    StrictMonoOn (deriv (log ∘ Gamma)) (Ioi 0) := by
  have hmono : MonotoneOn (deriv (log ∘ Gamma)) (Ioi 0) :=
    convexOn_log_Gamma.monotoneOn_deriv fun _ hx ↦ differentiableAt_log_Gamma_of_pos hx
  intro a ha b hb hab
  have hle : deriv (log ∘ Gamma) (a + 1) ≤ deriv (log ∘ Gamma) (b + 1) :=
    hmono (mem_Ioi.mpr (by linarith [mem_Ioi.mp ha]))
      (mem_Ioi.mpr (by linarith [mem_Ioi.mp hb])) (by linarith)
  rw [deriv_log_Gamma_add_one (mem_Ioi.mp ha), deriv_log_Gamma_add_one (mem_Ioi.mp hb)] at hle
  have hinv : b⁻¹ < a⁻¹ := inv_strictAnti₀ (mem_Ioi.mp ha) hab
  linarith

private lemma strictConvexOn_log_Gamma :
    StrictConvexOn ℝ (Ioi 0) (log ∘ Gamma) := by
  have hcont : ContinuousOn (log ∘ Gamma) (Ioi 0) := fun x hx ↦
    (differentiableAt_log_Gamma_of_pos (mem_Ioi.mp hx)).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (deriv (log ∘ Gamma)) (interior (Ioi (0 : ℝ))) := by
    rw [interior_Ioi]
    exact strictMonoOn_deriv_log_Gamma
  exact hmono.strictConvexOn_of_deriv (convex_Ioi 0) hcont

end LogGammaStrictConvexity

section GautschiInequalities

/-- **Strict Gautschi lower bound**: for $x \ge 0$ and $x - 1 < y < x$,
$x^{x - y} < \Gamma(x + 1) / \Gamma(y + 1)$. -/
theorem rpow_sub_lt_Gamma_add_one_div {x y : ℝ} (hx : 0 ≤ x)
    (hy_lo : x - 1 < y) (hy_hi : y < x) :
    x ^ (x - y) < Gamma (x + 1) / Gamma (y + 1) := by
  have hy1 : 0 < y + 1 := by linarith
  have hGy1 : 0 < Gamma (y + 1) := Gamma_pos_of_pos hy1
  rcases hx.eq_or_lt with rfl | hx_pos
  · have hs : 0 - y ≠ 0 := by linarith
    rw [zero_rpow hs]
    exact div_pos (by simp) hGy1
  · let s : ℝ := x - y
    have hs0 : 0 < s := by dsimp [s]; linarith
    have hs1 : 0 < 1 - s := by dsimp [s]; linarith
    have hsum : s + (1 - s) = 1 := by ring
    have hcomb : y + 1 = s * x + (1 - s) * (x + 1) := by dsimp [s]; ring
    have hconv := strictConvexOn_log_Gamma.2 (mem_Ioi.mpr hx_pos)
      (mem_Ioi.mpr (by linarith : 0 < x + 1)) (by linarith : x ≠ x + 1) hs0 hs1 hsum
    simp only [Function.comp_apply, smul_eq_mul] at hconv
    rw [← hcomb] at hconv
    have hGx : 0 < Gamma x := Gamma_pos_of_pos hx_pos
    have hGx1 : 0 < Gamma (x + 1) := Gamma_pos_of_pos (by linarith)
    have hlog_rec : log (Gamma (x + 1)) = log x + log (Gamma x) := by
      rw [Gamma_add_one hx_pos.ne', log_mul hx_pos.ne' hGx.ne']
    have hsimp : s * log (Gamma x) + (1 - s) * log (Gamma (x + 1)) =
        log (Gamma (x + 1)) - s * log x := by
      rw [hlog_rec]
      ring
    have hlt_log : s * log x < log (Gamma (x + 1) / Gamma (y + 1)) := by
      rw [log_div hGx1.ne' hGy1.ne']
      linarith [hconv, hsimp]
    have hexp := exp_lt_exp.mpr hlt_log
    rw [exp_log (div_pos hGx1 hGy1), mul_comm s (log x), ← rpow_def_of_pos hx_pos s] at hexp
    exact hexp

/-- **Strict Gautschi intermediate upper bound**: for $x \ge 0$ and $x - 1 < y < x$,
$\Gamma(x + 1) / \Gamma(y + 1) < (y + 1)^{x - y}$. -/
theorem Gamma_add_one_div_lt_add_one_rpow {x y : ℝ} (hx : 0 ≤ x)
    (hy_lo : x - 1 < y) (hy_hi : y < x) :
    Gamma (x + 1) / Gamma (y + 1) < (y + 1) ^ (x - y) := by
  have hy1 : 0 < y + 1 := by linarith
  have hy2 : 0 < y + 2 := by linarith
  have hx1 : 0 < x + 1 := by linarith
  let s : ℝ := x - y
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hs1 : 0 < 1 - s := by dsimp [s]; linarith
  have hsum : (1 - s) + s = 1 := by ring
  have hcomb : x + 1 = (1 - s) * (y + 1) + s * (y + 2) := by dsimp [s]; ring
  have hconv := strictConvexOn_log_Gamma.2 (mem_Ioi.mpr hy1) (mem_Ioi.mpr hy2)
    (by linarith : y + 1 ≠ y + 2) hs1 hs0 hsum
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  rw [← hcomb] at hconv
  have hGy1 : 0 < Gamma (y + 1) := Gamma_pos_of_pos hy1
  have hGx1 : 0 < Gamma (x + 1) := Gamma_pos_of_pos hx1
  have hlog_rec : log (Gamma (y + 2)) = log (y + 1) + log (Gamma (y + 1)) := by
    have heq : y + 2 = (y + 1) + 1 := by ring
    rw [heq, Gamma_add_one hy1.ne', log_mul hy1.ne' hGy1.ne']
  have hsimp : (1 - s) * log (Gamma (y + 1)) + s * log (Gamma (y + 2)) =
      log (Gamma (y + 1)) + s * log (y + 1) := by
    rw [hlog_rec]
    ring
  have hlt_log : log (Gamma (x + 1) / Gamma (y + 1)) < s * log (y + 1) := by
    rw [log_div hGx1.ne' hGy1.ne']
    linarith [hconv, hsimp]
  have hexp := exp_lt_exp.mpr hlt_log
  rw [exp_log (div_pos hGx1 hGy1), mul_comm s (log (y + 1)), ← rpow_def_of_pos hy1 s] at hexp
  exact hexp

/-- **Strict Gautschi upper bound**: for $x \ge 0$ and $x - 1 < y < x$,
$\Gamma(x + 1) / \Gamma(y + 1) < (x + 1)^{x - y}$. -/
theorem Gamma_add_one_div_lt_rpow_add_one {x y : ℝ} (hx : 0 ≤ x)
    (hy_lo : x - 1 < y) (hy_hi : y < x) :
    Gamma (x + 1) / Gamma (y + 1) < (x + 1) ^ (x - y) := by
  have hy1 : 0 < y + 1 := by linarith
  have hmid := Gamma_add_one_div_lt_add_one_rpow hx hy_lo hy_hi
  have hrpow : (y + 1) ^ (x - y) < (x + 1) ^ (x - y) :=
    rpow_lt_rpow hy1.le (by linarith) (by linarith)
  exact hmid.trans hrpow

/-- **Strict two-sided Gautschi inequality**: for $x \ge 0$ and $x - 1 < y < x$,
$x^{x - y} < \Gamma(x + 1) / \Gamma(y + 1) < (x + 1)^{x - y}$. -/
theorem gautschi_inequality_strict {x y : ℝ} (hx : 0 ≤ x)
    (hy_lo : x - 1 < y) (hy_hi : y < x) :
    x ^ (x - y) < Gamma (x + 1) / Gamma (y + 1) ∧
      Gamma (x + 1) / Gamma (y + 1) < (x + 1) ^ (x - y) :=
  ⟨rpow_sub_lt_Gamma_add_one_div hx hy_lo hy_hi,
    Gamma_add_one_div_lt_rpow_add_one hx hy_lo hy_hi⟩

/-- **Gautschi lower bound**: for $x \ge 0$ and $x - 1 < y \le x$,
$x^{x - y} \le \Gamma(x + 1) / \Gamma(y + 1)$. -/
theorem rpow_sub_le_Gamma_add_one_div {x y : ℝ} (hx : 0 ≤ x)
    (hy_lo : x - 1 < y) (hy_hi : y ≤ x) :
    x ^ (x - y) ≤ Gamma (x + 1) / Gamma (y + 1) := by
  rcases hy_hi.eq_or_lt with hy_eq | hy_lt
  · have hGx1 : Gamma (x + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    rw [hy_eq, sub_self, rpow_zero, div_self hGx1]
  · exact (rpow_sub_lt_Gamma_add_one_div hx hy_lo hy_lt).le

/-- **Gautschi intermediate upper bound**: for $x \ge 0$ and $x - 1 < y \le x$,
$\Gamma(x + 1) / \Gamma(y + 1) \le (y + 1)^{x - y}$. -/
theorem Gamma_add_one_div_le_add_one_rpow {x y : ℝ} (hx : 0 ≤ x)
    (hy_lo : x - 1 < y) (hy_hi : y ≤ x) :
    Gamma (x + 1) / Gamma (y + 1) ≤ (y + 1) ^ (x - y) := by
  rcases hy_hi.eq_or_lt with hy_eq | hy_lt
  · have hGx1 : Gamma (x + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    rw [hy_eq, sub_self, rpow_zero, div_self hGx1]
  · exact (Gamma_add_one_div_lt_add_one_rpow hx hy_lo hy_lt).le

/-- **Gautschi upper bound**: for $x \ge 0$ and $x - 1 < y \le x$,
$\Gamma(x + 1) / \Gamma(y + 1) \le (x + 1)^{x - y}$. -/
theorem Gamma_add_one_div_le_rpow_add_one {x y : ℝ} (hx : 0 ≤ x)
    (hy_lo : x - 1 < y) (hy_hi : y ≤ x) :
    Gamma (x + 1) / Gamma (y + 1) ≤ (x + 1) ^ (x - y) := by
  rcases hy_hi.eq_or_lt with hy_eq | hy_lt
  · have hGx1 : Gamma (x + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    rw [hy_eq, sub_self, rpow_zero, div_self hGx1]
  · exact (Gamma_add_one_div_lt_rpow_add_one hx hy_lo hy_lt).le

/-- **Gautschi's two-sided inequality**: for $x \ge 0$ and $x - 1 < y \le x$,
$x^{x - y} \le \Gamma(x + 1) / \Gamma(y + 1) \le (x + 1)^{x - y}$. -/
theorem gautschi_inequality {x y : ℝ} (hx : 0 ≤ x)
    (hy_lo : x - 1 < y) (hy_hi : y ≤ x) :
    x ^ (x - y) ≤ Gamma (x + 1) / Gamma (y + 1) ∧
      Gamma (x + 1) / Gamma (y + 1) ≤ (x + 1) ^ (x - y) :=
  ⟨rpow_sub_le_Gamma_add_one_div hx hy_lo hy_hi,
    Gamma_add_one_div_le_rpow_add_one hx hy_lo hy_hi⟩

/-- **Unit-interval parametrization of Gautschi's inequality**: for $x \ge 0$ and $0 < s \le 1$,
$x^{1 - s} \le \Gamma(x + 1) / \Gamma(x + s) \le (x + 1)^{1 - s}$. -/
theorem gautschi_inequality_add {x s : ℝ} (hx : 0 ≤ x) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    x ^ (1 - s) ≤ Gamma (x + 1) / Gamma (x + s) ∧
      Gamma (x + 1) / Gamma (x + s) ≤ (x + 1) ^ (1 - s) := by
  have hy_lo : x - 1 < x + s - 1 := by linarith
  have hy_hi : x + s - 1 ≤ x := by linarith
  have h1 := rpow_sub_le_Gamma_add_one_div hx hy_lo hy_hi
  have h2 := Gamma_add_one_div_le_rpow_add_one hx hy_lo hy_hi
  have he1 : x - (x + s - 1) = 1 - s := by ring
  have he2 : x + s - 1 + 1 = x + s := by ring
  rw [he1, he2] at h1 h2
  exact ⟨h1, h2⟩

/-- **Strict unit-interval parametrization of Gautschi's inequality**: for $x \ge 0$ and
$0 < s < 1$, $x^{1 - s} < \Gamma(x + 1) / \Gamma(x + s) < (x + 1)^{1 - s}$. -/
theorem gautschi_inequality_add_strict {x s : ℝ} (hx : 0 ≤ x) (hs0 : 0 < s) (hs1 : s < 1) :
    x ^ (1 - s) < Gamma (x + 1) / Gamma (x + s) ∧
      Gamma (x + 1) / Gamma (x + s) < (x + 1) ^ (1 - s) := by
  have hy_lo : x - 1 < x + s - 1 := by linarith
  have hy_hi : x + s - 1 < x := by linarith
  have h := gautschi_inequality_strict hx hy_lo hy_hi
  have he1 : x - (x + s - 1) = 1 - s := by ring
  have he2 : x + s - 1 + 1 = x + s := by ring
  rw [he1, he2] at h
  exact h

end GautschiInequalities

section Witnesses

/-- Concrete evaluation witness at $(x, y) = (1/2, 0)$:
$1 / \sqrt{2} < \Gamma(3/2)/\Gamma(1) = \sqrt{\pi}/2 < \sqrt{3/2}$. -/
theorem gautschi_witness_half :
    1 / √2 < Gamma (1 / 2 + 1) / Gamma (0 + 1) ∧
      Gamma (1 / 2 + 1) / Gamma (0 + 1) = √π / 2 ∧
      Gamma (1 / 2 + 1) / Gamma (0 + 1) < √(3 / 2) := by
  have h := gautschi_inequality_strict (x := (1 / 2 : ℝ)) (y := (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hval : Gamma ((1 / 2 : ℝ) + 1) / Gamma ((0 : ℝ) + 1) = √π / 2 := by
    rw [zero_add, Gamma_one, div_one, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  have hlo : (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) - 0) = 1 / √2 := by
    rw [sub_zero, ← sqrt_eq_rpow, sqrt_div (by norm_num), sqrt_one]
  have hhi : ((1 / 2 : ℝ) + 1) ^ ((1 / 2 : ℝ) - 0) = √(3 / 2) := by
    rw [sub_zero, ← sqrt_eq_rpow]
    norm_num
  rw [hlo, hhi] at h
  exact ⟨h.1, hval, h.2⟩

/-- Sharpness witness for $y < x - 1$: at $(x, y) = (2, 0)$,
$2^{2 - 0} = 4 > 2 = \Gamma(3)/\Gamma(1)$, so Gautschi's lower bound fails. -/
theorem not_gautschi_lower_of_lt_sub_one :
    ¬ ((2 : ℝ) ^ ((2 : ℝ) - 0) ≤ Gamma ((2 : ℝ) + 1) / Gamma ((0 : ℝ) + 1)) := by
  have hG3 : Gamma ((2 : ℝ) + 1) = 2 := by
    rw [show (2 : ℝ) + 1 = 3 by norm_num, Gamma_ofNat_eq_factorial]
    norm_num
  rw [zero_add, Gamma_one, div_one, hG3]
  norm_num

/-- Sharpness witness for $x < y$: at $(x, y) = (2, 3)$,
$2^{2 - 3} = 1/2 > 1/3 = \Gamma(3)/\Gamma(4)$, so Gautschi's lower bound fails. -/
theorem not_gautschi_lower_of_gt :
    ¬ ((2 : ℝ) ^ ((2 : ℝ) - 3) ≤ Gamma ((2 : ℝ) + 1) / Gamma ((3 : ℝ) + 1)) := by
  have hG3 : Gamma ((2 : ℝ) + 1) = 2 := by
    rw [show (2 : ℝ) + 1 = 3 by norm_num, Gamma_ofNat_eq_factorial]
    norm_num
  have hG4 : Gamma ((3 : ℝ) + 1) = 6 := by
    rw [show (3 : ℝ) + 1 = 4 by norm_num, Gamma_ofNat_eq_factorial]
    norm_num
  rw [hG3, hG4]
  norm_num

/-- Sharpness witness for $x < y$: at $(x, y) = (0, 1/2)$,
$\Gamma(1)/\Gamma(3/2) = 2/\sqrt{\pi} > 1 = (0 + 1)^{0 - 1/2}$, so Gautschi's upper bound
fails. -/
theorem not_gautschi_upper_of_gt :
    ¬ (Gamma ((0 : ℝ) + 1) / Gamma ((1 / 2 : ℝ) + 1) ≤ ((0 : ℝ) + 1) ^ ((0 : ℝ) - 1 / 2)) := by
  have hG32 : Gamma ((1 / 2 : ℝ) + 1) = √π / 2 := by
    rw [Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  rw [zero_add, Gamma_one, hG32, one_rpow]
  have hsqrt : √π < 2 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact sqrt_lt_sqrt pi_pos.le (by linarith [pi_lt_four])
  have hsqrt_pos : 0 < √π := sqrt_pos.mpr pi_pos
  intro hle
  rw [one_div, inv_div, div_le_one hsqrt_pos] at hle
  linarith

end Witnesses

end Real

end
