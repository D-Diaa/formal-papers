module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Redheffer and Zhu–Sun Trigonometric Inequalities

This module develops Redheffer's rational lower bound for the unnormalized sinc function and the
sharp Zhu–Sun two-sided power-exponent characterization on $(0, \pi)$.

For every nonzero real $x$, Redheffer's inequality states that
$$\frac{\pi^2 - x^2}{\pi^2 + x^2} \le \frac{\sin x}{x},$$
with strict inequality on $(0, \pi)$ (and by evenness on $(-\pi, 0)$). Combining this bound with
the duplication identity $\sin x = 2\sin(x/2)\cos(x/2)$ yields
$(\pi^2 - x^2)/(\pi^2 + x^2) < \cos(x/2)$ on $(0, \pi)$. Raising the positive Redheffer quotient
on $(0, \pi)$ to real powers gives the sharp upper bound
$$\frac{\sin x}{x} < \left(\frac{\pi^2 - x^2}{\pi^2 + x^2}\right)^{\pi^2 / 12}
  \qquad (0 < x < \pi),$$
and the Zhu–Sun characterization that
$$\left(\frac{\pi^2 - x^2}{\pi^2 + x^2}\right)^\beta \le \frac{\sin x}{x}
  \le \left(\frac{\pi^2 - x^2}{\pi^2 + x^2}\right)^\alpha
  \qquad \text{for all } x \in (0, \pi)$$
holds if and only if $\alpha \le \pi^2 / 12$ and $1 \le \beta$.

## Main declarations

* `Real.redheffer_rat_pos_of_mem_Ioo`, `Real.redheffer_rat_lt_one`: strict positivity on $(0, a)$
  and strict upper bound by $1$ away from $0$ for the rational Redheffer quotient
  $(a^2 - x^2) / (a^2 + x^2)$.
* `Real.redheffer_sin_lt_of_mem_Ioo`, `Real.redheffer_sin_le`, `Real.redheffer_sinc_le`: strict
  Redheffer inequality on $(0, \pi)$, global nonstrict inequality on $\mathbb{R} \setminus \{0\}$,
  and the unconditional `Real.sinc` formulation on all of $\mathbb{R}$.
* `Real.redheffer_cos_half_lt`: strict half-angle cosine bound
  $(\pi^2 - x^2) / (\pi^2 + x^2) < \cos(x / 2)$ on $(0, \pi)$.
* `Real.sin_div_lt_redheffer_rpow_pi_sq_div_twelve`: sharp upper power bound
  $(\sin x) / x < ((\pi^2 - x^2) / (\pi^2 + x^2))^{\pi^2 / 12}$ on $(0, \pi)$.
* `Real.zhu_sun_sin_rpow_iff`: complete characterization of all real exponent pairs
  $(\alpha, \beta)$ for which the two-sided Redheffer power inequality holds on $(0, \pi)$.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Real

/-! ### Alternating Taylor polynomial bounds on `[0, ∞)` -/

private lemma redheffer_nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hderiv : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ 0, 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hcont : ContinuousOn f (Set.Ici 0) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := le_of_lt ht
      rw [(hderiv t ht0).deriv]
      exact hf' t ht0
  exact hf0.trans (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

private lemma redheffer_sin_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x := by
  have h := redheffer_nonneg_of_hasDerivAt_nonneg (f := fun t ↦ t - sin t) (f' := fun t ↦ 1 - cos t)
    (by simp)
    (fun t _ ↦ (hasDerivAt_id' t).sub (hasDerivAt_sin t))
    (fun t _ ↦ sub_nonneg.mpr (cos_le_one t)) hx
  linarith

private lemma redheffer_one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ cos x := by
  have h := redheffer_nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ cos t - (1 - t ^ 2 / 2)) (f' := fun t ↦ t - sin t)
    (by simp)
    (fun t _ ↦ by
      convert (hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2)) using 1
      ring)
    (fun t ht ↦ sub_nonneg.mpr (redheffer_sin_le_of_nonneg ht)) hx
  linarith

private lemma redheffer_sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ sin x := by
  have h := redheffer_nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ sin t - (t - t ^ 3 / 6)) (f' := fun t ↦ cos t - (1 - t ^ 2 / 2))
    (by simp)
    (fun t _ ↦ by
      convert (hasDerivAt_sin t).sub ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6))
        using 1
      ring)
    (fun t ht ↦ sub_nonneg.mpr (redheffer_one_sub_sq_div_two_le_cos ht)) hx
  linarith

private lemma redheffer_cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := redheffer_nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t) (f' := fun t ↦ sin t - (t - t ^ 3 / 6))
    (by simp)
    (fun t _ ↦ by
      convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (hasDerivAt_cos t) using 1
      ring)
    (fun t ht ↦ sub_nonneg.mpr (redheffer_sub_cube_div_six_le_sin ht)) hx
  linarith

private lemma redheffer_sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := redheffer_nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t)
    (f' := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t)
    (by simp)
    (fun t _ ↦ by
      convert (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (hasDerivAt_sin t) using 1
      ring)
    (fun t ht ↦ sub_nonneg.mpr (redheffer_cos_le_taylor4 ht)) hx
  linarith

private lemma redheffer_taylor6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have h := redheffer_nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t)
    (by simp)
    (fun t _ ↦ by
      convert (hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
        ((hasDerivAt_pow 6 t).div_const 720)) using 1
      ring)
    (fun t ht ↦ sub_nonneg.mpr (redheffer_sin_le_taylor5 ht)) hx
  linarith

private lemma redheffer_taylor7_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have h := redheffer_nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t ↦ cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (by simp)
    (fun t _ ↦ by
      convert (hasDerivAt_sin t).sub ((((hasDerivAt_id' t).sub
        ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
        ((hasDerivAt_pow 7 t).div_const 5040)) using 1
      ring)
    (fun t ht ↦ sub_nonneg.mpr (redheffer_taylor6_le_cos ht)) hx
  linarith

/-! ### Rational Redheffer quotient bounds -/

/-- For `0 < a` and `x ∈ (0, a)`, the rational Redheffer quotient
`(a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2)` is strictly positive. -/
theorem redheffer_rat_pos_of_mem_Ioo {a x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Ioo 0 a) :
    0 < (a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) := by
  have hnum : 0 < a ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2, ha]
  have hden : 0 < a ^ 2 + x ^ 2 := by nlinarith [hx.1, ha]
  exact div_pos hnum hden

/-- For `0 < a` and `x ≠ 0`, the rational Redheffer quotient `(a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2)`
is strictly less than `1`. -/
theorem redheffer_rat_lt_one {a x : ℝ} (ha : 0 < a) (hx : x ≠ 0) :
    (a ^ 2 - x ^ 2) / (a ^ 2 + x ^ 2) < 1 := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hden : 0 < a ^ 2 + x ^ 2 := add_pos (sq_pos_of_pos ha) hx2
  rw [div_lt_one hden]
  linarith

/-! ### Redheffer's sine and half-angle cosine inequalities -/

private lemma redheffer_deriv_num_pos_left {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ π / 2) :
    0 < (x ^ 4 + 4 * π ^ 2 * x ^ 2 - π ^ 4) * sin x + x * (π ^ 4 - x ^ 4) * cos x := by
  have hpi0 : (3.14 : ℝ) < π := pi_gt_d2
  have hpi1 : π < 3.15 := pi_lt_d2
  have hpi2_lo : (9.8596 : ℝ) < π ^ 2 := by nlinarith
  have hpi2_hi : π ^ 2 < 9.9225 := by nlinarith
  have hpi4_lo : (97.2117 : ℝ) < π ^ 4 := by nlinarith
  have hpi4_hi : π ^ 4 < 98.4561 := by nlinarith
  set u : ℝ := x ^ 2
  have hu0 : 0 < u := sq_pos_of_pos hx0
  have hu_hi : u ≤ (π / 2) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos hx0, abs_of_pos (half_pos pi_pos)]; exact hx1)
  have hu_num : u < 2.481 := by linarith
  have hcos : 1 - u / 2 + u ^ 2 / 24 - u ^ 3 / 720 ≤ cos x := by
    have h := redheffer_taylor6_le_cos hx0.le
    have heq : 1 - u / 2 + u ^ 2 / 24 - u ^ 3 / 720 =
        1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 := by simp [u]; ring
    rwa [heq]
  have hpi4_pos : 0 < π ^ 4 - u ^ 2 := by nlinarith
  have hcos_term : x * (π ^ 4 - u ^ 2) * (1 - u / 2 + u ^ 2 / 24 - u ^ 3 / 720) ≤
      x * (π ^ 4 - x ^ 4) * cos x := by
    have heq : π ^ 4 - x ^ 4 = π ^ 4 - u ^ 2 := by simp [u]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hcos (mul_nonneg hx0.le hpi4_pos.le)
  have hsin_term : x * (u ^ 2 + 4 * π ^ 2 * u - π ^ 4) * (1 - u / 6 + u ^ 2 / 120) -
      x * (7.43 * (6.16 / 5040) * u) ≤ (x ^ 4 + 4 * π ^ 2 * x ^ 2 - π ^ 4) * sin x := by
    have hcoeff_eq : x ^ 4 + 4 * π ^ 2 * x ^ 2 - π ^ 4 = u ^ 2 + 4 * π ^ 2 * u - π ^ 4 := by
      simp [u]; ring
    rw [hcoeff_eq]
    by_cases hc : 0 ≤ u ^ 2 + 4 * π ^ 2 * u - π ^ 4
    · have hsin7 : x * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040) ≤ sin x := by
        have h := redheffer_taylor7_le_sin hx0.le
        have heq : x * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040) =
            x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 := by simp [u]; ring
        rwa [heq]
      have hc_ub : u ^ 2 + 4 * π ^ 2 * u - π ^ 4 ≤ 7.43 := by nlinarith
      have hu2_ub : u ^ 2 ≤ 6.16 := by nlinarith
      have h1 : (u ^ 2 + 4 * π ^ 2 * u - π ^ 4) * (x * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040)) ≤
          (u ^ 2 + 4 * π ^ 2 * u - π ^ 4) * sin x :=
        mul_le_mul_of_nonneg_left hsin7 hc
      have h2 : (u ^ 2 + 4 * π ^ 2 * u - π ^ 4) * u ^ 2 ≤ 7.43 * 6.16 := by nlinarith
      nlinarith
    · push Not at hc
      have hsin5 : sin x ≤ x * (1 - u / 6 + u ^ 2 / 120) := by
        have h := redheffer_sin_le_taylor5 hx0.le
        have heq : x * (1 - u / 6 + u ^ 2 / 120) = x - x ^ 3 / 6 + x ^ 5 / 120 := by
          simp [u]; ring
        rwa [heq]
      have h1 : (u ^ 2 + 4 * π ^ 2 * u - π ^ 4) * (x * (1 - u / 6 + u ^ 2 / 120)) ≤
          (u ^ 2 + 4 * π ^ 2 * u - π ^ 4) * sin x :=
        mul_le_mul_of_nonpos_left hsin5 hc.le
      have h2 : 0 ≤ x * (7.43 * (6.16 / 5040) * u) := by positivity
      linarith
  have hpoly : 0 < (u ^ 2 + 4 * π ^ 2 * u - π ^ 4) * (1 - u / 6 + u ^ 2 / 120) -
      7.43 * (6.16 / 5040) * u + (π ^ 4 - u ^ 2) * (1 - u / 2 + u ^ 2 / 24 - u ^ 3 / 720) := by
    have hid :
        (u ^ 2 + 4 * π ^ 2 * u - π ^ 4) * (1 - u / 6 + u ^ 2 / 120) - 7.43 * (6.16 / 5040) * u +
          (π ^ 4 - u ^ 2) * (1 - u / 2 + u ^ 2 / 24 - u ^ 3 / 720) =
        u * ((4 * π ^ 2 - π ^ 4 / 3 - 7.43 * (6.16 / 5040)) +
          (π ^ 4 / 30 - 2 * π ^ 2 / 3) * u +
          (1 / 3 + π ^ 2 / 30 - π ^ 4 / 720 - u / 30) * u ^ 2 + u ^ 4 / 720) := by ring
    rw [hid]
    refine mul_pos hu0 ?_
    have hA : 6.61 < 4 * π ^ 2 - π ^ 4 / 3 - 7.43 * (6.16 / 5040) := by linarith
    have hB : -3.38 < π ^ 4 / 30 - 2 * π ^ 2 / 3 := by linarith
    have hC : 0.441 < 1 / 3 + π ^ 2 / 30 - π ^ 4 / 720 - u / 30 := by linarith
    have hquad : 0 < 6.61 - 3.38 * u + 0.441 * u ^ 2 := by
      nlinarith [sq_nonneg (0.66 * u - 2.56)]
    have hu4 : 0 ≤ u ^ 4 / 720 := by positivity
    nlinarith [sq_nonneg u]
  have hmul := mul_pos hx0 hpoly
  linarith

private lemma redheffer_sin_lt_Ioc_half_pi {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ π / 2) :
    (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) < sin x / x := by
  let D : ℝ → ℝ := fun t ↦ Real.log (sin t) - Real.log t -
    Real.log (π ^ 2 - t ^ 2) + Real.log (π ^ 2 + t ^ 2)
  have hD_deriv : ∀ t ∈ Set.Ioo 0 π,
      HasDerivAt D (cos t / sin t - 1 / t + 4 * π ^ 2 * t / (π ^ 4 - t ^ 4)) t := by
    intro t ht
    have hsin : 0 < sin t := sin_pos_of_mem_Ioo ht
    have hsub : 0 < π ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hadd : 0 < π ^ 2 + t ^ 2 := by nlinarith [ht.1, pi_pos]
    have hpi4 : 0 < π ^ 4 - t ^ 4 := by
      have : t ^ 2 < π ^ 2 := by nlinarith [ht.1, ht.2]
      nlinarith [sq_nonneg t, sq_nonneg π]
    have hd1 : HasDerivAt (fun s ↦ Real.log (sin s)) (cos t / sin t) t := by
      have hcomp := (hasDerivAt_log hsin.ne').comp t (hasDerivAt_sin t)
      rwa [show (sin t)⁻¹ * cos t = cos t / sin t by ring] at hcomp
    have hd2 : HasDerivAt Real.log (1 / t) t := by
      simpa [one_div] using hasDerivAt_log ht.1.ne'
    have hd3 : HasDerivAt (fun s ↦ Real.log (π ^ 2 - s ^ 2)) (-2 * t / (π ^ 2 - t ^ 2)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ π ^ 2 - s ^ 2) (-2 * t) t := by
        convert (hasDerivAt_const t (π ^ 2)).sub (hasDerivAt_pow 2 t) using 1
        ring
      have hcomp := (hasDerivAt_log hsub.ne').comp t hp
      rwa [show (π ^ 2 - t ^ 2)⁻¹ * (-2 * t) = -2 * t / (π ^ 2 - t ^ 2) by ring] at hcomp
    have hd4 : HasDerivAt (fun s ↦ Real.log (π ^ 2 + s ^ 2)) (2 * t / (π ^ 2 + t ^ 2)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ π ^ 2 + s ^ 2) (2 * t) t := by
        convert (hasDerivAt_const t (π ^ 2)).add (hasDerivAt_pow 2 t) using 1
        ring
      have hcomp := (hasDerivAt_log hadd.ne').comp t hp
      rwa [show (π ^ 2 + t ^ 2)⁻¹ * (2 * t) = 2 * t / (π ^ 2 + t ^ 2) by ring] at hcomp
    convert ((hd1.sub hd2).sub hd3).add hd4 using 1
    field_simp [ht.1.ne', hsin.ne', hsub.ne', hadd.ne', hpi4.ne']
    ring
  have hD_deriv_pos : ∀ t ∈ Set.Ioo 0 π, t ≤ π / 2 → 0 < deriv D t := by
    intro t ht ht_half
    rw [(hD_deriv t ht).deriv]
    have hsin : 0 < sin t := sin_pos_of_mem_Ioo ht
    have ht2_lt : t ^ 2 < π ^ 2 := by nlinarith [ht.1, ht.2]
    have hpi4 : 0 < π ^ 4 - t ^ 4 := by nlinarith [sq_nonneg t, sq_nonneg π]
    have hnum := redheffer_deriv_num_pos_left ht.1 ht_half
    have hrewrite : cos t / sin t - 1 / t + 4 * π ^ 2 * t / (π ^ 4 - t ^ 4) =
        ((t ^ 4 + 4 * π ^ 2 * t ^ 2 - π ^ 4) * sin t + t * (π ^ 4 - t ^ 4) * cos t) /
          (t * (π ^ 4 - t ^ 4) * sin t) := by
      field_simp [ht.1.ne', hsin.ne', hpi4.ne']
      ring
    rw [hrewrite]
    exact div_pos hnum (mul_pos (mul_pos ht.1 hpi4) hsin)
  have hD_tendsto : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have heq : D =ᶠ[𝓝[>] 0] fun t ↦ Real.log (sin t / t) - Real.log (π ^ 2 - t ^ 2) +
        Real.log (π ^ 2 + t ^ 2) := by
      filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
      have hsin : 0 < sin t := sin_pos_of_mem_Ioo ht
      simp only [D]
      rw [Real.log_div hsin.ne' ht.1.ne']
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    have hlim1 : Tendsto (fun t ↦ Real.log (sin t / t)) (𝓝[>] 0) (𝓝 0) := by
      have hsinc : Tendsto (fun t ↦ sin t / t) (𝓝[>] 0) (𝓝 1) := by
        have hc := (continuous_sinc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rw [sinc_zero] at hc
        refine hc.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact sinc_of_ne_zero (ne_of_gt ht)
      have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hsinc
      simpa only [Function.comp_def, Real.log_one] using hcomp
    have hlim2 : Tendsto (fun t ↦ Real.log (π ^ 2 - t ^ 2)) (𝓝[>] 0) (𝓝 (Real.log (π ^ 2))) := by
      have hne : π ^ 2 - (0 : ℝ) ^ 2 ≠ 0 := by norm_num [pi_ne_zero]
      have h0 : ContinuousAt (fun t : ℝ ↦ Real.log (π ^ 2 - t ^ 2)) (0 : ℝ) := by
        fun_prop (disch := exact hne)
      simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hlim3 : Tendsto (fun t ↦ Real.log (π ^ 2 + t ^ 2)) (𝓝[>] 0) (𝓝 (Real.log (π ^ 2))) := by
      have h0 : ContinuousAt (fun t : ℝ ↦ Real.log (π ^ 2 + t ^ 2)) (0 : ℝ) := by
        fun_prop (disch := positivity)
      simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using (hlim1.sub hlim2).add hlim3
  have hx_lt_pi : x < π := lt_of_le_of_lt hx1 (half_lt_self pi_pos)
  have hD_strictMono : StrictMonoOn D (Set.Ioc 0 (π / 2)) := by
    intro a ha b hb hab
    have hcont : ContinuousOn D (Set.Icc a b) := by
      intro z hz
      have hz_mem : z ∈ Set.Ioo 0 π :=
        ⟨lt_of_lt_of_le ha.1 hz.1, lt_of_le_of_lt (le_trans hz.2 hb.2) (half_lt_self pi_pos)⟩
      exact (hD_deriv z hz_mem).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn D (Set.Icc a b) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont ?_
      intro z hz
      rw [interior_Icc] at hz
      have hz_mem : z ∈ Set.Ioo 0 π :=
        ⟨lt_trans ha.1 hz.1, lt_of_lt_of_le hz.2 (le_trans hb.2 (half_lt_self pi_pos).le)⟩
      exact hD_deriv_pos z hz_mem (le_trans hz.2.le hb.2)
    exact hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hx2_mem : x / 2 ∈ Set.Ioc 0 (π / 2) := ⟨half_pos hx0, le_trans (half_le_self hx0.le) hx1⟩
  have hD_x2_nonneg : 0 ≤ D (x / 2) := by
    refine le_of_tendsto hD_tendsto ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hx0)] with y hy
    exact (hD_strictMono ⟨hy.1, le_trans hy.2.le hx2_mem.2⟩ hx2_mem hy.2).le
  have hD_pos : 0 < D x := lt_of_le_of_lt hD_x2_nonneg
    (hD_strictMono hx2_mem ⟨hx0, hx1⟩ (half_lt_self hx0))
  have hsin : 0 < sin x := sin_pos_of_mem_Ioo ⟨hx0, hx_lt_pi⟩
  have hrat_pos : 0 < (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) :=
    redheffer_rat_pos_of_mem_Ioo pi_pos ⟨hx0, hx_lt_pi⟩
  have hsub : 0 < π ^ 2 - x ^ 2 := by nlinarith [hx0, hx_lt_pi]
  have hadd : 0 < π ^ 2 + x ^ 2 := by nlinarith [hx0, pi_pos]
  have hD_eq : D x = Real.log (sin x / x) - Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) := by
    simp only [D]
    rw [Real.log_div hsin.ne' hx0.ne', Real.log_div hsub.ne' hadd.ne']
    ring
  rw [hD_eq, sub_pos, Real.log_lt_log_iff hrat_pos (div_pos hsin hx0)] at hD_pos
  exact hD_pos

private lemma redheffer_sin_lt_Ici_half_pi {x : ℝ} (hx0 : π / 2 ≤ x) (hx1 : x < π) :
    (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) < sin x / x := by
  have hpi0 : (3.14 : ℝ) < π := pi_gt_d2
  have hpi1 : π < 3.15 := pi_lt_d2
  have hx_pos : 0 < x := lt_of_lt_of_le (half_pos pi_pos) hx0
  have hden : 0 < π ^ 2 + x ^ 2 := by nlinarith
  set t : ℝ := π - x
  have ht0 : 0 < t := sub_pos.mpr hx1
  have ht1 : t ≤ π / 2 := by simp [t]; linarith
  have hxt : x = π - t := by simp [t]
  have hsin_eq : sin x = sin t := by rw [hxt, sin_pi_sub]
  rw [div_lt_div_iff₀ hden hx_pos, hsin_eq]
  have ht_sq : t ^ 2 ≤ 2.481 := by nlinarith
  have hsin_lb : t - t ^ 3 / 6 + t ^ 5 / 128 ≤ sin t := by
    have h7 := redheffer_taylor7_le_sin ht0.le
    have hrem : t ^ 5 / 128 ≤ t ^ 5 / 120 - t ^ 7 / 5040 := by
      have ht5 : 0 ≤ t ^ 5 := by positivity
      have hfac : 1 / 128 ≤ 1 / 120 - t ^ 2 / 5040 := by linarith
      have : t ^ 5 * (1 / 128) ≤ t ^ 5 * (1 / 120 - t ^ 2 / 5040) :=
        mul_le_mul_of_nonneg_left hfac ht5
      linarith
    linarith
  have hpoly_pos : 0 < (t - t ^ 3 / 6 + t ^ 5 / 128) * (π ^ 2 + x ^ 2) - (π ^ 2 - x ^ 2) * x := by
    have hid :
        384 * ((t - t ^ 3 / 6 + t ^ 5 / 128) * (π ^ 2 + x ^ 2) - (π ^ 2 - x ^ 2) * x) =
        t ^ 2 * (64 * (6 * π - 2 * π ^ 2 * t + 2 * π * t ^ 2 - t ^ 3) +
          3 * t ^ 3 * (π ^ 2 + x ^ 2)) := by
      rw [hxt]
      ring
    suffices h384 : 0 < 384 * ((t - t ^ 3 / 6 + t ^ 5 / 128) * (π ^ 2 + x ^ 2) -
        (π ^ 2 - x ^ 2) * x) by linarith
    rw [hid]
    refine mul_pos (sq_pos_of_pos ht0) ?_
    have hpi2_lo : (9.8596 : ℝ) < π ^ 2 := by nlinarith
    have hpi2_hi : π ^ 2 < 9.9225 := by nlinarith
    have hpi3_hi : π ^ 3 < 31.256 := by nlinarith
    have hf_anti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ π / 2 →
        6 * π - 2 * π ^ 2 * b + 2 * π * b ^ 2 - b ^ 3 ≤
          6 * π - 2 * π ^ 2 * a + 2 * π * a ^ 2 - a ^ 3 := by
      intro a b ha hab hb
      have hdiff :
          (6 * π - 2 * π ^ 2 * a + 2 * π * a ^ 2 - a ^ 3) -
            (6 * π - 2 * π ^ 2 * b + 2 * π * b ^ 2 - b ^ 3) =
          (b - a) * (2 * π * (π - (a + b)) + (a ^ 2 + a * b + b ^ 2)) := by ring
      have hab_pi : 0 ≤ π - (a + b) := sub_nonneg.mpr (by linarith)
      have hquad : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hterm : 0 ≤ (b - a) * (2 * π * (π - (a + b)) + (a ^ 2 + a * b + b ^ 2)) :=
        mul_nonneg (sub_nonneg.mpr hab) (add_nonneg (mul_nonneg (by positivity) hab_pi) hquad)
      linarith
    by_cases ht13 : t ≤ 1.3
    · have hf13 : 6 * π - 2 * π ^ 2 * 1.3 + 2 * π * (1.3 : ℝ) ^ 2 - (1.3 : ℝ) ^ 3 ≤
          6 * π - 2 * π ^ 2 * t + 2 * π * t ^ 2 - t ^ 3 :=
        hf_anti t 1.3 ht0.le ht13 (by linarith)
      have hnum13 : 1.45 < 6 * π - 2 * π ^ 2 * 1.3 + 2 * π * (1.3 : ℝ) ^ 2 - (1.3 : ℝ) ^ 3 := by
        linarith
      have hrem3 : 0 ≤ 3 * t ^ 3 * (π ^ 2 + x ^ 2) := by positivity
      linarith
    · push Not at ht13
      have hf_half : 6 * π - 2 * π ^ 2 * (π / 2) + 2 * π * (π / 2) ^ 2 - (π / 2) ^ 3 ≤
          6 * π - 2 * π ^ 2 * t + 2 * π * t ^ 2 - t ^ 3 :=
        hf_anti t (π / 2) ht0.le ht1 le_rfl
      have hhalf_eq : 6 * π - 2 * π ^ 2 * (π / 2) + 2 * π * (π / 2) ^ 2 - (π / 2) ^ 3 =
          6 * π - 5 * π ^ 3 / 8 := by ring
      have hnum_half : -0.70 < 6 * π - 5 * π ^ 3 / 8 := by linarith
      have ht3_lb : (2.197 : ℝ) < t ^ 3 := by nlinarith
      have hsum_lb : (12.32 : ℝ) < π ^ 2 + x ^ 2 := by nlinarith
      have hrem3 : 81.2 < 3 * t ^ 3 * (π ^ 2 + x ^ 2) := by nlinarith
      linarith
  have hmul := mul_le_mul_of_nonneg_right hsin_lb hden.le
  linarith

/-- **Redheffer's inequality on `(0, π)`**: for every `x ∈ (0, π)`,
`(π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) < sin x / x`. -/
theorem redheffer_sin_lt_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) < sin x / x := by
  rcases le_or_gt x (π / 2) with hx_half | hx_half
  · exact redheffer_sin_lt_Ioc_half_pi hx.1 hx_half
  · exact redheffer_sin_lt_Ici_half_pi hx_half.le hx.2

private lemma redheffer_sin_le_of_pos {x : ℝ} (hx : 0 < x) :
    (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) ≤ sin x / x := by
  rcases lt_trichotomy x π with hlt | rfl | hgt
  · exact (redheffer_sin_lt_of_mem_Ioo ⟨hx, hlt⟩).le
  · simp
  · by_cases h2pi : x < 2 * π
    · have ht0 : 0 < x - π := sub_pos.mpr hgt
      have hsin_lb : -(x - π) ≤ sin x := by
        have hsin_t : sin (x - π) ≤ x - π := redheffer_sin_le_of_nonneg ht0.le
        have hper : sin x = -sin (x - π) := by
          conv_lhs => rw [show x = (x - π) + π by ring]
          rw [sin_add_pi]
        linarith
      have hdiv_lb : -(x - π) / x ≤ sin x / x :=
        div_le_div_of_nonneg_right hsin_lb hx.le
      have hden : 0 < π ^ 2 + x ^ 2 := by nlinarith
      have hrat_le : (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) ≤ -(x - π) / x := by
        rw [div_le_div_iff₀ hden hx]
        have hid : -(x - π) * (π ^ 2 + x ^ 2) - (π ^ 2 - x ^ 2) * x =
            π * (x - π) ^ 2 := by ring
        have hpos : 0 ≤ π * (x - π) ^ 2 := by positivity
        linarith
      exact hrat_le.trans hdiv_lb
    · push Not at h2pi
      have hdiv_lb : -1 / x ≤ sin x / x :=
        div_le_div_of_nonneg_right (neg_one_le_sin x) hx.le
      have hden : 0 < π ^ 2 + x ^ 2 := by nlinarith
      have hpi3 : (3 : ℝ) < π := pi_gt_three
      have hrat_le : (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) ≤ -1 / x := by
        rw [div_le_div_iff₀ hden hx]
        have hpoly : 0 ≤ x ^ 3 - x ^ 2 - π ^ 2 * x - π ^ 2 := by
          have hid : x ^ 3 - x ^ 2 - π ^ 2 * x - π ^ 2 =
              x ^ 2 * (x - 1) - π ^ 2 * (x + 1) := by ring
          have h4pi2 : 4 * π ^ 2 ≤ x ^ 2 := by nlinarith
          have h1 : 4 * π ^ 2 * (x - 1) ≤ x ^ 2 * (x - 1) :=
            mul_le_mul_of_nonneg_right h4pi2 (by linarith)
          have h2 : π ^ 2 * (x + 1) ≤ 4 * π ^ 2 * (x - 1) := by nlinarith [sq_nonneg π]
          linarith
        linarith
      exact hrat_le.trans hdiv_lb

/-- **Global Redheffer inequality**: for every nonzero real `x`,
`(π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) ≤ sin x / x`. -/
theorem redheffer_sin_le {x : ℝ} (hx : x ≠ 0) :
    (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) ≤ sin x / x := by
  rcases hx.lt_or_gt with hneg | hpos
  · have h := redheffer_sin_le_of_pos (neg_pos.mpr hneg)
    have hrat : (π ^ 2 - (-x) ^ 2) / (π ^ 2 + (-x) ^ 2) = (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) := by
      ring
    have hsin : sin (-x) / (-x) = sin x / x := by
      rw [sin_neg, neg_div_neg_eq]
    rwa [hrat, hsin] at h
  · exact redheffer_sin_le_of_pos hpos

/-- **Global Redheffer inequality in `Real.sinc` form**: for every real `x`,
`(π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) ≤ sinc x`. -/
theorem redheffer_sinc_le (x : ℝ) :
    (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) ≤ sinc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact le_of_eq (by
      rw [zero_pow (Nat.succ_ne_zero 1), sub_zero, add_zero,
        div_self (sq_pos_of_pos pi_pos).ne', sinc_zero])
  · rw [sinc_of_ne_zero hx]
    exact redheffer_sin_le hx

/-- **Redheffer's half-angle cosine inequality**: for every `x ∈ (0, π)`,
`(π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) < cos (x / 2)`. -/
theorem redheffer_cos_half_lt {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) < cos (x / 2) := by
  have hx2_pos : 0 < x / 2 := half_pos hx.1
  have hx2_lt : x / 2 < π / 2 := div_lt_div_of_pos_right hx.2 two_pos
  have hx2_mem : x / 2 ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    ⟨lt_trans (neg_lt_zero.mpr (half_pos pi_pos)) hx2_pos, hx2_lt⟩
  have hcos : 0 < cos (x / 2) := cos_pos_of_mem_Ioo hx2_mem
  have hsin_lt : sin (x / 2) < x / 2 := sin_lt hx2_pos
  have hdup : sin x / x = (sin (x / 2) / (x / 2)) * cos (x / 2) := by
    have h2 : sin x = 2 * sin (x / 2) * cos (x / 2) := by
      simpa [two_mul] using sin_two_mul (x / 2)
    rw [h2]
    field_simp [hx.1.ne']
  have hsinc_lt : sin (x / 2) / (x / 2) < 1 := (div_lt_one hx2_pos).mpr hsin_lt
  have hlt : sin x / x < cos (x / 2) := by
    rw [hdup]
    nlinarith
  exact (redheffer_sin_lt_of_mem_Ioo hx).trans hlt

/-! ### Sharp upper power bound and Zhu–Sun exponent characterization -/

private lemma zhu_sun_deriv_num_pos_left {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ π / 2) :
    0 < (3 * (π ^ 4 - x ^ 4) - π ^ 4 * x ^ 2) * sin x - 3 * x * (π ^ 4 - x ^ 4) * cos x := by
  have hpi0 : (3.14 : ℝ) < π := pi_gt_d2
  have hpi1 : π < 3.15 := pi_lt_d2
  have hpi2_lo : (9.8596 : ℝ) < π ^ 2 := by nlinarith
  have hpi2_hi : π ^ 2 < 9.9225 := by nlinarith
  have hpi4_lo : (97.2117 : ℝ) < π ^ 4 := by nlinarith
  have hpi4_hi : π ^ 4 < 98.4561 := by nlinarith
  set u : ℝ := x ^ 2
  have hu0 : 0 < u := sq_pos_of_pos hx0
  have hu_hi : u ≤ (π / 2) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos hx0, abs_of_pos (half_pos pi_pos)]; exact hx1)
  have hu_num : u < 2.481 := by linarith
  have hcoeff1 : 0 ≤ 3 * (π ^ 4 - x ^ 4) - π ^ 4 * x ^ 2 := by
    have : x ^ 4 = u ^ 2 := by simp [u]; ring
    nlinarith [sq_nonneg u]
  have hcoeff2 : 0 ≤ 3 * x * (π ^ 4 - x ^ 4) := by
    have : x ^ 4 = u ^ 2 := by simp [u]; ring
    have hpi4 : 0 < π ^ 4 - u ^ 2 := by nlinarith
    exact mul_nonneg (by positivity) (by linarith)
  have hsin7 : x * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040) ≤ sin x := by
    have h := redheffer_taylor7_le_sin hx0.le
    have heq : x * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040) =
        x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 := by simp [u]; ring
    rwa [heq]
  have hcos4 : cos x ≤ 1 - u / 2 + u ^ 2 / 24 := by
    have h := redheffer_cos_le_taylor4 hx0.le
    have heq : 1 - u / 2 + u ^ 2 / 24 = 1 - x ^ 2 / 2 + x ^ 4 / 24 := by simp [u]; ring
    rwa [heq]
  have h1 := mul_le_mul_of_nonneg_left hsin7 hcoeff1
  have h2 := mul_le_mul_of_nonneg_left hcos4 hcoeff2
  have hpoly : 0 < (3 * (π ^ 4 - u ^ 2) - π ^ 4 * u) * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040) -
      3 * (π ^ 4 - u ^ 2) * (1 - u / 2 + u ^ 2 / 24) := by
    have hid :
        (3 * (π ^ 4 - u ^ 2) - π ^ 4 * u) * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040) -
          3 * (π ^ 4 - u ^ 2) * (1 - u / 2 + u ^ 2 / 24) =
        u ^ 2 * ((π ^ 4 / 15 - (1 + π ^ 4 / 112) * u) +
          (1 / 10 + π ^ 4 / 5040) * u ^ 2 + 3 * u ^ 3 / 5040) := by ring
    rw [hid]
    refine mul_pos (sq_pos_of_pos hu0) ?_
    have hprod_ub : (1 + π ^ 4 / 112) * u ≤ 1.88 * 2.481 := by nlinarith
    have hlin : 0 < π ^ 4 / 15 - (1 + π ^ 4 / 112) * u := by linarith
    have htail : 0 ≤ (1 / 10 + π ^ 4 / 5040) * u ^ 2 + 3 * u ^ 3 / 5040 := by positivity
    linarith
  have hmul := mul_pos hx0 hpoly
  have heq_x4 : x ^ 4 = u ^ 2 := by simp [u]; ring
  have heq_x2 : x ^ 2 = u := rfl
  rw [heq_x4, heq_x2] at h1
  rw [heq_x4] at h2
  linarith

private lemma zhu_sun_right_poly_id (p s : ℝ) :
    (3 * (p ^ 4 - (p - s) ^ 4) - p ^ 4 * (p - s) ^ 2) * (s - s ^ 3 / 6 + s ^ 5 / 120) -
      (77 / 5) * s +
    3 * (p - s) * (p ^ 4 - (p - s) ^ 4) * (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720) =
    s * ((12 * p ^ 4 - p ^ 6 - 77 / 5) +
      (2 * p ^ 5 - 18 * p ^ 3) * s +
      (-7 * p ^ 4 + 12 * p ^ 2 + p ^ 6 / 6) * s ^ 2 +
      (13 * p ^ 3 - 3 * p - p ^ 5 / 3) * s ^ 3 +
      (p ^ 4 / 2 + p ^ 4 / 6 - 12 * p ^ 2 - p ^ 6 / 120) * s ^ 4 +
      (11 * p / 2 - 23 * p ^ 3 / 20 + p ^ 5 / 60) * s ^ 5 +
      (11 * p ^ 2 / 10 - p ^ 4 / 40 - 1) * s ^ 6 +
      (p ^ 3 / 24 - 21 * p / 40) * s ^ 7 +
      (1 / 10 - p ^ 2 / 24) * s ^ 8 +
      (p / 48) * s ^ 9 - s ^ 10 / 240) := by
  ring

private lemma zhu_sun_right_lower_poly_pos {s : ℝ} (hs0 : 0 < s) (hs_hi : s < 1.571) :
    0 < 191.96 + 53.82 * s - 403.25 * s ^ 2 + 291.61 * s ^ 3 - 61.52 * s ^ 4 -
      13.28 * s ^ 5 + 7.42 * s ^ 6 - 0.358 * s ^ 7 - 0.312 * s ^ 8 - s ^ 10 / 240 := by
  let Q : ℝ := 120 + 111 * s - 186 * s ^ 2 + (674 / 10) * s ^ 3 + (38 / 10) * s ^ 4 -
    6 * s ^ 5 + (86 / 100) * s ^ 6 + (32 / 100) * s ^ 7 + (65 / 10000) * s ^ 8 + s ^ 9 / 240
  have hs2 : s ^ 2 ≤ 1.571 ^ 2 := pow_le_pow_left₀ hs0.le hs_hi.le 2
  have hs3 : s ^ 3 ≤ 1.571 ^ 3 := pow_le_pow_left₀ hs0.le hs_hi.le 3
  have hs4 : s ^ 4 ≤ 1.571 ^ 4 := pow_le_pow_left₀ hs0.le hs_hi.le 4
  have hs5 : s ^ 5 ≤ 1.571 ^ 5 := pow_le_pow_left₀ hs0.le hs_hi.le 5
  have hs7 : s ^ 7 ≤ 1.571 ^ 7 := pow_le_pow_left₀ hs0.le hs_hi.le 7
  have hs8 : s ^ 8 ≤ 1.571 ^ 8 := pow_le_pow_left₀ hs0.le hs_hi.le 8
  have hs9 : s ^ 9 ≤ 1.571 ^ 9 := pow_le_pow_left₀ hs0.le hs_hi.le 9
  norm_num at hs2 hs3 hs4 hs5 hs7 hs8 hs9
  have hQ_pos : 0 < Q := by
    have hs5_4 : s ^ 5 ≤ 1.571 * s ^ 4 := by
      calc s ^ 5 = s * s ^ 4 := by ring
        _ ≤ 1.571 * s ^ 4 := mul_le_mul_of_nonneg_right hs_hi.le (by positivity)
    have hs4_3 : s ^ 4 ≤ 1.571 * s ^ 3 := by
      calc s ^ 4 = s * s ^ 3 := by ring
        _ ≤ 1.571 * s ^ 3 := mul_le_mul_of_nonneg_right hs_hi.le (by positivity)
    have hsos : 0 ≤ 58 * s * (s - 1.6) ^ 2 := by positivity
    have hhi : 0 ≤ (86 / 100) * s ^ 6 + (32 / 100) * s ^ 7 +
        (65 / 10000) * s ^ 8 + s ^ 9 / 240 := by positivity
    have hid : 120 + 111 * s - 186 * s ^ 2 + 58 * s ^ 3 =
        58 * s * (s - 1.6) ^ 2 + (120 - 0.4 * s ^ 2 - 37.48 * s) := by ring
    have hcub : 0 < 120 + 111 * s - 186 * s ^ 2 + 58 * s ^ 3 := by
      linarith only [hs_hi, hs2, hsos, hid]
    have hs3_nn : 0 ≤ s ^ 3 := by positivity
    dsimp [Q]
    linarith only [hs5_4, hs4_3, hhi, hcub, hs3_nn]
  have hrem_pos : 0 < 86 / 25 + 3447 * s ^ 6 / 50000 -
      (561 * s / 1000 + 22 * s ^ 2 / 500 + 1377 * s ^ 3 / 5000 + 449 * s ^ 4 / 5000 +
        27 * s ^ 5 / 500 + 9 * s ^ 7 / 12500 + 4423 * s ^ 8 / 2000000 + 11 * s ^ 9 / 240000) := by
    have hs6_nn : 0 ≤ s ^ 6 := by positivity
    linarith only [hs_hi, hs2, hs3, hs4, hs5, hs7, hs8, hs9, hs6_nn]
  have hfac :
      191.96 + 53.82 * s - 403.25 * s ^ 2 + 291.61 * s ^ 3 - 61.52 * s ^ 4 -
        13.28 * s ^ 5 + 7.42 * s ^ 6 - 0.358 * s ^ 7 - 0.312 * s ^ 8 - s ^ 10 / 240 =
      (1.571 - s) * Q +
        (86 / 25 + 3447 * s ^ 6 / 50000 -
          (561 * s / 1000 + 22 * s ^ 2 / 500 + 1377 * s ^ 3 / 5000 + 449 * s ^ 4 / 5000 +
            27 * s ^ 5 / 500 + 9 * s ^ 7 / 12500 + 4423 * s ^ 8 / 2000000 +
            11 * s ^ 9 / 240000)) := by
    dsimp [Q]
    ring
  rw [hfac]
  exact add_pos (mul_pos (sub_pos.mpr hs_hi) hQ_pos) hrem_pos

private lemma zhu_sun_deriv_num_pos_right {x : ℝ} (hx0 : π / 2 ≤ x) (hx1 : x < π) :
    0 < (3 * (π ^ 4 - x ^ 4) - π ^ 4 * x ^ 2) * sin x - 3 * x * (π ^ 4 - x ^ 4) * cos x := by
  have hpi0 : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi1 : π < 3.1416 := pi_lt_d4
  have hpi2_lo : (9.869 : ℝ) < π ^ 2 :=
    (by norm_num : (9.869 : ℝ) < 3.1415 ^ 2).trans
      (pow_lt_pow_left₀ hpi0 (by norm_num) (by decide))
  have hpi2_hi : π ^ 2 < 9.8697 :=
    (pow_lt_pow_left₀ hpi1 pi_pos.le (by decide)).trans (by norm_num)
  have hpi3_lo : (31.0035 : ℝ) < π ^ 3 :=
    (by norm_num : (31.0035 : ℝ) < 3.1415 ^ 3).trans
      (pow_lt_pow_left₀ hpi0 (by norm_num) (by decide))
  have hpi3_hi : π ^ 3 < 31.0066 :=
    (pow_lt_pow_left₀ hpi1 pi_pos.le (by decide)).trans (by norm_num)
  have hpi4_lo : (97.397 : ℝ) < π ^ 4 :=
    (by norm_num : (97.397 : ℝ) < 3.1415 ^ 4).trans
      (pow_lt_pow_left₀ hpi0 (by norm_num) (by decide))
  have hpi4_hi : π ^ 4 < 97.4103 :=
    (pow_lt_pow_left₀ hpi1 pi_pos.le (by decide)).trans (by norm_num)
  have hpi5_lo : (305.974 : ℝ) < π ^ 5 :=
    (by norm_num : (305.974 : ℝ) < 3.1415 ^ 5).trans
      (pow_lt_pow_left₀ hpi0 (by norm_num) (by decide))
  have hpi5_hi : π ^ 5 < 306.024 :=
    (pow_lt_pow_left₀ hpi1 pi_pos.le (by decide)).trans (by norm_num)
  have hpi6_lo : (961.219 : ℝ) < π ^ 6 :=
    (by norm_num : (961.219 : ℝ) < 3.1415 ^ 6).trans
      (pow_lt_pow_left₀ hpi0 (by norm_num) (by decide))
  have hpi6_hi : π ^ 6 < 961.404 :=
    (pow_lt_pow_left₀ hpi1 pi_pos.le (by decide)).trans (by norm_num)
  have hc0 : 191.96 < 12 * π ^ 4 - π ^ 6 - 77 / 5 := by linarith only [hpi4_lo, hpi6_hi]
  have hc1 : 53.82 < 2 * π ^ 5 - 18 * π ^ 3 := by linarith only [hpi5_lo, hpi3_hi]
  have hc2 : -403.25 < -7 * π ^ 4 + 12 * π ^ 2 + π ^ 6 / 6 := by
    linarith only [hpi4_hi, hpi2_lo, hpi6_lo]
  have hc3 : 291.61 < 13 * π ^ 3 - 3 * π - π ^ 5 / 3 := by linarith only [hpi3_lo, hpi1, hpi5_hi]
  have hc4 : -61.52 < π ^ 4 / 2 + π ^ 4 / 6 - 12 * π ^ 2 - π ^ 6 / 120 := by
    linarith only [hpi4_lo, hpi2_hi, hpi6_hi]
  have hc5 : -13.28 < 11 * π / 2 - 23 * π ^ 3 / 20 + π ^ 5 / 60 := by
    linarith only [hpi0, hpi3_hi, hpi5_lo]
  have hc6 : 7.42 < 11 * π ^ 2 / 10 - π ^ 4 / 40 - 1 := by linarith only [hpi2_lo, hpi4_hi]
  have hc7 : -0.358 < π ^ 3 / 24 - 21 * π / 40 := by linarith only [hpi3_lo, hpi1]
  have hc8 : -0.312 < 1 / 10 - π ^ 2 / 24 := by linarith only [hpi2_hi]
  clear hpi0 hpi1 hpi2_lo hpi2_hi hpi3_lo hpi3_hi hpi4_lo hpi4_hi hpi5_lo hpi5_hi hpi6_lo hpi6_hi
  set s : ℝ := π - x
  have hs0 : 0 < s := sub_pos.mpr hx1
  have hs1 : s ≤ π / 2 := by simp [s]; linarith
  have hs_hi : s < 1.571 := by
    have : π < 3.1416 := pi_lt_d4
    linarith
  have hxs : x = π - s := by simp [s]
  have hsin_eq : sin x = sin s := by rw [hxs, sin_pi_sub]
  have hcos_eq : cos x = -cos s := by rw [hxs, cos_pi_sub]
  rw [hsin_eq, hcos_eq]
  have hA_ub0 : 3 * (π ^ 4 - (π - s) ^ 4) - π ^ 4 * (π - s) ^ 2 ≤ 300 := by
    have hpi_lt : π < 3.15 := pi_lt_d2
    have hpi4 : π ^ 4 < 100 :=
      (pow_lt_pow_left₀ hpi_lt pi_pos.le (by decide)).trans (by norm_num)
    have h1 : 0 ≤ (π - s) ^ 4 := by positivity
    have h2 : 0 ≤ π ^ 4 * (π - s) ^ 2 := by positivity
    linarith only [hpi4, h1, h2]
  have hB_pos0 : 0 < 3 * (π - s) * (π ^ 4 - (π - s) ^ 4) := by
    have hx_pos : 0 < π - s := by linarith
    have hx_lt : π - s < π := by linarith
    have hpi4 : 0 < π ^ 4 - (π - s) ^ 4 :=
      sub_pos.mpr (pow_lt_pow_left₀ hx_lt hx_pos.le (by decide))
    exact mul_pos (mul_pos (by norm_num) hx_pos) hpi4
  generalize hA_def : 3 * (π ^ 4 - (π - s) ^ 4) - π ^ 4 * (π - s) ^ 2 = A at hA_ub0 ⊢
  generalize hB_def : 3 * (π - s) * (π ^ 4 - (π - s) ^ 4) = B at hB_pos0 ⊢
  have hcos_lb : 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 ≤ cos s :=
    redheffer_taylor6_le_cos hs0.le
  have hB_term : B * (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720) ≤ B * cos s :=
    mul_le_mul_of_nonneg_left hcos_lb hB_pos0.le
  have hA_term : A * (s - s ^ 3 / 6 + s ^ 5 / 120) - (77 / 5) * s ≤ A * sin s := by
    by_cases hA : 0 ≤ A
    · have hsin3 : s - s ^ 3 / 6 ≤ sin s := redheffer_sub_cube_div_six_le_sin hs0.le
      have hs4_ub : s ^ 4 ≤ 6.16 :=
        (pow_le_pow_left₀ hs0.le hs_hi.le 4).trans (by norm_num)
      have h1 : A * (s - s ^ 3 / 6) ≤ A * sin s := mul_le_mul_of_nonneg_left hsin3 hA
      have h2 : A * s ^ 5 / 120 ≤ (77 / 5) * s := by
        have hAs4 : A * s ^ 4 ≤ 300 * 6.16 :=
          mul_le_mul hA_ub0 hs4_ub (by positivity) (by norm_num)
        have hmul : s * (A * s ^ 4) ≤ s * (300 * 6.16) :=
          mul_le_mul_of_nonneg_left hAs4 hs0.le
        calc A * s ^ 5 / 120 = (s * (A * s ^ 4)) / 120 := by ring
          _ ≤ (s * (300 * 6.16)) / 120 := div_le_div_of_nonneg_right hmul (by norm_num)
          _ = (77 / 5) * s := by ring
      calc A * (s - s ^ 3 / 6 + s ^ 5 / 120) - (77 / 5) * s
          = A * (s - s ^ 3 / 6) + (A * s ^ 5 / 120 - (77 / 5) * s) := by ring
        _ ≤ A * sin s + 0 := add_le_add h1 (sub_nonpos.mpr h2)
        _ = A * sin s := add_zero _
    · push Not at hA
      have hsin5 : sin s ≤ s - s ^ 3 / 6 + s ^ 5 / 120 := redheffer_sin_le_taylor5 hs0.le
      have h1 : A * (s - s ^ 3 / 6 + s ^ 5 / 120) ≤ A * sin s :=
        mul_le_mul_of_nonpos_left hsin5 hA.le
      have h2 : 0 ≤ (77 / 5) * s := by positivity
      calc A * (s - s ^ 3 / 6 + s ^ 5 / 120) - (77 / 5) * s
          ≤ A * sin s - 0 := sub_le_sub h1 h2
        _ = A * sin s := sub_zero _
  have hQ_pos : 0 < A * (s - s ^ 3 / 6 + s ^ 5 / 120) - (77 / 5) * s +
      B * (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720) := by
    rw [← hA_def, ← hB_def, zhu_sun_right_poly_id π s]
    refine mul_pos hs0 ?_
    have hc9 : 0 ≤ (π / 48) * s ^ 9 := by positivity
    have hdom :
        191.96 + 53.82 * s - 403.25 * s ^ 2 + 291.61 * s ^ 3 - 61.52 * s ^ 4 - 13.28 * s ^ 5 +
          7.42 * s ^ 6 - 0.358 * s ^ 7 - 0.312 * s ^ 8 - s ^ 10 / 240 ≤
        (12 * π ^ 4 - π ^ 6 - 77 / 5) +
          (2 * π ^ 5 - 18 * π ^ 3) * s +
          (-7 * π ^ 4 + 12 * π ^ 2 + π ^ 6 / 6) * s ^ 2 +
          (13 * π ^ 3 - 3 * π - π ^ 5 / 3) * s ^ 3 +
          (π ^ 4 / 2 + π ^ 4 / 6 - 12 * π ^ 2 - π ^ 6 / 120) * s ^ 4 +
          (11 * π / 2 - 23 * π ^ 3 / 20 + π ^ 5 / 60) * s ^ 5 +
          (11 * π ^ 2 / 10 - π ^ 4 / 40 - 1) * s ^ 6 +
          (π ^ 3 / 24 - 21 * π / 40) * s ^ 7 +
          (1 / 10 - π ^ 2 / 24) * s ^ 8 +
          (π / 48) * s ^ 9 - s ^ 10 / 240 := by
      have h1 : 53.82 * s ≤ (2 * π ^ 5 - 18 * π ^ 3) * s :=
        mul_le_mul_of_nonneg_right hc1.le hs0.le
      have h2 : -403.25 * s ^ 2 ≤ (-7 * π ^ 4 + 12 * π ^ 2 + π ^ 6 / 6) * s ^ 2 :=
        mul_le_mul_of_nonneg_right hc2.le (by positivity)
      have h3 : 291.61 * s ^ 3 ≤ (13 * π ^ 3 - 3 * π - π ^ 5 / 3) * s ^ 3 :=
        mul_le_mul_of_nonneg_right hc3.le (by positivity)
      have h4 : -61.52 * s ^ 4 ≤
          (π ^ 4 / 2 + π ^ 4 / 6 - 12 * π ^ 2 - π ^ 6 / 120) * s ^ 4 :=
        mul_le_mul_of_nonneg_right hc4.le (by positivity)
      have h5 : -13.28 * s ^ 5 ≤ (11 * π / 2 - 23 * π ^ 3 / 20 + π ^ 5 / 60) * s ^ 5 :=
        mul_le_mul_of_nonneg_right hc5.le (by positivity)
      have h6 : 7.42 * s ^ 6 ≤ (11 * π ^ 2 / 10 - π ^ 4 / 40 - 1) * s ^ 6 :=
        mul_le_mul_of_nonneg_right hc6.le (by positivity)
      have h7 : -0.358 * s ^ 7 ≤ (π ^ 3 / 24 - 21 * π / 40) * s ^ 7 :=
        mul_le_mul_of_nonneg_right hc7.le (by positivity)
      have h8 : -0.312 * s ^ 8 ≤ (1 / 10 - π ^ 2 / 24) * s ^ 8 :=
        mul_le_mul_of_nonneg_right hc8.le (by positivity)
      linarith only [hc0, hc9, h1, h2, h3, h4, h5, h6, h7, h8]
    exact lt_of_lt_of_le (zhu_sun_right_lower_poly_pos hs0 hs_hi) hdom
  have heq_goal :
      (3 * (π ^ 4 - x ^ 4) - π ^ 4 * x ^ 2) * sin s - 3 * x * (π ^ 4 - x ^ 4) * (-cos s) =
      A * sin s + B * cos s := by
    rw [← hA_def, ← hB_def, hxs]
    ring
  rw [heq_goal]
  linarith only [hQ_pos, hA_term, hB_term]

/-- **Sharp upper power bound for Redheffer's quotient on `(0, π)`**: for every `x ∈ (0, π)`,
`sin x / x < ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) ^ (π ^ 2 / 12)`. -/
theorem sin_div_lt_redheffer_rpow_pi_sq_div_twelve {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    sin x / x < ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) ^ (π ^ 2 / 12) := by
  let D : ℝ → ℝ := fun t ↦ (π ^ 2 / 12) * (Real.log (π ^ 2 - t ^ 2) - Real.log (π ^ 2 + t ^ 2)) -
    (Real.log (sin t) - Real.log t)
  have hD_deriv : ∀ t ∈ Set.Ioo 0 π,
      HasDerivAt D (1 / t - cos t / sin t - π ^ 4 * t / (3 * (π ^ 4 - t ^ 4))) t := by
    intro t ht
    have hsin : 0 < sin t := sin_pos_of_mem_Ioo ht
    have hsub : 0 < π ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hadd : 0 < π ^ 2 + t ^ 2 := by nlinarith [ht.1, pi_pos]
    have hpi4 : 0 < π ^ 4 - t ^ 4 := by
      have : t ^ 2 < π ^ 2 := by nlinarith [ht.1, ht.2]
      nlinarith [sq_nonneg t, sq_nonneg π]
    have hd1 : HasDerivAt (fun s ↦ Real.log (sin s)) (cos t / sin t) t := by
      have hcomp := (hasDerivAt_log hsin.ne').comp t (hasDerivAt_sin t)
      rwa [show (sin t)⁻¹ * cos t = cos t / sin t by ring] at hcomp
    have hd2 : HasDerivAt Real.log (1 / t) t := by
      simpa [one_div] using hasDerivAt_log ht.1.ne'
    have hd3 : HasDerivAt (fun s ↦ Real.log (π ^ 2 - s ^ 2)) (-2 * t / (π ^ 2 - t ^ 2)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ π ^ 2 - s ^ 2) (-2 * t) t := by
        convert (hasDerivAt_const t (π ^ 2)).sub (hasDerivAt_pow 2 t) using 1
        ring
      have hcomp := (hasDerivAt_log hsub.ne').comp t hp
      rwa [show (π ^ 2 - t ^ 2)⁻¹ * (-2 * t) = -2 * t / (π ^ 2 - t ^ 2) by ring] at hcomp
    have hd4 : HasDerivAt (fun s ↦ Real.log (π ^ 2 + s ^ 2)) (2 * t / (π ^ 2 + t ^ 2)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ π ^ 2 + s ^ 2) (2 * t) t := by
        convert (hasDerivAt_const t (π ^ 2)).add (hasDerivAt_pow 2 t) using 1
        ring
      have hcomp := (hasDerivAt_log hadd.ne').comp t hp
      rwa [show (π ^ 2 + t ^ 2)⁻¹ * (2 * t) = 2 * t / (π ^ 2 + t ^ 2) by ring] at hcomp
    convert ((hd3.sub hd4).const_mul (π ^ 2 / 12)).sub (hd1.sub hd2) using 1
    field_simp [ht.1.ne', hsin.ne', hsub.ne', hadd.ne', hpi4.ne']
    ring
  have hD_deriv_pos : ∀ t ∈ Set.Ioo 0 π, 0 < deriv D t := by
    intro t ht
    rw [(hD_deriv t ht).deriv]
    have hsin : 0 < sin t := sin_pos_of_mem_Ioo ht
    have ht2_lt : t ^ 2 < π ^ 2 := by nlinarith [ht.1, ht.2]
    have hpi4 : 0 < π ^ 4 - t ^ 4 := by nlinarith [sq_nonneg t, sq_nonneg π]
    have hnum : 0 < (3 * (π ^ 4 - t ^ 4) - π ^ 4 * t ^ 2) * sin t -
        3 * t * (π ^ 4 - t ^ 4) * cos t := by
      rcases le_or_gt t (π / 2) with hle | hgt
      · exact zhu_sun_deriv_num_pos_left ht.1 hle
      · exact zhu_sun_deriv_num_pos_right hgt.le ht.2
    have hrewrite : 1 / t - cos t / sin t - π ^ 4 * t / (3 * (π ^ 4 - t ^ 4)) =
        ((3 * (π ^ 4 - t ^ 4) - π ^ 4 * t ^ 2) * sin t - 3 * t * (π ^ 4 - t ^ 4) * cos t) /
          (3 * t * (π ^ 4 - t ^ 4) * sin t) := by
      field_simp [ht.1.ne', hsin.ne', hpi4.ne']
      ring
    rw [hrewrite]
    exact div_pos hnum (mul_pos (mul_pos (mul_pos (by norm_num) ht.1) hpi4) hsin)
  have hD_tendsto : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have heq : D =ᶠ[𝓝[>] 0] fun t ↦
        (π ^ 2 / 12) * (Real.log (π ^ 2 - t ^ 2) - Real.log (π ^ 2 + t ^ 2)) -
          Real.log (sin t / t) := by
      filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
      have hsin : 0 < sin t := sin_pos_of_mem_Ioo ht
      simp only [D]
      rw [Real.log_div hsin.ne' ht.1.ne']
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    have hlim1 : Tendsto (fun t ↦ Real.log (sin t / t)) (𝓝[>] 0) (𝓝 0) := by
      have hsinc : Tendsto (fun t ↦ sin t / t) (𝓝[>] 0) (𝓝 1) := by
        have hc := (continuous_sinc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rw [sinc_zero] at hc
        refine hc.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact sinc_of_ne_zero (ne_of_gt ht)
      have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hsinc
      simpa only [Function.comp_def, Real.log_one] using hcomp
    have hlim2 : Tendsto (fun t ↦ Real.log (π ^ 2 - t ^ 2)) (𝓝[>] 0) (𝓝 (Real.log (π ^ 2))) := by
      have hne : π ^ 2 - (0 : ℝ) ^ 2 ≠ 0 := by norm_num [pi_ne_zero]
      have h0 : ContinuousAt (fun t : ℝ ↦ Real.log (π ^ 2 - t ^ 2)) (0 : ℝ) := by
        fun_prop (disch := exact hne)
      simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hlim3 : Tendsto (fun t ↦ Real.log (π ^ 2 + t ^ 2)) (𝓝[>] 0) (𝓝 (Real.log (π ^ 2))) := by
      have h0 : ContinuousAt (fun t : ℝ ↦ Real.log (π ^ 2 + t ^ 2)) (0 : ℝ) := by
        fun_prop (disch := positivity)
      simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using ((hlim2.sub hlim3).const_mul (π ^ 2 / 12)).sub hlim1
  have hD_strictMono : StrictMonoOn D (Set.Ioo 0 π) := by
    intro a ha b hb hab
    have hcont : ContinuousOn D (Set.Icc a b) := by
      intro z hz
      have hz_mem : z ∈ Set.Ioo 0 π := ⟨lt_of_lt_of_le ha.1 hz.1, lt_of_le_of_lt hz.2 hb.2⟩
      exact (hD_deriv z hz_mem).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn D (Set.Icc a b) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont ?_
      intro z hz
      rw [interior_Icc] at hz
      exact hD_deriv_pos z ⟨lt_trans ha.1 hz.1, lt_trans hz.2 hb.2⟩
    exact hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hx2_mem : x / 2 ∈ Set.Ioo 0 π := ⟨half_pos hx.1, lt_trans (half_lt_self hx.1) hx.2⟩
  have hD_x2_nonneg : 0 ≤ D (x / 2) := by
    refine le_of_tendsto hD_tendsto ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hx.1)] with y hy
    exact (hD_strictMono ⟨hy.1, lt_trans hy.2 hx2_mem.2⟩ hx2_mem hy.2).le
  have hD_pos : 0 < D x := lt_of_le_of_lt hD_x2_nonneg
    (hD_strictMono hx2_mem hx (half_lt_self hx.1))
  have hsin : 0 < sin x := sin_pos_of_mem_Ioo hx
  have hrat_pos : 0 < (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) :=
    redheffer_rat_pos_of_mem_Ioo pi_pos hx
  have hsub : 0 < π ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hadd : 0 < π ^ 2 + x ^ 2 := by nlinarith [hx.1, pi_pos]
  have hD_eq : D x = Real.log (((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) ^ (π ^ 2 / 12)) -
      Real.log (sin x / x) := by
    simp only [D]
    rw [Real.log_rpow hrat_pos, Real.log_div hsub.ne' hadd.ne', Real.log_div hsin.ne' hx.1.ne']
  rw [hD_eq, sub_pos, Real.log_lt_log_iff (div_pos hsin hx.1)
    (rpow_pos_of_pos hrat_pos _)] at hD_pos
  exact hD_pos

private lemma tendsto_log_sin_div_div_log_redheffer_nhdsGT_zero :
    Tendsto (fun x ↦ Real.log (sin x / x) / Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)))
      (𝓝[>] 0) (𝓝 (π ^ 2 / 12)) := by
  have hev : ∀ᶠ x in 𝓝[>] 0,
      (1 / 6 - x ^ 2 / 120) / (2 / (π ^ 2 - x ^ 2)) ≤
        Real.log (sin x / x) / Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) ∧
      Real.log (sin x / x) / Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) ≤
        (1 / (6 * (1 - x ^ 2 / 6))) / (2 / (π ^ 2 + x ^ 2)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hx_pi : x ∈ Set.Ioo 0 π := ⟨hx.1, by linarith [hx.2, pi_gt_three]⟩
    have hrat_pos : 0 < (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) :=
      redheffer_rat_pos_of_mem_Ioo pi_pos hx_pi
    have hrat_lt : (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) < 1 :=
      redheffer_rat_lt_one pi_pos hx.1.ne'
    have hlog_rat_neg : Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) < 0 :=
      Real.log_neg hrat_pos hrat_lt
    have hsub : 0 < π ^ 2 - x ^ 2 := by nlinarith [hx_pi.1, hx_pi.2]
    have hadd : 0 < π ^ 2 + x ^ 2 := by nlinarith [hx.1, pi_pos]
    have hlog_rat_ub : Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) ≤
        -2 * x ^ 2 / (π ^ 2 + x ^ 2) := by
      have h := Real.log_le_sub_one_of_pos hrat_pos
      have heq : (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) - 1 = -2 * x ^ 2 / (π ^ 2 + x ^ 2) := by
        field_simp [hadd.ne']
        ring
      rwa [heq] at h
    have hlog_rat_lb : -2 * x ^ 2 / (π ^ 2 - x ^ 2) ≤
        Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) := by
      have h := Real.one_sub_inv_le_log_of_pos hrat_pos
      have heq : 1 - ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2))⁻¹ = -2 * x ^ 2 / (π ^ 2 - x ^ 2) := by
        field_simp [hsub.ne', hadd.ne']
        ring
      rwa [heq] at h
    have hsinc_pos : 0 < sin x / x := div_pos (sin_pos_of_mem_Ioo hx_pi) hx.1
    have hsinc_ub : sin x / x ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 := by
      rw [div_le_iff₀ hx.1]
      have h := redheffer_sin_le_taylor5 hx.1.le
      linarith
    have hsinc_lb : 1 - x ^ 2 / 6 ≤ sin x / x := by
      rw [le_div_iff₀ hx.1]
      have h := redheffer_sub_cube_div_six_le_sin hx.1.le
      linarith
    have hlog_sin_ub : Real.log (sin x / x) ≤ -(x ^ 2 * (1 / 6 - x ^ 2 / 120)) := by
      have h := (Real.log_le_sub_one_of_pos hsinc_pos).trans (sub_le_sub_right hsinc_ub 1)
      linarith
    have h1x : 0 < 1 - x ^ 2 / 6 := by nlinarith [hx.1, hx.2]
    have hlog_sin_lb : -(x ^ 2 / (6 * (1 - x ^ 2 / 6))) ≤ Real.log (sin x / x) := by
      have h := Real.one_sub_inv_le_log_of_pos hsinc_pos
      have hinv : ((sin x / x)⁻¹) ≤ (1 - x ^ 2 / 6)⁻¹ := inv_anti₀ h1x hsinc_lb
      have h6x : 6 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      have heq : 1 - (1 - x ^ 2 / 6)⁻¹ = -(x ^ 2 / (6 * (1 - x ^ 2 / 6))) := by
        field_simp [h1x.ne', h6x]
        ring
      linarith
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx.1
    have hneg_rat_lb : 2 * x ^ 2 / (π ^ 2 + x ^ 2) ≤
        -Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) := by
      have : -2 * x ^ 2 / (π ^ 2 + x ^ 2) = -(2 * x ^ 2 / (π ^ 2 + x ^ 2)) := by ring
      linarith
    have hneg_rat_ub : -Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) ≤
        2 * x ^ 2 / (π ^ 2 - x ^ 2) := by
      have : -2 * x ^ 2 / (π ^ 2 - x ^ 2) = -(2 * x ^ 2 / (π ^ 2 - x ^ 2)) := by ring
      linarith
    have hneg_sin_lb : x ^ 2 * (1 / 6 - x ^ 2 / 120) ≤ -Real.log (sin x / x) := by linarith
    have hneg_sin_ub : -Real.log (sin x / x) ≤ x ^ 2 / (6 * (1 - x ^ 2 / 6)) := by linarith
    have hquot_eq : Real.log (sin x / x) / Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) =
        (-Real.log (sin x / x)) / (-Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2))) := by
      rw [neg_div_neg_eq]
    rw [hquot_eq]
    have hrem_nonneg : 0 ≤ 1 / 6 - x ^ 2 / 120 := by nlinarith [hx.1, hx.2]
    have hnum_nonneg : 0 ≤ x ^ 2 * (1 / 6 - x ^ 2 / 120) := mul_nonneg hx2.le hrem_nonneg
    refine ⟨?_, ?_⟩
    · have h1 : (1 / 6 - x ^ 2 / 120) / (2 / (π ^ 2 - x ^ 2)) =
          (x ^ 2 * (1 / 6 - x ^ 2 / 120)) / (2 * x ^ 2 / (π ^ 2 - x ^ 2)) := by
        field_simp [hx.1.ne', hx2.ne', hsub.ne']
      rw [h1]
      exact div_le_div₀ (le_trans hnum_nonneg hneg_sin_lb) hneg_sin_lb
        (lt_of_lt_of_le (div_pos (mul_pos two_pos hx2) hadd) hneg_rat_lb) hneg_rat_ub
    · have h2 : (1 / (6 * (1 - x ^ 2 / 6))) / (2 / (π ^ 2 + x ^ 2)) =
          (x ^ 2 / (6 * (1 - x ^ 2 / 6))) / (2 * x ^ 2 / (π ^ 2 + x ^ 2)) := by
        field_simp [hx.1.ne', hx2.ne', h1x.ne', hadd.ne']
      rw [h2]
      exact div_le_div₀ (div_nonneg hx2.le (mul_nonneg (by norm_num) h1x.le))
        hneg_sin_ub (div_pos (mul_pos two_pos hx2) hadd) hneg_rat_lb
  have hlim_lo : Tendsto (fun x ↦ (1 / 6 - x ^ 2 / 120) / (2 / (π ^ 2 - x ^ 2)))
      (𝓝[>] 0) (𝓝 (π ^ 2 / 12)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (1 / 6 - x ^ 2 / 120) / (2 / (π ^ 2 - x ^ 2))) 0 := by
      fun_prop (disch := norm_num [pi_ne_zero])
    have ht0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    convert ht0 using 2
    field_simp [pi_ne_zero]
    ring
  have hlim_hi : Tendsto (fun x ↦ (1 / (6 * (1 - x ^ 2 / 6))) / (2 / (π ^ 2 + x ^ 2)))
      (𝓝[>] 0) (𝓝 (π ^ 2 / 12)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (1 / (6 * (1 - x ^ 2 / 6))) / (2 / (π ^ 2 + x ^ 2))) 0 := by
      fun_prop (disch := norm_num [pi_ne_zero])
    have ht0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    convert ht0 using 2
    field_simp [pi_ne_zero]
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

private lemma tendsto_log_sin_div_div_log_redheffer_nhdsLT_pi :
    Tendsto (fun x ↦ Real.log (sin x / x) / Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)))
      (𝓝[<] π) (𝓝 1) := by
  have hev : ∀ᶠ x in 𝓝[<] π,
      Real.log (sin x / x) / Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) =
      (1 + Real.log (sin (π - x) / ((π - x) * x)) / Real.log (π - x)) /
        (1 + Real.log ((π + x) / (π ^ 2 + x ^ 2)) / Real.log (π - x)) := by
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self π zero_lt_one)] with x hx
    have hpi3 : (3 : ℝ) < π := pi_gt_three
    have hx0 : 0 < x := by linarith [hx.1]
    have ht0 : 0 < π - x := sub_pos.mpr hx.2
    have ht1 : π - x < 1 := by linarith [hx.1]
    have hlog_t_ne : Real.log (π - x) ≠ 0 := (Real.log_neg ht0 ht1).ne
    have hsin_t : 0 < sin (π - x) := sin_pos_of_mem_Ioo ⟨ht0, by linarith⟩
    have hsin_x : sin x = sin (π - x) := (sin_pi_sub x).symm
    have hq1_pos : 0 < sin (π - x) / ((π - x) * x) := div_pos hsin_t (mul_pos ht0 hx0)
    have hq2_pos : 0 < (π + x) / (π ^ 2 + x ^ 2) := div_pos (by linarith) (by positivity)
    have hlog1 : Real.log (sin x / x) =
        Real.log (π - x) + Real.log (sin (π - x) / ((π - x) * x)) := by
      rw [← Real.log_mul ht0.ne' hq1_pos.ne', hsin_x]
      congr 1
      field_simp [ht0.ne', hx0.ne']
    have hlog2 : Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) =
        Real.log (π - x) + Real.log ((π + x) / (π ^ 2 + x ^ 2)) := by
      rw [← Real.log_mul ht0.ne' hq2_pos.ne']
      congr 1
      have hadd_ne : π ^ 2 + x ^ 2 ≠ 0 := by positivity
      field_simp [hadd_ne]
      ring
    rw [hlog1, hlog2]
    have hdiv1 : (Real.log (π - x) + Real.log (sin (π - x) / ((π - x) * x))) / Real.log (π - x) =
        1 + Real.log (sin (π - x) / ((π - x) * x)) / Real.log (π - x) := by
      field_simp [hlog_t_ne]
    have hdiv2 : (Real.log (π - x) + Real.log ((π + x) / (π ^ 2 + x ^ 2))) / Real.log (π - x) =
        1 + Real.log ((π + x) / (π ^ 2 + x ^ 2)) / Real.log (π - x) := by
      field_simp [hlog_t_ne]
    rw [← hdiv1, ← hdiv2, div_div_div_cancel_right₀ hlog_t_ne]
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hsub_tendsto : Tendsto (fun x : ℝ ↦ π - x) (𝓝[<] π) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun x : ℝ ↦ π - x) := by fun_prop
      simpa using (hc.tendsto π).mono_left (nhdsWithin_le_nhds (s := Set.Iio π))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_ne_zero.mpr (ne_of_gt hx)
  have hlog_atBot : Tendsto (fun x : ℝ ↦ Real.log (π - x)) (𝓝[<] π) atBot :=
    tendsto_log_nhdsNE_zero.comp hsub_tendsto
  have hinv_log : Tendsto (fun x : ℝ ↦ (Real.log (π - x))⁻¹) (𝓝[<] π) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp hlog_atBot
  have hlim_q1 : Tendsto (fun x : ℝ ↦ Real.log (sin (π - x) / ((π - x) * x)))
      (𝓝[<] π) (𝓝 (Real.log π⁻¹)) := by
    have hq1 : Tendsto (fun x : ℝ ↦ sin (π - x) / ((π - x) * x)) (𝓝[<] π) (𝓝 π⁻¹) := by
      have hsinc : Tendsto (fun x : ℝ ↦ sin (π - x) / (π - x)) (𝓝[<] π) (𝓝 1) := by
        have hc : Tendsto (fun t : ℝ ↦ sin t / t) (𝓝[≠] 0) (𝓝 1) := by
          have hc0 := (continuous_sinc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
          rw [sinc_zero] at hc0
          refine hc0.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact sinc_of_ne_zero ht
        exact hc.comp hsub_tendsto
      have hinv_x : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[<] π) (𝓝 π⁻¹) :=
        (continuousAt_inv₀ pi_ne_zero).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio π))
      have hprod : Tendsto (fun x : ℝ ↦ (sin (π - x) / (π - x)) * x⁻¹)
          (𝓝[<] π) (𝓝 (1 * π⁻¹)) := hsinc.mul hinv_x
      rw [one_mul] at hprod
      refine hprod.congr fun x ↦ ?_
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    exact (Real.continuousAt_log (inv_ne_zero pi_ne_zero)).tendsto.comp hq1
  have hlim_q2 : Tendsto (fun x : ℝ ↦ Real.log ((π + x) / (π ^ 2 + x ^ 2)))
      (𝓝[<] π) (𝓝 (Real.log ((π + π) / (π ^ 2 + π ^ 2)))) := by
    have hden_ne : π ^ 2 + π ^ 2 ≠ 0 := by positivity
    have hquot_ne : (π + π) / (π ^ 2 + π ^ 2) ≠ 0 := div_ne_zero (by linarith [pi_pos]) hden_ne
    have hc : ContinuousAt (fun x : ℝ ↦ (π + x) / (π ^ 2 + x ^ 2)) π := by
      fun_prop (disch := positivity)
    exact (Real.continuousAt_log hquot_ne).tendsto.comp
      (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio π)))
  have hnum : Tendsto (fun x : ℝ ↦
      1 + Real.log (sin (π - x) / ((π - x) * x)) / Real.log (π - x)) (𝓝[<] π) (𝓝 1) := by
    have hmul : Tendsto (fun x : ℝ ↦
        Real.log (sin (π - x) / ((π - x) * x)) * (Real.log (π - x))⁻¹)
        (𝓝[<] π) (𝓝 (Real.log π⁻¹ * 0)) := hlim_q1.mul hinv_log
    rw [mul_zero] at hmul
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add hmul
  have hden : Tendsto (fun x : ℝ ↦
      1 + Real.log ((π + x) / (π ^ 2 + x ^ 2)) / Real.log (π - x)) (𝓝[<] π) (𝓝 1) := by
    have hmul : Tendsto (fun x : ℝ ↦
        Real.log ((π + x) / (π ^ 2 + x ^ 2)) * (Real.log (π - x))⁻¹)
        (𝓝[<] π) (𝓝 (Real.log ((π + π) / (π ^ 2 + π ^ 2)) * 0)) := hlim_q2.mul hinv_log
    rw [mul_zero] at hmul
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add hmul
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  exact hdiv

/-- **Zhu–Sun two-sided power characterization for Redheffer's inequality**: for real exponents
`α` and `β`, the double inequality
`((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) ^ β ≤ sin x / x ≤ ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) ^ α`
holds for all `x ∈ (0, π)` if and only if `α ≤ π ^ 2 / 12` and `1 ≤ β`. -/
theorem zhu_sun_sin_rpow_iff {α β : ℝ} :
    (∀ x ∈ Set.Ioo 0 π,
      ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) ^ β ≤ sin x / x ∧
        sin x / x ≤ ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) ^ α) ↔
    α ≤ π ^ 2 / 12 ∧ 1 ≤ β := by
  constructor
  · intro h
    have hbound : ∀ x ∈ Set.Ioo 0 π,
        α ≤ Real.log (sin x / x) / Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) ∧
          Real.log (sin x / x) / Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) ≤ β := by
      intro x hx
      obtain ⟨hlo, hhi⟩ := h x hx
      have hrat_pos : 0 < (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) :=
        redheffer_rat_pos_of_mem_Ioo pi_pos hx
      have hrat_lt : (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) < 1 :=
        redheffer_rat_lt_one pi_pos hx.1.ne'
      have hlog_neg : Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) < 0 :=
        Real.log_neg hrat_pos hrat_lt
      have hsinc_pos : 0 < sin x / x := div_pos (sin_pos_of_mem_Ioo hx) hx.1
      have hlog_lo : β * Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) ≤ Real.log (sin x / x) := by
        simpa [Real.log_rpow hrat_pos] using
          Real.log_le_log (rpow_pos_of_pos hrat_pos β) hlo
      have hlog_hi : Real.log (sin x / x) ≤ α * Real.log ((π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2)) := by
        simpa [Real.log_rpow hrat_pos] using
          Real.log_le_log hsinc_pos hhi
      refine ⟨(le_div_iff_of_neg hlog_neg).mpr hlog_hi, (div_le_iff_of_neg hlog_neg).mpr hlog_lo⟩
    refine ⟨?_, ?_⟩
    · refine ge_of_tendsto tendsto_log_sin_div_div_log_redheffer_nhdsGT_zero ?_
      filter_upwards [Ioo_mem_nhdsGT pi_pos] with x hx
      exact (hbound x hx).1
    · refine le_of_tendsto tendsto_log_sin_div_div_log_redheffer_nhdsLT_pi ?_
      filter_upwards [Ioo_mem_nhdsLT pi_pos] with x hx
      exact (hbound x hx).2
  · rintro ⟨hα, hβ⟩ x hx
    have hrat_pos : 0 < (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) :=
      redheffer_rat_pos_of_mem_Ioo pi_pos hx
    have hrat_lt : (π ^ 2 - x ^ 2) / (π ^ 2 + x ^ 2) < 1 :=
      redheffer_rat_lt_one pi_pos hx.1.ne'
    refine ⟨?_, ?_⟩
    · have h1 := Real.rpow_le_rpow_of_exponent_ge hrat_pos hrat_lt.le hβ
      rw [Real.rpow_one] at h1
      exact h1.trans (redheffer_sin_lt_of_mem_Ioo hx).le
    · exact (sin_div_lt_redheffer_rpow_pi_sq_div_twelve hx).le.trans
        (Real.rpow_le_rpow_of_exponent_ge hrat_pos hrat_lt.le hα)

end Real
