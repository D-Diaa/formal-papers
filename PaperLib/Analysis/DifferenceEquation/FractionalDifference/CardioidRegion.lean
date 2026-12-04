module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fractional-Difference Cardioid Stability Region

This module develops the boundary curve and open cardioid stability region of linear
fractional-order difference equations of order $\alpha \in (0, 1]$:
$$
  \Omega_\alpha = \left\{ \lambda \in \mathbb{C} \setminus \{1\} \;\middle|\;
    |\arg(1 - \lambda)| < \pi\left(1 - \frac{\alpha}{2}\right)
    \;\text{and}\;
    \|1 - \lambda\| < 2^\alpha \cos^\alpha\!\left(\frac{\arg(1 - \lambda)}{2 - \alpha}\right)
  \right\},
$$
together with its boundary parametrization
$\beta_\alpha(t) = 1 + e^{it}(1 - e^{-it})^\alpha$ ($t \in [0, 2\pi]$) and the fundamental
root-location characterization showing that $\lambda \in \Omega_\alpha$ if and only if the
characteristic function $z(1 - z^{-1})^\alpha - (\lambda - 1)$ has no roots with $\|z\| \ge 1$
(equivalently, $(1 - w)^\alpha - w(\lambda - 1)$ has no roots with $\|w\| \le 1$).

## Main declarations

* Boundary curve: `PaperLib.FractionalDifference.fractionalStabilityCurve`,
  `fractionalStabilityCurve_def`, `fractionalStabilityCurve_zero`,
  `fractionalStabilityCurve_two_pi`, `fractionalStabilityCurve_pi`,
  `fractionalStabilityCurve_two_pi_sub`, `continuous_fractionalStabilityCurve`,
  `fractionalStabilityCurve_eq_parametric`, `re_fractionalStabilityCurve`,
  `im_fractionalStabilityCurve`, `re_fractionalStabilityCurve_ge`.
* Stability region: `PaperLib.FractionalDifference.fractionalStabilityRegion`,
  `fractionalStabilityRegion_def`, `mem_fractionalStabilityRegion_iff`,
  `one_notMem_fractionalStabilityRegion`, `isOpen_fractionalStabilityRegion`,
  `conj_mem_fractionalStabilityRegion_iff`, `ofReal_mem_fractionalStabilityRegion_iff`,
  `one_sub_two_rpow_lt_re_of_mem_fractionalStabilityRegion`,
  `mem_fractionalStabilityRegion_of_re_lt_one_of_abs_im_le`,
  `mem_fractionalStabilityRegion_of_pos_mul_im_le`, `fractionalStabilityRegion_one`.
* Root-location & frontier: `mem_fractionalStabilityRegion_iff_forall_norm_le_one`,
  `mem_fractionalStabilityRegion_iff_forall_norm_ge_one`,
  `frontier_fractionalStabilityRegion_eq`.
* Witnesses: `zero_mem_fractionalStabilityRegion_half`,
  `neg_one_notMem_fractionalStabilityRegion_half`,
  `quarter_I_mem_fractionalStabilityRegion_half`.
-/

public section

namespace PaperLib.FractionalDifference

section Auxiliary

private lemma abs_arg_eq_arccos {z : ℂ} (hz : z ≠ 0) :
    |z.arg| = Real.arccos (z.re / ‖z‖) := by
  rw [← Complex.cos_arg hz, ← Real.cos_abs,
    Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi z)]

private lemma continuousAt_abs_arg {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun w : ℂ ↦ |w.arg|) z :=
  (Real.continuous_arccos.continuousAt.comp
    (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr hz))).congr <| by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw using (abs_arg_eq_arccos hw).symm

private lemma abs_arg_conj (z : ℂ) : |(starRingEnd ℂ z).arg| = |z.arg| := by
  rw [Complex.arg_conj]; split_ifs with h
  · rw [h]
  · exact abs_neg z.arg

private lemma norm_one_sub_sq (z : ℂ) : ‖1 - z‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]; ring

private lemma norm_sq_eq_one_sub (z : ℂ) : ‖z‖ ^ 2 = 1 - 2 * (1 - z).re + ‖1 - z‖ ^ 2 := by
  rw [norm_one_sub_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re]; ring

private lemma cos_arg_div_eq_abs {α : ℝ} (z : ℂ) :
    Real.cos (z.arg / (2 - α)) = Real.cos (|z.arg| / (2 - α)) := by
  rcases le_total 0 z.arg with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_div, Real.cos_neg]

private lemma one_sub_exp_neg_I_mul_re_nonneg (t : ℝ) :
    0 ≤ (1 - Complex.exp (-Complex.I * t)).re := by
  have him : (-Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [Complex.sub_re, Complex.one_re, him, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  linarith [Real.cos_le_one t]

private lemma one_sub_exp_neg_I_mul_arg_ne_pi (t : ℝ) :
    (1 - Complex.exp (-Complex.I * t)).arg ≠ Real.pi := fun hpi ↦ by
  linarith [(Complex.arg_eq_pi_iff.mp hpi).1, one_sub_exp_neg_I_mul_re_nonneg t]

private lemma one_sub_exp_neg_I_mul_polar {t : ℝ} :
    1 - Complex.exp (-Complex.I * t) =
      ((2 * Real.sin (t / 2) : ℝ) : ℂ) *
        (Real.cos (Real.pi / 2 - t / 2) + Real.sin (Real.pi / 2 - t / 2) * Complex.I) := by
  have h1 : (-Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      Complex.ofReal_im, zero_mul]
    rw [Real.cos_neg, Real.cos_pi_div_two_sub]
    have hsq : Real.cos (t / 2) ^ 2 = 1 - Real.sin (t / 2) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (t / 2)]
    have h := Real.cos_two_mul' (t / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, hsq] at h; linarith
  · simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
      Complex.ofReal_re, zero_mul]
    rw [Real.sin_neg, Real.sin_pi_div_two_sub]
    have h := Real.sin_two_mul (t / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h; linarith

private lemma one_sub_exp_neg_I_mul_cpow {α t : ℝ} (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) :
    (1 - Complex.exp (-Complex.I * t)) ^ (α : ℂ) =
      ((2 ^ α * (Real.sin (t / 2)) ^ α : ℝ) : ℂ) *
        Complex.exp (((α * (Real.pi / 2 - t / 2) : ℝ) : ℂ) * Complex.I) := by
  have hsin : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have h2sin : 0 < 2 * Real.sin (t / 2) := by positivity
  have htheta : Real.pi / 2 - t / 2 ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [ht.2, Real.pi_pos], by linarith [ht.1, Real.pi_pos]⟩
  have hpol := one_sub_exp_neg_I_mul_polar (t := t)
  have hnorm : ‖1 - Complex.exp (-Complex.I * t)‖ = 2 * Real.sin (t / 2) := by
    rw [hpol, norm_mul, Complex.norm_of_nonneg h2sin.le]
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
      congrArg (2 * Real.sin (t / 2) * ·) (Complex.norm_cos_add_sin_mul_I (Real.pi / 2 - t / 2))
  have harg : (1 - Complex.exp (-Complex.I * t)).arg = Real.pi / 2 - t / 2 := by
    rw [hpol]
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
      Complex.arg_mul_cos_add_sin_mul_I h2sin htheta
  rw [Complex.cpow_ofReal, hnorm, harg, Real.mul_rpow (by norm_num) hsin.le,
    mul_comm (Real.pi / 2 - t / 2) α, Complex.exp_mul_I]
  push_cast; rfl

end Auxiliary

section BoundaryCurve

/-- The parametric boundary curve $\beta_\alpha(t) = 1 + e^{it}(1 - e^{-it})^\alpha$ of the
stability region of a fractional-order difference equation of order $\alpha$. -/
noncomputable def fractionalStabilityCurve (α t : ℝ) : ℂ :=
  1 + Complex.exp (Complex.I * t) * (1 - Complex.exp (-Complex.I * t)) ^ (α : ℂ)

/-- Unapplied definitional identity for `PaperLib.FractionalDifference.fractionalStabilityCurve`. -/
theorem fractionalStabilityCurve_def (α t : ℝ) :
    fractionalStabilityCurve α t =
      1 + Complex.exp (Complex.I * t) * (1 - Complex.exp (-Complex.I * t)) ^ (α : ℂ) := by
  rfl

/-- At $t = 0$, the fractional stability curve evaluates to $1$ whenever $\alpha > 0$. -/
theorem fractionalStabilityCurve_zero {α : ℝ} (hα : 0 < α) : fractionalStabilityCurve α 0 = 1 := by
  simp [fractionalStabilityCurve, Complex.ofReal_ne_zero.mpr hα.ne']

/-- At $t = 2\pi$, the fractional stability curve evaluates to $1$ whenever $\alpha > 0$. -/
theorem fractionalStabilityCurve_two_pi {α : ℝ} (hα : 0 < α) :
    fractionalStabilityCurve α (2 * Real.pi) = 1 := by
  have hexp : Complex.exp (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show -Complex.I * ((2 * Real.pi : ℝ) : ℂ) = -(2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [fractionalStabilityCurve, hexp, sub_self,
    Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα.ne'), mul_zero, add_zero]

/-- At $t = \pi$, the fractional stability curve evaluates to $1 - 2^\alpha$. -/
theorem fractionalStabilityCurve_pi (α : ℝ) :
    fractionalStabilityCurve α Real.pi = ((1 - 2 ^ α : ℝ) : ℂ) := by
  have hexp1 : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have hexp2 : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg_one]
  rw [fractionalStabilityCurve, hexp1, hexp2,
    show (1 - (-1 : ℂ)) ^ (α : ℂ) = ((2 ^ α : ℝ) : ℂ) by
      rw [show (1 - (-1 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by norm_num)]]
  push_cast; ring

/-- Conjugate reflection symmetry of `fractionalStabilityCurve`:
$\beta_\alpha(2\pi - t) = \overline{\beta_\alpha(t)}$. -/
theorem fractionalStabilityCurve_two_pi_sub (α t : ℝ) :
    fractionalStabilityCurve α (2 * Real.pi - t) =
      starRingEnd ℂ (fractionalStabilityCurve α t) := by
  have h1 : Complex.exp (Complex.I * ((2 * Real.pi - t : ℝ) : ℂ)) =
      starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ))) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      show Complex.I * ((2 * Real.pi - t : ℝ) : ℂ) =
        (-Complex.I) * (t : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h2 : 1 - Complex.exp (-Complex.I * ((2 * Real.pi - t : ℝ) : ℂ)) =
      starRingEnd ℂ (1 - Complex.exp (-Complex.I * (t : ℂ))) := by
    rw [map_sub, map_one, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, neg_neg, show -Complex.I * ((2 * Real.pi - t : ℝ) : ℂ) =
        Complex.I * (t : ℂ) - 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have h3 : (1 - Complex.exp (-Complex.I * ((2 * Real.pi - t : ℝ) : ℂ))) ^ (α : ℂ) =
      starRingEnd ℂ ((1 - Complex.exp (-Complex.I * (t : ℂ))) ^ (α : ℂ)) := by
    rw [h2, Complex.conj_cpow _ _ (one_sub_exp_neg_I_mul_arg_ne_pi t), Complex.conj_ofReal]
  rw [fractionalStabilityCurve, fractionalStabilityCurve, h1, h3, map_add, map_one, map_mul]

/-- The boundary curve $t \mapsto \beta_\alpha(t)$ is continuous on $\mathbb{R}$ when
$\alpha > 0$. -/
theorem continuous_fractionalStabilityCurve {α : ℝ} (hα : 0 < α) :
    Continuous (fractionalStabilityCurve α) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hbase : ContinuousAt (fun s : ℝ ↦ 1 - Complex.exp (-Complex.I * (s : ℂ))) t := by fun_prop
  have hpow : ContinuousAt (fun z : ℂ ↦ z ^ (α : ℂ)) (1 - Complex.exp (-Complex.I * (t : ℂ))) :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl (one_sub_exp_neg_I_mul_re_nonneg t))
      (by simpa [Complex.ofReal_re] using hα)
  have hcpow : ContinuousAt
      (fun s : ℝ ↦ (1 - Complex.exp (-Complex.I * (s : ℂ))) ^ (α : ℂ)) t :=
    ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (α : ℂ)) hpow hbase
  exact continuousAt_const.add ((by fun_prop : ContinuousAt
    (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) t).mul hcpow)

private lemma one_sub_fractionalStabilityCurve_of_mem_Ioo {α t : ℝ}
    (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) :
    1 - fractionalStabilityCurve α t =
      ((2 ^ α * (Real.sin (t / 2)) ^ α : ℝ) : ℂ) *
        Complex.exp (((t - Real.pi) * (1 - α / 2) : ℝ) * Complex.I) := by
  have hcpow := one_sub_exp_neg_I_mul_cpow (α := α) ht
  have hexp1 : Complex.exp (Complex.I * (t : ℂ)) =
      Complex.exp (((t : ℝ) : ℂ) * Complex.I) := by rw [mul_comm]
  have hang : ((t : ℝ) : ℂ) * Complex.I + ((α * (Real.pi / 2 - t / 2) : ℝ) : ℂ) * Complex.I =
      (((t - Real.pi) * (1 - α / 2) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I := by
    push_cast; ring
  rw [fractionalStabilityCurve, show 1 - (1 + Complex.exp (Complex.I * (t : ℂ)) *
    (1 - Complex.exp (-Complex.I * (t : ℂ))) ^ (α : ℂ)) =
      -(Complex.exp (Complex.I * (t : ℂ)) *
        (1 - Complex.exp (-Complex.I * (t : ℂ))) ^ (α : ℂ)) by ring,
    hcpow, hexp1, mul_left_comm, ← Complex.exp_add, hang, Complex.exp_add_pi_mul_I]
  ring

/-- Parametric formula for `fractionalStabilityCurve` on $[0, 2\pi]$ when $\alpha > 0$. -/
theorem fractionalStabilityCurve_eq_parametric {α t : ℝ} (hα : 0 < α)
    (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
    fractionalStabilityCurve α t =
      ⟨2 ^ α * (Real.sin (t / 2)) ^ α * Real.cos (α * Real.pi / 2 + t * (1 - α / 2)) + 1,
       2 ^ α * (Real.sin (t / 2)) ^ α * Real.sin (α * Real.pi / 2 + t * (1 - α / 2))⟩ := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [fractionalStabilityCurve_zero hα, Real.zero_rpow hα.ne', Complex.ext_iff]
  rcases eq_or_lt_of_le ht.2 with rfl | ht2pi
  · simp [fractionalStabilityCurve_two_pi hα, Real.zero_rpow hα.ne', Complex.ext_iff]
  have h1β := one_sub_fractionalStabilityCurve_of_mem_Ioo (α := α) ⟨ht0, ht2pi⟩
  have hβ : fractionalStabilityCurve α t =
      1 + ((2 ^ α * (Real.sin (t / 2)) ^ α : ℝ) : ℂ) *
        Complex.exp ((α * Real.pi / 2 + t * (1 - α / 2) : ℝ) * Complex.I) := by
    have hang : (((t - Real.pi) * (1 - α / 2) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I =
        ((α * Real.pi / 2 + t * (1 - α / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    calc fractionalStabilityCurve α t = 1 - (1 - fractionalStabilityCurve α t) := by ring
      _ = 1 + ((2 ^ α * (Real.sin (t / 2)) ^ α : ℝ) : ℂ) *
            (-(Complex.exp (((t - Real.pi) * (1 - α / 2) : ℝ) * Complex.I))) := by
          rw [h1β]; ring
      _ = 1 + ((2 ^ α * (Real.sin (t / 2)) ^ α : ℝ) : ℂ) *
            Complex.exp ((α * Real.pi / 2 + t * (1 - α / 2) : ℝ) * Complex.I) := by
          rw [← Complex.exp_add_pi_mul_I, hang]
  rw [hβ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul]
    ring
  · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_mul]
    ring

/-- Real part of `fractionalStabilityCurve` on $[0, 2\pi]$ when $\alpha > 0$. -/
theorem re_fractionalStabilityCurve {α t : ℝ} (hα : 0 < α) (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
    (fractionalStabilityCurve α t).re =
      2 ^ α * (Real.sin (t / 2)) ^ α * Real.cos (α * Real.pi / 2 + t * (1 - α / 2)) + 1 := by
  rw [fractionalStabilityCurve_eq_parametric hα ht]

/-- Imaginary part of `fractionalStabilityCurve` on $[0, 2\pi]$ when $\alpha > 0$. -/
theorem im_fractionalStabilityCurve {α t : ℝ} (hα : 0 < α) (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
    (fractionalStabilityCurve α t).im =
      2 ^ α * (Real.sin (t / 2)) ^ α * Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) := by
  rw [fractionalStabilityCurve_eq_parametric hα ht]

/-- Uniform left-endpoint bound $1 - 2^\alpha \le \mathrm{Re}\,\beta_\alpha(t)$ for $\alpha > 0$
and all $t \in \mathbb{R}$. -/
theorem re_fractionalStabilityCurve_ge {α : ℝ} (hα : 0 < α) (t : ℝ) :
    1 - 2 ^ α ≤ (fractionalStabilityCurve α t).re := by
  have hnorm1 : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t
  have hnorm2 : ‖1 - Complex.exp (-Complex.I * (t : ℂ))‖ ≤ 2 := by
    have hexp : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
      rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-t)
    calc ‖1 - Complex.exp (-Complex.I * (t : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-Complex.I * (t : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hexp]; norm_num
  have hterm : ‖Complex.exp (Complex.I * (t : ℂ)) *
      (1 - Complex.exp (-Complex.I * (t : ℂ))) ^ (α : ℂ)‖ ≤ 2 ^ α := by
    rw [norm_mul, hnorm1, one_mul, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm2 hα.le
  have hre := (Complex.abs_re_le_norm _).trans hterm
  rw [fractionalStabilityCurve, Complex.add_re, Complex.one_re]
  linarith [(abs_le.mp hre).1]

end BoundaryCurve

section StabilityRegion

/-- The open cardioid stability region $\Omega_\alpha \subseteq \mathbb{C}$ for fractional-order
difference equations of order $\alpha$. -/
noncomputable def fractionalStabilityRegion (α : ℝ) : Set ℂ :=
  {μ : ℂ | μ ≠ 1 ∧ |Complex.arg (1 - μ)| < Real.pi * (1 - α / 2) ∧
    ‖1 - μ‖ < 2 ^ α * (Real.cos (Complex.arg (1 - μ) / (2 - α))) ^ α}

/-- Unapplied definitional identity for
`PaperLib.FractionalDifference.fractionalStabilityRegion`. -/
theorem fractionalStabilityRegion_def (α : ℝ) :
    fractionalStabilityRegion α =
      {μ : ℂ | μ ≠ 1 ∧ |Complex.arg (1 - μ)| < Real.pi * (1 - α / 2) ∧
        ‖1 - μ‖ < 2 ^ α * (Real.cos (Complex.arg (1 - μ) / (2 - α))) ^ α} := by
  rfl

/-- Membership characterization for `PaperLib.FractionalDifference.fractionalStabilityRegion`. -/
@[grind =]
theorem mem_fractionalStabilityRegion_iff {α : ℝ} {μ : ℂ} :
    μ ∈ fractionalStabilityRegion α ↔
      μ ≠ 1 ∧ |Complex.arg (1 - μ)| < Real.pi * (1 - α / 2) ∧
        ‖1 - μ‖ < 2 ^ α * (Real.cos (Complex.arg (1 - μ) / (2 - α))) ^ α :=
  Iff.rfl

/-- The point $1$ never lies in `fractionalStabilityRegion α`. -/
theorem one_notMem_fractionalStabilityRegion (α : ℝ) :
    (1 : ℂ) ∉ fractionalStabilityRegion α := by
  simp [mem_fractionalStabilityRegion_iff]

/-- The stability region `fractionalStabilityRegion α` is open in $\mathbb{C}$. -/
theorem isOpen_fractionalStabilityRegion (α : ℝ) :
    IsOpen (fractionalStabilityRegion α) := by
  by_cases hα : 2 ≤ α
  · have hpi : Real.pi * (1 - α / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (by linarith)
    have hemp : fractionalStabilityRegion α = ∅ := by
      ext μ
      simp only [mem_fractionalStabilityRegion_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hlt _; exact (abs_nonneg _).not_gt (hlt.trans_le hpi)
    rw [hemp]; exact isOpen_empty
  push Not at hα
  have h2α : 0 < 2 - α := sub_pos.mpr hα
  rw [isOpen_iff_mem_nhds]
  intro μ₀ ⟨hne, harg, hnorm⟩
  have hcontAbs : ContinuousAt (fun μ : ℂ ↦ |Complex.arg (1 - μ)|) μ₀ :=
    (continuousAt_abs_arg (sub_ne_zero.mpr hne.symm)).comp
      (continuousAt_const.sub continuousAt_id)
  have hcosPos : 0 < Real.cos (|Complex.arg (1 - μ₀)| / (2 - α)) := by
    apply Real.cos_pos_of_mem_Ioo
    have hlt : |Complex.arg (1 - μ₀)| / (2 - α) < Real.pi / 2 := by
      rw [div_lt_iff₀ h2α]
      calc |Complex.arg (1 - μ₀)| < Real.pi * (1 - α / 2) := harg
        _ = Real.pi / 2 * (2 - α) := by ring
    exact ⟨lt_of_lt_of_le (by linarith [Real.pi_pos]) (div_nonneg (abs_nonneg _) h2α.le), hlt⟩
  have hcontCos : ContinuousAt (fun μ : ℂ ↦ Real.cos (|Complex.arg (1 - μ)| / (2 - α))) μ₀ :=
    ContinuousAt.comp (g := Real.cos) Real.continuous_cos.continuousAt (hcontAbs.div_const (2 - α))
  have hcontRhs : ContinuousAt
      (fun μ : ℂ ↦ 2 ^ α * (Real.cos (|Complex.arg (1 - μ)| / (2 - α))) ^ α) μ₀ :=
    ContinuousAt.mul continuousAt_const <| ContinuousAt.comp (g := fun x : ℝ ↦ x ^ α)
      (Real.continuousAt_rpow_const _ _ (.inl hcosPos.ne')) hcontCos
  have hcontNorm : ContinuousAt (fun μ : ℂ ↦ ‖1 - μ‖) μ₀ :=
    continuous_norm.continuousAt.comp (continuousAt_const.sub continuousAt_id)
  have hnorm' : ‖1 - μ₀‖ < 2 ^ α * (Real.cos (|Complex.arg (1 - μ₀)| / (2 - α))) ^ α := by
    simpa only [cos_arg_div_eq_abs] using hnorm
  filter_upwards [isOpen_ne.mem_nhds hne, hcontAbs.eventually (gt_mem_nhds harg),
    hcontNorm.tendsto.eventually_lt hcontRhs.tendsto hnorm'] with μ h1 h2 h3
  exact ⟨h1, h2, by simpa only [cos_arg_div_eq_abs] using h3⟩

/-- Complex conjugation preserves `fractionalStabilityRegion α`. -/
theorem conj_mem_fractionalStabilityRegion_iff (α : ℝ) (μ : ℂ) :
    starRingEnd ℂ μ ∈ fractionalStabilityRegion α ↔ μ ∈ fractionalStabilityRegion α := by
  have hsub : 1 - starRingEnd ℂ μ = starRingEnd ℂ (1 - μ) := by rw [map_sub, map_one]
  have hne : starRingEnd ℂ μ ≠ 1 ↔ μ ≠ 1 :=
    not_congr ⟨fun h ↦ by simpa using congrArg (starRingEnd ℂ) h, fun h ↦ by simp [h]⟩
  have hcos : Real.cos ((starRingEnd ℂ (1 - μ)).arg / (2 - α)) =
      Real.cos ((1 - μ).arg / (2 - α)) := by
    rw [Complex.arg_conj]
    split_ifs with h
    · rw [h]
    · rw [neg_div, Real.cos_neg]
  simp only [mem_fractionalStabilityRegion_iff, hne, hsub, abs_arg_conj, Complex.norm_conj, hcos]

/-- Real slice of `fractionalStabilityRegion α` for $0 < \alpha \le 1$: a real number $x$ lies in
$\Omega_\alpha$ if and only if $1 - 2^\alpha < x < 1$. -/
theorem ofReal_mem_fractionalStabilityRegion_iff {α x : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    (x : ℂ) ∈ fractionalStabilityRegion α ↔ 1 - 2 ^ α < x ∧ x < 1 := by
  rw [mem_fractionalStabilityRegion_iff]
  have hpi : 0 < Real.pi * (1 - α / 2) := mul_pos Real.pi_pos (by linarith)
  rcases lt_trichotomy x 1 with hx | rfl | hx
  · have hpos : 0 < 1 - x := sub_pos.mpr hx
    have hsub : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
    have harg : (1 - (x : ℂ)).arg = 0 := by rw [hsub, Complex.arg_ofReal_of_nonneg hpos.le]
    have hnorm : ‖1 - (x : ℂ)‖ = 1 - x := by rw [hsub, Complex.norm_of_nonneg hpos.le]
    have hne : (x : ℂ) ≠ 1 := by exact_mod_cast hx.ne
    simp only [hne, ne_eq, not_false_eq_true, harg, abs_zero, hpi, zero_div, Real.cos_zero,
      Real.one_rpow, mul_one, hnorm, hx, and_true, true_and]
    constructor <;> intro h <;> linarith
  · simp
  · have hsub : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
    have harg : (1 - (x : ℂ)).arg = Real.pi := by rw [hsub, Complex.arg_ofReal_of_neg (by linarith)]
    have hnot : ¬ Real.pi < Real.pi * (1 - α / 2) := by nlinarith [Real.pi_pos]
    simp only [harg, abs_of_pos Real.pi_pos, hnot, false_and, and_false, hx.not_gt]

/-- Every point $\lambda \in \Omega_\alpha$ satisfies $1 - 2^\alpha < \mathrm{Re}\,\lambda$ when
$0 < \alpha \le 1$. -/
theorem one_sub_two_rpow_lt_re_of_mem_fractionalStabilityRegion {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {μ : ℂ} (hμ : μ ∈ fractionalStabilityRegion α) :
    1 - 2 ^ α < μ.re := by
  rw [mem_fractionalStabilityRegion_iff] at hμ
  have h2α : 0 < 2 - α := by linarith
  have harg_div : |Complex.arg (1 - μ) / (2 - α)| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos h2α, div_lt_iff₀ h2α]
    calc |Complex.arg (1 - μ)| < Real.pi * (1 - α / 2) := hμ.2.1
      _ = Real.pi / 2 * (2 - α) := by ring
  have hcos_nonneg : 0 ≤ Real.cos (Complex.arg (1 - μ) / (2 - α)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_lt.mp harg_div).1],
      by linarith [(abs_lt.mp harg_div).2]⟩
  have hnorm_lt : ‖1 - μ‖ < 2 ^ α := by
    calc ‖1 - μ‖ < 2 ^ α * (Real.cos (Complex.arg (1 - μ) / (2 - α))) ^ α := hμ.2.2
      _ ≤ 2 ^ α * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one hcos_nonneg (Real.cos_le_one _) hα₀.le) (by positivity)
      _ = 2 ^ α := mul_one _
  have hre : 1 - μ.re ≤ ‖1 - μ‖ := by
    simpa [Complex.sub_re, Complex.one_re] using
      (Complex.abs_re_le_norm (1 - μ)).trans' (le_abs_self _)
  linarith

/-- Vertical contraction property for points with $\mathrm{Re}\,\lambda < 1$: shrinking
$|\mathrm{Im}\,\lambda|$ preserves membership in $\Omega_\alpha$ for $0 < \alpha \le 1$. -/
theorem mem_fractionalStabilityRegion_of_re_lt_one_of_abs_im_le {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) {μ : ℂ} (hμ : μ ∈ fractionalStabilityRegion α) (hre : μ.re < 1) {y' : ℝ}
    (hy : |y'| ≤ |μ.im|) :
    (⟨μ.re, y'⟩ : ℂ) ∈ fractionalStabilityRegion α := by
  rw [mem_fractionalStabilityRegion_iff] at hμ ⊢
  set μ' : ℂ := ⟨μ.re, y'⟩
  have hx : 0 < 1 - μ.re := sub_pos.mpr hre
  have hne' : μ' ≠ 1 := fun h ↦ hre.ne (congrArg Complex.re h)
  have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ.1.symm
  have h1μ' : 1 - μ' ≠ 0 := sub_ne_zero.mpr hne'.symm
  have hnorm_le : ‖1 - μ'‖ ≤ ‖1 - μ‖ := by
    have hsq : ‖1 - μ'‖ ^ 2 ≤ ‖1 - μ‖ ^ 2 := by
      rw [norm_one_sub_sq, norm_one_sub_sq]; linarith [sq_le_sq.mpr hy]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hdiv_le : (1 - μ.re) / ‖1 - μ‖ ≤ (1 - μ.re) / ‖1 - μ'‖ :=
    div_le_div_of_nonneg_left hx.le (norm_pos_iff.mpr h1μ') hnorm_le
  have harg_le : |(1 - μ').arg| ≤ |(1 - μ).arg| := by
    rw [abs_arg_eq_arccos h1μ', abs_arg_eq_arccos h1μ]
    simpa [Complex.sub_re, Complex.one_re, μ'] using Real.arccos_le_arccos hdiv_le
  have h2α_pos : 0 < 2 - α := by linarith
  have h2α : 1 ≤ 2 - α := by linarith
  have harg_pi_half : |(1 - μ).arg| ≤ Real.pi / 2 :=
    (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa [Complex.sub_re] using hx))).le
  have hcos_le : Real.cos ((1 - μ).arg / (2 - α)) ≤ Real.cos ((1 - μ').arg / (2 - α)) := by
    rw [cos_arg_div_eq_abs, cos_arg_div_eq_abs]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg (abs_nonneg _) h2α_pos.le) ?_ ?_
    · exact (div_le_self (abs_nonneg _) h2α).trans (harg_pi_half.trans (by linarith [Real.pi_pos]))
    · exact div_le_div_of_nonneg_right harg_le h2α_pos.le
  have hcos_nonneg : 0 ≤ Real.cos ((1 - μ).arg / (2 - α)) :=
    Real.cos_nonneg_of_mem_Icc <| abs_le.mp <| by
      rw [abs_div, abs_of_pos h2α_pos]; exact (div_le_self (abs_nonneg _) h2α).trans harg_pi_half
  have hrpow_le := Real.rpow_le_rpow hcos_nonneg hcos_le hα₀.le
  refine ⟨hne', harg_le.trans_lt hμ.2.1, ?_⟩
  calc ‖1 - μ'‖ ≤ ‖1 - μ‖ := hnorm_le
    _ < 2 ^ α * (Real.cos ((1 - μ).arg / (2 - α))) ^ α := hμ.2.2
    _ ≤ 2 ^ α * (Real.cos ((1 - μ').arg / (2 - α))) ^ α :=
        mul_le_mul_of_nonneg_left hrpow_le (by positivity)

/-- Positive scaling of the imaginary part preserves membership in `fractionalStabilityRegion α`
when $0 < \alpha \le 1$, $\mathrm{Re} < 1$, and $0 < s_1 \le s_2$. -/
theorem mem_fractionalStabilityRegion_of_pos_mul_im_le {α s₁ s₂ a₁ y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) (ha₁ : a₁ < 1)
    (hmem : (⟨a₁, s₂ * y⟩ : ℂ) ∈ fractionalStabilityRegion α) :
    (⟨a₁, s₁ * y⟩ : ℂ) ∈ fractionalStabilityRegion α := by
  refine mem_fractionalStabilityRegion_of_re_lt_one_of_abs_im_le hα₀ hα₁ hmem ha₁ ?_
  simp only [abs_mul, abs_of_pos hs₁, abs_of_pos (hs₁.trans_le hs)]
  exact mul_le_mul_of_nonneg_right hs (abs_nonneg y)

/-- At $\alpha = 1$, the fractional stability region coincides with the open unit disc
`Metric.ball 0 1`. -/
theorem fractionalStabilityRegion_one :
    fractionalStabilityRegion 1 = Metric.ball 0 1 := by
  ext μ
  rw [mem_fractionalStabilityRegion_iff, Metric.mem_ball, dist_zero_right,
    show Real.pi * (1 - (1 : ℝ) / 2) = Real.pi / 2 by ring,
    show (2 - (1 : ℝ)) = 1 by norm_num, div_one, Real.rpow_one, Real.rpow_one]
  constructor
  · rintro ⟨hne, _, hnorm⟩
    have hnorm_pos : 0 < ‖1 - μ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    have hsq1 : ‖1 - μ‖ ^ 2 < 2 * (1 - μ).re := by
      have hmul := mul_lt_mul_of_pos_left hnorm hnorm_pos
      rw [← sq] at hmul
      calc ‖1 - μ‖ ^ 2 < ‖1 - μ‖ * (2 * Real.cos (1 - μ).arg) := hmul
        _ = 2 * (‖1 - μ‖ * Real.cos (1 - μ).arg) := by ring
        _ = 2 * (1 - μ).re := by rw [Complex.norm_mul_cos_arg]
    have hsq2 : ‖μ‖ ^ 2 < 1 := by rw [norm_sq_eq_one_sub]; linarith
    nlinarith [norm_nonneg μ]
  · intro hlt
    have hne : μ ≠ 1 := fun h ↦ by rw [h, norm_one] at hlt; exact lt_irrefl _ hlt
    have hnorm_pos : 0 < ‖1 - μ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    have hsq : ‖μ‖ ^ 2 < 1 := by nlinarith [norm_nonneg μ]
    have hsq1 : ‖1 - μ‖ ^ 2 < 2 * (1 - μ).re := by rw [norm_sq_eq_one_sub] at hsq; linarith
    have hre : 0 < (1 - μ).re := by nlinarith [sq_pos_of_pos hnorm_pos]
    have hmul : ‖1 - μ‖ * ‖1 - μ‖ < ‖1 - μ‖ * (2 * Real.cos (1 - μ).arg) := by
      calc ‖1 - μ‖ * ‖1 - μ‖ = ‖1 - μ‖ ^ 2 := (sq _).symm
        _ < 2 * (1 - μ).re := hsq1
        _ = 2 * (‖1 - μ‖ * Real.cos (1 - μ).arg) := by rw [Complex.norm_mul_cos_arg]
        _ = ‖1 - μ‖ * (2 * Real.cos (1 - μ).arg) := by ring
    exact ⟨hne, Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre),
      lt_of_mul_lt_mul_left hmul hnorm_pos.le⟩

end StabilityRegion

section RootLocation

private lemma rpow_add_one_div_ge_two_rpow {α s : ℝ} (hα₁ : α ≤ 1)
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    2 ^ α ≤ (1 + s) ^ α / s := by
  have h1 : s ≤ (1 + s) / 2 := by linarith
  have h2 : (1 + s) / 2 ≤ ((1 + s) / 2) ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hα₁
  have h3 : s ≤ (1 + s) ^ α / 2 ^ α := by
    rw [← Real.div_rpow (by linarith) zero_le_two]; exact h1.trans h2
  rw [le_div_iff₀ hs₀]
  calc 2 ^ α * s ≤ 2 ^ α * ((1 + s) ^ α / 2 ^ α) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (1 + s) ^ α := mul_div_cancel₀ _ (Real.rpow_pos_of_pos two_pos α).ne'

private lemma exists_root_pos_real_of_one_lt {α x : ℝ} (hα : 0 < α) (hx : 1 < x) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, (1 - r) ^ α / r = x - 1 := by
  set y : ℝ := x - 1
  have hy : 0 < y := sub_pos.mpr hx
  set r₁ : ℝ := min (1 / 2) ((1 / 2) ^ α / (2 * y))
  have hr₁_pos : 0 < r₁ := lt_min (by norm_num) (by positivity)
  have hr₁_le_one : r₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hr₁_bound : y < (1 - r₁) ^ α / r₁ := by
    have hle_half : r₁ ≤ 1 / 2 := min_le_left _ _
    have hpow : (1 / 2 : ℝ) ^ α ≤ (1 - r₁) ^ α :=
      Real.rpow_le_rpow (by norm_num) (by linarith) hα.le
    have hdiv : 2 * y ≤ (1 / 2) ^ α / r₁ := by
      rw [le_div_iff₀ hr₁_pos]
      calc 2 * y * r₁ ≤ 2 * y * ((1 / 2) ^ α / (2 * y)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = (1 / 2) ^ α := mul_div_cancel₀ _ (by positivity)
    calc y < 2 * y := by linarith
      _ ≤ (1 / 2) ^ α / r₁ := hdiv
      _ ≤ (1 - r₁) ^ α / r₁ := div_le_div_of_nonneg_right hpow hr₁_pos.le
  have hcont : ContinuousOn (fun r : ℝ ↦ (1 - r) ^ α / r) (Set.Icc r₁ 1) :=
    ContinuousOn.div ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hα.le)
      continuousOn_id fun _ hr ↦ (hr₁_pos.trans_le hr.1).ne'
  have hzero : (1 - (1 : ℝ)) ^ α / 1 = 0 := by rw [sub_self, Real.zero_rpow hα.ne', zero_div]
  obtain ⟨r, hr, hr_eq⟩ := intermediate_value_Icc' hr₁_le_one hcont ⟨hzero ▸ hy.le, hr₁_bound.le⟩
  have hr_ne : r ≠ 1 := by
    intro h; dsimp only at hr_eq; rw [h, hzero] at hr_eq; exact hy.ne hr_eq
  exact ⟨r, ⟨hr₁_pos.trans_le hr.1, lt_of_le_of_ne hr.2 hr_ne⟩, hr_eq⟩

private lemma exists_root_neg_real_of_le_one_sub {α x : ℝ} (hα : 0 < α) (hx : x ≤ 1 - 2 ^ α) :
    ∃ s ∈ Set.Ioc (0 : ℝ) 1, (1 + s) ^ α / s = 1 - x := by
  set y : ℝ := 1 - x
  have hy2 : 2 ^ α ≤ y := by linarith
  have hy : 0 < y := lt_of_lt_of_le (by positivity) hy2
  set s₁ : ℝ := min (1 : ℝ) (1 / (y + 1))
  have hs₁_pos : 0 < s₁ := lt_min one_pos (by positivity)
  have hs₁_bound : y ≤ (1 + s₁) ^ α / s₁ := by
    have hpow : 1 ≤ (1 + s₁) ^ α := Real.one_le_rpow (by linarith) hα.le
    have hdiv : y + 1 ≤ 1 / s₁ := by
      rw [le_div_iff₀ hs₁_pos]
      calc (y + 1) * s₁ ≤ (y + 1) * (1 / (y + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = 1 := by rw [one_div, mul_inv_cancel₀ (by positivity)]
    calc y ≤ y + 1 := by linarith
      _ ≤ 1 / s₁ := hdiv
      _ ≤ (1 + s₁) ^ α / s₁ := div_le_div_of_nonneg_right hpow hs₁_pos.le
  have hcont : ContinuousOn (fun s : ℝ ↦ (1 + s) ^ α / s) (Set.Icc s₁ 1) :=
    ContinuousOn.div ((continuousOn_const.add continuousOn_id).rpow_const fun _ _ ↦ Or.inr hα.le)
      continuousOn_id fun _ hs ↦ (hs₁_pos.trans_le hs.1).ne'
  have hat1 : (1 + (1 : ℝ)) ^ α / 1 = 2 ^ α := by norm_num
  obtain ⟨s, hs, hs_eq⟩ :=
    intermediate_value_Icc' (min_le_left (1 : ℝ) (1 / (y + 1))) hcont ⟨hat1 ▸ hy2, hs₁_bound⟩
  exact ⟨s, ⟨hs₁_pos.trans_le hs.1, hs.2⟩, hs_eq⟩

private noncomputable def radialSlope (α θ ψ : ℝ) : ℝ :=
  (Real.sin (θ - α * ψ)) ^ α * (Real.sin (θ + (1 - α) * ψ)) ^ (1 - α) / Real.sin ψ

private lemma sin_le_sin_of_Ioo_pi {ψ u : ℝ} (hψ : ψ ∈ Set.Ioo 0 (Real.pi / 2))
    (hu : u ∈ Set.Ioo 0 Real.pi) (hsin : Real.sin ψ ≤ Real.sin u) :
    ψ ≤ Real.pi - u := by
  rcases le_or_gt u (Real.pi / 2) with hu_le | hu_gt
  · have hle : ψ ≤ u := by
      by_contra hlt; push Not at hlt
      exact hsin.not_gt (Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos, hu.1], hu_le.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos, hψ.1], hψ.2.le⟩ hlt)
    linarith
  · rw [← Real.sin_pi_sub u] at hsin
    by_contra hlt; push Not at hlt
    exact hsin.not_gt (Real.strictMonoOn_sin
      ⟨by linarith [hu.2, Real.pi_pos], by linarith⟩
      ⟨by linarith [hψ.1, Real.pi_pos], hψ.2.le⟩ hlt)

private lemma sin_le_sin_of_le_pi_sub {ψ u : ℝ} (hψ : 0 ≤ ψ) (hψu : ψ ≤ u)
    (hpi : ψ ≤ Real.pi - u) :
    Real.sin ψ ≤ Real.sin u := by
  rcases le_or_gt u (Real.pi / 2) with hu_le | hu_gt
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu_le hψu
  · rw [← Real.sin_pi_sub u]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) hpi

private lemma radialSlope_bounds {α θ ψ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hθ₀ : α * Real.pi / 2 < θ) (hψ : ψ ∈ Set.Ioc 0 ((Real.pi - θ) / (2 - α))) :
    0 < ψ ∧ ψ < Real.pi / 2 ∧
      0 < θ - α * ψ ∧ θ - α * ψ < Real.pi ∧
      0 < θ + (1 - α) * ψ ∧ θ + (1 - α) * ψ < Real.pi := by
  have h2α : 0 < 2 - α := by linarith
  have hψ_lt_pi2 : ψ < Real.pi / 2 := by
    calc ψ ≤ (Real.pi - θ) / (2 - α) := hψ.2
      _ < (Real.pi - α * Real.pi / 2) / (2 - α) := div_lt_div_of_pos_right (by linarith) h2α
      _ = Real.pi / 2 := by field_simp [h2α.ne']
  have hψ_lt_div : ψ < θ / α :=
    hψ.2.trans_lt ((div_lt_div_iff₀ h2α hα₀).mpr (by nlinarith))
  have ht_pos : 0 < θ - α * ψ := sub_pos.mpr (by rwa [← lt_div_iff₀' hα₀])
  have hu_lt : θ + (1 - α) * ψ < Real.pi := by
    have h2 : θ + (2 - α) * ψ ≤ Real.pi := by
      have := mul_le_mul_of_nonneg_left hψ.2 h2α.le
      rw [mul_div_cancel₀ _ h2α.ne'] at this; linarith
    linarith [hψ.1]
  exact ⟨hψ.1, hψ_lt_pi2, ht_pos, by nlinarith [hψ.1], by nlinarith [hψ.1], hu_lt⟩

private lemma radialSlope_deriv_identity {α θ ψ : ℝ}
    (hsin_t : Real.sin (θ - α * ψ) ≠ 0) (hsin_u : Real.sin (θ + (1 - α) * ψ) ≠ 0)
    (hsin_ψ : Real.sin ψ ≠ 0) :
    -(α * (α * (Real.cos (θ - α * ψ) / Real.sin (θ - α * ψ)))) +
        (1 - α) * ((1 - α) * (Real.cos (θ + (1 - α) * ψ) / Real.sin (θ + (1 - α) * ψ))) -
        Real.cos ψ / Real.sin ψ =
      -(1 - α) ^ 2 * (Real.sin (θ - α * ψ) / (Real.sin (θ + (1 - α) * ψ) * Real.sin ψ)) -
        α ^ 2 * (Real.sin (θ + (1 - α) * ψ) / (Real.sin (θ - α * ψ) * Real.sin ψ)) -
        2 * α * (1 - α) * (Real.cos ψ / Real.sin ψ) := by
  have hst : Real.sin (θ - α * ψ) =
      Real.sin (θ + (1 - α) * ψ) * Real.cos ψ - Real.cos (θ + (1 - α) * ψ) * Real.sin ψ := by
    rw [show θ - α * ψ = (θ + (1 - α) * ψ) - ψ by ring, Real.sin_sub]
  have hsu : Real.sin (θ + (1 - α) * ψ) =
      Real.sin (θ - α * ψ) * Real.cos ψ + Real.cos (θ - α * ψ) * Real.sin ψ := by
    rw [show θ + (1 - α) * ψ = (θ - α * ψ) + ψ by ring, Real.sin_add]
  have h1 : Real.sin (θ - α * ψ) / (Real.sin (θ + (1 - α) * ψ) * Real.sin ψ) =
      Real.cos ψ / Real.sin ψ - Real.cos (θ + (1 - α) * ψ) / Real.sin (θ + (1 - α) * ψ) := by
    rw [hst]; field_simp
  have h2 : Real.sin (θ + (1 - α) * ψ) / (Real.sin (θ - α * ψ) * Real.sin ψ) =
      Real.cos ψ / Real.sin ψ + Real.cos (θ - α * ψ) / Real.sin (θ - α * ψ) := by
    rw [hsu]; field_simp
  rw [h1, h2]; ring

private lemma radialSlope_antitoneOn {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hθ₀ : α * Real.pi / 2 < θ) :
    AntitoneOn (radialSlope α θ) (Set.Ioc 0 ((Real.pi - θ) / (2 - α))) := by
  set ψ_max := (Real.pi - θ) / (2 - α)
  let L : ℝ → ℝ := fun ψ ↦
    α * Real.log (Real.sin (θ - α * ψ)) +
      (1 - α) * Real.log (Real.sin (θ + (1 - α) * ψ)) - Real.log (Real.sin ψ)
  let L' : ℝ → ℝ := fun ψ ↦
    -(α * (α * (Real.cos (θ - α * ψ) / Real.sin (θ - α * ψ)))) +
      (1 - α) * ((1 - α) * (Real.cos (θ + (1 - α) * ψ) / Real.sin (θ + (1 - α) * ψ))) -
      Real.cos ψ / Real.sin ψ
  have hpos : ∀ ψ ∈ Set.Ioc 0 ψ_max,
      0 < Real.sin (θ - α * ψ) ∧ 0 < Real.sin (θ + (1 - α) * ψ) ∧
        0 < Real.sin ψ ∧ 0 < Real.cos ψ := by
    intro ψ hψ
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := radialSlope_bounds hα₀ hα₁ hθ₀ hψ
    exact ⟨Real.sin_pos_of_pos_of_lt_pi h3 h4, Real.sin_pos_of_pos_of_lt_pi h5 h6,
      Real.sin_pos_of_pos_of_lt_pi h1 (h2.trans (by linarith [Real.pi_pos])),
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩⟩
  have hL_cont : ContinuousOn L (Set.Ioc 0 ψ_max) :=
    ((continuousOn_const.mul ((Real.continuous_sin.comp
      (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn.log
      fun ψ hψ ↦ (hpos ψ hψ).1.ne')).add
      (continuousOn_const.mul ((Real.continuous_sin.comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn.log
      fun ψ hψ ↦ (hpos ψ hψ).2.1.ne'))).sub
      (Real.continuous_sin.continuousOn.log fun ψ hψ ↦ (hpos ψ hψ).2.2.1.ne')
  have hL_anti : AntitoneOn L (Set.Ioc 0 ψ_max) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := L') (convex_Ioc 0 ψ_max) hL_cont ?_ ?_
    · intro ψ hψ
      rw [interior_Ioc] at hψ
      obtain ⟨hst, hsu, hsψ, _⟩ := hpos ψ ⟨hψ.1, hψ.2.le⟩
      have hd1 : HasDerivAt (fun x ↦ θ - α * x) (-α) ψ := by
        simpa using ((hasDerivAt_id ψ).const_mul α).const_sub θ
      have hd2 : HasDerivAt (fun x ↦ θ + (1 - α) * x) (1 - α) ψ := by
        simpa using ((hasDerivAt_id ψ).const_mul (1 - α)).const_add θ
      have hderiv : HasDerivAt L (L' ψ) ψ := by
        have h1 := ((hd1.sin).log hst.ne').const_mul α
        have h2 := ((hd2.sin).log hsu.ne').const_mul (1 - α)
        have h3 := (Real.hasDerivAt_sin ψ).log hsψ.ne'
        convert (h1.add h2).sub h3 using 1
        dsimp [L']; ring
      exact hderiv.hasDerivWithinAt
    · intro ψ hψ
      rw [interior_Ioc] at hψ
      obtain ⟨hst, hsu, hsψ, hcψ⟩ := hpos ψ ⟨hψ.1, hψ.2.le⟩
      dsimp [L']
      rw [radialSlope_deriv_identity hst.ne' hsu.ne' hsψ.ne']
      have ht1 : 0 ≤ (1 - α) ^ 2 * (Real.sin (θ - α * ψ) /
          (Real.sin (θ + (1 - α) * ψ) * Real.sin ψ)) := by positivity
      have ht2 : 0 ≤ α ^ 2 * (Real.sin (θ + (1 - α) * ψ) /
          (Real.sin (θ - α * ψ) * Real.sin ψ)) := by positivity
      have ht3 : 0 ≤ 2 * α * (1 - α) * (Real.cos ψ / Real.sin ψ) := by
        have : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
        positivity
      linarith
  intro x hx y hy hxy
  have hexp_eq : ∀ ψ ∈ Set.Ioc 0 ψ_max, radialSlope α θ ψ = Real.exp (L ψ) := by
    intro ψ hψ
    obtain ⟨hst, hsu, hsψ, _⟩ := hpos ψ hψ
    have hA : Real.sin (θ - α * ψ) ^ α = Real.exp (α * Real.log (Real.sin (θ - α * ψ))) := by
      rw [Real.rpow_def_of_pos hst, mul_comm]
    have hB : Real.sin (θ + (1 - α) * ψ) ^ (1 - α) =
        Real.exp ((1 - α) * Real.log (Real.sin (θ + (1 - α) * ψ))) := by
      rw [Real.rpow_def_of_pos hsu, mul_comm]
    rw [radialSlope, hA, hB, ← Real.exp_add, ← Real.exp_log hsψ, ← Real.exp_sub]
  rw [hexp_eq x hx, hexp_eq y hy]
  exact Real.exp_le_exp.mpr (hL_anti hx hy hxy)

private lemma radialSlope_at_max {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hθ₀ : α * Real.pi / 2 < θ) (hθ₁ : θ < Real.pi) :
    radialSlope α θ ((Real.pi - θ) / (2 - α)) =
      2 ^ α * (Real.cos ((Real.pi - θ) / (2 - α))) ^ α := by
  set ψ := (Real.pi - θ) / (2 - α)
  have h2α : 0 < 2 - α := by linarith
  have hψ_pos : 0 < ψ := div_pos (sub_pos.mpr hθ₁) h2α
  obtain ⟨_, hψ_lt, _, _, _, _⟩ := radialSlope_bounds hα₀ hα₁ hθ₀ ⟨hψ_pos, le_rfl⟩
  have hsin_ψ : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ_pos (hψ_lt.trans (by linarith))
  have hcos_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ_lt⟩
  rw [radialSlope, show θ - α * ψ = Real.pi - 2 * ψ by dsimp [ψ]; field_simp [h2α.ne']; ring,
    show θ + (1 - α) * ψ = Real.pi - ψ by dsimp [ψ]; field_simp [h2α.ne']; ring,
    Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_two_mul,
    mul_assoc 2, Real.mul_rpow (by norm_num) (mul_pos hsin_ψ hcos_pos).le,
    Real.mul_rpow hsin_ψ.le hcos_pos.le]
  calc (2 ^ α * ((Real.sin ψ) ^ α * (Real.cos ψ) ^ α)) * (Real.sin ψ) ^ (1 - α) / Real.sin ψ
      = 2 ^ α * (Real.cos ψ) ^ α *
          (((Real.sin ψ) ^ α * (Real.sin ψ) ^ (1 - α)) / Real.sin ψ) := by ring
    _ = 2 ^ α * (Real.cos ψ) ^ α := by
        rw [← Real.rpow_add hsin_ψ, add_sub_cancel, Real.rpow_one, div_self hsin_ψ.ne', mul_one]

private lemma exists_small_radialSlope_ge {α θ R ψ_hi : ℝ} (hα₁ : α ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi) (hψ_hi : 0 < ψ_hi) :
    ∃ ψ₁ ∈ Set.Ioo 0 ψ_hi, R ≤ radialSlope α θ ψ₁ := by
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ hθ₁
  let num : ℝ → ℝ := fun ψ ↦
    (Real.sin (θ - α * ψ)) ^ α * (Real.sin (θ + (1 - α) * ψ)) ^ (1 - α)
  have hnum0 : num 0 = Real.sin θ := by
    simp only [num, mul_zero, sub_zero, add_zero, ← Real.rpow_add hsinθ, add_sub_cancel,
      Real.rpow_one]
  have hcont : ContinuousAt num 0 :=
    (ContinuousAt.rpow_const (by fun_prop) (Or.inl (by simpa using hsinθ.ne'))).mul
      (ContinuousAt.rpow_const (by fun_prop) (Or.inr (sub_nonneg.mpr hα₁)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (Real.sin θ / 2) (by positivity)
  set M : ℝ := max R 1
  have hM : 0 < M := lt_max_of_lt_right one_pos
  set ψ₁ : ℝ := min (ψ_hi / 2) (min (δ / 2) (min (Real.pi / 2) (Real.sin θ / (4 * M))))
  have hψ₁_pos : 0 < ψ₁ :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hψ₁_lt_δ : dist ψ₁ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hψ₁_pos]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ_pos)
  have hnum_ge : Real.sin θ / 2 ≤ num ψ₁ := by
    have hdist : |num ψ₁ - num 0| < Real.sin θ / 2 := by simpa [Real.dist_eq] using hδ hψ₁_lt_δ
    rw [hnum0] at hdist; linarith [(abs_lt.mp hdist).1]
  have hψ₁_le_pi2 : ψ₁ ≤ Real.pi / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsin_ψ₁_pos : 0 < Real.sin ψ₁ :=
    Real.sin_pos_of_pos_of_lt_pi hψ₁_pos (hψ₁_le_pi2.trans_lt (by linarith [Real.pi_pos]))
  have hψ₁_le_bound : ψ₁ ≤ Real.sin θ / (4 * M) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ψ₁, ⟨hψ₁_pos, (min_le_left _ _).trans_lt (half_lt_self hψ_hi)⟩, ?_⟩
  rw [radialSlope]
  calc R ≤ M := le_max_left _ _
    _ ≤ 2 * M := by linarith
    _ = (Real.sin θ / 2) / (Real.sin θ / (4 * M)) := by field_simp [hsinθ.ne', hM.ne']; norm_num
    _ ≤ (Real.sin θ / 2) / ψ₁ := div_le_div_of_nonneg_left (by positivity) hψ₁_pos hψ₁_le_bound
    _ ≤ (Real.sin θ / 2) / Real.sin ψ₁ :=
        div_le_div_of_nonneg_left (by positivity) hsin_ψ₁_pos (Real.sin_le hψ₁_pos.le)
    _ ≤ num ψ₁ / Real.sin ψ₁ := div_le_div_of_nonneg_right hnum_ge hsin_ψ₁_pos.le

private lemma root_of_radialSlope_eq {α ψ : ℝ} {μ : ℂ} (hα₁ : α ≤ 1)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2)
    (ht₀ : 0 < Real.pi + (1 - μ).arg - α * ψ)
    (hu₁ : Real.pi + (1 - μ).arg + (1 - α) * ψ < Real.pi)
    (hψ_max : ψ ≤ (Real.pi - (Real.pi + (1 - μ).arg)) / (2 - α))
    (hρ : radialSlope α (Real.pi + (1 - μ).arg) ψ = ‖1 - μ‖) :
    ∃ w : ℂ, ‖w‖ ≤ 1 ∧ (1 - w) ^ (α : ℂ) - w * (μ - 1) = 0 := by
  set θ := Real.pi + (1 - μ).arg
  set t := θ - α * ψ
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht₀ (by dsimp [t]; nlinarith)
  have hsin_u : 0 < Real.sin (t + ψ) := by
    rw [show t + ψ = θ + (1 - α) * ψ by dsimp [t]; ring]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Complex.neg_pi_lt_arg (1 - μ)]) hu₁
  have hsin_ψ : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ₀ (hψ₁.trans (by linarith))
  set r := Real.sin ψ / Real.sin (t + ψ)
  have hr_pos : 0 < r := div_pos hsin_ψ hsin_u
  have hr_le : r ≤ 1 := by
    rw [div_le_one hsin_u]
    have h2 : (2 - α) * ψ ≤ Real.pi - θ := (le_div_iff₀' (by linarith : 0 < 2 - α)).mp hψ_max
    exact sin_le_sin_of_le_pi_sub hψ₀.le (by dsimp [t]; linarith) (by dsimp [t]; linarith)
  set w : ℂ := (r : ℂ) * Complex.exp (-((t : ℂ) * Complex.I))
  have hnorm_w : ‖w‖ ≤ 1 := by
    have hexp : ‖Complex.exp (-((t : ℂ) * Complex.I))‖ = 1 := by
      rw [show -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-t)
    rw [norm_mul, Complex.norm_of_nonneg hr_pos.le, hexp, mul_one]; exact hr_le
  have h1w : 1 - w = ((Real.sin t / Real.sin (t + ψ) : ℝ) : ℂ) *
      Complex.exp ((ψ : ℂ) * Complex.I) := by
    have hexp_neg : Complex.exp (-((t : ℂ) * Complex.I)) =
        (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
      rw [show -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp [w, r]; rw [hexp_neg]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, zero_mul]
      have hsin_eq : Real.sin (t + ψ) - Real.sin ψ * Real.cos t = Real.sin t * Real.cos ψ := by
        rw [Real.sin_add]; ring
      field_simp [hsin_u.ne']; linarith [hsin_eq]
    · simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, add_zero, zero_mul]
      field_simp [hsin_u.ne']; ring
  have h1w_cpow : (1 - w) ^ (α : ℂ) =
      (((Real.sin t / Real.sin (t + ψ)) ^ α : ℝ) : ℂ) *
        Complex.exp (((α * ψ : ℝ) : ℂ) * Complex.I) := by
    have hq_pos : 0 < Real.sin t / Real.sin (t + ψ) := div_pos hsin_t hsin_u
    have hψ_mem : ψ ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos], hψ₁.le.trans (by linarith [Real.pi_pos])⟩
    have hnorm : ‖1 - w‖ = Real.sin t / Real.sin (t + ψ) := by
      rw [h1w, norm_mul, Complex.norm_of_nonneg hq_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have harg : (1 - w).arg = ψ := by
      rw [h1w, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
        Complex.arg_mul_cos_add_sin_mul_I hq_pos hψ_mem
    rw [Complex.cpow_ofReal, hnorm, harg, mul_comm ψ α, Complex.exp_mul_I]; push_cast; rfl
  have hμ_sub : μ - 1 = (‖1 - μ‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (1 - μ)
    rw [show (θ : ℂ) * Complex.I = (1 - μ).arg * Complex.I + Real.pi * Complex.I by
      dsimp [θ]; push_cast; ring, Complex.exp_add_pi_mul_I, mul_neg, h1]
    ring
  refine ⟨w, hnorm_w, ?_⟩
  rw [h1w_cpow, hμ_sub, sub_eq_zero]
  dsimp [w]
  rw [mul_assoc (r : ℂ), mul_left_comm (Complex.exp (-((t : ℂ) * Complex.I))),
    ← Complex.exp_add, show -((t : ℂ) * Complex.I) + (θ : ℂ) * Complex.I =
      (((α * ψ : ℝ) : ℂ) * Complex.I) by dsimp [t]; push_cast; ring,
    ← mul_assoc (r : ℂ), ← Complex.ofReal_mul]
  have hrR : r * ‖1 - μ‖ = (Real.sin t / Real.sin (t + ψ)) ^ α := by
    rw [← hρ]
    dsimp [r, radialSlope]
    rw [show θ + (1 - α) * ψ = t + ψ by dsimp [t]; ring, Real.div_rpow hsin_t.le hsin_u.le]
    have hsin_pow : (Real.sin (t + ψ)) ^ (1 - α) / Real.sin (t + ψ) =
        ((Real.sin (t + ψ)) ^ α)⁻¹ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hsin_u,
        ← Real.rpow_neg hsin_u.le, show 1 - α + -1 = -α by ring]
    calc (Real.sin ψ / Real.sin (t + ψ)) *
          ((Real.sin t) ^ α * (Real.sin (t + ψ)) ^ (1 - α) / Real.sin ψ)
        = (Real.sin t) ^ α * ((Real.sin (t + ψ)) ^ (1 - α) / Real.sin (t + ψ)) := by
            field_simp [hsin_ψ.ne', hsin_u.ne']
      _ = (Real.sin t) ^ α / (Real.sin (t + ψ)) ^ α := by rw [hsin_pow, div_eq_mul_inv]
  rw [hrR]

private lemma notMem_of_root_im_neg {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {μ w : ℂ}
    (hw_norm : ‖w‖ ≤ 1) (hw_im : w.im < 0) (hroot : (1 - w) ^ (α : ℂ) - w * (μ - 1) = 0) :
    μ ∉ fractionalStabilityRegion α := by
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_im
  set r : ℝ := ‖w‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hw_ne
  set t : ℝ := -w.arg
  have ht_pos : 0 < t := neg_pos.mpr (Complex.arg_neg_iff.mpr hw_im)
  have ht_lt : t < Real.pi := by linarith [Complex.neg_pi_lt_arg w]
  have hw_eq : w = (r : ℂ) * Complex.exp (-((t : ℂ) * Complex.I)) := by
    have h := (Complex.norm_mul_exp_arg_mul_I w).symm
    rwa [show (w.arg : ℂ) * Complex.I = -((t : ℂ) * Complex.I) by dsimp [t]; push_cast; ring] at h
  have h1w_re : 0 < (1 - w).re := by
    have hsq : w.re ^ 2 < ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_pos_of_neg hw_im]
    have hre_abs : |w.re| < ‖w‖ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg w)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    simpa [Complex.sub_re] using (by linarith [(abs_lt.mp hre_abs).2] : 0 < 1 - w.re)
  have h1w_im : 0 < (1 - w).im := by simpa [Complex.sub_im] using hw_im
  set ψ : ℝ := (1 - w).arg
  have hψ_pos : 0 < ψ := (Complex.arg_nonneg_iff.mpr h1w_im.le).lt_of_ne' fun h0 ↦
    h1w_im.ne' (Complex.arg_eq_zero_iff.mp h0).2
  have hψ_lt : ψ < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1w_re))).2
  have hexp_t_sub : Complex.exp ((t : ℂ) * Complex.I) - (r : ℂ) =
      (‖1 - w‖ : ℂ) * Complex.exp (((t + ψ : ℝ) : ℂ) * Complex.I) := by
    have hmul := congrArg (Complex.exp ((t : ℂ) * Complex.I) * ·)
      (Complex.norm_mul_exp_arg_mul_I (1 - w)).symm
    conv_lhs at hmul =>
      rw [mul_sub, mul_one, hw_eq, mul_left_comm (Complex.exp ((t : ℂ) * Complex.I)),
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    rw [hmul, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt
  have hsin_u_eq : Real.sin t = ‖1 - w‖ * Real.sin (t + ψ) := by
    simpa [← Complex.ofReal_add, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re] using
      congrArg Complex.im hexp_t_sub
  have hnorm_1w : 0 < ‖1 - w‖ := norm_pos_iff.mpr fun h ↦ h1w_im.ne' (congrArg Complex.im h)
  have hsin_u : 0 < Real.sin (t + ψ) := by nlinarith
  have hu_lt : t + ψ < Real.pi := by
    by_contra hle; push Not at hle
    have hnonpos : Real.sin (t + ψ) ≤ 0 := by
      rw [← neg_nonneg, ← Real.sin_sub_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle) (by linarith [Real.pi_pos])
    exact hsin_u.not_ge hnonpos
  have hr_sin : r * Real.sin (t + ψ) = Real.sin ψ := by
    have him := congrArg Complex.im
      (congrArg (Complex.exp (-(((t + ψ : ℝ) : ℂ) * Complex.I)) * ·) hexp_t_sub)
    have hlhs : (Complex.exp (-(((t + ψ : ℝ) : ℂ) * Complex.I)) *
        (Complex.exp ((t : ℂ) * Complex.I) - (r : ℂ))).im = -Real.sin ψ + r * Real.sin (t + ψ) := by
      rw [mul_sub, ← Complex.exp_add, show -(((t + ψ : ℝ) : ℂ) * Complex.I) + (t : ℂ) * Complex.I =
          ((-ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show -(((t + ψ : ℝ) : ℂ) * Complex.I) = ((-(t + ψ) : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
      simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Real.sin_neg]
      ring
    have hrhs : (Complex.exp (-(((t + ψ : ℝ) : ℂ) * Complex.I)) *
        ((‖1 - w‖ : ℂ) * Complex.exp (((t + ψ : ℝ) : ℂ) * Complex.I))).im = 0 := by
      rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one,
        Complex.ofReal_im]
    linarith
  set θ : ℝ := t + α * ψ
  have hθ_lt : θ < Real.pi := (by nlinarith : t + α * ψ ≤ t + ψ).trans_lt hu_lt
  have hρ_eq : r⁻¹ * ‖1 - w‖ ^ α = radialSlope α θ ψ := by
    rw [radialSlope, show θ - α * ψ = t by dsimp [θ]; ring,
      show θ + (1 - α) * ψ = t + ψ by dsimp [θ]; ring,
      eq_div_of_mul_eq hsin_u.ne' hr_sin, eq_div_of_mul_eq hsin_u.ne' hsin_u_eq.symm, inv_div,
      Real.div_rpow hsin_t.le hsin_u.le]
    have h1 : Real.sin (t + ψ) / (Real.sin (t + ψ)) ^ α = (Real.sin (t + ψ)) ^ (1 - α) := by
      rw [Real.rpow_sub hsin_u, Real.rpow_one]
    calc (Real.sin (t + ψ) / Real.sin ψ) * ((Real.sin t) ^ α / (Real.sin (t + ψ)) ^ α)
        = (Real.sin t) ^ α * (Real.sin (t + ψ) / (Real.sin (t + ψ)) ^ α) / Real.sin ψ := by ring
      _ = (Real.sin t) ^ α * (Real.sin (t + ψ)) ^ (1 - α) / Real.sin ψ := by rw [h1]
  have h1μ_pol : 1 - μ = ((radialSlope α θ ψ : ℝ) : ℂ) *
      Complex.exp (((θ - Real.pi : ℝ) : ℂ) * Complex.I) := by
    have hμ1 : μ - 1 = w⁻¹ * (1 - w) ^ (α : ℂ) := by
      rw [eq_of_sub_eq_zero hroot, ← mul_assoc, inv_mul_cancel₀ hw_ne, one_mul]
    have hwinv : w⁻¹ = ((r⁻¹ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      rw [hw_eq, mul_inv, Complex.exp_neg, inv_inv, Complex.ofReal_inv, mul_comm]
    have h1w_cpow : (1 - w) ^ (α : ℂ) = ((‖1 - w‖ ^ α : ℝ) : ℂ) *
        Complex.exp (((α * ψ : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.cpow_ofReal, mul_comm ψ α, Complex.exp_mul_I]; push_cast; rfl
    rw [show 1 - μ = -(w⁻¹ * (1 - w) ^ (α : ℂ)) by rw [← hμ1]; ring, hwinv, h1w_cpow,
      mul_assoc ((r⁻¹ : ℝ) : ℂ), mul_left_comm (Complex.exp ((t : ℂ) * Complex.I)),
      ← mul_assoc ((r⁻¹ : ℝ) : ℂ), ← Complex.ofReal_mul, hρ_eq, ← Complex.exp_add,
      show (t : ℂ) * Complex.I + ((α * ψ : ℝ) : ℂ) * Complex.I =
        (((θ - Real.pi : ℝ) : ℂ) * Complex.I) + Real.pi * Complex.I by dsimp [θ]; push_cast; ring,
      Complex.exp_add_pi_mul_I, mul_neg, neg_neg]
  have hρ_pos : 0 < radialSlope α θ ψ := by
    rw [← hρ_eq]; exact mul_pos (inv_pos.mpr hr_pos) (Real.rpow_pos_of_pos hnorm_1w α)
  have hθ_mem : θ - Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [add_pos ht_pos (mul_pos hα₀ hψ_pos)], by linarith⟩
  have h1μ_arg : (1 - μ).arg = θ - Real.pi := by
    rw [h1μ_pol]
    convert Complex.arg_mul_cos_add_sin_mul_I hρ_pos hθ_mem using 2
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h1μ_norm : ‖1 - μ‖ = radialSlope α θ ψ := by
    rw [h1μ_pol, norm_mul, Complex.norm_of_nonneg hρ_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  intro hmem
  rcases hmem with ⟨_, harg_lt, hnorm_lt⟩
  have habs_arg : |(1 - μ).arg| = Real.pi - θ := by
    rw [h1μ_arg, abs_of_neg (sub_neg.mpr hθ_lt), neg_sub]
  by_cases hθ_le : θ ≤ α * Real.pi / 2
  · rw [habs_arg] at harg_lt; linarith
  · push Not at hθ_le
    set ψ_max := (Real.pi - θ) / (2 - α)
    have h2α : 0 < 2 - α := by linarith
    have hψ_le_max : ψ ≤ ψ_max := by
      have hsin_le : Real.sin ψ ≤ Real.sin (t + ψ) := by
        rw [← hr_sin]; exact mul_le_of_le_one_left hsin_u.le hw_norm
      have hpi_sub := sin_le_sin_of_Ioo_pi ⟨hψ_pos, hψ_lt⟩ ⟨add_pos ht_pos hψ_pos, hu_lt⟩ hsin_le
      exact (le_div_iff₀' h2α).mpr (by dsimp [θ] at hpi_sub ⊢; linarith)
    have hρ_ge : radialSlope α θ ψ_max ≤ radialSlope α θ ψ :=
      radialSlope_antitoneOn hα₀ hα₁ hθ_le ⟨hψ_pos, hψ_le_max⟩
        ⟨div_pos (sub_pos.mpr hθ_lt) h2α, le_rfl⟩ hψ_le_max
    rw [radialSlope_at_max hα₀ hα₁ hθ_le hθ_lt] at hρ_ge
    have hcos_eq : Real.cos ((1 - μ).arg / (2 - α)) = Real.cos ψ_max := by
      rw [h1μ_arg, show (θ - Real.pi) / (2 - α) = -ψ_max by dsimp [ψ_max]; ring, Real.cos_neg]
    rw [h1μ_norm, hcos_eq] at hnorm_lt
    exact hnorm_lt.not_ge hρ_ge

private lemma continuousOn_radialSlope {α θ a b : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hsin : ∀ ψ ∈ Set.Icc a b, 0 < Real.sin ψ) :
    ContinuousOn (radialSlope α θ) (Set.Icc a b) := by
  intro ψ hψ
  refine ContinuousWithinAt.div (ContinuousWithinAt.mul ?_ ?_)
    Real.continuous_sin.continuousWithinAt (hsin ψ hψ).ne'
  · refine ContinuousWithinAt.rpow_const ?_ (Or.inr hα₀.le); fun_prop
  · refine ContinuousWithinAt.rpow_const ?_ (Or.inr (sub_nonneg.mpr hα₁)); fun_prop

private lemma exists_root_of_notMem_im_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {μ : ℂ}
    (hμ_im : 0 < μ.im) (hμ : μ ∉ fractionalStabilityRegion α) :
    ∃ w : ℂ, ‖w‖ ≤ 1 ∧ (1 - w) ^ (α : ℂ) - w * (μ - 1) = 0 := by
  have h1μ_im : (1 - μ).im < 0 := by simp [hμ_im]
  have hR_pos : 0 < ‖1 - μ‖ := norm_pos_iff.mpr fun h ↦ h1μ_im.ne (congrArg Complex.im h)
  set θ : ℝ := Real.pi + (1 - μ).arg
  have harg_neg : (1 - μ).arg < 0 := Complex.arg_neg_iff.mpr h1μ_im
  have hθ_pos : 0 < θ := by linarith [Complex.neg_pi_lt_arg (1 - μ)]
  have hθ_lt : θ < Real.pi := by linarith
  by_cases hθ_le : θ ≤ α * Real.pi / 2
  · set ψ_hi : ℝ := θ / α
    have hψ_hi_pos : 0 < ψ_hi := div_pos hθ_pos hα₀
    have hψ_hi_le_pi2 : ψ_hi ≤ Real.pi / 2 := (div_le_iff₀ hα₀).mpr (by linarith)
    obtain ⟨ψ₁, hψ₁, hge⟩ :=
      exists_small_radialSlope_ge hα₁ hθ_pos hθ_lt (R := ‖1 - μ‖) hψ_hi_pos
    have hcont_hi : ContinuousAt (radialSlope α θ) ψ_hi := by
      have hsin_hi : 0 < Real.sin ψ_hi :=
        Real.sin_pos_of_pos_of_lt_pi hψ_hi_pos (hψ_hi_le_pi2.trans_lt (by linarith [Real.pi_pos]))
      refine ContinuousAt.div (ContinuousAt.mul
        (ContinuousAt.rpow_const (by fun_prop) (Or.inr hα₀.le))
        (ContinuousAt.rpow_const (by fun_prop) (Or.inr (sub_nonneg.mpr hα₁))))
        Real.continuous_sin.continuousAt hsin_hi.ne'
    have hat_hi : radialSlope α θ ψ_hi = 0 := by
      have hzero : θ - α * ψ_hi = 0 := by dsimp [ψ_hi]; field_simp [hα₀.ne']; ring
      simp [radialSlope, hzero, Real.zero_rpow hα₀.ne']
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_hi ‖1 - μ‖ hR_pos
    set ψ₂ : ℝ := max ψ₁ (ψ_hi - min (δ / 2) ((ψ_hi - ψ₁) / 2))
    have hψ₂_lt_hi : ψ₂ < ψ_hi :=
      max_lt hψ₁.2 (sub_lt_self _ (lt_min (by positivity) (half_pos (sub_pos.mpr hψ₁.2))))
    have hdist_ψ₂ : dist ψ₂ ψ_hi < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hψ₂_lt_hi), neg_sub]
      have hle : ψ_hi - ψ₂ ≤ min (δ / 2) ((ψ_hi - ψ₁) / 2) := by
        linarith [le_max_right ψ₁ (ψ_hi - min (δ / 2) ((ψ_hi - ψ₁) / 2))]
      exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    have hle_R : radialSlope α θ ψ₂ ≤ ‖1 - μ‖ := by
      have := hδ hdist_ψ₂; rw [hat_hi, Real.dist_eq, sub_zero] at this
      exact (abs_lt.mp this).2.le
    have hcont_Icc := continuousOn_radialSlope (θ := θ) (a := ψ₁) (b := ψ₂) hα₀ hα₁ fun ψ hψ ↦
      Real.sin_pos_of_pos_of_lt_pi (hψ₁.1.trans_le hψ.1)
        (((hψ.2.trans_lt hψ₂_lt_hi).le.trans hψ_hi_le_pi2).trans_lt (by linarith [Real.pi_pos]))
    obtain ⟨ψ, hψ, hρ⟩ := intermediate_value_Icc' (le_max_left _ _) hcont_Icc ⟨hle_R, hge⟩
    have hψ_lt_hi : ψ < ψ_hi := hψ.2.trans_lt hψ₂_lt_hi
    have ht₀ : 0 < θ - α * ψ := by
      have h1 : α * ψ < α * ψ_hi := mul_lt_mul_of_pos_left hψ_lt_hi hα₀
      have h2 : α * ψ_hi = θ := by dsimp [ψ_hi]; field_simp [hα₀.ne']
      linarith
    have hu₁ : θ + (1 - α) * ψ < Real.pi := by
      have : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
      calc θ + (1 - α) * ψ ≤ θ + (1 - α) * ψ_hi := by nlinarith
        _ = ψ_hi := by dsimp [ψ_hi]; field_simp [hα₀.ne']; ring
        _ ≤ Real.pi / 2 := hψ_hi_le_pi2
        _ < Real.pi := by linarith [Real.pi_pos]
    exact root_of_radialSlope_eq hα₁ (hψ₁.1.trans_le hψ.1)
      (hψ_lt_hi.trans_le hψ_hi_le_pi2) ht₀ hu₁
      (hψ_lt_hi.le.trans ((div_le_div_iff₀ hα₀ (by linarith : 0 < 2 - α)).mpr (by nlinarith))) hρ
  · push Not at hθ_le
    set ψ_max := (Real.pi - θ) / (2 - α)
    have h2α : 0 < 2 - α := by linarith
    obtain ⟨ψ₁, hψ₁, hge⟩ := exists_small_radialSlope_ge hα₁ hθ_pos hθ_lt (R := ‖1 - μ‖)
      (div_pos (sub_pos.mpr hθ_lt) h2α)
    have hle_R : radialSlope α θ ψ_max ≤ ‖1 - μ‖ := by
      rw [radialSlope_at_max hα₀ hα₁ hθ_le hθ_lt]
      rw [mem_fractionalStabilityRegion_iff] at hμ; push Not at hμ
      have hne : μ ≠ 1 := fun h ↦ by simp [h] at hμ_im
      have harg_lt : |(1 - μ).arg| < Real.pi * (1 - α / 2) := by rw [abs_of_neg harg_neg]; linarith
      rw [← show Real.cos ((1 - μ).arg / (2 - α)) = Real.cos ψ_max by
        rw [show (1 - μ).arg / (2 - α) = -ψ_max by dsimp [θ, ψ_max]; ring, Real.cos_neg]]
      exact hμ hne harg_lt
    have hcont_Icc := continuousOn_radialSlope (θ := θ) (a := ψ₁) (b := ψ_max) hα₀ hα₁ fun ψ hψ ↦
      let ⟨h1, h2, _⟩ := radialSlope_bounds hα₀ hα₁ hθ_le ⟨hψ₁.1.trans_le hψ.1, hψ.2⟩
      Real.sin_pos_of_pos_of_lt_pi h1 (h2.trans (by linarith))
    obtain ⟨ψ, hψ, hρ⟩ := intermediate_value_Icc' hψ₁.2.le hcont_Icc ⟨hle_R, hge⟩
    obtain ⟨h1, h2, h3, _, _, h6⟩ :=
      radialSlope_bounds hα₀ hα₁ hθ_le ⟨hψ₁.1.trans_le hψ.1, hψ.2⟩
    exact root_of_radialSlope_eq hα₁ h1 h2 h3 h6 hψ.2 hρ

private lemma root_conj_iff {α : ℝ} {μ w : ℂ} (hw : ‖w‖ ≤ 1) :
    (1 - starRingEnd ℂ w) ^ (α : ℂ) - starRingEnd ℂ w * (starRingEnd ℂ μ - 1) = 0 ↔
      (1 - w) ^ (α : ℂ) - w * (μ - 1) = 0 := by
  have h1w_re : 0 ≤ (1 - w).re := by
    have hre : w.re ≤ 1 := ((Complex.abs_re_le_norm w).trans hw).trans' (le_abs_self _)
    simpa [Complex.sub_re] using hre
  have h1w_arg : (1 - w).arg ≠ Real.pi := fun hpi ↦ by linarith [(Complex.arg_eq_pi_iff.mp hpi).1]
  have heq : (1 - starRingEnd ℂ w) ^ (α : ℂ) - starRingEnd ℂ w * (starRingEnd ℂ μ - 1) =
      starRingEnd ℂ ((1 - w) ^ (α : ℂ) - w * (μ - 1)) := by
    rw [show 1 - starRingEnd ℂ w = starRingEnd ℂ (1 - w) by rw [map_sub, map_one],
      Complex.conj_cpow _ _ h1w_arg, Complex.conj_ofReal, map_sub, map_mul, map_sub, map_one]
  rw [heq, map_eq_zero]

/-- **Fundamental root-location characterization (closed unit disc form)**: for $0 < \alpha \le 1$
and $\lambda \in \mathbb{C}$, we have $\lambda \in \Omega_\alpha$ if and only if
$(1 - w)^\alpha - w(\lambda - 1) \ne 0$ for every $w \in \mathbb{C}$ with $\|w\| \le 1$. -/
theorem mem_fractionalStabilityRegion_iff_forall_norm_le_one {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (μ : ℂ) :
    μ ∈ fractionalStabilityRegion α ↔
      ∀ w : ℂ, ‖w‖ ≤ 1 → (1 - w) ^ (α : ℂ) - w * (μ - 1) ≠ 0 := by
  constructor
  · intro hμ w hw_norm hroot
    by_cases hw0 : w = 0
    · rw [hw0, sub_zero, Complex.one_cpow, zero_mul, sub_zero] at hroot
      exact one_ne_zero hroot
    by_cases hw1 : w = 1
    · have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₀.ne'
      rw [hw1, sub_self, Complex.zero_cpow hαc, zero_sub, one_mul, neg_eq_zero,
        sub_eq_zero] at hroot
      exact one_notMem_fractionalStabilityRegion α (hroot ▸ hμ)
    rcases lt_trichotomy w.im 0 with hw_im | hw_im | hw_im
    · exact notMem_of_root_im_neg hα₀ hα₁ hw_norm hw_im hroot hμ
    · have hw_real : w = (w.re : ℂ) := Complex.ext rfl hw_im
      have hre_abs : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hw_norm
      have hw_re_ne0 : w.re ≠ 0 := fun h ↦ hw0 (Complex.ext h hw_im)
      have hw_re_ne1 : w.re ≠ 1 := fun h ↦ hw1 (Complex.ext h hw_im)
      have h1_sub_pos : 0 < 1 - w.re :=
        sub_pos.mpr (lt_of_le_of_ne (abs_le.mp hre_abs).2 hw_re_ne1)
      have hcpow : (1 - w) ^ (α : ℂ) = (((1 - w.re) ^ α : ℝ) : ℂ) := by
        conv_lhs => rw [hw_real, show (1 - (w.re : ℂ)) = ((1 - w.re : ℝ) : ℂ) by push_cast; rfl]
        rw [← Complex.ofReal_cpow h1_sub_pos.le]
      have hμ_eq : μ = ((1 + (1 - w.re) ^ α / w.re : ℝ) : ℂ) := by
        have heq := eq_of_sub_eq_zero hroot
        rw [hcpow] at heq
        have heq2 : (((1 - w.re) ^ α : ℝ) : ℂ) = (w.re : ℂ) * (μ - 1) := by
          conv_rhs => rw [← hw_real]
          exact heq
        apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hw_re_ne0)
        calc (w.re : ℂ) * μ = (w.re : ℂ) * (μ - 1) + (w.re : ℂ) := by ring
          _ = (((1 - w.re) ^ α : ℝ) : ℂ) + (w.re : ℂ) := by rw [← heq2]
          _ = (w.re : ℂ) * ((1 + (1 - w.re) ^ α / w.re : ℝ) : ℂ) := by
              push_cast; field_simp [hw_re_ne0]; ring
      rw [hμ_eq, ofReal_mem_fractionalStabilityRegion_iff hα₀ hα₁] at hμ
      rcases lt_or_gt_of_ne hw_re_ne0 with hr_neg | hr_pos
      · set s : ℝ := -w.re
        have hge : 2 ^ α ≤ (1 + s) ^ α / s := rpow_add_one_div_ge_two_rpow hα₁ (neg_pos.mpr hr_neg)
          (by linarith [(abs_le.mp hre_abs).1])
        have hval : 1 + (1 - w.re) ^ α / w.re = 1 - (1 + s) ^ α / s := by
          dsimp [s]; rw [sub_eq_add_neg (1 : ℝ) w.re]; ring
        rw [hval] at hμ
        linarith [hμ.1, hge]
      · have hpow_pos : 0 < (1 - w.re) ^ α / w.re :=
          div_pos (Real.rpow_pos_of_pos h1_sub_pos α) hr_pos
        linarith [hμ.2]
    · have hconj_mem : starRingEnd ℂ μ ∈ fractionalStabilityRegion α :=
        (conj_mem_fractionalStabilityRegion_iff α μ).mpr hμ
      have hconj_root := (root_conj_iff (α := α) hw_norm).mpr hroot
      exact notMem_of_root_im_neg hα₀ hα₁ (by simpa using hw_norm) (by simpa using hw_im)
        hconj_root hconj_mem
  · intro hall
    by_contra hμ
    rcases lt_trichotomy μ.im 0 with hμ_im | hμ_im | hμ_im
    · have hconj_notMem : starRingEnd ℂ μ ∉ fractionalStabilityRegion α := by
        rwa [conj_mem_fractionalStabilityRegion_iff]
      obtain ⟨w₀, hw₀_norm, hw₀_root⟩ :=
        exists_root_of_notMem_im_pos hα₀ hα₁ (by simpa using hμ_im) hconj_notMem
      have hw_root := (root_conj_iff (α := α) hw₀_norm).mpr hw₀_root
      rw [RingHomCompTriple.comp_apply] at hw_root
      exact hall (starRingEnd ℂ w₀) (by simpa using hw₀_norm) (by simpa using hw_root)
    · have hμ_real : μ = (μ.re : ℂ) := Complex.ext rfl hμ_im
      rw [hμ_real, ofReal_mem_fractionalStabilityRegion_iff hα₀ hα₁] at hμ
      by_cases hμ1 : μ.re = 1
      · have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₀.ne'
        refine hall 1 (by simp) ?_
        rw [hμ_real, hμ1, Complex.ofReal_one, sub_self, Complex.zero_cpow hαc, mul_zero, sub_zero]
      rcases le_or_gt μ.re (1 - 2 ^ α) with hx_le | hx_gt
      · obtain ⟨s, hs, hs_eq⟩ := exists_root_neg_real_of_le_one_sub hα₀ hx_le
        refine hall (-s : ℂ) (by simpa [abs_of_pos hs.1] using hs.2) ?_
        rw [show 1 - (-s : ℂ) = ((1 + s : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow (by linarith [hs.1]), hμ_real,
          show (((1 + s) ^ α : ℝ) : ℂ) - (-s : ℂ) * ((μ.re : ℂ) - 1) =
            ((((1 + s) ^ α - (-s) * (μ.re - 1) : ℝ)) : ℂ) by push_cast; ring,
          Complex.ofReal_eq_zero]
        have hmul := congrArg (s * ·) hs_eq
        rw [mul_div_cancel₀ _ hs.1.ne'] at hmul; linarith
      · have hx1 : 1 < μ.re := by
          by_contra hle; push Not at hle; exact hμ ⟨hx_gt, lt_of_le_of_ne hle hμ1⟩
        obtain ⟨r, hr, hr_eq⟩ := exists_root_pos_real_of_one_lt hα₀ hx1
        refine hall (r : ℂ) (by simpa [abs_of_pos hr.1] using hr.2.le) ?_
        rw [show 1 - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow (by linarith [hr.2]), hμ_real,
          show (((1 - r) ^ α : ℝ) : ℂ) - (r : ℂ) * ((μ.re : ℂ) - 1) =
            ((((1 - r) ^ α - r * (μ.re - 1) : ℝ)) : ℂ) by push_cast; ring,
          Complex.ofReal_eq_zero]
        have hmul := congrArg (r * ·) hr_eq
        rw [mul_div_cancel₀ _ hr.1.ne'] at hmul; linarith
    · obtain ⟨w, hw_norm, hw_root⟩ := exists_root_of_notMem_im_pos hα₀ hα₁ hμ_im hμ
      exact hall w hw_norm hw_root

/-- **Fundamental root-location characterization (exterior unit disc form)**: for $0 < \alpha \le 1$
and $\lambda \in \mathbb{C}$, we have $\lambda \in \Omega_\alpha$ if and only if
$z (1 - z^{-1})^\alpha \ne \lambda - 1$ for every $z \in \mathbb{C}$ with $\|z\| \ge 1$. -/
theorem mem_fractionalStabilityRegion_iff_forall_norm_ge_one {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (μ : ℂ) :
    μ ∈ fractionalStabilityRegion α ↔
      ∀ z : ℂ, 1 ≤ ‖z‖ → z * (1 - z⁻¹) ^ (α : ℂ) ≠ μ - 1 := by
  rw [mem_fractionalStabilityRegion_iff_forall_norm_le_one hα₀ hα₁]
  constructor
  · intro hall z hz heq
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)
    refine hall z⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz) ?_
    calc (1 - z⁻¹) ^ (α : ℂ) - z⁻¹ * (μ - 1)
        = z⁻¹ * (z * (1 - z⁻¹) ^ (α : ℂ) - (μ - 1)) := by
            rw [mul_sub z⁻¹ (z * (1 - z⁻¹) ^ (α : ℂ)) (μ - 1), ← mul_assoc z⁻¹ z,
              inv_mul_cancel₀ hz_ne, one_mul]
      _ = 0 := by rw [heq, sub_self, mul_zero]
  · intro hall w hw heq
    by_cases hw0 : w = 0
    · rw [hw0, sub_zero, Complex.one_cpow, zero_mul, sub_zero] at heq
      exact one_ne_zero heq
    refine hall w⁻¹ (by rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.mpr hw0)).mpr hw) ?_
    rw [inv_inv]
    apply mul_left_cancel₀ hw0
    calc w * (w⁻¹ * (1 - w) ^ (α : ℂ)) = (1 - w) ^ (α : ℂ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
      _ = w * (μ - 1) := eq_of_sub_eq_zero heq

end RootLocation

section Frontier

private lemma one_mem_closure_fractionalStabilityRegion {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    (1 : ℂ) ∈ closure (fractionalStabilityRegion α) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min (ε / 2) (2 ^ α / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨((1 - δ : ℝ) : ℂ), (ofReal_mem_fractionalStabilityRegion_iff hα₀ hα₁).mpr
    ⟨by linarith [min_le_right (ε / 2) (2 ^ α / 2)], by linarith⟩, ?_⟩
  rw [dist_eq_norm, show (1 : ℂ) - ((1 - δ : ℝ) : ℂ) = ((δ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg hδ.le]
  exact (min_le_left (ε / 2) (2 ^ α / 2)).trans_lt (half_lt_self hε)

private lemma arg_norm_one_sub_fractionalStabilityCurve {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) :
    (1 - fractionalStabilityCurve α t).arg = (t - Real.pi) * (1 - α / 2) ∧
      ‖1 - fractionalStabilityCurve α t‖ = 2 ^ α * (Real.sin (t / 2)) ^ α ∧
      Real.cos ((1 - fractionalStabilityCurve α t).arg / (2 - α)) = Real.sin (t / 2) := by
  have h2α : 0 < 2 - α := by linarith
  have h1β := one_sub_fractionalStabilityCurve_of_mem_Ioo (α := α) ht
  have hsin : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hrad : 0 < 2 ^ α * (Real.sin (t / 2)) ^ α := by positivity
  have hang_mem : (t - Real.pi) * (1 - α / 2) ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h1 : |t - Real.pi| < Real.pi := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : |(t - Real.pi) * (1 - α / 2)| < Real.pi * (1 - α / 2) := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - α / 2)]
      exact mul_lt_mul_of_pos_right h1 (by linarith)
    have h3 : Real.pi * (1 - α / 2) < Real.pi := by nlinarith [Real.pi_pos]
    have habs := abs_lt.mp (h2.trans h3)
    exact ⟨habs.1, habs.2.le⟩
  have harg : (1 - fractionalStabilityCurve α t).arg = (t - Real.pi) * (1 - α / 2) := by
    rw [h1β, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
      Complex.arg_mul_cos_add_sin_mul_I hrad hang_mem
  have hnorm : ‖1 - fractionalStabilityCurve α t‖ = 2 ^ α * (Real.sin (t / 2)) ^ α := by
    rw [h1β, norm_mul, Complex.norm_of_nonneg hrad.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcos : Real.cos ((1 - fractionalStabilityCurve α t).arg / (2 - α)) = Real.sin (t / 2) := by
    rw [harg, show (t - Real.pi) * (1 - α / 2) / (2 - α) = t / 2 - Real.pi / 2 by
      field_simp [h2α.ne'], ← Real.cos_neg, neg_sub, Real.cos_pi_div_two_sub]
  exact ⟨harg, hnorm, hcos⟩

private lemma ray_mem_fractionalStabilityRegion {α t s : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) (hs₀ : 0 < s) (hs₁ : s < 1) :
    1 - (s : ℂ) * (1 - fractionalStabilityCurve α t) ∈ fractionalStabilityRegion α := by
  obtain ⟨harg_val, hnorm_val, hcos_eq⟩ := arg_norm_one_sub_fractionalStabilityCurve hα₀ hα₁ ht
  have hsin : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hrad : 0 < 2 ^ α * (Real.sin (t / 2)) ^ α := by positivity
  have h1sub : 1 - (1 - (s : ℂ) * (1 - fractionalStabilityCurve α t)) =
      (s : ℂ) * (1 - fractionalStabilityCurve α t) := by ring
  have hne1 : 1 - (s : ℂ) * (1 - fractionalStabilityCurve α t) ≠ 1 := by
    intro h
    have hz : (s : ℂ) * (1 - fractionalStabilityCurve α t) = 0 := by
      have := congrArg (1 - ·) h; simpa only [sub_sub_cancel, sub_self] using this
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact hs₀.ne' (Complex.ofReal_eq_zero.mp h0)
    · rw [h0, norm_zero] at hnorm_val; exact hrad.ne' hnorm_val.symm
  refine ⟨hne1, ?_, ?_⟩
  · rw [h1sub, Complex.arg_real_mul _ hs₀, harg_val, abs_mul,
      abs_of_pos (by linarith : 0 < 1 - α / 2)]
    exact mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (by linarith)
  · rw [h1sub, norm_mul, Complex.norm_of_nonneg hs₀.le, hnorm_val,
      Complex.arg_real_mul _ hs₀, hcos_eq]
    exact mul_lt_of_lt_one_left hrad hs₁

/-- The topological frontier of `fractionalStabilityRegion α` equals the image of $[0, 2\pi]$
under `fractionalStabilityCurve α` for $0 < \alpha \le 1$. -/
theorem frontier_fractionalStabilityRegion_eq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    frontier (fractionalStabilityRegion α) =
      fractionalStabilityCurve α '' Set.Icc 0 (2 * Real.pi) := by
  rw [frontier, (isOpen_fractionalStabilityRegion α).interior_eq]
  have h2α : 0 < 2 - α := by linarith
  ext z
  simp only [Set.mem_sdiff, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨hz_cl, hz_not⟩
    by_cases hz1 : z = 1
    · exact ⟨0, ⟨le_rfl, (mul_pos two_pos Real.pi_pos).le⟩,
        (fractionalStabilityCurve_zero hα₀).trans hz1.symm⟩
    have hz1_ne : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    rw [mem_closure_iff_seq_limit] at hz_cl
    obtain ⟨u, hu_mem, hu_lim⟩ := hz_cl
    have hcont_abs : ContinuousAt (fun w : ℂ ↦ |Complex.arg (1 - w)|) z :=
      (continuousAt_abs_arg hz1_ne).comp (continuousAt_const.sub continuousAt_id)
    have harg_le : |Complex.arg (1 - z)| ≤ Real.pi * (1 - α / 2) :=
      le_of_tendsto (hcont_abs.tendsto.comp hu_lim)
        (Filter.Eventually.of_forall fun n ↦ (hu_mem n).2.1.le)
    have hcont_rhs : ContinuousAt
        (fun w : ℂ ↦ 2 ^ α * (Real.cos (|Complex.arg (1 - w)| / (2 - α))) ^ α) z :=
      ContinuousAt.mul continuousAt_const <| ContinuousAt.rpow_const
        (ContinuousAt.comp (g := Real.cos) Real.continuous_cos.continuousAt
          (hcont_abs.div_const (2 - α))) (Or.inr hα₀.le)
    have hlim_norm : Filter.Tendsto (fun n ↦ ‖1 - u n‖) Filter.atTop (nhds ‖1 - z‖) :=
      (continuous_norm.continuousAt.comp (continuousAt_const.sub continuousAt_id)).tendsto.comp
        hu_lim
    have hnorm_le : ‖1 - z‖ ≤ 2 ^ α * (Real.cos (Complex.arg (1 - z) / (2 - α))) ^ α := by
      rw [cos_arg_div_eq_abs]
      refine le_of_tendsto_of_tendsto hlim_norm (hcont_rhs.tendsto.comp hu_lim)
        (Filter.Eventually.of_forall fun n ↦ ?_)
      dsimp only [Function.comp_apply]; rw [← cos_arg_div_eq_abs]; exact (hu_mem n).2.2.le
    have harg_lt : |Complex.arg (1 - z)| < Real.pi * (1 - α / 2) := by
      refine lt_of_le_of_ne harg_le fun heq ↦ ?_
      have hdiv : |Complex.arg (1 - z)| / (2 - α) = Real.pi / 2 := by rw [heq]; field_simp [h2α.ne']
      have hcos0 : Real.cos (Complex.arg (1 - z) / (2 - α)) = 0 := by
        rw [cos_arg_div_eq_abs, hdiv, Real.cos_pi_div_two]
      rw [hcos0, Real.zero_rpow hα₀.ne', mul_zero] at hnorm_le
      exact hz1_ne (norm_le_zero_iff.mp hnorm_le)
    have hnorm_eq : ‖1 - z‖ = 2 ^ α * (Real.cos (Complex.arg (1 - z) / (2 - α))) ^ α :=
      le_antisymm hnorm_le (by by_contra hlt; push Not at hlt; exact hz_not ⟨hz1, harg_lt, hlt⟩)
    set t : ℝ := Real.pi + 2 * Complex.arg (1 - z) / (2 - α)
    have ht_mem : t ∈ Set.Ioo 0 (2 * Real.pi) := by
      have habs := abs_lt.mp harg_lt
      have h1 : -Real.pi < 2 * Complex.arg (1 - z) / (2 - α) := by rw [lt_div_iff₀ h2α]; linarith
      have h2 : 2 * Complex.arg (1 - z) / (2 - α) < Real.pi := by rw [div_lt_iff₀ h2α]; linarith
      exact ⟨by linarith, by linarith⟩
    refine ⟨t, ⟨ht_mem.1.le, ht_mem.2.le⟩, ?_⟩
    have h1β := one_sub_fractionalStabilityCurve_of_mem_Ioo (α := α) ht_mem
    have hang_eq : (t - Real.pi) * (1 - α / 2) = Complex.arg (1 - z) := by
      dsimp [t]; field_simp [h2α.ne']; ring
    have hsin_eq : Real.sin (t / 2) = Real.cos (Complex.arg (1 - z) / (2 - α)) := by
      rw [show t / 2 = Complex.arg (1 - z) / (2 - α) + Real.pi / 2 by dsimp [t]; ring,
        Real.sin_add_pi_div_two]
    rw [hang_eq, hsin_eq, ← hnorm_eq, Complex.norm_mul_exp_arg_mul_I] at h1β
    linear_combination -h1β
  · rintro ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [fractionalStabilityCurve_zero hα₀]
      exact ⟨one_mem_closure_fractionalStabilityRegion hα₀ hα₁,
        one_notMem_fractionalStabilityRegion α⟩
    rcases eq_or_lt_of_le ht.2 with rfl | ht2pi
    · rw [fractionalStabilityCurve_two_pi hα₀]
      exact ⟨one_mem_closure_fractionalStabilityRegion hα₀ hα₁,
        one_notMem_fractionalStabilityRegion α⟩
    obtain ⟨_, hnorm_val, hcos_eq⟩ :=
      arg_norm_one_sub_fractionalStabilityCurve hα₀ hα₁ ⟨ht0, ht2pi⟩
    refine ⟨?_, fun hmem ↦ ?_⟩
    · rw [mem_closure_iff_seq_limit]
      refine ⟨fun n : ℕ ↦ 1 - ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) *
          (1 - fractionalStabilityCurve α t), fun n ↦ ?_, ?_⟩
      · refine ray_mem_fractionalStabilityRegion hα₀ hα₁ ⟨ht0, ht2pi⟩ ?_
            (sub_lt_self 1 (by positivity))
        have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      · have hs_lim : Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2) : ℝ))
            Filter.atTop (nhds 1) := by
          have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2))
              Filter.atTop (nhds 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp
              (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by
              simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        have hc_lim : Filter.Tendsto (fun n : ℕ ↦ 1 - ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) *
            (1 - fractionalStabilityCurve α t)) Filter.atTop
            (nhds (1 - (1 : ℂ) * (1 - fractionalStabilityCurve α t))) :=
          tendsto_const_nhds.sub
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp hs_lim).mul tendsto_const_nhds)
        rwa [one_mul, sub_sub_cancel] at hc_lim
    · rw [mem_fractionalStabilityRegion_iff, hnorm_val, hcos_eq] at hmem
      exact lt_irrefl _ hmem.2.2

end Frontier

section Witnesses

/-- Concrete witness: $0 \in \Omega_{1/2}$. -/
theorem zero_mem_fractionalStabilityRegion_half : (0 : ℂ) ∈ fractionalStabilityRegion (1 / 2) := by
  have h1 : (1 : ℝ) < 2 ^ (1 / 2 : ℝ) := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul zero_le_two]; norm_num)
  simpa using (ofReal_mem_fractionalStabilityRegion_iff (α := 1 / 2) (x := 0) (by norm_num)
    (by norm_num)).mpr ⟨by linarith, by norm_num⟩

/-- Concrete witness: $-1 \notin \Omega_{1/2}$. -/
theorem neg_one_notMem_fractionalStabilityRegion_half :
    (-1 : ℂ) ∉ fractionalStabilityRegion (1 / 2) := by
  have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  intro hmem
  linarith [(ofReal_mem_fractionalStabilityRegion_iff (α := 1 / 2) (x := -1) (by norm_num)
    (by norm_num)).mp (by simpa using hmem)]

/-- Concrete off-real membership witness: $\mathrm{i} / 4 \in \Omega_{1/2}$. -/
theorem quarter_I_mem_fractionalStabilityRegion_half :
    (Complex.I / 4 : ℂ) ∈ fractionalStabilityRegion (1 / 2) := by
  set μ : ℂ := Complex.I / 4
  have hre1 : (1 - μ).re = 1 := by dsimp [μ]; norm_num
  have hne : μ ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h; dsimp [μ] at this; norm_num at this
  have harg_half : |(1 - μ).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
  have hnorm_lt : ‖1 - μ‖ < 11 / 10 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
    rw [norm_one_sub_sq]; dsimp [μ]; norm_num)
  have hcos_gt : (81 / 100 : ℝ) < Real.cos ((1 - μ).arg / (2 - 1 / 2)) := by
    have hcos_ge : Real.cos (1 - μ).arg ≤ Real.cos ((1 - μ).arg / (2 - 1 / 2)) := by
      rw [cos_arg_div_eq_abs, ← Real.cos_abs (1 - μ).arg]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg (abs_nonneg _) (by norm_num))
        (harg_half.le.trans (by linarith [Real.pi_pos]))
        (div_le_self (abs_nonneg _) (by norm_num))
    have hcos_val : (81 / 100 : ℝ) < Real.cos (1 - μ).arg := by
      rw [Complex.cos_arg (sub_ne_zero.mpr hne.symm), hre1]
      exact (by norm_num : (81 / 100 : ℝ) < 1 / (11 / 10)).trans (div_lt_div_of_pos_left
        (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)) hnorm_lt)
    exact hcos_val.trans_le hcos_ge
  have hrpow_cos : (8 / 10 : ℝ) < (Real.cos ((1 - μ).arg / (2 - 1 / 2))) ^ (1 / 2 : ℝ) := by
    have h1 : (8 / 10 : ℝ) < (81 / 100 : ℝ) ^ (1 / 2 : ℝ) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
        rw [← Real.rpow_natCast ((81 / 100 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num)
    exact h1.trans (Real.rpow_lt_rpow (by norm_num) hcos_gt (by norm_num))
  have hrpow_two : (7 / 5 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (by rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul zero_le_two]; norm_num)
  refine ⟨hne, harg_half.trans (by linarith [Real.pi_pos]), ?_⟩
  calc ‖1 - μ‖ < 11 / 10 := hnorm_lt
    _ < (7 / 5 : ℝ) * (8 / 10) := by norm_num
    _ < (2 : ℝ) ^ (1 / 2 : ℝ) * (Real.cos ((1 - μ).arg / (2 - 1 / 2))) ^ (1 / 2 : ℝ) :=
        mul_lt_mul hrpow_two hrpow_cos.le (by norm_num) (by positivity)

end Witnesses

end PaperLib.FractionalDifference
