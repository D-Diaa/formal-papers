module

public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Unilateral Laplace Integration by Parts and Parametric Spatial Differentiation

This module develops unilateral Laplace integration by parts for exponentially bounded functions on
$[0, \infty)$ and dominated parametric spatial differentiation under `PaleyWiener.oneSidedLaplace`
under standard Lean axioms:

1. **Unilateral Laplace integration by parts**: for $u \in C([0, \infty), \mathbb{C})$ that is
   differentiable on $(0, \infty)$ with measurable derivative $u'$ and exponential growth bound
   $\lVert u(t)\rVert, \lVert u'(t)\rVert \le M \mathrm{e}^{\sigma_0 t}$ on $(0, \infty)$,
   $(\mathcal{L} u')(s) = s (\mathcal{L} u)(s) - u(0)$ for all $\mathrm{Re}(s) > \sigma_0$
   (`PaleyWiener.oneSidedLaplace_deriv_eq`), specializing to
   $(\mathcal{L} u')(s) = s (\mathcal{L} u)(s)$ when $u(0) = 0$
   (`PaleyWiener.oneSidedLaplace_deriv_eq_of_zero`) and yielding the constant-function formula
   $(\mathcal{L} c)(s) = c / s$ for $\mathrm{Re}(s) > 0$ (`PaleyWiener.oneSidedLaplace_const`).
2. **Parametric spatial differentiation**: on an open spatial set $U \subseteq \mathbb{R}$,
   differentiating under `PaleyWiener.oneSidedLaplace` under uniform exponential growth bounds
   (`PaleyWiener.hasDerivAt_oneSidedLaplace_param`) and iterating to second spatial derivatives
   (`PaleyWiener.hasDerivAt_deriv_oneSidedLaplace_param`,
   `PaleyWiener.second_deriv_oneSidedLaplace_param`).
3. **Explicit evaluations and sharpness counterexamples**: explicit evaluations and spatial/time
   differentiation identities for $t \mapsto \mathrm{e}^{-t}$ and
   $(x, t) \mapsto \mathrm{e}^{-t} \sin x$ (`PaleyWiener.oneSidedLaplace_exp_neg`,
   `PaleyWiener.oneSidedLaplace_exp_neg_mul_sin`,
   `PaleyWiener.oneSidedLaplace_deriv_exp_neg_mul_sin`,
   `PaleyWiener.second_deriv_oneSidedLaplace_exp_neg_mul_sin`), together with sharpness witnesses
   at the convergence abscissa $\mathrm{Re}(s) \le \sigma_0$
   (`PaleyWiener.not_integrableOn_exp_neg_mul_exp_of_re_le`,
   `PaleyWiener.oneSidedLaplace_deriv_ne_at_abscissa`).

## Main declarations

* `PaleyWiener.oneSidedLaplace_deriv_eq`, `PaleyWiener.oneSidedLaplace_deriv_eq_of_zero`,
  `PaleyWiener.oneSidedLaplace_const`
* `PaleyWiener.hasDerivAt_oneSidedLaplace_param`,
  `PaleyWiener.hasDerivAt_deriv_oneSidedLaplace_param`,
  `PaleyWiener.second_deriv_oneSidedLaplace_param`
* `PaleyWiener.oneSidedLaplace_exp_neg`, `PaleyWiener.oneSidedLaplace_exp_neg_mul_sin`,
  `PaleyWiener.oneSidedLaplace_deriv_exp_neg_mul_sin`,
  `PaleyWiener.second_deriv_oneSidedLaplace_exp_neg_mul_sin`,
  `PaleyWiener.not_integrableOn_exp_neg_mul_exp_of_re_le`,
  `PaleyWiener.oneSidedLaplace_deriv_ne_at_abscissa`
-/

public section

open Filter MeasureTheory Set Topology

namespace PaleyWiener

/-! ### 1. Exponential Growth Bounds and Difference-Quotient Measurability Helpers -/

private lemma hasDerivAt_cexp_const_mul_ofReal (c : ℂ) (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (c * z)) (Complex.exp (c * t) * c) (t : ℂ) :=
    (Complex.hasDerivAt_exp (c * (t : ℂ))).comp (t : ℂ) (hasDerivAt_const_mul c)
  convert h1.comp_ofReal using 1
  ring

private lemma hasDerivAt_csin_ofReal (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.sin (y : ℂ)) (Complex.cos (x : ℂ)) x :=
  (Complex.hasDerivAt_sin (x : ℂ)).comp_ofReal

private lemma hasDerivAt_ccos_ofReal (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.cos (y : ℂ)) (-Complex.sin (x : ℂ)) x :=
  (Complex.hasDerivAt_cos (x : ℂ)).comp_ofReal

private lemma norm_exp_neg_mul_le {f : ℝ → ℂ} {M σ₀ : ℝ}
    (hf_bound : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M * Real.exp (σ₀ * t))
    (s : ℂ) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    ‖Complex.exp (-s * t) * f t‖ ≤ M * Real.exp (-(s.re - σ₀) * t) := by
  rw [norm_mul, Complex.norm_exp]
  have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
  rw [hre]
  calc Real.exp (-s.re * t) * ‖f t‖
    _ ≤ Real.exp (-s.re * t) * (M * Real.exp (σ₀ * t)) :=
      mul_le_mul_of_nonneg_left (hf_bound t ht) (Real.exp_pos _).le
    _ = M * Real.exp (-(s.re - σ₀) * t) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

private lemma integrableOn_exp_neg_mul_of_exp_bound {f : ℝ → ℂ} {M σ₀ : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hf_bound : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M * Real.exp (σ₀ * t))
    {s : ℂ} (hs : σ₀ < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f t) (Ioi (0 : ℝ)) volume := by
  have h_int : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-(s.re - σ₀) * t))
      (Ioi (0 : ℝ)) volume :=
    (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hs)).const_mul M
  have h_meas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-s * t) * f t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)).aestronglyMeasurable.mul hf_meas
  exact h_int.mono' h_meas
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ norm_exp_neg_mul_le hf_bound s ht)

private lemma tendsto_exp_neg_mul_zero_of_exp_bound {f : ℝ → ℂ} {M σ₀ : ℝ}
    (hf_bound : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M * Real.exp (σ₀ * t))
    {s : ℂ} (hs : σ₀ < s.re) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-s * t) * f t) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h_lim : Tendsto (fun t : ℝ ↦ M * Real.exp (-(s.re - σ₀) * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (sub_pos.mpr hs)))).const_mul M
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_lim
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
  exact norm_exp_neg_mul_le hf_bound s ht

private lemma aestronglyMeasurable_of_hasDerivAt_open {U : Set ℝ} (hU : IsOpen U)
    {w wx : ℝ → ℝ → ℂ}
    (hw_meas : ∀ x ∈ U, AEStronglyMeasurable (w x) (volume.restrict (Ioi (0 : ℝ))))
    (hw_deriv : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun y ↦ w y t) (wx x t) x)
    {x : ℝ} (hx : x ∈ U) :
    AEStronglyMeasurable (wx x) (volume.restrict (Ioi (0 : ℝ))) := by
  obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.mp hU x hx
  let N₀ : ℕ := Nat.ceil (2 / δ) + 1
  let step : ℕ → ℝ := fun n ↦ (n : ℝ) + ((N₀ : ℝ) + 1)
  have hstep_pos : ∀ n : ℕ, 0 < step n := fun n ↦ by dsimp [step, N₀]; positivity
  have hx_mem : ∀ n : ℕ, x + (step n)⁻¹ ∈ U := fun n ↦ by
    refine hδU ?_
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (inv_pos.mpr (hstep_pos n))]
    have hN_ge : 2 / δ ≤ step n := by
      have hc : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
      have hn : (Nat.ceil (2 / δ) : ℝ) ≤ step n := by dsimp [step, N₀]; norm_cast; omega
      exact hc.trans hn
    calc (step n)⁻¹ ≤ (2 / δ)⁻¹ := inv_anti₀ (by positivity) hN_ge
      _ = δ / 2 := by rw [inv_div]
      _ < δ := half_lt_self hδ_pos
  have hlim : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun n : ℕ ↦ (step n : ℂ) * (w (x + (step n)⁻¹) t - w x t))
        atTop (𝓝 (wx x t)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have hsl := (hw_deriv x hx t ht).tendsto_slope_zero_right
    have hstep : Tendsto (fun n : ℕ ↦ (step n)⁻¹) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨?_, Filter.Eventually.of_forall fun n ↦ mem_Ioi.mpr (inv_pos.mpr (hstep_pos n))⟩
      exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop ((N₀ : ℝ) + 1) tendsto_natCast_atTop_atTop)
    refine (hsl.comp hstep).congr fun n ↦ ?_
    rw [Function.comp_apply, inv_inv, Complex.real_smul]
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_) hlim
  exact ((hw_meas _ (hx_mem n)).sub (hw_meas x hx)).const_mul (step n : ℂ)

/-! ### 2. Unilateral Laplace Integration by Parts -/

/-- Unilateral Laplace integration by parts: if $u : \mathbb{R} \to \mathbb{C}$ is continuous on
$[0, \infty)$, has derivative $u'$ on $(0, \infty)$ with measurable $u'$, and satisfies
$\lVert u(t) \rVert \le M \mathrm{e}^{\sigma_0 t}$ and
$\lVert u'(t) \rVert \le M \mathrm{e}^{\sigma_0 t}$ for all $t > 0$, then
$(\mathcal{L} u')(s) = s\,(\mathcal{L} u)(s) - u(0)$ whenever $\mathrm{Re}(s) > \sigma_0$. -/
theorem oneSidedLaplace_deriv_eq (u u' : ℝ → ℂ) (M σ₀ : ℝ)
    (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' t) t)
    (hu'_meas :
      MeasureTheory.AEStronglyMeasurable u' (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hu_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖u t‖ ≤ M * Real.exp (σ₀ * t))
    (hu'_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖u' t‖ ≤ M * Real.exp (σ₀ * t))
    {s : ℂ} (hs : σ₀ < s.re) :
    oneSidedLaplace u' s = s * oneSidedLaplace u s - u 0 := by
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Ioi (0 : ℝ))) :=
    (hu_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hint_u := integrableOn_exp_neg_mul_of_exp_bound hu_meas hu_bound hs
  have hint_u' := integrableOn_exp_neg_mul_of_exp_bound hu'_meas hu'_bound hs
  have hint_comb : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * t) * u' t - s * (Complex.exp (-s * t) * u t))
      (Ioi (0 : ℝ)) volume :=
    hint_u'.sub (hint_u.const_mul s)
  have hcont0 : ContinuousWithinAt (fun t : ℝ ↦ Complex.exp (-s * t) * u t)
      (Ici (0 : ℝ)) 0 :=
    ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)).continuousWithinAt).mul
      (hu_cont 0 self_mem_Ici)
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ Complex.exp (-s * t) * u t)
        (Complex.exp (-s * t) * u' t - s * (Complex.exp (-s * t) * u t)) t := by
    intro t ht
    convert (hasDerivAt_cexp_const_mul_ofReal (-s) t).mul (hu_deriv t ht) using 1
    ring
  have htend := tendsto_exp_neg_mul_zero_of_exp_bound hu_bound hs
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hint_comb htend
  have h0 : Complex.exp (-s * ((0 : ℝ) : ℂ)) * u 0 = u 0 := by simp
  rw [h0, zero_sub, integral_sub hint_u' (hint_u.const_mul s), integral_const_mul,
    ← oneSidedLaplace_def, ← oneSidedLaplace_def] at hftc
  linear_combination hftc

/-- Unilateral Laplace integration by parts with homogeneous initial condition $u(0) = 0$:
$(\mathcal{L} u')(s) = s\,(\mathcal{L} u)(s)$ for all $\mathrm{Re}(s) > \sigma_0$. -/
theorem oneSidedLaplace_deriv_eq_of_zero (u u' : ℝ → ℂ) (M σ₀ : ℝ)
    (hu_zero : u 0 = 0)
    (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' t) t)
    (hu'_meas :
      MeasureTheory.AEStronglyMeasurable u' (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hu_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖u t‖ ≤ M * Real.exp (σ₀ * t))
    (hu'_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖u' t‖ ≤ M * Real.exp (σ₀ * t))
    {s : ℂ} (hs : σ₀ < s.re) :
    oneSidedLaplace u' s = s * oneSidedLaplace u s := by
  rw [oneSidedLaplace_deriv_eq u u' M σ₀ hu_cont hu_deriv hu'_meas hu_bound hu'_bound hs,
    hu_zero, sub_zero]

/-- One-sided Laplace transform of a constant function $t \mapsto c$ on the open right half-plane
$\mathrm{Re}(s) > 0$: $(\mathcal{L} c)(s) = c / s$. -/
theorem oneSidedLaplace_const {s : ℂ} (hs : 0 < s.re) (c : ℂ) :
    oneSidedLaplace (fun _ ↦ c) s = c / s := by
  have hibp := oneSidedLaplace_deriv_eq (fun _ ↦ c) 0 ‖c‖ 0 continuousOn_const
    (fun t _ ↦ hasDerivAt_const t c) aestronglyMeasurable_const
    (fun t _ ↦ by simp) (fun t _ ↦ by simp) hs
  rw [oneSidedLaplace_zero_left] at hibp
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  rw [eq_div_iff hs_ne]
  linear_combination -hibp

/-! ### 3. Parametric Spatial Differentiation under the Laplace Integral -/

/-- Parametric differentiation under `PaleyWiener.oneSidedLaplace` on an open set
$U \subseteq \mathbb{R}$ under uniform exponential growth bounds
$\lVert w(x, t) \rVert, \lVert w_x(x, t) \rVert \le M \mathrm{e}^{\sigma_0 t}$. -/
theorem hasDerivAt_oneSidedLaplace_param (U : Set ℝ) (hU : IsOpen U)
    (w wx : ℝ → ℝ → ℂ) (M σ₀ : ℝ)
    (hw_meas : ∀ x ∈ U,
      MeasureTheory.AEStronglyMeasurable (w x) (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hw_deriv : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun y ↦ w y t) (wx x t) x)
    (hw_bound : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖w x t‖ ≤ M * Real.exp (σ₀ * t))
    (hwx_bound : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖wx x t‖ ≤ M * Real.exp (σ₀ * t))
    {s : ℂ} (hs : σ₀ < s.re) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (fun y ↦ oneSidedLaplace (w y) s) (oneSidedLaplace (wx x) s) x := by
  have hwx_meas : ∀ y ∈ U, AEStronglyMeasurable (wx y) (volume.restrict (Ioi (0 : ℝ))) :=
    fun y hy ↦ aestronglyMeasurable_of_hasDerivAt_open hU hw_meas hw_deriv hy
  have hF_meas : ∀ᶠ y in 𝓝 x,
      AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-s * t) * w y t)
        (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)).aestronglyMeasurable.mul
      (hw_meas y hy)
  have hF_int : Integrable (fun t : ℝ ↦ Complex.exp (-s * t) * w x t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_exp_neg_mul_of_exp_bound (hw_meas x hx) (hw_bound x hx) hs
  have hF'_meas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-s * t) * wx x t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)).aestronglyMeasurable.mul
      (hwx_meas x hx)
  have h_bound : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ y ∈ U,
      ‖Complex.exp (-s * t) * wx y t‖ ≤ M * Real.exp (-(s.re - σ₀) * t) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht y hy ↦
      norm_exp_neg_mul_le (hwx_bound y hy) s ht
  have h_bound_int : Integrable (fun t : ℝ ↦ M * Real.exp (-(s.re - σ₀) * t))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hs)).const_mul M
  have h_diff : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ y ∈ U,
      HasDerivAt (fun z : ℝ ↦ Complex.exp (-s * t) * w z t)
        (Complex.exp (-s * t) * wx y t) y :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht y hy ↦
      (hw_deriv y hy t ht).const_mul (Complex.exp (-s * t))
  have hhd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (y t : ℝ) ↦ Complex.exp (-s * t) * w y t)
    (F' := fun (y t : ℝ) ↦ Complex.exp (-s * t) * wx y t)
    (bound := fun t : ℝ ↦ M * Real.exp (-(s.re - σ₀) * t))
    (hU.mem_nhds hx) hF_meas hF_int hF'_meas h_bound h_bound_int h_diff).2
  simpa only [← oneSidedLaplace_def] using hhd

/-- Differentiability of the first spatial derivative under `PaleyWiener.oneSidedLaplace` on an
open set $U \subseteq \mathbb{R}$, yielding `HasDerivAt` for
`deriv (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s)`. -/
theorem hasDerivAt_deriv_oneSidedLaplace_param (U : Set ℝ) (hU : IsOpen U)
    (w wx wxx : ℝ → ℝ → ℂ) (M σ₀ : ℝ)
    (hw_meas : ∀ x ∈ U,
      MeasureTheory.AEStronglyMeasurable (w x) (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hw_deriv : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun y ↦ w y t) (wx x t) x)
    (hwx_deriv : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun y ↦ wx y t) (wxx x t) x)
    (hw_bound : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖w x t‖ ≤ M * Real.exp (σ₀ * t))
    (hwx_bound : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖wx x t‖ ≤ M * Real.exp (σ₀ * t))
    (hwxx_bound : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖wxx x t‖ ≤ M * Real.exp (σ₀ * t))
    {s : ℂ} (hs : σ₀ < s.re) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (deriv (fun y ↦ oneSidedLaplace (w y) s)) (oneSidedLaplace (wxx x) s) x := by
  have hwx_meas : ∀ y ∈ U, AEStronglyMeasurable (wx y) (volume.restrict (Ioi (0 : ℝ))) :=
    fun y hy ↦ aestronglyMeasurable_of_hasDerivAt_open hU hw_meas hw_deriv hy
  have h1 := hasDerivAt_oneSidedLaplace_param U hU wx wxx M σ₀ hwx_meas hwx_deriv
    hwx_bound hwxx_bound hs hx
  have hev : deriv (fun y ↦ oneSidedLaplace (w y) s) =ᶠ[𝓝 x]
      fun y ↦ oneSidedLaplace (wx y) s := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hasDerivAt_oneSidedLaplace_param U hU w wx M σ₀ hw_meas hw_deriv
      hw_bound hwx_bound hs hy).deriv
  exact h1.congr_of_eventuallyEq hev

/-- Commutation of second spatial derivatives with `PaleyWiener.oneSidedLaplace` on an open set
$U \subseteq \mathbb{R}$ under uniform exponential growth bounds. -/
theorem second_deriv_oneSidedLaplace_param (U : Set ℝ) (hU : IsOpen U)
    (w wx wxx : ℝ → ℝ → ℂ) (M σ₀ : ℝ)
    (hw_meas : ∀ x ∈ U,
      MeasureTheory.AEStronglyMeasurable (w x) (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hw_deriv : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun y ↦ w y t) (wx x t) x)
    (hwx_deriv : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun y ↦ wx y t) (wxx x t) x)
    (hw_bound : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖w x t‖ ≤ M * Real.exp (σ₀ * t))
    (hwx_bound : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖wx x t‖ ≤ M * Real.exp (σ₀ * t))
    (hwxx_bound : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖wxx x t‖ ≤ M * Real.exp (σ₀ * t))
    {s : ℂ} (hs : σ₀ < s.re) {x : ℝ} (hx : x ∈ U) :
    deriv (deriv (fun y ↦ oneSidedLaplace (w y) s)) x = oneSidedLaplace (wxx x) s :=
  (hasDerivAt_deriv_oneSidedLaplace_param U hU w wx wxx M σ₀ hw_meas hw_deriv hwx_deriv
    hw_bound hwx_bound hwxx_bound hs hx).deriv

/-! ### 4. Explicit Evaluations and Convergence-Abscissa Sharpness -/

private lemma norm_cexp_neg_real_mul_sin_le (x t : ℝ) :
    ‖Complex.exp (-t) * Complex.sin x‖ ≤ 1 * Real.exp ((-1 : ℝ) * t) := by
  rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_neg, Complex.ofReal_re,
    ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs, one_mul, neg_one_mul]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one x)

private lemma norm_cexp_neg_real_mul_cos_le (x t : ℝ) :
    ‖Complex.exp (-t) * Complex.cos x‖ ≤ 1 * Real.exp ((-1 : ℝ) * t) := by
  rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_neg, Complex.ofReal_re,
    ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs, one_mul, neg_one_mul]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one x)

/-- Explicit one-sided Laplace transform of $t \mapsto \mathrm{e}^{-t}$ for
$\mathrm{Re}(s) > -1$, proved directly via `PaleyWiener.oneSidedLaplace_deriv_eq`. -/
theorem oneSidedLaplace_exp_neg {s : ℂ} (hs : -1 < s.re) :
    oneSidedLaplace (fun t : ℝ ↦ Complex.exp (-t)) s = (s + 1)⁻¹ := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-t)
  let g' : ℝ → ℂ := fun t ↦ -Complex.exp (-t)
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t _ ↦ by
    simpa [g, g'] using hasDerivAt_cexp_const_mul_ofReal (-1) t
  have hg_bound : ∀ t ∈ Ioi (0 : ℝ), ‖g t‖ ≤ 1 * Real.exp ((-1 : ℝ) * t) := fun t _ ↦ by
    rw [Complex.norm_exp]; simp
  have hg'_bound : ∀ t ∈ Ioi (0 : ℝ), ‖g' t‖ ≤ 1 * Real.exp ((-1 : ℝ) * t) := fun t _ ↦ by
    rw [norm_neg, Complex.norm_exp]; simp
  have hibp := oneSidedLaplace_deriv_eq g g' 1 (-1) (by fun_prop) hg_deriv
    (by fun_prop) hg_bound hg'_bound hs
  have hg'smul : g' = (-1 : ℂ) • g := by ext t; simp [g, g']
  have h0 : g 0 = 1 := by simp [g]
  rw [hg'smul, oneSidedLaplace_smul, h0] at hibp
  have hmul : (s + 1) * oneSidedLaplace g s = 1 := by linear_combination -hibp
  exact eq_inv_of_mul_eq_one_right hmul

/-- Explicit one-sided Laplace transform of $t \mapsto \mathrm{e}^{-t} \sin x$ for
$\mathrm{Re}(s) > -1$. -/
theorem oneSidedLaplace_exp_neg_mul_sin (x : ℝ) {s : ℂ} (hs : -1 < s.re) :
    oneSidedLaplace (fun t : ℝ ↦ Complex.exp (-t) * Complex.sin x) s =
      Complex.sin x / (s + 1) := by
  have hsmul : (fun t : ℝ ↦ Complex.exp (-t) * Complex.sin x) =
      Complex.sin x • fun t : ℝ ↦ Complex.exp (-t) := by
    ext t; simp [mul_comm]
  rw [hsmul, oneSidedLaplace_smul, oneSidedLaplace_exp_neg hs, div_eq_mul_inv]

/-- Concrete positive witness for `PaleyWiener.oneSidedLaplace_deriv_eq` using
$u(x, t) = \mathrm{e}^{-t} \sin x$ with abscissa $\sigma_0 = -1$. -/
theorem oneSidedLaplace_deriv_exp_neg_mul_sin (x : ℝ) {s : ℂ} (hs : -1 < s.re) :
    oneSidedLaplace (fun t : ℝ ↦ -(Complex.exp (-t) * Complex.sin x)) s =
      s * oneSidedLaplace (fun t : ℝ ↦ Complex.exp (-t) * Complex.sin x) s -
        Complex.sin x := by
  let u : ℝ → ℂ := fun t ↦ Complex.exp (-t) * Complex.sin x
  let u' : ℝ → ℂ := fun t ↦ -(Complex.exp (-t) * Complex.sin x)
  have hu_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (u' t) t := fun t _ ↦ by
    simpa [u, u'] using (hasDerivAt_cexp_const_mul_ofReal (-1) t).mul_const (Complex.sin (x : ℂ))
  have hu_bound : ∀ t ∈ Ioi (0 : ℝ), ‖u t‖ ≤ 1 * Real.exp ((-1 : ℝ) * t) :=
    fun t _ ↦ norm_cexp_neg_real_mul_sin_le x t
  have hu'_bound : ∀ t ∈ Ioi (0 : ℝ), ‖u' t‖ ≤ 1 * Real.exp ((-1 : ℝ) * t) := fun t _ ↦ by
    dsimp [u']; rw [norm_neg]; exact norm_cexp_neg_real_mul_sin_le x t
  have hibp := oneSidedLaplace_deriv_eq u u' 1 (-1) (by fun_prop) hu_deriv
    (by fun_prop) hu_bound hu'_bound hs
  have hu0 : u 0 = Complex.sin x := by simp [u]
  rwa [hu0] at hibp

/-- Concrete positive witness for `PaleyWiener.hasDerivAt_oneSidedLaplace_param` and
`PaleyWiener.second_deriv_oneSidedLaplace_param` using $u(x, t) = \mathrm{e}^{-t} \sin x$. -/
theorem second_deriv_oneSidedLaplace_exp_neg_mul_sin (x : ℝ) {s : ℂ} (hs : -1 < s.re) :
    HasDerivAt
        (fun y : ℝ ↦ oneSidedLaplace (fun t : ℝ ↦ Complex.exp (-t) * Complex.sin y) s)
        (oneSidedLaplace (fun t : ℝ ↦ Complex.exp (-t) * Complex.cos x) s) x ∧
      deriv (deriv (fun y : ℝ ↦
        oneSidedLaplace (fun t : ℝ ↦ Complex.exp (-t) * Complex.sin y) s)) x =
        -(Complex.sin x / (s + 1)) := by
  let w : ℝ → ℝ → ℂ := fun y t ↦ Complex.exp (-t) * Complex.sin y
  let wx : ℝ → ℝ → ℂ := fun y t ↦ Complex.exp (-t) * Complex.cos y
  let wxx : ℝ → ℝ → ℂ := fun y t ↦ -(Complex.exp (-t) * Complex.sin y)
  have hw_deriv : ∀ y ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun z ↦ w z t) (wx y t) y := fun y _ t _ ↦
    (hasDerivAt_csin_ofReal y).const_mul (Complex.exp (-t))
  have hwx_deriv : ∀ y ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun z ↦ wx z t) (wxx y t) y := fun y _ t _ ↦ by
    convert (hasDerivAt_ccos_ofReal y).const_mul (Complex.exp (-t)) using 1
    dsimp [wxx]; ring
  have hw_bound : ∀ y ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ),
      ‖w y t‖ ≤ 1 * Real.exp ((-1 : ℝ) * t) := fun y _ t _ ↦ norm_cexp_neg_real_mul_sin_le y t
  have hwx_bound : ∀ y ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ),
      ‖wx y t‖ ≤ 1 * Real.exp ((-1 : ℝ) * t) := fun y _ t _ ↦ norm_cexp_neg_real_mul_cos_le y t
  have hwxx_bound : ∀ y ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ),
      ‖wxx y t‖ ≤ 1 * Real.exp ((-1 : ℝ) * t) := fun y _ t _ ↦ by
    dsimp [wxx]; rw [norm_neg]; exact norm_cexp_neg_real_mul_sin_le y t
  refine ⟨hasDerivAt_oneSidedLaplace_param univ isOpen_univ w wx 1 (-1)
    (fun _ _ ↦ by fun_prop) hw_deriv hw_bound hwx_bound hs (mem_univ x), ?_⟩
  have h2 := second_deriv_oneSidedLaplace_param univ isOpen_univ w wx wxx 1 (-1)
    (fun _ _ ↦ by fun_prop) hw_deriv hwx_deriv hw_bound hwx_bound hwxx_bound hs (mem_univ x)
  have hsmul : wxx x = (-1 : ℂ) • w x := by ext t; simp [w, wxx]
  rw [h2, hsmul, oneSidedLaplace_smul, oneSidedLaplace_exp_neg_mul_sin x hs]
  ring

/-- Sharpness of the convergence abscissa $\sigma_0$: for any $\sigma_0 \in \mathbb{R}$ and any
$s \in \mathbb{C}$ with $\mathrm{Re}(s) \le \sigma_0$, the Laplace integrand
$t \mapsto \mathrm{e}^{-s t} \mathrm{e}^{\sigma_0 t}$ fails to be integrable on $(0, \infty)$. -/
theorem not_integrableOn_exp_neg_mul_exp_of_re_le (σ₀ : ℝ) {s : ℂ} (hs : s.re ≤ σ₀) :
    ¬ MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-s * t) * Complex.exp (σ₀ * t))
        (Set.Ioi 0) MeasureTheory.volume := by
  intro hint
  have h1_not : ¬ IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (0 : ℝ)) volume := by
    rw [integrableOn_const_iff (C := (1 : ℝ))]
    simp [Real.volume_Ioi]
  apply h1_not
  refine hint.norm.mono' aestronglyMeasurable_const
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  rw [mem_Ioi] at ht
  rw [Real.norm_of_nonneg zero_le_one, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have hre1 : (-s * (t : ℂ)).re = -s.re * t := by simp
  have hre2 : ((σ₀ : ℂ) * (t : ℂ)).re = σ₀ * t := by simp
  rw [hre1, hre2, ← Real.exp_add]
  exact Real.one_le_exp (by nlinarith)

private lemma oneSidedLaplace_const_zero_freq (c : ℂ) :
    oneSidedLaplace (fun _ : ℝ ↦ c) 0 = 0 := by
  rw [oneSidedLaplace_def]
  simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]
  by_cases hc : c = 0
  · subst hc; simp
  · refine integral_undef ?_
    change ¬ IntegrableOn (fun _ : ℝ ↦ c) (Ioi (0 : ℝ)) volume
    rw [integrableOn_const_iff (C := c)]
    simp [Real.volume_Ioi, hc]

/-- Abscissa boundary counterexample for `PaleyWiener.oneSidedLaplace_deriv_eq`: for every
$\sigma_0 \in \mathbb{R}$, the exponential function $u(t) = \mathrm{e}^{\sigma_0 t}$ satisfies all
regularity and $\sigma_0$-growth hypotheses of `PaleyWiener.oneSidedLaplace_deriv_eq`, yet the
integration-by-parts identity fails at the boundary point $s = \sigma_0$
($\mathrm{Re}(s) = \sigma_0$). -/
theorem oneSidedLaplace_deriv_ne_at_abscissa (σ₀ : ℝ) :
    let u : ℝ → ℂ := fun t ↦ Complex.exp (σ₀ * t)
    let u' : ℝ → ℂ := fun t ↦ σ₀ * Complex.exp (σ₀ * t)
    ContinuousOn u (Set.Ici 0) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' t) t) ∧
      MeasureTheory.AEStronglyMeasurable u' (MeasureTheory.volume.restrict (Set.Ioi 0)) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), ‖u t‖ ≤ (1 + |σ₀|) * Real.exp (σ₀ * t)) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), ‖u' t‖ ≤ (1 + |σ₀|) * Real.exp (σ₀ * t)) ∧
      oneSidedLaplace u' (σ₀ : ℂ) ≠
        (σ₀ : ℂ) * oneSidedLaplace u (σ₀ : ℂ) - u 0 := by
  intro u u'
  have hu_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (u' t) t :=
    fun t _ ↦ hasDerivAt_cexp_const_mul_ofReal (σ₀ : ℂ) t
  have hu_norm : ∀ t : ℝ, ‖u t‖ = Real.exp (σ₀ * t) := fun t ↦ by
    dsimp [u]; rw [Complex.norm_exp]; simp
  have hu_bound : ∀ t ∈ Ioi (0 : ℝ), ‖u t‖ ≤ (1 + |σ₀|) * Real.exp (σ₀ * t) := fun t _ ↦ by
    rw [hu_norm t]
    nlinarith [abs_nonneg σ₀, Real.exp_pos (σ₀ * t)]
  have hu'_bound : ∀ t ∈ Ioi (0 : ℝ), ‖u' t‖ ≤ (1 + |σ₀|) * Real.exp (σ₀ * t) := fun t _ ↦ by
    dsimp [u']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖Complex.exp ((σ₀ : ℂ) * (t : ℂ))‖ = Real.exp (σ₀ * t) := hu_norm t
    rw [h1]
    nlinarith [Real.exp_pos (σ₀ * t)]
  refine ⟨by fun_prop, hu_deriv, by fun_prop, hu_bound, hu'_bound, ?_⟩
  have hlhs : oneSidedLaplace u' (σ₀ : ℂ) = 0 := by
    have heq : (fun t : ℝ ↦ Complex.exp (-(σ₀ : ℂ) * t) * u' t) =
        fun t : ℝ ↦ Complex.exp (-(0 : ℂ) * t) * (σ₀ : ℂ) := by
      ext t
      dsimp [u']
      rw [neg_zero, zero_mul, Complex.exp_zero, one_mul, mul_left_comm, ← Complex.exp_add]
      ring_nf
      simp
    have h1 : oneSidedLaplace u' (σ₀ : ℂ) = oneSidedLaplace (fun _ : ℝ ↦ (σ₀ : ℂ)) 0 := by
      simp only [oneSidedLaplace_def, heq]
    rw [h1, oneSidedLaplace_const_zero_freq]
  have hrhs_int : oneSidedLaplace u (σ₀ : ℂ) = 0 := by
    rw [oneSidedLaplace_def]
    exact integral_undef (not_integrableOn_exp_neg_mul_exp_of_re_le σ₀ le_rfl)
  have hu0 : u 0 = 1 := by simp [u]
  rw [hlhs, hrhs_int, hu0]
  norm_num

end PaleyWiener
