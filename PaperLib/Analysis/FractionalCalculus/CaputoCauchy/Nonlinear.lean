module

public import PaperLib.Analysis.FractionalCalculus.CaputoCauchy.Solution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Nonlinear Caputo Fractional Cauchy Problems: Bielecki Stability and $C^1$ Picard Theory

Develops nonlinear fractional Volterra and Caputo initial value problem theory on real Banach
spaces $E$, building on `PaperLib.Analysis.FractionalCalculus.CaputoCauchy.Solution`:

1. **Bielecki inequality**:
   $(I_{0^+}^\alpha \mathrm{e}^{w \cdot})(t) \le w^{-\alpha} \mathrm{e}^{wt}$
   and fractional Bielecki–Gronwall stability on $[0, T]$.
2. **Continuous dependence & uniqueness**: quantitative stability and global uniqueness on $[0, T]$
   for Lipschitz Volterra equations and Caputo ODEs of order $\alpha \in (0, 1)$.
3. **Global $C^1(0, T)$ Picard theory**: global existence, uniqueness, $t^{\alpha - 1}$-weighted
   $C^1$ regularity on $(0, T)$, and Caputo ODE satisfaction under globally bounded, spatially
   Lipschitz $C^1$ data $(F, F_t, F_x)$.
4. **Witnesses**: agreement with `caputoCauchySol`, boundary failure at $\alpha = 1$, finite-time
   blowup for $x^2$, and non-uniqueness for $\sqrt{|x|}$.

## Main declarations

- `PaperLib.MeasureTheory.riemannLiouvilleIntegral_exp_mul_le`,
  `PaperLib.MeasureTheory.norm_sub_le_of_riemannLiouvilleIntegral_lip`: exponential bound and
  Bielecki inequality.
- `PaperLib.MeasureTheory.norm_sub_le_of_volterra_sol_lip`,
  `PaperLib.MeasureTheory.eqOn_Icc_of_volterra_sol_lip`,
  `PaperLib.MeasureTheory.eqOn_Icc_of_caputoDeriv_eq_of_lip`: stability and Lipschitz uniqueness on
  $[0, T]$.
- `PaperLib.MeasureTheory.existsUnique_caputo_sol_of_contDiff`: global $C^1(0, T)$ Picard theorem.
- `PaperLib.MeasureTheory.existsUnique_caputo_sol_neg_eq_caputoCauchySol`,
  `PaperLib.MeasureTheory.existsUnique_caputo_sol_half_neg_one`,
  `PaperLib.MeasureTheory.caputoDeriv_one_exp_neg_ne`,
  `PaperLib.MeasureTheory.not_exists_volterra_sol_sq_on_Icc_four`,
  `PaperLib.MeasureTheory.exists_two_volterra_sols_sqrt_abs`: positive and sharpness witnesses.
-/

public section

open Filter Set _root_.MeasureTheory
open scoped Real Topology

namespace PaperLib.MeasureTheory

/-! ### Exponential Riemann–Liouville Bound and Bielecki Inequality -/

/-- Exponential Riemann–Liouville bound: for $\alpha > 0$, $w > 0$, and $t \ge 0$,
$(I_{0^+}^\alpha \mathrm{e}^{w \cdot})(t) \le w^{-\alpha} \mathrm{e}^{wt}$. -/
theorem riemannLiouvilleIntegral_exp_mul_le {α w t : ℝ}
    (hα : 0 < α) (hw : 0 < w) (ht : 0 ≤ t) :
    riemannLiouvilleIntegral α 0 (fun s : ℝ ↦ Real.exp (w * s)) t ≤
      w ^ (-α) * Real.exp (w * t) := by
  rcases ht.eq_or_lt with rfl | ht0
  · rw [riemannLiouvilleIntegral_same]; positivity
  · have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ u ^ (α - 1) * Real.exp (-(w * u))) t (a := (0 : ℝ)) (b := t)
    simp only [sub_self, sub_zero] at hcomp
    have hpull : riemannLiouvilleIntegral α 0 (fun s : ℝ ↦ Real.exp (w * s)) t =
        (Real.exp (w * t) / Real.Gamma α) *
          ∫ u in Ioo (0 : ℝ) t, u ^ (α - 1) * Real.exp (-(w * u)) := by
      rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0.le,
        ← intervalIntegral.integral_of_le ht0.le, ← hcomp, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [smul_eq_mul, mul_sub, neg_sub, Real.exp_sub]; field_simp [hG.ne']
    have hint_Ioi : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * Real.exp (-(w * u))) (Ioi 0) :=
      IntegrableOn.congr_fun (((integrableOn_Ioi_comp_mul_left_iff
        (fun v : ℝ ↦ v ^ (α - 1) * Real.exp (-v)) 0 hw).mpr (by
          simpa [mul_zero, mul_comm] using Real.GammaIntegral_convergent hα)).const_mul
        (w ^ (-(α - 1)))) (fun u (hu : 0 < u) ↦ by
          rw [Real.mul_rpow hw.le hu.le, mul_assoc, ← mul_assoc (w ^ (-(α - 1))),
            ← Real.rpow_add hw, neg_add_cancel, Real.rpow_zero, one_mul]) measurableSet_Ioi
    have hmono : ∫ u in Ioo (0 : ℝ) t, u ^ (α - 1) * Real.exp (-(w * u)) ≤
        w ^ (-α) * Real.Gamma α := by
      rw [Real.rpow_neg hw.le, ← Real.inv_rpow hw.le, ← one_div,
        ← Real.integral_rpow_mul_exp_neg_mul_Ioi hα hw]
      exact setIntegral_mono_set hint_Ioi (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)
        (Eventually.of_forall fun _ h ↦ h.1)
    exact hpull.trans_le ((mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq
      (by field_simp [hG.ne']))

/-- **Fractional Bielecki–Gronwall inequality**: if $\alpha > 0$, $T \ge 0$, $L \ge 0$,
$\delta \ge 0$, and $f : \mathbb{R} \to \mathbb{R}$ is continuous and nonnegative on $[0, T]$ with
$f(t) \le \delta + L (I_{0^+}^\alpha f)(t)$ for all $t \in [0, T]$, then
$f(t) \le 2 \mathrm{e}^{w T} \delta$ for all $t \in [0, T]$, where
$w = (2 \max(L, 1))^{1 / \alpha}$. -/
theorem norm_sub_le_of_riemannLiouvilleIntegral_lip {α T L δ : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hf_le : ∀ t ∈ Icc 0 T, f t ≤ δ + L * riemannLiouvilleIntegral α 0 f t) :
    ∀ t ∈ Icc 0 T, f t ≤ 2 * Real.exp ((2 * max L 1) ^ (1 / α) * T) * δ := by
  let w : ℝ := (2 * max L 1) ^ (1 / α); have h2max_pos : 0 < 2 * max L 1 := by positivity
  have hw_pos : 0 < w := Real.rpow_pos_of_pos h2max_pos _
  have hw_rpow : w ^ (-α) = (2 * max L 1)⁻¹ := by
    dsimp [w]; rw [← Real.rpow_mul h2max_pos.le, show (1 / α) * (-α) = -1 by field_simp [hα.ne'],
      Real.rpow_neg_one]
  let g : ℝ → ℝ := fun t ↦ Real.exp (-w * t) * f t
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩
    ((Continuous.continuousOn (by fun_prop : Continuous fun t ↦ Real.exp (-w * t))).mul hf_cont)
  let M : ℝ := g t₀
  have hM_nn : 0 ≤ M :=
    (mul_nonneg (Real.exp_pos _).le (hf_nonneg 0 ⟨le_rfl, hT⟩)).trans (hmax ⟨le_rfl, hT⟩)
  have hf_exp : ∀ s ∈ Icc 0 T, f s ≤ M * Real.exp (w * s) := fun s hs ↦ by
    rw [show f s = Real.exp (w * s) * g s by
      dsimp [g]; rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul],
      mul_comm M]; exact mul_le_mul_of_nonneg_left (hmax hs) (Real.exp_pos _).le
  have hrl_mono : riemannLiouvilleIntegral α 0 f t₀ ≤
      M * riemannLiouvilleIntegral α 0 (fun s : ℝ ↦ Real.exp (w * s)) t₀ := by
    change riemannLiouvilleIntegral α 0 f t₀ ≤
      M • riemannLiouvilleIntegral α 0 (fun s : ℝ ↦ Real.exp (w * s)) t₀
    rw [← riemannLiouvilleIntegral_const_smul]
    exact riemannLiouvilleIntegral_mono_on hα
      (ContinuousOn.riemannLiouvilleIntegrable hα (hf_cont.mono (Icc_subset_Icc_right ht₀.2)))
      (ContinuousOn.riemannLiouvilleIntegrable hα (continuousOn_const.mul
        (Continuous.continuousOn (by fun_prop : Continuous fun s ↦ Real.exp (w * s)))))
      (fun s hs ↦ hf_exp s ⟨hs.1.le, hs.2.le.trans ht₀.2⟩)
  have hL_bound : L * w ^ (-α) ≤ 1 / 2 := by
    rw [hw_rpow]; exact ((mul_le_mul_of_nonneg_right (le_max_left L 1) (by positivity)).trans_eq
      (by field_simp [h2max_pos.ne']))
  have hft₀ : f t₀ ≤ δ + (1 / 2) * M * Real.exp (w * t₀) := by
    have h1 := (hf_le t₀ ht₀).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (hrl_mono.trans (mul_le_mul_of_nonneg_left (riemannLiouvilleIntegral_exp_mul_le hα
      hw_pos ht₀.1) hM_nn)) hL) δ)
    rw [show L * (M * (w ^ (-α) * Real.exp (w * t₀))) =
      (L * w ^ (-α)) * M * Real.exp (w * t₀) by ring] at h1
    exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL_bound hM_nn) (Real.exp_pos _).le) δ)
  have hM_le : M ≤ 2 * δ := by
    have hexp_le : Real.exp (-w * t₀) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht₀.1])
    have hmul := mul_le_mul_of_nonneg_left hft₀ (Real.exp_pos (-w * t₀)).le
    have hcancel : Real.exp (-w * t₀) * ((1 / 2) * M * Real.exp (w * t₀)) = (1 / 2) * M := by
      rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    have hstep : M ≤ Real.exp (-w * t₀) * δ + (1 / 2) * M := by
      simpa only [M, g, mul_add, hcancel] using hmul
    linarith [hstep.trans (add_le_add_left (mul_le_of_le_one_left hδ hexp_le) _)]
  intro t ht
  exact ((hf_exp t ht).trans (mul_le_mul hM_le (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.2 hw_pos.le)) (Real.exp_pos _).le (by positivity))).trans_eq
    (by ring)

/-! ### Continuous Dependence and Uniqueness for Volterra and Caputo Problems -/

section VolterraLip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Continuous dependence for Lipschitz fractional Volterra equations**: if $x, y$ solve
$x(t) = x(0) + I_{0^+}^\alpha F_1(\cdot, x(\cdot))(t)$ and
$y(t) = y(0) + I_{0^+}^\alpha F_2(\cdot, y(\cdot))(t)$ on $[0, T]$ while remaining in $K$, with
$F_1$ $L$-Lipschitz on $K$, $\|x(0) - y(0)\| \le \delta_0$, and
$\|F_1(s, y(s)) - F_2(s, y(s))\| \le \delta_1$, then
$\|x(t) - y(t)\| \le 2 \mathrm{e}^{w T} (\delta_0 + \delta_1 T^\alpha / \Gamma(\alpha + 1))$
for all $t \in [0, T]$. -/
theorem norm_sub_le_of_volterra_sol_lip {α T L δ₀ δ₁ : ℝ} {K : Set E} {x y : ℝ → E}
    {F₁ F₂ : ℝ → E → E}
    (hα : 0 < α) (hT : 0 ≤ T) (hL : 0 ≤ L) (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁)
    (hx_cont : ContinuousOn x (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hxK : ∀ t ∈ Icc 0 T, x t ∈ K) (hyK : ∀ t ∈ Icc 0 T, y t ∈ K)
    (hinit : ‖x 0 - y 0‖ ≤ δ₀)
    (hx_sol : ∀ t ∈ Icc 0 T,
      x t = x 0 + riemannLiouvilleIntegral α 0 (fun s ↦ F₁ s (x s)) t)
    (hy_sol : ∀ t ∈ Icc 0 T,
      y t = y 0 + riemannLiouvilleIntegral α 0 (fun s ↦ F₂ s (y s)) t)
    (hF₁_cont : ContinuousOn (fun s ↦ F₁ s (x s)) (Icc 0 T))
    (hF₂_cont : ContinuousOn (fun s ↦ F₂ s (y s)) (Icc 0 T))
    (hF₁_lip : ∀ s ∈ Icc 0 T, ∀ u ∈ K, ∀ v ∈ K,
      ‖F₁ s u - F₁ s v‖ ≤ L * ‖u - v‖)
    (hpert : ∀ s ∈ Icc 0 T, ‖F₁ s (y s) - F₂ s (y s)‖ ≤ δ₁) :
    ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤
      2 * Real.exp ((2 * max L 1) ^ (1 / α) * T) *
        (δ₀ + δ₁ * T ^ α / Real.Gamma (α + 1)) := by
  let f : ℝ → ℝ := fun t ↦ ‖x t - y t‖; let δ : ℝ := δ₀ + δ₁ * T ^ α / Real.Gamma (α + 1)
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hf_cont : ContinuousOn f (Icc 0 T) := (hx_cont.sub hy_cont).norm
  have hf_le : ∀ t ∈ Icc 0 T, f t ≤ δ + L * riemannLiouvilleIntegral α 0 f t := fun t ht ↦ by
    have hdiff : x t - y t = (x 0 - y 0) +
        riemannLiouvilleIntegral α 0 (fun s ↦ F₁ s (x s) - F₂ s (y s)) t := by
      rw [hx_sol t ht, hy_sol t ht, add_sub_add_comm, ← riemannLiouvilleIntegral_sub
        (ContinuousOn.riemannLiouvilleIntegrable hα (hF₁_cont.mono (Icc_subset_Icc_right ht.2)))
        (ContinuousOn.riemannLiouvilleIntegrable hα (hF₂_cont.mono (Icc_subset_Icc_right ht.2)))]
      rfl
    have hrl_norm : ‖riemannLiouvilleIntegral α 0 (fun s ↦ F₁ s (x s) - F₂ s (y s)) t‖ ≤
        L * riemannLiouvilleIntegral α 0 f t + δ₁ * T ^ α / Real.Gamma (α + 1) := by
      rcases ht.1.eq_or_lt with rfl | ht0
      · rw [riemannLiouvilleIntegral_same, riemannLiouvilleIntegral_same, norm_zero, mul_zero,
          zero_add]; positivity
      · have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
        have hdom_int : IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) *
            (L * f s + δ₁)) (Ioo 0 t) := by
          simpa only [smul_eq_mul, Pi.add_apply, Pi.mul_apply] using
            riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hα
              ((continuousOn_const.mul (hf_cont.mono (Icc_subset_Icc_right ht.2))).add
                continuousOn_const))
        have hnorm_le : ‖riemannLiouvilleIntegral α 0 (fun s ↦ F₁ s (x s) - F₂ s (y s)) t‖ ≤
            ∫ s in Ioo (0 : ℝ) t, ((t - s) ^ (α - 1) / Real.Gamma α) * (L * f s + δ₁) := by
          rw [riemannLiouvilleIntegral_def]; refine norm_integral_le_of_norm_le hdom_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
          rw [norm_smul, Real.norm_eq_abs, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hG]
          exact mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub (F₁ s (x s))
            (F₁ s (y s)) (F₂ s (y s))).trans (add_le_add (hF₁_lip s hsT (x s) (hxK s hsT)
            (y s) (hyK s hsT)) (hpert s hsT)))
            (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hG.le)
        rw [show (∫ s in Ioo (0 : ℝ) t, ((t - s) ^ (α - 1) / Real.Gamma α) * (L * f s + δ₁)) =
            riemannLiouvilleIntegral α 0 (L • f + fun _ ↦ δ₁) t by
            rw [riemannLiouvilleIntegral_def]
            exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp [smul_eq_mul],
          riemannLiouvilleIntegral_add ((ContinuousOn.riemannLiouvilleIntegrable hα
            (hf_cont.mono (Icc_subset_Icc_right ht.2))).smul L)
            (ContinuousOn.riemannLiouvilleIntegrable (a := (0 : ℝ)) (x := t) hα
              (continuousOn_const (c := δ₁))), riemannLiouvilleIntegral_const_smul,
          riemannLiouvilleIntegral_const hα ht0.le δ₁, sub_zero, smul_eq_mul, smul_eq_mul,
          mul_comm _ δ₁, ← mul_div_assoc] at hnorm_le
        have : δ₁ * t ^ α / Real.Gamma (α + 1) ≤ δ₁ * T ^ α / Real.Gamma (α + 1) := by
          gcongr; exact ht.2
        linarith
    have : f t ≤ ‖x 0 - y 0‖ +
        ‖riemannLiouvilleIntegral α 0 (fun s ↦ F₁ s (x s) - F₂ s (y s)) t‖ := by
      change ‖x t - y t‖ ≤ _; rw [hdiff]; exact norm_add_le _ _
    dsimp [δ]; linarith
  exact norm_sub_le_of_riemannLiouvilleIntegral_lip hα hT hL (by positivity) hf_cont
    (fun _ _ ↦ norm_nonneg _) hf_le

/-- **Global uniqueness for Lipschitz fractional Volterra equations**: two continuous solutions on
$[0, T]$ remaining in $K$ with equal initial values agree on $[0, T]$. -/
theorem eqOn_Icc_of_volterra_sol_lip {α T L : ℝ} {K : Set E} {x y : ℝ → E}
    {F : ℝ → E → E} (hα : 0 < α) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hx_cont : ContinuousOn x (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hxK : ∀ t ∈ Icc 0 T, x t ∈ K) (hyK : ∀ t ∈ Icc 0 T, y t ∈ K) (hinit : x 0 = y 0)
    (hx_sol : ∀ t ∈ Icc 0 T, x t = x 0 + riemannLiouvilleIntegral α 0 (fun s ↦ F s (x s)) t)
    (hy_sol : ∀ t ∈ Icc 0 T, y t = y 0 + riemannLiouvilleIntegral α 0 (fun s ↦ F s (y s)) t)
    (hFx_cont : ContinuousOn (fun s ↦ F s (x s)) (Icc 0 T))
    (hFy_cont : ContinuousOn (fun s ↦ F s (y s)) (Icc 0 T))
    (hF_lip : ∀ s ∈ Icc 0 T, ∀ u ∈ K, ∀ v ∈ K, ‖F s u - F s v‖ ≤ L * ‖u - v‖) :
    EqOn x y (Icc 0 T) := fun t ht ↦ by
  have hbd := norm_sub_le_of_volterra_sol_lip hα hT hL le_rfl le_rfl hx_cont hy_cont hxK hyK
    (by rw [hinit, sub_self, norm_zero]) hx_sol hy_sol hFx_cont hFy_cont hF_lip
    (fun s _ ↦ by rw [sub_self, norm_zero]) t ht
  rw [zero_mul, zero_div, add_zero, mul_zero] at hbd; exact sub_eq_zero.mp (norm_le_zero_iff.mp hbd)

end VolterraLip

section CaputoUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Global uniqueness for Lipschitz Caputo Cauchy problems**: if $x, y$ are continuous on $[0, T]$
with $x(0) = y(0)$, differentiable on $(0, T]$ with $(1 - \alpha)$-Riemann–Liouville integrable
derivatives, remain in $K$, and satisfy ${}^C D_{0^+}^\alpha x(t) = F(t, x(t))$ and
${}^C D_{0^+}^\alpha y(t) = F(t, y(t))$ on $(0, T]$, then $x = y$ on $[0, T]$. -/
theorem eqOn_Icc_of_caputoDeriv_eq_of_lip {α T L : ℝ} {K : Set E} {x y : ℝ → E}
    {F : ℝ → E → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hx_cont : ContinuousOn x (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hxK : ∀ t ∈ Icc 0 T, x t ∈ K) (hyK : ∀ t ∈ Icc 0 T, y t ∈ K) (hinit : x 0 = y 0)
    (hx_diff : ∀ t ∈ Ioc 0 T, DifferentiableAt ℝ x t)
    (hy_diff : ∀ t ∈ Ioc 0 T, DifferentiableAt ℝ y t)
    (hx_rl : ∀ t ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - α) 0 (deriv x) t)
    (hy_rl : ∀ t ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - α) 0 (deriv y) t)
    (hx_eq : ∀ t ∈ Ioc 0 T, caputoDeriv α 0 x t = F t (x t))
    (hy_eq : ∀ t ∈ Ioc 0 T, caputoDeriv α 0 y t = F t (y t))
    (hFx_cont : ContinuousOn (fun s ↦ F s (x s)) (Icc 0 T))
    (hFy_cont : ContinuousOn (fun s ↦ F s (y s)) (Icc 0 T))
    (hF_lip : ∀ s ∈ Icc 0 T, ∀ u ∈ K, ∀ v ∈ K, ‖F s u - F s v‖ ≤ L * ‖u - v‖) :
    EqOn x y (Icc 0 T) := by
  have hsol : ∀ {z : ℝ → E}, ContinuousOn z (Icc 0 T) →
      (∀ t ∈ Ioc 0 T, DifferentiableAt ℝ z t) →
      (∀ t ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - α) 0 (deriv z) t) →
      (∀ t ∈ Ioc 0 T, caputoDeriv α 0 z t = F t (z t)) →
      ∀ t ∈ Icc 0 T, z t = z 0 + riemannLiouvilleIntegral α 0 (fun s ↦ F s (z s)) t :=
    fun hz_c hz_d hz_rl hz_e t ht ↦ by
      rw [← riemannLiouvilleIntegral_congr (α := α) (a := 0) (x := t)
        (fun s hs ↦ hz_e s ⟨hs.1, hs.2.le.trans ht.2⟩),
        riemannLiouvilleIntegral_caputoDeriv_of_continuousOn_Icc hα0 hα1 hz_c hz_d hz_rl t ht,
        add_sub_cancel]
  exact eqOn_Icc_of_volterra_sol_lip hα0 hT hL hx_cont hy_cont hxK hyK hinit
    (hsol hx_cont hx_diff hx_rl hx_eq) (hsol hy_cont hy_diff hy_rl hy_eq)
    hFx_cont hFy_cont hF_lip

end CaputoUniqueness

/-! ### Global $C^1(0, T)$ Picard Existence and Uniqueness -/

section Picard

private lemma mul_mem_Icc_of_mem_Icc {t u T : ℝ} (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 1) :
    t * u ∈ Icc 0 T :=
  ⟨mul_nonneg ht.1 hu.1, (mul_le_of_le_one_right ht.1 hu.2).trans ht.2⟩

private lemma integrableOn_one_sub_rpow_Ioo_zero_one {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (α - 1)) (Ioo 0 1) := by
  have h0 : IntervalIntegrable (fun v : ℝ ↦ v ^ (α - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (α - 1)) volume 0 1 := by
    simpa only [sub_zero, sub_self] using (h0.comp_sub_left 1).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h1

private lemma integral_one_sub_rpow_Ioo_zero_one {α : ℝ} (hα : 0 < α) :
    (∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (α - 1)) = 1 / α := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ (α - 1)) 1, sub_self, sub_zero,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero,
    Real.one_rpow]

private lemma continuousOn_one_sub_rpow_Ioo (β : ℝ) :
    ContinuousOn (fun u : ℝ ↦ (1 - u) ^ β) (Ioo 0 1) :=
  ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
    fun _ (hu : _ ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (sub_pos.mpr hu.2).ne'

private lemma integrableOn_beta_Ioo_zero_t {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-α) * s ^ (α - 1)) (Ioo 0 t) := by
  let m : ℝ := t / 2; have hm0 : 0 < m := half_pos ht; have hmt : m < t := half_lt_self ht
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ (t - s) ^ (-α) * s ^ (α - 1))
      (volume.restrict (Ioo 0 t)) :=
    ((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun s
      (hs : s ∈ Ioo (0 : ℝ) t) ↦ Or.inl (sub_pos.mpr hs.2).ne').mul (ContinuousOn.rpow_const
      continuousOn_id fun s (hs : s ∈ Ioo (0 : ℝ) t) ↦ Or.inl hs.1.ne')).aestronglyMeasurable
      measurableSet_Ioo
  have h1 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-α) * s ^ (α - 1)) (Ioc 0 m) := by
    have hpow := (intervalIntegrable_iff_integrableOn_Ioo_of_le hm0.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α - 1))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (ContinuousOn.rpow_const
      (continuousOn_const.sub continuousOn_id) fun s (hs : s ∈ Icc (0 : ℝ) m) ↦
      Or.inl (by linarith [hs.2, hmt] : 0 < t - s).ne')
    refine IntegrableOn.congr_set_ae ((hpow.const_mul (max M 0)).mono'
      (hmeas.mono_set (Ioo_subset_Ioo_right hmt.le)) ?_) Ioo_ae_eq_Ioc.symm
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hnn : 0 ≤ (t - s) ^ (-α) := Real.rpow_nonneg (by linarith [hs.2, hmt]) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _), abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right ((Real.norm_of_nonneg hnn ▸
      hM s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)) (Real.rpow_nonneg hs.1.le _)
  have h2 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-α) * s ^ (α - 1)) (Ioo m t) := by
    have hsub : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-α)) volume m t := by
      simpa only [sub_zero, show t - (t - m) = m by ring] using
        ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := t - m)
          (by linarith : (-1 : ℝ) < -α)).comp_sub_left t).symm
    have hpow := (intervalIntegrable_iff_integrableOn_Ioo_of_le hmt.le).mp hsub
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (ContinuousOn.rpow_const
      continuousOn_id fun s (hs : s ∈ Icc m t) ↦ Or.inl (by linarith [hs.1, hm0] : 0 < s).ne')
    refine (hpow.const_mul (max M 0)).mono' (hmeas.mono_set (Ioo_subset_Ioo_left hm0.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs1 : 0 < t - s := sub_pos.mpr hs.2
    have hnn : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg (hm0.trans hs.1).le _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs1 _), mul_comm (max M 0),
      abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left ((Real.norm_of_nonneg hnn ▸
      hM s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)) (Real.rpow_nonneg hs1.le _)
  exact (h1.union h2).mono_set fun _ hs ↦ (le_or_gt _ m).imp (⟨hs.1, ·⟩) (⟨·, hs.2⟩)

private lemma integrableOn_beta_Ioo_zero_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (-α) * u ^ (α - 1)) (Ioo 0 1) :=
  integrableOn_beta_Ioo_zero_t hα0 hα1 one_pos

private lemma riemannLiouvilleIntegral_eq_rpow_smul_integral_Ioo_zero_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α t : ℝ} (ht : 0 < t) (φ : ℝ → E) :
    riemannLiouvilleIntegral α 0 φ t =
      (t ^ α / Real.Gamma α) • ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (α - 1) • φ (t * u) := by
  rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • φ s) (a := (0 : ℝ)) (b := 1) ht.ne'
  simp only [mul_zero, mul_one] at hcomp
  rw [show (∫ s in (0 : ℝ)..t, ((t - s) ^ (α - 1) / Real.Gamma α) • φ s) =
      t • ∫ u in (0 : ℝ)..1, ((t - t * u) ^ (α - 1) / Real.Gamma α) • φ (t * u) by
      rw [hcomp, smul_smul, mul_inv_cancel₀ ht.ne', one_smul],
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_smul, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [smul_smul, smul_smul, show t - t * u = t * (1 - u) by ring,
    Real.mul_rpow ht.le (sub_pos.mpr hu.2).le]
  congr 1; rw [show t ^ α = t ^ (1 : ℝ) * t ^ (α - 1) by
    rw [← Real.rpow_add ht]; congr 1; ring, Real.rpow_one]; ring

private lemma hasFDerivAt_uncurry_of_hasDerivAt_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {F Ft : ℝ → E → E} {Fx : ℝ → E → (E →L[ℝ] E)}
    (hFx_cont : ContinuousOn (Function.uncurry Fx) (Icc 0 T ×ˢ univ))
    (hFt_deriv : ∀ t ∈ Ioo 0 T, ∀ u : E, HasDerivAt (fun s ↦ F s u) (Ft t u) t)
    (hFx_deriv : ∀ t ∈ Icc 0 T, ∀ u : E, HasFDerivAt (F t) (Fx t u) u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) (u₀ : E) :
    HasFDerivAt (Function.uncurry F) ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (Ft t₀ u₀) +
      (Fx t₀ u₀).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t₀, u₀) := by
  let L : (ℝ × E) →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ E).smulRight (Ft t₀ u₀) +
    (Fx t₀ u₀).comp (ContinuousLinearMap.snd ℝ ℝ E)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  have hε : 0 < c / 2 := half_pos hc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff_ball.mp
    ((Asymptotics.isLittleO_iff.mp (hFt_deriv t₀ ht₀ u₀).hasFDerivAt.isLittleO) hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hFx_cont.continuousAt
    (Filter.mem_of_superset (prod_mem_nhds (Ioo_mem_nhds ht₀.1 ht₀.2) Filter.univ_mem)
      (prod_mono Ioo_subset_Icc_self Subset.rfl))) (c / 2) hε
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds ht₀.1 ht₀.2)
  let δ : ℝ := min δ₁ (min δ₂ δ₃)
  refine Metric.eventually_nhds_iff_ball.mpr
    ⟨δ, lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos), fun ⟨t, u⟩ hp ↦ ?_⟩
  have ht_dist : dist t t₀ < δ := (le_max_left _ _).trans_lt hp
  have hu_dist : dist u u₀ < δ := (le_max_right _ _).trans_lt hp
  have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self
    (hδ₃ (ht_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have hterm1 : ‖F t u₀ - F t₀ u₀ - (t - t₀) • Ft t₀ u₀‖ ≤ (c / 2) * ‖t - t₀‖ :=
    hδ₁ t (ht_dist.trans_le (min_le_left _ _))
  have hmvt : ‖F t u - F t u₀ - Fx t₀ u₀ (u - u₀)‖ ≤ (c / 2) * ‖u - u₀‖ := by
    let g : E → E := fun v ↦ F t v - Fx t₀ u₀ v
    simpa only [g, Pi.sub_apply, sub_sub_sub_comm, map_sub] using
      (convex_closedBall u₀ ‖u - u₀‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun v _ ↦ ((hFx_deriv t ht_Icc v).sub (Fx t₀ u₀).hasFDerivAt).hasFDerivWithinAt)
        (fun v hv ↦ by
          have htv : dist (t, v) (t₀, u₀) < δ₂ := by
            rw [Prod.dist_eq, max_lt_iff]
            exact ⟨ht_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
              ((Metric.mem_closedBall.mp hv).trans_eq (dist_eq_norm u u₀).symm).trans_lt
                (hu_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩
          simpa only [Function.uncurry_apply_pair, dist_eq_norm] using (hδ₂ htv).le)
        (Metric.mem_closedBall_self (norm_nonneg _))
        (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]))
  have hsplit : Function.uncurry F (t, u) - Function.uncurry F (t₀, u₀) -
      L ((t, u) - (t₀, u₀)) =
      (F t u - F t u₀ - Fx t₀ u₀ (u - u₀)) + (F t u₀ - F t₀ u₀ - (t - t₀) • Ft t₀ u₀) := by
    dsimp [Function.uncurry, L]; simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']; abel
  have hnorm_t : ‖t - t₀‖ ≤ ‖(t, u) - (t₀, u₀)‖ := le_max_left _ _
  have hnorm_u : ‖u - u₀‖ ≤ ‖(t, u) - (t₀, u₀)‖ := le_max_right _ _
  have := (by rw [hsplit]; exact norm_add_le _ _ :
    ‖Function.uncurry F (t, u) - Function.uncurry F (t₀, u₀) - L ((t, u) - (t₀, u₀))‖ ≤
    ‖F t u - F t u₀ - Fx t₀ u₀ (u - u₀)‖ + ‖F t u₀ - F t₀ u₀ - (t - t₀) • Ft t₀ u₀‖)
  nlinarith

private noncomputable def picardZStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (F Ft : ℝ → E → E) (Fx : ℝ → E → (E →L[ℝ] E)) (g h : ℝ → E) (t : ℝ) : E :=
  (Real.Gamma α)⁻¹ • ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (α - 1) •
    (α • F (t * u) (g (t * u)) + (t * u) • Ft (t * u) (g (t * u)) +
      (t * u) ^ α • Fx (t * u) (g (t * u)) (h (t * u)))

private lemma continuousOn_picardZStep_inner
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {F Ft : ℝ → E → E} {Fx : ℝ → E → (E →L[ℝ] E)} {g h : ℝ → E}
    (hα0 : 0 < α)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc 0 T ×ˢ univ))
    (hFx_cont : ContinuousOn (Function.uncurry Fx) (Icc 0 T ×ˢ univ))
    (hg_cont : ContinuousOn g (Icc 0 T)) (hh_cont : ContinuousOn h (Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      α • F (p.1 * p.2) (g (p.1 * p.2)) + (p.1 * p.2) • Ft (p.1 * p.2) (g (p.1 * p.2)) +
        (p.1 * p.2) ^ α • Fx (p.1 * p.2) (g (p.1 * p.2)) (h (p.1 * p.2)))
      (Icc 0 T ×ˢ Icc 0 1) := by
  have hmem : ∀ p ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1, p.1 * p.2 ∈ Icc 0 T :=
    fun _ hp ↦ mul_mem_Icc_of_mem_Icc hp.1 hp.2
  have hmul : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * p.2) (Icc 0 T ×ˢ Icc 0 1) :=
    (continuous_fst.mul continuous_snd).continuousOn
  have hg_c := hg_cont.comp hmul hmem; have hh_c := hh_cont.comp hmul hmem
  exact ((continuousOn_const.smul (hF_cont.comp (hmul.prodMk hg_c) fun p hp ↦
    ⟨hmem p hp, mem_univ _⟩)).add (hmul.smul (hFt_cont.comp (hmul.prodMk hg_c) fun p hp ↦
    ⟨hmem p hp, mem_univ _⟩))).add ((hmul.rpow_const fun _ _ ↦ Or.inr hα0.le).smul
    (isBoundedBilinearMap_apply.continuous.comp_continuousOn ((hFx_cont.comp (hmul.prodMk hg_c)
      fun p hp ↦ ⟨hmem p hp, mem_univ _⟩).prodMk hh_c)))

private lemma continuousOn_picardZStep
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {F Ft : ℝ → E → E} {Fx : ℝ → E → (E →L[ℝ] E)} {g h : ℝ → E} (hα0 : 0 < α)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc 0 T ×ˢ univ))
    (hFx_cont : ContinuousOn (Function.uncurry Fx) (Icc 0 T ×ˢ univ))
    (hg_cont : ContinuousOn g (Icc 0 T)) (hh_cont : ContinuousOn h (Icc 0 T)) :
    ContinuousOn (picardZStep α F Ft Fx g h) (Icc 0 T) := by
  have hψ := continuousOn_picardZStep_inner hα0 hF_cont hFt_cont hFx_cont hg_cont hh_cont
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hψ
  refine continuousOn_const.smul (continuousOn_of_dominated
    (fun t ht ↦ ((continuousOn_one_sub_rpow_Ioo (α - 1)).smul (hψ.comp
      (continuousOn_const.prodMk continuousOn_id) fun u hu ↦
      ⟨ht, Ioo_subset_Icc_self hu⟩)).aestronglyMeasurable measurableSet_Ioo) (fun t ht ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu1.le _), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hB (t, u) ⟨ht, Ioo_subset_Icc_self hu⟩).trans
        (le_max_left B 0)) (Real.rpow_nonneg hu1.le _))
    ((integrableOn_one_sub_rpow_Ioo_zero_one hα0).const_mul (max B 0)) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact continuousOn_const.smul (hψ.comp (continuousOn_id.prodMk continuousOn_const)
    fun t ht ↦ ⟨ht, Ioo_subset_Icc_self hu⟩)

private lemma integrable_picardZStep_integrand
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T t : ℝ} {F Ft : ℝ → E → E} {Fx : ℝ → E → (E →L[ℝ] E)} {g h : ℝ → E} (hα0 : 0 < α)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc 0 T ×ˢ univ))
    (hFx_cont : ContinuousOn (Function.uncurry Fx) (Icc 0 T ×ˢ univ))
    (hg_cont : ContinuousOn g (Icc 0 T)) (hh_cont : ContinuousOn h (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    Integrable (fun u : ℝ ↦ (1 - u) ^ (α - 1) • (α • F (t * u) (g (t * u)) +
      (t * u) • Ft (t * u) (g (t * u)) + (t * u) ^ α • Fx (t * u) (g (t * u)) (h (t * u))))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hcont := (continuousOn_picardZStep_inner hα0 hF_cont hFt_cont hFx_cont hg_cont hh_cont).comp
    (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨ht, hu⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ((integrableOn_one_sub_rpow_Ioo_zero_one hα0).const_mul (max M 0)).mono'
    (((continuousOn_one_sub_rpow_Ioo (α - 1)).smul
      (hcont.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu1.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((hM u (Ioo_subset_Icc_self hu)).trans (le_max_left M 0)) (Real.rpow_nonneg hu1.le _)

private lemma hasDerivAt_riemannLiouvilleIntegral_picard
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T M₁ M₂ : ℝ} {x₀ : E} {F Ft : ℝ → E → E} {Fx : ℝ → E → (E →L[ℝ] E)}
    {g h : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc 0 T ×ˢ univ))
    (hFx_cont : ContinuousOn (Function.uncurry Fx) (Icc 0 T ×ˢ univ))
    (hFt_deriv : ∀ t ∈ Ioo 0 T, ∀ u : E, HasDerivAt (fun s ↦ F s u) (Ft t u) t)
    (hFx_deriv : ∀ t ∈ Icc 0 T, ∀ u : E, HasFDerivAt (F t) (Fx t u) u)
    (hM₁ : ∀ t ∈ Icc 0 T, ∀ u : E, ‖Ft t u‖ ≤ M₁) (hM₂ : ∀ t ∈ Icc 0 T, ∀ u : E, ‖Fx t u‖ ≤ M₂)
    (hg_cont : ContinuousOn g (Icc 0 T)) (hh_cont : ContinuousOn h (Icc 0 T))
    (hg_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt g (t ^ (α - 1) • h t) t) :
    ∀ t ∈ Ioo 0 T, HasDerivAt
      (fun s ↦ x₀ + riemannLiouvilleIntegral α 0 (fun τ ↦ F τ (g τ)) s)
      (t ^ (α - 1) • picardZStep α F Ft Fx g h t) t := by
  intro t₀ ht₀; let φ : ℝ → E := fun τ ↦ F τ (g τ)
  let φ' : ℝ → E := fun τ ↦ Ft τ (g τ) + τ ^ (α - 1) • Fx τ (g τ) (h τ)
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    hF_cont.comp (continuousOn_id.prodMk hg_cont) fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  have hφ_deriv : ∀ τ ∈ Ioo 0 T, HasDerivAt φ (φ' τ) τ := fun τ hτ ↦ by
    refine ((hasFDerivAt_uncurry_of_hasDerivAt_hasFDerivAt hFx_cont hFt_deriv hFx_deriv hτ
      (g τ)).comp τ ((hasDerivAt_id' τ).hasFDerivAt.prodMk
        (hg_deriv τ hτ).hasFDerivAt)).hasDerivAt.congr_deriv ?_
    simp [φ', ContinuousLinearMap.smulRight_apply]
  have hφ'_cont : ContinuousOn φ' (Ioo 0 T) :=
    (hFt_cont.comp (continuousOn_id.prodMk (hg_cont.mono Ioo_subset_Icc_self))
      fun τ hτ ↦ ⟨Ioo_subset_Icc_self hτ, mem_univ _⟩).add
      ((ContinuousOn.rpow_const continuousOn_id fun _ (hτ : _ ∈ Ioo (0 : ℝ) T) ↦
        Or.inl hτ.1.ne').smul (isBoundedBilinearMap_apply.continuous.comp_continuousOn
          ((hFx_cont.comp (continuousOn_id.prodMk (hg_cont.mono Ioo_subset_Icc_self))
            fun τ hτ ↦ ⟨Ioo_subset_Icc_self hτ, mem_univ _⟩).prodMk
            (hh_cont.mono Ioo_subset_Icc_self))))
  let a : ℝ := t₀ / 2; let b : ℝ := (t₀ + T) / 2
  have ha0 : 0 < a := half_pos ht₀.1; have hat₀ : a < t₀ := half_lt_self ht₀.1
  have ht₀b : t₀ < b := by dsimp [b]; linarith [ht₀.2]
  have hbT : b < T := by dsimp [b]; linarith [ht₀.2]
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let G : ℝ → ℝ → E := fun s u ↦ (1 - u) ^ (α - 1) • φ (s * u)
  let G' : ℝ → ℝ → E := fun s u ↦ (1 - u) ^ (α - 1) • (u • φ' (s * u))
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_cont
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (Fx 0 0)).trans (hM₂ 0 ⟨le_rfl, hT.le⟩ 0)
  let C : ℝ := M₁ + a ^ (α - 1) * M₂ * max Mh 0
  have hC_nn : 0 ≤ C := add_nonneg ((norm_nonneg (Ft 0 0)).trans (hM₁ 0 ⟨le_rfl, hT.le⟩ 0))
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg ha0.le _) hM₂_nn) (le_max_right _ _))
  have hG_meas : ∀ᶠ s in 𝓝 t₀, AEStronglyMeasurable (G s) μ := by
    filter_upwards [Ioo_mem_nhds hat₀ ht₀b] with s hs
    exact ((continuousOn_one_sub_rpow_Ioo (α - 1)).smul (hφ_cont.comp (continuousOn_const.mul
      continuousOn_id) fun u hu ↦ mul_mem_Icc_of_mem_Icc ⟨(ha0.trans hs.1).le, (hs.2.trans hbT).le⟩
      (Ioo_subset_Icc_self hu))).aestronglyMeasurable measurableSet_Ioo
  have hG_int : Integrable (G t₀) μ := by
    refine ((integrableOn_one_sub_rpow_Ioo_zero_one hα0).const_mul (max Mφ 0)).mono'
      (((continuousOn_one_sub_rpow_Ioo (α - 1)).smul (hφ_cont.comp (continuousOn_const.mul
        continuousOn_id) fun u hu ↦ mul_mem_Icc_of_mem_Icc (Ioo_subset_Icc_self ht₀)
        (Ioo_subset_Icc_self hu))).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu1.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hMφ (t₀ * u) (mul_mem_Icc_of_mem_Icc
      (Ioo_subset_Icc_self ht₀) (Ioo_subset_Icc_self hu))).trans (le_max_left Mφ 0))
      (Real.rpow_nonneg hu1.le _)
  have hG'_meas : AEStronglyMeasurable (G' t₀) μ :=
    ((continuousOn_one_sub_rpow_Ioo (α - 1)).smul (continuousOn_id.smul
      (hφ'_cont.comp (continuousOn_const.mul continuousOn_id) fun u hu ↦
        ⟨mul_pos ht₀.1 hu.1, (mul_lt_of_lt_one_right ht₀.1 hu.2).trans ht₀.2⟩))
      ).aestronglyMeasurable measurableSet_Ioo
  have hG'_bd : ∀ᵐ u ∂μ, ∀ s ∈ Ioo a b, ‖G' s u‖ ≤ C * (1 - u) ^ (α - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu s hs
    have hs0 : 0 < s := ha0.trans hs.1; have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hsu := mul_mem_Icc_of_mem_Icc ⟨hs0.le, (hs.2.trans hbT).le⟩ (Ioo_subset_Icc_self hu)
    have hpow_le : u * (s * u) ^ (α - 1) ≤ a ^ (α - 1) := by
      rw [Real.mul_rpow hs0.le hu.1.le, mul_left_comm, show u * u ^ (α - 1) = u ^ α by
        conv_lhs => lhs; rw [← Real.rpow_one u]
        rw [← Real.rpow_add hu.1]; congr 1; ring]
      exact (mul_le_mul (Real.rpow_le_rpow_of_nonpos ha0 hs.1.le (by linarith))
        (Real.rpow_le_one hu.1.le hu.2.le hα0.le) (Real.rpow_nonneg hu.1.le _)
        (Real.rpow_nonneg ha0.le _)).trans_eq (mul_one _)
    have hnorm : ‖u • φ' (s * u)‖ ≤ C := by
      dsimp only [φ']; rw [smul_add, smul_smul]
      have h1 : ‖u • Ft (s * u) (g (s * u))‖ ≤ M₁ := by
        rw [norm_smul, Real.norm_of_nonneg hu.1.le]
        exact (mul_le_mul hu.2.le (hM₁ _ hsu _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2 : ‖(u * (s * u) ^ (α - 1)) • Fx (s * u) (g (s * u)) (h (s * u))‖ ≤
          a ^ (α - 1) * (M₂ * max Mh 0) := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hu.1.le (Real.rpow_nonneg hsu.1 _))]
        exact mul_le_mul hpow_le ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
          (hM₂ _ hsu _) ((hMh _ hsu).trans (le_max_left Mh 0)) (norm_nonneg _) hM₂_nn))
          (norm_nonneg _) (Real.rpow_nonneg ha0.le _)
      exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp only [C]; ring)
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu1.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg hu1.le _)
  have hG_diff : ∀ᵐ u ∂μ, ∀ s ∈ Ioo a b, HasDerivAt (G · u) (G' s u) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu s hs
    have hs0 : 0 < s := ha0.trans hs.1
    exact ((hφ_deriv (s * u) ⟨mul_pos hs0 hu.1, (mul_lt_of_lt_one_right hs0 hu.2).trans
      (hs.2.trans hbT)⟩).scomp s (by simpa using (hasDerivAt_id' s).mul_const u)).const_smul
      ((1 - u) ^ (α - 1))
  obtain ⟨hG'_int, hI_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds hat₀ ht₀b) hG_meas hG_int hG'_meas hG'_bd
    ((integrableOn_one_sub_rpow_Ioo_zero_one hα0).const_mul C) hG_diff
  have hpow_deriv : HasDerivAt (fun s : ℝ ↦ s ^ α / Real.Gamma α)
      (α * t₀ ^ (α - 1) / Real.Gamma α) t₀ := by
    simpa only [one_mul] using
      ((hasDerivAt_id' t₀).rpow_const (p := α) (Or.inl ht₀.1.ne')).div_const (Real.Gamma α)
  have hev : (fun s ↦ x₀ + (s ^ α / Real.Gamma α) • ∫ u, G s u ∂μ) =ᶠ[𝓝 t₀]
      (fun s ↦ x₀ + riemannLiouvilleIntegral α 0 φ s) := by
    filter_upwards [Ioo_mem_nhds hat₀ ht₀b] with s hs
    rw [riemannLiouvilleIntegral_eq_rpow_smul_integral_Ioo_zero_one (ha0.trans hs.1) φ]
  refine (((hpow_deriv.smul hI_deriv).const_add x₀).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hI_int_smul : Integrable (fun u : ℝ ↦ (t₀ ^ (α - 1) * (Real.Gamma α)⁻¹) •
      ((1 - u) ^ (α - 1) • (α • φ (t₀ * u)))) μ :=
    (hG_int.smul (t₀ ^ (α - 1) * (Real.Gamma α)⁻¹ * α)).congr (Eventually.of_forall fun u ↦ by
      dsimp only [G, Pi.smul_apply]; rw [smul_smul, smul_smul, smul_smul]; congr 1; ring)
  have hG_eq1 : (α * t₀ ^ (α - 1) / Real.Gamma α) • ∫ u, G t₀ u ∂μ =
      ∫ u, (t₀ ^ (α - 1) * (Real.Gamma α)⁻¹) • ((1 - u) ^ (α - 1) • (α • φ (t₀ * u))) ∂μ := by
    rw [← integral_smul]; refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [G, Pi.smul_apply]; rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
  have hG_eq2 : (t₀ ^ α / Real.Gamma α) • ∫ u, G' t₀ u ∂μ =
      ∫ u, (t₀ ^ (α - 1) * (Real.Gamma α)⁻¹) • (t₀ • G' t₀ u) ∂μ := by
    have hpow : t₀ ^ α = t₀ ^ (α - 1) * t₀ := by
      conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add ht₀.1, Real.rpow_one]
    rw [← integral_smul, show t₀ ^ α / Real.Gamma α = (t₀ ^ (α - 1) * (Real.Gamma α)⁻¹) * t₀ by
      rw [hpow, div_eq_mul_inv]; ring]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ mul_smul _ t₀ _)
  have h2_int : Integrable (fun u : ℝ ↦
      (t₀ ^ (α - 1) * (Real.Gamma α)⁻¹) • (t₀ • G' t₀ u)) μ := (hG'_int.smul t₀).smul _
  rw [add_comm, hG_eq1, hG_eq2, ← integral_add hI_int_smul h2_int]
  dsimp only [picardZStep]; rw [← integral_smul, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  dsimp only [G', φ, φ']; simp only [smul_add, smul_smul]; rw [add_assoc]
  congr 1; · congr 1; ring
  · congr 1; · congr 1; ring
    · congr 1; rw [show (t₀ * u) ^ α = t₀ * (u * (t₀ * u) ^ (α - 1)) by
        conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add (mul_pos ht₀.1 hu.1),
          Real.rpow_one]
        ring]; ring

private lemma inv_gamma_mul_integral_rpow_le
    {α T M t : ℝ} {h : ℝ → ℝ} (hα0 : 0 < α) (hM : 0 ≤ M) (ht : t ∈ Icc 0 T)
    (hh_cont : ContinuousOn h (Icc 0 T)) (hh_nn : ∀ s ∈ Icc 0 T, 0 ≤ h s) :
    Integrable (fun u : ℝ ↦ (1 - u) ^ (α - 1) * ((t * u) ^ α * M * h (t * u)))
        (volume.restrict (Ioo 0 1)) ∧
      (Real.Gamma α)⁻¹ * ∫ u in Ioo (0 : ℝ) 1,
          (1 - u) ^ (α - 1) * ((t * u) ^ α * M * h (t * u)) ≤
        M * riemannLiouvilleIntegral α 0 h t := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact ⟨Integrable.congr (integrable_zero ℝ ℝ μ)
        (Eventually.of_forall fun _ ↦ by simp [Real.zero_rpow hα0.ne']),
      by simp [riemannLiouvilleIntegral_same, Real.zero_rpow hα0.ne']⟩
  · obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_cont
    have hh_comp : ContinuousOn (fun u : ℝ ↦ h (t * u)) (Ioo 0 1) :=
      hh_cont.comp (continuousOn_const.mul continuousOn_id)
        fun u hu ↦ mul_mem_Icc_of_mem_Icc ht (Ioo_subset_Icc_self hu)
    have hint_lhs : Integrable (fun u : ℝ ↦
        (1 - u) ^ (α - 1) * ((t * u) ^ α * M * h (t * u))) μ := by
      refine ((integrableOn_one_sub_rpow_Ioo_zero_one hα0).const_mul
          (T ^ α * M * max Mh 0)).mono' (((continuousOn_one_sub_rpow_Ioo (α - 1)).mul
          ((((continuousOn_const.mul continuousOn_id).rpow_const fun _ _ ↦ Or.inr hα0.le).mul
            continuousOn_const).mul hh_comp)).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have htu := mul_mem_Icc_of_mem_Icc ht (Ioo_subset_Icc_self hu)
      have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu1.le _) (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg htu.1 _) hM) (hh_nn _ htu))), mul_comm (T ^ α * M * max Mh 0)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow htu.1 htu.2 hα0.le) hM) ((Real.norm_of_nonneg (hh_nn _ htu) ▸
        hMh _ htu).trans (le_max_left Mh 0)) (hh_nn _ htu) (mul_nonneg
        (Real.rpow_nonneg (ht.1.trans ht.2) _) hM)) (Real.rpow_nonneg hu1.le _)
    have hdom_rhs :
        Integrable (fun u : ℝ ↦ (t ^ α * M) * ((1 - u) ^ (α - 1) * h (t * u))) μ := by
      refine ((integrableOn_one_sub_rpow_Ioo_zero_one hα0).const_mul
          (t ^ α * M * max Mh 0)).mono' ((continuousOn_const.mul
          ((continuousOn_one_sub_rpow_Ioo (α - 1)).mul hh_comp)).aestronglyMeasurable
          measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
      have htu := mul_mem_Icc_of_mem_Icc ht (Ioo_subset_Icc_self hu)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) hM)
        (mul_nonneg (Real.rpow_nonneg hu1.le _) (hh_nn _ htu)))]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((Real.norm_of_nonneg
        (hh_nn _ htu) ▸ hMh _ htu).trans (le_max_left Mh 0)) (Real.rpow_nonneg hu1.le _))
        (mul_nonneg (Real.rpow_nonneg ht0.le _) hM)).trans_eq (by ring)
    have hle : ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (α - 1) * ((t * u) ^ α * M * h (t * u)) ≤
        (t ^ α * M) * ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (α - 1) * h (t * u) := by
      rw [← integral_const_mul]; refine integral_mono_ae hint_lhs hdom_rhs ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have htu := mul_mem_Icc_of_mem_Icc ht (Ioo_subset_Icc_self hu)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow htu.1 (mul_le_of_le_one_right ht0.le hu.2.le) hα0.le) hM)
        (hh_nn _ htu)) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)).trans_eq (by ring)
    refine ⟨hint_lhs, (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hGα.le)).trans_eq ?_⟩
    rw [riemannLiouvilleIntegral_eq_rpow_smul_integral_Ioo_zero_one ht0]; simp [smul_eq_mul]; ring

private lemma nat_add_one_le_two_pow (m : ℕ) : (m + 1 : ℝ) ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k _ =>
    push_cast; rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]

private lemma summable_const_mul_pow_div_gamma {α β C R : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ C * R ^ n / Real.Gamma ((n : ℝ) * α + β) := by
  refine ((Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα)
    (β : ℂ) (R := R) hR).mul_left C).congr fun n ↦ ?_
  have harg : (α : ℂ) * n + (β : ℂ) = (((n : ℝ) * α + β : ℝ) : ℂ) := by push_cast; ring
  have hG : 0 < Real.Gamma ((n : ℝ) * α + β) := Real.Gamma_pos_of_pos (by positivity)
  rw [harg, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hG.le]; ring

private lemma tendstoUniformlyOn_of_diff_bound
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {s : Set ℝ} {seq : ℕ → ℝ → E} {a : ℕ → ℝ} (ha : Summable a)
    (hbd : ∀ n : ℕ, ∀ t ∈ s, ‖seq (n + 1) t - seq n t‖ ≤ a n) :
    TendstoUniformlyOn seq
      (fun t ↦ seq 0 t + ∑' n : ℕ, (seq (n + 1) t - seq n t)) atTop s := by
  have htail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, a (k + N)) atTop (𝓝 0) := by
    simpa only [sub_self] using ((tendsto_const_nhds (x := ∑' k : ℕ, a k)).sub
      ha.hasSum.tendsto_sum_nat).congr' (Eventually.of_forall fun N ↦
        (eq_sub_of_add_eq' (ha.sum_add_tsum_nat_add N)).symm)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [htail.eventually (by simpa only [sub_self] using gt_mem_nhds hε)] with N hN t ht
  have htele : seq 0 t + ∑ k ∈ Finset.range N, (seq (k + 1) t - seq k t) = seq N t := by
    clear hN; induction N with
    | zero => simp
    | succ k ihk => rw [Finset.sum_range_succ, ← add_assoc, ihk]; abel
  rw [dist_eq_norm, show seq 0 t + ∑' n : ℕ, (seq (n + 1) t - seq n t) - seq N t =
      ∑' k : ℕ, (seq (k + N + 1) t - seq (k + N) t) by
    rw [← (ha.of_norm_bounded fun n ↦ hbd n t ht).sum_add_tsum_nat_add N, ← add_assoc, htele,
      add_sub_cancel_left]]
  have hs2 : Summable fun k : ℕ ↦ a (k + N) := ha.comp_injective (add_left_injective N)
  have hs1 : Summable fun k : ℕ ↦ ‖seq (k + N + 1) t - seq (k + N) t‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hbd (k + N) t ht) hs2
  exact ((norm_tsum_le_tsum_norm hs1).trans
    (hs1.tsum_le_tsum (fun k ↦ hbd (k + N) t ht) hs2)).trans_lt hN

private lemma rpow_nat_mul_eq {t α : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (t ^ α) ^ n = t ^ ((n : ℝ) * α) := by
  rw [← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht, mul_comm]

private lemma riemannLiouvilleIntegral_mul_rpow_nat_mul
    {α : ℝ} (hα0 : 0 < α) (n : ℕ) {t : ℝ} (ht : 0 < t) (c : ℝ) :
    riemannLiouvilleIntegral α 0 (fun s : ℝ ↦ c * s ^ ((n : ℝ) * α)) t =
      c * Real.Gamma ((n : ℝ) * α + 1) * t ^ ((n + 1 : ℕ) * α) /
        Real.Gamma ((n + 1 : ℕ) * α + 1) := by
  have hrl := riemannLiouvilleIntegral_sub_rpow hα0 (a := (0 : ℝ)) (β := (n : ℝ) * α)
    (by linarith [mul_nonneg (Nat.cast_nonneg n) hα0.le]) ht
  simp only [sub_zero] at hrl
  change riemannLiouvilleIntegral α 0 (c • fun s : ℝ ↦ s ^ ((n : ℝ) * α)) t = _
  rw [riemannLiouvilleIntegral_const_smul, hrl, smul_eq_mul,
    show α + (n : ℝ) * α + 1 = (↑(n + 1) : ℝ) * α + 1 by push_cast; ring,
    show α + (n : ℝ) * α = (↑(n + 1) : ℝ) * α by push_cast; ring]
  ring

/-- **Global $C^1(0, T)$ Picard existence and uniqueness for nonlinear Caputo Cauchy problems**:
on a real Banach space $E$, for $0 < \alpha < 1$, $T > 0$, $x_0 \in E$, and globally bounded,
spatially Lipschitz $C^1$ nonlinearity $(F, F_t, F_x)$ on $[0, T] \times E$, there exists a unique
continuous solution $x$ on $[0, T]$ with $x(0) = x_0$ solving the equivalent Volterra integral
equation $x(t) = x_0 + (I_{0^+}^\alpha F(\cdot, x(\cdot)))(t)$ on $[0, T]$. Moreover, $x$ is
$C^1$ on $(0, T)$ with derivative $x'(t) = t^{\alpha - 1} z(t)$ for some $z$ continuous on
$[0, T]$, and solves the Caputo differential equation ${}^C D_{0^+}^\alpha x(t) = F(t, x(t))$
for all $t \in (0, T)$. -/
theorem existsUnique_caputo_sol_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T M₀ M₁ M₂ L₀ L₁ L₂ : ℝ} {x₀ : E}
    {F Ft : ℝ → E → E} {Fx : ℝ → E → (E →L[ℝ] E)}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc 0 T ×ˢ univ))
    (hFx_cont : ContinuousOn (Function.uncurry Fx) (Icc 0 T ×ˢ univ))
    (hFt_deriv : ∀ t ∈ Ioo 0 T, ∀ u : E, HasDerivAt (fun s ↦ F s u) (Ft t u) t)
    (hFx_deriv : ∀ t ∈ Icc 0 T, ∀ u : E, HasFDerivAt (F t) (Fx t u) u)
    (hM₀ : ∀ t ∈ Icc 0 T, ∀ u : E, ‖F t u‖ ≤ M₀)
    (hM₁ : ∀ t ∈ Icc 0 T, ∀ u : E, ‖Ft t u‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Icc 0 T, ∀ u : E, ‖Fx t u‖ ≤ M₂)
    (hL₀ : ∀ t ∈ Icc 0 T, ∀ u v : E, ‖F t u - F t v‖ ≤ L₀ * ‖u - v‖)
    (hL₁ : ∀ t ∈ Icc 0 T, ∀ u v : E, ‖Ft t u - Ft t v‖ ≤ L₁ * ‖u - v‖)
    (hL₂ : ∀ t ∈ Icc 0 T, ∀ u v : E, ‖Fx t u - Fx t v‖ ≤ L₂ * ‖u - v‖) :
    ∃ x : ℝ → E, ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, x t = x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ F s (x s)) t) ∧
      (∃ z : ℝ → E, ContinuousOn z (Icc 0 T) ∧
        ∀ t ∈ Ioo 0 T, HasDerivAt x (t ^ (α - 1) • z t) t) ∧
      (∀ t ∈ Ioo 0 T, caputoDeriv α 0 x t = F t (x t)) ∧
      (∀ y : ℝ → E, ContinuousOn y (Icc 0 T) → y 0 = x₀ →
        (∀ t ∈ Icc 0 T, y t = x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ F s (y s)) t) →
        EqOn y x (Icc 0 T)) := by
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (F 0 0)).trans (hM₀ 0 ⟨le_rfl, hT.le⟩ 0)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (Ft 0 0)).trans (hM₁ 0 ⟨le_rfl, hT.le⟩ 0)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (Fx 0 0)).trans (hM₂ 0 ⟨le_rfl, hT.le⟩ 0)
  let L₀' : ℝ := max L₀ 0; let L₁' : ℝ := max L₁ 0; let L₂' : ℝ := max L₂ 0
  have hL₀' : ∀ t ∈ Icc 0 T, ∀ u v : E, ‖F t u - F t v‖ ≤ L₀' * ‖u - v‖ := fun t ht u v ↦
    (hL₀ t ht u v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hL₁' : ∀ t ∈ Icc 0 T, ∀ u v : E, ‖Ft t u - Ft t v‖ ≤ L₁' * ‖u - v‖ := fun t ht u v ↦
    (hL₁ t ht u v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hL₂' : ∀ t ∈ Icc 0 T, ∀ u v : E, ‖Fx t u - Fx t v‖ ≤ L₂' * ‖u - v‖ := fun t ht u v ↦
    (hL₂ t ht u v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let seq : ℕ → (ℝ → E) × (ℝ → E) := Nat.rec (fun _ ↦ x₀, fun _ ↦ 0) fun _ p ↦
    (fun t ↦ x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ F s (p.1 s)) t,
     picardZStep α F Ft Fx p.1 p.2)
  let xSeq : ℕ → ℝ → E := fun n ↦ (seq n).1; let zSeq : ℕ → ℝ → E := fun n ↦ (seq n).2
  have hx0 : ∀ n : ℕ, xSeq n 0 = x₀ := fun n ↦ by cases n <;> simp [xSeq, seq]
  have hseq_reg : ∀ n : ℕ, ContinuousOn (xSeq n) (Icc 0 T) ∧ ContinuousOn (zSeq n) (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt (xSeq n) (t ^ (α - 1) • zSeq n t) t) := fun n ↦ by
    induction n with
    | zero => exact ⟨continuousOn_const, continuousOn_const, fun t _ ↦ by
        simpa [xSeq, zSeq, seq] using hasDerivAt_const t x₀⟩
    | succ n ih =>
      rcases ih with ⟨hxc, hzc, hxd⟩
      exact ⟨continuousOn_const.add (continuousOn_riemannLiouvilleIntegral hα0 hT.le
          (hF_cont.comp (continuousOn_id.prodMk hxc) fun s hs ↦ ⟨hs, mem_univ _⟩)),
        continuousOn_picardZStep hα0 hF_cont hFt_cont hFx_cont hxc hzc,
        hasDerivAt_riemannLiouvilleIntegral_picard hα0 hα1 hT hF_cont hFt_cont hFx_cont
          hFt_deriv hFx_deriv hM₁ hM₂ hxc hzc hxd⟩
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
  let A : ℝ := M₀ / Real.Gamma α + T * M₁ / Real.Gamma (α + 1); have hA_nn : 0 ≤ A := by positivity
  have hz_step_bound : ∀ g h : ℝ → E, ContinuousOn g (Icc 0 T) →
      ContinuousOn h (Icc 0 T) → ∀ t ∈ Icc 0 T, ‖picardZStep α F Ft Fx g h t‖ ≤
        A + M₂ * riemannLiouvilleIntegral α 0 (fun s ↦ ‖h s‖) t := by
    intro g h _ hh_cont t ht; let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    have hdom1 := (integrableOn_one_sub_rpow_Ioo_zero_one hα0).const_mul (α * M₀ + T * M₁)
    obtain ⟨hdom2, hint2⟩ := inv_gamma_mul_integral_rpow_le hα0 hM₂_nn ht hh_cont.norm
      fun _ _ ↦ norm_nonneg _
    have hnorm_int : ‖∫ u, (1 - u) ^ (α - 1) • (α • F (t * u) (g (t * u)) +
        (t * u) • Ft (t * u) (g (t * u)) + (t * u) ^ α • Fx (t * u) (g (t * u)) (h (t * u)))
          ∂μ‖ ≤ ∫ u, ((α * M₀ + T * M₁) * (1 - u) ^ (α - 1) +
        (1 - u) ^ (α - 1) * ((t * u) ^ α * M₂ * ‖h (t * u)‖)) ∂μ := by
      refine norm_integral_le_of_norm_le (hdom1.add hdom2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
      have htu := mul_mem_Icc_of_mem_Icc ht (Ioo_subset_Icc_self hu)
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu1.le _)]
      have h1 : ‖α • F (t * u) (g (t * u))‖ ≤ α * M₀ := by
        rw [norm_smul, Real.norm_of_nonneg hα0.le]
        exact mul_le_mul_of_nonneg_left (hM₀ _ htu _) hα0.le
      have h2 : ‖(t * u) • Ft (t * u) (g (t * u))‖ ≤ T * M₁ := by
        rw [norm_smul, Real.norm_of_nonneg htu.1]
        exact mul_le_mul htu.2 (hM₁ _ htu _) (norm_nonneg _) hT.le
      have h3 : ‖(t * u) ^ α • Fx (t * u) (g (t * u)) (h (t * u))‖ ≤
          (t * u) ^ α * M₂ * ‖h (t * u)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg htu.1 _), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hM₂ _ htu _) (norm_nonneg _))) (Real.rpow_nonneg htu.1 _)
      exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3))
        (Real.rpow_nonneg hu1.le _)).trans_eq (by ring)
    have hint1 : (Real.Gamma α)⁻¹ * ∫ u, (α * M₀ + T * M₁) * (1 - u) ^ (α - 1) ∂μ = A := by
      rw [integral_const_mul, integral_one_sub_rpow_Ioo_zero_one hα0]
      dsimp [A]; rw [Real.Gamma_add_one hα0.ne']; field_simp [hα0.ne', hGα.ne']
    dsimp [picardZStep]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hGα.le)]
    exact ((mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr hGα.le)).trans_eq
      (by rw [integral_add hdom1 hdom2, mul_add])).trans (add_le_add hint1.le hint2)
  have hz_series_bound : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖zSeq n t‖ ≤
      A * ∑ k ∈ Finset.range (n + 1), (M₂ * t ^ α) ^ k / Real.Gamma (k * α + 1) := fun n ↦ by
    induction n with
    | zero => intro t _; simp [zSeq, seq, hA_nn]
    | succ n ih =>
      intro t ht
      have hstep := hz_step_bound (xSeq n) (zSeq n) (hseq_reg n).1 (hseq_reg n).2.1 t ht
      rcases ht.1.eq_or_lt with rfl | ht0
      · rw [riemannLiouvilleIntegral_same, mul_zero, add_zero] at hstep
        refine hstep.trans (le_mul_of_one_le_right hA_nn ?_); rw [Finset.sum_range_succ']
        exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by simp)
      · have hrl_mono := riemannLiouvilleIntegral_mono_on hα0
          (ContinuousOn.riemannLiouvilleIntegrable hα0
            ((hseq_reg n).2.1.norm.mono (Icc_subset_Icc_right ht.2)))
          (ContinuousOn.riemannLiouvilleIntegrable hα0 (continuousOn_const.mul
            (continuousOn_finsetSum _ fun k _ ↦ ((continuousOn_const.mul
              (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα0.le)).pow k).div_const _)))
          (fun s hs ↦ ih s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
        have hterm_int : ∀ k ∈ Finset.range (n + 1),
            IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) *
              ((M₂ * s ^ α) ^ k / Real.Gamma (k * α + 1))) (Ioo 0 t) := fun k _ ↦ by
          simpa [smul_eq_mul] using riemannLiouvilleIntegrable_iff.mp
            (ContinuousOn.riemannLiouvilleIntegrable hα0 (((continuousOn_const.mul
              (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα0.le)).pow k).div_const _))
        have hrl_sum : riemannLiouvilleIntegral α 0 (fun s : ℝ ↦
              A * ∑ k ∈ Finset.range (n + 1), (M₂ * s ^ α) ^ k / Real.Gamma (k * α + 1)) t =
            A * ∑ k ∈ Finset.range (n + 1),
              M₂ ^ k * t ^ ((k + 1 : ℕ) * α) / Real.Gamma ((k + 1 : ℕ) * α + 1) := by
          rw [riemannLiouvilleIntegral_def, show (∫ s in Ioo (0 : ℝ) t,
              ((t - s) ^ (α - 1) / Real.Gamma α) • (A * ∑ k ∈ Finset.range (n + 1),
                (M₂ * s ^ α) ^ k / Real.Gamma (k * α + 1))) = A * ∫ s in Ioo (0 : ℝ) t,
              ∑ k ∈ Finset.range (n + 1), ((t - s) ^ (α - 1) / Real.Gamma α) *
                ((M₂ * s ^ α) ^ k / Real.Gamma (k * α + 1)) by
              rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo
                fun s _ ↦ by rw [smul_eq_mul, mul_left_comm, Finset.mul_sum],
            integral_finsetSum _ hterm_int]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hGk : 0 < Real.Gamma ((k : ℝ) * α + 1) := Real.Gamma_pos_of_pos (by positivity)
          rw [show (∫ s in Ioo (0 : ℝ) t, ((t - s) ^ (α - 1) / Real.Gamma α) *
                ((M₂ * s ^ α) ^ k / Real.Gamma (k * α + 1))) = riemannLiouvilleIntegral α 0
                (fun s : ℝ ↦ (M₂ ^ k / Real.Gamma (k * α + 1)) * s ^ ((k : ℝ) * α)) t by
              rw [riemannLiouvilleIntegral_def]; exact setIntegral_congr_fun measurableSet_Ioo
                fun s hs ↦ by rw [smul_eq_mul, mul_pow, rpow_nat_mul_eq hs.1.le]; ring,
            riemannLiouvilleIntegral_mul_rpow_nat_mul hα0 k ht0]; field_simp [hGk.ne']
        have hM₂_sum : M₂ * (A * ∑ k ∈ Finset.range (n + 1),
              M₂ ^ k * t ^ ((k + 1 : ℕ) * α) / Real.Gamma ((k + 1 : ℕ) * α + 1)) =
            A * ∑ k ∈ Finset.range (n + 1),
              (M₂ * t ^ α) ^ (k + 1) / Real.Gamma ((k + 1 : ℕ) * α + 1) := by
          rw [mul_left_comm, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_div_assoc', mul_pow, pow_succ', rpow_nat_mul_eq ht0.le]; ring
        refine (hstep.trans (add_le_add_right (mul_le_mul_of_nonneg_left
          (hrl_mono.trans_eq hrl_sum) hM₂_nn) A)).trans_eq ?_
        rw [hM₂_sum, add_comm, ← mul_add_one]; congr 1
        symm; rw [Finset.sum_range_succ', add_comm]
        simp only [pow_zero, Nat.cast_zero, zero_mul, zero_add, Real.Gamma_one, div_one,
          Nat.cast_add, Nat.cast_one]; ring
  let R₀ : ℝ := A * Real.mittagLeffler α 1 (M₂ * T ^ α)
  have hR₀_nn : 0 ≤ R₀ :=
    mul_nonneg hA_nn (Real.mittagLeffler_pos hα0 one_pos (by positivity)).le
  have hz_unif_bound : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖zSeq n t‖ ≤ R₀ := fun n t ht ↦ by
    have hsum := Real.hasSum_mittagLeffler hα0 1 (M₂ * T ^ α)
    refine (hz_series_bound n t ht).trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum
      fun k _ ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hM₂_nn
        (Real.rpow_nonneg ht.1 _)) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2
        hα0.le) hM₂_nn) k) (Real.Gamma_pos_of_pos (by positivity)).le).trans (by
      rw [← hsum.tsum_eq, Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm (k : ℝ) α]]
      exact hsum.summable.sum_le_tsum (Finset.range (n + 1)) fun k _ ↦ by positivity)) hA_nn)
  let K : ℝ := max L₀' (max M₂ 1)
  have hK_pos : 0 < K := by positivity
  have hL₀'_le : L₀' ≤ K := le_max_left _ _
  have hM₂_le : M₂ ≤ K := (le_max_left M₂ 1).trans (le_max_right _ _)
  have hx_diff_bound : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖xSeq (n + 1) t - xSeq n t‖ ≤
      M₀ * K ^ n * t ^ ((n + 1 : ℕ) * α) / Real.Gamma ((n + 1 : ℕ) * α + 1) := fun n ↦ by
    induction n with
    | zero =>
      intro t ht; simp only [zero_add, pow_zero, mul_one, Nat.cast_one, one_mul]
      rw [show xSeq 1 t - xSeq 0 t = riemannLiouvilleIntegral α 0 (fun s ↦ F s x₀) t by
        simp [xSeq, seq]]
      simpa using norm_riemannLiouvilleIntegral_le hα0 ht.1 (E := E) (M := M₀)
        (fun s hs ↦ hM₀ s ⟨hs.1.le, hs.2.le.trans ht.2⟩ x₀)
    | succ n ih =>
      intro t ht
      have hdiff : xSeq (n + 2) t - xSeq (n + 1) t =
          riemannLiouvilleIntegral α 0 (fun s ↦ F s (xSeq (n + 1) s) - F s (xSeq n s)) t := by
        change (x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ F s (xSeq (n + 1) s)) t) -
            (x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ F s (xSeq n s)) t) = _
        rw [add_sub_add_left_eq_sub]
        exact (riemannLiouvilleIntegral_sub
          (ContinuousOn.riemannLiouvilleIntegrable hα0 ((hF_cont.comp (continuousOn_id.prodMk
            (hseq_reg (n + 1)).1) fun s hs ↦ ⟨hs, mem_univ _⟩).mono (Icc_subset_Icc_right ht.2)))
          (ContinuousOn.riemannLiouvilleIntegrable hα0 ((hF_cont.comp (continuousOn_id.prodMk
            (hseq_reg n).1) fun s hs ↦ ⟨hs, mem_univ _⟩).mono
            (Icc_subset_Icc_right ht.2)))).symm
      rcases ht.1.eq_or_lt with rfl | ht0
      · simp only [hdiff, riemannLiouvilleIntegral_same, norm_zero]; positivity
      · have hdom_i : IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) *
            ((M₀ * K ^ (n + 1) / Real.Gamma ((n + 1 : ℕ) * α + 1)) * s ^ ((n + 1 : ℕ) * α)))
            (Ioo 0 t) := by
          simpa only [smul_eq_mul, Pi.mul_apply, id_eq] using riemannLiouvilleIntegrable_iff.mp
            (ContinuousOn.riemannLiouvilleIntegrable hα0 (continuousOn_const.mul
              (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity))))
        have hGn : 0 < Real.Gamma ((↑(n + 1) : ℝ) * α + 1) :=
          Real.Gamma_pos_of_pos (by positivity)
        have hnorm_le : ‖xSeq (n + 2) t - xSeq (n + 1) t‖ ≤ riemannLiouvilleIntegral α 0
            (fun s : ℝ ↦ (M₀ * K ^ (n + 1) / Real.Gamma ((n + 1 : ℕ) * α + 1)) *
              s ^ ((n + 1 : ℕ) * α)) t := by
          rw [hdiff, riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
          refine norm_integral_le_of_norm_le hdom_i ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
          rw [norm_smul, Real.norm_eq_abs, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hGα, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (((hL₀' s hsT _ _).trans (mul_le_mul hL₀'_le (ih s hsT)
            (norm_nonneg _) hK_pos.le)).trans_eq (by rw [pow_succ']; ring))
            (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hGα.le)
        have hrl := riemannLiouvilleIntegral_mul_rpow_nat_mul hα0 (n + 1) ht0
          (M₀ * K ^ (n + 1) / Real.Gamma ((n + 1 : ℕ) * α + 1))
        push_cast at hnorm_le hrl ⊢
        exact (hnorm_le.trans_eq hrl).trans_eq (by field_simp [hGn.ne'])
  let B : ℝ := (L₀' * M₀ / Real.Gamma α + T * L₁' * M₀ / Real.Gamma (α + 1) +
    T ^ α * L₂' * R₀ * M₀ / Real.Gamma (α + 1)) / K
  let C₁ : ℝ := max R₀ B; have hR₀_le : R₀ ≤ C₁ := le_max_left R₀ B
  have hB_le : B ≤ C₁ := le_max_right R₀ B; have hC₁_nn : 0 ≤ C₁ := hR₀_nn.trans hR₀_le
  have hz_diff_bound : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖zSeq (n + 1) t - zSeq n t‖ ≤
      C₁ * (n + 1 : ℝ) * (K * t ^ α) ^ n / Real.Gamma ((n : ℝ) * α + 1) := fun n ↦ by
    induction n with
    | zero => intro t ht; rw [show zSeq 0 t = 0 from rfl, sub_zero]
              simpa using (hz_unif_bound 1 t ht).trans hR₀_le
    | succ n ih =>
      intro t ht; have ht0_le : 0 ≤ t := ht.1
      let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
      have hint_seq (m : ℕ) := integrable_picardZStep_integrand hα0 hF_cont hFt_cont hFx_cont
        (hseq_reg m).1 (hseq_reg m).2.1 ht
      have hdiff_eq : zSeq (n + 2) t - zSeq (n + 1) t = (Real.Gamma α)⁻¹ •
          ∫ u, ((1 - u) ^ (α - 1) • (α • (F (t * u) (xSeq (n + 1) (t * u)) -
                F (t * u) (xSeq n (t * u))) +
              (t * u) • (Ft (t * u) (xSeq (n + 1) (t * u)) - Ft (t * u) (xSeq n (t * u))) +
              (t * u) ^ α • ((Fx (t * u) (xSeq (n + 1) (t * u)) -
                  Fx (t * u) (xSeq n (t * u))) (zSeq (n + 1) (t * u)) +
                Fx (t * u) (xSeq n (t * u))
                  (zSeq (n + 1) (t * u) - zSeq n (t * u))))) ∂μ := by
        change picardZStep α F Ft Fx (xSeq (n + 1)) (zSeq (n + 1)) t -
            picardZStep α F Ft Fx (xSeq n) (zSeq n) t = _
        dsimp only [picardZStep]; rw [← smul_sub, ← integral_sub (hint_seq (n + 1)) (hint_seq n)]
        refine congr_arg _ (integral_congr_ae (Eventually.of_forall fun u ↦ by
          dsimp; rw [← smul_sub]; congr 1
          simp only [smul_sub, smul_add, sub_apply, map_sub]; abel))
      let Sx : ℝ := M₀ * K ^ n * t ^ ((n + 1 : ℕ) * α) / Real.Gamma ((n + 1 : ℕ) * α + 1)
      let D₁ : ℝ := (α * L₀' + T * L₁' + T ^ α * L₂' * R₀) * Sx
      have hSx_nn : 0 ≤ Sx := (by positivity); have hD₁_nn : 0 ≤ D₁ := by positivity
      have hdom_a := (integrableOn_one_sub_rpow_Ioo_zero_one hα0).const_mul D₁
      have hdz_cont : ContinuousOn (fun s ↦ ‖zSeq (n + 1) s - zSeq n s‖) (Icc 0 T) :=
        ((hseq_reg (n + 1)).2.1.sub (hseq_reg n).2.1).norm
      obtain ⟨hdom_b, hint_b⟩ := inv_gamma_mul_integral_rpow_le hα0 hM₂_nn ht hdz_cont
        fun _ _ ↦ norm_nonneg _
      have hnorm_int : ‖zSeq (n + 2) t - zSeq (n + 1) t‖ ≤
          (Real.Gamma α)⁻¹ * ∫ u, D₁ * (1 - u) ^ (α - 1) ∂μ +
          (Real.Gamma α)⁻¹ * ∫ u, (1 - u) ^ (α - 1) *
            ((t * u) ^ α * M₂ * ‖zSeq (n + 1) (t * u) - zSeq n (t * u)‖) ∂μ := by
        rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hGα.le), ← mul_add,
          ← integral_add hdom_a hdom_b]
        refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (hdom_a.add hdom_b) ?_)
          (inv_nonneg.mpr hGα.le)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
        have htu := mul_mem_Icc_of_mem_Icc ht (Ioo_subset_Icc_self hu)
        have hx_tu : ‖xSeq (n + 1) (t * u) - xSeq n (t * u)‖ ≤ Sx := by
          refine (hx_diff_bound n (t * u) htu).trans ?_
          have hpow := Real.rpow_le_rpow htu.1 (mul_le_of_le_one_right ht0_le hu.2.le)
            (by positivity : 0 ≤ (n + 1 : ℕ) * α)
          have hGn : 0 < Real.Gamma ((↑(n + 1) : ℝ) * α + 1) :=
            Real.Gamma_pos_of_pos (by positivity)
          dsimp only [Sx]; gcongr
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu1.le _)]
        have ht1 : ‖α • (F (t * u) (xSeq (n + 1) (t * u)) - F (t * u) (xSeq n (t * u)))‖ ≤
            α * L₀' * Sx := by
          rw [norm_smul, Real.norm_of_nonneg hα0.le, mul_assoc]
          exact mul_le_mul_of_nonneg_left ((hL₀' _ htu _ _).trans
            (mul_le_mul_of_nonneg_left hx_tu (le_max_right _ _))) hα0.le
        have ht2 : ‖(t * u) • (Ft (t * u) (xSeq (n + 1) (t * u)) -
              Ft (t * u) (xSeq n (t * u)))‖ ≤ T * L₁' * Sx := by
          rw [norm_smul, Real.norm_of_nonneg htu.1, mul_assoc T L₁' Sx]
          exact mul_le_mul htu.2 ((hL₁' _ htu _ _).trans (mul_le_mul_of_nonneg_left hx_tu
            (le_max_right _ _))) (norm_nonneg _) hT.le
        have ht3 : ‖(t * u) ^ α • ((Fx (t * u) (xSeq (n + 1) (t * u)) -
                Fx (t * u) (xSeq n (t * u))) (zSeq (n + 1) (t * u)) +
              Fx (t * u) (xSeq n (t * u)) (zSeq (n + 1) (t * u) - zSeq n (t * u)))‖ ≤
            T ^ α * L₂' * R₀ * Sx +
              (t * u) ^ α * M₂ * ‖zSeq (n + 1) (t * u) - zSeq n (t * u)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg htu.1 _)]
          have hA3 : ‖(Fx (t * u) (xSeq (n + 1) (t * u)) - Fx (t * u) (xSeq n (t * u)))
                (zSeq (n + 1) (t * u))‖ ≤ L₂' * R₀ * Sx :=
            ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((hL₂' _ htu _ _).trans
              (mul_le_mul_of_nonneg_left hx_tu (le_max_right _ _))) (hz_unif_bound (n + 1)
              (t * u) htu) (norm_nonneg _) (by positivity))).trans_eq (by ring)
          have hB3 : ‖Fx (t * u) (xSeq n (t * u)) (zSeq (n + 1) (t * u) - zSeq n (t * u))‖ ≤
              M₂ * ‖zSeq (n + 1) (t * u) - zSeq n (t * u)‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hM₂ _ htu _) (norm_nonneg _))
          refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hA3 hB3))
            (Real.rpow_nonneg htu.1 _)).trans ?_
          rw [mul_add]; exact add_le_add ((mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow htu.1 htu.2 hα0.le) (by positivity)).trans_eq (by ring))
            (le_of_eq (mul_assoc _ _ _).symm)
        have hsum_le : ‖α • (F (t * u) (xSeq (n + 1) (t * u)) - F (t * u) (xSeq n (t * u))) +
              (t * u) • (Ft (t * u) (xSeq (n + 1) (t * u)) - Ft (t * u) (xSeq n (t * u))) +
              (t * u) ^ α • ((Fx (t * u) (xSeq (n + 1) (t * u)) -
                  Fx (t * u) (xSeq n (t * u))) (zSeq (n + 1) (t * u)) +
                Fx (t * u) (xSeq n (t * u)) (zSeq (n + 1) (t * u) - zSeq n (t * u)))‖ ≤
            D₁ + (t * u) ^ α * M₂ * ‖zSeq (n + 1) (t * u) - zSeq n (t * u)‖ := by
          have hadd := (norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
          dsimp only [D₁]; linarith
        exact (mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hu1.le _)).trans_eq (by ring)
      have hterm_a : (Real.Gamma α)⁻¹ * ∫ u, D₁ * (1 - u) ^ (α - 1) ∂μ ≤
          C₁ * (K * t ^ α) ^ (n + 1) / Real.Gamma ((n + 1 : ℕ) * α + 1) := by
        rw [integral_const_mul, integral_one_sub_rpow_Ioo_zero_one hα0,
          show (Real.Gamma α)⁻¹ * (D₁ * (1 / α)) = B * K ^ (n + 1) * t ^ ((n + 1 : ℕ) * α) /
            Real.Gamma ((n + 1 : ℕ) * α + 1) by
            dsimp only [D₁, Sx, B]; rw [Real.Gamma_add_one hα0.ne']
            field_simp [hα0.ne', hGα.ne', hK_pos.ne']; ring,
          mul_pow, rpow_nat_mul_eq ht0_le, ← mul_assoc C₁]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          hB_le (pow_nonneg hK_pos.le _)) (Real.rpow_nonneg ht0_le _))
          (Real.Gamma_pos_of_pos (by positivity)).le
      have hterm_b : M₂ * riemannLiouvilleIntegral α 0 (fun s ↦ ‖zSeq (n + 1) s - zSeq n s‖) t ≤
          C₁ * (n + 1 : ℝ) * (K * t ^ α) ^ (n + 1) / Real.Gamma ((n + 1 : ℕ) * α + 1) := by
        rcases ht0_le.eq_or_lt with rfl | ht0
        · simp only [riemannLiouvilleIntegral_same, mul_zero, Real.zero_rpow hα0.ne',
            zero_pow (Nat.succ_ne_zero n), zero_div, le_refl]
        · have hGn : 0 < Real.Gamma ((n : ℝ) * α + 1) := Real.Gamma_pos_of_pos (by positivity)
          have hmono := riemannLiouvilleIntegral_mono_on hα0
            (ContinuousOn.riemannLiouvilleIntegrable hα0
              (hdz_cont.mono (Icc_subset_Icc_right ht.2)))
            (ContinuousOn.riemannLiouvilleIntegrable hα0 ((continuousOn_const.mul
              ((continuousOn_const.mul (continuousOn_id.rpow_const
                fun _ _ ↦ Or.inr hα0.le)).pow n)).div_const _))
            (fun s hs ↦ ih s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
          have hrl_eval : riemannLiouvilleIntegral α 0 (fun s : ℝ ↦
                C₁ * (n + 1 : ℝ) * (K * s ^ α) ^ n / Real.Gamma ((n : ℝ) * α + 1)) t =
              C₁ * (n + 1 : ℝ) * K ^ n * t ^ ((n + 1 : ℕ) * α) /
                Real.Gamma ((n + 1 : ℕ) * α + 1) := by
            rw [riemannLiouvilleIntegral_congr (g := fun s : ℝ ↦
                (C₁ * (n + 1 : ℝ) * K ^ n / Real.Gamma ((n : ℝ) * α + 1)) * s ^ ((n : ℝ) * α))
              fun s hs ↦ by dsimp only; rw [mul_pow, rpow_nat_mul_eq hs.1.le]; ring,
              riemannLiouvilleIntegral_mul_rpow_nat_mul hα0 n ht0]; field_simp [hGn.ne']
          refine (mul_le_mul hM₂_le (hmono.trans_eq hrl_eval)
            (riemannLiouvilleIntegral_nonneg hα0 fun _ _ ↦ norm_nonneg _) hK_pos.le).trans_eq ?_
          rw [mul_pow, pow_succ', rpow_nat_mul_eq ht0.le]; ring
      exact (hnorm_int.trans (add_le_add hterm_a (hint_b.trans hterm_b))).trans_eq
        (by push_cast; ring)
  let ax : ℕ → ℝ := fun n ↦ M₀ * T ^ α * (K * T ^ α) ^ n / Real.Gamma ((n + 1 : ℕ) * α + 1)
  let az : ℕ → ℝ := fun n ↦ C₁ * (2 * K * T ^ α) ^ n / Real.Gamma ((n : ℝ) * α + 1)
  have hax_sum : Summable ax := by
    simpa only [ax, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc] using
      summable_const_mul_pow_div_gamma (C := M₀ * T ^ α) (R := K * T ^ α)
        hα0 (by positivity) (by positivity)
  have haz_sum : Summable az :=
    summable_const_mul_pow_div_gamma (C := C₁) (R := 2 * K * T ^ α) hα0 one_pos (by positivity)
  have hax_bd : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖xSeq (n + 1) t - xSeq n t‖ ≤ ax n := fun n t ht ↦ by
    have hpow_split : T ^ ((n + 1 : ℕ) * α) = T ^ α * (T ^ α) ^ n := by
      rw [rpow_nat_mul_eq hT.le, ← Real.rpow_add hT]; congr 1; push_cast; ring
    refine (hx_diff_bound n t ht).trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.1 ht.2 (by positivity : 0 ≤ (n + 1 : ℕ) * α)) (mul_nonneg hM₀_nn
      (pow_nonneg hK_pos.le _))) (Real.Gamma_pos_of_pos (by positivity)).le).trans_eq (by
      dsimp only [ax]; rw [hpow_split, mul_pow]; ring))
  have haz_bd : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖zSeq (n + 1) t - zSeq n t‖ ≤ az n := fun n t ht ↦ by
    have hpow_le := pow_le_pow_left₀ (mul_nonneg hK_pos.le (Real.rpow_nonneg ht.1 _))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 hα0.le) hK_pos.le) n
    refine (hz_diff_bound n t ht).trans ((div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (nat_add_one_le_two_pow n) hC₁_nn) hpow_le
      (pow_nonneg (mul_nonneg hK_pos.le (Real.rpow_nonneg ht.1 _)) _)
      (mul_nonneg hC₁_nn (by positivity))) (Real.Gamma_pos_of_pos (by positivity)).le).trans_eq
      (by dsimp only [az]; rw [mul_pow, mul_pow]; ring))
  let x : ℝ → E := fun t ↦ xSeq 0 t + ∑' n : ℕ, (xSeq (n + 1) t - xSeq n t)
  let z : ℝ → E := fun t ↦ zSeq 0 t + ∑' n : ℕ, (zSeq (n + 1) t - zSeq n t)
  have hx_unif := tendstoUniformlyOn_of_diff_bound hax_sum hax_bd
  have hz_unif := tendstoUniformlyOn_of_diff_bound haz_sum haz_bd
  have hx_cont : ContinuousOn x (Icc 0 T) :=
    hx_unif.continuousOn (Eventually.of_forall fun n ↦ (hseq_reg n).1).frequently
  have hz_cont : ContinuousOn z (Icc 0 T) :=
    hz_unif.continuousOn (Eventually.of_forall fun n ↦ (hseq_reg n).2.1).frequently
  have hx_init : x 0 = x₀ := tendsto_nhds_unique
    ((hx_unif.tendsto_at ⟨le_rfl, hT.le⟩).congr fun n ↦ hx0 n) tendsto_const_nhds
  have hx_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt x (t ^ (α - 1) • z t) t := fun t₀ ht₀ ↦ by
    let a : ℝ := t₀ / 2; let b : ℝ := (t₀ + T) / 2
    have ha0 : 0 < a := half_pos ht₀.1; have hbT : b < T := by dsimp only [b]; linarith [ht₀.2]
    have hsub : Ioo a b ⊆ Icc 0 T := fun s hs ↦ ⟨(ha0.trans hs.1).le, (hs.2.trans hbT).le⟩
    have hderiv_unif : TendstoUniformlyOn (fun n s ↦ s ^ (α - 1) • zSeq n s)
        (fun s ↦ s ^ (α - 1) • z s) atTop (Ioo a b) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      have ha_pow : 0 < a ^ (α - 1) := Real.rpow_pos_of_pos ha0 _
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hz_unif.mono hsub))
        (ε / a ^ (α - 1)) (div_pos hε ha_pow)] with n hn s hs
      rw [dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (ha0.trans hs.1).le _)]
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ha0 hs.1.le (by linarith))
        (norm_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left (by
          simpa only [dist_eq_norm] using hn s hs) ha_pow).trans_eq (mul_div_cancel₀ _ ha_pow.ne'))
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hderiv_unif
      (Eventually.of_forall fun n s hs ↦ (hseq_reg n).2.2 s ⟨ha0.trans hs.1, hs.2.trans hbT⟩)
      (fun s hs ↦ hx_unif.tendsto_at (hsub hs)) ⟨half_lt_self ht₀.1, by dsimp [b]; linarith [ht₀.2]⟩
  have hF_comp_x : ContinuousOn (fun s ↦ F s (x s)) (Icc 0 T) :=
    hF_cont.comp (continuousOn_id.prodMk hx_cont) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hx_sol : ∀ t ∈ Icc 0 T, x t = x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ F s (x s)) t :=
    fun t ht ↦ by
    refine tendsto_nhds_unique ((hx_unif.tendsto_at ht).comp (tendsto_add_atTop_nat 1))
      (tendsto_const_nhds.add ?_); rw [Metric.tendsto_nhds]; intro ε hε
    let c : ℝ := max L₀' 1 * (T ^ α / Real.Gamma (α + 1)) + 1; have hc0 : 0 < c := by positivity
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hx_unif) (ε / c) (div_pos hε hc0)] with n hn
    have hFn_cont : ContinuousOn (fun s ↦ F s (xSeq n s)) (Icc 0 T) :=
      hF_cont.comp (continuousOn_id.prodMk (hseq_reg n).1) fun s hs ↦ ⟨hs, mem_univ _⟩
    rw [dist_eq_norm, ← riemannLiouvilleIntegral_sub
      (ContinuousOn.riemannLiouvilleIntegrable hα0 (hFn_cont.mono (Icc_subset_Icc_right ht.2)))
      (ContinuousOn.riemannLiouvilleIntegrable hα0 (hF_comp_x.mono (Icc_subset_Icc_right ht.2)))]
    have hbd : ‖riemannLiouvilleIntegral α 0 (fun s ↦ F s (xSeq n s) - F s (x s)) t‖ ≤
        L₀' * (ε / c) * t ^ α / Real.Gamma (α + 1) := by
      simpa only [sub_zero] using norm_riemannLiouvilleIntegral_le
        (f := fun s ↦ F s (xSeq n s) - F s (x s)) hα0 ht.1 (M := L₀' * (ε / c)) fun s hs ↦ by
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        exact (hL₀' s hsT (xSeq n s) (x s)).trans (mul_le_mul_of_nonneg_left
          (by simpa only [dist_comm, dist_eq_norm] using (hn s hsT).le) (le_max_right _ _))
    have h1 : L₀' * (t ^ α / Real.Gamma (α + 1)) * (ε / c) < c * (ε / c) := by
      have := Real.rpow_le_rpow ht.1 ht.2 hα0.le; have := le_max_left L₀' 1
      have : 0 ≤ t ^ α / Real.Gamma (α + 1) := div_nonneg (Real.rpow_nonneg ht.1 _) hG1.le
      exact (show L₀' * (t ^ α / Real.Gamma (α + 1)) * (ε / c) ≤
        max L₀' 1 * (T ^ α / Real.Gamma (α + 1)) * (ε / c) by gcongr).trans_lt (by gcongr; linarith)
    exact ((hbd.trans_eq (by ring)).trans_lt h1).trans_eq (mul_div_cancel₀ _ hc0.ne')
  have hx_caputo : ∀ t ∈ Ioo 0 T, caputoDeriv α 0 x t = F t (x t) := by
    let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let c : ℝ → E := fun t ↦
      (Real.Gamma (1 - α))⁻¹ • ∫ u, ((1 - u) ^ (-α) * u ^ (α - 1)) • z (t * u) ∂μ
    obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
    have hc_cont : ContinuousOn c (Icc 0 T) := by
      refine continuousOn_const.smul (continuousOn_of_dominated (fun t ht ↦
        (((continuousOn_one_sub_rpow_Ioo (-α)).mul (ContinuousOn.rpow_const continuousOn_id
          fun u (hu : u ∈ Ioo (0 : ℝ) 1) ↦ Or.inl hu.1.ne')).smul (hz_cont.comp
          (continuousOn_const.mul continuousOn_id) fun u hu ↦ mul_mem_Icc_of_mem_Icc ht
            (Ioo_subset_Icc_self hu))).aestronglyMeasurable measurableSet_Ioo) (fun t ht ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu1.le _)
          (Real.rpow_nonneg hu.1.le _)), mul_comm]
        exact mul_le_mul_of_nonneg_right ((hMz _ (mul_mem_Icc_of_mem_Icc ht
          (Ioo_subset_Icc_self hu))).trans (le_max_left Mz 0)) (mul_nonneg
          (Real.rpow_nonneg hu1.le _) (Real.rpow_nonneg hu.1.le _)))
        ((integrableOn_beta_Ioo_zero_one hα0 hα1).const_mul (max Mz 0)) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact continuousOn_const.smul (hz_cont.comp (continuousOn_id.mul continuousOn_const)
        fun t ht ↦ mul_mem_Icc_of_mem_Icc ht (Ioo_subset_Icc_self hu))
    have hx_rl : ∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - α) 0 (deriv x) t := fun t ht ↦ by
      rw [riemannLiouvilleIntegrable_iff]
      have hdom : IntegrableOn (fun s : ℝ ↦ (max Mz 0 / Real.Gamma (1 - α)) *
          ((t - s) ^ ((1 - α) - 1) * s ^ (α - 1))) (Ioo 0 t) := by
        simpa only [IntegrableOn, show (1 : ℝ) - α - 1 = -α by ring] using
          (integrableOn_beta_Ioo_zero_t hα0 hα1 ht.1).const_mul (max Mz 0 / Real.Gamma (1 - α))
      refine hdom.mono' (ContinuousOn.aestronglyMeasurable (ContinuousOn.congr (f := fun s : ℝ ↦
            ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • (s ^ (α - 1) • z s))
          (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun s
            (hs : s ∈ Ioo (0 : ℝ) t) ↦ Or.inl (sub_pos.mpr hs.2).ne').div_const _).smul
            ((ContinuousOn.rpow_const continuousOn_id fun s (hs : s ∈ Ioo (0 : ℝ) t) ↦
              Or.inl hs.1.ne').smul (hz_cont.mono fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2.le⟩)))
          fun s hs ↦ by rw [(hx_deriv s ⟨hs.1, hs.2.trans ht.2⟩).deriv]) measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
      rw [(hx_deriv s ⟨hs.1, hs.2.trans ht.2⟩).deriv, smul_smul, norm_smul, Real.norm_eq_abs,
        abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _),
        abs_of_pos hG1α, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
      exact (mul_le_mul_of_nonneg_left ((hMz s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩).trans
        (le_max_left Mz 0)) (mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        hG1α.le) (Real.rpow_nonneg hs.1.le _))).trans_eq (by ring)
    have hx_cap_eq : ∀ t ∈ Ioo 0 T, caputoDeriv α 0 x t = c t := fun t ht ↦ by
      rw [caputoDeriv_def, riemannLiouvilleIntegral_congr (fun s hs ↦ (hx_deriv s
        ⟨hs.1, hs.2.trans ht.2⟩).deriv),
        riemannLiouvilleIntegral_eq_rpow_smul_integral_Ioo_zero_one ht.1]
      dsimp only [c]; rw [← integral_smul, ← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have htu_pow : t ^ (1 - α) * (t * u) ^ (α - 1) = u ^ (α - 1) := by
        rw [Real.mul_rpow ht.1.le hu.1.le, ← mul_assoc, ← Real.rpow_add ht.1,
          show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero, one_mul]
      rw [smul_smul, smul_smul, show (1 - α) - 1 = -α by ring, show (t ^ (1 - α) /
        Real.Gamma (1 - α) * (1 - u) ^ (-α)) * (t * u) ^ (α - 1) = (Real.Gamma (1 - α))⁻¹ *
        ((1 - u) ^ (-α) * (t ^ (1 - α) * (t * u) ^ (α - 1))) by ring, htu_pow, mul_smul]
    intro t ht; let t' : ℝ := (t + T) / 2
    have htt' : t < t' := by dsimp [t']; linarith [ht.2]
    have ht'T : t' < T := by dsimp [t']; linarith [ht.2]
    have hftc := riemannLiouvilleIntegral_caputoDeriv_of_continuousOn_Icc hα0 hα1
      (hx_cont.mono (Icc_subset_Icc_right ht'T.le)) (fun s hs ↦ (hx_deriv s
      ⟨hs.1, hs.2.trans_lt ht'T⟩).differentiableAt) (fun s hs ↦ hx_rl s ⟨hs.1, hs.2.trans_lt ht'T⟩)
    have hderiv_eq : riemannLiouvilleDeriv α 0 (riemannLiouvilleIntegral α 0 c) t =
        riemannLiouvilleDeriv α 0 (riemannLiouvilleIntegral α 0 (fun τ ↦ F τ (x τ))) t := by
      simp only [riemannLiouvilleDeriv_def]; refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioo_mem_nhds ht.1 htt'] with s hs
      refine riemannLiouvilleIntegral_congr fun τ hτ ↦ ?_
      have hτt' : τ ∈ Icc 0 t' := ⟨hτ.1.le, hτ.2.le.trans hs.2.le⟩
      rw [riemannLiouvilleIntegral_congr (fun u hu ↦ (hx_cap_eq u
        ⟨hu.1, hu.2.trans_le (hτt'.2.trans ht'T.le)⟩).symm), hftc τ hτt', hx_init,
        hx_sol τ ⟨hτt'.1, hτt'.2.trans ht'T.le⟩, add_sub_cancel_left]
    rw [riemannLiouvilleDeriv_riemannLiouvilleIntegral hα0 hα1 hc_cont ht,
      riemannLiouvilleDeriv_riemannLiouvilleIntegral hα0 hα1 hF_comp_x ht] at hderiv_eq
    rw [hx_cap_eq t ht, hderiv_eq]
  refine ⟨x, hx_cont, hx_init, hx_sol, ⟨z, hz_cont, hx_deriv⟩, hx_caputo,
    fun y hy_cont hy0 hy_sol ↦ eqOn_Icc_of_volterra_sol_lip hα0 hT.le (le_max_right L₀ 0) hy_cont
      hx_cont (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (by rw [hy0, hx_init])
      (fun t ht ↦ by rw [hy0]; exact hy_sol t ht) (fun t ht ↦ by rw [hx_init]; exact hx_sol t ht)
      (hF_cont.comp (continuousOn_id.prodMk hy_cont) fun s hs ↦ ⟨hs, mem_univ _⟩)
      hF_comp_x (fun s hs u _ v _ ↦ hL₀' s hs u v)⟩

end Picard

/-! ### Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- Any continuous, $(1 - \alpha)$-RL-integrably differentiable solution of
${}^C D_{0^+}^\alpha y(t) = -y(t)$ with $y(0) = x_0$ on $[0, T]$ agrees with
`caputoCauchySol α 1 x₀ 0`. -/
theorem existsUnique_caputo_sol_neg_eq_caputoCauchySol
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T : ℝ} {x₀ : E} {y : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    (hy_cont : ContinuousOn y (Icc 0 T)) (hy0 : y 0 = x₀)
    (hy_diff : ∀ t ∈ Ioc 0 T, DifferentiableAt ℝ y t)
    (hy_rl : ∀ t ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - α) 0 (deriv y) t)
    (hy_eq : ∀ t ∈ Ioc 0 T, caputoDeriv α 0 y t = -y t) :
    EqOn y (caputoCauchySol α 1 x₀ 0) (Icc 0 T) := by
  have hz_cont : ContinuousOn (caputoCauchySol α 1 x₀ 0) (Icc 0 T) :=
    (continuousOn_caputoCauchySol hα0 1 x₀ 0).mono Icc_subset_Ici_self
  exact eqOn_Icc_of_caputoDeriv_eq_of_lip hα0 hα1 hT zero_le_one (K := univ) (F := fun _ u ↦ -u)
    hy_cont hz_cont (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    (by rw [hy0, caputoCauchySol_zero hα0]) hy_diff
    (fun t ht ↦ (hasDerivAt_caputoCauchySol hα0 1 x₀ 0 ht.1).differentiableAt) hy_rl
    (fun t ht ↦ riemannLiouvilleIntegrable_deriv_caputoCauchySol hα0 hα1 1 x₀ 0 ht.1)
    hy_eq (fun t ht ↦ eq_neg_of_add_eq_zero_left
      (by simpa using caputoDeriv_caputoCauchySol_add_smul hα0 hα1 1 x₀ 0 ht.1))
    hy_cont.neg hz_cont.neg (fun _ _ _ _ _ _ ↦ by rw [neg_sub_neg, norm_sub_rev, one_mul])

/-- Positive nonlinear witness: the Cauchy problem ${}^C D_{0^+}^{1/2} x(t) = -\sin(x(t))$,
$x(0) = 1$, admits a unique global $C^1(0, 1)$ solution on $[0, 1]$. -/
theorem existsUnique_caputo_sol_half_neg_one :
    ∃ x : ℝ → ℝ, ContinuousOn x (Icc 0 1) ∧ x 0 = 1 ∧
      (∀ t ∈ Icc 0 1,
        x t = 1 + riemannLiouvilleIntegral (1 / 2) 0 (fun s ↦ -Real.sin (x s)) t) ∧
      (∀ t ∈ Ioo 0 1, caputoDeriv (1 / 2) 0 x t = -Real.sin (x t)) := by
  let F : ℝ → ℝ → ℝ := fun _ u ↦ -Real.sin u; let Ft : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let Fx : ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun _ u ↦ (-Real.cos u) • ContinuousLinearMap.id ℝ ℝ
  have hid : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  obtain ⟨x, hx_cont, hx0, hx_sol, _, hx_cap, _⟩ := existsUnique_caputo_sol_of_contDiff
    (α := 1 / 2) (T := 1) (M₀ := 1) (M₁ := 0) (M₂ := 1) (L₀ := 1) (L₁ := 0) (L₂ := 1)
    (x₀ := 1) (F := F) (Ft := Ft) (Fx := Fx) (by norm_num) (by norm_num) one_pos
    (Continuous.continuousOn (by fun_prop)) continuousOn_const
    (Continuous.continuousOn (by fun_prop)) (fun _ _ u ↦ hasDerivAt_const _ (-Real.sin u))
    (fun _ _ u ↦ (Real.hasDerivAt_sin u).neg.hasFDerivAt.congr_fderiv
      (by ext; simp [Fx, smul_eq_mul]))
    (fun _ _ u ↦ by simpa [F] using Real.abs_sin_le_one u) (fun _ _ _ ↦ by simp [Ft])
    (fun _ _ u ↦ (ContinuousLinearMap.opNorm_smul_le _ _).trans ((mul_le_of_le_one_right
      (norm_nonneg _) hid).trans (by rw [Real.norm_eq_abs, abs_neg]; exact Real.abs_cos_le_one u)))
    (fun _ _ u v ↦ by
      dsimp [F]; rw [neg_sub_neg, one_mul]
      exact (Real.abs_sin_sub_sin_le v u).trans_eq (abs_sub_comm v u))
    (fun _ _ _ _ ↦ by simp [Ft])
    (fun _ _ u v ↦ by
      dsimp [Fx]; rw [← sub_smul, neg_sub_neg]
      exact (ContinuousLinearMap.opNorm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        hid).trans (by simpa [Real.norm_eq_abs] using
          (Real.abs_cos_sub_cos_le v u).trans_eq (abs_sub_comm v u))))
  exact ⟨x, hx_cont, hx0, hx_sol, hx_cap⟩

/-- Boundary sharpness at $\alpha = 1$:
`caputoDeriv 1 0 (fun t ↦ Real.exp (-t)) 1 ≠ -Real.exp (-1)`
because $\Gamma(1 - 1) = \Gamma(0) = 0$. -/
theorem caputoDeriv_one_exp_neg_ne :
    caputoDeriv 1 0 (fun t : ℝ ↦ Real.exp (-t)) 1 ≠ -Real.exp (-1) := by
  have h : caputoCauchySol 1 1 (1 : ℝ) 0 = fun t : ℝ ↦ Real.exp (-t) := by
    ext t; simp [caputoCauchySol_one]
  simpa [h, add_eq_zero_iff_eq_neg] using caputoDeriv_one_caputoCauchySol_add_smul_ne

/-- Superlinear blowup witness: the quadratic Volterra equation
$x(t) = 1 + (I_{0^+}^{1/2} x^2)(t)$ admits no continuous solution on $[0, 4]$. -/
theorem not_exists_volterra_sol_sq_on_Icc_four :
    ¬ ∃ x : ℝ → ℝ, ContinuousOn x (Icc 0 4) ∧
      ∀ t ∈ Icc 0 4,
        x t = 1 + riemannLiouvilleIntegral (1 / 2) 0 (fun s ↦ (x s) ^ 2) t := by
  rintro ⟨x, hx_cont, hx⟩
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hG12 : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hsqrt_pi : Real.sqrt Real.pi < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num [Real.pi_lt_four]
  have hstep : ∀ a c t : ℝ, 0 ≤ a → a < t → t ≤ 4 → 0 ≤ c → (∀ s ∈ Icc a t, c ≤ x s) →
      1 + c ^ 2 * (2 * Real.sqrt (t - a)) / Real.sqrt Real.pi ≤ x t :=
    fun a c t ha0 hat ht4 hc hle ↦ by
    have ht04 : t ∈ Icc (0 : ℝ) 4 := ⟨ha0.trans hat.le, ht4⟩
    have hint_full : IntegrableOn (fun s : ℝ ↦
        ((t - s) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) * x s ^ 2) (Ioo 0 t) := by
      simpa only [smul_eq_mul, Pi.pow_apply] using (riemannLiouvilleIntegrable_iff.mp
        (ContinuousOn.riemannLiouvilleIntegrable hα
          ((hx_cont.pow 2).mono (Icc_subset_Icc_right ht4))))
    have hsub := setIntegral_mono_set hint_full (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
          (Real.Gamma_pos_of_pos hα).le) (sq_nonneg _))
      (Eventually.of_forall fun s (hs : s ∈ Ioo a t) ↦ ⟨ha0.trans_lt hs.1, hs.2⟩)
    have hsub_int : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) volume a t := by
      simpa only [sub_zero, sub_sub_cancel] using ((intervalIntegral.intervalIntegrable_rpow'
        (a := (0 : ℝ)) (b := t - a) (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left t).symm
    have hconst_int : IntegrableOn (fun s : ℝ ↦
        ((t - s) ^ (-(1 / 2 : ℝ)) / Real.sqrt Real.pi) * c ^ 2) (Ioo a t) :=
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mp hsub_int).div_const
        (Real.sqrt Real.pi)).mul_const (c ^ 2)
    have hmono2 : ∫ s in Ioo a t, ((t - s) ^ (-(1 / 2 : ℝ)) / Real.sqrt Real.pi) * c ^ 2 ≤
        ∫ s in Ioo a t, ((t - s) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) * x s ^ 2 := by
      refine setIntegral_mono_on hconst_int (hint_full.mono_set (Ioo_subset_Ioo_left ha0))
        measurableSet_Ioo fun s hs ↦ ?_
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, hG12]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc (hle s ⟨hs.1.le, hs.2.le⟩) 2)
        (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (Real.sqrt_nonneg _))
    have hint_sub : ∫ s in Ioo a t, (t - s) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt (t - a) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat.le,
        intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ))) t, sub_self,
        integral_rpow (Or.inl (by norm_num)), show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        Real.zero_rpow (by norm_num), sub_zero, Real.sqrt_eq_rpow]; ring
    rw [integral_mul_const, integral_div, hint_sub] at hmono2
    have hxt := hx t ht04; rw [riemannLiouvilleIntegral_def] at hxt; simp_rw [smul_eq_mul] at hxt
    linarith [hxt, show 2 * Real.sqrt (t - a) / Real.sqrt Real.pi * c ^ 2 =
      c ^ 2 * (2 * Real.sqrt (t - a)) / Real.sqrt Real.pi by ring]
  have hge1 : ∀ t ∈ Icc (0 : ℝ) 4, 1 ≤ x t := fun t ht ↦ by
    rw [hx t ht]; exact le_add_of_nonneg_right
      (riemannLiouvilleIntegral_nonneg hα fun _ _ ↦ sq_nonneg _)
  have hge2 : ∀ t ∈ Icc (1 : ℝ) 4, 2 ≤ x t := fun t ht ↦ by
    have hst := hstep 0 1 t le_rfl (by linarith [ht.1]) ht.2 zero_le_one
      fun s hs ↦ hge1 s ⟨hs.1, hs.2.trans ht.2⟩
    have : 1 ≤ (1 : ℝ) ^ 2 * (2 * Real.sqrt (t - 0)) / Real.sqrt Real.pi := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos), sub_zero]
      nlinarith [Real.one_le_sqrt.mpr ht.1]
    linarith
  have hge4 : ∀ t ∈ Icc (2 : ℝ) 4, 4 ≤ x t := fun t ht ↦ by
    have hst := hstep 1 2 t zero_le_one (by linarith [ht.1]) ht.2 zero_le_two
      fun s hs ↦ hge2 s ⟨hs.1, hs.2.trans ht.2⟩
    have : 4 ≤ (2 : ℝ) ^ 2 * (2 * Real.sqrt (t - 1)) / Real.sqrt Real.pi := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
      nlinarith [Real.one_le_sqrt.mpr (by linarith [ht.1] : 1 ≤ t - 1)]
    linarith
  have hind : ∀ n : ℕ, ∀ t ∈ Icc (3 - (1 / 4 : ℝ) ^ n) 4, 4 * (2 : ℝ) ^ n ≤ x t := fun n ↦ by
    induction n with
    | zero => intro t ht; simpa using hge4 t ⟨by linarith [ht.1], ht.2⟩
    | succ n ih =>
      intro t ht; let a : ℝ := 3 - (1 / 4 : ℝ) ^ n
      have hpow4 : (1 / 4 : ℝ) ^ (n + 1) = (1 / 4) * (1 / 4) ^ n := by ring
      have ha_lt : a < t := by
        dsimp [a]; linarith [ht.1, hpow4, show (0 : ℝ) < (1 / 4 : ℝ) ^ n by positivity]
      have ha_nn : 0 ≤ a := by
        have : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); dsimp [a]; linarith
      have hst := hstep a (4 * (2 : ℝ) ^ n) t ha_nn ha_lt ht.2 (by positivity)
        fun s hs ↦ ih s ⟨hs.1, hs.2.trans ht.2⟩
      have hgap : (1 / 2 : ℝ) ^ (n + 1) ≤ Real.sqrt (t - a) := Real.le_sqrt_of_sq_le (by
        rw [show ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 = (1 / 4 : ℝ) ^ (n + 1) by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num]; dsimp [a]; linarith [ht.1, hpow4])
      have h1 : 16 * (2 : ℝ) ^ n ≤ 32 * ((2 : ℝ) ^ n) ^ 2 * Real.sqrt (t - a) := by
        refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hgap (by positivity))
        rw [mul_assoc, sq, pow_succ, show (2 : ℝ) ^ n * (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * (1 / 2))
          = (2 : ℝ) ^ n * ((2 : ℝ) * (1 / 2)) ^ n * (1 / 2) by rw [mul_pow]; ring]; norm_num; ring
      have h2 : 4 * (2 : ℝ) ^ (n + 1) * Real.sqrt Real.pi ≤ 16 * (2 : ℝ) ^ n := by
        rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
      have : 4 * (2 : ℝ) ^ (n + 1) ≤
          (4 * (2 : ℝ) ^ n) ^ 2 * (2 * Real.sqrt (t - a)) / Real.sqrt Real.pi := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
        linarith [show (4 * (2 : ℝ) ^ n) ^ 2 * (2 * Real.sqrt (t - a)) =
          32 * ((2 : ℝ) ^ n) ^ 2 * Real.sqrt (t - a) by ring]
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (x 4)
  have hle := hind N 4 ⟨by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) N], le_rfl⟩
  linarith [nat_add_one_le_two_pow N, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N]

/-- Non-uniqueness without spatial Lipschitz continuity: $x(t) = (I_{0^+}^{1/2} \sqrt{|x|})(t)$
has distinct continuous solutions $x_1(t) = 0$ and $x_2(t) = (\pi / 4) t$ on $[0, 1]$. -/
theorem exists_two_volterra_sols_sqrt_abs :
    ∃ x₁ x₂ : ℝ → ℝ, ContinuousOn x₁ (Icc 0 1) ∧ ContinuousOn x₂ (Icc 0 1) ∧
      (∀ t ∈ Icc 0 1, x₁ t = riemannLiouvilleIntegral (1 / 2) 0 (fun s ↦ Real.sqrt |x₁ s|) t) ∧
      (∀ t ∈ Icc 0 1, x₂ t = riemannLiouvilleIntegral (1 / 2) 0 (fun s ↦ Real.sqrt |x₂ s|) t) ∧
      x₁ 1 ≠ x₂ 1 := by
  let x₁ : ℝ → ℝ := fun _ ↦ 0; let x₂ : ℝ → ℝ := fun t ↦ (Real.pi / 4) * t
  refine ⟨x₁, x₂, continuousOn_const, (continuous_const.mul continuous_id).continuousOn,
    fun t _ ↦ by dsimp [x₁]; rw [show (fun _ : ℝ ↦ Real.sqrt |0|) = 0 by ext; simp]; simp,
    fun t ht ↦ ?_, by dsimp [x₁, x₂]; linarith [Real.pi_pos]⟩
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp [x₂]
  · have heq : EqOn (fun s ↦ Real.sqrt |x₂ s|) (fun s ↦ (Real.sqrt Real.pi / 2) * s ^ (1 / 2 : ℝ))
        (Ioo 0 t) := fun s hs ↦ by
      dsimp [x₂]; rw [abs_of_nonneg (mul_nonneg (by positivity) hs.1.le),
        Real.sqrt_mul (by positivity), Real.sqrt_div Real.pi_pos.le, show (4 : ℝ) = 2 ^ 2 by
          norm_num, Real.sqrt_sq zero_le_two, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have hrl := riemannLiouvilleIntegral_sub_rpow (by norm_num : (0 : ℝ) < 1 / 2)
      (a := (0 : ℝ)) (β := 1 / 2) (by norm_num) ht0
    have hG32 : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; ring
    simp only [sub_zero, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, show
      (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two,
      div_one, hG32] at hrl
    change x₂ t = _; rw [riemannLiouvilleIntegral_congr heq]; change _ = riemannLiouvilleIntegral
      (1 / 2) 0 ((Real.sqrt Real.pi / 2) • fun s : ℝ ↦ s ^ (1 / 2 : ℝ)) t
    rw [riemannLiouvilleIntegral_const_smul, hrl, smul_eq_mul]
    exact (show (Real.pi / 4) * t = ((Real.sqrt Real.pi) ^ 2 / 4) * t by
      rw [Real.sq_sqrt Real.pi_pos.le]).trans (by ring)

end Witnesses

end PaperLib.MeasureTheory
