module

public import PaperLib.Analysis.Asymptotics.KaramataInverse
public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.Distributions.Stable.Tails

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Stable.Asymptotics

/-!
# Pitman's Characteristic-Function Tail Asymptotics and Tail Inverse Scaling

This module formalizes Pitman's (1968) Abelian theorem relating regularly varying tails of a
symmetric finite Borel measure $\mu$ on $\mathbb{R}$ with index $-\alpha \in (-2, 0)$ to the
small-frequency behavior of its characteristic function $\hat\mu(t) = \int \mathrm{e}^{i t x}
\,\mathrm{d}\mu(x)$, together with the Pitman cosine-power integral identity, power-law Hölder
regularity and infinite second-moment corollaries, and the generalized tail inverse scaling
theory.

## Main declarations

- `Asymptotics.pitmanConst`, `Asymptotics.pitmanConst_def`, `Asymptotics.pitmanConst_pos`,
  `Asymptotics.pitmanConst_one`, `Asymptotics.pitmanConst_eq_inv_stableTailConstant`: the
  Pitman constant $\pi / (\Gamma(\alpha) \sin(\pi \alpha / 2))$ and its exact reciprocal
  identification with `TauCeti.Probability.stableTailConstant`.
- `Asymptotics.integrableOn_one_sub_cos_mul_rpow_neg`,
  `Asymptotics.two_mul_mul_integral_one_sub_cos_mul_rpow_neg`: integrability and exact evaluation
  $2 \alpha \int_0^\infty (1 - \cos u) u^{-(\alpha + 1)}\,\mathrm{d}u = \pi /
  (\Gamma(\alpha) \sin(\pi \alpha / 2))$ for $0 < \alpha < 2$.
- `Asymptotics.charFun_eq_ofReal_integral_cos`, `Asymptotics.re_charFun_eq_integral_cos`,
  `Asymptotics.re_charFun_zero`, `Asymptotics.re_charFun_neg`,
  `Asymptotics.re_charFun_zero_sub_eq_two_mul_integral_Ioi`,
  `Asymptotics.re_charFun_zero_sub_nonneg`, `Asymptotics.re_charFun_zero_sub_le`:
  real cosine-integral identities and bounds for characteristic functions of symmetric finite
  measures on $\mathbb{R}$.
- `Asymptotics.tendsto_sub_re_charFun_div_measureReal_Ici`,
  `Asymptotics.isEquivalent_sub_re_charFun_pitman`,
  `Asymptotics.isRegularlyVaryingAtZero_sub_re_charFun`,
  `Asymptotics.isRegularlyVarying_sub_re_charFun_inv`,
  `Asymptotics.exists_const_sub_re_charFun_le_abs_rpow`,
  `Asymptotics.not_integrable_sq_of_isRegularlyVarying_tail`: Pitman's theorem for symmetric
  measures with regularly varying tail of index $-\alpha \in (-2, 0)$ and its regularity and
  moment corollaries.
- `Asymptotics.tailInv`, `Asymptotics.tailInv_def`, `Asymptotics.tailInv_nonneg`,
  `Asymptotics.tendsto_tailInv_atTop`, `Asymptotics.isEquivalent_comp_tailInv`,
  `Asymptotics.isRegularlyVaryingAtZero_tailInv`,
  `Asymptotics.isRegularlyVarying_inv_tailInv_inv_sq`,
  `Asymptotics.exists_isSlowlyVarying_inv_tailInv_inv_sq`,
  `Asymptotics.isEquivalent_tailInv_of_isEquivalent_const_mul_rpow`: generalized tail inverse
  and regular variation of $u \mapsto (\mathrm{tailInv}(F)(u^{-2}))^{-1}$.
- `Asymptotics.isRegularlyVarying_stableMeasure_one_tail`,
  `Asymptotics.tendsto_sub_re_charFun_stableMeasure_one`,
  `Asymptotics.not_isRegularlyVarying_gaussianReal_tail`: non-vacuity witness via the symmetric
  Cauchy law `TauCeti.Probability.stableMeasure 1 0 1 0` and sharpness witness via
  `ProbabilityTheory.gaussianReal 0 1`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics ENNReal

namespace Asymptotics

/-! ### 1. The Pitman Constant -/

/-- The Pitman constant $\frac{\pi}{\Gamma(\alpha) \sin(\pi \alpha / 2)}$ relating the
small-frequency characteristic function increment to the regularly varying tail of index
$-\alpha \in (-2, 0)$. -/
noncomputable def pitmanConst (α : ℝ) : ℝ :=
  Real.pi / (Real.Gamma α * Real.sin (Real.pi * α / 2))

/-- Definitional unfolding of `pitmanConst α`. -/
lemma pitmanConst_def (α : ℝ) :
    pitmanConst α = Real.pi / (Real.Gamma α * Real.sin (Real.pi * α / 2)) := rfl

/-- The Pitman constant is strictly positive for $0 < \alpha < 2$. -/
theorem pitmanConst_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) : 0 < pitmanConst α := by
  rw [pitmanConst_def]
  have hsin : 0 < Real.sin (Real.pi * α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  exact div_pos Real.pi_pos (mul_pos (Real.Gamma_pos_of_pos hα0) hsin)

/-- At $\alpha = 1$, the Pitman constant equals $\pi$. -/
@[simp, grind =]
theorem pitmanConst_one : pitmanConst 1 = Real.pi := by
  simp [pitmanConst_def, Real.Gamma_one, Real.sin_pi_div_two]

/-- The Pitman constant is the exact reciprocal of `TauCeti.Probability.stableTailConstant`. -/
theorem pitmanConst_eq_inv_stableTailConstant (α : ℝ) :
    pitmanConst α = (TauCeti.Probability.stableTailConstant α)⁻¹ := by
  rw [pitmanConst_def, TauCeti.Probability.stableTailConstant_def, inv_div]

/-! ### 2. Exact Cosine-Power Integral Identity -/

private lemma one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos x := by
  linarith [Real.cos_le_one x]

private lemma one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h2 : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
      have hc := Real.cos_two_mul (x / 2); rwa [mul_div_cancel₀ x two_ne_zero] at hc
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hsin : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (x / 2)), abs_nonneg (x / 2)])
      Real.abs_sin_le_abs
  linarith [show 2 * (x / 2) ^ 2 = x ^ 2 / 2 by ring]

private lemma integrable_one_sub_cos_mul_measure (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ ↦ 1 - Real.cos (t * x)) μ :=
  Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (one_sub_cos_nonneg _)]
    linarith [Real.neg_one_le_cos (t * x)])

private lemma integral_one_sub_cos_mul_exp {s : ℝ} (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * Real.exp (-s * u) = 1 / (s * (s ^ 2 + 1)) := by
  let F : ℝ → ℝ := fun u ↦
    -Real.exp (-s * u) / s - Real.exp (-s * u) * (Real.sin u - s * Real.cos u) / (s ^ 2 + 1)
  have hs2 : 0 < s ^ 2 + 1 := by positivity
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt F ((1 - Real.cos u) * Real.exp (-s * u)) u := fun u _ ↦ by
    have he : HasDerivAt (fun x ↦ Real.exp (-s * x)) (-s * Real.exp (-s * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-s)).exp
    have h1 : HasDerivAt (fun x ↦ -Real.exp (-s * x) / s) (Real.exp (-s * u)) u := by
      convert (he.neg).div_const s using 1; field_simp [hs.ne']
    have hg : HasDerivAt (fun x ↦ Real.sin x - s * Real.cos x)
        (Real.cos u + s * Real.sin u) u := by
      convert (Real.hasDerivAt_sin u).sub ((Real.hasDerivAt_cos u).const_mul s) using 1; ring
    have h2 : HasDerivAt (fun x ↦ Real.exp (-s * x) * (Real.sin x - s * Real.cos x) / (s ^ 2 + 1))
        (Real.cos u * Real.exp (-s * u)) u := by
      convert (he.mul hg).div_const (s ^ 2 + 1) using 1; field_simp [hs2.ne']; ring
    convert h1.sub h2 using 1; ring
  have hint : IntegrableOn (fun u : ℝ ↦ (1 - Real.cos u) * Real.exp (-s * u)) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul 2).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (one_sub_cos_nonneg u) (Real.exp_pos _).le)]
    nlinarith [Real.neg_one_le_cos u, Real.exp_pos (-s * u)]
  have hexp_lim : Tendsto (fun u : ℝ ↦ Real.exp (-s * u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ -Real.exp (-s * u) / s) atTop (𝓝 0) := by
      simpa only [neg_zero, zero_div] using (hexp_lim.neg).div_const s
    have h2 : Tendsto (fun u : ℝ ↦
        Real.exp (-s * u) * (Real.sin u - s * Real.cos u) / (s ^ 2 + 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun u ↦ Real.exp (-s * u) * (1 + s) / (s ^ 2 + 1))
        (fun u ↦ ?_) (by simpa only [zero_mul, zero_div] using
          (hexp_lim.mul_const (1 + s)).div_const (s ^ 2 + 1))
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hs2]
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hs2.le
      calc |Real.sin u - s * Real.cos u|
          ≤ |Real.sin u| + |s * Real.cos u| := abs_sub _ _
        _ = |Real.sin u| + s * |Real.cos u| := by rw [abs_mul, abs_of_pos hs]
        _ ≤ 1 + s * 1 := add_le_add (Real.abs_sin_le_one u)
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one u) hs.le)
        _ = 1 + s := by ring
    simpa only [sub_zero] using h1.sub h2
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hF_lim]
  dsimp only [F]
  rw [mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero]
  field_simp [hs.ne', hs2.ne']
  ring

private lemma gamma_mul_rpow_neg_eq_integral {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    Real.Gamma (α + 1) * u ^ (-(α + 1)) = ∫ s in Ioi (0 : ℝ), s ^ α * Real.exp (-s * u) := by
  have hG : Real.Gamma (α + 1) = ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ α := by
    simpa only [add_sub_cancel_right] using Real.Gamma_eq_integral (by linarith : 0 < α + 1)
  have hscale := integral_comp_mul_left_Ioi (fun t : ℝ ↦ Real.exp (-t) * t ^ α) 0 hu
  rw [mul_zero, smul_eq_mul, ← hG] at hscale
  have hpow : ∫ s in Ioi (0 : ℝ), Real.exp (-(u * s)) * (u * s) ^ α =
      u ^ α * ∫ s in Ioi (0 : ℝ), s ^ α * Real.exp (-s * u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [Real.mul_rpow hu.le hs.le]; ring_nf
  rw [hpow] at hscale
  have hu_pow : u ^ (-(α + 1)) = u⁻¹ * (u ^ α)⁻¹ := by
    rw [Real.rpow_neg hu.le, Real.rpow_add_one hu.ne', mul_inv, mul_comm]
  rw [hu_pow]
  have h1 := congr_arg (fun x ↦ (u ^ α)⁻¹ * x) hscale
  rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hu α).ne', one_mul] at h1
  linarith [show Real.Gamma (α + 1) * (u⁻¹ * (u ^ α)⁻¹) = (u ^ α)⁻¹ * (u⁻¹ * Real.Gamma (α + 1))
    by ring]

/-- For $0 < \alpha < 2$, the cosine-power integrand $(1 - \cos u) u^{-(\alpha + 1)}$ is
Lebesgue integrable on $(0, \infty)$. -/
theorem integrableOn_one_sub_cos_mul_rpow_neg {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    IntegrableOn (fun u : ℝ ↦ (1 - Real.cos u) * u ^ (-(α + 1))) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ (1 - Real.cos u) * u ^ (-(α + 1))) (Ioc 0 1) := by
    have hpow : IntegrableOn (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ (1 - α)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul (1 / 2)
    refine hpow.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (one_sub_cos_nonneg u)
      (Real.rpow_nonneg hu.1.le _))]
    calc (1 - Real.cos u) * u ^ (-(α + 1))
        ≤ (u ^ 2 / 2) * u ^ (-(α + 1)) :=
          mul_le_mul_of_nonneg_right (one_sub_cos_le_sq_div_two u) (Real.rpow_nonneg hu.1.le _)
      _ = (1 / 2 : ℝ) * u ^ (1 - α) := by
          rw [show u ^ 2 / 2 * u ^ (-(α + 1)) = (1 / 2) * (u ^ (2 : ℝ) * u ^ (-(α + 1))) by
              rw [Real.rpow_two]; ring, ← Real.rpow_add hu.1]; congr 2; ring
  have h2 : IntegrableOn (fun u : ℝ ↦ (1 - Real.cos u) * u ^ (-(α + 1))) (Ioi 1) := by
    have hr := (integrableOn_Ioi_rpow_of_lt (a := -(α + 1)) (by linarith) zero_lt_one).const_mul 2
    refine hr.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (one_sub_cos_nonneg u)
      (Real.rpow_nonneg hu0.le _))]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos u])
      (Real.rpow_nonneg hu0.le _)
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]; exact h1.union h2

/-- Exact cosine-power integral identity: for $0 < \alpha < 2$,
$2 \alpha \int_0^\infty (1 - \cos u) u^{-(\alpha + 1)}\,\mathrm{d}u =
\frac{\pi}{\Gamma(\alpha) \sin(\pi \alpha / 2)}$. -/
theorem two_mul_mul_integral_one_sub_cos_mul_rpow_neg {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    2 * α * ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * u ^ (-(α + 1)) = pitmanConst α := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ENNReal := fun u s ↦
    ENNReal.ofReal ((1 - Real.cos u) * s ^ α * Real.exp (-s * u))
  have hF_meas : Measurable (Function.uncurry F) := by fun_prop
  have hton := lintegral_lintegral_swap (μ := μ₀) (ν := μ₀) hF_meas.aemeasurable
  have hlhs : ∫⁻ u, ∫⁻ s, F u s ∂μ₀ ∂μ₀ =
      ENNReal.ofReal (Real.Gamma (α + 1) *
        ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * u ^ (-(α + 1))) := by
    have hinner : ∀ u ∈ Ioi (0 : ℝ),
        ∫⁻ s, F u s ∂μ₀ =
          ENNReal.ofReal (Real.Gamma (α + 1) * ((1 - Real.cos u) * u ^ (-(α + 1)))) := by
      intro u hu
      have hint_s : IntegrableOn (fun s : ℝ ↦ (1 - Real.cos u) * s ^ α * Real.exp (-s * u))
          (Ioi 0) := by
        have hGint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ α) (Ioi 0) := by
          simpa only [add_sub_cancel_right] using
            Real.GammaIntegral_convergent (by linarith : 0 < α + 1)
        have hcomp : IntegrableOn (fun s : ℝ ↦ Real.exp (-(u * s)) * (u * s) ^ α) (Ioi 0) := by
          have h1 := (integrable_comp_mul_left_iff
            (g := (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-t) * t ^ α)) hu.ne').mpr
            ((integrable_indicator_iff measurableSet_Ioi).mpr hGint)
          refine (integrable_indicator_iff measurableSet_Ioi).mp
            (h1.congr (ae_of_all _ fun s ↦ ?_))
          simp only [Set.indicator, mem_Ioi, mul_pos_iff_of_pos_left hu]
        have hmul_c : IntegrableOn (fun s : ℝ ↦
            (1 - Real.cos u) * (u ^ α)⁻¹ * (Real.exp (-(u * s)) * (u * s) ^ α)) (Ioi 0) :=
          hcomp.const_mul ((1 - Real.cos u) * (u ^ α)⁻¹)
        refine hmul_c.congr_fun ?_ measurableSet_Ioi
        intro s (hs : 0 < s)
        dsimp only
        rw [Real.mul_rpow hu.le hs.le]
        have h1 : (u ^ α)⁻¹ * (Real.exp (-(u * s)) * (u ^ α * s ^ α)) =
            s ^ α * Real.exp (-s * u) := by
          rw [show -(u * s) = -s * u by ring]; field_simp [(Real.rpow_pos_of_pos hu α).ne']
        calc (1 - Real.cos u) * (u ^ α)⁻¹ * (Real.exp (-(u * s)) * (u ^ α * s ^ α))
            = (1 - Real.cos u) * ((u ^ α)⁻¹ * (Real.exp (-(u * s)) * (u ^ α * s ^ α))) := by ring
          _ = (1 - Real.cos u) * s ^ α * Real.exp (-s * u) := by rw [h1]; ring
      rw [← ofReal_integral_eq_lintegral_ofReal hint_s]
      · congr 1
        calc ∫ s in Ioi (0 : ℝ), (1 - Real.cos u) * s ^ α * Real.exp (-s * u)
            = (1 - Real.cos u) * ∫ s in Ioi (0 : ℝ), s ^ α * Real.exp (-s * u) := by
              rw [← integral_const_mul]
              exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
          _ = Real.Gamma (α + 1) * ((1 - Real.cos u) * u ^ (-(α + 1))) := by
              rw [← gamma_mul_rpow_neg_eq_integral hα0 hu]; ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        exact mul_nonneg (mul_nonneg (one_sub_cos_nonneg u) (Real.rpow_nonneg hs.le α))
          (Real.exp_pos _).le
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_one_sub_cos_mul_rpow_neg hα0 hα2).const_mul (Real.Gamma (α + 1))),
      integral_const_mul]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (mul_nonneg (one_sub_cos_nonneg u) (Real.rpow_nonneg hu.le _))
  have hrhs : ∫⁻ s, ∫⁻ u, F u s ∂μ₀ ∂μ₀ =
      ENNReal.ofReal (Real.pi / (2 * Real.sin (Real.pi * α / 2))) := by
    have hinner : ∀ s ∈ Ioi (0 : ℝ),
        ∫⁻ u, F u s ∂μ₀ = ENNReal.ofReal (s ^ (α - 1) / (1 + s ^ 2)) := by
      intro s hs
      have hint_u : IntegrableOn (fun u : ℝ ↦ (1 - Real.cos u) * s ^ α * Real.exp (-s * u))
          (Ioi 0) := by
        refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul (2 * s ^ α)).mono'
          (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (mul_nonneg (one_sub_cos_nonneg u) (Real.rpow_nonneg hs.le α)) (Real.exp_pos _).le)]
        have hle : 1 - Real.cos u ≤ 2 := by linarith [Real.neg_one_le_cos u]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hs.le α)) (Real.exp_pos _).le
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u]
      · congr 1
        calc ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * s ^ α * Real.exp (-s * u)
            = s ^ α * ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * Real.exp (-s * u) := by
              rw [← integral_const_mul]
              exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
          _ = s ^ α * (1 / (s * (s ^ 2 + 1))) := by rw [integral_one_sub_cos_mul_exp hs]
          _ = s ^ (α - 1) / (1 + s ^ 2) := by
              rw [Real.rpow_sub_one hs.ne']
              field_simp [hs.ne', (show (0 : ℝ) < s ^ 2 + 1 by positivity).ne']; ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        exact mul_nonneg (mul_nonneg (one_sub_cos_nonneg u) (Real.rpow_nonneg hs.le α))
          (Real.exp_pos _).le
    have hint_outer : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) / (1 + s ^ 2)) (Ioi 0) :=
      (TauCeti.integrableOn_rpow_div_sq_add_sq hα0 hα2 one_ne_zero).congr_fun
        (fun s _ ↦ by rw [one_pow, add_comm]) measurableSet_Ioi
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      ← ofReal_integral_eq_lintegral_ofReal hint_outer,
      TauCeti.integral_rpow_div_one_add_sq hα0 hα2]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact div_nonneg (Real.rpow_nonneg hs.le _) (by positivity)
  rw [hlhs, hrhs] at hton
  have hI_nonneg : 0 ≤ ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * u ^ (-(α + 1)) :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (one_sub_cos_nonneg u) (Real.rpow_nonneg hu.le _)
  have hsin_pos : 0 < Real.sin (Real.pi * α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have heq := (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le hI_nonneg)
    (div_nonneg Real.pi_pos.le (by positivity))).mp hton
  rw [Real.Gamma_add_one hα0.ne'] at heq
  rw [pitmanConst_def]
  have hclear := (eq_div_iff (by positivity : (2 * Real.sin (Real.pi * α / 2)) ≠ 0)).mp heq
  rw [eq_div_iff (mul_pos (Real.Gamma_pos_of_pos hα0) hsin_pos).ne']
  linarith [show 2 * α * (∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * u ^ (-(α + 1))) *
      (Real.Gamma α * Real.sin (Real.pi * α / 2)) =
      α * Real.Gamma α * (∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * u ^ (-(α + 1))) *
        (2 * Real.sin (Real.pi * α / 2)) by ring]

/-! ### 3. Symmetric Measure Characteristic Function Identities -/

section SymmetricCharFun

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- For a symmetric finite measure $\mu$ on $\mathbb{R}$, $\hat\mu(t)$ is purely real and equals
$\int_{\mathbb{R}} \cos(t x)\,\mathrm{d}\mu(x)$. -/
theorem charFun_eq_ofReal_integral_cos (hsym : μ.map Neg.neg = μ) (t : ℝ) :
    charFun μ t = ((∫ x, Real.cos (t * x) ∂μ : ℝ) : ℂ) := by
  have hint_exp : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * x * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [← Complex.ofReal_mul]; exact (Complex.norm_exp_ofReal_mul_I (t * x)).le)
  have hsin_zero : ∫ x, Real.sin (t * x) ∂μ = 0 := by
    have hmap : ∫ x, Real.sin (t * x) ∂μ = ∫ x, Real.sin (t * (-x)) ∂μ := by
      conv_lhs => rw [← hsym]
      exact integral_map measurable_neg.aemeasurable (by fun_prop)
    have hneg : ∫ x, Real.sin (t * (-x)) ∂μ = -∫ x, Real.sin (t * x) ∂μ := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [mul_neg, Real.sin_neg])
    linarith
  rw [charFun_apply_real]
  apply Complex.ext
  · rw [Complex.ofReal_re, ← RCLike.re_to_complex, ← integral_re hint_exp]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simpa [Complex.ofReal_mul] using Complex.exp_ofReal_mul_I_re (t * x))
  · rw [Complex.ofReal_im, ← RCLike.im_to_complex, ← integral_im hint_exp]
    have him : ∫ x, RCLike.im (Complex.exp ((t : ℂ) * x * Complex.I)) ∂μ =
        ∫ x, Real.sin (t * x) ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        simpa [Complex.ofReal_mul] using Complex.exp_ofReal_mul_I_im (t * x))
    rw [him, hsin_zero]

/-- For a symmetric finite measure $\mu$ on $\mathbb{R}$,
$\mathrm{Re}\,\hat\mu(t) = \int_{\mathbb{R}} \cos(t x)\,\mathrm{d}\mu(x)$. -/
theorem re_charFun_eq_integral_cos (hsym : μ.map Neg.neg = μ) (t : ℝ) :
    (charFun μ t).re = ∫ x, Real.cos (t * x) ∂μ := by
  rw [charFun_eq_ofReal_integral_cos hsym t, Complex.ofReal_re]

/-- At $t = 0$, the real part of the characteristic function equals the total mass
$\mu(\mathbb{R})$. -/
@[grind =]
theorem re_charFun_zero (μ : Measure ℝ) : (charFun μ 0).re = μ.real univ := by
  rw [charFun_zero, Complex.ofReal_re]

/-- The real part of the characteristic function of any measure on $\mathbb{R}$ is an even
function of $t$. -/
@[grind =]
theorem re_charFun_neg (μ : Measure ℝ) (t : ℝ) : (charFun μ (-t)).re = (charFun μ t).re := by
  rw [charFun_neg, Complex.conj_re]

/-- For a symmetric finite measure $\mu$ on $\mathbb{R}$,
$\mathrm{Re}\,\hat\mu(0) - \mathrm{Re}\,\hat\mu(t) =
2 \int_{(0, \infty)} (1 - \cos(t x))\,\mathrm{d}\mu(x)$. -/
theorem re_charFun_zero_sub_eq_two_mul_integral_Ioi (hsym : μ.map Neg.neg = μ) (t : ℝ) :
    (charFun μ 0).re - (charFun μ t).re = 2 * ∫ x in Ioi (0 : ℝ), (1 - Real.cos (t * x)) ∂μ := by
  have hint_cos : Integrable (fun x : ℝ ↦ Real.cos (t * x)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hint_sub : Integrable (fun x : ℝ ↦ 1 - Real.cos (t * x)) μ :=
    integrable_one_sub_cos_mul_measure μ t
  have hfull : (charFun μ 0).re - (charFun μ t).re = ∫ x, (1 - Real.cos (t * x)) ∂μ := by
    rw [re_charFun_zero, re_charFun_eq_integral_cos hsym t,
      integral_sub (integrable_const (1 : ℝ)) hint_cos, integral_const, smul_eq_mul, mul_one]
  have hsplit : ∫ x, (1 - Real.cos (t * x)) ∂μ =
      (∫ x in Iio (0 : ℝ), (1 - Real.cos (t * x)) ∂μ) +
        (∫ x in Ici (0 : ℝ), (1 - Real.cos (t * x)) ∂μ) := by
    rw [← setIntegral_univ, ← Iio_union_Ici (a := (0 : ℝ)),
      setIntegral_union (disjoint_left.mpr fun _ (h1 : _ < 0) (h2 : 0 ≤ _) ↦ h1.not_ge h2)
        measurableSet_Ici hint_sub.integrableOn hint_sub.integrableOn]
  have hzero : ∫ x in Ici (0 : ℝ), (1 - Real.cos (t * x)) ∂μ =
      ∫ x in Ioi (0 : ℝ), (1 - Real.cos (t * x)) ∂μ := by
    have hdisj : Disjoint ({(0 : ℝ)} : Set ℝ) (Ioi 0) :=
      disjoint_singleton_left.mpr (notMem_Ioi.mpr le_rfl)
    rw [show Ici (0 : ℝ) = {0} ∪ Ioi 0 by
        ext x; simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioi]
        exact le_iff_eq_or_lt.trans (by rw [eq_comm]),
      setIntegral_union hdisj measurableSet_Ioi hint_sub.integrableOn hint_sub.integrableOn]
    simp [Real.cos_zero]
  have hneg : ∫ x in Iio (0 : ℝ), (1 - Real.cos (t * x)) ∂μ =
      ∫ x in Ioi (0 : ℝ), (1 - Real.cos (t * x)) ∂μ := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iio 0 = Ioi 0 := by ext x; simp
    have hmap : ∫ x in Iio (0 : ℝ), (1 - Real.cos (t * x)) ∂(μ.map Neg.neg) =
        ∫ x in (Neg.neg : ℝ → ℝ) ⁻¹' Iio 0, (1 - Real.cos (t * (-x))) ∂μ :=
      setIntegral_map measurableSet_Iio (by fun_prop) measurable_neg.aemeasurable
    rw [hsym, hpre] at hmap
    rw [hmap]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [mul_neg, Real.cos_neg]
  rw [hfull, hsplit, hzero, hneg, two_mul]

/-- The characteristic function increment $\mathrm{Re}\,\hat\mu(0) - \mathrm{Re}\,\hat\mu(t)$
is nonnegative for every symmetric finite measure $\mu$ on $\mathbb{R}$. -/
theorem re_charFun_zero_sub_nonneg (hsym : μ.map Neg.neg = μ) (t : ℝ) :
    0 ≤ (charFun μ 0).re - (charFun μ t).re := by
  rw [re_charFun_zero_sub_eq_two_mul_integral_Ioi hsym t]
  exact mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun x _ ↦
    one_sub_cos_nonneg (t * x))

/-- The characteristic function increment $\mathrm{Re}\,\hat\mu(0) - \mathrm{Re}\,\hat\mu(t)$
is bounded above by $2\,\mathrm{Re}\,\hat\mu(0)$ for every symmetric finite measure $\mu$. -/
theorem re_charFun_zero_sub_le (hsym : μ.map Neg.neg = μ) (t : ℝ) :
    (charFun μ 0).re - (charFun μ t).re ≤ 2 * (charFun μ 0).re := by
  rw [re_charFun_zero_sub_eq_two_mul_integral_Ioi hsym t, re_charFun_zero]
  have h1 : ∫ x in Ioi (0 : ℝ), (1 - Real.cos (t * x)) ∂μ ≤ ∫ _ in Ioi (0 : ℝ), (2 : ℝ) ∂μ :=
    setIntegral_mono_on (integrable_one_sub_cos_mul_measure μ t).integrableOn integrableOn_const
      measurableSet_Ioi fun x _ ↦ by linarith [Real.neg_one_le_cos (t * x)]
  rw [setIntegral_const, smul_eq_mul] at h1
  have hsym_Ioi : μ.real (Ioi (0 : ℝ)) ≤ μ.real univ / 2 := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iio 0 = Ioi 0 := by ext x; simp
    have hIio : μ.real (Iio (0 : ℝ)) = μ.real (Ioi (0 : ℝ)) := by
      conv_lhs => rw [← hsym]
      rw [map_measureReal_apply measurable_neg measurableSet_Iio, hpre]
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
      disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
    have hle : μ.real (Iio 0) + μ.real (Ioi 0) ≤ μ.real univ := by
      rw [← measureReal_union hdisj measurableSet_Ioi]
      exact measureReal_mono (subset_univ _)
    linarith
  linarith

end SymmetricCharFun

/-! ### 4. Pitman's Theorem 1 (1968) and Corollaries -/

section PitmanTheorem

private lemma antitone_measureReal_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Antitone (fun x : ℝ ↦ μ.real (Ici x)) :=
  fun _ _ h ↦ measureReal_mono (Ici_subset_Ici.mpr h)

private lemma measurable_measureReal_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (fun x : ℝ ↦ μ.real (Ici x)) :=
  (antitone_measureReal_Ici μ).measurable

private lemma tendsto_measureReal_Ioi_div_Ici {μ : Measure ℝ} [IsFiniteMeasure μ] {α : ℝ}
    (hrv : IsRegularlyVarying (fun x ↦ μ.real (Ici x)) (-α)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ μ.real (Ioi (c * x)) / μ.real (Ici x)) atTop (𝓝 (c ^ (-α))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (Real.continuousAt_rpow_const c (-α) (Or.inl hc.ne')).tendsto
      (ε / 2) (half_pos hε))
  let c' : ℝ := c + δ / 2
  have hc'_pos : 0 < c' := by dsimp only [c']; linarith
  have hc'_dist : |c' ^ (-α) - c ^ (-α)| < ε / 2 := by
    simpa only [Real.dist_eq] using hδ (y := c') (by
      rw [Real.dist_eq, show c' - c = δ / 2 by dsimp only [c']; ring,
        abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos)
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp (hrv.tendsto_div hc) (ε / 2) (half_pos hε)
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp (hrv.tendsto_div hc'_pos) (ε / 2) (half_pos hε)
  obtain ⟨X₃, hX₃⟩ := eventually_atTop.mp (eventually_gt_atTop (0 : ℝ) |>.and hrv.1)
  refine ⟨max (max X₁ X₂) X₃, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := (hX₃ x ((le_max_right _ _).trans hx)).1
  have hFx : 0 < μ.real (Ici x) := (hX₃ x ((le_max_right _ _).trans hx)).2
  have h1 : μ.real (Ici (c' * x)) ≤ μ.real (Ioi (c * x)) :=
    measureReal_mono (Ici_subset_Ioi.mpr (by dsimp only [c']; nlinarith [hδ_pos]))
  have h2 : μ.real (Ioi (c * x)) ≤ μ.real (Ici (c * x)) := measureReal_mono Ioi_subset_Ici_self
  have hr1 := div_le_div_of_nonneg_right h1 hFx.le
  have hr2 := div_le_div_of_nonneg_right h2 hFx.le
  have hdu := hX₁ x (((le_max_left _ _).trans (le_max_left _ _)).trans hx)
  have hdl := hX₂ x (((le_max_right _ _).trans (le_max_left _ _)).trans hx)
  rw [Real.dist_eq] at hdu hdl ⊢
  rw [abs_lt] at hc'_dist hdu hdl ⊢
  constructor <;> linarith

private lemma integral_sq_Ioc_le {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in Ioc (0 : ℝ) R, x ^ 2 ∂μ ≤ 2 * ∫ y in Ioo (0 : ℝ) R, y * μ.real (Ici y) := by
  have hint_sq : IntegrableOn (fun x : ℝ ↦ x ^ 2) (Ioc 0 R) μ :=
    Integrable.of_bound (by fun_prop) (R ^ 2) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
      exact pow_le_pow_left₀ hx.1.le hx.2 2)
  have hint_y : IntegrableOn (fun y : ℝ ↦ y * μ.real (Ici y)) (Ioo 0 R) volume := by
    refine Integrable.of_bound
      (measurable_id.mul (measurable_measureReal_Ici μ)).aestronglyMeasurable.restrict
      (R * μ.real univ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy.1.le measureReal_nonneg)]
    exact mul_le_mul hy.2.le (measureReal_mono (subset_univ _)) measureReal_nonneg hR
  let μ₁ : Measure ℝ := μ.restrict (Ioc 0 R)
  let ν₁ : Measure ℝ := volume.restrict (Ioo 0 R)
  let g : ℝ → ℝ → ENNReal := fun x y ↦ if y < x then ENNReal.ofReal (2 * y) else 0
  have hg_meas : Measurable (Function.uncurry g) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop) measurable_const
  have hton := lintegral_lintegral_swap (μ := μ₁) (ν := ν₁) hg_meas.aemeasurable
  have hlhs : ∫⁻ x, ∫⁻ y, g x y ∂ν₁ ∂μ₁ = ENNReal.ofReal (∫ x in Ioc (0 : ℝ) R, x ^ 2 ∂μ) := by
    have hinner : ∀ x ∈ Ioc (0 : ℝ) R, ∫⁻ y, g x y ∂ν₁ = ENNReal.ofReal (x ^ 2) := by
      intro x hx
      have hset : ∫⁻ y, g x y ∂ν₁ = ∫⁻ y in Ioo (0 : ℝ) x, ENNReal.ofReal (2 * y) := by
        rw [show (fun y ↦ g x y) = (Iio x).indicator (fun y ↦ ENNReal.ofReal (2 * y)) by
            ext y; simp [g, Set.indicator, mem_Iio],
          lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          show Iio x ∩ Ioo (0 : ℝ) R = Ioo 0 x by
            ext y; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
            exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_le hx.2⟩⟩]
      have hint2 : IntegrableOn (fun y : ℝ ↦ 2 * y) (Ioo 0 x) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mp
          ((continuous_const.mul continuous_id).intervalIntegrable 0 x)
      rw [hset, ← ofReal_integral_eq_lintegral_ofReal hint2]
      · congr 1
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1.le]
        have hderiv : ∀ y ∈ uIcc (0 : ℝ) x, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y :=
          fun y _ ↦ by simpa using hasDerivAt_pow 2 y
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((continuous_const.mul continuous_id).intervalIntegrable 0 x)]
        ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        exact mul_nonneg zero_le_two hy.1.le
    rw [setLIntegral_congr_fun measurableSet_Ioc hinner,
      ← ofReal_integral_eq_lintegral_ofReal hint_sq]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _; exact sq_nonneg x
  have hrhs : ∫⁻ y, ∫⁻ x, g x y ∂μ₁ ∂ν₁ ≤
      ENNReal.ofReal (2 * ∫ y in Ioo (0 : ℝ) R, y * μ.real (Ici y)) := by
    have hinner : ∀ y ∈ Ioo (0 : ℝ) R,
        ∫⁻ x, g x y ∂μ₁ ≤ ENNReal.ofReal (2 * (y * μ.real (Ici y))) := by
      intro y hy
      have hset : ∫⁻ x, g x y ∂μ₁ = ENNReal.ofReal (2 * y) * μ (Ioc y R) := by
        rw [show (fun x ↦ g x y) = (Ioi y).indicator (fun _ ↦ ENNReal.ofReal (2 * y)) by
            ext x; simp [g, Set.indicator, mem_Ioi],
          lintegral_indicator measurableSet_Ioi, lintegral_const,
          Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioi,
          show Ioi y ∩ Ioc (0 : ℝ) R = Ioc y R by
            ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
            exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hy.1.trans h1, h2⟩⟩]
      rw [hset]
      calc ENNReal.ofReal (2 * y) * μ (Ioc y R)
          ≤ ENNReal.ofReal (2 * y) * μ (Ici y) :=
            mul_le_mul_right (measure_mono fun _ (hx : _ ∈ Ioc y R) ↦ hx.1.le) _
        _ = ENNReal.ofReal (2 * y) * ENNReal.ofReal (μ.real (Ici y)) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
        _ = ENNReal.ofReal (2 * (y * μ.real (Ici y))) := by
            rw [← ENNReal.ofReal_mul (by linarith [hy.1]), mul_assoc]
    have hm_rhs : AEMeasurable (fun y : ℝ ↦ ENNReal.ofReal (2 * (y * μ.real (Ici y))))
        (volume.restrict (Ioo 0 R)) :=
      (measurable_const.mul (measurable_id.mul (measurable_measureReal_Ici μ))).ennreal_ofReal
        |>.aemeasurable
    calc ∫⁻ y, ∫⁻ x, g x y ∂μ₁ ∂ν₁
        ≤ ∫⁻ y in Ioo (0 : ℝ) R, ENNReal.ofReal (2 * (y * μ.real (Ici y))) :=
          setLIntegral_mono_ae hm_rhs (ae_of_all _ hinner)
      _ = ENNReal.ofReal (∫ y in Ioo (0 : ℝ) R, 2 * (y * μ.real (Ici y))) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hint_y.const_mul 2)]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          exact mul_nonneg zero_le_two (mul_nonneg hy.1.le measureReal_nonneg)
      _ = ENNReal.ofReal (2 * ∫ y in Ioo (0 : ℝ) R, y * μ.real (Ici y)) := by
          rw [integral_const_mul]
  rw [hlhs] at hton
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two
    (setIntegral_nonneg measurableSet_Ioo fun y hy ↦ mul_nonneg hy.1.le measureReal_nonneg))).mp
    (hton.le.trans hrhs)

private lemma integral_one_sub_cos_Ioc_eq_fubini {μ : Measure ℝ} [IsFiniteMeasure μ]
    {t ε M : ℝ} (ht : 0 < t) (hεM : ε ≤ M) :
    ∫ x in Ioc (ε / t) (M / t), (1 - Real.cos (t * x)) ∂μ =
      (1 - Real.cos ε) * μ.real (Ioc (ε / t) (M / t)) +
        ∫ u in Ioc ε M, Real.sin u * μ.real (Ioc (u / t) (M / t)) := by
  have hbase : ∀ x ∈ Ioc (ε / t) (M / t),
      1 - Real.cos (t * x) = (1 - Real.cos ε) + ∫ y in Ioc (ε / t) x, t * Real.sin (t * y) := by
    intro x hx
    have hderiv : ∀ y ∈ uIcc (ε / t) x,
        HasDerivAt (fun z : ℝ ↦ 1 - Real.cos (t * z)) (t * Real.sin (t * y)) y := fun y _ ↦ by
      have h1 : HasDerivAt (fun z : ℝ ↦ t * z) t y := by simpa using (hasDerivAt_id y).const_mul t
      convert (h1.cos).const_sub (1 : ℝ) using 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le hx.1.le, mul_div_cancel₀ ε ht.ne'] at hftc; linarith
  have hint_sub := (integrable_one_sub_cos_mul_measure μ t).integrableOn (s := Ioc (ε / t) (M / t))
  have h1 : ∫ x in Ioc (ε / t) (M / t), (1 - Real.cos (t * x)) ∂μ =
      (1 - Real.cos ε) * μ.real (Ioc (ε / t) (M / t)) +
        ∫ x in Ioc (ε / t) (M / t), (∫ y in Ioc (ε / t) x, t * Real.sin (t * y)) ∂μ := by
    have hint_inner : IntegrableOn
        (fun x : ℝ ↦ ∫ y in Ioc (ε / t) x, t * Real.sin (t * y)) (Ioc (ε / t) (M / t)) μ :=
      (hint_sub.sub (integrableOn_const (C := 1 - Real.cos ε))).congr_fun
        (fun x hx ↦ by dsimp only [Pi.sub_apply]; linarith [hbase x hx]) measurableSet_Ioc
    rw [setIntegral_congr_fun measurableSet_Ioc hbase, integral_add integrableOn_const hint_inner,
      setIntegral_const, smul_eq_mul, mul_comm]
  rw [h1]; congr 1
  let μ₁ : Measure ℝ := μ.restrict (Ioc (ε / t) (M / t))
  let ν₁ : Measure ℝ := volume.restrict (Ioc (ε / t) (M / t))
  have _ : IsFiniteMeasure ν₁ := ⟨by simp [ν₁, Real.volume_Ioc]⟩
  let g : ℝ → ℝ → ℝ := fun x y ↦ if y ≤ x then t * Real.sin (t * y) else 0
  have hg_int : Integrable (Function.uncurry g) (μ₁.prod ν₁) := by
    refine Integrable.of_bound
      (Measurable.ite (measurableSet_le measurable_snd measurable_fst) (by fun_prop)
        measurable_const).aestronglyMeasurable t (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry, g]; split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht]
      exact mul_le_of_le_one_right ht.le (Real.abs_sin_le_one _)
    · simp [ht.le]
  have hleft : ∫ x, ∫ y, g x y ∂ν₁ ∂μ₁ =
      ∫ x in Ioc (ε / t) (M / t), (∫ y in Ioc (ε / t) x, t * Real.sin (t * y)) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [show (fun y ↦ g x y) = (Iic x).indicator (fun y ↦ t * Real.sin (t * y)) by
        ext y; simp [g, Set.indicator, mem_Iic],
      integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      show Iic x ∩ Ioc (ε / t) (M / t) = Ioc (ε / t) x by
        ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hx.2⟩⟩]
  have hright : ∫ y, ∫ x, g x y ∂μ₁ ∂ν₁ =
      ∫ y in Ioc (ε / t) (M / t), (t * Real.sin (t * y)) * μ.real (Icc y (M / t)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    rw [show (fun x ↦ g x y) = (Ici y).indicator (fun _ ↦ t * Real.sin (t * y)) by
        ext x; simp [g, Set.indicator, mem_Ici],
      integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm,
      measureReal_def, Measure.restrict_apply measurableSet_Ici,
      show Ici y ∩ Ioc (ε / t) (M / t) = Icc y (M / t) by
        ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hy.1.trans_le h1, h2⟩⟩,
      ← measureReal_def]
  rw [← hleft, integral_integral_swap hg_int, hright]
  have hscale : ∫ y in Ioc (ε / t) (M / t), (t * Real.sin (t * y)) * μ.real (Icc y (M / t)) =
      ∫ u in Ioc ε M, Real.sin u * μ.real (Icc (u / t) (M / t)) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ ↦ Real.sin u * μ.real (Icc (u / t) (M / t))) (a := ε / t) (b := M / t) ht.ne'
    rw [mul_div_cancel₀ ε ht.ne', mul_div_cancel₀ M ht.ne', smul_eq_mul,
      intervalIntegral.integral_of_le (div_le_div_of_nonneg_right hεM ht.le),
      intervalIntegral.integral_of_le hεM] at hcomp
    have hmul : ∫ y in Ioc (ε / t) (M / t), (t * Real.sin (t * y)) * μ.real (Icc y (M / t)) =
        t * ∫ y in Ioc (ε / t) (M / t), Real.sin (t * y) * μ.real (Icc (t * y / t) (M / t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
      rw [mul_div_cancel_left₀ y ht.ne']; ring
    rw [hmul, hcomp, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [hscale]
  have hcount :
      Set.Countable {u : ℝ | μ.real (Icc (u / t) (M / t)) ≠ μ.real (Ioc (u / t) (M / t))} := by
    have hsub : {u : ℝ | μ.real (Icc (u / t) (M / t)) ≠ μ.real (Ioc (u / t) (M / t))} ⊆
        (fun x ↦ t * x) '' {x : ℝ | 0 < μ {a : ℝ | a = x}} := by
      intro u hu
      refine ⟨u / t, ?_, mul_div_cancel₀ u ht.ne'⟩
      change 0 < μ {a : ℝ | a = u / t}
      refine pos_iff_ne_zero.mpr fun hzero ↦
        hu (le_antisymm ?_ (measureReal_mono Ioc_subset_Icc_self))
      have huni : Icc (u / t) (M / t) ⊆ Ioc (u / t) (M / t) ∪ {u / t} := fun x hx ↦
        (eq_or_lt_of_le hx.1).elim (fun h ↦ Or.inr (by simp [h])) (fun h ↦ Or.inl ⟨h, hx.2⟩)
      have hsing : μ {u / t} = 0 := by simpa only [Set.ofPred_eq_eq_singleton] using hzero
      calc μ.real (Icc (u / t) (M / t))
          ≤ μ.real (Ioc (u / t) (M / t) ∪ {u / t}) := measureReal_mono huni
        _ ≤ μ.real (Ioc (u / t) (M / t)) + μ.real {u / t} := measureReal_union_le _ _
        _ = μ.real (Ioc (u / t) (M / t)) := by simp [measureReal_def, hsing]
    exact ((Measure.countable_meas_level_set_pos (μ := μ) measurable_id).image _).mono hsub
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [ae_iff.mpr (hcount.measure_zero volume)] with u hu _
  rw [hu]

private lemma ibp_one_sub_cos_rpow {α ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    (1 - Real.cos ε) * ε ^ (-α) - (1 - Real.cos M) * M ^ (-α) +
      ∫ u in ε..M, Real.sin u * u ^ (-α) =
      α * ∫ u in ε..M, (1 - Real.cos u) * u ^ (-(α + 1)) := by
  have hu_pos : ∀ u ∈ uIcc ε M, 0 < u := fun u hu ↦ by
    rw [uIcc_of_le hεM] at hu; exact hε.trans_le hu.1
  have hu_deriv : ∀ u ∈ uIcc ε M, HasDerivAt (fun x : ℝ ↦ 1 - Real.cos x) (Real.sin u) u :=
    fun u _ ↦ by simpa using (Real.hasDerivAt_cos u).const_sub 1
  have hv_deriv : ∀ u ∈ uIcc ε M,
      HasDerivAt (fun x : ℝ ↦ x ^ (-α)) ((-α) * u ^ (-(α + 1))) u := fun u hu ↦ by
    have h := Real.hasDerivAt_rpow_const (x := u) (p := -α) (Or.inl (hu_pos u hu).ne')
    rwa [show -α - 1 = -(α + 1) by ring] at h
  have hu'_cont : ContinuousOn Real.sin (uIcc ε M) := Real.continuous_sin.continuousOn
  have hv'_cont : ContinuousOn (fun u : ℝ ↦ (-α) * u ^ (-(α + 1))) (uIcc ε M) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu ↦
      Or.inl (hu_pos u hu).ne')
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hu_deriv hv_deriv hu'_cont.intervalIntegrable hv'_cont.intervalIntegrable
  have hrew : ∫ u in ε..M, (1 - Real.cos u) * ((-α) * u ^ (-(α + 1))) =
      -α * ∫ u in ε..M, (1 - Real.cos u) * u ^ (-(α + 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hrew] at hibp
  linarith

private lemma pitman_small_region_bound {μ : Measure ℝ} [IsFiniteMeasure μ] {α : ℝ}
    (hα2 : α < 2) (hrv : IsRegularlyVarying (fun x ↦ μ.real (Ici x)) (-α)) :
    ∃ A > 0, ∀ ε ∈ Ioo (0 : ℝ) 1,
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (2 * ∫ x in Ioc (0 : ℝ) (ε / t), (1 - Real.cos (t * x)) ∂μ) /
          μ.real (Ici t⁻¹) ≤
          2 * A / (2 - α - (2 - α) / 2) * ε ^ (2 - α - (2 - α) / 2) + ε := by
  let F : ℝ → ℝ := fun x ↦ μ.real (Ici x)
  have hF_meas : Measurable F := measurable_measureReal_Ici μ
  let δ : ℝ := (2 - α) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hpow_pos : 0 < 2 - α - δ := by dsimp only [δ]; linarith
  obtain ⟨A, hA, T, hT, hFpos_T, hpot⟩ := hrv.hasPotterBound hF_meas δ hδ
  refine ⟨A, hA, fun ε hε ↦ ?_⟩
  have hL : IsSlowlyVarying (fun x ↦ x ^ α * F x) := by
    simpa only [neg_neg] using isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrv
  have hL_meas : Measurable (fun x ↦ x ^ α * F x) := (measurable_id.pow_const α).mul hF_meas
  have hgrow : Tendsto (fun x : ℝ ↦ x ^ (2 : ℝ) * F x) atTop atTop := by
    refine (hL.tendsto_rpow_mul_atTop hL_meas (ε := 2 - α) (by linarith)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← mul_assoc, ← Real.rpow_add hx, sub_add_cancel]
  have hsmall_term : Tendsto (fun t : ℝ ↦ μ.real univ * (t * T) ^ 2 / F t⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ μ.real univ * T ^ 2 / (x ^ (2 : ℝ) * F x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hgrow
    refine (h1.comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    dsimp only [Function.comp_apply]
    rw [Real.rpow_two, inv_pow, div_mul_eq_div_div, div_inv_eq_mul]; ring
  have hmin_pos : 0 < min T⁻¹ (ε / T) := lt_min (inv_pos.mpr hT) (div_pos hε.1 hT)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hmin_pos,
    tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop T),
    hsmall_term.eventually (Iio_mem_nhds hε.1)] with t (ht : 0 < t) ht_small htT hst
  have htT_lt : t * T < ε := (lt_div_iff₀ hT).mp (ht_small.2.trans_le (min_le_right _ _))
  have hFt_pos : 0 < F t⁻¹ := hFpos_T t⁻¹ htT
  have hint_sq : IntegrableOn (fun x : ℝ ↦ x ^ 2) (Ioc 0 (ε / t)) μ :=
    Integrable.of_bound (by fun_prop) ((ε / t) ^ 2) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
      exact pow_le_pow_left₀ hx.1.le hx.2 2)
  have hstep1 : 2 * ∫ x in Ioc (0 : ℝ) (ε / t), (1 - Real.cos (t * x)) ∂μ ≤
      t ^ 2 * ∫ x in Ioc (0 : ℝ) (ε / t), x ^ 2 ∂μ := by
    have hmono : ∫ x in Ioc (0 : ℝ) (ε / t), (1 - Real.cos (t * x)) ∂μ ≤
        ∫ x in Ioc (0 : ℝ) (ε / t), (t ^ 2 / 2) * x ^ 2 ∂μ :=
      setIntegral_mono_on (integrable_one_sub_cos_mul_measure μ t).integrableOn
        (hint_sq.const_mul _) measurableSet_Ioc fun x _ ↦ by
        calc 1 - Real.cos (t * x) ≤ (t * x) ^ 2 / 2 := one_sub_cos_le_sq_div_two (t * x)
          _ = (t ^ 2 / 2) * x ^ 2 := by ring
    rw [integral_const_mul] at hmono; linarith
  have hstep2 : t ^ 2 * ∫ x in Ioc (0 : ℝ) (ε / t), x ^ 2 ∂μ ≤
      2 * ∫ u in Ioo (0 : ℝ) ε, u * F (u / t) := by
    have hsq := integral_sq_Ioc_le (μ := μ) (R := ε / t) (div_pos hε.1 ht).le
    have hchg : t ^ 2 * ∫ y in Ioo (0 : ℝ) (ε / t), y * F y =
        ∫ u in Ioo (0 : ℝ) ε, u * F (u / t) := by
      have hc := intervalIntegral.integral_comp_mul_left
        (f := fun u : ℝ ↦ u * F (u / t)) (a := 0) (b := ε / t) (c := t) ht.ne'
      rw [mul_zero, mul_div_cancel₀ ε ht.ne', smul_eq_mul,
        intervalIntegral.integral_of_le (div_pos hε.1 ht).le,
        intervalIntegral.integral_of_le hε.1.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hc
      have h1 : t ^ 2 * ∫ y in Ioo (0 : ℝ) (ε / t), y * F y =
          t * ∫ y in Ioo (0 : ℝ) (ε / t), (t * y) * F (t * y / t) := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
        rw [mul_div_cancel_left₀ y ht.ne']; ring
      rw [h1, hc, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    nlinarith [sq_nonneg t]
  have hint_u : IntegrableOn (fun u : ℝ ↦ u * F (u / t)) (Ioo 0 ε) volume := by
    refine Integrable.of_bound
      (measurable_id.mul (hF_meas.comp (measurable_id.div_const t))).aestronglyMeasurable.restrict
      (ε * μ.real univ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu.1.le measureReal_nonneg)]
    exact mul_le_mul hu.2.le (measureReal_mono (subset_univ _)) measureReal_nonneg hε.1.le
  have hsplit : ∫ u in Ioo (0 : ℝ) ε, u * F (u / t) =
      (∫ u in Ioo (0 : ℝ) (t * T), u * F (u / t)) +
        (∫ u in Ico (t * T) ε, u * F (u / t)) := by
    rw [← setIntegral_union (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo _ _) (h2 : _ ∈ Ico _ _) ↦
          h1.2.not_ge h2.1)
        measurableSet_Ico (hint_u.mono_set (Ioo_subset_Ioo_right htT_lt.le))
        (hint_u.mono_set fun _ (hu : _ ∈ Ico _ _) ↦ ⟨(mul_pos ht hT).trans_le hu.1, hu.2⟩),
      Ioo_union_Ico_eq_Ioo (mul_pos ht hT) htT_lt.le]
  have hpart1 : 2 * ∫ u in Ioo (0 : ℝ) (t * T), u * F (u / t) ≤ μ.real univ * (t * T) ^ 2 := by
    have hle : ∫ u in Ioo (0 : ℝ) (t * T), u * F (u / t) ≤
        ∫ u in Ioo (0 : ℝ) (t * T), u * μ.real univ :=
      setIntegral_mono_on (hint_u.mono_set (Ioo_subset_Ioo_right htT_lt.le))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (mul_pos ht hT).le).mp
          ((continuous_id.mul continuous_const).intervalIntegrable _ _))
        measurableSet_Ioo fun u hu ↦
          mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hu.1.le
    have hcalc : ∫ u in Ioo (0 : ℝ) (t * T), u * μ.real univ = μ.real univ * (t * T) ^ 2 / 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (mul_pos ht hT).le]
      have hd : ∀ u ∈ uIcc (0 : ℝ) (t * T),
          HasDerivAt (fun z : ℝ ↦ μ.real univ * z ^ 2 / 2) (u * μ.real univ) u := fun u _ ↦ by
        convert ((hasDerivAt_pow 2 u).const_mul (μ.real univ)).div_const 2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.mul continuous_const).intervalIntegrable _ _)]; ring
    linarith
  have hpart2 : (2 * ∫ u in Ico (t * T) ε, u * F (u / t)) / F t⁻¹ ≤
      2 * A / (2 - α - δ) * ε ^ (2 - α - δ) := by
    have hpow_int : IntegrableOn (fun u : ℝ ↦ A * u ^ (1 - α - δ)) (Ico (t * T) ε) volume := by
      have hi : IntervalIntegrable (fun u : ℝ ↦ u ^ (1 - α - δ)) volume (t * T) ε :=
        intervalIntegral.intervalIntegrable_rpow' (by dsimp only [δ]; linarith)
      have hio : IntegrableOn (fun u : ℝ ↦ u ^ (1 - α - δ)) (Ico (t * T) ε) volume :=
        (integrableOn_Ico_iff_integrableOn_Ioo (μ := volume)
          (f := fun u : ℝ ↦ u ^ (1 - α - δ)) (by simp)).mpr
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le htT_lt.le).mp hi)
      exact hio.const_mul A
    have hmono : ∫ u in Ico (t * T) ε, u * (F (u / t) / F t⁻¹) ≤
        ∫ u in Ico (t * T) ε, A * u ^ (1 - α - δ) := by
      have hsub_u : Ico (t * T) ε ⊆ Ioo 0 ε := fun _ hu ↦ ⟨(mul_pos ht hT).trans_le hu.1, hu.2⟩
      have hdiv_u : IntegrableOn (fun u : ℝ ↦ u * F (u / t) / F t⁻¹) (Ico (t * T) ε) volume :=
        (hint_u.mono_set hsub_u).div_const (F t⁻¹)
      have hint_sub_u : IntegrableOn (fun u : ℝ ↦ u * (F (u / t) / F t⁻¹)) (Ico (t * T) ε) volume :=
        hdiv_u.congr_fun (fun _ _ ↦ by ring) measurableSet_Ico
      refine setIntegral_mono_on hint_sub_u hpow_int measurableSet_Ico fun u hu ↦ ?_
      have hu0 : 0 < u := (mul_pos ht hT).trans_le hu.1
      have hp := hpot t⁻¹ htT (u / t) ((le_div_iff₀ ht).mpr (by linarith [hu.1]))
      rw [show (u / t) / t⁻¹ = u by field_simp [ht.ne'],
        max_rpow_eq_of_le_one hu0 (hu.2.le.trans hε.2.le) hδ] at hp
      calc u * (F (u / t) / F t⁻¹)
          ≤ u * (A * u ^ (-α) * u ^ (-δ)) := mul_le_mul_of_nonneg_left hp hu0.le
        _ = A * (u ^ (1 : ℝ) * u ^ (-α) * u ^ (-δ)) := by rw [Real.rpow_one]; ring
        _ = A * u ^ (1 - α - δ) := by
            rw [← Real.rpow_add hu0, ← Real.rpow_add hu0, show 1 + -α + -δ = 1 - α - δ by ring]
    have hcalc : ∫ u in Ico (t * T) ε, A * u ^ (1 - α - δ) ≤
        A * ε ^ (2 - α - δ) / (2 - α - δ) := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le htT_lt.le,
        intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by dsimp only [δ]; linarith)),
        show 1 - α - δ + 1 = 2 - α - δ by ring]
      have hsub_le : (ε ^ (2 - α - δ) - (t * T) ^ (2 - α - δ)) / (2 - α - δ) ≤
          ε ^ (2 - α - δ) / (2 - α - δ) :=
        div_le_div_of_nonneg_right
          (sub_le_self _ (Real.rpow_nonneg (mul_pos ht hT).le _)) hpow_pos.le
      calc A * ((ε ^ (2 - α - δ) - (t * T) ^ (2 - α - δ)) / (2 - α - δ))
          ≤ A * (ε ^ (2 - α - δ) / (2 - α - δ)) := mul_le_mul_of_nonneg_left hsub_le hA.le
        _ = A * ε ^ (2 - α - δ) / (2 - α - δ) := by ring
    have hrew : (2 * ∫ u in Ico (t * T) ε, u * F (u / t)) / F t⁻¹ =
        2 * ∫ u in Ico (t * T) ε, u * (F (u / t) / F t⁻¹) := by
      rw [mul_div_assoc, ← integral_div]
      congr 1; exact setIntegral_congr_fun measurableSet_Ico fun _ _ ↦ by ring
    rw [hrew]
    linarith [show 2 * (A * ε ^ (2 - α - δ) / (2 - α - δ)) =
      2 * A / (2 - α - δ) * ε ^ (2 - α - δ) by ring]
  have hmain : (2 * ∫ x in Ioc (0 : ℝ) (ε / t), (1 - Real.cos (t * x)) ∂μ) / F t⁻¹ ≤
      (2 * ∫ u in Ioo (0 : ℝ) (t * T), u * F (u / t)) / F t⁻¹ +
        (2 * ∫ u in Ico (t * T) ε, u * F (u / t)) / F t⁻¹ := by
    rw [← add_div, ← mul_add, ← hsplit]
    exact div_le_div_of_nonneg_right (hstep1.trans hstep2) hFt_pos.le
  have h1 : (2 * ∫ u in Ioo (0 : ℝ) (t * T), u * F (u / t)) / F t⁻¹ ≤
      μ.real univ * (t * T) ^ 2 / F t⁻¹ :=
    div_le_div_of_nonneg_right hpart1 hFt_pos.le
  linarith [mem_Iio.mp hst]

private lemma pitman_mid_region_tendsto {μ : Measure ℝ} [IsFiniteMeasure μ] {α : ℝ}
    (hrv : IsRegularlyVarying (fun x ↦ μ.real (Ici x)) (-α))
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    Tendsto
      (fun t : ℝ ↦ (2 * ∫ x in Ioc (ε / t) (M / t), (1 - Real.cos (t * x)) ∂μ) /
        μ.real (Ici t⁻¹))
      (𝓝[>] 0)
      (𝓝 (2 * α * ∫ u in ε..M, (1 - Real.cos u) * u ^ (-(α + 1)))) := by
  let F : ℝ → ℝ := fun x ↦ μ.real (Ici x)
  have hM : 0 < M := hε.trans_le hεM
  have hIoi_lim : ∀ c > (0 : ℝ),
      Tendsto (fun t : ℝ ↦ μ.real (Ioi (c / t)) / F t⁻¹) (𝓝[>] 0) (𝓝 (c ^ (-α))) := fun c hc ↦
    ((tendsto_measureReal_Ioi_div_Ici hrv hc).comp tendsto_inv_nhdsGT_zero).congr fun t ↦ by
      simp only [Function.comp_apply, F, div_eq_mul_inv]
  have hIoc_lim : ∀ c, 0 < c → c ≤ M →
      Tendsto (fun t : ℝ ↦ μ.real (Ioc (c / t) (M / t)) / F t⁻¹) (𝓝[>] 0)
        (𝓝 (c ^ (-α) - M ^ (-α))) := fun c hc0 hcM ↦ by
    refine ((hIoi_lim c hc0).sub (hIoi_lim M hM)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hdisj : Disjoint (Ioc (c / t) (M / t)) (Ioi (M / t)) :=
      disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2
    have hadd : μ.real (Ioc (c / t) (M / t)) + μ.real (Ioi (M / t)) = μ.real (Ioi (c / t)) := by
      rw [← measureReal_union hdisj measurableSet_Ioi,
        Ioc_union_Ioi_eq_Ioi (div_le_div_of_nonneg_right hcM ht.le)]
    rw [← sub_div, eq_sub_of_add_eq hadd]
  have hterm1 := (hIoc_lim ε hε hεM).const_mul (1 - Real.cos ε)
  have hterm2 : Tendsto
      (fun t : ℝ ↦ ∫ u in Ioc ε M, Real.sin u * (μ.real (Ioc (u / t) (M / t)) / F t⁻¹))
      (𝓝[>] 0)
      (𝓝 (∫ u in Ioc ε M, Real.sin u * (u ^ (-α) - M ^ (-α)))) := by
    have hbound_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (ε / t) / F t⁻¹ ≤ ε ^ (-α) + 1 := by
      have hlim : Tendsto (fun t : ℝ ↦ F (ε / t) / F t⁻¹) (𝓝[>] 0) (𝓝 (ε ^ (-α))) :=
        ((hrv.tendsto_div hε).comp tendsto_inv_nhdsGT_zero).congr fun t ↦ by
          simp only [Function.comp_apply, F, div_eq_mul_inv]
      exact (hlim.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ ε ^ (-α) + 1) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · refine Eventually.of_forall fun t ↦ ?_
      have hm_Ioc : Measurable (fun u : ℝ ↦ μ.real (Ioc (u / t) (M / t))) := by
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · have hm : Monotone (fun u : ℝ ↦ μ.real (Ioc (u / t) (M / t))) := fun u v huv ↦
            measureReal_mono (Ioc_subset_Ioc_left (div_le_div_of_nonpos_of_le ht.le huv))
          exact hm.measurable
        · simp only [div_zero]; exact measurable_const
        · have ha : Antitone (fun u : ℝ ↦ μ.real (Ioc (u / t) (M / t))) := fun u v huv ↦
            measureReal_mono (Ioc_subset_Ioc_left (div_le_div_of_nonneg_right huv ht.le))
          exact ha.measurable
      exact (Real.measurable_sin.mul (hm_Ioc.div_const (F t⁻¹))).aestronglyMeasurable.restrict
    · filter_upwards [self_mem_nhdsWithin, hbound_ev] with t (ht : 0 < t) hbd
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)]
      have hle : μ.real (Ioc (u / t) (M / t)) ≤ F (ε / t) :=
        measureReal_mono fun _ hx ↦ (div_le_div_of_nonneg_right hu.1.le ht.le).trans hx.1.le
      calc |Real.sin u| * (μ.real (Ioc (u / t) (M / t)) / F t⁻¹)
          ≤ 1 * (F (ε / t) / F t⁻¹) :=
            mul_le_mul (Real.abs_sin_le_one u)
              (div_le_div_of_nonneg_right hle measureReal_nonneg)
              (div_nonneg measureReal_nonneg measureReal_nonneg) zero_le_one
        _ ≤ ε ^ (-α) + 1 := by linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (hIoc_lim u (hε.trans hu.1) hu.2).const_mul (Real.sin u)
  have hsum := (hterm1.add hterm2).const_mul 2
  have hval : 2 * ((1 - Real.cos ε) * (ε ^ (-α) - M ^ (-α)) +
      ∫ u in Ioc ε M, Real.sin u * (u ^ (-α) - M ^ (-α))) =
      2 * α * ∫ u in ε..M, (1 - Real.cos u) * u ^ (-(α + 1)) := by
    rw [← intervalIntegral.integral_of_le hεM]
    have hsplit_int : ∫ u in ε..M, Real.sin u * (u ^ (-α) - M ^ (-α)) =
        (∫ u in ε..M, Real.sin u * u ^ (-α)) - M ^ (-α) * (Real.cos ε - Real.cos M) := by
      have hi1 : IntervalIntegrable (fun u : ℝ ↦ Real.sin u * u ^ (-α)) volume ε M :=
        (Real.continuous_sin.continuousOn.mul
          (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ by
            rw [uIcc_of_le hεM] at hu; exact Or.inl (hε.trans_le hu.1).ne')).intervalIntegrable
      have hi2 : IntervalIntegrable (fun u : ℝ ↦ Real.sin u * M ^ (-α)) volume ε M :=
        (Real.continuous_sin.mul continuous_const).intervalIntegrable ε M
      have hsin : ∫ u in ε..M, Real.sin u * M ^ (-α) = M ^ (-α) * (Real.cos ε - Real.cos M) := by
        rw [intervalIntegral.integral_mul_const, integral_sin]; ring
      calc ∫ u in ε..M, Real.sin u * (u ^ (-α) - M ^ (-α))
          = ∫ u in ε..M, (Real.sin u * u ^ (-α) - Real.sin u * M ^ (-α)) :=
            intervalIntegral.integral_congr fun _ _ ↦ by ring
        _ = (∫ u in ε..M, Real.sin u * u ^ (-α)) - ∫ u in ε..M, Real.sin u * M ^ (-α) :=
            intervalIntegral.integral_sub hi1 hi2
        _ = (∫ u in ε..M, Real.sin u * u ^ (-α)) - M ^ (-α) * (Real.cos ε - Real.cos M) := by
            rw [hsin]
    rw [hsplit_int]
    linarith [ibp_one_sub_cos_rpow (α := α) hε hεM]
  rw [hval] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [integral_one_sub_cos_Ioc_eq_fubini ht hεM, mul_div_assoc, add_div, mul_div_assoc,
    ← integral_div]
  congr 2; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring

/-- **Pitman's Theorem 1 (1968), ratio form**: if $\mu$ is a symmetric finite Borel measure on
$\mathbb{R}$ whose right tail $x \mapsto \mu([x, \infty))$ is regularly varying of index
$-\alpha$ with $0 < \alpha < 2$, then
$(\mathrm{Re}\,\hat\mu(0) - \mathrm{Re}\,\hat\mu(t)) /
(\mathrm{pitmanConst}(\alpha) \cdot \mu([t^{-1}, \infty))) \to 1$ as $t \to 0^+$. -/
theorem tendsto_sub_re_charFun_div_measureReal_Ici {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsym : μ.map Neg.neg = μ) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hrv : IsRegularlyVarying (fun x ↦ μ.real (Ici x)) (-α)) :
    Tendsto (fun t : ℝ ↦
      ((charFun μ 0).re - (charFun μ t).re) / (pitmanConst α * μ.real (Ici t⁻¹)))
      (𝓝[>] 0) (𝓝 1) := by
  let F : ℝ → ℝ := fun x ↦ μ.real (Ici x)
  have hc_pos : 0 < pitmanConst α := pitmanConst_pos hα0 hα2
  suffices hraw : Tendsto (fun t : ℝ ↦ ((charFun μ 0).re - (charFun μ t).re) / F t⁻¹)
      (𝓝[>] 0) (𝓝 (pitmanConst α)) by
    have h1 := hraw.div_const (pitmanConst α)
    rw [div_self hc_pos.ne'] at h1
    exact h1.congr fun t ↦ by rw [div_div, mul_comm (F t⁻¹)]
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨A, hA, hsmall_all⟩ := pitman_small_region_bound hα2 hrv
  let β : ℝ := 2 - α - (2 - α) / 2
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hsmall_lim : Tendsto (fun ε : ℝ ↦ 2 * A / β * ε ^ β + ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ε ^ β) (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuous_rpow_const hβ_pos.le).continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [Real.zero_rpow hβ_pos.ne'] at h
    have h2 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, add_zero] using (h1.const_mul (2 * A / β)).add h2
  have htail_lim : Tendsto (fun M : ℝ ↦ 4 * M ^ (-α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hα0).const_mul 4
  have hint_full := integrableOn_one_sub_cos_mul_rpow_neg hα0 hα2
  have h_Ioc_top : Tendsto (fun M : ℝ ↦ ∫ u in Ioc (0 : ℝ) M, (1 - Real.cos u) * u ^ (-(α + 1)))
      atTop (𝓝 (∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * u ^ (-(α + 1)))) :=
    (intervalIntegral_tendsto_integral_Ioi 0 hint_full tendsto_id).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun M hM ↦ by
        dsimp only [id_eq]; rw [intervalIntegral.integral_of_le hM])
  obtain ⟨M, hM_tail, hM_gt1, hM_int⟩ :=
    ((htail_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 8))).and <|
      (eventually_gt_atTop (1 : ℝ)).and <|
      ((h_Ioc_top.const_mul (2 * α)).eventually
        (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < η / 8)))).exists
  have h_eps_lim : Tendsto
      (fun ε : ℝ ↦ 2 * α * ∫ u in ε..M, (1 - Real.cos u) * u ^ (-(α + 1)))
      (𝓝[>] 0) (𝓝 (2 * α * ∫ u in Ioc (0 : ℝ) M, (1 - Real.cos u) * u ^ (-(α + 1)))) := by
    have hint_M : IntervalIntegrable (fun u : ℝ ↦ (1 - Real.cos u) * u ^ (-(α + 1))) volume 0 M :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one.trans hM_gt1.le)).mpr
        (hint_full.mono_set Ioc_subset_Ioi_self)
    have hcont : ContinuousOn
        (fun ε : ℝ ↦ ∫ u in ε..M, (1 - Real.cos u) * u ^ (-(α + 1))) (uIcc 0 M) :=
      (intervalIntegral.continuousOn_primitive_interval' hint_M right_mem_uIcc).neg.congr
        fun ε _ ↦ by rw [Pi.neg_apply, intervalIntegral.integral_symm]
    have ht0 : Tendsto (fun ε : ℝ ↦ ∫ u in ε..M, (1 - Real.cos u) * u ^ (-(α + 1))) (𝓝[>] 0)
        (𝓝 (∫ u in (0 : ℝ)..M, (1 - Real.cos u) * u ^ (-(α + 1)))) :=
      ((hcont 0 left_mem_uIcc).mono fun x hx ↦ by
        rw [uIcc_of_le (zero_le_one.trans hM_gt1.le)]; exact ⟨hx.1.le, hx.2.le⟩).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT (zero_lt_one.trans hM_gt1)))
    rw [intervalIntegral.integral_of_le (zero_le_one.trans hM_gt1.le)] at ht0
    exact ht0.const_mul (2 * α)
  obtain ⟨ε, hε_Ioo, hε_small, hε_int⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
      ((hsmall_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 4))).and
        (h_eps_lim.eventually (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < η / 8))))).exists
  have hεM : ε ≤ M := hε_Ioo.2.le.trans hM_gt1.le
  have hmid_dist : |2 * α * (∫ u in ε..M, (1 - Real.cos u) * u ^ (-(α + 1))) - pitmanConst α| <
      η / 4 := by
    rw [← two_mul_mul_integral_one_sub_cos_mul_rpow_neg hα0 hα2]
    rw [Real.dist_eq] at hM_int hε_int
    linarith [abs_sub_le (2 * α * ∫ u in ε..M, (1 - Real.cos u) * u ^ (-(α + 1)))
      (2 * α * ∫ u in Ioc (0 : ℝ) M, (1 - Real.cos u) * u ^ (-(α + 1)))
      (2 * α * ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * u ^ (-(α + 1)))]
  have htail_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 4 * F (M / t) / F t⁻¹ < η / 4 := by
    have hlim : Tendsto (fun t : ℝ ↦ 4 * F (M / t) / F t⁻¹) (𝓝[>] 0) (𝓝 (4 * M ^ (-α))) :=
      (((hrv.tendsto_div (zero_lt_one.trans hM_gt1)).const_mul 4).comp
        tendsto_inv_nhdsGT_zero).congr fun t ↦ by
        simp only [Function.comp_apply, F, div_eq_mul_inv]; ring
    exact hlim.eventually (Iio_mem_nhds (by linarith [mem_Iio.mp hM_tail]))
  have hmid_ev := (pitman_mid_region_tendsto hrv hε_Ioo.1 hεM).eventually
    (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < η / 4))
  filter_upwards [self_mem_nhdsWithin, tendsto_inv_nhdsGT_zero.eventually hrv.1,
    hsmall_all ε hε_Ioo, hmid_ev, htail_ev] with t (ht : 0 < t) hFt_pos hsm hmid htl
  have hint_sub := integrable_one_sub_cos_mul_measure μ t
  have hdecomp : ∫ x in Ioi (0 : ℝ), (1 - Real.cos (t * x)) ∂μ =
      (∫ x in Ioc (0 : ℝ) (ε / t), (1 - Real.cos (t * x)) ∂μ) +
        (∫ x in Ioc (ε / t) (M / t), (1 - Real.cos (t * x)) ∂μ) +
        (∫ x in Ioi (M / t), (1 - Real.cos (t * x)) ∂μ) := by
    have h1 : Ioi (0 : ℝ) = Ioc (0 : ℝ) (ε / t) ∪ (Ioc (ε / t) (M / t) ∪ Ioi (M / t)) := by
      rw [Ioc_union_Ioi_eq_Ioi (div_le_div_of_nonneg_right hεM ht.le),
        Ioc_union_Ioi_eq_Ioi (div_pos hε_Ioo.1 ht).le]
    have hd1 : Disjoint (Ioc (0 : ℝ) (ε / t)) (Ioc (ε / t) (M / t) ∪ Ioi (M / t)) :=
      disjoint_left.mpr fun _ hx hy ↦ hy.elim (fun hy ↦ hx.2.not_gt hy.1)
        (fun hy ↦ (hx.2.trans (div_le_div_of_nonneg_right hεM ht.le)).not_gt hy)
    have hd2 : Disjoint (Ioc (ε / t) (M / t)) (Ioi (M / t)) :=
      disjoint_left.mpr fun _ hx hy ↦ hx.2.not_gt hy
    rw [h1, setIntegral_union hd1 (measurableSet_Ioc.union measurableSet_Ioi)
        hint_sub.integrableOn hint_sub.integrableOn,
      setIntegral_union hd2 measurableSet_Ioi
        hint_sub.integrableOn hint_sub.integrableOn, add_assoc]
  have hsm_nonneg : 0 ≤ (2 * ∫ x in Ioc (0 : ℝ) (ε / t), (1 - Real.cos (t * x)) ∂μ) / F t⁻¹ :=
    div_nonneg (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      one_sub_cos_nonneg _)) hFt_pos.le
  have htl_nonneg : 0 ≤ (2 * ∫ x in Ioi (M / t), (1 - Real.cos (t * x)) ∂μ) / F t⁻¹ :=
    div_nonneg (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      one_sub_cos_nonneg _)) hFt_pos.le
  have htl_le : (2 * ∫ x in Ioi (M / t), (1 - Real.cos (t * x)) ∂μ) / F t⁻¹ ≤
      4 * F (M / t) / F t⁻¹ := by
    have h1 : ∫ x in Ioi (M / t), (1 - Real.cos (t * x)) ∂μ ≤ ∫ _ in Ioi (M / t), (2 : ℝ) ∂μ :=
      setIntegral_mono_on hint_sub.integrableOn integrableOn_const measurableSet_Ioi fun x _ ↦ by
        linarith [Real.neg_one_le_cos (t * x)]
    rw [setIntegral_const, smul_eq_mul] at h1
    exact div_le_div_of_nonneg_right
      (by linarith [measureReal_mono (μ := μ) (Ioi_subset_Ici_self (a := M / t))]) hFt_pos.le
  have hsplit_eq : ((charFun μ 0).re - (charFun μ t).re) / F t⁻¹ =
      (2 * ∫ x in Ioc (0 : ℝ) (ε / t), (1 - Real.cos (t * x)) ∂μ) / F t⁻¹ +
        (2 * ∫ x in Ioc (ε / t) (M / t), (1 - Real.cos (t * x)) ∂μ) / F t⁻¹ +
        (2 * ∫ x in Ioi (M / t), (1 - Real.cos (t * x)) ∂μ) / F t⁻¹ := by
    rw [re_charFun_zero_sub_eq_two_mul_integral_Ioi hsym t, hdecomp]; ring
  rw [Real.dist_eq, hsplit_eq]; rw [Real.dist_eq] at hmid; rw [abs_lt] at hmid hmid_dist ⊢
  constructor <;> linarith

/-- **Pitman's Theorem 1 (1968), asymptotic equivalence form**:
$\mathrm{Re}\,\hat\mu(0) - \mathrm{Re}\,\hat\mu(t) \sim
\mathrm{pitmanConst}(\alpha) \cdot \mu([t^{-1}, \infty))$ as $t \to 0^+$. -/
theorem isEquivalent_sub_re_charFun_pitman {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsym : μ.map Neg.neg = μ) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hrv : IsRegularlyVarying (fun x ↦ μ.real (Ici x)) (-α)) :
    (fun t : ℝ ↦ (charFun μ 0).re - (charFun μ t).re) ~[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ pitmanConst α * μ.real (Ici t⁻¹)) :=
  isEquivalent_of_tendsto_one (tendsto_sub_re_charFun_div_measureReal_Ici hsym hα0 hα2 hrv)

/-- Under the hypotheses of Pitman's theorem, $t \mapsto \mathrm{Re}\,\hat\mu(0) -
\mathrm{Re}\,\hat\mu(t)$ is regularly varying of index $\alpha$ at $0^+$. -/
theorem isRegularlyVaryingAtZero_sub_re_charFun {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsym : μ.map Neg.neg = μ) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hrv : IsRegularlyVarying (fun x ↦ μ.real (Ici x)) (-α)) :
    IsRegularlyVaryingAtZero (fun t ↦ (charFun μ 0).re - (charFun μ t).re) α := by
  have h1 : IsRegularlyVaryingAtZero (fun t ↦ μ.real (Ici t⁻¹)) α := by
    simpa only [neg_neg] using isRegularlyVarying_iff_isRegularlyVaryingAtZero_inv.mp hrv
  have h2 : IsRegularlyVaryingAtZero (fun t ↦ pitmanConst α * μ.real (Ici t⁻¹)) α := by
    have hc := pitmanConst_pos hα0 hα2
    refine ⟨h1.1.mono fun _ ht ↦ mul_pos hc ht, fun c hc0 ↦ ?_⟩
    exact (h1.tendsto_div hc0).congr fun t ↦ by field_simp [hc.ne']
  exact h2.of_isEquivalent (isEquivalent_sub_re_charFun_pitman hsym hα0 hα2 hrv)

/-- Under the hypotheses of Pitman's theorem, $x \mapsto \mathrm{Re}\,\hat\mu(0) -
\mathrm{Re}\,\hat\mu(x^{-1})$ is regularly varying of index $-\alpha$ at $+\infty$. -/
theorem isRegularlyVarying_sub_re_charFun_inv {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsym : μ.map Neg.neg = μ) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hrv : IsRegularlyVarying (fun x ↦ μ.real (Ici x)) (-α)) :
    IsRegularlyVarying (fun x ↦ (charFun μ 0).re - (charFun μ x⁻¹).re) (-α) :=
  isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp
    (isRegularlyVaryingAtZero_sub_re_charFun hsym hα0 hα2 hrv)

/-- Global Hölder-type bound for characteristic functions under Pitman's hypotheses: for every
$0 < \varepsilon < \alpha$, there exists $C > 0$ such that
$|\mathrm{Re}\,\hat\mu(t) - \mathrm{Re}\,\hat\mu(0)| \le C |t|^\varepsilon$ for all
$t \in \mathbb{R}$. -/
theorem exists_const_sub_re_charFun_le_abs_rpow {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsym : μ.map Neg.neg = μ) {α ε : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hrv : IsRegularlyVarying (fun x ↦ μ.real (Ici x)) (-α)) (hε0 : 0 < ε) (hεα : ε < α) :
    ∃ C > 0, ∀ t : ℝ, |(charFun μ t).re - (charFun μ 0).re| ≤ C * |t| ^ ε := by
  let g : ℝ → ℝ := fun t ↦ (charFun μ 0).re - (charFun μ t).re
  have hrv_g := isRegularlyVaryingAtZero_sub_re_charFun hsym hα0 hα2 hrv
  have hℓ := isRegularlyVaryingAtZero_iff_isSlowlyVaryingAtZero_rpow_neg_mul.mp hrv_g
  have hℓ_meas : Measurable (fun t ↦ t ^ (-α) * g t) :=
    (measurable_id.pow_const (-α)).mul
      (measurable_const.sub (Complex.continuous_re.measurable.comp measurable_charFun))
  have hlt1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t / t ^ ε < 1 := by
    refine ((hℓ.tendsto_rpow_mul_nhds_zero hℓ_meas (sub_pos.mpr hεα)).eventually
      (Iio_mem_nhds zero_lt_one)).mp (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) hlt ↦ ?_)
    rwa [show t ^ (α - ε) * (t ^ (-α) * g t) = g t / t ^ ε by
      rw [← mul_assoc, ← Real.rpow_add ht, show α - ε + -α = -ε by ring, Real.rpow_neg ht.le,
        div_eq_inv_mul]] at hlt
  obtain ⟨δ, hδ_pos, hδ⟩ := eventually_nhdsWithin_iff.mp hlt1 |> Metric.eventually_nhds_iff.mp
  refine ⟨max 1 (2 * (charFun μ 0).re / δ ^ ε + 1),
    zero_lt_one.trans_le (le_max_left _ _), fun t ↦ ?_⟩
  have habs_eq : |(charFun μ t).re - (charFun μ 0).re| = g |t| := by
    rw [abs_sub_comm, abs_of_nonneg (re_charFun_zero_sub_nonneg hsym t)]
    dsimp only [g]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, re_charFun_neg]
  rw [habs_eq]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [g, Real.zero_rpow hε0.ne']
  · have ht_pos : 0 < |t| := abs_pos.mpr ht0
    by_cases hlt : |t| < δ
    · have h1 := hδ (by simpa [Real.dist_eq, abs_of_pos ht_pos] using hlt) ht_pos
      have h2 : g |t| ≤ 1 * |t| ^ ε := by
        rw [one_mul]; exact ((div_lt_one (Real.rpow_pos_of_pos ht_pos ε)).mp h1).le
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le ε))
    · have hpow : δ ^ ε ≤ |t| ^ ε := Real.rpow_le_rpow hδ_pos.le (not_lt.mp hlt) hε0.le
      have hnonneg : 0 ≤ 2 * (charFun μ 0).re := by
        rw [re_charFun_zero]; positivity [measureReal_nonneg (μ := μ) (s := univ)]
      calc g |t|
          ≤ 2 * (charFun μ 0).re := re_charFun_zero_sub_le hsym |t|
        _ = (2 * (charFun μ 0).re / δ ^ ε) * δ ^ ε := by
            field_simp [(Real.rpow_pos_of_pos hδ_pos ε).ne']
        _ ≤ (2 * (charFun μ 0).re / δ ^ ε + 1) * |t| ^ ε :=
            mul_le_mul (by linarith) hpow (Real.rpow_pos_of_pos hδ_pos ε).le
              (by positivity [div_nonneg hnonneg (Real.rpow_pos_of_pos hδ_pos ε).le])
        _ ≤ max 1 (2 * (charFun μ 0).re / δ ^ ε + 1) * |t| ^ ε :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht_pos.le ε)

/-- Any finite Borel measure $\mu$ on $\mathbb{R}$ whose right tail $x \mapsto \mu([x, \infty))$
is regularly varying of index $-\alpha$ with $\alpha < 2$ has infinite second moment. -/
theorem not_integrable_sq_of_isRegularlyVarying_tail {μ : Measure ℝ} [IsFiniteMeasure μ]
    {α : ℝ} (hα2 : α < 2)
    (hrv : IsRegularlyVarying (fun x ↦ μ.real (Ici x)) (-α)) :
    ¬ Integrable (fun x : ℝ ↦ x ^ 2) μ := by
  intro hint
  let F : ℝ → ℝ := fun x ↦ μ.real (Ici x)
  have hL : IsSlowlyVarying (fun x ↦ x ^ α * F x) := by
    simpa only [neg_neg] using isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrv
  have hL_meas : Measurable (fun x ↦ x ^ α * F x) :=
    (measurable_id.pow_const α).mul (measurable_measureReal_Ici μ)
  have hgrow : Tendsto (fun x : ℝ ↦ x ^ (2 : ℝ) * F x) atTop atTop := by
    refine (hL.tendsto_rpow_mul_atTop hL_meas (ε := 2 - α) (by linarith)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← mul_assoc, ← Real.rpow_add hx, sub_add_cancel]
  have hbound : ∀ x ≥ (0 : ℝ), x ^ (2 : ℝ) * F x ≤ ∫ y, y ^ 2 ∂μ := fun x hx ↦ by
    have hmono : ∫ _ in Ici x, x ^ 2 ∂μ ≤ ∫ y in Ici x, y ^ 2 ∂μ :=
      setIntegral_mono_on integrableOn_const hint.integrableOn measurableSet_Ici fun y hy ↦
        pow_le_pow_left₀ hx hy 2
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    rw [Real.rpow_two]
    exact hmono.trans (setIntegral_le_integral hint (ae_of_all _ fun y ↦ sq_nonneg y))
  obtain ⟨x, hx0, hxgt⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (hgrow.eventually_gt_atTop (∫ y, y ^ 2 ∂μ))).exists
  exact hxgt.not_ge (hbound x hx0)

end PitmanTheorem

/-! ### 5. Generalized Tail Inverse and Regular Variation Scaling -/

section TailInverse

/-- The generalized tail inverse $\mathrm{tailInv}(F)(y) = \inf\{x \ge 0 : F(x) \le y\}$ of a
nonincreasing tail function $F : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def tailInv (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {x : ℝ | 0 ≤ x ∧ F x ≤ y}

/-- Definitional unfolding of `tailInv F y`. -/
lemma tailInv_def (F : ℝ → ℝ) (y : ℝ) :
    tailInv F y = sInf {x : ℝ | 0 ≤ x ∧ F x ≤ y} := rfl

/-- The generalized tail inverse is always nonnegative. -/
theorem tailInv_nonneg (F : ℝ → ℝ) (y : ℝ) : 0 ≤ tailInv F y :=
  Real.sInf_nonneg fun _ hx ↦ hx.1

private lemma tailInv_set_nonempty {F : ℝ → ℝ}
    (hzero : Tendsto F atTop (𝓝 0)) {y : ℝ} (hy : 0 < y) :
    {x : ℝ | 0 ≤ x ∧ F x ≤ y}.Nonempty := by
  obtain ⟨x, hx0, hFx⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (hzero.eventually (Iio_mem_nhds hy))).exists
  exact ⟨x, hx0, hFx.le⟩

private lemma tailInv_set_bddBelow (F : ℝ → ℝ) (y : ℝ) :
    BddBelow {x : ℝ | 0 ≤ x ∧ F x ≤ y} :=
  ⟨0, fun _ hx ↦ hx.1⟩

/-- If $F$ is antitone on $[0, \infty)$, strictly positive on $(0, \infty)$, and vanishes at
$+\infty$, then $\mathrm{tailInv}(F)(y) \to +\infty$ as $y \to 0^+$. -/
theorem tendsto_tailInv_atTop {F : ℝ → ℝ} (hanti : AntitoneOn F (Ici 0))
    (hpos : ∀ x > 0, 0 < F x) (hzero : Tendsto F atTop (𝓝 0)) :
    Tendsto (tailInv F) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := zero_lt_one.trans_le (le_max_right M 1)
  filter_upwards [Ioo_mem_nhdsGT (hpos M' hM'_pos)] with y hy
  refine le_csInf (tailInv_set_nonempty hzero hy.1) fun x hx ↦ ?_
  by_contra hlt
  have hFx : F M' ≤ F x := hanti hx.1 hM'_pos.le ((not_le.mp hlt).le.trans (le_max_left M 1))
  linarith [hy.2, hx.2]

/-- If $F$ is antitone on $[0, \infty)$, strictly positive on $(0, \infty)$, vanishes at $+\infty$,
and is regularly varying of index $-\alpha < 0$ at $+\infty$, then $F(\mathrm{tailInv}(F)(y))
\sim y$ as $y \to 0^+$. -/
theorem isEquivalent_comp_tailInv {F : ℝ → ℝ} {α : ℝ} (hanti : AntitoneOn F (Ici 0))
    (hpos : ∀ x > 0, 0 < F x) (hzero : Tendsto F atTop (𝓝 0))
    (hrv : IsRegularlyVarying F (-α)) :
    (fun y ↦ F (tailInv F y)) ~[𝓝[>] (0 : ℝ)] id := by
  have htop : Tendsto (tailInv F) (𝓝[>] 0) atTop := tendsto_tailInv_atTop hanti hpos hzero
  suffices hinv : Tendsto (fun y ↦ y / F (tailInv F y)) (𝓝[>] 0) (𝓝 1) by
    have h := hinv.inv₀ one_ne_zero
    rw [inv_one] at h
    exact isEquivalent_of_tendsto_one (h.congr fun y ↦ by
      dsimp only [Pi.div_apply, id_eq]; rw [inv_div])
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)) (ε / 2) (half_pos hε)
  let η : ℝ := min (1 / 2) (δ / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hδ_pos)
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hη_ltδ : η < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hlow_dist : |(1 - η) ^ (-α) - 1| < ε / 2 := by
    simpa only [Real.one_rpow, Real.dist_eq] using hδ (by
      rw [Real.dist_eq]; simp only [sub_sub_cancel_left, abs_neg, abs_of_pos hη_pos]
      exact hη_ltδ)
  have hhigh_dist : |(1 + η) ^ (-α) - 1| < ε / 2 := by
    simpa only [Real.one_rpow, Real.dist_eq] using hδ (by
      rw [Real.dist_eq]; simp only [add_sub_cancel_left, abs_of_pos hη_pos]; exact hη_ltδ)
  filter_upwards [self_mem_nhdsWithin, htop.eventually (eventually_gt_atTop (0 : ℝ)),
    (((hrv.tendsto_div (sub_pos.mpr hη_lt1)).comp htop).eventually
      (Metric.ball_mem_nhds _ (half_pos hε))),
    (((hrv.tendsto_div (by linarith : 0 < 1 + η)).comp htop).eventually
      (Metric.ball_mem_nhds _ (half_pos hε)))] with y (hy : 0 < y) hty_pos hlow_ev hhigh_ev
  have hFty_pos : 0 < F (tailInv F y) := hpos (tailInv F y) hty_pos
  have h1 : y ≤ F ((1 - η) * tailInv F y) := by
    by_contra hlt
    have hle : tailInv F y ≤ (1 - η) * tailInv F y :=
      csInf_le (tailInv_set_bddBelow F y)
        ⟨(mul_pos (sub_pos.mpr hη_lt1) hty_pos).le, (not_le.mp hlt).le⟩
    nlinarith
  have h2 : F ((1 + η) * tailInv F y) ≤ y := by
    obtain ⟨x, hx, hxl⟩ := (csInf_lt_iff (tailInv_set_bddBelow F y)
      (tailInv_set_nonempty hzero hy)).mp (by nlinarith : tailInv F y < (1 + η) * tailInv F y)
    exact (hanti hx.1 (mul_pos (by linarith) hty_pos).le hxl.le).trans hx.2
  have hr1 := div_le_div_of_nonneg_right h1 hFty_pos.le
  have hr2 := div_le_div_of_nonneg_right h2 hFty_pos.le
  dsimp only [Function.comp_apply] at hlow_ev hhigh_ev
  rw [Real.dist_eq] at hlow_ev hhigh_ev ⊢
  rw [abs_lt]
  constructor <;> linarith [(abs_lt.mp hlow_ev).1, (abs_lt.mp hlow_ev).2,
    (abs_lt.mp hhigh_ev).1, (abs_lt.mp hhigh_ev).2,
    (abs_lt.mp hlow_dist).1, (abs_lt.mp hlow_dist).2,
    (abs_lt.mp hhigh_dist).1, (abs_lt.mp hhigh_dist).2]

/-- Regular variation of the generalized tail inverse at $0^+$: if $F$ is antitone on
$[0, \infty)$, positive on $(0, \infty)$, vanishes at $+\infty$, and is regularly varying of index
$-\alpha < 0$ at $+\infty$, then $\mathrm{tailInv}(F)$ is regularly varying of index $-\alpha^{-1}$
at $0^+$. -/
theorem isRegularlyVaryingAtZero_tailInv {F : ℝ → ℝ} {α : ℝ} (hanti : AntitoneOn F (Ici 0))
    (hpos : ∀ x > 0, 0 < F x) (hzero : Tendsto F atTop (𝓝 0))
    (hα : 0 < α) (hrv : IsRegularlyVarying F (-α)) :
    IsRegularlyVaryingAtZero (tailInv F) (-α⁻¹) := by
  let F₀ : ℝ → ℝ := fun x ↦ F (max x 0)
  have hF₀_anti : Antitone F₀ := fun x y hxy ↦
    hanti (le_max_right x 0) (le_max_right y 0) (max_le_max_right 0 hxy)
  have hF₀_eq : F₀ =ᶠ[atTop] F :=
    (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by dsimp only [F₀]; rw [max_eq_left hx]
  let G : ℝ → ℝ := fun x ↦ (F₀ x)⁻¹
  have hG_rv : IsRegularlyVarying G α := by
    have h := (hrv.congr hF₀_eq.symm).inv; rwa [neg_neg] at h
  have hG_meas : Measurable G := hF₀_anti.measurable.inv
  have htop : Tendsto (tailInv F) (𝓝[>] 0) atTop := tendsto_tailInv_atTop hanti hpos hzero
  have hcomp : (fun y ↦ F (tailInv F y)) ~[𝓝[>] (0 : ℝ)] id :=
    isEquivalent_comp_tailInv hanti hpos hzero hrv
  have hinv_top : IsAsymptoticInverseAtTop G (fun x ↦ tailInv F x⁻¹) := by
    refine ⟨htop.comp tendsto_inv_atTop_nhdsGT_zero, ?_⟩
    have h1 : (fun x ↦ (F (tailInv F x⁻¹))⁻¹) ~[atTop] id :=
      ((hcomp.inv).comp_tendsto tendsto_inv_atTop_nhdsGT_zero).congr_right
        (Eventually.of_forall fun _ ↦ by
          simp only [Function.comp_apply, Pi.inv_apply, id_eq, inv_inv])
    refine h1.congr_left ?_
    filter_upwards [(htop.comp tendsto_inv_atTop_nhdsGT_zero).eventually
      (eventually_ge_atTop (0 : ℝ))] with x hx
    dsimp only [Function.comp_apply, G, F₀] at hx ⊢
    rw [max_eq_left hx]
  have hrv_inv : IsRegularlyVarying (fun x ↦ tailInv F x⁻¹) (1 / α) :=
    hG_rv.isRegularlyVarying_of_comp_isEquivalent_id hG_meas hα hinv_top
  rw [one_div] at hrv_inv
  exact isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mpr
    (by simpa only [neg_neg] using hrv_inv)

/-- Regular variation of the rescaled inverse tail $u \mapsto (\mathrm{tailInv}(F)(u^{-2}))^{-1}$
of index $-2 / \alpha$ at $+\infty$. -/
theorem isRegularlyVarying_inv_tailInv_inv_sq {F : ℝ → ℝ} {α : ℝ} (hanti : AntitoneOn F (Ici 0))
    (hpos : ∀ x > 0, 0 < F x) (hzero : Tendsto F atTop (𝓝 0))
    (hα : 0 < α) (hrv : IsRegularlyVarying F (-α)) :
    IsRegularlyVarying (fun u : ℝ ↦ (tailInv F (u ^ (-2 : ℝ)))⁻¹) (-(2 / α)) := by
  have hrv_t := isRegularlyVaryingAtZero_tailInv hanti hpos hzero hα hrv
  have hinv_t : IsRegularlyVarying (fun x : ℝ ↦ (tailInv F x⁻¹)⁻¹) (-α⁻¹) := by
    have h := (isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp hrv_t).inv
    rwa [neg_neg] at h
  have hsq_top : Tendsto (fun u : ℝ ↦ u ^ (2 : ℝ)) atTop atTop := tendsto_rpow_atTop two_pos
  refine ⟨?_, fun c hc ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hsq_top.eventually hinv_t.1] with u hu hpos_u
    rwa [← Real.rpow_neg hu.le] at hpos_u
  · have hlim := (hinv_t.tendsto_div (Real.rpow_pos_of_pos hc 2)).comp hsq_top
    rw [show (c ^ (2 : ℝ)) ^ (-α⁻¹) = c ^ (-(2 / α)) by
      rw [← Real.rpow_mul hc.le]; congr 1; ring] at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Real.rpow_neg (mul_pos hc hu).le, Real.mul_rpow hc.le hu.le, Real.rpow_neg hu.le]

/-- Canonical slowly varying factorization of $u \mapsto (\mathrm{tailInv}(F)(u^{-2}))^{-1}$:
there exists a slowly varying function $\ell$ at $+\infty$ such that
$(\mathrm{tailInv}(F)(u^{-2}))^{-1} = u^{-2 / \alpha} \ell(u)$ for all $u > 0$. -/
theorem exists_isSlowlyVarying_inv_tailInv_inv_sq {F : ℝ → ℝ} {α : ℝ}
    (hanti : AntitoneOn F (Ici 0)) (hpos : ∀ x > 0, 0 < F x) (hzero : Tendsto F atTop (𝓝 0))
    (hα : 0 < α) (hrv : IsRegularlyVarying F (-α)) :
    ∃ ℓ : ℝ → ℝ, IsSlowlyVarying ℓ ∧
      ∀ u > 0, (tailInv F (u ^ (-2 : ℝ)))⁻¹ = u ^ (-(2 / α)) * ℓ u := by
  have hrv_u := isRegularlyVarying_inv_tailInv_inv_sq hanti hpos hzero hα hrv
  refine ⟨fun u ↦ u ^ (2 / α) * (tailInv F (u ^ (-2 : ℝ)))⁻¹, ?_, fun u hu ↦ ?_⟩
  · simpa only [neg_neg] using isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrv_u
  · rw [← mul_assoc, ← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Exact power-law asymptotic inverse: if $F$ is antitone on $[0, \infty)$, positive on
$(0, \infty)$, vanishes at $+\infty$, and $F(x) \sim c x^{-\alpha}$ as $x \to +\infty$ with
$c, \alpha > 0$, then $\mathrm{tailInv}(F)(y) \sim (y / c)^{-\alpha^{-1}}$ as $y \to 0^+$. -/
theorem isEquivalent_tailInv_of_isEquivalent_const_mul_rpow {F : ℝ → ℝ} {c α : ℝ}
    (hanti : AntitoneOn F (Ici 0)) (hpos : ∀ x > 0, 0 < F x) (hzero : Tendsto F atTop (𝓝 0))
    (hc : 0 < c) (hα : 0 < α) (heq : F ~[atTop] (fun x ↦ c * x ^ (-α))) :
    tailInv F ~[𝓝[>] (0 : ℝ)] (fun y ↦ (y / c) ^ (-α⁻¹)) := by
  have hrv : IsRegularlyVarying F (-α) :=
    (((isSlowlyVarying_const hc).rpow_mul (-α)).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)).of_isEquivalent heq
  have htop : Tendsto (tailInv F) (𝓝[>] 0) atTop := tendsto_tailInv_atTop hanti hpos hzero
  have heq_comp : (fun y ↦ c * (tailInv F y) ^ (-α)) ~[𝓝[>] (0 : ℝ)] id :=
    (heq.symm.comp_tendsto htop).trans (isEquivalent_comp_tailInv hanti hpos hzero hrv)
  have hpow_lim := ((isEquivalent_iff_tendsto_one
    (eventually_mem_nhdsWithin.mono fun _ (hy : 0 < _) ↦ hy.ne')).mp heq_comp).rpow_const
    (p := -α⁻¹) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hpow_lim
  refine isEquivalent_of_tendsto_one (hpow_lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, htop.eventually (eventually_gt_atTop (0 : ℝ))] with
    y (hy : 0 < y) hty
  dsimp only [Pi.div_apply, id_eq]
  rw [show c * (tailInv F y) ^ (-α) / y = (tailInv F y) ^ (-α) / (y / c) by
      field_simp [hc.ne', hy.ne'],
    Real.div_rpow (Real.rpow_pos_of_pos hty (-α)).le (div_pos hy hc).le,
    ← Real.rpow_mul hty.le, neg_mul_neg, mul_inv_cancel₀ hα.ne', Real.rpow_one]

end TailInverse

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: the symmetric Cauchy law `TauCeti.Probability.stableMeasure 1 0 1 0`
has right tail $x \mapsto \mu([x, \infty))$ regularly varying of index $-1$ at $+\infty$. -/
theorem isRegularlyVarying_stableMeasure_one_tail :
    IsRegularlyVarying (fun x : ℝ ↦ (TauCeti.Probability.stableMeasure 1 0 1 0).real (Ici x))
      (-1) := by
  let μ : Measure ℝ := TauCeti.Probability.stableMeasure 1 0 1 0
  have hIoi : Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) * μ.real (Ioi x)) atTop
      (𝓝 (TauCeti.Probability.stableTailConstant 1 * (1 : ℝ) ^ (1 : ℝ) * (1 + 0))) :=
    TauCeti.Probability.tendsto_rpow_mul_stableMeasure_real_Ioi
      (α := 1) (β := 0) (s := 1) (m := 0) ⟨zero_lt_one, one_lt_two⟩ (by simp)
  have hconst : TauCeti.Probability.stableTailConstant 1 * (1 : ℝ) ^ (1 : ℝ) * (1 + 0) =
      Real.pi⁻¹ := by
    rw [TauCeti.Probability.stableTailConstant_def, Real.Gamma_one, mul_one,
      Real.sin_pi_div_two, one_mul, Real.one_rpow, mul_one, add_zero, mul_one, one_div]
  rw [hconst] at hIoi
  have hIci_lim : Tendsto (fun x : ℝ ↦ x * μ.real (Ici x)) atTop (𝓝 Real.pi⁻¹) := by
    have hcont : Tendsto (fun c : ℝ ↦ Real.pi⁻¹ / c) (𝓝 (1 : ℝ)) (𝓝 Real.pi⁻¹) := by
      have h : Tendsto (fun c : ℝ ↦ Real.pi⁻¹ / c) (𝓝 (1 : ℝ)) (𝓝 (Real.pi⁻¹ / 1)) :=
        tendsto_const_nhds.div tendsto_id (one_ne_zero : (1 : ℝ) ≠ 0)
      rwa [div_one] at h
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hIoi.eventually (Ioi_mem_nhds ha)] with x hx hlt
      rw [Real.rpow_one] at hlt
      exact hlt.trans_le (mul_le_mul_of_nonneg_left (measureReal_mono Ioi_subset_Ici_self) hx.le)
    · obtain ⟨c, hc_Ioo, hcb⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
        ((hcont.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hb))).exists
      have hsc : Tendsto (fun x : ℝ ↦ x * μ.real (Ioi (c * x))) atTop (𝓝 (Real.pi⁻¹ / c)) := by
        refine ((hIoi.comp (tendsto_id.const_mul_atTop hc_Ioo.1)).div_const c).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
        dsimp only [Function.comp_apply, id_eq]; rw [Real.rpow_one]; field_simp [hc_Ioo.1.ne']
      filter_upwards [eventually_gt_atTop (0 : ℝ), hsc.eventually (Iio_mem_nhds hcb)] with x hx hlt
      exact (mul_le_mul_of_nonneg_left
        (measureReal_mono (Ici_subset_Ioi.mpr (by nlinarith [hc_Ioo.2]))) hx.le).trans_lt hlt
  have heq : (fun x : ℝ ↦ μ.real (Ici x)) ~[atTop] (fun x : ℝ ↦ Real.pi⁻¹ * x ^ (-1 : ℝ)) := by
    refine isEquivalent_of_tendsto_one ?_
    have h1 := hIci_lim.mul_const Real.pi
    rw [inv_mul_cancel₀ Real.pi_ne_zero] at h1
    refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [Pi.div_apply]; rw [Real.rpow_neg_one]; field_simp [Real.pi_ne_zero, hx.ne']
  exact (((isSlowlyVarying_const (inv_pos.mpr Real.pi_pos)).rpow_mul (-1)).congr
    (Eventually.of_forall fun _ ↦ mul_comm _ _)).of_isEquivalent heq

/-- Concrete Pitman theorem witness: the symmetric Cauchy law
`TauCeti.Probability.stableMeasure 1 0 1 0` satisfies all hypotheses of Pitman's Theorem 1 with
$\alpha = 1$ and $\mathrm{pitmanConst}(1) = \pi$. -/
theorem tendsto_sub_re_charFun_stableMeasure_one :
    Tendsto (fun t : ℝ ↦
      ((charFun (TauCeti.Probability.stableMeasure 1 0 1 0) 0).re -
        (charFun (TauCeti.Probability.stableMeasure 1 0 1 0) t).re) /
        (Real.pi * (TauCeti.Probability.stableMeasure 1 0 1 0).real (Ici t⁻¹)))
      (𝓝[>] 0) (𝓝 1) := by
  have hsym : (TauCeti.Probability.stableMeasure 1 0 1 0).map Neg.neg =
      TauCeti.Probability.stableMeasure 1 0 1 0 := by
    simpa only [neg_zero] using TauCeti.Probability.stableMeasure_map_neg 1 0 1 0
  simpa only [pitmanConst_one] using
    tendsto_sub_re_charFun_div_measureReal_Ici hsym zero_lt_one one_lt_two
      isRegularlyVarying_stableMeasure_one_tail

/-- Sharpness witness: the standard Gaussian measure `gaussianReal 0 1` has finite second moment,
so its right tail $x \mapsto \gamma([x, \infty))$ is not regularly varying of index $-\alpha$ for
any $\alpha < 2$. -/
theorem not_isRegularlyVarying_gaussianReal_tail {α : ℝ} (hα2 : α < 2) :
    ¬ IsRegularlyVarying (fun x : ℝ ↦ (gaussianReal 0 1).real (Ici x)) (-α) := fun hrv ↦
  not_integrable_sq_of_isRegularlyVarying_tail hα2 hrv
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp (memLp_id_gaussianReal 2))

end Witnesses

end Asymptotics
