module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential Tail Integrals of Regularly Varying Functions

This module formalizes Bingham–Goldie–Teugels Theorem 4.12.10 on the logarithmic tail
asymptotics of exponential integrals $\int_x^{\infty} \mathrm{e}^{-g(y)}\,\mathrm{d}y$ for a
measurable regularly varying function $g$ of strictly positive index $\theta > 0$:
$$
  -\log \int_{x}^{\infty} \mathrm{e}^{-g(y)}\,\mathrm{d}y \sim g(x)
  \qquad \text{as } x \to +\infty.
$$

## Main declarations

- `Asymptotics.IsRegularlyVarying.tendsto_atTop_of_pos`: divergence $g(x) \to +\infty$ for
  measurable regularly varying functions of positive index $\theta > 0$.
- `Asymptotics.IsRegularlyVarying.tendsto_log_div_atTop`: logarithmic negligibility
  $\log x / g(x) \to 0$ as $x \to +\infty$ for measurable regularly varying $g$ with $\theta > 0$.
- `Asymptotics.IsRegularlyVarying.eventually_integrableOn_exp_neg_Ioi`: eventual Lebesgue
  integrability of $y \mapsto \mathrm{e}^{-g(y)}$ on $(x, \infty)$ for measurable regularly varying
  $g$ with $\theta > 0$.
- `Asymptotics.IsRegularlyVarying.isEquivalent_neg_log_integral_exp_neg`: Bingham–Goldie–Teugels
  logarithmic tail equivalence $-\log \int_x^\infty \mathrm{e}^{-g(y)}\,\mathrm{d}y \sim g(x)$.
- `Asymptotics.exists_isRegularlyVarying_isEquivalent_neg_log_integral_exp_neg`,
  `Asymptotics.not_integrableOn_exp_neg_log_Ioi`: non-vacuity witness ($g(x) = x$, $\theta = 1$)
  and boundary sharpness at index $\theta = 0$ ($g(x) = \log x$).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Divergence, Logarithmic Negligibility, and Exponential Tail Integrability -/

/-- A Borel measurable regularly varying function $g$ of strictly positive index $\theta > 0$
diverges to $+\infty$ as $x \to +\infty$. -/
private theorem IsRegularlyVarying.tendsto_atTop_of_pos {g : ℝ → ℝ} {θ : ℝ}
    (hg : IsRegularlyVarying g θ) (hmeas : Measurable g) (hθ : 0 < θ) :
    Tendsto g atTop atTop := by
  let L : ℝ → ℝ := fun x ↦ x ^ (-θ) * g x
  have hL : IsSlowlyVarying L := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hg
  have hL_meas : Measurable L := (measurable_id.pow_const (-θ)).mul hmeas
  refine (hL.tendsto_rpow_mul_atTop hL_meas hθ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [L]
  rw [← mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul]

/-- For a Borel measurable regularly varying function $g$ of strictly positive index $\theta > 0$,
$\lim_{x \to +\infty} \log x / g(x) = 0$. -/
theorem IsRegularlyVarying.tendsto_log_div_atTop {g : ℝ → ℝ} {θ : ℝ}
    (hg : IsRegularlyVarying g θ) (hmeas : Measurable g) (hθ : 0 < θ) :
    Tendsto (fun x ↦ Real.log x / g x) atTop (𝓝 0) := by
  have hθ2 : 0 < θ / 2 := half_pos hθ
  let L : ℝ → ℝ := fun x ↦ x ^ (-θ) * g x
  have hL : IsSlowlyVarying L := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hg
  have hL_meas : Measurable L := (measurable_id.pow_const (-θ)).mul hmeas
  have h_mid_top : Tendsto (fun x : ℝ ↦ x ^ (θ / 2) * L x) atTop atTop :=
    hL.tendsto_rpow_mul_atTop hL_meas hθ2
  have h_log_y : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h_log_rpow : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (θ / 2)) atTop (𝓝 0) := by
    have hcomp := (tendsto_const_nhds (x := (θ / 2)⁻¹)).mul
      (h_log_y.comp (tendsto_rpow_atTop hθ2))
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply]
    rw [Real.log_rpow hx]
    field_simp [hθ2.ne']
  have h_prod : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (θ / 2)) * (x ^ (θ / 2) * L x)⁻¹)
      atTop (𝓝 (0 * 0)) := h_log_rpow.mul (tendsto_inv_atTop_zero.comp h_mid_top)
  rw [mul_zero] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_apply, L]
  have hxp_ne : (x ^ (θ / 2)) ≠ 0 := (Real.rpow_pos_of_pos hx (θ / 2)).ne'
  have hg_fac : x ^ (θ / 2) * (x ^ (-θ) * g x) = x ^ (-(θ / 2)) * g x := by
    rw [← mul_assoc, ← Real.rpow_add hx]
    ring_nf
  have h_inv_rpow : (x ^ (-(θ / 2)))⁻¹ = x ^ (θ / 2) := by
    rw [Real.rpow_neg hx.le, inv_inv]
  rw [hg_fac, mul_inv, h_inv_rpow]
  field_simp [hxp_ne]

/-- For a Borel measurable regularly varying function $g$ of strictly positive index $\theta > 0$,
$y \mapsto \mathrm{e}^{-g(y)}$ is eventually Lebesgue integrable on $(x, \infty)$. -/
theorem IsRegularlyVarying.eventually_integrableOn_exp_neg_Ioi {g : ℝ → ℝ} {θ : ℝ}
    (hg : IsRegularlyVarying g θ) (hmeas : Measurable g) (hθ : 0 < θ) :
    ∀ᶠ x in atTop, IntegrableOn (fun y ↦ Real.exp (-g y)) (Ioi x) volume := by
  have h_ev : ∀ᶠ y in atTop, 2 * Real.log y ≤ g y := by
    have hlim := hg.tendsto_log_div_atTop hmeas hθ
    filter_upwards [hg.eventually_pos, eventually_gt_atTop (1 : ℝ),
      hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with y hgy hy1 hdiv
    have h1 : Real.log y < (1 / 2) * g y := (div_lt_iff₀ hgy).mp hdiv
    linarith
  obtain ⟨X, hX⟩ := eventually_atTop.mp h_ev
  refine eventually_atTop.mpr ⟨max X 1, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le ((le_max_right X 1).trans hx)
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx_pos)
    (Real.measurable_exp.comp hmeas.neg).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy_pos : 0 < y := hx_pos.trans hy
  have hgy : 2 * Real.log y ≤ g y := hX y (((le_max_left X 1).trans hx).trans hy.le)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc Real.exp (-g y) ≤ Real.exp ((-2 : ℝ) * Real.log y) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = y ^ (-2 : ℝ) := by rw [mul_comm, ← Real.rpow_def_of_pos hy_pos]

/-! ### 2. Bingham–Goldie–Teugels Exponential Tail Asymptotics -/

private lemma integrableOn_exp_neg_rpow_Ioi {r M : ℝ} (hr : 0 < r) (hM : 1 < M) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(u ^ r))) (Ioi M) volume := by
  have h_rv : IsRegularlyVarying (fun u : ℝ ↦ u ^ r) r := isRegularlyVarying_rpow r
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp
    (h_rv.eventually_integrableOn_exp_neg_Ioi (measurable_id.pow_const r) hr)
  let U : ℝ := max M U₀
  have hMU : M ≤ U := le_max_left M U₀
  have h_ioc : IntegrableOn (fun u : ℝ ↦ Real.exp (-(u ^ r))) (Ioc M U) volume := by
    have hcont : ContinuousOn (fun u : ℝ ↦ Real.exp (-(u ^ r))) (Icc M U) := by
      refine Real.continuous_exp.comp_continuousOn (ContinuousOn.neg ?_)
      exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦
        Or.inl ((zero_lt_one.trans hM).trans_le hu.1).ne'
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h_ioi : IntegrableOn (fun u : ℝ ↦ Real.exp (-(u ^ r))) (Ioi U) volume :=
    hU₀ U (le_max_right M U₀)
  rw [← Ioc_union_Ioi_eq_Ioi hMU]
  exact h_ioc.union h_ioi

private lemma eventually_integral_exp_neg_ge {g : ℝ → ℝ} {θ η : ℝ}
    (hg : IsRegularlyVarying g θ) (hmeas : Measurable g) (hθ : 0 < θ) (hη : 0 < η) :
    ∀ᶠ x in atTop, Real.exp (-(1 + η) * g x) ≤ ∫ y in Ioi x, Real.exp (-g y) := by
  let δ : ℝ := (1 + η / 2) ^ (1 / θ)
  have h1η2 : 1 < 1 + η / 2 := by linarith
  have hδ : 1 < δ := Real.one_lt_rpow h1η2 (one_div_pos.mpr hθ)
  have hδ_pow : δ ^ θ = 1 + η / 2 := by
    dsimp only [δ]
    rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hθ.ne', Real.rpow_one]
  have h_uct := Metric.tendstoUniformlyOn_iff.mp
    (hg.tendstoUniformlyOn_div hmeas (a := 1) (b := δ) zero_lt_one) (η / 4) (by linarith)
  have h_x_large : ∀ᶠ x in atTop, 1 ≤ (δ - 1) * x := by
    have hlim : Tendsto (fun x : ℝ ↦ (δ - 1) * x) atTop atTop :=
      tendsto_id.const_mul_atTop (sub_pos.mpr hδ)
    exact hlim.eventually_ge_atTop 1
  filter_upwards [eventually_gt_atTop (0 : ℝ), hg.eventually_pos,
    hg.eventually_integrableOn_exp_neg_Ioi hmeas hθ, h_uct, h_x_large] with
    x hx_pos hgx hint h_unif hxδ
  have h_sub : Ioc x (δ * x) ⊆ Ioi x := fun y hy ↦ hy.1
  have h_mono_set : ∫ y in Ioc x (δ * x), Real.exp (-g y) ≤
      ∫ y in Ioi x, Real.exp (-g y) :=
    setIntegral_mono_set hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _) h_sub.eventuallySubset
  have h_point : ∀ y ∈ Ioc x (δ * x),
      Real.exp (-(1 + 3 * η / 4) * g x) ≤ Real.exp (-g y) := by
    intro y hy
    have hu_mem : y / x ∈ Icc (1 : ℝ) δ :=
      ⟨(one_le_div hx_pos).mpr hy.1.le, (div_le_iff₀ hx_pos).mpr hy.2⟩
    have hdist : |(y / x) ^ θ - g (y / x * x) / g x| < η / 4 := by
      simpa [Real.dist_eq] using h_unif (y / x) hu_mem
    have h_ratio : g y / g x ≤ (y / x) ^ θ + η / 4 := by
      rw [div_mul_cancel₀ y hx_pos.ne'] at hdist
      linarith [(abs_lt.mp hdist).1]
    have h_rpow_le : (y / x) ^ θ ≤ δ ^ θ :=
      Real.rpow_le_rpow (div_nonneg (hx_pos.trans hy.1).le hx_pos.le) hu_mem.2 hθ.le
    have hgy_le : g y ≤ (1 + 3 * η / 4) * g x := by
      have h1 : g y / g x ≤ 1 + 3 * η / 4 := by linarith
      exact (div_le_iff₀ hgx).mp h1
    exact Real.exp_le_exp.mpr (by linarith)
  have h_const_int : ∫ _ in Ioc x (δ * x), Real.exp (-(1 + 3 * η / 4) * g x) ≤
      ∫ y in Ioc x (δ * x), Real.exp (-g y) :=
    setIntegral_mono_on (integrableOn_const (by simp))
      (hint.mono_set h_sub) measurableSet_Ioc h_point
  have h_eval : ∫ _ in Ioc x (δ * x), Real.exp (-(1 + 3 * η / 4) * g x) =
      ((δ - 1) * x) * Real.exp (-(1 + 3 * η / 4) * g x) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by nlinarith), smul_eq_mul]
    ring
  have h_pref : Real.exp (-(η / 4) * g x) ≤ (δ - 1) * x :=
    (Real.exp_le_one_iff.mpr (by nlinarith)).trans hxδ
  calc Real.exp (-(1 + η) * g x)
      = Real.exp (-(η / 4) * g x) * Real.exp (-(1 + 3 * η / 4) * g x) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ ((δ - 1) * x) * Real.exp (-(1 + 3 * η / 4) * g x) :=
        mul_le_mul_of_nonneg_right h_pref (Real.exp_nonneg _)
    _ = ∫ _ in Ioc x (δ * x), Real.exp (-(1 + 3 * η / 4) * g x) := h_eval.symm
    _ ≤ ∫ y in Ioc x (δ * x), Real.exp (-g y) := h_const_int
    _ ≤ ∫ y in Ioi x, Real.exp (-g y) := h_mono_set

private lemma eventually_integral_exp_neg_le {g : ℝ → ℝ} {θ η : ℝ}
    (hg : IsRegularlyVarying g θ) (hmeas : Measurable g) (hθ : 0 < θ) (hη : 0 < η) :
    ∀ᶠ x in atTop, ∫ y in Ioi x, Real.exp (-g y) ≤ Real.exp (-(1 - η) * g x) := by
  have hθ2 : 0 < θ / 2 := half_pos hθ
  obtain ⟨A, hA, T, hT, hpos_T, hpot⟩ := hg.hasPotterBound hmeas (θ / 2) hθ2
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hθ2).eventually_ge_atTop (2 * A))
  let M : ℝ := max 2 M₀
  have hM_gt1 : 1 < M := by linarith [le_max_left (2 : ℝ) M₀]
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
  have hAM : 2 ≤ A⁻¹ * M ^ (θ / 2) := by
    have h1 : 2 * A ≤ M ^ (θ / 2) := hM₀ M (le_max_right 2 M₀)
    rw [inv_mul_eq_div, le_div_iff₀ hA]
    linarith
  let C₀ : ℝ := ∫ u in Ioi M, Real.exp (-(u ^ (θ / 2)))
  have hC₀_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-(u ^ (θ / 2)))) (Ioi M) volume :=
    integrableOn_exp_neg_rpow_Ioi hθ2 hM_gt1
  have hC₀_nonneg : 0 ≤ C₀ := integral_nonneg fun _ ↦ Real.exp_nonneg _
  let K : ℝ := M - 1 + C₀
  have hK_pos : 0 < K := by linarith
  have h_uct := Metric.tendstoUniformlyOn_iff.mp
    (hg.tendstoUniformlyOn_div hmeas (a := 1) (b := M) zero_lt_one) (η / 2) (half_pos hη)
  have h_g_top := hg.tendsto_atTop_of_pos hmeas hθ
  have h_log_div := hg.tendsto_log_div_atTop hmeas hθ
  have h_pref_ev : ∀ᶠ x in atTop, x * K ≤ Real.exp ((η / 2) * g x) := by
    have hlim : Tendsto (fun x : ℝ ↦ Real.log x / g x + Real.log K / g x) atTop (𝓝 (0 + 0)) :=
      h_log_div.add (tendsto_const_nhds.div_atTop h_g_top)
    rw [add_zero] at hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ), hg.eventually_pos,
      hlim.eventually (gt_mem_nhds (half_pos hη))] with x hx_pos hgx hsum
    have hlog_le : Real.log (x * K) ≤ (η / 2) * g x := by
      rw [Real.log_mul hx_pos.ne' hK_pos.ne']
      have hdiv : (Real.log x + Real.log K) / g x < η / 2 := by rwa [add_div]
      exact ((div_lt_iff₀ hgx).mp hdiv).le
    calc x * K = Real.exp (Real.log (x * K)) := (Real.exp_log (mul_pos hx_pos hK_pos)).symm
      _ ≤ Real.exp ((η / 2) * g x) := Real.exp_le_exp.mpr hlog_le
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop T, hg.eventually_pos,
    hg.eventually_integrableOn_exp_neg_Ioi hmeas hθ, h_uct,
    h_g_top.eventually_ge_atTop (2 * A), h_pref_ev] with
    x hx_pos hxT hgx hint h_unif hgx_2A h_pref
  have h_pot_lower : ∀ u ≥ M, g x + u ^ (θ / 2) ≤ g (u * x) := by
    intro u huM
    have hu_pos : 0 < u := hM_pos.trans_le huM
    have hu1 : 1 ≤ u := hM_gt1.le.trans huM
    have huxT : T ≤ u * x := hxT.trans (le_mul_of_one_le_left hx_pos.le hu1)
    have h_ratio := hpot (u * x) huxT x hxT
    have h_div : x / (u * x) = u⁻¹ := by field_simp [hx_pos.ne', hu_pos.ne']
    rw [h_div, max_rpow_eq_of_le_one (inv_pos.mpr hu_pos) (inv_le_one_of_one_le₀ hu1) hθ2,
      Real.rpow_neg (inv_nonneg.mpr hu_pos.le), ← Real.inv_rpow (inv_nonneg.mpr hu_pos.le),
      inv_inv, Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le,
      mul_assoc, ← Real.rpow_add hu_pos] at h_ratio
    have h_neg_half : -θ + θ / 2 = -(θ / 2) := by ring
    rw [h_neg_half, Real.rpow_neg hu_pos.le] at h_ratio
    have h_gux_pos : 0 < g (u * x) := hpos_T (u * x) huxT
    have h_mul1 := (div_le_iff₀ h_gux_pos).mp h_ratio
    have h_mul2 := mul_le_mul_of_nonneg_right h_mul1 (Real.rpow_nonneg hu_pos.le (θ / 2))
    have h_cancel : A * (u ^ (θ / 2))⁻¹ * g (u * x) * u ^ (θ / 2) = A * g (u * x) := by
      field_simp [(Real.rpow_pos_of_pos hu_pos (θ / 2)).ne']
    rw [h_cancel] at h_mul2
    have h_pot_g : (A⁻¹ * g x) * u ^ (θ / 2) ≤ g (u * x) := by
      rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hA]
      linarith
    have hc_ge2 : 2 ≤ A⁻¹ * g x := by
      rw [inv_mul_eq_div, le_div_iff₀ hA]; linarith
    have hu_rpow : M ^ (θ / 2) ≤ u ^ (θ / 2) :=
      Real.rpow_le_rpow hM_pos.le huM hθ2.le
    have h_split : (A⁻¹ * g x) * u ^ (θ / 2) =
        (A⁻¹ * g x - 1) * u ^ (θ / 2) + u ^ (θ / 2) := by ring
    have h_step1 : (A⁻¹ * g x - 1) * M ^ (θ / 2) ≤ (A⁻¹ * g x - 1) * u ^ (θ / 2) :=
      mul_le_mul_of_nonneg_left hu_rpow (by linarith)
    have h_step2 : ((A⁻¹ * g x) / 2) * M ^ (θ / 2) ≤ (A⁻¹ * g x - 1) * M ^ (θ / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hM_pos.le (θ / 2))
    have h_step3 : g x ≤ ((A⁻¹ * g x) / 2) * M ^ (θ / 2) := by
      have h_id : ((A⁻¹ * g x) / 2) * M ^ (θ / 2) =
          (1 / 2) * (A⁻¹ * M ^ (θ / 2)) * g x := by ring
      rw [h_id]
      nlinarith
    linarith
  have h_comp_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-g (u * x))) (Ioi 1) volume := by
    have h_eq : Ioi x = (fun u ↦ x * u) '' Ioi 1 := by
      ext y
      simp only [mem_Ioi, mem_image]
      exact ⟨fun hy ↦ ⟨y / x, (one_lt_div hx_pos).mpr hy, mul_div_cancel₀ y hx_pos.ne'⟩,
        fun ⟨u, hu, huy⟩ ↦ huy ▸ (lt_mul_iff_one_lt_right hx_pos).mpr hu⟩
    rw [h_eq] at hint
    have h_right := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi (fun _ _ ↦ (hasDerivAt_id _).const_mul x |>.hasDerivWithinAt)
      (mul_right_injective₀ hx_pos.ne').injOn (g := fun y ↦ Real.exp (-g y))).mp hint
    have h_scaled : IntegrableOn (fun u : ℝ ↦ x * Real.exp (-g (u * x))) (Ioi 1) volume := by
      refine h_right.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      simp only [id_eq, mul_one, abs_of_pos hx_pos, smul_eq_mul, mul_comm x u]
    refine IntegrableOn.congr_fun (h_scaled.const_mul x⁻¹) (fun u _ ↦ ?_) measurableSet_Ioi
    rw [inv_mul_cancel_left₀ hx_pos.ne']
  have h_ioc_le : ∫ u in Ioc 1 M, Real.exp (-g (u * x)) ≤
      (M - 1) * Real.exp (-(1 - η / 2) * g x) := by
    have h_pt : ∀ u ∈ Ioc 1 M, Real.exp (-g (u * x)) ≤ Real.exp (-(1 - η / 2) * g x) := by
      intro u hu
      have hu_mem : u ∈ Icc (1 : ℝ) M := ⟨hu.1.le, hu.2⟩
      have hdist : |g (u * x) / g x - u ^ θ| < η / 2 := by
        simpa [Real.dist_eq, abs_sub_comm] using h_unif u hu_mem
      have hu_rpow : 1 ≤ u ^ θ := Real.one_le_rpow hu_mem.1 hθ.le
      have h_low : (1 - η / 2) * g x ≤ g (u * x) := by
        have h1 : 1 - η / 2 ≤ g (u * x) / g x := by linarith [(abs_lt.mp hdist).1]
        exact (le_div_iff₀ hgx).mp h1
      exact Real.exp_le_exp.mpr (by linarith)
    calc ∫ u in Ioc 1 M, Real.exp (-g (u * x))
        ≤ ∫ _ in Ioc 1 M, Real.exp (-(1 - η / 2) * g x) :=
          setIntegral_mono_on (h_comp_int.mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (by simp)) measurableSet_Ioc h_pt
      _ = (M - 1) * Real.exp (-(1 - η / 2) * g x) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  have h_ioi_le : ∫ u in Ioi M, Real.exp (-g (u * x)) ≤ C₀ * Real.exp (-g x) := by
    have h_pt : ∀ u ∈ Ioi M, Real.exp (-g (u * x)) ≤
        Real.exp (-g x) * Real.exp (-(u ^ (θ / 2))) := by
      intro u hu
      calc Real.exp (-g (u * x)) ≤ Real.exp (-(g x + u ^ (θ / 2))) :=
            Real.exp_le_exp.mpr (neg_le_neg (h_pot_lower u hu.le))
        _ = Real.exp (-g x) * Real.exp (-(u ^ (θ / 2))) := by
            rw [neg_add, Real.exp_add]
    calc ∫ u in Ioi M, Real.exp (-g (u * x))
        ≤ ∫ u in Ioi M, Real.exp (-g x) * Real.exp (-(u ^ (θ / 2))) :=
          setIntegral_mono_on (h_comp_int.mono_set (Ioi_subset_Ioi hM_gt1.le))
            (hC₀_int.const_mul _) measurableSet_Ioi h_pt
      _ = C₀ * Real.exp (-g x) := by
          rw [integral_const_mul, mul_comm]
  have h_union : ∫ u in Ioi 1, Real.exp (-g (u * x)) =
      (∫ u in Ioc 1 M, Real.exp (-g (u * x))) + (∫ u in Ioi M, Real.exp (-g (u * x))) := by
    rw [← Ioc_union_Ioi_eq_Ioi hM_gt1.le]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (h_comp_int.mono_set Ioc_subset_Ioi_self)
      (h_comp_int.mono_set (Ioi_subset_Ioi hM_gt1.le))
  have h_exp_mono : Real.exp (-g x) ≤ Real.exp (-(1 - η / 2) * g x) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h_change : ∫ y in Ioi x, Real.exp (-g y) = x * ∫ u in Ioi 1, Real.exp (-g (u * x)) := by
    have hc := integral_comp_mul_right_Ioi (fun y ↦ Real.exp (-g y)) 1 hx_pos
    rw [one_mul, smul_eq_mul] at hc
    rw [hc, ← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
  calc ∫ y in Ioi x, Real.exp (-g y)
      = x * ∫ u in Ioi 1, Real.exp (-g (u * x)) := h_change
    _ ≤ x * (K * Real.exp (-(1 - η / 2) * g x)) := by
        refine mul_le_mul_of_nonneg_left ?_ hx_pos.le
        rw [h_union]
        calc (∫ u in Ioc 1 M, Real.exp (-g (u * x))) + (∫ u in Ioi M, Real.exp (-g (u * x)))
            ≤ (M - 1) * Real.exp (-(1 - η / 2) * g x) + C₀ * Real.exp (-g x) :=
              add_le_add h_ioc_le h_ioi_le
          _ ≤ (M - 1) * Real.exp (-(1 - η / 2) * g x) +
              C₀ * Real.exp (-(1 - η / 2) * g x) :=
              add_le_add_right (mul_le_mul_of_nonneg_left h_exp_mono hC₀_nonneg) _
          _ = K * Real.exp (-(1 - η / 2) * g x) := by dsimp only [K]; ring
    _ = (x * K) * Real.exp (-(1 - η / 2) * g x) := by ring
    _ ≤ Real.exp ((η / 2) * g x) * Real.exp (-(1 - η / 2) * g x) :=
        mul_le_mul_of_nonneg_right h_pref (Real.exp_nonneg _)
    _ = Real.exp (-(1 - η) * g x) := by rw [← Real.exp_add]; congr 1; ring

/-- **Bingham–Goldie–Teugels Theorem 4.12.10**: for a Borel measurable regularly varying function
$g$ of strictly positive index $\theta > 0$,
$$
  -\log \int_{x}^{\infty} \mathrm{e}^{-g(y)}\,\mathrm{d}y \sim g(x)
  \qquad \text{as } x \to +\infty.
$$ -/
theorem IsRegularlyVarying.isEquivalent_neg_log_integral_exp_neg {g : ℝ → ℝ} {θ : ℝ}
    (hg : IsRegularlyVarying g θ) (hmeas : Measurable g) (hθ : 0 < θ) :
    IsEquivalent atTop (fun x ↦ -Real.log (∫ y in Ioi x, Real.exp (-g y))) g := by
  rw [isEquivalent_iff_tendsto_one hg.eventually_ne_zero, Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη_lt : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (hg.eventually_pos.and <|
      (eventually_integral_exp_neg_ge hg hmeas hθ hη_pos).and
      (eventually_integral_exp_neg_le hg hmeas hθ hη_pos))
  refine ⟨X, fun x hx ↦ ?_⟩
  obtain ⟨hgx, h_low, h_up⟩ := hX x hx
  have h_int_pos : 0 < ∫ y in Ioi x, Real.exp (-g y) :=
    (Real.exp_pos _).trans_le h_low
  have h_log_low : -(1 + η) * g x ≤ Real.log (∫ y in Ioi x, Real.exp (-g y)) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h_low
  have h_log_up : Real.log (∫ y in Ioi x, Real.exp (-g y)) ≤ -(1 - η) * g x := by
    simpa only [Real.log_exp] using Real.log_le_log h_int_pos h_up
  have h_div_low : 1 - η ≤ (-Real.log (∫ y in Ioi x, Real.exp (-g y))) / g x :=
    (le_div_iff₀ hgx).mpr (by linarith)
  have h_div_up : (-Real.log (∫ y in Ioi x, Real.exp (-g y))) / g x ≤ 1 + η :=
    (div_le_iff₀ hgx).mpr (by linarith)
  dsimp only [Pi.div_apply]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Non-Vacuity Witness and Boundary Sharpness at Index Zero -/

/-- Non-vacuity witness for Bingham–Goldie–Teugels Theorem 4.12.10: $g(x) = x$ is measurable,
regularly varying of index $1$, and satisfies
$-\log \int_x^\infty \mathrm{e}^{-y}\,\mathrm{d}y \sim x$ as $x \to +\infty$. -/
theorem exists_isRegularlyVarying_isEquivalent_neg_log_integral_exp_neg :
    ∃ g : ℝ → ℝ, Measurable g ∧ IsRegularlyVarying g 1 ∧
      IsEquivalent atTop (fun x ↦ -Real.log (∫ y in Ioi x, Real.exp (-g y))) g := by
  have hid : IsRegularlyVarying (fun x : ℝ ↦ x) 1 := by
    simpa only [Real.rpow_one] using isRegularlyVarying_rpow 1
  exact ⟨fun x ↦ x, measurable_id, hid,
    hid.isEquivalent_neg_log_integral_exp_neg measurable_id zero_lt_one⟩

/-- Sharpness at index $\theta = 0$: for the slowly varying function $g(x) = \log x$, the
integrand $\mathrm{e}^{-\log y} = y^{-1}$ fails to be Lebesgue integrable on $(x, \infty)$ for
every $x > 0$. -/
theorem not_integrableOn_exp_neg_log_Ioi (x : ℝ) (hx : 0 < x) :
    ¬ IntegrableOn (fun y ↦ Real.exp (-Real.log y)) (Ioi x) volume := by
  have h_eq : EqOn (fun y : ℝ ↦ Real.exp (-Real.log y)) (fun y : ℝ ↦ y ^ (-1 : ℝ)) (Ioi x) := by
    intro y hy
    have hy_pos : 0 < y := hx.trans hy
    dsimp only
    rw [Real.exp_neg, Real.exp_log hy_pos, Real.rpow_neg_one]
  rw [integrableOn_congr_fun h_eq measurableSet_Ioi]
  exact not_integrableOn_Ioi_rpow_of_neg_one_le le_rfl

end Asymptotics
