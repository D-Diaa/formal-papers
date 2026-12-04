/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Divergence.TsallisDivergence.RelativeEntropy
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Tsallis Pinsker Inequality and $L^1$ Lower Semicontinuity of Tsallis Relative Entropy

Generalized Pinsker total-variation lower bounds and $L^1(\mu)$ lower semicontinuity for Tsallis
relative entropy $D_r(p \Vert q)$ on general measure spaces.

## Main declarations

- `InformationTheory.tsallisGen_ge_pinskerRatio`,
  `InformationTheory.tsallisGen_one_ge_pinskerRatio`: rational quadratic lower bounds for the
  scalar Tsallis Bregman divergence $g_r(t) - (t - 1)$ on $[0, \infty)$ for $0 < r < 2$.
- `InformationTheory.tsallisLog_ge_log_of_one_le`,
  `InformationTheory.densityRelEntropy_le_densityTsallisDiv_of_one_le`: monotonicity comparison
  between Kullback–Leibler relative entropy and Tsallis relative entropy for $r \ge 1$.
- `InformationTheory.tsallisDiv_pinsker_of_le_two`, `InformationTheory.tsallisDiv_pinsker`,
  `InformationTheory.tsallisDiv_pinsker_bool_sharpness`: generalized Pinsker inequalities for
  $0 < r \le 2$ and all $r > 0$, together with an exact sharpness witness on `Bool` at $r = 2$.
- `InformationTheory.tsallisBregmanIntegrand`, `InformationTheory.tsallisBregmanIntegrand_def`,
  `InformationTheory.ennDensityTsallisDiv`, `InformationTheory.ennDensityTsallisDiv_def`,
  `InformationTheory.ennDensityTsallisDiv_eq_ofReal_densityTsallisDiv`: extended nonnegative
  Tsallis Bregman integrand and `ℝ≥0∞`-valued Tsallis relative entropy.
- `InformationTheory.ennDensityTsallisDiv_le_liminf_of_tendsto_L1`,
  `InformationTheory.lowerSemicontinuousOn_ennDensityTsallisDiv`,
  `InformationTheory.isDensityAC_and_densityTsallisDiv_le_liminf_of_tendsto_L1`: $L^1(\mu)$ lower
  semicontinuity of the extended Tsallis divergence on the probability-density simplex and
  closedness of divergence sublevel sets with preservation of absolute continuity and
  integrability.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory Set PaperLib.InformationTheory

namespace InformationTheory

/-! ### 1. Scalar Pinsker rational lower bound and KL comparison -/

section ScalarPinsker

private lemma pinskerRatio_le_of_hasDerivAt {r t : ℝ} (hr₀ : 0 < r) (hr₂ : r < 2) (ht : 0 ≤ t)
    {G dG : ℝ → ℝ} (hG0 : G 0 = 1) (hG1 : G 1 = 0) (hdG1 : dG 1 = 0)
    (hG : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt G (dG u) u)
    (hdG : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt dG (r * u ^ (r - 2)) u) :
    (r / 2) * (t - 1) ^ 2 / (((2 - r) / 3) * t + (1 + r) / 3) ≤ G t := by
  set a : ℝ := (2 - r) / 3
  set b : ℝ := (1 + r) / 3
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hab : a + b = 1 := by dsimp [a, b]; ring
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [hG0]
    simp only [zero_sub, neg_sq, one_pow, mul_one, mul_zero, zero_add]
    rw [div_le_one hb]
    dsimp [b]; linarith
  let f : ℝ → ℝ := fun u ↦ G u - (r / 2) * (u - 1) ^ 2 / (a * u + b)
  let df : ℝ → ℝ := fun u ↦ dG u - (r / (2 * a)) * (1 - ((a * u + b) ^ 2)⁻¹)
  have hw_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < a * u + b := fun u (hu : 0 < u) ↦ by positivity
  have hrew : ∀ u ∈ Ioi (0 : ℝ),
      (u - 1) ^ 2 / (a * u + b) = ((a * u + b) - 2 + (a * u + b)⁻¹) / a ^ 2 := by
    intro u hu
    have hw : a * u + b ≠ 0 := (hw_pos u hu).ne'
    have hwa : a * u + b - 1 = a * (u - 1) := by linarith
    have hnum : (u - 1) ^ 2 * a ^ 2 = (a * u + b) ^ 2 - 2 * (a * u + b) + 1 := by
      calc (u - 1) ^ 2 * a ^ 2 = (a * (u - 1)) ^ 2 := by ring
        _ = (a * u + b - 1) ^ 2 := by rw [hwa]
        _ = (a * u + b) ^ 2 - 2 * (a * u + b) + 1 := by ring
    calc (u - 1) ^ 2 / (a * u + b)
        = ((u - 1) ^ 2 * a ^ 2) / (a * u + b) / a ^ 2 := by field_simp [ha.ne']
      _ = ((a * u + b) ^ 2 - 2 * (a * u + b) + 1) / (a * u + b) / a ^ 2 := by rw [hnum]
      _ = ((a * u + b) - 2 + (a * u + b)⁻¹) / a ^ 2 := by field_simp [hw]
  have hdf : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt f (df u) u := by
    intro u hu
    have hw : a * u + b ≠ 0 := (hw_pos u hu).ne'
    have hlin : HasDerivAt (fun x ↦ a * x + b) a u := by
      simpa using ((hasDerivAt_id' u).const_mul a).add_const b
    have hinv : HasDerivAt (fun x ↦ (a * x + b)⁻¹) (-a / (a * u + b) ^ 2) u := by
      simpa [neg_div] using hlin.fun_inv hw
    have hq0 : HasDerivAt (fun x ↦ ((a * x + b) - 2 + (a * x + b)⁻¹) / a ^ 2)
        ((a + (-a / (a * u + b) ^ 2)) / a ^ 2) u :=
      ((hlin.sub_const 2).fun_add hinv).div_const (a ^ 2)
    have hq : HasDerivAt (fun x ↦ (r / 2) * ((x - 1) ^ 2 / (a * x + b)))
        ((r / (2 * a)) * (1 - ((a * u + b) ^ 2)⁻¹)) u := by
      have hq' := hq0.const_mul (r / 2)
      have hval : (r / 2) * ((a + (-a / (a * u + b) ^ 2)) / a ^ 2) =
          (r / (2 * a)) * (1 - ((a * u + b) ^ 2)⁻¹) := by
        field_simp [ha.ne', hw]
        ring
      rw [hval] at hq'
      refine hq'.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hu] with x hx
      rw [hrew x hx]
    have hf_eq : f = fun x ↦ G x - (r / 2) * ((x - 1) ^ 2 / (a * x + b)) := by
      ext x; dsimp [f]; ring
    rw [hf_eq]
    exact (hG u hu).fun_sub hq
  have hddf : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt df (r * (u ^ (r - 2) - ((a * u + b) ^ 3)⁻¹)) u := by
    intro u hu
    have hw : a * u + b ≠ 0 := (hw_pos u hu).ne'
    have hlin : HasDerivAt (fun x ↦ a * x + b) a u := by
      simpa using ((hasDerivAt_id' u).const_mul a).add_const b
    have hsq : HasDerivAt (fun x ↦ (a * x + b) ^ 2) (2 * (a * u + b) * a) u := by
      simpa [pow_one] using hlin.fun_pow 2
    have hinv2 : HasDerivAt (fun x ↦ ((a * x + b) ^ 2)⁻¹)
        (-(2 * (a * u + b) * a) / ((a * u + b) ^ 2) ^ 2) u := by
      simpa [neg_div] using hsq.fun_inv (pow_ne_zero 2 hw)
    have h2 : HasDerivAt (fun x ↦ (r / (2 * a)) * (1 - ((a * x + b) ^ 2)⁻¹))
        (r * ((a * u + b) ^ 3)⁻¹) u := by
      have h2' := (hinv2.const_sub 1).const_mul (r / (2 * a))
      have hval : (r / (2 * a)) * -(-(2 * (a * u + b) * a) / ((a * u + b) ^ 2) ^ 2) =
          r * ((a * u + b) ^ 3)⁻¹ := by
        field_simp [ha.ne', hw]
      rw [hval] at h2'
      exact h2'
    simpa [df, mul_sub] using (hdG u hu).fun_sub h2
  have hddf_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ r * (u ^ (r - 2) - ((a * u + b) ^ 3)⁻¹) := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hyoung : u ^ a ≤ a * u + b := by
      simpa using Real.geom_mean_le_arith_mean2_weighted ha.le hb.le hu_pos.le zero_le_one hab
    have hcube : u ^ (2 - r) ≤ (a * u + b) ^ 3 := by
      have h1 : (u ^ a) ^ (3 : ℕ) ≤ (a * u + b) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Real.rpow_nonneg hu_pos.le a) hyoung 3
      have hpow : (u ^ a) ^ (3 : ℕ) = u ^ (2 - r) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
        congr 1; dsimp [a]; ring
      rwa [hpow] at h1
    have hinv_le : ((a * u + b) ^ 3)⁻¹ ≤ u ^ (r - 2) := by
      have hpos : 0 < u ^ (2 - r) := Real.rpow_pos_of_pos hu_pos _
      have h1 := inv_anti₀ hpos hcube
      rwa [← Real.rpow_neg hu_pos.le, neg_sub] at h1
    exact mul_nonneg hr₀.le (sub_nonneg.mpr hinv_le)
  have hdf_mono : MonotoneOn df (Ioi 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun u hu ↦ (hddf u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hddf u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu ↦ hddf_nn u (interior_subset hu))
  have hdf1 : df 1 = 0 := by
    dsimp [df]
    rw [hdG1, mul_one, hab, one_pow, inv_one, sub_self, mul_zero, sub_zero]
  have hf1 : f 1 = 0 := by
    dsimp [f]
    rw [hG1, sub_self, zero_pow two_ne_zero, mul_zero, zero_div, sub_zero]
  suffices hft : 0 ≤ f t by
    dsimp [f] at hft; linarith
  rcases le_total t 1 with ht1 | h1t
  · have hanti : AntitoneOn f (Ioc 0 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1)
        (fun u hu ↦ (hdf u hu.1).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hdf u (interior_subset hu).1).hasDerivWithinAt)
        (fun u hu ↦ by
          have hu' : u ∈ Ioc (0 : ℝ) 1 := interior_subset hu
          rw [← hdf1]; exact hdf_mono hu'.1 (by norm_num) hu'.2)
    rw [← hf1]
    exact hanti ⟨ht_pos, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1
  · have hmono : MonotoneOn f (Ici 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
        (fun u hu ↦ (hdf u (lt_of_lt_of_le zero_lt_one hu)).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hdf u (lt_of_lt_of_le zero_lt_one (interior_subset hu))).hasDerivWithinAt)
        (fun u hu ↦ by
          have hu' : 1 ≤ u := interior_subset hu
          rw [← hdf1]; exact hdf_mono zero_lt_one (lt_of_lt_of_le zero_lt_one hu') hu')
    rw [← hf1]
    exact hmono le_rfl h1t h1t

/-- **Scalar Tsallis Pinsker lower bound ($0 < r < 2$, $r \ne 1$)**:
$\frac{r}{2}\frac{(t - 1)^2}{\frac{2 - r}{3} t + \frac{1 + r}{3}} \le g_r(t) - (t - 1)$ for all
$t \ge 0$. -/
theorem tsallisGen_ge_pinskerRatio {r t : ℝ} (hr₀ : 0 < r) (hr₂ : r < 2) (hr₁ : r ≠ 1)
    (ht : 0 ≤ t) :
    (r / 2) * (t - 1) ^ 2 / (((2 - r) / 3) * t + (1 + r) / 3) ≤
      tsallisGen r t - (t - 1) := by
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr₁
  refine pinskerRatio_le_of_hasDerivAt hr₀ hr₂ ht
    (G := fun x ↦ tsallisGen r x - (x - 1))
    (dG := fun x ↦ r * ((x ^ (r - 1) - 1) / (r - 1)))
    (by simp) (by simp) (by simp) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · have hu_pos : 0 < u := hu
    have hd : HasDerivAt (fun x : ℝ ↦ (x ^ r - x) / (r - 1) - (x - 1))
        ((r * u ^ (r - 1) - 1) / (r - 1) - 1) u :=
      (((Real.hasDerivAt_rpow_const (p := r) (Or.inl hu_pos.ne')).fun_sub
        (hasDerivAt_id' u)).div_const (r - 1)).fun_sub ((hasDerivAt_id' u).sub_const 1)
    have heq : (r * u ^ (r - 1) - 1) / (r - 1) - 1 = r * ((u ^ (r - 1) - 1) / (r - 1)) := by
      field_simp [hne]; ring
    rw [heq] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hu_pos] with x hx
    rw [tsallisGen_of_ne_one hr₀ hr₁ hx.le]
  · have hu_pos : 0 < u := hu
    have hd : HasDerivAt (fun x : ℝ ↦ r * ((x ^ (r - 1) - 1) / (r - 1)))
        (r * (((r - 1) * u ^ ((r - 1) - 1)) / (r - 1))) u :=
      (((Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl hu_pos.ne')).sub_const 1).div_const
        (r - 1)).const_mul r
    have heq : r * (((r - 1) * u ^ ((r - 1) - 1)) / (r - 1)) = r * u ^ (r - 2) := by
      rw [mul_div_cancel_left₀ _ hne, show (r - 1) - 1 = r - 2 by ring]
    rwa [heq] at hd

/-- **Scalar Shannon Pinsker lower bound ($r = 1$)**:
$\frac{1}{2}\frac{(t - 1)^2}{\frac{1}{3} t + \frac{2}{3}} \le t \log t - (t - 1)$ for all
$t \ge 0$. -/
theorem tsallisGen_one_ge_pinskerRatio {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2) * (t - 1) ^ 2 / ((1 / 3) * t + 2 / 3) ≤ tsallisGen 1 t - (t - 1) := by
  have h := pinskerRatio_le_of_hasDerivAt (r := 1) zero_lt_one (by norm_num) ht
    (G := fun x ↦ tsallisGen 1 x - (x - 1)) (dG := Real.log)
    (by simp) (by simp) (by simp)
    (fun u hu ↦ by
      have hu_pos : 0 < u := hu
      have hd : HasDerivAt (fun x : ℝ ↦ x * Real.log x - (x - 1))
          ((1 * Real.log u + u * u⁻¹) - 1) u :=
        ((hasDerivAt_id' u).fun_mul (Real.hasDerivAt_log hu_pos.ne')).fun_sub
          ((hasDerivAt_id' u).sub_const 1)
      have heq : (1 * Real.log u + u * u⁻¹) - 1 = Real.log u := by
        rw [mul_inv_cancel₀ hu_pos.ne']; ring
      rw [heq] at hd
      simpa only [tsallisGen_one] using hd)
    (fun u hu ↦ by
      have hu_pos : 0 < u := hu
      have hd : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu_pos.ne'
      have hpow : (1 : ℝ) * u ^ ((1 : ℝ) - 2) = u⁻¹ := by
        rw [one_mul, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
      rwa [← hpow] at hd)
  convert h using 2; ring

private lemma tsallisGen_ge_pinskerRatio_aux {r t : ℝ} (hr₀ : 0 < r) (hr₂ : r ≤ 2)
    (ht : 0 ≤ t) :
    (r / 2) * (t - 1) ^ 2 / (((2 - r) / 3) * t + (1 + r) / 3) ≤
      tsallisGen r t - (t - 1) := by
  rcases eq_or_lt_of_le hr₂ with rfl | hr₂_lt
  · rw [tsallisGen_def, tsallisLog_two]
    have hlin : (2 - (2 : ℝ)) / 3 * t + (1 + 2) / 3 = 1 := by ring
    rw [hlin]; nlinarith
  · rcases eq_or_ne r 1 with rfl | hr₁
    · convert tsallisGen_one_ge_pinskerRatio ht using 2; ring
    · exact tsallisGen_ge_pinskerRatio hr₀ hr₂_lt hr₁ ht

/-- For $r \ge 1$ and $v > 0$, the Tsallis deformed logarithm dominates the natural logarithm:
$\log v \le \ln_r(v)$. -/
theorem tsallisLog_ge_log_of_one_le {r v : ℝ} (hr : 1 ≤ r) (hv : 0 < v) :
    Real.log v ≤ tsallisLog r v := by
  rcases eq_or_lt_of_le hr with rfl | hr_gt
  · simp
  · have hpos : 0 < r - 1 := sub_pos.mpr hr_gt
    rw [tsallisLog_of_ne_one hr_gt.ne', le_div_iff₀ hpos]
    have hexp := Real.add_one_le_exp ((r - 1) * Real.log v)
    rw [mul_comm (r - 1) (Real.log v), ← Real.rpow_def_of_pos hv] at hexp
    linarith

private lemma tsallisGen_sub_mul_ae_eq_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℝ} {p q : Ω → ℝ} (hac : IsDensityAC μ p q) :
    (fun x ↦ (tsallisGen r (p x / q x) - (p x / q x - 1)) * q x) =ᵐ[μ]
      fun x ↦ p x * tsallisLog r (p x / q x) - p x + q x := by
  filter_upwards [hac] with x hacx
  by_cases hq0 : q x = 0
  · simp [hq0, hacx hq0]
  · rw [tsallisGen_def, sub_mul, sub_mul, one_mul, mul_right_comm (p x / q x),
      div_mul_cancel₀ (p x) hq0]
    ring

private lemma measurable_tsallisGen (r : ℝ) : Measurable (tsallisGen r) := by
  rw [show tsallisGen r = fun t ↦ t * tsallisLog r t from funext (tsallisGen_def r)]
  exact measurable_id.mul (measurable_tsallisLog r)

/-- **KL–Tsallis monotonicity for $r \ge 1$**: whenever $r \ge 1$, $p, q \in \mathcal{D}(\mu)$,
$p \ll_\mu q$, and $p \ln_r(p / q) \in L^1(\mu)$, the KL integrand $p \log(p / q)$ is
$\mu$-integrable and $D_{\mathrm{KL}}(p \Vert q) \le D_r(p \Vert q)$. -/
theorem densityRelEntropy_le_densityTsallisDiv_of_one_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r : ℝ} (hr : 1 ≤ r) {p q : Ω → ℝ} (hp : IsProbDensity μ p)
    (hq : IsProbDensity μ q) (hac : IsDensityAC μ p q)
    (hint : Integrable (fun x ↦ p x * tsallisLog r (p x / q x)) μ) :
    Integrable (fun x ↦ p x * Real.log (p x / q x)) μ ∧
      densityRelEntropy μ p q ≤ densityTsallisDiv μ r p q := by
  let g₁ : Ω → ℝ := fun x ↦ (tsallisGen 1 (p x / q x) - (p x / q x - 1)) * q x
  let gᵣ : Ω → ℝ := fun x ↦ (tsallisGen r (p x / q x) - (p x / q x - 1)) * q x
  have hgᵣ_int : Integrable gᵣ μ :=
    ((hint.sub hp.integrable).add hq.integrable).congr
      (tsallisGen_sub_mul_ae_eq_local hac).symm
  have hg₁_meas : AEStronglyMeasurable g₁ μ := by
    have hdiv : AEMeasurable (fun x ↦ p x / q x) μ :=
      hp.aemeasurable.div hq.aemeasurable
    have hgen : AEMeasurable (fun x ↦ tsallisGen 1 (p x / q x)) μ :=
      (measurable_tsallisGen 1).comp_aemeasurable hdiv
    exact ((hgen.sub (hdiv.sub aemeasurable_const)).mul hq.aemeasurable).aestronglyMeasurable
  have hg₁_nn : ∀ᵐ x ∂μ, 0 ≤ g₁ x := by
    filter_upwards [hp.ae_nonneg, hq.ae_nonneg] with x hpx hqx
    exact mul_nonneg (tsallisGen_sub_sub_one_nonneg zero_lt_one (div_nonneg hpx hqx)) hqx
  have hg₁_le : ∀ᵐ x ∂μ, g₁ x ≤ gᵣ x := by
    filter_upwards [hp.ae_nonneg, hq.ae_nonneg] with x hpx hqx
    dsimp only [g₁, gᵣ]
    refine mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ _) hqx
    rcases eq_or_lt_of_le (div_nonneg hpx hqx) with ht0 | ht_pos
    · rw [← ht0, tsallisGen_zero, tsallisGen_zero]
    · rw [tsallisGen_one, tsallisGen_def]
      exact mul_le_mul_of_nonneg_left (tsallisLog_ge_log_of_one_le hr ht_pos) ht_pos.le
  have hg₁_int : Integrable g₁ μ := by
    refine hgᵣ_int.mono' hg₁_meas ?_
    filter_upwards [hg₁_nn, hg₁_le] with x hnn hle
    rwa [Real.norm_of_nonneg hnn]
  have hint₁ : Integrable (fun x ↦ p x * Real.log (p x / q x)) μ := by
    have hae : (fun x ↦ p x * Real.log (p x / q x)) =ᵐ[μ] fun x ↦ g₁ x + p x - q x := by
      filter_upwards [tsallisGen_sub_mul_ae_eq_local (r := 1) hac] with x hx
      rw [tsallisLog_one] at hx
      dsimp only [g₁]
      linarith
    exact ((hg₁_int.add hp.integrable).sub hq.integrable).congr hae.symm
  refine ⟨hint₁, ?_⟩
  rw [← densityTsallisDiv_one_eq_densityRelEntropy,
    densityTsallisDiv_eq_integral_tsallisGen_sub hp hq hac (by simpa using hint₁),
    densityTsallisDiv_eq_integral_tsallisGen_sub hp hq hac hint]
  exact integral_mono_ae hg₁_int hgᵣ_int hg₁_le

end ScalarPinsker

/-! ### 2. Generalized Tsallis Pinsker inequalities and sharpness witness -/

section PinskerInequality

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Generalized Tsallis Pinsker inequality ($0 < r \le 2$)**:
$(\int |p - q|\,\mathrm{d}\mu)^2 \le \frac{2}{r} D_r(p \Vert q)$ for all `μ`-probability densities
$p, q$ with $p \ll_\mu q$ and $p \ln_r(p / q) \in L^1(\mu)$. -/
theorem tsallisDiv_pinsker_of_le_two {r : ℝ} (hr₀ : 0 < r) (hr₂ : r ≤ 2)
    {p q : Ω → ℝ} (hp : IsProbDensity μ p) (hq : IsProbDensity μ q) (hac : IsDensityAC μ p q)
    (hint : Integrable (fun x ↦ p x * tsallisLog r (p x / q x)) μ) :
    (∫ x, |p x - q x| ∂μ) ^ 2 ≤ (2 / r) * densityTsallisDiv μ r p q := by
  set a : ℝ := (2 - r) / 3
  set b : ℝ := (1 + r) / 3
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hab : a + b = 1 := by dsimp [a, b]; ring
  let g : Ω → ℝ := fun x ↦ (tsallisGen r (p x / q x) - (p x / q x - 1)) * q x
  let m : Ω → ℝ := fun x ↦ a * p x + b * q x
  have hg_int : Integrable g μ :=
    ((hint.sub hp.integrable).add hq.integrable).congr
      (tsallisGen_sub_mul_ae_eq_local hac).symm
  have hm_int : Integrable m μ := (hp.integrable.const_mul a).add (hq.integrable.const_mul b)
  have hm_one : ∫ x, m x ∂μ = 1 := by
    dsimp [m]
    rw [integral_add (hp.integrable.const_mul a) (hq.integrable.const_mul b),
      integral_const_mul, integral_const_mul, hp.integral_eq_one, hq.integral_eq_one]
    linarith
  have hg_eq : ∫ x, g x ∂μ = densityTsallisDiv μ r p q :=
    (densityTsallisDiv_eq_integral_tsallisGen_sub hp hq hac hint).symm
  have hsq : ∀ᵐ x ∂μ, |p x - q x| ^ 2 ≤ ((2 / r) * g x) * m x := by
    filter_upwards [hp.ae_nonneg, hq.ae_nonneg, hac] with x hpx hqx hacx
    dsimp only [g, m]
    rcases eq_or_lt_of_le hqx with hq0 | hq_pos
    · rw [← hq0, hacx hq0.symm, sub_self, abs_zero, zero_pow two_ne_zero, mul_zero, mul_zero,
        zero_mul]
    · have ht_nn : 0 ≤ p x / q x := div_nonneg hpx hq_pos.le
      have hpin := tsallisGen_ge_pinskerRatio_aux hr₀ hr₂ ht_nn
      have hden_pos : 0 < a * (p x / q x) + b := by positivity
      have hden_eq : (a * (p x / q x) + b) * q x = a * p x + b * q x := by
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ hq_pos.ne']
      have hnum_eq : (p x / q x - 1) ^ 2 * q x ^ 2 = (p x - q x) ^ 2 := by
        have h1 : (p x / q x - 1) * q x = p x - q x := by
          rw [sub_mul, div_mul_cancel₀ _ hq_pos.ne', one_mul]
        rw [← mul_pow, h1]
      have hstep : (p x / q x - 1) ^ 2 ≤
          (2 / r) * (tsallisGen r (p x / q x) - (p x / q x - 1)) * (a * (p x / q x) + b) := by
        rw [div_le_iff₀ hden_pos] at hpin
        have h2r : 0 < 2 / r := div_pos zero_lt_two hr₀
        have hmul := mul_le_mul_of_nonneg_left hpin h2r.le
        have hcancel : (2 / r) * ((r / 2) * (p x / q x - 1) ^ 2) = (p x / q x - 1) ^ 2 := by
          field_simp [hr₀.ne']
        rw [hcancel] at hmul
        linarith
      calc |p x - q x| ^ 2
          = (p x - q x) ^ 2 := sq_abs _
        _ = (p x / q x - 1) ^ 2 * q x ^ 2 := hnum_eq.symm
        _ ≤ ((2 / r) * (tsallisGen r (p x / q x) - (p x / q x - 1)) *
              (a * (p x / q x) + b)) * q x ^ 2 :=
            mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
        _ = (2 / r) * ((tsallisGen r (p x / q x) - (p x / q x - 1)) * q x) *
              ((a * (p x / q x) + b) * q x) := by ring
        _ = (2 / r) * ((tsallisGen r (p x / q x) - (p x / q x - 1)) * q x) *
              (a * p x + b * q x) := by rw [hden_eq]
  have hamgm : ∀ c : ℝ, 0 < c →
      2 * (∫ x, |p x - q x| ∂μ) ≤ c * ((2 / r) * densityTsallisDiv μ r p q) + c⁻¹ := by
    intro c hc
    have hpt : ∀ᵐ x ∂μ, 2 * |p x - q x| ≤ c * ((2 / r) * g x) + c⁻¹ * m x := by
      filter_upwards [hsq, hp.ae_nonneg, hq.ae_nonneg] with x hsqx hpx hqx
      have hgx_nn : 0 ≤ (2 / r) * g x :=
        mul_nonneg (div_nonneg zero_le_two hr₀.le)
          (mul_nonneg (tsallisGen_sub_sub_one_nonneg hr₀ (div_nonneg hpx hqx)) hqx)
      have hmx_nn : 0 ≤ m x := add_nonneg (mul_nonneg ha hpx) (mul_nonneg hb.le hqx)
      have hrhs_nn : 0 ≤ c * ((2 / r) * g x) + c⁻¹ * m x :=
        add_nonneg (mul_nonneg hc.le hgx_nn) (mul_nonneg (inv_nonneg.mpr hc.le) hmx_nn)
      have hsq_le : (2 * |p x - q x|) ^ 2 ≤ (c * ((2 / r) * g x) + c⁻¹ * m x) ^ 2 := by
        have hdiff : (c * ((2 / r) * g x) + c⁻¹ * m x) ^ 2 - 4 * (((2 / r) * g x) * m x) =
            (c * ((2 / r) * g x) - c⁻¹ * m x) ^ 2 := by
          field_simp [hc.ne']
          ring
        nlinarith [sq_nonneg (c * ((2 / r) * g x) - c⁻¹ * m x), hdiff, hsqx]
      nlinarith [abs_nonneg (p x - q x), hrhs_nn, hsq_le]
    have hint_lhs : Integrable (fun x ↦ 2 * |p x - q x|) μ :=
      (hp.integrable.sub hq.integrable).abs.const_mul 2
    have hint_rhs : Integrable (fun x ↦ c * ((2 / r) * g x) + c⁻¹ * m x) μ :=
      ((hg_int.const_mul (2 / r)).const_mul c).add (hm_int.const_mul c⁻¹)
    have hint_le := integral_mono_ae hint_lhs hint_rhs hpt
    rw [integral_const_mul, integral_add ((hg_int.const_mul (2 / r)).const_mul c)
        (hm_int.const_mul c⁻¹),
      integral_const_mul, integral_const_mul, integral_const_mul, hg_eq, hm_one, mul_one]
      at hint_le
    exact hint_le
  set I : ℝ := ∫ x, |p x - q x| ∂μ
  set A : ℝ := (2 / r) * densityTsallisDiv μ r p q
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  have hA_nn : 0 ≤ A :=
    mul_nonneg (div_nonneg zero_le_two hr₀.le) (densityTsallisDiv_nonneg hr₀ hp hq hac hint)
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hI0 : I = 0 := by
      by_contra hne
      have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hne)
      have h := hamgm I⁻¹ (inv_pos.mpr hI_pos)
      rw [← hA0, mul_zero, zero_add, inv_inv] at h
      linarith
    rw [hI0, ← hA0, zero_pow two_ne_zero]
  · have hsqrt_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
    have h := hamgm (Real.sqrt A)⁻¹ (inv_pos.mpr hsqrt_pos)
    have hsimp : (Real.sqrt A)⁻¹ * A + ((Real.sqrt A)⁻¹)⁻¹ = 2 * Real.sqrt A := by
      rw [inv_inv]
      have hmul : (Real.sqrt A)⁻¹ * A = Real.sqrt A := by
        calc (Real.sqrt A)⁻¹ * A
            = (Real.sqrt A)⁻¹ * (Real.sqrt A * Real.sqrt A) := by
              rw [Real.mul_self_sqrt hA_pos.le]
          _ = ((Real.sqrt A)⁻¹ * Real.sqrt A) * Real.sqrt A := by ring
          _ = Real.sqrt A := by rw [inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
      linarith
    rw [hsimp] at h
    have hIle : I ≤ Real.sqrt A := by linarith
    calc I ^ 2 ≤ (Real.sqrt A) ^ 2 := pow_le_pow_left₀ hI_nn hIle 2
      _ = A := Real.sq_sqrt hA_pos.le

/-- **Unified Tsallis Pinsker inequality (all $r > 0$)**:
$(\int |p - q|\,\mathrm{d}\mu)^2 \le \frac{2}{\min(r, 1)} D_r(p \Vert q)$ for all `μ`-probability
densities $p, q$ with $p \ll_\mu q$ and $p \ln_r(p / q) \in L^1(\mu)$. -/
theorem tsallisDiv_pinsker {r : ℝ} (hr : 0 < r)
    {p q : Ω → ℝ} (hp : IsProbDensity μ p) (hq : IsProbDensity μ q) (hac : IsDensityAC μ p q)
    (hint : Integrable (fun x ↦ p x * tsallisLog r (p x / q x)) μ) :
    (∫ x, |p x - q x| ∂μ) ^ 2 ≤ (2 / min r 1) * densityTsallisDiv μ r p q := by
  rcases le_total r 1 with hr1 | h1r
  · rw [min_eq_left hr1]
    exact tsallisDiv_pinsker_of_le_two hr (by linarith) hp hq hac hint
  · rw [min_eq_right h1r]
    obtain ⟨hint₁, hle⟩ := densityRelEntropy_le_densityTsallisDiv_of_one_le h1r hp hq hac hint
    have hpin₁ := tsallisDiv_pinsker_of_le_two (r := 1) zero_lt_one (by norm_num) hp hq hac
      (by simpa [tsallisLog_one] using hint₁)
    rw [densityTsallisDiv_one_eq_densityRelEntropy] at hpin₁
    exact hpin₁.trans (mul_le_mul_of_nonneg_left hle (by norm_num))

/-- **Exact sharpness of Tsallis Pinsker at $r = 2$**: on `(Bool, Measure.count)` with
$p = (3/4, 1/4)$ and $q = (1/2, 1/2)$, one has $(\int |p - q|\,\mathrm{d}\mu)^2 = 1/4 =
\frac{2}{2} D_2(p \Vert q)$. -/
theorem tsallisDiv_pinsker_bool_sharpness :
    let p : Bool → ℝ := fun b ↦ if b then 3 / 4 else 1 / 4
    let q : Bool → ℝ := fun _ ↦ 1 / 2
    IsProbDensity Measure.count p ∧ IsProbDensity Measure.count q ∧
      IsDensityAC Measure.count p q ∧
      (∫ x, |p x - q x| ∂Measure.count) ^ 2 = 1 / 4 ∧
      densityTsallisDiv Measure.count 2 p q = 1 / 4 ∧
      (∫ x, |p x - q x| ∂Measure.count) ^ 2 =
        (2 / (2 : ℝ)) * densityTsallisDiv Measure.count 2 p q := by
  intro p q
  obtain ⟨hp, hq, hdiv, _, _, _⟩ := densityTsallisDiv_two_bool_count_benchmark
  have hac : IsDensityAC Measure.count p q :=
    ae_of_all _ fun _ h0 ↦ absurd h0 (by norm_num [q])
  have htv : ∫ x, |p x - q x| ∂Measure.count = 1 / 2 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, p, q]
    norm_num
  refine ⟨hp, hq, hac, ?_, hdiv, ?_⟩
  · rw [htv]; norm_num
  · rw [htv, hdiv]; norm_num

end PinskerInequality

/-! ### 3. Extended nonnegative Tsallis Bregman integrand and `ℝ≥0∞` divergence -/

section ExtendedDivergence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Extended nonnegative pointwise Tsallis Bregman integrand
$h_r(p, q) = q \bigl(g_r(p / q) - (p / q - 1)\bigr)$ for $q \ne 0$, extended by $0$ at $(0, 0)$
and $\infty$ at $(p, 0)$ for $p \ne 0$. -/
@[expose] def tsallisBregmanIntegrand (r p_x q_x : ℝ) : ℝ≥0∞ :=
  if q_x = 0 then (if p_x = 0 then 0 else ⊤)
  else ENNReal.ofReal (q_x * (tsallisGen r (p_x / q_x) - (p_x / q_x - 1)))

/-- Definitional unfolding of `InformationTheory.tsallisBregmanIntegrand`. -/
theorem tsallisBregmanIntegrand_def (r p_x q_x : ℝ) :
    tsallisBregmanIntegrand r p_x q_x =
      if q_x = 0 then (if p_x = 0 then 0 else ⊤)
      else ENNReal.ofReal (q_x * (tsallisGen r (p_x / q_x) - (p_x / q_x - 1))) := rfl

/-- Extended nonnegative Tsallis relative entropy
$\widetilde{D}_r(p \Vert q) = \int^- h_r(p(x), q(x))\,\mathrm{d}\mu(x) \in [0, \infty]$. -/
@[expose] def ennDensityTsallisDiv (μ : Measure Ω) (r : ℝ) (p q : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, tsallisBregmanIntegrand r (p x) (q x) ∂μ

/-- Definitional unfolding of `InformationTheory.ennDensityTsallisDiv`. -/
theorem ennDensityTsallisDiv_def (μ : Measure Ω) (r : ℝ) (p q : Ω → ℝ) :
    ennDensityTsallisDiv μ r p q =
      ∫⁻ x, tsallisBregmanIntegrand r (p x) (q x) ∂μ := rfl

/-- Whenever $r > 0$, $p, q \in \mathcal{D}(\mu)$, $p \ll_\mu q$, and
$p \ln_r(p / q) \in L^1(\mu)$, the extended nonnegative Tsallis divergence agrees with
`ENNReal.ofReal (densityTsallisDiv μ r p q)`. -/
theorem ennDensityTsallisDiv_eq_ofReal_densityTsallisDiv {r : ℝ} (hr : 0 < r)
    {p q : Ω → ℝ} (hp : IsProbDensity μ p) (hq : IsProbDensity μ q) (hac : IsDensityAC μ p q)
    (hint : Integrable (fun x ↦ p x * tsallisLog r (p x / q x)) μ) :
    ennDensityTsallisDiv μ r p q = ENNReal.ofReal (densityTsallisDiv μ r p q) := by
  let g : Ω → ℝ := fun x ↦ q x * (tsallisGen r (p x / q x) - (p x / q x - 1))
  have hg_comm : g = fun x ↦ (tsallisGen r (p x / q x) - (p x / q x - 1)) * q x := by
    ext x; dsimp [g]; ring
  have hg_int : Integrable g μ := by
    rw [hg_comm]
    exact ((hint.sub hp.integrable).add hq.integrable).congr
      (tsallisGen_sub_mul_ae_eq_local hac).symm
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x := by
    filter_upwards [hp.ae_nonneg, hq.ae_nonneg] with x hpx hqx
    exact mul_nonneg hqx (tsallisGen_sub_sub_one_nonneg hr (div_nonneg hpx hqx))
  have hae : (fun x ↦ tsallisBregmanIntegrand r (p x) (q x)) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (g x) := by
    filter_upwards [hac] with x hacx
    rw [tsallisBregmanIntegrand_def]
    by_cases hq0 : q x = 0
    · simp [hq0, hacx hq0, g]
    · simp [hq0, g]
  rw [ennDensityTsallisDiv_def, lintegral_congr_ae hae,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
    hg_comm, ← densityTsallisDiv_eq_integral_tsallisGen_sub hp hq hac hint]

end ExtendedDivergence

/-! ### 4. $L^1$ lower semicontinuity and divergence sublevel-set closedness -/

section LowerSemicontinuity

private lemma continuousWithinAt_tsallisGen_zero {r : ℝ} (hr : 0 < r) :
    ContinuousWithinAt (fun t : ℝ ↦ tsallisGen r t - (t - 1)) (Ici 0) 0 := by
  by_cases hr1 : r = 1
  · subst hr1
    have hcont : Continuous (fun t : ℝ ↦ t * Real.log t - (t - 1)) :=
      Real.continuous_mul_log.sub (continuous_id.sub continuous_const)
    simpa [tsallisGen_one] using hcont.continuousWithinAt (s := Ici 0) (x := 0)
  · have hcont : Continuous (fun t : ℝ ↦ (t ^ r - t) / (r - 1) - (t - 1)) :=
      (((continuous_id.rpow_const fun _ ↦ Or.inr hr.le).sub continuous_id).div_const
        (r - 1)).sub (continuous_id.sub continuous_const)
    refine hcont.continuousWithinAt.congr (fun t ht ↦ ?_) ?_
    · rw [tsallisGen_of_ne_one hr hr1 ht]
    · rw [tsallisGen_of_ne_one hr hr1 le_rfl]

private lemma exists_delta_tsallisBregmanIntegrand_zero {r c' c : ℝ} (hr : 0 < r)
    (hc' : 0 < c') (hc : c' < c) :
    ∃ δ > 0, ∀ p q : ℝ, 0 ≤ p → p < δ → 0 ≤ q →
      ENNReal.ofReal c ≤ tsallisBregmanIntegrand r 0 q →
      ENNReal.ofReal c' ≤ tsallisBregmanIntegrand r p q := by
  have hc_pos : 0 < c := lt_trans hc' hc
  have hrat : c' / c < 1 := (div_lt_one hc_pos).mpr hc
  have hcont := continuousWithinAt_tsallisGen_zero hr
  have hval : tsallisGen r 0 - (0 - 1) = 1 := by simp
  have hev : {t : ℝ | c' / c < tsallisGen r t - (t - 1)} ∈ 𝓝[Ici (0 : ℝ)] 0 := by
    have hmem : Ioi (c' / c) ∈ 𝓝 (tsallisGen r 0 - (0 - 1)) := by
      rw [hval]; exact Ioi_mem_nhds hrat
    exact hcont hmem
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨c * η, mul_pos hc_pos hη, fun p q hp hpδ hq hle ↦ ?_⟩
  have hq_ge : c ≤ q := by
    rw [tsallisBregmanIntegrand_def] at hle
    by_cases hq0 : q = 0
    · simp only [hq0, ↓reduceIte] at hle
      exact absurd hle (not_le_of_gt (ENNReal.ofReal_pos.mpr hc_pos))
    · simp only [hq0, ↓reduceIte, zero_div, tsallisGen_zero, zero_sub, neg_neg, mul_one] at hle
      exact (ENNReal.ofReal_le_ofReal_iff hq).mp hle
  have hq_pos : 0 < q := lt_of_lt_of_le hc_pos hq_ge
  have hdiv_lt : p / q < η := by
    rw [div_lt_iff₀ hq_pos]
    calc p < c * η := hpδ
      _ ≤ q * η := mul_le_mul_of_nonneg_right hq_ge hη.le
      _ = η * q := mul_comm _ _
  have ht_ge : c' / c ≤ tsallisGen r (p / q) - (p / q - 1) := by
    refine le_of_lt (hη_sub ⟨?_, div_nonneg hp hq⟩)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hp hq)]
    exact hdiv_lt
  rw [tsallisBregmanIntegrand_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hq_pos.ne')]
  refine ENNReal.ofReal_le_ofReal ?_
  calc c' = c * (c' / c) := by field_simp [hc_pos.ne']
    _ ≤ q * (tsallisGen r (p / q) - (p / q - 1)) :=
      mul_le_mul hq_ge ht_ge (div_nonneg hc'.le hc_pos.le) hq

private lemma tsallisBregman_real_eq_lt_one {r x y : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hx : 0 < x) (hy : 0 < y) :
    y * (tsallisGen r (x / y) - (x / y - 1)) =
      (r / (1 - r)) * x - x ^ r * y ^ (1 - r) / (1 - r) + y := by
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr₁.ne
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr₁.ne'
  rw [tsallisGen_of_ne_one hr₀ hr₁.ne (div_nonneg hx.le hy.le),
    Real.div_rpow hx.le hy.le]
  have hy_rpow : y * (x ^ r / y ^ r) = x ^ r * y ^ (1 - r) := by
    calc y * (x ^ r / y ^ r)
        = x ^ r * (y * (y ^ r)⁻¹) := by ring
      _ = x ^ r * (y ^ (1 : ℝ) * y ^ (-r)) := by rw [Real.rpow_one, Real.rpow_neg hy.le]
      _ = x ^ r * y ^ (1 - r) := by rw [← Real.rpow_add hy, sub_eq_add_neg]
  calc y * ((x ^ r / y ^ r - x / y) / (r - 1) - (x / y - 1))
      = (y * (x ^ r / y ^ r) - y * (x / y)) / (r - 1) - y * (x / y) + y := by ring
    _ = (x ^ r * y ^ (1 - r) - x) / (r - 1) - x + y := by
        rw [hy_rpow, mul_div_cancel₀ _ hy.ne']
    _ = (r / (1 - r)) * x - x ^ r * y ^ (1 - r) / (1 - r) + y := by
        field_simp [hne, h1r]; ring

private lemma tsallisBregman_real_eq_gt_one {r x y : ℝ} (hr₁ : 1 < r)
    (hx : 0 < x) (hy : 0 < y) :
    y * (tsallisGen r (x / y) - (x / y - 1)) =
      (x ^ r * (y⁻¹) ^ (r - 1) - x) / (r - 1) - x + y := by
  have hr₀ : 0 < r := lt_trans zero_lt_one hr₁
  rw [tsallisGen_of_ne_one hr₀ hr₁.ne' (div_nonneg hx.le hy.le),
    Real.div_rpow hx.le hy.le]
  have hy_rpow : y * (x ^ r / y ^ r) = x ^ r * (y⁻¹) ^ (r - 1) := by
    calc y * (x ^ r / y ^ r)
        = x ^ r * (y ^ (1 : ℝ) * y ^ (-r)) := by
          rw [Real.rpow_one, Real.rpow_neg hy.le]; ring
      _ = x ^ r * y ^ (-(r - 1)) := by rw [← Real.rpow_add hy]; congr 2; ring
      _ = x ^ r * (y⁻¹) ^ (r - 1) := by rw [Real.inv_rpow hy.le, Real.rpow_neg hy.le]
  calc y * ((x ^ r / y ^ r - x / y) / (r - 1) - (x / y - 1))
      = (y * (x ^ r / y ^ r) - y * (x / y)) / (r - 1) - y * (x / y) + y := by ring
    _ = (x ^ r * (y⁻¹) ^ (r - 1) - x) / (r - 1) - x + y := by
        rw [hy_rpow, mul_div_cancel₀ _ hy.ne']

private lemma tsallisBregman_zero_q_absurd {r P c' c : ℝ} (hr : 0 < r) (hP_pos : 0 < P)
    (hc : c' < c) {p₀ p q : ℕ → ℝ}
    (hp₀_lim : Tendsto p₀ atTop (𝓝 P)) (hp_lim : Tendsto p atTop (𝓝 P))
    (hq_lim : Tendsto q atTop (𝓝 0)) (hp_pos_ev : ∀ᶠ k in atTop, 0 < p k)
    (hq_pos_ev : ∀ᶠ k in atTop, 0 < q k)
    (hle_ev : ∀ᶠ k in atTop, q k * (tsallisGen r (p k / q k) - (p k / q k - 1)) < c')
    (hge_ev : ∀ᶠ k in atTop, c ≤ q k * (tsallisGen r (p₀ k / q k) - (p₀ k / q k - 1))) :
    False := by
  rcases lt_trichotomy r 1 with hr₁ | rfl | hr₁
  · have hp₀_pos_ev : ∀ᶠ k in atTop, 0 < p₀ k := hp₀_lim.eventually (lt_mem_nhds hP_pos)
    have hlim_aux : ∀ {u : ℕ → ℝ}, Tendsto u atTop (𝓝 P) → (∀ᶠ k in atTop, 0 < u k) →
        Tendsto (fun k ↦ q k * (tsallisGen r (u k / q k) - (u k / q k - 1))) atTop
          (𝓝 ((r / (1 - r)) * P)) := by
      intro u hu_lim hu_pos
      have htarget : Tendsto (fun k ↦ (r / (1 - r)) * u k -
          (u k) ^ r * (q k) ^ (1 - r) / (1 - r) + q k) atTop
          (𝓝 ((r / (1 - r)) * P - P ^ r * 0 / (1 - r) + 0)) := by
        refine (((hu_lim.const_mul _).sub
          (((hu_lim.rpow_const (Or.inl hP_pos.ne')).mul ?_).div_const _)).add hq_lim)
        have h0 : (0 : ℝ) ^ (1 - r) = 0 := Real.zero_rpow (sub_ne_zero.mpr hr₁.ne')
        rw [← h0]
        exact hq_lim.rpow_const (Or.inr (sub_pos.mpr hr₁).le)
      simp only [mul_zero, zero_div, sub_zero, add_zero] at htarget
      refine htarget.congr' ?_
      filter_upwards [hu_pos, hq_pos_ev] with k huk hqk
      exact (tsallisBregman_real_eq_lt_one hr hr₁ huk hqk).symm
    have h1 : (r / (1 - r)) * P ≤ c' :=
      le_of_tendsto (hlim_aux hp_lim hp_pos_ev) (hle_ev.mono fun _ h ↦ h.le)
    have h2 : c ≤ (r / (1 - r)) * P := ge_of_tendsto (hlim_aux hp₀_lim hp₀_pos_ev) hge_ev
    linarith
  · have hq_inv : Tendsto (fun k ↦ (q k)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim hq_pos_ev)
    have hdiv_top : Tendsto (fun k ↦ p k / q k) atTop atTop := by
      simpa [div_eq_mul_inv] using hp_lim.pos_mul_atTop hP_pos hq_inv
    have hlog_top : Tendsto (fun k ↦ Real.log (p k / q k)) atTop atTop :=
      Real.tendsto_log_atTop.comp hdiv_top
    have hterm_top : Tendsto (fun k ↦ p k * Real.log (p k / q k) - p k + q k) atTop atTop :=
      ((hp_lim.pos_mul_atTop hP_pos hlog_top).atTop_add hp_lim.neg).atTop_add hq_lim
    have hval_top : Tendsto (fun k ↦ q k * (tsallisGen 1 (p k / q k) - (p k / q k - 1)))
        atTop atTop := by
      refine hterm_top.congr' ?_
      filter_upwards [hq_pos_ev] with k hqk
      rw [tsallisGen_one]; field_simp [hqk.ne']; ring
    obtain ⟨k, hk₁, hk₂⟩ := ((hval_top.eventually (eventually_ge_atTop c')).and hle_ev).exists
    linarith
  · have hq_inv : Tendsto (fun k ↦ (q k)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim hq_pos_ev)
    have hrpow_top : Tendsto (fun k ↦ ((q k)⁻¹) ^ (r - 1)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hr₁)).comp hq_inv
    have hmul_top : Tendsto (fun k ↦ (p k) ^ r * ((q k)⁻¹) ^ (r - 1)) atTop atTop :=
      (hp_lim.rpow_const (Or.inl hP_pos.ne')).pos_mul_atTop
        (Real.rpow_pos_of_pos hP_pos r) hrpow_top
    have hterm_top : Tendsto (fun k ↦ ((p k) ^ r * ((q k)⁻¹) ^ (r - 1) - p k) / (r - 1) -
        p k + q k) atTop atTop :=
      (((hmul_top.atTop_add hp_lim.neg).atTop_div_const (sub_pos.mpr hr₁)).atTop_add
        hp_lim.neg).atTop_add hq_lim
    have hval_top : Tendsto (fun k ↦ q k * (tsallisGen r (p k / q k) - (p k / q k - 1)))
        atTop atTop := by
      refine hterm_top.congr' ?_
      filter_upwards [hp_pos_ev, hq_pos_ev] with k hpk hqk
      exact (tsallisBregman_real_eq_gt_one hr₁ hpk hqk).symm
    obtain ⟨k, hk₁, hk₂⟩ := ((hval_top.eventually (eventually_ge_atTop c')).and hle_ev).exists
    linarith

private lemma exists_delta_tsallisBregmanIntegrand_Icc {r a b c' c : ℝ} (hr : 0 < r)
    (ha : 0 < a) (hc' : 0 < c') (hc : c' < c) :
    ∃ δ > 0, ∀ p₀ p q : ℝ, p₀ ∈ Icc a b → 0 ≤ p → |p - p₀| < δ → 0 ≤ q →
      ENNReal.ofReal c ≤ tsallisBregmanIntegrand r p₀ q →
      ENNReal.ofReal c' ≤ tsallisBregmanIntegrand r p q := by
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ p₀ p q : ℝ, p₀ ∈ Icc a b ∧ 0 ≤ p ∧
      |p - p₀| < 1 / ((n : ℝ) + 1) ∧ 0 ≤ q ∧
      ENNReal.ofReal c ≤ tsallisBregmanIntegrand r p₀ q ∧
      tsallisBregmanIntegrand r p q < ENNReal.ofReal c' := fun n ↦
    hnot (1 / ((n : ℝ) + 1)) (by positivity)
  choose p₀ p q hp₀_mem hp_nn hdist hq_nn hge hlt using hseq
  obtain ⟨P, hP_mem, φ₁, hφ₁_mono, hP_lim⟩ := isCompact_Icc.tendsto_subseq hp₀_mem
  have hP_pos : 0 < P := lt_of_lt_of_le ha hP_mem.1
  obtain ⟨Q, -, φ₂, hφ₂_mono, hQ_lim⟩ :=
    isCompact_univ.tendsto_subseq (fun k ↦ mem_univ (ENNReal.ofReal (q (φ₁ k))))
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp hφ₂_mono
  have hp₀_lim : Tendsto (fun k ↦ p₀ (ψ k)) atTop (𝓝 P) := hP_lim.comp hφ₂_mono.tendsto_atTop
  have hp_lim : Tendsto (fun k ↦ p (ψ k)) atTop (𝓝 P) := by
    have hdiff : Tendsto (fun k ↦ p (ψ k) - p₀ (ψ k)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k ↦ (hdist (ψ k)).le)
        ((tendsto_one_div_add_atTop_nhds_zero_nat).comp hψ_mono.tendsto_atTop)
    simpa using hdiff.add hp₀_lim
  have hp_pos_ev : ∀ᶠ k in atTop, 0 < p (ψ k) := hp_lim.eventually (lt_mem_nhds hP_pos)
  have hq_pos_ev : ∀ᶠ k in atTop, 0 < q (ψ k) := by
    filter_upwards [hp_pos_ev] with k hpk
    refine lt_of_le_of_ne (hq_nn (ψ k)) (Ne.symm fun hq0 ↦ ?_)
    have hlt_k := hlt (ψ k)
    rw [tsallisBregmanIntegrand_def, ite_eq_left_iff.mpr (fun h ↦ absurd hq0 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hpk.ne')] at hlt_k
    exact not_top_lt hlt_k
  have hle_real_ev : ∀ᶠ k in atTop,
      q (ψ k) * (tsallisGen r (p (ψ k) / q (ψ k)) - (p (ψ k) / q (ψ k) - 1)) < c' := by
    filter_upwards [hq_pos_ev] with k hqk
    have hlt_k := hlt (ψ k)
    rw [tsallisBregmanIntegrand_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hqk.ne')] at hlt_k
    exact (ENNReal.ofReal_lt_ofReal_iff hc').mp hlt_k
  have hge_real_ev : ∀ᶠ k in atTop,
      c ≤ q (ψ k) * (tsallisGen r (p₀ (ψ k) / q (ψ k)) - (p₀ (ψ k) / q (ψ k) - 1)) := by
    filter_upwards [hq_pos_ev] with k hqk
    have hge_k := hge (ψ k)
    rw [tsallisBregmanIntegrand_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hqk.ne')] at hge_k
    have hnn_k : 0 ≤ q (ψ k) * (tsallisGen r (p₀ (ψ k) / q (ψ k)) - (p₀ (ψ k) / q (ψ k) - 1)) :=
      mul_nonneg hqk.le
        (tsallisGen_sub_sub_one_nonneg hr (div_nonneg (lt_of_lt_of_le ha (hp₀_mem (ψ k)).1).le
          hqk.le))
    exact (ENNReal.ofReal_le_ofReal_iff hnn_k).mp hge_k
  have hQ_lim' : Tendsto (fun k ↦ ENNReal.ofReal (q (ψ k))) atTop (𝓝 Q) := hQ_lim
  rcases eq_or_ne Q ⊤ with rfl | hQ_top
  · have hq_top : Tendsto (fun k ↦ q (ψ k)) atTop atTop := by
      rw [tendsto_atTop]
      intro M
      have hev := hQ_lim'.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := max M 0)))
      filter_upwards [hev, hq_pos_ev] with k hk hqk
      exact (le_max_left M 0).trans ((ENNReal.ofReal_lt_ofReal_iff hqk).mp hk).le
    have hdiv_within : Tendsto (fun k ↦ p (ψ k) / q (ψ k)) atTop (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hp_lim.div_atTop hq_top)
        (Eventually.of_forall fun k ↦ div_nonneg (hp_nn (ψ k)) (hq_nn (ψ k)))
    have hgen_one : Tendsto (fun k ↦ tsallisGen r (p (ψ k) / q (ψ k)) -
        (p (ψ k) / q (ψ k) - 1)) atTop (𝓝 1) := by
      have hcomp := (continuousWithinAt_tsallisGen_zero hr).tendsto.comp hdiv_within
      simpa [Function.comp_def] using hcomp
    have hprod_top : Tendsto (fun k ↦ q (ψ k) *
        (tsallisGen r (p (ψ k) / q (ψ k)) - (p (ψ k) / q (ψ k) - 1))) atTop atTop :=
      hq_top.atTop_mul_pos zero_lt_one hgen_one
    obtain ⟨k, hk₁, hk₂⟩ := ((hprod_top.eventually (eventually_ge_atTop c')).and hle_real_ev).exists
    linarith
  · have hq_lim : Tendsto (fun k ↦ q (ψ k)) atTop (𝓝 Q.toReal) := by
      refine ((ENNReal.tendsto_toReal hQ_top).comp hQ_lim').congr' ?_
      filter_upwards with k; exact ENNReal.toReal_ofReal (hq_nn (ψ k))
    rcases eq_or_ne Q 0 with rfl | hQ_zero
    · simp only [ENNReal.toReal_zero] at hq_lim
      exact tsallisBregman_zero_q_absurd hr hP_pos hc hp₀_lim hp_lim hq_lim hp_pos_ev hq_pos_ev
        hle_real_ev hge_real_ev
    · have hQ_pos : 0 < Q.toReal := ENNReal.toReal_pos hQ_zero hQ_top
      have hts_cont : ContinuousAt (fun t : ℝ ↦ tsallisGen r t - (t - 1)) (P / Q.toReal) := by
        have hpos : 0 < P / Q.toReal := div_pos hP_pos hQ_pos
        by_cases hr1 : r = 1
        · subst hr1
          have h1 : ContinuousAt (fun t : ℝ ↦ t * Real.log t - (t - 1)) (P / Q.toReal) :=
            (Real.continuous_mul_log.sub (continuous_id.sub continuous_const)).continuousAt
          simpa [tsallisGen_one] using h1
        · have h1 : ContinuousAt (fun t : ℝ ↦ (t ^ r - t) / (r - 1) - (t - 1)) (P / Q.toReal) :=
            ((((continuous_id.rpow_const fun _ ↦ Or.inr hr.le).sub continuous_id).div_const
              (r - 1)).sub (continuous_id.sub continuous_const)).continuousAt
          refine h1.congr ?_
          filter_upwards [lt_mem_nhds hpos] with t ht
          rw [tsallisGen_of_ne_one hr hr1 ht.le]
      have h1 : Q.toReal * (tsallisGen r (P / Q.toReal) - (P / Q.toReal - 1)) ≤ c' :=
        le_of_tendsto (hq_lim.mul (hts_cont.tendsto.comp (hp_lim.div hq_lim hQ_pos.ne')))
          (hle_real_ev.mono fun _ h ↦ h.le)
      have h2 : c ≤ Q.toReal * (tsallisGen r (P / Q.toReal) - (P / Q.toReal - 1)) :=
        ge_of_tendsto (hq_lim.mul (hts_cont.tendsto.comp (hp₀_lim.div hq_lim hQ_pos.ne')))
          hge_real_ev
      linarith

private lemma lintegral_finset_sum_ennreal {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a t)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_finset_sum_ennreal {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ≥0∞} {g : ι → ℝ≥0∞}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma simpleFunc_approx_le_liminf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r : ℝ} (hr : 0 < r) {q : Ω → ℝ} {f f₀ : Ω → ℝ} {g g₀ : ℕ → Ω → ℝ}
    {N : Set Ω} (hN_meas : MeasurableSet N) (hN_zero : μ N = 0)
    (hf₀_meas : Measurable f₀) (hg₀_meas : ∀ k, Measurable (g₀ k))
    (hgood : ∀ x ∉ N, 0 ≤ q x ∧ 0 ≤ f x ∧ f x = f₀ x ∧
      (∀ k, 0 ≤ g k x ∧ g k x = g₀ k x) ∧ Tendsto (fun k ↦ g k x) atTop (𝓝 (f x)))
    (s : SimpleFunc Ω ℝ≥0∞)
    (hs_le : (s : Ω → ℝ≥0∞) ≤ fun x ↦ tsallisBregmanIntegrand r (f x) (q x))
    {R : Finset ℝ≥0∞} {cLo cHi : ℝ≥0∞ → ℝ}
    (hcLo_pos : ∀ c ∈ R, 0 < cLo c) (hcLo_lt : ∀ c ∈ R, cLo c < cHi c)
    (hcHi_le : ∀ c ∈ R, ENNReal.ofReal (cHi c) ≤ c) :
    ∑ c ∈ R, ENNReal.ofReal (cLo c) * μ (s ⁻¹' {c}) ≤
      Filter.liminf (fun k ↦ ennDensityTsallisDiv μ r (g k) q) atTop := by
  classical
  set L : ℝ≥0∞ := Filter.liminf (fun k ↦ ennDensityTsallisDiv μ r (g k) q) atTop
  have hδ0_ex : ∀ c ∈ R, ∃ δ > 0, ∀ p q' : ℝ, 0 ≤ p → p < δ → 0 ≤ q' →
      ENNReal.ofReal (cHi c) ≤ tsallisBregmanIntegrand r 0 q' →
      ENNReal.ofReal (cLo c) ≤ tsallisBregmanIntegrand r p q' := fun c hc ↦
    exists_delta_tsallisBregmanIntegrand_zero hr (hcLo_pos c hc) (hcLo_lt c hc)
  have hδI_ex : ∀ c ∈ R, ∀ m : ℕ, ∃ δ > 0, ∀ p₀ p q' : ℝ,
      p₀ ∈ Icc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1) → 0 ≤ p → |p - p₀| < δ → 0 ≤ q' →
      ENNReal.ofReal (cHi c) ≤ tsallisBregmanIntegrand r p₀ q' →
      ENNReal.ofReal (cLo c) ≤ tsallisBregmanIntegrand r p q' := fun c hc m ↦
    exists_delta_tsallisBregmanIntegrand_Icc hr (by positivity) (hcLo_pos c hc) (hcLo_lt c hc)
  let δ0 : ℝ≥0∞ → ℝ := fun c ↦ if hc : c ∈ R then (hδ0_ex c hc).choose else 1
  let δI : ℝ≥0∞ → ℕ → ℝ := fun c m ↦ if hc : c ∈ R then (hδI_ex c hc m).choose else 1
  have hδ0_spec : ∀ c ∈ R, 0 < δ0 c ∧ ∀ p q' : ℝ, 0 ≤ p → p < δ0 c → 0 ≤ q' →
      ENNReal.ofReal (cHi c) ≤ tsallisBregmanIntegrand r 0 q' →
      ENNReal.ofReal (cLo c) ≤ tsallisBregmanIntegrand r p q' := by
    intro c hc; simp only [δ0, hc, ↓reduceDIte]; exact (hδ0_ex c hc).choose_spec
  have hδI_spec : ∀ c ∈ R, ∀ (m : ℕ), 0 < δI c m ∧ ∀ p₀ p q' : ℝ,
      p₀ ∈ Icc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1) → 0 ≤ p → |p - p₀| < δI c m → 0 ≤ q' →
      ENNReal.ofReal (cHi c) ≤ tsallisBregmanIntegrand r p₀ q' →
      ENNReal.ofReal (cLo c) ≤ tsallisBregmanIntegrand r p q' := by
    intro c hc m; simp only [δI, hc, ↓reduceDIte]; exact (hδI_ex c hc m).choose_spec
  let A : ℝ≥0∞ → Set Ω := fun c ↦ (s ⁻¹' {c}) \ N
  let B0 : ℝ≥0∞ → ℕ → Set Ω := fun c K ↦
    A c ∩ {x | f₀ x = 0} ∩ ⋂ k ≥ K, {x | g₀ k x < δ0 c}
  let Bm : ℝ≥0∞ → ℕ → ℕ → Set Ω := fun c m K ↦
    A c ∩ {x | f₀ x ∈ Icc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1)} ∩
      ⋂ k ≥ K, {x | |g₀ k x - f₀ x| < δI c m}
  let E : ℝ≥0∞ → ℕ → Set Ω := fun c K ↦ B0 c K ∪ ⋃ m ≤ K, Bm c m K
  have hE_meas : ∀ c K, MeasurableSet (E c K) := by
    intro c K
    have hA_meas : MeasurableSet (A c) := (s.measurableSet_fiber c).diff hN_meas
    have hB0 : MeasurableSet (B0 c K) :=
      (hA_meas.inter (hf₀_meas (measurableSet_singleton 0))).inter
        (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
          (hg₀_meas k) measurableSet_Iio)
    have hBm : ∀ m, MeasurableSet (Bm c m K) := fun m ↦
      (hA_meas.inter (hf₀_meas measurableSet_Icc)).inter
        (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
          (continuous_abs.measurable.comp ((hg₀_meas k).sub hf₀_meas)) measurableSet_Iio)
    exact hB0.union (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ hBm m)
  have hE_mono : ∀ c, Monotone (E c) := by
    intro c K₁ K₂ hK x hx
    rcases hx with hx0 | hxm
    · refine Or.inl ⟨hx0.1, ?_⟩
      have h2 := hx0.2; simp only [mem_iInter] at h2 ⊢; exact fun k hk ↦ h2 k (hK.trans hk)
    · right; simp only [mem_iUnion] at hxm ⊢
      rcases hxm with ⟨m, hm, hx'⟩
      refine ⟨m, hm.trans hK, hx'.1, ?_⟩
      have h2 := hx'.2; simp only [mem_iInter] at h2 ⊢; exact fun k hk ↦ h2 k (hK.trans hk)
  have hE_union : ∀ c ∈ R, ⋃ K, E c K = A c := by
    intro c hc
    apply Subset.antisymm
    · exact iUnion_subset fun K ↦ union_subset (fun x hx ↦ hx.1.1)
        (iUnion_subset fun m ↦ iUnion_subset fun _ x hx ↦ hx.1.1)
    · intro x hxA
      obtain ⟨_, hfx_nn, hfeq, hgk, hlim⟩ := hgood x hxA.2
      have hf₀_nn : 0 ≤ f₀ x := hfeq ▸ hfx_nn
      have hlim₀ : Tendsto (fun k ↦ g₀ k x) atTop (𝓝 (f₀ x)) := by
        rw [← hfeq]; exact hlim.congr fun k ↦ (hgk k).2
      rcases eq_or_lt_of_le hf₀_nn with hf0 | hf_pos
      · obtain ⟨K, hK⟩ := eventually_atTop.mp
          ((hf0 ▸ hlim₀).eventually (gt_mem_nhds (hδ0_spec c hc).1))
        refine mem_iUnion.mpr ⟨K, Or.inl ⟨⟨hxA, hf0.symm⟩, ?_⟩⟩
        simp only [mem_iInter]; exact fun k hk ↦ hK k hk
      · obtain ⟨m, hm⟩ := exists_nat_gt (max (f₀ x) (f₀ x)⁻¹)
        have hm1 : 1 / ((m : ℝ) + 1) ≤ f₀ x := by
          have hinv : (f₀ x)⁻¹ < (m : ℝ) + 1 :=
            lt_trans ((le_max_right _ _).trans_lt hm) (by linarith)
          rw [div_le_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hinv.le hf_pos.le
          rw [mul_inv_cancel₀ hf_pos.ne'] at hmul; linarith
        have hm2 : f₀ x ≤ (m : ℝ) + 1 := ((le_max_left _ _).trans_lt hm).le.trans (by linarith)
        have hsub : Tendsto (fun k ↦ |g₀ k x - f₀ x|) atTop (𝓝 0) := by
          simpa using (hlim₀.sub_const (f₀ x)).abs
        obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hsub.eventually (gt_mem_nhds (hδI_spec c hc m).1))
        refine mem_iUnion.mpr ⟨max m K₁, Or.inr ?_⟩
        simp only [mem_iUnion]
        refine ⟨m, le_max_left m K₁, ⟨hxA, ⟨hm1, hm2⟩⟩, ?_⟩
        simp only [mem_iInter]; exact fun k hk ↦ hK₁ k ((le_max_right m K₁).trans hk)
  have hK_le : ∀ K : ℕ, ∑ c ∈ R, ENNReal.ofReal (cLo c) * μ (E c K) ≤ L := by
    intro K
    refine Filter.le_liminf_of_le (h := eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
    let F : Ω → ℝ≥0∞ := fun x ↦
      ∑ c ∈ R, (E c K).indicator (fun _ ↦ ENNReal.ofReal (cLo c)) x
    have hF_int : ∫⁻ x, F x ∂μ = ∑ c ∈ R, ENNReal.ofReal (cLo c) * μ (E c K) := by
      dsimp [F]
      rw [lintegral_finset_sum_ennreal R fun c _ ↦ measurable_const.indicator (hE_meas c K)]
      exact Finset.sum_congr rfl fun c _ ↦ lintegral_indicator_const (hE_meas c K) _
    rw [← hF_int, ennDensityTsallisDiv_def]
    refine lintegral_mono fun x ↦ ?_
    dsimp only [F]
    by_cases hex : ∃ c ∈ R, x ∈ E c K
    · obtain ⟨c, hcR, hxE⟩ := hex
      have hmemA : ∀ {c'}, x ∈ E c' K → x ∈ A c' := fun {c'} hx' ↦ by
        rcases hx' with h0 | hm
        · exact h0.1.1
        · simp only [mem_iUnion] at hm; rcases hm with ⟨_, _, h⟩; exact h.1.1
      have hxA : x ∈ A c := hmemA hxE
      have hsum_eq : (∑ c' ∈ R, (E c' K).indicator (fun _ ↦ ENNReal.ofReal (cLo c')) x) =
          ENNReal.ofReal (cLo c) := by
        rw [Finset.sum_eq_single c]
        · exact indicator_of_mem hxE _
        · intro c' _ hne
          exact indicator_of_notMem (fun hxE' ↦ hne ((hmemA hxE').1.symm.trans hxA.1)) _
        · intro hcnot; exact absurd hcR hcnot
      rw [hsum_eq]
      obtain ⟨hqx, _, hfeq, hgk, _⟩ := hgood x hxA.2
      have hge_c : ENNReal.ofReal (cHi c) ≤ tsallisBregmanIntegrand r (f₀ x) (q x) := by
        rw [← hfeq]; exact (hcHi_le c hcR).trans (hxA.1 ▸ hs_le x)
      have hgk_nn : 0 ≤ g₀ k x := (hgk k).2 ▸ (hgk k).1
      rw [(hgk k).2]
      rcases hxE with hx0 | hxm
      · have hlt : g₀ k x < δ0 c := by
          have := hx0.2; simp only [mem_iInter] at this; exact this k hk
        exact (hδ0_spec c hcR).2 (g₀ k x) (q x) hgk_nn hlt hqx (hx0.1.2 ▸ hge_c)
      · simp only [mem_iUnion] at hxm
        rcases hxm with ⟨m, _, ⟨_, hIcc⟩, hlt_all⟩
        have hlt : |g₀ k x - f₀ x| < δI c m := by
          simp only [mem_iInter] at hlt_all; exact hlt_all k hk
        exact (hδI_spec c hcR m).2 (f₀ x) (g₀ k x) (q x) hIcc hgk_nn hlt hqx hge_c
    · push Not at hex
      rw [Finset.sum_eq_zero fun c' hc' ↦ indicator_of_notMem (hex c' hc') _]
      exact bot_le
  have hlim_K : Tendsto (fun K ↦ ∑ c ∈ R, ENNReal.ofReal (cLo c) * μ (E c K)) atTop
      (𝓝 (∑ c ∈ R, ENNReal.ofReal (cLo c) * μ (s ⁻¹' {c}))) := by
    refine tendsto_finset_sum_ennreal R fun c hc ↦ ?_
    have hμ : Tendsto (fun K ↦ μ (E c K)) atTop (𝓝 (μ (s ⁻¹' {c}))) := by
      have h := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) (hE_mono c)
      rwa [hE_union c hc, measure_sdiff_null hN_zero] at h
    exact ENNReal.Tendsto.const_mul hμ (Or.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto hlim_K (Eventually.of_forall hK_le)

private lemma lintegral_tsallisBregman_le_liminf_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r : ℝ} (hr : 0 < r) {q : Ω → ℝ} (hq : ∀ᵐ x ∂μ, 0 ≤ q x)
    {g : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hf_meas : AEMeasurable f μ) (hg_meas : ∀ k, AEMeasurable (g k) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ k, ∀ᵐ x ∂μ, 0 ≤ g k x)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ g k x) atTop (𝓝 (f x))) :
    ennDensityTsallisDiv μ r f q ≤
      Filter.liminf (fun k ↦ ennDensityTsallisDiv μ r (g k) q) atTop := by
  classical
  set L : ℝ≥0∞ := Filter.liminf (fun k ↦ ennDensityTsallisDiv μ r (g k) q) atTop
  let f₀ : Ω → ℝ := hf_meas.mk f
  let g₀ : ℕ → Ω → ℝ := fun k ↦ (hg_meas k).mk (g k)
  have hgood : ∀ᵐ x ∂μ, 0 ≤ q x ∧ 0 ≤ f x ∧ f x = f₀ x ∧
      (∀ k, 0 ≤ g k x ∧ g k x = g₀ k x) ∧ Tendsto (fun k ↦ g k x) atTop (𝓝 (f x)) := by
    have hall : ∀ᵐ x ∂μ, ∀ k, 0 ≤ g k x ∧ g k x = g₀ k x :=
      ae_all_iff.mpr fun k ↦ (hg_nn k).and (hg_meas k).ae_eq_mk
    filter_upwards [hq, hf_nn, hf_meas.ae_eq_mk, hall, hae] with x hqx hfx hfeq hgk hlim
    exact ⟨hqx, hfx, hfeq, hgk, hlim⟩
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  have hgood_notMem : ∀ x ∉ N, 0 ≤ q x ∧ 0 ≤ f x ∧ f x = f₀ x ∧
      (∀ k, 0 ≤ g k x ∧ g k x = g₀ k x) ∧ Tendsto (fun k ↦ g k x) atTop (𝓝 (f x)) := by
    intro x hxN; by_contra hnot; exact hxN (hN_sub hnot)
  rw [ennDensityTsallisDiv_def, MeasureTheory.lintegral_def]
  refine iSup_le fun s ↦ iSup_le fun hs_le ↦ ?_
  let R : Finset ℝ≥0∞ := s.range.filter (· ≠ 0)
  have hs_sum : s.lintegral μ = ∑ c ∈ R, c * μ (s ⁻¹' {c}) := by
    rw [SimpleFunc.lintegral]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot ↦ ?_
    have hc0 : c = 0 := by simpa [R, hc] using hnot
    simp [hc0]
  let cLo : ℝ≥0∞ → ℕ → ℝ := fun c n ↦
    if c = ⊤ then (n : ℝ) + 1 else (1 - 1 / ((n : ℝ) + 2)) * c.toReal
  let cHi : ℝ≥0∞ → ℕ → ℝ := fun c n ↦
    if c = ⊤ then (n : ℝ) + 2 else c.toReal
  have hc_step : ∀ n : ℕ, ∑ c ∈ R, ENNReal.ofReal (cLo c n) * μ (s ⁻¹' {c}) ≤ L := fun n ↦
    simpleFunc_approx_le_liminf (cHi := fun c ↦ cHi c n) hr hN_meas hN_zero hf_meas.measurable_mk
      (fun k ↦ (hg_meas k).measurable_mk) hgood_notMem s hs_le
      (fun c hc ↦ by
        have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
        dsimp [cLo]; split_ifs with htop
        · positivity
        · have hcr : 0 < c.toReal := ENNReal.toReal_pos hc0 htop
          have h1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          exact mul_pos (by linarith) hcr)
      (fun c hc ↦ by
        have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
        dsimp [cLo, cHi]; split_ifs with htop
        · linarith
        · have hcr : 0 < c.toReal := ENNReal.toReal_pos hc0 htop
          have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          nlinarith)
      (fun c _ ↦ by
        dsimp [cHi]; split_ifs with htop
        · simp [htop]
        · rw [ENNReal.ofReal_toReal htop])
  have hlim_n : Tendsto (fun n ↦ ∑ c ∈ R, ENNReal.ofReal (cLo c n) * μ (s ⁻¹' {c})) atTop
      (𝓝 (∑ c ∈ R, c * μ (s ⁻¹' {c}))) := by
    refine tendsto_finset_sum_ennreal R fun c hc ↦ ?_
    have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
    have hcoeff : Tendsto (fun n ↦ ENNReal.ofReal (cLo c n)) atTop (𝓝 c) := by
      dsimp [cLo]; split_ifs with htop
      · rw [htop]
        exact ENNReal.tendsto_ofReal_atTop.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      · have h1 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * c.toReal) atTop
            (𝓝 ((1 - 0) * c.toReal)) :=
          (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul tendsto_const_nhds
        rw [sub_zero, one_mul] at h1
        have h2 := (ENNReal.continuous_ofReal.tendsto c.toReal).comp h1
        rwa [ENNReal.ofReal_toReal htop] at h2
    exact ENNReal.Tendsto.mul_const hcoeff (Or.inl hc0)
  rw [hs_sum]
  exact le_of_tendsto hlim_n (Eventually.of_forall hc_step)

/-- **$L^1$ sequential Fatou lower semicontinuity of extended Tsallis relative entropy**:
for $r > 0$, $q \ge 0$ a.e., and any sequence $f_n \to f$ in $L^1(\mu)$ with $f_n \ge 0$ a.e.,
$\widetilde{D}_r(f \Vert q) \le \liminf_{n \to \infty} \widetilde{D}_r(f_n \Vert q)$. -/
theorem ennDensityTsallisDiv_le_liminf_of_tendsto_L1 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r : ℝ} (hr : 0 < r) {q : Ω → ℝ} (hq : ∀ᵐ x ∂μ, 0 ≤ q x)
    {fSeq : ℕ → MeasureTheory.Lp ℝ 1 μ} {f : MeasureTheory.Lp ℝ 1 μ}
    (hlim : Tendsto fSeq atTop (𝓝 f)) (hnn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ fSeq n x) :
    ennDensityTsallisDiv μ r f q ≤
      Filter.liminf (fun n ↦ ennDensityTsallisDiv μ r (fSeq n) q) atTop := by
  set L : ℝ≥0∞ := Filter.liminf (fun n ↦ ennDensityTsallisDiv μ r (fSeq n) q) atTop
  rcases eq_or_ne L ⊤ with htop | hne_top
  · rw [htop]; exact le_top
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop,
      ennDensityTsallisDiv μ r (fSeq n) q < L + ((k : ℝ≥0∞) + 1)⁻¹ := by
    intro k
    refine Filter.frequently_lt_of_liminf_lt (f := atTop)
      (u := fun n ↦ ennDensityTsallisDiv μ r (fSeq n) q)
      (b := L + ((k : ℝ≥0∞) + 1)⁻¹) (h := ?_)
    have hpos : (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ := by
      refine ENNReal.inv_pos.mpr ?_
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩
    exact ENNReal.lt_add_right hne_top hpos.ne'
  have hex_step : ∀ k N : ℕ, ∃ n > N,
      ennDensityTsallisDiv μ r (fSeq n) q < L + ((k : ℝ≥0∞) + 1)⁻¹ := by
    intro k N
    obtain ⟨n, hnN, hnlt⟩ := (Filter.frequently_atTop.mp (hfreq k)) (N + 1)
    exact ⟨n, Nat.lt_of_succ_le hnN, hnlt⟩
  let φ : ℕ → ℕ := Nat.rec (hex_step 0 0).choose
    (fun k prev ↦ (hex_step (k + 1) prev).choose)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (hex_step (k + 1) (φ k)).choose_spec.1
  have hφ_lt : ∀ k : ℕ,
      ennDensityTsallisDiv μ r (fSeq (φ k)) q < L + ((k : ℝ≥0∞) + 1)⁻¹ := by
    intro k
    cases k with
    | zero => exact (hex_step 0 0).choose_spec.2
    | succ k => exact (hex_step (k + 1) (φ k)).choose_spec.2
  have hlim_φ : Tendsto (fun k ↦ fSeq (φ k)) atTop (𝓝 f) :=
    hlim.comp hφ_mono.tendsto_atTop
  have htim : TendstoInMeasure μ (fun k ↦ (fSeq (φ k) : Ω → ℝ)) atTop (f : Ω → ℝ) :=
    MeasureTheory.tendstoInMeasure_of_tendsto_Lp hlim_φ
  obtain ⟨ψ, hψ_mono, hae⟩ := htim.exists_seq_tendsto_ae
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := by
    filter_upwards [hae, ae_all_iff.mpr fun j ↦ hnn (φ (ψ j))] with x hx hnnx
    exact ge_of_tendsto hx (Eventually.of_forall hnnx)
  have hfatou := lintegral_tsallisBregman_le_liminf_of_ae_tendsto hr hq
    (Lp.aestronglyMeasurable f).aemeasurable
    (fun j ↦ (Lp.aestronglyMeasurable (fSeq (φ (ψ j)))).aemeasurable)
    hf_nn (fun j ↦ hnn (φ (ψ j))) hae
  have hsub_le : Filter.liminf (fun j ↦ ennDensityTsallisDiv μ r (fSeq (φ (ψ j))) q) atTop ≤ L := by
    have hupper : ∀ m : ℕ,
        Filter.liminf (fun j ↦ ennDensityTsallisDiv μ r (fSeq (φ (ψ j))) q) atTop ≤
          L + ((m : ℝ≥0∞) + 1)⁻¹ := by
      intro m
      refine Filter.liminf_le_of_frequently_le' ?_
      refine (eventually_atTop.mpr ⟨m, fun j hj ↦ ?_⟩).frequently
      have hψj : m ≤ ψ j := hj.trans (hψ_mono.id_le j)
      have h1 : ennDensityTsallisDiv μ r (fSeq (φ (ψ j))) q ≤
          L + ((ψ j : ℝ≥0∞) + 1)⁻¹ := (hφ_lt (ψ j)).le
      have h2 : ((ψ j : ℝ≥0∞) + 1)⁻¹ ≤ ((m : ℝ≥0∞) + 1)⁻¹ := by
        gcongr
      exact h1.trans (add_le_add le_rfl h2)
    have htend : Tendsto (fun m : ℕ ↦ L + ((m : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (L + 0)) := by
      refine tendsto_const_nhds.add ?_
      have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
    rw [add_zero] at htend
    exact ge_of_tendsto htend (Eventually.of_forall hupper)
  exact hfatou.trans hsub_le

/-- **$L^1$ lower semicontinuity of extended Tsallis relative entropy on the simplex**:
for $r > 0$ and $q \ge 0$ a.e., $f \mapsto \widetilde{D}_r(f \Vert q)$ is lower semicontinuous on
`probDensitySimplex μ`. -/
theorem lowerSemicontinuousOn_ennDensityTsallisDiv {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r : ℝ} (hr : 0 < r) {q : Ω → ℝ} (hq : ∀ᵐ x ∂μ, 0 ≤ q x) :
    LowerSemicontinuousOn
      (fun f : MeasureTheory.Lp ℝ 1 μ ↦ ennDensityTsallisDiv μ r f q)
      (probDensitySimplex μ) := by
  rw [lowerSemicontinuousOn_iff_frequently]
  intro f _ y hfreq
  have hseq : ∀ n : ℕ, ∃ g : MeasureTheory.Lp ℝ 1 μ,
      g ∈ probDensitySimplex μ ∧ dist g f < 1 / ((n : ℝ) + 1) ∧
        ennDensityTsallisDiv μ r g q ≤ y := by
    intro n
    have hball : Metric.ball f (1 / ((n : ℝ) + 1)) ∈ 𝓝[probDensitySimplex μ] f :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds f (by positivity))
    have hmem : {g | g ∈ probDensitySimplex μ ∧ dist g f < 1 / ((n : ℝ) + 1)} ∈
        𝓝[probDensitySimplex μ] f :=
      Filter.inter_mem self_mem_nhdsWithin hball
    obtain ⟨g, hg_le, hg_mem, hg_dist⟩ := (hfreq.and_eventually hmem).exists
    exact ⟨g, hg_mem, hg_dist, hg_le⟩
  choose fSeq hfSeq_mem hfSeq_dist hfSeq_le using hseq
  have hlim : Tendsto fSeq atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hfSeq_dist n).trans ?_⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
  have hfatou := ennDensityTsallisDiv_le_liminf_of_tendsto_L1 hr hq hlim
    (fun n ↦ (hfSeq_mem n).1)
  have hliminf_le : Filter.liminf (fun n ↦ ennDensityTsallisDiv μ r (fSeq n) q) atTop ≤ y :=
    Filter.liminf_le_of_frequently_le' (Eventually.of_forall hfSeq_le).frequently
  exact hfatou.trans hliminf_le

private lemma measurable_uncurry_tsallisBregmanIntegrand (r : ℝ) :
    Measurable (Function.uncurry (tsallisBregmanIntegrand r)) := by
  have hq0 : MeasurableSet {w : ℝ × ℝ | w.2 = 0} :=
    measurable_snd (measurableSet_singleton 0)
  have hp0 : MeasurableSet {w : ℝ × ℝ | w.1 = 0} :=
    measurable_fst (measurableSet_singleton 0)
  have hinner : Measurable (fun w : ℝ × ℝ ↦
      ENNReal.ofReal (w.2 * (tsallisGen r (w.1 / w.2) - (w.1 / w.2 - 1)))) := by
    have hdiv : Measurable (fun w : ℝ × ℝ ↦ w.1 / w.2) := measurable_fst.div measurable_snd
    exact ENNReal.measurable_ofReal.comp
      (measurable_snd.mul (((measurable_tsallisGen r).comp hdiv).sub (hdiv.sub measurable_const)))
  have hzero_branch : Measurable (fun w : ℝ × ℝ ↦ if w.1 = 0 then (0 : ℝ≥0∞) else ⊤) :=
    Measurable.ite hp0 measurable_const measurable_const
  have heq : Function.uncurry (tsallisBregmanIntegrand r) =
      fun w : ℝ × ℝ ↦ if w.2 = 0 then (if w.1 = 0 then 0 else ⊤) else
        ENNReal.ofReal (w.2 * (tsallisGen r (w.1 / w.2) - (w.1 / w.2 - 1))) := by
    ext ⟨p_x, q_x⟩; exact tsallisBregmanIntegrand_def r p_x q_x
  rw [heq]
  exact Measurable.ite hq0 hzero_branch hinner

/-- **Closedness of Tsallis divergence sublevel sets in $L^1(\mu)$**:
for $r > 0$, $q \in \mathcal{D}(\mu)$, and any sequence $f_n \to f$ in $L^1(\mu)$ with
$f_n \in \mathcal{D}(\mu)$, $f_n \ll_\mu q$, $f_n \ln_r(f_n / q) \in L^1(\mu)$, and
$D_r(f_n \Vert q) \le C$, the limit satisfies $f \in \mathcal{D}(\mu)$, $f \ll_\mu q$,
$f \ln_r(f / q) \in L^1(\mu)$, and $D_r(f \Vert q) \le C$. -/
theorem isDensityAC_and_densityTsallisDiv_le_liminf_of_tendsto_L1 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r C : ℝ} (hr : 0 < r) {q : Ω → ℝ} (hq : IsProbDensity μ q)
    {fSeq : ℕ → MeasureTheory.Lp ℝ 1 μ} {f : MeasureTheory.Lp ℝ 1 μ}
    (hmem : ∀ n, fSeq n ∈ probDensitySimplex μ)
    (hac : ∀ n, IsDensityAC μ (fSeq n) q)
    (hint : ∀ n, Integrable (fun x ↦ (fSeq n x : ℝ) * tsallisLog r (fSeq n x / q x)) μ)
    (hC : ∀ n, densityTsallisDiv μ r (fSeq n) q ≤ C)
    (hlim : Tendsto fSeq atTop (𝓝 f)) :
    f ∈ probDensitySimplex μ ∧ IsDensityAC μ f q ∧
      Integrable (fun x ↦ (f x : ℝ) * tsallisLog r (f x / q x)) μ ∧
      densityTsallisDiv μ r f q ≤ C := by
  have hf_mem : f ∈ probDensitySimplex μ :=
    (isClosed_probDensitySimplex μ).mem_of_tendsto hlim (Eventually.of_forall hmem)
  have hf_prob : IsProbDensity μ f := isProbDensity_of_mem_probDensitySimplex hf_mem
  have hC_nn : 0 ≤ C :=
    (densityTsallisDiv_nonneg hr (isProbDensity_of_mem_probDensitySimplex (hmem 0)) hq
      (hac 0) (hint 0)).trans (hC 0)
  have henn_le : ∀ n, ennDensityTsallisDiv μ r (fSeq n) q ≤ ENNReal.ofReal C := fun n ↦ by
    rw [ennDensityTsallisDiv_eq_ofReal_densityTsallisDiv hr
      (isProbDensity_of_mem_probDensitySimplex (hmem n)) hq (hac n) (hint n)]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have henn_f : ennDensityTsallisDiv μ r f q ≤ ENNReal.ofReal C := by
    have hfatou := ennDensityTsallisDiv_le_liminf_of_tendsto_L1 hr hq.ae_nonneg hlim
      (fun n ↦ (hmem n).1)
    exact hfatou.trans
      (Filter.liminf_le_of_frequently_le' (Eventually.of_forall henn_le).frequently)
  have henn_ne_top : ennDensityTsallisDiv μ r f q ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top henn_f
  have hmeas_breg : AEMeasurable (fun x ↦ tsallisBregmanIntegrand r (f x) (q x)) μ :=
    (measurable_uncurry_tsallisBregmanIntegrand r).comp_aemeasurable
      (hf_prob.aemeasurable.prodMk hq.aemeasurable)
  have hae_fin : ∀ᵐ x ∂μ, tsallisBregmanIntegrand r (f x) (q x) < ⊤ :=
    MeasureTheory.ae_lt_top' hmeas_breg henn_ne_top
  have hf_ac : IsDensityAC μ f q := by
    filter_upwards [hae_fin] with x hx hqx
    by_contra hfx
    rw [tsallisBregmanIntegrand_def, ite_eq_left_iff.mpr (fun h ↦ absurd hqx h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hfx)] at hx
    exact lt_irrefl ⊤ hx
  let g : Ω → ℝ := fun x ↦ q x * (tsallisGen r (f x / q x) - (f x / q x - 1))
  have hg_meas : AEStronglyMeasurable g μ := by
    have hdiv : AEMeasurable (fun x ↦ f x / q x) μ := hf_prob.aemeasurable.div hq.aemeasurable
    exact (hq.aemeasurable.mul
      (((measurable_tsallisGen r).comp_aemeasurable hdiv).sub
        (hdiv.sub aemeasurable_const))).aestronglyMeasurable
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x := by
    filter_upwards [hf_prob.ae_nonneg, hq.ae_nonneg] with x hfx hqx
    exact mul_nonneg hqx (tsallisGen_sub_sub_one_nonneg hr (div_nonneg hfx hqx))
  have hg_enorm : (fun x ↦ ‖g x‖ₑ) =ᵐ[μ] fun x ↦ tsallisBregmanIntegrand r (f x) (q x) := by
    filter_upwards [hg_nn, hf_ac] with x hgx hacx
    rw [Real.eNorm_eq_ofReal hgx, tsallisBregmanIntegrand_def]
    by_cases hq0 : q x = 0
    · simp [hq0, hacx hq0, g]
    · simp [hq0, g]
  have hg_int : Integrable g μ := by
    refine ⟨hg_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr_ae hg_enorm]
    exact lt_of_le_of_lt henn_f ENNReal.ofReal_lt_top
  have hf_int : Integrable (fun x ↦ (f x : ℝ) * tsallisLog r (f x / q x)) μ := by
    have hae : (fun x ↦ (f x : ℝ) * tsallisLog r (f x / q x)) =ᵐ[μ]
        fun x ↦ g x + f x - q x := by
      filter_upwards [tsallisGen_sub_mul_ae_eq_local (r := r) hf_ac] with x hx
      dsimp only [g]
      linarith
    exact ((hg_int.add hf_prob.integrable).sub hq.integrable).congr hae.symm
  have hdiv_le : densityTsallisDiv μ r f q ≤ C := by
    rw [ennDensityTsallisDiv_eq_ofReal_densityTsallisDiv hr hf_prob hq hf_ac hf_int] at henn_f
    exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp henn_f
  exact ⟨hf_mem, hf_ac, hf_int, hdiv_le⟩

end LowerSemicontinuity

end InformationTheory
