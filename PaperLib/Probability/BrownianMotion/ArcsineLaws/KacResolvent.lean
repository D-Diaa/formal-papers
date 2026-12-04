module

public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# One-Dimensional Brownian Resolvent Kernel and Kac Perturbation Identity

Develops the deterministic analytic tools underlying Mark Kac's resolvent contraction proof of
Lévy's first arcsine law for one-dimensional Brownian motion:

1. **Exponential integrals and the 1D Brownian resolvent kernel**: elementary exponential
   integrals on half-lines and bounded intervals, normalization of the unit-rate Laplace kernel
   `(√2)⁻¹ exp (-√2 |x - y|)`, and the explicit Laplace transform of the centered 1D Gaussian heat
   kernel,
   `∫_{0}^{∞} exp (-lam * s) * gaussianPDFReal 0 s.toNNReal z ds =`
   `(√(2 * lam))⁻¹ * exp (-√(2 * lam) * |z|)`.
2. **Deterministic Kac perturbation identity**: for every bounded nonnegative Borel measurable
   potential `f : ℝ → ℝ`, a Fubini-and-power-series identity yields
   `1 - exp (-∫_{0}^{t} f) = ∫_{0}^{t} f(s) exp (-∫_{s}^{t} f) ds` and its Laplace-averaged
   Feynman--Kac resolvent form.

## Main declarations

* `ProbabilityTheory.integrableOn_exp_neg_mul_Ioi`
* `ProbabilityTheory.integral_Ioi_exp_neg_mul`
* `ProbabilityTheory.integral_Ioc_exp_mul`
* `ProbabilityTheory.integrable_exp_neg_mul_abs`
* `ProbabilityTheory.integral_resolventKernel_eq_one`
* `ProbabilityTheory.integrableOn_exp_mul_gaussianPDFReal`
* `ProbabilityTheory.integral_exp_mul_gaussianPDFReal`
* `ProbabilityTheory.one_sub_exp_neg_integral_Ioc`
* `ProbabilityTheory.one_sub_kacPathIntegral`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Exponential Integrals and the 1D Brownian Resolvent Kernel -/

section ResolventKernel

private lemma hasDerivAt_neg_inv_mul_exp (c x : ℝ) (hc : c ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -c⁻¹ * Real.exp (-c * t)) (Real.exp (-c * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := by
    simpa using (hasDerivAt_id x).const_mul (-c)
  convert h1.exp.const_mul (-c⁻¹) using 1
  field_simp [hc]

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) := by
  simpa [Function.comp_def, neg_mul] using
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))

/-- The decaying exponential `t ↦ exp (-c * t)` is Lebesgue integrable on `(a, ∞)` whenever
`0 < c`. -/
theorem integrableOn_exp_neg_mul_Ioi (a : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Ioi a) volume :=
  integrableOn_Ioi_deriv_of_nonneg' (a := a) (fun t _ ↦ hasDerivAt_neg_inv_mul_exp c t hc.ne')
    (fun _ _ ↦ (Real.exp_pos _).le)
    (by simpa using (tendsto_exp_neg_mul_atTop hc).const_mul (-c⁻¹))

/-- Half-line integral of a decaying exponential:
`∫ t in Ioi a, exp (-c * t) = c⁻¹ * exp (-c * a)` for every `a : ℝ` and `0 < c`. -/
theorem integral_Ioi_exp_neg_mul (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi a, Real.exp (-c * t) = c⁻¹ * Real.exp (-c * a) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := a)
    (fun t _ ↦ hasDerivAt_neg_inv_mul_exp c t hc.ne')
    (fun _ _ ↦ (Real.exp_pos _).le)
    (by simpa using (tendsto_exp_neg_mul_atTop hc).const_mul (-c⁻¹))
  simpa only [zero_sub, neg_mul, neg_neg] using h

/-- Integral of `y ↦ exp (c * y)` over `(0, x]` for `0 ≤ x` and `c ≠ 0`. -/
theorem integral_Ioc_exp_mul {x c : ℝ} (hx : 0 ≤ x) (hc : c ≠ 0) :
    ∫ y in Ioc (0 : ℝ) x, Real.exp (c * y) = (Real.exp (c * x) - 1) / c := by
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun t : ℝ ↦ Real.exp (c * t) / c) (Real.exp (c * y)) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c y := by
      simpa using (hasDerivAt_id y).const_mul c
    convert h1.exp.div_const c using 1
    field_simp [hc]
  rw [← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (c * y)).intervalIntegrable 0 x)]
  simp only [mul_zero, Real.exp_zero, sub_div]

/-- The shifted Laplace kernel `y ↦ exp (-c * |x - y|)` is Lebesgue integrable on `ℝ` whenever
`0 < c`. -/
theorem integrable_exp_neg_mul_abs (x : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ Real.exp (-c * |x - y|)) volume := by
  let g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun z : ℝ ↦ Real.exp (-c * z))
  have hg : Integrable g volume :=
    (integrableOn_exp_neg_mul_Ioi 0 hc).integrable_indicator measurableSet_Ioi
  have hae : (fun z : ℝ ↦ g z + g (-z)) =ᵐ[volume] fun z : ℝ ↦ Real.exp (-c * |z|) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with z hz
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have h1 : z ∉ Ioi (0 : ℝ) := not_lt.mpr hlt.le
      have h2 : -z ∈ Ioi (0 : ℝ) := neg_pos.mpr hlt
      simp only [g, indicator_of_notMem h1, indicator_of_mem h2, zero_add, abs_of_neg hlt]
    · have h1 : z ∈ Ioi (0 : ℝ) := hgt
      have h2 : -z ∉ Ioi (0 : ℝ) := by simp [mem_Ioi]; linarith
      simp only [g, indicator_of_mem h1, indicator_of_notMem h2, add_zero, abs_of_pos hgt]
  exact ((hg.add hg.comp_neg).congr hae).comp_sub_left x

/-- Normalization of the unit-rate one-dimensional Brownian resolvent kernel:
`∫ y, (√2)⁻¹ * exp (-√2 * |x - y|) = 1` for every `x : ℝ`. -/
theorem integral_resolventKernel_eq_one (x : ℝ) :
    ∫ y : ℝ, (Real.sqrt 2)⁻¹ * Real.exp (-Real.sqrt 2 * |x - y|) = 1 := by
  have ha : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun z : ℝ ↦ Real.exp (-Real.sqrt 2 * z))
  have hg : Integrable g volume :=
    (integrableOn_exp_neg_mul_Ioi 0 ha).integrable_indicator measurableSet_Ioi
  have hae : (fun z : ℝ ↦ g z + g (-z)) =ᵐ[volume] fun z : ℝ ↦ Real.exp (-Real.sqrt 2 * |z|) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with z hz
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have h1 : z ∉ Ioi (0 : ℝ) := not_lt.mpr hlt.le
      have h2 : -z ∈ Ioi (0 : ℝ) := neg_pos.mpr hlt
      simp only [g, indicator_of_notMem h1, indicator_of_mem h2, zero_add, abs_of_neg hlt]
    · have h1 : z ∈ Ioi (0 : ℝ) := hgt
      have h2 : -z ∉ Ioi (0 : ℝ) := by simp [mem_Ioi]; linarith
      simp only [g, indicator_of_mem h1, indicator_of_notMem h2, add_zero, abs_of_pos hgt]
  rw [integral_const_mul, integral_sub_left_eq_self (fun z : ℝ ↦ Real.exp (-Real.sqrt 2 * |z|))
    volume x, ← integral_congr_ae hae, integral_add hg hg.comp_neg, integral_neg_eq_self g volume,
    integral_indicator measurableSet_Ioi, integral_Ioi_exp_neg_mul 0 ha]
  simp only [mul_zero, Real.exp_zero, mul_one]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  field_simp [ha.ne']
  linarith

private lemma integral_Ioi_exp_neg_sq_sub_inv_sq {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2) =
      Real.sqrt Real.pi / (2 * a) * Real.exp (-2 * a * b) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      mul_zero, Real.exp_zero, mul_one]
    have h := integral_gaussian_Ioi (a ^ 2)
    rw [Real.sqrt_div Real.pi_nonneg, Real.sqrt_sq ha.le, div_div, mul_comm a 2] at h
    simpa [neg_mul] using h
  let h : ℝ → ℝ := fun u ↦ Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2)
  have h_eq : ∀ u : ℝ, u ≠ 0 →
      h u = Real.exp (-2 * a * b) * Real.exp (-(a * u - b / u) ^ 2) := fun u hu ↦ by
    simp only [h, ← Real.exp_add]; congr 1; field_simp [hu]; ring
  have hh_int : IntegrableOn h (Ioi (0 : ℝ)) volume := by
    refine Integrable.mono' (g := fun u : ℝ ↦ Real.exp (-(a ^ 2) * u ^ 2))
      (integrable_exp_neg_mul_sq (sq_pos_of_pos ha)).integrableOn
      ((by fun_prop : Measurable h).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    dsimp only [h]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hnonneg : 0 ≤ b ^ 2 / u ^ 2 := by positivity
    exact Real.exp_le_exp.mpr (by linarith)
  have hinv_int : IntegrableOn (fun u : ℝ ↦ (b / (a * u ^ 2)) * h u) (Ioi (0 : ℝ)) volume := by
    refine Integrable.mono' (g := fun u : ℝ ↦ (a * b)⁻¹ * Real.exp (-(a ^ 2) * u ^ 2))
      ((integrable_exp_neg_mul_sq (sq_pos_of_pos ha)).const_mul _).integrableOn
      ((by fun_prop : Measurable fun u : ℝ ↦ (b / (a * u ^ 2)) * h u).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    dsimp only [h]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hbound : (b ^ 2 / u ^ 2) * Real.exp (-(b ^ 2 / u ^ 2)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).mpr
        (le_trans (by linarith) (Real.add_one_le_exp (b ^ 2 / u ^ 2)))
    have hsplit : (b / (a * u ^ 2)) * Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2) =
        (a * b)⁻¹ * ((b ^ 2 / u ^ 2) * Real.exp (-(b ^ 2 / u ^ 2))) *
          Real.exp (-(a ^ 2) * u ^ 2) := by
      rw [sub_eq_add_neg, Real.exp_add]
      field_simp [ha.ne', hb_pos.ne', hu'.ne']
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (a * b)⁻¹)
    rw [mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hsym : ∫ u in Ioi (0 : ℝ), (b / (a * u ^ 2)) * h u = ∫ u in Ioi (0 : ℝ), h u := by
    let ψ : ℝ → ℝ := fun u ↦ b / (a * u)
    have hψ_img : ψ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext v; simp only [mem_image, mem_Ioi, ψ]
      refine ⟨fun ⟨_, hu, hv⟩ ↦ hv ▸ by positivity, fun hv ↦ ⟨b / (a * v), by positivity, ?_⟩⟩
      field_simp [ha.ne', hb_pos.ne', hv.ne']
    have hψ_inj : InjOn ψ (Ioi (0 : ℝ)) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      have hu₁' : 0 < u₁ := hu₁; have hu₂' : 0 < u₂ := hu₂
      simp only [ψ] at heq; field_simp [ha.ne', hu₁'.ne', hu₂'.ne'] at heq; nlinarith
    have hψ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (-b / (a * u ^ 2)) (Ioi 0) u := by
      intro u hu
      have hu' : 0 < u := hu
      have hd : HasDerivAt (fun t : ℝ ↦ (b / a) * t⁻¹) (-b / (a * u ^ 2)) u := by
        convert (hasDerivAt_inv hu'.ne').const_mul (b / a) using 1
        field_simp [ha.ne', hu'.ne']
      have h1 : ψ = fun t : ℝ ↦ (b / a) * t⁻¹ := funext fun t ↦ by
        simp only [ψ]; field_simp [ha.ne']
      exact (h1 ▸ hd).hasDerivWithinAt
    have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ_deriv hψ_inj h
    rw [hψ_img] at hsub
    rw [hsub]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu' : 0 < u := hu
    have hhψ : h (ψ u) = h u := by
      simp only [h, ψ]; congr 1; field_simp [ha.ne', hb_pos.ne', hu'.ne']; ring
    rw [smul_eq_mul, neg_div, abs_neg, abs_of_pos (by positivity), hhψ]
  have hgauss : ∫ u in Ioi (0 : ℝ), (a + b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2) =
      Real.sqrt Real.pi := by
    let φ : ℝ → ℝ := fun u ↦ a * u - b / u
    have hφ_img : φ '' Ioi (0 : ℝ) = univ := by
      refine eq_univ_of_forall fun v ↦ ?_
      set r : ℝ := Real.sqrt (v ^ 2 + 4 * a * b)
      have hdisc : 0 < v ^ 2 + 4 * a * b := by positivity
      have hr2 : r ^ 2 = v ^ 2 + 4 * a * b := Real.sq_sqrt hdisc.le
      have hsq_gt : |v| < r := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg v) (by nlinarith)
      have hnum : 0 < v + r := by linarith [neg_abs_le v]
      refine ⟨(v + r) / (2 * a), mem_Ioi.mpr (by positivity), ?_⟩
      simp only [φ]
      field_simp [ha.ne', hnum.ne']
      nlinarith [hr2]
    have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := StrictMonoOn.injOn fun u₁ hu₁ u₂ hu₂ hlt ↦ by
      have h1 : a * u₁ < a * u₂ := mul_lt_mul_of_pos_left hlt ha
      have h2 : b / u₂ < b / u₁ := div_lt_div_of_pos_left hb_pos hu₁ hlt
      simp only [φ]; linarith
    have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (a + b / u ^ 2) (Ioi 0) u := by
      intro u hu
      have hu' : 0 < u := hu
      have hd1 : HasDerivAt (fun t : ℝ ↦ a * t) a u := by
        simpa using (hasDerivAt_id u).const_mul a
      have hd2 : HasDerivAt (fun t : ℝ ↦ b / t) (-b / u ^ 2) u := by
        convert (hasDerivAt_inv hu'.ne').const_mul b using 1
        · ext t; simp [div_eq_mul_inv]
        · ring
      convert (hd1.sub hd2).hasDerivWithinAt using 1; ring
    have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
      (fun v : ℝ ↦ Real.exp (-v ^ 2))
    rw [hφ_img, Measure.restrict_univ, show ∫ v : ℝ, Real.exp (-v ^ 2) = Real.sqrt Real.pi from by
      simpa using integral_gaussian (1 : ℝ)] at hsub
    rw [hsub]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu' : 0 < u := hu
    rw [smul_eq_mul, abs_of_pos (by positivity)]
  have hsum : 2 * a * ∫ u in Ioi (0 : ℝ), h u = Real.sqrt Real.pi * Real.exp (-2 * a * b) := by
    have hcomb : 2 * a * ∫ u in Ioi (0 : ℝ), h u =
        ∫ u in Ioi (0 : ℝ), (a + b / u ^ 2) * h u := by
      have h1 : 2 * a * (∫ u in Ioi (0 : ℝ), h u) =
          a * ((∫ u in Ioi (0 : ℝ), h u) + (∫ u in Ioi (0 : ℝ), (b / (a * u ^ 2)) * h u)) := by
        rw [hsym]; ring
      rw [h1, ← integral_add hh_int hinv_int, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu' : 0 < u := hu
      field_simp [ha.ne', hu'.ne']
    rw [hcomb]
    have hrew : ∫ u in Ioi (0 : ℝ), (a + b / u ^ 2) * h u =
        Real.exp (-2 * a * b) *
          ∫ u in Ioi (0 : ℝ), (a + b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [h_eq u (ne_of_gt hu)]; ring
    rw [hrew, hgauss, mul_comm]
  have h2a : (2 : ℝ) * a ≠ 0 := by positivity
  calc ∫ u in Ioi (0 : ℝ), h u
      = (2 * a * ∫ u in Ioi (0 : ℝ), h u) / (2 * a) := by field_simp [h2a]
    _ = Real.sqrt Real.pi / (2 * a) * Real.exp (-2 * a * b) := by rw [hsum]; ring

/-- Integrability of the exponentially damped one-dimensional Gaussian heat kernel
`s ↦ exp (-lam * s) * gaussianPDFReal 0 s.toNNReal z` on `(0, ∞)` for every `lam > 0` and
`z : ℝ`. -/
theorem integrableOn_exp_mul_gaussianPDFReal {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * gaussianPDFReal 0 s.toNNReal z)
      (Ioi (0 : ℝ)) volume := by
  have himg : (fun u : ℝ ↦ u ^ (2 : ℝ)) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s; simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨u, hu, hs⟩ ↦ hs ▸ Real.rpow_pos_of_pos hu 2, fun hs ↦
      ⟨Real.sqrt s, Real.sqrt_pos.mpr hs, by rw [Real.rpow_two, Real.sq_sqrt hs.le]⟩⟩
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u hu ↦ (hasDerivAt_rpow_const (Or.inl (ne_of_gt (mem_Ioi.mp hu)))).hasDerivWithinAt)
    ((Real.rpow_left_injOn (two_ne_zero : (2 : ℝ) ≠ 0)).mono (Ioi_subset_Ici le_rfl))]
  have hmeas_g : Measurable (fun u : ℝ ↦
      |(2 : ℝ) * u ^ ((2 : ℝ) - 1)| •
        (Real.exp (-lam * u ^ (2 : ℝ)) * gaussianPDFReal 0 (u ^ (2 : ℝ)).toNNReal z)) := by
    have hg : Measurable (fun s : ℝ ↦ gaussianPDFReal 0 s.toNNReal z) :=
      measurable_uncurry_gaussianPDFReal.comp
        (measurable_const.prodMk (continuous_real_toNNReal.measurable.prodMk measurable_const))
    have hp : Measurable (fun u : ℝ ↦ u ^ (2 : ℝ)) := measurable_id.pow_const (2 : ℝ)
    exact (continuous_abs.measurable.comp (measurable_const.mul (measurable_id.pow_const _))).smul
      ((measurable_const.mul hp).exp.mul (hg.comp hp))
  refine Integrable.mono' (g := fun u : ℝ ↦
      (Real.sqrt 2 / Real.sqrt Real.pi) * Real.exp (-lam * u ^ 2))
    ((integrable_exp_neg_mul_sq hlam).const_mul _).integrableOn hmeas_g.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  have hpow : u ^ (2 : ℝ) = u ^ (2 : ℕ) := Real.rpow_two u
  have hpow1 : u ^ ((2 : ℝ) - 1) = u := by norm_num
  have hnn : (((u ^ (2 : ℕ)).toNNReal : ℝ≥0) : ℝ) = u ^ 2 := Real.coe_toNNReal _ (sq_nonneg u)
  rw [smul_eq_mul, hpow1, abs_of_pos (by positivity), gaussianPDFReal_def]
  dsimp only
  rw [hpow, hnn, sub_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hrad : Real.sqrt (2 * Real.pi * u ^ 2) = Real.sqrt 2 * Real.sqrt Real.pi * u := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hu'.le]
  rw [hrad]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hle1 : Real.exp (-z ^ 2 / (2 * u ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z)) (by positivity))
  have hrew : 2 * u * (Real.exp (-lam * u ^ 2) *
      ((Real.sqrt 2 * Real.sqrt Real.pi * u)⁻¹ * Real.exp (-z ^ 2 / (2 * u ^ 2)))) =
      (Real.sqrt 2 / Real.sqrt Real.pi) * Real.exp (-lam * u ^ 2) *
        Real.exp (-z ^ 2 / (2 * u ^ 2)) := by
    field_simp [hs2, hspi, hu'.ne']; rw [Real.sq_sqrt zero_le_two]
  rw [hrew]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 (by positivity :
    0 ≤ (Real.sqrt 2 / Real.sqrt Real.pi) * Real.exp (-lam * u ^ 2))

/-- **One-dimensional Brownian resolvent kernel**: for every `lam > 0` and `z : ℝ`, the Laplace
transform of the centered Gaussian heat kernel `gaussianPDFReal 0 s.toNNReal z` equals
`(√(2 * lam))⁻¹ * exp (-√(2 * lam) * |z|)`. -/
theorem integral_exp_mul_gaussianPDFReal {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * gaussianPDFReal 0 s.toNNReal z =
      (Real.sqrt (2 * lam))⁻¹ * Real.exp (-Real.sqrt (2 * lam) * |z|) := by
  rw [← integral_comp_rpow_Ioi_of_pos
    (g := fun s : ℝ ↦ Real.exp (-lam * s) * gaussianPDFReal 0 s.toNNReal z)
    (p := (2 : ℝ)) zero_lt_two]
  have hrew : ∫ u in Ioi (0 : ℝ),
        ((2 : ℝ) * u ^ ((2 : ℝ) - 1)) •
          (Real.exp (-lam * u ^ (2 : ℝ)) * gaussianPDFReal 0 (u ^ (2 : ℝ)).toNNReal z) =
      (Real.sqrt 2 / Real.sqrt Real.pi) *
        ∫ u in Ioi (0 : ℝ),
          Real.exp (-(Real.sqrt lam) ^ 2 * u ^ 2 - (|z| / Real.sqrt 2) ^ 2 / u ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu' : 0 < u := hu
    have hpow : u ^ (2 : ℝ) = u ^ (2 : ℕ) := Real.rpow_two u
    have hpow1 : u ^ ((2 : ℝ) - 1) = u := by norm_num
    have hnn : (((u ^ (2 : ℕ)).toNNReal : ℝ≥0) : ℝ) = u ^ 2 := Real.coe_toNNReal _ (sq_nonneg u)
    rw [smul_eq_mul, hpow1, gaussianPDFReal_def]
    dsimp only
    rw [hpow, hnn]
    simp only [sub_zero, Real.sq_sqrt hlam.le, div_pow, sq_abs, Real.sq_sqrt zero_le_two]
    have hrad : Real.sqrt (2 * Real.pi * u ^ 2) = Real.sqrt 2 * Real.sqrt Real.pi * u := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hu'.le]
    have hexp : Real.exp (-lam * u ^ 2) * Real.exp (-z ^ 2 / (2 * u ^ 2)) =
        Real.exp (-lam * u ^ 2 - z ^ 2 / 2 / u ^ 2) := by
      rw [← Real.exp_add]; congr 1; field_simp [hu'.ne']; ring
    rw [hrad]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    calc 2 * u * (Real.exp (-lam * u ^ 2) *
          ((Real.sqrt 2 * Real.sqrt Real.pi * u)⁻¹ * Real.exp (-z ^ 2 / (2 * u ^ 2))))
        = (2 / (Real.sqrt 2 * Real.sqrt Real.pi)) *
            (Real.exp (-lam * u ^ 2) * Real.exp (-z ^ 2 / (2 * u ^ 2))) := by
          field_simp [hs2, hspi, hu'.ne']
      _ = (Real.sqrt 2 / Real.sqrt Real.pi) *
            Real.exp (-lam * u ^ 2 - z ^ 2 / 2 / u ^ 2) := by
          rw [hexp]; congr 1; field_simp [hs2, hspi]; rw [Real.sq_sqrt zero_le_two]
  rw [hrew, integral_Ioi_exp_neg_sq_sub_inv_sq (Real.sqrt_pos.mpr hlam) (by positivity),
    ← mul_assoc]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hslam : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hprod : Real.sqrt (2 * lam) = Real.sqrt 2 * Real.sqrt lam := Real.sqrt_mul zero_le_two lam
  have hexp_arg : -2 * Real.sqrt lam * (|z| / Real.sqrt 2) = -Real.sqrt (2 * lam) * |z| := by
    rw [hprod]; field_simp [hs2]; rw [Real.sq_sqrt zero_le_two]; ring
  rw [hexp_arg, hprod]
  congr 1
  field_simp [hs2, hspi, hslam]
  rw [Real.sq_sqrt zero_le_two]

end ResolventKernel

/-! ### 2. Deterministic Perturbation Identity for Bounded Nonnegative Potentials -/

section PerturbationIdentity

private lemma integrableOn_of_bdd_Ioc {f : ℝ → ℝ} {a b C : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ s, 0 ≤ f s) (hf_le : ∀ s, f s ≤ C) :
    IntegrableOn f (Ioc a b) volume :=
  Integrable.mono' (g := fun _ : ℝ ↦ max 0 C) (integrableOn_const (by simp))
    hf_meas.aestronglyMeasurable (Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn s)]
      exact (hf_le s).trans (le_max_right 0 C))

private lemma mul_integral_Ioc_pow_eq {f : ℝ → ℝ} {C t : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ s, 0 ≤ f s) (hf_le : ∀ s, f s ≤ C) :
    ∀ n : ℕ, ∀ a ≤ t,
      ((n : ℝ) + 1) * ∫ s in Ioc a t, f s * (∫ u in Ioc s t, f u) ^ n =
        (∫ u in Ioc a t, f u) ^ (n + 1) := by
  let F : ℝ → ℝ := fun s ↦ ∫ u in Ioc s t, f u
  have hF_anti : Antitone F := fun x y hxy ↦
    setIntegral_mono_set (integrableOn_of_bdd_Ioc hf_meas hf_nn hf_le)
      (Eventually.of_forall hf_nn) (Eventually.of_forall (Ioc_subset_Ioc_left hxy))
  have hF_meas : Measurable F := hF_anti.measurable
  have hF_nn : ∀ s, 0 ≤ F s := fun s ↦ setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hf_nn u
  have hF_split : ∀ {a u : ℝ}, a ≤ u → u ≤ t → (∫ s in Ioc a u, f s) = F a - F u :=
    fun {a u} hau hut ↦ by
      have hadd : F a = (∫ s in Ioc a u, f s) + F u := by
        dsimp only [F]; rw [← Ioc_union_Ioc_eq_Ioc hau hut]
        exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (integrableOn_of_bdd_Ioc hf_meas hf_nn hf_le)
          (integrableOn_of_bdd_Ioc hf_meas hf_nn hf_le)
      linarith
  have hterm_int : ∀ (k : ℕ) (a : ℝ), IntegrableOn (fun s : ℝ ↦ f s * F s ^ k) (Ioc a t) volume :=
    fun k a ↦ by
      refine Integrable.mono' (g := fun _ : ℝ ↦ max 0 C * F a ^ k) (integrableOn_const (by simp))
        ((hf_meas.mul (hF_meas.pow_const k)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_nn s) (pow_nonneg (hF_nn s) k))]
      exact mul_le_mul ((hf_le s).trans (le_max_right 0 C))
        (pow_le_pow_left₀ (hF_nn s) (hF_anti hs.1.le) k) (pow_nonneg (hF_nn s) k) (le_max_left 0 C)
  intro n
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a hat
    have hstep : ∫ s in Ioc a t, f s * F s ^ (n + 1) =
        ((n : ℝ) + 1) * ∫ s in Ioc a t, ∫ u in Ioc s t, f s * (f u * F u ^ n) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      dsimp only [F]
      rw [← ih s hs.2, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by ring
    have hswap : (∫ s in Ioc a t, ∫ u in Ioc s t, f s * (f u * F u ^ n)) =
        ∫ u in Ioc a t, (∫ s in Ioc a u, f s) * (f u * F u ^ n) := by
      let μ := volume.restrict (Ioc a t)
      let g : ℝ × ℝ → ℝ := fun p ↦ if p.1 < p.2 then f p.1 * (f p.2 * F p.2 ^ n) else 0
      have hg_meas : Measurable g :=
        ((hf_meas.comp measurable_fst).mul
          ((hf_meas.comp measurable_snd).mul ((hF_meas.comp measurable_snd).pow_const n))).ite
          (measurableSet_lt (measurable_fst (α := ℝ) (β := ℝ)) measurable_snd) measurable_const
      have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
      have hg_int : Integrable g (μ.prod μ) := by
        refine Integrable.mono' (g := fun _ : ℝ × ℝ ↦ max 0 C * (max 0 C * F a ^ n))
          (integrable_const _) hg_meas.aestronglyMeasurable ?_
        have h1 : ∀ᵐ s ∂μ, s ∈ Ioc a t := ae_restrict_mem measurableSet_Ioc
        filter_upwards [(Measure.ae_prod_iff_ae_ae
          (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
            (h1.mono fun s hs ↦ h1.mono fun u hu ↦ ⟨hs, hu⟩)] with p hp
        dsimp only [g]
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (hf_nn p.1) (mul_nonneg (hf_nn p.2) (pow_nonneg (hF_nn p.2) n)))]
          exact mul_le_mul ((hf_le p.1).trans (le_max_right 0 C))
            (mul_le_mul ((hf_le p.2).trans (le_max_right 0 C))
              (pow_le_pow_left₀ (hF_nn p.2) (hF_anti hp.2.1.le) n)
              (pow_nonneg (hF_nn p.2) n) (le_max_left 0 C))
            (mul_nonneg (hf_nn p.2) (pow_nonneg (hF_nn p.2) n)) (le_max_left 0 C)
        · rw [norm_zero]; exact mul_nonneg (le_max_left 0 C)
            (mul_nonneg (le_max_left 0 C) (pow_nonneg (hF_nn a) n))
      have hlhs : (∫ s in Ioc a t, ∫ u in Ioc s t, f s * (f u * F u ^ n)) =
          ∫ s, ∫ u, g (s, u) ∂μ ∂μ := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [show (fun u : ℝ ↦ g (s, u)) = (Ioi s).indicator (fun u : ℝ ↦ f s * (f u * F u ^ n))
          from funext fun u ↦ by simp [g, Set.indicator], integral_indicator measurableSet_Ioi,
          Measure.restrict_restrict measurableSet_Ioi,
          show Ioi s ∩ Ioc a t = Ioc s t by
            ext u; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
            exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hs.1.trans h.1, h.2⟩⟩]
      have hrhs : (∫ u, ∫ s, g (s, u) ∂μ ∂μ) =
          ∫ u in Ioc a t, (∫ s in Ioc a u, f s) * (f u * F u ^ n) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        rw [show (fun s : ℝ ↦ g (s, u)) = (Iio u).indicator (fun s : ℝ ↦ f s * (f u * F u ^ n))
          from funext fun s ↦ by simp [g, Set.indicator], integral_indicator measurableSet_Iio,
          Measure.restrict_restrict measurableSet_Iio,
          show Iio u ∩ Ioc a t = Ioo a u by
            ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
            exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.le.trans hu.2⟩⟩,
          ← integral_Ioc_eq_integral_Ioo, integral_mul_const]
      rw [hlhs, integral_integral_swap hg_int, hrhs]
    have hsplit_int : ∫ u in Ioc a t, (∫ s in Ioc a u, f s) * (f u * F u ^ n) =
        F a * (∫ u in Ioc a t, f u * F u ^ n) - ∫ u in Ioc a t, f u * F u ^ (n + 1) := by
      rw [← integral_const_mul,
        ← integral_sub ((hterm_int n a).const_mul (F a)) (hterm_int (n + 1) a)]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [hF_split hu.1.le hu.2]; ring
    have hmain : ∫ s in Ioc a t, f s * F s ^ (n + 1) =
        F a * (((n : ℝ) + 1) * ∫ u in Ioc a t, f u * F u ^ n) -
          ((n : ℝ) + 1) * ∫ u in Ioc a t, f u * F u ^ (n + 1) := by
      conv_lhs => rw [hstep, hswap, hsplit_int]
      ring
    rw [ih a hat] at hmain
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) + 1 := by push_cast; ring
    have hpow : F a * F a ^ (n + 1) = F a ^ (n + 2) := by ring
    rw [hcast]; linarith

/-- **Finite-horizon deterministic perturbation identity**: for every bounded nonnegative Borel
measurable function `f : ℝ → ℝ` and every `t ≥ 0`,
`1 - exp (-∫ s in Ioc 0 t, f s) = ∫ s in Ioc 0 t, f s * exp (-∫ u in Ioc s t, f u)`. -/
theorem one_sub_exp_neg_integral_Ioc {f : ℝ → ℝ} {C t : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ s, 0 ≤ f s) (hf_le : ∀ s, f s ≤ C) (ht : 0 ≤ t) :
    1 - Real.exp (-∫ s in Ioc (0 : ℝ) t, f s) =
      ∫ s in Ioc (0 : ℝ) t, f s * Real.exp (-∫ u in Ioc s t, f u) := by
  let F : ℝ → ℝ := fun s ↦ ∫ u in Ioc s t, f u
  let M : ℝ := max 0 C
  have hM_nn : 0 ≤ M := le_max_left 0 C
  have hf_le_M : ∀ s, f s ≤ M := fun s ↦ (hf_le s).trans (le_max_right 0 C)
  have hF_anti : Antitone F := fun x y hxy ↦
    setIntegral_mono_set (integrableOn_of_bdd_Ioc hf_meas hf_nn hf_le)
      (Eventually.of_forall hf_nn) (Eventually.of_forall (Ioc_subset_Ioc_left hxy))
  have hF_meas : Measurable F := hF_anti.measurable
  have hF_nn : ∀ s, 0 ≤ F s := fun s ↦ setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hf_nn u
  have hF0_le : F 0 ≤ M * t := by
    calc F 0 ≤ ∫ _ in Ioc (0 : ℝ) t, M :=
          setIntegral_mono_on (integrableOn_of_bdd_Ioc hf_meas hf_nn hf_le)
            (integrableOn_const (by simp)) measurableSet_Ioc fun s _ ↦ hf_le_M s
      _ = M * t := by simp [Real.volume_real_Ioc_of_le ht, mul_comm]
  let g : ℕ → ℝ → ℝ := fun n s ↦ f s * ((-F s) ^ n / (n.factorial : ℝ))
  have hnorm_le : ∀ n s, s ∈ Ioc (0 : ℝ) t →
      ‖g n s‖ ≤ M * ((M * t) ^ n / (n.factorial : ℝ)) := fun n s hs ↦ by
    have hFs_le : F s ≤ M * t := (hF_anti hs.1.le).trans hF0_le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn s), abs_div, abs_pow, abs_neg,
      abs_of_nonneg (hF_nn s), abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (hf_le_M s)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hF_nn s) hFs_le n) (Nat.cast_nonneg _))
      (div_nonneg (pow_nonneg (hF_nn s) n) (Nat.cast_nonneg _)) hM_nn
  have hg_int : ∀ n : ℕ, IntegrableOn (g n) (Ioc (0 : ℝ) t) volume := fun n ↦
    Integrable.mono' (g := fun _ : ℝ ↦ M * ((M * t) ^ n / (n.factorial : ℝ)))
      (integrableOn_const (by simp))
      ((hf_meas.mul ((hF_meas.neg.pow_const n).div_const _)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hnorm_le n s hs)
  have hnorm_sum : Summable (fun n : ℕ ↦ ∫ s in Ioc (0 : ℝ) t, ‖g n s‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (M * t)).mul_left (t * M))
    calc ∫ s in Ioc (0 : ℝ) t, ‖g n s‖
        ≤ ∫ _ in Ioc (0 : ℝ) t, M * ((M * t) ^ n / (n.factorial : ℝ)) :=
          setIntegral_mono_on (hg_int n).norm (integrableOn_const (by simp))
            measurableSet_Ioc (hnorm_le n)
      _ = t * M * ((M * t) ^ n / (n.factorial : ℝ)) := by
          simp [Real.volume_real_Ioc_of_le ht, mul_assoc]
  have hsum_int := hasSum_integral_of_summable_integral_norm hg_int hnorm_sum
  have htsum_eq : ∀ s : ℝ, ∑' n : ℕ, g n s = f s * Real.exp (-F s) := fun s ↦ by
    dsimp only [g]; rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp_rw [htsum_eq] at hsum_int
  have hterm_eq : ∀ n : ℕ,
      -((-F 0) ^ (n + 1) / ((n + 1).factorial : ℝ)) = ∫ s in Ioc (0 : ℝ) t, g n s := fun n ↦ by
    have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hgn : (fun s : ℝ ↦ g n s) =
        fun s : ℝ ↦ ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * (f s * F s ^ n) :=
      funext fun s ↦ by dsimp only [g]; rw [show -F s = (-1 : ℝ) * F s by ring, mul_pow]; ring
    rw [hgn, integral_const_mul, hfac]
    have hfact_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [show -F 0 = (-1 : ℝ) * F 0 by ring, mul_pow, pow_succ]
    have hmul : ∫ s in Ioc (0 : ℝ) t, f s * F s ^ n = F 0 ^ (n + 1) / ((n : ℝ) + 1) := by
      rw [eq_div_iff hn1_ne, mul_comm]; exact mul_integral_Ioc_pow_eq hf_meas hf_nn hf_le n 0 ht
    rw [hmul]; field_simp [hfact_ne, hn1_ne]
  have hexp_sum : HasSum (fun n : ℕ ↦ (-F 0) ^ n / (n.factorial : ℝ)) (Real.exp (-F 0)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial (-F 0)).hasSum
  have hshift : HasSum (fun n : ℕ ↦ -((-F 0) ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (1 - Real.exp (-F 0)) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hexp_sum
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
    simpa [neg_sub] using h1.neg
  exact hshift.unique (hsum_int.congr_fun hterm_eq)

private lemma integral_Ioc_shift {f : ℝ → ℝ} (s r : ℝ) :
    ∫ w in Ioc (0 : ℝ) r, f (s + w) = ∫ u in Ioc s (s + r), f u := by
  have hcomp :=
    integral_add_left_eq_self (μ := volume) (fun u : ℝ ↦ (Ioc s (s + r)).indicator f u) s
  rw [integral_indicator measurableSet_Ioc] at hcomp
  rw [← hcomp, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  by_cases hw : w ∈ Ioc (0 : ℝ) r
  · have hsw : s + w ∈ Ioc s (s + r) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    rw [indicator_of_mem hw, indicator_of_mem hsw]
  · have hsw : s + w ∉ Ioc s (s + r) := fun h ↦ hw ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_notMem hw, indicator_of_notMem hsw]

private lemma monotone_integral_Ioc_zero {f : ℝ → ℝ} {C : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ u, 0 ≤ f u) (hf_le : ∀ u, f u ≤ C) :
    Monotone (fun t : ℝ ↦ ∫ u in Ioc (0 : ℝ) t, f u) := fun _ _ hxy ↦
  setIntegral_mono_set (integrableOn_of_bdd_Ioc hf_meas hf_nn hf_le)
    (Eventually.of_forall hf_nn) (Eventually.of_forall (Ioc_subset_Ioc_right hxy))

private lemma integral_Ioc_sub_eq {f : ℝ → ℝ} {C s t : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ u, 0 ≤ f u) (hf_le : ∀ u, f u ≤ C)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ u in Ioc s t, f u = (∫ u in Ioc (0 : ℝ) t, f u) - ∫ u in Ioc (0 : ℝ) s, f u := by
  have hadd : (∫ u in Ioc (0 : ℝ) t, f u) =
      (∫ u in Ioc (0 : ℝ) s, f u) + ∫ u in Ioc s t, f u := by
    rw [← Ioc_union_Ioc_eq_Ioc hs hst]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_of_bdd_Ioc hf_meas hf_nn hf_le)
      (integrableOn_of_bdd_Ioc hf_meas hf_nn hf_le)
  linarith

private lemma integral_Ioc_shift_eq_sub {f : ℝ → ℝ} {C s r : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ u, 0 ≤ f u) (hf_le : ∀ u, f u ≤ C)
    (hs : 0 ≤ s) (hr : 0 ≤ r) :
    ∫ w in Ioc (0 : ℝ) r, f (s + w) =
      (∫ u in Ioc (0 : ℝ) (s + r), f u) - ∫ u in Ioc (0 : ℝ) s, f u := by
  rw [integral_Ioc_shift, integral_Ioc_sub_eq hf_meas hf_nn hf_le hs (by linarith)]

private lemma integrableOn_kacPathIntegral_inner {f : ℝ → ℝ} {C s : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ u, 0 ≤ f u) (hf_le : ∀ u, f u ≤ C) (hs : 0 ≤ s) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-r - ∫ w in Ioc (0 : ℝ) r, f (s + w)))
      (Ioi (0 : ℝ)) volume := by
  have hG_meas : Measurable (fun t : ℝ ↦ ∫ u in Ioc (0 : ℝ) t, f u) :=
    (monotone_integral_Ioc_zero hf_meas hf_nn hf_le).measurable
  have h_int_exp1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi (0 : ℝ)) volume := by
    simpa using integrableOn_exp_neg_mul_Ioi 0 zero_lt_one
  have hm : Measurable (fun r : ℝ ↦
      Real.exp (-r - ((∫ u in Ioc (0 : ℝ) (s + r), f u) - ∫ u in Ioc (0 : ℝ) s, f u))) :=
    (measurable_id.neg.sub ((hG_meas.comp (measurable_const_add s)).sub measurable_const)).exp
  refine Integrable.mono' h_int_exp1 (hm.aestronglyMeasurable.congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
      dsimp only; rw [integral_Ioc_shift_eq_sub hf_meas hf_nn hf_le hs hr.le])) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hnn : 0 ≤ ∫ w in Ioc (0 : ℝ) r, f (s + w) :=
    setIntegral_nonneg measurableSet_Ioc fun w _ ↦ hf_nn _
  exact Real.exp_le_exp.mpr (by linarith)

private lemma integrableOn_kacPathIntegral_rhs {f : ℝ → ℝ} {C : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ u, 0 ≤ f u) (hf_le : ∀ u, f u ≤ C) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * f s *
      ∫ r in Ioi (0 : ℝ), Real.exp (-r - ∫ w in Ioc (0 : ℝ) r, f (s + w)))
      (Ioi (0 : ℝ)) volume := by
  have hG_meas : Measurable (fun t : ℝ ↦ ∫ u in Ioc (0 : ℝ) t, f u) :=
    (monotone_integral_Ioc_zero hf_meas hf_nn hf_le).measurable
  have h_int_exp1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi (0 : ℝ)) volume := by
    simpa using integrableOn_exp_neg_mul_Ioi 0 zero_lt_one
  have h_one : (∫ t in Ioi (0 : ℝ), Real.exp (-t)) = 1 := by
    simpa using integral_Ioi_exp_neg_mul 0 zero_lt_one
  have hmeas_in : Measurable (fun s : ℝ ↦
      ∫ r in Ioi (0 : ℝ),
        Real.exp (-r - ((∫ u in Ioc (0 : ℝ) (s + r), f u) - ∫ u in Ioc (0 : ℝ) s, f u))) :=
    ((measurable_snd.neg.sub
      ((hG_meas.comp (measurable_fst.add measurable_snd)).sub
        (hG_meas.comp measurable_fst))).exp.stronglyMeasurable.integral_prod_right').measurable
  refine Integrable.mono' (g := fun s : ℝ ↦ max 0 C * Real.exp (-s))
    (h_int_exp1.const_mul (max 0 C))
    (((measurable_id.neg.exp.mul hf_meas).aestronglyMeasurable).mul
      (hmeas_in.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
          setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
            rw [integral_Ioc_shift_eq_sub hf_meas hf_nn hf_le hs.le hr.le]))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hle1 : (∫ r in Ioi (0 : ℝ), Real.exp (-r - ∫ w in Ioc (0 : ℝ) r, f (s + w))) ≤ 1 := by
    calc _ ≤ ∫ r in Ioi (0 : ℝ), Real.exp (-r) :=
          setIntegral_mono_on (integrableOn_kacPathIntegral_inner hf_meas hf_nn hf_le hs.le)
            h_int_exp1 measurableSet_Ioi fun r _ ↦
              Real.exp_le_exp.mpr (by
                have hnn : 0 ≤ ∫ w in Ioc (0 : ℝ) r, f (s + w) :=
                  setIntegral_nonneg measurableSet_Ioc fun w _ ↦ hf_nn (s + w)
                linarith)
      _ = 1 := h_one
  have hnn_in : 0 ≤ ∫ r in Ioi (0 : ℝ), Real.exp (-r - ∫ w in Ioc (0 : ℝ) r, f (s + w)) :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hf_nn s)) hnn_in)]
  have h1 := mul_le_mul_of_nonneg_left hle1 (mul_nonneg (Real.exp_pos (-s)).le (hf_nn s))
  rw [mul_one] at h1
  exact h1.trans (by
    rw [mul_comm (max 0 C)]
    exact mul_le_mul_of_nonneg_left ((hf_le s).trans (le_max_right 0 C)) (Real.exp_pos _).le)

/-- **Deterministic Kac path-integral perturbation identity**: for every bounded nonnegative Borel
measurable potential `f : ℝ → ℝ`,
`1 - ∫ t in Ioi 0, exp (-t - ∫ u in Ioc 0 t, f u) =`
`∫ s in Ioi 0, exp (-s) * f s * ∫ r in Ioi 0, exp (-r - ∫ w in Ioc 0 r, f (s + w))`. -/
theorem one_sub_kacPathIntegral {f : ℝ → ℝ} {C : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ s, 0 ≤ f s) (hf_le : ∀ s, f s ≤ C) :
    1 - ∫ t in Ioi (0 : ℝ), Real.exp (-t - ∫ u in Ioc (0 : ℝ) t, f u) =
      ∫ s in Ioi (0 : ℝ), Real.exp (-s) * f s *
        ∫ r in Ioi (0 : ℝ), Real.exp (-r - ∫ w in Ioc (0 : ℝ) r, f (s + w)) := by
  let G : ℝ → ℝ := fun t ↦ ∫ u in Ioc (0 : ℝ) t, f u
  have hG_mono : Monotone G := monotone_integral_Ioc_zero hf_meas hf_nn hf_le
  have hG_meas : Measurable G := hG_mono.measurable
  have hG_nn : ∀ t, 0 ≤ G t := fun t ↦ setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hf_nn u
  have hG_diff : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∫ u in Ioc s t, f u = G t - G s :=
    fun hs hst ↦ integral_Ioc_sub_eq hf_meas hf_nn hf_le hs hst
  have hshift_eq : ∀ {s r : ℝ}, 0 ≤ s → 0 ≤ r →
      ∫ w in Ioc (0 : ℝ) r, f (s + w) = G (s + r) - G s :=
    fun hs hr ↦ integral_Ioc_shift_eq_sub hf_meas hf_nn hf_le hs hr
  have h_int_exp1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi (0 : ℝ)) volume := by
    simpa using integrableOn_exp_neg_mul_Ioi 0 zero_lt_one
  have h_one : (∫ t in Ioi (0 : ℝ), Real.exp (-t)) = 1 := by
    simpa using integral_Ioi_exp_neg_mul 0 zero_lt_one
  have h_int_lhs : IntegrableOn (fun t : ℝ ↦ Real.exp (-t - G t)) (Ioi (0 : ℝ)) volume :=
    Integrable.mono' h_int_exp1 ((measurable_id.neg.sub hG_meas).exp.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by linarith [hG_nn t]))
  have hpt : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-t) - Real.exp (-t - G t) =
      Real.exp (-t) * ∫ s in Ioc (0 : ℝ) t, f s * Real.exp (-(G t - G s)) := fun t ht ↦ by
    have hsub : Real.exp (-t) - Real.exp (-t - G t) = Real.exp (-t) * (1 - Real.exp (-G t)) := by
      rw [show -t - G t = -t + -G t by ring, Real.exp_add]; ring
    rw [hsub, one_sub_exp_neg_integral_Ioc hf_meas hf_nn hf_le ht.le]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hG_diff hs.1.le hs.2]
  have hlhs_eq : 1 - ∫ t in Ioi (0 : ℝ), Real.exp (-t - G t) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * ∫ s in Ioc (0 : ℝ) t, f s * Real.exp (-(G t - G s)) := by
    rw [← h_one, ← integral_sub h_int_exp1 h_int_lhs]
    exact setIntegral_congr_fun measurableSet_Ioi hpt
  have hlhs_nn : 0 ≤ 1 - ∫ t in Ioi (0 : ℝ), Real.exp (-t - G t) := by
    rw [hlhs_eq]
    exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
      (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ mul_nonneg (hf_nn s) (Real.exp_pos _).le)
  have hrhs_nn : 0 ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-s) * f s *
      ∫ r in Ioi (0 : ℝ), Real.exp (-r - ∫ w in Ioc (0 : ℝ) r, f (s + w)) :=
    setIntegral_nonneg measurableSet_Ioi fun s _ ↦ mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (hf_nn s))
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)
  refine (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp ?_
  rw [hlhs_eq]
  have h_lhs_int2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) *
      ∫ s in Ioc (0 : ℝ) t, f s * Real.exp (-(G t - G s))) (Ioi (0 : ℝ)) volume :=
    (h_int_exp1.sub h_int_lhs).congr_fun (fun t ht ↦ by dsimp only [Pi.sub_apply]; exact hpt t ht)
      measurableSet_Ioi
  rw [ofReal_integral_eq_lintegral_ofReal h_lhs_int2
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
          (setIntegral_nonneg measurableSet_Ioc fun s _ ↦
            mul_nonneg (hf_nn s) (Real.exp_pos _).le)),
      ofReal_integral_eq_lintegral_ofReal (integrableOn_kacPathIntegral_rhs hf_meas hf_nn hf_le)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ mul_nonneg
          (mul_nonneg (Real.exp_pos _).le (hf_nn s))
          (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le))]
  let K : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
    if s ≤ t then ENNReal.ofReal (Real.exp (-t) * f s * Real.exp (-(G t - G s))) else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    (((measurable_fst.neg.exp.mul (hf_meas.comp measurable_snd)).mul
      (((hG_meas.comp measurable_fst).sub
        (hG_meas.comp measurable_snd)).neg.exp)).ennreal_ofReal).ite
      (measurableSet_le (measurable_snd (α := ℝ) (β := ℝ)) measurable_fst) measurable_const
  have h1 : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) *
        ∫ s in Ioc (0 : ℝ) t, f s * Real.exp (-(G t - G s)))) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), K t s := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hint_s : IntegrableOn (fun s : ℝ ↦ Real.exp (-t) * f s * Real.exp (-(G t - G s)))
        (Ioc (0 : ℝ) t) volume := by
      refine Integrable.mono' (g := fun _ : ℝ ↦ Real.exp (-t) * max 0 C)
        (integrableOn_const (by simp))
        (((measurable_const.mul hf_meas).mul
          ((measurable_const.sub hG_meas).neg.exp)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hf_nn s)) (Real.exp_pos _).le)]
      have hle1 : Real.exp (-(G t - G s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [hG_mono hs.2])
      simpa only [mul_one] using mul_le_mul
        (mul_le_mul_of_nonneg_left ((hf_le s).trans (le_max_right 0 C)) (Real.exp_pos _).le) hle1
        (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (le_max_left 0 C))
    have hmul : Real.exp (-t) * ∫ s in Ioc (0 : ℝ) t, f s * Real.exp (-(G t - G s)) =
        ∫ s in Ioc (0 : ℝ) t, Real.exp (-t) * f s * Real.exp (-(G t - G s)) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    rw [hmul, ofReal_integral_eq_lintegral_ofReal hint_s
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (hf_nn s)) (Real.exp_pos _).le),
      show (fun s : ℝ ↦ K t s) = (Iic t).indicator (fun s : ℝ ↦
        ENNReal.ofReal (Real.exp (-t) * f s * Real.exp (-(G t - G s))))
        from funext fun s ↦ by simp [K, Set.indicator],
      lintegral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, inter_comm]
    rfl
  have h2 : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), K t s) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s) * f s *
        ∫ r in Ioi (0 : ℝ), Real.exp (-r - ∫ w in Ioc (0 : ℝ) r, f (s + w))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hinter : Ici s ∩ Ioi (0 : ℝ) = Ici s := inter_eq_left.mpr fun t ht ↦ hs.trans_le ht
    rw [show (fun t : ℝ ↦ K t s) = (Ici s).indicator (fun t : ℝ ↦
        ENNReal.ofReal (Real.exp (-t) * f s * Real.exp (-(G t - G s))))
        from funext fun t ↦ by simp [K, Set.indicator],
      lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hinter,
      setLIntegral_congr Ioi_ae_eq_Ici.symm]
    have htr : (∫⁻ t in Ioi s, ENNReal.ofReal (Real.exp (-t) * f s * Real.exp (-(G t - G s)))) =
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-s) * f s) *
            ENNReal.ofReal (Real.exp (-r - (G (s + r) - G s))) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_add_left_eq_self _ s,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : r ∈ Ioi (0 : ℝ)
      · have hsr : s + r ∈ Ioi s := by simp [mem_Ioi] at hr ⊢; linarith
        rw [indicator_of_mem hsr, indicator_of_mem hr,
          ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (hf_nn s))]
        congr 1
        have hexp : Real.exp (-(s + r)) * Real.exp (-(G (s + r) - G s)) =
            Real.exp (-s) * Real.exp (-r - (G (s + r) - G s)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.exp (-(s + r)) * f s * Real.exp (-(G (s + r) - G s))
            = f s * (Real.exp (-(s + r)) * Real.exp (-(G (s + r) - G s))) := by ring
          _ = f s * (Real.exp (-s) * Real.exp (-r - (G (s + r) - G s))) := by rw [hexp]
          _ = Real.exp (-s) * f s * Real.exp (-r - (G (s + r) - G s)) := by ring
      · rw [indicator_of_notMem (show s + r ∉ Ioi s by simp [mem_Ioi] at hr ⊢; linarith),
          indicator_of_notMem hr]
    have hm_r : Measurable (fun r : ℝ ↦ ENNReal.ofReal (Real.exp (-r - (G (s + r) - G s)))) :=
      ((measurable_id.neg.sub
        ((hG_meas.comp (measurable_const_add s)).sub measurable_const)).exp).ennreal_ofReal
    rw [htr, lintegral_const_mul _ hm_r,
      ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (hf_nn s)),
      ofReal_integral_eq_lintegral_ofReal
        (integrableOn_kacPathIntegral_inner hf_meas hf_nn hf_le hs.le)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)]
    congr 1
    exact setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [hshift_eq hs.le hr.le]
  rw [h1, lintegral_lintegral_swap hK_meas.aemeasurable, h2]

end PerturbationIdentity

end ProbabilityTheory
