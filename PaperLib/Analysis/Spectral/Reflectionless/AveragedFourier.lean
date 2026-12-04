module

public import PaperLib.Analysis.Spectral.Reflectionless.GapGeometry
public import PaperLib.Analysis.Spectral.Reflectionless.LastDecay

import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Averaged Fourier Decay from Endpoint-Residue Pole Expansions

Logarithmic Cauchy-norm asymptotics and exact time-averaged squared Fourier decay for compactly
supported Borel probability measures on `ℝ` whose squared Borel transform admits an additive
endpoint-residue pole expansion on the upper half-plane `ℂ⁺`.

## Main declarations

- `Reflectionless.norm_inv_complex_shift_eq`, `Reflectionless.norm_cauchy_integrand_eq`:
  explicit Euclidean moduli of shifted Cauchy kernels.
- `Reflectionless.integral_inv_sqrt_sq_add_sq_le`: uniform logarithmic box bound for
  `((x - e)² + y²)^{-1/2}` over `[b₀ - γ₀, a₀ + γ₀]`.
- `Reflectionless.tendsto_inv_log_mul_integral_norm_inv_pole`: exact local logarithmic divergence
  `(log y⁻¹)⁻¹ ∫_{e - δ}^{e + δ} ‖(x + i y - e)⁻¹‖ dx → 2` as `y → 0⁺`.
- `Reflectionless.integral_compl_norm_sq_cauchy_le`: uniform exterior `L²` bound for the Cauchy
  transform outside `[b₀ - γ₀, a₀ + γ₀]`.
- `Reflectionless.tsum_endpointBeta_sq_pos_of_poleExpansion`: strict positivity of the total
  squared endpoint-residue weight for any probability measure admitting a pole expansion.
- `Reflectionless.tendsto_integral_norm_sq_cauchy_div_log`: exact logarithmic asymptotic of
  `∫_ℝ ‖F_μ(x + i y)‖² dx` as `y → 0⁺`.
- `Reflectionless.tendsto_integral_norm_sq_measureFourier_div_log_of_poleExpansion`: exact
  logarithmic asymptotic `(log T)⁻¹ ∫_0^T ‖measureFourier μ t‖² dt → π⁻¹ ∑ (β_{k,-}² + β_{k,+}²)`
  via the Cauchy-norm Plancherel identity and the Hardy–Littlewood–Karamata Tauberian theorem.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace Reflectionless

section PoleIntegralHelpers

private lemma hasDerivAt_arsinh_div (e y x : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ Real.arsinh ((t - e) / y))
      ((Real.sqrt ((x - e) ^ 2 + y ^ 2))⁻¹) x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ (t - e) / y) y⁻¹ x := by
    simpa [one_div] using ((hasDerivAt_id x).sub_const e).div_const y
  refine ((Real.hasDerivAt_arsinh ((x - e) / y)).comp x hd1).congr_deriv ?_
  have hsq : 1 + ((x - e) / y) ^ 2 = ((x - e) ^ 2 + y ^ 2) / y ^ 2 := by
    field_simp [hy.ne']; ring
  rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hy.le, inv_div]
  field_simp [hy.ne']

private lemma integral_inv_sqrt_sq_add_sq_eq_arsinh (a b e : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫ x in a..b, (Real.sqrt ((x - e) ^ 2 + y ^ 2))⁻¹ =
      Real.arsinh ((b - e) / y) - Real.arsinh ((a - e) / y) := by
  have hcont : Continuous fun x : ℝ ↦ (Real.sqrt ((x - e) ^ 2 + y ^ 2))⁻¹ :=
    (Real.continuous_sqrt.comp (by fun_prop)).inv₀ fun x ↦
      (Real.sqrt_pos.mpr (by positivity)).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_arsinh_div e y x hy) (hcont.intervalIntegrable a b)

/-- Norm formula `‖(x + i y - e)⁻¹‖ = ((x - e)² + y²)^{-1/2}` for real `e, y, x`. -/
lemma norm_inv_complex_shift_eq (e y x : ℝ) :
    ‖((x : ℂ) + Complex.I * (y : ℂ) - (e : ℂ))⁻¹‖ =
      (Real.sqrt ((x - e) ^ 2 + y ^ 2))⁻¹ := by
  rw [norm_inv, Complex.norm_def]
  congr 2
  rw [Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Norm formula `‖(E - (x + i y))⁻¹‖ = ((x - E)² + y²)^{-1/2}` for real `E, y, x`. -/
lemma norm_cauchy_integrand_eq (E y x : ℝ) :
    ‖((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹‖ =
      (Real.sqrt ((x - E) ^ 2 + y ^ 2))⁻¹ := by
  rw [norm_inv, Complex.norm_def]
  congr 2
  rw [Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

private lemma arsinh_le_log_two_add {u : ℝ} (hu : 0 ≤ u) :
    Real.arsinh u ≤ Real.log (2 * u + 1) := by
  rw [← Real.exp_le_exp, Real.exp_arsinh, Real.exp_log (by positivity)]
  have h1 : Real.sqrt (1 + u ^ 2) ≤ u + 1 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ u + 1)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

/-- Logarithmic bound for the integral of `((x - e)² + y²)^{-1/2}` over the enlarged spectral box
`[b₀ - γ₀, a₀ + γ₀]` uniformly for `e ∈ [b₀, a₀]` and `0 < y ≤ 1 / 2`. -/
theorem integral_inv_sqrt_sq_add_sq_le {b₀ a₀ e y : ℝ} (hb₀a₀ : b₀ < a₀)
    (he : e ∈ Icc b₀ a₀) (hy : 0 < y) (hy_half : y ≤ 1 / 2) :
    ∫ x in (b₀ - (a₀ - b₀))..(a₀ + (a₀ - b₀)), (Real.sqrt ((x - e) ^ 2 + y ^ 2))⁻¹ ≤
      (2 + 2 * Real.log (4 * (a₀ - b₀) + 1) / Real.log 2) * Real.log y⁻¹ := by
  let γ₀ : ℝ := a₀ - b₀
  have hγ₀ : 0 < γ₀ := sub_pos.mpr hb₀a₀
  rw [integral_inv_sqrt_sq_add_sq_eq_arsinh _ _ e hy]
  have hneg : -Real.arsinh ((b₀ - (a₀ - b₀) - e) / y) =
      Real.arsinh ((e - (b₀ - γ₀)) / y) := by
    rw [← Real.arsinh_neg, ← neg_div, neg_sub]
  rw [sub_eq_add_neg, hneg]
  have h1 : (a₀ + γ₀ - e) / y ≤ 2 * γ₀ / y :=
    div_le_div_of_nonneg_right (by dsimp only [γ₀]; linarith [he.1]) hy.le
  have h2 : (e - (b₀ - γ₀)) / y ≤ 2 * γ₀ / y :=
    div_le_div_of_nonneg_right (by dsimp only [γ₀]; linarith [he.2]) hy.le
  have hy_inv : 2 ≤ y⁻¹ := by rw [le_inv_comm₀ (by norm_num) hy]; linarith
  have hars : Real.arsinh ((a₀ + γ₀ - e) / y) + Real.arsinh ((e - (b₀ - γ₀)) / y) ≤
      2 * Real.log ((4 * γ₀ + 1) * y⁻¹) := by
    have ha1 := Real.arsinh_le_arsinh.mpr h1
    have ha2 := Real.arsinh_le_arsinh.mpr h2
    have hlog := arsinh_le_log_two_add (div_nonneg (by positivity) hy.le : 0 ≤ 2 * γ₀ / y)
    have hle : 2 * (2 * γ₀ / y) + 1 ≤ (4 * γ₀ + 1) * y⁻¹ := by
      rw [div_eq_mul_inv]; nlinarith
    have hlog2 := Real.log_le_log (by positivity) hle
    linarith
  have hlog_mul : Real.log ((4 * γ₀ + 1) * y⁻¹) = Real.log (4 * γ₀ + 1) + Real.log y⁻¹ :=
    Real.log_mul (by positivity) (inv_pos.mpr hy).ne'
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log y⁻¹ := Real.log_le_log (by norm_num) hy_inv
  have hconst_nonneg : 0 ≤ 2 * Real.log (4 * γ₀ + 1) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hdiv : 2 * Real.log (4 * γ₀ + 1) ≤
      (2 * Real.log (4 * γ₀ + 1) / Real.log 2) * Real.log y⁻¹ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    exact mul_le_mul_of_nonneg_left hlog2_le hconst_nonneg
  linarith

/-- Exact logarithmic divergence `(log y⁻¹)⁻¹ ∫_{e - δ}^{e + δ} |x + i y - e|⁻¹ dx → 2` as
`y → 0⁺` around any real pole `e` at any positive radius `δ > 0`. -/
theorem tendsto_inv_log_mul_integral_norm_inv_pole (e : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun y : ℝ ↦
      (Real.log y⁻¹)⁻¹ * ∫ x in (e - δ)..(e + δ), ‖((x : ℂ) + Complex.I * (y : ℂ) - (e : ℂ))⁻¹‖)
      (𝓝[>] 0) (𝓝 2) := by
  have h_lim_log : Tendsto (fun y : ℝ ↦ (Real.log y⁻¹)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
  have h_num : Tendsto (fun y : ℝ ↦ Real.log (δ + Real.sqrt (y ^ 2 + δ ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.log (δ + Real.sqrt (0 ^ 2 + δ ^ 2)))) := by
    refine ContinuousAt.tendsto (ContinuousAt.comp (g := Real.log)
      (Real.continuousAt_log (by positivity)) ?_) |>.mono_left nhdsWithin_le_nhds
    fun_prop
  have h_sum := (tendsto_const_nhds (x := (2 : ℝ))).add
    ((h_lim_log.mul h_num).const_mul 2)
  rw [zero_mul, mul_zero, add_zero] at h_sum
  refine h_sum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with y ⟨hy, hy1⟩
  have hlog_ne : Real.log y⁻¹ ≠ 0 :=
    (Real.log_pos ((one_lt_inv₀ hy).mpr hy1)).ne'
  have hint : ∫ x in (e - δ)..(e + δ), ‖((x : ℂ) + Complex.I * (y : ℂ) - (e : ℂ))⁻¹‖ =
      2 * Real.arsinh (δ / y) := by
    simp only [norm_inv_complex_shift_eq]
    rw [integral_inv_sqrt_sq_add_sq_eq_arsinh _ _ e hy]
    have hsub1 : e + δ - e = δ := by ring
    have hsub2 : e - δ - e = -δ := by ring
    rw [hsub1, hsub2, neg_div, Real.arsinh_neg]
    ring
  have hars : Real.arsinh (δ / y) = Real.log y⁻¹ + Real.log (δ + Real.sqrt (y ^ 2 + δ ^ 2)) := by
    rw [← Real.log_exp (Real.arsinh (δ / y)), Real.exp_arsinh]
    have hsq : 1 + (δ / y) ^ 2 = (y ^ 2 + δ ^ 2) / y ^ 2 := by field_simp [hy.ne']
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hy.le,
      show δ / y + Real.sqrt (y ^ 2 + δ ^ 2) / y = y⁻¹ * (δ + Real.sqrt (y ^ 2 + δ ^ 2)) by
        field_simp [hy.ne'],
      Real.log_mul (inv_pos.mpr hy).ne' (by positivity)]
  change 2 + 2 * ((Real.log y⁻¹)⁻¹ * Real.log (δ + Real.sqrt (y ^ 2 + δ ^ 2))) =
    (Real.log y⁻¹)⁻¹ * ∫ x in (e - δ)..(e + δ), ‖((x : ℂ) + Complex.I * (y : ℂ) - (e : ℂ))⁻¹‖
  rw [hint, hars]
  have hlog_ne' : Real.log (1 / y) ≠ 0 := by rwa [one_div]
  field_simp [hlog_ne, hlog_ne']

/-- Uniform exterior bound on the squared `L²` norm of the Cauchy transform outside
`I = [b₀ - γ₀, a₀ + γ₀]` for any probability measure `μ` supported on `[b₀, a₀]`. -/
theorem integral_compl_norm_sq_cauchy_le {b₀ a₀ y : ℝ} (hb₀a₀ : b₀ < a₀)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hsupp : μ (Icc b₀ a₀)ᶜ = 0) :
    ∫ x in (Icc (b₀ - (a₀ - b₀)) (a₀ + (a₀ - b₀)))ᶜ,
      ‖∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ‖ ^ 2 ≤
      2 / (a₀ - b₀) := by
  let γ₀ : ℝ := a₀ - b₀
  have hγ₀ : 0 < γ₀ := sub_pos.mpr hb₀a₀
  let g : ℝ → ℝ := fun x ↦ ‖∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ‖ ^ 2
  by_cases hg_int : IntegrableOn g (Icc (b₀ - γ₀) (a₀ + γ₀))ᶜ volume
  · have hcompl_eq : (Icc (b₀ - γ₀) (a₀ + γ₀))ᶜ = Iio (b₀ - γ₀) ∪ Ioi (a₀ + γ₀) := by
      ext x; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
    have hdisj : Disjoint (Iio (b₀ - γ₀)) (Ioi (a₀ + γ₀)) :=
      disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [mem_Iio, mem_Ioi] at hx1 hx2; linarith
    have hae : ∀ᵐ E : ℝ ∂μ, E ∈ Icc b₀ a₀ := by
      rwa [ae_iff, show {E : ℝ | E ∉ Icc b₀ a₀} = (Icc b₀ a₀)ᶜ from rfl]
    have h_pt_right : ∀ x ∈ Ioi (a₀ + γ₀), g x ≤ ((x - a₀) ^ 2)⁻¹ := by
      intro x hx
      simp only [mem_Ioi] at hx
      have hxa₀ : 0 < x - a₀ := by linarith
      have hbound : ∀ᵐ E : ℝ ∂μ, ‖((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹‖ ≤ (x - a₀)⁻¹ := by
        filter_upwards [hae] with E hE
        rw [norm_cauchy_integrand_eq]
        exact inv_anti₀ hxa₀ (calc x - a₀ = Real.sqrt ((x - a₀) ^ 2) := (Real.sqrt_sq hxa₀.le).symm
          _ ≤ Real.sqrt ((x - E) ^ 2 + y ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [hE.2, sq_nonneg y]))
      have hnorm : ‖∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ‖ ≤ (x - a₀)⁻¹ := by
        calc ‖∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ‖
            ≤ ∫ E : ℝ, ‖((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ : ℝ, (x - a₀)⁻¹ ∂μ := by
              by_cases hint : Integrable
                  (fun E : ℝ ↦ ‖((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹‖) μ
              · exact integral_mono_ae hint (integrable_const _) hbound
              · rw [integral_undef hint]; positivity
          _ = (x - a₀)⁻¹ := by simp
      simpa only [inv_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h_pt_left : ∀ x ∈ Iio (b₀ - γ₀), g x ≤ ((b₀ - x) ^ 2)⁻¹ := by
      intro x hx
      simp only [mem_Iio] at hx
      have hb₀x : 0 < b₀ - x := by linarith
      have hbound : ∀ᵐ E : ℝ ∂μ, ‖((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹‖ ≤ (b₀ - x)⁻¹ := by
        filter_upwards [hae] with E hE
        rw [norm_cauchy_integrand_eq]
        exact inv_anti₀ hb₀x (calc b₀ - x = Real.sqrt ((b₀ - x) ^ 2) := (Real.sqrt_sq hb₀x.le).symm
          _ ≤ Real.sqrt ((x - E) ^ 2 + y ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [hE.1, sq_nonneg y]))
      have hnorm : ‖∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ‖ ≤ (b₀ - x)⁻¹ := by
        calc ‖∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ‖
            ≤ ∫ E : ℝ, ‖((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ : ℝ, (b₀ - x)⁻¹ ∂μ := by
              by_cases hint : Integrable
                  (fun E : ℝ ↦ ‖((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹‖) μ
              · exact integral_mono_ae hint (integrable_const _) hbound
              · rw [integral_undef hint]; positivity
          _ = (b₀ - x)⁻¹ := by simp
      simpa only [inv_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hderiv_right : ∀ x ∈ Ici (a₀ + γ₀),
        HasDerivAt (fun t : ℝ ↦ -(t - a₀)⁻¹) (((x - a₀) ^ 2)⁻¹) x := by
      intro x hx
      have hne : x - a₀ ≠ 0 := by simp only [mem_Ici] at hx; linarith
      refine (((hasDerivAt_id' x).sub_const a₀).inv hne).neg.congr_deriv ?_
      field_simp [hne]
    have hlim_right : Tendsto (fun t : ℝ ↦ -(t - a₀)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t - a₀) atTop atTop :=
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -a₀))).congr
          fun t ↦ (sub_eq_add_neg t a₀).symm
      simpa using (tendsto_inv_atTop_zero.comp h1).neg
    have hdom_right : IntegrableOn (fun x : ℝ ↦ ((x - a₀) ^ 2)⁻¹) (Ioi (a₀ + γ₀)) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hderiv_right (fun _ _ ↦ by positivity) hlim_right
    have hval_right : ∫ x : ℝ in Ioi (a₀ + γ₀), ((x - a₀) ^ 2)⁻¹ = γ₀⁻¹ := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv_right (fun _ _ ↦ by positivity) hlim_right]
      simp [add_sub_cancel_left]
    have hneg_deriv : ∀ u ∈ Ici (-(b₀ - γ₀)),
        HasDerivAt (fun t : ℝ ↦ -(b₀ + t)⁻¹) (((b₀ + u) ^ 2)⁻¹) u := by
      intro u hu
      have hne : b₀ + u ≠ 0 := by simp only [mem_Ici] at hu; linarith
      refine (((hasDerivAt_id' u).const_add b₀).inv hne).neg.congr_deriv (by field_simp [hne])
    have hneg_lim : Tendsto (fun t : ℝ ↦ -(b₀ + t)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_const_nhds (x := b₀).add_atTop (tendsto_id (α := ℝ)))).neg
    have hneg_int : IntegrableOn (fun u : ℝ ↦ ((b₀ + u) ^ 2)⁻¹) (Ioi (-(b₀ - γ₀))) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hneg_deriv (fun _ _ ↦ by positivity) hneg_lim
    have hneg_val : ∫ u : ℝ in Ioi (-(b₀ - γ₀)), ((b₀ + u) ^ 2)⁻¹ = γ₀⁻¹ := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' hneg_deriv (fun _ _ ↦ by positivity) hneg_lim]
      simp [sub_neg_eq_add]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioi (-(b₀ - γ₀)) = Iio (b₀ - γ₀) := by ext x; simp
    have hdom_left : IntegrableOn (fun x : ℝ ↦ ((b₀ - x) ^ 2)⁻¹) (Iio (b₀ - γ₀)) volume := by
      have h1 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (f := fun u : ℝ ↦ ((b₀ + u) ^ 2)⁻¹)
        (s := Ioi (-(b₀ - γ₀)))).mpr hneg_int
      rw [hpre] at h1
      exact h1.congr_fun (fun x _ ↦ by dsimp only [Function.comp_apply]; ring_nf) measurableSet_Iio
    have hval_left : ∫ x : ℝ in Iio (b₀ - γ₀), ((b₀ - x) ^ 2)⁻¹ = γ₀⁻¹ := by
      have hchg := integral_comp_neg_Ioi (-(b₀ - γ₀)) (fun x : ℝ ↦ ((b₀ - x) ^ 2)⁻¹)
      rw [neg_neg] at hchg
      rw [← integral_Iic_eq_integral_Iio, ← hchg,
        setIntegral_congr_fun measurableSet_Ioi (g := fun u : ℝ ↦ ((b₀ + u) ^ 2)⁻¹) fun u _ ↦ by
          dsimp only; rw [sub_neg_eq_add]]
      exact hneg_val
    rw [hcompl_eq] at hg_int ⊢
    rw [setIntegral_union hdisj measurableSet_Ioi hg_int.left_of_union hg_int.right_of_union]
    have hle_left := setIntegral_mono_on hg_int.left_of_union hdom_left measurableSet_Iio h_pt_left
    have hle_right := setIntegral_mono_on hg_int.right_of_union hdom_right measurableSet_Ioi
      h_pt_right
    rw [hval_left] at hle_left
    rw [hval_right] at hle_right
    rw [div_eq_mul_inv]
    linarith
  · rw [IntegrableOn] at hg_int
    rw [integral_undef hg_int]
    positivity

private lemma integrable_norm_sq_cauchy (μ : Measure ℝ) [IsFiniteMeasure μ] {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ ↦ ‖∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ‖ ^ 2)
      volume := by
  have hcont : Continuous fun x : ℝ ↦
      ∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ := by
    refine continuous_of_dominated (bound := fun _ : ℝ ↦ y⁻¹)
      (fun x ↦ ((Complex.continuous_ofReal.sub continuous_const).inv₀
        fun E ↦ ?_).aestronglyMeasurable)
      (fun x ↦ .of_forall fun E ↦ ?_) (integrable_const y⁻¹)
      (.of_forall fun E ↦ (continuous_const.sub
        (Complex.continuous_ofReal.add continuous_const)).inv₀ fun x ↦ ?_)
    · intro h; have him := congrArg Complex.im h; simp at him; linarith
    · rw [norm_cauchy_integrand_eq]
      exact inv_anti₀ hy (calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy.le).symm
        _ ≤ Real.sqrt ((x - E) ^ 2 + y ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
    · intro h; have him := congrArg Complex.im h; simp at him; linarith
  by_contra hnot
  have hund : ∫ x : ℝ, ‖∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ‖ ^ 2 = 0 :=
    integral_undef hnot
  have hpl := integral_Ioi_exp_mul_norm_sq_measureFourier_eq_cauchy μ hy
  rw [hund, mul_zero] at hpl
  by_cases hμ0 : μ = 0
  · refine hnot ?_
    subst hμ0
    simp
  · have hmass_pos : 0 < (μ Set.univ).toReal := by
      rw [ENNReal.toReal_pos_iff]
      exact ⟨pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr hμ0), measure_lt_top μ Set.univ⟩
    have hf_cont : Continuous fun t : ℝ ↦ Real.exp (-2 * y * t) * ‖measureFourier μ t‖ ^ 2 := by
      have hc := continuous_measureFourier μ; fun_prop
    have hf_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * y * t) * ‖measureFourier μ t‖ ^ 2)
        (Ioi 0) volume := by
      refine ((integrableOn_exp_mul_Ioi (by linarith : -(2 * y) < 0) 0).mul_const
        ((μ Set.univ).toReal ^ 2)).mono' hf_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
        show -2 * y * t = -(2 * y) * t by ring]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_measureFourier_le μ t) 2) (Real.exp_pos _).le
    have h0_pos : 0 < ‖measureFourier μ 0‖ := by
      rw [measureFourier_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmass_pos]
      exact hmass_pos
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (continuous_measureFourier μ).norm.continuousAt (‖measureFourier μ 0‖ / 2) (by linarith)
    have hpos : 0 < ∫ t in Ioi (0 : ℝ), Real.exp (-2 * y * t) * ‖measureFourier μ t‖ ^ 2 := by
      rw [integral_pos_iff_support_of_nonneg (fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        hf_int]
      have hsub : Ioo 0 (δ / 2) ⊆
          Function.support (fun t : ℝ ↦ Real.exp (-2 * y * t) * ‖measureFourier μ t‖ ^ 2) := by
        intro t ht
        rw [Function.mem_support]
        have hdist : dist t 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2]
        have hlt := hball hdist
        rw [Real.dist_eq] at hlt
        have hnorm_gt : 0 < ‖measureFourier μ t‖ := by
          linarith [(abs_lt.mp hlt).1]
        exact mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 hnorm_gt.ne')
      calc (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2 - 0) := ENNReal.ofReal_pos.mpr (by linarith)
        _ = (volume.restrict (Ioi 0)) (Ioo 0 (δ / 2)) := by
          rw [Measure.restrict_apply measurableSet_Ioo,
            inter_eq_left.mpr Ioo_subset_Ioi_self, Real.volume_Ioo]
        _ ≤ (volume.restrict (Ioi 0))
            (Function.support fun t : ℝ ↦ Real.exp (-2 * y * t) * ‖measureFourier μ t‖ ^ 2) :=
          measure_mono hsub
    linarith

private lemma tendsto_inv_log_mul_integral_sum_poles
    {m : ℕ} {I_a I_b : ℝ} (e : Fin m → ℝ) (w : Fin m → ℝ)
    (he_inj : Function.Injective e)
    (he_in : ∀ i, I_a < e i ∧ e i < I_b) :
    Tendsto (fun y : ℝ ↦ (Real.log y⁻¹)⁻¹ *
      ∫ x in Icc I_a I_b,
        ‖∑ i : Fin m, (w i : ℂ) / ((x : ℂ) + Complex.I * (y : ℂ) - (e i : ℂ))‖)
      (𝓝[>] 0) (𝓝 (2 * ∑ i : Fin m, |w i|)) := by
  by_cases hm : m = 0
  · subst hm
    have h0 : (2 * ∑ i : Fin 0, |w i|) = 0 := by simp
    rw [h0]
    exact tendsto_const_nhds.congr fun y ↦ by simp
  · have hne : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
    have hI_lt : I_a < I_b := let ⟨i₀⟩ := hne; (he_in i₀).1.trans (he_in i₀).2
    let S_pair : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    let δ₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ min (e i - I_a) (I_b - e i)
    have hδ₁ : 0 < δ₁ := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact lt_min (sub_pos.mpr (he_in i).1) (sub_pos.mpr (he_in i).2)
    let δ : ℝ := if hpair : S_pair.Nonempty then
      min (δ₁ / 2) ((S_pair.inf' hpair fun p ↦ |e p.1 - e p.2|) / 4)
      else δ₁ / 2
    have hδ : 0 < δ := by
      dsimp only [δ]
      split_ifs with hpair
      · refine lt_min (half_pos hδ₁) (div_pos ?_ (by norm_num))
        rw [Finset.lt_inf'_iff]
        intro p hp
        exact abs_pos.mpr (sub_ne_zero.mpr (he_inj.ne (Finset.mem_filter.mp hp).2))
      · exact half_pos hδ₁
    have hδ_in : ∀ i, I_a ≤ e i - δ ∧ e i + δ ≤ I_b := fun i ↦ by
      have hle1 : δ ≤ δ₁ / 2 := by
        dsimp only [δ]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
      have hle2 : δ₁ ≤ min (e i - I_a) (I_b - e i) :=
        Finset.inf'_le _ (Finset.mem_univ i)
      exact ⟨by linarith [hle2.trans (min_le_left _ _)],
        by linarith [hle2.trans (min_le_right _ _)]⟩
    have hδ_sep : ∀ i j, i ≠ j → 4 * δ ≤ |e i - e j| := fun i j hij ↦ by
      have hp : (i, j) ∈ S_pair := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hne_pair : S_pair.Nonempty := ⟨(i, j), hp⟩
      have hle1 : δ ≤ (S_pair.inf' hne_pair fun p ↦ |e p.1 - e p.2|) / 4 := by
        dsimp only [δ]; rw [dite_eq_left hne_pair]; exact min_le_right _ _
      have hle2 := Finset.inf'_le (f := fun p : Fin m × Fin m ↦ |e p.1 - e p.2|) hp
      linarith
    have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin m ↦ Ioc (e i - δ) (e i + δ)) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      have hsep := hδ_sep i j hij
      have h1 : |e i - e j| ≤ |x - e i| + |x - e j| := by
        calc |e i - e j| = |(e i - x) + (x - e j)| := by ring_nf
          _ ≤ |e i - x| + |x - e j| := abs_add_le _ _
          _ = |x - e i| + |x - e j| := by rw [abs_sub_comm]
      have h2 : |x - e i| ≤ δ := abs_le.mpr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
      have h3 : |x - e j| ≤ δ := abs_le.mpr ⟨by linarith [hxj.1], by linarith [hxj.2]⟩
      linarith
    let U : Set ℝ := ⋃ i ∈ (Finset.univ : Finset (Fin m)), Ioc (e i - δ) (e i + δ)
    have hU_meas : MeasurableSet U :=
      Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc
    have hU_sub : U ⊆ Icc I_a I_b := by
      intro x hx
      simp only [U, mem_iUnion, Finset.mem_univ, mem_Ioc] at hx
      rcases hx with ⟨i, h1, h2⟩
      exact ⟨by linarith [(hδ_in i).1], by linarith [(hδ_in i).2]⟩
    let S : ℝ → ℝ → ℂ := fun y x ↦
      ∑ i : Fin m, (w i : ℂ) / ((x : ℂ) + Complex.I * (y : ℂ) - (e i : ℂ))
    have hS_cont : ∀ {y : ℝ}, 0 < y → Continuous (fun x : ℝ ↦ ‖S y x‖) := fun {y} hy ↦ by
      have hterm : ∀ i : Fin m,
          Continuous fun x : ℝ ↦ (w i : ℂ) / ((x : ℂ) + Complex.I * (y : ℂ) - (e i : ℂ)) :=
        fun i ↦ continuous_const.div (by fun_prop) fun x h ↦ by
          have him := congrArg Complex.im h; simp at him; linarith
      dsimp only [S]
      fun_prop
    have h_pole_i : ∀ i : Fin m, Tendsto (fun y : ℝ ↦ (Real.log y⁻¹)⁻¹ *
        ∫ x in Ioc (e i - δ) (e i + δ), ‖S y x‖) (𝓝[>] 0) (𝓝 (2 * |w i|)) := by
      intro i
      let C_i : ℝ := ∑ j ∈ Finset.univ.erase i, |w j| / δ
      have h_diff_bound : ∀ {y : ℝ}, 0 < y → ∀ x ∈ Ioc (e i - δ) (e i + δ),
          |‖S y x‖ - |w i| * ‖((x : ℂ) + Complex.I * (y : ℂ) - (e i : ℂ))⁻¹‖| ≤ C_i := by
        intro y hy x hx
        let A : ℂ := (w i : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ) - (e i : ℂ))⁻¹
        let B : ℂ := ∑ j ∈ Finset.univ.erase i,
          (w j : ℂ) / ((x : ℂ) + Complex.I * (y : ℂ) - (e j : ℂ))
        have hsplit : S y x = A + B := by
          dsimp only [S, A, B]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), div_eq_mul_inv]
        have hnorm_wi : ‖A‖ = |w i| * ‖((x : ℂ) + Complex.I * (y : ℂ) - (e i : ℂ))⁻¹‖ := by
          dsimp only [A]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [hsplit, ← hnorm_wi]
        calc |‖A + B‖ - ‖A‖|
            ≤ ‖(A + B) - A‖ := abs_norm_sub_norm_le (A + B) A
          _ = ‖B‖ := by rw [add_sub_cancel_left]
          _ ≤ ∑ j ∈ Finset.univ.erase i,
                ‖(w j : ℂ) / ((x : ℂ) + Complex.I * (y : ℂ) - (e j : ℂ))‖ := norm_sum_le _ _
          _ ≤ C_i := Finset.sum_le_sum fun j hj ↦ by
              have hij : j ≠ i := Finset.ne_of_mem_erase hj
              rw [div_eq_mul_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                norm_inv_complex_shift_eq, div_eq_mul_inv]
              refine mul_le_mul_of_nonneg_left (inv_anti₀ hδ ?_) (abs_nonneg _)
              have hsep := hδ_sep i j hij.symm
              have hxei : |x - e i| ≤ δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
              have hxej : δ ≤ |x - e j| := by
                have htri : |e i - e j| ≤ |x - e i| + |x - e j| := by
                  calc |e i - e j| = |(e i - x) + (x - e j)| := by ring_nf
                    _ ≤ |e i - x| + |x - e j| := abs_add_le _ _
                    _ = |x - e i| + |x - e j| := by rw [abs_sub_comm]
                linarith
              calc δ ≤ |x - e j| := hxej
                _ = Real.sqrt ((x - e j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                _ ≤ Real.sqrt ((x - e j) ^ 2 + y ^ 2) :=
                  Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      have h_err_zero : Tendsto (fun y : ℝ ↦ (Real.log y⁻¹)⁻¹ *
          ((∫ x in Ioc (e i - δ) (e i + δ), ‖S y x‖) -
            |w i| * ∫ x in (e i - δ)..(e i + δ),
              ‖((x : ℂ) + Complex.I * (y : ℂ) - (e i : ℂ))⁻¹‖)) (𝓝[>] 0) (𝓝 0) := by
        have h_log0 : Tendsto (fun y : ℝ ↦ (Real.log y⁻¹)⁻¹ * (2 * δ * C_i))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp
            (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)).mul_const (2 * δ * C_i)
        refine squeeze_zero_norm' ?_ h_log0
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with y ⟨hy, hy1⟩
        have hlog_pos : 0 < Real.log y⁻¹ := Real.log_pos ((one_lt_inv₀ hy).mpr hy1)
        have hcont1 := hS_cont hy
        have hcont2 : Continuous fun x : ℝ ↦
            |w i| * ‖((x : ℂ) + Complex.I * (y : ℂ) - (e i : ℂ))⁻¹‖ := by
          simp only [norm_inv_complex_shift_eq]
          exact continuous_const.mul ((Real.continuous_sqrt.comp (by fun_prop)).inv₀
            fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hlog_pos),
          intervalIntegral.integral_of_le (by linarith : e i - δ ≤ e i + δ),
          ← integral_const_mul,
          ← integral_sub (hcont1.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
            Ioc_subset_Icc_self)
            (hcont2.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
              Ioc_subset_Icc_self)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlog_pos.le)
        calc |∫ x in Ioc (e i - δ) (e i + δ),
                (‖S y x‖ - |w i| * ‖((x : ℂ) + Complex.I * (y : ℂ) - (e i : ℂ))⁻¹‖)|
            = ‖∫ x in Ioc (e i - δ) (e i + δ),
                (‖S y x‖ - |w i| * ‖((x : ℂ) + Complex.I * (y : ℂ) - (e i : ℂ))⁻¹‖)‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ x in Ioc (e i - δ) (e i + δ),
                ‖‖S y x‖ - |w i| * ‖((x : ℂ) + Complex.I * (y : ℂ) - (e i : ℂ))⁻¹‖‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ x in Ioc (e i - δ) (e i + δ),
                |‖S y x‖ - |w i| * ‖((x : ℂ) + Complex.I * (y : ℂ) - (e i : ℂ))⁻¹‖| := by
              simp only [Real.norm_eq_abs]
          _ ≤ ∫ _ in Ioc (e i - δ) (e i + δ), C_i :=
              setIntegral_mono_on
                (((hcont1.sub hcont2).abs.continuousOn.integrableOn_compact
                  isCompact_Icc).mono_set Ioc_subset_Icc_self)
                (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
                measurableSet_Ioc (h_diff_bound hy)
          _ = 2 * δ * C_i := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
                ENNReal.toReal_ofReal (by linarith)]; ring
      have h_main : Tendsto (fun y : ℝ ↦ |w i| * ((Real.log y⁻¹)⁻¹ *
          ∫ x in (e i - δ)..(e i + δ), ‖((x : ℂ) + Complex.I * (y : ℂ) - (e i : ℂ))⁻¹‖))
          (𝓝[>] 0) (𝓝 (2 * |w i|)) := by
        simpa [mul_comm] using (tendsto_inv_log_mul_integral_norm_inv_pole (e i) hδ).const_mul |w i|
      have h_add := h_main.add h_err_zero
      rw [add_zero] at h_add
      exact h_add.congr fun y ↦ by ring
    let R_set : Set ℝ := Icc I_a I_b \ U
    have hR_meas : MeasurableSet R_set := measurableSet_Icc.diff hU_meas
    have h_compl : Tendsto (fun y : ℝ ↦ (Real.log y⁻¹)⁻¹ *
        ∫ x in R_set, ‖S y x‖) (𝓝[>] 0) (𝓝 0) := by
      let C_out : ℝ := ∑ i : Fin m, |w i| / δ
      have h_log0 : Tendsto (fun y : ℝ ↦ (Real.log y⁻¹)⁻¹ * ((I_b - I_a) * C_out))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)).mul_const ((I_b - I_a) * C_out)
      refine squeeze_zero_norm' ?_ h_log0
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with y ⟨hy, hy1⟩
      have hlog_pos : 0 < Real.log y⁻¹ := Real.log_pos ((one_lt_inv₀ hy).mpr hy1)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hlog_pos),
        abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlog_pos.le)
      let EndPts : Set ℝ := (Finset.univ.image fun i : Fin m ↦ e i - δ : Finset ℝ)
      have hpt : ∀ x ∈ R_set \ EndPts, ‖S y x‖ ≤ C_out := by
        intro x hx
        rcases hx with ⟨⟨_, hxU⟩, hx_end⟩
        calc ‖S y x‖ ≤ ∑ i : Fin m, ‖(w i : ℂ) / ((x : ℂ) + Complex.I * (y : ℂ) - (e i : ℂ))‖ :=
              norm_sum_le _ _
          _ ≤ C_out := Finset.sum_le_sum fun i _ ↦ by
              rw [div_eq_mul_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                norm_inv_complex_shift_eq, div_eq_mul_inv]
              refine mul_le_mul_of_nonneg_left (inv_anti₀ hδ ?_) (abs_nonneg _)
              have hnot_ioc : x ∉ Ioc (e i - δ) (e i + δ) := fun h ↦
                hxU (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_univ i, h⟩⟩)
              have hne_end : x ≠ e i - δ := fun h ↦
                hx_end (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩))
              have hxei : δ ≤ |x - e i| := by
                by_contra hlt
                push Not at hlt
                rcases abs_lt.mp hlt with ⟨h1, h2⟩
                exact hnot_ioc ⟨by grind, by linarith⟩
              calc δ ≤ |x - e i| := hxei
                _ = Real.sqrt ((x - e i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                _ ≤ Real.sqrt ((x - e i) ^ 2 + y ^ 2) :=
                  Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      have h_null : volume EndPts = 0 := (Finset.finite_toSet _).measure_zero volume
      have hae_le : ∀ᵐ x ∂(volume.restrict R_set), ‖S y x‖ ≤ C_out := by
        rw [ae_restrict_iff' hR_meas]
        filter_upwards [compl_mem_ae_iff.mpr h_null] with x hx_end hx_mem
        exact hpt x ⟨hx_mem, hx_end⟩
      calc ∫ x in R_set, ‖S y x‖
          ≤ ∫ _ in R_set, C_out :=
            integral_mono_ae
              (((hS_cont hy).continuousOn.integrableOn_compact isCompact_Icc).mono_set sdiff_subset)
              (integrableOn_const ((measure_mono (s := R_set) sdiff_subset).trans_lt
                (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne)
              hae_le
        _ ≤ (I_b - I_a) * C_out := by
            rw [setIntegral_const, smul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ by positivity)
            calc (volume.real R_set)
                ≤ volume.real (Icc I_a I_b) :=
                  measureReal_mono sdiff_subset
                    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
              _ = I_b - I_a := by
                  rw [Measure.real_def, Real.volume_Icc,
                    ENNReal.toReal_ofReal (sub_nonneg.mpr hI_lt.le)]
    have h_sum_U := tendsto_finsetSum Finset.univ fun i _ ↦ h_pole_i i
    rw [← Finset.mul_sum] at h_sum_U
    have h_tot := h_sum_U.add h_compl
    rw [add_zero] at h_tot
    refine h_tot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hint_Icc : IntegrableOn (fun x : ℝ ↦ ‖S y x‖) (Icc I_a I_b) volume :=
      (hS_cont hy).continuousOn.integrableOn_compact isCompact_Icc
    have h_bunion : ∫ x in U, ‖S y x‖ =
        ∑ i : Fin m, ∫ x in Ioc (e i - δ) (e i + δ), ‖S y x‖ :=
      integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioc)
        (fun i _ j _ hij ↦ hdisj hij)
        (fun i _ ↦ hint_Icc.mono_set fun x hx ↦ hU_sub
          (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_univ i, hx⟩⟩))
    have h_split : ∫ x in Icc I_a I_b, ‖S y x‖ =
        (∫ x in U, ‖S y x‖) + ∫ x in R_set, ‖S y x‖ := by
      have hs := setIntegral_sdiff hU_meas hint_Icc hU_sub
      dsimp only [R_set]
      linarith
    change (∑ c, (Real.log y⁻¹)⁻¹ * ∫ x in Ioc (e c - δ) (e c + δ), ‖S y x‖) +
        (Real.log y⁻¹)⁻¹ * ∫ x in R_set, ‖S y x‖ =
      (Real.log y⁻¹)⁻¹ * ∫ x in Icc I_a I_b, ‖S y x‖
    rw [h_split, h_bunion, mul_add, Finset.mul_sum]

end PoleIntegralHelpers

section AveragedFourierDecay

/-- Positivity of the total squared endpoint-residue weight for any probability measure `μ`
admitting an additive pole expansion on the upper half-plane `ℂ⁺`. -/
theorem tsum_endpointBeta_sq_pos_of_poleExpansion {b₀ a₀ : ℝ} {K : Set ℤ}
    [DecidablePred (· ∈ gapIndexSet K)] {a b : ℤ → ℝ}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {βL βR : ℤ → ℝ}
    (hsum_sq : Summable fun k : ℤ ↦ if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0)
    (hpf : ∀ z : ℂ, 0 < z.im →
      (∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ) ^ 2 =
        ∑' k : ℤ, if k ∈ gapIndexSet K then
          (βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)) -
            (βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ))
        else 0) :
    0 < ∑' k : ℤ, if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0 := by
  let g : ℤ → ℝ := fun k ↦ if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k ↦ by dsimp only [g]; split_ifs <;> positivity
  by_contra hnot_pos
  have htsum_zero : ∑' k : ℤ, g k = 0 := le_antisymm (not_lt.mp hnot_pos) (tsum_nonneg hg_nonneg)
  have hg_zero : ∀ k : ℤ, g k = 0 := fun k ↦
    le_antisymm (by rw [← htsum_zero]; exact hsum_sq.le_tsum k fun j _ ↦ hg_nonneg j) (hg_nonneg k)
  have hβ_zero : ∀ k ∈ gapIndexSet K, βL k ^ 2 = 0 ∧ βR k ^ 2 = 0 := fun k hk ↦ by
    have hk0 := hg_zero k; simp only [g, ite_eq_left hk] at hk0
    exact ⟨by nlinarith [sq_nonneg (βL k), sq_nonneg (βR k)],
      by nlinarith [sq_nonneg (βL k), sq_nonneg (βR k)]⟩
  have hF_zero : ∀ x : ℝ, ∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * ((1 : ℝ) : ℂ)))⁻¹ ∂μ = 0 := by
    intro x
    let z : ℂ := (x : ℂ) + Complex.I * ((1 : ℝ) : ℂ)
    have hsq := hpf z (by simp [z])
    have hrhs : (∑' k : ℤ, if k ∈ gapIndexSet K then
        (βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)) -
          (βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ)) else 0) = 0 := by
      have hterm0 : (fun k : ℤ ↦ if k ∈ gapIndexSet K then
          (βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)) -
            (βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ)) else 0) = fun _ ↦ 0 := by
        ext k; split_ifs with hk
        · obtain ⟨hL, hR⟩ := hβ_zero k hk
          have hLc : (βL k : ℂ) ^ 2 = 0 := by exact_mod_cast hL
          have hRc : (βR k : ℂ) ^ 2 = 0 := by exact_mod_cast hR
          simp [hLc, hRc]
        · rfl
      rw [hterm0, tsum_zero]
    rw [hrhs] at hsq
    exact sq_eq_zero_iff.mp hsq
  have hpl := integral_Ioi_exp_mul_norm_sq_measureFourier_eq_cauchy μ (y := 1) one_pos
  have hcauchy0 :
      ∫ x : ℝ, ‖∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * ((1 : ℝ) : ℂ)))⁻¹ ∂μ‖ ^ 2 = 0 := by
    have hcongr : (fun x : ℝ ↦
        ‖∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * ((1 : ℝ) : ℂ)))⁻¹ ∂μ‖ ^ 2) = fun _ ↦ 0 := by
      ext x; rw [hF_zero x]; simp
    rw [hcongr, integral_zero]
  rw [hcauchy0, mul_zero] at hpl
  have hf_cont : Continuous fun t : ℝ ↦ Real.exp (-2 * 1 * t) * ‖measureFourier μ t‖ ^ 2 := by
    have hc := continuous_measureFourier μ; fun_prop
  have hf_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * 1 * t) * ‖measureFourier μ t‖ ^ 2)
      (Ioi 0) volume := by
    refine ((integrableOn_exp_mul_Ioi (by norm_num : -(2 * (1 : ℝ)) < 0) 0).mul_const
      ((μ Set.univ).toReal ^ 2)).mono' hf_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      show -2 * (1 : ℝ) * t = -(2 * 1) * t by ring]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_measureFourier_le μ t) 2) (Real.exp_pos _).le
  have h0 : ‖measureFourier μ 0‖ = 1 := by simp
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (continuous_measureFourier μ).norm.continuousAt (1 / 2) (by norm_num)
  have hpos : 0 < ∫ t in Ioi (0 : ℝ), Real.exp (-2 * 1 * t) * ‖measureFourier μ t‖ ^ 2 := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      hf_int]
    have hsub : Ioo 0 (δ / 2) ⊆
        Function.support (fun t : ℝ ↦ Real.exp (-2 * 1 * t) * ‖measureFourier μ t‖ ^ 2) := by
      intro t ht; rw [Function.mem_support]
      have hdist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2]
      have hlt := hball hdist; rw [Real.dist_eq, h0] at hlt
      have hnorm_gt : 0 < ‖measureFourier μ t‖ := by linarith [(abs_lt.mp hlt).1]
      exact mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 hnorm_gt.ne')
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2 - 0) := ENNReal.ofReal_pos.mpr (by linarith)
      _ = (volume.restrict (Ioi 0)) (Ioo 0 (δ / 2)) := by
        rw [Measure.restrict_apply measurableSet_Ioo,
          inter_eq_left.mpr Ioo_subset_Ioi_self, Real.volume_Ioo]
      _ ≤ (volume.restrict (Ioi 0))
          (Function.support fun t : ℝ ↦ Real.exp (-2 * 1 * t) * ‖measureFourier μ t‖ ^ 2) :=
        measure_mono hsub
  linarith

private lemma tendsto_inv_log_mul_integral_finset_gapPoles
    {b₀ a₀ : ℝ} {K : Set ℤ} {a b : ℤ → ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) {βL βR : ℤ → ℝ} (J : Finset ℤ)
    (hJK : ∀ k ∈ J, k ∈ gapIndexSet K) :
    Tendsto (fun y : ℝ ↦ (Real.log y⁻¹)⁻¹ *
      ∫ x in Icc (b₀ - (a₀ - b₀)) (a₀ + (a₀ - b₀)),
        ‖∑ k ∈ J, ((βL k : ℂ) ^ 2 /
            (((x : ℂ) + Complex.I * (y : ℂ)) - (gapEndpointL b₀ a₀ a k : ℂ)) -
          (βR k : ℂ) ^ 2 /
            (((x : ℂ) + Complex.I * (y : ℂ)) - (gapEndpointR b₀ a₀ b k : ℂ)))‖)
      (𝓝[>] 0) (𝓝 (2 * ∑ k ∈ J, (βL k ^ 2 + βR k ^ 2))) := by
  let γ₀ : ℝ := a₀ - b₀
  have hγ₀ : 0 < γ₀ := sub_pos.mpr hcfg.1
  let m : ℕ := 2 * J.card
  let eqv : Fin m ≃ Fin 2 × {k : ℤ // k ∈ J} :=
    finProdFinEquiv.symm.trans ((Equiv.refl (Fin 2)).prodCongr J.equivFin.symm)
  let e_P : Fin 2 × {k : ℤ // k ∈ J} → ℝ := fun p ↦
    if p.1 = 0 then gapEndpointL b₀ a₀ a p.2.1 else gapEndpointR b₀ a₀ b p.2.1
  let w_P : Fin 2 × {k : ℤ // k ∈ J} → ℝ := fun p ↦
    if p.1 = 0 then βL p.2.1 ^ 2 else -(βR p.2.1 ^ 2)
  have he_P_inj : Function.Injective e_P := by
    rintro ⟨s₁, ⟨k₁, hk₁J⟩⟩ ⟨s₂, ⟨k₂, hk₂J⟩⟩ h_eq
    have hk₁ : k₁ ∈ gapIndexSet K := hJK k₁ hk₁J
    have hk₂ : k₂ ∈ gapIndexSet K := hJK k₂ hk₂J
    fin_cases s₁ <;> fin_cases s₂
    · change gapEndpointL b₀ a₀ a k₁ = gapEndpointL b₀ a₀ a k₂ at h_eq
      have hk_eq : k₁ = k₂ := by
        by_contra hne; exact ((gapEndpoints_pairwise_distinct hcfg hk₁ hk₂).2 hne).1 h_eq
      subst hk_eq; rfl
    · change gapEndpointL b₀ a₀ a k₁ = gapEndpointR b₀ a₀ b k₂ at h_eq
      exact absurd h_eq (gapEndpoints_pairwise_distinct hcfg hk₁ hk₂).1
    · change gapEndpointR b₀ a₀ b k₁ = gapEndpointL b₀ a₀ a k₂ at h_eq
      exact absurd h_eq.symm (gapEndpoints_pairwise_distinct hcfg hk₂ hk₁).1
    · change gapEndpointR b₀ a₀ b k₁ = gapEndpointR b₀ a₀ b k₂ at h_eq
      have hk_eq : k₁ = k₂ := by
        by_contra hne; exact ((gapEndpoints_pairwise_distinct hcfg hk₁ hk₂).2 hne).2 h_eq
      subst hk_eq; rfl
  have he_in : ∀ i : Fin m, b₀ - γ₀ < e_P (eqv i) ∧ e_P (eqv i) < a₀ + γ₀ := fun i ↦ by
    have hk : (eqv i).2.1 ∈ gapIndexSet K := hJK _ (eqv i).2.2
    dsimp only [e_P]
    split_ifs
    · have hmem := gapEndpointL_mem_Icc hcfg hk
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    · have hmem := gapEndpointR_mem_Icc hcfg hk
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hw_sum : ∑ i : Fin m, |w_P (eqv i)| = ∑ k ∈ J, (βL k ^ 2 + βR k ^ 2) := by
    rw [eqv.sum_comp (fun p ↦ |w_P p|), Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.isValue, w_P, ↓reduceIte, one_ne_zero, abs_neg]
    rw [← Finset.sum_add_distrib, ← Finset.sum_coe_sort J]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
  have hS_eq : ∀ y x : ℝ,
      (∑ i : Fin m, (w_P (eqv i) : ℂ) / ((x : ℂ) + Complex.I * (y : ℂ) - (e_P (eqv i) : ℂ))) =
        ∑ k ∈ J, ((βL k : ℂ) ^ 2 /
            (((x : ℂ) + Complex.I * (y : ℂ)) - (gapEndpointL b₀ a₀ a k : ℂ)) -
          (βR k : ℂ) ^ 2 /
            (((x : ℂ) + Complex.I * (y : ℂ)) - (gapEndpointR b₀ a₀ b k : ℂ))) := fun y x ↦ by
    rw [eqv.sum_comp (fun p ↦ (w_P p : ℂ) / ((x : ℂ) + Complex.I * (y : ℂ) - (e_P p : ℂ))),
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.isValue, w_P, e_P, ↓reduceIte, one_ne_zero,
      Complex.ofReal_neg, Complex.ofReal_pow, neg_div]
    rw [← Finset.sum_add_distrib, ← Finset.sum_coe_sort J]
    exact Finset.sum_congr rfl fun k _ ↦ (sub_eq_add_neg _ _).symm
  have h1 := tendsto_inv_log_mul_integral_sum_poles (e_P ∘ eqv) (w_P ∘ eqv)
    (he_P_inj.comp eqv.injective) he_in
  rw [show (∑ i : Fin m, |(w_P ∘ eqv) i|) = ∑ k ∈ J, (βL k ^ 2 + βR k ^ 2) from hw_sum] at h1
  exact h1.congr fun y ↦ by simp only [Function.comp_apply, γ₀, hS_eq]

private lemma integral_tail_cauchy_sub_finset_le
    {b₀ a₀ y η : ℝ} {K : Set ℤ} [DecidablePred (· ∈ gapIndexSet K)] {a b : ℤ → ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {βL βR : ℤ → ℝ}
    (hsum_sq : Summable fun k : ℤ ↦ if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0)
    (hpf : ∀ z : ℂ, 0 < z.im →
      (∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ) ^ 2 =
        ∑' k : ℤ, if k ∈ gapIndexSet K then
          (βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)) -
            (βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ))
        else 0)
    (J : Finset ℤ)
    (htail_le : ∑' k : ↥(J : Set ℤ)ᶜ,
      (if k.1 ∈ gapIndexSet K then βL k.1 ^ 2 + βR k.1 ^ 2 else 0) ≤ η)
    (hy : 0 < y) (hy_half : y ≤ 1 / 2) :
    |(∫ x in Icc (b₀ - (a₀ - b₀)) (a₀ + (a₀ - b₀)),
        ‖∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ‖ ^ 2) -
      ∫ x in Icc (b₀ - (a₀ - b₀)) (a₀ + (a₀ - b₀)),
        ‖∑ k ∈ J, if k ∈ gapIndexSet K then
            (βL k : ℂ) ^ 2 / (((x : ℂ) + Complex.I * (y : ℂ)) - (gapEndpointL b₀ a₀ a k : ℂ)) -
              (βR k : ℂ) ^ 2 / (((x : ℂ) + Complex.I * (y : ℂ)) - (gapEndpointR b₀ a₀ b k : ℂ))
          else 0‖| ≤
      (2 + 2 * Real.log (4 * (a₀ - b₀) + 1) / Real.log 2) * Real.log y⁻¹ * η := by
  let γ₀ : ℝ := a₀ - b₀
  have hb₀a₀ : b₀ < a₀ := hcfg.1
  have hγ₀ : 0 < γ₀ := sub_pos.mpr hb₀a₀
  let I_box : Set ℝ := Icc (b₀ - γ₀) (a₀ + γ₀)
  let C_I : ℝ := 2 + 2 * Real.log (4 * γ₀ + 1) / Real.log 2
  have hC_I_pos : 0 < C_I := by
    dsimp only [C_I]
    have h1 : 0 ≤ Real.log (4 * γ₀ + 1) := Real.log_nonneg (by linarith)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hlog_pos : 0 < Real.log y⁻¹ := Real.log_pos ((one_lt_inv₀ hy).mpr (by linarith))
  let g : ℤ → ℝ := fun k ↦ if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k ↦ by dsimp only [g]; split_ifs <;> positivity
  let term : ℝ → ℤ → ℂ := fun x k ↦
    if k ∈ gapIndexSet K then
      (βL k : ℂ) ^ 2 / (((x : ℂ) + Complex.I * (y : ℂ)) - (gapEndpointL b₀ a₀ a k : ℂ)) -
        (βR k : ℂ) ^ 2 / (((x : ℂ) + Complex.I * (y : ℂ)) - (gapEndpointR b₀ a₀ b k : ℂ))
    else 0
  let dom : ℝ → ℤ → ℝ := fun x k ↦
    if k ∈ gapIndexSet K then
      βL k ^ 2 * (Real.sqrt ((x - gapEndpointL b₀ a₀ a k) ^ 2 + y ^ 2))⁻¹ +
        βR k ^ 2 * (Real.sqrt ((x - gapEndpointR b₀ a₀ b k) ^ 2 + y ^ 2))⁻¹
    else 0
  have hdom_nonneg : ∀ x k, 0 ≤ dom x k := fun x k ↦ by dsimp only [dom]; split_ifs <;> positivity
  have hterm_le_dom : ∀ x k, ‖term x k‖ ≤ dom x k := fun x k ↦ by
    dsimp only [term, dom]
    split_ifs with hk
    · refine (norm_sub_le _ _).trans_eq ?_
      simp only [div_eq_mul_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, norm_inv_complex_shift_eq]
    · simp
  have hdom_le_g : ∀ x k, dom x k ≤ y⁻¹ * g k := fun x k ↦ by
    dsimp only [dom, g]
    split_ifs with hk
    · rw [mul_add, mul_comm y⁻¹, mul_comm y⁻¹]
      refine add_le_add (mul_le_mul_of_nonneg_left (inv_anti₀ hy ?_) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (inv_anti₀ hy ?_) (sq_nonneg _))
      · calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy.le).symm
          _ ≤ Real.sqrt ((x - gapEndpointL b₀ a₀ a k) ^ 2 + y ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
      · calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy.le).symm
          _ ≤ Real.sqrt ((x - gapEndpointR b₀ a₀ b k) ^ 2 + y ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    · simp
  have hdom_int_le : ∀ k, ∫ x in I_box, dom x k ≤ C_I * Real.log y⁻¹ * g k := fun k ↦ by
    dsimp only [dom, g]
    split_ifs with hk
    · have hcontL : Continuous fun x : ℝ ↦
          βL k ^ 2 * (Real.sqrt ((x - gapEndpointL b₀ a₀ a k) ^ 2 + y ^ 2))⁻¹ :=
        continuous_const.mul ((Real.continuous_sqrt.comp (by fun_prop)).inv₀
          fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
      have hcontR : Continuous fun x : ℝ ↦
          βR k ^ 2 * (Real.sqrt ((x - gapEndpointR b₀ a₀ b k) ^ 2 + y ^ 2))⁻¹ :=
        continuous_const.mul ((Real.continuous_sqrt.comp (by fun_prop)).inv₀
          fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
      rw [integral_add (hcontL.continuousOn.integrableOn_compact isCompact_Icc)
        (hcontR.continuousOn.integrableOn_compact isCompact_Icc),
        integral_const_mul, integral_const_mul]
      have hIcc_eq_Ioc : ∀ f : ℝ → ℝ, ∫ x in I_box, f x =
          ∫ x in (b₀ - γ₀)..(a₀ + γ₀), f x := fun f ↦ by
        rw [intervalIntegral.integral_of_le (by linarith : b₀ - γ₀ ≤ a₀ + γ₀)]
        exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
      rw [hIcc_eq_Ioc, hIcc_eq_Ioc]
      have hL := integral_inv_sqrt_sq_add_sq_le hb₀a₀ (gapEndpointL_mem_Icc hcfg hk) hy hy_half
      have hR := integral_inv_sqrt_sq_add_sq_le hb₀a₀ (gapEndpointR_mem_Icc hcfg hk) hy hy_half
      have hadd := add_le_add (mul_le_mul_of_nonneg_left hL (sq_nonneg (βL k)))
        (mul_le_mul_of_nonneg_left hR (sq_nonneg (βR k)))
      dsimp only [C_I, γ₀] at hadd ⊢
      linarith
    · simp
  let F_sq : ℝ → ℝ := fun x ↦ ‖∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ‖ ^ 2
  have hF_int : Integrable F_sq volume := integrable_norm_sq_cauchy μ hy
  have hsum_compl_g : Summable fun k : ↥(J : Set ℤ)ᶜ ↦ g k.1 := J.summable_compl_iff.mpr hsum_sq
  have hpt_tail : ∀ x : ℝ, |F_sq x - ‖∑ k ∈ J, term x k‖| ≤
      ∑' k : ↥(J : Set ℤ)ᶜ, dom x k.1 := by
    intro x
    have hpf_x := hpf ((x : ℂ) + Complex.I * (y : ℂ)) (by simp [hy])
    have hF_eq : F_sq x = ‖∑' k : ℤ, term x k‖ := by dsimp only [F_sq, term]; rw [← norm_pow, hpf_x]
    have hsum_term : Summable (term x) :=
      Summable.of_norm_bounded (hsum_sq.mul_left y⁻¹) fun k ↦
        (hterm_le_dom x k).trans (hdom_le_g x k)
    have hsum_dom_compl : Summable fun k : ↥(J : Set ℤ)ᶜ ↦ dom x k.1 :=
      J.summable_compl_iff.mpr (Summable.of_nonneg_of_le (hdom_nonneg x)
        (hdom_le_g x) (hsum_sq.mul_left y⁻¹))
    rw [hF_eq, ← hsum_term.sum_add_tsum_compl (s := J)]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_cancel_left]
    exact tsum_of_norm_bounded hsum_dom_compl.hasSum fun k ↦ hterm_le_dom x k.1
  have hdom_cont : ∀ k : ℤ, Continuous (fun x : ℝ ↦ dom x k) := fun k ↦ by
    dsimp only [dom]
    split_ifs
    · exact (continuous_const.mul ((Real.continuous_sqrt.comp (by fun_prop)).inv₀
        fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')).add
        (continuous_const.mul ((Real.continuous_sqrt.comp (by fun_prop)).inv₀
          fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'))
    · exact continuous_const
  have hdom_int_compl : ∀ k : ↥(J : Set ℤ)ᶜ,
      IntegrableOn (fun x : ℝ ↦ dom x k.1) I_box volume := fun k ↦
    (hdom_cont k.1).continuousOn.integrableOn_compact isCompact_Icc
  have hsum_int_dom : Summable fun k : ↥(J : Set ℤ)ᶜ ↦ ∫ x in I_box, dom x k.1 :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun x ↦ hdom_nonneg x k.1)
      (fun k ↦ hdom_int_le k.1) (hsum_compl_g.mul_left (C_I * Real.log y⁻¹))
  have hsum_int_norm : Summable fun k : ↥(J : Set ℤ)ᶜ ↦ ∫ x in I_box, ‖dom x k.1‖ := by
    refine hsum_int_dom.congr fun k ↦ ?_
    exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦
      (Real.norm_of_nonneg (hdom_nonneg x k.1)).symm
  have htsum_int_eq : ∫ x in I_box, (∑' k : ↥(J : Set ℤ)ᶜ, dom x k.1) =
      ∑' k : ↥(J : Set ℤ)ᶜ, ∫ x in I_box, dom x k.1 :=
    (integral_tsum_of_summable_integral_norm hdom_int_compl hsum_int_norm).symm
  have hcont_SJ : Continuous fun x : ℝ ↦ ‖∑ k ∈ J, term x k‖ := by
    have hterm_c : ∀ k : ℤ, Continuous fun x : ℝ ↦ term x k := fun k ↦ by
      dsimp only [term]
      split_ifs
      · refine (continuous_const.div (by fun_prop) fun x h ↦ ?_).sub
          (continuous_const.div (by fun_prop) fun x h ↦ ?_)
        · have him := congrArg Complex.im h; simp at him; linarith
        · have him := congrArg Complex.im h; simp at him; linarith
      · exact continuous_const
    fun_prop
  have hint_SJ : IntegrableOn (fun x : ℝ ↦ ‖∑ k ∈ J, term x k‖) I_box volume :=
    hcont_SJ.continuousOn.integrableOn_compact isCompact_Icc
  have hint_tsum_dom : IntegrableOn (fun x : ℝ ↦ ∑' k : ↥(J : Set ℤ)ᶜ, dom x k.1) I_box volume := by
    have hmeas : Measurable fun x : ℝ ↦ ∑' k : ↥(J : Set ℤ)ᶜ, dom x k.1 :=
      Measurable.tsum fun k ↦ (hdom_cont k.1).measurable
    refine (integrableOn_const (C := y⁻¹ * ∑' k : ↥(J : Set ℤ)ᶜ, g k.1)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).mono'
      hmeas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    have hsum_dom_compl : Summable fun k : ↥(J : Set ℤ)ᶜ ↦ dom x k.1 :=
      J.summable_compl_iff.mpr (Summable.of_nonneg_of_le (hdom_nonneg x)
        (hdom_le_g x) (hsum_sq.mul_left y⁻¹))
    have hnn : 0 ≤ ∑' k : ↥(J : Set ℤ)ᶜ, dom x k.1 := tsum_nonneg fun k ↦ hdom_nonneg x k.1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, ← tsum_mul_left]
    exact hsum_dom_compl.tsum_le_tsum (fun k ↦ hdom_le_g x k.1) (hsum_compl_g.mul_left y⁻¹)
  calc |(∫ x in I_box, F_sq x) - ∫ x in I_box, ‖∑ k ∈ J, term x k‖|
      = ‖∫ x in I_box, (F_sq x - ‖∑ k ∈ J, term x k‖)‖ := by
        rw [integral_sub hF_int.integrableOn hint_SJ, Real.norm_eq_abs]
    _ ≤ ∫ x in I_box, ‖F_sq x - ‖∑ k ∈ J, term x k‖‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in I_box, ∑' k : ↥(J : Set ℤ)ᶜ, dom x k.1 :=
        integral_mono (hF_int.integrableOn.sub hint_SJ).norm hint_tsum_dom fun x ↦ by
          simpa only [Real.norm_eq_abs] using hpt_tail x
    _ = ∑' k : ↥(J : Set ℤ)ᶜ, ∫ x in I_box, dom x k.1 := htsum_int_eq
    _ ≤ ∑' k : ↥(J : Set ℤ)ᶜ, C_I * Real.log y⁻¹ * g k.1 :=
        hsum_int_dom.tsum_le_tsum (fun k ↦ hdom_int_le k.1)
          (hsum_compl_g.mul_left (C_I * Real.log y⁻¹))
    _ = C_I * Real.log y⁻¹ * ∑' k : ↥(J : Set ℤ)ᶜ, g k.1 := tsum_mul_left
    _ ≤ C_I * Real.log y⁻¹ * η :=
        mul_le_mul_of_nonneg_left htail_le (mul_nonneg hC_I_pos.le hlog_pos.le)

/-- **Logarithmic Cauchy-norm asymptotic**: for any Borel probability measure `μ` supported on
`[b₀, a₀]` whose squared Borel transform admits a summable endpoint-residue expansion on `ℂ⁺`,
`(log y⁻¹)⁻¹ ∫_ℝ ‖∫ (E - (x + i y))⁻¹ dμ(E)‖² dx → 2 ∑_{k ∈ K₀} (β_{k,-}² + β_{k,+}²)` as
`y → 0⁺`. -/
theorem tendsto_integral_norm_sq_cauchy_div_log {b₀ a₀ : ℝ} {K : Set ℤ}
    [DecidablePred (· ∈ gapIndexSet K)] {a b : ℤ → ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc b₀ a₀)ᶜ = 0) {βL βR : ℤ → ℝ}
    (hsum_sq : Summable fun k : ℤ ↦ if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0)
    (hpf : ∀ z : ℂ, 0 < z.im →
      (∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ) ^ 2 =
        ∑' k : ℤ, if k ∈ gapIndexSet K then
          (βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)) -
            (βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ))
        else 0) :
    Tendsto (fun y : ℝ ↦ (Real.log y⁻¹)⁻¹ *
      ∫ x : ℝ, ‖∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ‖ ^ 2)
      (𝓝[>] 0)
      (𝓝 (2 * ∑' k : ℤ, if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0)) := by
  let γ₀ : ℝ := a₀ - b₀
  have hb₀a₀ : b₀ < a₀ := hcfg.1
  have hγ₀ : 0 < γ₀ := sub_pos.mpr hb₀a₀
  let I_box : Set ℝ := Icc (b₀ - γ₀) (a₀ + γ₀)
  let C_I : ℝ := 2 + 2 * Real.log (4 * γ₀ + 1) / Real.log 2
  have hC_I_pos : 0 < C_I := by
    dsimp only [C_I]
    have h1 : 0 ≤ Real.log (4 * γ₀ + 1) := Real.log_nonneg (by linarith)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let g : ℤ → ℝ := fun k ↦ if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k ↦ by dsimp only [g]; split_ifs <;> positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (2 * (C_I + 2))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨J₀, hJ₀⟩ := summable_iff_vanishing_norm.mp hsum_sq η hη
  let J : Finset ℤ := J₀.filter fun k ↦ k ∈ gapIndexSet K
  have hJK : ∀ k ∈ J, k ∈ gapIndexSet K := fun k hk ↦ (Finset.mem_filter.mp hk).2
  have htail_le : ∑' k : ↥(J : Set ℤ)ᶜ, g k ≤ η := by
    have hsum_compl : Summable fun k : ↥(J : Set ℤ)ᶜ ↦ g k := J.summable_compl_iff.mpr hsum_sq
    refine hsum_compl.tsum_le_of_sum_le fun F ↦ ?_
    let emb : ↥(J : Set ℤ)ᶜ ↪ ℤ := ⟨Subtype.val, Subtype.val_injective⟩
    let F' : Finset ℤ := F.map emb
    let F'' : Finset ℤ := F'.filter fun k ↦ k ∈ gapIndexSet K
    have hdisj_J₀ : Disjoint F'' J₀ := by
      rw [Finset.disjoint_left]
      intro k hkF'' hkJ₀
      rcases Finset.mem_filter.mp hkF'' with ⟨hkF', hkK⟩
      rcases Finset.mem_map.mp hkF' with ⟨⟨x, hxJ⟩, _, rfl⟩
      exact hxJ (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hkJ₀, hkK⟩))
    have hlt := hJ₀ F'' hdisj_J₀
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hg_nonneg k)] at hlt
    have heq_sum : ∑ x ∈ F, g x.1 = ∑ k ∈ F'', g k := by
      have hmap : ∑ k ∈ F', g k = ∑ x ∈ F, g x.1 := Finset.sum_map F emb g
      rw [← hmap]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hkF' hknot ↦ ?_
      have hknotK : k ∉ gapIndexSet K := fun hkK ↦ hknot (Finset.mem_filter.mpr ⟨hkF', hkK⟩)
      simp [g, hknotK]
    exact (heq_sum ▸ hlt).le
  have hsum_split : (∑ k ∈ J, g k) + ∑' k : ↥(J : Set ℤ)ᶜ, g k = ∑' k : ℤ, g k :=
    hsum_sq.sum_add_tsum_compl
  let term : ℝ → ℝ → ℤ → ℂ := fun y x k ↦
    if k ∈ gapIndexSet K then
      (βL k : ℂ) ^ 2 / (((x : ℂ) + Complex.I * (y : ℂ)) - (gapEndpointL b₀ a₀ a k : ℂ)) -
        (βR k : ℂ) ^ 2 / (((x : ℂ) + Complex.I * (y : ℂ)) - (gapEndpointR b₀ a₀ b k : ℂ))
    else 0
  have h_fin_lim : Tendsto (fun y : ℝ ↦ (Real.log y⁻¹)⁻¹ *
      ∫ x in I_box, ‖∑ k ∈ J, term y x k‖) (𝓝[>] 0) (𝓝 (2 * ∑ k ∈ J, g k)) := by
    have h1 := tendsto_inv_log_mul_integral_finset_gapPoles hcfg (βL := βL) (βR := βR) J hJK
    have hsum_g : ∑ k ∈ J, (βL k ^ 2 + βR k ^ 2) = ∑ k ∈ J, g k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [g, hJK k hk]
    rw [hsum_g] at h1
    refine h1.congr fun y ↦ ?_
    congr 1; refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by simp [term, hJK k hk]
  have h_out_lim : Tendsto (fun y : ℝ ↦ (Real.log y⁻¹)⁻¹ * (2 / γ₀)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)).mul_const (2 / γ₀)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
    h_fin_lim.eventually (Metric.ball_mem_nhds _ (div_pos hε (by norm_num : (0 : ℝ) < 4))),
    h_out_lim.eventually (gt_mem_nhds (div_pos hε (by norm_num : (0 : ℝ) < 4)))]
    with y ⟨hy, hy_half⟩ hfin_ball hout_lt
  have hlog_pos : 0 < Real.log y⁻¹ := Real.log_pos ((one_lt_inv₀ hy).mpr (by linarith))
  let F_sq : ℝ → ℝ := fun x ↦ ‖∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ‖ ^ 2
  have hsplit_R : ∫ x : ℝ, F_sq x = (∫ x in I_box, F_sq x) + ∫ x in I_boxᶜ, F_sq x :=
    (integral_add_compl measurableSet_Icc (integrable_norm_sq_cauchy μ hy)).symm
  have htail_I : |(∫ x in I_box, F_sq x) - ∫ x in I_box, ‖∑ k ∈ J, term y x k‖| ≤
      C_I * Real.log y⁻¹ * η :=
    integral_tail_cauchy_sub_finset_le hcfg μ hsum_sq hpf J htail_le hy hy_half.le
  have hout_I : 0 ≤ ∫ x in I_boxᶜ, F_sq x ∧ ∫ x in I_boxᶜ, F_sq x ≤ 2 / γ₀ :=
    ⟨integral_nonneg fun _ ↦ sq_nonneg _, integral_compl_norm_sq_cauchy_le hb₀a₀ μ hsupp⟩
  rw [Real.dist_eq]
  rw [Real.dist_eq] at hfin_ball
  let A_tot : ℝ := (Real.log y⁻¹)⁻¹ * ∫ x : ℝ, F_sq x
  let A_box : ℝ := (Real.log y⁻¹)⁻¹ * ∫ x in I_box, F_sq x
  let A_fin : ℝ := (Real.log y⁻¹)⁻¹ * ∫ x in I_box, ‖∑ k ∈ J, term y x k‖
  let A_out : ℝ := (Real.log y⁻¹)⁻¹ * ∫ x in I_boxᶜ, F_sq x
  have h1 : |A_box - A_fin| ≤ C_I * η := by
    dsimp only [A_box, A_fin]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hlog_pos)]
    calc (Real.log y⁻¹)⁻¹ * |(∫ x in I_box, F_sq x) - ∫ x in I_box, ‖∑ k ∈ J, term y x k‖|
        ≤ (Real.log y⁻¹)⁻¹ * (C_I * Real.log y⁻¹ * η) :=
          mul_le_mul_of_nonneg_left htail_I (inv_nonneg.mpr hlog_pos.le)
      _ = C_I * η := by rw [← mul_assoc, mul_left_comm, inv_mul_cancel₀ hlog_pos.ne', mul_one]
  have h2 : |A_out| < ε / 4 := by
    dsimp only [A_out]
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hlog_pos.le) hout_I.1)]
    exact (mul_le_mul_of_nonneg_left hout_I.2 (inv_nonneg.mpr hlog_pos.le)).trans_lt hout_lt
  have h3 : |2 * ∑ k ∈ J, g k - 2 * ∑' k : ℤ, g k| ≤ 2 * η := by
    have hnn_t : 0 ≤ 2 * ∑' k : ↥(J : Set ℤ)ᶜ, g k.1 :=
      mul_nonneg (by norm_num) (tsum_nonneg fun k ↦ hg_nonneg k.1)
    rw [← hsum_split, mul_add, sub_add_cancel_left, abs_neg, abs_of_nonneg hnn_t]
    exact mul_le_mul_of_nonneg_left htail_le (by norm_num)
  have hη_bound : (C_I + 2) * η = ε / 2 := by
    dsimp only [η]; field_simp [(by positivity : C_I + 2 ≠ 0)]
  let D1 : ℝ := A_box - A_fin
  let D2 : ℝ := A_fin - 2 * ∑ k ∈ J, g k
  let D3 : ℝ := 2 * ∑ k ∈ J, g k - 2 * ∑' k : ℤ, g k
  let D4 : ℝ := A_out
  have hdecomp : A_tot - 2 * ∑' k : ℤ, g k = D1 + D2 + D3 + D4 := by
    dsimp only [A_tot, A_box, A_fin, A_out, D1, D2, D3, D4]; rw [hsplit_R, mul_add]; ring
  change |A_tot - 2 * ∑' k : ℤ, g k| < ε
  rw [hdecomp]
  have habs : |D1 + D2 + D3 + D4| ≤ |D1| + |D2| + |D3| + |D4| := by
    linarith [abs_add_le (D1 + D2 + D3) D4, abs_add_le (D1 + D2) D3, abs_add_le D1 D2]
  linarith

/-- **Exact logarithmic asymptotics of time-averaged squared Fourier transform**: for any Borel
probability measure `μ` supported on `[b₀, a₀]` whose squared Borel transform admits a summable
endpoint-residue pole expansion on `ℂ⁺`,
`(log T)⁻¹ ∫_0^T ‖measureFourier μ t‖² dt → π⁻¹ ∑_{k ∈ K₀} (β_{k,-}² + β_{k,+}²) > 0` as
`T → +∞`. -/
theorem tendsto_integral_norm_sq_measureFourier_div_log_of_poleExpansion
    {b₀ a₀ : ℝ} {K : Set ℤ} [DecidablePred (· ∈ gapIndexSet K)] {a b : ℤ → ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc b₀ a₀)ᶜ = 0) {βL βR : ℤ → ℝ}
    (hsum_sq : Summable fun k : ℤ ↦ if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0)
    (hpf : ∀ z : ℂ, 0 < z.im →
      (∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ) ^ 2 =
        ∑' k : ℤ, if k ∈ gapIndexSet K then
          (βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)) -
            (βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ))
        else 0) :
    Tendsto (fun T : ℝ ↦ (Real.log T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖measureFourier μ t‖ ^ 2) atTop
      (𝓝 (Real.pi⁻¹ * ∑' k : ℤ, if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0)) ∧
      0 < Real.pi⁻¹ * ∑' k : ℤ, if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0 := by
  let S_μ : ℝ := ∑' k : ℤ, if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0
  have hS_pos : 0 < S_μ := tsum_endpointBeta_sq_pos_of_poleExpansion μ hsum_sq hpf
  refine ⟨?_, mul_pos (inv_pos.mpr Real.pi_pos) hS_pos⟩
  have hcauchy := tendsto_integral_norm_sq_cauchy_div_log hcfg μ hsupp hsum_sq hpf
  have habel_y : Tendsto (fun y : ℝ ↦ (Real.log y⁻¹)⁻¹ *
      ∫ t in Ioi (0 : ℝ), Real.exp (-2 * y * t) * ‖measureFourier μ t‖ ^ 2)
      (𝓝[>] 0) (𝓝 (Real.pi⁻¹ * S_μ)) := by
    have hmul := hcauchy.const_mul (2 * Real.pi)⁻¹
    rw [show (2 * Real.pi)⁻¹ * (2 * S_μ) = Real.pi⁻¹ * S_μ by field_simp [Real.pi_ne_zero]] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [integral_Ioi_exp_mul_norm_sq_measureFourier_eq_cauchy μ hy]
    ring
  have hmap_half : Tendsto (fun s : ℝ ↦ s / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (continuous_id.div_const (2 : ℝ)).tendsto (0 : ℝ)),
      eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ half_pos hs⟩
  have hlog_ratio : Tendsto (fun s : ℝ ↦ Real.log (s / 2)⁻¹ / Real.log s⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hsv := (Asymptotics.isSlowlyVarying_log.tendsto_div (by norm_num : (0 : ℝ) < 2)).comp
      tendsto_inv_nhdsGT_zero
    exact hsv.congr fun s ↦ by
      change Real.log (2 * s⁻¹) / Real.log s⁻¹ = Real.log (s / 2)⁻¹ / Real.log s⁻¹
      rw [inv_div, ← div_eq_mul_inv]
  have hlaplace : Tendsto (fun s : ℝ ↦
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * ‖measureFourier μ t‖ ^ 2) /
        (s ^ (-(0 : ℝ)) * Real.log s⁻¹))
      (𝓝[>] 0) (𝓝 (Real.pi⁻¹ * S_μ)) := by
    have hprod := (habel_y.comp hmap_half).mul hlog_ratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s ⟨hs, hs1⟩
    have hs_half_lt : s / 2 < 1 := by linarith
    have hlog1 : Real.log (s / 2)⁻¹ ≠ 0 :=
      (Real.log_pos ((one_lt_inv₀ (half_pos hs)).mpr hs_half_lt)).ne'
    have hlog2 : Real.log s⁻¹ ≠ 0 := (Real.log_pos ((one_lt_inv₀ hs).mpr hs1)).ne'
    have hlog1' : Real.log (2 / s) ≠ 0 := by rwa [← inv_div]
    have hlog2' : Real.log (1 / s) ≠ 0 := by rwa [one_div]
    dsimp only [Function.comp_apply]
    have hexp_eq : ∫ t in Ioi (0 : ℝ), Real.exp (-2 * (s / 2) * t) * ‖measureFourier μ t‖ ^ 2 =
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * ‖measureFourier μ t‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by congr 2; ring
    rw [hexp_eq, neg_zero, Real.rpow_zero, one_mul]
    field_simp [hlog1, hlog2, hlog1', hlog2']
  have hcont_f : Continuous fun t : ℝ ↦ ‖measureFourier μ t‖ ^ 2 :=
    (continuous_measureFourier μ).norm.pow 2
  have hint_s : ∀ s > 0,
      IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * ‖measureFourier μ t‖ ^ 2) (Ioi 0) volume := by
    intro s hs
    have hcont : Continuous fun t : ℝ ↦ Real.exp (-s * t) * ‖measureFourier μ t‖ ^ 2 := by fun_prop
    refine ((integrableOn_exp_mul_Ioi (by linarith : -s < 0) 0).mul_const
      ((μ Set.univ).toReal ^ 2)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_measureFourier_le μ t) 2) (Real.exp_pos _).le
  have htaub := Asymptotics.isSlowlyVarying_log.tendsto_integral_div_of_tendsto_laplace
    le_rfl (hcont_f.locallyIntegrable.locallyIntegrableOn (Ici 0)) hint_s
    (fun _ _ ↦ sq_nonneg _) hlaplace
  rw [zero_add, Real.Gamma_one, div_one] at htaub
  exact htaub.congr fun T ↦ by
    rw [Real.rpow_zero, one_mul, div_eq_inv_mul]

end AveragedFourierDecay

end Reflectionless
