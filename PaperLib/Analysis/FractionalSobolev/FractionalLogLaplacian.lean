module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import TauCeti.MeasureTheory.Integral.NormRpow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Fractional-Logarithmic Laplacian Symbol, Radial Integrals, and Dirichlet Spectral Theory

On a finite-dimensional real inner product space $E$ of dimension $d = \dim_{\mathbb{R}} E \ge 1$
and order $s > 0$, this module develops the Fourier multiplier symbol
$$m_{s,\ln}(\xi) = \lVert\xi\rVert^{2s} \ln(\lVert\xi\rVert^2)$$
of the fractional-logarithmic Laplacian $(-\Delta)^{s+\ln}$, together with:

1. **Symbol bounds (`fracLogSymbol`)**: global lower bound $-1/(s e) \le m_{s,\ln}(\xi)$,
   nonpositivity on the unit ball, nonnegativity and radial monotonicity outside the unit ball,
   and quadratic growth domination for $0 < s < 1$.
2. **Exact ball symbol integral (`integral_fracLogSymbol_ball`)**:
   $$\int_{B_R(0)} \lVert\xi\rVert^{2s} \ln(\lVert\xi\rVert^2)\,d\xi
     = d\,\omega_d\,R^{d+2s}\left(\frac{\ln(R^2)}{d+2s} - \frac{2}{(d+2s)^2}\right).$$
3. **Berezin–Li–Yau symbol integral lower bounds**: sharp lower bounds for
   $\int_E m_{s,\ln}(\xi) f(\xi)\,d\xi$ over measurable densities $0 \le f \le M_1$.
4. **Fractional-logarithmic energy form and Dirichlet spectrum (`MemFracLogEnergy`,
   `fracLogEnergyForm`, `IsFracLogDirichletSpectrum`)**: Plancherel quadratic form, Rayleigh–Ritz
   variational lower bound on orthogonal complements of the first $k$ eigenfunctions, and
   plane-wave spectral projection identities.

## Main declarations

- `FractionalLogLaplacian.fracLogSymbol`, `FractionalLogLaplacian.fracLogSymbol_def`,
  `FractionalLogLaplacian.neg_inv_mul_exp_le_fracLogSymbol`,
  `FractionalLogLaplacian.fracLogSymbol_monotoneOn_norm`: symbol definition, global lower bound,
  and radial monotonicity on $\{\lVert\xi\rVert \ge 1\}$.
- `FractionalLogLaplacian.integral_fracLogSymbol_ball`,
  `FractionalLogLaplacian.integral_fracLogSymbol_ball_one`,
  `FractionalLogLaplacian.integral_fracLogSymbol_ball_pos`: exact ball integral of $m_{s,\ln}$.
- `FractionalLogLaplacian.berezin_li_yau_fracLog_lower_global`,
  `FractionalLogLaplacian.berezin_li_yau_fracLog_lower`: Berezin–Li–Yau integral bounds.
- `FractionalLogLaplacian.sum_norm_sq_bochnerFourier_le_of_orthonormal`,
  `FractionalLogLaplacian.bochnerFourier_mul_exp_neg_inner`: Bessel inequality on bounded domains
  and modulation translation identity for `MeasureTheory.bochnerFourier`.
- `FractionalLogLaplacian.MemFracLogEnergy`, `FractionalLogLaplacian.fracLogEnergyForm`,
  `FractionalLogLaplacian.IsFracLogDirichletSpectrum`,
  `FractionalLogLaplacian.IsFracLogDirichletSpectrum.eigenvalue_eq_integral`: energy form,
  Dirichlet spectrum predicate, and diagonal eigenvalue energy identity.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace Real Topology

namespace FractionalLogLaplacian

section Symbol

variable {E : Type*} [NormedAddCommGroup E]

/-- Fourier symbol `ξ ↦ ‖ξ‖ ^ (2 * s) * Real.log (‖ξ‖ ^ 2)` of the fractional-logarithmic
Laplacian `(-Δ)^{s + ln}`. -/
@[expose]
def fracLogSymbol (s : ℝ) (ξ : E) : ℝ :=
  ‖ξ‖ ^ (2 * s) * Real.log (‖ξ‖ ^ 2)

/-- Definitional unfolding of `fracLogSymbol`. -/
theorem fracLogSymbol_def (s : ℝ) (ξ : E) :
    fracLogSymbol s ξ = ‖ξ‖ ^ (2 * s) * Real.log (‖ξ‖ ^ 2) := rfl

@[simp]
theorem fracLogSymbol_zero (s : ℝ) : fracLogSymbol s (0 : E) = 0 := by
  simp [fracLogSymbol]

@[simp]
theorem fracLogSymbol_of_norm_eq_one (s : ℝ) {ξ : E} (hξ : ‖ξ‖ = 1) :
    fracLogSymbol s ξ = 0 := by
  simp [fracLogSymbol, hξ]

/-- On the unit ball `‖ξ‖ ≤ 1`, `fracLogSymbol s ξ ≤ 0` for all `s : ℝ`. -/
theorem fracLogSymbol_nonpos_of_norm_le_one (s : ℝ) {ξ : E} (hξ : ‖ξ‖ ≤ 1) :
    fracLogSymbol s ξ ≤ 0 := by
  rw [fracLogSymbol_def]
  have h1 : 0 ≤ ‖ξ‖ ^ (2 * s) := Real.rpow_nonneg (norm_nonneg ξ) _
  have h2 : Real.log (‖ξ‖ ^ 2) ≤ 0 := Real.log_nonpos (sq_nonneg _) (by nlinarith [norm_nonneg ξ])
  exact mul_nonpos_of_nonneg_of_nonpos h1 h2

/-- Outside the open unit ball `1 ≤ ‖ξ‖`, `0 ≤ fracLogSymbol s ξ` for all `s : ℝ`. -/
theorem fracLogSymbol_nonneg_of_one_le_norm (s : ℝ) {ξ : E} (hξ : 1 ≤ ‖ξ‖) :
    0 ≤ fracLogSymbol s ξ := by
  rw [fracLogSymbol_def]
  have h1 : 0 ≤ ‖ξ‖ ^ (2 * s) := Real.rpow_nonneg (norm_nonneg ξ) _
  have h2 : 0 ≤ Real.log (‖ξ‖ ^ 2) := Real.log_nonneg (by nlinarith)
  exact mul_nonneg h1 h2

/-- Radial monotonicity on `{1 ≤ ‖ξ‖}`: for `s ≥ 0` and `1 ≤ ‖ξ‖ ≤ ‖η‖`,
`fracLogSymbol s ξ ≤ fracLogSymbol s η`. -/
theorem fracLogSymbol_monotoneOn_norm {s : ℝ} (hs : 0 ≤ s) {ξ η : E}
    (hξ : 1 ≤ ‖ξ‖) (hξη : ‖ξ‖ ≤ ‖η‖) :
    fracLogSymbol s ξ ≤ fracLogSymbol s η := by
  rw [fracLogSymbol_def, fracLogSymbol_def]
  have hη : 1 ≤ ‖η‖ := hξ.trans hξη
  have hpow : ‖ξ‖ ^ (2 * s) ≤ ‖η‖ ^ (2 * s) :=
    Real.rpow_le_rpow (by positivity) hξη (by positivity)
  have hlog : Real.log (‖ξ‖ ^ 2) ≤ Real.log (‖η‖ ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith)
  exact mul_le_mul hpow hlog (Real.log_nonneg (by nlinarith))
    (Real.rpow_nonneg (by positivity) _)

/-- Global lower bound: for `s > 0` and all `ξ : E`,
`-(1 / (s * Real.exp 1)) ≤ fracLogSymbol s ξ`. -/
theorem neg_inv_mul_exp_le_fracLogSymbol {s : ℝ} (hs : 0 < s) (ξ : E) :
    -(1 / (s * Real.exp 1)) ≤ fracLogSymbol s ξ := by
  by_cases h1 : 1 ≤ ‖ξ‖
  · have hpos : 0 < 1 / (s * Real.exp 1) := by positivity
    linarith [fracLogSymbol_nonneg_of_one_le_norm s h1]
  push Not at h1
  by_cases h0 : ξ = 0
  · simp only [h0, fracLogSymbol_zero]
    have hpos : 0 < 1 / (s * Real.exp 1) := by positivity
    linarith
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
  rw [fracLogSymbol_def]
  have hlog_sq : Real.log (‖ξ‖ ^ 2) = 2 * Real.log ‖ξ‖ := by
    rw [Real.log_pow]; norm_num
  have ht_pos : 0 < ‖ξ‖ ^ (2 * s) := Real.rpow_pos_of_pos hnorm_pos _
  have hlog_t : Real.log (‖ξ‖ ^ (2 * s)) = 2 * s * Real.log ‖ξ‖ :=
    Real.log_rpow hnorm_pos (2 * s)
  -- Use `log y ≤ y - 1` applied to `y = 1 / (t * exp 1)`
  have hy_pos : 0 < 1 / (‖ξ‖ ^ (2 * s) * Real.exp 1) := by positivity
  have hlog_ineq := Real.log_le_sub_one_of_pos hy_pos
  rw [one_div, Real.log_inv, Real.log_mul ht_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    at hlog_ineq
  -- `- (log t + 1) ≤ (t * exp 1)⁻¹ - 1`, so `-(t * exp 1)⁻¹ ≤ log t`
  have hmul := mul_le_mul_of_nonneg_left (show -((‖ξ‖ ^ (2 * s) * Real.exp 1)⁻¹) ≤
      Real.log (‖ξ‖ ^ (2 * s)) by linarith) ht_pos.le
  have hsimp : ‖ξ‖ ^ (2 * s) * -((‖ξ‖ ^ (2 * s) * Real.exp 1)⁻¹) = -(Real.exp 1)⁻¹ := by
    field_simp [ht_pos.ne', (Real.exp_pos 1).ne']
  rw [hsimp, hlog_t] at hmul
  have hdiv : -(Real.exp 1)⁻¹ / s ≤ ‖ξ‖ ^ (2 * s) * (2 * Real.log ‖ξ‖) := by
    rw [div_le_iff₀ hs]
    linarith
  rw [hlog_sq]
  convert hdiv using 1
  field_simp [hs.ne', (Real.exp_pos 1).ne']

/-- Quadratic growth bound on `[0, 1)`: for `0 < s < 1`, there is `C > 0` such that
`|fracLogSymbol s ξ| ≤ C * (1 + ‖ξ‖ ^ 2)` for all `ξ : E`. -/
theorem exists_const_abs_fracLogSymbol_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C > 0, ∀ ξ : E, |fracLogSymbol s ξ| ≤ C * (1 + ‖ξ‖ ^ 2) := by
  let δ : ℝ := 2 - 2 * s
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨max (1 / (s * Real.exp 1)) (2 / δ), by positivity, fun ξ ↦ ?_⟩
  by_cases h1 : ‖ξ‖ ≤ 1
  · have hnonpos := fracLogSymbol_nonpos_of_norm_le_one s h1
    have hlow := neg_inv_mul_exp_le_fracLogSymbol hs₀ ξ
    rw [abs_of_nonpos hnonpos]
    calc -fracLogSymbol s ξ ≤ 1 / (s * Real.exp 1) := by linarith
      _ ≤ max (1 / (s * Real.exp 1)) (2 / δ) * 1 := by
          rw [mul_one]; exact le_max_left _ _
      _ ≤ max (1 / (s * Real.exp 1)) (2 / δ) * (1 + ‖ξ‖ ^ 2) := by
          gcongr; linarith [sq_nonneg ‖ξ‖]
  push Not at h1
  rw [abs_of_nonneg (fracLogSymbol_nonneg_of_one_le_norm s h1.le), fracLogSymbol_def]
  have hnorm_pos : 0 < ‖ξ‖ := zero_lt_one.trans h1
  have hlog_sq : Real.log (‖ξ‖ ^ 2) = 2 * Real.log ‖ξ‖ := by rw [Real.log_pow]; norm_num
  have hlog_le : Real.log (‖ξ‖ ^ δ) ≤ ‖ξ‖ ^ δ :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnorm_pos δ)).trans (by linarith)
  rw [Real.log_rpow hnorm_pos δ] at hlog_le
  have hlog_bound : Real.log ‖ξ‖ ≤ ‖ξ‖ ^ δ / δ := (le_div_iff₀' hδ).mpr hlog_le
  have hprod : ‖ξ‖ ^ (2 * s) * Real.log (‖ξ‖ ^ 2) ≤ (2 / δ) * ‖ξ‖ ^ 2 := by
    rw [hlog_sq]
    calc ‖ξ‖ ^ (2 * s) * (2 * Real.log ‖ξ‖)
        ≤ ‖ξ‖ ^ (2 * s) * (2 * (‖ξ‖ ^ δ / δ)) := by gcongr
      _ = (2 / δ) * (‖ξ‖ ^ (2 * s) * ‖ξ‖ ^ δ) := by ring
      _ = (2 / δ) * ‖ξ‖ ^ (2 * s + δ) := by rw [← Real.rpow_add hnorm_pos]
      _ = (2 / δ) * ‖ξ‖ ^ (2 : ℝ) := by dsimp [δ]; ring_nf
      _ = (2 / δ) * ‖ξ‖ ^ 2 := by norm_cast
  have hc_le : 2 / δ ≤ max (1 / (s * Real.exp 1)) (2 / δ) := le_max_right _ _
  have hmax_pos : 0 < max (1 / (s * Real.exp 1)) (2 / δ) := by positivity
  calc ‖ξ‖ ^ (2 * s) * Real.log (‖ξ‖ ^ 2)
      ≤ (2 / δ) * ‖ξ‖ ^ 2 := hprod
    _ ≤ max (1 / (s * Real.exp 1)) (2 / δ) * (1 + ‖ξ‖ ^ 2) := by
        nlinarith [sq_nonneg ‖ξ‖, hmax_pos]

end Symbol

section RadialIntegral

/-- Radial 1D antiderivative identity for `∫ r in 0..R, r ^ (p - 1) * Real.log (r ^ 2)` when
`p > 0` and `R > 0`. -/
theorem integral_rpow_mul_log_sq {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    ∫ r in (0 : ℝ)..R, r ^ (p - 1) * Real.log (r ^ 2) =
      R ^ p * (Real.log (R ^ 2) / p - 2 / p ^ 2) := by
  let F : ℝ → ℝ := fun r ↦ if r = 0 then 0 else r ^ p * (Real.log (r ^ 2) / p - 2 / p ^ 2)
  have hF_deriv : ∀ r ∈ Ioo (0 : ℝ) R,
      HasDerivAt F (r ^ (p - 1) * Real.log (r ^ 2)) r := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hlog_eq : ∀ᶠ x in 𝓝 r, F x = x ^ p * (2 * Real.log x / p - 2 / p ^ 2) := by
      filter_upwards [eventually_gt_nhds hr0] with x hx
      simp only [F, hx.ne', ↓reduceIte, Real.log_pow]
      push_cast
      ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hlog_eq
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * r ^ (p - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr0.ne')
    have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * Real.log x / p - 2 / p ^ 2) (2 * r⁻¹ / p) r :=
      (((Real.hasDerivAt_log hr0.ne').const_mul 2).div_const p).sub_const _
    convert hd1.mul hd2 using 1
    rw [Real.log_pow]
    push_cast
    have hrp : r ^ p = r * r ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add hr0, Real.rpow_one]
    rw [hrp]
    field_simp [hp.ne', hr0.ne']
    ring
  have hF_cont : ContinuousOn F (Icc 0 R) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      rw [ContinuousWithinAt, show F 0 = 0 by simp [F]]
      have h_lim : Tendsto (fun x : ℝ ↦ x ^ p * (2 * Real.log x / p - 2 / p ^ 2))
          (𝓝[>] 0) (𝓝 0) := by
        have h2 : Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) :=
          ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left
            nhdsWithin_le_nhds).trans (by simp [Real.zero_rpow hp.ne'])
        have h1 : Tendsto (fun x : ℝ ↦ x ^ p * Real.log x) (𝓝[>] 0) (𝓝 0) := by
          let q : ℝ := p / 2
          have hq : 0 < q := half_pos hp
          have hq_lim : Tendsto (fun x : ℝ ↦ x ^ q * (1 / (q * Real.exp 1))) (𝓝[>] 0) (𝓝 0) := by
            have hq0 : Tendsto (fun x : ℝ ↦ x ^ q) (𝓝[>] 0) (𝓝 0) :=
              ((Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.mono_left
                nhdsWithin_le_nhds).trans (by simp [Real.zero_rpow hq.ne'])
            simpa using hq0.mul_const (1 / (q * Real.exp 1))
          refine squeeze_zero_norm' ?_ hq_lim
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
          have hx0 : 0 < x := hx.1
          have hx1 : x ≤ 1 := hx.2.le
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _),
            abs_of_nonpos (Real.log_nonpos hx0.le hx1)]
          have hlog_b : -(1 / (q * Real.exp 1)) ≤ x ^ q * Real.log x := by
            have hy := Real.log_le_sub_one_of_pos (show 0 < 1 / (x ^ q * Real.exp 1) by positivity)
            rw [one_div, Real.log_inv, Real.log_mul (Real.rpow_pos_of_pos hx0 _).ne'
              (Real.exp_pos 1).ne', Real.log_exp, Real.log_rpow hx0] at hy
            have hmul := mul_le_mul_of_nonneg_left
              (show -((x ^ q * Real.exp 1)⁻¹) ≤ q * Real.log x by linarith)
              (Real.rpow_pos_of_pos hx0 q).le
            have hs1 : x ^ q * -((x ^ q * Real.exp 1)⁻¹) = -(Real.exp 1)⁻¹ := by
              field_simp [(Real.rpow_pos_of_pos hx0 q).ne', (Real.exp_pos 1).ne']
            rw [hs1] at hmul
            have hdiv : -(Real.exp 1)⁻¹ / q ≤ x ^ q * Real.log x :=
              (div_le_iff₀ hq).mpr (by linarith)
            have hq_eq : -(1 / (q * Real.exp 1)) = -(Real.exp 1)⁻¹ / q := by
              field_simp [hq.ne', (Real.exp_pos 1).ne']
            linarith
          have hxp : x ^ p = x ^ q * x ^ q := by
            rw [← Real.rpow_add hx0]; congr 1; dsimp [q]; ring
          calc x ^ p * (-Real.log x) = x ^ q * (x ^ q * (-Real.log x)) := by rw [hxp]; ring
            _ ≤ x ^ q * (1 / (q * Real.exp 1)) := by gcongr; linarith
        have h3 := (h1.const_mul (2 / p)).sub (h2.const_mul (2 / p ^ 2))
        simpa [sub_zero] using h3.congr' <| eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ by
          ring
      have h_gt : Tendsto F (𝓝[>] 0) (𝓝 0) := by
        refine h_lim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        simp only [F, hx.ne', ↓reduceIte, Real.log_pow]
        push_cast
        ring
      have h_ins : Tendsto F (𝓝[insert (0 : ℝ) (Ioi 0)] 0) (𝓝 0) := by
        rw [Metric.tendsto_nhdsWithin_nhds] at h_gt ⊢
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := h_gt ε hε
        refine ⟨δ, hδ_pos, fun x hx_ins hx_dist ↦ ?_⟩
        rcases hx_ins with rfl | hx_pos
        · simpa [F] using hε
        · exact hδ hx_pos hx_dist
      exact h_ins.mono_left (nhdsWithin_mono 0 fun x hx ↦ hx.1.eq_or_lt.imp Eq.symm id)
    · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      have h_eq : ∀ᶠ x in 𝓝 r, F x = x ^ p * (Real.log (x ^ 2) / p - 2 / p ^ 2) := by
        filter_upwards [eventually_gt_nhds hr_pos] with x hx
        simp [F, hx.ne']
      refine (ContinuousAt.congr ?_ (EventuallyEq.symm h_eq)).continuousWithinAt
      have hc1 : ContinuousAt (fun x : ℝ ↦ x ^ p) r :=
        Real.continuousAt_rpow_const r p (Or.inl hr_pos.ne')
      have hc2 : ContinuousAt (fun x : ℝ ↦ Real.log (x ^ 2) / p - 2 / p ^ 2) r := by
        have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (x ^ 2)) r :=
          ((continuous_pow 2).continuousAt).log (pow_ne_zero 2 hr_pos.ne')
        exact (hlog.div_const p).sub continuousAt_const
      exact hc1.mul hc2
  have hint_dom : IntervalIntegrable (fun r : ℝ ↦ r ^ (p - 1) * Real.log (r ^ 2)) volume 0 R := by
    let m : ℝ := min 1 R
    have hm0 : 0 ≤ m := le_min zero_le_one hR.le
    have hm1 : m ≤ 1 := min_le_left 1 R
    have h_left : IntervalIntegrable (fun r : ℝ ↦ r ^ (p - 1) * Real.log (r ^ 2)) volume 0 m := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hm0]
      let q : ℝ := p / 2
      have hq : 0 < q := half_pos hp
      let C : ℝ := 2 / (q * Real.exp 1)
      have hdom_int : IntegrableOn (fun r : ℝ ↦ C * r ^ (q - 1)) (Ioc 0 m) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (r := q - 1) (by linarith)).1.const_mul C
      have hmeas : Measurable (fun r : ℝ ↦ r ^ (p - 1) * Real.log (r ^ 2)) := by fun_prop
      refine hdom_int.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr0 : 0 < r := hr.1
      have hr1 : r ≤ 1 := hr.2.trans hm1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _), Real.log_pow]
      push_cast
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonpos (Real.log_nonpos hr0.le hr1)]
      have h1 : -(1 / (q * Real.exp 1)) ≤ r ^ q * Real.log r := by
        have hy := Real.log_le_sub_one_of_pos (show 0 < 1 / (r ^ q * Real.exp 1) by positivity)
        rw [one_div, Real.log_inv, Real.log_mul (Real.rpow_pos_of_pos hr0 q).ne'
          (Real.exp_pos 1).ne', Real.log_exp, Real.log_rpow hr0] at hy
        have hmul := mul_le_mul_of_nonneg_left
          (show -((r ^ q * Real.exp 1)⁻¹) ≤ q * Real.log r by linarith)
          (Real.rpow_pos_of_pos hr0 q).le
        have hs1 : r ^ q * -((r ^ q * Real.exp 1)⁻¹) = -(Real.exp 1)⁻¹ := by
          field_simp [(Real.rpow_pos_of_pos hr0 q).ne', (Real.exp_pos 1).ne']
        rw [hs1] at hmul
        have hdiv : -(Real.exp 1)⁻¹ / q ≤ r ^ q * Real.log r :=
          (div_le_iff₀ hq).mpr (by linarith)
        have hq_eq : -(1 / (q * Real.exp 1)) = -(Real.exp 1)⁻¹ / q := by
          field_simp [hq.ne', (Real.exp_pos 1).ne']
        linarith
      have h2 : r ^ q * (-Real.log r) ≤ 1 / (q * Real.exp 1) := by linarith
      calc r ^ (p - 1) * (2 * -Real.log r)
          = 2 * (r ^ (q - 1) * (r ^ q * (-Real.log r))) := by
              have hrp : r ^ (p - 1) = r ^ (q - 1) * r ^ q := by
                rw [← Real.rpow_add hr0]
                congr 1; dsimp [q]; ring
              rw [hrp]; ring
        _ ≤ 2 * (r ^ (q - 1) * (1 / (q * Real.exp 1))) := by gcongr
        _ = C * r ^ (q - 1) := by dsimp [C]; ring
    have h_right : IntervalIntegrable (fun r : ℝ ↦ r ^ (p - 1) * Real.log (r ^ 2)) volume m R := by
      by_cases hlt : R ≤ 1
      · have hm_eq : m = R := min_eq_right hlt
        rw [hm_eq]
      · push Not at hlt
        have hm_eq : m = 1 := min_eq_left hlt.le
        rw [hm_eq]
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hlt.le]
        intro r hr
        have hr0 : 0 < r := zero_lt_one.trans_le hr.1
        have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (x ^ 2)) r :=
          ((continuous_pow 2).continuousAt).log (pow_ne_zero 2 hr0.ne')
        exact ((Real.continuousAt_rpow_const r (p - 1) (Or.inl hr0.ne')).mul
          hlog).continuousWithinAt
    exact h_left.trans h_right
  have h0_lim : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
    (hF_cont 0 ⟨le_rfl, hR.le⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem
        (Filter.mem_of_superset (Ioo_mem_nhdsGT hR) fun x hx ↦ ⟨hx.1.le, hx.2.le⟩))
  have hR_lim : Tendsto F (𝓝[<] R) (𝓝 (F R)) :=
    (hF_cont R ⟨hR.le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem
        (Filter.mem_of_superset (Ioo_mem_nhdsLT hR) fun x hx ↦ ⟨hx.1.le, hx.2.le⟩))
  have h_int := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR hF_deriv hint_dom
    h0_lim hR_lim
  simpa [F, hR.ne'] using h_int

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Exact ball integral of `fracLogSymbol s` on `Metric.ball (0 : E) R` for `1 ≤ finrank ℝ E`,
`s > 0`, and `R > 0`:
`∫ ξ in ball 0 R, fracLogSymbol s ξ = n * ω_n * R^(n + 2s) * (log(R^2)/(n + 2s) - 2/(n + 2s)^2)`. -/
theorem integral_fracLogSymbol_ball (hd : 1 ≤ Module.finrank ℝ E) {s R : ℝ}
    (hs : 0 < s) (hR : 0 < R) :
    ∫ ξ in ball (0 : E) R, fracLogSymbol s ξ =
      (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
        R ^ ((Module.finrank ℝ E : ℝ) + 2 * s) *
        (Real.log (R ^ 2) / ((Module.finrank ℝ E : ℝ) + 2 * s) -
          2 / ((Module.finrank ℝ E : ℝ) + 2 * s) ^ 2) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hd
  let d := Module.finrank ℝ E
  let f : ℝ → ℝ := fun r ↦ if 0 < r ∧ r < R then r ^ (2 * s) * Real.log (r ^ 2) else 0
  have hconv : ∫ ξ in ball (0 : E) R, fracLogSymbol s ξ = ∫ ξ : E, f ‖ξ‖ := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with ξ hξ
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    simp only [f, fracLogSymbol_def, indicator, mem_ball, dist_zero_right, hξ_pos, true_and]
  have hradial : ∫ ξ : E, f ‖ξ‖ =
      d • volume.real (ball (0 : E) 1) • ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r :=
    integral_fun_norm_addHaar volume f
  have hdp : 0 < (d : ℝ) + 2 * s := by positivity
  have hrad_int : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r =
      R ^ ((d : ℝ) + 2 * s) * (Real.log (R ^ 2) / ((d : ℝ) + 2 * s) -
        2 / ((d : ℝ) + 2 * s) ^ 2) := by
    have heq : Set.EqOn (fun r : ℝ ↦ r ^ (d - 1) • f r)
        ((Ioo (0 : ℝ) R).indicator fun r ↦ r ^ (((d : ℝ) + 2 * s) - 1) * Real.log (r ^ 2))
        (Ioi 0) := by
      intro r hr
      simp only [mem_Ioi] at hr
      simp only [f, smul_eq_mul, indicator, mem_Ioo]
      split_ifs with h
      · rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one, ← mul_assoc,
          ← Real.rpow_add hr]
        congr 2
        ring
      · simp
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR.le, integral_rpow_mul_log_sq hdp hR]
  rw [hconv, hradial, hrad_int]
  simp only [nsmul_eq_mul, smul_eq_mul, d]
  ring

/-- Unit ball specialization `R = 1` of `integral_fracLogSymbol_ball`:
`∫ ξ in ball 0 1, fracLogSymbol s ξ = -(2 * n * ω_n / (n + 2s)^2)`. -/
theorem integral_fracLogSymbol_ball_one (hd : 1 ≤ Module.finrank ℝ E) {s : ℝ} (hs : 0 < s) :
    ∫ ξ in ball (0 : E) 1, fracLogSymbol s ξ =
      -(2 * (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) /
        ((Module.finrank ℝ E : ℝ) + 2 * s) ^ 2) := by
  rw [integral_fracLogSymbol_ball hd hs zero_lt_one]
  simp only [one_pow, Real.log_one, Real.one_rpow, zero_div, zero_sub, mul_one]
  ring

/-- Strict positivity of `∫ ξ in ball 0 R, fracLogSymbol s ξ` for `R > exp (1 / (n + 2s))`. -/
theorem integral_fracLogSymbol_ball_pos (hd : 1 ≤ Module.finrank ℝ E) {s R : ℝ}
    (hs : 0 < s) (hR : Real.exp (1 / ((Module.finrank ℝ E : ℝ) + 2 * s)) < R) :
    0 < ∫ ξ in ball (0 : E) R, fracLogSymbol s ξ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hd
  have hR_pos : 0 < R := (Real.exp_pos _).trans hR
  rw [integral_fracLogSymbol_ball hd hs hR_pos]
  have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvol_pos : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  have hdp : 0 < (Module.finrank ℝ E : ℝ) + 2 * s := by positivity
  have hlog : 1 / ((Module.finrank ℝ E : ℝ) + 2 * s) < Real.log R := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hR
    rwa [Real.log_exp] at h1
  have hlog_sq : Real.log (R ^ 2) = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have hfactor : 0 < Real.log (R ^ 2) / ((Module.finrank ℝ E : ℝ) + 2 * s) -
      2 / ((Module.finrank ℝ E : ℝ) + 2 * s) ^ 2 := by
    rw [hlog_sq, sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hdp) hdp]
    have hmul := (div_lt_iff₀ hdp).mp hlog
    nlinarith [sq_pos_of_pos hdp]
  positivity

end RadialIntegral

section BerezinLiYau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Global Berezin–Li–Yau lower bound for `fracLogSymbol s` against any measurable density
`0 ≤ f ≤ M₁`:
`-(2 * n * ω_n / (n + 2s)^2) * M₁ ≤ ∫ ξ, fracLogSymbol s ξ * f ξ`. -/
theorem berezin_li_yau_fracLog_lower_global (hd : 1 ≤ Module.finrank ℝ E) {s M₁ : ℝ}
    (hs : 0 < s) {f : E → ℝ}
    (hf_range : ∀ ξ, 0 ≤ f ξ ∧ f ξ ≤ M₁)
    (hf_int : Integrable (fun ξ ↦ fracLogSymbol s ξ * f ξ) volume) :
    -(2 * (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) /
        ((Module.finrank ℝ E : ℝ) + 2 * s) ^ 2) * M₁ ≤
      ∫ ξ, fracLogSymbol s ξ * f ξ := by
  have hint_ball : IntegrableOn (fun ξ ↦ fracLogSymbol s ξ) (ball (0 : E) 1) volume := by
    have hmeas : Measurable (fun ξ : E ↦ fracLogSymbol s ξ) := by
      unfold fracLogSymbol; fun_prop
    refine (integrableOn_const (C := 1 / (s * Real.exp 1)) measure_ball_lt_top.ne).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
    rw [mem_ball, dist_zero_right] at hξ
    rw [Real.norm_eq_abs, abs_of_nonpos (fracLogSymbol_nonpos_of_norm_le_one s hξ.le)]
    linarith [neg_inv_mul_exp_le_fracLogSymbol hs ξ]
  have hsplit := integral_add_compl (measurableSet_ball (x := (0 : E)) (ε := 1)) hf_int
  have hcompl_nonneg : 0 ≤ ∫ ξ in (ball (0 : E) 1)ᶜ, fracLogSymbol s ξ * f ξ := by
    refine setIntegral_nonneg (measurableSet_ball (x := (0 : E)) (ε := 1)).compl fun ξ hξ ↦ ?_
    rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hξ
    exact mul_nonneg (fracLogSymbol_nonneg_of_one_le_norm s hξ) (hf_range ξ).1
  have hball_ge : M₁ * ∫ ξ in ball (0 : E) 1, fracLogSymbol s ξ ≤
      ∫ ξ in ball (0 : E) 1, fracLogSymbol s ξ * f ξ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_ball.const_mul M₁) hf_int.integrableOn
      (measurableSet_ball (x := (0 : E)) (ε := 1)) fun ξ hξ ↦ ?_
    rw [mem_ball, dist_zero_right] at hξ
    have hnonpos := fracLogSymbol_nonpos_of_norm_le_one s hξ.le
    nlinarith [(hf_range ξ).2]
  rw [integral_fracLogSymbol_ball_one hd hs] at hball_ge
  linarith

/-- Quantitative Berezin–Li–Yau lower bound for `fracLogSymbol s` when
`A = ∫ ξ, f ξ ≥ M₁ * ω_n`:
`M₂ ≥ (2 / (n + 2s)) * (M₁ * ω_n)^(-2s / n) * A^(1 + 2s / n) *
  (log (A / (M₁ * ω_n)) - n / (n + 2s))`. -/
theorem berezin_li_yau_fracLog_lower (hd : 1 ≤ Module.finrank ℝ E) {s M₁ : ℝ}
    (hs : 0 < s) (hM₁ : 0 < M₁) {f : E → ℝ}
    (hf_range : ∀ ξ, 0 ≤ f ξ ∧ f ξ ≤ M₁)
    (hf_int : Integrable f (volume : Measure E))
    (hf_sym_int : Integrable (fun ξ ↦ fracLogSymbol s ξ * f ξ) (volume : Measure E))
    (hA_ge : M₁ * (volume : Measure E).real (ball (0 : E) 1) ≤ ∫ ξ, f ξ) :
    (2 / ((Module.finrank ℝ E : ℝ) + 2 * s)) *
        (M₁ * (volume : Measure E).real (ball (0 : E) 1)) ^
          (-2 * s / (Module.finrank ℝ E : ℝ)) *
        (∫ ξ, f ξ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) *
        (Real.log ((∫ ξ, f ξ) / (M₁ * (volume : Measure E).real (ball (0 : E) 1))) -
          (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2 * s)) ≤
      ∫ ξ, fracLogSymbol s ξ * f ξ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hd
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  let ω : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  let A : ℝ := ∫ ξ, f ξ
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  have hMω_pos : 0 < M₁ * ω := mul_pos hM₁ hω_pos
  have hA_pos : 0 < A := hMω_pos.trans_le hA_ge
  let R : ℝ := (A / (M₁ * ω)) ^ (1 / d)
  have hR_ge_one : 1 ≤ R := Real.one_le_rpow ((one_le_div hMω_pos).mpr hA_ge) (by positivity)
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge_one
  let wR : ℝ := R ^ (2 * s) * Real.log (R ^ 2)
  have h_ptwise : ∀ ξ : E, 0 ≤ (fracLogSymbol s ξ - wR) *
      (f ξ - (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ) := by
    intro ξ
    by_cases hξ : ξ ∈ ball (0 : E) R
    · rw [mem_ball, dist_zero_right] at hξ
      simp only [indicator_of_mem (mem_ball_zero_iff.mpr hξ)]
      have hw_le : fracLogSymbol s ξ ≤ wR := by
        by_cases hξ1 : 1 ≤ ‖ξ‖
        · rw [fracLogSymbol_def]
          have hpow : ‖ξ‖ ^ (2 * s) ≤ R ^ (2 * s) :=
            Real.rpow_le_rpow (by positivity) hξ.le (by positivity)
          have hlog : Real.log (‖ξ‖ ^ 2) ≤ Real.log (R ^ 2) :=
            Real.log_le_log (by positivity) (by nlinarith)
          exact mul_le_mul hpow hlog (Real.log_nonneg (by nlinarith))
            (Real.rpow_nonneg hR_pos.le _)
        · push Not at hξ1
          have h1 := fracLogSymbol_nonpos_of_norm_le_one s hξ1.le
          have h2 : 0 ≤ wR :=
            mul_nonneg (Real.rpow_nonneg hR_pos.le _) (Real.log_nonneg (by nlinarith))
          linarith
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hw_le) (sub_nonpos.mpr (hf_range ξ).2)
    · have hnot : ξ ∉ ball (0 : E) R := hξ
      rw [mem_ball, dist_zero_right, not_lt] at hξ
      simp only [indicator_of_notMem hnot, sub_zero]
      have hw_ge : wR ≤ fracLogSymbol s ξ := by
        have h1 : 1 ≤ ‖ξ‖ := hR_ge_one.trans hξ
        have hpow : R ^ (2 * s) ≤ ‖ξ‖ ^ (2 * s) :=
          Real.rpow_le_rpow hR_pos.le hξ (by positivity)
        have hlog : Real.log (R ^ 2) ≤ Real.log (‖ξ‖ ^ 2) :=
          Real.log_le_log (sq_pos_of_pos hR_pos) (by nlinarith)
        exact mul_le_mul hpow hlog (Real.log_nonneg (by nlinarith))
          (Real.rpow_nonneg (by positivity) _)
      exact mul_nonneg (sub_nonneg.mpr hw_ge) (hf_range ξ).1
  have hint_ball_sym : IntegrableOn (fun ξ ↦ fracLogSymbol s ξ) (ball (0 : E) R) volume := by
    have hmeas : Measurable (fun ξ : E ↦ fracLogSymbol s ξ) := by unfold fracLogSymbol; fun_prop
    let C : ℝ := max (1 / (s * Real.exp 1)) (R ^ (2 * s) * Real.log (R ^ 2))
    refine (integrableOn_const (C := C) measure_ball_lt_top.ne).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
    rw [mem_ball, dist_zero_right] at hξ
    rw [Real.norm_eq_abs]
    by_cases hξ1 : 1 ≤ ‖ξ‖
    · rw [abs_of_nonneg (fracLogSymbol_nonneg_of_one_le_norm s hξ1), fracLogSymbol_def]
      have hpow : ‖ξ‖ ^ (2 * s) ≤ R ^ (2 * s) :=
        Real.rpow_le_rpow (by positivity) hξ.le (by positivity)
      have hlog : Real.log (‖ξ‖ ^ 2) ≤ Real.log (R ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have hle_wR : ‖ξ‖ ^ (2 * s) * Real.log (‖ξ‖ ^ 2) ≤ R ^ (2 * s) * Real.log (R ^ 2) :=
        mul_le_mul hpow hlog (Real.log_nonneg (by nlinarith)) (Real.rpow_nonneg hR_pos.le _)
      exact hle_wR.trans (le_max_right _ _)
    · push Not at hξ1
      rw [abs_of_nonpos (fracLogSymbol_nonpos_of_norm_le_one s hξ1.le)]
      linarith [neg_inv_mul_exp_le_fracLogSymbol hs ξ, le_max_left (1 / (s * Real.exp 1))
        (R ^ (2 * s) * Real.log (R ^ 2))]
  have hint_ind : Integrable ((ball (0 : E) R).indicator (fun _ : E ↦ M₁)) volume :=
    (integrableOn_const (C := M₁) measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hint_sym_ind : Integrable (fun ξ ↦ fracLogSymbol s ξ *
      (ball (0 : E) R).indicator (fun _ : E ↦ M₁) ξ) volume := by
    have heq : (fun ξ ↦ fracLogSymbol s ξ * (ball (0 : E) R).indicator (fun _ : E ↦ M₁) ξ) =
        (ball (0 : E) R).indicator (fun ξ ↦ fracLogSymbol s ξ * M₁) := by
      ext ξ; by_cases hξ : ξ ∈ ball (0 : E) R <;> simp [hξ]
    rw [heq]
    have hint_on : IntegrableOn (fun ξ ↦ fracLogSymbol s ξ * M₁) (ball (0 : E) R) volume :=
      hint_ball_sym.mul_const M₁
    exact hint_on.integrable_indicator measurableSet_ball
  have hint_12 : Integrable (fun ξ ↦ fracLogSymbol s ξ * f ξ - wR * f ξ) volume :=
    hf_sym_int.sub (hf_int.const_mul wR)
  have hint_sym_diff : Integrable (fun ξ ↦ fracLogSymbol s ξ * f ξ - wR * f ξ -
      fracLogSymbol s ξ * (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ) volume :=
    hint_12.sub hint_sym_ind
  have hint_diff : Integrable (fun ξ ↦ (fracLogSymbol s ξ - wR) *
      (f ξ - (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ)) volume := by
    have heq : (fun ξ ↦ (fracLogSymbol s ξ - wR) *
        (f ξ - (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ)) =
        fun ξ ↦ (fracLogSymbol s ξ * f ξ - wR * f ξ -
          fracLogSymbol s ξ * (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ) +
          wR * (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ := by
      ext ξ; ring
    rw [heq]
    exact hint_sym_diff.add (hint_ind.const_mul wR)
  have h_int_nonneg : 0 ≤ ∫ ξ, (fracLogSymbol s ξ - wR) *
      (f ξ - (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ) :=
    integral_nonneg h_ptwise
  have h_expand : ∫ ξ, (fracLogSymbol s ξ - wR) *
      (f ξ - (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ) =
      (∫ ξ, fracLogSymbol s ξ * f ξ) - wR * A -
        M₁ * (∫ ξ in ball (0 : E) R, fracLogSymbol s ξ) +
        wR * (M₁ * (volume : Measure E).real (ball (0 : E) R)) := by
    have heq : (fun ξ ↦ (fracLogSymbol s ξ - wR) *
        (f ξ - (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ)) =
        fun ξ ↦ (fracLogSymbol s ξ * f ξ - wR * f ξ -
          fracLogSymbol s ξ * (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ) +
          wR * (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ := by
      ext ξ; ring
    rw [heq, integral_add hint_sym_diff (hint_ind.const_mul wR),
      integral_sub hint_12 hint_sym_ind,
      integral_sub hf_sym_int (hf_int.const_mul wR),
      integral_const_mul, integral_const_mul]
    have h1 : ∫ ξ, fracLogSymbol s ξ * (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ =
        M₁ * ∫ ξ in ball (0 : E) R, fracLogSymbol s ξ := by
      have heq1 : (fun ξ ↦ fracLogSymbol s ξ * (ball (0 : E) R).indicator (fun _ ↦ M₁) ξ) =
          (ball (0 : E) R).indicator (fun ξ ↦ M₁ * fracLogSymbol s ξ) := by
        ext ξ; by_cases hξ : ξ ∈ ball (0 : E) R <;> simp [hξ, mul_comm]
      rw [heq1, integral_indicator measurableSet_ball, integral_const_mul]
    have h2 : ∫ ξ, (ball (0 : E) R).indicator (fun _ : E ↦ M₁) ξ =
        M₁ * (volume : Measure E).real (ball (0 : E) R) := by
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm]
    rw [h1, h2]
  have hvol_ball : (volume : Measure E).real (ball (0 : E) R) = ω * R ^ d := by
    rw [measureReal_def, Measure.addHaar_ball volume (0 : E) hR_pos.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR_pos.le _), Real.rpow_natCast,
      ← measureReal_def, mul_comm]
  have hRd : R ^ d = A / (M₁ * ω) := by
    dsimp [R]
    rw [← Real.rpow_mul (div_nonneg hA_pos.le hMω_pos.le), one_div_mul_cancel hd_pos.ne',
      Real.rpow_one]
  have hMvolR : M₁ * (volume : Measure E).real (ball (0 : E) R) = A := by
    rw [hvol_ball, hRd]
    field_simp [hM₁.ne', hω_pos.ne']
  have hR_pow_sum : R ^ (d + 2 * s) = (A / (M₁ * ω)) ^ (1 + 2 * s / d) := by
    dsimp [R]
    rw [← Real.rpow_mul (div_nonneg hA_pos.le hMω_pos.le)]
    congr 1
    field_simp [hd_pos.ne']
  have hlog_R2 : Real.log (R ^ 2) = (2 / d) * Real.log (A / (M₁ * ω)) := by
    rw [Real.log_pow]
    dsimp [R]
    rw [Real.log_rpow (div_pos hA_pos hMω_pos)]
    ring
  have h_ball_eval := integral_fracLogSymbol_ball hd hs hR_pos
  have h_alg : M₁ * (∫ ξ in ball (0 : E) R, fracLogSymbol s ξ) =
      (2 / (d + 2 * s)) * (M₁ * ω) ^ (-2 * s / d) * A ^ (1 + 2 * s / d) *
        (Real.log (A / (M₁ * ω)) - d / (d + 2 * s)) := by
    rw [h_ball_eval]
    change M₁ * (d * ω * R ^ (d + 2 * s) *
      (Real.log (R ^ 2) / (d + 2 * s) - 2 / (d + 2 * s) ^ 2)) = _
    rw [hR_pow_sum, hlog_R2, Real.div_rpow hA_pos.le hMω_pos.le]
    have hinv : (M₁ * ω) ^ (-(2 * s / d)) = ((M₁ * ω) ^ (1 + 2 * s / d))⁻¹ * (M₁ * ω) := by
      have h1 : -(2 * s / d) = -(1 + 2 * s / d) + 1 := by ring
      rw [h1, Real.rpow_add hMω_pos, Real.rpow_neg hMω_pos.le, Real.rpow_one]
    have hneg_eq : -2 * s / d = -(2 * s / d) := by ring
    rw [hneg_eq, hinv]
    have hdp_pos : 0 < d + 2 * s := by positivity
    field_simp [hd_pos.ne', hdp_pos.ne', hMω_pos.ne', ((Real.rpow_pos_of_pos hMω_pos _)).ne']
  have hwA : wR * (M₁ * (volume : Measure E).real (ball (0 : E) R)) = wR * A := by
    rw [hMvolR]
  dsimp [d, ω, A] at h_alg hwA
  linarith [h_int_nonneg, h_expand, hwA, h_alg]

end BerezinLiYau

section FourierBesselAndSpectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Modulation identity for `MeasureTheory.bochnerFourier`: multiplying by `exp (-i ⟪x, z⟫)`
translates the frequency argument by `+ z`. -/
theorem bochnerFourier_mul_exp_neg_inner (w : E → ℂ) (z ξ : E) :
    bochnerFourier (fun x : E ↦ w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I)) ξ =
      bochnerFourier w (ξ + z) := by
  rw [bochnerFourier_def, bochnerFourier_def]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, smul_eq_mul]
  calc Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) *
        (w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I))
      = (Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) *
          Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I)) * w x := by ring
    _ = Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I + -(⟪x, z⟫_ℝ : ℂ) * Complex.I) * w x := by
          rw [← Complex.exp_add]
    _ = Complex.exp (-(⟪x, ξ + z⟫_ℝ : ℂ) * Complex.I) * w x := by
          rw [inner_add_right]
          push_cast
          congr 2
          ring

/-- Inner-product pairing identity for `w * exp (-i ⟪x, z⟫)` against `φ` on `Ω`:
`∫ x in Ω, starRingEnd ℂ (w x * exp (-i ⟪x, z⟫)) * φ x =
  (2π)^{d/2} * bochnerFourier (Ω.indicator (fun x ↦ starRingEnd ℂ (w x) * φ x)) (-z)`. -/
theorem setIntegral_conj_mul_exp_neg_inner_eq_bochnerFourier {Ω : Set E} (hΩ : MeasurableSet Ω)
    (w φ : E → ℂ) (z : E) :
    ∫ x in Ω, starRingEnd ℂ (w x * Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I)) * φ x =
      (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        bochnerFourier (Ω.indicator (fun x ↦ starRingEnd ℂ (w x) * φ x)) (-z) := by
  rw [bochnerFourier_def, ← integral_indicator hΩ]
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  change _ = (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
    ((((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * _)
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hpi_pos]
  have hexp : (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hint_eq : (fun x : E ↦ Ω.indicator (fun y ↦
      starRingEnd ℂ (w y * Complex.exp (-(⟪y, z⟫_ℝ : ℂ) * Complex.I)) * φ y) x) =
      fun x : E ↦ Complex.exp (-(⟪x, -z⟫_ℝ : ℂ) * Complex.I) •
        Ω.indicator (fun y ↦ starRingEnd ℂ (w y) * φ y) x := by
    ext x
    simp only [smul_eq_mul (α := ℂ)]
    by_cases hx : x ∈ Ω
    · simp only [indicator_of_mem hx, map_mul, map_neg, ← Complex.exp_conj, Complex.conj_ofReal,
        Complex.conj_I]
      have hexp_eq : Complex.exp (-↑⟪x, z⟫_ℝ * -Complex.I) =
          Complex.exp (-↑⟪x, -z⟫_ℝ * Complex.I) := by
        congr 1
        simp only [inner_neg_right, Complex.ofReal_neg]
        ring
      rw [hexp_eq, mul_comm (starRingEnd ℂ (w x)), mul_assoc]
    · simp [indicator_of_notMem hx]
  rw [hint_eq]

/-- Bessel's inequality for `bochnerFourier` of an `L²(Ω)`-orthonormal family extended by zero
outside a finite-measure measurable set `Ω`:
`∑ j ∈ Finset.range k, ‖bochnerFourier (φ j) ξ‖ ^ 2 ≤ (2π)^{-d} * volume.real Ω`. -/
theorem sum_norm_sq_bochnerFourier_le_of_orthonormal {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤) {φ : ℕ → E → ℂ}
    (hsupp : ∀ j, ∀ᵐ x ∂volume, x ∉ Ω → φ j x = 0)
    (hmem : ∀ j, MemLp (φ j) 2 volume)
    (horth : Orthonormal ℂ fun j : ℕ ↦ (hmem j).toLp (φ j))
    (k : ℕ) (ξ : E) :
    ∑ j ∈ Finset.range k, ‖bochnerFourier (φ j) ξ‖ ^ 2 ≤
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω := by
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let ψ : E → ℂ := Ω.indicator fun x ↦ Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)
  have hψ_meas : AEStronglyMeasurable ψ volume := by
    have hcont : Continuous fun x : E ↦ Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) := by fun_prop
    exact hcont.aestronglyMeasurable.indicator hΩ
  have hψ_mem : MemLp ψ 2 volume := by
    refine (memLp_indicator_const 2 hΩ.nullMeasurableSet (1 : ℂ) (Or.inr hΩ_fin)).mono hψ_meas ?_
    filter_upwards with x
    by_cases hx : x ∈ Ω <;> simp [ψ, hx, Complex.norm_exp]
  let g : Lp ℂ 2 volume := hψ_mem.toLp ψ
  have h_inner_val : ∀ j : ℕ, ⟪g, (hmem j).toLp (φ j)⟫_ℂ * (c : ℂ) = bochnerFourier (φ j) ξ := by
    intro j
    have hae : (fun a : E ↦ ⟪g a, (hmem j).toLp (φ j) a⟫_ℂ) =ᵐ[volume]
        fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • φ j x := by
      filter_upwards [hψ_mem.coeFn_toLp, (hmem j).coeFn_toLp, hsupp j] with x hx1 hx2 hx3
      rw [hx1, hx2]
      simp only [smul_eq_mul (α := ℂ)]
      by_cases hx : x ∈ Ω
      · simp only [ψ, indicator_of_mem hx, RCLike.inner_apply, ← Complex.exp_conj, map_mul,
          Complex.conj_ofReal, Complex.conj_I]
        have hexp_eq : Complex.exp (↑⟪x, ξ⟫_ℝ * -Complex.I) =
            Complex.exp (-↑⟪x, ξ⟫_ℝ * Complex.I) := by
          congr 1
          ring
        rw [hexp_eq, mul_comm]
      · simp [ψ, indicator_of_notMem hx, hx3 hx]
    rw [L2.inner_def, bochnerFourier_def, integral_congr_ae hae]
    change (∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • φ j x) * (c : ℂ) = (c : ℂ) * _
    rw [mul_comm]
  have hbessel := horth.sum_inner_products_le (s := Finset.range k) g
  have hg_norm_sq : ‖g‖ ^ 2 = volume.real Ω := by
    have hre : (⟪g, g⟫_ℂ).re = ‖g‖ ^ 2 := by
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← hre, L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
    have heq : (fun x : E ↦ Complex.reCLM ⟪g x, g x⟫_ℂ) =ᵐ[volume]
        fun x : E ↦ (Ω.indicator (fun _ ↦ (1 : ℝ)) x) := by
      filter_upwards [hψ_mem.coeFn_toLp] with x hx
      rw [hx]
      by_cases hxΩ : x ∈ Ω
      · simp [ψ, indicator_of_mem hxΩ, Complex.reCLM_apply]
      · simp [ψ, indicator_of_notMem hxΩ]
    rw [integral_congr_ae heq, integral_indicator hΩ, setIntegral_const, smul_eq_mul, mul_one]
  calc ∑ j ∈ Finset.range k, ‖bochnerFourier (φ j) ξ‖ ^ 2
      = ∑ j ∈ Finset.range k, c ^ 2 * ‖⟪g, (hmem j).toLp (φ j)⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← h_inner_val j, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            mul_pow, mul_comm]
    _ = c ^ 2 * ∑ j ∈ Finset.range k, ‖⟪g, (hmem j).toLp (φ j)⟫_ℂ‖ ^ 2 := by
          rw [← Finset.mul_sum]
    _ = c ^ 2 * ∑ j ∈ Finset.range k, ‖⟪(hmem j).toLp (φ j), g⟫_ℂ‖ ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_inner_symm]
    _ ≤ c ^ 2 * ‖g‖ ^ 2 := by gcongr
    _ = (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω := by
          rw [hg_norm_sq]
          dsimp [c]
          rw [← Real.rpow_natCast ((2 * Real.pi) ^ _), ← Real.rpow_mul hpi_pos.le]
          congr 2
          push_cast
          ring

/-- Membership in the fractional-logarithmic Sobolev energy domain `H^{s+ln}(E)`:
`u ∈ L²(E; ℂ)` and `ξ ↦ fracLogSymbol s ξ * ‖bochnerFourier u ξ‖^2` is integrable. -/
@[expose]
def MemFracLogEnergy (s : ℝ) (u : E → ℂ) : Prop :=
  MemLp u 2 volume ∧
    Integrable (fun ξ : E ↦ fracLogSymbol s ξ * ‖bochnerFourier u ξ‖ ^ 2) volume

/-- Sesquilinear fractional-logarithmic energy form
`ℰ_{s,ln}(u, v) =
  ∫ ξ, fracLogSymbol s ξ * starRingEnd ℂ (bochnerFourier u ξ) * bochnerFourier v ξ`. -/
@[expose]
def fracLogEnergyForm (s : ℝ) (u v : E → ℂ) : ℂ :=
  ∫ ξ : E, (fracLogSymbol s ξ : ℂ) *
    starRingEnd ℂ (bochnerFourier u ξ) * bochnerFourier v ξ

/-- Definitional unfolding of `fracLogEnergyForm`. -/
theorem fracLogEnergyForm_def (s : ℝ) (u v : E → ℂ) :
    fracLogEnergyForm s u v =
      ∫ ξ : E, (fracLogSymbol s ξ : ℂ) *
        starRingEnd ℂ (bochnerFourier u ξ) * bochnerFourier v ξ := rfl

/-- Real part of the diagonal energy `ℰ_{s,ln}(u, u)` equals
`∫ ξ, fracLogSymbol s ξ * ‖bochnerFourier u ξ‖^2`. -/
theorem re_fracLogEnergyForm_self (s : ℝ) (u : E → ℂ) :
    (fracLogEnergyForm s u u).re =
      ∫ ξ : E, fracLogSymbol s ξ * ‖bochnerFourier u ξ‖ ^ 2 := by
  change Complex.reCLM (∫ ξ : E, (fracLogSymbol s ξ : ℂ) *
      starRingEnd ℂ (bochnerFourier u ξ) * bochnerFourier u ξ) = _
  have heq : (fun ξ : E ↦ (fracLogSymbol s ξ : ℂ) *
      starRingEnd ℂ (bochnerFourier u ξ) * bochnerFourier u ξ) =
      fun ξ : E ↦ ((fracLogSymbol s ξ * ‖bochnerFourier u ξ‖ ^ 2 : ℝ) : ℂ) := by
    ext ξ
    rw [mul_assoc, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul, Complex.ofReal_pow]
  by_cases hint : Integrable (fun ξ : E ↦ fracLogSymbol s ξ * ‖bochnerFourier u ξ‖ ^ 2) volume
  · have hintC : Integrable (fun ξ : E ↦
        ((fracLogSymbol s ξ * ‖bochnerFourier u ξ‖ ^ 2 : ℝ) : ℂ)) volume :=
      hint.ofReal (𝕜 := ℂ)
    rw [heq, ← Complex.reCLM.integral_comp_comm hintC]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    exact Complex.ofReal_re _
  · have hint' : ¬Integrable (fun ξ : E ↦ (fracLogSymbol s ξ : ℂ) *
        starRingEnd ℂ (bochnerFourier u ξ) * bochnerFourier u ξ) volume := by
      rw [heq]
      intro h
      exact hint (Complex.reCLM.integrable_comp h)
    rw [integral_undef hint', integral_undef hint, map_zero]

/-- Predicate asserting that `lam : ℕ → ℝ` and `φ : ℕ → E → ℂ` form the nondecreasing sequence
of Dirichlet eigenvalues `λ₁ ≤ λ₂ ≤ ⋯ → +∞` and associated `L²(Ω)`-orthonormal eigenbasis of
`(-Δ)^{s + ln}` on `Ω` (extended by zero outside `Ω`). -/
structure IsFracLogDirichletSpectrum (s : ℝ) (Ω : Set E) (lam : ℕ → ℝ) (φ : ℕ → E → ℂ) : Prop where
  /-- Each eigenfunction vanishes a.e. outside `Ω`. -/
  supp_ae : ∀ j, ∀ᵐ x ∂volume, x ∉ Ω → φ j x = 0
  /-- Each eigenfunction belongs to the fractional-logarithmic energy space. -/
  mem_energy : ∀ j, MemFracLogEnergy s (φ j)
  /-- `φ` forms a Hilbert basis of `L²(Ω; ℂ)`. -/
  hilbertBasis : ∃ b : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict Ω)),
    ∀ j, (⇑(b j) : E → ℂ) =ᵐ[volume.restrict Ω] φ j
  /-- The eigenvalues are nondecreasing. -/
  monotone : Monotone lam
  /-- The eigenvalues diverge to `+∞`. -/
  tendsto_atTop : Tendsto lam atTop atTop
  /-- Weak eigenvalue equation `ℰ_{s,ln}(φ_j, v) = λ_j ⟪φ_j, v⟫_{L²(Ω)}` for all
  `v ∈ H_0^{s+ln}(Ω)`. -/
  weak_eigen : ∀ (j : ℕ) (v : E → ℂ),
    (∀ᵐ x ∂volume, x ∉ Ω → v x = 0) → MemFracLogEnergy s v →
      fracLogEnergyForm s (φ j) v =
        (lam j : ℂ) * ∫ x in Ω, starRingEnd ℂ (φ j x) * v x

/-- Diagonal energy identity for the `j`-th Dirichlet eigenfunction:
`λ_j = ∫ ξ, fracLogSymbol s ξ * ‖bochnerFourier (φ j) ξ‖^2`. -/
theorem IsFracLogDirichletSpectrum.eigenvalue_eq_integral {s : ℝ} {Ω : Set E}
    {lam : ℕ → ℝ} {φ : ℕ → E → ℂ} (hspec : IsFracLogDirichletSpectrum s Ω lam φ) (j : ℕ) :
    lam j = ∫ ξ : E, fracLogSymbol s ξ * ‖bochnerFourier (φ j) ξ‖ ^ 2 := by
  obtain ⟨b, hb⟩ := hspec.hilbertBasis
  have hnorm_one : ∫ x in Ω, starRingEnd ℂ (φ j x) * φ j x = 1 := by
    have h1 : ∫ x in Ω, starRingEnd ℂ (φ j x) * φ j x = ⟪b j, b j⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hb j] with x hx
      rw [hx, mul_comm]
      rfl
    rw [h1, inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
    simp
  have heq := hspec.weak_eigen j (φ j) (hspec.supp_ae j) (hspec.mem_energy j)
  rw [hnorm_one, mul_one] at heq
  have hre := congrArg Complex.re heq
  rw [re_fracLogEnergyForm_self, Complex.ofReal_re] at hre
  exact hre.symm

end FourierBesselAndSpectrum

end FractionalLogLaplacian
