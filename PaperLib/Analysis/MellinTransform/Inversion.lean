module

public import PaperLib.Analysis.MellinTransform.Strip

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.MellinInversion

/-!
# Contour Shifting, Forward-of-Inverse Mellin Inversion, and Sectorial Analyticity

Complex-analytic Mellin inversion on open vertical strips and sectorial analytic continuation of
the inverse Mellin integral for functions `φ : ℂ → E` valued in a complex normed or Banach space
`E`:

1. **Complex-plane inverse Mellin integral**: `holomorphicMellinInv c φ z` extends
   `mellinInv c φ x` from `(0, ∞)` to the principal-branch cut plane `Complex.slitPlane`.
2. **Vertical-line norm bounds, symmetric truncation limits, and continuity**:
   `norm_mellinInv_le`, `tendsto_intervalIntegral_mellinInv`,
   `tendsto_verticalSegmentIntegral_mellinInv`, `continuousAt_mellinInv`, and
   `continuousOn_mellinInv`.
3. **Cauchy contour shifting across vertical strips**: `mellinInv_eq_of_differentiableOn_strip`
   shifts `mellinInv` between `c₁, c₂ ∈ (a, b)` via Cauchy--Goursat on rectangles.
4. **Mellin convergence and forward-of-inverse Mellin inversion (no derivative hypothesis)**:
   `mellinConvergent_mellinInv_of_strip`, `hasMellin_mellinInv_of_strip`, and
   `mellin_mellinInv_eq_of_strip` prove `HasMellin (mellinInv c φ) s (φ s)` via contour shifting
   and Fourier inversion (`Integrable.fourier_fourierInv_eq`).
5. **Sectorial holomorphic continuation and identity principles on `(0, ∞)`**: under
   `AEStronglyMeasurable` and exponential decay `‖φ (c + i t)‖ ≤ M * exp (-θ₀ * |t|)`,
   `holomorphicMellinInv c φ` is analytic on `{z ∈ Complex.slitPlane ∧ |z.arg| < θ₀}` (coinciding
   with `{z ≠ 0 ∧ |z.arg| < θ₀}` for `θ₀ ≤ π`), `mellinInv c φ` is real-analytic on `(0, ∞)` for
   `0 < θ₀`, and identity principles extend agreement on `(0, r)` to `(0, ∞)`.
6. **Non-vacuity witnesses**: `φ(z) = exp(z ^ 2)` discharges all strip inversion and sectorial
   analyticity hypotheses with `mellin (mellinInv 0 (fun z ↦ Complex.exp (z ^ 2))) 0 = 1`.

## Main declarations

- `holomorphicMellinInv`, `holomorphicMellinInv_def`, `holomorphicMellinInv_apply`,
  `holomorphicMellinInv_zero`, `holomorphicMellinInv_neg`,
  `holomorphicMellinInv_ofReal_eq_mellinInv`
- `norm_mellinInv_le`, `tendsto_intervalIntegral_mellinInv`,
  `tendsto_verticalSegmentIntegral_mellinInv`, `continuousAt_mellinInv`, `continuousOn_mellinInv`
- `mellinInv_eq_of_differentiableOn_strip`
- `mellinConvergent_mellinInv_of_strip`, `hasMellin_mellinInv_of_strip`,
  `mellin_mellinInv_eq_of_strip`
- `integrable_holomorphicMellinInv_integrand_of_exp_decay`,
  `analyticOnNhd_holomorphicMellinInv_of_exp_decay`,
  `analyticOnNhd_holomorphicMellinInv_of_exp_decay_of_le_pi`,
  `analyticOnNhd_real_of_analyticOnNhd_complex`, `analyticOnNhd_real_mellinInv_of_exp_decay`
- `eqOn_Ioi_of_analyticOnNhd_real_of_eqOn_Ioo`, `eqOn_Ioi_of_analyticOnNhd_complex_of_eqOn_Ioo`
- `hasMellin_mellinInv_exp_sq`, `mellin_mellinInv_exp_sq_zero`,
  `analyticOnNhd_holomorphicMellinInv_exp_sq`
-/

public section

open Filter Set Real Complex Metric
open scoped Topology FourierTransform Interval

namespace MeasureTheory

private lemma rpow_le_max_of_mem_Icc {a b x α : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    x ^ α ≤ max (a ^ α) (b ^ α) := by
  rcases le_total 0 α with hα | hα
  · exact (Real.rpow_le_rpow (ha.trans_le hax).le hxb hα).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hax hα).trans (le_max_left _ _)

/-! ### Complex-plane inverse Mellin integral -/

section HolomorphicMellinInvDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Complex-plane principal-branch inverse Mellin integral along the vertical line `Re s = c`,
defined by
`(2 * π : ℂ)⁻¹ • ∫ t : ℝ, exp (-((c : ℂ) + t * I) * log z) • φ ((c : ℂ) + t * I)`.
When `z = (x : ℂ)` with `0 < x`, this coincides with `mellinInv c φ x`. Under Bochner
totalization, the integral takes value `0` when the integrand is not integrable. -/
noncomputable def holomorphicMellinInv (c : ℝ) (φ : ℂ → E) (z : ℂ) : E :=
  (2 * Real.pi : ℂ)⁻¹ •
    ∫ t : ℝ, Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) •
      φ ((c : ℂ) + (t : ℂ) * Complex.I)

/-- Function-level unfolding equation for `MeasureTheory.holomorphicMellinInv`. -/
theorem holomorphicMellinInv_def (c : ℝ) (φ : ℂ → E) :
    holomorphicMellinInv c φ = fun z ↦
      (2 * Real.pi : ℂ)⁻¹ •
        ∫ t : ℝ, Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) •
          φ ((c : ℂ) + (t : ℂ) * Complex.I) := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.holomorphicMellinInv`. -/
@[simp, grind =]
theorem holomorphicMellinInv_apply (c : ℝ) (φ : ℂ → E) (z : ℂ) :
    holomorphicMellinInv c φ z =
      (2 * Real.pi : ℂ)⁻¹ •
        ∫ t : ℝ, Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) •
          φ ((c : ℂ) + (t : ℂ) * Complex.I) := by
  rfl

/-- `holomorphicMellinInv` of the zero function vanishes identically. -/
@[simp]
theorem holomorphicMellinInv_zero (c : ℝ) :
    holomorphicMellinInv c (0 : ℂ → E) = 0 := by
  ext z; simp [holomorphicMellinInv_apply]

/-- Negation equivariance of `MeasureTheory.holomorphicMellinInv`. -/
@[simp]
theorem holomorphicMellinInv_neg (c : ℝ) (φ : ℂ → E) :
    holomorphicMellinInv c (-φ) = -holomorphicMellinInv c φ := by
  ext z; simp [holomorphicMellinInv_apply, integral_neg]

/-- On the positive real half-line `0 < x`, `holomorphicMellinInv c φ (x : ℂ)` agrees with
Mathlib's inverse Mellin transform `mellinInv c φ x`. -/
theorem holomorphicMellinInv_ofReal_eq_mellinInv (c : ℝ) (φ : ℂ → E) {x : ℝ} (hx : 0 < x) :
    holomorphicMellinInv c φ (x : ℂ) = mellinInv c φ x := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [holomorphicMellinInv_apply, mellinInv, one_div]
  have hcast : ((((2 * Real.pi)⁻¹ : ℝ) : ℂ)) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; rfl
  rw [← hcast, Complex.coe_smul]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [Complex.cpow_def_of_ne_zero hx0, mul_comm (Complex.log (x : ℂ))]

end HolomorphicMellinInvDefs

/-! ### Vertical-line norm bounds, symmetric truncation limits, and continuity -/

section BasicBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Pointwise norm estimate for `mellinInv`: for `0 < x`,
`‖mellinInv σ φ x‖ ≤ (2 * π)⁻¹ * x ^ (-σ) * ∫ t : ℝ, ‖φ (σ + t * I)‖`.
When `φ` is not vertically integrable at `σ`, both sides vanish under Bochner totalization. -/
theorem norm_mellinInv_le (σ : ℝ) (φ : ℂ → E) {x : ℝ} (hx : 0 < x) :
    ‖mellinInv σ φ x‖ ≤
      (2 * Real.pi)⁻¹ * x ^ (-σ) * ∫ t : ℝ, ‖φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  rw [mellinInv, one_div, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  have heq : (∫ y : ℝ, ‖(x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) •
      φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖) =
      x ^ (-σ) * ∫ y : ℝ, ‖φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by
      simp [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx])
  rw [mul_assoc, ← heq]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

/-- Symmetric vertical-segment integrals converge to `mellinInv c φ x` as `R → +∞` for any
normed space `E`, `0 < x`, and vertically integrable `φ`. -/
theorem tendsto_intervalIntegral_mellinInv {c x : ℝ} {φ : ℂ → E}
    (hx : 0 < x) (hφ : Complex.VerticalIntegrable φ c) :
    Tendsto
      (fun R : ℝ ↦ (1 / (2 * Real.pi)) •
        ∫ t in (-R)..R, (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) •
          φ ((c : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 (mellinInv c φ x)) :=
  (MeasureTheory.intervalIntegral_tendsto_integral (hφ.integrable_cpow_smul hx)
    tendsto_neg_atTop_atBot tendsto_id).const_smul (1 / (2 * Real.pi))

/-- Contour-integral form of `tendsto_intervalIntegral_mellinInv` for scalar `φ : ℂ → ℂ`:
`(2 * π * I)⁻¹ * ∫ t in (-R)..R, φ (c + t * I) * x ^ (-(c + t * I)) * I → mellinInv c φ x`
as `R → +∞`. -/
theorem tendsto_verticalSegmentIntegral_mellinInv {c x : ℝ} {φ : ℂ → ℂ}
    (hx : 0 < x) (hφ : Complex.VerticalIntegrable φ c) :
    Tendsto
      (fun R : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in (-R)..R, φ ((c : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) * Complex.I)
      atTop (𝓝 (mellinInv c φ x)) := by
  refine (tendsto_intervalIntegral_mellinInv hx hφ).congr fun R ↦ ?_
  have hcomm := intervalIntegral.integral_congr (a := -R) (b := R) (μ := volume)
    (f := fun t : ℝ ↦ (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) •
      φ ((c : ℂ) + (t : ℂ) * Complex.I))
    (g := fun t : ℝ ↦ φ ((c : ℂ) + (t : ℂ) * Complex.I) *
      (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)))
    fun t _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm]
  rw [intervalIntegral.integral_mul_const, ← hcomm, Complex.real_smul]
  set J : ℂ := ∫ t in (-R)..R, (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) •
    φ ((c : ℂ) + (t : ℂ) * Complex.I)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [Complex.I_ne_zero, hpi]

/-- For a vertically integrable `φ` at abscissa `c`, `mellinInv c φ` is continuous at every
`x₀ > 0`. -/
theorem continuousAt_mellinInv {c x₀ : ℝ} {φ : ℂ → E}
    (hφ : Complex.VerticalIntegrable φ c) (hx₀ : 0 < x₀) :
    ContinuousAt (mellinInv c φ) x₀ := by
  have hlo : 0 < x₀ / 2 := half_pos hx₀
  let K : ℝ := max ((x₀ / 2) ^ (-c)) ((3 * x₀ / 2) ^ (-c))
  have hball : Set.Ioo (x₀ / 2) (3 * x₀ / 2) ∈ 𝓝 x₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  refine (continuousAt_of_dominated
      (bound := fun y : ℝ ↦ K * ‖φ ((c : ℂ) + (y : ℂ) * Complex.I)‖) ?_ ?_
      (hφ.norm.const_mul K) ?_).const_smul (1 / (2 * Real.pi))
  · filter_upwards [hball] with x hx
    exact (hφ.integrable_cpow_smul (hlo.trans hx.1)).aestronglyMeasurable
  · filter_upwards [hball] with x hx
    filter_upwards with y
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos (hlo.trans hx.1)]
    have hre : (-((c : ℂ) + (y : ℂ) * Complex.I)).re = -c := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_max_of_mem_Icc hlo hx.1.le hx.2.le) (norm_nonneg _)
  · filter_upwards with y
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx₀.ne')).smul continuousAt_const

/-- For a vertically integrable `φ` at abscissa `c`, `mellinInv c φ` is continuous on `(0, ∞)`. -/
theorem continuousOn_mellinInv {c : ℝ} {φ : ℂ → E} (hφ : Complex.VerticalIntegrable φ c) :
    ContinuousOn (mellinInv c φ) (Ioi 0) :=
  continuousOn_of_forall_continuousAt fun _ hx ↦ continuousAt_mellinInv hφ hx

end BasicBounds

/-! ### Vertical-strip Cauchy contour shift -/

section ContourShift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma rpow_neg_le_max_on_uIcc {x c₁ c₂ σ : ℝ} (hx : 0 < x)
    (hσ : σ ∈ [[c₁, c₂]]) :
    x ^ (-σ) ≤ max (x ^ (-min c₁ c₂)) (x ^ (-max c₁ c₂)) := by
  rcases le_or_gt 1 x with hx1 | hx1
  · exact (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hσ.1)).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le (neg_le_neg hσ.2)).trans (le_max_right _ _)

/-- **Vertical-strip Cauchy contour shift**: if `φ : ℂ → E` is holomorphic on the open vertical
strip `{s : ℂ | a < s.re ∧ s.re < b}`, vertically integrable at `c₁, c₂ ∈ (a, b)`, and decays
uniformly to `0` on the horizontal segments `[min c₁ c₂, max c₁ c₂] + i t` as `|t| → ∞`, then
`mellinInv c₁ φ x = mellinInv c₂ φ x` for every `x > 0`. -/
theorem mellinInv_eq_of_differentiableOn_strip
    {a b c₁ c₂ x : ℝ} {φ : ℂ → E}
    (hc₁ : c₁ ∈ Ioo a b) (hc₂ : c₂ ∈ Ioo a b) (hx : 0 < x)
    (hdiff : DifferentiableOn ℂ φ {s : ℂ | a < s.re ∧ s.re < b})
    (hint₁ : Complex.VerticalIntegrable φ c₁) (hint₂ : Complex.VerticalIntegrable φ c₂)
    (hdecay : ∀ ε > 0, ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| →
      ∀ σ ∈ Icc (min c₁ c₂) (max c₁ c₂), ‖φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε) :
    mellinInv c₁ φ x = mellinInv c₂ φ x := by
  let F : ℂ → E := fun s ↦ (x : ℂ) ^ (-s) • φ s
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | a < s.re ∧ s.re < b} := by
    have hpow : Differentiable ℂ (fun s : ℂ ↦ (x : ℂ) ^ (-s)) :=
      differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    exact hpow.differentiableOn.smul hdiff
  have hrect_zero : ∀ R : ℝ,
      (∫ σ in c₁..c₂, F (σ + (-R : ℝ) * Complex.I)) -
        (∫ σ in c₁..c₂, F (σ + (R : ℝ) * Complex.I)) +
        Complex.I • (∫ t in (-R)..R, F (c₂ + t * Complex.I)) -
        Complex.I • (∫ t in (-R)..R, F (c₁ + t * Complex.I)) = 0 := by
    intro R
    let z : ℂ := (c₁ : ℂ) + (-R : ℝ) * Complex.I
    let w : ℂ := (c₂ : ℂ) + (R : ℝ) * Complex.I
    have hsub : ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) ⊆ {s : ℂ | a < s.re ∧ s.re < b} := by
      rintro s ⟨hsre, _⟩
      simp only [z, w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at hsre
      exact ⟨(lt_min hc₁.1 hc₂.1).trans_le hsre.1, hsre.2.trans_lt (max_lt hc₁.2 hc₂.2)⟩
    simpa [z, w] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w (hF_diff.mono hsub)
  let M : ℝ := max (x ^ (-min c₁ c₂)) (x ^ (-max c₁ c₂))
  have hM_pos : 0 < M := lt_max_of_lt_left (Real.rpow_pos_of_pos hx _)
  have hhoriz : ∀ (s_fn : ℝ → ℝ), Tendsto (fun R : ℝ ↦ |s_fn R|) atTop atTop →
      Tendsto (fun R : ℝ ↦ ∫ σ in c₁..c₂, F (σ + (s_fn R : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro s_fn hs_top
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (M * |c₂ - c₁| + 1)
    have hdenom : 0 < M * |c₂ - c₁| + 1 := by positivity
    have hδ : 0 < δ := div_pos hε hdenom
    obtain ⟨T₀, hT₀⟩ := hdecay δ hδ
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hs_top.eventually_ge_atTop T₀)
    refine ⟨R₀, fun R hR ↦ ?_⟩
    rw [dist_zero_right]
    have hbd : ∀ σ ∈ [[c₁, c₂]], ‖F ((σ : ℂ) + (s_fn R : ℂ) * Complex.I)‖ ≤ M * δ := by
      intro σ hσ
      dsimp only [F]
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      have hre : (-((σ : ℂ) + (s_fn R : ℂ) * Complex.I)).re = -σ := by simp
      rw [hre]
      exact mul_le_mul (rpow_neg_le_max_on_uIcc hx hσ)
        (hT₀ (s_fn R) (hR₀ R hR) σ hσ) (norm_nonneg _) hM_pos.le
    calc ‖∫ σ in c₁..c₂, F (σ + (s_fn R : ℂ) * Complex.I)‖
        ≤ M * δ * |c₂ - c₁| := intervalIntegral.norm_integral_le_of_norm_le_const (a := c₁)
          (b := c₂) (fun σ hσ ↦ hbd σ (Set.Ioc_subset_Icc_self hσ))
      _ = (M * |c₂ - c₁|) * δ := by ring
      _ < (M * |c₂ - c₁| + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
      _ = ε := mul_div_cancel₀ ε hdenom.ne'
  have hbot := hhoriz (fun R ↦ -R)
    ((tendsto_abs_atTop_atTop.comp tendsto_id).congr fun R ↦ (abs_neg R).symm)
  have htop := hhoriz id tendsto_abs_atTop_atTop
  have hV₁ := MeasureTheory.intervalIntegral_tendsto_integral (hint₁.integrable_cpow_smul hx)
    tendsto_neg_atTop_atBot tendsto_id
  have hV₂ := MeasureTheory.intervalIntegral_tendsto_integral (hint₂.integrable_cpow_smul hx)
    tendsto_neg_atTop_atBot tendsto_id
  let rectSum : ℝ → E := fun R ↦
    (∫ σ in c₁..c₂, F (σ + ((-R : ℝ) : ℂ) * Complex.I)) -
      (∫ σ in c₁..c₂, F (σ + (R : ℂ) * Complex.I)) +
      Complex.I • (∫ t in (-R)..R, F (c₂ + t * Complex.I)) -
      Complex.I • (∫ t in (-R)..R, F (c₁ + t * Complex.I))
  have hlim_sum : Tendsto rectSum atTop (𝓝 (0 - 0 +
      Complex.I • (∫ t : ℝ, F (c₂ + t * Complex.I)) -
      Complex.I • (∫ t : ℝ, F (c₁ + t * Complex.I)))) :=
    ((hbot.sub htop).add (hV₂.const_smul Complex.I)).sub (hV₁.const_smul Complex.I)
  have hlim_zero : Tendsto rectSum atTop (𝓝 (0 : E)) :=
    (tendsto_const_nhds (x := (0 : E))).congr fun R ↦ (hrect_zero R).symm
  have heq_I : Complex.I • (∫ t : ℝ, F (c₂ + t * Complex.I)) -
      Complex.I • (∫ t : ℝ, F (c₁ + t * Complex.I)) = 0 := by
    simpa only [sub_self, zero_add] using tendsto_nhds_unique hlim_sum hlim_zero
  have heq_int : (∫ t : ℝ, F (c₁ + t * Complex.I)) = ∫ t : ℝ, F (c₂ + t * Complex.I) :=
    (smul_right_injective E Complex.I_ne_zero (sub_eq_zero.mp heq_I)).symm
  simpa only [mellinInv, F] using congrArg ((1 / (2 * Real.pi)) • ·) heq_int

end ContourShift

/-! ### Mellin convergence and forward-of-inverse Mellin inversion on vertical strips -/

section StripInversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Mellin convergence of `mellinInv` across an open strip**: if `φ` is holomorphic on
`{z : ℂ | a < z.re ∧ z.re < b}`, vertically integrable on every line in `(a, b)`, and decays
uniformly to `0` on compact horizontal sub-segments `[σ₁, σ₂] + i t` as `|t| → ∞`, then for
every `c ∈ (a, b)` and every `s : ℂ` with `a < s.re < b`, `mellinInv c φ` is Mellin convergent
at `s`. -/
theorem mellinConvergent_mellinInv_of_strip
    {a b c : ℝ} {φ : ℂ → E} {s : ℂ}
    (hc : c ∈ Ioo a b) (hs_lo : a < s.re) (hs_hi : s.re < b)
    (hdiff : DifferentiableOn ℂ φ {z : ℂ | a < z.re ∧ z.re < b})
    (hint : ∀ σ ∈ Ioo a b, Complex.VerticalIntegrable φ σ)
    (hdecay : ∀ σ₁ σ₂, a < σ₁ → σ₂ < b → ∀ ε > 0, ∃ T₀ : ℝ,
      ∀ t : ℝ, T₀ ≤ |t| → ∀ σ ∈ Icc σ₁ σ₂, ‖φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε) :
    MellinConvergent (mellinInv c φ) s := by
  obtain ⟨c₁, hac₁, hc₁s⟩ := exists_between hs_lo
  obtain ⟨c₂, hsc₂, hc₂b⟩ := exists_between hs_hi
  have hc₁ : c₁ ∈ Ioo a b := ⟨hac₁, hc₁s.trans hs_hi⟩
  have hc₂ : c₂ ∈ Ioo a b := ⟨hs_lo.trans hsc₂, hc₂b⟩
  have hloc : LocallyIntegrableOn (mellinInv c φ) (Ioi 0) :=
    (continuousOn_mellinInv (hint c hc)).locallyIntegrableOn measurableSet_Ioi
  have hshift : ∀ {d : ℝ}, d ∈ Ioo a b → ∀ {x : ℝ}, 0 < x →
      mellinInv c φ x = mellinInv d φ x := fun {d} hd {_} hx ↦
    mellinInv_eq_of_differentiableOn_strip hc hd hx hdiff (hint c hc) (hint d hd)
      (hdecay (min c d) (max c d) (lt_min hc.1 hd.1) (max_lt hc.2 hd.2))
  have htop : mellinInv c φ =O[atTop] (fun x : ℝ ↦ x ^ (-c₂)) := by
    refine Asymptotics.IsBigO.of_bound
      ((2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖φ ((c₂ : ℂ) + (t : ℂ) * Complex.I)‖) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hshift hc₂ hx, Real.norm_of_nonneg (Real.rpow_pos_of_pos hx _).le]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using norm_mellinInv_le c₂ φ hx
  have hbot : mellinInv c φ =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ (-c₁)) := by
    refine Asymptotics.IsBigO.of_bound
      ((2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖φ ((c₁ : ℂ) + (t : ℂ) * Complex.I)‖) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hshift hc₁ hx, Real.norm_of_nonneg (Real.rpow_pos_of_pos hx _).le]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using norm_mellinInv_le c₁ φ hx
  exact mellinConvergent_of_isBigO_rpow hloc htop hsc₂ hbot hc₁s

/-- **Forward-of-inverse Mellin inversion on vertical strips** (with zero derivative hypotheses):
if `φ : ℂ → E` is holomorphic on `{z : ℂ | a < z.re ∧ z.re < b}`, vertically integrable on every
line in `(a, b)`, and decays uniformly to `0` on compact horizontal sub-segments `[σ₁, σ₂] + i t`
as `|t| → ∞`, then for every `c ∈ (a, b)` and `s : ℂ` with `a < s.re < b`,
`HasMellin (mellinInv c φ) s (φ s)`. -/
theorem hasMellin_mellinInv_of_strip [CompleteSpace E]
    {a b c : ℝ} {φ : ℂ → E} {s : ℂ}
    (hc : c ∈ Ioo a b) (hs_lo : a < s.re) (hs_hi : s.re < b)
    (hdiff : DifferentiableOn ℂ φ {z : ℂ | a < z.re ∧ z.re < b})
    (hint : ∀ σ ∈ Ioo a b, Complex.VerticalIntegrable φ σ)
    (hdecay : ∀ σ₁ σ₂, a < σ₁ → σ₂ < b → ∀ ε > 0, ∃ T₀ : ℝ,
      ∀ t : ℝ, T₀ ≤ |t| → ∀ σ ∈ Icc σ₁ σ₂, ‖φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε) :
    HasMellin (mellinInv c φ) s (φ s) := by
  refine ⟨mellinConvergent_mellinInv_of_strip hc hs_lo hs_hi hdiff hint hdecay, ?_⟩
  set σ : ℝ := s.re
  have hσ : σ ∈ Ioo a b := ⟨hs_lo, hs_hi⟩
  have hshift : EqOn (mellinInv c φ) (mellinInv σ φ) (Ioi 0) := fun x hx ↦
    mellinInv_eq_of_differentiableOn_strip hc hσ hx hdiff (hint c hc) (hint σ hσ)
      (hdecay (min c σ) (max c σ) (lt_min hc.1 hσ.1) (max_lt hc.2 hσ.2))
  have hmellin_eq : mellin (mellinInv c φ) s = mellin (mellinInv σ φ) s :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [hshift hx]
  have hconvσ : MellinConvergent (mellinInv σ φ) s :=
    mellinConvergent_mellinInv_of_strip hσ hs_lo hs_hi hdiff hint hdecay
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  let g : ℝ → E := fun y ↦ φ ((σ : ℂ) + 2 * Real.pi * y * Complex.I)
  have hpull_eq : mellinLogPullback σ (mellinInv σ φ) = 𝓕⁻ g := by
    ext u
    rw [mellinLogPullback_apply, mellinInv_eq_fourierInv σ φ (Real.exp_pos (-u))]
    simp only [Real.log_exp, neg_neg]
    have hexp_pow : ((Real.exp (-u) : ℂ) ^ (-σ : ℂ)) = (Real.exp (σ * u) : ℂ) := by
      rw [show (-σ : ℂ) = ((-σ : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (Real.exp_pos (-u)).le,
        Real.rpow_def_of_pos (Real.exp_pos (-u)), Real.log_exp]
      congr 2; ring
    rw [hexp_pow, ← Complex.coe_smul (Real.exp (-σ * u)), smul_smul, ← Complex.ofReal_mul,
      ← Real.exp_add, show -σ * u + σ * u = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_smul]
  have hg_int : Integrable g volume := by
    have heq : (fun y : ℝ ↦ φ ((σ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)) = g := by
      ext y; dsimp only [g]; push_cast; ring_nf
    exact heq ▸ (hint σ hσ).comp_mul_left' h2π
  have hFg_int : Integrable (𝓕 g) volume := by
    have hinv : Integrable (𝓕⁻ g) volume :=
      hpull_eq ▸ mellinConvergent_iff_integrable_mellinLogPullback.1 hconvσ
    have heq : (fun u : ℝ ↦ 𝓕⁻ g (-u)) = 𝓕 g := by
      ext u; rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    exact heq ▸ hinv.comp_neg
  have harg_val :
      ((σ : ℂ) + 2 * Real.pi * ((s.im / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = s := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    have hmul : 2 * (Real.pi : ℂ) * ((s.im : ℂ) / (2 * (Real.pi : ℂ))) = (s.im : ℂ) := by
      field_simp [hpi_ne]
    rw [hmul]
    exact Complex.re_add_im s
  have hg_cont : ContinuousAt g (s.im / (2 * Real.pi)) := by
    have hopen : IsOpen {z : ℂ | a < z.re ∧ z.re < b} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hφ_at : ContinuousAt φ
        ((σ : ℂ) + 2 * Real.pi * ((s.im / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) :=
      harg_val.symm ▸ (hdiff.differentiableAt (hopen.mem_nhds ⟨hs_lo, hs_hi⟩)).continuousAt
    have harg_cont : Continuous (fun y : ℝ ↦ (σ : ℂ) + 2 * Real.pi * (y : ℂ) * Complex.I) := by
      fun_prop
    exact ContinuousAt.comp (g := φ) (f := fun y : ℝ ↦ (σ : ℂ) + 2 * Real.pi * (y : ℂ) * Complex.I)
      hφ_at harg_cont.continuousAt
  rw [hmellin_eq, mellin_eq_fourier_mellinLogPullback, hpull_eq,
    hg_int.fourier_fourierInv_eq hFg_int hg_cont]
  exact congrArg φ harg_val

/-- Equality form of `hasMellin_mellinInv_of_strip`: under strip holomorphicity, vertical
integrability, and uniform horizontal decay, `mellin (mellinInv c φ) s = φ s`. -/
theorem mellin_mellinInv_eq_of_strip [CompleteSpace E]
    {a b c : ℝ} {φ : ℂ → E} {s : ℂ}
    (hc : c ∈ Ioo a b) (hs_lo : a < s.re) (hs_hi : s.re < b)
    (hdiff : DifferentiableOn ℂ φ {z : ℂ | a < z.re ∧ z.re < b})
    (hint : ∀ σ ∈ Ioo a b, Complex.VerticalIntegrable φ σ)
    (hdecay : ∀ σ₁ σ₂, a < σ₁ → σ₂ < b → ∀ ε > 0, ∃ T₀ : ℝ,
      ∀ t : ℝ, T₀ ≤ |t| → ∀ σ ∈ Icc σ₁ σ₂, ‖φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε) :
    mellin (mellinInv c φ) s = φ s :=
  (hasMellin_mellinInv_of_strip hc hs_lo hs_hi hdiff hint hdecay).2

end StripInversion

/-! ### Sectorial holomorphic continuation and analytic identity principles -/

section SectorAnalyticity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma integrable_exp_neg_mul_abs {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
      (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma integrable_abs_mul_exp_neg_mul_abs {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ |t| * Real.exp (-η * |t|)) volume := by
  refine ((integrable_exp_neg_mul_abs (half_pos hη)).const_mul (2 / η)).mono'
    (by fun_prop) (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg t) (Real.exp_pos _).le)]
  have hexp_le : (η / 2) * |t| ≤ Real.exp ((η / 2) * |t|) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have h1 : |t| * Real.exp (-(η / 2) * |t|) * (η / 2) ≤ 1 := calc
    |t| * Real.exp (-(η / 2) * |t|) * (η / 2)
      = ((η / 2) * |t|) * Real.exp (-((η / 2) * |t|)) := by rw [neg_mul]; ring
    _ ≤ Real.exp ((η / 2) * |t|) * Real.exp (-((η / 2) * |t|)) :=
        mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul : |t| * Real.exp (-(η / 2) * |t|) ≤ 2 / η := by
    calc |t| * Real.exp (-(η / 2) * |t|)
        = (|t| * Real.exp (-(η / 2) * |t|) * (η / 2)) * (2 / η) := by field_simp [hη.ne']
      _ ≤ 1 * (2 / η) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 / η := one_mul _
  calc |t| * Real.exp (-η * |t|)
      = (|t| * Real.exp (-(η / 2) * |t|)) * Real.exp (-(η / 2) * |t|) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (2 / η) * Real.exp (-(η / 2) * |t|) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le

private lemma norm_exp_neg_add_mul_I_mul_log {z : ℂ} (hz : z ≠ 0) (c t : ℝ) :
    ‖Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z)‖ =
      ‖z‖ ^ (-c) * Real.exp (t * z.arg) := by
  have hn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [Complex.norm_exp]
  have hre : (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z).re =
      -c * Real.log ‖z‖ + t * z.arg := by
    simp only [mul_re, neg_re, add_re, ofReal_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, log_re, neg_im, add_im, zero_add, log_im]
    ring
  rw [hre, Real.exp_add, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log ‖z‖) (-c)]

private lemma isOpen_slitPlane_inter_abs_arg_lt (θ₀ : ℝ) :
    IsOpen {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀} := by
  rw [Metric.isOpen_iff]
  rintro z₀ ⟨hz₀_slit, hz₀_arg⟩
  have hev_slit : ∀ᶠ z : ℂ in 𝓝 z₀, z ∈ Complex.slitPlane :=
    Filter.eventually_mem_set.mpr (Complex.isOpen_slitPlane.mem_nhds hz₀_slit)
  exact Metric.mem_nhds_iff.mp
    (hev_slit.and ((Complex.continuousAt_arg hz₀_slit).abs.eventually (Iio_mem_nhds hz₀_arg)))

private lemma mul_arg_le_abs {B : ℝ} {z : ℂ} (hB : |z.arg| ≤ B) (t : ℝ) :
    t * z.arg ≤ B * |t| := by
  calc t * z.arg ≤ |t * z.arg| := le_abs_self _
    _ = |z.arg| * |t| := by rw [abs_mul, mul_comm]
    _ ≤ B * |t| := mul_le_mul_of_nonneg_right hB (abs_nonneg t)

/-- Bochner integrability of the `holomorphicMellinInv` integrand
`t ↦ exp (-((c : ℂ) + t * I) * log z) • φ ((c : ℂ) + t * I)` on `ℝ` for every `z ≠ 0` with
`|z.arg| < θ₀`, assuming only `AEStronglyMeasurable` and vertical exponential decay
`‖φ (c + t * I)‖ ≤ M * exp (-θ₀ * |t|)`. -/
theorem integrable_holomorphicMellinInv_integrand_of_exp_decay
    {c M θ₀ : ℝ} {φ : ℂ → E} {z : ℂ}
    (hφ_meas : AEStronglyMeasurable (fun t : ℝ ↦ φ ((c : ℂ) + (t : ℂ) * Complex.I)) volume)
    (hφ_bd : ∀ t : ℝ, ‖φ ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * Real.exp (-θ₀ * |t|))
    (hz : z ≠ 0) (harg : |z.arg| < θ₀) :
    Integrable (fun t : ℝ ↦
      Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) •
        φ ((c : ℂ) + (t : ℂ) * Complex.I)) volume := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hφ_bd 0)
  let η : ℝ := θ₀ - |z.arg|
  have hexp_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z)) volume :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z)).aestronglyMeasurable
  refine ((integrable_exp_neg_mul_abs (sub_pos.mpr harg)).const_mul (‖z‖ ^ (-c) * M)).mono'
    (hexp_meas.smul hφ_meas) (.of_forall fun t ↦ ?_)
  rw [norm_smul, norm_exp_neg_add_mul_I_mul_log hz c t]
  calc ‖z‖ ^ (-c) * Real.exp (t * z.arg) * ‖φ ((c : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ‖z‖ ^ (-c) * Real.exp (|z.arg| * |t|) * (M * Real.exp (-θ₀ * |t|)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_arg_le_abs le_rfl t)) (by positivity))
          (hφ_bd t) (norm_nonneg _) (by positivity)
    _ = ‖z‖ ^ (-c) * M * (Real.exp (|z.arg| * |t|) * Real.exp (-θ₀ * |t|)) := by ring
    _ = ‖z‖ ^ (-c) * M * Real.exp (-η * |t|) := by
        rw [← Real.exp_add]; congr 2; dsimp only [η]; ring

/-- **Sectorial holomorphic continuation**: under `AEStronglyMeasurable` and vertical exponential
decay `‖φ (c + t * I)‖ ≤ M * exp (-θ₀ * |t|)`, `holomorphicMellinInv c φ` is complex-analytic on
the maximal principal-branch open sector `{z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀}`
(for arbitrary `θ₀ : ℝ`, including `θ₀ > π` where the branch cut along `(-∞, 0]` remains excluded
and `θ₀ ≤ 0` where the sector is empty). -/
theorem analyticOnNhd_holomorphicMellinInv_of_exp_decay [CompleteSpace E]
    {c M θ₀ : ℝ} {φ : ℂ → E}
    (hφ_meas : AEStronglyMeasurable (fun t : ℝ ↦ φ ((c : ℂ) + (t : ℂ) * Complex.I)) volume)
    (hφ_bd : ∀ t : ℝ, ‖φ ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * Real.exp (-θ₀ * |t|)) :
    AnalyticOnNhd ℂ (holomorphicMellinInv c φ)
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀} := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hφ_bd 0)
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_slitPlane_inter_abs_arg_lt θ₀)
  rw [holomorphicMellinInv_def c φ]
  refine DifferentiableOn.const_smul ?_ _
  rintro z₀ ⟨hz₀_slit, hz₀_arg⟩
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz₀_slit)
  let B : ℝ := (θ₀ + |z₀.arg|) / 2
  have hB_lt : B < θ₀ := by dsimp only [B]; linarith
  let η : ℝ := θ₀ - B
  have hη : 0 < η := sub_pos.mpr hB_lt
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp (isOpen_slitPlane_inter_abs_arg_lt B) z₀
    ⟨hz₀_slit, by dsimp only [B]; linarith⟩
  let r : ℝ := min r₁ (‖z₀‖ / 2)
  have hr : 0 < r := lt_min hr₁_pos (half_pos hz₀_pos)
  let ρ₁ : ℝ := ‖z₀‖ / 2
  let ρ₂ : ℝ := 3 * ‖z₀‖ / 2
  have hρ₁_pos : 0 < ρ₁ := half_pos hz₀_pos
  let R₀ : ℝ := max (ρ₁ ^ (-c)) (ρ₂ ^ (-c))
  have hR₀_nn : 0 ≤ R₀ := le_max_of_le_left (Real.rpow_nonneg hρ₁_pos.le _)
  have hball_props : ∀ z ∈ ball z₀ r,
      z ∈ Complex.slitPlane ∧ |z.arg| ≤ B ∧ ‖z‖ ∈ Icc ρ₁ ρ₂ := by
    intro z hz
    obtain ⟨hz_s, hz_b⟩ := hr₁_sub (ball_subset_ball (min_le_left _ _) hz)
    rw [mem_ball, dist_eq_norm] at hz
    have hr_le : r ≤ ‖z₀‖ / 2 := min_le_right _ _
    have h1 := norm_sub_norm_le z z₀
    have h2 := norm_sub_norm_le z₀ z
    rw [norm_sub_rev] at h2
    exact ⟨hz_s, hz_b.le, ⟨by dsimp only [ρ₁]; linarith, by dsimp only [ρ₂]; linarith⟩⟩
  let F : ℂ → ℝ → E := fun z t ↦
    Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) •
      φ ((c : ℂ) + (t : ℂ) * Complex.I)
  let F' : ℂ → ℝ → E := fun z t ↦
    (-((c : ℂ) + (t : ℂ) * Complex.I) * z⁻¹ *
      Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z)) •
      φ ((c : ℂ) + (t : ℂ) * Complex.I)
  have hF_int : ∀ z ∈ ball z₀ r, Integrable (F z) volume := fun z hz ↦
    integrable_holomorphicMellinInv_integrand_of_exp_decay hφ_meas hφ_bd
      (Complex.slitPlane_ne_zero (hball_props z hz).1)
      ((hball_props z hz).2.1.trans_lt hB_lt)
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume :=
    (by fun_prop : Continuous fun t : ℝ ↦
      -((c : ℂ) + (t : ℂ) * Complex.I) * z₀⁻¹ *
        Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z₀)).aestronglyMeasurable.smul
      hφ_meas
  let K : ℝ := ρ₁⁻¹ * R₀ * M
  let bound : ℝ → ℝ := fun t ↦
    K * |c| * Real.exp (-η * |t|) + K * (|t| * Real.exp (-η * |t|))
  have hd_main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := bound) (ball_mem_nhds z₀ hr)
    (eventually_of_mem (ball_mem_nhds z₀ hr) fun z hz ↦ (hF_int z hz).aestronglyMeasurable)
    (hF_int z₀ (mem_ball_self hr)) hF'_meas
    (.of_forall fun t z hz ↦ by
      obtain ⟨hz_s, hz_arg, hz_norm⟩ := hball_props z hz
      have hnorm_s : ‖-((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ |c| + |t| := by
        rw [norm_neg]
        simpa [Complex.norm_real] using norm_add_le (c : ℂ) ((t : ℂ) * Complex.I)
      have hinv_le : ‖z⁻¹‖ ≤ ρ₁⁻¹ := by rw [norm_inv]; exact inv_anti₀ hρ₁_pos hz_norm.1
      have hrpow_le : ‖z‖ ^ (-c) ≤ R₀ :=
        rpow_le_max_of_mem_Icc hρ₁_pos hz_norm.1 hz_norm.2
      dsimp only [F', bound]
      rw [norm_smul, norm_mul, norm_mul,
        norm_exp_neg_add_mul_I_mul_log (Complex.slitPlane_ne_zero hz_s) c t]
      calc ‖-((c : ℂ) + (t : ℂ) * Complex.I)‖ * ‖z⁻¹‖ *
            (‖z‖ ^ (-c) * Real.exp (t * z.arg)) * ‖φ ((c : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (|c| + |t|) * ρ₁⁻¹ * (R₀ * Real.exp (B * |t|)) * (M * Real.exp (-θ₀ * |t|)) := by
            refine mul_le_mul ?_ (hφ_bd t) (norm_nonneg _) (by positivity)
            refine mul_le_mul (mul_le_mul hnorm_s hinv_le (norm_nonneg _) (by positivity))
              (mul_le_mul hrpow_le (Real.exp_le_exp.mpr (mul_arg_le_abs hz_arg t))
                (Real.exp_pos _).le hR₀_nn) (by positivity) (by positivity)
        _ = (|c| + |t|) * K * (Real.exp (B * |t|) * Real.exp (-θ₀ * |t|)) := by
            dsimp only [K]; ring
        _ = (|c| + |t|) * K * Real.exp (-η * |t|) := by
            rw [← Real.exp_add]; congr 2; dsimp only [η]; ring
        _ = K * |c| * Real.exp (-η * |t|) + K * (|t| * Real.exp (-η * |t|)) := by ring)
    (((integrable_exp_neg_mul_abs hη).const_mul (K * |c|)).add
      ((integrable_abs_mul_exp_neg_mul_abs hη).const_mul K))
    (.of_forall fun t z hz ↦ by
      have hlog := (Complex.hasDerivAt_log (hball_props z hz).1).const_mul
        (-((c : ℂ) + (t : ℂ) * Complex.I))
      have hsmul := hlog.cexp.smul_const (φ ((c : ℂ) + (t : ℂ) * Complex.I))
      simpa only [F, F', mul_comm (Complex.exp _)] using hsmul)).2
  exact hd_main.differentiableAt.differentiableWithinAt

/-- When `θ₀ ≤ π`, the open sector `{z : ℂ | z ≠ 0 ∧ |z.arg| < θ₀}` automatically avoids the
negative real branch cut `Complex.slitPlaneᶜ`, so `holomorphicMellinInv c φ` is complex-analytic
on `{z : ℂ | z ≠ 0 ∧ |z.arg| < θ₀}`. -/
theorem analyticOnNhd_holomorphicMellinInv_of_exp_decay_of_le_pi [CompleteSpace E]
    {c M θ₀ : ℝ} {φ : ℂ → E} (hθ : θ₀ ≤ Real.pi)
    (hφ_meas : AEStronglyMeasurable (fun t : ℝ ↦ φ ((c : ℂ) + (t : ℂ) * Complex.I)) volume)
    (hφ_bd : ∀ t : ℝ, ‖φ ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * Real.exp (-θ₀ * |t|)) :
    AnalyticOnNhd ℂ (holomorphicMellinInv c φ) {z : ℂ | z ≠ 0 ∧ |z.arg| < θ₀} := by
  have hsub : {z : ℂ | z ≠ 0 ∧ |z.arg| < θ₀} ⊆
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀} := fun z ⟨hz0, harg⟩ ↦
    ⟨Complex.mem_slitPlane_iff_arg.mpr
      ⟨((le_abs_self z.arg).trans_lt (harg.trans_le hθ)).ne, hz0⟩, harg⟩
  exact (analyticOnNhd_holomorphicMellinInv_of_exp_decay hφ_meas hφ_bd).mono hsub

/-- Restricting a complex-analytic function `F : ℂ → E` on an open neighborhood `U` of `(0, ∞)`
to the positive real axis produces a real-analytic function on `(0, ∞)`. -/
theorem analyticOnNhd_real_of_analyticOnNhd_complex
    {f : ℝ → E} {F : ℂ → E} {U : Set ℂ}
    (hF : AnalyticOnNhd ℂ F U) (hU : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ U)
    (hfF : ∀ x : ℝ, 0 < x → f x = F (x : ℂ)) :
    AnalyticOnNhd ℝ f (Ioi (0 : ℝ)) := fun x hx ↦
  (((hF (x : ℂ) (hU x hx)).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x)).congr <|
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ (hfF y hy).symm

/-- Real analyticity of `mellinInv c φ` on `(0, ∞)` under vertical exponential decay
`‖φ (c + t * I)‖ ≤ M * exp (-θ₀ * |t|)` with `0 < θ₀`. -/
theorem analyticOnNhd_real_mellinInv_of_exp_decay [CompleteSpace E]
    {c M θ₀ : ℝ} {φ : ℂ → E} (hθ₀ : 0 < θ₀)
    (hφ_meas : AEStronglyMeasurable (fun t : ℝ ↦ φ ((c : ℂ) + (t : ℂ) * Complex.I)) volume)
    (hφ_bd : ∀ t : ℝ, ‖φ ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * Real.exp (-θ₀ * |t|)) :
    AnalyticOnNhd ℝ (mellinInv c φ) (Ioi (0 : ℝ)) :=
  analyticOnNhd_real_of_analyticOnNhd_complex
    (analyticOnNhd_holomorphicMellinInv_of_exp_decay hφ_meas hφ_bd)
    (fun x hx ↦ ⟨Complex.ofReal_mem_slitPlane.mpr hx, by
      rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; exact hθ₀⟩)
    (fun _ hx ↦ (holomorphicMellinInv_ofReal_eq_mellinInv c φ hx).symm)

/-- **Real-analytic identity principle on `(0, ∞)`**: two real-analytic functions on `(0, ∞)` that
agree on `(0, r)` (`r > 0`) agree on all of `(0, ∞)`. -/
theorem eqOn_Ioi_of_analyticOnNhd_real_of_eqOn_Ioo
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℝ f (Ioi 0)) (hg : AnalyticOnNhd ℝ g (Ioi 0))
    (heq : EqOn f g (Ioo 0 r)) :
    EqOn f g (Ioi 0) :=
  hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Ioi (mem_Ioi.mpr (half_pos hr))
    (Filter.eventually_of_mem (Ioo_mem_nhds (half_pos hr) (half_lt_self hr)) fun _ hx ↦ heq hx)

/-- **Complex-neighborhood identity principle on `(0, ∞)`**: if `f, g : ℝ → E` agree on `(0, ∞)`
with complex-analytic functions `F` on `U` and `G` on `V` (with `(0, ∞) ⊆ U, V`) and agree on
`(0, r)` (`r > 0`), then they agree on all of `(0, ∞)`. -/
theorem eqOn_Ioi_of_analyticOnNhd_complex_of_eqOn_Ioo
    {f g : ℝ → E} {F G : ℂ → E} {U V : Set ℂ} {r : ℝ} (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F U) (hU : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ U)
    (hfF : ∀ x : ℝ, 0 < x → f x = F (x : ℂ))
    (hG : AnalyticOnNhd ℂ G V) (hV : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ V)
    (hgG : ∀ x : ℝ, 0 < x → g x = G (x : ℂ))
    (heq : EqOn f g (Ioo 0 r)) :
    EqOn f g (Ioi 0) :=
  eqOn_Ioi_of_analyticOnNhd_real_of_eqOn_Ioo hr
    (analyticOnNhd_real_of_analyticOnNhd_complex hF hU hfF)
    (analyticOnNhd_real_of_analyticOnNhd_complex hG hV hgG) heq

end SectorAnalyticity

/-! ### Non-vacuity witnesses via the Gaussian kernel `s ↦ exp(s ^ 2)` -/

section Witnesses

private lemma norm_cexp_sq_vertical (σ t : ℝ) :
    ‖Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) ^ 2)‖ =
      Real.exp (σ ^ 2) * Real.exp (-t ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [sq, mul_re, add_re, ofReal_re, mul_im, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, zero_add]
  ring

private lemma verticalIntegrable_cexp_sq (σ : ℝ) :
    Complex.VerticalIntegrable (fun z : ℂ ↦ Complex.exp (z ^ 2)) σ :=
  ((integrable_exp_neg_mul_sq zero_lt_one).const_mul (Real.exp (σ ^ 2))).mono'
    ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) ^ 2)).aestronglyMeasurable)
    (.of_forall fun t ↦ by rw [norm_cexp_sq_vertical σ t, neg_mul, one_mul])

/-- Non-vacuity witness for `hasMellin_mellinInv_of_strip`: the entire Gaussian kernel
`φ(z) = exp(z ^ 2)` satisfies every hypothesis on any open vertical strip containing `c` and
`s.re`, giving `HasMellin (mellinInv c (fun z ↦ exp (z ^ 2))) s (exp (s ^ 2))` for all `c : ℝ`
and `s : ℂ`. -/
theorem hasMellin_mellinInv_exp_sq (c : ℝ) (s : ℂ) :
    HasMellin (mellinInv c (fun z : ℂ ↦ Complex.exp (z ^ 2))) s (Complex.exp (s ^ 2)) := by
  refine hasMellin_mellinInv_of_strip (a := min c s.re - 1) (b := max c s.re + 1)
    ⟨by linarith [min_le_left c s.re], by linarith [le_max_left c s.re]⟩
    (by linarith [min_le_right c s.re]) (by linarith [le_max_right c s.re])
    (Complex.differentiable_exp.comp (differentiable_id.pow 2)).differentiableOn
    (fun σ _ ↦ verticalIntegrable_cexp_sq σ) fun σ₁ σ₂ _ _ ε hε ↦ ?_
  let S : ℝ := max |σ₁| |σ₂|
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (S ^ 2) * Real.exp (-t ^ 2)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))).const_mul (Real.exp (S ^ 2))
    rwa [mul_zero] at h1
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨max T₀ 0, fun t ht σ hσ ↦ ?_⟩
  have hσ_abs : |σ| ≤ S := abs_le.mpr
    ⟨by linarith [hσ.1, neg_abs_le σ₁, le_max_left |σ₁| |σ₂|],
     by linarith [hσ.2, le_abs_self σ₂, le_max_right |σ₁| |σ₂|]⟩
  have hσ_sq : σ ^ 2 ≤ S ^ 2 := by rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg σ) hσ_abs 2
  have hdist := hT₀ |t| ((le_max_left T₀ 0).trans ht)
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity), sq_abs] at hdist
  rw [norm_cexp_sq_vertical σ t]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hσ_sq) (Real.exp_pos _).le).trans hdist.le

/-- Concrete nonzero evaluation witness:
`mellin (mellinInv 0 (fun z : ℂ ↦ Complex.exp (z ^ 2))) 0 = 1`. -/
theorem mellin_mellinInv_exp_sq_zero :
    mellin (mellinInv 0 (fun z : ℂ ↦ Complex.exp (z ^ 2))) 0 = 1 := by
  simpa using (hasMellin_mellinInv_exp_sq 0 0).2

/-- Non-vacuity witness for `analyticOnNhd_holomorphicMellinInv_of_exp_decay`: for any abscissa
`c : ℝ` and angle `θ₀ : ℝ`, `holomorphicMellinInv c (fun z ↦ exp (z ^ 2))` is complex-analytic on
`{z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀}` (in particular on all of `Complex.slitPlane`
when `θ₀ > π`). -/
theorem analyticOnNhd_holomorphicMellinInv_exp_sq (c θ₀ : ℝ) :
    AnalyticOnNhd ℂ (holomorphicMellinInv c (fun z : ℂ ↦ Complex.exp (z ^ 2)))
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀} :=
  analyticOnNhd_holomorphicMellinInv_of_exp_decay (M := Real.exp (c ^ 2 + θ₀ ^ 2 / 4))
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)).aestronglyMeasurable
    fun t ↦ by
      rw [norm_cexp_sq_vertical c t, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (|t| - θ₀ / 2), sq_abs t])

end Witnesses

end MeasureTheory
