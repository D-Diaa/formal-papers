module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.SpecialFunctions.Integrals.SqrtQuadratic

/-!
# Radial Potential-Well Period Bounds

This module establishes singular quadrature evaluations and uniform period bounds for
one-dimensional radial potential wells (`Real.radialWellIntegral`).

## Main declarations

- Model singular quadratures: `Real.intervalIntegrable_inv_sqrt_sub_left`,
  `Real.intervalIntegral_inv_sqrt_sub_left`, `Real.intervalIntegrable_inv_sqrt_sub_right`,
  `Real.intervalIntegral_inv_sqrt_sub_right`, `Real.intervalIntegrable_inv_sqrt_mul_sub`, and
  `Real.intervalIntegral_inv_sqrt_mul_sub`.
- `Real.radialWellIntegral`: the radial potential-well time quadrature
  `∫ r in r₁..r₂, (√(E - Ψ r))⁻¹` at energy `E`.
- Uniform lower and upper bounds: second-derivative lower bound
  `Real.radialWellIntegral_ge_of_deriv2_le`, three-region upper bound
  `Real.radialWellIntegral_le_of_three_region`, and convex secant integrability and upper bound
  `Real.intervalIntegrable_inv_sqrt_sub_of_convex` and
  `Real.intervalIntegral_inv_sqrt_sub_le_of_convex`.
- Relativistic energy radicand comparisons: `Real.inv_sqrt_sub_le_sqrt_mul_inv_sqrt_sq_sub` and
  `Real.sqrt_mul_inv_sqrt_sq_sub_le_inv_sqrt_sub`.
- Harmonic oscillator witness: `Real.radialWellIntegral_sq_neg_sqrt_sqrt`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set intervalIntegral
open scoped Interval

namespace Real

section ModelQuadratures

variable {a b : ℝ}

private lemma hasDerivAt_two_mul_sqrt_sub_left {r : ℝ} (hr : a < r) :
    HasDerivAt (fun x ↦ 2 * √(x - a)) (√(r - a))⁻¹ r := by
  have hpos : 0 < r - a := sub_pos.2 hr
  have hd : HasDerivAt (fun x ↦ √(x - a)) (1 / (2 * √(r - a))) r := by
    simpa using ((hasDerivAt_id r).sub_const a).sqrt hpos.ne'
  refine (hd.const_mul 2).congr_deriv ?_
  have : √(r - a) ≠ 0 := (sqrt_pos.2 hpos).ne'
  field_simp

private lemma hasDerivAt_neg_two_mul_sqrt_sub_right {r : ℝ} (hr : r < b) :
    HasDerivAt (fun x ↦ -(2 * √(b - x))) (√(b - r))⁻¹ r := by
  have hpos : 0 < b - r := sub_pos.2 hr
  have hd : HasDerivAt (fun x ↦ √(b - x)) (-1 / (2 * √(b - r))) r := by
    simpa using ((hasDerivAt_id r).const_sub b).sqrt hpos.ne'
  refine (hd.const_mul 2).neg.congr_deriv ?_
  have : √(b - r) ≠ 0 := (sqrt_pos.2 hpos).ne'
  field_simp

/-- The singular integrand `r ↦ (√(r - a))⁻¹` is interval integrable on `[a, b]` for `a < b`. -/
theorem intervalIntegrable_inv_sqrt_sub_left (hab : a < b) :
    IntervalIntegrable (fun r ↦ (√(r - a))⁻¹) volume a b := by
  refine intervalIntegrable_deriv_of_nonneg (g := fun x ↦ 2 * √(x - a))
    ((by fun_prop : Continuous fun x ↦ 2 * √(x - a)).continuousOn) ?_ ?_ <;>
    rw [Ioo_min_max, uIoo_of_le hab.le]
  exacts [fun r hr ↦ hasDerivAt_two_mul_sqrt_sub_left hr.1, fun _ _ ↦ by positivity]

/-- Exact evaluation `∫ r in a..b, (√(r - a))⁻¹ = 2 * √(b - a)` for `a < b`. -/
theorem intervalIntegral_inv_sqrt_sub_left (hab : a < b) :
    (∫ r in a..b, (√(r - a))⁻¹) = 2 * √(b - a) := by
  rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hab.le
    ((by fun_prop : Continuous fun x ↦ 2 * √(x - a)).continuousOn)
    (fun r hr ↦ hasDerivAt_two_mul_sqrt_sub_left hr.1) (fun _ _ ↦ by positivity)]
  simp

/-- The singular integrand `r ↦ (√(b - r))⁻¹` is interval integrable on `[a, b]` for `a < b`. -/
theorem intervalIntegrable_inv_sqrt_sub_right (hab : a < b) :
    IntervalIntegrable (fun r ↦ (√(b - r))⁻¹) volume a b := by
  refine intervalIntegrable_deriv_of_nonneg (g := fun x ↦ -(2 * √(b - x)))
    ((by fun_prop : Continuous fun x ↦ -(2 * √(b - x))).continuousOn) ?_ ?_ <;>
    rw [Ioo_min_max, uIoo_of_le hab.le]
  exacts [fun r hr ↦ hasDerivAt_neg_two_mul_sqrt_sub_right hr.2, fun _ _ ↦ by positivity]

/-- Exact evaluation `∫ r in a..b, (√(b - r))⁻¹ = 2 * √(b - a)` for `a < b`. -/
theorem intervalIntegral_inv_sqrt_sub_right (hab : a < b) :
    (∫ r in a..b, (√(b - r))⁻¹) = 2 * √(b - a) := by
  rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hab.le
    ((by fun_prop : Continuous fun x ↦ -(2 * √(b - x))).continuousOn)
    (fun r hr ↦ hasDerivAt_neg_two_mul_sqrt_sub_right hr.2) (fun _ _ ↦ by positivity)]
  simp

/-- The arcsine integrand `η ↦ (√((η - a) * (b - η)))⁻¹` is interval integrable on `[a, b]`. -/
theorem intervalIntegrable_inv_sqrt_mul_sub :
    IntervalIntegrable (fun η ↦ (√((η - a) * (b - η)))⁻¹) volume a b := by
  simpa only [one_div] using
    (TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := a) (b := b))

/-- Exact evaluation `∫ η in a..b, (√((η - a) * (b - η)))⁻¹ = π` for `a < b`. -/
theorem intervalIntegral_inv_sqrt_mul_sub (hab : a < b) :
    (∫ η in a..b, (√((η - a) * (b - η)))⁻¹) = π := by
  simpa only [one_div] using TauCeti.integral_one_div_sqrt_mul_sub_mul_sub hab

end ModelQuadratures

section RadialWellBounds

/-- The radial potential-well time quadrature `∫ r in r₁..r₂, (√(E - Ψ r))⁻¹` at energy `E`. -/
def radialWellIntegral (Ψ : ℝ → ℝ) (E r₁ r₂ : ℝ) : ℝ :=
  ∫ r in r₁..r₂, (√(E - Ψ r))⁻¹

/-- Definitional unfolding of `Real.radialWellIntegral`. -/
theorem radialWellIntegral_def (Ψ : ℝ → ℝ) (E r₁ r₂ : ℝ) :
    radialWellIntegral Ψ E r₁ r₂ = ∫ r in r₁..r₂, (√(E - Ψ r))⁻¹ :=
  rfl

/-- At equal endpoints, `Real.radialWellIntegral` vanishes. -/
@[simp]
theorem radialWellIntegral_same (Ψ : ℝ → ℝ) (E r : ℝ) :
    radialWellIntegral Ψ E r r = 0 := by
  simp [radialWellIntegral_def]

/-- **Uniform positive lower bound on the radial potential-well integral.** If `Ψ` has a critical
point at `r₀ ∈ (r₁, r₂)` with `Ψ r₀ < E = Ψ r₂`, `Ψ < E` on `(r₁, r₂)`, and `Ψ'' ≤ M` (`M > 0`) on
`[r₀, r₂]`, then `√(2 / M) ≤ radialWellIntegral Ψ E r₁ r₂`. -/
theorem radialWellIntegral_ge_of_deriv2_le {Ψ : ℝ → ℝ} {E r₁ r₀ r₂ M : ℝ}
    (h10 : r₁ < r₀) (h02 : r₀ < r₂) (hE₀ : Ψ r₀ < E) (hE₂ : Ψ r₂ = E)
    (hlt : ∀ r ∈ Ioo r₁ r₂, Ψ r < E) (hdΨ : Differentiable ℝ Ψ)
    (hd2Ψ : ∀ r ∈ Icc r₀ r₂, DifferentiableAt ℝ (deriv Ψ) r)
    (hcrit : deriv Ψ r₀ = 0) (hM : 0 < M)
    (hbound : ∀ r ∈ Icc r₀ r₂, deriv (deriv Ψ) r ≤ M)
    (hint : IntervalIntegrable (fun r ↦ (√(E - Ψ r))⁻¹) volume r₁ r₂) :
    √(2 / M) ≤ radialWellIntegral Ψ E r₁ r₂ := by
  obtain ⟨rs, hrs_mem, hrs_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 h02.le) hdΨ.continuous.continuousOn
  have hΨrs_lt : Ψ rs < E := (hrs_min (left_mem_Icc.2 h02.le)).trans_lt hE₀
  have hrs_lt : rs < r₂ := lt_of_le_of_ne hrs_mem.2 fun h ↦ (h ▸ hΨrs_lt).ne hE₂
  have hd_rs : deriv Ψ rs = 0 := by
    rcases eq_or_lt_of_le hrs_mem.1 with rfl | hrs_gt
    · exact hcrit
    · exact (hrs_min.isLocalMin (Icc_mem_nhds hrs_gt hrs_lt)).deriv_eq_zero
  set g' : ℝ → ℝ := fun r ↦ deriv Ψ r - M * (r - rs)
  have hg'_cont : ContinuousOn g' (Icc rs r₂) :=
    ContinuousOn.sub (fun r hr ↦ (hd2Ψ r ⟨hrs_mem.1.trans hr.1, hr.2⟩).continuousAt
      |>.continuousWithinAt) (by fun_prop)
  have hg'_anti : AntitoneOn g' (Icc rs r₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc rs r₂) hg'_cont ?_ ?_ <;> rw [interior_Icc]
    · exact fun r hr ↦ ((hd2Ψ r ⟨hrs_mem.1.trans hr.1.le, hr.2.le⟩).sub
        ((differentiableAt_id.sub_const rs).const_mul M)).differentiableWithinAt
    · intro r hr
      have hrIcc : r ∈ Icc r₀ r₂ := ⟨hrs_mem.1.trans hr.1.le, hr.2.le⟩
      have hd_g' : HasDerivAt g' (deriv (deriv Ψ) r - M) r :=
        (hd2Ψ r hrIcc).hasDerivAt.sub (by simpa using ((hasDerivAt_id r).sub_const rs).const_mul M)
      rw [hd_g'.deriv]; linarith [hbound r hrIcc]
  have hg'_le : ∀ r ∈ Icc rs r₂, deriv Ψ r ≤ M * (r - rs) := fun r hr ↦ by
    have hle := hg'_anti (left_mem_Icc.2 hrs_lt.le) hr hr.1
    simp only [g', hd_rs, sub_self, mul_zero] at hle; linarith
  set G : ℝ → ℝ := fun r ↦ Ψ r - Ψ rs - M / 2 * (r - rs) ^ 2
  have hG_cont : ContinuousOn G (Icc rs r₂) :=
    ((hdΨ.continuous.sub continuous_const).sub (by fun_prop)).continuousOn
  have hG_anti : AntitoneOn G (Icc rs r₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc rs r₂) hG_cont ?_ ?_
    · exact fun r _ ↦ (((hdΨ r).sub_const (Ψ rs)).sub
        (((differentiableAt_id.sub_const rs).pow 2).const_mul (M / 2))).differentiableWithinAt
    · rw [interior_Icc]; intro r hr
      have hsub : HasDerivAt (fun x ↦ x - rs) 1 r := (hasDerivAt_id r).sub_const rs
      have hq : HasDerivAt (fun x ↦ M / 2 * (x - rs) ^ 2) (M * (r - rs)) r :=
        ((hsub.pow 2).const_mul (M / 2)).congr_deriv (by ring)
      have hdG : HasDerivAt G (deriv Ψ r - M * (r - rs)) r :=
        ((hdΨ r).hasDerivAt.sub_const (Ψ rs)).sub hq
      rw [hdG.deriv]; linarith [hg'_le r (Ioo_subset_Icc_self hr)]
  have hE_diff_le : E - Ψ rs ≤ M / 2 * (r₂ - rs) ^ 2 := by
    have hle := hG_anti (left_mem_Icc.2 hrs_lt.le) (right_mem_Icc.2 hrs_lt.le) hrs_lt.le
    simp only [G, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      hE₂] at hle; linarith
  have hsqrt_le : √(E - Ψ rs) ≤ √(M / 2) * (r₂ - rs) := by
    calc √(E - Ψ rs) ≤ √(M / 2 * (r₂ - rs) ^ 2) := sqrt_le_sqrt hE_diff_le
      _ = √(M / 2) * (r₂ - rs) := by rw [sqrt_mul (by positivity), sqrt_sq (sub_pos.2 hrs_lt).le]
  have hratio : √(2 / M) ≤ (r₂ - rs) * (√(E - Ψ rs))⁻¹ := by
    have hposE : 0 < √(E - Ψ rs) := sqrt_pos.2 (sub_pos.2 hΨrs_lt)
    have hposM : 0 < √(M / 2) := sqrt_pos.2 (by positivity)
    rw [show √(2 / M) = (√(M / 2))⁻¹ by rw [← sqrt_inv, inv_div], inv_le_iff_one_le_mul₀ hposM]
    calc (1 : ℝ) = √(E - Ψ rs) * (√(E - Ψ rs))⁻¹ := (mul_inv_cancel₀ hposE.ne').symm
      _ ≤ (√(M / 2) * (r₂ - rs)) * (√(E - Ψ rs))⁻¹ :=
          mul_le_mul_of_nonneg_right hsqrt_le (inv_nonneg.2 hposE.le)
      _ = (r₂ - rs) * (√(E - Ψ rs))⁻¹ * √(M / 2) := by ring
  have hrs_gt : r₁ < rs := h10.trans_le hrs_mem.1
  have hmem_u : rs ∈ uIcc r₁ r₂ := by
    rw [uIcc_of_le (h10.trans h02).le]; exact ⟨hrs_gt.le, hrs_lt.le⟩
  have hint₁ := hint.mono_set (uIcc_subset_uIcc_left hmem_u)
  have hint₂ := hint.mono_set (uIcc_subset_uIcc_right hmem_u)
  have hnn₁ : 0 ≤ ∫ r in r₁..rs, (√(E - Ψ r))⁻¹ :=
    intervalIntegral.integral_nonneg hrs_gt.le fun _ _ ↦ inv_nonneg.2 (sqrt_nonneg _)
  have hlow₂ : (r₂ - rs) * (√(E - Ψ rs))⁻¹ ≤ ∫ r in rs..r₂, (√(E - Ψ r))⁻¹ := by
    rw [show (r₂ - rs) * (√(E - Ψ rs))⁻¹ = ∫ _ in rs..r₂, (√(E - Ψ rs))⁻¹ by simp [smul_eq_mul],
      intervalIntegral.integral_of_le hrs_lt.le, intervalIntegral.integral_of_le hrs_lt.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hrs_lt.le).1 hint₂) measurableSet_Ioo ?_
    intro r hr
    have hmin_r : Ψ rs ≤ Ψ r := hrs_min ⟨hrs_mem.1.trans hr.1.le, hr.2.le⟩
    exact inv_anti₀ (sqrt_pos.2 (sub_pos.2 (hlt r ⟨hrs_gt.trans hr.1, hr.2⟩)))
      (sqrt_le_sqrt (by linarith))
  rw [radialWellIntegral_def, ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
  linarith

private lemma intervalIntegral_inv_sqrt_sub_right_branch {Ψ : ℝ → ℝ} {E r₀ r₂ a q : ℝ}
    (h02 : r₀ < r₂) (hE₀ : Ψ r₀ < E) (hE₂ : Ψ r₂ = E)
    (hlt : ∀ r ∈ Ioo r₀ r₂, Ψ r < E) (hdΨ : Differentiable ℝ Ψ)
    (hd2Ψ : ∀ r ∈ Icc r₀ r₂, DifferentiableAt ℝ (deriv Ψ) r)
    (hcrit : deriv Ψ r₀ = 0) (hpos' : ∀ r ∈ Ioc r₀ r₂, 0 < deriv Ψ r)
    (ha : 0 < a) (hq : 0 < q)
    (hmid : ∀ r ∈ Icc r₀ r₂, r - r₀ ≤ q → a ≤ deriv (deriv Ψ) r)
    (hright : ∀ r ∈ Icc r₀ r₂, r₀ + q ≤ r → a ≤ deriv Ψ r)
    (hint : IntervalIntegrable (fun r ↦ (√(E - Ψ r))⁻¹) volume r₀ r₂) :
    (∫ r in r₀..r₂, (√(E - Ψ r))⁻¹) ≤ 2 * √(r₂ - r₀) / √a + π / √(2 * a) := by
  set rm : ℝ := min r₂ (r₀ + q)
  have hr₀m : r₀ < rm := lt_min h02 (by linarith)
  have hrm₂ : rm ≤ r₂ := min_le_left _ _
  have hrm_u : rm ∈ uIcc r₀ r₂ := by rw [uIcc_of_le h02.le]; exact ⟨hr₀m.le, hrm₂⟩
  have hint₁ := hint.mono_set (uIcc_subset_uIcc_left hrm_u)
  have hint₂ := hint.mono_set (uIcc_subset_uIcc_right hrm_u)
  have hΨ_mono : StrictMonoOn Ψ (Icc r₀ r₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc r₀ r₂) hdΨ.continuous.continuousOn ?_
    rw [interior_Icc]; exact fun r hr ↦ hpos' r ⟨hr.1, hr.2.le⟩
  have hderiv_sq : ∀ r ∈ Icc r₀ rm, 2 * a * (Ψ r - Ψ r₀) ≤ (deriv Ψ r) ^ 2 := by
    set H : ℝ → ℝ := fun r ↦ (deriv Ψ r) ^ 2 - 2 * a * (Ψ r - Ψ r₀)
    have hd_cont : ContinuousOn (deriv Ψ) (Icc r₀ rm) := fun r hr ↦
      (hd2Ψ r ⟨hr.1, hr.2.trans hrm₂⟩).continuousAt.continuousWithinAt
    have hH_cont : ContinuousOn H (Icc r₀ rm) :=
      (hd_cont.pow 2).sub
        ((continuous_const.mul (hdΨ.continuous.sub continuous_const)).continuousOn)
    have hH_mono : MonotoneOn H (Icc r₀ rm) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc r₀ rm) hH_cont ?_ ?_ <;> rw [interior_Icc]
      · exact fun r hr ↦ (((hd2Ψ r ⟨hr.1.le, hr.2.le.trans hrm₂⟩).pow 2).sub
          (((hdΨ r).sub_const (Ψ r₀)).const_mul (2 * a))).differentiableWithinAt
      · intro r hr
        have hrIcc : r ∈ Icc r₀ r₂ := ⟨hr.1.le, hr.2.le.trans hrm₂⟩
        have h1 : HasDerivAt (fun x ↦ (deriv Ψ x) ^ 2) (2 * deriv Ψ r * deriv (deriv Ψ) r) r :=
          ((hd2Ψ r hrIcc).hasDerivAt.pow 2).congr_deriv (by ring)
        have h2 : HasDerivAt (fun x ↦ 2 * a * (Ψ x - Ψ r₀)) (2 * a * deriv Ψ r) r :=
          (((hdΨ r).hasDerivAt.sub_const (Ψ r₀)).const_mul (2 * a)).congr_deriv (by ring)
        have hdH : HasDerivAt H (2 * deriv Ψ r * (deriv (deriv Ψ) r - a)) r :=
          (h1.sub h2).congr_deriv (by ring)
        rw [hdH.deriv]
        exact mul_nonneg (mul_nonneg zero_le_two (hpos' r ⟨hr.1, hr.2.le.trans hrm₂⟩).le)
          (sub_nonneg.2 (hmid r hrIcc (by linarith [hr.2.trans_le (min_le_right r₂ (r₀ + q))])))
    intro r hr
    have hle := hH_mono (left_mem_Icc.2 hr₀m.le) hr hr.1
    simp only [H, hcrit, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self,
      mul_zero] at hle; linarith
  have hSm : (∫ r in r₀..rm, (√(E - Ψ r))⁻¹) ≤ π / √(2 * a) := by
    set g : ℝ → ℝ := fun η ↦ (√((η - Ψ r₀) * (E - η)))⁻¹
    set F : ℝ → ℝ := fun r ↦ arcsin ((2 * Ψ r - Ψ r₀ - E) / (E - Ψ r₀))
    have hF_cont : Continuous F :=
      continuous_arcsin.comp (((continuous_const.mul hdΨ.continuous).sub continuous_const |>.sub
        continuous_const).div_const _)
    have hF_deriv : ∀ r ∈ Ioo r₀ rm, HasDerivAt F (g (Ψ r) * deriv Ψ r) r := fun r hr ↦ by
      have hΨIoo : Ψ r ∈ Ioo (Ψ r₀) E :=
        ⟨hΨ_mono (left_mem_Icc.2 h02.le) ⟨hr.1.le, hr.2.le.trans hrm₂⟩ hr.1,
          hlt r ⟨hr.1, hr.2.trans_le hrm₂⟩⟩
      exact ((TauCeti.hasDerivAt_arcsin_two_mul_sub_sub_div_sub hΨIoo).comp r
        (hdΨ r).hasDerivAt).congr_deriv (by simp [g, one_div])
    have hg_nn : ∀ r ∈ Ioo r₀ rm, 0 ≤ g (Ψ r) * deriv Ψ r := fun r hr ↦
      mul_nonneg (inv_nonneg.2 (sqrt_nonneg _)) (hpos' r ⟨hr.1, hr.2.le.trans hrm₂⟩).le
    have hcomp_int : IntervalIntegrable (fun r ↦ g (Ψ r) * deriv Ψ r) volume r₀ rm := by
      refine intervalIntegrable_deriv_of_nonneg hF_cont.continuousOn ?_ ?_ <;>
        rw [Ioo_min_max, uIoo_of_le hr₀m.le]
      exacts [hF_deriv, hg_nn]
    have hcomp_le_pi : (∫ r in r₀..rm, g (Ψ r) * deriv Ψ r) ≤ π := by
      rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hr₀m.le
        hF_cont.continuousOn hF_deriv hg_nn]
      have hFr₀ : F r₀ = -(π / 2) := by
        simp only [F]
        rw [show (2 * Ψ r₀ - Ψ r₀ - E) / (E - Ψ r₀) = -1 by
          field_simp [(sub_pos.2 hE₀).ne']; ring, arcsin_neg_one]
      linarith [hFr₀, arcsin_le_pi_div_two ((2 * Ψ rm - Ψ r₀ - E) / (E - Ψ r₀))]
    have hpt : ∀ r ∈ Ioo r₀ rm, (√(E - Ψ r))⁻¹ ≤ (√(2 * a))⁻¹ * (g (Ψ r) * deriv Ψ r) := by
      intro r hr
      have hr_gt : Ψ r₀ < Ψ r := hΨ_mono (left_mem_Icc.2 h02.le) ⟨hr.1.le, hr.2.le.trans hrm₂⟩ hr.1
      have hd_pos : 0 < deriv Ψ r := hpos' r ⟨hr.1, hr.2.le.trans hrm₂⟩
      have hd_ge : √(2 * a) * √(Ψ r - Ψ r₀) ≤ deriv Ψ r := by
        rw [← sqrt_mul (by positivity), ← sqrt_sq hd_pos.le]
        exact sqrt_le_sqrt (hderiv_sq r (Ioo_subset_Icc_self hr))
      have hpos_p : 0 < √(2 * a) * √(Ψ r - Ψ r₀) :=
        mul_pos (sqrt_pos.2 (by positivity)) (sqrt_pos.2 (sub_pos.2 hr_gt))
      have h1 : 1 ≤ (√(2 * a))⁻¹ * (deriv Ψ r * (√(Ψ r - Ψ r₀))⁻¹) := by
        calc (1 : ℝ) = (√(2 * a) * √(Ψ r - Ψ r₀)) * (√(2 * a) * √(Ψ r - Ψ r₀))⁻¹ :=
              (mul_inv_cancel₀ hpos_p.ne').symm
          _ ≤ deriv Ψ r * (√(2 * a) * √(Ψ r - Ψ r₀))⁻¹ :=
              mul_le_mul_of_nonneg_right hd_ge (inv_nonneg.2 hpos_p.le)
          _ = (√(2 * a))⁻¹ * (deriv Ψ r * (√(Ψ r - Ψ r₀))⁻¹) := by rw [mul_inv]; ring
      simp only [g, sqrt_mul (sub_nonneg.2 hr_gt.le), mul_inv]
      calc (√(E - Ψ r))⁻¹ = 1 * (√(E - Ψ r))⁻¹ := (one_mul _).symm
        _ ≤ ((√(2 * a))⁻¹ * (deriv Ψ r * (√(Ψ r - Ψ r₀))⁻¹)) * (√(E - Ψ r))⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 (sqrt_nonneg _))
        _ = (√(2 * a))⁻¹ * ((√(Ψ r - Ψ r₀))⁻¹ * (√(E - Ψ r))⁻¹ * deriv Ψ r) := by ring
    have hmono : (∫ r in r₀..rm, (√(E - Ψ r))⁻¹) ≤
        (√(2 * a))⁻¹ * ∫ r in r₀..rm, g (Ψ r) * deriv Ψ r := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hr₀m.le,
        intervalIntegral.integral_of_le hr₀m.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr₀m.le).1 hint₁)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr₀m.le).1
          (hcomp_int.const_mul (√(2 * a))⁻¹)) measurableSet_Ioo hpt
    calc (∫ r in r₀..rm, (√(E - Ψ r))⁻¹)
        ≤ (√(2 * a))⁻¹ * π := hmono.trans (mul_le_mul_of_nonneg_left hcomp_le_pi (by positivity))
      _ = π / √(2 * a) := by ring
  have hSr : (∫ r in rm..r₂, (√(E - Ψ r))⁻¹) ≤ 2 * √(r₂ - r₀) / √a := by
    rcases hrm₂.eq_or_lt with hrm_eq | hrm_lt
    · rw [hrm_eq, intervalIntegral.integral_same]; positivity
    have hrm_val : rm = r₀ + q := by
      rcases min_cases r₂ (r₀ + q) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact False.elim (hrm_lt.ne h1)
      · exact h1
    have hpt_tail : ∀ r ∈ Ioo rm r₂, (√(E - Ψ r))⁻¹ ≤ (√a)⁻¹ * (√(r₂ - r))⁻¹ := by
      intro r hr
      have hmvt : a * (r₂ - r) ≤ E - Ψ r := by
        have hge : ∀ x ∈ interior (Icc r r₂), a ≤ deriv Ψ x := by
          rw [interior_Icc]; intro x hx
          exact hright x ⟨hr₀m.le.trans (hr.1.le.trans hx.1.le), hx.2.le⟩
            (by linarith [hrm_val, hr.1, hx.1])
        have hs := (convex_Icc r r₂).mul_sub_le_image_sub_of_le_deriv
          hdΨ.continuous.continuousOn hdΨ.differentiableOn hge r (left_mem_Icc.2 hr.2.le) r₂
          (right_mem_Icc.2 hr.2.le) hr.2.le
        rwa [hE₂] at hs
      have hle := inv_anti₀ (sqrt_pos.2 (mul_pos ha (sub_pos.2 hr.2))) (sqrt_le_sqrt hmvt)
      rwa [sqrt_mul ha.le, mul_inv] at hle
    have hmono_tail : (∫ r in rm..r₂, (√(E - Ψ r))⁻¹) ≤
        (√a)⁻¹ * ∫ r in rm..r₂, (√(r₂ - r))⁻¹ := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hrm_lt.le,
        intervalIntegral.integral_of_le hrm_lt.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hrm_lt.le).1 hint₂)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hrm_lt.le).1
          ((intervalIntegrable_inv_sqrt_sub_right hrm_lt).const_mul (√a)⁻¹))
        measurableSet_Ioo hpt_tail
    rw [intervalIntegral_inv_sqrt_sub_right hrm_lt] at hmono_tail
    have hlen : √(r₂ - rm) ≤ √(r₂ - r₀) := sqrt_le_sqrt (by linarith)
    calc (∫ r in rm..r₂, (√(E - Ψ r))⁻¹)
        ≤ (√a)⁻¹ * (2 * √(r₂ - r₀)) := hmono_tail.trans (by gcongr)
      _ = 2 * √(r₂ - r₀) / √a := by ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
  linarith

/-- **Three-region uniform upper bound on the radial potential-well integral.** For a single-well
potential `Ψ` on `[r₁, r₂]` with unique critical minimum at `r₀ ∈ (r₁, r₂)`, `Ψ'' ≥ a` on
`{|r - r₀| ≤ q}`, `Ψ' ≤ -a` to the left of `r₀ - q`, and `Ψ' ≥ a` to the right of `r₀ + q`, the
improper quadrature converges and satisfies
`radialWellIntegral Ψ E r₁ r₂ ≤ 4 * √(r₂ - r₁) / √a + 2 * π / √(2 * a)`. -/
theorem radialWellIntegral_le_of_three_region {Ψ : ℝ → ℝ} {E r₁ r₀ r₂ a q : ℝ}
    (h10 : r₁ < r₀) (h02 : r₀ < r₂) (hE₁ : Ψ r₁ = E) (hE₂ : Ψ r₂ = E) (hE₀ : Ψ r₀ < E)
    (hlt : ∀ r ∈ Ioo r₁ r₂, Ψ r < E) (hdΨ : Differentiable ℝ Ψ)
    (hd2Ψ : ∀ r ∈ Icc r₁ r₂, DifferentiableAt ℝ (deriv Ψ) r)
    (hcrit : deriv Ψ r₀ = 0)
    (hneg' : ∀ r ∈ Ico r₁ r₀, deriv Ψ r < 0)
    (hpos' : ∀ r ∈ Ioc r₀ r₂, 0 < deriv Ψ r)
    (ha : 0 < a) (hq : 0 < q)
    (hmid : ∀ r ∈ Icc r₁ r₂, |r - r₀| ≤ q → a ≤ deriv (deriv Ψ) r)
    (hleft : ∀ r ∈ Icc r₁ r₂, r ≤ r₀ - q → deriv Ψ r ≤ -a)
    (hright : ∀ r ∈ Icc r₁ r₂, r₀ + q ≤ r → a ≤ deriv Ψ r) :
    IntervalIntegrable (fun r ↦ (√(E - Ψ r))⁻¹) volume r₁ r₂ ∧
      radialWellIntegral Ψ E r₁ r₂ ≤ 4 * √(r₂ - r₁) / √a + 2 * π / √(2 * a) := by
  have h12 : r₁ < r₂ := h10.trans h02
  have hint : IntervalIntegrable (fun r ↦ (√(E - Ψ r))⁻¹) volume r₁ r₂ := by
    have hd₁ : deriv Ψ r₁ ≠ 0 := (hneg' r₁ (left_mem_Ico.2 h10)).ne
    have hd₂ : deriv Ψ r₂ ≠ 0 := (hpos' r₂ (right_mem_Ioc.2 h02)).ne'
    simpa only [one_div] using
      TauCeti.intervalIntegrable_one_div_sqrt_of_hasDerivWithinAt (g := fun r ↦ E - Ψ r) h12
        (continuousOn_const.sub hdΨ.continuous.continuousOn) (fun r hr ↦ sub_pos.2 (hlt r hr))
        (fun _ ↦ ⟨-deriv Ψ r₁, neg_ne_zero.2 hd₁,
          ((hdΨ r₁).hasDerivAt.const_sub E).hasDerivWithinAt⟩)
        (fun _ ↦ ⟨-deriv Ψ r₂, neg_ne_zero.2 hd₂,
          ((hdΨ r₂).hasDerivAt.const_sub E).hasDerivWithinAt⟩)
  refine ⟨hint, ?_⟩
  have hr₀_u : r₀ ∈ uIcc r₁ r₂ := by rw [uIcc_of_le h12.le]; exact ⟨h10.le, h02.le⟩
  have hintL := hint.mono_set (uIcc_subset_uIcc_left hr₀_u)
  have hintR := hint.mono_set (uIcc_subset_uIcc_right hr₀_u)
  have hR := intervalIntegral_inv_sqrt_sub_right_branch h02 hE₀ hE₂
    (fun r hr ↦ hlt r ⟨h10.trans hr.1, hr.2⟩) hdΨ (fun r hr ↦ hd2Ψ r ⟨h10.le.trans hr.1, hr.2⟩)
    hcrit hpos' ha hq
    (fun r hr hqr ↦ hmid r ⟨h10.le.trans hr.1, hr.2⟩
      (by rwa [abs_of_nonneg (sub_nonneg.2 hr.1)]))
    (fun r hr hqr ↦ hright r ⟨h10.le.trans hr.1, hr.2⟩ hqr) hintR
  set Φ : ℝ → ℝ := fun r ↦ Ψ (2 * r₀ - r)
  have hdΦ_pt : ∀ r, HasDerivAt Φ (-deriv Ψ (2 * r₀ - r)) r := fun r ↦
    ((hdΨ (2 * r₀ - r)).hasDerivAt.comp r
      (by simpa using (hasDerivAt_id r).const_sub (2 * r₀))).congr_deriv (by ring)
  have hdΦ_eq : deriv Φ = fun r ↦ -deriv Ψ (2 * r₀ - r) := funext fun r ↦ (hdΦ_pt r).deriv
  have hd2Φ_pt : ∀ r ∈ Icc r₀ (2 * r₀ - r₁),
      HasDerivAt (deriv Φ) (deriv (deriv Ψ) (2 * r₀ - r)) r := fun r hr ↦ by
    rw [hdΦ_eq]
    exact (((hd2Ψ _ ⟨by linarith [hr.2], by linarith [hr.1, h02]⟩).hasDerivAt.comp r
      (by simpa using (hasDerivAt_id r).const_sub (2 * r₀))).neg).congr_deriv (by ring)
  have hintΦ : IntervalIntegrable (fun r ↦ (√(E - Φ r))⁻¹) volume r₀ (2 * r₀ - r₁) := by
    simpa [Φ, show 2 * r₀ - r₀ = r₀ by ring] using (hintL.comp_sub_left (2 * r₀)).symm
  have hL_refl := intervalIntegral_inv_sqrt_sub_right_branch (Ψ := Φ)
    (by linarith : r₀ < 2 * r₀ - r₁)
    (by dsimp [Φ]; rw [show 2 * r₀ - r₀ = r₀ by ring]; exact hE₀)
    (by dsimp [Φ]; rw [show 2 * r₀ - (2 * r₀ - r₁) = r₁ by ring]; exact hE₁)
    (fun r hr ↦ hlt (2 * r₀ - r) ⟨by linarith [hr.2], by linarith [hr.1, h02]⟩)
    (fun r ↦ (hdΦ_pt r).differentiableAt) (fun r hr ↦ (hd2Φ_pt r hr).differentiableAt)
    (by rw [hdΦ_eq]; simp [show 2 * r₀ - r₀ = r₀ by ring, hcrit])
    (fun r hr ↦ by rw [hdΦ_eq]; exact neg_pos.2 (hneg' _ ⟨by linarith [hr.2], by linarith [hr.1]⟩))
    ha hq
    (fun r hr hqr ↦ by
      rw [(hd2Φ_pt r hr).deriv]
      refine hmid _ ⟨by linarith [hr.2], by linarith [hr.1, h02]⟩ ?_
      rwa [show 2 * r₀ - r - r₀ = -(r - r₀) by ring, abs_neg, abs_of_nonneg (sub_nonneg.2 hr.1)])
    (fun r hr hqr ↦ by
      have hle_left := hleft (2 * r₀ - r) ⟨by linarith [hr.2], by linarith [hr.1, h02]⟩
        (by linarith)
      rw [hdΦ_eq]; dsimp; linarith)
    hintΦ
  have hL_eq : (∫ r in r₁..r₀, (√(E - Ψ r))⁻¹) =
      ∫ r in r₀..(2 * r₀ - r₁), (√(E - Φ r))⁻¹ := by
    have hcov := intervalIntegral.integral_comp_sub_left (fun u ↦ (√(E - Ψ u))⁻¹) (2 * r₀)
      (a := r₀) (b := 2 * r₀ - r₁)
    simpa [Φ, show 2 * r₀ - (2 * r₀ - r₁) = r₁ by ring,
      show 2 * r₀ - r₀ = r₀ by ring] using hcov.symm
  have hlenR : √(r₂ - r₀) ≤ √(r₂ - r₁) := sqrt_le_sqrt (by linarith)
  have hlenL : √(2 * r₀ - r₁ - r₀) ≤ √(r₂ - r₁) := sqrt_le_sqrt (by linarith)
  have hR' : (∫ r in r₀..r₂, (√(E - Ψ r))⁻¹) ≤ 2 * √(r₂ - r₁) / √a + π / √(2 * a) :=
    hR.trans (by gcongr)
  have hL' : (∫ r in r₁..r₀, (√(E - Ψ r))⁻¹) ≤ 2 * √(r₂ - r₁) / √a + π / √(2 * a) := by
    rw [hL_eq]; exact hL_refl.trans (by gcongr)
  rw [radialWellIntegral_def, ← intervalIntegral.integral_add_adjacent_intervals hintL hintR]
  calc (∫ r in r₁..r₀, (√(E - Ψ r))⁻¹) + ∫ r in r₀..r₂, (√(E - Ψ r))⁻¹
      ≤ (2 * √(r₂ - r₁) / √a + π / √(2 * a)) + (2 * √(r₂ - r₁) / √a + π / √(2 * a)) :=
        add_le_add hL' hR'
    _ = 4 * √(r₂ - r₁) / √a + 2 * π / √(2 * a) := by ring

private lemma secant_le_sub_of_convex {Ψ : ℝ → ℝ} {E a b r : ℝ} (hab : a < b)
    (hconv : ConvexOn ℝ (Icc a b) Ψ) (hEa : Ψ a = E) (hr : r ∈ Icc a b) :
    (E - Ψ b) * (r - a) / (b - a) ≤ E - Ψ r := by
  have hba : 0 < b - a := sub_pos.2 hab
  set t : ℝ := (r - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hr.1) hba.le
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one hba).2 (by linarith [hr.2])
    linarith
  have hcomb : (1 - t) • a + t • b = r := by simp only [smul_eq_mul, t]; field_simp; ring
  have hΨ := hconv.2 (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) ht1 ht0 (by ring)
  rw [hcomb, hEa] at hΨ; simp only [smul_eq_mul] at hΨ
  have hlin : E - ((1 - t) * E + t * Ψ b) = (E - Ψ b) * (r - a) / (b - a) := by simp only [t]; ring
  linarith

private lemma inv_sqrt_sub_le_secant {Ψ : ℝ → ℝ} {E a b : ℝ} (hab : a < b)
    (hconv : ConvexOn ℝ (Icc a b) Ψ) (hEa : Ψ a = E) (hEb : Ψ b < E) :
    ∀ r ∈ Ioo a b, (√(E - Ψ r))⁻¹ ≤ √((b - a) / (E - Ψ b)) * (√(r - a))⁻¹ := by
  intro r hr
  have hsec := secant_le_sub_of_convex hab hconv hEa (Ioo_subset_Icc_self hr)
  have hpos_sec : 0 < (E - Ψ b) * (r - a) / (b - a) :=
    div_pos (mul_pos (sub_pos.2 hEb) (sub_pos.2 hr.1)) (sub_pos.2 hab)
  calc (√(E - Ψ r))⁻¹ ≤ (√((E - Ψ b) * (r - a) / (b - a)))⁻¹ :=
        inv_anti₀ (sqrt_pos.2 hpos_sec) (sqrt_le_sqrt hsec)
    _ = √((b - a) / (E - Ψ b)) * (√(r - a))⁻¹ := by
        rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv (E - Ψ b),
          sqrt_mul (div_nonneg (sub_pos.2 hEb).le (sub_pos.2 hab).le),
          mul_inv, ← sqrt_inv, inv_div]

/-- **Integrability of `(√(E - Ψ r))⁻¹` on a convex potential branch.** If `a < b`, `Ψ` is convex
on `[a, b]`, `Ψ a = E`, and `Ψ b < E`, then `r ↦ (√(E - Ψ r))⁻¹` is interval integrable on
`[a, b]`. -/
theorem intervalIntegrable_inv_sqrt_sub_of_convex {Ψ : ℝ → ℝ} {E a b : ℝ} (hab : a < b)
    (hconv : ConvexOn ℝ (Icc a b) Ψ) (hEa : Ψ a = E) (hEb : Ψ b < E) :
    IntervalIntegrable (fun r ↦ (√(E - Ψ r))⁻¹) volume a b := by
  have hcont_int : ContinuousOn Ψ (Ioo a b) := by
    have hc := hconv.continuousOn_interior; rwa [interior_Icc] at hc
  have hI : Ι a b = Ioc a b := uIoc_of_le hab.le
  have hae : volume.restrict (Ioc a b) = volume.restrict (Ioo a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  refine ((intervalIntegrable_inv_sqrt_sub_left hab).const_mul
    (√((b - a) / (E - Ψ b)))).mono_fun' ?_ ?_
  · rw [hI, hae]
    refine ContinuousOn.aestronglyMeasurable (fun r hr ↦ ?_) measurableSet_Ioo
    have hpos : 0 < E - Ψ r :=
      lt_of_lt_of_le (div_pos (mul_pos (sub_pos.2 hEb) (sub_pos.2 hr.1)) (sub_pos.2 hab))
        (secant_le_sub_of_convex hab hconv hEa (Ioo_subset_Icc_self hr))
    exact ((continuousOn_const.sub hcont_int).sqrt r hr).inv₀ (sqrt_pos.2 hpos).ne'
  · rw [hI, hae]
    refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
    change ‖(√(E - Ψ r))⁻¹‖ ≤ √((b - a) / (E - Ψ b)) * (√(r - a))⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.2 (sqrt_nonneg _))]
    exact inv_sqrt_sub_le_secant hab hconv hEa hEb r hr

/-- **Convex secant upper bound on the potential-well quadrature.** If `a < b` and `Ψ` is convex
on `[a, b]` with `Ψ a = E` and `Ψ b < E`, then
`∫ r in a..b, (√(E - Ψ r))⁻¹ ≤ 2 * (b - a) / √(E - Ψ b)`. -/
theorem intervalIntegral_inv_sqrt_sub_le_of_convex {Ψ : ℝ → ℝ} {E a b : ℝ} (hab : a < b)
    (hconv : ConvexOn ℝ (Icc a b) Ψ) (hEa : Ψ a = E) (hEb : Ψ b < E) :
    (∫ r in a..b, (√(E - Ψ r))⁻¹) ≤ 2 * (b - a) / √(E - Ψ b) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hint := intervalIntegrable_inv_sqrt_sub_of_convex hab hconv hEa hEb
  have hmaj := (intervalIntegrable_inv_sqrt_sub_left hab).const_mul (√((b - a) / (E - Ψ b)))
  have hmono : (∫ r in a..b, (√(E - Ψ r))⁻¹) ≤
      √((b - a) / (E - Ψ b)) * ∫ r in a..b, (√(r - a))⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 hint)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 hmaj)
      measurableSet_Ioo (inv_sqrt_sub_le_secant hab hconv hEa hEb)
  rw [intervalIntegral_inv_sqrt_sub_left hab] at hmono
  calc (∫ r in a..b, (√(E - Ψ r))⁻¹)
      ≤ √((b - a) / (E - Ψ b)) * (2 * √(b - a)) := hmono
    _ = 2 * (√(b - a) * √(b - a)) / √(E - Ψ b) := by rw [sqrt_div hba.le]; ring
    _ = 2 * (b - a) / √(E - Ψ b) := by rw [mul_self_sqrt hba.le]

/-- **Relativistic energy radicand lower comparison.** For `0 < E` and `0 ≤ y < E`,
`1 / √2 * (√(E - y))⁻¹ ≤ √E * (√(E ^ 2 - y ^ 2))⁻¹`. -/
theorem inv_sqrt_sub_le_sqrt_mul_inv_sqrt_sq_sub {E y : ℝ} (hE : 0 < E) (hy₀ : 0 ≤ y)
    (hyE : y < E) :
    1 / √2 * (√(E - y))⁻¹ ≤ √E * (√(E ^ 2 - y ^ 2))⁻¹ := by
  have hsub : 0 < E - y := sub_pos.2 hyE
  have hsq : E ^ 2 - y ^ 2 = (E - y) * (E + y) := by ring
  have hle_rad : E ^ 2 - y ^ 2 ≤ (E - y) * (2 * E) := by
    rw [hsq]; exact mul_le_mul_of_nonneg_left (by linarith) hsub.le
  have hinv := inv_anti₀ (sqrt_pos.2 (by rw [hsq]; positivity)) (sqrt_le_sqrt hle_rad)
  rw [show √((E - y) * (2 * E)) = √2 * √E * √(E - y) by
    rw [sqrt_mul hsub.le, sqrt_mul zero_le_two]; ring] at hinv
  calc 1 / √2 * (√(E - y))⁻¹
      = √E * (√2 * √E * √(E - y))⁻¹ := by
        have : √E ≠ 0 := (sqrt_pos.2 hE).ne'
        have : √2 ≠ 0 := (sqrt_pos.2 two_pos).ne'
        field_simp
    _ ≤ √E * (√(E ^ 2 - y ^ 2))⁻¹ := mul_le_mul_of_nonneg_left hinv (sqrt_nonneg E)

/-- **Relativistic energy radicand upper comparison.** For `0 < E` and `0 ≤ y < E`,
`√E * (√(E ^ 2 - y ^ 2))⁻¹ ≤ (√(E - y))⁻¹`. -/
theorem sqrt_mul_inv_sqrt_sq_sub_le_inv_sqrt_sub {E y : ℝ} (hE : 0 < E) (hy₀ : 0 ≤ y)
    (hyE : y < E) :
    √E * (√(E ^ 2 - y ^ 2))⁻¹ ≤ (√(E - y))⁻¹ := by
  have hsub : 0 < E - y := sub_pos.2 hyE
  have hge_rad : (E - y) * E ≤ E ^ 2 - y ^ 2 := by
    rw [show E ^ 2 - y ^ 2 = (E - y) * (E + y) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hsub.le
  have hinv := inv_anti₀ (sqrt_pos.2 (mul_pos hsub hE)) (sqrt_le_sqrt hge_rad)
  rw [sqrt_mul hsub.le, mul_inv] at hinv
  calc √E * (√(E ^ 2 - y ^ 2))⁻¹
      ≤ √E * ((√(E - y))⁻¹ * (√E)⁻¹) := mul_le_mul_of_nonneg_left hinv (sqrt_nonneg E)
    _ = (√(E - y))⁻¹ := by have : √E ≠ 0 := (sqrt_pos.2 hE).ne'; field_simp

/-- **Harmonic oscillator witness.** For `E > 0`, the potential `Ψ(r) = r ^ 2` between turning
points `-√E` and `√E` has exact potential-well quadrature `π`. -/
theorem radialWellIntegral_sq_neg_sqrt_sqrt {E : ℝ} (hE : 0 < E) :
    radialWellIntegral (fun r ↦ r ^ 2) E (-√E) (√E) = π := by
  have hfac : ∀ r, E - r ^ 2 = (r - -√E) * (√E - r) := fun r ↦ by
    calc E - r ^ 2 = (√E) ^ 2 - r ^ 2 := by rw [sq_sqrt hE.le]
      _ = (r - -√E) * (√E - r) := by ring
  rw [radialWellIntegral_def]
  simp_rw [hfac]
  exact intervalIntegral_inv_sqrt_mul_sub (by linarith [sqrt_pos.2 hE])

end RadialWellBounds

end Real
