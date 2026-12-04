module

public import PaperLib.Analysis.CompletelyMonotone.HausdorffMoment
public import PaperLib.Probability.Moments.StieltjesMoment
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Shifted Square-Root Spectral Kernels and Berg–Durán Moments

This module establishes the Gaussian–Laplace kernel integral, the mixed exponential–linear
Laplace transform identity, the Hausdorff moment representation for shifted square-root spectral
products, and Berg–Durán probability measure realizations on `ℝ≥0`:

1. **Gaussian–Laplace kernel integral**:
   `MeasureTheory.integrableOn_gaussian_laplace_inv_rpow` and
   `MeasureTheory.integral_gaussian_laplace_inv_rpow` proving
   $$\int_0^\infty \exp(-(\alpha t + \beta / t)) \frac{\sqrt{\beta}}{t^{3/2}}\,\mathrm{d}t
     = \sqrt{\pi} \exp(-2\sqrt{\alpha\beta})$$
   for all $\alpha > 0$ and $\beta > 0$ via symmetry $s = \beta / (\alpha t)$ and the Gaussian
   change of variables $u(t) = \sqrt{\alpha t} - \sqrt{\beta / t}$.
2. **Mixed exponential–linear Laplace integral**: `MeasureTheory.linearMixKernel`,
   `MeasureTheory.linearMixKernel_nonneg`, `MeasureTheory.continuous_linearMixKernel`, and
   `MeasureTheory.integral_exp_neg_mul_linearMixKernel_Ioi` evaluating
   $$\int_0^\infty e^{-w r} r \int_0^1 e^{r(\theta a_1 + (1 - \theta) a_2)}\,\mathrm{d}\theta\,
     \mathrm{d}r = \frac{1}{(w - a_1)(w - a_2)}$$
   for all $a_1, a_2 < w$.
3. **Shifted square-root spectral kernel Hausdorff representation**:
   `MeasureTheory.exists_representsHausdorffMoment_inv_sqrt_add_sub_mul_sub` representing
   $$k \mapsto \frac{1}{(\sqrt{k + c} - a_1)(\sqrt{k + c} - a_2)}$$
   as a Hausdorff moment sequence on `unitInterval` whenever $c > 0$ and $a_1, a_2 < \sqrt{c}$.
4. **Berg–Durán probability measure corollaries**:
   `ProbabilityTheory.exists_probMeasure_nnreal_recipFactorialSeq_inv_sqrt_add_sub_mul_sub` and
   `ProbabilityTheory.exists_probMeasure_nnreal_recipFactorialSeq_const_mul_succ` realizing
   the corresponding reciprocal-factorial products as power moments of Borel probability measures
   on `ℝ≥0`.

## Main declarations

- `MeasureTheory.integrableOn_gaussian_laplace_inv_rpow`,
  `MeasureTheory.integral_gaussian_laplace_inv_rpow`.
- `MeasureTheory.linearMixKernel`, `MeasureTheory.linearMixKernel_def`,
  `MeasureTheory.linearMixKernel_zero`, `MeasureTheory.linearMixKernel_self`,
  `MeasureTheory.linearMixKernel_of_ne`, `MeasureTheory.linearMixKernel_nonneg`,
  `MeasureTheory.continuous_linearMixKernel`,
  `MeasureTheory.integral_exp_neg_mul_linearMixKernel_Ioi`.
- `MeasureTheory.exists_representsHausdorffMoment_inv_sqrt_add_sub_mul_sub`.
- `ProbabilityTheory.exists_probMeasure_nnreal_recipFactorialSeq_inv_sqrt_add_sub_mul_sub`,
  `ProbabilityTheory.exists_probMeasure_nnreal_recipFactorialSeq_const_mul_succ`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Gaussian–Laplace kernel integral -/

private lemma rpow_three_halves_eq_mul_sqrt {t : ℝ} (ht : 0 < t) :
    t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
  have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [hsplit, Real.rpow_add ht, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma sqrt_pow_three_eq_rpow {t : ℝ} (ht : 0 < t) :
    Real.sqrt (t ^ 3) = t ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 3, ← Real.rpow_mul ht.le]
  norm_num

private lemma integrableOn_and_integral_gaussian_laplace_inv_rpow
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn
        (fun t : ℝ ↦ Real.exp (-(α * t + β / t)) * (Real.sqrt β / t ^ (3 / 2 : ℝ))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t + β / t)) * (Real.sqrt β / t ^ (3 / 2 : ℝ)) =
        Real.sqrt Real.pi * Real.exp (-2 * Real.sqrt (α * β)) := by
  let f₁ : ℝ → ℝ := fun t ↦ Real.exp (-(α * t + β / t)) * (Real.sqrt α / (2 * Real.sqrt t))
  let f₂ : ℝ → ℝ :=
    fun t ↦ Real.exp (-(α * t + β / t)) * (Real.sqrt β / (2 * t ^ (3 / 2 : ℝ)))
  let u : ℝ → ℝ := fun t ↦ Real.sqrt (α * t) - Real.sqrt (β / t)
  let u' : ℝ → ℝ := fun t ↦ Real.sqrt α / (2 * Real.sqrt t) + Real.sqrt β / (2 * t ^ (3 / 2 : ℝ))
  have hu_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt u (u' t) (Ioi 0) t := by
    intro t (ht : 0 < t)
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (α * x))
        (Real.sqrt α / (2 * Real.sqrt t)) t := by
      have hmul : HasDerivAt (fun x : ℝ ↦ α * x) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      refine ((Real.hasDerivAt_sqrt (mul_pos hα ht).ne').comp t hmul).congr_deriv ?_
      have hsq : Real.sqrt (α * t) = Real.sqrt α * Real.sqrt t := Real.sqrt_mul hα.le t
      have hα_sq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
      have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
      have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      rw [hsq]
      field_simp [hsα, hst]
      rw [hα_sq]
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (β / x))
        (-Real.sqrt β / (2 * t ^ (3 / 2 : ℝ))) t := by
      have hdiv : HasDerivAt (fun x : ℝ ↦ β / x) (-β / t ^ 2) t := by
        refine ((((hasDerivAt_id t).inv ht.ne').const_mul β).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ div_eq_mul_inv β x)).congr_deriv ?_
        dsimp only [id]
        ring
      refine ((Real.hasDerivAt_sqrt (div_pos hβ ht).ne').comp t hdiv).congr_deriv ?_
      have hsq : Real.sqrt (β / t) = Real.sqrt β / Real.sqrt t := Real.sqrt_div hβ.le t
      have hrpow : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := rpow_three_halves_eq_mul_sqrt ht
      have hβ_sq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
      have ht_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
      have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      rw [hsq, hrpow]
      field_simp [hsβ, hst, ht.ne']
      rw [hβ_sq, ht_sq]
      ring
    refine (hd1.sub hd2).congr_deriv ?_ |>.hasDerivWithinAt
    dsimp only [u']
    ring
  have hu_inj : InjOn u (Ioi (0 : ℝ)) := by
    intro t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) heq
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hlt
    · have h1 : Real.sqrt (α * t₁) < Real.sqrt (α * t₂) :=
        Real.sqrt_lt_sqrt (mul_pos hα ht₁).le (mul_lt_mul_of_pos_left hlt hα)
      have h2 : Real.sqrt (β / t₂) < Real.sqrt (β / t₁) :=
        Real.sqrt_lt_sqrt (div_pos hβ ht₂).le (div_lt_div_of_pos_left hβ ht₁ hlt)
      linarith
    · rfl
    · have h1 : Real.sqrt (α * t₂) < Real.sqrt (α * t₁) :=
        Real.sqrt_lt_sqrt (mul_pos hα ht₂).le (mul_lt_mul_of_pos_left hlt hα)
      have h2 : Real.sqrt (β / t₁) < Real.sqrt (β / t₂) :=
        Real.sqrt_lt_sqrt (div_pos hβ ht₁).le (div_lt_div_of_pos_left hβ ht₂ hlt)
      linarith
  have hu_img : u '' Ioi (0 : ℝ) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun y ↦ ?_
    let c : ℝ := Real.sqrt (α * β)
    let s : ℝ := Real.sqrt (y ^ 2 + 4 * c)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos hα hβ)
    have hy_lt_s : |y| < s := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)
    have hys_pos : 0 < y + s := by linarith [neg_le_abs y]
    have hsy_pos : 0 < s - y := by linarith [le_abs_self y]
    let t : ℝ := (y + s) ^ 2 / (4 * α)
    have ht_pos : 0 < t := by positivity
    refine ⟨t, ht_pos, ?_⟩
    have hs_sq : s ^ 2 = y ^ 2 + 4 * c := Real.sq_sqrt (by positivity)
    have hc_sq : c ^ 2 = α * β := Real.sq_sqrt (mul_pos hα hβ).le
    have h1 : Real.sqrt (α * t) = (y + s) / 2 := by
      have hmul : α * t = ((y + s) / 2) ^ 2 := by
        dsimp only [t]
        field_simp [hα.ne']
        ring
      rw [hmul, Real.sqrt_sq (by positivity)]
    have h2 : Real.sqrt (β / t) = (s - y) / 2 := by
      have hdiv : β / t = ((s - y) / 2) ^ 2 := by
        dsimp only [t]
        have hprod : (y + s) * (s - y) = 4 * c := by linarith
        field_simp [hα.ne', hys_pos.ne']
        calc
          β * 4 * α * 2 ^ 2 = 4 * (4 * (α * β)) := by ring
          _ = 4 * (4 * c ^ 2) := by rw [hc_sq]
          _ = (4 * c) ^ 2 := by ring
          _ = ((y + s) * (s - y)) ^ 2 := by rw [hprod]
          _ = (y + s) ^ 2 * (s - y) ^ 2 := by ring
      rw [hdiv, Real.sqrt_sq (by positivity)]
    dsimp only [u]
    linarith
  let G : ℝ → ℝ := fun y ↦ Real.exp (-2 * Real.sqrt (α * β)) * Real.exp (-1 * y ^ 2)
  have hG_int : IntegrableOn G Set.univ :=
    integrableOn_univ.mpr ((integrable_exp_neg_mul_sq zero_lt_one).const_mul _)
  have h_change :
      (IntegrableOn (fun t ↦ |u' t| • G (u t)) (Ioi 0)) ∧
        ∫ t in Ioi (0 : ℝ), |u' t| • G (u t) = ∫ y in Set.univ, G y := by
    refine ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioi hu_deriv hu_inj G).mp (hu_img ▸ hG_int), ?_⟩
    rw [← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hu_deriv hu_inj G, hu_img]
  have h_congr : EqOn (fun t ↦ |u' t| • G (u t)) (fun t ↦ f₁ t + f₂ t) (Ioi 0) := by
    intro t (ht : 0 < t)
    have hu'_pos : 0 < u' t := by dsimp only [u']; positivity
    have hu_sq : u t ^ 2 = α * t - 2 * Real.sqrt (α * β) + β / t := by
      dsimp only [u]
      have hsq1 : Real.sqrt (α * t) ^ 2 = α * t := Real.sq_sqrt (mul_pos hα ht).le
      have hsq2 : Real.sqrt (β / t) ^ 2 = β / t := Real.sq_sqrt (div_pos hβ ht).le
      have hmul : Real.sqrt (α * t) * Real.sqrt (β / t) = Real.sqrt (α * β) := by
        rw [← Real.sqrt_mul (mul_pos hα ht).le]
        congr 1
        field_simp [ht.ne']
      linear_combination hsq1 + hsq2 - 2 * hmul
    dsimp only
    rw [smul_eq_mul, abs_of_pos hu'_pos]
    dsimp only [G, f₁, f₂, u']
    have hexp : Real.exp (-2 * Real.sqrt (α * β)) * Real.exp (-1 * u t ^ 2) =
        Real.exp (-(α * t + β / t)) := by
      rw [← Real.exp_add, hu_sq]
      congr 1
      ring
    rw [mul_comm (u' t), hexp]
    ring
  have hsum_int : IntegrableOn (fun t ↦ f₁ t + f₂ t) (Ioi 0) :=
    h_change.1.congr_fun h_congr measurableSet_Ioi
  have hsum_val : ∫ t in Ioi (0 : ℝ), (f₁ t + f₂ t) =
      Real.sqrt Real.pi * Real.exp (-2 * Real.sqrt (α * β)) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi h_congr, h_change.2, Measure.restrict_univ]
    dsimp only [G]
    rw [integral_const_mul, integral_gaussian (1 : ℝ), div_one, mul_comm]
  have hf₁_int : IntegrableOn f₁ (Ioi 0) := by
    refine hsum_int.mono' (by fun_prop : Measurable f₁).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hf1_nn : 0 ≤ f₁ t := by dsimp only [f₁]; positivity
    have hf2_nn : 0 ≤ f₂ t := by dsimp only [f₂]; positivity
    rw [Real.norm_of_nonneg hf1_nn]
    linarith
  have hf₂_int : IntegrableOn f₂ (Ioi 0) := by
    refine hsum_int.mono' (by fun_prop : Measurable f₂).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hf1_nn : 0 ≤ f₁ t := by dsimp only [f₁]; positivity
    have hf2_nn : 0 ≤ f₂ t := by dsimp only [f₂]; positivity
    rw [Real.norm_of_nonneg hf2_nn]
    linarith
  have h_symm : ∫ s in Ioi (0 : ℝ), f₁ s = ∫ t in Ioi (0 : ℝ), f₂ t := by
    let φ : ℝ → ℝ := fun t ↦ β / (α * t)
    have hφ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-β / (α * t ^ 2)) (Ioi 0) t := by
      intro t (ht : 0 < t)
      have hd : HasDerivAt (fun x : ℝ ↦ β / (α * x)) (-β / (α * t ^ 2)) t := by
        refine ((hasDerivAt_const t β).div ((hasDerivAt_id t).const_mul α)
          (mul_pos hα ht).ne').congr_deriv ?_
        dsimp only [id]
        field_simp [hα.ne', ht.ne']
        ring
      exact hd.hasDerivWithinAt
    have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := by
      intro t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) heq
      dsimp only [φ] at heq
      field_simp [hα.ne', hβ.ne', ht₁.ne', ht₂.ne'] at heq
      exact heq.symm
    have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext s
      refine ⟨?_, fun (hs : 0 < s) ↦ ⟨β / (α * s), mem_Ioi.mpr (by positivity), ?_⟩⟩
      · rintro ⟨t, ht : 0 < t, rfl⟩
        exact div_pos hβ (mul_pos hα ht)
      · dsimp only [φ]
        field_simp [hα.ne', hβ.ne', hs.ne']
    conv_lhs =>
      rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj f₁]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have habs : |-β / (α * t ^ 2)| = β / (α * t ^ 2) := by
      rw [abs_div, abs_neg, abs_of_pos hβ, abs_of_pos (mul_pos hα (sq_pos_of_pos ht))]
    rw [smul_eq_mul, habs]
    dsimp only [f₁, f₂, φ]
    have hexp : α * (β / (α * t)) + β / (β / (α * t)) = α * t + β / t := by
      field_simp [hα.ne', hβ.ne', ht.ne']
      ring
    have hsq : Real.sqrt (β / (α * t)) = Real.sqrt β / (Real.sqrt α * Real.sqrt t) := by
      rw [Real.sqrt_div hβ.le, Real.sqrt_mul hα.le]
    have hα_sq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
    have hrpow : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := rpow_three_halves_eq_mul_sqrt ht
    have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    rw [hexp, hsq, hrpow]
    field_simp [hα.ne', hβ.ne', ht.ne', hsα, hsβ, hst]
    rw [hα_sq, Real.sq_sqrt ht.le, Real.sq_sqrt hβ.le]
    ring
  have htwice : (fun t : ℝ ↦ Real.exp (-(α * t + β / t)) * (Real.sqrt β / t ^ (3 / 2 : ℝ))) =
      fun t : ℝ ↦ 2 * f₂ t := by
    ext t
    dsimp only [f₂]
    ring
  rw [htwice]
  refine ⟨hf₂_int.const_mul 2, ?_⟩
  rw [integral_const_mul, two_mul]
  have hadd := integral_add hf₁_int hf₂_int
  rw [← h_symm]
  linarith [hadd, hsum_val]

/-- **Gaussian–Laplace kernel integrability**: for $\alpha > 0$ and $\beta > 0$,
$t \mapsto \exp(-(\alpha t + \beta / t)) \sqrt{\beta} / t^{3/2}$ is Lebesgue integrable on
$(0, \infty)$. -/
theorem integrableOn_gaussian_laplace_inv_rpow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(α * t + β / t)) * (Real.sqrt β / t ^ (3 / 2 : ℝ))) (Ioi 0) :=
  (integrableOn_and_integral_gaussian_laplace_inv_rpow hα hβ).1

/-- **Gaussian–Laplace kernel integral**: for $\alpha > 0$ and $\beta > 0$,
$$\int_{t \in \mathrm{Ioi}\,0} \exp(-(\alpha t + \beta / t)) \cdot
  (\sqrt{\beta} / t^{3/2})\,\mathrm{d}t = \sqrt{\pi} \exp(-2\sqrt{\alpha\beta}).$$ -/
theorem integral_gaussian_laplace_inv_rpow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t + β / t)) * (Real.sqrt β / t ^ (3 / 2 : ℝ)) =
      Real.sqrt Real.pi * Real.exp (-2 * Real.sqrt (α * β)) :=
  (integrableOn_and_integral_gaussian_laplace_inv_rpow hα hβ).2

/-! ### 2. Mixed exponential–linear Laplace integral -/

/-- Mixed exponential–linear kernel
`r * ∫ θ in (0 : ℝ)..1, Real.exp (r * (θ * a₁ + (1 - θ) * a₂))`. -/
def linearMixKernel (a₁ a₂ r : ℝ) : ℝ :=
  r * ∫ θ in (0 : ℝ)..1, Real.exp (r * (θ * a₁ + (1 - θ) * a₂))

/-- Definitional unfolding of `linearMixKernel`. -/
lemma linearMixKernel_def (a₁ a₂ r : ℝ) :
    linearMixKernel a₁ a₂ r =
      r * ∫ θ in (0 : ℝ)..1, Real.exp (r * (θ * a₁ + (1 - θ) * a₂)) :=
  rfl

/-- At $r = 0$, `linearMixKernel a₁ a₂ 0 = 0`. -/
@[simp, grind =]
theorem linearMixKernel_zero (a₁ a₂ : ℝ) : linearMixKernel a₁ a₂ 0 = 0 := by
  simp [linearMixKernel]

/-- Diagonal evaluation of `linearMixKernel`: when $a_1 = a_2 = a$,
`linearMixKernel a a r = r * Real.exp (a * r)`. -/
theorem linearMixKernel_self (a r : ℝ) :
    linearMixKernel a a r = r * Real.exp (a * r) := by
  rw [linearMixKernel_def]
  have hcongr : EqOn (fun θ : ℝ ↦ Real.exp (r * (θ * a + (1 - θ) * a)))
      (fun _ : ℝ ↦ Real.exp (a * r)) (Set.uIcc 0 1) := by
    intro θ _
    dsimp only
    rw [show r * (θ * a + (1 - θ) * a) = a * r by ring]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero, one_smul]

/-- Off-diagonal evaluation of `linearMixKernel`: when $a_1 \ne a_2$,
`linearMixKernel a₁ a₂ r = (Real.exp (a₁ * r) - Real.exp (a₂ * r)) / (a₁ - a₂)`. -/
theorem linearMixKernel_of_ne {a₁ a₂ : ℝ} (hne : a₁ ≠ a₂) (r : ℝ) :
    linearMixKernel a₁ a₂ r = (Real.exp (a₁ * r) - Real.exp (a₂ * r)) / (a₁ - a₂) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [linearMixKernel_zero]
  · rw [linearMixKernel_def]
    have hden : r * (a₁ - a₂) ≠ 0 := mul_ne_zero hr (sub_ne_zero.mpr hne)
    let F : ℝ → ℝ := fun θ ↦ Real.exp (r * (θ * a₁ + (1 - θ) * a₂)) / (r * (a₁ - a₂))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.exp (r * (θ * a₁ + (1 - θ) * a₂))) θ := by
      intro θ _
      have hlin : HasDerivAt (fun x : ℝ ↦ r * (x * a₁ + (1 - x) * a₂)) (r * (a₁ - a₂)) θ := by
        have h1 : HasDerivAt (fun x : ℝ ↦ x * a₁ + (1 - x) * a₂) (a₁ - a₂) θ := by
          refine (((hasDerivAt_id θ).mul_const a₁).fun_add
            (((hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id θ)).mul_const a₂)).congr_deriv ?_
          ring
        exact h1.const_mul r
      exact (hlin.exp.div_const (r * (a₁ - a₂))).congr_deriv (by field_simp [hden])
    have hint : IntervalIntegrable
        (fun θ : ℝ ↦ Real.exp (r * (θ * a₁ + (1 - θ) * a₂))) volume 0 1 :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        Real.exp (r * (θ * a₁ + (1 - θ) * a₂))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    field_simp [hr, sub_ne_zero.mpr hne]
    ring_nf

/-- For `0 ≤ r`, `0 ≤ linearMixKernel a₁ a₂ r`. -/
theorem linearMixKernel_nonneg (a₁ a₂ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ linearMixKernel a₁ a₂ r :=
  mul_nonneg hr (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ (Real.exp_pos _).le)

/-- Continuity of `linearMixKernel a₁ a₂` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_linearMixKernel (a₁ a₂ : ℝ) : Continuous (linearMixKernel a₁ a₂) := by
  by_cases h : a₁ = a₂
  · subst h
    have heq : linearMixKernel a₁ a₁ = fun r : ℝ ↦ r * Real.exp (a₁ * r) := by
      ext r
      exact linearMixKernel_self a₁ r
    rw [heq]
    fun_prop
  · have heq : linearMixKernel a₁ a₂ =
        fun r : ℝ ↦ (Real.exp (a₁ * r) - Real.exp (a₂ * r)) / (a₁ - a₂) := by
      ext r
      exact linearMixKernel_of_ne h r
    rw [heq]
    fun_prop

private lemma integrableOn_and_integral_exp_neg_mul_linearMixKernel_Ioi
    {a₁ a₂ w : ℝ} (ha₁ : a₁ < w) (ha₂ : a₂ < w) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-w * r) * linearMixKernel a₁ a₂ r) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), Real.exp (-w * r) * linearMixKernel a₁ a₂ r =
        ((w - a₁) * (w - a₂))⁻¹ := by
  by_cases h : a₁ = a₂
  · subst h
    let u : ℝ := w - a₁
    have hu : 0 < u := sub_pos.mpr ha₁
    have hfun : (fun r : ℝ ↦ Real.exp (-w * r) * linearMixKernel a₁ a₁ r) =
        fun r : ℝ ↦ r * Real.exp (-u * r) := by
      ext r
      rw [linearMixKernel_self, mul_comm r (Real.exp (a₁ * r)), ← mul_assoc, ← Real.exp_add]
      have hexp : -w * r + a₁ * r = -u * r := by dsimp only [u]; ring
      rw [hexp, mul_comm]
    rw [hfun]
    let F : ℝ → ℝ := fun r ↦ -(u⁻¹ * r + (u ^ 2)⁻¹) * Real.exp (-u * r)
    have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F (r * Real.exp (-u * r)) r := by
      intro r _
      have hd1 : HasDerivAt (fun x : ℝ ↦ -(u⁻¹ * x + (u ^ 2)⁻¹)) (-u⁻¹) r :=
        ((((hasDerivAt_id r).const_mul u⁻¹).add_const (u ^ 2)⁻¹).fun_neg).congr_deriv (by simp)
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-u * x)) (-u * Real.exp (-u * r)) r := by
        simpa [mul_comm] using ((hasDerivAt_id r).const_mul (-u)).exp
      refine (hd1.mul hd2).congr_deriv ?_
      field_simp [hu.ne']
      ring
    have hnonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r * Real.exp (-u * r) :=
      fun r (hr : 0 < r) ↦ mul_nonneg hr.le (Real.exp_pos _).le
    have htend : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ r ^ (1 : ℝ) * Real.exp (-u * r)) atTop (𝓝 0) :=
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 u hu
      have h0 : Tendsto (fun r : ℝ ↦ r ^ (0 : ℝ) * Real.exp (-u * r)) atTop (𝓝 0) :=
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 u hu
      have hcomb : Tendsto
          (fun r : ℝ ↦ -u⁻¹ * (r ^ (1 : ℝ) * Real.exp (-u * r)) -
            (u ^ 2)⁻¹ * (r ^ (0 : ℝ) * Real.exp (-u * r)))
          atTop (𝓝 (-u⁻¹ * 0 - (u ^ 2)⁻¹ * 0)) :=
        (h1.const_mul (-u⁻¹)).sub (h0.const_mul (u ^ 2)⁻¹)
      rw [mul_zero, mul_zero, sub_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r (hr : 0 < r)
      dsimp only [F]
      rw [Real.rpow_one, Real.rpow_zero, one_mul]
      ring
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
    have hF0 : F 0 = -(u ^ 2)⁻¹ := by simp [F]
    rw [hF0, zero_sub, neg_neg]
    dsimp only [u]
    ring
  · let d : ℝ := (a₁ - a₂)⁻¹
    have hfun : (fun r : ℝ ↦ Real.exp (-w * r) * linearMixKernel a₁ a₂ r) =
        fun r : ℝ ↦ d * Real.exp ((a₁ - w) * r) - d * Real.exp ((a₂ - w) * r) := by
      ext r
      rw [linearMixKernel_of_ne h]
      have h1 : Real.exp (-w * r) * Real.exp (a₁ * r) = Real.exp ((a₁ - w) * r) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h2 : Real.exp (-w * r) * Real.exp (a₂ * r) = Real.exp ((a₂ - w) * r) := by
        rw [← Real.exp_add]
        congr 1
        ring
      dsimp only [d]
      rw [mul_div_assoc', mul_sub, h1, h2]
      ring
    rw [hfun]
    have hi1 : IntegrableOn (fun r : ℝ ↦ Real.exp ((a₁ - w) * r)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (sub_neg.mpr ha₁) 0
    have hi2 : IntegrableOn (fun r : ℝ ↦ Real.exp ((a₂ - w) * r)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (sub_neg.mpr ha₂) 0
    refine ⟨(hi1.const_mul d).sub (hi2.const_mul d), ?_⟩
    rw [integral_sub (hi1.const_mul d) (hi2.const_mul d), integral_const_mul, integral_const_mul,
      integral_exp_mul_Ioi (sub_neg.mpr ha₁) 0, integral_exp_mul_Ioi (sub_neg.mpr ha₂) 0]
    simp only [mul_zero, Real.exp_zero]
    have hd_ne : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr h
    have hw1_ne : w - a₁ ≠ 0 := (sub_pos.mpr ha₁).ne'
    have hw2_ne : w - a₂ ≠ 0 := (sub_pos.mpr ha₂).ne'
    have ha1w_ne : a₁ - w ≠ 0 := (sub_neg.mpr ha₁).ne
    have ha2w_ne : a₂ - w ≠ 0 := (sub_neg.mpr ha₂).ne
    dsimp only [d]
    field_simp [hd_ne, hw1_ne, hw2_ne, ha1w_ne, ha2w_ne]
    ring

/-- **Mixed exponential–linear Laplace integral**: for any $a_1, a_2, w \in \mathbb{R}$ with
$a_1 < w$ and $a_2 < w$,
$$\int_{r \in \mathrm{Ioi}\,0} e^{-w r}\,\mathrm{linearMixKernel}(a_1, a_2, r)\,\mathrm{d}r
  = \frac{1}{(w - a_1)(w - a_2)}.$$ -/
theorem integral_exp_neg_mul_linearMixKernel_Ioi {a₁ a₂ w : ℝ} (ha₁ : a₁ < w) (ha₂ : a₂ < w) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-w * r) * linearMixKernel a₁ a₂ r =
      ((w - a₁) * (w - a₂))⁻¹ :=
  (integrableOn_and_integral_exp_neg_mul_linearMixKernel_Ioi ha₁ ha₂).2

/-! ### 3. Shifted square-root spectral kernel Hausdorff representation -/

/-- **Shifted square-root spectral kernel Hausdorff representation**: for any $c > 0$ and
$a_1, a_2 < \sqrt{c}$, the sequence
$$k \mapsto \frac{1}{(\sqrt{k + c} - a_1)(\sqrt{k + c} - a_2)}$$
is represented as a Hausdorff moment sequence on `unitInterval`. -/
theorem exists_representsHausdorffMoment_inv_sqrt_add_sub_mul_sub
    {c a₁ a₂ : ℝ} (hc : 0 < c) (ha₁ : a₁ < Real.sqrt c) (ha₂ : a₂ < Real.sqrt c) :
    ∃ ν : Measure unitInterval,
      TauCeti.RepresentsHausdorffMoment ν
        (fun k : ℕ ↦
          ((Real.sqrt ((k : ℝ) + c) - a₁) * (Real.sqrt ((k : ℝ) + c) - a₂))⁻¹) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let kernel : ℝ → ℝ → ℝ := fun t r ↦
    Real.exp (-c * t) * (r / (2 * Real.sqrt (Real.pi * t ^ 3)) * Real.exp (-r ^ 2 / (4 * t))) *
      linearMixKernel a₁ a₂ r
  have hkernel_nonneg : ∀ t r : ℝ, 0 ≤ kernel t r := by
    intro t r
    dsimp only [kernel]
    have hmix_sq : 0 ≤ r * linearMixKernel a₁ a₂ r := by
      rw [linearMixKernel_def, ← mul_assoc, ← sq]
      exact mul_nonneg (sq_nonneg r)
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ (Real.exp_pos _).le)
    have hrew : Real.exp (-c * t) *
        (r / (2 * Real.sqrt (Real.pi * t ^ 3)) * Real.exp (-r ^ 2 / (4 * t))) *
        linearMixKernel a₁ a₂ r =
        Real.exp (-c * t) *
          ((r * linearMixKernel a₁ a₂ r) / (2 * Real.sqrt (Real.pi * t ^ 3)) *
            Real.exp (-r ^ 2 / (4 * t))) := by
      ring
    rw [hrew]
    positivity
  have hkernel_meas : Measurable (Function.uncurry kernel) := by
    dsimp only [Function.uncurry, kernel]
    fun_prop
  let F : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ r, ENNReal.ofReal (kernel t r) ∂μ₀
  have hF_meas : Measurable F :=
    Measurable.lintegral_prod_right
      (ENNReal.measurable_ofReal.comp hkernel_meas :
        Measurable (Function.uncurry fun t r ↦ ENNReal.ofReal (kernel t r)))
  have hF_mom : ∀ k : ℕ,
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(k : ℝ) * t)) * F t ∂μ₀ =
        ENNReal.ofReal
          (((Real.sqrt ((k : ℝ) + c) - a₁) * (Real.sqrt ((k : ℝ) + c) - a₂))⁻¹) := by
    intro k
    have hswap : ∫⁻ t, ENNReal.ofReal (Real.exp (-(k : ℝ) * t)) * F t ∂μ₀ =
        ∫⁻ r, ∫⁻ t, ENNReal.ofReal (Real.exp (-(k : ℝ) * t) * kernel t r) ∂μ₀ ∂μ₀ := by
      have h1 : (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(k : ℝ) * t)) * F t) =
          fun t : ℝ ↦ ∫⁻ r, ENNReal.ofReal (Real.exp (-(k : ℝ) * t) * kernel t r) ∂μ₀ := by
        ext t
        dsimp only [F]
        have hmeas_t : Measurable (fun r : ℝ ↦ ENNReal.ofReal (kernel t r)) :=
          ENNReal.measurable_ofReal.comp hkernel_meas.of_uncurry_left
        rw [← lintegral_const_mul _ hmeas_t]
        refine lintegral_congr fun r ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [h1]
      refine lintegral_lintegral_swap ?_
      refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
      exact ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ Real.exp (-(k : ℝ) * p.1)).mul
        hkernel_meas)
    rw [hswap]
    have hα : 0 < (k : ℝ) + c := by positivity
    let w : ℝ := Real.sqrt ((k : ℝ) + c)
    have hc_le : c ≤ (k : ℝ) + c := le_add_of_nonneg_left (Nat.cast_nonneg k)
    have ha₁_w : a₁ < w := lt_of_lt_of_le ha₁ (Real.sqrt_le_sqrt hc_le)
    have ha₂_w : a₂ < w := lt_of_lt_of_le ha₂ (Real.sqrt_le_sqrt hc_le)
    have hinner : ∀ r ∈ Ioi (0 : ℝ),
        (∫⁻ t, ENNReal.ofReal (Real.exp (-(k : ℝ) * t) * kernel t r) ∂μ₀) =
          ENNReal.ofReal (Real.exp (-w * r) * linearMixKernel a₁ a₂ r) := by
      intro r (hr : 0 < r)
      have hβ : 0 < r ^ 2 / 4 := by positivity
      let C_r : ℝ := linearMixKernel a₁ a₂ r * (Real.sqrt Real.pi)⁻¹
      have hCr_nn : 0 ≤ C_r :=
        mul_nonneg (linearMixKernel_nonneg a₁ a₂ hr.le) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      let h_t : ℝ → ℝ := fun t ↦
        Real.exp (-(((k : ℝ) + c) * t + (r ^ 2 / 4) / t)) *
          (Real.sqrt (r ^ 2 / 4) / t ^ (3 / 2 : ℝ))
      have h_eq : ∀ t ∈ Ioi (0 : ℝ),
          Real.exp (-(k : ℝ) * t) * kernel t r = C_r * h_t t := by
        intro t (ht : 0 < t)
        dsimp only [kernel, C_r, h_t]
        have hsqrt_r : Real.sqrt (r ^ 2 / 4) = r / 2 := by
          rw [show r ^ 2 / 4 = (r / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        have hsqrt_pi_t : Real.sqrt (Real.pi * t ^ 3) = Real.sqrt Real.pi * t ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_mul Real.pi_pos.le, sqrt_pow_three_eq_rpow ht]
        have hexp_t : Real.exp (-(k : ℝ) * t) * Real.exp (-c * t) * Real.exp (-r ^ 2 / (4 * t)) =
            Real.exp (-(((k : ℝ) + c) * t + (r ^ 2 / 4) / t)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have ht_ne : t ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
        rw [hsqrt_r, hsqrt_pi_t]
        calc
          Real.exp (-(k : ℝ) * t) *
              (Real.exp (-c * t) * (r / (2 * (Real.sqrt Real.pi * t ^ (3 / 2 : ℝ))) *
                Real.exp (-r ^ 2 / (4 * t))) * linearMixKernel a₁ a₂ r)
              = linearMixKernel a₁ a₂ r *
                  ((Real.exp (-(k : ℝ) * t) * Real.exp (-c * t) * Real.exp (-r ^ 2 / (4 * t))) *
                    (r / (2 * (Real.sqrt Real.pi * t ^ (3 / 2 : ℝ))))) := by ring
          _ = linearMixKernel a₁ a₂ r *
                  (Real.exp (-(((k : ℝ) + c) * t + (r ^ 2 / 4) / t)) *
                    (r / (2 * (Real.sqrt Real.pi * t ^ (3 / 2 : ℝ))))) := by rw [hexp_t]
          _ = linearMixKernel a₁ a₂ r * (Real.sqrt Real.pi)⁻¹ *
                  (Real.exp (-(((k : ℝ) + c) * t + (r ^ 2 / 4) / t)) *
                    (r / 2 / t ^ (3 / 2 : ℝ))) := by
                field_simp [hpi_ne, ht_ne]
      have hcongr_t :
          (∫⁻ t, ENNReal.ofReal (Real.exp (-(k : ℝ) * t) * kernel t r) ∂μ₀) =
            ∫⁻ t, ENNReal.ofReal (C_r * h_t t) ∂μ₀ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [h_eq t ht]
      rw [hcongr_t]
      have hmul_t : (fun t : ℝ ↦ ENNReal.ofReal (C_r * h_t t)) =
          fun t : ℝ ↦ ENNReal.ofReal C_r * ENNReal.ofReal (h_t t) := by
        ext t
        exact ENNReal.ofReal_mul hCr_nn
      have hmeas_ht : Measurable (fun t : ℝ ↦ ENNReal.ofReal (h_t t)) :=
        ENNReal.measurable_ofReal.comp (by fun_prop)
      rw [hmul_t, lintegral_const_mul _ hmeas_ht]
      have hht_nn : 0 ≤ᵐ[μ₀] h_t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        dsimp only [h_t]
        positivity
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_gaussian_laplace_inv_rpow hα hβ) hht_nn,
        integral_gaussian_laplace_inv_rpow hα hβ, ← ENNReal.ofReal_mul hCr_nn]
      congr 1
      have h2sqrt : 2 * Real.sqrt (((k : ℝ) + c) * (r ^ 2 / 4)) = w * r := by
        rw [Real.sqrt_mul hα.le, show r ^ 2 / 4 = (r / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        dsimp only [w]
        ring
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      dsimp only [C_r]
      rw [show (-2 : ℝ) * Real.sqrt (((k : ℝ) + c) * (r ^ 2 / 4)) =
        -(2 * Real.sqrt (((k : ℝ) + c) * (r ^ 2 / 4))) by ring, h2sqrt]
      field_simp [hpi_ne]
    have hcongr_r :
        (∫⁻ r, ∫⁻ t, ENNReal.ofReal (Real.exp (-(k : ℝ) * t) * kernel t r) ∂μ₀ ∂μ₀) =
          ∫⁻ r, ENNReal.ofReal (Real.exp (-w * r) * linearMixKernel a₁ a₂ r) ∂μ₀ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hinner r hr
    rw [hcongr_r]
    have hr_nn : 0 ≤ᵐ[μ₀] fun r : ℝ ↦ Real.exp (-w * r) * linearMixKernel a₁ a₂ r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      exact mul_nonneg (Real.exp_pos _).le (linearMixKernel_nonneg a₁ a₂ hr.le)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_and_integral_exp_neg_mul_linearMixKernel_Ioi ha₁_w ha₂_w).1 hr_nn,
      integral_exp_neg_mul_linearMixKernel_Ioi ha₁_w ha₂_w]
  let g : ℝ → ℝ := fun t ↦ if 0 < t then ∫ r, kernel t r ∂μ₀ else 0
  have hg_meas : Measurable g :=
    (hkernel_meas.stronglyMeasurable.integral_prod_right.measurable).ite
      measurableSet_Ioi measurable_const
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := by
    intro t
    dsimp only [g]
    split_ifs
    · exact integral_nonneg fun r ↦ hkernel_nonneg t r
    · exact le_rfl
  have hF_ae_lt : ∀ᵐ t ∂μ₀, F t < ⊤ := by
    have h0 := hF_mom 0
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h0
    refine ae_lt_top hF_meas ?_
    rw [h0]
    exact ENNReal.ofReal_ne_top
  have hg_mom : ∀ k : ℕ,
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(k : ℝ) * t) * g t) ∂μ₀ =
        ENNReal.ofReal
          (((Real.sqrt ((k : ℝ) + c) - a₁) * (Real.sqrt ((k : ℝ) + c) - a₂))⁻¹) := by
    intro k
    rw [← hF_mom k]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hF_ae_lt] with t (ht : 0 < t) hFt
    have hgt : g t = ∫ r, kernel t r ∂μ₀ := by
      dsimp only [g]
      split_ifs
      rfl
    have hker_nn : 0 ≤ᵐ[μ₀] kernel t := ae_of_all _ fun r ↦ hkernel_nonneg t r
    have hker_aesm : AEStronglyMeasurable (kernel t) μ₀ :=
      (hkernel_meas.of_uncurry_left).aestronglyMeasurable
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hgt,
      integral_eq_lintegral_of_nonneg_ae hker_nn hker_aesm, ENNReal.ofReal_toReal hFt.ne]
  let ρ₀ : Measure ℝ := μ₀.withDensity (fun t ↦ ENNReal.ofReal (g t))
  have hρ₀_fin : IsFiniteMeasure ρ₀ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h0 := hg_mom 0
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, one_mul] at h0
    rw [h0]
    exact ENNReal.ofReal_lt_top
  let φ : ℝ → unitInterval := fun t ↦ Set.projIcc 0 1 zero_le_one (Real.exp (-t))
  have hφ_cont : Continuous φ :=
    continuous_projIcc.comp (Real.continuous_exp.comp continuous_neg)
  refine ⟨ρ₀.map φ, ?_⟩
  rw [TauCeti.representsHausdorffMoment_iff]
  refine ⟨inferInstance, fun k ↦ ?_⟩
  rw [integral_map hφ_cont.measurable.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr_k :
      (fun t : ℝ ↦ (ENNReal.ofReal (g t)).toReal • (φ t : ℝ) ^ k) =ᵐ[μ₀]
        fun t : ℝ ↦ Real.exp (-(k : ℝ) * t) * g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hmem : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos (-t)).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)⟩
    have hφ_eq : (φ t : ℝ) = Real.exp (-t) := by
      dsimp only [φ]
      rw [Set.projIcc_of_mem zero_le_one hmem]
    have hexp : Real.exp (-t) ^ k = Real.exp (-(k : ℝ) * t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hg_nonneg t), hφ_eq, hexp, mul_comm]
  rw [integral_congr_ae hcongr_k]
  have hnn_k : 0 ≤ᵐ[μ₀] fun t : ℝ ↦ Real.exp (-(k : ℝ) * t) * g t :=
    ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le (hg_nonneg t)
  have haesm_k : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-(k : ℝ) * t) * g t) μ₀ :=
    ((by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-(k : ℝ) * t)).mul
      hg_meas).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn_k haesm_k, hg_mom k]
  have hc_le : c ≤ (k : ℝ) + c := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hsub1 : 0 < Real.sqrt ((k : ℝ) + c) - a₁ :=
    sub_pos.mpr (lt_of_lt_of_le ha₁ (Real.sqrt_le_sqrt hc_le))
  have hsub2 : 0 < Real.sqrt ((k : ℝ) + c) - a₂ :=
    sub_pos.mpr (lt_of_lt_of_le ha₂ (Real.sqrt_le_sqrt hc_le))
  exact ENNReal.toReal_ofReal (inv_nonneg.mpr (mul_pos hsub1 hsub2).le)

end MeasureTheory

/-! ### 4. Berg–Durán probability measure corollaries -/

namespace ProbabilityTheory

private lemma exists_probMeasure_nnreal_recipFactorialSeq_const_mul_of_inv
    {ν₀ : Measure unitInterval} {d : ℕ → ℝ}
    (hν₀ : TauCeti.RepresentsHausdorffMoment ν₀ (fun k : ℕ ↦ (d k)⁻¹))
    (hd_pos : ∀ k : ℕ, 0 < d k) {ω : ℝ} (hω : 0 < ω) :
    ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧
      ∀ n : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) ρ ∧
        ∫ x : ℝ≥0, (x : ℝ) ^ n ∂ρ = ∏ k ∈ Finset.range n, ω * d k := by
  have hfin_ν₀ : IsFiniteMeasure ν₀ := hν₀.isFiniteMeasure
  let c₀ : ℝ≥0 := ⟨ω⁻¹, inv_nonneg.mpr hω.le⟩
  have hν := hν₀.smul c₀
  have hfin_ν : IsFiniteMeasure ((c₀ : ℝ≥0∞) • ν₀) := hν.isFiniteMeasure
  have hb_pos : ∀ k : ℕ, 0 < ∫ t : unitInterval, (t : ℝ) ^ k ∂((c₀ : ℝ≥0∞) • ν₀) := by
    intro k
    rw [hν.integral_pow_eq k]
    exact mul_pos (inv_pos.mpr hω) (inv_pos.mpr (hd_pos k))
  obtain ⟨ρ, hprob, hmom⟩ := exists_probMeasure_nnreal_recipFactorialSeq ((c₀ : ℝ≥0∞) • ν₀) hb_pos
  refine ⟨ρ, hprob, fun n ↦ ⟨(hmom n).1, ?_⟩⟩
  rw [(hmom n).2]
  have hprod : (∏ k ∈ Finset.range n, ∫ t : unitInterval, (t : ℝ) ^ k ∂((c₀ : ℝ≥0∞) • ν₀)) =
      (∏ k ∈ Finset.range n, ω * d k)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [hν.integral_pow_eq k]
    change ω⁻¹ * (d k)⁻¹ = (ω * d k)⁻¹
    rw [mul_inv, mul_comm]
  rw [hprod, inv_inv]

/-- **Berg–Durán realization for shifted square-root spectral products**: for any
$\omega > 0$, $c > 0$, and $a_1, a_2 < \sqrt{c}$, there exists a Borel probability measure $\rho$
on `ℝ≥0` whose $n$-th power moment equals
$$\prod_{k=0}^{n-1} \omega (\sqrt{k + c} - a_1)(\sqrt{k + c} - a_2)$$
for every $n \in \mathbb{N}$. -/
theorem exists_probMeasure_nnreal_recipFactorialSeq_inv_sqrt_add_sub_mul_sub
    {ω c a₁ a₂ : ℝ} (hω : 0 < ω) (hc : 0 < c)
    (ha₁ : a₁ < Real.sqrt c) (ha₂ : a₂ < Real.sqrt c) :
    ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧
      ∀ n : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) ρ ∧
        ∫ x : ℝ≥0, (x : ℝ) ^ n ∂ρ =
          ∏ k ∈ Finset.range n,
            ω * ((Real.sqrt ((k : ℝ) + c) - a₁) * (Real.sqrt ((k : ℝ) + c) - a₂)) := by
  obtain ⟨ν₀, hν₀⟩ := exists_representsHausdorffMoment_inv_sqrt_add_sub_mul_sub hc ha₁ ha₂
  refine exists_probMeasure_nnreal_recipFactorialSeq_const_mul_of_inv hν₀ (fun k ↦ ?_) hω
  have hc_le : c ≤ (k : ℝ) + c := le_add_of_nonneg_left (Nat.cast_nonneg k)
  exact mul_pos
    (sub_pos.mpr (lt_of_lt_of_le ha₁ (Real.sqrt_le_sqrt hc_le)))
    (sub_pos.mpr (lt_of_lt_of_le ha₂ (Real.sqrt_le_sqrt hc_le)))

/-- **Berg–Durán realization for scaled shifted factorials**: for any $\omega > 0$, there exists a
Borel probability measure $\rho$ on `ℝ≥0` whose $n$-th power moment equals
$\prod_{k=0}^{n-1} \omega (k + 1)$ for every $n \in \mathbb{N}$. -/
theorem exists_probMeasure_nnreal_recipFactorialSeq_const_mul_succ {ω : ℝ} (hω : 0 < ω) :
    ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧
      ∀ n : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) ρ ∧
        ∫ x : ℝ≥0, (x : ℝ) ^ n ∂ρ = ∏ k ∈ Finset.range n, ω * ((k : ℝ) + 1) :=
  exists_probMeasure_nnreal_recipFactorialSeq_const_mul_of_inv
    TauCeti.representsHausdorffMoment_volume (fun k : ℕ ↦ by positivity) hω

end ProbabilityTheory
