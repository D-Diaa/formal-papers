module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.BetaNegativeBinomial.Basic

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Distributions.BetaNegativeBinomial.Moments

/-!
# Sibuya's Digamma Distribution: Integrals, Laplace Transform, Moments, and Devroye's Sampler

Sibuya's (1979) two-parameter **digamma distribution** on `ℕ` (supported on `{1, 2, ...}`) for
`0 < r` and `0 < θ`, with digamma-difference integrals and monotonicity laws, exact Laplace
transform, sharp first-moment threshold, right-parameter measurability, and Devroye's (1992)
beta-negative-binomial rejection sampler analysis.

## Main declarations

- **Digamma-difference integrals & monotonicity (`Real`)**: `Real.digamma_add_sub_pos`,
  `Real.integrableOn_one_sub_one_sub_rpow_div_mul_Ioo`,
  `Real.integral_one_sub_one_sub_rpow_div_mul_Ioo`, `Real.mul_digamma_add_one_sub_eq_one`,
  `Real.strictMonoOn_mul_digamma_add_sub_of_one_lt`,
  `Real.strictAntiOn_mul_digamma_add_sub_of_lt_one`,
  `Real.strictMonoOn_sub_one_mul_digamma_add_sub`, `Real.strictAntiOn_digamma_add_sub_div`.
- **Digamma PMF, measure & Laplace transform (`ProbabilityTheory`)**: `digammaWeightReal`,
  `digammaWeight`, `digammaMeasure`, `digammaWeightReal_eq_gamma_beta`,
  `digammaWeightReal_succ_eq_betaNegativeBinomialWeightReal`, `hasSum_digammaWeightReal`,
  `isProbabilityMeasure_digammaMeasure`, `integral_exp_neg_mul_digammaMeasure`,
  `lintegral_expNeg_digammaMeasure`, `measurable_digammaMeasure_right`.
- **Mean, monotonicity & Devroye's sampler (`ProbabilityTheory`)**:
  `integrable_natCast_digammaMeasure_iff`, `integral_natCast_digammaMeasure`,
  `strictMonoOn_integral_natCast_digammaMeasure_left`,
  `strictAntiOn_integral_natCast_digammaMeasure_right`, `devroyeAcceptRatio`, `devroyeAcceptProb`,
  `hasSum_betaNegativeBinomialWeightReal_mul_devroyeAcceptRatio`,
  `devroyeAcceptedWeight_eq_digammaWeightReal`, `inv_devroyeAcceptProb_le_max`,
  `inv_devroyeAcceptProb_lt_max_iff`, `inv_devroyeAcceptProb_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Nat NNReal Topology

/-! ### Section 1: Digamma-difference integral and parameter monotonicity -/

namespace Real

/-- For `r > 0` and `θ > 0`, the digamma difference `ψ(r + θ) - ψ(θ)` is strictly positive. -/
theorem digamma_add_sub_pos {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    0 < digamma (r + θ) - digamma θ :=
  sub_pos.mpr (strictMonoOn_digamma_Ioi hθ (add_pos hr hθ) (by linarith))

private theorem image_one_sub_exp_neg_Ioi :
    (fun t : ℝ ↦ 1 - exp (-t)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext p; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)), by linarith [exp_pos (-t)]⟩
  · rintro ⟨hp0, hp1⟩
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    exact ⟨-log (1 - p), neg_pos.mpr (log_neg h1p (by linarith)), by
      dsimp only; rw [neg_neg, exp_log h1p]; ring⟩

private theorem injOn_one_sub_exp_neg_Ioi : InjOn (fun t : ℝ ↦ 1 - exp (-t)) (Ioi (0 : ℝ)) :=
  fun _ _ _ _ h ↦ neg_injective (exp_injective (by linarith : exp (-_) = exp (-_)))

private theorem hasDerivWithinAt_one_sub_exp_neg (t : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ 1 - exp (-u)) (exp (-t)) (Ioi 0) t :=
  ((hasDerivAt_neg t).exp.const_sub 1 |>.congr_deriv (by ring)).hasDerivWithinAt

private theorem abs_deriv_one_sub_exp_neg_smul (r θ : ℝ) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    |exp (-t)| • ((1 - (1 - (1 - exp (-t))) ^ r) / (1 - exp (-t)) *
        (1 - (1 - exp (-t))) ^ (θ - 1)) =
      (exp (-θ * t) - exp (-(r + θ) * t)) / (1 - exp (-t)) := by
  rw [smul_eq_mul, abs_of_pos (exp_pos (-t)), show 1 - (1 - exp (-t)) = exp (-t) by ring,
    ← exp_mul, ← exp_mul]
  have hden : 1 - exp (-t) ≠ 0 := (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
  have he1 : exp (-t) * exp (-t * (θ - 1)) = exp (-θ * t) := by rw [← exp_add]; congr 1; ring
  have he2 : exp (-t) * exp (-t * r) * exp (-t * (θ - 1)) = exp (-(r + θ) * t) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  calc exp (-t) * ((1 - exp (-t * r)) / (1 - exp (-t)) * exp (-t * (θ - 1)))
      = (exp (-t) * exp (-t * (θ - 1)) - exp (-t) * exp (-t * r) * exp (-t * (θ - 1))) /
          (1 - exp (-t)) := by field_simp [hden]
    _ = (exp (-θ * t) - exp (-(r + θ) * t)) / (1 - exp (-t)) := by rw [he1, he2]

/-- For `r > 0` and `θ > 0`, the kernel `(1 - (1 - p)^r) / p * (1 - p)^(θ - 1)` is integrable on
`(0, 1)`. -/
theorem integrableOn_one_sub_one_sub_rpow_div_mul_Ioo {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    IntegrableOn (fun p : ℝ ↦ (1 - (1 - p) ^ r) / p * (1 - p) ^ (θ - 1)) (Set.Ioo 0 1) := by
  rw [← image_one_sub_exp_neg_Ioi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ hasDerivWithinAt_one_sub_exp_neg t) injOn_one_sub_exp_neg_Ioi]
  exact (integrableOn_exp_sub_exp_div_one_sub_exp_Ioi hθ (add_pos hr hθ)).congr_fun
    (fun t ht ↦ (abs_deriv_one_sub_exp_neg_smul r θ ht).symm) measurableSet_Ioi

/-- Integral representation of the digamma difference on `(0, 1)`:
`∫ p in (0, 1), (1 - (1 - p)^r) / p * (1 - p)^(θ - 1) = ψ(r + θ) - ψ(θ)` for `r > 0`, `θ > 0`. -/
theorem integral_one_sub_one_sub_rpow_div_mul_Ioo {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    ∫ p in Set.Ioo (0 : ℝ) 1, (1 - (1 - p) ^ r) / p * (1 - p) ^ (θ - 1) =
      digamma (r + θ) - digamma θ := by
  rw [← image_one_sub_exp_neg_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ hasDerivWithinAt_one_sub_exp_neg t) injOn_one_sub_exp_neg_Ioi,
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ abs_deriv_one_sub_exp_neg_smul r θ ht,
    ← digamma_sub_digamma_eq_integral hθ (add_pos hr hθ)]

/-- For `c > 0`, `c * (ψ(c + 1) - ψ(c)) = 1`. -/
theorem mul_digamma_add_one_sub_eq_one {c : ℝ} (hc : 0 < c) :
    c * (digamma (c + 1) - digamma c) = 1 := by
  rw [digamma_apply_add_one fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m],
    add_sub_cancel_left, one_div, mul_inv_cancel₀ hc.ne']

private theorem rpow_sub_one_lt_mul_sub_one {α x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (1 < α → 1 - α * x ^ (α - 1) + (α - 1) * x ^ α > 0) ∧
    (0 < α → α < 1 → 1 - α * x ^ (α - 1) + (α - 1) * x ^ α < 0) := by
  let g : ℝ → ℝ := fun y ↦ 1 - α * y ^ (α - 1) + (α - 1) * y ^ α
  have hderiv (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt g (α * (α - 1) * y ^ (α - 2) * (y - 1)) y := by
    have hy0 : y ≠ 0 := hy.1.ne'
    have hpow : y ^ (α - 1) = y ^ (α - 2) * y := by rw [← rpow_add_one hy0]; congr 1; ring
    refine (((hasDerivAt_const y (1 : ℝ)).sub
      ((hasDerivAt_rpow_const (p := α - 1) (Or.inl hy0)).const_mul α)).add
      ((hasDerivAt_rpow_const (p := α) (Or.inl hy0)).const_mul (α - 1))).congr_deriv ?_
    rw [show α - 1 - 1 = α - 2 by ring, hpow]; ring
  have hcont : ContinuousOn g (Icc x 1) :=
    ContinuousOn.add (ContinuousOn.sub continuousOn_const (continuousOn_const.mul
      (continuousOn_id.rpow_const fun y hy ↦ Or.inl (hx0.trans_le hy.1).ne')))
      (continuousOn_const.mul
        (continuousOn_id.rpow_const fun y hy ↦ Or.inl (hx0.trans_le hy.1).ne'))
  have h1val : g 1 = 0 := by simp [g]
  constructor
  · intro hα
    have hanti : StrictAntiOn g (Icc x 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc x 1) hcont fun y hy ↦ by
        rw [interior_Icc] at hy
        have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨hx0.trans hy.1, hy.2⟩
        rw [(hderiv y hy01).deriv]
        have hpos : 0 < α * (α - 1) * y ^ (α - 2) :=
          mul_pos (mul_pos (by linarith) (by linarith)) (rpow_pos_of_pos hy01.1 _)
        nlinarith [hy.2]
    simpa [h1val] using hanti ⟨le_rfl, hx1.le⟩ ⟨hx1.le, le_rfl⟩ hx1
  · intro hα0 hα1
    have hmono : StrictMonoOn g (Icc x 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc x 1) hcont fun y hy ↦ by
        rw [interior_Icc] at hy
        have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨hx0.trans hy.1, hy.2⟩
        rw [(hderiv y hy01).deriv]
        have hneg : α * (α - 1) * y ^ (α - 2) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα0 (sub_neg.mpr hα1))
            (rpow_pos_of_pos hy01.1 _)
        exact mul_pos_of_neg_of_neg hneg (sub_neg.mpr hy.2)
    simpa [h1val] using hmono ⟨le_rfl, hx1.le⟩ ⟨hx1.le, le_rfl⟩ hx1

private theorem hasDerivAt_one_sub_rpow_div_one_sub (α : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ ↦ (1 - y ^ α) / (1 - y))
      ((1 - α * x ^ (α - 1) + (α - 1) * x ^ α) / (1 - x) ^ 2) x := by
  have hnum : HasDerivAt (fun y : ℝ ↦ 1 - y ^ α) (-(α * x ^ (α - 1))) x :=
    ((hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_sub 1).congr_deriv (by ring)
  have hpow : x ^ (α - 1) * x = x ^ α := by rw [← rpow_add_one hx.1.ne', sub_add_cancel]
  refine (hnum.div ((hasDerivAt_id x).const_sub 1) (sub_pos.mpr hx.2).ne').congr_deriv ?_
  dsimp only [id_eq]; congr 1; linear_combination α * hpow

private theorem strictMonoOn_one_sub_rpow_div_one_sub {α : ℝ} (hα : 1 < α) :
    StrictMonoOn (fun x : ℝ ↦ (1 - x ^ α) / (1 - x)) (Ioo 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun x hx ↦ (hasDerivAt_one_sub_rpow_div_one_sub α hx).continuousAt.continuousWithinAt)
    fun x hx ↦ by
      rw [interior_Ioo] at hx; rw [(hasDerivAt_one_sub_rpow_div_one_sub α hx).deriv]
      exact div_pos ((rpow_sub_one_lt_mul_sub_one hx.1 hx.2).1 hα)
        (sq_pos_of_pos (sub_pos.mpr hx.2))

private theorem strictAntiOn_one_sub_rpow_div_one_sub {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAntiOn (fun x : ℝ ↦ (1 - x ^ α) / (1 - x)) (Ioo 0 1) :=
  strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun x hx ↦ (hasDerivAt_one_sub_rpow_div_one_sub α hx).continuousAt.continuousWithinAt)
    fun x hx ↦ by
      rw [interior_Ioo] at hx; rw [(hasDerivAt_one_sub_rpow_div_one_sub α hx).deriv]
      exact div_neg_of_neg_of_pos ((rpow_sub_one_lt_mul_sub_one hx.1 hx.2).2 hα0 hα1)
        (sq_pos_of_pos (sub_pos.mpr hx.2))

private theorem scaled_digamma_integral {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    c * (digamma b - digamma a) =
      ∫ s in Ioi (0 : ℝ), (exp (-a * (c⁻¹ * s)) - exp (-b * (c⁻¹ * s))) / (1 - exp (-(c⁻¹ * s))) ∧
    IntegrableOn (fun s : ℝ ↦
      (exp (-a * (c⁻¹ * s)) - exp (-b * (c⁻¹ * s))) / (1 - exp (-(c⁻¹ * s)))) (Ioi 0) := by
  let f : ℝ → ℝ := fun t ↦ (exp (-a * t) - exp (-b * t)) / (1 - exp (-t))
  have hf_int : IntegrableOn f (Ioi 0) := integrableOn_exp_sub_exp_div_one_sub_exp_Ioi ha hb
  have hcomp := integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hc)
  rw [mul_zero, inv_inv, smul_eq_mul] at hcomp
  refine ⟨?_, (integrableOn_Ioi_comp_mul_left_iff f 0 (inv_pos.mpr hc)).mpr (by rwa [mul_zero])⟩
  rw [digamma_sub_digamma_eq_integral ha hb]
  exact hcomp.symm

private theorem setIntegral_lt_of_lt_on_Ioi {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hlt : ∀ s ∈ Ioi (0 : ℝ), f s < g s) :
    ∫ s in Ioi (0 : ℝ), f s < ∫ s in Ioi (0 : ℝ), g s := by
  rw [← sub_pos, ← integral_sub hg hf]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ sub_nonneg.mpr (hlt s hs).le)
    (hg.sub hf)).mpr ?_
  have hsupp : Function.support (fun s ↦ g s - f s) ∩ Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s; exact ⟨fun h ↦ h.2, fun hs ↦ ⟨sub_ne_zero.mpr (hlt s hs).ne', hs⟩⟩
  rw [hsupp, Real.volume_Ioi]; exact ENNReal.zero_lt_top

private theorem mul_digamma_integrand_eq {c α s : ℝ} (hc : 0 < c) :
    (exp (-c * (c⁻¹ * s)) - exp (-(c + α) * (c⁻¹ * s))) / (1 - exp (-(c⁻¹ * s))) =
      exp (-s) * ((1 - exp (-(s / c)) ^ α) / (1 - exp (-(s / c)))) := by
  rw [show -c * (c⁻¹ * s) = -s by field_simp [hc.ne'],
    show -(c + α) * (c⁻¹ * s) = -s + -(s / c) * α by field_simp [hc.ne']; ring,
    show -(c⁻¹ * s) = -(s / c) by ring, exp_add, exp_mul]; ring

/-- For `α > 1`, `c ↦ c * (ψ(c + α) - ψ(c))` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_mul_digamma_add_sub_of_one_lt {α : ℝ} (hα : 1 < α) :
    StrictMonoOn (fun c : ℝ ↦ c * (digamma (c + α) - digamma c)) (Set.Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  obtain ⟨heq₁, hint₁⟩ := scaled_digamma_integral hc₁ (add_pos hc₁ (zero_lt_one.trans hα)) hc₁
  obtain ⟨heq₂, hint₂⟩ := scaled_digamma_integral hc₂ (add_pos hc₂ (zero_lt_one.trans hα)) hc₂
  dsimp only; rw [heq₁, heq₂]
  refine setIntegral_lt_of_lt_on_Ioi hint₁ hint₂ fun s (hs : 0 < s) ↦ ?_
  rw [mul_digamma_integrand_eq hc₁, mul_digamma_integrand_eq hc₂]
  exact mul_lt_mul_of_pos_left (strictMonoOn_one_sub_rpow_div_one_sub hα
    ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hs hc₁))⟩
    ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hs hc₂))⟩
    (exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_left hs hc₁ hlt)))) (exp_pos (-s))

/-- For `0 < α < 1`, `c ↦ c * (ψ(c + α) - ψ(c))` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_mul_digamma_add_sub_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAntiOn (fun c : ℝ ↦ c * (digamma (c + α) - digamma c)) (Set.Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  obtain ⟨heq₁, hint₁⟩ := scaled_digamma_integral hc₁ (add_pos hc₁ hα0) hc₁
  obtain ⟨heq₂, hint₂⟩ := scaled_digamma_integral hc₂ (add_pos hc₂ hα0) hc₂
  dsimp only; rw [heq₁, heq₂]
  refine setIntegral_lt_of_lt_on_Ioi hint₂ hint₁ fun s (hs : 0 < s) ↦ ?_
  rw [mul_digamma_integrand_eq hc₁, mul_digamma_integrand_eq hc₂]
  exact mul_lt_mul_of_pos_left (strictAntiOn_one_sub_rpow_div_one_sub hα0 hα1
    ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hs hc₁))⟩
    ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hs hc₂))⟩
    (exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_left hs hc₁ hlt)))) (exp_pos (-s))

private theorem strictMonoOn_mul_one_sub_rpow_div_one_sub {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun x : ℝ ↦ x * (1 - x ^ r) / (1 - x)) (Ioo 0 1) := by
  have hderiv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun y : ℝ ↦ y * (1 - y ^ r) / (1 - y))
        ((1 - (r + 1) * x ^ r + r * x ^ (r + 1)) / (1 - x) ^ 2) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ r) (-(r * x ^ (r - 1))) x :=
      ((hasDerivAt_rpow_const (p := r) (Or.inl hx.1.ne')).const_sub 1).congr_deriv (by ring)
    have hp1 : x * x ^ (r - 1) = x ^ r := by rw [mul_comm, ← rpow_add_one hx.1.ne', sub_add_cancel]
    have hp2 : x ^ r * x = x ^ (r + 1) := (rpow_add_one hx.1.ne' r).symm
    refine (((hasDerivAt_id x).mul h1).div ((hasDerivAt_id x).const_sub 1)
      (sub_pos.mpr hx.2).ne').congr_deriv ?_
    dsimp only [Pi.mul_apply, id_eq]; congr 1; linear_combination -r * (1 - x) * hp1 + r * hp2
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx; rw [(hderiv x hx).deriv]
  exact div_pos (by simpa [add_sub_cancel_right] using
    (rpow_sub_one_lt_mul_sub_one (α := r + 1) hx.1 hx.2).1 (by linarith))
    (sq_pos_of_pos (sub_pos.mpr hx.2))

/-- For every `r > 0`, `θ ↦ (θ - 1) * (ψ(r + θ) - ψ(θ))` is strictly increasing on `(1, ∞)`. -/
theorem strictMonoOn_sub_one_mul_digamma_add_sub {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun θ : ℝ ↦ (θ - 1) * (digamma (r + θ) - digamma θ)) (Set.Ioi 1) := by
  have heq_f {θ s : ℝ} (hθ1 : 0 < θ - 1) :
      (exp (-θ * ((θ - 1)⁻¹ * s)) - exp (-(r + θ) * ((θ - 1)⁻¹ * s))) /
          (1 - exp (-((θ - 1)⁻¹ * s))) =
        exp (-s) * (exp (-(s / (θ - 1))) * (1 - exp (-(s / (θ - 1))) ^ r) /
          (1 - exp (-(s / (θ - 1))))) := by
    rw [show -θ * ((θ - 1)⁻¹ * s) = -s + -(s / (θ - 1)) by field_simp [hθ1.ne']; ring,
      show -(r + θ) * ((θ - 1)⁻¹ * s) = -s + -(s / (θ - 1)) + -(s / (θ - 1)) * r by
        field_simp [hθ1.ne']; ring,
      show -((θ - 1)⁻¹ * s) = -(s / (θ - 1)) by ring, exp_add, exp_add, exp_add, exp_mul]; ring
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have h1 : 0 < θ₁ - 1 := sub_pos.mpr hθ₁
  have h2 : 0 < θ₂ - 1 := sub_pos.mpr hθ₂
  obtain ⟨heq₁, hint₁⟩ :=
    scaled_digamma_integral (zero_lt_one.trans hθ₁) (add_pos hr (zero_lt_one.trans hθ₁)) h1
  obtain ⟨heq₂, hint₂⟩ :=
    scaled_digamma_integral (zero_lt_one.trans hθ₂) (add_pos hr (zero_lt_one.trans hθ₂)) h2
  dsimp only; rw [heq₁, heq₂]
  refine setIntegral_lt_of_lt_on_Ioi hint₁ hint₂ fun s (hs : 0 < s) ↦ ?_
  rw [heq_f h1, heq_f h2]
  exact mul_lt_mul_of_pos_left (strictMonoOn_mul_one_sub_rpow_div_one_sub hr
    ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hs h1))⟩
    ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hs h2))⟩
    (exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_left hs h1 (sub_lt_sub_right hlt 1)))))
    (exp_pos (-s))

/-- For `θ > 0`, `r ↦ (ψ(r + θ) - ψ(θ)) / r` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_digamma_add_sub_div {θ : ℝ} (hθ : 0 < θ) :
    StrictAntiOn (fun r : ℝ ↦ (digamma (r + θ) - digamma θ) / r) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁' : 0 < r₁ := hr₁
  have hr₂' : 0 < r₂ := hr₂
  have hslope := strictConcaveOn_digamma_Ioi.neg.secant_strict_mono_aux2
    (x := θ) (y := r₁ + θ) (z := r₂ + θ) hθ (add_pos hr₂' hθ) (by linarith) (by linarith)
  simp only [Pi.neg_apply, add_sub_cancel_right] at hslope
  dsimp only; linarith [show (-digamma (r₁ + θ) - -digamma θ) / r₁ =
    -((digamma (r₁ + θ) - digamma θ) / r₁) by ring, show (-digamma (r₂ + θ) - -digamma θ) / r₂ =
    -((digamma (r₂ + θ) - digamma θ) / r₂) by ring]

end Real

/-! ### Section 2: Sibuya's digamma PMF and probability measure -/

namespace ProbabilityTheory

/-- Real-valued probability mass function of Sibuya's digamma distribution on `ℕ` with parameters
`r > 0` and `θ > 0`, vanishing at `0` and taking value
`(ψ(r + θ) - ψ(θ))⁻¹ * ((r)_z / (r + θ)_z) * z⁻¹` at `z ≥ 1`. -/
def digammaWeightReal (r θ : ℝ) (z : ℕ) : ℝ :=
  if z = 0 then 0
  else (Real.digamma (r + θ) - Real.digamma θ)⁻¹ *
    ((ascPochhammer ℝ z).eval r / (ascPochhammer ℝ z).eval (r + θ)) * (z : ℝ)⁻¹

/-- `ℝ≥0∞`-valued mass function of Sibuya's digamma distribution. -/
def digammaWeight (r θ : ℝ) (z : ℕ) : ℝ≥0∞ := ENNReal.ofReal (digammaWeightReal r θ z)

/-- Sibuya's digamma probability measure on `ℕ` with parameters `r, θ : ℝ`. For `0 < r` and
`0 < θ` this is the weighted Dirac sum on `{1, 2, ...}`; invalid parameters yield the zero
measure. -/
def digammaMeasure (r θ : ℝ) : Measure ℕ :=
  if 0 < r ∧ 0 < θ then Measure.sum fun z ↦ digammaWeight r θ z • Measure.dirac z else 0

/-- Definitional expansion of `ProbabilityTheory.digammaWeightReal`. -/
theorem digammaWeightReal_def (r θ : ℝ) (z : ℕ) :
    digammaWeightReal r θ z = if z = 0 then 0
      else (Real.digamma (r + θ) - Real.digamma θ)⁻¹ *
        ((ascPochhammer ℝ z).eval r / (ascPochhammer ℝ z).eval (r + θ)) * (z : ℝ)⁻¹ :=
  (rfl)

/-- The digamma weight vanishes at `0`. -/
@[simp, grind =]
theorem digammaWeightReal_zero (r θ : ℝ) : digammaWeightReal r θ 0 = 0 := by
  simp [digammaWeightReal_def]

/-- Explicit formula for `digammaWeightReal` at positive integers `w + 1`. -/
theorem digammaWeightReal_succ (r θ : ℝ) (w : ℕ) :
    digammaWeightReal r θ (w + 1) =
      (Real.digamma (r + θ) - Real.digamma θ)⁻¹ *
        ((ascPochhammer ℝ (w + 1)).eval r / (ascPochhammer ℝ (w + 1)).eval (r + θ)) *
        ((w + 1 : ℕ) : ℝ)⁻¹ := by
  simp [digammaWeightReal_def]

/-- For `0 < r`, `0 < θ`, and `1 ≤ z`, the real digamma mass at `z` is strictly positive. -/
theorem digammaWeightReal_pos {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) {z : ℕ} (hz : 1 ≤ z) :
    0 < digammaWeightReal r θ z := by
  have hz0 : z ≠ 0 := by omega
  rw [digammaWeightReal_def, ite_eq_right hz0]
  have := Real.digamma_add_sub_pos hr hθ
  have := ascPochhammer_pos z r hr
  have := ascPochhammer_pos z (r + θ) (add_pos hr hθ)
  have : (0 : ℝ) < z := by exact_mod_cast Nat.pos_of_ne_zero hz0
  positivity

/-- For `0 < r` and `0 < θ`, the real digamma mass is nonnegative at every `z : ℕ`. -/
theorem digammaWeightReal_nonneg {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (z : ℕ) :
    0 ≤ digammaWeightReal r θ z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact (digammaWeightReal_pos hr hθ (Nat.one_le_iff_ne_zero.mpr hz)).le

/-- Definitional expansion of `ProbabilityTheory.digammaWeight`. -/
theorem digammaWeight_def (r θ : ℝ) (z : ℕ) :
    digammaWeight r θ z = ENNReal.ofReal (digammaWeightReal r θ z) := (rfl)

/-- Every `ℝ≥0∞`-valued digamma weight is finite. -/
@[simp]
theorem digammaWeight_ne_top (r θ : ℝ) (z : ℕ) : digammaWeight r θ z ≠ ∞ := ENNReal.ofReal_ne_top

/-- For `0 < r` and `0 < θ`, converting `digammaWeight` to `ℝ` recovers `digammaWeightReal`. -/
@[simp]
theorem digammaWeight_toReal {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (z : ℕ) :
    (digammaWeight r θ z).toReal = digammaWeightReal r θ z := by
  rw [digammaWeight_def, ENNReal.toReal_ofReal (digammaWeightReal_nonneg hr hθ z)]

/-- Definitional expansion of `ProbabilityTheory.digammaMeasure`. -/
theorem digammaMeasure_def (r θ : ℝ) :
    digammaMeasure r θ =
      if 0 < r ∧ 0 < θ then Measure.sum fun z ↦ digammaWeight r θ z • Measure.dirac z else 0 :=
  (rfl)

/-- Outside `0 < r ∧ 0 < θ`, `digammaMeasure` is totalized to the zero measure. -/
@[simp]
theorem digammaMeasure_eq_zero_of_invalid {r θ : ℝ} (h : ¬ (0 < r ∧ 0 < θ)) :
    digammaMeasure r θ = 0 := by
  simp [digammaMeasure_def, h]

/-- In the valid parameter range `0 < r`, `0 < θ`, `digammaMeasure` is the weighted Dirac sum. -/
theorem digammaMeasure_eq_sum_dirac {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    digammaMeasure r θ = Measure.sum fun z ↦ digammaWeight r θ z • Measure.dirac z := by
  simp [digammaMeasure_def, hr, hθ]

/-- Gamma–Beta expression of `digammaWeightReal` for `0 < r`, `0 < θ`, and `1 ≤ z`. -/
theorem digammaWeightReal_eq_gamma_beta {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) {z : ℕ}
    (hz : 1 ≤ z) :
    digammaWeightReal r θ z =
      (Real.digamma (r + θ) - Real.digamma θ)⁻¹ *
        ((ascPochhammer ℝ z).eval r / (z.factorial : ℝ)) * beta (z : ℝ) (r + θ) := by
  have hz0 : z ≠ 0 := by omega
  have hzR : (0 : ℝ) < z := by exact_mod_cast Nat.pos_of_ne_zero hz0
  have hpoch : (ascPochhammer ℝ z).eval (r + θ) = Real.Gamma (r + θ + z) / Real.Gamma (r + θ) :=
    (Real.Gamma_add_nat_div_Gamma_eq (r + θ) fun k ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k]).symm
  have hfac : (z.factorial : ℝ) = (z : ℝ) * Real.Gamma (z : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hzR.ne']
  rw [digammaWeightReal_def, ite_eq_right hz0, hpoch, hfac, beta, add_comm (r + θ) (z : ℝ)]
  field_simp [hzR.ne', (Real.Gamma_pos_of_pos (add_pos hr hθ)).ne',
    (Real.Gamma_pos_of_pos (add_pos hzR (add_pos hr hθ))).ne', (Real.Gamma_pos_of_pos hzR).ne']

/-- Sibuya's (1979) identity relating the shifted digamma PMF at `w + 1` to the
beta-negative-binomial weight `betaNegativeBinomialWeightReal r θ 1 w`. -/
theorem digammaWeightReal_succ_eq_betaNegativeBinomialWeightReal {r θ : ℝ} (hr : 0 < r)
    (hθ : 0 < θ) (w : ℕ) :
    digammaWeightReal r θ (w + 1) =
      (θ * (Real.digamma (r + θ) - Real.digamma θ))⁻¹ *
        (((w : ℝ) + r) / ((w : ℝ) + 1)) * betaNegativeBinomialWeightReal r θ 1 w := by
  have hgn (x : ℝ) (hx : 0 < x) : (ascPochhammer ℝ (w + 1)).eval x =
      Real.Gamma (x + (w + 1 : ℕ)) / Real.Gamma x :=
    (Real.Gamma_add_nat_div_Gamma_eq x fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]).symm
  have hGrw : Real.Gamma (r + ((w + 1 : ℕ) : ℝ)) = ((w : ℝ) + r) * Real.Gamma (r + w) := by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one (by positivity)]; ring
  have hbeta2 : beta (θ + r) (1 + (w : ℝ)) =
      Real.Gamma (r + θ) * (w.factorial : ℝ) / Real.Gamma (r + θ + ((w + 1 : ℕ) : ℝ)) := by
    rw [beta, add_comm θ r, add_comm (1 : ℝ) w, Real.Gamma_nat_eq_factorial]
    congr 2; push_cast; ring
  rw [digammaWeightReal_succ, hgn r hr, hgn (r + θ) (add_pos hr hθ), hGrw,
    betaNegativeBinomialWeightReal_of_ne_zero hr.ne', beta_one_right hθ, hbeta2]; push_cast
  field_simp [hθ.ne', (Real.digamma_add_sub_pos hr hθ).ne', (Real.Gamma_pos_of_pos hr).ne',
    (Real.Gamma_pos_of_pos (add_pos hr hθ)).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < r + θ + ((w : ℝ) + 1))).ne',
    (by positivity : (w.factorial : ℝ) ≠ 0), (by positivity : (w : ℝ) + 1 ≠ 0)]

private theorem hasSum_digamma_term_of_lt {r q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun w : ℕ ↦ ((ascPochhammer ℝ (w + 1)).eval r / ((w + 1).factorial : ℝ)) * q ^ (w + 1))
      ((1 - q) ^ (-r) - 1) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr
    (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := r) (by rwa [abs_of_pos hq0]))
  simp only [Finset.sum_range_one, Ring.multichoose_zero_right, pow_zero, mul_one] at hshift
  rw [one_div, ← Real.rpow_neg (sub_pos.mpr hq1).le] at hshift
  refine hshift.congr_fun fun w ↦ ?_
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r (w + 1)
  rw [nsmul_eq_mul, ascPochhammer_smeval_eq_eval] at h
  rw [show Ring.multichoose r (w + 1) = (ascPochhammer ℝ (w + 1)).eval r / ((w + 1).factorial : ℝ)
    by rw [eq_div_iff (by positivity), mul_comm, h]]

private theorem hasSum_digammaWeightReal_mul_exp {r θ t : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (ht : 0 ≤ t) :
    HasSum (fun z : ℕ ↦ digammaWeightReal r θ z * Real.exp (-t * (z : ℝ)))
      (1 - (Real.digamma (r + θ) - Real.digamma θ)⁻¹ *
        ∫ p in Set.Ioo (0 : ℝ) 1,
          (1 - ((1 - p) / (1 - p * Real.exp (-t))) ^ r) / p * (1 - p) ^ (θ - 1)) := by
  have hdig_pos : 0 < Real.digamma (r + θ) - Real.digamma θ := Real.digamma_add_sub_pos hr hθ
  have hdig_ne : Real.digamma (r + θ) - Real.digamma θ ≠ 0 := hdig_pos.ne'
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  let g : ℕ → ℝ → ℝ := fun w p ↦ ((ascPochhammer ℝ (w + 1)).eval r / ((w + 1).factorial : ℝ)) *
    (p * Real.exp (-t)) ^ (w + 1) / p * (1 - p) ^ (r + θ - 1)
  have hg_nn (w : ℕ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : 0 ≤ g w p := by
    have : 0 < 1 - p := sub_pos.mpr hp.2
    have : 0 < p := hp.1
    have : 0 < (ascPochhammer ℝ (w + 1)).eval r := ascPochhammer_pos (w + 1) r hr
    dsimp only [g]; positivity
  let K : ℝ → ℝ := fun p ↦
    (((1 - p) / (1 - p * Real.exp (-t))) ^ r - (1 - p) ^ r) / p * (1 - p) ^ (θ - 1)
  have hK_nn {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : 0 ≤ K p := by
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have h1pe : 0 < 1 - p * Real.exp (-t) := by nlinarith [hp.1, hp.2]
    have hle1 : 1 - p * Real.exp (-t) ≤ 1 := by nlinarith [hp.1, hexp_pos]
    have hpow : (1 - p) ^ r ≤ ((1 - p) / (1 - p * Real.exp (-t))) ^ r :=
      Real.rpow_le_rpow h1p.le ((le_div_iff₀ h1pe).mpr (by nlinarith)) hr.le
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hpow) hp.1.le) (Real.rpow_nonneg h1p.le _)
  have hK_eq_tsum (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
      ENNReal.ofReal (K p) = ∑' w : ℕ, ENNReal.ofReal (g w p) := by
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hq0 : 0 < p * Real.exp (-t) := mul_pos hp.1 hexp_pos
    have hq1 : p * Real.exp (-t) < 1 := by nlinarith [hp.2]
    have h1pe : 0 < 1 - p * Real.exp (-t) := sub_pos.mpr hq1
    have hsum := (hasSum_digamma_term_of_lt (r := r) hq0 hq1).mul_right ((1 - p) ^ (r + θ - 1) / p)
    rw [show ((1 - p * Real.exp (-t)) ^ (-r) - 1) * ((1 - p) ^ (r + θ - 1) / p) = K p by
      dsimp only [K]; rw [Real.div_rpow h1p.le h1pe.le, Real.rpow_neg h1pe.le,
        show r + θ - 1 = r + (θ - 1) by ring, Real.rpow_add h1p]
      field_simp [hp.1.ne', (Real.rpow_pos_of_pos h1pe r).ne']] at hsum
    have hsum' : HasSum (fun w : ℕ ↦ g w p) (K p) := hsum.congr_fun fun w ↦ by dsimp only [g]; ring
    rw [← hsum'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun w ↦ hg_nn w hp) hsum'.summable]
  have hterm (w : ℕ) : ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal (g w p) =
      ENNReal.ofReal ((Real.digamma (r + θ) - Real.digamma θ) *
        (digammaWeightReal r θ (w + 1) * Real.exp (-t * ((w + 1 : ℕ) : ℝ)))) := by
    have hint_beta : IntegrableOn (fun p : ℝ ↦ p ^ (((w + 1 : ℕ) : ℝ) - 1) *
        (1 - p) ^ ((r + θ) - 1)) (Ioo 0 1) :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by positivity, add_pos hr hθ⟩
    have hval_beta : ∫ p in Ioo (0 : ℝ) 1, p ^ (((w + 1 : ℕ) : ℝ) - 1) *
        (1 - p) ^ ((r + θ) - 1) = beta ((w + 1 : ℕ) : ℝ) (r + θ) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      exact TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (add_pos hr hθ)
    have hgw_eq (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
        g w p = ((ascPochhammer ℝ (w + 1)).eval r / ((w + 1).factorial : ℝ)) *
          Real.exp (-t * ((w + 1 : ℕ) : ℝ)) *
          (p ^ (((w + 1 : ℕ) : ℝ) - 1) * (1 - p) ^ ((r + θ) - 1)) := by
      have hpow : p ^ (w + 1) / p = p ^ (((w + 1 : ℕ) : ℝ) - 1) := by
        rw [← Real.rpow_natCast, Real.rpow_sub_one hp.1.ne']
      have hexp : Real.exp (-t) ^ (w + 1) = Real.exp (-t * ((w + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      dsimp only [g]; rw [mul_pow, hexp, ← hpow]; ring
    have hint_g : IntegrableOn (g w) (Ioo 0 1) :=
      IntegrableOn.congr_fun (hint_beta.const_mul _) (fun p hp ↦ (hgw_eq p hp).symm)
        measurableSet_Ioo
    have hint_val : ∫ p in Ioo (0 : ℝ) 1, g w p =
        (Real.digamma (r + θ) - Real.digamma θ) *
          (digammaWeightReal r θ (w + 1) * Real.exp (-t * ((w + 1 : ℕ) : ℝ))) := by
      rw [setIntegral_congr_fun measurableSet_Ioo hgw_eq, integral_const_mul, hval_beta,
        digammaWeightReal_eq_gamma_beta hr hθ (Nat.succ_le_succ (Nat.zero_le w))]
      field_simp [hdig_ne]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g
      ((ae_restrict_mem measurableSet_Ioo).mono fun p hp ↦ hg_nn w hp), hint_val]
  let D : ℝ → ℝ := fun p ↦ (1 - (1 - p) ^ r) / p * (1 - p) ^ (θ - 1)
  let R : ℝ → ℝ := fun p ↦ (1 - ((1 - p) / (1 - p * Real.exp (-t))) ^ r) / p * (1 - p) ^ (θ - 1)
  have hD_int : IntegrableOn D (Ioo 0 1) := Real.integrableOn_one_sub_one_sub_rpow_div_mul_Ioo hr hθ
  have hK_int : IntegrableOn K (Ioo 0 1) := by
    refine hD_int.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn hp)]; dsimp only [K, D]
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have h1pe : 0 < 1 - p * Real.exp (-t) := by nlinarith [hp.1, hp.2]
    have hpow_le : ((1 - p) / (1 - p * Real.exp (-t))) ^ r ≤ 1 := Real.rpow_le_one
      (div_nonneg h1p.le h1pe.le) ((div_le_one h1pe).mpr (by nlinarith [hp.1])) hr.le
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hp.1.le)
      (Real.rpow_nonneg h1p.le _)
  have hR_int : IntegrableOn R (Ioo 0 1) := IntegrableOn.congr_fun (hD_int.sub hK_int)
    (fun p _ ↦ by change D p - K p = R p; dsimp only [K, D, R]; ring) measurableSet_Ioo
  have hK_int_eq : ∫ p in Ioo (0 : ℝ) 1, K p =
      (Real.digamma (r + θ) - Real.digamma θ) - ∫ p in Ioo (0 : ℝ) 1, R p := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun p _ ↦ (show K p = D p - R p by
      dsimp only [K, D, R]; ring), integral_sub hD_int hR_int,
      Real.integral_one_sub_one_sub_rpow_div_mul_Ioo hr hθ]
  have htonelli : ∑' w : ℕ, ENNReal.ofReal ((Real.digamma (r + θ) - Real.digamma θ) *
      (digammaWeightReal r θ (w + 1) * Real.exp (-t * ((w + 1 : ℕ) : ℝ)))) =
      ENNReal.ofReal (∫ p in Ioo (0 : ℝ) 1, K p) := by
    simp_rw [← hterm]
    rw [← lintegral_tsum fun w ↦ (by fun_prop : Measurable fun p ↦ ENNReal.ofReal (g w p))
        |>.aemeasurable, ← setLIntegral_congr_fun measurableSet_Ioo hK_eq_tsum,
      ofReal_integral_eq_lintegral_ofReal hK_int
        ((ae_restrict_mem measurableSet_Ioo).mono fun p hp ↦ hK_nn hp)]
  have hhasSum_scaled : HasSum (fun w : ℕ ↦ (Real.digamma (r + θ) - Real.digamma θ) *
      (digammaWeightReal r θ (w + 1) * Real.exp (-t * ((w + 1 : ℕ) : ℝ))))
      (∫ p in Ioo (0 : ℝ) 1, K p) := by
    have hlt : ∑' w : ℕ, ENNReal.ofReal ((Real.digamma (r + θ) - Real.digamma θ) *
        (digammaWeightReal r θ (w + 1) * Real.exp (-t * ((w + 1 : ℕ) : ℝ)))) ≠ ∞ := by
      rw [htonelli]; exact ENNReal.ofReal_ne_top
    have hsumReal : ∑' w : ℕ, (ENNReal.ofReal ((Real.digamma (r + θ) - Real.digamma θ) *
        (digammaWeightReal r θ (w + 1) * Real.exp (-t * ((w + 1 : ℕ) : ℝ))))).toReal =
        ∫ p in Ioo (0 : ℝ) 1, K p := by
      rw [← ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top), htonelli,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun p hp ↦ hK_nn hp)]
    have hto := ENNReal.hasSum_toReal hlt; rw [hsumReal] at hto
    exact hto.congr_fun fun w ↦ (ENNReal.toReal_ofReal (mul_nonneg hdig_pos.le
      (mul_nonneg (digammaWeightReal_nonneg hr hθ _) (Real.exp_nonneg _)))).symm
  have hhasSum_succ := hhasSum_scaled.mul_left (Real.digamma (r + θ) - Real.digamma θ)⁻¹
  rw [hK_int_eq, show (Real.digamma (r + θ) - Real.digamma θ)⁻¹ *
      ((Real.digamma (r + θ) - Real.digamma θ) - ∫ p in Ioo (0 : ℝ) 1, R p) =
      1 - (Real.digamma (r + θ) - Real.digamma θ)⁻¹ * ∫ p in Ioo (0 : ℝ) 1, R p by
    field_simp [hdig_ne]] at hhasSum_succ
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, digammaWeightReal_zero, zero_mul,
    sub_zero]
  exact hhasSum_succ.congr_fun fun w ↦ by rw [← mul_assoc, inv_mul_cancel₀ hdig_ne, one_mul]

/-- The real digamma weights sum to `1` for every `0 < r` and `0 < θ`. -/
theorem hasSum_digammaWeightReal {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    HasSum (digammaWeightReal r θ) 1 := by
  have h := hasSum_digammaWeightReal_mul_exp hr hθ le_rfl
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at h
  have hzero : ∫ p in Ioo (0 : ℝ) 1, (1 - ((1 - p) / (1 - p)) ^ r) / p * (1 - p) ^ (θ - 1) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (0 : ℝ)) fun p hp ↦ by
      rw [div_self (sub_pos.mpr hp.2).ne', Real.one_rpow, sub_self, zero_div, zero_mul]]
    exact integral_zero _ _
  simpa [hzero] using h

/-- For `0 < r` and `0 < θ`, Sibuya's `digammaMeasure r θ` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_digammaMeasure {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    IsProbabilityMeasure (digammaMeasure r θ) := by
  rw [digammaMeasure_eq_sum_dirac hr hθ]
  exact HasSum.isProbabilityMeasure_sum_dirac (digammaWeightReal_nonneg hr hθ)
    (hasSum_digammaWeightReal hr hθ)

/-- The `ℝ≥0∞`-valued singleton mass of `digammaMeasure r θ` in the valid parameter range. -/
@[simp]
theorem digammaMeasure_singleton {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (z : ℕ) :
    digammaMeasure r θ {z} = digammaWeight r θ z := by
  rw [digammaMeasure_eq_sum_dirac hr hθ]; exact Measure.sum_smul_dirac_singleton

/-- The real-valued singleton mass of `digammaMeasure r θ` in the valid parameter range. -/
@[simp]
theorem digammaMeasure_real_singleton {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (z : ℕ) :
    (digammaMeasure r θ).real {z} = digammaWeightReal r θ z := by
  rw [measureReal_def, digammaMeasure_singleton hr hθ, digammaWeight_toReal hr hθ]

/-- Every digamma measure (including invalid totalized parameters) assigns mass `0` to `{0}`. -/
@[simp]
theorem digammaMeasure_singleton_zero (r θ : ℝ) : digammaMeasure r θ {0} = 0 := by
  by_cases h : 0 < r ∧ 0 < θ
  · simp [digammaMeasure_singleton h.1 h.2, digammaWeight_def]
  · simp [h]

/-- For `0 < r` and `0 < θ`, `digammaMeasure r θ` charges `{z}` if and only if `z ≠ 0`. -/
theorem digammaMeasure_singleton_ne_zero_iff {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (z : ℕ) :
    digammaMeasure r θ {z} ≠ 0 ↔ z ≠ 0 := by
  rw [digammaMeasure_singleton hr hθ, digammaWeight_def, ENNReal.ofReal_ne_zero_iff]
  exact ⟨fun h hz ↦ by subst hz; simp at h,
    fun hz ↦ digammaWeightReal_pos hr hθ (Nat.one_le_iff_ne_zero.mpr hz)⟩

/-! ### Section 3: Exact Laplace transform and measurability -/

/-- Exact real Laplace transform of `digammaMeasure r θ` for `0 < r`, `0 < θ`, and `0 ≤ t`:
`∫ z, exp (-t z) d(digammaMeasure r θ) = 1 - (ψ(r + θ) - ψ(θ))⁻¹ *`
`∫ p in (0, 1), (1 - ((1 - p)/(1 - p e^{-t}))^r) / p * (1 - p)^{θ - 1}`. -/
theorem integral_exp_neg_mul_digammaMeasure {r θ t : ℝ} (hr : 0 < r) (hθ : 0 < θ) (ht : 0 ≤ t) :
    ∫ z : ℕ, Real.exp (-t * (z : ℝ)) ∂digammaMeasure r θ =
      1 - (Real.digamma (r + θ) - Real.digamma θ)⁻¹ *
        ∫ p in Set.Ioo (0 : ℝ) 1,
          (1 - ((1 - p) / (1 - p * Real.exp (-t))) ^ r) / p * (1 - p) ^ (θ - 1) := by
  rw [digammaMeasure_eq_sum_dirac hr hθ, integral_sum_dirac (digammaWeight_ne_top r θ)]
  simp only [smul_eq_mul, digammaWeight_toReal hr hθ]
  exact (hasSum_digammaWeightReal_mul_exp hr hθ ht).tsum_eq

/-- Exact extended-nonnegative Laplace transform of `digammaMeasure r θ` for `0 < r`, `0 < θ`,
and `t : ℝ≥0∞` (including `t = ∞`, where both sides vanish). -/
theorem lintegral_expNeg_digammaMeasure {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (t : ℝ≥0∞) :
    ∫⁻ z : ℕ, (ENNReal.expNeg ((z : ℝ≥0∞) * t) : ℝ≥0∞) ∂digammaMeasure r θ =
      ENNReal.ofReal (1 - (Real.digamma (r + θ) - Real.digamma θ)⁻¹ *
        ∫ p in Set.Ioo (0 : ℝ) 1,
          (1 - ((1 - p) / (1 - p * (ENNReal.expNeg t : ℝ))) ^ r) / p * (1 - p) ^ (θ - 1)) := by
  rcases eq_or_ne t ∞ with rfl | ht
  · have hae : (fun z : ℕ ↦ (ENNReal.expNeg ((z : ℝ≥0∞) * ∞) : ℝ≥0∞)) =ᵐ[digammaMeasure r θ]
        fun _ ↦ (0 : ℝ≥0∞) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) (digammaMeasure_singleton_zero r θ)
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hz ⊢
      by_contra hz0
      exact hz (by simp [ENNReal.mul_top (by exact_mod_cast hz0 : (z : ℝ≥0∞) ≠ 0)])
    rw [lintegral_congr_ae hae, lintegral_zero, ENNReal.expNeg_top, NNReal.coe_zero]
    simp only [mul_zero, sub_zero, div_one]
    rw [Real.integral_one_sub_one_sub_rpow_div_mul_Ioo hr hθ,
      inv_mul_cancel₀ (Real.digamma_add_sub_pos hr hθ).ne', sub_self, ENNReal.ofReal_zero]
  · lift t to ℝ≥0 using ht
    have hcoeff : (ENNReal.expNeg (t : ℝ≥0∞) : ℝ) = Real.exp (-(t : ℝ)) := by
      rw [ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_nonneg _)]
    have hpt (z : ℕ) : (ENNReal.expNeg ((z : ℝ≥0∞) * (t : ℝ≥0∞)) : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp (-(t : ℝ) * (z : ℝ))) := by
      rw [mul_comm, ENNReal.expNeg_mul_natCast, ENNReal.expNeg_coe, ENNReal.coe_pow]
      change ENNReal.ofReal (Real.exp (-(t : ℝ))) ^ z = _
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]; congr 2; ring
    have hint : Integrable (fun z : ℕ ↦ Real.exp (-(t : ℝ) * (z : ℝ))) (digammaMeasure r θ) := by
      let _ := isProbabilityMeasure_digammaMeasure hr hθ
      refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg, Nat.cast_nonneg (α := ℝ) z])
    simp_rw [hpt, hcoeff]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
      integral_exp_neg_mul_digammaMeasure hr hθ t.coe_nonneg]

/-- For fixed `r > 0`, `θ ↦ digammaMeasure r θ` is Giry-measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_digammaMeasure_right {r : ℝ} (hr : 0 < r) :
    Measurable fun θ : ℝ ↦ digammaMeasure r θ := by
  have hdig_meas : Measurable Real.digamma := by
    refine measurable_of_countable_not_continuousAt (Set.Countable.mono ?_
      (Set.countable_range fun m : ℕ ↦ -(m : ℝ)))
    intro x hx; by_contra hrange
    have hc := (Real.differentiableAt_polygamma 0 (x := x)
      fun k hk ↦ hrange ⟨k, by linarith⟩).continuousAt
    rw [funext Real.polygamma_zero] at hc; exact hx hc
  have hpoch_meas (z : ℕ) : Measurable fun θ : ℝ ↦ (ascPochhammer ℝ z).eval (r + θ) := by
    induction z with
    | zero => simp
    | succ z ih =>
      simp_rw [ascPochhammer_succ_eval]
      exact ih.mul ((measurable_const.add measurable_id).add measurable_const)
  have hweight (z : ℕ) : Measurable fun θ : ℝ ↦ digammaWeight r θ z := by
    apply Measurable.ennreal_ofReal
    simp_rw [digammaWeightReal_def]
    by_cases hz : z = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      exact (((hdig_meas.comp (measurable_const.add measurable_id)).sub hdig_meas).inv.mul
        (measurable_const.div (hpoch_meas z))).mul_const _
  have hvalid : MeasurableSet {θ : ℝ | 0 < r ∧ 0 < θ} := by
    rw [show {θ : ℝ | 0 < r ∧ 0 < θ} = Ioi (0 : ℝ) by ext θ; simp [hr]]; exact measurableSet_Ioi
  rw [show (fun θ : ℝ ↦ digammaMeasure r θ) = fun θ ↦ if 0 < r ∧ 0 < θ then
      Measure.sum fun z ↦ digammaWeight r θ z • Measure.dirac z else 0 from
    funext fun _ ↦ digammaMeasure_def r _]
  exact Measurable.ite hvalid (TauCeti.MeasureTheory.measurable_sum_smul_dirac hweight)
    measurable_const

/-! ### Section 4: Mean, integrability threshold, and parameter monotonicity -/

private theorem summable_betaNegativeBinomial_mul_natCast_iff {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    Summable (fun w : ℕ ↦ betaNegativeBinomialWeightReal r θ 1 w * (w : ℝ)) ↔ 1 < θ := by
  have hiff := integrable_id_map_cast_betaNegativeBinomialMeasure_iff hr.le hθ zero_lt_one
  rw [MeasurableEmbedding.natCast.integrable_map_iff,
    betaNegativeBinomialMeasure_eq_sum_dirac hr.le hθ zero_lt_one,
    integrable_sum_dirac_iff (betaNegativeBinomialWeight_ne_top r θ 1)] at hiff
  simpa only [Function.comp_apply, id_eq, betaNegativeBinomialWeight_toReal hr.le hθ zero_lt_one,
    Real.norm_natCast, hr.ne', false_or] using hiff

/-- The digamma distribution has finite mean if and only if `1 < θ`. -/
theorem integrable_natCast_digammaMeasure_iff {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    Integrable (fun z : ℕ ↦ (z : ℝ)) (digammaMeasure r θ) ↔ 1 < θ := by
  rw [digammaMeasure_eq_sum_dirac hr hθ, integrable_sum_dirac_iff (digammaWeight_ne_top r θ)]
  simp only [digammaWeight_toReal hr hθ, Real.norm_natCast]; rw [← summable_nat_add_iff 1]
  have hc : (θ * (Real.digamma (r + θ) - Real.digamma θ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero hθ.ne' (Real.digamma_add_sub_pos hr hθ).ne')
  have hterm (w : ℕ) : digammaWeightReal r θ (w + 1) * ((w + 1 : ℕ) : ℝ) =
      (θ * (Real.digamma (r + θ) - Real.digamma θ))⁻¹ *
        (((w : ℝ) + r) * betaNegativeBinomialWeightReal r θ 1 w) := by
    rw [digammaWeightReal_succ_eq_betaNegativeBinomialWeightReal hr hθ w]
    push_cast; field_simp [(by positivity : (w : ℝ) + 1 ≠ 0)]
  simp_rw [hterm, summable_mul_left_iff hc]
  have hbnb_int := summable_betaNegativeBinomial_mul_natCast_iff hr hθ
  have hbnb_const : Summable (fun w : ℕ ↦ r * betaNegativeBinomialWeightReal r θ 1 w) :=
    (hasSum_betaNegativeBinomialWeightReal hr.le hθ zero_lt_one).summable.mul_left r
  exact ⟨fun hs ↦ hbnb_int.mp ((hs.sub hbnb_const).congr fun w ↦ by ring),
    fun hθ1 ↦ ((hbnb_int.mpr hθ1).add hbnb_const).congr fun w ↦ by ring⟩

/-- Exact mean of Sibuya's digamma distribution for `0 < r` and `1 < θ`:
`∫ z, z d(digammaMeasure r θ) = r / ((θ - 1) * (ψ(r + θ) - ψ(θ)))`. -/
theorem integral_natCast_digammaMeasure {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ) :
    ∫ z : ℕ, (z : ℝ) ∂digammaMeasure r θ =
      r / ((θ - 1) * (Real.digamma (r + θ) - Real.digamma θ)) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hdig : Real.digamma (r + θ) - Real.digamma θ ≠ 0 := (Real.digamma_add_sub_pos hr hθ0).ne'
  rw [digammaMeasure_eq_sum_dirac hr hθ0, integral_sum_dirac (digammaWeight_ne_top r θ)]
  simp only [smul_eq_mul, digammaWeight_toReal hr hθ0]
  have hbnb_mean : ∑' w : ℕ, betaNegativeBinomialWeightReal r θ 1 w * (w : ℝ) = r / (θ - 1) := by
    have h := integral_id_map_cast_betaNegativeBinomialMeasure hr.le hθ0 zero_lt_one (Or.inr hθ)
    rw [MeasurableEmbedding.natCast.integral_map,
      betaNegativeBinomialMeasure_eq_sum_dirac hr.le hθ0 zero_lt_one,
      integral_sum_dirac (betaNegativeBinomialWeight_ne_top r θ 1)] at h
    simpa [smul_eq_mul, betaNegativeBinomialWeight_toReal hr.le hθ0 zero_lt_one] using h
  have hbnb_sum1 : HasSum (fun w : ℕ ↦ r * betaNegativeBinomialWeightReal r θ 1 w) r := by
    simpa using (hasSum_betaNegativeBinomialWeightReal hr.le hθ0 zero_lt_one).mul_left r
  have hbnb_sum_w : HasSum (fun w : ℕ ↦ betaNegativeBinomialWeightReal r θ 1 w * (w : ℝ))
      (r / (θ - 1)) :=
    hbnb_mean ▸ ((summable_betaNegativeBinomial_mul_natCast_iff hr hθ0).mpr hθ).hasSum
  have hcomb := (hbnb_sum_w.add hbnb_sum1).mul_left (θ * (Real.digamma (r + θ) - Real.digamma θ))⁻¹
  rw [show (θ * (Real.digamma (r + θ) - Real.digamma θ))⁻¹ * (r / (θ - 1) + r) =
      r / ((θ - 1) * (Real.digamma (r + θ) - Real.digamma θ)) by
    field_simp [hθ0.ne', (sub_pos.mpr hθ).ne', hdig]; ring] at hcomb
  have hsum_all : HasSum (fun z : ℕ ↦ digammaWeightReal r θ z * (z : ℝ))
      (r / ((θ - 1) * (Real.digamma (r + θ) - Real.digamma θ))) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, digammaWeightReal_zero, zero_mul, sub_zero]
    refine hcomb.congr_fun fun w ↦ ?_
    rw [digammaWeightReal_succ_eq_betaNegativeBinomialWeightReal hr hθ0 w]
    push_cast; field_simp [(by positivity : (w : ℝ) + 1 ≠ 0)]
  exact hsum_all.tsum_eq

/-- For fixed `θ > 1`, the mean `r ↦ E[Z_{r, θ}]` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_integral_natCast_digammaMeasure_left {θ : ℝ} (hθ : 1 < θ) :
    StrictMonoOn (fun r : ℝ ↦ ∫ z : ℕ, (z : ℝ) ∂digammaMeasure r θ) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hθ1 : 0 < θ - 1 := sub_pos.mpr hθ
  dsimp only; rw [integral_natCast_digammaMeasure hr₁ hθ, integral_natCast_digammaMeasure hr₂ hθ]
  have hinv := inv_strictAnti₀ (div_pos (Real.digamma_add_sub_pos hr₂ hθ0) hr₂)
    (Real.strictAntiOn_digamma_add_sub_div hθ0 hr₁ hr₂ hlt)
  have heq (r : ℝ) (hr : 0 < r) : r / ((θ - 1) * (Real.digamma (r + θ) - Real.digamma θ)) =
      (θ - 1)⁻¹ * ((Real.digamma (r + θ) - Real.digamma θ) / r)⁻¹ := by
    field_simp [hθ1.ne', hr.ne', (Real.digamma_add_sub_pos hr hθ0).ne']
  rw [heq r₁ hr₁, heq r₂ hr₂]; exact mul_lt_mul_of_pos_left hinv (inv_pos.mpr hθ1)

/-- For fixed `r > 0`, the mean `θ ↦ E[Z_{r, θ}]` is strictly decreasing on `(1, ∞)`. -/
theorem strictAntiOn_integral_natCast_digammaMeasure_right {r : ℝ} (hr : 0 < r) :
    StrictAntiOn (fun θ : ℝ ↦ ∫ z : ℕ, (z : ℝ) ∂digammaMeasure r θ) (Set.Ioi 1) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  dsimp only; rw [integral_natCast_digammaMeasure hr hθ₁, integral_natCast_digammaMeasure hr hθ₂]
  exact div_lt_div_of_pos_left hr
    (mul_pos (sub_pos.mpr hθ₁) (Real.digamma_add_sub_pos hr (zero_lt_one.trans hθ₁)))
    (Real.strictMonoOn_sub_one_mul_digamma_add_sub hr hθ₁ hθ₂ hlt)

/-! ### Section 5: Devroye's (1992) rejection sampler and concrete witnesses -/

/-- Devroye's (1992) acceptance ratio for generating a digamma variate by thinning a
`BetaNegativeBinomial(r, θ, 1)` proposal at `w : ℕ`: `a_r(w) = (w + r) / (max r 1 * (w + 1))`. -/
def devroyeAcceptRatio (r : ℝ) (w : ℕ) : ℝ := ((w : ℝ) + r) / (max r 1 * ((w : ℝ) + 1))

/-- Devroye's (1992) overall acceptance probability for the `BetaNegativeBinomial(r, θ, 1)`
rejection sampler: `p(r, θ) = θ * (ψ(r + θ) - ψ(θ)) / max r 1`. -/
def devroyeAcceptProb (r θ : ℝ) : ℝ := θ * (Real.digamma (r + θ) - Real.digamma θ) / max r 1

/-- Definitional expansion of `ProbabilityTheory.devroyeAcceptRatio`. -/
theorem devroyeAcceptRatio_def (r : ℝ) (w : ℕ) :
    devroyeAcceptRatio r w = ((w : ℝ) + r) / (max r 1 * ((w : ℝ) + 1)) := (rfl)

/-- Definitional expansion of `ProbabilityTheory.devroyeAcceptProb`. -/
theorem devroyeAcceptProb_def (r θ : ℝ) :
    devroyeAcceptProb r θ = θ * (Real.digamma (r + θ) - Real.digamma θ) / max r 1 := (rfl)

/-- For `0 < r` and every `w : ℕ`, Devroye's acceptance ratio is strictly positive. -/
theorem devroyeAcceptRatio_pos {r : ℝ} (hr : 0 < r) (w : ℕ) : 0 < devroyeAcceptRatio r w := by
  rw [devroyeAcceptRatio_def]
  have : 0 < max r 1 := lt_of_lt_of_le zero_lt_one (le_max_right r 1); positivity

/-- For `0 < r` and every `w : ℕ`, Devroye's acceptance ratio lies in `(0, 1]`. -/
theorem devroyeAcceptRatio_le_one {r : ℝ} (hr : 0 < r) (w : ℕ) : devroyeAcceptRatio r w ≤ 1 := by
  rw [devroyeAcceptRatio_def]
  have : 0 < max r 1 := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  rw [div_le_one (by positivity)]
  nlinarith [le_mul_of_one_le_left (Nat.cast_nonneg w) (le_max_right r 1), le_max_left r 1]

/-- For `0 < r` and `0 < θ`, Devroye's overall acceptance probability is strictly positive. -/
theorem devroyeAcceptProb_pos {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) : 0 < devroyeAcceptProb r θ :=
  div_pos (mul_pos hθ (Real.digamma_add_sub_pos hr hθ))
    (lt_of_lt_of_le zero_lt_one (le_max_right r 1))

/-- The `BetaNegativeBinomial(r, θ, 1)`-weighted acceptance ratios sum to `devroyeAcceptProb r θ`.
-/
theorem hasSum_betaNegativeBinomialWeightReal_mul_devroyeAcceptRatio {r θ : ℝ} (hr : 0 < r)
    (hθ : 0 < θ) :
    HasSum (fun w : ℕ ↦ betaNegativeBinomialWeightReal r θ 1 w * devroyeAcceptRatio r w)
      (devroyeAcceptProb r θ) := by
  have hsum := (hasSum_nat_add_iff' 1).mpr (hasSum_digammaWeightReal hr hθ)
  simp only [Finset.sum_range_one, digammaWeightReal_zero, sub_zero] at hsum
  have hscaled := hsum.mul_left (devroyeAcceptProb r θ); rw [mul_one] at hscaled
  refine hscaled.congr_fun fun w ↦ ?_
  rw [digammaWeightReal_succ_eq_betaNegativeBinomialWeightReal hr hθ w, devroyeAcceptProb_def,
    devroyeAcceptRatio_def]
  have hm : max r 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right r 1)).ne'
  field_simp [hθ.ne', (Real.digamma_add_sub_pos hr hθ).ne', hm, (by positivity : (w : ℝ) + 1 ≠ 0)]

/-- For `0 < r` and `0 < θ`, Devroye's overall acceptance probability is at most `1`. -/
theorem devroyeAcceptProb_le_one {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    devroyeAcceptProb r θ ≤ 1 :=
  hasSum_le (fun w ↦ mul_le_of_le_one_right
      (betaNegativeBinomialWeightReal_nonneg hr.le hθ zero_lt_one w)
      (devroyeAcceptRatio_le_one hr w))
    (hasSum_betaNegativeBinomialWeightReal_mul_devroyeAcceptRatio hr hθ)
    (hasSum_betaNegativeBinomialWeightReal hr.le hθ zero_lt_one)

/-- Conditioning Devroye's `BetaNegativeBinomial(r, θ, 1)` proposal on acceptance recovers the exact
shifted digamma mass `digammaWeightReal r θ (w + 1)`. -/
theorem devroyeAcceptedWeight_eq_digammaWeightReal {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (w : ℕ) :
    betaNegativeBinomialWeightReal r θ 1 w * devroyeAcceptRatio r w / devroyeAcceptProb r θ =
      digammaWeightReal r θ (w + 1) := by
  rw [digammaWeightReal_succ_eq_betaNegativeBinomialWeightReal hr hθ w, devroyeAcceptProb_def,
    devroyeAcceptRatio_def]
  have hm : max r 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right r 1)).ne'
  field_simp [hθ.ne', (Real.digamma_add_sub_pos hr hθ).ne', hm, (by positivity : (w : ℝ) + 1 ≠ 0)]

/-- At `r = 1`, Devroye's expected number of rejection trials is identically `1`. -/
theorem inv_devroyeAcceptProb_one {θ : ℝ} (hθ : 0 < θ) : (devroyeAcceptProb 1 θ)⁻¹ = 1 := by
  rw [devroyeAcceptProb_def, max_self, div_one, add_comm 1 θ,
    Real.mul_digamma_add_one_sub_eq_one hθ, inv_one]

/-- Strict uniform upper bound on Devroye's expected trial count:
`(devroyeAcceptProb r θ)⁻¹ < max r r⁻¹` if and only if `r ≠ 1`. -/
theorem inv_devroyeAcceptProb_lt_max_iff {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    (devroyeAcceptProb r θ)⁻¹ < max r r⁻¹ ↔ r ≠ 1 := by
  have hdig : 0 < Real.digamma (r + θ) - Real.digamma θ := Real.digamma_add_sub_pos hr hθ
  constructor
  · intro hlt hr1; subst hr1
    rw [inv_devroyeAcceptProb_one hθ, inv_one, max_self] at hlt; exact lt_irrefl _ hlt
  · intro hr1; rcases lt_or_gt_of_ne hr1 with hr_lt | hr_gt
    · rw [devroyeAcceptProb_def, max_eq_right hr_lt.le, div_one,
        max_eq_right (hr_lt.le.trans ((one_le_inv₀ hr).mpr hr_lt.le)),
        inv_lt_inv₀ (mul_pos hθ hdig) hr]
      have hanti := Real.strictAntiOn_digamma_add_sub_div hθ hr zero_lt_one hr_lt
      dsimp only at hanti
      rw [div_one, add_comm (1 : ℝ) θ,
        eq_inv_of_mul_eq_one_right (Real.mul_digamma_add_one_sub_eq_one hθ)] at hanti
      have hmul := mul_lt_mul_of_pos_left hanti (mul_pos hθ hr)
      linarith [show θ * r * θ⁻¹ = r by field_simp [hθ.ne'],
        show θ * r * ((Real.digamma (r + θ) - Real.digamma θ) / r) =
          θ * (Real.digamma (r + θ) - Real.digamma θ) by field_simp [hr.ne']]
    · rw [devroyeAcceptProb_def, max_eq_left hr_gt.le,
        max_eq_left ((inv_le_one_of_one_le₀ hr_gt.le).trans hr_gt.le), inv_div,
        div_lt_iff₀ (mul_pos hθ hdig)]
      have hmono : Real.digamma (θ + 1) < Real.digamma (r + θ) :=
        Real.strictMonoOn_digamma_Ioi (by linarith : (0 : ℝ) < θ + 1) (add_pos hr hθ) (by linarith)
      have h2 : 1 < θ * (Real.digamma (r + θ) - Real.digamma θ) := by
        rw [← Real.mul_digamma_add_one_sub_eq_one hθ]
        exact mul_lt_mul_of_pos_left (sub_lt_sub_right hmono _) hθ
      nlinarith

/-- Uniform upper bound on Devroye's expected number of rejection trials:
`(devroyeAcceptProb r θ)⁻¹ ≤ max r r⁻¹` for all `0 < r` and `0 < θ`. -/
theorem inv_devroyeAcceptProb_le_max {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    (devroyeAcceptProb r θ)⁻¹ ≤ max r r⁻¹ := by
  rcases eq_or_ne r 1 with rfl | hr1
  · rw [inv_devroyeAcceptProb_one hθ, inv_one, max_self]
  · exact ((inv_devroyeAcceptProb_lt_max_iff hr hθ).mpr hr1).le

/-- Concrete PMF witness at `(r, θ) = (1, 1)`:
`digammaWeightReal 1 1 (w + 1) = 1 / ((w + 1)(w + 2))`. -/
theorem digammaWeightReal_one_one (w : ℕ) :
    digammaWeightReal 1 1 (w + 1) = 1 / (((w : ℝ) + 1) * ((w : ℝ) + 2)) := by
  have h1 : Real.digamma ((1 : ℝ) + 1) - Real.digamma 1 = 1 := by
    simpa using Real.mul_digamma_add_one_sub_eq_one zero_lt_one
  have hp2 : (ascPochhammer ℝ (w + 1)).eval 2 = ((w + 2).factorial : ℝ) := by
    have h := factorial_mul_ascPochhammer ℝ 1 (w + 1)
    norm_num [Nat.factorial_one] at h; simpa [add_comm 1 (w + 1)] using h
  rw [digammaWeightReal_succ, h1, inv_one, one_mul, show (1 : ℝ) + 1 = 2 by norm_num,
    ascPochhammer_eval_one ℝ (w + 1), hp2, Nat.factorial_succ (w + 1)]
  push_cast; field_simp [(by positivity : (w : ℝ) + 1 ≠ 0), (by positivity : (w : ℝ) + 2 ≠ 0),
    (by positivity : ((w + 1).factorial : ℝ) ≠ 0)]; ring

/-- Concrete mean witness at `(r, θ) = (1, 2)`: `∫ z, z d(digammaMeasure 1 2) = 2`. -/
theorem integral_natCast_digammaMeasure_one_two :
    ∫ z : ℕ, (z : ℝ) ∂digammaMeasure 1 2 = 2 := by
  rw [integral_natCast_digammaMeasure zero_lt_one one_lt_two, add_comm (1 : ℝ) 2]
  have h := Real.mul_digamma_add_one_sub_eq_one (by norm_num : (0 : ℝ) < 2)
  rw [show Real.digamma ((2 : ℝ) + 1) - Real.digamma 2 = 1 / 2 by linear_combination h / 2]
  norm_num

/-- Totalization witness at the invalid left boundary `r = 0`: `digammaMeasure 0 θ = 0`. -/
theorem digammaMeasure_zero_left (θ : ℝ) : digammaMeasure 0 θ = 0 :=
  digammaMeasure_eq_zero_of_invalid fun h ↦ lt_irrefl _ h.1

end ProbabilityTheory

end
