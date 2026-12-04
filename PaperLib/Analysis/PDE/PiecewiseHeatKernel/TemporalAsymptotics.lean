module

public import PaperLib.Analysis.PDE.PiecewiseHeatKernel.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Temporal Increment Variance Asymptotics for the Piecewise-Constant Heat Kernel

This module establishes the Zili–Zougar (2019, Lemma 5) exact asymptotic expansion of the linear
temporal increment variance
$$\mathrm{Var}(s, h, x) = \int_0^{s+h} \int_{\mathbb{R}}
\bigl(G(s + h - r, x, z) - G(s - r, x, z)\bigr)^2\,\mathrm{d}z\,\mathrm{d}r$$
associated to `TauCeti.PDE.piecewiseHeatKernel`, both pointwise at every $x \in \mathbb{R}$
(including the interface $x = 0$) and uniformly on compact rectangles
$[T_1, T_2] \times [\varepsilon, R]$ away from the interface, together with its sharp lower,
upper, and Gaussian quartic-moment corollaries.

## Main declarations

* `TauCeti.PDE.linearTemporalVariance`, `linearTemporalVariance_def`,
  `linearTemporalVariance_zero`, `linearTemporalVariance_nonneg`,
  `linearTemporalVariance_swap_neg`: definition and basic properties.
* `TauCeti.PDE.linearTemporalVariance_eq_at_zero`: exact closed-form identity at $x = 0$.
* `TauCeti.PDE.exists_linearTemporalVariance_asymptotic_uniform_Icc`,
  `TauCeti.PDE.exists_linearTemporalVariance_asymptotic`: uniform and pointwise $O(h^2)$
  asymptotic expansions.
* `TauCeti.PDE.exists_pos_le_linearTemporalVariance`,
  `TauCeti.PDE.exists_linearTemporalVariance_le`,
  `TauCeti.PDE.exists_linearTemporalVariance_le_uniform_Icc`,
  `TauCeti.PDE.exists_linearTemporalVariance_quartic_asymptotic`,
  `TauCeti.PDE.exists_linearTemporalVariance_quartic_asymptotic_uniform_Icc`: short-step lower
  bound, uniform $O(h^{1/2})$ upper bounds, and Gaussian fourth-moment $O(h^{5/2})$ expansions.
-/

@[expose] public section

namespace TauCeti.PDE

open MeasureTheory Real Set

/-! ### Definition and Basic Properties of `linearTemporalVariance` -/

/-- The linear temporal increment variance
$\int_0^{s+h} \int_{\mathbb{R}} (G(s + h - r, x, z) - G(s - r, x, z))^2\,\mathrm{d}z\,\mathrm{d}r$
associated to the Chen–Zili fundamental solution `piecewiseHeatKernel`. -/
noncomputable def linearTemporalVariance (a₁ a₂ ρ₁ ρ₂ s h x : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..(s + h), ∫ z : ℝ,
    (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s + h - r) x z -
      piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s - r) x z) ^ 2

lemma linearTemporalVariance_def (a₁ a₂ ρ₁ ρ₂ s h x : ℝ) :
    linearTemporalVariance a₁ a₂ ρ₁ ρ₂ s h x =
      ∫ r in (0 : ℝ)..(s + h), ∫ z : ℝ,
        (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s + h - r) x z -
          piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s - r) x z) ^ 2 := rfl

@[simp, grind =]
lemma linearTemporalVariance_zero (a₁ a₂ ρ₁ ρ₂ s x : ℝ) :
    linearTemporalVariance a₁ a₂ ρ₁ ρ₂ s 0 x = 0 := by simp [linearTemporalVariance_def]

lemma linearTemporalVariance_nonneg (a₁ a₂ ρ₁ ρ₂ : ℝ) {s h : ℝ} (hsh : 0 ≤ s + h) (x : ℝ) :
    0 ≤ linearTemporalVariance a₁ a₂ ρ₁ ρ₂ s h x :=
  intervalIntegral.integral_nonneg hsh fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

private lemma piecewiseHeatKernel_swap_neg_aux {a₁ a₂ ρ₁ ρ₂ t x y : ℝ} (hy : y ≠ 0) :
    piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y = piecewiseHeatKernel a₂ a₁ ρ₂ ρ₁ t (-x) (-y) := by
  by_cases ht : 0 < t
  · have hβ : piecewiseSkewBeta a₂ a₁ ρ₂ ρ₁ = -piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂ := by
      rw [piecewiseSkewBeta_def, piecewiseSkewBeta_def, ← neg_div]; congr 1 <;> ring
    have hf : ∀ w : ℝ, piecewiseCoord a₂ a₁ (-w) = -piecewiseCoord a₁ a₂ w := fun w ↦ by
      rcases lt_trichotomy w 0 with hw | rfl | hw
      · rw [piecewiseCoord_of_pos (neg_pos.mpr hw), piecewiseCoord_of_nonpos hw.le, neg_div]
      · simp
      · rw [piecewiseCoord_of_nonpos (neg_nonpos.mpr hw.le), piecewiseCoord_of_pos hw, neg_div]
    have hcoeff : piecewiseCoeff a₂ a₁ (-y) = piecewiseCoeff a₁ a₂ y := by
      rcases lt_or_gt_of_ne hy with hy' | hy'
      · rw [piecewiseCoeff_of_pos (neg_pos.mpr hy'), piecewiseCoeff_of_nonpos hy'.le]
      · rw [piecewiseCoeff_of_nonpos (neg_nonpos.mpr hy'.le), piecewiseCoeff_of_pos hy']
    rw [piecewiseHeatKernel_of_pos ht, piecewiseHeatKernel_of_pos ht, hf, hf, hβ,
      Real.sign_neg, abs_neg, abs_neg, hcoeff]
    congr 2; · congr 2; ring
    · ring
  · rw [piecewiseHeatKernel_of_nonpos (not_lt.mp ht), piecewiseHeatKernel_of_nonpos (not_lt.mp ht)]

/-- Left–right reflection invariance of `linearTemporalVariance` exchanging
$(a_1, \rho_1) \leftrightarrow (a_2, \rho_2)$ and negating $x$. -/
theorem linearTemporalVariance_swap_neg (a₁ a₂ ρ₁ ρ₂ s h x : ℝ) :
    linearTemporalVariance a₁ a₂ ρ₁ ρ₂ s h x = linearTemporalVariance a₂ a₁ ρ₂ ρ₁ s h (-x) := by
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [← integral_neg_eq_self (fun z : ℝ ↦ (piecewiseHeatKernel a₂ a₁ ρ₂ ρ₁ (s + h - r) (-x) z -
      piecewiseHeatKernel a₂ a₁ ρ₂ ρ₁ (s - r) (-x) z) ^ 2)]
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ z : ℝ ∂volume, z ≠ 0 by rw [ae_iff]; simp] with z hz
  rw [piecewiseHeatKernel_swap_neg_aux hz, piecewiseHeatKernel_swap_neg_aux hz]

/-! ### Elementary Calculus and Gaussian Integral Helpers -/

private lemma integral_Iic_eq_Ioi_neg (f : ℝ → ℝ) :
    (∫ w in Iic (0 : ℝ), f w) = ∫ y in Ioi (0 : ℝ), f (-y) := by
  simpa only [neg_zero] using (integral_comp_neg_Ioi (0 : ℝ) f).symm

private lemma integral_Ioi_comp_div_pos (h : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ y in Ioi (0 : ℝ), h (y / c)) = c * ∫ u in Ioi (0 : ℝ), h u := by
  simpa only [div_eq_inv_mul, mul_zero, inv_inv, smul_eq_mul] using
    integral_comp_mul_left_Ioi h (0 : ℝ) (inv_pos.mpr hc)

private lemma integral_eq_Iic_add_Ioi {f : ℝ → ℝ}
    (h1 : IntegrableOn f (Iic 0)) (h2 : IntegrableOn f (Ioi 0)) :
    (∫ y : ℝ, f y) = (∫ y in Iic (0 : ℝ), f y) + ∫ y in Ioi (0 : ℝ), f y := by
  rw [← setIntegral_univ, ← Iic_union_Ioi,
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2]

private lemma integral_Ioi_gaussian {b : ℝ} (hb : 0 < b) :
    (∫ w in Ioi (0 : ℝ), Real.exp (-b * w ^ 2)) = Real.sqrt (Real.pi / b) / 2 := by
  have hint := integrable_exp_neg_mul_sq hb
  have hsym : (∫ w in Iic (0 : ℝ), Real.exp (-b * w ^ 2)) =
      ∫ w in Ioi (0 : ℝ), Real.exp (-b * w ^ 2) := by
    rw [integral_Iic_eq_Ioi_neg]; simp only [neg_sq]
  linarith [integral_eq_Iic_add_Ioi hint.integrableOn hint.integrableOn, integral_gaussian b]

private lemma exp_mul_exp_quad {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (t : ℝ) :
    Real.exp (-(t ^ 2) / (2 * u)) * Real.exp (-(t ^ 2) / (2 * v)) =
      Real.exp (-((u + v) / (2 * u * v)) * t ^ 2) := by
  rw [← Real.exp_add]; congr 1; field_simp [hu.ne', hv.ne']; ring

private lemma inv_mul_sqrt_eq_inv_sqrt {c : ℝ} (hc : 0 < c) : c⁻¹ * Real.sqrt c = (Real.sqrt c)⁻¹ :=
  mul_right_cancel₀ (Real.sqrt_pos.mpr hc).ne' <| by
    rw [mul_assoc, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne',
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne']

private lemma sqrt_uv_factor {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (2 * Real.pi * Real.sqrt u * Real.sqrt v)⁻¹ *
      Real.sqrt (2 * Real.pi * u * v / (u + v)) = (Real.sqrt (2 * Real.pi * (u + v)))⁻¹ := by
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity) (u + v)]
  nth_rw 1 [← Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
    (Real.sqrt_pos.mpr hu).ne', (Real.sqrt_pos.mpr hv).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < u + v)).ne']

private lemma inv_pow_sqrt_mul_exp_neg_div_le {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (n : ℕ) :
    (u ^ n * Real.sqrt u)⁻¹ * Real.exp (-c / u) ≤
      ((Nat.factorial (n + 1) : ℝ) + 1) / (c ^ n * Real.sqrt c) := by
  set x := c / u; have hx : 0 < x := div_pos hc hu
  have hpow : x ^ ((n : ℝ) + 1 / 2) * Real.exp (-x) ≤ (Nat.factorial (n + 1) : ℝ) + 1 := by
    by_cases hx1 : x ≤ 1
    · have := Real.rpow_le_one hx.le hx1 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1 / 2)
      have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [Real.rpow_nonneg hx.le ((n : ℝ) + 1 / 2), Real.exp_pos (-x),
        (Nat.cast_nonneg (Nat.factorial (n + 1)) : (0 : ℝ) ≤ _)]
    · have hle1 : x ^ ((n : ℝ) + 1 / 2) ≤ x ^ (n + 1) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) (by push_cast; linarith)
      have hle2 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1)))).mp
        (Real.pow_div_factorial_le_exp x hx.le (n + 1))
      have hxn : x ^ (n + 1) * Real.exp (-x) ≤ (Nat.factorial (n + 1) : ℝ) :=
        (mul_le_mul_of_nonneg_right hle2 (Real.exp_pos _).le).trans_eq (by
          rw [mul_comm (Real.exp x), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            mul_one])
      linarith [mul_le_mul_of_nonneg_right hle1 (Real.exp_pos (-x)).le]
  have hrew : (u ^ n * Real.sqrt u)⁻¹ = (c ^ n * Real.sqrt c)⁻¹ * x ^ ((n : ℝ) + 1 / 2) := by
    rw [Real.rpow_add hx, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    simp only [x]; rw [div_pow, Real.sqrt_div hc.le]
    field_simp [hc.ne', hu.ne', (Real.sqrt_pos.mpr hc).ne', (Real.sqrt_pos.mpr hu).ne']
  rw [hrew, show -c / u = -x by simp only [x]; ring, mul_assoc,
    show ((Nat.factorial (n + 1) : ℝ) + 1) / (c ^ n * Real.sqrt c) =
      (c ^ n * Real.sqrt c)⁻¹ * ((Nat.factorial (n + 1) : ℝ) + 1) by ring]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma abs_sqrt_second_diff_le {s h : ℝ} (hs : 0 < s) (hh : 0 ≤ h) :
    |Real.sqrt (s + h) + Real.sqrt s - 2 * Real.sqrt (s + h / 2)| ≤
      h ^ 2 / (8 * s * Real.sqrt s) := by
  set a := Real.sqrt (s + h); set b := Real.sqrt s; set c := Real.sqrt (s + h / 2)
  have ha := Real.sqrt_pos.mpr (by linarith : 0 < s + h)
  have hb := Real.sqrt_pos.mpr hs; have hc := Real.sqrt_pos.mpr (by linarith : 0 < s + h / 2)
  have h1 : a + b - 2 * c = -((a - b) ^ 2 / (a + b + 2 * c)) := by
    field_simp [show a + b + 2 * c ≠ 0 by positivity]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ s + h), Real.sq_sqrt hs.le,
      Real.sq_sqrt (by linarith : 0 ≤ s + h / 2)]
  have hab : a - b = h / (a + b) := by
    field_simp [show a + b ≠ 0 by positivity]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ s + h), Real.sq_sqrt hs.le]
  rw [h1, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity)), hab, div_pow, div_div]
  have hba : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have hbc : b ≤ c := Real.sqrt_le_sqrt (by linarith)
  refine div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) ?_
  have : 4 * b ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  have : 16 * b ^ 3 ≤ (a + b) ^ 2 * (a + b + 2 * c) := by nlinarith
  nlinarith [Real.sq_sqrt hs.le]

private lemma intervalIntegrable_rpow_neg_half {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume u v :=
  (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).mono_set
    (uIcc_subset_uIcc_right (by rw [uIcc_of_le (hu.trans huv)]; exact ⟨hu, huv⟩))

private lemma intervalIntegrable_add_rpow_neg_half {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    IntervalIntegrable (fun r : ℝ ↦ (r + c) ^ (-(1 / 2 : ℝ))) volume 0 s := by
  simpa only [sub_self, add_sub_cancel_right] using
    (intervalIntegrable_rpow_neg_half hc (by linarith : c ≤ s + c)).comp_add_right c

private lemma inv_two_sqrt_pi_mul_eq {t : ℝ} (ht : 0 < t) :
    (2 * Real.sqrt (Real.pi * t))⁻¹ = (2 * Real.sqrt Real.pi)⁻¹ * t ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_mul Real.pi_pos.le, mul_inv, mul_inv, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  ring

private lemma inv_sqrt_two_pi_two_mul_eq {t : ℝ} (ht : 0 < t) :
    (Real.sqrt (2 * Real.pi * (2 * t)))⁻¹ = (2 * Real.sqrt Real.pi)⁻¹ * t ^ (-(1 / 2 : ℝ)) := by
  rw [show 2 * Real.pi * (2 * t) = (2 ^ 2) * (Real.pi * t) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact inv_two_sqrt_pi_mul_eq ht

private lemma integrable_piecewiseHeatKernel_mul {a₁ a₂ ρ₁ ρ₂ u v : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hu : 0 < u) (hv : 0 < v) (x : ℝ) :
    Integrable fun z : ℝ ↦
      piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z * piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v x z := by
  refine ((integrable_piecewiseHeatKernel_sq ha₁ ha₂ hρ₁ hρ₂ hu x).add
    (integrable_piecewiseHeatKernel_sq ha₁ ha₂ hρ₁ hρ₂ hv x)).mono'
    ((measurable_piecewiseHeatKernel_right a₁ a₂ ρ₁ ρ₂ u x).mul
      (measurable_piecewiseHeatKernel_right a₁ a₂ ρ₁ ρ₂ v x)).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (piecewiseHeatKernel_nonneg ha₁ ha₂ hρ₁ hρ₂ _ _ _)
    (piecewiseHeatKernel_nonneg ha₁ ha₂ hρ₁ hρ₂ _ _ _))]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z -
    piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v x z)]

private lemma integral_piecewiseHeatKernel_sub_sq_expand {a₁ a₂ ρ₁ ρ₂ u v : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hu : 0 < u) (hv : 0 < v) (x : ℝ) :
    (∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z -
        piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v x z) ^ 2) =
      (∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z) ^ 2) +
        (∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v x z) ^ 2) -
        2 * ∫ z : ℝ, piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z *
          piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v x z := by
  have h1 := integrable_piecewiseHeatKernel_sq ha₁ ha₂ hρ₁ hρ₂ hu x
  have h2 := integrable_piecewiseHeatKernel_sq ha₁ ha₂ hρ₁ hρ₂ hv x
  have h12 : Integrable fun z : ℝ ↦ (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z) ^ 2 +
      (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v x z) ^ 2 := h1.add h2
  rw [show (fun z : ℝ ↦ (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z -
      piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v x z) ^ 2) = fun z : ℝ ↦
      ((piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z) ^ 2 + (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v x z) ^ 2) -
        2 * (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z * piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v x z) from
      funext fun _ ↦ by ring,
    integral_sub h12 ((integrable_piecewiseHeatKernel_mul ha₁ ha₂ hρ₁ hρ₂ hu hv x).const_mul 2),
    integral_add h1 h2, integral_const_mul]

/-! ### Splitting the Variance Integral and Evaluating the Homogeneous Model -/

private lemma linearTemporalVariance_split {a₁ a₂ ρ₁ ρ₂ s h : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hs : 0 ≤ s) (hh : 0 ≤ h) (x : ℝ) :
    linearTemporalVariance a₁ a₂ ρ₁ ρ₂ s h x =
      (∫ r in (0 : ℝ)..h, ∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ r x z) ^ 2) +
        ∫ r in (0 : ℝ)..s, ∫ z : ℝ,
          (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (r + h) x z -
            piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ r x z) ^ 2 := by
  rw [linearTemporalVariance_def]
  obtain ⟨C, _, hbound⟩ := integral_piecewiseHeatKernel_sq_le_rpow ha₁ ha₂ hρ₁ hρ₂
  set F : ℝ → ℝ := fun r ↦ ∫ z : ℝ,
    (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s + h - r) x z -
      piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s - r) x z) ^ 2
  have hmeas_F : StronglyMeasurable F :=
    ((((measurable_piecewiseHeatKernel_prod a₁ a₂ ρ₁ ρ₂ x).comp
        ((measurable_const.sub measurable_fst).prodMk measurable_snd)).sub
      ((measurable_piecewiseHeatKernel_prod a₁ a₂ ρ₁ ρ₂ x).comp
        ((measurable_const.sub measurable_fst).prodMk measurable_snd))).pow_const
      2).stronglyMeasurable.integral_prod_right'
  have hint_left : IntervalIntegrable F volume 0 s := by
    have hdom1 : IntervalIntegrable (fun r : ℝ ↦ (s + h - r) ^ (-(1 / 2 : ℝ))) volume 0 s := by
      simpa only [sub_self, add_sub_cancel_right] using
        ((intervalIntegrable_rpow_neg_half hh (by linarith : h ≤ s + h)).comp_sub_left (s + h)).symm
    have hdom2 : IntervalIntegrable (fun r : ℝ ↦ (s - r) ^ (-(1 / 2 : ℝ))) volume 0 s := by
      simpa only [sub_self, sub_zero] using
        ((intervalIntegrable_rpow_neg_half le_rfl hs).comp_sub_left s).symm
    have hdom := (hdom1.add hdom2).const_mul (2 * C * (2 * Real.sqrt Real.pi)⁻¹)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs] at hdom ⊢
    refine hdom.mono' hmeas_F.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      integral_piecewiseHeatKernel_sub_sq_expand ha₁ ha₂ hρ₁ hρ₂ (by linarith [hr.2])
        (by linarith [hr.2]) x]
    linarith [hbound (s + h - r) (by linarith [hr.2]) x, hbound (s - r) (by linarith [hr.2]) x,
      integral_nonneg (μ := volume) fun z ↦ mul_nonneg
        (piecewiseHeatKernel_nonneg ha₁ ha₂ hρ₁ hρ₂ (s + h - r) x z)
        (piecewiseHeatKernel_nonneg ha₁ ha₂ hρ₁ hρ₂ (s - r) x z),
      integral_nonneg (μ := volume) fun z ↦
        sq_nonneg (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s + h - r) x z),
      integral_nonneg (μ := volume) fun z ↦ sq_nonneg (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s - r) x z)]
  have hint_right : IntervalIntegrable F volume s (s + h) := by
    have hdom : IntervalIntegrable (fun r : ℝ ↦ (s + h - r) ^ (-(1 / 2 : ℝ))) volume s (s + h) := by
      simpa only [add_sub_cancel_right, sub_zero] using
        ((intervalIntegrable_rpow_neg_half le_rfl hh).comp_sub_left (s + h)).symm
    have hdom' := hdom.const_mul (C * (2 * Real.sqrt Real.pi)⁻¹)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)] at hdom' ⊢
    refine hdom'.mono' hmeas_F.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hzero : ∀ z, piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s - r) x z = 0 :=
      fun z ↦ piecewiseHeatKernel_of_nonpos (by linarith [hr.1]) x z
    simpa only [F, hzero, sub_zero] using hbound (s + h - r) (by linarith [hr.2]) x
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right, add_comm]
  congr 1
  · rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_fun measurableSet_Ioc
      (g := fun r ↦ ∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s + h - r) x z) ^ 2) fun r hr ↦ by
        have hzero : ∀ z, piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (s - r) x z = 0 :=
          fun z ↦ piecewiseHeatKernel_of_nonpos (by linarith [hr.1]) x z
        simp only [F, hzero, sub_zero],
      ← intervalIntegral.integral_of_le (by linarith)]
    simpa only [sub_self, add_sub_cancel_left] using intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ ∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z) ^ 2) (s + h)
      (a := s) (b := s + h)
  · have hsub := intervalIntegral.integral_comp_sub_left
      (fun r : ℝ ↦ ∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (r + h) x z -
        piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ r x z) ^ 2) s (a := 0) (b := s)
    simp only [sub_self, sub_zero] at hsub; rw [← hsub]
    exact intervalIntegral.integral_congr fun r _ ↦ integral_congr_ae (.of_forall fun z ↦ by
      rw [show s - r + h = s + h - r by ring])

private lemma homogeneous_kernel_profile_props {s h : ℝ} (hs : 0 < s) (hh : 0 ≤ h) :
    IntervalIntegrable (fun r : ℝ ↦ (2 * Real.sqrt (Real.pi * r))⁻¹) volume 0 h ∧
      IntervalIntegrable (fun r : ℝ ↦ (2 * Real.sqrt (Real.pi * (r + h)))⁻¹ +
        (2 * Real.sqrt (Real.pi * r))⁻¹ - 2 * (Real.sqrt (2 * Real.pi * (2 * r + h)))⁻¹)
        volume 0 s ∧
      (∫ r in (0 : ℝ)..h, (2 * Real.sqrt (Real.pi * r))⁻¹) +
        (∫ r in (0 : ℝ)..s, ((2 * Real.sqrt (Real.pi * (r + h)))⁻¹ +
          (2 * Real.sqrt (Real.pi * r))⁻¹ - 2 * (Real.sqrt (2 * Real.pi * (2 * r + h)))⁻¹)) =
        Real.sqrt (2 / Real.pi) * Real.sqrt h + (Real.sqrt Real.pi)⁻¹ *
          (Real.sqrt (s + h) + Real.sqrt s - 2 * Real.sqrt (s + h / 2)) := by
  have hrew2 : ∀ r : ℝ, 0 < r → (2 * Real.sqrt (Real.pi * (r + h)))⁻¹ +
      (2 * Real.sqrt (Real.pi * r))⁻¹ - 2 * (Real.sqrt (2 * Real.pi * (2 * r + h)))⁻¹ =
      (2 * Real.sqrt Real.pi)⁻¹ * ((r + h) ^ (-(1 / 2 : ℝ)) + r ^ (-(1 / 2 : ℝ)) -
        2 * (r + h / 2) ^ (-(1 / 2 : ℝ))) := fun r hr ↦ by
    rw [inv_two_sqrt_pi_mul_eq (by linarith), inv_two_sqrt_pi_mul_eq hr,
      show 2 * r + h = 2 * (r + h / 2) by ring, inv_sqrt_two_pi_two_mul_eq (by linarith)]; ring
  have ha := intervalIntegrable_add_rpow_neg_half hh hs.le
  have hb := intervalIntegrable_rpow_neg_half le_rfl hs.le
  have hc := (intervalIntegrable_add_rpow_neg_half (by linarith : 0 ≤ h / 2) hs.le).const_mul 2
  refine ⟨?_, ?_, ?_⟩
  · have h0 := (intervalIntegrable_rpow_neg_half le_rfl hh).const_mul (2 * Real.sqrt Real.pi)⁻¹
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh] at h0 ⊢
    exact h0.congr_fun (fun r hr ↦ (inv_two_sqrt_pi_mul_eq hr.1).symm) measurableSet_Ioc
  · have h0 := ((ha.add hb).sub hc).const_mul (2 * Real.sqrt Real.pi)⁻¹
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le] at h0 ⊢
    exact h0.congr_fun (fun r hr ↦ (hrew2 r hr.1).symm) measurableSet_Ioc
  · have heval : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        (∫ t in a..b, t ^ (-(1 / 2 : ℝ))) = 2 * (Real.sqrt b - Real.sqrt a) := fun a b ha' hab ↦ by
      have hev : ∀ u : ℝ, (∫ t in (0 : ℝ)..u, t ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt u := fun u ↦ by
        rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
          show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
          ← Real.sqrt_eq_rpow]; ring
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_rpow_neg_half le_rfl ha') (intervalIntegrable_rpow_neg_half ha' hab),
        hev b, hev a]
    have hI1 : (∫ r in (0 : ℝ)..h, (2 * Real.sqrt (Real.pi * r))⁻¹) =
        (Real.sqrt Real.pi)⁻¹ * Real.sqrt h := by
      rw [intervalIntegral.integral_of_le hh,
        setIntegral_congr_fun measurableSet_Ioc (fun r hr ↦ inv_two_sqrt_pi_mul_eq hr.1),
        ← intervalIntegral.integral_of_le hh, intervalIntegral.integral_const_mul,
        heval 0 h le_rfl hh, Real.sqrt_zero, sub_zero]; ring
    have hI2 : (∫ r in (0 : ℝ)..s, ((2 * Real.sqrt (Real.pi * (r + h)))⁻¹ +
        (2 * Real.sqrt (Real.pi * r))⁻¹ - 2 * (Real.sqrt (2 * Real.pi * (2 * r + h)))⁻¹)) =
        (Real.sqrt Real.pi)⁻¹ * ((Real.sqrt (s + h) - Real.sqrt h) + Real.sqrt s -
          2 * (Real.sqrt (s + h / 2) - Real.sqrt (h / 2))) := by
      rw [intervalIntegral.integral_of_le hs.le,
        setIntegral_congr_fun measurableSet_Ioc (fun r hr ↦ hrew2 r hr.1),
        ← intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (ha.add hb) hc, intervalIntegral.integral_add ha hb,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) h,
        intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (h / 2),
        zero_add, zero_add, heval h (s + h) hh (by linarith), heval 0 s le_rfl hs.le,
        heval (h / 2) (s + h / 2) (by linarith) (by linarith), Real.sqrt_zero, sub_zero]; ring
    rw [hI1, hI2, show Real.sqrt (2 / Real.pi) = (Real.sqrt Real.pi)⁻¹ * Real.sqrt 2 by
      rw [Real.sqrt_div (by norm_num), div_eq_inv_mul]]
    have h2sqrt : 2 * Real.sqrt (h / 2) = Real.sqrt 2 * Real.sqrt h := by
      rw [Real.sqrt_div hh 2, ← mul_div_assoc]
      nth_rw 1 [← Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    linear_combination (Real.sqrt Real.pi)⁻¹ * h2sqrt

/-! ### Exact Spatial Gram Kernel Decomposition ($x \ge 0$) and Interface Identity ($x = 0$) -/

private lemma integral_cross_sum_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a : ℝ) :
    (∫ w in Ioi (0 : ℝ), (Real.exp (-((w - a) ^ 2) / (2 * u) - ((w + a) ^ 2) / (2 * v)) +
        Real.exp (-((w + a) ^ 2) / (2 * u) - ((w - a) ^ 2) / (2 * v)))) =
      Real.sqrt (2 * Real.pi * u * v / (u + v)) * Real.exp (-2 * a ^ 2 / (u + v)) := by
  set α := (u + v) / (2 * u * v); set c := a * (v - u) / (u + v)
  have hint1 : Integrable fun w : ℝ ↦ Real.exp (-α * (w - c) ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < α)).comp_sub_right c
  rw [show (fun w : ℝ ↦ Real.exp (-((w - a) ^ 2) / (2 * u) - ((w + a) ^ 2) / (2 * v)) +
        Real.exp (-((w + a) ^ 2) / (2 * u) - ((w - a) ^ 2) / (2 * v))) =
      fun w ↦ Real.exp (-2 * a ^ 2 / (u + v)) *
        (Real.exp (-α * (w - c) ^ 2) + Real.exp (-α * (-w - c) ^ 2)) from funext fun w ↦ by
      rw [mul_add, ← Real.exp_add, ← Real.exp_add]
      congr 1 <;> (congr 1; simp only [α, c]; field_simp; ring),
    integral_const_mul, integral_add hint1.integrableOn hint1.comp_neg.integrableOn,
    ← integral_Iic_eq_Ioi_neg (fun w : ℝ ↦ Real.exp (-α * (w - c) ^ 2)),
    add_comm (∫ w in Ioi (0 : ℝ), _) (∫ w in Iic (0 : ℝ), _),
    ← integral_eq_Iic_add_Ioi hint1.integrableOn hint1.integrableOn,
    integral_sub_right_eq_self (fun w : ℝ ↦ Real.exp (-α * w ^ 2)) c, integral_gaussian, mul_comm]
  congr 2; simp only [α]; field_simp

private noncomputable def qPlus (a u v : ℝ) : ℝ :=
  (2 * Real.pi * Real.sqrt u * Real.sqrt v)⁻¹ *
    ∫ y in Ioi (0 : ℝ), Real.exp (-((y + a) ^ 2) / (2 * u)) * Real.exp (-((y + a) ^ 2) / (2 * v))

private noncomputable def xTerm (a u v : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * (u + v)))⁻¹ * Real.exp (-2 * a ^ 2 / (u + v))

private lemma gram_decomposition_nonneg {a₁ a₂ ρ₁ ρ₂ u v x : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hu : 0 < u) (hv : 0 < v) (hx : 0 ≤ x) :
    (∫ z : ℝ, piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z *
      piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v x z) =
      (Real.sqrt a₂)⁻¹ * (Real.sqrt (2 * Real.pi * (u + v)))⁻¹ +
        ((1 - piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂) ^ 2 / Real.sqrt a₁ +
          ((piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂) ^ 2 - 1) / Real.sqrt a₂) *
          qPlus (x / Real.sqrt a₂) u v +
        piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂ / Real.sqrt a₂ * xTerm (x / Real.sqrt a₂) u v := by
  set β := piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂; set a := x / Real.sqrt a₂; set b := (u + v) / (2 * u * v)
  have hs₁ := Real.sqrt_pos.mpr ha₁; have hs₂ := Real.sqrt_pos.mpr ha₂
  have ha_nn : 0 ≤ a := div_nonneg hx hs₂.le; have hb : 0 < b := by positivity
  have hfx : piecewiseCoord a₁ a₂ x = a := by
    rcases hx.eq_or_lt with rfl | hx'; · simp [a]
    · exact piecewiseCoord_of_pos hx'
  have hnorm : (Real.sqrt (2 * Real.pi * u))⁻¹ * (Real.sqrt (2 * Real.pi * v))⁻¹ =
      (2 * Real.pi * Real.sqrt u * Real.sqrt v)⁻¹ := by
    rw [← mul_inv, Real.sqrt_mul (by positivity) u, Real.sqrt_mul (by positivity) v]
    congr 1; linear_combination
      Real.sqrt u * Real.sqrt v * Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have hfac := sqrt_uv_factor hu hv
  have hsqinv : ∀ {c : ℝ}, 0 < c → (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ = c⁻¹ :=
    fun hc ↦ by rw [← mul_inv, Real.mul_self_sqrt hc.le]
  have hint_shift : ∀ c : ℝ, Integrable fun w : ℝ ↦
      Real.exp (-((w - c) ^ 2) / (2 * u)) * Real.exp (-((w - c) ^ 2) / (2 * v)) := fun c ↦
    ((integrable_exp_neg_mul_sq hb).comp_sub_right c).congr (.of_forall fun w ↦
      (exp_mul_exp_quad hu hv (w - c)).symm)
  have hint_cross : Integrable fun w : ℝ ↦
      Real.exp (-((w - a) ^ 2) / (2 * u) - ((w + a) ^ 2) / (2 * v)) +
        Real.exp (-((w + a) ^ 2) / (2 * u) - ((w - a) ^ 2) / (2 * v)) := by
    set c := a * (v - u) / (u + v)
    have h1 := ((integrable_exp_neg_mul_sq hb).comp_sub_right c).const_mul
      (Real.exp (-2 * a ^ 2 / (u + v)))
    refine (h1.add h1.comp_neg).congr (.of_forall fun w ↦ ?_)
    change Real.exp (-2 * a ^ 2 / (u + v)) * Real.exp (-b * (w - c) ^ 2) +
      Real.exp (-2 * a ^ 2 / (u + v)) * Real.exp (-b * (-w - c) ^ 2) = _
    rw [← Real.exp_add, ← Real.exp_add]; congr 1 <;> (congr 1; simp only [b, c]; field_simp; ring)
  have hint_prod := integrable_piecewiseHeatKernel_mul ha₁ ha₂ hρ₁ hρ₂ hu hv x
  rw [integral_eq_Iic_add_Ioi hint_prod.integrableOn hint_prod.integrableOn]
  have hL : (∫ z in Iic (0 : ℝ), piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z *
      piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v x z) = (1 - β) ^ 2 / Real.sqrt a₁ * qPlus a u v := by
    rw [integral_Iic_eq_integral_Iio, setIntegral_congr_fun measurableSet_Iio
      (g := fun z : ℝ ↦ (2 * Real.pi * Real.sqrt u * Real.sqrt v)⁻¹ * a₁⁻¹ * (1 - β) ^ 2 *
        (Real.exp (-((-(z / Real.sqrt a₁) + a) ^ 2) / (2 * u)) *
          Real.exp (-((-(z / Real.sqrt a₁) + a) ^ 2) / (2 * v)))) fun z hz ↦ by
      rw [piecewiseHeatKernel_of_pos_of_neg hu hz, piecewiseHeatKernel_of_pos_of_neg hv hz, hfx,
        abs_of_nonneg ha_nn, abs_of_neg (div_neg_of_neg_of_pos hz hs₁),
        show a - z / Real.sqrt a₁ = -(z / Real.sqrt a₁) + a by ring,
        show a + -(z / Real.sqrt a₁) = -(z / Real.sqrt a₁) + a by ring, ← hnorm, ← hsqinv ha₁]
      ring, ← integral_Iic_eq_integral_Iio, integral_const_mul, integral_Iic_eq_Ioi_neg]
    simp only [neg_div, neg_neg]
    rw [integral_Ioi_comp_div_pos
      (fun y ↦ Real.exp (-((y + a) ^ 2 / (2 * u))) * Real.exp (-((y + a) ^ 2 / (2 * v)))) hs₁]
    simp only [← neg_div]
    calc _ = (1 - β) ^ 2 * (a₁⁻¹ * Real.sqrt a₁) * qPlus a u v := by simp only [qPlus]; ring
      _ = _ := by rw [inv_mul_sqrt_eq_inv_sqrt ha₁]; ring
  have hR : (∫ z in Ioi (0 : ℝ), piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u x z *
      piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v x z) =
      (Real.sqrt a₂)⁻¹ * (Real.sqrt (2 * Real.pi * (u + v)))⁻¹ +
        (β ^ 2 - 1) / Real.sqrt a₂ * qPlus a u v + β / Real.sqrt a₂ * xTerm a u v := by
    set g1 : ℝ → ℝ := fun w ↦ Real.exp (-((w - a) ^ 2) / (2 * u)) *
      Real.exp (-((w - a) ^ 2) / (2 * v))
    set g2 : ℝ → ℝ := fun w ↦ β ^ 2 * (Real.exp (-((w + a) ^ 2) / (2 * u)) *
      Real.exp (-((w + a) ^ 2) / (2 * v)))
    set g3 : ℝ → ℝ := fun w ↦ β * (Real.exp (-((w - a) ^ 2) / (2 * u) - ((w + a) ^ 2) / (2 * v)) +
      Real.exp (-((w + a) ^ 2) / (2 * u) - ((w - a) ^ 2) / (2 * v)))
    have hi1 : IntegrableOn g1 (Ioi 0) := (hint_shift a).integrableOn
    have hi2 : IntegrableOn g2 (Ioi 0) :=
      (((hint_shift (-a)).const_mul (β ^ 2)).integrableOn).congr_fun
        (fun w _ ↦ by dsimp only [g2]; rw [sub_neg_eq_add]) measurableSet_Ioi
    have hi12 : IntegrableOn (fun w : ℝ ↦ g1 w + g2 w) (Ioi 0) := hi1.add hi2
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun z : ℝ ↦ (2 * Real.pi * Real.sqrt u * Real.sqrt v)⁻¹ * a₂⁻¹ *
        ((g1 (z / Real.sqrt a₂) + g2 (z / Real.sqrt a₂)) + g3 (z / Real.sqrt a₂))) fun z hz ↦ by
        dsimp only [g1, g2, g3]
        rw [piecewiseHeatKernel_of_pos_of_pos hu hz, piecewiseHeatKernel_of_pos_of_pos hv hz, hfx]
        set w := z / Real.sqrt a₂
        have he : ∀ p q r : ℝ, Real.exp (p - q / r) = Real.exp p * Real.exp (-q / r) :=
          fun p q r ↦ by rw [← Real.exp_add]; congr 1; ring
        rw [abs_of_nonneg ha_nn, abs_of_pos (div_pos hz hs₂), show a + w = w + a by ring,
          show (a - w) ^ 2 = (w - a) ^ 2 by ring, he, he, ← hnorm, ← hsqinv ha₂]
        simp only [β]; ring,
      integral_const_mul, integral_Ioi_comp_div_pos (fun w ↦ (g1 w + g2 w) + g3 w) hs₂,
      integral_add hi12 (hint_cross.const_mul β).integrableOn, integral_add hi1 hi2]
    have hgauss_full : (2 * Real.pi * Real.sqrt u * Real.sqrt v)⁻¹ * (∫ w : ℝ, g1 w) =
        (Real.sqrt (2 * Real.pi * (u + v)))⁻¹ := by
      rw [show g1 = fun w : ℝ ↦ Real.exp (-b * (w - a) ^ 2) from funext fun w ↦
          exp_mul_exp_quad hu hv (w - a),
        integral_sub_right_eq_self (fun w : ℝ ↦ Real.exp (-b * w ^ 2)) a, integral_gaussian,
        show Real.pi / b = 2 * Real.pi * u * v / (u + v) by simp only [b]; field_simp]; exact hfac
    have hsplit : (∫ w in Ioi (0 : ℝ), g1 w) = (∫ w : ℝ, g1 w) - ∫ y in Ioi (0 : ℝ),
        Real.exp (-((y + a) ^ 2) / (2 * u)) * Real.exp (-((y + a) ^ 2) / (2 * v)) := by
      have hneg : (∫ w in Iic (0 : ℝ), g1 w) = ∫ y in Ioi (0 : ℝ),
          Real.exp (-((y + a) ^ 2) / (2 * u)) * Real.exp (-((y + a) ^ 2) / (2 * v)) := by
        rw [integral_Iic_eq_Ioi_neg]
        exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
          dsimp only [g1]; rw [show (-y - a) ^ 2 = (y + a) ^ 2 by ring]
      linarith [integral_eq_Iic_add_Ioi (hint_shift a).integrableOn (hint_shift a).integrableOn]
    have hg3 : (∫ w in Ioi (0 : ℝ), g3 w) =
        β * (Real.sqrt (2 * Real.pi * u * v / (u + v)) * Real.exp (-2 * a ^ 2 / (u + v))) := by
      rw [show (∫ w in Ioi (0 : ℝ), g3 w) = β * ∫ w in Ioi (0 : ℝ), _ from integral_const_mul _ _,
        integral_cross_sum_eq hu hv a]
    rw [hsplit, show (∫ w in Ioi (0 : ℝ), g2 w) = β ^ 2 * ∫ y in Ioi (0 : ℝ),
      Real.exp (-((y + a) ^ 2) / (2 * u)) * Real.exp (-((y + a) ^ 2) / (2 * v)) from
      integral_const_mul _ _, hg3]
    calc _ = (a₂⁻¹ * Real.sqrt a₂) * ((2 * Real.pi * Real.sqrt u * Real.sqrt v)⁻¹ *
            (∫ w : ℝ, g1 w)) + (β ^ 2 - 1) * (a₂⁻¹ * Real.sqrt a₂) * qPlus a u v +
          β * (a₂⁻¹ * Real.sqrt a₂) * (((2 * Real.pi * Real.sqrt u * Real.sqrt v)⁻¹ *
            Real.sqrt (2 * Real.pi * u * v / (u + v))) * Real.exp (-2 * a ^ 2 / (u + v))) := by
          simp only [qPlus]; ring
      _ = _ := by rw [inv_mul_sqrt_eq_inv_sqrt ha₂, hgauss_full, hfac]; simp only [xTerm]; ring
  rw [hL, hR]; ring

private lemma integral_piecewiseHeatKernel_mul_zero {a₁ a₂ ρ₁ ρ₂ u v : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hu : 0 < u) (hv : 0 < v) :
    (∫ z : ℝ, piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ u 0 z *
      piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ v 0 z) =
      piecewiseInterfaceEta a₁ a₂ ρ₁ ρ₂ / Real.sqrt a₁ *
        (Real.sqrt (2 * Real.pi * (u + v)))⁻¹ := by
  rw [gram_decomposition_nonneg ha₁ ha₂ hρ₁ hρ₂ hu hv le_rfl]
  simp only [zero_div, qPlus, xTerm, add_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero,
    mul_one]
  set b := (u + v) / (2 * u * v)
  have hI : (∫ y in Ioi (0 : ℝ), Real.exp (-(y ^ 2) / (2 * u)) * Real.exp (-(y ^ 2) / (2 * v))) =
      Real.sqrt (2 * Real.pi * u * v / (u + v)) / 2 := by
    rw [show (fun y : ℝ ↦ Real.exp (-(y ^ 2) / (2 * u)) * Real.exp (-(y ^ 2) / (2 * v))) =
      fun y ↦ Real.exp (-b * y ^ 2) from funext fun y ↦ exp_mul_exp_quad hu hv y,
      integral_Ioi_gaussian (by positivity : 0 < b)]; congr 2; simp only [b]; field_simp
  rw [hI, ← mul_div_assoc, sqrt_uv_factor hu hv, piecewiseInterfaceEta_def, Real.sqrt_div ha₁.le a₂]
  field_simp [(Real.sqrt_pos.mpr ha₁).ne', (Real.sqrt_pos.mpr ha₂).ne']; ring

/-- Exact closed-form evaluation of `linearTemporalVariance` at the interface $x = 0$:
$\mathrm{Var}(s, h, 0) = \sqrt{2 \tau(0) / (\pi A(0))}\sqrt{h} +
\frac{\eta}{\sqrt{\pi a_1}}(\sqrt{s + h} + \sqrt{s} - 2\sqrt{s + h / 2})$. -/
theorem linearTemporalVariance_eq_at_zero {a₁ a₂ ρ₁ ρ₂ s h : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hs : 0 < s) (hh : 0 ≤ h) :
    linearTemporalVariance a₁ a₂ ρ₁ ρ₂ s h 0 =
      Real.sqrt (2 * piecewiseInterfaceTau a₁ a₂ ρ₁ ρ₂ 0 /
          (Real.pi * piecewiseCoeff a₁ a₂ 0)) * Real.sqrt h +
        piecewiseInterfaceEta a₁ a₂ ρ₁ ρ₂ / Real.sqrt (Real.pi * a₁) *
          (Real.sqrt (s + h) + Real.sqrt s - 2 * Real.sqrt (s + h / 2)) := by
  rw [linearTemporalVariance_split ha₁ ha₂ hρ₁ hρ₂ hs.le hh 0]
  set η := piecewiseInterfaceEta a₁ a₂ ρ₁ ρ₂; have hη := piecewiseInterfaceEta_pos ha₁ ha₂ hρ₁ hρ₂
  have hdiag : ∀ r : ℝ, 0 < r → (∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ r 0 z) ^ 2) =
      η / Real.sqrt a₁ * (2 * Real.sqrt (Real.pi * r))⁻¹ := fun r hr ↦ by
    simp_rw [sq]; rw [integral_piecewiseHeatKernel_mul_zero ha₁ ha₂ hρ₁ hρ₂ hr hr,
      show 2 * Real.pi * (r + r) = (2 ^ 2) * (Real.pi * r) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hdiff : ∀ r : ℝ, 0 < r →
      (∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (r + h) 0 z -
        piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ r 0 z) ^ 2) =
        η / Real.sqrt a₁ * ((2 * Real.sqrt (Real.pi * (r + h)))⁻¹ +
          (2 * Real.sqrt (Real.pi * r))⁻¹ -
          2 * (Real.sqrt (2 * Real.pi * (2 * r + h)))⁻¹) := fun r hr ↦ by
    rw [integral_piecewiseHeatKernel_sub_sq_expand ha₁ ha₂ hρ₁ hρ₂ (by linarith) hr 0,
      hdiag (r + h) (by linarith), hdiag r hr,
      integral_piecewiseHeatKernel_mul_zero ha₁ ha₂ hρ₁ hρ₂ (by linarith) hr,
      show r + h + r = 2 * r + h by ring]; ring
  rw [intervalIntegral.integral_of_le hh,
    setIntegral_congr_fun measurableSet_Ioc (fun r hr ↦ hdiag r hr.1),
    ← intervalIntegral.integral_of_le hh, intervalIntegral.integral_of_le hs.le,
    setIntegral_congr_fun measurableSet_Ioc (fun r hr ↦ hdiff r hr.1),
    ← intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← mul_add, (homogeneous_kernel_profile_props hs hh).2.2,
    piecewiseInterfaceTau_zero, piecewiseCoeff_of_nonpos le_rfl, mul_add, ← mul_assoc, ← mul_assoc,
    show η / Real.sqrt a₁ * Real.sqrt (2 / Real.pi) = Real.sqrt (2 * η ^ 2 / (Real.pi * a₁)) by
      rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * η ^ 2),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul Real.pi_pos.le,
        Real.sqrt_sq hη.le, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]; ring,
    show η / Real.sqrt a₁ * (Real.sqrt Real.pi)⁻¹ = η / Real.sqrt (Real.pi * a₁) by
      rw [Real.sqrt_mul Real.pi_pos.le]; field_simp]

/-! ### Away-From-Interface Derivative and Remainder Bounds ($x > 0$) -/

private lemma hasDerivAt_gaussian_profile {c t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ (Real.sqrt u)⁻¹ * Real.exp (-c / (2 * u)))
      ((c / (2 * t ^ 2 * Real.sqrt t) - (2 * t * Real.sqrt t)⁻¹) * Real.exp (-c / (2 * t))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (Real.sqrt u)⁻¹) (-(2 * t * Real.sqrt t)⁻¹) t := by
    convert (Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_pos.mpr ht).ne' using 1
    rw [Real.sq_sqrt ht.le]; field_simp
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-c / (2 * u)))
      (Real.exp (-c / (2 * t)) * (c / (2 * t ^ 2))) t := by
    simpa [mul_comm] using (show HasDerivAt (fun u : ℝ ↦ -c / (2 * u)) (c / (2 * t ^ 2)) t by
      convert (hasDerivAt_inv ht.ne').const_mul (-c / 2) using 1; · ext u; ring
      · field_simp).exp
  convert h1.mul h2 using 1; field_simp [(Real.sqrt_pos.mpr ht).ne']; ring

private lemma abs_sub_gaussian_profile_le {c r h : ℝ} (hc : 0 < c) (hr : 0 < r) (hh : 0 ≤ h) :
    |(Real.sqrt (r + h))⁻¹ * Real.exp (-c / (2 * (r + h))) -
      (Real.sqrt r)⁻¹ * Real.exp (-c / (2 * r))| ≤ 28 * h / (c * Real.sqrt c) := by
  have hbound : ∀ u ∈ Icc r (r + h),
      ‖(c / (2 * u ^ 2 * Real.sqrt u) - (2 * u * Real.sqrt u)⁻¹) * Real.exp (-c / (2 * u))‖ ≤
        28 / (c * Real.sqrt c) := fun u hu ↦ by
    have hu_pos : 0 < u := lt_of_lt_of_le hr hu.1
    have h2le : Real.sqrt 2 ≤ 1.42 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hstep : ∀ n : ℕ, (u ^ n * Real.sqrt u)⁻¹ * Real.exp (-c / (2 * u)) ≤
        ((Nat.factorial (n + 1) : ℝ) + 1) / ((c / 2) ^ n * (Real.sqrt c / Real.sqrt 2)) :=
      fun n ↦ by
        simpa only [Real.sqrt_div hc.le 2, show -(c / 2) / u = -c / (2 * u) by ring] using
          inv_pow_sqrt_mul_exp_neg_div_le (c := c / 2) (by positivity) hu_pos n
    have ht1 : c / (2 * u ^ 2 * Real.sqrt u) * Real.exp (-c / (2 * u)) ≤
        20 / (c * Real.sqrt c) := by
      have := mul_le_mul_of_nonneg_left (hstep 2) (by positivity : 0 ≤ c / 2)
      calc _ = c / 2 * ((u ^ 2 * Real.sqrt u)⁻¹ * Real.exp (-c / (2 * u))) := by ring
        _ ≤ 14 * Real.sqrt 2 / (c * Real.sqrt c) := this.trans_eq (by
              norm_num [Nat.factorial]; field_simp [hc.ne', (Real.sqrt_pos.mpr hc).ne']; ring)
        _ ≤ 20 / (c * Real.sqrt c) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have ht2 : (2 * u * Real.sqrt u)⁻¹ * Real.exp (-c / (2 * u)) ≤ 8 / (c * Real.sqrt c) := by
      have := mul_le_mul_of_nonneg_left (hstep 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc _ = (1 / 2) * ((u ^ 1 * Real.sqrt u)⁻¹ * Real.exp (-c / (2 * u))) := by
              rw [pow_one]; ring
        _ ≤ 3 * Real.sqrt 2 / (c * Real.sqrt c) := this.trans_eq (by
              norm_num [Nat.factorial]; field_simp [hc.ne', (Real.sqrt_pos.mpr hc).ne'])
        _ ≤ 8 / (c * Real.sqrt c) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have htri := (abs_sub (c / (2 * u ^ 2 * Real.sqrt u)) (2 * u * Real.sqrt u)⁻¹).trans_eq
      (by rw [abs_of_pos (by positivity), abs_of_pos (by positivity)])
    calc _ ≤ (c / (2 * u ^ 2 * Real.sqrt u) + (2 * u * Real.sqrt u)⁻¹) * Real.exp (-c / (2 * u)) :=
          mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
      _ ≤ 28 / (c * Real.sqrt c) := by
          rw [add_mul, show 28 / (c * Real.sqrt c) =
            20 / (c * Real.sqrt c) + 8 / (c * Real.sqrt c) by ring]; linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc r (r + h))
    (fun u hu ↦ (hasDerivAt_gaussian_profile (lt_of_lt_of_le hr hu.1)).hasDerivWithinAt)
    hbound (convex_Icc r (r + h)) (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] at hmvt
  exact hmvt.trans_eq (by ring)

private lemma cross_profile_deriv1 {a t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ (Real.sqrt u)⁻¹ * Real.exp (-2 * a ^ 2 / u))
      ((2 * a ^ 2 / (t ^ 2 * Real.sqrt t) - (2 * t * Real.sqrt t)⁻¹) *
        Real.exp (-2 * a ^ 2 / t)) t := by
  convert hasDerivAt_gaussian_profile (c := 4 * a ^ 2) ht using 1; · ext u; congr 2; ring
  · congr 1; · ring
    · congr 1; ring

private lemma cross_profile_deriv2 {a t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun u : ℝ ↦ (2 * a ^ 2 / (u ^ 2 * Real.sqrt u) - (2 * u * Real.sqrt u)⁻¹) *
        Real.exp (-2 * a ^ 2 / u))
      ((4 * a ^ 4 / (t ^ 4 * Real.sqrt t) - 6 * a ^ 2 / (t ^ 3 * Real.sqrt t) +
        3 / (4 * t ^ 2 * Real.sqrt t)) * Real.exp (-2 * a ^ 2 / t)) t := by
  have hrp : ∀ {u : ℝ}, 0 < u → ∀ n : ℕ, u ^ (-((n : ℝ) + 1 / 2)) = (u ^ n * Real.sqrt u)⁻¹ :=
    fun hu n ↦ by rw [Real.rpow_neg hu.le, Real.rpow_add hu, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hrew : (fun u : ℝ ↦ (2 * a ^ 2 / (u ^ 2 * Real.sqrt u) - (2 * u * Real.sqrt u)⁻¹) *
      Real.exp (-2 * a ^ 2 / u)) =ᶠ[nhds t]
      fun u : ℝ ↦ (2 * a ^ 2 * u ^ (-(5 / 2 : ℝ)) - (1 / 2 : ℝ) * u ^ (-(3 / 2 : ℝ))) *
        Real.exp (-2 * a ^ 2 / u) := by
    filter_upwards [eventually_gt_nhds ht] with u hu
    rw [show -(5 / 2 : ℝ) = -((2 : ℕ) + 1 / 2) by norm_num,
      show -(3 / 2 : ℝ) = -((1 : ℕ) + 1 / 2) by norm_num, hrp hu 2, hrp hu 1, pow_one]; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
  have hcoeff := ((Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := -(5 / 2 : ℝ))).const_mul
    (2 * a ^ 2)).sub ((Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := -(3 / 2 : ℝ))).const_mul
      (1 / 2 : ℝ))
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * a ^ 2 / u))
      (Real.exp (-2 * a ^ 2 / t) * (2 * a ^ 2 / t ^ 2)) t := by
    simpa [mul_comm] using (show HasDerivAt (fun u : ℝ ↦ -2 * a ^ 2 / u) (2 * a ^ 2 / t ^ 2) t by
      convert (hasDerivAt_inv ht.ne').const_mul (-2 * a ^ 2) using 1; · ext u; ring
      · field_simp).exp
  convert hcoeff.mul hexp using 1; simp only [Pi.sub_apply]
  rw [show -(5 / 2 : ℝ) - 1 = -((3 : ℕ) + 1 / 2) by norm_num,
    show -(3 / 2 : ℝ) - 1 = -((2 : ℕ) + 1 / 2) by norm_num,
    show -(5 / 2 : ℝ) = -((2 : ℕ) + 1 / 2) by norm_num,
    show -(3 / 2 : ℝ) = -((1 : ℕ) + 1 / 2) by norm_num, hrp ht 3, hrp ht 2, hrp ht 1, pow_one]
  field_simp [(Real.sqrt_pos.mpr ht).ne']; ring

private lemma abs_cross_profile_second_diff_le {a r h : ℝ} (ha : 0 < a) (hr : 0 < r) (hh : 0 ≤ h) :
    |(Real.sqrt (2 * r + 2 * h))⁻¹ * Real.exp (-2 * a ^ 2 / (2 * r + 2 * h)) +
      (Real.sqrt (2 * r))⁻¹ * Real.exp (-2 * a ^ 2 / (2 * r)) -
      2 * ((Real.sqrt (2 * r + h))⁻¹ * Real.exp (-2 * a ^ 2 / (2 * r + h)))| ≤
      200 * h ^ 2 / a ^ 5 := by
  set F : ℝ → ℝ := fun u ↦ (Real.sqrt u)⁻¹ * Real.exp (-2 * a ^ 2 / u)
  set F' : ℝ → ℝ := fun u ↦
    (2 * a ^ 2 / (u ^ 2 * Real.sqrt u) - (2 * u * Real.sqrt u)⁻¹) * Real.exp (-2 * a ^ 2 / u)
  set F'' : ℝ → ℝ := fun u ↦
    (4 * a ^ 4 / (u ^ 4 * Real.sqrt u) - 6 * a ^ 2 / (u ^ 3 * Real.sqrt u) +
      3 / (4 * u ^ 2 * Real.sqrt u)) * Real.exp (-2 * a ^ 2 / u)
  have hF''_bound : ∀ u : ℝ, 0 < u → |F'' u| ≤ 200 / a ^ 5 := fun u hu ↦ by
    have h1le : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hstep : ∀ n : ℕ, (u ^ n * Real.sqrt u)⁻¹ * Real.exp (-2 * a ^ 2 / u) ≤
        ((Nat.factorial (n + 1) : ℝ) + 1) / ((2 * a ^ 2) ^ n * a) := fun n ↦ by
      have h0 := inv_pow_sqrt_mul_exp_neg_div_le (c := 2 * a ^ 2) (by positivity) hu n
      rw [show -(2 * a ^ 2) / u = -2 * a ^ 2 / u by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq ha.le] at h0
      exact h0.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)))
    have h1 : 4 * a ^ 4 / (u ^ 4 * Real.sqrt u) * Real.exp (-2 * a ^ 2 / u) ≤ 100 / a ^ 5 := by
      have := mul_le_mul_of_nonneg_left (hstep 4) (by positivity : 0 ≤ 4 * a ^ 4)
      calc _ = 4 * a ^ 4 * ((u ^ 4 * Real.sqrt u)⁻¹ * Real.exp (-2 * a ^ 2 / u)) := by ring
        _ ≤ (121 / 4) / a ^ 5 :=
              this.trans_eq (by norm_num [Nat.factorial]; field_simp [ha.ne']; ring)
        _ ≤ 100 / a ^ 5 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h2 : 6 * a ^ 2 / (u ^ 3 * Real.sqrt u) * Real.exp (-2 * a ^ 2 / u) ≤ 80 / a ^ 5 := by
      have := mul_le_mul_of_nonneg_left (hstep 3) (by positivity : 0 ≤ 6 * a ^ 2)
      calc _ = 6 * a ^ 2 * ((u ^ 3 * Real.sqrt u)⁻¹ * Real.exp (-2 * a ^ 2 / u)) := by ring
        _ ≤ (75 / 4) / a ^ 5 :=
              this.trans_eq (by norm_num [Nat.factorial]; field_simp [ha.ne']; ring)
        _ ≤ 80 / a ^ 5 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h3 : 3 / (4 * u ^ 2 * Real.sqrt u) * Real.exp (-2 * a ^ 2 / u) ≤ 20 / a ^ 5 := by
      have := mul_le_mul_of_nonneg_left (hstep 2) (by norm_num : (0 : ℝ) ≤ 3 / 4)
      calc _ = (3 / 4) * ((u ^ 2 * Real.sqrt u)⁻¹ * Real.exp (-2 * a ^ 2 / u)) := by ring
        _ ≤ (21 / 16) / a ^ 5 :=
              this.trans_eq (by norm_num [Nat.factorial]; field_simp [ha.ne']; ring)
        _ ≤ 20 / a ^ 5 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    simp only [F'']; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have htri : |4 * a ^ 4 / (u ^ 4 * Real.sqrt u) - 6 * a ^ 2 / (u ^ 3 * Real.sqrt u) +
        3 / (4 * u ^ 2 * Real.sqrt u)| ≤ 4 * a ^ 4 / (u ^ 4 * Real.sqrt u) +
        6 * a ^ 2 / (u ^ 3 * Real.sqrt u) + 3 / (4 * u ^ 2 * Real.sqrt u) := by
      have ha1 : |4 * a ^ 4 / (u ^ 4 * Real.sqrt u)| = 4 * a ^ 4 / (u ^ 4 * Real.sqrt u) :=
        abs_of_pos (by positivity)
      have ha2 : |6 * a ^ 2 / (u ^ 3 * Real.sqrt u)| = 6 * a ^ 2 / (u ^ 3 * Real.sqrt u) :=
        abs_of_pos (by positivity)
      have ha3 : |3 / (4 * u ^ 2 * Real.sqrt u)| = 3 / (4 * u ^ 2 * Real.sqrt u) :=
        abs_of_pos (by positivity)
      linarith [abs_add_le
        (4 * a ^ 4 / (u ^ 4 * Real.sqrt u) - 6 * a ^ 2 / (u ^ 3 * Real.sqrt u))
        (3 / (4 * u ^ 2 * Real.sqrt u)),
        abs_sub (4 * a ^ 4 / (u ^ 4 * Real.sqrt u)) (6 * a ^ 2 / (u ^ 3 * Real.sqrt u))]
    calc _ ≤ (4 * a ^ 4 / (u ^ 4 * Real.sqrt u) + 6 * a ^ 2 / (u ^ 3 * Real.sqrt u) +
            3 / (4 * u ^ 2 * Real.sqrt u)) * Real.exp (-2 * a ^ 2 / u) :=
          mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
      _ ≤ 200 / a ^ 5 := by
          rw [add_mul, add_mul, show 200 / a ^ 5 = 100 / a ^ 5 + 80 / a ^ 5 + 20 / a ^ 5 by ring]
          linarith
  set g : ℝ → ℝ := fun t ↦ F (t + h) - F t
  have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun t ↦ F' (t + h) - F' t) (s := Icc (2 * r) (2 * r + h))
    (C := (200 / a ^ 5) * h)
    (fun t ht ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ F (y + h)) (F' (t + h)) t := by
        simpa only [Function.comp_def, mul_one] using
          (cross_profile_deriv1 (a := a) (t := t + h) (by linarith [ht.1])).comp t
            ((hasDerivAt_id' t).add_const h)
      exact (h1.sub (cross_profile_deriv1 (by linarith [ht.1]))).hasDerivWithinAt)
    (fun t ht ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F') (f' := F'')
        (s := Icc t (t + h)) (C := 200 / a ^ 5)
        (fun u hu ↦ (cross_profile_deriv2 (by linarith [ht.1, hu.1])).hasDerivWithinAt)
        (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hF''_bound u (by linarith [ht.1, hu.1]))
        (convex_Icc t (t + h)) (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] at hmvt
      rwa [Real.norm_eq_abs])
    (convex_Icc (2 * r) (2 * r + h)) (left_mem_Icc.mpr (by linarith))
    (right_mem_Icc.mpr (by linarith))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh,
    show g (2 * r + h) - g (2 * r) = F (2 * r + 2 * h) + F (2 * r) - 2 * F (2 * r + h) by
      simp only [g, show 2 * r + h + h = 2 * r + 2 * h by ring]; ring] at hmvt2
  exact hmvt2.trans_eq (by ring)

private lemma integrableOn_and_integral_Ioi_pow_neg_six {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ ↦ ((y + a) ^ 6)⁻¹) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), ((y + a) ^ 6)⁻¹) = 1 / (5 * a ^ 5) := by
  set g : ℝ → ℝ := fun y ↦ -(5 * (y + a) ^ 5)⁻¹
  have hderiv : ∀ y ∈ Ici (0 : ℝ), HasDerivAt g (((y + a) ^ 6)⁻¹) y := fun y hy ↦ by
    have hya : 0 < y + a := by linarith [show 0 ≤ y from hy]
    convert ((((hasDerivAt_id' y).add_const a).pow 5).const_mul 5 |>.inv
      (mul_ne_zero (by norm_num) (pow_ne_zero 5 hya.ne'))).neg using 1
    field_simp [hya.ne']; norm_num; ring
  have hnn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ ((y + a) ^ 6)⁻¹ := fun y hy ↦ by
    have hya : 0 < y + a := by linarith [show 0 < y from hy]
    positivity
  have htend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun y : ℝ ↦ 5 * (y + a) ^ 5) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        ((Filter.tendsto_pow_atTop (by norm_num : 5 ≠ 0)).comp
          (Filter.tendsto_id.atTop_add tendsto_const_nhds))
    simpa only [g, Function.comp_apply, neg_zero] using (tendsto_inv_atTop_zero.comp h1).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend]
  simp only [g, zero_add, sub_neg_eq_add, one_div]

private lemma exp_neg_sq_div_le {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Real.exp (-(a ^ 2) / r) ≤ 3 * r * Real.sqrt r / a ^ 3 := by
  have h0 := inv_pow_sqrt_mul_exp_neg_div_le (c := a ^ 2) (sq_pos_of_pos ha) hr 1
  rw [pow_one, pow_one, Real.sqrt_sq ha.le] at h0
  calc Real.exp (-(a ^ 2) / r) = (r * Real.sqrt r) * ((r * Real.sqrt r)⁻¹ * Real.exp (-(a ^ 2) / r))
        := by field_simp [hr.ne', (Real.sqrt_pos.mpr hr).ne']
    _ ≤ (r * Real.sqrt r) * (((Nat.factorial 2 : ℝ) + 1) / (a ^ 2 * a)) :=
          mul_le_mul_of_nonneg_left h0 (by positivity)
    _ = 3 * r * Real.sqrt r / a ^ 3 := by norm_num [Nat.factorial]; ring

private lemma qPlus_diag_bound {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    0 ≤ qPlus a r r ∧ qPlus a r r ≤ 3 / (4 * Real.sqrt Real.pi * a ^ 3) * r := by
  simp only [qPlus]
  refine ⟨mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity),
    ?_⟩
  have hint_lhs : IntegrableOn (fun y : ℝ ↦
      Real.exp (-((y + a) ^ 2) / (2 * r)) * Real.exp (-((y + a) ^ 2) / (2 * r))) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq (b := r⁻¹) (inv_pos.mpr hr)).comp_add_right a).integrableOn
      |>.congr_fun (fun y _ ↦ by
        dsimp only; rw [← Real.exp_add]; congr 1; field_simp [hr.ne']; ring) measurableSet_Ioi
  have h1 : (∫ y in Ioi (0 : ℝ),
      Real.exp (-((y + a) ^ 2) / (2 * r)) * Real.exp (-((y + a) ^ 2) / (2 * r))) ≤
      Real.exp (-(a ^ 2) / r) * (Real.sqrt (Real.pi * r) / 2) :=
    (setIntegral_mono_on hint_lhs
      ((integrable_exp_neg_mul_sq (inv_pos.mpr hr)).const_mul _).integrableOn measurableSet_Ioi
      fun y hy ↦ by
        rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
        rw [show -((y + a) ^ 2) / (2 * r) + -((y + a) ^ 2) / (2 * r) = -((y + a) ^ 2) / r by ring,
          show -(a ^ 2) / r + -r⁻¹ * y ^ 2 = -(a ^ 2 + y ^ 2) / r by field_simp [hr.ne']; ring]
        exact div_le_div_of_nonneg_right
          (neg_le_neg (by nlinarith [show 0 < y from hy])) hr.le).trans_eq
      (by rw [integral_const_mul, integral_Ioi_gaussian (inv_pos.mpr hr), div_inv_eq_mul])
  rw [show 2 * Real.pi * Real.sqrt r * Real.sqrt r = 2 * Real.pi * r by
    rw [mul_assoc _ (Real.sqrt r), Real.mul_self_sqrt hr.le]]
  calc _ ≤ (2 * Real.pi * r)⁻¹ *
          ((3 * r * Real.sqrt r / a ^ 3) * (Real.sqrt (Real.pi * r) / 2)) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_right (exp_neg_sq_div_le ha hr) (by positivity))
    _ = 3 / (4 * Real.sqrt Real.pi * a ^ 3) * r := by
        rw [Real.sqrt_mul Real.pi_pos.le]; nth_rw 1 [← Real.mul_self_sqrt Real.pi_pos.le]
        field_simp [hr.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
        nlinarith [Real.mul_self_sqrt hr.le]

private lemma xTerm_diag_bound {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    0 ≤ xTerm a r r ∧ xTerm a r r ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (3 / a ^ 3) * r := by
  simp only [xTerm]; refine ⟨by positivity, ?_⟩
  have hexp : Real.exp (-2 * a ^ 2 / (r + r)) ≤ 3 * r * Real.sqrt r / a ^ 3 := by
    rw [show -2 * a ^ 2 / (r + r) = -(a ^ 2) / r by field_simp [hr.ne']; ring]
    exact exp_neg_sq_div_le ha hr
  have h1le : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  rw [show Real.sqrt (2 * Real.pi * (r + r)) = Real.sqrt (2 * Real.pi) * Real.sqrt 2 * Real.sqrt r
    by rw [show 2 * Real.pi * (r + r) = (2 * Real.pi) * 2 * r by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]]
  calc _ ≤ (Real.sqrt (2 * Real.pi) * Real.sqrt 2 * Real.sqrt r)⁻¹ *
          (3 * r * Real.sqrt r / a ^ 3) := by gcongr
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * ((Real.sqrt 2)⁻¹ * (3 * r / a ^ 3)) := by
        field_simp [(Real.sqrt_pos.mpr hr).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
          (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (1 * (3 * r / a ^ 3)) := by
        gcongr; exact inv_le_one_of_one_le₀ h1le
    _ = _ := by ring

private lemma qPlus_diff_bound {a r h : ℝ} (ha : 0 < a) (hr : 0 < r) (hh : 0 ≤ h) :
    0 ≤ qPlus a (r + h) (r + h) + qPlus a r r - 2 * qPlus a (r + h) r ∧
      qPlus a (r + h) (r + h) + qPlus a r r - 2 * qPlus a (r + h) r ≤
        (2 * Real.pi)⁻¹ * (160 * h ^ 2 / a ^ 5) := by
  have hrh : 0 < r + h := by linarith
  set ψ : ℝ → ℝ → ℝ := fun t y ↦ (Real.sqrt t)⁻¹ * Real.exp (-((y + a) ^ 2) / (2 * t))
  have hint_uv : ∀ u v : ℝ, 0 < u → 0 < v →
      IntegrableOn (fun y : ℝ ↦ ψ u y * ψ v y) (Ioi 0) := fun u v hu hv ↦
    (((integrable_exp_neg_mul_sq (b := (u + v) / (2 * u * v)) (by positivity)).comp_add_right a)
      |>.const_mul ((Real.sqrt u)⁻¹ * (Real.sqrt v)⁻¹)).integrableOn.congr_fun (fun y _ ↦ by
      simp only [ψ]; rw [← exp_mul_exp_quad hu hv (y + a)]; ring) measurableSet_Ioi
  have hQ_eq : ∀ u v : ℝ, qPlus a u v = (2 * Real.pi)⁻¹ * ∫ y in Ioi (0 : ℝ), ψ u y * ψ v y :=
    fun u v ↦ by
      simp only [qPlus, ψ]
      rw [show (fun y : ℝ ↦ (Real.sqrt u)⁻¹ * Real.exp (-((y + a) ^ 2) / (2 * u)) *
          ((Real.sqrt v)⁻¹ * Real.exp (-((y + a) ^ 2) / (2 * v)))) =
          fun y : ℝ ↦ ((Real.sqrt u)⁻¹ * (Real.sqrt v)⁻¹) *
            (Real.exp (-((y + a) ^ 2) / (2 * u)) * Real.exp (-((y + a) ^ 2) / (2 * v))) from
        funext fun _ ↦ by ring, integral_const_mul, ← mul_assoc]
      congr 1; rw [mul_inv, mul_inv, mul_assoc]
  have h11 := hint_uv (r + h) (r + h) hrh hrh; have h22 := hint_uv r r hr hr
  have h1122 : IntegrableOn (fun y : ℝ ↦ ψ (r + h) y * ψ (r + h) y + ψ r y * ψ r y) (Ioi 0) :=
    h11.add h22
  have h12 := (hint_uv (r + h) r hrh hr).const_mul 2
  have hcomb : qPlus a (r + h) (r + h) + qPlus a r r - 2 * qPlus a (r + h) r =
      (2 * Real.pi)⁻¹ * ∫ y in Ioi (0 : ℝ), (ψ (r + h) y - ψ r y) ^ 2 := by
    rw [hQ_eq, hQ_eq, hQ_eq, ← mul_add, ← mul_assoc, mul_comm 2 (2 * Real.pi)⁻¹, mul_assoc,
      ← mul_sub]; congr 1
    rw [← integral_add h11 h22, ← integral_const_mul, ← integral_sub h1122 h12]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hcomb]
  refine ⟨mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _),
    ?_⟩
  have ⟨hint6, hval6⟩ := integrableOn_and_integral_Ioi_pow_neg_six ha
  have hdiff_int : IntegrableOn (fun y : ℝ ↦ (ψ (r + h) y - ψ r y) ^ 2) (Ioi 0) :=
    (h1122.sub h12).congr_fun (fun y _ ↦ by
      change ψ (r + h) y * ψ (r + h) y + ψ r y * ψ r y - 2 * (ψ (r + h) y * ψ r y) = _; ring)
      measurableSet_Ioi
  have hmono := setIntegral_mono_on hdiff_int (hint6.const_mul ((28 * h) ^ 2)) measurableSet_Ioi
    fun y hy ↦ by
      have hya : 0 < y + a := by linarith [show 0 < y from hy]
      have hbd := abs_sub_gaussian_profile_le (c := (y + a) ^ 2) (sq_pos_of_pos hya) hr hh
      rw [Real.sqrt_sq hya.le] at hbd
      have hsq : |ψ (r + h) y - ψ r y| ^ 2 ≤ (28 * h / ((y + a) ^ 2 * (y + a))) ^ 2 := by gcongr
      rw [sq_abs] at hsq; exact hsq.trans_eq (by field_simp)
  rw [integral_const_mul, hval6] at hmono
  refine mul_le_mul_of_nonneg_left (hmono.trans ?_) (by positivity)
  rw [show (28 * h) ^ 2 * (1 / (5 * a ^ 5)) = (784 / 5) * h ^ 2 / a ^ 5 by ring]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg h]) (pow_nonneg ha.le 5)

private lemma xTerm_diff_bound {a r h : ℝ} (ha : 0 < a) (hr : 0 < r) (hh : 0 ≤ h) :
    |xTerm a (r + h) (r + h) + xTerm a r r - 2 * xTerm a (r + h) r| ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (200 * h ^ 2 / a ^ 5) := by
  have hrew : ∀ t : ℝ, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-2 * a ^ 2 / t) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ((Real.sqrt t)⁻¹ * Real.exp (-2 * a ^ 2 / t)) :=
    fun t ↦ by rw [Real.sqrt_mul (by positivity), mul_inv, mul_assoc]
  simp only [xTerm]
  rw [show r + h + (r + h) = 2 * r + 2 * h by ring, show r + r = 2 * r by ring,
    show r + h + r = 2 * r + h by ring, hrew, hrew, hrew, ← mul_add,
    show 2 * ((Real.sqrt (2 * Real.pi))⁻¹ *
      ((Real.sqrt (2 * r + h))⁻¹ * Real.exp (-2 * a ^ 2 / (2 * r + h)))) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (2 * ((Real.sqrt (2 * r + h))⁻¹ *
        Real.exp (-2 * a ^ 2 / (2 * r + h)))) by ring,
    ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (Real.sqrt (2 * Real.pi))⁻¹)]
  gcongr; exact abs_cross_profile_second_diff_le ha hr hh

/-! ### Uniform and Pointwise Temporal Variance Asymptotic Expansions -/

private lemma intervalIntegrable_and_abs_integral_half_sq (f : ℝ → ℝ) {C h : ℝ} (hh : 0 ≤ h)
    (hmeas : Measurable f) (hbd : ∀ r ∈ Ioc (0 : ℝ) h, 0 ≤ f r ∧ f r ≤ C * r) :
    IntervalIntegrable f volume 0 h ∧ |∫ r in (0 : ℝ)..h, f r| ≤ C / 2 * h ^ 2 := by
  have hdom : IntervalIntegrable (fun r : ℝ ↦ C * r) volume 0 h :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 h
  have hf : IntervalIntegrable f volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh] at hdom ⊢
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (hbd r hr).1]; exact (hbd r hr).2
  refine ⟨hf, ?_⟩
  rw [intervalIntegral.integral_of_le hh,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun r hr ↦ (hbd r hr).1)]
  calc (∫ r in Ioc (0 : ℝ) h, f r) ≤ ∫ r in Ioc (0 : ℝ) h, C * r :=
        setIntegral_mono_on hf.1 hdom.1 measurableSet_Ioc fun r hr ↦ (hbd r hr).2
    _ = C / 2 * h ^ 2 := by
        rw [← intervalIntegral.integral_of_le hh, intervalIntegral.integral_const_mul, integral_id]
        ring

private lemma intervalIntegrable_and_abs_integral_const (f : ℝ → ℝ) {C s : ℝ} (hs : 0 ≤ s)
    (hmeas : Measurable f) (hbd : ∀ r ∈ Ioc (0 : ℝ) s, |f r| ≤ C) :
    IntervalIntegrable f volume 0 s ∧ |∫ r in (0 : ℝ)..s, f r| ≤ C * s := by
  refine ⟨?_, ?_⟩
  · have hdom : IntervalIntegrable (fun _ : ℝ ↦ C) volume 0 s := intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs] at hdom ⊢
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs]; exact hbd r hr
  · have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s) (C := C)
      (f := f) fun r hr ↦ by rw [uIoc_of_le hs] at hr; rw [Real.norm_eq_abs]; exact hbd r hr
    rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs] at hle

private lemma integral_three_term {F f₁ f₂ f₃ : ℝ → ℝ} {c₁ c₂ c₃ b : ℝ} (hb : 0 ≤ b)
    (h1 : IntervalIntegrable f₁ volume 0 b) (h2 : IntervalIntegrable f₂ volume 0 b)
    (h3 : IntervalIntegrable f₃ volume 0 b)
    (heq : ∀ r : ℝ, 0 < r → F r = c₁ * f₁ r + c₂ * f₂ r + c₃ * f₃ r) :
    (∫ r in (0 : ℝ)..b, F r) =
      c₁ * (∫ r in (0 : ℝ)..b, f₁ r) + c₂ * (∫ r in (0 : ℝ)..b, f₂ r) +
        c₃ * (∫ r in (0 : ℝ)..b, f₃ r) := by
  rw [intervalIntegral.integral_of_le hb,
    setIntegral_congr_fun measurableSet_Ioc (fun r hr ↦ heq r hr.1),
    ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_add ((h1.const_mul c₁).add (h2.const_mul c₂)) (h3.const_mul c₃),
    intervalIntegral.integral_add (h1.const_mul c₁) (h2.const_mul c₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- Uniform Zili–Zougar (Lemma 5) temporal increment variance expansion on compact rectangles
$[T_1, T_2] \times [\varepsilon, R]$ strictly to the right of the interface: for $T_1 > 0$ and
$\varepsilon > 0$, there exists $C > 0$ such that
$|\mathrm{Var}(s, h, x) - \sqrt{2 / (\pi a_2)}\,h^{1/2}| \le C h^2$
for all $s \in [T_1, T_2]$, $x \in [\varepsilon, R]$, and $h \ge 0$. -/
theorem exists_linearTemporalVariance_asymptotic_uniform_Icc {a₁ a₂ ρ₁ ρ₂ T₁ T₂ ε R : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) (hε : 0 < ε) :
    ∃ C > 0, ∀ s ∈ Icc T₁ T₂, ∀ x ∈ Icc ε R, ∀ h ≥ 0,
      |linearTemporalVariance a₁ a₂ ρ₁ ρ₂ s h x -
        Real.sqrt (2 / (Real.pi * a₂)) * h ^ (1 / 2 : ℝ)| ≤ C * h ^ 2 := by
  set β := piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂; set a₀ := ε / Real.sqrt a₂
  set cQ := (1 - β) ^ 2 / Real.sqrt a₁ + (β ^ 2 - 1) / Real.sqrt a₂; set cX := β / Real.sqrt a₂
  have ha₀ : 0 < a₀ := div_pos hε (Real.sqrt_pos.mpr ha₂)
  have hT₂ : 0 < T₂ := lt_of_lt_of_le hT₁ hT
  set C := (8 * Real.sqrt Real.pi * Real.sqrt a₂ * T₁ * Real.sqrt T₁)⁻¹ +
    |cQ| * (3 / (8 * Real.sqrt Real.pi * a₀ ^ 3) + (2 * Real.pi)⁻¹ * (160 * T₂ / a₀ ^ 5)) +
    |cX| * (Real.sqrt (2 * Real.pi))⁻¹ * (3 / (2 * a₀ ^ 3) + 200 * T₂ / a₀ ^ 5)
  refine ⟨C, by positivity, fun s hs x hx h hh ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le hT₁ hs.1
  have hx_pos : 0 < x := lt_of_lt_of_le hε hx.1
  set a := x / Real.sqrt a₂; have ha : 0 < a := div_pos hx_pos (Real.sqrt_pos.mpr ha₂)
  have ha_ge : a₀ ≤ a := div_le_div_of_nonneg_right hx.1 (Real.sqrt_nonneg a₂)
  have hK_diag : ∀ r : ℝ, 0 < r →
      (∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ r x z) ^ 2) =
        (Real.sqrt a₂)⁻¹ * (2 * Real.sqrt (Real.pi * r))⁻¹ +
          cQ * qPlus a r r + cX * xTerm a r r := fun r hr ↦ by
    simp_rw [sq]; rw [gram_decomposition_nonneg ha₁ ha₂ hρ₁ hρ₂ hr hr hx_pos.le]
    nth_rw 1 [show Real.sqrt (2 * Real.pi * (r + r)) = 2 * Real.sqrt (Real.pi * r) by
      rw [show 2 * Real.pi * (r + r) = (2 ^ 2) * (Real.pi * r) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
  have hK_diff : ∀ r : ℝ, 0 < r →
      (∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (r + h) x z -
        piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ r x z) ^ 2) =
        (Real.sqrt a₂)⁻¹ * ((2 * Real.sqrt (Real.pi * (r + h)))⁻¹ +
          (2 * Real.sqrt (Real.pi * r))⁻¹ - 2 * (Real.sqrt (2 * Real.pi * (2 * r + h)))⁻¹) +
        cQ * (qPlus a (r + h) (r + h) + qPlus a r r - 2 * qPlus a (r + h) r) +
        cX * (xTerm a (r + h) (r + h) + xTerm a r r - 2 * xTerm a (r + h) r) := fun r hr ↦ by
    have hrh : 0 < r + h := by linarith
    have hG : (∫ z : ℝ, piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (r + h) x z *
        piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ r x z) =
        (Real.sqrt a₂)⁻¹ * (Real.sqrt (2 * Real.pi * (2 * r + h)))⁻¹ +
          cQ * qPlus a (r + h) r + cX * xTerm a (r + h) r := by
      simpa only [β, a, cQ, cX, show r + h + r = 2 * r + h by ring] using
        gram_decomposition_nonneg ha₁ ha₂ hρ₁ hρ₂ hrh hr hx_pos.le
    rw [integral_piecewiseHeatKernel_sub_sq_expand ha₁ ha₂ hρ₁ hρ₂ hrh hr x,
      hK_diag (r + h) hrh, hK_diag r hr, hG]; ring
  have hmeas_Q : ∀ c₁ c₂ : ℝ, Measurable fun r : ℝ ↦ qPlus a (r + c₁) (r + c₂) := fun c₁ c₂ ↦ by
    have hprod : Measurable fun p : ℝ × ℝ ↦
        Real.exp (-((p.2 + a) ^ 2) / (2 * (p.1 + c₁))) *
          Real.exp (-((p.2 + a) ^ 2) / (2 * (p.1 + c₂))) := by fun_prop
    exact (((measurable_const.mul (measurable_id.add_const c₁).sqrt).mul
      (measurable_id.add_const c₂).sqrt).inv).mul
      (hprod.stronglyMeasurable.integral_prod_right'.measurable)
  have hQ0 : Measurable fun r : ℝ ↦ qPlus a r r := by simpa only [add_zero] using hmeas_Q 0 0
  have hQh0 : Measurable fun r : ℝ ↦ qPlus a (r + h) r := by simpa only [add_zero] using hmeas_Q h 0
  have ⟨hint_hom1, hint_hom2, hval_hom⟩ := homogeneous_kernel_profile_props hs_pos hh
  have ⟨hint_Q1, hBQ1_raw⟩ := intervalIntegrable_and_abs_integral_half_sq (fun r ↦ qPlus a r r)
    (C := 3 / (4 * Real.sqrt Real.pi * a ^ 3)) hh hQ0 fun r hr ↦ qPlus_diag_bound ha hr.1
  have ⟨hint_Q2, hBQ2_raw⟩ := intervalIntegrable_and_abs_integral_const
    (fun r ↦ qPlus a (r + h) (r + h) + qPlus a r r - 2 * qPlus a (r + h) r)
    (C := (2 * Real.pi)⁻¹ * (160 * h ^ 2 / a ^ 5)) hs_pos.le
    (((hmeas_Q h h).add hQ0).sub (hQh0.const_mul 2))
    fun r hr ↦ by have hbd := qPlus_diff_bound ha hr.1 hh; rw [abs_of_nonneg hbd.1]; exact hbd.2
  have ⟨hint_X1, hBX1_raw⟩ := intervalIntegrable_and_abs_integral_half_sq (fun r ↦ xTerm a r r)
    (C := (Real.sqrt (2 * Real.pi))⁻¹ * (3 / a ^ 3)) hh (by unfold xTerm; fun_prop)
    fun r hr ↦ xTerm_diag_bound ha hr.1
  have ⟨hint_X2, hBX2_raw⟩ := intervalIntegrable_and_abs_integral_const
    (fun r ↦ xTerm a (r + h) (r + h) + xTerm a r r - 2 * xTerm a (r + h) r)
    (C := (Real.sqrt (2 * Real.pi))⁻¹ * (200 * h ^ 2 / a ^ 5)) hs_pos.le (by unfold xTerm; fun_prop)
    fun r hr ↦ xTerm_diff_bound ha hr.1 hh
  set T1 := (Real.sqrt a₂)⁻¹ * (Real.sqrt Real.pi)⁻¹ *
    (Real.sqrt (s + h) + Real.sqrt s - 2 * Real.sqrt (s + h / 2))
  set IQ := (∫ r in (0 : ℝ)..h, qPlus a r r) +
    ∫ r in (0 : ℝ)..s, (qPlus a (r + h) (r + h) + qPlus a r r - 2 * qPlus a (r + h) r)
  set IX := (∫ r in (0 : ℝ)..h, xTerm a r r) +
    ∫ r in (0 : ℝ)..s, (xTerm a (r + h) (r + h) + xTerm a r r - 2 * xTerm a (r + h) r)
  have hvar_eq : linearTemporalVariance a₁ a₂ ρ₁ ρ₂ s h x -
      Real.sqrt (2 / (Real.pi * a₂)) * Real.sqrt h = T1 + cQ * IQ + cX * IX := by
    rw [linearTemporalVariance_split ha₁ ha₂ hρ₁ hρ₂ hs_pos.le hh x,
      integral_three_term hh hint_hom1 hint_Q1 hint_X1 hK_diag,
      integral_three_term hs_pos.le hint_hom2 hint_Q2 hint_X2 hK_diff]
    have hlead : (Real.sqrt a₂)⁻¹ * Real.sqrt (2 / Real.pi) = Real.sqrt (2 / (Real.pi * a₂)) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num),
        Real.sqrt_mul Real.pi_pos.le]; field_simp
    calc _ = (Real.sqrt a₂)⁻¹ * ((∫ r in (0 : ℝ)..h, (2 * Real.sqrt (Real.pi * r))⁻¹) +
            ∫ r in (0 : ℝ)..s, ((2 * Real.sqrt (Real.pi * (r + h)))⁻¹ +
              (2 * Real.sqrt (Real.pi * r))⁻¹ - 2 * (Real.sqrt (2 * Real.pi * (2 * r + h)))⁻¹)) -
            Real.sqrt (2 / (Real.pi * a₂)) * Real.sqrt h + cQ * IQ + cX * IX := by
          simp only [IQ, IX]; ring
      _ = _ := by rw [hval_hom, mul_add, ← mul_assoc, hlead]; simp only [T1]; ring
  have ha3 : a₀ ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ ha₀.le ha_ge 3
  have ha5 : a₀ ^ 5 ≤ a ^ 5 := pow_le_pow_left₀ ha₀.le ha_ge 5
  have hB1 : |T1| ≤ (8 * Real.sqrt Real.pi * Real.sqrt a₂ * T₁ * Real.sqrt T₁)⁻¹ * h ^ 2 := by
    simp only [T1]
    rw [abs_mul, abs_of_pos (by positivity : 0 < (Real.sqrt a₂)⁻¹ * (Real.sqrt Real.pi)⁻¹)]
    have hsqrt_le : Real.sqrt T₁ ≤ Real.sqrt s := Real.sqrt_le_sqrt hs.1
    calc _ ≤ (Real.sqrt a₂)⁻¹ * (Real.sqrt Real.pi)⁻¹ * (h ^ 2 / (8 * s * Real.sqrt s)) := by
          gcongr; exact abs_sqrt_second_diff_le hs_pos hh
      _ ≤ (Real.sqrt a₂)⁻¹ * (Real.sqrt Real.pi)⁻¹ * (h ^ 2 / (8 * T₁ * Real.sqrt T₁)) := by
          gcongr; exact hs.1
      _ = _ := by field_simp
  have hIQ : |cQ * IQ| ≤ |cQ| *
      (3 / (8 * Real.sqrt Real.pi * a₀ ^ 3) + (2 * Real.pi)⁻¹ * (160 * T₂ / a₀ ^ 5)) * h ^ 2 := by
    have h1 : |∫ r in (0 : ℝ)..h, qPlus a r r| ≤ 3 / (8 * Real.sqrt Real.pi * a₀ ^ 3) * h ^ 2 :=
      calc _ ≤ 3 / (8 * Real.sqrt Real.pi * a ^ 3) * h ^ 2 := hBQ1_raw.trans_eq (by ring)
        _ ≤ _ := by gcongr
    have h2 : |∫ r in (0 : ℝ)..s, (qPlus a (r + h) (r + h) + qPlus a r r - 2 * qPlus a (r + h) r)| ≤
        (2 * Real.pi)⁻¹ * (160 * T₂ / a₀ ^ 5) * h ^ 2 :=
      calc _ ≤ (2 * Real.pi)⁻¹ * (160 * s / a ^ 5) * h ^ 2 := hBQ2_raw.trans_eq (by ring)
        _ ≤ _ := by gcongr; exact hs.2
    have hle : |IQ| ≤ (3 / (8 * Real.sqrt Real.pi * a₀ ^ 3) +
        (2 * Real.pi)⁻¹ * (160 * T₂ / a₀ ^ 5)) * h ^ 2 := (abs_add_le _ _).trans (by linarith)
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_eq (by ring)
  have hIX : |cX * IX| ≤ |cX| * (Real.sqrt (2 * Real.pi))⁻¹ *
      (3 / (2 * a₀ ^ 3) + 200 * T₂ / a₀ ^ 5) * h ^ 2 := by
    have h1 : |∫ r in (0 : ℝ)..h, xTerm a r r| ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (3 / (2 * a₀ ^ 3)) * h ^ 2 :=
      calc _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (3 / (2 * a ^ 3)) * h ^ 2 :=
            hBX1_raw.trans_eq (by ring)
        _ ≤ _ := by gcongr
    have h2 : |∫ r in (0 : ℝ)..s, (xTerm a (r + h) (r + h) + xTerm a r r - 2 * xTerm a (r + h) r)| ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (200 * T₂ / a₀ ^ 5) * h ^ 2 :=
      calc _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (200 * s / a ^ 5) * h ^ 2 :=
            hBX2_raw.trans_eq (by ring)
        _ ≤ _ := by gcongr; exact hs.2
    have hle : |IX| ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (3 / (2 * a₀ ^ 3) + 200 * T₂ / a₀ ^ 5) *
        h ^ 2 := (abs_add_le _ _).trans (by linarith)
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_eq (by ring)
  rw [← Real.sqrt_eq_rpow, hvar_eq]
  linarith [abs_add_le (T1 + cQ * IQ) (cX * IX), abs_add_le T1 (cQ * IQ)]

/-- Zili–Zougar (Lemma 5) temporal increment variance asymptotic expansion for every spatial
point $x \in \mathbb{R}$ (including the interface $x = 0$), uniformly for $s \in [T_1, T_2]$:
$|\mathrm{Var}(s, h, x) - \sqrt{2 \tau(x) / (\pi A(x))}\,h^{1/2}| \le C h^2$ for all $h \ge 0$. -/
theorem exists_linearTemporalVariance_asymptotic {a₁ a₂ ρ₁ ρ₂ T₁ T₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) (x : ℝ) :
    ∃ C > 0, ∀ s ∈ Icc T₁ T₂, ∀ h ≥ 0,
      |linearTemporalVariance a₁ a₂ ρ₁ ρ₂ s h x -
        Real.sqrt (2 * piecewiseInterfaceTau a₁ a₂ ρ₁ ρ₂ x /
          (Real.pi * piecewiseCoeff a₁ a₂ x)) * h ^ (1 / 2 : ℝ)| ≤ C * h ^ 2 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · obtain ⟨C, hC, hbound⟩ := exists_linearTemporalVariance_asymptotic_uniform_Icc
      ha₂ ha₁ hρ₂ hρ₁ hT₁ hT (neg_pos.mpr hx) (R := -x)
    refine ⟨C, hC, fun s hs h hh ↦ ?_⟩
    rw [piecewiseInterfaceTau_of_ne_zero hx.ne, piecewiseCoeff_of_nonpos hx.le, mul_one,
      linearTemporalVariance_swap_neg]
    exact hbound s hs (-x) ⟨le_rfl, le_rfl⟩ h hh
  · set η := piecewiseInterfaceEta a₁ a₂ ρ₁ ρ₂; have hη := piecewiseInterfaceEta_pos ha₁ ha₂ hρ₁ hρ₂
    refine ⟨η / (8 * Real.sqrt (Real.pi * a₁) * T₁ * Real.sqrt T₁), by positivity,
      fun s hs h hh ↦ ?_⟩
    have hs_pos : 0 < s := lt_of_lt_of_le hT₁ hs.1
    rw [linearTemporalVariance_eq_at_zero ha₁ ha₂ hρ₁ hρ₂ hs_pos hh, ← Real.sqrt_eq_rpow,
      add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < η / Real.sqrt (Real.pi * a₁))]
    have hsqrt_le : Real.sqrt T₁ ≤ Real.sqrt s := Real.sqrt_le_sqrt hs.1
    calc _ ≤ η / Real.sqrt (Real.pi * a₁) * (h ^ 2 / (8 * s * Real.sqrt s)) := by
          gcongr; exact abs_sqrt_second_diff_le hs_pos hh
      _ ≤ η / Real.sqrt (Real.pi * a₁) * (h ^ 2 / (8 * T₁ * Real.sqrt T₁)) := by
          gcongr; exact hs.1
      _ = _ := by ring
  · obtain ⟨C, hC, hbound⟩ := exists_linearTemporalVariance_asymptotic_uniform_Icc
      ha₁ ha₂ hρ₁ hρ₂ hT₁ hT hx (R := x)
    refine ⟨C, hC, fun s hs h hh ↦ ?_⟩
    rw [piecewiseInterfaceTau_of_ne_zero hx.ne', piecewiseCoeff_of_pos hx, mul_one]
    exact hbound s hs x ⟨le_rfl, le_rfl⟩ h hh

/-! ### Lower, Upper, and Gaussian Quartic-Moment Corollaries -/

private lemma le_of_variance_asymptotic {L C₀ v h : ℝ} (hC₀ : 0 < C₀) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hv : |v - L * h ^ (1 / 2 : ℝ)| ≤ C₀ * h ^ 2) : v ≤ (L + C₀) * h ^ (1 / 2 : ℝ) := by
  have hup := (abs_le.mp hv).2
  have hh2 : h ^ 2 ≤ h ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.mul_self_sqrt hh0, (Real.sqrt_le_one).mpr hh1, Real.sqrt_nonneg h]
  nlinarith

private lemma quartic_asymptotic_of_variance_asymptotic {L C₀ v h : ℝ}
    (hL : 0 ≤ L) (hC₀ : 0 < C₀) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hv : |v - L * h ^ (1 / 2 : ℝ)| ≤ C₀ * h ^ 2) :
    |3 * v ^ 2 - 3 * L ^ 2 * h| ≤ 3 * (2 * L + C₀) * C₀ * h ^ (5 / 2 : ℝ) := by
  set r := v - L * h ^ (1 / 2 : ℝ)
  have hdiff : 3 * v ^ 2 - 3 * L ^ 2 * h = 3 * r * (2 * L * h ^ (1 / 2 : ℝ) + r) := by
    rw [show v = L * h ^ (1 / 2 : ℝ) + r by simp only [r]; ring]
    have h1 : (L * h ^ (1 / 2 : ℝ)) ^ 2 = L ^ 2 * h := by
      rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hh0]
    linear_combination 3 * h1
  have hh2 : h ^ 2 ≤ h ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.mul_self_sqrt hh0, (Real.sqrt_le_one).mpr hh1, Real.sqrt_nonneg h]
  have h52 : h ^ 2 * h ^ (1 / 2 : ℝ) = h ^ (5 / 2 : ℝ) := by
    rcases hh0.eq_or_lt with rfl | hh_pos; · simp
    · rw [← Real.rpow_natCast h 2, ← Real.rpow_add hh_pos]; congr 1; norm_num
  rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hfactor : |2 * L * h ^ (1 / 2 : ℝ) + r| ≤ (2 * L + C₀) * h ^ (1 / 2 : ℝ) :=
    (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hh0 _))]; nlinarith)
  calc _ ≤ 3 * (C₀ * h ^ 2) * ((2 * L + C₀) * h ^ (1 / 2 : ℝ)) := by gcongr
    _ = _ := by rw [← h52]; ring

/-- Short-step lower bound for `linearTemporalVariance`: for every $x \in \mathbb{R}$ and
$0 < T_1 \le T_2$, there exists $h_0 > 0$ such that
$\frac{1}{2}\sqrt{2\tau(x) / (\pi A(x))}\,h^{1/2} \le \mathrm{Var}(s, h, x)$ for all
$s \in [T_1, T_2]$ and $0 < h \le h_0$. -/
theorem exists_pos_le_linearTemporalVariance {a₁ a₂ ρ₁ ρ₂ T₁ T₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) (x : ℝ) :
    ∃ h₀ > 0, ∀ s ∈ Icc T₁ T₂, ∀ h, 0 < h → h ≤ h₀ →
      (1 / 2 : ℝ) * Real.sqrt (2 * piecewiseInterfaceTau a₁ a₂ ρ₁ ρ₂ x /
          (Real.pi * piecewiseCoeff a₁ a₂ x)) * h ^ (1 / 2 : ℝ) ≤
        linearTemporalVariance a₁ a₂ ρ₁ ρ₂ s h x := by
  obtain ⟨C, hC, hbound⟩ := exists_linearTemporalVariance_asymptotic ha₁ ha₂ hρ₁ hρ₂ hT₁ hT x
  set L := Real.sqrt (2 * piecewiseInterfaceTau a₁ a₂ ρ₁ ρ₂ x / (Real.pi * piecewiseCoeff a₁ a₂ x))
  have hτ := piecewiseInterfaceTau_pos ha₁ ha₂ hρ₁ hρ₂ x
  have hA := piecewiseCoeff_pos ha₁ ha₂ x
  have hL : 0 < L := Real.sqrt_pos.mpr (by positivity)
  set h₀ := min 1 (L / (2 * C)) ^ 2
  refine ⟨h₀, sq_pos_of_pos (lt_min zero_lt_one (by positivity)), fun s hs h hh hle ↦ ?_⟩
  have hlow := (abs_le.mp (hbound s hs h hh.le)).1
  have h1 : h ≤ 1 := hle.trans (by
    have := min_le_left (1 : ℝ) (L / (2 * C))
    have := le_min (zero_le_one : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ L / (2 * C)); nlinarith)
  have h2 : Real.sqrt h ≤ L / (2 * C) := (Real.sqrt_le_sqrt hle).trans <| by
    rw [Real.sqrt_sq (le_min zero_le_one (by positivity))]; exact min_le_right _ _
  have hCh : C * h ^ 2 ≤ (1 / 2 : ℝ) * L * h ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : h ^ 2 = h * (Real.sqrt h * Real.sqrt h) := by rw [Real.mul_self_sqrt hh.le]; ring
    have hCsqrt : C * Real.sqrt h ≤ L / 2 :=
      (mul_le_mul_of_nonneg_left h2 hC.le).trans (by field_simp [hC.ne']; rfl)
    calc C * h ^ 2 = h * (C * Real.sqrt h) * Real.sqrt h := by rw [hsq]; ring
      _ ≤ 1 * (L / 2) * Real.sqrt h := by gcongr
      _ = _ := by ring
  linarith

/-- Uniform $O(h^{1/2})$ upper bound for `linearTemporalVariance` on $s \in [T_1, T_2]$ and
$h \in [0, 1]$ at a fixed spatial point $x \in \mathbb{R}$. -/
theorem exists_linearTemporalVariance_le {a₁ a₂ ρ₁ ρ₂ T₁ T₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) (x : ℝ) :
    ∃ C > 0, ∀ s ∈ Icc T₁ T₂, ∀ h ∈ Icc (0 : ℝ) 1,
      linearTemporalVariance a₁ a₂ ρ₁ ρ₂ s h x ≤ C * h ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_linearTemporalVariance_asymptotic ha₁ ha₂ hρ₁ hρ₂ hT₁ hT x
  exact ⟨Real.sqrt (2 * piecewiseInterfaceTau a₁ a₂ ρ₁ ρ₂ x /
      (Real.pi * piecewiseCoeff a₁ a₂ x)) + C₀,
    by linarith [Real.sqrt_nonneg (2 * piecewiseInterfaceTau a₁ a₂ ρ₁ ρ₂ x /
      (Real.pi * piecewiseCoeff a₁ a₂ x))],
    fun s hs h hh ↦ le_of_variance_asymptotic hC₀ hh.1 hh.2 (hbound s hs h hh.1)⟩

/-- Uniform $O(h^{1/2})$ upper bound for `linearTemporalVariance` on compact rectangles
$(s, x) \in [T_1, T_2] \times [\varepsilon, R]$ and $h \in [0, 1]$. -/
theorem exists_linearTemporalVariance_le_uniform_Icc {a₁ a₂ ρ₁ ρ₂ T₁ T₂ ε R : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) (hε : 0 < ε) :
    ∃ C > 0, ∀ s ∈ Icc T₁ T₂, ∀ x ∈ Icc ε R, ∀ h ∈ Icc (0 : ℝ) 1,
      linearTemporalVariance a₁ a₂ ρ₁ ρ₂ s h x ≤ C * h ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_linearTemporalVariance_asymptotic_uniform_Icc
    ha₁ ha₂ hρ₁ hρ₂ hT₁ hT hε (R := R)
  exact ⟨Real.sqrt (2 / (Real.pi * a₂)) + C₀, by linarith [Real.sqrt_nonneg (2 / (Real.pi * a₂))],
    fun s hs x hx h hh ↦ le_of_variance_asymptotic hC₀ hh.1 hh.2 (hbound s hs x hx h hh.1)⟩

/-- Gaussian fourth-moment asymptotic expansion at any fixed spatial point $x \in \mathbb{R}$,
uniformly for $s \in [T_1, T_2]$ and $h \in [0, 1]$:
$|3\,\mathrm{Var}(s, h, x)^2 - \frac{6\tau(x)}{\pi A(x)}\,h| \le C h^{5/2}$. -/
theorem exists_linearTemporalVariance_quartic_asymptotic {a₁ a₂ ρ₁ ρ₂ T₁ T₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) (x : ℝ) :
    ∃ C > 0, ∀ s ∈ Icc T₁ T₂, ∀ h ∈ Icc (0 : ℝ) 1,
      |3 * (linearTemporalVariance a₁ a₂ ρ₁ ρ₂ s h x) ^ 2 -
        6 * piecewiseInterfaceTau a₁ a₂ ρ₁ ρ₂ x /
          (Real.pi * piecewiseCoeff a₁ a₂ x) * h| ≤ C * h ^ (5 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_linearTemporalVariance_asymptotic ha₁ ha₂ hρ₁ hρ₂ hT₁ hT x
  set L := Real.sqrt (2 * piecewiseInterfaceTau a₁ a₂ ρ₁ ρ₂ x / (Real.pi * piecewiseCoeff a₁ a₂ x))
  have hτ := piecewiseInterfaceTau_pos ha₁ ha₂ hρ₁ hρ₂ x
  have hA := piecewiseCoeff_pos ha₁ ha₂ x
  refine ⟨3 * (2 * L + C₀) * C₀, by positivity, fun s hs h hh ↦ ?_⟩
  rw [← show 3 * L ^ 2 = 6 * piecewiseInterfaceTau a₁ a₂ ρ₁ ρ₂ x /
      (Real.pi * piecewiseCoeff a₁ a₂ x) by rw [Real.sq_sqrt (by positivity)]; ring]
  exact quartic_asymptotic_of_variance_asymptotic (Real.sqrt_nonneg _) hC₀ hh.1 hh.2
    (hbound s hs h hh.1)

/-- Uniform Gaussian fourth-moment asymptotic expansion on compact rectangles
$(s, x) \in [T_1, T_2] \times [\varepsilon, R]$ and $h \in [0, 1]$:
$|3\,\mathrm{Var}(s, h, x)^2 - \frac{6}{\pi a_2}\,h| \le C h^{5/2}$. -/
theorem exists_linearTemporalVariance_quartic_asymptotic_uniform_Icc {a₁ a₂ ρ₁ ρ₂ T₁ T₂ ε R : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) (hε : 0 < ε) :
    ∃ C > 0, ∀ s ∈ Icc T₁ T₂, ∀ x ∈ Icc ε R, ∀ h ∈ Icc (0 : ℝ) 1,
      |3 * (linearTemporalVariance a₁ a₂ ρ₁ ρ₂ s h x) ^ 2 -
        6 / (Real.pi * a₂) * h| ≤ C * h ^ (5 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_linearTemporalVariance_asymptotic_uniform_Icc
    ha₁ ha₂ hρ₁ hρ₂ hT₁ hT hε (R := R)
  set L := Real.sqrt (2 / (Real.pi * a₂))
  refine ⟨3 * (2 * L + C₀) * C₀, by positivity, fun s hs x hx h hh ↦ ?_⟩
  rw [← show 3 * L ^ 2 = 6 / (Real.pi * a₂) by rw [Real.sq_sqrt (by positivity)]; ring]
  exact quartic_asymptotic_of_variance_asymptotic (Real.sqrt_nonneg _) hC₀ hh.1 hh.2
    (hbound s hs x hx h hh.1)

/-- Nontriviality witness: at the interface $x = 0$ with $s = 1$, $h = 1$, and
$(a_1, a_2, \rho_1, \rho_2) = (1, 4, 1, 1)$, `linearTemporalVariance` is strictly positive. -/
theorem linearTemporalVariance_pos_witness :
    0 < linearTemporalVariance 1 4 1 1 1 1 0 := by
  rw [linearTemporalVariance_eq_at_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one zero_le_one, Real.sqrt_one, mul_one, piecewiseInterfaceTau_zero,
    piecewiseCoeff_of_nonpos le_rfl, mul_one]
  set η := piecewiseInterfaceEta 1 4 1 1
  have hη : 0 < η := piecewiseInterfaceEta_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show Real.sqrt (2 * η ^ 2 / Real.pi) = η * Real.sqrt 2 / Real.sqrt Real.pi by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hη.le]; ring,
    show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
    show η * Real.sqrt 2 / Real.sqrt Real.pi +
        η / Real.sqrt Real.pi * (Real.sqrt 2 + 1 - 2 * Real.sqrt (3 / 2)) =
      η * (2 * Real.sqrt 2 + 1 - 2 * Real.sqrt (3 / 2)) / Real.sqrt Real.pi by ring]
  have : 0 < 2 * Real.sqrt 2 + 1 - 2 * Real.sqrt (3 / 2) := by
    linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)]
  positivity

end TauCeti.PDE
