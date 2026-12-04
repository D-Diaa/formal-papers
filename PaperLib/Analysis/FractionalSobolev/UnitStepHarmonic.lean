module

public import PaperLib.Analysis.FractionalSobolev.OneDimPoisson

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Regularity of the Unit-Interval 1D Step-Data Fractional Poisson Profile

For `0 < s < 1`, this module defines the one-dimensional odd exterior-step fractional Poisson
profile `ζ₁` (`oneDimStepHarmonicUnit s`) on `(-1, 1)` with exterior values `±1` on `ℝ \ (-1, 1)`,
derives its Beta-type integral representation via `u = (t^2 - 1) / (t^2 - x^2)`, and proves global
boundedness `|ζ₁| ≤ 1`, global continuity, local `C^{1,1}` regularity on `(-1, 1)`, strict
monotonicity on `[-1, 1]`, and weighted fractional integrability `ζ₁ ∈ L^1_s(ℝ)` under standard
Lean axioms.

## Main declarations

* `TauCeti.RealFracSobolev.oneDimStepHarmonicUnit`
* `TauCeti.RealFracSobolev.integrableOn_step_kernel`
* `TauCeti.RealFracSobolev.abs_oneDimStepHarmonicUnit_le_one`
* `TauCeti.RealFracSobolev.hasDerivAt_oneDimStepHarmonicUnit`
* `TauCeti.RealFracSobolev.continuous_oneDimStepHarmonicUnit`
* `TauCeti.RealFracSobolev.isLocC11On_oneDimStepHarmonicUnit`
* `TauCeti.RealFracSobolev.strictMonoOn_oneDimStepHarmonicUnit`
* `TauCeti.RealFracSobolev.not_strictMono_oneDimStepHarmonicUnit`
* `TauCeti.RealFracSobolev.memWeightedLs_of_bounded_aestronglyMeasurable`
* `TauCeti.RealFracSobolev.memWeightedLs_oneDimStepHarmonicUnit`
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

section StepHarmonicUnit

/-- Unit-interval odd exterior-step `s`-harmonic profile `ζ₁ : ℝ → ℝ`: equals `1` for `x ≥ 1`, `-1`
for `x ≤ -1`, and the Poisson integral `2 a_s x (1 - x^2)^s ∫_1^∞ ((t^2 - x^2)(t^2 - 1)^s)⁻¹ dt`
for `|x| < 1`. -/
def oneDimStepHarmonicUnit (s x : ℝ) : ℝ :=
  if |x| < 1 then
    2 * oneDimPoissonConst s * x * (1 - x ^ 2) ^ s *
      ∫ t in Ioi (1 : ℝ), ((t ^ 2 - x ^ 2) * (t ^ 2 - 1) ^ s)⁻¹
  else if 1 ≤ x then 1 else -1

theorem oneDimStepHarmonicUnit_def (s x : ℝ) :
    oneDimStepHarmonicUnit s x =
      if |x| < 1 then
        2 * oneDimPoissonConst s * x * (1 - x ^ 2) ^ s *
          ∫ t in Ioi (1 : ℝ), ((t ^ 2 - x ^ 2) * (t ^ 2 - 1) ^ s)⁻¹
      else if 1 ≤ x then 1 else -1 := by
  rfl

theorem oneDimStepHarmonicUnit_of_one_le {s x : ℝ} (hx : 1 ≤ x) :
    oneDimStepHarmonicUnit s x = 1 := by
  dsimp only [oneDimStepHarmonicUnit]
  have hnot : ¬ |x| < 1 := not_lt.mpr (hx.trans (le_abs_self x))
  rw [ite_eq_right hnot, ite_eq_left hx]

theorem oneDimStepHarmonicUnit_of_le_neg_one {s x : ℝ} (hx : x ≤ -1) :
    oneDimStepHarmonicUnit s x = -1 := by
  dsimp only [oneDimStepHarmonicUnit]
  have hnot1 : ¬ |x| < 1 := not_lt.mpr ((le_neg_of_le_neg hx).trans (neg_le_abs x))
  have hnot2 : ¬ 1 ≤ x := by linarith
  rw [ite_eq_right hnot1, ite_eq_right hnot2]

@[simp]
theorem oneDimStepHarmonicUnit_zero (s : ℝ) : oneDimStepHarmonicUnit s 0 = 0 := by
  dsimp only [oneDimStepHarmonicUnit]
  rw [abs_zero, ite_eq_left zero_lt_one]
  ring

theorem oneDimStepHarmonicUnit_neg (s x : ℝ) :
    oneDimStepHarmonicUnit s (-x) = -oneDimStepHarmonicUnit s x := by
  dsimp only [oneDimStepHarmonicUnit]
  rw [abs_neg, neg_sq]
  by_cases hx : |x| < 1
  · rw [ite_eq_left hx, ite_eq_left hx]
    ring
  · rw [ite_eq_right hx, ite_eq_right hx]
    have habs : 1 ≤ |x| := not_lt.mp hx
    rcases le_or_gt 1 x with h1 | h1
    · have hn : ¬ 1 ≤ -x := by linarith
      rw [ite_eq_left h1, ite_eq_right hn]
    · have hx_le : x ≤ -1 := by
        rcases le_total 0 x with h0 | h0
        · rw [abs_of_nonneg h0] at habs; linarith
        · rw [abs_of_nonpos h0] at habs; linarith
      have hp : 1 ≤ -x := by linarith
      rw [ite_eq_left hp, ite_eq_right (not_le.mpr h1), neg_neg]

theorem integrableOn_step_kernel {s r₀ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hr₀_nn : 0 ≤ r₀) (hr₀ : r₀ < 1) :
    IntegrableOn (fun t : ℝ ↦ ((t ^ 2 - r₀ ^ 2) * (t ^ 2 - 1) ^ s)⁻¹) (Ioi (1 : ℝ)) volume := by
  have hsub_pos : 0 < 1 - r₀ ^ 2 := by nlinarith
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ((t ^ 2 - r₀ ^ 2) * (t ^ 2 - 1) ^ s)⁻¹) (volume.restrict (Ioi 1)) := by
    refine ContinuousOn.aestronglyMeasurable (s := Ioi (1 : ℝ)) ?_ measurableSet_Ioi
    refine ContinuousOn.inv₀ (ContinuousOn.mul ((continuousOn_id.pow 2).sub continuousOn_const)
      (((continuousOn_id.pow 2).sub continuousOn_const).rpow_const fun t ht ↦
        Or.inl (by
          change (t ^ 2 - 1 : ℝ) ≠ 0
          exact (by nlinarith [mem_Ioi.mp ht] : 0 < t ^ 2 - 1).ne'))) fun t ht ↦
      mul_ne_zero (by nlinarith [mem_Ioi.mp ht] : 0 < t ^ 2 - r₀ ^ 2).ne'
        (Real.rpow_pos_of_pos (by nlinarith [mem_Ioi.mp ht]) _).ne'
  have hi_near : IntegrableOn (fun t : ℝ ↦ ((t ^ 2 - r₀ ^ 2) * (t ^ 2 - 1) ^ s)⁻¹)
      (Ioo (1 : ℝ) 2) volume := by
    have h0 : IntegrableOn (fun u : ℝ ↦ u ^ (-s)) (Ioo (0 : ℝ) 1) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    have hpre : (fun t : ℝ ↦ t - 1) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (1 : ℝ) 2 := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨a, b⟩ <;>
        exact ⟨by linarith, by linarith⟩
    have h1 := ((measurePreserving_sub_right (volume : Measure ℝ) 1).integrableOn_comp_preimage
      (MeasurableEquiv.subRight (1 : ℝ)).measurableEmbedding).mpr h0
    rw [hpre] at h1
    refine (h1.const_mul (1 - r₀ ^ 2)⁻¹).mono' (hmeas.mono_set Ioo_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht1 : 0 < t - 1 := sub_pos.mpr ht.1
    have ht2 : t - 1 ≤ t ^ 2 - 1 := by nlinarith [ht.1]
    have ht_r : 1 - r₀ ^ 2 ≤ t ^ 2 - r₀ ^ 2 := by nlinarith [ht.1]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg (by linarith)
      (Real.rpow_nonneg (by nlinarith [ht.1]) _))), Function.comp_apply]
    calc ((t ^ 2 - r₀ ^ 2) * (t ^ 2 - 1) ^ s)⁻¹
        ≤ ((1 - r₀ ^ 2) * (t - 1) ^ s)⁻¹ := inv_anti₀
          (mul_pos hsub_pos (Real.rpow_pos_of_pos ht1 _))
          (mul_le_mul ht_r (Real.rpow_le_rpow ht1.le ht2 hs₀.le)
            (Real.rpow_nonneg ht1.le _) (by linarith [hsub_pos, ht_r]))
      _ = (1 - r₀ ^ 2)⁻¹ * (t - 1) ^ (-s) := by
          rw [mul_inv, Real.rpow_neg ht1.le]
  have hi_far : IntegrableOn (fun t : ℝ ↦ ((t ^ 2 - r₀ ^ 2) * (t ^ 2 - 1) ^ s)⁻¹)
      (Ici (2 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have h0 : IntegrableOn (fun t : ℝ ↦ (2 : ℝ) ^ (1 + s) * t ^ (-2 - 2 * s))
        (Ioi (2 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) two_pos).const_mul _
    refine h0.mono' (hmeas.mono_set (Ioi_subset_Ioi one_le_two)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht
    have ht_pos : 0 < t := lt_trans two_pos ht
    have h1 : t ^ 2 / 2 ≤ t ^ 2 - r₀ ^ 2 := by nlinarith
    have h2 : t ^ 2 / 2 ≤ t ^ 2 - 1 := by nlinarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg (by nlinarith)
      (Real.rpow_nonneg (by nlinarith) _)))]
    calc ((t ^ 2 - r₀ ^ 2) * (t ^ 2 - 1) ^ s)⁻¹
        ≤ ((t ^ 2 / 2) * (t ^ 2 / 2) ^ s)⁻¹ := inv_anti₀
          (mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _))
          (mul_le_mul h1 (Real.rpow_le_rpow (by positivity) h2 hs₀.le)
            (Real.rpow_nonneg (by positivity) _) (by linarith [h1, sq_nonneg t]))
      _ = (2 : ℝ) ^ (1 + s) * t ^ (-2 - 2 * s) := by
          rw [Real.div_rpow (sq_nonneg t) zero_le_two, ← Real.rpow_two t,
            ← Real.rpow_mul ht_pos.le, show (2 : ℝ) * s = 2 * s by ring]
          have hpow2 : (2 : ℝ) ^ (1 + s) = 2 * (2 : ℝ) ^ s := by
            rw [Real.rpow_add two_pos, Real.rpow_one]
          have hpowt : t ^ (-2 - 2 * s) = (t ^ (2 : ℝ) * t ^ (2 * s))⁻¹ := by
            rw [← Real.rpow_add ht_pos, ← Real.rpow_neg ht_pos.le]; congr 1; ring
          rw [hpow2, hpowt]
          field_simp [ht_pos.ne', (Real.rpow_pos_of_pos ht_pos _).ne',
            (Real.rpow_pos_of_pos two_pos _).ne']
  have hunion : Ioi (1 : ℝ) = Ioo (1 : ℝ) 2 ∪ Ici (2 : ℝ) := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro ht; rcases lt_or_ge t 2 with h | h; exacts [Or.inl ⟨ht, h⟩, Or.inr h]
    · rintro (h | h); exacts [h.1, lt_of_lt_of_le one_lt_two h]
  rw [hunion]
  exact hi_near.union hi_far

/-- Beta-type integral representation of `oneDimStepHarmonicUnit s x` on `(-1, 1)` via the rational
change of variables `u = (t^2 - 1) / (t^2 - x^2)`. -/
private lemma oneDimStepHarmonicUnit_eq_beta_integral {s x : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    oneDimStepHarmonicUnit s x =
      oneDimPoissonConst s *
        ∫ u in Ioo (0 : ℝ) 1,
          u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (x * (1 - u * x ^ 2) ^ (-(1 / 2 : ℝ))) := by
  have hx_abs : |x| < 1 := abs_lt.mpr hx
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  dsimp only [oneDimStepHarmonicUnit]
  rw [ite_eq_left hx_abs]
  let g : ℝ → ℝ := fun t ↦ (t ^ 2 - 1) / (t ^ 2 - x ^ 2)
  have hg_img : g '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hden : 0 < t ^ 2 - x ^ 2 := by nlinarith
      exact ⟨div_pos (by nlinarith) hden, (div_lt_one hden).mpr (by nlinarith)⟩
    · rintro ⟨hu0, hu1⟩
      have hnum : 1 - u < 1 - u * x ^ 2 := by nlinarith
      have hq : 1 < (1 - u * x ^ 2) / (1 - u) := (one_lt_div (sub_pos.mpr hu1)).mpr hnum
      refine ⟨Real.sqrt ((1 - u * x ^ 2) / (1 - u)), Real.lt_sqrt_of_sq_lt (by simpa using hq), ?_⟩
      dsimp only [g]
      rw [Real.sq_sqrt (by positivity)]
      have hden_eq : (1 - u * x ^ 2) / (1 - u) - x ^ 2 = (1 - x ^ 2) / (1 - u) := by
        field_simp [(sub_pos.mpr hu1).ne']; ring
      have hnum_eq : (1 - u * x ^ 2) / (1 - u) - 1 = u * (1 - x ^ 2) / (1 - u) := by
        field_simp [(sub_pos.mpr hu1).ne']; ring
      rw [hden_eq, hnum_eq, div_div_div_cancel_right₀ (sub_pos.mpr hu1).ne',
        mul_div_cancel_right₀ _ h1x2.ne']
  have hg_inj : InjOn g (Ioi (1 : ℝ)) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    rw [mem_Ioi] at ht₁ ht₂
    dsimp only [g] at heq
    have hd1 : 0 < t₁ ^ 2 - x ^ 2 := by nlinarith
    have hd2 : 0 < t₂ ^ 2 - x ^ 2 := by nlinarith
    rw [div_eq_div_iff hd1.ne' hd2.ne'] at heq
    have hsq : t₁ ^ 2 = t₂ ^ 2 := by nlinarith [h1x2]
    nlinarith
  have hg_deriv : ∀ t ∈ Ioi (1 : ℝ),
      HasDerivWithinAt g (2 * t * (1 - x ^ 2) / (t ^ 2 - x ^ 2) ^ 2) (Ioi 1) t := fun t ht ↦ by
    rw [mem_Ioi] at ht
    have hd : 0 < t ^ 2 - x ^ 2 := by nlinarith
    have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 - 1) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).sub_const 1)
    have h2 : HasDerivAt (fun z : ℝ ↦ z ^ 2 - x ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).sub_const (x ^ 2))
    exact ((h1.div h2 hd.ne').congr_deriv (by ring)).hasDerivWithinAt
  rw [← hg_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg_deriv hg_inj]
  have hpull : 2 * oneDimPoissonConst s * x * (1 - x ^ 2) ^ s *
      (∫ t in Ioi (1 : ℝ), ((t ^ 2 - x ^ 2) * (t ^ 2 - 1) ^ s)⁻¹) =
      oneDimPoissonConst s * ∫ t in Ioi (1 : ℝ),
        2 * x * (1 - x ^ 2) ^ s * (((t ^ 2 - x ^ 2) * (t ^ 2 - 1) ^ s)⁻¹) := by
    rw [integral_const_mul]; ring
  rw [hpull]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [mem_Ioi] at ht
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have ht2_1 : 0 < t ^ 2 - 1 := by nlinarith
  have ht2_x : 0 < t ^ 2 - x ^ 2 := by nlinarith
  have h1g : 1 - g t = (1 - x ^ 2) / (t ^ 2 - x ^ 2) := by
    dsimp only [g]; field_simp [ht2_x.ne']; ring
  have h1gx : 1 - g t * x ^ 2 = t ^ 2 * (1 - x ^ 2) / (t ^ 2 - x ^ 2) := by
    dsimp only [g]; field_simp [ht2_x.ne']; ring
  rw [smul_eq_mul, abs_of_pos (div_pos (mul_pos (by positivity) h1x2) (sq_pos_of_pos ht2_x)),
    h1g, h1gx]
  dsimp only [g]
  have h_tsq : (t ^ 2) ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
    rw [← Real.rpow_two t, ← Real.rpow_mul ht_pos.le, show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring,
      Real.rpow_neg_one]
  rw [Real.div_rpow ht2_1.le ht2_x.le, Real.div_rpow h1x2.le ht2_x.le,
    Real.div_rpow (mul_nonneg (sq_nonneg t) h1x2.le) ht2_x.le,
    Real.mul_rpow (sq_nonneg t) h1x2.le, h_tsq]
  have hp_1x2 : (1 - x ^ 2) * (1 - x ^ 2) ^ (s - 1 / 2) * (1 - x ^ 2) ^ (-(1 / 2 : ℝ)) =
      (1 - x ^ 2) ^ s := by
    calc (1 - x ^ 2) * (1 - x ^ 2) ^ (s - 1 / 2) * (1 - x ^ 2) ^ (-(1 / 2 : ℝ))
        = (1 - x ^ 2) ^ (1 : ℝ) * (1 - x ^ 2) ^ (s - 1 / 2) *
            (1 - x ^ 2) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = (1 - x ^ 2) ^ s := by
          rw [← Real.rpow_add h1x2, ← Real.rpow_add h1x2]; congr 1; ring
  have hp_tx : ((t ^ 2 - x ^ 2) ^ (-s))⁻¹ * ((t ^ 2 - x ^ 2) ^ (s - 1 / 2))⁻¹ *
      ((t ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ)))⁻¹ / (t ^ 2 - x ^ 2) ^ 2 = (t ^ 2 - x ^ 2)⁻¹ := by
    rw [← Real.rpow_neg ht2_x.le, ← Real.rpow_neg ht2_x.le, ← Real.rpow_neg ht2_x.le,
      ← Real.rpow_add ht2_x, ← Real.rpow_add ht2_x, ← Real.rpow_two (t ^ 2 - x ^ 2),
      ← Real.rpow_sub ht2_x,
      show - -s + -(s - 1 / 2) + - -(1 / 2 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one]
  rw [Real.rpow_neg ht2_1.le s, mul_inv]
  symm
  calc 2 * t * (1 - x ^ 2) / (t ^ 2 - x ^ 2) ^ 2 *
        (((t ^ 2 - 1) ^ s)⁻¹ / (t ^ 2 - x ^ 2) ^ (-s) *
          ((1 - x ^ 2) ^ (s - 1 / 2) / (t ^ 2 - x ^ 2) ^ (s - 1 / 2)) *
          (x * (t⁻¹ * (1 - x ^ 2) ^ (-(1 / 2 : ℝ)) / (t ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ)))))
      = 2 * x * (t * t⁻¹) *
          ((1 - x ^ 2) * (1 - x ^ 2) ^ (s - 1 / 2) * (1 - x ^ 2) ^ (-(1 / 2 : ℝ))) *
          (((t ^ 2 - x ^ 2) ^ (-s))⁻¹ * ((t ^ 2 - x ^ 2) ^ (s - 1 / 2))⁻¹ *
            ((t ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ)))⁻¹ / (t ^ 2 - x ^ 2) ^ 2) *
          ((t ^ 2 - 1) ^ s)⁻¹ := by
          simp only [div_eq_mul_inv]; ring
    _ = 2 * x * (1 - x ^ 2) ^ s * ((t ^ 2 - x ^ 2)⁻¹ * ((t ^ 2 - 1) ^ s)⁻¹) := by
          rw [mul_inv_cancel₀ ht_pos.ne', mul_one, hp_1x2, hp_tx]; ring

private lemma beta_dom_integrable {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-s) * (1 - u) ^ (s - 1)) (Ioo (0 : ℝ) 1) volume ∧
      (∫ u in Ioo (0 : ℝ) 1, u ^ (-s) * (1 - u) ^ (s - 1)) = (oneDimPoissonConst s)⁻¹ := by
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-s) * (1 - u) ^ (s - 1)) (Ioo (0 : ℝ) 1) volume :=
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1 - s) (b := s)).mpr
      ⟨sub_pos.mpr hs₁, hs₀⟩).congr_fun
      (fun _ _ ↦ by dsimp only; rw [show (1 - s) - 1 = -s by ring]) measurableSet_Ioo
  refine ⟨hint, ?_⟩
  have h := TauCeti.integral_rpow_mul_one_sub_rpow (a := 1 - s) (b := s) (sub_pos.mpr hs₁) hs₀
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ProbabilityTheory.beta, show (1 - s) + s = 1 by ring, Real.Gamma_one, div_one, mul_comm,
    Real.Gamma_mul_Gamma_one_sub] at h
  rw [oneDimPoissonConst_def, inv_div, ← h]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [show (1 - s) - 1 = -s by ring]

private lemma aemeasurable_step_beta_factor {s y p : ℝ} (hy : y ^ 2 < 1) :
    AEStronglyMeasurable
      (fun u : ℝ ↦ u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (1 - u * y ^ 2) ^ p)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine ContinuousOn.aestronglyMeasurable (s := Ioo (0 : ℝ) 1) ?_ measurableSet_Ioo
  have h0 : ContinuousOn (fun u : ℝ ↦ u ^ (-s)) (Ioo (0 : ℝ) 1) :=
    continuousOn_id.rpow_const fun u hu ↦ Or.inl (mem_Ioo.mp hu).1.ne'
  have h1 : ContinuousOn (fun u : ℝ ↦ (1 - u) ^ (s - 1 / 2)) (Ioo (0 : ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦
      Or.inl (sub_pos.mpr (mem_Ioo.mp hu).2).ne'
  have h2 : ContinuousOn (fun u : ℝ ↦ (1 - u * y ^ 2) ^ p) (Ioo (0 : ℝ) 1) :=
    (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).rpow_const fun u hu ↦
      Or.inl (by
        have hu' := mem_Ioo.mp hu
        have hnn : 0 ≤ y ^ 2 := sq_nonneg y
        change (1 - u * y ^ 2 : ℝ) ≠ 0
        exact (by nlinarith [hu'.1, hu'.2, hy, hnn] : 0 < 1 - u * y ^ 2).ne')
  exact (h0.mul h1).mul h2

private lemma step_weight_nonneg {s u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 ≤ u ^ (-s) * (1 - u) ^ (s - 1 / 2) :=
  mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)

/-- Global uniform bound `|oneDimStepHarmonicUnit s x| ≤ 1` for all `x ∈ ℝ`. -/
theorem abs_oneDimStepHarmonicUnit_le_one {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (x : ℝ) :
    |oneDimStepHarmonicUnit s x| ≤ 1 := by
  by_cases hx : |x| < 1
  · rw [oneDimStepHarmonicUnit_eq_beta_integral hs₀ hs₁ (abs_lt.mp hx), abs_mul,
      abs_of_pos (oneDimPoissonConst_pos hs₀ hs₁)]
    obtain ⟨hdom_int, hdom_val⟩ := beta_dom_integrable hs₀ hs₁
    have hx2_lt : x ^ 2 < 1 := by have h := abs_lt.mp hx; nlinarith [h.1, h.2]
    let g_x : ℝ → ℝ := fun u ↦
      u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (x * (1 - u * x ^ 2) ^ (-(1 / 2 : ℝ)))
    have hg_meas : AEStronglyMeasurable g_x (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hm := (aemeasurable_step_beta_factor (s := s) (p := -(1 / 2 : ℝ)) hx2_lt).const_mul x
      exact hm.congr (.of_forall fun u ↦ by dsimp [g_x]; ring)
    have hg_bd : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
        ‖g_x u‖ ≤ u ^ (-s) * (1 - u) ^ (s - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have h1ux : 1 - u ≤ 1 - u * x ^ 2 := by nlinarith [hu.1, hx2_lt, sq_nonneg x]
      dsimp only [g_x]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hu.1 _),
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _),
        abs_of_pos (Real.rpow_pos_of_pos (by linarith [hu.2]) _)]
      calc u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (|x| * (1 - u * x ^ 2) ^ (-(1 / 2 : ℝ)))
          ≤ u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (1 * (1 - u) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hx.le
              (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hu.2) h1ux (by norm_num))
              (Real.rpow_nonneg (by linarith [hu.2, h1ux]) _) zero_le_one) (step_weight_nonneg hu)
        _ = u ^ (-s) * (1 - u) ^ (s - 1) := by
            rw [one_mul, mul_assoc, ← Real.rpow_add (sub_pos.mpr hu.2)]
            congr 2; ring
    have hg_int : Integrable g_x (volume.restrict (Ioo (0 : ℝ) 1)) :=
      hdom_int.mono' hg_meas hg_bd
    have hle : |∫ u in Ioo (0 : ℝ) 1, g_x u| ≤ ∫ u in Ioo (0 : ℝ) 1, u ^ (-s) * (1 - u) ^ (s - 1) :=
      (Real.norm_eq_abs _).symm.trans_le
        ((norm_integral_le_integral_norm g_x).trans (integral_mono_ae hg_int.norm hdom_int hg_bd))
    calc oneDimPoissonConst s * |∫ u in Ioo (0 : ℝ) 1, g_x u|
        ≤ oneDimPoissonConst s * (oneDimPoissonConst s)⁻¹ :=
          mul_le_mul_of_nonneg_left (hle.trans_eq hdom_val) (oneDimPoissonConst_pos hs₀ hs₁).le
      _ = 1 := mul_inv_cancel₀ (oneDimPoissonConst_pos hs₀ hs₁).ne'
  · dsimp only [oneDimStepHarmonicUnit]
    rw [ite_eq_right hx]
    split_ifs <;> simp

theorem hasDerivAt_oneDimStepHarmonicUnit {s x : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (oneDimStepHarmonicUnit s)
      (oneDimPoissonConst s *
        ∫ u in Ioo (0 : ℝ) 1,
          u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (1 - u * x ^ 2) ^ (-(3 / 2 : ℝ))) x := by
  set r₀ : ℝ := (1 + |x|) / 2
  have hx_abs : |x| < 1 := abs_lt.mpr hx
  have hr₀_nn : 0 ≤ r₀ := by dsimp [r₀]; positivity
  have hr₀_lt1 : r₀ < 1 := by dsimp [r₀]; linarith
  have hx_mem : x ∈ ball (0 : ℝ) r₀ := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]; dsimp [r₀]; linarith
  have h1r2 : 0 < 1 - r₀ ^ 2 := by nlinarith [hr₀_nn, hr₀_lt1]
  have hw_int : IntegrableOn (fun u : ℝ ↦ u ^ (-s) * (1 - u) ^ (s - 1 / 2))
      (Ioo (0 : ℝ) 1) volume :=
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1 - s) (b := s + 1 / 2)).mpr
      ⟨sub_pos.mpr hs₁, by linarith⟩).congr_fun
      (fun _ _ ↦ by dsimp only; rw [show (1 - s) - 1 = -s by ring,
        show (s + 1 / 2) - 1 = s - 1 / 2 by ring]) measurableSet_Ioo
  let F : ℝ → ℝ → ℝ := fun y u ↦
    u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (y * (1 - u * y ^ 2) ^ (-(1 / 2 : ℝ)))
  let F' : ℝ → ℝ → ℝ := fun y u ↦
    u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (1 - u * y ^ 2) ^ (-(3 / 2 : ℝ))
  let bound : ℝ → ℝ := fun u ↦
    (1 - r₀ ^ 2) ^ (-(3 / 2 : ℝ)) * (u ^ (-s) * (1 - u) ^ (s - 1 / 2))
  have hF_meas : ∀ y ∈ ball (0 : ℝ) r₀,
      AEStronglyMeasurable (F y) (volume.restrict (Ioo (0 : ℝ) 1)) := fun y hy ↦ by
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
    have hy2 : y ^ 2 < 1 := by
      have h := abs_lt.mp (lt_trans hy hr₀_lt1); nlinarith [h.1, h.2]
    exact ((aemeasurable_step_beta_factor (s := s) (p := -(1 / 2 : ℝ)) hy2).const_mul y).congr
      (.of_forall fun u ↦ by dsimp [F]; ring)
  have hF_int : Integrable (F x) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (hw_int.const_mul (|x| * (1 - r₀ ^ 2) ^ (-(1 / 2 : ℝ)))).mono' (hF_meas x hx_mem) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hx_r : x ^ 2 ≤ r₀ ^ 2 := by
      have : |x| ≤ r₀ := by dsimp [r₀]; linarith
      nlinarith [abs_nonneg x, sq_abs x]
    have h1ux : 1 - r₀ ^ 2 ≤ 1 - u * x ^ 2 := by nlinarith [hu.1, hu.2]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hu.1 _),
      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _),
      abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le h1r2 h1ux) _)]
    calc u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (|x| * (1 - u * x ^ 2) ^ (-(1 / 2 : ℝ)))
        ≤ u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (|x| * (1 - r₀ ^ 2) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos h1r2 h1ux (by norm_num)) (abs_nonneg x))
            (step_weight_nonneg hu)
      _ = |x| * (1 - r₀ ^ 2) ^ (-(1 / 2 : ℝ)) * (u ^ (-s) * (1 - u) ^ (s - 1 / 2)) := by ring
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    aemeasurable_step_beta_factor (by nlinarith [hx.1, hx.2])
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := ball (0 : ℝ) r₀) (bound := bound) (isOpen_ball.mem_nhds hx_mem)
    (Filter.Eventually.mono (isOpen_ball.mem_nhds hx_mem) hF_meas)
    hF_int hF'_meas
    ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun u hu y hy ↦ by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
      have hy_sq : y ^ 2 ≤ r₀ ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
      have h1uy : 1 - r₀ ^ 2 ≤ 1 - u * y ^ 2 := by nlinarith [hu.1, hu.2]
      dsimp only [F', bound]
      rw [Real.norm_of_nonneg (mul_nonneg (step_weight_nonneg hu)
        (Real.rpow_nonneg (lt_of_lt_of_le h1r2 h1uy).le _)), mul_comm ((1 - r₀ ^ 2) ^ _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos h1r2 h1uy (by norm_num : -(3 / 2 : ℝ) ≤ 0))
        (step_weight_nonneg hu)))
    (hw_int.const_mul ((1 - r₀ ^ 2) ^ (-(3 / 2 : ℝ))))
    ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun u hu y hy ↦ by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
      have hy_sq : y ^ 2 ≤ r₀ ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
      have h1uy : 0 < 1 - u * y ^ 2 := by nlinarith [hu.1, hu.2]
      have hd_in : HasDerivAt (fun z : ℝ ↦ 1 - u * z ^ 2) (-2 * u * y) y := by
        simpa [mul_assoc] using (((hasDerivAt_pow 2 y).const_mul u).const_sub 1).congr_deriv
          (by ring)
      have hd_rp : HasDerivAt (fun z : ℝ ↦ (1 - u * z ^ 2) ^ (-(1 / 2 : ℝ)))
          (u * y * (1 - u * y ^ 2) ^ (-(3 / 2 : ℝ))) y :=
        (hd_in.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h1uy.ne')).congr_deriv (by
          rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring)
      have hd_prod := (hasDerivAt_id' y).mul hd_rp
      refine (hd_prod.const_mul (u ^ (-s) * (1 - u) ^ (s - 1 / 2))).congr_deriv ?_
      dsimp only [F']
      have hp : (1 - u * y ^ 2) ^ (-(1 / 2 : ℝ)) =
          (1 - u * y ^ 2) * (1 - u * y ^ 2) ^ (-(3 / 2 : ℝ)) := by
        symm
        calc (1 - u * y ^ 2) * (1 - u * y ^ 2) ^ (-(3 / 2 : ℝ))
            = (1 - u * y ^ 2) ^ (1 : ℝ) * (1 - u * y ^ 2) ^ (-(3 / 2 : ℝ)) := by
              rw [Real.rpow_one]
          _ = (1 - u * y ^ 2) ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_add h1uy]; congr 1; norm_num
      rw [one_mul, hp]
      ring))).2
  have hev : (fun y : ℝ ↦ oneDimPoissonConst s * ∫ u in Ioo (0 : ℝ) 1, F y u) =ᶠ[𝓝 x]
      oneDimStepHarmonicUnit s := by
    have hx_oo : Ioo (-1 : ℝ) 1 ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
    filter_upwards [hx_oo] with y hy
    exact (oneDimStepHarmonicUnit_eq_beta_integral hs₀ hs₁ hy).symm
  exact (hdiff.const_mul (oneDimPoissonConst s)).congr_of_eventuallyEq hev.symm

/-- Global continuity of `oneDimStepHarmonicUnit s` on `ℝ`. -/
theorem continuous_oneDimStepHarmonicUnit {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    Continuous (oneDimStepHarmonicUnit s) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases lt_trichotomy |x₀| 1 with hlt | heq | hgt
  · exact (hasDerivAt_oneDimStepHarmonicUnit hs₀ hs₁ (abs_lt.mp hlt)).continuousAt
  · have hlim1 : Tendsto (oneDimStepHarmonicUnit s) (𝓝[<] 1) (𝓝 1) := by
      obtain ⟨hdom_int, hdom_val⟩ := beta_dom_integrable hs₀ hs₁
      have hconv : Tendsto (fun x : ℝ ↦
          ∫ u in Ioo (0 : ℝ) 1,
            u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (x * (1 - u * x ^ 2) ^ (-(1 / 2 : ℝ))))
          (𝓝[<] 1) (𝓝 ((oneDimPoissonConst s)⁻¹)) := by
        rw [← hdom_val]
        refine tendsto_integral_filter_of_dominated_convergence
          (μ := volume.restrict (Ioo (0 : ℝ) 1)) (l := 𝓝[<] 1)
          (bound := fun u ↦ u ^ (-s) * (1 - u) ^ (s - 1)) ?_ ?_ hdom_int ?_
        · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
          have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
          exact ((aemeasurable_step_beta_factor (s := s) (p := -(1 / 2 : ℝ)) hx2).const_mul x).congr
            (.of_forall fun u ↦ by dsimp only; ring)
        · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
          have h1ux : 1 - u ≤ 1 - u * x ^ 2 := by nlinarith [hu.1]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos hu.1 _),
            abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _),
            abs_of_pos hx.1,
            abs_of_pos (Real.rpow_pos_of_pos (by linarith [hu.2]) _)]
          calc u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (x * (1 - u * x ^ 2) ^ (-(1 / 2 : ℝ)))
              ≤ u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (1 * (1 - u) ^ (-(1 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hx.2.le
                  (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hu.2) h1ux (by norm_num))
                  (Real.rpow_nonneg (by linarith [hu.2, h1ux]) _) zero_le_one)
                  (step_weight_nonneg hu)
            _ = u ^ (-s) * (1 - u) ^ (s - 1) := by
                rw [one_mul, mul_assoc, ← Real.rpow_add (sub_pos.mpr hu.2)]
                congr 2; ring
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have hc : ContinuousAt (fun x : ℝ ↦
              u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (x * (1 - u * x ^ 2) ^ (-(1 / 2 : ℝ)))) 1 := by
            refine ContinuousAt.mul continuousAt_const (ContinuousAt.mul continuousAt_id ?_)
            exact ContinuousAt.rpow_const (continuousAt_const.sub
              (continuousAt_const.mul (continuousAt_id.pow 2)))
              (Or.inl (by linarith [hu.2] : 0 < 1 - u * (1 : ℝ) ^ 2).ne')
          have hval : u ^ (-s) * (1 - u) ^ (s - 1 / 2) *
              ((1 : ℝ) * (1 - u * (1 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) =
              u ^ (-s) * (1 - u) ^ (s - 1) := by
            rw [one_pow, mul_one, one_mul, mul_assoc, ← Real.rpow_add (sub_pos.mpr hu.2)]
            congr 2; ring
          rw [← hval]
          exact hc.tendsto.mono_left nhdsWithin_le_nhds
      have hm := hconv.const_mul (oneDimPoissonConst s)
      rw [mul_inv_cancel₀ (oneDimPoissonConst_pos hs₀ hs₁).ne'] at hm
      exact hm.congr' (Filter.Eventually.mono (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))
        fun x hx ↦ (oneDimStepHarmonicUnit_eq_beta_integral hs₀ hs₁
          ⟨by linarith [hx.1], hx.2⟩).symm)
    have hcont1 : ContinuousAt (oneDimStepHarmonicUnit s) 1 := by
      refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
      · rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt,
          oneDimStepHarmonicUnit_of_one_le le_rfl]
        exact hlim1
      · rw [ContinuousWithinAt, oneDimStepHarmonicUnit_of_one_le le_rfl]
        exact tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun x hx ↦
          (oneDimStepHarmonicUnit_of_one_le hx).symm)
    rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp heq with rfl | rfl
    · exact hcont1
    · have heq_fn : oneDimStepHarmonicUnit s = fun x ↦ -oneDimStepHarmonicUnit s (-x) := by
        ext x; rw [oneDimStepHarmonicUnit_neg, neg_neg]
      rw [heq_fn]
      have hcont_at : ContinuousAt (oneDimStepHarmonicUnit s) (-(-1 : ℝ)) := by
        simpa using hcont1
      exact (ContinuousAt.comp hcont_at (continuous_neg.continuousAt (x := (-1 : ℝ)))).neg
  · rcases lt_or_ge 0 x₀ with hx_pos | hx_neg
    · rw [abs_of_pos hx_pos] at hgt
      refine continuousAt_const.congr (Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt)
        fun y hy ↦ (oneDimStepHarmonicUnit_of_one_le (le_of_lt hy)).symm)
    · rw [abs_of_nonpos hx_neg] at hgt
      have hx_lt : x₀ < -1 := by linarith
      refine continuousAt_const.congr (Filter.Eventually.mono (isOpen_Iio.mem_nhds hx_lt)
        fun y hy ↦ (oneDimStepHarmonicUnit_of_le_neg_one (le_of_lt hy)).symm)

/-- Local `C^{1,1}` regularity of `oneDimStepHarmonicUnit s` on `(-1, 1)`. -/
theorem isLocC11On_oneDimStepHarmonicUnit {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    MeasureTheory.IsLocC11On (oneDimStepHarmonicUnit s) (Ioo (-1 : ℝ) 1) := by
  rw [MeasureTheory.isLocC11On_iff]
  refine ⟨fun x hx ↦
    (hasDerivAt_oneDimStepHarmonicUnit hs₀ hs₁ hx).differentiableAt.differentiableWithinAt,
    fun x₀ hx₀ ↦ ?_⟩
  set r : ℝ := (1 - |x₀|) / 2
  have hx₀_abs : |x₀| < 1 := abs_lt.mpr hx₀
  have hr_pos : 0 < r := half_pos (sub_pos.mpr hx₀_abs)
  set r₁ : ℝ := |x₀| + r
  have hr₁_nn : 0 ≤ r₁ := by positivity
  have hr₁_eq : r₁ = (1 + |x₀|) / 2 := by dsimp [r₁, r]; ring
  have hr₁_lt1 : r₁ < 1 := by linarith
  have h1r1_pos : 0 < 1 - r₁ ^ 2 := by nlinarith [hr₁_nn, hr₁_lt1]
  have hball_sub : ball x₀ r ⊆ Ioo (-1 : ℝ) 1 := fun y hy ↦ by
    rw [mem_ball, Real.dist_eq] at hy
    have habs_y : |y| < r₁ := by
      calc |y| = |(y - x₀) + x₀| := by ring_nf
        _ ≤ |y - x₀| + |x₀| := abs_add_le _ _
        _ < r + |x₀| := by linarith
        _ = r₁ := add_comm _ _
    exact abs_lt.mp (lt_trans habs_y hr₁_lt1)
  have hw_int : IntegrableOn (fun u : ℝ ↦ u ^ (-s) * (1 - u) ^ (s - 1 / 2))
      (Ioo (0 : ℝ) 1) volume :=
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1 - s) (b := s + 1 / 2)).mpr
      ⟨sub_pos.mpr hs₁, by linarith⟩).congr_fun
      (fun _ _ ↦ by dsimp only; rw [show (1 - s) - 1 = -s by ring,
        show (s + 1 / 2) - 1 = s - 1 / 2 by ring]) measurableSet_Ioo
  set K_lip : ℝ := oneDimPoissonConst s * (3 * (1 - r₁ ^ 2) ^ (-(5 / 2 : ℝ))) *
    ∫ u in Ioo (0 : ℝ) 1, u ^ (-s) * (1 - u) ^ (s - 1 / 2)
  have hK_nn : 0 ≤ K_lip := mul_nonneg (mul_nonneg (oneDimPoissonConst_pos hs₀ hs₁).le
    (by positivity)) (setIntegral_nonneg measurableSet_Ioo fun u hu ↦ step_weight_nonneg hu)
  let K_nn : ℝ≥0 := ⟨K_lip, hK_nn⟩
  refine ⟨r, hr_pos, K_nn, hball_sub,
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hy_oo := hball_sub hy
  have hz_oo := hball_sub hz
  have hf_y := (hasDerivAt_oneDimStepHarmonicUnit hs₀ hs₁ hy_oo).hasFDerivAt.fderiv
  have hf_z := (hasDerivAt_oneDimStepHarmonicUnit hs₀ hs₁ hz_oo).hasFDerivAt.fderiv
  rw [dist_eq_norm, hf_y, hf_z]
  set Iy : ℝ := ∫ u in Ioo (0 : ℝ) 1,
    u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (1 - u * y ^ 2) ^ (-(3 / 2 : ℝ))
  set Iz : ℝ := ∫ u in Ioo (0 : ℝ) 1,
    u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (1 - u * z ^ 2) ^ (-(3 / 2 : ℝ))
  have hop : ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (oneDimPoissonConst s * Iy) -
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (oneDimPoissonConst s * Iz)‖ ≤
      |oneDimPoissonConst s * Iy - oneDimPoissonConst s * Iz| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
    change |((1 : ℝ →L[ℝ] ℝ) v) * (oneDimPoissonConst s * Iy) -
      ((1 : ℝ →L[ℝ] ℝ) v) * (oneDimPoissonConst s * Iz)| ≤
      |oneDimPoissonConst s * Iy - oneDimPoissonConst s * Iz| * |v|
    have h1v : (1 : ℝ →L[ℝ] ℝ) v = v := rfl
    rw [h1v, ← mul_sub, abs_mul, mul_comm]
  refine hop.trans ?_
  have habs_y : |y| ≤ r₁ := by
    rw [mem_ball, Real.dist_eq] at hy
    calc |y| = |(y - x₀) + x₀| := by ring_nf
      _ ≤ |y - x₀| + |x₀| := abs_add_le _ _
      _ ≤ r + |x₀| := by linarith
      _ = r₁ := add_comm _ _
  have habs_z : |z| ≤ r₁ := by
    rw [mem_ball, Real.dist_eq] at hz
    calc |z| = |(z - x₀) + x₀| := by ring_nf
      _ ≤ |z - x₀| + |x₀| := abs_add_le _ _
      _ ≤ r + |x₀| := by linarith
      _ = r₁ := add_comm _ _
  have hint_w : ∀ w : ℝ, |w| ≤ r₁ →
      IntegrableOn (fun u : ℝ ↦
        u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (1 - u * w ^ 2) ^ (-(3 / 2 : ℝ)))
        (Ioo (0 : ℝ) 1) volume := fun w hw ↦ by
    have hw2 : w ^ 2 ≤ r₁ ^ 2 := by nlinarith [abs_nonneg w, sq_abs w]
    refine (hw_int.const_mul ((1 - r₁ ^ 2) ^ (-(3 / 2 : ℝ)))).mono'
      (aemeasurable_step_beta_factor (by linarith)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h1uw : 1 - r₁ ^ 2 ≤ 1 - u * w ^ 2 := by nlinarith [hu.1, hu.2]
    rw [Real.norm_of_nonneg (mul_nonneg (step_weight_nonneg hu)
      (Real.rpow_nonneg (lt_of_lt_of_le h1r1_pos h1uw).le _)), mul_comm ((1 - r₁ ^ 2) ^ _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos h1r1_pos h1uw (by norm_num)) (step_weight_nonneg hu)
  have hK_coe : (K_nn : ℝ) = K_lip := rfl
  dsimp only [Iy, Iz]
  rw [← mul_sub, ← integral_sub (hint_w y habs_y) (hint_w z habs_z), abs_mul,
    abs_of_pos (oneDimPoissonConst_pos hs₀ hs₁), hK_coe, Real.dist_eq]
  have hdiff_pt : ∀ u ∈ Ioo (0 : ℝ) 1,
      |(1 - u * y ^ 2) ^ (-(3 / 2 : ℝ)) - (1 - u * z ^ 2) ^ (-(3 / 2 : ℝ))| ≤
        3 * (1 - r₁ ^ 2) ^ (-(5 / 2 : ℝ)) * |y - z| := fun u hu ↦ by
    have hmvt := (convex_Icc (-r₁) r₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun w : ℝ ↦ (1 - u * w ^ 2) ^ (-(3 / 2 : ℝ)))
      (f' := fun w : ℝ ↦ 3 * u * w * (1 - u * w ^ 2) ^ (-(5 / 2 : ℝ)))
      (C := 3 * (1 - r₁ ^ 2) ^ (-(5 / 2 : ℝ)))
      (fun w hw ↦ by
        have hw2 : w ^ 2 ≤ r₁ ^ 2 := by nlinarith [hw.1, hw.2]
        have h1uw : 0 < 1 - u * w ^ 2 := by nlinarith [hu.1, hu.2]
        have hd_in : HasDerivAt (fun q : ℝ ↦ 1 - u * q ^ 2) (-2 * u * w) w := by
          simpa [mul_assoc] using (((hasDerivAt_pow 2 w).const_mul u).const_sub 1).congr_deriv
            (by ring)
        exact ((hd_in.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl h1uw.ne')).congr_deriv (by
          rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring)).hasDerivWithinAt)
      (fun w hw ↦ by
        have hw2 : w ^ 2 ≤ r₁ ^ 2 := by nlinarith [hw.1, hw.2]
        have hw_abs : |w| ≤ 1 := (abs_le.mpr hw).trans hr₁_lt1.le
        have h1uw : 1 - r₁ ^ 2 ≤ 1 - u * w ^ 2 := by nlinarith [hu.1, hu.2]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num),
          abs_of_pos hu.1, abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le h1r1_pos h1uw) _)]
        calc 3 * u * |w| * (1 - u * w ^ 2) ^ (-(5 / 2 : ℝ))
            ≤ 3 * 1 * 1 * (1 - r₁ ^ 2) ^ (-(5 / 2 : ℝ)) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hu.2.le (by norm_num)) hw_abs
                (abs_nonneg w) (by norm_num))
                (Real.rpow_le_rpow_of_nonpos h1r1_pos h1uw (by norm_num))
                (Real.rpow_nonneg (lt_of_lt_of_le h1r1_pos h1uw).le _) (by norm_num)
          _ = 3 * (1 - r₁ ^ 2) ^ (-(5 / 2 : ℝ)) := by ring)
      (abs_le.mp habs_z) (abs_le.mp habs_y)
    simpa [Real.norm_eq_abs] using hmvt
  have hint_le : |∫ u in Ioo (0 : ℝ) 1,
      (u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (1 - u * y ^ 2) ^ (-(3 / 2 : ℝ)) -
        u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (1 - u * z ^ 2) ^ (-(3 / 2 : ℝ)))| ≤
      (3 * (1 - r₁ ^ 2) ^ (-(5 / 2 : ℝ)) * |y - z|) *
        ∫ u in Ioo (0 : ℝ) 1, u ^ (-s) * (1 - u) ^ (s - 1 / 2) := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae ((hint_w y habs_y).sub (hint_w z habs_z)).norm (hw_int.const_mul _) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hu.1 _),
      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _), mul_comm _ (u ^ (-s) * _)]
    exact mul_le_mul_of_nonneg_left (hdiff_pt u hu) (step_weight_nonneg hu)
  calc oneDimPoissonConst s * |∫ u in Ioo (0 : ℝ) 1,
          (u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (1 - u * y ^ 2) ^ (-(3 / 2 : ℝ)) -
            u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (1 - u * z ^ 2) ^ (-(3 / 2 : ℝ)))|
      ≤ oneDimPoissonConst s * ((3 * (1 - r₁ ^ 2) ^ (-(5 / 2 : ℝ)) * |y - z|) *
          ∫ u in Ioo (0 : ℝ) 1, u ^ (-s) * (1 - u) ^ (s - 1 / 2)) :=
        mul_le_mul_of_nonneg_left hint_le (oneDimPoissonConst_pos hs₀ hs₁).le
    _ = K_lip * |y - z| := by dsimp [K_lip]; ring

theorem memWeightedLs_of_bounded_aestronglyMeasurable {s B : ℝ} (hs₀ : 0 < s) (_hB : 0 ≤ B)
    {v : ℝ → ℝ} (hv_meas : AEStronglyMeasurable v volume) (hv_bd : ∀ y : ℝ, |v y| ≤ B) :
    MemWeightedLs s v :=
  MemWeightedLs.of_bounded hs₀ hv_meas (.of_forall hv_bd)

theorem memWeightedLs_oneDimStepHarmonicUnit {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    MemWeightedLs s (oneDimStepHarmonicUnit s) :=
  memWeightedLs_of_bounded_aestronglyMeasurable hs₀ zero_le_one
    (continuous_oneDimStepHarmonicUnit hs₀ hs₁).aestronglyMeasurable
    (abs_oneDimStepHarmonicUnit_le_one hs₀ hs₁)

/-- Strict monotonicity of `oneDimStepHarmonicUnit s` on `[-1, 1]`. -/
theorem strictMonoOn_oneDimStepHarmonicUnit {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    StrictMonoOn (oneDimStepHarmonicUnit s) (Icc (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1)
    (continuous_oneDimStepHarmonicUnit hs₀ hs₁).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_oneDimStepHarmonicUnit hs₀ hs₁ hx).deriv]
  refine mul_pos (oneDimPoissonConst_pos hs₀ hs₁) ?_
  have hw_int : IntegrableOn
      (fun u : ℝ ↦ u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (1 - u * x ^ 2) ^ (-(3 / 2 : ℝ)))
      (Ioo (0 : ℝ) 1) volume := by
    have hbase : IntegrableOn (fun u : ℝ ↦ u ^ (-s) * (1 - u) ^ (s - 1 / 2))
        (Ioo (0 : ℝ) 1) volume :=
      ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1 - s) (b := s + 1 / 2)).mpr
        ⟨sub_pos.mpr hs₁, by linarith⟩).congr_fun
        (fun _ _ ↦ by
          dsimp only
          rw [show (1 - s) - 1 = -s by ring, show (s + 1 / 2) - 1 = s - 1 / 2 by ring])
        measurableSet_Ioo
    have hx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    refine (hbase.const_mul ((1 - x ^ 2) ^ (-(3 / 2 : ℝ)))).mono'
      (aemeasurable_step_beta_factor (by nlinarith [hx.1, hx.2])) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h1ux : 1 - x ^ 2 ≤ 1 - u * x ^ 2 := by nlinarith [hu.1, hu.2, sq_nonneg x]
    rw [Real.norm_of_nonneg (mul_nonneg (step_weight_nonneg hu)
      (Real.rpow_nonneg (lt_of_lt_of_le hx2 h1ux).le _)), mul_comm ((1 - x ^ 2) ^ _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx2 h1ux (by norm_num)) (step_weight_nonneg hu)
  have hsub : (∫ _u in Ioo (1 / 4 : ℝ) (3 / 4), (4 : ℝ) ^ (-1 : ℝ)) ≤
      ∫ u in Ioo (0 : ℝ) 1,
        u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (1 - u * x ^ 2) ^ (-(3 / 2 : ℝ)) := by
    have hI_sub : Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Ioo (0 : ℝ) 1 :=
      fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine (setIntegral_mono_on (integrableOn_const (hs := by simp))
      (hw_int.mono_set hI_sub) measurableSet_Ioo fun u hu ↦ ?_).trans
      (setIntegral_mono_set hw_int
        ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun u hu ↦
          mul_nonneg (step_weight_nonneg hu)
            (Real.rpow_nonneg (by nlinarith [hu.1, hu.2, hx.1, hx.2]) _)))
        (Eventually.of_forall hI_sub))
    have hu1 : (1 : ℝ) ≤ u ^ (-s) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [hu.1]) (by linarith [hu.2])
        (by linarith)
    have hu2 : (4 : ℝ) ^ (-1 : ℝ) ≤ (1 - u) ^ (s - 1 / 2) := by
      have h1u_pos : 0 < 1 - u := by linarith [hu.2]
      rcases le_or_gt (1 / 2 : ℝ) s with hge | hlt
      · calc (4 : ℝ) ^ (-1 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 : ℝ) := by norm_num
          _ ≤ (1 / 4 : ℝ) ^ (s - 1 / 2) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          _ ≤ (1 - u) ^ (s - 1 / 2) :=
              Real.rpow_le_rpow (by norm_num) (by linarith [hu.2]) (by linarith)
      · exact (by norm_num : (4 : ℝ) ^ (-1 : ℝ) ≤ 1).trans
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1u_pos (by linarith [hu.1]) (by linarith))
    have hu3 : (1 : ℝ) ≤ (1 - u * x ^ 2) ^ (-(3 / 2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by nlinarith [hu.1, hu.2, hx.1, hx.2])
        (by nlinarith [hu.1, sq_nonneg x]) (by norm_num)
    calc (4 : ℝ) ^ (-1 : ℝ) = 1 * (4 : ℝ) ^ (-1 : ℝ) * 1 := by ring
      _ ≤ u ^ (-s) * (1 - u) ^ (s - 1 / 2) * (1 - u * x ^ 2) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul (mul_le_mul hu1 hu2 (by positivity) (by positivity)) hu3
            zero_le_one (mul_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _)
              (Real.rpow_nonneg (by linarith [hu.2]) _))
  have hpos_c : 0 < ∫ _u in Ioo (1 / 4 : ℝ) (3 / 4), (4 : ℝ) ^ (-1 : ℝ) := by
    rw [setIntegral_const, Real.volume_real_Ioo, show (3 / 4 : ℝ) - 1 / 4 = 1 / 2 by norm_num,
      max_eq_left (by norm_num), smul_eq_mul]
    positivity
  exact lt_of_lt_of_le hpos_c hsub

/-- Non-strict monotonicity on `ℝ`: `oneDimStepHarmonicUnit s` is constant on `[1, ∞)` and hence
not strictly increasing on all of `ℝ`. -/
theorem not_strictMono_oneDimStepHarmonicUnit (s : ℝ) :
    ¬ StrictMono (oneDimStepHarmonicUnit s) := by
  intro hsm
  have hlt := hsm one_lt_two
  rw [oneDimStepHarmonicUnit_of_one_le le_rfl,
    oneDimStepHarmonicUnit_of_one_le one_le_two] at hlt
  exact lt_irrefl _ hlt

end StepHarmonicUnit

end TauCeti.RealFracSobolev
