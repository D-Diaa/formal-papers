module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Explicit Four-Term Helffer--Sjöstrand Formula for Spectral Measures

This file establishes an explicit four-term Helffer--Sjöstrand representation for finite measures
on `ℝ`, using piecewise-quintic `C²` smoothed indicator test functions `hsTest E η` (equal to `1`
on `[-7/2, E]` and `0` outside `(-4, E + η)`) and a `C¹` vertical cutoff `hsCutoff` on `[0, 1]`
equal to `1` on `[0, 1/2]` and `0` at `1`.

The derivatives of `hsTest E η` are supported inside `(-4, -7/2) ∪ (E, E + η)`.

## Main declarations

* `ProbabilityTheory.hsCutoff`, `ProbabilityTheory.hsCutoffDeriv`: `C¹` vertical cutoff on
  `[0, 1]`.
* `ProbabilityTheory.hsTest`, `ProbabilityTheory.hsTestDeriv`, `ProbabilityTheory.hsTestDeriv2`:
  `C²` smoothed indicator test function and its first two derivatives.
* `ProbabilityTheory.bulk_re_resTrans`, `ProbabilityTheory.mul_im_resolventTransform_mono`:
  elementary resolvent transform identities.
* `ProbabilityTheory.helffer_sjostrand_measure`: four-term Helffer--Sjöstrand identity for any
  finite measure `μ` on `ℝ`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal Topology

namespace ProbabilityTheory

/-- Real part of the Stieltjes / resolvent transform of a finite measure. -/
theorem bulk_re_resTrans {μ : Measure ℝ} [IsFiniteMeasure μ]
    {z : ℂ} (hz : z.im ≠ 0) :
    (resolventTransform μ z).re =
      ∫ x, (x - z.re) / ((x - z.re) ^ 2 + z.im ^ 2) ∂μ := by
  have hint := integrable_resolvent_of_im_ne_zero (μ := μ) hz
  rw [resolventTransform_apply, show (∫ x, resolvent z x ∂μ).re =
      ∫ x, (resolvent z x).re ∂μ from (Complex.reCLM.integral_comp_comm hint).symm]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, Complex.inv_re,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_sub]
  ring

/-- Monotonicity of `y ↦ y * Im m_μ(x + iy)` for `y > 0`. -/
theorem mul_im_resolventTransform_mono {μ : Measure ℝ} [IsFiniteMeasure μ]
    (x : ℝ) {y η : ℝ} (hy : 0 < y) (hyη : y ≤ η) :
    y * (resolventTransform μ (⟨x, y⟩ : ℂ)).im ≤
      η * (resolventTransform μ (⟨x, η⟩ : ℂ)).im := by
  rw [MeasureTheory.im_resolventTransform, MeasureTheory.im_resolventTransform,
    ← integral_const_mul, ← integral_const_mul]
  have hη : 0 < η := lt_of_lt_of_le hy hyη
  have hInt (t : ℝ) (ht : 0 < t) :
      Integrable (fun lam : ℝ ↦ t * (t / ((lam - x) ^ 2 + t ^ 2))) μ := by
    have hm : AEStronglyMeasurable (fun lam : ℝ ↦ t * (t / ((lam - x) ^ 2 + t ^ 2))) μ :=
      (continuous_const.mul (continuous_const.div (by fun_prop)
        fun lam ↦ by positivity)).aestronglyMeasurable
    refine Integrable.of_bound hm 1 (ae_of_all _ fun lam ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_div_assoc,
      div_le_one (by positivity)]
    nlinarith [sq_nonneg (lam - x)]
  refine integral_mono (hInt y hy) (hInt η hη) fun lam ↦ ?_
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : y ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hy.le hyη 2
  nlinarith [sq_nonneg (lam - x)]

/-! ### Section 1: Explicit `C²` quintic ramp and Helffer--Sjöstrand test functions -/

section TestFunctions

private lemma hasDerivAt_piecewise_unit {p p' : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hp : ∀ t, HasDerivAt p (p' t) t)
    (hp0 : p 0 = c₀) (hp1 : p 1 = c₁) (hp'0 : p' 0 = 0) (hp'1 : p' 1 = 0) (t : ℝ) :
    HasDerivAt (fun s ↦ if s ≤ 0 then c₀ else if 1 ≤ s then c₁ else p s)
      (if t ≤ 0 then 0 else if 1 ≤ t then 0 else p' t) t := by
  set f : ℝ → ℝ := fun s ↦ if s ≤ 0 then c₀ else if 1 ≤ s then c₁ else p s
  by_cases hlt0 : t < 0
  · simp only [hlt0.le, ↓reduceIte]
    exact (hasDerivAt_const t c₀).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt0) fun s hs ↦ by simp [f, hs.le])
  · by_cases hgt1 : 1 < t
    · simp only [show ¬ t ≤ 0 by linarith, hgt1.le, ↓reduceIte]
      exact (hasDerivAt_const t c₁).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt1) fun s hs ↦ by
          simp [f, not_le.mpr (lt_trans zero_lt_one hs), hs.le])
    · by_cases ht0 : t = 0
      · subst ht0
        simp only [le_rfl, ↓reduceIte]
        have hL : HasDerivWithinAt f 0 (Iic 0) 0 :=
          (hasDerivWithinAt_const 0 (Iic 0) c₀).congr (fun s hs ↦ by simp [f, hs.out])
            (by simp [f])
        have hR : HasDerivWithinAt f 0 (Ici 0) 0 := by
          have hev : f =ᶠ[𝓝[Ici (0 : ℝ)] 0] p := by
            filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one),
              self_mem_nhdsWithin] with s hs1 hs0
            by_cases h0 : s = 0
            · subst h0; simp [f, hp0]
            · have hpos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h0)
              simp [f, not_le.mpr hpos, not_le.mpr hs1]
          have h0 := (hp 0).hasDerivWithinAt (s := Ici 0)
          rw [hp'0] at h0
          exact h0.congr_of_eventuallyEq hev (by simp [f, hp0])
        rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
        exact hL.union hR
      · by_cases ht1 : t = 1
        · subst ht1
          simp only [show ¬ (1 : ℝ) ≤ 0 by norm_num, le_rfl, ↓reduceIte]
          have hR : HasDerivWithinAt f 0 (Ici 1) 1 :=
            (hasDerivWithinAt_const 1 (Ici 1) c₁).congr
              (fun s hs ↦ by simp [f, not_le.mpr (lt_of_lt_of_le zero_lt_one hs.out), hs.out])
              (by simp [f])
          have hL : HasDerivWithinAt f 0 (Iic 1) 1 := by
            have hev : f =ᶠ[𝓝[Iic (1 : ℝ)] 1] p := by
              filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one),
                self_mem_nhdsWithin] with s hs0 hs1
              by_cases h1 : s = 1
              · subst h1; simp [f, hp1]
              · have hlt : s < 1 := lt_of_le_of_ne hs1 h1
                simp [f, not_le.mpr hs0, not_le.mpr hlt]
            have h1 := (hp 1).hasDerivWithinAt (s := Iic 1)
            rw [hp'1] at h1
            exact h1.congr_of_eventuallyEq hev (by simp [f, hp1])
          rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
          exact hL.union hR
        · have ht_mem : t ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne (le_of_not_gt hlt0) (Ne.symm ht0),
             lt_of_le_of_ne (le_of_not_gt hgt1) ht1⟩
          simp only [not_le.mpr ht_mem.1, not_le.mpr ht_mem.2, ↓reduceIte]
          exact (hp t).congr_of_eventuallyEq
            (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_mem) fun s hs ↦ by
              simp [f, not_le.mpr hs.1, not_le.mpr hs.2])

private def quinticStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5

private def quinticStepDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 30 * t ^ 2 * (1 - t) ^ 2

private def quinticStepDeriv2 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 60 * t * (1 - t) * (1 - 2 * t)

private lemma quinticStep_of_le_zero {t : ℝ} (ht : t ≤ 0) : quinticStep t = 0 := by
  simp [quinticStep, ht]

private lemma quinticStep_of_one_le {t : ℝ} (ht : 1 ≤ t) : quinticStep t = 1 := by
  have hnot : ¬ t ≤ 0 := by linarith
  simp [quinticStep, hnot, ht]

private lemma quinticStepDeriv_of_le_zero {t : ℝ} (ht : t ≤ 0) : quinticStepDeriv t = 0 := by
  simp [quinticStepDeriv, ht]

private lemma quinticStepDeriv_of_one_le {t : ℝ} (ht : 1 ≤ t) : quinticStepDeriv t = 0 := by
  have hnot : ¬ t ≤ 0 := by linarith
  simp [quinticStepDeriv, hnot, ht]

private lemma quinticStepDeriv2_of_le_zero {t : ℝ} (ht : t ≤ 0) : quinticStepDeriv2 t = 0 := by
  simp [quinticStepDeriv2, ht]

private lemma quinticStepDeriv2_of_one_le {t : ℝ} (ht : 1 ≤ t) : quinticStepDeriv2 t = 0 := by
  have hnot : ¬ t ≤ 0 := by linarith
  simp [quinticStepDeriv2, hnot, ht]

private lemma quinticStepDeriv_nonneg (t : ℝ) : 0 ≤ quinticStepDeriv t := by
  unfold quinticStepDeriv
  split_ifs <;> positivity

private lemma quinticStepDeriv_le (t : ℝ) : quinticStepDeriv t ≤ 2 := by
  unfold quinticStepDeriv
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have hprod : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hsq : (t * (1 - t)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) hprod 2
    nlinarith [show 30 * t ^ 2 * (1 - t) ^ 2 = 30 * (t * (1 - t)) ^ 2 by ring]

private lemma abs_quinticStepDeriv2_le (t : ℝ) : |quinticStepDeriv2 t| ≤ 15 := by
  unfold quinticStepDeriv2
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have hprod : 0 ≤ t * (1 - t) ∧ t * (1 - t) ≤ 1 / 4 :=
      ⟨by nlinarith, by nlinarith [sq_nonneg (t - 1 / 2)]⟩
    have h2 : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show 60 * t * (1 - t) * (1 - 2 * t) = (60 * (t * (1 - t))) * (1 - 2 * t) by ring,
      abs_mul, abs_of_nonneg (by nlinarith)]
    nlinarith

private lemma hasDerivAt_quinticStep (t : ℝ) :
    HasDerivAt quinticStep (quinticStepDeriv t) t := by
  unfold quinticStep quinticStepDeriv
  exact hasDerivAt_piecewise_unit (c₀ := 0) (c₁ := 1)
    (p' := fun s ↦ 30 * s ^ 2 * (1 - s) ^ 2)
    (fun s ↦ by
      have h1 := (((hasDerivAt_pow 3 s).const_mul 10).sub
        ((hasDerivAt_pow 4 s).const_mul 15)).add ((hasDerivAt_pow 5 s).const_mul 6)
      exact h1.congr_deriv (by ring))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t

private lemma hasDerivAt_quinticStepDeriv (t : ℝ) :
    HasDerivAt quinticStepDeriv (quinticStepDeriv2 t) t := by
  unfold quinticStepDeriv quinticStepDeriv2
  exact hasDerivAt_piecewise_unit (c₀ := 0) (c₁ := 0)
    (p' := fun s ↦ 60 * s * (1 - s) * (1 - 2 * s))
    (fun s ↦ by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
      have h1 := ((hasDerivAt_pow 2 s).const_mul 30).mul (hsub.pow 2)
      exact h1.congr_deriv (by dsimp only [Pi.pow_apply]; ring))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t

private lemma continuous_quinticStepDeriv2 : Continuous quinticStepDeriv2 := by
  unfold quinticStepDeriv2
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le continuous_const (by fun_prop) continuous_const continuous_id ?_
    intro x hx; rw [← hx]; norm_num
  · intro x hx; rw [hx]; norm_num

private lemma monotone_quinticStep : Monotone quinticStep :=
  monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_quinticStep t).differentiableAt)
    fun t ↦ by rw [(hasDerivAt_quinticStep t).deriv]; exact quinticStepDeriv_nonneg t

private lemma quinticStep_mem_Icc (t : ℝ) : quinticStep t ∈ Icc (0 : ℝ) 1 := by
  by_cases h0 : t ≤ 0
  · rw [quinticStep_of_le_zero h0]; exact ⟨le_rfl, zero_le_one⟩
  · by_cases h1 : 1 ≤ t
    · rw [quinticStep_of_one_le h1]; exact ⟨zero_le_one, le_rfl⟩
    · push Not at h0 h1
      exact ⟨(quinticStep_of_le_zero le_rfl).symm ▸ monotone_quinticStep h0.le,
        (quinticStep_of_one_le le_rfl).symm ▸ monotone_quinticStep h1.le⟩

/-- Explicit `C¹` vertical cutoff function for the Helffer--Sjöstrand formula, equal to `1`
on `(-∞, 1/2]` and `0` on `[1, ∞)`. -/
def hsCutoff (y : ℝ) : ℝ := 1 - quinticStep (2 * (y - 1 / 2))

/-- First derivative of `hsCutoff`. -/
def hsCutoffDeriv (y : ℝ) : ℝ := -2 * quinticStepDeriv (2 * (y - 1 / 2))

/-- Derivative of `hsCutoff`. -/
theorem hasDerivAt_hsCutoff (y : ℝ) :
    HasDerivAt hsCutoff (hsCutoffDeriv y) y := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (s - 1 / 2)) 2 y := by
    simpa using ((hasDerivAt_id y).sub_const (1 / 2 : ℝ)).const_mul 2
  have h2 := (hasDerivAt_quinticStep (2 * (y - 1 / 2))).comp y h1
  exact ((hasDerivAt_const y (1 : ℝ)).sub h2).congr_deriv (by dsimp only [hsCutoffDeriv]; ring)

/-- Continuity of `hsCutoffDeriv`. -/
theorem continuous_hsCutoffDeriv : Continuous hsCutoffDeriv :=
  continuous_const.mul ((continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_quinticStepDeriv t).continuousAt).comp (by fun_prop))

/-- `hsCutoff y = 1` for `y ≤ 1/2`. -/
theorem hsCutoff_of_le_half {y : ℝ} (hy : y ≤ 1 / 2) : hsCutoff y = 1 := by
  rw [hsCutoff, quinticStep_of_le_zero (by linarith), sub_zero]

/-- `hsCutoff y = 0` for `1 ≤ y`. -/
theorem hsCutoff_of_one_le {y : ℝ} (hy : 1 ≤ y) : hsCutoff y = 0 := by
  rw [hsCutoff, quinticStep_of_one_le (by linarith), sub_self]

/-- Value of `hsCutoff` at `0`. -/
@[simp] theorem hsCutoff_zero : hsCutoff 0 = 1 := hsCutoff_of_le_half (by norm_num)

/-- Value of `hsCutoff` at `1`. -/
@[simp] theorem hsCutoff_one : hsCutoff 1 = 0 := hsCutoff_of_one_le le_rfl

/-- `hsCutoff` takes values in `[0, 1]`. -/
theorem hsCutoff_mem_Icc (y : ℝ) : hsCutoff y ∈ Icc (0 : ℝ) 1 := by
  have h := quinticStep_mem_Icc (2 * (y - 1 / 2))
  exact ⟨by dsimp only [hsCutoff]; linarith [h.2], by dsimp only [hsCutoff]; linarith [h.1]⟩

/-- `hsCutoffDeriv y = 0` for `y ≤ 1/2`. -/
theorem hsCutoffDeriv_of_le_half {y : ℝ} (hy : y ≤ 1 / 2) : hsCutoffDeriv y = 0 := by
  rw [hsCutoffDeriv, quinticStepDeriv_of_le_zero (by linarith), mul_zero]

/-- Uniform bound `|hsCutoffDeriv y| ≤ 4`. -/
theorem abs_hsCutoffDeriv_le (y : ℝ) : |hsCutoffDeriv y| ≤ 4 := by
  dsimp only [hsCutoffDeriv]
  rw [abs_mul, abs_neg, abs_of_pos two_pos, abs_of_nonneg (quinticStepDeriv_nonneg _)]
  linarith [quinticStepDeriv_le (2 * (y - 1 / 2))]

/-- Explicit `C²` smoothed indicator function equal to `1` on `[-7/2, E]` and `0` outside
`(-4, E + η)`, with transition ramps on `(-4, -7/2)` and `(E, E + η)`. -/
def hsTest (E η x : ℝ) : ℝ :=
  quinticStep (2 * (x + 4)) - quinticStep ((x - E) / η)

/-- First derivative of `hsTest E η`. -/
def hsTestDeriv (E η x : ℝ) : ℝ :=
  2 * quinticStepDeriv (2 * (x + 4)) - η⁻¹ * quinticStepDeriv ((x - E) / η)

/-- Second derivative of `hsTest E η`. -/
def hsTestDeriv2 (E η x : ℝ) : ℝ :=
  4 * quinticStepDeriv2 (2 * (x + 4)) - η⁻¹ ^ 2 * quinticStepDeriv2 ((x - E) / η)

/-- First derivative of `hsTest E η`. -/
theorem hasDerivAt_hsTest (E η x : ℝ) :
    HasDerivAt (hsTest E η) (hsTestDeriv E η x) x := by
  have hL : HasDerivAt (fun s : ℝ ↦ 2 * (s + 4)) 2 x := by
    simpa using ((hasDerivAt_id x).add_const (4 : ℝ)).const_mul 2
  have hR : HasDerivAt (fun s : ℝ ↦ (s - E) / η) η⁻¹ x :=
    (((hasDerivAt_id x).sub_const E).div_const η).congr_deriv (by ring)
  exact (((hasDerivAt_quinticStep _).comp x hL).sub
    ((hasDerivAt_quinticStep _).comp x hR)).congr_deriv (by dsimp only [hsTestDeriv]; ring)

/-- Second derivative of `hsTest E η`. -/
theorem hasDerivAt_hsTestDeriv (E η x : ℝ) :
    HasDerivAt (hsTestDeriv E η) (hsTestDeriv2 E η x) x := by
  have hL : HasDerivAt (fun s : ℝ ↦ 2 * (s + 4)) 2 x := by
    simpa using ((hasDerivAt_id x).add_const (4 : ℝ)).const_mul 2
  have hR : HasDerivAt (fun s : ℝ ↦ (s - E) / η) η⁻¹ x :=
    (((hasDerivAt_id x).sub_const E).div_const η).congr_deriv (by ring)
  exact ((((hasDerivAt_quinticStepDeriv _).comp x hL).const_mul 2).sub
    (((hasDerivAt_quinticStepDeriv _).comp x hR).const_mul η⁻¹)).congr_deriv
    (by dsimp only [hsTestDeriv2]; ring)

/-- Continuity of `hsTestDeriv2 E η`. -/
theorem continuous_hsTestDeriv2 (E η : ℝ) : Continuous (hsTestDeriv2 E η) :=
  (continuous_const.mul (continuous_quinticStepDeriv2.comp (by fun_prop))).sub
    (continuous_const.mul (continuous_quinticStepDeriv2.comp (by fun_prop)))

/-- `hsTest E η x = 0` for `x ≤ -4`. -/
theorem hsTest_of_le_neg_four {E η x : ℝ} (hE : -2 ≤ E) (hη : 0 < η) (hx : x ≤ -4) :
    hsTest E η x = 0 := by
  have h1 : 2 * (x + 4) ≤ 0 := by linarith
  have h2 : (x - E) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  simp [hsTest, quinticStep_of_le_zero h1, quinticStep_of_le_zero h2]

/-- `hsTest E η x = 0` for `x ≥ E + η`. -/
theorem hsTest_of_add_le {E η x : ℝ} (hE : -2 ≤ E) (hη : 0 < η) (hx : E + η ≤ x) :
    hsTest E η x = 0 := by
  have h1 : 1 ≤ 2 * (x + 4) := by linarith
  have h2 : 1 ≤ (x - E) / η := (one_le_div hη).mpr (by linarith)
  simp [hsTest, quinticStep_of_one_le h1, quinticStep_of_one_le h2]

/-- `hsTest E η x = 1` on `[-7/2, E]`. -/
theorem hsTest_of_mem_Icc {E η x : ℝ} (hη : 0 < η) (hx1 : -7 / 2 ≤ x) (hx2 : x ≤ E) :
    hsTest E η x = 1 := by
  have h1 : 1 ≤ 2 * (x + 4) := by linarith
  have h2 : (x - E) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  simp [hsTest, quinticStep_of_one_le h1, quinticStep_of_le_zero h2]

/-- `hsTest E η` takes values in `[0, 1]`. -/
theorem hsTest_mem_Icc {E η x : ℝ} (hE : -2 ≤ E) (hη : 0 < η) :
    hsTest E η x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ≤ -7 / 2
  · have h2 : (x - E) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    simpa [hsTest, quinticStep_of_le_zero h2] using quinticStep_mem_Icc (2 * (x + 4))
  · push Not at hx
    have h1 : 1 ≤ 2 * (x + 4) := by linarith
    have hq := quinticStep_mem_Icc ((x - E) / η)
    simp only [hsTest, quinticStep_of_one_le h1]
    exact ⟨by linarith [hq.2], by linarith [hq.1]⟩

/-- `hsTestDeriv E η x = 0` outside `(-4, -7/2) ∪ (E, E + η)`. -/
theorem hsTestDeriv_eq_zero_of_outside {E η x : ℝ} (hη : 0 < η)
    (hx : ¬ (x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E (E + η))) :
    hsTestDeriv E η x = 0 := by
  push Not at hx
  have h1 : quinticStepDeriv (2 * (x + 4)) = 0 := by
    by_cases hle : x ≤ -4
    · exact quinticStepDeriv_of_le_zero (by linarith)
    · push Not at hle
      have hge : -7 / 2 ≤ x := le_of_not_gt fun hlt ↦ hx.1 ⟨hle, hlt⟩
      exact quinticStepDeriv_of_one_le (by linarith)
  have h2 : quinticStepDeriv ((x - E) / η) = 0 := by
    by_cases hle : x ≤ E
    · exact quinticStepDeriv_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
    · push Not at hle
      have hge : E + η ≤ x := le_of_not_gt fun hlt ↦ hx.2 ⟨hle, hlt⟩
      exact quinticStepDeriv_of_one_le ((one_le_div hη).mpr (by linarith))
  simp [hsTestDeriv, h1, h2]

/-- `hsTestDeriv2 E η x = 0` outside `(-4, -7/2) ∪ (E, E + η)`. -/
theorem hsTestDeriv2_eq_zero_of_outside {E η x : ℝ} (hη : 0 < η)
    (hx : ¬ (x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E (E + η))) :
    hsTestDeriv2 E η x = 0 := by
  push Not at hx
  have h1 : quinticStepDeriv2 (2 * (x + 4)) = 0 := by
    by_cases hle : x ≤ -4
    · exact quinticStepDeriv2_of_le_zero (by linarith)
    · push Not at hle
      have hge : -7 / 2 ≤ x := le_of_not_gt fun hlt ↦ hx.1 ⟨hle, hlt⟩
      exact quinticStepDeriv2_of_one_le (by linarith)
  have h2 : quinticStepDeriv2 ((x - E) / η) = 0 := by
    by_cases hle : x ≤ E
    · exact quinticStepDeriv2_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
    · push Not at hle
      have hge : E + η ≤ x := le_of_not_gt fun hlt ↦ hx.2 ⟨hle, hlt⟩
      exact quinticStepDeriv2_of_one_le ((one_le_div hη).mpr (by linarith))
  simp [hsTestDeriv2, h1, h2]

private lemma hsTest_support_four {E η : ℝ} (hE1 : -2 ≤ E) (hE2 : E ≤ 2)
    (hη : 0 < η) (hη1 : η ≤ 1 / 2) (x : ℝ) (hx : 4 ≤ |x|) :
    hsTest E η x = 0 ∧ hsTestDeriv E η x = 0 := by
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx
    refine ⟨hsTest_of_add_le hE1 hη (by linarith), hsTestDeriv_eq_zero_of_outside hη ?_⟩
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith
  · rw [abs_of_neg h0] at hx
    refine ⟨hsTest_of_le_neg_four hE1 hη (by linarith), hsTestDeriv_eq_zero_of_outside hη ?_⟩
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith

/-- `L¹` bound `∫_{-4}^4 |hsTestDeriv E η x| dx ≤ 2`. -/
theorem integral_abs_hsTestDeriv_le {E η : ℝ} (hE1 : -2 ≤ E) (hE2 : E ≤ 2)
    (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∫ x in (-4 : ℝ)..4, |hsTestDeriv E η x| ≤ 2 := by
  have hc1 : Continuous fun x : ℝ ↦ 2 * quinticStepDeriv (2 * (x + 4)) :=
    continuous_const.mul ((continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_quinticStepDeriv t).continuousAt).comp (by fun_prop))
  have hc2 : Continuous fun x : ℝ ↦ η⁻¹ * quinticStepDeriv ((x - E) / η) :=
    continuous_const.mul ((continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_quinticStepDeriv t).continuousAt).comp (by fun_prop))
  have hle : ∀ x ∈ Icc (-4 : ℝ) 4, |hsTestDeriv E η x| ≤
      2 * quinticStepDeriv (2 * (x + 4)) + η⁻¹ * quinticStepDeriv ((x - E) / η) := fun x _ ↦ by
    dsimp only [hsTestDeriv]
    exact (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_nonneg (mul_nonneg two_pos.le (quinticStepDeriv_nonneg _))])
      (by rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hη.le) (quinticStepDeriv_nonneg _))]))
  have hI1 : ∫ x in (-4 : ℝ)..4, 2 * quinticStepDeriv (2 * (x + 4)) = 1 := by
    have hd : ∀ x ∈ uIcc (-4 : ℝ) 4, HasDerivAt (fun s ↦ quinticStep (2 * (s + 4)))
        (2 * quinticStepDeriv (2 * (x + 4))) x := fun x _ ↦ by
      have ha : HasDerivAt (fun s : ℝ ↦ 2 * (s + 4)) 2 x :=
        (((hasDerivAt_id x).add_const (4 : ℝ)).const_mul 2).congr_deriv (by ring)
      refine ((hasDerivAt_quinticStep (2 * (x + 4))).comp x ha).congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc1.intervalIntegrable _ _),
      quinticStep_of_one_le (by norm_num), quinticStep_of_le_zero (by norm_num), sub_zero]
  have hI2 : ∫ x in (-4 : ℝ)..4, η⁻¹ * quinticStepDeriv ((x - E) / η) = 1 := by
    have hd : ∀ x ∈ uIcc (-4 : ℝ) 4, HasDerivAt (fun s ↦ quinticStep ((s - E) / η))
        (η⁻¹ * quinticStepDeriv ((x - E) / η)) x := fun x _ ↦ by
      have ha : HasDerivAt (fun s : ℝ ↦ (s - E) / η) η⁻¹ x :=
        (((hasDerivAt_id x).sub_const E).div_const η).congr_deriv (by ring)
      refine ((hasDerivAt_quinticStep ((x - E) / η)).comp x ha).congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc2.intervalIntegrable _ _),
      quinticStep_of_one_le ((one_le_div hη).mpr (by linarith)),
      quinticStep_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), sub_zero]
  calc ∫ x in (-4 : ℝ)..4, |hsTestDeriv E η x|
      ≤ ∫ x in (-4 : ℝ)..4,
          (2 * quinticStepDeriv (2 * (x + 4)) + η⁻¹ * quinticStepDeriv ((x - E) / η)) :=
        intervalIntegral.integral_mono_on (by norm_num)
          ((hc1.sub hc2).abs.intervalIntegrable _ _) ((hc1.add hc2).intervalIntegrable _ _) hle
    _ = (∫ x in (-4 : ℝ)..4, 2 * quinticStepDeriv (2 * (x + 4))) +
        (∫ x in (-4 : ℝ)..4, η⁻¹ * quinticStepDeriv ((x - E) / η)) :=
        intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
    _ = 2 := by rw [hI1, hI2]; norm_num

/-- `L¹` bound `∫_{-4}^4 |hsTestDeriv2 E η x| dx ≤ 30 + 15 / η`. -/
theorem integral_abs_hsTestDeriv2_le {E η : ℝ} (hE1 : -2 ≤ E) (hE2 : E ≤ 2)
    (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∫ x in (-4 : ℝ)..4, |hsTestDeriv2 E η x| ≤ 30 + 15 / η := by
  have hc1 : Continuous fun x : ℝ ↦ 4 * quinticStepDeriv2 (2 * (x + 4)) :=
    continuous_const.mul (continuous_quinticStepDeriv2.comp (by fun_prop))
  have hc2 : Continuous fun x : ℝ ↦ η⁻¹ ^ 2 * quinticStepDeriv2 ((x - E) / η) :=
    continuous_const.mul (continuous_quinticStepDeriv2.comp (by fun_prop))
  have hle : ∀ x ∈ Icc (-4 : ℝ) 4, |hsTestDeriv2 E η x| ≤
      |4 * quinticStepDeriv2 (2 * (x + 4))| + |η⁻¹ ^ 2 * quinticStepDeriv2 ((x - E) / η)| :=
    fun x _ ↦ abs_sub _ _
  have hI1 : ∫ x in (-4 : ℝ)..4, |4 * quinticStepDeriv2 (2 * (x + 4))| ≤ 30 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc1.abs.intervalIntegrable (-4) (-7 / 2)) (hc1.abs.intervalIntegrable (-7 / 2) 4)]
    have hzero : ∫ x in (-7 / 2 : ℝ)..4, |4 * quinticStepDeriv2 (2 * (x + 4))| = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le (by norm_num)] at hx
      rw [quinticStepDeriv2_of_one_le (by linarith [hx.1]), mul_zero, abs_zero]
    rw [hzero, add_zero]
    calc ∫ x in (-4 : ℝ)..(-7 / 2), |4 * quinticStepDeriv2 (2 * (x + 4))|
        ≤ ∫ _x in (-4 : ℝ)..(-7 / 2), (60 : ℝ) := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            (hc1.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun x _ ↦ ?_
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [abs_quinticStepDeriv2_le (2 * (x + 4))]
      _ = 30 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hI2 :
      ∫ x in (-4 : ℝ)..4, |η⁻¹ ^ 2 * quinticStepDeriv2 ((x - E) / η)| ≤ 15 / η := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc2.abs.intervalIntegrable (-4) E) (hc2.abs.intervalIntegrable E 4),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hc2.abs.intervalIntegrable E (E + η)) (hc2.abs.intervalIntegrable (E + η) 4)]
    have hzL : ∫ x in (-4 : ℝ)..E, |η⁻¹ ^ 2 * quinticStepDeriv2 ((x - E) / η)| = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le (by linarith)] at hx
      rw [quinticStepDeriv2_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hη.le),
        mul_zero, abs_zero]
    have hzR : ∫ x in (E + η)..4, |η⁻¹ ^ 2 * quinticStepDeriv2 ((x - E) / η)| = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le (by linarith)] at hx
      rw [quinticStepDeriv2_of_one_le ((one_le_div hη).mpr (by linarith [hx.1])),
        mul_zero, abs_zero]
    rw [hzL, hzR, zero_add, add_zero]
    calc ∫ x in E..(E + η), |η⁻¹ ^ 2 * quinticStepDeriv2 ((x - E) / η)|
        ≤ ∫ _x in E..(E + η), (15 * η⁻¹ ^ 2 : ℝ) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hc2.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun x _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          nlinarith [abs_quinticStepDeriv2_le ((x - E) / η), sq_nonneg η⁻¹]
      _ = 15 / η := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          field_simp [hη.ne']; ring
  calc ∫ x in (-4 : ℝ)..4, |hsTestDeriv2 E η x|
      ≤ ∫ x in (-4 : ℝ)..4,
          (|4 * quinticStepDeriv2 (2 * (x + 4))| +
            |η⁻¹ ^ 2 * quinticStepDeriv2 ((x - E) / η)|) :=
        intervalIntegral.integral_mono_on (by norm_num)
          ((hc1.sub hc2).abs.intervalIntegrable _ _)
          ((hc1.abs.add hc2.abs).intervalIntegrable _ _) hle
    _ = (∫ x in (-4 : ℝ)..4, |4 * quinticStepDeriv2 (2 * (x + 4))|) +
        (∫ x in (-4 : ℝ)..4, |η⁻¹ ^ 2 * quinticStepDeriv2 ((x - E) / η)|) :=
        intervalIntegral.integral_add
          (hc1.abs.intervalIntegrable _ _) (hc2.abs.intervalIntegrable _ _)
    _ ≤ 30 + 15 / η := add_le_add hI1 hI2

end TestFunctions

/-! ### Section 2: Four-term Helffer--Sjöstrand identity -/

section HelfferSjostrand

private def poissonKer (lam x y : ℝ) : ℝ := y / ((lam - x) ^ 2 + y ^ 2)

private def conjugateKer (lam x y : ℝ) : ℝ := (lam - x) / ((lam - x) ^ 2 + y ^ 2)

private lemma hasDerivAt_poissonKer_x (lam : ℝ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun s ↦ poissonKer lam s y)
      (2 * y * (lam - x) / ((lam - x) ^ 2 + y ^ 2) ^ 2) x := by
  unfold poissonKer
  have hd : (lam - x) ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hsub : HasDerivAt (fun s : ℝ ↦ lam - s) (-1) x :=
    ((hasDerivAt_const x lam).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hden : HasDerivAt (fun s : ℝ ↦ (lam - s) ^ 2 + y ^ 2) (-2 * (lam - x)) x :=
    ((hsub.pow 2).add_const (y ^ 2)).congr_deriv (by ring)
  exact ((hasDerivAt_const x y).div hden hd).congr_deriv (by ring)

private lemma hasDerivAt_conjugateKer_y (lam x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t ↦ conjugateKer lam x t)
      (-2 * y * (lam - x) / ((lam - x) ^ 2 + y ^ 2) ^ 2) y := by
  unfold conjugateKer
  have hd : (lam - x) ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hden : HasDerivAt (fun t : ℝ ↦ (lam - x) ^ 2 + t ^ 2) (2 * y) y :=
    ((hasDerivAt_pow 2 y).const_add ((lam - x) ^ 2)).congr_deriv (by ring)
  exact ((hasDerivAt_const y (lam - x)).div hden hd).congr_deriv (by ring)

private lemma hasDerivAt_conjugateKer_x (lam : ℝ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun s ↦ conjugateKer lam s y)
      (((lam - x) ^ 2 - y ^ 2) / ((lam - x) ^ 2 + y ^ 2) ^ 2) x := by
  unfold conjugateKer
  have hd : (lam - x) ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun s : ℝ ↦ lam - s) (-1) x :=
    ((hasDerivAt_const x lam).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hden : HasDerivAt (fun s : ℝ ↦ (lam - s) ^ 2 + y ^ 2) (-2 * (lam - x)) x :=
    ((hnum.pow 2).add_const (y ^ 2)).congr_deriv (by ring)
  exact (hnum.div hden hd).congr_deriv (by ring)

private lemma hasDerivAt_poissonKer_y (lam x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t ↦ poissonKer lam x t)
      (((lam - x) ^ 2 - y ^ 2) / ((lam - x) ^ 2 + y ^ 2) ^ 2) y := by
  unfold poissonKer
  have hd : (lam - x) ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hden : HasDerivAt (fun t : ℝ ↦ (lam - x) ^ 2 + t ^ 2) (2 * y) y :=
    ((hasDerivAt_pow 2 y).const_add ((lam - x) ^ 2)).congr_deriv (by ring)
  refine ((hasDerivAt_id y).div hden hd).congr_deriv (by simp only [id_eq]; ring)

private lemma intervalIntegral_swap_of_continuousOn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc a b ×ˢ Icc c d)) :
    (∫ y in c..d, ∫ x in a..b, F x y) = ∫ x in a..b, ∫ y in c..d, F x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry fun y x ↦ F x y)
      ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict]
    have hcont : ContinuousOn (Function.uncurry fun y x ↦ F x y) (Icc c d ×ˢ Icc a b) :=
      hF.comp continuous_swap.continuousOn (fun p hp ↦ ⟨hp.2, hp.1⟩)
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma intervalIntegrable_inner_of_continuousOn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc a b ×ˢ Icc c d)) :
    IntervalIntegrable (fun x : ℝ ↦ ∫ y in c..d, F x y) volume a b := by
  have hint := (hF.integrableOn_compact (μ := volume.prod volume)
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn]
  simp_rw [intervalIntegral.integral_of_le hcd]
  exact hint.integral_prod_left

private lemma poissonKer_integral_eq_arctan (lam : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫ x in (-4 : ℝ)..4, poissonKer lam x y =
      Real.arctan ((4 - lam) / y) - Real.arctan ((-4 - lam) / y) := by
  have hd : ∀ x ∈ uIcc (-4 : ℝ) 4, HasDerivAt (fun s ↦ Real.arctan ((s - lam) / y))
      (poissonKer lam x y) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s - lam) / y) y⁻¹ x :=
      (((hasDerivAt_id x).sub_const lam).div_const y).congr_deriv (by ring)
    refine ((Real.hasDerivAt_arctan ((x - lam) / y)).comp x h1).congr_deriv ?_
    unfold poissonKer
    have hpos : (lam - x) ^ 2 + y ^ 2 ≠ 0 := by positivity
    have hpos2 : 1 + ((x - lam) / y) ^ 2 ≠ 0 := by positivity
    field_simp [hy.ne', hpos, hpos2]; ring
  have hc : Continuous fun x : ℝ ↦ poissonKer lam x y :=
    continuous_const.div (by fun_prop) fun x ↦ by positivity
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)

private lemma poissonKer_integral_le_pi (lam : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫ x in (-4 : ℝ)..4, poissonKer lam x y ≤ Real.pi := by
  rw [poissonKer_integral_eq_arctan lam hy]
  linarith [Real.arctan_lt_pi_div_two ((4 - lam) / y),
    Real.neg_pi_div_two_lt_arctan ((-4 - lam) / y)]

private lemma abs_mul_conjugateKer_integral_le (lam : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x in (-4 : ℝ)..4, δ * |lam - x| / ((lam - x) ^ 2 + δ ^ 2) ≤ 9 * Real.sqrt δ := by
  have hcont : Continuous fun x : ℝ ↦ δ * |lam - x| / ((lam - x) ^ 2 + δ ^ 2) :=
    (continuous_const.mul (continuous_const.sub continuous_id).abs).div
      (by fun_prop) fun x ↦ by positivity
  let s : ℝ := Real.sqrt δ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hδ
  have hs_sq : s ^ 2 = δ := Real.sq_sqrt hδ.le
  let g : ℝ → ℝ := fun x ↦ if |lam - x| ≤ s then (1 / 2 : ℝ) else s
  have hle (x : ℝ) : δ * |lam - x| / ((lam - x) ^ 2 + δ ^ 2) ≤ g x := by
    dsimp only [g]
    split_ifs with h
    · rw [div_le_iff₀ (by positivity)]
      have hsq : (lam - x) ^ 2 = |lam - x| ^ 2 := (sq_abs _).symm
      nlinarith [sq_nonneg (|lam - x| - δ)]
    · push Not at h
      rw [div_le_iff₀ (by positivity)]
      have hmul : s ^ 2 ≤ |lam - x| * s := by nlinarith
      have h1 : s ^ 2 * |lam - x| ≤ s * |lam - x| ^ 2 := by nlinarith [abs_nonneg (lam - x)]
      have hsq : (lam - x) ^ 2 = |lam - x| ^ 2 := (sq_abs _).symm
      nlinarith [sq_nonneg δ, hs_pos]
  have hset : {x : ℝ | |lam - x| ≤ s} = Icc (lam - s) (lam + s) := by
    ext x; simp only [Set.mem_ofPred_eq, mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  have hind : (fun x : ℝ ↦ if |lam - x| ≤ s then (1 / 2 : ℝ) else 0) =
      (Icc (lam - s) (lam + s)).indicator (fun _ ↦ (1 / 2 : ℝ)) := by
    ext x; by_cases hx : |lam - x| ≤ s
    · have hx' : x ∈ Icc (lam - s) (lam + s) := hset ▸ hx
      simp [hx, hx']
    · have hx' : x ∉ Icc (lam - s) (lam + s) := by rwa [← hset]
      simp [hx, hx']
  have h1 : IntegrableOn (fun x : ℝ ↦ if |lam - x| ≤ s then (1 / 2 : ℝ) else 0) (Ioc (-4) 4) := by
    rw [hind]
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Icc
  have hg_le (x : ℝ) : g x ≤ (if |lam - x| ≤ s then (1 / 2 : ℝ) else 0) + s := by
    dsimp only [g]; split_ifs <;> linarith [hs_pos]
  rw [intervalIntegral.integral_of_le (by norm_num)]
  calc ∫ x in Ioc (-4 : ℝ) 4, δ * |lam - x| / ((lam - x) ^ 2 + δ ^ 2)
      ≤ ∫ x in Ioc (-4 : ℝ) 4, ((if |lam - x| ≤ s then (1 / 2 : ℝ) else 0) + s) := by
        refine setIntegral_mono_on (hcont.integrableOn_Ioc)
          (h1.add (integrableOn_const (hs := measure_Ioc_lt_top.ne))) measurableSet_Ioc
          fun x _ ↦ (hle x).trans (hg_le x)
    _ = (∫ x in Ioc (-4 : ℝ) 4, if |lam - x| ≤ s then (1 / 2 : ℝ) else 0) +
        (∫ _x in Ioc (-4 : ℝ) 4, s) :=
        integral_add h1 (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    _ ≤ s + 8 * s := by
        refine add_le_add ?_ ?_
        · rw [hind, setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
          have hvol : volume.real (Ioc (-4 : ℝ) 4 ∩ Icc (lam - s) (lam + s)) ≤ 2 * s := by
            calc volume.real (Ioc (-4 : ℝ) 4 ∩ Icc (lam - s) (lam + s))
                ≤ volume.real (Icc (lam - s) (lam + s)) :=
                  measureReal_mono Set.inter_subset_right measure_Icc_lt_top.ne
              _ = (lam + s) - (lam - s) := Real.volume_real_Icc_of_le (by linarith)
              _ = 2 * s := by ring
          nlinarith
        · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]; linarith
    _ = 9 * Real.sqrt δ := by ring

private lemma helffer_sjostrand_point_mass_step
    {f f' f'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'')
    (hsupp : ∀ x, 4 ≤ |x| → f x = 0 ∧ f' x = 0)
    {δ η : ℝ} (hδ : 0 < δ) (hδη : δ ≤ η) (hη : η ≤ 1 / 2) (lam : ℝ) :
    (∫ y in δ..η, ∫ x in (-4 : ℝ)..4, (-y) * f'' x * poissonKer lam x y) +
    η * (∫ x in (-4 : ℝ)..4, f' x * conjugateKer lam x η) +
    (∫ y in η..1, ∫ x in (-4 : ℝ)..4, hsCutoff y * f' x * conjugateKer lam x y) -
    (∫ y in (1 / 2 : ℝ)..1, ∫ x in (-4 : ℝ)..4, hsCutoffDeriv y * f x * poissonKer lam x y) =
    (∫ x in (-4 : ℝ)..4, f x * poissonKer lam x δ) +
    δ * (∫ x in (-4 : ℝ)..4, f' x * conjugateKer lam x δ) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
  have hf'_cont : Continuous f' := continuous_iff_continuousAt.mpr fun x ↦ (hf' x).continuousAt
  have hcut_cont : Continuous hsCutoff :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_hsCutoff y).continuousAt
  have hf_bd4 : f (-4) = 0 ∧ f 4 = 0 ∧ f' (-4) = 0 ∧ f' 4 = 0 :=
    ⟨(hsupp (-4) (by norm_num)).1, (hsupp 4 (by norm_num)).1,
     (hsupp (-4) (by norm_num)).2, (hsupp 4 (by norm_num)).2⟩
  have hη_pos : 0 < η := lt_of_lt_of_le hδ hδη
  -- Reusable x-IBP identities for fixed y > 0
  have hibp_fQ {y : ℝ} (hy : 0 < y) :
      ∫ x in (-4 : ℝ)..4, f' x * conjugateKer lam x y =
      ∫ x in (-4 : ℝ)..4, -(f x * (((lam - x) ^ 2 - y ^ 2) / ((lam - x) ^ 2 + y ^ 2) ^ 2)) := by
    have hcQ : Continuous (fun s : ℝ ↦ conjugateKer lam s y) :=
      (continuous_const.sub continuous_id).div (by fun_prop) fun _ ↦ by positivity
    have hcQ' : Continuous (fun s : ℝ ↦ ((lam - s) ^ 2 - y ^ 2) / ((lam - s) ^ 2 + y ^ 2) ^ 2) :=
      (by fun_prop : Continuous fun s : ℝ ↦ (lam - s) ^ 2 - y ^ 2).div
        (by fun_prop) fun _ ↦ by positivity
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (-4 : ℝ)) (b := 4) (u := f) (v := fun s ↦ conjugateKer lam s y)
      (u' := f') (v' := fun s ↦ ((lam - s) ^ 2 - y ^ 2) / ((lam - s) ^ 2 + y ^ 2) ^ 2)
      hf_cont.continuousOn hcQ.continuousOn
      (fun x _ ↦ hf x) (fun x _ ↦ hasDerivAt_conjugateKer_x lam hy x)
      (hf'_cont.intervalIntegrable _ _) (hcQ'.intervalIntegrable _ _)
    rw [hf_bd4.1, hf_bd4.2.1, zero_mul, zero_mul, sub_zero, zero_sub] at h1
    have h2 : ∫ x in (-4 : ℝ)..4, f' x * conjugateKer lam x y =
        -(∫ x in (-4 : ℝ)..4, f x * (((lam - x) ^ 2 - y ^ 2) / ((lam - x) ^ 2 + y ^ 2) ^ 2)) := by
      linarith
    rw [h2, ← intervalIntegral.integral_neg]
  have hibp_f''P {y : ℝ} (hy : 0 < y) :
      ∫ x in (-4 : ℝ)..4, (-y) * f'' x * poissonKer lam x y =
      ∫ x in (-4 : ℝ)..4,
        (f' x * (2 * y ^ 2 * (lam - x) / ((lam - x) ^ 2 + y ^ 2) ^ 2 - conjugateKer lam x y) +
          (-(f x * (((lam - x) ^ 2 - y ^ 2) / ((lam - x) ^ 2 + y ^ 2) ^ 2)))) := by
    have hcP : Continuous (fun s : ℝ ↦ poissonKer lam s y) :=
      continuous_const.div (by fun_prop) fun _ ↦ by positivity
    have hcP' : Continuous (fun s : ℝ ↦ 2 * y * (lam - s) / ((lam - s) ^ 2 + y ^ 2) ^ 2) :=
      (by fun_prop : Continuous fun s : ℝ ↦ 2 * y * (lam - s)).div
        (by fun_prop) fun _ ↦ by positivity
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (-4 : ℝ)) (b := 4) (u := f') (v := fun s ↦ poissonKer lam s y)
      (u' := f'') (v' := fun s ↦ 2 * y * (lam - s) / ((lam - s) ^ 2 + y ^ 2) ^ 2)
      hf'_cont.continuousOn hcP.continuousOn
      (fun x _ ↦ hf' x) (fun x _ ↦ hasDerivAt_poissonKer_x lam hy x)
      (hf''.intervalIntegrable _ _) (hcP'.intervalIntegrable _ _)
    rw [hf_bd4.2.2.1, hf_bd4.2.2.2, zero_mul, zero_mul, sub_zero, zero_sub] at h1
    have hstep : ∫ x in (-4 : ℝ)..4, (-y) * f'' x * poissonKer lam x y =
        ∫ x in (-4 : ℝ)..4, f' x * (2 * y ^ 2 * (lam - x) / ((lam - x) ^ 2 + y ^ 2) ^ 2) := by
      have hl : ∫ x in (-4 : ℝ)..4, (-y) * f'' x * poissonKer lam x y =
          (-y) * ∫ x in (-4 : ℝ)..4, f'' x * poissonKer lam x y := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
      rw [hl, show ∫ x in (-4 : ℝ)..4, f'' x * poissonKer lam x y =
          -(∫ x in (-4 : ℝ)..4, f' x * (2 * y * (lam - x) / ((lam - x) ^ 2 + y ^ 2) ^ 2)) by
            linarith,
        mul_neg, neg_mul, neg_neg, ← intervalIntegral.integral_const_mul]
      congr 1; ext x; ring
    have hcA : Continuous fun x : ℝ ↦
        f' x * (2 * y ^ 2 * (lam - x) / ((lam - x) ^ 2 + y ^ 2) ^ 2) :=
      hf'_cont.mul ((continuous_const.mul (continuous_const.sub continuous_id)).div
        (by fun_prop) fun _ ↦ by positivity)
    have hcB : Continuous fun x : ℝ ↦ f' x * conjugateKer lam x y :=
      hf'_cont.mul ((continuous_const.sub continuous_id).div (by fun_prop) fun _ ↦ by positivity)
    have hc1 : Continuous fun x : ℝ ↦
        f' x * (2 * y ^ 2 * (lam - x) / ((lam - x) ^ 2 + y ^ 2) ^ 2 - conjugateKer lam x y) := by
      have hsub : Continuous fun x : ℝ ↦
          f' x * (2 * y ^ 2 * (lam - x) / ((lam - x) ^ 2 + y ^ 2) ^ 2) -
            f' x * conjugateKer lam x y := hcA.sub hcB
      exact hsub.congr fun x ↦ by ring
    have hc2 : Continuous fun x : ℝ ↦
        -(f x * (((lam - x) ^ 2 - y ^ 2) / ((lam - x) ^ 2 + y ^ 2) ^ 2)) :=
      (hf_cont.mul ((((continuous_const.sub continuous_id).pow 2).sub continuous_const).div
        (by fun_prop) fun _ ↦ by positivity)).neg
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      ← hibp_fQ hy, hstep]
    have hdiff : ∫ x in (-4 : ℝ)..4,
        f' x * (2 * y ^ 2 * (lam - x) / ((lam - x) ^ 2 + y ^ 2) ^ 2 - conjugateKer lam x y) =
        (∫ x in (-4 : ℝ)..4, f' x * (2 * y ^ 2 * (lam - x) / ((lam - x) ^ 2 + y ^ 2) ^ 2)) -
        (∫ x in (-4 : ℝ)..4, f' x * conjugateKer lam x y) := by
      rw [← intervalIntegral.integral_sub (hcA.intervalIntegrable _ _) (hcB.intervalIntegrable _ _)]
      congr 1; ext x; ring
    rw [hdiff]; ring
  -- Step 1: C - D = ∫_{-4}^4 f(x) P(lam, x, η) dx
  have hCD :
      (∫ y in η..1, ∫ x in (-4 : ℝ)..4, hsCutoff y * f' x * conjugateKer lam x y) -
      (∫ y in (1 / 2 : ℝ)..1, ∫ x in (-4 : ℝ)..4, hsCutoffDeriv y * f x * poissonKer lam x y) =
      ∫ x in (-4 : ℝ)..4, f x * poissonKer lam x η := by
    have h2dC : ContinuousOn (fun p : ℝ × ℝ ↦
        -(hsCutoff p.2 * f p.1 *
          (((lam - p.1) ^ 2 - p.2 ^ 2) / ((lam - p.1) ^ 2 + p.2 ^ 2) ^ 2)))
        (Icc (-4) 4 ×ˢ Icc η 1) := by
      refine ContinuousOn.neg (ContinuousOn.mul (ContinuousOn.mul
        (hcut_cont.comp continuous_snd).continuousOn (hf_cont.comp continuous_fst).continuousOn) ?_)
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_
      have hp2 : 0 < p.2 := lt_of_lt_of_le hη_pos hp.2.1; positivity
    have h2dD : ContinuousOn (fun p : ℝ × ℝ ↦ hsCutoffDeriv p.2 * f p.1 * poissonKer lam p.1 p.2)
        (Icc (-4) 4 ×ˢ Icc η 1) := by
      refine ContinuousOn.mul (ContinuousOn.mul
        (continuous_hsCutoffDeriv.comp continuous_snd).continuousOn
        (hf_cont.comp continuous_fst).continuousOn) ?_
      refine continuous_snd.continuousOn.div (by fun_prop) fun p hp ↦ ?_
      have hp2 : 0 < p.2 := lt_of_lt_of_le hη_pos hp.2.1; positivity
    have hC_eq :
        (∫ y in η..1, ∫ x in (-4 : ℝ)..4, hsCutoff y * f' x * conjugateKer lam x y) =
        ∫ x in (-4 : ℝ)..4, ∫ y in η..1,
          (-(hsCutoff y * f x * (((lam - x) ^ 2 - y ^ 2) / ((lam - x) ^ 2 + y ^ 2) ^ 2))) := by
      have hcongr :
          (∫ y in η..1, ∫ x in (-4 : ℝ)..4, hsCutoff y * f' x * conjugateKer lam x y) =
          ∫ y in η..1, ∫ x in (-4 : ℝ)..4,
            (-(hsCutoff y * f x * (((lam - x) ^ 2 - y ^ 2) / ((lam - x) ^ 2 + y ^ 2) ^ 2))) := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le (by linarith)] at hy
        calc ∫ x in (-4 : ℝ)..4, hsCutoff y * f' x * conjugateKer lam x y
            = hsCutoff y * ∫ x in (-4 : ℝ)..4, f' x * conjugateKer lam x y := by
              rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
          _ = hsCutoff y * ∫ x in (-4 : ℝ)..4,
                -(f x * (((lam - x) ^ 2 - y ^ 2) / ((lam - x) ^ 2 + y ^ 2) ^ 2)) := by
              rw [hibp_fQ (lt_of_lt_of_le hη_pos hy.1)]
          _ = ∫ x in (-4 : ℝ)..4,
                -(hsCutoff y * f x * (((lam - x) ^ 2 - y ^ 2) / ((lam - x) ^ 2 + y ^ 2) ^ 2)) := by
              rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
      rw [hcongr]
      exact intervalIntegral_swap_of_continuousOn (by norm_num) (by linarith) h2dC
    have hD_eq :
        (∫ y in (1 / 2 : ℝ)..1, ∫ x in (-4 : ℝ)..4, hsCutoffDeriv y * f x * poissonKer lam x y) =
        ∫ x in (-4 : ℝ)..4, ∫ y in η..1, hsCutoffDeriv y * f x * poissonKer lam x y := by
      have hswap := intervalIntegral_swap_of_continuousOn (a := (-4 : ℝ)) (b := 4)
        (c := (1 / 2 : ℝ)) (d := 1) (F := fun x y ↦ hsCutoffDeriv y * f x * poissonKer lam x y)
        (by norm_num) (by norm_num)
        (h2dD.mono (Set.prod_mono subset_rfl (Icc_subset_Icc hη le_rfl)))
      rw [hswap]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hcD : ContinuousOn (fun y : ℝ ↦ hsCutoffDeriv y * f x * poissonKer lam x y)
          (Icc η 1) :=
        (continuous_hsCutoffDeriv.continuousOn.mul continuousOn_const).mul
          (continuousOn_id.div (by fun_prop) fun y hy ↦ by
            have := lt_of_lt_of_le hη_pos hy.1; positivity)
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((hcD.mono (by rw [uIcc_of_le hη]; exact Icc_subset_Icc le_rfl (by linarith)))
          |>.intervalIntegrable (μ := volume))
        ((hcD.mono (by
          rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
          exact Icc_subset_Icc hη le_rfl)).intervalIntegrable (μ := volume))
      have hzero : ∫ y in η..(1 / 2 : ℝ), hsCutoffDeriv y * f x * poissonKer lam x y = 0 := by
        refine (intervalIntegral.integral_congr fun y hy ↦ ?_).trans intervalIntegral.integral_zero
        rw [uIcc_of_le hη] at hy
        rw [hsCutoffDeriv_of_le_half hy.2, zero_mul, zero_mul]
      linarith
    rw [hC_eq, hD_eq]
    have heval (x : ℝ) :
        (∫ y in η..1,
          -(hsCutoff y * f x * (((lam - x) ^ 2 - y ^ 2) / ((lam - x) ^ 2 + y ^ 2) ^ 2))) -
        (∫ y in η..1, hsCutoffDeriv y * f x * poissonKer lam x y) =
        f x * poissonKer lam x η := by
      have hcA : ContinuousOn (fun y : ℝ ↦
          -(hsCutoff y * f x * (((lam - x) ^ 2 - y ^ 2) / ((lam - x) ^ 2 + y ^ 2) ^ 2)))
          (Icc η 1) :=
        ((hcut_cont.continuousOn.mul continuousOn_const).mul
          (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ by
            have := lt_of_lt_of_le hη_pos hy.1; positivity)).neg
      have hcB : ContinuousOn (fun y : ℝ ↦ hsCutoffDeriv y * f x * poissonKer lam x y)
          (Icc η 1) :=
        (continuous_hsCutoffDeriv.continuousOn.mul continuousOn_const).mul
          (continuousOn_id.div (by fun_prop) fun y hy ↦ by
            have := lt_of_lt_of_le hη_pos hy.1; positivity)
      rw [← intervalIntegral.integral_sub
        (hcA.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
        (hcB.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable]
      have hd : ∀ y ∈ uIcc η 1, HasDerivAt (fun t ↦ -(hsCutoff t * f x * poissonKer lam x t))
          (-(hsCutoff y * f x * (((lam - x) ^ 2 - y ^ 2) / ((lam - x) ^ 2 + y ^ 2) ^ 2)) -
            hsCutoffDeriv y * f x * poissonKer lam x y) y := fun y hy ↦ by
        rw [uIcc_of_le (by linarith)] at hy
        have hy_pos : 0 < y := lt_of_lt_of_le hη_pos hy.1
        exact ((((hasDerivAt_hsCutoff y).mul_const (f x)).mul
          (hasDerivAt_poissonKer_y lam x hy_pos)).neg).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hcA.sub hcB).mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable,
        hsCutoff_of_one_le le_rfl, hsCutoff_of_le_half hη]
      ring
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_inner_of_continuousOn (by norm_num) (by linarith) h2dC)
      (intervalIntegrable_inner_of_continuousOn (by norm_num) (by linarith) h2dD)]
    exact intervalIntegral.integral_congr fun x _ ↦ heval x
  -- Step 2: A_δ = ∫_{-4}^4 [f'(x)(δ Q(δ) - η Q(η)) + f(x)(P(δ) - P(η))] dx
  have hA :
      (∫ y in δ..η, ∫ x in (-4 : ℝ)..4, (-y) * f'' x * poissonKer lam x y) =
      ∫ x in (-4 : ℝ)..4,
        (f' x * (δ * conjugateKer lam x δ - η * conjugateKer lam x η) +
          f x * (poissonKer lam x δ - poissonKer lam x η)) := by
    have hcongr :
        (∫ y in δ..η, ∫ x in (-4 : ℝ)..4, (-y) * f'' x * poissonKer lam x y) =
        ∫ y in δ..η, ∫ x in (-4 : ℝ)..4,
          (f' x * (2 * y ^ 2 * (lam - x) / ((lam - x) ^ 2 + y ^ 2) ^ 2 - conjugateKer lam x y) +
            (-(f x * (((lam - x) ^ 2 - y ^ 2) / ((lam - x) ^ 2 + y ^ 2) ^ 2)))) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hδη] at hy
      exact hibp_f''P (lt_of_lt_of_le hδ hy.1)
    rw [hcongr, intervalIntegral_swap_of_continuousOn (by norm_num) hδη]
    · refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hd : ∀ y ∈ uIcc δ η, HasDerivAt
          (fun t ↦ -(f' x * (t * conjugateKer lam x t)) - f x * poissonKer lam x t)
          (f' x * (2 * y ^ 2 * (lam - x) / ((lam - x) ^ 2 + y ^ 2) ^ 2 - conjugateKer lam x y) +
            (-(f x * (((lam - x) ^ 2 - y ^ 2) / ((lam - x) ^ 2 + y ^ 2) ^ 2)))) y := fun y hy ↦ by
        rw [uIcc_of_le hδη] at hy
        have hy_pos : 0 < y := lt_of_lt_of_le hδ hy.1
        refine ((((hasDerivAt_id y).mul (hasDerivAt_conjugateKer_y lam x hy_pos)).const_mul
          (f' x)).neg.sub ((hasDerivAt_poissonKer_y lam x hy_pos).const_mul (f x))).congr_deriv
            (by simp only [id_eq]; ring)
      have hc : ContinuousOn (fun y : ℝ ↦
          f' x * (2 * y ^ 2 * (lam - x) / ((lam - x) ^ 2 + y ^ 2) ^ 2 - conjugateKer lam x y) +
            (-(f x * (((lam - x) ^ 2 - y ^ 2) / ((lam - x) ^ 2 + y ^ 2) ^ 2))))
          (uIcc δ η) := by
        rw [uIcc_of_le hδη]
        refine ContinuousOn.add (ContinuousOn.mul continuousOn_const (ContinuousOn.sub
          (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ by
            have := lt_of_lt_of_le hδ hy.1; positivity)
          (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ by
            have := lt_of_lt_of_le hδ hy.1; positivity)))
          (ContinuousOn.neg (ContinuousOn.mul continuousOn_const
            (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ by
              have := lt_of_lt_of_le hδ hy.1; positivity)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]; ring
    · refine ContinuousOn.add (ContinuousOn.mul (hf'_cont.comp continuous_fst).continuousOn
        (ContinuousOn.sub
          (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ by
            have := lt_of_lt_of_le hδ hp.2.1; positivity)
          (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ by
            have := lt_of_lt_of_le hδ hp.2.1; positivity)))
        (ContinuousOn.neg (ContinuousOn.mul (hf_cont.comp continuous_fst).continuousOn
          (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ by
            have := lt_of_lt_of_le hδ hp.2.1; positivity)))
  -- Step 3: Combine A_δ + B + (C - D)
  have hB : η * (∫ x in (-4 : ℝ)..4, f' x * conjugateKer lam x η) =
      ∫ x in (-4 : ℝ)..4, f' x * (η * conjugateKer lam x η) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
  have hR2 : δ * (∫ x in (-4 : ℝ)..4, f' x * conjugateKer lam x δ) =
      ∫ x in (-4 : ℝ)..4, f' x * (δ * conjugateKer lam x δ) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
  have hcP (y : ℝ) (hy : 0 < y) : Continuous fun x : ℝ ↦ poissonKer lam x y :=
    continuous_const.div (by fun_prop) fun _ ↦ by positivity
  have hcQ (y : ℝ) (hy : 0 < y) : Continuous fun x : ℝ ↦ conjugateKer lam x y :=
    (continuous_const.sub continuous_id).div (by fun_prop) fun _ ↦ by positivity
  have hcA : Continuous fun x : ℝ ↦
      f' x * (δ * conjugateKer lam x δ - η * conjugateKer lam x η) +
        f x * (poissonKer lam x δ - poissonKer lam x η) :=
    (hf'_cont.mul ((continuous_const.mul (hcQ δ hδ)).sub
      (continuous_const.mul (hcQ η hη_pos)))).add (hf_cont.mul ((hcP δ hδ).sub (hcP η hη_pos)))
  have hcB : Continuous fun x : ℝ ↦ f' x * (η * conjugateKer lam x η) :=
    hf'_cont.mul (continuous_const.mul (hcQ η hη_pos))
  have hcAB : Continuous fun x : ℝ ↦
      (f' x * (δ * conjugateKer lam x δ - η * conjugateKer lam x η) +
        f x * (poissonKer lam x δ - poissonKer lam x η)) +
        f' x * (η * conjugateKer lam x η) := hcA.add hcB
  have hcCD : Continuous fun x : ℝ ↦ f x * poissonKer lam x η := hf_cont.mul (hcP η hη_pos)
  have hcR1 : Continuous fun x : ℝ ↦ f x * poissonKer lam x δ := hf_cont.mul (hcP δ hδ)
  have hcR2 : Continuous fun x : ℝ ↦ f' x * (δ * conjugateKer lam x δ) :=
    hf'_cont.mul (continuous_const.mul (hcQ δ hδ))
  rw [add_sub_assoc, hCD, hA, hB, hR2,
    ← intervalIntegral.integral_add (hcA.intervalIntegrable _ _) (hcB.intervalIntegrable _ _),
    ← intervalIntegral.integral_add (hcAB.intervalIntegrable _ _) (hcCD.intervalIntegrable _ _),
    ← intervalIntegral.integral_add (hcR1.intervalIntegrable _ _) (hcR2.intervalIntegrable _ _)]
  congr 1; ext x; ring

private lemma arctan_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt Real.arctan (1 / (1 + s ^ 2)) s :=
    fun s _ ↦ Real.hasDerivAt_arctan s
  have hc : Continuous fun s : ℝ ↦ 1 / (1 + s ^ 2) :=
    continuous_const.div (by fun_prop) fun _ ↦ by positivity
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [Real.arctan_zero, sub_zero] at h1
  rw [← h1]
  calc ∫ s in (0 : ℝ)..t, 1 / (1 + s ^ 2)
      ≤ ∫ _s in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht (hc.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
          fun s _ ↦ div_le_one_of_le₀ (by nlinarith [sq_nonneg s]) (by positivity)
    _ = t := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma helffer_sjostrand_point_mass
    {f f' f'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'')
    (hsupp : ∀ x, 4 ≤ |x| → f x = 0 ∧ f' x = 0)
    {η : ℝ} (hη_pos : 0 < η) (hη : η ≤ 1 / 2) (lam : ℝ) :
    Real.pi * f lam =
      (∫ y in (0 : ℝ)..η, ∫ x in (-4 : ℝ)..4, (-y) * f'' x * poissonKer lam x y) +
      η * (∫ x in (-4 : ℝ)..4, f' x * conjugateKer lam x η) +
      (∫ y in η..1, ∫ x in (-4 : ℝ)..4, hsCutoff y * f' x * conjugateKer lam x y) -
      (∫ y in (1 / 2 : ℝ)..1, ∫ x in (-4 : ℝ)..4, hsCutoffDeriv y * f x * poissonKer lam x y) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
  have hf'_cont : Continuous f' := continuous_iff_continuousAt.mpr fun x ↦ (hf' x).continuousAt
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (-4 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    (f := f') hf'_cont.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (-4 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    (f := f'') hf''.continuousOn
  have hM1_nn : 0 ≤ M1 := (norm_nonneg (f' 0)).trans (hM1 0 ⟨by norm_num, by norm_num⟩)
  have hM2_nn : 0 ≤ M2 := (norm_nonneg (f'' 0)).trans (hM2 0 ⟨by norm_num, by norm_num⟩)
  have hf'_global (x : ℝ) : |f' x| ≤ M1 := by
    by_cases hx : |x| ≤ 4
    · simpa only [Real.norm_eq_abs] using hM1 x (abs_le.mp hx)
    · rw [(hsupp x (le_of_not_ge hx)).2, abs_zero]; exact hM1_nn
  have hf_lip (x : ℝ) : |f x - f lam| ≤ M1 * |x - lam| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := f') (s := Set.univ) (C := M1)
      (fun t _ ↦ (hf t).hasDerivWithinAt)
      (fun t _ ↦ by simpa only [Real.norm_eq_abs] using hf'_global t)
      convex_univ (Set.mem_univ lam) (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using h
  let gA : ℝ → ℝ := fun y ↦ ∫ x in (-4 : ℝ)..4, (-y) * f'' x * poissonKer lam x y
  have hgA_bd (y : ℝ) (hy : 0 < y) : |gA y| ≤ 8 * M2 := by
    dsimp only [gA]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M2) (a := (-4 : ℝ))
      (b := 4) (f := fun x ↦ (-y) * f'' x * poissonKer lam x y) fun x hx ↦ by
        rw [uIoc_of_le (by norm_num)] at hx
        have hfx : |f'' x| ≤ M2 := by
          simpa only [Real.norm_eq_abs] using hM2 x ⟨hx.1.le, hx.2⟩
        have hyP : |y * poissonKer lam x y| ≤ 1 := by
          dsimp only [poissonKer]
          rw [abs_of_nonneg (by positivity), ← mul_div_assoc, div_le_one (by positivity)]
          nlinarith [sq_nonneg (lam - x)]
        rw [Real.norm_eq_abs, show (-y) * f'' x * poissonKer lam x y =
            -(f'' x * (y * poissonKer lam x y)) by ring, abs_neg, abs_mul]
        exact (mul_le_mul hfx hyP (abs_nonneg _) hM2_nn).trans (by rw [mul_one])
    rw [Real.norm_eq_abs, show |(4 : ℝ) - -4| = 8 by norm_num] at h1
    linarith
  have hgA_int : IntervalIntegrable gA volume 0 η := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hη_pos.le]
    have hmeas_2d : Measurable (fun p : ℝ × ℝ ↦ (-p.1) * f'' p.2 * poissonKer lam p.2 p.1) := by
      unfold poissonKer
      exact ((measurable_fst.neg.mul (hf''.measurable.comp measurable_snd)).mul
        (measurable_fst.div (((measurable_const.sub measurable_snd).pow_const 2).add
          (measurable_fst.pow_const 2))))
    have hgA_meas : AEStronglyMeasurable gA (volume.restrict (Ioc 0 η)) := by
      have heq : gA = fun y ↦ ∫ x in Ioc (-4 : ℝ) 4, (-y) * f'' x * poissonKer lam x y := by
        ext y; exact intervalIntegral.integral_of_le (by norm_num)
      rw [heq]
      exact (StronglyMeasurable.integral_prod_right
        hmeas_2d.stronglyMeasurable).aestronglyMeasurable
    refine Integrable.of_bound hgA_meas (8 * M2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs]
    exact hgA_bd y hy.1
  let Rconst : ℝ :=
    η * (∫ x in (-4 : ℝ)..4, f' x * conjugateKer lam x η) +
    (∫ y in η..1, ∫ x in (-4 : ℝ)..4, hsCutoff y * f' x * conjugateKer lam x y) -
    (∫ y in (1 / 2 : ℝ)..1, ∫ x in (-4 : ℝ)..4, hsCutoffDeriv y * f x * poissonKer lam x y)
  suffices hε : ∀ ε : ℝ, 0 < ε → |((∫ y in (0 : ℝ)..η, gA y) + Rconst) - Real.pi * f lam| ≤ ε by
    have h0 : |((∫ y in (0 : ℝ)..η, gA y) + Rconst) - Real.pi * f lam| ≤ 0 :=
      le_of_forall_pos_le_add fun ε hε_pos ↦ by simpa using hε ε hε_pos
    have heq := abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
    dsimp only [gA, Rconst] at heq
    linarith
  intro ε hε
  let d : ℝ := if |lam| < 4 then min (4 - lam) (4 + lam) else 1
  have hd_pos : 0 < d := by
    dsimp only [d]; split_ifs with h
    · exact lt_min (by linarith [(abs_lt.mp h).2]) (by linarith [(abs_lt.mp h).1])
    · exact zero_lt_one
  let C1 : ℝ := 8 * M2 + 1
  let C2 : ℝ := 18 * M1 + 1
  let C3 : ℝ := 2 * |f lam| / d + 1
  let δ : ℝ := min η (min (ε / (3 * C1)) (min ((ε / (3 * C2)) ^ 2) (ε / (3 * C3))))
  have hδ_pos : 0 < δ := by positivity
  have hδη : δ ≤ η := min_le_left _ _
  have hδ1 : δ ≤ ε / (3 * C1) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (ε / (3 * C2)) ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : δ ≤ ε / (3 * C3) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hstep := helffer_sjostrand_point_mass_step hf hf' hf'' hsupp hδ_pos hδη hη lam
  have hδ_mem : δ ∈ uIcc (0 : ℝ) η := by rw [uIcc_of_le hη_pos.le]; exact ⟨hδ_pos.le, hδη⟩
  have hsp : (∫ y in (0 : ℝ)..η, gA y) = (∫ y in (0 : ℝ)..δ, gA y) + (∫ y in δ..η, gA y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hgA_int.mono_set (uIcc_subset_uIcc_left hδ_mem))
      (hgA_int.mono_set (uIcc_subset_uIcc_right hδ_mem))).symm
  have hrew : ((∫ y in (0 : ℝ)..η, gA y) + Rconst) - Real.pi * f lam =
      (∫ y in (0 : ℝ)..δ, gA y) +
      ((∫ x in (-4 : ℝ)..4, f x * poissonKer lam x δ) - Real.pi * f lam) +
      δ * (∫ x in (-4 : ℝ)..4, f' x * conjugateKer lam x δ) := by
    have hstep' : (∫ y in δ..η, gA y) + Rconst =
        (∫ x in (-4 : ℝ)..4, f x * poissonKer lam x δ) +
        δ * (∫ x in (-4 : ℝ)..4, f' x * conjugateKer lam x δ) := by
      dsimp only [gA, Rconst]; linarith
    linarith
  rw [hrew]
  have hT1 : |∫ y in (0 : ℝ)..δ, gA y| ≤ ε / 3 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 8 * M2) (a := (0 : ℝ))
      (b := δ) (f := gA) fun y hy ↦ by
        rw [uIoc_of_le hδ_pos.le] at hy
        rw [Real.norm_eq_abs]; exact hgA_bd y hy.1
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hδ_pos] at h1
    have h2 : (8 * M2) * δ ≤ C1 * (ε / (3 * C1)) :=
      mul_le_mul (by dsimp only [C1]; linarith) hδ1 hδ_pos.le (by positivity)
    have h3 : C1 * (ε / (3 * C1)) = ε / 3 := by field_simp [(by positivity : C1 ≠ 0)]
    linarith
  have hker_int : Continuous fun x : ℝ ↦ δ * |lam - x| / ((lam - x) ^ 2 + δ ^ 2) :=
    (continuous_const.mul (continuous_const.sub continuous_id).abs).div
      (by fun_prop) fun _ ↦ by positivity
  have hT3 : |δ * (∫ x in (-4 : ℝ)..4, f' x * conjugateKer lam x δ)| ≤ 9 * M1 * Real.sqrt δ := by
    rw [abs_mul, abs_of_pos hδ_pos]
    have h1 : |∫ x in (-4 : ℝ)..4, f' x * conjugateKer lam x δ| ≤
        ∫ x in (-4 : ℝ)..4, |f' x * conjugateKer lam x δ| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    have hc_ab : Continuous fun x : ℝ ↦ |f' x * conjugateKer lam x δ| :=
      (hf'_cont.mul ((continuous_const.sub continuous_id).div (by fun_prop)
        fun _ ↦ by positivity)).abs
    have h2 : δ * (∫ x in (-4 : ℝ)..4, |f' x * conjugateKer lam x δ|) ≤
        M1 * ∫ x in (-4 : ℝ)..4, δ * |lam - x| / ((lam - x) ^ 2 + δ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num)
        (continuous_const.mul hc_ab |>.intervalIntegrable _ _)
        (continuous_const.mul hker_int |>.intervalIntegrable _ _) fun x _ ↦ ?_
      dsimp only [conjugateKer]
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < (lam - x) ^ 2 + δ ^ 2)]
      have hf'x := hf'_global x
      have hmul : δ * (|f' x| * (|lam - x| / ((lam - x) ^ 2 + δ ^ 2))) =
          |f' x| * (δ * |lam - x| / ((lam - x) ^ 2 + δ ^ 2)) := by ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_right hf'x (by positivity)
    calc δ * |∫ x in (-4 : ℝ)..4, f' x * conjugateKer lam x δ|
        ≤ δ * ∫ x in (-4 : ℝ)..4, |f' x * conjugateKer lam x δ| :=
          mul_le_mul_of_nonneg_left h1 hδ_pos.le
      _ ≤ M1 * ∫ x in (-4 : ℝ)..4, δ * |lam - x| / ((lam - x) ^ 2 + δ ^ 2) := h2
      _ ≤ M1 * (9 * Real.sqrt δ) :=
          mul_le_mul_of_nonneg_left (abs_mul_conjugateKer_integral_le lam hδ_pos) hM1_nn
      _ = 9 * M1 * Real.sqrt δ := by ring
  have hT2 : |(∫ x in (-4 : ℝ)..4, f x * poissonKer lam x δ) - Real.pi * f lam| ≤
      9 * M1 * Real.sqrt δ + ε / 3 := by
    have hsplit : (∫ x in (-4 : ℝ)..4, f x * poissonKer lam x δ) - Real.pi * f lam =
        (∫ x in (-4 : ℝ)..4, (f x - f lam) * poissonKer lam x δ) +
        f lam * ((∫ x in (-4 : ℝ)..4, poissonKer lam x δ) - Real.pi) := by
      have hc1 : Continuous fun x : ℝ ↦ (f x - f lam) * poissonKer lam x δ :=
        (hf_cont.sub continuous_const).mul
          (continuous_const.div (by fun_prop) fun _ ↦ by positivity)
      have hc2 : Continuous fun x : ℝ ↦ f lam * poissonKer lam x δ :=
        continuous_const.mul (continuous_const.div (by fun_prop) fun _ ↦ by positivity)
      have hadd := intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) (-4) 4)
        (hc2.intervalIntegrable (μ := volume) (-4) 4)
      have hcongr : (∫ x in (-4 : ℝ)..4, f x * poissonKer lam x δ) =
          ∫ x in (-4 : ℝ)..4,
            ((f x - f lam) * poissonKer lam x δ + f lam * poissonKer lam x δ) := by
        congr 1; ext x; ring
      rw [hcongr, hadd, intervalIntegral.integral_const_mul]; ring
    rw [hsplit]
    have h2a : |∫ x in (-4 : ℝ)..4, (f x - f lam) * poissonKer lam x δ| ≤
        9 * M1 * Real.sqrt δ := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun x ↦ (f x - f lam) * poissonKer lam x δ) (by norm_num : (-4 : ℝ) ≤ 4)
      have hc_ab : Continuous fun x : ℝ ↦ |(f x - f lam) * poissonKer lam x δ| :=
        ((hf_cont.sub continuous_const).mul
          (continuous_const.div (by fun_prop) fun _ ↦ by positivity)).abs
      have h2 : (∫ x in (-4 : ℝ)..4, |(f x - f lam) * poissonKer lam x δ|) ≤
          M1 * ∫ x in (-4 : ℝ)..4, δ * |lam - x| / ((lam - x) ^ 2 + δ ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by norm_num)
          (hc_ab.intervalIntegrable _ _)
          ((continuous_const.mul hker_int).intervalIntegrable _ _) fun x _ ↦ ?_
        dsimp only [poissonKer]
        rw [abs_mul, abs_of_pos (by positivity : 0 < δ / ((lam - x) ^ 2 + δ ^ 2))]
        have hlip := hf_lip x
        rw [abs_sub_comm x lam] at hlip
        calc |f x - f lam| * (δ / ((lam - x) ^ 2 + δ ^ 2))
            ≤ (M1 * |lam - x|) * (δ / ((lam - x) ^ 2 + δ ^ 2)) :=
              mul_le_mul_of_nonneg_right hlip (by positivity)
          _ = M1 * (δ * |lam - x| / ((lam - x) ^ 2 + δ ^ 2)) := by ring
      calc _ ≤ M1 * ∫ x in (-4 : ℝ)..4, δ * |lam - x| / ((lam - x) ^ 2 + δ ^ 2) := h1.trans h2
        _ ≤ M1 * (9 * Real.sqrt δ) :=
            mul_le_mul_of_nonneg_left (abs_mul_conjugateKer_integral_le lam hδ_pos) hM1_nn
        _ = 9 * M1 * Real.sqrt δ := by ring
    have h2b : |f lam * ((∫ x in (-4 : ℝ)..4, poissonKer lam x δ) - Real.pi)| ≤ ε / 3 := by
      by_cases hlt4 : |lam| < 4
      · rw [abs_mul, poissonKer_integral_eq_arctan lam hδ_pos]
        have hu1 : 0 < (4 - lam) / δ := div_pos (by linarith [(abs_lt.mp hlt4).2]) hδ_pos
        have hu2 : 0 < (4 + lam) / δ := div_pos (by linarith [(abs_lt.mp hlt4).1]) hδ_pos
        have ha1 : Real.pi / 2 - Real.arctan ((4 - lam) / δ) ≤ δ / d := by
          rw [← Real.arctan_inv_of_pos hu1]
          calc Real.arctan ((4 - lam) / δ)⁻¹ ≤ ((4 - lam) / δ)⁻¹ :=
                arctan_le_self_of_nonneg (by positivity)
            _ = δ / (4 - lam) := by rw [inv_div]
            _ ≤ δ / d := div_le_div_of_nonneg_left hδ_pos.le hd_pos
                (by simp only [d, hlt4, ↓reduceIte]; exact min_le_left _ _)
        have ha2 : Real.pi / 2 - Real.arctan ((4 + lam) / δ) ≤ δ / d := by
          rw [← Real.arctan_inv_of_pos hu2]
          calc Real.arctan ((4 + lam) / δ)⁻¹ ≤ ((4 + lam) / δ)⁻¹ :=
                arctan_le_self_of_nonneg (by positivity)
            _ = δ / (4 + lam) := by rw [inv_div]
            _ ≤ δ / d := div_le_div_of_nonneg_left hδ_pos.le hd_pos
                (by simp only [d, hlt4, ↓reduceIte]; exact min_le_right _ _)
        have hneg : Real.arctan ((-4 - lam) / δ) = -Real.arctan ((4 + lam) / δ) := by
          rw [show (-4 - lam) / δ = -((4 + lam) / δ) by ring, Real.arctan_neg]
        have hdiff_le : |Real.arctan ((4 - lam) / δ) - Real.arctan ((-4 - lam) / δ) - Real.pi| ≤
            2 * δ / d := by
          rw [hneg]
          have hlt1 := Real.arctan_lt_pi_div_two ((4 - lam) / δ)
          have hlt2 := Real.arctan_lt_pi_div_two ((4 + lam) / δ)
          have h2d : 2 * δ / d = δ / d + δ / d := by ring
          rw [abs_of_nonpos (by linarith)]
          linarith
        have hmul : |f lam| * (2 * δ / d) ≤ C3 * (ε / (3 * C3)) := by
          have h1 : |f lam| * (2 * δ / d) = (2 * |f lam| / d) * δ := by ring
          rw [h1]
          exact mul_le_mul (by dsimp only [C3]; linarith) hδ3 hδ_pos.le (by positivity)
        have hC3 : C3 * (ε / (3 * C3)) = ε / 3 := by field_simp [(by positivity : C3 ≠ 0)]
        exact (mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)).trans (by linarith)
      · rw [(hsupp lam (le_of_not_gt hlt4)).1, zero_mul, abs_zero]; linarith
    exact (abs_add_le _ _).trans (add_le_add h2a h2b)
  have hsqrt : Real.sqrt δ ≤ ε / (3 * C2) := by
    calc Real.sqrt δ ≤ Real.sqrt ((ε / (3 * C2)) ^ 2) := Real.sqrt_le_sqrt hδ2
      _ = ε / (3 * C2) := Real.sqrt_sq (by positivity)
  have h18 : 18 * M1 * Real.sqrt δ ≤ ε / 3 := by
    have h1 : (18 * M1) * Real.sqrt δ ≤ C2 * (ε / (3 * C2)) :=
      mul_le_mul (by dsimp only [C2]; linarith) hsqrt (Real.sqrt_nonneg _) (by positivity)
    have h2 : C2 * (ε / (3 * C2)) = ε / 3 := by field_simp [(by positivity : C2 ≠ 0)]
    linarith
  have htri1 := abs_add_le
    ((∫ y in (0 : ℝ)..δ, gA y) + ((∫ x in (-4 : ℝ)..4, f x * poissonKer lam x δ) - Real.pi * f lam))
    (δ * (∫ x in (-4 : ℝ)..4, f' x * conjugateKer lam x δ))
  have htri2 := abs_add_le
    (∫ y in (0 : ℝ)..δ, gA y) ((∫ x in (-4 : ℝ)..4, f x * poissonKer lam x δ) - Real.pi * f lam)
  linarith

private lemma integral_mu_intervalIntegral_swap₁ {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b C : ℝ} (hab : a ≤ b) {G : ℝ → ℝ → ℝ}
    (hmeas : Measurable (Function.uncurry G))
    (hbd : ∀ lam x, x ∈ Ioc a b → |G lam x| ≤ C) :
    (∫ lam, (∫ x in a..b, G lam x) ∂μ) = ∫ x in a..b, (∫ lam, G lam x ∂μ) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  have hint : Integrable (Function.uncurry G) (μ.prod (volume.restrict (Ioc a b))) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod (volume.restrict (Ioc a b))), p.2 ∈ Ioc a b :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    rw [Real.norm_eq_abs]; exact hbd p.1 p.2 hp
  exact MeasureTheory.integral_integral_swap hint

private lemma integral_mu_intervalIntegral_swap₂ {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b c d C : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {G : ℝ → ℝ → ℝ → ℝ}
    (hmeas : Measurable fun p : ℝ × (ℝ × ℝ) ↦ G p.1 p.2.2 p.2.1)
    (hbd : ∀ lam x y, x ∈ Ioc a b → y ∈ Ioc c d → |G lam x y| ≤ C) :
    (∫ lam, (∫ y in c..d, ∫ x in a..b, G lam x y) ∂μ) =
      ∫ y in c..d, ∫ x in a..b, (∫ lam, G lam x y ∂μ) := by
  have hinner (lam : ℝ) :
      (∫ y in c..d, ∫ x in a..b, G lam x y) =
      ∫ p in Ioc c d ×ˢ Ioc a b, G lam p.2 p.1 ∂(volume.prod volume) := by
    simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
    rw [← Measure.prod_restrict]
    have hint_p : Integrable (fun p : ℝ × ℝ ↦ G lam p.2 p.1)
        ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b))) := by
      have hm : Measurable (fun p : ℝ × ℝ ↦ G lam p.2 p.1) :=
        hmeas.comp (measurable_const.prodMk measurable_id)
      refine Integrable.of_bound hm.aestronglyMeasurable C ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      rw [Real.norm_eq_abs]; exact hbd lam p.2 p.1 hp.2 hp.1
    exact (MeasureTheory.integral_prod _ hint_p).symm
  have hrhs : (∫ y in c..d, ∫ x in a..b, (∫ lam, G lam x y ∂μ)) =
      ∫ p in Ioc c d ×ˢ Ioc a b, (∫ lam, G lam p.2 p.1 ∂μ) ∂(volume.prod volume) := by
    simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
    rw [← Measure.prod_restrict]
    have hint_p : Integrable (fun p : ℝ × ℝ ↦ ∫ lam, G lam p.2 p.1 ∂μ)
        ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b))) := by
      have hm : StronglyMeasurable (fun p : ℝ × ℝ ↦ ∫ lam, G lam p.2 p.1 ∂μ) :=
        StronglyMeasurable.integral_prod_left hmeas.stronglyMeasurable
      refine Integrable.of_bound hm.aestronglyMeasurable (C * μ.real Set.univ) ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      exact norm_integral_le_of_norm_le_const (ae_of_all _ fun lam ↦ by
        rw [Real.norm_eq_abs]; exact hbd lam p.2 p.1 hp.2 hp.1)
    exact (MeasureTheory.integral_prod _ hint_p).symm
  simp_rw [hinner]
  rw [hrhs]
  have hprod_lt : (volume.prod volume) (Ioc c d ×ˢ Ioc a b) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  have _ : IsFiniteMeasure ((volume.prod volume).restrict (Ioc c d ×ˢ Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hprod_lt⟩
  have hint_all : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ G p.1 p.2.2 p.2.1)
      (μ.prod ((volume.prod volume).restrict (Ioc c d ×ˢ Ioc a b))) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
    have hae : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂(μ.prod ((volume.prod volume).restrict (Ioc c d ×ˢ Ioc a b))),
        p.2 ∈ Ioc c d ×ˢ Ioc a b :=
      Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc))
    filter_upwards [hae] with p hp
    rw [Real.norm_eq_abs]; exact hbd p.1 p.2.2 p.2.1 hp.2 hp.1
  exact MeasureTheory.integral_integral_swap hint_all

private lemma integrable_double_intervalIntegral_of_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b c d C : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {G : ℝ → ℝ → ℝ → ℝ}
    (hmeas : Measurable fun p : ℝ × (ℝ × ℝ) ↦ G p.1 p.2.2 p.2.1)
    (hbd : ∀ lam x y, x ∈ Ioc a b → y ∈ Ioc c d → |G lam x y| ≤ C) :
    Integrable (fun lam ↦ ∫ y in c..d, ∫ x in a..b, G lam x y) μ := by
  have hsw : (fun lam ↦ ∫ y in c..d, ∫ x in a..b, G lam x y) =
      fun lam ↦ ∫ p in Ioc c d ×ˢ Ioc a b, G lam p.2 p.1 ∂(volume.prod volume) := by
    ext lam
    simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
    rw [← Measure.prod_restrict]
    have hp : Integrable (fun p : ℝ × ℝ ↦ G lam p.2 p.1)
        ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b))) := by
      refine Integrable.of_bound
        (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      rw [Real.norm_eq_abs]; exact hbd lam p.2 p.1 hp.2 hp.1
    exact (MeasureTheory.integral_prod _ hp).symm
  rw [hsw]
  have hst : StronglyMeasurable
      (fun lam ↦ ∫ p in Ioc c d ×ˢ Ioc a b, G lam p.2 p.1 ∂(volume.prod volume)) :=
    StronglyMeasurable.integral_prod_right
      (f := fun lam (p : ℝ × ℝ) ↦ G lam p.2 p.1)
      (ν := (volume.prod volume).restrict (Ioc c d ×ˢ Ioc a b)) hmeas.stronglyMeasurable
  refine Integrable.of_bound hst.aestronglyMeasurable (C * ((d - c) * (b - a)))
    (ae_of_all _ fun lam ↦ ?_)
  have hprod_lt : (volume.prod volume) (Ioc c d ×ˢ Ioc a b) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  have h1 := norm_setIntegral_le_of_norm_le_const (C := C)
    (s := Ioc c d ×ˢ Ioc a b) (μ := volume.prod volume) hprod_lt fun p hp ↦ by
      rw [Real.norm_eq_abs]; exact hbd lam p.2 p.1 hp.2 hp.1
  have hvol : (volume.prod volume).real (Ioc c d ×ˢ Ioc a b) = (d - c) * (b - a) := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, Real.volume_real_Ioc_of_le hcd, Real.volume_real_Ioc_of_le hab]
  rwa [hvol] at h1

/-- **Four-term Helffer--Sjöstrand formula** for any finite measure `μ` on `ℝ` and the explicit
`C²` smoothed step test function `hsTest E η`. -/
theorem helffer_sjostrand_measure {μ : Measure ℝ} [IsFiniteMeasure μ]
    {E η : ℝ} (hE1 : -2 ≤ E) (hE2 : E ≤ 2) (hη_pos : 0 < η) (hη : η ≤ 1 / 2) :
    Real.pi * ∫ lam, hsTest E η lam ∂μ =
      (∫ y in (0 : ℝ)..η, ∫ x in (-4 : ℝ)..4,
        (-y) * hsTestDeriv2 E η x * (resolventTransform μ (⟨x, y⟩ : ℂ)).im) +
      η * (∫ x in (-4 : ℝ)..4,
        hsTestDeriv E η x * (resolventTransform μ (⟨x, η⟩ : ℂ)).re) +
      (∫ y in η..1, ∫ x in (-4 : ℝ)..4,
        hsCutoff y * hsTestDeriv E η x * (resolventTransform μ (⟨x, y⟩ : ℂ)).re) -
      (∫ y in (1 / 2 : ℝ)..1, ∫ x in (-4 : ℝ)..4,
        hsCutoffDeriv y * hsTest E η x * (resolventTransform μ (⟨x, y⟩ : ℂ)).im) := by
  have hf_cont : Continuous (hsTest E η) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hsTest E η x).continuousAt
  have hf'_cont : Continuous (hsTestDeriv E η) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hsTestDeriv E η x).continuousAt
  have hf''_cont : Continuous (hsTestDeriv2 E η) := continuous_hsTestDeriv2 E η
  have hcut_cont : Continuous hsCutoff :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_hsCutoff y).continuousAt
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (-4 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    (f := hsTestDeriv E η) hf'_cont.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (-4 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    (f := hsTestDeriv2 E η) hf''_cont.continuousOn
  have hM1_nn : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 ⟨by norm_num, by norm_num⟩)
  have hM2_nn : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0 ⟨by norm_num, by norm_num⟩)
  have hpt (lam : ℝ) := helffer_sjostrand_point_mass (hasDerivAt_hsTest E η)
    (hasDerivAt_hsTestDeriv E η) hf''_cont (hsTest_support_four hE1 hE2 hη_pos hη)
    hη_pos hη lam
  have hmeas_P : Measurable fun p : ℝ × (ℝ × ℝ) ↦ poissonKer p.1 p.2.2 p.2.1 := by
    unfold poissonKer
    exact (measurable_fst.comp measurable_snd).div
      (((measurable_fst.sub (measurable_snd.comp measurable_snd)).pow_const 2).add
        ((measurable_fst.comp measurable_snd).pow_const 2))
  have hmeas_Q : Measurable fun p : ℝ × (ℝ × ℝ) ↦ conjugateKer p.1 p.2.2 p.2.1 := by
    unfold conjugateKer
    exact (measurable_fst.sub (measurable_snd.comp measurable_snd)).div
      (((measurable_fst.sub (measurable_snd.comp measurable_snd)).pow_const 2).add
        ((measurable_fst.comp measurable_snd).pow_const 2))
  have hbd_Q (lam x y : ℝ) (hy : 0 < y) : |conjugateKer lam x y| ≤ 1 / y := by
    dsimp only [conjugateKer]
    rw [abs_div, abs_of_pos (by positivity : 0 < (lam - x) ^ 2 + y ^ 2),
      div_le_div_iff₀ (by positivity) hy, one_mul]
    have hsq : (lam - x) ^ 2 = |lam - x| ^ 2 := (sq_abs _).symm
    nlinarith [sq_nonneg (|lam - x| - y)]
  have hbd_P (lam x y : ℝ) (hy : 0 < y) : |poissonKer lam x y| ≤ 1 / y := by
    dsimp only [poissonKer]
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) hy, one_mul]
    nlinarith [sq_nonneg (lam - x)]
  have hbd_yP (lam x y : ℝ) (hy : 0 < y) : |y * poissonKer lam x y| ≤ 1 := by
    dsimp only [poissonKer]
    rw [abs_of_pos (by positivity), ← mul_div_assoc, div_le_one (by positivity)]
    nlinarith [sq_nonneg (lam - x)]
  have hm1 : Measurable fun p : ℝ × (ℝ × ℝ) ↦
      (-(p.2.1)) * hsTestDeriv2 E η p.2.2 * poissonKer p.1 p.2.2 p.2.1 :=
    (((measurable_fst.comp measurable_snd).neg).mul
      (hf''_cont.measurable.comp (measurable_snd.comp measurable_snd))).mul hmeas_P
  have hm2 : Measurable (Function.uncurry fun lam x ↦
      hsTestDeriv E η x * conjugateKer lam x η) := by
    unfold Function.uncurry conjugateKer
    exact (hf'_cont.measurable.comp measurable_snd).mul
      ((measurable_fst.sub measurable_snd).div
        (((measurable_fst.sub measurable_snd).pow_const 2).add measurable_const))
  have hm3 : Measurable fun p : ℝ × (ℝ × ℝ) ↦
      hsCutoff p.2.1 * hsTestDeriv E η p.2.2 * conjugateKer p.1 p.2.2 p.2.1 :=
    ((hcut_cont.measurable.comp (measurable_fst.comp measurable_snd)).mul
      (hf'_cont.measurable.comp (measurable_snd.comp measurable_snd))).mul hmeas_Q
  have hm4 : Measurable fun p : ℝ × (ℝ × ℝ) ↦
      hsCutoffDeriv p.2.1 * hsTest E η p.2.2 * poissonKer p.1 p.2.2 p.2.1 :=
    ((continuous_hsCutoffDeriv.measurable.comp (measurable_fst.comp measurable_snd)).mul
      (hf_cont.measurable.comp (measurable_snd.comp measurable_snd))).mul hmeas_P
  have hb1 : ∀ lam x y, x ∈ Ioc (-4 : ℝ) 4 → y ∈ Ioc (0 : ℝ) η →
      |(-y) * hsTestDeriv2 E η x * poissonKer lam x y| ≤ M2 := fun lam x y hx hy ↦ by
    rw [show (-y) * hsTestDeriv2 E η x * poissonKer lam x y =
        -(hsTestDeriv2 E η x * (y * poissonKer lam x y)) by ring, abs_neg, abs_mul]
    have hfx : |hsTestDeriv2 E η x| ≤ M2 := by
      simpa only [Real.norm_eq_abs] using hM2 x ⟨hx.1.le, hx.2⟩
    exact (mul_le_mul hfx (hbd_yP lam x y hy.1) (abs_nonneg _) hM2_nn).trans (by rw [mul_one])
  have hb2 : ∀ lam x, x ∈ Ioc (-4 : ℝ) 4 →
      |hsTestDeriv E η x * conjugateKer lam x η| ≤ M1 / η := fun lam x hx ↦ by
    rw [abs_mul]
    have hfx : |hsTestDeriv E η x| ≤ M1 := by
      simpa only [Real.norm_eq_abs] using hM1 x ⟨hx.1.le, hx.2⟩
    calc |hsTestDeriv E η x| * |conjugateKer lam x η|
        ≤ M1 * (1 / η) := mul_le_mul hfx (hbd_Q lam x η hη_pos) (abs_nonneg _) hM1_nn
      _ = M1 / η := by ring
  have hb3 : ∀ lam x y, x ∈ Ioc (-4 : ℝ) 4 → y ∈ Ioc η 1 →
      |hsCutoff y * hsTestDeriv E η x * conjugateKer lam x y| ≤ M1 / η := fun lam x y hx hy ↦ by
    rw [abs_mul, abs_mul]
    have hc : |hsCutoff y| ≤ 1 := by
      rw [abs_of_nonneg (hsCutoff_mem_Icc y).1]; exact (hsCutoff_mem_Icc y).2
    have hfx : |hsTestDeriv E η x| ≤ M1 := by
      simpa only [Real.norm_eq_abs] using hM1 x ⟨hx.1.le, hx.2⟩
    have hq : |conjugateKer lam x y| ≤ 1 / η :=
      (hbd_Q lam x y (lt_trans hη_pos hy.1)).trans (one_div_le_one_div_of_le hη_pos hy.1.le)
    calc _ ≤ 1 * M1 * (1 / η) := mul_le_mul (mul_le_mul hc hfx (abs_nonneg _) zero_le_one) hq
          (abs_nonneg _) (by positivity)
      _ = M1 / η := by ring
  have hb4 : ∀ lam x y, x ∈ Ioc (-4 : ℝ) 4 → y ∈ Ioc (1 / 2 : ℝ) 1 →
      |hsCutoffDeriv y * hsTest E η x * poissonKer lam x y| ≤ 8 := fun lam x y _ hy ↦ by
    rw [abs_mul, abs_mul]
    have hf1 : |hsTest E η x| ≤ 1 := by
      rw [abs_of_nonneg (hsTest_mem_Icc hE1 hη_pos).1]; exact (hsTest_mem_Icc hE1 hη_pos).2
    have hP : |poissonKer lam x y| ≤ 2 :=
      (hbd_P lam x y (by linarith [hy.1])).trans
        ((one_div_le_one_div_of_le (by norm_num) hy.1.le).trans (by norm_num))
    calc _ ≤ 4 * 1 * 2 := mul_le_mul (mul_le_mul (abs_hsCutoffDeriv_le y) hf1
          (abs_nonneg _) (by norm_num)) hP (abs_nonneg _) (by norm_num)
      _ = 8 := by norm_num
  have ht1_int := integrable_double_intervalIntegral_of_bound (μ := μ)
    (by norm_num) hη_pos.le hm1 hb1
  have ht2_int : Integrable (fun lam ↦ η * ∫ x in (-4 : ℝ)..4,
      hsTestDeriv E η x * conjugateKer lam x η) μ := by
    have hsw : (fun lam ↦ ∫ x in (-4 : ℝ)..4, hsTestDeriv E η x * conjugateKer lam x η) =
        fun lam ↦ ∫ x in Ioc (-4 : ℝ) 4, hsTestDeriv E η x * conjugateKer lam x η := by
      ext lam; rw [intervalIntegral.integral_of_le (by norm_num)]
    refine Integrable.const_mul ?_ η
    rw [hsw]
    have hst : StronglyMeasurable
        (fun lam ↦ ∫ x in Ioc (-4 : ℝ) 4, hsTestDeriv E η x * conjugateKer lam x η) :=
      StronglyMeasurable.integral_prod_right
        (f := fun lam x ↦ hsTestDeriv E η x * conjugateKer lam x η)
        (ν := volume.restrict (Ioc (-4 : ℝ) 4)) hm2.stronglyMeasurable
    refine Integrable.of_bound hst.aestronglyMeasurable ((M1 / η) * 8) (ae_of_all _ fun lam ↦ ?_)
    have h1 := norm_setIntegral_le_of_norm_le_const (C := M1 / η)
      (s := Ioc (-4 : ℝ) 4) (μ := volume) measure_Ioc_lt_top fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hb2 lam x hx
    rwa [Real.volume_real_Ioc_of_le (by norm_num), show (4 : ℝ) - -4 = 8 by norm_num] at h1
  have ht3_int := integrable_double_intervalIntegral_of_bound (μ := μ)
    (by norm_num) (by linarith) hm3 hb3
  have ht4_int := integrable_double_intervalIntegral_of_bound (μ := μ)
    (by norm_num) (by norm_num) hm4 hb4
  rw [← integral_const_mul]
  rw [show (fun lam ↦ Real.pi * hsTest E η lam) = fun lam ↦
      (∫ y in (0 : ℝ)..η, ∫ x in (-4 : ℝ)..4, (-y) * hsTestDeriv2 E η x * poissonKer lam x y) +
      η * (∫ x in (-4 : ℝ)..4, hsTestDeriv E η x * conjugateKer lam x η) +
      (∫ y in η..1, ∫ x in (-4 : ℝ)..4, hsCutoff y * hsTestDeriv E η x * conjugateKer lam x y) -
      (∫ y in (1 / 2 : ℝ)..1, ∫ x in (-4 : ℝ)..4,
        hsCutoffDeriv y * hsTest E η x * poissonKer lam x y) from funext hpt]
  have h12 : Integrable (fun lam ↦
      (∫ y in (0 : ℝ)..η, ∫ x in (-4 : ℝ)..4, (-y) * hsTestDeriv2 E η x * poissonKer lam x y) +
      η * (∫ x in (-4 : ℝ)..4, hsTestDeriv E η x * conjugateKer lam x η)) μ := ht1_int.add ht2_int
  have h123 : Integrable (fun lam ↦
      ((∫ y in (0 : ℝ)..η, ∫ x in (-4 : ℝ)..4, (-y) * hsTestDeriv2 E η x * poissonKer lam x y) +
      η * (∫ x in (-4 : ℝ)..4, hsTestDeriv E η x * conjugateKer lam x η)) +
      (∫ y in η..1, ∫ x in (-4 : ℝ)..4,
        hsCutoff y * hsTestDeriv E η x * conjugateKer lam x y)) μ := h12.add ht3_int
  rw [integral_sub h123 ht4_int, integral_add h12 ht3_int, integral_add ht1_int ht2_int]
  have hs1 : (∫ lam, (∫ y in (0 : ℝ)..η, ∫ x in (-4 : ℝ)..4,
        (-y) * hsTestDeriv2 E η x * poissonKer lam x y) ∂μ) =
      ∫ y in (0 : ℝ)..η, ∫ x in (-4 : ℝ)..4,
        (-y) * hsTestDeriv2 E η x * (resolventTransform μ (⟨x, y⟩ : ℂ)).im := by
    rw [integral_mu_intervalIntegral_swap₂ (by norm_num) hη_pos.le hm1 hb1]
    refine intervalIntegral.integral_congr fun y _ ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [integral_const_mul, MeasureTheory.im_resolventTransform]; rfl
  have hs2 : (∫ lam, η * (∫ x in (-4 : ℝ)..4, hsTestDeriv E η x * conjugateKer lam x η) ∂μ) =
      η * ∫ x in (-4 : ℝ)..4, hsTestDeriv E η x * (resolventTransform μ (⟨x, η⟩ : ℂ)).re := by
    rw [integral_const_mul, integral_mu_intervalIntegral_swap₁ (by norm_num) hm2 hb2]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [integral_const_mul,
      bulk_re_resTrans (show (⟨x, η⟩ : ℂ).im ≠ 0 from hη_pos.ne')]; rfl
  have hs3 : (∫ lam, (∫ y in η..1, ∫ x in (-4 : ℝ)..4,
        hsCutoff y * hsTestDeriv E η x * conjugateKer lam x y) ∂μ) =
      ∫ y in η..1, ∫ x in (-4 : ℝ)..4,
        hsCutoff y * hsTestDeriv E η x * (resolventTransform μ (⟨x, y⟩ : ℂ)).re := by
    rw [integral_mu_intervalIntegral_swap₂ (by norm_num) (by linarith) hm3 hb3]
    refine intervalIntegral.integral_congr fun y hy ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [uIcc_of_le (by linarith)] at hy
    rw [integral_const_mul,
      bulk_re_resTrans (show (⟨x, y⟩ : ℂ).im ≠ 0 from (lt_of_lt_of_le hη_pos hy.1).ne')]; rfl
  have hs4 : (∫ lam, (∫ y in (1 / 2 : ℝ)..1, ∫ x in (-4 : ℝ)..4,
        hsCutoffDeriv y * hsTest E η x * poissonKer lam x y) ∂μ) =
      ∫ y in (1 / 2 : ℝ)..1, ∫ x in (-4 : ℝ)..4,
        hsCutoffDeriv y * hsTest E η x * (resolventTransform μ (⟨x, y⟩ : ℂ)).im := by
    rw [integral_mu_intervalIntegral_swap₂ (by norm_num) (by norm_num) hm4 hb4]
    refine intervalIntegral.integral_congr fun y _ ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [integral_const_mul, MeasureTheory.im_resolventTransform]; rfl
  rw [hs1, hs2, hs3, hs4]

end HelfferSjostrand
end ProbabilityTheory

end
