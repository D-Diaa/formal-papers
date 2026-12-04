/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.TimeScales.ComplexExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Hilger Time-Scale Trigonometric Functions

This module develops the Hilger cosine and sine functions `TimeScale.hilgerCos` and
`TimeScale.hilgerSin` on an arbitrary time scale `𝕋` under standard Lean axioms:

1. **Definitions and Euler representation**: `hilgerCos`, `hilgerSin`, `hilgerExp_neg_I_eq_star`,
   `ofReal_hilgerCos`, `ofReal_hilgerSin`, Euler decompositions, self-normalization, and parity.
2. **Algebraic, addition, and forward-jump identities**: Pythagorean identity and bounds via
   `timeScaleExp (fun τ ↦ 𝕋.mu τ * (p τ) ^ 2)`, endpoint reversal (`hilgerCos_swap`,
   `hilgerSin_swap`), forward-jump formulas (`hilgerCos_sigma`, `hilgerSin_sigma`), and
   addition/difference identities (`hilgerCos_add`, `hilgerSin_add`, etc.).
3. **Regularity, $\Delta$-derivatives, periodicity, and specializations**: continuity and
   `rd`-continuity, vector and scalar $\Delta$-differential equations (`hasVecDeltaDerivAt_*`,
   `hasDeltaDerivAt_*`), `IsPeriodic` shift and monodromy invariance, and `TimeScale.real` /
   `TimeScale.scaledInt` specializations.
-/

public section

open Set Filter Topology MeasureTheory
open scoped Real Interval

namespace TimeScale

/-! ### 1. Internal Helpers -/

section Helpers

private lemma isRdContinuous_I_mul_ofReal {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p) :
    𝕋.IsRdContinuous (fun τ ↦ Complex.I * (p τ : ℂ)) :=
  (hp.comp_continuous Complex.continuous_ofReal).comp_continuous
    (continuous_const.mul continuous_id)

private lemma isComplexRegressive_I_mul_ofReal (𝕋 : TimeScale) (p : ℝ → ℝ) :
    𝕋.IsComplexRegressive (fun τ ↦ Complex.I * (p τ : ℂ)) := by
  intro τ _ hzero
  have hre : (1 + (𝕋.mu τ : ℂ) * (Complex.I * (p τ : ℂ))).re = 1 := by
    simp [Complex.add_re, Complex.mul_re]
  rw [hzero, Complex.zero_re] at hre
  exact zero_ne_one hre

private lemma cylinderTransformC_neg_I_eq_star (𝕋 : TimeScale) (p : ℝ → ℝ) (τ : ℝ) :
    cylinderTransformC (𝕋.mu τ) (-Complex.I * (p τ : ℂ)) =
      star (cylinderTransformC (𝕋.mu τ) (Complex.I * (p τ : ℂ))) := by
  by_cases hmu : 𝕋.mu τ = 0
  · rw [hmu, cylinderTransformC_zero, cylinderTransformC_zero]
    simp [Complex.conj_ofReal]
  · rw [cylinderTransformC_of_ne_zero hmu, cylinderTransformC_of_ne_zero hmu]
    have harg : (1 + (𝕋.mu τ : ℂ) * (Complex.I * (p τ : ℂ))).arg ≠ Real.pi := by
      have hre : 0 < (1 + (𝕋.mu τ : ℂ) * (Complex.I * (p τ : ℂ))).re := by
        simp [Complex.add_re, Complex.mul_re]
      have hne0 : 1 + (𝕋.mu τ : ℂ) * (Complex.I * (p τ : ℂ)) ≠ 0 := fun h0 ↦ by
        rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
      intro hpi
      have hcos := Complex.cos_arg hne0
      rw [hpi, Real.cos_pi] at hcos
      have hdiv : 0 < (1 + (𝕋.mu τ : ℂ) * (Complex.I * (p τ : ℂ))).re /
          ‖1 + (𝕋.mu τ : ℂ) * (Complex.I * (p τ : ℂ))‖ :=
        div_pos hre (norm_pos_iff.mpr hne0)
      linarith
    have hconj_arg : 1 + (𝕋.mu τ : ℂ) * (-Complex.I * (p τ : ℂ)) =
        starRingEnd ℂ (1 + (𝕋.mu τ : ℂ) * (Complex.I * (p τ : ℂ))) := by
      simp [Complex.conj_ofReal]
    rw [hconj_arg, Complex.log_conj _ harg, Complex.star_def, map_mul, map_div₀, map_one,
      Complex.conj_ofReal]

private lemma exists_gt_of_kappaTop {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋.kappaTop)
    (hnotmax : ¬ IsGreatest (𝕋 : Set ℝ) t) : ∃ u ∈ 𝕋, t < u := by
  by_contra hne
  exact hnotmax ⟨ht.1, fun u hu ↦ not_lt.mp fun htu ↦ hne ⟨u, hu, htu⟩⟩

private lemma one_add_mul_I_mul_ofReal_ne_zero (h : ℝ) (x : ℝ) :
    1 + (h : ℂ) * (Complex.I * (x : ℂ)) ≠ 0 := fun h0 ↦ by
  have hre : (1 + (h : ℂ) * (Complex.I * (x : ℂ))).re = 1 := by
    simp [Complex.add_re, Complex.mul_re]
  rw [h0, Complex.zero_re] at hre
  exact zero_ne_one hre

end Helpers

/-! ### 2. Definitions and Euler Representation -/

section Definitions

/-- Hilger cosine `cos_p(t, s) = Re(e_{ip}(t, s))` for `p : ℝ → ℝ` on `𝕋`. -/
noncomputable def hilgerCos (𝕋 : TimeScale) (p : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (𝕋.hilgerExp (fun τ ↦ Complex.I * (p τ : ℂ)) t s).re

/-- Hilger sine `sin_p(t, s) = Im(e_{ip}(t, s))` for `p : ℝ → ℝ` on `𝕋`. -/
noncomputable def hilgerSin (𝕋 : TimeScale) (p : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (𝕋.hilgerExp (fun τ ↦ Complex.I * (p τ : ℂ)) t s).im

/-- Unfolding lemma for `TimeScale.hilgerCos`. -/
theorem hilgerCos_def (𝕋 : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    𝕋.hilgerCos p t s = (𝕋.hilgerExp (fun τ ↦ Complex.I * (p τ : ℂ)) t s).re := by rfl

/-- Unfolding lemma for `TimeScale.hilgerSin`. -/
theorem hilgerSin_def (𝕋 : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    𝕋.hilgerSin p t s = (𝕋.hilgerExp (fun τ ↦ Complex.I * (p τ : ℂ)) t s).im := by rfl

/-- Complex-conjugation symmetry `e_{-ip}(t, s) = star (e_{ip}(t, s))` for real `p`. -/
theorem hilgerExp_neg_I_eq_star (𝕋 : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    𝕋.hilgerExp (fun τ ↦ -Complex.I * (p τ : ℂ)) t s =
      star (𝕋.hilgerExp (fun τ ↦ Complex.I * (p τ : ℂ)) t s) := by
  have hint_le : ∀ a b : ℝ, a ≤ b →
      𝕋.signedDeltaIntegral a b
          (fun τ ↦ cylinderTransformC (𝕋.mu τ) (-Complex.I * (p τ : ℂ))) =
        star (𝕋.signedDeltaIntegral a b
          (fun τ ↦ cylinderTransformC (𝕋.mu τ) (Complex.I * (p τ : ℂ)))) := by
    intro a b hab
    rw [signedDeltaIntegral_of_le hab, signedDeltaIntegral_of_le hab, Complex.star_def,
      ← integral_conj]
    refine setIntegral_congr_fun (𝕋.measurableSet_Ico a b) fun x _ ↦ ?_
    rw [← Complex.star_def]
    exact cylinderTransformC_neg_I_eq_star 𝕋 p x
  rw [hilgerExp_def, hilgerExp_def, Complex.star_def, ← Complex.exp_conj, ← Complex.star_def]
  congr 1
  rcases le_total s t with hst | hts
  · exact hint_le s t hst
  · rw [signedDeltaIntegral_swap 𝕋 t s, signedDeltaIntegral_swap 𝕋 t s, star_neg,
      hint_le t s hts]

/-- Euler formula `(cos_p(t, s) : ℂ) = (e_{ip}(t, s) + e_{-ip}(t, s)) / 2`. -/
theorem ofReal_hilgerCos (𝕋 : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    (𝕋.hilgerCos p t s : ℂ) =
      (𝕋.hilgerExp (fun τ ↦ Complex.I * (p τ : ℂ)) t s +
        𝕋.hilgerExp (fun τ ↦ -Complex.I * (p τ : ℂ)) t s) / 2 := by
  rw [hilgerCos_def, hilgerExp_neg_I_eq_star, Complex.re_eq_add_conj]; rfl

/-- Euler formula `(sin_p(t, s) : ℂ) = (e_{ip}(t, s) - e_{-ip}(t, s)) / (2 * I)`. -/
theorem ofReal_hilgerSin (𝕋 : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    (𝕋.hilgerSin p t s : ℂ) =
      (𝕋.hilgerExp (fun τ ↦ Complex.I * (p τ : ℂ)) t s -
        𝕋.hilgerExp (fun τ ↦ -Complex.I * (p τ : ℂ)) t s) / (2 * Complex.I) := by
  rw [hilgerSin_def, hilgerExp_neg_I_eq_star, Complex.im_eq_sub_conj]; rfl

/-- Euler decomposition `e_{ip}(t, s) = cos_p(t, s) + I * sin_p(t, s)`. -/
theorem hilgerExp_I_eq_hilgerCos_add_I_mul_hilgerSin (𝕋 : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    𝕋.hilgerExp (fun τ ↦ Complex.I * (p τ : ℂ)) t s =
      (𝕋.hilgerCos p t s : ℂ) + Complex.I * (𝕋.hilgerSin p t s : ℂ) := by
  rw [hilgerCos_def, hilgerSin_def, mul_comm Complex.I]
  exact (Complex.re_add_im _).symm

/-- Conjugate Euler decomposition `e_{-ip}(t, s) = cos_p(t, s) - I * sin_p(t, s)`. -/
theorem hilgerExp_neg_I_eq_hilgerCos_sub_I_mul_hilgerSin (𝕋 : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    𝕋.hilgerExp (fun τ ↦ -Complex.I * (p τ : ℂ)) t s =
      (𝕋.hilgerCos p t s : ℂ) - Complex.I * (𝕋.hilgerSin p t s : ℂ) := by
  rw [hilgerExp_neg_I_eq_star, hilgerExp_I_eq_hilgerCos_add_I_mul_hilgerSin]
  simp [Complex.conj_ofReal, sub_eq_add_neg]

/-- Normalization at identical endpoints: `cos_p(s, s) = 1`. -/
@[simp]
theorem hilgerCos_self (𝕋 : TimeScale) (p : ℝ → ℝ) (s : ℝ) : 𝕋.hilgerCos p s s = 1 := by
  simp [hilgerCos_def]

/-- Normalization at identical endpoints: `sin_p(s, s) = 0`. -/
@[simp]
theorem hilgerSin_self (𝕋 : TimeScale) (p : ℝ → ℝ) (s : ℝ) : 𝕋.hilgerSin p s s = 0 := by
  simp [hilgerSin_def]

/-- Evenness in the rate function: `cos_{-p}(t, s) = cos_p(t, s)`. -/
theorem hilgerCos_neg (𝕋 : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    𝕋.hilgerCos (fun τ ↦ -p τ) t s = 𝕋.hilgerCos p t s := by
  have hfun : (fun τ ↦ Complex.I * ((-p τ : ℝ) : ℂ)) = fun τ ↦ -Complex.I * (p τ : ℂ) := by
    funext τ; push_cast; ring
  rw [hilgerCos_def, hfun, hilgerExp_neg_I_eq_star, Complex.star_def, Complex.conj_re,
    ← hilgerCos_def]

/-- Oddness in the rate function: `sin_{-p}(t, s) = -sin_p(t, s)`. -/
theorem hilgerSin_neg (𝕋 : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    𝕋.hilgerSin (fun τ ↦ -p τ) t s = -𝕋.hilgerSin p t s := by
  have hfun : (fun τ ↦ Complex.I * ((-p τ : ℝ) : ℂ)) = fun τ ↦ -Complex.I * (p τ : ℂ) := by
    funext τ; push_cast; ring
  rw [hilgerSin_def, hfun, hilgerExp_neg_I_eq_star, Complex.star_def, Complex.conj_im,
    ← hilgerSin_def]

end Definitions

/-! ### 3. Algebraic, Addition, and Forward-Jump Identities -/

section AlgebraicIdentities

private lemma star_hilgerExp_I {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    star (𝕋.hilgerExp (fun τ ↦ Complex.I * (p τ : ℂ)) t s) =
      (𝕋.timeScaleExp (fun τ ↦ 𝕋.mu τ * (p τ) ^ 2) t s : ℂ) *
        𝕋.hilgerExp (fun τ ↦ Complex.I * (p τ : ℂ)) s t := by
  set z := 𝕋.hilgerExp (fun τ ↦ Complex.I * (p τ : ℂ)) t s
  have hz_ne : z ≠ 0 := hilgerExp_ne_zero 𝕋 _ t s
  have hmul : z * star z = (𝕋.timeScaleExp (fun τ ↦ 𝕋.mu τ * (p τ) ^ 2) t s : ℂ) := by
    rw [← hilgerExp_neg_I_eq_star]
    exact hilgerExp_I_mul_hilgerExp_neg_I hp hs ht
  rw [← hilgerExp_inv]
  apply mul_left_cancel₀ hz_ne
  calc z * star z = (𝕋.timeScaleExp (fun τ ↦ 𝕋.mu τ * (p τ) ^ 2) t s : ℂ) := hmul
    _ = (z * z⁻¹) * (𝕋.timeScaleExp (fun τ ↦ 𝕋.mu τ * (p τ) ^ 2) t s : ℂ) := by
        rw [mul_inv_cancel₀ hz_ne, one_mul]
    _ = z * ((𝕋.timeScaleExp (fun τ ↦ 𝕋.mu τ * (p τ) ^ 2) t s : ℂ) * z⁻¹) := by ring

/-- Time-scale Pythagorean identity `cos_p(t, s)^2 + sin_p(t, s)^2 = e_{μ p^2}(t, s)`. -/
theorem hilgerCos_sq_add_hilgerSin_sq {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    (𝕋.hilgerCos p t s) ^ 2 + (𝕋.hilgerSin p t s) ^ 2 =
      𝕋.timeScaleExp (fun τ ↦ 𝕋.mu τ * (p τ) ^ 2) t s := by
  have hmul := hilgerExp_I_mul_hilgerExp_neg_I hp hs ht
  rw [hilgerExp_I_eq_hilgerCos_add_I_mul_hilgerSin,
    hilgerExp_neg_I_eq_hilgerCos_sub_I_mul_hilgerSin] at hmul
  have hre := congrArg Complex.re hmul
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
    mul_zero, sub_zero, zero_add, zero_mul, one_mul] at hre
  linarith [sq (𝕋.hilgerCos p t s), sq (𝕋.hilgerSin p t s)]

/-- Upper bound `cos_p(t, s)^2 ≤ e_{μ p^2}(t, s)`. -/
theorem hilgerCos_sq_le_timeScaleExp {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    (𝕋.hilgerCos p t s) ^ 2 ≤ 𝕋.timeScaleExp (fun τ ↦ 𝕋.mu τ * (p τ) ^ 2) t s := by
  linarith [hilgerCos_sq_add_hilgerSin_sq hp hs ht, sq_nonneg (𝕋.hilgerSin p t s)]

/-- Upper bound `sin_p(t, s)^2 ≤ e_{μ p^2}(t, s)`. -/
theorem hilgerSin_sq_le_timeScaleExp {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    (𝕋.hilgerSin p t s) ^ 2 ≤ 𝕋.timeScaleExp (fun τ ↦ 𝕋.mu τ * (p τ) ^ 2) t s := by
  linarith [hilgerCos_sq_add_hilgerSin_sq hp hs ht, sq_nonneg (𝕋.hilgerCos p t s)]

/-- Endpoint-reversal identity `cos_p(t, s) = e_{μ p^2}(t, s) * cos_p(s, t)`. -/
theorem hilgerCos_swap {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    𝕋.hilgerCos p t s =
      𝕋.timeScaleExp (fun τ ↦ 𝕋.mu τ * (p τ) ^ 2) t s * 𝕋.hilgerCos p s t := by
  simpa [hilgerCos_def] using congrArg Complex.re (star_hilgerExp_I hp hs ht)

/-- Endpoint-reversal identity `sin_p(t, s) = -e_{μ p^2}(t, s) * sin_p(s, t)`. -/
theorem hilgerSin_swap {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    𝕋.hilgerSin p t s =
      -𝕋.timeScaleExp (fun τ ↦ 𝕋.mu τ * (p τ) ^ 2) t s * 𝕋.hilgerSin p s t := by
  have him := congrArg Complex.im (star_hilgerExp_I hp hs ht)
  simp only [Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero] at him
  rw [hilgerSin_def, hilgerSin_def]; linarith

/-- Forward-jump identity `cos_p(σ(t), s) = cos_p(t, s) - μ(t) * p(t) * sin_p(t, s)`. -/
theorem hilgerCos_sigma {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) :
    𝕋.hilgerCos p (𝕋.sigma t) s = 𝕋.hilgerCos p t s - 𝕋.mu t * p t * 𝕋.hilgerSin p t s := by
  have hsig := hilgerExp_sigma (isRdContinuous_I_mul_ofReal hp)
    (isComplexRegressive_I_mul_ofReal 𝕋 p) ht hs
  have hre := congrArg Complex.re hsig
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
    zero_mul, zero_add] at hre
  simpa [hilgerCos_def, hilgerSin_def, sub_eq_add_neg, mul_assoc] using hre

/-- Forward-jump identity `sin_p(σ(t), s) = sin_p(t, s) + μ(t) * p(t) * cos_p(t, s)`. -/
theorem hilgerSin_sigma {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) :
    𝕋.hilgerSin p (𝕋.sigma t) s = 𝕋.hilgerSin p t s + 𝕋.mu t * p t * 𝕋.hilgerCos p t s := by
  have hsig := hilgerExp_sigma (isRdContinuous_I_mul_ofReal hp)
    (isComplexRegressive_I_mul_ofReal 𝕋 p) ht hs
  have him := congrArg Complex.im hsig
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, one_mul, zero_add] at him
  simpa [hilgerCos_def, hilgerSin_def, add_comm, mul_assoc] using him

/-- Addition formula `cos_p(t, s) = cos_p(t, u) * cos_p(u, s) - sin_p(t, u) * sin_p(u, s)`. -/
theorem hilgerCos_add {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {t u s : ℝ} (ht : t ∈ 𝕋) (hu : u ∈ 𝕋) (hs : s ∈ 𝕋) :
    𝕋.hilgerCos p t s =
      𝕋.hilgerCos p t u * 𝕋.hilgerCos p u s - 𝕋.hilgerSin p t u * 𝕋.hilgerSin p u s := by
  have hcoc := (hilgerExp_mul_hilgerExp (isRdContinuous_I_mul_ofReal hp) ht hu hs).symm
  simpa [hilgerCos_def, hilgerSin_def, Complex.mul_re] using congrArg Complex.re hcoc

/-- Addition formula `sin_p(t, s) = sin_p(t, u) * cos_p(u, s) + cos_p(t, u) * sin_p(u, s)`. -/
theorem hilgerSin_add {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {t u s : ℝ} (ht : t ∈ 𝕋) (hu : u ∈ 𝕋) (hs : s ∈ 𝕋) :
    𝕋.hilgerSin p t s =
      𝕋.hilgerSin p t u * 𝕋.hilgerCos p u s + 𝕋.hilgerCos p t u * 𝕋.hilgerSin p u s := by
  have hcoc := (hilgerExp_mul_hilgerExp (isRdContinuous_I_mul_ofReal hp) ht hu hs).symm
  simpa [hilgerCos_def, hilgerSin_def, Complex.mul_im, add_comm] using congrArg Complex.im hcoc

/-- Difference identity
`cos_p(t, s) * cos_p(u, s) + sin_p(t, s) * sin_p(u, s) = e_{μ p^2}(u, s) * cos_p(t, u)`. -/
theorem hilgerCos_mul_hilgerCos_add_hilgerSin_mul_hilgerSin {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRdContinuous p) {t u s : ℝ} (ht : t ∈ 𝕋) (hu : u ∈ 𝕋) (hs : s ∈ 𝕋) :
    𝕋.hilgerCos p t s * 𝕋.hilgerCos p u s + 𝕋.hilgerSin p t s * 𝕋.hilgerSin p u s =
      𝕋.timeScaleExp (fun τ ↦ 𝕋.mu τ * (p τ) ^ 2) u s * 𝕋.hilgerCos p t u := by
  rw [hilgerCos_swap hp hs hu, hilgerSin_swap hp hs hu, hilgerCos_add hp ht hs hu]; ring

/-- Difference identity
`sin_p(t, s) * cos_p(u, s) - cos_p(t, s) * sin_p(u, s) = e_{μ p^2}(u, s) * sin_p(t, u)`. -/
theorem hilgerSin_mul_hilgerCos_sub_hilgerCos_mul_hilgerSin {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRdContinuous p) {t u s : ℝ} (ht : t ∈ 𝕋) (hu : u ∈ 𝕋) (hs : s ∈ 𝕋) :
    𝕋.hilgerSin p t s * 𝕋.hilgerCos p u s - 𝕋.hilgerCos p t s * 𝕋.hilgerSin p u s =
      𝕋.timeScaleExp (fun τ ↦ 𝕋.mu τ * (p τ) ^ 2) u s * 𝕋.hilgerSin p t u := by
  rw [hilgerCos_swap hp hs hu, hilgerSin_swap hp hs hu, hilgerSin_add hp ht hs hu]; ring

end AlgebraicIdentities

/-! ### 4. Regularity, $\Delta$-Derivatives, Periodicity, and Specializations -/

section RegularityAndDerivatives

/-- Continuity of `t ↦ cos_p(t, s)` on `𝕋` for `s ∈ 𝕋` and `rd`-continuous `p`. -/
theorem continuousOn_hilgerCos_left {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {s : ℝ} (hs : s ∈ 𝕋) : ContinuousOn (fun t ↦ 𝕋.hilgerCos p t s) (𝕋 : Set ℝ) :=
  Complex.continuous_re.comp_continuousOn
    (continuousOn_hilgerExp_left (isRdContinuous_I_mul_ofReal hp) hs)

/-- `rd`-continuity of `t ↦ cos_p(t, s)` on `𝕋` for `s ∈ 𝕋` and `rd`-continuous `p`. -/
theorem isRdContinuous_hilgerCos_left {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {s : ℝ} (hs : s ∈ 𝕋) : 𝕋.IsRdContinuous (fun t ↦ 𝕋.hilgerCos p t s) :=
  continuousOn_isRdContinuous (continuousOn_hilgerCos_left hp hs)

/-- Continuity of `t ↦ sin_p(t, s)` on `𝕋` for `s ∈ 𝕋` and `rd`-continuous `p`. -/
theorem continuousOn_hilgerSin_left {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {s : ℝ} (hs : s ∈ 𝕋) : ContinuousOn (fun t ↦ 𝕋.hilgerSin p t s) (𝕋 : Set ℝ) :=
  Complex.continuous_im.comp_continuousOn
    (continuousOn_hilgerExp_left (isRdContinuous_I_mul_ofReal hp) hs)

/-- `rd`-continuity of `t ↦ sin_p(t, s)` on `𝕋` for `s ∈ 𝕋` and `rd`-continuous `p`. -/
theorem isRdContinuous_hilgerSin_left {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {s : ℝ} (hs : s ∈ 𝕋) : 𝕋.IsRdContinuous (fun t ↦ 𝕋.hilgerSin p t s) :=
  continuousOn_isRdContinuous (continuousOn_hilgerSin_left hp hs)

/-- Vector $\Delta$-derivative `(cos_p(·, s))^Δ(t) = -p(t) * sin_p(t, s)` at `t ∈ 𝕋.kappaTop`
where `p` is continuous within `𝕋`. -/
theorem hasVecDeltaDerivAt_hilgerCos_of_continuousWithinAt {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRdContinuous p) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋.kappaTop)
    (hcont : ContinuousWithinAt p (𝕋 : Set ℝ) t) :
    PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun τ ↦ 𝕋.hilgerCos p τ s)
      (-p t * 𝕋.hilgerSin p t s) t := by
  have hcont_c : ContinuousWithinAt (fun τ ↦ Complex.I * (p τ : ℂ)) (𝕋 : Set ℝ) t :=
    (continuous_const.mul Complex.continuous_ofReal).continuousAt.comp_continuousWithinAt hcont
  simpa [Complex.reCLM_apply, Complex.mul_re, hilgerCos_def, hilgerSin_def] using
    (hasVecDeltaDerivAt_hilgerExp_of_continuousWithinAt (isRdContinuous_I_mul_ofReal hp)
      (isComplexRegressive_I_mul_ofReal 𝕋 p) hs ht hcont_c).comp_continuousLinearMap
      Complex.reCLM

/-- Vector $\Delta$-derivative `(cos_p(·, s))^Δ(t) = -p(t) * sin_p(t, s)` at `t ∈ 𝕋` with
`∃ u ∈ 𝕋, t < u`. -/
theorem hasVecDeltaDerivAt_hilgerCos {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) (hgt : ∃ u ∈ 𝕋, t < u) :
    PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun τ ↦ 𝕋.hilgerCos p τ s)
      (-p t * 𝕋.hilgerSin p t s) t := by
  simpa [Complex.reCLM_apply, Complex.mul_re, hilgerCos_def, hilgerSin_def] using
    (hasVecDeltaDerivAt_hilgerExp (isRdContinuous_I_mul_ofReal hp)
      (isComplexRegressive_I_mul_ofReal 𝕋 p) hs ht hgt).comp_continuousLinearMap
      Complex.reCLM

/-- Vector $\Delta$-derivative `(cos_p(·, s))^Δ(t) = -p(t) * sin_p(t, s)` at non-maximal
`t ∈ 𝕋.kappaTop`. -/
theorem hasVecDeltaDerivAt_hilgerCos_kappaTop {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRdContinuous p) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋.kappaTop)
    (hnotmax : ¬ IsGreatest (𝕋 : Set ℝ) t) :
    PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun τ ↦ 𝕋.hilgerCos p τ s)
      (-p t * 𝕋.hilgerSin p t s) t :=
  hasVecDeltaDerivAt_hilgerCos hp hs ht.1 (exists_gt_of_kappaTop ht hnotmax)

/-- Scalar $\Delta$-derivative `(cos_p(·, s))^Δ(t) = -p(t) * sin_p(t, s)` at `t ∈ 𝕋.kappaTop`
where `p` is continuous within `𝕋`. -/
theorem hasDeltaDerivAt_hilgerCos_of_continuousWithinAt {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRdContinuous p) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋.kappaTop)
    (hcont : ContinuousWithinAt p (𝕋 : Set ℝ) t) :
    𝕋.HasDeltaDerivAt (fun τ ↦ 𝕋.hilgerCos p τ s) (-p t * 𝕋.hilgerSin p t s) t :=
  PaperLib.TimeScale.hasVecDeltaDerivAt_real_codomain_iff.mp
    (hasVecDeltaDerivAt_hilgerCos_of_continuousWithinAt hp hs ht hcont)

/-- Scalar $\Delta$-derivative `(cos_p(·, s))^Δ(t) = -p(t) * sin_p(t, s)` at `t ∈ 𝕋` with
`∃ u ∈ 𝕋, t < u`. -/
theorem hasDeltaDerivAt_hilgerCos {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) (hgt : ∃ u ∈ 𝕋, t < u) :
    𝕋.HasDeltaDerivAt (fun τ ↦ 𝕋.hilgerCos p τ s) (-p t * 𝕋.hilgerSin p t s) t :=
  PaperLib.TimeScale.hasVecDeltaDerivAt_real_codomain_iff.mp
    (hasVecDeltaDerivAt_hilgerCos hp hs ht hgt)

/-- Scalar $\Delta$-derivative `(cos_p(·, s))^Δ(t) = -p(t) * sin_p(t, s)` at non-maximal
`t ∈ 𝕋.kappaTop`. -/
theorem hasDeltaDerivAt_hilgerCos_kappaTop {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRdContinuous p) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋.kappaTop)
    (hnotmax : ¬ IsGreatest (𝕋 : Set ℝ) t) :
    𝕋.HasDeltaDerivAt (fun τ ↦ 𝕋.hilgerCos p τ s) (-p t * 𝕋.hilgerSin p t s) t :=
  PaperLib.TimeScale.hasVecDeltaDerivAt_real_codomain_iff.mp
    (hasVecDeltaDerivAt_hilgerCos_kappaTop hp hs ht hnotmax)

/-- Vector $\Delta$-derivative `(sin_p(·, s))^Δ(t) = p(t) * cos_p(t, s)` at `t ∈ 𝕋.kappaTop`
where `p` is continuous within `𝕋`. -/
theorem hasVecDeltaDerivAt_hilgerSin_of_continuousWithinAt {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRdContinuous p) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋.kappaTop)
    (hcont : ContinuousWithinAt p (𝕋 : Set ℝ) t) :
    PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun τ ↦ 𝕋.hilgerSin p τ s)
      (p t * 𝕋.hilgerCos p t s) t := by
  have hcont_c : ContinuousWithinAt (fun τ ↦ Complex.I * (p τ : ℂ)) (𝕋 : Set ℝ) t :=
    (continuous_const.mul Complex.continuous_ofReal).continuousAt.comp_continuousWithinAt hcont
  simpa [Complex.imCLM_apply, Complex.mul_im, hilgerCos_def, hilgerSin_def] using
    (hasVecDeltaDerivAt_hilgerExp_of_continuousWithinAt (isRdContinuous_I_mul_ofReal hp)
      (isComplexRegressive_I_mul_ofReal 𝕋 p) hs ht hcont_c).comp_continuousLinearMap
      Complex.imCLM

/-- Vector $\Delta$-derivative `(sin_p(·, s))^Δ(t) = p(t) * cos_p(t, s)` at `t ∈ 𝕋` with
`∃ u ∈ 𝕋, t < u`. -/
theorem hasVecDeltaDerivAt_hilgerSin {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) (hgt : ∃ u ∈ 𝕋, t < u) :
    PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun τ ↦ 𝕋.hilgerSin p τ s)
      (p t * 𝕋.hilgerCos p t s) t := by
  simpa [Complex.imCLM_apply, Complex.mul_im, hilgerCos_def, hilgerSin_def] using
    (hasVecDeltaDerivAt_hilgerExp (isRdContinuous_I_mul_ofReal hp)
      (isComplexRegressive_I_mul_ofReal 𝕋 p) hs ht hgt).comp_continuousLinearMap
      Complex.imCLM

/-- Vector $\Delta$-derivative `(sin_p(·, s))^Δ(t) = p(t) * cos_p(t, s)` at non-maximal
`t ∈ 𝕋.kappaTop`. -/
theorem hasVecDeltaDerivAt_hilgerSin_kappaTop {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRdContinuous p) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋.kappaTop)
    (hnotmax : ¬ IsGreatest (𝕋 : Set ℝ) t) :
    PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun τ ↦ 𝕋.hilgerSin p τ s)
      (p t * 𝕋.hilgerCos p t s) t :=
  hasVecDeltaDerivAt_hilgerSin hp hs ht.1 (exists_gt_of_kappaTop ht hnotmax)

/-- Scalar $\Delta$-derivative `(sin_p(·, s))^Δ(t) = p(t) * cos_p(t, s)` at `t ∈ 𝕋.kappaTop`
where `p` is continuous within `𝕋`. -/
theorem hasDeltaDerivAt_hilgerSin_of_continuousWithinAt {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRdContinuous p) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋.kappaTop)
    (hcont : ContinuousWithinAt p (𝕋 : Set ℝ) t) :
    𝕋.HasDeltaDerivAt (fun τ ↦ 𝕋.hilgerSin p τ s) (p t * 𝕋.hilgerCos p t s) t :=
  PaperLib.TimeScale.hasVecDeltaDerivAt_real_codomain_iff.mp
    (hasVecDeltaDerivAt_hilgerSin_of_continuousWithinAt hp hs ht hcont)

/-- Scalar $\Delta$-derivative `(sin_p(·, s))^Δ(t) = p(t) * cos_p(t, s)` at `t ∈ 𝕋` with
`∃ u ∈ 𝕋, t < u`. -/
theorem hasDeltaDerivAt_hilgerSin {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) (hgt : ∃ u ∈ 𝕋, t < u) :
    𝕋.HasDeltaDerivAt (fun τ ↦ 𝕋.hilgerSin p τ s) (p t * 𝕋.hilgerCos p t s) t :=
  PaperLib.TimeScale.hasVecDeltaDerivAt_real_codomain_iff.mp
    (hasVecDeltaDerivAt_hilgerSin hp hs ht hgt)

/-- Scalar $\Delta$-derivative `(sin_p(·, s))^Δ(t) = p(t) * cos_p(t, s)` at non-maximal
`t ∈ 𝕋.kappaTop`. -/
theorem hasDeltaDerivAt_hilgerSin_kappaTop {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRdContinuous p) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋.kappaTop)
    (hnotmax : ¬ IsGreatest (𝕋 : Set ℝ) t) :
    𝕋.HasDeltaDerivAt (fun τ ↦ 𝕋.hilgerSin p τ s) (p t * 𝕋.hilgerCos p t s) t :=
  PaperLib.TimeScale.hasVecDeltaDerivAt_real_codomain_iff.mp
    (hasVecDeltaDerivAt_hilgerSin_kappaTop hp hs ht hnotmax)

/-- Period-shift invariance `cos_p(t + P, s + P) = cos_p(t, s)` on a `P`-periodic time scale
`𝕋` when `p` is `P`-periodic on `𝕋` (`s, t ∈ 𝕋`). -/
theorem IsPeriodic.hilgerCos_add_period {𝕋 : TimeScale} {P : ℝ} (hP : 𝕋.IsPeriodic P)
    {p : ℝ → ℝ} (hp_per : ∀ τ ∈ 𝕋, p (τ + P) = p τ) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    𝕋.hilgerCos p (t + P) (s + P) = 𝕋.hilgerCos p t s := by
  simpa [hilgerCos_def] using congrArg Complex.re
    (hP.hilgerExp_add_period (fun τ hτ ↦ by rw [hp_per τ hτ]) hs ht)

/-- Period-shift invariance `sin_p(t + P, s + P) = sin_p(t, s)` on a `P`-periodic time scale
`𝕋` when `p` is `P`-periodic on `𝕋` (`s, t ∈ 𝕋`). -/
theorem IsPeriodic.hilgerSin_add_period {𝕋 : TimeScale} {P : ℝ} (hP : 𝕋.IsPeriodic P)
    {p : ℝ → ℝ} (hp_per : ∀ τ ∈ 𝕋, p (τ + P) = p τ) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    𝕋.hilgerSin p (t + P) (s + P) = 𝕋.hilgerSin p t s := by
  simpa [hilgerSin_def] using congrArg Complex.im
    (hP.hilgerExp_add_period (fun τ hτ ↦ by rw [hp_per τ hτ]) hs ht)

/-- Base-point independence `cos_p(t + P, t) = cos_p(s + P, s)` on a `P`-periodic `𝕋`. -/
theorem IsPeriodic.hilgerCos_period_eq {𝕋 : TimeScale} {P : ℝ} (hP : 𝕋.IsPeriodic P)
    {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p) (hp_per : ∀ τ ∈ 𝕋, p (τ + P) = p τ)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    𝕋.hilgerCos p (t + P) t = 𝕋.hilgerCos p (s + P) s := by
  simpa [hilgerCos_def] using congrArg Complex.re
    (hP.hilgerExp_period_eq (isRdContinuous_I_mul_ofReal hp)
      (fun τ hτ ↦ by rw [hp_per τ hτ]) hs ht)

/-- Base-point independence `sin_p(t + P, t) = sin_p(s + P, s)` on a `P`-periodic `𝕋`. -/
theorem IsPeriodic.hilgerSin_period_eq {𝕋 : TimeScale} {P : ℝ} (hP : 𝕋.IsPeriodic P)
    {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p) (hp_per : ∀ τ ∈ 𝕋, p (τ + P) = p τ)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    𝕋.hilgerSin p (t + P) t = 𝕋.hilgerSin p (s + P) s := by
  simpa [hilgerSin_def] using congrArg Complex.im
    (hP.hilgerExp_period_eq (isRdContinuous_I_mul_ofReal hp)
      (fun τ hτ ↦ by rw [hp_per τ hτ]) hs ht)

private lemma hilgerExp_real_I_eq (p : ℝ → ℝ) (t s : ℝ) :
    TimeScale.real.hilgerExp (fun τ ↦ Complex.I * (p τ : ℂ)) t s =
      (Real.cos (∫ x in s..t, p x) : ℂ) + Complex.I * (Real.sin (∫ x in s..t, p x) : ℂ) := by
  have hcyl : (fun τ ↦ cylinderTransformC (TimeScale.real.mu τ) (Complex.I * (p τ : ℂ))) =
      fun τ ↦ Complex.I * (p τ : ℂ) :=
    funext fun τ ↦ by rw [real_mu, cylinderTransformC_zero]
  rw [hilgerExp_def, hcyl, signedDeltaIntegral_real_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  ring

/-- Specialization to `TimeScale.real`: `cos_p(t, s) = cos(∫_s^t p(x) dx)`. -/
theorem hilgerCos_real_eq (p : ℝ → ℝ) (t s : ℝ) :
    TimeScale.real.hilgerCos p t s = Real.cos (∫ x in s..t, p x) := by
  rw [hilgerCos_def, hilgerExp_real_I_eq]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, zero_mul, one_mul, sub_self, add_zero]

/-- Specialization to `TimeScale.real`: `sin_p(t, s) = sin(∫_s^t p(x) dx)`. -/
theorem hilgerSin_real_eq (p : ℝ → ℝ) (t s : ℝ) :
    TimeScale.real.hilgerSin p t s = Real.sin (∫ x in s..t, p x) := by
  rw [hilgerSin_def, hilgerExp_real_I_eq]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, zero_mul, one_mul, zero_add]

/-- Constant-rate specialization on `TimeScale.real`: `cos_c(t, s) = cos(c * (t - s))`. -/
theorem hilgerCos_real_const (c t s : ℝ) :
    TimeScale.real.hilgerCos (fun _ ↦ c) t s = Real.cos (c * (t - s)) := by
  rw [hilgerCos_real_eq, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Constant-rate specialization on `TimeScale.real`: `sin_c(t, s) = sin(c * (t - s))`. -/
theorem hilgerSin_real_const (c t s : ℝ) :
    TimeScale.real.hilgerSin (fun _ ↦ c) t s = Real.sin (c * (t - s)) := by
  rw [hilgerSin_real_eq, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Scaled-integer specialization: `cos_p(n * h, m * h)` for `h > 0` and `m ≤ n`. -/
theorem hilgerCos_scaledInt_eq {h : ℝ} (hh : 0 < h) (p : ℝ → ℝ) {m n : ℤ} (hmn : m ≤ n) :
    (scaledInt h hh).hilgerCos p ((n : ℝ) * h) ((m : ℝ) * h) =
      (∏ k ∈ Finset.Ico m n, (1 + (h : ℂ) * (Complex.I * (p ((k : ℝ) * h) : ℂ)))).re := by
  rw [hilgerCos_def, hilgerExp_scaledInt_eq hh hmn fun k _ ↦ one_add_mul_I_mul_ofReal_ne_zero h _]

/-- Scaled-integer specialization: `sin_p(n * h, m * h)` for `h > 0` and `m ≤ n`. -/
theorem hilgerSin_scaledInt_eq {h : ℝ} (hh : 0 < h) (p : ℝ → ℝ) {m n : ℤ} (hmn : m ≤ n) :
    (scaledInt h hh).hilgerSin p ((n : ℝ) * h) ((m : ℝ) * h) =
      (∏ k ∈ Finset.Ico m n, (1 + (h : ℂ) * (Complex.I * (p ((k : ℝ) * h) : ℂ)))).im := by
  rw [hilgerSin_def, hilgerExp_scaledInt_eq hh hmn fun k _ ↦ one_add_mul_I_mul_ofReal_ne_zero h _]

end RegularityAndDerivatives

end TimeScale
